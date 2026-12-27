import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 31339772813337) (lf 13429734148748914294828) (lf 15369420854)) (node (lf 14161240211) (lf 1630279) (lf 3195139) (lf 16241279088)) (node (lf 10805813401) (lf 133605092925651) (lf 3490145) (lf 10805813401)) (node (lf 11611234445) (lf 120960977617050) (lf 10201071640) (lf 11611234445))) (node (node (lf 11208302727) (lf 1116994424494424216) (lf 1666395090623021106) (lf 136351925076026)) (node (lf 972878684850651272) (lf 15638012103) (lf 3162391) (lf 972878684850651272)) (node (lf 1482921) (lf 14832836821) (lf 3375473) (lf 1482921)) (node (lf 62126769446929) (lf 778327) (lf 119857237147676) (lf 62126769446929))) (node (node (lf 11476787339) (lf 102816283967642) (lf 16712114357) (lf 16643981379)) (node (lf 12550627467) (lf 6241787981) (lf 3522863) (lf 12550627467)) (node (lf 92370185240710) (lf 5973401625) (lf 3424633) (lf 92370185240710)) (node (lf 6863008549520194945170) (lf 893029) (lf 14631067738) (lf 6863008549520194945170))) (node (node (lf 1171591) (lf 11806492703664571351088) (lf 16376496348) (lf 835685)) (node (lf 8117414155484147122316) (lf 1712209) (lf 3547567) (lf 8117414155484147122316)) (node (lf 32438747488267) (lf 977398781112287384) (lf 100065222246416) (lf 32438747488267)) (node (lf 16443154581) (lf 66527500754985) (lf 548910) (lf 16443154581)))) (node (node (node (lf 1204363) (lf 31339772715033) (lf 62129722695729) (lf 133053121708086)) (node (lf 954862087250813074) (lf 14430052551) (lf 3350935) (lf 954862087250813074)) (node (lf 88521156264080) (lf 133605361344659) (lf 3359079) (lf 88521156264080)) (node (lf 1360113478899417102) (lf 6241869909) (lf 15369175064) (lf 1360113478899417102))) (node (node (lf 13356032135) (lf 32439015923739) (lf 134156727763122) (lf 827456)) (node (lf 50031738724379) (lf 8560262142083443769480) (lf 3227941) (lf 50031738724379)) (node (lf 1876149) (lf 48934106587207) (lf 3539313) (lf 1876149)) (node (lf 63225878454323) (lf 12987084340327049003088) (lf 133051376877596) (lf 63225878454323))) (node (node (lf 1155085) (lf 35738222026781) (lf 13872528070710125199448) (lf 14362132566)) (node (lf 120409073868939) (lf 15906480331) (lf 3359035) (lf 120409073868939)) (node (lf 7046832169) (lf 5973385241) (lf 3416479) (lf 7046832169)) (node (lf 4094074931) (lf 1941733) (lf 1335398) (lf 4094074931))) (node (node (lf 114908697059469) (lf 581699) (lf 134156258083004) (lf 917605)) (node (lf 1310874) (lf 5436416017) (lf 3293509) (lf 1310874)) (node (lf 90068884532266470469812234) (lf 51133398212635) (lf 119856431841296) (lf 90068884532266470469812234)) (node (lf 1396146674501828630) (lf 136355080077512) (lf 1876014) (lf 1396146674501828630)))) (node (node (node (lf 1105927) (lf 35737953443865) (lf 13577380161132188991536) (lf 117660227125306)) (node (lf 47832446984211) (lf 117661167575174) (lf 3514795) (lf 47832446984211)) (node (lf 811043) (lf 5973385299) (lf 3211625) (lf 811043)) (node (lf 35737416622125) (lf 14832853205) (lf 133051108442136) (lf 35737416622125))) (node (node (lf 84122371432583) (lf 1414162721943142426) (lf 66528306159669) (lf 917568)) (node (lf 10537361547) (lf 14698520779) (lf 3162407) (lf 10537361547)) (node (lf 56628003282983) (lf 14497276114) (lf 3473779) (lf 56628003282983)) (node (lf 63225878437907) (lf 12987084339227268874272) (lf 12214255651) (lf 63225878437907))) (node (node (lf 25839664226311) (lf 12685107381) (lf 136905641238713) (lf 136353804124246)) (node (lf 121506840682651) (lf 15906611405) (lf 3506491) (lf 121506840682651)) (node (lf 11342766217) (lf 103972048106303450790821912) (lf 3441023) (lf 11342766217)) (node (lf 7852204085) (lf 1612345848116297766) (lf 1335408) (lf 7852204085))) (node (node (lf 1204243) (lf 11953940565911115726914) (lf 8658034801) (lf 16644874360)) (node (lf 1318945) (lf 114912656949392) (lf 3490135) (lf 1318945)) (node (lf 3288703019) (lf 12765570287955624935450) (lf 133050571571216) (lf 3288703019)) (node (lf 101167352135846) (lf 1630362445917470794) (lf 16241279022) (lf 101167352135846)))) (node (node (node (lf 4764852231) (lf 136901614297257) (lf 64329148424243) (lf 12483084346)) (node (lf 119307817394313) (lf 7047159881) (lf 3211535) (lf 119307817394313)) (node (lf 1859747) (lf 7852499029) (lf 3244397) (lf 1859747)) (node (lf 62125695688721) (lf 14832803997) (lf 100066027552796) (lf 62125695688721))) (node (node (lf 2885804043) (lf 103366643826858) (lf 136905641320661) (lf 835651)) (node (lf 120407060603019) (lf 1679437) (lf 3408175) (lf 120407060603019)) (node (lf 56628003266567) (lf 5973401685) (lf 3309941) (lf 56628003266567)) (node (lf 102816619585683) (lf 106994141370980030466244642) (lf 524323) (lf 102816619585683))) (node (node (lf 9731956871) (lf 12684992669) (lf 136905573990584) (lf 14630600794)) (node (lf 121506572230797) (lf 13624729743) (lf 3440961) (lf 121506572230797)) (node (lf 15637881001) (lf 119311441666201) (lf 83572547584016) (lf 15637881001)) (node (lf 16443154611) (lf 66528037642343) (lf 16644333688) (lf 16443154611))) (node (node (lf 5570453523) (lf 1745101) (lf 8657969217) (lf 16643981414)) (node (lf 4362346525) (lf 63228026216531) (lf 3490139) (lf 4362346525)) (node (lf 7315365933) (lf 121510733373595) (lf 10939990040) (lf 7315365933)) (node (lf 12349530278) (lf 1941613) (lf 12214362166) (lf 12349530278))))) (node (node (node (node (lf 1138823) (lf 35737953558569) (lf 15906480301) (lf 12214648886)) (node (lf 14161436819) (lf 56630687899719) (lf 3227907) (lf 16643981424)) (node (lf 10805813393) (lf 133605361377491) (lf 3514795) (lf 10805813393)) (node (lf 15906218155) (lf 120960977551514) (lf 10201096216) (lf 15906218155))) (node (node (lf 13355786375) (lf 1531963) (lf 134706483585203) (lf 548928)) (node (lf 1269787) (lf 14564335817) (lf 3375389) (lf 1269787)) (node (lf 1876137) (lf 16443449557) (lf 3441009) (lf 1876137)) (node (lf 1466419) (lf 6376087639) (lf 15369207836) (lf 1466419))) (node (node (lf 13624270987) (lf 1548349) (lf 9150688575524852891828) (lf 119861129461846)) (node (lf 14698111115) (lf 7315529805) (lf 3359031) (lf 14698111115)) (node (lf 1384489) (lf 66526426882121) (lf 3449251) (lf 1384489)) (node (lf 8929043885775664726162) (lf 958565) (lf 1335397) (lf 8929043885775664726162))) (node (node (lf 1187857) (lf 11806492703664571351072) (lf 16376496316) (lf 1876070)) (node (lf 10805797007) (lf 7583965261) (lf 3178821) (lf 10805797007)) (node (lf 58827831894059) (lf 1117012018828214424) (lf 102264245534736) (lf 58827831894059)) (node (lf 1499191) (lf 108807456308923179341512744) (lf 14362001454) (lf 1499191)))) (node (node (node (lf 1335435) (lf 66524279136281) (lf 62129722499121) (lf 136351656640566)) (node (lf 30238247673875) (lf 13490512007) (lf 3416479) (lf 30238247673875)) (node (lf 319523) (lf 981902380739747986) (lf 3408231) (lf 319523)) (node (lf 1360113478899384334) (lf 6241869901) (lf 10201382936) (lf 1360113478899384334))) (node (node (lf 891803995215036551) (lf 1414163272303001642) (lf 133605831098546) (lf 1876032)) (node (lf 50031738707987) (lf 1663051) (lf 3260709) (lf 50031738707987)) (node (lf 1026919682631073954) (lf 12617996333166656897046) (lf 3359091) (lf 1026919682631073954)) (node (lf 32439284424723) (lf 12987084340327049003040) (lf 136349911810076) (lf 32439284424723))) (node (node (lf 95118293082253) (lf 33539064504349) (lf 13872528070710125199416) (lf 14362165334)) (node (lf 8043618171440365453450) (lf 13758980237) (lf 3391803) (lf 8043618171440365453450)) (node (lf 7046897705) (lf 8120901705) (lf 3359103) (lf 7046897705)) (node (lf 7852171315) (lf 2007269) (lf 868387) (lf 7852171315))) (node (node (lf 7674566190327676371080) (lf 614467) (lf 134156258083004) (lf 1876080)) (node (lf 10738679950) (lf 7583965201) (lf 3342661) (lf 10738679950)) (node (lf 102815948431499) (lf 50033349713947) (lf 15369109520) (lf 102815948431499)) (node (lf 1396146674501730326) (lf 128108407095464) (lf 835630) (lf 1396146674501730326)))) (node (node (node (lf 1543577607) (lf 66524816023593) (lf 13577380161132188794928) (lf 119859250413626)) (node (lf 47832446984199) (lf 1646665) (lf 3547567) (lf 47832446984199)) (node (lf 1368227) (lf 7852433491) (lf 3342697) (lf 1368227)) (node (lf 35737416622121) (lf 14832853197) (lf 136349643374616) (lf 35737416622121))) (node (node (lf 92919001391241) (lf 103916399648939) (lf 13724904574675183108148) (lf 16241279040)) (node (lf 12550643867) (lf 13758980235) (lf 3162411) (lf 12550643867)) (node (lf 56628540153895) (lf 14497276102) (lf 3506547) (lf 56628540153895)) (node (lf 102816619602099) (lf 1859683) (lf 12215148598) (lf 102816619602099))) (node (node (lf 1215980696489771014) (lf 12685107373) (lf 136905641107641) (lf 14630559834)) (node (lf 86322065875085) (lf 1712331) (lf 3522875) (lf 86322065875085)) (node (lf 15637749927) (lf 136903762043093) (lf 3473791) (lf 15637749927)) (node (lf 7852236853) (lf 1612345848116068390) (lf 16241279011) (lf 7852236853))) (node (node (lf 3422740499) (lf 1679561) (lf 1056889) (lf 868454)) (node (lf 35736342732825) (lf 1728595) (lf 3211609) (lf 35736342732825)) (node (lf 4094009387) (lf 12765570287405265141786) (lf 136349106503696) (lf 4094009387)) (node (lf 101167352135846) (lf 1630362445917470762) (lf 16643981358) (lf 101167352135846)))) (node (node (node (lf 2617434119) (lf 136901614297241) (lf 1666395641519816786) (lf 12483117114)) (node (lf 119309428072601) (lf 7047028745) (lf 3244303) (lf 119309428072601)) (node (lf 10773348927599370633250) (lf 14564368595) (lf 3309933) (lf 10773348927599370633250)) (node (lf 62126769446957) (lf 14832738461) (lf 102265050841116) (lf 62126769446957))) (node (node (lf 5033287691) (lf 103366643826842) (lf 16443662549) (lf 868419)) (node (lf 120409073885339) (lf 5436448843) (lf 3440943) (lf 120409073885339)) (node (lf 88859811084653856798556166) (lf 66526426882133) (lf 3342709) (lf 88859811084653856798556166)) (node (lf 133603213631667) (lf 15302680738) (lf 1335360) (lf 133603213631667))) (node (node (lf 9731956871) (lf 851282596235411612) (lf 1121530463204868280) (lf 14630649946)) (node (lf 8117288054694580748428) (lf 1663119) (lf 3473729) (lf 8117288054694580748428)) (node (lf 1400875) (lf 136903762043033) (lf 85771570872336) (lf 1400875)) (node (lf 12685090997) (lf 62129454243913) (lf 12214255662) (lf 12685090997))) (node (node (lf 12013707411) (lf 1876173) (lf 1056833) (lf 917610)) (node (lf 2214797329) (lf 63227757748243) (lf 3318163) (lf 2214797329)) (node (lf 7315234829) (lf 120410684874907) (lf 10200924184) (lf 7315234829)) (node (lf 12282380454) (lf 62129722712141) (lf 117659958689846) (lf 12282380454))))) (node (node (node (node (lf 1204359) (lf 35737953558553) (lf 130307430383788) (lf 12214681654)) (node (lf 86321931657363) (lf 56630687883271) (lf 3293443) (lf 136355683172466)) (node (lf 10805780625) (lf 120410953375891) (lf 3539297) (lf 10805780625)) (node (lf 15906349229) (lf 120410617757850) (lf 117657945423896) (lf 15906349229))) (node (node (lf 11208351879) (lf 33539064487979) (lf 134156727894226) (lf 14362001472)) (node (lf 32437539397651) (lf 15638077641) (lf 3178789) (lf 32437539397651)) (node (lf 1482925) (lf 16443482325) (lf 3457393) (lf 1482925)) (node (lf 32439284441139) (lf 6241853521) (lf 10469818396) (lf 32439284441139))) (node (node (lf 11476885643) (lf 35738222026805) (lf 2039929) (lf 14362124374)) (node (lf 14698373275) (lf 7315628109) (lf 3424567) (lf 14698373275)) (node (lf 3288670247) (lf 66526426882073) (lf 3187075) (lf 3288670247)) (node (lf 8929061900174174208146) (lf 1876195) (lf 1876131) (lf 8929061900174174208146))) (node (node (lf 82209907429036952849072140) (lf 11806492703664571285536) (lf 16376365244) (lf 868453)) (node (lf 10738679950) (lf 5436448785) (lf 3195205) (lf 10738679950)) (node (lf 58827026554891) (lf 1794139) (lf 9664200720) (lf 58827026554891)) (node (lf 31339772796967) (lf 108807751456828358694338600) (lf 14630469678) (lf 31339772796967)))) (node (node (node (lf 1335443) (lf 35737953542169) (lf 62129454063665) (lf 12482773050)) (node (lf 30238247673863) (lf 118210990497927) (lf 3449251) (lf 30238247673863)) (node (lf 352291) (lf 1089988771796639890) (lf 3424615) (lf 352291)) (node (lf 1360112928808026126) (lf 6241869853) (lf 10201415704) (lf 1360112928808026126))) (node (node (lf 1122313) (lf 1414163272303001626) (lf 2007157) (lf 835648)) (node (lf 50031738707979) (lf 58829979623499) (lf 3309861) (lf 50031738707979)) (node (lf 1368103) (lf 119311441748167) (lf 3391859) (lf 1368103)) (node (lf 63225878470707) (lf 12987084340327048937504) (lf 376867) (lf 63225878470707))) (node (node (lf 1171471) (lf 33539064438813) (lf 13872528070710125068344) (lf 14362214486)) (node (lf 85837127663781805736280084) (lf 14832771277) (lf 3440955) (lf 85837127663781805736280084)) (node (lf 7046766601) (lf 5973286937) (lf 3383707) (lf 7046766601)) (node (lf 4094107701) (lf 57731273482279) (lf 1335402) (lf 4094107701))) (node (node (lf 7674638247921714299016) (lf 680003) (lf 1056863) (lf 16241279077)) (node (lf 1310862) (lf 14027432081) (lf 3162439) (lf 1310862)) (node (lf 94569476931722) (lf 12765570287955625001034) (lf 9664512016) (lf 94569476931722)) (node (lf 1396146124410372118) (lf 59930565173323) (lf 868398) (lf 1396146124410372118)))) (node (node (node (lf 1543626759) (lf 66524816023577) (lf 13577380161131920359472) (lf 12483076154)) (node (lf 10256777027746147745798) (lf 5973286983) (lf 3383707) (lf 10256777027746147745798)) (node (lf 1400995) (lf 6241853525) (lf 3391851) (lf 1400995)) (node (lf 35737416622097) (lf 121510733389981) (lf 10940022812) (lf 35737416622097))) (node (node (lf 110511187435657) (lf 103916399648923) (lf 13724918087123332661300) (lf 16643981376)) (node (lf 14698127515) (lf 14698504331) (lf 3309867) (lf 14698127515)) (node (lf 30239724199943) (lf 14430126278) (lf 3539315) (lf 30239724199943)) (node (lf 100617462112403) (lf 63229100089443) (lf 12482723875) (lf 100617462112403))) (node (node (lf 9731956875) (lf 12685107357) (lf 136905574121688) (lf 15369715802)) (node (lf 121506572230805) (lf 14027415695) (lf 3350935) (lf 121506572230805)) (node (lf 12416589993) (lf 119311441764505) (lf 3506559) (lf 12416589993)) (node (lf 12416622771) (lf 1612345298024710182) (lf 16241680498) (lf 12416622771))) (node (node (lf 5570224147) (lf 1745097) (lf 8658034753) (lf 917606)) (node (lf 2214830105) (lf 63227757764691) (lf 3359067) (lf 2214830105)) (node (lf 4094042157) (lf 121510733439179) (lf 85772107743256) (lf 4094042157)) (node (lf 12349530290) (lf 1630362445917274154) (lf 102266795671606) (lf 12349530290)))) (node (node (node (lf 4764917767) (lf 136901614280857) (lf 1666395641519816754) (lf 12483166266)) (node (lf 828750302635262088) (lf 14027399367) (lf 3293455) (lf 828750302635262088)) (node (lf 1417379) (lf 14832804051) (lf 3342701) (lf 1417379)) (node (lf 35737416572945) (lf 995415378645057692) (lf 10469507100) (lf 35737416572945))) (node (node (lf 5033385995) (lf 103366643761306) (lf 16443662517) (lf 917571)) (node (lf 12550627475) (lf 6241755211) (lf 3457327) (lf 12550627475)) (node (lf 88859811120682653817520134) (lf 5973401673) (lf 3252619) (lf 88859811120682653817520134)) (node (lf 133602945163411) (lf 827491) (lf 14362001443) (lf 133602945163411))) (node (node (lf 1187983) (lf 35738222010417) (lf 136904768684216) (lf 133055537627226)) (node (lf 8117414157133615939732) (lf 1630351) (lf 3506497) (lf 8117414157133615939732)) (node (lf 32438747504683) (lf 136903762026649) (lf 10939924496) (lf 32438747504683)) (node (lf 16443187381) (lf 62129454243881) (lf 12482723886) (lf 16443187381))) (node (node (lf 14161191059) (lf 1876181) (lf 3162371) (lf 16241279082)) (node (lf 4362346521) (lf 63228026183699) (lf 3375457) (lf 4362346521)) (node (lf 11879686315) (lf 120960977617098) (lf 100065759117336) (lf 11879686315)) (node (lf 1515577) (lf 62129722712109) (lf 119858981978166) (lf 1515577))))) (node (node (node (node (lf 1335431) (lf 66524816023607) (lf 62129722695761) (lf 12214730806)) (node (lf 99516339658901) (lf 12027664485213765386246) (lf 3326211) (lf 99516339658901)) (node (lf 88521223381137) (lf 133605092909203) (lf 3162467) (lf 88521223381137)) (node (lf 1360113478899417126) (lf 1810525) (lf 119856968712216) (lf 1360113478899417126))) (node (node (lf 13355835527) (lf 33539064422427) (lf 134156727894194) (lf 14630469696)) (node (lf 32437539397643) (lf 15638143177) (lf 3195173) (lf 32437539397643)) (node (lf 1876141) (lf 1761367) (lf 3482023) (lf 1876141)) (node (lf 63225610018867) (lf 5973352481) (lf 10469900316) (lf 63225610018867))) (node (node (lf 13624369291) (lf 35738222026797) (lf 66527500640313) (lf 15369683030)) (node (lf 120409073868947) (lf 14832738507) (lf 3522871) (lf 120409073868947)) (node (lf 3825541159) (lf 8120901717) (lf 3219847) (lf 3825541159)) (node (lf 3825639475) (lf 1908965) (lf 835619) (lf 3825639475))) (node (node (lf 82209907429036952849072136) (lf 11806492703664302850080) (lf 15839494332) (lf 1876074)) (node (lf 10738679950) (lf 7583965257) (lf 3227973) (lf 10738679950)) (node (lf 58827831861259) (lf 51133398278219) (lf 117657408552976) (lf 58827831861259)) (node (lf 1396146674501828646) (lf 136904835670185) (lf 827438) (lf 1396146674501828646)))) (node (node (node (lf 89070240874630) (lf 66524816023605) (lf 13577380161132188991568) (lf 12482797626)) (node (lf 47832447000599) (lf 14430036103) (lf 3482023) (lf 47832447000599)) (node (lf 417827) (lf 1089990970819895442) (lf 3457383) (lf 417827)) (node (lf 1450033) (lf 6241820701) (lf 10201464856) (lf 1450033))) (node (node (lf 9740205152083657170950) (lf 1414163272302936090) (lf 66528306159701) (lf 868416)) (node (lf 10537361555) (lf 58829979607051) (lf 3326245) (lf 10537361555)) (node (lf 30239724216359) (lf 118761685926086) (lf 3424627) (lf 30239724216359)) (node (lf 63225610002451) (lf 12987084340326780502048) (lf 1335342) (lf 63225610002451))) (node (node (lf 25839664226315) (lf 35738221912093) (lf 13872528070709319761976) (lf 133055269191766)) (node (lf 103914654638235) (lf 15906513101) (lf 3473723) (lf 103914654638235)) (node (lf 12416524455) (lf 8120901657) (lf 3408255) (lf 12416524455)) (node (lf 3825639445) (lf 1612345848116297798) (lf 917539) (lf 3825639445))) (node (node (lf 7674638256168252850312) (lf 811075) (lf 25636634718) (lf 16643981413)) (node (lf 1261710) (lf 14027399313) (lf 3211591) (lf 1261710)) (node (lf 1417261) (lf 12765570287955625000986) (lf 9664593936) (lf 1417261)) (node (lf 101717107957927) (lf 59930565173291) (lf 917550) (lf 101717107957927)))) (node (node (node (lf 2617368583) (lf 136901614297269) (lf 1990771) (lf 15369453626)) (node (lf 48929945346057) (lf 7047094345) (lf 3326217) (lf 48929945346057)) (node (lf 1466531) (lf 7852466261) (lf 3457387) (lf 1466531)) (node (lf 62126769446959) (lf 14832853149) (lf 10469359644) (lf 62126769446959))) (node (node (lf 1812062219) (lf 102816351084699) (lf 16712114419) (lf 14362001475)) (node (lf 120407060603027) (lf 119860459298954) (lf 3359023) (lf 120407060603027)) (node (lf 56628540203047) (lf 1777753) (lf 3277173) (lf 56628540203047)) (node (lf 133602945179827) (lf 106993846205060452603936802) (lf 12483584058) (lf 133602945179827))) (node (node (lf 9731956875) (lf 12685058205) (lf 136905574121656) (lf 14630568026)) (node (lf 103914386186381) (lf 1663175) (lf 3375425) (lf 103914386186381)) (node (lf 12416524425) (lf 136903762043081) (lf 3539327) (lf 12416524425)) (node (lf 12685058227) (lf 1908841) (lf 16643981347) (lf 12685058227))) (node (node (lf 3422773267) (lf 1876169) (lf 1056881) (lf 16241279078)) (node (lf 2214830097) (lf 63228026200147) (lf 3391835) (lf 2214830097)) (node (lf 7315267629) (lf 121510733439131) (lf 10200834072) (lf 7315267629)) (node (lf 101167352135846) (lf 1630361895557480490) (lf 12214337590) (lf 101167352135846)))) (node (node (node (lf 4765048839) (lf 1116994424628740264) (lf 1666395641519685682) (lf 133053390143546)) (node (lf 972865490711117960) (lf 14564270279) (lf 3490065) (lf 972865490711117960)) (node (lf 1417385) (lf 16443416787) (lf 3285391) (lf 1417385)) (node (lf 62126769446953) (lf 778331) (lf 117658213859356) (lf 62126769446953))) (node (node (lf 10403045515) (lf 846779546229620890) (lf 16712114389) (lf 16241279043)) (node (lf 14698111123) (lf 7315497035) (lf 3506479) (lf 14698111123)) (node (lf 100616656707719) (lf 8120901719) (lf 3375481) (lf 100616656707719)) (node (lf 133603213598867) (lf 860261) (lf 14362632278) (lf 133603213598867))) (node (node (lf 1171595) (lf 35738222010401) (lf 16443482301) (lf 136354072559706)) (node (lf 8117414157133615939724) (lf 114362766901390) (lf 3522881) (lf 8117414157133615939724)) (node (lf 58827026571307) (lf 136903761928345) (lf 9664053264) (lf 58827026571307)) (node (lf 16443220149) (lf 66527500755017) (lf 524334) (lf 16443220149))) (node (node (lf 12013756563) (lf 125358554317000) (lf 3187075) (lf 16643981418)) (node (lf 4362346513) (lf 120410953392339) (lf 3440993) (lf 4362346513)) (node (lf 12684992683) (lf 990912328639266970) (lf 102264782405656) (lf 12684992683)) (node (lf 35737953558581) (lf 13429720636300764741676) (lf 12214640694) (lf 35737953558581))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a1e0cc81a10bbd 0x1a1c2af81970ac9 0x9a413783ce8d0f 0x42c08883d08d13) (w 0x1a36151827e8d17 0x1422347c6870829 0x153426b45098a9a 0x1a0c1a7858e8d23)) (q (w 0x137e24984de8d27 0x136434ac5430a81 0x15042a1852289b3 0xd6413f4523882a) (w 0x1a5e2a684b686b3 0x13fe2a0854309fd 0x11ba2a0c3d90891 0x14fa24ac4950a96))) (q (q (w 0x15342a546998a9a 0x1a7623784fd0d37 0x1534264469f875e 0x19d4175856c8993) (w 0x13a427d84ac8d43 0x143a351c2710236 0x1a9e1ea86a5891e 0x11bc34dc69b0a7d)) (q (w 0x12da355c5410d53 0x1a6426144b78d22 0x1ab60fe81f48d33 0x1abe2a5854d0a41) (w 0x1ac617682ef04fd 0x12a428cc53d0a31 0x139a254c11b07fe 0xffe13883ff0a32)))) (q (q (q (w 0x61a24fc503093d 0x148c2a044e7826e 0x14661ec81a105d6 0x99a291c1bb0471) (w 0xe342d346b3832e 0x155423746b58cb6 0x11bc24985568aab 0x1ae612485a68d6f)) (q (w 0x1aee1cf83a10c85 0x622347c3d90d1d 0xcfc34f46bd82c6 0x105235fc6110c42) (w 0x99c1d78447888e 0x1b0626b84fd0a42 0x1b0e08b81bf001d 0xcca362c20703cd))) (q (q (w 0x118a14ec29d0546 0x135a151c17f0306 0x10dc21446c78992 0x1b2e2df800e8d93) (w 0x1374280c5030a01 0x123624684c48d9b 0x131627e854d09e9 0x132a248c49109a1)) (q (w 0x124427c44f58a92 0x17062e0800e8923 0x3a367c5bb001d 0x154423745b78b6e) (w 0x1ade35b84c68aa3 0x1b461c982b10705 0x17021aac35506b1 0x123c25e435980be))))) (q (q (q (q (w 0x136e26d818b0da7 0xe842df805f001d 0x1b5e1d086248dab 0x3a36cc3a10bc5) (w 0x3a2e2c27f0b8a 0x195236dc0bf0186 0x15342614655873e 0x1182261c1eb09ae)) (q (w 0x14a236ec3c90796 0x1b8620a86df8926 0x154a2d9c5b3001d 0x11bc25e86e38a4e) (w 0x1302372c18b097b 0x81c32846e78926 0x9fa374c6250bf6 0x86c0fa46eb8726))) (q (q (w 0x1bbe02f80ea8ddb 0x4aa378c0c1001d 0x9c2379c6470b7e 0xf2c23144e389c6) (w 0x122425746f58792 0x2f407444898236 0x1bde21b8458895f 0x109a2dfc5bf0de1)) (q (w 0xe7c2e046f18796 0x1b3636682648df3 0x184237dc0c501dd 0xc1419846fd8742) (w 0x1c0602f86ce8dff 0x7ea381c627060a 0x1702382c113022e 0x1c1e06280c1017a)))) (q (q (q (w 0x992384c437084d 0x2fc074470b89b6 0x13de2a484f68e1b 0x195a387c43708a9) (w 0x152a388c67705f2 0x152e23782650d22 0x1a4630c82490b49 0x1c4e2d482490c3d)) (q (w 0x3a38ac3d907a5 0x1c1400747178b5e 0x50608981408e0b 0x1c6623b84730d05) (w 0x1c6e1e383cb08ad 0x149238ec1b903e9 0xcfc2f9448f891e 0x9e417845258bc6))) (q (q (w 0x65413342f184ea 0x65426d82668e3f 0xbcc1c2472188da 0x150c29747238556) (w 0x14aa392c4cd0a5f 0x404074452b8a9a 0xae147802a8a9b 0x17409b87210ad1)) (q (w 0x1341cf86270bca 0x17f409b86568e43 0x7540ed823a8e4f 0x98c363822c8e53) (w 0x12942a2847c8d8f 0x594395c11b0002 0x1742b1415f82be 0x1cbe1a7844c8e5b)))))) (q (q (q (q (q (w 0x632398c5490a59 0x12dc132473382c6 0x68c0f844b78312 0x11f400041f1825a) (w 0x13d4285447d88fe 0x7ac34c844e88ff 0x1a662a484b88a17 0x1cd610282070b25)) (q (w 0x1cde31081630be5 0x63239cc1ad0461 0x124c269473b826e 0x134e105872e8927) (w 0x3b2397c13707a9 0x13fc227473d80c2 0x66420a44ff8762 0x1d06236873f85d6))) (q (q (w 0x1b1a3a1c42d08c1 0x1baa363c46d0492 0x1a6429643918722 0x106c1fc87428a5b) (w 0x1bae14483908d33 0x110a28bc5270a2d 0x149e233846103be 0x1d161ea847f0e71)) (q (w 0x1d1e1da813702c6 0xfda28ac5490a29 0x132c1174549876a 0x8aa245c48b0486) (w 0xe7c1ac44cb8926 0x4dc0f3435980c2 0x1d2e1cf86128e93 0x195a3a6c0bf017a)))) (q (q (q (w 0xe7c32c474f873e 0xbac1ec84fe8ea3 0x1d4e030871689ff 0x1d562f781950add) (w 0x1a1c3aa4757832e 0x20406186ce8eab 0x18d23acc37d0706 0x184077475b8416)) (q (w 0xc1416c83348ebb 0xad436d800f01de 0x1b5c2dd839f0c4e 0x189c1bd875c8ebf) (w 0x1d7c0148335073e 0x1b7c347475f8dae 0xd6c0c386350982 0x2d4306810902c6))) (q (q (w 0x189c1c180ed018a 0xb341768687073e 0xa74318862f04fe 0x18ac23682df05c2) (w 0x18b4012875f025a 0xccc19a831b0bbe 0x1432347c6d70052 0x1c0c1c2450d8a86)) (q (w 0x16ec1b286db01de 0x150e36b868f0ebe 0x150c347c39f0c4d 0x9401482de8a87) (w 0x1c0603087008dbf 0x1d72296c52d0841 0x2fc0774703818a 0x1d8614783348ebf))))) (q (q (q (q (w 0xdec2dd86db0dae 0x1c023b1c0ef0d1e 0x1d961cf8627060a 0xb6436b8767866a) (w 0x47c11047638ec6 0xbb404c8108823f 0x3b413f80b50056 0xb7c14e83830eb2)) (q (w 0xccc17f83050e02 0x150c31586d7066a 0x9fa015c68f0ec6 0xcd414e8099863a) (w 0xae015862b059a 0x1d8c015876705bd 0x18ac375402b8dae 0x1b5c015839f0c4e))) (q (q (w 0x1b6c077876506fe 0x1b5c1cf8627051e 0xae2dd87630056 0xbfe31683b50c5d) (w 0xfaa1bfc69907e1 0x150e22a845902b2 0x502260c6e10981 0x7ec2ddc1f5029e)) (q (w 0x3a434cc07f0d1f 0x15e62bc800e8daf 0x7ea36dc05501d5 0x6ec12046e18376) (w 0x1d661f384548dd7 0xeaa1ddc3c50775 0xbac1d746cd8d9a 0x1d9621184608ec7)))) (q (q (q (w 0xcca3b3c3030661 0xc94212476986aa 0x11540ac84588ed7 0x5ee0bd86a282b3) (w 0x11323b6c1bb0855 0xeaa34dc46f0d36 0x13dc2a7476f8d3a 0x76421184428ee3)) (q (w 0x1dd6062823a8ee7 0x8a61fb82290841 0x69e17a81a70d45 0x13161b784c50755) (w 0x7a23bbc10501d9 0x41407246b78d6e 0x90c11e477980aa 0x1df607c85de8ef7))) (q (q (w 0x153c237477f8b2e 0xe3412a85968a9f 0x1e0e1c384650f03 0x143a275c4eb04e1) (w 0xf641e7846f0dc6 0x3c4074450f8bde 0x13c628184f08dc7 0x8c43c2c4930aad)) (q (w 0x1384263478788de 0x138607e876e898f 0x157a3c4c2390bb9 0x1abc237478b80ba) (w 0x1e3621b84248d5f 0xfaa3c7c43708c1 0x13a4138479182a6 0xffe0bb83fe89d3))))))) (q (q (q (q (q (q (w 0x3a3c5c0ff0f15 0x2c407680af00b2 0x3fc07485970abe 0x16be2d780f101f2) (w 0x13e23c9c2650bbd 0x1e1423744f98a06 0x1e1623d85de8a07 0x17aa3cac6ab0bdd)) (q (w 0x1e542f5450f8a1e 0x1e5e1cf85e48f2b 0xeb2281c5030459 0x1dc41b7469d8d3a) (w 0xfc076477188de 0x814133479981d2 0xeee08c83ba8f37 0x110a0e2c1170389))) (q (q (w 0x45c0e144438796 0x5b608a816c8387 0x10120e0c1170381 0xf1c1f444058792) (w 0xfae1e383ea87d3 0x1dca3a9c05f0ea5 0x11c42a047738796 0xf8e1df83e28a83)) (q (w 0x5a2219c3c30865 0xefc1f24169821a 0x10d61e1843487cb 0x4f2200c3c10801) (w 0x42c09d413d8216 0xa1e13482868277 0xee21dbc111076d 0x11cc26943b98222)))) (q (q (q (w 0x1d8e23b876289a7 0x57a28cc4750a31 0x11ec366415f821a 0x13161cf84c48d9b) (w 0x69a360c4750d81 0x11dc27f41a784da 0x1216242800089ff 0x2243c4870001)) (q (w 0x120c00044818902 0x120e252811a8003 0x46a252c4a70235 0x12b408d44a78956) (w 0x9c627282708237 0x11ba255c55708dd 0x1514283446f8aa6 0x13962a284ec895b))) (q (q (w 0x12c2250c5450941 0x151425944b18a8a 0x12062a384808967 0x9c2252c5470949) (w 0x14f400042718a8e 0x129e28f84a68003 0x121224ec4fb0939 0x13ec274448589f6)) (q (w 0x125e26a849689d3 0x3a243c4d5090d 0x46400741138226 0x45608a800e8233) (w 0x3a08bc117001d 0x170c007411d823a 0x13b62e4800e89ab 0x3a27dc5d5001d))))) (q (q (q (q (w 0x165400745078ba2 0x14f62ec800e8a3f 0x3a2a2c5cd001d 0x1c095400f8aba) (w 0x2e005812a800f 0xeda006c00d0255 0x9bc1dc412b84de 0x4ae1de812a876f)) (q (w 0x1dca1dbc3bd076d 0x43c0d343b9863e 0x69e37e86be821f 0xcee1a1833b09d1) (w 0x45a1a1c02503f5 0x98a2a3c00b000e 0xf8435145538492 0x1140b643df87be))) (q (q (w 0x155e002868e87c3 0x90411d817f02d9 0x165600480810abb 0x1daa2e1c49509ad) (w 0xc7c21545c9863a 0x61420245cd884e 0x8ea2eac4650ba3 0x20c18545d98166)) (q (w 0x1dae020816c8d7f 0x113a3b9c5c304cd 0x1c5a26cc26709b2 0x1e76005800d000e) (w 0x1ab23cfc0050195 0x68c0fa46ad8346 0x129428883e28f43 0x129602c80ec87c7)))) (q (q (q (w 0x144606180bf0e2d 0x1e8e21f85d508c1 0x155a3d2c2f30661 0x9c19a45578106) (w 0x1e762f4879c8f4f 0x1e061c3878108cd 0x9fa3d2c7a50835 0x177a1cdc3990736)) (q (w 0xa0419945af8b5e 0x14723d5c50f0f53 0x8a41b947ad8912 0x1ebe07e82628453) (w 0x177a197c2f3065d 0x74421947b184ce 0xc0421241d1889e 0x744224443b8876))) (q (q (w 0x6dc21e842683a3 0x10f6109811a836f 0xffa3d9c0b50b2d 0xf642078415058a) (w 0x1ed63d483ce87ff 0xaf616282bd07e1 0x8ea289c4890a25 0x75c0e1445f88be)) (q (w 0xc323dbc241047a 0x7d2186c3830102 0x20c2ca47b980fe 0x1ef60dd81f28f77) (w 0x14ea3dfc2530f39 0xa3419947c18912 0x1f0e08180e8851b 0xe0c17982ab06fd)))))) (q (q (q (q (q (w 0x134077437f8702 0x7e40ea81c48f8b 0xd4c13f41d583f6 0x6b42ee435386ae) (w 0xc84166868c8f8f 0xc36186837c8d1b 0x115a3e4c0b70701 0x70a3e5c441042e)) (q (w 0x1f3611c823d00fe 0x1f3e2a8852f0835 0x11723e8c1b903f5 0x12441b747d38432) (w 0x95c12c879c8923 0x59c17e84868f3b 0x1e0427585dd0452 0x17842f3838b0712))) (q (q (w 0xfc41fc83f70b5a 0x121e05180e88453 0x11923c0c3090855 0xfe423147d5830a) (w 0x1dfe3ce877e8faf 0x1f6616882c906f9 0xd4c3ec83930f1d 0x3f41d747d98606)) (q (w 0xb36166827e8fb7 0x15ec2ef83410fb5 0x6ec11d47db8436 0x165c05d80ea8fbb) (w 0x1f5a3efc0f101f2 0x14841d6840f0efe 0x76c3df47e189fa 0x109435f84268f7f)))) (q (q (q (w 0x2a43e185968d7f 0x2cc2cb47e38146 0x3d43d986e28fcb 0x1f9e02e80ec8f67) (w 0x3ee07880fb0abe 0x1dba3f4c05d01d5 0xcdc1ad857b01f6 0x3c4243836e8fd7)) (q (w 0xbe42aa876f09f2 0x17c43f585e3090f 0x1ecc3b747eb866e 0xcdc1ad857b0f67) (w 0x1fbe158830c8fdb 0xd7c1ae839104fe 0x15ec19b87b286bf 0x1fac2f287ed06be))) (q (q (w 0xed41e7435f8bd2 0xa3c19947b38502 0x9d421f85428fd7 0x1fc62d7876e8fdb) (w 0x1fce1d6840d0f61 0x13cc3f8835101f6 0x106c0fe82f704e2 0xf6c15c842d08ba)) (q (w 0xf3c13f854307ae 0x1fb419982810512 0x17b42f585ef076a 0x135c27e850d0a5e) (w 0x179c2f484950aa2 0xc9c2f884450bc2 0x15c38b40fb86be 0xa141e7471780b6))))) (q (q (q (q (w 0x1dc22a847d07ae 0xed420d8421085a 0x10840e5843480ef 0x1dc27147f58836) (w 0xf42f685eb055a 0x1434297836d06de 0x154419e833909f2 0x17842f384870aaa)) (q (w 0xf62f882f90b5a 0x3c42ef878b01d5 0x3e43f285dc80ef 0x1f6c2ed85df035a) (w 0x108403b842d08b2 0x7f43d840778836 0x3ec01e85e2855b 0x1e8c13f403d86be))) (q (q (w 0x121e13c87ee81f7 0x1e923d1c7b50bc5 0x1e961eb8455085a 0x143429785e30f46) (w 0x17c42f683b50aa2 0x90c3bf87928f47 0x135c3f084630816 0x3dc1d647b187f2)) (q (w 0x165c02e855f05d6 0xc9c18682df072e 0x1ed6140849509fa 0x43a3d8c4950f61) (w 0x68c0f985db0266 0x10b4228841b083a 0xfec1fe83e70f62 0xaac15883f104fe)))) (q (q (q (w 0xf44141812d0f6a 0x179c2f483d7079e 0x1544297850d076a 0x4ce2f8854f0a2a) (w 0x125427e84d70fe5 0xf3c2cb877d03fa 0xc9c18687b5072e 0x1e221f3c5510a1a)) (q (w 0x11f43b781670efe 0x16b42f082850652 0x1f6c2ed416782b6 0xf3c1ee8407021e) (w 0xa4c0ab84e302ce 0x9fc15483fb07fa 0xac416b83f107ee 0xbec0d183e70556))) (q (q (w 0x10b420d841d05ea 0x1fb4099845508ba 0x17842f385e90bde 0x143424a84fd076a) (w 0x153c28a85510a5e 0x17942f587a30bda 0x1f7c3e3410f8be2 0x177c20e85db0f16)) (q (w 0x115422e842d0fb6 0x1dc19483cf07ae 0x43c17083ad0752 0x154427e850d0a5e) (w 0x1e8c2f683b5092a 0x17c401e85e50bd6 0x13bc143403d86be 0x10bc1e88271003e)))))))) (q (q (q (q (q (q (q (w 0x1e541ec82e705c6 0x17842f385ef0a1e 0xea42a8850d0bd6 0x17ac24a84fd076a) (w 0x1eaa03bc3270be6 0xcdc2f885eb076a 0x1de2f885f300ee 0xff4208817107e5)) (q (w 0xf4427481470236 0xb8c2178431089e 0x17bc3ca83d905ce 0xed42d685e10bce) (w 0x143424a853f0a42 0x17ac2a785150aa2 0x1dc29283a9021f 0x17b42f9849509fa))) (q (q (w 0x9c427740778be2 0xf601e80768267 0x1de0cd819f0911 0xac41ba85d50f1d) (w 0x3c40764157886e 0xcc20b8c05d02cf 0x10e42124285860e 0xdb42f242938602)) (q (w 0x1c5c16f82ab02ae 0x1f8427c82eb0abe 0x10dc2f784950aaa 0x1094213808305e6) (w 0x150c1dd82a1054a 0x10dc22a815907ae 0xcdc01e85e90be6 0x7c14341578fe2)))) (q (q (q (w 0xfb428782d787a2 0x13bc19882f306da 0x179c20783fb04e2 0x17bc2f583d90bc2) (w 0x155427c84950a42 0x3ba17dc5510a1a 0xc1c1b787170146 0xbac2af833105e6)) (q (w 0xd1c2f6833f05f6 0x155427c85ef0696 0x179419b84450a4a 0x55c22285250ece) (w 0xf601e87f1066e 0x113a04cc2c70131 0x13a429c41578d52 0xd7e18487c885f7))) (q (q (w 0x119a1b6c31b061d 0x7c1e743758592 0xfc4114840707a2 0xed408787f506ce) (w 0x14542aa84f90bd6 0x1544286854f0e62 0x17bc17384e90a72 0xe2c1c485e10bce)) (q (w 0x13f41d785ed007a 0x8a62f285f1092a 0xd9e1d2834b07fd 0x143c1e787a50be5) (w 0x153c39883b5066e 0xea62f585510a1a 0xf441ec832f0fe9 0x139429c8287003e))))) (q (q (q (q (w 0xa0414a84e309d2 0x17842f385ef0752 0x178c01e83890716 0x153c39883b5066e) (w 0x17b42f585510a1a 0x7e2f285f10452 0x9941b987e30d0d 0x12542aa84d709f2)) (q (w 0x90c3c942958bbe 0x153c39887f4865f 0x14e42f585ed076a 0x8a419f833d09d2) (w 0xe2c1c4801f05f2 0xf42f085e70bca 0x2fc3a9401f8be2 0x102c19784668453))) (q (q (w 0xdf415583f107f2 0xcbe1da838705e6 0x106c18c82fb0fe9 0xaf408782e7065e) (w 0x13f428a8731075e 0xed424a854f09ae 0x17842f385ed0bde 0x17c42f5801f007a)) (q (w 0xb5e16b83ce821f 0xa2428785430be5 0x106c16f842d0502 0x17a419882f306f6) (w 0x1024156845c865f 0xfc419483cf07ae 0xc3429c82ab0fea 0xcfc19e87ed09d2)))) (q (q (q (w 0x179c2f485e30a4a 0xed42f783370bc2 0x1742156c5eb0be2 0x10b42328461059e) (w 0xcc419782f30836 0xaf41bf8229055a 0x135c28a87310a1a 0xed424a854f0aa2)) (q (w 0x43c19b83150bda 0xe1c2f8801f0bd6 0x1e542f9401f807a 0xb5a087c42d086e) (w 0xd9c1db85210a12 0x8a61ec834b067e 0x177c225820f0911 0x11843ce842d0286))) (q (q (w 0x103c1fc83fd08ce 0x154424a86950a42 0x16b42f783d90452 0x165c00f8417070e) (w 0x17ac27583a5071a 0xd2c27184e5095a 0xe2c1c485e70bc2 0xda41164229807a)) (q (w 0x68c2a7829509ea 0x109c12185dd05e6 0xe1c2328783084a 0x17bc1dd803d003e) (w 0x43c11485f2852b 0x1012114c01f086e 0x8a414a42ad84f2 0x103413342298bca)))))) (q (q (q (q (q (w 0x1a5426b83af089e 0x15542a884950a02 0xd8c1448334852b 0xac41aa83bb0876) (w 0x1d9c18187d906fa 0x7c01e83870bd2 0x61412d42bd8452 0x11943ce821d0f7e)) (q (w 0x1e3c0ac84590af6 0xcdc2928341086e 0x140c2ee421d8bc6 0x101436880a3046a) (w 0x109c12181850346 0xeec087846108ca 0x7c11482bd043a 0xcaa00fc03d070e))) (q (q (w 0x16bc00f403d85f2 0x43e2208458803f 0x8ba10ec32308ad 0x1e1400f42298926) (w 0x96e054836e803f 0xaf624184b302d1 0xe1216bc0af0b65 0xc16182833505b2)) (q (w 0x46a186c2150c15 0xcbe0bc8213039a 0x120a16bc0b105ad 0x10021aac1910326) (w 0x64c08d43638586 0x2c2d941918322 0x12221b3c601001a 0xe3426243698426)))) (q (q (q (w 0xd9e003836686ff 0xc8e191831b0849 0xc2a1d4c2550479 0x2041be43e78636) (w 0x2f42d9437d8706 0xbec0e843f18182 0xbee300836683a3 0x13621b3c1bf0475)) (q (w 0xaa2203c19707b2 0xe441c282d905aa 0x1d0c20d42d58702 0x90c11742d98a6a) (w 0xb6616c84670926 0x1036147805b05bd 0x116a1c8c3910701 0xb3c16c442f885a))) (q (q (w 0x12e4245846685b3 0x1146260818a8873 0xcd4198829f0721 0x122e26182668723) (w 0xb321b6c36d0665 0xb361c28383063a 0x10aa259c3030855 0x1306181842503b2)) (q (w 0x10aa261c1730e55 0x130618184c10382 0x13fa26cc2490055 0x26c08444e3869e) (w 0x13be215865c89cb 0xd62245c2050915 0xd6c07683310102 0x81c2c3865f01d2))))) (q (q (q (q (w 0x3b227ac6bb040a 0x1f9c2b444ff8e42 0x1d3c27a84ff01fe 0xd64030869889eb) (w 0xaa27fc0ed01d2 0xe7c27f85fd09ea 0x1d8418d833289eb 0x92425b44ff851e)) (q (w 0x2d42db851f02c6 0x151407f80e9018a 0x13d42368753001e 0x18402e805f009a) (w 0x13d402e87550e1a 0xe5c2cf44f58056 0x192c0b184b70492 0x14260ca846d0702))) (q (q (w 0x1d1227ac4f501d9 0x4dc2a28163076a 0x14bc17984208a1f 0x1ce414084cd066a) (w 0x13b40b183b50a1e 0x1c142d981ad0a8a 0x16dc38284c109f6 0x30c05f85110232)) (q (w 0x7d2260c0a3018a 0x504090814f038a 0xdb419a450f83aa 0x143c2fe87470502) (w 0x28c20b86590e9e 0x3041cf86130bca 0x61a288c4c10df2 0xbb42b481990872)))) (q (q (q (w 0x1a3414e827f059e 0xcd419982df0602 0x17940b186550146 0x58c26c822e8603) (w 0xaa21cc39f0bca 0x1b4c0c384d9832e 0x58c09b8439099e 0x28c32c865b0e9e)) (q (w 0x2c42d0839f0bca 0x304260839f0c26 0x7f4363802a8a4b 0x3c40fd81f90346) (w 0x11fc1e945358146 0x13d429a812d0872 0xcb42a144398146 0xf6432f8437084a))) (q (q (w 0x195414082890872 0x10e61cf874f0cb6 0x9fc0fd82cf0ec9 0xc04346829d025a) (w 0x10ec19a833305be 0x19641dd865b0872 0x144432e85250bfa 0x19541cf85a10c26)) (q (w 0x1be406080470162 0x4c439543018982 0xeec27744398272 0x17942fe87510e8e) (w 0x1a3c19a8281073e 0x1d3403f80810e9e 0xc0605184c10602 0x10b421b85190cbd))))))) (q (q (q (q (q (q (w 0x344015856908ca 0x33e1cf8103019e 0x81c21381bb0bf9 0x197c28c8407085a) (w 0x11b4031810906b6 0x179419b84f501e2 0xe7221dc02b073e 0x11fe232846305a2)) (q (w 0x101a260c427046a 0x15a40828587042a 0x3c4236802b0876 0xe7c2f2833709ea) (w 0x32c26084370cbe 0xeec32d874f019e 0x13fc0028003061e 0xa3c19983370ec2))) (q (q (w 0x32e1cf84f50602 0x58c1f7841b0c3d 0x8bc392841a819f 0x4dc1e685f50c12) (w 0xe3c09943cd830e 0x14041ea83b1050e 0x17d42cd8533026e 0x58c1f780cf0c1e)) (q (w 0x11b436986a5079a 0xed420d4133877e 0x33c11782878c3e 0xf6c09984cf0a62) (w 0x66423687410826 0x61c09b85f4819f 0x4ce24986e7045e 0x14ac0998163050d)))) (q (q (q (w 0x66406785290a42 0x8b4392841e819f 0x181430d867d035a 0x106c392822c8267) (w 0x1774143c3b5035a 0x15821c7c5db0be2 0x33c2b88563050e 0x7140fa8133071e)) (q (w 0x90c0ef842d08a6 0xb3c23384610a4e 0x1b7413f82b905da 0xc9c07882e1066e) (w 0x13fc00880050146 0x2d4062833305e6 0xb7c14e83770606 0xa3c3b080cb06f6))) (q (q (w 0x107a067c4f50602 0x7d42978603035a 0x114c11781c5099a 0x149c121842d03be) (w 0x58c167846708c2 0x19dc30c867304fe 0x28c06785eb0cc6 0xbcc19984ff000a)) (q (w 0xa741bb8303018a 0x1d84065837b05be 0xb62067c301051e 0x187413f8163076a) (w 0x19ec33a85ef0d02 0xb7c14e80cf0cd6 0x314181837b06ee 0xbcc27f80a30196))))) (q (q (q (q (w 0x32e180828f0ec2 0x107a067c20b09c5 0x1b9c0c341338e62 0xa1e1cf856883bf) (w 0x1e6a14ec1ad03cd 0xe7c2fe42b9832e 0xb661cf865a859f 0x1caa176c39f0cb9)) (q (w 0x3ba180c26f077a 0xa8419940cb8196 0x1c8c210438f854e 0x12e428a873107ee) (w 0x1ea21e6c3b50e76 0x58c1e643ef866e 0x6b4296818a879b 0xed4167874b026e))) (q (q (w 0x664176868f0b2a 0x1d443a783070106 0x1e5c16c8359050e 0xbcc030805d009a) (w 0xa1e06582dd066a 0xa1c18286d10b89 0xb7419a83330636 0x18402f84f501c6)) (q (w 0xe1c06742cf8196 0x16cc27685790a7a 0xe0c382800f0a0e 0x3c416d8287060a) (w 0x17402f84f501c6 0xccc1ab80cb00c2 0x9cc13b82890ed2 0x6b41e640cb859e)))) (q (q (q (w 0xa1e06586d8819f 0xc7c03e81e10111 0x124284846901c2 0x2d4080839707f2) (w 0x127c2cf83f500ca 0x12fc12182490a2a 0x58c0c484b70972 0x3c423682ab0c96)) (q (w 0x2d41cb83828093 0x7860b1864a80fb 0x167c167c249096e 0x1bf4015804900fa) (w 0x1aec27a80f108da 0xa1c0cc83a10196 0x1bec35d404985d6 0xe12024c0490196))) (q (q (w 0xb6607182db0aae 0xb541c383370761 0xf5c2ae80830702 0x14840338741005a) (w 0x12fc34b849f0a02 0xbac0cc864708da 0x4dc324402d8742 0x6641d0802d0316)) (q (w 0x17ec02f80e301e2 0x12403086d505b2 0xe8427a86bb050e 0x33c324402d8196) (w 0x192c2fd83090c9e 0x33c16d8384819f 0x1b5416c802d0dfa 0x13d402480e300c2)))))) (q (q (q (q (q (w 0xe8414380cb0d76 0x3c423682ce805b 0xa1c0cb80cb09ea 0x12437d86108093) (w 0x174081802b0b3e 0x1aec27a802d0ace 0x1f14016c3a10196 0x12606586bb018a)) (q (w 0x135c26481e1045d 0x2d42cf824904ca 0x1aec078846d0146 0xe8426c80490dfa) (w 0xac06584f5050e 0xae016804d01de 0x124c0c381f10455 0xe84326402d8dce))) (q (q (w 0xa42015c02b0196 0xed420e4049853e 0x33e3a4801e8197 0x110a071c4cb0955) (w 0x7862338463064a 0x1c005800d0d9d 0x2f407742878c56 0xa7e04d80ec8523)) (q (w 0xb3e05e80c10d9d 0xc2a16ac1050949 0xa8c0b642d9863a 0x119c0c1840485db) (w 0xbb61768279064a 0x118218fc7d508c1 0x9ec13e83c9073a 0xa7c19943258796)))) (q (q (q (w 0x4540fd8029004a 0x8de02280bd046e 0x1c1214fc0af01d1 0x8f21acc05500b2) (w 0xe7606080eb0082 0x10121d0c3b50c05 0xb46231846505a2 0x115c22c82a70f21)) (q (w 0xf361ec84108763 0xd404f4405832e 0x118623d84e08877 0xf9a231c02b0b85) (w 0x58c1f9446d86a6 0xe6c12c846a896f 0x11ec102877288d7 0x1a9c23744b981fa))) (q (q (w 0x44c0fc44c1876a 0xcfc1a085928993 0x13361a785848997 0x76421180830389) (w 0x132c26686508847 0x7ce0ec81f28997 0x10aa266c3410b21 0xcfc31a44cf8776)) (q (w 0x30405e870489b3 0xf1c1b0845489c3 0x9de13b83cb04fa 0x151a271c3c70f21) (w 0xe8c01e44ef801a 0x4460888300807b 0x1eba180c4710809 0x9f43f643a388f6))))) (q (q (q (q (w 0xec638d83b084fb 0x1aaa202c12708d5 0x42c21c446b88e2 0xf7e1df83de8873) (w 0xae20d3c719034d 0x11e420342b988f2 0xffe23883fe880f 0xada27ac2490a95)) (q (w 0x1a8a1bcc04706f2 0xed41e8450982f2 0x1466001879e8a23 0x502292c07f0389) (w 0x115a0a0c1c5000a 0x7642924527886e 0x1672292c0ef03ea 0x1ee4074452981ea))) (q (q (w 0xf9628983e48a57 0x144e33983d90cfd 0x1c005800d0a79 0xf8411d452d8ce2) (w 0x14c617c841a87c3 0x1c005800d0231 0x6cc27743c5878a 0x2c00681128a67)) (q (w 0x109618184248a6b 0x7d205dc0bb0705 0x14cc0fa45398376 0x1dc2754545827e) (w 0x157e3eb83f28a8f 0xb440f082ad0885 0xab601281f883c3 0x8e2145c28b05bd)))) (q (q (q (w 0x6cc0f044438372 0xd14047850a83c3 0x94411d450b8416 0x15ee3dd84288ad3) (w 0x165600680070229 0x165e2fa81630c09 0x166e28f838d0b81 0x12aa239c4730d3d)) (q (w 0xc0c1c841df83be 0x61c01c84c28723 0x65c13244c38316 0x16b60d581ec8b43) (w 0x11922d7c02b0aa9 0x16de321859f072e 0x17061e583c708a9 0x17163ab86870c61))) (q (q (w 0x47a2e8c2070ee5 0x8541d1411f824a 0x176e01584948bab 0x4f22eec0b301d1) (w 0x4f60c38189002e 0xda200dc01b0275 0x9943598247048a 0x2cc3e1413b832e)) (q (w 0x4f418c854086d3 0x1b9c1a384b10ede 0x91c25584eb0906 0x83c13281630276) (w 0xfca09dc6b30426 0x2c436d413d8a2e 0x8a611484aa8a83 0x179621585cd0615))))))))) (q (q (q (q (q (q (q (q (w 0x10d212dc38d04b5 0x12c424143138626 0x179e015854e8963 0x98a2f4c02b0955) (w 0x118c13345eb88c6 0x17b6015850288c7 0x140a309c43708c9 0x9342414655835a)) (q (w 0x198e1c6869c849b 0x6341ea8163076d 0x128404a8015003a 0x6940d58355095a) (w 0x4dc0f381eb053a 0x2560b180e2803b 0x14342ea801d04c1 0x154426f86e7098e))) (q (q (w 0x1944374847b0956 0x189401585bd0c8a 0xe8c00e40e38bf6 0x2520d2c47b04c2) (w 0xecc384864b0346 0x10dc22b83d707a2 0x17ec2a8850d026e 0x6b404a864a8357)) (q (w 0x6940fe81ab0c9e 0x137c37384c70a1a 0x16f432284ab0aa2 0x38c2fd847b0056) (w 0x192431285e30c22 0x1074189842081c7 0x12b429d812b034b 0x10ca095c4830912)))) (q (q (q (w 0xd3c26984610632 0x64c244853b003a 0x1b1414e8225030e 0x1b9c26386950a1a) (w 0x11ec09b84ab0aa2 0x1ba43248245048e 0xac31280e30ca2 0x16f430885fb0bc6)) (q (w 0xeec35f401d8c8a 0x10dc3098399072e 0xc5c18c84c48357 0x107c21684350b6e) (w 0x89c00a848500ea 0x61c0c5853b02c2 0x97c12e811b0912 0x6b414e81ed0406))) (q (q (w 0x1b9c26381ab0c9e 0x4dc2a784ab0e62 0xac2de86450c6e 0x914123824308f6) (w 0x192422282490b3e 0x184431280e3003a 0x3ea00ec5e30bf6 0x1d613a82790b92)) (q (w 0x702071c15d030d 0x13cc1a841ab8106 0x58c11541c184e2 0x8ae1da8420844f) (w 0x1b02138c2430a95 0xa9c1cd4275892a 0x9e637b85270c26 0x11041f582a708b1))))) (q (q (q (q (w 0x75c16843138f96 0x9c20ebc1250882 0x7da138c47b0056 0xc5c21941f7825a) (w 0x10021a8c44b089e 0xb9c09d43998f5a 0x100209dc6c105c6 0x14fc09d43b7857e)) (q (w 0x65c23d849509ae 0x9c60cb82708277 0x692200c47b0a95 0x10e424481b10a76) (w 0x1af40c381470076 0x1cc4369826707ee 0x153c23784d70a2a 0x18dc32783b5092a))) (q (q (w 0x10ce0b185bd0c8a 0x1d430983970d7d 0x9142cf8433086e 0xeec2a582470492) (w 0x65c22286470c92 0xb4203ac64b0c9a 0x65c20042d18882 0xf6435784148803)) (q (w 0xb5401f86ca8867 0x110614f80e901da 0xed42a7851507ed 0x18dc09d864c8897) (w 0x740f185bd0c8a 0x178c30886510056 0x65c326413b8c96 0xac2f1847b0a96)))) (q (q (q (w 0x1842230c2430c4a 0x4ec2f1846100ea 0x1d6312847b0056 0x167c2c284410acd) (w 0x3c407c80fd01fe 0x1e0203ac62500ea 0x4b40fc413b837a 0x118610385988883)) (q (w 0xcf419c82e509d5 0x80c0ce826685cb 0xce61a08580833b 0x115c19082a706c1) (w 0xc342be432188b2 0x1d6c2c0430d8e6a 0x2c2ca433d8e6a 0x12b621b86be8943))) (q (q (w 0x46a262c1370dc9 0x994109820f049e 0x8e2269c1970d66 0x81c2b043e187c2) (w 0xefc22444f38ae6 0x91c08d44498786 0x152c274820f0426 0x7e2174c2e90e3e)) (q (w 0x99c2cac12d03fa 0x122417245b78316 0x13dc15d837085cb 0xaee1c5854f0d3a) (w 0x15a2025c04b01bd 0x12a06fc00b0a66 0x95c06e404b84b2 0xe2c3514087810e)))))) (q (q (q (q (q (w 0x95e39b867e81bb 0x174212cc4bd0319 0x156a25ec475032e 0x392299c0f901fe) (w 0x3fc2a540e580b2 0x11842d5455b88f6 0xbec103852c88c3 0x1d543bc85068ad3)) (q (w 0x184605887788b93 0x119a27ac0f909e9 0x342834647872e 0x13d2005c00b000e) (w 0x2b4242400d88f6 0xe342ce40ab8156 0x13d610d81f8815b 0x19fa328c1370a21))) (q (q (w 0x19ea343c62102c6 0x119234cc61d02c6 0x3f431843218642 0x19ac00546a78b1e) (w 0x43e10b810e8017 0x169a145c2b70515 0x1c2207ac58f01ea 0xa9c1f544ef89de)) (q (w 0x742293c5270dee 0xb9c16086950632 0x1dbc2a883d908d6 0xf640ab41d188e6) (w 0x1aa61ec873e8d2b 0x5060fa814103f1 0x152615581630a91 0x1932355c2b50991)))) (q (q (q (w 0x1bba1a0c58f0682 0xab426446af8162 0x17e02f80ee8d77 0x96a163c2c706f1) (w 0x40c2a0425b873e 0xe7e23c86b286f3 0x1aa21e6c4710799 0xefc1f246a988e2)) (q (w 0x15ee0df857a87cb 0x134a1ccc3c10731 0x11d42e844d388f2 0x1e9c013836c88eb) (w 0x17460c184a086db 0xe0a1bfc0a906fd 0x5f40b646ab8d56 0xfc29586ba8d67))) (q (q (w 0x45a295c0e901da 0xcfc29646bb8372 0xcfc326452d8de6 0xe3432f46bf8d06) (w 0x10c621883de8d8f 0x1b82203c215080d 0x1a3a2ddc1bb0b76 0x41425746d18372)) (q (w 0x1b5c1bc84ec8dab 0x141a2b6c5a50ada 0x10cc2b646d986f2 0x3c41d380f901fe) (w 0x94c06f43a7832e 0x154077456d847a 0x3bc36887008dcb 0x5ac06f46e9859e))))) (q (q (q (q (w 0xfe423440df8ada 0x10b41c382430602 0x11ac3b7854b0a42 0x4222b6c197092a) (w 0x3a402a80410752 0x5ac0f043a981de 0x90c0b5c23d0476 0x16ec00f81970a96)) (q (w 0x1aec11d41e18dd2 0x78436887048ddf 0x138637181e189c2 0x30405e80b30a3d) (w 0x78407c84e10a3f 0x90c2ad41e18dd2 0x1de42e4856f02d6 0x16ec0f080090c62))) (q (q (w 0x1b44283416b8752 0x141a0b5c1e102d6 0x5ac1d4c0c1017a 0x1a44200416b83c2) (w 0x83c1e0850883c3 0xb8c344868b0426 0x1b04286839f0602 0x154420084d70a42)) (q (w 0xd2c1ec8197092a 0x9d21e0c56d068e 0x1742b244e1832e 0x3bc24a85210d52) (w 0x7a284c62d003e 0x1a8413a455b8782 0x156c0f081970f86 0x1b8c00f850902d6)))) (q (q (q (w 0xb7c3d9862e84eb 0x188c23981d105c2 0x154428683d90c52 0x103c1f683fe8a13) (w 0xf641b9836f074a 0x143a1b7c34b068e 0xf3c1b786270606 0xccc198828105e6)) (q (w 0x142419b833f00ea 0x154429084f90a1a 0x18a431184950aaa 0xfc004862d07b2) (w 0x1672023c0a3008e 0x18ba1b7c38d015e 0xdbc313837d0a92 0x188c3b781d1070e))) (q (q (w 0xdbe2a785150c52 0xcdc19f833100e9 0x1b3c040836f06e7 0x18b4306801f008e) (w 0x11c01f8166808f 0x7f4078852a86df 0x1b3c040837302ae 0x18b41ec804706de)) (q (w 0x13a421e839e808f 0x91c122838905ce 0x1dbc23982bb09ae 0x195c1b7c4950802) (w 0x198431c85c70146 0x9d402383c10c32 0x7821f6c16b003e 0x11c1e083ed0172))))))) (q (q (q (q (q (q (w 0x2e600f816b04ea 0x109411884910cad 0x143c0b181a30772 0xbcc1dd86730d1e) (w 0x138403a83a50662 0x186405c8337067e 0x11c051801f0782 0x2e6004816b04ea)) (q (w 0x198431c85c706dd 0xdbe00f83c10c32 0xdbc32b80b703c1 0xf04276808106e6) (w 0x5ac13a80470146 0x59c05bc0b9003e 0x7a01fc275007e 0x7c411640b9874e))) (q (q (w 0x1b9c249872d0316 0x1a5425581fd04be 0x59e02680ff032e 0x59c27680af0b49) (w 0x3e407880a301da 0x2dc00f80b9007e 0xfe0b58275008e 0xde42b7875705d1)) (q (w 0x1dbc16086b50712 0x19a431e85cf08e6 0x11e32d849509ae 0x1724080800d0b4d) (w 0x3ba05bc69301d2 0xe1c021c3830086 0x7c05b876f008e 0x5ac004861d0c62)))) (q (q (q (w 0x73c0c840b7807e 0x3406684e904c6 0x1ad41a3834b0492 0x173c05880470b4e) (w 0x128c26b86690c7a 0x28c32d82bb092a 0x30c30e8631003e 0x11e0b5803f016e)) (q (w 0x15bc2c782150e3d 0x2de07487c30202 0x17543ab81050b1d 0x2dc2d38249001a) (w 0x18c424a84d701d2 0x2bc35a40b78c3a 0xdcc3b780b9817e 0x11c28380b70102))) (q (q (w 0x11e01f816b003e 0x169c2b7829f0db1 0x11c07880f901fe 0x90201fc03f0c62) (w 0x2b431340478372 0x2de1cb8380815b 0xfcc0d283fd0f81 0x56c342867f076a)) (q (w 0x8f40e681a30376 0x1cc4121839f0476 0x153c20084d70a2a 0x50c33785d7092a) (w 0x17cc33c867101be 0x90c37740cd8d06 0x1a0c2f980cd0802 0xf741ed80dc819b))))) (q (q (q (q (w 0x1d8c20a869d062a 0x125429084fd05d6 0x15cc08186da81bb 0x19042eb865f01ba) (w 0x100412282470cde 0x65c310800d0b56 0x37e2f986350d06 0x16ac06f83970085)) (q (w 0x1a0c2f98197001a 0x33433c86210c6a 0x15ca021c03f0c6a 0x19042eb80dd0f86) (w 0x100412282470cde 0x65c310800d0b56 0x112a06ec6350be6 0xaac342867f04ae))) (q (q (w 0x197c1cb837d06be 0x65c00685ab01ba 0x14f431086350be6 0x19e434180cd0086) (w 0x151a021c03f0c6a 0x140c1738311038e 0x96c131876f0576 0xe3400680a90cc6)) (q (w 0x13e424a84d70492 0x1343af40cd8aaa 0x37e060804281bb 0x197c06680b10b55) (w 0x188433786410bae 0x18d402180df0186 0x14f206fc03f0d06 0x10c01f80df017a)))) (q (q (q (w 0x33405785aa8287 0x188433786410bae 0x14f431a86830cbe 0xfc0a1804301be) (w 0xfc06f853d017e 0x30429e40438086 0xde429e40cd817a 0x3fc2d58573053e)) (q (w 0x18d402180f101f2 0x170c38f4043807e 0x50e0dc855c81bf 0x10aa0b3c2f90455) (w 0x15720b5c1bd0aae 0x3f42ac4191822e 0x3dc2b241cf81fe 0x7da07bc5330b3a))) (q (q (w 0x1ab411641e183fa 0x7c626e84d104c6 0x1d820eac00503a9 0x7de00284ff061e) (w 0x17a115c00506d9 0x65c26d40c38186 0xff4351422d873e 0x19d409b86c48483)) (q (w 0x9fa12bc5ef0c0e 0xcf42fb425b8cd6 0x9e013833284bf 0x966015813704b1) (w 0xe8a13ac5c10a85 0x65c13042e9840a 0x11dc23d863084c3 0xc4607c85a6861f)))))) (q (q (q (q (q (w 0x1ae4318433d8c62 0xdb6361855c86bf 0x8fa1b7c0b30a99 0x4dc303437d82b6) (w 0xac2a843838cea 0xe9601587708747 0x148a1d3c3c509dd 0xeba1dcc7dd008a)) (q (w 0xac1d543af8056 0xdc601583708757 0xcaa1d6c02b0759 0xac360432b8056) (w 0xf6e015876e8783 0x1d8a1f6c02b0d99 0xac35b43ff8056 0x1096015869a881f))) (q (q (w 0x1e1a215c02b08dd 0xac00f443d8056 0x11be015869e803f 0x1302067c02b019d) (w 0xac3e744918056 0x128e01584b8892b 0x11aa255c02b0d39 0xac23a446b8056)) (q (w 0x11ce015847288eb 0x152a04ac02b0129 0xac33144b98056 0x112e015844a8983) (w 0x13120efc02b03bd 0xac15d44c58056 0x8a601582288577 0x12f2006c02b0019)))) (q (q (q (w 0xac20044bd8056 0x134601586548803 0x1a520e8c02b03a1 0xac0ab44db8056) (w 0x10e015804282af 0xfa06fc02b01bd 0xac14a403f8056 0xae0158432852b)) (q (w 0x1162219c02903f1 0x104a0f9c21703e6 0x13f429083ad058a 0xbac03342c585c6) (w 0xb8e1c3846880cf 0xeba1c7c38f07d5 0x114c29244698a02 0xf960a583e489c3))) (q (q (w 0x13b626f86e70b6d 0x117415084e303f1 0xa861ad821b0666 0x138e07480af09f5) (w 0x13ea277c61105aa 0x15c227cc05900aa 0x3e42d480ff09de 0x18cc07880fd0b22)) (q (w 0x36606c806a89df 0x1a3a21ec1630879 0xb1c16f43438686 0x142617c83a48a07) (w 0x10aa12fc30d04bd 0xa0c1e7450f891e 0x118c24784468507 0x65c23144478856))))) (q (q (q (q (w 0x4ce09985e68a57 0x1b2a299c30f0971 0x14f616a83790daa 0x16122a1c0f90c49) (w 0x150c2cf80fd0a7a 0x189229ec0750c4a 0x14f629e856701fe 0x150e2a680b300e9)) (q (w 0x87e22981dd043d 0x12aa06dc08501b5 0x145c21545478a7a 0x11dc17584aa8a93) (w 0x424d80528a97 0x2cc084803900c6 0x1a5c07780ed030e 0x122c26b808d0116))) (q (q (w 0x18dc2de85850572 0x65c23b804d0a7a 0xb542df80ea8003 0x151a031c291020a) (w 0x190a045c477071a 0x159c175808b0df6 0x42a1859f00c6 0x1342f185fb026e)) (q (w 0x1b2a000c625003a 0x41425782d5073a 0x1c2c10282430b0a 0xc3c3128197045a) (w 0x17ec09b853d003a 0xba00ec0010bc6 0x19c228814d0536 0x62c25f849f05d6)))) (q (q (q (w 0x13aa017c4770332 0x25c18a802f092e 0x11441d680130536 0xbac162806707fe) (w 0x14f431b864508ee 0x1a5c25f8501093e 0x4dc2b381990316 0xc540bd40138bc6)) (q (w 0xeb4032814d0536 0x19c1ff84510826 0x127c23b82eb058a 0x1a5c29084bf0a02) (w 0x7b40e381990316 0x12ec246801303d6 0x742b381990316 0x16f432281370002))) (q (q (w 0x178c2fd853d0c6e 0xbac1d640018c92 0x7623c852a8027 0xb42017c30f0bb5) (w 0x5241f14063824a 0x6000864c80cb 0xc741bb80810615 0x22e178847e80cf)) (q (w 0x3a204bc2490a65 0x94c005412585ae 0x15241fb400b84a2 0x5ee0cb8186829b) (w 0x77a0c3c05d0eed 0x66630f867d02c6 0x10ea05dc3970175 0x9542ec4107820e)))))))) (q (q (q (q (q (q (q (w 0x34606880d8838f 0x366036818102d9 0x32e32e80cb0cb1 0x13c40b6c30f0b5d) (w 0x107c17c80ca845b 0xc06486aa8197 0x1c6c10d82768537 0xb4614b83e484ef)) (q (w 0xbc60a787290941 0x1cf2185c5270281 0xa4370431d81e2 0xe5e01286e086ef) (w 0x5fc17883c50de1 0x76c0a781bb0dd6 0x6ec0fa81fb0fba 0xbc600285ba82ff))) (q (q (w 0x7741e58253000d 0x7ec0fa814f084e 0x19c233439d8376 0x8dc11040678eda) (w 0x174403387eb08a6 0x53c0bf839d0a46 0x109c0ee83cb03f6 0xee2033c1bb03ea)) (q (w 0x19c089853504a6 0xf2c0fd814f05e2 0x7d41dd842703ba 0xbb435841138376) (w 0x840ef85c500da 0x1a3c0fd8343025a 0x56c022817d0302 0x7c187823b0472)))) (q (q (q (w 0x59c3134045824e 0x18bc31686250c66 0x5f61c98486829f 0xeaa0eec2b105bd) (w 0xa6c2644237867e 0x9fc1a9828c8537 0x4fc10c81f8851b 0xbc60cb869885db)) (q (w 0x16821a1c0af0f85 0x11dc009439d88f2 0xb1623b82c48027 0x1b5a0a1c0090285) (w 0xc3c02143b9800a 0x1961df80648087 0xfa015c4710055 0x11ec14a403f88ee))) (q (q (w 0x9961878264852b 0xc4a1dfc47109b5 0x111401f4313842e 0x104013811c807f) (w 0x108c1d840278ed6 0x1cc40658710823b 0x85431040cb8266 0x82c21243c58afe)) (q (w 0x18c4103868287c7 0x6143c743e58c0e 0xf7c03241858c26 0xf7e08184a480cb) (w 0x46c03b821104cd 0x1de0e084e909d6 0x27e0188105013d 0x107e040807f0d91))))) (q (q (q (q (w 0x1d2211c7550971 0x10ee19b833f0ece 0x11460de8307099d 0x8a2238c43702b1) (w 0x59c33a422982c6 0x1934340865b0cf6 0x11de0cb841282cf 0x80c1aa80e30905)) (q (w 0x2442d640e383fe 0x52c0a383d08123 0x17040ed83a6828f 0x76e30986f708e2) (w 0x1602046c08d0221 0x1862088c57501f2 0x18121d3c61b076a 0xcfc23743a18742))) (q (q (w 0x11e60b184e687a3 0x124414087bb0669 0x17dc187801f026e 0x1b3a23dc62d0c5e) (w 0x8ac23d848380be 0x11ee0778365082e 0x8ac02081430229 0x3bc1b2841708f6)) (q (w 0x9402384828457 0x1f44380402581de 0x382012c0ef004a 0x47c044828d072a) (w 0xab404d84e50636 0xd6436780270f4e 0x6e40d982330302 0x8ac313855d0ed6)))) (q (q (q (w 0x3a431980250082 0x9631580ef02fe 0x76a013c3030f4d 0x3e41f64041830a) (w 0x22605a80e8808f 0xc7c06284e10551 0xe1c056817d01f6 0x3c41d783db05c2)) (q (w 0x18ac39e83df0eba 0xc3c2ed84fd00b6 0x1f2c14380210052 0x4fc1eb83d90c6a) (w 0x10ac352812d0a22 0x18bc3188633061e 0x115421684948053 0x18d401483370652))) (q (q (w 0x144424883d707b2 0xed43188625025a 0x10ac35286330c5e 0x86c19c4029861e) (w 0x10d205ac33708ba 0xa1c0b784890a76 0x72c18b82750eb2 0xca424a8421085a)) (q (w 0xf5c28883cf0262 0x18a422281f3016a 0x18bc1da85df0b72 0x10ac35286330c5a) (w 0xcdc18785e70e62 0x31405640b589b2 0xf6c1ef81d50eba 0xa405a830f063a)))))) (q (q (q (q (q (w 0xa631286cf0c5a 0x10ec1c380410c69 0xebc25582b7066e 0x1b420580f10596) (w 0xaac0c783f500de 0x4b401086df03be 0x18bc0b1863100b6 0x176c27e85df0c1a)) (q (w 0x1b6187842b0a2e 0x7ec05181a30879 0xc3c03680b58eba 0x44c31785df0c1a) (w 0x2a41ef859c80db 0x10f405182cd0c4e 0xb4c35885cd0346 0x18bc1dd806d05de))) (q (q (w 0x1834315830f0bbe 0xbc27e406d8226 0x1b3c036802881c3 0x77c09680b48053) (w 0x177c036c5c502c6 0x2d6317860d061e 0x1b3a036c30f00d9 0x143c20a40b5816a)) (q (w 0x2d438186ce81f7 0x2b4284411f8052 0xc3c3ae80a30166 0x47c08986330c4e) (w 0x189401480b50d9e 0x2d61c386dc8053 0x7e206cc6b301b1 0x1dec200411f8dbe)))) (q (q (q (w 0x118a0b7c01f01b2 0x7f418e817d8eaa 0xc0028029061e 0x9cc152828a8303) (w 0xbb41f5418f8006 0x63e156818f07d2 0x194c33685310c89 0x63a0d9c3c3077a)) (q (w 0x179a0c7c7030302 0x57c2af40cb8196 0x1074210842d05fa 0xed40a38243039a) (w 0x190c32580df0802 0x159c324853d0c6e 0xc00280290022 0x10ac28b86a5003e))) (q (q (w 0x179c39881670366 0x460898703061e 0x1194163808b023d 0x2cc07884010486) (w 0x10b4045c73d0eba 0x7c0c080110196 0x59c00180050052 0x1c0c18785e70e62)) (q (w 0xcdc1ff40118226 0xfec19d41cb88ba 0x1a14180846b09a6 0x16a4045842d0396) (w 0x193c33e875d0166 0x18fc33b84ef0ae2 0x63c0b380110ba6 0x14014801f0302))))) (q (q (q (q (w 0x137c2d785010006 0x6cc2ed85210bd2 0x44c18785e70e62 0x460c087a10e06) (w 0x10c2045c1fd02f9 0x18f42e781750632 0x1754231844d0d02 0x137c10a844f080e)) (q (w 0xb042ed853f0bd2 0x16aa0c0c46f07b6 0x60432f838d07be 0x4400180050052) (w 0x606381830f07b6 0xa5417384e9065d 0x163c1c484010602 0x161c2c985770b06))) (q (q (w 0x11bc1ed82c10302 0x148400180050052 0x179c39881b30bb6 0x132c18e8703061e) (w 0x162c10a82948303 0x132c0c086790cea 0xc0028029063a 0x4416a8113003e)) (q (w 0xadc28183748303 0xc7435882df02de 0x1cc4129843f02ce 0xa418785e70762) (w 0x4402d8003000a 0x8429c87030866 0x7d40d181f90a8a 0xe7c0b340118302)))) (q (q (q (w 0x1cc42f484df0346 0x7c0dd830f0bce 0x1c0c00180050052 0x8600881fd063a) (w 0x842f582430089 0x440fe8217000e 0xc0028029061e 0x460c0831d05da)) (q (w 0x4600882770301 0xec4010c1d90615 0x86c27a813f03ea 0x8422c40458022) (w 0x8720b3c1f50022 0x115a0b7c36107d6 0x59c0b782a70042 0x86022801103ea))) (q (q (w 0x65c30e83df06bd 0xc3c0be85eb08c6 0xa401081fd003e 0xc740088003000a) (w 0x13c4195402185da 0x264164878e808b 0x1d841ab871b06a6 0x84170811f0fd6)) (q (w 0x96c175856a82cf 0x59c0fb82b104fe 0xd5c27f82e1023e 0xc3c23780210fd6) (w 0x22c01087eb066e 0x77412d408b861e 0x118c237819705c2 0x13fc0fb833706ae))))))) (q (q (q (q (q (q (w 0x16c18787eb051e 0x11a202dc0210116 0xe7c20684dd05c2 0xc13d866b056e) (w 0x103404c8184823f 0xc0c08f80070d62 0x1d8427f833706ae 0x86402d80210fd6)) (q (w 0x22c18781fd042e 0x7e408e81f480b7 0x86010808b8ec2 0x119a04cc05b0e35) (w 0xd4c20182530726 0x7e43f581f70a8a 0x26401080110a72 0x2b2010c01f00b6))) (q (q (w 0xac41648007080a 0x103410b821908a6 0xf6c03682e10116 0x7c187860d08de) (w 0x1fac1a98357066e 0xc00280290c56 0x1592003c0210c5e 0xac417082eb081a)) (q (w 0x1c03381f708de 0xcdc318830f0776 0xa431587eb06a6 0xc7400180050042) (w 0x15941ff8630800f 0x1794040817e8043 0x11ca02dc1bb0eda 0x13ea033c197088e)))) (q (q (q (w 0x13e416a80eb0182 0x14ac2f8406d895e 0x18cc10a80fd061e 0xc6414b80648117) (w 0x10940ab81d302ea 0xebc16085eb08c6 0x18fc2e980e10756 0x18cc10a80fd061e)) (q (w 0x1962c8808b069e 0x16a430f82b50175 0x1bfc127824709f6 0x18243278077000e) (w 0x13341a684d7058a 0x128c10683370692 0x14ac20083db0bb6 0x19b431f85d3032e))) (q (q (w 0x164407e830f0be2 0x19434086850c66 0x6642ca86088117 0x18cc07e84a304ce) (w 0x17c418785e909be 0x56c221829a8133 0x7e409681df000e 0x90c3198197070e)) (q (w 0x182404c830f0be2 0x14ac20084a303fa 0xc3c2f88681032e 0x1a14319859101fa) (w 0x1a02032c08b00ca 0x3f42f882050a56 0x22e2c8830f0c66 0x2660b9844102f5))))) (q (q (q (q (w 0x1b4c17384eb0912 0x84410683890716 0xf6c215846f03fa 0x174c340852b0802) (w 0xc3c2f8866d0c7e 0x2ee32e863301fa 0x135c162809900ed 0x176c0fe820d0da6)) (q (w 0x65c29584010856 0x17c4336863f0ba6 0xd2431980fd061e 0x1334340834f069a) (w 0x182403285910176 0x52c12040658116 0x123c07d84770532 0xde427140778856))) (q (q (w 0x22e03282d5020a 0x17c427784010d01 0xc5403b40998c66 0xbac162801307fe) (w 0x176c27e80df032a 0x22c036871280ef 0x2640328633020a 0x73403b868080cb)) (q (w 0x18fc2e9867d01be 0x13bc18785f10cda 0x1942b880990c66 0x1b616184a880cb) (w 0x9203bc0f90981 0x171435e4025859e 0x266071829c8117 0x2bc2bc80f10949)))) (q (q (q (w 0x73c08886e30162 0x38625980648177 0x181a05dc0bb0b01 0x192071c58f011e) (w 0xc3c2f440fb8d92 0x47618782608223 0x19208fc5130cf5 0x105c0e2414b8606)) (q (w 0x59e213806482af 0x1920b7c42900c9 0xc3c13341758d86 0x61620b81c28303) (w 0x1920c7c30f0755 0xc240324195886e 0x6ce18380648333 0x10420e1c30f0825))) (q (q (w 0xc3c1d641c5861e 0x6ee0dd80648397 0x1920dfc1bf00c9 0xc3c13141bd837a) (w 0x7661878414839f 0x103a0edc30f07b5 0xc3c1d141dd861e 0x83618785e683e7)) (q (w 0x192108c30f0855 0xc8c03242158526 0x866187846e842f 0x19210ec30f0921) (w 0xc3c24a422b86ce 0x90638480648467 0x1492129c7bd00c9 0xc3c285425b882e)))))) (q (q (q (q (w 0x98e18785ec84c3 0x192133c39100c9 0xc3c04a42738af6 0x9de3098064812b) (w 0x19213cc27900c9 0xc3c1a841b7836e 0x9fe187844a84f7 0x11220efc30f03bd)) (q (w 0xc3c38f428b861e 0xa3e18784c4851b 0x672149c30f0575 0x105c3e6419d861e) (w 0xa6618784d0852b 0x5020e8c30f03a1 0xc3c1bf4141882e 0x37e18780de8537))) (q (q (w 0x1920b5c16b00c9 0xc3c0f8413b8276 0x7de20b81f683e3 0xe9212cc30f04b1) (w 0xa1403242a5861e 0xa9e1b68064850b 0x14220eac41703a9 0xc3c23142a9861e)) (q (w 0xac618784ec855b 0x19215bc4ad00c9 0x1c3c03242bb8f1a 0xb1618785528587) (w 0x8da0a6c30f0299 0x44c0324237861e 0x53e20b814e8227 0x1eda0bfc17f00c9)))) (q (q (q (w 0xc3c09942c7882e 0xb261cb80648267 0x192165c37700c9 0xc3c21142cd883e) (w 0xbb618785ea85a7 0xf8a177c30f0879 0x11c403242fd861e 0xc0e22880648603)) (q (w 0x5f2114c30f0451 0xc3c033417d861e 0x105c18780ca80cf 0x10602080648197) (w 0x19202dc05b00c9 0xc3c03b4027804e 0x1de18783d080cb 0x1872183c4f30ac9))) (q (q (w 0x5440a0430986be 0x6d40de807b0142 0x43c0ab81b903de 0x28638285b280f7) (w 0x4f2087c30d0559 0x4ca09ec211076a 0x124c0d4822703a6 0xf6428841518222)) (w 0x2af 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14362787926),(3,16711606407),(5,103916399558768),(6,35738087718941),(7,657604719695413264),(8,117660295028871),(9,1585329197415661585),(13,10847144907794660253719),(14,508942495779250208),(15,46),(16,1585346239577718816),(18,968376736503873600),(19,986406525491798130),(20,963870935370252352),(21,544997684231667760),(22,1072111691360620170398830813226),(23,413),(30,12618090910408166268950),(31,100614307520625),(32,136903963377778),(33,16644497542),(34,1932092624492707862),(35,3394597262067920928797),(36,119311374540934),(37,8117346603139205382289),(45,8338910223695779127410),(47,1261707),(49,16711647413),(50,50033148305437),(51,4464621016580431929376),(54,269902968788146322503121567778),(58,14362820694),(59,66526292607008),(61,616559428421391619444459118707),(62,14698496157),(67,8117382631936224346265),(68,14698152093),(69,11142481997694742421518),(70,2008094739883495912427413026521098),(72,11437373171306787553299),(74,481918149437308975),(75,292766414593589277),(76,528169747171705617522616351590916162895906),(79,972861642084851847),(80,80273610948662),(85,122407096840672632358789126),(86,119857237172288),(90,1876061),(91,120410617389210),(92,85222017073245),(93,10200817688),(97,1794187),(101,981848498159411250),(102,1116995522328051832),(103,1396172513092231218),(104,66800826086393288456257672),(108,7674615729923577430152),(109,66496823744058005826723980),(110,14698045455),(111,292764765259038737),(112,1017933926738837618),(113,819738702582046743),(114,87971266175111),(122,85772108431393),(123,10470162465),(125,136903291977842),(131,7969898749689559416977),(135,9150404799259365212192),(136,432),(137,12550856818),(138,94018043199622),(139,98416089710726),(140,124804368777350),(141,14905419600110310195234),(142,11806425149670160793647),(143,16643866729),(146,819743103648841782),(149,503637843795665278203456558679590902759458),(153,63779392602162),(157,1017933924591100018),(158,517973337956999210),(160,6863017558368784285811),(161,102816619380883),(163,1612345298024603689),(165,120410953375858),(166,58830449360938),(167,13651572516919297179698),(168,4243233067197262110767),(171,108203325485551235583762470),(172,136905573990569),(175,2170465435547780508135207559380998),(179,134155586650226),(180,10994736881380184383498),(181,124257096065138),(182,428),(183,134154512908402),(184,1187873),(186,842271545871089778),(189,11142342363015744405542),(190,79169199734816),(191,102816619380850),(192,1441187618644951072),(194,819754100241612915),(195,1253521),(199,193520221224992),(200,842257802512646278),(202,16712114290),(204,120410684416114),(206,11806208971389213605905),(210,112443752355270242096021554),(211,9150548933140145455136),(213,950361788171845811),(217,118211661160562),(219,124257096343666),(221,102816619585650),(222,100617327632498),(223,102816350888050),(224,2434136767347830231678982132613144),(225,1657386792527724592),(226,1657386792527921200),(227,12550815901),(229,193520221159456),(231,1441187618913452064),(232,299615948062349129858532524064),(234,837770147146031219),(235,16711590067),(236,1657386792259289136),(237,6174736416),(238,30790016974870),(239,26391433527334),(240,100617259786279),(248,129361814499863264477052954),(249,420),(251,119861196939379),(262,416),(264,424),(266,1121520566459342962),(267,124259378307186),(268,5906235424),(270,517972787932479526),(271,1103501218134016168),(276,481918149437284378),(277,846779544618819698),(278,343),(281,63779392733266),(283,1585333595462623264),(288,136904365719666),(294,960671695881713977011655163933),(297,842274297670320242),(299,11437801047360073637938),(300,463901001343385614),(301,9039742366815723044979),(303,136351656902713),(304,4464580488031405129753),(305,32989308665882),(306,1441187618913386528),(307,1026941125993382002),(312,851242456342454304),(313,134152969150578),(314,136905573990600),(315,136903963148402),(316,9187505472788839506034),(317,113652751966364216383176756),(318,16711876821),(319,517972787932512298),(321,13208337187768711700553),(322,118761685409906),(323,98967590600768),(325,206716307021912),(326,11806208971939372072977),(327,463901001410535438),(328,12550561934),(329,50032946708506),(330,6936818044912748806259),(332,517946946456313882),(333,3357703783266283421725),(334,11437499272096421175334),(335,10738704531),(336,136903627563161),(337,16375980203),(338,50583642456090),(339,842257801975742578),(340,517964540790104090),(342,35737886392352),(344,130872971774374953070362638),(347,9187496482084272898162),(348,96718234826095207838384153),(349,136904365981810),(350,2150183023526277184971203076702218),(353,136904768684146),(354,11806208973589243494429),(355,6899902032168378056819),(356,842273745229897842),(357,896319142465953906),(358,136899600736370),(359,102814740168768),(360,297137347494756763937762803746),(361,79169199767584),(362,10268844167),(363,819741454247182390),(364,995415378779332754),(369,134156257820765),(370,16617155297192223428673112734328700945),(372,1441187618913443865),(374,35738154893344),(375,481917599077490714),(376,837705268107534379),(381,819754099772031030),(382,544999332492271641),(383,7718330432),(384,136903694557298),(385,118209782112370),(386,986406526230093967),(387,1116992772810154000),(388,102265051283517),(392,85769423691809),(393,136901480063144),(398,1105953),(400,9187577544676797251736),(402,15369715868),(414,10469900321),(416,117657945636953),(417,10537296017),(426,117269494144196338226946082),(433,1639371844329545772),(436,12550643857),(439,12550643865),(440,1558296054712582170),(441,115461204156505),(446,846779546229489707),(449,100063074705447),(455,15638126760),(460,33853944681719847509622818),(461,125359158263965),(462,11806425149670160719904),(464,100063276458038),(467,102262299713594),(468,102814740168816),(472,136905573728423),(475,1639371844329496620),(476,12282232979),(477,227),(479,544997684231733304),(480,124523824041323385426673696),(482,9150422813657874776121),(486,13577348635934797389872),(495,10537279623),(496,103366643826860),(498,136351656575033),(499,981904030141407378),(503,14429134919),(504,842273196279382070),(511,1585329197147226129),(512,508942496047685664),(535,1121523865061097589),(540,2089335797133173826439968242941962),(559,1103503417291456666),(560,9150404801458388541468),(566,75264044968212307621019794),(570,544971292731113504),(572,91277847448039477437923375),(574,14351864145614343323654),(575,1098998170074448028),(576,14499438098204019736582),(578,14942159955973048975366),(580,15089887040847405711394),(582,3449143),(585,3547451),(590,3318031),(593,35737819283481),(595,14794739135668052885538),(599,12550668435),(600,10884029392041627942946),(603,13355929156955920621615),(606,4464621008333423632416),(609,3367548648892260790728930442054176270729756678),(611,3547447),(618,80273610948709),(623,3547457),(627,11142297321521979711530),(628,14942313105852063088706),(629,15052993570294320398402),(635,3416411),(639,14430150791),(640,3514721),(641,995409880146993294),(643,80273610948720),(646,3449191),(648,13208386729564038815782),(650,3416427),(652,981886983818403975),(655,102814740168732),(660,85766202204185),(662,9150548929847785488473),(663,3449203),(665,35738154827808),(672,87971467501707),(677,62128581246993),(678,10537353369),(686,102816283836554),(692,74960116241692341310070841),(715,837769589873303595),(717,8043483057952845250653),(729,819735405792378934),(736,16711983320),(738,9664077871),(750,12550668445),(803,129757070459037),(808,108203104088588605979025455),(835,1116994970222714923),(838,125359158403281),(839,12282380422),(840,837755299443515453),(841,136349643309145),(844,102262097961003),(850,3481959),(851,10201464865),(852,13577348635934461386769),(854,12281389107),(855,10738704523),(856,125358554357905),(858,119857237327965),(861,842273747645841542),(862,11142315338119512449038),(863,136353804058713),(867,1117012562409136157),(871,80273610948672),(873,3481903),(874,102814606057617),(879,114362766647431),(881,1261601),(882,10335953035),(883,3547439),(886,136901480038553),(887,6936818045460759527558),(890,1876156),(893,14698373262),(896,9799065664),(898,100615112966278),(899,102814740168794),(902,14698152083),(906,13208413754460270542886),(910,102816686727315),(915,981884780365078567),(919,13208332681418425950255),(921,11142315338119445266446),(926,1310855),(938,9664208945),(942,1261703),(943,14698045582),(944,14430126215),(954,120409141239986),(972,1310859),(980,14497275975),(989,14161502355),(994,1261583),(1000,102816619479187),(1001,1121523865061089449),(1012,10738679953),(1013,14497276039)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x6d60e182d10389 0x17d2090c1210625 0x70e30d86190ca2 0x17da0e9c38703b5) (w 0x14dc0d241ef8ca2 0x18b40f7862e844f 0xb460d682ee83df 0xf2185c0f90bed)) (q (w 0x3f42fb403d845a 0x3fc2fb422d8afa 0x41c04285b2861b 0x216300839b0a82) (w 0x21407280d5020d 0x342042c6010736 0x1a3409280e500b2 0x18041cd8035010a))) (q (q (w 0xc2c2cc830d0ac2 0x16ca01ac0f1045a 0x15402c82d701b6 0xb5a034c0eb00d2) (w 0x87a034c06905aa 0x27c04e846502aa 0x39c16b80d301ae 0x1a6034806f00d6)) (q (w 0x1a603480590249 0xb5c025808705f5 0x3c403480310066 0xc2c2cc4031806a) (w 0x1582018c22d0062 0x76a018c031061a 0x1a941084033867e 0x188423c8678806b)))) (q (q (q (w 0x7a400d81e68097 0x2ec07e85288037 0x1ae09a815e80d3 0x8ca037c2e10431) (w 0xa0a042c2f50632 0x14bc0f94087852e 0x3c07f86ce813b 0x187414d85a6801f)) (q (w 0x2ee10381ce813f 0x28c07e854d0b11 0x3411485330b46 0x49c0948123050e) (w 0x7c0cb8667003e 0x49c0948123050e 0x1bd412186170cd6 0x16241b785a2801b))) (q (q (w 0x48c14380fd01f2 0x34600681270252 0x19c42b487eb007d 0xf2c0ed833708b6) (w 0xa1c00e81fd078e 0x34409381290246 0x90c171866b003e 0xf2c068801f0802)) (q (w 0x4a409182870792 0x14b201fc66b024e 0x48c09483370b82 0x2d40ed803f024e) (w 0x3e404485a2807f 0x48c143803f01e2 0xfe19281270252 0xda42b580ff0a95))))) (q (q (q (q (w 0x19ac00680b5007e 0x49c0918129050e 0x15c35882de801b 0x187400e860c807f) (w 0xfe006803e80af 0x842044c75504c9 0x65413a40b58da6 0x34e006846c81a3)) (q (w 0x9e206ac00d04cd 0x3435840d7801a 0x11f4125824c801b 0x6b405380a5012a) (w 0x296097813505a2 0x29e15a82b301a5 0x532024c32d0091 0x9bc135801f02c6))) (q (q (w 0xd41ea40d38c1e 0x9bc134872e81b7 0x3ae121823881cb 0x39207ec1730579) (w 0x3962f08639006a 0x1082069c0d30c75 0x44c2fc409d813a 0x272069c0d301ca)) (q (w 0x68c069826d04de 0x9bc13480da813b 0x2740fd812d0c72 0x3ba04ec0e50bf2) (w 0x38c0f5405980b2 0x7424683830c0e 0x11d2069c00103e6 0x18c4303856f01fe)))) (q (q (q (w 0x64c1cc40db8d06 0xb12072c177032e 0xf9417640f381e6 0x41e01784d7073a) (w 0x56c11280eb0c39 0x1ad41b840eb8346 0x48e18486fb0cb6 0x48c081c10301d9)) (q (w 0x5423e803b006e 0x19d402e80eb04b2 0x1cc10684f702fa 0xd541c183e503d6) (w 0x7cc24682570392 0x181c23a8669020e 0xde04e85cf0d06 0x141a03dc07b03f1))) (q (q (w 0xbb2063c0c70192 0x352064c6310612 0xecc15d40eb817e 0x19ec00f8699029a) (w 0x66405f83850556 0x496078870c8247 0x2fc1c083870065 0x3ac341864d0332)) (q (w 0x76a019c1250246 0x117c0b740eb8d7e 0x141c0803302ea 0xce0cc80bf0012) (w 0x7a07dc19901f5 0x19ec33a827f0d32 0xe1415581238066 0x1aa092c0bf0106)))))) (q (q (q (q (q (w 0x6740c4818b03fe 0x1742b785c501be 0x18c433486fb009a 0x844369802f09ae) (w 0x19ec00f86e3013a 0x4940dc860700e2 0x50c091406b817e 0x37e05f83850556)) (q (w 0x20c3ba824305a5 0x17437d40838c62 0x48c37180828247 0x2d435e4083817e) (w 0x7c2e2801f0cf6 0x20e06e80830c3a 0x20e041805d0ebd 0x20c05b40b581be))) (q (q (w 0x1f143994083817e 0x181c04185a7014a 0x7c10886d3016a 0x19ec01986690b9e) (w 0xce04e861d017e 0xcc004806b0ab9 0xed433d4033817e 0x171410282ac80d7)) (q (w 0x4143f440838c62 0x7fc12782e4814b 0x2240ce818f0396 0x173c26b84fd051a) (w 0x2742b7801f0cd2 0x4042d386b5005e 0xcc05280e901e2 0x22632686070c62)))) (q (q (q (w 0xa4423e80990c39 0x1234026804f00a2 0x8440f9828f0da6 0x1c414286750706) (w 0x181c00f86690b9e 0x153435a404f813a 0xa3426e8501031e 0xcdc1ad83e501fe)) (q (w 0x2942b78755009e 0x18c40198089003e 0x141508042809f 0x6f435d807a80a3) (w 0x2400286ed0436 0x90c377830880f7 0x2400286bf008e 0xcc35a85a70c62))) (q (q (w 0xcdc17c809e808f 0x1bb403d81bd0d76 0x1d54028864d008e 0x18c432d8009000a) (w 0x1534074810501e2 0x7c2023c033009e 0x3e41b9818f0a02 0x18c42d3861d0d6a)) (q (w 0x28c37686830612 0x141d4808100fe 0x13e02380af0066 0xa12028c0b9008d) (w 0x181c30e83370532 0x28c0ed83090c9a 0xcf402880050752 0x13e0278047015e))))) (q (q (q (q (w 0xc9c15482cd01d5 0x28c32d833d009e 0x14402380af0066 0x1ad407a818e808f) (w 0x1461028630809f 0x163c00f8383053a 0x181c08884c7008e 0x1743aa82b080f7)) (q (w 0x44407880ef009a 0x1434783b900fe 0x1ec040c01f0c62 0x5740b0808c80f7) (w 0x80412c81ed07aa 0x33c02683830412 0x68c03f80ef003e 0x19d4023858f00e2))) (q (q (w 0x131c30383350502 0xc0c10886a50222 0xa7a038c07b0366 0x654341407f81e2) (w 0x1c40b7842d05fa 0xa1419b80470b1e 0x1ec0d983030c0e 0xe0c02881ea80e3)) (q (w 0x163c00f808f03c6 0x444263864d008e 0x1ab4131405180e2 0x169c18480a901e6) (w 0x18c401784d70446 0x1d5402682b080e3 0xa7c1a180ef01e2 0x18c400f8071015e)))) (q (q (q (w 0x163c08880510c0e 0x146019865b008e 0x20a027c341009d 0x3bc023858f00ba) (w 0x12bc078801f017a 0x632038c0510c3a 0xbb4373824306fa 0x940fe812d0222)) (q (w 0x181c0dc871d0fa2 0x7c078804d00e2 0x2f400284af01de 0x18c2012c0510c3a) (w 0x13c28284df05d2 0x5d41158243038e 0x20430380e3007a 0x14012864d0682))) (q (q (w 0x163c019865b0012 0x14430e80bd008e 0xf604e815e804b 0x13a2023c09d0909) (w 0x2742754051813a 0x1ee04e848080e3 0x130a040c09d0871 0x2740554083813a)) (q (w 0x23604e81d08113 0xada04cc09d0381 0x163c1ad835d0776 0x54c1298607040a) (w 0x137c0e781fd08ae 0x564318818f0a0a 0x90c12a800b0d6a 0x74c13b400b832a))))))) (q (q (q (q (q (q (w 0x352005c3650016 0x9c37d409d818e 0xdbc3534027813a 0xda04ec6310622) (w 0xa24089801f01a2 0x27e199809d0c62 0x44c3188037003d 0x196c04f83370016)) (q (w 0xbba005c09d004e 0x4c2b040278362 0xfbc38a40378c0e 0xd4288409d877e) (w 0x5b420c8044806b 0x82c04782fd03ba 0xb0c180838e808b 0x27609b809c811f))) (q (q (w 0x3c4076805d01ed 0xc7403f800e813f 0x27c0b880f10d5e 0x5c00c821c801f) (w 0xce0198506802f 0x23203fc2e70431 0x234305409f867e 0x6a054c6030bfe)) (q (w 0xbc40c5401b8962 0xa2c33740ab831a 0x68417583c0815f 0x11e02384b4816b) (w 0x91c122819f0035 0x5ec2e7401b8176 0x12f400d40b78216 0x180c0d68475040e)))) (q (q (q (w 0x135c33a86610b8e 0x6e0f9848d005e 0x8941f983b70299 0x122428e853b034a) (w 0x7cc2978245048e 0x5240a280348173 0xed417682ad0172 0x7640bc806c806b)) (q (w 0x83c109825d079a 0x14428d406d87b2 0x1004036801c80a3 0x122429d827a80db) (w 0x1d8408b80e08177 0x2fe09d80c30296 0x31e101819f0301 0x126203fc34b00fd))) (q (q (w 0x69a03dc05300f6 0x33e2b1861d05d6 0x6a40a8836b0461 0x9a068c1110926) (w 0x34408d80810112 0x4f41fb83fd055e 0x14542d885ff0742 0x180c09c8131041a)) (q (w 0x9040d582ba804f 0x7cc286809c8103 0x1161a28044813b 0x7a06ac3d904c1) (w 0x188430e800f097a 0x91405d40dd8c1a 0xbb429f819f0336 0x2ee103802f08ea))))) (q (q (q (q (w 0x5f4064805d0205 0x20a064c207097a 0x7b4048810d0126 0x3f2041c13709ce) (w 0x186414784e70072 0x171c09540918b6a 0x2440d682470106 0x1004063801d039a)) (q (w 0x1b9c01784d7032e 0x7cc2978111098e 0x7f406b847e8107 0x654200801d0486) (w 0xf0c1de841c8123 0x5a403980468127 0xe400a810d02e6 0x139c14e81e703d6))) (q (q (w 0x4aa00ac137051e 0x91c14e8245025e 0x5430c85c7035a 0x10ba00ac197023a) (w 0xbcc1e9813307ae 0x143419983310502 0xe6000835b03e6 0x19d2023c1970389)) (q (w 0x6bc113406b80d6 0x5cc00b803d094e 0xe740ff80ab02f6 0x15c09b83d907ba) (w 0x70c30d860d0c3a 0x16d430a8619074e 0x1b9c01784d703c6 0x7cc297850d0222)))) (q (q (q (w 0x102425b4017803e 0x18bc17f81ef08f2 0xf60f1862d0c62 0x20c09b81fd0071) (w 0x19ec33980150b1a 0x131c01784d703c6 0xf429781ad0126 0x83428a801f002e)) (q (w 0x44437381f30a1a 0x12f415c867f088a 0xf401784d70cf6 0x83428a801f002e) (w 0x44437381f30a1a 0x11e412e829c802b 0xe60d68095026e 0xfe404486470e4d))) (q (q (w 0x5ec0da811b026a 0x1a440cb801d018e 0x91c01c86750036 0x25405b8243048a) (w 0xf400a816305a2 0x78c00b81ad0126 0x1b9c017852109ae 0x14bc2868111098e)) (q (w 0x7c106851503e6 0x43405b4015801e 0x9040eb8080802f 0xe600a81e30037) (w 0x19fa01ec3bb01ba 0x19942e5811f0176 0xcdc3d4800080e7 0x4dc046809f0e2a)))))) (q (q (q (q (q (w 0x78c314862d0c6a 0x12a040c1f30a1a 0x20425e8073032e 0x444373803d002a) (w 0x3243414015803e 0x3c00f80150c62 0x541dd8038802b 0x1641ef8518802b)) (q (w 0x18d435480430aca 0x2a201cc6310c5a 0x14c1a3803b04fe 0x127403f80b500e2) (w 0x122408d86bd07f6 0x91c29086e7008e 0xf6409c8131048a 0x65c0ef802f0222))) (q (q (w 0x182c3018605020e 0x17fc01886070b2e 0x542fb85f50b62 0x1b43394031803e) (w 0xbc29086650cf6 0xee08886e7002e 0x75201ec0430061 0x18b431a8157025a)) (q (w 0x7cc28686310c5e 0x1bc36f40478062 0x1d840ea833706f6 0x12e3ae81f70fd6) (w 0x15c1e282d5019d 0x740f0817a80a7 0x21c028836280db 0x19d4035813d010a)))) (q (q (q (w 0xbbc12381a300da 0xb040298163045e 0xcfc11b8077015e 0x140401d804b00ea) (w 0x1b9c017853f02da 0x7cc28681110926 0xc43ae80a3003e 0x1b2025c03d008e)) (q (w 0x1a1c33f82ef0346 0x11c02586210d06 0x1b9c01e875d0146 0x11e018801f0222) (w 0x1a3c05181a305dd 0x18bc306804b81de 0x22a028c031003e 0xe2029c04d00ba))) (q (q (w 0xc0028029017e 0x1484373805300a2 0x1834317802f0222 0x11c01883bb003e) (w 0xe601d867e8053 0x2d41e282d50ac5 0xbc30e8621003a 0x4040db8220805f)) (q (w 0x7ec0fa85a7027e 0x8a40d1824900da 0x1b9c017816305de 0x28c01c83bb0222) (w 0xa401e875d0e7a 0xa6018801f008e 0xa4078873d0079 0xbe10b827c8053))))) (q (q (q (q (w 0x23c02480a7007d 0xc600382bb005e 0x10201cc1bd01f5 0x59a01dc3e705b2) (w 0x30c01c8119022e 0xada01cc195000e 0x1ea017c039005e 0x106c20e83ff00f2)) (q (w 0x10b419b81650032 0x1f4c0bd80ab07aa 0x50409681530762 0x5b4280812103f2) (w 0x14bc28681110dce 0xe9c00f802903e6 0x186402b81fd0c36 0x16d42fa860d0c3a))) (q (q (w 0x17f200cc01f002a 0x166401382ab00fa 0x65c04b81df029a 0x181c1d085970c0a) (w 0x9e00f80150bee 0x1c31780530095 0xa400f81110dce 0x2ac026825a8073)) (q (w 0x7f40fc812d0762 0x30c019803d803a 0x4443738027000e 0x9a019c029003e) (w 0x7c08886e7007a 0x394016403d8052 0xafc06881fd0172 0x4f40a68035028e)))) (q (q (q (w 0x196c34c867b00d6 0xcc01e86690cea 0x143428a8039002e 0x4440f9820d0dce) (w 0x64013801f088a 0x6c01440178052 0x42200cc3bb002e 0x1e64018835b0162)) (q (w 0x5ac050808f00be 0xa40038015005e 0x3c00b83bb0032 0x189c05682a8802b) (w 0x6601d82ba802f 0x5200dc2510029 0x30400a4027818a 0xb611a80148053))) (q (q (w 0x52017c0b30029 0x8f400a4031817a 0xd611f80148067 0x5201cc23b0029) (w 0x6ec00a403b84aa 0xfe0df8014807b 0x52020c7070029 0xfc400a40478f76)) (q (w 0x12e2ae80148093 0x52028c2cf0029 0x64400a405384e6 0x1ae36a801480af) (w 0x52036c0cd0029 0xea400a406f8a3e 0x1ce153801480e3 0x5203ac2950029)))))))) (q (q (q (q (q (w 0xf8400a40778286 0x1ee089801480f3 0x5203ec17f0029 0x71c00a407f858e) (w 0x20e16480148103 0x52042c2cb0029 0x4400a405b80b6 0x21e2ee80148023)) (q (w 0x52044c6fb0029 0xec056400b8016 0xee0ad8032802b 0x22e10886d30311) (w 0x6c031408d809a 0x18e08a807e8037 0x156073805500ad 0x104028806500dd))) (q (q (w 0x1be372805680cb 0xcc0ad808d01dd 0x18c405680128067 0x90c03782d30aca) (w 0x61428080810072 0x15c00d80c302da 0x45408b80348073 0x11c16e8334806b)) (q (w 0x9c40a7406f81de 0xb6c2e283850066 0x7cc077852f00ba 0x7c02580470346) (w 0xe403780250012 0x12c00d81848013 0xe0048003000a 0x76c17b84a30131)))) (q (q (q (w 0xa4c0cb82e70552 0x19426a859b054a 0x124020805100e2 0xc401780290146) (w 0x8c2814009804e 0x60c006846701b2 0xc8403c8075087e 0x100400e824303fa)) (q (w 0xa400f82d5009e 0x9c0fb8061005e 0x36018801b030a 0xe1c06581e5006d) (w 0x56c233842d03be 0x1e403a81830546 0x1714169817d0486 0x5b42808017001a))) (q (q (w 0xbc051801b030a 0x240fb80010062 0xc013801f088a 0x1dc02f80568007) (w 0x1c12004c003000e 0x1c00480290062 0x1d7a001c00f0006 0x1e0618063060a)) (q (w 0x159401980150025 0x1404077805d0b8a 0x18c400f800702da 0x16040528020800f) (w 0xcfc0b680450a02 0x17dc31a80070002 0x65c01940078006 0x90c02f8035004a))))) (q (q (q (q (w 0x1c001801f020e 0x12f402840078eba 0x26036804900e2 0x3600b81f70001) (w 0x11840e580670d8d 0x4e0b68501003a 0x140400986b50395 0xbac183401382da)) (q (w 0x65c00e810f05aa 0x76c0c38692802b 0x541f286b502fa 0xbc004800d0026) (w 0x7c00380a3004e 0xc02140078006 0x90c01d4003800e 0x171402682d30116))) (q (q (w 0x14077870100b2 0x42001c01f0006 0x9c018870503ee 0x3c00380030052) (w 0x3c404380688007 0x18d409b80d4800b 0x16042fb86310c5a 0x6427f847e800f)) (q (w 0x2240178051005a 0x904029870101de 0x361dd8003032a 0x9c061875d00ad) (w 0x2c10a80908023 0x65402980110032 0x3400183bb003e 0x18c404e8000801b)))) (q (q (q (w 0x1ec2fb825f000e 0x18b400686350006 0x740054001803e 0x7c0698003003e) (w 0xc03d800d04be 0x23a000c0050002 0x90401f801906b6 0x1ca002c0010006)) (q (w 0xc01380c30eba 0x161dd8005000f 0x2e0008101010d 0xb54035800900a9) (w 0x26000801f020a 0x18c42b282eb0055 0x362e2862d0c6a 0x4c18382eb01b5))) (q (w 0x1714003800d02fa 0x7c002800b0012 0xeec02d4005801e 0x214076809b0666) (w 0x9c01887050106 0xf403e81f50052 0x8003000a 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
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
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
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
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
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
  intro h31 h48 h55 h59 h61 h75 h79 h95 h96 h97 h103 h112 h123 h125 h126 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u111 := (R u127 (R u103 (R u79 Z2428 79) 103) 127)
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u120 := (R u127 (R u119 (R u103 Z2840 103) 119) 127)
  have u117 := (R u127 (R u119 (R u103 Z2846 103) 119) 127)
  have u115 := (R u127 (R u119 (R u103 Z2849 103) 119) 127)
  have u87 := (R u127 (R u119 (R u103 Z2852 103) 119) 127)
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1397,(R Z2779 u62 62),Z4043⟩,⟨(R u65 Z450 65),Z1746,Z3319,(R Z4162 u120 120)⟩,⟨(R u79 Z804 79),Z2093,Z3762,(R u79 Z804 79)⟩,⟨(R u82 Z1108 82),(R (R Z2325 u111 111) u125 125),(R Z3925 u96 96),(R u82 Z1108 82)⟩⟩,⟨⟨(R u65 Z117 65),(R Z1446 u96 96),(R (R Z2938 u59 59) u61 61),Z4063⟩,⟨(R Z615 u75 75),(R u98 Z1828 98),Z3422,(R Z615 u75 75)⟩,⟨(R u82 Z907 82),(R u98 Z2154 98),Z3826,(R u82 Z907 82)⟩,⟨Z1202,(R u63 (R u48 Z2388 48) 63),Z3951,Z1202⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1499 u95 95) u125 125),(R u126 Z3004 126),Z4099⟩,⟨(R u79 Z658 79),(R u34 Z1916 34),Z3543,(R u79 Z658 79)⟩,⟨(R (R Z966 u87 87) u115 115),(R u48 Z2230 48),Z3860,(R (R Z966 u87 87) u115 115)⟩,⟨Z1282,(R u34 (R u18 Z2560 18) 34),Z3998,Z1282⟩⟩,⟨⟨(R u103 (R u79 Z344 79) 103),(R Z1628 u31 31),(R (R u126 (R Z3224 u125 125) 126) u128 128),(R Z4141 u115 115)⟩,⟨Z722,Z2011,Z3620,Z722⟩,⟨Z1037,(R Z2271 u112 112),Z3901,Z1037⟩,⟨(R u82 Z1334 82),Z2656,(R Z4020 u87 87),(R u82 Z1334 82)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1402,Z2872,Z4047⟩,⟨(R Z509 u66 66),(R u103 Z1777 103),Z3328,(R Z509 u66 66)⟩,⟨(R (R Z829 u96 96) u112 112),Z2109,Z3784,(R (R Z829 u96 96) u112 112)⟩,⟨(R (R Z1153 u31 31) u55 55),(R u48 Z2330 48),Z3933,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z130 65),Z1464,(R (R Z2961 u123 123) u125 125),(R Z4071 u96 96)⟩,⟨Z628,Z1850,Z3491,Z628⟩,⟨(R u82 Z914 82),Z2172,Z3832,(R u82 Z914 82)⟩,⟨Z1242,(R u48 Z2456 48),Z3958,Z1242⟩⟩,⟨⟨Z247,Z1503,(R Z3092 u59 59),(R Z4118 u115 115)⟩,⟨Z664,(R u98 Z1937 98),Z3589,Z664⟩,⟨(R u18 Z983 18),(R u48 Z2236 48),Z3875,(R u18 Z983 18)⟩,⟨(R u18 Z1293 18),(R u98 (R u82 Z2586 82) 98),(R Z4006 u115 115),(R u18 Z1293 18)⟩⟩,⟨⟨Z383,(R u34 (R u1 Z1663 1) 34),(R u126 (R Z3228 u125 125) 126),(R Z4145 u120 120)⟩,⟨(R (R (R u79 (R Z773 u75 75) 79) u95 95) u111 111),(R u48 Z2029 48),Z3639,(R (R (R u79 (R Z773 u75 75) 79) u95 95) u111 111)⟩,⟨Z1048,Z2285,Z3908,Z1048⟩,⟨(R (R Z1364 u31 31) u59 59),(R (R Z2694 u115 115) u120 120),(R Z4027 u87 87),(R (R Z1364 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨Z88,Z1411,(R Z2881 u55 55),Z4054⟩,⟨Z528,(R (R Z1796 u97 97) u115 115),Z3337,Z528⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z2119 34),Z3794,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1184,(R u126 Z2361 126),Z3937,Z1184⟩⟩,⟨⟨Z172,(R (R Z1473 u31 31) u61 61),Z2969,(R (R Z4075 u96 96) u120 120)⟩,⟨(R u79 Z646 79),(R u103 Z1880 103),Z3498,(R u79 Z646 79)⟩,⟨Z924,(R (R (R Z2219 u75 75) u111 111) u123 123),Z3839,Z924⟩,⟨Z1254,(R u48 Z2461 48),Z3983,Z1254⟩⟩,⟨⟨Z306,(R u126 Z1533 126),Z3112,Z4122⟩,⟨Z701,(R u98 Z1948 98),Z3595,Z701⟩,⟨(R u82 Z999 82),Z2247,Z3883,(R u82 Z999 82)⟩,⟨(R u18 Z1303 18),(R (R Z2616 u55 55) u59 59),(R Z4010 u120 120),(R u18 Z1303 18)⟩⟩,⟨⟨Z406,(R u34 (R Z1729 u2 2) 34),(R u63 Z3269 63),Z4150⟩,⟨Z777,(R (R Z2063 u112 112) u120 120),Z3722,Z777⟩,⟨(R u18 Z1077 18),(R Z2300 u61 61),Z3915,(R u18 Z1077 18)⟩,⟨(R (R Z1388 u75 75) u95 95),(R (R Z2721 u55 55) u61 61),(R Z4031 u87 87),(R (R Z1388 u75 75) u95 95)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1429,Z2922,(R Z4059 u115 115)⟩,⟨Z609,(R u34 Z1813 34),Z3384,Z609⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z2134 34),Z3813,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1192,(R u126 Z2374 126),Z3944,Z1192⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z1495 u95 95) u125 125),Z2994,(R Z4091 u115 115)⟩,⟨Z653,Z1905,Z3538,Z653⟩,⟨Z936,(R u48 Z2224 48),Z3848,Z936⟩,⟨Z1273,Z2513,(R Z3987 u96 96),Z1273⟩⟩,⟨⟨(R u79 Z331 79),(R u126 Z1546 126),(R (R Z3120 u123 123) u128 128),(R Z4128 u117 117)⟩,⟨Z706,(R u103 Z1997 103),Z3616,Z706⟩,⟨(R u82 Z1011 82),Z2258,Z3895,(R u82 Z1011 82)⟩,⟨(R u82 Z1323 82),Z2652,Z4014,(R u82 Z1323 82)⟩⟩,⟨⟨(R u1 Z426 1),(R u98 Z1739 98),(R u63 Z3273 63),(R Z4156 u115 115)⟩,⟨(R u48 Z793 48),Z2076,Z3739,(R u48 Z793 48)⟩,⟨(R u18 Z1094 18),Z2311,Z3921,(R u18 Z1094 18)⟩,⟨(R (R (R Z1392 u75 75) u95 95) u123 123),Z2753,Z4036,(R (R (R Z1392 u75 75) u95 95) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1399,(R u126 Z2799 126),(R Z4044 u115 115)⟩,⟨(R u65 Z452 65),Z1754,Z3321,(R Z4163 u120 120)⟩,⟨(R u79 Z805 79),Z2102,Z3763,(R u79 Z805 79)⟩,⟨(R u82 Z1109 82),(R (R Z2326 u111 111) u125 125),Z3926,(R u82 Z1109 82)⟩⟩,⟨⟨(R u65 Z118 65),Z1447,Z2948,(R Z4065 u96 96)⟩,⟨Z618,(R u98 Z1836 98),Z3451,Z618⟩,⟨(R u82 Z909 82),(R u98 Z2157 98),Z3828,(R u82 Z909 82)⟩,⟨Z1235,(R u63 Z2394 63),Z3954,Z1235⟩⟩,⟨⟨(R u65 Z233 65),Z1500,Z3015,Z4114⟩,⟨(R u79 Z659 79),(R u34 Z1917 34),Z3572,(R u79 Z659 79)⟩,⟨Z970,Z2231,Z3861,Z970⟩,⟨Z1285,(R u34 (R u18 Z2561 18) 34),Z4003,Z1285⟩⟩,⟨⟨Z353,(R Z1629 u31 31),(R (R u126 (R Z3225 u125 125) 126) u128 128),(R Z4142 u115 115)⟩,⟨(R u79 Z752 79),(R u48 Z2025 48),Z3632,(R u79 Z752 79)⟩,⟨Z1038,(R Z2275 u112 112),Z3902,Z1038⟩,⟨Z1341,Z2670,(R Z4023 u87 87),Z1341⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1404,Z2875,Z4048⟩,⟨Z515,(R u103 Z1779 103),Z3331,Z515⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z2112 u97 97),Z3786,(R u18 (R u1 Z833 1) 18)⟩,⟨(R (R Z1154 u31 31) u55 55),(R u48 Z2331 48),(R Z3934 u115 115),(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨(R Z139 u75 75),(R (R Z1469 u31 31) u61 61),(R (R Z2964 u123 123) u125 125),(R Z4072 u96 96)⟩,⟨Z637,Z1852,Z3493,Z637⟩,⟨(R u82 (R Z916 u66 66) 82),(R Z2193 u59 59),Z3833,(R u82 (R Z916 u66 66) 82)⟩,⟨Z1247,(R u48 Z2458 48),Z3959,Z1247⟩⟩,⟨⟨Z287,Z1506,(R Z3093 u59 59),(R Z4119 u117 117)⟩,⟨Z669,(R u98 Z1938 98),Z3591,Z669⟩,⟨(R u18 Z985 18),(R u48 Z2240 48),Z3880,(R u18 Z985 18)⟩,⟨(R u18 Z1297 18),(R u98 (R u82 Z2587 82) 98),(R Z4007 u117 117),(R u18 Z1297 18)⟩⟩,⟨⟨Z401,(R u34 (R u1 Z1666 1) 34),(R (R u126 Z3229 126) u128 128),(R Z4146 u120 120)⟩,⟨(R (R (R u79 Z774 79) u95 95) u111 111),(R u48 Z2031 48),Z3641,(R (R (R u79 Z774 79) u95 95) u111 111)⟩,⟨Z1057,Z2294,Z3911,Z1057⟩,⟨(R (R Z1366 u31 31) u59 59),(R (R Z2696 u115 115) u120 120),(R (R Z4028 u87 87) u115 115),(R (R Z1366 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z1412,(R Z2883 u55 55),Z4055⟩,⟨Z532,Z1799,Z3339,Z532⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z2125 34),Z3800,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1187,(R u126 Z2363 126),Z3938,Z1187⟩⟩,⟨⟨Z184,Z1478,(R Z2990 u62 62),(R Z4076 u96 96)⟩,⟨(R u79 Z647 79),(R u103 Z1882 103),Z3517,(R u79 Z647 79)⟩,⟨Z926,(R (R (R Z2221 u75 75) u111 111) u123 123),Z3840,Z926⟩,⟨Z1262,Z2488,Z3984,Z1262⟩⟩,⟨⟨(R (R Z322 u15 15) u39 39),(R u126 Z1535 126),Z3113,Z4125⟩,⟨Z702,(R u119 (R u103 Z1987 103) 119),Z3596,Z702⟩,⟨(R u82 Z1000 82),Z2252,Z3884,(R u82 Z1000 82)⟩,⟨(R u18 Z1306 18),(R (R Z2619 u55 55) u59 59),Z4011,(R u18 Z1306 18)⟩⟩,⟨⟨(R u1 Z420 1),(R u98 Z1735 98),(R u63 (R u48 Z3270 48) 63),(R (R Z4153 u115 115) u117 117)⟩,⟨Z789,Z2064,Z3726,Z789⟩,⟨(R u18 Z1081 18),(R Z2302 u61 61),Z3916,(R u18 Z1081 18)⟩,⟨(R (R Z1389 u95 95) u123 123),(R (R Z2722 u55 55) u61 61),(R Z4032 u87 87),(R (R Z1389 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1430,(R (R Z2933 u59 59) u61 61),(R Z4060 u117 117)⟩,⟨Z610,(R u34 Z1815 34),Z3385,Z610⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z2145 98),Z3816,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1197,(R u126 Z2375 126),Z3945,Z1197⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z1496 u95 95) u125 125),(R u126 Z2997 126),(R Z4093 u117 117)⟩,⟨Z654,(R u34 Z1906 34),Z3539,Z654⟩,⟨Z940,Z2226,Z3849,Z940⟩,⟨Z1274,(R (R (R Z2537 u97 97) u115 115) u117 117),(R Z3988 u96 96),Z1274⟩⟩,⟨⟨(R u103 Z333 103),(R Z1547 u96 96),(R Z3121 u123 123),(R Z4129 u120 120)⟩,⟨Z719,(R u119 (R u103 Z2000 103) 119),Z3617,Z719⟩,⟨Z1023,Z2259,Z3896,Z1023⟩,⟨(R u82 Z1325 82),Z2653,(R Z4017 u87 87),(R u82 Z1325 82)⟩⟩,⟨⟨(R u65 Z440 65),(R u98 Z1740 98),(R u63 (R u48 Z3274 48) 63),(R (R Z4158 u117 117) u120 120)⟩,⟨(R u48 Z795 48),Z2080,Z3756,(R u48 Z795 48)⟩,⟨(R u18 Z1095 18),Z2320,(R Z3922 u87 87),(R u18 Z1095 18)⟩,⟨(R (R (R Z1393 u75 75) u95 95) u123 123),Z2756,Z4039,(R (R (R Z1393 u75 75) u95 95) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1400,(R (R Z2802 u117 117) u120 120),(R Z4045 u117 117)⟩,⟨Z486,Z1766,Z3325,Z4165⟩,⟨(R u79 Z808 79),Z2103,Z3764,(R u79 Z808 79)⟩,⟨(R u82 Z1120 82),(R (R Z2328 u111 111) u125 125),Z3929,(R u82 Z1120 82)⟩⟩,⟨⟨(R u65 Z126 65),Z1452,(R (R Z2959 u123 123) u125 125),(R Z4068 u96 96)⟩,⟨Z624,(R u98 Z1837 98),Z3488,Z624⟩,⟨(R u82 Z910 82),(R u98 Z2160 98),Z3829,(R u82 Z910 82)⟩,⟨Z1236,(R u48 Z2446 48),(R Z3955 u115 115),Z1236⟩⟩,⟨⟨(R u65 Z237 65),Z1501,Z3071,Z4116⟩,⟨(R u79 Z660 79),(R u34 Z1922 34),Z3575,(R u79 Z660 79)⟩,⟨(R u18 Z971 18),Z2233,Z3866,(R u18 Z971 18)⟩,⟨Z1286,(R u98 (R u82 Z2577 82) 98),Z4004,Z1286⟩⟩,⟨⟨Z377,(R Z1630 u31 31),(R (R u126 (R Z3226 u125 125) 126) u128 128),(R Z4143 u117 117)⟩,⟨(R (R u79 (R Z771 u75 75) 79) u95 95),(R u48 Z2026 48),Z3633,(R (R u79 (R Z771 u75 75) 79) u95 95)⟩,⟨Z1039,Z2276,(R Z3903 u96 96),Z1039⟩,⟨Z1343,Z2671,(R Z4024 u87 87),Z1343⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1406,Z2878,(R Z4050 u96 96)⟩,⟨Z520,Z1781,Z3333,Z520⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z2114 u97 97),Z3787,(R u18 (R u1 Z836 1) 18)⟩,⟨(R (R Z1155 u31 31) u55 55),(R u48 Z2333 48),(R Z3935 u117 117),(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨Z141,(R (R Z1470 u31 31) u61 61),Z2965,(R (R Z4073 u96 96) u115 115)⟩,⟨Z638,Z1860,Z3495,Z638⟩,⟨Z917,Z2198,Z3835,Z917⟩,⟨Z1248,(R u48 Z2459 48),(R Z3981 u87 87),Z1248⟩⟩,⟨⟨Z300,Z1508,(R Z3094 u59 59),(R Z4120 u120 120)⟩,⟨Z694,(R u98 Z1942 98),Z3593,Z694⟩,⟨(R u18 Z986 18),(R u48 Z2241 48),Z3881,(R u18 Z986 18)⟩,⟨(R u18 Z1299 18),Z2598,(R Z4008 u117 117),(R u18 Z1299 18)⟩⟩,⟨⟨Z402,(R u34 (R u1 Z1668 1) 34),(R u63 Z3235 63),Z4147⟩,⟨(R (R (R u79 (R Z775 u75 75) 79) u95 95) u111 111),(R u103 Z2041 103),Z3642,(R (R (R u79 (R Z775 u75 75) 79) u95 95) u111 111)⟩,⟨(R (R Z1072 u87 87) u117 117),(R Z2297 u61 61),(R Z3912 u115 115),(R (R Z1072 u87 87) u117 117)⟩,⟨(R (R Z1367 u31 31) u59 59),Z2706,(R (R Z4029 u87 87) u117 117),(R (R Z1367 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1413,(R Z2884 u55 55),Z4057⟩,⟨(R Z534 u15 15),(R u34 Z1801 34),Z3341,(R Z534 u15 15)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z2128 34),Z3803,(R u82 (R u65 Z862 65) 82)⟩,⟨Z1190,Z2364,Z3942,Z1190⟩⟩,⟨⟨Z185,Z1479,(R Z2991 u62 62),(R Z4077 u96 96)⟩,⟨(R u79 Z648 79),(R u103 Z1893 103),Z3524,(R u79 Z648 79)⟩,⟨Z934,(R (R (R Z2222 u75 75) u111 111) u123 123),Z3841,Z934⟩,⟨Z1264,Z2499,Z3985,Z1264⟩⟩,⟨⟨(R u79 Z328 79),(R u126 Z1536 126),(R (R Z3118 u123 123) u128 128),Z4126⟩,⟨Z704,(R u103 Z1988 103),Z3613,Z704⟩,⟨(R u82 Z1007 82),Z2253,Z3885,(R u82 Z1007 82)⟩,⟨(R u82 Z1316 82),(R (R Z2620 u55 55) u59 59),Z4012,(R u82 Z1316 82)⟩⟩,⟨⟨(R u1 Z421 1),(R u98 Z1736 98),(R u63 Z3271 63),(R (R Z4154 u115 115) u120 120)⟩,⟨(R u48 Z790 48),Z2067,Z3733,(R u48 Z790 48)⟩,⟨(R u18 Z1087 18),Z2307,Z3918,(R u18 Z1087 18)⟩,⟨(R (R (R Z1390 u75 75) u95 95) u123 123),(R (R Z2724 u55 55) u61 61),Z4034,(R (R (R Z1390 u75 75) u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1436,(R (R Z2934 u59 59) u61 61),(R Z4061 u120 120)⟩,⟨(R Z612 u75 75),(R u98 Z1826 98),Z3388,(R Z612 u75 75)⟩,⟨(R u82 Z902 82),(R u98 Z2148 98),Z3817,(R u82 Z902 82)⟩,⟨Z1199,(R Z2377 u112 112),(R Z3946 u96 96),Z1199⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z1497 u95 95) u125 125),(R u126 Z2998 126),(R Z4095 u120 120)⟩,⟨(R u79 Z656 79),(R u34 Z1910 34),Z3540,(R u79 Z656 79)⟩,⟨Z941,(R u48 Z2228 48),Z3854,Z941⟩,⟨Z1277,(R u34 (R u18 Z2551 18) 34),Z3995,Z1277⟩⟩,⟨⟨(R u103 (R u79 Z335 79) 103),Z1617,(R (R Z3122 u123 123) u128 128),Z4130⟩,⟨Z720,(R u119 (R u103 Z2003 103) 119),Z3618,Z720⟩,⟨Z1025,Z2265,Z3899,Z1025⟩,⟨(R u82 Z1329 82),Z2654,(R Z4018 u87 87),(R u82 Z1329 82)⟩⟩,⟨⟨(R u65 Z441 65),(R u98 Z1742 98),Z3317,(R Z4159 u117 117)⟩,⟨(R u48 Z796 48),Z2083,Z3758,(R u48 Z796 48)⟩,⟨(R u82 Z1103 82),(R (R Z2323 u111 111) u125 125),Z3923,(R u82 Z1103 82)⟩,⟨Z1394,Z2757,Z4040,Z1394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1401,Z2871,(R Z4046 u120 120)⟩,⟨Z497,(R Z1768 u39 39),Z3327,Z497⟩,⟨Z814,Z2106,Z3765,Z814⟩,⟨(R (R Z1151 u31 31) u55 55),Z2329,Z3930,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z127 65),Z1455,(R (R Z2960 u123 123) u125 125),(R Z4069 u96 96)⟩,⟨Z626,(R u98 Z1839 98),Z3489,Z626⟩,⟨(R u82 Z912 82),Z2170,Z3830,(R u82 Z912 82)⟩,⟨Z1239,(R u48 Z2453 48),(R Z3957 u120 120),Z1239⟩⟩,⟨⟨(R u65 Z238 65),Z1502,Z3091,Z4117⟩,⟨Z663,(R u98 Z1936 98),Z3579,Z663⟩,⟨(R u18 Z972 18),(R u48 Z2235 48),Z3868,(R u18 Z972 18)⟩,⟨(R u18 Z1290 18),(R u98 (R u82 Z2583 82) 98),(R Z4005 u115 115),(R u18 Z1290 18)⟩⟩,⟨⟨Z378,(R Z1631 u31 31),(R (R u126 (R Z3227 u125 125) 126) u128 128),(R Z4144 u117 117)⟩,⟨(R (R u79 (R Z772 u75 75) 79) u111 111),(R u48 Z2028 48),Z3635,(R (R u79 (R Z772 u75 75) 79) u111 111)⟩,⟨Z1043,Z2281,Z3907,Z1043⟩,⟨(R (R Z1363 u31 31) u59 59),Z2693,(R Z4026 u87 87),(R (R Z1363 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1407,(R Z2880 u55 55),Z4051⟩,⟨Z522,(R u103 Z1790 103),Z3335,Z522⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z2115 u97 97),Z3789,(R u18 (R u1 Z838 1) 18)⟩,⟨Z1182,(R u48 Z2342 48),(R Z3936 u120 120),Z1182⟩⟩,⟨⟨(R Z165 u2 2),(R (R Z1471 u31 31) u61 61),Z2968,(R (R Z4074 u96 96) u117 117)⟩,⟨(R u79 Z645 79),Z1872,Z3496,(R u79 Z645 79)⟩,⟨Z922,(R (R Z2217 u111 111) u123 123),Z3837,Z922⟩,⟨Z1251,(R u48 Z2460 48),(R Z3982 u87 87),Z1251⟩⟩,⟨⟨Z303,Z1514,(R Z3096 u59 59),Z4121⟩,⟨Z700,(R u98 Z1943 98),Z3594,Z700⟩,⟨(R u82 Z998 82),(R u48 Z2242 48),Z3882,(R u82 Z998 82)⟩,⟨(R u18 Z1302 18),(R (R Z2615 u55 55) u59 59),(R Z4009 u120 120),(R u18 Z1302 18)⟩⟩,⟨⟨Z404,(R u34 (R u1 Z1669 1) 34),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4149⟩,⟨(R (R (R u79 (R Z776 u75 75) 79) u95 95) u111 111),(R u103 Z2044 103),Z3644,(R (R (R u79 (R Z776 u75 75) 79) u95 95) u111 111)⟩,⟨Z1076,(R Z2299 u61 61),(R Z3914 u120 120),Z1076⟩,⟨Z1369,Z2707,(R (R Z4030 u87 87) u120 120),Z1369⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1424,Z2912,Z4058⟩,⟨Z574,(R u34 Z1811 34),Z3359,Z574⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z2131 34),Z3806,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1191,(R u126 Z2365 126),(R Z3943 u87 87),Z1191⟩⟩,⟨⟨(R u1 Z205 1),Z1490,(R u126 Z2992 126),Z4081⟩,⟨Z651,(R (R Z1903 u97 97) u117 117),Z3536,Z651⟩,⟨Z935,Z2223,Z3847,Z935⟩,⟨Z1265,Z2511,Z3986,Z1265⟩⟩,⟨⟨(R u103 Z330 103),(R u126 Z1545 126),(R (R Z3119 u123 123) u128 128),(R Z4127 u115 115)⟩,⟨Z705,(R u119 (R u103 Z1996 103) 119),Z3614,Z705⟩,⟨(R u82 Z1010 82),Z2257,Z3886,(R u82 Z1010 82)⟩,⟨(R u82 Z1319 82),Z2647,Z4013,(R u82 Z1319 82)⟩⟩,⟨⟨(R u1 Z423 1),(R u98 Z1737 98),(R u63 (R u48 Z3272 48) 63),(R Z4155 u115 115)⟩,⟨(R u48 Z792 48),Z2070,Z3735,(R u48 Z792 48)⟩,⟨(R u18 Z1089 18),Z2309,Z3920,(R u18 Z1089 18)⟩,⟨(R (R Z1391 u75 75) u123 123),(R (R Z2726 u55 55) u61 61),(R Z4035 u96 96),(R (R Z1391 u75 75) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z1442 u96 96),(R (R Z2935 u59 59) u61 61),Z4062⟩,⟨(R Z613 u75 75),(R u98 Z1827 98),Z3397,(R Z613 u75 75)⟩,⟨(R u82 Z906 82),(R u98 Z2151 98),Z3823,(R u82 Z906 82)⟩,⟨Z1200,(R u63 (R u48 Z2385 48) 63),Z3950,Z1200⟩⟩,⟨⟨(R u65 Z231 65),(R Z1498 u125 125),(R u126 Z3003 126),Z4097⟩,⟨(R u79 Z657 79),(R u34 Z1911 34),Z3542,(R u79 Z657 79)⟩,⟨Z951,(R u48 Z2229 48),Z3858,Z951⟩,⟨Z1280,(R u34 (R u18 Z2557 18) 34),Z3996,Z1280⟩⟩,⟨⟨(R u103 (R u79 Z341 79) 103),Z1618,(R u126 Z3222 126),Z4131⟩,⟨Z721,(R (R u103 Z2006 103) u111 111),Z3619,Z721⟩,⟨Z1027,Z2269,(R Z3900 u87 87),Z1027⟩,⟨(R u82 Z1332 82),Z2655,(R (R Z4019 u87 87) u96 96),(R u82 Z1332 82)⟩⟩,⟨⟨(R u65 Z449 65),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z3318,(R Z4160 u117 117)⟩,⟨(R u48 Z797 48),Z2091,Z3760,(R u48 Z797 48)⟩,⟨(R u82 Z1107 82),(R Z2324 u111 111),Z3924,(R u82 Z1107 82)⟩,⟨Z1395,(R Z2778 u62 62),Z4042,Z1395⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
