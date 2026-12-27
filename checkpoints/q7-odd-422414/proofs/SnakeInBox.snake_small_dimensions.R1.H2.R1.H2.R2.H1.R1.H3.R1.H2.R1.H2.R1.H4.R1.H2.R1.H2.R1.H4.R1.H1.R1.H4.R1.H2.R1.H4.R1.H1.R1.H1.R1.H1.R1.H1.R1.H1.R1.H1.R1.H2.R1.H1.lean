import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2088326 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 1053937981860438154) (lf 62127843434513) (lf 134156727894226)) (node (lf 43433863553039) (lf 102816619585683) (lf 14430134471) (lf 3326211)) (node (lf 963853893275631750) (lf 68723570860085) (lf 1135030266232471756) (lf 113259898847256)) (node (lf 123708011454621) (lf 5973352521) (lf 136905372803241) (lf 128656685744206))) (node (node (lf 11208351879) (lf 15906218125) (lf 132506252353681) (lf 139104933028083)) (node (lf 1187857) (lf 16443154581) (lf 53332287332377) (lf 3350935)) (node (lf 972865490711117960) (lf 139100906021021) (lf 53332488683552) (lf 128653330300956)) (node (lf 56628003282983) (lf 5302231115) (lf 129207851638955) (lf 128658296356966))) (node (node (lf 900812294652502150) (lf 16174669993) (lf 133604958691475) (lf 66528305946681)) (node (lf 10134659219) (lf 66524279136309) (lf 136904298930329) (lf 3342691)) (node (lf 88521223397525) (lf 4362567712) (lf 133606435250403) (lf 2064508)) (node (lf 819750800968704134) (lf 7315497035) (lf 139104127639725) (lf 819750800968704134))) (node (node (lf 11476885643) (lf 1080969475229286544) (lf 14832803989) (lf 68727262249020)) (node (lf 954862087250813074) (lf 32989308665882) (lf 6510321693) (lf 102264245534736)) (node (lf 35736342732825) (lf 12027736546106405347334) (lf 127558852591782) (lf 128655343566906)) (node (lf 58827831877675) (lf 44535523139655) (lf 16175177961) (lf 58827831877675)))) (node (node (node (lf 9799024774) (lf 3020251149) (lf 53331750363153) (lf 1099011914909499570)) (node (lf 96216999387275) (lf 837769598330101906) (lf 972895731106496662) (lf 3244315)) (node (lf 48930482233367) (lf 68723839311901) (lf 1135028616360984732) (lf 128653061865496)) (node (lf 123708011454609) (lf 14027399367) (lf 1080992019110232232) (lf 138552290541646))) (node (node (lf 13356032135) (lf 3154460686) (lf 8855446076609906933904) (lf 139104664576181)) (node (lf 9731940489) (lf 31339772796951) (lf 119311441764505) (lf 3342661)) (node (lf 3959644171) (lf 139101174472877) (lf 15101305041) (lf 1425454)) (node (lf 56628003266567) (lf 7181262859) (lf 1062978719843958954) (lf 138553901154406))) (node (node (lf 2885804043) (lf 12953428113) (lf 133055269986450) (lf 66528238829624)) (node (lf 10403111059) (lf 66524279136297) (lf 9150562459341049888920) (lf 3244397)) (node (lf 88521223348365) (lf 696393) (lf 1892455) (lf 113261912113206)) (node (lf 1384489) (lf 14027432139) (lf 139104127393965) (lf 1384489))) (node (node (lf 86321394720907) (lf 32439284424723) (lf 48934106587207) (lf 139104664527037)) (node (lf 47830433718279) (lf 103916399648923) (lf 8389369885) (lf 123154966773776)) (node (lf 53330676293661) (lf 127008023060679) (lf 62129454243881) (lf 113262583201856)) (node (lf 58827831861259) (lf 43985767284750) (lf 1990771) (lf 58827831861259)))) (node (node (node (lf 2617368583) (lf 12684992683) (lf 132505178595529) (lf 66528306159669)) (node (lf 113811198713999) (lf 3825639475) (lf 48934106603545) (lf 3178789)) (node (lf 119307280507029) (lf 106115557187765) (lf 15034138830) (lf 138548666662936)) (node (lf 1008911880453030032) (lf 14564335817) (lf 59930565173323) (lf 136353804124246))) (node (node (lf 92919001325703) (lf 11745452175) (lf 63227757764691) (lf 136905641074869)) (node (lf 114909770817673) (lf 30790016876566) (lf 136903762043081) (lf 3342663)) (node (lf 85772310036618) (lf 7084401006900703232156) (lf 15101206689) (lf 1687630)) (node (lf 127005338443943) (lf 129206375243915) (lf 68727060930637) (lf 138554169589866))) (node (node (lf 5033517067) (lf 16174817449) (lf 14564368595) (lf 16712106216)) (node (lf 14161240211) (lf 35737953443865) (lf 6174687306) (lf 3309941)) (node (lf 121506572181645) (lf 1745101) (lf 57181517660198) (lf 128655075131446)) (node (lf 11342766217) (lf 14832771277) (lf 1135037413930401964) (lf 11342766217))) (node (node (lf 112710479126669) (lf 11289920813158069854226) (lf 48384350765126) (lf 139104597409980)) (node (lf 100615582834835) (lf 103366643761306) (lf 105181121531399715324264476) (lf 133050571571216)) (node (lf 53330676293649) (lf 127007486173319) (lf 13282196222757367775272) (lf 128655746220096)) (node (lf 102815948431499) (lf 936862535504150670) (lf 63779392733266) (lf 102815948431499)))) (node (node (node (lf 10134560903) (lf 1417357) (lf 123709085556881) (lf 68727597867061)) (node (lf 927820697673220230) (lf 12148170901) (lf 66526426882121) (lf 3326245)) (node (lf 7969714099905612644488) (lf 103916399665309) (lf 53332555735073) (lf 105563585773596)) (node (lf 1482925) (lf 14564270217) (lf 59380809154602) (lf 131956428636256))) (node (node (lf 110511187435657) (lf 11745468561) (lf 63227757748243) (lf 1135041812513849524)) (node (lf 1204243) (lf 12282380438) (lf 123709622493337) (lf 3178845)) (node (lf 1286173) (lf 1581121) (lf 63229100089443) (lf 1917034)) (node (lf 100617059360903) (lf 128656686538890) (lf 139104396091627) (lf 138554706460786))) (node (node (lf 13624254603) (lf 1080969475363537064) (lf 14832836821) (lf 68727329366109)) (node (lf 99516071190675) (lf 33539064487963) (lf 1810525) (lf 83572547584016)) (node (lf 8117414157133615939724) (lf 56630687899719) (lf 128108608643239) (lf 105565599039546)) (node (lf 15637749897) (lf 14832738445) (lf 7584186472) (lf 15637749897))) (node (node (lf 918828892453707914) (lf 133602945179827) (lf 14564384979) (lf 3187075)) (node (lf 118209782161559) (lf 35738222026805) (lf 123709890863261) (lf 1245208)) (node (lf 106113677893785) (lf 1035945575462789254) (lf 136904835915977) (lf 138551351017536)) (node (lf 129205167055019) (lf 53331750412361) (lf 134706483716307) (lf 129205167055019))))) (node (node (node (node (lf 1138823) (lf 1053944578930204810) (lf 62128917192781) (lf 134156727894194)) (node (lf 43433863536651) (lf 133603213631667) (lf 14430134423) (lf 3350935)) (node (lf 963870385950048390) (lf 68723570860061) (lf 1008927826794610844) (lf 117657945423896)) (node (lf 106113677861009) (lf 7047094345) (lf 132506789159081) (lf 131955220676686))) (node (node (lf 13355835527) (lf 1433647) (lf 8265082710607389065360) (lf 136905641320661)) (node (lf 360305563516649484) (lf 1098981675319574676) (lf 66526963769417) (lf 3178821)) (node (lf 1269787) (lf 106115557138589) (lf 53332488618016) (lf 131951865233436)) (node (lf 56628540153895) (lf 7181279307) (lf 129758144512202) (lf 131956831289446))) (node (node (lf 900812294652559497) (lf 12953444497) (lf 133605092909203) (lf 66527500640313)) (node (lf 10403094675) (lf 35737953558569) (lf 136903761928345) (lf 3178857)) (node (lf 121506840682651) (lf 4362534944) (lf 15705358563) (lf 136351119769646)) (node (lf 1035927981531660455) (lf 6241787981) (lf 130307900154029) (lf 1035927981531660455))) (node (node (lf 13624369291) (lf 1466419) (lf 16443416725) (lf 68727262117948)) (node (lf 954862087519248530) (lf 32989308600346) (lf 8389369941) (lf 105562780467216)) (node (lf 53328528777241) (lf 12027736550504451858438) (lf 127008761233574) (lf 131953878499386)) (node (lf 32438747488267) (lf 44535523106831) (lf 16175177937) (lf 32438747488267)))) (node (node (node (lf 1105927) (lf 7315234859) (lf 62128917192721) (lf 133605831098546)) (node (lf 113809185431691) (lf 1089971177462849682) (lf 1777753) (lf 3178785)) (node (lf 48932092846103) (lf 68723570810909) (lf 1843415) (lf 131951596797976)) (node (lf 1008894837687255184) (lf 14564270279) (lf 1117020816129196200) (lf 123159664394326))) (node (node (lf 7305658333200028598407) (lf 3154427918) (lf 8855446076609772716176) (lf 134706483601589)) (node (lf 114908697043081) (lf 30239992635415) (lf 123709622509769) (lf 3162439)) (node (lf 10404224881745549475850) (lf 139101174472861) (lf 15101304993) (lf 1490998)) (node (lf 56628540137479) (lf 12175328513094859710474) (lf 129207784521898) (lf 131957099724906))) (node (node (lf 5033287691) (lf 16174817453) (lf 1744981) (lf 66527433523256)) (node (lf 12013723795) (lf 66524279136281) (lf 9150593986187708924056) (lf 3309933)) (node (lf 103914654638229) (lf 178126521466952) (lf 57731273482279) (lf 117659958689846)) (node (lf 3825541159) (lf 14832738507) (lf 1135039063399416012) (lf 3825541159))) (node (node (lf 95118293049483) (lf 63225878470707) (lf 48934106587159) (lf 139104664395965)) (node (lf 47832447000599) (lf 102816351084699) (lf 68725987057749) (lf 126453501706256)) (node (lf 35736342700049) (lf 118210990497927) (lf 66528037642313) (lf 117660629778496)) (node (lf 102816082665643) (lf 43435675926542) (lf 64329148555347) (lf 102816082665643)))) (node (node (node (lf 4764852231) (lf 11611234445) (lf 114912858284177) (lf 68727329415253)) (node (lf 113811198697611) (lf 7852204085) (lf 53332287348809) (lf 3227941)) (node (lf 119307817394327) (lf 106115557187757) (lf 1843297) (lf 1277980)) (node (lf 160532187676712) (lf 15638077641) (lf 59930564976683) (lf 138552827412566))) (node (node (lf 110511187370119) (lf 11745419407) (lf 7718215763) (lf 139104664330421)) (node (lf 14026940553) (lf 30239925518358) (lf 119311441666201) (lf 3162443)) (node (lf 102265051635858) (lf 9298023808194401697964) (lf 123709890961569) (lf 1753174)) (node (lf 100616656707719) (lf 129206509461643) (lf 68727060930605) (lf 133057014022256))) (node (node (lf 9597722763) (lf 16174620817) (lf 14832804051) (lf 16712106200)) (node (lf 14161436819) (lf 66524816023593) (lf 6174687258) (lf 3252619)) (node (lf 6936696433977169445004) (lf 14228750536) (lf 57181517430822) (lf 131953610063926)) (node (lf 15637749927) (lf 15906513101) (lf 1135039063399170220) (lf 15637749927))) (node (node (lf 112711552966797) (lf 11289920815357093109778) (lf 48384350765078) (lf 139104597278908)) (node (lf 118207768879251) (lf 846779546229620890) (lf 139103322218709) (lf 136349106503696)) (node (lf 10625756950164750401552) (lf 127008023044231) (lf 136905372803303) (lf 131954281152576)) (node (lf 129205167038635) (lf 1712209) (lf 63779392733234) (lf 129205167038635)))) (node (node (node (lf 11208302727) (lf 1941677) (lf 132506252353737) (lf 13724918087124272185396)) (node (lf 927837190414786698) (lf 16443154611) (lf 48934106505241) (lf 3162419)) (node (lf 972865490711134356) (lf 139100906021045) (lf 53332287299617) (lf 113260167282716)) (node (lf 12081004712) (lf 15638012041) (lf 58830449360938) (lf 133055940280416))) (node (node (lf 110512261177481) (lf 16174669997) (lf 7718199315) (lf 1135043461982617780)) (node (lf 1812127763) (lf 12282282134) (lf 136903762026649) (lf 3318163)) (node (lf 33537319477275) (lf 35738222010401) (lf 194620672491619) (lf 1966192)) (node (lf 127005875364007) (lf 1679437) (lf 132507057873101) (lf 138555109113976))) (node (node (lf 10403045515) (lf 1080959579624636560) (lf 16443449557) (lf 68727329366077)) (node (lf 99516339658901) (lf 33539064422427) (lf 6510321749) (lf 85771570872336)) (node (lf 8117414155484147122316) (lf 56630687948871) (lf 128108608413863) (lf 113262180548666)) (node (lf 1400875) (lf 15906480269) (lf 7584186448) (lf 1400875))) (node (node (lf 1171471) (lf 102816485367955) (lf 119311441748119) (lf 3195139)) (node (lf 118209782145171) (lf 35738222026797) (lf 139103322218653) (lf 100065759117336)) (node (lf 123705863938201) (lf 1646665) (lf 136904835915945) (lf 117661569302606)) (node (lf 129204361715851) (lf 62127843434569) (lf 134706483716275) (lf 129204361715851))))) (node (node (node (node (lf 1204359) (lf 1417261) (lf 53331750395921) (lf 134156727763122)) (node (lf 43433863536647) (lf 133602945163411) (lf 118211661586583) (lf 3293449)) (node (lf 1253401) (lf 68723839311925) (lf 1135030266232471708) (lf 123155503644696)) (node (lf 123705863905425) (lf 7047159881) (lf 136904835670185) (lf 133054732320846))) (node (node (lf 11208417415) (lf 25841409253391) (lf 8855378520966094717072) (lf 136905641320629)) (node (lf 360305563516649480) (lf 1499191) (lf 66526963769369) (lf 3260741)) (node (lf 3959660571) (lf 139101174472885) (lf 53332220182560) (lf 136349911810076)) (node (lf 30239724199943) (lf 7181295691) (lf 129758144512170) (lf 133056342933606))) (node (node (lf 1138699) (lf 16174817455) (lf 117661972979858) (lf 66528238960728)) (node (lf 12013707411) (lf 35737953558553) (lf 9150593986187843240136) (lf 3309929)) (node (lf 121506572230805) (lf 12953559201) (lf 16242229475) (lf 102266795671606)) (node (lf 1035923583082487942) (lf 7315529805) (lf 139104396091597) (lf 1035923583082487942))) (node (node (lf 13624500363) (lf 32439284441139) (lf 9003002018649834406036) (lf 68726725247036)) (node (lf 1237015) (lf 32438948806682) (lf 8389369933) (lf 113259361976336)) (node (lf 35736342732817) (lf 127007486189767) (lf 1908841) (lf 136351925076026)) (node (lf 58827831894059) (lf 43985767317574) (lf 16175145169) (lf 58827831894059)))) (node (node (node (lf 2617319431) (lf 7315365933) (lf 132505178595533) (lf 2007157)) (node (lf 96216999387271) (lf 1089973376486105234) (lf 53332287348821) (lf 3293473)) (node (lf 48932092911641) (lf 68723570745373) (lf 1843407) (lf 133051108442136)) (node (lf 1008911880453062808) (lf 15638012103) (lf 1117024664621220008) (lf 128657222615126))) (node (node (lf 9740205152083657170950) (lf 25841342136334) (lf 1728595) (lf 139104933028053)) (node (lf 14026940557) (lf 30790016974886) (lf 136904298930391) (lf 3211591)) (node (lf 102814874558611) (lf 139100905971869) (lf 15101272273) (lf 1523770)) (node (lf 100617059377319) (lf 129206509478091) (lf 1941613) (lf 133056611369066))) (node (node (lf 2885902347) (lf 16174653585) (lf 7852466261) (lf 136905641238745)) (node (lf 14161207443) (lf 35737953542169) (lf 6241804315) (lf 3285391)) (node (lf 121506840682645) (lf 1679561) (lf 57731273252903) (lf 123157516910646)) (node (lf 7046897705) (lf 15906480331) (lf 1135039063399415980) (lf 7046897705))) (node (node (lf 112710479093899) (lf 63225610002451) (lf 48934106488855) (lf 139104127525053)) (node (lf 47832446984211) (lf 103366643826858) (lf 68725987057741) (lf 128652524994576)) (node (lf 53328528744465) (lf 127007083520135) (lf 66528037642281) (lf 123158187999296)) (node (lf 96218878664843) (lf 14027448523) (lf 64329148424243) (lf 96218878664843)))) (node (node (node (lf 4764917767) (lf 15906218155) (lf 132506252353743) (lf 68727329415221)) (node (lf 113811198697607) (lf 7852236853) (lf 66526963769431) (lf 3260709)) (node (lf 119307817394325) (lf 106115557187741) (lf 53332555800657) (lf 100066027552796)) (node (lf 1417385) (lf 14027399305) (lf 59380809351242) (lf 126458870415456))) (node (node (lf 110512261111943) (lf 96218677297294) (lf 7718232147) (lf 1135043461982863540)) (node (lf 14027071633) (lf 100617327796375) (lf 136903762043033) (lf 3162451)) (node (lf 102265051635850) (lf 9298010295745849426076) (lf 1013430876934635680) (lf 1835104)) (node (lf 127005875314855) (lf 113263389532298) (lf 13429734148749316948012) (lf 136355548954736))) (node (node (lf 10403029131) (lf 16174817425) (lf 16443416787) (lf 16712007896)) (node (lf 1220629) (lf 66524816023577) (lf 6174621722) (lf 3187075)) (node (lf 8117288054694580748428) (lf 1630279) (lf 56631426072614) (lf 136351656640566)) (node (lf 1384585) (lf 14027432077) (lf 1974385) (lf 1384585))) (node (node (lf 774704907479523466) (lf 102816619602099) (lf 48384350666774) (lf 139104060407996)) (node (lf 100615582834823) (lf 102816283967642) (lf 123709890928797) (lf 138548129792016)) (node (lf 10625756967207516209176) (lf 963883583378350214) (lf 132506789404873) (lf 133053792796736)) (node (lf 129204227498123) (lf 53331750412365) (lf 63779392602162) (lf 129204227498123)))) (node (node (node (lf 13355786375) (lf 12684992653) (lf 123709085524113) (lf 13724936101522781667380)) (node (lf 927837190414786694) (lf 12685058197) (lf 66526426882073) (lf 3309875)) (node (lf 972861642219094152) (lf 103916399599773) (lf 53332488683600) (lf 123155772080156)) (node (lf 1368103) (lf 8560262142083443769480) (lf 130307900334251) (lf 136354475212896))) (node (node (lf 110512261243017) (lf 12953444521) (lf 12470512451469814947858) (lf 2039929)) (node (lf 5570256915) (lf 100617260679318) (lf 136904298930377) (lf 3162467)) (node (lf 51129505521691) (lf 4362567736) (lf 194621209362531) (lf 1982578)) (node (lf 127005338427527) (lf 5436448843) (lf 132507057873069) (lf 127005338427527))) (node (node (lf 11476787339) (lf 1080969475363537040) (lf 14564368533) (lf 68727329235005)) (node (lf 117108525703317) (lf 32439015923739) (lf 6510321741) (lf 1179664)) (node (lf 8117414157133615890572) (lf 47834057990151) (lf 127558852821190) (lf 123157785346106)) (node (lf 32438747504683) (lf 8707854109071898132620) (lf 7584153680) (lf 32438747504683))) (node (node (lf 43431850270731) (lf 133603213615283) (lf 14564384967) (lf 3227907)) (node (lf 118209782145159) (lf 35738222026781) (lf 139103053717661) (lf 102264782405656)) (node (lf 106113677893777) (lf 5436416071) (lf 128108608430249) (lf 123159127523406)) (node (lf 129205167022219) (lf 62128917192783) (lf 134706483585203) (lf 129205167022219))))) (node (node (node (node (lf 1204363) (lf 4094009387) (lf 62128917192777) (lf 1099011914909499570)) (node (lf 9961593089371192508422) (lf 133603213598867) (lf 14430036119) (lf 3244303)) (node (lf 31338296188951) (lf 68723839311917) (lf 1135030266232406172) (lf 126454038577176)) (node (lf 123708011454617) (lf 5973286921) (lf 1117024664621465768) (lf 136353267253326))) (node (node (lf 13355901063) (lf 3154460710) (lf 8855446076609906966672) (lf 139104664576213)) (node (lf 88520417992841) (lf 31339772796967) (lf 136903762043093) (lf 3293509)) (node (lf 3959644179) (lf 106115557073053) (lf 15101305049) (lf 138548935098396)) (node (lf 56628540203047) (lf 5302214667) (lf 129758144315562) (lf 136354877866086))) (node (node (lf 1812062219) (lf 16174669969) (lf 133055135768722) (lf 66528238960696)) (node (lf 14161191059) (lf 66524816023607) (lf 8265118743802991411352) (lf 3342697)) (node (lf 121506572230797) (lf 12953551008) (lf 16242262243) (lf 105565330604086)) (node (lf 1035927981128999046) (lf 7315628109) (lf 139104396091565) (lf 1035927981128999046))) (node (node (lf 7453250302387237781643) (lf 63225610018867) (lf 1761367) (lf 139104664527069)) (node (lf 47830433718291) (lf 103916399648939) (lf 6241755165) (lf 117657408552976)) (node (lf 53328528777233) (lf 113812943986823) (lf 66528037642343) (lf 138550948364346)) (node (lf 58827026554891) (lf 43985767317518) (lf 132506990739664) (lf 58827026554891)))) (node (node (node (lf 1543626759) (lf 1417387) (lf 114912858316945) (lf 68727597867123)) (node (lf 113809185431687) (lf 1482805) (lf 66526426882133) (lf 3326241)) (node (lf 88520954929301) (lf 95509714816837451367415836) (lf 1761487) (lf 136349643374616)) (node (lf 1008911880453062800) (lf 13490512009) (lf 1925227) (lf 131955757547606))) (node (node (lf 84122371432583) (lf 11745452199) (lf 5839167571) (lf 139104933028021)) (node (lf 10805715081) (lf 30790016974870) (lf 123709622509721) (lf 3293511)) (node (lf 102814874558603) (lf 139100905906333) (lf 15101272225) (lf 1572928)) (node (lf 96218610196615) (lf 113813212455051) (lf 68727060930667) (lf 136355146301546))) (node (node (lf 5033385995) (lf 12953395345) (lf 7852499029) (lf 136905574121688)) (node (lf 12013756563) (lf 66524816023605) (lf 6241738779) (lf 3277173)) (node (lf 121508719763613) (lf 1745097) (lf 57181517660230) (lf 126456051843126)) (node (lf 1384615) (lf 13758980237) (lf 1080994218401956012) (lf 1384615))) (node (node (lf 95118293082253) (lf 63225878437907) (lf 47834326425623) (lf 139104597410012)) (node (lf 47832446984199) (lf 103366643826842) (lf 68725987057693) (lf 131951059927056)) (node (lf 53330676293657) (lf 127008023109831) (lf 13282160193960348811304) (lf 126456722931776)) (node (lf 129204361732267) (lf 13893197967) (lf 63228563054643) (lf 129204361732267)))) (node (node (node (lf 9597689991) (lf 1548461) (lf 132506252353741) (lf 68727597867093)) (node (lf 783705509597364358) (lf 12685058227) (lf 53332287348761) (lf 3309861)) (node (lf 720660063086346376) (lf 139101174472891) (lf 53332555800609) (lf 102265050841116)) (node (lf 1482921) (lf 15638143177) (lf 59380809351210) (lf 128657893703776))) (node (node (lf 92919001391241) (lf 12953444525) (lf 5839151123) (lf 1117027414004367540)) (node (lf 7674566190327676371080) (lf 12282380454) (lf 136904298930389) (lf 3342675)) (node (lf 102264984453258) (lf 9298023808193998979228) (lf 1859683) (lf 1884262)) (node (lf 127004935774343) (lf 128656552321162) (lf 13429788191944845393964) (lf 138554572243056))) (node (node (lf 11476770955) (lf 864786797510852752) (lf 14295916693) (lf 2072701)) (node (lf 86321931657363) (lf 1531963) (lf 5503533082) (lf 3219847)) (node (lf 8117414157133615939732) (lf 47834058006599) (lf 128108608643271) (lf 138550679928886)) (node (lf 1908905) (lf 15906611405) (lf 62129655578704) (lf 1908905))) (node (node (lf 918828891648401546) (lf 100617462112403) (lf 47834259308566) (lf 3162371)) (node (lf 118207768879239) (lf 1548349) (lf 139103322218701) (lf 85772107743256)) (node (lf 88521223381137) (lf 1035941177416278150) (lf 132506789404841) (lf 136352327729216)) (node (lf 102816082649227) (lf 62127843434573) (lf 63228495937586) (lf 102816082649227)))) (node (node (node (lf 10134610055) (lf 15906349229) (lf 132505178546321) (lf 13724936103172250435636)) (node (lf 927837190347636870) (lf 16443220149) (lf 66526963769429) (lf 3277117)) (node (lf 972865490711134344) (lf 139100906021037) (lf 436899747296051232) (lf 126454307012636)) (node (lf 30239724216359) (lf 1663051) (lf 130307900137643) (lf 138553498501216))) (node (node (lf 900812294115631238) (lf 11745435793) (lf 133605092925651) (lf 66528306077753)) (node (lf 5570453523) (lf 35737953558581) (lf 123709622395033) (lf 3309923)) (node (lf 3394471143134332141588) (lf 35738154893344) (lf 194621209395299) (lf 2031736)) (node (lf 127005875298439) (lf 6241755211) (lf 139104127639757) (lf 127005875298439))) (node (node (lf 13624270987) (lf 1080969475363504272) (lf 16443482325) (lf 68727262249052)) (node (lf 810733705035423890) (lf 32989308665898) (lf 8389402717) (lf 100065222246416)) (node (lf 1318945) (lf 56630151012359) (lf 127558852821158) (lf 126456320278586)) (node (lf 58827026571307) (lf 1695823) (lf 132507057856721) (lf 58827026571307))) (node (node (lf 43431850270727) (lf 133602810945683) (lf 14564384919) (lf 3293443)) (node (lf 819738705199775878) (lf 68723839311931) (lf 139103053652125) (lf 105563317338136)) (node (lf 123705863938193) (lf 5973286983) (lf 136905372803273) (lf 126457662455886)) (node (lf 837765199746654346) (lf 53331750412305) (lf 133605898215603) (lf 837765199746654346))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xd4a3dec3fd07c9 0x3dc00447bf8722 0x1e542b3879c8f83 0x1f1625287068f87) (w 0x1ed43cc84a50e15 0x1f2602e80968f8f 0x1e523e5c1fd0011 0x15723e2c7a70f8a)) (q (w 0x110c00447cd8a82 0x1f4625983528f9f 0x1b723e9c5670c89 0x1f5e39d87d58816) (w 0x64c35386bb0d2d 0xa1400447d98696 0x1f761c9858c8fb7 0xeda3efc1d30b19))) (q (q (w 0x104c1a947e1869a 0xf741a947e3881e 0x1f9e0fc82348fcb 0x1fa607a81b90575) (w 0x1fae39481f90e59 0x8a23f6c0e50571 0x1fc639687ef83ca 0x125429247f38e52)) (q (w 0x1fde32185dc8feb 0x223fcc3430a4a 0x1b5434d47fb850e 0x9c60c982710d22) (w 0xcf234dc2c70559 0x15b42ec47fd85fe 0xa41b481c48fff 0x84410a86709003)))) (q (q (q (w 0x20162dc85e69007 0x1812403c4b50ca9 0x16e42d148098c42 0x1de418a87669017) (w 0xcac1908758901b 0x5ec39a480d901a 0x1cbc1958740901f 0x4b409780089023)) (q (w 0xd1c10b83349027 0x13dc2798352902b 0x206610d8674902f 0x12a43e8481b8652) (w 0x4d400381328953 0x4d60dd82bc8267 0x1cd43e8c4950e7d 0x1d2c24a8754903b))) (q (q (w 0x12d4329474b8e9a 0x20860e9819a903f 0x1e72411c1d70ca1 0x20963a6876d058e) (w 0x66a413c23d0335 0x1a8c1a54829846e 0x64c34186989057 0x1a6602d82348d07)) (q (w 0x20a2416c6210ca5 0x1894410482f847a 0xbb2410c6530caa 0x169a418c2ef00c2) (w 0x1884301483383f2 0x20de2a085a4906b 0x158241cc6210c9d 0x66a41dc1b10aee))))) (q (q (q (q (w 0x195414f883d83ae 0xd1c26082170ca6 0xa5c15b483f830e 0x210e0dd882f1083) (w 0x8d2422c1bb0ac1 0x10d43d248478376 0xbfc17e87268f4b 0x212e18483409093)) (q (w 0x154a426c4350e79 0x1a64178484f8ace 0x14e439c469983ee 0x38a429c73d10a3) (w 0xcbc0ad48558532 0x9d4176485789fe 0xa0415c48598622 0x169c2a3485b81e2))) (q (q (w 0x13a43cf485d80c6 0x87c2d3485f8e3a 0xf4c2e948618422 0xd3c1a8842a90c7) (w 0x219e0f282e290cb 0x33c14548698606 0x21b6176886b85e2 0x21be047808b0011)) (q (w 0x21c60ed826305d9 0x802439c20f0335 0x21d617782f50422 0x1a4443bc6d50ced) (w 0x79c43cc1930002 0x129432441df83be 0x21f6307873e90f7 0xfa43fc45d01c5)))) (q (q (q (w 0x21f43a048818732 0x19e433b800090fb 0x19e610782008cef 0x17d2441c60d0cc1) (w 0x83c10148858c1e 0xb1c3874203846a 0x7943a14887858a 0xb2c37c47438eca)) (q (w 0x222e2d7873a9113 0x1992446c41106a5 0xb2c43d488f8b5a 0x224e0d385549123) (w 0x225603080630b55 0x16aa44bc5ad0cc1 0xd0a44cc05d00be 0x16e42d2489b858e))) (q (q (w 0x227e22f8502913b 0x228630682f70ce5 0x1cba451c5b90cdd 0x93c0cd48a5858e) (w 0x17da454c325114f 0x116c31b48ab84d6 0x22be3068672915b 0xa7c33748b189b2)) (q (w 0xa7c31b48b38cea 0x19ca45ac6750cde 0x9ac17048b7864a 0x22ee0f285989173) (w 0x173a45ec5ad0cdd 0x16b433a48bf8bc6 0x179a461c2f71183 0x69c15648c58aea)))))) (q (q (q (q (q (w 0x232622f8674918f 0x1ad635186d50d69 0x19ca359c6d50d65 0x16bc33248cb862e) (w 0x233e1658776919b 0x1c62468c5af0bb5 0x11641a948d38606 0x235e0cc826091ab)) (q (w 0x162e2f381d70b15 0xd4a46cc4bd06a5 0x127432448db88a6 0x97c0ca825c91bb) (w 0x97e2b2865484bb 0x1a8a46fc1d70ca9 0x21de1a5800110ee 0x2386132826910f1))) (q (q (w 0x19ac471c29f0c75 0xc5c18a850891cb 0x23a620d835291cf 0xbd2475c2830579) (w 0xc4c17848ed8506 0x23c610b834691df 0xd4a479c45b0cdd 0xe2c1ba48f58076)) (q (w 0x14141a8850691ef 0x141e20585248a0b 0x193a47cc45f0c01 0x2247dc5850962) (w 0x18ea47ec0fb01fa 0xa0c30548ff88b6 0x240e13b82b89203 0x1342482c60f0c91)))) (q (q (q (w 0x10d4269490789be 0xe841d388769213 0xe4c1c485609217 0x243e10f819a921b) (w 0x17da488c3d70ba1 0x165216ec59b05ba 0x5e41a349138b5e 0x12fc25c8352922b)) (q (w 0x246616a8342922f 0x23a246cc4b711b1 0x86c48848e9882e 0xa7c17649118bce) (w 0x1294325491b8536 0x137c26a491d8ace 0x24860e78234923f 0x18ea491c2830c05))) (q (q (w 0x1812492c19b0b82 0x175a493c60d04c6 0x1a4033492987fa 0x24b60fe88ec9257) (w 0x24be0da85770abd 0x712498c4a50a41 0x8540ff4933839e 0x24de1bb8488926b)) (q (w 0xaea49cc4ef0a41 0x137c290493b8366 0x24fe18a8914927b 0x2452354c6a90695) (w 0x5bc19f49418656 0x8542d5494385fe 0x7f43fd49458ba6 0xa2400381fe928f))))) (q (q (q (q (w 0x252e1f985d69293 0xb824a6c16f0a41 0x61c1a3494f8606 0x254e1fe85da92a3) (w 0xde6287837907e1 0x7124aac94703fd 0xadc15c8957804a 0xae40cb895692b3)) (q (w 0xa4c30e4957856e 0x1af436a86a292b7 0x159c2a746a38696 0x257e06682b892bb) (w 0x157a4b0c57b0ca9 0x180a4b1c57b036a 0xdd24b2c62504f2 0x259e2ae855f0052))) (q (q (w 0x158a4b4c3710ac5 0xa223efc55d0fbe 0x15cc327496b85ce 0x25be310866e92db) (w 0x25c60ed839f0b4d 0x198a4b9c1d30b11 0x9e430249758c1a 0x1a9c1a549778c4a)) (q (w 0x25e629b86008d4f 0x1804305829b0c75 0x255e4ab863a92f7 0xd2a4bec52f068d) (w 0x15942a746b58d6a 0x168c03283b492ff 0x13cc33749818b4a 0x12224c2c6271307)))) (q (q (q (w 0x134a4c3c35501ca 0x205c33749898246 0x26361ad83e49317 0x7fa4c7c35b0f79) (w 0x19124c8c2e70422 0x32c00449938aca 0x265e2b985e6932b 0x266615c8025056d)) (q (w 0x239242ac0c510a9 0x1cc42b48e588be 0x24ee07a893a90af 0x233fc67f0001) (w 0x19ec00046818d02 0x633e80008cf7 0x64a33ec6910325 0x1a540c946918d26))) (q (q (w 0x64e34b81928d27 0x1af21a5c6a50695 0x1b5435546958daa 0x19ee36b867a8d2f) (w 0x1a42000c6d30001 0x1b3434946918da6 0xd2e366834a8d27 0x1a32342c6bb0d09)) (q (w 0x1aec357468d8d76 0x19fe35d867e8d4b 0x1a3a353c6bb0d4d 0x1a84340468f8d42) (w 0x1a861e988be8d03 0x1a9a355c06110b9 0x1112357c499091e 0x1aee069800906e6))))))) (q (q (q (q (q (q (w 0x174235ec3a51319 0x1b362c585d18436 0x712369c125129d 0x85c0cd46d58036) (w 0x217617e833e8daf 0x4c245fc0610401 0x2636177894f80c2 0x266e00380d110e9)) (q (w 0x1a724cec2510335 0x92c4ce469d8cfe 0x26862e2858a933f 0x182a47cc45311f1) (w 0x179a4d1c60308aa 0x87c2e745d18ba2 0x260e4c189a58ce6 0x1a0a4d3c05702a9))) (q (q (w 0x13a433249a9860e 0xd543ef49ab8606 0x26be311896c935b 0x26c61ae835710ed) (w 0x25e24d9c56b0fb1 0x3342224979885a 0x26de0698444936b 0x98c4dcc42d0c09)) (q (w 0x19442ac82b69377 0x24462b98910937b 0x26ba4dfc3170ce9 0x10ec48549c1896e) (w 0x270e1d284d08877 0x198c36985ed09a5 0x271e13185f4938b 0x168a4e4c5ad0bb5)))) (q (q (q (w 0xc8433949cb8b5a 0x273e10a85d2939b 0x242a4e8c2cb0c91 0x27561ae89d386ae) (w 0x1b124ebc60d0be1 0x16e44c046c58d4e 0x16d435386ca93b3 0x66a4edc20d0d97)) (q (w 0x92c12889dd8646 0x16cc2d887d893bf 0xd1c10b825a8b67 0x26964d2866e93c3) (w 0x27124f1c60d0ca5 0x257a4e2c4e9024a 0xa7c33a495f81a6 0x56406180e093cb))) (q (q (w 0xf2c2d149e782ba 0x1ad421e49e99302 0x27ae314819a8d6b 0x14721b1c01306c5) (w 0x13fc1a949ed87fa 0x27c633a89ef89fa 0x23ca4f9c2170ce9 0x9340cd48f388b2)) (q (w 0x23cc45a49f584a6 0x27e62b685dc93ef 0x15722dac6c90b69 0x15724fdc3690aea) (w 0xda42ae49fd8a8e 0xe341c485e693ff 0xf9c1b183e49403 0x11d400783ea86c7))))) (q (q (q (q (w 0x15042d1400f86ba 0x256e4ad864a9407 0x2816313843f0c01 0x180a4adc95b0c89) (w 0x6d415d4a078c52 0xf0c1df83e49413 0x282e0e7819a877f 0x1b1a506c3cf016d)) (q (w 0x215408e46c78d06 0x158c1c6855e941f 0x284618b82f0871b 0x150450183cb1301) (w 0xbc414b828a9427 0xe5c4024a1585ea 0x17e43384a178722 0x286609782f08bf3))) (q (q (w 0x3cc0044a1b83fa 0x17e44c04a1d81ee 0x287e16987fc8bf3 0x1112510c2ff0681) (w 0x11c2511c3b5000e 0x19043314a2586b6 0x266e069899a944f 0x185c2d982d30679)) (q (w 0x28a633286630c32 0x16ac2d181f30ba5 0x28b60f982f09457 0xfdc517c5b10bad) (w 0xd342ba85d09463 0x28d630686489467 0x20144c085750a89 0xa0c15b4a378b72)))) (q (q (q (w 0x48406080e29473 0xc7c0cd4a3b823e 0x1924450833e947b 0x16ac1eb89ce9143) (w 0xfcc29149cf8b46 0x29061fe8522947f 0x702362c6c50ae1 0x17143374a438052)) (q (w 0x157c521855c948b 0x291e24586529487 0x16ec2d14a498a42 0x12c425383529497) (w 0x293e2bc855c949b 0x14724ffc57913fd 0x259a528c4eb091a 0xd4a529c55d0716))) (q (q (w 0x195252ac4c30976 0xf443df4a578ae6 0x15fc32a47bf88b2 0x296e2dd85e694b3) (w 0xcfa52ec5bf06a5 0x18bc3284a5f85fe 0x170418f867494c3 0x299618d867294c7)) (q (w 0xe7c4e54a678c5e 0x11542ad84889397 0x3e432a86530576 0xc6413a82ee94d3) (w 0x29b614f863894d7 0x19d2537c9610335 0x1952538c5c1065e 0xdc08f4a738b02)))))) (q (q (q (q (q (w 0x29de29b85a494eb 0x66a53cc5371301 0x23a44024a7b8b0a 0x10ce219843a94fb) (w 0x6d421dc2750335 0x23da53fc2bb0572 0x11f42ae4a81804e 0x2a1621a8a249507)) (q (w 0x194a52dc8e914b5 0x87c3394a878c4a 0x277619389dc9513 0x1812545c28305dd) (w 0x19c2546c62504fa 0x26dc3014a8f8b8e 0xa0c4ac49b78c02 0x271618189c49523))) (q (q (w 0xd4a549c1d70b11 0xa7c0cd4a95875a 0x2a661838878952f 0xeaa54dc62d0ca5) (w 0xd4a1d5c82b0d66 0x170433846b38c5a 0xa6c14f82ee953b 0x11c400a8360953f)) (q (w 0x16fc45a401588e6 0xeb4525436186a6 0x2a8630786629497 0x22a2551c3250335) (w 0x2a8a454c3470492 0xd3c2814aa58652 0x2aa62208352954f 0x1944555c5650bb1)))) (q (q (q (w 0x2abe0be8346955b 0x186e35386d10c35 0xd1a558c3cb11a9 0x113430d4ab3862e) (w 0x188c3004ab5852a 0x2ad432f4ab7887e 0x10344464ab58cca 0x285c4798352881b)) (q (w 0xd44262488d8b72 0x6c01f4a17869a 0x18ec14f83469573 0x2af614382f49577) (w 0x1b4246dc3cb11b5 0xe5c3ef4abf8d4e 0x171445a4ac18aba 0x171c0cd4ac386a2))) (q (q (w 0x2b1e1b28a4e958b 0x173a564c3d306a5 0xc9c0cd4acb86a2 0x2b3e21a8472959b) (w 0x1772568c43508e1 0x1fec1774ad38ace 0xd8640b836095ab 0x194a56bc263056d)) (q (w 0x18bc3394ad98c5e 0x2b762df866e95b7 0x179a56fc6290ce5 0x19da570c35307ae) (w 0x19342f3426f84de 0x19c2571c5c50cde 0x117c5364ae58436 0x66a536c653068e))))) (q (q (q (q (w 0x116c31c4ae78622 0x66a575c65115d3 0x2bbe1278aed8492 0x1632578c4ef0cc5) (w 0x16ca579c39703ae 0x1da57ac6190c2e 0x4942694af7879e 0x2bee2b285dc95f3)) (q (w 0x191a57ec5410fbd 0x3340044aff904a 0x7ec2d34b01804a 0x2c160fb82f09607) (w 0x1d52583c1db0451 0x7e417a4b0985aa 0x2c36252893c9617 0x1d52587c3030cc9))) (q (q (w 0x15b42d94b11894a 0xb5419f4b138ad6 0xc7418c819a962b 0xcfc1498662962f) (w 0x13d41a94b19860a 0xb3419f4b1b89f2 0xa5c17a4b1d85f2 0x11443004b1f85e2)) (q (w 0x14dc2ae4b2188b6 0x2c960fc82f09647 0x2c82593c5e31065 0x63c08b4b298a82) (w 0x2cb622884449657 0x2cbe49081c70469 0x2362598c2970ce5 0x157a599c4b714b6)))) (q (q (q (w 0x11444da4b358362 0x2cde13e82ec88a3 0x16ac2d283cd0769 0x256e55f895a9673) (w 0xbba55fc323068d 0x30c0ae4b3b850e 0x85c40c4b3d82b2 0x280c2a08944967f)) (q (w 0x2d061cb8352928b 0x2d0e13e86250c05 0x2b9a5a2c9791225 0x33c1764ae78626) (w 0x87403b4b4785e2 0x21a25a4c15502ae 0x67411a4b4b824a 0x2d3e0b38712969b))) (q (q (w 0x1c4a5a8c45f0ca5 0x6741154b538606 0x2d5e305873c96ab 0x2d662b1819d0561) (w 0x2d6e10b8297066d 0x182c300829b0511 0x2d7e0fb8a1496bb 0x7025b0c1bb0575)) (q (w 0x2d8e2ae856303a6 0x2d9617e81650681 0x174a5b3c36916c5 0x24d42d14b6987ae) (w 0xe5c2b049358b56 0x6a40d0887896d7 0x6a61eb85028343 0xba45b6c6730ce2)))))))) (q (q (q (q (q (q (q (w 0x9ac2fa4b6f8c06 0x2dce2d685a696e3 0xab2555caab0ca9 0xa6c3384b7584d6) (w 0x2de610f85d296ef 0x2dee01080230ac5 0x2b5a5b9c1db16e5 0x89c16f8ad7833a)) (q (w 0x2dae1b28b6a96fb 0x7125bfc5c90ce9 0x15fc2f34b818ab6 0x2d065a086509707) (w 0xf2c14b896b0b51 0x2d042df866f0ce2 0x1884301860101a6 0x16a631086531642))) (q (q (w 0x25ae2d283cd0b55 0x1cc45a0c0810db9 0x2e1e1ad83e8970b 0x2a4a5c4c4010bb9) (w 0x137c3a04a93872e 0x180423c89b69717 0x16f42d24b8d9642 0x2e365c68652971f)) (q (w 0x1e0c3d1835b07d5 0x1cbc0b487129723 0x16945bc82f09727 0xbfc16f4b7992d6) (w 0x2e5e0fd8234972b 0x2e662d684d9137d 0x18da5cdc1eb0335 0x19d45cec67108be)))) (q (q (q (w 0xbd410882ee973f 0x2e8e1c683749743 0x298a5d2c5410ac5 0x2e7618f85c1173a) (w 0x21b25d3c3550ac5 0x114c2224ba9863e 0x232646486369757 0x80a544ca890cdd)) (q (w 0x16925d6c23503de 0x2ec60f78baf8b82 0x18d25d9c21705e1 0x102c3c146359192) (w 0x138439348c987fe 0x129437b472789be 0x138438b46f78e4a 0x1b0429e47178eba))) (q (q (w 0xe941f247258d06 0x2ede1d283e6976b 0x19c25dcc2390335 0x2041f44bbb8c42) (w 0x2efe1ad8401177b 0x21fe08f887f022d 0x173a5e0c311068d 0x19c40fc8bc387ae)) (q (w 0x2f040cd4bc58ce6 0x2f260fc8b38978f 0x26e25e5c1f90b55 0xd3c28449b98c1a) (w 0x1c9c42f4509869a 0x2cec068860490bf 0x2f3e2858732979b 0x2f0e3388bc30ce5))))) (q (q (q (q (w 0x11125e8c50d0e61 0x142c39a4bd38a16 0x1c4a5ebc73317ab 0x2240044bd989de) (w 0x10741a94bdb811a 0x8ec0cd4bdd8832 0x140a5f0c24117bf 0x117c4f783d1102e)) (q (w 0x2f9610b82ec97c7 0x25ca5f3c1ef171d 0x2fa63288653072e 0x116c1a789730ca9) (w 0xb24b9cbe90c72 0x64a006c387001a 0x294104800d0d0a 0xd34214400d8146))) (q (q (w 0xd44211402d884e 0x2961aa8b228147 0xa7c48d806105dd 0x159c2ec42098536) (w 0x108e2fd8544870f 0x109e1a788e91465 0x10a62f385c71415 0x1a162dc89e51145)) (q (w 0x27963388be30ce9 0x92c39781710a45 0x1b7420d873507e6 0x171c33a84d9083e) (w 0x85c4f24b23842e 0x19c24f2c5c71646 0x194a591c62f0636 0x17845304be388b2)))) (q (q (q (w 0x199c2f34beb9646 0x160453987bf0ca2 0x2fbe2c0865097db 0x2fc6162816f0685) (w 0x1cac2e28a550df2 0x1c4c0b4834097e7 0x2fde17b8bf58642 0x2fce5f98bf98cea)) (q (w 0x98c5fdc8530be5 0x73c2af82b70e6e 0x1cf42c085b90a8e 0x18845f9860d17f2) (w 0xaea5f7cbed17de 0x9443974bf388fe 0x105c5714bef97de 0x2fb45f7873511b2))) (q (q (w 0x2fac0cd85810caa 0x2fae5fd873c95c7 0x2fb65398ad90335 0x291646c88171489) (w 0x78416883590fb1 0xf0c2cb833f0a9e 0x1cbc0b085250a42 0xcb419288530e26)) (q (w 0x112c3398b2105ee 0x29541a987330df2 0x19bc2d685c5149a 0x1cd414785650916) (w 0x1ce42a1857f148a 0x15cc39b864d1146 0x2fe6300873c97df 0xc9439781690a41)))))) (q (q (q (q (q (w 0x1c4c1a985c50ce2 0x2fbc26c89ef08b2 0x19340cd8a450e6a 0x2b8c39685810afe) (w 0x165a522cbed0916 0x1ca44298bef83ca 0x157c2d68be10e6e 0x18842a385e70852)) (q (w 0x1cb440287390ca2 0x1cd40b885248853 0xfcc24588f311d2 0x9442f186dd0e5e) (w 0x2b8c0cd842913ea 0x29145308a4517da 0x1845e681308853 0x1cf22f1c2ed05de))) (q (q (w 0x214c39b46098c12 0x29161d284d491e7 0x175a571c4d90a41 0xcb43394bed8b5e) (w 0x2ff65268b2c97f7 0x2ffe39d8bed0e71 0x1cd2600c3970b19 0xb2c3de86f9095e)) (q (w 0x24142872b0c92 0x16fc501839f0762 0x2ca4245873f12f6 0x150430586010c1a) (w 0xa240038934895f 0x66c601c1b50362 0x18043058625128e 0x34c5964c058a82)))) (q (q (q (w 0x30142168470980f 0x1ccc2a0896b0916 0xd4c1d68a030b86 0x301c3014c099652) (w 0x30242af4c078c02 0xd542a08c070c9a 0x301e1b2837106de 0x26da604c62514dd)) (q (w 0x66a605c54106a2 0x25142d4827912c6 0x34c00483b31816 0x301c604860312da) (w 0x301e1b8836f0a82 0x280c00483ad1551 0xdc4603821503ea 0x11040044aa986ca))) (q (q (w 0x16ac4b583b306a6 0xd941b885411552 0x301e2bd855e9553 0x280c2e18c050336) (w 0x18941a9896b075a 0x150455486010c46 0x197a554c36506e2 0x3440ad871309d2)) (q (w 0x26dc306863b053e 0x1d044bd8445018e 0x16b41eb83db0b7e 0x15041a883ad1406) (w 0x1c4c17b815a9813 0xb9409282df1817 0x251c03080570e5a 0x241d985ab03b6))))) (q (q (q (q (w 0x98c47c84570882 0x157a220c5411346 0x251c0cd85771806 0x280c2d58945042a) (w 0x1b4c3894c038a82 0x7fc4c8821302b6 0x26465f0872d04c6 0x15dc606c1cf0abd)) (q (w 0x26445c78c0f8336 0x56c38949918766 0x174c4d58221043e 0x290a608c7410b5a) (w 0x304e0ca81ef0b1a 0x30560d881d70abd 0x20dc609819b03fe 0x33c39689911822))) (q (q (w 0xecc00487fb050a 0x118c31387411806 0x268c22086010c56 0x2aa4604835311f2) (w 0x15041b7837106ca 0x474444864686df 0x1cc41aa83b5095e 0x1504300860d06de)) (q (w 0x7641ba873b0e7e 0x157c1c685650aee 0x15040cd81ff0362 0x25ea220c06506de) (w 0x284c1da867506a2 0x32c39584410422 0x34c13f8285018a 0x167c1b78541000a)))) (q (q (q (w 0xaec144444180ca 0x25ec4db8629095f 0xa41da83510d76 0x11040048373004e) (w 0x11062a0836f00ca 0x259a35dc15b16a5 0xdb40cd888983ae 0x9f43fd81f306e6)) (q (w 0x1941b785410882 0xdd400284448883 0x1f3e1b987ce9323 0x1f3c4c8834d1301) (w 0x194220860b1346 0x11061b785410b3e 0x25ec14d85c11415 0xe3451186010c16))) (q (q (w 0x16941b7834f06d2 0x282e2a0844112d6 0x302a554c21b0335 0x118c32f866109d2) (w 0x281430087410c1a 0x1640318375087e 0xd4c47c83b50006 0x16944b585ad1416)) (q (w 0x11061b785410882 0x2814300862b1805 0x15041a889a3087e 0x2d4e13c82b89417) (w 0x300e0cb858d1486 0x66c3018a090511 0x25ec2428c030c76 0x282c1a985bb0b7e))))))) (q (q (q (q (q (q (w 0x1c0fd81fd06ea 0x280c10a836f0006 0x12162a084410b56 0x1f3c5058a5d12f5) (w 0x1104501854106e6 0x26442df897a9417 0x2512601c54106a6 0x30261a88a030bc2)) (q (w 0x47437c849d08e1 0x189c300842d08ae 0x9c6018b291812 0x1ccc4b38375003a) (w 0xd542a084851416 0x1104501873f06de 0x1216113872888af 0x11042d581db03f6))) (q (q (w 0x150422b838d033a 0x300e24e89d09417 0x2c04063811d0df2 0x1cac49a82870c16) (w 0x18a40cd81b50362 0x15042d58a03042a 0xae439549358c1a 0x47437c849d13a2)) (q (w 0x25ec0698b01018e 0x244db860d126a 0xe3c1c687331416 0xd3c1c5836906da) (w 0x150439f844108ae 0x16ac10a8a6e8883 0xd341c58a231406 0x1894311836f0a82)))) (q (q (q (w 0xdbc3e789910882 0x301222bc4410c46 0x66c2bd855f0052 0x11042a08a03042a) (w 0xa40d889548f9f 0x15040cd857b0abe 0xa43ed49358882 0x1cd23edc55f1486)) (q (w 0xd541ba850b0f7a 0x9c25749558e62 0x1f6c2ad8955000a 0x24d40ca81f303de) (w 0xf241e689970e76 0xd4c4b587cf073e 0x1104312862306de 0x1aea257c5410c16))) (q (q (w 0x87c32f866109b2 0x7bc2d285ad0442 0x29bc2a081950fb6 0x1fec06780c50e5a) (w 0xe2c2bc836d0012 0x189422b860b095e 0x1d0422085410c1a 0xdb62208541171a)) (q (w 0x66c2e08803106d 0x16a4301827912c6 0xdd222bc5410c42 0x2ff432784810af2) (w 0x25ac00380030c02 0x110422b836d03ea 0x1952257c36f0a82 0xd4c1c586bb8af2))))) (q (q (q (q (w 0x7d44b584af0c46 0xdb413c89630336 0x12be2a0844108ae 0xd4c1c589611551) (w 0xa244a385a512d6 0xc2a086230c4a 0x110422b836d000e 0x11042a08b8d095e)) (q (w 0xd4c1b48a22895f 0x182c1b785ab12d6 0xdbe2a084af1346 0x7d40cd857b1819) (w 0x12bc301862506de 0x1504220845706da 0x16ec2ba835286db 0x16341a6894486df))) (q (q (w 0x1894220c62906de 0x66c13c86031346 0x7ec0fa8a0316c6 0x158c0e9800300ca) (w 0x115e1b687cd0a82 0x7fc06981bd0011 0x18945a186010c06 0x240de81fe895f)) (q (w 0x180430180d304fa 0x1f3c31584408f9f 0x8542cf819b095e 0x1f342a0856303a6) (w 0x1212220c45706da 0x158c0ed8485833a 0x55a2cfc54106da 0x136426f8713101e)))) (q (q (q (w 0x1be426b84d1024a 0x110c06887331806 0x88c0de87eb0012 0x2c0415c872b0b3e) (w 0x18a44bd8741085a 0x18ac14d829f0542 0x12bc3e7873f0c1a 0xdb42a085630332)) (q (w 0x1104501839f08ae 0x115e26c86748883 0x158c0e9844110e5 0x11061b687cd0a82) (w 0x16e4257c5d90e75 0x16b41b687cd0aca 0x167e2a084410b4a 0x25ac3e7c21b0ba5))) (q (q (w 0x150422085a50b3e 0xb2c0758b588fb7 0x9400d811d0df2 0x1ccc395856316c6) (w 0x164031815a901f 0x1c4c40781bd0012 0x1804396843f1356 0x9e413e82970532)) (q (w 0x23e459489a30c56 0x2e3c1b7873f0336 0x167c3a087db0ae6 0xdb43e6856303a6) (w 0x11042d285ad0b56 0x9fc4d1459f8a82 0x74c5c7836f0336 0x16941b687cd0ac6)))))) (q (q (q (q (q (w 0xdbe2cf85410882 0x1f6e1a7862315f9 0x1f6c4bd857906a5 0x9fc300819b0b82) (w 0x1f342b181d301a6 0x11044b585a506da 0x167e1b7859f0a82 0x24940cc86290ba5)) (q (w 0x180c4d183530af2 0x16944b5836f0b3e 0x1f342b181d30882 0x4da1b6c54106da) (w 0x195439f436f80c6 0x167e24584950883 0x1c123e6c12509a9 0x1e723edc495093a))) (q (q (w 0x1c3e3ed870f092e 0x1c0e3c584a50e05 0xa6c2fe80d30519 0xd3c1a884248fb7) (w 0x2496216860a901f 0x1c0e38787030f21 0x2f5a387c29b056d 0x1be439f849d094a)) (q (w 0xadc065828c8f23 0x6b40cd49358576 0x1cfc24a8732928b 0x264607c873292ab) (w 0x26ae01880f7023d 0x154501c3db00ed 0x282e0ab815d0cea 0x8a41f389710e71)))) (q (q (q (w 0x1cc45c283ff0fe6 0x2e124b8c7290dba 0x1cf220ac4150842 0x29be39b8a2386da) (w 0x2bf624586550e05 0xbbc17881f71329 0xff426f851c932b 0x1b161ab86c49603)) (q (w 0x1cd2594c315068d 0x198a5acc6dd02e2 0x137c49e86490676 0x30160fc891a97af) (w 0x1364460c8c10bb5 0x302e1fe89ed1813 0xd4a608c5bf0ce9 0x6401f46318c62))) (q (q (w 0x305e06d81209827 0x354131860d0545 0xc0c09f82e10cc6 0x306e31983529833) (w 0x30761a68351098d 0x1142350c21b0d41 0x16457b445188f6 0x2bde5ac872e88f7)) (q (w 0x2e0a60fc179157d 0x6645ce44118822 0x30860b48938973b 0x29a2362c35b0d89) (w 0xc04e4a69894e 0xa1c5e6409b8136 0x2d7e0038b5e813b 0x2c5251bc34d146d))))) (q (q (q (q (w 0xbf41a04b1582de 0x308e10a85ce979b 0x2ef61ad83ff1779 0x30964d1863b0c05) (w 0x1542613c3090cc5 0xffc37a4c298a72 0xffc38d4c2b8f12 0xd6c2a94c2d8db6)) (q (w 0x30c614b82b8985f 0x30ce14680050389 0x2fa261ac01f0575 0x30e615d8c378376) (w 0x30ee2af838d0b19 0x30f639a81890db9 0x26da61fc3fd0802 0x13843894c4191f2))) (q (q (w 0x168c03281fe9887 0x1b1c2b84c458b4a 0x1b1e0e789348ae3 0x1df2623c29f0ca1) (w 0x22374c6e90802 0x9dc15b4c498126 0x194414d82b89897 0x313e4ee8346989b)) (q (w 0x1952628c50b0201 0x2b3c3994c5392fa 0x16944b585d298ab 0x2e8e5d1856298af) (w 0x31663cd8acf0f15 0x174262dc3a50b35 0x1b3262ec5e707b6 0x309439e46cd87e6)))) (q (q (q (w 0x1061cd804098bf 0xbba630c3db00f1 0x22fc1774c638192 0xc440cc8859117f) (w 0x319e2dc89be98cb 0x4c4634c0c90571 0x31b607c82b898d7 0x150a637c5c70ce9)) (q (w 0xa0c51c8c25036a 0x31ce21a8bce98e3 0x2a3e2e38635151d 0x28e263ac21505d9) (w 0x216263bca91039e 0x137c2914c79845e 0x1a4e349869e98f7 0x2d1c17880630261))) (q (q (w 0x31f629786528d3f 0x20ba63fc5670c8d 0x9f439e4c8184fa 0x32160de85449907) (w 0x148a643c0d10c15 0x9245e34c898816 0xdc0cd4bc7849e 0x323607c85109917)) (q (w 0x1b72647cc6d0a21 0x59e0af8167178e 0x1cba648c6050e79 0x2f820b3c16902ce) (w 0x1fa40044c9384ea 0x325e4ba8652992b 0xbd421d831d05e1 0x326e04682349933))))))))) (q (q (q (q (q (q (q (q (w 0x3276124824f0875 0x1cf464fc28305d9 0xae406482f49943 0x9c15d4ca38502) (w 0x28e401282b8994b 0x10ec15c4ca78506 0x32ae01281b31953 0x1942656c43b056d)) (q (w 0x12745674caf8ae6 0x32ce27d81309963 0x2f0c5cf8acb0c6d 0x150c1b985609597) (w 0x32de3168be2996b 0x30d2479c8f30be5 0xe4432a4c358042 0xd9c1f84cb98726))) (q (q (w 0x32ee23f88f686cf 0x1cd265ec8df0335 0x13040804cbf895a 0x18e2661c4ad1983) (w 0x8d2662c28304ea 0x10d426b4cc78372 0x332e18d8a3c9993 0x1be2666c8990fcd)) (q (w 0x86c2d24ccf81f2 0xa041774cd198ae 0x3ec15c4cd38012 0x335e0dd82b699ab) (w 0x2e8a66cc183178d 0x121c2b14cdb836a 0x134c4dc866299bb 0x2fac44b85a49373)))) (q (q (q (w 0x2bae5758654912f 0x59c3894beb8b02 0xd6c3984167862a 0x338624a852099bf) (w 0xc444ce4ce38e66 0x122c64b4ce58626 0x143c6714ce7927a 0x29043988ce70e7e)) (q (w 0x1cd427782f702ce 0xc5438983170e82 0x1ce20b3cce50e76 0x339639e8ce386da) (w 0x1912674c57b15d5 0x33ae2d98b130932 0x1812676c31b05dd 0x6b415d499b9336))) (q (q (w 0x33c60f58b4699df 0x1942679c24b0851 0xc5c1764cf58c42 0x33e618b867099ef) (w 0x5740ab805500ed 0x33f6092871299f7 0x33fe3a88bb70e91 0xd1a680c325068d)) (q (w 0x92c5514d039546 0x69c1134aa384a2 0x1d540d387a69a0b 0x1a6e131869a8f4f) (w 0x2eba683c27d140d 0x76c1134baf83e6 0x342e65582ba9a13 0x343605d82690565))))) (q (q (q (q (w 0x64a687c3db0ba5 0x220e5c1cb0526 0x9414f820918c6 0x344614d82b70572) (w 0x291a5b8c43516e1 0xe943d04d138c1a 0x34561f483e706b6 0x1fbc3a881a70f41)) (q (w 0x1c1444d178456 0x2dc0ea82589a33 0x10ec63c82b69a37 0x31e611b823d0336) (w 0x234268ec2830c09 0xc144d44d1f8802 0x28be2018a2e9353 0x2332690c95f0889))) (q (q (w 0x8fc0cd4d238a32 0x1aa2693c2391a4b 0xaea275c4ed09d6 0x24d2276c1bf01ea) (w 0x1afc29e4d298bd2 0x183c30c87249a57 0x25a60de89688e4b 0x16da696c27b05dd)) (q (w 0x17742ec84030416 0x157c0eb8c3a8b6f 0xb2416086829a5f 0xb2618385708583) (w 0x1ad22b8c12d0011 0x196c2ec46b5817a 0x286c0044d318c8e 0xb0616086a89a67)))) (q (q (q (w 0x148269ac0950405 0x194a513c33f144e 0x6c46034d378982 0x1a442da4c078a82) (w 0x34e61d685a68b6b 0xe41a94d3b8b76 0x182c4d184449a7b 0x35061ff85229a7f)) (q (w 0x13526a1c1cf038d 0x23a26a2c6650b26 0x102c63d49c19382 0x13be277852298f7) (w 0x40a22bc5ad08ad 0x351e08f812101ae 0x16046a4ca550ca9 0x35365ee85349a97))) (q (q (w 0x19ca6a7c4c10c5a 0x15b443c4d518c42 0x355627085229aa7 0x20dc5c685ad1105) (w 0x9a468682e0906f 0xa9e15382269107 0x20da5cacb950ffa 0x128c28e48378a82)) (q (w 0x98c26f89b89a1b 0x137c3314d5785c2 0x356e0f282de9ab3 0xa226aec5410b51) (w 0x155c1f84d5f81a6 0x169a02ec1ff00ba 0x33a26b0c20f0436 0xa6c4b94ce9832e)))))) (q (q (q (q (q (w 0x114c4da4d6397d2 0x9e431486050572 0x359629c85f6936b 0x33d26b3c0f10011) (w 0x27ba549c82d1526 0x20b467a8d51072e 0x16241cb86529ad3 0x2312530ca610c5e)) (q (w 0x6742a94d6b883e 0x434380869adb 0x27c66b589f09adf 0x35ae2bc84c30ca9) (w 0x97e245825f0bb9 0x22ea6b8c58306a5 0x6b449a4d73874a 0x15cc12289589aeb))) (q (q (w 0x35e649e87789aef 0x1eea139c69d04e5 0x6c08e469d89be 0x280e501815a9af7) (w 0x28626bec4350be9 0x24f43a04a1983ee 0x57c3e8c7d11aff 0x3264109815a9b03)) (q (w 0x329c0044d83863a 0x125449c87129b0b 0x57c49cc73f0e82 0x360439a4d8782ee) (w 0x362e1aa83f09b13 0xd026c6c2c30685 0x10146c686a91352 0x24f42918493091a)))) (q (q (q (w 0x1b740af840589be 0x364639581771b1f 0x1d02187c693061d 0x24c49046939b22) (w 0x74c6c1843a9b23 0x194408981150576 0x360c0cd41158ca6 0x15c0ad4d839276)) (q (w 0x242439e4d9385e2 0x2465384df1b2b 0x365e42d8123025e 0x15ec39b8545112d) (w 0xbdc18e82e70336 0x19546c180091b26 0x18346628ae901ba 0x98c1418275022a))) (q (q (w 0x74c32a411590b6 0xc6418e81130336 0x45417782b9056e 0x1d046c486931b2e) (w 0x170e2e185a6822b 0x224a349c3090e35 0x13a4673489386b6 0x1d0444bc7130612)) (q (w 0x45608a8d8902be 0x2e3264dc1f91935 0x2bc22ffc5fd0bfe 0x339a578c6510c1a) (w 0x57c6c1c7130612 0x366652a86529b13 0xd4c6cdc5850ca9 0x225e0af88969b3b))))) (q (q (q (q (w 0x1cba6cfc1f30b85 0x8240cd4115822a 0x368e04a82349b43 0x344e2398d130be9) (w 0x2ffa08ac1150e69 0x1cec34f85a70816 0x66c4cf820f0436 0x194c2b281d70536)) (q (w 0x59c290848b0b3e 0x57c3a08bd90dba 0x57c49c818302f2 0x122c290493982f2) (w 0x4741cd803e97ff 0x1406480c303ae 0x24f4098848b0b3e 0x59c17782ed00c2))) (q (q (w 0x60c0bc815f0e82 0xff437749399272 0x66a372c8c90dca 0x2326004892d18e2) (w 0x1ed208ac9390229 0x148c290840b092a 0x45608a8734925b 0x1d0249cc57b0ac1)) (q (w 0x36226c7c72f1b1e 0x45426c8d8f02ee 0x3626395872f0e82 0x3624670cce10e7d) (w 0x362608a84d902be 0x53e0a7814305dd 0x29226c7c45f1989 0x36246c784d902be)))) (q (q (q (w 0x361a6c0cd81022a 0x36040a7818f112e 0x225e08a87410e5e 0x45444b81790a09) (w 0xe5c26341158e6a 0x225e329865108b2 0x1bea6c0c58506a5 0x1bfa584c8871612)) (q (w 0x1be2443c887119e 0x7cc5c748cf81d6 0x362623585f49b0f 0x50c5338d510515) (w 0x1bc26d2c321025a 0x10d46894da79afa 0x33c416828a9b53 0x1da6d5c11515b2))) (q (q (w 0x35c100815b0b7e 0x19d41458215000e 0x36a439e4dad9aa2 0x167a6d4c8030c42) (w 0x36b44f788730b0a 0x2b64190817705e2 0x32c08e4daf8916 0x20b4316828b10aa)) (q (w 0x36c656c80370ca6 0x18846d48d890e79 0xbc40cd88030c1a 0x36946d74d8984c6) (w 0xc7c6d58d889b53 0x36a40c78db10336 0x3626245811515b2 0x188467a855716dd))))))) (q (q (q (q (q (q (w 0xfc41aa8ad10e7a 0x22c52a840f06f2 0x1a7c26184bb0006 0x36946d58131031e) (w 0x45417582e9019e 0x2dbe31089b6881f 0x66a6d4c9ef1b59 0x19d26d5cad91b62)) (q (w 0x16140cd821515c6 0x2b646d689ef0caa 0x36a26d7c32105e2 0x36bc26189ef14ce) (w 0x57c190817705e2 0x36be27085209b53 0x103c6d48db18e26 0x1cd46c4811502be))) (q (q (w 0x16fc52a8d9c881f 0x85431682010336 0x20c453386750ce6 0x3626190814f05da) (w 0x168a6cec0370239 0x18846ca4a95952a 0x30c6ce819b1006 0x20c409181310192)) (q (w 0x36a656c82ef05da 0x36a46d9c2f70681 0x1cbc245871309c2 0x36c439a4da98e6a) (w 0x36240c78da91b63 0x103e08a815f081e 0x98c6c4cd7d0e79 0x122c329860d0506)))) (q (q (q (w 0x102c6d34da9881e 0x18346c44da78a4a 0x369c39d4db58ca6 0x19d433985c50c1a) (w 0x36d42618a5513de 0x98c1418da90e6a 0x454190840f02be 0x20c40044da782ee)) (q (w 0xc846d38da99332 0x369e207885b022a 0x36d26dbc69f0b4d 0x1cd438984e117fe) (w 0x103c0af82630506 0x28f44184da79b4e 0x19540e98009147b 0xadc4cc811315b2))) (q (q (w 0x103c42d8da70572 0x171433a440f822a 0x18b42bf89ef06a6 0x8aa6d3c6530caa) (w 0x103c3994db9834e 0x226c39f440f8a1e 0x36f6397872b1b77 0x37062078dbf82be)) (q (w 0x1cfc38984951b5d 0x136445785f49b5f 0x125421a8521115f 0x57c190873f0e7a) (w 0x37161d985a69b87 0x36ba6e3c35515a1 0x98c6e082831b86 0x370e08a840f02be))))) (q (q (q (q (w 0x372637885070f65 0x371263ac31f18e9 0x1fb45674dc583fa 0x1cfc24a8dc90fdb) (w 0x8042dc859d1a7e 0x20c433a812d042a 0x53c19082ef05da 0x19c2100c15f02ee)) (q (w 0x359a6e4c31b1a22 0x372e15c8d6781ea 0x3704100815f1b5d 0x454207850f1b86) (w 0x80628787330e6a 0x21aa207cdad05dd 0xbb210ac199042a 0xc7c516486b917e))) (q (q (w 0x28b610782f0917f 0x14422cfc5650b3d 0x37062338dad8402 0x150c6e1c5bf14a9) (w 0x33d425d857b136e 0x188413e819b0ca6 0x31be18f8c6e9b9b 0x373e37982c70dbd)) (q (w 0xd4a6e8c2c7067d 0x16143594a7b94f6 0x2b6432a86530336 0x94c0cd46b394aa) (w 0x342e07a8d0a9ba7 0x270a6eac35b08e9 0x1cc43a0873909be 0x17f417681f30e6a)))) (q (q (q (w 0x122421684550c72 0x4741cd803f003a 0x194c40381950332 0x14443e08511096a) (w 0xc74097812d0282 0x2aac3c147c1831e 0x3766520873a9baf 0x376e061846301c5)) (q (w 0x1e043c185af1bad 0x57c1268dd90f12 0x17ec2d54dd7896a 0xbb45a3869f0516) (w 0x3cc057811c8517 0xa2c43080630262 0x6640bb8ddb03e6 0xa2c6eb87348517))) (q (q (w 0x144442f84b50ca6 0xa2e10087c102ee 0x1bd23e0c4df0f6d 0xc745164dd789be) (w 0x2152145c18f0516 0x9346ec4a2d88c6 0x217c39a815f0e62 0xa2e100828b02ee)) (q (w 0x376e39183090f6d 0x1d026eec05b0261 0x350436e4d839b06 0x2e2c6f0c7311bbf) (w 0x1cd4100815f1bc7 0x3cc06889369bcb 0x66a6f3c131000a 0x15cc6d08de7153e)))))) (q (q (q (q (q (w 0x194c6ec85810afe 0x217c39884b5100e 0x37940bb87350a22 0xa2e100815f0516) (w 0x1cfc3898309144d 0xa2c6df4a278e82 0x81e103830e8517 0xc3e190840f05e1)) (q (w 0x66c2df8d81100d 0xc3c6d28c7510d6 0x136433986750c5a 0x63c19087311bbe) (w 0x57c6d684b515b2 0x81a187c28b0402 0xd0411482d3059e 0xc3c6df42078686))) (q (q (w 0x85463a430f8e6a 0x3cc0618d9c881f 0x20c417781310336 0x360625a8ad91b56) (w 0x290426c840f0ce9 0x93439d84b5105a 0xd04397440f9b02 0x103c6cec2f71b03)) (q (w 0x5dc0af87330e62 0x374439f440f8e6a 0x103c6de4da58e56 0x8040af828b061e) (w 0x35ec0e2428b9b82 0x74c25a8a6901ba 0xc3e40380f90576 0x3312207c4d90a45)))) (q (q (q (w 0x12d40c78653061e 0xa2c6e0873318da 0x156c6d385889af7 0xc8422384891002) (w 0xa0c15d81d3061e 0x12d407c8807031e 0x8046bd851118da 0x12226bdc28b10b6)) (q (w 0x714534855b088e 0x74c516811d005e 0x201c14186530576 0x36b463684b501f2) (w 0xa2c42d8d7b02ee 0x29a66f18734888f 0x4e45c282d7040d 0x29a439f87290cae))) (q (q (w 0x8040c7844702be 0x289c39a42078e5e 0xa0c6364a2790be 0x66418f8a8e94d3) (w 0xff439d82531952 0x1c4c2708a690a46 0x57c51387310e6a 0x36b407c84470402)) (q (w 0x1cbc10381770516 0x81e310873c8403 0x3634114800d0455 0x361a0852505f2) (w 0xb82145c2010e59 0xbfc673444784c6 0x115a513c7411716 0xd042ed852305ee))))) (q (q (q (q (w 0x10444f744578816 0x10a419785c70cea 0x63c36e84570e76 0x20b439e441182be) (w 0x5dc5e6871288af 0x10460af8a270822 0x1442513ca210e81 0xa2e39a828b0822)) (q (w 0x1f62208c1d704ad 0xbec0c94a6989b6 0xd0435382cf05a6 0x5dc36e84090686) (w 0xf0c27084db0e26 0x1cb424a85250a42 0x804399815f0e7e 0xa2e39787350516))) (q (q (w 0x8ac204c19d0575 0x36362ad83769af7 0x361ff81050019 0x122400288011b19) (w 0x20b40e987db051a 0xaec403865318da 0x2b64006872b01f2 0x1cc45108741096a)) (q (w 0x3639687290a1e 0x226c39580f91af5 0x1b745c2800d0e7e 0x1ca4287873502be) (w 0x1cea006c28b0402 0x290456c880193ea 0x12d438984e11b06 0x31b26c1c50f0e62)))) (q (q (q (w 0xbf46c18da5088e 0x340bb871319fa 0x8040af87350e5a 0x66a006c72f0516) (w 0x8540cd420198ea 0x7cc43642018402 0xa2e6ae819b042b 0x8066a882010ce9)) (q (w 0xa2e4b08ad90515 0x13526aec27d10d5 0xef626e8523077a 0x36126c1c1f105e1) (w 0x23226c2c12d025e 0x66c15c893b01e2 0x29ac14182ef063a 0xc00281309193))) (q (q (w 0x45c22e885494d7 0x10ec676445d823e 0x84c0a94d8d8336 0x360a6d3c31d05e2) (w 0x286c3fd4d83863a 0x26a42754dab85de 0x806533820089d7 0x11726d6c29b0335)) (q (w 0x3d44cc82bb0036 0x36fe0eb8aea88bb 0x4826e0c1f10336 0x1409b4dd1945a) (w 0x24f43ab4dd98006 0x379603881549bc7 0xdbc6f3c05b06f1 0x179a1b7cdd9026e)))))))) (q (q (q (q (q (q (q (w 0x36c08b44118822 0x256415a811e9bd3 0x18b41a98d6b0736 0x35ae52a86550ca6) (w 0x37ae19784ff16fd 0x195441681d31269 0x33d26f7c19b1bdb 0xae415d828d03a6)) (q (w 0x2403681550222 0x13fc6f7819b1276 0xaec0e881169bdf 0x37bc06b80f10336) (w 0x35ac6b489349bdf 0x6640ca832f1bd6 0x66c00d8de89be3 0x37a607a893b0576))) (q (q (w 0x1eba6f9c1d10575 0x21c411647438e86 0x2e042444871855a 0x47c3ed81d30036) (w 0x201c63686530576 0x31b25c0c0f9096a 0x2c1c1784df584f2 0x6d41b74df785ee)) (q (w 0x3c469f436f967a 0x2b5c1724df98572 0x22c42694ad7844e 0x2da458c4350bea) (w 0x150466d4dfb80d2 0x37fe66286529bfb 0xc3c3298cc518d9 0xed42d3430f896a)))) (q (q (q (w 0x143c6f581f30b82 0xafc07681de9c03 0xff446841df8586 0x38160b4884a9c07) (w 0x1cec4fa824d1ab9 0x3b454c833c9c0f 0xb1c32482af0c32 0x2bdc20286dc9533)) (q (w 0xab407781de880b 0x76c17682630566 0xc1416441df844e 0x16bc46684070bb2) (w 0x69c0cf8e0711a2 0xb2631e873903be 0xacc07780ed1add 0x76c02482ed04c6))) (q (q (w 0xdb41644049844e 0x40768d128593 0x21c177868704c6 0x241c269804b0246) (w 0x1cdc164873d086a 0x2840248011034e 0x2e2c3a08729080a 0x1ce2008c3df0e56)) (q (w 0x196c1b687250b2e 0x67c19e8737060e 0x12439e8225034e 0xb1c0b88bd7120a) (w 0x4439f87d1092a 0x1cac3a0851107be 0x4639487330e5a 0x600086890255))))) (q (q (q (q (w 0x270c48f804b817a 0x21e1d284df1c0a 0x76c21a898905e1 0x101416482290e7a) (w 0x1cac6dc873709be 0x98c54c412b8e52 0x67c39c82ed03ce 0x8ac1b681db034a)) (q (w 0x1cdc482873d0452 0x1cfc24a82c71b72 0x1ca4399872b0256 0x21a008c7410022) (w 0x44396412b83ce 0x8961fe85dc8023 0x17042ce8dcd05d9 0x2b62164cbbb0b52))) (q (q (w 0x1342202cb231b86 0x13642ec85f70b22 0x11dc100873b0556 0xd542b2857b0ae6) (w 0x151c21a85630abe 0x8060ce87390e7a 0x193c4b68565095d 0x35442d683d714aa)) (q (w 0x1cdc10086211776 0x80639c81df034e 0x15ec2458dc70ac1 0x6740d387370516) (w 0x76c0f982270336 0xb24202873d10da 0xe72100c7330402 0x104c01c8b6b06ca)))) (q (q (q (w 0x192c39b89ef0aca 0x18340ce81a70ce6 0x77e163864903be 0xb2634d8d0905d9) (w 0x1ce41b68737034e 0x104e2b0873686cb 0x21c2257c19d034e 0xd542b284af0092)) (q (w 0xd9439e8ad10c96 0x5c45ac871303be 0x1254163834302d2 0x14441ef82010e7e) (w 0x167462040498e66 0x2e7a0efc6710ce6 0x124394420196ee 0x25e44e140498e56))) (q (q (w 0x35442d684d90b2a 0xd961d286211776 0x2eec257c5bf1b31 0x12439645918c42) (w 0x370400440118022 0x89c0ce82bb01ea 0x1c4c6cb82f103b6 0x36a414182751c0a)) (q (w 0x12642d87330e82 0x232232dc2830e79 0x2f5c43e873d1b0a 0x1ccc39f84950e82) (w 0x1cfc24a8c210e26 0x1d0439980490d0f 0x19c41eb86728093 0x10d452a85f50c1a)))))) (q (q (q (q (q (w 0xa0c39e82631b6a 0x1a26399885b1b52 0x14840b48d850e25 0x21ac63a867509b2) (w 0xae2438c28305de 0x22c645888c984c6 0xaec4bcc19d044d 0x22c409182f103b6)) (q (w 0x22c639e8acf01ca 0x1a2439f849510e2 0x7f46e548718e66 0x2a6664f82831313) (w 0x22c25b5cdc9173d 0x1a2439f84951532 0x1ca4024873310e2 0x4ac042822a8093))) (q (q (w 0x11c1144689844e 0x44024872c90e3 0x21c438891e8023 0xe9434481a50256) (w 0x1cac28787310e82 0x1cdc4b088728093 0x21b40ed8227034e 0x1cac25a836515b2)) (q (w 0x21e39c850f0e62 0x136428b8a350ce5 0x20c04280008257 0x135409180bd1bee) (w 0xcf40b4812b1386 0x21c39f82c71136 0x1ce41d2872b0e5a 0x1ce4024850f0e62)))) (q (q (q (w 0x15440ed8a768093 0x1cea043c1a7044e 0x21c39b8573044a 0x1594306865f0b5a) (w 0x1d045c588070ca6 0x89625a850f0e62 0xd9615681a70e6d 0xd8a112c2250e55)) (q (w 0x17c4251851b0866 0x1cf429d860f120a 0x26a41b686c10d62 0x6940d3819f0e6e) (w 0xb1c44d833d0592 0x1cc423382250e7e 0x1d042c7872b0a1e 0x1cdc0ed8d04833f))) (q (q (w 0x1644202828b10da 0x3432112c72b096a 0x10cc269428b87f2 0x2ec000436389aa) (w 0x37dc1318083055e 0xa2c1b1812305de 0xcf439b836d0e7a 0x5a409581a5034e)) (q (w 0xb1c396889b0592 0x1240cf82250e7e 0x143c398872d0e56 0x3e420486888093) (w 0x2ee3a0850f0e62 0x194c08d8a2d18d9 0x67e07c84b5061e 0x7446b58deb0335))))) (q (q (q (q (w 0x31b408f82bb145a 0x12d456c86530236 0x76c4bc41a581f2 0xb2664f88eb044b) (w 0x2a3c39b892f0335 0x165413a873b10a6 0x2dac2d682b912a6 0x69439c82c90a8e)) (q (w 0x1cb439c83a50176 0x2ee07c850f0e62 0x214178812306c5 0x674113822b03b6) (w 0x1cfc5eb84a30576 0x2e2c3a0819f10fa 0x1cf407c850f0e62 0x254c39d42c99532))) (q (q (w 0x6945b585ad0b72 0x12405d8a990592 0x44287872d0e62 0x30ba008c00d0e52) (w 0x12543254049834e 0x25fc32a40bb858e 0xb2668e873c834b 0xc3e4688d230681)) (q (w 0x15ec2b280870e6d 0xc642d6819b0ca2 0x18343898665063a 0x1ce45c58d591c0a) (w 0x21e17b8741061e 0x192c482856714dd 0x1cfa1b1c2c7092a 0xc3c39c8363010e)))) (q (q (q (w 0x1d0417b87290e76 0xd8e539819a810f 0x2d64389831913e9 0x1d0417b83411c0a) (w 0x21e399872b010e 0x1c4c5ec816919cd 0x44043872c880b 0x1e042d78782810f)) (q (w 0x10ce06e81208813 0x97e1fe825f13d9 0x1cb228dc35b0ebd 0x21e043801117ee) (w 0x1d046ac860d103d 0xb1c19e468985ee 0xbdc344873f0d63 0x1cb417b8bf50e56))) (q (q (w 0x1012043c011010e 0x10163a082f7063a 0x12ec0e78cc5056d 0x1a262c08a730ca2) (w 0x1ce4288888f1b89 0x1a2439d830f09be 0x243a082f7162e 0x216c00884051a16)) (q (w 0x3444523430f810e 0xc3c38983371842 0x4404384050e82 0x1d043438732861f) (w 0x445fb8087061e 0xa0c15c430f8e5a 0x2a84343c73d080b 0x67c3a08b8b0e7e))))))) (q (q (q (q (q (q (w 0x47a0cfc0f905ee 0x138415d81d117fe 0xc7c3898ca902d2 0x3e4396819f0642) (w 0x21c008800d061e 0x154c2cf84748023 0x19f433b80ef0026 0x1ff40f182c3057e)) (q (w 0x69c4418db9044e 0x10d42fb408785fe 0x14ec187c26b033f 0x19f441b86950e7a) (w 0xb0c15f87370e72 0x1ff404381db03ca 0x77417f872b172a 0x1ccc3a0872b172a))) (q (q (w 0x1cfc16387fc810f 0x21e3a0872b010e 0x1cf4306826b1b11 0x29546b486530587) (w 0x19cc3068b708b3f 0x35a42cf873d09fe 0x5a45e6459f8e56 0x167c360c7130d13)) (q (w 0x19243068ae48b3f 0x1aa42178014906f 0x15b433e86830d2e 0xbec17c88718ace) (w 0xcf405d84070806 0x12541a1812b0a3a 0xf7c288412b858e 0x1cda095c12b1107)))) (q (q (q (w 0x89c29b854b1486 0x16e439c81e517de 0x2ec33885650b5a 0xb1c324860d04a6) (w 0x4ac39d84950e56 0x1cac163834316b2 0x21c2cf873f0e66 0x4ae00887330e52)) (q (w 0x29a20b4c1690e35 0x27b42b6856b09ba 0x79469c87388b3f 0x29545be871b83b6) (w 0x183433286530b5a 0x1d045c582ff1ab2 0x44095888f8a22 0x101c2da48b18e52))) (q (q (w 0x199430b83c50d4e 0x1d045c58d590a3a 0xfd42da43c58326 0xf122dac51d0cca) (w 0xb4c5be81e503ba 0xbfc24a87fd059e 0x17721e2c73f0e82 0xf122cfc3fd0b3e)) (q (w 0x4439987291162 0xdbc49a48b18256 0xf6c1e9819b1bde 0x13fc33986750c5e) (w 0x35a43598511069a 0xdbe16b86c11be2 0x101c20188710c95 0x1254290851d0676))))) (q (q (q (q (w 0x19143ff89b290e3 0x19cc33a860d0b5a 0x21c426c84dd09b6 0xe46fd47ff892a) (w 0x27bc6f4800910de 0x19cc06d82a304ee 0x20dc324860d13ea 0x14745ac833b07e6)) (q (w 0x20de34487130a42 0x7942cc84cf15ad 0x19d42d685b90e72 0x1ffc39d883709b2) (w 0xbe417d849507be 0x133e1b7873f0a22 0x1cdc00a836d1099 0x12542db85670ad6))) (q (q (w 0x108c4ac45b78e72 0x227433889f104a6 0xf7c2db873b0b72 0x144439c81db0cae) (w 0x19f434886970d92 0xb4c5be81e503ba 0xd0419e8b59059e 0x1cfc3448713099e)) (q (w 0x1ccc006872906de 0x4ae458812b0022 0xf120e8c1d10da9 0x1ccc3948087111e) (w 0x137c3d840878022 0xccc10e815486df 0x7941538d5a843b 0x33d41618650854f)))) (q (q (q (w 0xcb40cd872b03ae 0x4ac3448713065e 0xb0e04380110e66 0x1acc28885bf0e35) (w 0x1c4c0f2832f0e72 0xb0c17b868916fa 0x1ca4008812b010e 0x1cfc358872a8587)) (q (w 0x195c2db8800878b 0x1a4435286c91106 0xcb40f281dd0326 0xb4c3898b5916fa) (w 0xcf43448341059e 0xb0c17b83c50e7e 0x4ac00887330e52 0x19a42574087810e))) (q (q (w 0x16941088c448257 0x18046af86028587 0x108e49d8dfc878b 0x1caa257c26b0e79) (w 0xa9e0f282a716fa 0x4ac4b085450585 0x167a095c4b5105a 0x29d439d81dd0916)) (q (w 0x1cac07c825316fa 0x4ac39f82c7059e 0xcb40cd82a70e72 0xcf43898b59065e) (w 0xb5c17b86890682 0x1912095c50f0e62 0x2eec21e873f093e 0x214c29c854b0d6e)))))) (q (q (q (q (q (w 0xe3405e87370d02 0x13644f789c309aa 0x19c433a85370c1a 0x2142d6859b033a) (w 0x35cc1d282270106 0xb5c39c81e50fe6 0x16e41268970854f 0x29e42f942cf8852)) (q (w 0x19c433a860d09fe 0xb3c39d89530b5a 0x1cac2c8873d04d6 0x143c39882d71702) (w 0x27d43148a36859f 0x19d44b889ef083e 0x18d221ec5b90ce2 0x27bc1b68039182e))) (q (q (w 0x159c33886750e6e 0x17742d6848b16b2 0xff44a98c0b0ff2 0xb3c39f843d0e76) (w 0x4ac3448713054e 0x143c398846705ae 0x98c29b86088257 0x356c2cd842d0bd6)) (q (w 0x18340f283a51386 0x1cac0ee8b7c854f 0xb1c1698a290b6a 0x207c39f828b0c82) (w 0x183415387fd0526 0x1d045c582ff1ab2 0x21c28787310256 0x36008800d0e52)))) (q (q (q (w 0x19fa008c625195d 0x17ec33840878252 0x76c2d6812b85da 0x14dc2a3859b0b2a) (w 0xa9e6f9811e8527 0x1cd2167c21f0b49 0x49c043400d801a 0xd4c2df8a94810f)) (q (w 0xf04306865e887b 0x123402783ab0ca6 0x241c269848b0926 0x13e26f8435159e) (w 0x2e9a1d5c94712d5 0x3439743c1833a 0x10c62188876801b 0x1c62267c5fb0ca1))) (q (q (w 0x3684004454b89c2 0x166e0eb88728b23 0x33fc68b8db90ebd 0x94412786e5170a) (w 0x16d652287388b3f 0x1cb22dbc3ff0db9 0x13843e645eb96ea 0x1fba304c7130e5a)) (q (w 0xbdc1a38183170a 0x1ce4396826b1ab6 0x1a463958729001a 0x1ce41d285b707cd) (w 0x59c1a346a5970a 0x60c35246b1801a 0x3439486910d62 0x1a4639a873d0e62))))) (q (q (q (q (w 0x1822352caa3068d 0x1ce43988609874a 0x1ace125819a8d63 0x1fca35bc1790d61) (w 0x2a9439c824f170a 0x1adc1a38729001a 0x75c60646b7801a 0x6641928bc28d93)) (q (w 0x92c6ae899e8dab 0x1cea3ffc3170e37 0x26fc2d688378bb6 0x1b940af852309b2) (w 0x1adc55981830ffe 0x180a35bc00d0d22 0x46a3ffc297053e 0x1ce2426c48308f2))) (q (q (w 0x9543948b850fe6 0x2a41ee47f3801a 0x1fbc3c0486f8166 0x15842cf48718eb6) (w 0x75c43883e906aa 0x1b941278b85039e 0x167e1a389dd049e 0x1eae3b181e50f55)) (q (w 0x15942a685610f41 0x1eac2ed85dd0b26 0x6741f383e906aa 0x164e11588710452) (w 0x1ca4006859f0d61 0x1b942c9459f8fe6 0x167c0c18593970a 0x167e394800d0fe6)))) (q (q (q (w 0x1c6a358cc1f133d 0x34125899d0622 0x1cea2cfc59f0d22 0x1cc439c87411c06) (w 0x167e39a86b70b3e 0x1a4607c8a0f18d9 0x1ade31489b50ce5 0x1c6e0cb819904b5)) (q (w 0x1b72207c40f0ce9 0x23443a047ab969e 0x1cb40f28b7c90e3 0x60c1a382f70e72) (w 0x164c006859f0e52 0x35ea2c9c7290fe6 0x60c3f9cb85191a 0x167c3948317068e))) (q (q (w 0x164a441c593001a 0x35ea447c00d02ce 0x223c1a381151322 0x164c4418cd9170a) (w 0x1cd4006859f0e52 0x1b745ec8d408b27 0x277c2cfc7ab0e82 0x341a386a504aa)) (q (w 0x32352c7350e62 0x355438948839152 0x25043d5888f8dca 0x1cd400686a51106) (w 0x16b42ed87a29107 0xd540ed85a70ac2 0xf9c1f48229073e 0x1cfa458c081177a)))))))))) (q (q (q (w 0x19942ee825f1626 0x1d0439d8bd914a2 0x1cea12fc28f05ee 0x307c12f890787fa) (w 0x1254362425f8e66 0x176c2ee8b010b62 0x1bd437783e914a2 0x73c3728b851162)) (q (w 0x66c0e4824f03ae 0x85c2c9873304be 0x1a940068729068e 0x22e43dc425f9106) (w 0x169c2d686650eae 0xb8c26a81db073e 0x181439686c599fa 0xa5c14e885f109a))) (w 0xd1c17b8c1f053e 0xdeb 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2139948428184489377798),(6,123158188638361),(7,396364601266618375),(8,1121529914053157045),(10,98531217830747915955060808),(22,1080987069898670224),(32,1049431082355728518),(36,3837386685927263756335),(37,3062420740409147867142),(39,616531922739210905907324633110),(46,38718451175941767950235793873742168235),(67,222655064268806),(77,113261375783055),(78,1099011912359174291),(81,8265100726655300206736),(82,127558851780679),(93,4464580493531110973495),(138,9298167922281287983191),(149,76473524271219437389439146),(153,12483526811),(154,1040432131183337622),(167,995398333932773533),(179,123158255870139),(180,7600761173241754034209),(201,222104838832168),(207,63228495978546),(208,31131758528153741401669642),(210,1121515061384069190),(212,1067476271821914268),(229,1819518574713471015),(232,126455515504777),(239,76473561196237181991485611),(256,9335169527061367193779),(257,8633913992245169733770),(259,139104933027954),(260,134702725243019),(266,73148682903179255057121453),(270,41875144472763757057525538908229812372),(274,11476983855),(302,131954281660560),(303,554661822732042018490350837839),(311,14352084835742194417670),(312,34456378341592113233592338),(313,34456525915544701164929030),(325,544988887400439881),(329,76473192189272273426669642),(339,7969817691493806317718),(352,36573105438660073663946796),(353,8707921672960839467182),(356,1098993770350174322),(359,1058470169930997930),(366,34760565358550211042435099),(391,517967839056322615),(421,220457719136328),(432,76473708765686172778922184),(433,1121528812863389868),(434,1035858704312188975),(435,7674777890850203615367),(438,16309379303),(439,1135035756072149085),(444,69520909405732027682111622),(451,66528037666919),(454,127008761258150),(469,73450914529229594131062918),(478,53331481591834),(479,51132592922694),(480,127008760193063),(482,9003105606937009897652),(514,133603213631638),(516,8855491110951476633678),(518,132505379938511),(519,9335115454169695780896),(520,72846488431838485972091024),(521,127556637737062),(522,1085491219280551951),(529,601709892007956818701038461081),(531,9298244509318174744777),(532,139104932995244),(536,284752506234715910802440798214),(537,7969952794534623781000),(541,842273747646120104),(542,9335110971468507898056),(544,15571026040),(547,98410317701146),(552,14564352151),(555,139104932790386),(558,824246703209259143),(573,111611974123661),(578,11678310442),(596,119311441690777),(599,133044866834483),(615,1121529913449144499),(629,37782510950181813489213480),(630,127005875183751),(631,563003285104230429),(642,138553499295900),(643,508960090112655377),(644,138553297805468),(653,8486339991271142645818),(677,864776896872423488),(696,842259452384067718),(709,9150670557827942711496),(712,9039746863817274048646),(713,1053965471932858521),(717,15637840043),(719,1134992877668802639),(724,9335174031210683580598),(729,37783101318056363772248104),(730,128649035112474),(731,79171347423311),(737,1058458625931321514),(744,9298244509318241714380),(753,9003105586046356045980),(757,837732756368056358),(764,626471110829865672536963514556),(767,136905506840755),(772,837755299779321935),(781,36272091640008665385730100),(792,1121531011081502901),(794,9150688575525389566132),(813,102816619585650),(827,213856219643910),(828,128654538793098),(829,216055242899462),(830,213308745809960),(831,222652312666118),(832,224851335921670),(833,224853617901608),(834,1139543212648267957),(835,102816619348082),(836,53330676506653),(838,3318049),(839,3350817),(840,65289927314005407328051336),(841,7600761188634916823101),(842,3187043),(843,3187015),(844,846779546028261515),(845,806210858115325990),(846,1135043453593067613),(847,914334090999971996),(848,15906717905),(849,195168951697480),(850,8892339563105910784153),(851,222656742391880),(852,224306009833544),(853,1090000867430719627),(855,1824024375511933004),(856,132504104444057),(857,132504104632488),(858,34457559077345613054541851),(859,9335146993666846286005),(861,136904701575369),(862,481941790816600143),(864,85768417058875),(866,623994928482707799157980495931),(867,1089973376687440041),(868,15503999145),(869,33853944816845430664527916),(870,623996742093032377856328007761),(873,68723436568605),(874,9335151511563211907253),(875,12685050024),(882,1080977169931051089),(884,8265069165717538734161),(890,41875448788143832622955181526115156121),(891,9150287705671201398812),(897,1117015867252736089),(903,134702456807590),(907,1008908581582118970),(909,131953543463056),(914,37783396502000237560561704),(915,138548934877277),(929,9150639005139001606187),(933,9150593984536427307062),(968,16644243545),(978,1089997560506671187),(979,9150620988537844391975),(981,85771571437601),(990,508960089509019718),(991,14832836817),(992,1135039055009685597),(993,9150621011627119288416),(994,9150621011629736509529),(995,9150666047626010296409),(996,783720353071489158),(997,1058448728246075526),(998,50582501416989),(999,138554573168844),(1000,1135043452049481760),(1001,544999334170386520),(1002,79172421296209),(1003,131951059804241),(1004,3099395317540793450536),(1005,134704335896755),(1006,1117024664621293736),(1007,9150666051479267770566),(1008,128656485195914),(1009,116562259992721),(1010,71334740879533037279838348),(1011,1058448728514674830),(1012,100617059246215),(1013,129204092354606),(1014,824256596061913175),(1015,58827831894030),(1016,102261762416654),(1017,8265069187160700223535),(1018,544988887064903712),(1019,544997683292143673),(1020,4464621025927287545888),(1021,1094477525801844870),(1022,68723839295544),(1023,133605830926517),(1024,12080783472),(1025,139104596893867),(1026,1139543212648366288),(1027,136904768675993),(1028,1139547611231568050),(1029,1139543212648317130),(1030,851266649557827642),(1031,1080981022584717456),(1032,103914385932352),(1033,102814874558598),(1034,9298028310144358809756),(1035,139103322218696),(1036,139102986404013),(1037,139102986444973),(1038,136354474958935),(1039,136905573982361),(1040,1121529912374952103),(1041,16712106153),(1042,9150593972441799458873),(1043,106114953109676),(1044,106114953109672),(1045,213310893555784),(1046,139104933011672),(1047,12953485487),(1048,103366643826827),(1049,1062978718233223343),(1050,1139547611231699122),(1051,16107012176),(1052,1139547611231748312),(1053,1085494517078286505),(1054,15637840044),(1055,136904298733721),(1056,103916131229862),(1057,1040437629479739567),(1058,1044962120432017583),(1059,1040432130981970062),(1060,1134992872366907451),(1061,68723839074333),(1062,968389929100058772),(1063,544997684231585830),(1064,128650578813027),(1065,133056611278947),(1066,116560246309013),(1067,9334975834338937225364),(1068,869297544702107818),(1069,102816619372691),(1070,292766415130460189),(1071,138553498763357),(1072,129206173802669),(1073,1135039063399211180),(1074,1080987070167130256),(1075,481918149437284378),(1076,4612167936026263920666),(1077,8633923006042299809964),(1078,8929070911221921120426),(1079,8707854107422428897417),(1080,138546049278032),(1081,12080996520),(1082,8633918497494601515146),(1083,3099395317538511470598),(1084,1918659564040838266886),(1085,544999333096259609),(1086,138555109056627),(1087,54407565543407564495143048),(1088,977373487780929670),(1089,9335061420874940022937),(1090,563016481592983602),(1091,1116998270905163831),(1092,8523413693231168815273),(1093,131949784834155),(1094,1139543212648243404),(1095,8855364982675394535456),(1096,544999333096251417),(1097,3800470679781707800623),(1098,129207784136843),(1099,9187577550176570228888),(1100,129207784038539),(1101,66524816007200),(1102,1139543212648317098),(1103,1103505068840812700),(1104,76472675203001665288863776),(1105,1139544862318485724),(1106,105561236906039),(1107,106114953085073),(1108,139101174235281),(1109,517967838720778295),(1110,1117027414004408500),(1111,9334899241255139164210),(1113,139104060407989),(1114,9335169527061367455956),(1115,1139544860908855477),(1116,517946946456313882),(1117,486447588594638895),(1118,139104597278829),(1119,1139539910891774106),(1120,1139531664621183056),(1121,139102985756733),(1122,1085497268072218825),(1123,463901551636135983),(1124,12282150963),(1125,1139544860908855483),(1126,563012083009683516),(1127,83568722632727),(1128,68727060914256),(1129,7084252354570109820987),(1130,121510599164104),(1131,1080969475833266320),(1132,136904298930380),(1133,121510196502728),(1134,544999332425170969),(1135,16711876777),(1136,17833685210871661313736710),(1137,1135043461982617789),(1138,136355885326525),(1139,8154415755863763951803),(1140,132506252378321),(1141,1094477526070509718),(1142,1094477526070542490),(1143,869297544030929050),(1144,12953428128),(1145,8929278100439850442802),(1146,954875282531164297),(1147,977398780709625990),(1148,133605831188693),(1149,1121530462063894697),(1150,118209782145162),(1151,1135043461982658740),(1152,1094498968359362743),(1153,100617461874835),(1154,563016481593032760),(1155,131947905556559),(1156,63228093325338),(1157,3099408829990284967942),(1158,127007620407462),(1159,130304812941480),(1160,76171514199766513923891408),(1161,563012083009732682),(1162,106115489833113),(1163,123709622419609),(1164,66524815818777),(1165,134702725243050),(1166,4464621029226963206169),(1167,68725986902042),(1168,96218677321870),(1169,1099011914909311159),(1170,133605830836307),(1171,133604756594739),(1172,508966138500882511),(1173,61057026490673648194666635),(1174,74962255690162136645107729),(1175,1085494518957400233),(1176,544988887400054809),(1177,126455515504774),(1178,1089973376687440038),(1179,569517707998579937309006938246),(1180,1121523314097201318),(1181,100616656593031),(1182,68725987016736),(1183,106115422724249),(1184,139101174210713),(1185,4612122903329330626585),(1186,824257699600760999),(1187,8966176068551625236614),(1188,56221766037669437796352171),(1189,114906549289064),(1190,436899747295928345),(1191,94018714427538),(1192,123708011675801),(1193,62129655521359),(1194,136353803935833),(1195,623996742240588306150480822446),(1196,1035928531555958952),(1197,307045703955143722258691358792),(1198,544997684231815238),(1199,14161469587),(1200,136904701575337),(1201,1121523315976364201),(1202,1121529913046130869),(1203,8560329705974331457736),(1204,1040455772629491847),(1205,129207784546474),(1206,1121530463808970968),(1207,1139547611231781084),(1209,76171514204273412018700455),(1210,134698563764284),(1211,1121529911972389045),(1212,11207565354),(1213,9298276039463033012434),(1214,123709622329532),(1216,1062978719843991756),(1217,626471413208890032881827225804),(1218,1139544312227045589),(1219,972895731105456151),(1220,8670811988391068262553),(1221,1139544861982859464),(1222,6936818042713121456274),(1223,4169428084752130891850),(1225,128101225758808),(1226,6936818041062713122950),(1227,1121528814205984976),(1228,12282380423),(1229,73753441168057331587858579),(1230,132504104632492),(1231,16174817460),(1232,76473708761179823231574216),(1233,133605831123122),(1234,9335151511563212128460),(1235,66497229585940075653529739),(1237,7969961806681882173575),(1238,9150666051479267770439),(1239,9187573055923462799573),(1240,26297235985448724523532298),(1243,1099011914909532372),(1244,8965919329282165276698),(1245,134156726722611),(1246,9187577554025263325362),(1247,1139540462862344379),(1248,9187573055923462873297),(1249,58830046773327),(1250,68727194738717),(1251,98414076256338),(1252,15905726544),(1253,129207783759947),(1254,1139544860908806301),(1255,9298240006267967611082),(1256,544999332492271641),(1257,26297235985448174767718406),(1258,3210111814629904146450),(1259,134697892724818),(1260,9335137998015013961932),(1261,33853944816845430664527933),(1262,106115557032093),(1263,132504104706205),(1264,8855306445777454497936),(1265,16711876725),(1266,139104395862189),(1267,544757697290793403921059741836),(1268,1062978719844114638),(1269,1139545412208001192),(1270,508960090381549647),(1271,139103053611165),(1273,139104060407981),(1274,16174710929),(1275,9335169527061367455961),(1276,66528037437481),(1277,1085494518957662409),(1278,1089999768255258822),(1279,1121523315976626377),(1280,132506990485703),(1281,4807475826508591366795195292188810),(1282,1139544311555875029),(1283,1139544311555596466),(1284,127005875314838),(1285,626464157735231702525732356240),(1286,62871706699349633019265160),(1288,1139516821147566234),(1289,8966180598543021744334),(1290,8929066404872709161106),(1291,1117015867454570701),(1292,846779546028187787),(1293,1058449279075721355),(1294,118207768879242),(1295,563016478237351977),(1296,68723839295520),(1297,15772475506),(1298,463919145969926223),(1299,138542827659296),(1300,37783396483980339681173564),(1301,76171182131347189529133243),(1302,134702188167317),(1303,563012082808397901),(1304,563012082808250445),(1305,9298244509318174605513),(1307,76473487400253687496032457),(1308,133603213631654),(1309,65289816489413132611166344),(1310,9334894773395344654475),(1311,114905475416096),(1312,508960090381475872),(1313,8560329705972183711912),(1314,58830046748698),(1316,1121530454144155680),(1317,1085496717980852429),(1318,136903762043084),(1319,1121523315976511686),(1321,8560329705974532849870),(1322,136903761952921),(1323,136905372786904),(1324,136905372664009),(1325,8892389116998885998797),(1326,1139541013624946888),(1327,562985691509096480),(1328,9335174029561080225960),(1329,1139539913106481325),(1330,1139544860908806325),(1331,1139547609687875765),(1333,10470252679),(1334,76171514204262965718818976),(1336,1139539913106366621),(1337,136905372663977),(1341,9187528003982458257580),(1342,9335137998015416770772),(1343,1040434330542112918),(1344,977398780709626007),(1345,1044962122311344343),(1346,517970587902730319),(1347,136905506881717),(1348,139104597278893),(1349,1094478076094898330),(1350,1121529911972421813),(1352,8966153550553756844200),(1353,1139547611231813862),(1355,134702859387048),(1357,139104932790485),(1358,1139544861915447469),(1359,134702725243034),(1360,563016481593065532),(1362,139101174472872),(1363,1008927826257715356),(1364,15906275496),(1365,136903694098540),(1366,136905573146732),(1367,106115489833105),(1368,121510599155912),(1369,139101174456480),(1370,309521281802277595749064212552),(1371,1121529913046393045),(1372,900812295659192457),(1373,9298276040561604960416),(1374,1094477525197996179),(1375,106115020095645),(1376,9150666051479267909830),(1377,9335169527061703000269),(1378,1139543212782157992),(1379,1121523315976560841),(1380,130306356682952),(1381,626472622208523650349258932396),(1382,869298644012302493),(1383,63227824889878),(1384,63227824889926),(1385,66528037625936),(1386,8965964399367460831366),(1388,139104932790453),(1389,1139547609687883957),(1390,1139544861915709645),(1391,1139544311153000629),(1392,8892375600151817486536),(1393,121502545149984),(1394,139104597016749),(1395,106115557187752),(1396,1135041812513890484),(1397,1135044011537268916),(1398,106114953052305),(1399,12953485457),(1400,9187523452546893447197),(1401,136355549880537),(1402,37783396502006285545832488),(1403,123158188392481),(1404,50583038287901),(1405,15637291088),(1406,1044958273214808153),(1407,614085966415816481548637372512),(1409,1062978718233125003),(1410,846779546028163211),(1411,11476000782),(1412,1116992773347090489),(1413,1058448728716075162),(1414,563016480384614425),(1415,563009333223710749),(1416,9150404769024406110233),(1418,544988885588344857),(1419,103916399558813),(1420,563000535318700064),(1421,123709890822301),(1422,292766414929133593),(1423,102816485294234),(1424,133605831155925),(1425,1139547610761617589),(1426,1058449279075868826),(1427,8892389104352958570671),(1428,106115422748829),(1429,554655171795265149568866713736),(1430,119311374639250),(1431,8486322025257252274310),(1432,1139544860908757171),(1433,9187564045425740357849),(1434,1044962122311000233),(1435,1094478076094881962),(1436,1058470171071824010),(1437,1094478076094660755),(1438,8117414157133615882380),(1439,16980345005),(1440,79170139185167),(1441,1121529913046163637),(1442,73753440677124285508771914),(1443,103366643761299),(1444,544755278406032920444406988938),(1445,563008781253206045),(1446,96218677100583),(1448,136904030486741),(1449,133602945179798),(1450,11207565326),(1451,124258908258418),(1452,123154966519841),(1453,1135012671898673308),(1454,8966135548799832473746),(1455,8929066404873044705419),(1456,127005875363990),(1457,8523413684433464967302),(1458,35738087563281),(1459,69823804979450584575099014),(1460,1135039063399309484),(1462,9335151502765642449052),(1463,9335174031210079502548),(1464,522480784532529207),(1465,129206173147179),(1466,517946396499173414),(1468,76171182131347188388020378),(1469,127008760782983),(1471,1139531665762648237),(1473,1121528814205796553),(1474,113259361722383),(1475,463918595744325646),(1476,62129386938385),(1477,16912228445),(1478,136905574211810),(1479,1085496717980573866),(1480,72544035606954758604668942),(1481,105563586043937),(1483,1058442130840731787),(1484,1139516821147066461),(1485,842272098110234792),(1486,9335169527061300076717),(1488,102816283992218),(1489,8523413693231168536710),(1490,1094503917571063974),(1492,76473487157030168680571050),(1493,121510397894802),(1494,6862977020473640075402),(1495,1139539913509134509),(1496,1139539913509036205),(1497,102815948423322),(1498,58829241442374),(1499,58829241442318),(1500,98967791927441),(1501,1139547611231781052),(1503,4169428079254035619857),(1504,106115422920864),(1505,9335151511563211866284),(1506,626471413208682846405227020459),(1507,106115422748817),(1508,8670987641421523443850),(1509,1058470170803527855),(1511,1843286),(1512,1843278),(1513,123709286932626),(1514,1761376),(1516,85770296369245),(1517,96217066512527),(1518,123709286916241),(1519,132503232176296),(1520,16174710959),(1521,136905574031573),(1522,102816283992234),(1523,1085496717980590253),(1524,1121530463741853863),(1525,9298280542513910939817),(1526,563012083009781840),(1527,486447590205251631),(1528,53330676473881),(1529,119311441518758),(1532,134155586912370),(1533,1139544860908757149),(1534,1121515618388508818),(1535,119303521927200),(1536,1117024664621359272),(1537,544999332425162777),(1538,1103511113872875695),(1539,9187573052624927580329),(1540,1139514067401810000),(1543,1085494518957375660),(1544,1139539913106628796),(1545,900812294585450633),(1546,127008761045161),(1547,7969808679346547925128),(1548,465520163276740927363072892954),(1549,1139545409590984885),(1550,1008925627905581208),(1551,106115020071065),(1553,1080994218401956011),(1554,9298276039463032750258),(1555,563013731270271005),(1556,517972787999858726),(1557,9298086833846011830353),(1558,7600761199081552486428),(1560,103916131229846),(1561,599232499111751435999570624679),(1562,12282093703),(1563,9187577558970112794791),(1564,9187577558970112794774),(1565,9150666051479267508390),(1566,106113677393936),(1567,869283246352506959),(1568,1099011914909589718),(1569,10469777501),(1570,8707921672960638042284),(1571,136904768463029),(1572,932341339932188806),(1573,100617462005907),(1574,1121523862846480534),(1575,106114147680413),(1576,1013393489176707206),(1577,1121523865665151164),(1578,117655462412310),(1579,9298240006267967209642),(1580,8929233055646141317142),(1581,58830449401898),(1582,9298244509318241714317),(1583,9298276030114096889970),(1584,1067447680156934282),(1585,846779546229465235),(1586,70729281732942006387622062),(1587,9335137998014611202235),(1588,100617260589203),(1589,824256598813925514),(1590,118209782366361),(1591,1139543211641364653),(1592,623996742166819330510256767145),(1593,15100436563),(1594,1139541010403442861),(1595,1094501165839081646),(1596,106115422937263),(1597,563012082338103313),(1598,136905574064289),(1599,544999334170386488),(1600,1094480824873935023),(1601,102816485367922),(1602,1089995916138832007),(1603,1094498966211616915),(1604,508960090381090833),(1605,810742501195522185),(1607,1008919578511032473),(1608,134154512908402),(1609,1085470326815875247),(1610,824254949345083530),(1611,1121515062860415036),(1612,6899906535768945041562),(1613,8670811983992216232071),(1614,869297544702091409),(1615,1094478076094898346),(1616,846779546565165170),(1617,102816619511955),(1618,109413689245831),(1619,133603213631623),(1620,842273747176325270),(1621,842273747176317063),(1622,842273747176325286),(1623,136905574195431),(1624,544998782669103126),(1625,9335065932719629418634),(1626,8634121186418619629703),(1627,139104932831445),(1628,16711819465),(1629,977394382192959622),(1630,136903694647468),(1631,136903762042976),(1632,75263934283242612441890950),(1633,9187491977930661314694),(1634,9298262511619103187123),(1635,824254950485901447),(1636,63227757674522),(1637,139100906021032),(1638,8670987630975357599883),(1639,118209782145048),(1640,1135039063265132714),(1641,6936818045460759527558),(1642,118209782366355),(1643,127005875388591),(1645,69823804974949733793865862),(1646,1040455773166289047),(1647,113256610586695),(1648,1116946040076558368),(1649,16309346410),(1650,15503081578),(1652,1135044011537260713),(1653,2535600817008984088945030200721448),(1654,1139513522210095258),(1655,100617059377302),(1656,846779546028318867),(1657,139104932995265),(1658,139104933011688),(1659,1139516821147631786),(1660,1139544861982597307),(1661,544755279439118145865691332752),(1662,10469466139),(1664,139101174407328),(1665,1139516820140916896),(1667,1139544311555645621),(1668,11476000806),(1671,1135039063398908045),(1672,134702725259445),(1673,9186996510498763456534),(1674,8634112102244490534926),(1675,8634112154469883305998),(1676,837769598330101899),(1677,4868293345967603203088656224075916),(1678,1099011913835569335),(1679,563012083009576977),(1680,117661972979895),(1682,98967791960209),(1683,12081029265),(1684,837770148085809267),(1685,222109000056931),(1686,846779546430816403),(1687,1117024664487215270),(1688,4612231016111686524984),(1689,8670816494188309397638),(1690,70729798237268071574225031),(1691,136905574064281),(1693,1085496716705767594),(1694,954875281457422473),(1695,1094498968627724434),(1697,126456052375686),(1698,4612167954169078308890),(1699,534854781217969166509856063622),(1700,136904768585881),(1701,1121528812057993369),(1702,8302025743848803926161),(1703,626472924550591456755938697361),(1704,1139547611231649980),(1705,299615645535516606649866469382),(1707,8965680623106604359706),(1708,68727262158908),(1709,481918149437308975),(1710,73450877464594764864536748),(1712,15772237997),(1713,76171514204273412018692263),(1714,517972787932577842),(1715,100615582834826),(1716,1139547611231387805),(1718,91816201084998),(1720,1085495617529675945),(1721,486447588930183215),(1722,8929061901823508865193),(1723,75264524651099022461124776),(1724,9298023757610289201184),(1725,100615380656142),(1726,63779392643122),(1727,138544975380512),(1728,12885393440),(1729,842268248611438731),(1730,1094477526070435995),(1731,1085496717980688557),(1733,936862535503691847),(1734,9334894775044209442970),(1735,9298262516566905512115),(1736,932341341543014539),(1737,66497856896835771717288075),(1738,133047081689114),(1741,136903694819497),(1742,12886450208),(1743,1058458625931436205),(1744,1103484724587069579),(1745,932341341542989959),(1746,1116992767508578336),(1747,6899861494274374975636),(1748,846779546565230738),(1749,73450914358082910672863366),(1750,134702188298408),(1751,1116978476005122080),(1752,123155772014624),(1753,12684107808),(1755,8707921652069984190620),(1756,56628540203022),(1757,136343804370976),(1758,136352328237088),(1759,1135044011536842921),(1764,1139540460647669941),(1765,100617260572810),(1767,9150404794861318774800),(1768,74054676251068184176828552),(1769,132503232151697),(1770,463919145969901590),(1771,1134986277444886544),(1772,12483518599),(1773,9298239962829606625341),(1774,85772310036623),(1775,648571678829961248),(1776,927820694585835552),(1777,9297978721614015414304),(1778,66498483964537087903039633),(1779,569515289851756770772730863750),(1781,139101979648157),(1782,76473745542053789032677545),(1786,1094492919233421465),(1788,8966135550998654369945),(1791,76171514087164425658622131),(1792,76473229028716674622398602)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2088326,get4 s2088326 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2088326 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x176c3a98db90f45 0x76c2b085a70b5a 0xfa4114839f06aa 0x1b945c288b187ce) (w 0x66c12781d7039e 0x85c2c9825f0dea 0x1a940068729068e 0x97e39a87311106)) (q (w 0x140c1e58b070b4d 0x19d4338819b0c66 0x16e41a282510496 0x1cc2352c729170a) (w 0x1a940c181790b3e 0x164c12f81790306 0x5e40af888f001a 0x1cd4006825f0306))) (q (q (w 0x97e372852282f3 0x1b945c288b10e61 0x1a965e086b28b3f 0x1cca37ac183049e) (w 0x220e0b38347022a 0x19c40cd8b071235 0x92c5c283170b72 0x1ca40bc86f504a2)) (q (w 0x1cd2447c00d0b26 0x57c42f88b19bc2 0x24fc4478167068e 0x1bd600681790dea) (w 0x96c0f9869f1ac1 0x24fc0b383470306 0x1bd40bc800d0b26 0x73c2cf873482f3)))) (q (q (q (w 0x1bd40bc824f03ae 0x5e600685930e52 0x5e464782970dad 0x167e5c2822a8b27) (w 0x1fcc39446f5833a 0x5e42c983470306 0x73c15d4593801a 0x1444447c0f90fe7)) (q (w 0x1f420bcc1790b26 0x1eac19a829f1492 0x2a9439989dd10be 0x95410b81790a1e) (w 0x148a2c9c735001a 0x57c0c189718faa 0x1c4c67e886892ff 0x21a63a087390e5a))) (q (q (w 0x343948aa513ba 0x1c7c29c8bee9323 0x1ce438b873d09c2 0x178431485471486) (w 0x66c33a86730b5a 0x1cfc24a852109b2 0x1eac28787330e52 0x264412a824b1282)) (q (w 0x1cd40bc800d19e6 0x1ace60f86b28bc3 0x1c4c3a08cfd1831 0x92c3d5872d0336) (w 0x1acc38bc85f04aa 0x264400685e10e6a 0x19d426c89708bc3 0x57c0c1825b0436))))) (q (q (q (q (w 0x26a6006873b068e 0x178639a85e11322 0x26442f0891510d1 0x34ea2f0c00d0e52) (w 0x140c2a283ad00ba 0x31140cd8c1f0c52 0x117c20688050496 0x16e455286750ce2)) (q (w 0x1ace359800c80bb 0x342f0805d0e2d 0x1cd4359859302f2 0x164e552800c80bb) (w 0x227a359c9410019 0x358433a8671075a 0xd1c0c1825b0436 0x178402e85930d66))) (q (q (w 0x14722c9c00d02f2 0x1cfc36e84950816 0x2452359c73b1716 0x3438bcc1f159a) (w 0x33f46ab86c4913f 0x217c2f0872d0e82 0x1cd417b8593113e 0x1cec4bf83468bc3)) (q (w 0x178439a885f0d8b 0x3402e8593113e 0x148412a87aa80bb 0x1c4c39f84e1092a) (w 0x1ccc00686b119e6 0x1cd42c9c1790a1e 0x17418b89a88bc3 0x2f0a2f0c5e1001a)))) (q (q (q (w 0x1cd2358c1990c52 0x220c02e45e18bc2 0x342f081790a1e 0x178636b834680bb) (w 0x13844b848839782 0x250439d87ab0e26 0x174679889f849e 0x1eac6d7497f801a)) (q (w 0x2504127850f0e66 0x25fc0bc800d00ba 0x3564408497f8e6a 0x75c328860d05ee) (w 0x1cea4c8c339122a 0x217c3d5897192e2 0x2646128824f1322 0x2644359c6b30e65))) (q (q (w 0x93c0bc850f04a2 0x1cd44bf800d00ba 0xbbc418813080bb 0x19d426c86c492ff) (w 0x164c12d821b154a 0x3455283470306 0x1cd42c9800d113e 0x57c62787aa8b27)) (q (w 0x15cc22389588d8b 0x1c4c67e830315e2 0x1a9608a86a4913f 0x1f4628787d10e65) (w 0x1b14352872d113e 0x1d04287873304aa 0x3402e87170b26 0x13c39f46a582f2)))))) (q (q (q (q (q (w 0xdb4072873d1542 0x21042c781c51862 0xbdc0b3819b10d2 0x1eac1a3845d0492) (w 0x1ccc5c583df02be 0x1c5c2c987410a1e 0x13e0bc800d00ba 0x92419a829f1491)) (q (w 0x25c438b8183068e 0x454441445d9716 0x1a9402787d108ba 0x340bc850f0e66) (w 0x35643a0404f8b26 0x75c35986510c1a 0x143c48a82f704a2 0x44c1a34115849e))) (q (q (w 0x2bc432a82bb05ee 0x1f4438981d7039e 0x45412787ab0e82 0x164c006805d009e) (w 0x36394873502f2 0x18bc027c8970ce5 0x1c2c0b7877280bb 0x5e60b786f8822b)) (q (w 0x1cea22eca8312c1 0x1ccc2c9c4970a0e 0x88c00686f90a1e 0x267a352c6dd0a26) (w 0xcac55786a50d6e 0x271c15c46a58a1e 0x19cc072860d0d67 0x10d429084d908e6)))) (q (q (q (w 0x1be424b86a50e7a 0x144c111800d0e66 0xd1a352c32b0a1e 0xcac35286b782be) (w 0x15ec67a89348d4b 0x20c463546c5836a 0x125c290471785de 0x3439986f91886)) (q (w 0x144c352850f0446 0x1be40b18712913f 0x34352889f02c7 0x62a352c5130446) (w 0x1cba44fc34704aa 0xd6c3d146a58d4a 0x1c0425287869323 0x19c425381a88f0f))) (q (q (w 0x66c31786530ce6 0xd1c0c58249049e 0x26a625285248353 0x26ce289800d0df2) (w 0x26cc39f81a900b9 0x30fc124824f0336 0x227c1a3873b0316 0x149202ec513001a)) (q (w 0x1cc439d81a987fa 0x1cc402e8325133e 0x3437c873f094a 0x6a24d9c5130446) (w 0x33cc6f6873b0916 0x59c1928aa51366 0x144c111873100ba 0x144c111800d02c6))))) (q (q (q (q (w 0x26ce252876480bb 0x92c10d86e5081d 0x129436c440f8656 0x148c3c383ff0de6) (w 0x103c0cd46f38a42 0x103e195834702fa 0x195439f84a50a0d 0x75c28882bb08fe)) (q (w 0x267c39d840f039e 0x1b74289800d0df2 0x103e195834702fa 0x1c6c67989a90e7d) (w 0x5f436e83ff081e 0x1be402e832b068e 0x1cc42898223001a 0x1cbc02e832b0d6e))) (q (q (w 0x1f44288405d8d4a 0x12943dd440f88ce 0x26cc37e46a58e22 0x77436586649353) (w 0xe041fe83a5089a 0x1f341de8d5905c6 0x26a467e83030a46 0x1bdc352850f0f0e)) (q (w 0x217c111800d0e06 0x143c61546cb8a26 0x149429084df0f26 0x1bca207c513081e) (w 0x1c0c352850f09be 0x144c111800d081e 0x1bde5268652881f 0x1d0437c84971279)))) (q (q (q (w 0x137c61547cd8e66 0x35da4d4c5250a42 0x194c32a824b1b5a 0x1b945c585229367) (w 0x26a424589b3136b 0x1c4463d86d8938f 0x122c24b89b30e16 0x271c28787331afe)) (q (w 0x144c111800d081e 0x1b661a3815f02fa 0x1cc439d8bd91481 0x125c37c49b38e82) (w 0x26cc28789c78e66 0x144c111800d0a42 0x57c36c889f0e4e 0x144c111800d068e))) (q (q (w 0x122c32a840e8db3 0x375c28387c09367 0x75c4d987c18a42 0xd1c0af824f04a2) (w 0x137c35246d98db2 0x125c3c949b38de6 0x26cc4d449f18e22 0x283e586873e9367)) (q (w 0xae4329847f0a21 0x144c36b8297053e 0x1b2c2904a358db2 0x1b6419186cb8e4e) (w 0x66c19386ca948f 0x1b2e36c8a35148e 0x32bc2ac8c5710d1 0x1c0ff87d10ca2))))))) (q (q (q (q (q (q (w 0xae44ac89990202 0xc8c14b829f1082 0x144c111800d0332 0xc8e365850f0db2) (w 0x88c00689c70a41 0x66c193885f0a26 0x1b2c28786d90a26 0xc8e36c8ae70646)) (q (w 0x3419189dd02c5 0xc8e36c85130446 0x122c32a85811369 0x103c191824f1352) (w 0x1cda207c323049e 0x343e646cb99c6 0x103c28785130446 0x75c51c8aea881f))) (q (q (w 0x1f1a36cc197039e 0x1484291878707fa 0x5b437c47cd8a26 0x103c127816d8dba) (w 0x144c111800d0646 0x103e42089348647 0x17602e83230e5d 0x54c0ac846101c1)) (q (w 0x222e44587388647 0x256a4d4c32b155d 0x7c475495b889e 0xc9c10c815a936b) (w 0x27761e88500864f 0x1d9e3b381e50f61 0x2f0a51ac27518c9 0xca454e4a4795ca)))) (q (q (q (w 0x29462b3864a9493 0x29a615b81cf12b1 0x2922537c29b0519 0x18d619485c10c6a) (w 0x1f4c4f686590bad 0x256a524c3fd0ace 0x14843e98403080e 0x32ea4adc5670a4a)) (q (w 0x86c12d4a75804e 0x240e078890294ef 0x24d253cc29712b1 0x2342541c9591866) (w 0x16bc32f4a8f8816 0x2a6619c805c952b 0x125e38584970f1d 0x2a7636d840b0e45))) (q (q (w 0x3182020c1d90081 0x8846874aa38442 0x2abe0978d82954b 0x18d222ec57b08b9) (w 0x32c63146358332 0x2b5e2c08d76959b 0x260a572caaf1c01 0xa1c4cd498389e6)) (q (w 0x2bc60cb8c709337 0x260a149c58f0525 0x65c6f649838c4e 0x1b160cb86c49603) (w 0x28a583c3ff07cd 0x20458340a3869e 0x1e5a583c6e10eb6 0x127437c4b0d8b5e))))) (q (q (q (q (w 0x2d3e66f87369627 0x1b1a599cb3314ad 0x66a363c9e10e36 0x1b6610b83110db2) (w 0x2e1a38dc1971b7d 0xa040044b6b8802 0x2df60dd8c3a96ef 0x1cd25c0c843068d)) (q (w 0x9143944b958f56 0xaec13a8944973f 0x159c5c44ba78572 0x2f362058dd6977b) (w 0xd4a5ebc1971ae9 0x18dc5234427884e 0x1b745de873097b3 0x2ef639d873f0e6e))) (q (q (w 0x2fbe39a85070db9 0x2902589cb130e7d 0x214c2a74bf589c2 0x302e680882e97ef) (w 0x1cea606c28119a9 0x306639b873f0fa6 0x362a610c1790e5d 0xc7c6c64c2b87e6)) (q (w 0x6b451c4c2f85e2 0xc6c18f819b1863 0x3632619c1f7193e 0x1be2617cc2f03e2) (w 0x1812621c34305aa 0x5dc0a94c4f887e 0x46c440811698c3 0x318e2b88b929103)))) (q (q (q (w 0x462632c039016d 0x10d46b24c6b831e 0x1cc44e1873898e3 0x26864d0835298f7) (w 0x334a0e5c6a70395 0xa6c5984b05960a 0xe2c1c7811c9663 0x160c47a839c8717)) (q (w 0x23d60c88cfa871f 0x1cc2643c0cf190d 0x2e2c646c739148a 0x2e4c0978c62991f) (w 0x32ee47c850098c7 0x2492218c4390861 0x6e469a492584c6 0xd342df898a99a7))) (q (q (w 0x33563138c4e9317 0xa1466cc4430c15 0x339e65c842499bf 0x1cca424c8490e59) (w 0x1a7c2d54cfb919e 0x25ec46d89ce99ff 0xc2446648db91f2 0x1b7c5c487529a0b)) (q (w 0x117c30346df8e92 0x7dc597460788a6 0x343644387469a17 0x1be2687c42d18f5) (w 0x28c4ee416b82d6 0x5b60b687348147 0x348e1d28cfd09a9 0x166452282db1199)))))) (q (q (q (q (q (w 0x111c4dc42db8b5e 0xd341a78500888f 0x25b6312896c9a73 0x2bdc69dca210e5d) (w 0x69c1164d418a16 0x3556123800c845b 0x34ec6a087351842 0xf5c65d4d418a16)) (q (w 0x186a65dca130a82 0x11341fa83f91632 0x186e6ac893d0a46 0x26be48889af13b9) (w 0x1b724eeca87133d 0x2c6629183ff04aa 0xf446abc3d70b15 0x2c644ef86b69abf))) (q (q (w 0x1cd46a0850509b2 0x66a35bc7310a16 0x32c49b49df957e 0x1adc3a04b19800a) (w 0xb6e1d282da8d6f 0x111a6a0c73b0e72 0x1cc26b2c303024a 0x1adc26c8d419a82)) (q (w 0x35be35b873a9ad7 0x1c6417f8cfd088d 0x16ca38cc4d91aca 0x1cbc50f8b1b06f6) (w 0x199433186190c2e 0xbfc397461789b2 0x1cfc6b787190c2e 0x1cd41458af48c2f)))) (q (q (q (w 0x287c39746198e62 0x1994331873b0c32 0x127c4fc85b28c33 0xff44f6828b1252) (w 0x1dcc3b7876d0ace 0x186417f83010ed2 0x136430b8cbb0e7e 0x22c2180cd6b0d6e)) (q (w 0xbdc1a3815f02fa 0x111e28284d9088e 0x1aa44ae835f0d01 0x236c24f8a2f0a6e) (w 0x1cc4524828b0ace 0x4a409387350e6e 0xc0439d844709b2 0x35ac2858cbb1a72))) (q (q (w 0x1caa145c73f0d6e 0x1cdc39a8db91532 0x237c6b0819a8603 0xd4c31283cb1a82) (w 0x142c69c865316a2 0x1d0414586b709b2 0x16ce5868798888f 0x1cd461084d917fd)) (q (w 0x18662d78d728c2f 0x1cc435bc9ed0e75 0x236e60f882e8e33 0x179c2a1864d0c01) (w 0xe9448949299222 0x28be39d87391227 0x292639886b70e69 0x116428083d71252))))) (q (q (q (q (w 0x136424584790f7e 0x24a622385270516 0x149c14584b50c2d 0x2e14114428b888e) (w 0x95412287290c2f 0x169c0ed828b1492 0x140455883d71252 0x122c26c85271a72)) (q (w 0xa2e3a0844708b2 0x111e3988cfd0b69 0x1cd22dac94d0e01 0x136422349299726) (w 0x86c10b8670961b 0x2df40cd82bd0bf6 0x37d407c8cef0376 0x1caa5c9c50b001a))) (q (q (w 0x1cbc39f889b04f2 0x199c0ea819b0c0a 0x15d4462839d0b8e 0x1cec21689ef06d2) (w 0x148c1f983fd18f6 0x1cd43988b0d0516 0x1b72462c4d90a16 0x35060cd8bff849a)) (q (w 0x199c31485e703ae 0x31ec39d842d0c02 0x148c1f983fd07fe 0x1cc439a88c50a86) (w 0x2316285828b09b2 0x8fc0cd832d0d61 0x3449482470472 0x142c57b87351842)))) (q (q (q (w 0x35c07981189ad7 0x23146b5828a9adf 0xf5c5028502918b 0x2a9a6b5ca130a82) (w 0x241c3984aa7869a 0x16e451f858a920f 0x28fe2898aa709b2 0x28fc6bac9070a45)) (q (w 0xa2c2898d6b09b2 0x333c2fc8488947f 0x226c25282f70e56 0x1cbc39f85210682) (w 0x13646ba85b91402 0x28fc27f84fd06a6 0x17e614588c517aa 0xf12667caf90e39))) (q (q (w 0x15045c98667182e 0x241c5694a139426 0x284c39b873f0e76 0x30840068039048e) (w 0x13fc27e835317aa 0x57c2858af71252 0xa2c16b88c50bf2 0x17e6610873489fb)) (q (w 0x13f6145882d09f9 0x229a462c95d0e6d 0x57c5ca8d01046e 0x1cd40b18a3e914f) (w 0x1cd44538a3e9427 0x1364223828b0a16 0x229c0068a12914f 0x142c27e84d9088e)))))))) (q (q (q (q (q (q (q (w 0x229e12284fc888f 0x158401282510381 0x284e2ba83690912 0x199c0658a010911) (w 0x150c3008b5d0c16 0x229c68789ef1426 0x111c27e828b09b2 0x90c0b648a785ae)) (q (w 0x2454509c7cd1403 0x1cd25c9c32b0e6a 0x35d61a3815f0f9a 0xcac5c98d77801a) (w 0x111c28584d9114e 0x27aa453c28b09fa 0x16e433882510496 0x1364509873493d7))) (q (q (w 0xcac4f5850b11b6 0x142c26c8d770516 0x229c145832b13d6 0x1cd2453c4fd088e) (w 0x2a663948a139532 0x1cd25c9ccfd05c1 0x284a6bbc72900ba 0x229c12287290a16)) (q (w 0xcac4f54d8389fa 0x90c12f873493d7 0xcac48a84d91402 0x111c19c8d770516) (w 0x142c6c184fd114e 0x205a223c28b105a 0x5a43b444ab8956 0x2a9c6b58d5e82d3)))) (q (q (q (w 0x16d62da876889fb 0x10b43e9892705c1 0x333c3ca812505fa 0x1e743b6871d0f32) (w 0x2c346b584fd147e 0x140c245828b09b2 0x111c293892908b2 0x24564228728914f)) (q (w 0x1482493cb090685 0x12a439a848b1842 0x111c29388a709fe 0x1cd2453c4d90516) (w 0x12ae14584470956 0x1484500c25502d9 0x111c289848b09b2 0x13fc25488a70956))) (q (q (w 0x1c642238b0d0516 0x12ac223848b09b2 0x140c27e8718914f 0x1164245828b09b2) (w 0x229c2558513088e 0x13fc446871889fb 0x136425588a709fa 0x12ae223848b0516)) (q (w 0x14740b483fd0229 0x150c4cb81158a42 0x12d424584790c02 0x32fc28183d707a2) (w 0x12ac256862108b2 0x5a626c828b088e 0x66c2a1857b0ca1 0x1b5419484790c02))))) (q (q (q (q (w 0x11645b6816919e6 0x12ac256828b0c42 0x12c414589ef088e 0xd020b4c4470956) (w 0x1c1438e876d02c2 0x13f617b84b5095a 0x13f408a88610851 0x147a08ac4b50916)) (q (w 0x33cc39a8163120e 0x12d4256848b022a 0x11645b685030796 0x136414581690c42) (w 0x27bc22384ab095a 0xa2c22384ab0962 0x5a629b8912822b 0x1cbc37c81610e25))) (q (q (w 0xa2e349878882c3 0x2a544e1860d1689 0x142c2824447874a 0x13f608a872c8957) (w 0x5a621681690c01 0x1ce439d84470e61 0x1026204865e888f 0x109e27a84f9084d)) (q (w 0x34e422c89110995 0x147e13e8b9a8a0b 0x16d2349ca1915a9 0x1cd22dac77d0f0e) (w 0x147c17747198a46 0x1364458451f85e2 0x1ad238ec4ab084e 0x1cfc63d8c8f093e)))) (q (q (q (w 0x1ad6123871c893f 0x109c35a824715ed 0x1fec43a46b58956 0xfe424f85208e3b) (w 0x119c398871907ea 0x12ac21387350bd2 0x3f447543f589b2 0x1842b843f9837e)) (q (w 0x1412233cc9f1516 0x116425a850107a2 0x12ac21383f5135e 0xfd6213873487a3) (w 0x109c1fa800d1841 0xf4625586b507a2 0x142c69c8d5f0a01 0xfd61e8854311f2))) (q (q (w 0x150c27e8b4317c1 0x276a213c3f507a2 0x1c2455a861b0942 0x148c4e183810f62) (w 0x2fc438043818a42 0x127e3be87690e92 0x2c644fa81910645 0xbdc522860b0246)) (q (w 0xe041a0848b085a 0x150c2ea85e90a42 0x1cbc24f87350e72 0x2d0c31e84d9001a) (w 0x14041ec83bb1a72 0x12ac1fa84fd0a16 0x109c1e8854311f2 0xe044fa8af68703)))))) (q (q (q (q (q (w 0xfd427e850b1686 0xae21c0c3d10a86 0x29cc54843d988a2 0xe04141890107b2) (w 0x150c1fa842709fa 0x954583438187a2 0x1ca41d2850b0eba 0x1cd21e8c75b0ec2)) (q (w 0x1364398816d1bbe 0xf442858255127e 0xe042558115048a 0xf46584833c8703) (w 0xfd650c85710d25 0x109e18c831d1a49 0x6d4228c48311d5 0x6c449c449f9a3a))) (q (q (w 0xdcc0de85628943 0x15c644589528a0b 0x1e7a30dca2f0e81 0x6d415b45b38b66) (w 0x2abc0cd46b58506 0xe0422387408e33 0x120c202438189b2 0xf5c1e58832888f)) (q (w 0x1e1e120819a8eb7 0x20944ae8987055d 0x1cda3cac7950e9a 0x229e1fe887595a6) (w 0x1cec39f87950e62 0x98c13e8be1105e 0x116468e86050a6e 0x1404229845f11f2)))) (q (q (q (w 0xe042858cbb0eb6 0x2c444a6479589fa 0x2c241b2874d0df6 0x1d1c68688c686cb) (w 0x98c1b2c3650ede 0x1404229845f0c0a 0x1364394800d1abe 0x142c65d8d390f2a)) (q (w 0x16742c547478702 0x50c0be82f10146 0x357c28088f9068e 0x13f42558747062a) (w 0xe042858cbb1a72 0x2fc1d382728147 0x204c26984d50016 0xbdc18282ef0246))) (q (q (w 0x2c2419e82630bd2 0x16d41b287410e5e 0x45426c8729001a 0x32ec3ca84fd0956) (w 0xd1a05fc3810a16 0x13646ba414f829e 0x28c05f800d062a 0x142c3ca84fd0956)) (q (w 0x114c22f8d1c8147 0x255c2238d1c817f 0xa0c1c08cbb017e 0x13f43ca850b0146) (w 0xf5c68485a68147 0x5bc52042738796 0x14045268b5082df 0x1c1a223c75b060b))))) (q (q (q (q (w 0x1cac13981a717e2 0x1cd45a885010e5e 0x2a346e9841084e7 0x1efc23c8d9f07ae) (w 0x1ca41398ab1149a 0x1cb469c8447001a 0xe04051850b1976 0x5e45204273822a)) (q (w 0x1cc4397873b0e6a 0x9cc182875b001a 0x28c08a84d90e5a 0x267208ac50b0702) (w 0x92c4ee8479151a 0x194c3128cbc84e7 0xf2c6cf8a490916 0x45427e8273060a))) (q (q (w 0xe0428580a309b2 0x329c60687ca8147 0x4561eb83cb0b4e 0x142c27e80bf0a02) (w 0x1cba051c0a30702 0x1cac28589291b76 0x28c2858d6a84e7 0x1c4c0b286dc860b)) (q (w 0x7ac10d812a82cb 0x15d42be86b10336 0xfd40de8505196a 0x34493412b8642) (w 0x343c24443818256 0x150c6838be08823 0x12ae44d879c888f 0x1f3425980f70821)))) (q (q (q (w 0xfd422384ab06d6 0x13ec19089ef0702 0x136427e82730146 0x122407b86fa8823) (w 0x1484216848b094a 0x1d543a687511386 0xfd41b587310822 0x9cc27d832113de)) (q (w 0x104626c80a309fa 0x1ce44e1892506c9 0x1ca400685b50a86 0x13ec26c83810822) (w 0x28c13984fd13de 0x8e46838d2486cb 0x1cd2095c12b0a86 0x4ac006817982f2))) (q (q (w 0x27bc27d836515ee 0x4ae051827309fa 0x2bdc1ce84b3124d 0x8fc0eb81d5005a) (w 0xdac2dc827d0336 0x7e41fa883305da 0x5e449343658642 0x2b941da8365001a)) (q (w 0x13ec27f812b1436 0x9cc27e832113de 0x33da095c72f0146 0x1ce20bcc317131a) (w 0x9146ae4273874a 0x142c18b889e86cb 0x4ac18b84d91aea 0xe0628580a309fa))))))) (q (q (q (q (q (q (w 0x3412286b1105d 0x13f409583170702 0x1cd21c0c50b0146 0xd1c0af817d0de6) (w 0xc5c1c0850b09b2 0x24fc05184fd0256 0xe0609584fd0702 0x10460fc8c8119ed)) (q (w 0x29ac2218acd126d 0x335417781790996 0x167467c4447862e 0x2bbc0c544ab8bf6) (w 0xc5c223827d068e 0x1044006850b154e 0x28c27e812b060a 0x209a182c3810a16))) (q (q (w 0x10460fc8cf704fa 0xaa0a7c317029d 0x11e4241839d03a6 0x12ac4c086670c02) (w 0x5f4508802d0136 0xd1c1b580350286 0x53c13e87fb0336 0x27ac4f784ff0a16)) (q (w 0x2b9420883171436 0x13f40958381060a 0x11645a840358146 0x53e2c08cf48257) (w 0xc162a1857b19e9 0x66c32984790c02 0x4ac5b6831b063e 0xd427e850b0c42)))) (q (q (q (w 0x11e4404412b8146 0xf2c2d382e70ca6 0x18845b685030cda 0x13f40958be30a16) (w 0x4ae05180350c42 0xd409583211ad1 0x327a01ac0a309fa 0x248c4728a8b129e)) (q (w 0x23f4475412b99be 0x127a1c0c1bb1866 0xa0c4188a3d0cd6 0x101407d81308823) (w 0xe046e484110e3a 0x142c28183d707f2 0x150c0954381817e 0xd427e80a30702))) (q (q (w 0xc8465384668257 0x28c27e812b0703 0xf842ee412b806a 0x2fc08a850287c3) (w 0x13f41c0850b006a 0x45601a80a30256 0xa0c68e83d91059 0xd408a84fd0c42)) (q (w 0x368432940358146 0x7c66340a391be 0x4ae10b8698822b 0x1caa1ecc4c10ca9) (w 0xa465243f999f6 0x111e4b6819a8823 0x1cb224fc6230ca5 0x12ae39887391a46))))) (q (q (q (q (w 0x13f61d28d150f19 0x194a27fc1f919fd 0xf1c2ed45018e1e 0x62a201c4030a46) (w 0x143c58c450398da 0x16d64f7815c8aeb 0x151a336c70f195d 0x1bce1f885630b42)) (q (w 0x1c7600180070201 0x2da3a3c21b132d 0x2b40ae4147828e 0x1e561cf89ce815b) (w 0x6143e5c9170a69 0x8c411786f29013 0x149c6cd88168463 0x227e0dc87e68de7))) (q (q (w 0x402458cda31891 0x6e45bb48e5822a 0x158a47ec2bb0572 0x1743b649258376) (w 0x249e4098daa80bb 0xf0615983c108ed 0x105c52d85771341 0x29f24a6c34d06a2)) (q (w 0x10a439f494f9ae2 0x25b6296865492a7 0x1ca24c3c3cb0769 0x82c17148bb9176) (w 0x2c24686420b841a 0x19542c08ac4841b 0x1cb43f78738931b 0xebc033807b05e6)))) (q (q (q (w 0xebc6f382f1051a 0x194c5dd862d06a6 0x227411d87290432 0x241078bbb0a8a) (w 0x15fc4c68363042e 0x2eec49a40678caa 0x1d12179c933168e 0x1d7e68b875f1b72)) (q (w 0x18b41a983cb06f1 0x1d7c03d86710cea 0x19c17987290afe 0x151444e823b0caa) (w 0xd8c10782171776 0x19c179886d131a 0x85c5dd823b041e 0x1cda033c98d06c6))) (q (q (w 0xf2c1f8835517ee 0x19c433a862d06a6 0x21b43af807b1776 0x19542bf85650e52) (w 0x83c2a2889d0476 0x26341b182171776 0x19d44f78a6a85e7 0xbcc4cc828d05e2)) (q (w 0x83c5dd8067000a 0x15fc4c68363042e 0x66421440678caa 0x171c214406780ce) (w 0x1fbe21a847685e7 0x17c2033ca5700cd 0x2a6c206489d886a 0xf244c0406780ce)))))) (q (q (q (q (q (w 0x19c398440d8b46 0x259c1c4855c80cf 0xfcc4e48782931b 0x17c40528ad0935f) (w 0x17742b2863f0c86 0xe451d40a5886a 0x18c4c349db902e 0x27766b08a63117e)) (q (w 0xd0a2c3c1d70b0d 0x13a46b247f78fee 0x28be0ed8b3893d7 0x28fe0ce85370abd) (w 0x194c2938add11b1 0x19d426c8c8c948b 0x14343a0831f18ea 0x29261418ba10246))) (q (q (w 0x2e8253ecc871a7d 0xe946644aaf98d2 0x1e4c3d887b9158b 0x2e840918bd10a16) (w 0x31d465986748f63 0x2abc3d8831f147a 0x31ea3d8cba11492 0x1ccc39e8435115e)) (q (w 0x142c18f82630f73 0x195c52487b10a1a 0xf9a3d8c1950332 0xc7c3dc44fd89fa) (w 0x18123dcc50d0a16 0xb3a457c29f052e 0x60455f42cf83de 0x14440c388f09493)))) (q (q (q (w 0x326c13e8c8491e3 0xaec5408654955f 0x2b5627c8de49503 0x1cea230c46101c5) (w 0x1c4c398873517ea 0x65c0cc825895bb 0x2b96011837484b3 0x1982577c00d098d)) (q (w 0x61c00645af8b5e 0x2c260688444960f 0x9f43ff8a7d05dd 0x29f61fc82ae8fff) (w 0x353a586ca551059 0x2b64329862d13b6 0x6f46d149db830a 0x32245cc85da9623))) (q (q (w 0x18bc5e14b198816 0x32243734b458332 0x22c6458823496a3 0x2db66578ae914ad) (w 0x1812441c2511105 0x27604e827d1756 0x11125ccc3a50b31 0x2e6e177860b190e)) (q (w 0x150a584c4531611 0x135a5d5c2ed03f2 0x2b1439e4bc3874a 0x1aa2562c7310e72) (w 0x1aa25f1c48d0926 0x16d21fbc3fb07ee 0x1992054c0390152 0x183c32f45b585fe))))) (q (q (q (q (w 0x30362a08b3897ef 0xc2e185830d0cf9 0x7dc11a808904c1 0x375424581a4861b) (w 0x12820d2c35b0a72 0x1cf2619c96114ea 0xc444a84c4984fe 0x20941574c698336)) (q (w 0x9ac17248258e9a 0x1b6636c834685cb 0x31d624e80eb08e9 0x10aa033c88d00cd) (w 0x2a3c39c43918722 0x1b7439d87350e82 0xecc0fd85aa8857 0x28361e48a0c951f))) (q (q (w 0x1f9a640c1d71009 0x246c4364c85839e 0x2e43404c898ce6 0x245c01c81208173) (w 0x3772647c185102e 0xe6446a4ca5819e 0x46a46ac1170236 0x54a053c11d014e)) (q (w 0x12fc1b04153825a 0x50c0a34cb38972 0x2b605a80ac828f 0x2d62568d370201) (w 0x327404b805b11dd 0x9d40cd8237041e 0x16c5084cbb803e 0x1c6c64e87c9012e)))) (q (q (q (w 0x8f4141801f1976 0xa0c6df40979976 0x65405147c984ea 0x28c57488228147) (w 0x2652051c2750506 0x7c5b6830d042e 0xe5c6ff430d80b6 0xa0c5758589069e)) (q (w 0xc345ef882384ea 0xad413a82830146 0x4ac0cd4097812e 0x28e3e482b504ea) (w 0xc3623f8cc115dd 0x2f4433a84011391 0x19d24cac4c7102e 0x308c0c88323154e))) (q (q (w 0x26541a684bd00ee 0x1944575873b08b6 0x75c12086dd0caa 0xb9c17581eb047e) (w 0x1f9c417811510e6 0xad413a82810506 0x2ddc07e80f5186a 0x265662a873c88b7)) (q (w 0x23cc39e4aef8916 0x2bba65ecbaf1977 0x2ddc07e80e50506 0x66c2a28cbc95df) (w 0x183466285850af2 0x98c57786530caa 0x2bbe13a834f0506 0x1ce23dcca630f71))))))))) (q (q (q (q (q (q (q (q (w 0x1cf43998737034a 0xc5c0eb8c52834b 0x151c4b181a498a7 0x169449c8544997b) (w 0xd4c2df867505ce 0x2f4465e8a450c5a 0x98c40b87b90336 0x3f415a80e504ea)) (q (w 0x10323dcc283004e 0x227439e493990c6 0x1b7265fc733197b 0x1594660c73b1712) (w 0x1a7c0bf8a0c998f 0x331c6b08217076a 0x2ce42a28b6d17a2 0x30d43e4819b03e6))) (q (q (w 0x1ee4575850d0032 0x9d41418b7715de 0x1e8c68f86ea8f73 0x1dea3d0c7a10f52) (w 0x1e143c0877f18e2 0x151c2b181a50f03 0xa0c131850d0f72 0x9c07e82b501ca)) (q (w 0x32742fc47a996ee 0x183447947b982da 0xd4426387c98ca6 0x14941f983f1076e) (w 0x30d4072826318b2 0x3d43dc8aef004e 0x2ddc07e87a90a22 0x122c3e44a0d8506)))) (q (q (q (w 0x1cf41418263141a 0x138454e47c98506 0x346c62c85250a42 0x16ac0c68aa307da) (w 0x19bc24582e70642 0x194c45188cb0ce6 0x10f45d78cb70c5a 0x3943a085110a8a)) (q (w 0x1ee4577845b186a 0x3f414187c901ea 0x66a21ec7a916ee 0x208a22dc5811b0e) (w 0x195c575845b03ae 0x151413a87c9087a 0x27bc098443d8506 0x1cf222dca63117e))) (q (q (w 0xa0c4ca47c9959e 0xbc417b8d58941b 0xe7c48f4a9d8246 0x2a7429183f307e2) (w 0x1e2a48fc9f109be 0x183448f879b113a 0x1444506848b0ca6 0x3f461a80e50506)) (q (w 0x116c07a87b9004e 0x14dc2a3819b03e6 0x10f42b185610af6 0xa041418aef0f52) (w 0x2ddc01382b504ea 0x116e0d28730887b 0x1cec3a0888b0bad 0x1d0444585d88f17))))) (q (q (q (q (w 0xd6c3f7479b8e76 0x1dd4567876a8f53 0x13dc18f8b7e8ed7 0x227666087308eeb) (w 0x1cca48fc5dd0e75 0x684329843908fe 0x17dc2a8860d0c2a 0x1cf45c788530be6)) (q (w 0x7c46498729040a 0x16042a287370336 0x2bac5b687410aca 0x10f4022827504c6) (w 0x169c47940458506 0x265c33880630c1a 0xc7c4f281f1185e 0x11421481950b8e))) (q (q (w 0x10f414182630e7a 0x293452a8100808b 0x1bac6ea86e68853 0x37543d284728873) (w 0x1e0430ac7330aa3 0x125e24b87988dcf 0x10f40fb82b50469 0x1cd45fa87128f03)) (q (w 0x25c58283210e62 0x10f4001878100b6 0x142c3dc80450e76 0xa0421e80030202) (w 0xad434c40978e52 0x10f23c0c729087a 0x333422d40a38146 0xba46178c330a8a)))) (q (q (q (w 0xad407282830f02 0x28c21e809701f2 0x276c12e40978e52 0x1dd4097842902c2) (w 0x9d4140819b185e 0x25c111843d0006 0x1dd60af8347008a 0x18b432a81d91475)) (q (w 0x57c0b08d370982 0xbc41ed8c228f03 0x13ec097867502b2 0x9d43ba87811436) (w 0x57c1a38045087a 0x10a467385348eeb 0x2c6c0ac806d00d2 0x3742036c003025e))) (q (q (w 0x1b40b08d370982 0x1e060af858503b2 0xd4409080b30849 0x33146c78a2d0a6a) (w 0x1b40b08d370982 0x2bac3c088230af2 0x9d414082830eea 0x57c1a38045087a)) (q (w 0x2ce00687b880db 0x1b604b822300da 0x10a41a683510619 0x258465d430d8006) (w 0xa0c13185c90336 0x10a6329860d04ea 0x10a41a985791975 0x194c316860d04c6)))))) (q (q (q (q (q (w 0x25c111830d0caa 0x10a61418281087a 0x10a453185bf14f5 0x194c31686550cea) (w 0x25c1118275061a 0x36da186c281087a 0x290439a442983fa 0x1b43bac7310e76)) (q (w 0x1b6022830d09b2 0xa0c03682751b7d 0x1e9666e8ba28f03 0x1e2e39a89070f15) (w 0x208c00185470f49 0x10f415a82830f02 0x175a3c0c06d008a 0x159439d8735120e))) (q (q (w 0xbc403185a70b5a 0x1b4575878103fa 0x11421e82750506 0x1e0657480b480db) (w 0x23ce3b98ddb0681 0x222a41fc83f18a1 0x1d0455585ad0852 0x1b43c080450e76)) (q (w 0xa0413a843d0006 0x4bc6c949978506 0x33146c7899708c6 0xa0414187810ca6) (w 0x1b421e800304ea 0x66a186c30d025f 0x199c2c284290f62 0x205c25e86530caa)))) (q (q (q (w 0x1b4097830d09f6 0x1e2a036c43d04ea 0x169a097c6550aca 0xc5c6c0430d8762) (w 0x1ee4097878b85ee 0x25c0368223001a 0x258436b412f808a 0x1e2c0978b790a8a)) (q (w 0xba4173800d0f72 0x11404b822300da 0x1dd2097c28304ea 0x59c022885f1252) (w 0x24a46d8478b80da 0x4bc245878b062e 0x2e2c3ba412f80da 0xc8405987758e6a))) (q (q (w 0x25c111806d025e 0x17cc39e4097808a 0x76441187a50a6e 0x57c28581010242) (w 0x2bac02282b504c6 0x194c66284630c1a 0x10f400180970f02 0x3604141828104ea)) (q (w 0xc41f806d05ee 0x11604b8281087a 0x194a059c4b71535 0x142c0d240b5816a) (w 0x16141a9830d17a2 0x19a4661865512c2 0x11461780b3016a 0x1b417382e9012e))))) (q (q (q (q (w 0xc07282810506 0x2e2c39a4045887a 0x25e1a0876880db 0x2ce37286e90f31) (w 0x1cc439a85710e81 0x143c08040b58e76 0xc34c812f801a 0x10f4022850d056a)) (q (w 0x364409741a58502 0x69417382e9185e 0x10f4022850d0006 0x2f4409741a58502) (w 0x1141ef81a50146 0x116140843d0006 0x28e0fe889516f1 0xa0c15d8b6d0389))) (q (q (w 0x2fac001804504ea 0x4be649828304ea 0x2e9c09581bb12e5 0x69602282750506) (w 0x358a140c0450575 0x114141828114fe 0x2bac2b2879a85d3 0x156405182750506)) (q (w 0x9d414181c515d6 0x69417481950006 0x11602282bb025e 0x4be5098c790e51) (w 0x1e3a0d2c1f90b49 0x1b9424a850f16a2 0x91412185230a42 0x1364680815f05d3)))) (q (q (q (w 0x143c01a430d8cea 0x8f41868828887b 0xca41928826861b 0x1482186c30d0ae3) (w 0x57c07a80fd0e06 0x2cc426c8d010576 0x24c12f46e9856e 0x57c3748009172e)) (q (w 0x1b546808c4b0486 0x2cc426c82450536 0x199c50146e9856e 0x62c06480c10546) (w 0x2413b89030572 0xde437285da8183 0x90c1a683d3079a 0x1ba411981bb0372))) (q (q (w 0x16b411e819b048a 0x56c2814233861a 0x2254547851100b2 0x18a415085450b56) (w 0x43c0c542778ce6 0x9dc33382a3029a 0x2a3c12f410f8572 0x9e4598854509b2)) (q (w 0x57c11985cf021e 0x91411780c10376 0x340412186e90372 0xc342b8823d0336) (w 0x1cfc11b82450e76 0x43e12187aa8183 0x8f40878abf1051 0x97a087c72902be))))))) (q (q (q (q (q (q (w 0x1cfa0a6c2450486 0x22bc39e423385d2 0x1ca4087823284bf 0x43e39480c11716) (w 0x148c3c483fd0f6d 0x151c5be42338cc6 0x335c2808b9704f2 0x30e408742778376)) (q (w 0x88c15c82450536 0x88c08742e98e6a 0x2bec57e410f8e6a 0x14943938c1f092e) (w 0x1cd439d87d50a46 0xc360af8243048a 0x15141178c570855 0x120c23f89770a02))) (q (q (w 0x90c1228237061a 0x13a117c2e9021e 0x2b64317847f0226 0xba41a2810f045e) (w 0x9dc0498510809f 0x1fa407c81130012 0x91462582e9032e 0x1492089c04f0376)) (q (w 0x1f741b3822f8dca 0xc3639a87030b1a 0x131c4328231045d 0xc3432985790916) (w 0x80c42285630b42 0x1c744728c35004e 0x65c39a812f0202 0x9e414d82451896)))) (q (q (q (w 0x57c174811319ae 0x40602781bb0486 0x16c69c805302b5 0x24060858d04ee) (w 0x11fc07e88450a02 0x44c0c58101090e 0x312c12282430532 0x13c0dd8cd71086)) (q (w 0x13e0cb873505d2 0xa7c4218be9021d 0x13c5cf83471082 0x24d2027c82f0446) (w 0x2a62029c1cf1526 0x27043a340c1809e 0x43e20083e88203 0x44e1a383170db1))) (q (q (w 0x604097c32b068d 0x9de0c488a88463 0x1b52174c1cf13c1 0x21041a3430d8c5e) (w 0x340429586848857 0x2f4406044978182 0xa0614082b6898f 0x11d2281c0211369)) (q (w 0x21c46714571893a 0x199e63887388b43 0x173c36ac1991751 0x6cc14046d99846) (w 0x1e060b2872e8dd3 0x18023c5c35114b5 0x10f4620479b8c42 0x1ee61a889828f4b))))) (q (q (q (q (w 0x6923eac17f15a9 0x12d434841a58436 0x208e1a68d5e8d23 0x32ca069c0d30ae9) (w 0x1b642e545758982 0xe3e1a7838e8b97 0x2e6a36cc4f7191d 0x13044ed46078c0e)) (q (w 0x10a650d8428907f 0x353a1c7c41f071d 0x126c354441f830a 0x2c2430248438922) (w 0x219618b82ef1196 0x482472cb4f08e9 0xf5c5dd4983831e 0x15e466583530ce6))) (q (q (w 0xaa4cbc6210af6 0x229439549b58136 0x27066658672914b 0x267a4edca791029) (w 0x1b4c3964497892e 0x76c15b885904c6 0x2041158229033a 0x131c122899f0e52)) (q (w 0x144c61e84970e82 0x125e06081810e26 0x1ca451a80810fe1 0x125c39c8245133e) (w 0x3042898c3d098e 0x30fc1a288c0892f 0x125c29584c70e76 0x29439e43458182)))) (q (q (q (w 0x2bd439b86490b42 0x2e242b685670ad6 0x1d04399873f0bb6 0x142c399849d068a) (w 0x1be424b873b187e 0x144c263873f187a 0x2b7a052c0c1030e 0x2d3c4274345864a)) (q (w 0x1ccc39f873b0e6e 0x10ac0ce81bb092f 0x1ca411e850b0336 0x30426383df170a) (w 0x1ca411b8b9f014a 0x15b626383df170a 0x2a8439e46d38486 0xbdc274836d10b3))) (q (q (w 0x1c4c43489db0e82 0x29246808347178e 0x1cfc052856d049e 0x2bb406086d30e52) (w 0x10aa2b6c56d049e 0x15b419a86d396aa 0xd1c052824b173e 0x2941a34335814a)) (q (w 0x340c128833515ce 0xcd6052824b04a2 0x30419a8a490335 0xd1a19ac24b04a2) (w 0x230605288698626 0x221639f84351109 0x98c3a0873d0e66 0xc5c51c850b056e)))))) (q (q (q (q (q (w 0x93c11e834705d2 0x3045e088c10336 0x1b1a174c335014a 0x1b1e1748335014a) (w 0x168439b48c18446 0x1cfc39d840115a6 0xcd426388c10dba 0x292441448c18cae)) (q (w 0x1c4a4edc23d0182 0x1c7a4f2c72d13d6 0x1b6e39186db16d6 0x1ca44ed82e913c9) (w 0x2d3c087471f9182 0x1bc2391c73b07be 0x1b6c39186e1138a 0x276c38f8b810e66))) (q (q (w 0x29426388c10e52 0x30428582e90ada 0x1c7e12186db866a 0x2bb42b680a50da5) (w 0x93c38f87290da7 0x1c7e3a086db8db6 0x66a363c24f0d8d 0x136457c46358c6a)) (q (w 0x1c843c6881b086a 0x18d40cd87ad0ec2 0xba4052871f1a02 0x88c36380c10a16) (w 0xca42798bd88c6b 0xcd438f819b1036 0x25e2390c58f0182 0x1c84680842b0ece)))) (q (q (q (w 0x29436386350b1e 0x18d611186db05d2 0x1ce4174856d0fe1 0x15b6200887485d3) (w 0x131c39f873b19c6 0xba42c78635066a 0x93c36942e98dba 0x302c38f42e985d2)) (q (w 0xba605282e90e52 0x1b6c052812f0e81 0x65c02980a585d2 0x14c36280a480a7) (w 0x4be680819b00a7 0x92449a8a771775 0x6640ca8329046e 0x11ca174c0a50502))) (q (q (w 0xf8c2ee43358862 0x131c2b2873308ea 0x122c14b82b901ca 0xa7c3298c47095a) (w 0x2941a382170336 0xa7c61b87290456 0x85c0cd842b033a 0xcd21f1c0a5068e)) (q (w 0x89c1ae835703c6 0xd4c3c783bb08ea 0x25941f187630f66 0x12b425b85590e52) (w 0x30dc1cb80e50916 0x67415c865317d2 0x10ac14b829f188e 0x85c08984c70336))))) (q (q (q (q (w 0x1cda19ac0a5068e 0x131c24583e39baa 0x19442fd89630e66 0x39438d82b703ae) (w 0x237c25681cf0576 0x1cca19ac0a5066a 0x14bc32a442b87c6 0xcd4052891f0aca)) (q (w 0x30f4263873b0802 0x2ce219ac3350a26 0x8dc541443183e6 0x2a4c0298a610336) (w 0x29ac4994635814a 0x66c43982371422 0xa045f481cf0c5e 0x29419a82310c6a))) (q (q (w 0x29dc29586748c6b 0xc5c0e781bb0312 0xcd405282810226 0x6242cf41138c6a) (w 0x167e263872907be 0x6742cf88a913c1 0x167e19a811300a6 0x167c174827704b5)) (q (w 0x96e19a811300a6 0x4bc0cd862f18f9 0x44c029825b046e 0x13c029c335014a) (w 0x13c0298a98809f 0x4453a89fc809f 0xae45348ad714ae 0x66c05284c707be)))) (q (q (q (w 0x2ccc027824b04a2 0x3040528a6915ae 0x10aa008c04f048a 0x19b4280848b095a) (w 0x29426380e5056a 0x304128824b0336 0x2e146bd8011009e 0x131c1ef82450e52)) (q (w 0x1cd2008c04f04aa 0x1b4291404f8a4a 0x29642f84aa80a7 0x1ce2060c50b0a1e) (w 0x143c39887350c12 0x91c36e41138a16 0x1cd4498873e825f 0x1cec179896e84b7))) (q (q (w 0x1cc439a8a4104b6 0x9de39a871309c2 0xba6285893d0e69 0x1cec1ff8a731a81) (w 0x122c5438a410a46 0x283c270873105d2 0x58c21e82770e82 0x142c39a87130a1e)) (q (w 0xb1419f42778df2 0xbce44c8c8485d3 0x2f2219acb310335 0x15dc59a42f385e6) (w 0x3092215cbe70336 0x6945d88c0d1a32 0x10ac0cd8b7d03de 0x28c5e4442b8a82)))))))) (q (q (q (q (q (q (w 0x12b62e989808957 0x16ec206859b0bcd 0x3413b44c792d6 0x260450287ce8b37) (w 0x250a2cfc3510a1e 0x1d0439f872d05aa 0x17400686f90e6a 0x174e008850b0446)) (q (w 0x174c304c2410e51 0x268c55b8a050506 0x26042cf85bd0336 0x5822e9c50f06a2) (w 0x1d0231ac15f02ae 0x19b637c8735141e 0xbc2363c2eb0c6a 0x1b1a369cb39112a))) (q (q (w 0xbcc00686d304a2 0x1b1e4c085bd0336 0xc1bb80ff0911 0x3436382e71672) (w 0x66c2e98b5d05e6 0xdb4069859f0b7a 0x10f4285850f1302 0x28145908351069e)) (q (w 0x18042318ab71346 0x22443ab459f887e 0x174e3cf87bb0e22 0x3dc244801d0239) (w 0x1b1e6a18698803b 0x1d5c40682c7055d 0xc544128d590f76 0x1d0218ac2f705ae)))) (q (q (q (w 0xbdc18a885f0cc6 0x2424486c701ca 0x143c006801d06ee 0xc5628580d304c6) (w 0x174c17b806d0cc5 0x148c36687cc8ba7 0x57c1a38c208d9b 0x174c03687350d9a)) (q (w 0xd442878b5d062a 0x118c306850b156e 0x28142cf843f0c02 0x2c841a789a301a6) (w 0x1de416a864881a7 0x1a7426f87110d4a 0x80a18acc210d9a 0xddc01180290006))) (q (q (w 0xc5400680f90912 0x34c00882830e6a 0xd441a7850b0a1e 0x18344d18ab71642) (w 0x28142cf843f0c02 0x28245ef8c3a81a7 0x3455b80f90376 0x26218ac0d30a16)) (q (w 0x2b72053c203014e 0x57c0bb80b10ba2 0x156c08e811b007e 0x32c24480a70362) (w 0x141418a8b5d000e 0xd441a7850f001a 0x118c28589a31642 0x28142cf843f0c02))))) (q (q (q (q (w 0x1540ae40a781a6 0x55a058c1370266 0x2adc3364133843a 0x29c6108a050a16) (w 0x876127816c814f 0x9da18ac2510f9a 0x1b418a819b064e 0x142c55b843d0a1e)) (q (w 0x321c502860108c6 0x10fc053801116ba 0xc54417800c862b 0x142c39a850b014e) (w 0xbc40918c8c814f 0x137c6ac82f7062b 0x143c3a087fb03ee 0x10fc300860d0a0a))) (q (q (w 0x268c05380d30b3e 0x58a193cbd5140a 0x167e0af8c211652 0xdcc2b180250911) (w 0x174e0e781c08ba3 0x15dc352c71904ed 0x1fec3e685d30abe 0x34036859f0ba2)) (q (w 0x29c1418bd5064e 0x28144d18ab701a6 0x142c287843f1642 0x2d8c0d886a4814f) (w 0x25ec3fd84810ac6 0x303a069c283014e 0xbcc5b3432798de 0x2ebc1d5819b06a6)))) (q (q (q (w 0xeae14180a70a1e 0x17f41b48ac10911 0xda621e89a506a6 0x1cfc25289d10e55) (w 0x1c2c1d287bc887f 0xfd22e8c7090e02 0x10fc2e845d38642 0x1204300860d087f)) (q (w 0xda41a687df06aa 0xa1c14180ff0a1e 0x29c21e83ab064e 0x193424440d381a6) (w 0x1a943fd43278c02 0x31aa069c0d308ba 0xfc4c143ab807e 0x8dc38c8239145a))) (q (q (w 0x1804004819b001a 0x117425a89ff050e 0xeaa2e8c50b01a6 0x8dc38c823910aa) (w 0x66c2e884830ff6 0x29c22e89ff096a 0xeae28580d3001a 0x21344bd831f1031)) (q (w 0x8e411b8855031e 0x34053843d0e32 0x34c3fd819b0a16 0x34c0068c150756) (w 0x34e28587350a16 0xeae037831d02b5 0x1cfc2908d5100d9 0xacc165810b020e)))))) (q (q (q (q (q (w 0x1cac18e845d855a 0x66c39a86f904ee 0x342b1819d036e 0xa0c069850506e6) (w 0x34e21e850b04c6 0xdce3988bc319c5 0x134a282c3b907b9 0xdca2e8c78909be)) (q (w 0x143c2168ba10246 0x158c0e9819b0c16 0x34c30584810aba 0xdce69d874081a7) (w 0x5540b1464d8e5a 0x241c5f646a582be 0x159467187410e76 0x12042ae8573106a))) (q (q (w 0x142c39a850f0c16 0x137426d82c08d9b 0x1cac39f8c7b0c8e 0x27ca160c56506f6) (w 0xb041a986db8b92 0x74c0cd8735040a 0x10b424085630aba 0x120c15c850f0a16)) (q (w 0x170416186748583 0x1b3461282c10856 0x15742b181d30336 0x182c30184810c1a) (w 0x34c053843d0a1e 0x10ae285859a8583 0x57c0c8824d0ee9 0x3421e850f02ba)))) (q (q (q (w 0x10ac03580110a16 0x1cfc58a86f88857 0x194c21582f70e6a 0x29c070805d08f2) (w 0x6d40cd81bf0012 0x6ec00687db0e52 0x110c14480110ac6 0x142c06982c10902)) (q (w 0x158c0da819b1512 0x110c24087db0512 0x10ae16080d3087a 0x170461d82b506d1) (w 0x27cc0ca85c70b92 0xaea2cdc43d0c42 0x1952301c563090e 0x15722adc47d0ab6))) (q (q (w 0xad42ad8327864e 0x6d430146cd8c06 0x1b3431d859b0336 0x10ac30082c1014e) (w 0x10fe21f87348b37 0x15dc0ec811d06da 0x157c310860d0336 0xd4c36d856306aa)) (q (w 0x143c2b1847d071a 0x314053843d0a16 0x34c2cd8b5d0196 0x180e21586010582) (w 0x171433a81cf0dad 0x10fa366c9fb06a6 0x340ff8355181a 0x6540e981b10aba))))) (q (q (q (q (w 0x1b5e4948adc887f 0x215c2e486750652 0x66c0e08bb106d2 0x188430186cd087e) (w 0x29c21e850b0a1e 0x1c00286010c1a 0x2d7406580c5190e 0xb04069842b0b36)) (q (w 0xda60ad82768383 0x143c05a443f8426 0x15cc1b686038a16 0x25ec193855b0abe) (w 0x166c5ae80cb0382 0x29c06982c10856 0xd3410d89808197 0x2602069c1950b12))) (q (q (w 0x20f20e0c071154a 0x34e065850f01a6 0xb065168cd901c5 0xc9e1ed83cf0b45) (w 0x195439a848b045d 0x21cc417823f15ee 0x8be287850b19a2 0x56c42f86a50a41)) (q (w 0xa1c17382eb01c2 0x122c23c860b1292 0x12b419387350caa 0x10f4287819518ae) (w 0x8bc285800d014e 0x87c070836885d7 0x1694003889500b2 0x66c4398b390b56)))) (q (w 0x34c117800d05d6 0x142c28780a7087a 0x1cd42cf866c81a7 0xf14255822f801a) (w 0x29c28780d30c76 0xd38a16 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2139948428184489377798),(6,15033811097),(7,396364601266618375),(8,1581239),(10,98531217830747915955060808),(14,7969961829221400739975),(22,1080987069898670224),(26,133605495595214),(32,128103306305670),(34,9298280512273448853643),(36,3837386685927263756335),(37,3062420740409147867142),(39,123151208546336),(41,1135030257909891104),(46,1008911881928704047),(51,9335174030111171772494),(54,16913268829),(67,222655064268806),(75,927847081589571616),(77,113261375783055),(78,73753441109525380510212277),(81,9298240006267967332491),(82,9298212978621546971292),(83,1094498968695120052),(84,626454485295589559521294557321),(86,8117508748118953459857),(88,66497856892333821424468114),(89,1080987069696835665),(90,1135039063198007502),(92,224859992965126),(93,4464580493531110973495),(95,1094496219781619895),(96,1135035763387744412),(101,1094501718212403380),(105,623995230898868872823782686900),(128,9187573055923462873261),(135,508950193299922958),(137,128657290379420),(138,824254950485975175),(149,842269349196906635),(151,16174669840),(153,5111711971772808855189187672096916),(154,1040432131183337622),(163,66800826086393288456257672),(166,7600927849310195515424),(167,1139547611231821993),(169,56826413324833400558870668),(176,105563586494497),(177,85772108308513),(178,85771571175457),(179,123158255870139),(180,73753440677124285508771919),(181,83567246057489),(182,123155504037921),(183,4169401060405050613785),(188,9334921798841399476370),(201,222104838832168),(207,63228495978546),(208,31131758528153741401669642),(210,1058470169796796589),(212,508960090113040416),(224,623994324019996177719150911629),(229,35364179619045444489150503),(232,126455515504777),(239,76473561196237181991485611),(256,9335169527061367193779),(257,8633913992245169733770),(259,139104933027954),(260,134702725243019),(261,59927343505434),(262,1116998272919207993),(266,73148682903179255057121453),(270,1008912430745714721),(274,11476983855),(278,463901001343385614),(279,1135043460573126830),(280,139103321989277),(281,623994322949589565557239676960),(300,131954281717934),(301,1117015859064471577),(302,131954281660560),(303,115461405974642),(311,14352084835742194417670),(312,34456378341592113233592338),(313,15704121419),(315,133605092458648),(320,136901748514982),(325,9298086840439994327101),(329,9335074921779089465418),(339,7969817691493806317718),(352,606664069832274635219849674901),(353,8707921672960839467182),(356,1098993770350174322),(359,1058470169931014317),(365,4612194984015327518779),(366,34760565358550211042435099),(370,517946396431958042),(372,292766964819165209),(377,8670987641421523443881),(384,1035951072549920782),(386,9335174031210616479913),(389,1747465378990456861),(390,9335174029561348759733),(391,517967839056322615),(394,8634004071385952239708),(401,465519862336850895076083253388),(403,129207784546445),(410,1139531664017686696),(418,1139544311153041589),(421,220457719136328),(432,76473708765686172778922184),(433,1121528812863389868),(434,601711705507272119599546933420),(435,7674777890850203615367),(436,601705357945720331303233159308),(438,16309379303),(439,1135035756072149085),(441,138551350485024),(444,69520909405732027682111622),(448,1139544308938367133),(451,66528037666919),(453,905332936777318548),(454,127008761258150),(455,72845750544066088493457553),(456,8855446081008154804368),(469,66497819940297229514997905),(478,53331481591834),(479,51132592922694),(480,69823804402924402805981206),(482,9003105606937009897652),(488,1116992773347090492),(492,136904768757913),(496,508963937799725127),(497,1035876298645954582),(506,8965964399368870273158),(507,1837530776011939919),(508,117659959230487),(513,62128917159968),(514,133603213631638),(516,72544183180914497052966990),(518,1062978719844016334),(519,1089975026156232870),(520,13356163207),(521,127556637737062),(522,1085491219280551951),(527,76473745672679621185970321),(529,601709892007956818701038461081),(531,851283145655558289),(532,1062978717293699211),(536,8670987641421523427466),(537,7969952794534623781000),(540,69521130482871455388450832),(541,842273747646120104),(542,16309264599),(543,4929170292291341039614924724306068),(544,15571026040),(547,75264598474125007253766312),(552,8966086009753754329254),(555,139104932790386),(557,75264561549111112553316374),(558,4929180197322812254838060050858009),(560,995394484165582994),(563,8965964399369407144070),(573,111611974123661),(578,11678310442),(587,9150666050928706699302),(591,136905506881749),(592,1121523314097250473),(596,119311441690777),(597,76171182131347189663228079),(598,76171182131347189663367340),(599,133044866834483),(611,8892389113699075989684),(615,1121529913449144499),(629,37782510950181813489213480),(630,127005875183751),(631,563003285104230429),(638,8634112172063478898702),(639,8670987631525918793884),(640,1121515066753458342),(641,1094477526070321287),(642,584378428820651199977258844298),(643,508960090112655377),(644,138553297805468),(653,8486339991271142645818),(655,8965964399368870363290),(677,864776896872423488),(680,8929260007974068936726),(694,1035894442332643345),(696,544983388365463574),(698,9335142501614574313625),(707,136355549880550),(709,9150670557827942711496),(712,9039746863817274048646),(713,8854874052375343210513),(719,102814538539041),(720,1135040712263213136),(724,9335174031210683580598),(727,563013732679901244),(729,9298240005718076661856),(730,563009333223759931),(731,79171347423311),(737,1058458625931321514),(741,73148867591322213893497014),(744,9298086808004669849626),(745,9335146978822566682758),(752,106114953052320),(753,9003105586046356045980),(757,837732756368056358),(764,123158188458017),(767,136905506840755),(769,138554573144279),(771,73450582465323217091780786),(772,16174620718),(778,8929260077243368595478),(779,113259361722410),(780,4612194984014454939695),(781,1135039063196975183),(792,1121531011081502901),(794,66498004475290311619412001),(806,138551351525408),(813,102816619585650),(819,1053905541636218930),(822,1135043460572839968),(827,213856219643910),(828,128654538793098),(829,216055242899462),(830,213308745809960),(831,222652312666118),(832,224851335921670),(833,224853617901608),(834,1139543212648267957),(835,102816619348082),(836,53330676506653),(838,3318049),(839,3350817),(840,75263565325826098019377288),(841,73449180359629785277874310),(842,3187043),(843,3187015),(844,846779546028261515),(845,806210858115325990),(846,1135043453593067613),(847,914334090999971996),(848,15906717905),(849,195168951697480),(851,222656742391880),(852,224306009833544),(853,1090000867430719627),(855,1824024375511933004),(856,9335147007963584495797),(857,824241202966454354),(858,1094501715594895529),(859,1080917243057602639),(861,136904701575369),(862,481941790816600143),(864,85768417058875),(866,9335174024610325127337),(867,69520171445886089958613126),(868,15503999145),(869,16308322406),(873,8670987641421590651050),(874,9335142475223409205418),(875,1080987069697228956),(876,9335065932719495217297),(879,8855364996969045753910),(882,1080977169931051089),(883,599233709661037666340151115798),(884,1121499123834757255),(889,1139547610023698601),(890,113260906020911),(891,136905573982412),(897,1117015867252736089),(903,134702456807590),(907,846779546565230748),(908,842272097640358027),(910,117657945956491),(914,37783396502000237560561704),(915,138548934877277),(929,9150639005139001606187),(931,1121528813870252205),(933,9150593984536427307062),(941,1058467422225785007),(943,8634112156677160951822),(949,8929188007554702639126),(954,1135039062526771232),(960,105563586428961),(963,132503232176300),(965,1085496718383653069),(968,16644243545),(970,9298240006267967610955),(973,1139547611231699154),(976,76171182126845784897667151),(978,134156727894237),(979,9150620988537844391975),(980,517970587835555862),(981,85771571437601),(984,9335106467317446795437),(988,9335147007963584798933),(991,14832836817),(992,9298239956231530414112),(993,9150621011627119288416),(994,9150621011629736509529),(995,9150666047626010296409),(996,133046813253654),(997,8302025739450220544153),(998,74962256181087482048905248),(1000,1135043459431538720),(1001,544999334170386520),(1002,8301958157414907936913),(1003,131951059804241),(1004,3099395317540793450536),(1006,1117024664621293736),(1007,9150666051479267770566),(1008,128656485195914),(1009,116562259992721),(1010,71334740879533037279838348),(1011,1058448728514674830),(1012,100617059246215),(1013,129204092354606),(1014,824256596061913175),(1015,63227757641750),(1017,12282306710),(1018,544988887064903712),(1019,4464621021529241034784),(1020,4464621025927287545888),(1021,1094477525801844870),(1022,68723839295544),(1023,1094498968627798197),(1024,12080783472),(1025,139104596893867),(1026,1139543212648366288),(1027,136904768675993),(1028,8302025739450220486801),(1029,1139543212648317130),(1031,1080981022584717456),(1032,103914385932352),(1033,102814874558598),(1034,9298028310144358809756),(1035,139103322218696),(1036,139102986404013),(1037,139102986444973),(1038,136354474958935),(1039,136905573982361),(1040,1121529912374952103),(1041,1117025214175879373),(1043,106114953109676),(1044,106114953109672),(1045,213310893555784),(1046,139104933011672),(1047,12953485487),(1048,103366643826827),(1049,1062978718233223343),(1051,16107012176),(1052,1139547611231748312),(1053,1085494517078286505),(1054,15637840044),(1055,9335174021309776732305),(1056,103916131229862),(1057,1837517582073692185),(1058,1044962120432017583),(1059,1040432130981970062),(1060,1135009371148263485),(1061,68723839074333),(1062,968389929100058772),(1063,544997684231585830),(1064,128650578813027),(1065,133056611278947),(1066,116560246309013),(1068,1089939837421322300),(1069,102816619372691),(1070,292766415130460189),(1071,138553498763357),(1072,129206173802669),(1073,1135039063399211180),(1074,76473561196225635710099634),(1075,481918149437284378),(1076,106115422855328),(1077,8633923006042299809964),(1078,8929070911221921120426),(1079,8707854107422428897417),(1080,138546049278032),(1081,12080996520),(1083,3099395317538511470598),(1084,1918659564040838266886),(1085,544999333096259609),(1086,138555109056627),(1087,54407565543407564495143048),(1088,50780788071051228687237254),(1089,132504104689824),(1090,1116961434782851122),(1091,1116998270905163831),(1092,8523413693231168815273),(1093,131957099831405),(1094,1139543212648243404),(1095,118209782292633),(1096,544999333096251417),(1097,3800470679781707800623),(1098,129207784136843),(1099,9187577550176570228888),(1100,129207784038539),(1101,66524816007200),(1102,131955220938856),(1103,8670811988390866698375),(1104,76472675203001665288863776),(1105,1139544862318485724),(1106,105565331071033),(1107,1035894442332790863),(1109,517967838720778295),(1110,1117027414004408500),(1111,133604757184693),(1112,932341341542989970),(1113,139104060407989),(1114,9335169527061367455956),(1115,1139544860908855477),(1116,517946946456313882),(1117,783685715971620923),(1118,139104597278829),(1119,1139539910891774106),(1121,139102985756733),(1122,1035894442332799046),(1123,463901551636135983),(1124,12282150963),(1125,1139544860908855483),(1126,563012083009683516),(1127,83568722632727),(1128,68727060914256),(1129,7084252354570109820987),(1130,8154379702874804502676),(1131,1080969475833266320),(1132,136904298930380),(1133,106114617417881),(1134,544999332425170969),(1135,16711876777),(1136,17833685210871661313736710),(1137,1135043461982617789),(1138,1035941169899167766),(1139,8154415755863763951803),(1140,132506252378321),(1141,1094477526070509718),(1142,1094477526070542490),(1143,869297544030929050),(1144,963883582908375193),(1145,9298239982623769100320),(1146,37222846517228019213326997614924824720),(1147,977398780709625990),(1148,133605831188693),(1149,1121530462063894697),(1150,842273747377504394),(1151,1135043461982658740),(1152,1094498968359362743),(1153,100617461899411),(1154,563016481593032760),(1155,131955220553809),(1156,63228093325338),(1157,3099408829990284967942),(1158,127007620407462),(1159,130304812941480),(1160,76171514199766513923891408),(1161,563012083009732687),(1162,1044962120432017454),(1163,123709622419609),(1164,66524815818777),(1165,134702725243050),(1166,4464621029226963206169),(1168,96218677321870),(1169,1099011914909311159),(1170,1040455772025577647),(1171,8966176069101917806726),(1172,123158188490785),(1173,61057026490673648194666635),(1174,74962255690162136645107729),(1175,1085494518957400233),(1179,569517707998579937309006938246),(1180,76171182131347189864710316),(1181,100616656593031),(1182,68725987016736),(1183,106115422724249),(1184,139101174210713),(1185,4612122903329330626585),(1186,824257699600760999),(1187,8966176068551625236614),(1189,114906549289064),(1190,76473708761182573151494313),(1191,76473450479738445022986409),(1192,123708011675801),(1193,139104395559032),(1194,136353803935833),(1195,623996742240588306150480822446),(1196,1035928531555958952),(1197,307045703955184262902547415072),(1198,544997684231815238),(1199,14161469587),(1200,136904701575337),(1202,1121529913046130869),(1203,8560329705974331457736),(1204,1040455772629491847),(1205,129207784546474),(1206,136904768757969),(1207,1139547611231781084),(1208,1080943081916432416),(1209,76171514204273412018700455),(1210,134698563764284),(1211,1121529911972389045),(1213,9298276039463033012434),(1214,123709622329532),(1215,846779546229506194),(1216,1062978719843991756),(1218,1139544312227045589),(1219,121509860958346),(1220,8670811988391068262553),(1221,1139544861915750605),(1222,8560329705974331482318),(1223,4169428084752130891850),(1224,8855473044873370263623),(1225,128101225758808),(1226,133055268978710),(1227,76473745663676820716421307),(1228,12282380423),(1229,9003105611335123452051),(1230,132504104632492),(1231,16174817460),(1232,76473708761179823500034248),(1234,9335151511563212128460),(1235,66497229585940075653529739),(1236,139101174210705),(1237,7969961806681882173575),(1238,9150666051479267770439),(1239,1080994216724250702),(1240,26297235985448724523532298),(1241,76171477148607293730594848),(1242,510091144433862215064691474567),(1243,1099011914909532372),(1244,8965919329282165276698),(1245,134156726722611),(1246,9187577554025263325362),(1247,1139540462862344379),(1248,1139544860908806312),(1249,58830046773327),(1250,68727194738717),(1251,117657945514073),(1252,15905726544),(1253,129207783759947),(1254,1139544860908806301),(1255,9298240006267967611082),(1256,544999332492271641),(1257,26297235985448174767718406),(1258,3210111814629904146450),(1259,134697892724818),(1260,9335137998015013961932),(1262,1139539912166957229),(1263,869289297358094493),(1265,16711876725),(1266,133603146301565),(1267,544757697290793403921059741836),(1268,1062978719844114638),(1269,133599051866141),(1270,508960090381549647),(1271,139103053611165),(1273,139104060407981),(1274,16174710929),(1275,9335169527061367455961),(1276,66528037437481),(1280,1085490668451856417),(1283,1139544311555596466),(1284,127005875314838),(1285,626464157735231702525732356240),(1290,8929066404872709161106),(1291,1117015867454570701),(1292,846779546028187787),(1293,1058449279075721355),(1294,118207768879242),(1295,563016478237351977),(1296,68723839295520),(1297,15772475506),(1298,463919145969926223),(1299,138542827659296),(1300,37783396483980339681173564),(1301,76171182131347189529133243),(1302,134702188167317),(1303,1058470171071561771),(1304,563012082808250445),(1305,9298244509318174605513),(1307,76473487400253687496032457),(1308,133603213631654),(1309,65289816489413132611166344),(1310,9334894773395344654475),(1311,127558851780647),(1312,508960090381475872),(1313,8560329705972183711912),(1314,1139547611298881761),(1315,1139544862251368636),(1317,1085496717980852429),(1318,136903762043084),(1319,1121523315976511686),(1320,544997684231733304),(1321,8560329705974532849870),(1322,136903761952921),(1323,136905372786904),(1324,136905372664009),(1326,1139541013624946888),(1327,562985691509096480),(1330,1139544860908806325),(1331,1139547609687875765),(1332,126456119574702),(1333,10470252679),(1334,76171514204262965718818976),(1335,1103514962096447634),(1336,1139539913106366621),(1337,136905372663977),(1339,1080994214375129232),(1342,7896026202246511779890),(1343,1040434330542112918),(1344,75264192524144450668519590),(1346,517970587902730319),(1347,136905506881717),(1348,139104597278893),(1349,1094478076094898330),(1350,1121529911972421813),(1351,1058470171138973835),(1352,8966153550553756844200),(1353,1139547611231813862),(1354,563013732679901276),(1355,134702859387048),(1359,134702725243034),(1360,563016481593065532),(1361,130302598029450),(1363,123160135016604),(1364,15906275496),(1366,136905573146732),(1367,581900431904289392926215250055),(1368,121510599155912),(1369,139101174456480),(1370,309521281802277595749064212552),(1372,900812295659192457),(1373,9298276040561604960416),(1374,1094477525197996179),(1377,9335169527061703000269),(1378,1089999766509248538),(1379,1121523315976560841),(1380,130306356682952),(1381,626472622208523650349258932396),(1382,103366643605651),(1383,63227824889878),(1384,63227824889926),(1385,66528037625936),(1388,139104932790453),(1389,1139547609687883957),(1392,8892375600151817486536),(1393,121502545149984),(1394,963883583378350223),(1400,76171477315285562806427817),(1401,136355549880537),(1403,123158188392481),(1407,614085966415816481548637372512),(1408,9335174016363987919017),(1409,1062978718233125003),(1411,106114550341785),(1413,1058448728716075162),(1414,1139547611231518873),(1415,563009333223710749),(1416,1040445325121503367),(1417,136349643120727),(1419,103916399558813),(1420,76471679376073006422163473),(1421,123709890822301),(1422,292766414929133593),(1423,102816485294234),(1424,133605831155925),(1425,1139547610761617589),(1426,1058449279075868826),(1427,8892389104352958570671),(1429,554655171795265149568866713736),(1430,119311374639250),(1431,8486322025257252274310),(1432,139102986346675),(1435,1094478076094881962),(1436,1058470171071824010),(1437,1094478076094660755),(1438,8117414157133615882380),(1439,16980345005),(1440,79170139185167),(1441,1121529913046163637),(1442,9335174029561348718773),(1443,103366643761299),(1444,544755278406032920444406988938),(1445,563008781253206045),(1446,96218677100583),(1447,126457662332999),(1449,133602945179798),(1451,124258908258418),(1452,123154966519841),(1453,1135012671898673308),(1454,8966135548799832473746),(1455,8929066404873044705419),(1456,127005875363990),(1458,35738087563281),(1460,1135039063399309484),(1461,4169428079254035374094),(1463,9335174031210079502548),(1464,522480784532529207),(1465,129206173147179),(1466,517946396499173414),(1467,842273747645841542),(1469,127008760782983),(1473,1121528814205796553),(1474,113259361722383),(1475,463918595744325646),(1476,62129386938385),(1477,16912228445),(1478,136905574211810),(1480,72544035606954758604668942),(1481,85765933981746),(1482,123155772473377),(1484,59380809195562),(1486,9335169527061300076717),(1488,102816283992218),(1489,8523413693231168536710),(1490,1094503917571063974),(1491,842273747377684630),(1493,8486524694388450672815),(1494,6862977020473640075402),(1495,1139539913509134509),(1496,1139539913509036205),(1497,102815948423322),(1498,58829241442374),(1499,58829241442318),(1500,98967791927441),(1502,1117024664419942544),(1503,4169428079254035619857),(1504,106115422920864),(1506,626471413208682846405227020459),(1507,106115422748817),(1508,8670987641421523443850),(1509,1058470170803527855),(1510,9297807593624872656977),(1511,1843286),(1512,1843278),(1513,123709286932626),(1514,1761376),(1515,1089973376687399081),(1517,96217066512527),(1518,123709286916241),(1519,132503232176296),(1520,16174710959),(1521,1837521980254511180),(1522,102816283992234),(1523,1085496717980590253),(1524,1121530463741853863),(1526,563012083009781840),(1527,1008885488952213536),(1528,53330676473881),(1529,119311441518758),(1531,563016481593196636),(1532,134155586912370),(1533,1139544860908757149),(1534,1121515618388508818),(1535,16174653456),(1536,1117024664621359272),(1537,544999332425162777),(1538,1103511113872875695),(1539,9187573052624927580329),(1540,1139514067401810000),(1544,1139539913106628796),(1545,900812294585450633),(1546,127008761045161),(1547,7969808679346547925128),(1548,1117024664419205208),(1549,1139545409590984885),(1550,1008925627905581208),(1551,106115020071065),(1552,105563317608481),(1554,9298276039463032750258),(1555,563013731270271005),(1556,517972787999858726),(1557,932356183070220359),(1558,7600761199081552486428),(1560,1094477526070583465),(1562,12282093703),(1564,9187577558970112794774),(1565,9150666051479267508390),(1569,83571004416032),(1570,8707921672960638042284),(1572,99517816004722),(1574,1121523862846480534),(1575,1099011914171326642),(1577,9335174021312260038825),(1578,117655462412310),(1579,9298240006267967209642),(1580,8929233055646141317142),(1581,58830449401898),(1582,9298244509318241714317),(1583,9298276030114096889970),(1584,56825306493165181198278796),(1585,7084391982655930638369),(1586,62871558931738411075223692),(1587,9335137998014611202235),(1588,8301904130713262031001),(1590,118209782366361),(1592,517972787932618802),(1593,15100436563),(1594,544983388365709337),(1595,1094501165839081646),(1597,128656685629522),(1598,136905574064289),(1599,544999334170386488),(1600,1139543212648169641),(1601,102816485367922),(1602,1058448728514699406),(1603,133605830647955),(1604,76473487305652255388516522),(1605,810742501195522185),(1606,128656685629466),(1608,134154512908402),(1610,824254949345083530),(1611,1121515062860415036),(1612,6899906535768945041562),(1613,8670811983992216232071),(1615,1094478076094898346),(1616,846779546565165170),(1617,102816619511955),(1618,98416760938639),(1619,133603213631623),(1620,842273747176325270),(1621,842273747176317063),(1622,842273747176325286),(1623,136905574195431),(1624,544998782669103126),(1626,8634121186418619629703),(1628,16711819465),(1629,1089999768120098866),(1630,133048692392023),(1631,133055269208162),(1632,131951059861583),(1635,131957032878159),(1636,63227757674522),(1637,139100906021032),(1640,1135039063265132714),(1641,70729798237272470224715911),(1643,127005875388591),(1644,1094498968694833299),(1645,69823804974949733793865862),(1647,1094498968694874259),(1648,1116946040076558368),(1649,16309346410),(1650,15503081578),(1652,1135044011537260713),(1653,2535600817008984088945030200721448),(1654,1139513522210095258),(1655,100617059377302),(1656,846779546028318867),(1657,139104932995265),(1658,139104933011688),(1660,1139544861982597307),(1662,10469466139),(1666,4612194984015327404061),(1667,1139544311555645621),(1669,69520134529876093897367686),(1672,134702725259445),(1673,9186996510498763456534),(1677,4868293345967603203088656224075916),(1678,1099011913835569335),(1680,117661972979895),(1683,12081029265),(1684,837770148085809267),(1685,222109000056931),(1686,846779546430816403),(1687,1117024664487215270),(1688,4612231016111686524984),(1689,8670816494188309397638),(1690,70729798237268071574225031),(1691,136905574064281),(1693,105561505357856),(1694,954875281457422473),(1695,1094498968627724434),(1698,4612167954169078308890),(1699,534854781217969166509856063622),(1700,136904768585881),(1701,1121528812057993369),(1702,8302025743848803926161),(1704,1139547611231649980),(1705,299615645535516606649866469382),(1706,132506184786065),(1707,74962293182699961126068424),(1709,481918149437308975),(1712,15772237997),(1713,76171514204273412018692263),(1715,100615582834826),(1718,91816201084998),(1719,65289927079803932852248712),(1721,486447588930183215),(1724,9298023757610289201184),(1725,100615380656142),(1726,63779392643122),(1727,138544975380512),(1728,12885393440),(1730,1094477526070435995),(1731,1085496717980688557),(1733,936862535503691847),(1738,133047081689114),(1742,12886450208),(1743,1058458625931436205),(1745,932341341542989959),(1746,1116992767508578336),(1747,6899861494274374975636),(1748,846779546565230738),(1750,134702188298408),(1751,1116978476005122080),(1753,12684107808),(1756,56628540203022),(1757,136343804370976),(1758,136352328237088),(1765,100617260572810),(1767,9150404794861318774800),(1770,463919145969901590),(1772,12483518599),(1775,648571678829961248),(1777,9297978721614015414304),(1781,139101979648157),(1788,8966135550998654369945)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2088326 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x255c0f986e90335 0xa0c4918b390012 0x22541b440a38146 0x12b40ff8333064e) (w 0x340708011087a 0x34c66f80a30a16 0xbae28780a70196 0x7d4109813706d1)) (q (w 0x38421e82eb0422 0x337c051850b001a 0x143c05380cb01a6 0x16410f83688147) (w 0x2ce42d585a5112a 0x3407080a318ae 0x142c053843d0a1e 0x4da051c0d319be))) (q (q (w 0xb3c19941f5912a 0x6440e0815a8427 0x142c07082770266 0x337c0fa80a7087a) (w 0x28c28784ab0426 0x33420e0c0d30022 0x3e4677819b03de 0x28e06980a30382)) (q (w 0x1604069ca4d0ca9 0x131c4c085bd0336 0x182a0e0c50f0146 0x26ca109c443050e) (w 0x11e439a838f0b3e 0x7041a9897b06d6 0x2ce40ff82130012 0x26042de819b014e)))) (q (q (q (w 0x142c006850f098e 0x23d413b41c18146 0x1204128838f0666 0x66c21e8b5d08f2) (w 0x131c1a989810b7a 0x1c070850f0146 0x7f4285800d014e 0xccc1b441ff8382)) (q (w 0x7f402b81ff0022 0x1c0708895087a 0x29c0e0850b001a 0x143c26389810b7a) (w 0x5b433641ff8146 0x4cc13b42cf8a16 0x9442ff819105ea 0x11e4240838f059e))) (q (q (w 0x1c0708895087a 0x29c1a9850b001a 0x131c4c085bd0336 0x7040ff80a30a1e) (w 0x704069897a8383 0x66c05383530b06 0x28c26389810b7a 0x16f40cd82410a1e)) (q (w 0x28c28784c71302 0x29cc0e78bf28147 0x25ec24187f28383 0x2c431a41c18382) (w 0x70430141ff82be 0x24020e0c0a70146 0xe743f242cf88a2 0x64409980c085d7))))) (q (q (q (q (w 0xc9e008843d0a16 0x9340c8815d0225 0x10f42858219042e 0x8ec00680e10022) (w 0x16c09b43698a16 0x10ae57b864c86d7 0x93405a44518472 0x440ae8191016b)) (q (w 0x64409b8b488957 0x1ae037806b00e6 0x143c03582170955 0x44051843d0a16) (w 0x66c66f80e1059e 0xaec07c80a70382 0x80c0f6823480e7 0x3e40398276826f))) (q (q (w 0x120c30540738576 0x17f449b41ed856a 0x31b425a88070736 0x29c287863b0d22) (w 0x340dc81ed0196 0x63a15ac0730a16 0x11e408d811d015e 0x38c13b82b50c02)) (q (w 0x337c00880a70a16 0x66a15ac07303da 0x70400882cf88a2 0x572255c50b001a) (w 0x8e40c844ad842e 0x1ae008806b095a 0x7146ec80b5064d 0x10f4287819b00d6)))) (q (q (q (w 0x70428580a30196 0x12ac07082b500e6 0x7b42028cdf014e 0x17f4329406b80e6) (w 0xe72039ca4d0912 0x1cc4bd858708f2 0xbb401683dd06a6 0x8e411d82190436)) (q (w 0x10f4285850f03d6 0x1b9402940b5842e 0x8e4285842a8383 0xc1dc80b5046e) (w 0x9400d80290a1e 0x70c0e380a70146 0x6e0ca80cb00d6 0x142c05ac0530e69))) (q (q (w 0x2e1409b8728838b 0x321c1b541ed80f6 0x30605180c0856b 0x7b4065850b0601) (w 0x6c124850f0146 0x7b411b872883db 0x1cd437281c483db 0x7b411c8af70476)) (q (w 0x3362180c50f0a16 0x2c2193c0e1018a 0x6440998c87042e 0xc9c0f680c1087a) (w 0x29c2858301001a 0x7141fe85d08957 0x2dc0af87350e76 0x195402085890726)))))) (q (q (q (q (q (w 0xad45ae842d08f2 0x143c0918dd9190e 0xc0400681950196 0xf1431d824d0a16) (w 0x12ac037806b014e 0xff40e240418182 0xbdc39a873b012e 0x104099815b02be)) (q (w 0xc9c255824d00de 0x3040f68301001a 0x29c21e850b0a1e 0x6441d5818c8083) (w 0x23bc189843e812f 0x10421e850b012e 0x9da04bc0a7064e 0xc9c02080971b4e))) (q (q (w 0x1b46464097814e 0x143c04b81230183 0x161a04bc0a30a16 0xf7425482eb00e6) (w 0x5c01182ed005a 0x8e411d8099003e 0xee411a8219042e 0x3410d812b03d6)) (q (w 0x143c00d8041012e 0x32c053843d0a16 0x52403a40178146 0xc17589ab023a) (w 0x6e0ea80030772 0x8e0a581410d25 0x47400d811f10aa 0x120c240819b03aa)))) (q (q (q (w 0x30944bd858708f2 0x3406580a7087a 0xb400b80a30b9a 0x201a00dc50f0a16) (w 0x1e1c00b801b107a 0x6e285800d002e 0x66c285823f0019 0x200dc0170036)) (q (w 0x4e405e83eb06be 0x3041d281e718f6 0x1cc439c806d04ee 0xb6285850f045a) (w 0x20c63d81390095 0x1b413b80c1010a 0xb4285850f0e62 0x1ca4395802d8e6e))) (q (q (w 0x6c0cd82d7047e 0x32c051806b002e 0x1ca43c381c08083 0x1040b6872b005a) (w 0x28c065850b0a1e 0x6c16b801700d6 0x308200dc50b0e6a 0x75c403816d049e)) (q (w 0x2904204402d8a16 0xb439d874109be 0x1db2016c50f0336 0x79417f8729047a) (w 0x16cc3cc8b990b5e 0x66c3cf87970eba 0x142c287802d0efa 0x106006816c805b))))) (q (q (q (q (w 0x94c3948b850ebd 0x18ec016819b0482 0x5c00d83c50c1a 0x29c28780a300d6) (w 0x4c33b40178196 0x14544158bb507ce 0x22943238649070a 0x1cac44886f91282)) (q (w 0x33f4093812912a6 0x1cb41d284dd09b6 0x4e1d289c309ae 0x6e6ad88c31ae5) (w 0x1bf43a288910ec9 0x90400687290036 0x4c216860b04c6 0x10f428587390e62))) (q (q (w 0x142c0cd87350a1e 0x4e00b83c50c42 0x10f400985c713e5 0x29c1b44013802e) (w 0x36cc505401b99be 0x644193805d0226 0x94c07c872902da 0x29c21e87f30482)) (q (w 0x6c2858011002e 0x4e009801b0336 0x120c00d87f30335 0x4c3068601078a) (w 0xcf416a87048027 0x1741a08c210e7e 0x5b46c0401b8022 0x4400d8729047e)))) (q (q (q (w 0x1ce46b9872c8037 0x282c13b402d8e62 0xb4394823f0322 0x6c17b86750b5a) (w 0x142c2878017087a 0x223c19381950022 0x11e4580401b814e 0x5c00d879b005b)) (q (w 0x3544487896e8037 0x143c19786d68097 0x2eda035c0110a16 0x1cc439a8739120e) (w 0x1ac40c407380f6 0x5c21e801b0336 0x1f0c57f401b8026 0x1cfa035c7990f3a))) (q (q (w 0x31fc39f4075914a 0x229c39a40838e6e 0x32c39f850b0e76 0x4c00d83c50c42) (w 0x4e2878731002e 0x209a00dccfd05c5 0x4c13b800d1762 0x2ef204bc50b002e)) (q (w 0x32c28780971352 0x1d40414097802e 0x32c04b80998e76 0x276204bc3c50c1a) (w 0x1f140d440a3898e 0x247205ec77f0f46 0x1cbc37c811385aa 0x1cd461080bd0e76))))))) (q (q (q (q (q (q (w 0x66c447873f0022 0x143c05189810b82 0x3f467740bd8a16 0x8441d8819b0012) (w 0x16fc33a85a30586 0x25c66f80bd12d6 0x4c05180cb087a 0x12a04bc50f002e)) (q (w 0x25c3cd85a9005a 0x4e00b843d0026 0x18843cd84790ca5 0xdc0c7402d802e) (w 0x38c13b811d0236 0x142c33988cb0642 0x84c00b80a7087a 0x2482025c4830026))) (q (q (w 0x25e17a813100b6 0xac08c808d031d 0x7dc00481af0062 0x84c05382c1012e) (w 0x17f424084830026 0x25e285800d0096 0x1cc405ecb990e71 0x19d417685ad03b6)) (q (w 0x5c21e80970642 0x4c285800d05e6 0x25e02585fd0a1e 0x5c04b893f02f1) (w 0x12c2fe80130426 0x1bfc48e8772812f 0x4ce3b6876f0eee 0x17141a9838f11e9)))) (q (q (q (w 0x12940d44141832a 0x1cd439f86f90e76 0x167c39a41498e62 0xc8433a81410292) (w 0x1cec165891c8283 0x1cdc395873f0df2 0x7544da414b8e6a 0xd1c0be823d039e)) (q (w 0xc8441880090282 0x142c04b832704ee 0x143c00b80a7087a 0x120c01680130426) (w 0x12e02585fd0902 0xd342e781fd0da5 0x28ea04bc00306ee 0xc5c11f81d5031e))) (q (q (w 0x50600686990642 0x56e30587fb0025 0x3dc0ad81cf0281 0x12c00b80a70a16) (w 0xc8413b41418026 0xe74056827682f3 0x28c2df825d06a6 0x19d405383270a1e)) (q (w 0x4ca056c43d002e 0x346c0af81338686 0xd4c4d083db04ba 0x83405686a1073a) (w 0x32c01680a70a16 0x2b621e80170cea 0x2b40a5c2510295 0x32c01681950a16))))) (q (q (q (q (w 0x3fc00c801f090e 0x4c10989010282 0x5c0bc804b03ae 0x4ca00cc1410026) (w 0x90411f820d02da 0x50400c801f905e 0x4c02589010a16 0x7a00cc0cb005a)) (q (w 0xb400989010a16 0x1bea00fc04b0196 0x1d52056c707118e 0x69c22e40ff90f6) (w 0x83405680ff0e6e 0x5e40a580ad8e6a 0x10f4285801f0e52 0x18343058263002e))) (q (q (w 0xb400989010c02 0x1ed200fc04b0196 0x176c3a987731136 0x57c11f806b0dca) (w 0x90404b87fb1356 0x65421e86750b5a 0x20bc06589010c1a 0x1224285801f001a)) (q (w 0x12c30586010032 0x143c00b8013005a 0xe2c00e837680d7 0x7c03583210582) (w 0x12c30080190912 0x143c00b80cb014e 0x8fc59540198026 0xb0418b847f03aa)))) (q (q (q (w 0x11e430080a70642 0x142c00b80130032 0x142c1908277001a 0x1b1a00ec013002e) (w 0x56a00fc13114d6 0x234595404b88f2 0x12c01881af0056 0xb0423e847f0a16)) (q (w 0xbc40fb80a70c02 0x6423c8901003e 0x4c00e80cb0426 0x12a42e2807280d7) (w 0x12c01881af0056 0x142c11e806b1432 0x19d400c847d08fe 0xbcc21e8017003a))) (q (q (w 0x173a025c50f0026 0x12c265834d0482 0x29c285850f05e6 0x640ca802d0026) (w 0x10f400b801d0cea 0xac03d82288097 0x173c36981db128e 0x1ae0e78729032a)) (q (w 0xe6403582510159 0x3439484cb069a 0x183400e86750096 0x182c300890104c6) (w 0x6423c847f08fa 0x32c053843d0a16 0xb4009850f002e 0x4c59f819a8027)))))) (q (q (q (q (q (w 0x572009c43d002e 0x70200bc0e10322 0x8ec11c873515ee 0x142c287822f046e) (w 0x4c2fd89c10336 0x1b426a4019887a 0x12d400b401d874a 0x18c1da83510ca6)) (q (w 0x3042a08d61003e 0x143c11b82390432 0xa0c143819b0a16 0x10f400985fb1382) (w 0x7e00c82f10246 0xf3c34f824d002d 0x129c25885c30b12 0x142c3298651149a))) (q (q (w 0x11fc23e802a805b 0x924329809b0086 0x18c1da8009069a 0x142c00682f10a1e) (w 0xac6cf86f68057 0x66c2a081c3005a 0x3400c8283050e 0x4c2fd801f0a16)) (q (w 0x746714019887a 0x150c287850b0e62 0x270417881230032 0x21cc21e80130bf6) (w 0xc4c18e8b5a8033 0x10f42fd89c10032 0xbb200cc0130336 0x66c00c821710e6)))) (q (q (q (w 0x14c12485b68033 0x143c398850b0e6a 0x8dc020401d8336 0x66c00e850b0492) (w 0x760cd843d1036 0x7e6a8821f12dd 0xae0cd843d167d 0x1142016c3a50b29)) (q (w 0x7400c819b0056 0x1cda015c50b001a 0x313a020c72b1b72 0x574144801708c6) (w 0x86410b80a5167a 0x1ca45c280410a82 0x66c21e850f059e 0xac0c880190026))) (q (q (w 0x250a00bc50b003a 0x1cb439786f9058a 0x10639a872b0e82 0x1cbc37c816f1001) (w 0x5c39a873100da 0x142c00e802b0a1e 0x1cfc25288a0802f 0x17e439a872f0df2)) (q (w 0x5c00f8043841a 0x66c21e850b0056 0x79462d4017803a 0x12e3968ce30057) (w 0xcbc13b40538e62 0x18e21e821b0cea 0x1932035cd3b0e59 0x18c28580738bf2))))) (q (q (q (q (w 0x6400e842a80c7 0x142c00682390a16 0x640cd801d00c6 0x2a242fd82b8811b) (w 0x5c03180f9011a 0x10f40cd8019003a 0x12a46b740178026 0x76253849e8033)) (q (w 0xd0a031c23f002d 0x23ec52e408d80ea 0x76310896f003a 0x1cd448380b51b7a) (w 0x2bdc00b843d0a1e 0x10f400e40978a16 0x18c04b401d802e 0xadc0eb84ce812f))) (q (q (w 0x1fdc5f740a5835a 0x29e2858af70e7e 0x2bdc05387c70a49 0x1cbc287850b0166) (w 0x25c4478735014a 0x142c0318013002e 0x2d2031c0170482 0x29600680978bf2)) (q (w 0x29a42fd88a30c99 0x342fc854118ee 0xbdc1e8872e814f 0x29c04b85b90cea) (w 0x142c0068013087a 0x18c05240a780c6 0x296053801d0a16 0x19b2053c1d70bcd)))) (q (q (q (w 0x18c00685f90b02 0x2941f98c810a16 0x17e433640ad802e 0x29c2dd80ad01a6) (w 0x5c05283f31902 0x2962858063001a 0x143c04b89070e69 0x746de40978a16)) (q (w 0x18c00685f9012e 0x1cfa04bc0a50a16 0x1cdc39d86f90226 0x4c2a0801d0e6a) (w 0x25c02e80a5001a 0x7603187290a16 0x74285850f0ee9 0x18c00685f9014a))) (q (q (w 0x28242a1401d8a16 0x17600b8013003a 0x121c031c1d70ac1 0x150c00b81b500ba) (w 0x12a02ec013003a 0x7400985430a6e 0x1952025c50f0e62 0x25e2bd84a108fa)) (q (w 0x1ca404b80430081 0x5c21e850b0096 0x174009801d0a86 0x136c25187d88083) (w 0x6a417d82f909ba 0x1cb439f8da50a46 0x72439a89070e76 0x2bda025c72f0e62)))))))) (q (q (q (q (q (q (q (w 0x25c02580a5847e 0x142c2878041001a 0x4c00e8543002e 0x142c052404180ba) (w 0x2960c7887e8097 0x47c08e8023031d 0x158465a848708fa 0x142c0eb81d5047e)) (q (w 0x150c00b81b10082 0x152a011c013003a 0x1cd410687cd0686 0x75c65a866d0ba6) (w 0x12c0d8804100ba 0x4c00b801d0a86 0x25c287850b0046 0x4c00e8543002e))) (q (q (w 0x1be416283428047 0x17e4020c72f0e56 0x174011800d0a16 0x17ec43540238a16) (w 0x25e19089cd0097 0x25c03682531bbd 0x65421e873504ee 0x8c120800d0bf2)) (q (w 0x142c00b801d0026 0x10f40a780428027 0x8c120850b001a 0x4c039805d002e) (w 0x8c120850b001a 0x4e2878731002e 0x7646583170095 0x8e0098251002d)))) (q (q (q (w 0x5c285823d0019 0xcac13b40438026 0xd1c0af81488097 0x142c287804b1aa2) (w 0x10c0118013087a 0x241c10e80b48097 0x10c011850f0e6a 0x142c00b804b0026)) (q (w 0x10f445b87408027 0x18a43a040178026 0x3200bc013002e 0x143c036866d029a) (w 0x5c32b8bd50a16 0xa7c1a3815f0c4a 0x129435b40238026 0x1b433686f91402))) (q (q (w 0x10e32b873f0e62 0x57c025c48b1279 0x2a1c23c88af068e 0x142c5ea80170086) (w 0x178a021c0130a1e 0x279402ec27d0622 0x10c00b8013183e 0x21bc25440178046)) (q (w 0x5c494806a8047 0xa7442640438a16 0x2cc4339860500d7 0x1eda039c013087a) (w 0x1cc3c4885f1482 0x24a45ea850f0086 0x142c0068247002e 0x10c314864c8087))))) (q (q (q (q (w 0x142c00b89290026 0x17341dc80228087 0x28740fc811b022e 0xa8431482091236) (w 0x4c0cc843d0a1e 0x8e285800d048e 0x1814221806b12fd 0x10c13e802300d7)) (q (w 0xa7408e40238026 0x11e4241844312fe 0x10e009827d0c0a 0x25e23c84830239) (w 0x22bc056c6730c99 0x5c4948013087a 0xa7405640b38a16 0x4c21e80b3012e))) (q (q (w 0x10c28580171252 0xff414587688087 0x217c29188f30466 0x2bc021860d0c52) (w 0x4c28782470046 0x3400b892917aa 0x11fc09040238a16 0x120c08f4043822e)) (q (w 0xa8414c860508f2 0x1b82021c0130086 0xffc61686e30d12 0x143c04bc7310a46) (w 0x217c00b892917aa 0x9f403540ad8a16 0x63c0098073015a 0x1ae00b850b0046)))) (q (q (q (w 0x1408d84b3007d 0x65c104897f143a 0x25c14f82a10536 0x10c035862910be) (w 0x24a45ea80130a1e 0x5c2858023031e 0x1ae510872c8047 0x8c13b40738e82)) (q (w 0x25e3148bfa8047 0x1932056c0b102ad 0xa5c13f80ad02be 0x25c00b827d0532) (w 0x2be21e80130046 0x2ce546842d09a5 0x19b400681f91919 0xbbc17681230166))) (q (q (w 0x1cbc03680730632 0x25c00b850b0a1e 0x2bc21e80130046 0x1c469e80428167) (w 0x22bc302815d0c56 0x36c57b815f015e 0x142c00b80b30bf2 0x213421e80130046)) (q (w 0x2cc0af85f901b6 0x4c28580170046 0x5b460f8b948027 0x8e4f48534802f) (w 0x15142fb82630269 0x3252021c5e90a6e 0x26443c140af9206 0x30601e8a3a8167)))))) (q (q (q (q (q (w 0x32e22c87bf15c1 0x2e32069c23d15ed 0x15946b640ff8c4a 0x1be416a873e8227) (w 0x2e4a09acc6d0267 0x6820a0c71305fa 0x190c23b8553086e 0x14a0a4cdd506b6)) (q (w 0x52e2f487370a7a 0x53618b832102c1 0x29f20a7c33d0e5d 0x56e39582c50a16) (w 0x23320b7c3f50e79 0x5f639c817989d2 0x1ccc1fc849d1ba9 0x90c2138160831b))) (q (q (w 0x6860cb8d268323 0x1be4131827502b5 0x349c12185f90e5e 0x1d0427d88b282b7) (w 0x14120d7c5ad1116 0x70620c80710a1a 0x6bc0ed8b9917a1 0x349c2fc815b05da)) (q (w 0x64439c82470486 0x67416282ac82b7 0x98c13a8c9b0e56 0x4b417680090e5e) (w 0x2c9450d82431a4e 0xb5c111815b0fd6 0x5820adc1910df2 0x1cea0adc15b0486)))) (q (q (q (w 0x1cbc3a0830902fa 0x34dc43e417d8486 0x9f439e85f30323 0xbb448d853704c6) (w 0x88c0be87eb18ae 0xa6436c417d85ae 0x1fac176891b1382 0x2e620d7c2d70446)) (q (w 0x1b640ed88b50b5a 0x2d14150891b0c66 0x6bc39c8a470d62 0x349c11c824702fa) (w 0x5e20bec50d0e62 0x1cec18d874105ee 0x5e61238d270e72 0x1cfc55089b90e79))) (q (q (w 0x2c2c0918d3709d2 0xa7c18d874102f2 0x349c0be82f7052e 0x56c12187131252) (w 0x2abc66841798342 0x91c69382ed0012 0x88c3f58a1b168e 0x146439a417d85ae)) (q (w 0xcec26088d1119a 0x45c07282af00ea 0x1cac004802f182e 0x57c131827504f6) (w 0x1cda0d7c0db0e5e 0x1cc42cb885312d2 0x70e39c85471732 0x34c439984371aa5))))) (q (q (q (q (w 0x53c28784d3060e 0x1cfc653806d114a 0x14dc1d48b430a1a 0x2e6439885970b32) (w 0xa3c39c82430e5e 0x5f43a0888b0e76 0x2c0bc81a1162e 0x48c09680090386)) (q (w 0x6bc17682ef03b6 0x1d04121873b1116 0x2c5c50c817d0e72 0x91c0ad81790342) (w 0x1d4324400b9a4e 0x45c306848b01ea 0x2d1439f82a30242 0x45c07282ae829f))) (q (q (w 0x98c13a872b00ea 0x4b4004814f02fb 0x2c5c5a280db1432 0x53c0be8cec829f) (w 0x53e06d8b17168a 0x2408b80251935 0xb5c11187eb168e 0x90c12380a9029e)) (q (w 0x349c06d8b171432 0x56c0d081790016 0x63437c400b82be 0x1364682873a8153) (w 0x2c6c38988170e82 0x32c32a414f8e5e 0x5841a040cb8ae6 0x4439783090982)))) (q (q (q (w 0x205c3a08b1b0e26 0x1cbc1848c9682f3 0x13640bc87130022 0x5e640b87411636) (w 0x4439783091541 0x1cfc3a0871302fb 0x335c13c8be0831b 0xa0c09a84448343)) (q (w 0x1cb44cd8d1d017e 0x1ca43318b4b0c1a 0x1c4c39783090342 0x338c0a7836d0e82) (w 0x2c6c0bc818d0e7a 0x4d600884d9102e 0x1c4c39783090679 0x4440b8b1b0e82))) (q (q (w 0x18346574135826a 0x53c19e80750cc6 0x1d0426c83390612 0x4d458d8713102e) (w 0xc441b2414f99c6 0x6a0bcc24b0336 0x1cb41818cfd1a8a 0x1d0426c825102f2)) (q (w 0x338c58d8713102e 0x53e0a7872f06da 0x1434398816918f5 0x53c39d8a950c1a) (w 0x1d0426c8ce306da 0x2ab443e414f902e 0x1ce44458a950c1a 0x1cec0a7873d09b2))))))) (q (q (q (q (q (q (w 0x24220b4c8170e82 0x31cc2f8417999fa 0x10a44c389cf0a6e 0x2a845fb82f70b5a) (w 0x1cb426c873f10fa 0x1d04286873d138a 0x2c6c389814f102e 0xf84268416982d2)) (q (w 0x195421a84770aca 0x2544293873307f2 0xbdc184872f0a16 0x1cf4286873109b2) (w 0x4d40a788170e82 0x194a0c6cb1b0e26 0x634331860d0a4e 0x205c3a0873b02d2))) (q (q (w 0x136442c416989b2 0x5a40a780cb0e7e 0x220a0c6c8170e82 0x1d416586f9030e) (w 0x2f3a0d7c73f0e56 0xd1c0c386f91806 0x63417b83090e5e 0x5a4065873f10fa)) (q (w 0x4d4395814f0e7a 0x2c6c38988170e82 0x2fdc2d6858a8197 0x1ca420a8db8826b) (w 0x1cdc26c8245026a 0x1cfc40b87410196 0x1cba09ac72b0e7a 0x1cea0a7c713184e)))) (q (q (q (w 0xb2c0a781350106 0x1d0458d84d90df2 0x205c43e873f0196 0x1cba041c72b0e7a) (w 0x2a8417b830912a2 0x1d0426c80830e7a 0x205c39f8b1b0e26 0x1d0426c873f02fa)) (q (w 0x1cf458d8713102e 0x205c2958a6c8107 0x1342041c5270106 0x10d463d86651396) (w 0x1364285850d0e66 0xc2406585450e7a 0x2c6c38980830e5e 0x26da041c8170e82))) (q (q (w 0x14dc2a741358a86 0x5a62b28b4f029f 0x4d43c5850d0b46 0x1cdc1a883d70796) (w 0x32c28587330106 0x53e2b2814e826b 0x14343278b4f0f4a 0x20c39b813511b2)) (q (w 0x4d6065850b0e66 0x5f6184899f0e5d 0x63630686250cc6 0x4d20e1c5370819) (w 0x1c4c3a084d9031a 0x4d604188171636 0xc0c00d8b73161d 0xe7c3948b270e5a))))) (q (q (q (q (w 0xf9436e87390102 0xfcc21086bd170e 0x9f40be418d8e26 0x2c3c33286050e5a) (w 0x162c1a985ad08a6 0x2d3c0c687131046 0x4d439880350e66 0x1d0406587370106)) (q (w 0x5f626c8b1b102e 0x5f20c6c5430f49 0x27ac396417d8a1a 0xd4c4748d56838b) (w 0x32c09a817d08be 0x15a434a830a826b 0x1ccc44980490a7e 0x1cac2f48731006a))) (q (q (w 0x1434184872f0022 0xc0c396875b0e52 0x2a5433183530e72 0x1c4c26c860d08be) (w 0x1cec06587371636 0x20c09a88170e82 0x5f621e8082806b 0x155439f85371719)) (q (w 0x79e0d381e5909e 0x71468e80bf1a41 0x2c6c38981e70e56 0x1d0439d80cb0e6e) (w 0x20c01a8135102e 0x1d6c05f8352838b 0x2f6a05fc9eb0e5a 0x1b741fb83a70172)))) (q (q (q (w 0x112c5b583e907d6 0x1d6c3f3835300f6 0x135402888e08173 0x6c5c98b0f0416) (w 0x2e4396830319fa 0x7940ce81a30356 0x71439480bf0e56 0x1ccc2868731169e)) (q (w 0x2c6c38984d902fa 0x1d0439d80cb0e6e 0xd40418135102e 0xd404180cb031a) (w 0x12f465c85348037 0x153c0e18738806b 0x1cc45a785650d7a 0xfcc39b850d0caa))) (q (q (w 0x2b44085847680a3 0x150c5b74083886a 0x236456885bf0e7a 0x2e6399848b096e) (w 0x254205fc0a90e7d 0x30440b40cb864a 0x13cc27d8197122e 0x226c3d7410b89ee)) (q (w 0x1dda09ac7710ea2 0xd0c3b9876f18fe 0x1dbc569877682fb 0x1b8c3b484010ee6) (w 0x3040cd418d8ee6 0x1ac40ef82ec8183 0x25fa0d1c31b04fa 0x28ec090885501b2)))))) (q (q (q (q (q (w 0x8fc6658b24838b 0x77c12c8a3a83bf 0x31ec51b89090246 0x28ea0efc73d086a) (w 0x2b344bf41e58332 0x47c18d827d03cf 0x14340ef81e50182 0x14a427984fb09b2)) (q (w 0x142c39985270a56 0x18146ca40c18036 0xa8442a80d9088a 0x49439981211476) (w 0x142c38980c10e5a 0x14ac27984fb09b2 0x329417640c18a4e 0x2d9439641df85e2))) (q (q (w 0x7120f2c72f0e26 0x7160908a3b053a 0xbf409f80d50241 0x1cbc0e2872d024a) (w 0x14ac27984d90e26 0x13ec06087810a4e 0x1cbc42e872c8183 0xe400d40d58e26)) (q (w 0x7160f286dc827f 0x205c06084fb0072 0x13ec09f878083cb 0x10ec08188d4827f) (w 0x66418d897f10aa 0x327c5ce87b083db 0x149c46a86550206 0x7c418f84610736)))) (q (q (q (w 0xcc00381ed0336 0x142c27984f70a56 0x79400d84fb007a 0x216c04641ed8182) (w 0x149c0f680090caa 0xcc1cd813f03ca 0xce39780c10036 0x42c046c8f10335)) (q (w 0x142c28680330196 0x26ec39e40338a56 0x33f40bc82e109a6 0xbdc33588e70e5a) (w 0x142c39984d9068e 0x14ac27b84f309f6 0x49445f872c8183 0x10d463d89090246))) (q (q (w 0x1ccc389819b0e7a 0x13ec26c850b0a1a 0xb54379873e8217 0x49637c872f0686) (w 0xcc06081610216 0x310c39f410b89f6 0xcc0b08124827f 0x1cda092c4fb0182)) (q (w 0x14344ee40a98152 0x183414989b682f3 0x5e439c83a50c92 0x127416a80d5063e) (w 0x1ccc27d816109e6 0xcc37c87310a16 0x5e628680c10e5e 0x66c0bc882d0e7d))))) (q (q (q (q (w 0x42e0858527024a 0xcc06081610081 0x7e4242404189f6 0x79c17682bd03b6) (w 0xc6c27d804104ea 0x2b1439940418216 0x1d245cc8750824b 0x83410082af0b5a)) (q (w 0xbc40ed8ad904c6 0xc6c562812319da 0x4920bcc73307f2 0x9d467681258246) (w 0x149c285850d02f2 0x10408580330182 0x104314809c8083 0x106085850b0636))) (q (q (w 0x42e085852715b1 0x1cbc39f82d501a9 0x10408581610df2 0xce27d80330182) (w 0x17c2020c4c114ad 0x2f7440440c18a6e 0x42e210880881ab 0x1ca434288670e71)) (q (w 0x33f4019824713ea 0x1cbc389872d05fa 0x9bc39e4179838a 0x524115814b010a) (w 0x19f4072819d0d2a 0x1d416982b9056e 0xcf4148883f0e7e 0x58413181e303ba)))) (q (q (q (w 0x1ccc1a082e105c6 0x33f428687310a16 0x714389872d05fa 0x18a469340858e5e) (w 0xe9426b842d0c0a 0x281c693414999c6 0x1cec39f895d0a6e 0x2b64198414b8e6e)) (q (w 0x354400f896f0172 0x1ccc0a48b4f0296 0x5e40e2850d0e62 0xbf467e82e104c6) (w 0x1ca439787130e5a 0x5262858033010a 0x211c0b080891acd 0x16ac2a280430682))) (q (q (w 0x22e426b872b073e 0x52439e8ac5086a 0xb8c04281db0e52 0xbf467e87330a1a) (w 0x71439787130e5a 0x1b240cd40438a16 0x21601980cb1036 0x4404283f90781)) (q (w 0x9ac2858733086a 0x21429b830e810b 0x1cb439e850b0e66 0x11da042c0110e56) (w 0x142c399843507f2 0x7544078a3a8293 0x206c29a819b049e 0x5242ba81870196))))))))) (q (q (q (q (q (q (q (q (w 0x2d3c39e80110066 0x142c3998043010a 0x32c051414b8a1a 0x151456281490296) (w 0x143439e8085169e 0x10c008850b0e66 0x267a042c72d19fa 0x1ca2065c0330d0a)) (q (w 0x1cfc2b3823d0092 0x14b440d819b11be 0x1cac28587310e66 0x1cec28680330022) (w 0x262c30687d28293 0x122c26089170e7e 0x1cdc01981870a6a 0x52e065873b06da))) (q (q (w 0x1cc4399848b1ba9 0x5240a583f90a1a 0x441b687370196 0x20b405f41798a16) (w 0x142c0a4814b02f2 0x1cdc28687310022 0x22ea05fc0cb06da 0x2a242d6819b047a)) (q (w 0x1ce41a2872d0cde 0x52647480a68197 0x238427386af001d 0x7a40f08c8d0326) (w 0x72417082e304ca 0x1ccc17b83290336 0x44395850b0e5a 0x14343988739074a)))) (q (q (q (w 0x35cc394414b8e7e 0x1cb42868731047a 0xcc33a85ad0e72 0x18840a586751552) (w 0x2fc39c83a50196 0x1cb467e8085068a 0xcc28687130e62 0xcc40c40438086)) (q (w 0x31140d88d2e810b 0x236441640bf8a82 0x17c4542853a8197 0x1afc278844f0922) (w 0xe9c33b867f0d72 0x10d426b84d30742 0x17da0a5c0e901ce 0x2a140bcc53b1192))) (q (q (w 0x5e20e2c843086a 0xe8426883bf06b6 0x21c34086bf038a 0x144c32b814b0252) (w 0x143439880430272 0x3a407380e5086a 0x52e28587330df2 0x35cc0bcc9250e51)) (q (w 0x7161df83c706aa 0x714278844f0d65 0x14e433b87370d72 0x2b142a382dd0252) (w 0x52c2c783a51386 0x10c09c85130cae 0x1cf421a850d0e62 0x1be407480e701ca))))) (q (q (q (q (w 0x293a0a5c50b0e66 0x29c431683530a8e 0x2b640cd8a891bd6 0x122c1aa8b4f0d8a) (w 0x32c456784770e7e 0x1be439e84350296 0x1ccc019850d0e56 0x23720a5c0430a16)) (q (w 0x18340e2c73f05aa 0x7120eaca89003e 0x11da0e2c60d0c42 0x1ee4216892f169e) (w 0x142c28689b70c02 0x1ce41d285950a6e 0x19bc2d6850d0e62 0x15c439f41dd8066))) (q (q (w 0x262c1b680cb169e 0x1fca0eec50d03ba 0x66c0e281dd01ca 0x1be4008872f03aa) (w 0x25c28587330e56 0x52e01980430296 0x10c019832f1031 0x1be446e873e838b)) (q (w 0xeec1a541d5910e 0x18742bb86cf134a 0xd541bf844d0ac2 0x150c216847708e6) (w 0x75430683c50c0a 0xac41318265033a 0xa9432b8887055e 0xf120eac8cf0bd2)))) (q (q (q (w 0xa940ea8621060a 0x25bc2df80ca83ab 0x26144a740cb8066 0x2a45e841dd8b72) (w 0xa940ea80cb0e7e 0xcc04b81c50336 0x1ccc0a580430462 0x66c0ea836d0a16)) (q (w 0xcc04b8231038a 0x142c399814b0086 0x32e25782ae8153 0x1ccc0a588cf110e) (w 0x10c11880a90a16 0x7563508534838b 0x1cf20f1c2c50e19 0x52c285873316e2))) (q (q (w 0x78a0f2c60d0152 0x122c065876b159e 0x71411881e50ca6 0x1ccc0a588cf0152) (w 0x2a639680430a16 0x462065c0431282 0x32411080771916 0x2b40ab815d000e)) (q (w 0x18dc456835101ba 0x282c03880d48193 0x2a40bd803302ba 0x264c2b0414b8086) (w 0x8ac30b819d0e86 0x5642458dd906ea 0xd341e983db0a6a 0x18340bd850b0b9e)))))) (q (q (q (q (q (w 0x5762868b850446 0x5742e288e90f95 0x5ec33986270cea 0x57602180330152) (w 0xdd41ed8dd902b1 0x14d42b085cf097e 0x6c435081d70482 0x142c286815d0e52)) (q (w 0x19d402180a902f6 0x108c5ae415d8066 0x142c286815d0a82 0x5ec50580d717a6) (w 0x19cc31380430152 0x4440ea415d8066 0x4446bd41c599de 0x4462868b850152))) (q (q (w 0xfcc47484fd135d 0x1ca45c281110a6a 0x14342a18b5d038a 0x189c50580d717a6) (w 0x142c042819b02ba 0x5ec33a86730192 0x44601980430152 0x11ec03b80570b55)) (q (w 0x125a0e2c1f502b2 0x5620eac2b7033a 0x40c0018dd900ee 0xd4c01e81d5023e) (w 0x16fc0e285fb122e 0x189c28681110b72 0x66c0ae8a0b01ae 0x19d433980c9010a)))) (q (q (q (w 0xcc02180a902f6 0x2cf41b5403d8a16 0xf4c1ed80b702b2 0x66c01e803701aa) (w 0x19cc0648627010a 0x2a40bd80330cea 0x2b942b0403d8086 0x2dc2a181d7039e)) (q (w 0xd441e983db136e 0x42c2e74077869a 0x142c286866900ee 0x10c197817b0066) (w 0xf7203bc0a9006e 0x1c40e080b700be 0x1dc4c280d517ba 0xdc021817b0066))) (q (q (w 0x24ec04c40778152 0x2dc02f823f013e 0x106405f860d07ba 0x25344c585bf00e2) (w 0x10c0bd80330a1a 0x26605480370196 0x26406a89170865 0x5ec019803700ee)) (q (w 0x1de021832f0152 0x1cfc39d856d0db9 0x22942b289148133 0xcf466083550102) (w 0x10041d283e507ce 0x1cfc39d86dd19c6 0x32c5e880990e5e 0x3260408608817f))))) (q (q (q (q (w 0x32e5db8b870d95 0x14d405385c5122d 0x10c054817b0066 0xe9406483e68223) (w 0x32639886dd0e72 0x4441f9841703ba 0x14340cd8077017e 0x10c01e832f05ee)) (q (w 0x28c30680c080ef 0x1cf406484351146 0x1ccc03b80330a1a 0x2b0c054810b0a16) (w 0x442051c0770066 0xcbc0cd80a307e6 0x351a051c043007a 0xd8448681b5036e))) (q (q (w 0x15d429a850b0866 0x10c054817b0066 0xdc4078360817f 0x1122060c50d072a) (w 0x37408c8465019a 0x3245ee80988193 0x2fc2a2840d0cd2 0x14342ba85350182)) (q (w 0x10c054817b0066 0x1dc0518bd1007a 0x3140aa40998a16 0x11d205fc28d019e) (w 0x21e2060c551135a 0x7845b880ef0c22 0x1cac09381291732 0x1cf439f8ac50e72)))) (q (q (q (w 0x30407282b90e5a 0xf6c29a848b017e 0x26942d6834d07a6 0xcc2868637116a) (w 0x2f4402180a902f6 0x72428587330146 0x1de03b80990a8e 0x109404cc0370241)) (q (w 0xd4425c80dd0a6a 0xcc2868077069e 0x28c02180a902f6 0x10c01e832f0336) (w 0x19cc319814a807b 0xcc0cc832d01b6 0xd4a03bc0430152 0x14d433a83d3006a))) (q (q (w 0x10c054817b0982 0xf401986730c5a 0x19a4329403580ee 0x14d44b080508147) (w 0x1304051819b0982 0x5ec0198077007a 0x10c01a832f0152 0x1baa01ac50b0e66)) (q (w 0xf61ad80b31712 0x10e3d98b890de1 0x11dc15585530e6d 0xf402184350bea) (w 0xa04399841f0dbe 0x2f44306856503a6 0x258453986530caa 0xcc01a850b0a1a))))))) (q (q (q (q (q (q (w 0x14d40bf8cc0807b 0x16145e88ac90087 0x19d432a85650b02 0x66c329862d0642) (w 0x1de019803514ce 0x116a051ca5d1589 0x18b433483531822 0x2d3c041833e8153)) (q (w 0xbdc37c873d0e5e 0x1ccc1fc80a90cea 0x15ec2c281d30502 0xd4019850b0a1a) (w 0x2d3c3f7408382c2 0x1952059c73d0153 0x66c01e86530106 0xcc01a8a67105a))) (q (q (w 0x265c2a1403d80ee 0x18845b78cf5148a 0x154203bc0350a16 0x74c140873307f2) (w 0x2d3c05c40838af6 0x2e6285850d0e66 0x259c46c85bf0a8d 0x20c25e850d0172)) (q (w 0x122c26084b700ee 0x32fa05cc50b006a 0x12f44b380bf8a6e 0x31624584c10106) (w 0x98c17385a51975 0x185407283f90572 0x2e433a80c50a8a 0x143404186510c1a)))) (q (q (q (w 0x122c01a80330a16 0x2f4425b80770982 0x299c0cd8c53007a 0x1b7201ec0350066) (w 0x15841aa873b021e 0x151403d81b103ae 0x1de11f82f3190a 0xbdc041c14d1b01)) (q (w 0x27a05cc05b05e2 0x16fc40480b9186a 0xfac1f9839f0b4e 0x26c03d803307d2) (w 0x143401a8bd100ee 0x15944a58808818b 0x16fc0da85610172 0x22642d385450b5a))) (q (q (w 0xd5461a809f00be 0x1dc019809b018a 0x17e286803517a2 0x10cc2eb8a2d1179) (w 0x20240c283f30242 0x227425c83510066 0x29fc15b83610e3a 0x14342b2857d03b2)) (q (w 0x6d4285803d006a 0x19cc0af8d9c8137 0xd3c1c486370a6a 0xcc286837511ee) (w 0x328c00440b98a16 0xd40da85610136 0x2dc297839c8137 0xd040c6403b8076))))) (q (q (q (q (w 0x107401d40c58f02 0x37c29784648077 0x176a064c8091a36 0xd84064c0c907e6) (w 0x19a40eb80c50076 0x112417882f70642 0x16b4003889500b2 0x16944b58b390b56)) (q (w 0x1dc05c809b0a8a 0x142c01e850d17a2 0xcc01a819b00be 0x18c01387f280bf) (w 0xc59c85450366 0x17e0cd805f0a1a 0x18e0028a6b1429 0x15f401d86f50ac1))) (q (q (w 0x1e046c0409b8a1a 0x26c1b080c9018b 0x15142d685bf0cd2 0x15402d88950d56) (w 0xbdc2248a150262 0x322419080630172 0x66c03b872900be 0xd42858bd10066)) (q (w 0x346a02ac03d0a1a 0x19a4232852d0a5e 0xd441da80790b4e 0xd419080330a1a) (w 0x2a8c2be803a80f3 0x31403c88b506c2 0x1dc01980c301a2 0xc8417b803d17a2)))) (q (q (q (w 0x1c59c8545006a 0x67c39e403b8a1a 0x14dc01d82f504c6 0x1540038b39013e) (w 0x322419080630172 0x66c03b805f0e66 0x143401a8bd10066 0xee39d850b007a)) (q (w 0xec00883171911 0x222201dc0350066 0x1cda02ac50b0a1a 0x1e63d3805f870e) (w 0x1cec02a805f0e7d 0x16b42ce8637069e 0xcc0cd86750ce6 0x1d202ac03d0076))) (q (q (w 0x674397833d056e 0x15417b82e7044e 0x2f440cd80770e52 0x76c2868035007a) (w 0x62430b40558076 0x15418b83470e52 0x66c03b803b03b6 0xee5e880350a1a)) (q (w 0x67461d82b700f1 0x1674394873b044e 0x16b417681db03f2 0x65c4598b310636) (w 0xf401a80330076 0x246c0ed80bc8077 0x19d43398acb0b5a 0x58404c878080ab)))))) (q (q (q (q (q (w 0x1de17b8d8102be 0x2f7420c84631349 0x57c01980770a6a 0xd41908d9d0f02) (w 0xbd402d809e80ef 0xae40ed823f00c6 0xf6c07280bd016e 0x245c25f80c10b5a)) (q (w 0x1dc245852d13ee 0x57c0b08781006e 0x66c2a387331b3a 0xd402a83210636) (w 0xf45e8803b0066 0x1b9a02dc50d0a16 0x75c08b896701ca 0x21540628547006e))) (q (q (w 0x173c1a683510992 0x66c245852f13ee 0x15417b83210636 0x2f4401d8033006a) (w 0x98c286850b007a 0x57c6c0405b80b6 0x118c04c808280c7 0x14d45ee8419134a)) (q (w 0x66c02d80c500c6 0x15417b831b0642 0xf401d8bd1006a 0x48c05140558066) (w 0xd341a88b3119da 0xc5c39985cb1596 0xec02a8011137e 0xf401a80330a1a)))) (q (q (q (w 0x494177403b8a16 0x15628580350a1a 0x2e643c68d7d0f59 0x1dec6be878480b7) (w 0x21b44978cba80c7 0x2cc4031805b03b6 0x143402a8263066a 0x19d42d68547006a)) (q (w 0xec01986730c1a 0x42c3c040558a16 0x1cbc1a0805b82c2 0xc5c031c32105ee) (w 0xec561803500aa 0x19d202ac03d0066 0x15463385b900c6 0xd4019803b1586))) (q (q (w 0x16c6d9403b807a 0xcc01a83170642 0x15601a83170e5e 0x1541a885c50291) (w 0x15601a831b0336 0x1cfc32486b500e9 0x2f7429a848b1832 0xf46d9815f0f02)) (q (w 0xc6c0cd83210076 0xd4402a8035062e 0x1cbc019866f0c1a 0x338a02dc035062e) (w 0x26dc29b8543005a 0x16c2d685bf0cd2 0x2f4401d850b06a2 0x16e5a788c4805b))))) (q (q (q (q (w 0x20da031c73b0e7e 0x5843c0880907e6 0xcc19085ad1b66 0xb402a8035062e) (w 0x58406a878080ab 0xec02a89851b66 0xd418b8321005a 0xd418b872f0066)) (q (w 0x742af8bbc805b 0x75c128823d039e 0x66c127803d0a1a 0xec01686730c52) (w 0x2ef200ec033006a 0x742c78c6719c6 0x66c01e850d049e 0xec01686730c52))) (q (q (w 0x1cea00ec033006a 0x15639f8ce300be 0x15202fc2830e2d 0x19d42d6858f0b72) (w 0xcc01e803b005a 0xbb42fd86d280ab 0xabc23584d680ef 0x229439583a50c92)) (q (w 0x2f4439c87330e7e 0x48c17682630a16 0xb4339860d05e2 0xf400e80550066) (w 0x16b405e401d806a 0x154019867517a2 0x76016801d03b6 0xb400e838100bd)))) (q (q (q (w 0x21200ec0350076 0x7601a801d063e 0x2c2a016c0871a55 0x11b415840338ff6) (w 0xc4459b40358c96 0x20b446c88968077 0x134201ec621161a 0xa740ac40558f2a)) (q (w 0x1e6008872e80bf 0x227a041c0110bf1 0x4457b4085812a 0x1bac63886ec8133) (w 0x27e33387368137 0x5ac36e40a38e66 0x1cf4131809e8173 0x6fc3998a911332))) (q (q (w 0x2f637482bb0372 0x2f605e80250501 0x4fa060c1bf0501 0x143404c8079001a) (w 0x2f8439d40c3817a 0x316413a86dd0a0e 0x3943818ca71332 0x2e9a062c00311fa)) (q (w 0x368c0f580c501ea 0x26405e80c30372 0x1c0c4ca40bd8a1a 0x21415d80e5001a) (w 0x6fc1b88ba50a1a 0x30e0df8281017a 0x9d45d78d8712e5 0x329c2a289991956)))))))) (q (q (q (q (w 0x34061813f0502 0x143404c80bd010a 0x20c48c408580f2 0x143439f80790df2) (w 0x32b2041c50d001a 0x20c0dc823f0472 0x37ac34f4083810a 0x2ebc18f8679076e)) (q (w 0x1f8c12683f11ac6 0x23e2a2808f0006 0x27d46b1862d17d1 0x10446558275011e) (w 0x214653828112b2 0x20c06080830dd2 0x2140dc8280810b 0xc66940838106))) (q (q (w 0x34fc0668404810b 0x2c0a047c2831202 0x24c68540998766 0x18340c840bd8006) (w 0x30e0cb88d68183 0x315a062c4e50d51 0x2fb439d40c9834a 0x14ec2f840cf8e82)) (q (w 0x19fc48586bf0c26 0x34fa06ac3a7074a 0x78439240df84f2 0x138c21789c28217) (w 0x3260fc80c8821f 0x66a088c2cb0561 0x73c2b041258d0a 0x1274450414983ae)))) (q (q (q (w 0x4ec550414b85aa 0xbfc64b413b827a 0x53629c8912827b 0x17d20aac1bb0501) (w 0x9ac55088b9099a 0x1374415415d8c1e 0x9244ef416b89b6 0x50c0c54185849e)) (q (w 0xec3148bc48317 0x91411e82370336 0x2c6439a418d862e 0x57c00e86dd0e76) (w 0x8f4121819b1782 0x7ac36a4191848a 0x636008818d0322 0x6460ca8a77137d))) (w 0x26fc26c89710e69 0x57c0c1824b0436 0xc1c01d1566 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2139948428184489377798),(5,102816082436129),(6,15033811097),(7,396364601266618375),(8,1581239),(9,1990871),(10,98531217830747915955060808),(11,1008912431550955553),(12,64987289796530653948436616),(13,15101305032),(14,2072801),(15,1139547611231649965),(17,584378731273543599210492444832),(21,481939041500487727),(22,4206317070397554778118),(25,73450914353572713774268550),(26,36573843357962068124164134),(29,1094480824873951402),(30,9335174031209743958220),(32,1121528813870391449),(33,594279229051876139154117820495),(34,9298280512273448853643),(36,3837386685927263756335),(37,119305401016352),(39,123151208546336),(40,75264340170165080884387927),(41,8966158064598945382447),(42,76171182131347190669082706),(45,8486430081957669650519),(46,9003105588795135139996),(47,66497598520821549844570252),(49,9150666050928168943703),(51,9335174030111171772494),(53,102262970523680),(54,16913268829),(57,138550947880992),(58,136352328237113),(59,74055672627475034540564650),(60,1499200),(65,963884132261617799),(66,8634008573885799587975),(67,222655064268806),(70,7896134311185879466137),(71,1094498968627798199),(75,1139544311152943261),(76,1062978718568669323),(77,70730646598311287212883984),(78,73753441109525380510212277),(79,1053968764360122418),(81,1053968771004129330),(82,4543735174600477716932271952494728),(83,132506990543017),(84,1035941171711107094),(86,66497856892333821558685842),(87,824258249356419210),(88,66497856892333821424468114),(89,1089997567485992982),(90,138553498140704),(92,83572547919905),(93,4464580493531110973495),(94,8486434621845811880075),(95,133056142426228),(96,1135030811424104563),(97,131954281717904),(98,1837537373685710920),(100,9298240006267967332527),(101,1094422543576195086),(103,1135039054674198608),(105,1008902535140999201),(106,2535585957496128462483372611092486),(111,8966135550998654394514),(127,136905506963637),(128,9187573055923462873261),(133,2535600817310994151401200980156456),(135,563008783132565583),(136,544965794031935510),(137,128104312660038),(138,824254950485975175),(146,9335137998014611030184),(149,842269349196906635),(151,16174669840),(153,136349642924089),(154,9150639008438073245728),(155,8633913992245639692430),(157,4612231017206433161243),(158,9187451394952520015931),(159,136349642924064),(160,85766269526066),(163,66800826086393288456257672),(164,15503769769),(165,76472675203001115532853273),(166,4612203994514123972687),(167,128108339191878),(169,56826413324833400558870668),(170,1121523313359118511),(173,842269347787448353),(174,4612231017208245346359),(176,105563586494497),(177,85772108308513),(178,85771571175457),(179,123158255870139),(180,8597218691071341289559),(181,213311766110280),(182,123155504037921),(183,6936818041062914310258),(188,1040455772025577518),(190,74962256289195864613126176),(193,1139516821147590809),(194,106113610784913),(197,8265136729060617158800),(198,139101174456495),(200,626470203545015986825740001424),(201,222104838832168),(208,1094507216105824431),(209,76473561196239930770546869),(210,1058470169796796589),(212,508960090113040416),(215,9150670551777742864441),(225,1062978718703140963),(229,35364179619045444489150503),(232,126455515504777),(239,846779545692635279),(255,544751652661722347974299893793),(257,8633913992245169733770),(259,139104933027954),(262,1116998272919207993),(266,73148682903179255057121453),(274,11476983855),(278,463901001343385614),(301,1117015859064471577),(302,131954281660560),(303,115461405974642),(312,34456378341592113233592338),(313,15704121419),(320,136901748514982),(339,7969817691493806317718),(356,1098993770350174322),(365,4612194984015327518779),(370,517946396431958042),(372,292766964819165209),(377,8670987641421523443881),(390,9335174029561348759733),(391,517967839056322615),(394,8634004071385952239708),(401,465519862336850895076083253388),(410,1139531664017686696),(418,1139544311153041589),(433,1121528812863389868),(435,7674777890850203615367),(437,102264984453263),(439,1135035756072149085),(441,138551350485024),(444,69520909405732027682111622),(454,127008761258150),(456,8855446081008154804368),(478,53331481591834),(479,51132592922694),(492,136904768757913),(497,1035876298645954582),(506,8965964399368870273158),(508,117659959230487),(513,62128917159968),(514,133603213631638),(518,1062978719844016334),(519,1089975026156232870),(521,127556637737062),(522,1085491219280551951),(536,8670987641421523427466),(540,69521130482871455388450832),(541,842273747646120104),(544,15571026040),(547,75264598474125007253766312),(555,139104932790386),(563,8965964399369407144070),(587,9150666050928706699302),(629,37782510950181813489213480),(630,127005875183751),(631,563003285104230429),(638,8634112172063478898702),(639,8670987631525918793884),(640,1121515066753458342),(641,1094477526070321287),(644,138553297805468),(653,8486339991271142645818),(655,8965964399368870363290),(709,9150670557827942711496),(712,9039746863817274048646),(713,8854874052375343210513),(720,1135040712263213136),(727,563013732679901244),(730,563009333223759931),(737,1058458625931321514),(745,9335146978822566682758),(752,106114953052320),(757,837732756368056358),(764,123158188458017),(771,73450582465323217091780786),(780,4612194984014454939695),(781,1135039063196975183),(792,1121531011081502901),(806,138551351525408),(813,102816619585650),(819,1053905541636218930),(828,128654538793098),(829,216055242899462),(831,222652312666118),(832,224851335921670),(833,224853617901608),(835,102816619348082),(836,53330676506653),(838,3318049),(839,3350817),(842,3187043),(843,3187015),(845,806210858115325990),(846,1135043453593067613),(849,195168951697480),(851,222656742391880),(852,224306009833544),(855,1824024375511933004),(856,9335147007963584495797),(861,136904701575369),(862,481941790816600143),(864,85768417058875),(868,15503999145),(874,9335142475223409205418),(897,1117015867252736089),(903,134702456807590),(908,842272097640358027),(915,138548934877277),(931,1121528813870252205),(933,9150593984536427307062),(960,105563586428961),(968,16644243545),(976,76171182126845784897667151),(978,134156727894237),(980,517970587835555862),(981,85771571437601),(992,9298239956231530414112),(996,133046813253654),(997,8302025739450220544153),(1000,1135043459431538720),(1001,544999334170386520),(1002,8301958157414907936913),(1003,131951059804241),(1006,1117024664621293736),(1007,9150666051479267770566),(1008,128656485195914),(1009,116562259992721),(1011,1058448728514674830),(1012,100617059246215),(1013,129204092354606),(1014,824256596061913175),(1017,12282306710),(1018,544988887064903712),(1020,4464621025927287545888),(1021,1094477525801844870),(1022,68723839295544),(1023,1094498968627798197),(1025,139104596893867),(1026,1139543212648366288),(1027,136904768675993),(1029,1139543212648317130),(1031,1080981022584717456),(1032,103914385932352),(1033,102814874558598),(1034,9298028310144358809756),(1038,136354474958935),(1039,136905573982361),(1040,1121529912374952103),(1044,106114953109672),(1049,1062978718233223343),(1052,1139547611231748312),(1053,1085494517078286505),(1054,15637840044),(1056,103916131229862),(1058,1044962120432017583),(1059,1040432130981970062),(1060,1135009371148263485),(1061,68723839074333),(1064,128650578813027),(1065,133056611278947),(1069,102816619372691),(1071,138553498763357),(1072,129206173802669),(1073,1135039063399211180),(1074,76473561196225635710099634),(1075,481918149437284378),(1076,106115422855328),(1078,8929070911221921120426),(1080,138546049278032),(1081,12080996520),(1083,3099395317538511470598),(1086,138555109056627),(1088,50780788071051228687237254),(1090,1116961434782851122),(1093,131957099831405),(1094,1139543212648243404),(1096,544999333096251417),(1097,3800470679781707800623),(1098,129207784136843),(1099,9187577550176570228888),(1101,66524816007200),(1104,76472675203001665288863776),(1109,517967838720778295),(1112,932341341542989970),(1113,139104060407989),(1116,517946946456313882),(1124,12282150963),(1126,563012083009683516),(1128,68727060914256),(1129,7084252354570109820987),(1130,8154379702874804502676),(1132,136904298930380),(1133,106114617417881),(1135,16711876777),(1137,1135043461982617789),(1138,1035941169899167766),(1140,132506252378321),(1141,1094477526070509718),(1142,1094477526070542490),(1143,869297544030929050),(1144,963883582908375193),(1148,133605831188693),(1151,1135043461982658740),(1153,100617461899411),(1154,563016481593032760),(1155,131955220553809),(1156,63228093325338),(1157,3099408829990284967942),(1160,76171514199766513923891408),(1161,563012083009732687),(1163,123709622419609),(1164,66524815818777),(1165,134702725243050),(1168,96218677321870),(1170,1040455772025577647),(1171,8966176069101917806726),(1172,123158188490785),(1173,61057026490673648194666635),(1174,74962255690162136645107729),(1180,76171182131347189864710316),(1182,68725987016736),(1183,106115422724249),(1184,139101174210713),(1186,824257699600760999),(1192,123708011675801),(1193,139104395559032),(1194,136353803935833),(1197,307045703955184262902547415072),(1199,14161469587),(1200,136904701575337),(1202,1121529913046130869),(1204,1040455772629491847),(1206,136904768757969),(1208,1080943081916432416),(1209,76171514204273412018700455),(1210,134698563764284),(1211,1121529911972389045),(1213,9298276039463033012434),(1214,123709622329532),(1219,121509860958346),(1220,8670811988391068262553),(1222,8560329705974331482318),(1223,4169428084752130891850),(1225,128101225758808),(1228,12282380423),(1230,132504104632492),(1231,16174817460),(1235,66497229585940075653529739),(1236,139101174210705),(1240,26297235985448724523532298),(1243,1099011914909532372),(1246,9187577554025263325362),(1248,1139544860908806312),(1249,58830046773327),(1251,117657945514073),(1252,15905726544),(1256,544999332492271641),(1257,26297235985448174767718406),(1258,3210111814629904146450),(1259,134697892724818),(1265,16711876725),(1267,544757697290793403921059741836),(1269,133599051866141),(1270,508960090381549647),(1271,139103053611165),(1276,66528037437481),(1291,1117015867454570701),(1292,846779546028187787),(1293,1058449279075721355),(1295,563016478237351977),(1296,68723839295520),(1297,15772475506),(1298,463919145969926223),(1299,138542827659296),(1300,37783396483980339681173564),(1301,76171182131347189529133243),(1302,134702188167317),(1303,1058470171071561771),(1304,563012082808250445),(1305,9298244509318174605513),(1308,133603213631654),(1310,9334894773395344654475),(1311,127558851780647),(1313,8560329705972183711912),(1315,1139544862251368636),(1317,1085496717980852429),(1318,136903762043084),(1320,544997684231733304),(1321,8560329705974532849870),(1322,136903761952921),(1323,136905372786904),(1324,136905372664009),(1327,562985691509096480),(1330,1139544860908806325),(1331,1139547609687875765),(1332,126456119574702),(1333,10470252679),(1335,1103514962096447634),(1337,136905372663977),(1339,1080994214375129232),(1343,1040434330542112918),(1344,75264192524144450668519590),(1346,517970587902730319),(1347,136905506881717),(1348,139104597278893),(1349,1094478076094898330),(1350,1121529911972421813),(1351,1058470171138973835),(1352,8966153550553756844200),(1353,1139547611231813862),(1354,563013732679901276),(1355,134702859387048),(1359,134702725243034),(1363,123160135016604),(1368,121510599155912),(1369,139101174456480),(1370,309521281802277595749064212552),(1372,900812295659192457),(1373,9298276040561604960416),(1374,1094477525197996179),(1378,1089999766509248538),(1379,1121523315976560841),(1383,63227824889878),(1384,63227824889926),(1388,139104932790453),(1389,1139547609687883957),(1393,121502545149984),(1400,76171477315285562806427817),(1401,136355549880537),(1403,123158188392481),(1411,106114550341785),(1413,1058448728716075162),(1416,1040445325121503367),(1417,136349643120727),(1419,103916399558813),(1420,76471679376073006422163473),(1421,123709890822301),(1422,292766414929133593),(1423,102816485294234),(1424,133605831155925),(1425,1139547610761617589),(1427,8892389104352958570671),(1430,119311374639250),(1431,8486322025257252274310),(1432,139102986346675),(1437,1094478076094660755),(1438,8117414157133615882380),(1440,79170139185167),(1446,96218677100583),(1447,126457662332999),(1449,133602945179798),(1451,124258908258418),(1452,123154966519841),(1454,8966135548799832473746),(1455,8929066404873044705419),(1456,127005875363990),(1460,1135039063399309484),(1461,4169428079254035374094),(1464,522480784532529207),(1466,517946396499173414),(1467,842273747645841542),(1469,127008760782983),(1473,1121528814205796553),(1474,113259361722383),(1475,463918595744325646),(1476,62129386938385),(1477,16912228445),(1480,72544035606954758604668942),(1482,123155772473377),(1484,59380809195562),(1488,102816283992218),(1489,8523413693231168536710),(1491,842273747377684630),(1493,8486524694388450672815),(1494,6862977020473640075402),(1495,1139539913509134509),(1496,1139539913509036205),(1497,102815948423322),(1498,58829241442374),(1499,58829241442318),(1500,98967791927441),(1503,4169428079254035619857),(1504,106115422920864),(1507,106115422748817),(1508,8670987641421523443850),(1509,1058470170803527855),(1510,9297807593624872656977),(1512,1843278),(1513,123709286932626),(1514,1761376),(1515,1089973376687399081),(1518,123709286916241),(1519,132503232176296),(1520,16174710959),(1521,1837521980254511180),(1522,102816283992234),(1523,1085496717980590253),(1524,1121530463741853863),(1528,53330676473881),(1531,563016481593196636),(1532,134155586912370),(1534,1121515618388508818),(1535,16174653456),(1536,1117024664621359272),(1538,1103511113872875695),(1539,9187573052624927580329),(1540,1139514067401810000),(1545,900812294585450633),(1546,127008761045161),(1547,7969808679346547925128),(1549,1139545409590984885),(1550,1008925627905581208),(1551,106115020071065),(1556,517972787999858726),(1557,932356183070220359),(1560,1094477526070583465),(1562,12282093703),(1564,9187577558970112794774),(1565,9150666051479267508390),(1572,99517816004722),(1574,1121523862846480534),(1578,117655462412310),(1582,9298244509318241714317),(1583,9298276030114096889970),(1584,56825306493165181198278796),(1585,7084391982655930638369),(1586,62871558931738411075223692),(1588,8301904130713262031001),(1590,118209782366361),(1592,517972787932618802),(1594,544983388365709337),(1597,128656685629522),(1598,136905574064289),(1600,1139543212648169641),(1601,102816485367922),(1602,1058448728514699406),(1603,133605830647955),(1606,128656685629466),(1608,134154512908402),(1611,1121515062860415036),(1612,6899906535768945041562),(1616,846779546565165170),(1619,133603213631623),(1620,842273747176325270),(1621,842273747176317063),(1623,136905574195431),(1624,544998782669103126),(1629,1089999768120098866),(1630,133048692392023),(1635,131957032878159),(1636,63227757674522),(1637,139100906021032),(1640,1135039063265132714),(1643,127005875388591),(1645,69823804974949733793865862),(1648,1116946040076558368),(1649,16309346410),(1650,15503081578),(1652,1135044011537260713),(1653,2535600817008984088945030200721448),(1656,846779546028318867),(1657,139104932995265),(1658,139104933011688),(1660,1139544861982597307),(1662,10469466139),(1667,1139544311555645621),(1672,134702725259445),(1673,9186996510498763456534),(1678,1099011913835569335),(1683,12081029265),(1684,837770148085809267),(1686,846779546430816403),(1689,8670816494188309397638),(1690,70729798237268071574225031),(1691,136905574064281),(1695,1094498968627724434),(1700,136904768585881),(1701,1121528812057993369),(1702,8302025743848803926161),(1706,132506184786065),(1712,15772237997),(1715,100615582834826),(1724,9298023757610289201184),(1726,63779392643122),(1727,138544975380512),(1730,1094477526070435995),(1733,936862535503691847),(1742,12886450208),(1746,1116992767508578336),(1748,846779546565230738),(1750,134702188298408),(1751,1116978476005122080),(1753,12684107808),(1757,136343804370976),(1758,136352328237088),(1765,100617260572810),(1767,9150404794861318774800),(1770,463919145969901590),(1772,12483518599),(1777,9297978721614015414304),(1781,139101979648157),(1788,8966135550998654369945)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2088326 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x92c124818b0321 0x23bc559801d031a 0x1cd20c1c183041e 0x195424585330a42) (w 0x60c0cd81d709b2 0x62e18b834702be 0x62444b41918c5e 0x62c0cb834714ee)) (q (w 0xc5c0c88cf9031a 0x164c37c418b99e6 0x7439a41918dba 0xc5c1a3815f0322) (w 0x66c127873319e6 0x62e0c1818b14ce 0x646314827d10c9 0xfe4127819b0f92))) (q (q (w 0x1ccc0c581890e06 0x31520c4c1830022 0x64439e818b0e06 0x441fc8183133a) (w 0x1f5c2924183803a 0x1c0c0c4815f0e6a 0xd1c0c1818b003a 0x2c1c1a34183862e)) (q (w 0x60e18b818d0306 0x10b429b85ef16ad 0x62e21684728313 0x17c20c6ca4d15b1) (w 0xe942ca89c30cb2 0x67e55e873c8323 0x111a0d8c0130e79 0x13a464b41b78e8e)))) (q (q (q (w 0x1cbc00e87410612 0x24a40b084c10e26 0x15ac1fd85dc8383 0x1d0427483091452) (w 0x1cec398873f003a 0x24a428687130e5e 0x156454841c18382 0x1d4123808f1472)) (q (w 0x27ac19e85e70e5a 0x108433285ad014e 0x1d0418484e90a16 0x24a40e08713003a) (w 0x130464b40a78f02 0x1d042748309014e 0x24a40b08713003a 0x212c3a040a78e5e))) (q (q (w 0x1cbc05381c18e26 0x172401e41c5803a 0x66c66589c10ce2 0x56c0b640138026) (w 0x7560c2816c82b7 0x766289815f02c6 0x77666b82791a4d 0x78600680910a21)) (q (w 0x1ce20f1c62317b9 0x741f9873b10e2 0x179432a41e58842 0x143440781e78a5a) (w 0x1d043fe872c83d3 0x156409b41ed8e5e 0x8d20f8c36b16ba 0xfd42fd81bd16f6))))) (q (q (q (q (w 0x5645e981f105da 0x85c6b081c5167a 0x30c13088730c72 0x14c4294801d04ba) (w 0xf541e481d70b12 0x5662868393084a 0x5644a888f1152d 0x23a4285850d1a6e)) (q (w 0x5664b681d703d2 0x335c31c85fb1249 0x13b412e80c306ea 0x16240ac80111a6e) (w 0x23a44b681d70726 0x7a4285801d0a1a 0x16b42eb873a82b3 0x142c28680bf081a))) (q (q (w 0x1594306842107e6 0x5642968d370caa 0x34da05fc15903ca 0x2fe05f815903c6) (w 0x56618e83130389 0x1de28681f300ee 0x38619980e10159 0x222a0f1c5ad0819)) (q (w 0x16b43a08cbd0386 0x74286873b0bae 0x183432a856507e6 0x1ccc0f3852d0ca6) (w 0x237c2f041c38a16 0x194c0e186250a62 0x85c4f341e58a5a 0x14a40cd81e98432)))) (q (q (q (w 0x188c31280bf0a62 0x7940e2852d0ca6 0x218c02840bf8386 0x2fc2bd801d032a) (w 0x1ccc0f3852d0caa 0x168402d40518a16 0xfcc286873b0e7e 0x26dc47485370e66)) (q (w 0x142c028801d0c76 0x1cbc00e8072817f 0xe54609811a8387 0x7960cb8c1701b6) (w 0x70c39781e78172 0x714298852d017e 0x1ce40f18660817f 0x17c446882ff0a6e))) (q (q (w 0x1cbc3a0872d0e76 0xfcc286843510fa 0x14439e801d0e66 0x2fe05f88e90a16) (w 0x1cec02d891319c5 0x14dc0f1c73f0e82 0x1ccc28689b703e3 0x2aec4748bd10a16)) (q (w 0x742988051017e 0x1cb45b8872a83eb 0x7d439e887d03ef 0x1ccc02880bf0022) (w 0x5e205fc01d0a16 0x2ed439b841506aa 0x103439c8853176e 0x1cbc17f86610b5a)))))) (q (q (q (q (q (w 0x32f439585370022 0xfcc2f4887d16e2 0x14428687310e82 0x79c5104179803a) (w 0x14b4008872f17c2 0x1d044f587130a62 0x1cf406584150e52 0x1ccc1f9872d02f2)) (q (w 0x2fc40787310a16 0x1ff20f3c01d0a1a 0x79c122872f00ea 0x1cf406584150e52) (w 0x203c39983f302f2 0x1cc400e8741017e 0x142c028872d0a1a 0x46455c82bc817f))) (q (q (w 0x218410a40cb854e 0x2d3c1f241798332 0x13a400041e799c6 0x3324268807f00fa) (w 0x10d42fa826d07ce 0x14340f3873d10fa 0x1d0402882d707e6 0x1cda000c58f003a)) (q (w 0x76c4c68415045a 0x16ac49c85df0e52 0x32f429b840d1796 0x143439e817910fa) (w 0x74028850b0e66 0x7c45e5407d8e56 0x2e1c5c28729164e 0xe7c03e8ce30e6e)))) (q (q (q (w 0xfcc286858f0002 0x1442858733017e 0x6395801d0dba 0x244c2b285371319) (w 0x142c286873b019e 0x1f600e874107e6 0x158c2b2819d0069 0x142c399850d131a)) (q (w 0x6f41fa403586aa 0x17940e28561162e 0x91441d80350a8e 0x2e14394807d035e) (w 0x2ed439b835507ce 0x439c82730d7a 0xfcc286873f0e56 0x1442858733017e))) (q (q (w 0x23b2000c50d0e62 0x3c40048813134e 0x23a406e80cb01ea 0x14c429685290836) (w 0x2fc1418011038a 0x2f4c68e40358002 0x101454580f111c6 0xd44078d85003a)) (q (w 0x2fc028850d038a 0xd0a01ac0010022 0x4439781330172 0x216c6d98da880fb) (w 0x17d413180110e5e 0x1cf42858733086a 0x1c6466d80b280ff 0xae46e581e501ca))))) (q (q (q (q (w 0x14c4296850d1332 0x17d41318cbd0a6e 0x1fc0b28733086a 0xd400e873d10fa) (w 0x2fc028850b00fa 0x600080110e5e 0xdd407287df0165 0x98c20e89990572)) (q (w 0x32f429b8741110a 0x1084028873d10fa 0x1ccc00e850d0002 0x33ac2ed40358a16) (w 0x27e401a872b04ce 0xfcc39e887d110a 0x1cec39987410e7e 0x42108bdd0896))) (q (q (w 0xd600e850b00a2 0x14342d6840d1115 0x743a080010842 0xd40f185370bb6) (w 0x142c28687330e76 0x2f4402883f3003a 0x17c2000c0010842 0x197a01ac4350c1e)) (q (w 0xf9a028c4e50b62 0x224495407d93aa 0x2ce2a080fe80ff 0x2c8c0c185bf0319) (w 0x9e439e40bf861a 0x33e312873c8197 0x1cf207fc6290e79 0x1fec39e41658a82)))) (q (q (q (w 0x6362f4854682f3 0x1cf20d7c5fb0e79 0xa1439e41e3850e 0x79e410873c83cb) (w 0x1cf20f8c5e90a89 0x23ac39e41f592f6 0x8064bb873c83fb 0x1cf2104c8f90e79)) (q (w 0x2a1c39e420b936e 0x84e590873c8423 0x25ca10ac5e916bd 0x2cec39e421d8bd2) (w 0x886653873c843f 0x1cf2114ca390e79 0x17a4674422d95e2 0x8c667a873c845f))) (q (q (w 0x1cf2119ca8d0e79 0x341c39e424996ba 0x9664b2873c849b 0x1cf212ecd3f0e79) (w 0x37e439e4265980e 0x9be358873c84cf 0x2f5a13ac5e9081d 0x321c39e42778bd2)) (q (w 0x9f6233873c84f3 0x1cf213fc51f0e79 0x2a4c39e428393d6 0xa1e476873c850b) (w 0x1cf2144c5e910d9 0x20e439e428b924e 0xa3e3ff873c851b 0x1cf204ec09d0e79))))))) (q (q (q (q (q (q (w 0x17a456242918c0e 0xa763d2873c8527 0x32ea080c1010e79 0x140c39e42a38bd2) (w 0xaae2f486d4854f 0x1cf200fc01f0e79 0x14c39e41a38346 0xad62e9873c80a7)) (q (w 0x1cf2160c3450e79 0x17439e4097812e 0xb0e618873c80bb 0x1cf201ec03d0e79) (w 0x37c39e403b8076 0xce019873c81bf 0x1cf2167c5e914dd 0x68439e408f811e))) (q (q (w 0x6de0db873c8343 0x1cf2169cb530e79 0x71439e40a7814e 0x4e009873c838b) (w 0x1cf20eec1dd0e79 0x1dc39e415982b2 0x2ce059873c80ef 0x306a16ecdcf0dc5)) (q (w 0xbae33a86730b8a 0x1cec39a87d70bb5 0xbe62b38c2885eb 0x37606e81511a99) (w 0x2c6c03880ab0f95 0x37408c40398072 0x842055c071122e 0x98c64840dd8982)))) (q (q (q (w 0x5460b2829c8233 0x28aa17dc42d17f1 0x195452c857903e2 0xc060b280c885fb) (w 0x148420386411569 0x13aa181c5230cbe 0xc0c2ed8383039a 0xd041a184030bb2)) (q (w 0x5e00b8af6839b 0x2942146c5790519 0x58c39a4303892a 0x38c0638b5682c7) (w 0x31e23182a1145a 0x52071c60d0231 0x5ac34b8015886a 0x76c5a682ac8233))) (q (q (w 0x9ac45c82e50676 0xa860758ace82d7 0x1e72156c1f90319 0xab44b442e58d3a) (w 0xa7c40a42ad9622 0x234c3bc4305868e 0x13a448443079092 0x1cfc24a84728613)) (q (w 0x194c39a830b8e66 0x1434596844508aa 0x143c066842d01ca 0x22c3f183f0819b) (w 0x1cd444581cc861b 0x736397873b0e82 0xc1e18388490eb1 0xc4e5c58a950e81))))) (q (q (q (q (w 0xebc02c8c6506a5 0x1663f1808b061a 0x442045c3510889 0x1f41f4411181d6) (w 0x15342b2841280fb 0x31d4325819d06aa 0x44637c82cb0222 0x442186c2cb0e55)) (q (w 0x44631e87331626 0x91405f87d70169 0x56c39a82370336 0x1d0205ac243047a) (w 0x57c3eb80bf09de 0xd1c122819b0486 0x8dc3898167047a 0x1cd439680b511b6))) (q (q (w 0x21f413185f2816b 0x32401d82ed0a6e 0x1d0446887390fd6 0x1cb4188873b0446) (w 0xec00b8b188077 0x1cec3eb819b0dba 0x91411e8243046e 0xee05a87350e5a)) (q (w 0x8ca05ac00b16b1 0x2fe48484d3085a 0x56e091842d09ad 0x9cc0ad82930465) (w 0x56e091850d0e62 0x56c26c8a6700d9 0x66a05fc123017e 0xc041268baf182a)))) (q (q (q (w 0x84c105416782ca 0xc0658d81c4849b 0xd4a188c2790261 0x13e429381f50d76) (w 0xc9626c8c7a862f 0xa7429583050389 0x14342168324860b 0xc5c18243259446)) (q (w 0x8241928b5703c6 0x56443982f0860b 0x2c6c53543178336 0x712193c38d1746) (w 0xca62958b1b068e 0x1c642ae802902f1 0xc9c19485090af2 0x66c0ac850d0362))) (q (q (w 0x149c4b0829d0536 0x2d5c14d8249062e 0x7d42938961053a 0x9261828209064a) (w 0x92400886bb0601 0x824293832503ea 0x18402b8c6083eb 0x18618c8d2c80af)) (q (w 0x204a104c1b10a21 0x32140e342218442 0x96c37c41c78fce 0x14d42c28b1a8493) (w 0x100421c425b8caa 0x242c03e85611722 0x10bc1aa835d06ae 0x2e142398475086e)))))) (q (q (q (q (q (w 0x5b42868bd107f2 0x122c0e781d70e52 0x94446f824f047a 0x1f60d887330022) (w 0xcf205cc0b90e5d 0xccc140872b058a 0x236403889e705ee 0x73c05c81950e5e)) (q (w 0x65c46f84b70a4e 0x71437c801d02be 0x1f603e85f900fa 0x1304006823f01a5) (w 0x8c203ec07d11be 0x8f40e640d383ae 0x34069807d0482 0x122c3e0873482db))) (q (q (w 0x8fc0eb82850caa 0x340b682650482 0x130446f416d80fa 0xaec1fc416d82da) (w 0x2c6c021426581ca 0x432a85650b0a 0x382021c1c517a2 0xfe415c81e5011e)) (q (w 0x6540cb81b101ca 0xf8c070c1c5003a 0x122c109852f0a4e 0x5b42a187330086) (w 0x1582021cbd10362 0x6d62bd81b51502 0x1ccc1278dd50f41 0x73c132801d0086)))) (q (q (q (w 0x195424581b102da 0x186a021cbd103ae 0x2f44021855f0a6e 0x10e0eb81cf003a) (w 0x31740e28d9d13cd 0x149c25b804304a2 0x65c0eb86550a5e 0x400e816d00fa)) (q (w 0x96e000825a8087 0x143412d848b11c9 0x12dc0d780e084b7 0x74c0f386510a4e) (w 0x3941fc82b904ca 0x7140b6819504b6 0x3860d880431446 0x2f440b6ccc70ca9))) (q (q (w 0x384297817f14e6 0x3860d88733038a 0x1cdc39d8b6b0db9 0x9445e881e79682) (w 0x93c399823d0e52 0x6c40218a2301c2 0x3860d8824c8087 0x12a126cde30e99)) (q (w 0x1d04021873500fa 0x1de2025c8df01a6 0x12546bc407d8686 0x34e399889b0eda) (w 0x34c3a6874b1bc5 0xb1c03e40d38e7e 0x12546bc893d049a 0x12c069407d8e66))))) (q (q (q (q (w 0x6c403e40d38362 0x1bbc0b8889a80fb 0x5c63da87730ea6 0x66c64283ef05e5) (w 0x6c41478bcb034a 0xe5c55885c2834b 0x115c401803d0a86 0x81c00f829d0462)) (q (w 0x11c1df8876807b 0x242c1f584d109ae 0x11e21a8499091e 0x9f2118cd2715ed) (w 0x2ec4668424d962e 0x225410a425183de 0x74c14042159792 0x7cc14441d38caa))) (q (q (w 0xe4055425b863a 0x2ae11082868073 0x38e32480e3055d 0xa6014802107e1) (w 0x7a2110c1b1051d 0x66412d41e98332 0x6c60d8826684b7 0xaea0d1c0ff0345)) (q (w 0x212c3894265837e 0x7060e0872e84cf 0x1cfa142cbf70e7d 0x2cb2143c741027a) (w 0xa3e108820112be 0x2a3c049884703e1 0xbdc19f429b83f6 0xabc2f68472858f)))) (q (q (q (w 0xbce16580eb13a2 0x1bc0bf82170645 0x5fc01c80b680df 0xcf427681328073) (w 0x4cc3fe430185fe 0x1e41808740860b 0x2e12180c72d003a 0x1ca40a0822b0072)) (q (w 0x1fa4131819d03a2 0xc1407a89990576 0x400887410e5e 0xc0461a801d0a1a) (w 0x5ec08f40398e5a 0x1fa416781d1038a 0x3d426089990576 0x1400884ed1a6e))) (q (q (w 0x2e451040f58072 0x1594626819b00de 0x1d045a787370aa6 0x142c3998dd9000a) (w 0x440ce81b30072 0x50607a850d003a 0x7c41498a2f05c5 0xc0e2830719fa)) (q (w 0x1ccc00e80110e5a 0x1cb20d9c50d0a16 0x99415d81b30282 0x28840868ace8283) (w 0x1d0437c805303da 0x143400887290e5a 0x3d42858733003a 0x9c2b1853701ca)))))))) (q (q (q (q (q (q (q (w 0x2b3a132c141004a 0x20f451185010916 0x15841328203175a 0x30d428587330006) (w 0x9401380e50072 0x34a402140278282 0x55a132c0390336 0x31f44cc85270532)) (q (w 0x3764420870f0a02 0x2e403940398072 0x6cc01c826500de 0x440a08025004e) (w 0x3d46ec801d000a 0x35f2013c0110e5e 0x6fc15b403990fa 0x98c140803880df))) (q (q (w 0x740df802700de 0x6fc114850b0e66 0x2a43994039804e 0x94114806f81ca) (w 0x143401c80270a16 0x71411280aa80e7 0x1cc013801103fa 0x32ac03982ba81eb)) (q (w 0x98c0514141804e 0x3d42858073057a 0x5fc05b40738072 0x8ac1788b850262) (w 0xc33c82170432 0x88c0138001000a 0x30a439c40a38a1a 0x74401080a2816f)))) (q (q (q (w 0xe41118073033a 0xc0a084310282 0x3d40f880270a1a 0x26c39940218072) (w 0xaf427e82630802 0x8d408a823900f6 0x8ec0f58bd10e76 0x23c01087290372)) (q (w 0xe428580270a86 0xaf4131866680e7 0x1ee0dc87a901ca 0x1ec3c9814d0f19) (w 0x843948bd10e76 0x142c2a1808f0e6e 0x1ee013801d0072 0x90421d806f0579))) (q (q (w 0x23c039807b0372 0x9c285850d0a86 0x1be01087290072 0x2f243f381f1054d) (w 0x8439481b900de 0xc28680270072 0x289430682fa8043 0x13417040278fa6)) (q (w 0x1fc130403985be 0x1b2026c1fb1ac2 0x241a037c4d90cea 0x1ce39883ff17fe) (w 0x29a203dcbf10e55 0x1ec52b86531b5a 0x3439786f90492 0x1b74123825504a6))))) (q (q (q (q (w 0x148c24583ff120e 0x1cd428787310a42 0x1cc291407f8a16 0x142c39a850f00fe) (w 0x85c10d806e80e7 0x66c0e7827480ff 0xa8a04dc321065a 0x242b082631436)) (q (w 0x3f424382b71a52 0x1fcc0e781d701f6 0x142c28782090336 0x2b6c636813e8147) (w 0x4439780a31662 0x1fc04d86730c1a 0x82439a84e10e26 0x1cc03684d90a1e))) (q (q (w 0x267c17a409b8a16 0x201c37c40a39352 0x1cbc1a1807b00ea 0x1c4c0cd81d70146) (w 0x1fc2d6873509c2 0x26c039806d00de 0x2504397407b8a16 0x1cfc448889b0df2)) (q (w 0x19cc306807b15b6 0x1384389806d09b2 0x26c39580730e6a 0xd04408407b8a16) (w 0x1384389807b05ee 0x142c39a807309be 0x122c2b2844080e7 0x1ee0d485dd0ff2)))) (q (q (q (w 0xbaa03fc20f1765 0x2e8204dc32d13de 0x76c64c40a38246 0x3ee26c88a081eb) (w 0x187c1668295067d 0x9ec63182ee81fb 0x456002815f1782 0x35c0a980710031)) (q (w 0x66c4948af7006e 0x57c6788115068e 0x142c0068bd500e6 0xde118800c8033) (w 0x45a06bc15f068e 0x2406d80f7005e 0x35c00b8bc11252 0x64285807302be))) (q (q (w 0x24a45e38b94802f 0x1cc0af80171432 0x1eaa00bc50b001a 0x47a00cc24311b6) (w 0x46a06bc0f7005e 0x122c06b800901e6 0x176c2d6806f13da 0x24a469380db02be)) (q (w 0x2bdc123873b07fa 0x143c00680190e62 0x1be5ea80730a16 0x3e408d848b13d9) (w 0x1364091816b0e56 0x1a404480ad18c2 0x824397806f000e 0x36c00b872d02be)))))) (q (q (q (q (q (w 0x91c39d89291a4e 0x3400c873115ee 0x1cc285850f17aa 0x5e00c800c800f) (w 0x1cb4395815d0e7d 0xc64636881f0e82 0xbdc14b829f065a 0x2f5400380171252)) (q (w 0x142c039850f0412 0x142c5ea8017006e 0x7642fc400780e6 0x142c0398bd5000e) (w 0x31240678c90800f 0x1a628e87348033 0x1f52037c19d0565 0x2a5202fc07100be))) (q (q (w 0x6c29a40718c1a 0xb5403c820c80e7 0x20e04180848113 0x1cca056c2c10335) (w 0x1145bb40d7800e 0x3ce6888652808b 0x144207bc007138d 0x3dc39a40f9800e)) (q (w 0x4f434180c481ef 0x31619f82d1059a 0x7424580f30c99 0x3ce07b80110f22) (w 0x45607b80110385 0x7cc3898b1705d9 0x2e8409182930612 0x74c3a0819b008a)))) (q (q (q (w 0x7424580f3022a 0x35c01087910a1a 0x9ac68940f381ee 0x1e44396872b086a) (w 0x1c079873307f2 0x45e54f8652822b 0x344c1ae826d13a5 0x1cc421a8cc908ee)) (q (w 0x1c399850d0e56 0x2e84117819a8237 0x2a421a8d1304c6 0x45408d8123022e) (w 0x143400e848b0922 0x3cc39983f90f22 0x3ce37c80f7000e 0x6a08acc050ca5))) (q (q (w 0x143408480a90d76 0x122c000815f0a6a 0x3dc00380f30e66 0x312079c6f90f22) (w 0x1cbc0cd82ff040a 0x1d0402180110422 0x1a8a062c72d003a 0x186c16d853d09ca)) (q (w 0x6dc5118ce50e76 0xba208dc7410a92 0x79c394411f85fe 0x66c0c2824b046e) (w 0x47c39782110302 0x1cac14187130236 0x1d04398872d018a 0x143400e80010916))))) (q (q (q (q (w 0x10c06b84910936 0x31607b80f30f22 0x7140cd88131741 0x4401082110cb6) (w 0x139418a413d8086 0x1afc0cd86a702b2 0x14dc29e81db0442 0x3394445861b1732)) (q (w 0x42a481b71446 0x1cc400e87410086 0x98c0c4413f8a1a 0x69c44982b30283) (w 0x8ec11c816c829b 0x8cc0cd814d0e52 0x1cdc5a78477085a 0xfe43958731027e))) (q (q (w 0x126c24880c5027a 0x1c3c8804301ae 0x3cc07b850d0916 0x1ff439740c58df2) (w 0x743a0810d0022 0x53607b80c50e5a 0x135464882d912e9 0x6ac23b890b085a)) (q (w 0x46c1588737169e 0x1cac157826304d2 0x1d04398872d029a 0x14d426c850d003a) (w 0x424245800102be 0x1ccc248849b021a 0x1e440218007018a 0x1cda08dc0f301ee)))) (q (q (q (w 0x4fc148865502d2 0xabc2848263162e 0x46c09e872b0036 0x126c24887910086) (w 0x143400e8109021a 0x14d4003873301e6 0x3dc00080c502be 0x922062c6f90916)) (q (w 0x183c3a0814b09b2 0x1e439f82d50c92 0x1e60038733018a 0x1482079c3f9159d) (w 0xbcc39540f781f6 0x1e439980fb8e7e 0x3ea03cc007018a 0x1e439985f90022))) (q (q (w 0xcfa03cc007018a 0xb5429086490cba 0x3de07b874081f7 0x1cbc06282d501f6) (w 0x3ee39a80110e7e 0x157439485370055 0x17e407d402b908a 0x38c39540fb8022)) (q (w 0xfe4084c473085a 0xc340038733018a 0x1e639f80fb00f2 0x1cfc165818b01c5) (w 0x1cbc099890481c7 0x1cfc39580110e82 0x3ee0628079003a 0x4363b48dd50edd))))))) (q (q (q (q (q (q (w 0x14343a48dd50e9d 0x297c28d8bd08237 0x74062874108ea 0xb1c145413385aa) (w 0xb540e280210266 0x14345118011021a 0x288c062811b018a 0x4448c872e821b)) (q (w 0x3ec39f810d07f2 0x3ee03c80d7000e 0x38c06280d70542 0x31406b80fb01d6) (w 0x32c4083890481c7 0x1ccc00e80c50e82 0x3ae39f8079000e 0xc143f9824d0e59))) (q (q (w 0x1d0447280e50e5e 0x288c0088021014e 0x1c071873301d6 0x31403c801d0a1a) (w 0x143406288e481f7 0x43600383f90e66 0x38c0758a2301f6 0xb5448240e380f2)) (q (w 0x3ae39f87410e5e 0x1c075801101e5 0x31403c80d7003a 0x226044873e81d7) (w 0x10b401582c90e59 0x183423a847306aa 0x1ce432586490aca 0x2394044810901ae)))) (q (q (q (w 0x1cfc075850d0e62 0x31403c80e301ae 0xbdc13e872c8057 0x2261fc833f14be) (w 0x743a083050e5d 0x1a1c396407980f2 0xac07283f900f2 0x1caa015c0eb000e)) (q (w 0xac00880070222 0x2ff2015c6f90e7e 0x8441008c1d12be 0x66a03cc02b000e) (w 0x38e0258007051e 0x33c12c80cb1379 0x1c14740eb8336 0x3ee4a2828081e7))) (q (q (w 0x2f2c1f78c850335 0x4ac0bc8be48213 0x29fc035411183d6 0x7407283f90e82) (w 0x1ccc0628511159e 0x289a035c199000e 0x1c3968511003a 0x66c0518cc88237)) (q (w 0x840da80d5008a 0xfe4074874106ae 0x2b3c00e847101ce 0xac0628511086a) (w 0x1cc400387330a92 0x1ae035811b008b 0x1494568837d0231 0x46639a80a38a42))))) (q (q (q (q (w 0x1cbc03583df0a1a 0x31400385490e66 0x1cdc542873080d7 0x314035811b8e66) (w 0x23246be412b800e 0xd6435386d101fa 0xfe426d84dd15a2 0x2b3c49e852101ca)) (q (w 0x1cdc015863d018a 0x1cd439780070e66 0x1ae035812b0a1a 0x1cb4131815b05dd) (w 0xba408f82af05ee 0x3cc39583f9058a 0x1d0400387330056 0xb1415740fd803a))) (q (q (w 0xbb439583f904c6 0xbfc0ed872d1942 0x222c1a08b9905ee 0x1d0407e819b0202) (w 0x1cbc3988511003a 0x12c0038a2319ca 0x7a07ec02b00d6 0x47e01580c515c6)) (q (w 0x64c13880390cfd 0x22417f8b1d05a2 0x375439680e701d2 0x7140108741049a) (w 0x1cdc3988511003a 0x3f406287330e5e 0x3cc0cd8205054a 0x1ac015804b000e)))) (q (q (q (w 0x1cc41fc8dd48073 0x1c39980c50e6e 0xbdc17487148113 0x13642708adb012e) (w 0x3ce01580c50a42 0xe601c80fd0111 0x1e449e80f30e81 0x47c0cd8735018a)) (q (w 0x1cd4062893d0e82 0xac035804b0a1a 0x1cb201cc0390e5e 0x2364094805f008a) (w 0x139427185351362 0x3324268812309b2 0x1cc4568835701aa 0x400e850d0e82))) (q (q (w 0x58405c80e701d2 0x31421a8acf0bf2 0x1c399815f0056 0x7fa022c0390a92) (w 0x324432982990a4e 0x10b4119825f0032 0x3ac06783f908e6 0x1c39980c50336)) (q (w 0x662fc802b0096 0x17e29a84b703d1 0x17c29386bb1635 0x17e40b080010032) (w 0xac022803902be 0x1162fc80388033 0x46c025824d03d9 0x58401088e5020e)))))) (q (q (q (q (q (w 0x11400e850d021a 0x1c399802b018a 0x2b3a00cc0190072 0x1c1fc8733018a) (w 0x7c05640398022 0x31439a852109b2 0x11601580390096 0x6402280c51afd)) (q (w 0xe400c40458e6a 0x84412f897c8073 0x504037856280bf 0x2f44395861b0a6e) (w 0x10b402f819b0202 0x288c23a847306aa 0xfe400e8733018a 0x10c00c8011000e))) (q (q (w 0xac02280398072 0x44022850d0112 0x7540b140438032 0x10e021815f0032) (w 0x1434044802b0072 0x1be400c80110086 0xae40e80d68033 0xe61ff812f120d)) (q (w 0x3439a8731009e 0x32021c02b0032 0x462022c01916c2 0x152406b804307be) (w 0xe8c268402b8056 0x1cec483807a8087 0x1cd43978a57009f 0x1cc202fc02b0e62)))) (q (q (q (w 0x122c02f40398072 0x6400680390a4a 0x3c416740398e6a 0x1143298cd70502) (w 0x11600c800d0376 0x2c5c18f87271211 0x2c2c176819b0246 0x1ccc11187eb022a)) (q (w 0x33c202fc72d000e 0x28f40cd8009063e 0x194c306831315b2 0x1ce42ae85730e76) (w 0x1cb4156805f031a 0x344c1aa826304d6 0x1c399843508ee 0x21c1de406b92c2))) (q (q (w 0xc3c29d86bf0d4e 0x98c4f18d7c80df 0x15242c7806f00be 0x17e4b080070e66) (w 0x1cb4037c9e316e1 0x45a03cc0070e66 0x1ee0038733017e 0xbdc03688cd0e81)) (q (w 0x66c0f582890556 0x1e452b873b00f6 0x1ac077805f0e72 0x124c4b080450e56) (w 0xf7c051848b091a 0x1c39a87330072 0xac2a48019001a 0x63414d80ae8057))))) (q (q (q (q (w 0x211c11f8c3b10e6 0x24400c81bb048e 0x2dd42b28a3e8073 0x1cac03a80bb061e) (w 0x1c399873f0072 0x2d4396873515ee 0xe600c800d0e5e 0x9d46b380db00ad)) (q (w 0x6ec4238b611a52 0x10c5f140458032 0xafc30f40438a2e 0x1a40ce84df0bd6) (w 0xd541a4837d0ac6 0x14ec0218ad1002a 0x1a0435f86d10d5a 0x344c07780870cf6))) (q (q (w 0x9ac09381290a6e 0x1cac0b5830f16e2 0x1cb401c863d008a 0x10d43978735016a) (w 0x3407c83df0122 0x2bdc49485490032 0x56003802b0e66 0x7bc11a83ef1ac1)) (q (w 0xe609680608057 0x34a2021cd550031 0x18c2022c19b035a 0x66c6a486530afe) (w 0x15e00c8d4b14aa 0x47407284350615 0x66c1cd8aa701b6 0x3204402858b024a)))) (q (q (q (w 0x202c1f6888d00ce 0x292c1ef80070b72 0x7c407c8be701ae 0x17e00c800d002a) (w 0x15c02f87d101f1 0x7c45f380f91496 0x1cd400c800d002a 0x2bc084804480af)) (q (w 0x36f4022ca8f0032 0x7c407c805704a2 0x17e00c800d002a 0x1cac13589e30be9) (w 0x94406b8435008a 0x540f880f900ae 0xdca030c019001a 0x29541d685a30b7e))) (q (q (w 0x7c407c872d00c2 0x17e02f8019002a 0x299427f802f028d 0x246c18d8261038e) (w 0xfbc1f68197163e 0x7e45e581090192 0x15c128804500be 0x7c400c800d01f2)) (q (w 0x44c280402f802a 0x275c32940578caa 0x186245846900bf 0xd0a033c00712a9) (w 0xdbc6be8c290c7e 0x98c0ce82e51af2 0x39415c82bb066a 0x148426c8733159e))))))))) (q (q (q (q (q (q (q (q (w 0x3413b873700ce 0xbc00380150032 0x15c428806080d3 0x15e00387330916) (w 0x1862b28c2906dd 0xaec6268335033a 0x148407284d90572 0x66c0348057159e)) (q (w 0x9dc39b80070e66 0x540178019001a 0x64006823b00af 0x164432940698e6a) (w 0x122c24a873f14e6 0x2b3c00c8ba701e2 0x35c0418ba701ca 0x64006800701f2))) (q (q (w 0x1cd400c800d0476 0xde2034c02f00d2 0x19c32a8a590bca 0x24c59780650916) (w 0xc00c800d002a 0x2b42035c06901f2 0x19403585251856 0x340018093165e)) (q (w 0x5403487330032 0x7da001c0f9000e 0x1c39986530c1a 0x1a4245806700cb) (w 0x14e4455872a80cf 0x1ae017872d026a 0x1b2032c06900c9 0x63c03284c30136)))) (q (q (q (w 0x2406c806b1102 0x148439b80e50336 0x1ccc5678ad108de 0x1c0338241048e) (w 0x34001801500d2 0x1842f340658032 0xa41db83cd1166 0x19469a819b033a)) (q (w 0x1cdc26c83f30482 0xc03385210a4a 0x5400c800d01f2 0x64006823b005e) (w 0x1ec1b140038e6a 0x1ccc24584950e7e 0x22844a94029800e 0x1cac04f806d0552))) (q (q (w 0x2b3c29084d90e5e 0x3411d87330052 0x5400180690032 0xe39a802f000e) (w 0xc398804f0e5d 0x15940ce80b68053 0x122c4aa86551a52 0x54003802f0e6e)) (q (w 0x275a027c0570332 0x1ebc54484350a72 0xbe2030c4d90d3a 0x101c18187d30396) (w 0xf0c39d873909b6 0x35f2032c5210a4a 0x30e415c860d04c6 0x394032806100cf))))) (q (q (q (q (w 0x8140278acf0a42 0x34399873700ae 0x5401780030032 0x1ec07d404f800e) (w 0x2b3c24584950e7e 0x640068ba701ca 0x35f41318da880af 0x216c10e860d063e)) (q (w 0x125439f82810ca6 0x1860cc80190916 0x28c03280670e7d 0x8140308acf01ca) (w 0xf7c02780d700ae 0xc00c800d0052 0xe39a802f002a 0x214439f843500bd))) (q (q (w 0x1ccc39b848b092a 0xa600a802f000e 0x1cac04f82a90685 0x540148acf0e5e) (w 0x1c0018733005e 0x2f9c12840038e6a 0x6400680f9008a 0x1cfa014c01503e2)) (q (w 0x1ccc24584950ca6 0x98c30687ed000e 0x10d463885390be2 0x5401487390e6e) (w 0xa639a80070e66 0xbe001804315ed 0xff41cf89c90b45 0x1cc4017873b131e)))) (q (q (q (w 0x1cdc003873303e2 0x1d4181402f802a 0xeb46c540458e7e 0x12ec52a8ad10fc6) (w 0x454084404f8916 0x114027806f0e5a 0x24411c80430e76 0x3439b8af7005e)) (q (w 0x1cac39981f10032 0x1c00a80030052 0xc3c005872c805f 0x3439b8af70a72) (w 0xa439587330032 0x54001802f0e72 0x34ca001c735000e 0x70417b872d10b6))) (q (q (w 0x1cbc3a083411442 0xc010801d0032 0x1ce421a81908017 0x5639988510e82) (w 0x48c0e080f50e59 0xa4c3a08a21044e 0x6ec394872f0e66 0x1c5d18cdb033a)) (q (w 0x634010850d003a 0x1cda014c0030016 0x2c5e88029002a 0x2e001801d000e) (w 0x1cbc1a1804100e9 0xa600580030032 0x6c29a817b04cd 0x122c023873f14b2)))))) (q (q (q (q (q (w 0x1cc43a080ed01de 0x1cac5a780a90236 0x400c80290e5e 0x1ccc001850d003a) (w 0xbf2014c0070016 0x14d400d898709f2 0xbdc260817b1436 0x1cb41a08dbd0382)) (q (w 0x143400080191442 0x743a0800b0e5e 0x2bcc529400b8006 0x1c4c0bd85350982) (w 0x5426c84e90e6e 0x10d4005818d18f6 0x1ccc0148bd10e82 0x740008019000e))) (q (q (w 0xc22005c0030a1a 0x20411540298276 0x2e8c0ce81bb0e52 0xbe28680070042) (w 0x96c10a81c904ad 0x191c39684990ade 0x1cac03a8b71120a 0x1c4c0b980a1005e)) (q (w 0x1a5434686c30052 0xd429b853b0d7e 0x1524020873f10fa 0x1ccc2898019020a) (w 0x143439880070016 0x163c001801d0e82 0x296414240418baa 0x8c26c801b0b5a)))) (q (q (q (w 0x7c408d848b0a6a 0x143400080070082 0x743a0800b02be 0x1a340b940418006) (w 0x14dc29d802f0d7e 0x6408280350052 0x1cc400387330a26 0x152400e87410a1a)) (q (w 0x130435d80728053 0x2412017c0010032 0x14ec03a86bf0d5e 0x21f401a802900a2) (w 0x57c2a4802f0e7e 0x1d04003800b0e66 0x10439d858f003a 0x136402a40298006))) (q (q (w 0x7c408d848b0a6a 0x7400080410052 0xc21a815f0a1a 0xa6003800b0e66) (w 0x294c39f887d1325 0x1cdc29a802f0916 0x63463d801509b2 0x1ccc39884350052)) (q (w 0x4003800b02be 0xe001850d003a 0x1384269400b933e 0x1cb4389843519fa) (w 0x236c00387330e6a 0x5600c800d0006 0xea00bc0170e69 0x64006801505ae))))) (q (q (q (q (w 0x30400c40158006 0x1cca014c015003a 0x44395800716e2 0x1cda017c0290006) (w 0x1b2439486dd177e 0x21a40cd823d049e 0x2c39d85f10a6e 0xa4017872d1782)) (q (w 0x14340c38731086a 0x1c0018733002a 0x32c15b40038032 0x32ba005c0030376) (w 0x68200ac003019e 0x3c415c40298006 0x4dc049800903ca 0xc0cd802b010a))) (q (q (w 0x6400681bb0016 0xbe49e895a8057 0xcb407f815104dd 0x2f7a01ac003012e) (w 0x56001804b002a 0x5dc0f080590405 0x19442ab85590186 0x33c05984bb01c2)) (q (w 0x82400a80070422 0xee00c800d0006 0x37ac4f78a550519 0x7e0018019003e) (w 0x324405880ff16d1 0xecc123804d04be 0x2bc06685430132 0xb4c06580df01b6)))) (q (q (q (w 0x6400381991206 0x8fc0158d270006 0x29c0af8209001a 0xae00c8af70006) (w 0x1622020c2ff1199 0x33c2618651048e 0xc02580190422 0x7743eb87f4808b)) (q (w 0x1ccc00c800d0052 0xc39f8735000e 0x3fc6bf40299b7a 0xb4c06580cd1922) (w 0xbc39d40478006 0xbc0238be0805f 0x1cfc39984950e6e 0x3da017c003000e))) (q (q (w 0xa40178075127a 0xc1048019001a 0x1ccc39f84950e5e 0x102017c735000e) (w 0x1cbc020c74100da 0x11c01a8d26808f 0x1cec181873719ca 0x2bdc01580750086)) (q (w 0x3439f802f014e 0xc00387330032 0x1b02015c72d0e6a 0x1cb439a872f0076) (w 0x7c020402f8056 0xbc0cd86890e26 0x3400a8ce50e76 0x1cb439a872f0032))))))) (q (q (q (q (q (q (w 0x7e001802b0096 0x19442c489531afd 0x844067848b0986 0x12c31e80190332) (w 0x122c143402f8006 0xf43a0806d127a 0xbc0cd80070c7a 0xc025872f0e6a)) (q (w 0xbe015872d003e 0x2bdc00f80451771 0x34015804b005e 0x6200fc0030032) (w 0x236c6d74017802e 0x1ccc00c800d0e6a 0xae00f8017000e 0xbe00c8c1f1051))) (q (q (w 0x1cd4270824512e1 0x90c025802f0e26 0xc00f80170056 0x8a200fc019001a) (w 0x2702015c0030376 0x1c18d80ff013a 0x3384399402f8006 0x65c017885f006b)) (q (w 0x3201dc01f000e 0xa201ec0191a4e 0x1912014c003014e 0x183401a82e5092a) (w 0xfc41db808b1922 0x91c2f2856515ee 0xdc404a81bd0ac2 0xc640b28a1902de)))) (q (q (q (w 0x8846418039005e 0xa4003801f0e66 0x3400182090482 0x341208bdf0032) (w 0x1f841f8402f8032 0x6f42b087dd0b1a 0x28640b78371012a 0xc0b381970632)) (q (w 0x106588816e806b 0xc0cd81eb063a 0xdc40a44043806a 0xad403e873e808b) (w 0x10c01e8af7008a 0xac014802f006a 0x6400680030412 0x217c2904029803e))) (q (q (w 0x1c10881a30916 0xc00a80a7003e 0x5600c800d0052 0xc02582070025) (w 0x19440d78be48027 0x7ac58881110ab2 0xc104804b0336 0xa400c800d002a)) (q (w 0x9e40cf402b803e 0xfc052402f8006 0x66c0f5802f0206 0x6400680030096) (w 0x2b1c11c8007003e 0x66c0f58b110056 0x340aa8209002a 0xa40258019003e))))) (q (q (q (q (w 0x2cb410840158006 0xc00382330072 0x7ac02082088057 0x66c00c800d063a) (w 0x12c00f80150056 0x2f200ac0030052 0x34406681311952 0x150c6028b0b1922)) (q (w 0x65c0cc82211906 0x85c65040298006 0x4c2015c1eb0006 0x2f403f821719e2) (w 0xbe014819b0056 0x324201ac0030585 0x20cc19b80d10cd2 0x77c004803302f2))) (q (q (w 0x7e4642809507de 0x65401480030a86 0xe60178035017a 0x13141db839106cd) (w 0x31c0908a170426 0x63c05280cd17f2 0x2404a823f0062 0x7c0d28209000e)) (q (w 0xc600c800d0006 0xc410f82f71b49 0x2f401c83110482 0x1cbc014802f006a) (w 0x340018209014e 0xa600a801f0032 0x34001802f0411 0xa4025801f0032)))) (q (q (q (w 0x2eaa014c0150006 0xc1108c830632 0x14845e68170805f 0x50c46a40318a4a) (w 0x646f58675028a 0x22c40128031063a 0x9fc39f84950012 0x33c401b823b0e66)) (q (w 0x86c11c8719063a 0x66c0f582090056 0x54014802f000e 0xc00c800d003e) (w 0x33c45f488b0804b 0xbb40d782090476 0xbc0cd81eb063a 0x6400680150052))) (q (q (w 0xae0128003003e 0x4c01581a50399 0x66c11d8037004a 0x7c00a8029005e) (w 0x4e0018019001a 0x321404a88130065 0x302449640258a86 0x5c40be82dd0816)) (q (w 0x291c30680070e66 0x90449082e701a6 0xdc0048095047e 0x12c017800704ba) (w 0xd405e8025034a 0x5401482090026 0x640068003003e 0x78c15a8c5e8013)))))) (q (q (q (q (q (w 0x2f40128009000a 0x824009804b006a 0x54014802f0006 0x1cd400c800d003e) (w 0x174067803a800b 0x1400b801f0006 0x93c12089708013 0x3411b80090336)) (q (w 0x60c42f80170032 0x26003801f000a 0x1cd2006c93f0031 0x7c002800d0012) (w 0x62004c1c3000b 0x1cea006c0030362 0xc4cf8ce50c32 0x743a0850d0e62))) (q (q (w 0xf6424b4013800a 0x69c2b2899f002b 0x1ca400987370092 0xa0c3898c1f11b6) (w 0x1cb439587310e82 0x1c39980090022 0x143400e80030032 0x38c1164009800a)) (q (w 0x196c4098ba1049a 0x14511801d0042 0x26242a140178006 0x1c047865b0156) (w 0x31a200fc0030032 0x1400c823d046e 0x5e00b801e8043 0x36f200fc02f17c1)))) (q (q (q (w 0xc00481c5002e 0xdec00d4025800a 0x42608535027e 0x43c00c81c502f6) (w 0x1434398800319ca 0x1ccc00e87410012 0x1cbc6dd8005000e 0x240e280170e56)) (q (w 0x3232014c0050006 0x13644c381231ac2 0x2c5c13f819b0e32 0x94260804b0a6a) (w 0x7140bd8001005e 0x143400180090032 0x317a012c029000a 0x74001873f0d36))) (q (q (w 0x14dc11083d9000a 0x1240d388930aca 0xa439b80250e52 0x71439780170e56) (w 0x1ccc00180090032 0x142868731000e 0x290c2608c00804b 0x14dc0fa86c90a6a)) (q (w 0x1cc40008a230c36 0x61c5e0899f0042 0x9400880090032 0x142868003003a) (w 0x69c2b280148053 0x267c01487370092 0x843958bc10e52 0x1cc40128011030e))))) (q (q (q (q (w 0x6400380090e66 0x162a004c0050a1a 0x12fc48b80010b76 0xa7200ac019000a) (w 0x7400184f50c76 0x23fc0704025800a 0x32c012c0250a6a 0x740008003001a)) (q (w 0x36004815f000a 0x400182210049 0x240af8005003a 0x7b40058074804b) (w 0x2e002801d17c2 0x1ca4433802d00a5 0x14d4245800f0016 0x57c0008a330036))) (q (q (w 0xbfc00380090e66 0x1cbc00e87410e5a 0x288c1398ce50a92 0x1428687310006) (w 0x16bc0858b988017 0x1cec30d888b143e 0x15245118ce50016 0x1434001873f0e62)) (q (w 0x743a0872d05fe 0x179a005c0050e5e 0x16d42d68023029e 0x400a853509b2) (w 0x74397874102be 0x2c5a787370e5a 0x143400380090e66 0x1d40f6400f800a)))) (q (q (q (w 0x7140078543001a 0x14005801d0006 0x126434786a8801b 0x2e240138173091e) (w 0x18c2b385371462 0x2c39b800d0e76 0x1ccc2898019020a 0x1cc40e281390012)) (q (w 0xc003873f0e82 0x2e002801d0a1a 0x14d42b2848b0c95 0x28cc2d6801b0bce) (w 0x3394139861b0b2a 0x240af80011446 0x1434398801d0006 0x7c394400d800a))) (q (q (w 0x3439b80631126 0x9439580750a6e 0x1ccc39f800b002e 0x1cc400181c5000e) (w 0x16d2005c0050a1a 0xc51189111116 0x1364397801d0e82 0x6400584c10a6a)) (q (w 0x240af80050002 0x3e0a7864e801b 0x2d3c331860d0416 0x1ccc17f800d0e6e) (w 0x743a0850d000e 0x14d427a84d90e5e 0x400c800b0982 0xc0e2800902be)))))))) (q (q (q (q (w 0x43c09f400d800a 0x1d04398873319ca 0x130429a801b06f6 0x57c00080190016) (w 0x1c006872d0012 0x142868003003a 0x66c10d8b82802b 0x6c001804b01ba)) (q (w 0x6400584c10a6a 0x14004815f0002 0x28ac03b800e802f 0x1c644c384f90336) (w 0x130429a80dd0096 0x57c00080190016 0xc0e2800d0e5a 0x545a78737003a))) (q (q (w 0x143400380090e66 0xa72006c017000a 0x342a1873900e2 0x136400a80170e76) (w 0x1d0400584c10a6a 0x7400080030032 0x2e004815f000a 0x4c30c853f00b5)) (q (w 0x267c39486950e76 0x5d460f88db0d16 0x1cfc39682830e26 0x6408287310e82) (w 0x143400e85130006 0x1ccc0058339000a 0x14d2006c0070012 0x7d43648a431802)))) (q (q (w 0xc511861b0a6e 0x267c5e880210002 0x740af800d1782 0x240058011000a) (w 0x1cdc0d384968003 0x2f04394899f0002 0x14286800d0042 0x2c008872b02be)) (q (w 0x232000c0070012 0x2c000804b01ba 0x6400180050a1a 0xe) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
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
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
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
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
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
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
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
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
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
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h31 h55 h59 h61 h64 h79 h88 h92 h95 h109 h119 h123 h125 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u24 := (R u88 Z1182 88)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u45 := (R (R (R Z3971 u15 15) u79 79) u109 109)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u114 := (R (R Z3974 u15 15) u79 79)
  have u47 := (R u111 Z2382 111)
  have u191 := (R (R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63) u64 64)
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3392 u206 206)
  have u142 := (R Z3451 u206 206)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u167 := (R Z3684 u211 211)
  have u171 := (R Z3719 u209 209)
  have u173 := (R Z3735 u207 207)
  have u176 := (R Z3758 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2088326 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R Z1072 u81 81),Z2021,(R (R Z2959 u123 123) u125 125)⟩,⟨Z310,Z1273,(R u111 Z2207 111),Z3327⟩,⟨(R Z560 u79 79),Z1507,(R Z2376 u109 109),Z3928⟩,⟨Z819,(R u34 Z1810 34),Z2691,Z4109⟩⟩,⟨⟨(R u65 Z126 65),(R u82 Z1121 82),Z2057,Z2992⟩,⟨Z353,(R u82 Z1334 82),Z2236,Z3613⟩,⟨(R Z617 u92 92),Z1536,(R (R (R Z2458 u47 47) u64 64) u176 176),Z3956⟩,⟨Z924,(R u45 Z1854 45),Z2745,Z4153⟩⟩,⟨⟨(R Z191 u66 66),(R u88 Z1215 88),Z2100,Z3087⟩,⟨(R u65 Z434 65),Z1398,Z2268,Z3774⟩,⟨Z698,(R (R (R (R Z1630 u24 24) u31 31) u64 64) u160 160),Z2525,(R (R Z3980 u15 15) u79 79)⟩,⟨(R Z964 u81 81),(R u34 Z1911 34),Z2788,(R Z964 u81 81)⟩⟩,⟨⟨(R u65 Z237 65),(R u88 Z1234 88),(R u98 Z2161 98),(R (R (R Z3199 u61 61) u64 64) u190 190)⟩,⟨(R Z509 u66 66),(R (R (R Z1470 u31 31) u61 61) u157 157),(R u45 Z2333 45),Z3902⟩,⟨Z789,(R Z1769 u33 33),(R (R Z2645 u119 119) u123 123),Z4060⟩,⟨Z1032,Z1959,(R u88 Z2898 88),Z1032⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u18 Z1082 18),Z2029,(R Z2963 u125 125)⟩,⟨Z329,(R Z1282 u81 81),(R Z2220 u123 123),Z3445⟩,⟨Z572,Z1516,(R Z2380 u109 109),Z3935⟩,⟨Z823,(R u98 Z1826 98),(R Z2696 u114 114),Z4113⟩⟩,⟨⟨(R u65 Z130 65),(R (R (R (R Z1153 u24 24) u31 31) u55 55) u151 151),Z2062,Z2998⟩,⟨(R u88 Z391 88),Z1344,Z2253,Z3641⟩,⟨(R u45 Z638 45),Z1541,(R u111 Z2463 111),(R (R Z3963 u15 15) u79 79)⟩,⟨Z936,(R u45 Z1872 45),(R Z2751 u125 125),Z4157⟩⟩,⟨⟨(R u1 Z206 1),(R u88 Z1222 88),(R (R Z2116 u97 97) u109 109),(R (R (R Z3094 u59 59) u64 64) u188 188)⟩,⟨(R u65 Z443 65),Z1403,Z2273,Z3813⟩,⟨Z708,(R u34 Z1720 34),Z2594,Z4038⟩,⟨Z970,(R u98 Z1932 98),Z2799,Z970⟩⟩,⟨⟨Z275,Z1247,Z2172,Z3221⟩,⟨Z521,Z1479,(R u45 Z2339 45),Z3909⟩,⟨Z793,Z1780,Z2654,Z4067⟩,⟨Z1043,(R (R (R Z1983 u47 47) u55 55) u167 167),Z2912,Z1043⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u82 Z1107 82),Z2043,Z2969⟩,⟨Z336,(R u18 Z1290 18),Z2227,Z3488⟩,⟨Z595,Z1527,(R u111 (R (R Z2430 u79 79) u109 109) 111),Z3939⟩,⟨(R Z828 u79 79),(R u98 Z1836 98),Z2706,Z4122⟩⟩,⟨⟨Z175,(R u88 Z1158 88),Z2067,Z3007⟩,⟨Z397,(R (R (R Z1366 u31 31) u59 59) u155 155),Z2257,Z3651⟩,⟨(R (R Z666 u79 79) u109 109),Z1547,(R u111 Z2470 111),(R (R Z3969 u15 15) u79 79)⟩,⟨Z950,Z1888,Z2767,Z4161⟩⟩,⟨⟨(R u1 Z213 1),(R u88 Z1226 88),(R u98 Z2145 98),(R (R (R Z3119 u92 92) u123 123) u128 128)⟩,⟨(R u65 Z450 65),Z1411,(R (R (R (R u45 Z2297 45) u47 47) u61 61) u173 173),Z3848⟩,⟨Z715,(R u98 Z1739 98),(R (R (R Z2616 u55 55) u59 59) u179 179),Z4045⟩,⟨(R u82 Z999 82),(R u98 Z1942 98),(R Z2804 u114 114),(R u82 Z999 82)⟩⟩,⟨⟨Z288,(R Z1259 u17 17),(R (R (R Z2191 u47 47) u59 59) u171 171),(R (R Z3225 u125 125) u128 128)⟩,⟨Z541,(R (R Z1497 u95 95) u125 125),Z2355,Z3915⟩,⟨Z797,Z1791,(R Z2671 u50 50),Z4074⟩,⟨Z1057,(R Z2007 u119 119),(R (R (R Z2933 u59 59) u61 61) u185 185),Z1057⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u88 (R u82 Z1114 82) 88),Z2052,Z2978⟩,⟨(R Z348 u79 79),(R u82 Z1322 82),Z2231,Z3496⟩,⟨Z613,Z1532,Z2450,Z3946⟩,⟨(R u82 Z910 82),(R u98 Z1840 98),(R (R (R Z2724 u55 55) u61 61) u181 181),Z4137⟩⟩,⟨⟨Z185,(R u88 Z1211 88),Z2080,(R Z3016 u114 114)⟩,⟨Z406,(R (R (R Z1390 u92 92) u95 95) u123 123),Z2262,Z3742⟩,⟨Z671,Z1606,Z2499,(R (R Z3976 u15 15) u79 79)⟩,⟨Z960,(R (R Z1904 u97 97) u109 109),Z2781,Z4166⟩⟩,⟨⟨(R u65 Z227 65),(R u88 Z1230 88),(R u98 Z2154 98),Z3194⟩,⟨Z488,Z1453,Z2329,Z3895⟩,⟨Z721,Z1754,Z2624,Z4050⟩,⟨(R u82 Z1012 82),(R u98 Z1949 98),(R (R (R (R Z2881 u24 24) u55 55) u64 64) u184 184),(R u82 Z1012 82)⟩⟩,⟨⟨(R Z298 u66 66),Z1265,(R u111 Z2197 111),Z3318⟩,⟨Z548,Z1501,Z2370,(R (R Z3919 u15 15) u79 79)⟩,⟨Z815,(R Z1796 u97 97),Z2681,Z4078⟩,⟨Z1064,Z2016,Z2946,Z1064⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z1074 u81 81),Z2025,(R (R Z2960 u123 123) u125 125)⟩,⟨Z316,Z1274,(R u111 Z2209 111),Z3328⟩,⟨(R Z564 u79 79),Z1510,(R Z2377 u109 109),Z3929⟩,⟨Z820,(R u34 Z1811 34),Z2692,Z4110⟩⟩,⟨⟨(R u65 Z127 65),Z1129,Z2059,Z2994⟩,⟨(R (R Z377 u24 24) u136 136),(R Z1337 u92 92),Z2240,Z3632⟩,⟨Z618,Z1538,(R (R (R Z2459 u47 47) u64 64) u176 176),Z3957⟩,⟨Z926,(R u45 Z1860 45),(R (R Z2747 u119 119) u125 125),Z4154⟩⟩,⟨⟨(R Z193 u66 66),(R u88 Z1216 88),Z2106,Z3091⟩,⟨(R u65 Z437 65),Z1399,Z2269,Z3793⟩,⟨Z701,(R (R (R (R Z1631 u24 24) u31 31) u64 64) u160 160),(R (R (R Z2537 u81 81) u97 97) u114 114),Z4032⟩,⟨(R Z965 u81 81),(R u34 Z1916 34),Z2789,(R Z965 u81 81)⟩⟩,⟨⟨(R u65 Z238 65),Z1235,(R u98 Z2163 98),(R (R (R Z3200 u61 61) u64 64) u190 190)⟩,⟨(R Z510 u66 66),(R (R (R Z1471 u31 31) u61 61) u157 157),(R u45 Z2335 45),Z3903⟩,⟨Z790,(R Z1770 u33 33),(R (R Z2646 u119 119) u123 123),Z4061⟩,⟨Z1037,Z1965,(R u88 Z2901 88),Z1037⟩⟩⟩,⟨⟨⟨Z88,(R u18 Z1083 18),Z2031,(R (R Z2964 u123 123) u125 125)⟩,⟨Z330,(R Z1285 u81 81),Z2223,Z3469⟩,⟨Z575,Z1519,(R u127 (R u111 Z2414 111) 127),Z3936⟩,⟨(R Z825 u79 79),(R u98 Z1827 98),(R Z2697 u114 114),Z4115⟩⟩,⟨⟨Z139,(R (R (R (R Z1154 u24 24) u31 31) u55 55) u151 151),Z2063,Z3001⟩,⟨Z392,Z1355,Z2254,Z3642⟩,⟨(R Z639 u15 15),Z1542,(R u111 Z2465 111),(R (R Z3964 u15 15) u79 79)⟩,⟨Z937,(R Z1875 u33 33),(R (R Z2752 u119 119) u125 125),Z4158⟩⟩,⟨⟨(R u1 Z207 1),(R u88 Z1223 88),Z2117,(R (R (R Z3096 u59 59) u64 64) u188 188)⟩,⟨(R u65 Z446 65),Z1404,Z2275,Z3816⟩,⟨Z709,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2598,Z4039⟩,⟨(R u18 Z972 18),(R u98 Z1936 98),(R Z2800 u114 114),(R u18 Z972 18)⟩⟩,⟨⟨Z281,Z1248,Z2174,Z3222⟩,⟨Z522,Z1490,Z2341,Z3912⟩,⟨Z794,Z1781,Z2664,Z4068⟩,⟨Z1051,(R (R (R Z1984 u47 47) u55 55) u167 167),Z2920,Z1051⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u82 Z1108 82),Z2044,Z2971⟩,⟨Z342,(R u18 Z1303 18),Z2228,Z3491⟩,⟨Z598,Z1528,Z2435,(R (R Z3940 u15 15) u79 79)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z1837 98),Z2710,Z4123⟩⟩,⟨⟨Z176,(R u88 Z1161 88),(R u45 Z2070 45),Z3010⟩,⟨(R u88 Z398 88),(R (R (R Z1367 u31 31) u59 59) u155 155),Z2258,Z3661⟩,⟨(R (R Z667 u79 79) u109 109),Z1548,Z2474,(R (R Z3970 u15 15) u79 79)⟩,⟨Z951,Z1894,Z2768,Z4162⟩⟩,⟨⟨(R u65 Z221 65),(R u88 Z1227 88),(R u98 Z2148 98),(R (R (R Z3120 u92 92) u123 123) u128 128)⟩,⟨(R u65 Z452 65),Z1412,(R (R (R (R u45 Z2299 45) u47 47) u61 61) u173 173),Z3854⟩,⟨Z718,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R (R Z2619 u55 55) u59 59) u179 179),Z4046⟩,⟨(R u82 Z1000 82),(R u98 Z1943 98),(R Z2805 u114 114),(R u82 Z1000 82)⟩⟩,⟨⟨Z293,(R Z1260 u17 17),(R (R (R Z2193 u47 47) u59 59) u171 171),(R (R Z3226 u125 125) u128 128)⟩,⟨Z542,(R Z1498 u125 125),Z2367,Z3916⟩,⟨(R Z799 u15 15),Z1792,Z2678,Z4075⟩,⟨Z1058,Z2011,(R (R (R Z2934 u59 59) u61 61) u185 185),Z1058⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u88 (R u82 Z1115 82) 88),Z2054,(R Z2989 u50 50)⟩,⟨(R Z350 u79 79),(R u82 Z1323 82),Z2232,Z3553⟩,⟨(R Z614 u92 92),Z1533,Z2453,Z3949⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z1841 98),(R (R (R Z2726 u55 55) u61 61) u181 181),Z4138⟩⟩,⟨⟨Z186,(R u88 Z1212 88),(R u45 Z2083 45),(R Z3017 u114 114)⟩,⟨(R u1 Z417 1),(R (R (R Z1392 u92 92) u95 95) u123 123),Z2265,Z3756⟩,⟨Z674,Z1618,(R (R (R Z2511 u17 17) u33 33) u50 50),(R (R Z3977 u15 15) u79 79)⟩,⟨Z961,Z1905,Z2782,Z4167⟩⟩,⟨⟨(R u65 Z231 65),(R u88 Z1231 88),(R u98 Z2157 98),Z3195⟩,⟨Z497,Z1455,(R u45 Z2330 45),Z3896⟩,⟨Z722,Z1763,Z2630,Z4053⟩,⟨Z1023,(R u98 Z1950 98),(R (R (R (R Z2883 u24 24) u55 55) u64 64) u184 184),Z1023⟩⟩,⟨⟨Z300,Z1267,Z2200,Z3319⟩,⟨Z554,Z1502,Z2371,Z3923⟩,⟨Z816,Z1799,Z2682,Z4103⟩,⟨Z1065,Z2017,Z2947,Z1065⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1076,Z2026,(R (R Z2961 u123 123) u125 125)⟩,⟨Z319,Z1277,Z2211,Z3357⟩,⟨Z565,Z1513,(R Z2378 u109 109),Z3931⟩,⟨Z821,(R u34 Z1813 34),Z2693,Z4111⟩⟩,⟨⟨(R u65 Z128 65),Z1141,Z2060,Z2995⟩,⟨(R (R Z378 u24 24) u136 136),Z1341,Z2242,Z3637⟩,⟨(R u45 Z628 45),Z1539,(R (R (R Z2460 u47 47) u64 64) u176 176),Z3959⟩,⟨Z934,(R u45 Z1866 45),(R (R Z2748 u119 119) u125 125),Z4155⟩⟩,⟨⟨Z194,(R u88 Z1217 88),(R (R Z2112 u97 97) u109 109),(R (R (R Z3092 u59 59) u64 64) u188 188)⟩,⟨(R u65 Z440 65),Z1400,Z2270,Z3799⟩,⟨Z704,(R u88 Z1646 88),(R (R (R Z2538 u81 81) u97 97) u114 114),Z4034⟩,⟨(R Z966 u81 81),(R u34 Z1917 34),Z2793,(R Z966 u81 81)⟩⟩,⟨⟨(R u65 Z239 65),Z1236,Z2166,(R (R (R Z3201 u61 61) u64 64) u190 190)⟩,⟨Z512,(R (R (R Z1473 u31 31) u61 61) u157 157),(R u45 Z2337 45),Z3906⟩,⟨Z791,Z1778,Z2647,Z4063⟩,⟨Z1038,(R (R (R Z1979 u47 47) u55 55) u167 167),(R u88 Z2904 88),Z1038⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u18 Z1094 18),Z2040,Z2965⟩,⟨Z332,(R Z1286 u81 81),Z2224,Z3473⟩,⟨Z584,Z1520,(R u127 (R u111 Z2416 111) 127),Z3937⟩,⟨(R Z826 u79 79),(R u98 Z1828 98),(R Z2699 u114 114),Z4119⟩⟩,⟨⟨(R Z165 u2 2),(R (R (R Z1155 u31 31) u55 55) u151 151),Z2064,Z3003⟩,⟨(R u88 Z395 88),(R (R (R Z1363 u31 31) u59 59) u155 155),Z2255,Z3644⟩,⟨Z650,Z1545,(R u111 Z2466 111),(R (R Z3965 u15 15) u79 79)⟩,⟨Z948,Z1881,Z2753,Z4159⟩⟩,⟨⟨(R u1 Z211 1),(R u88 Z1224 88),(R u34 Z2131 34),Z3111⟩,⟨(R u65 Z447 65),Z1406,(R u45 Z2283 45),Z3823⟩,⟨Z710,(R u98 Z1735 98),Z2604,Z4041⟩,⟨(R u18 Z985 18),(R u98 Z1937 98),(R Z2801 u114 114),(R u18 Z985 18)⟩⟩,⟨⟨Z282,Z1251,Z2179,Z3223⟩,⟨Z528,(R (R Z1495 u95 95) u125 125),Z2343,Z3913⟩,⟨Z795,Z1782,Z2665,Z4070⟩,⟨Z1052,(R u111 Z1986 111),Z2922,Z1052⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u82 Z1109 82),Z2045,Z2972⟩,⟨Z345,(R u18 Z1306 18),Z2229,Z3493⟩,⟨Z604,Z1529,Z2446,Z3944⟩,⟨(R u82 Z906 82),(R u98 Z1838 98),(R (R (R Z2721 u55 55) u61 61) u181 181),Z4135⟩⟩,⟨⟨Z177,(R (R Z1181 u95 95) u119 119),(R u45 Z2076 45),(R Z3013 u114 114)⟩,⟨(R u88 Z399 88),Z1381,Z2259,Z3697⟩,⟨(R (R Z668 u79 79) u109 109),Z1551,(R Z2487 u128 128),(R (R Z3972 u15 15) u79 79)⟩,⟨Z952,(R (R Z1900 u97 97) u109 109),(R Z2776 u50 50),Z4163⟩⟩,⟨⟨(R u65 Z225 65),(R u88 Z1228 88),(R u98 Z2151 98),(R (R (R Z3122 u92 92) u123 123) u128 128)⟩,⟨Z459,Z1413,(R (R (R (R u45 Z2300 45) u47 47) u61 61) u173 173),Z3866⟩,⟨Z719,Z1746,(R (R (R Z2620 u55 55) u59 59) u179 179),Z4048⟩,⟨(R u88 (R u82 Z1008 82) 88),(R u98 Z1944 98),Z2859,(R u88 (R u82 Z1008 82) 88)⟩⟩,⟨⟨(R Z294 u66 66),Z1262,(R (R (R Z2195 u47 47) u59 59) u171 171),(R (R Z3227 u125 125) u128 128)⟩,⟨Z546,(R (R Z1499 u95 95) u125 125),Z2368,Z3917⟩,⟨(R Z800 u15 15),(R Z1794 u97 97),Z2679,Z4076⟩,⟨Z1059,Z2013,(R (R (R Z2935 u59 59) u61 61) u185 185),Z1059⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u82 Z1119 82),Z2055,(R Z2990 u50 50)⟩,⟨(R Z351 u79 79),(R u82 Z1331 82),Z2233,Z3560⟩,⟨(R Z615 u92 92),Z1534,(R (R (R Z2456 u47 47) u64 64) u176 176),Z3952⟩,⟨Z917,Z1850,Z2733,Z4139⟩⟩,⟨⟨Z187,(R u88 Z1213 88),(R Z2088 u33 33),Z3071⟩,⟨(R u1 Z424 1),(R (R Z1393 u95 95) u123 123),Z2266,Z3765⟩,⟨Z675,(R (R (R (R Z1628 u24 24) u31 31) u64 64) u160 160),(R (R (R Z2512 u17 17) u33 33) u50 50),(R (R Z3978 u15 15) u79 79)⟩,⟨Z962,(R u34 Z1906 34),Z2783,Z962⟩⟩,⟨⟨(R u65 Z232 65),(R u88 Z1232 88),(R u98 Z2158 98),Z3196⟩,⟨Z498,Z1464,(R u45 Z2331 45),(R (R Z3897 u15 15) u79 79)⟩,⟨Z723,Z1764,(R (R Z2641 u119 119) u123 123),Z4056⟩,⟨Z1025,Z1955,(R (R (R (R Z2884 u24 24) u55 55) u64 64) u184 184),Z1025⟩⟩,⟨⟨Z304,Z1268,(R u111 Z2201 111),Z3321⟩,⟨Z558,Z1503,Z2374,Z3924⟩,⟨Z817,(R u34 Z1800 34),Z2683,Z4105⟩,⟨Z1069,Z2019,Z2948,Z1069⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u18 Z1081 18),Z2028,(R Z2962 u123 123)⟩,⟨(R Z322 u15 15),Z1280,(R u111 Z2214 111),Z3385⟩,⟨Z571,Z1515,(R Z2379 u109 109),Z3934⟩,⟨Z822,(R u34 Z1814 34),(R Z2695 u114 114),Z4112⟩⟩,⟨⟨(R u65 Z129 65),(R (R (R (R Z1151 u24 24) u31 31) u55 55) u151 151),Z2061,Z2997⟩,⟨Z384,Z1343,Z2252,Z3639⟩,⟨(R u45 Z637 45),Z1540,(R u111 Z2462 111),Z3960⟩,⟨Z935,(R u45 Z1867 45),(R (R Z2750 u119 119) u125 125),Z4156⟩⟩,⟨⟨(R u1 Z205 1),(R u88 Z1218 88),(R (R Z2115 u97 97) u109 109),(R (R (R Z3093 u59 59) u64 64) u188 188)⟩,⟨(R u65 Z441 65),Z1401,Z2271,Z3800⟩,⟨Z706,(R (R (R Z1655 u92 92) u95 95) u128 128),(R (R (R Z2539 u81 81) u97 97) u114 114),Z4035⟩,⟨(R Z967 u81 81),(R u34 Z1922 34),Z2794,(R Z967 u81 81)⟩⟩,⟨⟨Z244,Z1239,Z2170,Z3220⟩,⟨Z516,Z1478,(R u45 Z2338 45),Z3907⟩,⟨Z792,Z1779,Z2652,Z4064⟩,⟨Z1039,(R (R (R Z1982 u47 47) u55 55) u167 167),(R (R Z2906 u119 119) u128 128),Z1039⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u88 (R u82 Z1103 82) 88),Z2041,Z2966⟩,⟨Z333,Z1288,Z2226,Z3475⟩,⟨Z592,Z1525,(R u127 (R u111 Z2425 111) 127),Z3938⟩,⟨(R Z827 u79 79),(R u98 Z1829 98),Z2700,Z4120⟩⟩,⟨⟨Z172,(R u88 Z1156 88),(R u45 Z2065 45),Z3004⟩,⟨(R u88 Z396 88),(R (R (R Z1364 u31 31) u59 59) u155 155),Z2256,Z3649⟩,⟨Z652,Z1546,(R u111 Z2468 111),(R (R Z3966 u15 15) u79 79)⟩,⟨Z949,Z1882,Z2755,Z4160⟩⟩,⟨⟨(R u1 Z212 1),(R u88 Z1225 88),(R u34 Z2134 34),(R (R Z3118 u123 123) u128 128)⟩,⟨(R u65 Z449 65),Z1407,(R u45 Z2285 45),Z3847⟩,⟨Z713,(R u98 Z1736 98),(R (R (R Z2615 u55 55) u59 59) u179 179),Z4044⟩,⟨(R u88 (R u82 Z997 82) 88),(R u98 Z1938 98),(R Z2802 u114 114),(R u88 (R u82 Z997 82) 88)⟩⟩,⟨⟨Z287,Z1254,Z2185,(R (R Z3224 u125 125) u128 128)⟩,⟨Z532,(R (R Z1496 u95 95) u125 125),Z2345,Z3914⟩,⟨Z796,Z1789,(R Z2670 u50 50),Z4073⟩,⟨Z1053,(R u111 Z1999 111),Z2932,Z1053⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u88 (R u82 Z1113 82) 88),Z2051,Z2977⟩,⟨(R Z347 u79 79),(R u82 Z1319 82),Z2230,Z3495⟩,⟨(R Z612 u92 92),Z1530,Z2448,Z3945⟩,⟨(R u82 Z907 82),(R u98 Z1839 98),(R (R (R Z2722 u55 55) u61 61) u181 181),Z4136⟩⟩,⟨⟨Z184,(R u88 Z1210 88),(R u45 Z2077 45),(R Z3015 u114 114)⟩,⟨Z401,(R (R (R Z1389 u92 92) u95 95) u123 123),Z2261,Z3706⟩,⟨(R (R Z670 u79 79) u109 109),Z1552,Z2488,(R (R Z3975 u15 15) u79 79)⟩,⟨Z953,(R (R Z1903 u97 97) u109 109),(R Z2778 u50 50),Z4164⟩⟩,⟨⟨(R u65 Z226 65),(R u88 Z1229 88),(R u98 Z2152 98),Z3177⟩,⟨Z486,Z1447,(R (R (R (R u45 Z2302 45) u47 47) u61 61) u173 173),Z3868⟩,⟨Z720,Z1751,Z2623,Z4049⟩,⟨(R u88 (R u82 Z1009 82) 88),(R u98 Z1948 98),(R (R (R Z2880 u55 55) u64 64) u184 184),(R u88 (R u82 Z1009 82) 88)⟩⟩,⟨⟨(R Z296 u66 66),Z1264,(R (R (R Z2196 u47 47) u59 59) u171 171),Z3317⟩,⟨Z547,Z1500,Z2369,Z3918⟩,⟨Z814,(R Z1795 u97 97),Z2680,Z4077⟩,⟨Z1063,Z2014,(R (R (R Z2938 u59 59) u61 61) u185 185),Z1063⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u82 Z1120 82),Z2056,(R Z2991 u50 50)⟩,⟨(R Z352 u79 79),(R u82 Z1332 82),Z2235,Z3602⟩,⟨(R Z616 u92 92),Z1535,(R (R Z2457 u47 47) u176 176),Z3955⟩,⟨Z922,Z1852,Z2736,Z4140⟩⟩,⟨⟨(R Z190 u66 66),(R u88 Z1214 88),Z2093,Z3086⟩,⟨(R u1 Z426 1),Z1395,Z2267,Z3773⟩,⟨(R Z694 u142 142),(R (R (R Z1629 u31 31) u64 64) u160 160),(R (R (R Z2513 u17 17) u33 33) u50 50),(R (R Z3979 u15 15) u79 79)⟩,⟨Z963,(R u34 Z1910 34),Z2787,Z963⟩⟩,⟨⟨(R u65 Z233 65),(R u88 Z1233 88),(R u98 Z2160 98),(R (R (R Z3198 u61 61) u64 64) u190 190)⟩,⟨(R Z506 u66 66),(R (R (R Z1469 u31 31) u61 61) u157 157),(R u45 Z2332 45),Z3901⟩,⟨Z777,Z1765,(R (R Z2642 u119 119) u123 123),Z4059⟩,⟨Z1027,Z1958,Z2897,Z1027⟩⟩,⟨⟨Z307,Z1271,(R u111 Z2203 111),Z3325⟩,⟨(R Z559 u79 79),Z1504,Z2375,Z3925⟩,⟨Z818,(R u34 Z1801 34),Z2690,Z4108⟩,⟨(R Z1070 u81 81),Z2020,Z2958,(R Z1070 u81 81)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
