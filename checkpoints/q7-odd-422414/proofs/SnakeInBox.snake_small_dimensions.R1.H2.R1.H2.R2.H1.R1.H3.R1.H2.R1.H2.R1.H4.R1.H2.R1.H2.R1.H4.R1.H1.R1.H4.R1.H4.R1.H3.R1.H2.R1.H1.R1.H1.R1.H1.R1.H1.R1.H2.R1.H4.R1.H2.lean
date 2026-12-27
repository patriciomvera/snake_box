import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2576109 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 126458870415456) (lf 90119) (lf 90119)) (lf 1384585) (lf 14832738445) (lf 139104933028021)) (node (lf 25840603766799) (lf 35737416605713) (lf 14967054547) (lf 3211609)) (node (lf 1237139) (lf 32989308665898) (lf 15101321423) (lf 10469720092)) (node (lf 53330676293649) (lf 827465) (lf 59380809351242) (lf 12482797626))) (node (node (node (lf 4764852231) (lf 128658296356966) (lf 4764852231) (lf 4764852231)) (lf 129204361715851) (lf 8781650092566125297806) (lf 16712016089)) (node (lf 927820697673220230) (lf 1466419) (lf 1777753) (lf 3342711)) (node (lf 32437673631771) (lf 68723839311931) (lf 1013430876934635680) (lf 13825064990)) (node (lf 319523) (lf 13893181639) (lf 1941613) (lf 12885639232))) (node (node (lf 40133852274697) (lf 12685025453) (lf 123709085573265) (lf 1949918)) (node (lf 7674638256168252833928) (lf 7852171315) (lf 136904298930389) (lf 126453501706256)) (node (lf 121506840682651) (lf 103916399599773) (lf 1892455) (lf 1335363)) (node (lf 1417379) (lf 13490512009) (lf 16040943791) (lf 1876163))) (node (node (lf 13624369291) (lf 96218744414351) (lf 1089987672217763986) (lf 3326257)) (node (lf 86321931657363) (lf 2039989) (lf 68725987057749) (lf 15369175064)) (node (lf 53328528793629) (lf 4362567712) (lf 1071983720075411622) (lf 102266258800686)) (node (lf 15503532199) (lf 129206509461643) (lf 133605898215603) (lf 126457662455886)))) (node (node (node (node (lf 1204359) (lf 136354475212896) (lf 1204359) (lf 1204359)) (lf 32438747504683) (lf 43985767317574) (lf 9298276040562678857908)) (node (lf 43432789794827) (lf 91882494582086001678942224) (lf 14967054487) (lf 3178857)) (node (lf 396334361072549908) (lf 103916399648939) (lf 53332488683600) (lf 126454307012636)) (node (lf 106113677893777) (lf 1646787) (lf 131407546245347) (lf 123157785346106))) (node (node (node (lf 13355786375) (lf 138553901154406) (lf 13355786375) (lf 13355786375)) (lf 8633859947400709554314) (lf 53331750412365) (lf 68727262249020)) (node (lf 1187857) (lf 12550840499) (lf 53332287234073) (lf 85771570872336)) (node (lf 50029859659795) (lf 68723570860061) (lf 133606435250403) (lf 1875998)) (node (lf 1368227) (lf 13893165191) (lf 68727060930605) (lf 126456722931776))) (node (node (lf 110511187435657) (lf 15906349229) (lf 941365585509941392) (lf 3326211)) (node (lf 12013707411) (lf 16443154611) (lf 136904298930329) (lf 136349106503696)) (node (lf 121506572181645) (lf 139101174472885) (lf 6912794663) (lf 15033720928)) (node (lf 1876137) (lf 15638143177) (lf 1076488969238724782) (lf 15705071722))) (node (node (lf 9887797121271134789642) (lf 1071953480082866342) (lf 7852466261) (lf 3326269)) (node (lf 117108525703317) (lf 1384601) (lf 123709890928797) (lf 133051108442136)) (node (lf 35736342749201) (lf 12953559201) (lf 62129454243881) (lf 113261375242286)) (node (lf 15503515783) (lf 1053955576127045770) (lf 133605831098546) (lf 136353267253326)))) (node (node (node (node (lf 1335435) (lf 15705350250) (lf 1335435) (lf 1335435)) (lf 102816082665643) (lf 131405666967755) (lf 205616728391782)) (node (lf 96216999387275) (lf 97318524493969) (lf 14161600663) (lf 3244397)) (node (lf 10805780629) (lf 103366643826858) (lf 123710025212121) (lf 136349911810076)) (node (lf 123705863905425) (lf 1745097) (lf 130307900137643) (lf 128655343566906))) (node (node (node (lf 11208417415) (lf 138554169589866) (lf 11208417415) (lf 11208417415)) (lf 4094009387) (lf 62127843434513) (lf 139104664527037)) (node (lf 114909770817679) (lf 133603213615283) (lf 16711885013) (lf 102264245534736)) (node (lf 102814874558611) (lf 95509714816837451367415836) (lf 827491) (lf 16241279006)) (node (lf 368681) (lf 1646665) (lf 139104127639725) (lf 136352327729216))) (node (node (lf 9597722763) (lf 26941189349391) (lf 1728595) (lf 3178789)) (node (lf 14161207443) (lf 16443220149) (lf 50583642390554) (lf 10939990040)) (node (lf 8117414157133615939732) (lf 139100905971869) (lf 131407143526599) (lf 15704809578)) (node (lf 1026919682631073954) (lf 1663051) (lf 62129386946608) (lf 16643981379))) (node (node (lf 112711552835723) (lf 1450033) (lf 14295916693) (lf 3227973)) (node (lf 1237015) (lf 16711688373) (lf 139103053717661) (lf 10469269532)) (node (lf 35736342732825) (lf 581699) (lf 136904835915977) (lf 15369355310)) (node (lf 7046832169) (lf 14027432139) (lf 68727597867061) (lf 15435874394)))) (node (node (node (node (lf 873787397950750854) (lf 16643981413) (lf 873787397950750854) (lf 873787397950750854)) (lf 129205167038635) (lf 131405532717255) (lf 66528238960728)) (node (lf 113811198713999) (lf 864788446912544936) (lf 122060287918230) (lf 3342709)) (node (lf 10805780617) (lf 1548349) (lf 1013431976714764496) (lf 12482723870)) (node (lf 1008894837687255184) (lf 1876181) (lf 1071986469458690218) (lf 138550948364346))) (node (node (node (lf 1122313) (lf 136355683172466) (lf 1122313) (lf 1122313)) (lf 11879686315) (lf 123709085573325) (lf 139104597278908)) (node (lf 7674566190327676371080) (lf 16308920467) (lf 15101272217) (lf 113259361976336)) (node (lf 102265051635850) (lf 106115557187741) (lf 1876195) (lf 12482723875)) (node (lf 827437) (lf 7047159881) (lf 1067481769849749676) (lf 737347))) (node (node (lf 10403045515) (lf 25841342136334) (lf 16309199059) (lf 3162407)) (node (lf 7748434236364146507923) (lf 12013854871) (lf 53332555817037) (lf 13087473688)) (node (lf 1318945) (lf 9298010295745849426076) (lf 1071984270166999238) (lf 16643981347)) (node (lf 10847144904496058220550) (lf 50033081278475) (lf 7718199347) (lf 13825163342))) (node (node (lf 112711552966797) (lf 62125695688745) (lf 16443482325) (lf 3162439)) (node (lf 10268893331) (lf 16711688345) (lf 1135030266232471708) (lf 105563585773596)) (node (lf 53330676293661) (lf 1630403) (lf 1117020816129425576) (lf 133052584837166)) (node (lf 15637749927) (lf 14832771277) (lf 136905641320629) (lf 16643981402))))) (node (node (node (node (node (lf 155655) (lf 128657893703776) (lf 155655) (lf 155655)) (lf 1908905) (lf 15906480269) (lf 9298276040563618513076)) (node (lf 43432789811215) (lf 62126769446957) (lf 14564352199) (lf 3277145)) (node (lf 1237127) (lf 32989308665882) (lf 1827023) (lf 123155772080156)) (node (lf 88521223381137) (lf 827469) (lf 59380809351210) (lf 13087752250))) (node (node (node (lf 4765048839) (lf 15435956326) (lf 4765048839) (lf 4765048839)) (lf 129205167022219) (lf 8781650092566125265038) (lf 136905574121688)) (node (lf 927837190414786698) (lf 63225475784723) (lf 66526963769429) (lf 3187075)) (node (lf 50029859676187) (lf 33539064504349) (lf 1859683) (lf 737310)) (node (lf 352291) (lf 15503794375) (lf 68727060930667) (lf 123158187999296))) (node (node (lf 84122371432583) (lf 11879686285) (lf 123709085556881) (lf 3162371)) (node (lf 5570453523) (lf 4094074901) (lf 123709622493337) (lf 128652524994576)) (node (lf 121506572230797) (lf 139100906021037) (lf 7047274567) (lf 1597603)) (node (lf 1482915) (lf 14564335817) (lf 16040911055) (lf 15435874371))) (node (node (lf 13624500363) (lf 131403384971431) (lf 5973385299) (lf 3162419)) (node (lf 117108257235091) (lf 1581225) (lf 68725987057741) (lf 126454038577176)) (node (lf 18144022437905) (lf 35738154827808) (lf 1908841) (lf 105564793733166)) (node (lf 11745419399) (lf 1053955576194228418) (lf 134156727894226) (lf 128656685744206)))) (node (node (node (node (lf 1335431) (lf 138553498501216) (lf 1335431) (lf 1335431)) (lf 58827831894059) (lf 43985767317518) (lf 991347)) (node (lf 25840603750407) (lf 106114751783085) (lf 14564253847) (lf 3211625)) (node (lf 396334361072549896) (lf 103916399583387) (lf 53332488683552) (lf 128653330300956)) (node (lf 123705863938193) (lf 1679555) (lf 131407546245291) (lf 12483076154))) (node (node (node (lf 10134610055) (lf 15704391786) (lf 10134610055) (lf 10134610055)) (lf 8633913990596238000266) (lf 53331750412361) (lf 68727262117948)) (node (lf 2951623176328392572936) (lf 12148170899) (lf 66526963769369) (lf 9663922192)) (node (lf 50029859659787) (lf 68723839311925) (lf 8634112179769926238370) (lf 15435874334)) (node (lf 1400995) (lf 127007486173319) (lf 110016382146554406048989228) (lf 128655746220096))) (node (node (lf 900812294115631238) (lf 15906218125) (lf 1008921229322190992) (lf 3350935)) (node (lf 14161191059) (lf 1548469) (lf 9150593986187708924056) (lf 138548129792016)) (node (lf 121508719730837) (lf 106115557073053) (lf 131407277777123) (lf 1876131)) (node (lf 1482925) (lf 14564270217) (lf 62129655578704) (lf 917571))) (node (node (lf 86321394720907) (lf 1071953480082866318) (lf 14564368595) (lf 3350935)) (node (lf 954862087250813074) (lf 2039977) (lf 139103322218701) (lf 136349643374616)) (node (lf 53328528793617) (lf 12953460897) (lf 66528037642313) (lf 11677679662)) (node (lf 8486285992611741450374) (lf 7315529805) (lf 2007157) (lf 138552290541646)))) (node (node (node (node (lf 1597579) (lf 917605) (lf 1597579) (lf 1597579)) (lf 96218878664843) (lf 114912858300559) (lf 2039929)) (node (lf 113809185431691) (lf 106114751783057) (lf 14966907031) (lf 3309933)) (node (lf 10268876937) (lf 103366643826842) (lf 123710025212065) (lf 138548935098396)) (node (lf 123708011454617) (lf 1876169) (lf 131407411962059) (lf 12483166266))) (node (node (node (lf 13355901063) (lf 16241279088) (lf 13355901063) (lf 13355901063)) (lf 4094042157) (lf 62128917192781) (lf 139104664395965)) (node (lf 97316510998665) (lf 133602810945683) (lf 14564368537) (lf 105562780467216)) (node (lf 102814874558603) (lf 95509714830349899516968988) (lf 860261) (lf 16643981342)) (node (lf 434217) (lf 5973286983) (lf 130307900154029) (lf 138551351017536))) (node (node (lf 10403029131) (lf 26391433527334) (lf 50033483997203) (lf 3195173)) (node (lf 12013756563) (lf 1466535) (lf 50033282596890) (lf 95667712540696)) (node (lf 8117414157133615939724) (lf 139100905906333) (lf 131407143526567) (lf 917539)) (node (lf 1368103) (lf 50033081294923) (lf 1990771) (lf 16644595832))) (node (node (lf 95118293082253) (lf 35737416622125) (lf 14832836821) (lf 3260741)) (node (lf 17044108140563) (lf 16711590041) (lf 139103053652125) (lf 10940022812)) (node (lf 53328528777241) (lf 614467) (lf 136904835915945) (lf 126455514972206)) (node (lf 11879653543) (lf 14832738507) (lf 112434528969722038816768052) (lf 15704342618)))) (node (node (node (node (lf 1105927) (lf 16644874360) (lf 1105927) (lf 1105927)) (lf 129204227498123) (lf 8781650092566125297862) (lf 136905641238745)) (node (lf 113811198697611) (lf 797232803100295312) (lf 118761350283414) (lf 3162487)) (node (lf 14563877001) (lf 35738222026805) (lf 1013431976714764448) (lf 12885426206)) (node (lf 1008911880453062808) (lf 1026937276964864194) (lf 1071986469458493610) (lf 12885450816))) (node (node (node (lf 13745036271623) (lf 138554706460786) (lf 13745036271623) (lf 13745036271623)) (lf 12684992683) (lf 114912858316945) (lf 139104060407996)) (node (lf 7674638247921714299016) (lf 133603213598867) (lf 16711885001) (lf 9664413712)) (node (lf 102264984453258) (lf 139101174472891) (lf 1908965) (lf 12483584058)) (node (lf 827445) (lf 14027399367) (lf 1135037413527748780) (lf 1597530))) (node (node (lf 11476787339) (lf 97318524510351) (lf 14295916691) (lf 3211559)) (node (lf 15944596496403) (lf 11946737814) (lf 68725987057755) (lf 113259898847256)) (node (lf 18144022470681) (lf 9298023808193998979228) (lf 1071984270166999206) (lf 16644333688)) (node (lf 11745435815) (lf 129206509478091) (lf 134706483716307) (lf 123159127523406))) (node (node (lf 918828891648401546) (lf 35737416622097) (lf 14832803989) (lf 3211591)) (node (lf 10268893319) (lf 16711491737) (lf 1135030266232406172) (lf 10469531676)) (node (lf 35736342700049) (lf 1663171) (lf 1049465172316979368) (lf 136351119769646)) (node (lf 1450153) (lf 15906513101) (lf 139104664576213) (lf 16912449626))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 15033303136) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 15637749897) (lf 8707854109071898132620) (lf 9150688575524852891828)) (node (lf 43433863553039) (lf 62126769446953) (lf 14564352151) (lf 3318163)) (node (lf 1253401) (lf 32989308600346) (lf 1843297) (lf 10469810204)) (node (lf 106113677893785) (lf 827477) (lf 59380809154602) (lf 113262180548666))) (node (node (node (lf 9597689991) (lf 133056342933606) (lf 9597689991) (lf 9597689991)) (lf 6862972516324592599178) (lf 8781650092016033906830) (lf 2072701)) (node (lf 927837190414786694) (lf 63225878437907) (lf 53332287332377) (lf 3219847)) (node (lf 50029725442067) (lf 68723570860085) (lf 63229100089443) (lf 15033171998)) (node (lf 417827) (lf 13490512007) (lf 62129722712141) (lf 12885729344))) (node (node (lf 110511187370119) (lf 15906250925) (lf 123709085524113) (lf 3187075)) (node (lf 3025491222364862709779) (lf 7852236853) (lf 136904298930377) (lf 9664593936)) (node (lf 121508719730843) (lf 139100906021021) (lf 7047274535) (lf 13825761358)) (node (lf 1417385) (lf 15638077641) (lf 16040911023) (lf 15436636262))) (node (node (lf 7453250302387237781643) (lf 131403384971407) (lf 7852433491) (lf 3326259)) (node (lf 99516339626131) (lf 1581209) (lf 68725987057693) (lf 128653061865496)) (node (lf 35736342749209) (lf 4362469408) (lf 66528037642343) (lf 11677491246)) (node (lf 15503581351) (lf 927853687049044106) (lf 134156727894194) (lf 13825343566)))) (node (node (node (node (lf 1597575) (lf 15435874405) (lf 1597575) (lf 1597575)) (lf 90067113590792198824411146) (lf 43985767284750) (lf 991335)) (node (lf 43432789794823) (lf 97318524526737) (lf 14967005383) (lf 3342697)) (node (lf 84122774184073) (lf 102816351084699) (lf 53332488618016) (lf 10469900316)) (node (lf 123708011454621) (lf 1745091) (lf 130307900334283) (lf 15369453626))) (node (node (node (lf 11208351879) (lf 133056611369066) (lf 11208351879) (lf 11208351879)) (lf 8633913991695749628042) (lf 62128917192783) (lf 68726725247036)) (node (lf 2951695242168969052172) (lf 16308936883) (lf 12691900403601361141784) (lf 10939924496)) (node (lf 50031738740763) (lf 68723839311917) (lf 8929260084949279064226) (lf 15704342558)) (node (lf 1466531) (lf 15503777927) (lf 110016824868412175078228012) (lf 12885819456))) (node (node (lf 900812294652502150) (lf 8707709976289488486540) (lf 1008921229322158224) (lf 3326221)) (node (lf 10403111059) (lf 1482901) (lf 50583642456138) (lf 85772107743256)) (node (lf 6936696433977169445004) (lf 139101174472877) (lf 128108608643271) (lf 15435874339)) (node (lf 1876141) (lf 15638012041) (lf 62129655578672) (lf 1597552))) (node (node (lf 95117487743115) (lf 1071953480082833550) (lf 14832804051) (lf 3178821)) (node (lf 954862087519248530) (lf 2039961) (lf 123709890863261) (lf 138548666662936)) (node (lf 53330676293663) (lf 106115489988768) (lf 66528037642281) (lf 123156980039726)) (node (lf 3288670247) (lf 5436448781) (lf 68727597867123) (lf 15033172058)))) (node (node (node (node (lf 1335443) (lf 1876080) (lf 1335443) (lf 1335443)) (lf 129204361732267) (lf 131405666967751) (lf 8121131113)) (node (lf 96216999387271) (lf 106114751766673) (lf 122060287918278) (lf 3285391)) (node (lf 119307280490633) (lf 103366643761306) (lf 123709890961617) (lf 1335326)) (node (lf 123708011454609) (lf 1745101) (lf 131407411962027) (lf 133053390143546))) (node (node (node (lf 13356032135) (lf 16643981424) (lf 13356032135) (lf 13356032135)) (lf 7315267629) (lf 62128917192777) (lf 139104597410012)) (node (lf 114910844559497) (lf 12550824083) (lf 15101272265) (lf 9664225296)) (node (lf 85772310036618) (lf 106115557187765) (lf 893029) (lf 16912449566)) (node (lf 827433) (lf 5973352521) (lf 139104127393965) (lf 13825065027))) (node (node (lf 11476770955) (lf 26391433527310) (lf 63228026183699) (lf 3309861)) (node (lf 14161240211) (lf 1466519) (lf 1810525) (lf 102264782405656)) (node (lf 8117414155484147122316) (lf 7084401006900703232156) (lf 127008828350631) (lf 1335408)) (node (lf 56628003282983) (lf 58829174317131) (lf 7852679251) (lf 16912449603))) (node (node (lf 112710479126669) (lf 62125695688749) (lf 16443449557) (lf 3293509)) (node (lf 17044108140551) (lf 12953395353) (lf 1135030266232471756) (lf 95667980976156)) (node (lf 35736342732817) (lf 680003) (lf 128108608430249) (lf 128654538260526)) (node (lf 1384615) (lf 15906480331) (lf 139104933028083) (lf 917594)))) (node (node (node (node (lf 2617319431) (lf 16912449637) (lf 2617319431) (lf 2617319431)) (lf 102816082649227) (lf 8191291231262545068174) (lf 16712114409)) (node (lf 113811198697607) (lf 864788446912512144) (lf 122060287819926) (lf 3252619)) (node (lf 7969714099905612644488) (lf 35738222026797) (lf 1013431976714698912) (lf 548894)) (node (lf 1008911880453062800) (lf 1630279) (lf 1062978719843958954) (lf 13087801408))) (node (node (node (lf 22541666164743) (lf 138555109113976) (lf 22541666164743) (lf 22541666164743)) (lf 11611234445) (lf 123709085573321) (lf 1139544861982818492)) (node (lf 7674638256168252850316) (lf 8929061900174174208146) (lf 14564270233) (lf 123154966773776)) (node (lf 3394471143134332141588) (lf 103916399665309) (lf 1941733) (lf 12885426211)) (node (lf 10773348927599370633250) (lf 14564270279) (lf 16040943847) (lf 15033172035))) (node (node (lf 13624270987) (lf 131403519221931) (lf 133604958691475) (lf 3162411)) (node (lf 29138736029715) (lf 1581237) (lf 53332555816989) (lf 10201284632)) (node (lf 18144022470673) (lf 1581121) (lf 1044962122311188646) (lf 16912449571)) (node (lf 127005338443943) (lf 113813212455051) (lf 134706483716275) (lf 13825253454))) (node (node (lf 1171471) (lf 62126769446959) (lf 16443416725) (lf 3293511)) (node (lf 10268893319) (lf 1116998272785121432) (lf 1135028616360984732) (lf 13087506460)) (node (lf 53328528744465) (lf 1728707) (lf 1117020815994978472) (lf 138550143057966)) (node (lf 11879653513) (lf 14027432077) (lf 139104664576181) (lf 15033213024))))) (node (node (node (node (node (lf 1138823) (lf 133055940280416) (lf 1138823) (lf 1138823)) (lf 1400875) (lf 1695823) (lf 9298262528114529304756)) (node (lf 25840603750411) (lf 62126769446929) (lf 14967054535) (lf 3342691)) (node (lf 144128933447761928) (lf 32438948806682) (lf 53332555800657) (lf 15369207836)) (node (lf 123705863938201) (lf 11953940565911115726914) (lf 58830449360938) (lf 12482986042))) (node (node (node (lf 11208302727) (lf 136354877866086) (lf 11208302727) (lf 11208302727)) (lf 8633913991695816810658) (lf 1712209) (lf 68727262249052)) (node (lf 927837190347636870) (lf 11289920812058490978322) (lf 66526963769417) (lf 83572547584016)) (node (lf 50031738724379) (lf 68723570860077) (lf 106994141352965631956762658) (lf 827422)) (node (lf 811043) (lf 15503843527) (lf 68727060930637) (lf 15369502784))) (node (node (lf 92919001391241) (lf 12684992653) (lf 1008921229322191048) (lf 3293443)) (node (lf 10403094675) (lf 1482931) (lf 123709622395033) (lf 133050571571216)) (node (lf 121508719763613) (lf 106115557138589) (lf 6913024039) (lf 1335386)) (node (lf 1482921) (lf 14027399305) (lf 16040714415) (lf 15704342595))) (node (node (lf 1155085) (lf 792729753094504590) (lf 5704933397) (lf 3244349)) (node (lf 99516339658901) (lf 2040001) (lf 139103322218709) (lf 10201464856)) (node (lf 53328528793625) (lf 12953559217) (lf 62129454243913) (lf 13087653934)) (node (lf 127005338427527) (lf 1053954476615417994) (lf 134156727763122) (lf 133054732320846)))) (node (node (node (node (lf 1204363) (lf 15436914790) (lf 1204363) (lf 1204363)) (lf 90068884532266470469812234) (lf 43435675926542) (lf 942183)) (node (lf 43433863667727) (lf 106114751783081) (lf 14967005335) (lf 3178861)) (node (lf 10268893321) (lf 846779546229620890) (lf 53332220182560) (lf 133051376877596)) (node (lf 106113677861009) (lf 1679561) (lf 130307900334251) (lf 126456320278586))) (node (node (node (lf 13355835527) (lf 136355146301546) (lf 13355835527) (lf 13355835527)) (lf 1417261) (lf 53331750412305) (lf 139104664527069)) (node (lf 2951695242168969052168) (lf 102816485367955) (lf 15101272277) (lf 95667175669776)) (node (lf 50031738707987) (lf 68723839311901) (lf 8929278099347788546210) (lf 917534)) (node (lf 1859747) (lf 8486430125394151096454) (lf 139104127639757) (lf 133053792796736))) (node (node (lf 1138699) (lf 1433647) (lf 1008921229187940496) (lf 3326229)) (node (lf 12013723795) (lf 2007221) (lf 50583642456090) (lf 10200793112)) (node (lf 8117288054694580748428) (lf 139101174472861) (lf 131407277777095) (lf 15436374118)) (node (lf 1876149) (lf 8560262142083443769480) (lf 62129655382064) (lf 16241942642))) (node (node (lf 95118293049483) (lf 1071952929991475342) (lf 16443416787) (lf 3195205)) (node (lf 954862087519273109) (lf 12953493657) (lf 139103322218653) (lf 10469228572)) (node (lf 18143888220177) (lf 1597507) (lf 108807751456828358694338600) (lf 11677769774)) (node (lf 3288670217) (lf 7315628109) (lf 68727597867093) (lf 1876058)))) (node (node (node (node (lf 1597587) (lf 16242221170) (lf 1597587) (lf 1597587)) (lf 102815948431499) (lf 114912858267791) (lf 8121032793)) (node (lf 113809185431687) (lf 106114751733905) (lf 999917878626533526) (lf 3309941)) (node (lf 14563877013) (lf 102816283967642) (lf 123709890961569) (lf 11677319198)) (node (lf 864779649611399312) (lf 1876173) (lf 1071986469458690250) (lf 136351925076026))) (node (node (node (lf 7305658333200028598407) (lf 16912449648) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 7315365933) (lf 62128917192721) (lf 139104597409980)) (node (lf 6493974569610265067656) (lf 16308986035) (lf 16711950553) (lf 13087408144)) (node (lf 102265051635858) (lf 106115557187757) (lf 958565) (lf 11678277678)) (node (lf 434221) (lf 5436416009) (lf 1135037413930598604) (lf 13826023502))) (node (node (lf 13624254603) (lf 26391433494542) (lf 12470512450370236071954) (lf 3326245)) (node (lf 14161436819) (lf 1368215) (lf 53332555817045) (lf 105563317338136)) (node (lf 8117414157133615890572) (lf 9298023808194401697964) (lf 131407143297191) (lf 16241680498)) (node (lf 56628003266567) (lf 58829979639883) (lf 64329148424243) (lf 16913031292))) (node (node (lf 112711552868493) (lf 35737416622121) (lf 14564368533) (lf 3342661)) (node (lf 10268893331) (lf 16711688361) (lf 1008927826794610844) (lf 102265050841116)) (node (lf 53328528777233) (lf 811075) (lf 136904835670185) (lf 11677859886)) (node (lf 11342766217) (lf 13758980237) (lf 136905641320661) (lf 16241279066)))) (node (node (node (node (lf 4764803079) (lf 16913309820) (lf 4764803079) (lf 4764803079)) (lf 129205167055019) (lf 8781587041621250719886) (lf 16712114393)) (node (lf 783705509597364358) (lf 864788446778294416) (lf 122059885166742) (lf 3309943)) (node (lf 1269787) (lf 35738222026781) (lf 1013431976446263456) (lf 1597470)) (node (lf 1008911880453030032) (lf 12027736542807803314182) (lf 1071985919098699946) (lf 113262583201856))) (node (node (lf 22541666230281) (lf 15906218155) (lf 114912858284177) (lf 1958111)) (node (lf 7674638256168252850312) (lf 4094074931) (lf 16711884953) (lf 15369109520)) (node (lf 3394471143134332141580) (lf 139100906021045) (lf 2007269) (lf 12886237248)) (node (lf 1384611) (lf 15638012103) (lf 16040943823) (lf 15033983072))) (node (node (lf 11476885643) (lf 97318524477583) (lf 16309182611) (lf 3326251)) (node (lf 10182981059645553156114) (lf 1482905) (lf 68725718605853) (lf 123155503644696)) (node (lf 35736342749213) (lf 4362567728) (lf 1071984270166769830) (lf 16912769148)) (node (lf 11342766215) (lf 129206375243915) (lf 134706483585203) (lf 15369617486))) (node (node (lf 43431850270727) (lf 62125695688721) (lf 9003002018649834406036) (lf 3162451)) (node (lf 1253527) (lf 1531963) (lf 1843423) (lf 113260167282716)) (node (lf 53330676293657) (lf 1859779) (lf 1925227) (lf 105565599039546)) (node (lf 15637815465) (lf 15906611405) (lf 139104933028053) (lf 15369764960))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x20fe35e827f0ed9 0x1d8a420c5350b59 0x1aca421c27f050e 0x211642186af04fa) (w 0xe6a423c42d0811 0x21142e848498786 0x213604082549097 0x1b8a427c27b06c9)) (q (w 0xc7c1b148518956 0x201425586e690a7 0x16c04f4855906a 0x216621d842090af) (w 0x214641388511001 0xc4a42dc28706c9 0xf0c265485d823e 0x2186294855890bf))) (q (q (w 0x143a431c4bd0735 0x10dc360486582da 0x7d416d48679046 0x21ae15c801890d3) (w 0x108a436c1f90af9 0xfc4424486f8056 0xe6a439c42310e3 0xe6a43ac43b087e)) (q (w 0x1a743484877880a 0x16b61c385ad0ce2 0x143a348c21f04dd 0xadc1884879884e) (w 0x21f613e836490f7 0x21fe3fa84dd0e19 0x143a440c31f0e19 0x1272441c43702fa)))) (q (q (q (w 0xa74126488581fa 0x16c04d809300a2 0x21ce4398424853b 0xa76008829d03a1) (w 0x212a443c1e11045 0x82c12a484b8aca 0x5b40b486bc9113 0x6b415d80189117)) (q (w 0x1fdc29487f0911b 0x198a447c60b0c1a 0x6f415386510d46 0x2246190835e8cc7) (w 0x94a449c2cf0c11 0xc94314489584fa 0x15b42e648978be2 0xf0c24e489984f2))) (q (q (w 0x1742cd489b8776 0x155c24e489d84d6 0xc6442e489f8c82 0x8ec11f863690bb) (w 0x228e19083609143 0x7942ad48a582da 0x22a62fa85e6914f 0x22ae3d983390f31)) (q (w 0x1dfa456c2ef03a1 0x22ae455834f068a 0x1d1e3dd87470031 0x22be3af87d70031) (w 0x1cfe3ce873f0031 0x22c63a487bf0031 0x1cee3c1873b0031 0x195c1c3864b0ced))))) (q (q (q (q (w 0x139c21e839a9167 0x22d628d851f09d6 0xe6a45bc3a70835 0xdb245cc4eb09ce) (w 0x22ee1a6863b048a 0x218a456c2f51159 0x79413448638966 0x14fc1aa8636917b)) (q (w 0x22fe0e681cf0a7a 0x4da460c5c70c81 0xe6a09bc139001e 0x1d2c00c41398872) (w 0x230e15083028e97 0x231629e853f0c69 0xd34463c28b06d9 0x232e0f282da9193))) (q (q (w 0x22b640f875f1159 0xe1a466c28b03a1 0x14fc31b48cf8cda 0x1d7c0e848d18a7a) (w 0xd341b6475f903e 0x6f4325865691a7 0x195e02c826e8c97 0x190246ac89f05b5)) (q (w 0xa3c46648d789fe 0x236629f85e4919b 0x17c18848db8a72 0xb6a46fc31311bb) (w 0x9a2470c1a9035a 0xdf424f48e3843e 0x87c2cd48e586f2 0x23a630587ae91cf)))) (q (q (q (w 0x17d42f248eb8f62 0x23be294859891db 0x188a478c5010c81 0x233446948f38bea) (w 0x1ffc405876d03a2 0x17404f47498e92 0x157a466c4230836 0x9ba469c1e50b8a)) (q (w 0xc7c38948f583ca 0xc7c38448f78642 0xc7c3ca48f98f1e 0xcbc3be48fb8e1e) (w 0xdfc2b048fd8dea 0x195c18a48ff86f2 0x6232bc63f043a 0x62480c7370ece))) (q (q (w 0x62470c8e511c2 0x178a3a2c7b70e8a 0x552481c5390a7e 0x1262482c4f306a6) (w 0x2426259890788b6 0xc42485c1a903d5 0x113a486c3350552 0x108c21283c307e2)) (q (w 0x202c26f87ec921f 0x9242cd49118e06 0xfec2dd49138476 0xe5422749158a7a) (w 0xcbc1b049178722 0xca410583049233 0x15402d80b69237 0x247e2d18582923b)))))) (q (q (q (q (q (w 0x189a490c3a9006d 0x80c1e749238b46 0xd661658358924b 0x249e21b827f0b9d) (w 0x24a616382cb0625 0x962495c3290c59 0x82c12c492d840e 0xc5c11d8228925f)) (q (w 0x1a8c32149318626 0x24ce0de80050ca2 0x1249ac3290c55 0x18b2321c6450c86) (w 0x8e411546458b46 0xc640ac8360926f 0x24ee13883629273 0xd9249ec31906c1))) (q (q (w 0x82c3bd493f84e2 0x168431649418f2e 0x6bc29c852c9287 0x17c030859e8a5b) (w 0x16c02e859e928b 0x252618f8360928f 0x17424a5c47909ed 0x16842e7494d84fa)) (q (w 0x254613f8254929f 0x9aa4a9c4750c09 0xd8a4aac23b0482 0x11e431d49578632) (w 0x19b4351867e92b3 0xc5c0d589308cdb 0x24c61e580c08cff 0x256e3bb827b0d89)))) (q (q (q (w 0x256a4aec24f04fa 0x12bc1cd495b908a 0x257e24f84990742 0x258625a83a10939) (w 0x242a4b1c5a30b9d 0xe9c212496583ea 0x170c45b49678b86 0x25a61d0839a916f)) (q (w 0xe6a4b5c3290df1 0xd420e496d88e6 0xd424e496f805a 0x25ce1de849892e3) (w 0x25d625784b50735 0x127a4bbc24106a9 0x13141cd49798752 0x25f60e282fc92f7))) (q (q (w 0xe6a4bfc20b0efd 0xb3c303498188da 0x105432049838c46 0x261e2b285cc930b) (w 0x262631182030af5 0x4e24c5c5a30b95 0x259416d4139887a 0x1b643688018931b)) (q (w 0x17142e0852a8da3 0x18cc1688608931f 0x1264236851a9323 0x6fe0df80189327) (w 0x146a4cac2b705b5 0x17424cbc51f07f2 0x9fc12b49998aca 0x267615b83169337))))) (q (q (q (q (w 0x173a459c8b30379 0x17ac315499f8862 0x146a4d1c6231343 0x18d24d2c51d0786) (w 0x17d431a49a788ea 0x26ae26f862c9353 0x13ea295c5390a55 0x143a27cc4f9072a)) (q (w 0x218c44244fb886e 0x26b623c85e2910b 0x26be2bb84bb0c45 0x188a4d8c46d0736) (w 0x25cc24f49b38406 0xfe420080ba92e7 0x23be2de88ee936b 0x26de08081030031))) (q (q (w 0x17a24dcc4d50a15 0xc8418149bb856e 0x654221851c937b 0xf141dd855e937f) (w 0x270e29485e29383 0x18124e2c4b70931 0x11224e3c2c90bbe 0xe4428c851b0316)) (q (w 0x10b420549c9872a 0x27362d185809397 0xa601483c10099 0x4b426849cf8402) (w 0x131c261839a93a3 0x25ee260897a93a7 0x27561eb812309a1 0x143a2c3c3d70b0d)))) (q (q (q (w 0x57436649d7885e 0x9402649d98d4e 0x127a4edc0c1017a 0x13424eec503074e) (w 0x16421049df89b6 0x21141b249e180c2 0x2796306877293c7 0x15f24f3c2b70bc9)) (q (w 0xb4c2f249e98bee 0x27b621685ca93d7 0x158c3bb84ff0eda 0x1684294863f0ab2) (w 0x27c626d862693df 0xe6c2f585fb0efa 0x13fc1d185e30eda 0x1da43b589ef091a))) (q (q (w 0x16641f083df0b42 0x18fc3b387710b3e 0x10bc20549ef8a52 0x10224fac08313e7) (w 0xc6418a49f7884e 0x27ee258849a93f3 0x26224fec1670a1d 0x27b24ffc5f70962)) (q (w 0x16843bb8a018aca 0x281626e850a9407 0x1dea503c1670e2d 0x270c4ff4a098c1a) (w 0x88c4ce49ff8bee 0x13fc501876c9417 0x1dec3b985030ed2 0x16ea501c77113fe))))))) (q (q (q (q (q (q (w 0x27bc2f1821b0bf6 0x27be1ca87710a52 0x142a506c42b0a1d 0x27bc5014a0f8956) (w 0x280e26d850a93df 0x1d8a508c2e70ec5 0x281c0b686d305ca 0xc640aa86f49427)) (q (w 0x2856313862909be 0x1dcc50bc5f71411 0x1db250dc5e31433 0x27c6280876b13e2) (w 0x167c446823f0449 0x126a50ec63f0bd2 0x287e28189b7075e 0x179a510c0cd1319))) (q (q (w 0x14a43b982b9142e 0x1d9c4f78019143a 0x27c41f24a178e6e 0x178c2f585fb0efa) (w 0x1d9c4f78a170b1a 0x1bd22c6c3950b42 0x1dc44ff49ef868a 0x27fe4f2877a93e3)) (q (w 0x282233bc677070d 0x156a4f8c77313e2 0x7144f48559006a 0x14a42f185fb0b76) (w 0x16344f889e9872a 0x19022c6c7710c7e 0x5fc1b049f18b7e 0x262250ec321142f)))) (q (q (q (w 0x136c2844a238982 0x289e2c48640944b 0x88c4464a298bc6 0x15c0308a149457) (w 0xca40938302942b 0x28be21385ca945b 0x28c624a80330931 0x142a519ca270bd1)) (q (w 0x4b44de4a3582fe 0x1084017841a946f 0x163450c8a289473 0x28ee3b889889433) (w 0xd82500ca010ef5 0xc443b04a3d91fa 0x290611f85ba947f 0x645208a150b3d))) (q (q (w 0x16843b38499019e 0x16f44f4858d072a 0x11d42f587370ee2 0x1df42f4847908fa) (w 0x286429485e30bf6 0xebc24a458d8ed6 0x17ac31349e99462 0x28663be85e3142b)) (q (w 0x1abc21b816b0a19 0x28e400c80930e2e 0x28e63b387370842 0x2862520ca150bcd) (w 0x1df426d85a1144e 0x1d9c2c6839b0b5e 0x10b42e74a198ee2 0x290e2508508944f))))) (q (q (q (q (w 0x2802522c7711312 0x744281876905d6 0x16cc2d08737055a 0x16341cd87730eee) (w 0x280650c87710ece 0x290250cc4a10a15 0x1df42d084db1402 0x1d9c2c6839b0b5e)) (q (w 0x12dc4c44a018ee2 0x1462523ca091483 0xb243048a49896e 0x28043b68a290ee2) (w 0xe6c2d783ff07f6 0x28cc2c687710ece 0x28ce17581d09453 0x13fc5144a4b8bf2))) (q (q (w 0x28063b58a010eda 0x28a62b981e10ab5 0x17a416481d10c12 0x280429485bd0bc6) (w 0x16341cd85af0b66 0x16363b387710e6e 0x16242f285df1489 0x1da42168a150c82)) (q (w 0x1ddc2c685a113e2 0x28e622f8a389403 0x28fa522c12d099d 0x1b4a51fc3190642) (w 0x136c5004a4d85da 0x2622500c5af0efa 0xe6c2358a4f88de 0x16343b387711402)))) (q (q (q (w 0x294618a87609403 0x16fc529c9ed0ed1 0x295451c8a5294ab 0x16bc1fd877d09b6) (w 0x1dec2b2858d0b42 0x1dcc3bb876d1402 0x280422c839a9403 0x28062c687670ee2)) (q (w 0x1634237846b1475 0x1d9c1fa839b13fe 0x28063b58a010ee2 0x28e61ff83fb0a31) (w 0x294e22c84b70736 0x293e1cd897b149d 0x1d9c2c68a531401 0x6443694a018ee2))) (q (q (w 0x1dcc5008a0894a7 0x29561e884cc9403 0xe6c4c485b31495 0x18343bd84590902) (w 0x16343b387710e6e 0x1d8a500ca010ee6 0x295e0ac816d06da 0xb6a52cc42d0a11)) (q (w 0x190252dc5610066 0x297e5008a5d8b7a 0x15643b4856313d9 0x1792530c48d0a06) (w 0xe1a531c5f9055a 0x168453046718ce2 0x1ddc50085bd0a52 0x1db22c6c58d14be)))))) (q (q (q (q (q (w 0x163652f858d09fe 0x1582500c3ab0ac1 0x1332436c55910da 0x47c2674a5f89b6) (w 0x29961ef859c94c3 0x1422533c42d1485 0x1df42fa863509aa 0x27a4250858d144a)) (q (w 0x1ddc3b4842d0ece 0x30c2674a258b7e 0x29ae26d850c94d3 0x28963b58a250c81) (w 0x1db425b89f113d1 0x179a512c767144a 0x4b41834a6d8c3e 0xa84515876114df))) (q (q (w 0x1d9c1d7849b14da 0x81c3b587170a06 0x29b401a849a9457 0x2842538c2b7132a) (w 0x1d8409683050642 0x1dac38b8a2b14e2 0x86c5254a11840e 0x284424489b71312)) (q (w 0x1d9c3b887370b36 0x29b2244c63f0b1a 0x287e50f80190572 0x287c53889d10ec1) (w 0x12241e883df136e 0x1c5c3b3873709b6 0x122627f876d0ed6 0x26a44c484d51485)))) (q (q (q (w 0x1dc4244877d0bea 0x140c3b4842d0b1a 0x28943bb84ff0eda 0x12263b887670736) (w 0x10c428e818b0d5d 0xab42f34a1f884e 0x3fc2654a2b8bf2 0xe1a521c495093e)) (q (w 0x136c3b546758cea 0x17a416486089497 0x12244ff4a6d8bc6 0x29c60b883608913) (w 0x142a539c2350b59 0x29de38b8a7582ce 0x1c5a53cc4b713d1 0x20c2054a7b82da))) (q (q (w 0x48c4f7876094fb 0x20c20649ef825a 0x19b6336838694ff 0xebc2cd800707c9) (w 0x1d9c16a89fb1422 0x179c31f83950b1a 0x289428184890bee 0x28461e889d093f7)) (q (w 0x13541a189130ec2 0x18fc2c689a90c6e 0x179c16381d10e2e 0x17dc51284b11366) (w 0x12263b887370912 0x122624489fb0ef9 0x1daa4fdc12709a1 0x1d8a244c9ff0912))))) (q (q (q (q (w 0x27242248195147a 0x146c0ac8519072a 0x11fe074847e944b 0xf9251ec4af13d1) (w 0x16642cb8a8180c6 0x2a1627386349507 0x135426d86350ef9 0x2a2645c8634950f)) (q (w 0x2a041d5c3ab10d5 0x178c1ca85f710da 0x892540c0630bd2 0x2a02545c3090476) (w 0x2a063b387710e6e 0x29b4546c4ff1491 0xe6c1f983f10c76 0x2a2c3b387711502))) (q (q (w 0x17a42de859700c6 0x163424488ef0a52 0x211c3b44a818e6e 0x21b41ce877707a2) (w 0x1cdc43683ab0ee2 0xeae03187670ee2 0xeaa547c3a70929 0x178c2f488ef0bee)) (q (w 0x16f42c685290b2e 0xeae540876d0912 0x21aa540c39d108d 0x18742ac855b006a) (w 0x2a2c2f1863b14da 0x1cdc47785e900c6 0x1d9c1d5839b07e6 0x163429485970ee2)))) (q (q (q (w 0x1dea1d5c4890b7a 0x1dc42ed89e51482 0x7d40f544898756 0x29244ff41eb85b6) (w 0x16342ce83f307e2 0x11641cd84890c7e 0x21ae3b887670756 0x1bd4524c123099d)) (q (w 0xb6c01a81ea9523 0x2a4438b41eb893a 0x2a4e25b89fe9523 0x1dc43b985df148d) (w 0x2a561ce840c948f 0x28ca0f5c63f03d5 0x17e40f589b70436 0x1dc439b860d0ef6))) (q (q (w 0x2a4c0f5c7730ece 0xeac4358a470bca 0x20c35744898912 0x14b61bf852c8e6f) (w 0xaf2295c1af0a55 0x14fc30242bd835a 0x181e29f86068c0b 0x1182297c1af0a5d)) (q (w 0x6ac112446186fa 0x89e0d58226844b 0x8a2115c1ab0455 0xdec1f242298356) (w 0xebe1bc83ae87cb 0x224a301c53f0c05 0x14fc304486b8a7e 0x8b60d5822c8c13)))))))) (q (q (q (q (q (q (q (w 0x16e21f3c37b07cd 0xdec1f145b98a7a 0xfa61bd83e887c7 0x15e2438c37b10e1) (w 0x14ec2bd45798a76 0x15f629d857c8af7 0x16da2ddc53d0b75 0x140c45b45b78a7a)) (q (w 0x22de1ae895a9127 0x24da4a9c53f12a5 0x6bc4c749378356 0x263e29f89c692b7) (w 0x2a2a4c8c4791321 0xdc41cf49b7835a 0x83e0d1820e873f 0x17ca2b7c5330add))) (q (q (w 0x69415345f38a6e 0x16ae29a85aa854f 0x83222bc37508ad 0x6840ec420d8346) (w 0x69e0d3852683b3 0x2412293c0f91211 0x140c4bc490580f2 0x258627f89609213)) (q (w 0x198a45ac5011169 0x13a44e44663834a 0x257e472895e92f3 0x124d8c1c91361) (w 0x192400246478c8e 0x192632881bc800b 0x6f2328c6530379 0x19bc1c341bd8caa)))) (q (q (q (w 0xe1e33983868ca7 0x184232ac69f0c21 0x1a6c308466f8d42 0x19ce35186788c23) (w 0x197232cc6a30cb1 0x1a8c308465d8d46 0x194635286508c23 0x19c2329c6a50ca5)) (q (w 0x1a541c346718d3a 0x19e6342867c870f 0x19d2323c6850c8d 0x19ac32646758d0a) (w 0x193e335864e8c9b 0x198232fc66b0cbd 0x19ac33246618cd6 0x19a633586688ccb))) (q (q (w 0x62002c66b0009 0x70c00c41a98352 0x6be0d780188387 0x620d5c1ab0031) (w 0x70400c41ad835a 0x19ae3a080188383 0x6233ec7150031 0x1d5c00c46858e9e)) (q (w 0x1a6e3aa80188d2b 0x6234ec6f30031 0x1d4400c469f8eb6 0x6635680188d43) (w 0x742005c00b03a1 0x540e840118022 0x7463a181d0802b 0x69e2988377034d))))) (q (q (q (q (w 0x14aa351c7c10e95 0x14e429746a586fe 0x1ab629c895a8a5f 0x2642379c46f131d) (w 0xdfc0d747158a7e 0x19ae1b7866a835f 0x16e20e8c7c103a1 0x1c7c33e474187f6)) (q (w 0x1a163e286848cfb 0x1a6a34ac7cf0d29 0x1bf434e469b8f9a 0x1a7e3e9869e8d3b) (w 0x62350c7c90d41 0x13fc4af40198d6e 0x1bf60b589d68d6f 0x19023a1c37d1361))) (q (q (w 0x6b2244c4ff0912 0x12223a5c0d7075a 0x286a244c4ff14ba 0x1d3e24487670a56) (w 0x16842d18a890ef9 0x1dc43b385650b96 0x293c3bd84890eea 0x1dc41cd846f0eee)) (q (w 0x146421387730ece 0xe6c3a7846d08d6 0x1bd23a7c7670ee2 0x6b23a8c4df031a) (w 0x1bd23aac0110016 0xf5c2664757824e 0x27fc25b8a3a8eb7 0x13b449a86f48f83)))) (q (q (q (w 0x10e42e4493589aa 0x189c2d1877692b7 0x1df42f5877509aa 0x12243e089ff0bea) (w 0x146421c89e892bf 0x12dc3a7876712be 0x17c114495f93fe 0x24068898c931f)) (q (w 0x26c602f81349323 0x35433f49c78626 0x217426749c9801e 0x1df4228876b0c56) (w 0x24d43b0485d89aa 0xd8a42ec77d10ba 0x256c32049358642 0x27fc2fa885d0a32))) (q (q (w 0x177c2f584890e9e 0x1d3e54987c112be 0x1bd426a89d50e2d 0xf5c26947c189da) (w 0x256e23689ac90bb 0x257e2f2846f0bd1 0x27323a7c4ff0e9d 0x1da43bb89ad87ae)) (q (w 0x1dac3ba86410b86 0x139c4ad85230efa 0x1df44e6877693af 0x148c2c085a1150a) (w 0x101c512458187ae 0x28ce1ce84089437 0x160423a85fb1435 0xe6c4eb87750ed6)))))) (q (q (q (q (q (w 0x12243a787670ee2 0x286e2e186408b03 0x1d3c2c08a3b8ed2 0x189c3a888428b03) (w 0x291e3b587518b9e 0x17ec4eb84751449 0xe6c3a785810bc6 0x289624487670ee2)) (q (w 0x1ddc35785a3148d 0x1df42138a250882 0x11d42fd85190a36 0x1dd42c085e30bd6) (w 0x1d9c3b8839b13ae 0x16e22c0c4890e9e 0x2a14512c6390492 0x1df426f84cc948f))) (q (q (w 0xf5c4bc8a470dea 0x286c4eb87750ed2 0x1144235846f0ed6 0x1d9c3b8839b0b02) (w 0x192a2c0c4890e9e 0x23f41b149d7865a 0xca44d54a4f908a 0x2a161a5836c9357)) (q (w 0x1bd4544c4df13a9 0x160627f85809517 0x1c5a39bc7370815 0x267a549c6af14fa) (w 0x267e0c586af108a 0x179a54bc43114f9 0x80c2be4a998c12 0x110c0c5851c9537)))) (q (q (q (w 0x287c39b8a9d89da 0x1ddc54486f509da 0x8a239bc77507ae 0xcbc1b14a1f80b6) (w 0x160439b8716953f 0x2a2c38b47378912 0x1d3c39b8a3a9517 0xf5c44987688e6f)) (q (w 0x13fc39b4aa187a2 0x5400589008e6f 0x11442f34aa38022 0x263a553c2a1154b) (w 0x18ec18983110b6a 0x78417e4aa989d6 0xf5c5494aab932a 0x109c22184390ed2))) (q (q (w 0x2a4e2c084890eea 0x286c3b48a970eed 0x2a844df87170d5e 0x24f431d49bf89d6) (w 0x1cdc3be84eb1543 0xadc5544aad8b02 0x2aa44a487609553 0x16844cf86f5127a)) (q (w 0x19042e18769155a 0x26fc3b1851d02b2 0x13ac54987750e9e 0x1ddc39b877d0b02) (w 0x24f2244c4ff0912 0xcec31d458182ca 0x40408189008e6f 0x1226244876a8e9f))))) (q (q (q (q (w 0x127a4cfc45f093d 0x248c3ba49bf875a 0x248c52e87749527 0x292652487169553) (w 0x13543be85ed1551 0x1ddc24487790ef6 0x1dc41cd84e709fe 0x2622554c9ff0ece)) (q (w 0x1dc41cd847908e6 0x1902556caa90ece 0x188c27f84950a9e 0x11e42368473155a) (w 0x2aa43b387710736 0xbc417b8aa28a9f 0x49c2674aa98ee2 0x2abe2d085ca955b))) (q (q (w 0x1de4558c60b0ef5 0x1d8a55ac4891567 0x16ea55bc18d13c6 0x211255cc59f047e) (w 0xb40d44abb8316 0x2afe49e8638957b 0x8dc2d586750d25 0x16ae1eb8408846f)) (q (w 0x169e2d485a71165 0x13042a784ff0a35 0x1d9c3b8839b156a 0x1a4e28089f08b53) (w 0x1dca3a8c5eb0ea1 0x19042de8ac18c1e 0x2b1624487791587 0x18e42d882cb1545)))) (q (q (q (w 0x1dc42ff89b30c6a 0x2b1627f8ac4958f 0x13043b489791515 0x2ad43b387710736) (w 0x289651286349517 0x2b2e3be8ac98bfe 0xe6c55a854f1516 0x13fc3ba87670ee2)) (q (w 0x288a545c76b158a 0x1abc21385c30ea2 0x168c28085190882 0x16a43b586930eea) (w 0x13042a78a8b0eee 0x1d9c3b8839b156a 0x2b2c54585010c82 0x2ad42a78a8b0d26))) (q (q (w 0x13063b387710736 0x133a2a7c4510931 0x26422d4c12309be 0x56455b475181ae) (w 0x3aa511c18b1323 0x127a545c153018e 0x1d6c3ba4ab5805e 0x2a8e3b88aa2956f)) (q (w 0x115a562c1790a15 0x29542cb44578cda 0x86010839e8cdb 0x2b2e216840b108e) (w 0x2b3627884f30735 0x27bc37a8acf8c76 0x1c5c3b887670246 0x114426649ef89a2))))))) (q (q (q (q (q (q (w 0x16f4228866c95a3 0x11fa336c3ab0a52 0x1dda23fc5fb08b2 0x19ec5654a6794ce) (w 0x15ac2e54acb8ca6 0x11cc4d3456b9596 0x102433d8020934f 0x129c28386530816)) (q (w 0x2b4e2f686268cf7 0x127424a80d108c1 0x2b5e22884ce95ab 0x143256cc3a30ab1) (w 0x10b456dc7171426 0x842044add8eee 0x16f443040218816 0x21862948a6c8813))) (q (q (w 0x16f456fc5290b2d 0xf441eb877515c3 0x1d943b787730cf6 0x2aba33dc4d709b2) (w 0x1de43bb867b0a0e 0x2ac43bd860d0c2e 0x11642f1467b95ba 0x3fc24e4ae38bf6)) (q (w 0x1d943b78aca95cb 0x2b9e2fe85e49597 0x15d45518ae9855a 0x1dd429484090b62) (w 0xec41d18acb07ae 0x15aa2bac7730ef2 0x15d42c6877507ae 0x1de43b2876f0b42)))) (q (q (q (w 0x1df426b84d91562 0x1dec3068add09b6 0x143a2b5c777085a 0x18ec1a7876314f6) (w 0x19ec2b58777085a 0x136c26e877d0dea 0x1c5a2b5cadd09aa 0xd44551457594ae)) (q (w 0x295e1fb80b88cf7 0x29ca53dc103137d 0x15942e585d107de 0x1a36325868c8acb) (w 0xd82539c3a30929 0x15ac3b54ab182da 0x27f621689fc8ad7 0x2b2e2b083bf0ab5))) (q (q (w 0x1ddc56ec42d0a1d 0x2bb619d831495d7 0x2a0a577c2d10c11 0x2a0e2948adf07e6) (w 0x1792578c3ad0939 0xc52579c5fd0562 0x2bde1118af58266 0x2be62b1839d0ab1)) (q (w 0x1d8a4e4c0d71391 0x23f45384a4f949e 0x5d452748fd8dea 0x293e35786f50ec6) (w 0x1d8c52788fd14a5 0x10242d1877491fb 0x212c42287730b9e 0x109c22283c50776))))) (q (q (q (q (w 0xa141af484b8912 0x18ac2f885ef0b4e 0x288c47e45a78c5a 0xe441dd8ad48bdf) (w 0xe441d18ad491fb 0x1ddc425851e9447 0x12d427f877d0ef6 0x15ac3b68ab30912)) (q (w 0x212c2f787769097 0x2ada2f7c56b0eda 0x1dac30687730812 0xf141dd849508a2) (w 0x1dec28d851f09aa 0x2acc24484b509fe 0x16a2425c56b0eda 0x1dac1dd849508a2))) (q (q (w 0x122425a84ff0a32 0x63437a871709fa 0x12241c783911096 0x1db43be85ef1566) (w 0xf5c54b45ef8ad6 0x294e1eb840a949f 0x1c5c3ba8a718106 0xf1422284090d5e)) (q (w 0x13fc1d18519084e 0x12243bd860d0ee6 0x1dac2b5876d1566 0x15ac3b68489096a) (w 0x114452446af9566 0x18343b983a3092a 0x135455984890ef6 0x1bd442585170a26)))) (q (q (q (w 0x1db4357876b09de 0xd92289c5ef0ad6 0x10b4286456b916e 0x1272357c7770bdf) (w 0xb1c15e484b874a 0x11ac4384a4985b6 0x12ec258839a90e3 0x2bee2508864956f)) (q (w 0x2bc256cc57115b1 0x11e44c14afd8206 0x11cc1fc884895ff 0x2c062b889829093) (w 0x2c0e2d889130c75 0x1572582c5af0735 0xe8c583c49d05ae 0x16c41a1863a9613))) (q (q (w 0x2c362de852c9617 0x2c3e1c883c51305 0x1252588c60f0ef1 0xad416d4a819502) (w 0xcf415483129627 0x2c5e2168a6a962b 0x2c663be876b0eee 0x1c5c58c81671499)) (q (w 0x18ea58cc5130eda 0x19ea58dc5b106a6 0x2a8233dc6391366 0x5fc1d1839b0b5e) (w 0x7d43b186d30abe 0x2a8c2b98aa905f6 0x1bd458d867b0c02 0x1d9c26a84dd158e)))))) (q (q (q (q (q (w 0x2a8a17dc5bd0ee2 0xbec56d467b8432 0x1db43b58777085a 0x1dca17dcb190a26) (w 0xbee17d8aa19622 0x2aa61c883950981 0x181e2bd81c70c0d 0x2b0a2bbc5771545)) (q (w 0xbee3bc82fb09fe 0x1ddc561c42d1315 0x1d8c0bf86ae958f 0x1abe17682e70da6) (w 0x2b6e1a883531545 0x18ec3bb842d155d 0x135426e86f515b6 0x183c3b985730ac6))) (q (q (w 0x16844f74b118ef2 0x15c43bb8b1113da 0x1de42b1860f0ee6 0x1dac17d877507ae) (w 0x27be2898b190eda 0x2b62519c4271465 0x18ea588ca230c7e 0x2c441cd8b1d8b6a)) (q (w 0x18041758adb1546 0x183c31187730bfe 0x1dc426a84dd0dea 0xbec297876b0ef2) (w 0x144c58c876d0ece 0x1abc3b649ef93de 0x2a32357c9ef0a26 0x1ddc2d187c1145e)))) (q (q (q (w 0x2c044c184c10ac6 0x1dac17d87750ee2 0x1df43578aa90a26 0x2b523e0c7791582) (w 0x22e427f8a8d1466 0xf5c3b887670ae2 0x2aa43b582fb0eea 0x27be28987c10d5e)) (q (w 0xe744fbc9f71519 0x13fc5888b071172 0x1d9c297877113de 0x1dac17d877507ae) (w 0x2b043e085130d5e 0x136c53342fb8ef2 0x2baa3e0c76b0d5f 0x2c6c37a49ef8942))) (q (q (w 0x27ba517c4d509ba 0xbec3b687171426 0xbee17d8513096e 0x1792336c58d0cd9) (w 0x15c433649ef8c3e 0x15da336c77d09b6 0x1d3c1d58a2b0436 0xefc24d4577891e)) (q (w 0x19ec3b04a138756 0x133c4d9812d05c2 0x15dc50984510bb6 0x1d3a2bbc6410e2e) (w 0x4b450987611416 0x13342688451023e 0xefc24a44cd8e2e 0x15dc2cd467b8756))))) (q (q (q (q (w 0x133626683d10b2e 0x92421685750a19 0xe3c2dd8777048a 0x1df426d84cd0b1a) (w 0x7ac4d98aa28aeb 0xb8415b899d0432 0x1d84096871683d7 0x1144267811f03d6)) (q (w 0x1f042ba863f0cf6 0xbec336877d09b6 0x86418841eb8a26 0xc843b08575856e) (w 0x1d8c551862b0632 0x17ac2fc82e705d6 0x144c26d81eb0c46 0x1dac3be87c105f6))) (q (q (w 0x1d5c26741eb8eda 0x11441a184f30ec2 0x2a8c4d48637150e 0xb8417585af0756) (w 0x1dc43b38ab70976 0xe3c27b43ab8bea 0xd4c33d898908b2 0x133431b88ef0c7e)) (q (w 0x16c451788a11352 0x188c3b882e11546 0x17d43b683ab1366 0x144c17d81eb0ed6) (w 0x1d8c51a86d283d7 0x1df21d5c2e705da 0x1bd2266c76d0d5e 0x135426e863915b6)))) (q (q (q (w 0x16362e486408aef 0x18e2336ca670ed9 0x135454386af8492 0xb841758aa30cda) (w 0x144c17d84cd0bea 0x2b1c3ba44cd8eda 0x136c491466d8ac6 0x19b431185eb0eee)) (q (w 0x19b628987750efa 0x1bd41a681790ec5 0x1d5e1658adb1546 0x14343ab8aaf0c6d) (w 0x188c2b189b3085a 0x1ddc28982fb0bea 0x17d44d985770cda 0x144c17d84cd0cda))) (q (q (w 0xc4a0f5c1eb0eda 0x7ac3b544cd856e 0x17e415885e683d7 0x1d5e03980b68cdb) (w 0x1d8c0ac818b13c5 0x2a34173851f09fa 0x2aea3b0caa909fe 0x2a3428f84fd031a)) (q (w 0xe3c3b047c189fe 0x7ac24484c5078a 0xd8a4f1c51305f6 0x1c5c4228a3f02ca) (w 0x177c3a784450436 0xe3c24a849d0ec2 0x1b4c27f877d098a 0x2a8c173876305da))))))))) (q (q (q (q (q (q (q (q (w 0x1d862fc848905d6 0x147c509c15906c9 0x1d8c3b083bb0f82 0xe3c55484ff05ce) (w 0x7ac17d8489098a 0x122426286230a26 0x2a4c28982fb03d6 0x278c31185eb0efa)) (q (w 0x7ac17d8489098a 0x26423b0c7770a26 0x13fc28c851b088a 0x1bd426a8513098a) (w 0xbec0f5848909be 0x1ddc3b0877d0ed6 0x1dac2778a908ec3 0x17d431183c50a32))) (q (q (w 0x7ac24484c50ec2 0x19ec228851305f6 0x122426285f50c46 0x1d840f5851305f6) (w 0x188c2b884070b1a 0x122426287610bea 0x19ee28982fb03d6 0x19ea3e0c4ff03d5)) (q (w 0xf143e0851909aa 0x13143b085f50c46 0x144c17d81eb0912 0x7ac4f8876883d7) (w 0x170c1d3855885f7 0xfcc1fa86348a27 0x19ee30787731126 0x224c55188491605)))) (q (q (q (w 0x14bc2af83db03c2 0x170c28983a705c2 0x2adc3bc860f0ee6 0x1b4a3b0c7670ee2) (w 0x12843b684bf14ee 0x109404989168f83 0x158429783e10836 0x2b5424e874f05ae)) (q (w 0x183c3b985c3074e 0x89248bc7790ece 0x21bc24e4991847e 0x17fc4c4486f8752) (w 0x24c48049e38722 0x245c3b44901812e 0x18da3e0c7c103d6 0x7ac51d4a2f8b62))) (q (q (w 0x28ee564839a9467 0x2b52168c2d10625 0x362533c3910742 0x17b431540e381c6) (w 0x1f063e08ab294ef 0x192a543c39109ed 0xd94548c283050a 0x2abe19d83109527)) (q (w 0x17ca559c3d10841 0x293234bc6750d2e 0xeac3b64a07940e 0xfcc4b643ab8ef6) (w 0xeac51989e4949b 0x153e2a784ce8757 0xb1616284690d2d 0x279631686270866))))) (q (q (q (q (w 0x2aee22f81010931 0x2b0622c85f70bc5 0xb1631682c50c4d 0x281c28683b513c9) (w 0x1dbc4f887750b46 0x1dec3bb85d30eca 0x1db40f587690efa 0x12723b7c3ab0f82)) (q (w 0x14ac1df85e505aa 0x1dc43b38a331312 0x1f043b785f50c46 0xbec3bd83ab0942) (w 0x1dcc1d38ae485f7 0xf6c42c476f8c1a 0x12ac3b786d28eeb 0xbec0f587690942))) (q (q (w 0x106a17dc76d0756 0xaec18b43ab87b6 0x1f061f989808edf 0x7ac3b4850305f5) (w 0x1db4525877c85f7 0xfec33d485985f6 0x186c2b98adb0c7a 0x1dcc48b8761156e)) (q (w 0x1d9c305860f0ef6 0x186e28187790ee2 0x2a3a33dc46b08c1 0xe9c281849d01a2) (w 0x35406689dc8ec3 0x137430d86f4922f 0x135442c876d0ed6 0x186e0f5876905f6)))) (q (q (q (w 0x1bd62ac83c910d9 0x19024c0c5f513fd 0x7ac3b489e58a06 0x15dc1758a0893ff) (w 0x1dcc3b682fb10b2 0x186c4c0885885f7 0x186e1ca85b88aef 0x27fc2e1857705f5)) (q (w 0xbee3b581eb0ed2 0x18aa2bbc88d0625 0x170c550476d89be 0x21660f5876913fe) (w 0xd8c3a185df147d 0x1d8c3b8829d00b6 0x18c4e88a50853b 0x1d3c14e841d07a2))) (q (q (w 0xe844b0849505c2 0x147c0ac838f0ed6 0x1224262851909aa 0x1d9c3b88aa90272) (w 0x51c42287170a02 0x13f40c5818d0282 0x13142db851f0a32 0x140442c8489071e)) (q (w 0x1dc417d8aa90272 0x27fc2df87770ece 0x28243be81eb0ed2 0x1da44ff85c30ee6) (w 0xb544b0429d83d6 0x122414e85f50bca 0x170c29582fb10b2 0x1da44ff85bf0ece)))))) (q (q (q (q (q (w 0x170c3b98a0903d6 0x7ae0f5876913fe 0x147c28e84c51171 0xbee1228636853b) (w 0x131601880d10351 0xc52295c3a90939 0x81c12a4743843a 0x1d9e25c849c8e9f)) (q (w 0xc5a3b4c4dd0a19 0x17c0d54771843e 0x1dde2558a028ee7 0x167a3bec4ab0a1d) (w 0x11ac43948598a52 0x260648483a9093a 0xd824ffc27d06c5 0x13a41cd4a078656))) (q (q (w 0x28ce28c8a0989da 0x6f251fc31b06c1 0x178a525c27304ee 0xe6c528c47508d6) (w 0x2aa604a826c9543 0x24d2563c21f0629 0x14a45284ac984f6 0x2bae04d842495b7)) (q (w 0x2c06136893704dd 0xf92588c1dd0ab5 0x2c662cf859907ea 0xc4a542c2951509) (w 0x4c40a84b1f8576 0x31c0ab40e581ca 0xf344ed40c782a6 0x18ea590c0c1040a)))) (q (q (q (w 0x2ae2591c241048a 0x179255ccadf0a52 0x9a256fc2b10bf2 0x34c1884b2583ba) (w 0x91c03d4b27862a 0x246a594c14f02a2 0xf5c2684b2b824e 0x2cbe1058582965b)) (q (w 0x2cc61d480970839 0x2cce1d480970845 0x262257fcaff0c45 0x166a303c9830c0e) (w 0x131424e494f929e 0x19ec24e4983892a 0x108c438849c966b 0x2cde1de83ae90e3))) (q (q (w 0x24d259cc49f0932 0x6a41374b3b850e 0x5fc36e4b3d8356 0x214e0ba8852967f) (w 0xea4484846b0939 0x2d0e13e88049683 0x26462cf89910b2d 0xe6a5a2c3a70ac1)) (q (w 0x9fc1294b478746 0x75c0ea89329693 0x18dc1ff84f683af 0x23dc1b049338c72) (w 0x2d3613f86b09697 0x203a324c65d0c91 0x2d3e29c853b0a26 0xe9c4b3887113b9))))) (q (q (q (q (w 0x2d461d3855e90e3 0x2d4e1e483bf0939 0x127c24c802f166d 0x2d5612485ba966f) (w 0x2d5e016802f0ac1 0x9525acc3a30939 0x35c24c4b5b84fa 0x116c239849896bb)) (q (w 0x2ace2138ab296bf 0x160a5b0c27b06c5 0x36c09e45258a4a 0x17d44f340db824a) (w 0x16641fa859e824b 0x21404786aa96c7 0x1c8404086b896cb 0x10c42e84b6796ca))) (q (q (w 0x1c6c0b586b296d3 0x59c3914b6b8f46 0x1c8409086fe96db 0x1cbc090870c96df) (w 0x50427e4b718f26 0xc525b9c5190a3e 0x2d565b1859916aa 0x2dd63cf808f0e35)) (q (w 0x205c008800b0d29 0xa3c145800a96ef 0xa3c145875496f3 0x9a411d822a96f7) (w 0x2dfe394801496fb 0x1e34008800b0e75 0x4400587469703 0x6ac0d482689707)))) (q (q (q (w 0x2e160e880110016 0x2e1e33e87290021 0x2dfc5c387290015 0x2e1e1eb89ca96ff) (w 0x9ac13480591579 0x2e0600a8b80957b 0x2e125c4cb271579 0x2e2418a4b85802a)) (q (w 0x2e2e23684609713 0x18125c6c43112c5 0x18ec5c7c63708f2 0x4400a873e9723) (w 0x21aa5c9c7a70016 0x1e825cac5e512be 0x10bc2864b9787ae 0xc5c11d83129733))) (q (q (w 0x2e7629485609737 0xc425cfc5290ab5 0x7d41344ba18596 0x2e3c5854ba383f6) (w 0x18125c7c3430b62 0x11408e495992b2 0x18dc1ff85b8808b 0x2e9e4508ba58c72)) (q (w 0x18d25d4c23f0b71 0x85458046af8d5e 0x16c42cc4bab84de 0x2ebe2e08215175b) (w 0x99a5d0c2c71741 0x180a5d8c1fb03ea 0x10dc3f2460392b2 0x13743894959885e))))))) (q (q (q (q (q (q (w 0x16d431b4bb389b6 0x2ede53d8b36976b 0x1b325dcc1a905b5 0x1b725ddc7110956) (w 0x19025dec7f90956 0x137437b4bbf8b8a 0x12ac4414bc18f12 0x2f0e2e28b389107)) (q (w 0x2f163258687034d 0x13b428e83fd02ad 0x2f2622f8b38978f 0x2a5e5c1e305b5) (w 0x2c625e6c2f105ee 0x136c2674bcf8b82 0x2f4e22d839a97a3 0xc525eac5bd0abd))) (q (q (w 0x13943fd4bd7842e 0x142c272cbb30e02 0x146c4cb84fc97b3 0x2f762fa863697b7) (w 0x2f3a5efc43714d5 0x17043484bcf843e 0x2a962f58aa48d23 0x2f861c7839109f9)) (q (w 0x2692488c4e51221 0x148c2c149a597c2 0x2c7c06a85e697c7 0x2f9e2d1872c97cb) (w 0x2fa65ab81e704d9 0xe6a5f5c09504cd 0x9b25f6c443088a 0x18fc018c02b0062)))) (q (q (q (w 0x112c1c7844c97df 0x8fc12282688897 0x25c33e444d8c7e 0x16c1154bf18126) (w 0x7145d18bf384da 0x4725fac1fb03ea 0x13fc3b34bf78092 0x29e627f8a788ecf)) (q (w 0x118456a8009075d 0x80c1e4857c97f3 0x136c3914bfb8c42 0xf241de840897fb) (w 0x30062b9855a97ff 0x552601c5bd1571 0x1bba602c6ef0632 0x26ac125824902aa))) (q (q (w 0x26ae39a85a10b76 0x774603c2030ab5 0x14a42de8b7f044a 0xe545364c0980c6) (w 0x8ec54183e50c76 0x1c7c06b82b31812 0xe9c29485bd0e52 0x19f2159c0630b22)) (q (w 0xace03182b3075a 0xe543a5863b14d9 0xacc1848a8307ca 0x14a42de87290e3e) (w 0xace0318591074e 0x16461d6845f0cf9 0x14a403182b30bd2 0x18a426f8c048567))))) (q (q (q (q (w 0x1cd42f5847d0c4e 0x18422c8ae30bc6 0x256c39183e500ae 0x2d8c2d083a30736) (w 0x1ca438f82b30b32 0xace1d385290b7a 0x14a41ca8ae31805 0x30261568b94980b)) (q (w 0x2dfc603c1e1180d 0x30141cd85af1812 0x2b8411f87290e3e 0x14a42de82b30b3e) (w 0x1034218872e8567 0x301605d86ab16ca 0x19f2159c3a30565 0x18742ad80350572))) (q (q (w 0x14a42f482b30b7a 0x16442f14c098b22 0x23ba2c8c5291812 0x28a45bf85b11142) (w 0x16f42fa85e5055a 0x123452e4c098a52 0x2b2a605c5290bc6 0x302c2fb839b05a6)) (q (w 0x28a45bf821b16c6 0x1644394871f055a 0x302e29485bd0566 0x1c5c0f981f71809) (w 0x88402a8b7f122a 0x2d1a0f9c721047e 0x16f4394871f16c6 0x7de2948c0b12be)))) (q (q (q (w 0x251c1d3839d03e5 0x15cc2ad806315c2 0x16440fb821b16fe 0x302c2f285f91812) (w 0x7ce2de85290566 0x17f42be838f1571 0x2dfc15685e50bf2 0x15840fc80630436)) (q (w 0x7cc20485290b7a 0x19f40f3822483ef 0x178c2f280d70562 0x14a42b081cb059e) (w 0xace2de81f703e6 0xacc237861d0c11 0x19f22c8c1f30812 0x301606b8ab983d2))) (q (q (w 0x7dc60285910bc9 0x14a42de85610c4a 0xae455c459183e6 0x135431d4ab98ac2) (w 0x302622f85e8980b 0x14a42de81f71572 0x2d243554c0b83e6 0xf3433e8b570176)) (q (w 0x1cbc2be8c0b078a 0x17a42c887350bea 0x85438b8ab90bca 0xacc5bf8239047a) (w 0x7e40e9820703ee 0x102429485bd0ac2 0x2ba45bf41f783e6 0x10242b081f90b62)))))) (q (q (q (q (q (w 0x14a40fb859903e6 0x2d9c4cd42b38b7a 0x251c1f080bb0d56 0x7cc2b081d31572) (w 0x16f429481f70b3e 0x18242f281e50e2e 0x15f41c883c5079a 0x7cc204856103f2)) (q (w 0x92c12281cb0e5e 0x16641598b630b76 0x16462de852903ee 0x1c6455c80611355) (w 0x178c2388723056e 0xe6c2fb895b12be 0x1ca438f85910ae2 0x2d8c2cc81f30812))) (q (q (w 0x14a42de81f70b3e 0x15c41cd41f38566 0xace030813a83ef 0x107620e863f083d) (w 0x107e56683530c79 0xaf22c8c3c50af9 0xb2616485df01ae 0x2ab231ec5c10c81)) (q (w 0xf5c418499b89ba 0x23d62e288f49357 0x2ae624a83bf13d1 0x9a25a4c6a50bd1) (w 0xf1c0254c0b80b6 0xd2c1a38b7e981b 0x2276110889c981f 0x1ea605cc0b04d9)))) (q (q (q (w 0x55c31d80530806 0xbc45bf407b82a2 0x7cc3984c1185ee 0x1834305872b1827) (w 0x7fc0fc826c982b 0x306614385ce982f 0x1c92025c3c10095 0x222e44586ab0302)) (q (w 0x246a60dc9750a3d 0x4841814c1d8242 0xd8a610c329183f 0x14ba611c31f02f2) (w 0xdfc356452f86fe 0x1d0612287408d5b 0x2e2a262c37d0989 0x2644804b8b81aa))) (q (q (w 0x239e2e088e69203 0x2daa4b3c50312cd 0xdec526488b9116 0x1f061be87c0949b) (w 0xeaa547c503151d 0xcf407243ab8b7e 0x2cce2818b3281cb 0x1d52598c5031661)) (q (w 0x140c5a04755802a 0x2c962e28b249683 0x2f2a5a2c5c31689 0xdf43a54b6b8206) (w 0x11fe259847e8e97 0x21ba47ec3c311f9 0x140c533486f8a06 0x2f0e31f8bc294cf))))) (q (q (q (q (w 0x2e3a5e5c37d156d 0x170444e4b8f8396 0x22160068884913b 0x115a536c90314d9) (w 0xe644f1445786ea 0x14de29b869693c7 0x107a34bc50310e1 0xac5db441f839a)) (q (w 0x2606006898090e3 0x2920ebc1a103ad 0xf92051c0a3000e 0x2962cb859900c6) (w 0x11fa3aac1d10ea9 0x12ec533447f89e2 0x2f0e2e38bc2976f 0x1a5a15dc2bb17c9))) (q (q (w 0x16f454146978b86 0x260628189809507 0x1c4a5f2c06107cd 0x2e02612c80b02c2) (w 0x18242f24b818f1a 0xac55a4c2792be 0x30a60f18a48956b 0x1b2a615c32f0c55)) (q (w 0x8aa616c7eb085e 0x30be1348c0b047e 0x1cfa618c2dd1709 0x292619c013002e) (w 0x30de1cb8c358a7a 0xb745514c398a72 0xebc24e4aa385c6 0x30f606a85e89877)))) (q (q (q (w 0xae45c982130381 0x2af2619cc33055a 0x2b2c2be4c3f80be 0x140c4604c418ab6) (w 0x311626f86449887 0x16642cb80630449 0x1fe03f80ae988f 0x6a2346c68d0add)) (q (w 0x10c43ed4c4983c6 0x26c33e4c4b8d7a 0x171c4784c4d813a 0x16645b185ba989f) (w 0x1ea44cc87b098a3 0x4400a8b3c98a7 0xa2c14781d116f2 0x4400a868498ab))) (q (q (w 0x2de6147828b16f2 0x2c00880150d3d 0xb741738c579036 0x126262cc1fb0516) (w 0x33409a4c5b88de 0x317e1e6804c98bb 0xc42630c0590629 0x3341894c6385a6)) (q (w 0x263e4c7831298cb 0x319e19a81cb121a 0xc42634c2b71729 0x13b44ba4c6b847e) (w 0x31be631826698db 0x6ba638c0090269 0x14e40058011002a 0x31d6154875498e7)))))))) (q (q (q (q (q (q (q (w 0x4463bc0150351 0x17b44194c7983a2 0x2a244154c7b906e 0x20dc3fa87e50e1a) (w 0x137c3fc4c7d8e5e 0x18409a4c7f8e22 0x181a640cb27062a 0x5642f74c8388f2)) (q (w 0x321e26d8644990b 0x191207ac0f50009 0x17bc3974c89865e 0x31d41a083149917) (w 0x2541374c8d862e 0x166c586859c991f 0x32460c4836c961b 0xce4187c131061d))) (q (q (w 0x325618c86449927 0x18e264bca910ced 0x25b25c5c6f31716 0x126424f88e5077a) (w 0x32662b18b6892db 0xcdc10c887b171d 0x327627781349937 0x2e945c8861b0c09)) (q (w 0x1ab41d6855e8c37 0x1644aa4c9f8d4a 0x78c1374ca1862e 0x328665083109947) (w 0xc5a652c2411815 0x3fc3674ca7819a 0x32ae13f8b689953 0x32b630d82451721)))) (q (q (q (w 0x32be62882450b31 0x18aa658c27f0d55 0x1cb2552c4cf154a 0x32d63988cb383e6) (w 0x17b62d185ed0c51 0x31ca478c5c311e1 0x31ca65bcba11746 0x8a265cc2e105d6)) (q (w 0x32ee11f85c50b16 0x279a65ec33f0625 0x5436842d185a2 0x1b8400586e10022) (w 0x4400586a0997f 0x2da2660c811002a 0x330e2188a7f0a86 0x6aa662c211164d))) (q (q (w 0x309a663c0150016 0xb9c1718cc998e6 0x333628187d89997 0x54008800b0e89) (w 0x4843804ccf8fbe 0x82c090870a99a3 0x1612669c3010606 0xf5c3f64cd58416)) (q (w 0x4b46684cd78fb6 0x33661eb89d099a3 0x1b5266dc0850fcd 0x1d1a66ec789141e) (w 0x2c34e88b109ba 0x22c266fc011002a 0x338600880150016 0x5de0bb81730d4d))))) (q (q (q (q (w 0x338e093812d0ddd 0x33960b181670d79 0x3382673c0110031 0x2c3424ce18ffe) (w 0x33a64078011002a 0x22225bbc01516ed 0x171c4f04ceb8102 0x33be13e835e99db)) (q (w 0x94a5d6c2191759 0x9041344cf1840e 0x33d60b2836099e7 0x1f6a67bc4030b75) (w 0x1d427a4cf9811e 0x1f6a67dc151029a 0x57c43e4cfd8a06 0x17cc332869899ff))) (q (q (w 0x188a153c2c1054e 0x1eb2160c53f0a76 0xa622f9c95d108a 0x168c597466583f6) (w 0x2e40fe82988d33 0x59439541fd817a 0xa4c1b6495d8dc6 0xc4416982689a03)) (q (w 0xdf41c68a6c9a07 0x85c43d4d0586fe 0xadc2f34d07866e 0x1ab42ca82289a13) (w 0x343614a836c9a17 0x11324bec1cb12f9 0x91405e4d0f83ca 0xcac4eb4d118496)))) (q (q (q (w 0x138c270867693af 0x11a6234853689c3 0x19d2253c4a71419 0x87465045378946) (w 0x32861038306941b 0x9aa2d6c3ef0b59 0x7746004d138442 0x34561ed859a9803)) (q (w 0x345e28084410a3d 0x147c28d84e917d9 0x346e54e89d31a33 0x115a68ec4db0c55) (w 0xca462243b5876a 0x347e21c89d2988b 0x115a648c2931921 0x4e428c445788ce))) (q (q (w 0x19e033824c88cf 0x55a60fc31f183d 0x130c5f64d2188ee 0xd8a261c51b0a3a) (w 0x17d431c4d23850e 0x349e13e89349a4b 0x168c694c3d719a9 0x34b62d08b2e9a57)) (q (w 0x147a697c3ff0735 0x13a4276813912f6 0x147c276897a9a63 0x109c4b14d338a3a) (w 0x34de04782589a6b 0x21e04580870c8d 0x1572323c5fb0c71 0x25425eacbd50a5e)))))) (q (q (q (q (q (w 0x4b45524d398102 0x34ee09688c309b6 0x1a0632986810959 0x34f611c82450b35) (w 0x18ac215842908d1 0x11a6286850b140e 0x34fe16782cb0c6d 0x2ba26a0c93f04d1)) (q (w 0x74c6784d438a52 0x35163008ba499e3 0x17ba6a3c61d083d 0x18542e64d4989aa) (w 0x35364bc8bec9a97 0x95a6a7c97b0a35 0x6442614d518a8a 0x354e04282548987))) (q (q (w 0x1fe26aac11b0181 0x31d26abc83d09b6 0x136c3fa4d598422 0x357627d88369ab7) (w 0x2ee257ac21d15e9 0x74400a800b0022 0x8ec1ad4bb998ea 0x24b26afc313062e)) (q (w 0xba4670492d83a6 0x358e13d82549ac3 0xc4a6b2c5a31831 0x16cc2cd4d678682) (w 0x35a619786fe8b67 0x16ca647c21f191d 0x27413745b38432 0x1ae421686c49ad7)))) (q (q (q (w 0x7e42b0495992b2 0x35be2b9855e9adb 0x35c60a381410625 0x9b26b9c9190ddd) (w 0x10bc35d4d7583f6 0xa440ed826c9aef 0x35d60ed8d749af3 0x331e0e88011198d)) (q (w 0x31ca68ac5af1a29 0x35ee2fa88ed1366 0x35f600a80110269 0x35fe46f83430021) (w 0x2ee26c0c84f0d55 0x31aa6c1c2e905be 0x21f43fa4c6b8686 0x18da6c3c7a11b0b))) (q (q (w 0x255a6c4c33f059e 0x240c40b4d8b84fa 0x363e43e88049b1b 0x9626c8c60b100d) (w 0x263c1884d9380fa 0x2dde40b8b76931f 0x1cba513c27d144d 0x25642874d9593fe)) (q (w 0x36664ac850c9b2f 0xe646cdc4f71189 0x356c41b4d9d872e 0x1b2c26d86ba9ab7) (w 0x36862f787ac9b3f 0x20da5fecbfd0e69 0x4d26d1c70d065e 0x21f46d14da580b2))))) (q (q (q (q (w 0x48c3fa4da786c2 0x331c18b4da98e1a 0xebc24d4dab8eaa 0x35ce6b987349b5b) (w 0x36be427887d0d89 0x20ac6d8c4dd13a9 0x36ce386872f0fea 0x36d66638d7d062d)) (q (w 0x1f926dbcd8f0f45 0x2c9c09a4db990fa 0x68412c4dbb862a 0x13746d041a18346) (w 0x36f637c87a10347 0x36fe15b85291729 0x3fc43d892d1329 0x37060ac856a925b))) (q (q (w 0x370e3d0815914d5 0x23a26e2cc6b1b05 0x135431d8dc5056e 0x370c3d988ab0a1a) (w 0x1e7c3d886b3085e 0x6746e087a70f46 0xbb428182ff02b2 0x24643f548ab81fe)) (q (w 0x175423448e98dfe 0x1c4419785a90c56 0x1f44404883d0ff2 0x24f449644699222) (w 0x371e305870e9b87 0x20ea6e4c361065e 0x37266e48dcb8c16 0x37226e6c32f14ed)))) (q (q (q (w 0x35cc04784691b86 0x26d44a5446991d2 0x18ec31b807d0472 0x4641a1892d10f6) (w 0x1f9c15b8dc51b06 0x3fc0f587e90c16 0x20d208cc1831b3a 0x1c4426e88e98bde)) (q (w 0x360a4a5c8090ff2 0x35ce07f892d0686 0x370e30585ef1065 0x370c6c284dd1b8d) (w 0x36446ce808f1ae6 0x3674047894b1ae6 0x21f46d9494b83d6 0x3fc6c183430aea))) (q (q (w 0x182c3984d739b3a 0x1c943998d731b87 0x56423481191296 0x60c17681eb0a06) (w 0x36f43cf41199156 0x60c08c84698f46 0x4660ac85031156 0x20ca455c27d0e5d)) (q (w 0x1d546bd494b886e 0x35ee2f787929ae7 0x37163c287871782 0x9461b182510609) (w 0x30c1f685d90769 0xc0c286850b08c6 0xc7c26e899b027e 0x1f746668b6f0dfe))))))) (q (q (q (q (q (q (w 0x2524380413f8a06 0x142c1e98536876b 0x19d21f6c4a713a2 0x129c1f684d909ae) (w 0xfb451f8a4a87db 0x1bec38286f10e22 0xed409f83651292 0x7ac0ac8dc505da)) (q (w 0x37040c185030232 0x118e4a48702827f 0x37040c1813f0f12 0x360208cc11902b2) (w 0x4fe08c81eb02b2 0x1c8c37784dd1915 0x4fc0c185030e42 0x4660ac81190e4a))) (q (q (w 0x14a42048d6d1725 0x183447587a91a86 0x1a0c58d84ad0c26 0x135c26d83870f66) (w 0x1bf428683b309aa 0xe743cd87a50c7e 0xf5c3d5842f14fe 0x674217840b07a6)) (q (w 0x1e8c0ac81050d66 0x1e84281879f0e36 0x60c0d186f8827f 0x1e7c5ba87a1027e) (w 0x7ac28181190f46 0x5b41b2411982b2 0x18ac1f58236827f 0x5b443e419d8c4e)))) (q (q (q (w 0x20d211bc7f50347 0xbac00841a38346 0xece0398152870f 0x36d21f5c00718e1) (w 0xd045eb44ad8eaa 0x2c00a8ce68a6f 0x1c004813a8d07 0x1bf618c824c8de3)) (q (w 0xeca382c075029d 0x31c15943b386a6 0x3a40a747dd880a 0xd4c2798b1c96df) (w 0x9ee13d8cea98e3 0x7ac09f827d0f25 0x25064a0882e99cf 0x1f920d1c1a303d5))) (q (q (w 0x7ac6b6c13f04fa 0xbb40d14d818a06 0x21ec67889948347 0x36d630587e699e3) (w 0x35b26e0c3430ae9 0x182c4194d6d8a06 0x24b409f827d1b8b 0x4fe0f5808f0632)) (q (w 0xd82496c3411b05 0x7ac6b6816d027e 0xd4c5ee413f8346 0xfb45254d6d8b62) (w 0xdcc20743ed82da 0x6841f64dc786e2 0xd9413e88131b8e 0x339c18d8d81011e))))) (q (q (q (q (w 0x4fc0d1823702da 0x202209fcab103d6 0x4c445841a185da 0x1ac05c41a38266) (w 0xd4c1a88d60846f 0x360c0d18d6687db 0x200415b899503d2 0x2024305860d100e)) (q (w 0xd940af870305da 0x1e2407f813f0ffe 0x4fc0f58b43027e 0x358631f8c0699cf) (w 0x202a3eec7dd02a5 0x2d0c09f8ce71122 0x2002448c13f03d6 0x36064048d678c1a))) (q (q (w 0x1f6c6e4c08f1111 0xe6c0f08aca9b9f 0x18fc2d885af19c2 0x18ea6e8c7bf0ffe) (w 0x14a45718dd11506 0x140c3df82df1b02 0x140c6e788031b22 0xfb43814dcf9012)) (q (w 0x373c18c836302be 0x4fc67381eb05da 0x7ac09f8b431122 0xfb62168962827f) (w 0x360a448c63f1631 0x168c5134b198aea 0x182c678873099cf 0x3fc38c82ed0e66)))) (q (q (q (w 0x1c5c455813f0e2e 0x136c4144cf1827e 0xd0419e8b7e9b9f 0x1f8c2d187e49ba3) (w 0x375626e85ee9ba7 0x375e1a983511701 0xd840bc892d0ddd 0x1c6439480ff0632)) (q (w 0x1caa496ccf1027e 0x37663998cf18c1a 0x2e46888049159d 0x5434d4d1180e6) (w 0x22ca6edc0110016 0x37763a988130f96 0x377e41884db0fe5 0x37861ab8247029d))) (q (q (w 0x18fc2cc823b188d 0x2dc2ed82fa988f 0xeec02485590936 0x1cc431839b0b22) (w 0x1bbc23f8c711a22 0xd7c5bf8319063e 0x95403e8b6505d2 0x1ca438f863f1156)) (q (w 0x82c306872b01fe 0x140c3908c150e5a 0x1ccc305873105be 0x198c2f8862a88ff) (w 0x82c13982770602 0x1344097835f0642 0x11fc39a8bfd0642 0x3054305872d07ae)))))) (q (q (q (q (q (w 0x1c8439182ed0e66 0x1c5c49685030e4e 0x18ea08cc13f0232 0x311c052859707e6) (w 0xc061248598825f 0x46609f81190e49 0x2eb2097c63f025d 0x272c3d6413f8c7e)) (q (w 0x1eac3d183d70f3e 0x4643b18b750f3e 0x1eb223fc1190f42 0x18343d44591885a) (w 0xbb438bc7b10be3 0x58437c47278232 0x24b61058a6e9157 0x23aa23fc50308fd))) (q (q (w 0x4ba537c11905da 0x350c5c9813f0b62 0xf444ef412f8a52 0x4b4650863f10b2) (w 0x36fc5ca877f0542 0x1e84174812f0f66 0x1e8c53785290e36 0x46423f82ed0e4e)) (q (w 0x13dc31d41198a06 0x4fe11c8cc6825f 0x331a23fc33b0c35 0x1c9e1898317066e) (w 0x1f6c4028a4f0fd9 0xd341a48c7293bf 0xd341a48c5694df 0x2eb6658872e96cb)))) (q (q (q (w 0x20f43888b2b0ff1 0x1012595c797105e 0x1cd2059c0b50166 0x82c4154c25984a) (w 0x1d546644ca18f26 0x332662589629963 0x344635e883f1719 0x200a6a1cb8d0d79)) (q (w 0x277e39286bd13be 0x36fe3c2808f0e31 0x378e39a89630e5d 0x20825a6cb4d0f25) (w 0x9fc35c4de58c1e 0x30dc6634de78fca 0x30de639863f1122 0x1aa26f4cdd50e45))) (q (q (w 0x2dc413f86b10242 0x1bbc671891a9bd7 0x37b6391872d0e32 0x4d26f7c3371a19) (w 0x4626f8c31311be 0x59c36b411985ca 0x5fc3674df382da 0x18fc5144df582da)) (q (w 0x37de16e8c569453 0xa5e1b68295052e 0x545c14df98312 0x1a9c14a8cbe9707) (w 0x1c426fdc16b02ce 0x1b326fec7f9140a 0x1bba6ffc16702c2 0x38066ff86cf02e6))))) (q (q (q (q (w 0x1b6a6edc8151bb5 0x3332701c6e715ba 0x1fa2702c6ff140a 0x36ca703c6db0956) (w 0x10b443f4db395ba 0x3816702850b0a1e 0x1374704c5ef10a9 0x38145dd8e07177a)) (q (w 0xb9c282824f0232 0x141412781191c02 0x382e56e8dda9c0b 0x135445d818912b1) (w 0x343245dc50b0a1e 0x22ec6674e0d8312 0x2e0e3f78b829c1f 0x22ee70788bb1c15))) (q (q (w 0x20ba707c4ab0f2d 0x135458186e50956 0x102c2f783d107ae 0x1414706895910aa) (w 0x3846703834f0c7e 0x384465f84ab18ad 0x22ec7038bbd011e 0x46416e82e705c6)) (q (w 0x22ee7028505049e 0x10bc36484ab0d4d 0x3846285850d1c0e 0xdb416e82e31bf5) (w 0x93c08c88bb02b2 0x22ee702834f0a0a 0x384e35584fb0e5d 0x2dfc3998e0d0956)))) (q (q (q (w 0xd3c16e82e705c6 0x93c08c86cf1c0a 0x1cca70ac8bb0a0a 0xa545bf477d8efa) (w 0xdb435582dd05c6 0x1b3c70a815902fa 0x464702834f1176 0x1e8245dc505049e)) (q (w 0x38563d58e0594a6 0x164428684d51636 0x93c08c8df31726 0x16442874e178a0a) (w 0x1b5c17587b10956 0x141412781191be6 0x1ec426a8a0e8b23 0xb2c16782e10c72))) (q (q (w 0x1b5c3cf85911c2e 0x22ec38d8df316ea 0x141412781190a06 0x1c6c3cf8df31b7a) (w 0x93c08c85031176 0x331c55745918a0a 0x36f646888bb98ea 0x1aa2341c6bf0d05)) (q (w 0x5de0bb86cd02fa 0x1afe42c823f15c1 0x367c26d8e0d0ebd 0x385e287850b085e) (w 0x333a70cc5030f09 0x12ac41e4e1b8a06 0x12ac65f4e1d8dda 0xb9c16e8e0d1bf2)))))))))) (q (q (q (q (q (w 0x383e70786d49bf3 0x140c70fce091c0d 0x2444282824f0232 0x30b2710c50b0a0a) (w 0x30b6287850b09b6 0x356a666cd771999 0x356e2858d9f09f6 0x35de70884db1c39)) (q (w 0x333a666cccd0a1d 0x33342728e0d1c16 0x93c08c8bbd0a16 0x333617382dd0a0a) (w 0x1faa616cd771859 0x142c5d984db1c2e 0x381c5d98e089aef 0x33346168d771bf2))) (q (q (w 0xb74282824f0232 0x3336171850305ce 0x2dfc0be82950d55 0xb741718dfb0d9e) (w 0x464666815906da 0x2f62666c505049e 0x14141278119177a 0x35dc5d98e209aef)) (q (w 0x12ac5018b829767 0xd2c3af8cbf18ae 0x2ecc282824f0232 0x2ece66682dd05ce) (w 0x303c1a58167197d 0x4645d98e01068e 0x2ece6668505049e 0x142a607c5ef0fe9)))) (q (q (q (w 0x2444666c5051c3e 0x5ac0be86ce9aef 0x1aac0b386a682fb 0xb8c5d94df982fa) (w 0x37ee6e987ea9767 0x1c32704c60b16ed 0x18b2705c6e702e6 0x3682706c7eb1ba6)) (q (w 0x140c3d0879f09b6 0x2ecc38d8df30f66 0x141412781190b22 0x54c23d80ea8b23) (w 0xa544ac4bb3829a 0x385e3aa88ec9b43 0x265270fc3370ae9 0x13546664e218056))) (q (q (w 0xe4423a89e89c47 0x154452884ca9c4b 0xb5424f84990746 0x3896712886a9c4f) (w 0x38a621b827f12c5 0x1bc126836b02ad 0x14146bb4e2b8696 0x13546d0850c9c5b)) (q (w 0xd2c0378e2b049a 0x33ea6d0c1af1c5a 0x12742508d970312 0x1bc408182db006a) (w 0x16542c4834b1b42 0x16442828b951996 0x33ee16e80eb06ba 0x315c6d0c60d101d))))) (q (q (q (q (w 0x30b45de4e2b8eaa 0x624616c9590a1e 0xffc5324e2f82ae 0x1bc10d8e2f09ea) (w 0x1672532c34b0a0a 0x8f403c824b07ca 0x388e7118e2e9c63 0x38ac1a58a651c62)) (q (w 0x3ac7168cfb0bc2 0x41422f845905ba 0x164432082e714ba 0x38b2532c16706ba) (w 0x365c14a80bb00e6 0x12842658395088e 0x127c24c83a50052 0x31cc16a8b39166e))) (q (q (w 0xb7471285e30bce 0x29741738d0514ca 0x16440b381050a0a 0x283c5954a6586ba) (w 0x2cae0b385051222 0x1d7c5c084db1489 0x1bc7114cfb9706 0xd2c16d81030382)) (q (w 0x34145ca8ccb0aa6 0x1572712c2dd01d6 0xe6c3a58e2d96a6 0x1d2e0e6807900de) (w 0x33ec3a5834b1c45 0x38942f082d305aa 0x190408282dd01d6 0x2cac22c845f1a0a)))) (w 0x16440b382e708a2 0x19042e48a6506ba 0x93c1ae859114ca 0xe97))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,15089733908562725388294),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,657604719695413264),(16,12027736547206386761800),(20,109412682498185),(24,1071953480082710663),(34,65289410570967669760229511),(37,896308694488260742),(51,8707709976289488486413),(61,626464157735231702525732356240),(63,24181431194046605044023303),(67,122406174417886809864421391),(81,113261375783055),(82,8781713157805590560972),(89,71334740848004539675189385),(99,8117414157133615882380),(109,27808651428791457931272211),(113,64383048328715367900954771),(114,8117409665079062012051),(122,1012654900665982928595003260938),(140,123160269013145),(146,1139547611231699131),(151,76473265962750964663812252),(155,12483526811),(156,8412728724089973891266),(159,1026919682966642856),(187,702645114417979425),(190,83569393541137),(206,20771540470983943131799324541116284994),(208,123155570950240),(209,8264983604474263158880),(211,194621209362531),(212,873790146729820294),(213,873792345753075846),(214,873796743799586950),(215,124804368777350),(222,14905419600110310195234),(223,873791246241448070),(224,873793445264703622),(225,873797843311214726),(232,107214464712872),(235,2089335797133173826439968242941962),(236,1324114368224616454),(245,1425454),(249,133606435250206),(251,75264229494205887253414082),(254,515041091202301341315915432076),(262,10994520702001000833034),(263,10994736881380184383498),(274,837765199746654346),(275,1053944579064430763),(276,1053937981860438154),(277,1053944578930204810),(278,1053944579064422538),(283,62870046285209169762017416),(296,19647258443764787920977935),(317,3947895998188370518033),(331,9150454358652851724408),(334,626472923923402159352547131552),(339,4427745561524495081490),(345,111612913737874),(349,1099011912359174291),(350,1089973376486105234),(352,16711983320),(354,20771621605574722358532351492748804162),(356,134704335896755),(360,8966135536155113177242),(381,1139544858761240749),(384,8781708649255677567146),(391,6936818042713054355603),(428,1135011022429847708),(451,1121521663621824651),(463,1468229558448218118),(469,8670969628123868012742),(471,1035941177416278150),(473,76472675437228434505547921),(474,702611024255606816),(497,128656686547147),(498,113263389532298),(499,128656552321162),(500,128656686538890),(501,10470252679),(502,4612194984015663063088),(516,1094503917638443206),(526,936862535504150670),(527,76473561164692741804105885),(549,123159329751184),(550,1067475718978773158),(555,34458075581672228735066130),(560,133055135768722),(561,8264843959344669614112),(563,564568668182832007651624870082),(564,8265069192108703219744),(575,626472622208496606211439231148),(580,1094498417932353582),(595,544988886527975456),(598,8412557569709464420508),(608,1013422079767593006),(609,68917073752787108832157841),(610,116009685147786),(614,133603280773274),(624,123315045737123898500644930),(626,138548934877277),(636,138553499295900),(637,508960090112655377),(649,127558852821199),(658,517973337956999210),(659,122060086124691),(661,999917878424813703),(662,16242229475),(663,16242262243),(667,842268248611438731),(679,8191327228716099788826),(690,168800160858396484364908356664655144878146),(693,95667175825440),(695,13282196222757367775272),(698,1094503914685292717),(699,73449401725068866288173190),(700,136355080093864),(701,128108541313192),(702,136355079848104),(704,103908211154969),(707,481939042305957930),(710,1053968771541745838),(712,122602056581167),(723,20771641885506027784754795814830178338),(724,562999986703556637),(725,481935193277063238),(726,2515288693821595332952751874785324),(729,8781708637711678005421),(731,138554371817676),(732,130307833036972),(733,138554371571884),(758,4612231017211802509372),(759,508960090381475872),(760,126456723087424),(761,864786795630829615),(769,9150688575525389566132),(770,1117027414004367540),(771,623997044361362754163825082568),(772,1135043461982617780),(776,213863065600102),(781,76473708765685620539818156),(798,15772401839),(801,14351864145614343323654),(802,563012083009683516),(803,1139544311153205436),(804,11031603344631304355874),(805,15089887040847405711394),(806,3350797),(807,3350805),(808,14499591230488700059682),(809,14499591248083033849922),(810,222109402808422),(811,8228094636420488282251),(812,3186983),(814,3186987),(815,3350827),(816,3350833),(817,34458075442046894512341010),(818,105564995961004),(820,3350845),(821,80273610948675),(822,1121529911972421813),(823,224308426063974),(824,14647165200672710262850),(825,3187015),(826,14942313105852063088706),(827,15052993570294320398402),(828,3318087),(829,133055471313042),(830,80273610948638),(831,8633918497494601515146),(832,297135835857880420980431011864),(833,810742502202146832),(834,1035908187906162790),(838,2434149150677748454006948261855266),(840,1058448728514674830),(841,15772426447),(842,1089951383434608754),(843,1040456872140914830),(844,4612194984015730008111),(845,80273610948720),(846,702641815480746012),(847,1116972981198831736),(848,1053922586415644778),(849,125903880405126),(850,15705358563),(854,16040878255),(855,139104597278893),(859,8412728722990328021142),(863,8966189605742276329645),(872,684627416971264024),(888,12483518599),(889,136355885244595),(890,74962182506742967994884294),(894,8707655931444491026493),(898,66498483964537087903039633),(906,136355885326525),(907,136354878455872),(915,68915893003518413156712602),(923,1139540462862344379),(925,837749804301860922),(927,864771402066083904),(928,130307833077937),(929,846779546028163211),(930,927821796849270862),(931,80273610948698),(932,554655474912231328254576558126),(933,343045005436776453994942835416151332479001),(935,94011465785358),(936,126457998590099),(938,1026919683100868776),(939,53199119357155448965939336),(941,481935743771099215),(943,1135006073687965820),(944,127008090218643),(947,123708346933398),(948,436899197002973213),(950,563013731203121181),(951,1094477525197996179),(952,1058448728716075162),(953,873792346357121158),(954,71939757236698009872507022),(955,4612231007314720849945),(958,9150021953706405380121),(992,1026942225236975816),(1006,4787193422950786419182440184782988),(1055,8264925050529462878257),(1056,13429788191944845393964),(1057,864786793550454801),(1058,864786795631353905),(1059,508960089509019718),(1060,1026942225639678146),(1061,999917878022160519),(1062,216198623455862801),(1063,35737282281489),(1064,9150621011629736509529),(1065,292766414593564689),(1066,1117015863091658841),(1067,783720353071489158),(1068,8966189605742276329642),(1069,62126769307665),(1070,481935193411280922),(1071,9150593986187708997784),(1072,623996742166823858302160109778),(1073,1026940025743884441),(1074,436897547735801887),(1075,1035907085978312785),(1076,11946762390),(1077,138555110105300),(1078,74962182506742967994745030),(1079,1071975472530317447),(1080,999914579822764167),(1081,4827778053430401524721642693476494),(1082,8412670175645416308881),(1083,4787213233618450788608549353701516),(1084,114905475383328),(1085,133603280773290),(1086,62126769430560),(1087,85769423954013),(1088,702623118883528763),(1089,544997683828563985),(1090,8412715208892306628743),(1091,92919940644966),(1092,481917598943272974),(1093,123158188392481),(1094,8965991420966902775942),(1095,129207850967130),(1096,8670987650768647307402),(1097,127007553347786),(1098,508942495175229478),(1099,563016481123033141),(1100,544997684566941737),(1101,122059818082454),(1102,1062978716488294539),(1103,1040453574210150550),(1104,139104596893867),(1105,68723839295520),(1106,563003284097818655),(1107,1071984270166999215),(1108,1139547611231568050),(1109,7084252339176946802719),(1110,1135013220513423484),(1111,1134987379708313724),(1112,1008886590141939808),(1113,2028448957264014187371642338213922),(1114,76472970819351584162988192),(1115,95667175825457),(1116,9335079445721964413122),(1117,76472970675220451356410024),(1118,1071983716719780010),(1119,1139536612692541596),(1120,14899863727),(1121,98410317701146),(1122,16980418780),(1123,869298093920985248),(1124,1139516820342284448),(1125,127005539819670),(1126,589326561757607511420547760262),(1127,14315123807345938333762),(1128,16980418748),(1129,127558852591791),(1130,1040453574210240662),(1131,1949921),(1132,133606032556210),(1133,16309330098),(1134,846779546229497995),(1135,103366643826827),(1136,999881590447358086),(1137,8781708627814328426662),(1138,14899765398),(1139,1062978718233223343),(1140,9150125545847710670880),(1141,136355683762240),(1142,1139547611231699122),(1143,1094504467595583658),(1144,15503990991),(1145,1139547611231748312),(1146,127005338452110),(1147,1134992872366907451),(1148,8486340029205837258813),(1149,8929061886975671803965),(1150,133055806841033),(1151,130857387450534),(1152,932325396946477102),(1153,16309330130),(1154,9334975834338937225364),(1155,999917878827466899),(1156,115462613680263),(1157,1035923583082487942),(1158,106115422920874),(1159,589327166737071193744689201294),(1160,138553498763357),(1161,1071985917487980717),(1162,138554371612844),(1163,127007485812883),(1164,68723839074333),(1165,4612167936026263920666),(1166,6494024117452704669832),(1167,563012083009732650),(1168,7637699726526800527495),(1169,563013732679901276),(1170,7969930299079226892424),(1171,508966138030710801),(1172,12550840474),(1173,563009333223710749),(1174,3948013091778883608607),(1175,481917598876090382),(1176,65591900464948588764602508),(1177,9335151502765642449052),(1178,562985691509030944),(1179,1053944579265749130),(1180,12684894273),(1181,97311141625888),(1182,12684107808),(1183,11878801440),(1184,9150639005139001606187),(1185,130300517253180),(1186,1071985919098314891),(1187,1071985919098216587),(1188,35738087587869),(1189,1089933788496666641),(1190,508963937866752047),(1191,71939757146605670185435184),(1192,508932599234830350),(1193,1117027414004408500),(1194,1071960626908471438),(1195,103908211294240),(1196,113259362132049),(1197,133605831188693),(1198,1035911484024561697),(1199,133605831123122),(1200,123708951306390),(1201,563012083009585200),(1202,126455515504774),(1203,127007486197902),(1204,8412670174545703395522),(1205,7084252354570109820987),(1206,8412715218238961189014),(1207,8191291231262544814215),(1208,999917875740459143),(1209,122059885191318),(1210,1026944424662892738),(1211,7084401006900703273116),(1212,8302034751048126152861),(1213,9187505493132019597506),(1214,136352328163480),(1215,7084387452663326171179),(1216,8781677113610308010119),(1217,8191327255111224582282),(1218,122059818131655),(1219,544997684567400496),(1220,9187577553475574890696),(1221,563012083009781840),(1222,1035925782508257414),(1223,8633923006042299809964),(1224,71939757254709658328088714),(1225,8302034751048125776022),(1226,133603213492374),(1227,1013431976446238880),(1228,544997684231667760),(1229,436899197137412125),(1230,133603213525146),(1231,1094496768530497683),(1232,134698563764284),(1233,9187523502576551821372),(1234,9298172445125053251740),(1235,139104060383445),(1236,1139547611231781084),(1237,9298212923638247186507),(1238,4612194984015730270287),(1239,136905573867689),(1240,94018714427538),(1241,136905573990569),(1242,8154384215269987958920),(1243,851278747542053002),(1244,121502545149984),(1245,133605831098555),(1246,562985691509047322),(1247,1040453573807358087),(1248,1071983718934585510),(1249,1099011915513651410),(1250,1121520017173266582),(1251,6936818042713121456274),(1252,1053958323832209555),(1253,508960089509019662),(1254,563012083009732682),(1255,13355909257),(1256,414381198463688735),(1257,8412728726838417309849),(1258,3948017612972643049501),(1259,123617277192009961460531234),(1260,5756068777307792465944),(1261,515043509127709532471063355532),(1262,127007687565462),(1263,1053965471932612704),(1264,8781650092566124912779),(1265,1139547610359202005),(1266,1949903),(1267,134156727894203),(1268,69521425955102886645530818),(1269,134156727894183),(1270,508966138500882511),(1271,1121529913046409394),(1272,15772401871),(1273,436892599530430478),(1274,436892599530545169),(1275,9187491979575096328262),(1276,102815746965565),(1277,414381198463688733),(1278,4169401058206027079705),(1279,508942496047685664),(1280,8781690634858375987335),(1281,563003285842886688),(1282,436899197539844125),(1283,68723839246368),(1284,8412728729037172129949),(1285,1094503914617913483),(1286,8781492450084345192587),(1287,544988887400054809),(1288,914281307998478367),(1289,10805059632),(1290,134698563895388),(1291,53330676514841),(1292,119303521927200),(1293,15503966415),(1294,563003284097818649),(1295,1053937981860438159),(1296,8486304010307980386438),(1297,1089998118316605641),(1298,1139544861848600780),(1299,4169450602749730758703),(1300,1121523315976691881),(1301,136905506832565),(1302,562999985160208413),(1303,1139544861915447469),(1304,122060287918215),(1305,564568668182813988854263464093),(1306,436899747295928345),(1307,4612095881731566354463),(1308,1067476821644869837),(1309,626472924144776597936163848386),(1310,569520428339942000254892179650),(1311,35738087759904),(1312,9187577553475574964424),(1313,74961665957367710314201286),(1314,414381199000559647),(1315,76473561155699288189870284),(1316,1089973375546343570),(1317,122105197422654854925770786),(1318,1026942225639629000),(1319,4169446095851568226321),(1320,133605831155925),(1321,481935193277063182),(1322,111606604980306),(1323,62871706699349633019265160),(1324,508960090381549647),(1325,8781690634856429830279),(1326,15772475614),(1327,563003285842837578),(1328,85218325913682),(1329,136905506963637),(1330,343045005923554284482582925590885363343385),(1331,133055404171465),(1332,414381196919914515),(1333,563003285842821152),(1334,9298276039463033012434),(1335,1139535513248047272),(1336,3948013103325701726225),(1337,1040453574210502857),(1338,436899747295649817),(1339,563016481593065532),(1340,75264118786709951224545474),(1341,127008492896391),(1342,360331405865246737),(1343,360331405596811281),(1344,67103352927869812387471434),(1345,73450951463264434129584322),(1346,869289846577012881),(1347,1008927826257715356),(1348,4612167953620597465117),(1349,4462655056206179564921321405194380),(1350,136904298954960),(1351,127008090243279),(1352,123616834470152191827386402),(1353,123616834470152191827263520),(1354,109406776320014),(1355,508950193568473105),(1356,76171477315273469722001586),(1357,16644907208),(1358,1013431975707648145),(1359,562985690770702365),(1360,73450656274819160408129730),(1361,106114550431790),(1362,73448811145479500027363354),(1363,134156726722611),(1364,8781442908838572466311),(1365,614091710252350761071015035030),(1366,414381199000559645),(1367,1139516821147631786),(1368,53330676514847),(1369,8781650092012006416459),(1370,122059884716167),(1371,1121521666105114818),(1372,70428415494743934446977218),(1373,133605562712211),(1374,71938244396500788295458962),(1375,1139544860907806752),(1376,136905506963669),(1377,4612194984016132972623),(1378,436899747295928349),(1379,1058449279075868826),(1380,4611978784841914384401),(1381,1071983720075436198),(1382,9335079443521531822237),(1383,76473265980758765432438941),(1384,116004651491402),(1385,563016481593196636),(1386,1089993170111594694),(1387,116004651491354),(1388,1121527164602958025),(1389,1094503917571219669),(1390,508960090113040416),(1391,1121529913046163637),(1392,1094504467595583690),(1393,139104530219221),(1394,122060287819929),(1395,1139544311555596466),(1396,139104530219189),(1397,71939277553795349765021835),(1398,1139516821147566234),(1399,1135043461982617789),(1400,1040453574210011271),(1401,1139544311555645621),(1402,846779546028187787),(1403,1058449279075721355),(1404,1071983720074649671),(1405,977334450822586399),(1406,127008492945543),(1407,76171514204269013838307544),(1408,71939720181062681064751242),(1409,9335124487215729164461),(1410,76473302905787504613982402),(1411,8560329705974868410566),(1412,8560329705974868410569),(1413,1139539913106481325),(1414,1090000867967975594),(1415,76171514204266814009647305),(1416,8781695141208057569449),(1417,102815478497427),(1418,102816485187738),(1419,4612194978517702271008),(1420,73450914538227447536754838),(1421,1139539913106366621),(1422,1139531665762648237),(1423,1094478076094660755),(1424,70427603630808318149271692),(1425,139102986313901),(1426,1040428282691272873),(1427,103366643761299),(1428,544755278406032920444406988938),(1430,481935743771074586),(1431,486447590205251631),(1432,936862535503716487),(1433,1071971074416189575),(1434,8929224046804464746642),(1435,8486502188486216564879),(1436,8486502188486216564870),(1437,4612194960923368357905),(1438,71938244391981243870298246),(1439,684600475714592801),(1440,117111881121927),(1441,1008859097451601967),(1442,127008761307302),(1443,8523422699330777702594),(1444,1094503367748239538),(1445,1134992872366891040),(1446,837748699420827695),(1447,15369625702),(1448,1071984270166843558),(1449,128108004450454),(1450,76171108344370893549813914),(1451,1071983720074961031),(1452,1040453574210429078),(1453,508942495175229454),(1454,999917876545765523),(1455,999920627606536339),(1456,292766964282294289),(1457,1071985919098724522),(1458,9335169500120178032760),(1459,113259361722383),(1460,508963937799503889),(1461,11946811527),(1462,53332354015257),(1463,66498779112442267255906444),(1464,102265051283483),(1465,623989790068512244248981635227),(1466,927847080649941007),(1467,1089970077414260850),(1468,69521647212432485109850214),(1469,564559297937638673671957897362),(1470,589330187833995492820373520522),(1471,98967590600734),(1472,837768498281513018),(1473,98967590600794),(1474,71939498793112749145948328),(1475,4169446099150908809230),(1476,71938244450550581296488618),(1477,76473708765672976156090523),(1478,4612194984014454849553),(1479,9335169527061300076717),(1480,9335169527061367193780),(1481,864790096045736000),(1482,1135043461848514738),(1483,864749957629435968),(1484,436899746691678225),(1485,102816283992218),(1486,8966189605742276296870),(1487,8966189605742343676070),(1488,12550840490),(1489,130853629149353),(1490,1139544861848338604),(1491,1139544861848338603),(1492,130307833036971),(1493,71937949244090909535092874),(1494,79168125919262),(1495,1139539913509036205),(1496,96218677321870),(1497,465519862336850895076083253388),(1498,1139544859902181549),(1499,136905439699145),(1500,8412557569709464420502),(1501,9150287705671201398812),(1502,1116976276981891161),(1503,15503966383),(1504,8264979100320718872634),(1505,1076475771407745158),(1506,282281160255261575416230772770),(1507,68010268631032906560807060),(1508,73450730043775005798588550),(1509,1121521666105172172),(1510,1121521664494239879),(1511,8670987641421523443850),(1512,563003285842837530),(1513,8412665669296540106899),(1514,1089998668676251814),(1515,846779545893945483),(1516,1134992874514612256),(1517,76170628670472686065156252),(1518,1139547611231781052),(1519,4612194978517701885969),(1520,138553297805468),(1521,124801818386474),(1522,128656552321179),(1523,1053911039865626654),(1524,8781690634856295686279),(1525,6494042137350181625991),(1526,8412728724089973784721),(1527,1004399485672153223),(1528,932325396946477086),(1529,589330187723269991831885406374),(1530,1071985366658310313),(1531,65289410570967669760229521),(1532,599232500440079157037668876488),(1533,1908953),(1534,138544975421470),(1535,1094503917571219657),(1536,9187550532427431927977),(1537,9298253517067185127626),(1538,139104060145757),(1539,130857387704489),(1540,133605830836371),(1541,1071953480082833547),(1542,941344690761965702),(1543,436899747430260768),(1544,136902151077918),(1545,129208119345182),(1546,15771574302),(1547,1071984816164249742),(1548,508966136890007569),(1549,68917073752780512433815712),(1550,4612167936026263937053),(1551,292766414727798813),(1552,562982392370028573),(1553,436884901942657053),(1554,1135030261869674529),(1555,9298276039463032750258),(1556,8929061897423448850567),(1557,563013731270271005),(1558,76171477148607293730594848),(1559,71939831077705953421156518),(1560,71939498851659544301764776),(1561,601696894136758918143689146432),(1562,8781708650907428307148),(1563,71032620078056829302931594),(1564,130857656164558),(1565,69521425955100687219212422),(1566,1094498966211616915),(1567,71938244396500787288752267),(1568,9150657044280012767398),(1569,1695919),(1570,4612194984015260246045),(1571,71335294344913888814252206),(1572,873794546185683082),(1573,8265069165717538734161),(1574,932341339932188702),(1575,15101190319),(1576,9298230999068712468650),(1577,74961887183134171456864304),(1578,71939498851661743459262606),(1579,1116991675178483832),(1580,106114751783032),(1581,1103503968993714326),(1582,85772310077578),(1583,1049431082355728518),(1584,846779545692528779),(1585,103366643761319),(1586,846779546229465235),(1587,8633945524040638021806),(1588,1135043461848514747),(1589,1139541010403442861),(1590,8412728729038312980637),(1591,6936818041613878378638),(1592,139101979648157),(1593,124806650757288),(1594,1026923531391565992),(1595,564559297457987292910505246854),(1596,8412526040113757872262),(1597,1135040155125457008),(1598,1135035762783518832),(1599,1116978477884440669),(1600,914334090999971996),(1601,5111783788315420777692592915284168),(1602,725141668923932751),(1603,4612194984015663161404),(1604,4612194984015327404061),(1605,436899746691678238),(1606,8412557564211637756058),(1607,71939757079054428111249543),(1608,869298093920854161),(1609,7121285483450149871763),(1610,851249056633938012),(1611,18777373889419200718953653516160606242),(1612,1049400840886288401),(1613,9335169523210190807213),(1614,9335065932719629418634),(1615,8634121186415935275143),(1616,1053944574902657067),(1617,1071952929991278727),(1618,8781501455634198216843),(1619,842270998262898835),(1620,10133684248),(1621,508963937799495697),(1622,76473708765685620539818161),(1623,9298230999068712509610),(1624,76171477315282263801692328),(1625,133606165790750),(1626,127001244287006),(1627,8781672599017242329258),(1628,16711966892),(1629,1076490618572988554),(1630,1139513522210095258),(1631,810742502202212376),(1632,1053941280395296874),(1633,4169428074853908602897),(1634,846779546028318867),(1635,1026919682631098536),(1636,554659402592785821868665602096),(1637,9298253493974018179244),(1638,9150512885652569948192),(1639,927840490828922958),(1640,85765866643483),(1641,70727916101855220691492895),(1642,486447588594638895),(1643,1008919573410086987),(1644,3948017612972643278879),(1645,8929151935873978343439),(1646,67706708771828323725033504),(1647,68917036670121387039621213),(1648,1008905284121591904),(1649,85768014356507),(1650,1008885483583037465),(1651,37783101309056311812956207),(1652,1035926881885814886),(1653,3947868970543292342289),(1654,8191291231260732776587),(1655,62126769537071),(1656,15436029982),(1657,8781501455634198249638),(1658,35738154688537),(1659,138554371309709),(1660,8265069139324829949967),(1661,623978001492046316842615717919),(1662,123160268374094),(1663,508942495175139357),(1664,869298093920878737),(1665,8781496958631842013354),(1666,138555110088899),(1667,1094480824873885835),(1668,134156727763131),(1669,1076485117055426698),(1670,869298093786661009),(1671,1067480120246526125),(1672,554649731186228904835267952719),(1673,8781708621766947094667),(1674,9335124487214856773802),(1675,1013428677307007121),(1676,564568668182813981154997411985),(1677,564568668182714883271296229521),(1678,563013731606028348),(1679,68917073730263064254103705),(1680,66498926925102680015872140),(1681,508942496047562769),(1682,1139547611231649980),(1683,4612194960923368480800),(1684,3984978655114472939567),(1685,37783101309053013278023727),(1686,1067411942136045615),(1687,8744783633163631526082),(1688,5050884559977448772069167811788957),(1689,616563056637872157411526312093),(1690,941321049181347888),(1691,355810211904405535),(1692,508932599234945041),(1693,73446855664506345412321311),(1694,1071985917487882413),(1695,16980476085),(1696,8781438402490165370912),(1697,554640663541551473820693028912),(1698,9335174026259726770348),(1699,626472924218586081233351319709),(1700,995357646566055968),(1701,544999883926241328),(1702,4624946529753612201201024460103825),(1703,616563056637872164009267445920),(1704,472934588944343054),(1705,355810761995796497),(1706,65591900352349801517555852),(1707,1135043453593067613),(1708,8412557569159909957800),(1709,1134986277444845600),(1710,9297717512835627745297),(1711,76169411027718040785748122),(1712,127008761438377),(1713,292759817121046542),(1714,4612194984014522097681),(1715,126458870571104),(1716,7600761188634916823101),(1717,8781582520427289559175),(1718,9335174031210683146397),(1719,9187550532425552830630),(1720,995398333932773533),(1721,626472924476817989062301679784),(1722,130853629141134),(1723,623996741465716937875216146464),(1724,1071952929924194446),(1725,6862625695166645092384),(1726,8412526040113757782171),(1727,76472970648195005167239307),(1728,136354878718048),(1729,1026923530921648278),(1730,49482385711136),(1731,105559156449312),(1732,139104060137653),(1733,851242456342454304),(1734,15369650290),(1735,1008859097451585568),(1736,133055940337760),(1737,78618235846694),(1738,292766964282294302),(1739,927820694585802784),(1740,927820694585835552),(1741,9335083948771232022684),(1742,139103590678684),(1743,1134986277444886544),(1744,15436914809),(1745,1134992875521056829),(1746,85772310036623),(1747,1134992872366792736),(1748,85769423413275),(1749,8412557569709464420506),(1750,69521204567150204940370054),(1751,79169199661088),(1752,3948040130970779901981),(1753,8633778841370160128032),(1754,133054732378190),(1755,1008911876090093600),(1756,927784408554266656),(1757,846779545692635274),(1758,76471679380617293550944424),(1759,927843781712404495),(1760,1139544312159625389),(1761,16241336350),(1762,16241336432),(1763,5302149134),(1764,3947959048583220944927),(1765,138554706460793),(1766,4612231017210392879133),(1767,9298194897145512566875),(1768,851283145185796126),(1769,1053955570891857998),(1770,4169401059855294529565),(1771,9334903783892463099962),(1772,16644882462),(1773,98967590600816),(1774,33853022344527157685223464),(1775,1135035756072149085),(1776,41875144472763757057525538908229812372),(1777,1134965935338553374),(1778,128658296430698),(1779,927820693310414895),(1780,4169401053255070629917),(1781,56220806644776541534543899),(1782,8633913981797057028126),(1783,869297544030847121),(1784,846779546229506194),(1785,864774697848676383),(1786,83569393803297),(1787,1116998822004064376),(1788,83572548182049),(1789,1135035762783133774),(1790,9150287688079015346208),(1791,702645111263338527),(1792,85772108308513),(1793,7600743158843915370520),(1794,7084031653450363699214),(1795,9150512885652569923662),(1796,1089970077414260857),(1797,702645112270495777),(1798,9298212968718291025980),(1799,9150422813660022513722),(1800,74961001559291691874877472),(1801,648571678561140766),(1802,8633940961610292527118),(1803,626472924476817994559859818664),(1804,122608029384762),(1805,1004401684494221390),(1806,9298275989428407902297),(1807,1094503915020837037),(1808,1094477524929470599),(1811,5030639292806548086617042710847640),(1812,4612194984015662800913),(1813,9150620987442293211304),(1814,69823805010975783040368790)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576109,get4 s2576109 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576109 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2cae16e87551995 0x154430484750929 0xb747138b950bce 0xb9c32081050a0a) (w 0x388e3a5835d0b22 0x29b41c88a5113d1 0x34143a58e230d4a 0xd742c88a6505ce)) (q (w 0x38a4364474b85c6 0x38742558855105e 0x59c08285051ab6 0x219c306883494cb) (w 0x286a6adc50f09f6 0x388e3a5835d0b22 0x552712c6a51729 0x2a12713c34b00de))) (q (q (w 0x388c7124a858312 0x16444f882e705aa 0x1e5a711c74b06ba 0x240a714c78f0c1a) (w 0x33ee3aa8cfb08a2 0x1344e783cb0939 0x10ec550849c939f 0x2a864728415087e)) (q (w 0x273c049806d0175 0xf2c2654e2f91c2 0x2d0404b849d1242 0xa545508e2f0752) (w 0xb4c3208cfb039a 0x1a945328e250572 0x14144f88e231436 0x1d2c082835d0b22)))) (q (q (q (w 0xf2e17182e705ba 0x1d2e70f82dd1995 0x40c0d74921856e 0x341c18980cd14cb) (w 0x2a866138c73066e 0xadc4908c6705ce 0x33ee2a986a49997 0x388e4ca82e718d2)) (q (w 0x248649086411996 0x2482532c10114c9 0x164412783cb05c6 0x382462b43cb86ba) (w 0x182c30688249997 0x389630686c8904b 0x356e2878d5b10ce 0x20e2717ca851995))) (q (q (w 0x182c3644e318c1e 0x10bc3634e338d8e 0x30843884e358fce 0x20c2610c797107a) (w 0x21b271bc7990416 0xe9c5a786f51446 0x27f43f44e398a82 0x2b743f449fd906a)) (q (w 0x209471888269c77 0x319e1548c669c63 0x1fa271ecbfb0ab9 0x14ec2ac4db59b6a) (w 0x37166e288349c7f 0x39061738db515ba 0x164450d81670796 0xb9c7184e4386ba))))) (q (q (q (q (w 0x390e1e58e431c8b 0x208a723c60b1069 0x392e4198e498c1e 0x39363f0860f0fcd) (w 0x38742f784db1779 0x41417388351c0e 0x390e72184ab02ce 0x390a727c3a70939)) (q (w 0x39141ae85911436 0x2c4c643cb8796 0x5041f54e438eaa 0x7440058c769ca3) (w 0x34b43f14c778022 0x21fc216863b0f0a 0x2a14285850f09aa 0x34b66cb852318e6))) (q (q (w 0x124430c8563160d 0x18e42f485eb090a 0x142c26a8a5d1a5a 0xd3c1a68cde8c33) (w 0x1354462861919bf 0x286c28282d50a16 0xb8c16e835d0b22 0x154457184ca8c33)) (q (w 0x34b624c849f077a 0x36cc3ec84dd0dfd 0x446cb8a851432 0x6a444f85e50a7e) (w 0x297416d81e90aa6 0xb7447282e31436 0x19041738d2d08be 0x227e282835d0b22)))) (q (q (q (w 0x2e94667834f1b65 0xe6c1d18e2c9433 0xd3431c863707fe 0x17841648a19039a) (w 0x34b422c889f05a6 0xb8c4fe861911ca 0x297450d82dd05ce 0x19040b381050a0a)) (q (w 0x18661e5835d0b22 0x1fc217dc2fb1749 0x18ea44fc709140a 0x18ea4feca6f0b12) (w 0xf3c1cd85af19be 0x257c1be84850922 0x109c46289fd0bd2 0x142c287803909aa))) (q (q (w 0x141412785c90216 0xe62bc80f102ce 0x315c4fec60d0d09 0x183444f4a058022) (w 0x356c5028a851bfa 0x17943a8853f0206 0xe44f886a50bd2 0xb7417382e305aa)) (q (w 0x16443208167049e 0xe630c83cb06ba 0x132a44fc34d145d 0x281624c849f077a) (w 0x217c1c783e712dd 0x1c1d489830996 0x16c4542812e90bf 0xe3c1c98e43069a)))))) (q (q (q (q (q (w 0xd46cb89830996 0x141416d898d000e 0x164432085c911ca 0x227a097c24f06ba) (w 0x11640978e2b0592 0xb8c16e8039020a 0x1644320824f0b92 0x186417383cb06ba)) (q (w 0x269c265412f82ce 0x127c72183bd0b62 0x172409789030932 0x19040828505049e) (w 0x18641e5835d0b22 0xb8c17382dd0072 0xb6c42f898c825f 0x2a146ad485f91ca))) (q (q (w 0x25be0b3834f174a 0xd343aa83971b35 0x217c164896f1266 0x27c43528ae3140a) (w 0xb7417382e3025e 0x141412786190072 0xf2c1ae8591020a 0x19e41ea80208073)) (q (w 0x10b43088655119e 0x1f4440c882f1c0e 0x297450d82e710aa 0x174c08285050a82) (w 0x12a4252835d0b22 0x16c460240218956 0x381c5b28c570bde 0xb7417382e310aa)))) (q (q (q (w 0x1904282824f0b92 0x199a097c35d0b22 0xafc19984d90ce2 0x24b4182899b099e) (w 0x8bc5de8451025a 0x25044178c570bd2 0xb5470787d11032 0x1a9457482e705c6)) (q (w 0x1644127812f13e2 0x2a52097c62506ba 0x381c24e808f085a 0x128428282e710aa) (w 0xe6c1648bb48667 0x126457183a110be 0x1f4c5b28c57093a 0x2ba417382e31036))) (q (q (w 0x4bc19989f10d4a 0x129425484ab0042 0x141412780390942 0x59c082835d0b22) (w 0x122c71e40218796 0x840b38e408073 0xcce1bd8872825f 0xd742c88a1b025d)) (q (w 0x23c5298bbc825f 0x20bc1eac42d1c0e 0x141417388551c0e 0x286c2558a5d020a) (w 0x4be1ae8591025e 0xd342d88603113d 0x4bc0108e448c23 0x4be5e087868043))))) (q (q (q (q (w 0x18664a98c5b0c09 0x190465d89b90e6d 0xc4c02f835d0b22 0x195619d887b056e) (w 0x165457482e3198d 0x21ec46885c91c3e 0x2bf434f46678676 0x2f7425084ab1576)) (q (w 0x93c3338cbb0caa 0xd742c8864102ce 0x21ec15b831300be 0x39440d546558676) (w 0x1d44338c73706da 0x26ec11f823906fa 0x27c42e186a50452 0x21ec189805f0caa))) (q (q (w 0x16441278641056e 0xf2c010833b06ba 0x18644b686388cab 0xc4457682d51716) (w 0x186c5c885b5047e 0xcec46882e70c33 0xd742c88a5d18ce 0xb8c45d4679849e)) (q (w 0x19042e48b8f05ba 0x23441ae8591049e 0x19e633c82e70676 0x823a8c2e31c85) (w 0x8632a83cb0cf2 0xd742c88a1b1c89 0x1032010c6550042 0x150e2e883cb8a86)))) (q (q (q (w 0x1df232acc8b0e41 0x170c390842d05ce 0xd742c886410e5e 0x2a1435546798042) (w 0x2dfc33c8e0102fa 0x8408282dd05c6 0x19e6306873282fb 0x840be872b05ce)) (q (w 0x5f63528c688043 0x354338477d8aea 0x26ec1898239047e 0xcec15b8d0710f6) (w 0x20ac67586c48ce3 0x91414d485f8f26 0xcce199842490e7 0x242a45dc1230f0d))) (q (q (w 0x1914397496f806a 0x297444486e4934f 0x9fc040860d0dc6 0x1bac65f8a850d4e) (w 0x1b9c16e82e705c6 0x164417286cf0daa 0x380a50cc02106ba 0x286c37286db07aa)) (q (w 0x164430686e314ba 0x1b3c50c8dff06ba 0x8417386eb0dce 0xb9c37543d585ca) (w 0x1ba250cc2e50042 0x93c4908a2f8c16 0x16441ea82e31432 0x2486172802106ba))))))) (q (q (q (q (q (q (w 0x21ec10389510dcd 0x249a50cc0810676 0x28645c886e70b42 0xf5416e82e70676) (w 0x286601082e51242 0x286c26a85ef0db5 0x8fc35286e70e6e 0x1b6419d887b0ce2)) (q (w 0x1a9c5428e01145e 0x32fc3758c9b1432 0xb7417282e705c6 0x841ae85911242) (w 0xb9436743d587aa 0x1fd2010c02107aa 0x18343fc43d58c8a 0x34a437f47378fe2))) (q (q (w 0x1e5a490c7010e16 0x154c5ca4a1999ba 0x18344174a2f85b6 0x2f41e3804c94df) (w 0x11445564a95816e 0x2ed666d86c6971f 0x317a5e0c3f317c9 0x92c67b4205840a)) (q (w 0x17ce12785f297cb 0x14da42cc5bd10b1 0x16f435f45378266 0x30161a28dd68d7f) (w 0x229a5bcc80f16f1 0x16fc3ba48a78b8a 0x316e2e38d6a8eeb 0x184262fc63f1ae9)))) (q (q (q (w 0x33c63246118396 0xb4615482d0819f 0x291a632c6ad196d 0xe4c5874a4789ce) (w 0x1a36299868c961f 0x346a2d6c5350b59 0x5a45b04c9b8306 0x32ee0b4884e996f)) (q (w 0x34c266dcdeb1759 0x140c71c4cdd8a02 0x323e2e08c8e99bf 0x2c3a523c5fb148d) (w 0x5843b44b0f8786 0xc4429e87548ed3 0x2cd267bc90d0b32 0x331a59acab5005e))) (q (q (w 0x16243524d07847e 0x346e11c82288b13 0x1d4619d88d10ea1 0x2e32696c5a31005) (w 0x8fc23f4d3184fe 0x11fe19d8b9115da 0x356e4018a5d1001 0x3343388cfb05b5)) (q (w 0x17c1148135002e 0xcec15b887b0626 0x35ae1be85e299f7 0x82c650827f0d85) (w 0x32aa6bac319060a 0x16fc1f24d979aa2 0x1c4a6cdcb0d0b32 0x137c37b4db3824e))))) (q (q (q (q (w 0xad46494dd78f0e 0x13a4690851a9927 0x37ae0b186a89a43 0x1c4a4ecc9d90d9d) (w 0x1c326fec73502b6 0x315a6ffc72f02b6 0x315a19ac337066a 0x1c44701ca85068e)) (q (w 0x274e4e9851e9c57 0x37aa716c2dd1995 0x22226f5c9d902b6 0x2e343c24bb5976a) (w 0x225c2988bc49c73 0x1a662d186991132 0x225e28f893113b5 0x21ec1b682391b79))) (q (q (w 0x238a44cc2dd0676 0x6b2471c1db0b82 0x17146204931856a 0x87c67b4bc583ca) (w 0x30843994cf78b82 0x38f6306878e9843 0x31ca720c2e31995 0xa2c1478bc505ba)) (q (w 0x39163568c689c87 0x231a728c60d1051 0x302c5be48c78696 0x390c0f285c506da) (w 0x37fe6ff86e696fb 0x201440585ed1005 0x56c38145ed900e 0x1a946338c269c87)))) (q (q (q (w 0x9fc3604e53856e 0x137c5524e559046 0xadc3a58e529caf 0xe345214e539c62) (w 0x31a47184e5986f2 0x394e729863d0d4a 0x15a62b485671165 0x1fc2459c1d51165)) (q (w 0x200272dc92b09be 0x63437186c11106 0x208a72ec1850312 0xc9c34c4e5f8c1a) (w 0x18a234cc74d0ba6 0x168c30686991a96 0x1e3c4108b7903d6 0x394c138860d1052))) (q (q (w 0x1c0a34cc2dd1c62 0x39743844b799776 0x1c225ddc60d1cb6 0x2eec3c74e5b9cb6) (w 0x396a5ddc5a30c1a 0x2eec1b68ce90696 0x20a43c788210b46 0xb7472986990c1a)) (q (w 0x24aa34cce5f05c6 0x1fe2495c71118fe 0x5640c6880917be 0x315c54286c9107a) (w 0x1e5a5ddc2dd05c6 0x20d441785a31256 0x2eec41a492b907a 0x396e04087329777)))))) (q (q (q (q (q (w 0x31640f58e5d9112 0x1b245dd836d04e2 0xb8c62b834b150a 0x1e5c417892b05ba) (w 0x7aa34cce530d32 0x854135492b8c7a 0x2b42d080669777 0x95421882070b9e)) (q (w 0x6545b386c11caa 0x183467487e11002 0x31660ac836b06d2 0x25d414a840113b5) (w 0x10c428f851d0d82 0x27a2730c80f084e 0x110c5f6897508b2 0x39541b68247112e))) (q (q (w 0x203c73085d104e2 0x1db43f84e618fc2 0x39823b6c7090652 0x33a44d2876d0c2a) (w 0x316471e8d670c1a 0x27c417182e505ba 0x18f40f580211a0a 0x1db672986991c62)) (q (w 0x397a4d2c2a11459 0x33a23b6ce510eda 0x2b5c24a4a2d918e 0x135408f83bb0fe2) (w 0x147c28d8bb30736 0x34844078abb132e 0x13b45458bc698b3 0x90c6908c5912ea)))) (q (q (q (w 0x203c674834b06da 0xb9416e8d050c1a 0x1db46b3818d05c6 0x38c431e81eb0042) (w 0x152412b476d8d32 0x1b2413f843114fe 0x1fa40ca873316ce 0x49c4d28aa48a93)) (q (w 0x1c441948c7f0ff2 0x394c718883d0f2e 0x330c39949a58eda 0x2a141b686c904e2) (w 0x6341718b2b0696 0x1fa40108809134a 0x38c431e89f103d6 0x1db440d8835104e))) (q (q (w 0x846c846998d32 0x26962e18cde8edb 0x38cc6da8d311059 0x1db40ca8a8b8c16) (w 0x7ac6e5852f134a 0x1db66e2869914ba 0x1db4595c2e31789 0x1db634c8a5d0a5e)) (q (w 0x1c0c3c483290bd9 0x2a2c6e545ed9016 0x2a82545c52f134a 0x171471182e318ce) (w 0x2a8652e8641056e 0x1e243928c1d1005 0x10c46f14c598e06 0x1cb45d686ab0e42))))) (q (q (q (q (w 0x378e71c86b099bf 0x1fca711c791169a 0x334c48d82a11cae 0x248271cc3290242) (w 0x38e671c870b0b46 0x297450d8cdf1c46 0x168c6a586269c47 0x352e3c88b4d1bae)) (q (w 0x8462c81951c45 0x1db452e8aa103d6 0x2dc448d4dd78d32 0x375c3c9870d1056) (w 0x1db452e8aa103d6 0x34e4365491b8d32 0x38dc4058735032a 0x8452e891b106e))) (q (q (w 0x1a643b68aa103d6 0x1cba3b6c699177e 0x2e34416491b99be 0x9c43058e331b6a) (w 0xdb419b8cca96e3 0xb746e28dcb16e2 0x297429789a505c6 0x332a5b8c6990eda)) (q (w 0xb743b68b711bde 0x2a2c6e24b7185c6 0x333c6e48b809517 0x337e13882951982) (w 0x23945f689751325 0x294c3fb49938886 0x135453b882d0fce 0xe454a851b00fa)))) (q (q (q (w 0x109c4c982d70206 0xd6412381cd112e 0xb7466f836d0632 0x26940f582e305ca) (w 0x2a2c6e18dcb0a5e 0x843b686990bda 0x1a6452e8b7103d6 0x17b662c880a8073)) (q (w 0x2a2e6f68e391a95 0x217a5b8cde30f21 0xdb242fcded1516 0x9c45a68cdb1aea) (w 0x1fea42fc85f1517 0x1cd43f586cb149e 0x217e42f88371062 0x13541ce840d1c19))) (q (q (w 0x25d422c851b092a 0x1f4053801317da 0x110c4c98103152a 0x91c0e68897084e) (w 0x337c1b6831906b2 0xb8c17282dd1bda 0xd660f580210bda 0xa541b683190609)) (q (w 0x38dc3af87350242 0x217c1ac87990e26 0x7ac16e82e31436 0x1a6401c8a5d1542) (w 0xe634c8bbf0eda 0x200c3ed8d111009 0x6240f580211016 0x350c40245ed831a)))))))) (q (q (q (q (q (q (q (w 0x1a6a3b6c8030fb6 0x643a286a1171a 0x1db4690846114f6 0x324c5d981331b96) (w 0xb9414d82430472 0xdb413882e305ba 0x29742f681eb0042 0xb741718e2f0672)) (q (w 0x2974550852f134a 0x200a2f6c0390d32 0x1af441f8a5d19d6 0x6243c48725100a) (w 0x8401c8699031a 0x20b2350c5ed03d6 0x2dc4444876d8c16 0x9fc363485f96ce))) (q (q (w 0x372c0f5885f0c16 0x17b429789a51b8a 0x217e34c8a5d0d32 0x217c54282e31c59) (w 0x3324401485f8072 0x316671b8254912f 0x2f1c4ba8b590735 0x2e5422f82d501d6)) (q (w 0x2f1e4358d050bc6 0x109c4b184cf0fe5 0x47c0ab851f09aa 0x2ecc0758451090a) (w 0x348416a81010bce 0x127c2f08a2e9927 0x21ac5e385511926 0xa6c12181cd1a42)))) (q (q (q (w 0xb9416e8a5d06ce 0x3302517c64105c6 0xe6a5e3c34b1112 0x265c5a34a7394e6) (w 0xdb25a3c8e5093a 0x225c5b88bc7145e 0xb8c50d8b6705ba 0x7ac34c8a5d0042)) (q (w 0x1b0c69586ba912f 0x225c5a68de704fe 0x7ac34c8a5d1436 0x1b2c13f8c58912f) (w 0x297450d8b67112e 0x33aa44bc1eb0d32 0x1b141a5836d04e2 0x225c3c9882b1bb6))) (q (q (w 0xb741718a1b1236 0x225e34c8a5d03d6 0x33046678d2b1705 0xb745c08ddb0ebe) (w 0x225c1718a851436 0x7ac350885f14ba 0x2efc01c86990bda 0x34c436440398d32)) (q (w 0x1a863f481950bdb 0x20d452e85ed105d 0xcd22f6c7e90ef6 0x1a842f6829705c6) (w 0x2974297882f134a 0x250219ac77b106a 0x9fc72d825514ba 0xcd441a81950d92))))) (q (q (q (q (w 0x20f43bd80211012 0x38aa2f6c0390d32 0x34c43648297183a 0x20bc4d287330fd2) (w 0xb8c3bd88350a5e 0x297441e83350f2e 0x8440486990bda 0x397219ac0390ef6)) (q (w 0x286c1ac45ed84fe 0x1e5c2f686c9032a 0x20f441a8a5d105e 0xe43bd80211012) (w 0x380c34c83351542 0x1b240ca829705c6 0x2a8441787970bda 0x84404833514ba))) (q (q (w 0xe441a86990ef6 0x29b201cc699177e 0xc0ec433592b6 0x69432886630cb6) (w 0x14c429a8b2e8007 0x8cc15f81ed0006 0x2224496830504b2 0x18620d2c12d0416)) (q (w 0x7b619d88d118ce 0x19c215fc2e31b79 0x1a9411489bb06fa 0x199c189805f13e2) (w 0x38c432082b710f6 0x24321acc0390676 0x97619d8cad04ba 0x184467b828f11c5)))) (q (q (q (w 0x2e2c59b45318676 0x341c5578c6f05aa 0xb741718b9108fe 0x234432085c704ba) (w 0xd6429685310676 0x84415f425d8072 0xadc43d86a515ce 0xcec1ac825d0c7a)) (q (w 0x396c12a425d8072 0xafe0f589410d92 0xb540e689611171 0x17945d2863906fa) (w 0x1c420243598bc6 0x22e447084190b6a 0x242424f86b70272 0x177c3aa88e512c2))) (q (q (w 0x1c629f82d50572 0x20d4364827f057d 0x395467542bf83d6 0xafc30688210d82) (w 0x36040ca8dd91c52 0xafe12e81eb0042 0x106630685491069 0x31cc29e87550bc9)) (q (w 0x19a23fc89f0c6e 0x21342d880ad040e 0x1b0472a8ce90862 0x376420c88230fc2) (w 0xdac6c0819516ce 0xafc4f882dd05c6 0x56401c81eb0042 0x1834674406786d2)))))) (q (q (q (q (q (w 0x12d445c851c815b 0x17a41be88b50272 0x2b8c320853f00e2 0xd340568b6480e3) (w 0x36040388359057f 0x8435285c905c6 0xb74718864103d6 0x1aaa038c03900ce)) (q (w 0x37ac4ec86ef02de 0x21cc0e88bec82df 0x13bc31d851d1636 0x1b245b487e883a3) (w 0xd663068545106a 0x16740328a6512d9 0x2a5c55683d108a2 0x1f8438486c10fe2))) (q (q (w 0x13ac12b83591046 0x18ec121823909aa 0x28c5b388730536 0x2b214dcdd904e2) (w 0x38a414d8297052a 0x17ec6c081d1026e 0x841b6847f0a7e 0xb8c03889f105ba)) (q (w 0x9740f58e3100ce 0xb7417182bf0072 0x2fcc13440678072 0x171c56e87e080e3) (w 0x2b603381590c82 0x171c056860d1c75 0x360403381590c82 0x25640c4887e815b)))) (q (q (q (w 0x2b4402850b0a1e 0x19c0ac86410b8e 0x33a43068c56815b 0x74616e88c905c6) (w 0x2b601c8067015a 0x1cca12ec2e510a1 0x1c440c486c9152e 0x1fa43fc83d71baa)) (q (w 0x974306882f1012 0x19c31e86410b8e 0x215212ec159015a 0xb9465f429785ca) (w 0x1d2462b84ab0537 0x97416e88c905c6 0x93c31280ad052e 0x1e12056c03900ce))) (q (q (w 0x1c643588787149e 0x293c3f0425d8f22 0x208439586c10fe2 0x1fe452787e8852f) (w 0x183441787330d92 0x65432085c7052e 0x2b605680670c7a 0x742093c1271659)) (q (w 0x19e01c8067015a 0x19c056ce5f1069 0xe452e81ec80cf 0x176c24f41d180ce) (w 0x1efc338855114ca 0x8a45d381eb0042 0xadc43d831300be 0x297419d864103a2))))) (q (q (q (q (w 0x20220e8c03900ce 0x7ac01082979b22 0xd666a986bc857f 0xa1b4c08f0349) (w 0x48418283070646 0x20fc13a81890e06 0x23c12c825504f2 0x19042e187db0e4a)) (q (w 0x1ff410582bf0ba6 0x844028d5b0f12 0x19c2a081d103d6 0x32b417188988007) (w 0x74616e833b06da 0xdb4171834d19c1 0x23c44482dd04e2 0x1c9432085c30fb6))) (q (q (w 0x7ac0108d5b0f12 0x29742a0800303a2 0x7b2001c03900ce 0x19c52e864119f6) (w 0x7b6001818d0072 0x95212ec25d0f25 0x38ca13acb671bce 0x2d9c1058dc512a2)) (q (w 0x1db441742bf83d6 0x269412e82bf857e 0x6540338a5d0a5e 0x952191c1ed0006) (w 0x10660ca8b67175a 0xda43fa89510d75 0x174c105841904ea 0x1a3a13ac19516ce)))) (q (q (q (w 0x21042b681d90cb2 0x2da42e782570046 0x2a5c53f820907a6 0x9fc0ecc431109a) (w 0x20bc3f1872d0d86 0x97413a87f31056 0x7ac19188f116ce 0x1504312819503da)) (q (w 0xc01c806714ba 0xdb414a825c832b 0x34320f6cb81069a 0x332c15f8209869a) (w 0x14bc17189a503da 0x29740ca81d105ba 0x2e020f6c03900ce 0x297412e82e30412))) (q (q (w 0x95212ec8f105ba 0x9d65b3820b1516 0x1b0c3f98a8b03b1 0x20ac41787e30e5a) (w 0x9742a0862504ea 0x6540e881eb16ce 0xc03388f114ba 0x1d0431d41d98072)) (q (w 0x13bc1a7851d06da 0x2dfc1b48b8284eb 0xb8c1048cc1199e 0x23c412e827503b2) (w 0x7440f581ed0ba6 0x1504001819505ba 0x2efc01c806714ba 0x844663400380ce))))))) (q (q (q (q (q (q (w 0xe241be8e5880cf 0x7660488d12832b 0x4042f384751409 0x7b622f8abb0572) (w 0x1cfc104c87d0d35 0x37cc6fa871a84bb 0x1a941688c2684eb 0x265215fc2b71416)) (q (w 0x4044c642d192ca 0x4cc5ec4323856a 0x214212ec25d057e 0x7b40f5825d0c1a) (w 0x38c432082751c8a 0x1b8a12ec0030a0a 0x183441487a9143a 0x97612e80031c52))) (q (q (w 0x1cba20cc9651625 0x255c189447f82da 0x152607f88e08a63 0xb422b6c1af18d1) (w 0x38c43208e4501fe 0x35c524425d84ba 0x349c41445ed85b6 0x18660b68cf08c23)) (q (w 0x186472888a31c79 0x976001825d0be2 0xd0c02c8bb11af9 0x87443d8317067e) (w 0xc2f84651856e 0x196e43e81ea8cb3 0x1d3c18b46638cb2 0xc4c15a81aa8ce3)))) (q (q (q (w 0xc6450b468f862a 0xf842df84208d33 0x2b341d946a18126 0x1d0605c81fd0092) (w 0x10ec5668b6f0735 0x4c0498741087e 0x1864331474180d6 0x128424c46198cb2)) (q (w 0x198e455871a8cb3 0x1d023a4c0d31441 0x186472f47418306 0xc5c15b8e308c33) (w 0x2a4a3b6c21d0e9f 0x143c21a8677147e 0x2dc02380108ffb 0x1b0403581830766))) (q (q (w 0xece4078271050e 0x142c26c84d70ff9 0x20343e1874d0fe2 0x24436047fd8c1a) (w 0x1c241b282870766 0x114452284d509ba 0x214407f82df0cb2 0x18346ec87f10ffa)) (q (w 0x141400185f11c52 0xece30c825d0eda 0x109c2168ced0fc1 0x203c3288e308ffb) (w 0x1092420c1330c1a 0x226c05e485f8b8e 0x1b042e38183075e 0x4dc1388287157a))))) (q (q (q (q (w 0x214407f849d06ca 0x18343fe850f0942 0x141400188410be2 0x3c009861904ba) (w 0xecc02f805900a6 0xece22c85e684bb 0x1b422f8c1011625 0x45c06c45498a92)) (q (w 0xae422f8abb03da 0x1a142828101104a 0xbf23fec25d0c1a 0x15240df81c3020a) (w 0x19020cac1950a93 0x27f406680d51786 0x9763fe825d0c32 0x198c0bc816d0ddd))) (q (q (w 0x18660b6867c82f3 0x198e3cf816d0e41 0x1ff63d4816d0e55 0x186439f48418c1a) (w 0x21ce1a2868e8c33 0x97612e80031081 0x1eac3d0885d0f3d 0x97612e8e5e912f)) (q (w 0x9f471882b70a61 0x20f2298c8350ef6 0x9f461148999a4e 0x107244fc7970ef6) (w 0x2b341d0843f1422 0x1d04075815509aa 0x954364807d00d6 0x25045718ae919d6)))) (q (q (q (w 0x1f4c40d86a5105e 0x1ec441a877b04fa 0x27c43cb8e31001e 0x226444f87110e66) (w 0x1dec00187b10f2e 0x23c2a14741906a 0x1d0244fc42d0a87 0x1ccc44f87e912ae)) (q (w 0x1fe4413877b04fa 0x20d400187b10a62 0xae44c6453184ba 0x14c434f8e310202) (w 0x1d063b6853184ba 0x24a410881db0029 0x38c4080876f132a 0x97440d87410d3e))) (q (q (w 0x2acc28647418a62 0x1fe43cb873313a2 0xc7418d85688edb 0x14c22b4c3630ba2) (w 0x28fc64b476f9182 0xeec1d748ab8952 0x3fc0c1849d017a 0x1b2403588ab0dd6)) (q (w 0x1d642b48271050e 0x10b441388190fa2 0x22ae28784a10fd2 0x136421680030f62) (w 0x17bc26e871109ae 0x1d043cb876f0fd2 0x22d612e87f9106a 0x24436482870ad1)))))) (q (q (q (q (q (w 0x17bc26c84d7116a 0x1fe43b787e9085a 0x20d440c87d10eb2 0x1e5c00187b1104e) (w 0x1d0612e85310e82 0x76c166811705f9 0x117c55d82db01b2 0x1a7c71881010572)) (q (w 0x97400185310e82 0x7662e081d88a63 0x26ea3a0c5ef0fd1 0x27c43a0476f95ae) (w 0x1374718876f0d4a 0x20d409987110ff2 0x1dbe298811f04ba 0x19dc0028a691259))) (q (q (w 0x7f40c186eb094a 0x2b341cd84050b6a 0x10cc21a841d0742 0x20643e88759084e) (w 0x1e5c41a87d31036 0x14343bd87330ff2 0x2b8c04586c90fd2 0x226412a884d113e)) (q (w 0x1843bd894104fa 0x1a94718805900a6 0x20bc28581370e66 0x14c4413811f0f2e) (w 0x1ec43b7804f106a 0x1db2045c25d0006 0x16404587410b8e 0x97441a85310ede)))) (q (q (q (w 0x1d042df876c8117 0x14c43b780590116 0x22ca045c25d106a 0x10d4129831d0636) (w 0x95413e856904a2 0x1d643bd894104fa 0x47c41388190fa2 0x22c26c84d70f2e)) (q (w 0x1ec4298876f0ff2 0x94612e88350006 0x9c43a0c4270ad1 0x1d642e3826b13c2) (w 0xc3d888190fa2 0x1db63cb805f00b2 0x1fa421688ab0f2d 0x209c128876d1133))) (q (q (w 0xc3d8876f00b2 0x1c4426c84d7106a 0x1fe4045853109ba 0x1d044f0425184ba) (w 0x20643e887590b7e 0x10b42b447418f2e 0x1d6413e87410fd2 0x15a63cb88190fa2)) (q (w 0x9ac13887411131 0x9442b4877b0b82 0x135c26e84d90e22 0x16441387f90116) (w 0x1ec4298876f00be 0x22e12e88350006 0x97404587490d3d 0x18f435242518a62))))) (q (q (q (q (w 0x34c1288e310bd2 0x14c4045869f01aa 0x5b4399408b84ba 0x9743d8808b04a3) (w 0x11ac61d408b8006 0x65212ec4610722 0x97459c446b8646 0x14c6096854e84bb)) (q (w 0x15b22b4c7430d1d 0x228c41442bf857e 0x1d06714860d0f52 0xf923a1c0d31879) (w 0x2cb439044138826 0x256c27a47498e5a 0x1ca40b687a68edb 0x1dee1908d3a8edf))) (q (q (w 0x22660f485c31401 0x19a44fc87d0e5d 0x19e136826f03f6 0x245a084611211) (w 0x22ce0048b349157 0x22d62e18bfb0abd 0x29021d9c5fb0765 0xae460448e18bee)) (q (w 0x5c5e986b691e3 0x12dc16046b792c2 0x246e4c28494921b 0x25061be83790929) (w 0x1bd24a8c9350f09 0xde443646f59c7e 0x6bc5a249578712 0x1d861d387611306)))) (q (q (q (w 0x14bc0d78a65133d 0x267e13e85cc930b 0x269248dc46f1235 0x291c09c49d98a5e) (w 0x1f4c1cd49e18872 0x280625b84b51036 0x22e2508c4b71281 0x320c4c44a218742)) (q (w 0x2852523c8b9145f 0xffc2cb4a158b46 0x21f440a4a6987e6 0x2a4e0b889189517) (w 0x2a86362817b0dcd 0x1e62559c3a5092d 0x1bdc3c887931912 0x2cbe504851a95cf))) (q (q (w 0x11b423c8a8f1481 0x125259ac4b70582 0x1f341cd4b4d8776 0xc843224b65902a) (w 0x2dc611181aa96df 0x1bda5c5c31906bd 0x1fea5d3c6d502e2 0x2eb641887eb165a)) (q (w 0xf8a5e3cdb30ff5 0xf543f943e387e6 0x2f4e5d684cf07ab 0x2f66017802b0939) (w 0x1eca5e3cbc71759 0x1be43d087ab188a 0x31143974bf38f5a 0x3076391872d0dde))))))))) (q (q (q (q (q (q (q (q (w 0x1e143c889d50ded 0x33643fd4c238f0e 0x30ee39a88310fd6 0x1aa261ecce31659) (w 0x1b7262cc16902be 0x56c6ff86e5188a 0x18343f04c45983a 0x18343f84c678fd2)) (q (w 0x324e2288a449907 0x335c656c9d10e49 0x24d438d4cc19006 0x332e1b287a09993) (w 0x37e436f8ce50e49 0x198e33187da99b7 0x337e401816d0f55 0x3832672c16d0f41))) (q (q (w 0x1fb2676c79f0642 0x33643974cf19982 0xc840b689a699ef 0x269c4e8871a934f) (w 0x339439149a787ae 0x337e66f872c99cb 0x47c59649a7934e 0x343613e888899f7)) (q (w 0x34465f987a71411 0x1be436b815b0e35 0x344e0b286cc82b7 0x1cd2622cc45183a) (w 0x2cfc3d04d2199b2 0x1e8419083d4967f 0x34c667687ea9a57 0x141469589a70a15)))) (q (q (q (w 0x34ee67b87f4934f 0x1e726a1c16d0bdd 0x2e3c4f44d4b82ca 0xffc4ad84fc9aa7) (w 0x2a926adca830a52 0x30f43968cd30542 0x1eaa61ec32119c6 0x14e461a4cd3965a)) (q (w 0xe3c1c884f4986b 0x35f626a8c929aeb 0x1cb26c8ccd90f55 0xae40d54db38eb6) (w 0x33943f64dbd812a 0x14a41ff876c9b87 0x230c2f3476d9506 0x372e66c88029187))) (q (q (w 0x200a19ac5230669 0x1b0a6ebc7db165a 0x240c5394de3965a 0x13b43ad845114e7) (w 0x1c8460e872d09d2 0x33b260ec4ff09aa 0x324c5394de789aa 0x37b627484ed1bd7)) (q (w 0x30f46fccbbf03d5 0x37b427f84d5187b 0x379c66984ff09aa 0x307626a8c1d025a) (w 0x1144669ca451bb1 0x3074352895b14da 0x307626a8d2b09aa 0x10b42e5c6170b95))))) (q (q (q (q (w 0x1cb439787330b46 0x34c467889a70ef6 0x172c4d3461789aa 0x1ec43d5842d0b46) (w 0x185c3cf87a30f5a 0x135460e8d2b09aa 0x185e27f80028b97 0x6146164c1d8b96)) (q (w 0x7ac5be81590312 0x37b63ed8c670042 0x33c431386151585 0xbfc6f68d3b0b46) (w 0x380c4e887329c07 0x380e17f8ded07ae 0x5640c48b990d85 0x18340f5882116fa))) (q (q (w 0x380c401882f0042 0x135460e84f91bda 0x2df260ec5cb05fe 0x843f881eb190a) (w 0x1fe430b87ed0c1a 0x172c60e87d90fea 0x29522e5c2ff09aa 0x111428f4b7d88a2)) (q (w 0x27a45c78708983b 0x13fc26a8be11ab6 0x300a5c7c5cb0c1a 0x208c4308b7d96fa) (w 0x29ca430c4d5102a 0x169a5bec4d516fa 0x1ea43a687c3101a 0x2df44078a090762)))) (q (q (q (w 0x13b443084ff09aa 0x172c3068b8f09d2 0x72c16c8c2690c3 0xe8c2dd8acb093a) (w 0x2df62de8a830a52 0xc843d387a91412 0x18345c784ed10c2 0x230a430c5cb09fe)) (q (w 0xc842f58c93025a 0xc8426a862b09aa 0x218643087b10e66 0x183440087fd0e81) (w 0x1dec399474185fe 0x1d04461c8090f62 0x1d062e588610eda 0x309a430c4ff14b9))) (q (q (w 0x1d025c7c1cf0a72 0x2e643604c858c2e 0x28b26f6c1590312 0x7ac6f682dd05c6) (w 0x1b22516c8010042 0x37b60ac81891732 0xb7417188c71961 0x206c01081eb1bda)) (q (w 0x319c516860d1012 0x1d0464284f90eda 0x2a0a3a0c5cb09aa 0xc8430687f11286) (w 0x1db24a1c7f909aa 0x1d043fc8c8310c2 0x7dc31145cb8b96 0x7de27484ed0582)))))) (q (q (q (q (q (w 0xf1445181591a65 0x344461e8cec8e83 0x218626a8be11ab6 0x176c5834c3d89fe) (w 0x282453985710746 0x13a4583c4ed03ee 0x172c27f82c1187a 0x1eb432287aa987b)) (q (w 0x7c41dc868c990b 0x10b44b185091586 0x1e7c3d687ab0f46 0xc8419283270e7a) (w 0xee63228d3a83e3 0x20ac3d58d430e59 0x7c46788d310772 0x13542a08c3d0eda))) (q (q (w 0x17a20f8c5cb0c26 0x13fc24c83b985aa 0xb043a086228a13 0x2b5c53c468d9342) (w 0x1d0626a8be119c6 0x282427f84d50d19 0x324c55c468d8582 0x1a3438d89a309fe)) (q (w 0x172c0f884d50e82 0x19605180648d1b 0x86c03785930316 0x190431e8d3316e6) (w 0x28c428483bb0e7e 0x13fc55d82c1092a 0x2e4c59687ab15ae 0x13b450482e105d6)))) (q (q (q (w 0x1c6c37c812d09d2 0x1a3419083290f3e 0x164e2e584d50582 0x1a363cf877b0e41) (w 0x13544d047418fb6 0x262616089889347 0x35d40f885cb1346 0x13546c849a38b26)) (q (w 0x299424d4ad78e36 0x17745b58221075e 0x16442cd859703d6 0xfcc6be89e90c7e) (w 0x35d423c84f507fe 0x1c6c56b89890f46 0x35d43a089a30642 0x7c62e581f10b26))) (q (q (w 0x164e1fc84011641 0x1536311854d0bc5 0x1cba3a0c1670bdd 0xb9c0f849a397ce) (w 0x2f7c35c41f18b96 0x1c9256bc7db0fca 0x29143904b218bde 0x2f7e2a6849496e7)) (q (w 0x2f9e27f846d08f2 0x2c1c26a8d5b1a55 0x1fbc2e584ff17ce 0x1db46954b0783e2) (w 0x2c1e0f884d5160e 0x2f844d0c9a11311 0x2c1c3d0832109aa 0x1aea61ec5cb03e2))))) (q (q (q (q (w 0x33b60ac818b1676 0x2fb435d828706bd 0x30f42748ced0a3e 0xc843fa87ef09fe) (w 0x268261ec1f10f42 0xc845838c3d1aea 0x7c42e584d50f42 0x1b720f8c5cb05ce)) (q (w 0x17bc391816705f2 0x356c5e345cb8fda 0x1cd24d0c1f109aa 0x29cc583c451148a) (w 0x13544d084e909da 0x20c24d0c1f10ff6 0x268461ec76d1a42 0x7c43fd87eb09aa))) (q (q (w 0x268427f8c3c9343 0x7c43fd87eb09aa 0x2f846a98712987b 0x30f4676c7fb09aa) (w 0xa1c6614d1183e2 0x62c698c6cb1a43 0x147c5f68d309aa7 0x344427487351aa6)) (q (w 0x20dc3d987eb103e 0x34460f88c3d1052 0x34c66ba8b0713d1 0x7c43fd84d51a22) (w 0x350c39a4c3d987a 0x1ecc61e84ff1016 0x7c43f5883709aa 0xeec5838494987b)))) (q (q (q (w 0x33b40c68a090a3e 0x7c43fd881f09aa 0x268469889a1187a 0x26860f887fb09aa) (w 0x2a1417b82e10ebd 0x2e6430686cb107a 0x33b654288ac960f 0x5ac0b386cb0dda)) (q (w 0x2eb43b68829160e 0x13e44058735025a 0x1fec61e89a109fe 0x7c626a81f10fd6) (w 0x1b743d08a930e01 0x21860f884b910c2 0x2a0c228875b1021 0x14f43f787df1206))) (q (q (w 0x7c426a886118da 0x1c340b888a290c3 0x228a4d0c7ad0dce 0x57c6894a93988a) (w 0x24ae13e892a960f 0x37645498b07126a 0x12dc25c89a10e2e 0x206a4d0c86103e2)) (q (w 0x26846368a939b42 0x21860f884b710c2 0x21840f884b70005 0x21843b68de690c3) (w 0x269e4d38cf09343 0x1db425084d51342 0x1c924d0c1f110c2 0x34b44024bad9b96))))))) (q (q (q (q (q (q (w 0x1fb4672850a987b 0x1a94536845119a6 0x21045014c458942 0x1284420c8c31ace) (w 0x250e4a187a09187 0x11cc26a8c451186 0x230e4d0886103e2 0x26863cf8a350db5)) (q (w 0x1a343ec4c458fb6 0x9d4285468d8fb6 0x13542508cc119a7 0x1e8451a87ec9a23) (w 0x128426a8d110dba 0x7c446184bf10c2 0x24d449588049a23 0x1e8c39286df02ca))) (q (q (w 0x12fc6888cd3097e 0x218425084d51186 0x1354656486183e2 0x1f6c461c80307ae) (w 0xb9c00188609257 0x10b43fa486190c2 0xb9c0014cad8fb2 0x344e01081ea9a23)) (q (w 0x128426a89a70d19 0x1a360f888610a22 0xbbc46382f518e5 0x21044a149a7830a) (w 0x4644d3868d0eda 0x13e425084cb14da 0x21842888d750902 0x20aa346c1f108e6)))) (q (q (q (w 0x33dc41548419a76 0x269e096871a9287 0x1b7c39281651145 0x128426a8cd30f46) (w 0x2184288868d097e 0x144634682e703e2 0x20f45e38d5b1ca1 0x7c426a84b718da)) (q (w 0x3942346c511103e 0x135441e8c3b0eda 0x1bb240fc68d0a22 0x1ecc40f84bf146a) (w 0x144440584a109aa 0x207a0f8c1f10d1a 0x1c420f8c1f105ce 0x144647c831f0c1a))) (q (q (w 0x133a346cb730fb1 0x7ac6c3881f99c6 0x21865398451177e 0x2dce3cf89490dfd) (w 0x1cda537ca6f1041 0x37646688a6f165a 0x21864308b73178f 0x21840ac8c1d02dd)) (q (w 0x21861d18ae482df 0x147a5b9cbc718cd 0x2dca5e3c4450322 0x13ac26a816f10c2) (w 0x13bc45f88b909ce 0x22120b7c1f105fe 0x2ef42854861874a 0x335c4fd4b738fda))))) (q (q (q (q (w 0x307640189fb8e06 0x14c259fcb3f16e5 0xc7c50b86db01fe 0x1f6c3cf86ff0e42) (w 0x333407f854e8a63 0x1c922a7cce3175a 0x5e43d1870302be 0x5e42a7853082f3)) (q (w 0x1f6460787ec8a63 0x5bc26a81790a62 0x376466c8a6e8a63 0x2eb626a868c8a9f) (w 0x11445d68a451b65 0x7c427984f114e6 0x153c6334bad89aa 0x14c629884d5175a))) (q (q (w 0x1fb43fa8ce50bdd 0x5bc2988bad8fb2 0x36c437c416f89aa 0x33cc31b45318f56) (w 0xb6c2ee8d0f1142 0xba40f28bc518e6 0x18fc08c82df01fe 0x142c7038c3b89fe)) (q (w 0x13fc26a87db18ce 0x240c246855899cb 0x33ce31f85390a76 0x230c26a8c3b1999) (w 0x33942a784ff19ca 0x33de0b781f109aa 0x34b607080f90239 0x5944008c3b0dbd)))) (q (q (q (w 0x20243d187250c1a 0x5b438b4d3189fe 0x9d461d8d3b9bb2 0x7c467b8d311aa7) (w 0x5bc27f8bad02de 0x37ac0f9416f89aa 0x2a0c29483ff15c6 0xd825d6c1f109aa)) (q (w 0xbfc3068cf791f2 0x4f406d84569afb 0xc7c26789d107a6 0x35f440c86eb0e22) (w 0xbfc28840db8ba6 0x3fc1d880da827b 0x133c228849913d2 0x2eb46ec871718ce))) (q (q (w 0x36e0b784d519c6 0x5bc1e9ca5d1acd 0x36c0f884ef1012 0xffc57184f681b7) (w 0x270a22bca830a52 0x1354541862f1926 0x1c946b3851183e2 0x5bc06d84ff1012)) (q (w 0x1fb427783b481b7 0x36e0f880db0f42 0x1f624e1c38f150d 0x114440f8a87981e) (w 0x135422b89c313d2 0x36c282816f03e2 0x13545d68a869927 0x1c84216872e975b)))))) (q (q (q (q (q (w 0x212e081884a9afb 0x2eb45498acd0116 0x36c0b781f11926 0x18342f78822975b) (w 0x115c63388e991d2 0x324e28281f109aa 0x14a431789eb1595 0x30d4278839b1506)) (q (w 0x2eb464984f30c7e 0x324e0f8816f01b6 0x2eb426a88e919c9 0x36e64981f101b6) (w 0x22e41e283bb0811 0x2a0c22b853d0a3e 0x23a655687028813 0x114447488bf1171))) (q (q (w 0x23a617f84d513d2 0xeec24a8451103d 0x102447489c30a3e 0x5640b781f109aa) (w 0xf4c404440981b6 0x5bc0f8840909de 0x2fb40ba86ba87a7 0x139c277851f0e02)) (q (w 0xf4c3f787a10fda 0xf4e0f880db02b2 0x36c1e98a5d1a75 0x34c406d416f82de) (w 0x5bc6a981f102de 0x1fb206dc1f101b6 0x17920b7c80313f6 0x15c45a986a505aa)))) (q (q (q (w 0x188c16088b907a7 0x1940e044098bea 0x66c57e8bbf0b26 0x90445082ed0802) (w 0x13dc49982cb06aa 0xf8c5ef845f08da 0x102409b85f50c46 0x262417f81f101b6)) (q (w 0x36c20489c30bea 0xf4c566406583e2 0x17d431182c100ca 0x1e82032c1f101b6) (w 0xa740ac881f076a 0xb0426a88b9078a 0x262214ec5f50c46 0x29742fa829d1386))) (q (q (w 0xd943d1429d88a2 0x1fb45228724876b 0x2914645868c87a7 0x9d21f1c3d3150e) (w 0x13bc1f183d305da 0x297455c8451053a 0x17d431184d500ca 0x1e8a032c1f101b6)) (q (w 0x22a214ec17908c6 0x126a1e9c48f05aa 0x164c6cc43e38a9a 0x13dc49983550482) (w 0xbb40cd83e308da 0x188c26a829d05c2 0x5e417f83d30bea 0x17d44e1898909fe))))) (q (q (q (q (w 0x250c3f2429d89fe 0x9d443e43d38fea 0x7ac678859107a6 0xd4c45082fb04d2) (w 0xb4c163875505da 0x2b342b886a50bca 0x26cc16084d5053a 0x7c406d85f50c46)) (q (w 0xa7603284ff0c7e 0x17d44e184571311 0xb846b942fb89fe 0x19414e82fb1ada) (w 0x36c2fa82c11366 0x49c408406583e2 0x36e3f787df0e0e 0x192093c20b0b0d))) (q (q (w 0x340466d429d8006 0xf4e66682fb82b2 0x33321f1cce30605 0x13fc66084099c02) (w 0x10243f6454d89aa 0x13fc26a82e50a9a 0xb942048d808a9b 0x1942a6845709aa)) (q (w 0x102614e81f109fe 0x230a2a6c5911981 0x135417d8ce507a6 0x10241a784ff05ca) (w 0x164e0f8829d00ca 0x13542c9854d03d5 0xa7427f806506ba 0x14443068a2c8a9b)))) (q (q (q (w 0x144640487db0e4a 0x14a4595459389aa 0x28b45cc8e248d1b 0x32442c9868d18ce) (w 0xd3c17284d505f6 0x164428842fb83e2 0x13542a682fb03d6 0x13fc032840906ba)) (q (w 0x2ef452c42fb853a 0xbec3ec87ed0fea 0x135414e84ff05ca 0x19603282e700ca) (w 0x142a14ec4b51171 0x218c59f42fb82f2 0x3072204c7ef0fda 0x22fc14e44b589aa))) (q (q (w 0x7c403284b50a23 0x22043d644b585fe 0x135417d84b48a9b 0xbfc0f885110942) (w 0x296463342fb80ca 0x115c6c084b5815a 0x144425084d505f6 0xbee03282ff03e2)) (q (w 0x1e843f68ac50e01 0xbfc26a851105f6 0xbee03284a103e2 0x234c0f583690e49) (w 0x174c401860d1002 0x359a288c8090fb6 0xef4288859397fe 0x1ffc4048acd0792)))))))) (q (q (q (q (q (q (w 0x7c417d84ef00ca 0x153e469854e8a23 0x1a3626a8df50a15 0x1eb41eb8b751395) (w 0x153c0f5868d0f56 0x132c1e483bd1342 0xef623984a109aa 0xef4431876f0a15)) (q (w 0x13bc03284a109aa 0x14440f882fb09e6 0x132c5ff84b4877b 0xf2623984a109aa) (w 0x218c29e8a831525 0x19428883bd0792 0x7c417d84f309de 0xbec27784f30812))) (q (q (w 0xbee03281f109aa 0x135406d829d1839 0x24aa06dc1f100ca 0x36e0f880db09de) (w 0x185c40484571acd 0xef60f882fb01b6 0x20241de85931599 0x19406d86170ffe)) (q (w 0x132a06dc1f105f6 0x19423989c305ca 0xef606d850505f6 0xc2c883d303d5) (w 0x13cc1a788d110c6 0xd7403284d5077a 0x36c28281f105f6 0x142c0b0872281b7)))) (q (q (q (w 0x1c043f684a109aa 0x19406d87ef053a 0x2db45b9416183e2 0x13cc43186dd0fda) (w 0x1fbc14e84d502c2 0x36e06d81f100ca 0x1c941f18aa71489 0x380428541618bea)) (q (w 0x12fc25b84a102c2 0x5cc60741618632 0x1f643f686dd0e02 0x11cc26a893302c2) (w 0x12fc0f885f5096e 0x1e9a0b0c06501b6 0x1b84468834f146a 0x12ec0b08acd0ffe))) (q (q (w 0x128406d84b7097e 0x19626a81f100ca 0x13dc27f82d511c9 0x284206dc38b071a) (w 0x341427a816189fe 0x1f220b9c38b071a 0x290c31f8597165a 0x5cc31785f509de)) (q (w 0x178c38f812d01b6 0xdec3dd87b70bd2 0xe241be8379071a 0x19626a806506fe) (w 0x1c6206dc86b13cd 0x275438d417393aa 0xbee573877e83e3 0xef62f98b8d0d65))))) (q (q (q (q (w 0xf264ff89190e19 0x1c4c41889d50e69 0xf2464243d38fd6 0x25f411443c987a6) (w 0xc6443d831300be 0x2efc24482b70792 0x13fc26a806505f6 0x1bba1e4c4f917c2)) (q (w 0x56c58386cf02e2 0x36a0b8c3c902b7 0x19417d81710d4a 0x35a43f5417189aa) (w 0x12742aa8b948793 0x13fc15b80ff05b6 0x5c40be84f90972 0x5c626a806505f6))) (q (q (w 0x1e4a1f1cc890e5d 0x1e143c88799135a 0x154446b84f88813 0x256c257849513d2) (w 0x13fc5f0817108da 0x16a438c417189f2 0x13fc2368a3c896b 0x356c0328e288a23)) (q (w 0x25c4168454f82e2 0x29844ce4593932a 0x135432080db0b2a 0x27a422884f909fe) (w 0x14442a784ff0a2e 0x2f8427c81711ab6 0x1a3627f8bda8a2f 0x2d9c3e4c5f304a9)))) (q (q (q (w 0x1a320fec1fd103f 0x13e46ad85110a2e 0x263228bc17117c2 0x179c4ce848507d6) (w 0xadc06d886b0b2a 0x239c27f85170c82 0x13f41ff83f30a9e 0x13e40b88d5b0a22)) (q (w 0x57c3d9417197c2 0x57c39145178e26 0xcbc26a83d48a9f 0x5c43d087fb0e02) (w 0x12242a789fe87ab 0x13f41ff83f311ce 0xf546ad85110fea 0x1e1c38087a1065e))) (q (q (w 0x2f8403281710ff6 0x13540b9417189f2 0x1bdc3c887850f0e 0xe40b8417380ca) (w 0x357a01cc4f909fe 0x12d437b417194c2 0x1c821eac7870f32 0x18b225ac6ff0b52)) (q (w 0x153e3cf8dd30792 0x1c2c3868b8d0d51 0x1eb452786b28d53 0x1aa454f87ab0e36) (w 0x153e1e985f30a9e 0x1b6c39083c919e9 0x21f438646a98f3e 0x2a2438d48819232)))))) (q (q (q (q (q (w 0x1aa444086f90f56 0x12242a7819107a6 0x13fc5f084d5177e 0x1fd21e9c4f902b2) (w 0x1c043d087f31912 0x13541e9854f8ff6 0x11440b882fa87a7 0x26242ef85f914f2)) (q (w 0xf4c2a78a79096e 0xe45f0806509aa 0x2f9c470417189f2 0x5c217dc4b70582) (w 0x2f8417d8bdb05ce 0x13e401c84b709fe 0x16a41978d9482e3 0x88c09a8d5e85f7))) (q (q (w 0x1dfc17d879887a7 0x1941e987870dee 0x2f8427c848902b2 0x8645e681aa85f7) (w 0x170417d83d50446 0x177c2ed85970b3a 0x2f6c1ff89890bf2 0x114422f87c109fa)) (q (w 0x5c46ad8a790a22 0x13fc01c84b70582 0xe60328be109f2 0x5c615882110ea9) (w 0x268217dcaf50aed 0x1aaa1e9c7db1c0e 0x5c418944899732 0x8746324171862a)))) (q (q (q (w 0x3fc634856d12fa 0x7945b582db0202 0x79c55444f9856e 0x14465cc8de289fb) (w 0x26522a7c88d0cfd 0x6aa2bbc1e90206 0x21ec266805f0262 0xc6455887228b53)) (q (w 0x17e63c385770b52 0x1dfc3c4816d0e31 0x220625c851e8d53 0x1d6c22883351359) (w 0x1e143c887990f26 0x2984189433589aa 0x230e27f8bbe917f 0x15dc4f387150b51))) (q (q (w 0x24ae09881ae91d3 0xcd24a1caf505f6 0x207c0f544f989f2 0x19941008207123a) (w 0x51c4c2899d18e6 0x15440a2833d0682 0x13e42bb86410b52 0x13e60328039066a)) (q (w 0x7844b8c48f1329 0x1c5465889a19a12 0x15dc2d4833d0682 0xe419a853909f2) (w 0x10b441544f980ca 0xcd427c88e893f7 0x2c2219ac03900ca 0xb042ed8a090ae2))))) (q (q (q (w 0x13b425b81f714e6 0x258a0fbc4ff09d2 0x27340d386871522 0xf5c322842d0656) (w 0x1e643bf87930f12 0x1ce43c287910f16 0x26b440244f98a82 0x31ca474c80b1006)) (q (w 0xac2b9826f0422 0xeb40f3849b0abe 0x3640d74a118b8a 0x17745d18493043a) (w 0x7742b989b30abe 0x5140a5834118e6 0x17143368a111286 0xcf41a08c728297))) (q (w 0x17842ed89b3117e 0x52e26a814b08a2 0x9c444585110769 0x844126828d023e) (w 0x327c2b98c7302e2 0x144629c894303ce 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,16644817089),(2,15089733908562725388294),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,657604719695413264),(16,12952805423),(20,109412682498185),(24,1071953480082710663),(28,9298253509368925929628),(34,65289410570967669760229511),(37,896308694488260742),(50,133605495521339),(51,71939498824640145560748174),(56,71939720181063231424790694),(61,626464157735231702525732356240),(63,24181431194046605044023303),(67,122406174417886809864421391),(69,1117019166324342881),(81,113261375783055),(82,8781713157805590560972),(86,16644882544),(89,71334740848004539675189385),(99,8117414157133615882380),(103,103366643605651),(109,9298276039463033012411),(113,64383048328715367900954771),(114,8117409665079062012051),(122,1012654900665982928595003260938),(140,123160269013145),(146,1139547611231699131),(147,3948044634570407501871),(151,1008908581582118970),(155,12483526811),(156,8412728724089973891266),(158,9150620974240502358075),(159,1026919682966642856),(165,2776773570063772770765216727027361431063601243),(173,105563586494497),(176,16711950531),(183,70730425516628120187928635),(184,73450656103665879947215002),(185,8966171583645507600540),(187,702645114417979425),(188,123158188490785),(190,9298276039463570030779),(202,74961665957356710902448262),(206,20771540470983943131799324541116284994),(208,123155570950240),(209,8264983604474263158880),(210,282282671486287045049010348046),(211,194621209362531),(212,873790146729820294),(213,873792345753075846),(214,873796743799586950),(215,124804368777350),(222,14905419600110310195234),(223,873791246241448070),(224,873793445264703622),(225,873797843311214726),(232,9335169522660434993312),(235,2089335797133173826439968242941962),(236,1058442681200550027),(245,1425454),(246,9150679558429590356115),(248,58032387359115173029216285),(249,133606435250206),(251,75264598429085712780902557),(254,34564106542207734644746194002603532330),(258,128103306305670),(260,5387070839943407722528),(262,10994520702001000833034),(263,10994736881380184383498),(274,837765199746654346),(275,1053944579064430763),(276,1053937981860438154),(277,1053944578930204810),(278,1053944579064422538),(283,62870046285209169762017416),(296,1116958684795641889),(302,73148498588871348504903814),(314,105563317608481),(317,3947895998188370518033),(331,136355684024416),(333,869293695673106456),(334,9335079445721964552386),(339,4427745561524495081490),(345,111612913737874),(349,1099011912359174291),(350,1089973376486105234),(351,623996742166801316109800849542),(352,16711983320),(354,20771621605574722358532351492748804162),(356,134704335896755),(360,8966153550553152667782),(381,601697498931764164178862096518),(384,8781708649255677567146),(391,6936818042713054355603),(401,1035930730310557830),(409,589328375662890811123247399054),(410,41875712506516145387268501559024549979),(428,67705158993101460292886570),(436,282282671486287056044932063263),(451,1121521663621824651),(463,1468229558448218118),(469,8670969628123868012742),(471,1035941177416278150),(473,139104530112690),(474,1008911876090101792),(476,133605831098519),(478,475412501027287136226008105007),(484,9298086840439994327101),(485,472934591092088846),(489,74961665885299117266796622),(490,1135009371148402746),(497,4612167954169413746717),(498,113263389532298),(499,128656552321162),(500,128656686538890),(501,10470252679),(502,4612194984015663063088),(516,76170960639791918473764922),(521,941364485930737802),(524,8486344542704291176582),(526,936862535504150670),(527,76473561164692741804105885),(549,123159329751184),(550,1067475718978773158),(555,5132051339615880619121599768445084),(560,133055135768722),(561,8264843959344669614112),(563,564568668182832007651624870082),(564,8265069192108703219744),(565,5030607101831722657647277210943622),(575,61579161247777),(580,5313099192975042543646),(595,544988886527975456),(598,8412557569709464420508),(602,7600761188635789377614),(608,1013422079767593006),(609,68917073752787108832157841),(610,116009685147786),(614,133603280773274),(624,123315045737123898500644930),(626,138548934877277),(636,343043510460973957808263856552621405593658),(637,508960090112655377),(638,8781690607368437637255),(644,1094498969366233298),(648,839228316269523591987834715882455591977743005035214989009439309914191),(649,127558852821199),(651,9298023790048297885727),(658,517973337956999210),(659,122060086124691),(661,999917878424813703),(662,16242229475),(663,16242262243),(664,579413972580720521047492263967),(667,102815948316811),(673,34155954793723862473629727),(676,74961592044279626497867910),(678,864776897878794299),(679,601709588411321238805166506118),(690,168800160858396484364908356664655144878146),(692,7158183480145334190214),(693,95667175825440),(694,76171477315259721531342982),(695,13282196222757367775272),(698,1094503914685292717),(699,133606166454407),(700,136355080093864),(701,128108541313192),(702,136355079848104),(704,103908211154969),(707,481939042305957930),(708,131407546204387),(710,1053968771541745838),(712,122602056581167),(713,73450730043780505839976598),(723,20771641885506027784754795814830178338),(724,8965991421517195616390),(725,481935193277063238),(726,307042076882487431396084695084),(729,8781708637711678005421),(731,138554371817676),(732,130307833036972),(733,138554371571884),(741,75263897281612544668811343),(758,1089987120783999126),(759,508960090381475872),(760,12550717587),(761,105562780344367),(764,601708681716821377508971126842),(769,9150688575525389566132),(770,1117027414004367540),(771,623997044361362754163825082568),(772,1135043461982617780),(776,623991297203883063285142380576),(779,16644841665),(780,7084207325725359611937),(781,76473708765685620539818156),(798,15772401839),(801,14351864145614343323654),(802,563012083009683516),(803,1139544311153205436),(804,11031603344631304355874),(805,15089887040847405711394),(806,3350797),(807,3350805),(808,76473524235168649265250443),(809,14499591248083033849922),(810,927794855726546974),(811,8228094636420488282251),(812,122059884773465),(813,95665095450656),(814,3186987),(815,3350827),(816,3350833),(817,1008919579114192929),(818,105564995961004),(819,626471110940523616231432347822),(820,3350845),(821,80273610948675),(822,1121529911972421813),(823,224308426063974),(824,6899884008966661201934),(825,3187015),(826,14942313105852063088706),(827,15052993570294320398402),(828,16643842078),(829,133055471313042),(830,80273610948638),(831,8633918497494601515146),(832,297135835857880420980431011864),(833,810742502202146832),(834,1035908187906162790),(838,9298172441827256565916),(839,7158183480143924772998),(840,1058448728514674830),(841,15772426447),(842,1089951383434608754),(843,1040456872140914830),(844,103910358917145),(845,80273610948720),(846,702641815480746012),(847,1116972981198831736),(848,8670969628123867521163),(849,125903880405126),(850,15705358563),(852,1008911882129981473),(854,16040878255),(855,139104597278893),(859,8412728721340858810515),(863,1094503917571096749),(872,684627416971264024),(888,12483518599),(889,136355885244595),(890,9150657044280013168838),(894,8707655931444491026493),(898,66498483964537087903039633),(906,136355885326525),(907,136354878455872),(915,68915893003518413156712602),(923,16644882522),(925,837749804301860922),(927,864771402066083904),(928,4169401060405050335257),(929,133605830647955),(930,927821796849270862),(931,80273610948698),(932,8634004018602950508570),(933,9298253517064634851506),(935,1117019163975827610),(936,626467180234315744826432520342),(938,1026919683100868776),(939,53199119357155448965939336),(941,481935743771099215),(943,1135006073687965820),(944,69823657410004893865951366),(947,123708346933398),(948,436899197002965021),(950,623995230714383416589068910786),(951,125906967076897),(952,1058448728716075162),(953,873792346357121158),(954,8670969627573977489550),(955,4612231007314720849945),(957,73446855664506345747865631),(958,76171477315283363850313901),(992,1026942225236975816),(996,864770296446795790),(1006,4787193422950786419182440184782988),(1022,1035933474257379361),(1039,927847086018650154),(1042,16242229369),(1055,8264925050529462878257),(1056,1053903891630514235),(1057,864786793550454801),(1058,864786795631353905),(1059,508960089509019718),(1060,1026942225639678146),(1061,122060287844487),(1062,216198623455862801),(1063,35737282281489),(1064,9150621011629736509529),(1065,292766414593564689),(1066,1117015863091658841),(1067,783720353071489158),(1068,1094503917571096746),(1069,62126769307665),(1070,481935193411280922),(1071,8191286724913870004366),(1072,8412715208892507955335),(1073,1026940025743884441),(1074,436897547735801887),(1075,1035907085978312785),(1076,11946762390),(1077,138555110105300),(1078,74962182506742967994745030),(1079,1071975472530317447),(1080,999914579822764167),(1081,76471716269585346923151494),(1082,8412670175645416308881),(1083,4787213233618450788608549353701516),(1084,114905475383328),(1085,133603280773290),(1086,62126769430560),(1087,85769423954013),(1088,1013431975908999321),(1089,544997683828563985),(1090,8412715208892306628743),(1091,92919940644966),(1092,481917598943272974),(1093,123158188392481),(1094,8965991420966902775942),(1095,129207850967130),(1096,8670987650768647307402),(1097,127007553347786),(1098,508942495175229478),(1099,8634004073577928196122),(1100,127008761307271),(1101,122059818082454),(1102,1062978716488294539),(1103,35737282281502),(1104,139104596893867),(1105,68723839295520),(1106,563003284097818655),(1107,127558852821167),(1108,1139547611231568050),(1109,133054799724679),(1110,1135013220513423484),(1111,1134987379708313724),(1112,1008886590141939808),(1113,1089993165681844359),(1114,1040450824827355302),(1115,95667175825457),(1116,9335079445721964413122),(1117,837701418608730139),(1118,1071983716719780010),(1120,14899863727),(1121,15503990959),(1122,16980418780),(1123,869290946961080477),(1124,1139516820342284448),(1125,127005539819670),(1126,589326561757607511420547760262),(1127,14315123807345938333762),(1128,16980418748),(1129,127558852591791),(1130,1040453574210240662),(1131,1949921),(1132,133606032556210),(1133,16309330098),(1134,846779546229497995),(1135,103366643826827),(1136,75264598424583762689564872),(1137,1058448728581857449),(1138,14899765398),(1139,1062978718233223343),(1140,76170960720808333120593999),(1141,136355683762240),(1142,1139547611231699122),(1143,1094504467595583658),(1144,16309305491),(1145,1139547611231748312),(1146,127005338452110),(1147,1134992872366907451),(1148,8486340029205837258813),(1149,8929061886975671803965),(1150,133055806841033),(1151,130857387450534),(1152,932325396946477102),(1153,16309330130),(1154,9334975834338937225364),(1155,999917878827466899),(1156,115462613680263),(1157,1035923583082487942),(1158,16711983329),(1159,589327166737071193744689201294),(1160,138553498763357),(1161,1071985917487980717),(1162,138554371612844),(1163,127007485812883),(1164,68723839074333),(1165,9039904513996508242127),(1166,6494024117452704669832),(1167,563012083009732650),(1168,70729761208635094513082396),(1169,563013732679901276),(1170,7969930299079226892424),(1171,508966138030710801),(1172,12550840474),(1173,8375664068916520501382),(1174,3948013091778883608607),(1175,481917598876090382),(1176,873801144060690566),(1177,9335151502765642449052),(1178,562985691509030944),(1179,1053944579265749130),(1180,12684894273),(1181,97311141625888),(1182,12684107808),(1183,11878801440),(1184,14899937475),(1186,1071985919098314891),(1187,1071985919098216587),(1188,35738087587869),(1189,1089933788496666641),(1190,508963937866752047),(1191,71939757146605670185435184),(1192,62266542461941661187833888),(1193,1117027414004408500),(1194,1071960626908471438),(1195,9150657044280147460291),(1196,113259362132049),(1197,133605831188693),(1198,1035911484024561697),(1199,133605831123122),(1200,123708951306390),(1201,563012083009585200),(1202,126455515504774),(1203,127007486197902),(1204,8412670174545703395522),(1205,7084252354570109820987),(1206,8412715218238961189014),(1207,1035937327380496551),(1208,1094497319159029926),(1209,122059885191318),(1210,1026944424662892738),(1211,7084401006900703273116),(1212,8302034751048126152861),(1213,9187505493132019597506),(1214,136352328163480),(1215,7084387452663326171179),(1216,8781677113610308010119),(1217,8191327255111224582282),(1218,8634098665670562627718),(1219,544997684567400496),(1220,1121530463070650568),(1221,563012083009781840),(1222,1035925782508257414),(1223,8633923006042299809964),(1224,71939757254709658328088714),(1225,68917073752781059236479121),(1226,133603213492374),(1227,1013431976446238880),(1228,544997684231667760),(1229,436899197137412125),(1230,133603213525146),(1231,508966138500620335),(1232,9003105609688272036009),(1233,128651249950750),(1234,1117025763998843087),(1235,864741160529649691),(1236,1139547611231781084),(1237,9298212923638247186507),(1238,4612194984015730270287),(1239,136905573867689),(1240,94018714427538),(1241,136905573990569),(1242,8154384215269987958920),(1243,851278747542053002),(1244,121502545149984),(1245,133605831098555),(1246,562985691509047322),(1247,1040453573807358087),(1248,1071983718934585510),(1249,123160135016604),(1250,1121520017173266582),(1251,6936818042713121456274),(1252,1053958323832209555),(1253,508960089509019662),(1254,563012083009732682),(1255,8191111057037390323846),(1256,414381198463688735),(1257,564568668182777957857818312857),(1258,3948017612972643049501),(1259,123617277192009961460531234),(1260,1117025764200210639),(1261,515043509127709532471063355532),(1262,127007687565462),(1263,1053965471932612704),(1264,626471110756047178741516460226),(1265,1139547610359202005),(1266,1949903),(1267,134156727894203),(1268,69521425955102886645530818),(1269,134156727894183),(1270,508966138500882511),(1271,1121529913046409394),(1272,15772401871),(1273,436892599530430478),(1274,436892599530545169),(1275,9187491979575096328262),(1276,102815746965565),(1277,1053900593431191631),(1278,1035908187906162809),(1279,508942496047685664),(1280,1013429227398725752),(1281,563003285842886688),(1282,74961665957367710313808022),(1283,68723839246368),(1284,8412728729037172129949),(1285,1094503914617913483),(1286,8781492450084345192587),(1287,544988887400054809),(1289,10805059632),(1290,1103450635766685788),(1291,53330676514841),(1292,74961665795205130460020768),(1293,15503966415),(1294,563003284097818649),(1295,1053937981860438159),(1296,76472970819354332942098626),(1297,1089998118316605641),(1298,1139544861848600780),(1299,4169450602749730758703),(1300,1121523315976691881),(1301,136905506832565),(1303,623997044361362754164160659656),(1304,122060287918215),(1305,564568668182813988854263464093),(1307,4612095881731566354463),(1308,1067476821644869837),(1309,626472924144776597936163848386),(1311,35738087759904),(1312,9187577553475574964424),(1314,414381199000559647),(1315,5050919223809927416186132537868482),(1316,1089973375546343570),(1317,122105197422654854925770786),(1318,1026942225639629000),(1319,4169446095851568226321),(1320,133605831155925),(1321,481935193277063182),(1322,111606604980306),(1323,62871706699349633019265160),(1325,8781690634856429830279),(1326,15772475614),(1327,563003285842837578),(1328,85218325913682),(1329,136905506963637),(1330,15234949258),(1331,133055404171465),(1332,1071985919098855629),(1333,563003285842821152),(1334,9298276039463033012434),(1335,136355147202666),(1336,3948013103325701726225),(1337,601708682750104821244693676226),(1338,436899747295649817),(1339,563016481593065532),(1340,75264118786709951224545474),(1341,127008492896391),(1342,360331405865246737),(1343,360331405596811281),(1344,67103352927869812387471434),(1346,106114483200145),(1348,4612167953620597465117),(1349,125898443841568),(1350,136904298954960),(1351,127008090243279),(1352,123616834470152191827386402),(1353,16644882661),(1354,435805674616520401644369838214),(1355,508950193568473105),(1356,76171477315273469722001586),(1357,16644907208),(1358,1013431975707648145),(1360,684626315714240545),(1361,106114550431790),(1362,73448811145479500027363354),(1365,614091710252350761071015035030),(1367,1139516821147631786),(1368,53330676514847),(1369,8191327261708763971719),(1370,122059884716167),(1371,1121521666105114818),(1373,133605562712211),(1374,71938244396500788295458962),(1375,1139544860907806752),(1376,136905506963669),(1377,4612194984016132972623),(1378,436899747295928349),(1379,1058449279075868826),(1380,4611978784841914384401),(1381,1071983720075436198),(1382,9335079443521531822237),(1383,76473265980758765432438941),(1384,116004651491402),(1385,563016481593196636),(1386,1089993170111594694),(1387,67707446605564674044444704),(1388,1121527164602958025),(1389,1094503917571219669),(1390,508960090113040416),(1391,1121529913046163637),(1392,1094504467595583690),(1393,139104530219221),(1394,122060287819929),(1396,139104530219189),(1397,71939277553795349765021835),(1398,1139516821147566234),(1399,1135043461982617789),(1400,1040453574210011271),(1401,1139544311555645621),(1402,846779546028187787),(1403,1058449279075721355),(1404,1071983720074649671),(1405,977334450822586399),(1406,127008492945543),(1407,76171514204269013838307544),(1408,71939720181062681064751242),(1409,9335124487215729164461),(1410,76473302905787504613982402),(1412,8560329705974868410569),(1413,1139539913106481325),(1414,1090000867967975594),(1415,1135044011537080521),(1416,8781695141208057569449),(1417,102815478497427),(1418,102816485187738),(1419,4612194978517702271008),(1420,73450914538227447536754838),(1421,1139539913106366621),(1422,1139531665762648237),(1423,1094478076094660755),(1424,8264650302362608730142),(1425,139102986313901),(1426,1040428282691272873),(1427,103366643761299),(1428,544755278406032920444406988938),(1430,481935743771074586),(1431,564568668182813984455814021277),(1432,936862535503716487),(1433,1071971074416189575),(1434,9187491980133845819592),(1435,8486502188486216564879),(1436,8486502188486216564870),(1437,4612194960923368357905),(1438,71938244391981243870298246),(1440,117111881121927),(1441,1008859097451601967),(1442,127008761307302),(1443,571997215223598471914412310678),(1444,1094503367748239538),(1445,1134992872366891040),(1446,999917878626623689),(1447,15369625702),(1448,1071984270166843558),(1449,128108004450454),(1450,76171108344370893549813914),(1451,1071983720074961031),(1452,1040453574210429078),(1453,508942495175229454),(1454,999917876545765523),(1455,999920627606536339),(1456,292766964282294289),(1457,1071985919098724522),(1458,116561924391024),(1459,113259361722383),(1460,508963937799503889),(1461,11946811527),(1463,4612194984015327404091),(1464,8670843515787013144710),(1466,927847080649941007),(1467,1089970077414260850),(1468,9150593952648576835612),(1469,564559297937638673671957897362),(1470,2810231495502911397008335639235103209001918658),(1471,98967590600734),(1472,837768498281513018),(1473,98967590600794),(1474,71939498793112749145948328),(1475,4169446099150908809230),(1476,71938244450550581296488618),(1477,12684107824),(1479,1135043461848539314),(1480,9335169527061367193780),(1481,864790096045736000),(1482,1135043461848514738),(1483,864749957629435968),(1484,436899746691678225),(1485,102816283992218),(1486,8966189605742276296870),(1487,8966189605742343676070),(1488,12550840490),(1489,130853629149353),(1490,1139544861848338604),(1491,6862891440529069260833),(1492,130307833036971),(1493,71937949244090909535092874),(1495,1139539913509036205),(1496,96218677321870),(1497,465519862336850895076083253388),(1498,599225244007009968867376496687),(1499,136905439699145),(1500,8412557569709464420502),(1501,8781708621766947348622),(1502,1116976276981891161),(1503,15503966383),(1504,128657693171867),(1505,1076475771407745158),(1506,1117019716348928168),(1507,8302034751047320412305),(1508,73450730043775005798588550),(1509,1121521666105172172),(1510,1121521664494239879),(1511,8670987641421523443850),(1512,563003285842837530),(1513,76170960639740240353263642),(1514,1089998668676251814),(1515,846779545893945483),(1516,122060287369351),(1518,1139547611231781052),(1521,124801818386474),(1522,16913375373),(1524,8781690634856295686279),(1525,6494042137350181625991),(1526,8412728724089973784721),(1527,1004399485672153223),(1528,932325396946477086),(1529,9298212961026004484155),(1530,1071985366658310313),(1531,65289410570967669760229521),(1532,599232500440079157037668876488),(1533,1908953),(1534,138544975421470),(1535,1094503917571219657),(1536,9187550532427431927977),(1537,9298253517067185127626),(1538,1139514620849135674),(1539,130857387704489),(1540,133605830836371),(1541,1071953480082833547),(1542,941344690761965702),(1544,136902151077918),(1545,129208119345182),(1546,15771574302),(1547,1071984816164249742),(1548,508966136890007569),(1549,68917073752780512433815712),(1551,292766414727798813),(1552,9298276008122253246514),(1553,70729761343769473827946527),(1554,1135030261869674529),(1555,9298276039463032750258),(1556,8929061897423448850567),(1557,563013731270271005),(1558,76171477148607293730594848),(1559,71939831077705953421156518),(1560,71939498851659544301764776),(1561,601696894136758918143689146432),(1562,1071985919300059340),(1563,71032620078056829302931594),(1564,130857656164558),(1565,9335169527610787750041),(1566,1053965466496508000),(1567,71938244396500787288752267),(1568,9150657044280012767398),(1569,1695919),(1570,67707446821752299632394318),(1571,71335294344913888814252206),(1572,873794546185683082),(1573,8265069165717538734161),(1574,932341339932188702),(1575,15101190319),(1576,9298230999068712468650),(1577,74961887183134171456864304),(1578,71939498851661743459262606),(1579,1116991675178483832),(1580,702640711069343775),(1581,932341341542989959),(1582,85772310077578),(1583,122607291932814),(1584,846779545692528779),(1585,103366643761319),(1586,1022419931495760042),(1587,136354878570574),(1588,1135043461848514747),(1589,1139541010403442861),(1590,8412728729038312980637),(1591,6936818041613878378638),(1592,139101979648157),(1593,124806650757288),(1594,1026923531391565992),(1595,1026919682631073959),(1596,8412526040113757872262),(1597,1135040155125457008),(1598,1135035762783518832),(1599,1116978477884440669),(1600,914334090999971996),(1601,15436030042),(1603,4612194984015663161404),(1604,4612194984015327404061),(1606,8412557564211637756058),(1607,8670811983992216232071),(1608,869298093920854161),(1610,851249056633938012),(1611,18777373889419200718953653516160606242),(1612,1049400840886288401),(1613,68917073752772812697968785),(1614,9335065932719629418634),(1615,8634121186415935275143),(1616,1053944574902657067),(1617,1071952929991278727),(1618,8781501455634198216843),(1619,842270998262898835),(1620,10133684248),(1621,508963937799495697),(1622,113256207958097),(1623,9298230999068712509610),(1625,133606165790750),(1626,127001244287006),(1627,292766964282286097),(1628,16711966892),(1629,35737282273297),(1630,1139513522210095258),(1631,810742502202212376),(1633,4169428074853908602897),(1634,846779546028318867),(1635,1026919682631098536),(1636,7084112706696703639582),(1637,105559156457504),(1638,9150512885652569948192),(1639,927840490828922958),(1640,85765866643483),(1641,864774697849159768),(1642,486447588594638895),(1643,1008919573410086987),(1644,3948017612972643278879),(1645,123155504037921),(1646,616563056637867653262143127709),(1647,1053965470992777249),(1648,1008905284121591904),(1649,85768014356507),(1651,37783101309056311812956207),(1652,1035926881885814886),(1653,3947868970543292342289),(1654,9298028294199628144764),(1655,62126769537071),(1657,133606166798559),(1658,35738154688537),(1659,8486340029205837258784),(1660,8265069139324829949967),(1661,698116772289273935),(1662,123160268374094),(1663,508942495175139357),(1665,8781496958631842013354),(1667,1067478468093370536),(1668,134156727763131),(1669,1076485117055426698),(1670,4169446081556575019022),(1671,1067480120246526125),(1672,1818817),(1673,12953436257),(1674,9335124487214856773802),(1675,1013428677307007121),(1676,564568668182813981154997411985),(1677,1053939631262097546),(1678,563013731606028348),(1679,68917073730263064254103705),(1680,4169428074855049453585),(1681,508942496047562769),(1682,1139547611231649980),(1683,4612194960923368480800),(1684,3984978655114472939567),(1685,8633940986350176780347),(1686,7969714102104837218440),(1687,8744783633163631526082),(1689,616563056637872157411526312093),(1690,941321049181347888),(1691,355810211904405535),(1692,508932599234945041),(1694,1071985917487882413),(1695,16980476085),(1696,8781438402490165370912),(1697,4169401060405050613791),(1698,9335174026259726770348),(1699,626472924218586081233351319709),(1700,995357646566055968),(1701,878307482668359705),(1702,4624946529753612201201024460103825),(1703,616563056637872164009267445920),(1704,472934588944343054),(1706,65591900352349801517555852),(1707,1135043453593067613),(1708,8412557569159909957800),(1710,9297717512835627745297),(1711,76169411027718040785748122),(1712,127008761438377),(1713,292759817121046542),(1714,4612194984014522097681),(1717,134156727894211),(1718,9335174031210683146397),(1719,9187550532425552830630),(1720,995398333932773533),(1722,138553499295945),(1723,623996741465716937875216146464),(1724,1071952929924194446),(1725,6862625695166645092384),(1726,113256207884318),(1727,76472970648195005167239307),(1728,136354878718048),(1729,1026923530921648278),(1730,49482385711136),(1732,139104060137653),(1733,851242456342454304),(1734,15369650290),(1735,1008859097451585568),(1736,579413970219510251416828993567),(1737,78618235846694),(1739,34155954789203220348674062),(1740,927820694585835552),(1741,73148720008358026915692682),(1742,139103590678684),(1743,1134986277444886544),(1745,1134992875521056829),(1746,85772310036623),(1747,1134992872366792736),(1748,85769423413275),(1749,8412557569709464420506),(1750,69521204567150204940370054),(1751,79169199661088),(1752,3948040130970779901981),(1754,136355683876942),(1755,1008911876090093600),(1756,927784408554266656),(1757,846779545692635274),(1758,601697498599668725456733069450),(1759,927843781712404495),(1760,1139544312159625389),(1761,123158187950113),(1762,16644980848),(1763,5302149134),(1764,3947959048583220944927),(1766,4612231017210392879133),(1767,9298194897145512566875),(1768,851283145185796126),(1770,4169401059855294529565),(1771,70730425516595134570651674),(1772,16644882462),(1773,98967590600816),(1774,33853022344527157685223464),(1775,1135035756072149085),(1776,41875144472763757057525538908229812372),(1778,128658296430698),(1780,4169401053255070629917),(1783,869297544030847121),(1784,846779546229506194),(1785,864774697848676383),(1786,83569393803297),(1787,1116998822004064376),(1788,15503966254),(1789,1135035762783133774),(1790,1134992876326101017),(1791,85772108431393),(1792,85772108308513),(1794,7084031653450363699214),(1795,9150512885652569923662),(1796,1089970077414260857),(1797,702645112270495777),(1799,9150422813660022513722),(1800,74961001559291691874877472),(1801,648571678561140766),(1802,8633940961610292527118),(1803,626472924476817994559859818664),(1804,122608029384762),(1805,1004401684494221390),(1806,9298275989428407902297),(1807,1094503915020837037),(1808,1094477524929470599),(1811,66498041301226114029617291),(1812,136354878406714),(1816,16644980966),(1817,136355683368976),(1818,8929151952371149709393),(1819,9298212957725321977899),(1824,1117025761448329388),(1825,8264843959342521901081),(1826,9298276039463905222831),(1827,16643940464),(1828,15435980912),(1829,16242229360),(1830,133056343687246),(1831,1040453574210478230),(1832,138553901154425),(1835,73448811145478948190920730)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576109 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7762e281dd1add 0x31cc1a085111889 0xffc200866d03ba 0x12fc55b8481090e) (w 0x14e45df814b0942 0x13542e981f709f2 0xeb40f385608297 0x6ac18841dd8b8a)) (q (w 0xbec243c88d0262 0x171460042fb95ea 0x5141a08dab0a23 0x13d41cb81dd05f6) (w 0x13e40a5895b15be 0x7dc03285d309aa 0x21f20a5c039066a 0x1e7c3f286db02fe))) (q (q (w 0x4cc49544f98fb6 0x10341eb89fa8cdb 0x268c513488d881e 0x20ac3a086e4917f) (w 0x250e26a8a609257 0x10224d1cc3d1015 0x27ee03285230aee 0x1d26596892b0e91)) (q (w 0x13e627c8cd311d1 0x148c20489fb0b51 0x19c2474c0650072 0xc5c48e85f316ce) (w 0x177433282010cfe 0x148c20481eb1366 0x12fc27c467180ca 0x51c0a286710942)))) (q (q (q (w 0xd0419e8c7303d6 0x7dc291840911d2 0xcd426a80650072 0x339c0f541478296) (w 0x1e643bf87930f12 0x1d12204c7850f22 0x16a227cc1330262 0x4cc24346718aee)) (q (w 0x7dc3388408890f 0x2b7c1c3854e91d3 0x15cc2ae43878682 0x1c1d6800b1306) (w 0x23a40a28341070e 0x7dc2048adf072e 0x14de29b8010870f 0x19fa474c4870a9d))) (q (q (w 0x15dc204467f9286 0x153c0a288e89257 0xe1c51485371256 0x7dc2048adf072e) (w 0x1b7c0b28db6870f 0x7ac66987a30e4a 0x27ba204c4bf0942 0x10241c3492b856e)) (q (w 0x52c0a3895b09ea 0x19426a833503ee 0x59443e41478072 0x1fbc44287230dba) (w 0x32542d4414b8746 0x2824461876b0296 0x1fbc26a84ff09da 0x1fd43f987a10ff6))))) (q (q (q (q (w 0x52c2fc87ec8297 0x1940a387a10f0e 0x13c10641478072 0x1a1c22f865f0e76) (w 0x8c44ad8a6d03ba 0x27342c28523034e 0x1e4c1eb85a30c8a 0x13543c287910f32)) (q (w 0x52e12785410ba6 0xeb40f38a9b0abd 0x17140a5833905f6 0x69e68987888297) (w 0x52c0d383390b51 0x51c03286171aea 0x52c0d385770072 0xe403286171aea))) (q (q (w 0x9c469a414b828e 0x634636836d0a3e 0x69e19c87ef09fe 0x160c14782071711) (w 0x77464f85230afa 0xce42e282fb03ce 0x834010876a841b 0x168c0d38d750fda)) (q (w 0x1fec3c387f30fea 0x51c01c80650296 0x32444fa86b08297 0xf5c32283190e32) (w 0x1e146df89ca834f 0x1e241eb81a703d6 0x1e143c887990f26 0x5044638bcc834f)))) (q (q (q (w 0xbdc17d8cf302e2 0x1faa0b8c339177e 0x20fc1ac420d95ae 0x8346cc8231900a) (w 0xac45d981590312 0x2c7c189820700aa 0xce424388e9062a 0x2f32147c1eb05f2)) (q (w 0x59c10681891bde 0x1f6c3ef87210db6 0x81c118420d85f2 0xce40a08189062a) (w 0x8e467d83148463 0x200c118836d179a 0x8c619c84d50ffe 0x13540ac81891b31))) (q (q (w 0x47c68d83148563 0x8c4158836d0e92 0x13541478007041a 0x5c40f582f90672) (w 0x5c60fb84d5034e 0x5c43ec85cb0fe9 0x13540a3814b03ee 0x1e420a3c03900ca)) (q (w 0x5f426a87850eb6 0x256c536845100ca 0x51c39b81470d4a 0x12dc56885088297) (w 0x350c38c417189aa 0x1e1426a877f02fb 0xb9c0d3c7890f26 0x1e143c883d702e2)))))) (q (q (q (q (q (w 0x8740d541718d4a 0x16a40a28317041b 0x1634118c2b716d6 0x19fa147c6a511e2) (w 0xa3c24782d1000e 0x23c44dd84510462 0xe40a58171056e 0x5c60a386a500ca)) (q (w 0x1e1c01c88f10461 0x51c352806502e2 0x235c51387ec8463 0x1fec2d187d90f42) (w 0x13fc3a087ec851f 0xbe439186410dba 0x8c42e4876b051e 0x5c43ec87f30fea))) (q (q (w 0x51e26a81470296 0x52e0a384ff0c79 0x52c0b8c76d1c51 0x51a118c065028e) (w 0x754324428f96fa 0x95c196832b041e 0x1e3c6df85a704aa 0x13c3c9827d051e)) (q (w 0xec44258abb0e76 0x13fc2768c6d1412 0x51c2bf803909aa 0x1e043c587390f1a) (w 0x1dfc0f587990f2e 0x51a118c23100ca 0x8c6118806502e2 0x194118861702e1)))) (q (q (q (w 0xc645c44171828e 0x239a118c36104e2 0x3422147c3ff07e6 0x13d4158c46d08f2) (w 0x5c40a3814b051e 0x212c33682be8297 0x36c6368a091576 0x13a415b8a5d171e)) (q (w 0x5c40a3803909fe 0x11b423989e8857f 0xcf42ca8c2685f3 0x31ca17dc313062e) (w 0x265426581df05be 0x88c2358a650b26 0x21ea189c5b30b36 0xc4c17d8595028a))) (q (q (w 0x13d406d83ff07e6 0x1db46ba803905f2 0x7f206dc2b7028e 0x81c1688995005a) (w 0x7ac2d9859b091e 0xe406d863f1ae2 0xfcc20083ff07f2 0xac44358d0909ea)) (q (w 0x1d2c15b81470eda 0x5c40a582bf056e 0x5a41b240db828e 0x62c6cb86b08297) (w 0x52c358417184fa 0xafe25b82c117da 0x9f415f81711a65 0x1e14274877f0f26))))) (q (q (q (q (w 0x7ac6df87190f1e 0x7dc16081470c7a 0x13fc06d84b70072 0x282c0d5417180ca) (w 0x5c42d48145133a 0x282455d884b05ce 0xe427f84b70582 0x26220b8c0db028e)) (q (w 0x26220fbc9e90bb6 0x5f43c942bf88f2 0x69a0bec77f0f12 0x16720d3c17100ca) (w 0x7dc55d810316e2 0x5144ce41f78b26 0x7dc495859510f6 0xffc6ba80390c82))) (q (q (w 0xac427a828f07e6 0x51c06d81710eda 0x165c2d98cb88073 0xffc1f980390c7e) (w 0x36c0d382b109ea 0x299201cc14702e2 0xb9c01c41458442 0x13546bd403981b6)) (q (w 0x33fc41540db8f0a 0x5d435541478e16 0xd920b8cc590dde 0x20220bac21f0462) (w 0x271c55741a784a2 0x117c2ef81f78676 0x2b8c53484f68463 0x2bcc2c78d3e84a3)))) (q (q (q (w 0x1af4527872485f7 0xc4e3f68803100a 0x30418981771b31 0xc4e6398e1682ef) (w 0x1e140b984ef02f9 0x5ce01c806509aa 0x133443d884b0ee5 0x14fc38a88b9053a)) (q (w 0x1e7a0bec8f113ce 0x51c396432b86ca 0x1d6c66541478f56 0x2fb42f9832b028e) (w 0xcfc6398201079e 0x3fc4be815b174a 0x127422885db03d6 0xa741d18a730a96))) (q (q (w 0x14e435286ad1172 0xe426a84eb02fa 0x51e0b986410562 0x1c5426689b110f5) (w 0x21ea195c8f113ce 0xf4a02fc4cd00be 0x804174819b02ee 0xcfc1a1801103f6)) (q (w 0x13542bb819500be 0x10041fc83970072 0x5cc0a382b109ee 0x1c5402f819482ef) (w 0x1a942e489e716d6 0x51c32082b702ee 0x154459c417782e6 0x117c07b88f1130a))))))) (q (q (q (q (q (q (w 0x5dc004800f03da 0x21b20a3c641028e 0x19444ca849314ca 0x26820bbc63f03ca) (w 0xadc46f8d7f0c66 0x153c62e8aaa865b 0x30ec0bb8d89065a 0xffc4e18d9d0aee)) (q (w 0x5de15884ff09ee 0x51c0bb86a50655 0x21820a3c1730072 0xe6c114897d0232) (w 0x21ec468805f16d6 0x13cc27783450b52 0x5cc15b82b1028e 0x297471441478072))) (q (q (w 0x36a0bbc065028e 0x13fc3c4871902da 0x36e032877f02ee 0x5de3cf89ff0fc9) (w 0x3fc0ad83610e2d 0xa7443d85930632 0x297431e85390b2a 0x51c01c817d11ae)) (q (w 0x362c02f417d81b6 0x22c0ca87a3100a 0x7b426585930206 0x2c168419583d6) (w 0x65407f82df05d2 0x13dc1cb828f02f2 0xac40be89c308ae 0x36c0a380391b82)))) (q (q (q (w 0xb405b881e82fb 0x7ac4ca8665004e 0x5040a18103040e 0x18f426685a910f6) (w 0x36c6e0817d068a 0xb42013c039028e 0x12b4532899503be 0xa3c2cd8d890446)) (q (w 0x115c27b83ff07e6 0x37041588d9d04a2 0x50627f863f0072 0x2c640ef82fb05f9) (w 0x16a443d8103132a 0x5042798345186a 0x51c06d80270c7e 0x383c53a40278072))) (q (q (w 0x1e2438c82e50daa 0x194013800309fe 0xc01340db89aa 0x1554265849a8287) (w 0x23c458982e50d4a 0x270c0fb82310202 0xcec15882b71266 0x51c6b881d0828f)) (q (w 0xe4013814309fe 0x199a0a1c0db056e 0x2abc10f864114ba 0x40c3a84147856e) (w 0x50433885a905ba 0x50c70f821f028e 0x36c15b833b155e 0x1e4a013c039004e))))) (q (q (q (q (w 0x1dfc1768ba710fa 0x5cc31e81eb00ca 0xb845c040db804e 0x17d46b68acd135e) (w 0x28ac1aa41418f1a 0x293424089331226 0x270c22b898908e6 0x50406d863f09fe)) (q (w 0x17d4032878d02e6 0x32e206dc039004e 0x15dc0d7805f0686 0x17d4684845f024a) (w 0x1a946e08cb88283 0x36a0a0c1250282 0xe4013814105ce 0xe61be89ba804f))) (q (q (w 0x194013878306fe 0x27a417c8bf8804f 0x31b45114065804e 0x4040d540db9412) (w 0x2ee20a0c2db16d6 0xac65141439742 0x18fc6528656828f 0x5f608f84d282e7)) (q (w 0x2a3427f88fd14f1 0x134c26a880708a2 0x48c3e789d51b62 0x38c43fb87e707ae) (w 0x7461bf8d6a832b 0x26ca0f6c1630d65 0x334418241f78bee 0x20b413f8bb48463)))) (q (q (q (w 0x16f42e188330ef2 0x22ca128c0a90b8a 0x216c363428f8056 0x140c5ec8760853b) (w 0xbe643e87ae8563 0xd8217dc4ff0a3d 0x21f4419432b91f6 0xcd62368b46865b)) (q (w 0x1fda19cc06b029d 0x12a433b435589b6 0x228c3ca4359894a 0xd561aa850c870f) (w 0x181a1e9c2ed032d 0x1adc5af8bb709d6 0x110434a8a8d0202 0x12dc5ec88170126))) (q (q (w 0xb9c1e944018a02 0xb9c0cb43d38802 0x127404980ff0803 0x1f3c1e983a70562) (w 0x1002158c4b70a02 0x1a5c21180ff0882 0x140440b85c3074e 0x246c52042b18562)) (q (w 0x1f3c40b843d0272 0xf4e15884b70a02 0x10063e78817148d 0xf4c25b8a8d176e) (w 0xa1c50942b18562 0x62c363818d0f5e 0x4e2158c2b11066 0x146c28f843d166a)))))) (q (q (q (q (q (w 0x1f3c40b84b70562 0xbb437442b18a02 0xcb6398832d02ca 0x1a540a0810116b9) (w 0xf4e3e78c0b04d2 0xcb4204c8c303d5 0x115e17387ae865b 0x11bc230432d865a)) (q (w 0x13fc1df8ad488d7 0xcb425b84010722 0x170443e877888f3 0x1c3c0ca882d014a) (w 0x188c57f862f09de 0x205c200838f08f2 0x12dc29682b11066 0xbb43748165065a))) (q (q (w 0x65617387af0e62 0xa72200c4450539 0x29e4520846f17da 0x5940ca8a8d0802) (w 0xb9c3d782ed0dd2 0x205c39882b1065a 0x213a0cac8330f9e 0x28e4224429d82f6)) (q (w 0xe9c45c85190c76 0x12e43b3883b0746 0x1c3c0cb832f01fe 0x1ebc71887cf102e) (w 0xc640ca84ff0006 0x301c471852e8563 0xb6c4be8c7503f6 0x302a196c1e50b8a)))) (q (q (q (w 0x40c0808695127e 0x7ac2e281e5065a 0x5a471888171976 0x65427f80030f5e) (w 0x90463044018e62 0x1a545bb8067043a 0x2c4c1e982df05d2 0x2bc440b85c503ca)) (q (w 0x38c407f84ff0972 0x2d843bc43d3832a 0x10040c382b107a6 0xc3d78e3302d2) (w 0xac6398819509fe 0x1ebc0b481870655 0x1cc40ca84ff0006 0x29744be80708657))) (q (q (w 0x213c13881eb03ca 0x5a4718825106ca 0xc3d787950e62 0xcac128c19509fe) (w 0xac60ca8e330562 0x12e428d83350931 0x942195c4ff01fe 0xcac0ca8e330802)) (q (w 0x65471888170562 0x205c0c8832a84a3 0x94612881951c62 0x37e2158c0930845) (w 0x1cc40b28e3110fa 0x65427f80030f5e 0x65641982510dd2 0x3562128c101120d))))) (q (q (q (q (w 0x2dac524826705d6 0xcae004810303c6 0x99c05d82d7139d 0xbb45bb821300da) (w 0xcae40b832b05c2 0xcd605d80730335 0x10cc28683ef0b9d 0x140c081852a87a7)) (q (w 0x201c01082f887df 0x843d7816d032a 0xbe60ca88070e62 0x1432200c08f0819) (w 0x9a2219c42909b2 0xb745bb828b042a 0x7941718c410a5e 0x7ac22b8e310b8a))) (q (q (w 0x65440387af0042 0x11e626d8cd888af 0x121e08181010d29 0xe743f3842d0819) (w 0x126424d807d0a06 0x205c5e18ab71756 0x201c1758b770f9e 0xb5416985ed032a)) (q (w 0x13b617082bd0012 0x13b448288fb142d 0xaf406980c91066 0x2ddc22b8195100e) (w 0xbb437482eb05c2 0x1b1c143883289db 0x142624382da89eb 0x20b2295cb530af5)))) (q (q (q (w 0x27441e883d70b2e 0x1f9c3fb873109aa 0x1e5432085030c76 0x1fda2a5c1e50a5a) (w 0x190428187e7170e 0x16c4135882d00fa 0x654403854b1a0e 0xbac1708b771066)) (q (w 0x1ba40bf893f102e 0x115c0ca880705da 0x18ec12581548a97 0x1cc438789d109aa) (w 0x20b43fb8dd507ae 0x17043f380d50196 0x20cc2a585c71786 0x14240f182d70352))) (q (q (w 0xb845bb87cf09da 0xbb4374817f05d6 0x1e5422b8195100e 0x201c17686e90d32) (w 0x1b1a065c457032a 0x9c41438c6f012a 0x331434a883306ca 0x2ddc06582110686)) (q (w 0x1ba40bf82eb05c2 0x115c0ca880705da 0x13b644d84468197 0x18fc16b85b50656) (w 0x2af4133824d0d8e 0x20cc1b28271050e 0x5fc3e7805900a6 0x65440382ed0dd2)))))))) (q (q (q (q (q (q (q (w 0x32c109800f08ae 0x142617582e116ee 0x9341fd82d709d9 0x244036832b04ce) (w 0xd9413882870d8e 0x1ba40bf863f1066 0x115c0ca880705da 0xb845bb80cb0426)) (q (w 0x2ecc38744ed85d6 0x14471a819f0ed2 0xd740ca88070122 0x3c17682e108ae) (w 0x5fc49f454b8e62 0x65440382ed0dd2 0x152c3fb454f88ae 0xb845bb821304d6))) (q (q (w 0x14242a784ed05d6 0x1ba434c8c430196 0x115c0ca880705da 0x9ac31f832a8197) (w 0x109c4a586c7051a 0x2ddc1098195100e 0xd52195c2eb05c2 0x115c0ca880702fe)) (q (w 0xbb437480cb1076 0xc645d9432b8656 0x5fc48c83610e1e 0x115c0ca88070dd2) (w 0x24402c8051033e 0xb841ae800f0656 0x20ec22b819505da 0x3cc002432b8196)))) (q (q (q (w 0xc3e15a830e86ab 0xc3c34a809509e9 0x1c3c3ca83190422 0xd9448c88a306c2) (w 0x5fc17582e116ee 0x65440382ed0dd2 0xcac065883b08ae 0x65434c8806861f)) (q (w 0xcae17686e908ae 0x228c1388c6f0f29 0xbb4374817f06ca 0x20ec22b8195100e) (w 0xc3e195830f0196 0x20ec1878211070d 0xbac1708b770196 0x201c17686e902fe))) (q (q (w 0xd92065c457032a 0x65440380ff04ea 0xd92187c45706ba 0x2ddc14686c70302) (w 0xc3c16d81fb058e 0x654403826904e2 0x38c40f285c508ae 0x2b3441d430f8196)) (q (w 0x2b3c41d432b82aa 0x23ec2c783a31146 0xcb429788d30f2a 0x205c1748c070406) (w 0x1714187835d0f9e 0x32c71883610632 0x2b2c195432d88ae 0x14bc45180c901a6))))) (q (q (q (q (w 0x8f43ca8a4911f6 0xcb45bb8211042a 0x1f3c40b83610632 0xb1c18785c508ae) (w 0x32c71881e505b6 0xc3c0b68730861f 0xc3e22b8195100e 0x3fc6058275127d)) (q (w 0x17140f2830f090e 0x65440380cb1c62 0x1de2065c45706ba 0x65641980cb05f2) (w 0x393a17cc335017d 0x2124060430f8a06 0xfec586432b823a 0x8de0498236865b))) (q (q (w 0x30219ac00f187d 0xd7603a814f022a 0x103a1c3c5af1619 0xfc42094457811e) (w 0xe1e1ed83868827 0x1c6a1edcc811619 0x13ec3d644878106 0x316c04d81ac89db)) (q (w 0x142615a8ca689eb 0x1e822a5c4310819 0x153e37c87b31cae 0x15822a8c1030e7d) (w 0x2a243d0457b8b8a 0x1636218840a8afb 0x163e3d685f3130d 0x2f022c9c5910f45)))) (q (q (q (w 0x169e211841d0b7e 0x16ce31f81e914b5 0x3022e5c2cb0c71 0x225a2fbc241048e) (w 0x20c36245f988a2 0x185e1f983e48c0f 0x1af44018ceb0e49 0x192623686388c67)) (q (w 0x1aca32bc2cb1bb5 0x214205458d8b1a 0x4c00b80188ccf 0x1464213840a8ce3) (w 0x1a1e09684d28cff 0xf5c59684d50cfd 0x165c1f880a48cff 0x1a661a283108d2b))) (q (q (w 0x1ade31f8c5504d9 0x133a363c3431639 0x327431d46e989aa 0x18fc10a83008e17) (w 0x1c3e1ce8bd48603 0x5d6427817503d5 0x3b238ac0e1029d 0x4bc61140ed88f6)) (q (w 0x1c946f4872e825f 0x1f8a23dc6ef0e42 0x1e143cf87e51a1a 0x71c0e582988e73) (w 0x1d0621b850c8533 0x84419b828b1711 0x1d2e2638bc68e93 0x316a261c4c31172)))))) (q (q (q (q (q (w 0x72c6a241e783ce 0xdb40fd813e8ea3 0xc1619083048eb7 0x22a3b5c5291121) (w 0x29c23b6c63f0b8a 0x1b1441587e512b2 0x79443d8e4a8ee7 0x331c3a880ac8ef3)) (q (w 0x20543bc821f0422 0x376a3bcc1e503b6 0x1de43cac33f0686 0x76c32b477983b6) (w 0x1cbc0af89188caf 0xcdc3d68779106e 0x195e32b83410e1a 0x195c0f187cd0ad1))) (q (q (w 0x4c4099869a8ad3 0x195c1088c628f5f 0x20d463d8c2a8fcf 0xb3c17087ad0576) (w 0x137c386883705ba 0x376c46e869b0fea 0x76c40a87e718ea 0x1c3432b8779106e)) (q (w 0xaee0f185690f5e 0x5a413380910d89 0x1eb41af836104e2 0x2e8c1208dda89bf) (w 0x137a2b4c2cb04d2 0x15a431f83191a22 0x26542e28e4a89bf 0x52c3d645698576)))) (q (q (q (w 0x2441388b7b0d8a 0x1f342b4826f04d2 0xaa4397800f102a 0x15a615d821d05b6) (w 0x18fc17187491709 0xaa415a8b7b0006 0xe17387cd102a 0x195e15d89951b89)) (q (w 0x1d262e28b5711e9 0x8444ca852f1c96 0xaa432b82eb1bb6 0xaec2b482b50d36) (w 0x1b1455081748ef3 0xbb43bc85c1191e 0x1a6c00187ad0cae 0x15a415d87cd056a))) (q (q (w 0xb7c1748dda8007 0xaec00182da82eb 0x2ec402c83168007 0x171405642bb843a) (w 0x15a40a08ba28ad3 0xb5c16a82bb0f9a 0x2e8215dcddb0006 0x5045d04569843a)) (q (w 0xb5c3e682bb0ad2 0x376a15dc00305aa 0xaee15d82e105d6 0xc442b4c5810e5d) (w 0xaec108800305aa 0xbb437382e70f5a 0x3ec26f869a8b03 0x1604397833712fa))))) (q (q (q (q (w 0xaec10883110a12 0xe00182d705aa 0xaee08081030d35 0x147226fc3650e35) (w 0x1bda2c0c4410a02 0x195e377870113a2 0x1c063d8815f0e21 0x1e4a3bcc4b91a2d)) (q (w 0x1e8a3f3c7f5025a 0x18fc61847f79be6 0x84419b8d02905b 0x113a419c63f0516) (w 0x183c0ca43c38786 0x213e1f88a569077 0x218244bc18317ed 0x383c56e4861871e))) (q (q (w 0x34e0698da49167 0x532209c05d0825 0x272c3f548d18262 0x5a469148dd9016) (w 0x18fc48a869491c7 0x1c940b287f691cf 0x258a3fbc2750dbe 0x2d0c4b148e984fa)) (q (w 0x1b2c54b87ea91f7 0x62c6a74905906e 0x1b1a483ca09153a 0xfc419646c789d6) (w 0x1b041978cb6865b 0x24563d488290e12 0x9321edc22307b5 0x11dc0754217842e)))) (q (q (q (w 0x18fc2498560849b 0x1cbc590872088ef 0x1ea248cc72517fa 0x1c9248dc83b13fe) (w 0x1dbc3ff492b97fa 0x256462588049267 0x1c6c45f87349287 0x22fe39787210e4a)) (q (w 0x2d144b383e10a5d 0x88c4a28b549297 0x1b454a495b8c7e 0xd942c9406d800e) (w 0x261627f85929307 0x7ac01082e7052d 0x390214bc833056e 0xb9c14b82a9056e))) (q (q (w 0x206c4f38e08852f 0xb9c29c853f039a 0xc424d0c2e305ba 0x20cc4168cc706ce) (w 0x2a8a416c2e305ba 0xb8c16e8ce10042 0x200429288069067 0x68c48845258efa)) (q (w 0x174c569852f0b66 0x86440185251016 0xb8c16e87270042 0x20cc19b8311040e) (w 0xb9c14b89a1105a 0x201c5f18c268347 0x200c10389a30346 0xc4410c82dd0042))))))) (q (q (q (q (q (q (w 0x26844168833066e 0x364a0d1c2e7052e 0x26544da852583a6 0x31740cc83eb009a) (w 0x17ec6b889c309ee 0x237c31b8b910c76 0xb9411c823f040e 0xb8c16e87270eb6)) (q (w 0x20b441983370622 0x68c17382971342 0x68c01088088347 0x268441681eb05ce) (w 0x279401341a3852e 0xcde30182978c7e 0x13de31b863b1a7e 0x367431f83671709))) (q (q (w 0xd341a7834905c6 0x220c65f434989ee 0xa4c1728ddb0d06 0x14f416e863f170a) (w 0x389a149c34905c6 0x17944af862f01d6 0x4c0078335104a 0x6642d886a50396)) (q (w 0x666464863f0516 0x9ac0cc85030141 0x66631f828b047e 0x27f435288f11049) (w 0x78c13581990122 0x16c411f82e505a6 0xa4c145844d1a1e 0x143a0ccc63f0692)))) (q (q (q (w 0x1fa46d8842d177a 0xa4e54280990e22 0x10dc2878a4f1779 0xd3e28187e88693) (w 0x1ccc14986c90692 0x8fc41a882f04d6 0x564145863f0b62 0xa4e0cc82e51192)) (q (w 0x18da1a4c1590a15 0xa4c31d81cb066e 0xb8c6fb4293869a 0x315a0ccc2930332) (w 0xa4e16e82e3118e 0x6243648b99069d 0x1fe426d829302b2 0xa9a0c4c199107a))) (q (q (w 0x18ac06184650bae 0x308419484db1336 0x20f43fc81890e22 0x6260d187970332) (w 0x2dfa149c2e51c01 0xb74463829b02ce 0x7ac149815905c6 0xb945078cbe8527)) (q (w 0xb74171875f09b6 0x7ac0cc81890526 0x68c1728e0e8537 0xa4c3cc84db0a16) (w 0xa9e0d181eb0332 0x63e433818f0dc5 0x1b9419bc207123d 0x9a429188551c3a))))) (q (q (q (q (w 0x7945e286bf05ca 0x142c1e884ab031e 0xb8c31f89d10a1a 0x182c065860d0516) (w 0xcda0c7c1990312 0x2f1439682690a46 0x37643978c1503ca 0x62431f818f0e6a)) (q (w 0x63e145819905c6 0x6146cf8e1d1ab9 0x63c26d8911150a 0x2a9441441858332) (w 0x18340f282d30196 0xc6411d82690c16 0x231c1b684e519c6 0xa6c14582a7030a))) (q (q (w 0x6240cc863f0526 0xd241b6418583d6 0xb941348bbd0476 0xa2c31f8c8303ca) (w 0x9340aa418f8312 0x178400486f10936 0x2fbc5ab802f05b6 0x139454285030142)) (q (w 0x8f4172860b0196 0x1adc60582690476 0x7340e5863f03ca 0x63c64184d50516) (w 0x68c0cc8189030a 0x10b441b40cb849e 0x62628687eb030b 0x33f2065c2e70195)))) (q (q (q (w 0x85440187ed0b0e 0x2f141348523040e 0x71431f8d8103ca 0x32e17380cb0516) (w 0x33820c7ca531005 0x66606582e305ba 0xb8c5c182e70535 0xb740cc80cb049e)) (q (w 0x66601087248197 0x24441a685b10c75 0x200c35f83d113a2 0x183414b880106d2) (w 0x1e243f6860b100e 0x201a126c7db1012 0x2a5c30583d10d7e 0x266440086bd0c66))) (q (q (w 0x934542883f1896 0x7ac40487890fb6 0x66440288330a06 0x68c0f582e70042) (w 0x5bc3c440218196 0x283462e40cb9222 0x331a0b7c5c51196 0x1c20ccc1f51252)) (q (w 0x108a0d1cb8503b6 0x1fea126c42507e2 0xc0c26886570652 0x175c68e428b99a2) (w 0x136c0968303148a 0x344427f80208527 0x117c080849e8043 0xcc4ca429b874e)))))) (q (q (q (q (q (w 0xb47104033806a 0x142411d80ce854f 0xb8e4ff81ea85bb 0x8ec0cc8c7311b1) (w 0xb2c0fa82b7133a 0xb961b0854e8333 0xe60d581af0071 0x26ea067c87b019e)) (q (w 0x142406882dd1a16 0x66426642e7801e 0xb420ccc2b705b6 0x6643a186ad0aa6) (w 0xadc00482e705b6 0x21ec13e8b8a85cf 0x27c42ca87e50f3e 0x1ab42a981eb0d4a))) (q (q (w 0xadc16d86410042 0x31a430f849c8607 0x14fc00580330686 0xb6c0fa85e5059e) (w 0x13cc1f54329856e 0xbf461388850c76 0x341c2e483ef0c3e 0x2c194887b0aea)) (q (w 0x664320803303d2 0xb3c29f82db03ea 0x1faa194c2b70bca 0xcde1a187d9096a) (w 0x31e402f81330b86 0x8419481a905a2 0x7d40cc864105ce 0x26ec228837d05b6)))) (q (q (q (w 0xc0c2f282cf0a7e 0x13e419b42d1856e 0x78c2e3887b18f2 0x14fc16782d104c6) (w 0xc0c4dd85e508a2 0xadc16d819903ea 0x395c3ec42d18c82 0x47c18c86ff0fd6)) (q (w 0xd0c15b83411abe 0xb92181c0210396 0x1a9463482ed02b6 0xc6418185bf0b86) (w 0xadc1a08d5f023e 0xb9601081cb0686 0x1a940f589f102ed 0xd8c3d141778d5a))) (q (q (w 0x107443a81390be6 0x19442ce81eb0b92 0x124429f86310116 0x5dc4dd85e5024a) (w 0x1641ad815b0766 0x84009813300c2 0x190416582e50632 0xb4407f830b056e)) (q (w 0x171c0b282e282ef 0x1a6c33e87450da2 0x8407f81770e7e 0xc64168864105ce) (w 0x1c6c42686b282ef 0x4e42f98cdb06c6 0x3fc248841d10ea 0x26ec2f2895f0a7e))))) (q (q (q (q (w 0x87435281eb0b92 0x16c03180131416 0x5dc4ce82070072 0xb4418c82e70042) (w 0x1e7a0bbc2b70c82 0x170c0f587e519de 0xc6401081770b8a 0x5de16881030c82)) (q (w 0x5dc02f8103019d 0x17c067417785a2 0xb4629e8d06819f 0x1aca171c2b11199) (w 0x5c437c871b02ba 0xc0e2578a0085cb 0x2e7a185c5f50bc5 0x2419143298b7a))) (q (q (w 0xcde2e38aea8647 0xcd21a4c5c509f9 0x171458843358026 0xd3e0048418869b) (w 0x1de21adc3911669 0x71403641918322 0xd9e4a089e880db 0x23821b6c2c115fd)) (q (w 0x140c3b043f18722 0x119627f8c1a8833 0x264a171c00705c5 0x250403244b589fe) (w 0xd760c1835c80cb 0xf6a272c2c1145d 0x184c04543db95ee 0xe4e1c9886089e7)))) (q (q (q (w 0x216a1f8c39907e1 0xe9c45a44f782d2 0x13f627f806489f3 0xbbe17a82ef0015) (w 0x31ca1f3c3f507cd 0x2f72284c343067e 0x14241cd863907fe 0xffe2fa85730ae2)) (q (w 0x4fa284c8751665 0x2dc0ab829101ce 0x63428d454f8306 0x23c5dd81ea8b67) (w 0x9c31a45d780fa 0x17ee29f853d102e 0x2222317ca531055 0x30e4008463184e2))) (q (q (w 0x14a45e24683986e 0x1a0e31f86828d6f 0x29f235fccd11175 0x2a32393c40719ae) (w 0x1b227ec4b709fa 0x1c9c35e406d80b2 0x1c9e40187db0e4a 0x7023adc19f1651)) (q (w 0x31f23b0c1030202 0x244406587798bde 0x841b089848197 0x18ec2d089208efb) (w 0x1df63be8319063e 0x338c1eb84dd09a1 0x1c9439686ef0e32 0x32a403c7210e46))))))))) (q (q (q (q (q (q (q (q (w 0x201c09787390efa 0xa5c28181eb130a 0x32e27f802102f2 0x1c0c37f8b7915b9) (w 0xc6418f8d250e1a 0x5e414b850306c2 0x1e7a381c4ff0042 0x14c63d087a30a62)) (q (w 0x4bc29887031695 0x840bc850308f6 0x390c36f470389fe 0x1ddc39947399c02) (w 0x380426e86548efb 0x13fc39286ef0a06 0x7942bd48078e46 0x205e7038a028af7))) (q (q (w 0x292412c95b179d 0x32bc135482d8b76 0x22cc3c44833928e 0xd8c14583c91b46) (w 0x164c01482f90be6 0x7ac48887390042 0x256c35b81550232 0x9141248947128a)) (q (w 0x2f941e883e5038a 0x21b460185bb088e 0xe641c8829703e6 0x2b8c560895f0542) (w 0x11642f1847d09fe 0x18fc1ca8503014a 0x308430689148733 0x84403804d05f2)))) (q (q (q (w 0x9ac0aa811903d6 0x1c4a3894512b6 0x914124823f1122 0x16ec2238be5038a) (w 0x2b8c56082a1052e 0x11642f1847d09fe 0x18fc1ca8503014a 0xe661c8895f0732)) (q (w 0x56a223c02f0935 0x1cd223ec15902a2 0x1b3c39187250efa 0x1e2451b87a28d6f) (w 0x1ce6392880b0fda 0x320c23cc4791051 0x136c666477d8c1a 0x38a43be87f9107a))) (q (q (w 0x9d46ec8c6714de 0xd40038b008efb 0x3fc24d83af005e 0xadc39c877d0232) (w 0x13fc281863f0042 0xa845608a510722 0x2b8c1cc845912be 0x7941748c40806b)) (q (w 0x13fc08c8ac10c7e 0x14c0ab477d806a 0x30b241fc13b026e 0x9d45718ac10a06) (w 0x23c06548618efa 0xbf2433c80703d6 0x18fc4538091182e 0x542436c1dd035a))))) (q (q (q (q (w 0xda43cc48839bc2 0x1fac39a88310ff6 0xc846bd8784910b 0x221427f85930c56) (w 0x140c2a0827503d6 0xe34430886d0ba6 0x178c2f58ac112be 0xd4571839908b2)) (q (w 0x1e1a315c8f10efa 0x221426d8861914a 0xbf2436c92b0b26 0x7940d68c0b03fe) (w 0x21b40f581dd114e 0x174c3be88f10c56 0xe3427f85030c7e 0xe644af8ac115c6))) (q (q (w 0xd601080350a82 0x4b401089bd0f45 0x1c9440587ed0f12 0x13fc4af82a1006a) (w 0xd64af82b715c6 0x177c1d186f50935 0xa5c31f8a250736 0x7fc592438d99e6)) (q (w 0x47c42e434d869a 0x2b0c3fa43999736 0xe662b183990ff6 0xe643f98ddf099d) (w 0x1faa1cccb9b023e 0xe64315c7d917a2 0x15645cd811f11da 0x17a4228863f091a)))) (q (q (q (w 0x31ac31d43998a06 0x8643b5477d8686 0x200a3b5c63f128a 0x21b63f687db10ba) (w 0x1df4304876b0732 0x7e463b8b9b023e 0x114424685590ac2 0x18fc15b85e90bca)) (q (w 0xd414b84ff0a06 0x24d4365439999e6 0x1cd23b5c6b10d66 0x1fd2459c7191992) (w 0x18742f248b58ee6 0x18fc2f4848d0ab2 0x232c08c82fc9177 0x4b442e48c98042))) (q (q (w 0x15840fc88c890bb 0x123c31f848d0ab2 0x7e62f488bb09fe 0x67a145c28b07a9) (w 0x5540ab80590176 0x1f6c50b86da87ab 0x336c03688828ab3 0xb4c2b0406d82b2)) (q (w 0x22ee31f81f9091a 0x310416c89570719 0x33cc31f85b50b62 0x15642c9438d838a) (w 0x140c08c81eb10ce 0x23bc45e802109fe 0xc641a9823b0482 0x18fc2fa838d0c76)))))) (q (q (q (q (q (w 0x18742ad438d852e 0x178c169863f0ab3 0xe346b0875485a7 0x33cc01a82d30c12) (w 0x22ec2f181f90732 0x308c5a58bf283f3 0xb4e488817908f6 0xe3603a8be50149)) (q (w 0x1fd43c9877b0f59 0xfdc2cb4399906e 0x331a1fbc63f0806 0x2244435821905d6) (w 0x18fc61c895b13ce 0x5540cd81fc8807 0xd5c1fb8945128e 0x18fc473882d044a))) (q (q (w 0x3ac01081eb052e 0x23c420184ff0232 0x7f61038503006a 0x66c1c789db103d) (w 0x4ec0aa8695014a 0x8ec10d823d047e 0x81c0fe81c50472 0x840f582970c7e)) (q (w 0x100c27f811901d6 0x7f6281803511e2 0x66c54a86271209 0x9240aa8911100e) (w 0x251c1e880570b42 0x32bc0e28007128a 0x3144448859f0b32 0x18fc08c80eb03fa)))) (q (q (q (w 0x13fc01a82970a06 0x202a0cdc02111e2 0x1cda0c4c6270312 0x195c35f84d105d6) (w 0x165c10a83d10d06 0x18fc0c485a10b32 0x201c281882509fe 0x4ea0c4c19b03f2)) (q (w 0x24440c441fd928a 0xc041ab418989fe 0x67c1c681548603 0x11f40c4438d9106) (w 0xa5c27f80eb071a 0x18fc47881fd006a 0x66c28188250602 0x20cc44841898042))) (q (q (w 0xba4341821507ef 0x18fc0cd81890807 0x100c08c41898a06 0x18fc1fb419b8c7e) (w 0x254708873887ef 0x1a0c0d58c5f1366 0x24441fb82150442 0x84180838d08fa)) (q (w 0x74431f882503fa 0x12042f282a1052e 0x140c27f819b01d6 0x17ac2f1845f006a) (w 0xadc11241fd8312 0xe3423e8d76844b 0x251401083570e72 0x1a0c4d9822512b6))))) (q (q (q (q (w 0x1794150863f18a2 0x13fc0cd80eb0902 0x178c22f80350a06 0xa5c0c485eb03fa) (w 0xe3423e8da6844b 0x166401085930492 0x18fc4ad89450436 0x140c27f819b01d6)) (q (w 0x7ac2f1845f006a 0xa5c0c485eb03fa 0xa2c403421b844a 0x26440aa83d11222) (w 0x70410c823d0de2 0x89410d8891136e 0x117c0cd80eb03fa 0x17942f182a108a2))) (q (q (w 0x18fc0c485eb03a2 0xd414b84ff0a06 0x66e47b82308313 0x9d445f887d0731) (w 0xa840f587390b26 0xbac6348c270346 0x714010863f05d2 0xe6440241fd8392)) (q (w 0x56441f847c8437 0x8c64b889ba844b 0x7f2145c48f0771 0x62427f850303f6) (w 0xc064ff821a83fb 0xeec45f83d50632 0x7041d7806d00de 0x21f410d438d86f2)))) (q (q (q (w 0x220c0ac83b9917e 0x140c2c9838d0de2 0x840c481f9052e 0x23c401a80eb09fe) (w 0x702014c1fd0052 0x7ac605826d005e 0xb4c24d83790052 0x29b43aa861f05da)) (q (w 0x140c31f89030bc6 0x23c40c4803509fe 0xb6c11881fd0042 0x2543ad87028053) (w 0x302c13681c10276 0x8414b84ff0c7e 0x30449c815485a7 0x1f405180cb00e6))) (q (q (w 0xa5c28186f1006e 0x8427f81eb0b26 0x8403683b88147 0x164c05181c10e06) (w 0x3ac3aa82d303d6 0xb041e6838f078a 0x140c311898905da 0x6240fc8035052e)) (q (w 0x7f401088f109fe 0xb24246848106fa 0x1b616d82310052 0x112c0e683cf10ed) (w 0x254115823d004a 0x9a461783e9035a 0x15e408c8c0b04da 0x1204246806d05fa))))))) (q (q (q (q (q (q (w 0x140c31f802906fa 0x7e401a829709fe 0x7f447880210312 0x24d2012c2db0462) (w 0x2e046708b930ede 0x7aa014c7550ebe 0x1b601084ff1306 0xa340cf81570e05)) (q (w 0x13fc075822500da 0x90c1388021052e 0x16409d406d8482 0x22cc1b285308147) (w 0x54c08881548197 0x222c05180cb0383 0x1b408c826f051a 0xa412182410472))) (q (q (w 0x18fc16d802504e2 0xd414b84ff0a06 0x7f447880210312 0x4ec59440258462) (w 0x1cc0378079033e 0x9614580248053 0x1b6580821304dd 0x1be16c848f0bd1)) (q (w 0x182203cc1890e05 0x27ac01a80cb85da 0x1eaa03cc02500f2 0x1cb43f987910ef6) (w 0x32c4f58024844b 0x28c4aa40cb806a 0x4ea118c1571106 0x255413581550426)))) (q (q (q (w 0x1cfc3bd873a8427 0x22c445787470cfa 0xa3410942438122 0x120448142138052) (w 0x90c109428b8582 0xa40f18231033e 0xc0445f42138042 0x220c18c81590463)) (q (w 0x242c2c986f102aa 0x31dc014821303d6 0xa5c281863f0516 0x8427f818903f2) (w 0x3ac03c802503fa 0x90e47880350196 0x1bc40aa83190461 0x84c0f5890b0b26))) (q (q (w 0xa6010863f0052 0x32fc5c08a1d1725 0x1ce413a80290ebe 0x3ac1218c270542) (w 0x13fc28180790196 0x6240fc8035052e 0x940fe802111e2 0x21b469b862a8053)) (q (w 0x78c10381eb117e 0x14dc1a081a910f6 0x1e663b81d30042 0x4d41f58a0d1215) (w 0x114408f8c7700f2 0x26ec0cc853f06fa 0x1bc01489e7056e 0x18fc47881fd004a))))) (q (q (q (q (w 0x6240fc84ff0a06 0xa631f806c804b 0x282036c7430145 0x3022037c009001e) (w 0x1fea03cc0eb0192 0x20dc46e80c99356 0x46466d40cb8fd6 0x62601082fc81d7)) (q (w 0x1d540c480ff05b5 0x9f46e4418998ee 0x38a46338a6f1bb2 0x7f60108593015a) (w 0x9c466d83630e2d 0x7f40f581a30522 0x84e0e280210c7e 0x1ec38b813d1c51))) (q (q (w 0x7ac0d18291033e 0x18fc109831903fa 0x942fd81f9052e 0x8427f85030ba6) (w 0xd41748079038a 0x9243aa407b85d6 0x67e4768d251352 0x5e423d83610a61)) (q (w 0x13fc281831906a6 0x35f452942138042 0x1c8439187250e5a 0x1e145c387928463) (w 0x90e3c487870f22 0xa2e0ac815302f1 0x1eac3d08b870f3d 0xa2c1b087ad0f46)))) (q (q (q (w 0xb26010807d00da 0xb2413581fd03d5 0x55438141fd8c7e 0x18ec125803500f2) (w 0xa5c0cf81890426 0x174c01285fb00f6 0x70203cc06d0a06 0x4f429841c1852e)) (q (w 0x8c412180790382 0x7f4010807d00da 0x18ec168824b048a 0x1ec0cf81890426) (w 0x7e401285d30bf6 0x1b628184ff052e 0x1b4135811912f9 0xb4401084ff0c7e))) (q (q (w 0x624109863b048a 0x17ec03d8297033e 0x1b628185d3004a 0x143a03cc1a70f61) (w 0x319c306842d10a2 0x846c08275015a 0x28fc2198c9680f7 0x12940c4c42d0b9e)) (q (w 0x1bac1cd83b115ba 0x20643fc87b1106a 0x1d643f487970fa2 0x360413a807b0fa6) (w 0x16842d8868305d2 0x13fc31f8503014a 0x111c62f407b8042 0x2dac08184cb0bbe)))))) (q (q (q (q (q (w 0xf7c34181bf05d2 0x18d42cb8c470476 0xe2c5b185af0c76 0x13fc478807b071e) (w 0x1b40fc8035052e 0x140c01285d30bf6 0xbac0cf40358c7e 0x17ec14b803500db)) (q (w 0xd628185d3004a 0x1ee3f6818f0fb5 0xd424781f51329 0x63c4dd8034831f) (w 0x331c34c84ac831f 0xadc3be41a78eaa 0x17ec01a818f034e 0xa5c28185d3004a))) (q (q (w 0x24ac53e8d9e804b 0x126a01ac3d70a1a 0x179c1d786090c3e 0x317422f838f072a) (w 0xfac03081af07ca 0x14a418883411226 0x1df4281863f0432 0x31cc15b8b9b052e)) (q (w 0x375c3f6418f804a 0x1f920d3c9110ef2 0x1f8c3f583c90c8a 0x5bc0f58593034e) (w 0x15dc336891102f2 0x47c27f85030042 0x31cc15b877d1736 0x940c786a5052e)))) (q (q (q (w 0x12042598a9882df 0x1c844958488831f 0x1e240938802834f 0x3aa093c7ed0fb6) (w 0x3ae0ac8a85118e 0x70669282491351 0x7e63f589510f3d 0x256410d89630449)) (q (w 0x1fec01a883083fb 0x7e44ef895903fa 0xa3444588b31116 0x69c392403584e2) (w 0x1e143bd879e834f 0x272a0fec7db0fd6 0x1e82109c7eb0192 0x1e1a118c7871146))) (q (q (w 0x29ac3d04243962e 0xa5c0e0897c8497 0x1b543bd86ec84d7 0x9d636f86d70dba) (w 0x20c0f5828d0d95 0x61420542c9811e 0x61613889350592 0x614164c9351015)) (q (w 0x27d43b5418584e2 0x26143d181eb051a 0x9c469e83d1030a 0x17bc1cc41858c7e) (w 0xb4e3d187b309b6 0x12a425285ad0311 0x207410d8add0bde 0x15fc117877b0eba))))) (q (q (q (q (w 0x202a0c4c5d71b8e 0xb4c0c482d99146 0x9ac3528275030a 0x7f431f84ff0fee) (w 0x61628184ff04d6 0x1e143cc84db1af5 0x1fdc13581850f12 0x1fea0c2c50309fe)) (q (w 0x1fdc13581850462 0x1fdc281891909fe 0x1cba0c2c26b09fe 0x1c6c6598321190e) (w 0x1c8c39287350e32 0x7f63bd8d2a8313 0x7f43d08d910f3d 0x136c45287a083fb))) (q (q (w 0x1e4a0fec50303fa 0x140c0fe87850486 0x84c41b41fd8a52 0x79401a826d00fa) (w 0x174c0fe888503d6 0x150427f85030c7e 0xfb40fc41fd8a52 0x7e6112821b04fa)) (q (w 0x13fc0c487f703f9 0x1e2445187a28313 0x9ac0c281891016 0x4ba0c2c4ff0fee) (w 0x45c0aa85310336 0x254145849b034e 0x81c11e823b075a 0xd46058269035a)))) (q (q (q (w 0x178415c80a30c6a 0x79446580290bba 0x140c31f85291a1e 0x13fc08c837f052e) (w 0xe446d6402981fe 0x179c1768609031e 0x3fc281845f0572 0x5bc01081850052)) (q (w 0x1ec201ac02518e6 0x1e441e87971146 0x840c284ff05da 0x4be0128c7302de) (w 0x1c5c0aac8a31c51 0x840c2802905da 0x6260128c7302de 0x1aaa0c7c28d03b1))) (q (q (w 0x66e38d872f050e 0xa444581891ca1 0x13fc0b78021030a 0x4be097802518e6) (w 0xa340c78c4904d1 0x8541bf82b9025e 0x13fc08c80290d4a 0x31cc01081850c7e)) (q (w 0x4ba0c4c16f004a 0x2dac01a81af031e 0x1a9427f81190312 0x5bc01081850052) (w 0x17da01ac02518e6 0x28406c81130222 0x255444e84130352 0x18ec5b582db0482)))))))) (q (q (q (q (q (q (w 0x16c42ee85db026e 0xd43578b031636 0x46407f80290d4a 0x31cc0b78021030a) (w 0xa5c27f85030c7e 0x9a2014c02506fe 0x35e453282db1b7a 0x941bf863f03b6)) (q (w 0xa440ec80290522 0x218c69640358052 0x44625881f68143 0x26a408889af1609) (w 0x14e41bf82970bea 0x2012088c029004a 0x1e8c40086bd1a42 0x32e2089c7250fb6))) (q (q (w 0x1834360412f838a 0x94294885b0d92 0x143a0b7c4ff1116 0x250c445816f10aa) (w 0x4bc38b850309fe 0xa428182e90226 0x13fc01a80250a52 0x2ef43bd8e1c806b)) (q (w 0x4be714850f0227 0x5be3ec88170fd5 0x289a0c2ccf90e49 0x21f405641898b42) (w 0x13fc2c987f7031f 0x13fc08c80250a52 0x446088803503d6 0x69e27f85031231)))) (q (q (q (w 0xa40e28cb90049 0x36e421680ac83b3 0x164c3fb8d81025e 0x88c030859a825f) (w 0xe542dd812f1416 0x123c53285e70c12 0x69c0e285030c7e 0x13fc08c87f70222)) (q (w 0x764014803503d6 0xa443480250a52 0x7dc15b812e83ef 0x1fdc08881a703b2) (w 0x14a401a811903d6 0xd601284ff0a06 0x174c45f81f91109 0x150455f8111824e))) (q (q (w 0x17740d181eb0b26 0x18fc0fd82db132a 0x14e429182970a06 0xd435281e1038a) (w 0xa417487f7004a 0x80c2af412789fe 0x18fc0f081270926 0x9401a86a50052)) (q (w 0xa626d87ea804b 0xd6397808f0fc9 0x179a012c0210049 0xab446582cf091e) (w 0xb2c4c74127804a 0x179445185290f12 0x18344008127059e 0xab416f87a30fee))))) (q (q (q (q (w 0x940e5880b0042 0x172a097c4ff1012 0x9414b812f0bfa 0x4bc1708024825f) (w 0x1bdc1978798825f 0x20fc0a841a791ee 0xa601487d883b3 0x7de3fd88a30f0d)) (q (w 0x5ba0fcc2cf0bcd 0x7ac35b8259011e 0x50c2d4820703c6 0x73c0e581c70a06) (w 0x8416f87f7025e 0x74c170837d09fe 0xb3c165863905b6 0xa5c01282ad091e))) (q (q (w 0x2864089850a8287 0xb2c31c82df0fee 0x941708297059e 0x44e09784ff0042) (w 0x1a943068dcf111d 0x18e42f281131aae 0xa5c15682cf0596 0x44e097802505c2)) (q (w 0x1ecc3d887770dad 0x1fdc09781130f42 0xb8427f802105be 0x9416782cb0c72) (w 0x4442c94113852e 0x1504093852903d6 0xb7c3fb85030226 0xb2c31c84ff0042)))) (q (q (q (w 0xb3c2f28523052e 0x50c088c025055a 0x44c3fb86b68227 0xb8416f802109fe) (w 0x9416782cb0c72 0x37c40884113852e 0x117c1658113100e 0x7e401282df055a)) (q (w 0x169a012c025055a 0x288424a40d381a6 0x13d413741119282 0x16c421894e8227) (w 0x21d439f86b3066e 0x109420d8bd9084e 0x16fc3d687a70f3a 0x140c24a845f08b2))) (q (q (w 0x280c3d941278f3e 0xae425088a90fee 0x117c3cf85031576 0x167a097c7a10f46) (w 0x1e7a0a1c59705a2 0xafa0b7c7ad085a 0x10b43c941c788e6 0x7f6165831283f3)) (q (w 0x142c287842b09c1 0x17c114887a8427 0x34cc22289068437 0x8c607088d0844b) (w 0x3532121c0430ead 0x2a7423289750882 0x1aac1058d6284d7 0x1f46268bf103d6)))))) (q (q (w 0x117c14d8b4884eb 0x258214bc0250572 0x5c40bd8a091952 0xafe355871f0e52) (w 0x2d84168cc4f03d5 0x28240d386ab057e 0x1c6c17183a11172 0x4e420381770042)) (w 0x2fc4626871f0e52 0x9455d83ef0cfa 0x57f 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,12550791280),(2,15089733908562725388294),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,657604719695413264),(16,193),(18,1990879),(19,16309264590),(20,1135020362305347662),(24,1071953480082710663),(25,133604018970759),(26,113257214238735),(28,8965959886971203567750),(34,65289410570967669760229511),(37,896308694488260742),(47,133603280773259),(50,8486502194534202065096),(51,71939498824640145560748174),(54,76473745663674071601873076),(55,113259563843727),(56,71939720181063231424790694),(60,1117015865776078881),(61,8634085146068741914638),(63,24181431194046605044023303),(67,122406174417886809864421391),(69,1117019166324342881),(80,564562320288991114303527608456),(81,102264984453263),(82,8781713157805590560972),(86,16644882544),(89,71334740848004539675189385),(99,8117414157133615882380),(100,1135035757279961163),(101,9298212978621546463246),(103,1094478076094636166),(105,549712178269020438966817751195),(109,599232802892935527474352636061),(113,64383048328715367900954771),(114,8117409665079062012051),(117,8265145753853265944609),(118,995394484165582994),(122,1012654900665982928595003260938),(136,626466576952155206759021691087),(137,589322027769149009063056818322),(140,123160269013145),(146,1139547611231699131),(147,601709891454500448896780189760),(151,616567590072667085345210875968),(155,12483526811),(156,8412728724089973891266),(158,9150620974240502358075),(159,1026919682966642856),(160,7158138437551722381450),(161,8781708649256550039720),(162,1058470718747271319),(163,1071952929991352455),(165,35737349382161),(170,9150620990737203339296),(173,105563586494497),(176,16711950531),(183,927847082864812096),(184,85771571175457),(185,8228090126223656927371),(186,11543978096),(187,133605562474574),(188,123158188490785),(190,85218258731082),(194,1008919572671488015),(196,8744265651027836411951),(199,1117019155787538464),(200,123708950913169),(202,1982578),(204,133603213394070),(205,105562780344350),(206,20771540470983943131799324541116284994),(207,626472924476817994562544238760),(208,123155570950240),(209,589330189272841532768808984748),(210,282282671486287045049010348046),(211,1135009371148263485),(212,873790146729820294),(213,873792345753075846),(214,873796743799586950),(215,124804368777350),(222,14905419600110310195234),(223,873791246241448070),(224,1139547611231649965),(225,873797843311214726),(227,1121522765885251784),(232,16376553667),(235,2089335797133173826439968242941962),(236,66497856892333821558685842),(238,127008761045127),(243,1040445325121503367),(245,1425454),(246,7084198277837396107289),(248,58032387359115173029216285),(249,133606435250206),(251,1135009366719078432),(252,837722862441324602),(254,76473745663674069118451880),(258,128103306305670),(260,5387070839943407722528),(262,7158178969948368552070),(263,10994736881380184383498),(265,1010196854678518973768973959200),(267,71333560175304735051579531),(269,8966171565502290575532),(274,616563056637872149712663191697),(275,1053944579064430763),(276,1053937981860438154),(277,1053944578930204810),(278,1053944579064422538),(280,56826413324833400894414988),(283,62871780292669494613074056),(289,435807185773817442327222927495),(293,7084112727589572313120),(294,8781650092016235233422),(296,122060287942803),(302,73148498588871348504903814),(309,68917073752772812899328145),(314,62567298258400157928742942),(317,3947895998188370518033),(325,67707963330606158870315041),(327,133055806300295),(329,37783175050993310567456799),(331,133606367944851),(332,105565264421038),(333,1094501717943902355),(334,35737282224145),(339,133603213303943),(344,71939277558301698171216011),(345,111612913737874),(349,10134569072),(350,1089973376486105234),(351,4929214861156287541127586381946910),(352,16711983320),(354,20771621605574722358532351492748804162),(356,76170591209447962200899616),(360,15101190190),(364,9298167872247065698336),(366,102815948267667),(369,71939277558301698171453579),(370,105563586428961),(371,133606703325331),(375,1026926829456531591),(380,4543774792309250267780996622565512),(381,123709555343520),(385,123709622419576),(386,562985691508981786),(389,1139547611231699154),(391,127008090218646),(393,76473745663674068514472104),(401,126456387977363),(404,1094503917638443174),(405,310374242490502703344517289643383903584392),(406,1090000316467355818),(409,589328375662890811123247399054),(410,1071953480082743435),(411,8191286724913870004363),(412,66496823744058005491163275),(420,1040428282691068039),(422,1040455770481967273),(423,1035930730310582419),(426,1012654900665982928595003195398),(428,123314123386405014953541657),(429,1121520017106182351),(430,4462667441652123926058495919726737),(435,8486502191785020342472),(436,282282671486287056044932063263),(438,9298280542513307295960),(451,9335142501613366255786),(457,122059280818311),(463,1468229558448218118),(469,8670969628123868012742),(471,1035941177416278150),(473,139104530112690),(474,1008911876090101792),(478,475412501027287136226008105007),(481,1008925627570028688),(485,472934591092088846),(489,508960089374588960),(493,8929287110392716681355),(497,4612167954169413746717),(499,130307833028746),(500,128656686538890),(503,14497210503),(504,1121529913314910421),(511,42041886288398561291628534474988863675),(512,360331405596942367),(516,15503990830),(524,8523368653385798598790),(526,936862535504150670),(527,76473561164692741804105885),(537,436899196936232992),(550,1067475718978773158),(555,355825057190502431),(560,133055135768722),(561,8264843959344669614112),(562,8412728721890614984864),(563,564568668182832007651624870082),(564,8265069192108703219744),(565,134706416476306),(571,1040455773703159959),(572,5111736704880821469142725029224479),(575,61579161247777),(579,864734563459538959),(595,544988886527975456),(602,8412728722437417648273),(608,1013422079767593006),(609,76472970819354881825120401),(610,116009685147786),(614,133603280773274),(623,105556337754142),(626,76171514204267913856876744),(630,7083986621851129610257),(633,1035949969079476321),(635,62126769299473),(636,127008157327526),(637,508960090112655377),(638,9187514500330670375112),(644,71939498937244980926881927),(648,1121523315976298665),(649,127558852821199),(651,9298023790048297885727),(658,91818817871914),(659,122060086124691),(661,1049465171914064022),(662,16242229475),(663,16242262243),(667,8412557569709195894923),(673,34155954793723862473629727),(676,74961592044279626497867910),(677,508950193299922958),(678,864776897878794299),(679,310374076215306300052738174765237382774920),(680,864774151382057024),(684,9187582061473450180774),(690,168800160858396484364908356664655144878146),(692,103911365550105),(693,95667175825440),(694,76171477315259721531342982),(695,13282196222757367775272),(698,1094503914685292717),(699,133606166454407),(701,127008761233583),(702,58033051509449222906961949),(704,1013430876330262673),(707,481939042305957930),(708,131407546204387),(710,58033752512745622305505294),(711,58033752548790364189229103),(712,122602056581167),(713,1008928924962914351),(724,8965991421517195616390),(725,481935193277063238),(726,307042076882487431396084695084),(729,8302034753247350628509),(731,138554371817676),(732,130307833036972),(741,139104597278901),(758,1089987120783999126),(759,508960090381475872),(760,12550717587),(761,105562780344367),(764,8634026599280028418074),(769,9150688575525389566132),(770,1117027414004367540),(771,648579924294361103),(776,623991297203883063285142380576),(779,121509860958346),(780,7084207325725359611937),(781,76473708765685620539818156),(791,8633580679687484071950),(792,797195961876471822),(793,70730425237371955458736175),(798,15772401839),(801,14351864145614343323654),(802,563012083009683516),(803,1139544311153205436),(804,1139544860439240892),(805,15089887040847405711394),(806,3350797),(807,3350805),(808,76473524235168649265250443),(809,14499591248083033849922),(810,927794855726546974),(812,122059884773465),(813,95665095450656),(814,3186987),(815,3350827),(816,3350833),(817,1008919579114192929),(818,105564995961004),(819,360331405865377809),(820,3350845),(821,80273610948675),(823,224308426063974),(824,107212048482320),(825,3187015),(826,14942313105852063088706),(827,15052993570294320398402),(828,16643842078),(829,133055471313042),(830,80273610948638),(831,557140121030885110659537911822),(832,297135835857880420980431011864),(833,8670974130622171545768),(834,1035908187906162790),(835,409872651033993247),(838,9298172441827256565916),(839,7158183480143924772998),(840,1058448728514674830),(841,15772426447),(843,1040456872140914830),(845,80273610948720),(846,702641815480746012),(847,1116972981198831736),(848,8670969628123867521163),(849,125903880405126),(850,15705358563),(852,1008911882129981473),(854,16040878255),(855,139104597278893),(867,1139534414541709485),(872,684627416971264024),(884,121502142447642),(889,136355885244595),(890,9150657044280013168838),(894,8707655931444491026493),(896,9150449837458353037343),(898,66498483964537087903039633),(901,76473265967241366862971018),(903,1089998668675989575),(906,66496823744058005826723980),(907,136354878455872),(915,8634085146071963271248),(923,16644882522),(925,837749804301860922),(927,864771402066083904),(928,508960090381090833),(929,133605830647955),(930,927821796849270862),(932,1040455770481967239),(933,1013431975439179921),(935,1117019163975827610),(936,1139547610627408053),(938,1026919683100868776),(943,1135006073687965820),(944,106664238964874),(947,123708346933398),(948,436899197002965021),(950,1117024110972551265),(952,1058448728716075162),(953,70729761154594100558389279),(954,8670969627573977489550),(957,73446855664506345747865631),(970,1139514622124294256),(983,842259452384034928),(992,1026942225236975816),(996,864770296446795790),(1006,4787193422950786419182440184782988),(1011,102262097829915),(1019,123158188458017),(1022,1035933474257379361),(1039,927847086018650154),(1053,1982567),(1056,1053903891630514235),(1058,864786795631353905),(1059,508960089509019718),(1060,1026942225639678146),(1061,122060287844487),(1062,216198623455862801),(1063,7564079388915934544008),(1065,292766414593564689),(1066,1117015863091658841),(1067,783720353071489158),(1068,1094503917571096746),(1069,62126769307665),(1070,3948013104425213583391),(1071,8191286724913870004366),(1072,6862751798705728790559),(1073,1026940025743884441),(1074,436897547735801887),(1079,1071975472530317447),(1080,999914579822764167),(1081,76471716269585346923151494),(1082,8412670175645416308881),(1084,114905475383328),(1085,133603280773290),(1086,62126769430560),(1087,85769423954013),(1088,1013431975908999321),(1091,92919940644966),(1092,481917598943272974),(1093,123158188392481),(1094,8633513125693006331918),(1097,127007553347786),(1098,508942495175229478),(1099,65289410557456870878118033),(1100,127008761307271),(1101,122059818082454),(1103,35737282281502),(1104,139104596893867),(1105,68723839295520),(1107,127558852821167),(1108,1139547611231568050),(1109,133054799724679),(1110,1135013220513423484),(1111,1134987379708313724),(1112,1008886590141939808),(1114,8634004047191662665759),(1115,95667175825457),(1116,9335079445721964413122),(1118,1071983716719780010),(1120,14899863727),(1121,15503990959),(1122,16980418780),(1125,127005539819670),(1127,14315123807345938333762),(1129,127558852591791),(1130,1040453574210240662),(1131,1949921),(1133,16309330098),(1137,508942496047554577),(1138,14899765398),(1140,4612194984014522097711),(1141,136355683762240),(1142,1139547611231699122),(1143,1094504467595583658),(1144,16309305491),(1145,1139547611231748312),(1146,127005338452110),(1148,8486340029205837258813),(1149,554634920701159418916931903535),(1150,133055806841033),(1151,130857387450534),(1152,932325396946477102),(1156,115462613680263),(1158,16711983329),(1159,589327166737071193744689201294),(1160,138553498763357),(1163,127007485812883),(1165,73148498453712226352488480),(1166,6494024117452704669832),(1167,563012083009732650),(1169,563013732679901276),(1170,7969930299079226892424),(1171,508966138030710801),(1172,12550840474),(1173,138553498247198),(1174,3948013091778883608607),(1175,481917598876090382),(1176,873801144060690566),(1177,125909115338785),(1178,562985691509030944),(1179,1053944579265749130),(1181,97311141625888),(1182,12684107808),(1183,11878801440),(1184,14899937475),(1185,123159127916625),(1186,1071985919098314891),(1188,35738087587869),(1189,8929264576999940276363),(1190,508963937866752047),(1193,1117027414004408500),(1198,1035911484024561697),(1199,133605831123122),(1200,123708951306390),(1201,563012083009585200),(1202,126455515504774),(1203,127007486197902),(1204,8412670174545703395522),(1205,7084252354570109820987),(1206,8412715218238961189014),(1207,1035937327380496551),(1209,122059885191318),(1210,1026944424662892738),(1211,7084401006900703273116),(1212,8302034751048126152861),(1213,9187505493132019597506),(1214,136352328163480),(1215,7084387452663326171179),(1216,8781677113610308010119),(1218,122608431923247),(1219,544997684567400496),(1220,1121530463070650568),(1221,563012083009781840),(1222,1035925782508257414),(1223,8633923006042299809964),(1226,133603213492374),(1227,1013431976446238880),(1228,544997684231667760),(1230,133603213525146),(1231,508966138500620335),(1234,1117025763998843087),(1235,864741160529649691),(1236,1139547611231781084),(1238,4612194984015730270287),(1241,136905573990569),(1242,8154384215269987958920),(1244,121502545149984),(1245,133605831098555),(1247,1040453573807358087),(1248,1071983718934585510),(1250,1121520017173266582),(1252,1053958323832209555),(1254,563012083009732682),(1256,414381198463688735),(1257,564568668182777957857818312857),(1259,123617277192009961460531234),(1260,1117025764200210639),(1262,127007687565462),(1264,626471110756047178741516460226),(1265,1139547610359202005),(1267,134156727894203),(1270,508966138500882511),(1272,15772401871),(1273,436892599530430478),(1275,9187491979575096328262),(1276,102815746965565),(1279,508942496047685664),(1281,563003285842886688),(1282,74961665957367710313808022),(1283,68723839246368),(1284,8412728729037172129949),(1290,1103450635766685788),(1293,15503966415),(1294,563003284097818649),(1295,1053937981860438159),(1297,1089998118316605641),(1298,1139544861848600780),(1299,4169450602749730758703),(1304,122060287918215),(1305,564568668182813988854263464093),(1308,1067476821644869837),(1309,626472924144776597936163848386),(1311,35738087759904),(1312,9187577553475574964424),(1314,414381199000559647),(1316,1089973375546343570),(1317,122105197422654854925770786),(1318,1026942225639629000),(1320,133605831155925),(1321,481935193277063182),(1322,111606604980306),(1326,15772475614),(1327,563003285842837578),(1329,136905506963637),(1330,15234949258),(1331,133055404171465),(1333,563003285842821152),(1334,9298276039463033012434),(1335,136355147202666),(1339,563016481593065532),(1341,127008492896391),(1342,360331405865246737),(1343,360331405596811281),(1344,67103352927869812387471434),(1346,106114483200145),(1348,4612167953620597465117),(1349,125898443841568),(1350,136904298954960),(1351,127008090243279),(1352,123616834470152191827386402),(1353,16644882661),(1355,508950193568473105),(1358,1013431975707648145),(1360,684626315714240545),(1368,53330676514847),(1369,8191327261708763971719),(1370,122059884716167),(1371,1121521666105114818),(1373,133605562712211),(1378,436899747295928349),(1379,1058449279075868826),(1380,4611978784841914384401),(1382,9335079443521531822237),(1386,1089993170111594694),(1388,1121527164602958025),(1389,1094503917571219669),(1390,508960090113040416),(1392,1094504467595583690),(1393,139104530219221),(1394,122060287819929),(1396,139104530219189),(1398,1139516821147566234),(1399,1135043461982617789),(1400,1040453574210011271),(1403,1058449279075721355),(1404,1071983720074649671),(1405,977334450822586399),(1406,127008492945543),(1412,8560329705974868410569),(1413,1139539913106481325),(1414,1090000867967975594),(1415,1135044011537080521),(1417,102815478497427),(1418,102816485187738),(1419,4612194978517702271008),(1421,1139539913106366621),(1422,1139531665762648237),(1425,139102986313901),(1427,103366643761299),(1430,481935743771074586),(1431,564568668182813984455814021277),(1432,936862535503716487),(1433,1071971074416189575),(1435,8486502188486216564879),(1437,4612194960923368357905),(1438,71938244391981243870298246),(1440,117111881121927),(1441,1008859097451601967),(1442,127008761307302),(1446,999917878626623689),(1447,15369625702),(1448,1071984270166843558),(1452,1040453574210429078),(1453,508942495175229454),(1457,1071985919098724522),(1458,116561924391024),(1459,113259361722383),(1460,508963937799503889),(1461,11946811527),(1463,4612194984015327404091),(1466,927847080649941007),(1471,98967590600734),(1473,98967590600794),(1480,9335169527061367193780),(1481,864790096045736000),(1482,1135043461848514738),(1483,864749957629435968),(1485,102816283992218),(1486,8966189605742276296870),(1489,130853629149353),(1492,130307833036971),(1493,71937949244090909535092874),(1495,1139539913509036205),(1496,96218677321870),(1499,136905439699145),(1503,15503966383),(1506,1117019716348928168),(1508,73450730043775005798588550),(1509,1121521666105172172),(1513,76170960639740240353263642),(1515,846779545893945483),(1516,122060287369351),(1518,1139547611231781052),(1524,8781690634856295686279),(1525,6494042137350181625991),(1526,8412728724089973784721),(1530,1071985366658310313),(1532,599232500440079157037668876488),(1533,1908953),(1534,138544975421470),(1535,1094503917571219657),(1538,1139514620849135674),(1539,130857387704489),(1541,1071953480082833547),(1542,941344690761965702),(1544,136902151077918),(1545,129208119345182),(1548,508966136890007569),(1551,292766414727798813),(1552,9298276008122253246514),(1554,1135030261869674529),(1555,9298276039463032750258),(1556,8929061897423448850567),(1559,71939831077705953421156518),(1561,601696894136758918143689146432),(1568,9150657044280012767398),(1575,15101190319),(1576,9298230999068712468650),(1577,74961887183134171456864304),(1586,1022419931495760042),(1587,136354878570574),(1588,1135043461848514747),(1590,8412728729038312980637),(1591,6936818041613878378638),(1592,139101979648157),(1593,124806650757288),(1594,1026923531391565992),(1595,1026919682631073959),(1598,1135035762783518832),(1599,1116978477884440669),(1603,4612194984015663161404),(1604,4612194984015327404061),(1606,8412557564211637756058),(1612,1049400840886288401),(1613,68917073752772812697968785),(1616,1053944574902657067),(1621,508963937799495697),(1622,113256207958097),(1623,9298230999068712509610),(1625,133606165790750),(1626,127001244287006),(1627,292766964282286097),(1628,16711966892),(1629,35737282273297),(1630,1139513522210095258),(1631,810742502202212376),(1633,4169428074853908602897),(1634,846779546028318867),(1635,1026919682631098536),(1637,105559156457504),(1639,927840490828922958),(1642,486447588594638895),(1645,123155504037921),(1646,616563056637867653262143127709),(1647,1053965470992777249),(1648,1008905284121591904),(1652,1035926881885814886),(1653,3947868970543292342289),(1654,9298028294199628144764),(1655,62126769537071),(1658,35738154688537),(1659,8486340029205837258784),(1670,4169446081556575019022),(1671,1067480120246526125),(1674,9335124487214856773802),(1675,1013428677307007121),(1676,564568668182813981154997411985),(1677,1053939631262097546),(1679,68917073730263064254103705),(1682,1139547611231649980),(1683,4612194960923368480800),(1684,3984978655114472939567),(1686,7969714102104837218440),(1687,8744783633163631526082),(1689,616563056637872157411526312093),(1692,508932599234945041),(1694,1071985917487882413),(1695,16980476085),(1696,8781438402490165370912),(1699,626472924218586081233351319709),(1700,995357646566055968),(1701,878307482668359705),(1704,472934588944343054),(1706,65591900352349801517555852),(1714,4612194984014522097681),(1726,113256207884318),(1729,1026923530921648278),(1730,49482385711136),(1733,851242456342454304),(1734,15369650290),(1735,1008859097451585568),(1741,73148720008358026915692682),(1743,1134986277444886544),(1745,1134992875521056829),(1748,85769423413275),(1751,79169199661088),(1752,3948040130970779901981),(1754,136355683876942),(1755,1008911876090093600),(1756,927784408554266656),(1757,846779545692635274),(1759,927843781712404495),(1760,1139544312159625389),(1761,123158187950113),(1766,4612231017210392879133),(1768,851283145185796126),(1772,16644882462),(1773,98967590600816),(1774,33853022344527157685223464),(1778,128658296430698),(1786,83569393803297),(1789,1135035762783133774),(1790,1134992876326101017),(1791,85772108431393),(1792,85772108308513),(1794,7084031653450363699214),(1797,702645112270495777),(1801,648571678561140766),(1802,8633940961610292527118),(1804,122608029384762),(1805,1004401684494221390),(1812,136354878406714),(1816,16644980966),(1819,9298212957725321977899),(1826,9298276039463905222831),(1827,16643940464),(1828,15435980912),(1829,16242229360),(1830,133056343687246),(1832,138553901154425)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2576109 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10742288a550e45 0xb4e01284d5092a 0x17ac30689890e65 0xe8445c87351246) (w 0x1cbc395872d05a6 0x1c7c39485c30b7e 0xfcc4b442d389aa 0x9416984210846)) (q (w 0xb4e38f87290272 0x376425b835b057d 0x1c620f9c5bf03e6 0x5dc14b871b04ea) (w 0x1cb420380250042 0xd6c16941f383e6 0x1f045474275896e 0x259c211843d1092))) (q (q (w 0x9d46ec85c3074e 0x7cc012871f0e52 0x13541f141f3804e 0x282437788b90e6a) (w 0x32cc38d87290e3e 0xd84176815a84eb 0x1bbc010871b065e 0x1c7c45c87351412)) (q (w 0x373438d42bf8e52 0x1ccc39a86ef0042 0xb4c13a873085a7 0x1c7c45c8a09057e) (w 0x9d601084d50e52 0x56c15fc4c91a2d 0x1caa0b8c15902e2 0x9d60f982751076)))) (q (q (q (w 0x2502169cc530f59 0x7c43cf430189fe 0x1eaa0f8c3650df2 0x23e448d435b86ca) (w 0x7ac41d8e4b0f52 0x16646cd85c107b6 0xe3629684eb09de 0x13541c681f106b5)) (q (w 0x5641b58ccb09de 0xeec1d183a10a3e 0x13fc1808ad51172 0x9140e6827117ba) (w 0x2c8c27382390482 0x1e7c21882d283e3 0x472169c7ad0d66 0x17430b42cd859a))) (q (q (w 0xdae2b888b886b7 0x1e7a1c6c5f51365 0x10121ccc6ff063e 0x181451243b980ba) (w 0x1c321e2c38f0722 0x30621e4c72f02be 0x11ac4e243cd8862 0xc4416a8b270d5e)) (q (w 0x13fc1a1863b047e 0x20bc0478a52879f 0x36d430587330ff2 0xebc2e284c1032a) (w 0x28c43208495082a 0x254c1e28519084e 0x72c27f83cf0de6 0xc4458586af0d8e))))) (q (q (q (q (w 0xf161a1863b047e 0x25b4088848b01a5 0x139c23086c7039a 0xd0c59383150622) (w 0x13fc1e284ef047e 0x34c28a811081a7 0x73411f8b2708c2 0xf1427f84e70686)) (q (w 0x446235811081a7 0x187c0e683c5069e 0x34c5c88637189e 0x13fc50d83430396) (w 0xd3c16e8110869f 0x34c5c886370c3e 0xf141a181cd0396 0xf6c6cd40d389fe))) (q (q (w 0x29742d882190a5a 0x4461a186c709fe 0x14c4bd81f1042d 0xd0c36381cd0026) (w 0x33141088315026a 0x13fc5c886410b92 0xf1427783430396 0x17220f8c0d30222)) (q (w 0xc5402c864118de 0x7c4122823f1b76 0xf14277811101a6 0x288a069c4ff0686) (w 0x182c181411192ea 0x22e20f8c9410f9e 0x13fc06981f10222 0x34e1e286c7039a)))) (q (q (q (w 0x1334173823f0e15 0x34c320887b00be 0x1062069c4ff0686 0x21bc449842300ba) (w 0x85e1de87ac83e3 0x91e123823d10f5 0x2f2216ec2cf0b95 0xd3e7188315804a)) (q (w 0x7f218ac0090629 0x7f6692838d0582 0xb0615c80cd1195 0x12621dec5290e85) (w 0xf1601284590966 0x2e721e7c4f10c8d 0x12dc38b43d58b7a 0xf54012802b093a))) (q (q (w 0x143a1edc02d005e 0x12fc38b43e382de 0x12841f187f707cb 0x1e8c012802b093a) (w 0xb401783d507b6 0x1acc44584ec805b 0xf6c3d1802d012e 0xac012849d0942)) (q (w 0x40439f402b805e 0x2714097402d8056 0x117c59b84070e2e 0xb4012802b0e7e) (w 0x117c016849907ca 0xb6012802b0e7e 0x1704017c0250c81 0x12dc2c787b0825f)))))) (q (q (q (q (q (w 0x34ba1edc5a10f52 0x261c3d88a8d038e 0x1eb42f98127082e 0x101c3d4879d0f4e) (w 0x4bc0f583db0b42 0x71c1d08126838f 0x101c09781eb07b6 0x7ac49387ac824f)) (q (w 0x49c3d186b3025e 0x215c02e859b0b42 0x16fc097802b013e 0x49c049802c824f) (w 0x49e0e081fc805b 0x1eb436281690e5d 0x2b6c5ff839a825f 0x7f601087f6838f))) (q (q (w 0xf6e01085010b25 0x1cca1f1c021134d 0x2bc21f2c6eb02ca 0x1c2818a6509f2) (w 0x30a21f5c89903d2 0x12dc1f743ed8012 0x100e08188aa87ef 0x1bf2209c50313e1)) (q (w 0x10561b2836104e2 0x21d403b8b3107ea 0x8b4545800b156e 0x40c5a081770826) (w 0xbac201850307de 0x34003840705c2 0x108a03bcdaf049e 0xea44878037016a)))) (q (q (q (w 0x9b428183ef0206 0xfdc2e3809d03c6 0x2d616c8788806f 0x1de01b807703d5) (w 0x1e9c2df802b1301 0x136c03687b28057 0x298c1f184cf09aa 0x1dfc3d0802b0d4a)) (q (w 0x7ac1ed883b02ee 0x1e8c3d38407006e 0x841f587a907ee 0x1dc081890908a2) (w 0xac17681fc8057 0x40c484402b87ee 0x1e9c0af870680db 0x147c28d84b504ea))) (q (q (w 0x13fc17281590e96 0x1de0bc815b0972 0x9d6010815b01fe 0x56c0bc819105c9) (w 0x57c34e41918042 0x13fc261415f8e7e 0x156c1018c408753 0x147468f851a87b7)) (q (w 0xfae017819487c7 0xfd62138a8d1285 0xfde36182870f55 0x147a126c24d0735) (w 0x2d341b34403896e 0x10860128a1a882f 0x1cfa215cb3b0d4d 0x10f6457869b1a4e))))) (q (q (q (q (w 0x9361d38b4f0499 0x932222cb170f41 0x9360128a8f08b2 0xd1e1a3834b0029) (w 0x10321a5c21d11e9 0x97e03e825f0e1e 0x21ea03fc03b00fd 0x2a5c41a4447868a)) (q (w 0x1fa436487f907ae 0x23c434f809b0122 0x112e39986a5105e 0x20e2135c18b04d5) (w 0x21743fc444b8896 0x1ccc3cb87e908a2 0x112c153809d10e2 0x112e4178839004a))) (q (q (w 0xa340a5c14b0d91 0x99c5d882710eaa 0xb1c39987b11036 0x1ccc27b87b084cf) (w 0x18ec2a78c2088e7 0x11cc3648043136a 0x25f41c983c50736 0x8ac11d823f047a)) (q (w 0xa8441a8267126e 0x78c0818b6b132a 0x9440d87d3000e 0xd843d8423d8042) (w 0x326c364423f8042 0x1c040b4807907ca 0x843d8881b0fa6 0xf32133c0250e66)))) (q (q (q (w 0x9ac31d86c90b42 0x20243f4883509de 0x1f4c017876d0b8e 0x1c4418c80251036) (w 0x1ec4190883d063e 0x112c11e402f8042 0xbe11f85d3005e 0xd6211ec2c71195)) (q (w 0x10e41d5423f86aa 0xeae1208c6486ab 0x31fa0c9c19313a5 0x262c2b186150c46) (w 0x168c64486290bd6 0xeac18843cd865e 0xeae2e281e504d2 0x34f414683d10b19))) (q (q (w 0x1f43d381fb18ea 0x44c3cf82690d22 0x79415a879d0b8a 0x44e010821f0f5a) (w 0x3340a389450e7d 0x44c46587710756 0x3362e28021043e 0x9a40108d3d053d)) (q (w 0x2442e28ba303ca 0x97a089c8f500ba 0x51e2188b690ac6 0x40401081130e7d) (w 0x7940a041139196 0x44c110879d04bf 0x51a089cb6b0042 0x80c61943e584e2))))))) (q (q (q (q (q (q (w 0x794010826917d2 0x91447744398b8a 0x10e40ff813f1726 0x1e9c1948529055a) (w 0x10e608981e50042 0x44c3d382c70ea9 0xf943cf444b8042 0x1acc16a80d713ba)) (q (w 0x72c14682bd0f5a 0x8408988f50896 0xaf6066843903f6 0x4fc15585511491) (w 0x1e9c0fd82bd0442 0x44c06681e50042 0xbac47540cd8872 0x9a416382150eaa))) (q (q (w 0x1e9c0898439019a 0x843b185c503ca 0x1e7c5cb840e819b 0x15ec1ce80cd0f56) (w 0x1f45a280210ec6 0x1d8c066852f03ca 0xb8462041138042 0x301c089826d027e)) (q (w 0x14bc2e281e50f4e 0x44e0108763019a 0x2443cf854b0d65 0x1eb4080873f0136) (w 0x14bc3a4857b073a 0x44c47a807d019a 0x1e7a15ec0210ec6 0x1eb4359854b168a)))) (q (q (q (w 0x232c1638b93051a 0x9a41a6807d057a 0x15ec1ce811311ea 0x1d8c2e281e50a5e) (w 0xa5a089c021019a 0x27404d873f019a 0xaf601087630226 0x8ec48f86370f65)) (q (w 0x148c61781a30bba 0xc45f482a71196 0x9a460582070e7e 0x1d8c2e281e50f4e) (w 0x1eb408980cd0f56 0x32643d640318042 0xe742a541a38d66 0x1d8c13881a311a6))) (q (q (w 0x1acc15e879f0f5a 0xa9c11541a38042 0x302c018873f0396 0x3342e281a304d2) (w 0x1d8c0f2811300de 0xa7a018c021057a 0x9b447a823903f6 0x1d8c2e281e50062)) (q (w 0x18c4b340318042 0xe9c041879e8347 0x840ff88d30e36 0x17140f2807d04da) (w 0x68c243879e83ff 0x7fc5c982ad0282 0x1f447a826d0472 0x7943ce86b30062))))) (q (q (q (q (w 0x44c01087630b8a 0x1e842c3879e8063 0x23d4103806312ce 0x3343d58a650122) (w 0x7941ed85231196 0x2e4c08982ad05c2 0x1d8c2e2828d0522 0x5020d1c0310042)) (q (w 0x302c1a4873f0572 0x44c01881a304d2 0x1e743b181e50b8a 0x2dd470240318042) (w 0x109c012896702ee 0x15401880210176 0x2dd43e4405580c6 0x154010803112ce))) (q (q (w 0x89c1148a1f00c6 0x8040e2824f040e 0x78410183290f56 0x1eb202ac0310042) (w 0x1dfc0bb83d7152e 0x174c2a08021034a 0x1acc3d080310102 0x1c6c0f083290f56)) (q (w 0x109c52940818042 0x5dc02c80530176 0x15040d2877f133a 0x8438d85d30062) (w 0x44e2e18b5080a7 0x1cfc04080530f41 0x44c081810116ea 0xca43d58055130a)))) (q (q (q (w 0x78401882030402 0x1a4c36d40538042 0x20630686ea80ab 0x27620d1c6e3096e) (w 0x1b6c0d184b70ba6 0x7fc210819483ff 0x15602a86db0346 0x68a040c0810dc5)) (q (w 0x199a0ffc4ff14ba 0x56c43e42278862 0xf5c11386a7153a 0x182c0ca42278dae) (w 0x1b9411386dc8453 0x2efc01086e70da6 0x1b644ba805503fe 0x1a9a02ac4ff0dc2))) (q (q (w 0x1540d141ff84d6 0x68e1d381f080ab 0x7c6093836b11e5 0x5640ad80db0a35) (w 0x15427f86d90dc2 0x1b5c45186ec844f 0x65430786e3044e 0x229c67586d28457)) (q (w 0xa1c36785d10ac6 0x1b9429786d70dce 0x1a9c28c8b1b084e 0x1b64370826b09de) (w 0xbac1708cbf09fe 0x2524366423980aa 0x1bac113822b0472 0x1b5c307860b0dc6)))))) (q (q (q (q (q (w 0x7fa113c6d5032a 0x1b64370815b02d2 0x7fe36786d709fe 0x230c369827d06ca) (w 0x1b5a115c6e70dae 0x8e637381ff10fa 0xb42040c22b0101 0x2fb421542398472)) (q (w 0xfc40938a8d0dda 0x1b9c02a86d90dc2 0x7fc11386d50dae 0x8e401380810456) (w 0x101c0bb4081844e 0x20427f81ff804e 0x191452e86e4844f 0x8ae26a86e709fe))) (q (q (w 0x8ac11cc83b0dc5 0x8e2115c2270dda 0xcbc366822701b6 0x1b6437086ed0456) (w 0x8e2113c6d709fe 0x22e427f84eb0222 0x7fc11386e10db2 0x2ea2088c08109fe)) (q (w 0x111c31d8a390b16 0xecc5f68197068a 0x1b643708641056e 0x15428d85190102) (w 0x1b420ffc4ff0222 0x297457b884b0646 0x28e42dc84490c7a 0x2fb40cb83450c76)))) (q (q (q (w 0x146436c86e108ce 0x13fc08880550a36 0x1baa113c08101a6 0x1b8451d822b8c16) (w 0x7fc0ca81110db2 0x8e611383950722 0x8e452e89e31c61 0x7fc02a84ff044e)) (q (w 0x116452e841683ff 0x1b64370844117da 0x13fc08880550a32 0x1b8c1e58caa844f) (w 0x20c31e8a5d0da6 0xa1e27f81768473 0x1b3c11382390d4d 0x146414384270dce))) (q (q (w 0x20402a84ff0222 0x9ac1e686cc844f 0x1b5c37386d90dc2 0x146421381ff0dda) (w 0x1b9402a84ff0222 0x30643534239844e 0x89c37285a30472 0x109c37686d70dce)) (q (w 0x4440ff84ff0a32 0xd2c0f5422780aa 0xcbc368836304fa 0x2fb405886cd04a2) (w 0x1b946b286a704d6 0x20ec3718afd14ba 0x146c2138159044e 0x1b5c36c86e10a32))))) (q (q (q (q (w 0x1bb427f86e70102 0x15602a811103fe 0x152040c5c30345 0xf540ca40b18042) (w 0x135c26c88ce8223 0x7fe6fa86de8347 0xbdc54282f1197d 0x8e65ca8194844f)) (q (w 0x652143c4ff0805 0x12dc1b342bd8bd2 0xdf41c482f189fe 0xc8e454819485ef) (w 0x652194cc270329 0x257c0ca432f8bca 0x1a7c03083368693 0x79c48b8503074e))) (q (q (w 0xd2e0bb883a83cf 0x79e0f38827080e 0xd364ce88f51c61 0x17c434f43678136) (w 0xd34718809d03ca 0x79a1b3c367133a 0x23d20f3c3670a06 0x24ec19a436780b2)) (q (w 0x99c3d88e450632 0x38c4010865110f6 0x99e40d813306ce 0x2dac34f8101069d) (w 0x1cca19ace31056e 0x17c434f80950296 0x794018826904e2 0xcd42e2824f11ea)))) (q (q (q (w 0x2b1a0a5c1e704ce 0x14bc0fd8c750482 0x17c434f81dd16d6 0x17144ce81e504d2) (w 0x52c0f3881b066a 0x9c40a3883484cf 0xbf20a3c0910d92 0x51c134433581fe)) (q (w 0x1fa44ce834d03ca 0x1714133814b03ce 0x87c0a3c14b0e9e 0x254048869e8297) (w 0x6ac12d8be8843f 0x51c718821d04ca 0x52e0a5852f0fa6 0x51c10e82a70355))) (q (q (w 0x2a4037814b0fa6 0x2a613085f080df 0x1bc364821f028e 0x52e18a819480df) (w 0x27434f80a903cd 0x1ea2037c06f0136 0x3042054c5930062 0x336c075822702ce)) (q (w 0x22f20f3c5051c02 0x228c3c9421f8c7e 0x1aac0b286a6844f 0x5ec0b486ce84b7) (w 0xc84149417b84b6 0x1c7c04787b684b7 0x996156819484c3 0x652133c5fd0329)))))))) (q (q (q (q (q (q (q (w 0x14a40ca42938bce 0xc562e9852e855b 0x11821a6c5e10329 0x17d40ca434f8ba6) (w 0xdae22c819486cf 0x6521e5c45d0329 0xadc0ca43cd88be 0xae615c8194856f)) (q (w 0x254a1eac5d311d5 0x26ec0ca43e58ba6 0x108653681948807 0x652215c9a90329) (w 0x174c56a4439932a 0x112e57181948893 0x288a22ccae10329 0x174c587445d8ba6))) (q (q (w 0x11862e988fc88bf 0x299a239cabb0329 0x29440ca447b8ba6 0x12062e98bb688fb) (w 0x652243c5d31491 0x174c1b64125824a 0x12262e9860286db 0x652245c8ed0329)) (q (w 0x279c0ca448d98d2 0x124e43d8194891f 0x186a256cbdd0329 0x15d40ca44b18ba6) (w 0x130e2e98b0c8983 0x652265cd250329 0x298c0ca44e195d2 0x13b642c819489cf)))) (q (q (q (w 0x2692278c5d31c61 0x174c72644f58ba6 0x13e62e98db489ef 0x6521f8c3f10329) (w 0xecc0ca451591e2 0xa3e2e9828e8767 0x22aa294c5d30bd9 0x174c12e452d8ba6)) (q (w 0x14be2b6819484bb 0x652298c6510329 0x9c0ca454b8e86 0x153e2bb8194804f) (w 0x65202fc05f0329 0x37040ca45518b52 0x13962e984e48ab7 0x6521c3c5d3070d))) (q (q (w 0x174c5fc455f933a 0xc2e18581948adb 0x6520e8c1d10329 0x13340ca457591e6) (w 0x5de0bb8194899b 0x6521ffc3ff0329 0x6640ca40398072 0x33e06781948333)) (q (w 0x19ea196c5d30659 0xb9c0ca45778ba6 0x15e62e9894a85cf 0x652153c2a70329) (w 0x174c235458791b6 0xa6e14d819488d7 0x652019c0330329 0x7040ca41f383e6))))) (q (q (q (q (w 0xc4e18981948383 0x6520cfc19f0329 0xe340ca421b8436 0x960128194871b) (w 0x65214bc2970329 0x1dec0ca4247848e 0xf3e1e781948b17 0x652223c4470329)) (q (w 0x71c0ca43bd877a 0xbe0178194838f 0x6521f6c5d307d9 0x49c0ca424d849a) (w 0xf161e28194824f 0x652160c2c10329 0xb40ca458d93c2 0x36e2e980da805b))) (q (q (w 0x8a2029c0530329 0x7c40ca42298ba6 0x7c62788024832b 0x1eaa2a6c54d0f25) (w 0x1e8438d877f125a 0xa4414680108b1f 0x31c09d81528523 0x5fe0bf81fe818f)) (q (w 0x7fe10383d10985 0xd5a08ac1150171 0x7ec06043578482 0x13fc22f8b2e8b2f) (w 0x16660c58d1888bf 0x20022cfc4a10a1d 0x18643df45a78ffa 0x2822d4c00d0026)))) (q (q (q (w 0x13bc0fe40a1802e 0x20da2dac02102b6 0x164c01845bb9406 0x172e1ad863a8b27) (w 0x174e0d3896b0f65 0x20522ebc8a7101d 0x16f405245db84fa 0x1e3404788891022)) (q (w 0x182c289848f0fbe 0xe5c29f85391036 0x24342ed853d0a76 0x14ec29c88a703d6) (w 0x7340e48b7f1726 0x243454945db839e 0x291439445db8bb6 0x14fc31a84d50fde))) (q (q (w 0x3634228878d0a7a 0xfb608183ec8bbb 0x17ba2efc5db1265 0x2d3c17687df0b6a) (w 0x1ffc305860f1036 0x177426a88150bb6 0x183c2eb45b5918a 0x205467781ea8baf)) (q (w 0x2e4c2da875f0642 0x1e340e681cf0392 0x14ec29c85d68bbb 0x1a8c01b80a48baf) (w 0x229c15c82211526 0x17042eb858718a2 0xe5c0e685390bba 0xde2da853d0a76)))))) (q (q (q (q (q (w 0x176c3ff8c870fdd 0x16d43af8321102a 0x7340e781c91726 0xde01b88110f1a) (w 0x73c0e4887d1725 0x7ac2ef8815039a 0x2942eb848e814b 0x8401b853f0a72)) (q (w 0x29630c88b0806f 0x2a320e4c88b0126 0x4e40408dd903e6 0xdc1be84850a06) (w 0x4e4040872b0c1e 0xdc242850306fa 0x73e2818518839b 0x66c0f9c02109bd))) (q (q (w 0x11b40e7844102f6 0x3fc010871b039a 0xb5c2bc41cd890a 0x1cac040844f0126) (w 0xe541b585030c1e 0xfbc33e81cd0722 0x73e1be848501a2 0x21d40f585c70561)) (q (w 0x1c6c397819b04fa 0xb54245419b806e 0x137a158c08b0d4a 0x66c07f81cd0fee) (w 0x140c1be8021039e 0x34424283ef0cfa 0x21d420e419b8922 0x23ec3d141cd8126)))) (q (q (q (w 0x22c4058803100a 0x11bc2368989144a 0x10ec21f85bf03d6 0x217c213844110ea) (w 0xdf420e8967084a 0xdc1f785030042 0xaec69388ae839f 0x5dc34f873b0626)) (q (w 0x1a140b2860f0c1a 0x1d8420c81c30da2 0x24c48081bf0e7e 0x3441be8407039e) (w 0x12141f785030042 0x9a20e1c03701fe 0x6ac0df8761053e 0xdf42e3809b098a))) (q (q (w 0x12141f7802101a2 0x29ac1588e368137 0x9543d187a1005a 0x109c09c87f710fa) (w 0x1f407f83ef0042 0xdc281840702ee 0x1acc67587aa805b 0x5ec43e41cf8efe)) (q (w 0xb420d85bf039e 0x7ac07f8021108a 0xb6281840702ee 0xb43d68aa106c9) (w 0x840f585f301fe 0x44c2b185d0805b 0x9540e98ca1053f 0x204276842704ae))))) (q (q (q (q (w 0x215c03e8177005a 0x7ac2f9848507de 0x70c01084070136 0x1124281837d0336) (w 0x1ea2016c4850a06 0x841b287ad053e 0x183c0f5825703a6 0xdac03e8503066e)) (q (w 0x13c212bc427005a 0xdf412b80811312 0x11bc1b58391090a 0xb92040c503005a) (w 0x20212bc159029e 0x1440f582570be6 0x140c010833700b2 0x11b4238819b0386))) (q (q (w 0x26c04f402d805a 0x70c24283ef005a 0x5ec1b2402d8336 0x14601085f301fe) (w 0x82c02cc34b0efd 0x1acc3d487ab1a72 0x16fc0f580510f5a 0xb44b3842510be)) (q (w 0x66c01084070386 0xd2c0e7402d8a06 0x1ac2028c0210f52 0x1b041a586bb0d0e) (w 0x17cc0288cbb0103 0x171c2e185bf03d6 0xf440108451080e 0xf44203808080a3)))) (q (q (q (w 0x20628184511976 0x1ea43d0868700b1 0x8422884070102 0x2c202cc3d10a06) (w 0x206445817b03da 0x15042bc89c10499 0x16420c82d70137 0xb4028842306fa)) (q (w 0x140c0cd848507de 0x18c16b826e80b3 0xfbc028837d167a 0x1640f580d1090a) (w 0x1660cd8503005a 0x6ac39f8d41013d 0x20402c805d098a 0x84068837d00a2))) (q (q (w 0x12141f785030336 0x2402028c02d01fe 0x21f415d40598412 0x1cfc59e808183d6) (w 0x12141f7837d0042 0x171c040409f81a2 0x1b440b28059013e 0x66c01080d10e7e)) (q (w 0x14407f848507de 0x122c2db841480b3 0x11ec23589888103 0xb8417580110102) (w 0x20601b85c30d4a 0x13469f847b0471 0x199405d820105fa 0x1dfa026c97d0b72))))))) (q (q (q (q (q (q (w 0x114404087a10d0e 0x1fda040c3170042 0x2040ac809f8a3e 0x170c20886a5009a) (w 0xfbc28180210b8e 0xf841ee809307a2 0x36da026c06100ae 0x1fdc23789890116)) (q (w 0x21d421f809b03d6 0x134211826f0882 0x66c01080d106fa 0x3fc24283ef0a06) (w 0x14404982d505ae 0x18c01b802d00b2 0x732016c02d00b2 0x60c19c404d806e))) (q (q (w 0x15e45b836280a3 0x1dfa016c4910059 0x1e6202cc5d3034e 0x1c6a030c7fb0d0e) (w 0x206397806390fa 0x9a04dc0371465 0xdc13540b1869e 0x3461ca80b08177)) (q (w 0x218a0cdc0370735 0xdc09c41a7806e 0x70e01b89748273 0x29020e6c0370665) (w 0xdc00a41cf806e 0x4601b8010802b 0x2ada005c0370015 0xdc51d41ed806e)))) (q (q (q (w 0x8e601b88488413 0x2602126c0371599 0xdc34b4257806e 0xa7e01b875484d7) (w 0x2f2a158c03717d9 0xdc52642d7806e 0xcce01b8c748627 0x337219bc0371919)) (q (w 0xdc6994339806e 0xe5e01b8c9a8697 0x331a1cdc0371b05 0xdc25a4411806e) (w 0x19e01b80668833 0x31b220dc0370a6d 0xdc504443f806e 0xcae01b832a889f))) (q (q (w 0xea2232c03708c9 0xdc09f43a9806e 0x11b601b8874827f 0x31da238c0370a11) (w 0xdc1ff447b806e 0xbbe01b82ee87ff 0x8920cfc037033d 0xdc0e34225806e)) (q (w 0x119e01b8466838f 0xf8a1a3c037068d 0xdc2c643e3806e 0x65601b8194896b) (w 0x14c206dc03701b5 0xdc0c944c5806e 0xa4601b82908327 0x166222fc03708bd))))) (q (q (q (q (w 0xdc05044df806e 0x2861ee82d6806f 0x2bb43cd89f906c5 0xdcc26987b885af) (w 0x1e0416b811f06ea 0xb5e12a82071112 0xdcc16b89cd0fa9 0x1a1c3dc42d786ee)) (q (w 0xdde1ba83730e3a 0xc3e547802d061d 0xdcc1b884570e39 0xdd41b9868687bb) (w 0xdcc1b8845689a7 0xdcc52f45098f6a 0x134c38e453186ea 0x14de25b830e89a7))) (q (q (w 0x27da29cc8470f69 0x14ee1b98371004e 0x14ea298c5310f79 0x49c3ea453b880e) (w 0x143c28684a109b6 0x14ec3de842d02fe 0x843cd82ed004e 0x5dc20387cb0f72)) (q (w 0x5da0bfc3eb0c7e 0x5f40cc453b89fe 0x5f63dc837506e6 0x2443e1820d11e9) (w 0x115c35a860d0eca 0x19ac38e831911c6 0x5f40818101019e 0xdcc1b8802502ee)))) (q (q (q (w 0x1f2c010879b06de 0xfaa0bec17f0fa2 0x1e020bfc4390aa6 0x5f63dc817d09a6) (w 0xdd60be860f0f85 0x224a1bbc3770f01 0x11ea22bc30f0472 0x24a437d87d506a6)) (q (w 0x137426d868f03c2 0x142c0078b13122e 0x277429684a10aee 0x5b40be836f061e) (w 0x1ef4010879b0e3a 0xf743da87b906ea 0x24c1e1436f86ee 0xf841c3842505c6))) (q (q (w 0x5f418783a70a06 0x19ac11183750b7a 0x14c43ea81030202 0xf743da8377049e) (w 0x1f2a049c7b906de 0xb8c2b18427129a 0xe9c28185130cd6 0x93c010879b0202)) (q (w 0xc541ba88990b86 0xb5a171c17d0126 0x1e6c38e816d04fa 0x1f43e587bd0042) (w 0xb8c1ba87c704d6 0x24e38e85090126 0x44a135c5390f95 0x9ac0f2830f0c42)))))) (q (q (q (q (q (w 0xdcc1b8860b0fa2 0x24c3b287bd02fa 0x12bc0e6409386ea 0x14042e183a7061e) (w 0x12dc30587d08227 0x5f41ee87b5061e 0x7361ba87650126 0x5f430788c30f85)) (q (w 0x1042049c1cd0126 0x4420bec2e105d6 0x9452e411183d2 0x4d62a58134839b) (w 0x2a6012860f0151 0x3ce04980f301e9 0x297207ac2b11519 0x2ea066c0cd130a))) (q (q (w 0xbac00541e989fe 0x77c532843884d7 0x9ae135800b091a 0x14bc1768cf50da1) (w 0x4cc098867d0e7e 0xcf41a0826b0042 0x4cc24984470632 0xb5e1468bea84d7)) (q (w 0x52a171c2b10a31 0xdbe1e6849f0742 0x1c6a071c45b01c5 0x5ec36b86b302c6) (w 0x1c7c6a586d882f7 0xdce00b85a886e3 0x1b2a0c0c1810e81 0x59c0b1880b0176)))) (q (q (q (w 0x58e3eb87351bfa 0x23940cd81c716b1 0xeb408841c7804a 0x143c26e8cac8223) (w 0x14540d543758a16 0x2d8c2d7845907be 0x94472844b038e 0x71e08885bd055a)) (q (w 0x1fc4406843306b1 0x2b7441143778126 0x6c371800506ee 0x2e6c10889310232) (w 0x1f1467483370836 0x24c58a88010e9a 0x4a43c7870905d6 0x1ff409681230256))) (q (q (w 0x8439587f11002 0x6e08f84f109fe 0x1bd219bc5bf1a29 0x8046964377874e) (w 0x22a100c4b9030e 0x113a1c3c8cb05da 0x18bc3f243ad898e 0x21fc705850a8787)) (q (w 0xf3425c849887bb 0xeb41f143df81f2 0xf2c23a8292875b 0xae400b851d0272) (w 0x13bc45188368797 0x843d681650796 0x1cbc20381770f26 0x146c27481388797))))) (q (q (q (q (w 0x5c1e583e18a3e 0xb9e17386408797 0x14740e684270785 0x20c15d80270296) (w 0xf2c3f280bb0d8a 0x1cbc3fa800f002e 0xeb41f043cb8dce 0xf2e1ef83ca875b)) (q (w 0x228c41b84ef0381 0xbac1738ddb0f26 0x6343d6815905c2 0x2efc05641c18796) (w 0x1eb40ac81c10ad6 0x6361e5818b031a 0xc6419085510f25 0x843d680170012))) (q (q (w 0x63627f818c8383 0xf2e01083610f59 0x1eb21d6c1870759 0x542113c021044e) (w 0x3840c381750682 0x117c1a541518262 0x5c07282fd096e 0x62c14e86c481cb)) (q (w 0x36c0a886e701ca 0xaec2f8898d03c2 0xad400181eb09fe 0x5c0048625044e) (w 0x843d6818d001e 0x24098887281cb 0xbf20a8c00f002e 0x35c1558bf5138a)))) (q (q (q (w 0x15ac465863d0b8a 0xaec27f80210f5a 0x5440c68e49001e 0x5c05d80e5106e) (w 0x132472340bb89fe 0x13fc05d81870a36 0x634072883709de 0x4bc00b83968177)) (q (w 0x1cbc05d81650dce 0x2ee27f80210f5a 0x13fc23284eb0a39 0x54625b8e4681cb) (w 0x2ec6d486e90fe9 0xaec24c84510e5e 0xb8c0c6c4ff001e 0x13fc00b815104a2))) (q (q (w 0x65c0c6851a844f 0x13fc01080bb02a2 0x109c53f4151844e 0xe7423385190fca) (w 0x12e43b38527031a 0xaec11386c502a2 0x1cbc007801709fe 0x54401283df02a3)) (q (w 0x52e080814a831b 0xb9c113c54d06c1 0x37fc01087ad004a 0x2ee0a880bb031a) (w 0x1cbc0108ab10f59 0x20aa0a8c0bb100a 0xa6c0e687e506d2 0x6362a0872f0fea))))))))) (q (q (q (q (q (q (q (q (w 0x1eb441b81c11b45 0x6340f541c18042 0x1e4c01283870116 0x201400b80090aa2) (w 0xc6407b82b90176 0x4d20c6c2ed02a2 0x664001896502fe 0x5440c6854d1626)) (q (w 0x84007800901ee 0x1fd419185ba826b 0x843d6816d0572 0xf3405d88050e5e) (w 0x54601284730942 0x28141d981c11561 0x941e6810102a2 0x1cbc01087ad0572))) (q (q (w 0x4d609a80bb100a 0x1592002c0930009 0x24c33a41518126 0x70604988ce831b) (w 0x194a14dc0930ced 0x24c321429d8126 0xad604982c48557 0x21a0ebc09303ad)) (q (w 0x24c2d640878126 0x676049819c858b 0x1a02171c09306b1 0x24c10942e78126) (w 0x68e04981a28427 0x1eb2049c093047d 0xcec386887f158a 0x26e4265423f868a)))) (q (q (q (w 0x8fe5018837047e 0x33a135c26b0abd 0x25ba19dc103127a 0xb6c24e898d03be) (w 0xadc3d681650676 0x9439780210006 0x1a6c2b4805e83bf 0x842398afd0f5a)) (q (w 0xb2c17e4345804a 0xadc16d805f110e 0x15042a7869b0042 0x12e425b80bb015a) (w 0x1b9c1a281df0697 0x61c63e43458696 0x943e68195132e 0x15543ca8328830f))) (q (q (w 0xb7c16d805f110e 0xe8c0cd8187056e 0x12743e68541039a 0x941a5849906d6) (w 0x2ee05d869b068a 0x2ec1d7889b0a31 0x941a5849d004e 0x2ec203853a8177)) (q (w 0x941a5849d0066 0x201423f87ac8177 0x6562038176830f 0xadc46a4345804a) (w 0x12741a283af004a 0xbb40564345804a 0xd141d181df0dce 0x12740198025093a))))) (q (q (q (q (w 0x153c0564033804a 0x1fd401984a1047e 0x8405d8187100a 0x1c343d7819883bf) (w 0x2ec0c3880506ea 0x77c01984a10042 0x1b9a019c025032a 0x40c07f80cf0ad2)) (q (w 0xce01087ad0066 0x164a05dca6b106d 0x140423341878042 0x36e27f80da832b) (w 0x219428684d905c5 0x8fe21b86b083bf 0x1e4c38688530d89 0x3ac45643458f5a))) (q (q (w 0x5b461286ed0f66 0x3ae405873502ce 0x1d405b829505dd 0x5b436587b30086) (w 0x5644058c2502d6 0x12e44cb42958e6a 0xe4c0cd829505df 0xf140ac87d7115e)) (q (w 0xa5601281630dda 0x3840ab82f5068d 0x1dd4352842085eb 0x1d417a802713ba) (w 0x5ac0b686cb0f66 0x12e425f880b184a 0xf344b984990336 0x1cd40ac87d7052a)))) (q (q (q (w 0x940b186ed078a 0x5b401087b2852b 0x126425c82f59016 0x58c3768735079a) (w 0x4447284347804a 0x5ac36580970196 0x12e425f880b107a 0x1f41a388af17b2)) (q (w 0x940b186ed052a 0xbbc37640cb8e6a 0xbd40ac84ff02c6 0x33b461241118e6a) (w 0x13fc20c8192852b 0x4440ac87d7052a 0x3ae27f80ea852b 0x145c0b684df1015))) (q (q (w 0x69c39a82950f66 0x44407581630dda 0xd3c24b42958fae 0x13a41e383bb1a5a) (w 0x202c2d98193089e 0x5a40b587130f66 0x69c14a86cb02ba 0x44407581630dda)) (q (w 0x1cd40ac87d70196 0x2742e382568197 0x1a941a68a7a813b 0x32420740eb804a) (w 0x5766a885d08223 0x8ec352854f0aa1 0xba4194875f0432 0x1bb413582ed05be)))))) (q (q (q (q (q (w 0xadc3eb816504ea 0x1e620b1c0210f66 0x844be80ff02fe 0x5ae3cc848d0d4a) (w 0x1f5c1d5821d04bd 0x10e20c9c6a5056e 0xb2c3af81f50676 0x1ecc0b581930436)) (q (w 0x5ae3cc848d0042 0xab4414860d1079 0x5ae3cc816b091a 0x843d9887d106d) (w 0x24f4188419383d6 0xb84175875f0422 0x1ecc15b82ff02d6 0x1cd20b5c1930042))) (q (q (w 0x9a20b1c16b02c6 0x1b9a0b5c5c1195e 0x5b40b28805072e 0x1cbc3e683c9025e) (w 0x135c6ee412f8f5a 0x142c11981ef09b2 0xd841db82c306ca 0x59c08581090a1e)) (q (w 0x843d684ab0e5e 0x15d41c6852a8213 0x64e4bf87aa8217 0x5b639a816d0f65) (w 0x50a0f7c2ed00f1 0x14944b3414398e6 0x15ec0f5837b168a 0x2fec4a0423b86f2)))) (q (q (q (w 0xde447f855d0c7e 0x95c0e9825884af 0x7ac103823b04c2 0x6bc0d583790af6) (w 0x1a1430780388477 0x2b7445840398476 0x1f4c17885a90942 0x1a6c010860d1282)) (q (w 0xdf41c485c70e8a 0x18fc11d86850356 0x9f4130825484af 0x16fc34d80210e7e) (w 0xe412b81eb045a 0xe61f581ab040e 0x6ae11d86850c1e 0xe2430682f10fa5))) (q (q (w 0x6aa116c68506fa 0x5060a08b6b002e 0x6ae26a863b1255 0x13fc39285030ca9) (w 0x90412281aa8477 0xd440fd8b7e8357 0x7ec1678b7e84af 0x24ac26a82570c72)) (q (w 0x1c9439184dd0dde 0x6ae27f823b0356 0x82618a8ad90411 0x156211dc0210e35) (w 0x2dfc10a88a1062a 0x87c0f282eb05c2 0x183c305872b0e66 0x1cbc13e81eb0c7e))))) (q (q (q (q (w 0x6ac0f9823b004a 0x88416381408357 0x14320f9c21f03ca 0x13fc39281ab17fa) (w 0x140c27f87251afa 0x79423b823c8357 0x87419981408443 0x8ee10f81e50422)) (q (w 0x18dc10f834312ed 0x113401088a1083e 0x5cc498425783ca 0x95c3f58a1d1c32) (w 0x232c176861d0db6 0x229c11084771c36 0xc540ee8ad90a22 0x13e43ed87b70c7e))) (q (q (w 0x9427b818703ca 0x5aa0b9c4ff0a06 0x8843418baf042a 0x5ae0f285030a22) (w 0x18ec35c80290301 0x166c1ad8241051a 0x85422688f5043e 0x79428187db0c7e)) (q (w 0x5ac65c84ff030e 0x9427b84f902e6 0x16420b5c5030fca 0x1f6c0b581eb1b72) (w 0x8220b5c4ff0a06 0x9431f8b1b18e2 0xbac16e8dda82e7 0x39241ee883702e6)))) (q (q (q (w 0x9430587cd106a 0x4142858a0309aa 0x1a20c0c16b15ba 0xec05780ab0502) (w 0x7043268673073e 0x103421981df07b2 0x10bc041876913e6 0x94307816b0356)) (q (w 0x129427f80210152 0x27b201dc1810952 0xa14141856f058a 0xa7426d868b06ca) (w 0x129452984330a1a 0x173a034c42d0952 0x1742055c5ab058a 0xe7c05581b10ade))) (q (q (w 0x68c14e86730d16 0x12a425284db09b2 0x2ae034808d085a 0x3120d8c42d0a1a) (w 0x115415180c581ba 0xb8c04982ab0c96 0x6c28684d90346 0xa0c13681e50e9a)) (q (w 0x7ac0d88271050a 0x1f40478089011a 0x183c31f842d00d2 0x9b200dc4a90c16) (w 0x7ac41181e5127e 0xe7c206807d011e 0x37625481a30ce6 0xc5410a81f30285))))))) (q (q (q (q (q (q (w 0x234c2bd821f0406 0x83a0a1c0250c7e 0x9cc12c8a4b147e 0xd94138814303d6) (w 0xe7401183d11046 0x234206840b14a6 0x183c31f80dd0002 0x5ac01080a90036)) (q (w 0x63427f80250356 0x12a426c81a30cba 0x6c3a98181094a 0x5ac01080a90302) (w 0x143427f80250356 0x86418387928003 0x1a0c2d8859b040e 0x20ac41b82eb05c2))) (q (q (w 0x17641e8819d106a 0x133c59684d10baa 0x4283860b0c7e 0x12a401080a90036) (w 0x6ac0b58181094a 0x8e27f8503004a 0x83c1b282590511 0x18b206ec1b70366)) (q (w 0x275c0de8363046a 0xf40834143940e 0x193c50380df0286 0x103c1eb80dc807b) (w 0xb0c083801f003a 0xd941b082330662 0x3cc002808d007a 0x4b409581290246)))) (q (q (q (w 0x2a400d803b0046 0x13fc01281ab0042 0x12a4252818d0a0e 0xb8c33486610cbe) (w 0x6040b580010852 0x2a40c0801b0ea6 0x940b581ab0042 0x12a4162400189fe)) (q (w 0x2b742868a27094a 0x9042e54005885a 0x85410f88f50986 0x15fc2d8800503d6) (w 0x95a002c22f0c4a 0x2b640e588a70c3a 0x2be42e8401b8c7e 0x7ac047827d081a))) (q (q (w 0x18fc00283150036 0x182c3fc87bb0356 0x430787f1030e 0x10b427f8503004a) (w 0xb845c1400582d6 0x43fc82eb000a 0x43fa80250c16 0x1fc46c28186800b)) (q (w 0x427f80250c1e 0x8ec430401d83d6 0x7449f84ff030e 0x1fc40c381ab038a) (w 0x1fec27f80250c1e 0x2e0a002c001000a 0x1fe400282e105d6 0x6012860b0002))))) (q (q (q (q (w 0x14cc0b589ed1bb9 0x6d40dc83830a6a 0x41c283810376 0x136c2f786e68003) (w 0x5ac6a48172800b 0xbac1708cbf0db2 0x7617680010dce 0x10b400e87690d99)) (q (w 0x1b740b581ab0dce 0x1bb200ec2ed0002 0xbb436e801d000a 0x1b8a002c00102d6) (w 0x9400282ed0c1e 0x32b420640058002 0x140f8401d911a 0x122431b8110803f))) (q (q (w 0x87c18c8321042a 0x2eac49f836100fa 0x1e5c24d800f073a 0x5ac31f8529090e) (w 0xa7c68781e5030e 0x3fc11e82e91196 0x13fc012860b0232 0x8c03780668047)) (q (w 0x7c0f2823d0c16 0x46400280250c7e 0x355200fc0ff09fe 0x367c0c18073051a) (w 0x135408c86af1222 0x5423d84868047 0xb7c1f280230736 0x143c2858427085e)))) (q (q (q (w 0x3fc174801f0942 0x140b584ff004a 0x401280050456 0x85418a801a8003) (w 0xb844518ce11016 0x2004404821f05d6 0x1e8c3df860f0c16 0x13fc00080250042)) (q (w 0x1e2401087a3127e 0xed2002c4ff0002 0x2d0c27f80010042 0x843d1800503d6) (w 0x7aa002c4ff0002 0x14175823b1686 0x182c40480210f46 0x13fc012860f1002))) (q (q (w 0x843d183650002 0x1e8c49f84ff0002 0x627f80010042 0x40fe860b0341) (w 0xb32002c4ff004a 0x9200dc0fd0086 0x840f7801f8c16 0x1cca011c00109fe)) (q (w 0x79c00f86eb02ce 0x1400084ff0fee 0xc0c18040018046 0x118422740058716) (w 0x3f4022401f804e 0x452e4023897a 0x2fc1fe80b6804b 0x7ec120800a8077)))))) (q (q (q (q (q (w 0x249201ec0c102a6 0x1cc0cd800b074a 0x2e2022c00d00ea 0x564000804317b2) (w 0x19c28f888a80cf 0x27c01081590002 0x19e01081590002 0x840ac8001013d)) (q (w 0x113c0a4802280df 0x112011c00d0a42 0x10c00d811d01d2 0x1bc07e80231116) (w 0x8e010815900ce 0x4011851f02f1 0xf2011c02102b2 0x2400382a70276))) (q (q (w 0x2e404a80c10532 0x222c0bc807502b2 0x455a828f01a2 0x10c05c80970012) (w 0x340d3807502b2 0x12e4010888b02f2 0x7a40bd40238046 0x8c3fb803d82b6)) (q (w 0x146a011c00d0042 0x222c17284b9089e 0x840ac800102f6 0x11601183c7001a) (w 0x1fdc033c1e902b5 0x3401080450086 0x34010803c8087 0x9bc0fd813e808b)))) (q (q (q (w 0x2c4559406f84da 0x3a409c851b089e 0x8c00680090002 0x11425c80fd023a) (w 0x146a04ac04302b2 0xb3408e809501da 0x402280fd0972 0x116021800902b2)) (q (w 0x16741a68311018d 0x32c4b18cdf065a 0x28c421380070c76 0x9c41fd83fd109e) (w 0x7ec0058241027e 0xe4c0cd803b0036 0x474074812f17b2 0x5e43fb804301fa))) (q (q (w 0x222c0008023001a 0x34402281590042 0x41c98a310336 0x474074846d0012) (w 0x1fdc021815901fa 0x84022888b02f2 0x53a005c023001a 0x1c0ac813b022e)) (q (w 0xff411c81790012 0x1143fb800b034e 0x6e0108023001a 0x1e4306854f0b4d) (w 0x6c3fb800b097e 0x26fa00dc021008a 0x183400d85a70aee 0x12fc03c80fd0012))))) (q (q (q (q (w 0x8402287f70016 0x5b440540098002 0x54c07383568017 0x146a00dc06b00a2) (w 0xbea00fc3e1003e 0x4c0f4402382b2 0x1522021c2750077 0xac40e1822504a2)) (q (w 0x2401081590002 0x12e44a040458886 0x84000804506e2 0x3032021c04304ea) (w 0x240ac8d2d0402 0x5a439f40458972 0x7a00cc67d0032 0x6400984b902b2))) (q (q (w 0x5ec1728009008a 0x10e01080430002 0xfe41fe8715069d 0xd440084051872a) (w 0x3541a7409586a6 0x9466f405180a2 0x198c213839d0b56 0xeec00483af1b86)) (q (w 0x127a04bc0430042 0xa44605409f8002 0x7ac11e85c503ca 0x2941eb85a319aa) (w 0x240e683cd19be 0x840058dc31116 0x4097860d0b4e 0x843fb84bf00f2)))) (q (q (q (w 0x18ec17480948153 0x1441e680a50152 0x5e40048159013e 0x69c1fd84b30472) (w 0x1aa407f80210fee 0x10c3fb80970cc6 0x457240518042 0x1fdc04b837300a2)) (q (w 0xf12021c0210086 0xc3c2d3860f01fe 0xdcc21d846d034e 0x10c01087f71116) (w 0x6400983ac80a3 0x11040bd82e5008a 0x84000804300a2 0xb424a40438012))) (q (q (w 0x222a028c9610742 0x564000817b1102 0x402840978042 0x8e021802280a3) (w 0x1e2054c3cd0931 0x8c058c5a70c1a 0x8405840b78042 0x19a058c0b70972)) (q (w 0x25c05887f706e2 0xf2033c0430042 0x2c63fb809786e2 0x2c4c48a15025d) (w 0x8dc66f8049049a 0x5e43fb81590d42 0x2de26a83731116 0x2dc05280f90151)))))))) (q (q (q (q (q (q (w 0x12fc0048001004e 0x840ac82870fee 0x120412684e48153 0x1fdc25f837302f2) (w 0x2a40108159050e 0xdc07f825c816f 0x2dc032838f0092 0x5e400480010152)) (q (w 0xa1c3fb84bf1116 0x1c12032c02102b2 0x149c24c819b01aa 0x2a600080f901c2) (w 0x564143860f0b4d 0x2de02180670042 0x91407480b30335 0x6c00881570566))) (q (q (w 0x2f4023804906ae 0x2940e4806b046e 0x222c0bc87f702b2 0xdbc05440b386e6) (w 0x6a05fc00101f2 0xf0406080b90146 0x1ac07f849d075e 0xbcc05f80a50166)) (q (w 0x403280b7024e 0xdcc44581790012 0x10c14387f7097e 0x196033802102b2) (w 0xd5c05e88cb014d 0x35406b814d0596 0x240ac80010932 0x3e400780650086)))) (q (q (q (w 0x1e2033c02101c2 0x19c25f80a78c16 0x1d41f98457004e 0x84227824d0336) (w 0x40328527002e 0x2ce25e889680cf 0x168466a82c103d5 0x337c1f483d7080a)) (q (w 0x198c6e1800f077a 0x245c35480790c16 0x2a40a784b9097e 0x2cc0cd806700ea) (w 0x5c021802102b2 0x4032852701f2 0x12c696400f81c2 0x222c25c82010ece))) (q (q (w 0x240108159001e 0x8407c807701f2 0xbb401080a6801f 0xc3c01180270097) (w 0x8c025406780ca 0x90416580108097 0x28c05c80bd008e 0x10c0ac814f03b2)) (q (w 0x2400780a500d6 0x84011888b02f2 0x222466f407780ce 0x17402d81eb09da) (w 0x2e4138829100fa 0x10c0ac810d0182 0x29403580650d52 0x12c4458009001e))))) (q (q (q (q (w 0x8c0bc807701ce 0x11c2cb404b8042 0x9241dc80bc814f 0x29c04a801106ae) (w 0x12c24e83a30336 0x44a0804302b2 0x3c052806b00ca 0x39c033888b0012)) (q (w 0x8c0bc807701d2 0x9143ee404b8042 0x11c02480110336 0xa2c05180b9017a) (w 0x1dc07380e90096 0x222c052806b00ce 0x44a0802302f2 0x10c004802102b2))) (q (q (w 0x28c08a4023801e 0x5e40ac828b02ae 0x182c01340499116 0x10c024831308ae) (w 0x1e41b984bd00ca 0x3c052806b097e 0x12e444581790012 0x2a024c0210046)) (q (w 0x5e426a824d14ee 0x34a466f400b86e6 0xd7400d85a10b5e 0x1aa40ac800b080a) (w 0x2e445817900d6 0x13b41ae863119bd 0x198c0f5800b004e 0x17402d80910146)))) (q (q (q (w 0x194021807d0392 0x12f40cd8dc30d52 0x12fc03c83730966 0x5e4004800f014a) (w 0x8401184b91116 0x2e2005c0490632 0x294035800b0236 0x8c25c81791116)) (q (w 0x240108159001e 0x2e01080b10086 0x3e073833d0299 0x8c4052813317ad) (w 0x240ac80730682 0x222c0bc87f70016 0xba4008401b8042 0x1fdc0bc8133001e))) (q (q (w 0x6c0ac800b0042 0x11c0fd832a8023 0x384007814f002a 0x44052813101f2) (w 0x1fdc005800902b2 0x841b9888b02f2 0xabc071400f8036 0x225c023819b002a)) (q (w 0xdc09880f901c2 0x1ac03a80a5034e 0x222c1b9801b001e 0x840ac87f702f2) (w 0x147a005c00b0012 0x25040ac85270562 0x57a007c4b90002 0x2504007867d09be)))))) (q (q (q (q (w 0x12e400480210002 0x11428f400f8016 0x12e400782e50032 0x2401081590002) (w 0x2c01080970016 0x2c082803c8013 0x3e01080090026 0x9d4005803b0011)) (q (w 0x12e400f851e8023 0x15400882e50002 0x24009800b001e 0x10aa004c02102b2) (w 0x61403d400b8b5e 0x4627d86c2801f 0x7aa00cc21103d5 0x2fd417e40038006))) (q (q (w 0x7e45187fa8037 0x1ba011cc071789 0x18f201bc1e5047a 0x182c3cb403b8002) (w 0x11649f80708087 0x11e01b814511e9 0x8e011803b0629 0x8c0f5887d1c8d)) (q (w 0x391c686882e8047 0x7ac27c808f0c16 0x10c01185bd0b8a 0x202427d86c88047) (w 0x26402340438942 0xc54021865b0b86 0x182c723830f09ea 0xd5418a40478046)))) (q (q (q (w 0xc3c1d384f50606 0x8c02380010c16 0x1dca011c3d50012 0x6a023c805039a) (w 0xda40f585c5047a 0x3c441b81c71056 0x215437381091406 0x1fd43c980230a82)) (q (w 0x6ba00dc835100a 0xdc1ed80eb0122 0x7ac2e281e51196 0x3fc0e6882b06d2) (w 0x1f942a080470036 0x8c09a87f50f26 0x15041b484088037 0x1fd400d81cd1056))) (q (w 0x6e01187e50f26 0x7ac01bc001177d 0x19ba024c87d008f 0xd8418d83651522) (w 0x12400d404b8a82 0x1261bb830e8037 0x6c02dc0011435 0x37)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,223),(1,12550275118),(2,15101091960),(4,33),(5,9335174026811630264434),(7,8634085146068741914671),(8,70727473618714073590595616),(10,98967590600851),(12,102815948431406),(13,74961924076662450043486239),(14,8634004021350924599310),(15,1134956588483174432),(16,193),(17,9150625497639459643423),(18,1925351),(19,14832746610),(20,1135020362305347662),(21,16711803015),(22,14161666199),(23,614088990132286541976218066976),(24,15502671918),(25,12550291568),(26,113257214238735),(27,1892527),(28,770195809891303538),(29,1925295),(30,1013416581672402977),(33,74961665934812322741493792),(34,589330187723265486582587072544),(35,1892398),(36,1117023564975587535),(37,4685533758511519632771081499328544),(38,64080706301457851414093963),(40,123709555335369),(41,8523188488507096973376),(42,123707944271896),(43,783705504362233888),(44,1135012671697158205),(45,1892559),(47,103366643507314),(48,9297996750855529381919),(49,864753254016483358),(52,1338198536491371080083545055883666964586110990),(54,14094557319),(55,1071955679106089102),(63,24181431194046605580967943),(64,105556270645278),(67,14942074387581001416719),(69,1117019166324342881),(73,16617317561419300461217300369379508230),(77,68010268680583500262817949),(78,113811198754951),(79,14094483606),(80,9187455945838866030731),(85,89804983590398458986900303567159697836573202915254297),(86,16644882544),(90,9298167921727169372192),(93,9297663469640301019168),(98,24784934882165987991535635),(100,1135035757279961163),(102,129208119984192),(103,846779544417386610),(105,139103321940141),(109,8523409193479026483315),(114,1139534414743093408),(122,9187491979584022790289),(133,76473745605123977239511154),(137,127008694198414),(146,1139547610090528882),(147,1139547609688113266),(154,9865937008),(155,12483526811),(158,9150620974240502358075),(160,801736952416354442),(163,1116995523670524024),(165,126457662824562),(168,20605488386034727095325727131915911240),(170,9150620990737203339296),(174,4169428075403664547854),(176,16711950531),(177,138551015473266),(183,927847082864812096),(184,75263934238194521875161121),(186,11543978096),(187,122058340974670),(189,105563317993505),(190,16711516331),(191,1040456321042923634),(194,1008919572671488015),(196,8744265651027836411951),(199,1117019155787538464),(200,13892812833),(201,8633941019883402027051),(202,8302025743848804311234),(204,102814673191026),(207,76473745587108476802629746),(209,14315123814493904920648),(210,282282671486287045049010348046),(212,873790146729820294),(214,873796743799586950),(222,14905419600110310195234),(223,873791246241448070),(225,123709622419650),(230,15772475506),(231,1121530463070724296),(232,16376160370),(235,255045873156951779398740230154),(244,123708078530705),(245,1425454),(246,136903761952962),(251,1135009366719078432),(252,837722862441324602),(255,1062978712393834539),(258,128103306305670),(262,7158178969948368552070),(265,123315045737123898165157920),(267,58033752566804211332284463),(269,8633923006042031358066),(274,75263934305749616066535569),(275,7084387479604582424608),(276,991347),(278,69521536590523082264887430),(287,6862837375895211745338),(289,435807185773817442327222927495),(291,102815948185714),(293,7084112727589572313120),(294,1139532215182966941),(301,37783175050993310903001119),(302,69521425910033900995919987),(306,12148170866),(307,139104664068210),(309,102815746990194),(314,1277985),(317,3947895998188370518033),(329,134154512908402),(331,128656753188978),(333,1837523629186318408),(341,1751918947952836614),(342,129208120270962),(346,2535598340524258100406781188079688),(347,12550824050),(348,12013690994),(349,10134569072),(350,124258908258418),(351,9187491972433707212945),(356,76170591209447962200899616),(360,15101190190),(361,74961887246228001244315696),(363,6457139642003507781767),(364,9298167872247065698336),(369,15052993577442018426905),(371,36271464338120168576712728),(379,1121522766153629891),(380,4543774792309250267780996622565512),(386,562985691508981786),(389,1139547610090717298),(391,15503917263),(394,15705333875),(401,1139547609016713330),(407,134155586650226),(409,102816351092904),(410,1116998272785121431),(411,1139539912234213546),(412,75263934301253165546471581),(418,7084387479606730293296),(420,124259109585010),(435,139104933027954),(436,282282671486287056044932063263),(437,14295916658),(438,9298280537015010918515),(440,107215269855265),(460,7600923335263932358715),(463,1468229558448218118),(468,1139534413803233425),(470,8302034746099048358041),(471,1035941177416278150),(473,139102516559986),(481,8634004029598067195918),(485,7516684320),(486,14161174642),(487,1139527816330846322),(489,508960089374588960),(490,136352327688256),(499,130307833028746),(502,102266326540403),(503,14497210503),(504,1121522766153687154),(506,1121517267319914577),(507,8633940996796946661425),(511,5132066194291889147383434245005426),(512,360331405596942367),(513,124258908332146),(520,98967590625448),(521,1925327),(522,8707642418994327592992),(523,8486502191785020367054),(526,936862535504150670),(540,102815478497394),(542,623979813626244000692549574688),(543,1013431426757443741),(546,58033051536480717282738208),(548,999917878760751219),(551,1013431425616593053),(558,1040453574210429043),(560,122059818082419),(561,8264843959344669614112),(564,8265069192108703219744),(565,134704335569011),(566,954878033860771985),(568,8781605056019222896775),(572,5111736704880821469142725029224479),(573,98967590600871),(574,124259378307186),(581,1139547610090455154),(582,1135043460707344498),(583,134155586723954),(585,103366643761266),(595,544988886527975456),(598,1139547610761625714),(600,76473708729631534216478835),(602,76473192180276620386910322),(608,1058449279075852402),(610,9334894770645088952434),(613,1139547609687883890),(614,103366643630194),(624,139103388999794),(627,136904365744242),(632,16644882547),(633,1035949969079476321),(635,126457662562382),(638,9187514500330670375112),(649,127558852821199),(660,950361787097858163),(667,136904701649103),(673,34155954793723862473629727),(677,124255217016946),(678,864793393506418749),(680,7158183480144126066802),(685,1139539910891774066),(687,102815746965618),(694,569519521424211857348624973939),(695,13282196222757367775272),(701,127008761233583),(702,58033051509449222906961949),(704,1013430876330262673),(708,131407546204387),(709,37783138157505163483897887),(711,8633941019883402051631),(719,119303521828896),(724,1008913531800797217),(759,508960090381475872),(760,12550717587),(761,105562780344367),(764,8634026599280028418074),(771,648579924294361103),(776,623991297203883063285142380576),(793,70730425237371955458736175),(798,15772401839),(804,1139544860439240892),(805,15089887040847405711394),(812,122059884773465),(813,95665095450656),(824,107212048482320),(825,3187015),(828,16643842078),(831,557140121030885110659537911822),(835,409872651033993247),(838,9298172441827256565916),(845,80273610948720),(847,1116972981198831736),(848,8670969628123867521163),(850,15705358563),(854,16040878255),(907,136354878455872),(915,8634085146071963271248),(923,16644882522),(925,837749804301860922),(927,864771402066083904),(936,1139547610627408053),(944,106664238964874),(948,436899197002965021),(970,1139514622124294256),(996,864770296446795790),(1011,102262097829915),(1019,123158188458017),(1039,927847086018650154),(1056,1053903891630514235),(1062,216198623455862801),(1069,62126769307665),(1070,3948013104425213583391),(1084,114905475383328),(1086,62126769430560),(1092,481917598943272974),(1093,123158188392481),(1098,508942495175229478),(1103,35737282281502),(1105,68723839295520),(1107,127558852821167),(1112,1008886590141939808),(1114,8634004047191662665759),(1115,95667175825457),(1120,14899863727),(1131,1949921),(1140,4612194984014522097711),(1160,138553498763357),(1166,6494024117452704669832),(1173,138553498247198),(1174,3948013091778883608607),(1175,481917598876090382),(1178,562985691509030944),(1183,11878801440),(1184,14899937475),(1185,123159127916625),(1190,508963937866752047),(1198,1035911484024561697),(1200,123708951306390),(1212,8302034751048126152861),(1223,8633923006042299809964),(1228,544997684231667760),(1231,508966138500620335),(1238,4612194984015730270287),(1252,1053958323832209555),(1256,414381198463688735),(1259,123617277192009961460531234),(1265,1139547610359202005),(1270,508966138500882511),(1279,508942496047685664),(1314,414381199000559647),(1321,481935193277063182),(1326,15772475614),(1333,563003285842821152),(1335,136355147202666),(1342,360331405865246737),(1343,360331405596811281),(1344,67103352927869812387471434),(1348,4612167953620597465117),(1350,136904298954960),(1352,123616834470152191827386402),(1355,508950193568473105),(1380,4611978784841914384401),(1390,508960090113040416),(1399,1135043461982617789),(1405,977334450822586399),(1406,127008492945543),(1412,8560329705974868410569),(1419,4612194978517702271008),(1422,1139531665762648237),(1432,936862535503716487),(1433,1071971074416189575),(1437,4612194960923368357905),(1453,508942495175229454),(1458,116561924391024),(1459,113259361722383),(1460,508963937799503889),(1461,11946811527),(1463,4612194984015327404091),(1466,927847080649941007),(1481,864790096045736000),(1503,15503966383),(1513,76170960639740240353263642),(1516,122060287369351),(1533,1908953),(1538,1139514620849135674),(1545,129208119345182),(1551,292766414727798813),(1559,71939831077705953421156518),(1575,15101190319),(1587,136354878570574),(1593,124806650757288),(1616,1053944574902657067),(1621,508963937799495697),(1622,113256207958097),(1626,127001244287006),(1627,292766964282286097),(1630,1139513522210095258),(1633,4169428074853908602897),(1634,846779546028318867),(1639,927840490828922958),(1648,1008905284121591904),(1652,1035926881885814886),(1659,8486340029205837258784),(1677,1053939631262097546),(1683,4612194960923368480800),(1699,626472924218586081233351319709),(1704,472934588944343054),(1714,4612194984014522097681),(1733,851242456342454304),(1735,1008859097451585568),(1752,3948040130970779901981),(1756,927784408554266656),(1759,927843781712404495),(1768,851283145185796126),(1772,16644882462),(1773,98967590600816),(1778,128658296430698),(1789,1135035762783133774),(1794,7084031653450363699214),(1801,648571678561140766),(1802,8633940961610292527118),(1812,136354878406714),(1827,16643940464),(1828,15435980912)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2576109 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x1eaa024c5c30091 0x15040188369039a 0x8c3cf877f0f42 0x21e43d1405d8036) (w 0x69403e81130846 0x12425082ad0f56 0x170c2a0830f074e 0x1e8401180010062)) (q (w 0x2402e801b0efe 0x10a4271850c8037 0x12601d81ea8047 0x7aa02ec0010c81) (w 0x124429440658af6 0x14cc29a89ec80cf 0xeb42c0817a80d7 0x13c2038c00102b2))) (q (q (w 0x128c0a840738036 0x10b456e85ef094e 0x10fc028406b80d6 0x6c7144051889e) (w 0x1d4096873680eb 0x40c27940778036 0x167c5ec40798002 0x994037407b8002)) (q (w 0x2562e081e316d6 0x20d404bc27d0a85 0x25401740998fd2 0x10b403d809903d6) (w 0x1fa441a88270116 0x4f44ff40998002 0x9f466186c903d2 0x1fa441a88270fa6)))) (q (q (q (w 0x7ac31e802e8147 0x404c88090146 0x1f4c2388042805f 0xf9c31d4043906a) (w 0x1b2418c846d1662 0x16fc417827b06c6 0x7ac26a827d0086 0x11441b5809d099e)) (q (w 0x1c03683ef0206 0x1fe43e985050116 0x652003c001106a 0xf3c27783370386) (w 0x213418c813d040e 0x3ba021c1eb196e 0xecc06c829304ce 0x1a7c15c83cd0202))) (q (q (w 0x7a459986a1026e 0x10c36483a90882 0x7ac13e87d30b7e 0xbc0038809189e) (w 0x1c42021c001106a 0x394364831f0316 0x20bc25a827b06c6 0x313c0f5827d0086)) (q (w 0x1f4c01780071012 0x1cc00d883d106a 0x252003c07500ee 0x2004279842d00f6) (w 0x7ac2e0800111ae 0x18340568c67031e 0x1e432c8adc805f 0x307c38481e91002))))) (q (q (q (q (w 0x217422882bd0542 0x2a5c36080010f8a 0x319c53787f107ae 0xbc352860d015a) (w 0x1cc03a80070036 0x1e404e865a805f 0x10e00080ad09e6 0x2004627865b0159)) (q (w 0x1c00d860d0086 0x1c5c00d8155005e 0x1ba003c0090036 0x6e2e282e103ca) (w 0x1ae41eb840b00fa 0x216c45b83f70d76 0x1c9c45a800706ca 0x1fd2017c943004a))) (q (q (w 0xc5445340438176 0x1d842168cce80db 0x19c04884990576 0x79418a857b0036) (w 0x44a082e10c7a 0x1534126863a8037 0x16c41b080738632 0x15c432d80759bb6)) (q (w 0x24b203bc0070ae6 0x20ac1eb86870bb2 0x351a03cc7e50f26 0x1f41cc82f9048a) (w 0x1f8c105825506c6 0x10b413e8785199e 0x1dc0f58571084e 0x15cc00d8afd040a)))) (q (q (q (w 0x250401782e105da 0x1dc03c8001000e 0x32b4170801b03d6 0x1c4a08573005e) (w 0x30bc6a340778002 0x18f40f28463127e 0x33843c485710b8a 0xb8432d80010ae6)) (q (w 0x1dc00088051282 0x18840034077800e 0x1d403c407780ee 0x7ac43e8075995a) (w 0xbac4a0845d0036 0x1b200dc001000e 0x201432d80010c7a 0x188c300802f0036))) (q (q (w 0x1d200dc00700ee 0x1c17087cd05d6 0xdc0f58d8f10fa 0x6e003801b0976) (w 0x24424c87610089 0xc54037856100ce 0x25042e2863d03ca 0x29741e140458002)) (q (w 0x19e000808f10fa 0x19e033894d0fe9 0x19e033894d0fc9 0x11241ce84011b71) (w 0x19c2b186230bfe 0xb8402281eb0002 0x9542d781fe808b 0x7b4007840b04fa)))))) (q (q (q (q (q (w 0x1efc3ed8805030a 0x11401b81eb15f6 0x115415280c4801f 0xa6c04982ab1522) (w 0x143405584d90346 0x1a42528089011a 0x6c00740458952 0x1e4a007c02f000e)) (q (w 0x6e216883704b6 0x1e14017c8a30fd5 0x6e656801b00cf 0x1e1c034ca6b0f31) (w 0x11417686ec80db 0x228c40e875d0a1e 0x7c09685410c26 0x6c033806d0086))) (q (q (w 0x3e003800f016a 0x20aa00dc1f90f09 0x7ac0f683690016 0x15040138bbf024e) (w 0x43f2836703a2 0x132c6c581ea8087 0x10c0008027177e 0x132a033ccad0036)) (q (w 0x1bdc602850d09aa 0x1fd2036c7870ed2 0x19c036887d0086 0xbac01b81eb1b1e) (w 0x10e2c58836806f 0x6c021842d005d 0x1d74025402f995a 0x1a402188a3103a)))) (q (q (q (w 0xbc0fb80070c26 0x1c0078037016a 0xbe307878e801f 0x12401bc87d1c91) (w 0xebc4f184488087 0x128402282e70762 0x274426b84d915ba 0x20343a6842d07ae)) (q (w 0x184c3078e491bca 0x379423c8001025a 0x13dc003802f0c1e 0xdc0f5402f87da) (w 0xbe0078043005e 0x3c017860f0fe1 0x10e58b8798805f 0x1e4c6df827d02b9))) (q (q (w 0x1e3c00d8049008b 0x2c0f681268037 0x21f43e688370017 0x9c01d81eb0b16) (w 0xbc00780070036 0xee175819e8037 0x1e143c980270086 0x2a02021c6a509ce)) (q (w 0x1284000806108a2 0x12e064883715ba 0x12c26d85ef1081 0x10c35284e70076) (w 0xa45b7404b804e 0xec3f187e50fd6 0x1a9427380270096 0x1c007801b0086))))) (q (q (q (q (w 0x25c024401b805e 0x1fc465687d90fea 0x9c01d801e8053 0xa435284e70f0e) (w 0x3c017801b000e 0x9c00582d88037 0x1efc3c480070c1e 0x7e00d800f1002)) (q (w 0xb62014c60f1001 0xa427380270076 0x6c3c4801f0d4a 0x2c22007c00f000e) (w 0x354200dc0010976 0x7e655827f010a 0xbe00088c103d5 0x1262021c0010929))) (q (q (w 0x44bc404b8002 0x19e000844880c3 0x1182034c00108b9 0x404d406d8002) (w 0x1d600084f280df 0x19fa03bc00104b9 0x42b640798002 0x216000817680f7)) (q (w 0x105a044c0010449 0x4085408b8002 0x2360ed81ea8003 0x7aa048c1e303d5) (w 0x93c2e44093843a 0x25e13181ea812b 0x272204cc6ad03d5 0x2dac0f5409b849e)))) (q (q (q (w 0x28e66281ea813b 0x263a052c14103d5 0x93c68d40a7849e 0x2ae127821a8153) (w 0x7aa058c14703d5 0x8340f540b3898a 0x15e1278056816b 0x2a05bc2d703d5)) (q (w 0x349c39a400b804e 0x62c04440b98e5e 0x56419c80708177 0x2f60fa847a80e3) (w 0x843ce807104e9 0xc640c484ac817f 0xad428540c193fe 0x1cbc0608720818b))) (q (q (w 0x17ba060c71b0e4a 0x32453e40c79256 0x32639a87eb0d96 0x32e01080071bb1) (w 0x32a068c0210325 0x183c3d440d580b6 0xba06cc02101af 0x278a06cc0d9006e)) (q (w 0xa842c740dd88fa 0x364352802f0916 0x37e01080d50826 0x94c04382790379) (w 0x163a043c1d7125e 0x1e843bf8a450186 0xc9c19280870042 0x1ecc2d184db0c5a))))))) (q (q (q (q (q (q (w 0xa5c39f804f01be 0x1eac06887a30f42 0x1cf43d287ad0f52 0x35401580210efe) (w 0x30e20980d9005e 0x284287804d047d 0xb400084a10906 0x1e0c352830b01ba)) (q (w 0xac14b873b0f26 0x151c2c140d181aa 0xf4c06240df912a 0x168c26d85cd0ace) (w 0x1e1c13e80d10f32 0x1e443c9878f0f12 0xbc06a86130f16 0x460088802818b))) (q (q (w 0x109c20e807d04a9 0x44105802f0a1e 0x2840268633005e 0x6b400084a10906) (w 0x3740e8802d0572 0xac1b3830b0916 0x36406286a501aa 0xbc061827d0826)) (q (w 0x34649a88308023 0xa6c26b84531489 0x75432585d1086a 0x225404385a50a8a) (w 0x20743ae804f01be 0xc6c18e827d0416 0xbc13e87fb06c6 0xac010843d1a4e)))) (q (q (q (w 0x184414b802f01aa 0x9f400880d10592 0x36406180c5005e 0x28402640118826) (w 0x37401680010906 0xc1441b404d8616 0x1b1434d804d009f 0x20ac3f3827b026a)) (q (w 0x31400887cd1942 0x354015802f0186 0x4606c84130d4a 0x402684a11c25) (w 0x122c01682b9035a 0x1c9469387350616 0x1c6438d871f0e5e 0x8435280d90022))) (q (q (w 0xbc20980d50056 0x14dc06c400180b6 0x73a008c00101aa 0x1a94185802d12c2) (w 0x18b2016c05b06ce 0x65426a805100b2 0x1ecc2d184b707e2 0x843ce87ad0f56)) (q (w 0x104c0008011005a 0x1644ff404d81aa 0xfc4002819500a2 0x3543098021096e) (w 0x4008802d005e 0x14602680d50826 0x1e4c65087e7009d 0xb4017804d00a2))))) (q (q (q (q (w 0x35420980010022 0x13600080d50a6e 0x1c6c008802d0171 0x84000804d0e32) (w 0x6017841301aa 0x35400082ed0fed 0xafc33840118042 0x2fc038816906e2)) (q (w 0xac01081910022 0xae000815901aa 0x1c7c008807102e1 0x84000802b0e36) (w 0x2b24360400181aa 0x943d440119052 0x227a015c0210c1e 0x4024802b001e))) (q (q (w 0x4005402b8042 0x1eca016c0210f3a 0x5bc003802d0496 0x4010871b0f46) (w 0x2664399402d8056 0x1cbc0008721085a 0x30405c404d8e56 0x1c94609827d009a)) (q (w 0xb400787190e5e 0x401080490056 0x8401880d68057 0x6e2b8801a805b) (w 0x840008e050f3d 0xb4027cb75009b 0x843d187ab02de 0x1caa016c0010056)))) (q (q (q (w 0xb4007860f008e 0x1cbc43e80210002 0x4010802d001e 0x1384013803a805b) (w 0x1eca02cc00100a3 0xc43528059088a 0x3c3d6879f0f46 0x40158021000e)) (q (w 0x11c6ec4031805a 0x26402840598062 0x1c9402c80c700ba 0x401887210e5e) (w 0x5bc027402d805a 0x8400787a30f56 0x20401680010056 0x20da007c021005a))) (q (q (w 0x7a467b402b926a 0x401087a905ee 0x2a5c360402d801e 0x12441083d7005a) (w 0x183c39587e10fe2 0xb672484f10002 0xc61f8802701e9 0x1acc3d580830099)) (q (w 0x4010871b0f3e 0x1ac46b28790809b 0x14659d86b8809f 0x1aac35d885d0d85) (w 0x13402780511676 0xfd4064808b08a2 0xbdc018803b151a 0x139c00084b7004e)))))) (q (q (q (q (q (w 0xb400780490d4a 0x181c03c403b8196 0x1f943e684b70062 0x1cbc41587e70fea) (w 0x3c06580490076 0x112016c02d0002 0x1e143c786b10862 0xee01680010f26)) (q (w 0x7e018801f0d65 0x1eb43cf87a90c1e 0xb4000800f0042 0xdc01640458196) (w 0x4018803a806f 0xee02280cb001e 0xdc00780010061 0x42026c0cb008a))) (q (q (w 0x9c1fa812702ba 0xdc01d800f096e 0x842f980cb008a 0x4016804d16ce) (w 0x44093802a8023 0x400784b7004e 0x32c02280370076 0x84016804d0be6)) (q (w 0x4c00b822c8023 0x3c0008011001a 0xd7a013c0470023 0xae0f486ef063e) (w 0x32d40158b671111 0x1c6438d860b04fa 0x3c00087330e5e 0x9c01080070022)))) (q (q (q (w 0xb601080cc8057 0xb43d580790f41 0x1e7c5ba86f90242 0x4010877f0e36) (w 0x4443e80bb096e 0xb6007802b004e 0x1a24339839f14fd 0x2da4020803f0ade)) (q (w 0x1acc21880af00fe 0x4010871b0f3e 0xb42f98b6710fa 0x401082ed00aa) (w 0xac30980110a82 0x3a016c00f004e 0x89a01bc02b096e 0xac01087ad0176))) (q (q (w 0x1ca015c00f005a 0x1bc41b8b6507f6 0xd1402b893500c2 0x734034802b0be6) (w 0x1fd43f380791056 0x1cbc0138035006e 0xb43d687930fca 0x3c00880010042)) (q (w 0x84003871e8003 0x3c00081610002 0x1d445840018012 0x3e1548000800f) (w 0x2008c33f0001 0x88c00040278432 0xb618680008057 0x201bc3110001))))) (q (q (q (q (w 0xadc000403b862e 0x6600c8000807f 0x2020c0930001 0xd0c00040458612) (w 0x13e1a08000809b 0x2028c4030001 0x26c00040558872 0x166092800080af)) (q (w 0x2030c48d0001 0x123c00040698666 0x1c6249800080df 0x2039ccbd0001) (w 0x28c00040758982 0x1fe6e8800080f3 0x202fc05f0001 0x17c400040818aa2))) (q (q (w 0x21e2af80008107 0x2049c0a70001 0x133400040038006 0x21604280008133) (w 0x204dc3ff0001 0x33c00040a18332 0x29e06980008147 0x2055c0ab0001)) (q (w 0x2c400040af848e 0x2e62ad80008163 0x2059c0b30001 0x5fc00040b5816a) (w 0x3061358000817f 0x2061c7950001 0xcc00040c582c6 0xce04880b68003)))) (q (q (q (w 0x2bba003c0070d3d 0x2d402f80c10166 0xd2404e814b000e 0x21401f806f080e) (w 0x1e02486a509e2 0x1e2037c01902f9 0x1da00ac015009a 0x29f416a86c10066)) (q (w 0x10b41eb804d006e 0x379439587f119d2 0xc024860f09ee 0xbac170801500de) (w 0x1fc458b8828802b 0xc00a860f09ee 0x240148007005e 0xc644888bd28007))) (q (q (w 0x21c03880c1023e 0x122c028845100de 0x101c01f80490d4a 0xe0038003010a) (w 0xcba003c0450961 0xa6022801595de 0x22a00ac015006d 0x73a019c06d00f6)) (q (w 0x1b4045803308de 0xefc0334033896e 0x13f4546839106da 0xea019c4b70066) (w 0x1c01f403780d2 0x2340524007801e 0x12400380730822 0xa2003c0410032)))))))) (q (q (q (q (q (q (w 0x13c401f80990692 0x1e00380490d4a 0x1c04382290161 0xcc0538036800f) (w 0x1c175806f010e 0xcd2003c02f0006 0x3e01082db0596 0x10402e80970149)) (q (w 0x3a00cc007005a 0x2cc04e81a9037e 0xfc03880c10a96 0x6400386a509e2) (w 0xd2400a40078092 0x1c278803f001f 0x1e00c80490d4a 0x29c170860f19d1))) (q (q (w 0xbc019401585d6 0x560038003002a 0xbb401881970d19 0xd2406082d1096e) (w 0x1a9401080150916 0x6400380030092 0xb440538032802b 0xc00a803f00d2)) (q (w 0xe023800705d6 0x21f406b400790fa 0x39240018021004a 0x8470a4015804a) (w 0x1e7c5ba87a302de 0x11ac32440198042 0x27a014c04300ce 0x40402b80830aae)))) (q (q (q (w 0xc0038018805b 0x2c740f64019802a 0xe743868029049a 0x20ac3f2801d1b62) (w 0x376c016801b0fea 0x25417580c30ea2 0x5418a800300ba 0x644028003006a)) (q (w 0x1e8a00cc0191c8e 0x21f401087b3088a 0x8443e879e8037 0x64001801b0006) (w 0xb8c17686e68037 0x8c40288130426 0x275c1e5401d900a 0x20dc3a98813003a))) (q (q (w 0xc01087ad04ee 0x843d683650fca 0x6600c801b1c8e 0xc6400889ff1725) (w 0x8405380690126 0x2ec2be86f88037 0x6c3d982170f56 0x843d5800305d6)) (q (w 0x8e00a8019003b 0x109c2b1836d1519 0x8a014c8e9133e 0xa2011c00310fa) (w 0x1e7c3f18dfb096e 0xbac00d80230fd6 0x6400a80030042 0x6c01083d48037))))) (q (q (q (q (w 0x376a00dc00310fa 0x8e05380c30ea2 0x2ec06d83f514a5 0x20dc3fa8a890e1a) (w 0x20ac3f282eb0046 0x6c01a8e491c8e 0x6600a80030032 0x64397802100c5)) (q (w 0x2fec28940198006 0x183c01087a9061e 0x8e02d80188037 0xc5400d887d1045) (w 0x643078003002a 0x2c00ac0090046 0x6600a81cc8017 0x1fdc38b80070159))) (q (q (w 0x2c01287168037 0x8c01e80068047 0x54012801b0002 0x1114000400b8016) (w 0x5406280850f46 0x28a005c7f70016 0x9640e980550206 0xd8418c8071040e)) (q (w 0xc00a8085011e 0x8e003872e8037 0x1fdc005801b8036 0x1eb400f87168017) (w 0x9400180850f52 0x200fc0150016 0x6c00f402990fa 0x5945ad86e6805b)))) (q (q (q (w 0x81c0018085011e 0x257433c80150182 0x9d40bd8089003e 0x94005802d02b2) (w 0x7e0b78e048017 0x7a014c0150051 0x540428003011e 0x2c00fc7a30f56)) (q (w 0x26c2428622805b 0xc8c1b386a5017e 0x5401f83b300b2 0x1fdc00d802c805f) (w 0x1c6c3fb8022805b 0x7ec029402d805a 0x445c981e100aa 0x29c01780ab0e2e))) (q (q (w 0x1eb2008c0150006 0x540048085003a 0x148c103800e803b 0xf5c2d189ad0b0a) (w 0x31400e87a10f5a 0x21401f87ab0022 0x1c6c005802d002a 0xc00480288017)) (q (w 0x212005c00b0013 0x8400a800b080e 0x1ea2007c2ed0017 0x1c3d187b100d6) (w 0x2a008c015010a 0x3c012801102ea 0x542bf86250172 0x13c20a84688023)))))) (q (q (q (q (w 0x16242ca80af00ea 0xba416f806118e6 0x9404284070016 0x4400a800f00ba) (w 0xc641b182d28023 0x207c103807105da 0x5404284070016 0xea400c80030be6)) (q (w 0x1c5a008c0110016 0x9c03a8249082a 0xb7c0308c73015e 0x9400a800b05d2) (w 0xe2007c011001e 0x2c00a80f701f6 0x15416f80bc8023 0x30401580270022))) (q (q (w 0x3c13a800b002a 0x66011871a801f 0x540428407003d 0x6600c800f0036) (w 0x154087891d0021 0x96412a81d304e2 0x81c00580150006 0x6e174800a8023)) (q (w 0x2ac04080a90485 0x304005800300be 0x1f4047807f002a 0x214060801b0022) (w 0x640ac82751116 0x6600780150006 0x12c003811f0bf1 0x12e407f80010142)))) (q (q (q (w 0x101c00780190016 0x1f22000c015010a 0x30410380030022 0x23c000815904ea) (w 0x600a80850006 0x8400080090e35 0x2001c37f0003 0xdf40004007801a)) (q (w 0x2e1bc80008013 0x2006c0130001 0x21f43ce400f802e 0x434d80210b52) (w 0x1e003800d001e 0x144000860b0009 0x1940048003000e 0x142002c0030016))) (q (w 0x1f1400180090c1e 0x1000a 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z893 := (m.upC 17 0 [19, 49] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z896 := (m.upC 17 0 [21, 49] (by decide))
  have Z898 := (m.upC 17 0 [25, 49] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1721 := (m.upC 33 0 [35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [41, 49] (by decide))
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
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2071 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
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
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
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
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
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
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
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
  intro h55 h59 h79 h91 h92 h95 h107 h109 h120 h123 h125 h128 h143
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
  have u28 := (R u92 Z1394 92)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u205 := (R u143 Z3460 143)
  have u208 := (R u143 Z3462 143)
  have u212 := (R u143 Z3464 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u181 := (R Z3808 u214 214)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3831 u214 214)
  have u188 := (R Z3863 u214 214)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u2 := Z3893
  have u66 := Z3894
  have u136 := (R Z3392 u206 206)
  have u137 := (R Z3403 u207 207)
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u151 := (R Z3540 u211 211)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s2576109 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4135,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u92 (R u82 Z1010 82) 92),(R u98 Z1949 98),Z3004⟩,⟨Z308,Z1196,(R u107 Z2197 107),Z3726⟩,⟨(R u107 (R u91 Z554 91) 107),(R (R (R Z1469 u31 31) u61 61) u157 157),(R u127 Z2416 127),(R Z3951 u109 109)⟩,⟨Z797,(R u34 Z1721 34),(R (R (R Z2721 u55 55) u61 61) u181 181),Z4051⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4153,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1065,Z2008,(R u92 Z3117 92)⟩,⟨(R Z348 u79 79),Z1235,Z2223,Z3857⟩,⟨Z621,Z1504,(R Z2487 u128 128),(R Z3969 u79 79)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u107 Z1777 107),Z2753,(R Z4069 u109 109)⟩⟩,⟨⟨Z159,(R u82 Z1113 82),Z2046,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨Z405,(R u18 Z1297 18),Z2261,Z3912⟩,⟨Z701,Z1534,Z2594,Z3991⟩,⟨(R u82 Z902 82),(R u98 Z1829 98),(R u127 Z2847 127),Z4090⟩⟩,⟨⟨(R u65 Z238 65),Z1167,(R Z2115 u109 109),Z3551⟩,⟨Z486,(R u92 (R u91 Z1424 91) 92),Z2341,Z3933⟩,⟨Z781,(R (R (R (R Z1629 u28 28) u31 31) u64 64) u160 160),(R Z2646 u123 123),Z4018⟩,⟨(R u91 Z952 91),Z1894,Z2958,Z4108⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4139,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1025,(R (R (R Z1979 u47 47) u55 55) u167 167),Z3017⟩,⟨Z315,Z1205,(R u107 Z2203 107),Z3793⟩,⟨(R (R Z588 u28 28) u140 140),Z1478,(R (R (R Z2456 u47 47) u64 64) u176 176),Z3955⟩,⟨Z817,(R u98 Z1730 98),Z2727,Z4056⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4157,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1072,Z2013,(R (R (R Z3199 u61 61) u64 64) u190 190)⟩,⟨Z353,(R u91 Z1262 91),Z2241,Z3896⟩,⟨Z631,Z1510,Z2525,(R Z3974 u79 79)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u107 Z1790 107),Z2768,Z4073⟩⟩,⟨⟨Z185,(R u82 Z1120 82),(R Z2060 u120 120),Z3327⟩,⟨(R u65 Z440 65),(R u82 Z1323 82),Z2268,Z3916⟩,⟨Z715,Z1539,(R u59 Z2614 59),Z4000⟩,⟨(R u82 Z909 82),(R u98 Z1839 98),(R Z2855 u120 120),Z4094⟩⟩,⟨⟨(R Z272 u2 2),(R Z1177 u95 95),(R u34 Z2131 34),Z3604⟩,⟨Z498,(R u92 (R u91 Z1428 91) 92),Z2368,Z3937⟩,⟨Z785,(R u92 Z1644 92),Z2654,Z4022⟩,⟨(R u91 Z963 91),(R Z1904 u109 109),(R (R Z2964 u123 123) u125 125),Z4112⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4144,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1051,Z1987,(R u59 (R (R Z3042 u27 27) u43 43) 59)⟩,⟨Z329,Z1214,(R u107 Z2211 107),Z3813⟩,⟨(R u92 Z603 92),(R (R Z1495 u95 95) u125 125),Z2462,Z3959⟩,⟨Z821,(R u98 Z1736 98),Z2736,Z4060⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4161,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z1081 18),Z2021,Z3221⟩,⟨Z388,Z1268,(R u107 Z2252 107),Z3902⟩,⟨Z650,Z1525,(R u34 (R u18 Z2551 18) 34),(R Z3978 u79 79)⟩,⟨(R u18 Z890 18),Z1799,Z2788,Z4077⟩⟩,⟨⟨(R u65 Z221 65),Z1132,Z2064,Z3488⟩,⟨(R u65 Z447 65),(R u82 Z1332 82),(R (R (R Z2300 u47 47) u61 61) u173 173),Z3921⟩,⟨Z720,Z1545,Z2632,Z4008⟩,⟨(R u82 (R Z916 u66 66) 82),Z1852,(R (R (R Z2884 u55 55) u64 64) u184 184),Z4099⟩⟩,⟨⟨Z283,Z1182,(R u98 Z2152 98),Z3635⟩,⟨Z512,(R u92 Z1433 92),Z2374,Z3941⟩,⟨Z789,(R u34 (R u1 Z1663 1) 34),Z2681,Z4027⟩,⟨(R u18 Z983 18),(R u98 Z1932 98),Z2978,(R Z4127 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4149,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1058,Z1996,(R (R (R Z3097 u28 28) u64 64) u188 188)⟩,⟨Z336,(R Z1230 u120 120),(R (R u107 Z2219 107) u123 123),Z3849⟩,⟨(R u92 Z608 92),Z1500,(R Z2482 u128 128),(R Z3965 u79 79)⟩,⟨(R Z825 u79 79),(R u98 Z1742 98),(R Z2748 u125 125),Z4064⟩⟩,⟨⟨⟨Z141,Z4165,Z141,Z141⟩,(R u82 Z1103 82),Z2039,(R (R Z3226 u125 125) u128 128)⟩,⟨Z401,(R u91 Z1277 91),(R u107 Z2256 107),Z3906⟩,⟨(R (R Z668 u79 79) u109 109),Z1529,(R u98 (R u82 Z2577 82) 98),Z3985⟩,⟨(R u18 Z896 18),(R u34 Z1813 34),(R Z2802 u120 120),(R Z4083 u109 109)⟩⟩,⟨⟨(R u65 Z231 65),(R (R (R Z1155 u31 31) u55 55) u151 151),(R u107 Z2093 107),Z3498⟩,⟨Z455,(R u91 Z1381 91),Z2331,Z3927⟩,⟨Z777,Z1551,(R Z2641 u123 123),Z4013⟩,⟨(R Z941 u27 27),Z1867,(R u59 Z2928 59),(R Z4104 u109 109)⟩⟩,⟨⟨Z293,Z1189,(R u98 Z2160 98),Z3642⟩,⟨(R u107 Z542 107),(R u92 Z1439 92),(R Z2378 u109 109),Z3946⟩,⟨Z793,(R u98 (R u65 Z1689 65) 98),(R Z2695 u120 120),Z4031⟩,⟨(R u82 Z1000 82),(R u98 Z1942 98),Z2995,(R Z4131 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4136,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u92 (R u82 Z1011 82) 92),(R u98 Z1950 98),Z3013⟩,⟨Z309,Z1197,(R u107 Z2198 107),Z3729⟩,⟨(R u107 (R u91 Z558 91) 107),(R (R (R Z1470 u31 31) u61 61) u157 157),(R u127 (R u107 Z2425 107) 127),Z3952⟩,⟨Z814,(R u34 Z1724 34),(R (R (R Z2722 u55 55) u61 61) u181 181),Z4052⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4154 u120 120),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1069,Z2009,(R (R Z3118 u123 123) u128 128)⟩,⟨(R Z350 u79 79),Z1245,Z2235,Z3866⟩,⟨Z622,Z1506,Z2488,(R (R Z3971 u79 79) u109 109)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u107 Z1780 107),Z2755,Z4070⟩⟩,⟨⟨Z172,(R u82 Z1114 82),Z2052,Z3317⟩,⟨(R u1 Z426 1),(R u18 Z1305 18),Z2262,Z3913⟩,⟨Z706,Z1535,(R u59 Z2602 59),Z3992⟩,⟨(R u82 Z903 82),(R u98 Z1836 98),(R u127 Z2849 127),Z4091⟩⟩,⟨⟨(R u65 Z239 65),Z1168,(R u34 Z2119 34),Z3553⟩,⟨Z489,(R u92 (R u91 Z1425 91) 92),Z2343,Z3934⟩,⟨Z782,(R (R (R Z1630 u31 31) u64 64) u160 160),Z2647,Z4019⟩,⟨(R u91 Z960 91),(R Z1899 u109 109),(R (R Z2959 u123 123) u125 125),Z4109⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4140,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1038,(R (R (R Z1982 u47 47) u55 55) u167 167),(R u63 (R u59 Z3019 59) 63)⟩,⟨Z317,Z1210,(R u107 Z2205 107),Z3794⟩,⟨(R (R Z590 u28 28) u140 140),Z1481,(R (R (R Z2458 u47 47) u64 64) u176 176),Z3956⟩,⟨Z818,(R u98 Z1731 98),Z2730,Z4057⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4158 u120 120),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1074,Z2016,(R (R (R Z3200 u61 61) u64 64) u190 190)⟩,⟨(R Z375 u136 136),(R u91 Z1264 91),Z2242,(R Z3897 u79 79)⟩,⟨Z633,Z1513,Z2537,(R Z3975 u79 79)⟩,⟨(R u82 (R u65 Z862 65) 82),Z1791,Z2776,Z4074⟩⟩,⟨⟨(R Z190 u66 66),(R u82 Z1121 82),(R Z2061 u120 120),Z3328⟩,⟨(R u65 Z441 65),(R u92 (R u82 Z1325 82) 92),Z2275,Z3917⟩,⟨Z716,Z1540,Z2621,Z4004⟩,⟨(R u82 Z910 82),(R u98 Z1840 98),(R (R (R Z2880 u55 55) u64 64) u184 184),(R Z4095 u120 120)⟩⟩,⟨⟨Z275,(R Z1179 u95 95),(R u98 Z2145 98),Z3613⟩,⟨(R Z509 u66 66),(R u92 (R u91 Z1429 91) 92),Z2369,Z3938⟩,⟨Z786,(R u92 Z1649 92),Z2664,(R Z4024 u109 109)⟩,⟨Z966,(R u34 Z1917 34),Z2965,Z4113⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4145 u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,Z1052,Z1988,Z3071⟩,⟨Z330,Z1216,(R u107 Z2214 107),Z3816⟩,⟨(R u92 Z605 92),(R (R Z1496 u95 95) u125 125),Z2465,Z3960⟩,⟨Z822,(R u98 Z1737 98),Z2738,(R Z4061 u120 120)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4162 u120 120),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z1087 18),Z2025,Z3222⟩,⟨Z391,Z1271,(R u107 Z2253 107),Z3903⟩,⟨Z652,Z1526,(R u34 (R u18 Z2557 18) 34),(R Z3979 u79 79)⟩,⟨(R u18 Z891 18),(R u34 Z1801 34),Z2789,Z4078⟩⟩,⟨⟨(R u65 Z225 65),(R (R (R Z1151 u31 31) u55 55) u151 151),Z2071,Z3489⟩,⟨(R u65 Z449 65),(R u92 (R u91 Z1369 91) 92),(R (R (R Z2302 u47 47) u61 61) u173 173),Z3922⟩,⟨Z721,Z1546,Z2633,(R Z4009 u120 120)⟩,⟨Z917,Z1854,Z2912,Z4100⟩⟩,⟨⟨Z287,Z1184,(R u98 Z2154 98),Z3637⟩,⟨Z513,(R u92 Z1436 92),Z2375,Z3942⟩,⟨Z790,(R u34 (R u1 Z1666 1) 34),Z2682,Z4028⟩,⟨(R u82 Z997 82),(R u98 Z1936 98),Z2989,(R Z4128 u109 109)⟩⟩⟩,⟨⟨⟨⟨Z88,Z4150,Z88,Z88⟩,Z1059,Z2005,Z3111⟩,⟨Z342,(R Z1231 u120 120),(R (R u107 Z2220 107) u123 123),Z3850⟩,⟨(R u92 Z611 92),Z1501,(R Z2484 u128 128),(R Z3966 u79 79)⟩,⟨(R Z826 u79 79),(R u98 (R Z1745 u66 66) 98),(R Z2750 u125 125),Z4065⟩⟩,⟨⟨⟨Z146,Z4166,Z146,Z146⟩,(R u82 Z1107 82),Z2041,(R (R Z3227 u125 125) u128 128)⟩,⟨Z402,Z1280,(R u107 Z2257 107),(R Z3908 u109 109)⟩,⟨(R (R Z670 u79 79) u109 109),Z1530,(R u98 (R u82 Z2583 82) 98),Z3986⟩,⟨(R u18 Z898 18),(R u98 Z1826 98),(R Z2805 u120 120),(R Z4084 u109 109)⟩⟩,⟨⟨(R u65 Z232 65),Z1158,(R u107 Z2094 107),Z3500⟩,⟨Z460,(R (R (R u91 Z1393 91) u95 95) u123 123),Z2332,Z3928⟩,⟨Z778,Z1552,(R Z2642 u123 123),Z4014⟩,⟨(R u91 Z948 91),Z1881,Z2946,Z4105⟩⟩,⟨⟨(R Z296 u66 66),Z1190,(R u98 Z2161 98),Z3644⟩,⟨(R u91 Z546 91),(R u92 Z1440 92),(R Z2379 u109 109),Z3947⟩,⟨Z794,(R u98 (R u65 Z1692 65) 98),(R Z2696 u120 120),Z4032⟩,⟨(R u92 (R u82 Z1007 82) 92),(R u98 Z1943 98),Z2997,(R Z4132 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4137 u120 120),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1012 82),Z1955,Z3015⟩,⟨Z310,Z1200,(R u107 Z2200 107),Z3756⟩,⟨Z565,(R (R (R Z1471 u31 31) u61 61) u157 157),Z2435,Z3953⟩,⟨Z815,(R u34 Z1726 34),(R (R (R Z2724 u55 55) u61 61) u181 181),Z4053⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4155,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1070,Z2010,Z3177⟩,⟨(R Z351 u79 79),Z1254,Z2236,Z3868⟩,⟨Z625,Z1507,Z2499,(R Z3972 u79 79)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u107 Z1781 107),Z2756,Z4071⟩⟩,⟨⟨Z176,(R u82 Z1115 82),Z2055,Z3318⟩,⟨(R Z429 u137 137),(R u18 Z1306 18),Z2266,(R Z3914 u120 120)⟩,⟨Z707,Z1536,(R u59 Z2603 59),Z3994⟩,⟨(R u82 Z906 82),(R u98 Z1837 98),(R u127 Z2850 127),Z4092⟩⟩,⟨⟨Z244,Z1171,(R u34 Z2125 34),Z3561⟩,⟨Z491,(R u92 (R u91 Z1426 91) 92),Z2345,Z3935⟩,⟨Z783,(R (R (R (R Z1631 u28 28) u31 31) u64 64) u160 160),Z2652,Z4020⟩,⟨(R u91 Z961 91),(R Z1900 u109 109),(R (R Z2960 u123 123) u125 125),(R Z4110 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4141,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1044,(R (R (R Z1983 u47 47) u55 55) u167 167),(R u63 (R u59 Z3023 59) 63)⟩,⟨Z318,Z1211,(R u107 Z2207 107),Z3800⟩,⟨Z593,Z1490,(R (R (R Z2459 u47 47) u64 64) u176 176),(R Z3957 u120 120)⟩,⟨Z819,(R u98 Z1732 98),Z2732,Z4058⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4159,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1075,Z2019,(R (R (R Z3201 u61 61) u64 64) u190 190)⟩,⟨(R Z377 u136 136),(R u91 Z1265 91),(R Z2247 u43 43),Z3899⟩,⟨Z634,Z1515,Z2538,(R Z3976 u79 79)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u107 Z1792 107),Z2778,(R Z4075 u120 120)⟩⟩,⟨⟨(R Z191 u66 66),Z1126,(R Z2062 u120 120),Z3380⟩,⟨(R u65 Z443 65),(R u92 (R u82 Z1328 82) 92),(R (R (R Z2297 u47 47) u61 61) u173 173),Z3918⟩,⟨Z718,Z1541,Z2623,Z4005⟩,⟨(R u82 Z912 82),(R u98 Z1841 98),(R (R (R Z2881 u55 55) u64 64) u184 184),(R Z4096 u120 120)⟩⟩,⟨⟨Z276,(R Z1180 u95 95),(R u98 Z2148 98),Z3632⟩,⟨(R Z510 u66 66),(R u92 (R u91 Z1430 91) 92),Z2370,Z3939⟩,⟨Z787,(R (R Z1656 u95 95) u128 128),Z2665,Z4025⟩,⟨(R u18 Z971 18),(R u34 Z1918 34),Z2966,(R Z4124 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4146 u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1053,Z1990,(R u59 Z3073 59)⟩,⟨Z332,Z1222,(R (R u107 Z2217 107) u123 123),Z3823⟩,⟨Z606,(R (R Z1497 u95 95) u125 125),Z2472,(R Z3962 u79 79)⟩,⟨Z823,(R u98 Z1739 98),Z2739,Z4062⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4163 u120 120),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z1089 18),Z2028,(R (R Z3224 u125 125) u128 128)⟩,⟨Z398,(R u91 Z1273 91),(R u107 Z2254 107),Z3904⟩,⟨(R (R Z666 u79 79) u109 109),Z1527,(R u34 (R u18 Z2560 18) 34),(R Z3980 u79 79)⟩,⟨(R u18 Z893 18),(R u34 Z1810 34),Z2799,Z4079⟩⟩,⟨⟨(R u65 Z226 65),(R (R (R Z1153 u31 31) u55 55) u151 151),Z2083,Z3495⟩,⟨(R u65 Z450 65),(R u92 (R u91 Z1370 91) 92),Z2329,Z3924⟩,⟨Z722,Z1547,Z2636,(R Z4010 u120 120)⟩,⟨Z924,Z1855,(R u59 Z2915 59),Z4101⟩⟩,⟨⟨Z288,Z1186,(R u98 Z2157 98),Z3639⟩,⟨Z517,(R u92 Z1437 92),(R Z2376 u109 109),Z3943⟩,⟨Z791,(R u34 (R u1 Z1668 1) 34),Z2683,Z4029⟩,⟨(R u92 (R u82 Z998 82) 92),(R u98 Z1937 98),Z2992,(R (R Z4129 u109 109) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4151,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1063,Z2006,(R u92 Z3112 92)⟩,⟨Z345,(R Z1233 u120 120),(R (R u107 Z2221 107) u123 123),Z3854⟩,⟨Z613,Z1502,(R Z2485 u128 128),(R Z3967 u79 79)⟩,⟨(R Z827 u79 79),Z1746,(R Z2751 u125 125),Z4066⟩⟩,⟨⟨⟨Z149,Z4167,Z149,Z149⟩,(R u82 Z1108 82),Z2042,(R Z3229 u128 128)⟩,⟨Z403,Z1286,(R u107 Z2258 107),Z3909⟩,⟨(R Z694 u142 142),Z1532,(R u98 (R u82 Z2586 82) 98),Z3987⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1827 98),(R u127 Z2843 127),Z4085⟩⟩,⟨⟨(R u65 Z233 65),Z1159,Z2100,Z3517⟩,⟨Z462,(R u92 (R u91 Z1421 91) 92),Z2333,(R Z3930 u109 109)⟩,⟨Z779,Z1606,(R Z2644 u123 123),Z4015⟩,⟨Z950,Z1882,Z2947,Z4106⟩⟩,⟨⟨Z300,Z1191,(R u98 Z2163 98),Z3649⟩,⟨(R u107 Z547 107),(R u92 Z1446 92),(R Z2380 u109 109),Z3948⟩,⟨Z795,(R u98 (R u65 Z1694 65) 98),(R Z2699 u120 120),Z4033⟩,⟨(R u82 Z1008 82),(R u98 Z1944 98),Z2998,Z4133⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4138,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1023,Z1958,Z3016⟩,⟨Z314,Z1202,(R u107 Z2201 107),Z3774⟩,⟨(R (R Z586 u28 28) u140 140),(R (R (R Z1473 u31 31) u61 61) u157 157),Z2446,Z3954⟩,⟨Z816,(R u34 (R Z1729 u2 2) 34),(R (R (R Z2726 u55 55) u61 61) u181 181),(R Z4055 u109 109)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4156,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1071,Z2011,(R (R (R Z3198 u61 61) u64 64) u190 190)⟩,⟨(R Z352 u79 79),(R Z1259 u27 27),Z2240,Z3895⟩,⟨Z628,Z1509,Z2512,(R Z3973 u79 79)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u107 Z1789 107),Z2767,Z4072⟩⟩,⟨⟨Z184,(R u82 Z1119 82),(R Z2058 u120 120),Z3325⟩,⟨(R u65 Z437 65),(R u92 (R u82 Z1316 82) 92),Z2267,Z3915⟩,⟨Z713,Z1538,(R u59 Z2609 59),(R Z3998 u109 109)⟩,⟨(R u82 Z907 82),(R u98 Z1838 98),(R u127 Z2852 127),Z4093⟩⟩,⟨⟨Z247,(R Z1176 u95 95),(R u34 Z2126 34),Z3601⟩,⟨Z497,(R u92 (R u91 Z1427 91) 92),Z2367,(R Z3936 u120 120)⟩,⟨Z784,(R u92 Z1643 92),Z2653,Z4021⟩,⟨Z962,(R Z1903 u109 109),(R (R Z2961 u123 123) u125 125),Z4111⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4142,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1048,(R (R (R Z1984 u47 47) u55 55) u167 167),(R u63 (R u59 Z3029 59) 63)⟩,⟨Z320,Z1213,(R u107 Z2209 107),Z3810⟩,⟨(R u92 Z599 92),(R Z1494 u95 95),(R (R (R Z2460 u47 47) u64 64) u176 176),Z3958⟩,⟨Z820,(R u98 Z1735 98),Z2733,Z4059⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4160,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1076,Z2020,Z3220⟩,⟨(R Z378 u136 136),Z1267,(R u107 Z2250 107),Z3900⟩,⟨Z637,Z1516,Z2539,(R (R Z3977 u79 79) u120 120)⟩,⟨(R u82 (R u65 Z866 65) 82),Z1795,Z2787,Z4076⟩⟩,⟨⟨Z194,Z1129,(R Z2063 u120 120),Z3420⟩,⟨(R u65 Z446 65),(R u92 (R u82 Z1329 82) 92),(R (R (R Z2299 u47 47) u61 61) u173 173),(R Z3919 u79 79)⟩,⟨Z719,Z1542,Z2626,Z4006⟩,⟨(R u82 Z914 82),Z1850,(R (R (R Z2883 u55 55) u64 64) u184 184),Z4098⟩⟩,⟨⟨Z281,(R Z1181 u95 95),(R u98 Z2151 98),Z3633⟩,⟨(R Z511 u66 66),(R u92 Z1432 92),Z2371,(R Z3940 u79 79)⟩,⟨Z788,Z1659,Z2671,Z4026⟩,⟨(R u18 Z982 18),(R u34 Z1922 34),Z2977,(R Z4126 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4148,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1057,Z1991,(R u59 Z3079 59)⟩,⟨Z333,Z1225,(R u107 Z2218 107),Z3848⟩,⟨(R u92 Z607 92),(R (R Z1499 u95 95) u125 125),Z2474,(R Z3963 u79 79)⟩,⟨(R Z824 u79 79),(R u98 Z1740 98),(R Z2747 u125 125),Z4063⟩⟩,⟨⟨⟨Z139,(R Z4164 u120 120),Z139,Z139⟩,(R u18 Z1094 18),Z2031,(R (R Z3225 u125 125) u128 128)⟩,⟨Z400,(R u91 Z1274 91),(R u107 Z2255 107),Z3905⟩,⟨(R (R Z667 u79 79) u109 109),Z1528,(R u34 (R u18 Z2561 18) 34),Z3982⟩,⟨(R u18 Z894 18),(R u34 Z1812 34),(R Z2800 u120 120),Z4080⟩⟩,⟨⟨(R u65 Z227 65),(R (R (R Z1154 u31 31) u55 55) u151 151),(R Z2088 u43 43),Z3496⟩,⟨(R u65 Z452 65),(R u92 (R u91 Z1375 91) 92),Z2330,Z3925⟩,⟨Z723,Z1548,Z2639,Z4012⟩,⟨Z936,Z1866,Z2922,Z4102⟩⟩,⟨⟨Z289,Z1187,(R u98 Z2158 98),Z3641⟩,⟨(R u91 Z541 91),(R u92 Z1438 92),(R Z2377 u109 109),Z3945⟩,⟨Z792,(R u34 (R u1 Z1669 1) 34),Z2693,(R Z4030 u120 120)⟩,⟨(R u82 Z999 82),(R u98 Z1938 98),Z2994,(R Z4130 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4152,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1064,Z2007,(R u92 Z3113 92)⟩,⟨(R Z347 u79 79),(R Z1234 u120 120),(R (R u107 Z2222 107) u123 123),Z3856⟩,⟨Z618,Z1503,(R Z2486 u128 128),(R Z3968 u79 79)⟩,⟨(R Z828 u79 79),(R Z1770 u43 43),(R Z2752 u125 125),Z4067⟩⟩,⟨⟨Z158,(R u82 Z1109 82),Z2044,(R u127 Z3260 127)⟩,⟨Z404,(R u18 Z1293 18),(R u107 Z2259 107),Z3911⟩,⟨(R Z695 u142 142),Z1533,(R u98 (R u82 Z2587 82) 98),Z3988⟩,⟨(R u82 Z901 82),(R u98 Z1828 98),(R u127 Z2846 127),Z4086⟩⟩,⟨⟨(R u65 Z237 65),Z1161,(R u107 Z2106 107),Z3525⟩,⟨(R Z484 u2 2),(R u92 (R u91 Z1423 91) 92),Z2339,Z3931⟩,⟨Z780,(R (R (R (R Z1628 u28 28) u31 31) u64 64) u160 160),(R Z2645 u123 123),Z4016⟩,⟨(R u91 Z951 91),Z1888,Z2948,Z4107⟩⟩,⟨⟨Z307,Z1192,Z2166,Z3697⟩,⟨(R u107 (R u91 Z548 91) 107),Z1447,(R u127 (R u107 Z2414 107) 127),Z3949⟩,⟨Z796,(R u98 (R u65 Z1695 65) 98),Z2700,Z4050⟩,⟨(R u82 Z1009 82),(R u98 Z1948 98),Z3003,Z4134⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
