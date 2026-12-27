import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s2526713 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 105563585773596) (lf 155655) (lf 155655)) (lf 100617059360903) (lf 106115557105825) (lf 1062978719843958954)) (node (node (lf 43433863553039) (lf 1785946) (lf 43433863553039) (lf 43433863553039)) (lf 26941189349391) (lf 1053962173398212746) (lf 136904768684216)) (node (lf 47832447000599) (lf 11289920813158069854226) (lf 14564368595) (lf 3162419)) (node (lf 86322065875085) (lf 106115288719541) (lf 121510733455517) (lf 3178857))) (node (node (node (lf 10134610055) (lf 113261912113206) (lf 10134610055) (lf 10134610055)) (lf 12416524455) (lf 56630687948871) (lf 132507057856689)) (node (lf 1187857) (lf 96218677297294) (lf 5302181903) (lf 3162371)) (node (lf 819738705199775878) (lf 7852171315) (lf 1540278906820018198) (lf 3178813)) (node (lf 157232310468630) (lf 7084382990303170461848) (lf 16242262243) (lf 3228021))) (node (node (node (lf 5033287691) (lf 133053390143546) (lf 5033287691) (lf 5033287691)) (lf 58827831861259) (lf 1035941177416278150) (lf 134706483585203)) (node (lf 3422740499) (lf 106114751783085) (lf 598033) (lf 3244303)) (node (lf 119307280490633) (lf 1499191) (lf 8120901717) (lf 3211591)) (node (lf 4362346525) (lf 12685107355) (lf 62129454243881) (lf 3506559))) (node (node (node (lf 95117487743115) (lf 131955220676686) (lf 95117487743115) (lf 95117487743115)) (lf 4094009387) (lf 58829979639883) (lf 134706416484532)) (node (lf 86321931657363) (lf 7084346957107568115856) (lf 118211795902611) (lf 3326245)) (node (lf 50031738724379) (lf 101167352037526) (lf 51133398278171) (lf 3359067)) (node (lf 1482925) (lf 106115557138589) (lf 1080992019110232232) (lf 1179664)))) (node (node (node (node (lf 1204363) (lf 126454307012636) (lf 1204363) (lf 1204363)) (lf 819750800968704134) (lf 106115490054304) (lf 1639370194860736556)) (node (node (lf 5301723143) (lf 136354877866086) (lf 5301723143) (lf 5301723143)) (lf 1360113478899417102) (lf 7315497035) (lf 1990843)) (node (lf 3691175943) (lf 133602945179827) (lf 14832836821) (lf 3359031)) (node (lf 103914654638221) (lf 106115288719513) (lf 121510666272924) (lf 3359083))) (node (node (node (lf 13355901063) (lf 128655075131446) (lf 13355901063) (lf 13355901063)) (lf 11879653513) (lf 12027736546106405347334) (lf 16175169712)) (node (lf 97316511015049) (lf 35737416622121) (lf 13893189830) (lf 3260675)) (node (lf 963870385950048390) (lf 7852236853) (lf 118211661586583) (lf 3375425)) (node (lf 1318945) (lf 33539064487979) (lf 1612345848116068390) (lf 3252619))) (node (node (node (lf 9597722763) (lf 117660629778496) (lf 9597722763) (lf 9597722763)) (lf 102816082665643) (lf 729161) (lf 133605898215603)) (node (lf 10134659219) (lf 97318524493969) (lf 50033618231379) (lf 3244315)) (node (lf 119309428007049) (lf 1396146674501828646) (lf 8120901657) (lf 3342667)) (node (lf 106113677893785) (lf 846779546229620890) (lf 13282160193960348811304) (lf 95667175669776))) (node (node (node (lf 112711552835723) (lf 119861129461846) (lf 112711552835723) (lf 112711552835723)) (lf 7315365933) (lf 12175256455500821782538) (lf 66527500640313)) (node (lf 117108525670547) (lf 8855301943827497287824) (lf 133605361344659) (lf 3162411)) (node (lf 6107127819) (lf 66524279136309) (lf 1558296054712647706) (lf 3244381)) (node (lf 56628003282983) (lf 864795044787617948) (lf 59930565173291) (lf 105563317338136)))) (node (node (node (node (lf 1543626759) (lf 136349911810076) (lf 1543626759) (lf 1543626759)) (lf 3288670247) (lf 696397) (lf 132507057627309)) (node (node (lf 113809185431691) (lf 1917034) (lf 113809185431691) (lf 113809185431691)) (lf 97318524510351) (lf 15906480331) (lf 133056612221114)) (node (lf 84023517546404981246148614) (lf 133602945163411) (lf 14832803989) (lf 3506487)) (node (lf 8117288054694580748428) (lf 136901614297241) (lf 1859683) (lf 3244397))) (node (node (node (lf 92919001325703) (lf 1490998) (lf 92919001325703) (lf 92919001325703)) (lf 8560118009301034123400) (lf 113812943986823) (lf 1666395641519816786)) (node (lf 720655664502898824) (lf 62125695688721) (lf 113813011087502) (lf 3350935)) (node (lf 84122774184073) (lf 16443154611) (lf 118761685827734) (lf 3547567)) (node (lf 270365) (lf 11584825526706189451290) (lf 127008828350631) (lf 3187075))) (node (node (node (lf 10403045515) (lf 131954281152576) (lf 10403045515) (lf 10403045515)) (lf 102816082649227) (lf 13490512009) (lf 66528306159669)) (node (lf 10403111059) (lf 132503030849681) (lf 63228026216531) (lf 3473695)) (node (lf 7969822186296669536392) (lf 101717107957927) (lf 119311441666201) (lf 3277139)) (node (lf 105563922071704) (lf 35738222026781) (lf 132506789404873) (lf 113259361976336))) (node (node (node (lf 112711552966797) (lf 133055269191766) (lf 112711552966797) (lf 112711552966797)) (lf 12685025453) (lf 129206509478091) (lf 13872528070709319761976)) (node (lf 954862087250813074) (lf 63225610018867) (lf 1089990970819895442) (lf 3408175)) (node (lf 120407060603027) (lf 66524279136297) (lf 121510733373595) (lf 3514795)) (node (lf 56628003266567) (lf 35738222010401) (lf 1630361895557480490) (lf 126454038577176)))) (node (node (node (node (lf 4764917767) (lf 133052584837166) (lf 4764917767) (lf 4764917767)) (lf 3288670217) (lf 1745101) (lf 7584194665)) (node (node (lf 113811198697611) (lf 136355683172466) (lf 113811198697611) (lf 113811198697611)) (lf 96768768688294) (lf 15906480269) (lf 8658034753)) (node (lf 118207768879239) (lf 1089973376620322962) (lf 48934106587159) (lf 3391803)) (node (lf 8117414157133615890572) (lf 106115288604825) (lf 194621209395299) (lf 3482023))) (node (node (node (lf 900812294652502150) (lf 119859250413626) (lf 900812294652502150) (lf 900812294652502150)) (lf 58827831877675) (lf 118211393151111) (lf 16443662563)) (node (lf 792721505079361672) (lf 62126769446953) (lf 647185) (lf 3514795)) (node (lf 101715094462601) (lf 12685058197) (lf 5973401673) (lf 3260741)) (node (lf 4362346513) (lf 1414162721943142426) (lf 127008761233574) (lf 3383707))) (node (node (node (lf 13624369291) (lf 117661569302606) (lf 13624369291) (lf 13624369291)) (lf 1053937981860438154) (lf 1044953874296258696) (lf 136905641320629)) (node (lf 14161240211) (lf 106114751733905) (lf 12470404365078758055954) (lf 3195173)) (node (lf 1946378259) (lf 828762948696850582) (lf 1117012018962530504) (lf 3424599)) (node (lf 434217) (lf 106115557187757) (lf 136905372803273) (lf 128652524994576))) (node (node (node (lf 1140973579) (lf 128657491050586) (lf 1140973579) (lf 1140973579)) (lf 15906349229) (lf 120410416439435) (lf 136904835801273)) (node (lf 47830433718291) (lf 63225878470707) (lf 6241820755) (lf 3522863)) (node (lf 120409073868947) (lf 35737953443865) (lf 6241869909) (lf 3342691)) (node (lf 100617059377319) (lf 11806492703664571285536) (lf 130307900137643) (lf 136349643374616))))) (node (node (node (node (node (lf 141838208024582) (lf 113260167282716) (lf 141838208024582) (lf 141838208024582)) (lf 127005875364007) (lf 106115288670369) (lf 1941613)) (node (node (lf 3154239499) (lf 128658296356966) (lf 3154239499) (lf 3154239499)) (lf 26941189316623) (lf 1679437) (lf 1121530463204868280)) (node (lf 3691175955) (lf 11289920815357093109778) (lf 14832804051) (lf 3277107)) (node (lf 103914386186389) (lf 101717107974297) (lf 121510733389981) (lf 3211625))) (node (node (node (lf 11208351879) (lf 117659958689846) (lf 11208351879) (lf 11208351879)) (lf 11342766217) (lf 56630151012359) (lf 16175169768)) (node (lf 3288473615) (lf 1450033) (lf 43435743043599) (lf 3187075)) (node (lf 963853893275631750) (lf 4094107701) (lf 119311441748167) (lf 3277117)) (node (lf 157232310468622) (lf 9150418326558640242840) (lf 1892455) (lf 3277173))) (node (node (node (lf 2885902347) (lf 136351925076026) (lf 2885902347) (lf 2885902347)) (lf 10994520702001000833034) (lf 1035945575462789254) (lf 16309313747)) (node (lf 5570224147) (lf 97318524526737) (lf 7583899665) (lf 3211543)) (node (lf 119309428007061) (lf 31339772796967) (lf 5973385241) (lf 3342663)) (node (lf 2214797329) (lf 12550824107) (lf 66527500755017) (lf 3539327))) (node (node (node (lf 112709673787531) (lf 133054732320846) (lf 112709673787531) (lf 112709673787531)) (lf 7315234859) (lf 50033081278475) (lf 136355885252788)) (node (lf 99516071190675) (lf 8855301943827497320616) (lf 133604958691475) (lf 3162407)) (node (lf 3959644179) (lf 100617260679318) (lf 51133398212635) (lf 3391835)) (node (lf 12081004712) (lf 106115557073053) (lf 1117020816129196200) (lf 85772107743256)))) (node (node (node (node (lf 9799024774) (lf 128653330300956) (lf 9799024774) (lf 9799024774)) (lf 1035923583082487942) (lf 106115489988768) (lf 1639371844329504812)) (node (node (lf 5301985295) (lf 1884262) (lf 5301985295) (lf 5301985295)) (lf 1360113478899384334) (lf 761933) (lf 1925339)) (node (lf 5838659591) (lf 102816485367955) (lf 16443449557) (lf 3408183)) (node (lf 103914386137229) (lf 136902151184567) (lf 761945) (lf 3391851))) (node (node (node (lf 13356032135) (lf 131953610063926) (lf 13356032135) (lf 13356032135)) (lf 15637815465) (lf 12027736550504451858438) (lf 16175136944)) (node (lf 97317584773263) (lf 62125695688745) (lf 113813011087502) (lf 3285391)) (node (lf 1253401) (lf 12416622771) (lf 118761685926086) (lf 3440961)) (node (lf 2214830105) (lf 33539064487963) (lf 1612345298024710182) (lf 3375481))) (node (node (node (lf 10403029131) (lf 119859653066816) (lf 10403029131) (lf 10403029131)) (lf 96218878664843) (lf 860233) (lf 1099011914909499570)) (node (lf 10403094675) (lf 132503030849705) (lf 63227757764691) (lf 3359007)) (node (lf 6789122479188201341064) (lf 1396146674501828630) (lf 136903762043093) (lf 3457359)) (node (lf 106113677893777) (lf 1548349) (lf 13282196222757367775272) (lf 100065222246416))) (node (node (node (lf 95118293082253) (lf 126458199326806) (lf 95118293082253) (lf 95118293082253)) (lf 11879686315) (lf 12175328513094859710474) (lf 13872528070710125199448)) (node (lf 117110136283283) (lf 8855301943827363070096) (lf 1089990970954121427) (lf 3244331)) (node (lf 6107389979) (lf 35737953558569) (lf 1558296054712582170) (lf 3318163)) (node (lf 56628540153895) (lf 851282596235411612) (lf 1630362445917470794) (lf 113259898847256)))) (node (node (node (node (lf 2617368583) (lf 1277980) (lf 2617368583) (lf 2617368583)) (lf 3825541159) (lf 178126521466952) (lf 131957302050988)) (node (node (lf 96216999387271) (lf 133057014022256) (lf 96216999387271) (lf 96216999387271)) (lf 97318524477583) (lf 13758980237) (lf 3129472)) (node (lf 100615582834835) (lf 837769598330101906) (lf 16443416725) (lf 3522871)) (node (lf 8117414157133615939732) (lf 106115288703129) (lf 63229100089443) (lf 3342701))) (node (node (node (lf 92919001391241) (lf 105565599039546) (lf 92919001391241) (lf 92919001391241)) (lf 1400875) (lf 127008023060679) (lf 1666395641519816754)) (node (lf 792713258540826760) (lf 35737416605713) (lf 647245) (lf 3416479)) (node (lf 101715094462613) (lf 12685090997) (lf 118211594469526) (lf 3178821)) (node (lf 2214797329) (lf 1414163272303001642) (lf 127558852821190) (lf 3219847))) (node (node (node (lf 11476787339) (lf 133053792796736) (lf 11476787339) (lf 11476787339)) (lf 129205167055019) (lf 15638143177) (lf 1675403390463148084)) (node (lf 12013723795) (lf 106114751766673) (lf 50033618214931) (lf 3490079)) (node (lf 7969822190145161576584) (lf 101717107957911) (lf 136903762043033) (lf 3342675)) (node (lf 105563922071696) (lf 11658617006051033448476) (lf 132506789404841) (lf 117657408552976))) (node (node (node (lf 918828891648401546) (lf 136353804124246) (lf 918828891648401546) (lf 918828891648401546)) (lf 11879686285) (lf 113813212455051) (lf 136905641238745)) (node (lf 954862087519248530) (lf 63225878454323) (lf 1089990970954113170) (lf 3440943)) (node (lf 102814874558603) (lf 66524279136281) (lf 14698569931) (lf 3539297)) (node (lf 56628540137479) (lf 35738221944865) (lf 15906726115) (lf 128653061865496)))) (node (node (node (node (lf 10134560903) (lf 1425454) (lf 10134560903) (lf 10134560903)) (lf 7046832169) (lf 14228750536) (lf 62129722695729)) (node (node (lf 113811198697607) (lf 1982578) (lf 113811198697607) (lf 113811198697607)) (lf 792729753094504590) (lf 1062970472097464460) (lf 1056881)) (node (lf 118209782161559) (lf 1482805) (lf 1540279456911474758) (lf 3440955)) (node (lf 2214813711) (lf 136902151184553) (lf 133606435250403) (lf 3391859))) (node (node (node (lf 1138699) (lf 126456320278586) (lf 1138699) (lf 1138699)) (lf 32438747488267) (lf 127007486173319) (lf 16443662547)) (node (lf 1204243) (lf 62126769446929) (lf 7583948817) (lf 3547567)) (node (lf 119307280507017) (lf 16443220149) (lf 8120901719) (lf 3293509)) (node (lf 270353) (lf 103916399648939) (lf 1908841) (lf 3408255))) (node (node (node (lf 13624500363) (lf 119860592590926) (lf 13624500363) (lf 13624500363)) (lf 1053944578930204810) (lf 1663051) (lf 136905641074869)) (node (lf 14161436819) (lf 132504104607913) (lf 12470512451469814947858) (lf 3227941)) (node (lf 1946378251) (lf 101167352135846) (lf 977398781112287384) (lf 3473751)) (node (lf 160532187676712) (lf 106115557187741) (lf 136905372803241) (lf 131951059927056))) (node (node (node (lf 1140973575) (lf 131956025983066) (lf 1140973575) (lf 1140973575)) (lf 15906218125) (lf 129206509461643) (lf 136905574121688)) (node (lf 1677910023) (lf 63225610002451) (lf 7852433491) (lf 3178801)) (node (lf 120409073868939) (lf 66524816023593) (lf 6241869901) (lf 3408231)) (node (lf 127005338443943) (lf 11806492703664302850080) (lf 15772442827) (lf 1245208))))) (node (node (node (node (node (lf 1138823) (lf 117658213859356) (lf 1138823) (lf 1138823)) (lf 127005338427527) (lf 869298094524989600) (lf 62129722712141)) (node (node (lf 5301723147) (lf 131956831289446) (lf 5301723147) (lf 5301723147)) (lf 25841409253391) (lf 630859) (lf 1990891)) (node (lf 5838659603) (lf 102816619602099) (lf 16443416787) (lf 3309875)) (node (lf 103914386186381) (lf 136901614297269) (lf 121510666338508) (lf 3309929))) (node (node (node (lf 13355835527) (lf 119858981978166) (lf 13355835527) (lf 13355835527)) (lf 15637749927) (lf 56630687883271) (lf 132506990739632)) (node (lf 97316511015053) (lf 35737416622125) (lf 1504245711217672206) (lf 3195139)) (node (lf 963870386017198226) (lf 7852204085) (lf 119311441748119) (lf 3309885)) (node (lf 157232310435854) (lf 9150449853405299277976) (lf 1612345848116297798) (lf 3309941))) (node (node (node (lf 5033385995) (lf 1523770) (lf 5033385995) (lf 5033385995)) (lf 10994736874783114616842) (lf 598087) (lf 16309313715)) (node (lf 3422773267) (lf 132503030849709) (lf 925713) (lf 3424537)) (node (lf 101715631349897) (lf 31339772796951) (lf 8120901705) (lf 3244363)) (node (lf 4362346521) (lf 12550824091) (lf 66527500754985) (lf 83572547584016))) (node (node (node (lf 95118293049483) (lf 136353267253326) (lf 95118293049483) (lf 95118293049483)) (lf 4094042157) (lf 58829174300683) (lf 2039929)) (node (lf 117108257235091) (lf 8855234388183685070992) (lf 120410953375891) (lf 3211559)) (node (lf 6107127827) (lf 1515577) (lf 50033349713947) (lf 3490139)) (node (lf 1368103) (lf 864795044787683500) (lf 1117024664621220008) (lf 100065759117336)))) (node (node (node (node (lf 1105927) (lf 131951865233436) (lf 1105927) (lf 1105927)) (lf 1035927981128999046) (lf 106115221553312) (lf 132507057873101)) (node (node (lf 81605370723237347941498886) (lf 131957099724906) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 1360112928808026126) (lf 893005) (lf 1925307)) (node (lf 5838921751) (lf 102816619585683) (lf 14564368533) (lf 3424567)) (node (lf 121508719730837) (lf 101717107875993) (lf 6241853473) (lf 3457387))) (node (node (node (lf 7305658333200028598407) (lf 133053121708086) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 15637881001) (lf 118211393167559) (lf 1990771)) (node (lf 97316510998665) (lf 35737416622097) (lf 13893189774) (lf 3293443)) (node (lf 84628054252200188107210772) (lf 12685058227) (lf 118761685926038) (lf 3506497)) (node (lf 2214830097) (lf 33539064422427) (lf 128108608643239) (lf 3424633))) (node (node (node (lf 11476770955) (lf 126456722931776) (lf 11476770955) (lf 11476770955)) (lf 129204361732267) (lf 14564270279) (lf 2007157)) (node (lf 12013707411) (lf 106114751783057) (lf 63228026200147) (lf 3408159)) (node (lf 7969714099905612644488) (lf 1396146674501730326) (lf 119311441764505) (lf 3490127)) (node (lf 106113677861009) (lf 35738222026805) (lf 13282196226605859799080) (lf 102264245534736))) (node (node (node (lf 112710479126669) (lf 128657222615126) (lf 112710479126669) (lf 112710479126669)) (lf 12684992683) (lf 12175328519691929477130) (lf 13872528070710125199416)) (node (lf 99516339658901) (lf 1466419) (lf 981902380739747986) (lf 3309867)) (node (lf 85232590957988797898440714) (lf 35737953558553) (lf 1558295504352788506) (lf 3375457)) (node (lf 30239724199943) (lf 1581121) (lf 1630362445917470762) (lf 117657945423896)))) (node (node (node (node (lf 4764852231) (lf 105564793733166) (lf 4764852231) (lf 4764852231)) (lf 7046766631) (lf 1679561) (lf 130307833036972)) (node (node (lf 113809185431687) (lf 136355548954736) (lf 113809185431687) (lf 113809185431687)) (lf 96218744414351) (lf 15906611405) (lf 8658034801)) (node (lf 118207768879251) (lf 1089971177462849682) (lf 9003002018649834406036) (lf 3178809)) (node (lf 8117414157133615939724) (lf 136902151184565) (lf 194620672491619) (lf 3285391))) (node (node (node (lf 110511187435657) (lf 113262180548666) (lf 110511187435657) (lf 110511187435657)) (lf 32438747504683) (lf 118210990497927) (lf 1666395641519685682)) (node (lf 792721505079378060) (lf 62126769446957) (lf 647241) (lf 3449251)) (node (lf 119307280507029) (lf 12416622741) (lf 1777753) (lf 3195205)) (node (lf 4362346521) (lf 1414163272303001626) (lf 127558852821158) (lf 3416479))) (node (node (node (lf 13624270987) (lf 136352327729216) (lf 13624270987) (lf 13624270987)) (lf 129204361715851) (lf 14564270217) (lf 1675405039931916340)) (node (lf 14161207443) (lf 132504104607917) (lf 63227757748243) (lf 3522847)) (node (lf 7969822190145161560200) (lf 101717107859607) (lf 136903762026649) (lf 3359063)) (node (lf 105563922038928) (lf 11658630518499183001628) (lf 136904835915977) (lf 119856431841296))) (node (node (node (lf 918828892453707914) (lf 1753174) (lf 918828892453707914) (lf 918828892453707914)) (lf 15906250925) (lf 120410282221707) (lf 136905641238713)) (node (lf 1237015) (lf 63225475784723) (lf 1744981) (lf 3457327)) (node (lf 120407060603019) (lf 35737953542169) (lf 990912328639266970) (lf 3162467)) (node (lf 10847144907794660253702) (lf 35737953509409) (lf 15906726091) (lf 131951596797976)))) (node (node (node (node (lf 11208302727) (lf 102266795671606) (lf 11208302727) (lf 11208302727)) (lf 7046897705) (lf 1630279) (lf 7584161841)) (node (node (lf 783705509597364358) (lf 2031736) (lf 783705509597364358) (lf 783705509597364358)) (lf 96768768688270) (lf 1695823) (lf 8657969217)) (node (lf 118209782145171) (lf 3825639475) (lf 1540279456911474710) (lf 3506491)) (node (lf 2214780943) (lf 136902151184537) (lf 15705358563) (lf 3424627))) (node (node (node (lf 1812062219) (lf 128655343566906) (lf 1812062219) (lf 1812062219)) (lf 58827831894059) (lf 127008023044231) (lf 16443662515)) (node (lf 1812111379) (lf 91882494582086001678942224) (lf 925773) (lf 3383707)) (node (lf 119307817394325) (lf 16443154581) (lf 5973401625) (lf 3342661)) (node (lf 532513) (lf 12685107379) (lf 66528037642343) (lf 3441023))) (node (node (node (lf 7453250302387237781643) (lf 126457662455886) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1417261) (lf 50033081294923) (lf 136355885498580)) (node (lf 7748434236364146507923) (lf 132503030800529) (lf 120410953392339) (lf 3260709)) (node (lf 3959660571) (lf 101167352135830) (lf 1117012018828214424) (lf 3490135)) (node (lf 1417385) (lf 103916399665309) (lf 136904835670185) (lf 133050571571216))) (node (node (node (lf 3154255887) (lf 133055537627226) (lf 3154255887) (lf 3154255887)) (lf 1433647) (lf 1053955576194228362) (lf 136905574121656)) (node (lf 3691192343) (lf 63225878437907) (lf 7852466261) (lf 3211569)) (node (lf 981886983751221386) (lf 66524816023577) (lf 6241869853) (lf 3424615)) (node (lf 100616656707719) (lf 106115557171377) (lf 15772442795) (lf 100066027552796))))) (node (node (node (node (node (lf 1204359) (lf 119857237147676) (lf 1204359) (lf 1204359)) (lf 127005875298439) (lf 106115490054320) (lf 62129722712109)) (node (node (lf 3154239495) (lf 133056342933606) (lf 3154239495) (lf 3154239495)) (lf 1360113478899417126) (lf 6241755211) (lf 1990875)) (node (lf 47832446984211) (lf 100617462112403) (lf 14295916693) (lf 3326259)) (node (lf 121506840682645) (lf 106115288719529) (lf 121510666338460) (lf 3342697))) (node (node (node (lf 11208417415) (lf 126456051843126) (lf 11208417415) (lf 11208417415)) (lf 12416589993) (lf 12027664488512367419398) (lf 132506990739632)) (node (lf 88520417992841) (lf 62125695688749) (lf 113813078204559) (lf 3227907)) (node (lf 963870386017198214) (lf 4094074901) (lf 119311441649815) (lf 3350935)) (node (lf 157231907782670) (lf 1531963) (lf 1612345848116297766) (lf 3342709))) (node (node (node (lf 5033517067) (lf 113262583201856) (lf 5033517067) (lf 5033517067)) (lf 10994736881380184383498) (lf 7047028807) (lf 16309182643)) (node (lf 5570256915) (lf 106114751783081) (lf 1728595) (lf 3490073)) (node (lf 119309428072601) (lf 30239992635415) (lf 5973286937) (lf 3293515)) (node (lf 88521223381137) (lf 12550758555) (lf 57731273269289) (lf 85771570872336))) (node (node (node (lf 112710479093899) (lf 1687630) (lf 112710479093899) (lf 112710479093899)) (lf 7315267629) (lf 58829979607051) (lf 66528306077785)) (node (lf 99516339626131) (lf 8855301943827497320592) (lf 133605092909203) (lf 3309863)) (node (lf 3959644171) (lf 35737953558581) (lf 1558296054712647754) (lf 3539291)) (node (lf 30239724216359) (lf 864795044787683484) (lf 1925227) (lf 102264782405656)))) (node (node (node (node (lf 1006706695) (lf 133051376877596) (lf 1006706695) (lf 1006706695)) (lf 1384489) (lf 696393) (lf 132507057873069)) (node (node (lf 96216999387275) (lf 136355146301546) (lf 96216999387275) (lf 96216999387275)) (lf 97318524510375) (lf 14832738507) (lf 1794235)) (node (lf 47832446984199) (lf 133603213631667) (lf 16443482325) (lf 3473719)) (node (lf 6936696433977169445004) (lf 136901614297257) (lf 1585337443753328672) (lf 3178861))) (node (node (node (lf 84122371432583) (lf 136351656640566) (lf 84122371432583) (lf 84122371432583)) (lf 15637749897) (lf 127007486189767) (lf 64329148424243)) (node (lf 6493974569610265067656) (lf 62126769446959) (lf 13893157006) (lf 3326211)) (node (lf 84628054252200188107210760) (lf 12148170901) (lf 972895731106496662) (lf 3522881)) (node (lf 4362346525) (lf 32439015923739) (lf 128108608413863) (lf 3449251))) (node (node (node (lf 13624254603) (lf 128655746220096) (lf 13624254603) (lf 13624254603)) (lf 102815948431499) (lf 15638012103) (lf 66528306159701)) (node (lf 14161191059) (lf 132504104607919) (lf 63227623530515) (lf 3440927)) (node (lf 7969822190145161576596) (lf 1396146124410372118) (lf 136903762043081) (lf 3162451)) (node (lf 88521156264080) (lf 35738222026797) (lf 136905372803303) (lf 105562780467216))) (node (node (node (lf 112711552868493) (lf 131955757547606) (lf 112711552868493) (lf 112711552868493)) (lf 15906218155) (lf 120410416455883) (lf 13872528070710125068344)) (node (lf 117108525703317) (lf 32439284441139) (lf 1089988771796639890) (lf 3359023)) (node (lf 102814874558611) (lf 66524816023607) (lf 14832853203) (lf 3490145)) (node (lf 56628540203047) (lf 35738222010417) (lf 1630362445917274154) (lf 119856968712216)))) (node (node (node (node (lf 2617434119) (lf 131953073193006) (lf 2617434119) (lf 2617434119)) (lf 3825606697) (lf 1745097) (lf 1974385)) (node (node (lf 113811198713999) (lf 1966192) (lf 113811198713999) (lf 113811198713999)) (lf 792729753094504590) (lf 14832738445) (lf 1056889)) (node (lf 100615582834823) (lf 1089973376486105234) (lf 1761367) (lf 3309881)) (node (lf 8117414155484147122316) (lf 136901614280857) (lf 194621209362531) (lf 3375473))) (node (node (node (lf 900812294115631238) (lf 117660227125306) (lf 900812294115631238) (lf 900812294115631238)) (lf 58827026571307) (lf 127008023109831) (lf 1666395090623021106)) (node (lf 792721505079378056) (lf 35737416572945) (lf 925775) (lf 3482023)) (node (lf 119307817394327) (lf 16443187381) (lf 5973401685) (lf 3227973)) (node (lf 270361) (lf 1414163272302936090) (lf 127558852591782) (lf 3359103))) (node (node (node (lf 11476885643) (lf 1572928) (lf 11476885643) (lf 11476885643)) (lf 1053944579064430763) (lf 15638012041) (lf 136905641320661)) (node (lf 12013756563) (lf 132503030833297) (lf 63228026183699) (lf 3178789)) (node (lf 1269787) (lf 100617327796375) (lf 136903761928345) (lf 3408215)) (node (lf 368681) (lf 106115557187765) (lf 136904835915945) (lf 126453501706256))) (node (node (node (lf 1171471) (lf 126458467762266) (lf 1171471) (lf 1171471)) (lf 12684992653) (lf 129207314800843) (lf 136905641107641)) (node (lf 1677910035) (lf 32439284424723) (lf 5973385299) (lf 3506479)) (node (lf 120409073885339) (lf 66524816023605) (lf 1810525) (lf 3309923)) (node (lf 10847144912192706764806) (lf 11806492703664571351072) (lf 15906726059) (lf 133051108442136)))) (node (node (node (node (lf 13355786375) (lf 105565330604086) (lf 13355786375) (lf 13355786375)) (lf 11879653543) (lf 56630687899719) (lf 13577380161132188991536)) (node (lf 927820697673220230) (lf 96768768655502) (lf 5302214671) (lf 1056833)) (node (lf 118209782145159) (lf 4094074931) (lf 1540279456911376406) (lf 3522875)) (node (lf 1812127759) (lf 136901614182553) (lf 16242229475) (lf 3178869))) (node (node (node (lf 2885804043) (lf 131953878499386) (lf 2885804043) (lf 2885804043)) (lf 58827026554891) (lf 963883583378350214) (lf 134706483716275)) (node (lf 1812127763) (lf 91882494649641645356941328) (lf 925769) (lf 3162383)) (node (lf 101715094446217) (lf 9002857885867424759956) (lf 66526426882073) (lf 3162439)) (node (lf 2214830105) (lf 12685107371) (lf 62129454243913) (lf 3473791))) (node (node (node (lf 86321394720907) (lf 128656685744206) (lf 86321394720907) (lf 86321394720907)) (lf 3288703019) (lf 58829979623499) (lf 136355885498548)) (node (lf 1220629) (lf 132504104607889) (lf 133605092925651) (lf 3309861)) (node (lf 6107144219) (lf 828762948696850582) (lf 1794139) (lf 3539287)) (node (lf 1482921) (lf 103916399599773) (lf 1117024664621465800) (lf 136349106503696))) (node (node (node (lf 5301739535) (lf 136354072559706) (lf 5301739535) (lf 5301739535)) (lf 26941189349415) (lf 1053962173263995018) (lf 136905573990584)) (node (lf 5838675991) (lf 11289668611578937106450) (lf 7852499029) (lf 3244337)) (node (lf 103914654638235) (lf 94300641436780481642561560) (lf 12839352759550854397980) (lf 3457383)) (node (lf 127005875314855) (lf 106115557171361) (lf 129207851638955) (lf 102265050841116))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x205615882bb1029 0x20543e482af0f9d 0x205625b88648f93 0x1f4144489f912a) (w 0x1b2e3dc86ca9143 0x1ebc37948a38e52 0x1fc2453c77d114b 0x1ee439448a98a92)) (q (w 0x22542a487f49157 0x22be0b581a0915b 0x12b2458c0530139 0x1aec39748b3812e) (w 0x22a645488888e5f 0x1b4c1fd86b90e59 0x1eb63d787ac916b 0x8425748b78e56))) (q (q (w 0x22ee2a8841a9173 0x19aa377c7b90ddd 0x5ac41d48bd8b7a 0x1b2c3b648bf90ee) (w 0x1af43db86929183 0x230e3dc87aa8d7b 0x1eda462c0770959 0x1a4c3b688c78f72)) (q (w 0x1cec3b586de9193 0x1dfa465c41303b6 0x233e2d588cd8d6e 0x1a4c463c8c70f55) (w 0x1c22469c8bd11a3 0x14a425447099186 0x235620e84a89187 0x12a246bc36506b9)))) (q (q (q (w 0x8942f248d9886e 0x237602a84ae91b7 0x12b246fc4730835 0x11c425648e180a2) (w 0x1b5635d86d491c7 0xa82472c095095d 0x7bc14348e784a6 0x23ae26287de91d3)) (q (w 0xfea476c023095d 0x1f0434948ef855e 0x23ce36986b911e3 0x23d637a87990da1) (w 0x1dc47bc41d095d 0x23ee07a835c91f3 0x14c247ec4c50f9d 0x5ac0d148ff8232))) (q (q (w 0x240e11e82889203 0x2416434843710ed 0x1b5c380c7b10e01 0xd22483c1db0602) (w 0x16bc2f1490986de 0x11cc254490b889e 0x243e19b8662921b 0x68a00ec01d0071)) (q (w 0x3f40d2491191ea 0xcac1894913836e 0x245e10185b4922b 0x52a48cc5530d01) (w 0x1dc43b7491b871a 0x1d2a396c72d0edf 0xb6c206474b8f32 0x1d363b8874c923b))))) (q (q (q (q (w 0x1d8235ac6b50e19 0x247e3b687618f72 0x1b34490c7b50e31 0x5bc0b9800a9247) (w 0x1ef63de8692924b 0xa6245dc54d1175 0x1adc37a49278406 0xd3435c87109253)) (q (w 0x1ebc3ac492b8da6 0x147c496c6cf0eb3 0x1d563dc8754925f 0x4a2498c6b50d9d) (w 0x1e643df493381a2 0x24de34986f5126b 0x1aec37c49398516 0x24ee160840a8df3))) (q (q (w 0x20ba49ec20306c5 0x1b4a49fc8230a76 0x154c33f46b98d72 0x250e16081e29283) (w 0x1aac38149459036 0x206a181c6dd0606 0x25164a286ab858e 0x1b824a3c7330825)) (q (w 0x250a358c1db0d62 0x1cb41fc46e1858e 0x250e272852c8e5b 0x1c2a4a4c2cf080d) (w 0x1ed43b1494b9242 0x225a3abc757129b 0x12ba4a7c88b0b9e 0x10b42574951886e)))) (q (q (q (w 0x21bc2e7886a92a7 0x1c36452870c90d7 0x3ca452c2d50815 0x63619c8511031a) (w 0x12bc25480550139 0x1adc36881a492ab 0xcb41ad46f58dea 0xa824abc2030dc2)) (q (w 0x110c02d89598406 0x256e04c84af095a 0x1eda4aec3d11025 0x1ede34983f91156) (w 0xb14314826f0531 0x257e2de85a89157 0x3ca45ac8b50349 0x94414e40f3865e))) (q (q (w 0xa2a4b1c09912c3 0x184431346f58dea 0x106c30886228c4f 0x259e270852c92cb) (w 0x18f418b49698a9a 0xb1c14f496b8662 0x574404496d83f2 0x1dc43e0496f9076)) (q (w 0x692369c6d30f83 0xc341ae497191e6 0x114c31549738226 0x11662e8845892eb) (w 0x12ba3c4c7b90f11 0x16ec31547b98876 0x25e63d5867112ef 0x25ee0ee81e10745)))))) (q (q (q (q (q (w 0x1e724bec2ad07f5 0x1c6e38d879d8f5e 0x18924bfc6030c51 0x8b431549818c06) (w 0x261621c84ae9307 0x1f52170c22705c1 0x7bc43b4987898a 0x1eac3384989904a)) (q (w 0x2636262886e9317 0xa324c7c029095d 0x1ec4350470d8e1a 0x76c00186d71323) (w 0x265611b823f1327 0xa324cbc7b50f35 0x1ed43bd4999847a 0x116c2f5499b8f36))) (q (q (w 0x267e1768358933b 0x1a8635186a10005 0x12ba351c4790959 0x252c1a749a18056) (w 0x96a4a5c2f90766 0x1ed437849a384d6 0x1fe24d2c7190de3 0x101a4d3c36d06de)) (q (w 0x77c4d4c2db07d6 0x1aec38f49ab83ba 0x1c7e0f785aa8d77 0x12c235bc6b70e1d) (w 0x131443049ad88ee 0x262e2de898a935f 0x1f4a4d8c4c50fe9 0x13143e9498d931a)))) (q (q (q (w 0x26d621684a89367 0x1e32378c6f10f35 0x9c414e478d8f32 0x87c14e479984da) (w 0x1ade35b877e8f37 0x1e2a4dbc2f90769 0x26e6385878b8f6a 0x2ba4ddc387080d)) (q (w 0x164c2f849bd85b2 0xf2c38c83b6937f 0x1aec1d946b38d66 0x2706151862a8e33) (w 0x1d3e39987b10e9d 0x8c6228844f0461 0x270e40b82ad0fb5 0x270a4e2c27d055e))) (q (q (w 0xdcc42a49c38f92 0x1df63d7877c938f 0x14ca4e4c4370961 0x106a4e5c0270056) (w 0x78417549cd8a12 0x18a411585e2939f 0x10e429949d18c46 0x2756226841a93a7)) (q (w 0x20ca4ebc2ed06c5 0x140c20d49d9847a 0x1a0419b866093b7 0x77417349dd8cf6) (w 0x164c42742e785d2 0x1adc1a642e9909a 0x8b42f046b78b52 0x1a024efc67b0cfe))))) (q (q (q (q (w 0x1e342f749e18456 0xd74110820a93c7 0xa8c20649e586c6 0x1034199840a93cf) (w 0xc4c8873293d3 0xcb420447338826 0xc4e48a83131323 0x245617782f71325)) (q (w 0x27ae03283e3031d 0x10224f6c5bb0cf9 0x110a4f7c40d04e2 0x1a7c42b42318462) (w 0x27ce226843e93e3 0x1622396c72d0b1d 0x23fa2c3c5870832 0x11dc25445899176))) (q (q (w 0xc0e18181da91ff 0x23060d088c10b1d 0xd724fac0ff0341 0x1ed436649f7860e) (w 0x1a4c463866e8f6b 0x27e6464858e918f 0x159c4fdc94d0f75 0x118c39949fd8d26)) (q (w 0x248c1db445d88ba 0x27fe0ae89f508c7 0x28061a589310349 0x18da501c4950c29) (w 0x1452502c5f1075e 0x1892503c5290a4e 0x114401c4a0985b6 0x173c3154a0b803e)))) (q (q (q (w 0x283e0e48408941b 0x22bc3b1c7b50ec5 0x1cca3dac16b0ad6 0x25da264c4d30992) (w 0xdf41fd86710546 0x11840af856a9423 0x188c13a8a029427 0x184420d4a158c56)) (q (w 0x13c250bc9750c4a 0x68250cc68b0d0a 0x14f44974a1b82ba 0x1f8a50ec9f501fe) (w 0x14ca50fc7c5035a 0x1e6c1504a21886e 0x12bc01189548f37 0x289602c88e09447))) (q (q (w 0x247e2b4891f0b1d 0x1b4e34986d30345 0x11ac35787270e91 0x23cc0d04a278006) (w 0x28ae498834a9453 0x692516c07f12e1 0x682517c51d125a 0x16d2497c10d125e)) (q (w 0x104a518c1ff0ba6 0x163a519c73d096a 0xb642064a358a92 0x28e610f820a946f) (w 0x1d7251dc07712e1 0x147c3e0c6930f82 0x28fe47988ae947b 0x283a3ddc7bb0d25))))))) (q (q (q (q (q (q (w 0x1cf42094a4187b6 0x290e017814a8e7b 0x1dfa522c10d1479 0x12b23bfc693126a) (w 0x1dc43ae49358122 0x291e35d87c28ebb 0x1c4a524c6930772 0xd2c3e187138e62)) (q (w 0xa429647318d26 0x942544a4b8a56 0xe4433f4a4d895a 0x2946389834e949f) (w 0x14aa529c5350d01 0x110a525ca4b0882 0x82a52ac4a9149a 0x295e1ad835d004e))) (q (q (w 0x68252cc16b1491 0x1dac3d24a5b821a 0x297620986530e76 0xd6a52fc5bd0b49) (w 0x7fc2da4a61870e 0x104a532c5d714c7 0xac21f47378e6e 0x16e2533c5b30b6a)) (q (w 0x236c2dc4a698876 0x173c33d48db8b66 0x29b60b583b894d7 0x1782537c47114a9) (w 0x5ac2b54a71844a 0x14cc08d855c94e7 0x1cec2094a758a56 0x1efe3df86928e77)))) (q (q (q (w 0x16942d582150b99 0x1d3e3a78412842b 0x1d9253bc5550cfd 0x291c34947658ee2) (w 0x29e6086834a948f 0x101a523ca470769 0x27ec2b44a7b8796 0x10dc29549fb8d26)) (q (w 0x29fe2e7862294fb 0x19fa540c1e50b4d 0x88c00e4a838716 0x3ce06680f2803b) (w 0x22f24e1c3ed1385 0x4544b448bd8d2a 0x1166217845892d3 0x1cb21fec3fd12ad))) (q (q (w 0x6cc457472d8d3e 0x1ab6356800292af 0xa357c6af0005 0x1a9c00146a58d4a) (w 0xe35480028d4f 0x76a354c6d703b5 0x1b6c0ed46d78db2 0x1b6e36e81da8db3)) (q (w 0x104a0edc6df03b5 0x1ce420946dd8e6a 0x1a4e3e186928827 0x1b1a362c7af0d89) (w 0x1ec43ba46c78ee2 0x1cd63d8873e8dbf 0x1b8a35fc7b10d7d 0x1ec437446e38f62))))) (q (q (q (q (w 0x1a963d986a48dd3 0x1b7236bc7b30dad 0x1ea43d046dd8f66 0x1a9e3d486a68e73) (w 0x1cda36cc7a90db1 0x1e5400147378f52 0x1b6e3ca86da8007 0x1d1a209c7950825)) (q (w 0x1dac356473f8ed6 0x1cee3b5873a8d5b 0x1aba383c7270e0d 0x89448546af8e4e) (w 0x1d1e002895a8e4f 0x28723b5c1ab13fd 0x67c2524771836e 0x1d643a5856d0a42))) (q (q (w 0x1eec3de87bf129a 0x7742f1862a8e97 0x27443bac61504ea 0x1e861e883f68f2b) (w 0x18a23d4c46113f9 0x171446547af892a 0x3544f247b18b86 0x1af439447b3800e)) (q (w 0x242e292835c8f87 0x296a4adc46f14a9 0x15423f49fd82be 0x287625784a913ff) (w 0x188c31582750c29 0x42c08286ae950b 0x12b2544c1a5150f 0xf8c2054a8b88b6)))) (q (q (q (w 0x2a3e06a84ec951b 0xfea548c05304b1 0x22dc3384a938f86 0x1abc3a94a9587f6) (w 0x2a662e78a14952f 0x29ea46bc2ed11ad 0x47c0054a7b86ca 0x11c2344a9b823a)) (q (w 0x2a7610f835a808f 0x102254fc43d0a65 0x1f0c1fb4aa186ca 0x2a9622184ae9547) (w 0x2a9e23f8055000a 0x14c2554c60f0c51 0x40428e4aab81ea 0x2abe011800a955b))) (q (q (w 0x1e1247dc2ed11f5 0x1e0c2e447858e76 0x1540054ab18dae 0x23e647c851e9567) (w 0x1034204827105c9 0xb541ec840a956b 0x2ae607f8970956f 0x2aee35787430851)) (q (w 0x189255ec4c70a59 0x36c3d94abf8c1e 0x2b0620e85328f67 0x10aa561c0250a65) (w 0x1d3c26d4ac58e82 0x2b1e35887928e9f 0x1eec4a6846114e5 0x7160e283f69593)))))) (q (q (q (q (q (w 0x14c429580d509e1 0x10cc2e885b29597 0x2b3e04486ae959b 0x194a568c2df0c55) (w 0x2b4e3358671064a 0x11f256ac11b0a61 0x72c2054ad78922 0x1cdc3b4857e95b3)) (q (w 0x1da61f081e28aff 0x72c56dc2df0819 0x2b7e24980b095bb 0x1e1a54fc11f153d) (w 0x3cc0a84ae18d62 0x16e422785b495c7 0x2b9e21e853095cb 0x372574c32d0629))) (q (q (w 0x108428d4aeb81c2 0x105c2198aca95db 0x26062dd898095df 0x2bc620a85d11509) (w 0x18d2579c0f51579 0xc3c1ad4af5898e 0x160c2c0841a95ef 0x1b6437582448b07)) (q (w 0x2bee17e863495f3 0x82257ec38b080d 0x2bfe2da85b30056 0xd8c1b0832b062d) (w 0x10cc2a785309603 0x2c1630686229607 0x2c1e26a81050a41 0x106a584c5d90835)))) (q (q (q (w 0x16ca585c54f0a96 0x47c5734b0d8baa 0x16cc2268a66961f 0x155c2aa841a9623) (w 0x2c561ce840c9627 0x277258bc53513f1 0x19fa58cc4170bb2 0xe743404b1b8cc2)) (q (w 0x1aa43748242963b 0x1ef43ce8630963f 0x2c8e18683629643 0x19fa592c5bb0b51) (w 0xcc0a94b27870a 0x17840ef86609653 0x19e42d683609657 0x1f042688aec965b))) (q (q (w 0x2c9e32c8b26965f 0x101a598c0fd0341 0x11c42544b3387b2 0x235622d88d4966b) (w 0x236259bc4370b65 0x164c2d24b3988e2 0x2cf632d867e9677 0xaf615e86d70df9)) (q (w 0x1bf621c88b90a61 0x82a45cc0910961 0x12a259fc5db0b9e 0x14f45564b4188f2) (w 0x1bf455984ae955b 0x10a2559c43711b2 0x10a628e851b0032 0x10dc55980d50a61))))) (q (q (q (q (w 0x10b45654ab394fa 0x10bc2544b43882e 0x2d1e07280dc968b 0x1ac236ec6dd0e81) (w 0x169a5a4c2b50572 0x6922e2c5c503d6 0x10742d24b4b821a 0x2d3e1c58408969b)) (q (w 0x27325a8c077095d 0x113c2544b53891e 0x2d5e23d84ac96ab 0x2d66273811d0a59) (w 0x23645adc4910c45 0x10645424b5d8b9e 0x106c2ec8a8496bf 0x29be20a8a6e96c3))) (q (q (w 0x10dc46c89ff095d 0x105420c855893ff 0x2d9607a88ae96c7 0x28725b3c10d115d) (w 0x2dae20a8b69885a 0x102a3bac4910ee9 0xb543148b6d84f2 0x2d6e5ad8a8496df)) (q (w 0x12c23bac77513a1 0x113c5424b7188b6 0x10543438685143a 0x276e24789da96e7) (w 0xbfa468c8d10ce1 0x1cec3d24b758e06 0x16942dd8a8496ef 0x12bc256841d08de)))) (q (q (q (w 0x14cc253857496f3 0x2df607a8a2896f7 0x16da534c20714d1 0x13c25bfc2070876) (w 0x152c2784b818a02 0x14c406a8a7c9707 0x3445104b85886e 0x114c46d4b8781b2)) (q (w 0xe7c3404b898b66 0x10bc5864b8b8bae 0x2e3610f8208961b 0x1ca4338861d07f5) (w 0x18763de86bd0f5a 0x14725c7c431095d 0x134428d4b9189a2 0x3fc2688a2e9727))) (q (q (w 0x262e35e898a945f 0x25c25cac3e1031d 0x1c1c39e4b9781ea 0x3f4500470785fe) (w 0x2e6635d83b69403 0x2e6e20d84950c45 0x2e7621b8a230b71 0x1a025cfc5cf0b65)) (q (w 0xb543154ba18736 0x2e9628586609747 0xcec33e4ba78cfa 0x2eae24980729753) (w 0x15a25d6c4bd0e79 0xef41ad416182c2 0x9c06a800a975f 0x2ece25c88209763)))))))) (q (q (q (q (q (q (q (w 0x1f2a5dac4390a61 0x12dc4104bb7898a 0x2eee1be882e9773 0x9a41bd832303b5) (w 0x2ece5d987ca977b 0x20aa5dccbb91055 0x2642564bb7976e 0x58c0b386ae977f)) (q (w 0xa9415486a89783 0x5940b486ac9787 0x2f1e246860a978b 0x2f261e6837507ed) (w 0x2f2e15282a903b5 0x2e325e6c4711165 0xa725c6c0230526 0x2642584bcf858a))) (q (q (w 0x2f4e28084ec97a3 0x2f563cd820d0541 0xa825ebc041144d 0x16d24d1c29f1346) (w 0x17dc3144bd983f6 0x2a3e2808a8e97b7 0x2f762b687570a35 0x10325bbcb7715a5)) (q (w 0x2f8616c8bdf8732 0x2f8e1f083930811 0x64a546c2d31519 0x1a7c4784be582de) (w 0x2fa61f1876897cf 0x2a525f2c0e717c9 0x66254ac2af0b7a 0x832065c1950196)))) (q (q (q (w 0x2440054beb844a 0x2fbe0fd829897db 0x6440c9827700e5 0xe4c1cc81e284ef) (w 0x2fce0af81a297e3 0x12aa217c42f0835 0x23925fac439012a 0x7941454bf78872)) (q (w 0x2fee23784a897f3 0x2cae4ee8b2b13bd 0x2fe2318c99b0c61 0xcc418a4bf98df2) (w 0x14ac5d8853097fb 0x3006162862897ff 0x2a601cb810a61 0x11342204c0581a6))) (q (q (w 0x3026299852d180f 0x9844c94c0b89ca 0x303e1018360981b 0x16cc2dc82250411) (w 0x274c28085309823 0x16442f84c138872 0x26964d283b2982b 0x16aa60bc4370b71)) (q (w 0x10dc6084c19883a 0x88418b835c9837 0x3076580820b03be 0x264a60fcc030a65) (w 0x19f20f4c1f103d2 0xac43e64c218662 0x309617c86349847 0x18d236ec6dd084d))))) (q (q (q (q (w 0x1be41434c27932e 0x30ae17c83489853 0x2cca616c523095d 0x10dc2db4c2f85aa) (w 0x30ce29384ae9863 0x30d6229844f0a61 0x14cc2968025180d 0x30740118b00980f)) (q (w 0x26964d2828c986f 0x30e601180250b71 0x2a16542844f095d 0x275a61dc5cf0b69) (w 0x123c23f49d783ca 0x30fe2278442987b 0x18ca620c44d0885 0x17643114c438b26))) (q (q (w 0x311e25b8846988b 0x3126045807d0fa1 0x25c249bc9370519 0x7bc49c4c4b8116) (w 0x313e25b8850989b 0x1f3a628cc4710a1 0x12dc4424c538376 0x20d40ae880298ab)) (q (w 0x314e0de8c5298af 0x316643784b710b1 0x211a38cc7190d25 0x1ab43764c5b8116) (w 0x214a121c24318bb 0x96a62fc7dd059a 0x2aba630c29904da 0x2abe14e829900a2)))) (q (q (q (w 0xc52631c4d1123d 0x2aba632c3c90d12 0x45c1b14c67858a 0x9bc3144c698402) (w 0x31b6572843e98d7 0xa62637c59b0b71 0x268a638c2270442 0x26ba639c2a1049a)) (q (w 0x15f440949af8972 0x20fc26287cc98eb 0x216c25b887a98ef 0x20442a487e298f3) (w 0x21fc2a487ee98f7 0x30d661a85e298fb 0x11f623e85750d21 0x165a63fc57d0ffd))) (q (q (w 0x12dc3ed4c818ef2 0x3216262888c9907 0x126a643c20106c5 0x12e43ec4c898b0e) (w 0x323625c87d49917 0x12e43ef4c8f90b6 0x31d663a88809923 0x324e32887b11115)) (q (w 0x307a475c8eb1129 0x1a3412c4c1f8d12 0xf240698c64992b 0x32662c98826992f) (w 0x102264dc4c50f89 0xcc05b4c9d87ae 0x328624b8072993f 0x26be4d78c830fa1)))))) (q (q (q (q (q (w 0xa7a641c39b0819 0x16d2651cc39040a 0x329634686890b42 0x329e0108027053d) (w 0x167e30086850b3d 0x19f433f845314e1 0x105c53886808c03 0x32a630086610a16)) (q (w 0x31c414f805304b5 0x886113822103ba 0xabc638c5bd0c3d 0x32b62e786249957) (w 0x18aa657c5db0c55 0x11842b54cb18596 0x18c631885a49967 0x13c456580070881))) (q (q (w 0x8b422985e4996b 0x8f42f64cb78cf2 0x32ee2eb85b49973 0x32f621f800709d9) (w 0xf9e1f381e107d1 0x22721f4c38b1665 0xe2c1ad4cbf8d2e 0x164c46787be9983)) (q (w 0x210c29f87e6919f 0x33160158bfe9987 0x1a02663c2790c51 0x14f43fc4cc98716) (w 0x15243f64ccb8a76 0x333e06d8316999b 0x21ca320c3310c82 0x2242665cccb199a)))) (q (q (q (w 0x14f442c4ccd88c2 0xcc41ad4cd18fd6 0x18a413c81e299a7 0x335e029829899ab) (w 0xd841ad80d3062d 0x335e66b829e99b3 0xa7a5d7cbaf19b1 0x12ba66dc22b044a)) (q (w 0x10545424cdd987e 0x105423f84ac950b 0x2cc60d58b3099bf 0x10224d8c9b10f89) (w 0xda670c39d07b6 0x14c40a9802b08a2 0x3396027807499c7 0xb4c673c2d903c5))) (q (q (w 0x33ae076815499d3 0x33b639e80830d5d 0x33be589839719d5 0x33c620a84190ab5) (w 0x2eaa547c525151d 0x7245f14bab809e 0x33ce0e68be097c7 0x2f92670c1c919c1)) (q (w 0x9345e74be587ba 0x321e08f8c86979f 0x32aa67ac54f15dd 0x1a7c0e24cab8d2a) (w 0x234e34a88d299ef 0x324a4adc41512b5 0x1a645084c938c9e 0x49400381269423))))) (q (q (q (q (w 0x49e2a78b42824b 0x2a5260fc68f183d 0xf443db4a958d3a 0x1a9c360808c99f3) (w 0x1642b8847e99f7 0x33f60d888128ae3 0x2c02561c0211585 0x19e43124cff8402)) (q (w 0x340e2c985a69a03 0x2faa682c4770959 0x1f82683c02b0b5e 0x342e4338d098972) (w 0x34363e384b91005 0xa6466b826f04b5 0x34461c084069a1f 0xa7a689c4150c29))) (q (q (w 0xd7268ac07703ca 0x1c1054d17865a 0xcb45d78d19862e 0x219c210888a9a37) (w 0x110622085309a3b 0xd8268fcd0f0c51 0x344c2f14d218042 0x348e10186009a27)) (q (w 0x12b2692ccdf0885 0x348c1b04d2780b6 0x34ae02b8aae9a53 0x17962da8ae50bc9) (w 0x34b644585bd1139 0x172a697c097095d 0x87c66c4ae195c2 0x34ce20f84c89a63)))) (q (q (q (w 0x26c4c74425884a 0x19f4198835c9a6b 0x34e616381e29a6f 0x17c2636cc6d0b71) (w 0x10643ca4d3b88c2 0x280c3144d3d882e 0x35060fc835a9a7f 0xe26a1c3cb1291)) (q (w 0x126403a4d4588ae 0x351e1eb81e280eb 0x17e42544d4987b2 0xfa2118c2310c52) (w 0x32541e44d4b85aa 0x168264ac00901a2 0xb6c4dd4d4d8d1a 0x353e08d835c9377))) (q (q (w 0x78a6a8c2030bc9 0xb045994d53860a 0x355e28286609aab 0x2c7a6acc1f91a91) (w 0x1b6c3914d5b84c2 0x35762c98a5e8e47 0x12b25aacb550bc1 0x5643574d5f8522)) (q (w 0x3ec357415b82b6 0x358e168829c9ac3 0x35961ee83050791 0x359e16982d91aa5) (w 0x35a61ed816f0791 0xd726b5c02906c1 0x35b601381fd1aa6 0x34826b7c5270245))))))) (q (q (q (q (q (q (w 0xc143304d218046 0x18443144d71861e 0x35960b98d649ae7 0xd726bacbaf15f9) (w 0x35de18683c901a2 0x18aa6bcc28f0c55 0x4741ae4d139a26 0x35f6101835a9af7)) (q (w 0x354a6bfc0531a4d 0x36061ae836103fe 0x18aa1ddc3bb080d 0x1f045c84d8385b6) (w 0x36165d38cc88f83 0x174c3154d878bb6 0x2fba6c5c2db1b13 0x2e943404d8d858e))) (q (q (w 0xe6c2eb8d8f8cfa 0x364e17c834a9b23 0x36561c2838f03c5 0x365e478874d0949) (w 0x201a6ccc30706b5 0x68c4808d9b82ba 0x2bfe2e78afe9b3b 0x1bc631986f1050d)) (q (w 0xd226cdc16b1b35 0x164c0f78cb91372 0x13ec3c249b985f2 0x111c10d85cd0912) (w 0x16ac2f886370c66 0x8f44dc82870b4e 0x1e3446689290b26 0xd2438589970e1e)))) (q (q (q (w 0x1fb24dcc1ef05f2 0x1ada3f6c10d01fa 0x12c03946b783de 0x3312039c1990326) (w 0x96c14e4cc5800a 0x1ffa6cfc0050046 0x3fc41b4da182be 0x3fc4114da38fce)) (q (w 0x1fc2411c7ed0fca 0x24026d2c1ef01fa 0x369e03e828911ea 0x1292614cc290d25) (w 0x4341a64da98116 0xa1c01f8c0c9b57 0xd942024dad8516 0x36c60ae8b309b5f))) (q (q (w 0xfe26d9c50b121d 0xdb40e24db5855e 0x84c19281da838b 0x36e608c800a9b6f) (w 0x175c5d04dbb822a 0x36fe04586f49b7b 0x19726e0c1a90811 0x1b42c24dc38a16)) (q (w 0x30926e2c193031e 0x5745234c2589a2 0x27143e488509b8f 0x20a40f788828f93) (w 0x2a4a6e4c28b1206 0xb342054dcb86de 0x373e169840a9b9b 0x5ac6e8c07d0345))))) (q (q (q (q (w 0x369e11e8da69ba7 0x33da6eac7131211 0x45c1b04cf786fa 0x37663168cd89baf) (w 0xa1c144801303ed 0x377600b81f49bb7 0x377e2da8cdb0bc9 0x376e35486e31bb5)) (q (w 0x1ee249ac4791269 0x1dc5454de1812a 0x2eb65a48bac9bc7 0x17b24b0c08f12c1) (w 0x26414e4de58f1a 0x2ec623c8bb09bcf 0x1a826f4c1c7016d 0x173c33e4deb82ce))) (q (q (w 0x37be30686289bdb 0x12b265dc1fb1975 0x5744024df18bf2 0x37d64bf85ec9be7) (w 0x2a8a5cccb990d25 0x2fac3154df7837a 0x37e614c829d0046 0x21ba6fdc60314fd)) (q (w 0xf8c0f14dfd896e 0x380603b829e9bff 0xa5a701c33b07d5 0x381e03b8e0583ca) (w 0x248e1db8923034d 0x382632c83950cfd 0x1a82705cccb13f1 0x8cc14d4e0d8212)))) (q (q (q (w 0x383e1668ad88537 0x3846196832b1291 0x284a709c273031d 0x8c5f54e158ec6) (w 0x195627d86549c2f 0x2bd270cc6e30d51 0xbe45234af58c9a 0x16ac22385cc9c37)) (q (w 0x125420d4e1d8b4e 0xd2224ac62912ea 0xd3a70fc37103ce 0x37aa710c28d033e) (w 0x388e3548deb82c6 0x2aa2706c1031c19 0xe542044e2585aa 0x38a615182889c4f))) (q (q (w 0xbb438cc23d0e31 0x18cc32a86369c57 0x1b7c3d385950cab 0x18ca716c6a90d62) (w 0x1ddc0ed85950ca2 0x38c6151828a9c5f 0x38ce04380830d59 0x15b271ac235050d)) (q (w 0x112c2e54e378082 0x172e13282690c3e 0xa2224ac5090929 0x1a7c6fb4e3991ea) (w 0x38ee16886289bef 0x18a431586111611 0x38fe11e83b29c7b 0x3012720c06b0169)))))) (q (q (q (q (q (w 0x303c1ad8cd7194e 0xcc46544ca78406 0x23ec1da4e438c02 0x391e2c986369c8b) (w 0x2f1e1d48bc70bd9 0x392666b825b0531 0x2a725c9c107f5 0x8b45314e4d8226)) (q (w 0x19c427e865294c7 0x2b1c30544fd8cda 0x2b1e6f988368ca7 0x182a6f9c2af0f6d) (w 0x155c3404e4f8f26 0x17c22abc3910baa 0x164c728c7bb0f16 0x39563c38e1c9ca7))) (q (q (w 0x395e196833306b5 0x2f2a72cc08b1201 0x7e466c4e5b9c66 0x378e6f185ee9cbb) (w 0x295a72fc13b0161 0x39861c585cf059e 0x78a731c36f0ff9 0x225a732c3dd07be)) (q (w 0x1b240b64e67898a 0x23d4146416d8d4e 0x26c14f46c9834a 0x39a614f881a91eb) (w 0xa8c03b81e50506 0x39b615b83fa9cd7 0x28ac52d4e6f86d6 0x1c8c1e94a2b821a)))) (q (q (q (w 0x1c8e04c879a87a7 0x32ba738c4b71119 0xb445064e7385ba 0x39de1b386a89ceb) (w 0x5b6042808902d9 0x39e613c82711959 0x1cca73dc07d12e1 0x39f625a84b30a6e)) (q (w 0x32ba73fc09b0541 0x115c01b4e8185b6 0x14ec0af8c6288af 0x1f7c3e387d50fba) (w 0x23060af88c098c7 0x2192741c5d70b6d 0x143c6b84e859896 0x1af4394897c9d0f))) (q (q (w 0x1424229855a92fb 0xa72744c67f0cfa 0x3a361248e8b8586 0x3a3e44b84b710cd) (w 0x2eee4d38bbb0fc9 0x269e4d389c70fd1 0x37b4340850b1ae1 0x22c0d249c78b9e)) (q (w 0xb240fc829e9d23 0x3a561cb867e9d27 0x14663b285190ad1 0x13dc242808719d9) (w 0x15a42b58bf309ae 0x27e44a684490daa 0x57c2be87bb0d26 0x3a5e16e81e299db))))) (q (q (q (q (w 0x33b444c4e9985ae 0x10745c94e9b9022 0x23c428c8a289d3b 0x3a7e0af851993f2) (w 0x1472460c57d1181 0x27e4514875d0ac2 0x17e456b456191e2 0x57c43d45f980b6)) (q (w 0x38545f94ad7901a 0x2fe41b04e158afa 0x14660b5851897f3 0x3a866258c571451) (w 0x2fe2544ca890e79 0x2fe64b8869301ea 0x336274fce9f0ffd 0xf3c0ed4ea383fe))) (q (q (w 0x3a9639d837706f6 0xd82753c8f31ba5 0xa2c1fd81e506ca 0x3aae2e786809d53) (w 0x3ab6434810d1049 0x3902757c6b917e5 0x12142b54e4185ae 0x15ec3dd894d1d63)) (q (w 0x3ad603580b09d67 0x21c44348ced1009 0x3ae66a98a569d6f 0x53a75dc033015d) (w 0x4fc05c4ebd8252 0x14003817c9d7f 0x3b0e0b5881c9d83 0x642762c0210251)))) (q (q (q (w 0xdc0aa4ec780da 0x160407781909d93 0x3b2e076814a8b03 0x28a2766c22519b1) (w 0xe345944ecf820a 0x44636181109653 0x1b0e1c183091a9d 0x3b4634c82af1b95)) (q (w 0x3b3a16ec2dd1b11 0x2f160438e33178a 0x3b3e5e186e303ed 0x37ca386c70d069d) (w 0x8d41444df38d3a 0x3b566b8867e9da7 0x30a276bc4b7107d 0x25dc2d44ed983ca))) (q (q (w 0x3b760f784211db7 0x19fa4bcc6bd12f1 0x3b7276fc3970cb2 0x398c4084edd8546) (w 0x20841b788649cc7 0x3b5e76b88349dc3 0x3b8e2aa80ef029d 0x182a0e0c1c119f1)) (q (w 0x134431b4cf98f22 0x1a7c0e04ee585f2 0x2c4c03180ae8383 0x19646f64ee78276) (w 0x3bae32c867c9dd3 0x1cf2776c4cb0e65 0x21c0cf86af1d66 0x34cc28f4eef8106))))))))) (q (q (q (q (q (q (q (q (w 0x170c5694d338a3a 0x1abc2bc87a50e7a 0x67408289f9178a 0x14ec04380831a66) (w 0x1ef43ac86bd0f56 0x27e40cd8eb0833b 0x1eec4a6819d0af6 0x6c4400419d8a76)) (q (w 0x29b611e8a6c8b87 0x1892569c5351d39 0x119c2b64bc584f2 0x9ac0f14d3382d2) (w 0x3bc60d887fe9d63 0x68a779c1ef1a05 0x322c42f4ef582ba 0x3bde1ce89189917))) (q (q (w 0x3be641e8dd30fb1 0x201c04581b11b39 0x78a77dc83910b6 0x8f43ec4efd85aa) (w 0x6ec3e34eff8f9a 0x7342054f018362 0x3c165f98efa9e07 0x217a783c69b112d)) (q (w 0x2232784c8351206 0x2112785c83f047a 0x2b8c6a74f0d9202 0x7841724ae38236) (w 0x73456d4f0f83be 0x3c46045883495b7 0x20fa4d2c23d1349 0x6c450d4c239846)))) (q (q (q (w 0x3c1678287fe9e27 0x3be443c4f159b3a 0x373e1ec8dce9df3 0x1f1a74fc5191d3d) (w 0x1ae463f857d1ba6 0x1fa263fc8f11d3e 0x1f9a78bc1bd036e 0x3c663f587ef1cb2)) (q (w 0x158629e80ff0ac1 0x78a78dce7b0fa5 0x6ec0db87c505a6 0x6dc0d887e29e3b) (w 0x101c16f81ce9e3f 0x15244324f218812 0x3c9625b8f238fd6 0x72c4d748ad915a))) (q (q (w 0x21fc0b588429e4f 0x3cae2a488429e53 0x31f47918f191cb2 0x1fec2a4889c9e33) (w 0x3c167888f049e5b 0x1f9a797cc7513f1 0x1f40d24f2b9e56 0x3cce25b88969e63)) (q (w 0x1dcc36a8e5910cd 0x399e73387e09e6b 0x3cde3fd853d10e9 0x2a0a79ccdd10fa5) (w 0x72c6414f3b962e 0x72c2064f3d85b2 0x36127a0c2d91e7f 0x77c10f822b15ee))))) (q (q (q (q (w 0x390c1b04af7870e 0x22b6456858e9e87 0x1f12705cc751c15 0x24727a2c1bb036e) (w 0x6fc4014f47870e 0x6fc4064f498fd6 0x3d2425b81bf8fea 0x3d2672b8cd8901b)) (q (w 0x3d2e0d187631965 0x63c0ca851101e1 0x2b661f18ad88a23 0x1ef44b8875911f1) (w 0x27ba7a6c0ff11f3 0x312c4334f4f8396 0x3d4e07f81b71ea3 0x3d367a981b71e99))) (q (q (w 0x20fa7a9cb111991 0x21727aac87b0a32 0x14f47a64c5598aa 0x1eb427f8b769e9b) (w 0x16f446984bf0916 0x28ba7abc9f90f7a 0xac6044f5980fa 0x315a7adc3610a66)) (q (w 0x315e0d281a10116 0x102420382d9039d 0x3d760ee81df07d6 0x2a0c33e854f0bc1) (w 0x22bc77d4f5f8716 0x3d863b986d51e0a 0xf8c2038273032d 0x22b27b2c1cf1ec7)))) (q (q (q (w 0x6627b0cc751ec2 0x3cd477d4f679e4e 0x1dcc36a8f359e0a 0x22727b4cc75115a) (w 0x31d4365876d146a 0x3bec0b5891e9ed7 0x31d47b58f191e0a 0x220248fc1b70256)) (q (w 0x100c7094efb9e1a 0x2fa42024e1387c6 0x219c6df82a31e0b 0x3d40f28d0b0396) (w 0x2a0a786c35d06b6 0x18ee31d86471216 0x16b633e85ad0c95 0x242e29586730b65))) (q (q (w 0x242c29385af1991 0xd7466085ad0c72 0x149c2dc490b8c76 0x16bc2994f1986ae) (w 0x2a0c33e8f1906c2 0x18ec48586450c7a 0x219c0458f148c77 0x242e0db8f0d1ed6)) (q (w 0x2b740458f6b0349 0xd5c68588670bca 0x101a786c1b701ea 0x3d9a5e2c2d5178a) (w 0x22b278cc3e300ca 0x22b663a8f6b1e6a 0x14240f18bc51e32 0x10cc2d7855d0a1a)))))) (q (q (q (q (q (w 0xd84299852d0016 0x19143238a9f1e1a 0x18ec48583090622 0x3d3434388750256) (w 0x14a42dc490b836e 0x16bc3154a9f86aa 0xb542ae85311e1b 0x72c05c4f67959a)) (q (w 0x105400e89af05a6 0x1947b38f190b0a 0x2a7c1b182070016 0x190c48f81e301e2) (w 0x4ac26384e709be 0xe047a6868710ea 0x3daa00ec90b0716 0xb4c04581a515b2))) (q (q (w 0x6dc685886703c6 0x1574285864a953f 0x14cc29684330b62 0x21d4095801d06c6) (w 0xe2c54f80f51e9a 0x76343890b0702 0xf8c20581cb1a15 0x3dac79a858e8b63)) (q (w 0x78c16a85b118ea 0xd442f2852d0a6a 0x3d400e86450c8e 0x242c1c0838b153e) (w 0x6dc7a6868710ea 0xb542a58e3c803b 0x18f40f18a831ebe 0xe2c2d8ca570612)))) (q (q (q (w 0x747a6887504fa 0x2a7c07a8f5a9217 0x9f452b83090c8e 0x747a6868710ea) (w 0x3c9c2054ad99216 0x15741f18e1312ea 0x137c48f81e301e2 0x331476089cb098e)) (q (w 0x9f41b189e5000e 0x747a688750256 0x2b641c08a9f01ea 0x22b248fc6871216) (w 0x26bc16980b70396 0x157420c81e30f2a 0x30246038a0b086a 0x247c32385330a5a))) (q (q (w 0x2b641c08a9f01ea 0x4ac342801d1216 0x6dc7a6868710ea 0x3d747a08d0a803b) (w 0x3cfc7ae4435870e 0x10d400e479585b2 0x5ac440401d8256 0x331c57e4435908a)) (q (w 0x18ec2d848ad85aa 0x3c4c63d45b184fa 0x31d47b589f91e56 0x247e0f18f4f1217) (w 0xd6c4bac4371445 0x3d3443a827d14ae 0x178c5e24a9f803a 0x78c60b8e6716e6))))) (q (q (q (q (w 0x2a7c18483570c8a 0x747a688750b62 0x23642488628953f 0x102256cc2df13fe) (w 0x3d3c0e58c078ed2 0x3c4e5a881a49c27 0x295c21b8e131ed6 0x3c6607a81b704fa)) (q (w 0x2a7c78c8309123d 0x21d40db812b0b62 0x3d47a68687003a 0x247e03e87e08b63) (w 0x12ba54fc43712a9 0x191c5104f198122 0x82c32389d29e4f 0x3cd61ae83611e4e))) (q (q (w 0x3cd27a0cb890a61 0x3d3413e88750b62 0x2b644aa45b1803a 0x16dc3218a7d196e) (w 0xd5413e8437182e 0x1a1443a811f0b62 0x3cd67a68687003a 0x242a7b5c27d12a9)) (q (w 0x65a485c1b70256 0x2c51283e300ca 0x243c289850f03c6 0x21d47b585290c96) (w 0x2a360e58a8c9ed7 0x16744858f6b03c6 0x21d408f811d1e6a 0x1a1c7a680f506a6)))) (q (q (q (w 0x1a142d8838b0702 0x288c1b14f35803a 0x1a14793843715b2 0x279421c8a229e4f) (w 0x2d7c2ae4f6b86c6 0x2b447b586470a5a 0x9f45b98f27186a 0x3cd400e86850256)) (q (w 0x1a1c2d8838b10ea 0x190c46d4b5f9e9a 0x1a14510843716d6 0x331466f855c8c87) (w 0x27940028c13012a 0x2a347974b6b86c6 0x14d4793c1e3198b 0x399c5b586470a5a))) (q (q (w 0x3cd443a8b5f0c86 0x6dc095827d0d0a 0xe0400e86871e9a 0x399a2d8c5b10716) (w 0x38fc42246439d02 0x3cb42c74b5f9122 0x1b344908b5e96d7 0x1dd402e8077034a)) (q (w 0x8942e98a6105da 0x18ac1e5818902fe 0xb6c5b9840d080e 0x1a1412b83871eba) (w 0x1f320bfc27d03ba 0x68403e87d502d6 0x5fc7334a61834a 0x47c08e86430016))))))) (q (q (q (q (q (q (w 0x3d340db80f510ea 0x16c41c38795003a 0x18ac733401d8256 0x741b08225043e) (w 0x16c41c3812b0f2a 0x5fe20c855c803b 0x219a00ec6890039 0xcec57e82a31b7e)) (q (w 0xe2c2e78ded1b0a 0x190e1f08d108b63 0x78455a82e5039e 0x2d7e0db8ea085cb) (w 0x2dce5af8e13135d 0xe2c00e81b70b62 0x11ec46c45b183ca 0x16c479ac00b1d03))) (q (q (w 0x33047a688751af6 0x16c61c5827d14ae 0x316662c85cf1ea5 0x173c5cf85271991) (w 0xa3425b8f0a9ea7 0x22c0d286d11252 0x295c62c8f5310ce 0x16840f2838b04fa)) (q (w 0x255262cc0f51982 0x2444e44f5d804e 0x10dc7ae800b08f2 0x1a4462c88751af6) (w 0x330452b80270b62 0x747a681b704fa 0x32222d8c38b01ea 0x17cc17280630396)))) (q (q (q (w 0x37b40058b0b0bf6 0x1a2c541838b0b72 0xb7c4aa8d0a8be7 0x47c29385f31ebe) (w 0x17ce541827d10ea 0x3c2414484b91dfd 0x31240d286d11252 0x3d7c16f895518b3)) (q (w 0x21d408f85270b72 0x2a0c15185f30b42 0xcb41988afd169e 0x16c40698357062e) (w 0x3d340db812b04fa 0x2daa2d8c0f5003a 0x31d40d286cb0eda 0x342c4338add0116))) (q (q (w 0x3cfa2f9c1b70256 0x17cc6df8f610546 0x1a2c79a8d0b10ce 0x9f41ad8a5703ca) (w 0x16c443a811f023a 0x4ac0db8f4d01ea 0x17ee2fd88d88be7 0x281c2f1896503c5)) (q (w 0x37c2bb8955085a 0x1b143b6812d0b1e 0x37e07a86cf0d96 0x6dc362c8f314c1) (w 0x3cac51f8c7c92cb 0xe0434589651e4e 0x3d40db812b0be6 0x2fa40e745f38b62))))) (q (q (q (q (w 0x1bd41518407081a 0x2b7475049659892 0x3d40db812b12ca 0x9f454f887492cb) (w 0x1852503c0271e9a 0x101c2d7827917f6 0x281c16f8ad10c52 0x79400e869112ca)) (q (w 0x2a7e07a8b7292cb 0x2e24295857311b1 0x2a7c3488875086e 0x9f41ad8a5712ca) (w 0x17cc2d085b11e9a 0x305c43a45f3803a 0x247c0d249658b42 0x152473d87de953f))) (q (q (w 0x78c5468ea096d7 0x23cc54f4b73836e 0x322607a81b717f7 0x1842558a0b0165) (w 0xb4c00584790122 0x2dcc79681e31e4e 0x322443a811d023e 0x6dc09585f30702)) (q (w 0x1862d880f51e9a 0x6dc16f868b0d89 0x11ec00545f381ea 0xb940558e8f095a) (w 0x9f443a811f0be6 0x10246888f4d0256 0x34c18b83571cae 0x17ce0308353003a)))) (q (q (q (w 0x1b1607a81b718b1 0x1dd45b9c1750ae9 0x255421685290016 0x2dac069858f0aee) (w 0x1a4478d811f1192 0x3c8416f86c512ca 0x3d340db812b04fa 0x3444151835301ea)) (q (w 0x34c18b83571cae 0x1a8c48546c5803a 0x72c08f800b16be 0x1b1417288750156) (w 0x395c68884090be6 0x34c1a98357062e 0x9f407a85b100c2 0x18600e8f4d0256))) (q (q (w 0xcb468d85cf1b09 0x2e0c7ad45b18716 0x307401588751446 0xcc41838a831bda) (w 0x2bf416a82df03c6 0xd8413e868b0b62 0x19822f9c38b06ba 0x3d8c2998e890a1e)) (q (w 0x16bc06b80cd01b6 0x73c6c281e3062e 0xd747218ab505ca 0x14ca172c38b06c2) (w 0x16bc43a854b1432 0xcc41838d371506 0x1b161c5835d06c2 0x16bc06d853310e9)))))) (q (q (q (q (q (w 0x390c3628d85062e 0xe2c1ae83610be6 0xe2c69b8d848be7 0x288c62489388d8b) (w 0xcb457e82a305be 0x2cfc003802b062e 0x126a464c1e504fa 0x2c03181e10c26)) (q (w 0x15cc2b78b0b062e 0xd74299853101b6 0x16bc43a86910716 0x232472182e5040e) (w 0xd741b085f30d8a 0x300a172c27d0716 0xc1c43a8a21086e 0x36c51045f386ba))) (q (q (w 0xd742f9831710ea 0xac51145f38d16 0x9f468585f30416 0x1841b08f4d003a) (w 0x36c39385328be7 0x78c18b8875178a 0x17cc16f8407065a 0x4ac7a6801d05ca)) (q (w 0x17ce030835d06c2 0x20dc436823d1851 0x242e23c88d89193 0x261249cc2070016) (w 0x232449c820b186e 0xcb41838d110546 0x82a49cc1e504fa 0x21d400384e51442)))) (q (q (q (w 0x9f43488939062e 0x189249cc35d06c2 0x9e410585330b5e 0x21d41f5800701b6) (w 0x2b74203832d062e 0x17cc49c8d0b05be 0x18413e835d06c2 0x78a2f9cf4d003a)) (q (w 0x17cc1c089399c4a 0x168460b847c9433 0x2d7e61a862a88fb 0x10640f182d508fa) (w 0x14b4226855d0a12 0x2406b80db0a66 0x14ca23ecb0106c6 0xb547b384dd1e1a))) (q (q (w 0x1a442d0812b03c6 0x2dae095838108fa 0xb542988501142d 0x30d40f1802b1396) (w 0x21d423e8b6b0416 0x9f42f983811432 0x3d3400e806105ca 0x2a347b4447d8256)) (q (w 0x20fc480887a8be7 0x23cc3f084c500fa 0x1a2c7978a8d142f 0x78c43a852d0a6a) (w 0x2c041b1830701b6 0x6dc7a6801d00c2 0x72c7b44a1988fa 0x2dae1c08d170812))))) (q (q (q (q (w 0x342c5b585f303c5 0x7403082e508fa 0x17ce09581b71e9a 0x10dc29885fb1711) (w 0xb9434588750be6 0x4ac7a6801d00c2 0x22c43345f388fa 0x140434584f08bf7)) (q (w 0xac43a89cb0a62 0x28642f9820b000e 0x3d3400e806104fa 0x286623e8e8e8be7) (w 0x28645b5c4371e81 0x11f42f988750b42 0x3d3400e806105ca 0x13143f04a198256))) (q (q (w 0x1eb469686709707 0x8f44484bc58f7a 0xa8c6148c59908a 0x1c18b832d080e) (w 0xd741b081e50416 0x2f1444b4c8984fa 0x3cb468bc89d178b 0x17cc50c8c8906ca)) (q (w 0x4ac03082e508fa 0x22e2030c01d1e9a 0x2ec446c42e588f6 0x2e2446d8a7d15de) (w 0x307223ec5e5086e 0x17ce5808c371342 0x1ecc580802b1839 0x28660ef8ea29173)))) (q (q (q (w 0xe1c66c82251b05 0x2bbe00e806103be 0x1f42628f0b0519 0x1a2c34986f90fc2) (w 0x6dc0958795142e 0x77c66c81e515de 0x1860308387003a 0x142c2268f530ab5)) (q (w 0x37b45cf835d1992 0x271e1c589c70b9e 0x342c3478add1e5d 0x2e260458e1495df) (w 0xe040f18cc51a15 0x18434781b715de 0x3d34503896495df 0x2596030801d0d1a))) (q (q (w 0x281e3478ad910e9 0x2bbc5038b9d10e9 0x1a342d08f4d04fa 0x3ae2503c061003a) (w 0x3d425cec38b1a96 0x30d45d14bb181ea 0x295c6178d529747 0x47c06f8a9e986f)) (q (w 0x6dc13e80f51e4e 0x7432f8f4d10ea 0xe0443a81e31746 0x2bbc3478c3706ca) (w 0x3d3413e8a07173a 0x359c1f440df80c2 0x57c42d4a079aa6 0x6940d0808b1006)))))))) (q (q (q (q (q (q (q (w 0x31d42c787730daa 0x3d44d78e130d1e 0x307c4c648038716 0xd842d7830d140e) (w 0x2a7e1c586c506ba 0x163c3b986d51e25 0x305c5118e1318ea 0x200c3478875086e)) (q (w 0x1a342d08a9f01ea 0x2cca401c27d0716 0x3a3a54fcd531ace 0x11f443a4aef81be) (w 0x21d25d1c68d0b42 0x2e8c34685a116d6 0x3d340db880315de 0x200e06f8061003a))) (q (q (w 0x2bbe1c58f4314ad 0x178420b84531635 0xe2c52b83051b0a 0x2a7e54f8a569637) (w 0x2a7c60fc3651a2d 0x200c13e8e671636 0x37e030801d01be 0x200e1c381df1b0d)) (q (w 0x35d254fc68f18e9 0xe1c0ef8af71952 0x101c1ed8a9e986f 0x25c403e87e105b2) (w 0x2a7e4fc838701ea 0x87c644c3bd080d 0xe1c54f836106ba 0x37e0db806101be)))) (q (q (q (w 0x2a7e60b8e810b41 0x3242662cadd1a15 0x33141c081e3151a 0x3c8c0458e1518f6) (w 0x4ac3478c7d036e 0x32462a4868d111e 0x10dc56c89650a61 0x16844e38ccb1922)) (q (w 0x184095868d0d1e 0x259600e80df0a6a 0x129424280450e65 0x3ec0d18531083a) (w 0x3a1404580f501ee 0x150c29a81b71e46 0x15240958ccb0a8e 0x22c46b281e281f7))) (q (q (w 0x12b437e82d5013a 0x178c56887750c56 0x1a3c63e8b431d36 0x1ae43a680fb0d1a) (w 0x25945ce8ccb11e2 0x740db812b04fa 0x37c2a4853500c2 0x22c66fe8cd081f7)) (q (w 0x330432d85af1595 0x19fc6648d5303c6 0x5cc0cb49658716 0x9cc2878513039e) (w 0xfa43308b4f05a6 0x2c4b281e107b2 0x1a3c4588b0f023a 0xfa61c585350cfe))))) (q (q (q (q (w 0x35c455a85131ec9 0x360450383c51d0e 0xe2c33f83e906ba 0x22521f4c53504fa) (w 0x7409583e91e4a 0x3d3406f854900c2 0x141456543e981f6 0x1a3c43a843714fa)) (q (w 0x14c2458c38b0cfe 0x332c5d18965886e 0x7409583e91162 0x3d3406f853500c2) (w 0x2c6c79643e981f6 0x4ac13e80fb07d2 0x3ee06f8061003a 0x7409588031e59))) (q (q (w 0x21921f4c0fb01be 0x47c60284b7153e 0x36041ad8ccb112a 0x77429a81ff1b7a) (w 0x30dc79648b1870e 0x152407d83e91162 0x4ac00e806101be 0x3c440b5885a803b)) (q (w 0x1860d281a10116 0x37fa06fc1cb0325 0x1a1c5e940fb97c6 0x395c1ae85ad0226) (w 0x1b0c59383090cb2 0xa429389f287d3 0x330431e867c8b5b 0x1f12458c1ff0bae)))) (q (q (q (w 0x2d3c0dd8f0101f6 0xf8478f49c78352 0xfa41f549f383c6 0x103413889f301f6) (w 0xfa645881a9169e 0x3cba458c01d0ff5 0x3cba503ca0f0d0e 0x1a1c4588a0701f6)) (q (w 0xb6c16c8e66953f 0x281c1f581c9081a 0x2a7c0ef81dd0ff6 0x1e544f94a07803a) (w 0x102420682710f8a 0x2f8c0f147958352 0x27ca54fcf0113e7 0x6a4204840d04e2))) (q (q (w 0x395c11e8ed89747 0x30de1f5880b0ffe 0xd6c3ec8e2b0f99 0x30dc5d181ff05b2) (w 0xf2c15182710f2a 0x6c40dd8409081a 0x1a1400e8a070352 0x2e8e0e48f04940f)) (q (w 0x101247cc8f91d41 0x4dc3fd4c3787d6 0x3614362833b169e 0x1b162e78ded1992) (w 0x315a563cac71e71 0x3d42d781a516a2 0x1dcc1ae867d0daa 0x163c196833b1cae)))))) (q (q (q (q (q (w 0x3ec1388c7507d6 0x399c0e68b4f081a 0x1a2c00e86c51162 0x2012362ca071432) (w 0xd746a780f50f82 0x203c0f18807065a 0x2d3c20680fb04e2 0x22c436281a90362)) (q (w 0x1b163458a071432 0x1f065f18dff141d 0x20e262bcc491e29 0x36743ffc7ff02be) (w 0x2b1c631807d0346 0x3d41b08c5712ea 0x163c3b986d514c2 0x286413e87c118ea))) (q (q (w 0x281c34587fb0d8a 0xf8c20446c5803a 0x1b140d48f01153e 0x286400e87fb15b6) (w 0x23e443a46c5940e 0xcb41ae8d4f01ea 0x103413887c107d6 0x1fec73381cd0812)) (q (w 0x27cc67e4ac7803a 0x6a4204840d04e2 0x7436287fb158e 0x1b4a362ca071432) (w 0x204c3f0815d00fa 0x1f0456d8ac7908a 0x1fec56d87c11e02 0x318e5038a19003a)))) (q (q (q (w 0x353c46480f511f1 0x395c19681e506ba 0x103415182d307d6 0x1f0473381cd0812) (w 0x1b1400e8c630ff6 0x1f0467e8a071432 0x281c50c801d0ff6 0x232608989f68d8b)) (q (w 0x101a47cc5cf1991 0x374c15186cd0d66 0x5ac11e81bb1b4e 0x31ec5c48f228d67) (w 0x1e543e28add15b2 0x1fcc3f78ccb0d66 0x191c29647958fce 0x21fa4fbc11b1a9e))) (q (q (w 0x20da503c53b18fe 0x21b43e988690d66 0x1f0478089f7140e 0x1a1c6c5879515b6) (w 0x14d447c801d0d0a 0x46c67146b38d8a 0x315c4ba83608f2b 0x23c475b86b90236)) (q (w 0x1f04780827d140e 0x2b6c29a88f91432 0x1b1400e868b0ff6 0x137457147d38d66) (w 0x2c3c566852d006e 0x14ec43a49758236 0x25d4503c89d13ef 0x1a444588adb0f82))))) (q (q (q (q (w 0x1acc50c87d30b42 0x1ace362853511f2 0x2bf23e9ca190f81 0x26ba4bacf0f0676) (w 0x25d466c85af1446 0x9c47014a2384fa 0x2b660e68b15169e 0xc5c01b832f02a1)) (q (w 0x53c28380f29713 0x3ce08d8d4f0a5a 0x31d474f89871ea9 0x36f43fd87c10d0e) (w 0xfa435986c50a6a 0x26cc43543e9803a 0x18ec66485a307d2 0xfaa1f4c6c50a6a))) (q (q (w 0x73458a8b4f05a6 0x1fec3e08b2707d2 0x7436285351b7a 0x3324511867e87d3) (w 0xfa435986c50a6a 0x19fc3fd87c115b2 0x1b1429a801d1b7a 0x72401b8ae287d3)) (q (w 0x137c0ff87950866 0x2c3c29683610a62 0x14ec4d8898d0236 0x103231dc53511d6) (w 0x3d3c0e68be319ce 0x21ae0798a068f2b 0x18ec45881cd0f2a 0x1acc3628535003a)))) (q (q (q (w 0x36c5c4463b87d2 0x2c3c298852d0866 0x14ec4c6811b1a9e 0x286429a88eb1362) (w 0x7343e9886a8867 0xfa431d84330ff6 0x7436285350d66 0x1a2c75387ee87d3)) (q (w 0x743f387c50376 0x78c1988f3a8867 0x31d42d88afd05aa 0x200c3e08a57138e) (w 0x33622d8c6850d16 0x4dc541463b9952 0x77c4ba8aef156a 0x10cc2d886850c76))) (q (q (w 0x16c61f4801d04fa 0x3ec1f5832d14ad 0x2c545a782d905a6 0x9f42d887fb039a) (w 0x1f0207dc3e9003a 0x16c60e4840d05b6 0xd8401580db1839 0x46c6a785310a5a)) (q (w 0x27e429a853b10ea 0x16c47808c75113a 0x10cc13e86850d16 0x82a07dc3e901f6) (w 0x34c420645b18056 0x1ace0e48be3156a 0x1acc780868b142d 0x1a1413e80fb0866))))))) (q (q (q (q (q (q (w 0x77416c8c3681f7 0x346466c443383be 0x2f8c51b86b394ae 0x264435946c5839a) (w 0x1b143e9c43314ae 0x9f445881cd0d0a 0x1f6207dc0fb07d2 0x3cc2362c7cd0e32)) (q (w 0x23c435c86c50376 0xd841ad80f505da 0x283c20683cb043e 0x78a362c7c10392) (w 0x9f452b886b8612 0x3ec3ca86c491d7 0x331c20340fb9162 0x1e560f186c585aa))) (q (q (w 0xfa413e8a570612 0x3d45fd49759cce 0xfac203821f06c2 0x3c044ba81df03ba) (w 0x9c4475497581f6 0x10cc0e68409081a 0xfa407d8975039a 0x3c0456344339162)) (q (w 0x7343e948eb81f6 0x22c421980fb11d6 0x1fea07dc3e904fa 0x3ee00e80fb0712) (w 0x201a1f4c4b710bd 0x2202219ca1b115e 0x1a3c44d881319da 0x1a2444e80fb19c2)))) (q (q (q (w 0x3ea3e9c0fb1162 0xf6c5a748078d12 0x23ae0d48f1f0ff2 0xf5c1ec8af703c5) (w 0x261e5a78b1512eb 0xe244c38a411021 0x1f4c0d481b111d6 0x2fe200ec0fb003a)) (q (w 0x7344f747d380fa 0x101c6248e3091d7 0xef40e6843703ca 0x353c079853106c2) (w 0x14d429d8eb70236 0x1a2434989f90df2 0x29043478c75003a 0x3ce07d88b10712))) (q (q (w 0x261e0ff822b0b69 0xef40158a39080d 0x46c6a7853106c2 0x27e429a853b1d6e) (w 0x290413e868f18ea 0x201c07d88b10712 0xa2200ec01d01e6 0x290478040f39222)) (q (w 0x3ec458801d0712 0xf5c1ec8ce6900f 0x201c4c6c409081a 0x22c41c4801d0352) (w 0x7744d4401d81f6 0x142c293855a81f7 0x22c623c800a900f 0x26463fa853d10dd))))) (q (q (q (q (w 0x26a63f3853d106d 0x26c63f1853d1009 0x2292406c80d13f1 0x123c2b848a587c6) (w 0x15c61178d44891f 0x1f2203ac27b00e9 0xe1469b427b84fa 0x26ce0698c948f93)) (q (w 0x23ba4e3c1df1b21 0x176c73048ef8d3a 0x288e34a8c70942f 0x263251bcf1d1e2d) (w 0x75c2e5498d839a 0x172e1c58d8483af 0x372a563cd0516f1 0xb5c71e4ad98d32))) (q (q (w 0x23060d888c095c7 0x2872577c1371dcd 0x946014af78832 0x9bc0f14b0f9586) (w 0x77c1c38ecc96f3 0x333c7ad4b89986a 0x28bc4404bf986ba 0x107447f8d1c945f)) (q (w 0x30de07f8a1a9807 0x1f6262bc5cf1381 0x318e11e8f0b0562 0x35a2638ccc3106d) (w 0x6cc3e34c7b861a 0x1f40d68bf298ff 0x32463f088811026 0x286a64ac38703c5)))) (q (q (q (w 0xf842024a1b8356 0x287c0d58c7e9953 0x77c11585ca943f 0xcec50b867c8b97) (w 0x78a63fc38b065a 0x7e45d74cc38702 0x101c0ef881b198b 0x1aae1c3801d0d56)) (q (w 0x399a667c30d0015 0x338e2038cd1859a 0x346600e8ced9036 0x34641c48ccb183d) (w 0x206c35585a11aa2 0x14ec41b4c1f803a 0x72c3458e0a906f 0x338c1c481a91cce))) (q (q (w 0x307e00e881b183e 0x21125bac00316e9 0x21d440987fb186e 0x399a671c8f10d72) (w 0x6a46718d19839a 0x2eba671cd4917d2 0x338a698c2031cae 0x206a355cc1f0d56)) (q (w 0x338e1c48c1f9292 0x25e44398ab90ff1 0x78c137829d00ee 0xb3c1b283810c52) (w 0x26ec0d4881b1292 0x743558ce31996 0x206c6628d489573 0x2ae41eb83ff003a)))))) (q (q (q (q (q (w 0x344e6898628998b 0x23043b88c031101 0x1fec42280ff02ba 0x9e468988751026) (w 0x26ac66584010c52 0x1aac55c83ff198a 0x27c118825a8ee3 0x25b414c8cd71a42)) (q (w 0xf841f181e303f2 0x34c420087710396 0xffc00e8cc51036 0x3932118c6ab1572) (w 0xa7c66b83591a42 0x23066f8829c8ee3 0x230404c88c90015 0x344c3b882011a16))) (q (q (w 0x34c4314827907d6 0x18a413c83eb1c22 0x8c40e681c91356 0xffc2008cc51036) (w 0x8c6355801d1572 0xb041638cc30811 0x3252355c2c71a92 0x27a4205840d07b2)) (q (w 0x74118881b0d56 0xb041638cc28d57 0xff41c084088ee3 0xff616082c703c6) (w 0x9b44938ccb1a2d 0x10341f583650712 0x230666889e90816 0xb1c4608771180d)))) (q (q (q (w 0xf8c64a47718582 0x1dc44f4840b081a 0x7440d86ab1182 0x2645ab46ab8462) (w 0x23064f481e28ee3 0x249e7a3881b059e 0x7411886ab16de 0x1aae668881a8463)) (q (w 0x30dc4084ab9803a 0x2dbe43987f91086 0x227466581a91ead 0x8c431688971116) (w 0x2e5c1b14c039a32 0x329c1c38d510c8a 0x300c101829f00ee 0x7440d81a91572))) (q (q (w 0x3d5c4454ab98462 0x332c118862d113a 0x6dc3fd4c03912e 0x24ea601cc03180f) (w 0x335c630493b87c6 0x30de1fe82030816 0x13b45e984171d91 0x2324634864b0d0e)) (q (w 0x102419d83090672 0xe2420682cd058e 0x300c1c4840d128a 0x1a1455c8c370b3a) (w 0x8c400e86891036 0x26ac6638d1289db 0x31c24a2c2cf1292 0x1ae45b789791b3a))))) (q (q (q (q (w 0x1dc16781a911e2 0x18a4137829d16da 0xd941c0838703c6 0x39224bcc2cf128a) (w 0x26ae3158d13044a 0x23c455cc6b91df5 0x1dc4bc88a50352 0x26ac600826f053a)) (q (w 0x1a2440d8687059e 0x8c42768685003a 0xb3c1018d1e92f3 0x744bc86891036) (w 0x25e611884ed0d0a 0x25244a283e31355 0x1a14344881b059e 0x206c1678ca696df))) (q (q (w 0x13b44bc838916de 0xd6a118c01d0462 0x7440d44ed9502 0x2a065cb835c92f3) (w 0x2f4e4b1809b0015 0x9440d48a3b052d 0x3d408f800b081a 0xd8418683050dc2)) (q (w 0x164c2d381e506b6 0x225c448888b1a5a 0x8c43de877d1136 0x10745554c0392f2) (w 0x1dc2c985a5034a 0x22444458d2d0352 0x102c14e889b112e 0x78c1ec82490582)))) (q (q (q (w 0x25e41188bc50a6a 0x1ef43be86930daa 0x300c1c3838106ca 0x2aae3468689113a) (w 0x1ace66c821f0d65 0x130c009864f0db9 0x18cc52f85a70c0a 0x164c51184bb12e2)) (q (w 0x22444458d2d0fc2 0x1e5c28b80f51136 0x6a43de877d0d7a 0x12ee3dd8997112e) (w 0x22444458d2d1a05 0x2c040f284c39136 0xbb418388970976 0x1b8416682a30462))) (q (q (w 0x12ee55587bd0efa 0x169c2238743084d 0x233c516807b1782 0x22143ed883f0b26) (w 0x1ef43be8893111a 0x130c03dca2912e2 0xd741ad80f503ca 0xb3428b81a90976)) (q (w 0x8c43de877d12f2 0x6fc03d44bb9556 0x226c2c9889080f7 0x1ec0dfc5bd0b4e) (w 0x222c1ae81e501ea 0x102419683e11cae 0x1b843de877d0976 0x2aac4bc82cd0a2e)))))))))) (q (q (q (q (q (w 0x16a203dc89d0462 0x7941ab80db1582 0x12ee1968cd9062e 0x164c3de877d09da) (w 0x225c448888b1a5a 0x8c455584071136 0x222c0df88968987 0xd840f287bd0efa)) (q (w 0x8c4261807b0236 0x3d450d407b913a 0x2f141c48f2c837f 0x227403d84c386ca) (w 0x1fec07a895680f7 0x1b0c3f0835d1102 0x1b8416683090d0e 0xbb46e344ed908a))) (q (q (w 0x3cb47ab46059a9e 0x286c0ae8e448dbb 0x1aec36a86050ff6 0x72436e46058d26) (w 0x6a41e586051026 0x2114276840d080e 0x206c34986d50c5a 0x1ec5558231003a)) (q (w 0x262a03dc8971116 0x1ec1c483651e5a 0x1ee44e88971116 0x28d2276cd5f0b3d) (w 0x1f840e687fb18ea 0x1db40d4868b098a 0x1fea302c8970d7a 0x12ec6a7835d037e)))) (q (q (q (w 0x1b543be86050812 0x222c40986930f7a 0x225c6968685108a 0x130c03d8aab0462) (w 0x12ee0ef8e5c837f 0x130e1f182c1080d 0x181644b81cb1705 0xf8c1f08d390d65)) (q (w 0x18163028409081a 0xd941c48f2d0ce1 0x34b435e87ab0c0a 0x1a140df8aab112e) (w 0x11f203dc89d00f6 0x2cdc60b8b6b044a 0x191416385e4837f 0x896101835b194e))) (q (q (w 0x11f61c382c7194d 0x303c54d8099135d 0xa641fe8403059a 0x35442d085fd12b2) (w 0x1ec118820308fa 0x335c54d43fd92f2 0x8941b18c370806 0xff42cd86450d12)) (q (w 0x25e4101847d1aa2 0x2af203dc07b0462 0x2da42f142258a6a 0x18ac689868f0c22) (w 0x3bd440943fd8c52 0xe1c07d4403908a 0x40fb40fb83be 0x84436b89070dca))))) (q (q (q (w 0xedc1468265063e 0x24a411e890314da 0x5ac36686d11242 0x17f60af88128003) (w 0xef41ae46059102 0xe2608d838919c6 0xb3c1fe809712d9 0x32cc43343fd8d1a)) (q (w 0xff444888f10eca 0x22043028389039e 0x1a3c346827d18ea 0xe2603d823112f2) (w 0xffc6a483bd1a81 0x27c0b983c887fb 0x31ec100835117a6 0x2de40e58299053a))) (q (q (w 0x252468886290712 0x25e416783fd1376 0x2adc493438980f6 0x25e413e807b0712) (w 0xd545c4862a8713 0x18a44a283fd9a1e 0x1dc5404645859e 0x78c14e8e110702)) (w 0x18a43228aa90bee 0x1ec4bc82cf01f6 0x3ee0d483890462 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,5821333838919515698717910599327758),(1,220453289410566),(14,106115154051119),(35,12175256455500821782571),(48,86446239810705904330080278),(57,544755279439118145865691332752),(58,130302598029450),(61,1117024661936726144),(101,8117414157133615882380),(111,66498041368780108440174737),(121,1771099123350495248398),(125,614091407984006870665631334528),(136,118477903405421912725274630),(146,117659959230615),(147,9187568539678377894089),(173,224852074258438),(176,12765561280206010277917),(182,27203745788116975902408719),(191,1117012018358452376),(198,121508719665298),(206,316949224269422262507725512719),(223,74962330121229603585056975),(224,35738087718941),(226,11806492703664571342873),(235,911232676960712175905661231149),(237,222104838832168),(244,31131758528153741401669642),(266,891425031574052344718489616454),(272,1053944579802652841),(274,118207567044691),(280,1117010368285565056),(289,17531121683048928624328710),(315,544755278406032920444406988938),(317,1080969473349263407),(333,792729752825872427),(350,33851841631294956146851856),(366,132506654679185),(368,7084382987553988771984),(370,1058459725174284427),(371,1080969475564880016),(372,8634112159971199967296),(385,34456525915544702910005266),(393,7121280982050149761170),(452,9150620994589655752832),(477,7121285486749288890539),(489,2250764014361208225820),(499,105565801365660),(500,128656685801578),(510,22655974096869602275370412299887513504922763395247),(513,1288131758478589966),(521,220457719136328),(530,31133197554356918801719306),(532,846849518089030855946956030024),(535,1040448076048335047),(537,10552519480646496944150),(538,14631256091),(544,69521204589668203077222534),(555,1049431081818857606),(556,8892371093803075444872),(558,27506161805062804009533446),(561,1292566082363932698),(574,1040437629077020841),(583,128657693171867),(586,132505983983792),(605,8929061902373466005673),(609,869295894897729693),(612,27506272503542194532073478),(630,71335294362919492103053487),(638,931043344366741608341088698420),(648,465519862336850895076083253388),(652,4722780864068981317664),(683,1121523314298642585),(688,576510785921220633),(696,128103306305670),(703,3431499767861029175324),(704,66196547657538609962229900),(705,121510733349021),(707,14832844956),(708,968386083359498375),(719,1062978720112394410),(726,119310837670039),(728,1035937327380496551),(737,105563585773601),(738,13208413748962376736809),(741,9187568525932334817449),(754,9150666051479267508390),(761,599232499886541710892159123602),(764,130305953980587),(765,13824811023),(766,10469728283),(768,9187577558973266985127),(770,14631010331),(782,38690090848689112069111840),(787,1085495067303870637),(792,35063091988392191936053318),(797,616567288431679147526644490420),(800,134704335896755),(801,869295345544593565),(809,4132561606655254822952),(810,112443752355270242096021554),(841,3539072),(848,213856219643910),(849,120410415939723),(850,216055242899462),(851,218254266155014),(852,213308745809960),(853,131954348793902),(854,222652312666118),(855,224851335921670),(856,224853617901608),(858,3449143),(859,31435871654542306642878486),(860,3514655),(861,3547451),(862,3383424),(863,3186959),(865,1094492919233421465),(866,132504104665261),(867,3514649),(868,1734183115005916004366),(869,3383583),(873,70370891874318),(874,3547423),(875,216057524879400),(876,218256548134952),(877,220455571390504),(879,3187043),(880,106114953126063),(881,3186983),(884,3186987),(887,3383599),(888,287236849347309189185243791398),(890,1771099121151471960078),(892,3547439),(894,118761685901447),(896,3186995),(899,207996898847108949220239237138),(900,3088695),(902,16624574905800796888285198),(905,3547447),(908,4722848401019082522671),(909,3039547),(911,13208332681418425950255),(913,932341341543014539),(915,136355079839911),(918,3394597262067920928800),(919,3547457),(920,576491542320398358),(921,3099395317538511470598),(922,3187015),(923,218258695880776),(924,3252597),(925,222656742391880),(926,224306009833544),(927,3318091),(931,7896138818633998917771),(933,38688983926947801589170246),(934,3514703),(935,34457559077345613054541842),(938,3383639),(939,2842967),(940,3449175),(942,3514711),(944,3383643),(945,2842911),(946,3514715),(948,869298643475431581),(949,3210003717241516040217),(951,3514721),(952,129206509232267),(954,9150670556728431042760),(958,3449191),(959,2941056),(962,198467486580808),(964,3383659),(965,3416427),(966,3481963),(970,1085473625417875624),(972,103915594293390),(973,96218677321870),(974,3449203),(976,96718788228419618752167965),(980,4722848418613416312911),(982,3449209),(983,132505983885488),(984,36573880323514957748928556),(985,1035943925054292115),(986,3394610777814538125334),(987,576496490458251296),(988,127007485706375),(989,3408000),(990,3440768),(991,3473536),(992,869295894427836569),(993,2629760),(996,1121523862846480534),(1001,55617339787091063469244433),(1014,117657945169943),(1023,981886983817609243),(1025,9187568552321285021865),(1027,9039881987201338376343),(1030,72543149938081232161833048),(1034,136353267253361),(1041,117659959230487),(1051,963872582959571002),(1077,1094475326778867880),(1103,136355549659256),(1104,1360113478899417105),(1105,2629919),(1106,1085473624679514269),(1107,2941231),(1108,1117019161626460249),(1109,132502896615590),(1110,1121528811319910573),(1111,1288079525166710806),(1112,986402131471908998),(1113,113813010899089),(1114,38688024556625685391785998),(1115,3088705),(1116,599232500034174211926862971030),(1117,119311441690777),(1118,13872496542763753201752),(1119,1035947773545725979),(1120,869291496649851040),(1121,968389932254576791),(1122,13893189647),(1123,576527280542253112),(1124,828762948898070675),(1125,3099395317540793450536),(1126,3481959),(1127,4722884455657577693222),(1128,576527279736946744),(1129,544999334170386520),(1130,13892149319),(1131,100615380738099),(1132,127008023109834),(1133,9150666051479267770566),(1134,113813078196363),(1135,954876934080757899),(1136,113813010735243),(1137,129206509478030),(1138,113812742217863),(1139,1058448728514674830),(1140,11142297321521979711530),(1141,869295894763348113),(1142,113812742398087),(1143,11806425149669892284448),(1144,3506304),(1145,2351232),(1146,932341891634348167),(1147,13892698183),(1148,9187564043225643098295),(1149,101167351095319),(1150,105562780868672),(1151,129207314800838),(1152,1288079525166710798),(1153,11142315338119512449038),(1154,8043712770668483002454),(1156,11437526296992653131814),(1157,1040451924875927691),(1158,113813212414091),(1159,136355885252793),(1160,166578159304718),(1161,157233853964302),(1162,17833685210871661313736710),(1163,1044962122311065775),(1164,1121523864993988761),(1165,55314591967526261657600136),(1166,1085473625417785504),(1167,9664061455),(1168,3416379),(1169,2213875024314650247182),(1170,102814874558598),(1171,8892199938872944361518),(1172,3481903),(1173,1292563883072208918),(1174,2810143),(1175,3247018808627060539418),(1176,2547999),(1177,963870386218524806),(1178,120410415964299),(1179,576486593645559822),(1180,1085496715766038696),(1181,869290946961080477),(1182,1040432131183337622),(1183,1117010367546597430),(1184,1121530462063755417),(1185,986407080079573139),(1187,213310893555784),(1188,1085473625686343855),(1189,34758831188952051322503190),(1190,3416411),(1191,136904834941030),(1192,127008023109774),(1193,118211393167502),(1194,932353986194964614),(1196,1040432130981970062),(1197,1035948325181448397),(1198,85766269542459),(1199,13208413754460270542886),(1200,842269899086766219),(1201,932347939015483531),(1202,1040450275608486038),(1203,972895731307430035),(1204,118211795427475),(1205,134702658117778),(1206,869295345141883022),(1207,1035930179346415643),(1208,70370891841550),(1209,842274297670213779),(1210,9187347847351838892209),(1211,16174678121),(1212,106115154428032),(1213,1116994424628682904),(1214,4722659247634904252433),(1215,16174678125),(1216,132502963200105),(1217,132503567728809),(1218,118211392684167),(1219,1040455771018895529),(1220,8486484158686758821927),(1222,869297544768987281),(1223,113809588076679),(1224,1080981568514555993),(1225,1918659564040838266886),(1226,32340684347767820887670790),(1227,3416435),(1228,11142315338119445266446),(1229,3039591),(1230,1630414672786972770),(1231,828762947891413043),(1232,113810661818503),(1233,8633913992245169733770),(1234,32340979549720044529565710),(1235,1116998270905163831),(1236,963872585039945786),(1237,614091105900292554434501009580),(1238,1058466322848465038),(1239,16107815056),(1240,963856092365529116),(1241,6936818040514165268627),(1242,118211393175753),(1243,11585073225236054728730),(1244,2434173912501107104681488659439663),(1246,58336906516558436010918024),(1247,13355960682153647882282),(1248,16175136817),(1249,1080959577744744497),(1250,1080943079768596527),(1251,1121529363625943209),(1252,1040449725315760270),(1253,118211594215559),(1254,121510599164104),(1255,8855301946026721869968),(1256,1117025214578606280),(1257,968389382498336903),(1258,119311240364231),(1259,100615380688935),(1260,7084387452663326171179),(1261,121510196502728),(1262,1121529363693240532),(1263,9187577558973267247304),(1264,1121515066820534441),(1265,1914089222441615402),(1266,8486326530506415587462),(1267,106115221422129),(1268,106115020226720),(1269,58337054090517623562469515),(1270,136905573728361),(1271,106115221528736),(1272,1572993),(1273,869289297358069913),(1274,1288077324331466777),(1275,14362288217),(1276,70374918914080),(1277,576511335945879578),(1278,10551947485560401297437),(1279,8634116677871190270156),(1280,2066283061724913541134),(1281,130307833176236),(1282,7505387856700126030729720984199195),(1283,16644751449),(1284,1085497268139204777),(1285,109412682498185),(1286,136905372786864),(1287,869298094524833945),(1288,931027632500050764523907579929),(1289,12765628834750780792861),(1290,132506856521949),(1291,75264524651099022461124785),(1292,8929264565456276480169),(1294,1053962173465329862),(1295,85772108693537),(1296,1040449725517127830),(1297,13577348635934797389872),(1298,13892804747),(1299,32039412254177976394006534),(1300,70370891874326),(1301,3209985700644520198170),(1303,65890700316498841330458638),(1304,1085494518957400233),(1305,224306009858124),(1307,810745250981281825),(1308,1035925232752582790),(1309,78623671582742),(1310,576509136654090262),(1311,576510784042172438),(1312,869297544769020057),(1313,55616491349509745386070151),(1314,576509136654090295),(1315,576493741612089370),(1316,576493191252230170),(1317,8486475169637500305608),(1318,13893189767),(1319,1121530462130856089),(1320,1950088878576943126),(1321,136904768421977),(1322,1035945575932575944),(1323,8486331036855090659496),(1324,576510784042319914),(1325,1288077325875019802),(1326,4317051569790144544820),(1327,13208413754460270772294),(1328,86446239720610822038487062),(1329,1040455771153162409),(1330,1121523315976364201),(1331,8560329705974331457736),(1332,1040455772629557383),(1333,1121530463808970968),(1334,11585037213481465954351),(1335,1058472370632253645),(1336,1080992019110232231),(1337,1558296054712582203),(1338,74961333870937287085834423),(1339,1121530461929537689),(1340,1396163716999209010),(1341,106114683740217),(1342,1040450275608510671),(1343,136905372827879),(1345,1121530462130938039),(1346,1085496166949920910),(1347,224855966539786),(1348,708127999707209452966299942922),(1349,13892698187),(1350,106114483200145),(1351,119861331779735),(1352,1053937981860438159),(1353,576496490189815840),(1354,299615645461891771489036132384),(1355,186368428949510),(1356,1121528814071767261),(1357,118209782145162),(1358,828762948696940713),(1359,7121217923957040218145),(1360,106115489857593),(1361,576496490458316832),(1362,8486466158039527440518),(1363,579425459663930110101102878920),(1366,1540278906819895321),(1367,792729753094414482),(1368,33853797224871843798024232),(1369,127008090284239),(1370,72542670448848202592682128),(1371,1085473625619144864),(1372,1932164099391881230),(1373,30830486416546749686562822),(1375,1085496718383251629),(1377,118211594018951),(1378,14462706768234112671750),(1379,108207753172554966517997666),(1380,4722848418613416288315),(1381,8929206035155875692742),(1382,1085494518957662409),(1383,1842015679511912458),(1384,132506721984657),(1385,12618550336945597931607),(1386,972895730301067417),(1387,1080983767806246939),(1388,544971292731113504),(1389,1085473625417654417),(1390,1085473625417687185),(1391,7564079388915934544008),(1392,36271648864101102147436584),(1393,1121528812594897041),(1394,127008761258150),(1395,1040450275608019079),(1396,1089975025887764626),(1397,63475173277808086433841299),(1398,12618036865563303231567),(1399,616559730283776518244101374091),(1400,132506856513737),(1401,118761684885527),(1402,1666466566462398514),(1403,1053962173868007622),(1404,32038452888361113923944458),(1405,13651113095329265180691),(1406,1121502422705299632),(1407,75264524642109965081100456),(1408,8929061901822569136274),(1409,1121523315238314134),(1410,132506923630797),(1411,1540294300318351379),(1412,1121528814004502732),(1413,136903762043084),(1414,1121523315976560841),(1415,73148055835457595490033799),(1416,8560329705974532849870),(1417,136903761952921),(1418,1121502421899804825),(1419,119305602301984),(1420,1121529364297220297),(1421,5050919226832315608065118324506792),(1422,1121523865061171353),(1423,17531343052985563827470346),(1424,576524531696156754),(1425,842273746773524627),(1426,1612416766616059942),(1427,1121529912375042229),(1428,65288746528717261354746001),(1429,75264561576132710451806408),(1430,75264229494205337832972438),(1431,38689869442725882091987023),(1432,1288059731944095769),(1433,869297544769175725),(1434,129206509478086),(1435,1044962122311327951),(1436,1058472920455176397),(1437,13208386729564038815814),(1438,1121515068766748853),(1439,9187564044322335940742),(1440,120410416398475),(1441,8929206035155875651785),(1442,127007486197961),(1443,64383048328715367900954771),(1444,1842034374364004401),(1445,1288077325875019790),(1446,1612398074985767010),(1447,1121502422705299616),(1448,13893156879),(1449,121510599155912),(1450,8855486620551492485288),(1451,129206508961931),(1452,1094493471136735379),(1453,132506856521931),(1454,9187564043225576104141),(1455,74962293182696660443398294),(1456,1121528814071611596),(1457,136354006221005),(1458,1288112512663248928),(1459,10551947485560669921312),(1461,74962256293718162583183510),(1462,1067459226371465376),(1463,74962367019220798660870190),(1464,113812742193227),(1465,8117553796212875042955),(1466,17531416866987303042629638),(1467,7626502960197297506168624367894600),(1468,130304208887976),(1469,544759813907237043329574289551),(1470,83021718093850),(1471,1044962121035997319),(1472,1089990971155439762),(1473,1179761),(1474,1040450275608486035),(1475,1040449725315375251),(1477,1121523315305160857),(1478,100067437764751),(1479,113812943519879),(1480,12618090910408166268950),(1481,12618090910408166268998),(1482,58337349238422802915295372),(1483,83021718093838),(1484,576493741612023834),(1485,1085495068377907400),(1486,616566985831122729758635704488),(1487,1121528813870399686),(1488,1121523865061171369),(1489,7121271971551621914777),(1490,134706416525492),(1491,9187568547375093317812),(1492,1121523863249158325),(1493,111611974123661),(1494,4169342502613838889009),(1495,8929075413172348158118),(1496,927824544956538912),(1497,113261912653878),(1498,972895730904776839),(1499,131953610326070),(1500,131955221250102),(1501,1116992773347090489),(1502,14905514207039975825465),(1503,113813010899083),(1504,224854087524358),(1505,1747432393037717551),(1506,74962256289160680576843832),(1507,7383693398171521643463519716663340),(1508,96718788228419618550841369),(1509,1819489987075645487),(1510,1058459725644292241),(1511,1085496714558021774),(1512,932356186829086859),(1514,8486322025257252274310),(1515,32039412254177976394047494),(1516,1044962122311000233),(1517,132506923172011),(1518,27506309415048039130251290),(1519,869291496448458905),(1520,869287647553724561),(1521,106115020071065),(1522,8117409665079062012051),(1523,3506241),(1524,106115557032093),(1525,1049465169229701254),(1526,932325396946477190),(1527,1040428282691272873),(1528,106115288629401),(1529,1288079523354746894),(1530,968387732895309959),(1531,118211392708743),(1532,4908912641489139218137072927146134),(1533,648588718239907862),(1534,1103514961828012178),(1535,972895730300936330),(1536,132506990272685),(1538,98416425255046),(1539,1245217),(1540,8486470663288824971398),(1541,69521315270132641979064454),(1542,18438037404183536125165574),(1543,1040432681274695830),(1544,8523413684433464967302),(1545,968391031765778567),(1546,1630427866859126826),(1547,1040455773166624934),(1548,1612398074918617126),(1549,69823804979453883109982342),(1550,599232499111764944048062873734),(1551,1085473625686343726),(1552,1121523862913589427),(1553,8855274904080005603375),(1554,111829918476942290041921591),(1555,1878064824006098994),(1556,576487143736950822),(1557,11437499272096421175334),(1558,977399330801049742),(1559,1085473625619234989),(1560,1044962121573064870),(1561,977399330532155534),(1562,9150634525731381903510),(1564,127008760782983),(1565,1121528813870399654),(1566,1053963823470960778),(1567,1049465171377447046),(1568,1035947225669755014),(1569,13651113095330943262770),(1570,136905372827849),(1571,113262583488576),(1572,113259361722383),(1573,576504186167099414),(1574,4722830383871055749134),(1575,131954280882240),(1576,131955221332032),(1577,12886081569),(1578,131956832059494),(1579,136905372786737),(1580,128655343083563),(1581,927847080649941007),(1582,164378196393990),(1583,8929021365024385925136),(1585,594281947880267333963476230187),(1586,56826413423925238221193362),(1587,8892118868581959295122),(1589,132502963724459),(1590,8523413693231168536710),(1591,1094503917571063974),(1593,6862977020473640075402),(1594,14631010397),(1595,131953878761530),(1596,131956026753114),(1598,1117012564556595289),(1599,75264524470952838343073969),(1600,224308023312483),(1601,1121502421899878560),(1602,131957099675665),(1603,968374537145409671),(1604,869297544769200304),(1605,128656686055530),(1606,119856431841359),(1607,119860593033306),(1608,1288149350665551919),(1609,69517699266891400625094700),(1611,56826413423925238221193367),(1612,8486321992267675230262),(1613,83572548313112),(1614,869297544769216672),(1615,6494015110253986848910),(1616,995390085313699978),(1617,1040455770549117063),(1618,127558852501670),(1619,1040432681274704047),(1620,7121271974300937879709),(1621,111225640025577860217970735),(1622,1121528814205984944),(1623,136905372336297),(1624,132506721837225),(1625,12765628834750780792858),(1626,4908912642396202648349303235002568),(1627,131957033476281),(1628,13355929156955920621615),(1629,1121523315976298665),(1630,65894353330339971014918343),(1631,2031745),(1632,1121502422369714342),(1636,1121523865061171383),(1637,136353804386393),(1638,128648968003659),(1639,842273747645841542),(1641,1103483076057931942),(1642,1085471426126151848),(1643,96768768655499),(1645,128104850071694),(1646,8597218683924583137414),(1647,8634058125027780444298),(1648,1121502422637977753),(1650,918845935957803149),(1651,869293696008683665),(1652,106114953126033),(1653,65288783476248604570755208),(1654,1080970026058973230),(1655,75263159357832243644145800),(1656,119311374590104),(1657,106114214731921),(1658,9187568546825404866761),(1659,1441218405574606873),(1660,1783487032405360684),(1661,23575750664013640577925126),(1662,1277985),(1663,73146875099735434166681735),(1664,9187564045974489211056),(1665,13208386729564038815782),(1666,129207314800782),(1667,128106460790951),(1668,1179727),(1669,1687696),(1670,113260167823388),(1671,8744810635517526139046),(1672,869298094457921712),(1673,74962293200719305290121384),(1674,96768767614991),(1677,4908912633630383511871285630451880),(1678,126457662332999),(1679,8892384588107202551974),(1680,101167351849095),(1681,75264635363083714307678375),(1682,4746653365566915461945481910894726),(1683,113810930253963),(1684,75264635363083714307678358),(1685,792729752087707787),(1686,136354877808745),(1687,113812742463633),(1689,1558304301049856011),(1690,113811198763143),(1693,13355924648408021327914),(1694,1117025214444388565),(1695,1085496167889240236),(1697,1085473625417834557),(1699,869298644482097320),(1700,106115557187752),(1701,9187564022332975931565),(1702,16242204859),(1703,968375087236792473),(1704,74962256293718160435437736),(1705,842273747646120104),(1706,869297544769167533),(1707,134706416476340),(1708,7121294495598079500455),(1709,18438258805648117498970122),(1710,108203325485551235583762502),(1712,1841985993033531402),(1713,1085463728873414798),(1714,6899906541816393212043),(1715,7121285486199533084817),(1717,896317493198766215),(1718,6899911046515666509959),(1719,8006783227888810475654),(1720,1103498469489172659),(1721,132504909906093),(1723,6936818046012461760659),(1724,1085495065290563751),(1725,968375087236792467),(1726,1040432681274720431),(1727,13892935819),(1728,8523238036351483216022),(1729,132506721984681),(1732,132506654736553),(1733,132506654875817),(1734,1040437628540108969),(1735,1121529363692978356),(1737,11437499272096421175318),(1738,136901614297260),(1739,576504187979350030),(1740,828762948898177171),(1741,119857236893723),(1742,10552519480646496944142),(1743,70729023428980979902242951),(1744,837755298705260571),(1745,963872585039691799),(1746,8486186851289478258711),(1748,1504245711217672239),(1749,1396163716999208998),(1750,6125438744705404038538038238920710),(1751,869298093987987513),(1752,1288061932712206361),(1753,136355885293753),(1754,96718788444595699669393440),(1755,1819518574713471015),(1756,968358042658816138),(1757,118207768879242),(1758,1121523315305357481),(1759,2914801762269296590870),(1760,106115490054177),(1761,136355885498585),(1762,539805937133561809179447034001),(1764,747786514375139103323181146126),(1766,869298093920878737),(1767,869297544030847121),(1768,1288055334098911249),(1770,15975425339125202829350),(1771,828762947891437703),(1772,6863017558368784269427),(1773,6125540256393235927987932551790632),(1774,10847144907794660253719),(1775,74962256293718159898493070),(1776,127007485730951),(1777,13356375013869389955087),(1778,1914089222441812010),(1779,932341891634380939),(1780,6493961063209630810248),(1781,213858971246598),(1782,1121530463808970936),(1783,132506923409584),(1785,508942496047685664),(1786,13356528173640116355114),(1787,4362567736),(1788,8892366571509669814442),(1789,136905372786797),(1792,96768768655375),(1794,792729753094307879),(1795,792729753093464079),(1796,1121529912375124149),(1798,213858702778378),(1799,869298093920854161),(1800,1085473625216540847),(1803,1049465169229701263),(1804,162181455118376),(1805,4722884429816101527578),(1806,891425031574052344718489354278),(1807,11437526291494759424041),(1808,767614100285683728870908674075),(1809,2176950012070290743302),(1810,132506923311277),(1811,1121502422705283232),(1812,1360184397399408654),(1814,7504788693721075031186426613301288),(1815,8195009592078595304595239553302568),(1817,222654258888719),(1818,11142099159290017587238),(1819,12765556771654822125579),(1820,1292559484488859662),(1821,132506990272657),(1822,1121528812594921645),(1823,11585037196439035723823),(1824,8892109854235006476430),(1825,75264561576132708304052391),(1827,13651108587333000773682),(1828,8633913992795529773222),(1829,96722957944719348637040672),(1831,1837530227933806636),(1832,576519582752784426),(1833,4722884455657577725994),(1834,1010267275345448851108805279782),(1835,103916131229862),(1836,10551947481162623344672),(1837,2398310943704054120463),(1839,65590129361330985631858828),(1841,9150404801458388541468),(1842,103916399558813),(1843,1966224),(1844,96768164479022),(1845,3288653839),(1846,96718788228417968478093329),(1847,96718788228417418722279441),(1848,131957099675727),(1849,136905372278929),(1850,1121528813869981841),(1851,14314966166514163875880),(1852,1121528813870096557),(1854,3283912301719798759430),(1855,932341341542989959),(1857,1121523314097201318),(1859,1103503417291497651),(1860,9187577548526832779416),(1861,788225053955334286),(1862,842269349196734606),(1863,1966286),(1864,1288072927291637782),(1865,824254950418817166),(1866,1121530462130839705),(1867,1085466478122467473),(1868,132503232192657),(1870,12618469225971206258775),(1874,299606879753503327853501440057),(1876,53175245572228331539964286925090848782),(1877,1121528813870317752),(1878,981902378725490711),(1879,1932094270068727822),(1880,98967926169768),(1881,70374851715098),(1882,6383294111765278867592),(1885,53198971783200660266270860),(1886,4381530368342877992106098368331910),(1887,55919313131750608111542412),(1888,119859250946183),(1889,837769592356388891),(1890,963870385950048399),(1891,66498483964537087903039633),(1893,55617266144289887205113992),(1895,2068966728099994729561739118305286),(1896,4464621008333423632416),(1897,11142099159290017587214),(1898,75263602219316446341030067),(1899,131955221282874),(1901,13208954221050171277350),(1902,886437909709385194021698543663),(1903,1121529912375025817),(1904,9150512902143969075257),(1905,75263491412736369298186390),(1906,111829881506892948957519927),(1908,9187573055923462537397),(1909,1121529913448792245),(1910,284752506234715910802440798214),(1911,316940156218830872584342618127),(1912,102265050841121),(1913,108203104088588605979025455),(1914,1288061931168702478),(1915,1121523864994062489),(1916,708172432675303137889025908768),(1917,1288149352677900302),(1918,1085473625149415592),(1920,10470162465),(1921,869298093987930257),(1923,1966209),(1925,8855491099955487432747),(1927,1080963428250927248),(1928,927843781712404495),(1931,12886147105),(1932,113812742217867),(1935,10470228001),(1937,1117005967486820430),(1940,1117012566838542363),(1941,1116994972370542650),(1942,16644243545),(1943,981870489264390176),(1945,1966159),(1947,14362542169),(1950,1121502421430018193),(1954,10201727009),(1956,8929075414271926919334),(1957,32342160285471891928596494),(1959,869295894763380881),(1963,38690090853206458142228512),(1964,284753715345052492021656395793),(1969,66498041350774506225090708)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2526713,get4 s2526713 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2526713 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26ac60083fd0985 0xe1c25d43fd859e 0x183c32181e28987 0x130c31480fb07fa) (w 0x25e416782310712 0x2db449340fb80f6 0xb3c13e862901f6 0x2d7a07dc07b12f2)) (q (w 0xe1c6008d0f06aa 0x1a143448b6f1356 0xb3c13e823101f6 0x18a207dc07b12f2) (w 0x329c1c0823196f2 0x3ec101829908fa 0x1ee03d8979059e 0x126a07dca9d14ad))) (q (q (w 0x8cc1d9406980d2 0x14ec43743558796 0x20dc4214381912a 0xe26163840c870f) (w 0x16aa1fec6510f61 0x131c20e863713ae 0x268a23ec52d0a62 0xc346bd44c383ca)) (q (w 0x191616c84048c87 0xa72359c59308f9 0x335a368c4ad00b6 0xc446bd46dd83f2) (w 0x241e7968bc4906f 0x2a52493c11d1285 0x17c0e8494386fa 0x82a0e8c0b70166)))) (q (q (q (w 0x62405942238446 0xdf43fd4189816e 0x3494257494590ae 0x241e4a2890692af) (w 0x2516186811d13c9 0x232a483c07b120d 0x234c511864f0c0e 0x1a34445889b1122)) (q (w 0xdec1bb84bd097e 0xabc35e8bc50f2e 0x225c03d88571036 0x1edc1e583c89317) (w 0x1c8c74682a31aa6 0x23c4338963144a 0x1ec42b8b83096e 0xd945e249bb84a2))) (q (q (w 0x262c4dd800b12e6 0x1ec42b81bd120e 0x46c3594973912e 0x226c4fb88910d67) (w 0x265c29a868d1116 0x25cc3de877d0f76 0x1eda4b9c689120e 0x1cf40ed8b49079e)) (q (w 0x222c46984ff0e76 0xdec1bb84bd097e 0x21140de8bc513f2 0x225c03d897310ae) (w 0xd8c06d8b0091a7 0x1df44af888a9317 0x794298841d0f7a 0x46c29a852d1316))))) (q (q (q (q (w 0x234c483853b10ea 0x2d5a4b9c89712e6 0x191c1b149bb8122 0x1ef43be895f03ca) (w 0x14b4298841d1116 0x14d429d88750236 0x225c483897311a6 0x20ec51f887691a7)) (q (w 0x20d451f885a920f 0x3840e3814a92e7 0x14ec296887493af 0x88c0594a1b8a6a) (w 0x3440054a239472 0x3cac4578c7c945b 0x63a51ac0f50236 0x23dc5ee4a39838e))) (q (q (w 0x170a540c4ad08b6 0x6f442345c3837a 0x2a760de884c952b 0x1b0425a84c10119) (w 0x41435786a70e7a 0xf3c3d846c18022 0xdf467b8bc911a2 0xfea554c6bd0e52)) (q (w 0x28c26087b71d4a 0x2d0a051c6bd0e52 0x25a445d841b16b2 0x234e469889c8983) (w 0x78a555c0c30ad9 0x2643514abd8636 0x2d0e1e786b09583 0x1d944fc82250ad1)))) (q (q (q (w 0x50c1d2422591e2 0xd8c06e81f9066a 0xc44273883716b2 0x3d41124143823a) (w 0x3d446b42259452 0xe965148df7148e 0x65a46bcdb30c95 0x14042204b498a26)) (q (w 0x1cca220c4f1082e 0x2e4c0858105083e 0x1d7444d841f9722 0x1dbc2c7857b0af2) (w 0x11143994b5791e2 0x2e445c9810b020a 0x15e43ae8b57110e 0x23c43b7858f0af6))) (q (q (w 0x2d5e01d89f710ea 0x202a5afc8810d12 0x1f8c404880f0d66 0x89429a854902be) (w 0x1df43ce8c7513f2 0x2da65af868d0f7a 0x12bc256842d0ee9 0x25f41b287d28eeb)) (q (w 0x2443ba47d3855a 0x8dc67c497d8fc2 0x12d42f585f10e6e 0x164c4be886708c2) (w 0x222c3dd878b0c2e 0x215c3e988911136 0x206c4fc85790af6 0x1dd4791497d80f6)))))) (q (q (q (q (q (w 0x46c4b88c4b00ee 0x1df42c9847d01ea 0x224429a87bd0f3a 0xf7c281819688fb) (w 0x2ca46a984f10a0e 0x46c0e389e50a5a 0x1f743fb877580be 0x1dd43eb4b6d8012)) (q (w 0x1f4c5b6847d1152 0x25f429a854910ae 0x24469807b1036 0x358a23ecb6916be) (w 0xb140f14775811e 0x342c4b187230fa7 0x1c8e12887751aca 0x214c42786b30fd1))) (q (q (w 0x1c8c46948a9909a 0x1a243468b6908fa 0x2514005447d9102 0x111432887068e47) (w 0x146c05d8b210c6e 0x222c005859309a2 0x15ec44888751136 0x23c43ae89f90af2)) (q (w 0x1c1e4fb87bd0f3a 0x134472349458682 0x1c8c1d3894492fb 0x1c1a391c68d08fa) (w 0xd041d3847d0d1a 0xfec13283f68e0f 0x1ca42bd889b1926 0x1af44fc88d1118e)))) (q (q (q (w 0x213a5afc857128b 0x2da64268853119e 0x10745b487c31c95 0x7945af85350a62) (w 0x190c1b2811d1646 0x47459181f9186a 0x1c8c34687070016 0x1a2423e88d300f6)) (q (w 0x158c5cc447d9102 0x32e42f8865304d2 0x222c1bb837b0b26 0x226c5af889110ae) (w 0x1eec3c5884518b2 0x20ca2b1c9f90af6 0x5ac3f34707947e 0x46c3838a1116fa))) (q (q (w 0x1ca43de87ad01ea 0x1ec60e87078d7a 0x3072391c00911a6 0x1ae45ab8723146a) (w 0x1c8e23e800911e2 0x221c28f84250a39 0x3d451f44259722 0x30223e1cc1d108a)) (q (w 0x243e144418882 0x1b0636089008f87 0x1d7435c841f1082 0x27e42bd857911e2) (w 0x20ea508c27d0076 0x15ec2128a110d82 0x27e435c875d0af2 0x14ec13e803b11e2))))) (q (q (q (q (w 0x233c404442590ea 0xcbc0cb880b101e 0xf2c1b2835d062e 0xa8c5b487b707f6) (w 0x12bc14e804f083a 0x2646bf81e5095a 0x15f438384411602 0x109400489f90aee)) (q (w 0x1b4218bc6bd0e52 0x16a433483fb0546 0x1af439487bd0efa 0xdec73646698132) (w 0x1afc358808d0d83 0x251c39e83cf079a 0x240475983a50022 0x19a441d890702d6))) (q (q (w 0x2c0420e849d03ca 0x28d429888a90882 0x14d42a485410a8a 0x1df43ce8729062e) (w 0x23c43de86bd0d72 0x109413e803b0012 0x1c8c03d88d308fa 0xc5e0ea8192811b)) (q (w 0x28a212c7711a15 0x1f8477d85790af6 0x27e435c8857108a 0x1dd421240a391e2) (w 0x1c8c0468255084b 0x67477d408d91a6 0x23c435c862d033b 0x1526445881b10ea)))) (q (q (q (w 0xbb4334ca6d1121 0x2aa43fd811b13ca 0x21142bd857910ae 0x206c34986bb13f2) (w 0x279235fc07b08fa 0x152451a8a1b0c8e 0x11f447886b9011a 0x1b4435f888a8da3)) (q (w 0x1afe23e808d0a92 0x3bec51f80c11ddd 0x1aec47886b90cd2 0x71c3fd46698d26) (w 0xb4402f8aa9016a 0x15e42bd8c75011e 0x222c42b89f90146 0x1ac41bd84fc8da3))) (q (q (w 0xf3c1e687a30f62 0x3acc1d284130e7a 0x215c3de816b0f5a 0x1b442a085451116) (w 0x1afc316807b108a 0x1a14046847d11a6 0xb2c36e408d811a 0x234c30b8562874b)) (q (w 0x104e23e881b00f6 0x28d429888b91435 0x14d429d887509fb 0x11f447886b90826) (w 0x152623e85490827 0xc443d988d716b1 0x15242b1c00b106e 0x104e209859d011a))))))) (q (q (q (q (q (q (w 0x2f2c35880771da5 0xdec257873d0e76 0x10742228d1d06ee 0x211442b8b93128a) (w 0x1be42bc857b1136 0x23c434989f90eba 0x275c05145498a76 0x1fec63a83610446)) (q (w 0x15e42bd88451552 0xd9442b888b13f2 0x2c42b811d128a 0x88e40d854910ea) (w 0x21d447886b909f9 0x14d403d881b0a92 0x1ec23e808d0446 0x2742111c4130d0a))) (q (q (w 0x287425484150922 0x12bc04b80a28827 0x226c5c9841d1a3a 0x21d429d88f10eba) (w 0x13f603d847d0446 0x78c61a82d10c4d 0x2fe425d80a30982 0x25143fd83651192)) (q (w 0x15ec44588571552 0x1ec42289f90af2 0xdec33844c1823a 0x15263288c930d62) (w 0x13f446984c10015 0x130623e808d0446 0x20f40f182c5157d 0x210479588cf0706)))) (q (q (q (w 0x1ec2313c41d1076 0xfdc13283ab1d66 0x18d4179885707f6 0x1ca42a085a90cce) (w 0x1ef43ce877d0d7a 0x14c420e807b1116 0x226c1b2811d0a6a 0x7940fc87270c4e)) (q (w 0x131c06d898b1af6 0x130429a8a1b0a62 0x11f427e800b023a 0x13064698223011a) (w 0x71c03b8e4103c5 0x28c77d8383071a 0x2aa43fd811306ba 0x1ae42bc857b18ea))) (q (q (w 0x23c44fc888b10ae 0x234c03d800b0622 0x11f404684c1108a 0x50e0a1800a871b) (w 0x50c43a853b0719 0x1ec04682230982 0xb2c0fc8298811b 0x23604688808287)) (q (w 0x3cb2111c51d10e9 0x222c44d88910d66 0x11f6347808c871b 0x226c62c89bf1121) (w 0x12a45d844c19116 0x307407a82230a52 0x206c2ba84c70f66 0x27e42bb88f10eba))))) (q (q (q (q (w 0x88c22d84c08447 0x23434587bb0f16 0x3cb2111c47d1036 0x249c60e84c18236) (w 0x88c29a853b10ea 0x21d2111c47d011a 0x1074005851b09ca 0x131c25684a90132)) (q (w 0x26ac12e854889fb 0x342c25a82d10e7a 0x2c8427f84fd10ce 0x22442c98575098e) (w 0x1d7435e87ab1116 0x13f6245857711e2 0x98c33585491c9d 0x2d6c2f585f10b76))) (q (q (w 0x1e2c24584fd08b6 0x1eec4fc85930f56 0x222c44d88910d7a 0x88c42b86170d16) (w 0x1ec469808d08fa 0x1df43ce838c8447 0x14ec43a868b0f7a 0x88e04682230a6a)) (q (w 0x5421c6c7b31839 0x88a23ec44d08a2 0x3cba046c08d0d0e 0x2f9c42b422382de) (w 0x31d42c7876f09fb 0x1526046807b02e6 0x2342a482230015 0x27dc260852c8447)))) (q (q (q (w 0x2202111c2230a6a 0x2c0b98c75044a 0x55c11180d909e6 0x35ea111c691011a) (w 0x5ec005422586ca 0x31645cc44c182f2 0x1526422885712ba 0x17c63ba8a251a15)) (q (w 0x15c0ba85491036 0x1dc201462782ae 0x2e641518233053a 0x1ae442b895d0f6e) (w 0x152440d88f1108a 0x55c313800b02e2 0x234c03d82230982 0x13063468223811a))) (q (q (w 0x109426087c31101 0x234c111808d00ae 0x13062688e36884b 0x15e4445889b083e) (w 0x1d9424581a31102 0x23c44fc86b90eba 0x107e046887502ae 0x35c42b82251289)) (q (w 0x1ec212800b083e 0x2a112c881011a 0x8945168a1b01b2 0x88c345808d084a) (w 0x1ce0ea80728447 0x88a112c47d0885 0x674445441f8d12 0x220434986d50c5a)))))) (q (q (q (q (q (w 0x17c20cec8751036 0x243a212c00b00ae 0x364325835d1a7a 0x67421280d701a2) (w 0x1674111808d11a6 0x4fc1af419d883e 0x71c51180b10332 0x1fec5be83cb05da)) (q (w 0x2aa41db8a490146 0x222c62c85770af2 0x1aec0258051108a 0x2c4fc854910ae) (w 0x206c0ab86931d66 0x1ec046841f1102 0x220433488448097 0x15142a0841f1036))) (q (q (w 0x242b1404b8096 0x6742ce82230096 0x28e05188808097 0x28c0f186c31e59) (w 0x15c1d2877518ce 0x12c0ce808d0016 0x1ec20f88d30446 0x28e46b8d7a8097)) (q (w 0x12c06b80d916b2 0x1674111808d033a 0x88c34282230d0e 0x2360de88568097) (w 0x3bb2025c07b0096 0x23fc2d0413f89aa 0x88e11382ea833b 0x107e100809b1345)))) (q (q (q (w 0x274a212c5a10b71 0x11f60038c1309e2 0xd7a26ac007161d 0x305c32485b7196e) (w 0x15260f28cd686bf 0x158e151829d1385 0x2a2f8c11d1815 0x298c50c4627970a)) (q (w 0x199e38d89b68c93 0x482318c5930c61 0x7bc48446698dfa 0x19ae40b882b110a) (w 0x32ba359c5cf1621 0x173c2da86bf843e 0x9445ea46c395fe 0x1b764d3881e8da3))) (q (q (w 0x220234ac695112d 0x1bf644888671966 0x1c1e0dc81af0f8d 0x28fc4b8807f0fa9) (w 0x1fc3f0471b92e6 0x229416f8d3e8e47 0x1dd616d81e28e4f 0x1ec616d8a9f1e89)) (q (w 0x212a3d9c1bd109d 0x72c39347c3837a 0xb443d747278d0a 0x3964281881b0b0a) (w 0x1d9c07a86d50a5a 0x11840de8a730f6a 0x2244433888110ae 0x1a142bb8d0b0e4e))))) (q (q (q (q (w 0x6f462747678b0e 0x21143b38e8e8f6b 0x6ac3f447678d12 0x6d43f141ab9002) (w 0x22943d884948f8f 0x1ec60d485870e4e 0x227440bc5530ff5 0x17bc329837b06f2)) (q (w 0x1e241fd86fd075a 0xf3c1e6872f0ec2 0x163c39687730eda 0x11840de88910a6a) (w 0x219c448888110ae 0x15dc30b84950546 0x14242c284830d0a 0x27e21bcc9f10ece))) (q (q (w 0x27c41bc88670f6a 0xde63b385350aee 0x1bda3b0cf0713f1 0xcfc1848dc91572) (w 0x19e43398409030e 0xf845f1855d1532 0xb3c40d8c490eea 0x285424a82a305aa)) (q (w 0x1a2434287b10e4e 0x14242c284150b0e 0x1d820c3c3790ece 0x2e22aec5350aee) (w 0x19e60f1803305b2 0x1f443f58a8d17c6 0x15740d481bb036e 0x14242c284970b0e)))) (q (q (q (w 0x12dc564887a892f 0x3c1c24b85771ce2 0x1d9c3428379030e 0x16120c3c689108a) (w 0x320a1bcc415082e 0x7bc49b449785b6 0x161647e88508abb 0x320a393c3911a9d)) (q (w 0x27ca3b0c39b13c2 0x6bc3e3476799e6 0x1e261638c828ee7 0x10221c4c3990711) (w 0xb4414f47b18656 0x1f1e49581a08f6b 0x3052454c3770d51 0x2eec1fd48b9847a))) (q (q (w 0x23f616c8c8291af 0x22420d5c7730355 0x1dce43388131426 0x241e3eb81ef0f95) (w 0x39c2487c1bd1065 0x7ec741492b88c2 0x10f410285b883f7 0x24ae49584a4926f)) (q (w 0x20aa4a2c2510015 0x277a4b9c88503de 0x4cc0c749a78a1e 0x277e547835c9357) (w 0x6941a682a31c0d 0x1cbc36a871307f6 0x321c08e800a93c3 0x3abc47849e586c6)))))))) (q (q (q (q (q (q (q (w 0x29542488aa69423 0x7bc37a4a138c52 0x1b540d04a1980fa 0x288e2ed8ba09437) (w 0x288a516c3951679 0x77c2ed839b174e 0x298e3ae851e946b 0x31224efc9df0c95)) (q (w 0x35aa547c077095e 0x2a7e2578a998056 0x8f44744aa79a42 0x1c360f7870c9553) (w 0x295a564c2d51c79 0x83257fcb9d1a36 0xe540f140238046 0x385c14e4b0f8736))) (q (q (w 0x22bc6d04b218532 0x25244d94b578342 0x35b409181e307ae 0x200c6a9835d1982) (w 0x6924d9c38b1a96 0x8426a4b5f80fe 0x150c2a3873c89ab 0xe8619b83a08a87)) (q (w 0x151e2e786bf1949 0xa8c35fcca71035 0xfe46da83f706ca 0xe14669867e96d3) (w 0x10ec346842496db 0xc1c6bd4b6f840e 0x259e08e896696fb 0x1a25c2c11f1769)))) (q (q (q (w 0x149c34040698c22 0x1f471c81a49713 0xe146698dec9743 0x140048122974f) (w 0x13e406387329763 0x2f4e1098286976b 0x10c00b82131819 0x68c1458289017e)) (q (w 0xc8c36a86f9034a 0x2fe62728a2097bb 0x300653f82751419 0x2b82601c60f1959) (w 0x2f4c6ed4ae1843a 0x302e38183009813 0x1cbc1fd8bdd07f1 0x4b405e81a097bb))) (q (q (w 0x1be475440bd81ee 0x29c41b04c0d8e5e 0xe442988681089e 0x26f40f14c158aa6) (w 0x6161f183e1030a 0x16a41bf821b1851 0x289c21388bd047a 0x104420784f709f6)) (q (w 0x1c5c3a0875109b6 0xbbc71986a50006 0x7bc1a7834d05ee 0x21c43189c9110e) (w 0x23340d3856b0116 0x1ae43b287130f56 0x1a4c35e87bf0a2e 0x20b449989fb11e2))))) (q (q (q (q (w 0x55c07a8853003a 0x4e4206440f8d36 0x1f744298c5f015e 0x2bc7a78ce68823) (w 0x20b6098813301da 0x103c1f085770331 0xb7c16c889303c6 0x214c3fb882d05a6)) (q (w 0xcc09c8ba2881f 0x104440c840f015e 0x5d402c884110fa 0xec02f805102e6) (w 0x1f743fb8853000a 0x157c4c6817c815f 0xc646e1833e82fb 0x5540be887d02ee))) (q (q (w 0xb640f1839319de 0x604036806b030a 0x2fc42024177901e 0x614058806b02ee) (w 0x2c01081170036 0x1fdc42980d1015e 0x78a00dc80f0fba 0x2fc420283e1193e)) (q (w 0x263418c40af80d6 0x142432e833f01a6 0x33bc675801d01be 0x78c34d80ed07c2) (w 0xb6405688191126 0x2fc405782cd05be 0x2be407806b00da 0xf840f182d91d75)))) (q (q (q (w 0x2bc416818f07c6 0x2fc420640af901e 0x78c0768b9481bf 0x29606f80a505b2) (w 0x1ac1f189ab1e9d 0x203c00d80af014a 0x6ec0d887f70fba 0x6f442981a9036e)) (q (w 0x3d3c75f818e8037 0x296169806b07c6 0x2be05280ed0cf1 0x52c0c780330ed1) (w 0x2be0528bf1015e 0x62c06fc64503c5 0x78a0bbcbf101da 0x52c01980ad1952))) (q (q (w 0x2945f880af02ee 0x6ec0d887dd101e 0x6c0de88530352 0x52c01989f2814b) (w 0x3b406f40af97e2 0x2a345f880af0306 0x6ec0d887dd101e 0x6c0de88530352)) (q (w 0x6dc3fb401b814a 0x23cc0d3401b8036 0x2be664807a814b 0x36aa06fc0091a55) (w 0x50405c41778e26 0x8f452441418322 0x1b3c35a8daa82fb 0x103e15888a0830b)))))) (q (q (q (q (q (w 0x2a208cb911095 0x19e673f86458132 0x21523b4c295095d 0x80c2dc48198096) (w 0x210622d856c905b 0x2e4a443c4d113f5 0x13442b648a18eba 0x199e3338c24917b)) (q (w 0x15b2499c593111d 0x233459d47638ec6 0x26ae5e781e2931b 0x12b4059804f00e9) (w 0x26f6239805c80eb 0x95c12d80991a4d 0x9645488d26944f 0x2cee1cb81e29523))) (q (q (w 0x29fc537439f873e 0x20fa537cc450836 0x24b428e4b9585f2 0x2e8e3c7860a925b) (w 0x1bc60f782f90de1 0x1bc236ecbbb0db9 0x32d427546f18b26 0x2f3e2e78a669777)) (q (w 0x2402612c68f04ad 0x20723b1c16b0ec6 0x30d66e4883b189a 0x14822b4c4d10ad1) (w 0x55c5144c3789a2 0x10cc5ab883898bf 0x2d5e77088468867 0x27d2630c24d1d15)))) (q (q (q (w 0x1d7429041b5836a 0x31a61578a9298cf 0x27a613cc270f75 0x25b64b681f919ae) (w 0x1482638c08b034d 0x128e2b681a70946 0x3522598c15f1661 0x278c3df4bdf97be)) (q (w 0x31ee5f18c6493c7 0xc601881171235 0x2dc0c080210299 0x2ea20c0c02f0172) (w 0xe54775491b8666 0x19ec1d086809753 0x19ee1ca84068743 0x8e14e80230531))) (q (q (w 0x10ba3bfc77f0b4d 0x31f625684af08de 0x31a2649c0db0629 0xc7c1814c698d3a) (w 0x32561028e7e8607 0x12b2558c21b1561 0x387264fcb5b171a 0x2e9475543438686)) (q (w 0x2e342574ca99bda 0x278e23089e29967 0x134465ac4610ad9 0x330e41288211052) (w 0xa2c1468c631845 0x13dc02087329847 0x3acc0b08a730186 0x1ae40d180110eca))))) (q (q (q (q (w 0x11240ae8a2911e2 0x297c426444993f2 0x4411c89928e67 0x28a40d183b7007e) (w 0x1eec49088f10d72 0x14dc29c873c94e7 0x33161138eb098c7 0x28f2663c40b0812)) (q (w 0xc9c4c94cd18842 0x4b410c800f04ca 0x69409783fb017a 0xacc15b88a8801f) (w 0x2d4a05ec3f907ee 0x4b625684af089a 0x2a4a097c1af0f41 0x3c1fb42198546))) (q (q (w 0xade4f887ba801f 0xc9e5c98ead0a3d 0x1136421836f1065 0x22a643d816b107d) (w 0x1a4a13cc2791405 0xbe45244a5194a2 0xa1e157828696a7 0xe2c5a789750819)) (q (w 0x334e1658bee92eb 0x29ba66cc4530bc1 0xf340ed4ce38c1a 0xf3c71181a299cf) (w 0x1b54084836706d6 0x1a4c4b88a930f6e 0x1aa2675c3ed13e2 0x67c70683b5079a)))) (q (q (q (w 0x1cc46f58e7699f3 0x1aec48a8cf91452 0x33e61f689f10d26 0xf3c1b580850112) (w 0x1ca41fc83fb19d6 0x33ae1f689f10d7a 0x85c1a483a907ed 0x345e1f689f10422)) (q (w 0x239a079c07d01e5 0x3466129829d043e 0x52c0a784551399 0x544053814e88ab) (w 0x273603e86f4814f 0x64205cc1cd0171 0x2c3d7806701be 0x37e46481371626))) (q (q (w 0x342a68dc68713bd 0x2f6c0c4825b1afe 0xcec69183a704da 0x9b40fc81e30666) (w 0x37c2b883a707ce 0x246c19c83a707ce 0xd7419d867f1a46 0x7e40f18333065a)) (q (w 0x164c3bf40df84da 0x1a24129889b1122 0x222c4f880df108a 0x78c48d85bb03ca) (w 0x21d206fc26d03f2 0x626005811d0ed6 0x169c3bd878b1be9 0x167468d889b0b26))))))) (q (q (q (q (q (q (w 0x1fec0c482551122 0x27a44228813026e 0x16ec06f8d4907c2 0x246c1ae8d230cfe) (w 0x78c199832d0676 0x222c1e581e503f2 0x37e14f826d0466 0x33241a9822b1911)) (q (w 0xf9e78389788313 0x6240f18d55185e 0x2c6a0c4c353060a 0x48c3468527084a) (w 0x30bc6b38ab5026e 0xc3c0f18b331aaa 0x841ab8305061a 0x32220c4c18906a6))) (q (q (w 0xc3c0c483530b96 0x109603b8b968313 0x6240478c5313e2 0x105c2298ed48ae3) (w 0xc141878d8f0bc2 0x50c3e9829888a7 0xf0c1504143860a 0x1dae4018b9c8b97)) (q (w 0x21623bdc9f11895 0x218c42f885d12fa 0x359c206477f90b6 0x218e0d48f451e2e) (w 0x1ef43ce84af0efd 0x1a342d085b90ef6 0xd5c07a82ed13e2 0x1a3c014811f1a42)))) (q (q (q (w 0x333c08b8863061e 0x172c40d477b86a6 0xd4c69083570ef6 0xeec14b45cb999e) (w 0x3d643ed43bb8dc2 0x1fd443d886f1322 0x359c00e889b0d36 0x26cc347881b1912)) (q (w 0x45c431811f061e 0x333c69085cb0776 0x172e182835306ae 0x339234dc421186d) (w 0x1044424477b8926 0x1dfe12881428823 0x1f6e5858b130245 0x26ce43e8c4310f1))) (q (q (w 0x57c4078c431015 0x57c43b480f9366 0x28a44cb880f1012 0x170c407c9f1056e) (w 0x3d4176867f0c9a 0xc14654876b0d1a 0x172c1a9877f061e 0x31224d9c68f06ae)) (q (w 0x2b8c034897108e6 0x1f6c20c85c30b0e 0x1407a830d1366 0x363c2ed81e313e2) (w 0x1dfc654876b1036 0xd4c187868f0b96 0x31224d9c30506ae 0x314c4b88077137a))))) (q (q (q (q (w 0x19fc3ed841915c6 0x1f6e4f8800501ea 0x26f67438b491ae1 0x2ebc4d980650fb6) (w 0x78c127881b078a 0x363c65485db0ed6 0x1dfc182830d061e 0x93e1ab85cb06a6)) (q (w 0x1dae43a8a6309f9 0x114a278c50509e1 0x15c44ac82970456 0xd4c182830f1b1e) (w 0x172c128824f06ae 0x1f0a282c81b052f 0x265c326863509a2 0x63c09a82b70cfe))) (q (q (w 0x21d402f801b0d1e 0x170c629811b02e6 0xbb40d4840910c6 0x15c61a985cb061e) (w 0x12dc4468f4b10f5 0x2c5c33f477f8116 0x15c42bb8e870fb7 0x218e1278f0706a6)) (q (w 0x19fc09e850d01e1 0xc344de8197032a 0x31244b8413d860a 0x3d40b9813d00be) (w 0x93c78385710a0a 0x26ce1a985cb10c6 0x31d43ed864d101d 0x101c4d98f070d1e)))) (q (q (q (w 0x3d417685d70456 0xd4c6c7824f0ae2 0x2b5a2ebc30f060a 0x219c3bf87db896e) (w 0x4f23bfc68f18ea 0x78c3bf817300ca 0x172c18288630bae 0x15c42828353049e)) (q (w 0xabc42b40658d1a 0x13c433f413d912e 0xef403244f19702 0x14161de857080cb) (w 0x305c4e4847b0b41 0xeec12783e68ae3 0xc141a983570312 0xeee29384428313))) (q (q (w 0x6244f885050849 0x175e08d81d0884b 0x144c0aa81c7101d 0x2bbc33f8b2b0c9a) (w 0x1407a85d70246 0x1774117868f17f6 0xc3417684530456 0x27c428285cb01ea)) (q (w 0x206c18283531b1e 0xa5c346830f0312 0x318a186c425049e 0x148425e80c70d5e) (w 0x28a444b875d010e 0x1dac43a84fd12e2 0xc342b885b9083a 0x3d434685a1084a)))))) (q (q (q (q (q (w 0x93c2e5803b06ae 0xc3c4f8850500ca 0x1960c482971036 0x31e1c785db1b1d) (w 0x31c1b08d811c85 0xc1418781e3071e 0x23cc48040c780ca 0x93e169840c8313)) (q (w 0x3d41ae82ed148d 0xc3616f8d0a852f 0x60b580010345 0x3ba2187c44b15c1) (w 0x277c5934353870a 0x10961c283090cb2 0x12ba229cd070c55 0x12ba282c0af1882))) (q (q (w 0x3372289c1371ade 0x144c0578b2b024e 0x1ec01382030526 0x35540fc8d528ae3) (w 0x390a2e5c36106ba 0xd746948c0f0c7a 0x175e03d838b06c2 0x17760f181f91c91)) (q (w 0x10942ee8a3b0f31 0x3d434286870b3a 0x101c20681a9194e 0x18ea31ec07b0716) (w 0x18f47a48d230676 0x1ec1c58ca7080e 0x141666e85048c7b 0x2bc2b888b116a9)))) (q (q (q (w 0x2d3c2828d7b0a26 0xa4c31d833b0cb6 0x9c1ab82031a46 0x2be163807b0716) (w 0x12bc0148d7f0015 0x8432245058542 0x2bc66080d30a0a 0x196437040af80f6)) (q (w 0x2bc4358cc11a46 0x219c31e82c70582 0x2be03d838b0bae 0x19f4282c5af095d) (w 0x31645d087e08a27 0x2be05789788ae3 0x2d542ebc41508fd 0x3c1c057463b94e2))) (q (q (w 0x253426b8840815f 0x10d436681e90b3e 0x8cc11a823b1102 0x2e843458efb0dea) (w 0x222c44d857100fa 0x18840d488450fc2 0x2bf45a782a305be 0x3d418d8e570612)) (q (w 0x34c4b5867d1bda 0x2bc1c58cc106c2 0x32fc057838b0f2a 0x37b42f9401d803a) (w 0xd5c18383090662 0x149c4aa40d38716 0x2d6a091c1370246 0x2404e84ad0bea))))) (q (q (q (q (w 0x9c47c8a7f0246 0x34c1ae80fb142e 0x295a04ec38b05be 0x2bf4196833b1bda) (w 0x2bf204ec38b013a 0x1032069cefd19aa 0x34c04e8b4f18fe 0x32fc03d409d8716)) (q (w 0x206c00e809d00f7 0x16c4476401d815e 0x15ac440409d8416 0x366c6ce86cd129a) (w 0xb6c657807a81a7 0x3ca00ec0af003a 0x7443340f382ba 0x48e14b8a28803b))) (q (q (w 0x73a14bc38b00f5 0x2a0c09b83bb1a5e 0xf84100835d0bb2 0x395c708891b0676) (w 0xa5c653840d1292 0x252466a807b059e 0x1ea14bc2cf052e 0x7742ee86851006)) (q (w 0x219c167829703be 0xf2200ec0af003a 0xf5c688828f18be 0x3d41ad81f903c6) (w 0xf9c6aa85cb018e 0x3c1c1c589750352 0xd82057c01d00f6 0x1a2400e429780ca)))) (q (q (q (w 0x2bc409b8806860f 0x168447c8ded173e 0x3444346894901f6 0xc1c40181e307ae) (w 0x25d46a580c706ba 0x1ec057801d0716 0x2be263851a803b 0x10dc273811d0a65)) (q (w 0x214c4be884a81f7 0xc1e427884d1092 0x163a1abc5db1961 0xa5c1ad43bb8a76) (w 0xf9e0fe838f052f 0x2722b8cf1912a9 0xe64202459f83fa 0x6b43e745b185b2))) (q (q (w 0x16c22e5c7071002 0xe0c46445b1839a 0x17c600385f08be7 0x12a31ec69d1b69) (w 0x1a64360404b8d2e 0x1a664f888188d2f 0x15c20c0c1c70301 0x6dc2b04571800a)) (q (w 0x1a7634e8b688ac3 0x1872193c517064d 0xd7c510461d8d3e 0x1a7e4018afe86bf) (w 0xfe234ac6951789 0x1ca41fcc3ed13e2 0x12a360c1a50d96 0xb3c40d404b8cca))))))))) (q (q (q (q (q (q (q (q (w 0xd7e21b835e8e0f 0x25b23b5c11b1829 0xe2c34f477f858e 0x1a5633286948d3f) (w 0x106a3cac41d0a41 0x124423f47cf8862 0x201e1518e009007 0x203e5f181c9198d)) (q (w 0x206660d8c3912a1 0xafa420c07712a1 0x1fba36cc6d90dfe 0x1e6420546ff81fe) (w 0x7e440d48538582 0x2326799801c90c7 0x9f459f89c11b7d 0xa5c0f28d6d003a))) (q (q (w 0xd7407a89750352 0xe2c4648d4b018e 0x35644a440c780f6 0x1ec1c582971192) (w 0x23b4063881a91db 0x1a14506869e818f 0x1a7e03d8afd1192 0x31644d288fb0d91)) (q (w 0x2114045869f1122 0xf2c00e827d018e 0xe2c20681a915fa 0x127418681e500f6) (w 0x1a7a476c01d1192 0x7413e849d061a 0xb7c684430d9192 0xe2c00e8f49080e)))) (q (q (q (w 0x21aa34fc07b1192 0x21ae46482d505b6 0x38fc38e86b91d21 0x2bf420683cb0352) (w 0xc34448869f10d6 0xbb400e80c7108a 0x23b41b080f51982 0x1ea186c07b0716)) (q (w 0x21d234fc8c9115a 0xe2c690800b1af6 0x28bc44d486b80f6 0x1854342868b0ff6) (w 0x21ac28b855b0832 0x4dc0e7808f0c52 0xd742ec8a830a6a 0xfac708891b0676))) (q (q (w 0xb3c20681a91292 0xe2c063830d1036 0x1dc34f88c900f6 0xf843bf81e2811f) (w 0x1274690808f15ba 0xc3440d8949003a 0x1a7c03d838b1192 0xa7410080de803b)) (q (w 0x329c4a4801d053e 0x2324186881b059e 0x362200ec07b0716 0x3f4412407b843e) (w 0x1dcc440408f8fde 0x37e21a86fc818f 0x5440a781cd006d 0x73e0e4893a826f))))) (q (q (q (q (w 0xb9a03dc07b0411 0x8ac5f742098162 0x5ac41a42e797b2 0x5ac65a430d90b6) (w 0x6a46418f168717 0x1dce12680228d3f 0x1dfe0038009013d 0x2152435cccd1101)) (q (w 0x113440e48ad837a 0x21441b78894889b 0x15f422448c99056 0x23b608a89d68893) (w 0x1f4a479c95d1089 0x19e415047d38596 0x23e604d89848cf3 0x23ee7a28be31e01))) (q (q (w 0x44c60282550cf1 0x25566078d7d0406 0x2d405981c71415 0xee417c889a92bb) (w 0x25b62848b9a92d7 0x26d2284c509134d 0x192a46ec42d11ba 0x2d6418888370cee)) (q (w 0x139c07d859d0146 0x3572051cb590622 0xcd40a640fb8842 0x6bc1fd483782a6) (w 0x1ffe6cd87fe92eb 0x26da4bcc23d1731 0x1b344908d9314f6 0x212a4d3c6cf0d6a)))) (q (q (q (w 0x1f524d9c7ef06da 0x20924dec84b0372 0x18f446449c99d86 0x1ff24efc9f107ee) (w 0x2212505cbf31696 0x224c43d888d12fa 0x9cc1044a1790de 0x1ff400e88008413)) (q (w 0x5821b9c37306fa 0x5862688b910eae 0x27e4686857d191d 0xdce1b987e28eaf) (w 0x3272400c62d1631 0x38d43544a2f872a 0x295e1b3836b1786 0x14b2531c41919c5))) (q (q (w 0x3bf22a6c4df0a9a 0x164c41d4a719b16 0x32644144a7b907a 0x17363c385cc9507) (w 0xd8a376c6ed048d 0x8bc22b4ab59aa6 0x2b861c88dd688af 0x189c21b847b17a1)) (q (w 0x2bbe682884a8c4f 0x5a42bd819f1511 0x159c290858d0a72 0x159e2688b930ada) (w 0x2d322c6c01d1e2d 0x5ac2b64a898b76 0x7442b456d89a2 0x2bfe03e8bdc95fb)))))) (q (q (q (q (q (w 0xab457f47dd8fba 0x21c40da87f6962f 0x274474c80748fef 0x21c6268888080eb) (w 0x314a58dc68916dd 0x10c450e4b27803a 0x11fa5a4c5e1082a 0x10c42548b4d8d1a)) (q (w 0x11fa5a7c005082a 0x1452686290c22 0x1a340f1821916ab 0x27c45a785e3070a) (w 0xd943478afd003a 0x86658d8b27045a 0x1a3c10c868d1691 0x18ea10ccb1b045a))) (q (q (w 0x141f382970d1a 0x18ec5a785de8c77 0xa5c69089a08bbf 0x178c1158a128c77) (w 0x2c6c2ef863b19be 0x284e3478219000a 0x18ec50980250825 0x1a3c10c8b1b0bbe)) (q (w 0x2c9c54940258d1a 0x2bf400e89f104f6 0x924111421986ca 0x26c1008e7f053e) (w 0x86600e82191036 0x88e10c809b153d 0x177e3eb897d0fb1 0x177a31dc9bd0372)))) (q (q (q (w 0x2c5c3ea497d95fe 0x21d44f8863b12fa 0x1a4c57e89c31036 0x27c411187bb132e) (w 0x18ee3478b1b003a 0x206c31d801b0fb9 0x88c3498afd1386 0x6e344801d13e2)) (q (w 0xbb41ae802706b5 0x6e34682190036 0x2d32013c021131d 0x293431182198922) (w 0x6c012868f000a 0xd8c1168d528037 0x270c549402586c2 0x13fc1fe422386ca))) (q (q (w 0x2a4c337889304ca 0xdf4338894319ee 0x1af43d586930e5e 0x21fa1fec9f90916) (w 0x2bf41fe88730ac2 0xff6347801d13e2 0x187425f873b1779 0x1fd42bc8df31956)) (q (w 0x122c1fe87ef0ff2 0x1af43cb8afd13f2 0x1634347801d13e2 0xdf430e43fd9996) (w 0xff444488850fe2 0x206c57e858d1996 0x194446543fd8d12 0x112c24582650552))))) (q (q (q (q (w 0x2a4c46388d109fe 0x13fe43e89f91546 0x29345c7821913a1 0x6c04a868f000a) (w 0x14dc2b3421987fa 0x1ae43ae87651726 0x21cc44c887f17ce 0x14ec5c9889a87fb)) (q (w 0x116c1fe84fd0eba 0x293400e84af083a 0x2bf4347801b012a 0x1d474c8de88acf) (w 0x13fc1b28359060a 0x27c42b387c30a76 0x2e3c0178117003a 0x293422d83fd0056))) (q (q (w 0x6c04a84af083a 0x206c43a8afd0d1e 0x1f3a03ac2190d12 0x2ca40168b630a1a) (w 0x824171821f0062 0x2540178117016e 0xd9454f4209803a 0x1cbc57e82a307f6)) (q (w 0x7404a89f10d26 0x6c03a82090352 0x1dec526421f8432 0x1a3423f8a4c85c7) (w 0x87c05982e300de 0x1a3c0028209038e 0x6c04a802f00ea 0x6c04a87b90432)))) (q (q (q (w 0x3a4c69a8ab480eb 0x82604a8e8d0402 0x6a03ac0750036 0xe4410cca9911ca) (w 0x183c5aa421f80ea 0x286a171c2d70c52 0x1c0417f80c501f2 0xd0450b831f1786)) (q (w 0x1eec4cb86931546 0x27c454982af10de 0xabc3fa868d003a 0x78c17186891526) (w 0x27c410c8365070a 0x1a3c1d38afd003a 0x87c2c6881b07ce 0x353203ac01b00ea))) (q (q (w 0x2c6c03a40c58d12 0x78a00dc01b0412 0x804002801b18e6 0x23cc39640758136) (w 0x13144c840f998ea 0x12aa104c7e101f2 0x3b0410485111756 0x2a640ea89ad07ca)) (q (w 0x1d411382cb1d26 0x31cc0038afd003a 0xa8c002801b1346 0x163404d8201053e) (w 0xe14610835a80eb 0x3362104c20100ea 0x12ac2ff8b6d14d2 0x2a640ef809b1cfe))))))) (q (q (q (q (q (q (w 0xc5a10cc201070a 0x7410c87b51d12 0xd6c19783311cae 0x268c54c89ad1d82) (w 0x1d41c2809b0402 0x3e210cc01b000a 0x2bf410482191e6e 0x26b42c6829f0546)) (q (w 0x268c03a83851532 0x26c00282010036 0x220203ac20115c2 0x1a4a07ccc5914b2) (w 0x3e43e68209962e 0x27c43148e9918a6 0x1d404e40f985da 0x86657081fd040e))) (q (q (w 0x2f245e18deb0369 0x1cbc15787f5107e 0x13f43498a930d72 0x206c006801d13e2) (w 0x6d43fa421f86ca 0x37ac4fa41b59152 0x2bf410f8aa685c7 0x6c03a821910ea)) (q (w 0xc162e78b7e843f 0xf343fd82e31785 0x25c4041800e85c7 0x1cbc3f389a91b46) (w 0x2a4c171800f8d26 0x2bf400683651546 0x1ae4363821910ea 0x27c403a881b09fa)))) (q (q (q (w 0x3a18bc01b003a 0xfdc1718be70d8e 0x3400e89f107f6 0x206c00d887515fa) (w 0x2a7a007c21900ea 0x6c6d181a500ee 0x3e00783650432 0x29a421d86870339)) (q (w 0x2b9c1af847c833b 0xb8e10380051536 0x10ec10c8af70ab5 0x6741718b7f0baa) (w 0x10ec1038c6f060a 0xd6c31f867e86b3 0xd661ac8a69040e 0x69477c823d1b45))) (q (q (w 0x1ee403b80950512 0x23bc39486cb0dde 0x6c157835906ca 0x10ec1038c6f15fa) (w 0x8642c680751036 0xd66182819d05c6 0xd643fa856110f5 0x21d400e89f10432)) (q (w 0xd66182819d05c6 0x68432a80f5133d 0x1ce421a86650fee 0xf3c24686090f22) (w 0x1e5c4cb800f0c3e 0xc5c19186b90e5e 0x1a4c35e87bb1526 0x16441578df309fa))))) (q (q (q (q (w 0x206c53485a10bce 0xd6410c8f1700ea 0xb8c00d8afd040e 0xc145bf85bb033a) (w 0x24b2007c01d13e2 0x1fd40da84d101fe 0x3c4c8889310f6 0x21d41ac8afd0432)) (q (w 0xc140ce82e30036 0x6760038cfe801f 0x6d63fd843513e9 0x176c04e802706c1) (w 0x3c526847716b6 0x8642c6831700ea 0x1a1440180f885c7 0xe3c04e8b0106c6))) (q (q (w 0x2bf4007801d070a 0x206c00d8005000e 0x9c52682e300ea 0x2742cf8360813b) (w 0x27603a800f004e 0x64463a80d31089 0x1a242128ec101e2 0x124c2c68b810b3a)) (q (w 0x75422d846f166a 0x154c2a789db00ee 0x26145fb8a4d1616 0x47c21c89d31826) (w 0x74003809d170a 0x247c145400f801e 0x1a4c1b086f903ca 0x47c4e1801d13e2)))) (q (q (q (w 0x88c007827d043e 0x3c13e801d13e2 0x2fdc007821e813b 0x261403a400f813a) (w 0x3c40d40758136 0x2e12007cafd00ea 0x3c2c682190aa6 0x162456f8bf4801f)) (q (w 0x6a401780950872 0x2761c18eca80eb 0xb407784310ab1 0x78c0fe80311652) (w 0x1d42e1809d1d6a 0x6a45938095005e 0xc608b800f003a 0x163203ac005083d))) (q (q (w 0x26436840318062 0x2fac66b40d3800a 0x9b412d862b000a 0x25241678caf0046) (w 0x924162829881e3 0x35fc02e40f98402 0x244512847300c6 0x18e0ef89ce80bb)) (q (w 0x77e61c82051bbd 0x7f62da822d0bc9 0x86621b8cb3182d 0x102a10fc5ad0741) (w 0x10dc3b4422397be 0x8b40f142e3982e 0xc1620689e9156e 0x206a18bcc6b1641)))))) (q (q (q (q (q (w 0x2f2471143598532 0xf96114840c86bf 0xf9e1ed880f0791 0x2a821fece27198d) (w 0x1e346f1441f8796 0x28ca218c7bf12e2 0x12cc2a189f90af2 0x5945558a288873)) (q (w 0x50221dc8f10eca 0xeac1a54141838e 0x1a4c38980fd1452 0x173c6bc8c3a88ef) (w 0x13fe07a81a4891b 0x114e14f8453095d 0x128a286c397067d 0x24f2251c4d3020a))) (q (q (w 0x16c66f44d38656 0xe222a1c443095a 0x112c55843898392 0x15861018b228ab3) (w 0x159e10082030095 0x28a455183ab0e61 0x1f4a2c4c3ed13e2 0xc266be8ca70612)) (q (w 0x18da0d3c16b034d 0x1a8439b82f5099e 0x182c329878f0f22 0x54133821b0c36) (w 0xa3461484470082 0x233434986f91a06 0x12243dd89970f7e 0x226a133c5931ca2)))) (q (q (q (w 0x24043f342f58d0a 0x1636343889a899f 0x251a2cfc6891135 0x20822f2c5790af6) (w 0x1f7a2ffc7cb00fe 0xe5419f46098376 0x1fbc29f887e8c1f 0x147e28f852109a2)) (q (w 0x14864b984c5120d 0x14fe17d82f11329 0xd341a581e703da 0x125c51781e28c77) (w 0x32fc24bc9f1156e 0x1b5a31fcc591e0e 0x87470e8783063a 0x7bc7798593069e))) (q (q (w 0x168431d86c31116 0x8dc13e801d1136 0x3c1c33286171122 0x1df435a868913e2) (w 0x694367831d997e 0x316431f81a900fa 0xc7618e8c588c77 0x171c3ea85df084d)) (q (w 0x16ec70e85ab15a2 0x1b0c4458ef30b26 0x226c2d087810e86 0x23344cb86a10d5e) (w 0x2ec344868f05da 0x31941e4870f0e16 0xd941ff8395069a 0x8fc119827d003a))))) (q (q (q (q (w 0x19944f886171122 0xffe31f8f07197e 0xb7c7398d47080d 0x55c1ff8c2f0fc2) (w 0x6940d08087050a 0x32fc18e86cf1d22 0x316431d81a913e2 0x20c218ec63f1e0e)) (q (w 0x16ae4f883ff803a 0x107434486311135 0x14b4298864d098e 0x154c4a085bb129e) (w 0x27c43fd839d1232 0x3d42e3ccbf0c2e 0x4342efc87501fa 0x3c1c2d5831d0c63))) (q (q (w 0x387218ecc591122 0x35244f8463b8f02 0x23a44538ef28c7f 0x4342d546c793da) (w 0x21d432385328da3 0x16ec2d4841d0da2 0x3d4363889b1752 0x1bcc35a877d069e)) (q (w 0x222c2d588e903de 0x78c1ca83311bda 0xb6c15182ed197e 0xc7444889f105aa) (w 0x6b407946479e0e 0x17bc20e8b7081e7 0x16ec301888b0d6e 0x2b44314878d141a)))) (q (q (q (w 0xd2c43387e10e1e 0x3f403b808b00fa 0x32fc78389f11402 0x32fc1ce87fb0b56) (w 0x101c1b281a91122 0xbb44f886470816 0x190429641ad863a 0xb7c7398cd48c83)) (q (w 0x27c465f807d0fc2 0x1ade0d6832d0c8f 0xfac0f78e791115 0x32fc1e583a7134a) (w 0x18c438646c78b56 0x27c431f8d8b1116 0x22440d682ed063a 0x362c0f146318b56))) (q (q (w 0x1b1c0f783e31116 0x16ac3188845134a 0xf2c17689f10d6e 0x3c1c44881ad065a) (w 0x1b0c5d485a0835b 0x18aa196c01d0b9e 0x8c41e4463194e2 0x211407e87c702ae)) (q (w 0xe541ce89b90ff6 0x102c20381a906ca 0x19944488617035a 0x28d444d85ab03de) (w 0x204a118c9f1197e 0x1f40ae87e10396 0x1fec07e86c90f8e 0x101c0d48365073a)))))))) (q (q (q (q (q (q (w 0x16ac65f89f10816 0x16ac0f7831d108a 0x177a118c2310d12 0x27c447d86f51696) (w 0x1f8403e85ab1122 0x3d1407e86f48bbf 0x1bc444d46898ff6 0x3b4307864d0cb2)) (q (w 0x211407988130d12 0x1bdc03e86b90bbe 0xb5447487e103c6 0x8c415182db05be) (w 0x6b418e89f103de 0x6b62d58cbf1122 0x27c42e7832d0c61 0x191c0db86c88463))) (q (q (w 0x8c444581ad03de 0x3f413e831d197e 0x36c2196c5ab0ff6 0x2114409815d08c6) (w 0x16ac4f883d707c2 0x6b43fd832d0796 0xc7465f82311116 0x3cc409432d84fa)) (q (w 0x78c3f0884507c2 0x9c416d82df092e 0x32fc4f882a30802 0x1f456d87e081e7) (w 0x21d40ae810d1246 0xf8442289411026 0xe741e583d70676 0x222c0d689f1065a)))) (q (q (q (w 0x9f465f85ab0462 0x171c4224401863a 0x204c07a887502ba 0x1f843648b4b1ba2) (w 0x103456d81a90392 0x191c14686f70d72 0x4ac1ce80f30802 0x222c0f781ad065a)) (q (w 0x224465f85ab0462 0x3ce18e827d13e2 0x4ae2f1844f0825 0x101a079c0f31e0d) (w 0x3b7414541ad8656 0x1d7c3ad86f9119a 0x6cc4e6423183de 0x2c6420d41b381fa))) (q (q (w 0x24e418ece09145a 0x3aac4ea85b6865b 0x16ac0f281ef1116 0x10240d489cc8803) (w 0x104e4f883950676 0x3cc5858a230659 0x366c333432d93e2 0xf2c1f1868b1102)) (q (w 0x30bc44d8407108a 0x106c0f1865705aa 0x176433a85db063a 0x21d432685ab01e6) (w 0x2afa18ec9f1065a 0x27c2227c9f105aa 0x27343f04463961e 0x102415182df0352))))) (q (q (q (q (w 0xcb443a84070da2 0x118c755888b03de 0x16ac079831d089e 0x360c0f1449793e2) (w 0xc7422784970676 0x104a18ec9f101e6 0x4043f081e30802 0x1fec15182df05b6)) (q (w 0x19cc589844f0c56 0x21d418e86770a16 0x27c42d580f3065a 0x21140b08880863b) (w 0x1a2c346881318ea 0x105429a855b17c6 0x226c079831d0832 0x5864f888750cb2))) (q (q (w 0x3aac196ca191115 0x6a416f87e10b56 0x1b4420382a30812 0x5844f8846310ea) (w 0x58619d88750da2 0x10060798b050639 0x16ac20085cf0659 0x1f8420481a90546)) (q (w 0x118c19d840705be 0x18d2196c9f103c6 0x107426385a91336 0x100644d8acb0a5a) (w 0x1004209c2f91089 0x222c0f7868b0d1a 0x3cc2dd86730b9e 0xc7420c864d0b56)))) (q (q (q (w 0xcb407a86231136 0x18340f1865902c2 0x27c20b0c0f3063a 0x2822196c4191592) (w 0x183419681610bb6 0x5864f880f3063a 0x2b4415181b30fc1 0x2c1458987fb0c56)) (q (w 0x222c0f780f30d06 0x16ac0b084631bda 0x1a3442241b393e2 0x1d7c389834f05f2) (w 0x222c0f780f31722 0x16ac0b084631bda 0x1a14079431d8a6a 0xc743458880865b))) (q (q (w 0xc76079832d1136 0x1ae4440808b034d 0x7bc17c834f0e22 0x2cd443341a78b56) (w 0x23342d4841d034e 0x211417c834f0e1e 0x222c0f7868b0d1a 0x6cc2dd85ab1bda)) (q (w 0xbd4079816108c6 0x3cc18e88751616 0x1f840408230834f 0x134456d886715da) (w 0x16ac43a855b14de 0x226c30685351116 0x1064342868b1102 0x118c6f681b30bb2)))))) (q (q (q (q (q (w 0x2064f880f302c2 0x2044a080fd0ff5 0x69c0b084630b56 0x2c2c58987ec8103) (w 0x19fc2d581a70102 0x27c4712816108c6 0x20665f8f0701e6 0x37e2079c3050c55)) (q (w 0x20440d82cf003a 0xb3c65f8a0d13e2 0x3c1c4f880811036 0x7ac0f9891482c3) (w 0x102c1368b0e834f 0xb3c0b08cbf081a 0x6ce040881b13e2 0x192c44084c71a65))) (q (q (w 0xee417681a70d0e 0x269c490894d1136 0x8cc0d087c70d9a 0x924422825d0352) (w 0x189433a83651122 0x9bc656859d1116 0x1fec07e824d059e 0x5841368949073a)) (q (w 0x16ac4f880811036 0x69e65f8f070366 0x1dc68181e518e5 0xbe43878a01119a) (w 0x211412581a91b26 0xd9412688910492 0x32b444586250b76 0x1fec07e82cf04de)))) (q (q (q (w 0x5841368949073a 0x16ac4f880811036 0x22020f9ccbf0366 0x69c0b581f30b1a) (w 0x20440d8249108a 0x78a0d3cf0702c2 0x101c33f8a230676 0x3c1c1678cbf08c6)) (q (w 0x7ce4f880811036 0x1ae45a58d151295 0x8cc17c83b30e3a 0x206c4f882cf02c2) (w 0x16ac08681a90102 0x32bc31f41b38366 0x69e0d381f28463 0x206c4f882cf0461))) (q (q (w 0x25220f9ccbf0102 0x27c4136826f1a02 0x58465f80811036 0x1a140784161834e) (w 0x118c2038a0d03e6 0x20440d801d02c2 0x8c67838cbf13e2 0x206c12ec2cf1e0d)) (q (w 0x8c611889f10102 0x2c2c5068def01e1 0x101c0f981a7003a 0x20440d816108c6) (w 0x21d2078ccbf13e2 0x7cc42280f10366 0x58423184070796 0x8c444d8cbf13e2))))) (q (q (q (w 0x20440d825d1e0e 0x3c651d808193e2 0x2f920b0c2cd0fbd 0xf74073818f1942) (w 0x287a0d3c1e102de 0x6a40d385cb0446 0x6ce24f856a834f 0x7ce040808b0da5)) (q (w 0x24ec78f422390ce 0x2c52118c1a91e2e 0xb240f1425d859a 0xb3c07943058586) (w 0xc760b284a281e7 0x2dca196c73310a1 0x2942200c4790b06 0x2045a982f9050a))) (w 0x118e32c889a889f 0x226a24bc64b1135 0x18b432e449f8b36 0x947))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2312459644815663473045342135779342),(1,220453289410566),(7,136903090692231),(13,963884132261617799),(14,1581239),(17,8486322025807343861928),(18,8597025012095827361942),(19,13892771975),(24,113811735502881),(35,12175256455500821782571),(37,126456119214201),(46,113813211979915),(48,86446239810705904330080278),(49,1080969475833340048),(50,1121499123834839191),(52,8892321548159524642955),(57,4462635250374772020399927075176592),(58,8634008573885799587975),(61,8892371075109162901638),(64,129),(70,1572897),(71,981884784526180375),(78,55315034689386229911437448),(81,8966171580347039801491),(82,70370489188366),(83,65288783350142316842197135),(87,1540347076943732806),(92,7121235930108675588232),(94,960738189273935717818408632337),(98,1859771),(99,12766200861180407545948),(101,8117414157133615882380),(105,8486434621845811880075),(111,12766200861180407791708),(120,9596829718),(121,1085473625619161248),(124,8892172917275381571719),(125,886401642377635721902182555727),(136,118477903405421912725274630),(145,55617339787097661344317466),(146,117659959230615),(147,9187568539678377894089),(149,614091105900306089425457766568),(150,121510599188622),(151,11806492703664504242205),(155,4381495708741934918596408827347078),(158,131954280636463),(159,34759827421229969580310534),(160,544759208005242478348265988236),(161,72844680538322124993282214),(173,224852074258438),(176,9150454352606544199696),(182,27203745788116975902408719),(187,1950106471165780006),(190,4722848400468722704410),(191,1117012018358452376),(192,65288488220254285113467015),(194,1292580925569687590),(195,1094496220117393614),(196,576510784042172430),(198,121508719665298),(206,8929061901823173116039),(211,56523960581052954961854497),(213,105563586494497),(214,869298094323687600),(217,12765561280205808680975),(218,10552519497145412935712),(223,74962330121229603585056975),(224,35738087718941),(226,11806492703664571342873),(231,869290946961055897),(232,58034933280043013631991944),(235,911232676960712175905661231149),(237,222104838832168),(239,9150666051479267565703),(244,31131758528153741401669642),(249,43433863675930),(253,1121523314097250473),(254,9150666051479267647654),(260,576496489585704977),(266,891425031574052344718489616454),(268,8523413693780991590577),(271,5050894457754516731096352951566487),(272,1053944579802652841),(273,113252852039706),(274,569517102945257196904988704902),(280,96218878509089),(289,17531121683048928624328710),(295,869295894763405457),(302,9187347839653445312657),(307,2596433188423626103368691254378534),(315,544755278406032920444406988938),(316,130307833176253),(317,1080969473349263407),(323,11142342363015744405542),(331,1121499123901980838),(333,792729752825872427),(347,3408064),(350,33851841631294956146851856),(366,132506654679185),(368,7084382987553988771984),(369,8523413693780991533227),(370,1058459725174284427),(371,1040455770481967273),(372,8634112159971199967296),(378,1925234),(385,34456636623030742931537938),(386,98967926202513),(387,7505090787060779112545626662371378),(388,8966203114338980913327),(390,981897980947316763),(391,4427691511730084937772),(393,7121280982050149761170),(395,72846377850447738093035693),(398,104584702257691367991533587),(403,103371201177185291808202822),(406,886437612163876186140134916160),(417,59822521210098784730594229708680224808),(425,9187573055923462529205),(426,1414234198319259698),(427,136905372328105),(428,96768433111086),(431,53171716140775940716398939242125008902),(441,702645112874147868),(444,14832845001),(448,1117024663345430617),(451,1117010367815032890),(452,869290946692620441),(453,12765628834200420999227),(454,599232500034115663481835536518),(463,136901614207129),(464,75264192533143952200892568),(466,1085468127255666827),(477,12987084355170455969824),(489,2250764014361208225820),(498,869295894494969993),(499,7121285483449277431961),(500,128656685801578),(508,1441187618913386528),(510,1121502422705201312),(511,1581110),(512,8080619774019407945867),(513,1288131758478589966),(519,1360149213027319825),(520,846816881224440323224990384150),(521,102262299353139),(527,106113609998393),(530,9187573047676252905653),(532,846849518089030855946956030024),(535,1040448076048335047),(536,62566634017987515883192342),(537,10552519497145680920598),(538,14631256091),(540,15053119674932378468377),(541,576510785048805395),(544,599232500292500697545736077446),(548,576510784042172445),(550,9150449853955188408377),(551,34758794277445106273533967),(553,8892262988718240293006),(554,66800678634040638034854036),(555,128102769434758),(556,8892371093803075444872),(558,27506161805062804009533446),(561,136905640812658),(571,38687876996188294187581465),(574,8929206034605582499975),(582,9187564043226314039467),(583,128657693171867),(586,132505983983792),(587,1099002567986659442),(591,129208120270962),(593,136355885252723),(605,8929061902373466005673),(608,104576326557677773400432651),(609,8633913992243559088167),(612,27506272503542194532073478),(615,86445058975838579231752206),(617,8523229028602338467990),(618,1089990971020664967),(630,71335294362919492103053487),(632,9187568539678109270162),(638,3506368),(639,157240296472590),(642,1049465720663236750),(644,9187559539076595622088),(646,75264635128894884081246356),(648,465519862336850895076083253388),(649,75264635322563962112106638),(652,4722780864068981317664),(655,846825948315481241548315213846),(656,8855473083360102178855),(671,284758549830683712087677796358),(673,4746653365566915461945483857084550),(675,1121528813870080169),(676,96768768434215),(678,1094492921246458006),(683,1121523314298642585),(684,4132543606550396543020),(686,4722830383870988599310),(688,8523238035801190350995),(689,8855202846491604951089),(691,100617059360889),(692,12765664863547799822362),(694,12765664862997775466555),(696,113812742455435),(703,3431499767861029175324),(704,66196547657538609962229900),(705,121510733349021),(706,131954281414720),(707,14832844956),(708,2398342472750273396758),(710,1794162),(719,1532018),(726,119310837670039),(728,869298093518168209),(737,12886179873),(738,13208413748962376736809),(742,15053083657681976754216),(747,1053962173196869770),(750,70729023460508926341406892),(754,213311497658440),(760,8486488680436113793171),(761,100617461899411),(764,130305953980587),(765,13824811023),(766,10469728283),(767,927841588460568591),(768,9187577558973266985127),(770,14631010331),(772,136349106503713),(782,4464621020978478514208),(787,71032915271017248731816070),(797,960749673774033640112840310822),(798,11806425149670160719904),(800,9039877491847176020118),(801,968376736571383955),(802,932341339932188806),(804,8929264587446643253417),(809,4132561606655254822952),(810,112443752355270242096021554),(820,65289927291486859166933138),(821,6288141257870824840332470433357874),(828,932341341542989970),(829,1121502422705283248),(841,3539072),(842,1080990362527006776),(843,11806461178465904492561),(844,9150620994039631102016),(845,103367400792108542871592982),(846,96722588789153246367678496),(847,1121493075581141025),(848,213856219643910),(849,120410415939723),(850,216055242899462),(851,218254266155014),(852,213308745809960),(853,131954348793902),(854,222652312666118),(855,224851335921670),(856,224853617901608),(857,75264524642109967430238414),(858,3449143),(860,3514655),(861,3547451),(862,3383424),(863,1040432681274703918),(864,2398346971950310670350),(865,9187564043226314096814),(866,132504104665261),(869,3383583),(874,3547423),(876,33852284366665173325643792),(877,220455571390504),(878,1116998272919207993),(879,3187043),(880,106114953126063),(881,3186983),(884,3186987),(886,14905446625006609326090),(892,3547439),(894,12766200861180407021594),(895,981868287690989591),(899,132504104607790),(900,3088695),(905,3547447),(908,4722848401019082522671),(909,539804123670973337397513945110),(911,13208332681418425950255),(913,9664323599),(915,1121514516997619865),(918,3394597262067920928800),(919,3547457),(920,576491542320398358),(922,3187015),(926,224306009833544),(927,3318091),(931,7896138818633998917771),(933,38688983926947801589170246),(934,3514703),(935,34457559077345613054541842),(938,3383639),(939,65894057930196373654405152),(940,3449175),(942,3514711),(944,1121515067424448672),(945,3357676757270472687630),(946,3514715),(947,869289296619839633),(949,9187559539076192723097),(951,3514721),(952,129206509232267),(953,71032878224385271357874344),(954,1085473625149415596),(958,3449191),(959,113259563843727),(962,198467486580808),(964,1121502421832769696),(965,3416427),(966,3481963),(970,1540340479806816278),(972,103915594293390),(973,96218677321870),(974,3449203),(976,96718788228419618752167965),(980,4722848418613416312911),(982,3449209),(983,132505983885488),(984,869298094323687584),(985,128655746220065),(986,1085463728604979342),(987,576496490458251296),(989,3408000),(990,3440768),(991,3473536),(992,869295894427836569),(993,119859653066785),(996,1121523862846480534),(1005,1080983767805976603),(1023,119859250954267),(1024,1121528812863561843),(1027,96218407903247),(1030,72543149938081232161833048),(1031,869298093652418713),(1034,136353267253361),(1035,136903762042904),(1036,8523413693780991590574),(1041,117659959230487),(1046,1040455772025577647),(1051,7969808679346279465096),(1056,127008023109647),(1065,869290946961080462),(1073,100616656707630),(1077,128657490829387),(1080,119854485659731),(1091,4722884447410435317786),(1103,136355549659256),(1104,15827824379233628250182),(1105,2629919),(1106,1085473624679514269),(1108,1080983769819512859),(1109,132502896615590),(1110,136352327729185),(1111,1288079525166710806),(1112,986402131471908998),(1113,113813010899089),(1114,38688024556625685391785998),(1115,3088705),(1116,13356465085309967097903),(1117,119311441690777),(1118,12765664862997775466522),(1119,1035947773545725979),(1120,869291496649851040),(1121,968389932254576791),(1122,13893189647),(1123,576527280542253112),(1124,9150666030035837517881),(1126,3481959),(1127,4722884455657577693222),(1128,576527279736946744),(1129,9150666050926625734784),(1130,13892149319),(1131,792356585258758943291015036960),(1132,127008023109834),(1133,9150666051479267770566),(1134,118211393167499),(1135,954876934080757899),(1136,113813010735243),(1137,129206509478030),(1139,1058448728514674830),(1140,11142297321521979711530),(1141,869295894763348113),(1142,64986551913254707258335368),(1143,11806425149669892284448),(1144,3506304),(1145,102265050898493),(1146,932341891634348167),(1147,13892698183),(1148,118211392954503),(1149,106115019964449),(1150,1121502421430042769),(1151,129207314800838),(1152,1288079525166710798),(1153,11142315338119512449038),(1154,8043712770668483002454),(1155,8486322008206566809616),(1156,11437526296992653131814),(1157,1040451924875927691),(1158,113813212414091),(1159,105565598990369),(1160,166578159304718),(1161,157233853964302),(1162,17833685210871661313736710),(1163,1044962122311065775),(1164,1121523864993988761),(1165,136904768463029),(1166,1085473625417785504),(1167,9664061455),(1168,3416379),(1170,102814874558598),(1171,986407080079843475),(1172,3481903),(1173,100954161428869262558674958),(1175,3247018808627060539418),(1176,2547999),(1177,9150638968851158327395),(1178,120410415964299),(1179,1040455773166362759),(1181,869290946961080477),(1182,1040432131183337622),(1183,1117010367546597430),(1184,1121530462063755417),(1186,842269349062525062),(1187,213310893555784),(1188,1085473625686343855),(1190,3416411),(1192,127008023109774),(1193,118211393167502),(1194,581901641567992283501677453446),(1195,579425459663930110096941596806),(1196,1040432130981970062),(1197,1035948325181448397),(1198,60150553536432805996773516),(1199,13208413754460270542886),(1200,842269899086766219),(1201,932347939015483531),(1202,1040450275608486038),(1203,972895731307700371),(1204,118211795427475),(1205,11585645181838706425882),(1206,1085495068377948360),(1207,1035930179346415643),(1208,70370891841550),(1209,8855473083357954695207),(1210,11806492703664302850077),(1211,16174678121),(1212,4722848401019082498074),(1213,1116994424628682904),(1215,16174678125),(1216,132502963200105),(1217,132503567728809),(1218,118211392684167),(1219,1040455771018895529),(1220,8486484158686758821927),(1221,8929174493463661822102),(1222,15680250435441118732358),(1225,1918659564040838266886),(1226,32340684347767820887670790),(1227,3416435),(1228,11142315338119445266446),(1230,1630414672786972770),(1232,113810661818503),(1233,8633913992245169733770),(1236,963872585039945786),(1237,8892389088408227872910),(1239,16107815056),(1240,963856092365529116),(1241,8043645190834743615543),(1242,118211393175753),(1243,11585073225236054728730),(1245,129206508986507),(1247,13355960682153647882282),(1248,16175136817),(1250,1080943079768596527),(1251,1121529363625943209),(1252,981886985562406939),(1253,118211594215559),(1259,55616380669045303061651592),(1260,7084387452663326171179),(1262,1121529363693240532),(1263,6490985163970653630572395663581216),(1264,8782716688778993169534749866459158),(1265,4722852930459380867114),(1266,7932924208295196278922),(1267,106115221422129),(1268,106115020226720),(1269,58337054090517623562469515),(1271,106115221528736),(1273,869289297358069913),(1275,14362288217),(1276,70374918914080),(1277,576511335945879578),(1278,10551947485560401297437),(1279,8634116677871190270156),(1281,130307833176236),(1282,7505387856700126030729720984199195),(1283,16644751449),(1284,1085497268139204777),(1285,86444911419900391755874318),(1286,136905372786864),(1287,869298094524833945),(1288,576510782230208526),(1290,132506856521949),(1294,1053962173465329862),(1296,1040449725517127830),(1298,13892804747),(1299,1053956124741828779),(1300,70370891874326),(1301,3209985700644520198170),(1302,1121515068766822581),(1303,1121502422638174368),(1304,1085494518957400233),(1307,810745250981281825),(1308,56825306493165181198278796),(1310,576509136654090262),(1311,576510784042172438),(1312,869297544769020057),(1313,55616491349509745386070151),(1314,576509136654090295),(1315,576493741612089370),(1316,576493191252230170),(1317,8486475169637500305608),(1318,13893189767),(1319,1121530462130856089),(1321,136904768421977),(1322,1035945575932575944),(1323,960732746783178471124440047654),(1325,1288077325875019802),(1326,4317051569790144544820),(1327,13208413754460270772294),(1328,86446239720610822038487062),(1329,9187564045424532250829),(1330,1121523315976364201),(1331,8560329705974331457736),(1332,1040455772629557383),(1333,1121530463808970968),(1334,11585037213481465954351),(1337,2596413366571885129873384928395282),(1338,74961333870937287085834423),(1339,1121530461929537689),(1340,1396163716999209010),(1341,8634112156672665083962),(1342,1040450275608510671),(1343,136905372827879),(1344,62567150450249943745183770),(1345,8634112154473641828406),(1346,1085496166949920910),(1347,224855966539786),(1348,1612416773058781282),(1349,13892698187),(1350,106114483200145),(1351,108861315211279),(1352,1053956123936522411),(1353,576496490189815840),(1354,113262583201825),(1355,186368428949510),(1356,109413756493959),(1358,126456722931745),(1361,576496490458316832),(1362,8486466158039527440518),(1364,91277847448039477437923375),(1366,1540278906819895321),(1367,792729753094414482),(1368,33853797224871843798065196),(1369,127008090284239),(1372,1932164099391881230),(1373,30830486416546749686562822),(1374,11544100917),(1376,120410416210059),(1377,118211594018951),(1378,14462706768234112671750),(1379,108207753172554966517997666),(1381,8929206035155875692742),(1382,1085494518957662409),(1383,1842015679511912458),(1384,132506721984657),(1385,12618550336945597931607),(1386,972895730301067417),(1387,1080983767806246939),(1388,544971292731113504),(1389,1085473625417654417),(1390,1085473625417687185),(1393,1121528812594897041),(1394,127008761258150),(1395,1040450275608019079),(1396,1089975025887764626),(1397,63475173277808086433841299),(1398,12618036865563303231567),(1399,8670902065329001414720),(1400,132506856513737),(1401,118761684885527),(1402,1666466566462398514),(1404,32038452888361113923944458),(1405,13651113095329265180691),(1406,1499200),(1408,8929061901822569136274),(1409,1121523315238314134),(1411,1540294300318351379),(1412,1121528814004502732),(1413,136903762043084),(1414,1121523315976560841),(1415,136902151184556),(1416,8560329705974532849870),(1417,136903761952921),(1422,1121523865061171353),(1423,17531343052985563827470346),(1424,8597218666330316988586),(1426,1612416766616059942),(1429,75264561576132710451806408),(1430,75264229494205337832972438),(1431,38689869442725882091987023),(1432,1288079524898250777),(1433,869297544769175725),(1434,129206509478086),(1435,1044962122311327951),(1436,1058472920455176397),(1437,1121498023584923801),(1438,1121515068766748853),(1439,9187564044322335940742),(1440,120410416398475),(1441,15089729419809256800296),(1442,127007486197961),(1443,64383048328715367900954771),(1445,1288077325875019790),(1448,13893156879),(1449,4722884429266077171738),(1451,9150512907648506642489),(1453,132506856521931),(1454,9187564043225576104141),(1455,1288072926284922897),(1456,1121528814071611596),(1457,136354006221005),(1458,1288112512663248928),(1459,10551947485560669921312),(1461,74962256293718162583183510),(1462,1121515066753458342),(1464,113812742193227),(1466,17531416866987303042629638),(1467,7626502960197297506168624367894600),(1468,130304208887976),(1469,544759813907237043329574289551),(1470,968375087236817043),(1472,1089990971155439762),(1473,1179761),(1475,1040449725315375251),(1476,9187523502031762817175),(1477,1121523315305160857),(1478,100067437764751),(1480,12618090910408166268950),(1481,12618090910408166268998),(1482,8855274888140710928435),(1487,1121528813870399686),(1489,1747458235386396716),(1490,134706416525492),(1491,9187564043223428407462),(1494,4169342502613838889009),(1496,117657945956491),(1497,113261912653878),(1498,28110587807869520008265734),(1499,131953610326070),(1500,131955221250102),(1501,599232500292505204447992463560),(1503,113813010899083),(1504,224854087524358),(1505,1747432393037717551),(1507,7383693398171521643463519716663340),(1509,1819489987075645487),(1510,1058459725644292241),(1511,75264524642109967228846280),(1513,11142090152090762821673),(1514,8486322025257252274310),(1515,32039412254177976394047494),(1518,130870942632526845019684878),(1520,869287647553724561),(1521,106115020071065),(1523,3506241),(1524,106115557032093),(1526,932325396946477190),(1528,106115288629401),(1529,1288079523354746894),(1531,118211392708743),(1532,8523382168583599734931),(1534,1103514961828012178),(1535,972895730300936330),(1536,136905372786861),(1537,9187564045425672847533),(1539,1245217),(1540,6125540257300004097690147737665578),(1541,14757908699015465558034),(1542,8782736489774992637541603795533838),(1543,1040432681274695830),(1544,8523413684433464967302),(1547,1040455773166624934),(1548,1612398074918617126),(1549,69823804979453883109982342),(1550,599232499111764944048062873734),(1551,1085473625686343726),(1553,747788327911460538984306098190),(1554,1053962721006289067),(1555,576524531696025650),(1556,576487143736950822),(1557,11437499272096421175334),(1558,977399330801049742),(1560,1044962121573064870),(1561,977399330532155534),(1562,6125867125761287662362824324538382),(1564,127008760782983),(1565,1121528813870399654),(1566,1053963823470960778),(1567,1049465171377447046),(1568,1035947225669755014),(1570,136905372827849),(1571,113262583488576),(1572,113259361722383),(1573,576504186167099414),(1574,4722830383871055749134),(1575,131954280882240),(1576,131955221332032),(1577,12886081569),(1578,131956832059494),(1579,136905372786737),(1580,128655343083563),(1581,927847080649941007),(1582,164378196393990),(1584,1058442131310518414),(1585,224306345467980),(1586,56826413423925238221193362),(1587,1932092074401251350),(1588,508942495779250208),(1590,8523413693231168536710),(1592,1288072927291588630),(1594,14631010397),(1595,131953878761530),(1596,131956026753114),(1597,3914970575483541142330184414994578),(1598,1040451924674601102),(1600,224308023312483),(1602,131957099675665),(1603,968374537145409671),(1605,128656686055530),(1606,119856431841359),(1607,119860593033306),(1608,1288149350665551919),(1609,1089987120515678387),(1610,1040445325121503367),(1611,56826413423925238221193367),(1613,83572548313112),(1615,72846414752956829064896679),(1617,1040455770549117063),(1618,127558852501670),(1619,1040432681274704047),(1623,136905372336297),(1627,131957033476281),(1628,13355929156955920621615),(1629,1121523315976298665),(1630,65894353330339971014918343),(1633,7018293144695921571928420030791706),(1634,101716906614955),(1635,869298094256513184),(1639,842273747645841542),(1640,4722830402015615115286),(1641,1085494515534741673),(1643,96768768655499),(1645,128104850071694),(1646,8597218683924583137414),(1648,1121502422637977753),(1651,14905261979072161218600),(1652,106114953126033),(1653,2914878330061172637728),(1654,1080970026058973230),(1655,75263159357832243644145800),(1656,119311374590104),(1657,106114214731921),(1658,9187568546825404866761),(1660,1318502717786347765770225310580742),(1661,23575750664013640577925126),(1662,1277985),(1665,13208386729564038815782),(1666,129207314800782),(1668,1179727),(1669,1687696),(1671,8744810635517526139046),(1673,74962293200719305290121384),(1674,96768767614991),(1675,6491138615640113003696900110884896),(1676,1058448728514699406),(1678,126457662332999),(1679,8892384588107202551974),(1683,113810930253963),(1686,136354877808745),(1689,1558304301049856011),(1693,13355924648408021327914),(1697,1085473625417834557),(1700,106115557187752),(1704,74962256293718160435437736),(1705,842273747646120104),(1706,869297544769167533),(1707,134706416476340),(1709,18438258805648117498970122),(1712,1841985993033531402),(1713,1085463728873414798),(1721,132504909906093),(1723,6936818046012461760659),(1724,1085495065290563751),(1726,1040432681274720431),(1727,13892935819),(1732,132506654736553),(1734,1040437628540108969),(1735,1121529363692978356),(1737,11437499272096421175318),(1738,136901614297260),(1739,576504187979350030),(1740,828762948898177171),(1743,70729023428980979902242951),(1745,963872585039691799),(1746,8486186851289478258711),(1748,1504245711217672239),(1749,1396163716999208998),(1750,6125438744705404038538038238920710),(1751,869298093987987513),(1755,1819518574713471015),(1756,968358042658816138),(1757,118207768879242),(1758,1121523315305357481),(1760,106115490054177),(1761,136355885498585),(1762,539805937133561809179447034001),(1766,869298093920878737),(1767,869297544030847121),(1768,1288055334098911249),(1770,15975425339125202829350),(1772,6863017558368784269427),(1773,6125540256393235927987932551790632),(1774,10847144907794660253719),(1776,127007485730951),(1778,1914089222441812010),(1779,932341891634380939),(1781,213858971246598),(1782,1121530463808970936),(1785,508942496047685664),(1787,4362567736),(1789,136905372786797),(1794,792729753094307879),(1796,1121529912375124149),(1798,213858702778378),(1799,869298093920854161),(1800,1085473625216540847),(1804,162181455118376),(1805,4722884429816101527578),(1806,891425031574052344718489354278),(1807,11437526291494759424041),(1808,767614100285683728870908674075),(1809,2176950012070290743302),(1812,1360184397399408654),(1814,7504788693721075031186426613301288),(1815,8195009592078595304595239553302568),(1817,222654258888719),(1821,132506990272657),(1822,1121528812594921645),(1823,11585037196439035723823),(1824,8892109854235006476430),(1828,8633913992795529773222),(1832,576519582752784426),(1833,4722884455657577725994),(1834,1010267275345448851108805279782),(1835,103916131229862),(1836,10551947481162623344672),(1837,2398310943704054120463),(1839,65590129361330985631858828),(1841,9150404801458388541468),(1842,103916399558813),(1843,1966224),(1844,96768164479022),(1845,3288653839),(1847,96718788228417418722279441),(1849,136905372278929),(1850,1121528813869981841),(1852,1121528813870096557),(1854,3283912301719798759430),(1862,842269349196734606),(1863,1966286),(1864,1288072927291637782),(1865,824254950418817166),(1866,1121530462130839705),(1867,1085466478122467473),(1870,12618469225971206258775),(1877,1121528813870317752),(1878,981902378725490711),(1880,98967926169768),(1881,70374851715098),(1886,4381530368342877992106098368331910),(1887,55919313131750608111542412),(1890,963870385950048399),(1891,66498483964537087903039633),(1895,2068966728099994729561739118305286),(1896,4464621008333423632416),(1899,131955221282874),(1901,13208954221050171277350),(1903,1121529912375025817),(1905,75263491412736369298186390),(1906,111829881506892948957519927),(1912,102265050841121),(1913,108203104088588605979025455),(1914,1288061931168702478),(1915,1121523864994062489),(1917,1288149352677900302),(1920,10470162465),(1921,869298093987930257),(1925,8855491099955487432747),(1927,1080963428250927248),(1928,927843781712404495),(1931,12886147105),(1940,1117012566838542363),(1942,16644243545),(1945,1966159),(1950,1121502421430018193),(1954,10201727009),(1959,869295894763380881),(1963,38690090853206458142228512),(1969,66498041350774506225090708)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2526713 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16822adc62d0cc1 0x18e444d459b8c5a 0xfee04083fa8b43 0x163a18ac62d0629) (w 0x204337458f8102 0x16de04086708b57 0x226a2e3c0810cd9 0x138c44d44df89be)) (q (w 0x13ae31684ea89c7 0x13ca277c62d09dd 0x13a444d44f38c5a 0x139e273889a89d3) (w 0x1a422e5c0810c3d 0x18b418c45df8c5a 0x178e316865e8633 0x226a307c6571135))) (q (q (w 0x2041fb43118622 0x187e040897087ef 0x2772311c0811169 0x2044fc46258c5a) (w 0x18e604087308c63 0x2b2a31fc0811489 0x2043a546478c5a 0x195e04086bc8c97)) (q (w 0x1a4a32cc081118d 0x2043de465d8102 0x198604087ba8cbf 0x1efa333c08111e1) (w 0x2043d4466d8102 0x19c60408a488cdf 0x33d233ac0811451 0x20459746778c5a)))) (q (q (q (w 0x49e31681268d07 0x2c02342c62d1839 0x18b459546878c5a 0x1a460408b768d13) (w 0x271a349c081119d 0x20452346b78c5a 0x71604081c48d7b 0x2e92363c0811b2d)) (q (w 0x20438c46c98c5a 0x1b4e04087b68da3 0x394a0ebc08103ad 0x20461446d78102) (w 0x146604085188ddf 0x312a378c0811899 0x20475946f38102 0x1bde0408e6e8deb))) (q (q (w 0x3d5a380c0811c35 0x18b40df470b8102 0x1c3604088d0837f 0x12ea387c0811019) (w 0x20446944bb8c5a 0xe36316838c8e33 0x1352398c081147d 0x18b44c544d58c5a)) (q (w 0x11f6316847c8e67 0x1922220c62d0881 0x61c44d46498c5a 0x1576040855c830f) (w 0x278239bc08111ad 0x18b457447398102 0x1d2e04089fa8e77 0x2f7238dc0810e35))))) (q (q (q (q (w 0x204443475b8102 0x1dee0408a928ed3 0x30d23c0c0811819 0x18b45dd47838102) (w 0x1ea6704889a8f23 0x355a3dbc62d17f9 0x20409747b98c5a 0x1eee0408b52825f)) (q (w 0x1e823dec08114e5 0x20405e47a18102 0x1efe0408cd0817b 0x39423e3c0811421) (w 0x2044f147cf8102 0x112604084488fa7 0x2921ddc0810775 0x20451e40a58102))) (q (q (w 0xd4e1a9889a8fbb 0x370a183c62d060d 0x18b46c747ed8c5a 0x13c631684f08fef) (w 0x2e02091c0810245 0x20461347f98c5a 0x1096212889a9007 0x25d23abc0810ead)) (q (w 0x204551480d8102 0x5f6040817c90df 0x62243ec62d12d5 0x28c44d41898102) (w 0x82604082088147 0x10e2443c08112f1 0x18b40ce44398102 0x15362a6889a833b)))) (q (q (q (w 0x324a1afc08106bd 0x204218462d8c5a 0x11de04084768863 0x226a21dc0810875) (w 0x20413343098612 0x99e76f889a8103 0xf3c1d8825f07f1 0xdac1b383450d52)) (q (w 0x19021d8c6bb0e5e 0x2504393811b0aa6 0x1ad432f46418722 0x224e29a870c8e4f) (w 0x226633685931bc9 0x222a44dc53b10fd 0x1e342f688a78b26 0x22d611986030cda))) (q (q (w 0x22423c8c7911495 0x13ba45ac5f7116a 0x280c30a85750832 0x15c004826f0bee) (w 0x18845b68d50918f 0xa7c343852716f2 0x80c48b882d0c92 0x95c02980090b36)) (q (w 0x1972465c5f704de 0x39c0cb48cf8df2 0xecc1b28d4291a3 0x234e38986bb1856) (w 0x197246bcd790b69 0x20c444e82f91baa 0x234c32e48e5908a 0x2114418885705f2)))))) (q (q (q (q (q (w 0x188466b81e511ca 0x231c465848d11ae 0x17e411985df0c26 0x9bc12b88b50b36) (w 0x18842da42578bee 0x4341a745f99a1e 0x31a465c2f9118f 0x31e63a86670eca)) (q (w 0x1a3c063895d1a15 0x30442da85d30c42 0x1445a859b00f6 0x184c1288053009a) (w 0x1ee13785f704ae 0x95c063c68f018d 0x16bc54748d38bee 0x1be431580b3051a))) (q (q (w 0x794377865d0546 0xcd401c835b1036 0x2de4469819701da 0x184c20a807b1462) (w 0xf0c1288a030c2a 0x1340298257077e 0x9bc119800500ae 0x13645a85f70b36)) (q (w 0x328c00588d1018d 0x235c2e98b790c42 0x184c45a859b04b2 0xefc50186150932) (w 0x17dc026825b078e 0x1f4c433404d84de 0x17dc11986031122 0x136026858d1102)))) (q (q (q (w 0x14e1a9859d0849 0x21e4482898d0cd9 0x2fcc404407b883a 0x164c3e3880a8167) (w 0x1b5446680b30b4a 0x69c059c65d0cda 0x280c1ab8b7911a2 0x25c03b841d0932)) (q (w 0x1ec1df83c70016 0x105452684430a2e 0x12b4148862b0b76 0x96c347859f04b2) (w 0x185424884a91afe 0x31e2fb804d04de 0x38429686dd1125 0x2cc0cb80cf0192))) (q (q (w 0x2274116840718a6 0x279403d80c70256 0x105450184430a2e 0x1dc254841d0932) (w 0x29340058295012e 0xefc2cf868f078e 0x18ac2dd825b0786 0x96424884ad0522)) (q (w 0x17dc02686151afe 0x24f4505407b84de 0x2fcc0d2880501ea 0x21d429d8b928167) (w 0x167c05986cf0eb2 0x3d449e8eac8167 0x69c0598880818f 0x362444e8b7911a2))))) (q (q (q (q (w 0x166c03d82e3091a 0x1a3c2cf83bf0786 0x25c148800b078e 0x96c12c841d00ee) (w 0x35fc25484ad149a 0x280c30a84910932 0x184c026826f0bee 0x9ea026c5f704de)) (q (w 0x200a03dc2a30816 0x1aec1798e3f0652 0x16f468140b38cba 0x69e18785ca8257) (w 0x2072116c75d0ccd 0x95e41e883b1de6 0x18c212cc4bf1759 0x3bcc40f426f8aee))) (q (q (w 0x202a13dc84d109e 0xbe40be42e38362 0xd4e29a826e861f 0x2e420bfc41502fd) (w 0x13040d1435b845a 0x11142f286a102d2 0xd6c082810b0c62 0xf0e33387650d72)) (q (w 0x1bc2248c8cd0cd9 0x43433a449980fa 0x92e1258de68b7b 0x19522e5c1ef0ddd) (w 0x1ac43d187870686 0xd0e1b3836b0db6 0x174e0ee82490045 0xdbc2e388b707ed)))) (q (q (q (w 0xd2c6ee83488bef 0x20740c488248c27 0x188647d8c528c2b 0x1b6e5f8802f02a9) (w 0x78a117c22f02a9 0x102c2048227066a 0x102622780a4844f 0x113e2ca8db70c65)) (q (w 0x17aa36ec37912d9 0x209c5418899008e 0x134421440479052 0x15fa214c5e50e6a) (w 0x140427547358896 0x1e8e3ce865e8a03 0x38b23e9c50309d5 0x28344d74805879e))) (q (q (w 0x202e07a87809013 0x3aac535833703c5 0x2ab2449c2cb058a 0xdbc1fb48b589a2) (w 0x23466338666916f 0x1ace5e786b31001 0x12a469c8f310ad 0x14ec30e48d780ea)) (q (w 0x47c0ce48e586de 0x11f608f847c91e3 0x102a158c2b10931 0x2fb4629449987b6) (w 0x237446f84a891e7 0x3c607884ae91bf 0x23ee41f8c691065 0x2bf40de80f501e1))))))) (q (q (q (q (q (q (w 0x107426388d0920b 0x241429480f510ea 0x3540138128920b 0x6ec3ea4027920a) (w 0x35448286689247 0x642334c0270a4a 0x14402481918392 0x3c04005847b0962)) (q (w 0x19a408c80f118a6 0x140c28380d501ea 0x149429482f50c8e 0x2fdc09044b1804e) (w 0x3546dc80268a07 0x19a60db87e68a0f 0x241406a85070a05 0x12c417284b1004e))) (q (q (w 0x14a447f80270a52 0x230c01342e5804e 0xb9450e44b18ae6 0x149429486470832) (w 0x237a172c4b1004e 0x9c29482e509be 0x9c29484ae85cb 0x9c010800a804f)) (q (w 0x27ca010c2e501aa 0x203c63d4027951a 0x349c5ea40d587b6 0x7404c8c3314fa) (w 0x14aa172c021000a 0x12c6200842d0aa2 0x102226fc0210a55 0x209c43b883b02d6)))) (q (q (q (w 0x20fc4af88428a07 0xd3c2dd82f9163a 0x140c41881ef0b52 0x7432f877d0d6a) (w 0x9cc470818e8a07 0x283c205813317e2 0x167424b45078392 0xc4c281849785ea)) (q (w 0x198c1ed8313803a 0xb6c114815501de 0x2fc40f1840d0ec2 0x10745f1850707c6) (w 0x206c0e480f509be 0x29f409084b105ca 0x7400281290042 0x143c07781908453))) (q (q (w 0x107421683130836 0x72400e80d50a56 0x16425880f514fa 0xb9440d804f08e6) (w 0x4a401082290242 0x2822010c01d000a 0x9e45f881e3045e 0x63c0c883e107c6)) (q (w 0x8446e841b01de 0x11ec02c8473009e 0x4a409081c90452 0x22ea010c01d000a) (w 0x4a40108527121a 0x8600e80050242 0x26bc02880670161 0x2e2027c8bb0392))))) (q (q (q (q (w 0x78c4d7805985b2 0x13c0c783e107c6 0x4d409d88bb00ce 0x1409081c90252) (w 0xf92027c021003a 0x1409081390392 0x48409c87c1003a 0x2fc2058c01d000a)) (q (w 0x724058815513d6 0x13c00e80050242 0x35646787828163 0x26ba077c1c913dd) (w 0x3bc0f181358b62 0x2c407681330042 0x3be00e80050242 0x4ce4b9827f081d))) (q (q (w 0x16409cc021135d 0x4c40778be90316 0x7400281210162 0x2fc41f2815480b3) (w 0x7241f18be90306 0x4d401381388163 0x8402780590162 0x8600e80050242)) (q (w 0x2472013c5db1231 0x1660e4804f8732 0x1643e088a517e1 0x1409081c90042) (w 0x73c0f14021803a 0x2c650385b680b3 0x63a077c2d51ae5 0x8840f1413181da)))) (q (q (q (w 0x83209ac9e9081a 0x4e600e8caf141a 0x4d209dc9831a25 0x2c2c55941359276) (w 0x1620c8cb5d02ab 0x64a0e7c38917c6 0x1dea0c9c58302e2 0x127c40c42298372)) (q (w 0xfec40381a4845f 0x188a13cc72f0daa 0x148c65e42d580ee 0x2140b481a285b7) (w 0xc4e07b8d6085cb 0x68430f8165159d 0x3c5c21c82e50626 0xf9632e86d50fd2))) (q (q (w 0x103e2f382e90f9d 0x14ba114c2bb0451 0x169431b841d098e 0x68c45183fa885b) (w 0x12c632d841a88f7 0x137e4738d190419 0x1dca281c4e1168d 0x2ed428e450783ba)) (q (w 0x15ec2bc8a5c8a1f 0x10dc31f88748a4b 0x2a343b34527883a 0x154608e8bf88a57) (w 0x15ce32b872913bd 0x15ee4308b5718d1 0x176e32e808b0eb5 0x198e0f980431c19)))))) (q (q (q (q (q (w 0x38cc14680430345 0xc7c5e18bcb1c1a 0x1ae4335834d0182 0x15cc56c86b51252) (w 0x25cc32f866d0cce 0x232444a882b04fa 0x166c273466b87da 0x24404a800b166a)) (q (w 0x25944a884371176 0x21d45108b6b0fea 0x187c5a580f501fa 0x1d8633386b91056) (w 0xd24706831f0d51 0x1d841418083069a 0x1ad415289c50552 0x20ac32f857315b2))) (q (q (w 0x19ac1f688c9112a 0x59400a8aba8ae7 0x19d44688539007a 0x19ae268835b0c3e) (w 0x179212ec1cd04b9 0x1ae425a82e51c1a 0x1d9e33386310ec3 0x129435284b51589)) (q (w 0x199c30f874d0212 0x1f0611986708ee7 0x682403cd991bb1 0x6fa407c34b1262) (w 0x28e2451cab30aa6 0x12843ee48bb80da 0x80c25389a29187 0x396c37748cf905a)))) (q (q (q (w 0x237e33689291332 0x166a470c5931119 0x39f446148e78d16 0x19d430f81670112) (w 0x24361e583b2920b 0xd5614c83550809 0x206a48ec4b3027d 0x3a413b42098412)) (q (w 0x22a417c880e81d3 0xc842924277907e 0x1eb43b685ab0b1e 0x28ac36786cb088a) (w 0x3c0a496ca5b125e 0x6f4496492f85a6 0x225441588511192 0xc842258524925b))) (q (q (w 0x1db42d585b70b1e 0x203c36786cb0f5a 0x45429643218342 0x2642b9881a8897) (w 0x254451084e70016 0x203e47c881a8a4b 0x162010c0090041 0x367c72440598712)) (q (w 0x11260d884488713 0x288238dc3a70e35 0xa22498cab30ff2 0x24e61fc8289875a) (w 0x1ae439786f90346 0x20ca49dc4fd0cba 0x20ca0dcc01d0372 0x1f340dc801d0412))))) (q (q (q (q (w 0x6e623c8bbf126a 0x215c15688c51205 0x206c00e865d0df2 0x6e44488479177e) (w 0x1a2c34789350fc2 0x82602886a28373 0xab63e483851711 0x231603b80911845)) (q (w 0xfaa0eec1dd0419 0xb346e689e9026a 0xfae62084aa841b 0x182429d822d0a35) (w 0x23cc7a28153073a 0x6e409488750352 0x131c2288c41083a 0x24400284430012))) (q (q (w 0x1ec06a44ab8d46 0x1a2c2ba818d142a 0x3d14255814d0d1e 0x110c61f8c4108a2) (w 0x1dc560881b08f2 0x2409481a90122 0x2d0435181b9000a 0x1004277858c80f7)) (q (w 0x3c042c08b450012 0x24423c807b1e8a 0x1ee0d486a30092 0x65420683e317e1) (w 0x35446e858281ab 0x197437c87830546 0x3c04347890b0d16 0x2400288f31e8a)))) (q (q (q (w 0x24403b8ac11036 0x1ec0d486a30092 0x17bc44140498372 0x11c23481ef00f7) (w 0x9fc00b86af0e92 0x26642d48882808f 0x187c0d180bf008e 0x1df433386b904ae)) (q (w 0x1e0c330878b0cbe 0x241a023c65d0df2 0x24604888c50266 0x180c2dd8483008d) (w 0x18a4315841d0836 0xa8c04884a9136a 0x306c32e86f90f06 0x1374345868f0b36))) (q (q (w 0xec002855f093a 0x1dc560881b0372 0x11e42c680490d46 0x125427f852c808f) (w 0x1be43c182a30122 0x2364333865d0d72 0x11c347868b0aea 0x2b0440d81b908f2)) (q (w 0x11e02486a300ee 0x199c35c8b4b176d 0x2d2c418409180ee 0x1a8c03b86670d72) (w 0x6e402388750092 0xbec1a740478412 0x19d40b189048093 0xca41328ab081ab)))))))) (q (q (q (q (q (q (q (w 0x1c346fb877b096a 0x1ee2094c1bd0cb2 0x98c1214133867a 0x6562308d3b0bd6) (w 0x206a0dcc4c70ec5 0x80c5d342099346 0x95e2488d028487 0xdbc2d5862f0695)) (q (w 0xbee461861e84c7 0x1ed2200c8931419 0x1ed2228c203012e 0x2c1c0b640938126) (w 0x1aa20b6c69b0842 0x10c1da44799c1a 0xd1433a44838766 0x254443a43458d7a))) (q (q (w 0x20fc17c8a2b0923 0xfc57c44959152 0x1af43dd8189079e 0x12ae1b3836b05f2) (w 0x372277c9d9109d 0xfc41d945018a02 0x197435a86bb1b26 0x22621f8c2f90cbe)) (q (w 0x14dc22e45818102 0x134418e864b0a72 0x1d7435c84210d06 0x268a22ec6670eca) (w 0x1b1a0eec25b03ba 0x2e54415425b8842 0x17be1b2877a8b57 0xc32269c4d3181d)))) (q (q (q (w 0x1dc23d4609991a 0xd940f283488c5f 0xf2c11984070532 0x1c4438e89b70772) (w 0x119c357429985f2 0x15ac00884d70e7a 0x1f1c33a874b0dea 0x57e333876502be)) (q (w 0xbfc1ba831f07ed 0x22421184a485ff 0x212c0b5883286eb 0x446352811087ef) (w 0x15ae4a385410c61 0x38343b38541128d 0x1a0e33386b905ca 0xf341e782110579))) (q (q (w 0xaf645b8ad91212 0x81e103843d0b71 0x314a21ec75b0cb9 0xd22351c2c30582) (w 0x31d4387471183de 0x1c0420f86388e1f 0x1a7c460441f85f2 0x1a7e7a281a9059a)) (q (w 0x1c7611a823b1325 0xf8402f8227031d 0x1e0e3528740844f 0x1ee608c80210015) (w 0x54c0c6818b0281 0x23b43dc814b0306 0xb642d880330732 0x301a019c1a9180e))))) (q (q (q (q (w 0x5060198be91e06 0x89a08cc1191485 0x3b408c800b02e6 0xb4c0d48ce90726) (w 0xf9a0b9cc070282 0x5cc0b781e30616 0x5041698033180e 0x1fb4096818682e7)) (q (w 0x32c0c780d7067e 0x2a405685530326 0x454476814f006a 0x28940c340ad81da) (w 0xc643f6833e825b 0x6642a98175025a 0x8402f814f031e 0x3b408c80ad0016))) (q (q (w 0x5cc0f1801d0726 0xb4c01981a9180e 0x33f40198be90282 0xce0dd87e08043) (w 0x54c298801f08ad 0x860108032803f 0x1c32056c4a70935 0x3314150411992ee)) (q (w 0x84046412d853e 0x50629a8ab28043 0x206a0a9c60f092d 0x3647634173812e) (w 0x3844b4852d0836 0xc1440d4175822a 0x61e168881a8307 0x62e07683dd031d)))) (q (q (q (w 0x14ca0c6c2af0879 0x78a0c7c531185a 0x6a41f083e317c2 0x37043d942278f66) (w 0x16c403581e30726 0x397a035c7b3044e 0x149c25743199d8a 0x52c01780a907d6)) (q (w 0x123c00e88290632 0x7436d8ebc8153 0x2a41f4414b9e9e 0x28e40cc814b0a6a) (w 0x78c16f80ed111a 0x840d48f4f080a 0x1ac3d982270b62 0x2e60a480b88153))) (q (q (w 0x2d40c080510015 0x1ac0d48a390172 0x2a41c981e305a6 0x3afc3d982270b62) (w 0x2a41c981e305a6 0x1ecc11385b10352 0x24bc0f1405180d6 0x118a054c5b10726)) (q (w 0x14d45b1833f06b6 0x3d3c22a814f03c6 0x34443c810d0152 0x32c51c817101ae) (w 0x16c4035805101c2 0x8443a81a9044e 0x1463d9801d1052 0x14602881b70fe5)))))) (q (q (q (q (q (w 0x1f640e18a0f0fe5 0x3212035c7b300a2 0xf841f181e3009e 0x1ecc0e187f300d6) (w 0x13e02887d90352 0xe4c0f188a51909 0x70c3f9804f0732 0x1ecc0d480510fb2)) (q (w 0x2bcc3a5404f85c6 0x1d1423640518cea 0x279c378406b8d4e 0x2e602686288153) (w 0x32e39884b30d05 0x1cc206bc1150015 0x130c1a740ed821a 0x197430f871300ee))) (q (q (w 0x2c8418b8a26822b 0x1c4c1a541498c56 0x53e0b286748297 0x60600980150d25) (w 0x70e02180450f9d 0x89e755833714d5 0x206a171c21717a5 0x92440d4317858a)) (q (w 0x3e607c881a8493 0x21fa0fdc1fb1035 0xf3c60443199722 0x77e0ef881a866f) (w 0x14721a5c16b0641 0x1eb435a875904c6 0x2f9c1e188a084c7 0xe4e0e181a286b7)))) (q (q (q (w 0x5401e848b0a1d 0x187c318875d088a 0x5633387dd0cea 0x10a21ccc4350ce9) (w 0x18c43ae8b93088a 0xd5c40d43c38cce 0x68c022825a87c3 0x12d4576813f010a)) (q (w 0x42c36a87590916 0x1efc32e865f0c62 0xf9e25b85aa87c7 0x7d41f5c6ad0dcd) (w 0x22f45eb81a28853 0x199c3b286b90dea 0x2140b380a4887b 0xdc40fa86e50d4a))) (q (q (w 0x1c4c17c8d93069e 0x98c18c41f58cba 0xc663ac84110eb2 0x30aa1b8c6491aa1) (w 0x10462dd85b70e12 0x33ea22ac53b06b5 0x42c357448f898a 0x1bd45438c62892f)) (q (w 0x2082253c3c30cd6 0x174a261c10d07c6 0x20541c042c5858a 0x130c00a450f8a76) (w 0x4fe25e813e8987 0x79444c898104ad 0x2d9c422451d8466 0x6222d8c8811062))))) (q (q (q (q (w 0x20744e484a70982 0x19aa260c6670eca 0x130643a84c1021a 0x78a2e9ca5b1985) (w 0x4b4607426d84da 0x1b6e29d870a8c93 0xc86086836f0641 0x2baa283c2c30a0d)) (q (w 0x13a4188811302e2 0x1c2670c861289d3 0x1de20c2c1851695 0x206a3a2c5990d5e) (w 0x134c324474b853a 0x112441246498406 0x19223dcc81d0ffa 0x19d40d180f500ee))) (q (q (w 0x21123dfc6670d72 0x1fb644087bf02d6 0x210c40e84b50d05 0x162c3b346838966) (w 0xaf617c82bc8b17 0x19d40d987611061 0x6ce33386b90346 0x1fb415b894d086a)) (q (w 0x1b1e00c86c68ec3 0x22c3f6cab90ccd 0x17dc0fb48a19036 0x1b942e4864f079a) (w 0x1a943c3873d1786 0xaa400b86af0d42 0x11b400c8da88b93 0xebc717873f0d5a)))) (q (q (q (w 0x1d8445045f7851a 0x22f23b0c881011a 0x1dc4a888751516 0xadc0c4894d1143) (w 0x88c40d48a582d6 0x23063b0830d0f7e 0x230646088a51089 0x6220a0c14110e9)) (q (w 0x130442288419082 0x1d842d188c110ce 0x12a674e84a89183 0x1d8c367845b0eb2) (w 0x339a3acc4d11202 0x1ab405e8697079e 0x1dc24840bd8d42 0xc0471987048d2f))) (q (q (w 0xc02382c31f0603 0x219a461c31f0182 0xb544d147618ec2 0xb5668f87470546) (w 0x116c03b81b914e9 0x236425784150832 0x1d8417a843713fe 0x134a0dcc8451182)) (q (w 0x22ac16a81e301ea 0x2bf41b2822115e2 0x221a16ac2030612 0x5ac0be843b0e0a) (w 0x403b84ad08b6 0x206c44885a30682 0xbd442281b905aa 0x2882000c8c10ec2))))))) (q (q (q (q (q (q (w 0x26c3b184c701ae 0x5fc239845b00ee 0x2acc4ff88d9095e 0x230417a8845086e) (w 0xc8441841b98ec2 0x215c0b5889d140e 0x2114000887505ab 0x35a0dcc8c10372)) (q (w 0x1d8c2638a211586 0x12bc0bf845b00ee 0x2acc4ff88d90ae2 0x2304422822f086e) (w 0x35e00081b90ec2 0x35c43a82d51089 0x2662000c0011182 0x16e425781e500ee))) (q (q (w 0x14d40f2841081af 0x5fe5598c17166e 0x604680011101 0x6e62938b510149) (w 0x1efa117c7bf1035 0x11ac21d42d582d6 0x7cc1174321847a 0x10460b58222845f)) (q (w 0x31e420882d51035 0x11e216ac0011dae 0xf3c1e6803f0572 0x19c467581890e62) (w 0x20bc44a82f90d7a 0x15143b3441182d6 0x232413b80cb8196 0x12dc00084111056)))) (q (q (q (w 0x416a8ed710ce 0x8ba13bc00118f2 0x19ac34b42d582d6 0x104624e85a30c3e) (w 0x63440d80970c91 0x1f3420880f5033e 0x129c43a4411898a 0x206c03b808312a2)) (q (w 0x10443df81a308d7 0x12742d186670d72 0x14d455983868823 0x20e4208883e88e7) (w 0x11aa208c2770002 0x12742d181890f7e 0x2d94324446b82d6 0x11ec39480770d96))) (q (q (w 0x302223dc16b07f6 0x11ac13b44a7847a 0x622208c8810822 0x20fc464849500ee) (w 0x104413b80011056 0x210c226861c892b 0x2acc29a884109a7 0x9dc24e85a30982)) (q (w 0x134a24ac4950822 0x50430e44d388e6 0x21ec41288e506de 0x424a814190fe) (w 0x228213bc41104ee 0x5ac33381890eca 0x9de0de82768823 0x1cc411780cb103d))))) (q (q (q (q (w 0x20cc1fb884b108e 0x10462088832892b 0x1cc403b810d0921 0x104424a44918312) (w 0x14ec25444119096 0x116c010887510aa 0x13f43ae8765117a 0x1044010887507ee)) (q (w 0x44288c471096 0x1cc213bc27710aa 0x8bc41580cb8196 0x225443d883f10c2) (w 0x210a208c0011152 0x38ca16ac86505aa 0x76c6ed873f0642 0x20c1bb837b079e))) (q (q (w 0x1be46348df3055e 0x1efc32e86f51036 0x12dc41a830d0312 0x31e41a085a305aa) (w 0xc8625b841085ab 0x1d9442f8d3319f5 0x4417a81030e9e 0x1cc437a86670452)) (q (w 0x15142a088350312 0x15ec5ab88e50c3a 0xc8418688651042 0x413b841105aa) (w 0xbd216ac00118f2 0x1324540432184ee 0x104637a853b097e 0x18642cb82610bd9)))) (q (q (q (w 0x1a4434e86df0d62 0x1eac3c589470e7a 0x12f425f85790e5e 0x195c15b837706f6) (w 0x20f430e86310cba 0x12562d1884308e6 0x1dc4a8841110e9 0xabc49d80870106)) (q (w 0x5ac44e87bf1036 0x444b82f5092a 0x104644082d504ee 0x187224ac4d3107d) (w 0xc0c53c44a9927e 0x116c4a8843b10ea 0xae43e688b3012e 0x8a440d8713056a))) (q (q (w 0x3b4432e8ad910de 0x210c40e844d107e 0x104416a82770002 0x3d404d85248607) (w 0x10dc29a834b095e 0x206c41588951566 0xe04496434b8ae6 0x4464834b10ea)) (q (w 0x5ac20882d504ee 0x124441742778606 0x1cf45a187bc8697 0x1bd42bc84bf020a) (w 0xdec41485190e62 0xe060b5836f06ee 0x21d41c080ed0951 0xb5413b834b1082)))))) (q (q (q (q (q (w 0x3b618183210822 0x50213bc09b0c89 0x416a841101da 0x2bf4065881e81db) (w 0x2154419884b108e 0x3b457e40cb81da 0x504248881e8283 0x3b442588330196)) (q (w 0x2ec472b81308197 0x1924182805700be 0x80c14f89a312b2 0x3b6151829a80af) (w 0x15a098c1bd0195 0x46284057812e 0x4340dc40018262 0x21d429d8afd1062))) (q (q (w 0xfdc42a80010042 0x17da000c0cb0262 0x1d340b381630b92 0x197437c861f0cce) (w 0x12cc0f982a50552 0x1cbc49c8867096a 0x32e2fd865d0df2 0x912098cad91061)) (q (w 0x265c065414198ba 0x2bea065c1f3056e 0x1cf433a80c30c9e 0x1aa43588deb0d42) (w 0x21c04183cf132e 0xddc1bd84bd097e 0x31a40c68df3056e 0xf3415c87088373)))) (q (q (q (w 0x4341314245879e 0xb56345800084c7 0x206c433808b0805 0x1ae41518365194e) (w 0x234c33386d310de 0x5744db88308607 0x197443786bb1cc6 0xc0e181884511a6)) (q (w 0x2662182c3bb1085 0xeec432888f0116 0x19743b686f9060a 0x245c0f2881b0cae) (w 0x2b342e88ae510ea 0x43406a43058b36 0x219c1dd882f0643 0x21d442286570eda))) (q (q (w 0xb542cd8acd060a 0xd2e416881a860b 0xc0c2c183051d1d 0xc0e0de85770002) (w 0x268a182c5290e65 0x27a02dc95900b6 0x17e402d80551c76 0x159c0ab83050aea)) (q (w 0x166c10387bf105a 0x5c1f581f680b7 0x59c0b189030422 0x8bc04586f31332) (w 0x1be41a085a30196 0x206a00bc8670cba 0x157c44e801700b6 0xb5400083030c2e))))) (q (q (q (q (w 0x20b454c843e80b7 0x5c058881b06ca 0x16c53385bb113a 0x185c2af86570f56) (w 0x416a88450b36 0x20c200bc2d515e2 0x58c2e4405b857a 0x26640f984b302ce)) (q (w 0x12e402d808b0de6 0x1ad432b8729096a 0x4c432e86f90cbe 0x219c448889d108a) (w 0xb5400b86170b46 0x22342e48998802f 0x12cc0b38163055e 0x8bc37984b51276))) (q (q (w 0x197437c85a30116 0x16c0dc886080b7 0xdc440d889f1dae 0x16e00b82d50b36) (w 0x1b8c6f581f30c25 0xf3408482110d52 0x22dc2c48c2b079e 0x20ac46485ab15b2)) (q (w 0x1ad432b872910c2 0x168c25b80cb8cbe 0xfec17c82448373 0x2d5c410857b1bee) (w 0x1ad432b87290372 0x3b5c2d180cb0cbe 0x6f400b805b113e 0x8e41d9401790ae)))) (q (q (q (w 0x36b437381f680b7 0x2a065c0871c66 0x6e653480470aa2 0x32e49d80cb0da5) (w 0x10740ab80af0ae9 0x11c41687bf119e 0x237a057c6670eba 0xdec1bb80cb1d9e)) (q (w 0x1cd405840cb847a 0x132c065848b0f42 0x2c1c3ee851b0216 0x2bc40d80d7083a) (w 0x14ec1dd85771122 0x1be4397855f0b46 0x195c3d5876d0cba 0x21141a086670eba))) (q (q (w 0x5c0dc8875113a 0x2be00082d50b36 0x1c3413286510ab1 0x113456c88b70cb2) (w 0x32e2d18473103a 0x35e418836f02fd 0x197c29d82631061 0x32c2cd80d710ea)) (q (w 0x227432e872f015e 0x32e00b82d50c2e 0x15fc20e84cb0a35 0x14ec25e84bf095e) (w 0x1d7432b876d0776 0x13d412c81c10cce 0x206a06bc55f18fa 0x35c03b8097031a))))))))) (q (q (q (q (q (q (q (q (w 0x12a426283770f96 0x197c29d82631056 0x21d40578495113a 0x166c00080cb037e) (w 0x2a00bc01705aa 0x5a057c203100e 0x200bc857037a 0x4ba000c0170b1a)) (q (w 0x1ca40ae83d1068a 0x4240d240178cae 0x35e274800a8197 0x632097c3af069d) (w 0xa6c40d417f8116 0x62453687bb00ee 0x197435d82f902d6 0x7064c2804a834b))) (q (q (w 0x10f2103ce051035 0x17bc1b0422f820a 0x10744af81e51cd6 0x1dc32f877d031e) (w 0x4142438bd6848b 0x96600887690ada 0x220a131c0850345 0x159c14f429b894e)) (q (w 0x1dc391881b05a2 0x199c35c81891cb2 0x211444e88671102 0x1d940b581b2857b) (w 0xc0e44081b38cce 0xaf642282bd10ce 0x12c2b380931a11 0xaf634582bc860b)))) (q (q (q (w 0xf3c01f8d1708f1 0x20c445b887d079a 0x1dc43a81c10262 0x10d477d873108aa) (w 0x1ae432b87291102 0x1aec32f86b50cce 0x21141a2c68b0cba 0xaf615e8001113a)) (q (w 0x225c25b834510cd 0xaf40008845113a 0x235c1828866857b 0x1e3c152860a860b) (w 0x7cc0458deb1276 0xd145268866868b 0x32e43e7848908b6 0x34182881b18b2))) (q (q (w 0x22442c986170096 0xc1615b878b1116 0x1ac40d2875309b1 0xf3c0f2810309f6) (w 0x29e431b8633079a 0x30ac2e282a30c72 0x4c417c836f116e 0x1df43ce83051062)) (q (w 0x164c32f872f0e26 0x222c44e88910cba 0x69600082bd108a 0x14d45038ad51e59) (w 0xbc08b802c860b 0xdf443387fb012a 0x12c18285b7096e 0x14ba016cd2d113a))))) (q (q (q (q (w 0x2c407a84c70a6a 0xdbc31c86370c3a 0x1074016883105f2 0x4ac52f87e103ca) (w 0x225c2c98d2d098a 0x1eac445889d1122 0x197c3ce877d0cae 0xaf40008845034a)) (q (w 0x1e9c5e38654805b 0xf341e786b10f26 0x95a04ac65f0f3a 0x1dec04a821b0422) (w 0x1ab208bc59310de 0x68c3e780110082 0xbf41d583a90cea 0x1ac40ed87a70caa))) (q (q (w 0x199c35c83cd079e 0x215a0d2c65f0f3a 0x12f4631402d805a 0xc160868588857b) (w 0x10d21a2c56706c1 0x12a1b0c02d0b1a 0x254c20d411f823e 0x1e470683b086e3)) (q (w 0xdee33a865d0452 0x19c205ec0790179 0xd94176877b01da 0x12c1a28567190e) (w 0x48e1b2812281db 0x12b4221803b0bad 0x9f403a8b5119f6 0xdc201dc077093a)))) (q (q (q (w 0x238c3f883458a9a 0xdc607a882701fa 0x3b440d81c10445 0x3a5a076c67501ea) (w 0xbc72080b7013a 0x41405e87e1038e 0x204c0768875036a 0x4403b804b0892)) (q (w 0x195c39488810312 0x19d407a86670d72 0x13e454b84da813b 0x37c435838b0876) (w 0x219c04282f51122 0x1d9444081890022 0x91428b86750cce 0x19d407a88810312))) (q (q (w 0x227404e88971116 0x40168361108a 0x3b436d887481db 0x2114016809d112e) (w 0xd8444e80011116 0x1b401a841a8003 0x15340e380b5016e 0x204c05e87fb0fc2)) (q (w 0x40c07e82a310ea 0x20c409885b1002e 0x1ca435c80f50002 0x199c33a80770022) (w 0x227444081890cae 0x16344228361005a 0x1d440d4001805a 0x1d6091886e805b)))))) (q (q (q (q (q (w 0x1294242804500d5 0x1dc07a8344808b 0x1ae21a8efb0342 0x215a04ecd331c19) (w 0x3aaa000c08d0002 0x1834585840105c2 0x2d66008a0d14fe 0x2c4c364833d00e5)) (q (w 0x234c3408ded0dba 0x1dec36983650796 0x283453f82a30c1a 0x1ce00085cf1802) (w 0x18340f18b0b044d 0x2de6008a7f05ba 0xb4440d84350445 0x177c0008073141a))) (q (q (w 0x118c2f7867c80e7 0x283416e82a303c6 0x403985cf1802 0xae41fd40739a16) (w 0x1ce0398e8e817b 0x32a05ec36b0179 0xe145be40cb8112 0x177c4d5844101db)) (q (w 0x11740ce88751d26 0x1dc39180891036 0x1cc40c481f301ea 0x21140b588671116) (w 0x2b8c0f141238002 0xc6058670833b 0xa7421d83cd0466 0xbd4168886b00ea)))) (q (q (q (w 0x1dc04287231036 0x1cc40c482230022 0x21140b5834110ce 0x3a3c44080730246) (w 0x318474981e280eb 0xa8c1198e048247 0x12ac675887d0692 0x20c4433881b05f2)) (q (w 0x6240b580770446 0x197435d865f0d6a 0x1d42f388451102 0x162c06f41b585ea) (w 0x1cc43b2883110ce 0x37e44088450cce 0x78a03ac075036a 0x299415681b59802))) (q (q (w 0x7062e7859b0b66 0x2d60e080b70169 0x1d405a88e70d65 0x16344338f330002) (w 0x16ec12b40b580ea 0x200452540b78c56 0x15dc2b786310a6a 0x13742a58a4a8383)) (q (w 0x9162a78800844f 0x1f242dd82571121 0x7e423a806903c6 0x3d4343800b03ca) (w 0x1a634588f10c3e 0xe43f082d103a1 0x1a403b800b074a 0x19040e0888b0972))))) (q (q (q (q (w 0x89c20d85f111e2 0x403a80b5048a 0x341af81108073 0x3d415482a50d0a) (w 0x24ec394816702c6 0x22c32b81f30de6 0x145c2f880391036 0x1d405a88450682)) (q (w 0x1a663186308073 0x116c0f287330ae9 0x108412d80450d26 0x2f0403485771116) (w 0x3d4082810b02ae 0x157c259861f0346 0x116333874d0d72 0x12840348b070d5d))) (q (q (w 0x224333875d0966 0x318c1f14069810a 0x122c58386af0383 0x214034888b0842) (w 0x199c3ae80450112 0x1d4422803910ea 0xe3c25d4039816a 0x219c01c8f32808b)) (q (w 0x1f8201cc0750b1a 0x1a643384b91cea 0x1a4345859b0d85 0x21448e40698002) (w 0x2d2c065853911a2 0x20742618421021a 0x199c35c883b106a 0x2c7c12f86d2816b)))) (q (q (q (w 0x95c23281eb1ab6 0x16ec18d88990bd6 0x2b8c31581e30c06 0x9f416883570c52) (w 0xaa4331863a83a3 0x7bc2ae85db0de6 0x29ec0e8881b1e22 0x12e434587cd107a)) (q (w 0x199441d8835103a 0x89c32f877d0c2e 0x45c11c834283a3 0x1df444588990b26) (w 0x180c448865f0f3a 0x20c43f082d10c52 0x7e630b86650d16 0x8f4113c55d1115))) (q (q (w 0x206c04588311122 0x1a2c0e884b903f2 0x1aba0e8c867048a 0x2c1c0858bc104c6) (w 0x108425980d518c6 0x1ae419088270986 0x2d443386670eba 0xadc3c581d110ea)) (q (w 0xe403a800100d2 0x21c1e78cf88073 0xc3c0c68df302ce 0x1a632b8729017a) (w 0x3cca05aca571855 0x1d201cc8670072 0xe601c80d58b1a 0x2fa20e8c2130851))))))) (q (q (q (q (q (q (w 0x10cc3ea8e0f1e7a 0x184050881b115e 0x7e633386b90e36 0x12e43f0839d11d5) (w 0x131c1c5808f03c6 0x743d48dbd0a5a 0x219c07a86670eca 0xbd407e8891102e)) (q (w 0x39f212dc84503f2 0x20e417d80cb029e 0x7e4186803d0d72 0x43430f86750cce) (w 0xc0a12dc25b10ea 0xae64338263803a 0xae441c86831069 0x96e12d801d0732))) (q (q (w 0x209441081b31039 0x96e00e825b0367 0x193433f839d0ff5 0x205c29684c70c6a) (w 0xae607a865f0f3a 0x7e408680fd10ea 0x1f9a0fcc25b05f2 0x1abc3e6843904ba)) (q (w 0x1bcc0a78b5f1036 0xb4633386b905ca 0x2b9c09b80cf09e1 0x2c0c1ce8dbd0a5a) (w 0x1d9c43a87e70a6a 0xb4407a810d01fa 0x7e441c88350196 0x7e612d86670d72)))) (q (q (q (w 0xc340b1801303e9 0x19d4030834f1e52 0x1ad433386b90c3e 0x184a030c2f90cbe) (w 0x7641b48e2f061e 0x98c432844907aa 0x1a9435687210dca 0x1c04130803f1c1a)) (q (w 0xfb40b581890f76 0x197c3ce86b50b46 0x766084810305f2 0x1840ec830310b5) (w 0x7e412d85a3003a 0x1a842f2856a80c3 0x32c1728683029e 0x20e441a84b50966))) (q (q (w 0x1ae40fc80611086 0x6ca030c01d0cce 0x1c8a030c061003a 0x8cc03b829d059a) (w 0x199c35c87bb0346 0x193c44e41b39036 0x37ac25a894703b3 0x1e7429684c70c6a)) (q (w 0x76431a41f98cbe 0x12d45e08bb50e7a 0x12cc0fc85350c62 0x42407a81b302ce) (w 0x6ce32f879d05f2 0x79c13284b7057d 0x11b436889991206 0x59c3a486fb0ee6))))) (q (q (q (q (w 0x7cc2598bc11bd6 0x1be40d981d98116 0xfb417c865d0972 0x40c086855f0b46) (w 0x43443a88450212 0x7d40b041b380c2 0x206c1a781e5053e 0x1dc03f808902c6)) (q (w 0x187c33a86f30d6a 0x21142d182f90cbe 0x1842c688670366 0x250457a852c80ff) (w 0x1f120b0c39d0aa6 0x2a3410641b3839e 0x4da0d9c1b30396 0x154c4a0852d0266))) (q (q (w 0x166c49b87fb073a 0x4ce581868b0d6e 0xbe409981d91035 0x1be42af85a307da) (w 0x199c35c80cb0cba 0x3b5a099c8750972 0x1f9c1ce85531d56 0x40c07e88750266)) (q (w 0x1fc03080f5021a 0x58c0e8834e8267 0xf9a09bc2f91b26 0xa7c0f2834f141a) (w 0x206c09b87cd059a 0x1bcc5af8077010a 0x32c099861f0cea 0x199c35c85a3003a)))) (q (q (q (w 0x21603f865f0d6a 0x3f443a81610fd5 0x20d417c80f5021a 0x4c2fd81368267) (w 0x187c33a834f007a 0x21441a82f90266 0x168c32f86b50f3a 0xffc030858d00fe)) (q (w 0x1fe5f48e0e80c3 0x1fb2042c493032d 0x21d44a8813380ee 0x166a0b0c061021a) (w 0x2fe40058c3911fe 0x10dc4a88161008e 0x18407a810d10ea 0x21d429d801482c3))) (q (q (w 0x19d403b8f2912a2 0x7460b080610c3e 0x766030843701e1 0x11cc0fac52701e1) (w 0x1dc682811505f2 0x74403080470c3e 0x1c5c1bf41f982c2 0x1b441718e330646)) (q (w 0xbe46c98163047a 0x21d41c3853b0a7a 0x1dc682889103ea 0x187c33a86b50df2) (w 0x1841f6865f0cba 0x206c0b081d103b2 0x133c04741d183f2 0x2acc4a8855300ee)))))) (q (q (q (q (q (w 0x76608680fd10ea 0x3aac5e082bd10f5 0x364c46583650026 0x130400a88390a6a) (w 0x19d403b895110ea 0x168c00e81d90c3e 0x199c35c8061093a 0x7e60e8865f0d6a)) (q (w 0x341402384130229 0x5840fc861f00ee 0x1c541bf420d80c2 0x1b4410983230d42) (w 0xbe46c981631196 0x28b412781e28427 0x1f341ce8c7d039a 0x21c03e82131352))) (q (q (w 0x14f46de820d1036 0x21d444881f50a6a 0x1dc01e8d0512a2 0x7e40b0861f0cea) (w 0x744332865f0d6a 0x5861ff806107da 0x29da078c41d01e1 0x5842c641d18c1e)) (q (w 0x18429d81f483f3 0x21fc1ff820d821a 0x21d408681f90e62 0x83443a421387fe) (w 0x836109884307fe 0x23e461c88b91035 0x139c22d80550016 0x2544510889111b2)))) (q (q (q (w 0x7d43c580f505ea 0x14d41ff81610cc2 0x2114030820d1566 0x1f3c3578c8080ab) (w 0x298440d420d847a 0xe740e488531e9e 0x93e3f7821383c6 0x93c0b582131351)) (q (w 0x14d429e87a91b7a 0x1dc3ff86b903ea 0x43430f86750cce 0xffc0b0806110ea) (w 0x7620b0c1f900aa 0x1dc333861f0d72 0x7e40fac437095e 0x1540b0801d07fe))) (q (q (w 0x73c3ff405580c2 0x586481804e80c3 0xb34160862103c5 0x7e60d4840d058e) (w 0x7e41ce82310d3d 0x9fc48684048427 0x1de422742318546 0x58c5e082350d5a)) (q (w 0x1c0471f84830766 0x1aec32f879d05f2 0xa22127c1ed0cba 0x93c204825b8336) (w 0x7e440d82318462 0x1be435d83651196 0x197c32e86390d6a 0x8443a810d0352))))) (q (q (q (q (w 0x15400e883105f2 0x8c2127c8450b46 0x197435d86f90352 0xbe4086863906ca) (w 0x21d432f86b51196 0x8c600e88310042 0x832131c24f0b19 0x20c17b84ad08b6)) (q (w 0x2940be8077010e 0x20c408685a3086a 0x206c131802110ea 0x154027801d049e) (w 0x248a144c24f05ea 0x6cc67e42bd82d6 0x6ce02a81b70376 0xa2612782f50512))) (q (q (w 0x43421a8c7110cd 0x8443a86670d72 0x15400e883104c6 0xd52131c81b0512) (w 0x18e41a7836503ca 0x197435d865f0d6a 0x98c17a81b28513 0x14ac3e641b3849e)) (q (w 0x6cc77886690376 0x7bc445405580aa 0x6ce17c830f1c42 0x197c35a823d1062) (w 0x7402a865d0df2 0x7bc46541bb9122 0x8443a88310462 0x1ab43924231803a)))) (q (q (q (w 0xaac1538914849f 0x206c0dd858c84c7 0xa8c6d7834c854f 0x221a163caa903de) (w 0x1854398817d1186 0x224400e89c9104a 0xb46153881b0376 0x225c11e82630ddd)) (q (w 0x68c08483470106 0x1ae421a867502fa 0x206c44882d10cce 0x181c1ea42d1854e) (w 0x22142cb81b11972 0x38cc16387770e4a 0xf2c35a86f90f16 0x198405282ef05ee))) (q (q (w 0x5f4443865f0cba 0x21d44188435021a 0xa9c16881a90042 0x741f6881b0376) (w 0x264a0ddc89100aa 0x10b406183290b82 0x1df41da86370c66 0x197435d865f0f3a)) (q (w 0x2f8c37042a781ea 0x25bc3f881c9026a 0x13ec26c413580aa 0x164c168c6370c66) (w 0x3f45e08753026a 0x197c3ce810d0212 0x4d617c816302d6 0x36dc30382391131)))))))) (q (q (q (q (q (q (w 0x1ab409b85930c66 0x187c6c9834f0026 0x1e7435a827d026a 0xbe40b181670cbe) (w 0x6ec448858d112e 0xb4209ac43507fe 0x9040018751114e 0x157c2c682f90f76)) (q (w 0x227216ec65f0f3a 0xa9c35488170b8a 0x9043198e0d0652 0xbe43dd859304c2) (w 0x197c3ce877d0e02 0x90633a80fd0212 0xe7412e801f1639 0x251a00fc0f5102e))) (q (q (w 0x15142a0874f013a 0x72400f889d0e16 0x1fec37a84491026 0x1d9444882411102) (w 0x40c33386b914b6 0x222c44b867501fa 0x21d4081810905ba 0x224409a8a5b0cea)) (q (w 0xffc33386b90376 0x14ac3fd401f80aa 0x7c0db803319fa 0xce2448468803f) (w 0x7a04ec10d083d 0x3f415c41358d16 0x4d444041b785f2 0x9840a041bb82d6)))) (q (q (q (w 0x1c043dd8103007e 0x68c41881418022 0x9f433a86670d72 0x6ec00f801d0bce) (w 0x2a20ddc01f05ea 0x67c0478365039a 0xac41a78c2b0faa 0x5ac45f88a91312)) (q (w 0x197c35a881b003a 0x1aa2054c2f900aa 0x11241ea41c99c3e 0x1c72153c87f04bb) (w 0xc8c0db82a71c3e 0xa143508c2b0e42 0x4240418875046a 0x296c38087bb0206))) (q (q (w 0x4d405486750346 0x1ae440d83ed05f2 0x6ec32f86b50cce 0xebc13188e88153) (w 0x3ca42dd8ef684c7 0x388c2cc83690b4e 0x8d415587790692 0x15743788bc1075e)) (q (w 0x67c0848ead011e 0x22fc32f877d0d6a 0x5ac00e80551312 0xd3c0438262854f) (w 0x22a44c482a70c3e 0x740b58167117e 0x197437c865f0d6a 0x7bc60c426380aa))))) (q (q (q (q (w 0x1d141118371031e 0x42403b808310ea 0x68c52d80f50206 0x2a42c682630cea) (w 0x206c00f85e7003a 0x197c3be86670d72 0x2a61ff80550376 0x6ee40d87270461)) (q (w 0x66c0f7812f0ab9 0x4be0108875021a 0x27414482cd0579 0x6a417c82311036) (w 0x4d44188875021a 0x2a4010865f0d6a 0x7e00f82f5003a 0x164c4b781cf0fe1))) (q (q (w 0x3f45e0875305a2 0xbe402a810d0212 0xd3a04ec16302d6 0x1e7404e81150a92) (w 0xbe4167865f0d6a 0x2a600f8891013b 0x68c03b87c10539 0xbe405482990d72)) (q (w 0x1f3a054c01f059e 0xb441d788990066 0x3fc18987490ea6 0x59c0b5865f0f3a) (w 0x2dc43e7403382c6 0xa7c0ee82330056 0xcc30f8077053a 0x1f945d9849d008e)))) (q (q (q (w 0x5744e487fd039e 0x745418827059e 0x114c2ff403380aa 0x1ae401981a300ee) (w 0x224400e80a90cce 0x1822019c01f059e 0x2a60b580330b1a 0x1634030c061011d)) (q (w 0x1e645134135803a 0x7941a683651292 0x187c03b829d053e 0xb3c32f86b50152) (w 0x7c019816b026a 0x1dc05c829c8067 0xb3c33386b90346 0xce00f80330153))) (q (q (w 0x15400e82cf0291 0xcc3e584b91042 0x358a019c01f003a 0x1ae40d180770f82) (w 0xb3c17c809d0532 0x2b74110807e813b 0x1ed428e8d6280ff 0x1fc3fe8ef500ee)) (q (w 0x27441386670d72 0x2761678055003a 0xdcc1c481391021 0x252456e8adb0f32) (w 0x1ed40f2834d06ca 0x197c30f86b500ee 0x25c2294139859e 0x5ac09a8138812f)))))) (q (q (q (q (q (w 0x1ee209ac0a902ba 0x4d403f801d0b1a 0x224400f8033013a 0x1ad411e81b28067) (w 0x15432e86f90cbe 0x16342ae887680ff 0x1634530409d833e 0x1ae411e816b013a)) (q (w 0x206c03f80550cce 0xa8c20e8eda826b 0x21d403b86ef031e 0xd1c3eb87d101ea) (w 0x374433a8a5b0346 0x8f409a817d03e6 0x197c3be86670d72 0xc3209ac81b00aa))) (q (q (w 0x199c35c8e910b1a 0x8f403f816b013a 0x180c218413980aa 0x5ac04e81390c52) (w 0xb7c03f8055047a 0x16a420e818e813b 0x86c12e887710b6 0x1bec3908265057e)) (q (w 0x20c70686ef0b1a 0xd1c07a887500ee 0x19d452d81a305de 0x2740be81f3110e) (w 0x1df403f81350142 0xfb4333865f0d72 0x206c11e80550c2e 0xc040d1407f87fe)))) (q (q (q (w 0x19d435c80c1063e 0x276333817d110e 0x7c448803300fd 0x7434580608067) (w 0xd3a030c16b0066 0x197c35a861f1a2a 0x7c16782f900c2 0x68a030c03305ea)) (q (w 0x184054407f8282 0x18600e8831003e 0x136427b84f90c61 0x85c0ed83251006) (w 0x15743788c2b046a 0x1d4c168859503de 0x67c5e086ad0ef2 0x59c0b582f90212))) (q (q (w 0x197c3ce86b502c6 0xd3c34589888153 0x43405441359036 0x5ac32f86b5026a) (w 0x2a617c881b0bce 0x101c16f81c90fbd 0xa1461583650646 0xf2c6e881a31c1a)) (q (w 0x1ae435a823b046a 0x199c32f87bb0e02 0x43443a81b705f2 0x184054801f1036) (w 0x19d400e80550066 0x184019801d0152 0x20c401982f500aa 0xb3c1444033803a))))) (q (w 0x8443a810d0352 0xbe40dd801d1062 0x7c019801d1062 0x884136802280c3) (w 0xb3c0fc840b13d2 0x2a60d48055003a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16644571322),(1,220453289410566),(7,136903090692231),(10,48384350355478),(11,292766415063351325),(13,963884132261617799),(14,1581239),(15,131954348867643),(16,1761313),(17,8486322025807343861928),(18,8597025012095827361942),(19,9187564034427402395801),(22,8634008573885799260206),(24,113811735502881),(25,106115354812448),(28,927847088837369888),(29,2609500284231454004303602403694147501394354182),(34,9187316318855106994291),(35,14698537099),(36,11437499269896189689875),(37,126456119214201),(38,1941675),(39,15704342561),(40,7969961764346053001242),(41,75264524655616365983866994),(42,15503728826),(43,38884604643228138406625153414631497873),(44,869293695874343065),(45,11585037196439035723821),(46,113813211979915),(48,106115355271227),(49,1080969475833340048),(50,1121499123834839191),(52,284760365137937574689891541024),(53,5801308953488906842218192614342688),(57,69823509791008061041156128),(58,8043708263226201874464),(61,109416420787237731149889578),(63,5801053904892124562023781943689239),(64,284759156212289103443089768486),(66,66498484158208914511577236),(70,1572897),(71,981884784526180375),(72,8855256889687200686112),(73,1085463728604979335),(74,60150000983179944355979436267078639656),(75,8892262988718240293009),(78,34458333727990773306359834),(81,8634044614227690414194),(82,1745010702),(83,65288783350142316842197135),(84,8892384591956164337697),(86,71334740857013389673750668),(87,571984519989683841333472575603),(88,13873068553793035894840),(89,4243233067197262110767),(90,7870342540319347485069841906655270),(91,8892123340291521175590),(92,16174678187),(94,11806425149669825126432),(98,1859771),(99,69823509827029160740732951),(101,1288072927828508679),(105,8486434621845811880075),(106,7600923351759022727200),(107,66195440839381188409868402),(111,8634058124477018325024),(116,4462657536921223530864991035064458),(118,1121514516997644435),(119,132504910045357),(120,113804218466326),(121,1085473625619161248),(124,8892172917275247042606),(125,886401642377635721902182555727),(136,25993897478173524536410118),(138,579412159893152001696259637270),(139,60150000983179944356001954265081249824),(140,1085464275340427320),(143,1035946124077359225),(145,8670793972343089799310),(146,117659959230615),(147,9187460451637516640371),(148,36574138573430589279969336),(149,108203325485551235583762470),(150,833264898855452814),(151,93695551315155562946371611),(152,819721656997380128),(153,119859250847776),(155,51509917566327511716527197915302674438),(157,74962293200719305894133932),(158,131954280636463),(159,34760786669940049277173766),(160,284758247746820774867673210895),(161,72844680538322124993282214),(165,1950089428668399638),(167,50029926727699),(169,9187514493733734596722),(170,1121523315238363340),(173,224852074258438),(175,284758551195922937870190641181),(176,91282532722869768208785422),(182,56826829551951518652948248394123624463),(185,113809185431598),(186,4462664967887481000125215976611985),(187,1950106471165780006),(190,481917599077490714),(191,508950192964624416),(192,517972787932028935),(193,98967925956654),(194,3209985700643714891790),(195,132503030603822),(196,50031738748942),(197,56523960509000859153277068),(198,508942495175147534),(200,1121528813870309583),(201,66196068168295132548989075),(202,60149737269758787654810196241998233606),(206,9187564032777866510481),(210,2434173910989617617634189291880480),(211,7464223873909382567510261274902572),(213,105563586494497),(214,869298094323687600),(218,1121528813870022824),(220,8523413695980551921847),(223,74962256293718162583183475),(224,123314676815747724694093856),(225,58830448975883),(226,1441187618913443865),(232,1121513417552896114),(235,111234457600773039487164461),(236,47524951741296243967051165669704073239),(237,222104838832168),(239,9150666051479267237934),(244,31131758528153741401669642),(249,43433863675930),(250,5050891985501805982546243755630624),(253,1121523314097201198),(254,9150666051479267647654),(259,792727002435403815),(260,8633913987295756763182),(262,2312459644815036283742985773989894),(265,136902151102497),(266,891425031574052344718489616454),(268,8523413693780991590577),(271,5050894457754516731096352951566487),(274,569517102945257196904988704902),(275,1035858154019438606),(276,62126769504273),(278,343),(279,2332739575214543080372216564736006),(288,4361002825150247249860134757990426),(289,9187564043223428407471),(290,1121528812796452979),(292,102815948431406),(293,932341891634405515),(295,174273801043974),(299,517972787999858726),(300,57491443557272826046170042417096613903),(301,91276150149420264703926299),(307,1121515066619011186),(311,14831779872),(315,113811198722191),(316,130872677081342682534772758),(317,7261682063566002567025611843829807),(323,11142342363015744405542),(331,1121499123901980838),(333,411099983824577139094696388581190034382892),(342,9187523502031762809013),(347,3408064),(354,8892366574258851537069),(355,422000317253775142589311178457241469968406),(360,916177787546131378791088799762),(362,1117021915707867322),(365,65894464010804413272228039),(369,1360118426701742121),(370,1288079526508888075),(371,1040455770481967273),(372,8634112159971199967296),(378,1925234),(383,6491128712119761822664052644716562),(386,3210026235240592629792),(387,7505070978810781986962331767668786),(388,8892371076209278574706),(391,4243233054552609906714),(392,100617327632498),(394,819754100241612915),(395,132503030833198),(396,69955653855569445169670854628402978838),(398,104584702257691367991533587),(403,103371201177185291808202822),(406,886437612163876186140134916160),(411,411078048215947592297046454630857218318378),(417,503677388429974213412066372579163946541100),(421,1040455772025577518),(425,14832836640),(428,96768433111086),(429,4243161012903638212640),(442,1504258905692782599),(444,14832845001),(445,279794096100028196122454532111),(454,569516195771272647961903939699),(457,10552019549200209526795),(460,119859249938454),(463,136901614207129),(464,75264192533143952200892568),(466,1085468127255666827),(481,34760380859587575962779680),(489,2250764014361208225820),(496,136905372278830),(497,4243215056099166773280),(498,864774697446400064),(500,128656685801578),(504,34759015656392788417978390),(507,981890284365807643),(508,1441187618913386528),(509,1441187618644951072),(510,1121502422705201312),(519,69520318695538267999698986),(530,9187496482082192269426),(535,1040448076048335047),(538,14631256091),(541,50032745381907),(542,2332739575214543080372216564695046),(548,6107389981),(549,972895731106128019),(552,8892371088853662294161),(554,4464630029828477165600),(555,128102769434758),(556,8892371093803075444872),(561,136905640812658),(565,69823103859013310428438560),(571,2250768520160596983833),(572,2029376059480614297610),(573,4685689757391776525440284788916256),(574,8043748803868984664179),(582,9187564043226314039467),(583,34155032303364252345909254),(587,1842020077893992458),(588,869297544232173725),(591,129208120270962),(593,136355885252723),(600,1121531011081502901),(608,4422095188154644040071282854314016),(618,981902925864427635),(623,71032878246906568029356166),(625,117112149532786),(629,981902380739747955),(630,71335294362919492103053487),(631,8633941019883402027051),(633,981902380672106611),(639,157240296472590),(640,4422102624257213091369524367876211),(641,64987621918987124745617555),(642,1049465720663236750),(643,8671005642625088069777),(644,9187559539076595622088),(646,75264635128894884081246356),(647,9150666042132075847767),(648,465519862336850895076083253388),(649,75264635322563962112106638),(655,846825948315481241548315213846),(656,8855473083360102178855),(671,284758549830683712087677796358),(673,4746653365566915461945483857084550),(675,1121528813870080169),(678,968391028141899890),(683,1121523314298642585),(685,134704402956403),(686,463901001343385614),(688,8523238035801190350995),(689,8855202846491604951089),(691,100617059360889),(692,12765664863547799822362),(694,12765664862997775466555),(704,34760565381062160053256230),(705,121510733349021),(706,131954281414720),(707,14832844956),(708,2398342472750273396758),(710,1794162),(711,193520221224992),(717,15705333875),(719,1532018),(720,16443531378),(726,119310837670039),(728,10552519497147426201632),(734,47832447057946),(737,12886179873),(738,13208413748962376736809),(739,1693419988130267192),(741,463901001410535466),(742,15053083657681976754216),(745,57494912166266088324436146942078353434),(750,70729023460508926341406892),(751,128657491705971),(753,136355884990579),(754,213311497658440),(761,100617461899411),(765,13824811023),(766,10469728283),(768,9187577558973266985127),(770,14631010331),(783,2147663886),(784,12147884065),(785,2398328957551801188366),(786,1121523865061326963),(787,71032915271017248731816070),(790,950359589014364275),(791,5276061569846257909786),(792,6174736416),(796,30790016974870),(798,11806425149670160719904),(799,48384350666807),(801,968376736571383955),(803,8043753311868605218931),(805,3357699279667998572614),(809,4132561606655254822952),(810,112443752355270242096021554),(811,413),(814,432),(815,420),(816,416),(819,428),(821,34760380859587025602609174),(822,424),(823,481935743771099215),(826,2147696662),(827,9187519000082476769395),(828,932341341542989970),(829,1121502422705283248),(836,75264487744112722489966707),(841,517972787932479526),(842,1080990362527006776),(844,9150620994039631102016),(845,103367400792108542871592982),(848,213856219643910),(849,97318524526625),(850,216055242899462),(851,218254266155014),(852,213308745809960),(853,131954348793902),(854,222652312666118),(855,224851335921670),(857,75264524642109967228846195),(858,3449143),(860,3514655),(861,3547451),(863,1040432681274703918),(864,2398346971950310670350),(865,9187564043226314096814),(866,132504104665261),(867,355825054036115463),(872,481918149437308975),(873,35738154827808),(874,3547423),(875,517972787932512298),(876,33852284366665173325643792),(881,3186983),(884,3186987),(886,14905446625006609326090),(887,26391433527334),(888,463901001410535438),(889,43433863675926),(891,11806208971389213605905),(892,3547439),(894,12766200861180407021594),(895,981868287690989591),(899,132504104607790),(900,6287799533827022899667315317899304),(902,66527433523256),(903,8855419053359519432792),(904,11437445227251558137903),(905,3547447),(908,1117024664419754118),(911,13208332681418425950255),(918,3394597262067920928800),(919,3547457),(920,50031738748950),(921,7785363769252576936051),(923,96723215973969593341706272),(924,1072108970797933207916078432278),(925,851280397144834163),(926,224306009833544),(933,96768432914478),(934,3514703),(938,3383639),(939,8043708243432174190624),(940,512541936239165140412072722446),(941,15975173128199684227086),(942,3514711),(946,3514715),(948,517964540790104090),(949,9187559539076192723097),(951,3514721),(952,129206509232267),(954,1085473625149415596),(957,35737886392352),(958,3449191),(959,113259563843727),(960,1072111387911702669827462397966),(961,179771359182854),(962,198467486580808),(964,1121502421832769696),(965,3416427),(966,3481963),(968,569518312498405754068088193139),(970,1540340479806816278),(972,103915594293390),(973,96218677321870),(974,3449203),(977,371),(982,3449209),(983,132505983885488),(984,869298094323687584),(985,128655746220065),(987,1103481976277581939),(993,119859653066785),(995,50029926785038),(996,1121523862846480534),(999,58830449360938),(1001,995415378779332723),(1005,1080983767805976603),(1019,1121523862913581171),(1020,981904029939548275),(1025,63779392602162),(1026,503637843795665278202165327131776219758632),(1028,1121523314634129552),(1029,1072111384775679615552410804238),(1030,1441187618644951069),(1031,118211392626734),(1034,136353267253361),(1036,8523413693780991590574),(1041,117659959230487),(1051,7969808679346279465096),(1073,100616656707630),(1077,128657490829387),(1079,35738154893344),(1080,119854485659731),(1091,481918149437284378),(1097,9187564043225642967215),(1100,517973337956999210),(1101,1117012560395837527),(1105,72544072590571531473723507),(1106,69823103899545707074773024),(1108,1080983769819512859),(1110,136352327729185),(1112,986402131471908998),(1114,12618090910408098897945),(1115,11806461178467179749408),(1117,61964384938171274156474513),(1118,12765664862997775466522),(1123,1396163716932059174),(1125,11437499287489785290790),(1126,3481959),(1128,47834259308566),(1130,13892149319),(1133,9150666051479267770566),(1136,8855491060922825105507),(1137,129206509478030),(1140,11142297321521979711530),(1143,11806425149669892284448),(1146,932341891634348167),(1147,13892698183),(1149,72542633564303475236790304),(1150,1121502421430042769),(1159,105565598990369),(1160,166578159304718),(1161,157233853964302),(1163,1044962122311065775),(1164,1121523864993988761),(1165,136904768463029),(1167,9664061455),(1168,3416379),(1170,102814874558598),(1171,986407080079843475),(1172,3481903),(1173,100954161428869262558674958),(1176,69823509831548701609443443),(1177,9150638968851158327395),(1179,1040455773166362759),(1181,58030837683970552075911182),(1182,1040432131183337622),(1183,1117010367546597430),(1184,1121530462063755417),(1186,842269349062525062),(1190,3416411),(1192,127008023109774),(1194,581901641567992283501677453446),(1195,579425459663930110096941596806),(1196,1040432130981970062),(1197,1035948325181448397),(1200,842269899086766219),(1201,932347939015483531),(1203,972895731307700371),(1204,118211795427475),(1206,1085495068377948360),(1213,1116994424628682904),(1215,16174678125),(1219,1040455771018895529),(1225,1918659564040838266886),(1226,32340684347767820887670790),(1227,3416435),(1230,1630414672786972770),(1232,113810661818503),(1237,8892389088408227872910),(1239,16107815056),(1240,963856092365529116),(1241,8043645190834743615543),(1245,129206508986507),(1247,13355960682153647882282),(1248,16175136817),(1253,118211594215559),(1259,55616380669045303061651592),(1266,7932924208295196278922),(1275,14362288217),(1278,10551947485560401297437),(1282,7505387856700126030729720984199195),(1283,16644751449),(1286,136905372786864),(1296,1040449725517127830),(1298,13892804747),(1303,1121502422638174368),(1304,1085494518957400233),(1307,810745250981281825),(1312,869297544769020057),(1319,1121530462130856089),(1321,136904768421977),(1322,1035945575932575944),(1325,1288077325875019802),(1327,13208413754460270772294),(1329,9187564045424532250829),(1340,1396163716999209010),(1341,8634112156672665083962),(1345,8634112154473641828406),(1346,1085496166949920910),(1348,1612416773058781282),(1349,13892698187),(1352,1053956123936522411),(1354,113262583201825),(1358,126456722931745),(1362,8486466158039527440518),(1364,91277847448039477437923375),(1366,1540278906819895321),(1367,792729753094414482),(1369,127008090284239),(1374,11544100917),(1379,108207753172554966517997666),(1384,132506721984657),(1385,12618550336945597931607),(1387,1080983767806246939),(1388,544971292731113504),(1394,127008761258150),(1399,8670902065329001414720),(1406,1499200),(1412,1121528814004502732),(1413,136903762043084),(1414,1121523315976560841),(1415,136902151184556),(1416,8560329705974532849870),(1417,136903761952921),(1423,17531343052985563827470346),(1424,8597218666330316988586),(1426,1612416766616059942),(1430,75264229494205337832972438),(1432,1288079524898250777),(1433,869297544769175725),(1434,129206509478086),(1435,1044962122311327951),(1436,1058472920455176397),(1437,1121498023584923801),(1438,1121515068766748853),(1439,9187564044322335940742),(1445,1288077325875019790),(1453,132506856521931),(1456,1121528814071611596),(1466,17531416866987303042629638),(1469,544759813907237043329574289551),(1473,1179761),(1475,1040449725315375251),(1477,1121523315305160857),(1478,100067437764751),(1480,12618090910408166268950),(1487,1121528813870399686),(1489,1747458235386396716),(1499,131953610326070),(1500,131955221250102),(1505,1747432393037717551),(1510,1058459725644292241),(1514,8486322025257252274310),(1528,106115288629401),(1531,118211392708743),(1535,972895730300936330),(1536,136905372786861),(1537,9187564045425672847533),(1544,8523413684433464967302),(1547,1040455773166624934),(1551,1085473625686343726),(1554,1053962721006289067),(1557,11437499272096421175334),(1560,1044962121573064870),(1564,127008760782983),(1565,1121528813870399654),(1566,1053963823470960778),(1570,136905372827849),(1572,113259361722383),(1575,131954280882240),(1576,131955221332032),(1577,12886081569),(1578,131956832059494),(1579,136905372786737),(1580,128655343083563),(1581,927847080649941007),(1586,56826413423925238221193362),(1588,508942495779250208),(1590,8523413693231168536710),(1592,1288072927291588630),(1594,14631010397),(1595,131953878761530),(1596,131956026753114),(1603,968374537145409671),(1605,128656686055530),(1607,119860593033306),(1608,1288149350665551919),(1610,1040445325121503367),(1611,56826413423925238221193367),(1613,83572548313112),(1615,72846414752956829064896679),(1618,127558852501670),(1623,136905372336297),(1627,131957033476281),(1628,13355929156955920621615),(1629,1121523315976298665),(1635,869298094256513184),(1639,842273747645841542),(1641,1085494515534741673),(1645,128104850071694),(1646,8597218683924583137414),(1648,1121502422637977753),(1654,1080970026058973230),(1655,75263159357832243644145800),(1656,119311374590104),(1657,106114214731921),(1660,1318502717786347765770225310580742),(1662,1277985),(1665,13208386729564038815782),(1673,74962293200719305290121384),(1678,126457662332999),(1686,136354877808745),(1700,106115557187752),(1704,74962256293718160435437736),(1705,842273747646120104),(1706,869297544769167533),(1709,18438258805648117498970122),(1723,6936818046012461760659),(1726,1040432681274720431),(1727,13892935819),(1734,1040437628540108969),(1738,136901614297260),(1745,963872585039691799),(1746,8486186851289478258711),(1748,1504245711217672239),(1749,1396163716999208998),(1750,6125438744705404038538038238920710),(1757,118207768879242),(1762,539805937133561809179447034001),(1767,869297544030847121),(1776,127007485730951),(1781,213858971246598),(1782,1121530463808970936),(1785,508942496047685664),(1787,4362567736),(1789,136905372786797),(1798,213858702778378),(1800,1085473625216540847),(1806,891425031574052344718489354278),(1812,1360184397399408654),(1817,222654258888719),(1822,1121528812594921645),(1834,1010267275345448851108805279782),(1842,103916399558813),(1843,1966224),(1844,96768164479022),(1849,136905372278929),(1850,1121528813869981841),(1852,1121528813870096557),(1862,842269349196734606),(1863,1966286),(1865,824254950418817166),(1866,1121530462130839705),(1877,1121528813870317752),(1878,981902378725490711),(1880,98967926169768),(1899,131955221282874),(1905,75263491412736369298186390),(1906,111829881506892948957519927),(1913,108203104088588605979025455),(1914,1288061931168702478),(1917,1288149352677900302),(1920,10470162465),(1921,869298093987930257),(1925,8855491099955487432747),(1927,1080963428250927248),(1931,12886147105),(1942,16644243545),(1954,10201727009),(1969,66498041350774506225090708)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2526713 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ad4418812f1115 0x4be02a801d0cbe 0xb1c1068a8b10b9 0xf2c03b80870106) (w 0x221c0528c7105ee 0x1ad437c812f02fa 0x199c32f865d0d72 0x7c44880a91036)) (q (w 0x21d408680550352 0xcc00e88310042 0x211403082f500c2 0x40c3c18426803f) (w 0x14fa019c10d0212 0x1ad430f834f010e 0x1ab437640558cbe 0x1574378804304be))) (q (q (w 0x10e0818109033e 0xee2030c0810e3d 0x1aec17980b30aca 0x139422540818cba) (w 0x1860308cb8814b 0x2a63fd88b51101 0x206a059c2cd1035 0x93440d412f84aa)) (q (w 0x4e6129881a826b 0x206a0a4c2011035 0x81440d409b8136 0x5ae165881a82bb) (w 0x206a0c7c2a11035 0x80c40d419b84a2 0x6de14a881a8367 0x206a0ddc2931035)))) (q (q (q (w 0xa4440d40998132 0x73e164881a8393 0x206a0eec2c31035 0xb0440d41f9851e) (w 0x80e4b1881a8403 0x206a102c27d0415 0x1e6c40d420b8f32 0x8865e6881a841b)) (q (w 0x3042111cbd51035 0x2abc40d423184fa 0x8ee643881a846b 0x2cfa126cd551035) (w 0x256440d425184fa 0x95666d881a84a7 0x206a12ec9171035 0x3a4c40d42639c22))) (q (q (w 0xa16746881a84db 0x206a144c27d1e1d 0x13b440d428f9aa2 0xa4e13e838c8523) (w 0x206a14ac7711035 0x9f43614299874a 0xa7e39c881a853b 0x206a150ccbb1035)) (q (w 0x279440d42a7926e 0xac64d5881a8557 0x2a4215ccb211035 0x9f461242bd84fa) (w 0xb0649e881a857f 0x206a011c0231035 0x325440d42c399a6 0xb262ee881a858f))))) (q (q (q (q (w 0x206a165cd7d1035 0x9f440c41438286 0xb364b0881a84fb 0x206a167c9551035) (w 0xb9c40d42dd8cf2 0xb9e313881a85c3 0x206a069c0d31035 0x158440d42ef91ea)) (q (w 0xbde184881a85e7 0x206a17dc5671035 0x16440d4301928a 0x31e063881a80b3) (w 0x206a181c8931035 0x39d440d42c5858a 0x92e125881a8613 0x206a186c48d1035))) (q (q (w 0x9e440d40f381e6 0xc4e26f881a84f3 0x206a18fc4511035 0x4b440d42438486) (w 0x45608a881a825b 0x206a190cd8d1035 0x24c40d43258d46 0x25e04b881a8127)) (q (w 0x206a13bc2771035 0x11440d41238246 0xee01d881a808b 0x206a057c0af1035) (w 0x84c40d43458a0e 0x15e02b881a8427 0x206a1a3c47b1035 0x8443a43558f12)))) (q (q (q (w 0x1644772849e86af 0x600f800086bf 0x187c398807715dd 0x1aa46f5807e86c3) (w 0x162413283cd0212 0x197436a8df70ef6 0x20c0438cf880ff 0x2f41e78efb06e3)) (q (w 0x1b5432b87290c7a 0x2321b9c8970cba 0x50433a437f803e 0x197436a8efb086a) (w 0xe062f3868b0283 0x2d21c3c01f10ad 0x1cc40f780831c1a 0x1a2c4458efb1102))) (q (q (w 0x1b5437c88450702 0xbd41c3865d0e26 0x11c41488628816b 0x4040a542918c1a) (w 0x2a43fd875f06da 0x74458486808153 0x61c04b41019626 0x52e0178cee812f)) (q (w 0x71205ac37f0169 0x1ca43fd836d08ee 0x7c48741c58cae 0x212c29d83c28713) (w 0xb5405a438b90aa 0x84438442d5803e 0x1dec61583cf079a 0xbe432e871310de)))))) (q (q (q (q (q (w 0x43c0f6834e8423 0x7c0fa807283db 0x7d616a80b50682 0xe360fd8ad31715) (w 0x7c419835f1095 0x1754258435f816a 0x5062f38140873b 0x19fa1d2c01f011a)) (q (w 0x78c1cb8681073a 0x2ab43f38b13071a 0x20e40aa887509a2 0x1d7434580b505aa) (w 0xe363458667074a 0x3b5a1cbcb131d29 0xe341cec68b0282 0x50463b438d86fe))) (q (q (w 0x314c345838d0442 0x5061c6801f0442 0x5060a0837f0739 0x20cc41c81f50981) (w 0x2d42d18341003e 0x7c0ec836083eb 0x197436a80b50682 0x12740fa837305aa)) (q (w 0x2f41b3880483b3 0xbe444b8c691be6 0x7661bf81d883eb 0x7c76b81f518a1) (w 0x199405a85a30bce 0x197c3ce86570e52 0xdfc0fac2d503b2 0x2cea0a0c68b0282)))) (q (q (q (w 0xd865898eab1716 0xbe41b080a910ad 0x644531884510ea 0xb540a0868b003e) (w 0x1cc42b40a9816a 0x2a434580b5003e 0x298c1b08f1680e7 0x1e8c1af40a98042)) (q (w 0xd5c05486b3037a 0x1a2c0a080730042 0x1ce16a80b5003e 0x31dc11081550981) (w 0x2d42d183411072 0xe04345849d05aa 0x2a434581d88153 0x1cc05a82d51802))) (q (q (w 0x1a2c0fa839c8153 0x2d416a8c010152 0x1ce17a837f00e6 0x292054cc4f1529) (w 0x3f408a40a58aa6 0x2c05281c50fd2 0x7c407884505f2 0x296023800100e6)) (q (w 0x181c14f8367163d 0x116c3e785eb0466 0x296c03b803d095a 0x20fc05e810d1696) (w 0x7c53d883d1066 0x197436a86570e52 0x21d403986610f16 0x8e44df40b5814a))))) (q (q (q (q (w 0x12b467c813708b6 0x232c03b81670026 0x1b540868b4b14b6 0x19843c5865d0e26) (w 0x164c32a40fd90ea 0x59c09b83670f3e 0x43452d8a791bd6 0xbe432e87130daa)) (q (w 0x215c448865f0f3a 0x50408781148283 0x29443a80b505f2 0x1994039801f008e) (w 0xc1a052ce8f0002 0x21441fb884f0482 0x197c3ce801f109a 0x90205ac2f900e6))) (q (q (w 0x2f407e888b086a 0x1ca405a8891112e 0x211405280730cae 0x2d403a8386816b) (w 0x7c046801f014a 0x296470888480eb 0x32e205ac2bb0da5 0xba413d8aa90c36)) (q (w 0xd044268851109e 0x2aa41f78c2a81fb 0x43e17c86d103de 0x1be400f80fd1065) (w 0x1e2c32f877d0cba 0x3f603a80730cc2 0x43e448810f1115 0x1c4c03a80fd108a)))) (q (q (q (w 0x1d6039865d0df2 0x3f64a881730b09 0x296c0b38013026d 0x21d4465810d1696) (w 0x1b542d180fd0027 0x1d4628865d0e26 0x326a07ec01f1066 0x228c4a887f502e6)) (q (w 0xe600f8038822b 0x166c01c81150025 0x1cc32e87130daa 0x3f42d1821106da) (w 0x4e1bf8075108a 0x211444b80691121 0x1a61c380730026 0x79c4c940758712))) (q (q (w 0xa1c1e683cf020e 0xc3c368803d07e2 0x1be40278161047a 0x197438982f903da) (w 0x3f6157835700e6 0xc3c36883f304b5 0x1d417c80fd111a 0x4c32e86f9070e)) (q (w 0x2a009c06900e6 0x2fdc0e3805d02ea 0x14420a87e10aee 0x220477d806b06f6) (w 0x42c68553086a 0x225c32e86d50026 0xe1c0e280171026 0x16342d84017908a))))))) (q (q (q (q (q (q (w 0x4c1a0801710ea 0x7c06a865d0daa 0x4e1bf83870026 0x5e11b82a511d1) (w 0x1fa034cc570ef5 0x30ac10881eb022e 0x19843c5865d0e26 0x25402d834280d7)) (q (w 0x1df432e86bb0b26 0x1e7417c86610f16 0x18202dc36b0cbe 0x2134174823d03de) (w 0x19843c5877d109e 0x1e41c940618cbe 0x226203ac65d0daa 0x32bc011823312fe))) (q (q (w 0x222a011c77b0546 0x215c448806b00b6 0x442286650c2e 0x16e00f80730026) (w 0x16c422810f00c1 0x7c32e86f90e26 0x38f202dc37f00e6 0x4341cc4061862e)) (q (w 0x118c4a0887512b6 0x1e62c680de80d7 0x12b420e8b2516b5 0x1840f1407f895e) (w 0x32bc2a6855304ce 0x1624151887501ea 0x211402d877b060a 0x1ac0f140958026)))) (q (q (q (w 0x74408083e100c2 0xd9403c805b0026 0x1cc1a081c5012a 0x21141c3800100b6) (w 0x5c154837080b7 0x316444588e90aba 0x1cc32e86f91122 0x5e1c3805b108a)) (q (w 0x5a02dc95b16c1 0xc24629401786fe 0x1e66fd8cb880d7 0x5c0098069070d) (w 0x11bc25640698002 0x2c4c35985df012b 0x28343fd8b8d1232 0x8441b2836d1d56))) (q (q (w 0x173c2d18341108a 0x1cc2cd8c3b070e 0x1ac00080170026 0x4c0008017003e) (w 0xc5c0b581e281ab 0xd946f68463141a 0x5c009800100d2 0x5c00f806b01aa)) (q (w 0x37b2035c0010026 0x166c03483650b42 0x5c009806b053a 0x1a603980010682) (w 0x19843c580791089 0xa742c88069009e 0x1cc009834100d6 0x2832009c001002e))))) (q (q (q (q (w 0x20c200bc5cf193e 0x35fc10440698026 0x158c3bd406b84a6 0x48c0f18365026a) (w 0x2c08e87c90fee 0x6244404073801e 0x1784039407980ee 0x1ce14a868b024e)) (q (w 0x12b422d856d1101 0x211403c807310ea 0x7c15b894d070e 0x1a4000868b008a) (w 0x186c0d286d280e7 0x22f203cc5eb0b82 0x1e743338765140a 0x1344330878b0cbe))) (q (q (w 0x249c1a98b7a81ab 0x164c03c40df89ca 0x215c448888b1a06 0x11c44b820903ca) (w 0x197c3be8665003e 0x116c2ef86610f16 0x40398845095a 0x1cc0b98e6680e7)) (q (w 0xb2203cc2f500e7 0x60c73340fd8496 0x1094051800b01fa 0x1e42ce800f0b1a) (w 0x28e034800100e6 0x10ec00884c50075 0x10d44408efb0cea 0x116c44b865d0daa)))) (q (q (q (w 0x1e42c680a3095a 0x4ca008c07300d2 0x4603980110b1a 0x4bc7588385015d) (w 0x6cc02282531cd2 0x368c3998a208077 0x1f3415d862301ea 0x4745964073907e)) (q (w 0xb9c60b800b1862 0x1bfa03cc1b3001e 0xd641518623068e 0x2bf40d981e3026a) (w 0x1e443a868b00ee 0xd941c8838500e6 0x1dc0b98099015e 0x11457e800f0076))) (q (q (w 0x400880690366 0x1ce0d9806a8077 0xd9444b82290fc1 0x1cc0b98099015e) (w 0x1a40078afd0076 0x1aa01dc0010022 0x4403481b305ea 0x9e432e406b8076)) (q (w 0xb2c160836501ea 0x2bf403582770622 0x4403481b30076 0x5cc2f981228023) (w 0xc46298f170016 0x20c400f803b852a 0x78a035c0130022 0x22c43a585f3064a)))))) (q (q (q (q (q (w 0x35436b87c30466 0x5cc2c984ad08b6 0xc46298f17153a 0x150c257407386ae) (w 0x10940f183250e96 0x5cc13680730b1a 0x13c000859d18a6 0xe24010801f00d6)) (q (w 0x4c00888310062 0x48c1c182ce80d7 0xc46298f1702e6 0x314c02b85c28063) (w 0x20c401880210352 0x1ac018c01f0026 0x1b4c42b40118022 0x2c2c59e841a80af))) (q (q (w 0x259c20d406b848a 0x106a03cc2451616 0x311433e86810a16 0x1ac25685f519ba) (w 0xa4400782b1070a 0x3c03c800a80d7 0x28e03480110132 0x156c22b80e502a1)) (q (w 0x293c2f981130fee 0x1fec057c3911626 0x22043ac853d0016 0xa440518875001e) (w 0x2640b980770d16 0x1a4000804500d6 0x2a92035c8450022 0x11c0058a8500f2)))) (q (q (q (w 0xb400880010bbe 0x177c04a806900d6 0xb4005409580d6 0x1a403585df008e) (w 0x5c42c180e88147 0x368c30f40d5882e 0x3fc77a87e281cb 0x394333861f0d72)) (q (w 0x1e40ea887501aa 0x11c00f8b61015e 0x18407681e2815f 0x28c057841900b6) (w 0xb404a807702e6 0x403585df008a 0x3f2016c0690022 0x4414c81e3062e))) (q (q (w 0x1ae271815280b7 0x1ac03083e103c5 0xbd42c680530622 0x14c02d80618016) (w 0x400782f50b1a 0xb60348011005a 0x78c2cd83171805 0x90c022806b9876)) (q (w 0xb40d980110002 0x30046ca409580d2 0xb404a82f70002 0x1eca016c01100d2) (w 0x7c01d838900e6 0xb44188001008a 0x90c035403b8026 0x4022803b0366))))) (q (q (q (q (w 0xee00988310022 0x14c02d803100c1 0x400782f50b1a 0x4401688310076) (w 0x7c27740118026 0x1be41e68336805b 0xabc32e8df318d2 0x2c2c149852c8063)) (q (w 0x3d412c88e310ea 0x10d444080770cea 0x199c4a686b91df6 0x3c24e801f056e) (w 0x1a2c2f3800100d2 0xee17a88450022 0x212a022cb3902a9 0x1a400f883308d6))) (q (q (w 0x21c0cf822e80b7 0x20fc41c818d0cd6 0xea030c011093a 0x21d202dc68b00b6) (w 0x179c0008061008a 0x16c345803b0b46 0x1a42358880808b 0x11401dc68b0076)) (q (w 0x2cd420d404585ea 0x3847718035044a 0x26ec005811313ae 0x170c01081a9001e) (w 0xd678b839118a6 0x1952022c37f0089 0x20c7198b750f4a 0x7a4377405b810e)))) (q (q (q (w 0xa6c05d808318b2 0x2114005893b079e 0x37cc63486f90646 0xabc009801f0cba) (w 0x225c02283870022 0x11c0348001001e 0xf54043824e80c3 0x624233860705fa)) (q (w 0x221c0be80810892 0xfdc42587cf1132 0x2134427802d05d2 0x11400f883310a2) (w 0x18da016c0610022 0x16c0a784d70182 0x37cc0c689970646 0x29ec47d8839056e))) (q (q (w 0x1994009801f107e 0x1ae00880450002 0x21e421e8445084d 0x170411e83ad0b52) (w 0x1df40f481db0dde 0x38cc35287410cbe 0x1fca039c083010e 0x41407b88750ed6)) (q (w 0xbf40b1817d0cea 0xa6a040c0110002 0x24ec19183cf00e6 0x7c1578df318d2) (w 0x1be4008849d0026 0x6941db40738cba 0x294454811705c6 0x1cc4428f0b111a)))))))) (q (q (q (q (q (q (q (w 0x24843c586f90102 0x199400f82b70cba 0x4402280690002 0xb6030802d00d6) (w 0x211421a809d1121 0x11400880130b1a 0x3164018402d805a 0x442d18013112e)) (q (w 0x1140168387108a 0x12bc02e842e805b 0x164c17181a48063 0x11632e86f9047a) (w 0xb202ec4350139 0x35a016c01f011a 0x2112030cf17008e 0x114443403b8076))) (q (q (w 0x267452a4045822e 0x18a406f85d90c06 0x3d415181570c56 0x1dc30f875b0346) (w 0x20ec53d800b158e 0x1a4007883d1066 0x1e2c32e8047005a 0x199c35c801f056e)) (q (w 0xec000865f0efa 0x1dc714406b8022 0x22643018ac70c52 0x197437c884d05d2) (w 0x24ea039c65f0efa 0x180c03b86290546 0x1df42c98899158e 0x1cc445823d0cbe)))) (q (q (q (w 0x7c0358891047a 0x1ae008803b005a 0x4421a80451115 0x211444880010cca) (w 0x185c00f82b70f16 0xec0358387005a 0x31644e086ee8077 0x166c61d81e50022)) (q (w 0xec34580010b9e 0x22944404045805a 0xec00f8045108a 0x172022c2f50077) (w 0x163444880110026 0x4e422803b008a 0x295201dcb5b0959 0x1b5c301845b188a))) (q (q (w 0x14c0ce40459132 0x8f4022806103a2 0x3c54e80350f66 0x3c5c1c885c30042) (w 0x66201acc531ce6 0x78c19e806d1236 0x3aac6f6896d06c2 0xd42e78c010aae)) (q (w 0x314c48783911ce6 0x1a400f8f170b86 0x6a4000802d0022 0xbec04940018026) (w 0x401c40118096 0x1a4a000c37f070e 0x4e44588911a3a 0x200fc3a70001))))) (q (q (q (q (w 0x2354196402d8d1a 0x213c42a82e9081e 0x2e0a01ac66d119a 0x4ac0f2818f02e6) (w 0x11634780008073 0x2029c30b0001 0xf74000405d87ae 0x1a609c800080c3)) (q (w 0x2035c3c50001 0x5e4000406d82f6 0x2061e0800080e7 0x2049c3c70001) (w 0x5bc000409587b6 0x28e1e48000813b 0x2057c01f048d 0xefc00040d58b3e))) (q (q (w 0x37e124800081af 0x2070c19b0001 0xef400040e587b2 0x3de1ef800081d3) (w 0x207ec2030001 0x325c00040ff9666 0x41e63280008203 0x2087cca50001)) (q (w 0x354c0004115849a 0x4766708000822f 0x2091c01f1ab5 0x35dc000412f9a92) (w 0x31606280008267 0x209ac01f07a5 0x373c0004137850a 0x50652080008273)))) (q (q (q (w 0x20a8c6430001 0x151c0004153924a 0x586732800082ab 0x20b1c2970001) (w 0x50c000406580ca 0x59e16680008287 0x2012c0250001 0x6c00040d381a6)) (q (w 0x3e607c80008037 0x20b7c2f30001 0xc040004171945e 0x5e6162800082eb) (w 0x20bdc4990001 0x333c00040f381e6 0x626189800082fb 0x20c6c01f0329))) (q (q (w 0x7c17f40018316 0x5b600f816c8317 0x16a021c01f0085 0x8340f1401f803e) (w 0x20ac05a87ca80b7 0x2a0c31b40b5903e 0x64608180c10186 0x2d2c1a78077040d)) (q (w 0x65638986d5021a 0x58a0ccc80f0035 0x22220cdc38f10c6 0x84c629419d9266) (w 0x26c4d082ee833f 0x2ffc3fc89ca8137 0x1c26a8e690056 0x1a545f88f2c8057)))))) (q (q (q (q (q (w 0x37c676889d06ca 0x794095888a834b 0x13143f081731cd2 0x4ac15181308257) (w 0x224401a889d112e 0x19b446680d7034a 0x101201ac02d0466 0x7240b98c53012a)) (q (w 0xc9c1b2841d095e 0x2274409853b0d2a 0xd40d483570362 0x3a3c02286670eba) (w 0x225c01c888a806b 0x233444e802d1122 0xd601a8e8f0cda 0x35201cc36f10dd))) (q (q (w 0x14d441b4035806a 0x187c08680b48257 0x1d9445e8eac816b 0x4c643a86670cea) (w 0x2344268813f10f5 0x255c257800d083a 0x5403b803d0a72 0x197436a810d1696)) (q (w 0x42c247882a827f 0x296c0d18041020a 0x1b5443a81310342 0x25a434440418cba) (w 0x203c3fd800b0aa6 0x4c632e86d51226 0x4c44488181091d 0x49c01680d3093a)))) (q (q (q (w 0x20c4440816902ca 0x2262093c8971116 0x107411985a50c32 0x203c25782230b26) (w 0x222c03b88971122 0x197436a81270346 0x49e016866d119a 0x21d4020813f1061)) (q (w 0xb4069849d024e 0x10606a8035008a 0x3a3a093c43b0319 0x52c02d40418082) (w 0x1a40b982210312 0x170c62980a9068a 0xd410981bd1e2e 0x18fa054c0410352))) (q (q (w 0x107401481830256 0x255c257809b005e 0x313c54a80d302e6 0x6f40548f1718a6) (w 0x841ab88310426 0xd402280410352 0xd615c862a805f 0x204a020c2b30da5)) (q (w 0x15142a0888102be 0x25444e8c750c62 0x1c1c448813b183e 0xca43e381348137) (w 0x95410785c700ee 0x9943158d130b76 0xdbc56c88b70546 0x1eac32e872f10ae))))) (q (q (q (q (w 0x22740bc88810cae 0xb401781790136 0x26e06a8831008a 0x32bc587812f183d) (w 0x2a2401d40a98e0e 0x3c434940d3895e 0x194c6578abc81e3 0x37dc3bd82690546)) (q (w 0x9a4020412b8c2e 0x1f3c22f812b0686 0x233433286171132 0x164c32f879d0cda) (w 0x197439786f71122 0x1dec1b381228083 0x8cc01a82a30da6 0x164c37b80750082))) (q (q (w 0x5e444588910fc2 0x220404b865d0e5e 0x26c054804510ae 0x20c40178179005a) (w 0x3cc629403581aa 0xbc04b80350352 0x8540ad8786806b 0x10842c984b502da)) (q (w 0x21e47568b4b0196 0x1d74412885b10ee 0x21d42e9866d119a 0x199c3b2865d0daa) (w 0x1e4432d81e28083 0x9142a980271282 0x10401183651366 0x209443b88791096)))) (q (q (q (w 0x2a406a86650c2e 0x164c093402382f2 0x1e34445889110d6 0x197436a82e50cda) (w 0x197436a88670196 0x26c418802301aa 0xb401a802f008a 0x1d7434d80d48047)) (q (w 0x1f0c54a8667021a 0xd5c41880f3153a 0xbc01a80230352 0x12c44e4023808a) (w 0xbe0118199004f 0x47c29887f90a65 0x2164287835a806b 0x107401a84b7108e))) (q (q (w 0x233400e859314be 0x1c6400388970cda 0x31e444b881518aa 0x22b2003c89707d2) (w 0x13c54e8a9501f6 0x7444b800706ae 0x2162003c66d119a 0x19ba01ac84708aa)) (q (w 0x1a8439e85e5099a 0xb9425a843b0d5e 0x323c01a84610966 0xd632e86d51916) (w 0x8ec015816b022d 0xd4002c0f9000a 0x740258011001a 0x1c44e801118a6))))))) (q (q (q (q (q (q (w 0xb4011801d008a 0x2242003c0d5005e 0x3d4078400d805a 0xe140b1835d03ca) (w 0x5cc09b81e3022e 0x246a008cb830336 0x38451280a319ba 0x4dc0f18957022e)) (q (w 0xae007819b02e6 0x222c0068011112d 0xbe0b981368023 0x74010802b18a5) (w 0x78c1c281628057 0xd60cd80df036e 0x2da020c59301a5 0x3d41b181e50376))) (q (q (w 0x2640be80770c3e 0x44007802d0082 0x34445866d119a 0x8c003802d0056) (w 0x46747800d808a 0x184403787af0935 0x2c076807903c6 0x1f540c381670902)) (q (w 0x140cd885b0972 0x164c1ba818c800b 0x118421d888b08c2 0x219c17288910057) (w 0x1d3432e86d5000a 0xb4336878d0cce 0x14e43c28214800b 0x12cc21083e30a6e)))) (q (q (q (w 0x21dc43c88690b26 0x12e33688cd10b6 0x1a6c18e84970381 0xac172888310da) (w 0x12c43382e50966 0x1d743b2878d000a 0x199c33686d50e9a 0x185c01686650cba)) (q (w 0x8c00380450022 0x11843254005801a 0x1f0c54a842109a2 0x141ab804f153a) (w 0x74022802d001a 0x1da2002c0d50046 0x140c25140078afa 0xd941e58053067e))) (q (q (w 0x1b4c0f18dbb01c6 0xa8c0b5873707f6 0x195c39480e101be 0x1cec0d68314801b) (w 0x5c41aa81e28023 0x1a6c445402381be 0x45a015c88110ce 0x5f2025c1cf03ba)) (q (w 0x12c0b383590292 0x134408688d08097 0x21d4193889b127e 0x16e2027c6670eba) (w 0x13c20e84af036e 0x114016859b037e 0x1be74780d5000a 0x21bc03ac36f1139))))) (q (q (q (q (w 0x5840d7881280f3 0x20c4097885700f2 0x28c06283cb05c2 0x4203cc00500de) (w 0x399a04bc0790d56 0x26e02981e3005e 0x1bc0028321012e 0x2cc4d7409780f2)) (q (w 0x26ba059c0110153 0x454100897b1e06 0x25c059805303c6 0x14190807901d2) (w 0x1074027409780de 0x18c018841711b6 0x2c18a80fd0132 0x26c2cd8005037e))) (q (q (w 0x14163804505c2 0x166c04b806f00f2 0x13e06a8e8f005a 0x1be02787070171) (w 0x10dc60b81b7095d 0x25e2828e6880f3 0xe6418803910ad 0xa9c0ba800d0c51)) (q (w 0x215c034859b000a 0x36037804f009a 0x215c04dc4551101 0x114006889d10ea) (w 0x3cc046400d80de 0x13c006806f8352 0x22741e58038801b 0x28c00282c3025e)))) (q (q (q (w 0x106a01cc00d009e 0x1dfc28a845901de 0x16478181470b0e 0x78c2f183a3028a) (w 0x101c02280db019a 0x4409782630e96 0x13c16180f30e0e 0xd62008c00d000a)) (q (w 0x1c4c151834903ca 0x22741b7865d15b2 0x4417688571062 0x21d2006c00d0072) (w 0x4640f882508aa 0x354027806f0019 0x1ff201cc093001b 0x19d408680c7000e))) (q (q (w 0x15a444d400790ea 0x1b343678319129a 0x20ba027ca5b021a 0x21d463a804f0022) (w 0x13e2de88308023 0x16606880d90a65 0x6fc027c04f10e9 0x166c0068157000a)) (q (w 0x1d4406406f805a 0x54c418881310ae 0xa9c3a582a30152 0x174c0d1887500ee) (w 0xe40068157000a 0x1d9435c80450b36 0x1bc32e872f0cce 0x1b4005406f805a)))))) (q (q (q (q (q (w 0x1b600282c700e6 0x307c1b281851061 0x2e1c43a80810022 0x8d40a981e500ee) (w 0xb1c0ab83590e96 0xe4037806d000a 0x54c0084073801a 0x1b403987070432)) (q (w 0x1bc0068157058e 0xb42cd80050072 0x215c1b781188023 0x14b42d7853515a2) (w 0x364068835900b2 0x20c40278005046a 0x1d2c11a889d0efe 0x1bc01c800d02ae))) (q (q (w 0x2b6444e40118022 0xa8c383883110ae 0x54a008c06f0022 0x166c67e800503be) (w 0x13e006802d0022 0x170c0c3809d0469 0x6a402780f318a6 0x35401c800d0022)) (q (w 0x7f44c386be801b 0x3406281b3051e 0x2c44394011800a 0x1cac3aa87ad0a3e) (w 0x18a415183fb0e52 0xc7c022804d18a6 0x3d4636811306ca 0xa400582cb0556)))) (q (q (q (w 0x45c2dd8025083a 0x166c51885b50696 0x7403480df01c2 0x3400881b315fa) (w 0xd943114029800a 0xb041658c5301ea 0x50c03b82a3030e 0x74014825306b2)) (q (w 0x3400881b315fa 0xc9a006c0d5000a 0x21d43408535045a 0x49428083a08023) (w 0x1074008839f066a 0x19ec0298097095e 0x37c15081e301ae 0x14006804500f2))) (q (q (w 0x13aa008c0690b36 0x14c19f80dd0cb6 0x208c1cf80e30053 0x4403b861f01ea) (w 0x78c06b804500f2 0x14034859b0542 0xcfa008c00d01be 0x14c42998673019e)) (q (w 0x33c433f403980a6 0x3ac071833d0836 0x16cc2ea80390052 0x1a42cd82a103c6) (w 0x3406b804501be 0x148c06e4039800a 0x19f4340833d1622 0x78c02980390b5e))))) (q (q (q (q (w 0x34034859b0542 0x202201cc0df000a 0xad402b404d9176 0x1ab43c381db03ae) (w 0x2b5c43380890d5e 0xf41a6836b009a 0x19d430f87130f2e 0x215c32e86571062)) (q (w 0x19cc20d8647024a 0x19942d185b30baa 0x19ec02280bb0636 0x32407a801101ae) (w 0x166c15081e30cb6 0x3406f800500d2 0x16bc2d68680807b 0xe4064833f007a))) (q (q (w 0xa840f180d700a6 0x3406f80050b36 0xe60f280690022 0xf632e81771061) (w 0x1362d98cb70a61 0x1342d782db0c49 0x13633b80dd09c2 0x13e2d98cb717fd)) (q (w 0x13402785af043d 0xe7c19a803d10ea 0x3840f2803906ca 0x35c33d804500a6) (w 0x1a42cd82a103c6 0x4400680df000a 0x23c49587ea8073 0x1ae43a68bb91226)))) (q (q (q (w 0xf603486670c3e 0x78c33f833d014e 0x37c034859b0542 0x1dc002800d008a) (w 0x13e2a9803c809b 0x3840268dbb0079 0xf2026c077008a 0x27c027804d073e)) (q (w 0x39a4636841d00ee 0x11400880390b72 0x1a42cd817501c2 0x4606f8005001a) (w 0x47420d88bb00c5 0xa419f81250cb6 0x11fa014c0e700a6 0x37425687d3010a))) (q (q (w 0x39c014839f024a 0xa606b804500a6 0xa40228605000d 0x78c0ba805301c2) (w 0x7e457280df0542 0x344a880690b36 0x3a3c00280110392 0x43443888d08023)) (q (w 0x11443a841d1062 0x140ae82a70b72 0x1432014c0690b36 0x1840c98dc50cb6) (w 0x170c78b8c5301ce 0x14c002800d161a 0x8c04640398352 0x3401480110352))))))))) (q (q (q (q (q (q (q (w 0x228c09040118126 0x26400540239262 0xb8408381e30416 0xa60028011018a) (w 0x28c3db832b0a25 0x63c06282e102c2 0x1edc289403d8132 0x63c02e83950146)) (q (w 0x145429a872c809b 0x52027c3cb0672 0x28c19785150a6a 0x161c63a8857009e) (w 0xe5c411865b10ea 0xbac01884190cb6 0x264151803d009a 0xa40f0800b01fa))) (q (q (w 0x314170802309e6 0x1140088005001a 0x4043168a20802b 0x7ec0f180f70146) (w 0x6545db4029886e 0x24425640318cba 0xc41398197187a 0x58405182ed005e)) (q (w 0x21d4016859b05c2 0x78c0b080a3019a 0xa4016859b05c2 0x1140088005001a) (w 0x18c2004c0150012 0x2acc014cc750a6a 0x4bc05a403d800a 0xbb4018404d8796)))) (q (q (q (w 0x1d2c03b804d0146 0xd9452983268063 0x16bc333877b0eba 0x1360c784af083a) (w 0x106c41185550299 0x6ec2dc80ad0c3e 0x215c066804d00ee 0x9d40e980a30202)) (q (w 0xa8c100827104e6 0x21d40178b0d0062 0x166c17081e3007a 0x1400685870022) (w 0x2c340f1802f006e 0x24016859b05c2 0x1140088005001a 0xa433f4009802a))) (q (q (w 0x184199833b0053 0x5400480530146 0x260228011001a 0x65a00ac161020d) (w 0x14d4038803184de 0x3dc006852d1616 0xf64638830806f 0x31b40f2865d0e26)) (q (w 0x18b4066803710ea 0x3dc051810105da 0x166c170801503c6 0x240088005005a) (w 0x1dc3ed81a2802b 0x1ae443381e30416 0x14d42c740378cce 0x28c080862d0a5a))))) (q (q (q (q (w 0xb8400a8c75006e 0x1dbc00880050b36 0x114004802d0cce 0x5401b80a2809b) (w 0x166c1708009008a 0x560088005005a 0x5401bc2ed0079 0x1c4c43a8c6d03ca)) (q (w 0xb42cd865d009a 0xc200ac009000a 0x14d40058b0b00ce 0xf2018c00d0cfe) (w 0xc443a8c6d03ca 0xcc4195865d0e26 0x28c1768053065e 0x54062800500c2))) (q (q (w 0x1c3a018c0090022 0x21d201ec5351282 0x1d2c03b803d1696 0x215c33f86d30546) (w 0xf2c02e83330676 0xf633386b91062 0x28c198832b0051 0x2400a8031007a)) (q (w 0x26008800d008a 0x2e1c011401582a6 0x8c03580068047 0xb42cd8045002a) (w 0x1e0048157000a 0x199c3b28c750df9 0x1140a9802d02ae 0x30e2003c009000e)))) (q (q (q (w 0x260ae818f018a 0x67c017817300b5 0xdc0514015801a 0x1c4c0f281610047) (w 0x170a014c3570cba 0x31b4014802f8426 0xb42cd82e1002a 0x4400480070042)) (q (w 0xba00ac005001a 0x1c00a802982a6 0x1400680110012 0x314c02f8000802b) (w 0xe42e1800b1e2e 0x600681a902e2 0x7941ab80610045 0x166c010800118da))) (q (q (w 0x1974389802f000a 0x440048007002a 0xa4016800d000a 0x340088009000e) (w 0x6d2000c0d5000a 0x37b2003c00502aa 0x1d5a004c3310656 0x28c0a980170c42)) (q (w 0xc0c0c385350012 0x574003891b0c56 0x166c022810f061a 0x406a85cf005a) (w 0x1442000c005001a 0x12c074827303aa 0x740b78363004a 0xb42cd825d0722)))))) (q (q (q (q (q (w 0x4b401a80d506b2 0x340d98163070a 0x1b02003c001000a 0x19405183cb1e2e) (w 0x2bf400e800701ea 0xd6415180770722 0x58c1c2812d006a 0x4002800d0366)) (q (w 0x12c16e89ae800f 0x188c07a816f06c6 0x2bf400e80070356 0xa8c03b839106ca) (w 0xe14096803506b2 0x140d9800d02c6 0x3c5c31740078002 0xe441b28afd003a))) (q (q (w 0x55c01a83590546 0x58c1c2812d000e 0x1400081b3001a 0x1c18b81e2800f) (w 0xe14096803506b2 0x40d9819b02c6 0xaf2000c005001a 0x3cb4318400581ca)) (q (w 0x6a40e681cb18ea 0x160028045198e 0x24a4290891f0519 0xb400280078cda) (w 0x89a002c2330002 0x441888670116 0x142002c0050466 0x27f44d840098bfa)))) (q (q (q (w 0x18c429a800910ea 0x20c40e681cb18ea 0x6a444086670d72 0x11406b83fd000e) (w 0x1600280010466 0x222c4488d2d1de5 0x19b44668831112e 0x26000802d000f)) (q (w 0x22044098b310ff5 0x2540f18cf31062 0xb64203400d81ca 0x1c4444540118736) (w 0x369431c40159062 0x5e32f86b50692 0xb4c07f83650029 0x28c176801103c6))) (q (q (w 0x1ad433386b9001a 0x3242006c0450cbe 0x4633386b9012a 0xe6c203822b0fed) (w 0x17842ad867c802b 0x8e7b183790a12 0x8c1b28017176d 0x540f18c91023a)) (q (w 0x28c08382ed019a 0x1ae4022800d0022 0x400280090cce 0x187c02181a2800b) (w 0x3637480ae8013 0x36b411980bb020d 0x21c44581ef11d2 0x2f43ad83cb06ce))))) (q (q (q (q (w 0x215c1578df318d2 0x24a432b87290cba 0xd22008c8310cda 0x225a00ac2f106ce) (w 0x23400280010022 0xaa44ca4005800a 0x1bc400481910212 0x1e7433386b90c3e)) (q (w 0x4632f86b5002a 0x1944381818b0c65 0x564ca80030222 0x7c424486a11745) (w 0x24a414688990f9e 0x1ae400440178cda 0xda41a440098cce 0x11e402a402385e2))) (q (q (w 0x17142c0823f046e 0x233444885930d26 0x1ad40f780230cda 0x233403f40238cbe) (w 0x1abc72a40258cda 0x644084821b047e 0x1e7430f86f10aba 0x23340f785a70cbe)) (q (w 0x12bc43240298cda 0xa420e80770116 0x8c0ce888f0e3e 0x222c33688cd0c2e) (w 0xb441880238002 0x8746d5402f800a 0x169c70e8447084e 0xa2018c1ef0e3e)))) (q (q (q (w 0x92004c0090b26 0x403b802583de 0x2404588670053 0x222c00086650c2e) (w 0xbe002802f005a 0x111c10d86af0b99 0x1a4c12b828b0032 0xbe01788308033)) (q (w 0xfd410b825f0db1 0x314c05086f10aba 0x185c37882a3081a 0x103201ac3650352) (w 0x2a5201bc6c50eea 0xd404580370052 0xd341a7836505e2 0x20c408681a903de))) (q (q (w 0x432f86b506ae 0xbc002802d1116 0x3600686a8800b 0x1bc434988f70bf5) (w 0x17433d82a303de 0xa2405588911116 0x17400381710cf6 0xa62238032800f)) (q (w 0x17040bf803300a9 0x3bcc223823f10ae 0x7bc349866d119a 0xbc041800c805f) (w 0xdac143801104c2 0x1ca442b8df311de 0x7bc33689290cae 0x1c445831b112e))))))) (q (q (q (q (q (q (w 0x14000802d1062 0x360818048800f 0xb7c008c05d0cf5 0x9841fc884e805f) (w 0x164c3ec80af005e 0x1bac3a187870062 0x22c03e86a70d5e 0x7bc30b800d010e)) (q (w 0x172c378803f0cca 0x233432b8729000a 0x222c32f86b50cda 0x1c01680230002) (w 0x316c020884e805f 0xa944c9403180ee 0x21c04180310552 0x185c18d800d0012))) (q (q (w 0x197c35a866d119a 0xbc151801103de 0x1c00280230cca 0x20c4000888b005a) (w 0x1743d880a2800f 0x43415e802a8013 0x2340f08009057e 0x6a41ab86670eba)) (q (w 0xb40038831000a 0x9400040058002 0x1c7c01485a6800f 0x7bc33688cd014a) (w 0x1a4c2df80328013 0x240f788911de6 0x7cc33688cd000e 0x68c04180770cea)))) (q (q (q (w 0x222c0ab86670d72 0x1e0008005005a 0x217c77980290d25 0x233444581ef000e) (w 0x20c33a81f30cda 0xb433386b90346 0x20c4000800502ae 0x1e13e8000800b)) (q (w 0xb9422287830855 0x2643588811b52 0x2d2c3a685a3008a 0x187c08481030002) (w 0xa32006c6670d72 0x344334011932a 0xb400080050bf6 0x13443ca8230801b))) (q (q (w 0x166c02288811bc2 0x4345a5807d0fc2 0xb42cd800710ea 0x433386b90eba) (w 0x2e42002c005001a 0x20c2003c881140e 0x7fc0b14005800a 0x202c379400d871e)) (q (w 0x3142011c08b0cba 0xabc0114025803a 0x40028867004a 0x13fc3c04025912e) (w 0x55c48840298daa 0x9ac62480a30516 0xd4450682a305ae 0xab40f187f71cf2))))) (q (q (q (q (w 0x345cf86b303ca 0xb42cd85cf1876 0x360008025000a 0x1d440e083e505a1) (w 0xc357839105da 0x7940f8816306c6 0x3d405f81c30032 0x7cc25986f90f3a)) (q (w 0xba432e865f0de6 0x211c62d884f109a 0x62001c665003a 0x164c0e1801704fe) (w 0x6632e86f9017e 0x1bcc33282a51122 0x222c045802303e6 0x42015c02d0c2e))) (q (q (w 0xaa45e186e303ee 0xc01588668023 0x4006802d0c2e 0x22001c025000a) (w 0x114045886b0d8e 0x199c3a686b90b46 0x437981f3017e 0x42004c02d0a2e)) (q (w 0x27dc094810b06ee 0x1be444e889110ea 0x8c004808b0cba 0x1bcc0f980bf15fa) (w 0xc30b8341005a 0x400280250b46 0x30406188028013 0x260048866801b)))) (q (q (q (w 0x62008cafd0009 0x223c444875b054a 0x197404581f30de6 0x4c21180148047) (w 0x70c00b827f0d26 0x1d6c2c982a50552 0x2fc011888b1122 0xd0404586f303e6)) (q (w 0x1e7432e872f0c2e 0xb443380010cbe 0xc0048025000a 0x6444640038022) (w 0xa415282af110a 0x1974332861f0346 0x19d2004c6670d72 0x36b409a8159001a))) (q (q (w 0xa1c326820f04c2 0x58c0f28601040a 0x37cc15783650646 0x3632e86f918d2) (w 0x7432e813d0051 0x4140a740138002 0x17a4023801f1102 0x8dc09981a70016)) (q (w 0x58c0f282870466 0x37cc1b283230796 0x224409e887518d2 0x3c3328341112e) (w 0x197c3ce86570f2e 0x254400e865d0df2 0x168c000801300ee 0x4e62b80288017)))))) (q (q (q (q (w 0x173c00980770075 0x197401680010016 0x2e00880050006 0x24043800d112d) (w 0x222a004c001001e 0xa415288910032 0x1994000861f0346 0x185c32e86670d72)) (q (w 0x16a4301807a801b 0xa8c14182810c52 0x116c0b183650ef6 0x12b42dd8251083a) (w 0x3403b803b095e 0x1e2c008800b0012 0x432f86610efa 0xb40028003001e))) (q (q (w 0x2604d889c8003 0x5443fd811b1261 0x14d4386836506fa 0x16ec42b889d1566) (w 0x166c00e81b9166e 0x1141c5400b805a 0x168c24e801d1092 0x2443a400d8016)) (q (w 0x2c00680450013 0x2e0018001000a 0x9a006c01d0d31 0x4005804508fa) (w 0x32007c0050006 0x3c022801b0012 0x400180050016 0x3c0409c81e28003)))) (q (q (w 0x28dc0bd40038352 0x6a40b88003023a 0x160d488fd0007 0x3d12004c08d0001) (w 0x141cd8f010282 0x199c3ae80070006 0x74418810d0042 0x4022800906ae)) (w 0x1aa 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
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
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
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
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h15 h31 h40 h55 h59 h61 h62 h79 h95 h112 h125 h126 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z4015 u62 62) u126 126)
  have u81 := (R (R Z4016 u62 62) u126 126)
  have u33 := (R (R Z4101 u62 62) u126 126)
  have u97 := (R (R Z4102 u62 62) u126 126)
  have u48 := (R (R (R Z4140 u62 62) u112 112) u126 126)
  have u50 := (R (R Z4151 u62 62) u126 126)
  have u114 := (R (R Z4152 u62 62) u126 126)
  have u47 := (R u63 (R u48 (R u15 Z2392 15) 48) 63)
  have good : Claims4 f s2526713 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3946,(R u1 Z9 1),(R u1 Z9 1)⟩,Z960,Z1646,(R Z2749 u119 119)⟩,⟨⟨Z310,(R (R Z4132 u62 62) u126 126),Z310,Z310⟩,Z1132,(R Z1904 u97 97),(R (R Z3122 u123 123) u128 128)⟩,⟨Z522,(R Z1259 u17 17),(R u98 Z2145 98),Z3553⟩,⟨Z702,Z1421,Z2362,Z3793⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4038,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z998 82),Z1763,Z2898⟩,⟨Z353,(R (R Z1181 u95 95) u119 119),(R u40 Z1965 40),Z3317⟩,⟨(R Z559 u79 79),(R u18 Z1297 18),(R (R Z2196 u47 47) u59 59),Z3598⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),Z1441,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3845⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4062,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1043,(R Z1795 u97 97),Z2948⟩,⟨(R u1 Z420 1),Z1210,(R u48 (R u40 Z2029 40) 48),Z3385⟩,⟨Z606,Z1341,(R u48 Z2235 48),Z3644⟩,⟨(R u48 Z793 48),(R u125 Z1483 125),Z2654,Z3885⟩⟩,⟨⟨⟨Z276,Z4110,Z276,Z276⟩,(R u18 Z1081 18),Z1866,(R (R Z3016 u114 114) u126 126)⟩,⟨Z486,Z1229,Z2094,Z3496⟩,⟨Z628,(R (R Z1392 u95 95) u123 123),Z2283,Z3733⟩,⟨(R u82 Z910 82),Z1538,(R Z2696 u114 114),(R (R Z3917 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3955,(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z964 u81 81),(R (R Z1655 u95 95) u128 128),(R (R Z2778 u50 50) u62 62)⟩,⟨⟨(R u15 Z318 15),Z4156,(R u15 Z318 15),(R u15 Z318 15)⟩,(R (R Z1153 u31 31) u55 55),(R u34 Z1911 34),(R u127 (R u125 Z3163 125) 127)⟩,⟨(R u15 Z529 15),Z1265,(R u98 Z2154 98),Z3572⟩,⟨Z711,Z1426,(R (R Z2379 u112 112) u126 126),Z3801⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4045,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1008 82),(R Z1769 u33 33),(R (R (R Z2909 u104 104) u119 119) u128 128)⟩,⟨Z385,Z1187,(R (R (R Z2005 u104 104) u111 111) u119 119),Z3323⟩,⟨(R Z564 u79 79),(R u18 Z1306 18),Z2211,Z3614⟩,⟨Z777,Z1452,(R (R Z2619 u55 55) u59 59),Z3854⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4068,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1051,(R u40 (R u34 Z1810 34) 40),Z2958⟩,⟨(R u65 Z434 65),Z1214,Z2065,Z3445⟩,⟨Z611,(R (R Z1363 u31 31) u59 59),(R u48 Z2242 48),Z3670⟩,⟨Z815,(R Z1494 u95 95),(R Z2670 u50 50),Z3900⟩⟩,⟨⟨⟨Z283,Z4114,Z283,Z283⟩,(R u18 Z1094 18),(R Z1874 u33 33),Z3091⟩,⟨Z492,Z1233,Z2109,Z3517⟩,⟨(R u15 Z633 15),Z1398,(R (R Z2299 u47 47) u61 61),Z3745⟩,⟨Z924,(R Z1550 u126 126),Z2707,Z3925⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3959,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z971 18),(R u34 Z1723 34),Z2795⟩,⟨⟨Z330,(R (R Z4161 u62 62) u126 126),Z330,Z330⟩,Z1158,(R u98 Z1937 98),(R (R u125 Z3175 125) u126 126)⟩,⟨Z536,Z1277,(R u98 Z2161 98),Z3578⟩,⟨Z719,Z1430,Z2488,Z3813⟩⟩,⟨⟨⟨Z175,(R (R Z4049 u62 62) u126 126),Z175,Z175⟩,Z1021,Z1779,(R (R Z2933 u59 59) u61 61)⟩,⟨(R Z401 u104 104),Z1192,(R (R Z2010 u111 111) u119 119),Z3328⟩,⟨Z593,(R u82 Z1323 82),(R (R Z2221 u111 111) u123 123),Z3620⟩,⟨(R u48 (R u15 Z781 15) 48),(R Z1468 u31 31),Z2636,Z3866⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4075,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1063,(R u98 Z1829 98),Z2969⟩,⟨(R u65 Z443 65),Z1218,Z2076,Z3464⟩,⟨Z615,Z1369,Z2258,Z3703⟩,⟨(R (R Z826 u79 79) u112 112),Z1503,Z2679,Z3906⟩⟩,⟨⟨⟨Z293,Z4121,Z293,Z293⟩,(R u82 Z1113 82),Z1881,(R Z3096 u59 59)⟩,⟨(R Z509 u66 66),Z1239,(R Z2115 u97 97),Z3538⟩,⟨Z651,Z1403,Z2311,Z3763⟩,⟨Z936,Z1618,(R (R Z2726 u55 55) u61 61),Z3934⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4031,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z982 18),(R u98 Z1739 98),(R u40 Z2871 40)⟩,⟨⟨Z342,Z4165,Z342,Z342⟩,(R (R Z1177 u95 95) u119 119),(R u98 Z1950 98),(R u63 Z3271 63)⟩,⟨Z547,(R Z1287 u81 81),Z2174,Z3591⟩,⟨Z723,Z1437,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3830⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4055,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1032,Z1790,(R u125 Z2943 125)⟩,⟨(R Z405 u104 104),Z1200,(R u48 (R u40 Z2020 40) 48),Z3337⟩,⟨Z599,(R u82 Z1331 82),(R u48 Z2228 48),Z3637⟩,⟨(R u15 Z785 15),(R (R Z1473 u31 31) u61 61),(R (R Z2646 u119 119) u123 123),Z3881⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4103,(R u65 Z238 65),(R u65 Z238 65)⟩,(R Z1072 u81 81),(R Z1850 u104 104),Z2995⟩,⟨(R u65 Z450 65),Z1225,(R Z2086 u33 33),Z3489⟩,⟨(R u15 Z619 15),(R Z1388 u95 95),(R Z2270 u112 112),Z3719⟩,⟨(R u18 Z891 18),Z1528,Z2690,Z3913⟩⟩,⟨⟨⟨(R u15 Z302 15),Z4128,(R u15 Z302 15),(R u15 Z302 15)⟩,(R u82 Z1120 82),Z1893,Z3117⟩,⟨Z516,Z1248,(R u34 Z2122 34),Z3543⟩,⟨Z663,Z1411,(R u48 Z2330 48),Z3774⟩,⟨Z948,(R Z1630 u31 31),Z2736,Z3938⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3949,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z961,Z1649,Z2753⟩,⟨⟨(R u15 Z314 15),Z4153,(R u15 Z314 15),(R u15 Z314 15)⟩,Z1135,Z1905,(R Z3123 u128 128)⟩,⟨(R u15 Z524 15),(R Z1260 u17 17),(R u98 Z2148 98),Z3559⟩,⟨Z703,Z1423,Z2364,Z3794⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4039,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z999 82),Z1765,(R (R (R Z2906 u104 104) u119 119) u128 128)⟩,⟨(R u40 Z363 40),Z1182,Z1971,Z3318⟩,⟨(R Z560 u79 79),(R u18 Z1299 18),Z2198,Z3602⟩,⟨(R (R (R u15 Z748 15) u31 31) u47 47),Z1444,Z2594,Z3847⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4063,(R u1 Z211 1),(R u1 Z211 1)⟩,(R Z1044 u17 17),(R Z1796 u97 97),(R u125 Z2955 125)⟩,⟨(R u1 Z421 1),Z1211,(R u40 Z2030 40),Z3424⟩,⟨Z607,Z1343,(R u48 Z2236 48),Z3651⟩,⟨(R u48 Z795 48),(R u125 Z1491 125),Z2655,Z3886⟩⟩,⟨⟨⟨Z277,Z4111,Z277,Z277⟩,(R u18 Z1083 18),Z1867,(R (R Z3017 u114 114) u126 126)⟩,⟨Z488,Z1230,Z2100,Z3498⟩,⟨(R u15 Z630 15),(R (R Z1393 u95 95) u123 123),Z2285,Z3735⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1540,(R Z2697 u114 114),Z3918⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3956,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R Z966 u81 81),(R (R Z1656 u95 95) u128 128),(R (R Z2779 u50 50) u62 62)⟩,⟨⟨(R u15 Z320 15),(R (R Z4157 u62 62) u126 126),(R u15 Z320 15),(R u15 Z320 15)⟩,(R (R Z1154 u31 31) u55 55),(R u40 (R u34 Z1916 34) 40),(R u127 (R u125 Z3164 125) 127)⟩,⟨(R u15 Z530 15),Z1267,(R u98 Z2157 98),Z3574⟩,⟨Z714,Z1427,(R u48 (R u40 Z2446 40) 48),Z3803⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4046,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1009 82),(R Z1770 u33 33),(R (R (R Z2910 u104 104) u119 119) u128 128)⟩,⟨Z387,Z1189,(R (R Z2006 u104 104) u111 111),Z3324⟩,⟨Z565,(R u82 Z1316 82),(R (R Z2217 u111 111) u123 123),Z3616⟩,⟨(R u15 Z778 15),Z1453,(R (R Z2620 u55 55) u59 59),Z3858⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4069,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1052,(R u40 (R u34 Z1811 34) 40),(R Z2962 u123 123)⟩,⟨(R u65 Z437 65),Z1215,Z2067,Z3460⟩,⟨Z612,(R (R Z1364 u31 31) u59 59),Z2252,Z3684⟩,⟨Z817,Z1500,(R Z2671 u50 50),Z3901⟩⟩,⟨⟨⟨Z287,Z4118,Z287,Z287⟩,(R u82 Z1103 82),(R Z1875 u33 33),(R Z3092 u59 59)⟩,⟨Z495,Z1234,(R Z2111 u97 97),Z3521⟩,⟨(R u15 Z634 15),Z1399,(R (R Z2300 u47 47) u61 61),Z3756⟩,⟨Z926,(R Z1551 u126 126),(R (R Z2721 u55 55) u61 61),Z3928⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R (R Z3960 u62 62) u126 126),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z972 18),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z2801 u114 114) u126 126)⟩,⟨⟨Z332,Z4162,Z332,Z332⟩,Z1161,(R u98 Z1938 98),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63)⟩,⟨Z541,(R Z1282 u81 81),(R u98 Z2163 98),Z3579⟩,⟨Z720,Z1432,Z2499,Z3817⟩⟩,⟨⟨⟨Z184,Z4050,Z184,Z184⟩,Z1023,Z1780,(R (R Z2934 u59 59) u61 61)⟩,⟨(R Z402 u104 104),Z1196,(R u48 (R u40 Z2013 40) 48),Z3331⟩,⟨Z594,(R u82 Z1325 82),(R (R Z2222 u111 111) u123 123),Z3632⟩,⟨(R u15 Z782 15),(R (R Z1469 u31 31) u61 61),(R (R Z2641 u119 119) u123 123),Z3868⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4076,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1064,(R u98 Z1839 98),(R (R Z2990 u50 50) u62 62)⟩,⟨(R u65 Z446 65),Z1222,Z2077,Z3465⟩,⟨Z616,Z1370,Z2259,Z3706⟩,⟨(R (R Z827 u79 79) u112 112),(R Z1525 u62 62),Z2680,Z3907⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4122,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u82 Z1114 82),Z1882,Z3111⟩,⟨(R Z510 u66 66),Z1242,(R Z2116 u97 97),Z3539⟩,⟨Z652,Z1404,(R u125 Z2319 125),Z3764⟩,⟨Z937,Z1620,(R u125 Z2731 125),Z3935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),(R (R Z4033 u62 62) u126 126),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u18 Z983 18),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2872⟩,⟨⟨Z345,(R (R Z4166 u62 62) u126 126),Z345,Z345⟩,(R Z1178 u119 119),(R Z1955 u104 104),(R u63 (R u48 Z3272 48) 63)⟩,⟨Z548,Z1288,(R (R Z2191 u47 47) u59 59),Z3593⟩,⟨(R u15 Z726 15),Z1438,Z2525,Z3835⟩⟩,⟨⟨⟨Z194,Z4059,Z194,Z194⟩,Z1037,Z1791,(R u125 Z2944 125)⟩,⟨Z406,Z1202,(R u40 Z2021 40),Z3339⟩,⟨Z600,(R u82 Z1332 82),(R u48 Z2229 48),Z3639⟩,⟨(R u48 (R u15 Z786 15) 48),Z1478,Z2647,Z3882⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4104,(R u65 Z239 65),(R u65 Z239 65)⟩,(R Z1074 u81 81),Z1852,Z3007⟩,⟨(R u65 Z452 65),Z1226,(R Z2088 u33 33),Z3491⟩,⟨(R u15 Z620 15),(R (R Z1389 u95 95) u123 123),(R Z2271 u112 112),Z3721⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1529,Z2691,Z3914⟩⟩,⟨⟨⟨(R u15 Z305 15),Z4129,(R u15 Z305 15),(R u15 Z305 15)⟩,(R u82 Z1121 82),Z1894,(R (R Z3118 u123 123) u128 128)⟩,⟨(R u15 Z517 15),Z1251,(R u34 Z2125 34),Z3545⟩,⟨Z664,Z1412,(R u48 Z2331 48),Z3786⟩,⟨Z950,(R Z1631 u31 31),(R u125 Z2743 125),(R (R Z3939 u62 62) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3950,(R u65 Z24 65),(R u65 Z24 65)⟩,Z962,(R Z1653 u95 95),Z2756⟩,⟨⟨(R u15 Z315 15),Z4154,(R u15 Z315 15),(R u15 Z315 15)⟩,Z1141,(R u40 (R u34 Z1906 34) 40),(R u127 (R u125 Z3161 125) 127)⟩,⟨(R u15 Z525 15),Z1262,(R u98 Z2151 98),Z3560⟩,⟨Z705,Z1424,(R (R Z2376 u112 112) u126 126),Z3799⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4040,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1000 82),Z1766,(R (R Z2907 u119 119) u128 128)⟩,⟨Z382,Z1184,(R (R Z1984 u47 47) u55 55),Z3319⟩,⟨(R Z561 u79 79),(R u18 Z1303 18),Z2200,Z3603⟩,⟨(R (R (R u15 Z749 15) u31 31) u47 47),Z1446,(R (R Z2615 u55 55) u59 59),Z3848⟩⟩,⟨⟨⟨(R u1 Z212 1),(R (R Z4064 u62 62) u126 126),(R u1 Z212 1),(R u1 Z212 1)⟩,(R Z1046 u17 17),(R u40 (R u34 Z1800 34) 40),(R u125 Z2956 125)⟩,⟨(R u1 Z423 1),Z1212,(R u48 (R u40 Z2031 40) 48),Z3434⟩,⟨Z608,Z1344,(R u48 Z2240 48),Z3665⟩,⟨(R u48 Z796 48),(R u125 Z1492 125),Z2656,Z3895⟩⟩,⟨⟨⟨Z281,Z4112,Z281,Z281⟩,(R u18 Z1087 18),Z1868,Z3071⟩,⟨Z489,Z1231,Z2103,Z3500⟩,⟨(R u15 Z631 15),Z1394,Z2294,Z3739⟩,⟨Z917,(R Z1548 u126 126),(R Z2699 u114 114),Z3923⟩⟩⟩,⟨⟨⟨⟨Z88,Z3957,Z88,Z88⟩,(R Z967 u81 81),(R (R Z1657 u95 95) u128 128),Z2782⟩,⟨⟨Z323,Z4158,Z323,Z323⟩,(R (R Z1155 u31 31) u55 55),(R u40 (R u34 Z1917 34) 40),(R u127 (R u125 Z3165 125) 127)⟩,⟨(R u15 Z531 15),Z1273,(R u98 Z2158 98),Z3575⟩,⟨Z716,Z1428,(R u48 Z2448 48),Z3806⟩⟩,⟨⟨⟨Z139,Z4047,Z139,Z139⟩,(R u82 Z1011 82),Z1777,Z2912⟩,⟨Z391,Z1190,(R (R (R Z2008 u104 104) u111 111) u119 119),Z3325⟩,⟨Z588,(R u82 Z1319 82),(R (R Z2219 u111 111) u123 123),Z3618⟩,⟨(R u15 Z779 15),Z1455,Z2624,Z3860⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4073,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1053,(R u98 Z1827 98),Z2965⟩,⟨(R u65 Z440 65),Z1216,Z2070,Z3462⟩,⟨Z613,(R (R Z1366 u31 31) u59 59),Z2253,Z3686⟩,⟨Z820,Z1501,(R Z2673 u50 50),Z3902⟩⟩,⟨⟨⟨Z288,Z4119,Z288,Z288⟩,(R u82 Z1107 82),(R Z1877 u33 33),(R Z3093 u59 59)⟩,⟨Z497,Z1235,(R Z2112 u97 97),Z3524⟩,⟨Z643,Z1400,(R (R Z2302 u47 47) u61 61),Z3758⟩,⟨Z934,Z1606,(R (R Z2722 u55 55) u61 61),Z3929⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4019,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z974 18),(R u98 Z1735 98),(R (R Z2804 u114 114) u126 126)⟩,⟨⟨Z333,Z4163,Z333,Z333⟩,Z1167,(R u98 Z1948 98),(R u63 Z3269 63)⟩,⟨Z542,(R Z1285 u81 81),Z2166,Z3581⟩,⟨Z721,Z1433,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3823⟩⟩,⟨⟨⟨Z185,Z4053,Z185,Z185⟩,Z1025,Z1781,(R (R Z2935 u59 59) u61 61)⟩,⟨(R Z403 u104 104),Z1197,(R u48 (R u40 Z2016 40) 48),Z3333⟩,⟨Z595,(R u82 Z1328 82),Z2223,Z3633⟩,⟨(R u15 Z783 15),(R (R Z1470 u31 31) u61 61),(R (R Z2642 u119 119) u123 123),Z3875⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4077,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1065,(R u98 Z1840 98),(R (R Z2991 u50 50) u62 62)⟩,⟨(R u65 Z447 65),Z1223,Z2080,Z3467⟩,⟨Z617,Z1375,Z2265,Z3716⟩,⟨(R (R Z828 u79 79) u112 112),(R Z1526 u62 62),Z2681,Z3908⟩⟩,⟨⟨⟨(R Z298 u66 66),(R (R Z4123 u62 62) u126 126),(R Z298 u66 66),(R Z298 u66 66)⟩,(R u82 Z1115 82),Z1887,Z3112⟩,⟨Z512,Z1245,Z2117,Z3540⟩,⟨Z653,Z1406,(R Z2324 u111 111),Z3765⟩,⟨(R Z940 u17 17),Z1623,(R u125 Z2734 125),Z3936⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4034,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z985 18),Z1746,(R u40 Z2878 40)⟩,⟨⟨(R Z347 u79 79),(R (R Z4167 u62 62) u126 126),(R Z347 u79 79),(R Z347 u79 79)⟩,(R (R Z1179 u95 95) u119 119),Z1958,(R u63 Z3273 63)⟩,⟨Z554,(R u18 Z1290 18),(R (R Z2193 u47 47) u59 59),Z3595⟩,⟨(R u15 Z729 15),Z1439,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3837⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4060,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1038,Z1792,(R u125 Z2945 125)⟩,⟨(R u1 Z411 1),Z1205,(R u48 (R u40 Z2025 40) 48),Z3341⟩,⟨Z604,(R u82 Z1334 82),(R u48 Z2230 48),Z3641⟩,⟨(R u48 (R u15 Z787 15) 48),(R u125 Z1480 125),Z2652,Z3883⟩⟩,⟨⟨⟨Z244,Z4108,Z244,Z244⟩,Z1076,Z1854,(R (R Z3012 u114 114) u126 126)⟩,⟨Z455,Z1227,Z2091,Z3493⟩,⟨(R u15 Z621 15),(R (R Z1390 u95 95) u123 123),(R Z2275 u112 112),Z3722⟩,⟨(R u82 Z906 82),Z1532,Z2693,Z3915⟩⟩,⟨⟨⟨(R u15 Z308 15),Z4130,(R u15 Z308 15),(R u15 Z308 15)⟩,Z1129,(R Z1901 u97 97),(R (R Z3119 u123 123) u128 128)⟩,⟨(R u15 Z518 15),Z1254,(R u34 Z2131 34),Z3546⟩,⟨(R Z670 u79 79),Z1413,(R u48 Z2333 48),Z3787⟩,⟨Z951,Z1643,(R u125 Z2744 125),Z3944⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3951,(R u65 Z25 65),(R u65 Z25 65)⟩,Z963,(R (R Z1654 u95 95) u128 128),Z2757⟩,⟨⟨(R u15 Z317 15),Z4155,(R u15 Z317 15),(R u15 Z317 15)⟩,(R (R Z1151 u31 31) u55 55),(R u34 Z1910 34),(R u127 (R u125 Z3162 125) 127)⟩,⟨Z528,Z1264,(R u98 Z2152 98),Z3561⟩,⟨Z710,Z1425,(R (R Z2378 u112 112) u126 126),Z3800⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4044,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1007 82),(R Z1768 u33 33),(R (R Z2908 u104 104) u119 119)⟩,⟨Z384,Z1186,Z1997,Z3321⟩,⟨(R Z563 u79 79),(R u18 Z1305 18),Z2205,Z3613⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),Z1447,(R (R Z2616 u55 55) u59 59),Z3849⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4067,(R u1 Z213 1),(R u1 Z213 1)⟩,(R Z1048 u17 17),(R u34 Z1802 34),(R u125 Z2957 125)⟩,⟨(R u1 Z424 1),Z1213,Z2064,Z3437⟩,⟨Z610,Z1355,(R u48 Z2241 48),Z3668⟩,⟨Z814,(R u125 Z1493 125),Z2657,Z3896⟩⟩,⟨⟨⟨Z282,(R (R Z4113 u62 62) u126 126),Z282,Z282⟩,(R u18 Z1089 18),Z1872,Z3085⟩,⟨Z491,Z1232,Z2106,Z3505⟩,⟨(R u15 Z632 15),Z1395,(R (R Z2297 u47 47) u61 61),Z3741⟩,⟨Z922,(R Z1549 u126 126),Z2700,Z3924⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3958,(R u1 Z89 1),(R u1 Z89 1)⟩,Z970,(R u34 Z1720 34),Z2783⟩,⟨⟨Z329,Z4160,Z329,Z329⟩,Z1156,(R u98 Z1936 98),(R u127 (R u125 Z3166 125) 127)⟩,⟨Z532,Z1274,(R u98 Z2160 98),Z3577⟩,⟨Z718,Z1429,(R u48 (R Z2458 u47 47) 48),Z3810⟩⟩,⟨⟨⟨Z172,Z4048,Z172,Z172⟩,(R u82 Z1012 82),Z1778,Z2922⟩,⟨Z400,Z1191,(R (R (R Z2009 u104 104) u111 111) u119 119),Z3327⟩,⟨Z590,(R u82 Z1322 82),(R Z2220 u123 123),Z3619⟩,⟨(R u15 Z780 15),Z1464,Z2630,Z3861⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4074,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1057,(R u98 Z1828 98),Z2968⟩,⟨(R u65 Z441 65),Z1217,Z2074,Z3463⟩,⟨Z614,(R (R Z1367 u31 31) u59 59),Z2257,Z3697⟩,⟨(R (R Z825 u79 79) u112 112),Z1502,Z2678,Z3903⟩⟩,⟨⟨⟨Z289,Z4120,Z289,Z289⟩,(R u82 Z1109 82),Z1880,(R Z3094 u59 59)⟩,⟨Z498,Z1236,(R Z2114 u97 97),Z3536⟩,⟨Z650,Z1401,(R u125 Z2308 125),Z3762⟩,⟨Z935,Z1617,(R (R Z2724 u55 55) u61 61),Z3930⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4030,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z981 18),(R u98 Z1736 98),Z2859⟩,⟨⟨Z336,(R (R Z4164 u62 62) u126 126),Z336,Z336⟩,(R Z1176 u95 95),(R u98 Z1949 98),(R u63 (R u48 Z3270 48) 63)⟩,⟨Z546,(R Z1286 u81 81),Z2170,Z3586⟩,⟨Z722,Z1436,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3826⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4054,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1027,Z1789,(R (R Z2938 u59 59) u61 61)⟩,⟨(R Z404 u104 104),Z1199,(R u48 (R u40 Z2019 40) 48),Z3335⟩,⟨Z598,(R u82 Z1329 82),(R u48 Z2224 48),Z3635⟩,⟨(R u48 (R u15 Z784 15) 48),(R (R Z1471 u31 31) u61 61),(R (R Z2645 u119 119) u123 123),Z3880⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z4078 u62 62) u126 126),(R u65 Z237 65),(R u65 Z237 65)⟩,(R Z1071 u81 81),(R u98 Z1841 98),Z2994⟩,⟨(R u65 Z449 65),Z1224,Z2083,Z3488⟩,⟨Z618,Z1381,Z2269,Z3718⟩,⟨(R u18 Z890 18),Z1527,Z2682,Z3912⟩⟩,⟨⟨⟨Z300,Z4127,Z300,Z300⟩,(R u82 Z1119 82),Z1892,Z3113⟩,⟨(R u15 Z513 15),Z1247,(R u34 Z2119 34),Z3542⟩,⟨Z654,Z1407,Z2329,Z3773⟩,⟨(R Z941 u17 17),(R Z1629 u31 31),(R u125 Z2735 125),Z3937⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4035,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z997 82),Z1754,(R Z2881 u55 55)⟩,⟨(R Z348 u79 79),(R (R Z1180 u95 95) u119 119),(R u40 Z1962 40),(R u63 (R u48 Z3274 48) 63)⟩,⟨Z558,(R u18 Z1293 18),(R (R Z2195 u47 47) u59 59),Z3596⟩,⟨(R u15 Z735 15),Z1440,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3842⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4061,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1039,(R Z1794 u97 97),Z2947⟩,⟨(R u1 Z417 1),Z1208,(R u48 (R u40 Z2028 40) 48),Z3382⟩,⟨Z605,Z1337,Z2233,Z3642⟩,⟨(R u48 Z790 48),(R u125 Z1482 125),Z2653,Z3884⟩⟩,⟨⟨⟨Z275,Z4109,Z275,Z275⟩,(R u18 Z1077 18),Z1860,(R (R Z3013 u114 114) u126 126)⟩,⟨Z459,Z1228,Z2093,Z3495⟩,⟨(R u15 Z622 15),(R Z1391 u123 123),Z2276,Z3724⟩,⟨(R u82 Z907 82),Z1534,(R Z2694 u114 114),Z3916⟩⟩,⟨⟨⟨(R u15 Z309 15),Z4131,(R u15 Z309 15),(R u15 Z309 15)⟩,Z1130,(R Z1903 u97 97),(R (R Z3120 u123 123) u128 128)⟩,⟨(R u15 Z519 15),(R Z1256 u17 17),(R u34 Z2134 34),Z3547⟩,⟨Z700,Z1420,(R Z2354 u62 62),Z3789⟩,⟨Z952,Z1644,Z2745,Z3945⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
