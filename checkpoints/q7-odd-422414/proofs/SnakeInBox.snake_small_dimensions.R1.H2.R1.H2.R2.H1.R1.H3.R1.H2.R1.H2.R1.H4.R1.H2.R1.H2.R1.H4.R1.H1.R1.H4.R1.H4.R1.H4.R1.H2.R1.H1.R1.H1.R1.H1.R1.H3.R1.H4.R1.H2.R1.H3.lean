import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1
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
private def s1871527 : Store4 := (node (node (node (node (node (lf 548871) (lf 103916399648923) (lf 16309313715) (lf 15033909344)) (node (lf 14161207443) (lf 120410416455883) (lf 3309861) (lf 138553498501216)) (node (lf 417827) (lf 66526963769369) (lf 3252619) (lf 417827)) (node (lf 15906349229) (lf 2007269) (lf 133051376877596) (lf 15906349229))) (node (node (lf 10134610055) (lf 103916399599773) (lf 2040039) (lf 1597541)) (node (lf 14429642899) (lf 1062970472097464460) (lf 3293509) (lf 133056611369066)) (node (lf 1324080283297005574) (lf 1558295504352788506) (lf 11678122000) (lf 1324080283297005574)) (node (lf 97318524493969) (lf 66528037642313) (lf 14631067738) (lf 97318524493969))) (node (node (lf 13624270987) (lf 1679555) (lf 16712114409) (lf 15369617486)) (node (lf 120407060603027) (lf 63227623530515) (lf 3473755) (lf 120407060603027)) (node (lf 7046766601) (lf 68725718605901) (lf 10939990040) (lf 7046766601)) (node (lf 7852171315) (lf 129758144512170) (lf 13825851470) (lf 7852171315))) (node (node (lf 113811198697611) (lf 8486466157489772093634) (lf 3227907) (lf 138552827412566)) (node (lf 14832345243) (lf 16443482325) (lf 3211625) (lf 14832345243)) (node (lf 102816082649227) (lf 1843297) (lf 10469269532) (lf 102816082649227)) (node (lf 12282388631) (lf 9298226494919463764140) (lf 14362787926) (lf 12282388631)))) (node (node (node (lf 1204359) (lf 103366643826858) (lf 68727597867123) (lf 15704997994)) (node (lf 7748434236364146507923) (lf 120410416439435) (lf 3162411) (lf 15705350250)) (node (lf 1466531) (lf 123709622509721) (lf 3506553) (lf 1466531)) (node (lf 96218744414351) (lf 1612345848116297766) (lf 1425571) (lf 96218744414351))) (node (node (lf 13356032135) (lf 499769) (lf 1990871) (lf 15704342595)) (node (lf 7896026202252887867526) (lf 13893189774) (lf 3457359) (lf 138554572243056)) (node (lf 100616656707719) (lf 120960977617098) (lf 13087408144) (lf 100616656707719)) (node (lf 1080961228892078224) (lf 136905372803303) (lf 15435874339) (lf 1080961228892078224))) (node (node (lf 15944059559947) (lf 1745101) (lf 1711436585663037532) (lf 133054732320846)) (node (lf 14698111123) (lf 120410819158163) (lf 3375457) (lf 14698111123)) (node (lf 15637749927) (lf 123709890978005) (lf 10201096216) (lf 15637749927)) (node (lf 12685090997) (lf 68727060930667) (lf 1425509) (lf 12685090997))) (node (node (lf 13892968591) (lf 8486466157489704943750) (lf 3449251) (lf 126458467762266)) (node (lf 1237135) (lf 1540279456911474710) (lf 3441003) (lf 1237135)) (node (lf 6862972516324592599178) (lf 1859683) (lf 12483526684) (lf 6862972516324592599178)) (node (lf 3825541145) (lf 16175169768) (lf 1876150) (lf 3825541145)))) (node (node (node (lf 1335435) (lf 1548349) (lf 112434676543674628493180980) (lf 16912957564)) (node (lf 954862087519273109) (lf 8634004080183119200394) (lf 3309875) (lf 16644874360)) (node (lf 1417385) (lf 9150593986187843240136) (lf 3375485) (lf 1417385)) (node (lf 96768768655502) (lf 15638257831) (lf 1523875) (lf 96768768655502))) (node (node (lf 22541666230281) (lf 614467) (lf 1761463) (lf 16241942642)) (node (lf 14563877015) (lf 5302198289) (lf 3408215) (lf 14563877015)) (node (lf 6715398561535624495238) (lf 120410617757850) (lf 15369109520) (lf 6715398561535624495238)) (node (lf 102816485367955) (lf 9150666052579048063144) (lf 16107462768) (lf 102816485367955))) (node (node (lf 1171471) (lf 1630279) (lf 139104664395965) (lf 123159664394326)) (node (lf 120409073868947) (lf 8043744303020015894674) (lf 3514795) (lf 120409073868947)) (node (lf 15637881001) (lf 139103053766869) (lf 119856968712216) (lf 15637881001)) (node (lf 101717107957927) (lf 132507057873101) (lf 16107552880) (lf 101717107957927))) (node (node (lf 3288473609) (lf 15638012103) (lf 3383707) (lf 136354072559706)) (node (lf 1843357) (lf 14564384967) (lf 3285391) (lf 1843357)) (node (lf 8633913991695749628042) (lf 8929260084949279064226) (lf 117658213859356) (lf 8633913991695749628042)) (node (lf 101717107875993) (lf 1990771) (lf 16241836146) (lf 101717107875993)))) (node (node (node (lf 873787397950750854) (lf 68723570810909) (lf 9298276040563618513076) (lf 14630469699)) (node (lf 10268893331) (lf 893005) (lf 3522881) (lf 133056342933606)) (node (lf 1876141) (lf 1794139) (lf 3506557) (lf 1876141)) (node (lf 3288670225) (lf 1908841) (lf 13825064995) (lf 3288670225))) (node (node (lf 2885804043) (lf 1663171) (lf 1693419988130267224) (lf 117661569302606)) (node (lf 10537361555) (lf 7584096273) (lf 3539287) (lf 10537361555)) (node (lf 3825541159) (lf 68725987057755) (lf 133050571571216) (lf 3825541159)) (node (lf 133603213598867) (lf 1630362445917274154) (lf 1491118) (lf 133603213598867))) (node (node (lf 11745239183) (lf 127007486189767) (lf 139104597278908) (lf 128657222615126)) (node (lf 51129237069845) (lf 16443416787) (lf 3408231) (lf 51129237069845)) (node (lf 96218878664843) (lf 123709890928797) (lf 131951596797976) (lf 96218878664843)) (node (lf 12416639143) (lf 139104396091597) (lf 1523894) (lf 12416639143))) (node (node (lf 1204243) (lf 50033081294923) (lf 3375389) (lf 128657893703776)) (node (lf 123155772539024) (lf 66526963769431) (lf 3424627) (lf 123155772539024)) (node (lf 12684992683) (lf 958565) (lf 15369207836) (lf 12684992683)) (node (lf 1116994424628740248) (lf 1666395641519685682) (lf 1597626) (lf 1116994424628740248))))) (node (node (node (node (lf 548883) (lf 103916399583387) (lf 16309182643) (lf 1523813)) (node (lf 12013756563) (lf 129206509478091) (lf 3326245) (lf 15435874405)) (node (lf 811043) (lf 123709622509781) (lf 3375481) (lf 811043)) (node (lf 97318524510375) (lf 1892455) (lf 136349911810076) (lf 97318524510375))) (node (node (lf 11208351879) (lf 139100906021037) (lf 2040023) (lf 1876163)) (node (lf 12282159239) (lf 1695823) (lf 3359055) (lf 136355146301546)) (node (lf 100617059377319) (lf 121510733439179) (lf 12214992912) (lf 100617059377319)) (node (lf 132503030849705) (lf 66528037642281) (lf 15033720928) (lf 132503030849705))) (node (node (lf 11476885643) (lf 1745091) (lf 16712114393) (lf 126457662455886)) (node (lf 102814874558603) (lf 63228026216531) (lf 3490139) (lf 102814874558603)) (node (lf 89464347826477860678582280) (lf 51133398229021) (lf 11678187544) (lf 89464347826477860678582280)) (node (lf 12416622771) (lf 129758144315562) (lf 14362722390) (lf 12416622771))) (node (node (lf 11745222791) (lf 7896134315035445444742) (lf 3260675) (lf 123159932829786)) (node (lf 14832607389) (lf 9003002018649834406036) (lf 3309929) (lf 14832607389)) (node (lf 129205167055019) (lf 193520556802136) (lf 10940022812) (lf 129205167055019)) (node (lf 12282290327) (lf 9298240007367613317292) (lf 14631223386) (lf 12282290327)))) (node (node (node (lf 1335431) (lf 103366643826842) (lf 66528306159701) (lf 16107651184)) (node (lf 15944596496403) (lf 129206509461643) (lf 3162419) (lf 16108003440)) (node (lf 1859747) (lf 119311441666201) (lf 3539321) (lf 1859747)) (node (lf 792729753094504590) (lf 1612345848116068390) (lf 1490979) (lf 792729753094504590))) (node (node (lf 7305658333200028598407) (lf 175925887434800) (lf 1990839) (lf 15705071722)) (node (lf 10330573028832560988180) (lf 13893157006) (lf 3490127) (lf 136355683172466)) (node (lf 100617059360903) (lf 120960977617050) (lf 113259361976336) (lf 100617059360903)) (node (lf 1466419) (lf 132506789404873) (lf 15436374118) (lf 1466419))) (node (node (lf 24740957921293) (lf 1876173) (lf 1711436585662906428) (lf 136353267253326)) (node (lf 12550627467) (lf 120410953375891) (lf 3408225) (lf 12550627467)) (node (lf 12416589993) (lf 123709890977997) (lf 13087473688) (lf 12416589993)) (node (lf 16443187381) (lf 68727060930637) (lf 1876142) (lf 16443187381))) (node (node (lf 7600842263877932630150) (lf 1646665) (lf 3482023) (lf 128657491050586)) (node (lf 10335993998) (lf 1540279456911376406) (lf 3457387) (lf 10335993998)) (node (lf 8633913991695816810658) (lf 63229100089443) (lf 10469531676) (lf 8633913991695816810658)) (node (lf 8120639513) (lf 132506990739632) (lf 15436529766) (lf 8120639513)))) (node (node (node (lf 1597579) (lf 4094074909) (lf 139104664576181) (lf 13826023502)) (node (lf 1237015) (lf 8634058123378647646346) (lf 3375425) (lf 16913309820)) (node (lf 1482921) (lf 9150593986187843240088) (lf 3391869) (lf 1482921)) (node (lf 96218677297294) (lf 15504007335) (lf 1597475) (lf 96218677297294))) (node (node (lf 40133852274697) (lf 680003) (lf 1117025763931635894) (lf 16643981379)) (node (lf 1269787) (lf 7584096335) (lf 3424599) (lf 1269787)) (node (lf 8486285992611741450374) (lf 1810525) (lf 126453501706256) (lf 8486285992611741450374)) (node (lf 133603213615283) (lf 9150634525732254580904) (lf 16241680498) (lf 133603213615283))) (node (node (lf 43431850270731) (lf 47834058006599) (lf 139104127525053) (lf 14362124374)) (node (lf 120409073868939) (lf 8929188018558074372242) (lf 3539297) (lf 120409073868939)) (node (lf 1400875) (lf 139103053766861) (lf 123155503644696) (lf 1400875)) (node (lf 101717107957911) (lf 132507057873069) (lf 16241770610) (lf 101717107957911))) (node (node (lf 10035244958226898321416) (lf 15638143177) (lf 3522833) (lf 138553095848026)) (node (lf 1253521) (lf 14564384919) (lf 3482023) (lf 1253521)) (node (lf 4094009387) (lf 8929278099347788546210) (lf 119857237147676) (lf 4094009387)) (node (lf 136901614297257) (lf 64329148555347) (lf 16644489336) (lf 136901614297257)))) (node (node (node (lf 1105927) (lf 68723570745373) (lf 9150688575524852891828) (lf 14631329882)) (node (lf 10268893319) (lf 14832738507) (lf 3547567) (lf 136354877866086)) (node (lf 1876149) (lf 1558296054712647754) (lf 3383707) (lf 1876149)) (node (lf 7583703057) (lf 66528037642343) (lf 13825761358) (lf 7583703057))) (node (node (lf 13624254603) (lf 1728707) (lf 1693419988130267192) (lf 119860592590926)) (node (lf 10537361547) (lf 1728595) (lf 3359067) (lf 10537361547)) (node (lf 7046766631) (lf 53332555816989) (lf 136349106503696) (lf 7046766631)) (node (lf 8929043885775664726162) (lf 1630361895557480490) (lf 1523886) (lf 8929043885775664726162))) (node (node (lf 13892722831) (lf 113812943986823) (lf 139104060407996) (lf 131955757547606)) (node (lf 10478164998020038606868) (lf 14832836821) (lf 3424615) (lf 10478164998020038606868)) (node (lf 129204361732267) (lf 139103322218701) (lf 133051108442136) (lf 129204361732267)) (node (lf 12416639127) (lf 139104396091565) (lf 1491011) (lf 12416639127))) (node (node (lf 3422740499) (lf 58829979639883) (lf 3522845) (lf 131956428636256)) (node (lf 1335331) (lf 53332287348761) (lf 3506547) (lf 1335331)) (node (lf 15906218155) (lf 1876195) (lf 126454307012636) (lf 15906218155)) (node (lf 1116994424628641944) (lf 1666395090623021106) (lf 13825949774) (lf 1116994424628641944))))) (node (node (node (node (lf 9518817198302440800262) (lf 102816351084699) (lf 1099011914909499570) (lf 1876154)) (node (lf 14161240211) (lf 129207314784459) (lf 3211559) (lf 15436914790)) (node (lf 1368227) (lf 119311441764505) (lf 3424633) (lf 1368227)) (node (lf 97318524510351) (lf 57731273482311) (lf 138548935098396) (lf 97318524510351))) (node (node (lf 11208417415) (lf 139100906021021) (lf 2039991) (lf 15435874371)) (node (lf 14429642887) (lf 1504245711217672206) (lf 3408207) (lf 133057014022256)) (node (lf 96218610196615) (lf 121510733373595) (lf 12483428368) (lf 96218610196615)) (node (lf 132503030849681) (lf 108807456308923179341512744) (lf 1335397) (lf 132503030849681))) (node (node (lf 13624369291) (lf 1679561) (lf 1121530463204868280) (lf 128656685744206)) (node (lf 120409073885339) (lf 50033618214931) (lf 3539291) (lf 120409073885339)) (node (lf 11879653543) (lf 68725718605853) (lf 12215058456) (lf 11879653543)) (node (lf 12685058227) (lf 129207784521898) (lf 14631157850) (lf 12685058227))) (node (node (lf 13892706439) (lf 8486430125394151096454) (lf 3293443) (lf 14630559834)) (node (lf 1269911) (lf 1761367) (lf 3359083) (lf 1269911)) (node (lf 129204361715851) (lf 15101305049) (lf 11678220316) (lf 129204361715851)) (node (lf 828762948696850582) (lf 1974385) (lf 15033876576) (lf 828762948696850582)))) (node (node (node (lf 1597575) (lf 103366643761306) (lf 66528306159669) (lf 16241868914)) (node (lf 29139004497941) (lf 129207314768011) (lf 3195187) (lf 16241279077)) (node (lf 10773348927599370633250) (lf 136904298930389) (lf 3187075) (lf 10773348927599370633250)) (node (lf 96768768688294) (lf 1612345298024710182) (lf 1491107) (lf 96768768688294))) (node (node (lf 1122313) (lf 1597507) (lf 1892567) (lf 16107044931)) (node (lf 10330573028832560988168) (lf 113813011087502) (lf 3539279) (lf 138554706460786)) (node (lf 127005875364007) (lf 120960977551514) (lf 117657408552976) (lf 127005875364007)) (node (lf 1378130076700524562) (lf 136905372803273) (lf 15704342563) (lf 1378130076700524562))) (node (node (lf 774704907479523466) (lf 1876181) (lf 1711436585126035516) (lf 138552290541646)) (node (lf 14698111115) (lf 133605361344659) (lf 3440993) (lf 14698111115)) (node (lf 15637815465) (lf 139103322218715) (lf 113259898847256) (lf 15637815465)) (node (lf 12685058197) (lf 68727060930605) (lf 15436464230) (lf 12685058197))) (node (node (lf 1140973577) (lf 7047028745) (lf 3514795) (lf 131956025983066)) (node (lf 1286297) (lf 1540278906820018198) (lf 3506539) (lf 1286297)) (node (lf 8633859947400709554314) (lf 106993846205060452603936802) (lf 13087506460) (lf 8633859947400709554314)) (node (lf 101717107974297) (lf 16175169712) (lf 15704965226) (lf 101717107974297)))) (node (node (node (lf 1335443) (lf 4094009373) (lf 139104933028053) (lf 14362001475)) (node (lf 47830433718291) (lf 8634058124478159274122) (lf 3408193) (lf 128658296356966)) (node (lf 1876137) (lf 9150562459341049888920) (lf 3416479) (lf 1876137)) (node (lf 1450033) (lf 15503777959) (lf 1335363) (lf 1450033))) (node (node (lf 900812294652559497) (lf 811075) (lf 2039929) (lf 16644595832)) (node (lf 50029725442067) (lf 6510206993) (lf 3473751) (lf 50029725442067)) (node (lf 8486322021408760414342) (lf 53332555817045) (lf 128652524994576) (lf 8486322021408760414342)) (node (lf 102816619585683) (lf 1630362445917470794) (lf 16644333688) (lf 102816619585683))) (node (node (lf 96216999387275) (lf 56630687948871) (lf 139104597410012) (lf 15369683030)) (node (lf 8043618171440365453450) (lf 14564368595) (lf 3342691) (lf 8043618171440365453450)) (node (lf 1342096881098178570) (lf 139103053766813) (lf 126454038577176) (lf 1342096881098178570)) (node (lf 12416639155) (lf 139104127639757) (lf 16644423800) (lf 12416639155))) (node (node (lf 11879456911) (lf 1044953874296258696) (lf 3522841) (lf 15369764960)) (node (lf 1843353) (lf 972895731106496662) (lf 3359091) (lf 1843353)) (node (lf 7315234859) (lf 827491) (lf 123155772080156) (lf 7315234859)) (node (lf 136901614297241) (lf 1666395641519816786) (lf 16912924796) (lf 136901614297241)))) (node (node (node (lf 1543626759) (lf 103916399665309) (lf 9298276040562678857908) (lf 15033172035)) (node (lf 12282175639) (lf 15906480331) (lf 3178821) (lf 138553901154406)) (node (lf 1026919682631073954) (lf 1558296054712647706) (lf 83572547584016) (lf 1026919682631073954)) (node (lf 97318524526737) (lf 66527500755017) (lf 14362632278) (lf 97318524526737))) (node (node (lf 10403045515) (lf 1859779) (lf 1693419988130136120) (lf 123159127523406)) (node (lf 12550643867) (lf 50033618231379) (lf 3391835) (lf 12550643867)) (node (lf 7046832169) (lf 68725718605909) (lf 138548129792016) (lf 7046832169)) (node (lf 1482805) (lf 130307900137643) (lf 1425475) (lf 1482805))) (node (node (lf 11745222795) (lf 118211393151111) (lf 3162371) (lf 133055269191766)) (node (lf 10478164998020038606860) (lf 16443449557) (lf 3457383) (lf 10478164998020038606860)) (node (lf 102815948431499) (lf 139103053717661) (lf 136349643374616) (lf 102815948431499)) (node (lf 100617327796375) (lf 139104127393965) (lf 1597622) (lf 100617327796375))) (node (node (lf 10403111059) (lf 50033081278475) (lf 3178789) (lf 133055940280416)) (node (lf 319523) (lf 48934106505241) (lf 3539315) (lf 319523)) (node (lf 12685025453) (lf 1908965) (lf 128653330300956) (lf 12685025453)) (node (lf 1116994424494424216) (lf 16443662547) (lf 14362820694) (lf 1116994424494424216))))) (node (node (node (node (lf 1138823) (lf 846779546229620890) (lf 2007157) (lf 15436562534)) (node (lf 14161436819) (lf 129207314800843) (lf 3522857) (lf 15704342629)) (node (lf 1400995) (lf 123709622509769) (lf 3449251) (lf 1400995)) (node (lf 97318524477583) (lf 1612345848116297798) (lf 1425443) (lf 97318524477583))) (node (node (lf 13355901063) (lf 1135011022027194524) (lf 1990887) (lf 15436636262)) (node (lf 14429905047) (lf 13893189830) (lf 3440975) (lf 136355548954736)) (node (lf 127005338443943) (lf 120410684874907) (lf 9664225296) (lf 127005338443943)) (node (lf 132503030800529) (lf 108807751488355205353373736) (lf 1876131) (lf 132503030800529))) (node (node (lf 13624500363) (lf 1745097) (lf 2072701) (lf 131955220676686)) (node (lf 12550627475) (lf 63227757748243) (lf 3318163) (lf 12550627475)) (node (lf 12416524455) (lf 68725987057693) (lf 12483493912) (lf 12416524455)) (node (lf 16443154611) (lf 1941613) (lf 15033811040) (lf 16443154611))) (node (node (lf 113811198697607) (lf 8486466154191170060422) (lf 3350935) (lf 15369715802)) (node (lf 1269903) (lf 1540279456911474758) (lf 3391851) (lf 1269903)) (node (lf 129205167022219) (lf 15101296856) (lf 12215091228) (lf 129205167022219)) (node (lf 1515577) (lf 132507057856689) (lf 1491045) (lf 1515577)))) (node (node (node (lf 1204363) (lf 102816283967642) (lf 68727329415221) (lf 16644522104)) (node (lf 46731190542357) (lf 8043708269824413548682) (lf 3277107) (lf 16242221170)) (node (lf 1482915) (lf 123709622493337) (lf 3219847) (lf 1482915)) (node (lf 96768768688270) (lf 15638257863) (lf 1523747) (lf 96768768688270))) (node (node (lf 13745036271623) (lf 581699) (lf 1892535) (lf 16107724912)) (node (lf 12416393367) (lf 5302231057) (lf 3359063) (lf 138555109113976)) (node (lf 127005338427527) (lf 990912328639266970) (lf 119856431841296) (lf 127005338427527)) (node (lf 102816619602099) (lf 136905372803241) (lf 15704809578) (lf 102816619602099))) (node (node (lf 918828892453707914) (lf 1026937276964864194) (lf 139104664527069) (lf 119861129461846)) (node (lf 14698373275) (lf 8929206034056162730178) (lf 3490145) (lf 14698373275)) (node (lf 12416524425) (lf 123709890977949) (lf 117657945423896) (lf 12416524425)) (node (lf 16443220149) (lf 139104396091627) (lf 15704899690) (lf 16443220149))) (node (node (lf 3288473613) (lf 14564270279) (lf 3547567) (lf 133055537627226)) (node (lf 1286289) (lf 14564384979) (lf 3539307) (lf 1286289)) (node (lf 8633913990596238000266) (lf 8634112179769926238370) (lf 113260167282716) (lf 8633913990596238000266)) (node (lf 136901614297269) (lf 16175136944) (lf 16107618416) (lf 136901614297269)))) (node (node (node (lf 1597587) (lf 8389107741) (lf 139104933028021) (lf 14362894422)) (node (lf 47830433718279) (lf 630859) (lf 3506497) (lf 131956831289446)) (node (lf 1482925) (lf 9150593986187843141784) (lf 3441021) (lf 1482925)) (node (lf 3288702993) (lf 1044962122311188646) (lf 1597603) (lf 3288702993))) (node (node (lf 1138699) (lf 1630403) (lf 66528306077785) (lf 16913031292)) (node (lf 1270030489893355530) (lf 7583948817) (lf 3490135) (lf 1270030489893355530)) (node (lf 1384489) (lf 53332555817037) (lf 131951059927056) (lf 1384489)) (node (lf 133603213631667) (lf 1630362445917470762) (lf 16912769148) (lf 133603213631667))) (node (node (lf 9731956871) (lf 47834057990151) (lf 139104597409980) (lf 126458199326806)) (node (lf 1286173) (lf 14832804051) (lf 3359079) (lf 1286173)) (node (lf 102816082665643) (lf 139103322218709) (lf 128653061865496) (lf 102816082665643)) (node (lf 101717107859607) (lf 139104127639725) (lf 16912859260) (lf 101717107859607))) (node (node (lf 792713258540826760) (lf 1663051) (lf 3244315) (lf 126458870415456)) (node (lf 1843345) (lf 1777753) (lf 3391859) (lf 1843345)) (node (lf 11879686315) (lf 860261) (lf 10469810204) (lf 11879686315)) (node (lf 136901614280857) (lf 1666395641519816754) (lf 1523779) (lf 136901614280857)))) (node (node (node (lf 11208302727) (lf 139100906021045) (lf 2040051) (lf 15033983072)) (node (lf 12282159251) (lf 15906611405) (lf 3195205) (lf 131957099724906)) (node (lf 1368103) (lf 1558296054712582170) (lf 10939924496) (lf 1368103)) (node (lf 132503030849709) (lf 66527500754985) (lf 14630469667) (lf 132503030849709))) (node (node (lf 11476787339) (lf 11953940565911115726914) (lf 1693419987324829752) (lf 13825253454)) (node (lf 14698127515) (lf 63227757764691) (lf 3440987) (lf 14698127515)) (node (lf 7046897705) (lf 51133398294557) (lf 85772107743256) (lf 7046897705)) (node (lf 3825639475) (lf 129758144512202) (lf 1597614) (lf 3825639475))) (node (node (lf 13892706443) (lf 127007486173319) (lf 3195139) (lf 136353804124246)) (node (lf 12684861595) (lf 14564368533) (lf 3506535) (lf 12684861595)) (node (lf 129205167038635) (lf 139103053652125) (lf 138548666662936) (lf 129205167038635)) (node (lf 12282388647) (lf 8855504637150434525356) (lf 13825917006) (lf 12282388647))) (node (node (lf 12013723795) (lf 58829174300683) (lf 3195173) (lf 136354475212896)) (node (lf 352291) (lf 66526426882073) (lf 3342709) (lf 352291)) (node (lf 15906250925) (lf 1941733) (lf 131951865233436) (lf 15906250925)) (node (lf 103916399648939) (lf 16443662515) (lf 14631256154) (lf 103916399648939))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x192a358c19b0a41 0x8d41c346b38566 0x146c26b46b5845e 0xaa235bc49309af) (w 0x11bc24c46b9807e 0x1266283850488df 0x1332185c30b049d 0x1af628286bb8a0e)) (q (w 0x140a35fc39b0871 0x131c24046c189ae 0x120611f810d0942 0xe34235c46b09b9) (w 0x1b0e143832889bb 0xaa2236c46d0a11 0x58c0c946c5807a 0x4240dc80188d8f))) (q (q (w 0x122e286848a8d93 0x115a365c0a701d5 0xfa2366c17902f6 0xf3c1df46cf879e) (w 0x144c28a84ca8da3 0x185c2ce80188da7 0x16e403485de8dab 0x163402e80188daf)) (q (w 0x133a36cc5b90bba 0x13cc25444cf89a2 0x12ae26884aa8953 0x132436dc51b0975) (w 0x186c2d080188dbb 0x1b7e36d85108b43 0x18de2db86370031 0x168e2d1861f0031)))) (q (q (q (w 0x16462fc85910031 0x187e1ad8357049d 0x171a182c3050615 0x62185c63d00d2) (w 0x8ec19445a78b4e 0x11b421e46e18472 0xdfc1c0845488db 0x1b9628384b28dc7)) (q (w 0x140c257c51b095d 0x17742c680188dcf 0x11b623684b68b1b 0x93a374c6e5094d) (w 0xbe42f9435386a6 0x1322375c5e50bc2 0x145428946ed895e 0x1bc603480ea8ddf))) (q (q (w 0x167632a859d0239 0x16de34985b70239 0x119e08684670905 0x3aa241c0810655) (w 0x1742e04655819e 0x31c2d0469380be 0x632379c0cf0196 0x17407546f582c6)) (q (w 0xf0a37cc0cb0def 0x146c25143c382c6 0x12f628a84bc8947 0x1bf618e86fb8962) (w 0x64a37fc23704cd 0xb0c3344701825a 0x85c2eb47038d32 0x16fc00c47058aca))))) (q (q (q (q (w 0x166c00c45898b12 0xdac33c459b8c26 0x4ce08281328e0f 0x1752384c27307dd) (w 0x198a385c5c305f2 0x15d62ba8681068a 0xaaa272c51b09c9 0x44c0fc468184be)) (q (w 0x141c27c41f983f6 0x13d628d84f483f7 0x82a27cc15107dd 0x8e4153451b836a) (w 0x140c21f470d846e 0x112c23485168e1f 0xdfc1f044698a0a 0x1c4601382aa8a0b))) (q (q (w 0x1c4e0e181c90415 0x82c107817902d9 0x1176286845c8e2b 0x1c5e086800508fa) (w 0x13da38cc40b0879 0x13d428144f78a2a 0x1c761e383e88e37 0x1c7e2f0842b0cb9)) (q (w 0x1c7c21884290be1 0x1c8614482a88e3f 0x3aa391c0290555 0x5ba241c0c90906) (w 0x1c8c0c9472582ee 0x64c39281908e47 0x41408381928e4f 0xcaa393c7270e53)))) (q (q (q (w 0x1024225472b819e 0x1cbe04980ea8e5b 0xaa2398c0690551 0xdec1b8473380ca) (w 0x1141e247358216 0xa1c39947378086 0x1cee14382a88e73 0x1cf601f80410789)) (q (w 0x10fa39fc2b90c8d 0xf3c1e047418736 0x1d160b1818e8e87 0x17823a3c3cf08a9) (w 0xaa23a4c4250846 0x107c1b8474b81ce 0x10bc1b8474d8842 0xd441a9474f8856))) (q (q (w 0x1d4616e841a86a7 0x63a3a9c4f309d5 0x63a3aac17b02fe 0x116c3abc17902fa) (w 0x5140c747558eaa 0x51401281348eb3 0x64a3adc18f0326 0x139a3aec7270086)) (q (w 0x101c22b44e78a2a 0xb64169475f878e 0x1d8e02d80f88ec3 0xfba3b2c3c70769) (w 0xb8422d4767832a 0x8e411d83308ed3 0x1db6204864c8ed7 0x1dbe03280690b11)))))) (q (q (q (q (q (w 0x16423b8c1950321 0x41c38a47738192 0xf242264715841e 0x1dde02280ea8eeb) (w 0x136a3bcc32701d5 0xd9419544db8a0e 0x1dee06480ea8a0f 0xfa41f6814d0765)) (q (w 0xc0c183824e8efb 0x1e06137824e8eff 0xbd238dc71b0879 0x4440fe47838efe) (w 0xa6c19187828f0b 0x1e0c073832a8f07 0x1e1e17f843c8f07 0x5940c947898812))) (q (q (w 0x1e3603482ac8f17 0x15062a585410031 0x11c623885110899 0x8fc002845d0939) (w 0x22c019802f08bb 0xbe05580ad011e 0xce22881cf0839 0xdba20ec2dd08a9)) (q (w 0x9bc131436f86f6 0x11461a6845884c7 0x1276198829b0655 0xdc6214842d06e1) (w 0x152e13c827d08b9 0xa423c7c18108a9 0x1e461958329008a 0x82a1f0c29f07c1)))) (q (q (q (w 0x11c425d4793819e 0xf241da44718636 0x1e561d483ee8977 0xb1616282bd08b9) (w 0x13ae27584f30981 0x9ec279c3bb0636 0x71c0e782088f2f 0x1d663ac81928f33)) (q (w 0xd8a362c0450d89 0x13ea3cdc31d0dba 0x1e7626183f509a2 0x14823cfc2b90a41) (w 0x1aec1b147a1856a 0xc041b144b38966 0x175c11285648d77 0xd8a3d1c3390676))) (q (q (w 0x144e28985150996 0x12da28ac05f01d5 0x10ac2dc44b789a2 0xa9c39982668f4b) (w 0x1e9e1cd838684cf 0x1ea626686e505d1 0x99a3d5c2770789 0x8fa141c24f0506)) (q (w 0x7ac2a144a18942 0xe3409d83a68f5b 0x134426143a7870e 0x134606983308987) (w 0xfa23d7c0cf0b75 0x8f439a43a98752 0xdbe085836e8e6b 0xb42098c1050261))))) (q (q (q (q (w 0xe0420d42d18476 0xdce08583728837 0x982134c23704d1 0x4240dd4261846e) (w 0x5a608381688377 0x5ba0b5c10702d5 0x41c0b6416f820e 0xa3e11c828e82db)) (q (w 0xb4a167c23b059d 0x41409a42d38476 0x99611b8264826b 0x5c220cc3810831) (w 0x8e41494171820e 0xf7e1bf83de8527 0xa52148c2390521 0xdf41d842958472))) (q (q (w 0xf8e1bf83e28763 0x1dba1d9c37d0765 0x8ec3b0476f80be 0x1d461c087508ec3) (w 0x1c923a6c10b0e99 0x42c3a74725820e 0x98e11b82628e9f 0xdc2019c2e10065)) (q (w 0xddc1d243718216 0x10461bc8410874b 0x482080c1010359 0x3fc0aa412181fa) (w 0x6b6081836c82ab 0x1d6a1b6c05d0f15 0x17c39047298e52 0x152e118854a8e43)))) (q (q (q (w 0x12162c2330589 0x117c002446588ca 0x1186230800488bf 0x432002c4630009) (w 0x11fc086446388fa 0x50e2438142821b 0x11ca11fc49f047d 0x126c23a44738936)) (q (w 0x11ee24d847a88eb 0x12220a1c49b0285 0x143c246447d8a1a 0x117e287845e88ff) (w 0x8fa086c50f0219 0x1404230423f8a1e 0x16278800488c3 0x1282232c4c708c9))) (q (q (w 0x41400c4487898e 0x43e0878018820b 0x62085c10b0031 0x41c00c40fb81f6) (w 0x4260848018820f 0x62244c5950031 0x16ac00c448d8b4a 0x127e2d980188937)) (q (w 0x62250c5b10031 0x16d400c44c78ac6 0x14062d7801889e3 0x47200cc51f0031) (w 0x4408e400b8016 0x5600a811c8023 0x6b208ec5970239 0x169a0d6c375046a))))))) (q (q (q (q (q (q (w 0xdec1b9450d8c46 0x143e11e874c86e7 0xca28fc23d0e9d 0x8f41b840338702) (w 0x42e11e810a86e3 0x122207dc59301f5 0x1884246422d845a 0x476311811c8703)) (q (w 0x127a244c6270935 0x18bc250448d8c62 0x127e2b684c68937 0x1402250c63509e1) (w 0x14a400c44c78c56 0x13c611c87828033 0xfba280c4bd0949 0x14140bf81110766))) (q (q (w 0x4400581088a53 0xe741cf84808ac7 0x15b637382e8873b 0x10fa140c28104cd) (w 0x1ba415245938932 0x165e37d83208b2b 0xfa41f7817f0a09 0x169e13b82a88b4b)) (q (w 0x16ae051809f0215 0x5b22d7c08105a1 0x2c2c445b1807e 0x3522d9c011002a) (w 0xaec19545b58012 0x1406280831a8c43 0x126407a87ad0875 0xccc382844b0a2e)))) (q (q (q (w 0x1e942e9840906b2 0x172c12783570bae 0x17342e8839b0b7e 0x145e36f831c86b3) (w 0x150c12a82ff05cd 0x9dc13380f50b82 0x16fc2e182c30636 0x1b7e2e687a50ba6)) (q (w 0x1b6c36f84310b71 0xf1c2248511095e 0xd242e283330efa 0x175c3d285d30812) (w 0x16fc2e5824f06ae 0x16e21acc5d506b2 0x16e21acc359085e 0x11c21acc359084a))) (q (q (w 0x137a36fc3c904f6 0x9541c3831b0986 0x1bfc15546e984f6 0xa4c3a6c041000e) (w 0x14823adc2670e9f 0xd641b3478381ee 0x28c04f85888f17 0x1ec616c84588f5b)) (q (w 0x10f23d9c0230209 0xd1410b846988d2 0x84411547b58812 0x142c22c87b788de) (w 0x1ed4358843f0bae 0x17340f580f70736 0x3c42b285b9085e 0xbdc18782dd0a86))))) (q (q (q (q (w 0x172c12785d10f16 0x174c2ea83590b7e 0x1ed42b2430f8f4a 0x150c17f81eb01e2) (w 0x13841d2450b81ea 0x1d4c25a410d821a 0xdac17383b5074b 0x1386161827b04aa)) (q (w 0x1734270875b0b81 0xf1c1e785cf085e 0x16e428585d708aa 0xc643d285d306b2) (w 0xc0c2e182dd05ee 0x16fc2e5824f0f16 0xcaa181c5d5061e 0x93c1b382d50f5e))) (q (q (w 0x17141ac85bf0b96 0x1ccc2c443038606 0x175a187c3270d8a 0xf2c24043278812) (w 0xc343c54359879a 0xc0c2df85cb049e 0xf2e20a84548607 0x106a1e6c1cf08b5)) (q (w 0x7ec25f41cf839e 0x142e3ce831a8903 0x73e22a81cf08b5 0x16ca358c29b077d) (w 0xd7c12745b38b96 0xb6c20e435d86ba 0xf24224435f839e 0x1e2e216877c883b)))) (q (q (q (w 0xfa23cec27b0b9d 0xa7414847a584e2 0xf4414283be8f73 0x1eee289844a850b) (w 0xcb220ec4090839 0x106a3dec0d3051a 0x88c0b641c7838e 0x11c14847bf841e)) (q (w 0x1ea63d483628f83 0x8343e1c1c50375 0x21416947c5841e 0x95417347c7865a) (w 0x1f2e148832c8f93 0x1e44169800f010a 0x1f3611185b28f23 0x33c19687c1041d))) (q (q (w 0x13fe23384fe8f83 0x116a3e3c7c70651 0x11623e7c3d70446 0x6ea3e8c417043e) (w 0x1f4e104820d0106 0x556231847d02a9 0xc0a23ec14b07dd 0xc7a3eac2470492)) (q (w 0x1f223ebc3630dba 0xf1c22b47d98586 0x1f7626784ec8fb7 0x1f323efc3db08ad) (w 0x9bc13347cd8392 0xa7422a47e1854e 0xd4c1e5824e8fc7 0x93c1ea81ce8797)))))) (q (q (q (q (q (w 0xcb4042830e87ab 0xb9a187c2870d86 0x1af41b146c3895e 0xa2e14582a88d7b) (w 0x16923f2c29d07d1 0xc423f3c24f075a 0x14a23f4c2450492 0x1f942d24529853a)) (q (w 0x14a6294877c8b4b 0xfb23f2c1b9041d 0x123c08047eb879e 0x1fb6164832a891f) (w 0x13ea3f7c2b90ba1 0xf640e747f1896e 0x51409847f38492 0x96e12d82aa8263))) (q (q (w 0xb9a3fac2c305d1 0x1bec17647f78586 0x187c1ea47f98636 0x1fee203845087ab) (w 0x13b23fec41308ad 0x21c16947ff8956 0x200e1a387ba9003 0xfd41fb82c10201)) (q (w 0x118c26a848b035a 0x11a20d6c35908ce 0xe840d642c18812 0x1afc10d82190746) (w 0x112c20e84490872 0x1bbc26484f50812 0x6b626684990996 0x177a10cc2fb0b85)))) (q (q (q (w 0x8942b3421b856a 0xd6619c833b0bea 0x17ba1d0c1610419 0xad42f243a3856e) (w 0x112615c85ee87ef 0x164233c2b50a45 0x1afe2dc84d58dae 0x83a402c1eb0be5)) (q (w 0x59c107480782c6 0xcec07785669013 0xbec2f0480b8a46 0x203604c80a10a8a) (w 0x159c407c0ef08cd 0xaec06783309023 0x12bc17385d91027 0x205e32a85d8902b))) (q (q (w 0x206610681c5041d 0x206e0b187290ca9 0x83c3ab81c50015 0x63c0c98145041a) (w 0x54008858c903b 0x61c098481f8bd2 0xcec3cd41318046 0x2086005881e830f)) (q (w 0xcba1c8c3910319 0xd1c2f185670182 0x58c10640c18672 0x18603082ac865f) (w 0x64a156c2d505a1 0x1bf2168c759026a 0xca237ec7f70586 0xcaa042c32d010a))))) (q (q (q (q (w 0xaaa411c2db05aa 0x9dc152482580d2 0x24c40b881500a2 0x128c17b825505d6) (w 0x9bc01386fe902b 0x177c36b8825102e 0xccc1b148178b72 0x132415d832b104f)) (q (w 0x33c17b881505ce 0x179240ac2550bb2 0x9dc15a832d06ca 0x14402c82a50a46) (w 0x7ac017482981d6 0x107c15780530be6 0xa942a285230ace 0x2c407b80f105a6))) (q (q (w 0xcac196808104ee 0x179c2c585db06ca 0x12e423a882305ee 0x12d425488290126) (w 0x20ae2dc85d9019e 0x1443f4881b0f81 0xb4c152841f0806 0xcac196808104ee)) (q (w 0x33c41482a31046 0x12bc25484c9104e 0xbdc2f28815096a 0xb941c185d90b72) (w 0xaec28347c184aa 0x9543e0882b05ce 0xb942ec80cf05ee 0x141e1c182e5102e)))) (q (q (q (w 0x3e414880e3065d 0xc14034805900ba 0xcac19880eb09e2 0xbbc17982f1093a) (w 0xfdc29142ef819e 0xa421fbc059060b 0xcb41228087100e 0x3d41b283150656)) (q (w 0x17403186d907ee 0x208c07580690dae 0x58c14843f7819e 0x204107849d0662) (w 0x17403186d900fe 0xb4a278c0cf00d2 0xc4c1b2832b0906 0x10841fb84f10162))) (q (q (w 0x178428385eb084e 0x1774067882305de 0xbbe2dc85d90bd2 0x207a1fbc2d50b5d) (w 0xe5c2fa8127043e 0x109c2f883730f6a 0x101c23641278bba 0x10cc12a840505d6)) (q (w 0x49c236c5eb06de 0x9bc2b388250bbe 0xc540f580f104e6 0xbdc2ee85f30626) (w 0x24c2f085e30bb2 0x2c42a282ef07ee 0x177a278c5b90eae 0xeec13b827b0e62)))))))) (q (q (q (q (q (q (q (w 0xdac17484b50ea6 0x10842f885eb0586 0x16e417b84f1083e 0x24c2f082ef0bc6) (w 0x1e5c2ef44f18bda 0xb0c1b5878d06b2 0x17c42f586ff0bca 0x178420f8421061a)) (q (w 0x1014219430d848e 0x15b421f450786de 0x49c2f883990586 0xaa41318507084e) (w 0xc5c0f580f10ace 0xb74149830d0be6 0x17b427882470492 0x83c3ab815302c6))) (q (q (w 0x24007807f0416 0x16e42ec82f70bba 0xfdc04985e10bc6 0xc36058854505de) (w 0xe64278c4af0e1d 0xdcc161839705d2 0x15b62ee84270be2 0x17bc0d981a30015)) (q (w 0x10fc108839b0416 0x12bc23785030456 0x16e42ec85e90972 0xe941dd45af832a) (w 0x17c42f5836b0fb2 0x9ec17b841f0842 0x9542d782ea8e1f 0x7ac2b685eb0866)))) (q (q (q (w 0x20942ef870f0be6 0x54c0ab81630bda 0x94013881d0322 0x2c42a2830d0152) (w 0x16e42ec82f70bd2 0x24c2f082ef0bc6 0x7ac2b6846c8153 0x20942ef870f0be6)) (q (w 0x54c10281630bda 0x9401385450326 0x32c03e858d0136 0x176417b85dd0152) (w 0x24c2f085e30b72 0x2a607482ef07ee 0xf1c1cc83eb0bdd 0xee421f819b0163))) (q (q (w 0x139c24c82110456 0x1294253820b08de 0x148c36480c7095a 0x18c36c8185054a) (w 0xbdc2ee805100b2 0x54c17785e304f6 0x7ac2dc85d902c2 0xabc02982c4861b)) (q (w 0x12bc29182a505ce 0x140c07b826b0946 0xb7421e8313062a 0x1634283801b080e) (w 0x3ac0638205055a 0x17742a281eb061a 0x2a417b85e70b16 0x16e42ec816104f6))))) (q (q (q (q (w 0x54c38784330be6 0x95417785e30bda 0xc12162c5e10bd6 0xb14182c0f301ea) (w 0xd8c36e831a858b 0x17942b3833b061b 0x10f2189c0f501da 0x12642fa83b90ebe)) (q (w 0x130425f87b50ea6 0x2f410183210ace 0x178c2ec82f70166 0x17d21fbc15305de) (w 0x7fc3da846d88b2 0xb5407880890ace 0xc5c16d82df05ba 0x98c1cb8273062a))) (q (q (w 0x3ac03186d90312 0xc4c2a281eb07ee 0x109c2f883730586 0x54c38785f3058a) (w 0x16e42ec82f70bba 0x177c13d80a90bc2 0x9ce2f682ef0bc6 0x54093814d0721)) (q (w 0x7ac3da85f50446 0x17c42f485f30866 0x9542ca87d8824f 0x179406082c0858b) (w 0x89407880e30bea 0x17cc09381eb0ace 0x151416285eb0842 0x6c410882c30626)))) (q (q (q (w 0x83c10685f1010e 0xa5413180c70fca 0x14402e80630db2 0x17842dc85d905ee) (w 0xbbc2f185df04f6 0x1f62060c2730bda 0xb9a093c2c30b2e 0x822131c3210df6)) (q (w 0x1d54005821f0366 0x17a419983450bea 0xe7c27f84108367 0x10f410b8213042a) (w 0x11ac24c822b0716 0x131426084bf08de 0x98c15e81b3063e 0x17c420f85f303d6))) (q (q (w 0x9541828545024e 0x159c2c6812f0bd6 0x31c0ca811f028a 0x64c05980cb017a) (w 0x9cc06080eb031e 0x179c2c585df04f6 0x178c2dc85d905ee 0x17b405485e105de)) (q (w 0xc5407a83108183 0x9ce20f840505ba 0x110c199834508d9 0x9cc2f884330dfa) (w 0xdbc0c982050406 0x944137825f0052 0x20942b382ad0b1a 0x2cc06580bd018e)))))) (q (q (q (q (q (w 0x1774060806901d6 0x178c2dc85d905ee 0x30605485e105de 0x1634137c0291049) (w 0x3ac0c980cb018e 0x49a139c16300d2 0x4bc2f587350f56 0x18c40e81930166)) (q (w 0xab61f881630bd2 0xaf606580c70b19 0x17ac39a87ab0589 0xa3a16ac3f105ee) (w 0xb761e283c1053a 0xae416fc0f50bc9 0x68c0f585ef0a8a 0x5f4237881f0456))) (q (q (w 0xfec0c684fd032a 0x17cc16e83690726 0x84429182d50842 0x17436c81ab0362) (w 0x83c106805100b2 0x177c15682bd01d6 0x178c17b82c304e6 0x58c05485e105de)) (q (w 0xab62ec85b90182 0xc7c1e382770785 0x17d426186ef089a 0x6cc10f84df09b2) (w 0x47c0a2800b071a 0x18c3a281930eae 0x2cc05e82bd0ace 0x1004104820f0422)))) (q (q (q (w 0x17ac0b185e906d2 0x1743bb41b3884e 0x6cc16ac3c505ba 0x58c2f185df04aa) (w 0xb420d9c4270bd6 0x109c0d980690e46 0x3040b182ad0be2 0x16e42ec85e10152)) (q (w 0x9cc16a40a985de 0xc1c3c540c182c6 0xe6c1e385e50bde 0x13241c483b506c6) (w 0x130436d846b0ea6 0x17cc17b85e9063e 0xb9438f836b0846 0x6a20d9c42d0bd6))) (q (q (w 0x1d543bf80f70fe6 0xd1419d85f50bca 0x177c13d81b30666 0x51408f88250ace) (w 0x63c0c980b3017a 0x108c2f185dd01d6 0xbcc06085ed05e2 0x51621485e906e2)) (q (w 0x66c11586b70711 0x15142f781eb0736 0x108c2f9830907de 0xdc406085ed06d6) (w 0x17ac172871f0bd2 0x84417980590a46 0x4c408f82bd041a 0x51403181350292))))) (q (q (q (q (w 0x10b42dc85d905de 0x13943b241318152 0x8ac113849306be 0x6340f5819502fa) (w 0xd9407881310a8a 0x84415a85e50612 0xaf4107820d0362 0x18c36c827b0a46)) (q (w 0x178c0a286d700b2 0x17b41b584230be6 0x17a41b882f30182 0x17642dc82ef0852) (w 0x10b42f582e50e3e 0xe6c2c941318152 0xf641dd85ef09d2 0x1ed4150827b0bea))) (q (q (w 0x159c02685df052a 0xd9407880f7104a 0xdac17885e305ee 0xdc417980c10bda) (w 0x17ac172871f05de 0x55c0b08153085a 0x1dfc2ec85b90262 0x15140f585e90bba)) (q (w 0x2a421185f30612 0xeec275831e809b 0x177c2b3827b0676 0x3ac41280b3017a) (w 0x54c02685e509aa 0x3042f6836b0262 0xbcc178871f0bd6 0x2a4172842d06e2)))) (q (q (q (w 0x17642dc82ef0bc6 0x17a4410404d8bd2 0xaac14d87808153 0x1d242f940c18552) (w 0x4d2098c30105f6 0x1b041c54145872a 0x5260f5839b087e 0x6ce10480cb02d9)) (q (w 0x9ce1fe82d90835 0xcaa01ac14f0069 0x67c1f6429586a6 0xab6050877a8543) (w 0xb560be81c5044d 0xb660c981dd041d 0x1cc2177c07f0211 0xbce0c982f1808e))) (q (q (w 0x64a17bc1610f89 0x1e32182c107020a 0xe32183c2370472 0x6041f1430984a2) (w 0xc4e1f6860a8623 0xc5e064808101d5 0xdbe051809f0da9 0xcb21c5c7bf0415)) (q (w 0xe4626882d305ae 0x91c1a887b10529 0xc0423442478ed6 0x19434042958812) (w 0xf0e1ee845a86a3 0x1bfa1eec36b076d 0x109433843e384e2 0x124025871687ef))))))) (q (q (q (q (q (q (w 0x2d404580da8093 0xff61d683e88097 0x10461e0829d0789 0x14aa221c2b70a49) (w 0x832226c2b90566 0xc4620883c10622 0x16e4234c42b0ba5 0x44005848c88db)) (q (w 0x41c0c644d18d1e 0x41408e80110016 0x164226ac0110016 0x136630280110016) (w 0x17ba26ac11d09a9 0xc4a27fc2b707da 0xc4e2fd8525056e 0x15b60b0805d031d))) (q (q (w 0x1eca2c9c2f90f35 0x16560c7818d007a 0x14922cbc2c30f35 0x1a062fd85af856a) (w 0x17d2360c01509b1 0x1b26199834508b6 0x106a26ac01509a9 0x116c170c45705c2)) (q (w 0x16560cf85948db3 0x1b7604c80c701d5 0x6440ac8063020d 0x10f20acc19f031a) (w 0x147c16e46fb8d7a 0x1c5e0e482088e1f 0x1c8e0a581470319 0x88c1eb82e10f9d)))) (q (q (q (w 0xf5e0ea820885c3 0x13022c9c2c30b25 0x1a414844dd89ba 0x106a3a4c331093a) (w 0xad42fd475f8ed2 0x1a43b2c5250c02 0x16ec07580f301ea 0x64c0ad87268ed3)) (q (w 0x1da60da876882b7 0x19d41f582b90d15 0x541be837f0a62 0x1d941078157030a) (w 0x83a298c0eb00d2 0x16ec2d9851b02f2 0x1da407980f50a62 0x1932298c1f103da))) (q (q (w 0x9543614765856a 0x1da61ed82a08d87 0x3aa3bbc2b50c01 0x1d5c106477b80c6) (w 0xad42d1477f82ae 0x1dbc2cd801901ea 0x3ac031805d00b2 0xad42e347818a62)) (q (w 0x1e2e07980f50a42 0x1e04298876f0b82 0x1e063d085c08a63 0x3aa298c53101d5) (w 0xb7c298878d8d7e 0x1c5a057c0af0a62 0xaec3cd42df8386 0x72c0fb85070dd6))))) (q (q (q (q (w 0x9740c8814b0152 0x177c155802904be 0x58c1028157056a 0x148c03185dd0166) (w 0x3d42f2833b01e6 0x2f42b382bd0b72 0x2bc2ec80cf0bc6 0x7dc16f85d883ef)) (q (w 0x52c0a3818a85bf 0x2a42ca84488a63 0x17940fb82df0a62 0x18c07980f50a46) (w 0x17642ee82bd018e 0x10620fbc0af0b72 0xad439f42df8ebe 0xce419d85848833))) (q (q (w 0x149415c86008a63 0x4ac0c945858c16 0x1a02375c1f70b2b 0x31c34047178196) (w 0x6415a859a8d03 0x168a340c7170d02 0x1c5e30080cb018e 0x182c39fc2b90a49)) (q (w 0x1a023d0c0c70ebf 0x1d7c0658305060e 0x67407a87170f42 0x2bc375818f033e) (w 0x11a2375c0af01ce 0x171421885c30586 0x1e8605781f70f5e 0x1e6c3d5c4310e15)))) (q (q (q (w 0x3d42e3833b0f42 0x16ec2e280bd0aca 0x2bc05986eb0f5e 0x52375c1f703ea) (w 0x164a3d8c0c70c0a 0x19d4333868f0676 0x10ac07a86910af2 0x1b6c19045798016)) (q (w 0x131c115827b0926 0x1a40ca859b05ba 0x64c26a82c30422 0x1bcc215848d0412) (w 0x1434084810b020a 0x2f4218859d0af2 0x1ec426c80cb019e 0x79c375811d0b66))) (q (q (w 0x7d40f680af0166 0x15e226ac1f703e2 0x41c26c80cf017a 0x2cc08e87b10b3a) (w 0x1c2c3cd44d98086 0x3d43d085c70676 0x159406785c50166 0x135426c8157017a)) (q (w 0x7dc0f681f503e2 0x3cc39f450d815e 0x1bae30586010af3 0x16ec095815901ea) (w 0x1364004800d0a1a 0x7dc0f681f503e2 0x56a006c4d5015e 0x7c426c85bb03b2)))))) (q (q (q (q (q (w 0x10c0fb81ed03ea 0xc4a0acc0af09aa 0x16ec0ac805900d2 0x7c426c817b02ee) (w 0x2bc0fb81ed03ea 0x55c2c4415989aa 0x13640068159018e 0x7dc0f881f503da)) (q (w 0x10c405784d50086 0xacc336400d83ee 0x3c43bb40af8c76 0x14843f785c682b3) (w 0x180419d856882b7 0x7b61e783ea83b3 0x18c02c805d0031 0x3421181f883e3))) (q (q (w 0x7de159853683eb 0xa420fcc7dd0775 0x1dea189c331093a 0x1d2415643eb814a) (w 0x1dac1f581070596 0xab60b18161019e 0x7d2165c4310579 0x33c10641f58862)) (q (w 0x135628082a487d7 0x17ba26cc2b50a5d 0xad429d450187de 0x15cc1a386728a1b) (w 0x1db432445318a62 0x14f420485388e7f 0x12ce25987f48e93 0xb723b6c29f07bd)))) (q (q (q (w 0x18c0c942dd82c6 0x1e8621385068eef 0x7de20c81f70a55 0x116220cc5310ae9) (w 0x72c298c4570eda 0x8401281908aeb 0x6fc03d81008edb 0xf3c1e68746837f)) (q (w 0x105c10f8456879b 0x1ece13d831e8f63 0x118a3dfc0c50655 0xb0c3fc44638916) (w 0x1c2e38585c68917 0x1f0630782ff0a8d 0x10c42ea82ff0b85 0x1f162dc8543084a))) (q (q (w 0x1f3e2f982ff0a89 0x1f762a082ff0941 0x18c051812b0055 0xbe417f85528fd3) (w 0x157417d867e8aa7 0xc042a745538aa6 0x334082454f8ca2 0x153c32f455d8192)) (q (w 0x10c436a454f8aa6 0x11c02081928aa7 0x64401f818c8fdf 0x1fd43f883fa902b) (w 0x31c2a947f18586 0xaa240bc6cb0196 0x83a40dc2450526 0x6d4075881d8312))))) (q (q (q (q (w 0x1374190481f813e 0x18aa26ec27b06d6 0xb0c12a84dd05ba 0x10ac09686310912) (w 0x1b541838613057a 0x31c16581050216 0x2cc06780cb0de6 0xbba082c0eb023e)) (q (w 0x42e105820d02c2 0x26604c809b0b19 0x143a04dc23d06e5 0xdec28f423d86f6) (w 0xdc61bd83708597 0xdba1b9c37f07c1 0xa40a2436f814e 0x26604e8098828b))) (q (q (w 0x158a1f0c09f1019 0x45c170450f802a 0x30616d80c085c3 0xa02123c24d048d) (w 0xddc1ce4281848a 0xdde370879085b7 0xefc1e08047051d 0xe7608e850e851f)) (q (w 0x1cd217bc00f05ed 0x71a1c9c3930802 0xc9414941c787fe 0x181436043ff808a) (w 0x143e1a680848803 0x1cba0c3c2c3030d 0x1c2da451f80a2 0x16d613d82c48ac7)))) (q (q (q (w 0x4ca2c9c3390b25 0x1bfa099c113085e 0xaa2360c8251036 0x27c08346e1808e) (w 0xe6c27882ea8dff 0x102440144f184aa 0xefc02381688e5f 0x19412d41698782)) (q (w 0x1f5e19d87d68f23 0x203604f80a30609 0x98a410c2870e4d 0x19c38848238586) (w 0x1a641cd86aa8e23 0x4ac05181e4904f 0x4400a84a09053 0x1982415c6910016))) (q (q (w 0xeea416c65d0812 0x1c741db482f84f6 0x47c1cc819302a6 0x11ac3a9838d070e) (w 0x1ce639c87268e3b 0xfb235ec6bd087d 0x164c31b483187b6 0xb0c1fa4593891a)) (q (w 0x1f1407a870a9067 0xf6c16f87de906b 0x14e415b864885bf 0x20de0d7839c8fbf) (w 0x20e635484090d49 0x17ca0aac17302a9 0x17820b9c5f10812 0xdac3d347cf8f9e))))))))) (q (q (q (q (q (q (q (q (w 0x1f8411b82a68f4f 0xa9e0c282a8846f 0x36c045808d0091 0x6940c7404981ba) (w 0x8740d782068117 0x36e0d68362811b 0x1fd206ec1170ae9 0x30c046421d85fe)) (q (w 0xd1428b872c811b 0xb0c37440c38586 0xd8c369872c8a2f 0x1b4e10f820a8aeb) (w 0x1ba604f80a30a81 0x41a3c7c78f08b1 0x145a3f0c0150016 0xdfc1f4451786d6))) (q (q (w 0x20f6008883b86fa 0x181c2ff85b50bf9 0x198a2dac6090c1a 0x168241fc63d04f6) (w 0x210624f85a30676 0x4400a800b0b45 0x2c24448438cea 0x1a163428011002a)) (q (w 0x22a268c01509a1 0x45c3c2484580b2 0x211e14683c48f0b 0x1bc2231c4630201) (w 0x3aa424c0930166 0xeac1f7484b8166 0x21361d683ee8757 0x115a427c3390895)))) (q (q (q (w 0xfea428c1cb0392 0xd7c1b3485386d6 0x1d463a8836686bf 0x89a42ac2d50419) (w 0x215e105820f02f2 0x64a0c0c181044d 0xce4259406780ce 0x55c0ce818e90b3)) (q (w 0x2016402854490b7 0x21760d081230321 0x47608e80110fc1 0x1ee2268c68f09a1) (w 0x1ee602383bd877a 0x17323f0c2e50e15 0x17142e085d30fb2 0x1aa419c866c90bf))) (q (q (w 0x14f419c852e90c3 0x4441b86d28a7b 0x118423b80b690c7 0x2c00a849a816f) (w 0x5f441844618022 0x101c108845688ef 0xafe15f845c9063 0x53422ec1770239)) (q (w 0x4400585a090cb 0x1a2c2304867802a 0x219e333886688c3 0xc062a383010c1d) (w 0x218629e82b910c1 0x19ba434c2fb0aa9 0x19cc2cf866d035a 0x6b630c86710ae6))))) (q (q (q (q (w 0x198432f882d0895 0x5a61e781688c33 0x1aa433688590d49 0x82c123880090d7) (w 0x31606283550f7e 0x91e21884250cbd 0x17f20ecc1d90bfd 0x16821aac54705f6)) (q (w 0x24c246836f0966 0xa6c1ff4801813e 0x1ba604e86e887ff 0x37240bc2e5102d) (w 0x90414040dd8392 0xa0608b82de8483 0x207a0aac0ff02a9 0x89406242df818e))) (q (q (w 0x6b633281ac818b 0x127c250872f0c6d 0x1041c8481f891a 0x1d2415a873e90db) (w 0x21ac32d473f8df6 0x6615c801890d7 0x1f2a37fc0a30dfd 0xc4c16982d70492)) (q (w 0x1b542cb848c85af 0x2cc1b086f31082 0x1bbc20e45978196 0x198c41f82c4883b) (w 0x3c436463d8c7a 0x10e41c283f48f97 0x1bf425f849903f6 0x1ca1c2c2c3063a)))) (q (q (q (w 0xdac3f840738ece 0x1d9e0d582068873 0x15a23e0c7c10bf9 0x122241fc5ff068a) (w 0x4cc0f2486f885e 0x9543344133838a 0x155a0e2c2eb0fea 0x1bd2438c65905fe)) (q (w 0x6d408448738246 0x1d2415c883890eb 0x18023a4c8610df6 0x123a41cc5fd05f2) (w 0xbfc2aa4005800a 0x1cbc2b2448f8cae 0x1cbe2e985d70b8e 0x1af630786bd0c01))) (q (q (w 0x167441582f91085 0x20e641c860e9087 0x47206dc34701b5 0x48c40a486182ae) (w 0x32c0778854902b 0x21de0f5854090ab 0x1cba0adc36102b5 0xd840ad80ef0e0a)) (q (w 0x81a397c3610a9e 0x64c0d481dd0442 0x1740b0856d0eb2 0x32c07580f90196) (w 0x153c3a4887700ba 0x1132110c72f06c2 0x6406783910512 0xa240fb444d8442)))))) (q (q (q (q (q (w 0x33c226849b0722 0x1cb42ad42218442 0x11360f582290abe 0x10fc41687f5104d) (w 0x1bbc24c844d087a 0x132c26681ad095e 0x3bc20c83630992 0xd842a780eb0126)) (q (w 0x1d2605e85968abf 0x3ac2af809310d5 0x157e1b0854f0e92 0x83c0ee88550315) (w 0x203402c80eb02c2 0x157c067876b01d6 0x886397822100b2 0x6d404f82df03c9))) (q (q (w 0x1bc402c81f685bf 0x88404f80c701d6 0x3bc2b441f78e5e 0x163c306858501b6) (w 0x184430586030bee 0x10ac0fb83610a9e 0x3cc0ad41f78862 0x36c076849e8443)) (q (w 0xe0407d822d0c6e 0x27416f86f9091a 0x126a06dc221001a 0x274116c2df0df2) (w 0x88406d855f801a 0x1be42a940db83ee 0xbe43d5809d05be 0x10ac0fb800d01b6)))) (q (q (q (w 0xbe421885fc81b7 0x15e62bc860a8443 0x144e19c8513109d 0x36e0fb80db0af1) (w 0xba406586210b89 0x7de04987ad043a 0x3ac3d780c70e91 0xccc40b85c303ee)) (q (w 0x133c2e086bb00b6 0x140c28482b3095e 0x150c0f5815b087e 0x56e2e6839b0ba6) (w 0x1eac0ad80f30f3d 0x88c431415b8856 0xcec25941f7841a 0x32c02e82d88b0b))) (q (q (w 0xc12310c1610df2 0x7c4159859b060e 0x16407c41f18572 0x82c07582250d77) (w 0x6d404f872f818e 0x7c61b0862103e2 0xb7c37c80f30031 0x660f8800d013a)) (q (w 0x27416f86f90da9 0xd8417c854f001a 0x640ad41f18862 0x2e40ec401981b6) (w 0x1bfc0b786f10e76 0x64c0ce8047020e 0x9440a4811f0322 0xacc2fd88250e62))))) (q (q (q (q (w 0x7ac3af86bd00b2 0xe6c2fc83610a8e 0x16ec1b086eb0c0e 0x15e418041498032) (w 0x62a00cc0190292 0x8940ee80f90342 0x174085820f03ee 0x126c00981610196)) (q (w 0x1cba0a4c68b013e 0x52437c849b036a 0x6430585d10abe 0x218a00cc0db06c2) (w 0x41a06dc1f702ba 0x526106820b036a 0x56e05e84310b2d 0x32c06380bd093d))) (q (q (w 0x32c063849a8343 0x5960b2884683ef 0xc060b181b5041d 0xe6e0848107041d) (w 0x1aca2afc2250291 0x642ea45798512 0x188621586aa8b2f 0x24c04e854f0b0a)) (q (w 0xd8421886f90cbe 0x20aa359c5970032 0x14ec02a875910b6 0x160c04681610572) (w 0x58400c86a70d66 0x15e41c845838b2e 0x83c0db800f0862 0x1a9c2c1867102c2)))) (q (q (q (w 0x14320dbc5970032 0x3ac286c64b00b2 0x6dc250809f0de2 0x6430785970032) (w 0x15e602e86ca836f 0x6da2c1c09f0de1 0x165e00c860f0196 0x642cb80c70941)) (q (w 0x6600c860f036e 0x6de06380cb0941 0x12bc12882eb0b85 0x153c1b184c90556) (w 0x17c0758093013a 0x1bb442f459786c2 0xd8438585c306c6 0x27407c45978b2e))) (q (q (w 0x1ace0b086f9108a 0x165c2e2833b0ac9 0x165e1b086b30856 0x12cc3f887a30ecd) (w 0x174c2e785c306d6 0x3b4049854f0b9a 0x17c15480eb008e 0x11c16c46b386c2)) (q (w 0xaa435982d981d6 0x64215859700be 0x1d640cf883c80bf 0x58402e856d011a) (w 0x165c077805f0f02 0x784075405f8032 0x59c39e86b3841e 0x10ac39a805f0d7b))))))) (q (q (q (q (q (q (w 0x2340cf886680bf 0x58402e856d0eb2 0x642cb805f0b8a 0xf1c1dc405f8862) (w 0x15b602386b8811b 0x4ca02ac0550115 0xb0c186408b8e26 0x9dc2e985c30f46)) (q (w 0x4ce11383cf077e 0x174c3d182950bad 0x157c076854303d6 0x5e40b6808b0266) (w 0x1eac0a4820f0422 0x5c0da809f0862 0x4ce39a80190b12 0x4ca14ac2c310a5))) (q (q (w 0x85c40f413380be 0x3416f8637093e 0x2004075805901f2 0x1cfa2cbc3610832) (w 0x1bc43778059089a 0xd8c40084cb01d6 0x160c3b2853c889b 0x113419c863701de)) (q (w 0x11360f8859701da 0x123436a87d90b35 0x3e400682df0912 0x3ac37884af00b2) (w 0xd841b188010992 0x3ac00686ba8997 0x132c420809f05be 0x1f6c27044cb86c2)))) (q (q (q (w 0x184c10581c70912 0x185c183862b0c62 0x157c1128243002e 0x4cc02f844d0996) (w 0x5e218813303e2 0x83c1e282390211 0x5c0e3c30102c6 0x10ac02f87350266)) (q (w 0x3ac02c84d8802f 0x17142c1809f0c76 0x5e00b805f0b42 0x18241e3815507b9) (w 0x65c3a383e90456 0x10341cc839f05b6 0x10f421f8525080e 0x1d4c28180ef0c22))) (q (q (w 0xcdc19c81eb08de 0x12bc199833503b2 0x1ea42a384b9096a 0xb0c049809d05d2) (w 0x1742fe883901d6 0x163c303860d0af2 0xd842dd86030bee 0x10ac00c8017006e)) (q (w 0x17e0d18814806f 0xa02099c0170b75 0x5560b4874302f2 0x144c114c2290df5) (w 0x183430884090672 0x17ec02885b48487 0x16442c1809f01d6 0x92c14e877c8503))))) (q (q (q (q (w 0xbe414042e9848a 0x5c01b81330bfa 0x17ec02882c48503 0x9dc2c1809f01d6) (w 0x164430683cf077e 0xbe439a82430c0e 0xdc09985fd0502 0xfb201bc019002e)) (q (w 0x1b8c00a81338346 0xda140c3cf079a 0x63201bc42b0862 0x17fa19ac1a30246) (w 0x5a200bc017006e 0xe4201bc74302f2 0xfac0a48047001e 0xe840a441698ed6))) (q (q (w 0xa1c0358316866f 0x71c1468390873f 0x7ac38d43a18602 0xaec2a183f5078b) (w 0x159419987bf01da 0xdac20488030f76 0x174c2e785d70b9a 0xe4402082d887bb)) (q (w 0x3a44064041801e 0x914125852885b3 0xb64378832d0522 0xb7a226c76b0082) (w 0x38c40f80f9001a 0xb640758059089a 0x5a410883dd0082 0x5c3b5801906c2)))) (q (q (q (w 0x3bc1cf858887bb 0x15943de832b065a 0x8443dd88030666 0x174c2eb81690812) (w 0x5c39a83dd0742 0x7c43d5839f8862 0x1d43f541f1873e 0x1bfc143865500d6)) (q (w 0xf3c3a183bf02ce 0xb423a80ac80eb 0x7ac0d380770972 0x9542a180f905d6) (w 0x3ac2e08093013a 0xe4443682890076 0xb62e18361001e 0xee1c581b50b11))) (q (q (w 0x172c06d80c50059 0x1d42e6803b0862 0x5c00c876b0e6a 0xe6a016c7ab03e2) (w 0x16407c800d05be 0x1dac02082d901d6 0xb419b82250862 0x5c1b0876b03e2)) (q (w 0x15d201dc5bb005b 0x151a03ac4090452 0xaec07683f5078a 0xccc1a3832b0ad2) (w 0x1824204836b00ea 0x316303860d0c22 0xa1c2fd80ef0b5d 0xccc1a3832d0ad2)))))) (q (q (q (q (q (w 0x314306861100ea 0x88203ac017005a 0x8aa03ac075005a 0x11bc0f587871062) (w 0x316266849909a6 0x69e37b86f10521 0x6540628547013a 0xdac1da83c707da)) (q (w 0x132427282770c12 0x1bfc0c280ea818b 0xf3c3a1828d07da 0xcc41998363018a) (w 0xbe43b5832b093a 0x78c3f78590818b 0xcb43f981a70102 0x132436185fa83e3))) (q (q (w 0xccc19183630e62 0x9ca114c2bb0c0e 0x8a40f88747079a 0x1cd4303860d018a) (w 0x1d421885fd05f2 0xb400b80190076 0xb606580178856 0x31c2d085930da9)) (q (w 0x5c01684310166 0xb412185fe805b 0x1dca016c02d0442 0xb4067803b819a) (w 0x56c00b402d802e 0x154a03ac017018e 0x1d417c80170196 0x5c0678017018e)))) (q (q (q (w 0x18426b830880eb 0xd8c340811f0992 0x76402a819306d6 0x16ec303860d0c12) (w 0x10c01e804506c2 0x1d400c801701aa 0xf405d8590807b 0x1d41108075002e)) (q (w 0x17fc0c38568807b 0x2e421885fd0c1a 0x5c01e82210166 0x21440f2403d80ea) (w 0xfb418f818310ce 0xd8c26481330db6 0x1f414082f90666 0x10c408385fd0106))) (q (q (w 0xefc15082770472 0xf3c3a181550e6e 0x1cd400b80b3007a 0xb603a8019005a) (w 0x1d4016803b002d 0xb62ea80178856 0xce435780db0c1d 0x188402f86910966)) (q (w 0x197c049809d0a9e 0x128401685790dee 0x5c338801906c2 0xb42c1850c807b) (w 0xf4021c09f01d6 0xb1c15f403d802e 0x15e4020860e808b 0x5c250802d0856))))) (q (q (q (q (w 0xf600b8043007a 0x6440c9814b10c1 0x10e0b0820e8083 0x15600780d30721) (w 0x1f1a030c0c90fd9 0x169203ac249053a 0x1ed203ec52906fa 0x78410740c583d6)) (q (w 0x36e1448054819b 0x1dd2099c3270ba5 0x107c3e94155842e 0x7661e7828e82b7) (w 0x12ea0f8c2b30c01 0x6940c8422184f6 0x8e60b081068453 0x64a121c6bb01d5))) (q (q (w 0x6d40ee81090042 0x2b403682a48043 0xfbc0a884d080db 0xa3606588088503) (w 0x2032150c76301d5 0xa320f1c1e305e6 0xb2c16e86f903c2 0xafe067832c851b)) (q (w 0x34606880810625 0xb1e1fd84810641 0x89a16cc6e70f0d 0xcdc1a682f3869e) (w 0x83a184c32d0e26 0xb540c541d583aa 0x87420482d88317 0xc9e12888248647)))) (q (q (q (w 0x5843ac877f0021 0x12c425e831a865b 0xfd40e084628663 0x21b4084434787f6) (w 0x5a40bc820f036a 0x1d843954169819e 0xfe21a7c34d08a2 0x1c642058491037e)) (q (w 0x6fe13e854b08ca 0x6d40a4808b10ad 0x8de11b836686fb 0x22616780910111) (w 0xaaa048c12b0209 0xc42167c25d01ce 0xc82188c3c107a6 0x51413a438b8586))) (q (q (w 0x5b20a2c135003e 0x5dc2b68293054e 0x5ac178816e854f 0xe461d7847c85e3) (w 0xfbc1ec83ad0eb5 0x1c343f583ed0f2a 0xebc1c884448737 0xe7e26187b28723)) (q (w 0x11c02a43a189da 0xb2c3d0405582da 0xd341bb43bf880a 0x49c028884a878b) (w 0x70c08e42c5858a 0x83410584450296 0x187c22983ad109a 0x1540b541c387b6)))))))) (q (q (q (q (q (q (q (w 0xedc275831c80ab 0xf4e1a9845882d7 0xf8c01385630de1 0x1ec401b81850556) (w 0x11dc1498743023a 0x115c3a6829b06ba 0x11041f3826708aa 0x8f441d83ad075e)) (q (w 0xbb201bc4230736 0xb442dc435d8586 0x1b5c1548293000e 0x1b3c1f483d9054e) (w 0x108c212839b006e 0x113c1c840378842 0xb4641d80150906 0x2c12784150721))) (q (q (w 0x1622005c83b04b6 0xa24168800b060a 0x1b5c21182410552 0x2e01b8421084a) (w 0xa26127835300c1 0xeb422287130bb1 0x20ec08780c90512 0x108c01b8241084a)) (q (w 0x43e00584170842 0x734013877905c5 0x93c1a983d30556 0x43c3c8873300ca) (w 0x90441d800b082e 0x108401b87210846 0x9e1fe83ca8017 0x90401383db0015)))) (q (q (q (w 0x20ec2108423006e 0x5341d8400b8e1a 0xde11183c2804f 0x43e10f879908ad) (w 0x4320a6c3ab0c3d 0x6cc105410d827a 0xb0c13d8320827b 0x17c42f185df0bda)) (q (w 0x99c14d874e8367 0x108c20f82d6839b 0xb5a120c009000e 0x99e00480070546) (w 0xa262f987410bd5 0x1ea41b183f303f1 0xccc15685e105f6 0x54c2f882770bca))) (q (q (w 0x17d4210817283f3 0x1db408886cd026a 0x101c392816f0e4e 0x24c04c854503f2) (w 0x17b419281a700d2 0x4d614d80470522 0x16c29183ed0891 0x5dc0dd807f01d6)) (q (w 0x5b438a811702f6 0xc942f2813502e2 0x11e14d80470522 0x12c42fa841d0bdd) (w 0xe3c17583530b4a 0x17742f4825104b2 0x17cc21385f10666 0x17b421685e10842))))) (q (q (q (q (w 0x24c04c87cf0556 0x1084216832501d6 0xa8c36b829b0522 0x16e202dc29b0522) (w 0xc9402d85d905ee 0x94177405b884e 0x163203fc6c7100e 0x10a405280a105ee)) (q (w 0xbdc2138728826b 0xcc395417182c2 0x109c20f83bf0d82 0x11c225403380d2) (w 0x2c3f385f50692 0xccc15185dd0bd2 0x17941f083628017 0x17bc0aa85f5069a))) (q (q (w 0x159c26785110016 0x30407184ed09ca 0x1cac13b83bb0666 0x1b04154836b093a) (w 0x8442f485eb0866 0xcc2f8820f02a6 0x42c177858d0102 0x5c403f85ed026a)) (q (w 0x177415e86f100d2 0x11e02d82a88017 0xc8c2f2861f0be9 0x11c2f1881b0b0a) (w 0x17742f480e30ace 0x8aa023c4210be6 0x64402dc46f032a 0x20943fa83950972)))) (q (q (q (w 0x2014023872b0bc6 0x17c400584210f9e 0x8442a280810066 0x1fc04c858d05de) (w 0x4d40b8810b0bc2 0x177415e86f10126 0x26c1cb400b80d2 0x1c443784033884e)) (q (w 0x1a40678820808f 0x1a436385d88133 0x9bc393409b84de 0x30604d8069000e) (w 0x17c42f7841f00f9 0xeec1dc836b0792 0xc7c2fa84c10ea6 0xa7413b845b0d92))) (q (q (w 0x80c15382a9039a 0x17ac033819102a6 0x159c12e825f0052 0x2f42f188251036) (w 0x26c2f680c1019e 0x177400380470166 0x2c2ec404780d2 0x36418d400b808e)) (q (w 0x11d425e80ab0366 0xb0c10e84b90962 0x17c42f987cf100a 0x17842a284270842) (w 0x178c2f685df04f6 0xbac20382d8808f 0x17cc3e788050a0e 0x1f62f085450bba)))))) (q (q (q (q (q (w 0xbb404dc3a5105d 0x107c2f882c306d6 0x17ac12a807d0183 0x17842f68153008e) (w 0x284040807f041e 0x3d4075809305de 0x17742f185d9057a 0x286007800b0bbe)) (q (w 0x3ac189807f0bb1 0x3c05080c9062e 0x1be2050c00b0bba 0x16342ec82bd02e2) (w 0x99c02340a18142 0x12e2023c5df084e 0x100c175820b0f6e 0x90418987cf100a))) (q (q (w 0x1784004800705ae 0x11d4254806c8193 0x201417584b9096a 0x9ec2f085450f9e) (w 0x95406485e30182 0x1fc2f680470bd6 0x24c00385df0bba 0x17643b681950bc2)) (q (w 0x94291819302a6 0x3ac07a80f7014a 0x394012c0a10016 0x6640a140478ace) (w 0x1241cc81e90062 0x13142f7847b07de 0xd1410b87b3056e 0x162c2ed85e70bea)))) (q (q (q (w 0xf1c36440318bda 0x1b6c27287b30772 0xccc024406d84f6 0x8ac40281e90fa2) (w 0x15142c585db0bce 0x101c16d843a8183 0x1f4422c85f3100a 0x176c199833f0686)) (q (w 0x17c2064c1bd0b16 0xee41b583c70ffa 0x104c21940d98776 0xccc17a87d108b2) (w 0xc843d9804d0576 0xc406c84ed0986 0x55c101827b0152 0x1d140c785ed02a6))) (q (q (w 0x512018c5eb0166 0x11641f3861f06ca 0x6a43cc821f021e 0x38e2ee85e90152) (w 0x39630f836504e9 0x1d5c3aa815b004e 0x17a40718117033e 0x122013c1830bba)) (q (w 0x11ec071c22b03d2 0x85c3d984c508de 0x17b401385f5068a 0x148c2c585db0bce) (w 0x1adc1154027832a 0x82412a8211071a 0xdc41c988050bc2 0x9c16e8369047a))))) (q (q (q (q (w 0x17ac01881950306 0x4bc092801f0052 0x6c00385df023e 0x178c2a285230166) (w 0x13b4064839e804f 0x9ec06080d9042a 0x1b428184790926 0xd1410b80e28053)) (q (w 0x9441cc80328063 0x1f3c2f08823087e 0x10b42f885f3100a 0xe8a019c4270842) (w 0x17ac014845d0346 0x140c01885f50066 0x9ec036849308f2 0x54c10181950bda))) (q (q (w 0x9c0c981910d8e 0x15142ec80cf0bc6 0x11c07b80f50a46 0x28400d80250166) (w 0x162c2ed85e70bd2 0x962b3800b0bbe 0x9c4280402781ce 0xbd40ca819b04ca)) (q (w 0x83c10880870456 0x1e5a014c42d041a 0xd9c17a83330576 0x13b425582a504a2) (w 0xdac2ef827b105e 0x1c7c21685eb0bda 0xab42f1816305ca 0x134074805102a6)))) (q (q (q (w 0xce012800b0bb2 0xadc22987a50bdd 0xccc132872d0bea 0x12541b382f50dde) (w 0x83c0148211010e 0x16340268033041a 0x1764074806300ba 0x9402c8523004e)) (q (w 0x20142f982e50e3e 0x177c21680f50846 0x141427f40298016 0x6141b3834d0696) (w 0xc4c043820f02ae 0x18c02e858d0bbe 0x16429180270bb2 0x10ca019c00b004a))) (q (q (w 0xdcc227814d0386 0x17a40ab818509fe 0xadc2f783670bba 0x8ac0cb810c808f) (w 0x1f3c402840d087e 0xfe42f584210be6 0x7ec10881ab04aa 0x83c26a846f0932)) (q (w 0x11c26284bf041a 0xadc1b383330636 0x178c161827b0562 0x162c2f385ed0066) (w 0x178407a80510bbe 0x16429185d90052 0xfc40058025004e 0x1bd402d84fc8067))))))) (q (q (q (q (q (w 0x8f41c983fb100a 0xc6416182dd06d2 0xe4c0c640478356 0xd3411382d50622) (w 0x21c02385e30656 0xcbc40382110362 0x178407a803302c6 0x163401385d90052)) (q (w 0x2c012805d00c6 0x11e16683128067 0xee421f82890161 0x129425384e70932) (w 0x11c2f1827b054a 0x58c0c282550bda 0x17cc3e7880502a6 0x109c20f87e50bd6))) (q (q (w 0x11e2f080510bbe 0x11c2f8804d0065 0x9c07a85d90052 0x9402e80630b1a) (w 0x2042012c0f10016 0xd642ec40278b0a 0x101c18d833308b2 0x1c643c385f50a96)) (q (w 0x151440280950f12 0x17cc161858b0bce 0xc3405a81be8053 0x3b42b3833b0f36) (w 0x95c21085f30052 0x1f643fb85eb04a6 0x12bc36d84f50932 0x176c2f384c9099a)))) (q (q (q (w 0x9e01382c30b16 0x9c1b182b51015 0x15140798466804f 0x2c2ef80270262) (w 0x86a013c0250bca 0xa601285e50016 0xbdc03f80d105ad 0x1642ec80cf0caa)) (q (w 0x9c2f180290a46 0xb941f8800b0bba 0x17bc4228522804f 0xeec15982b502a6) (w 0xdac3d984c10ea6 0xb7419d85ed04f6 0x17942ec80cf0bc6 0x10b42f58371004a))) (q (q (w 0x2cc003800b0bbe 0x9c2f080a501d6 0x942f2881100c6 0x1792014c00b0bbe) (w 0x4d43c64033901e 0x178401485d9057a 0x9e01285e5004e 0x3ac049808100f9)) (q (w 0x6e40b186bf0dba 0x107c2f280c70fca 0x17ac12a80250852 0x2c2ef85f1084e) (w 0x13a014c0270e3e 0xecc03b80ef048a 0xfbc2c68125003e 0x21140d281610322))))) (q (q (q (w 0xacc29185ef10b6 0x2c2ef86bf056a 0x107c21380250bca 0x176401480270be2) (w 0x11840e4822c8017 0x7da00fc12b0246 0x77c10740258256 0x7e00f8179004a)) (q (w 0x55c10381d10459 0x3aa012c01f0256 0x20dc10380278312 0x7c091868b004a) (w 0x118200fc12b03ee 0x7240c6872302fa 0x72421281fc804b 0x9600f80248053))) (q (q (w 0xa42023c27b0589 0xc241a682730fc6 0x89c023866d0626 0x18c00b867b01e2) (w 0x80c378864701d6 0x10bc17f8697004a 0x21cc0f9869f0d4e 0x196c01481110296)) (w 0x340e485590862 0x1be421586a50c5e 0x4b 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,19949194714727321077628934),(5,1491119),(6,1515673),(8,1026919682631073931),(10,1026919682631073939),(11,9150620989088540336225),(12,9150666050926625734753),(15,72542449083416268139315312),(16,480377259277109102104450097290),(18,594268347501874873295579562096),(19,788223954242453654),(22,9150620989091224797281),(23,3122240455364105195389349438561857214248787978),(24,29233199622594050368839034432271001131323530289158),(25,123157517410383),(26,900821640501395593),(27,1139531665762640045),(29,120409006760070),(30,9150620989089882620001),(32,68915671633582329186009230),(33,842270998598467723),(34,19109680895795185690677187267669344262),(35,371416772350995155627658633295),(36,3166841946425577600608726120151796729356886022),(37,85837127803408787347546131),(42,73148646149317538956542123),(47,1085468127255666827),(48,120960977641619),(51,932341341542989959),(57,82215848109282772222312456),(58,8929291605748087439565),(66,120960977551507),(68,329429556983314167756427346892381201023123),(69,467997858884264306003884032134),(70,1630433364417265706),(72,6899906538517656944782),(76,66196326490274405834514570),(77,12654948373607058366506),(84,100067639132328),(87,1080983771161567322),(91,19948530528354027813552134),(97,309521584070549423609386082330),(98,37783396492986990253547545),(102,842273747041992855),(109,8929210537655454359691),(110,1139542662825058485),(114,626467785988668796628127727752),(125,80273610948643),(128,168228769128466),(130,6899870505321450553478),(131,873792345753075846),(132,873796743799586950),(142,1026919682631098536),(144,161630893957126),(147,284757342233196325944452268058),(153,1135040158682259573),(158,8633923006042299809964),(164,58639839069354975732777094),(172,102265118122001),(178,1058470171944280203),(180,4908885406505600767512648023662726),(181,267427390867293050354706759706),(182,1053937981860438154),(183,1053944578930204810),(192,1135037410910306460),(195,34760196392146838866862106),(197,623978908149531051570102501518),(208,102814740168732),(214,58657297095320941465881648524662882392),(219,1116995522328051832),(226,846820508149126327687409426454),(227,581900129672843494267743715462),(231,9335169527061367455956),(234,842274847426166938),(236,76473450479738995181469900),(241,7637825845460523475086),(246,1139543212648366256),(248,123157785485391),(250,1761465),(251,1080966725309087856),(253,3449203),(268,963865984279191577),(272,109412398870107956041179215),(276,1085463728604979342),(283,8486515704783194153162),(284,7158178969948368552070),(287,14499591248083033849922),(289,8264929560728911937686),(291,12281905238),(301,113812943519879),(304,1035945575865450695),(305,27506309415048039130251290),(308,1035945575865442438),(320,73148904250593491996213362),(321,581901340111435754874072531138),(322,1085496717980950733),(325,129206508961931),(326,8670951612624504545455),(327,8707921672962785788108),(328,1053955576194228362),(329,1053962173263995018),(330,111829881547431942942285874),(336,8265073675916987793558),(351,120960977551547),(352,37783396492987540009615416),(355,34760233285631686878838810),(357,1859767),(359,118211392790663),(361,1089988771796639890),(363,599233709255209296722970951818),(365,2454431560583041301546289728946210),(366,71032730812578761746538634),(367,842274297670394003),(368,9335169527061300076717),(372,1117025214175748299),(376,1053956124741828779),(377,76170628665970734161887404),(384,8670811988390866796691),(385,123708749971630),(386,7158124910807975280774),(387,13893132463),(389,123154899664974),(390,3579082731499056414794),(391,1058466873409659054),(393,8634062630277010899082),(395,120410684416142),(403,13892968519),(406,68915671611061580860604555),(408,1544785255830536266),(410,1085468127255675049),(411,58639839069354977142194310),(419,7504776309786915115847247598993426),(423,626470808192510343312081117330),(424,15503843463),(426,963872585040011353),(430,12618090910408099020822),(431,9335169527061367496924),(438,129204361674891),(439,100615448510550),(443,599233709292125307270466224332),(446,343036863428467489912269571095365558550662),(448,80273610948709),(450,2454458798891384087102366346305562),(453,12765664862997775466522),(462,1026919683100868776),(464,13392818133256905547802),(467,7302553858654636807934968194465862),(468,136905372827879),(478,1067466375008968842),(482,5132048863433349210006662137102540),(486,1139543212648267957),(490,5132063721132041249219137427275970),(491,846779546699489450),(495,1080994218401956012),(501,120409141239978),(507,119859049332826),(511,128657693171867),(512,102266662387880),(520,129207784546474),(524,1135030266030686301),(525,1117027414004367540),(540,284758551601751309691830812694),(545,102264245985359),(552,1139544861244612796),(559,14499438098204019736582),(564,12282347634),(565,3481959),(566,1425522),(567,3547457),(568,37782916774058281973399612),(569,3547409),(570,3547417),(573,3547421),(575,3219763),(579,14942313105852063088706),(580,1035908187906162790),(581,34760011924705551143452694),(582,1089951383434608754),(583,8486466127797655748697),(588,3449209),(589,1080944184179867760),(591,702641815480746012),(592,1116972981198831736),(593,3383631),(596,3481935),(597,3514703),(599,3383639),(601,34760196396652087829258262),(603,3514711),(606,3416411),(609,3514715),(611,1053922586415644778),(615,3514721),(616,1089970077414260850),(618,27808651527896491276943374),(619,3383655),(621,3449191),(622,2332742054721546701969483549163546),(624,284758853980834210783664201807),(626,3383659),(627,3416427),(632,299615645461891783585207615510),(633,32342381650910976496189482),(635,3416435),(636,132503567728809),(645,35063091961364546388115530),(647,1139534415481356435),(650,113809789468811),(651,284758551638698843234070356047),(653,846779546565034131),(655,10334953487),(664,9335151511563211866284),(672,684627416971264024),(677,2028466290842674116885172300431366),(679,1117015867252736089),(686,986394982230483078),(687,626456299680560257235109888134),(689,981886983818403975),(708,95667310641286),(712,102264380407942),(714,824254950485901447),(717,927821796849270862),(718,963869287847886934),(720,981864992377716826),(721,1008886590141939808),(723,13892698187),(725,124806851911818),(728,1053937981860438159),(729,98967724851368),(731,1135006073687965820),(780,940910601334199779885021052988),(798,37222805957337297256416767353769615374),(810,120409073827982),(834,1035926881885814886),(841,9597706318),(856,1062978719844114637),(857,842273747041992846),(858,196819561537603),(862,8670987630975894372491),(866,13892804747),(867,1058448728514674830),(869,118209782169742),(872,1139543212648317130),(873,1139513522210095258),(874,963850593868234838),(876,9335169527061367193780),(877,3383643),(879,309519165923766794971811274812),(880,113810930253963),(881,16980418780),(882,3449175),(884,100615448510488),(887,3416445),(888,113811198787734),(889,102814740168794),(891,96217603424395),(892,102816082477195),(894,34760011924706101771681818),(895,873798944500670602),(896,1040432130981970062),(897,8929260079443331440723),(898,138550143320125),(899,8634085096041432768608),(900,132505715417264),(903,71032804599555056316268682),(905,102816753819802),(907,123155705282656),(908,13872496542212319518776),(910,1052321877630205010848246415430),(915,8633913992245169733770),(917,120960977617083),(918,14020088512500852293692),(920,13893189807),(921,13893189767),(922,16242229475),(924,542280305981138634089346187399),(928,13872496541113814548536),(933,13893189787),(936,9150688575524651630772),(937,3481963),(942,8633913992245169840270),(948,139104395583661),(951,13892731023),(952,96218408665137),(953,986390583378526342),(955,96218677297287),(957,96217603424391),(961,15100919824),(962,136351858401432),(963,13872496542762007986201),(964,113643639274792352479641625),(965,11678195791),(967,139104597278893),(969,120409141239986),(973,3579082731499056414746),(974,1053937976423866443),(977,6973711528656550731867),(979,108203325485551235583762502),(982,100616992120970),(985,12765628834750780792858),(986,37783396492986990253768733),(988,130305953980587),(992,1117010367815549017),(993,1089975025887764626),(994,11678187609),(996,12618036865563303231567),(997,73148092724462484783751307),(998,9334903784443359903912),(1002,15101239470),(1003,3579078226249221644314),(1004,103367400792108542938767439),(1006,74959009283906837427200087),(1007,1089984369185931377),(1008,1117015864567865431),(1012,891813343278465159),(1016,34760233285634986286137366),(1018,12618090910408166268950),(1019,12618090910408166268998),(1020,27808651550416138681237526),(1021,1139534415481241717),(1023,2974031),(1027,1058448728716075162),(1030,7158160955548516860042),(1033,120410080763987),(1036,102816485294234),(1037,8634058125027780444298),(1038,6899884020519520125071),(1041,34759975017706604842237978),(1042,13893157039),(1044,828762948696924295),(1047,13355924648408021327914),(1049,13651113095330339184727),(1050,136353804566617),(1052,1117015867253014617),(1055,981886983818158173),(1057,74961665921321318558793817),(1058,132502896590993),(1060,113811197747223),(1064,139104060121269),(1067,9298001285247925452954),(1068,37783175050993312446734358),(1070,824254950418817166),(1071,846824135369770964982606528599),(1074,1049464069583937707),(1076,8486186877131357364311),(1079,824239005419749478),(1080,8634040080387332194393),(1082,7158178974346951868550)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1871527,get4 s1871527 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1871527 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x6d40ff87770935 0x1be400f802503ca 0x9ec1b582c6804b 0x191c34b80b30d3e) (w 0x19c38080eb0d8e 0x6ac0da849b00c6 0xfac33682c30df2 0x1a94218865b004a)) (q (w 0x792014c01f0856 0x9400f802907ae 0x8143bd849a8053 0x1aa2026c6f9036a) (w 0x19b402087b501ba 0x33c17f80630afe 0x82c35381f7017a 0x79c00684250ab2))) (q (q (w 0xa40b1804d03ca 0x1a9434584310cb6 0x7e012801f0856 0x28c24d81f70085) (w 0x82012c01f013e 0x940ee819300ba 0x1bfa010c01f0c5e 0x7c317802102c2)) (q (w 0x1fdc1618330803f 0x960cf839c8043 0x198a014c7070ced 0x13633e86510fe2) (w 0xda027c25506b9 0x10e42e2403786b6 0x174c2e185cf0b9a 0x150c10c85c680b7)))) (q (q (q (w 0x19f4014804c80db 0x1b43d184b28053 0xf02026c5c30b8e 0x1c4c08e407782c6) (w 0x61c2b2407d828e 0x1fe2dd80b3017a 0x170c03f84250fc1 0x16ec06785c50862)) (q (w 0x1b843d6407f86c2 0x6d43b7808181d6 0x16ec03f820d0416 0xa82043c5c10ba6) (w 0xf2026c04d0126 0x19421780a1884a 0x132052c09d01d6 0xd842e980a50862))) (q (q (w 0xa82026c5bb044a 0x16ec21880db0f5a 0x194212802c814b 0x29404e842f01d6) (w 0x8941b0804d0b8a 0x1704043807f0b76 0x9dc411402d8ba6 0x53c01582a904a2)) (q (w 0x4a42ea81e505fe 0x88c10085b3084a 0xae05985bb043e 0xc0a026c25b0505) (w 0x16ec09e803704b6 0xccc13b8236806f 0x13ec261831d0642 0xdac01b81ab07f6))))) (q (q (q (q (w 0xb0c015804d0b9e 0x1dbc2c482cf0b86 0x32c06385c50f5a 0x150c2e980b3019e) (w 0x172c2df87d501ea 0xae2dd842f0b9a 0x175414582ff00b5 0x10943d685c3069e)) (q (w 0x1dbc07586cb0126 0x150c10581ab036a 0xac2dd842f01ea 0x7fc3b786b2806f) (w 0xc3a026c5bb036a 0x16c43d68089069a 0x83c04086930ede 0x894111804d0862))) (q (q (w 0x1f540158037043e 0x170401685c701ea 0xe12015c42b0b76 0x20d42e185d50266) (w 0xd142e68431084a 0x159421585d30bae 0x2cc06785c5017a 0x16241a885bb0b72)) (q (w 0xb62dd80cb018e 0xde2e3806d10b1 0x12c425e85a70635 0xd1416180930fea) (w 0xdc07885650f8a 0x16ec1f880db0b8a 0x29c2e180930bae 0x16e404f876f0f5a)))) (q (q (q (w 0x5a01bc5b908d2 0x171c21285d5085e 0x6d4045885701e2 0x3ac032876f0292) (w 0x16fc2dd80370a2a 0xdf43b740378b72 0x27428a80eb00ca 0xac016803701da)) (q (w 0x16ec2dc85c10b7e 0x12cc424879a8057 0xaa016c2fb0586 0x24436340378016) (w 0xd9c2128314809b 0x1ccc14983ff0492 0x33c063881b060a 0x1bc41838431009a))) (q (q (w 0x158a02dc06901ea 0x1bc4032c12b0e72 0x98a03fc06901e2 0x1f041618277064e) (w 0x10c421285fd0552 0x183403f87730bfe 0x1a407a805b0856 0x1bc436286f10166)) (q (w 0x1a418381e280b7 0x33202dc05b00ff 0xda040c0cb02c2 0xda02dc02b00b6) (w 0x5a043c02b00fe 0x1b14212860f00ca 0x1a437880ed085e 0xae41e7860a80cb)))))) (q (q (q (q (q (w 0xb419c861108b6 0x4ac393842b0c1a 0x38406f83050bfe 0x151c05d80b9017e) (w 0xc1c2fe806501f2 0x149430080690de2 0x814414402d8862 0x3e40958067001a)) (q (w 0x1be406380bd060a 0xdc04386f1005a 0x16c0158069060e 0x1f5c2188354805b) (w 0x157438b85690bfe 0x16e059812b020a 0x19638b84250031 0x13240d686db063d))) (q (q (w 0x134298841906c6 0x7f406a81cb0392 0x10ac21280990a9e 0x9dc02d80b31052) (w 0x2418380690de2 0xbc414380d480cf 0x19f42a78822810f 0x19c21286510cc6)) (q (w 0x21c067842b040a 0x19400481930166 0x1a4378827700b6 0x944032825d060e) (w 0x1cc4412842f0de2 0x3dc42e819d034a 0x1a436280ef01e6 0x16a032c07f0de2)))) (q (q (q (w 0x3bc03281910b4e 0x1fc37880f701e6 0xac1838069005a 0xf1c0b5402d806e) (w 0x193422c88510666 0xdac32582ff0f6a 0x190c212854d0396 0xb0c0f3800d0082)) (q (w 0x80c3248829085e 0x64c2158153040a 0x18ec182856f0256 0x2cc06780c7017a) (w 0x10c431c86410c26 0xdc2fd804d0c8a 0x16e075802d0056 0x7ec1158197068d))) (q (q (w 0xedc27784e908de 0x18ec161835f078e 0x79c31c85990c7e 0x10ac324836b0422) (w 0x14ac0a988070c8a 0x215c072813700b2 0x192c00b830b01e2 0x18c2188269084a)) (q (w 0x4740a8814f0c26 0x75428d81790e26 0xb7c21786430c82 0x31c0da80790056) (w 0x19601b802d0bf6 0xafc03083bd039d 0x3c442b80e500ca 0x5c0a8814f0616))))) (q (q (q (q (w 0x1c4c0bc864b023a 0x10ac28d842503aa 0x6d416f842f04d2 0x16c031859b018e) (w 0x17ec21886410c26 0x1be401b802b005a 0x16e01685fb0056 0x28c04f80810b35)) (q (w 0xdc01685fb00b6 0x1c241b3402b8056 0xbe41b1402d849e 0x16e05180ea806f) (w 0x19e067806580c6 0xaa03cc7cd0b75 0x1354015407f856a 0x1d614f80748103))) (q (q (w 0xaa043c2b70055 0x1374015408b89e2 0x296065832c8133 0x5a022c2330089) (w 0x34c3e54017886a 0x29602e80a4814f 0xfa2021c0d30085 0x10441e883ed10ca)) (q (w 0x151c0f5860e8163 0x2c605881d8816b 0x2e641787ff0549 0x2ee2b482170c21) (w 0x1e9a012c1a30049 0x10943a840bf84aa 0x1d2a060c78f022e 0x5ec111820d07fe)))) (q (q (q (w 0x109436c40c98182 0x88c08b80c901a3 0x34e21282e08193 0x45c06840c98192) (w 0x13842e240d18446 0x11b42e685cf0b86 0x6342e08431106a 0x5ec104842503be)) (q (w 0x88c06883c702fe 0x32406980c1069a 0x14ca060c42b085e 0xfa41d483990a2e) (w 0xf1c288872d0a76 0xb0c18d84710db6 0x14b413d842b0a72 0xb0c21585388193))) (q (q (w 0x14b406485370dbe 0x85c1a285230862 0xa5c14c83b48193 0x4fc09c838881a3) (w 0x18241b5860681a7 0xf3c35881d881ab 0x8440cd822a81b3 0x101c07b85310a66)) (q (w 0x142424b81eb0f0e 0xfbc1ef40db87ca 0x544124835706be 0x83c0fe8089030a) (w 0x1e143da869d0da6 0x3d42188435091e 0x79c0da80f10af6 0x10ac34c80eb05be))))))) (q (q (q (q (q (q (w 0x173406383010632 0x1a6a044c6070bd6 0x17ac04480df884a 0x7cc03a81ce8113) (w 0xb24342834d078a 0x1e4c18981c9044e 0xc04044866902d2 0x31c0da80eb0856)) (q (w 0xa8c313848905be 0x1be42f584310056 0x1d630385cd01e2 0x64c0a9808d07d1) (w 0x36c21f86970732 0x3d42aa848f03d6 0x126426087530986 0x3ac0598321097e))) (q (q (w 0x195c095842b0e06 0x19c334827b0862 0x18c02686950056 0x181c06085cd00ea) (w 0x2262f580df0bd6 0x85c01881990091 0x22434e4031868a 0x1314237847b0062)) (q (w 0x1a54059827b0642 0x13407586690e06 0x6c03180670856 0x14cc078857b00ea) (w 0x16a4312868301ee 0x155421886570056 0x17ac30385cd01ea 0x1a3441986528063)))) (q (q (q (w 0x1261bc83750cca 0x70403ac07b0009 0x27c051849e80f7 0x23607a853e8113) (w 0x1752060c8690ced 0x3162b28543018a 0x10bc06dc00b0b71 0xce078803281bf)) (q (w 0xdb436380630211 0x2da070c8070602 0x1e6c04a809704fa 0x25e16184b3061a) (w 0x174c07885c700da 0x16f406b802b0856 0x170c07685430b0e 0x2de07885c680db))) (q (q (w 0xac07781590a49 0x153c01e802881c7 0x6ac0ee842501c2 0x3b437b820f0126) (w 0x4c0b080f10856 0xa621880bd000e 0x28201ec2fb012d 0x38c05e80eb00c6)) (q (w 0x10942a7409781be 0x19e4328867d0c7a 0x14407882dd012e 0xa8c21580eb0e6a) (w 0x37c01484310056 0x38c05e80ed0632 0xce407885a2812f 0x131c246827b0916))))) (q (q (q (q (w 0xdbc16e842b04aa 0x24c04f80a30b56 0xa401582a3012e 0xa618c80df01c6) (w 0x1a62019c0330055 0x19dc19c803d0856 0x16a431286570056 0x3b42aa80f101be)) (q (w 0x35c01984310052 0x147c3fc402981be 0x66411540338102 0x324025834701a6) (w 0x11bc23d846b03f6 0x131426084bf108a 0x11c400f815302ea 0xd1436f84f30636))) (q (q (w 0xac13d836b042e 0x136c11083a6807b 0x129425384e309ce 0xbf417f82a5090e) (w 0xdac075804700a2 0xb0c019833d0682 0x12e015827b04aa 0x131c24682c30079)) (q (w 0x3ec1c082dd0856 0x12242d5836f0dd2 0x37c01582a30632 0x62a01ec0a3013e) (w 0x32c19b820f03ba 0x28c009805d02c2 0x4c01e80888027 0xc6a009c029088e)))) (q (q (q (w 0xb0c13d84fb0986 0x1b5424684c7052a 0xf60d581b50912 0x215c389802703c9) (w 0x1cd416e803d041e 0xac15183190856 0x109425040278862 0x1b54215848d0186)) (q (w 0x37c01380b3018e 0x4c22384310052 0x1a82013c217068a 0x1ecc18e86190586) (w 0x124c24a86db0dde 0x79c0c881950456 0x10c401581e5084a 0x18c026812b0856))) (q (q (w 0x8140c9403d8166 0x4ac10b8345007a 0x111c009802700c6 0x4c013806301d6) (w 0x12c0468418804f 0x15dc22383190066 0x9ec16182550ad6 0x160416e857d0056)) (q (w 0xa8c18c842b0e6a 0x15ec21885710df2 0x103c03a40338056 0xbb41fa83fb0072) (w 0x1b940fd82a5105e 0x130425f84a90ea6 0xb0c13d836b0642 0x10ac02685810afa)))))) (q (q (q (q (q (w 0x2cc0d0801b00c6 0x15ac2b882550066 0x1be4013857b0ac2 0x37c01584310026) (w 0x7c2009c00b0052 0x9e15b852501ee 0xaa019c0f70885 0x1094307403d804e)) (q (w 0x10ac30684090097 0x1f0203ac0130bb2 0x1f64300808181ea 0x183c2fe860d006e) (w 0x133c21284310856 0x112c2888519095e 0x37c303802b00ea 0x2ec18c883f0bb2))) (q (q (w 0x4e01484470026 0xaa014c4250ba9 0x1d600980378f16 0x16e421287c50189) (w 0x4c236801300ea 0x16e421885c280eb 0x4c19c80b68113 0x224172806d00ea)) (q (w 0x4e00985b900ea 0x3fc081882f0b59 0x6600c867e80db 0x1a603480590fbd) (w 0x17c402d8631066d 0x7ac17f808a80b7 0x1bfc03480ea80eb 0x18c42e980430be2)))) (q (q (q (w 0x4c337860d041e 0x1a402040898d5a 0x58409186ff03ca 0x1b4c08e85d30be2) (w 0x82c10781790112 0x1a630686310d1e 0x226031805d0919 0x27435580750ab5)) (q (w 0x22407584250126 0x6d432e842f0d32 0x18342e985f10862 0x2242ca406980d2) (w 0x32c2e985f1091a 0x1d63068083040a 0x374020408380d2 0x4ac41486ad009a))) (q (q (w 0x123404480130146 0x31c2e985f10cde 0x183434780cf0196 0x1a6041806907ca) (w 0x5e438981850501 0xb5c10782df062e 0x19bc3c980430626 0xac15186ad0026)) (q (w 0x1a435285f10862 0x10e30685d3100e 0x68c09184f903c9 0x29411186ff09a2) (w 0x10c369820b041e 0x1a942f886310d1e 0x10e2e9860d00d2 0xee4041c3330741))))) (q (q (q (q (w 0x214413d8459078e 0x1a840a982030396 0x1ab402681930082 0x4c406812b1052) (w 0x31c3378089091a 0x10c05980cf0196 0x18c434785d30be2 0x1d4021c60d0056)) (q (w 0x16c0ff818e80eb 0x6d40d78089004a 0x1d4021860d0d1e 0x174c2f880690d4a) (w 0x4ac0968016804b 0x16e1a6832a8087 0x1f0a034c42b0be5 0x834004806900ca))) (q (q (w 0x12840da85f280d3 0x2064052406980d2 0x1a6107869100d2 0x18c0db407582c6) (w 0x6203ac0750113 0x6642b83ef01e2 0x19c4255827b0549 0x1ee41db850f09da)) (q (w 0x90c072835f078e 0x5440a780190abe 0x61428d81c9023a 0x9a41b5825502a6) (w 0x1e14012869b00d2 0x197c006842b085e 0x6d421882df013e 0x17404484a10be6)))) (q (q (q (w 0x14401582a300c6 0x1d435186350d22 0x1a605382d68033 0x9203ac0130c21) (w 0xfc420d40258856 0x22e1f882d28113 0x73a046c3f10e69 0xfc41bb409787e2)) (q (w 0x2961f883d48143 0x29a05bc3f110bd 0xfc402a40a787e2 0x30e1f882d680ab) (w 0x1a2024c3f10091 0x5d416d406987e2 0x175c00985c4818b 0x1d603a85fe8193))) (q (q (w 0xac27d84b70fb1 0xb0c30380d507ea 0x35e203843c81a7 0x166a002c1c10009) (w 0x1bcc1c584c704f6 0x2a06ec0b3018e 0xd34371400b885e 0x38e21285e881c3)) (q (w 0x19c05082f3066d 0x9421885b300ee 0x18141518667019e 0x16dc01580130bd2) (w 0x46408a837b0236 0x188c1bf824d0496 0x8421b850a8143 0x145c161836b04f6)))))))) (q (q (q (q (q (q (q (w 0x1a142ce868904aa 0x942178431051e 0x46c01585e90546 0x92c08c811506f6) (w 0xccc071869106fe 0x28407086670dc6 0x199c42180468043 0x1a2400b80a300ce)) (q (w 0x1dc34286910b3a 0x9421784250862 0xac30280a90b66 0xdec08d80210cea) (w 0x861bf8119022a 0x840084015802a 0x19e01080a48023 0x10203bc0210e1d))) (q (q (w 0x8407240418042 0x1f6010807c8143 0xb2052c0210161 0x942ed40218042) (w 0xbe42128632805b 0xeec31440a98bb6 0x1d4c422815302c6 0xad425a862d0a4e)) (q (w 0x185405482e70566 0xac2fb85bd0862 0x8cc11a8231045e 0x2a607a861d0bb6) (w 0x1034242847f0201 0xfd41fd813b0242 0x11ac27b838d0d6a 0xbfc17384b50962)))) (q (q (q (w 0x10c430a80a90a92 0x411a822f0c4a 0x18cc2ed82330006 0x10942ed842f005a) (w 0x7c30540018bb6 0x7e02b80ea8007 0x1762001c0030ba1 0x102c062402d884a)) (q (w 0x34c2708387105e 0x9542c7860901aa 0x1f2425a875308d6 0x4303802b0586) (w 0x2a606c83cc80af 0x182406a80d100ad 0x1da420081bd0152 0x1d404685bb0546))) (q (q (w 0x1f6425a87530632 0xa02bc6070056 0xac2ec8057004e 0x12a013c5d90096) (w 0x149402c82290086 0x16ec2ec802b056a 0x2ec16040438c02 0x1fec05d404b8c22)) (q (w 0x15e115843d0422 0x12b4253846f0932 0xabc15880448153 0x116301858f0056) (w 0x2ec058c3330581 0x9dc36883290c22 0xaec0228053054a 0x15a022c5ff0056))))) (q (q (q (q (w 0x12e4257846f0a06 0x14c02282e680a7 0x65430780b50152 0x4ac0c8875d084a) (w 0x1764075803b0036 0x1c7201dc5bb0bfe 0x59425a860901aa 0xec049880d05d6)) (q (w 0x95404685f90bb2 0x3c42dd802b0c0e 0x10c07a80f70a4a 0xba4148403b8bfe) (w 0xccc1a6804a808b 0xa8c02280848097 0x18c02e85910056 0x65405440458b76))) (q (q (w 0x18413b8021054a 0x12c0228285010a 0x1644016860f016a 0xec028806300ba) (w 0x16ec02180f101ea 0x181c12a808d0bf2 0xaa010c5ff0056 0x9c01080030066)) (q (w 0x8400181f10bb2 0x9e2ec802b004e 0x20e2019c4310bb1 0x9c212803b8102) (w 0x9e2ec80330bfa 0x9e01380250bb1 0x9a019c2b70005 0x1762013c5d9085e)))) (q (q (q (w 0xf40014043885e 0x29403a403d8bb2 0x17f401d80210632 0x94218802d0596) (w 0x44c01582a30086 0xcd402f811102de 0x176401385bb007a 0x8405386548043)) (q (w 0xb632a8020804f 0x12d42e28753105d 0x54c0ae80550077 0xac04980cd05d6) (w 0x173c01080cb0b86 0x9c02385c4807b 0x9542e7836b007a 0x1f1435e802b0b86))) (q (q (w 0x32c00b85c701ea 0x17342188021000e 0x10942ea842f011a 0x16c0c04007804a) (w 0xa8c03b83eb0782 0x2c2013c0210056 0x114439585d70e0a 0x294019403d8042)) (q (w 0x9c0ff803d0192 0x1f5407880890116 0x1fc0f285c7035e 0x7c07585210046) (w 0xac21880210546 0x16243d6842f011a 0x150c0f587c5000e 0x7e01284250baa)))))) (q (q (q (q (q (w 0xccc28180d708b1 0x2dc37e8203095e 0x33c06485c500ee 0x1f140f5801f0166) (w 0x95401082a30a86 0x10bc2e684310b86 0x9421285d50056 0x195200fc037000e)) (q (w 0xac15180cf00d2 0x20d402340238042 0x7c2e780230b8a 0x9421280070f5a) (w 0x173421885c30056 0x3dc2e34007885e 0x3ac2ea806b002e 0x3c04f80c7084a))) (q (q (w 0xac15180070012 0x1682003c42f0042 0x1f742638023008e 0xac07380f5038e) (w 0x10c436a82cb004a 0x6400b85a30912 0xb7c37c842f084a 0x2600380630042)) (q (w 0x840c9820503c9 0x24400480eb000e 0x2600380210012 0x186c0e2836b0135) (w 0x12243ee80c3098e 0x54c0b0823906de 0xac1518807019a 0x1c16f8431085e)))) (q (q (q (w 0x27405180930042 0x240f08425004a 0x49c13d84c6801f 0xdbc24487dd051a) (w 0x2cc06580cf0de6 0x2740128425001e 0x1c16f80090146 0x8401582a3085e)) (q (w 0xe404a8004800f 0xbb414a83f5003a 0x1b940fd82a5105e 0x130425f84a90ea6) (w 0x374161827b06d6 0x1bcc07d8541098e 0x8406380cb0546 0x16000802b04aa))) (q (q (w 0xa941fa803900f5 0x9ec1b5882f052a 0x4161802b04aa 0x21c421286a28013) (w 0x3e003800d03ea 0x12a43a981fb0011 0xe2c07e84c1097e 0xac12a827b0132)) (q (w 0xd43f440098586 0x19e413580f704c2 0x49c0c3833f0a96 0x15f400780950dfa) (w 0x2434385ad0aae 0x95405e80b303ea 0x23416e80050036 0x8406780cb0706))))) (q (q (q (q (w 0x1c006802b0546 0x14d407b86788013 0x15f4007802f0676 0x9e413d827d0aae) (w 0x1b4190831d0092 0x11d43a984bd09ee 0x13c25c84b50962 0x7d40f382c30012)) (q (w 0x23416e80bd0166 0x8406780cb0706 0x1c006802b0546 0x34411f40098002) (w 0x23c1368121090a 0x2ac1c683870282 0x11d42358753015a 0xe0c0e284b9096a))) (q (q (w 0x41b5802b04aa 0x154417f83f6801f 0x840678007001a 0x4ac0318770803b) (w 0x2bc114852e803f 0x8e01582a3056a 0x126421f871905b5 0x19c41e383b709d2)) (q (w 0x64c212885102a6 0x85c10a86730082 0x7c157822b0426 0x8c33180f70a5e) (w 0x18c00381e70056 0xdac2cf80210256 0xeea00fc0010cd6 0x117c13f82a50072)))) (q (q (q (w 0xe1c09d8121090a 0x128c26b84e5071a 0x3c04a801f0926 0x1544335836b003a) (w 0x242cf86650ae6 0x23416e80050036 0x1c00681e70546 0x8405e80cf0196)) (q (w 0x401582550706 0x10940334005804a 0xbc04a854b04d6 0x1f5423a80f70a42) (w 0xcfc13e85c70972 0x49c0c387d90686 0xac12a81e70dfa 0x6c2c385c90b7e))) (q (q (w 0x4003800d0a86 0x150c17f80288003 0x1e72004c007001a 0x9400481270002) (w 0x162406485c50aca 0x32c059802b000a 0x8405e80c7019e 0x406f85cc8003)) (q (w 0x9ec3eb8676800b 0x1a54334857b0062 0x28c031804d085e 0x2f406780b30056) (w 0x32c43740098042 0x302007c021018e 0x28c004842f0062 0x1c0068005001e))))))) (q (q (q (q (q (w 0x20c41740018002 0x87c0e5815308b2 0x8401580410326 0x198432c865706d6) (w 0x4c026842f004a 0xdbc32780630256 0x31c00085c30daa 0x8405980cb019e)) (q (w 0x194000c00703ea 0x2600080ea800b 0x27c0e98239041d 0x185c00080210012) (w 0x1c0fa85c3000a 0x1bc03980028013 0x11cc115819b00e2 0x193c41784ef08de))) (q (q (w 0x14b402881e70056 0x146c108865900b2 0x7f40a881d502a6 0x1436a8713084a) (w 0x7d42e1800900ba 0x1c00680010042 0x1843dc8096801f 0x215c050800f0a1e)) (q (w 0x5440a7865101e2 0x75412381fd002e 0x1b5400684250e26 0xa8c134861710ea) (w 0x71c32c836b0056 0x234000800900ba 0x842e180050706 0x195c012800703ea)))) (q (q (q (w 0x2600381f5085e 0x1684007c27b0171 0x8ec1b582550626 0xa8c08384c70912) (w 0x54c00480010056 0x3e007802a8027 0xadc00dc3ef0005 0x3a00ec02b0a6a)) (q (w 0x2412a801d06d6 0x21c00d401d8056 0x1f2200dc01d0a5e 0x2fc17f84df096e) (w 0xc04385350a3a 0x6c18982bb07de 0x24006802b0546 0x109400c805900a2))) (q (q (w 0x84389801502a2 0x19da00ac0070002 0x6400b80150062 0x2c009809f084a) (w 0x140a98051030a 0x840b1816102ae 0x1c4c010400b804a 0x2c0208001000e)) (q (w 0xea005c0070042 0x9401680b706d6 0x1734004802b0546 0x2417f842f03b6) (w 0x1c006854302a6 0x2c01081670b9e 0x7cc0f780108027 0x840ae80130baa))))) (q (q (q (q (w 0x3aa008c00b000e 0x2c00080110f5a 0xc28187408023 0x32405b81ed095e) (w 0x1c0f3802b0546 0x171a009c5cd0012 0xac15980870f06 0x1f2413b8812802b)) (q (w 0x140c25184af054a 0xc0f685d70f12 0x5442ea8013002a 0x57c2d981f30296) (w 0x1c006854303ce 0x173412a8021004a 0x1712001c02b0012 0x5e4007851b00d2))) (q (q (w 0xa8c2e7816d06d6 0x1440a9800703ea 0x2c008803f004a 0x2412a80010042) (w 0x7cc2ea400f8056 0x57c00185b305fe 0x2401085cd001e 0x144003800d0a86)) (q (w 0x10bc389800b0022 0xe00080070042 0x752004c20f0041 0x400380210006) (w 0x1440e81048007 0x1c00181d703a2 0x82a002c0010042 0x51c000802100f2)))) (q (w 0x14003800303a2 0x1e4c0bc807c8017 0x14004800b0192 0x1c000800303a2) (w 0xdb0042 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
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
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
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
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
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
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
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
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h31 h32 h40 h55 h59 h61 h79 h80 h95 h96 h111 h123 h128
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u29 := (R u63 (R u32 (R u31 Z1557 31) 32) 63)
  have u27 := (R u63 (R u32 (R u31 Z1560 31) 32) 63)
  have u23 := (R u63 (R u32 (R u31 Z1562 31) 32) 63)
  have good : Claims4 f s1871527 := ⟨⟨⟨⟨⟨(R u1 Z11 1),Z1479,(R u123 Z2953 123),(R Z4056 u29 29)⟩,⟨(R u65 Z447 65),Z1880,Z3495,Z4140⟩,⟨(R u18 (R u1 Z838 1) 18),Z2242,Z3854,(R u18 (R u1 Z838 1) 18)⟩,⟨(R u82 Z1120 82),(R u98 (R u82 Z2587 82) 98),Z3958,(R u82 Z1120 82)⟩⟩,⟨⟨(R u65 Z125 65),Z1534,(R u127 (R u123 Z3049 123) 127),Z4089⟩,⟨(R u79 Z551 79),(R Z1955 u104 104),Z3639,Z4159⟩,⟨(R (R Z938 u23 23) u27 27),(R (R Z2302 u47 47) u61 61),(R Z3900 u23 23),(R (R Z938 u23 23) u27 27)⟩,⟨Z1214,Z2664,Z3998,Z1214⟩⟩,⟨⟨(R u65 Z233 65),(R u98 Z1731 98),(R u123 Z3099 123),Z4107⟩,⟨Z651,Z2074,Z3738,Z651⟩,⟨(R u18 Z986 18),Z2337,Z3921,(R u18 Z986 18)⟩,⟨(R u18 Z1297 18),(R (R Z2748 u119 119) u125 125),(R Z4022 u23 23),(R u18 Z1297 18)⟩⟩,⟨⟨Z342,Z1793,Z3321,Z4123⟩,⟨(R u80 Z701 80),(R u98 Z2160 98),Z3794,(R u80 Z701 80)⟩,⟨Z1063,Z2435,Z3941,Z1063⟩,⟨(R u123 Z1383 123),Z2804,(R Z4039 u27 27),(R u123 Z1383 123)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z1495 u95 95) u125 125),Z2966,(R Z4060 u29 29)⟩,⟨Z455,Z1893,Z3517,Z4144⟩,⟨(R u82 (R u65 Z864 65) 82),Z2256,Z3863,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1167,(R (R Z2616 u55 55) u59 59),(R Z3982 u23 23),Z1167⟩⟩,⟨⟨(R u65 Z130 65),(R u32 (R u31 Z1607 31) 32),(R u127 (R u123 Z3056 123) 127),Z4093⟩,⟨Z562,(R (R (R Z2008 u104 104) u111 111) u119 119),Z3684,Z4164⟩,⟨Z951,(R (R Z2323 u111 111) u125 125),Z3905,Z951⟩,⟨(R Z1234 u96 96),Z2678,Z4005,(R Z1234 u96 96)⟩⟩,⟨⟨Z249,(R u98 Z1739 98),(R (R Z3198 u61 61) u64 64),Z4111⟩,⟨(R u79 Z657 79),Z2097,Z3758,(R u79 Z657 79)⟩,⟨(R u82 Z1000 82),Z2356,Z3926,(R u82 Z1000 82)⟩,⟨(R u82 Z1325 82),Z2755,(R Z4026 u23 23),(R u82 Z1325 82)⟩⟩,⟨⟨(R u79 Z346 79),Z1798,Z3333,Z4127⟩,⟨(R u80 (R u79 Z755 79) 80),(R (R Z2193 u47 47) u59 59),Z3805,(R u80 (R u79 Z755 79) 80)⟩,⟨Z1070,Z2488,(R Z3945 u29 29),Z1070⟩,⟨(R u32 Z1411 32),(R (R (R Z2906 u104 104) u119 119) u128 128),(R Z4043 u27 27),(R u32 Z1411 32)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1500,Z2990,(R Z4064 u29 29)⟩,⟨(R Z511 u66 66),Z1901,Z3560,Z4150⟩,⟨(R u82 Z906 82),Z2270,Z3873,(R u82 Z906 82)⟩,⟨(R (R Z1180 u95 95) u119 119),(R u123 Z2629 123),(R Z3986 u29 29),(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨Z158,(R u34 (R u1 Z1666 1) 34),(R u127 (R u123 Z3063 123) 127),Z4098⟩,⟨(R u80 Z598 80),(R u40 Z2018 40),Z3718,(R u80 Z598 80)⟩,⟨Z964,(R (R Z2328 u111 111) u125 125),Z3911,Z964⟩,⟨Z1267,Z2695,Z4010,Z1267⟩⟩,⟨⟨Z300,Z1746,Z3222,Z4115⟩,⟨Z663,Z2112,Z3763,Z663⟩,⟨(R u82 Z1011 82),Z2361,Z3930,(R u82 Z1011 82)⟩,⟨Z1369,Z2782,(R Z4030 u23 23),Z1369⟩⟩,⟨⟨(R u40 Z372 40),(R u98 Z1828 98),Z3341,Z4131⟩,⟨(R u80 (R u79 Z807 79) 80),(R u123 Z2204 123),Z3823,(R u80 (R u79 Z807 79) 80)⟩,⟨Z1075,Z2538,Z3950,Z1075⟩,⟨Z1428,Z2912,(R Z4047 u27 27),Z1428⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1519,Z3013,Z4083⟩,⟨(R u79 Z539 79),(R u40 (R u34 Z1917 34) 40),Z3619,Z4155⟩,⟨(R u82 Z912 82),Z2276,Z3878,(R u82 Z912 82)⟩,⟨(R u32 Z1199 32),Z2647,Z3993,(R u32 Z1199 32)⟩⟩,⟨⟨(R u1 Z206 1),(R u98 (R u65 Z1692 65) 98),(R (R Z3092 u59 59) u64 64),Z4103⟩,⟨(R u79 Z645 79),(R u40 Z2031 40),Z3724,(R u79 Z645 79)⟩,⟨(R u18 Z972 18),Z2332,Z3915,(R u18 Z972 18)⟩,⟨Z1280,(R (R Z2724 u55 55) u61 61),(R (R Z4017 u23 23) u27 27),Z1280⟩⟩,⟨⟨(R u79 Z334 79),Z1778,(R (R Z3226 u125 125) u128 128),Z4119⟩,⟨Z678,(R u98 Z2151 98),Z3786,Z678⟩,⟨Z1052,Z2368,Z3936,Z1052⟩,⟨(R u123 Z1376 123),Z2793,(R (R Z4034 u27 27) u29 29),(R u123 Z1376 123)⟩⟩,⟨⟨Z406,Z1854,Z3451,Z4136⟩,⟨(R (R u80 Z829 80) u96 96),Z2229,Z3837,(R (R u80 Z829 80) u96 96)⟩,⟨(R u82 Z1107 82),(R u34 (R u18 Z2561 18) 34),Z3954,(R u82 Z1107 82)⟩,⟨(R Z1443 u96 96),(R (R Z2935 u59 59) u61 61),(R Z4052 u29 29),(R Z1443 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z1481,(R u123 Z2954 123),(R Z4057 u29 29)⟩,⟨(R u65 Z449 65),Z1881,Z3496,Z4141⟩,⟨(R u18 (R u1 Z840 1) 18),Z2250,Z3858,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1156,Z2594,Z3959,Z1156⟩⟩,⟨⟨(R u65 Z126 65),Z1535,(R u127 (R u123 Z3050 123) 127),Z4090⟩,⟨(R u79 Z555 79),Z1958,Z3680,Z4160⟩,⟨Z948,Z2307,(R Z3901 u27 27),Z948⟩,⟨Z1215,Z2665,Z4000,Z1215⟩⟩,⟨⟨(R u65 Z237 65),(R u98 Z1732 98),(R u123 Z3100 123),Z4108⟩,⟨Z652,Z2076,Z3739,Z652⟩,⟨Z995,Z2338,(R Z3922 u23 23),Z995⟩,⟨(R u82 Z1316 82),(R (R Z2750 u119 119) u125 125),(R Z4023 u23 23),(R u82 Z1316 82)⟩⟩,⟨⟨(R u79 Z343 79),Z1794,Z3323,Z4124⟩,⟨(R u80 Z713 80),Z2166,Z3799,(R u80 Z713 80)⟩,⟨Z1064,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3942,Z1064⟩,⟨(R u123 Z1387 123),Z2805,(R Z4040 u27 27),(R u123 Z1387 123)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z1496 u95 95) u125 125),Z2968,(R Z4061 u29 29)⟩,⟨Z460,Z1894,Z3553,Z4146⟩,⟨(R u82 (R u65 Z866 65) 82),Z2258,Z3864,(R u82 (R u65 Z866 65) 82)⟩,⟨(R Z1176 u95 95),(R (R Z2619 u55 55) u59 59),(R Z3983 u27 27),(R Z1176 u95 95)⟩⟩,⟨⟨Z139,(R (R u32 (R Z1632 u16 16) 32) u64 64),(R u127 (R u123 Z3057 123) 127),Z4094⟩,⟨(R Z588 u16 16),(R (R (R Z2009 u104 104) u111 111) u119 119),Z3686,Z4165⟩,⟨Z960,(R (R Z2325 u111 111) u125 125),Z3906,Z960⟩,⟨Z1235,Z2679,Z4006,Z1235⟩⟩,⟨⟨Z261,(R u98 Z1740 98),(R (R Z3200 u61 61) u64 64),Z4112⟩,⟨(R u79 Z658 79),Z2103,Z3759,(R u79 Z658 79)⟩,⟨(R u82 Z1007 82),Z2357,Z3927,(R u82 Z1007 82)⟩,⟨(R u82 Z1329 82),Z2767,(R Z4027 u23 23),(R u82 Z1329 82)⟩⟩,⟨⟨Z349,Z1799,Z3335,Z4128⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R (R Z2195 u47 47) u59 59),Z3806,(R (R (R u79 Z776 79) u95 95) u111 111)⟩,⟨Z1071,Z2499,Z3947,Z1071⟩,⟨(R u32 Z1413 32),(R (R Z2907 u119 119) u128 128),(R Z4044 u27 27),(R u32 Z1413 32)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u32 Z1512 32),Z2998,Z4080⟩,⟨Z512,Z1903,Z3614,Z4152⟩,⟨(R u82 Z907 82),Z2272,Z3874,(R u82 Z907 82)⟩,⟨(R (R Z1181 u95 95) u119 119),(R u123 Z2635 123),Z3990,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z159,(R u34 (R u1 Z1668 1) 34),(R u123 Z3068 123),Z4099⟩,⟨Z618,(R u40 Z2019 40),Z3719,Z618⟩,⟨Z966,Z2329,Z3912,Z966⟩,⟨Z1268,Z2697,Z4012,Z1268⟩⟩,⟨⟨Z304,Z1751,Z3223,Z4116⟩,⟨Z664,Z2114,Z3764,Z664⟩,⟨Z1023,Z2363,Z3931,Z1023⟩,⟨Z1370,Z2783,(R Z4031 u23 23),Z1370⟩⟩,⟨⟨(R Z374 u16 16),(R u98 Z1839 98),Z3399,Z4132⟩,⟨(R u80 (R u79 Z808 79) 80),(R u123 Z2206 123),Z3830,(R u80 (R u79 Z808 79) 80)⟩,⟨(R u18 Z1081 18),Z2539,Z3951,(R u18 Z1081 18)⟩,⟨Z1429,Z2920,(R Z4048 u27 27),Z1429⟩⟩⟩,⟨⟨⟨Z88,Z1520,Z3015,Z4084⟩,⟨(R u79 Z543 79),(R u98 Z1936 98),Z3620,Z4156⟩,⟨(R u82 Z914 82),(R (R Z2297 u47 47) u61 61),Z3881,(R u82 Z914 82)⟩,⟨(R u32 Z1202 32),Z2652,Z3994,(R u32 Z1202 32)⟩⟩,⟨⟨(R u65 Z227 65),(R u98 (R u65 Z1694 65) 98),(R (R Z3093 u59 59) u64 64),Z4104⟩,⟨(R u79 Z646 79),Z2064,Z3733,(R u79 Z646 79)⟩,⟨(R u18 Z974 18),Z2333,Z3916,(R u18 Z974 18)⟩,⟨Z1285,(R (R Z2726 u55 55) u61 61),(R (R Z4018 u23 23) u29 29),Z1285⟩⟩,⟨⟨(R u79 Z335 79),Z1779,(R (R Z3227 u125 125) u128 128),Z4120⟩,⟨(R Z694 u16 16),(R u98 Z2154 98),Z3787,(R Z694 u16 16)⟩,⟨Z1053,Z2369,Z3937,Z1053⟩,⟨(R u123 Z1377 123),Z2794,(R Z4036 u27 27),(R u123 Z1377 123)⟩⟩,⟨⟨(R u1 Z420 1),Z1866,Z3458,Z4137⟩,⟨Z830,Z2230,Z3840,Z830⟩,⟨(R u82 Z1109 82),(R u98 (R u82 Z2577 82) 98),Z3955,(R u82 Z1109 82)⟩,⟨(R Z1445 u96 96),(R (R Z2938 u59 59) u61 61),(R Z4053 u29 29),(R Z1445 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1490,(R Z2963 u125 125),(R Z4058 u29 29)⟩,⟨(R u65 Z450 65),Z1886,Z3500,Z4142⟩,⟨(R u82 (R u65 Z859 65) 82),Z2253,Z3860,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1158,Z2597,Z3960,Z1158⟩⟩,⟨⟨(R u65 Z128 65),Z1536,(R u127 (R u123 Z3051 123) 127),Z4091⟩,⟨(R u79 Z556 79),(R (R Z1984 u47 47) u55 55),Z3682,Z4162⟩,⟨Z949,Z2311,(R Z3902 u29 29),Z949⟩,⟨Z1218,Z2670,Z4003,Z1218⟩⟩,⟨⟨(R u65 Z238 65),(R u98 Z1735 98),(R Z3123 u128 128),Z4109⟩,⟨Z654,Z2077,Z3741,Z654⟩,⟨(R u82 Z997 82),Z2339,(R Z3923 u27 27),(R u82 Z997 82)⟩,⟨(R u82 Z1319 82),(R (R Z2752 u119 119) u125 125),(R Z4024 u23 23),(R u82 Z1319 82)⟩⟩,⟨⟨(R u79 Z344 79),Z1795,Z3325,Z4125⟩,⟨(R u80 (R u79 Z751 79) 80),Z2170,Z3801,(R u80 (R u79 Z751 79) 80)⟩,⟨Z1065,(R u80 Z2474 80),(R Z3943 u23 23),Z1065⟩,⟨(R Z1388 u95 95),Z2859,(R Z4041 u27 27),(R Z1388 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z1497 u95 95) u125 125),Z2969,(R Z4062 u29 29)⟩,⟨Z471,Z1898,Z3555,Z4147⟩,⟨(R u18 (R Z900 u2 2) 18),Z2261,Z3866,(R u18 (R Z900 u2 2) 18)⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R Z2620 u55 55) u59 59),(R Z3984 u27 27),(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z141,Z1659,(R u127 (R u123 Z3061 123) 127),Z4095⟩,⟨(R Z590 u16 16),(R (R Z2010 u111 111) u119 119),Z3688,Z4166⟩,⟨Z961,(R (R Z2326 u111 111) u125 125),Z3907,Z961⟩,⟨(R (R Z1256 u27 27) u29 29),Z2690,Z4007,(R (R Z1256 u27 27) u29 29)⟩⟩,⟨⟨(R Z294 u66 66),(R u98 Z1742 98),(R (R Z3201 u61 61) u64 64),Z4113⟩,⟨(R u79 Z659 79),Z2109,Z3760,(R u79 Z659 79)⟩,⟨(R u82 Z1009 82),Z2358,Z3928,(R u82 Z1009 82)⟩,⟨(R u82 Z1331 82),Z2768,(R Z4028 u23 23),(R u82 Z1331 82)⟩⟩,⟨⟨(R u40 Z360 40),(R u34 Z1815 34),Z3337,Z4129⟩,⟨(R u80 (R u79 Z804 79) 80),(R (R Z2196 u47 47) u59 59),Z3808,(R u80 (R u79 Z804 79) 80)⟩,⟨Z1072,Z2511,Z3948,Z1072⟩,⟨Z1423,(R (R (R Z2909 u104 104) u119 119) u128 128),(R Z4045 u27 27),Z1423⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u32 Z1514 32),Z3003,Z4081⟩,⟨Z516,Z1904,Z3615,Z4153⟩,⟨(R u82 Z909 82),Z2273,Z3875,(R u82 Z909 82)⟩,⟨Z1182,(R u123 Z2640 123),Z3991,Z1182⟩⟩,⟨⟨(R Z193 u66 66),(R u34 (R u1 Z1669 1) 34),Z3071,Z4100⟩,⟨Z625,(R u40 Z2020 40),Z3721,Z625⟩,⟨Z967,Z2330,Z3913,Z967⟩,⟨Z1273,(R (R Z2721 u55 55) u61 61),Z4014,Z1273⟩⟩,⟨⟨Z329,Z1763,(R (R Z3224 u125 125) u128 128),Z4117⟩,⟨Z669,(R u98 Z2145 98),Z3774,Z669⟩,⟨(R (R Z1044 u23 23) u29 29),Z2365,Z3934,(R (R Z1044 u23 23) u29 29)⟩,⟨(R u123 Z1371 123),Z2787,(R Z4032 u23 23),(R u123 Z1371 123)⟩⟩,⟨⟨(R u80 Z387 80),(R Z1850 u104 104),Z3439,Z4134⟩,⟨(R u80 (R u79 Z810 79) 80),(R Z2218 u111 111),Z3833,(R u80 (R u79 Z810 79) 80)⟩,⟨(R u18 Z1083 18),(R u34 (R u18 Z2551 18) 34),Z3952,(R u18 Z1083 18)⟩,⟨Z1430,(R (R Z2933 u59 59) u61 61),(R Z4049 u27 27),Z1430⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1532,Z3017,Z4085⟩,⟨(R u79 Z544 79),(R u98 Z1937 98),Z3632,Z4157⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R Z2299 u47 47) u61 61),Z3895,(R u82 (R Z916 u66 66) 82)⟩,⟨Z1211,Z2655,Z3996,Z1211⟩⟩,⟨⟨(R u65 Z231 65),(R u98 (R u65 Z1695 65) 98),(R (R Z3094 u59 59) u64 64),Z4105⟩,⟨(R u79 Z647 79),Z2065,Z3735,(R u79 Z647 79)⟩,⟨(R u18 Z983 18),Z2335,Z3917,(R u18 Z983 18)⟩,⟨Z1288,Z2736,(R Z4020 u23 23),Z1288⟩⟩,⟨⟨(R u79 Z340 79),Z1790,Z3317,Z4121⟩,⟨(R Z695 u16 16),(R u98 Z2157 98),Z3789,(R Z695 u16 16)⟩,⟨Z1057,Z2374,Z3938,Z1057⟩,⟨Z1381,Z2799,(R Z4037 u27 27),Z1381⟩⟩,⟨⟨(R u65 Z443 65),Z1867,Z3488,Z4138⟩,⟨(R u18 (R u1 Z833 1) 18),Z2232,Z3841,(R u18 (R u1 Z833 1) 18)⟩,⟨(R u82 Z1113 82),(R u98 (R u82 Z2583 82) 98),Z3956,(R u82 Z1113 82)⟩,⟨(R Z1446 u96 96),(R u123 Z2941 123),(R Z4054 u29 29),(R Z1446 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z1494 u95 95),Z2965,(R Z4059 u29 29)⟩,⟨(R u65 Z452 65),Z1892,Z3515,Z4143⟩,⟨(R u82 (R u65 Z862 65) 82),Z2254,Z3861,(R u82 (R u65 Z862 65) 82)⟩,⟨Z1161,(R (R Z2615 u55 55) u59 59),(R Z3981 u23 23),Z1161⟩⟩,⟨⟨(R u65 Z129 65),(R Z1552 u96 96),(R u127 (R u123 Z3055 123) 127),Z4092⟩,⟨(R u79 Z557 79),(R (R (R Z2005 u104 104) u111 111) u119 119),Z3683,Z4163⟩,⟨Z950,Z2320,Z3904,Z950⟩,⟨Z1227,Z2673,Z4004,Z1227⟩⟩,⟨⟨(R u65 Z239 65),(R u98 Z1736 98),Z3177,Z4110⟩,⟨(R u79 Z656 79),Z2080,Z3756,(R u79 Z656 79)⟩,⟨(R u82 Z998 82),Z2345,(R Z3924 u29 29),(R u82 Z998 82)⟩,⟨(R u82 Z1323 82),Z2753,(R Z4025 u23 23),(R u82 Z1323 82)⟩⟩,⟨⟨Z345,Z1796,Z3328,Z4126⟩,⟨(R u80 (R u79 Z752 79) 80),(R (R Z2191 u47 47) u59 59),Z3803,(R u80 (R u79 Z752 79) 80)⟩,⟨Z1069,(R (R (R Z2482 u104 104) u111 111) u128 128),(R Z3944 u27 27),Z1069⟩,⟨Z1394,Z2898,(R Z4042 u27 27),Z1394⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z1499 u95 95) u125 125),Z2972,(R Z4063 u29 29)⟩,⟨Z472,Z1900,Z3559,Z4148⟩,⟨(R u82 Z903 82),Z2262,Z3868,(R u82 Z903 82)⟩,⟨(R (R Z1179 u95 95) u119 119),(R u123 Z2628 123),(R Z3985 u29 29),(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨Z146,(R u34 (R u1 Z1663 1) 34),(R u127 (R u123 Z3062 123) 127),Z4096⟩,⟨(R u80 Z597 80),(R u40 Z2015 40),Z3716,Z4167⟩,⟨Z962,(R Z2327 u125 125),Z3908,Z962⟩,⟨Z1262,Z2691,Z4008,Z1262⟩⟩,⟨⟨(R Z298 u66 66),(R u98 (R Z1745 u66 66) 98),Z3220,Z4114⟩,⟨(R u79 Z660 79),Z2111,Z3762,(R u79 Z660 79)⟩,⟨(R u82 Z1010 82),Z2359,Z3929,(R u82 Z1010 82)⟩,⟨(R u82 Z1332 82),Z2781,(R Z4029 u23 23),(R u82 Z1332 82)⟩⟩,⟨⟨(R u40 Z369 40),(R u98 Z1827 98),Z3339,Z4130⟩,⟨(R u80 (R u79 Z805 79) 80),(R u123 Z2199 123),Z3809,(R u80 (R u79 Z805 79) 80)⟩,⟨Z1074,Z2537,Z3949,Z1074⟩,⟨Z1424,(R (R (R Z2910 u104 104) u119 119) u128 128),(R Z4046 u27 27),Z1424⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u32 Z1516 32),Z3004,Z4082⟩,⟨Z521,(R u40 (R u34 Z1906 34) 40),Z3618,Z4154⟩,⟨(R u82 Z910 82),Z2274,Z3876,(R u82 Z910 82)⟩,⟨(R u32 Z1196 32),(R Z2643 u119 119),Z3992,(R u32 Z1196 32)⟩⟩,⟨⟨Z194,(R u98 (R u65 Z1689 65) 98),Z3085,Z4102⟩,⟨(R (R Z639 u15 15) u29 29),(R u40 Z2021 40),Z3722,(R (R Z639 u15 15) u29 29)⟩,⟨Z970,Z2331,Z3914,Z970⟩,⟨Z1274,(R (R Z2722 u55 55) u61 61),Z4016,Z1274⟩⟩,⟨⟨(R u79 Z331 79),Z1764,(R (R Z3225 u125 125) u128 128),Z4118⟩,⟨Z671,(R u98 Z2148 98),Z3784,Z671⟩,⟨Z1051,Z2367,Z3935,Z1051⟩,⟨Z1375,Z2788,(R Z4033 u23 23),Z1375⟩⟩,⟨⟨(R Z402 u104 104),Z1852,Z3445,Z4135⟩,⟨(R u80 (R u79 Z812 79) 80),Z2223,Z3835,(R u80 (R u79 Z812 79) 80)⟩,⟨(R u82 Z1103 82),(R u34 (R u18 Z2557 18) 34),Z3953,(R u82 Z1103 82)⟩,⟨Z1436,(R (R Z2934 u59 59) u61 61),(R Z4051 u29 29),Z1436⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1533,(R u127 (R u123 Z3045 123) 127),Z4086⟩,⟨(R u79 Z550 79),(R u98 Z1948 98),Z3633,Z4158⟩,⟨Z917,(R (R Z2300 u47 47) u61 61),Z3899,Z917⟩,⟨Z1212,Z2656,Z3997,Z1212⟩⟩,⟨⟨(R u65 Z232 65),(R u34 (R Z1729 u2 2) 34),(R (R Z3096 u59 59) u64 64),Z4106⟩,⟨(R u79 Z648 79),Z2067,Z3737,(R u79 Z648 79)⟩,⟨(R u18 Z985 18),Z2336,Z3918,(R u18 Z985 18)⟩,⟨(R u18 Z1290 18),(R (R Z2747 u119 119) u125 125),(R Z4021 u23 23),(R u18 Z1290 18)⟩⟩,⟨⟨(R u79 Z341 79),Z1791,Z3319,Z4122⟩,⟨(R u80 Z700 80),(R u98 Z2158 98),Z3791,(R u80 Z700 80)⟩,⟨Z1058,Z2375,Z3939,Z1058⟩,⟨(R u123 Z1382 123),Z2802,(R Z4038 u27 27),(R u123 Z1382 123)⟩⟩,⟨⟨(R u65 Z446 65),Z1868,Z3489,Z4139⟩,⟨(R u18 (R u1 Z836 1) 18),Z2233,Z3849,(R u18 (R u1 Z836 1) 18)⟩,⟨(R u82 Z1115 82),(R u98 (R u82 Z2586 82) 98),Z3957,(R u82 Z1115 82)⟩,⟨Z1478,(R u123 Z2942 123),(R Z4055 u29 29),Z1478⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
