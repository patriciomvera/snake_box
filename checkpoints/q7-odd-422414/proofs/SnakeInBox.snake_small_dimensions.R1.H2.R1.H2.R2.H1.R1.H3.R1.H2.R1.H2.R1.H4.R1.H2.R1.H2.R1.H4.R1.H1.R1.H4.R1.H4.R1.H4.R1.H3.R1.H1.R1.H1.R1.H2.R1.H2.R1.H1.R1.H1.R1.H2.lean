import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s2404126 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 15704342563) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 3288702993) (lf 8855378520966094717072) (lf 16443613373)) (node (node (lf 113811198697607) (lf 123159932829786) (lf 113811198697607) (lf 113811198697607)) (lf 12282388647) (lf 136903761928345) (lf 3506487)) (node (lf 50029859659787) (lf 581699) (lf 1612345848116068390) (lf 3424615)) (node (lf 10846928731713944436742) (lf 129207314768011) (lf 62129722695761) (lf 136349106503696))) (node (node (node (lf 9597689991) (lf 15436464230) (lf 9597689991) (lf 9597689991)) (lf 63225610018867) (lf 133605361344659) (lf 3187075)) (node (node (lf 5570224147) (lf 16241279077) (lf 5570224147) (lf 5570224147)) (lf 136901614280857) (lf 14698561690) (lf 3195205)) (node (lf 12684861595) (lf 47834057990151) (lf 66527500754985) (lf 3244397)) (node (lf 7046832169) (lf 1062963875027697804) (lf 1990771) (lf 136349643374616))) (node (node (node (lf 5033287691) (lf 136351656640566) (lf 5033287691) (lf 5033287691)) (lf 8929061901273753084066) (lf 16443416725) (lf 3375385)) (node (lf 47830433718291) (lf 12685107355) (lf 6376087639) (lf 3490127)) (node (lf 15100797085) (lf 5973352521) (lf 1117024664621220008) (lf 3309941)) (node (lf 129204361732267) (lf 114363102445710) (lf 133605831098546) (lf 10603487262))) (node (node (node (lf 918828892453707914) (lf 119860592590926) (lf 918828892453707914) (lf 918828892453707914)) (lf 16443154611) (lf 66526426882133) (lf 3326245)) (node (lf 10330428896601853558792) (lf 12685058205) (lf 106993846205060452603936802) (lf 3440987)) (node (lf 1368227) (lf 58829979623499) (lf 62129722712141) (lf 3539327)) (node (lf 15906218155) (lf 132505178595533) (lf 2039929) (lf 1425443)))) (node (node (node (node (lf 1204363) (lf 16241279011) (lf 1204363) (lf 1204363)) (lf 7583703057) (lf 63227757764691) (lf 1933500)) (node (node (lf 1187857) (lf 131956025983066) (lf 1187857) (lf 1187857)) (lf 3825655849) (lf 1117012018828214424) (lf 3440955)) (node (lf 120407194837147) (lf 630857) (lf 127008828350631) (lf 3178857)) (node (lf 127005875364007) (lf 1679437) (lf 13577380161132188991568) (lf 11678187544))) (node (node (node (lf 13355835527) (lf 16644423800) (lf 13355835527) (lf 13355835527)) (lf 63225878470707) (lf 5973385299) (lf 3293443)) (node (node (lf 10403094675) (lf 136354877866086) (lf 10403094675) (lf 10403094675)) (lf 1531963) (lf 53332555817045) (lf 3342661)) (node (lf 1288046537603203086) (lf 98531217785703672605851654) (lf 108807751488355205353373736) (lf 3441009)) (node (lf 11342766217) (lf 44535523106831) (lf 63228563054643) (lf 100066027552796))) (node (node (node (lf 11476770955) (lf 123157785346106) (lf 11476770955) (lf 11476770955)) (lf 3825639475) (lf 48934106587159) (lf 3375389)) (node (lf 47832447000599) (lf 12550824091) (lf 6376054815) (lf 3244369)) (node (lf 10537345169) (lf 14027399367) (lf 1630362445917470794) (lf 3424633)) (node (lf 6862972516324592599178) (lf 62127843434573) (lf 66528305913909) (lf 102265185058846))) (node (node (node (lf 17043571204103) (lf 128656685744206) (lf 17043571204103) (lf 17043571204103)) (lf 16443220149) (lf 53332287348761) (lf 3309863)) (node (lf 12416393353) (lf 1532079) (lf 128658297348258) (lf 3342685)) (node (lf 434217) (lf 58829979607051) (lf 13429734148748914294828) (lf 9663963152)) (node (lf 15906349229) (lf 114912858284177) (lf 13872528070710125199448) (lf 12482723875)))) (node (node (node (node (lf 1105927) (lf 12215238710) (lf 1105927) (lf 1105927)) (lf 132503030849705) (lf 63227757748243) (lf 25636634718)) (node (node (lf 11879456911) (lf 126458870415456) (lf 11879456911) (lf 11879456911)) (lf 3825639449) (lf 51133398278171) (lf 3350935)) (node (lf 120407194820755) (lf 1745097) (lf 1044962122311188646) (lf 3309929)) (node (lf 8486322021408760414342) (lf 6241787981) (lf 132507057856721) (lf 10201251864))) (node (node (node (lf 7305658333200028598407) (lf 12214517814) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 92487031319405306755432466) (lf 7852466261) (lf 3449251)) (node (node (lf 14161207443) (lf 133057014022256) (lf 14161207443) (lf 14161207443)) (lf 32439015923739) (lf 53332555767837) (lf 3424585)) (node (lf 1288081172555022350) (lf 127007083520135) (lf 136904835915977) (lf 3539313)) (node (lf 15637815465) (lf 12322848423588720590862) (lf 1666395090623021106) (lf 119857237147676))) (node (node (node (lf 13624270987) (lf 131953878499386) (lf 13624270987) (lf 13624270987)) (lf 7852204085) (lf 47834326425623) (lf 3473695)) (node (lf 30238650327047) (lf 4094124077) (lf 106390194929471084095537232) (lf 3342675)) (node (lf 86871888822416) (lf 14564335817) (lf 130307900334283) (lf 3219847)) (node (lf 3288703019) (lf 53331750412305) (lf 136905641320661) (lf 119857371365406))) (node (node (node (lf 9961593089371192508422) (lf 14630469718) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 31339772698647) (lf 66526963769417) (lf 3326251)) (node (lf 17044376608779) (lf 1433759) (lf 860261) (lf 3473761)) (node (lf 1482915) (lf 120410416455883) (lf 15906726093) (lf 113259361976336)) (node (lf 11879702695) (lf 132506252353741) (lf 113643749955257345633878072) (lf 704547)))) (node (node (node (node (lf 4764852231) (lf 1425494) (lf 4764852231) (lf 4764852231)) (lf 797232803100295312) (lf 102158438020455122562727954) (lf 8657969249)) (node (node (lf 1204243) (lf 136354475212896) (lf 1204243) (lf 1204243)) (lf 8120639513) (lf 12765570287955624935450) (lf 3506497)) (node (lf 120409073868939) (lf 47834058006599) (lf 66528037642343) (lf 3441003)) (node (lf 2751782921) (lf 15906480331) (lf 132506990739632) (lf 126454038577176))) (node (node (node (lf 900812294652502150) (lf 126456051843126) (lf 900812294652502150) (lf 900812294652502150)) (lf 133603213631667) (lf 16443416787) (lf 3383707)) (node (lf 46732801122323) (lf 1414163272302936090) (lf 6510338139) (lf 3342667)) (node (lf 1302671) (lf 1646665) (lf 132506789159081) (lf 3506547)) (node (lf 58827831877675) (lf 114912858267791) (lf 133605898215603) (lf 128653330300956))) (node (node (node (lf 15944059559947) (lf 15033172035) (lf 15944059559947) (lf 15944059559947)) (lf 93091568025198314593337364) (lf 12617996333166656798742) (lf 3195173)) (node (lf 84022336846697872777953286) (lf 11658617006051033448476) (lf 15101272273) (lf 3473751)) (node (lf 319523) (lf 15638012041) (lf 129758144315562) (lf 3408255)) (node (lf 7315267629) (lf 53331750363153) (lf 16712114389) (lf 128653464518686))) (node (node (node (lf 113811198713999) (lf 15704342614) (lf 113811198713999) (lf 113811198713999)) (lf 1396146674501730326) (lf 136903762026649) (lf 3391797)) (node (lf 50031738724379) (lf 1441222253529727024) (lf 57731273482311) (lf 3162467)) (node (lf 98967590600866) (lf 120410282221707) (lf 16175177901) (lf 9664503824)) (node (lf 11745452175) (lf 123709085524113) (lf 136905574121656) (lf 15033172003))))) (node (node (node (node (node (lf 1138823) (lf 15704809578) (lf 1138823) (lf 1138823)) (lf 7583703085) (lf 8855446076609772716176) (lf 1999084)) (node (node (lf 113811198828687) (lf 14630559834) (lf 113811198828687) (lf 113811198828687)) (lf 828762948696850582) (lf 1117015867454554312) (lf 3522871)) (node (lf 50031738740763) (lf 614467) (lf 1612345298024710182) (lf 3457383)) (node (lf 10847144904496058220550) (lf 981897982156300426) (lf 62129722695729) (lf 85772107743256))) (node (node (node (lf 11208302727) (lf 15704899690) (lf 11208302727) (lf 11208302727)) (lf 32439150206995) (lf 119860996235410) (lf 3195139)) (node (node (lf 3422773267) (lf 16643981413) (lf 3422773267) (lf 3422773267)) (lf 136901614182553) (lf 14698496154) (lf 3227973)) (node (lf 846763051944411276) (lf 56630151012359) (lf 66528037642281) (lf 3342701)) (node (lf 7046897705) (lf 1695823) (lf 64329148555347) (lf 86871887822876))) (node (node (node (lf 2885902347) (lf 113262180548666) (lf 2885902347) (lf 2885902347)) (lf 8929061900174174208146) (lf 1098997070630109332) (lf 3490073)) (node (lf 17044108140551) (lf 103916399648939) (lf 6376087631) (lf 3539279)) (node (lf 10671562897) (lf 7047094345) (lf 1925227) (lf 3342709)) (node (lf 129204227498123) (lf 113813011087502) (lf 2007157) (lf 10940039198))) (node (node (node (lf 1171471) (lf 123159127523406) (lf 1171471) (lf 1171471)) (lf 12685090997) (lf 48934106603545) (lf 3162407)) (node (lf 10330573028832560988180) (lf 12684992669) (lf 106994141352965631956762658) (lf 3490139)) (node (lf 1400995) (lf 58829979639883) (lf 62129722712109) (lf 83572547584016)) (node (lf 12685025453) (lf 114912858316945) (lf 66528306077785) (lf 1425571)))) (node (node (node (node (lf 1335435) (lf 16241680498) (lf 1335435) (lf 1335435)) (lf 11216124826914660876304) (lf 63228026200147) (lf 16376496316)) (node (node (lf 26939175854089) (lf 133055537627226) (lf 26939175854089) (lf 26939175854089)) (lf 3825655833) (lf 1117015867454455960) (lf 3506491)) (node (lf 120407060603027) (lf 696393) (lf 127558852821190) (lf 3211625)) (node (lf 127005338427527) (lf 5436448843) (lf 13577380161132188991536) (lf 100065759117336))) (node (node (node (lf 11208417415) (lf 102266795671606) (lf 11208417415) (lf 11208417415)) (lf 63225610002451) (lf 6241820755) (lf 3326211)) (node (node (lf 12013707411) (lf 131957099724906) (lf 12013707411) (lf 12013707411)) (lf 33539064487979) (lf 53332555817037) (lf 3162439)) (node (lf 10551960965571011592206) (lf 98531217821732469624815622) (lf 136905372803303) (lf 3457393)) (node (lf 15637749927) (lf 43435743043599) (lf 1666395641519816786) (lf 102265050841116))) (node (node (node (lf 13624254603) (lf 12483076154) (lf 13624254603) (lf 13624254603)) (lf 4094074931) (lf 52232775720983) (lf 3359007)) (node (lf 30238650327059) (lf 12550758555) (lf 6375989279) (lf 3162451)) (node (lf 15100780697) (lf 14564270279) (lf 1630362445917470762) (lf 3449251)) (node (lf 8633913991695816810658) (lf 53331750412361) (lf 13724904574675183108148) (lf 10603749406))) (node (node (node (lf 43432789811215) (lf 131955220676686) (lf 43432789811215) (lf 43432789811215)) (lf 1499191) (lf 66526426882121) (lf 3162411)) (node (lf 7969822186296669536392) (lf 1532063) (lf 133056343859362) (lf 3318163)) (node (lf 10773348927599370633250) (lf 99739700883462732043010058) (lf 16175177963) (lf 11678122000)) (node (lf 15906218125) (lf 132506252353743) (lf 13872528070710125199416) (lf 12483584058)))) (node (node (node (node (lf 1006706695) (lf 12483674170) (lf 1006706695) (lf 1006706695)) (lf 132503030849681) (lf 63228026183699) (lf 8658034801)) (node (node (lf 14026940559) (lf 128657893703776) (lf 14026940559) (lf 14026940559)) (lf 8120639541) (lf 51133398212635) (lf 3375425)) (node (lf 120407194820747) (lf 1745101) (lf 127558852591782) (lf 3342697)) (node (lf 1384489) (lf 7315529805) (lf 132507057856689) (lf 119856968712216))) (node (node (node (lf 92918464454791) (lf 119858981978166) (lf 92918464454791) (lf 92918464454791)) (lf 133602945179827) (lf 7852499029) (lf 3482023)) (node (node (lf 12013756563) (lf 136355548954736) (lf 12013756563) (lf 12013756563)) (lf 11584825526706189451290) (lf 53332555702301) (lf 3162443)) (node (lf 10551960965571011592206) (lf 127007486173319) (lf 136904835915945) (lf 3359091)) (node (lf 15637881001) (lf 12322848423038629232654) (lf 134706483716307) (lf 123155772080156))) (node (node (node (lf 11476885643) (lf 133053390143546) (lf 11476885643) (lf 11476885643)) (lf 4094074901) (lf 12617996333166656897094) (lf 3490079)) (node (lf 47830836371463) (lf 4094124061) (lf 12987084341976450695256) (lf 3359063)) (node (lf 123155906789520) (lf 15638077641) (lf 130307900137643) (lf 3416479)) (node (lf 4094009387) (lf 62127843434513) (lf 136905641320629) (lf 123155906297886))) (node (node (node (lf 113809185431691) (lf 15033172054) (lf 113809185431691) (lf 113809185431691)) (lf 30239992635415) (lf 66526963769369) (lf 3211569)) (node (lf 32437673631771) (lf 102266796621982) (lf 893029) (lf 3490145)) (node (lf 1417385) (lf 129206509478091) (lf 15906726061) (lf 9664380944)) (node (lf 97318524477583) (lf 123709085556881) (lf 136905641238745) (lf 1335382)))) (node (node (node (node (lf 2617434119) (lf 14631157850) (lf 2617434119) (lf 2617434119)) (lf 1080961228892078224) (lf 133605361361107) (lf 1056881)) (node (node (lf 1812111379) (lf 15435874405) (lf 1812111379) (lf 1812111379)) (lf 136901614297269) (lf 12765570287405265141786) (lf 3522881)) (node (lf 6862900449933387776138) (lf 56630151028807) (lf 62129454243913) (lf 3457387)) (node (lf 7046766631) (lf 13758980237) (lf 132506990543024) (lf 128653061865496))) (node (node (node (lf 1138699) (lf 128655075131446) (lf 1138699) (lf 1138699)) (lf 133602945163411) (lf 14295916693) (lf 3211535)) (node (lf 1237015) (lf 1414162721943142426) (lf 6510338135) (lf 3408207)) (node (lf 10671579279) (lf 5436416071) (lf 136904835670185) (lf 3539315)) (node (lf 58827831861259) (lf 114363102478534) (lf 134156727894226) (lf 131951865233436))) (node (node (node (lf 24740957921293) (lf 16107044931) (lf 24740957921293) (lf 24740957921293)) (lf 12416622771) (lf 12617996332616565440534) (lf 3227941)) (node (lf 819742003801809042) (lf 12685107381) (lf 15101264080) (lf 3490135)) (node (lf 352291) (lf 8560262142083443769480) (lf 1062978719843958954) (lf 3441023)) (node (lf 7315365933) (lf 62128917192721) (lf 16712114357) (lf 131951999451166))) (node (node (node (lf 113810124955787) (lf 16107044950) (lf 113810124955787) (lf 113810124955787)) (lf 1396146124410372118) (lf 136904298930377) (lf 3359031)) (node (lf 32437673615379) (lf 175930450870328) (lf 57731273482279) (lf 3309923)) (node (lf 1368103) (lf 129207314800843) (lf 15906480301) (lf 126453501706256)) (node (lf 11745419407) (lf 132505178546321) (lf 136905573990584) (lf 15033720928))))) (node (node (node (node (node (lf 1204359) (lf 16107044899) (lf 1204359) (lf 1204359)) (lf 3288670225) (lf 1728595) (lf 16376496316)) (node (node (lf 6420178585566483398790) (lf 126458467762266) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 1515577) (lf 1008925627771322520) (lf 3359035)) (node (lf 50031738707987) (lf 680003) (lf 128108608643239) (lf 3506535)) (node (lf 127005338443943) (lf 1053955576194228362) (lf 62129722499121) (lf 86871619387416))) (node (node (node (lf 13355786375) (lf 16107552880) (lf 13355786375) (lf 13355786375)) (lf 63225878454323) (lf 133055135768722) (lf 3227907)) (node (node (lf 5570256915) (lf 128658296356966) (lf 5570256915) (lf 5570256915)) (lf 833265998702641304) (lf 120410617757850) (lf 3260741)) (node (lf 1302559) (lf 56630687883271) (lf 108807456308923179341512744) (lf 3285391)) (node (lf 11879653543) (lf 44535523139655) (lf 64329148555315) (lf 10469269532))) (node (node (node (lf 5033385995) (lf 12482953274) (lf 5033385995) (lf 5033385995)) (lf 8929061901273685835922) (lf 52232775721043) (lf 3522841)) (node (lf 30238650343447) (lf 103916399648923) (lf 6376087583) (lf 3178833)) (node (lf 15100797081) (lf 7047159881) (lf 59930565173323) (lf 3252619)) (node (lf 129204361715851) (lf 1712209) (lf 66528306159701) (lf 11678236702))) (node (node (node (lf 17043571204107) (lf 13825253454) (lf 17043571204107) (lf 17043571204107)) (lf 16443187381) (lf 53332287348809) (lf 3211559)) (node (lf 10330573028832560988168) (lf 851282596235411612) (lf 106994141370980030466244642) (lf 3178845)) (node (lf 1466531) (lf 50033081278475) (lf 62129722466349) (lf 85771570872336)) (node (lf 11879686285) (lf 123709085573321) (lf 66528306077753) (lf 12214255651)))) (node (node (node (node (lf 1335443) (lf 16643981347) (lf 1335443) (lf 1335443)) (lf 132503030849709) (lf 63228026216531) (lf 16376496316)) (node (node (lf 44533509398543) (lf 136354072559706) (lf 44533509398543) (lf 44533509398543)) (lf 8120639543) (lf 1794139) (lf 3522875)) (node (lf 120407060603019) (lf 11953940565911115726914) (lf 127558852821158) (lf 3228009)) (node (lf 127005875298439) (lf 6241755211) (lf 13577380161132188794928) (lf 102264782405656))) (node (node (node (lf 13355901063) (lf 12214362166) (lf 13355901063) (lf 13355901063)) (lf 63225878437907) (lf 7852433491) (lf 3350935)) (node (node (lf 14161191059) (lf 133056611369066) (lf 14161191059) (lf 14161191059)) (lf 33539064487963) (lf 53332555816989) (lf 3211591)) (node (lf 1288081172555055126) (lf 127007486189767) (lf 132506789404873) (lf 3482023)) (node (lf 12416589993) (lf 12322848423588720623686) (lf 1666395641519816754) (lf 113260167282716))) (node (node (node (lf 10403045515) (lf 126456320278586) (lf 10403045515) (lf 10403045515)) (lf 7852171315) (lf 48934106488855) (lf 3408159)) (node (lf 47830836371475) (lf 1548349) (lf 1843297) (lf 3277139)) (node (lf 15100780689) (lf 15638012103) (lf 1630362445917274154) (lf 3539321)) (node (lf 8633913990596238000266) (lf 62127843434569) (lf 13724918087123332661300) (lf 113260301500446))) (node (node (node (lf 43432789794827) (lf 133054732320846) (lf 43432789794827) (lf 43432789794827)) (lf 31339772796967) (lf 66526426882073) (lf 3244331)) (node (lf 1269787) (lf 1499311) (lf 133056612294818) (lf 3375457)) (node (lf 1384611) (lf 99740291179273090748661770) (lf 132507057873101) (lf 100065222246416)) (node (lf 11879702699) (lf 123709085573265) (lf 13872528070710125068344) (lf 13825064995)))) (node (node (node (node (lf 1543626759) (lf 1425475) (lf 1543626759) (lf 1543626759)) (lf 132503030833297) (lf 102157552558725185994768402) (lf 8658034785)) (node (node (lf 14027202705) (lf 131956428636256) (lf 14027202705) (lf 14027202705)) (lf 3825541145) (lf 12765570287955625001034) (lf 3440961)) (node (lf 120409073901723) (lf 14228750536) (lf 127008761233574) (lf 3359083)) (node (lf 3288670247) (lf 7315628109) (lf 132507057660081) (lf 123155503644696))) (node (node (node (lf 756688309946753158) (lf 123157516910646) (lf 756688309946753158) (lf 756688309946753158)) (lf 133603213615283) (lf 6241820693) (lf 3514795)) (node (node (lf 14161240211) (lf 136355683172466) (lf 14161240211) (lf 14161240211)) (lf 1414163272303001642) (lf 12839352759550854397980) (lf 3195211)) (node (lf 10671579279) (lf 113263121064070) (lf 136905372803273) (lf 3391859)) (node (lf 15637749897) (lf 114912858300615) (lf 134706483716275) (lf 10469810204))) (node (node (node (lf 13624369291) (lf 136351925076026) (lf 13624369291) (lf 13624369291)) (lf 7852236853) (lf 103366625961301253300994070) (lf 3522847)) (node (lf 47832447049751) (lf 4094074909) (lf 12987084341976450695248) (lf 3408215)) (node (lf 123155906756752) (lf 15638143177) (lf 129758144512202) (lf 3359103)) (node (lf 7315234859) (lf 62128917192781) (lf 16443662549) (lf 10604027934))) (node (node (node (lf 113809185431687) (lf 827478) (lf 113809185431687) (lf 113809185431687)) (lf 1396146674501828646) (lf 136904298930389) (lf 3162419)) (node (lf 50029859676187) (lf 4094107697) (lf 958565) (lf 3514795)) (node (lf 1482921) (lf 113813212455051) (lf 130307900154029) (lf 119856431841296)) (node (lf 11879702671) (lf 132505178579089) (lf 136905641238713) (lf 14630469667)))) (node (node (node (node (lf 4764917767) (lf 15033811040) (lf 4764917767) (lf 4764917767)) (lf 1466419) (lf 120410819158163) (lf 1056865)) (node (node (lf 1812127763) (lf 15704342629) (lf 1812127763) (lf 1812127763)) (lf 136901614297257) (lf 120410684874907) (lf 3547567)) (node (lf 1286173) (lf 56630687899719) (lf 62129454243881) (lf 3539307)) (node (lf 3825606697) (lf 15906513101) (lf 132506722107568) (lf 131951596797976))) (node (node (node (lf 1812062219) (lf 131953610063926) (lf 1812062219) (lf 1812062219)) (lf 133603213598867) (lf 16443449557) (lf 3244303)) (node (lf 17044108140563) (lf 12685107379) (lf 6510338127) (lf 3440975)) (node (lf 10671595673) (lf 5973286983) (lf 1080992019110232232) (lf 3178869)) (node (lf 10994520700901422022666) (lf 936862535504150670) (lf 134156727894194) (lf 133051376877596))) (node (node (node (lf 774704907479523466) (lf 16241279043) (lf 774704907479523466) (lf 774704907479523466)) (lf 12685058227) (lf 1777753) (lf 3260709)) (node (lf 819742003801809030) (lf 12685107373) (lf 1859683) (lf 3539287)) (node (lf 417827) (lf 1663051) (lf 129207784521898) (lf 3473791)) (node (lf 11879686315) (lf 101553901283135817486237712) (lf 16443416757) (lf 133051511095326))) (node (node (node (lf 113811198697611) (lf 16241279062) (lf 113811198697611) (lf 113811198697611)) (lf 12416639155) (lf 123709622395033) (lf 3408183)) (node (lf 50029859659795) (lf 175930450870320) (lf 1612345848116297798) (lf 3342691)) (node (lf 56628540153895) (lf 120410416439435) (lf 1080994218401956012) (lf 131951059927056)) (node (lf 792729753094504590) (lf 132506252353681) (lf 136904768684216) (lf 15435874339))))) (node (node (node (node (node (lf 1335431) (lf 16107462768) (lf 1335431) (lf 1335431)) (lf 7583703081) (lf 50033618231379) (lf 1999036)) (node (node (lf 7600770206283894702214) (lf 128657491050586) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 3825655861) (lf 1117015867454554264) (lf 3391803)) (node (lf 85232590957988797898440714) (lf 811075) (lf 128108608413863) (lf 3539303)) (node (lf 127005875314855) (lf 1053962173263995018) (lf 62129454063665) (lf 10200834072))) (node (node (node (lf 11208351879) (lf 16241770610) (lf 11208351879) (lf 11208351879)) (lf 32439284424723) (lf 1744981) (lf 3285391)) (node (node (lf 5570453523) (lf 131956831289446) (lf 5570453523) (lf 5570453523)) (lf 1116994424628740264) (lf 120410617757850) (lf 3293509)) (node (lf 17044242358287) (lf 98530627489893313900199942) (lf 108807751456828358694338600) (lf 3375473)) (node (lf 12416524455) (lf 44535523139599) (lf 64329148424243) (lf 11678220316))) (node (node (node (lf 5033517067) (lf 119859250413626) (lf 5033517067) (lf 5033517067)) (lf 1482805) (lf 48934106587207) (lf 3244315)) (node (lf 47830836387863) (lf 12550824107) (lf 6376054863) (lf 3211601)) (node (lf 15100797073) (lf 99135754527527676485877768) (lf 59930565173291) (lf 3375481)) (node (lf 129205167022219) (lf 53331750412365) (lf 66528306159669) (lf 100066161770526))) (node (node (node (lf 43431850270731) (lf 126457662455886) (lf 43431850270731) (lf 43431850270731)) (lf 12685058197) (lf 66526963769431) (lf 3260711)) (node (lf 12416393365) (lf 1532087) (lf 133606435250403) (lf 3244381)) (node (lf 1859747) (lf 58829174300683) (lf 13429720636300764741676) (lf 86871082516496)) (node (lf 15906250925) (lf 132505178595529) (lf 66527500640313) (lf 12215148598)))) (node (node (node (node (lf 89070240874630) (lf 16644333688) (lf 89070240874630) (lf 89070240874630)) (lf 97318524493969) (lf 50033618214931) (lf 1056863)) (node (node (lf 9731956873) (lf 15033213024) (lf 9731956873) (lf 9731956873)) (lf 66524279136281) (lf 51133398278219) (lf 3277117)) (node (lf 120409073885339) (lf 1679561) (lf 1044962122311188646) (lf 3260777)) (node (lf 6715398561535624495238) (lf 7315497035) (lf 13577380161131920359472) (lf 113259898847256))) (node (node (node (lf 13356032135) (lf 113261912113206) (lf 13356032135) (lf 13356032135)) (lf 92487031301390908245950482) (lf 6241853525) (lf 3416479)) (node (node (lf 10403111059) (lf 136355146301546) (lf 10403111059) (lf 10403111059)) (lf 33539064422427) (lf 51133398294557) (lf 3342663)) (node (lf 1288081172555055118) (lf 113812943986823) (lf 132506789404841) (lf 3506545)) (node (lf 11879653513) (lf 12322848423588720623630) (lf 1666395641519685682) (lf 10469687324))) (node (node (node (lf 11476787339) (lf 128655343566906) (lf 11476787339) (lf 11476787339)) (lf 4094107701) (lf 52232641470487) (lf 3440927)) (node (lf 47832446984211) (lf 4094124085) (lf 53332555800657) (lf 3293523)) (node (lf 15100747921) (lf 13490512009) (lf 1630361895557480490) (lf 3187075)) (node (lf 1417261) (lf 62128917192783) (lf 16712114419) (lf 10603905054))) (node (node (node (lf 43432789794823) (lf 136353267253326) (lf 43432789794823) (lf 43432789794823)) (lf 31339772796951) (lf 66526963769429) (lf 3309867)) (node (lf 17044376608787) (lf 1499295) (lf 827491) (lf 3440993)) (node (lf 1417379) (lf 99740291233316286277107722) (lf 132507057873069) (lf 102264245534736)) (node (lf 97318524510351) (lf 132505178595473) (lf 13872528070709319761976) (lf 13825761358)))) (node (node (node (node (lf 2617368583) (lf 13825851470) (lf 2617368583) (lf 2617368583)) (lf 132503030800529) (lf 102158438002440724053245970) (lf 1056889)) (node (node (lf 7674638247921714299016) (lf 133055940280416) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 8120639529) (lf 12765570287955625000986) (lf 3473729)) (node (lf 120409073868947) (lf 1630279) (lf 1908841) (lf 3391851)) (node (lf 3825541159) (lf 14027432139) (lf 132506990739664) (lf 10201374744))) (node (node (node (lf 900812294115631238) (lf 12214640694) (lf 900812294115631238) (lf 900812294115631238)) (lf 133602810945683) (lf 14564368595) (lf 3547567)) (node (lf 14161436819) (lf 1414163272303001626) (lf 12839366271999003951132) (lf 3244363)) (node (lf 1302683) (lf 126457260597382) (lf 136905372803241) (lf 3424627)) (node (lf 1400875) (lf 114912858300559) (lf 134706483585203) (lf 126454307012636))) (node (node (node (lf 13624500363) (lf 704579) (lf 13624500363) (lf 13624500363)) (lf 7852171285) (lf 12617996333166656897046) (lf 3178789)) (node (lf 47832446984199) (lf 4094009373) (lf 12987084341976450662480) (lf 3424599)) (node (lf 123155772539024) (lf 14564270217) (lf 129758144512170) (lf 3383707)) (node (lf 4094042157) (lf 62128917192777) (lf 16443662517) (lf 126454441230366))) (node (node (node (lf 113810124972175) (lf 15435874390) (lf 113810124972175) (lf 113810124972175)) (lf 1396146674501828630) (lf 123709622493337) (lf 3277107)) (node (lf 50029725442067) (lf 175925887434800) (lf 1892455) (lf 3539297)) (node (lf 1482925) (lf 129207314784459) (lf 16175177933) (lf 123154966773776)) (node (lf 11745452199) (lf 132506252353737) (lf 136905574121688) (lf 14631067738)))) (node (node (node (node (lf 4765048839) (lf 1425509) (lf 4765048839) (lf 4765048839)) (lf 32439284441139) (lf 133604958691475) (lf 3162371)) (node (node (lf 3422740499) (lf 16107044965) (lf 3422740499) (lf 3422740499)) (lf 136901614297241) (lf 14698561738) (lf 3178821)) (node (lf 10478020865789331144716) (lf 56630687948871) (lf 66527500755017) (lf 3178861)) (node (lf 3288670217) (lf 15906480269) (lf 1085497268139327664) (lf 133051108442136))) (node (node (node (lf 2885804043) (lf 133053121708086) (lf 2885804043) (lf 2885804043)) (lf 6863008549520194945170) (lf 14564368533) (lf 3162391)) (node (lf 30238247673875) (lf 12685107371) (lf 6510338079) (lf 3457359)) (node (lf 10671595665) (lf 7047028807) (lf 1117020816129196200) (lf 3277173)) (node (lf 10994736873683535806474) (lf 114363102478478) (lf 134156727763122) (lf 136349911810076))) (node (node (node (lf 918828891648401546) (lf 13825130574) (lf 918828891648401546) (lf 918828891648401546)) (lf 12148170901) (lf 53332287348821) (lf 3309861)) (node (lf 31337759301653) (lf 12685107357) (lf 63229100089443) (lf 3391835)) (node (lf 811043) (lf 50033081294923) (lf 1941613) (lf 3506559)) (node (lf 12684992683) (lf 123709085573325) (lf 1117027414004367540) (lf 136350046027806))) (node (node (node (lf 113810124955783) (lf 16643981398) (lf 113810124955783) (lf 113810124955783)) (lf 12416639143) (lf 136904298930329) (lf 3424567)) (node (lf 32437673615371) (lf 175930450837552) (lf 1612345848116297766) (lf 3359079)) (node (lf 56628540137479) (lf 129206509461643) (lf 1974385) (lf 133050571571216)) (node (lf 1450033) (lf 8265082710607389065360) (lf 1121530463204868280) (lf 15436374118))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1daa45bc4f30acd 0x12f41d648b98412 0x57c27f48bb879e 0xd4418a48bd82b2) (w 0xf0c1a483be917f 0x230e45c858e9183 0x192a462c7570dfd 0x231e349864b8eae)) (q (w 0x232644885191131 0x4b2465c7570d25 0x215425c88cd8206 0xefa467c88d0fbe) (w 0x1a6a468c07907c6 0x234e17f869b8c6e 0x194c17f86350d31 0x235e3a5874891ab))) (q (q (w 0x1d2c39448d98d2a 0x82417f48db8e92 0x237e081884891bb 0x1bba470c4e70a15) (w 0x135c471c7490e96 0x135a473c5ed11cb 0x14642f448e9897e 0x23b632586ec91d7)) (q (w 0x18d4477c75f0c21 0x23ce09888f18ca6 0x23d631c87550c21 0x1d5c3a348f78e8e) (w 0x23ee47688e891f3 0x184437687570ea9 0x1d1a47fc4d711fb 0x23ac27e8901918a)))) (q (q (q (w 0x1d5c34249038a32 0x1f6c1ed8766920b 0x1a9c375865e920f 0x17b2484c30d02d6) (w 0x18cc381490b91ee 0x4b2487c503121b 0x23dc47548fb91f6 0x23e647c867a9223)) (q (w 0x1502489c37b093d 0xe5c45f49158356 0xc5248bc3c1117f 0x135a48cc3e307d2) (w 0x195248dc6390dda 0x247609786558c6e 0x196c48fc7450e41 0x1a8a490c16b0ace))) (q (q (w 0x247e1868567123e 0x1eea491c3170785 0xc5c1e0492585a6 0xbec16987b0924f) (w 0x24ae1ed84d69253 0xf0a496c103025d 0x14644614917922e 0x24be2f3858e9187)) (q (w 0x1bb439382ff09ae 0x8f400749318d26 0xfb41e0493382ca 0x195c3a78674926b) (w 0x9d2117c16b045e 0x141c29f4675851a 0x3140984937869a 0x24ee12d823e9273))))) (q (q (q (q (w 0x24f60ef81e10c09 0x165a49fc9050d25 0x173c2df49418ad6 0x25162b585549287) (w 0x3a4a3c5350bed 0x1bd437949498fe6 0x1afa4a6c6991297 0x18743e9494f8e5a)) (q (w 0x254e30e879492a3 0x19fa360c6f50d81 0x13043e846318c62 0x255631a868a8cff) (w 0x19344abc7530d0d 0x25564aa86e292b3 0x22024adc61d1091 0x1fdc007495d8c3a))) (q (q (w 0x1fee3fd800e8fef 0x18423f5c7eb001d 0xdc4251495f8eb6 0x258e4a682fc92c3) (w 0x259626184c710e1 0x259e40c84bb1039 0x217a4b4c3df0629 0x1f3a4b5c7cd0992)) (q (w 0x25ae4b584cb098e 0x17b24b6c7570cf5 0x25b4349496f91b2 0xada4b9c27912e3) (w 0x18d43404975843a 0x25e6329827912ef 0x193c4bdc74b0dad 0x1b4a4bfc45912fb)))) (q (q (q (w 0x260e3a389818eae 0x180a4c2c6310c9d 0x261e18a85df073a 0xbf44c4c8f50d25) (w 0x1f9e3f3800e9317 0x2636418828d10fd 0x20d441884671081 0x26464c086ec931f)) (q (w 0xada31ac6350ca5 0x1a1634986390d0a 0x2262369c8cb0da5 0x19da465c835051a) (w 0x8c632e82310c4e 0xc32313c7f302f1 0x18b433046778d3e 0x173c2fd462d82d6))) (q (q (w 0x132425d87d28cc3 0x264e47e84d48fe7 0x16f24cac5770b2d 0x139c2ab49978b9e) (w 0x266e3a986de9333 0x185c3ef499d8daa 0x268630b887e933f 0x19424d1c5cf0bed)) (q (w 0x269e1d889a5929e 0x26a630986191131 0x22624d5c5770b35 0x144a4d6c61d0c2e) (w 0x26c60c289af8a5e 0x4c24d9c90d0db1 0x26d63e28817134e 0x26de3e284c91031)))))) (q (q (q (q (q (w 0xf041dd80510109 0x26e64bf8130810b 0x1f3a4ddc74b0d79 0x1314438467f8cfe) (w 0x127a33fc67f0992 0xb4c3db49bd86fa 0xb4c42949bf909a 0x132443f49c18f7a)) (q (w 0x235409849c38fbe 0x27163f1800e91ab 0x1f3a3f7c7ef001d 0x1fce3f98873097e) (w 0x1f744e3c4df0fb1 0x272e26f88929393 0x27363d980f51101 0x273e0d281ab0b39))) (q (q (w 0x166c2cc83530a7d 0x1f5c07987b693a3 0x1bd43af49d3909a 0x22ca329c6530ebf) (w 0x26a64d488950c2a 0x27561a883550b39 0xf0c1a883970805 0x18cc39549d78782)) (q (w 0x206423388288c67 0x77c0f4855893b3 0xc44189840293b7 0x1c563ab871493bb) (w 0x1cda4efc3330781 0x1a2634487378e96 0xa9a4f0c7570e65 0x862153c17302ee)))) (q (q (q (w 0x1d4c33e49e3835a 0xf141e049e58e6a 0x27a634982fa93cf 0x187a342c68505f5) (w 0x432b89eb8e9e 0x145c2f549ed82d6 0x27c623985ec93df 0x9da4f9c7530e69)) (q (w 0x9da4fac5ad13ca 0x1d1c33e85ed0896 0x1ccc39a86390c5e 0x23e42f6462f8c1e) (w 0x16bc227844504ee 0x22ba222c60f0c5e 0x187c000444f851a 0xd2419b461f8c42))) (q (q (w 0x27a2310c3c3077e 0x18be13c867b0c72 0x18e6145828d0f41 0x128233dc28d1021) (w 0x8a44fa4733822a 0x23e61f383148e6b 0x27c231bc6370d19 0x59c27549f1851e)) (q (w 0x14c02a855c89d7 0x27de27d827493eb 0xffa4fcc37b0785 0x27ee2cc859b06a6) (w 0x27f602780510ab9 0x155a4ffc28d05fd 0x170c3014a018ad6 0x183c16986849407))))) (q (q (q (q (w 0x281616686068d0b 0x15ac3014a078b86 0x282e11486849413 0x177a506c5e30b55) (w 0x25c413b4a0f887a 0x9843034a1185f6 0x16ac2af8a029427 0x285e2e18606942b)) (q (w 0x1c6a50cc1170941 0x9a4301471b8e5a 0x8a415b4a1b8c12 0x287e2af8602943b) (w 0x109238bc7530e2d 0x16542be4a218872 0xb342af86089447 0x289e2968596944b))) (q (q (w 0x1672514c55f0a91 0x1d3c3654a2b83fe 0x1ace3a786b28d97 0x2712516c3eb09b5) (w 0x2372517c07f0106 0x176430348dd8c1e 0x28ce45c88249463 0x1c0251ac9810e4d)) (q (w 0x1341df4a378e96 0x136a51cc4a3009b 0x5dc10d4a3b86a6 0x166c0d8853e947b) (w 0x78c172453f8b2e 0x290623d8314947f 0x128a521c34b0629 0x9741724a45826e)))) (q (q (q (w 0x292605a849e948f 0x1522525c46d0bd9 0x170c2fb4a15942a 0xa1428b85fc949b) (w 0x294612d82a4949f 0x17dc2fd81b30a79 0x294e38d854c8a7b 0xeea52ac3e512d1)) (q (w 0x1ca42c74a5787d6 0x44f5869e94b3 0x89c4f6469f861a 0x5b400749eb843e) (w 0x296e1fb831482db 0x259443084c110bd 0x29760ff859e92cb 0x180a52fc2cd0c11))) (q (q (w 0x10dc24f4a61887a 0x1dcc263877094c7 0x205c263881894cb 0x21ec263886a94cf) (w 0x29ae31b82b694d3 0x29b640c84c11035 0x29be408828b0f11 0x29c640b84bd1039)) (q (w 0x1cba539c34b0669 0xddc251472f8dea 0x29de20d84a094eb 0x134a53cc37b0775) (w 0x6cc2fd4a7b88d2 0x25c417f4a7d8bee 0x8c40b5497184ee 0x7a42a8857c8463))))))) (q (q (q (q (q (q (w 0x181c30185bb0732 0x2a0647684d294ff 0x2a0e26480c70259 0x1932542c50909d5) (w 0x23f42694a878ea6 0x2a2e4cd87589513 0x1a7a546c611092a 0x144a547c35f06ca)) (q (w 0x16ea548c3530692 0x256415c4a9389ce 0x181c0f4860292b3 0x127c02a8384952b) (w 0x26140984a978942 0x7a40bc4a9984ee 0x17ec53e860304c6 0x185c4b782fa9537))) (q (q (w 0x136c0a6840092df 0x16c254ec3130622 0x167254fc54f0562 0x264426b4aa18a56) (w 0x2a1c36f4aa388b2 0x103c203869e8dbf 0x2a963ae8610950f 0x1c0e3818aa78e5a)) (q (w 0x2aa623e84770629 0x7fc555c5170b39 0x2ab614c82ff0bde 0x296a520c4751481) (w 0x3d424c4a5b87e2 0x23b426b4aaf86c6 0x23b603583d1025e 0x132558c0f30259)))) (q (q (q (w 0x194c097404d80aa 0x1a4435c46538c22 0x2ace000836d0c56 0xdcc55ac5710aa9) (w 0x1bce39786f2956f 0x1dac1ed892b1186 0x146c1eb85888e5f 0x25de4bb86da8a37)) (q (w 0x23c40964ab984ee 0x2af603588f29577 0x4b44c2c98504ed 0x13f448d86fe957f) (w 0x96c2b781788dff 0x246e2fd8a7d0a7a 0x2092560c0c90f11 0x4c2561c6130ad6))) (q (q (w 0x1622562c45712fa 0x25fc0964ac7879e 0x135a564c0d512ff 0xf3c4124acb8796) (w 0x1d5c376856b09ae 0x2aea566c6110eaa 0x1d7c36d4acf8206 0x2b4622c875f8c22)) (q (w 0x204a3acc7590c21 0x1e9a569c7c5159e 0x2b5e2568ad585be 0x2b6e5448ad98c0e) (w 0x16ea354c6a90619 0x2b7e2738add8baa 0x2b4e3e284c515a5 0x209428c870309f9))))) (q (q (q (q (w 0x2b861e284da8e07 0x146427e89010bdd 0x2082480c821104a 0x2b8e2b587038e06) (w 0x2b4a572c3c509a9 0x100a569c0c915b6 0x1e2456980770ad6 0x1744189845d08f2)) (q (w 0x16442fb4ad3899a 0x2064569853d15b7 0x14f2569c8110ba2 0x17e2573c47514ae) (w 0x1cc201859104fa 0x2074569823b001e 0x1f8c2e885bf15ce 0xcdc1dd83c30626))) (q (q (w 0x24e049840295a7 0xf0c18984cd0ad6 0x4c2201c3370776 0x2a9c3954ae781aa) (w 0x1464574c589154f 0x100c40e8a57104a 0xeec1e28ad31052 0x20842af8a6d066e)) (q (w 0x130c56644039036 0x2b4e22e853c959b 0x1352575c0c91545 0x2b4c5664aed8dda) (w 0x11e45608458959b 0x13f428b85f708ba 0x1d6c3a586d70e02 0xc7c26188110c22)))) (q (q (q (w 0x17e2560c5d11042 0x15bc0bc827d0a6e 0x1f8c5608233159a 0x11d448d4ac18ba2) (w 0x16fc26e8ac1103a 0x246e3f185d10b76 0x2b4236dc6f50db5 0x71c4994ac181aa)) (q (w 0x16ec26e8ae2838f 0x20a418f84c30baa 0x100c40b88191236 0x26d2201c8211036) (w 0x1dac3e2806b01aa 0x136c0a78145078a 0x18dc3b0491b902e 0x1f124dac6110576))) (q (q (w 0x127c2014acd828a 0x2b4648888248807 0x2b72569c7530eb1 0x100e2018ae38aa2) (w 0x146447588db0b11 0x1a0a46dc821104a 0x9dc3b086838d3a 0x246c3c44aef8c22)) (q (w 0xefc01483ba9237 0x2bce47e84d095e3 0x1f143b0810314d5 0x204c11f82ef0c22) (w 0x181c16682bd04ba 0x14535c21d0fc6 0x29b420185d50b7e 0x236a201c49f1036)))))) (q (q (q (q (q (w 0x100a46dc825079e 0xfac578440395c6 0x1174236891a95c7 0x100e56f84029237) (w 0x14f430c8a411039 0x16ec273856b104a 0x100c56188290ba2 0xf3c26a44038626)) (q (w 0xeec578833695bf 0x1e9c0a087c495eb 0x1e9c09f87c495ef 0x2be62b88314827f) (w 0xa7c3c444038806 0x2bf621c853c95f7 0x15c418a8aff886e 0x28d42294b018806))) (q (q (w 0x18641e7831f0b12 0x1cb437884d6946b 0x1cae2c486f18e56 0x28d440b8af5078a) (w 0x20a428c881913b2 0x157c41286191602 0x12e44108403080a 0x100a581c56b103a)) (q (w 0x9442e54aff95fe 0xc5c27289031202 0x1bac1e086fb0e82 0xc343b586a700ea) (w 0xf141eb83db07aa 0x208440f87e1102a 0x3c39588250c32 0x146451a881706fe)))) (q (q (q (w 0x186457f882913b2 0x150c2d087e3104a 0x109c25c84050abe 0xe6418a8819083e) (w 0x2c0c2b588210806 0x3540964901903a 0x206c20d8af89207 0x24062018901146b)) (q (w 0x2bf618a8a4115f9 0xc7c57fc75f08a5 0x10e456d84da9607 0x2c042b683151482) (w 0x136a580c9010806 0x24042b88315086e 0xf145744b058806 0x2c142af88250a32))) (q (q (w 0x15c418a841b14da 0x2c044148ac30806 0x2b343c44ae99042 0x114c1d8846d00d6) (w 0x1d2c39686d70d7e 0x1dac308875b0eba 0x205c1e283fd063e 0x29b440c8a2d09b6)) (q (w 0x15b418a841b086e 0x2c044148ac315d2 0x208420184051202 0x1a9c37587408d7f) (w 0x13f236bc30d0b96 0x69c2fe472d8a32 0x14323aec5330a1a 0x181a480c533030e))))) (q (q (q (q (w 0x173c18a84371536 0x2bec4084a9b8ae2 0x1a8e351830c959b 0xcd2574c3cf15e5) (w 0x2bce285850d005e 0x145257dc3330a29 0x1a1a48ac50b122a 0x2b4e15c868795a6)) (q (w 0x107c21c8a6b0b79 0x1234536840315f2 0x100c51a86bf09ce 0x28d629585f68d7f) (w 0x20a2580c0270781 0x1f8c35f8ac31536 0x173c30144038806 0x127a54dc4030d7f))) (q (q (w 0x2c1640d8ac386ee 0x2954583c37315e9 0x40c24c4b09862a 0x1a9e353830c9617) (w 0x2c362e184dd0b75 0x1d1c38088eb09fa 0x1d543ad87570e96 0x184c30885190c26)) (q (w 0x23dc2f7475b9052 0x2c3e0a2848891ef 0x159c3a581d914b1 0x17a446d871f0e92) (w 0x16ec37c85c30e9e 0x1f8440a84dd09ca 0x184c2a185a1103e 0x20941e788210a32)))) (q (q (q (w 0x146430986fe8acf 0x20941e784b91042 0x2bd41f1872e8dff 0xf8e410861306e6) (w 0x205c18f85670dfd 0xe2441089d907c6 0x206440d8829104a 0x230a1f1cac314da)) (q (w 0xf141f98567954e 0x1d6c22e86ff89b6 0xbea397c8290c26 0xc7c39747498cf6) (w 0xf8c40e8b09102e 0x2084561881914da 0xf8e4128a9b062a 0x17a2397c1d9123d))) (q (q (w 0x66c294475b91c6 0x14fa46dc4fd0a06 0xbbc3a448e387e2 0x1a3415c81030f8a) (w 0x1d843ab869d0d26 0xb3440986110eaa 0x18240db82bf0c2a 0x296c2ac881d14e2)) (q (w 0x20a429f83e1072e 0xf8c18a84030d7e 0x3d456a881287c7 0xf8c582468d8206) (w 0xb9c40843e3862a 0x1bd437147499026 0x204c17587c48dc7 0x1d5e06a82768eab)))))))) (q (q (q (q (q (q (q (w 0x208252ccad11041 0xf8a2b3c8250ace 0x100c30143e38baa 0x3e43aa43e387c6) (w 0x1a1c15b475581ea 0x29c6544881c8d0f 0x155c2aa80570705 0x2084396882495a3)) (q (w 0x1c064dd870095ab 0x180a4ddc91314d9 0x2a2c24b4b058baa 0xc7c1d64a8b8c22) (w 0x2c4e18f88ba9623 0x2c5616181df0391 0x2c5e26d85f315e5 0x155402b8b150c11))) (q (q (w 0xf8c4cc84e70b82 0x17a21f1c7e30806 0x20a457989d90a2e 0x2c6629585968fc7) (w 0x25ba58dc98308a5 0x1ac0974b1d8532 0x1bfe26186fe963f 0x4ba590c2b91025)) (q (w 0x2bfa4d3c06b134e 0x184c4144b2388ba 0x1ac3b54b258d7e 0x13a60b384e8964f) (w 0x63a121c1650485 0x59c276418f82c2 0x7260b181c889db 0x7320e5c1630395)))) (q (q (q (w 0x5840c841cd82c6 0x9160b282448323 0x8fa120c1650481 0x59449d423f82ca) (w 0x28be03d8a2e9277 0x6fa58ac1651629 0x184c47541bf82b6 0x1496278852491d7)) (q (w 0x23a22e5c4f50b95 0xc0419548e98c3a 0xdbe181836e8657 0xdaa1b6c30306d9) (w 0x13c4293436b8606 0x14a627885288a4f 0x6022e6c4f50b99 0x13cc2b4418182b2))) (q (q (w 0x106618284188ad3 0x105a20ac3050829 0x56c0de4417860a 0x60e0ac8182837b) (w 0xc9a194c3010651 0x57c27143278602 0x13860af84e089c7 0x24e2272c15f09c9)) (q (w 0x18544f84939897e 0x233626288cc93e3 0x24b2495c6191255 0x5741174b29897e) (w 0x2ace1818ab2845f 0x2a3a551c4bb1545 0x132c4764a8f8606 0x2a1e1828a8691db))))) (q (q (q (q (w 0x269a47dc4bf11f5 0x11a457549a78996 0x24c630b893095d7 0x2314c6290001) (w 0x188c000462b8c56 0x631280008c47 0x5aa312c65702d5 0x196c0b546578cb2)) (q (w 0x196e32e816a8cb3 0x9620b5c65f02d5 0x1a8418642598cf2 0xc36352830c8cbb) (w 0x18421a3c6b1068d 0x1d4c12c46118ec2 0xd1e3a5834684b3 0x1912321c6f50c85))) (q (q (w 0x1d3c37c46458d3a 0x19e63a786aa8cbf 0x198a31fc74f0c7d 0x1d3c33546638e9e) (w 0x1a763a886b48cd7 0x195a311c7510c45 0x1d4432e46578ea2 0x1a863a2870c8cbb)) (q (w 0x1962000c7450001 0x1d1435146598e8a 0x199e39286668d47 0x196a352c7250e1d) (w 0x1c94186465b8e4a 0x1aae37586ce861b 0x1a9a314c6eb0c51 0x1a4433846a78dd6)))) (q (q (q (w 0x18ae348862a8ce3 0x3a0b0c161001d 0x59c007417182e2 0x58e0b1800e82cf) (w 0x3a0b2c165001d 0x1f0c007416f82de 0x1ac63ff800e8d23 0x3a35ac80b001d)) (q (w 0x203c00746cf900e 0x3e401800e8dd7 0x5e2003c00702f1 0x340bc400b8016) (w 0x5e618384e2801b 0x1392270c30709c1 0x13bc0bc44e3860e 0x138627784e082f3))) (q (q (w 0x24da271c4ef09c5 0xe7451144e58356 0x1be626489028deb 0x2b02386c6131185) (w 0x26cc27e470f8992 0xc5421c86028e4b 0x2b523a2c40307c6 0x145c2fb882911c6)) (q (w 0x28dc22984fd08ba 0x16f426e895f12f6 0xf8c3a284050806 0x2c8c26d474b9042) (w 0x1d2c2d98555072e 0xf8c3a284050806 0x11ac23086a68e97 0x136a3a7c45308c3)))))) (q (q (q (q (q (w 0x14fc2cb86030be6 0x1d2c592882507e2 0x2c2405b8817063e 0x100c53688190846) (w 0x1d14189882107c6 0x1d4614188108e97 0x180a3a9cb1b11d5 0x1d2c1bb85550b66)) (q (w 0x1d163a283e30806 0x17ec0c682c71275 0x28b419989150a2a 0x10e41c181630b7a) (w 0xc5420d841f086e 0x2dc211474b80ae 0x1ac3aa891c8ec3 0x1dac3e287a70e9a))) (q (q (w 0x53c0a2814b0bd2 0x130c57984890a2e 0x2c5c414845d102e 0x136c3b085bd0b86) (w 0x206c1b983970626 0xf8c4cc874b06ee 0x1d1420184e70aaa 0x1d5630b88288e9b)) (q (w 0x1d343b085bd162e 0xc4c1bb839706e6 0x15544cc83e30e96 0x100e3a2840309ce) (w 0x205c3a2c3631621 0x1d3650f85888e97 0x2bf441487c38a32 0x255c15b47ff904a)))) (q (q (q (w 0xf141f5874a9007 0x100c27485ba8e97 0x202e18a85d5100f 0x1ffa407c2f50bd5) (w 0x2a944a786330e96 0x206421c84031046 0x1d2e1e28821062a 0x2bf43ffcadb0c05)) (q (w 0x136c3a586171052 0x29b421c84371036 0x2b723a5c3151016 0xc543a5880b8836) (w 0x5923a5c40309d2 0x2a0a0b2c00b000e 0x5043c487c50206 0x1f0c41248c38296))) (q (q (w 0xbea3e1c3c507e2 0x1d842de48eb85a6 0xc4c20184e90ec3 0x2a32403c8070e96) (w 0x15dc301490386c6 0x205a49bc825123b 0xfc41ef88250dfe 0x1d2c410882909b6)) (q (w 0x296426188168dff 0xbfa4d9c3f107be 0x29b452c4a238532 0x15dc29f4a8d88ba) (w 0x1d2c4d98a8d1583 0x1bfc22e88290b86 0x201c2e7881b100e 0x26ce553858c8dff))))) (q (q (q (q (w 0x1f14546c2ef1021 0x2a9e22b80c70192 0x238a56ac8ef0db6 0x20a430988250aee) (w 0x1bfc2e788e38e96 0x2c743c446ff900e 0xb14090811b028a 0x2cc4148609059a)) (q (w 0x173c2dd85c30b82 0xe641cb84db08ba 0x12842dd849f06f2 0xde425142c589d2) (w 0xe5c16484a286f3 0x35455c8456900f 0x117424481450f8a 0x204440384db0cf6))) (q (q (w 0x1d2c189821d0472 0x20a437f8819080a 0x204448d87528473 0x209440b82e7063e) (w 0x1d4e41083f107be 0x201e2f6898308ad 0xb9c408867b01aa 0x117424481450f8a)) (q (w 0x16f42e1875309b6 0x101418984e90472 0x100c3a582c51032 0x258211cc8290dfe) (w 0x8e44db8a67022a 0xada11cc6ff0e96 0x1e9c3a9c2d301e6 0x12240a2814b0f8a)))) (q (q (q (w 0x16f43e1821d09b6 0x1c9c414831309d2 0x204c3ac895711ea 0x2084201874b0472) (w 0xfcc1f885668473 0x2bd22b3c4db078a 0xfc440b87c386e2 0x11742298a59063e)) (q (w 0x1b6c11c85c30ace 0x208440c840511de 0x20a43a586ff058a 0x2c3c26d42398806) (w 0x8e44db8a6707be 0x1f1211cc74b0626 0x3b418f8137134e 0xf7c3b584a3102e))) (q (q (w 0x136c1e283f3072e 0x2c0c40b45679042 0x28bc1de491b87be 0x31c40b87c506e2) (w 0x114c22b8317063e 0x1f0a48dc91b0ebe 0x1e2448d8a6707be 0x8e42b3845d08fe)) (q (w 0xb1420284211032 0x1d2c37f84031042 0x2092162c8e30473 0x159e1ce83f1164a) (w 0x24da37fc5cf0b75 0x8e416285cf0c36 0x200c32642398e96 0x1d2e07a86f8858b))))))) (q (q (q (q (q (q (w 0x200e2de84390b81 0x238e1d989a5025d 0xe1a48dc12f0f89 0x24de1e083bb00a2) (w 0x180a4c1c1050379 0x2a9438d8ab99452 0x206c2ea836309ba 0xc5441183a3152e)) (q (w 0x2ac5354afd8806 0x230a535c5bf0886 0xb9414c82fb118e 0xaf40f4825d1026) (w 0x20a43018607059a 0x11dc52088190f12 0x230e2df831514d6 0x8fc17781210235))) (q (q (w 0xb24059860704ba 0x230c40d84a1137a 0x175457e88170b7e 0x230e18a8add062a) (w 0x19dc33789830c3d 0xc640ea83950d4e 0x125424d803f0642 0xebc1d685490a9e)) (q (w 0x23bc4a7871b0dc6 0x1f8440a881f154a 0x7a42be498386c6 0x180c57ec60714d7) (w 0x3dc07e8af69607 0x1bec190803d0c52 0x5e41d783ad0936 0x23bc4c1894f0dc6)))) (q (q (q (w 0xd8c3f08815154a 0x208c2d0881701ef 0xf1440c842709ee 0x28b45814af789b6) (w 0x10dc21c881b15ee 0xc5446184050836 0x1282461c4030472 0x29b44db8af7826e)) (q (w 0x2c2420d8a6c9613 0x1632461c3151186 0xf141f68b119172 0x34c066862a962f) (w 0x174451a4b1b8262 0xc8418c869e9647 0xff459383ae964b 0x13742a44b27878a))) (q (q (w 0x2cb64c482fe9657 0x6843164b2f8532 0x2cce5378b2c9663 0x145c17f88d90bdd) (w 0x2cd62cd859703fe 0x1b42599c2ef1665 0x1c4e24b378c56 0x16fa59cc00b001a)) (q (w 0x1e9a59dc21d080a 0x50407b8495095e 0x19c18c87c5150e 0xebc1d6806b0032) (w 0x23bc1b1899b0d82 0xf7c3b588170eb2 0x207c26d83c507e6 0x19e41183890fc2))))) (q (q (q (q (w 0xb5416b829713d9 0xbfc00a8065019a 0x1a4c097812d05fa 0x28cc47788f50c6a) (w 0x78c17382e481ef 0x18242cd867b0bae 0x3dc2bb8b350c06 0x1f143d3876b01ea)) (q (w 0x13640a2814b029e 0x20a4033845d0912 0x16843f08815103e 0x100c189823909ee) (w 0x2aea033c8191186 0x2cca346c0c70d1a 0x1a343e281471172 0x209426d847f0f12))) (q (q (w 0x1afc3038577073a 0x230c40c80670b9e 0x1a3607a8a8280cf 0x27c1248523045d) (w 0x115c48585e904de 0x23bc36d88f50e8e 0x1ac06a88d4845f 0xb9c3e288110cf6)) (q (w 0x179c1174523822a 0x170c16682b705f2 0x163c2b186030c12 0x255c34987270b1a) (w 0x148c409875911ea 0x208c2d0881f1172 0x1dac033881b0806 0x205c202881901da)))) (q (q (q (w 0xf7c24f84a3104a 0xfcc1cb839d07e2 0x230c033881b078a 0x28cc4c5422f9052) (w 0x128c1cc860885f3 0x3dc17c80ed059a 0x14bc0f182188a47 0x15dc2cb859b0c12)) (q (w 0x1e9c3b585231667 0x5140a5814f0f8a 0x205440f88190912 0x20a418982390fc2) (w 0x19c40d822f09b6 0x1014250422f9186 0x2a0a59ec0ed0a47 0x51c17c4b3f91e2))) (q (q (w 0x1e240768b3f0f8a 0x128c26d82cd08fe 0x15dc1cc839d0c0e 0x8bc40c86bf0b9e) (w 0x19e46180671036 0x28ba117c3df14cd 0xdc41df849f0842 0x29b411789b714ce)) (q (w 0x2c0a033c8c300ce 0x8be18a85d50806 0x1d54201c4751645 0x8e40338315045e) (w 0x230e30d8066845f 0x20944cac52b1329 0x8e430b88291186 0x19e033822f0ace)))))) (q (q (q (q (q (w 0x1264117c413151d 0xeb211cc4c3092e 0x1a6c17d4567862e 0x201e06488069187) (w 0x1f143c480f5167d 0x1c1637187049683 0x125a5a1c98905f5 0xcdc1e04b458dbe)) (q (w 0xe1c5a3c0510006 0xbfa5a5caf51693 0xa6406384570da6 0x22e43c487c508da) (w 0x1b4e0a6814b0282 0x245437d83170e9d 0x1b6c2d584dd09c2 0x13dc3ac88ef13e6))) (q (q (w 0x51c0a78b408e9f 0x11ac2294b418802 0x33406983ab151e 0x1b6c31a8abb025e) (w 0x1d644cd849b11de 0x2d3621c860688d7 0x262a55fc229157d 0x2cbc3c44b4f859a)) (q (w 0x2d4651282f8965f 0x1e9c5a083ed162e 0x1c9c412840d0da6 0x2064033882711ea) (w 0x2c5a369c82909b6 0x1a4c39382fd144a 0x2d061f688b911ea 0x5825a9c0c908ad)))) (q (q (q (w 0xa3c4034b55804e 0x181c1668b42900f 0x10f45abc7890532 0xc543698b5988ee) (w 0x170c2d546d39052 0x1a9c3884b5b89ba 0x1e9c07a846a96bb 0x11ae0a2814b0f8a)) (q (w 0x1f8440f846d0f12 0x1f8440f846a96bf 0xbec50385ec88d7 0x1b744c0869b0e8e) (w 0x1e2414c8aa716c3 0x205c2068b5f08d6 0x1ac3294aa7945a 0x195c38585248ca7))) (q (q (w 0x109c553881896bf 0x2a9e0338827062a 0x114c2a4871b0db1 0x10341b1831f09be) (w 0x1b4c5ac8aa696c7 0x128a369c829062a 0x18c4934aa7822a 0x128407680f6924f)) (q (w 0x1dac3f08815103e 0x1a5c3198b1681ef 0x180c166855f05fa 0x1e9c07b84390c0e) (w 0x52c45c84010f8a 0x11b43c4814f028a 0x115a07bc825062a 0x3b4250840516c2))))) (q (q (q (q (w 0x1e240638299167e 0x10040a3814f0f8a 0x3de26d881901ee 0x136c07b8b411049) (w 0x13457889c481ef 0x3dc414449d893a 0x2c9a07bc6d31036 0x1ac0978651129e)) (q (w 0x1e242368b1c967f 0xff459f876a963b 0x1f140a28b1c967f 0x180c16685c3167e) (w 0xd74076856b0c12 0x205c24f84a1152e 0x1f1258ec4db145a 0x3b45ab81450ca6))) (q (q (w 0x23bc3608b26967f 0x2d5c40b81450f8a 0x10e459f84a306ba 0x28b440b8315163a) (w 0x206426d83fd0ed6 0x1b4c40d882901ee 0x3de414831516b2 0x1a5c3198a1f162d)) (q (w 0x1dac412829911ba 0x5140a38a2d0f12 0x2c2421c89b714ce 0x1c5455c46d389b6) (w 0xbec4b785a50d26 0x20a414c82d30d0a 0x1e9c1ae8067104e 0x45408488231026)))) (q (q (q (w 0x12844dd878901da 0x29b44db8a67093e 0x117421b8477087a 0x20a418a80f70da6) (w 0x44c08889c481ef 0x26ee20688188da7 0x15cc50fc2631671 0x29f42fd86030c0e)) (q (w 0x3dc23a8ab98bb2 0x2b6c5354b09862a 0x136c2ec86030c0e 0x2c2418a80f708ea) (w 0x18ac357832881ef 0x2c262ec8b0294d7 0x128a58bc0ed0941 0x1be45664b1d81da))) (q (q (w 0x17643014acd9506 0x10141ae849e964f 0x22e45118788967f 0x9a43044a238296) (w 0xe7450d89869683 0x261e03380f70626 0x136a5abc2690bbd 0x5345114987930e)) (q (w 0x1b8639b86e09447 0x18225acc5170b2d 0x2a1a5abc60316ae 0x22ec1d78321007e) (w 0x207c1b189830a9e 0x1d6438b83cf0fc2 0xbf24c1c8ef0d82 0x2d9e2cc8b6583fe))))))))) (q (q (q (q (q (q (q (q (w 0xadc22981051649 0x200c2dd821d080a 0x152418a81bb09ba 0x15dc40982cd0a9a) (w 0x180c56c86070abe 0x205440f84ab0866 0x2da61b185c30fc2 0x2dae2a481d50ad1)) (q (w 0x1a8c26e87210a9e 0x101c1e583c70b76 0x2da424a84d1080a 0x25ec4cd87171296) (w 0x257c3ac88ef0c6e 0x205440f83630c22 0x135a203c5c30afe 0xf145b386991296))) (q (q (w 0xb8c59c852f0b2e 0x180c30485d7059a 0x2da625687a70aee 0x134256bcad70c11) (w 0x252c2298495074a 0x1d64477897b1336 0x641954b6d92be 0xf3c1d788bb16df)) (q (w 0x2dce037869e96e3 0x20425bac1a30a49 0x2dde17788130452 0x208c1b184df0a91) (w 0x2db25bcc55f0ad6 0x18ac3574b6d881a 0x2dc4209803d0032 0x125424c88bb075e)))) (q (q (q (w 0x18b43914b71879e 0x85c10a8b3896f7 0x2dfe5308b5696fb 0x2dba5c0ca9f0935) (w 0x19741d783ad0d5a 0x24c25b7c471099e 0x1e9c3c481491172 0x135426b84ad08e6)) (q (w 0xf3c47788f51296 0x5411c4b839052 0x1f1407a8abb025e 0x1dac0a481430f4e) (w 0x1f8440f84d507a2 0x2e16296850a8473 0x11bc23982390f11 0x252c371863508e2))) (q (q (w 0x8e6544882911de 0x2de4411836316dd 0x12ac40a881f0ad6 0x2ca25b7c4670952) (w 0x204c3b587c500d6 0x1e9c56b8149027a 0x20a42398789095a 0x18d4360871716de)) (q (w 0x8e441488ef0eb2 0x1e22594cb83104a 0xf443b58149155a 0x23bc4a584d7078a) (w 0x257c34d88d71052 0x8e425687a70c22 0x8e65948b83104a 0x2ca61a683490b2d))))) (q (q (q (q (w 0x2dbe2cd83530b31 0xeca5bcc9d91511 0x2e0e1908459002a 0x15525c3c8e11045) (w 0x9442e54b8989ce 0x61c2894b8b8bde 0x2e2e5c585e8971b 0x22ea5c7c1490f11)) (q (w 0x2e1a5c8c453091e 0x209c41081791306 0x205440f86a70df6 0x1cfc5c58517063e) (w 0x2e4418b8319061a 0x23bc4bd88d70d82 0x12ac40a881f12be 0x101c3f149838952))) (q (q (w 0x5e437d86a70672 0x208c1b1854909ba 0x205440f855f0ad6 0x209c25484ab0746) (w 0x20644c188251042 0x20a411c8b7913b2 0x1d6438b895f11ae 0x19ec5948b8c880f)) (q (w 0x2ce448583150a5e 0xb8c17085c30baa 0x1e9c20386090c06 0x20844138b69095a) (w 0x276440c8983104a 0x101e414823916f2 0x157c2b5854d1045 0x2b5c1668b208fc7)))) (q (q (q (w 0x2a1c01f87e30c12 0x2e0c1d683b30796 0x1b04229848f0922 0x23bc31b897b0e2e) (w 0xc7c308895f0eb2 0x20644c18825080e 0x12ac41487e1103e 0x8e64ec823916f2)) (q (w 0x2a5a203c5d70b79 0xe8c4c1c56b0aee 0x4c13881809643 0xec428085ef0332) (w 0xc341e5851f068e 0x28dc40a881f0cce 0x2c8440d419991ae 0x257c4bd8453080a))) (q (q (w 0xe341d64271863e 0x2df41ff43478722 0xc4418985970b32 0x9a42f4851716ae) (w 0x20a430486030b86 0x10400a862a8ccf 0x199a590c3b1075a 0x1b3420c86678b42)) (q (w 0x28413883470332 0x1b0422984590856 0x257c477897b11ae 0x133441483a3063e) (w 0x6664ec88190472 0x5a40d185cb1215 0x1c2c3a08b8b0a4a 0x257c46b865d0d4e)))))) (q (q (q (q (q (w 0xe94595850a82d3 0xc54229852d062e 0x207c0b484270856 0x25ec410857f102a) (w 0x9c63ac871712be 0x91c16b829702d5 0x85c59c82fd05fe 0xe963f0881f03fe)) (q (w 0x74415a85a50a95 0x204c17e82970416 0x170c30382cd05b6 0x14bc2f485ef1672) (w 0x12d41d2859d0a2e 0x1a8c35386730dce 0x15fc40a881f0cba 0xc5c28543a58ed6))) (q (q (w 0xc54229852d0a4b 0x13b41d284270856 0x15dc41182710b42 0x1a6c41085790ad6) (w 0x235c4bd86110c6e 0x157c3ac871712be 0x28420c4271878a 0x9c21d2c45308b2)) (q (w 0x20a41e583c707a2 0x6644ec88190472 0x106459086d084e3 0x169622984590142) (w 0x252c4ec827109ad 0xc642d2427191de 0x207c0b445a58796 0x23bc36085a50afe)))) (q (q (q (w 0x20543f0895f12f6 0x5a41c884d682d3 0xe8c33388ef1296 0x206411c84cd1052) (w 0x257c46b819913b2 0x69459c416984e2 0x166417182e10a26 0x17a430483170a2e)) (q (w 0x10ac21987a708a6 0x235c13881690962 0x2064414895f12f6 0x5a60cc882113b2) (w 0x66618a841b07c5 0x8e62f48b750bd9 0x2ce2138c65d0e16 0x1b9c25a45a585c2))) (q (q (w 0xf3c47f45cb8d46 0x27640b488250ccf 0x16ac053841482d3 0xddc2aa40a78b5a) (w 0x1041b74b2b8ada 0x135a1b7c3b1075a 0xe543974b75879e 0x1464397c5890b1e)) (q (w 0xe541c6854896fb 0x1a863508720970f 0x2a22390c62d0e25 0x14320b4c9d902d2) (w 0x13f25c6c515069a 0x1b434f4b5996b2 0xd441aa89409723 0x2e5634982fe9727))))) (q (q (q (q (w 0x2e5e25180b50849 0x2b0e18983771586 0x108a5ccc5470569 0x114a5cdc3830012) (w 0xfc407b4b9d863e 0x16ba5cfc4db07ee 0x2e8e2508ba1880a 0x127a5d2c35d0945)) (q (w 0x2e9e1cc8b97972e 0x2c7a5d4c31316ae 0x1f143b580f5168a 0x5140a787a7095e) (w 0x1224206814b08d6 0x3dc18988291032 0x2d5a235c169103a 0x261a257c3130aee))) (q (q (w 0x3dc5d4881b08d6 0x11ae4138169103a 0x261e55286331621 0x136c41283c507f2) (w 0x20745ab855f173e 0x2c46235831102d2 0x2405a83850945 0xbea1c2ca97084a)) (q (w 0x2d164858a07940e 0x2ea6308869b0532 0x11f43c48bab9052 0x20745888bad88ba) (w 0x2ce2235c46b02d2 0x11745d54b1185ba 0x19c5d68b9e9757 0x2ebe0b4881d08d6)))) (q (q (q (w 0xf141fc8b51130d 0x2094235806709b6 0x2eb40b4881d175e 0x5a440e846b00ce) (w 0x11ae5d4878882d3 0x6fa5a8c28505f5 0x17f232cc6590cda 0x4240d684a3117e)) (q (w 0x176c0f182e51672 0x18242cb85990bb2 0xbac2b58a090a56 0x16bc2988a4c8cdb) (w 0x128453a8405062a 0xadc16987a6949b 0x2ae452680ed0212 0x255c4a584d708ba))) (q (q (w 0x257c3ac88ef0e6e 0x8a43368825079e 0xbac17788131022 0x2dba336c1690f8a) (w 0xb341bb831516ca 0x282430485550bb2 0x1acc33b4a4d8ad6 0xc7c1c68a7586de)) (q (w 0x10bc1e78b1308ca 0x8a416982b696cb 0xbac17788131022 0x135c5b288189753) (w 0x293441283cf09aa 0x18444a7894b0d36 0x20842758aa511de 0x209c40a881f0cda))))))) (q (q (q (q (q (q (w 0x19b60b485431036 0xf3c41285351281 0x19b440e4bad878a 0x2d765ae85268cdb) (w 0x273c5d7c02f031d 0x14ac286850b05de 0x170c48e8a969763 0x2ece2d885ad080a)) (q (w 0x28525bbc2eb16ed 0x1284251840506ba 0x1cdc5bb8bb2942b 0x2ec441084df12be) (w 0xe8c1e283cf104a 0x142a5d8c1691046 0x16b25d7c50d175e 0x18242e182cd1732))) (q (q (w 0x20942c4855f0c06 0x204c5d785170a56 0xbac1778b770eba 0x18cc4a584d708ba) (w 0x2a94477873712ae 0x5a4413895f0eb2 0x4245d487a69733 0x255c38b8a1501da)) (q (w 0x137c4af87590e6e 0x209c5d88b991042 0x207440d882309da 0x17ea084c66d0f8a) (w 0x9fc5d7466d88ba 0x2e66286875d0bfa 0x142c286802f14e6 0x1044066845a9763)))) (q (q (q (w 0xf2c1e38b909767 0x114c1d683b30812 0x2e0e18f8b831766 0x150c26b8b6509a9) (w 0x23bc4a58aa5129e 0x14c0e44b65879e 0x2ed6298850a9723 0x2ede285834b15e5)) (q (w 0x2ee624084790629 0xecc22f806d16e5 0xf2c18f8bb31706 0xb2c5c84b73878e) (w 0x78c0d68b388597 0x18242cc85db0bfa 0x2e0e2b58a090a56 0x14c45d88b5b0bed))) (q (q (w 0xddc1d68315088e 0x2e5c26b83a306ba 0xf3c55c88271032 0x18225adcb83104a) (w 0x2ce25c8c57313b6 0x17dc2fe85db0546 0x11943c4872f0a2e 0x135426b842f08d2)) (q (w 0x2d6a5d8c815103e 0x23bc39b894f1296 0x2d6e0b4895f154a 0x135a5ddc45d0ccd) (w 0x7fc1e2896392c6 0x18242cc8597059a 0x2ef622e856b0a56 0x2ef45dfcbbb1049))))) (q (q (q (q (w 0x15725adc16916b6 0x2062165cb910596 0x209440a881f16ca 0x206c308869b149a) (w 0x2d6c41084eb02d2 0x2d72526c81b103a 0x16341a28b5b8342 0x42c2504b5d8b12)) (q (w 0x2f062958b9896cb 0x1b6c3608b730759 0x3b45664b73863e 0x10145b9835d094a) (w 0x17f42fb85c30b56 0x207c18f84fd0a2e 0x206431a87e1102a 0x1cdc51b88ef02d2))) (q (q (w 0x2b3641084df12be 0x2ac25e0c1691782 0xb7445d8813089a 0x176c5cb8b3906ba) (w 0x180c30485cb0bb2 0x14cc2c4855f0ac2 0x206c40a881f0a2e 0x2064232842f079e)) (q (w 0x15ec52f82fa9787 0xa8c2ec8b39070a 0x17f42fb828504ca 0x208c08483a31786) (w 0x11a43c481691036 0x1c9c349881d1032 0x135447786c10c6a 0x2f0441283cf09ae)))) (q (q (q (w 0x209c40d810909da 0x293441188f50dda 0x20744138acd103a 0x206c52688230212) (w 0x2f062958bb6959b 0x1d3628b85f30e99 0x2f0e2ed829b0bf1 0x5a41d18bc1177d)) (q (w 0x6043148668977f 0x11641b3819b0036 0x13f42818bb30e1e 0x205440f831f16e6) (w 0x66e36d84df0fc2 0x20625b9c42b0d51 0x23bc4af8a370336 0x2b3422e8bbf1042))) (q (q (w 0x13b4084881d104e 0x2ad2084ca4d1046 0xb74304419b86ee 0x181a55ac573149b) (w 0x2042566c5db05b6 0xa8c14e878915d6 0xb2e16584a295d7 0x2e5a575caeb1671)) (q (w 0x3dc1d6831106ba 0x2efe40c8ac3063e 0x1b4037862b0d71 0xc7c5d983b106de) (w 0x2f1633581bc86df 0x2b0c40d4bc78c4a 0x5140d382a49793 0x2a443e285fd05de)))))) (q (q (q (q (q (w 0x180c410806b0bb6 0x1b042af8bbf075e 0x2e5c1ae88ef130e 0xc445cf8825078a) (w 0x3dc1fc876b06a6 0x206c0b484db1792 0xe5c5cb49878212 0x206c26d8313173f)) (q (w 0x1cdc2d54bbf8212 0xc441c24bc992be 0x261c5df80f71797 0x261e40d81090746) (w 0x31c0968b3d08ad 0x145c2854bbf8f8a 0xbe452e82fc979b 0x17cc1668bbf028e))) (q (q (w 0x22fc1cc86030c12 0x1a4c31a86db172e 0x20643c488f511de 0x1174520847508fe) (w 0x5a440d8109130e 0xbe656f88248213 0xc841e78b2108b5 0x28c51a8a8f104a)) (q (w 0x13842d585b10b86 0x1aa420687e109ee 0x207c1af86a70df6 0x1d7459c4987902a) (w 0x15cc171860894bb 0x12b43d38bb1177f 0x2e0c41283cf0a86 0x119422f89869707)))) (q (q (q (w 0x2e0c5b68497092a 0x1b0436d86e30e6e 0x23bc4af86ed0e4e 0x4240b4840d11ea) (w 0x261e40e8543104e 0x16ac59c84dd0eb9 0x16925b6c5c30bb6 0x20622d2c60714fa)) (q (w 0xa7459c4987930e 0x162428b85fd1786 0x17f25c1c55f0ae6 0x6b42fe4bcf853a) (w 0x2f462b585370b32 0x5ac12589f70b59 0x17f4142820305f6 0x162440886a70a2e))) (q (q (w 0x157c5c1851b0b1a 0x64c3f08815103e 0xae228dcbd1104a 0xd94249866b037e) (w 0xc6c45b88bb0e3e 0x17f428b872f0b12 0xbec17e82850406 0x12a42558815103e)) (q (w 0x182440982cd079e 0x20941e7851b15ae 0x170c2ed8b3917a2 0x12b43d38bbf0b4a) (w 0x20742a184ab0952 0x23d4393869302d2 0x1cdc31888ef0d82 0x4243ac895712be))))) (q (q (q (q (w 0x146e4c38821104e 0x774335c5db1671 0x155c1cb859b1412 0x15ac5e8855515a2) (w 0x23d4376851b05f2 0xe8c40e898709d6 0xbe6084848d02d2 0x146e188831301ed)) (q (w 0x16ac0ef84dd0aad 0x182430185c316da 0x2b42397c0f70ae2 0x2db42d5857309ba) (w 0xc3c29885f70b86 0xe8c4af87370e5e 0x10340b482f9091a 0x2042397c109104e))) (q (q (w 0xa6c4c3c7890192 0x27de2ed85fb0542 0x15cc07b853b1671 0x9cc3a8453b8ae2) (w 0x170c2fa85af043a 0x14ec301817b0176 0x145c280840d13ee 0xa7415189868177)) (q (w 0x3e41ae849a84e7 0x77c3d388130ab6 0x15cc3048bbf156a 0x27dc2fe82731672) (w 0x1cdc22d80bb081a 0x257c36d86e3146e 0x2084275831f11de 0x209c084840d0e5e)))) (q (q (q (w 0x2ee40c816905f2 0xbe617082e31671 0x140625687a70c12 0x2ba4206833d16e1) (w 0x16242af85011206 0x14cc41283cf1176 0x1f8440a84f70a56 0x145c40e836302d2)) (q (w 0x1b8c36088f50e4e 0x42405d882311de 0x104c315453b904e 0x1aa44098b810376) (w 0x207c25584a915ae 0x157c2a787e1102a 0xc7c40c455b8a92 0x208426f84fd0e5f))) (q (q (w 0x209c4af8a370a76 0x14ee28b80bb1046 0x2d6a3a8c57914b9 0x22ec2c68589067e) (w 0x157c3a88825079e 0x13dc2f08815103e 0x142c1e285668ea3 0x69c28845678b2e)) (q (w 0x209445d83170a02 0x17f42ed87510ace 0x140625484ab0bee 0x16b4288c2ab05f5) (w 0x17dc2fe85c3050a 0x153c2af8ad71026 0x140441084df0a92 0x1c9c36087370e2e)))))))) (q (q (q (q (q (q (q (w 0x23bc4af87590d26 0xd8c276882711ea 0x207408480bb1046 0x240a280c53b02d2) (w 0x2ec41188271376 0x22e2280c5010212 0x2b842c784db07e6 0x23d4393850101ee)) (q (w 0x145c2958531104a 0x2ec2768b9902d2 0x1a842b4450182d2 0xe4c2c081d511b6) (w 0x13f42a4854f0686 0x1b0451b8717075a 0x1cbc477895f0eb2 0xd8c280882109be))) (q (q (w 0x178440f80bb1046 0x2ee413810902d2 0x1e9a117c40b045d 0x1832280c4ad177e) (w 0x157c3d3853b85f2 0xf3c5748589095a 0x14cc47a88250e4e 0x42428b85f30a56)) (q (w 0x159e0b480bb08ba 0x2092350cbbb0175 0x2ec0b486a1177a 0x2ec1d18bb68d43) (w 0x159e35084ed0ace 0x2072350c3c50b39 0x15c430145678ace 0x1d462068b9c8e5f)))) (q (q (q (w 0x208447786db1032 0x209c084845d0ace 0x117453845678176 0x1e2422e8ad49207) (w 0x159c40c840d08fe 0x42441380bb02d2 0x42639b895e8177 0x2eba2b3c4e7176d)) (q (w 0x14c454d49878eba 0x181c17c87a693ef 0xb2411f4a5d895a 0x96c059827d15ab) (w 0x4b2570c5f90b7e 0xe6424f4ae9818a 0xf3c378874c96b7 0x1bc622e852b104a))) (q (q (w 0x181c2b9826315d5 0x159c410831f0d7e 0x2a6c1aa8bad0bf2 0x173c40e83a31032) (w 0x115a2b3c0bb02d2 0x25b44c082771676 0xa7440882fb0d26 0xa141318b3904e6)) (q (w 0xb340f486f10bf2 0x117440e86bf0c0e 0x5a405d88190b9e 0x16ec2028afe84e7) (w 0x9cc41084e9063e 0x11742e785671032 0x1812139c1690176 0x98c58845678af2))))) (q (q (q (q (w 0xc542bb86be8de3 0x287a54dc41b0e9b 0x17ec35f860703d2 0x2ec13985cf14fa) (w 0x1d842dd427382d2 0x173c51d85f68ec3 0x2ec139806708f6 0x13c0e440bb82d2)) (q (w 0x40c07c813e82d3 0x244c21b8b96827f 0xeec1a58af484e7 0x28ee21b8912943f) (w 0x28be0318a2f1235 0xc52575c371172d 0x1b4c48d4b1186e6 0x114c20284a701da))) (q (q (w 0xefc578831700c6 0x7840e444a78776 0x82c32b86729237 0x19ce2ec853c8417) (w 0x19ca59dcab90629 0x10e418a46738622 0x1d403989c496db 0x19dc359836c96e3)) (q (w 0x1acc1c584d48d67 0x11440a881f0a86 0x187c06b8a8c8d67 0x116c58d809d0f8a) (w 0xeec1df831700c6 0x2ec40b87e1102a 0x145c19284fc813b 0x170c05185f70c3e)))) (q (q (q (w 0x2a3626f85ab0b62 0x16ac2d8824d0b99 0x2e062ec83149637 0x20941f08a3507ce) (w 0x208458d854516ba 0x1cfc04e83c5151a 0xd8433b86a9061a 0x205440f86b31046)) (q (w 0x178405d88170fc2 0x1c9c376845f08ca 0x28dc36d863511ea 0xd74544895f0e6e) (w 0x1b8c24a8497008a 0x276413840d11de 0x1cfc37d84e11635 0x2062186c30d0d4e))) (q (q (w 0x276481881d013a 0x244a359cab9172d 0xdec3594a8d8872 0x2d4e2348b528d67) (w 0x205a13fc27f031d 0x27440d80bb0d66 0xa7c4c346b39206 0x2c2418a49878bfa)) (q (w 0x2e0e1898aea96bb 0x2e64298852b16ba 0x205c3598b9989da 0x27440d89030176) (w 0xb2e1bd82ca8d67 0x2c9c18a4b9d89d6 0x2eee16682fc975b 0x1a4c57686050b0a)))))) (q (q (q (q (q (w 0x10c0994bbd8abe 0x2ddc354862b0f8a 0x16b4204841108a2 0x15845de85c30b56) (w 0x157c5d68535104a 0xdc403185490a9e 0xc741dd83c106ba 0x145c27e8317064a)) (q (w 0x205c3f08815103e 0x23bc31a84df0176 0x1c5c4af8737146e 0x27b2099c8f50eb2) (w 0x23cc0bf817d007a 0x1f1406a8abb04f2 0x10445bb81cf0442 0x16ac2d68b391022))) (q (q (w 0x176c142829f0546 0x4cc2fb85fd0b86 0x205440f8a7b0f12 0x23d437684df0fc2) (w 0x208c4af87370c62 0x23d45de4133904e 0x20645ce8132864b 0x2ec40b881b1042)) (q (w 0x1acc47a86ed15ca 0x276481881d013a 0x115c229801d0651 0xc542b88b568267) (w 0x2745bc881c8d67 0xc5421e8a08813b 0xefa481c35107c2 0x2984241404f809e)))) (q (q (q (w 0x1272572c56b1726 0x244c251849d816a 0x28bc4914b7786f6 0x101407680b508a6) (w 0x248e1bd89130946 0x145c2c88a030bd1 0x2ef632e86ac973b 0x2f4e10182070c59)) (q (w 0x2f56290817d09fd 0xc525ebc32d07c5 0xe7424e4bd9883e 0xdc457e86be97b7) (w 0xd4c1dd4afd8b9e 0x66c0cc832d11c2 0x1c0a0ccc4e706f6 0x16ea381ca59161a))) (q (q (w 0x8ec1794b0d8ba2 0x1d403b85bf1266 0x12543b5840516e2 0x23bc57686e307b6) (w 0x206c05d881711ea 0xf041ae837b06fe 0x14f41a683530776 0x207405d881713ee)) (q (w 0x2742e785f7104a 0x24ce4148a7108ba 0x9dc13a80d70305 0x1aa431686690496) (w 0xf5410382fb0d4e 0x1c9c57686310b16 0x23d44af83250d26 0xa143f08815103e))))) (q (q (q (q (w 0x117c23285f70a2e 0x2ce40e7829f1022 0x17ec23487890542 0x13dc40c845d14fa) (w 0x173c5388825103a 0x206a06bc829013a 0xef41ae8afd092a 0x1b8c1ed876b16e2)) (q (w 0x205c47a88ef15da 0x2dc20288250176 0xd341a985bb0b7a 0x24cc06b853d09d2) (w 0x207441485cf0bee 0x35e538845d013a 0x29c406b85e113b1 0xdcc1dd40d7903a))) (q (q (w 0x12561f088f8864b 0xc5229ec30f160d 0x15ac5c988f994c2 0x29ec46986f69267) (w 0x17e40ff8789050a 0x234e29a89d50902 0x17e44fbc1ad0b39 0x9742748b390a56)) (q (w 0x181c2df85bb0af2 0x24cc18a843714c2 0x17e2538c5cf123a 0xb3453dc69b16a2) (w 0x1afc30386f70b22 0x234c53883c509a2 0x13462e7845d1032 0x234e2e78adb0d7d)))) (q (q (q (w 0x15e42cd81e30c09 0x11a43c482a11672 0x29f44698a891032 0x20a42e784d10bf6) (w 0x27606b809d103a 0x35e18783130905 0x120a268c0d51199 0x17845bc448386aa)) (q (w 0x29c612e823e91a7 0x206c08180d50e91 0x18c1bd812f0262 0x16fa576c3c10776) (w 0x2ce44e285d7046e 0x144c2bc89cf004e 0x27257ec52d0b2e 0x1d0204ec81d11a6))) (q (q (w 0xccc1e148d38d4e 0x19544c08922960f 0x207426b86f70dda 0x2ec40b8b77078a) (w 0x17a41a182709247 0x1bb43a384d704e3 0x3b420e84a096f3 0x9c18a812f138a)) (q (w 0xf0428a852d00c6 0x6ec2a74bdd8a16 0x2d962108b6497bf 0xf9c2968b010a25) (w 0x106c4e283150666 0x128c250837d06e2 0x24b449c87489603 0x18c03b87c5171e))))))) (q (q (q (q (q (w 0x155c1bf81c88e93 0x15ac2808ad70aaa 0x14cc2f98a5c9273 0x29bc461873a971f) (w 0xbe42e181870b56 0x15443048603059a 0x2e3c285851309ba 0x230e25687a71772)) (q (w 0xd6c59c81a90a25 0x169418a85db0a62 0x1e9c28088c31572 0x1d1c2f441a9895a) (w 0x4cc52e89810b86 0x142c33c85170356 0xce42a886770a2a 0x205440f86b316ae))) (q (q (w 0x209c20684a90956 0x1d3a2d2c82909ee 0xc4448a85511406 0x12ac40a881f0b4a) (w 0x2064206881d013a 0x2ec2a1881b104e 0xdcc0d485a59052 0x103405d88170776)) (q (w 0x274413881b1032 0x1d6c26b41a9903a 0x2b5c0b485588e9f 0x15c404941698a02) (w 0x24e40e83c302d2 0x24c1cb88c31675 0x207c2f0830d0672 0x27425484ab102a)))) (q (q (q (w 0x2ec40b8543103a 0x19e4099409389ee 0x16941e141698cee 0x1e9c35989dd0e92) (w 0x5a419c8817095a 0x12ac25484f71302 0x207c40a80bb013a 0x195437689e10126)) (q (w 0x206c40c840d0dee 0x6a41e284d7104e 0xc5c57f4093903a 0x206420680930353) (w 0x1ce2049c81b104e 0x7fc5dd430d8db6 0x1cec2cc869b0b4b 0x170c17c85ab0a5e))) (q (q (w 0x15ac50484dd0c12 0x12b43d380931272 0x2064206881d013a 0x2ec40b881b104e) (w 0xc5c3a483c08127 0x24ac22983c50ed6 0x1bb431a86db09ae 0x24e441288f511de)) (q (w 0x2ec40b809309d6 0x207404e84ad0f4e 0x206c4138819081a 0x135c1eb81688127) (w 0x23d447786ed0db6 0x2ec40a881f104a 0x2ce45e1818e8eb7 0x16742cb81a503ce))))) (q (q (w 0x25ec37784d7078a 0x143418b833308a6 0x28aa461c52b0a16 0x181c52e8bbb0a5e) (w 0x260434d8b790b86 0x24dc18b84530dba 0x15fc40a881f095e 0x13dc3ad88c31052)) (w 0x13b404e84ab0952 0x209c40d840d0126 0x2ec40b881d1032 0x13bb))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14647012050793696149510),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,1053922586415644778),(38,114363102093451),(39,936862535503929483),(51,133605763907758),(66,62871780463815627174445190),(73,599234011671149637921938325592),(78,1008901982633312348),(83,916177787583101432530488442964),(93,95666102321231),(107,136354476007629),(123,1013422079767593088),(132,24898437214),(153,6937391252185562137352696987500616),(159,783706055862870043),(176,91819019944070),(177,94018043199622),(178,810746350761476242),(179,124804368777350),(180,3813566280771697011813636700006030279577239618),(181,14905419600110310195234),(182,92918531571846),(183,95117554827398),(184,99515601338502),(188,194621209362531),(192,1324087979945549830),(193,1324114368224616454),(199,819750800968704134),(200,1035927981128999046),(204,8966176092743565697198),(205,129207784661197),(212,7342380653771657764946),(222,1342104577746755594),(223,1342130966025822218),(227,8966176068551625236614),(228,837765199746654346),(229,1053944579064430763),(230,1053944578930204810),(261,277328793864097631546246447120),(279,2332724719933924086383570313297926),(280,2312442300355490579888528234397714),(284,7627077366491404415415201427030088),(287,837769598330101906),(288,1089973376620331187),(289,1089973376486105234),(290,1089973376620322962),(300,126034796609696959604080660),(312,4192714342002547144192284552566689011740540994),(313,8929282597998942609610),(319,833261599850815622),(339,136351858475181),(354,1292566082363998234),(357,1058470171944542382),(380,103915527143581),(390,3039575),(402,1058460275534569670),(403,12027664488512367419398),(404,12027736546106405347334),(405,12027736550504451858438),(419,12322848430735546228806),(437,12175256455500821782538),(438,12175328513094859710474),(439,255945292832306852942358054504686526229012144997023775),(444,120410281820299),(450,8929278094398979686604),(466,6937420966373282454330931436748870),(497,1094503916161794222),(513,9187573055923462873301),(515,133605830860978),(522,12470404365078758055954),(523,12470512451469814947858),(524,12470512453668838203410),(546,299616552599009877521965965362),(551,1117021357562339383),(560,122408203798455938494070850),(565,6420151555171149398104),(577,1117020815726682324),(586,132505379938511),(590,8080624278169261031579),(595,56830298131232406931857391168057442391),(599,136355684163789),(616,10551947485560669921311),(624,194620672491619),(625,194621209395299),(626,136355079839911),(628,15705358563),(629,16242229475),(630,16242262243),(640,8670753436092917850203),(648,11806492700365767991339),(653,123709353738368),(657,14698102867),(658,127558852821063),(659,13282196222757367775272),(660,13282196226605859799080),(669,1099008063128797341),(670,1058472370229600461),(671,9150670557827942711496),(685,276899940508776635486028089636686652236426768244342790),(691,134156593365165),(692,1639371844329504812),(722,175934545469568),(741,247616118703174372530829410332),(742,1675405039931916340),(776,28992077918),(783,14351864145614343323654),(784,1035941727305842822),(785,14499438098204019736582),(786,14315123789751604543522),(787,98967590600790),(788,14942159955973048975366),(789,15089733908562725388294),(790,15089887040847405711394),(791,4722636729637304320022),(792,3449143),(793,3481969),(794,3514655),(795,3547451),(796,136349642858551),(799,3186967),(801,3514649),(802,3547417),(805,3383583),(809,4722789864667407925265),(810,3547423),(811,14499591230488700059682),(812,262473513392650549699564290058),(813,14794739135668052885538),(814,14499591248083033849922),(815,3187043),(816,136905506881720),(817,3186983),(819,4722875442960160981071),(821,1121531009068007592),(822,136905573728345),(824,3350827),(825,1121528264047395029),(826,1396182408629731366),(827,14315123807345938333762),(828,3187015),(829,100067236061241),(831,14631026783),(833,3547447),(834,3505147117172510924826),(835,4722789854223926706202),(836,3039547),(838,10551947485558790660121),(840,711649014735487006),(845,3547457),(846,3219787),(847,2028448957264014187361744988487686),(848,132506721845329),(849,14647165200672710262850),(850,3285353),(851,14942313105852063088706),(852,15052993570294320398402),(853,3318099),(856,1035908187906162790),(857,1117025764267163848),(858,1089951383434608754),(863,16712098028),(864,3514703),(869,3187027),(871,1080944184179867760),(873,986383986577334406),(875,289712427268365160154757873716),(877,3514711),(879,2842911),(880,3039579),(881,3514715),(885,1116972981198831736),(888,851283146326786216),(889,3023201),(890,1067481768574460076),(892,1288077325875011610),(895,136905506963666),(896,2941263),(897,40380168719787589137203046211583148102),(898,2941275),(902,111227595520068409375907920),(903,4722762847470307696671),(906,3383659),(907,3416427),(909,3481963),(912,13318999609771288756258),(914,1544791853705740358),(917,316946806196426611263493832784),(918,13208413754460270772294),(919,16376488141),(921,120410617634975),(922,35063091961346402097225750),(923,3449203),(930,826976288808761382545797021775),(932,5801281706414707972658803564593243),(933,10551947485560401289245),(934,1121529914053001416),(935,316949224343213745701196070992),(936,846785747288966696202599587919),(937,1414162721943052317),(938,16644423809),(939,11437373169657520209951),(940,27918336094),(941,326699985549410245200422822684602651000908),(942,1121523315976634537),(943,23019389022),(944,1099011914909565140),(993,8486488676587890385096),(1009,13356528207179717099562),(1011,819735405792378934),(1013,837749804301860922),(1015,927821796849270862),(1017,15033679967),(1019,981864992377716826),(1021,1008886590141939808),(1023,1121530463808848081),(1025,133605831123122),(1027,2596448045819238029366478682644505),(1029,133605831172309),(1031,113643749955257345633656881),(1115,1639370194860736556),(1116,95667176218673),(1117,12322934001327489499206),(1118,196819561537571),(1119,119311240405195),(1120,113813011112078),(1121,2776770847804817081219615985783580070226092114),(1122,3383655),(1123,2629919),(1124,9150621011627119288416),(1125,1117015865104793657),(1126,1288079525166702614),(1127,708176663915671796788658708502),(1128,932357836364963985),(1129,13761721485134651785282),(1130,38689094467781960478670862),(1131,3449209),(1132,3088705),(1133,7302553858654636807934968194465862),(1134,1441214009541328913),(1135,8264979067335235330075),(1136,1094503917638443206),(1137,28412671679812289127727118),(1138,13909421545661928243280),(1139,316949224343182218854134317112),(1140,1585320401054597151),(1141,1441222253462618141),(1142,38689205292378633242099729),(1143,28723642462),(1144,19261292638),(1145,576512431430483982),(1146,27717009502),(1147,4722911475605470642232),(1148,129756936372424),(1149,38689205292379182997913622),(1150,23690477662),(1151,576514084926324816),(1152,1121523315976364201),(1153,1085496717376889039),(1154,3383611),(1155,8855148803293056737310),(1156,2028448957264014187371642338213922),(1157,4722911482202540408888),(1158,3481959),(1159,1914086473058533414),(1160,38690090862213657397018712),(1161,129207314825423),(1162,9150666051479267770566),(1163,977397681265098894),(1164,116562259992721),(1165,1067455377946534026),(1166,16376537293),(1167,269902968788159846498022473772),(1168,269902968788123804504984715298),(1169,581899526390484749431371137111),(1170,1080949679992578107),(1171,114363101405199),(1172,96722109052218387995254840),(1173,12987016787982040104977),(1174,10551960998558575091726),(1175,911162559004888571988586995760),(1176,124523824041332733221929008),(1177,132506923507916),(1178,1013423728900579470),(1179,8634058125577939419334),(1180,596758131666316314068996825179),(1181,837771247731761298),(1182,16375980203),(1183,2629947),(1184,132506923630800),(1185,136905506832562),(1186,132506923581642),(1187,1121530463808848073),(1188,80273610948694),(1189,3514721),(1190,2892097),(1191,3481935),(1192,123155906568222),(1193,123155503915032),(1194,2842939),(1195,3416379),(1196,1292566082363932698),(1197,123157785616442),(1198,123159933100122),(1199,28186771550),(1200,120410416455834),(1201,38689205319405182097260592),(1202,14631419999),(1203,15033811039),(1204,1013426478418354376),(1205,13825720415),(1206,3383607),(1207,544999332492312632),(1208,4722618714688703561750),(1209,1445686270402805782),(1210,1414228693312036890),(1211,2810167),(1212,1292563883072208918),(1213,3449175),(1214,2810143),(1215,28413003779752411055472662),(1216,3383639),(1217,1085497817022742734),(1218,1292563883072307222),(1219,75264192600716640590872729),(1220,21542994014),(1221,70375052902448),(1222,136351656362041),(1223,1117015865104736310),(1224,2892119),(1225,576514084926357584),(1226,1121528813870252237),(1227,136905506963634),(1228,1094504467595583658),(1229,3416411),(1230,2842967),(1231,136350046101534),(1232,16644055126),(1233,136905507012824),(1234,2744607),(1235,2951834874649078087697),(1236,136355549806721),(1237,132505111470256),(1238,16644833409),(1239,1085494517078237350),(1240,1085494517078286505),(1241,4722875449007474868272),(1242,4722789853673566847002),(1243,11678236767),(1244,28413003779752411055439886),(1245,95665229881427),(1246,120410617798795),(1247,1035930179346415677),(1248,1089973374874959933),(1249,136350046027871),(1250,95667310641286),(1251,8633787858466026315806),(1252,8929278060856559296542),(1253,8634085096041432768608),(1254,8265123215508995563547),(1255,132505111175335),(1256,9150670557827942449320),(1257,8486340030308973068315),(1258,132505715417264),(1259,72543814295617704243101838),(1260,136351119581273),(1261,129206173802669),(1262,4908915120089743703961997950042200),(1263,1040445877024571527),(1265,833263249520951440),(1266,3039543),(1267,113812742193233),(1268,226507985748024),(1269,16616688732438838669006218255830958086),(1270,2028404384168011861222355525255174),(1271,13873000952519625441336),(1272,13872496542762679066649),(1273,3416435),(1274,129207784136843),(1275,1085495067505270953),(1276,1058466322848465038),(1277,72846488503903778604712080),(1278,129207784038539),(1279,1441222257623359536),(1280,132506923581610),(1281,1933429),(1282,1998909),(1283,175930451337272),(1284,16376537323),(1285,34760122461037761619271706),(1286,111830102944390724457275474),(1287,1117027414004408500),(1288,4722636729637304418326),(1289,12617949363),(1290,111838994743435552883564642),(1291,1540213),(1292,120410617634963),(1293,1933493),(1294,11585073225236054728730),(1295,1035947225267167434),(1296,134706416476306),(1297,96722367387716158690893937),(1298,892989),(1299,1085497268072218825),(1300,1630433364417462346),(1302,132506252411087),(1303,86445833838199110854492186),(1304,16711852220),(1305,131953073455153),(1306,1121530463808970968),(1307,3449191),(1308,986402681496617099),(1309,1058466323519676623),(1310,1080963428250878096),(1311,851282596235452572),(1312,136904298930380),(1313,119311240364231),(1314,14698496159),(1315,851282596168302748),(1316,120410080501907),(1317,113643749955257344492765209),(1318,15839223981),(1319,136903694032953),(1320,833265998635532440),(1321,1914089222441615402),(1322,123709286916303),(1323,1085491219147604166),(1324,594280738511653838060591497304),(1325,132506252378321),(1326,9002794826670910709851),(1327,1933373),(1328,15839469781),(1329,120411087610058),(1330,113259362115600),(1331,13825851487),(1332,131955220676703),(1333,2068998919981883390543564107759622),(1334,14631157855),(1336,851282596369686674),(1337,119310837670022),(1338,3724368744495445259213762556098501381221564482),(1339,133605361361050),(1340,1058466322915647686),(1341,15976001898295675846716),(1342,136905573990569),(1343,1099011915849023691),(1344,10589007612394208985176),(1345,1288077324264357913),(1346,133056142303399),(1347,2028466291749516060052333485178886),(1348,576514084926357592),(1349,4722789871818260496410),(1350,1103511116020621519),(1351,2028466290842674116885172300431366),(1352,127007620407462),(1353,1099011915513651410),(1354,1999021),(1355,1053962723422486732),(1356,28411823044005510452002830),(1357,9187573055922657452232),(1358,8855450584058294812829),(1359,7505387856700126030729720984199195),(1360,1121528813870252208),(1361,38689205292383034577305622),(1362,28455207006),(1363,120410080764063),(1364,123709622419609),(1365,132505111232617),(1366,931027632500442599685479923737),(1367,856686849419560108616812060701),(1368,10551960980964509982742),(1369,262466865186225991416331452422),(1370,15772115117),(1371,129207784562893),(1372,1121525514328776878),(1373,576512431430516758),(1374,4722789864667407892497),(1375,284754620969366439527914356758),(1376,9150670554527931408584),(1377,133056679338189),(1378,28413003779759008125206542),(1379,111225898279994892219064399),(1380,28413003779752412666126362),(1381,106390194929471083827028041),(1382,16711639221),(1383,4722789871266356781078),(1384,8707921672962785788108),(1385,4722789854223926640666),(1386,819754100241686674),(1387,8707705471585248583771),(1388,9002853376764601409627),(1389,9187577559523492823249),(1390,133605831123154),(1391,106390195001530327535157327),(1392,9187577560622668857499),(1393,1085491219147604103),(1394,1117025214511448281),(1395,10551960996359283400718),(1396,10551960978765486702617),(1397,1089991520575676621),(1398,5801351041334622333793739335196703),(1399,4722789852024635015190),(1400,114363102478471),(1401,1044962122311254216),(1402,1035942277397692616),(1403,14698561695),(1404,130307900211400),(1405,1040455772629418119),(1406,40380189004673074122151632830247067786),(1408,601711705396708759192089084050),(1409,134156526633164),(1410,16309387477),(1411,1040445326933213319),(1412,1121528264315805900),(1413,104575551798932479471476767),(1414,1121529913046376658),(1415,9150598489787336294559),(1416,1058462474557808840),(1417,100949475365906288218857546),(1418,851278747542053002),(1419,14698561563),(1420,1121528814205984976),(1421,112443752355270242096283730),(1422,14698496027),(1423,10551960991959626235921),(1424,67963555842068352477073370509482319890),(1425,9187573055923462799573),(1426,16617114724944771795730637837180223498),(1427,16712040661),(1428,132506990485703),(1429,1085496717980950733),(1430,70375052869680),(1431,6420151555171149398064),(1432,123616539322239865447612450),(1433,8892371089404894494864),(1434,72846488431803298042544184),(1435,12507189738243388162054),(1436,98967724851368),(1438,14697521179),(1439,14697521227),(1440,16443605173),(1441,70375052902456),(1442,11806492734453178892344),(1443,8486439136441965019275),(1444,579425459663903088503338655944),(1445,70730646931628794983317704),(1446,14295916732),(1447,103912439529520),(1448,175934276632636),(1449,103366736668787293322403865),(1450,91819019985034),(1451,136355684122836),(1452,108207753249116707321823302),(1453,130306826453197),(1454,1121528264315732168),(1455,2271889873848535090615370251567138),(1456,1544805049053151288),(1457,2332744531810993868252225357930575),(1458,133605360902291),(1459,11807001704442251706428),(1460,330794508326269433529710176075979223162968),(1461,901329760518984575619112189995),(1462,134704336044232),(1463,132506990485680),(1464,932340790176391311),(1465,123314123368387317909225538),(1466,106390195001530327535124559),(1467,1058466322915647662),(1468,37635094573679397771181485928570039611576233328706),(1469,13466573562360965169186),(1470,4103511361208363789542352484517682080536657986),(1471,136355684122841),(1472,136905641001160),(1473,133055605498061),(1474,1085494518957547718),(1475,1630361895557636173),(1476,1094504467595583690),(1477,931043344366741608341088960596),(1478,127008761258150),(1480,15772237997),(1481,132506923507913),(1482,226507985715248),(1483,133055605539018),(1484,616567288210322740385846780078),(1485,8043735295270669877451),(1486,113647919423872291159613528),(1487,1089991520575693005),(1488,1666447868389384242),(1489,13651576987533643243570),(1490,14698102859),(1491,1090001416650129613),(1492,11585338992043653046298),(1493,9150562437345179320345),(1494,136905037021384),(1495,8560329705972183711912),(1496,33618462928722838647063724875680501201452304883792),(1497,103367400751573946060759059),(1498,1121523315976511686),(1499,1044962122311344334),(1500,136903761952921),(1501,175934545068080),(1502,12064621030353373036610),(1503,15772000413),(1504,9187564043226314383566),(1505,136904768413877),(1506,1751932143837470730),(1507,247605539200120032794440384522),(1508,4722888963654916227154),(1509,8929278094398577017033),(1510,127008761233513),(1511,1121523865061089449),(1512,1121528814138753193),(1513,15089945614031377539106),(1514,13208413748962376736809),(1515,73450914551750342389325998),(1516,1094490721619607699),(1517,71636935436444397972340891),(1518,26127029321544774771170234377919952406650360152095),(1519,13355924648406880313355)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404126,get4 s2404126 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404126 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x142c0c385910a75 0x17a42e1867b0a2a 0x5a418b833f0bde 0x1bbc4c088d708a6) (w 0x207c1e284d70dda 0x230c41484f7102a 0x15e459c453b902e 0x297418a86090bba)) (q (w 0x1e9c297852d05f2 0x14ec4ee46ef895a 0x12ac05d84f70eb6 0x27425687a70952) (w 0x209c40c840d103a 0x14ee04984ed1036 0x1aa42ad83690c55 0x16c400e831d013e))) (q (q (w 0x1c5c4f9845708a6 0x23bc3ac86db0dc6 0x208c29d882109be 0x1f8440a881f0126) (w 0x207404e84a90956 0x206c4138819081a 0x14cc15185fc8127 0x14043358a5c8a77)) (q (w 0x204c09f88b88ab7 0x157c2a28ad70936 0x27cc2c4858f1636 0x23bc3ac87270dc6) (w 0x274254882511ea 0x14ac28b8823103a 0x14ec2ad84ed130e 0x4fe40e809d104e)))) (q (q (q (w 0x23d437687271761 0x150c2808939104a 0x27440e80bb102e 0x1d644f98b1a8a03) (w 0x13ac280882309be 0x1e243a0813f1042 0x276423284690d4e 0x24c22e84cf08ce)) (q (w 0x12ac2548819081a 0x207440a881f1036 0x2762049c827013a 0x248c5cb845d1572) (w 0x2ec40b881d06f6 0x2ed209fc8190126 0x273c13f4501865a 0x14342fc8333076a))) (q (q (w 0xc5429585d90a16 0xae213fc50116ba 0x18ac40981bb05a6 0x4b440880d305ce) (w 0x172c5d487c50df2 0x135c1c883d70d52 0x1d64376863512ae 0x207c41288f511de)) (q (w 0x123440e87e1102a 0x1044204813f1046 0x128407688271032 0x1516049809d080a) (w 0x255c5bc85a7056d 0x193432582d30966 0x42c09788130f4e 0x63c4e287c505ce))))) (q (q (q (q (w 0x207c03180270276 0x102427b881d102a 0x3b44de88271032 0xdc413f88290942) (w 0x15fc04e8405093e 0x14540d580930a8a 0x13b405d88170a16 0x23945ce455b827e)) (q (w 0x142c2ad83c1078a 0xdc413f8829103a 0x4fc2768405093e 0x2ec40b80930a8a) (w 0x7440dd89ec8ab7 0xadc15c819d0492 0x34c16982fd05f6 0x1a6c32a8637025a))) (q (q (w 0x1f8440a881f0dee 0xa142d3896e8cd7 0xbcc1698283056e 0xbca3adc813120a) (w 0x1d1c2f782850506 0x209c28b84e50eb6 0xdc413f882901da 0x1b4c24f813f09da)) (q (w 0x1e9c05980af022e 0x156c19989c50216 0x205c20284a1137a 0x9c2141c0930176) (w 0x241446b82b70b4e 0xb4c17e86930d2a 0x207c141859d03fe 0x20a420484f7102a)))) (q (q (q (w 0x15fc276837104fe 0x19ac26b84b30a8a 0x42c3d381171026 0x1b4c3e289bd138a) (w 0x127c2ad83b50666 0x27420284a101da 0x209c09f88230822 0x2ec40b80931032)) (q (w 0x4443e24117903a 0x18c0768a2f025e 0xa0e1e288fe84e3 0x17a42be81e9142d) (w 0x23d4188874716ae 0x13962858517122a 0x135c19d839102d1 0x25ec376842708a6))) (q (q (w 0x14b4327864b062a 0xbbc3e284e517ba 0x6ac0138829031e 0x207c28a850b04fe) (w 0x13dc04e881d102a 0x45c09f84ed1032 0xeec1b8837d0782 0x9fe04980bb102e)) (q (w 0x9fa272c1a5031d 0xa0c08b88190352 0x2e644ec4117903a 0x207409f811708ba) (w 0x45e05d88170126 0x16040d4c5971049 0x157c18b84fd0a2e 0x9c42a483c50782)))))) (q (q (q (q (q (w 0x18d438b8a3709ae 0x23bc3ac895f0dda 0xd7441184df11ea 0x207424f84a11226) (w 0x208404980bb102e 0x127213fc827022e 0x27cc26b8a15078a 0x23d43ac86ed0e2e)) (q (w 0x2074165882309be 0x13ac05d88170126 0x9fc41381171042 0xb2e1ce831484ff) (w 0x2c6c3e284491575 0x1a9c2e587411752 0x207c40c846708ca 0x10bc246881d102a))) (q (q (w 0x3b45c3895704fe 0x27cc26f8717142a 0x4fc411809d0eb2 0x24c41381171042) (w 0x10145eb83c08127 0xf5c3b581690e92 0x1b6c26b892b078a 0x23d447786ed0c6a)) (q (w 0x12a42558815103e 0x209427b84ad0f4e 0x27404984e71272 0x206405d8817103a) (w 0x1c0c41441179036 0xf0453f83170b9e 0x24ac3b58749077e 0x24c05d8817104a)))) (q (q (q (w 0xf1404e84ad0f4e 0xbe209fc81d09ae 0x15ac30485970a72 0x1e9c04983e3027e) (w 0x135c1e2809d095a 0x4e43e24169903a 0xc5c1e08aed04ff 0x20640b4840508a6)) (q (w 0x18d436d84d7078a 0x205c47a88ef0dda 0x206c08b881d0176 0x16145dd8608822f) (w 0x5e41ae85490abe 0x19dc3a4865f077e 0x24ac1e283d70ed6 0x252c349871709ae))) (q (q (w 0x23bc47a87590c6a 0x205c40a881f104a 0x12ac04985a10176 0x27425687a70952) (w 0x16fa0b4c823103a 0x114c202849112ea 0x204c34989051302 0x181c56c82cd1776)) (q (w 0xcb40ff83150baa 0x205c49b859d062e 0x5a45b486ef0176 0x206c049811709ee) (w 0x5e640c881d013a 0x34c06680650c3d 0xbbc3e288cd125a 0x20a4149867b0c4a))))) (q (q (q (q (w 0xbec10082850bf2 0x19543f08815103e 0xb345dd81931026 0x1a6c3038a5d15b2) (w 0x1dac18a86f70baa 0xf141f783e709ae 0x2da4377881902f2 0x2ec40b84f702d2)) (q (w 0x207404e881b0126 0x114c40c4169822e 0x1dac3a483c1062e 0x209409f892b080a) (w 0x205c04e84ad0f4e 0x207426b83c50176 0x15dc35f853e827f 0xc4c1c34179862a))) (q (q (w 0xf8e57a8179168e 0xbf412781d30c59 0x15340ff890b0326 0x16744148b39091e) (w 0x175c229855f0af2 0x2ca41a685c30b9e 0x24dc3b086a9062e 0xf8c18783110672)) (q (w 0x135c1e2813f1032 0x1b6c4a586930e2e 0x23bc47a87590c6a 0x205440f816909d2) (w 0x24c05d88170fc2 0x207404e84a90956 0x45e40d81171046 0x170c2e78a591051)))) (q (q (q (w 0x173c53e8a5c827f 0x27440d809313b2 0x45e08b845d103a 0x135c2f7858705fd) (w 0x23d44a588d70d26 0x2d6a0b4c8ef12be 0x15f41f1c96117b6 0x1afc2a2c60703d2)) (q (w 0x180a2adc1990b9e 0x127a0ccc1990a8a 0x15161b88961093a 0x108425088f104e1) (w 0x23f4495876b16e2 0x151418a832d0782 0x205c08b8093103a 0x6642ea82830176))) (q (q (w 0x45c049881d104a 0x26ba0ccc0bb102e 0x8fc59c8333031a 0xb04059825d138a) (w 0x9c64de84a10b7e 0xc5458083e70939 0x15dc138841b0842 0x9c630186070af2)) (q (w 0x142c1be85b315f9 0xcb429683bb0782 0x12542ea8545062a 0x45c0cc82710baa) (w 0x66604980bb102e 0x27642e78a350ab5 0x2ec40b819908ba 0x66608b8093103a))))))) (q (q (q (q (q (q (w 0x23d42ce86930b49 0x97418a8b390a72 0x15f42dd85bd0836 0x7a405d881707c6) (w 0x207414186030c0e 0x2064049892309d2 0x4fa138c199022e 0x4fe04982710332)) (q (w 0x13e43168b7308a5 0x157c3f185490372 0xd741c885170b2e 0xa4c25384d70bd2) (w 0x252c46b8717052e 0x1d6448586350db6 0xb9c40988ef12be 0x20743f08815103e))) (q (q (w 0x248c41180bb102e 0x170c41081171032 0x5e419c85cf1052 0x66409f82710baa) (w 0x242a04ec09d0126 0x20a42e1809d0cf6 0x125404982710b9e 0x205c13885d5027e)) (q (w 0x163a04ec0930176 0x45e1ed892b0de6 0xb9209fc32f0781 0xbe415086f103d2) (w 0x29f42fd87890c0e 0x276423485cf0d7e 0x24c04e881908ba 0x103422b4093903a)))) (q (q (q (w 0xd744dd849a813b 0x10342294179877e 0x31c2068ac48333 0xc5c3af819884e3) (w 0x11f459742838782 0x9fa17cc8290126 0x1e24141806304e2 0x205c28d8a551032)) (q (w 0x24c23f80930176 0x22e417c427f88ba 0x117413887c5028e 0x11f43c4827f104a) (w 0xd2c1e080631032 0x205c049851b14aa 0x24c28d86b30176 0x5e2141c82704fe))) (q (q (w 0x205c049851b14aa 0x146c58741798176 0x18c0bc42f98126 0xbe43e280f5025e) (w 0x20940498a230f4e 0x1b8c30886550d36 0x5e613f882911de 0x5e4187834b126d)) (q (w 0x24c28d8a550506 0x209c40d80bb102e 0x17cc5a7860c82f3 0x15dc2cd859703fe) (w 0x24c28d8a551482 0x3da13fc0bb102e 0x3de13f8093095e 0xc3c1a58b93126d))))) (q (q (q (q (w 0x29540bc80f70507 0x2ec40b80930a36 0x205c28d8a5509b6 0x20a207bc0930176) (w 0x11f43c4847b0532 0x208428c88f700ce 0x146c52a893711c2 0x209418780bb102e)) (q (w 0x20a41a5835508ba 0x24c07b806708f6 0xbe652a84da82f3 0x24c05d88170a36) (w 0xa0c26d417982f2 0x295407b806702f2 0x24c05d88170a36 0x7a42ef860681ef))) (q (q (w 0x29045ab857d02ee 0x3dc5bb84db15d6 0x205c049851b14aa 0x2aa423541798176) (w 0x5e413f85451052 0x295407b84db08ba 0x2ec40b80930a36 0x1e2423d8baa81ef)) (q (w 0x136c07b806708fa 0x2ec40b851b14aa 0x176c2fd40938126 0x3de2ed86068177) (w 0x182430385771701 0x9fe21e85f882f3 0x1cba197c61d1039 0x2a621f1ca410be6)))) (q (q (q (w 0x186c412446b818a 0x1c92253c093093b 0x208c18f875109be 0x145c29583e31042) (w 0x15dc40c88270b2e 0x117423d8a4100ce 0xcbc40b881b09b6 0x15162eb860687c7)) (q (w 0x24c1f187550125 0x164430143e3894e 0x17642fb8a5b0bb2 0x1d542c0ca5b0ab7) (w 0xcbc25383e309b2 0x1874049432f8126 0x161e2f9860287c7 0x20942d2c5770b2e))) (q (q (w 0x24c52083df0c36 0x1d541f1881d065e 0xf8c40e84db0126 0x16cc1f5849c8b67) (w 0xf8c40e832f0126 0xc5421b8a96865f 0x16ce2bb856b093b 0x180c2f9861b0351)) (q (w 0x11d40338b970732 0x24c197847b1482 0x2dfa0d4c3e3103a 0x1d522d9c0670b66) (w 0x2e7a0d4c0930352 0x20922efca4108ea 0x177c41485b30c26 0x20740d4835100ce)))))) (q (q (q (q (q (w 0x6a6197809307c6 0x290423a806715d5 0x24c30e881d08f6 0x2902033c1a9065e) (w 0x19c3aa41a987be 0x136c40e40678126 0xcbe03380930c3a 0x1d021f1c3e31039)) (q (w 0x160425345b38c52 0x1d54197806707c6 0xe6c02f40678126 0xcbe07c84968127) (w 0x17aa1cdc4e71229 0x2c40b043e39196 0xb7c3d4402b8056 0xb4c4c540b1895a))) (q (q (w 0x160614c8840894f 0xbf22efc2091079 0x139c2ae466b85a6 0x3ec07f862a8cf7) (w 0x3f408086288d67 0xb3c14882fa8da7 0x1bc61fa89aa8ddf 0x1bce006800b0fcd)) (q (w 0x139601381f309c9 0x144a379c0070de5 0x10dc2dd470383e2 0x1d262738725887a) (w 0x142c2768ae10941 0x1f41e147558a56 0x1d7e0208ab28eb7 0x9ca3b5c5a11509)))) (q (q (q (w 0x2924251478986f6 0x1f8617086068f4f 0x14323f1c0c71371 0xe5c1c34813830a) (w 0x126c4ce84529037 0x121c188848a903b 0x122e4698b8a890f 0x182240fc61d11dd)) (q (w 0x642410c1e303ce 0xd5418a41918356 0x20960f1859a9047 0x22e607a84c5025d) (w 0x2584461c32d0629 0x23962af8a6091a7 0x172478c90d16b1 0x7d42cd405d83ca))) (q (q (w 0x2396472854883cb 0x23f60b9820d13a1 0xffa491c55f16fd 0xa2c5084939872e) (w 0xb4c4c3c60f12eb 0x25c61458970933b 0x8fa4b9c97305fd 0x26ae2e085bb04c2)) (q (w 0x18ba40dc81b0781 0x18be30782d30516 0x25c23f9c2f10fe5 0x6ac0c749718c1e) (w 0x15520c7c50b0a2a 0x144a48dc55d1236 0x8a42d749af86aa 0xc045de83269373))))) (q (q (q (q (w 0x27164f985ae9377 0x27b24ecc22904e9 0xa92183c30709de 0x27762fd8a7d04c6) (w 0x278601380290a29 0x16323f9c7f312cd 0x29dc18a4967878a 0x288e5a684a09423)) (q (w 0x2aaa515c52b0a19 0x1fc4ef4a2f878a 0x292619689ae80ff 0x221a52cc2291339) (w 0xd3419b4a5d89be 0x29fe2ec85fa94df 0xcda542ca4109b5 0xbc453643378696))) (q (q (w 0x16c4f64a6d8cfe 0x137c2d6405980b2 0x2aae29a859680b7 0xb1c2ab857302c9) (w 0x17ec53e893b04b6 0x16f415e86069567 0x208c2fc4ab98b9e 0x2dc5598ab91276)) (q (w 0x208e2e785bd0b76 0x5942b982dd0c09 0x17ec53e893b04b6 0x2acc39288229567) (w 0x16f42dd80b70e5e 0xe642ae48238b9e 0xf4c4d34ab38aae 0x2b1618f83b09573)))) (q (q (q (w 0x1caa56bc3d30b1d 0x115a395c619079e 0x18645ba4ad981aa 0x1f3407987ac95c3) (w 0x3cc3dd4aeb9086 0x155a576c8510fb6 0x35454c4afd8ade 0x229c18f83b295ff)) (q (w 0x18645634b0190d6 0x6f4314866e958f 0x2c00386b4837b 0x2c00387ea8d6b) (w 0x2c34847eb801a 0xcd2587c00d000e 0x139c28a4b2f971a 0x2d36273850c9677))) (q (q (w 0x21aa5a7c57911f9 0x1e4a5acc3d107b6 0x16725b4c88d08e6 0x12b43d54b7194b6) (w 0x15ac2cc4b739092 0x2dde1b183ac96eb 0x18120abc12302ad 0xc7c4174b798b9e)) (q (w 0x2e3e26f88389717 0xd961b2835f150d 0xfe61f983f90629 0x2e4e108820d161d) (w 0x128a0e0c1c115f9 0xffa5ccc381021a 0xc7c46d4b9d8626 0x2eae39284da9753)))))))) (q (q (q (q (q (q (q (w 0x2c3a5d8c5190b15 0x18925dac215042e 0x2d045044bbb8cf2 0x14ac2cc4b418ad6) (w 0x2f5e2bc8608977b 0x15e45eb81e316dd 0x1408d84a097b7 0x7f402880870706)) (q (w 0x77c57e89db0a0a 0x78c2cc82e305ba 0x23f421c83f10c12 0x1f143018a5b0bb2) (w 0x10343e740878af2 0xd8c47786e30936 0x2a5c3e884c301f2 0x1f744cf80870fb2))) (q (q (w 0x180c2ea84390bb2 0xb8c3d18a5b07e2 0x18243e682dd0f92 0x182417181530af2) (w 0x119c3a740878af2 0x1f7c2e188fd8f9e 0xf841e28bad0c06 0x145c1f587d30fe6)) (q (w 0xfac3e9861d0b32 0x2f6c30481e3010e 0x15408d40878af2 0x23f24edc49f0942) (w 0x170c3ef85990a2e 0x1f4c30e8bad0c06 0x21c1fe83f50fe6 0xf145ed860903c6)))) (q (q (q (w 0x14dc4fb40878af2 0x27de16f815091fb 0x17642ff86070546 0x296c26d4afd87fa) (w 0x2f7630e8b4297b7 0x1a644a586a109ad 0x6b4166861d05f6 0x14dc2fc8607050a)) (q (w 0x1a8626687f308ba 0x10d412983911211 0x38c26b84d303ae 0x190437682fb05fe) (w 0xa2c06488f50d26 0xc543e787850672 0x1f2c3e085771772 0x13343f9845d0faa))) (q (q (w 0x262221ac7c70c3a 0xb345b384cd0fe6 0x10d630e84350c12 0x4264e481090b59) (w 0x14dc0c982e70869 0x27da21ac6a10bb2 0x15dc2cf8609176a 0x1f4c520847f07e2)) (q (w 0x1f3a21ac537086a 0x16741e288ff08d2 0x2f6c3f987d30c3a 0x176415181ad0f0a) (w 0x14dc21a8a7d0bfa 0x42221acacd161e 0x14343e387d70452 0x17f427681a7053a))))) (q (q (q (q (w 0x1f742e1853717a2 0x187421a87c90b9e 0x42653e84cd0fe6 0x1f4c5ed85d914f9) (w 0x98c30341098212 0x1812320c5db0b3f 0x19042fd46a18ad6 0x42458789f78bb6)) (q (w 0x2d9e48e8a408213 0x6e414a831d1211 0x24342a582fb09fa 0x2a241c887170d26) (w 0x23fc3ac88f5154a 0x1c9416689c90c3a 0x1f3c3c284270c0e 0x157c2bb8bb9062a))) (q (q (w 0x1f543e587c10c06 0x1fcc123851708ba 0x13a429a8b670fa6 0x1f5c2f98a090fb2) (w 0x1f2429b8b0f0a56 0x1f12123c109086a 0x258a21ac59d1726 0x296c4b587d30c3a)) (q (w 0x182453082cd092a 0x7fc2ca83c508ba 0x29ec37b4963886a 0x181c166861d09ae) (w 0xc543f987d30bb2 0x258c2cc85771482 0x10d41a883c508ba 0x180a084c2470212)))) (q (q (q (w 0x98c2fc44358bb6 0x91c08485db0c0e 0x91e1b184988213 0x12824b1c3fb0629) (w 0x1c0427e410f821e 0xd541a588e08e03 0x8fc004891a94f7 0x71c5878187030a)) (q (w 0x139c2dd85c10ba6 0xdcc2b88b8896cf 0xcb43a483151727 0x174c3ae8b0e976b) (w 0x24045874be189ce 0x2f842de88230466 0x2f625dac4e7176a 0x70c5c4869106e6))) (q (q (w 0xcb41998bb503c2 0xc5420f8690976b 0x2ed42ae8ab306fe 0x2ed6196833309ce) (w 0x2c3c5ecc5330a19 0xdcc5c4857516ce 0x17442e983151566 0xccc2738bb50b76)) (q (w 0xb340914575865a 0x255c07c82b50f46 0x1f6c3098759136a 0x14c02487c90ad6) (w 0x2e242ae81b7038e 0x1f4433f869106fe 0x87420d843b083e 0xc5456e84e71006)))))) (q (q (q (q (q (w 0xcb42ba87df1726 0x2cba0e3c4e70666 0x139c58781c9030a 0x18222bac057038e) (w 0x8dc2ba8add83be 0x2c3a2bac553000a 0x14bc304859b03c6 0x5cc17681c896cf)) (q (w 0x175c11f8b670a82 0xe0c18983970ec2 0x1a441988af30aa6 0x139c0e380570aea) (w 0x2e4e405831496cf 0x1a441988b6706ee 0x15d602b84e70aea 0x154c2ba82c30c11))) (q (q (w 0xcd400284228587 0x2d9e18a83770aeb 0xcc456884210d21 0x17044018b67061e) (w 0x139c2a980570586 0xe0434842c3838e 0x2d9e5cd83818842 0x15cc58781850f89)) (q (w 0x2d9c2dd85c104c2 0x71c1888331171a 0x139c1618ab30aae 0xb0c5598b9316cf) (w 0xc19a4b9389ce 0x2acc5b38b930706 0xb0e0e384e70586 0x16241e683c90915)))) (q (q (q (w 0x1b644c086330e8e 0x3ac3c2846d08a6 0x184c0d984050876 0x17543ed85410b76) (w 0x2be421387490ad6 0xcd428b8025005a 0x1f4426187cf15e6 0x139c2d087d50f96)) (q (w 0x1f7c0e387cd062e 0x961618b890abe 0xb0c5c4880b15f1 0x101a012c02509ce) (w 0x7143e2402d8466 0x6ce27382c30aba 0x10842e080b30949 0x1e1423688068877))) (q (q (w 0x101401580ad01d6 0x1f1c48d823d0b82 0x184c0d38187030a 0x15ac2eb87db161e) (w 0x139c2ae8b8903c2 0x1a4421d87610b86 0x2e343e7896b0366 0xc441a58331069e)) (q (w 0x139c3ef82c3004a 0x24f44cc4025838e 0x8cc4808b0f0ae6 0x139c2e788230b7a) (w 0x2c3a012c0250057 0x7140e1818f005a 0x139c28a81ab0006 0x722016c02511c2))))) (q (q (q (q (w 0x2dc11a86910316 0x6ce2eb85bb0b7a 0x14540d581e1161e 0xb401288e109ce) (w 0x14540bb81b28387 0xb6016802509ce 0x2c3c0ef81c30c11 0x139c28a81ab005a)) (q (w 0x166a016c02511c2 0x25c3b34087810e 0x162c2c481ff07a6 0x1f3426188f50e4e) (w 0x27f41bf804b0fa2 0x1f140c586910702 0xd4c1ac85d70b76 0x1f6c2a08b0f0c26))) (q (q (w 0xac2b585730fbe 0x238428a81ab0a2e 0x155c2af855d004a 0x2c3a015c4e7005a) (w 0x6ac11b81b38ae6 0x155c01288e10a2a 0xae01584e7005a 0xac2de85d70365)) (q (w 0x14540d5802d0aae 0x96273802511c2 0xefa015c37b077d 0x2a92016c3ed00f2) (w 0x1e320d9c4df121e 0x15020e1c85508da 0x11b43ca41c786a6 0x11a444c423388ce)))) (q (q (q (w 0x1e42119c2330f42 0x90a11ac87308e6 0x8f613085b7016e 0x8ce119823510fd) (w 0x8d63cf8469112d 0x1f7202fc39f00bd 0xc342d84025804a 0x26ca121c40d013a)) (q (w 0x1ae2161c61b0412 0xf3c417430d8ce2 0x177418a4331907a 0xc3c1898484869f) (w 0x10ee0f386f48703 0x2c2a049c04b0125 0x340b24541898a 0x16de1f38aaa82cb))) (q (q (w 0x2722eec4c915b1 0x130c557409d8982 0x1ae626187448ce3 0x24b237ac4cb163d) (w 0x130c3a84745898a 0x1f162648bb28ea3 0x2b9a141c3510505 0x12fc40f48078992)) (q (w 0x1cae25e872a9017 0x2b7a183c15f060d 0x187417d481f8c32 0x6f60ad81bc9203) (w 0x1f0a487c6131221 0x130440e47c3861e 0x9c62628270903b 0x1d3a3f1c4c90fc5))))))) (q (q (q (q (q (q (w 0x185c59a474f8c2a 0x24b630b8b609223 0x2ab249ec4bd15c1 0x132c1b749818c2e) (w 0x36c00280dc86df 0x37625d8b5281b7 0x207a0ccc4c10331 0x131c5b144bb897a)) (q (w 0x26ce3098b7c903f 0x18f6000863d00e1 0x27f600180050235 0x13fa556c21316e1) (w 0xdec2514aaf89be 0xbc283819095b3 0x64602b8620805f 0xefc18b835d1039))) (q (q (w 0x155402b81c88a0f 0x19940c04adf8aae 0x149e390852695c3 0x1c863bb83d310c5) (w 0x2b9e040807d0d21 0x1baa57cc2e50c0d 0x2c2e003800b001a 0x21ca58fcb2f0a29)) (q (w 0x2cbe44b8881013a 0x21a59ac3630a9d 0xe7c03040878af2 0xe7e03c809680c3) (w 0x59a5a9c40d0b55 0x2d86003800b001a 0x21b25b1c00d02c1 0x1a3a5b3c77f07a6)))) (q (q (q (w 0xdc4542468f8cb6 0x2df626c8a1e950b 0x2c1a5c6c5190bd5 0x3bc3154b078102) (w 0x2f4c35440ef81e2 0xd4c1a885fc9727 0x2ece4f985ac9737 0x2c7a5dac65715c1)) (q (w 0xc7c3e64187830e 0x2f8e114827697c3 0x2f9614d829d16c1 0x3a4b9c60f12e5) (w 0x2f9e006800b000e 0x2fa6006800702c5 0x3400580070fdd 0x2fae2bb86088fdf))) (q (q (w 0x3cc3d84bed862a 0x2fc6097874517df 0x17e25f9c52b175d 0xd8c4404bf58b9e) (w 0x40c5f74bf790c6 0x17d62fa860497df 0x2fe606a80c50f21 0x1fea5fdc6151325)) (q (w 0x1fee005800d000e 0x1e8a5fec61511fd 0x1eaa5ffc0f90206 0x31c4184c0181ea) (w 0x1ac2601cbf90f16 0x1ac6005800d000e 0x167235ac00d0d69 0x132c4714c0587de))))) (q (q (q (q (w 0x301e1a484da91c7 0x9e2026ca550099 0x3cc5744c0981aa 0x303614582fa9817) (w 0x13d40cb825102d5 0x30462ed89ac981f 0x19b24dcc40d1371 0x3cc343466d8b86)) (q (w 0x2292609c7cf12d6 0xec41d7831f06c6 0x186c30b88b2914b 0x2cb61468b2c982b) (w 0x305e15082a30fdd 0x2afe4188c03157d 0x2bea565c4711595 0x263417d4afb8316))) (q (q (w 0x306e00d81829833 0x286260ec0790055 0x1d44ef4c1f8842 0x189433181829843) (w 0x247e1ca891e9847 0x1e9a612c71b0a95 0xdec5784c2786f6 0x1cc1be83be9853)) (q (w 0x30ae0a5887280e7 0x17e2616c0ff0c3d 0x26345a14c2f8a56 0x17ea619c4bf1863) (w 0x6145ec4c3588fe 0x30de23f8a7c97b3 0x252225fc4bf1685 0xdcc2ac4c398102)))) (q (q (q (w 0x19fa61ec56d1877 0x30e261fc96b06f6 0xd2c50f891706fa 0x1dca61cc7c3062a) (w 0x53c3b94c418412 0x19fc08186869887 0x2b5a622c7cf10e2 0x200c2114ad78412)) (q (w 0x100c52d4c478b82 0x1f0e1ef87c29893 0x20c43c88c0312e9 0x312e068861e92eb) (w 0x5ec626c1b703f9 0xb841718626989f 0x314e2978b7498a3 0x6b45fa8b2d10fd))) (q (q (w 0x7fc30e8c510362 0x315e2e7860698ab 0x21fc4c685c313dd 0x27be35f86030b32) (w 0x30ca62cc6f510bd 0xf545c94c5b8c36 0x185c4b58b2c9727 0x2fd4554887f145a)) (q (w 0x7fc30185930aee 0x173c6194c5d8bae 0x186c42287af05a6 0x173c60c4c3390e6) (w 0x1fcc30886070d36 0x13a260cc8730c3a 0x173c4cb852b1412 0x317e142898d17ea)))))) (q (q (q (q (q (w 0x315643987f318a9 0x170c2e789f110fd 0x235c62a860713e3 0x21cc30e82ff0d2a) (w 0x242a62ac1ff0516 0x170c2e7887f0466 0xab457742338fe6 0x231c4804c619576)) (q (w 0xa2c3f988731816 0x18c626490185a6 0x15442a4887898c7 0x15462af84dd06ba) (w 0x3b408184a310e1 0x319e09084a298cb 0xb343f98bdd10e5 0x15c42744bdd8296))) (q (q (w 0x1afc2998bb918d3 0x173c4cb8bf50bf6 0x31445ee8285131a 0x31ae0a58c1897bb) (w 0x18943a381a10bd5 0x3fc30f8b2d11ea 0x34406582cf05a2 0x125a636c61718c2)) (q (w 0x1b3435384170956 0x17ac0d0865b02d6 0x1d1c4cd847108de 0x2cb447a87591216) (w 0xfa409f46cd8c2e 0x25243b9885f062a 0xec032806d0712 0x18940b5861f0d4e)))) (q (q (q (w 0x17ac09781a100c6 0x1d1c32a847108de 0x2cb447a86111216 0x185c3f8887510ae) (w 0x31b4366887116ca 0x21cc63080cb01a2 0x1fc443a88570fe6 0xb3c16886170b42)) (q (w 0x21fc4c68c6b0296 0x181c2e185cf0baa 0x21145ee87cf1062 0x31442a286268d9b) (w 0x252452a813e8a8b 0x25841be841b062a 0x138a5eec4a30942 0x1cb415c858b0a8e))) (q (q (w 0x1bec43b82d10a32 0x18a418b83330c4a 0x19403480310c3e 0x3b408681291292) (w 0x23d45b2896b17ba 0x9dc438821f044e 0x24144628633119a 0x1a4c34b864b12da)) (q (w 0x1dcc30d887f05fe 0x83c0d7887b17ea 0x64c10881b1035a 0x7d462a88210a8a) (w 0x21d442b81ff03e2 0xa2c2d087cf0fe2 0x154430140319062 0x31944f881938b7a))))) (q (q (q (q (w 0x192c38a88d7025a 0x21cc3f986930d2a 0xb341198606835f 0x21cc30e81af181a) (w 0x20c43c8828b1806 0x23346338870835f 0xbe44b5421f8f9e 0x21fc2f688f508ba)) (q (w 0x64c2e185cf0baa 0x192c38a88d7043e 0x300c60686930d2a 0x6bc41887910516) (w 0x290210fc2cd0f9e 0x173c53e86bf0aee 0x185c30d887f10f6 0x1f3c0d78c51043e))) (q (q (w 0x31844c48c0c843f 0x20c43c8828b1806 0x29240fd891689c7 0x136c61c84890696) (w 0x25ac33f8a5516ca 0x175443f861709c6 0x6bc10f86070b9e 0x6be36688450f9e)) (q (w 0x1fcc439861d1315 0x21143d782d3043f 0x31740a7821a89c7 0x20c4172826302ea) (w 0x18cc4b3421b9042 0x117434b887b09b6 0x185c4b782f70422 0x175c43f898d0c4e)))) (q (q (q (w 0x181c2af85c30b9e 0x2084271821b0c12 0x6bc3d782d303fe 0x317c5a1421b908a) (w 0x151e439861d0fe6 0x1cac1cc88d110bd 0x1dcc28b845d1772 0x316c1048bf50bf6)) (q (w 0x138c131854710f6 0x180c2af81e905ca 0x1ebc1698c1910e6 0x23644f744e3908a) (w 0x18044c6887b05f6 0x187427185cf1866 0x1ebc16988731832 0x13408d44e3908a))) (q (q (w 0x19fc210841b0946 0x1c540c988f512d6 0xb4c4c682fb0d26 0x6bc2df88450f5e) (w 0x98c61a887f0c2e 0x181c30181e905ca 0x1f3c0d7821b09c6 0x295462c8772809b)) (q (w 0x1a4c26d864b029e 0x185c4b782fb08ba 0x173c2ea887f131a 0x86c271804d0b86) (w 0x6bc3d780f305a6 0x542026c8450f9e 0x188c31d80710112 0x5c15c8227007e))))))))) (q (q (q (q (q (q (q (q (w 0x4a4265899d12e6 0x1a4c325890515d2 0xb4c3f8885705ee 0x1ebc3c8828b01e6) (w 0x313c15c40898f9e 0x2ba4094862f00c6 0x3cc169864b120a 0x13a45208a348327)) (q (w 0x265c35f8a090aee 0x186c43f887b0b9e 0x64c3498c0d0c2e 0x2404169808903fe) (w 0x300c3e787af0f22 0x20c442281af009a 0x7fc10f404d8f9e 0x10b42e640898296))) (q (q (w 0x86e33186248327 0x32c068803f0c3d 0x40c4668745136a 0x1dcc1ed82c2843f) (w 0x189c108820f10f6 0x176c304855f03ce 0x1874596887f0c0e 0x7fc41887f310e6)) (q (w 0x1fca107c14b059a 0x187461542278296 0x22610780888587 0x31942fd83991771) (w 0x2d0c3438285131a 0x83e418887d0452 0x185c4398c3710fd 0x180c628820f0c3a)))) (q (q (q (w 0x3b45d1420f8c0e 0x31143ac868713e6 0x1f3c10785c30586 0x2114418887d0452) (w 0x5ec13a420f844e 0x18c0db828903fa 0x87c3a289b50c4a 0x1a0c47786350206)) (q (w 0xa244ec421f8c22 0xfc0fe830702f6 0x32c06881b700c6 0x3b455d89b5025e) (w 0x101410f88710942 0x18d434185ad0b5e 0x1d64477861113e6 0x8a43f8887510ae))) (q (q (w 0x181c2e182c310fa 0x83c16682d1059e 0x20c442282270112 0x21ea044c04d0f9e) (w 0x11fc516814f1882 0xbec17e87f3131a 0x1a4c4ab87591826 0x1f3c07982b7120a)) (q (w 0xb4c418887d0452 0x10b637a8c42843f 0x21ec23f8a2d10be 0x185c30d887310fe) (w 0x1a2c31a821f0c3a 0x1ebc16980f3056e 0x21f411487cf0112 0x2264228831009a))))) (q (q (q (q (w 0x31a2271c25d1425 0x2fd45dc85bb0a66 0x8fc1518a7d016e 0x1afc30382e118a2) (w 0x89c1078c310b9e 0x1a14343420f8112 0x291a113c0f3131a 0x173c35f860703d2)) (q (w 0x83c3d7821f044e 0x2114044821d0f9e 0x10b210fc2c3041f 0x3cc15b868b0c6a) (w 0x28b442f821f0f5e 0x21cc43f887b08fe 0x83c30e86170c36 0x22410e87cf108a))) (q (q (w 0x18340a4805e841f 0x2ac0bb82610246 0x91412080090166 0x17e0f5805e843f) (w 0x2cc05581230292 0x16d411e89ab0012 0x1ebc10f86070c12 0x22410782cd05a6)) (q (w 0x13443e4089908a 0x20c4422821d0452 0x15145208a7c809b 0x173c35f85790aee) (w 0x95c070420f90fe 0x8140458069060e 0x5342d785b10ee6 0x744250887d080a)))) (q (q (q (w 0x3b407d80ff10e2 0x233415a82f7041e 0x255c4f98693025a 0x19f44b686430c6a) (w 0x2a64439887b0d02 0x187430b861b04ee 0x300c4c3828b12ea 0x22e3c888310f9e)) (q (w 0x1ebc07982c51815 0x1f3c60189870116 0x2e82045c8310f22 0x21c430384a10b86) (w 0x19f4076810313e6 0x25c443e8be3157e 0x300c06d81ff0062 0x20c43c8828b0f9e))) (q (q (w 0x22c16987af059a 0x8cc0a6805e8063 0x2cc05586170246 0x8f44d5887f0012) (w 0x181c30485b50b9e 0x20c43c8828b035e 0x22c16987af059a 0x17e422804d0112)) (q (w 0x6dc43b818b03f9 0xaec4a484df00c6 0x3b408588790252 0x128424f837d06f6) (w 0x1f3c466887112d6 0x2ac58b8abe8157 0x170c2d685af080a 0x27cc46688710c0e)))))) (q (q (q (q (q (w 0x1a0433e863512ae 0xc402f887d17c6 0x22c16682d30f5e 0x2243c88c030516) (w 0x1343e78831108a 0x13629a8b708063 0xb9202fc5c31411 0x8a434340899682)) (q (w 0xc617880308117 0x14a2055c6131719 0x36e27f8503067e 0x1894070c0fb1859) (w 0x6be0658c4a8253 0xc52107c6ab0829 0x176424a421f8aee 0x16b40c985b0844f))) (q (q (w 0x197c3a184e10327 0x208a119c6250c5a 0xc440c423d89ce 0x13842e385ac8063) (w 0x2d72120c6fb02d6 0x8fa122c3110626 0x17543034257816e 0xb162b5859a8587)) (q (w 0x167219fcc030f9d 0x187425f441587d6 0x157402984a2885b 0x7740f38558897f) (w 0x15161fa89628a53 0x151e01882ed1031 0x2eb22a8c4df0b61 0x17c2f545b59656)))) (q (q (q (w 0xbec300c69511ae 0x18be0ef8bd68c4f 0x15a2321c3fb144d 0xe3c2b4465f96f6) (w 0x14b41fd859c871f 0x1b361fa8bac8d0b 0x137c3ac87170a9d 0x14644078bb08df7)) (q (w 0xa0c5a447158c2e 0x1fc62808b5c8f9f 0x201a407c28d0f51 0x14bc60248c580d6) (w 0x432381069203 0x1bcc29b883c820f 0x241610282fe8c8f 0x261437c49638512))) (q (q (w 0x1a3c16c496781aa 0x1892347c24b05b3 0x1bc0834973850e 0x16e4411410780da) (w 0x7a40f18bbc8b73 0x11941e58aa29047 0x14ac41e49758632 0xd6401b49879072)) (q (w 0x1dc41e7877c806f 0x14cc289435996b2 0x26360a487769313 0xfbc29b82170b39) (w 0x18e42c0878a933b 0x300c06487848b03 0x27c60058be893df 0x284e2ed82a10bf5))))) (q (q (q (q (w 0x30ea523c5cf0ec1 0x12b45404a998ae2 0x112424b474b8e96 0x6945d744498dc6) (w 0x2a063568328834b 0x2aea55fc3170331 0x112654488ef0892 0x2aec36d849108ad)) (q (w 0x2422248c8ef1512 0x2426232845f0966 0x2c5e3c0828d0ed9 0x22225acc28d1685) (w 0x1c7a5b8c7bb01ea 0x12c43544b7b8c3e 0x2d643ef4ba18966 0x18744394b598f8e))) (q (q (w 0x1126081844890e7 0x2e8e27a84f10bd1 0x17f22c3c5770b0d 0x3544194baf8a56) (w 0x13b4286487190e2 0x266c1c5849897bb 0x2fa625587591326 0x20aa605c26102c9)) (q (w 0x9a41724c138206 0xb4c3b24c198c06 0x15cc1718b789857 0xc0418188e2985b) (w 0x240610b89009863 0x14e610b85391809 0x8be24c822f092d 0x30ce15085d30bf5)))) (q (q (q (w 0x187414684670bdd 0x30de18f8502986b 0x1efa61cc03f0c51 0xa34437480f901e) (w 0xa345854c3b905e 0x14cc2fc4c418de6 0xb843f54c438546 0x343674c4585c6)) (q (w 0x16c2625c00b000e 0x129a627c229081a 0x2f3456344a78c3a 0x10142524bcd862e) (w 0x3146204869e894b 0x19c262ac45d157d 0xda424d4671895a 0x7744f843698202))) (q (q (w 0x1eaa0d8c1b103bb 0x2152338c84f0ce2 0x2e364268851171a 0x1242623c165188d) (w 0x311a248c469018e 0x1fda623c00d16c2 0x1fde006800b000e 0x11ce3c6847310a9)) (q (w 0x91a62cc0c71561 0x246a62dc12f0dbe 0x5944cb4c5d86f6 0x1d86392876098bf) (w 0xe4446b84330915 0x257c28c890f07ae 0x2b7a245cbfd1512 0x25f44664adf8ad6))))))) (q (q (q (q (q (q (w 0x1c5b14c61813a 0x146447b4b638016 0x2dce5b9884698cb 0x1eac633c0f5108d) (w 0x2ac446687b098d3 0x31b60b1855c98d7 0x31be3c684691089 0x2b9a030c1eb00c1)) (q (w 0x56460740838106 0x27be13589ee83d7 0x2b12573c2df1889 0x130c5bb4ac5898e) (w 0x2b5e30d8ad696ef 0x2b2a1b4c4c506d1 0x184c5d844bd897a 0x149e2788526898b))) (q (q (w 0x2bfa565c15b178d 0xc440264aff8992 0x247e279891e809b 0x1d2a564c4c91591) (w 0x13cc32f44b98972 0x1d2e30a88e68cbf 0x229208bc619022d 0x5744f548a58982)) (q (w 0x132e265865291cf 0x91a25ec6150979 0x175458142478986 0x90e26082428ca7) (w 0x2f5a260c6171659 0x130c11749eb85c6 0x130e1e88ac4845f 0x27c2596c3111739)))) (q (q (q (w 0x12bc1a74b9d83c2 0x2f843eb4bb18c0e 0x2f864a78ac4978f 0x2c7a607c1c31089) (w 0x1c005800d02c2 0x1edc07c8884988b 0x2114233884898e3 0x1f6c62c87ba98e7)) (q (w 0x316643d88510f3a 0x31d627f801f1375 0x7be2ac81ef077d 0x2fba55cc0f31571) (w 0x225263bc0ed0942 0x31e6459887b08ce 0x223263dcc7310a9 0xf3c5624c7d895a))) (q (q (w 0xdf408984a298ff 0x320e17680669903 0x30e25a8c2cd16a1 0x48a61cc16b002a) (w 0xb44316425f84be 0x321e0378a8e990b 0x5760ae815f0b61 0x1e7a027c057009d)) (q (w 0x10342a84c898292 0x241614b89048aa3 0x2802645cac10629 0x2b7e56f862f8c5e) (w 0x32360b381631401 0x323e18983e11915 0x2d12648c1490ee9 0xeea5a2c8f50d26))))) (q (q (q (q (w 0x98c1724c93892a 0x2cc05a85c0992b 0x326626f8b34992f 0x314264dc4370629) (w 0xfbc0394c518822 0x136c5188a5480e7 0x327e20d8a54993b 0x173c57cca9515f1)) (q (w 0x1f6426488789943 0x32961b88a409947 0x2a163f98a850945 0x329e54681210c0d) (w 0x32a652a813f0629 0x32ae1ef865314a9 0x32b617782ed136d 0x1dba657c4db0fe5))) (q (q (w 0x30ae17d88dd1856 0x1a464a484c90d21 0x252643b84c90fad 0x32c643d84c90fb5) (w 0x2e0c4de8a211605 0x26f6004867f12d6 0x5dc0f48a0f0c0d 0x1e242be4a0f96fe)) (q (w 0x15f65c18b7f141e 0x21ba3c4c313174d 0x30aa5d3c87f098e 0x44c1bc4c2b8c1e) (w 0x28e61be8a3886f3 0x211642284c90f91 0x17aa4b8c20912e1 0x1ca434d88d7140e)))) (q (q (q (w 0x20c2394c60f0e62 0x1cc665687c70992 0x9ce4b58c3f04e5 0x2ec417082db13f9) (w 0x143c296852f000e 0x281e4ef8333004e 0x1f744e485c30e69 0x13244f786390c0e)) (q (w 0x27f401888450242 0x32a239ac731195a 0x5443038075087a 0x252439a810f0582) (w 0x283c2768aa9140e 0x2e0c52082730afa 0x43e250896b0fe6 0x181c4ab82cd1439))) (q (q (w 0x111413b85c30cfa 0x1f743c28229051e 0xc442284c913de 0x3b408786911432) (w 0x2aa43988cad0942 0x2e0c5208a391386 0x212087c96b0fe6 0x27541e0809103ea)) (q (w 0x109424480050696 0x29042be810f086e 0x1fcc4b58b831552 0x2452042c7f309b6) (w 0x13b41f2849f076a 0x25ac3f9808507d6 0x1dcc2648766821f 0x27bc4b8878484e7)))))) (q (q (q (q (q (w 0x19f626487f30296 0x110c2e1828d0889 0x8a433e811b0152 0xc442284c90fba) (w 0x29546588731195a 0x15f44e183ed04e6 0x25ac3f9808507d6 0xa3439440a98942)) (q (w 0x252428c82e90e1a 0x2c0c21c80a9021e 0xf7c1f683c5137a 0x270c52a8cb10e62) (w 0x25ac3f9808507d6 0x287434485b08153 0x27d43ee84dd0452 0xc4422811b0992))) (q (q (w 0xb040768731195a 0x101430382cd0242 0x2a34087c7a70946 0x29540548c3f1226) (w 0x2a63f9896b010a 0x176461f810f1225 0xf7c52a80a916ba 0x25ac04283eb07ca)) (q (w 0x1cc2042c67f0fe6 0x307c17940a9851a 0x245c0fd80270d22 0x32b4244834b1492) (w 0x9e042896b1472 0xc434189ef04ed 0x152410e82c90e3a 0x1c9421e84dd0b7e)))) (q (q (q (w 0xd741b88aa9004e 0x32b43f984a1093e 0x2a4398896b010a 0x2bc4348410f9386) (w 0x9ce4b58a390f4e 0x43a164c14d0f45 0x9c488841b0abe 0x2a426d845d010a)) (q (w 0x26da054c9c30fe6 0xd2c4ea891703ea 0x2a42748725062a 0x21413983711552) (w 0x1fcc26d8ca312d6 0x170464b8ad48153 0x26da087ccad0942 0x43c21086910102))) (q (q (w 0xdf448b802709d2 0xd2c58185d71552 0x9cc1b88653062a 0x136c04280a912d6) (w 0x27bc19f40278fe6 0x43e1f58caa8153 0x2143f9896b004e 0x136c6528272804f)) (q (w 0xcfe3f9802712d6 0x16fc12d80e70549 0x17442fd8a7d0886 0xcfc52a81a90836) (w 0x32b43f9802712d6 0x327c1394027810a 0x9c4b58c3f1226 0x9e33f80850fe6))))) (q (q (q (q (w 0x22d43df8a0b10a9 0xc4c20d8a96810b 0x9ce175803081cf 0x29b219fc003070d) (w 0x514244843715ee 0x132665787f3004e 0x1fe274807f02cd 0x15f63d784c70f59)) (q (w 0x19f601382f114cd 0x19fe43e84c710d9 0x245a344c1390055 0xc4426d834b0272) (w 0x1fcc013867d0992 0x20c4263882e8993 0x131c3c84691995a 0xbac013470d8f1e))) (q (q (w 0x29f452885bc8e53 0x145c5fa47318bf6 0x328431982630b16 0xbec10481150d2e) (w 0xb341458a690946 0x29042af85770732 0x259453286910e1a 0x183c26d86bf18ae)) (q (w 0x9c0a281470282 0x265a39ac4c90fe6 0x45403f8ca104ba 0x32046528a850f4e) (w 0x136c62b8a6d0d12 0x9c0a084c90e6a 0x296442146898fe6 0x32b401884c70192)))) (q (q (q (w 0x19fc17584c78d22 0x5140a0857d0e1a 0x1a243f980270e6b 0x1dcc6528b968ee7) (w 0x1fcc26484db08ea 0x315a264ca6d0d12 0x1322344c5cf13ba 0x1cd23b9c7f3021e)) (q (w 0x9c3f98a5b01ce 0x9ca39aca6d0992 0x157c30185c31496 0x1a5c46b86330b1a) (w 0x299446e82090d2a 0x5140a3870d0c72 0xf140138cad0c1e 0x1cd45348ba70d22))) (q (q (w 0x20f2139c4c90fe6 0x13243f983eb051a 0x4544284691995a 0x10e422284a10452) (w 0x2c0c34888b10b86 0x22cc41e83150ee6 0x29b40138cad10f6 0x9cc1f283eb07be)) (q (w 0x2f8a222c4c90fe6 0x1e2c3cf878d0896 0x32b43078a4b0bda 0x112c04288408897) (w 0x1a4c34a896d11ae 0x4542c08c2b0062 0x12840a0814501da 0x29543b985c30872)))))))) (q (q (q (q (q (q (q (w 0xfac1f684451606 0x32b43f9827307be 0x21653684c9004e 0x15f426386890cfd) (w 0x9c656814109b2 0x1c343f980850992 0xfac1f28b5c822b 0x1fcc04284c907be)) (q (w 0x2143948114810b 0x21601387f3028a 0x291208ac56b15a1 0x21433e8a6d06f6) (w 0x2165ac8027804e 0x9ce0138103092d 0x252c222c02711dd 0x131e0138a888897))) (q (q (w 0x2f3a264c5d31469 0x9c4c9457d8a6e 0x21841e788888c1f 0x19fe30b886e8cfb) (w 0x23d2344c6171119 0x25e40964691804e 0x84c3424697804e 0x1ca62b58b6e8e1b)) (q (w 0x1cd63e683cf0fb5 0xada3b9c2930c49 0x9c269479197fe 0x1ebe013898a89a7) (w 0x316a3f9c0271685 0x85c3f54831804e 0x6144c44215842a 0x23760138bfa908b)))) (q (q (q (w 0x1db2477c02712bd 0x82446a48f5828e 0x130246ac02700d6 0xba440b44c1804e) (w 0x25260138a8a922b 0x317a4afc56b0c11 0x14dc2cb496596c2 0x25c60bd81fc92d7)) (q (w 0x4c413c81ff00c6 0x1a6c32a868305fe 0x9c0964279804e 0x4c60138130825b) (w 0x135a229c02708a5 0x9c09744d7804e 0x4ae013812a825f 0x1262495c0271255))) (q (q (w 0x9c24b4499804e 0x135601384d4892f 0x116a22cc02708b1 0x9c22b445b804e) (w 0x126e013849a88af 0x24c222ac02708a9 0x9c1d74931804e 0xec601383b0875f)) (q (w 0xeca1d6c0270759 0x9c47943b3804e 0x25e60138ab091e7 0x242a4c4c02715dd) (w 0x9c308490b804e 0x1d6601387588c23 0x2c824c5c0271549 0x9c4da4993804e))))) (q (q (q (q (w 0xe9601383a4936b 0xd1a4dbc0271575 0x9c53a4347804e 0x19e0138066937b) (w 0x2c02099c0270265 0x9c47f49c3804e 0xcbe013832e91ff 0x2f220d9c0270365)) (q (w 0x9c3a749f5804e 0x1d2e013874a8e9f 0x2ba2487c027121d 0x9c5f84a07804e) (w 0x45e01381169417 0x2ff2343c0270d0d 0x9c37d4a0f804e 0x112601384488df7))) (q (q (w 0x2b4a522c02717d1 0x9c55e4a4b804e 0x129e01384a694a3 0x11aa248c0270921) (w 0x9c045446b804e 0x122e013848a8117 0x31aa52cc02718c9 0x9c62c4a65804e)) (q (w 0x23de01388f694cf 0x199a534c0271905 0x9c0b44667804e 0x25fe013897e82d3) (w 0x2d12536c027159d 0x1b8c2224027804e 0x2a162d28a4094eb 0x136a4bfc0c712fd)))) (q (q (q (w 0x17643ff4a89950a 0x296c23a855a8fff 0x201c3ee455b9512 0x2a2e36d84589513) (w 0x2a660180a90f8d 0x24ea552c2eb02a1 0x251c3a6427d84fa 0x1c041d949478b9e)) (q (w 0x14a42cd4701863e 0xbc403345298ade 0x2aee4be845a9563 0x21dc3eb8aff1071) (w 0xfc42c88ad0957b 0x4b44668c00959f 0x2b56035813095a7 0xa92574c1fd00cd))) (q (q (w 0xfc44ca4aef84ca 0x1a4c325897895ef 0x19ac463812e9603 0xe542c6466b81e6) (w 0xf54376872709aa 0x17ec29a8b6c9643 0x12ac26a4b438bfa 0x145c08b4b45878e)) (q (w 0x26964d283b0822f 0x4ba056c0ad0245 0x84c3bf412381e6 0x192c37684d696b3) (w 0x10ac052869e96db 0x20962bc8824974f 0x2a825e4c5d91469 0x149a0f3cb1903ce)))))) (q (q (q (q (q (w 0x18d409645278346 0x38c04d812c97d3 0x1954308409b817a 0xe61ab803897e3) (w 0x9a1abc1ff0f5d 0x9fc18a40278c2e 0x14cc2868501034e 0x15ac4818b1884ff)) (q (w 0xd441a58a789207 0x206e40d83c294f3 0x1b862d886e10935 0x1b324a4c40d1291) (w 0x8a44b343fb87f6 0x2fee36d81988d9b 0x126a5fec3c50759 0x4243ef4c01881a))) (q (q (w 0x30ae1088066983f 0x1df236fc6df0935 0x2e444554c3f829e 0x316624d835d06c6) (w 0x15a262dc2f102a1 0x1954097456996f6 0x269456a46c38d86 0x12c03049a580d6)) (q (w 0xe7a025c3bf012e 0xbbc0a840978426 0x1fea5bdc29f073f 0x28b44d64c5f8c3a) (w 0x17dc6088c5e98cb 0x16dc29a8c6b8af2 0x187430d88949903 0x181a64fc2f91907)))) (q (q (q (w 0x15e43014ca193ba 0x32a630b88549947 0x3052656c6171169 0x1f40c84c6598ca) (w 0x6460e581cd0006 0x22c20e5c61d1121 0x136c6414caf8c36 0x32ce30e88929963)) (q (w 0x187444b86cd1069 0xf9c1f08bac996b 0xc542ec8adb18ca 0x32de63283e707c2) (w 0x16742bb85351695 0x2d2e162859b1542 0x32e6412826318bd 0x17d65a585930be9))) (q (q (w 0x165a65ac1031969 0x23f465c85f518d6 0x17d65168c65196e 0x20d2635c61d112d) (w 0x164c2fe4cbb8c3a 0x286c4128c5e997b 0x14dc26d8cbf8c12 0x2d2c2fa8cbd0b2e)) (q (w 0x312a2facc65196e 0x17d46584cb78c36 0x17645bd85fa9963 0xf941ef831518ca) (w 0x2dee2fa8c831962 0x31942ec81451941 0x32c41f283df062a 0x312a650c5f51906))))) (q (q (q (q (w 0x180c53e8a130ae6 0x8a44284c4b9606 0x312e2ec8c4a997b 0x542660c35d1801) (w 0x31945bd8ca11896 0x32c41f283df062a 0x2dee2fa861b1906 0x52c2ec89dd1461)) (q (w 0x2efc5ae49dd9906 0x17ec4ee829b196e 0x31942ec8b7b14fa 0x32c41f283df062a) (w 0x194a2fac5f51906 0x10142068caf1526 0x181c1318cb693bb 0x28b465b4b7b9722))) (q (q (w 0x17ec54a826318be 0x312e2ec860714fa 0x3204650c8fd0bf9 0x2e5c1b883150a6a) (w 0x312c5168495128e 0x17fa625cc4b193e 0x17d2640cc110542 0x320a2facc651896)) (q (w 0x542625cc1508f6 0xd2c18889170272 0x22ba632c5f508fa 0x185c5854c9f8c2e) (w 0x42c05684a09963 0x20465882e102e2 0x11ec63280670422 0xd2c188891713aa)))) (q (q (q (w 0x165c2bc809306fa 0x17d4625835106aa 0x120409c8154815b 0xd2c1888917135a) (w 0x32e2056c5f5015a 0xa0a085c9ad11fa 0xd2c6258c93015a 0x2ba2056c5f50622)) (q (w 0x317c2ca83b7034e 0xb04131810b0322 0x181c53085790bf2 0x10f421b87550942) (w 0xdc418a85f508ea 0x25420aac37b015a 0xf04031813b025e 0x3b453081550b22))) (q (q (w 0x17d423a84370942 0x4ee0568371062a 0x152426f872518d5 0x72c09d864d0e2e) (w 0x11d43aa8cb309d2 0x10dc21e837b06ba 0xdc418a8a610abe 0x54209dc5f5015a)) (q (w 0x2aa41e08121026a 0x181c09d89ad07d6 0xc5421b84a1087a 0x4d605685f506e2) (w 0x2aa4090813702a1 0x4ee21e8607135a 0x2ac44a8897f12a5 0x4ec23a8bb910e6))))))) (q (q (q (q (w 0x12840768135062e 0x17d422e8315086e 0x320a09ac371015a 0xdc409a8c151482) (w 0x138c2de41358bea 0x2a9c1bc807f05ca 0x1cbc090857b02a2 0xc5435f85cf18ae)) (q (w 0x128c3d38a55172e 0x3054641847f08ea 0x1fe09a80ad0bea 0x1e9c21b8a9b0849) (w 0x4d405685f5093e 0x5c4658413b80fe 0x1e9c0aac16f02da 0x26b41f58ae31472))) (q (q (w 0x1fe09a807f0276 0x1f8c09ac6170f41 0x54430382df0a8e 0x267c18a8aa9087a) (w 0x117403e807b1666 0xfac05680630bea 0x4e43ef407b935a 0x117423b87a10fc6)) (q (w 0x166a09dc61700c6 0x15dc1d0814b00ba 0x21fa02ec3150912 0x1ec02e86170276) (w 0x295c18b8af50bea 0x26b41f580ad077e 0x2bd457b831480bb 0x2f7203dc3eb08ea)))) (q (q (w 0x42c4f18c5703e6 0x15dc18a843d185e 0x14ac4818b1903ce 0x1fc57a83bf1696) (w 0x17d4056805d00f6 0x208c12e8c468277 0x13b40d38c570b7e 0x30bc295850b0a26)) (q (w 0x240e68ae882db 0x165415e850904fa 0x1afc2df85bb1046 0x32ea0b7cc2f18ae) (w 0x2b3414d895b13b2 0x1f3850a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14647012050793696149510),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,1053922586415644778),(18,1058472916629209118),(19,8120893496),(21,1058466322915647630),(22,1013423729169260689),(23,128106460790951),(24,12483739734),(27,1049431081818857606),(28,977373488317800582),(37,586846450401634976841080094856),(38,1121528813467541680),(39,114363102224523),(44,16616688715103144019930474951534026758),(45,13651113095330943262770),(46,9150670541883144536193),(47,16175161461),(48,130302598029450),(51,174),(57,1085487920612253835),(61,75264524615083421192503496),(63,120410415956097),(65,932341339932188702),(66,9150404802562128052254),(67,1085464278830661662),(68,8892389093356768428188),(69,4722884429816101527578),(73,111611974123661),(75,72845455409657410814574728),(77,86448526675474818955157523),(78,12618090910408166268950),(83,916177787583101432530488442964),(84,100066162573335),(85,13872496542763753201720),(86,113812943536257),(88,57128644878783260614418486),(93,136903694680245),(107,136354476007629),(109,891425031574052344718489354278),(110,12618009843415447429145),(112,117570471193471488694116358),(115,1094503367010066638),(119,123615100178952994481725446),(123,16711647413),(131,14955417426364607916704153666395979791),(132,1121528809910419486),(133,8892339564206429249665),(135,1094503367412687055),(138,8892389113699881304268),(139,8596691698438763839505),(145,1288061931101593614),(148,16616688732437931716369072554770653190),(149,1288046537603203086),(150,157232243359766),(151,157232243359758),(152,157232243326990),(153,846849518089030855946956030024),(154,136349643448344),(157,8892267506063507587201),(159,936862535436583047),(170,1116972981198831745),(171,67706782567828864007012492),(174,203417369329699),(176,91819019944070),(177,94018043199622),(178,98968060395688),(179,124804368777350),(180,4722911480553474293816),(181,14905419600110310195234),(182,616567892931500482128453976262),(183,41377170878460503059157706362030973070),(184,99515601338502),(188,136905372532924),(192,1324087979945549830),(193,1324114368224616454),(195,8523413688831578546310),(199,8523413684433464967302),(200,8634112168222302503083),(201,112443752355270242096021554),(204,12618090910408166268998),(205,129207784661197),(210,70126220951324129169359015),(212,1121520016837714127),(215,117570471175457090184601610),(216,128105185681579),(217,4722884455657577693222),(222,19949416044135956002979846),(223,1342130966025822218),(224,1085496717980590253),(225,9150422813659485626426),(227,1117024664621293736),(228,837765199746654346),(229,126458870636646),(230,1053944578930204810),(238,98967926169768),(242,1085497266528444559),(243,1121528813870252205),(245,1819518574713471015),(247,71335294263840300300902575),(249,767598088254181391570985443366),(261,277328793864097631546246447120),(263,14942268070955837972498),(266,8892168412026620747834),(269,10884029392041627942946),(271,132507057684680),(275,1121531013564604623),(279,57491443542417847953778846112267059206),(280,2312442300355490579888528234397714),(281,503637843795665278203456558679590902759458),(282,8929233021562488823895),(284,7627077366491404415415201427030088),(286,1121529913650503862),(287,837769598330101906),(288,549957784193497929607120731413282958934050),(289,34760233285634986286137366),(290,136905305702613),(291,12765628834750780792858),(299,950361788171845811),(300,126034796609696959604080660),(303,6936791021664173506700),(312,34759975017706601956188174),(313,12765561280206010277919),(316,1072108970798216934692602765334),(318,102266997989522),(319,75264155684705546628858025),(339,136351858475181),(353,16309199036),(354,132506923434160),(356,1013396787307986972),(357,130306356682952),(364,247606446115881701997610811420),(380,123709555376335),(387,29922832695026112912244742),(390,2711851),(402,1058460275534569670),(403,12027664488512367419398),(404,12027736546106405347334),(405,12027736550504451858438),(407,12765561280206010277917),(408,8855364996965891448886),(411,126458401448070),(415,1053962173263995015),(419,1504253408134668358),(423,134703866249397),(427,11879317564),(428,1080977169931051089),(434,2028466291749516073564784185065478),(436,12765628834200420605963),(437,12175256455500821782538),(438,12175328513094859710474),(439,31243321878943707634555287773012210295862385197087),(448,123159866613912),(450,8929278094398979686604),(455,1639371844329496620),(461,74962367014719950362837190),(463,100615784169616),(466,846853145309220565352855535686),(470,1504246261309063238),(471,1504246261309063182),(472,1504246261309030414),(473,1504245711217672206),(497,7626800096939074717809861051875424),(508,123709286916241),(509,1121528814205804689),(513,9187573055923462873301),(515,133605830860978),(522,1085495068646301872),(523,12470512451469814947858),(524,12470512453668838203410),(534,53330340937759),(538,16712040629),(541,130307833077937),(546,3506304),(548,38689205310399632579715103),(549,2891904),(551,1117021357562339383),(553,1540279456911474758),(554,12617969311018801217558),(555,1540279456911474710),(556,1540279456911376406),(557,1540278906820018198),(560,122408203798455938494070850),(565,2066283061724846432270),(569,9150422813660022513722),(577,1117020815726682324),(579,136354476007576),(581,2596448045215476163395107301294146),(584,4722803382067117940761),(586,132505379938511),(587,1558296054712647706),(588,1558296054712582170),(589,1558295504352788506),(590,8634062634125302005960),(594,120410080493651),(595,53330273763357),(599,136355684163789),(604,316941969865886791146456473629),(605,1585329197751697487),(606,1585333595798102089),(607,1058470171944501387),(608,8120623152),(609,100949106403997718168084494),(610,13577348635934797389872),(611,70375254491224),(612,9187573055923462799541),(613,576504185093308433),(616,10551947485560669921311),(617,1585337444088905816),(618,1585337444088905808),(619,1585337444088873040),(624,194620672491619),(625,1482931),(626,100067437764751),(628,15705358563),(629,16242229475),(630,16242262243),(640,1121523315976560841),(643,4219253764885110406635521900691482),(648,11806492700365767991339),(653,123709353738368),(657,14698102867),(658,127558852821063),(659,297137347494716231541116469282),(660,1085496716772851885),(668,1085481323140030609),(669,1121523315305160857),(670,1058472370229600461),(671,9150670557827942711496),(672,12765561280205473407007),(674,132505379938449),(675,1523798),(680,111829881547431942942285874),(685,16712081633),(691,134156593365165),(692,2271899769509577041454780643360774),(698,8043735295270669844679),(702,1121528812863414441),(704,136351656902713),(707,1121528814004543693),(719,16376078517),(722,1121528812930728141),(729,13761568335255637671942),(730,75264524664632913973436616),(731,1121528814205788361),(732,9187573052623585460403),(741,247616118703174372530829410332),(742,1675405039931916340),(750,12617969311018801094687),(751,1080963969751326737),(762,118761148514433),(768,97025189413133808571318328),(775,70375254491216),(776,3539072),(783,14351864145614343323654),(784,1035941727305842822),(785,14499438098204019736582),(786,14315123789751604543522),(787,72846451178023331002023992),(788,14942159955973048975366),(789,15089733908562725388294),(790,15089887040847405711394),(791,132506923581613),(792,3449143),(793,3481969),(794,3514655),(795,3547451),(796,136349642858551),(798,193138594659002634868287946758),(799,3186967),(800,16711622837),(801,1085497268072161425),(802,3547417),(803,75264229273503114548084790),(805,3383583),(809,1094506666551582924),(810,3547423),(811,14499591230488700059682),(812,262473513392650549699564290058),(813,14794739135668052885538),(814,14499591248083033849922),(815,33853944681719847509622818),(816,136905506881720),(817,3186983),(819,576522881220673615),(821,4722632221638019751950),(822,136901546647641),(824,7018293135022669957784852675117087),(825,1121528264047395029),(826,1396182408629731366),(827,14315123807345938333762),(828,3187015),(829,1094503917571096746),(830,8855419053355559501905),(831,136353267327054),(833,3547447),(834,1085494517279621265),(835,576493741612089370),(836,136354072633434),(838,10551947485558790660121),(839,247606446115877198397983440924),(840,3383424),(843,2066283055127776673814),(845,3547457),(846,3219787),(847,2028448957264014187361744988487686),(848,134156593750204),(849,14647165200672710262850),(850,3285353),(851,14942313105852063088706),(852,15052993570294320398402),(853,3318099),(856,1035926881885814886),(857,123615100291544634567647238),(858,1089970077414260850),(860,100949254004974105169363023),(863,16712098028),(864,3514703),(865,184170278240270),(869,3187027),(870,34759827313132582266462234),(871,1080944184179867760),(873,122407096840658888262115334),(875,289712427268365160154757873716),(877,3514711),(879,1292583126337929242),(880,34760233285631686878838810),(881,3514715),(885,1116972981198831736),(887,1441222253462593561),(888,132504909906065),(889,819754099772031030),(890,1288072926217846801),(892,1288077325875011610),(893,4722884455657577725994),(895,136905506963666),(896,31435871780660140250316814),(897,1044962120431968431),(898,2941275),(902,1085494517279613073),(903,4722762847470307696671),(906,931042135182645058132356423741),(907,3416427),(909,3481963),(912,8265069165717538734161),(914,133605831155925),(916,132506923376816),(917,4169450606599229603919),(918,13208413754460270772294),(919,16376488141),(920,75264635376617605148623000),(921,120410617634975),(922,8855364983771751915550),(923,3449203),(930,1288079525166702606),(932,1094503917571219669),(933,4464634536726706651192),(934,1121529914053001416),(935,4464634540575601393744),(936,103367400792108542938767439),(937,1414162721943052317),(939,11437373169657520209951),(940,3408000),(941,932356186829086859),(942,1121523315976634537),(943,262466865186225991416331493382),(944,1099011914909565145),(949,124807925784691),(953,117270269065076169429549090),(964,133056813555917),(968,94906506713487256108621874),(979,14698496147),(983,8590426160),(993,1035951624051876045),(994,12618090908207934595091),(999,4888640139939716515792737502068939),(1008,16376045725),(1009,3247018808625449869326),(1011,819735405792378934),(1013,837768498281513018),(1015,927840490828922958),(1016,75264487762135368276238540),(1017,8590426168),(1019,981883686357368922),(1021,1008905284121591904),(1023,1121528812863660241),(1025,133605831123122),(1027,1288077325875011598),(1029,28723388447),(1031,1116992773615460380),(1033,1044962122311000233),(1037,8634058125027579117706),(1038,27506309415048039130251290),(1039,284758853980834210783664201807),(1040,1450157),(1041,1121528813870096557),(1042,132505111339181),(1048,32342160285471891861487630),(1058,1121523314097250473),(1080,981884780364947479),(1081,15033442390),(1106,827014676888993628745944915982),(1115,1639370194860736556),(1116,1288079523287638030),(1117,12322934001327489499206),(1118,196819561537571),(1119,119311240405195),(1120,113813011112078),(1121,1040448076048335047),(1122,10551929466763845296145),(1123,2629919),(1124,9150621011627119288416),(1125,1117015865104793657),(1126,1288079525166702614),(1127,708176663915671796788658708502),(1128,932357836364963985),(1129,8523382166934332694682),(1130,38689795547643950917664785),(1131,3449209),(1132,3088705),(1133,7302553858654636807934968194465862),(1134,66526963794000),(1135,8264979067335235330075),(1136,1094503917638443206),(1137,2914918868503522131982),(1138,13356420107590024577098),(1139,2028404386284037923462673126735878),(1140,1585320401054597151),(1141,1441222253462618141),(1142,38689205292378633242099729),(1143,3440768),(1144,128457260727661745998151750),(1145,70370824732686),(1146,1013409982387240976),(1147,576527279736946744),(1148,129756936372424),(1149,38689205292379182997913622),(1151,70375254458448),(1152,1085494517682217105),(1153,9187564045425673183439),(1154,1441222257623244817),(1155,8855148803293056737310),(1156,136129065544308750253478729796626371854365),(1157,576527280542253112),(1158,3481959),(1159,544999334170386520),(1160,8892393607397393498168),(1161,129207314825423),(1162,13825957966),(1163,977397681265098894),(1164,116562259992721),(1165,8670987639222433071242),(1166,16376537293),(1167,32947139713123221101887532),(1168,269902968788123804504984715298),(1169,136355683967085),(1170,1080949679992578107),(1171,114363101405199),(1172,96722109052218387995254840),(1173,1585329197751664657),(1174,188574365057080),(1175,911162559004888571988586995760),(1176,15200662114420499546160),(1177,132506923507916),(1178,1013423728900579470),(1179,8634058125577939419334),(1180,8265082710607321956496),(1181,837771247731761298),(1182,1585329197751664719),(1183,2629947),(1184,132506923630800),(1185,136905506832562),(1186,132506923581642),(1187,1121529914053034196),(1188,4722884447410435317786),(1189,3514721),(1190,2892097),(1191,3481935),(1192,123155906568222),(1193,123155503915032),(1194,2842939),(1195,3416379),(1196,1292566082363932698),(1197,123157785616442),(1198,123159933100122),(1199,16175161532),(1200,120410416455834),(1201,1441222253194059793),(1202,1121529909959033000),(1203,3209985700644520189978),(1204,1013426478418354376),(1205,1121528814205796521),(1206,3383607),(1207,544999332492312632),(1208,792729753094307879),(1209,117269494108169190139822114),(1210,4722803379867558158358),(1211,2810167),(1212,1288061931101593622),(1213,3449175),(1214,2810143),(1215,3247018808625449877529),(1216,113650834045464184061886489),(1217,1085497817022742734),(1218,1292563883072307222),(1219,9187527987483609186358),(1220,576491542320398358),(1221,3473536),(1222,1008892638462214160),(1223,1117015865104736310),(1224,2892119),(1225,8296332496021207130562548075782162),(1226,1121528813870252237),(1227,136905506963634),(1228,1094504467595583658),(1229,3416411),(1230,1121528812259319953),(1231,136350046101534),(1232,16644055126),(1233,136905507012824),(1234,2951834874649078054929),(1235,2951834874649078087697),(1236,136355549806721),(1237,8966135548799832473746),(1238,16644833409),(1239,1040450824424702118),(1240,1085494517078286505),(1241,500915750973232424705161973518060919259202),(1242,576493191252230170),(1243,70370824765462),(1244,111829918476942290041921591),(1245,247614002861602096447494873094),(1246,454634856505781752285016908601761049657410),(1247,1035930179346415677),(1248,1089973374874959933),(1249,827016490278240978391219650574),(1250,1878064824006098994),(1251,8633787858466026315806),(1252,8929278060856559296542),(1253,8634085096041432768608),(1254,8265123215508995563547),(1255,132505111175335),(1256,9150670557827942449320),(1257,8486340030308973068315),(1258,132505715417264),(1259,72543814295617704243101838),(1260,11437499272096421175334),(1261,8080619762471717273746),(1262,4949502224333189880500564592877651),(1263,1040445877024571527),(1264,127008760782983),(1265,833263249520951440),(1266,3039543),(1267,113812742193233),(1268,226507985748024),(1269,16174653597),(1270,2028404384168011861222355525255174),(1271,711652309847171095),(1272,98967590625448),(1273,3416435),(1274,576524531696156754),(1275,16711876789),(1276,1058466322848465038),(1277,72846488503903778604712080),(1278,837756402579759239),(1279,1441222257623359536),(1280,132506923581610),(1281,1933429),(1282,1998909),(1283,1288059732078313497),(1284,16376537323),(1285,10552519480646496935950),(1286,111830102944390724457275474),(1287,66526963761232),(1288,1094495119666118810),(1289,136903694655641),(1290,111838994743435552883564642),(1291,1540213),(1292,120410617634963),(1293,1933493),(1294,11585073225236054728730),(1295,1035947225267167434),(1296,134706416476306),(1297,120410818969754),(1298,892989),(1299,1085497268072218825),(1300,1630433364417462346),(1301,1121528813870399654),(1302,132506252411087),(1303,132502963167313),(1304,16711852220),(1305,131953073455153),(1306,1121530463808970968),(1307,3449191),(1309,1058466323519676623),(1310,1080963428250878096),(1311,851282596235452572),(1312,136904298930380),(1313,119311240364231),(1314,576514084724908058),(1315,1121529913046417620),(1316,1040450824827379878),(1317,576493741612023834),(1318,15839223981),(1319,136903694032953),(1320,576504185093275665),(1321,1914089222441615402),(1322,123709286916303),(1324,4722911480553876947000),(1325,132506252378321),(1326,8634058074443668545626),(1327,1933373),(1328,15839469781),(1329,120411087610058),(1330,10552519480646496935958),(1331,86447051377357769156001904),(1332,183),(1333,2068998919981883390543564107759622),(1334,576510784042164246),(1335,128108541304966),(1336,851282596369686674),(1337,119310837670022),(1338,2842752),(1339,133605361361050),(1340,1058466323519627465),(1341,1094503917571219657),(1342,136905573990569),(1343,136903694917816),(1344,14462706763836066160646),(1345,1288077324264357913),(1346,1121528813467672784),(1347,2028466291749516060052333485178886),(1348,86447125038209080540717070),(1349,1932092624492609558),(1350,1103511116020621519),(1351,2028466290842674116885172300431366),(1352,127007620407462),(1353,1099011915513651410),(1354,1999021),(1355,1053962723422486732),(1356,129206509478058),(1357,9187573055922657452232),(1358,8855450584058294812829),(1359,7505387856700126030729720984199195),(1360,1121528813870252208),(1361,38689205292383034577305622),(1362,102814807425168),(1364,123709622419609),(1365,1121528814205796553),(1366,8892375602350840471697),(1367,13208386729564038815782),(1368,159),(1369,129207784546474),(1370,15772115117),(1371,129207784562893),(1372,34155069304961331884171281),(1373,1292580927314640918),(1374,69519949954308827798454286),(1375,12618469225971206258775),(1376,9150670554527931408584),(1377,133056679338189),(1378,12322888959833724805134),(1379,13577312604388730871887),(1380,3247018808627060531226),(1381,30225285546889652440727562),(1382,16711639221),(1383,596758131924656327539518218446),(1384,8707921672962785788108),(1385,10552375365460568563734),(1386,1288072926217814033),(1387,1657386792259280913),(1388,129207314800794),(1389,9187577559523492823249),(1390,15839109291),(1391,1085496717980680366),(1392,1765440743427858438),(1394,1117025214511448281),(1395,103915124400186),(1397,7600896314770914394139),(1398,8855274911783164182555),(1399,1103483625746530456),(1400,114363102478471),(1401,1044962122311254216),(1402,1035942277397692616),(1403,1121528813870391501),(1404,134152902312092),(1405,1040455772629491847),(1406,41377110003992174872425757957728575646),(1407,3209985700644520189966),(1408,1445687918059560982),(1409,134156526633164),(1410,16309387477),(1411,1040445326933483655),(1412,1121528264315805900),(1413,1116991675178483832),(1414,1121529913046376658),(1415,810742502202261534),(1416,1058462474557808840),(1417,100949475365906288218857546),(1418,851278747542053002),(1419,1116992772810154000),(1420,1121528814205984976),(1421,112443752355270242096283730),(1422,14698496027),(1423,1040455772562309254),(1424,15200693639617891115056),(1425,9187573055923462799573),(1426,16617114724944771795730637837180223498),(1427,16712040661),(1428,132506990485703),(1429,1085496717980950733),(1430,1008923428546789520),(1431,103372086810108639601950742),(1432,123616539322239865447612450),(1433,8892371089404894494864),(1434,13355924648408021327914),(1435,12507189738243388162054),(1436,98967724851368),(1437,1094503917571063974),(1438,14697521179),(1439,14697521227),(1440,16175161525),(1441,9187564034978970435768),(1442,12987084341976249262157),(1443,8486439136441965019275),(1444,579425459663903088503338655944),(1446,1094503917638443174),(1447,1117025214175502509),(1448,175934545535104),(1449,13651113095330339184727),(1450,91819019985034),(1451,136355684122836),(1452,8929309596504143314960),(1453,130306826453197),(1454,1121528264315732168),(1455,2271889873848535090615370251567138),(1456,124806650757288),(1457,98967590600871),(1458,133605360902291),(1459,8929151952371149840465),(1460,9150566928848098377817),(1461,901329760518984575619112189995),(1462,1292603468309790800),(1463,132506990485680),(1464,8855419025868774957083),(1465,8265123232005697019962),(1466,132506923630768),(1467,12322906976431257542726),(1468,136905507045564),(1469,73753330492104735764840577),(1470,1035951623917658314),(1471,136355684122841),(1472,136905641001160),(1473,133055605498061),(1474,1085494518957547718),(1475,1630361895557636173),(1476,1094504467595583690),(1477,7600878270131204579382),(1478,7626800101776549144912080545464376),(1479,8486321992267675230262),(1480,15772237997),(1481,18777373921608059924081185396179214370),(1482,226507985715248),(1483,133055605539018),(1484,129207314391179),(1485,136903225057464),(1486,130304208887976),(1487,1089991520575693005),(1488,123314123386407213708361757),(1489,1693423836756484184),(1490,14698102859),(1491,16617236416925606785221221818539524102),(1492,59822521210098784730603259450071048264),(1493,1094498969366208720),(1494,136905037021384),(1495,1121528813870317752),(1496,9150675064174335721653),(1497,1878064824006230066),(1498,247604330274300416515931127814),(1499,1044962122311344334),(1500,136903761952921),(1501,12064621012759039246370),(1502,1121528814205984944),(1503,15772000413),(1504,9187564043226314383566),(1505,136904768413877),(1506,1751932143837470730),(1507,8486430102296889712670),(1508,1121528813870317781),(1509,8929278094398577017033),(1510,911193692718559914615343013959),(1511,1121523865061089449),(1512,1121528814138753193),(1513,15089945614031377539106),(1514,13208413748962376736809),(1515,16174776493),(1516,1121523315976298665),(1517,132506252411092),(1519,13355924648406880313355),(1520,15680196381248863199246),(1521,11437499272096421175318),(1522,1121521114201645228),(1523,1053941280395296874),(1524,235847324745750),(1525,16174915772),(1526,132505379864764),(1527,981870484633411611),(1528,2351232),(1529,75264524642109965081100456),(1530,136905507012792),(1531,8265123242997524987979),(1532,83566574952471),(1533,15827824379233628250182),(1534,1504317179809054790),(1535,711654509138894875),(1536,12765664862997775466522),(1537,100065758928919),(1538,1085495067438088337),(1539,123709555286215),(1540,11437373169657520111647),(1541,134702188298408),(1542,1441222253529718809),(1543,1116994972370542650),(1544,134705208270977),(1545,6863008500583537827867),(1546,16644964481),(1547,9187406391946964574286),(1548,1062953428391919772),(1549,1324114368224616471),(1550,8670956117324985655441),(1551,1085462078800461854),(1552,1040445877024596103),(1553,252569993078367505851036745734),(1554,1914089222441812010),(1555,129207314800787),(1556,1058466322915647623),(1557,16174686377),(1558,1121529913650028701),(1559,1121530463808970936),(1560,355821206282387470),(1561,1121529912375025817),(1562,13872496536165609562167),(1563,13208332681419566997542),(1564,16616688715104353277841031299877453839),(1565,1117005969499996217),(1566,1085496716705767594),(1567,1080987615895617552),(1568,9150404814659709632569),(1569,1121530463137374361),(1570,8523413688831377244328),(1571,1094494568299462824),(1572,9187573055923462873297),(1573,131955959603329),(1574,792729752825872427),(1575,111829881506892948957519927),(1576,19109680895795185690677187267669344262),(1577,1085496718316142761),(1578,12618550336945597931607),(1579,16712097980),(1580,856727049117737930675729326106),(1581,96217737658512),(1582,71032730817082911062605962),(1583,1008905284121591937),(1584,34759975017706603835285526),(1585,792729752825061391),(1587,8043618117555973234715),(1588,8043618171433854951451),(1589,133055940403314),(1590,8670987639219748421766),(1591,837753100084912186),(1592,8486484144393913065499),(1593,1008908579233275962),(1594,487301631484064890391735115939970007236679),(1595,945841687614447643),(1596,1117024664016519257),(1597,1117015865373171770),(1598,9150566911255912357917),(1599,100949475365906288218857486),(1600,75264192569185943292158081),(1601,16107962497),(1602,123616354679162591376637986),(1603,16617195854583186365523331486006263823),(1604,1089957431218159640),(1605,9150670554528199868616),(1606,1085496712611577990),(1607,9150670554527864299720),(1608,981871040697942032),(1610,851282596570955932),(1611,133605830647955),(1612,109412029908202684592807978),(1613,119311173255368),(1614,1121520016770588860),(1615,136355146375274),(1616,9187564043775399035049),(1617,16376537261),(1618,9187491979034602627275),(1619,8670956120073764577435),(1620,136351925149754),(1621,8966198612391372660943),(1622,136355683246194),(1623,133057014145138),(1624,1116991675178483841),(1625,128657893892202),(1626,4908897776232188555270432938721311),(1627,1080962878159519873),(1628,72846045709979068413575297),(1629,123157517180982),(1630,8855274888140710928435),(1631,8892393616199325646977),(1632,12766061192959392145434)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2404126 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x317c2bc88230c19 0x5ec36e868303e6 0x31ac13f850d0332 0xc5c1dc816f09da) (w 0x11742958c2f02da 0x24cc03f895d10e6 0x125421b843d07c2 0x15e453041f38bea)) (q (w 0x742d9427f8bea 0x164450d8c5e8507 0x256a160c5f90a6e 0xbc41748951196a) (w 0x98c62f829d00ce 0xb04303828510e6 0x10f403f895d04fe 0x2b403d813b092a))) (q (q (w 0x13a42dd805d0bea 0x24cc21e843703e6 0x1ec09d83e1092a 0x17605685f500ba) (w 0x1f6a03dc9691905 0xc5c03187e30272 0x21ec3ce83bb077e 0x11d423f807b0c36)) (q (w 0x117402e8c151906 0x320a02ec0ad0bea 0x24cc18a8c1508ea 0x17405685f506e6) (w 0x2d1c2d2838680f7 0x1ec6478b488273 0x2b44d68c1507d6 0x17d209dc05d00fe)))) (q (q (q (w 0x181213fc13b150a 0x16ac42885c305be 0x1b5432a89f3119a 0x544063809d0dba) (w 0x137c03382f10fb6 0x1e744558caf081a 0x9fc43d8889114e 0x1ec52083990d7e)) (q (w 0x186c02e807f08ba 0x25a409d85f508fe 0x4ec05685f508ea 0x2c6c060828284ff) (w 0x25ec39b809d0332 0x1c644724283881a 0x16ec63584df0506 0x11e41c387950076))) (q (q (w 0xf84213843d086e 0x185c1ae845d117e 0x25744398c830276 0x1fe442c81cb00fe) (w 0x224c27485f500ba 0x4e413f861d00f6 0x4ec13f8c8300f6 0x17403f80ad0bea)) (q (w 0x30bc08581568273 0x2ee402a843d087e 0x15dc0498387062a 0x7cc4818b1903ce) (w 0x2b42fa89ad1906 0x24e09c805d00fe 0x50409dc6170f7d 0x55e07c8103133e))))) (q (q (q (q (w 0x181c0f9c2df1549 0x10340ab881c84ff 0xa0e13f85471952 0x16fc2718a69047d) (w 0xc5c1418cad086e 0x30541f580510782 0x1a2418983870012 0xd7423b807b00fe)) (q (w 0x24c23a845d00ba 0x181c15e85f5087a 0xc5c1418cad0b7e 0x1a2402883eb0782) (w 0x11dc03d8387182a 0xc4c21e843708ea 0xd7403f85f508ba 0x3052028c09300ba))) (q (q (w 0x286c65842839666 0x165c2978283041a 0xfac55483990b36 0x2b42fa8c150912) (w 0x144049813900ba 0x2b630d885080a3 0x2072141c61b0f75 0x2222160c40d01f2)) (q (w 0x186c3ed43798c36 0xa0c08181410743 0x2b420682c1103a 0x142c18b81f30a8e) (w 0x18242768caf0be6 0xe641bc86bf0c06 0x11fc03d8a4115ee 0xd7409c809300a2)))) (q (q (q (w 0x17d422e807f00ba 0x17630d879c80a3 0x3b407a896106f1 0x1fe30d887a80f7) (w 0xde435f8271195d 0x245c1b8839900c6 0x1fc4bf83170776 0xa0c1d0805d00f6)) (q (w 0x117423a8a4115ee 0x53c0a6814709b6 0xc4c244409380a2 0x289c47c4139861e) (w 0x246048891683e7 0xb0618a86850696 0x1cc030809700cd 0xc5c4bf813480c3))) (q (q (w 0x32a463b8061126e 0x10dc30382db0a8e 0x15e465882c1087a 0xe409c893303e6) (w 0x24c60a899f1202 0x51c26d845d1842 0x24e028814f029a 0x27f403081750071)) (q (w 0x53c0a6814705ca 0x181c530857900a2 0x2d1c1c384a1087a 0xc4c499809316fa) (w 0x305426d84370622 0xcc10b804a812f 0xb6c0aa8cb100ea 0x15e41c380971432)))))) (q (q (q (q (q (w 0x29845a389330c0e 0xc44189843d086e 0x30545be8051029a 0x2752019c09309b6) (w 0xcc244834b0122 0x1440a784db182a 0x1afc2068cae8067 0x2df43e1839906f2)) (q (w 0x2a0c327897b08ae 0xc540a6828300f6 0x174063847b08ea 0x1440a383a1029e) (w 0xcc542845d00fe 0x7f2019c4db0126 0xe401180790426 0x6443e7806100ce))) (q (q (w 0x2b342bb8bb9143e 0x42c617856b05c2 0x15e462f8c110c0e 0x144641899d197e) (w 0x42c2fd8033135a 0x15e462f8c110c0e 0x26b4641899d197e 0x320a011c0510066)) (q (w 0x8c02883ef07da 0xcdc19f8a1e8047 0x18744314033926e 0x23c436c40398046) (w 0xc7c40f87510abe 0x8b4370404b89be 0x6e42b440518826 0x41402840618376)))) (q (q (q (w 0x1174025887280a3 0x1d82025c0391906 0x25740258c6b0b9e 0xd542fc404b935a) (w 0x16ec54d80b704fa 0x127203ac5cf132e 0xc3c5e5407b8b4a 0x13a4025807500f6)) (q (w 0x320c4d680231966 0x24ca025c2a90396 0x26b402580758b4a 0xba4033404b9906) (w 0x2462e7838480f7 0x12e025807b12b5 0x2fd40d68cb90c0d 0x25045db84ed0b9e))) (q (q (w 0x8c025852b1542 0x24ea025cc83135a 0x96c05b8c5f053a 0x24e4d689970b76) (w 0x72a04bc61d0eed 0x11742af881f1782 0x257465988730072 0x8c1fa8933152e)) (q (w 0x10dc21e85bb18d6 0x26b4641804b0a8a 0x320c025854514c2 0xcd4014816e8217) (w 0x13b42748a9702da 0x42c21e84371266 0x26b4011854507ea 0xa6641804b06a2))))) (q (q (q (q (w 0x834108843518bd 0x1662085cc83135a 0xffc1ce810b0b0e 0x12c1a880670052) (w 0xa601189ad1906 0x12e0148a41193d 0xa40118a410cfd 0x4e62ad8cac8217)) (q (w 0xa430b8a411151 0x5be26c802882ab 0x18dc6548157056d 0x13742a4871d057a) (w 0x2a5c34483630e4a 0x157c025810b0046 0x87430382cd160a 0xc4c499843d0b7e))) (q (q (w 0x7ce21b802908ea 0x185c3d080c91081 0x167410b827e84b7 0x207c65881550a5e) (w 0x181c2af857905b6 0x126c0ab8ca916fe 0x10f422e86d51336 0x42c1b1816f08ee)) (q (w 0x7cc09c840d0096 0x24cc54b86891342 0x11d40118313086e 0x624033404b8052) (w 0x13b40cc83170a2a 0x55423b809d04b6 0x2684085804b0ea2 0x1a240f9813908ba)))) (q (q (q (w 0x8c21b8933152e 0x12e189802908ea 0x42e18a8355176d 0xe143448923103d) (w 0x19fc22e81551342 0x42a0aacc9f0046 0x12bc499815509da 0xa409c804b0046)) (q (w 0x16940148a410217 0x322a085c10b02de 0x5bc2ad804b09ee 0x22a20aac3550052) (w 0x209465841578c2e 0x5bc0aa81570a5e 0x182450d80290ab6 0x316a0aac16f0b2e))) (q (q (w 0x32c42eb860705c2 0x19c55689d50422 0x15dc554831506aa 0x156c02581550af2) (w 0x20f2025c0290216 0x2334056410b85da 0xe8432a80a905d2 0x1524178871d05da)) (q (w 0x1afc523855f09ba 0x12c60a847508fe 0x181a0aac48d0052 0x1a34466828315ce) (w 0x305423f805d00fe 0xe820b7c0290096 0x12c0b781f385e2 0x8c5ec8bb70be6))))))) (q (q (q (q (q (q (w 0x229a0b7c04b182a 0x28c0de425b8c36 0x153c54f81d5002e 0x207c281803d0486) (w 0x229c4e184df063e 0x1c6c486894f10b6 0x266c24d89f30db2 0xd8c20684570daa)) (q (w 0x1b7432a816f0c36 0x13b422e802308ae 0x554657840d0a86 0x556025807f06c6) (w 0x1fc0aa80c703e5 0xa460a847f00ba 0xbbc41e41558096 0x5560aa806682df))) (q (q (w 0x3b422b897d0259 0xe645ad84a3080a 0x7ce285825a837b 0x29cc4f985ab09be) (w 0x109422b80050daa 0x13b46578023080a 0x17cc2e185430d7e 0x17406381bd0c06)) (q (w 0x1fc55883a108fe 0xc540aa837908ba 0x30540148c4b08ea 0xc7c0f942438096) (w 0x1284076897f062e 0x180c27685f30486 0xe8406381bd0d7e 0x17403f845d1562)))) (q (q (q (w 0x305423a831508fe 0xde42a180291896 0x21aa0aac04b02aa 0x299a0dec0230c36) (w 0x1df432a82e9029a 0x27403586dd00ce 0x7ce09280c704e2 0x1a6c17b828b02dd)) (q (w 0x5ba121c61b0dba 0x28cc121809d0192 0x7cc1d082f1028e 0x32bc56182cd06f2) (w 0x22ac2b886bf0c12 0x17403f845d0c36 0x305423a831508fe 0x6f40aa80291896))) (q (q (w 0xd941d740298096 0xc644bd894f08ae 0x269432786510642 0x125a025c06b0262) (w 0x1a8c07e86e7096e 0x253c1d7835f151e 0x8a413d41559336 0x14ec62c8cb683e7)) (q (w 0xc8418c825b06ca 0x253c1d7807f063e 0x269c32686511336 0xa0c5b8806b1172) (w 0x52c50983a10efa 0x201460a8145029e 0x136c1e2861b113e 0x90e1bc8c830052))))) (q (q (q (q (w 0x1944223846302a9 0x47456a804b0c9a 0xe840a880c700d6 0x227c42d88050c3a) (w 0x320c01484db078a 0xc84121805d06f2 0x2ac430d877d0632 0xd8c5bd88aa8097)) (q (w 0x19344cd849b06ba 0x277434685fb14fa 0xe841418b710bb2 0x51c0a683f307f2) (w 0x305418f825b0096 0x320c01484db0c36 0x12e121805d06f2 0x27740638abb0d19))) (q (q (w 0xe8414185d90ce6 0x51c0a683f307f2 0x320c01484db182a 0x9c606389a482ab) (w 0x9c413ecab10741 0x186c02581550efa 0x320c01484db078a 0x12e121805d06f2)) (q (w 0x2b3430382dd196d 0x12c43d4155982a 0x1b3441e404b8c36 0x51414f83a115da) (w 0x2b41428c83182a 0x2b41cf82a4815b 0xe5c1c28bbf156a 0x173c657807f172e)))) (q (q (q (w 0x8c3208cb7152a 0x136c1fc804b182a 0x2b630d8c830052 0x90e5cd8b9f0801) (w 0x305401180ad0cc2 0xa426d83f90096 0xa8c12140ad9906 0x173c64184db0046)) (q (w 0x90e60a802914fa 0x96c18f89a504f9 0x69c41e85130192 0xd241a98b9b179e) (w 0x1fc5cb8397062a 0x29f42e7824300ba 0x30541fc877d015a 0xa426d83c50c36))) (q (q (w 0x3252025c04b1906 0x2a542fd8a7d02aa 0x12c54e85d90c0e 0x320c60a80290046) (w 0x2f6c3ff84da8097 0x18240f1859880bb 0xa4049866080ff 0x78c3044093935a)) (q (w 0xe5c4b58cbe815b 0x26b40118555022a 0x90e5938bda82ab 0x96e27e87050935) (w 0x1e02138c3fd09b5 0x1b0c1d7427d8c2e 0x127c250835d01da 0x55e579815684ff)))))) (q (q (q (q (q (w 0x8c07689a7063e 0x13b41fe827d1342 0x180c2c88a090836 0xf141fb827f0872) (w 0x26b452d8ab1133e 0x137c0ab42838096 0x1aec38b89f3142a 0xa0c251835d075e)) (q (w 0x4e42768c9f0b22 0x10e420d8a090c06 0x2ac44cf802304fe 0x12c52d83f7078a) (w 0x52c09d4157935a 0x4c445c80c7026a 0x2d4c09c4135935a 0x45458285c309ba))) (q (q (w 0xd8c64f856b1412 0x19444f9894f075e 0x55c34481350c9a 0x8c1e283f114b6) (w 0x12c4d68ab1133e 0xa44d684db1342 0x1ac138827c826b 0xa44d6899f026a)) (q (w 0x156c09acab10096 0x49c22d41398096 0x1af44cd897b0936 0xd8c18f86b90d76) (w 0x103426f825a8277 0x256c049810318d6 0x317c1b185d9159a 0x32cc274831f062a)))) (q (q (q (w 0x14d429b85790aee 0x166c16281cb0a2e 0x4d40258aa10b3a 0x31aa0abcab112a2) (w 0x4ec202840d0b76 0x28240e58cb309d2 0xf142a285d91792 0x19c04b821302ae)) (q (w 0x4e44a8895d00d6 0x4d4558804b0052 0x4ee3ff85448273 0xa402e813910e5) (w 0x2d0a09cc1350096 0xc5462f84390b3e 0x14d429b85791306 0x1bc4011859d0b36))) (q (q (w 0x19c03580970426 0x4d409c805d12a2 0x4ec0258ab10052 0x1744a8806b012e) (w 0xa40258ab1026a 0x317c4108728812f 0x14d44a38bc3070a 0x15f4011830f0622)) (q (w 0x4e60258029026a 0x2f0c62f857900fd 0x12c01481350afa 0x28d42e78a2080ff) (w 0xd740e587a7093e 0x19444a783af158a 0xf145348cbb100e 0x25c09a804b0052))))) (q (q (q (q (w 0x24209dcab112a2 0x14ac58c89410aee 0xeca048ca351792 0x25ec4a7845b167e) (w 0x201c06a864f0ca2 0xd7407688e282af 0x16d212dc49f0942 0x3b409742718ad6)) (q (w 0xd7438384a30caa 0x32cc26f870109fa 0x2a6c63584eb04e2 0x4e403f851704b6) (w 0x72c18f81571976 0xa4011813b0122 0x254404b81350096 0xa402e88731562))) (q (q (w 0x229202ec1350096 0x17643288a09129e 0x136c5ed8807078a 0x72c44288771072) (w 0xa42be805d012e 0x12c55881730212 0x52c3d4407f826a 0x21c40548cbb01ea)) (q (w 0x25c0988807025e 0x424014857d00ba 0x4d40258ab102e6 0x25741b18cb28123) (w 0xecc1e284db1282 0x244328894f158a 0x17404b8029063e 0x24609a804b0a6e)))) (q (q (q (w 0x151c5ed8afd09b5 0x14dc558802910e6 0x13b209cc1350096 0x14dc4d1875d17a2) (w 0x4e4048807e8277 0xa402581350276 0x2464f58c5e80ff 0x12c0488c110fc1)) (q (w 0x22f4030409180fe 0x1442a4854f170e 0x137c38b8a370646 0x193c618883111c6) (w 0x282c0818c6b0c9a 0x13a44ad83630126 0x30445a08acd1966 0x254404b857f02ee))) (q (q (w 0x24402e895d1562 0x12c29581cb0a2e 0x1c044394051826a 0x554659836309be) (w 0x15e435f8c6b09d6 0x14ac0e5805118be 0x25c09a804b0a2e 0x14602e895d00fe)) (q (w 0x21ca049c61d1399 0x31ac4ae849b081a 0x4d401480511346 0x24c097864d1336) (w 0x254404b805d0122 0x2e4465940919562 0x2574048835d06c6 0x8a4235405d80ba)))))))) (q (q (q (q (q (q (q (w 0x254c65d895b050a 0x32045e18acd0bfe 0x31ac02e8c5f1822 0x4d401480511346) (w 0x2ac44a8807f012e 0x40c36f874480a3 0x4d42ad805080bb 0xf141d7404b8096)) (q (w 0xe4014824280a3 0x12c0de80230cfe 0x136c5ed85d915b6 0x6f401c80230cfe) (w 0x1822011c0290096 0x4ec3f785791046 0xc52014ca350bb6 0x2c645b085770a02))) (q (q (w 0x176c014849503ce 0xa651a8bc90276 0x8c01cc6911729 0x17f414281ff0097) (w 0xabc2a5407f8b3a 0x195438b82fb025e 0x18443ac87eb0d26 0xba403180830d22)) (q (w 0xa1459c800d03fa 0x176435a85fb09be 0x1ac418a8161132e 0x2c003816517ce) (w 0x164c5ce8b61001a 0x157c2bc85770ad6 0x1fc29b85350046 0x16b413682fe8107)))) (q (q (q (w 0x1a4c51b873709fe 0xbb4323869111de 0x145c01185fb0b86 0x5944cb86b509be) (w 0x2804003800f1672 0x2c00689f116c2 0xe2006c57f0a6e 0x8c358800d050a)) (q (w 0x166c0ff807f0a6e 0x2094304400d8106 0x364fb8083001a 0x2eb2007c40d08b5) (w 0x1074221407f8b6e 0x23ca041c26702e2 0xa4006409181aa 0x212447587b2801b))) (q (q (w 0x2b4c42340938046 0x2b6c03f409794ca 0x36006822707c2 0x1fe2aa839715a1) (w 0x4d600682ed102d 0x13f44c4845110bd 0x17dc2fd8517050a 0x16c42e188ef146e)) (q (w 0x1cdc43382290b5a 0xa409a882f11de 0x210a09cc023001a 0x344368139122a) (w 0x159c16e823e8273 0x16f45098c17016e 0x19842e787310b76 0x4e205bc00d026a))))) (q (q (q (q (w 0x13a405b886d09be 0xa400688670a86 0x2dc5048868816f 0xd5c5ba4135801a) (w 0xb340ef87ef0a6e 0x280409a85db0c12 0x2dc434856b0046 0x2d445bc4135801a)) (q (w 0x15ac09a84eb0cc2 0x1a4434980b710d2 0xa60118029001a 0x2de57983490a15) (w 0x13f209ac6331315 0x8242c64139863a 0xe4319892e82ab 0x52c3c741579316))) (q (q (w 0x5de5f4868082e3 0xe341b6830d037d 0x9cc24d81d3008e 0x18dc37182bb056e) (w 0x40c2d8873b0e72 0x6f636d845a808f 0x153a0e5c9c50eb1 0x116a113c15b02be)) (q (w 0x4ae24d812b0756 0x262a121c0230f5d 0xfbc2cd425b929e 0x9f6529898a84cf) (w 0x17f213fc52f0b39 0x262a141c5f715de 0x2ee4330429f8e36 0xf041b888c28547)))) (q (q (q (w 0x1352152c919077e 0x92c11842a987b6 0xabe1e784d68463 0xc601882e91031) (w 0x1c52160c51715ad 0x2d7a16dc5c30abe 0x9b406d42f78342 0xc664af84ec861b)) (q (w 0xc8628784e50781 0x9f203bc0770781 0xb745eb427d86c6 0xcde17580a8866b) (w 0x103419fc3630935 0xd56419882f1076 0x1a7a1abc0231251 0x150405084290082))) (q (q (w 0x543718a45065e 0x26dc2228635025e 0x183c263834101e6 0x540dc89ec865f) (w 0x26dc09782b9007e 0x1d644ab84450c6a 0x117c23286a88683 0x1a4c3a3898086bf)) (q (w 0xf341e486a886cb 0xe7e169824286f3 0xe8618f8a8b0889 0x4c0eb825313d9) (w 0xbfc04d80e3033e 0x1dca009c13101ca 0xbf417d8201040a 0x38e54384528137)))))) (q (q (q (q (q (w 0x23c01080e90069 0xd6c28983c1034e 0x11ec298832d0bfa 0x4e00982fa8043) (w 0x153a01ac0230eb1 0x21c43e8408f853e 0x2152072c19908b2 0xd5c42340e9851a)) (q (w 0x94e544883e833f 0xa7e444810310a1 0x27421abc0410c3d 0x26d21adc1730af2) (w 0x25dc5f143ab8452 0x24cc01443b788b2 0x7842a981cc8793 0x116a0f0c1fd009e))) (q (q (w 0x354076888b0a46 0x20fc3ee86f909a2 0xf0418b82ed05e2 0x116c2148418879b) (w 0x77c2ab43f188b2 0x2aec09643f38c12 0xf0c0768405062e 0xf321fac4a3093e)) (q (w 0xa1445a8b5d1736 0xe426086550db6 0xfd41bd8611088a 0x1f74176883f01aa) (w 0x2e0c2bf80231562 0x20fa1fac85300ce 0x18c41382ed0122 0x8c55887dd07ea)))) (q (q (q (w 0x2d9c0a688968123 0x18242af858d079e 0x1ebc39382cd1382 0x244011886d0d22) (w 0x29a441f409190fa 0x184432a887d0df2 0x1f74048888b0206 0x24601188531562)) (q (w 0x1ef447481490469 0xf141f68979112e 0x1e443e83cd01aa 0xbb441f8ab10fba) (w 0x18941438756846b 0x1b403780e111ce 0x228442e82530df2 0x20fc55887dd1012))) (q (q (w 0xf361458c8884a7 0xab431281af1311 0x1ef41e682fb059e 0x228442e80f301fe) (w 0x1a4c55887dd1012 0x5aa1e6c0230d22 0x18a415b83f5859e 0x32c068806d11ce)) (q (w 0x18dc32a89b7025e 0x21b41e680230c22 0x1bb432a86db046a 0x21743488611088a) (w 0x2ac43ee88091142 0x1dfc176883f0046 0x81c1048203104e 0x782048c8530122))))) (q (q (q (q (w 0x99c1df83c1005e 0xbb41098079180a 0x2fc43a2402f87de 0x22c4017806683c3) (w 0x4a409742358122 0x344143828905a2 0x23cc01c87af0caa 0x2eba01cc0230c22)) (q (w 0xa343cf88b51772 0x21f2133c2850516 0x2ac43ee88f301aa 0xb3c31243cd8046) (w 0xfde09381af056e 0x26dc4c480e112e5 0x184431b88e707ee 0xb443d743f78046))) (q (q (w 0x1a4c4b183f70402 0x19403480230d22 0x2024450885d079a 0xbb441f8ab10fba) (w 0x8d43bf885300ce 0xf360768ad8846b 0x104e1bf81c50ab9 0x22d2212c2cd12bd)) (q (w 0x99c5de82fb0c02 0xe5c4af84eb059a 0xb1450085590a2e 0x7d40fc856b16ea) (w 0x7d6176883f0046 0x3b45ba86f516b1 0x10e42f584a10a2e 0x2ac43ee8a090b86)))) (q (q (q (w 0x1a5446b86930c96 0x222c268887c887f 0x99c5e488b5087e 0x2ac43ee831314c2) (w 0x13ac176883f0046 0x1a4c325856b1402 0xe5c58c8b56887f 0x15ac2ac843f062a)) (q (w 0x1c0a21fca0109d6 0x15ac59487290a5a 0xe5c13382fe8887 0x8c5ba894103fe) (w 0x22d40ff89fe84cf 0x99c282852b03fa 0x15642758443087e 0xbb441f80231402))) (q (q (w 0x9c403f42678ad6 0x1ca42b58bbd09d6 0xa343134271858a 0x257c1668271116a) (w 0x99c0f68b750a2e 0xbb441f886d0046 0x7d603388b103ea 0x1954436825310f9)) (q (w 0x94e01186110d06 0x15340768ba51115 0x7440ec82b904fa 0x1c5c308863703ae) (w 0x302443e42678eb2 0x99c1298195033a 0x22b44368ab10fba 0x20fc01186110d06))))))) (q (q (q (q (q (q (w 0x1b403783f684a7 0xbfc01c82d10512 0x8c348869305fa 0x21b441f82530073) (w 0x22844048ab10fba 0x144413a425390ba 0x99e0118195033a 0x7d441382ed04a5)) (q (w 0x24642982350122 0x29b20fac37b097d 0xdec4604235818a 0x9c623982ae84a7) (w 0x17f213ec28b08d5 0xabe2fc85d91486 0x224221fc14f0ee9 0x148c22b44439396))) (q (q (w 0x3a231c8ef12f6 0x4d42c7400f863e 0x16e02d8886826b 0x11ae1e084d913ad) (w 0x2a2c239c0230889 0x11e651987ae88ef 0x2252240c47514fd 0xd21acc3590e42)) (q (w 0x1f743eb89c91766 0x127662481e6892f 0x12de14d85d3185d 0x10f44ea8a5b0909) (w 0x12fe6178baf1542 0x114a26cc0790781 0x192c4f444e5880a 0x27545ed45038046)))) (q (q (q (w 0x119c2694505862a 0x144629b859c8a13 0x148e2ea841b0b7d 0x11f61a9847d09b5) (w 0x194a010c3e50041 0x186415443e58626 0x153e30c8b208553 0x2bd22abc6171209)) (q (w 0x186c46a455b968e 0x15a60ad86588acf 0x20a17bc4f105ed 0xc145d3408384d2) (w 0x15ee1828c5084d3 0x1820b4c61d02d1 0x8c17e406182b6 0x15f63098a5885fb))) (q (q (w 0x2b3a2c3c6190ccd 0x28240b6459187d6 0x164e37c803082db 0x136a2cfc28d0f8d) (w 0xefa2d2ca2d1956 0x319a165c8c10596 0x135c59745b397de 0x5922dac6db1296)) (q (w 0x6c42cb45b789c6 0x2acc2b6807f0b36 0x1e4c06288328363 0x1e3414c88548b2f) (w 0x218408188428beb 0x40c19f45f78f9a 0x1e5411a8848867f 0x17fe3e98881106a))))) (q (q (q (q (w 0x18065058c69025d 0x183a11ac2350f1d 0x23241f1460d87a2 0xf8e4d488951132) (w 0x20aa309c59f0fbd 0xa3445940e981d2 0x12b41974617907a 0x4560d88114865f)) (q (w 0x210a0d8c5871165 0x7a435f4235846a 0x8d441741e998ae 0x1d9a11ac7cd10c2) (w 0x4ba30cc7db0412 0x8c225461b96da 0x18762eb87e08897 0x1c22313c31f08a5))) (q (q (w 0x1572319c1330cf2 0x13a320c555173a 0x255415d464787d6 0x194e20682290936) (w 0x196641c80d50fad 0x115c41c80c90f31 0x101422b46678c4e 0x1a1606a85468cff)) (q (w 0x2142344ca410bf9 0x844288468d879e 0xe3418189bc8a23 0x2cc4a14303875a) (w 0x326c2df40b3816a 0xc5205ac5d709c6 0x2d40b28b611006 0x17745c58658816b)))) (q (q (q (w 0x114c5e3845708a6 0x10c0e885688d3f 0x1e42021c2b7056a 0x1eba15bc7a305a6) (w 0x29d412346b18c32 0x3d45ff87aa8d6b 0x29f207acbef108e 0xb4c3d646b98b9e)) (q (w 0x20bc37a876c8d77 0x26dc22280d50c6a 0xd9623683648d7b 0x1e82361c14d0ee9) (w 0x1dba366c023181a 0x304c41946d5829a 0x1b7635c89648db3 0x1ac236fc21118a5))) (q (q (w 0xf4c0aa46b18046 0xf4e63a84fc82ab 0x6c643781b11131 0x135447484651741) (w 0x1b9e14c87828dc3 0xe2e1c583930a91 0x68e0d1819709fd 0x25921f9c57307e5)) (q (w 0x315c33086b904c6 0x13fe2738c9684c7 0x1ae642784df1099 0x1f4a380cb8f1075) (w 0x1942381c83512ce 0x2b541e8806b17c2 0x1c1625789328ca3 0x1c1e51d8a790629)))))) (q (q (q (q (q (w 0x96a308c0230c21 0x7a413147158046 0xde0da803684c7 0x6d63a48a7b0629) (w 0x244a38cc467141d 0x10e4581471d8836 0x1034081849a8e43 0x22845a988748e63)) (q (w 0x1d2627a84ef1106 0x1e643aac14b0f6d 0x1f442a887d88eb3 0x16d4222475d8fae) (w 0x1d8604080668b6b 0x13e1bf804f0ab1 0x5a20bac1751479 0x53c3b2437f88ce))) (q (q (w 0x1dfe22e85dc8ee7 0x1e465b18b611455 0x14a42cd81ef0391 0xf8461e83730ada) (w 0x14de29b8ca08a53 0x97e11f8a7104bd 0x56c0af8b351001 0x224c35a88628f3f)) (q (w 0x20a417887de8d6b 0x4b403480e08f7b 0x1bbc09440698262 0x24617480908253) (w 0x314503828f1309 0x1f3e0fa8c5c851f 0x3f44db80a10935 0x209a222c4450dc6)))) (q (q (q (w 0xe4c49040918122 0x103c066812a8727 0xf3c22683b08257 0x14ac05b43b18b0e) (w 0xd0c17b440f83ce 0x1fcc15689888fbb 0x9a3f0c023136e 0x2b02236c29908da)) (q (w 0x17943f947e3861e 0xd7454f47ef8046 0x1ffe25084050946 0x243a400c581004d) (w 0xfac03f48098b86 0x96e12d8b76902f 0x301240cc7411635 0x2cec048481d8426))) (q (q (w 0x12a42558676903f 0x209e62b80909043 0x8a41d58b3d0395 0x1db4035882e9063) (w 0x1e04035886e907f 0x1e74064883c90a7 0x185630a84d690b3 0x24242dc3eb077d)) (q (w 0x39c04845c18b82 0x6960d2850c81cf 0x24242ec0d50061 0x3cc3df485f9286) (w 0x1a0c308486d8f7a 0x21d60a687be90e7 0x1efa265c0230995 0x8c4794877827a))))) (q (q (q (q (w 0x21fe30c804a90fb 0x24943d7488b8c26 0x1e423d7c02310a2 0x2e82264c1e70992) (w 0x1bc09380ef12ea 0x8c09a40ef8046 0x4ae07e812a826b 0x225e428872d1099)) (q (w 0x67411482870085 0x22864cc80908087 0x24211bc2370121 0x175c04845d38ba6) (w 0x16f62de80908baf 0x2422ddc5bb0121 0x139c04845bf8b7e 0x13b62d084ec89cf))) (q (q (w 0x135a17fc02305fd 0x8c26944d78046 0x173e2e7809089a7 0x17b22eac5d50121) (w 0x8c2f745ed8046 0x17a601185e88bdf 0x17c22f5c0230bd5 0x106c04845f18046)) (q (w 0x107e20f80908837 0x1632210c4210121 0x8c2c4458d8046 0x162e011858a8b13) (w 0x24226ac02309a9 0x8ec04845d18ba2 0xbee01182fa8477 0x28822c7c0230b1d)))) (q (q (q (w 0x168427548a58b42 0x22b60118aa289d7 0x242263c023098d 0x8c47648b194ee) (w 0x22e60118988916b 0x23ea35fc6bf0121 0x2c1404848c38046 0x1c3e011870e9193)) (q (w 0x2d5a1f2c3e50121 0x2c8c04848d58b42 0x100e201809091c7 0x1a42470c8e10121) (w 0x8c48546918046 0x8e6011823891cb 0x262a473c02311dd 0x8c4da48ed8046))) (q (q (w 0x200e401809091df 0x146a478c023136d 0x2e24048451b8046 0xe162d0838491e7) (w 0x24247cc5a1172d 0x168456148fb9536 0x240e2d08b7e91fb 0x242257c5a1095d)) (q (w 0x1c94048439b8736 0x1bbe01186ee8e4b 0x23fa482cb650121 0x284404848ff8046) (w 0x6ce01181b29217 0x242487c02313e9 0x265c04849139756 0x183e011860e922b))))))))) (q (q (q (q (q (q (q (q (w 0x242203c4070121 0x26ac048492197ea 0x1a1e01186869247 0x242330c6610121) (w 0x16845c1423d847a 0x19ee33d80909253 0x21237dc0230df5 0x8c22440858046)) (q (w 0x12e601184b88893 0x2912497c0231745 0x8c525493b8046 0x251e01189629287) (w 0x12424a8c02314a1 0x8c5c644918046 0x22e011808a92a7 0x242245c0230915))) (q (q (w 0x16845d849559526 0x23de01188f692b7 0x1e224aec02314d9 0x8c13c47898b42) (w 0x258e616809084f3 0x2d122dcc5b90121 0x8c4a449658046 0x25a662380909293)) (q (w 0x2424b5ca470121 0x268c04846ff8dfe 0x1d363a6809092e7 0x242475c02311d5) (w 0x8c33542a38546 0xeae01183aa8cd7 0x4a1a0c0230681 0x2d3404840138046)))) (q (q (q (w 0x9c6011827092eb 0x26a0abc02302ad 0x8c1d0409b8046 0x23e011808e8743) (w 0xc62197c023065d 0x8c28443198b42 0x118e01184628a13 0x24225bc4b70121)) (q (w 0x127404845a58b4a 0x125e2d08496893b 0x2420e5c0230395 0x2c3404845238a46) (w 0x186e011861a92ef 0x2420f4c1e90121 0x8c35e40b38166 0x1b7636e80908d7b))) (q (q (w 0x11e230ec61d0121 0x8c3f944798046 0x55601181548fe7 0x8d20f0c02303c1) (w 0x8c37042358046 0x17fe01185fe8dc3 0x24205ac0b50121 0x13fc04842c38586)) (q (w 0x6d60da809089ff 0x183235ac0230d69 0x16843a4460d8046 0x98e13180908e93) (w 0x242094c0230251 0x1c74048410f821e 0x8c2d085b48e3b 0x16862d087048b6b))))) (q (q (q (q (w 0x96a222c0230889 0x8c418425b8046 0x132626480908047 0xbf2048cc330121) (w 0x189416882b303a2 0x1a6c144828704de 0x249442842b38c6e 0x20c6104804a8e0b)) (q (w 0x22624bfc2d30fe5 0xa2c3f9498198fa 0x261616687f29307 0xd3a4c4c2291171) (w 0xd3e30486070aee 0x262e47684df1849 0x265e44084671119 0x1f6c3e989070b19))) (q (q (w 0x266628c8aae920f 0x2e4a4cec06313cd 0x2dcc263499f87ae 0x161c42149a19092) (w 0x26224d1c8511092 0x26963ce883d0516 0x30624d3c45d098d 0x26a62bb86091046)) (q (w 0x23e24d5c5871079 0x10dc1c249ad94c6 0x168c22949b5952e 0x145c5d085e90676) (w 0x7fc0e8859d0c5a 0xd7417e854d0a92 0x10dc303849f059a 0x1a443a383c5087a)))) (q (q (q (w 0x23b438d84730db6 0x11740138293052e 0x15241908700887b 0x120c1ae834b13aa) (w 0x26d421e88f9062a 0x1844476869b0e36 0x2b942af883b09da 0x20dc42080d71206)) (q (w 0x1334018882d0fca 0xf143d484ad1066 0x28a206bc45d09ae 0xd742808aab0e02) (w 0x20ec49488f9062a 0x12fc380432189da 0xd742a4828503fe 0x127c2af87f305fa))) (q (q (w 0x28c421b8a61059a 0x23b4349871b0642 0x1c1c5dc883b0d22 0x1c045d443219252) (w 0x1e2451b8b191072 0xc441b89b511ce 0x1c4441785e1107a 0xc8441783cb0d4e)) (q (w 0x12c4259882d106e 0xf1441e80d700ea 0x12b4419845d09ae 0xb3412140758f52) (w 0x157c2c2860901af 0x23e4380835d0a92 0x15fc5ae83110a02 0x1c6c276883b1252)))))) (q (q (q (q (q (w 0xb5c121432191da 0xa5c149899f0c5a 0x1c1c190884102d2 0xf5c4178ba11252) (w 0x20dc26b8075127a 0x12c422e882d0fca 0x1d63d484ad1066 0x1d2190ca250b19)) (q (w 0x20ba03ac9a70896 0xe741cc81550776 0x12bc481883d0abe 0x11fc554814f0eda) (w 0x66418b86910e4e 0xc422e84730db6 0xe7603a88351066 0x11cc36d809d066e))) (q (q (w 0xcde018845d1066 0xa5406f8059023d 0xb4c07c88eb0dde 0x1f9441b83371056) (w 0x1a443248693105a 0x3043d48199003a 0x1b6c04e839d0f16 0xc422e883308e6)) (q (w 0x2741ce80a911ea 0xc422e84730db6 0x16603a88351066 0x11b43c48aa90f15) (w 0x20d401888411206 0xbf2060c05900ea 0xb343b68b190bbe 0x20bc30481470cce)))) (q (q (q (w 0x11fc65287890152 0x10dc45f80c11482 0x20d402c89ad08ba 0x1b6c348869300ea) (w 0x11e206fc03108e6 0x26a43f385130316 0x44433382cd0be6 0x18243018733028e)) (q (w 0x32943c480a9105e 0x1b6c22e8a4108fe 0x128402a831708e6 0x26b4018845101be) (w 0x30403a883500b2 0x1db404682fc80ab 0x51c1d683b3059a 0x1e24054882f0c12))) (q (q (w 0x304520847f194a 0x11cc34986c100aa 0x1644d6835d0d22 0x20e202ac075106a) (w 0xe842f984770a4a 0x23f4417860309da 0x3045208ca50f12 0x20d402c89ad00aa)) (q (w 0x156018845d00ea 0x206a02cc1450b01 0x6a419283bd06ea 0xc5c031883f1252) (w 0x1f1c22e847710fa 0xc402a814d1482 0x200203ac7c71806 0x52c03a884108ba))))) (q (q (q (q (w 0x25ec473407580aa 0x1d204ec09d011b 0x20ea03ac0550282 0x187c30483690ae2) (w 0x131c19d88210162 0x1f9441b8bb911d2 0x1d441a845d105a 0x11cc37186910dda)) (q (w 0x3060208c008163 0x208430f8101025e 0x34c50784c70676 0x1b8c31a809d019a) (w 0x2c442080df88e6 0x34c06686db01ca 0xc4206809d08e6 0x117441687e5106e))) (q (q (w 0x20cc3e38075106a 0x1aa464282fc8163 0x12a08fc3d7133e 0x179435482d11662) (w 0x62e2e285c70fde 0x6a63e380a912b9 0x11741048a2d1079 0x5343b680270096)) (q (w 0x1f1a14ac5811082 0x21f2192c81105e2 0x1c9c19043378152 0xf1410486910486) (w 0x20f40a684db0eda 0x20fc19b432180ea 0x5040a587c7145a 0xc86190814d00ea)))) (q (q (q (w 0x209a1bac2850095 0xc8406bc20901ae 0xe7641e814d0eda 0x53441f814b066d) (w 0xef60a087c7066f 0x136c23d84750e99 0xc841ce83bd07d6 0xa560a58294873b)) (q (w 0x5043e38337073a 0x181c15e823e866f 0x1a44349439d89c6 0x10f648688ec877b) (w 0x3b437c8137010d 0x151449c80310946 0x9ac4128a5b092a 0x232430481e316de))) (q (q (w 0x21e30886550af2 0x2abc3f9826d0b59 0x28dc426884f0d72 0x129209bc8e70e6e) (w 0x8a404585af01da 0x170c4128397026e 0x2eb428b88e70e6e 0x77c2758a010a6a)) (q (w 0x15e430482cd1046 0x166454a8087066a 0x4de2bc860903c6 0x2f5a136c0e90fe5) (w 0x3cc3de4335930a 0x22c19a828d101e 0x2f5c17182cd04d6 0xbea171c087026e))))))) (q (q (q (q (q (q (w 0x170c2f54335851a 0x9ac171826c872f 0x4dc5eb82dd059a 0x2ef41068bf2826f) (w 0x2ca45c2426d82e6 0x31cc25c87c885bb 0xc43d588471092 0xdc07542e384d6)) (q (w 0x30244ec87c8806f 0x1c4c186819281d7 0xa2432d862d0e7e 0x297c3f9430d850e) (w 0x212c3f4844b861a 0x28dc2bc81cf0afe 0x114603d88e70e6e 0x15e42288a4d0d71))) (q (q (w 0x1146275862f0bc2 0x2f5c52680e91309 0x293442644758af2 0x15e4135847508a2) (w 0x1edc169808a88a3 0x2974186447598e2 0x56c0db88831402 0x287415a828d01f2)) (q (w 0x73c2bf82d311d6 0x18dc34d822909d6 0x239c39b8a370c22 0x4dc4f5845108ea) (w 0xc3426f87b881f3 0x77c3f98a01051a 0x1e943da8bd7059a 0x28dc39b847501f2)))) (q (q (q (w 0x15fc275845111ce 0x3e609b89eb039e 0x90c40781ff1779 0x232c04941cf8fe6) (w 0x170c14685ea8127 0x166428b886d152a 0xb3441181e3143a 0x3e44f5857917ae)) (q (w 0x239c46b86110c6e 0x9b4411831883bf 0x280c2f5426d8af2 0x3a417d869511ae) (w 0xc662cc851710aa 0x11462f588d905f5 0xb340f181df0631 0x3e41368bd7149a))) (q (q (w 0x114207cc57904d6 0x26040e741df851a 0x4dc135860f03be 0xf142cc851713d6) (w 0x73e2bc835b0b36 0x145c0e781df1131 0x3e40f485790b32 0x328a056c579015a)) (q (w 0x166a056c0ad0b86 0x232430481e314b6 0x297c07c80ad0af2 0x306c13a40ad8af2) (w 0x7843e340f984ee 0x26ba0e7c82b1066 0x53c3b641e38696 0x1ea455c876c84db))))) (q (q (q (q (w 0x26f213ac337029e 0x11cc30786c1068e 0x20dc47f845f08ca 0xf3c018848d105a) (w 0x25f409743198a86 0x18ac365806d074a 0x34c35486770d66 0xb7418a434b819a)) (q (w 0x139c595856b1192 0x12f41e3834a85bb 0x20dc420898f0e32 0xc4246882d0fca) (w 0xd2e239894b099a 0xd2c284842b0c4d 0x13340188841131e 0xd2e239894b0db6))) (q (q (w 0xd2c1d2c56b0d7d 0xc6441e82dd1072 0xd6c04443199056 0x15ac30482dd074a) (w 0x53c41f866b03fe 0x1ea409280a90746 0x20f2044c82b066e 0xc6441a808904ea)) (q (w 0x22609280a91056 0x16f42108a710c15 0x1d3c2af85c312aa 0x11f441a83cf0e56) (w 0x20f411e88410736 0x139c22681250152 0xc7c41c88e10a2e 0x9d604483170062)))) (q (q (q (w 0x302c00281c1031d 0x106c40189551246 0x9d4595852d062a 0x139c40f88e10356) (w 0x22418b831f1072 0xf1447f40898062 0x9d603a883508ba 0x199c3a884090b95)) (q (w 0x2f0441688371072 0xf2c41e893309da 0x47422e83a3079e 0xe4403a883500aa) (w 0x30ba18cc0311772 0xbfc37982850bb6 0x13b40ff81a51026 0x24cc55081e70a56))) (q (q (w 0x696348869304ea 0x1da1a5c4ed0fe1 0x12440cc87c7062e 0xd2c03bc7071066) (w 0x69441e83db0eda 0x2ee43c5803104ea 0x239c4bd8319105e 0x1d441a84c711fe)) (q (w 0x9d403b41a588ba 0x20bc5dc878b0062 0x23fc473897b0632 0x117403a8835098e) (w 0xce246803280ef 0xd2e2048433121d 0x172c353840d1031 0x1db403b87010696)))))) (q (q (q (q (q (w 0x20b441b83d707b6 0x131c1c88055023a 0x1d441a845d11fe 0xc42f088e70e6e) (w 0xd0c09c4077834a 0x4e6380834b0b96 0x1dc41e89330066 0xc6441781a51072)) (q (w 0x47441688370062 0x131c1c8827500aa 0x1d441a845d11fe 0xce4738a3712f6) (w 0x20b441b81391071 0x131c1c88055023a 0x1d441a845d11fe 0x4ca03bc8e7146e))) (q (q (w 0x13dc0188133881a 0x10ac31982388273 0x19e409c41a58866 0xc40d285cb0cee) (w 0x23fc46b897b0722 0x13dc22e84c711ce 0x15408e882d106e 0x21042bf8075106a)) (q (w 0x1db40a484868273 0x20f402a88ff07b6 0xcc22e8075106a 0x1bcc170895a834b) (w 0xf644f5876d1202 0xcc0d281390672 0x15422e882f11fe 0xaea09cc075106a)))) (q (q (q (w 0x3640dc822d020a 0x2084353863f02d6 0x24cc00e833b1076 0xc441e809d0332) (w 0xa6414b8293023e 0x23fc41687e5106e 0x239c4bd84ab0952 0x1a44349803512ae)) (q (w 0xbac41581251082 0x1d441a84c70066 0x62a06cc83308ba 0x36447b88e50686) (w 0x23fc41687e5106e 0xbac41588410956 0x1d441a84c70066 0x39206cc83308ba))) (q (q (w 0x3643e3803101be 0x239c019897b1082 0x1f9441b845d1066 0x36603a8835105a) (w 0x20bc09c870700ed 0x121c0a4876d07a2 0x36424680550062 0x1d441a845d11fe)) (q (w 0x4f405840338066 0x15416f86090f12 0xcc189830f090a 0x5243b6407780ea) (w 0x2c622e88ff07a2 0x1540588929105d 0xcc189830f090a 0x300202ac075106a))))) (q (q (q (q (w 0x74066867706ae 0x78425481030676 0x15441980e5013a 0xd447f897b1336) (w 0x117401884c711ce 0x20d441687e5106e 0x1f1c019838900ea 0x204200ec0771056)) (q (w 0x20d200ec01d05e2 0x2a3a02ac82f1356 0x1cdc473407788ca 0x212463789a28163) (w 0x28d4132879081b3 0x416108820d175e 0x20d43c5846900a9 0x4e609d8282823f))) (q (q (w 0xa7414d8be51889 0x6960de84728317 0x72a04ac09502e9 0xf142c44175881a) (w 0x72e4a682fe837b 0x183a132c28d06fd 0x8242c64275933e 0x23422b429b87b6)) (q (w 0xaee57688f0853b 0xb7e48785c31605 0x1152175c28d0fc1 0x8fa18cc4d71322) (w 0x2cdc20c423f89c6 0xe840d28429014a 0x23c401e806f063e 0x2c0447540a590fa)))) (q (q (q (w 0x101442f435781aa 0x22e436d821d08ae 0x98a064c0c908e6 0x3540d2435b88ba) (w 0x1066212833486ff 0x145c166805f03bd 0x17e2b5859912be 0xe5a0efc7150765)) (q (w 0xbc440a43978a2e 0xecc1bf87ca8767 0xc06182830110ae 0x209a058c0b10b61) (w 0xbb440a4305859a 0x71a180c301105a 0xe0c4ef8a550ba2 0x19044508ab30ade))) (q (q (w 0x248c13082c702ca 0x23840d585bb0b82 0x139c4f080050006 0xe6a0b2c81f031a) (w 0x200c48985b90b22 0x108c47084e70622 0x634002816504c3 0x107c4bb4165903e)) (q (w 0xf0452a8591038e 0x6360d581610706 0x63400482611245 0x7dc0fd867b1566) (w 0x63c470881f05d2 0x17020c6c16509ce 0x63e40f84e70502 0x207c27382811005)))))))) (q (q (q (q (q (q (w 0x6340c78423031a 0x154c56e418f8012 0x139c173891b0392 0x63c40f818d0312) (w 0x200c11d81608313 0xe0c0da82f882c3 0x5840c4867b1566 0x207c0b2818d031e)) (q (w 0x301c18a416189ce 0x139c55981b502cb 0x2a74172418982c2 0x138c26d82bd076a) (w 0x28042b985d50c0e 0x2acc0da81891006 0x58427388a10cf6 0x5342ea8af88313))) (q (q (w 0x138c1a48401062a 0x71428d418d89b6 0x17544aa841f02c6 0x634199832d062a) (w 0x6d42b58189058e 0x5920b1c1610ae2 0x15c40da81631006 0x1fa0b1c16109ce)) (q (w 0xc3c2ba407f94aa 0x5840b188c915a2 0xcb4588416589ce 0x4c44b78852831b) (w 0x1a4c2f886cc831f 0x63c327864b11ae 0x160428b802517f2 0xbc419b814b029a)))) (q (q (q (w 0x117417282ed1026 0x302c16682bf162a 0xfcc50d85c10b86 0x1cbc30486bf09b6) (w 0x1fc0c68ad102ca 0x58c46488f300ae 0x960c4816109ce 0x4ba02bc3170e1d)) (q (w 0x4b203fc06d0202 0x231c17f41018a06 0x171c17b4161825e 0x13520b1c5ef0bda) (w 0x1e9c08d4165878e 0xfe426d411b8946 0x6364ac812c8313 0x6320c7c26908ad))) (q (q (w 0x1c944b5418d8206 0x7160e582a88357 0x12b40e4c30104e9 0x72e101820705b2) (w 0xc0425584a90dad 0xc5c387803083ef 0x8ee1cb85bc83f7 0x5d2130c14f0b01)) (q (w 0x29aa0bac24b04aa 0x119401e80fd0032 0x27443e88f1034a 0x17a213ac301081a) (w 0xa0628f84fd067a 0x1ff20a3c1470edd 0x57e0ac815f186e 0x135a15ec4670c29))))) (q (q (q (q (w 0x6bc41042bf88d2 0x131c31a83cb00fe 0xb1e180847311fe 0x133c410833d04b5) (w 0x2d0408a425b8602 0xb9e1808b24822b 0x1fca0bbc17704ed 0x30e409142f78e0a)) (q (w 0x18d411281d1033a 0x1a1c4a182f70f5e 0x227c402847311e2 0x1c143dd88510fb6) (w 0x1be443d43498602 0x1f6c07684730c6a 0x446534883d0222 0xe5e210837f8942))) (q (q (w 0xe6e23b83a911fd 0x9ec0f5817f0c51 0x7ae18080d50eae 0x229a1a4caed0691) (w 0x137c0bd83530a1e 0xc5c2d8827b0782 0x239c0d289f30c62 0x21ec20280d5006a)) (q (w 0x13b445582f10fb6 0x42c1cb811115b2 0x42e20e8371062a 0x20f411482e910a1) (w 0xe5c031810b05da 0x35443e81110946 0xbc43ed82ed107a 0x42e1bf806710f6)))) (q (q (q (w 0x25e432689570ea5 0x21440a587db0f76 0x1ac13e411180f6 0x8a4435814d0efa) (w 0x4443ce82bb107a 0x29a441e822901aa 0xe5c03d88510216 0x183a088c87b0fb6)) (q (w 0x60c1e3831f068e 0x18a4315866906be 0x21f407f806f0736 0xc0423986c111e2) (w 0x18c413d819704fb 0x201404c88e71172 0x44444a886b113e 0x1ec42882290216))) (q (q (w 0x1f6c43d80d5072e 0x264534883c8133 0x1ec09e82f68133 0x242426a41118132) (w 0xd64253820111fe 0x1df444f8805112a 0x50c3dd81450602 0x21ec1438289027a)) (q (w 0x1a44376810b0222 0x5bc04c807b10a2 0xbbc04c41118132 0x269442c887a8133) (w 0x1ec42881110132 0x8a40bb4099872e 0x2fe2088c851053e 0x2dac59a4143829e)))))) (q (q (q (q (q (w 0x9340fb416f86c6 0x235c37685ed09a6 0x259c327864b0676 0x35437c8ac91186) (w 0x22cc41e889f0c2e 0x9341a181f68577 0x1bb42f685ef09a6 0x5dc327864b11ae)) (q (w 0xf72096c12d1186 0x6bc364807f00ca 0xc0425488210d46 0x936180846083ef) (w 0x18a2000c3010001 0xc0431542ef8602 0xbde18089b285e3 0x1a9a1acc3010b95))) (q (q (w 0xc0433b437f8602 0xece18086a8872f 0x187a1fcc3010cb9 0xc04311441d8602) (w 0x108e1808992883f 0x1b4a1b7c30106dd 0xc0435944298602 0x6be18081ae88a3)) (q (w 0x247a070c30101c1 0xc045d044558602 0x41e180810688c3 0x182234c3010915) (w 0xc041a040618602 0xfde18083f68683 0xe2009c3010025 0xc041af40398602)))) (q (q (q (w 0xde6180837886bf 0x18f2197c301065d 0xc044cf44758602 0x11ee18086e088f3) (w 0x1a2094c3010251 0xc0441040698602 0x3be18080ee88fb 0x29206fc30101bd)) (q (w 0x1f436740a58602 0xbe174802e8603 0x3d2174c11d0b65 0x3cc4a140f5824a) (w 0xbec1048b168907 0x184434d84858486 0x106c4528b02890f 0x216c52a83df093e))) (q (q (w 0xdf403e83bf0012 0x35455d86f887bf 0xefc48c81528917 0x124418987208923) (w 0xc4c03981528627 0x44c1be807d093e 0x2be2039c3df021a 0x7f45468595012a)) (q (w 0x156433d876b0596 0xefc3ad807303ea 0x14c1be807d0c42 0x128c0018119021a) (w 0xaa43b6400386fa 0x19a039c83d106a 0x309c63640038006 0x1e9c00181670006))))) (q (q (q (q (w 0x119422f835880fb 0x253c30788e9068e 0x25634886ed11da 0x2aba086c41d072d) (w 0x13c2944113887a 0xd7a027c3e10ada 0x33c2268423068e 0xcec1c88268819f)) (q (w 0x17b42d382768233 0x20c43b74153851a 0xc7c3e2810682cf 0xd9c5ef41f5801e) (w 0x2e4111825884d3 0x195c16782930b92 0x604332841f07f2 0x2fc09e879c8173))) (q (q (w 0x18940d7841d0fb6 0x227c4288705059e 0x9bc47840bf900a 0x314088413d8d0e) (w 0x259c2a342238516 0xa7c428822904b3 0xb2e01f856884df 0x1b1c032806d07b9)) (q (w 0x12ac23e83f9083a 0x107431243138952 0x30a41bd807c86cf 0xf7e273892286fb) (w 0x20f20efc31f03bd 0x117447f43f9997a 0x93c1a285268847 0x1bb417e82ff127a)))) (q (q (q (w 0x3140bb424f8d26 0xa3e114828e868b 0x10f650e893f0669 0xd3a248c1af08f9) (w 0xe3430744a585c2 0x11cc36083c7075e 0x85e10b827e8967 0x8be097806f045d)) (q (w 0x1734148825505f5 0x4bc0fb822e8523 0x107423e41f791e2 0xeb41d78019067a) (w 0x8be03f80fd0926 0x6bc163846f072d 0xbee239863500fe 0xf1c1e583cf03ed))) (w 0x7de23986e30c6a 0xb3c16881950415 0xeb619a84c10cea 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1787947744971800582),(1,14698537099),(3,98967590600839),(5,98967590600843),(6,1121528812863610958),(7,103367400792108542871592982),(9,435608955238972847604334823372807269957642),(14,119309226369078),(16,1121523315909451977),(17,8080196385067437056042),(18,1058472921126355058),(19,8120893496),(20,136905372663886),(21,1058466322915647630),(22,1013423729169260689),(23,132505044115601),(24,1491030),(25,977393281540186166),(26,416),(27,576945347090337350419834077318),(28,30226060341671993282936863),(33,6368961373795883989433495803322417),(35,2332739577330310856690096788619295),(37,458800),(38,1121528813467541680),(39,1085496716705767610),(40,1504317179809054734),(42,8855446074959027961910),(43,896264710197272607),(44,1117016414861123641),(45,916146359274931756155043266610),(46,3357676757270472679438),(47,1085496714624704567),(48,277331515976455218006417620998),(51,174),(52,117578587760863920896786449),(57,106394327572149129712468022),(58,1013429225384730678),(59,136129065503743931046839593349617379590150),(61,187),(62,1058466322848497798),(63,1288079526508879883),(65,66196658576711426468036742),(66,1116992773749702686),(67,1085487918330298423),(68,4766908530817115286564888622915607),(69,517946946456313882),(70,343),(71,58830449360938),(72,1121515066619011186),(73,96723216163139477241561184),(74,2028481147936829441297443048382492),(75,10552519497145680912406),(76,131956093378672),(77,117277610963816738579562513),(78,517963990832963606),(82,282281462117727569246540783638),(83,916177787583101432530488442964),(84,100066162573335),(85,13872496542763753201720),(86,16174653495),(88,63228495937586),(89,136899600736370),(90,8006805772276635861106),(91,1044962122311278798),(92,38091735754146744303198525659444054403482143244294),(93,136903694680245),(95,39880612679050762345827399152898752518),(96,104576326557677773400432651),(100,75259838525024071626186777),(103,454633859523945113938808465196839636058135),(107,136896848994321),(108,8855446074959296921658),(109,891425031574052344718489354278),(110,12618009843415447429145),(111,20106906160968600185674331473817387039),(112,14351832620417824284678),(113,465522895143708307142464802077541291606022),(114,846816880043695580120248672326),(115,1053962723623813234),(116,1116994974383554617),(117,767579045237236939775961128998),(119,16617317571326146981724763530482376719),(122,981886983817388059),(123,16711647413),(124,93702598165047054264844328),(128,270246766048395286),(130,9187564043225642967215),(131,1825612476385536330874805383479311),(132,1121528809910419486),(133,1080984320984899696),(134,247613398103517339262421909510),(135,1053966021890269298),(136,4868318102952823195198354429829142),(137,517972787999858726),(138,1085496717980942542),(139,8596691698438763839505),(140,2028471242300673572443619741220870),(141,8080583733674698309770),(143,72543814246064361359204406),(145,1288061931101593614),(148,53171148218447224378777975823697911814),(149,856757880895007686586643243027),(150,164715609117155299606559870837244756705302),(151,157232243359758),(152,157232243326990),(153,6937391256114866212516770131591240),(154,62129386946608),(155,132505849405495),(156,75264524646616315769307288),(157,1121528813870317737),(158,2213875032562933686298),(159,936862535436583047),(161,1013389634442616855),(163,1013412181410529296),(169,931024605758256128664122351638),(170,1657386792527716369),(171,544997683292143664),(174,203417369329699),(175,1612415116274950179),(176,252227969492402190),(177,511804786755282129721090455014657052999714),(178,1585320401323024461),(179,837748703111888952),(180,544997683829080120),(181,14905419600110310195234),(182,75264635367613154807398598),(183,901329760518984575620118863948),(184,1013423176392753176),(186,517963990765641781),(187,2066283061724846440470),(188,136905372532924),(192,1324087979945549830),(193,1324114368224616454),(195,8523413688831578546310),(196,123709555376273),(197,9187518993483393589420),(198,3357577669831192469526),(199,3813563557349565451057300626683036591835922438),(200,8634112168222302503083),(201,112443752355270242096021554),(204,12618090910408166268998),(205,129207784661197),(207,11806898094157930905656),(209,1612345298024603689),(210,47834259308566),(212,6715326495140392427574),(213,1121520566660702322),(215,14351814606019314769930),(216,9150666047629634240600),(217,517972787932479526),(218,1058472920589369458),(222,1657439569421631592),(223,1342130966025822218),(224,1085496717980590253),(225,9150422813659485626426),(226,4169401060403506970641),(227,1117024664621293736),(228,279804675603069035504919257122),(229,18777373921610175654896431445544673314),(230,1053944578930204810),(231,8043618185734217187342),(238,98967926169768),(239,463918595677175822),(240,50031738740750),(241,127008157278374),(242,1085497266528444559),(243,1121528813870252205),(244,16711524466),(245,421969577030705656456758333513648002187274),(247,71335294263840300300902575),(249,11437499272096353927190),(250,3813583975953095399874167421898407295639011343),(251,19109680920556404512522981911174570010),(253,896316387310886943),(261,277328793864097631546246447120),(263,14942268070955837972498),(266,8892168412026620747834),(267,1085494517749325969),(269,10884029392041627942946),(271,132507057684680),(273,594277112176858300195044319257),(275,199018785882147),(279,3724613747799689189566023328769629919654436891),(280,2312442301262406305528384630046738),(281,503637843795665278203456558679590902759458),(282,65894058065325255210238030),(283,99517816004722),(284,931039717331005828323848421448),(285,113647624244424871515144248),(286,1121525515335155826),(287,102266796662930),(288,549957784193497929607120731413282958934050),(289,491568),(290,136905305702613),(291,12765628834750780792858),(294,14942407690241203429452),(295,68457675951881792599830447052164530210),(297,1058466322848489614),(299,950361788171845811),(300,6862441027239011409946),(301,960673812940915499691307376719),(303,56221766033153742198685836),(304,1117016414861008953),(305,16711876722),(306,544997683829071927),(307,96725502816238651771805737),(308,13355924648407215857675),(310,1013409981984587792),(311,594277112176858300195111624735),(312,871584747920597225230045929530),(313,12765561280206010277919),(314,2332729673507765141262236760924182),(316,130872677099352133174812694),(318,136129065422589525367342973100914443993106),(319,1085494517749383337),(320,113652235457531251960594505),(321,9187523502580377649304),(327,36574249060222102396944409),(328,13725818808699215052825),(330,9150598484287764537398),(333,1657386792527863825),(334,48384350765078),(335,8855419042361449373723),(337,1121508469750571122),(338,8523382166934332252302),(339,136351858475181),(340,1585329197751697425),(343,1121523864255914168),(345,8783244030076981211564326233784343),(347,94906506713487256041439262),(349,337599988517125335278917836081066196328474),(350,1585333595798167632),(351,1585320400987488281),(352,1657452763560927249),(353,14295728242),(354,132506923434160),(355,2028481148239097785172451578339351),(356,1013396787307986972),(357,32040223802813787805122575),(364,247606446115881701997610811420),(365,931042139757982528365619109949),(366,1085496718316494962),(367,8855491109851293827154),(369,554663030919919810375934492727),(371,2028456387322359838346022978994186),(372,981886975428763675),(373,544967994196090902),(375,1823976541990764550),(376,1841990940500246534),(379,61146942257474661218891842470466420808),(380,123709555376335),(381,164713282907300588285135744695686408691735),(382,21475328048),(383,21475295280),(384,72543186917134474973069424),(385,55497419007054343473973257905663180870),(386,16711041085),(387,29922832695026112912244742),(390,4126125166018348756271647798104106132606124066),(393,1248977860183259209626200691690060969461014534),(396,29319698144469983294963734),(400,1013409982253522998),(402,12214255646),(403,12027664488512367419398),(404,12027736546106405347334),(405,12027736550504451858438),(407,30226724568576032986357789),(408,8855364996965891448886),(410,175929981108279),(411,123707273224246),(415,104576031409769848825667615),(416,17780452833154253255857309269266481170),(418,2066283061724846440473),(419,1504253408134668358),(420,72542412077327681185513490),(421,517967839459205205),(423,132504574460085),(426,7018293144695921571928420030791706),(427,3209999211993493659677),(428,30226576990133590396829724),(429,16711041113),(431,15052993577442018517068),(434,15201202598604196995097),(435,247603725516224686323537100806),(436,12765628834200420605963),(437,12175256455500821782538),(438,12175328513094859710474),(439,3813882065300745560858799776979029577131376671),(442,1515568),(444,15053052125886106181711),(446,129207314809039),(447,1824012830304206920),(448,123159866613912),(450,8634062631376522936435),(453,1630361895557537869),(455,1639371844329496620),(457,269902968788146322503121567778),(459,1747451636638908488),(461,3579064714900919205903),(462,134152633868434),(463,3959816221),(464,463919145969901590),(466,136905372819570),(469,517946396431958042),(470,53175407677989110053609499561442951184),(472,100949475338879192359165966),(473,1837523629186318408),(475,284752808613717738307371589654),(478,321),(484,1121528814138654798),(486,129207314800667),(489,59485062437019639940397353020015870024),(495,71032915243979706371031154),(497,931005871798895180185370263648),(498,131957100552306),(504,846853145309220564801958363154),(505,15772434605),(506,122105197404644304371384354),(507,16616546745664767841152857628687286278),(508,8855274924974552252467),(509,1121528814205804689),(513,9187564043226247241842),(515,124256962101362),(519,9187564043226314293421),(521,1058470171138973835),(522,1085495068646301872),(523,12470512451469814947858),(524,1441284387681280055),(525,120410819158130),(526,1751918947952836614),(527,1769933346462318598),(528,120410684416114),(529,14563418192),(530,16175161405),(532,14942272545964605792262),(534,53330340937759),(538,16712040629),(541,130307833077937),(542,4464630012784167804954),(543,1013429773194182672),(545,8634112177563386011744),(546,50032745373715),(548,3579082731498989117471),(549,4126125185292256114631306643057336989465804834),(551,1117021357562339383),(552,15089702383366206349318),(553,1540279456911474758),(554,4021867640762111950892),(555,1540279456911474710),(556,1540279456911376406),(557,1540278906820018198),(560,15052993577442286829597),(561,986372986695770134),(564,36574212409954727766007896),(565,8855414550312466382990),(566,8120885273),(569,428),(570,23575307942155871548686342),(571,48384350666774),(572,279804675603033005058632851490),(573,1010265461218782103424949542941),(574,14315123814493904920648),(576,136904298897592),(577,270248416054075421),(578,11807033199946923647036),(579,1116992772810612796),(581,3210102802481504575514),(584,16617317571327355649384538369299767306),(586,132505379938511),(587,70730646661362233630933022),(588,1558296054712582170),(589,1558295504352788506),(590,9187564043226246914162),(594,132504574402717),(595,53330273763357),(599,136355616759923),(601,53331616178190),(603,9187564043223428407410),(605,1585329197751697487),(606,1585333595798102089),(608,8120623152),(609,100949106403997718168084494),(610,13577348635934797389872),(611,6510313560),(612,75264524642104469267742834),(613,43432789884945),(616,10551947485560669921311),(619,193520556769360),(620,936862535235526801),(624,194620672491619),(625,1482931),(626,1540347076943732806),(627,129208120270962),(628,15705358563),(629,15436898419),(630,15705333875),(639,1058472916428152946),(640,1121523315976560841),(642,1085491219483164848),(643,4219253764885110406635521900691482),(644,1585333595798208599),(648,1121528812326477993),(657,120410818887794),(667,1121528812863619241),(668,1085481323140030609),(669,1121523315305160857),(670,1058472370229600461),(671,9150670557827942711496),(672,12765561280205473407007),(674,132505379938449),(675,1523798),(679,1855545175393804336),(680,111829881547431942942285874),(683,175929980952593),(685,1035942277397676171),(691,4169319975817327067153),(692,32040223802813787805122570),(701,2332724718724998253256490438705158),(702,544997684231733304),(704,136351656902713),(707,62128917250127),(708,1657386792527921232),(709,1657386792527921200),(711,1657386792259289136),(713,1288129552677330970),(715,8043600154838469697559),(719,819742001720664094),(720,1117025214511390835),(722,1053966022360031346),(730,8265123192968470724630),(731,12013895848),(735,134154512908402),(742,1675405039931916340),(743,16712114290),(744,136905641074802),(745,136905640812658),(746,16443416690),(747,16443154546),(750,12617969311018801094687),(757,1693419988130267192),(762,1116994972370288697),(763,8043708259925788049435),(767,67707889516604968001536096),(768,10552519497145680912398),(774,53332488609809),(775,6510313552),(776,432),(777,1116992773749678110),(778,1585333595798175824),(779,1117024661197946937),(780,1080950781651591198),(781,3579064711049407315982),(782,12147990642),(786,14315123789751604543522),(787,12618036865563303231567),(790,15089887040847405711394),(792,3449143),(794,3514655),(795,3547451),(796,136349642858551),(800,1058470170803470504),(801,1085497268072161425),(802,3547417),(803,1085491219147350155),(808,31133418915283601272782865),(809,284753715308100463677694885914),(810,3547423),(811,14499591230488700059682),(812,8486322015906839584791),(813,14794739135668052885538),(815,33853944681719847509622818),(816,136903694680178),(817,3186983),(822,136901546647641),(824,7018293135022669957784852675117087),(825,1121528264047395029),(826,1396182408629731366),(828,3187015),(830,8855419053355559501905),(831,1540347076943732758),(833,3547447),(834,102258272624663),(835,32989308665882),(836,1121523865665241272),(838,8855274878243026100282),(839,247606446115877198397983440924),(840,413),(843,2066283055127776673814),(845,3547457),(846,3219787),(847,846820507706706249576388157522),(848,134156593750204),(850,3285353),(853,3318099),(856,1080950781651681310),(858,70730425516595134570651674),(860,8634112156672665083962),(861,927827290380279867),(862,7600878292671192621082),(863,16712040562),(864,3514703),(865,1013429773462618128),(871,1080944184179867760),(874,1013412181276311568),(876,8043618185727237677083),(877,3514711),(878,1121515066552057970),(879,1085496718316134569),(881,3514715),(883,702645112874147868),(885,1116972981198831736),(888,132504909906065),(889,819754099772031030),(890,1288072926217846801),(892,1288077325875011610),(893,517972787932512298),(895,136904365981810),(896,8634112154473641828406),(897,554652149554246349471216975898),(898,1080966175620202557),(899,1058466323519627468),(902,1085494517279613073),(903,396364600662482975),(907,3416427),(908,66526963753040),(910,1058466323251191922),(916,132506923376816),(918,13208413754460270772294),(919,16376488141),(920,104576326557677776622018591),(922,8855364983771751915550),(923,3449203),(930,1288079525166702606),(932,203424281813093),(933,4464634536726706651192),(935,4464634540575601393744),(937,1414162721943052317),(938,1035951619621830684),(939,11437373169657520209951),(940,1035951616198672408),(942,7505070978810781734718419558088734),(943,262466865186225991416331493382),(944,13892706439),(953,1013395688333213712),(959,12618550275370731888671),(968,9187564043223227007144),(975,1630431714076123171),(979,14698496147),(990,16643981342),(993,1035951624051876045),(994,12618090908207934595091),(999,8670987648569691291822),(1006,277330306866190676790396420130),(1008,265743168031678486),(1009,1117025214175772877),(1011,819735405792378934),(1013,837768498281513018),(1017,491576),(1019,981883686357368922),(1021,1008905284121591904),(1023,7505387888133931411227947395670043),(1027,1288077325875011598),(1028,1103448436743397464),(1029,28723388447),(1031,1116992773615460380),(1035,72846488553454371031695569),(1037,8634058125027579117706),(1038,1085495067438080145),(1042,132505111339181),(1043,16711647346),(1048,7583760401),(1055,7600878292668978028559),(1058,1121523314097250473),(1065,9150512881256066441231),(1070,100059249369111),(1071,136903291977842),(1080,981884780364947479),(1081,311),(1082,1117016412377776156),(1083,1116980129030930460),(1086,2080555022),(1087,1080950781651648542),(1093,9150666024536669028382),(1099,886437612163849164542370693178),(1110,3579064714900986707990),(1112,120410818691186),(1114,3579064710499651502097),(1115,1639370194860736556),(1116,30790016974870),(1117,12322934001327489499206),(1118,196819561537571),(1120,113813011112078),(1121,3579064711049407315990),(1122,10551929466763845296145),(1125,1117015865104793657),(1126,1288079525166702614),(1127,708176663915671796788658708502),(1128,932357836364963985),(1129,8523382166934332694682),(1130,136355281272947),(1131,3449209),(1133,7302553858654636807934968194465862),(1134,66526963794000),(1135,8264979067335235330075),(1137,9187564043225643262066),(1138,66528238829624),(1139,420),(1141,175925820325917),(1142,424),(1143,32438948806682),(1144,2080587798),(1146,1013409982387240976),(1147,66527433523256),(1148,120410751975539),(1149,9187564036628237844594),(1150,129207314784371),(1151,6510280784),(1154,120407060537458),(1155,911196412728069753011326812190),(1157,986400482003206258),(1159,63779392733266),(1160,8892393607397393498168),(1162,136904365719666),(1163,977397681265098894),(1164,116562259992721),(1166,16376537293),(1168,136904768422002),(1169,8338874179505261527154),(1170,1080949679992578107),(1171,114363101405199),(1172,120410416455795),(1173,1585329197751664657),(1174,188574365057080),(1175,206716307021912),(1176,15200662114420499546160),(1177,132506923507916),(1178,1013423728900579470),(1179,8634058125577939419334),(1181,53332421484570),(1182,1585329197751664719),(1184,132506923630800),(1185,32989308600346),(1186,132506923581642),(1187,175925551767569),(1188,517964540790104090),(1189,3514721),(1191,3481935),(1192,43432789852177),(1193,931005871798895159290219675704),(1195,3416379),(1198,50031738740758),(1199,16175161532),(1200,120410416455834),(1201,1121525511442636914),(1202,1585320401255915597),(1203,3209985700644520189978),(1204,981883686357368946),(1206,3383607),(1208,792729753094307879),(1209,136904768684146),(1210,1058473471284396146),(1212,1288061931101593622),(1213,3449175),(1215,3959881757),(1217,4026982425),(1219,9187527987483609186358),(1220,517946396499173398),(1221,517973337956999210),(1222,1008892638462214160),(1223,1117015865104736310),(1226,1121528813870252237),(1227,9150593986729276547159),(1228,108203325485551235583762470),(1229,3416411),(1230,113812741693455),(1232,8265123232005696979002),(1233,8855446074959296397370),(1240,1085494517078286505),(1244,111829918476942290041921591),(1245,247614002861602096447494873094),(1247,1035930179346415677),(1251,8633787858466026315806),(1255,132505111175335),(1257,8486340030308973068315),(1260,11437499272096421175334),(1261,8080619762471717273746),(1265,833263249520951440),(1266,3039543),(1269,16174653597),(1271,711652309847171095),(1272,98967590625448),(1273,3416435),(1275,16711876789),(1276,1058466322848465038),(1277,72846488503903778604712080),(1278,837756402579759239),(1280,132506923581610),(1282,1998909),(1283,1288059732078313497),(1284,16376537323),(1286,111830102944390724457275474),(1287,66526963761232),(1289,136903694655641),(1291,1540213),(1293,1933493),(1294,11585073225236054728730),(1297,120410818969754),(1302,132506252411087),(1303,132502963167313),(1304,16711852220),(1307,3449191),(1311,851282596235452572),(1312,136904298930380),(1316,1040450824827379878),(1319,136903694032953),(1322,123709286916303),(1325,132506252378321),(1332,183),(1335,128108541304966),(1337,119310837670022),(1342,136905573990569),(1344,14462706763836066160646),(1352,127007620407462),(1354,1999021),(1355,1053962723422486732),(1356,129206509478058),(1359,7505387856700126030729720984199195),(1360,1121528813870252208),(1364,123709622419609),(1365,1121528814205796553),(1366,8892375602350840471697),(1368,159),(1369,129207784546474),(1371,129207784562893),(1374,69519949954308827798454286),(1375,12618469225971206258775),(1379,13577312604388730871887),(1380,3247018808627060531226),(1381,30225285546889652440727562),(1385,10552375365460568563734),(1386,1288072926217814033),(1388,129207314800794),(1391,1085496717980680366),(1392,1765440743427858438),(1395,103915124400186),(1397,7600896314770914394139),(1398,8855274911783164182555),(1400,114363102478471),(1403,1121528813870391501),(1404,134152902312092),(1405,1040455772629491847),(1407,3209985700644520189966),(1409,134156526633164),(1411,1040445326933483655),(1412,1121528264315805900),(1413,1116991675178483832),(1415,810742502202261534),(1417,100949475365906288218857546),(1419,1116992772810154000),(1421,112443752355270242096283730),(1422,14698496027),(1423,1040455772562309254),(1429,1085496717980950733),(1430,1008923428546789520),(1438,14697521179),(1440,16175161525),(1447,1117025214175502509),(1450,91819019985034),(1453,130306826453197),(1454,1121528264315732168),(1456,124806650757288),(1457,98967590600871),(1460,9150566928848098377817),(1466,132506923630768),(1472,136905641001160),(1475,1630361895557636173),(1480,15772237997),(1484,129207314391179),(1485,136903225057464),(1494,136905037021384),(1495,1121528813870317752),(1498,247604330274300416515931127814),(1500,136903761952921),(1501,12064621012759039246370),(1502,1121528814205984944),(1503,15772000413),(1504,9187564043226314383566),(1505,136904768413877),(1506,1751932143837470730),(1507,8486430102296889712670),(1510,911193692718559914615343013959),(1513,15089945614031377539106),(1514,13208413748962376736809),(1515,16174776493),(1516,1121523315976298665),(1517,132506252411092),(1521,11437499272096421175318),(1525,16174915772),(1526,132505379864764),(1529,75264524642109965081100456),(1531,8265123242997524987979),(1532,83566574952471),(1533,15827824379233628250182),(1534,1504317179809054790),(1536,12765664862997775466522),(1543,1116994972370542650),(1550,8670956117324985655441),(1551,1085462078800461854),(1552,1040445877024596103),(1553,252569993078367505851036745734),(1557,16174686377),(1559,1121530463808970936),(1562,13872496536165609562167),(1565,1117005969499996217),(1567,1080987615895617552),(1568,9150404814659709632569),(1569,1121530463137374361),(1574,792729752825872427),(1575,111829881506892948957519927),(1577,1085496718316142761),(1578,12618550336945597931607),(1584,34759975017706603835285526),(1585,792729752825061391),(1596,1117024664016519257),(1597,1117015865373171770),(1599,100949475365906288218857486),(1602,123616354679162591376637986),(1603,16617195854583186365523331486006263823),(1606,1085496712611577990),(1608,981871040697942032),(1612,109412029908202684592807978),(1614,1121520016770588860),(1619,8670956120073764577435),(1632,12766061192959392145434)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2404126 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18921d7c919077d 0x1e40334493840e 0x12fe2b886be8973 0x1bb44ae896505f5) (w 0x3544ae44cf8d22 0x1356076846289a7 0x23da281c06f08a1 0xcd2287c8ff145e)) (q (w 0x170c34d8607059a 0x144e26b874b0dee 0x29c4ec84fb09c1 0x1bf423084ab05b2) (w 0x5ac31686ab06fe 0x12ae2338878814f 0x6ca28dc0fd11e1 0xdaa292c0170032))) (q (q (w 0x2114033436b8612 0xe6e1cd887c8a4f 0x1a6c32a86450025 0xafc46186f701fe) (w 0xafe16882fc8027 0x24ba17ec4e70229 0x40c327812d11ae 0x54c22b412d919a)) (q (w 0x54e46b863112f6 0x37e40580df17f5 0x63a294c1bb0839 0xcec00c803d0722) (w 0x23c443e84c70db6 0x16d4440847308ee 0x63e04e87f51106 0x23fc43287ed0231)))) (q (q (q (w 0xf400c839b098e 0x1b6c22b88f110fa 0x1b6c431845908e6 0x224208cc4730742) (w 0x46608c88670736 0xcec099867908f9 0x131c47f86db0332 0xa2c064413388e6)) (q (w 0x4645e384768193 0x115e28880668333 0x77a22cc3690839 0x15ec036812f008a) (w 0x253c1a383cb0c4e 0x23fc069865512f6 0x184447388ed098e 0x19a2022c31f0742))) (q (q (w 0x60e0c181df85de 0x16ac114840d108d 0x237c44043a18b5a 0x30043af812e8797) (w 0x11cc37186351276 0x10e17a804288ef 0xb4404d451197c6 0x34c177841d02d6)) (q (w 0x1a6c32a85570262 0x185407d80ff0dee 0x20fc3b683d1116a 0xf4641787e5106e) (w 0x7ca29ac52b1039 0xd1c1b741f381aa 0x22a425d83cf063e 0x161c1b7c46718f2))))) (q (q (q (q (w 0x11cc36d86c102be 0x1122a9c8e7146e 0x154c1b788a7113e 0x11cc36d86c102be) (w 0x1dea1b7c8e7146e 0x130a2a9c839118a 0x9f2261c76d107e 0x7cc328817d0ef2)) (q (w 0x57c2a984c301aa 0x18d43608683146e 0x11cc30888e701f6 0x144401c44c38d7a) (w 0x218c424883501aa 0xd44ab87f9111e 0x1f6a2a9c6110d06 0x15663ef861302d2))) (q (q (w 0x107423a847d0551 0x15be06a8c608553 0xd7c06680d305e1 0x15d609982751276) (w 0x3543f28045105d 0x229a2c2c0d5106e 0x11622c6c8670b0e 0x112423e80cd01a6)) (q (w 0x1f7c457880d081a 0x119c63d8997119e 0x20c222cc54708ca 0x16140cc447d850a) (w 0x6642c2858c8b23 0xcf420f8a808333 0x27604e81a50032 0x78219ec6550261)))) (q (q (q (w 0x20ac36c85750182 0x57423986e3106a 0x306206803513e6 0x35437c82750795) (w 0x27cc3a4815d0182 0x103423980350c6a 0x263c02a40c18062 0x1e0038b1e883f)) (q (w 0x1ea21aac6f906a9 0x1f9441a882b065e 0x23c406a8871106e 0xd5a2bac0f50a8e) (w 0x20cc3d8888d051a 0x1616233846886af 0x20e441b84691081 0x263c1e888408b1b))) (q (q (w 0x20ba1e8c5471056 0xe6a044c0d50112 0x86c07c439b88ce 0x165649788a28437) (w 0x20ac3d4832f1065 0x1262197c8370fca 0x20d21d3c60f074e 0x29a42ba432f865e)) (q (w 0x11bc037810c8933 0x7fc17d850f10fa 0x3a442a804b097a 0x1b644b2884b0fd2) (w 0x252c1e5810301fa 0x143e239863500fe 0x1b7c4f58a1b16c1 0xbea2d1c56b022a)))))) (q (q (q (q (q (w 0x212c42a882b097a 0xbee239894b12ca 0x22bc16381af04b5 0x18d403f88a31082) (w 0x5bc44e425b88e6 0x151a2d9c71f09de 0x143c2d1835586aa 0x18d401a899b0746)) (q (w 0x126624c82ed08e6 0x20cc14688711311 0xbb424c8847111a 0xbec424449980ce) (w 0xd8c222841c85f7 0x1fc41b883b072e 0x16ca2d1c4730c6a 0x12f42d184cf035e))) (q (q (w 0x25941d3825b0952 0x23c403f879f1296 0x11cc31a812f00de 0xb341618bec84b7) (w 0x1ddc19a870d074f 0xbec12d8899106a 0xbb428788f10dea 0x11cc31a899b0afe)) (q (w 0x1c5c3cf86110d36 0xe8c24c82fd006a 0x21c43f042fd80ce 0x29a424cc833051a) (w 0xbf617e888d108e 0x1064287c2ed1055 0x2fe44a886d48b47 0x53c3b745b38296)))) (q (q (q (w 0x2b4c37a8bf90b6b 0xbb441585b301ea 0xbf403384730c6a 0x21040a188528b67) (w 0x53c2c088ea8b73 0x151a2ddc83f0f52 0xcdc2dd45bd89a2 0x19c17685bd0b83)) (q (w 0x18d434d85b303c2 0xbf41d184730c22 0x67c0a585968b67 0xbb4419828d0fc2) (w 0x2234308869b00ce 0xbf617e85b3108e 0x12bc1f5893309b5 0x151c63d80de8b67))) (q (q (w 0x212c3f488551092 0x16f62da878c81bf 0x17264378419105d 0x13dc2e485b30181) (w 0x29a4308869b05fa 0x6540dd83f68b67 0xeac4ec80d105a2 0x25740f0843d0982)) (q (w 0x21bc434882f1876 0x21943f688430bee 0x17263088683024a 0x24da2e5c4f70181) (w 0x117403a81fb095e 0x17242e583eb09b6 0x16ce17e8a690b66 0xf144bd8abf0775))))) (q (q (q (q (w 0x17430d864f06ba 0x17620681030e8a 0x119c114828d0e05 0x141c1e043bb931e) (w 0x155c16883f48a0f 0xfd620e82ef0136 0x1db437b80650d36 0x141c1e283ef057a)) (q (w 0x334069805d00c6 0x318441a88370fca 0x40c09283bb0ade 0x18745b0405d881a) (w 0x1a143f043bb93d6 0x29a44178c3b0a0f 0x1faa2b7c2fd1086 0x144a2efc9eb0c3a))) (q (q (w 0x16744248c7b078a 0x177c2978211082a 0x2aa2289c82b10aa 0x136c166815117d6) (w 0x3d4171810107d6 0x3a401780d50a26 0x151c53482f31056 0x15bc2d9812510aa)) (q (w 0x323411b84068203 0x7042098afb12d2 0x7920e0c4e70dbe 0x79649b83c10aee) (w 0xe7a11bc21104fd 0x15dc3d4859b03fe 0x54422e8aa91592 0x404081857509b6)))) (q (q (q (w 0x79418b8547005e 0x49453482f30382 0x25a2171c5b30ade 0x8dc17184a513d6) (w 0xbcc0e081e5065a 0x16cc2b78a69024a 0x1b6c4c784e483cb 0x97c34580d50b7e)) (q (w 0x12415c818d0012 0x7f40db81cd00a6 0x6144d883170772 0x180c4b482cd0876) (w 0x15d425289eb0586 0xfac1f384950baa 0x151c080810303ca 0x29a409282f30382))) (q (q (w 0x58a004c5b30ade 0x265c61a82bd0686 0x223414687f51102 0x52c1b287928093) (w 0xbfc168804907d6 0x252c3498747066a 0xd5c3ab868112da 0x21842bf84f70a8e)) (q (w 0x8a4446828d05fa 0x244238a691066 0x22044cb88ac8093 0x9fc20a8317078a) (w 0x1fdc29789b10422 0x151c43883570c3a 0x218409280ad05e6 0x29a4419884705fa))))))) (q (q (q (q (q (q (w 0x72a004c0490012 0xbec3f988b90442 0x2124428846f0982 0x210c42a882b01d2) (w 0x12642587e91346 0xfc10381af0c49 0x7844ae82d1059e 0x8a434388ef0072)) (q (w 0x228c40688411166 0x11c416340538206 0x185c0888101899e 0x14c41e8805113e) (w 0x1c642a341638012 0x58c0c6c3cf030b 0x12420b1c00900a6 0x8240b081c500ca))) (q (q (w 0x1aec23881490ee2 0x10f40b481770f1e 0x20bc61d8229051e 0x21ac43287ed10de) (w 0x29a4024810302c6 0x81c1fb41618012 0x784260806d02c7 0x10f40bb82d101a2)) (q (w 0x223c44c88950452 0x218c41a88cb0ff2 0x24024810302c2 0x32440cf404994d2) (w 0xa3434d820916d2 0x20cc30884c10b0e 0x218444688891102 0x1260048a690092)))) (q (q (q (w 0x53c5fc814d15a5 0x11cc41886350ede 0x58641580e910a2 0x10f43ce814b1249) (w 0x584081883d0446 0x5de004804914d2 0x1de426082d102c5 0x58e41f84870ed2)) (q (w 0x53c5fc83210b75 0x1a6c036806f02c6 0x132c30881e112ba 0x584081805302ee) (w 0x5de004804914d2 0x10f414781710d75 0x40c0bb886f105e 0x1240048a6902c2))) (q (q (w 0x20c421f859682c3 0x29a4419828d17c6 0x223444486110d06 0x240248161108e) (w 0x8241ed89308093 0x5c643a878082c3 0x5de41e861704dd 0x21220e0ca690012)) (q (w 0x71642a80e902d2 0x29a402483a30b95 0x84663d81c483cb 0x20cc111c2650a8d) (w 0x2234444825f9102 0x796534800903ca 0x1034245814d01e9 0x1e41e083170a8e))))) (q (q (q (q (w 0x19c418876f07da 0x7940e0882b01d2 0x1ea2137c04914d2 0xb4c2a384d10642) (w 0xa3e30884870caa 0x18c1df8cc10a8d 0x40c23981e10dc6 0x704137828f07da)) (q (w 0x1260f28a690092 0xd5a0e0c8311111 0x7043ba8547029a 0x211c4468833051a) (w 0x2453481e50092 0x706342895c8093 0x20f4080c10112b9 0x2144435889514d2))) (q (q (w 0x22cc444889f100a 0x30fc5fc41e58012 0x7844ae883d00d6 0x214444481e514d2) (w 0x163a0f2c00910d6 0x72a127c3cf049e 0x1fcc45c846f0496 0x212c2c382fb0982)) (q (w 0x212441588550fd2 0x1a14420426f81d2 0x25741e78185051f 0xb441678492830b) (w 0x20d43f9804b035e 0x6143fc888f1196 0x9bc0f0895d00da 0x210a0c2c1e514d2)))) (q (q (q (w 0x29a40c2882f0382 0x61412f888c830b 0x77a0c2c1e514d2 0x8c445c80f901a2) (w 0xd8c1018207088a 0x3a442784c1066a 0x1a6c42588551056 0x184432a807f0d06)) (q (w 0x77e01a87170f3e 0x170212fc1431075 0xbc4368841701aa 0xcfc12384450856) (w 0x16e40b1825f06c6 0x7844ae84cb00de 0x1fc3cf81df0206 0x1b8c30886550d36))) (q (q (w 0x58e01a871708e6 0xa3441886c3033d 0x184434d888d1066 0x67e0c281e514d2) (w 0x8d4418814f0ee1 0x29a40cf81631876 0x4940f28185004a 0x20a20b1c04909ee)) (q (w 0x844428418585da 0x945348009033f 0x31e409641df8092 0x225441e86170d0a) (w 0x9453480091166 0x2102096c1df0092 0x77c53481e58382 0x5840a48b16846b)))))) (q (q (q (q (q (w 0x16041468691065e 0x4b453480251196 0x5a2123c049046a 0x8ea12fc835131e) (w 0x193c10e897511ae 0x1a5c268896702f6 0x40c273825f0d0a 0x4b411a82470a8e)) (q (w 0x29a4024802503be 0x151c1188756804b 0x1dbc016835d088a 0x19c3418203040e) (w 0x184426087f31062 0x20ac07488510422 0x2442587e910aa 0x4b653481630092))) (q (q (w 0x22542a38c790575 0x40c53480490012 0x32141a04009825a 0x12a41eb80cd0766) (w 0x112438c895d1276 0xa5c41b87e51076 0x40c14688cb0526 0x124269825e8093)) (q (w 0x29a400481e50a8e 0xc02004c12d004a 0x3341a040498102 0x20ec3d4895d05a6) (w 0xa5c41b87e5066e 0x206081828d0526 0x70419b897f0f51 0x240f285470102)))) (q (q (q (w 0x265348025025a 0x2442384991119 0x10e4250400994d2 0x12bc39483151412) (w 0x12c5a08c40804b 0x7fc53486df041a 0x19c257856b13f6 0x6fc177866e8103)) (q (w 0x9044f280f8825b 0x314c3f540f98cd2 0x20ac09b8b41042a 0x58e0408a690012) (w 0x4dc03386df1615 0x263c3a741379082 0x2dd41e28517106a 0x10f40338213058a))) (q (q (w 0xb3425080ed026e 0x2d0430485c30872 0x15ac32183151412 0x29a40408163095e) (w 0x28410740818012 0x92c2d7827701f2 0x115456385e3014e 0x1a0c4f98203040e)) (q (w 0x1fcc238846f0e4e 0xd446e87190982 0x212c0e286910c22 0x21241e788550fd2) (w 0x13dc53480e91056 0x210c2a18009091a 0x93a050c08110a2 0xb3c3f940a78e4e))))) (q (q (q (q (w 0x18dc4f980430466 0x184401a8203040e 0x210445982290072 0x2c207cc8a3101a) (w 0x4422886fd09c2 0x12845cc84050d9e 0x150c09280ed15da 0x185c12c8099100a)) (q (w 0x13dc00483f9107a 0x8c3f286568133 0x1bc19585690d5a 0xd64259834700da) (w 0x178c3f988eb059e 0x115456384f10bce 0x1c9c3608203040e 0x11c423781570d26))) (q (q (w 0x183c34884730e32 0x3e404c83cf0b0e 0x150c24684f714d2 0x26605080810012) (w 0x19c1768223105d 0x264435886f0163 0x81c10d40998102 0xe409bc2d1059e)) (q (w 0x20d44658229066a 0x1844349868314d2 0x223c44c88630d22 0x28404c88950ff2) (w 0x22040c4f70102 0x286040809985ba 0x21441e78c7b11fd 0x6fe42480a102c7)))) (q (q (q (w 0x81c036806f07ed 0x77e01c887d0406 0x29e34982bf014d 0x203442081df1165) (w 0x151c044839b1146 0x20400480a114d2 0x1a140ef41e5837e 0x22545348835041b)) (q (w 0x7943fc888f0142 0x2c443540a1837e 0x28443788630132 0x2c1c03e40818102) (w 0x54a03ec37b00ce 0x1f4040409981aa 0x15ac46a40818012 0xa9c05780368143))) (q (q (w 0xb944ed89fd0b32 0x12840908a3f02a2 0x136c21c844107fa 0x2845048b410c12) (w 0x24040856b0b42 0x215201bca69024a 0x1fca057c86f01f2 0x20f4169848704c2)) (q (w 0x70c01340b18f52 0x8ac08340f9829e 0x159c07c876e820f 0x214441580e901aa) (w 0xc8405841219086 0x6fe06a82ea82a7 0x2bc2a3812102a6 0x150c534803709ee)))))))) (q (q (q (q (q (q (q (w 0x2416e80378102 0x61c0a689fc815f 0xd4c0e3890b0802 0x66c0da84db016e) (w 0x2404080af09ce 0xf7a057c037024a 0x54e458841b09fe 0xc5426d8353016d)) (q (w 0x54c273819b036a 0x240408037015e 0x128c653811a806f 0x206001837b05f2) (w 0xde004807d006d 0x212442883cf11b9 0x1d4a057c84310aa 0x215442087bf0452))) (q (q (w 0x203c1d4812282a7 0x9c2298c3b01d2 0x10142a3871908ce 0x24c0a984af152e) (w 0x18d434886930012 0x184431b84730db6 0xffa0c3c03714d2 0x31040ff827f0292)) (q (w 0xb343f982430b02 0xc4421c84a50c0e 0x12bc4f58a97070a 0xdc0048a69030e) (w 0x6d610688b2830f 0x203443788551082 0xb545e941c39146 0x5243d541c788c2)))) (q (q (q (w 0xcd43b781c703cb 0x12f413881610982 0x2124428882b015e 0x1a4c42587e91086) (w 0x86a0e3c6910dda 0x276416882cf032a 0x185c1fc84c1066a 0x1a4c402889f107a)) (q (w 0x83647386310d22 0x83e1ca8bcd068d 0x85627884f3158d 0x63627b818d0419) (w 0x10b417f8229026d 0x21943f68c3b105e 0x18c43488693031a 0x63627b820d11ce))) (q (q (w 0x8a409bc1370669 0x223c41a88cb0982 0x71c106818d0ff2 0x239c34986310386) (w 0x13dc0c38a690d22 0x232c06a8988830f 0x25e403681ae831b 0x70e1ac83970246)) (q (w 0xb440e3c1b90569 0x3fc00b828907ee 0x7cc37c88070eae 0x18d431886370a8e) (w 0x11cc47386110452 0x21544578a691082 0x83601b88a3101a 0x23dc0eb85c70fb9))))) (q (q (q (q (w 0x23fc260833511ca 0x212463d882b01d2 0x8e210ec4f70fd2 0x170c38584a50672) (w 0x181c32b87a91882 0xb3416882d317ae 0xa5c3f285950afe 0x2bec04142318526)) (q (w 0x14b46208315069e 0x7fc2cd859d0af2 0x13dc11b82310486 0x1a443a3800309da) (w 0x19c01384af003a 0x119c04c8719078a 0x20d2041c8e70a8e 0x8742a38083031a))) (q (q (w 0x834308869b14d2 0x61c01b80090afe 0xc5c20484528107 0xf5c2ca83c106b2) (w 0x1424233854f078a 0x1a443a386ed0e32 0x116a0c6c4730db6 0x1abc20284650652)) (q (w 0x3b422884a108c6 0x7cc37c8807002e 0x203444c884101aa 0x18c423986db0c6a) (w 0x129c0c6420d91ce 0x1234152842708f2 0x1a443a384670b2a 0xa4c3b684b90e32)))) (q (q (q (w 0x1f9441e825f02c2 0x1a4447384670132 0x232c11487568133 0x67c1068099106a) (w 0x151c473863114d2 0xe8c00484f70106 0x4f44754083830e 0x1a4434980f305a6)) (q (w 0x1c34378890a8133 0x201c076885300ce 0x18d40ff85470df2 0x20c00484730072) (w 0x210442a880d1146 0x21bc0da886f14d2 0x210442a880d1146 0xccc4d8413d94d2))) (q (q (w 0xbcc4828b0b0dd6 0xc42080870c3a 0x61e04c8840810f 0x1b44232832907e1) (w 0x3ec22884630d5e 0x35437c801101da 0x1b6c48285470dd6 0x61c3df84730c6a)) (q (w 0x210409e83a30006 0x203442a889914d2 0x24041848d09ee 0x61e3788a96827b) (w 0xc52098c0d10261 0xf44109870d0de2 0x39c013828d0526 0xdc534854708ce)))))) (q (q (q (q (q (w 0xbcc0048083027a 0x141a0c6ca69024a 0x63442488351196 0x58c421418d94d2) (w 0x6fc20f4163831a 0x29a409e81630a8e 0x6fc2a34163831a 0x67e4248835031b)) (q (w 0x58e534813d02c6 0x9a0dac4d511e1 0x4f4106cc7b01d2 0x175c620421d94d2) (w 0x8c630486070af2 0xb341a080e10135 0xa5c14982370462 0xf143f2883b0eda))) (q (q (w 0x9c2ca80cd01a6 0x119c0da8719037e 0x1a4434987470a8e 0xdc179821d005e) (w 0x29a40b1813d024a 0xc5210ec0090106 0x310429185d7123a 0x8dc11888250b6e)) (q (w 0x29a410e819e8467 0x11e4253421d827a 0x241415287a9084e 0x308403387e700f2) (w 0x58414983c50eda 0x20f4348825f141e 0xc41588370fca 0x29a42a38467043a)))) (q (q (q (w 0x4f4004808302c6 0x35423381b48107 0x2409e85470106 0x20e09e8a69033e) (w 0x4f61798213030d 0x58e43e850311e1 0x58c06880cb05e1 0x3a4079880e830f)) (q (w 0xb341fe87f30d7a 0x10e421b860709b6 0x12bc54b83850a8e 0x20c53480370012) (w 0x53c04c883e833f 0x3a42c0880f0246 0x20c23987f30c6a 0x41c421421d94d2))) (q (q (w 0x22e443e88f10fd2 0x16045fc811d1312 0x67c083c3210296 0x29a40418009091a) (w 0x54c0908546833f 0x67c53486110c6e 0x50c3b241218106 0x1e943da81df0287)) (q (w 0x1aec16980b102aa 0x1c14304855f0242 0x1a44393821d059a 0x41c0418a69033e) (w 0x29a40418009091a 0x1ea42dd81228163 0xc540f881e2820f 0x2c2a090cbdb0a0a))))) (q (q (q (q (w 0x286c3048911104a 0x48418785770466 0x2f6c52d845d046e 0xdc53482f301ce) (w 0x49400480b10106 0x1dbc22e818881cf 0x3a44288831004e 0x4860418a6910aa)) (q (w 0x1eec41881430fc1 0x1a4c0838099101e 0x41e23986350d22 0x203424382f50071) (w 0x185c146814f1146 0xcdc2838c3b0b02 0x20c1f28121020e 0xdc07380b114d2))) (q (q (w 0x92404f83408163 0x41e013885481cf 0x8a41db892715fd 0x151c2c08bf9020e) (w 0x28b4019845d1552 0x20c05883eb095e 0x3e40b3403394d2 0x20c42a80e910a2)) (q (w 0x3e6019854714d2 0xb4c34983ed0909 0x1ea441e869109b6 0x203a03ac33700ea) (w 0x2643f085810296 0x151c07c807501aa 0x20c53480b10066 0x5441b88aa88067)))) (q (q (q (w 0x19fa03ac0030236 0x16045fc8923125a 0x24141dd80870a8e 0x8dc03a82950296) (w 0x169422e810f005e 0xcc17980370012 0x29a409280b10106 0x1e603c82a4810f)) (q (w 0xcb45248b5508d5 0x1d40a589050912 0xbcc04383e500f2 0xdc09280330b4a) (w 0x2c40018a690106 0x28c23a40098012 0x19c44244033807a 0x220203cc8471086))) (q (q (w 0x2fdc60040838d6a 0x29a441540879102 0x20bc36c825a8147 0x28c5348833106a) (w 0x11cc01a86e30e2e 0x15fc00484eb022a 0x13ac1768ade8163 0x41e169848281f3)) (q (w 0xb3425080ed1285 0x28450486090872 0x2b7c50081b70a1e 0x2c400484eb0ad6) (w 0xa5c15883408143 0xb342af842d1316 0x8942e186070c06 0x10142d885ab045a))))))) (q (q (q (q (q (q (w 0x1f9441d8701152e 0x20e441a88371082 0x239c39b80a314d2 0x2405884af0142) (w 0x28e1de84188143 0x8a058c0a110aa 0x6dc0588a090b86 0x242758a01022a)) (q (w 0x1ed408040238142 0x26435d815b0f62 0x24c0a98a1d0756 0x1a4c13580f500f2) (w 0x18dc23986e30d22 0x74434740798c22 0xcd464c8bd51172 0x213435c82fb0982))) (q (q (w 0x210c42a884f01d2 0x9ac423884b0fd2 0x239c51b86910d26 0x47400480350e2e) (w 0x40c12d407980f2 0x70a049c4730dc6 0x1714035860d0966 0x221402d83ad097a)) (q (w 0x24c3fa8883111a 0x1a44376869304d6 0x1cdc31884730c6a 0x2182049c22911ce) (w 0x1bd41d640b18b92 0xf2c3fc888f1132 0x1e411480b10126 0x18d4348869304d6)))) (q (q (q (w 0x1c5c473863108e6 0x592049c009006a 0x5ac316837f08c2 0x92c2d6410185aa) (w 0x11bc08082d90b8e 0x12f40138bd503ae 0x213435c84c1066a 0x210c42a884901d2)) (q (w 0x1a4c135884b0fd2 0x1cdc51b86910dda 0x137c454410f91ce 0xb343f98335089e) (w 0x16c42d785c30c0e 0x1a443498a97080a 0x43c11488e70e6e 0x2840118093095e))) (q (q (w 0x17a011c57f0012 0x3e4415805f83da 0x13ac56f8a0110aa 0x1742a340a18012) (w 0x25141bd88411066 0x151a02ec0f909d6 0x28040db81030ca6 0x3e6275894506ba)) (q (w 0x17407c805f1119 0x28044a2837b0142 0x8c00484eb15be 0x2154534820c80bb) (w 0x1524222806080bf 0x25740f08015011e 0xf1422c88fe80c3 0x1c5c030835d077e))))) (q (q (q (q (w 0x24ec03186350dc6 0x78423984df006a 0x223445488af0206 0x15fc00481251146) (w 0x15041ca80608143 0x198c1cb40f98a92 0x13f42ab851f0302 0xc5c3bb84270366)) (q (w 0xefc1e183ef092a 0x1c5c07c835d06c2 0x1a6c0318015146e 0x257447380350dc6) (w 0x2244239861103c2 0x2204449888f1132 0x283207cc57f0886 0x237450784fd091e))) (q (q (w 0xefc1e183c5062e 0x1cdc38b806106ba 0x239c01a893b146e 0x20ec38081cf00c6) (w 0x29a441c88330db2 0x2409280f90142 0x17c02e80230afe 0x3e6626806680c3)) (q (w 0x174011818d0141 0x11d2050c05f00c2 0x6ec34983f70aae 0x1a4429280cb0372) (w 0x22440f0895d0756 0x224c3fc888f1132 0x18405088810796 0x17401183a30012)))) (q (q (q (w 0xdac46d406180be 0xf0c38486b7062e 0x18c020841d0002 0x23c409780d3019a) (w 0x15fc1ae8547163a 0x2034451848d0746 0x239c51b84730c6a 0x157c22588408003)) (q (w 0x23c2a481850372 0x28dc39b87170002 0x22bc26f88e7006a 0x24451880d1152) (w 0x29a441d40018afe 0xc2c37d83288143 0x101425a81b908a6 0x128437286250d5e))) (q (q (w 0x3b407980e108a2 0x14a42a6410f891a 0xd04168865f0c4a 0xa5c06980cd021e) (w 0x165401381b50526 0x1c6423385090722 0xe8c2bf82270a8e 0x1b6c34887470dda)) (q (w 0x1f9a050c0a108e6 0xf1457887a714d2 0x2841ae85470e32 0x1d5c2a340a18006) (w 0x284114828d021f 0x239c01a86310e2e 0x17402f80610002 0x3b43ff40a18046)))))) (q (q (q (q (q (w 0x7fc4b880668237 0x2b426089d9039a 0x18c53488351196 0x1cdc38b811b025e) (w 0x239c01a86350c62 0x284221889308e6 0x17c03080030002 0x6004802300ba)) (q (w 0x254c23785c70395 0x3a40e284c1066a 0x37c42340239056 0x186534884080bb) (w 0x12f423783cf05ed 0x20dc02a883d0976 0x19c1768839105e 0x1c9c376800100c2))) (q (q (w 0x21ba050c0090d22 0x1892029c88d00a6 0x17dc14f80e1042a 0x318c1d540df824a) (w 0x6c0ca80df025e 0xb3c168817b02b2 0xcd433a81ff0fc2 0x19c02984c1051a)) (q (w 0x4050826b0452 0x18d434887270d26 0x286473863108e6 0x171c0e882670ad1) (w 0x20d41f183ab0982 0x218c03f806705da 0x22041e5888f1132 0x1d1c34980010142)))) (q (q (q (w 0x18c423986350d22 0x11da050c00911ce 0x542a380df819a 0x2234467810303c2) (w 0x11cc31a8125101a 0xa041e941218746 0x23bc25485a90b4e 0x10401f85410936)) (q (w 0x11cc37186910e8e 0xdb20a1c8e7146e 0x1c4222863b0d3a 0x5406f814308ea) (w 0x7844ae893b02c2 0x20cc36c883d0a32 0x1a4441c88370fca 0x220c31240718012))) (q (q (w 0x3e206fc10301c2 0x37c09783ab00c6 0x5ec0ac801b032a 0x7fc3f082cf05a2) (w 0x130414683350cea 0x48453480710452 0x11cc31a86910d26 0x6e1d188e70c62)) (q (w 0x1cc4066838d0ebd 0xb2a038c0151292 0xeac2e38203040e 0x29a441a83e30982) (w 0x223c44c889503c2 0x28400d88810796 0x400486910e8e 0x4ba00dc05d0a86))))) (q (q (q (q (w 0x18940d780e100da 0x81c06887f3059e 0xe40ef80430406 0x21bc03382ed1082) (w 0x22cc42a880d1146 0x184431b84730c6a 0xeac176884080bb 0xdec2ae8b1d036e)) (q (w 0x13ac42a805d0f9e 0x11c417b405d8a86 0x2bc2c3872708de 0x210c1e7884b0d22) (w 0x6c02e854310a2 0x3e6004884d0002 0x16243b783c51839 0x157c348872702c2))) (q (q (w 0x3e43e7837b0aaa 0x13ac428884d0a32 0x24000801b00ba 0x21ac1b7854681f3) (w 0x48600486910dda 0x81c06882cf1845 0x77c19a86750406 0x1ff441c82290982)) (q (w 0x1a4434988671136 0xbda0a1c8e70c62 0x161c25d84bd08de 0xbda0aac215079e) (w 0x11bc23881c908f2 0x130419a8169059e 0x554432882f1876 0xbb40a18519117a)))) (q (q (q (w 0x12342a1812100ce 0x1a4c000801b00ba 0x28dc34887270dda 0x48600480f911ce) (w 0xc5c2a38c7909c9 0x42c02489f9093e 0xbb43e7404986f6 0xf341d5410b89d6)) (q (w 0xf141be41559072 0x55428c81658b12 0x157c0db80490216 0x1f3c1bd85550aba) (w 0x11cc39386db0242 0x17427580f90d22 0x12600480010036 0x2f4c2af83790b11))) (q (q (w 0x171c2e282cd0c16 0xf8c26083350b86 0x218c03382ed106a 0x224428c888f0ff2) (w 0x444a801b00ba 0x1a443a387270d26 0x59207cc0090092 0x3e41bd85550abe)) (q (w 0x225434885190e4e 0x13ac02e80491122 0x6e00d80010012 0x20aa024c05310a9) (w 0x20f2029c01b00f2 0x17600d80010126 0xecc05c81af02c5 0x13f45c38323072e))))))))) (q (q (q (q (q (q (q (q (w 0x564101820704d2 0x55c237851909be 0x161c25d81431332 0x28402e8215079e) (w 0x2c402484bd00a6 0x1a4439386ed14d2 0xd438b88e7146e 0x12600480010036)) (q (w 0x21544288023108d 0x1d1c349884b0fd2 0x251c1fb40238d22 0xeac0dc81bb08ea) (w 0x40c0f080d10196 0x223445788cf1082 0x1a4c09288a3101a 0x14e23986350d22))) (q (q (w 0xec1ae844508e9 0x18c1d1881b0786 0x1cb429283170077 0x1f944198701039e) (w 0x28dc092883b1072 0x14c0bb816111ce 0x1241d18a690046 0x4004801b0d22)) (q (w 0x4bc0dd847480bb 0x32c25580df0756 0x5a4167815901a2 0x19d413b8203040e) (w 0x8a4260828d066a 0x14c0bb816100ba 0x1241d18a690046 0x11cc31a86910d26)))) (q (q (q (w 0x400d88e70c62 0x102c1cb40238012 0xc6c5c38445083a 0x20c5fb8269067e) (w 0x220423986e310c6 0x12644787f91126 0xec17688cb1061 0xc5c00f804900ce)) (q (w 0x225439681e11332 0x21243fc88991122 0x110c44083cb1126 0x1c5c4738a370046) (w 0x24000801b006a 0x80c08083588047 0x130419a8bd508de 0x20ac4d184bd170e))) (q (q (w 0x213435c8843015e 0x1fa442a884f10a2 0x1a4437686931096 0x1ba201dc8e7146e) (w 0x9a45c384b5030e 0x137c25d842f0132 0x22cc43781b11082 0x1bb440688a9115e)) (q (w 0xb4405f40498d22 0x1fcc5ea826901a2 0x185c41e84df0fc2 0x28dc43588a71156) (w 0x2401a871711ce 0x81c00f80b880a7 0x1cb41348b870406 0x12f41e784bb026a))))) (q (q (q (q (w 0x20bc41b87011332 0x1c5c34886ed1076 0x239c51b8519117a 0x12402981430446) (w 0xd438b8a690076 0x123400480010036 0x2eec193403b8046 0x11c400f820304aa)) (q (w 0x130419a826512a6 0x71444b899917aa 0x213435c882b01d2 0x1fa442a884f10a2) (w 0x1a443a386931096 0x2c0a024c8e7146e 0x170c202849f06e2 0x137c11485ad0b62))) (q (q (w 0x1cdc45488af1082 0xa3409b405391ce 0x1ff441c82290982 0x1a4434988a71136) (w 0x20f202ec8e70c62 0x18c430b83f9021e 0x2e1c4dd407991ce 0x1c6446e842708e2)) (q (w 0xe8c1e2891911fe 0x20c26c80668107 0x26643968317003e 0x20ec41b876d0e02) (w 0x1a440b080350e2e 0x244738a3700ba 0x12402980790446 0x6c01d83a314d2)))) (q (q (q (w 0x601180090002 0x20d401dc6f90a8d 0x212408d806705da 0x8c00084431126) (w 0xd431a87370e2e 0x2400d847311ce 0x6e07086248003 0x136c429805110dd)) (q (w 0x1b043df814d145a 0x24cc1ae8473020e 0x28042578555036e 0x23a011c4eb0ad6) (w 0x64c155854b071e 0xb4431687230e86 0x1264738737059e 0x3b408184a11119))) (q (q (w 0x101411682250682 0x2034451890f0b5a 0x152a028c8e70e6e 0x44a029c1b903b2) (w 0x1240d0805d832a 0x1e626f87f30096 0x29a40a9814b0b01 0xd431b871700f2)) (q (w 0x15fc01188af0c22 0x22a440688a30002 0x1a2011c8550012 0x1e843c08547018e) (w 0x14740a58625029a 0x1efc304855f0b16 0xb4c16782d105ea 0x215440688a3059a)))))) (q (q (q (q (q (w 0x90c02180608107 0x1c9c42a88a30106 0x18dc23986350d22 0x5c2030c5430c22) (w 0x2154030883111d6 0xbba030c6910d26 0x4bc04780150082 0x8b415682ab11e2)) (q (w 0x18b40b587430326 0x11cc31a82cf05a2 0x2232020c8e70e6e 0x2a7c139835d163a) (w 0x8b42d384330682 0x1d0c3d081930522 0x9443c08bd3029e 0x10412180510412))) (q (q (w 0x1a4c40688a30346 0x28dc23986e30d22 0x14626f88e70e6e 0x1fcc02582070081) (w 0x18445784df00a2 0x8c45980350e2e 0x228c40688a910aa 0x168a011c0010012)) (q (w 0x205a028c6910d26 0x7fc07682c5004a 0x6dc2b582431286 0x1444af82cd1402) (w 0x400484eb15be 0x146032812e804b 0x30c05e812905de 0x5ac312820b00d2)))) (q (q (q (w 0x1a65fc8be280c3 0x2f6a012c0250045 0x3b42578a231552 0x52c03586f50c02) (w 0x1f8c5548a2c8107 0x20c421809387d6 0x11cc31a814f0ede 0x2bac32381cc8143)) (q (w 0x281c105895104f2 0xbb44158bd517f2 0x15fc09287ab05aa 0x28dc23986350c22) (w 0x1e343f4884b11ce 0x2be2fa804b03ae 0x2fe416c824b1171 0x474176882b17aa))) (q (q (w 0x239c51b8b4f015e 0x1ae442687e91096 0x2842fa804b03ae 0x3a2050c067059a) (w 0x8c05087f314d2 0x28600480250002 0x1eb2057c2ed0f15 0x53c3b280830126)) (q (w 0x18d405780838296 0xa64033800908e6 0xb4c1668001051a 0x184290805c8127) (w 0x1edc3d287b50f06 0xbb419b405d8f72 0x15fc034805d015f 0x11cc31a86910d26))))) (q (q (q (q (w 0x20c02588e70c62 0x24c03384730c6a 0xb3416982cf05a2 0x2401280230002) (w 0xbb440740258142 0xbb441b816a80bb 0xfc00a822d05de 0x48c3a9815b03a2)) (q (w 0x18d402e810712f2 0x19c308863708e6 0x1a4434983350486 0x1763f982970526) (w 0x17403380af0001 0x1a4c0508025066a 0xe4a012c0230d22 0xbd4262858f03b6))) (q (q (w 0x17628c8293052e 0x174041ca1712a5 0x1a443a38727059a 0x9442887e91096) (w 0x150c004884d0046 0x17d410485b48127 0x2ed2050c7f30486 0xa5c17a84c50ac6)) (q (w 0x1a44393828d0526 0x20c05087e91096 0x1ae44cc8897003e 0x2841668093109e) (w 0x8c000884d10a2 0x28dc3488747004a 0x1e62041c00911ce 0x1e743cb878700ba)))) (q (q (q (w 0x1ed402e40938532 0x1d540a587050f4a 0x1dea02ec5430126 0x1edc4188093829a) (w 0x148403040af914e 0x17ac402889f0f3a 0x2bc30385c30156 0x18d434887470d26)) (q (w 0xb3c16982cd08e6 0x1dca057c04b05a2 0x2c60a587051062 0x1c9c169805d015e) (w 0xb2c091405d8d22 0x2be2398635020e 0x1b9a05cc55f0379 0x80c3b180af029a))) (q (q (w 0xa4c3ce87970412 0x1dca05ec2970532 0x4b205fc7bb0412 0x74401f8015045a) (w 0x25e4091875302b6 0x18dc2398635020e 0x52c05f40c38c22 0x1fcc12180bd0186)) (q (w 0x94011854300ba 0x17604180010012 0x1584305824d1011 0x13142a3816b0abe) (w 0x1e743cb87870f32 0x7c57040bd8f36 0x31e32b872d003f 0x1e943da84df1332))))))) (q (q (q (q (q (q (w 0x28dc38289bf0f72 0x52c14b828d11ce 0xa6414b82f5017a 0xb4c16686910e4e) (w 0x13f205ec2d1059e 0x266426f8657003e 0x1e943da8519040e 0x7e38289bf0f72)) (q (w 0x5343be820500c1 0x186402889f0f3a 0x170c26d80b90c15 0x14642be80ab08ba) (w 0x7c03088310126 0x1d1c393869300d2 0x18c423986350d22 0xb4c16688e7146e))) (q (q (w 0x2f402582d1059e 0x7e16980bd0162 0x137c4cc8053018d 0x1e743cb87870f32) (w 0x266444d40618f36 0x7f41a4834102f6 0x6dc031822d00ce 0x48c3a980c302b6)) (q (w 0x49405f80f3020e 0x239c51b84730c6a 0xa5c14986110c6e 0x52c12181ff0fe6) (w 0xa4c14c829700c2 0x7c3f98243066a 0x8c000808300ba 0x28dc3488693004a)))) (q (q (q (w 0x2401a871711ce 0x7e38380808003 0x1a1c04f82250681 0x133402f402391e2) (w 0xf3c11784ba804b 0x17e63d846880bb 0x52c2fa8c0f004d 0xb6c303406190aa)) (q (w 0x1a605082cd0c12 0x3d401280611091 0x20e53486d88103 0x34406f817d0ce9) (w 0x1f840eb82cf055a 0x1fd4260828d066a 0x18c434886930206 0x2234442808311ce))) (q (q (w 0x20600480810206 0x189c0a780751085 0x2f6c236845d0f1a 0x1284202841b0a8e) (w 0x494012884900c2 0x1b6c42688550002 0x17a012c00908e6 0x17e42a884b099a)) (q (w 0x214402f80691091 0x1a443938747004a 0x40048855109a 0x21bc24a83c0804b) (w 0x2940d28063062e 0xbb442080d5100e 0x22a4406848d00ce 0x153a02fc4730c6a))))) (q (q (q (q (w 0x201c1af84750412 0x19c17688410bba 0xc375801108a2 0x3ec07f8b1310de) (w 0x1a441ae880d1146 0x11cc36d86c10c6a 0x20c417685808023 0x5340a5878100ce)) (q (w 0x17c45980111132 0x2414202841b0a8e 0x22a458e87bf0942 0x2af2008c0f301da) (w 0xcd43f082ad024e 0x1a4c0928839051a 0x26c1ee405f8d22 0x189c22982d1063a))) (q (q (w 0x38420286c50c4a 0xa4c14b84a10fca 0x16541c880d501a6 0x1c642848463004e) (w 0x29a402f854708ce 0x1d1c376869301da 0x15fc23986db0d22 0x18606a87e080bf)) (q (w 0x20d2034c80f0f52 0xcda03ac8cb00c2 0x1a403a8bdb0efe 0x106c2a3806705da) (w 0x2402f84a1080a 0x1b6c07980ed0002 0x3b4012801108e6 0x17e00480010102)))) (q (q (q (w 0x19c176858d0c2d 0xcec1ac843311ca 0x354250840508a6 0x14242ca84630722) (w 0x12342a384670e32 0x1a443a386ed01e6 0x9400884730db6 0x24000808101da)) (q (w 0x6fc19b405f80be 0x151c534806900ea 0x9400880f300be 0x24000808101da) (w 0xbb401d882a8023 0x44239863500ce 0x17e34288f0804b 0xfda034ca691082))) (q (q (w 0xe403682070406 0x1940d782b28103 0x20e47886111062 0x1dea034c01100d1) (w 0x24e4488799029e 0x38a04dc34d0a7d 0x20d44c7893b097a 0x20bc0a7831f00da)) (q (w 0x1af432c88370fca 0x151c43880a90df2 0x1b6c34886ed024a 0x11cc31a812f002a) (w 0x27e0048a6911e2 0x2502032c06507e9 0xc4a04dc56b0136 0x142415e855b0672)))))) (q (q (q (q (q (w 0x20d404d87e3070e 0xfbc0a783bf0782 0x20dc3f280650eda 0x21c405486f9019a) (w 0x18c00a809f0a8e 0x1a4c3768635025e 0x29a4348847311e2 0x26e00481250afe)) (q (w 0x1be4233858d1079 0x1a404d80010a8e 0x11cc31a8011004a 0x24a04dc00914d2) (w 0x1ff441c80c50106 0x18d409788f11136 0x194136408388e6 0x33403a88370fca))) (q (q (w 0x26c2a380a90df2 0x1a4c31a812f002a 0x29a4348847311e2 0x1a40128011024a) (w 0x1a6342882a804b 0x1b425e842b0219 0x14240928c3b0d3e 0xe9c29c823080eb)) (q (w 0xac41d8341059a 0xe44149829700ea 0x1c642848027078a 0x1db40a78835131e) (w 0x33441b87e500ca 0x1bb42a380a90df2 0x4bc00a80630db6 0xa3c09284730c6a)))) (q (q (q (w 0x23c4348869300d2 0x40128a690022 0x9b441a40258012 0x20f43f2858500ca) (w 0x1be432c80cd106e 0xa3c01285470152 0x1a4c000812500d2 0x18d409780150d22)) (q (w 0x2453488f108e6 0x1f0c00f40018022 0xc241c882f68023 0x7fc2128242803f) (w 0x96000852b16ea 0x2a845d7810513c5 0x14ac05b840f1782 0x273c0f8821880cb))) (q (q (w 0x192034c1e71542 0x196000802509da 0x1e441098bc317e5 0x14ac0f38aa1042e) (w 0x13b4032852b016e 0x2d2012c001004a 0x265403481ad03c6 0x24844b981e71542)) (q (w 0xd4410f40658a56 0x25cc0328b2d0c06 0x1322034c52b0b9e 0x9403440758a6e) (w 0xdd42fc40938002 0x85c0ff87910ba6 0x9429581e71542 0x29ca04dc0930002))))) (q (q (q (q (w 0x5b40c5839d000a 0x14ac2fc8a9510be 0x15142e888e3086e 0x401280930136) (w 0x201444f81f6800b 0x24e33e829f10d6 0x77c0f080150101 0xf3c049409b906a)) (q (w 0x19c17680c10662 0x154a049c4f70cfa 0x24c1e5808714d2 0x142a384730dc6) (w 0x220404d8894810f 0x21243fc888f10c6 0x1ba425984b48127 0x77c0c3842f024e))) (q (q (w 0x1fd444188ff0c1e 0xba436c80ff0206 0x20ac02e86f88137 0x27e3f4884710a2) (w 0x4ac3988c8703c1 0x1b6c31a88330fca 0xa7a050c4730dc6 0x27c05086f90136)) (q (w 0x1b0431a86910dda 0x23fc232845f08e6 0x2860608860813f 0x1d24050809f0125) (w 0x29a42a388e70e6e 0x21e00284f7010e 0x210a049c20705fd 0xcc433e81c10d1a)))) (q (q (q (w 0xf2c02f8834813f 0x27c211826280bf 0x24a02fca6900be 0x1bc09840938512) (w 0x14043805e813f 0x2f1438f40058002 0x1fc2a4816f03aa 0x18d4047871712ca)) (q (w 0x11cc1b180350dda 0x210c35c884f0d22 0x1fe0d5826280bf 0xea050c4eb0229) (w 0x214441589a300ba 0x212c3f488471086 0x1b0431a86910dda 0x26c097403b88e6))) (q (q (w 0x20cc444809f0102 0x1fd4441867d10c2 0x20ba02ec4730c6a 0x117c066815d00ee) (w 0x103406a8c010332 0x40c00a85470e92 0xec02e895d03c2 0x239c37187370142)) (q (w 0x29a4002812508e6 0x1dc1d2800080ef 0x26e1ad85868103 0x152050c84310a2) (w 0x151c4ae80d506b6 0x21c40ef40ab8142 0x220c43088331112 0x20405080ab0fea)))))))) (q (q (w 0x1de534800100ee 0x17e2bf805f108d 0x1b8c31a810306a9 0x28602f808188e6) (w 0x16c42a3841103d5 0x137c134805300b6 0x20cc44380390452 0x22143fa888310c2)) (w 0x1cdc318805f0142 0xe601a871711ce 0xe401d808100b9 0xe603b8a69000a))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,16644522015),(1,14698537099),(2,8523404688230937215007),(3,69823804938906642385535142),(4,136354945515551),(5,98967590600843),(6,1121528812863610958),(7,103367400792108542871592982),(8,71032878418063696982392990),(9,136129065442891748359184815422057876758550),(13,2028387053007461865898507810070534),(14,119309226369078),(15,7464226349789387355821758114070605),(16,1121523315909451977),(17,2332742053813708535521707353694234),(18,8892371088304107315231),(19,8120893496),(20,136905372663886),(21,1058466322915647630),(22,1013423729169260689),(23,132505044115601),(24,1491030),(25,23575935203518019092471814),(26,416),(27,1117021915707818015),(28,67707889606679156686069791),(32,19940752678827553204054194858502668319),(33,777461105199692869254003482673),(34,2332732150294759442171193404440607),(35,2332739577330310856690096788619295),(36,492748808054210104164257477494990757494818),(37,458800),(38,1121528813467541680),(39,1085496716705767610),(40,1288046537603162123),(42,8855446074959027961910),(43,896264710197272607),(44,1117016414861123641),(48,391845606932799519),(50,9187564043225105825906),(51,174),(52,75264524642108867179839602),(56,3858185466848698294028083097479201133080797199),(57,106394327572149129712468022),(58,9187564043225643221106),(59,71032657025602466840584223),(60,60150000983179944356001973506534735906),(61,187),(62,129208120205519),(63,136904366047346),(65,569507428365490972681914540058),(66,1116992773749702686),(67,69823731205987837666025503),(68,4766908536861892264854642502131735),(69,517946946456313882),(70,343),(71,58830449360938),(72,1121515066619011186),(73,175929444196393),(74,2028481147936829441297443048382492),(75,10552519497145680912406),(76,32439284260893),(77,1121458986962133071),(78,156546838286492651155526655015544204419082),(79,1288072927828500487),(81,132506922721335),(82,282281462117727569246540783638),(83,8356649896469834682729152777682978),(84,100066162573335),(86,16174653495),(87,262473513650940996078272765981),(89,136899600736370),(93,136903694680245),(96,4543799549296868345657165555023903),(100,9186992007449227485209),(103,454633859523945113938808465196839636058135),(107,136896848994321),(108,8855446074959296921658),(109,891425031574052344718489354278),(110,12618009843415447429145),(111,4421711386238358975924283461820422),(112,14351832620417824284678),(114,846816880043695580120248672326),(115,145657469609199644183546207444986459537431),(117,767579045237236939775961128998),(119,16617317571326146981724763530482376719),(122,981886983817388059),(123,16711647413),(130,9187564043225642967215),(131,32438411845661),(132,1121528809910419486),(136,4868318102952823195198354429829142),(138,1085496717980942542),(139,8596691698438763839505),(140,69521499696976107013398550),(143,72543814246064361359204406),(150,32038157726939636452900870),(151,157232243359758),(153,284757040333823350210204196942),(156,75264524646616315769307288),(157,1121528813870317737),(158,4888640136614875314395635711721617),(159,936862535436583047),(163,1013412181410529296),(175,1612415116274950179),(177,15089792469102850465814),(181,14905419600110310195234),(186,517963990765641781),(188,136905372532924),(193,30829084315358019092299782),(199,67707889196797712646004758),(200,8634112168222302503083),(201,112443752355270242096021554),(204,326709292092749578782299840785132305440799),(205,129207784661197),(210,47834259308566),(212,6715326495140392427574),(215,14351814606019314769930),(218,986336702744485910),(227,11585037196439035723821),(229,18777373921610175654896431445544673314),(231,8043618185734217187342),(238,98967926169768),(239,279804674938837614119545462806),(240,50031738740750),(242,837753653061697564),(244,16711524466),(247,71335294263840300300902575),(249,93695994163116321102151711),(250,3813583975953095399874167421898407295639011343),(253,896316387310886943),(261,277328793864097631546246447120),(263,7464753747913861870062463093432397),(264,9150593969143264714810),(266,1657386792058101839),(269,51509653890049997393332488773183012898),(286,1121525515335155826),(287,102266796662930),(289,491568),(290,136905305702613),(297,1058466322848489614),(299,950361788171845811),(305,16711876722),(308,13355924648407215857675),(314,2332729673507765141262236760924182),(316,130872677099352133174812694),(318,136129065422589525367342973100914443993106),(321,9187523502580377649304),(333,1657386792527863825),(334,48384350765078),(335,8855419042361449373723),(337,1121508469750571122),(340,3925084979188555503467438344543356119827955718),(343,1121523864255914168),(347,94906506713487256041439262),(352,1657452763560927249),(353,14295728242),(354,132506923434160),(356,1013396787307986972),(367,8855491109851293827154),(371,2028456387322359838346022978994186),(376,1841990940500246534),(383,21475295280),(385,55497419007054343473973257905663180870),(386,16711041085),(387,29922832695026112912244742),(390,4126125166018348756271647798104106132606124066),(396,29319698144469983294963734),(402,12214255646),(407,67707889516604967866515487),(408,8855364996965891448886),(410,175929981108279),(411,123707273224246),(414,238046347968526),(418,2066283061724846440473),(420,72542412077327681185513490),(421,517967839459205205),(429,16711041113),(431,15052993577442018517068),(435,247603725516224686323537100806),(436,12765628834200420605963),(442,1515568),(447,1824012830304206920),(448,123159866613912),(453,1630361895557537869),(459,1747451636638908488),(463,3959816221),(464,916141522391061676920597569591),(466,136905372819570),(469,517946396431958042),(471,954876934013198478),(472,100949475338879192359165966),(484,1121528814138654798),(485,8265123232001669980187),(486,129207314800667),(505,15772434605),(509,1121528814205804689),(513,9187564043226247241842),(528,120410684416114),(532,14942272545964605792262),(534,53330340937759),(538,16712040629),(545,8634112177563386011744),(548,3579082731498989117471),(552,15089702383366206349318),(555,136905372598441),(569,428),(570,23575307942155871548686342),(573,1010265461218782103424949542941),(574,12416065553),(576,136904298897592),(587,70730646661362233630933022),(590,9187564043226246914162),(601,53331616178190),(603,9187564043223428407410),(604,13892722831),(605,1585329197751697487),(607,136904969920626),(608,8120623152),(609,38219483505848383462664366781505167391),(611,6510313560),(616,10551947485560669921311),(619,193520556769360),(625,1482931),(627,129208120270962),(628,15705358563),(629,15436898419),(630,15705333875),(640,1121523315976560841),(642,1085491219483164848),(648,6369444173131509922946491580030998),(653,50029859618835),(658,517972787932028935),(659,136904701427881),(666,9187564043225038971025),(669,1121523315305160857),(670,1058472370229600461),(675,1523798),(679,1855545175393804336),(680,111829881547431942942285874),(681,4543769838735925496532767334916127),(684,74962256073004389526863902),(698,8265123232007442366495),(701,2332724718724998253256490438705158),(702,544997684231733304),(707,62128917250127),(709,1657386792527921200),(712,313097000129772400314103021027011087491103),(713,1288129552677330970),(715,8043600154838469697559),(719,819742001720664094),(734,1013412174632255504),(742,1675405039931916340),(743,16712114290),(750,12617969311018801094687),(757,1693419988130267192),(767,67707889516604968001536096),(775,6510313552),(776,432),(777,1116992773749678110),(780,1080950781651591198),(781,3579064711049407315982),(782,12147990642),(786,14315123789751604543522),(790,15089887040847405711394),(792,3449143),(794,3514655),(795,3547451),(796,136349642858551),(800,1058470170803470504),(810,3547423),(813,14794739135668052885538),(816,136903694680178),(822,136901546647641),(825,1121528264047395029),(833,3547447),(835,32989308665882),(836,1121523865665241272),(840,413),(848,134156593750204),(850,3285353),(856,1080950781651681310),(860,8634112156672665083962),(863,16712040562),(864,3514703),(876,8043618185727237677083),(877,3514711),(878,1121515066552057970),(879,1085496718316134569),(881,3514715),(889,819754099772031030),(890,1288072926217846801),(892,1288077325875011610),(895,136904365981810),(896,8634112154473641828406),(899,1058466323519627468),(902,1085494517279613073),(903,396364600662482975),(907,3416427),(910,1058466323251191922),(916,132506923376816),(919,16376488141),(922,8855364983771751915550),(923,3449203),(932,203424281813093),(939,11437373169657520209951),(940,1035951616198672408),(942,7505070978810781734718419558088734),(944,13892706439),(968,9187564043223227007144),(990,16643981342),(994,12618090908207934595091),(1008,265743168031678486),(1011,819735405792378934),(1013,837768498281513018),(1017,491576),(1021,1008905284121591904),(1027,1288077325875011598),(1029,28723388447),(1043,16711647346),(1048,7583760401),(1070,100059249369111),(1071,136903291977842),(1081,311),(1083,1116980129030930460),(1086,2080555022),(1087,1080950781651648542),(1093,9150666024536669028382),(1115,1639370194860736556),(1117,12322934001327489499206),(1120,113813011112078),(1128,932357836364963985),(1129,8523382166934332694682),(1139,420),(1141,175925820325917),(1144,2080587798),(1146,1013409982387240976),(1148,120410751975539),(1149,9187564036628237844594),(1150,129207314784371),(1151,6510280784),(1155,911196412728069753011326812190),(1162,136904365719666),(1163,977397681265098894),(1166,16376537293),(1168,136904768422002),(1172,120410416455795),(1173,1585329197751664657),(1178,1013423728900579470),(1182,1585329197751664719),(1185,32989308600346),(1186,132506923581642),(1189,3514721),(1192,43432789852177),(1195,3416379),(1198,50031738740758),(1200,120410416455834),(1201,1121525511442636914),(1204,981883686357368946),(1217,4026982425),(1219,9187527987483609186358),(1222,1008892638462214160),(1230,113812741693455),(1232,8265123232005696979002),(1244,111829918476942290041921591),(1251,8633787858466026315806),(1257,8486340030308973068315),(1260,11437499272096421175334),(1271,711652309847171095),(1272,98967590625448),(1273,3416435),(1275,16711876789),(1280,132506923581610),(1282,1998909),(1289,136903694655641),(1291,1540213),(1293,1933493),(1304,16711852220),(1307,3449191),(1312,136904298930380),(1319,136903694032953),(1322,123709286916303),(1325,132506252378321),(1332,183),(1335,128108541304966),(1342,136905573990569),(1352,127007620407462),(1354,1999021),(1356,129206509478058),(1365,1121528814205796553),(1366,8892375602350840471697),(1368,159),(1369,129207784546474),(1371,129207784562893),(1381,30225285546889652440727562),(1386,1288072926217814033),(1388,129207314800794),(1395,103915124400186),(1403,1121528813870391501),(1404,134152902312092),(1409,134156526633164),(1412,1121528264315805900),(1415,810742502202261534),(1421,112443752355270242096283730),(1429,1085496717980950733),(1438,14697521179),(1453,130306826453197),(1454,1121528264315732168),(1456,124806650757288),(1457,98967590600871),(1472,136905641001160),(1475,1630361895557636173),(1480,15772237997),(1485,136903225057464),(1494,136905037021384),(1495,1121528813870317752),(1500,136903761952921),(1502,1121528814205984944),(1503,15772000413),(1513,15089945614031377539106),(1516,1121523315976298665),(1521,11437499272096421175318),(1525,16174915772),(1534,1504317179809054790),(1551,1085462078800461854),(1557,16174686377),(1559,1121530463808970936),(1569,1121530463137374361),(1575,111829881506892948957519927),(1578,12618550336945597931607),(1599,100949475365906288218857486),(1614,1121520016770588860)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2404126 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x1dc01c84e900fd 0x1eca002c0050002 0x78404c806b131a 0x218c44088350bfe) (w 0x49453480051092 0xe61af8044800b 0x11cc36083b110f9 0x114444f80388077)) (q (w 0x21f4097803b01a6 0x11623986350966 0xe408e83c70129 0x1f14092889f0692) (w 0xe623986db063e 0xf3c10a847b0129 0x1a4439386ed0072 0x1bc03682f1063e))) (q (q (w 0x1b6c18f87c5008a 0x117c58d403988e6 0x128408c873d080a 0x210c076812701c2) (w 0x11647387370fda 0x1144173835f0631 0x1b403780fb024e 0x2ef42bc86f280a7)) (q (w 0x2ebc08282830542 0x16e295801d0276 0x1762b583fb0589 0xbc42bd83c708f5) (w 0x1f140d2806d03ea 0x201c37c809f08ca 0x20ac2c8831f01aa 0x212c3f4884d1086)))) (q (q (q (w 0x18d434886ed024a 0x13f202fc4730db6 0x1c0418f8079149e 0x20e441b801d1076) (w 0x239c51b815f0bc2 0x9f4277819280d7 0x3ec0cb82870e86 0x1be40f9875702c6)) (q (w 0x11cc31a822901aa 0x1b647387370c62 0x130c109805d00d6 0x28dc2bf85e102be) (w 0x11742c8405d91ce 0x1ae09288670052 0x17c035805d00cd 0x9401a87170a8e))) (q (q (w 0x83a012c00114d2 0x23c402985ab09ba 0xd7445d844d088e 0x2a542e185d911f2) (w 0x12ec29d8a130de6 0xcc408f845f0076 0x1f9400e8055107a 0x1bb441788371056)) (q (w 0x11cc36086910e4e 0xee2a388e70e6e 0x12ec3b780ef03c9 0x210c42880d912a2) (w 0x1a44376884b0fd2 0x5c0c140538a8e 0x1f8407d8159032e 0x1be401e805303e6))))) (q (q (q (q (w 0x18c401d80d5100e 0x151c23988e70c6a 0x29a4002800109ee 0x2d6c301403b804a) (w 0x16c42e184051606 0x1f9401c40538b5a 0x162a01cc839105e 0xc1c1af85110aca)) (q (w 0x219443584df09f6 0xbc4036804510ce 0x5640cb8017050e 0x7cc3f0803d01f6) (w 0xe406a88070df2 0x18dc2a3819900be 0x184439386350c62 0xec348847311ce))) (q (q (w 0x123400085e1024a 0x960128a69000a 0x1a409e870d11f5 0x29a409282f3074a) (w 0xe60008025000a 0xee417809b1079 0xec06a835b0369 0x29a400285470072)) (q (w 0x8fa01cc001004a 0x13a437f89150842 0x1f942a380a50112 0xee2468839105e) (w 0x9ec0cb81590305 0x1161148be301f6 0x15643e899d11fd 0x165c19e405d83f6)))) (q (q (q (w 0x186c26b81030dee 0xf5400f860e80bf 0xfc0e9812c803f 0x22c1d580cb02b6) (w 0x1c7418a4015802a 0x54097403f84a6 0x1a61668942802b 0x7e3488727003d)) (q (w 0x210a028c0f100a1 0x2344268847001e 0xc7c10a830280d7 0x119422f83cf0976) (w 0x1194292857a80db 0x2e1c2d8854718fe 0x161c25d89c704d2 0x1f343eb87db0452))) (q (q (w 0x1b043ea87c10f92 0x239c39b84731296 0x1bfa037c0350e2e 0x19a03bc91504ae) (w 0x2344033407f83f2 0xb601680668103 0x19a044c1ef00cd 0x2ab4033408b84f2)) (q (w 0x2565ec8066811b 0x19a017c02f00cd 0x1b7c03340a18a6a 0x16e02d8066814b) (w 0x19e2988b810bf5 0x139a003cb61000d 0x5aa055c4dd189e 0x7c1bf820304aa)))))) (q (q (q (q (q (w 0xbfc04985eb066a 0x1a4c3a3846f08e2 0x1f543e086910afa 0x9ac30987db0a32) (w 0x43e987df0fae 0x28c3ef401f8a86 0x2ac400f80b18002 0x2d616982c8803f)) (q (w 0x28c3f980b790fe 0x1f2400f826b0c26 0x8240a340a38002 0x28e55880a28173) (w 0x1a4c47581410f7d 0x7c13580590d22 0x28c00087df10aa 0x258c04886dc803f))) (q (q (w 0x1d5c0bf803280b3 0x214441886f9100e 0x1a0c32a87c9109a 0x1862019c1590c22) (w 0x1d5c3d189ef0292 0xcc11488eb17c6 0x1a44349804b01d6 0xce1d186110d06)) (q (w 0x10340d280190551 0x63c423846501fa 0x354076803d15b2 0x212442886f9100e) (w 0x1bb43f4884b0f92 0xe8c30886550d22 0xa6a00cc26b0062 0x37c14f835f0aca)))) (q (q (q (w 0x11d41e58749031e 0x56400b8ad908a2 0x7cc076803d01f6 0xe8c37c880701aa) (w 0x392048c26b0062 0xf1425c84f90056 0x22dc26b89070b16 0x1cfc391835f0326)) (q (w 0x90c168865b0c5a 0x1f5c3ed80430a9e 0x2443e087d50fa6 0xa2414380190452) (w 0x150c13580310066 0xd44f989570bc2 0x195434887270dda 0x11cc36d86110d06))) (q (q (w 0xc143f94019803e 0x2b6402a83ca8057 0x35438780ed062e 0x15630886550df2) (w 0x135c5dc83c50a79 0x117402a87d30f0a 0xac142828b0cc2 0x1bb413580190062)) (q (w 0x212200cc01f0d22 0x154a015c7c9004a 0x33c0074055804a 0x1cd42c384bb00da) (w 0x1f4c3eb87db0f9a 0xc402a87c10faa 0x1c9c376854304d6 0x11cc36d86c10d22))))) (q (q (q (q (w 0xd6c08c400f8032 0x26c3e6406d81aa 0x1b43e987db0137 0x9ac00c800f0062) (w 0x16b2007cab1003e 0x16200cc4f509de 0x2ac401940599772 0x1f2406a80968067)) (q (w 0x1e340a2814b0022 0x184432a80330516 0x46007826b0062 0x10c12182cd1939) (w 0x18dc11480190066 0x290447387370c22 0x9ac55b80310022 0x13ac007801f0a86))) (q (q (w 0x1ac59e81a48023 0x184432a80d50df2 0xce4268843063e 0x1ae14581450f19) (w 0xcc036cab10f91 0x4613580310022 0x2f8c43f814f13dd 0x25e308868300c2)) (q (w 0x1be400b81590035 0x1e1200dc80703e6 0xb4c00d87a30296 0xa1c021824305a2) (w 0x1a0c32a80970516 0x8a400c86110c6e 0x25c14488e70e6e 0xc40088ab1012f)))) (q (q (q (w 0x46007854304d6 0x173c3978a4104c5 0x3e007801f0022 0x34431280e10029) (w 0x12c3f081d7059e 0x643088655085a 0x4611488e70e6e 0x1dbc3c6828b1061)) (q (w 0x1be200ac14d0296 0x13c1e440a3879a 0x13e1d1800f003e 0xf841b980890b35) (w 0xa2c1a240898ada 0xe8c04483c8817b 0xb342ed86a08113 0x1ca415a8c2b03ba))) (q (q (w 0x15ac5008bad036e 0x2ff455540bf9656 0x15ac4a28bad06ba 0x2fc08a40c39656) (w 0xc7c0618114817f 0x9ac42688430062 0x1b04275804f001e 0x2fa061c01f08e6)) (q (w 0x184431b80c30452 0x3c275804f003e 0x3e007801f074a 0x1f7c3e984670ab1) (w 0xdc0188ab1003f 0x212027c26b001e 0x1f7c2cf87c9016e 0xde007803704d6))))))) (q (q (q (q (q (q (w 0xda05bc0b90981 0x86a01bc04f1562 0xb44167819502b2 0x1a0c3f9804b13b2) (w 0x239c39b80190c22 0x2c401b404f8452 0x18d405140379562 0x150c135880b00aa)) (q (w 0x28e5dc8a1280ab 0x2c613580550061 0x2c405fc04f0f91 0x72a061c00f09ee) (w 0x212c423817508be 0x10b4025818f0fd2 0x35400784f7009e 0x354088826b0062))) (q (q (w 0x2fc062c26b0062 0x2fe00784f70186 0x15458780a30f09 0xfcc04a819b0062) (w 0x1561358037001e 0x1cdc0608091108d 0x18d41d187270d06 0x21c348861111ce)) (q (w 0x3c27b826b1016 0x1f32043c2870512 0x28c22e8ab70b0e 0x1f6c58787850176) (w 0xa141458055010e 0x3c04a83f3017e 0x15cc5d64055806e 0x13dc02740918a62)))) (q (q (q (w 0x17f40488b608177 0x1e140518bb90a76 0x1f2405d82850516 0xdc00788fd0162) (w 0x19c2fe409180aa 0x21c06240679772 0x15c430240878122 0x28e2ed82e10146)) (q (w 0x2c62938c550a75 0x28c0588bbf16c1 0x1b6c15b80dd0f0a 0x103439d87390c6e) (w 0x1f4411480310156 0x15404880870f92 0x1561358037001e 0x3540ef807d10c5))) (q (q (w 0x2124135800f0062 0x22543e9888f0ff2 0x28c2ba408780aa 0x9ac04a83f30ff6) (w 0x2f43ca800f006e 0x24642482290796 0x35420681df008d 0x220404884dd0062)) (q (w 0x1f4c44a8229010e 0x15442487f9111e 0x1e42023c26b0a86 0x2b42b580a5086a) (w 0x11e0078037008e 0x143428581a7055d 0x2ac402340558a66 0x239c39b83a0808f))))) (q (q (q (q (w 0x19041bd8006810f 0x290402a89f716c6 0x136a003c19b07e6 0x190428a8383076a) (w 0x1544fb800b16c6 0x2544f8400b9482 0x2c2b88ab31436 0x2902003c3f3000e)) (q (w 0x2e4fb8a1b0ae2 0x69c2ec8a910629 0x29043448a7d09b6 0x1c5b088fd0a66) (w 0xdc00780470016 0x5ec43980ea80ab 0xc45488145050a 0x14c426d82830bfa))) (q (q (w 0x17641bb83151482 0x1540b98a951722 0x9ac0078037008e 0x2e0058b6080ab) (w 0xc4048c5c3010d 0x13745208a7d0147 0x1541358047000e 0x180a052c00f006e)) (q (w 0x15405285710146 0x3c023800709ba 0x1c005803704d6 0x2e023800f006e) (w 0xc426e80911529 0x11c00380550016 0x1e135800f006e 0x1e42005cbd306bd)))) (q (q (q (w 0x2ee45d7853b0542 0x1ac05c804a808f 0x1ae01c884880ab 0x9ac007823d006d) (w 0x7c0184007800e 0x14a007c26b0002 0x7e4738737138e 0x1c3e9806f0fb1)) (q (w 0x22c1438aca806f 0x23c2a481b70ac6 0x3b401e84a306ba 0x24c06a88070df2) (w 0x1ae442788510f92 0x195434886931096 0x1c01a87170c22 0x21fa037c26b0062))) (q (q (w 0xfa45cd82850eae 0x4fa047c6110d06 0x29bc15740918ec2 0x1d5c03182850782) (w 0x28e1358031100e 0x244051801f0fad 0x24a45848315011e 0x1c30886830caa)) (q (w 0x8a41358031001e 0x137c0c9401f80de 0x3fc02282870e7a 0x35437c875701c2) (w 0x8a430886830caa 0x14a037c8e70e6e 0x1cdc01b80250886 0x1c015822911ce)))))) (q (q (q (q (q (w 0x1d042e6401f803e 0x177421885250852 0x21c40386f90442 0x9ac0188551081a) (w 0x11cc36d86110caa 0x1fa42f088e70e6e 0x1c42786b9109a 0x7c00787c9108e)) (q (w 0x5640378886806f 0x201c0f984d1002e 0x1a0c32a826b0062 0x21e2f080070c22) (w 0x9ac043875d0061 0xdc114801f001e 0x2ac400388e70e6e 0x258420282de803f))) (q (q (w 0x9ac2c940378942 0x1b4043c6110caa 0x1c35c803701da 0x1f240198030806f) (w 0x7c01b805504d6 0x25c018403790a2 0x23e558801f04d6 0x229c041814b13a5)) (q (w 0x13c3eb828b0f32 0x9ac558808f09be 0x1cdc029801f099a 0xdc114800711ce) (w 0xa2c04c8758806f 0xc2029c04f0fae 0x21740ef40838036 0x201c292806e812f)))) (q (q (q (w 0xc2037c6110caa 0x5407a40998aa2 0x1f2200ac851010e 0x214401b801500aa) (w 0x1560478015803e 0x222c3e8814d056d 0xc2043c26b0002 0x1f442f0826b00de)) (q (w 0x15404380990fea 0x18dc1358ab100a6 0x7c47387370c22 0x5600a8229006e) (w 0x1a4434983350f79 0x3fc00b8044803f 0x7cc06a88070df2 0x54004806c802f))) (q (q (w 0x1164948b5c806f 0x140413a8053908e 0x1f2401580d50746 0x5427b800709da) (w 0x9ac01888490fd2 0x27202ac0371562 0x1404029840d0a36 0x1fa427b84ed0746)) (q (w 0x884101836680a7 0xa2c3ab804b0456 0x210c04f8ad50b7a 0x201c37c803d00a6) (w 0x1a0c32a801501aa 0x24c42587e90c22 0x1c348869310a2 0x154036826b0062))))) (q (q (q (q (w 0xb4c43b4037806e 0x2400f86390c26 0x13dc027828d04d6 0x26e433681328013) (w 0x641d189290fa2 0xc447387370452 0x2c053403d84d6 0xe2401e87cd127a)) (q (w 0x1f4c3ed878500ce 0x9ac01880170f82 0x1a0c32a86910dda 0x1cdc11480190c22) (w 0xa1c146828511ce 0x2427b804f0516 0x2e5588015006e 0x136c00b847f0f09))) (q (q (w 0x13dc1358a550062 0x17f41608766807b 0x1e143e6847f029e 0xf401880170fb6) (w 0x1954348872704d6 0x120414586110d06 0x13c14280090016 0x2ac400a84f7006e)) (q (w 0x1dc12e80f68017 0x2c1358015922a 0x25845738574806f 0x1e340338c43104e) (w 0x9ac3f98983050a 0x3b42c9403d8b9e 0x184432a826b007a 0x13a42e7806b140a)))) (q (q (q (w 0x1c4288211006e 0xf6036800b04d6 0x442a80b70f91 0xc4064878c80a7) (w 0x14c131845d08fe 0xf4428800b04d6 0x3e558800e807b 0x2c0c30183990101)) (q (w 0x156030803080a7 0x24aa030c03d04d6 0x1a644a5826308ba 0x217402e406785fe) (w 0xa14330805d88ba 0x186005826b00c2 0x1c01b84e90072 0x35c3bb406b801e))) (q (q (w 0x1c00585cf00a6 0x218a037c06b001e 0x1fe4447806f012e 0x1ae01e826b00d6) (w 0x14a037c3050d61 0x2ac4037809b0b9e 0x1c558806b0fa6 0x1f6a029c00f0016)) (q (w 0x1f6c44a803900c2 0xdc27480531562 0x212007c00f000e 0x4558888b016a) (w 0xf6007826b007a 0x1ac45b080570a4d 0x13a4558814d0c3a 0xa72029c2cd03d2)))))))) (q (q (q (q (q (q (w 0x2be4271885f080a 0xc4054882700a6 0x98c558845d08fe 0x9ac01e80370b9e) (w 0x2e007800b000e 0x125a007c00100d9 0x7c00482cd142e 0x3c1148001000e)) (q (w 0x119c01840099562 0x184c3ef826b004e 0x2ac4000826b0fa6 0x2fac1618504801f) (w 0x21402582cd03fe 0x3c00480010c26 0x26558800b04d6 0x115c3f58ae701ed))) (q (q (w 0x3422e88ff078a 0x2c00480ad0746 0xac30e8076801f 0x2124004826b001e) (w 0x3e558800709d2 0xe41d1805d0019 0x24005826b0f92 0x3c00fcab11092)) (q (w 0x6bc0da8030801f 0xe2c1ec84b1072e 0x268447f84c700a2 0x34017845d0ede) (w 0x9ac35c802b0746 0x1c427884b0fd2 0x3c3d5800b1092 0xd438b86110caa)))) (q (q (q (w 0x5455887c90012 0x24003826b09d2 0x2ac4084400f803e 0x1e40088892803f) (w 0x2764027815902fa 0xd438b86110d06 0x239c39b82290032 0x90c16880828023)) (q (w 0x1a0c32a826b0086 0x8a400c86110c6e 0xa2414388e70e6e 0x3c0568c1f0022) (w 0x2c2bf80090bc2 0x71c1864027800e 0x18dc26f80410057 0x8a400c8a370c22))) (q (q (w 0xbe14488e70e6e 0x195413580170061 0x2b460f86110d06 0x2c00485e1001e) (w 0x1cfc35280da806f 0x137c017819302b2 0xa1c1448027006e 0x15fc0038c1f0022)) (q (w 0x1cdc51b85e1015a 0x8a4004800b11ce 0x1240154011801e 0x28dc308863709be) (w 0x8a400c80350e2e 0x9e14488e70e6e 0x13a400a8ab10021 0x46004800704d6))))) (q (q (q (q (w 0x176c4ec8285185d 0x254286879102f6 0xae29580ad09da 0x2ac41428055183d) (w 0x44295802b1242 0x1784056800704d6 0x2c00786110d06 0x644045400f8012)) (q (w 0x2b4003803301aa 0x9ac00580310c22 0x2400580ad003e 0x90c16b87aa8023) (w 0x16f43c682010296 0x2134008828b061a 0x1c3f4884b0d72 0x3c2f0800b0afe))) (q (q (w 0x244738737146e 0x7fc02681788023 0x2c3f9804b059a 0x90a015c009001e) (w 0x56401382d10a22 0x7cc06a80170036 0x184431b86830caa 0x239c39b82290032)) (q (w 0xc400f8289050e 0x2c056857f04d6 0x242f080110056 0x1c13584e9002a) (w 0x11c09c40078012 0x1c2958af71482 0x2c056826b001e 0x29a43e340078012)))) (q (q (q (w 0x2e0008009800e 0x3b4034400f9562 0x12e41d78ad91462 0x157c0db829b0eda) (w 0x20f41bd85550aba 0x4bc03880308023 0x4436c883311e2 0x1a4431a86e30e4e)) (q (w 0x1f9441a87c71016 0x3c1d180071056 0x2ac4534854309d6 0x2e1c1a583968023) (w 0x4bc03980d301c2 0x5e03184b910fa 0x13f4157858306e9 0x239c51b831714de))) (q (q (w 0x2e6c23e876c8033 0x641e0401b87d2 0x1c5c460835d0a92 0x6c0488017006a) (w 0xc449483150672 0x20dc3f2882b0ce6 0x1c0441d801d107a 0x20e4239894b0c6a)) (q (w 0x4401a8717000e 0xbc43a14017801e 0x33425483691636 0x239c39b8449081a) (w 0x20cc292803112ba 0x20ac2f08017039e 0x1c0441d88350fca 0x3c41c84730dc6)))))) (q (q (q (q (q (w 0x2ac400387c70022 0x1640d4401194d2 0x12fc01f8833065e 0x5427487c71056) (w 0x5e00780070022 0xa8c22e870700bd 0xf6c03382850cc2 0x1fc3b68a990412)) (q (w 0x13a400b80630972 0x20ac0078011002a 0x1c3e38835107a 0x112008cab114d2) (w 0x5e03e84ed0a02 0x1f1c00b80c11065 0x13dc00783a3000e 0x5e5588a690022))) (q (q (w 0xccc46980b30fcd 0x98c0018245122e 0x25a462183808007 0x7a458187a905c2) (w 0x1124256882704c6 0x20ac2a380031066 0xe2e78007106a 0x1984490845d022d)) (q (w 0x1db41048067050a 0x20d441e80030972 0x3c0088017047a 0x29a40038325000e) (w 0x81c12480ae8007 0x90c34387f303a2 0x3e07982d3020e 0x20f441b882b0a86)))) (q (q (q (w 0x1c00183370f52 0x29a4008c007064a 0x15242c184fc802f 0x12e449a835d062e) (w 0x1c5c104876d005a 0x239c01a839f146e 0xcdc3d4883909be 0x13a400a80008033)) (q (w 0x20ac41e883b0032 0xc940038003002e 0x8a00bca69000e 0x1f944158243040e) (w 0x54200cc007106e 0x2d7423f8399005a 0x6401082630d7e 0x5c3e3800101e6))) (q (q (w 0xcdc3d482d3107a 0x4441d882b0006 0xe5348ab1000e 0xc3e380890001) (w 0xc92008cab1000e 0x7401440178002 0x5400080070033 0x13a400183a30002)) (q (w 0x4600383250022 0xc1d18019002d 0x2a40094015800e 0x2ee41e282850f16) (w 0x194490845d123a 0x20ac1d1800d0b9e 0x261c00a88370fca 0x151c05084f70afe))))) (q (q (q (q (w 0xc00387c70002 0xfac032400d8022 0x4050800d106a 0x4400380030f8e) (w 0xe5348ab1002a 0x29a43e380251069 0xea006c003000e 0x20d400080050072)) (q (w 0x29a400180070f8e 0x23d2000cab1001a 0x1ea416982430412 0x81c073400d866e) (w 0xe7c47886870fe6 0x1ea400780f305a6 0x20dc41e83370f8e 0x4003882b0fca))) (q (q (w 0x3441e400f94d2 0x3c00080071056 0x9401d400194d2 0x1c5348005106a) (w 0x1bd410540058006 0x19540e8819d0492 0x41c3f982430d0e 0x1ea407982d30c22)) (q (w 0x20ac3f28837105e 0x42bf8003000e 0x16002800a801b 0x1400383370019) (w 0x16a002c00914d2 0x36000800714d2 0x1c01c8a691069 0x12001c0050006)))) (q (q (w 0xcda006c00b001a 0x115c0a88791096e 0x12742958007011a 0x100c52d807508fe) (w 0xc006800b0002 0x1ec5588009000a 0x0 0x0)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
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
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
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
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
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
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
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
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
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
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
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
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h23 h32 h55 h59 h61 h80 h95 h96 h97 h107 h110 h114 h125 h126
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2404126 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4007,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u32 Z1196 32),Z2060,(R u126 Z3221 126)⟩,⟨⟨Z345,Z4124,Z345,Z345⟩,(R u95 Z1378 95),Z2269,Z3578⟩,⟨Z633,(R u34 (R u1 Z1663 1) 34),(R (R Z2619 u55 55) u59 59),Z3787⟩,⟨(R Z938 u23 23),Z1898,Z2871,Z3916⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4028 u23 23),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1239,Z2109,Z3318⟩,⟨⟨(R u1 Z421 1),Z4147,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1436,(R (R (R Z2325 u110 110) u111 111) u125 125),Z3633⟩,⟨(R u80 Z700 80),Z1764,Z2656,Z3813⟩,⟨(R u18 Z983 18),(R Z1955 u110 110),Z2912,Z3938⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4048,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1283,(R u98 Z2163 98),Z3432⟩,⟨Z516,(R u95 Z1476 95),(R u63 Z2394 63),Z3686⟩,⟨(R u80 Z807 80),(R u34 Z1810 34),(R Z2699 u114 114),Z3848⟩,⟨Z1053,(R (R Z2009 u111 111) u119 119),(R (R Z2964 u123 123) u125 125),Z3961⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4104,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u82 Z1323 82),Z2226,Z3496⟩,⟨(R Z586 u16 16),(R u126 Z1545 126),Z2511,Z3737⟩,⟨(R u82 (R u65 Z859 65) 82),Z1860,Z2756,Z3886⟩,⟨(R u82 Z1109 82),Z2040,Z3071,(R Z3981 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4011,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u32 Z1202 32),Z2067,(R (R u126 (R (R Z3227 u110 110) u125 125) 126) u128 128)⟩,⟨⟨Z353,Z4129,Z353,Z353⟩,(R u32 Z1399 32),(R Z2273 u107 107),Z3593⟩,⟨Z648,(R u34 Z1719 34),Z2636,Z3793⟩,⟨Z961,Z1905,(R Z2880 u55 55),(R Z3922 u23 23)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4032 u23 23),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1248,(R u34 Z2119 34),Z3325⟩,⟨⟨(R u65 Z437 65),Z4156,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1447,Z2330,Z3641⟩,⟨(R (R Z745 u16 16) u31 31),Z1769,Z2673,Z3828⟩,⟨(R u82 Z999 82),Z1965,Z2932,Z3944⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4056,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u18 Z1290 18),Z2174,Z3451⟩,⟨Z522,(R u95 Z1485 95),(R u63 Z2401 63),Z3691⟩,⟨(R u80 Z814 80),(R u98 Z1826 98),(R (R Z2721 u55 55) u61 61),Z3860⟩,⟨Z1070,Z2014,Z2981,Z3965⟩⟩,⟨⟨⟨Z305,Z4109,Z305,Z305⟩,(R u82 Z1332 82),Z2230,Z3505⟩,⟨(R u80 Z608 80),(R u127 (R u95 Z1594 95) 127),(R (R Z2537 u97 97) u114 114),Z3749⟩,⟨(R u18 Z891 18),Z1872,(R Z2779 u62 62),Z3898⟩,⟨(R u82 Z1120 82),Z2044,(R Z3092 u59 59),Z3985⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4017 u23 23),Z88,Z88⟩,Z1215,Z2080,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨(R u80 Z387 80),Z4135,(R u80 Z387 80),(R u80 Z387 80)⟩,(R u32 Z1406 32),Z2283,Z3613⟩,⟨Z657,(R u98 Z1736 98),(R Z2644 u123 123),Z3799⟩,⟨Z967,(R u34 Z1916 34),Z2897,(R Z3929 u107 107)⟩⟩,⟨⟨⟨Z139,(R Z4039 u107 107),Z139,Z139⟩,Z1260,(R u34 Z2131 34),Z3333⟩,⟨⟨(R u65 Z447 65),Z4162,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1464,Z2342,Z3654⟩,⟨(R (R Z749 u16 16) u31 31),Z1782,Z2681,Z3832⟩,⟨(R u82 Z1009 82),(R Z1983 u55 55),(R (R Z2938 u59 59) u61 61),Z3951⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4061,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u18 Z1303 18),Z2185,Z3464⟩,⟨Z529,(R u32 Z1502 32),Z2456,Z3706⟩,⟨(R (R u80 Z824 80) u96 96),(R u98 Z1836 98),Z2732,Z3868⟩,⟨(R u18 Z1077 18),Z2020,Z2994,Z3971⟩⟩,⟨⟨⟨(R Z323 u23 23),(R Z4114 u107 107),(R Z323 u23 23),(R Z323 u23 23)⟩,Z1349,Z2240,Z3525⟩,⟨Z620,(R u127 (R u95 Z1599 95) 127),(R u34 (R u18 Z2557 18) 34),Z3761⟩,⟨(R u82 Z903 82),Z1880,(R u126 Z2787 126),Z3906⟩,⟨(R u95 Z1160 95),Z2051,Z3097,(R Z3995 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R (R Z4023 u23 23) u107 107),(R u1 Z101 1),(R u1 Z101 1)⟩,(R Z1229 u96 96),Z2089,(R u63 Z3272 63)⟩,⟨⟨Z406,Z4139,Z406,Z406⟩,(R u32 Z1413 32),(R Z2300 u61 61),Z3618⟩,⟨Z664,Z1751,Z2652,Z3805⟩,⟨(R u18 Z973 18),(R u98 Z1937 98),(R (R Z2907 u119 119) u128 128),Z3934⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4044,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1274,(R u98 Z2151 98),Z3341⟩,⟨Z469,(R (R Z1471 u31 31) u61 61),(R u63 Z2385 63),Z3670⟩,⟨(R u95 (R u80 Z758 80) 95),Z1799,Z2692,Z3840⟩,⟨Z1032,Z1991,Z2958,Z3956⟩⟩,⟨⟨⟨Z249,Z4085,Z249,Z249⟩,Z1311,(R Z2195 u59 59),Z3489⟩,⟨Z533,(R Z1525 u62 62),(R u80 Z2479 80),Z3721⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1841 98),(R (R Z2750 u119 119) u125 125),Z3882⟩,⟨(R u18 Z1089 18),Z2029,(R u126 Z3003 126),Z3976⟩⟩,⟨⟨⟨Z336,(R Z4119 u107 107),Z336,Z336⟩,(R (R Z1366 u31 31) u59 59),Z2265,Z3564⟩,⟨Z628,(R u32 (R Z1628 u31 31) 32),Z2597,Z3765⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),Z1887,(R u126 Z2794 126),Z3910⟩,⟨(R u95 Z1169 95),Z2055,(R (R Z3119 u123 123) u128 128),Z3999⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4008,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u32 Z1197 32),Z2063,(R (R u126 (R (R Z3224 u110 110) u125 125) 126) u128 128)⟩,⟨⟨Z346,Z4125,Z346,Z346⟩,(R Z1391 u123 123),(R Z2270 u107 107),Z3579⟩,⟨Z634,(R u34 (R u1 Z1666 1) 34),(R (R Z2620 u55 55) u59 59),Z3789⟩,⟨(R Z940 u23 23),(R Z1900 u97 97),Z2872,Z3918⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4029 u23 23),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1241,(R (R Z2112 u97 97) u107 107),Z3319⟩,⟨⟨(R u1 Z423 1),Z4149,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1440,(R (R (R Z2326 u110 110) u111 111) u125 125),Z3635⟩,⟨(R Z722 u110 110),Z1765,Z2665,Z3817⟩,⟨(R u18 Z985 18),Z1958,Z2920,Z3940⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4053,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1286,(R Z2166 u110 110),Z3437⟩,⟨Z517,Z1478,(R u63 Z2396 63),Z3688⟩,⟨(R u80 Z808 80),(R u34 Z1811 34),Z2700,Z3849⟩,⟨Z1059,(R (R Z2010 u111 111) u119 119),Z2965,Z3962⟩⟩,⟨⟨⟨Z300,Z4105,Z300,Z300⟩,(R u82 Z1325 82),Z2227,Z3498⟩,⟨(R Z588 u16 16),(R u126 Z1546 126),Z2512,Z3739⟩,⟨(R u82 (R u65 Z862 65) 82),Z1866,Z2757,Z3895⟩,⟨(R u82 Z1113 82),Z2041,Z3085,(R Z3982 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4012,(R u65 Z29 65),(R u65 Z29 65)⟩,(R Z1205 u23 23),Z2070,(R u126 (R (R Z3228 u110 110) u125 125) 126)⟩,⟨⟨Z359,Z4130,Z359,Z359⟩,(R u32 Z1400 32),(R Z2274 u107 107),Z3595⟩,⟨Z651,(R u34 Z1720 34),(R (R Z2641 u119 119) u123 123),Z3794⟩,⟨Z962,(R u34 Z1906 34),(R Z2881 u55 55),Z3923⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4034,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1251,(R u34 Z2122 34),Z3327⟩,⟨⟨(R u65 Z440 65),Z4158,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1452,Z2331,Z3642⟩,⟨(R Z746 u16 16),Z1770,Z2678,Z3829⟩,⟨(R u82 Z1000 82),Z1971,(R (R Z2933 u59 59) u61 61),Z3945⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4057,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u18 Z1293 18),Z2177,Z3460⟩,⟨Z524,(R u95 Z1487 95),(R u63 Z2402 63),Z3697⟩,⟨(R u80 Z816 80),(R u98 Z1827 98),(R (R Z2722 u55 55) u61 61),Z3861⟩,⟨Z1071,Z2016,(R Z2990 u62 62),Z3967⟩⟩,⟨⟨⟨Z309,Z4110,Z309,Z309⟩,Z1341,Z2231,Z3517⟩,⟨Z615,(R u127 (R u95 Z1595 95) 127),(R (R Z2538 u97 97) u114 114),Z3756⟩,⟨(R u18 (R Z900 u2 2) 18),Z1874,(R u126 Z2781 126),(R Z3900 u23 23)⟩,⟨(R u82 Z1121 82),Z2045,(R Z3093 u59 59),Z3986⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z4018 u23 23),(R u1 Z89 1),(R u1 Z89 1)⟩,Z1218,Z2083,(R u63 Z3269 63)⟩,⟨⟨(R u80 Z388 80),Z4136,(R u80 Z388 80),(R u80 Z388 80)⟩,(R u32 Z1407 32),Z2285,Z3614⟩,⟨Z659,(R u98 Z1739 98),(R (R Z2645 u119 119) u123 123),Z3800⟩,⟨Z970,(R u34 Z1917 34),Z2898,Z3930⟩⟩,⟨⟨⟨Z173,Z4040,Z173,Z173⟩,Z1265,(R u34 Z2134 34),Z3335⟩,⟨⟨(R u65 Z449 65),Z4163,(R u65 Z449 65),(R u65 Z449 65)⟩,(R Z1468 u31 31),Z2344,Z3661⟩,⟨(R Z750 u31 31),Z1791,Z2682,Z3833⟩,⟨(R u82 Z1011 82),(R Z1984 u55 55),Z2946,Z3952⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4062,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z1305 18),(R Z2191 u59 59),Z3465⟩,⟨Z530,(R u32 Z1503 32),(R Z2458 u16 16),Z3716⟩,⟨(R (R u80 Z827 80) u96 96),(R u98 Z1837 98),Z2736,Z3875⟩,⟨(R u18 Z1081 18),Z2021,Z2995,Z3972⟩⟩,⟨⟨⟨Z330,(R Z4115 u107 107),Z330,Z330⟩,Z1355,Z2242,Z3546⟩,⟨Z621,(R (R u95 Z1600 95) u96 96),(R u34 (R u18 Z2560 18) 34),Z3762⟩,⟨(R u82 Z906 82),Z1881,(R u126 Z2788 126),(R Z3907 u107 107)⟩,⟨Z1161,Z2052,Z3111,(R Z3996 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R Z4024 u23 23),(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1234 u96 96),Z2096,(R u63 (R u32 Z3273 32) 63)⟩,⟨⟨(R u1 Z411 1),Z4141,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1424,(R Z2302 u61 61),Z3619⟩,⟨Z665,Z1752,Z2653,Z3806⟩,⟨(R u18 Z974 18),(R u98 Z1938 98),(R (R Z2909 u119 119) u128 128),Z3935⟩⟩,⟨⟨⟨Z194,Z4045,Z194,Z194⟩,Z1277,(R u98 Z2152 98),Z3384⟩,⟨Z512,(R (R Z1473 u31 31) u61 61),(R u63 Z2388 63),Z3682⟩,⟨(R u95 Z764 95),(R u34 Z1800 34),Z2693,Z3841⟩,⟨Z1043,(R (R Z2005 u111 111) u119 119),(R (R Z2959 u123 123) u125 125),Z3957⟩⟩,⟨⟨⟨Z261,Z4095,Z261,Z261⟩,(R u82 Z1316 82),(R Z2196 u59 59),Z3491⟩,⟨(R Z561 u107 107),(R u126 Z1533 126),(R (R (R Z2482 u110 110) u111 111) u128 128),Z3722⟩,⟨(R u18 (R u1 Z836 1) 18),Z1850,(R Z2751 u125 125),Z3883⟩,⟨(R u18 Z1094 18),Z2031,(R u126 Z3004 126),Z3977⟩⟩,⟨⟨⟨Z341,(R Z4120 u107 107),Z341,Z341⟩,(R (R Z1367 u31 31) u59 59),Z2266,Z3572⟩,⟨Z630,(R u32 (R (R Z1629 u16 16) u31 31) 32),Z2598,Z3773⟩,⟨Z917,Z1892,(R u126 Z2799 126),Z3912⟩,⟨(R u95 Z1172 95),Z2056,(R (R Z3120 u123 123) u128 128),Z4000⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4009,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u32 Z1199 32),Z2064,(R (R u126 (R Z3225 u125 125) 126) u128 128)⟩,⟨⟨Z347,Z4127,Z347,Z347⟩,Z1394,(R Z2271 u107 107),Z3589⟩,⟨Z637,(R u34 (R u1 Z1668 1) 34),Z2624,Z3791⟩,⟨Z950,(R Z1901 u97 97),Z2875,Z3919⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4030 u23 23),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1242,(R (R Z2114 u97 97) u107 107),Z3321⟩,⟨⟨(R u1 Z424 1),Z4153,(R u1 Z424 1),(R u1 Z424 1)⟩,(R Z1441 u96 96),(R (R Z2327 u110 110) u125 125),Z3637⟩,⟨Z724,Z1766,Z2670,Z3823⟩,⟨(R u82 Z997 82),Z1959,Z2921,Z3941⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4054 u107 107),(R u1 Z212 1),(R u1 Z212 1)⟩,Z1287,Z2171,Z3439⟩,⟨Z518,Z1479,(R u63 Z2398 63),Z3689⟩,⟨(R u80 Z810 80),(R u34 Z1813 34),Z2706,Z3854⟩,⟨Z1065,Z2011,Z2968,(R Z3963 u23 23)⟩⟩,⟨⟨⟨Z302,Z4106,Z302,Z302⟩,(R u82 Z1329 82),Z2228,Z3500⟩,⟨(R Z590 u16 16),(R Z1547 u96 96),Z2513,Z3742⟩,⟨(R u82 (R u65 Z864 65) 82),Z1867,Z2769,Z3896⟩,⟨(R u82 Z1114 82),Z2042,Z3086,Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4013,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1212,Z2076,(R (R u126 (R Z3229 u110 110) 126) u128 128)⟩,⟨⟨Z363,Z4131,Z363,Z363⟩,(R u32 Z1401 32),Z2276,Z3596⟩,⟨Z653,(R u34 (R Z1729 u2 2) 34),(R (R Z2642 u119 119) u123 123),Z3795⟩,⟨Z963,(R u34 Z1910 34),(R Z2883 u55 55),Z3924⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4036,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1254,(R u34 Z2125 34),Z3328⟩,⟨⟨(R u65 Z441 65),Z4159,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1453,Z2333,Z3644⟩,⟨(R (R Z747 u16 16) u31 31),Z1778,Z2679,Z3830⟩,⟨(R u82 Z1007 82),(R Z1979 u55 55),(R (R Z2934 u59 59) u61 61),Z3949⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4059,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u18 Z1297 18),Z2179,Z3462⟩,⟨Z525,Z1500,Z2435,Z3703⟩,⟨(R u80 Z818 80),(R u98 Z1828 98),(R (R Z2724 u55 55) u61 61),Z3864⟩,⟨Z1074,Z2017,(R Z2991 u62 62),Z3969⟩⟩,⟨⟨⟨Z315,Z4111,Z315,Z315⟩,Z1343,Z2233,Z3521⟩,⟨Z618,(R u127 (R u95 Z1597 95) 127),(R (R Z2539 u97 97) u114 114),Z3758⟩,⟨(R u82 Z901 82),Z1875,Z2782,Z3901⟩,⟨(R u95 Z1157 95),Z2046,(R Z3094 u59 59),Z3993⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z4020 u23 23),(R u1 Z99 1),(R u1 Z99 1)⟩,Z1224,Z2086,(R u63 Z3270 63)⟩,⟨⟨(R u80 Z399 80),Z4137,(R u80 Z399 80),(R u80 Z399 80)⟩,(R u32 Z1411 32),(R Z2297 u61 61),Z3616⟩,⟨Z660,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2646 u119 119) u123 123),Z3801⟩,⟨(R u18 Z971 18),(R u34 Z1922 34),Z2901,Z3931⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4041,(R Z188 u66 66),(R Z188 u66 66)⟩,Z1268,(R u34 Z2135 34),Z3337⟩,⟨⟨(R u65 Z450 65),Z4165,(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R Z1469 u31 31) u61 61),(R Z2354 u62 62),Z3663⟩,⟨(R u80 Z752 80),(R (R Z1794 u97 97) u107 107),Z2690,Z3835⟩,⟨(R u82 Z1012 82),Z1985,Z2947,Z3953⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4063,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z1306 18),Z2192,Z3467⟩,⟨Z531,(R u32 Z1512 32),(R Z2459 u16 16),Z3718⟩,⟨(R (R u80 Z828 80) u96 96),(R u98 Z1839 98),(R (R Z2747 u119 119) u125 125),Z3880⟩,⟨(R u18 Z1083 18),Z2025,(R u126 Z2997 126),Z3973⟩⟩,⟨⟨⟨Z333,(R Z4116 u107 107),Z333,Z333⟩,(R (R Z1363 u31 31) u59 59),Z2261,Z3553⟩,⟨Z622,(R u32 Z1617 32),(R u34 (R u18 Z2561 18) 34),Z3763⟩,⟨(R u82 Z907 82),Z1882,Z2789,Z3908⟩,⟨(R u95 Z1163 95),Z2053,Z3112,Z3997⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R Z4025 u23 23),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1235,Z2097,(R u63 (R u32 Z3274 32) 63)⟩,⟨⟨(R u1 Z417 1),Z4143,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1429,Z2320,Z3620⟩,⟨Z671,Z1754,Z2654,Z3809⟩,⟨(R u18 Z981 18),(R u98 Z1943 98),(R (R Z2910 u119 119) u128 128),Z3936⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4046,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1280,(R u98 Z2157 98),Z3385⟩,⟨Z513,(R u95 Z1474 95),(R u63 Z2390 63),Z3683⟩,⟨(R u80 Z804 80),(R u34 Z1801 34),(R Z2696 u114 114),Z3842⟩,⟨(R Z1044 u23 23),(R Z2006 u111 111),(R (R Z2960 u123 123) u125 125),Z3958⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4097,(R Z294 u66 66),(R Z294 u66 66)⟩,(R u82 Z1319 82),Z2223,Z3493⟩,⟨(R Z563 u107 107),(R u126 Z1535 126),Z2488,Z3724⟩,⟨(R u18 (R u1 Z838 1) 18),Z1852,(R (R Z2752 u119 119) u125 125),Z3884⟩,⟨(R u82 Z1103 82),Z2034,(R u126 Z3010 126),Z3978⟩⟩,⟨⟨⟨Z342,(R Z4121 u107 107),Z342,Z342⟩,(R u95 Z1368 95),Z2267,Z3574⟩,⟨Z631,(R u32 (R (R Z1630 u16 16) u31 31) 32),(R (R Z2615 u55 55) u59 59),Z3774⟩,⟨Z926,Z1893,(R Z2802 u114 114),Z3914⟩,⟨(R Z1178 u119 119),Z2057,(R (R Z3122 u123 123) u128 128),Z4005⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4010,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u32 Z1200 32),Z2065,(R (R u126 (R (R Z3226 u110 110) u125 125) 126) u128 128)⟩,⟨⟨Z348,Z4128,Z348,Z348⟩,(R u32 Z1395 32),(R Z2272 u107 107),Z3591⟩,⟨Z643,(R u34 (R u1 Z1669 1) 34),Z2630,Z3792⟩,⟨Z952,(R Z1903 u97 97),Z2878,Z3920⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4031 u23 23),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1247,Z2117,Z3324⟩,⟨⟨(R u1 Z426 1),Z4154,(R u1 Z426 1),(R u1 Z426 1)⟩,(R Z1442 u96 96),(R (R Z2328 u111 111) u125 125),Z3639⟩,⟨Z735,Z1768,Z2671,Z3826⟩,⟨(R u82 Z998 82),Z1962,Z2922,(R Z3943 u23 23)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4055,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1288,Z2172,Z3445⟩,⟨Z519,(R u95 Z1484 95),(R u63 Z2399 63),Z3690⟩,⟨(R u80 Z812 80),Z1824,Z2707,Z3858⟩,⟨Z1069,Z2013,Z2969,Z3964⟩⟩,⟨⟨⟨Z304,Z4108,Z304,Z304⟩,(R u82 Z1331 82),Z2229,Z3503⟩,⟨(R u80 Z603 80),(R u127 (R u95 Z1592 95) 127),Z2525,Z3745⟩,⟨(R u82 (R u65 Z866 65) 82),Z1868,(R Z2778 u62 62),Z3897⟩,⟨(R u82 Z1115 82),Z2043,Z3091,Z3984⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4014,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1214,Z2077,(R u63 Z3235 63)⟩,⟨⟨(R u80 Z384 80),Z4133,(R u80 Z384 80),(R u80 Z384 80)⟩,Z1404,Z2281,Z3602⟩,⟨Z654,(R u98 Z1735 98),(R Z2643 u119 119),Z3797⟩,⟨Z964,(R u34 Z1911 34),(R Z2884 u55 55),Z3928⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4038,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1259,(R u34 Z2128 34),Z3331⟩,⟨⟨(R u65 Z443 65),Z4160,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1455,Z2336,Z3651⟩,⟨(R (R Z748 u16 16) u31 31),Z1779,Z2680,Z3831⟩,⟨(R u82 Z1008 82),(R Z1982 u55 55),(R (R Z2935 u59 59) u61 61),(R Z3950 u107 107)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4060,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u18 Z1299 18),Z2183,Z3463⟩,⟨Z528,(R u32 Z1501 32),Z2446,Z3704⟩,⟨(R u80 Z821 80),(R u98 Z1829 98),(R (R Z2726 u55 55) u61 61),Z3866⟩,⟨Z1076,Z2019,(R u126 Z2992 126),(R Z3970 u107 107)⟩⟩,⟨⟨⟨Z318,Z4112,Z318,Z318⟩,Z1344,Z2235,Z3524⟩,⟨Z619,(R u127 (R u95 Z1598 95) 127),(R u34 (R u18 Z2551 18) 34),Z3760⟩,⟨(R u82 Z902 82),Z1877,Z2783,Z3902⟩,⟨Z1158,Z2047,(R Z3096 u59 59),Z3994⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z4022 u23 23),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1227,Z2088,(R u63 (R u32 Z3271 32) 63)⟩,⟨⟨Z402,Z4138,Z402,Z402⟩,(R u32 Z1412 32),(R Z2299 u61 61),Z3617⟩,⟨Z663,Z1746,Z2647,Z3803⟩,⟨(R u18 Z972 18),(R u98 Z1932 98),(R (R Z2906 u119 119) u128 128),Z3932⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4042,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1271,(R u98 Z2145 98),Z3339⟩,⟨(R u65 Z452 65),(R (R Z1470 u31 31) u61 61),(R Z2355 u62 62),Z3665⟩,⟨(R u95 (R u80 Z753 80) 95),(R (R Z1796 u97 97) u107 107),Z2691,Z3837⟩,⟨Z1023,Z1988,Z2948,Z3955⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4081 u107 107),(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z1308 18),(R Z2193 u59 59),Z3488⟩,⟨Z532,(R u32 Z1514 32),(R Z2460 u16 16),Z3719⟩,⟨(R (R u80 Z829 80) u96 96),(R u98 Z1840 98),(R (R Z2748 u119 119) u125 125),Z3881⟩,⟨(R u18 Z1087 18),Z2028,(R u126 Z2998 126),Z3975⟩⟩,⟨⟨⟨Z335,(R Z4118 u107 107),Z335,Z335⟩,(R (R Z1364 u31 31) u59 59),Z2262,Z3559⟩,⟨Z625,(R u32 (R (R Z1627 u16 16) u31 31) 32),Z2594,Z3764⟩,⟨(R u82 Z910 82),Z1886,(R u126 Z2793 126),Z3909⟩,⟨(R u95 Z1166 95),Z2054,(R (R Z3118 u123 123) u128 128),Z3998⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),(R Z4026 u23 23),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1236,Z2100,Z3317⟩,⟨⟨(R u1 Z420 1),Z4145,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1430,(R (R (R Z2323 u110 110) u111 111) u125 125),Z3632⟩,⟨(R Z692 u16 16),Z1763,Z2655,Z3810⟩,⟨(R u18 Z982 18),(R u98 Z1950 98),(R Z2911 u128 128),Z3937⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4047,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1282,(R u98 Z2158 98),Z3422⟩,⟨Z515,(R u95 Z1475 95),(R u63 Z2392 63),Z3684⟩,⟨(R u80 Z805 80),(R u34 Z1802 34),(R Z2697 u114 114),Z3847⟩,⟨(R Z1046 u23 23),(R (R Z2008 u111 111) u119 119),(R (R Z2961 u123 123) u125 125),Z3959⟩⟩,⟨⟨⟨(R Z296 u66 66),(R Z4103 u107 107),(R Z296 u66 66),(R Z296 u66 66)⟩,(R u82 Z1322 82),Z2224,Z3495⟩,⟨Z568,(R u126 Z1536 126),Z2499,Z3735⟩,⟨(R u18 (R u1 Z840 1) 18),Z1854,Z2753,Z3885⟩,⟨(R u82 Z1107 82),Z2039,(R Z3015 u114 114),Z3979⟩⟩,⟨⟨⟨Z344,(R Z4122 u107 107),Z344,Z344⟩,(R u95 Z1372 95),Z2268,Z3575⟩,⟨Z632,(R u32 (R (R Z1631 u16 16) u31 31) 32),(R (R Z2616 u55 55) u59 59),Z3784⟩,⟨Z937,Z1894,Z2859,Z3915⟩,⟨Z1182,Z2059,(R Z3123 u128 128),Z4006⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
