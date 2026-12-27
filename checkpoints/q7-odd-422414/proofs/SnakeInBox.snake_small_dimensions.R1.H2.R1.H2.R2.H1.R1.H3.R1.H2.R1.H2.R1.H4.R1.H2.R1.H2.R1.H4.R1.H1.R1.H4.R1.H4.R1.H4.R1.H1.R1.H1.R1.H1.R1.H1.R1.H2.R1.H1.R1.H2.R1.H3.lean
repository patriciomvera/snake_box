import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s1872407 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 1876163) (lf 548871) (lf 548871)) (lf 131403384971431) (lf 136903762043093) (lf 139104060407996)) (node (lf 26940249612303) (lf 101717107875993) (lf 9298167940976811344028) (lf 3440987)) (node (lf 102814874558611) (lf 118210990497927) (lf 136904835915977) (lf 9663963152)) (node (lf 100617059377319) (lf 123709085556881) (lf 1085498367919390896) (lf 14362632278))) (node (node (node (lf 4764852231) (lf 126458199326806) (lf 4764852231) (lf 4764852231)) (lf 132503030849681) (lf 8265118743802991411352) (lf 3293455)) (node (lf 12013723795) (lf 1548349) (lf 1013431976714764496) (lf 3359079)) (node (lf 85837127663781805736280076) (lf 15638143177) (lf 131407411962059) (lf 138548129792016)) (node (lf 7046766601) (lf 8043744303020015894674) (lf 133605831098546) (lf 1425475))) (node (node (node (lf 1138699) (lf 126458870415456) (lf 1138699) (lf 1138699)) (lf 133602945163411) (lf 999920078253867162) (lf 3309867)) (node (lf 100615582834835) (lf 401441) (lf 1876195) (lf 3285391)) (node (lf 122056126677134) (lf 1053962173196812426) (lf 132507057873101) (lf 131951596797976)) (node (lf 102815948431499) (lf 14832803989) (lf 139104933028053) (lf 14362787926))) (node (node (node (lf 95118293049483) (lf 133056342933606) (lf 95118293049483) (lf 95118293049483)) (lf 16443220149) (lf 123709890978005) (lf 3359055)) (node (lf 31338296188951) (lf 1646787) (lf 1071984270166999238) (lf 3252619)) (node (lf 1400995) (lf 15906480269) (lf 16040911023) (lf 126454307012636)) (node (lf 7315234829) (lf 999917878962176150) (lf 136905574121656) (lf 1523813)))) (node (node (node (node (lf 1138823) (lf 15705071722) (lf 1138823) (lf 1138823)) (lf 1071953480082866342) (lf 123709622509721) (lf 3162371)) (node (lf 936845489248256140) (lf 136901614182553) (lf 15101321431) (lf 3318163)) (node (lf 120409073885339) (lf 963880284776317062) (lf 136904835670185) (lf 12483428368)) (node (lf 127005875314855) (lf 1080978823225868432) (lf 1666395641519816786) (lf 1335397))) (node (node (node (lf 10134610055) (lf 136353804124246) (lf 10134610055) (lf 10134610055)) (lf 1080961229026328720) (lf 9150593986187708924056) (lf 3244315)) (node (lf 14161436819) (lf 8389107741) (lf 123709958062288) (lf 3506535)) (node (lf 990895282651873428) (lf 6107537483) (lf 1071986469458690218) (lf 11678187544)) (node (lf 15637749927) (lf 1744981) (lf 66528306159669) (lf 15033811040))) (node (node (node (lf 9597722763) (lf 136354475212896) (lf 9597722763) (lf 9597722763)) (lf 8929061900174174208146) (lf 1810525) (lf 3350935)) (node (lf 100615582834823) (lf 614467) (lf 1892455) (lf 3457393)) (node (lf 2214830097) (lf 6241787981) (lf 130307900154029) (lf 10469269532)) (node (lf 129205167055019) (lf 47834326425623) (lf 9298262528114529304756) (lf 1876150))) (node (node (node (lf 1171471) (lf 136355146301546) (lf 1171471) (lf 1171471)) (lf 101717107859607) (lf 139103053766869) (lf 3490127)) (node (lf 972861642219094152) (lf 1745097) (lf 1071983720075411622) (lf 3449251)) (node (lf 1384611) (lf 183623408467982) (lf 1657386792527921232) (lf 136349911810076)) (node (lf 12685025453) (lf 1777753) (lf 2072701) (lf 16107651184)))) (node (node (node (node (lf 1204363) (lf 16643981379) (lf 1204363) (lf 1204363)) (lf 1450033) (lf 136904298930389) (lf 3293443)) (node (lf 1812127763) (lf 103916399648923) (lf 1827031) (lf 3473761)) (node (lf 14698111115) (lf 7047028745) (lf 1925227) (lf 119856431841296)) (node (lf 127005338427527) (lf 50033618214931) (lf 134706483716307) (lf 15704342563))) (node (node (node (lf 13355901063) (lf 15369715802) (lf 13355901063) (lf 13355901063)) (lf 1378130076700524562) (lf 1558296054712582170) (lf 3195173)) (node (lf 86321931657363) (lf 139100906021037) (lf 106994141370980030466244642) (lf 3391851)) (node (lf 14966546583) (lf 99740291233316286277107722) (lf 1941613) (lf 13087473688)) (node (lf 12416524425) (lf 14564368595) (lf 112434528969722038816768052) (lf 15704899690))) (node (node (node (lf 11476787339) (lf 15705350250) (lf 11476787339) (lf 11476787339)) (lf 7852171285) (lf 53332555816989) (lf 3547567)) (node (lf 118209782145171) (lf 1663171) (lf 1612345848116068390) (lf 3359091)) (node (lf 6509830169) (lf 14027432139) (lf 8855504637150434525356) (lf 12483526684)) (node (lf 8633913991695816810658) (lf 1540278906820018198) (lf 1693419988130267224) (lf 16241836146))) (node (node (node (lf 96216999387275) (lf 138554572243056) (lf 96216999387275) (lf 96216999387275)) (lf 101167352135830) (lf 123709890928797) (lf 3359063)) (node (lf 1269787) (lf 1876181) (lf 62129454243881) (lf 3375485)) (node (lf 1482921) (lf 5436448785) (lf 132507192107217) (lf 1490979)) (node (lf 15906349229) (lf 53332287348761) (lf 1711436585662906428) (lf 14362001475)))) (node (node (node (node (lf 1597587) (lf 119861129461846) (lf 1597587) (lf 1597587)) (lf 97318524526737) (lf 123709622395033) (lf 3482023)) (node (lf 10134659219) (lf 103366643826858) (lf 1585320401323032608) (lf 3162467)) (node (lf 8043618171440365453450) (lf 13490512009) (lf 1630361895557480490) (lf 128652524994576)) (node (lf 3825541159) (lf 133605361377491) (lf 134156727894226) (lf 16644333688))) (node (node (node (lf 40133852274697) (lf 133055537627226) (lf 40133852274697) (lf 40133852274697)) (lf 102816485367955) (lf 121510733439131) (lf 3211559)) (node (lf 47830433718291) (lf 851282596235411612) (lf 8929278099347788546210) (lf 3539307)) (node (lf 122056126677134) (lf 129207314768011) (lf 68727060930605) (lf 10201374744)) (node (lf 1342096881098178570) (lf 14832836821) (lf 136905641320629) (lf 16912859260))) (node (node (node (lf 13624500363) (lf 16644874360) (lf 13624500363) (lf 13624500363)) (lf 16443154611) (lf 51133398229021) (lf 3293509)) (node (lf 118209782145159) (lf 630851) (lf 131407143526599) (lf 3506547)) (node (lf 352291) (lf 15906513101) (lf 16175194343) (lf 119857237147676)) (node (lf 3288703019) (lf 119311441649815) (lf 136905641238745) (lf 1597626))) (node (node (lf 11745222795) (lf 8120639529) (lf 139103053717661) (lf 3490135)) (node (lf 10537361555) (lf 6912811079) (lf 108807751488355205353373736) (lf 3473789)) (node (lf 1876149) (lf 6510223377) (lf 132506789224625) (lf 548899)) (node (lf 97318524510351) (lf 66526963769429) (lf 139104664395965) (lf 15033172035))))) (node (node (node (node (node (lf 548875) (lf 15435874371) (lf 548875) (lf 548875)) (lf 131403384971407) (lf 119311441764505) (lf 1139544861982818492)) (node (lf 792713258540826760) (lf 136901614297257) (lf 9298167940976811278492) (lf 3473755)) (node (lf 120407060603027) (lf 127007083520135) (lf 136904835915945) (lf 10939924496)) (node (lf 96218610196615) (lf 132506252353737) (lf 1085498367650955440) (lf 14630469667))) (node (node (node (lf 2617434119) (lf 128657222615126) (lf 2617434119) (lf 2617434119)) (lf 132503030833297) (lf 9150593986187843240088) (lf 3326223)) (node (lf 14161207443) (lf 4094074909) (lf 1013431976714764496) (lf 3408231)) (node (lf 121508719730843) (lf 14564270217) (lf 131407411962027) (lf 85772107743256)) (node (lf 11879653543) (lf 8929188018558074372242) (lf 2007157) (lf 1597614))) (node (node (node (lf 1812062219) (lf 128657893703776) (lf 1812062219) (lf 1812062219)) (lf 133603213598867) (lf 999920078253801626) (lf 3162419)) (node (lf 10268893319) (lf 1441184869865881632) (lf 1908965) (lf 3375473)) (node (lf 18143888220177) (lf 1679437) (lf 132507057873069) (lf 133051108442136)) (node (lf 129205167038635) (lf 16443416725) (lf 139104933028021) (lf 14631223386))) (node (node (node (lf 918820095555379338) (lf 136354877866086) (lf 918820095555379338) (lf 918820095555379338)) (lf 16443154581) (lf 123709890977997) (lf 3408207)) (node (lf 84628054252200188107210772) (lf 1679555) (lf 1071984270166999206) (lf 3375481)) (node (lf 1466531) (lf 183623811153990) (lf 1080995317913796782) (lf 128653330300956)) (node (lf 11879686315) (lf 972895731106496662) (lf 136905573990584) (lf 1876154)))) (node (node (node (node (lf 1204359) (lf 16107044931) (lf 1204359) (lf 1204359)) (lf 1071953480082866318) (lf 136903762043081) (lf 3195139)) (node (lf 936845489248256136) (lf 833265998702641304) (lf 1843423) (lf 3375457)) (node (lf 12550627475) (lf 1035937878814244998) (lf 8855486620552901755048) (lf 9664225296)) (node (lf 127004935774343) (lf 1728595) (lf 1666395641519816754) (lf 1876131))) (node (node (node (lf 11208351879) (lf 138552827412566) (lf 11208351879) (lf 11208351879)) (lf 1080961229026295952) (lf 1794139) (lf 3326235)) (node (lf 15944596496403) (lf 103916399665309) (lf 1859683) (lf 3309929)) (node (lf 990895282651873420) (lf 7181393995) (lf 1071986469458493610) (lf 12215058456)) (node (lf 12416589993) (lf 7852433491) (lf 68727329415221) (lf 1425509))) (node (node (node (lf 10403029131) (lf 138553498501216) (lf 10403029131) (lf 10403029131)) (lf 1482805) (lf 53332555817045) (lf 3375425)) (node (lf 118209782161559) (lf 680003) (lf 1612345848116297798) (lf 3482023)) (node (lf 6509830173) (lf 7315529805) (lf 139104396091597) (lf 10940022812)) (node (lf 129204361715851) (lf 1540279456911474758) (lf 9298276040562678857908) (lf 15436529766))) (node (node (node (lf 1140973575) (lf 138554169589866) (lf 1140973575) (lf 1140973575)) (lf 100617327796375) (lf 139103053766861) (lf 3539279)) (node (lf 972878684850667668) (lf 1876169) (lf 1908841) (lf 3506553)) (node (lf 1417379) (lf 1712209) (lf 1657386792527921200) (lf 138548935098396)) (node (lf 11879686285) (lf 53332287348821) (lf 68727329366109) (lf 16241868914)))) (node (node (node (node (lf 1335435) (lf 16644595832) (lf 1335435) (lf 1335435)) (lf 3288670225) (lf 123709622493337) (lf 3326211)) (node (lf 3422740499) (lf 103916399583387) (lf 1843297) (lf 3490145)) (node (lf 14698373275) (lf 14027399367) (lf 1630362445917470794) (lf 123154966773776)) (node (lf 127005875298439) (lf 102158438020455122562727954) (lf 134706483716275) (lf 15704809578))) (node (node (node (lf 13356032135) (lf 126458467762266) (lf 13356032135) (lf 13356032135)) (lf 102816619602099) (lf 1558295504352788506) (lf 3309861)) (node (lf 954862087250813074) (lf 139100906021021) (lf 133606435250403) (lf 3441003)) (node (lf 14966546575) (lf 129207314784459) (lf 68727060930667) (lf 117657945423896)) (node (lf 15637881001) (lf 14832804051) (lf 112434676543674628493180980) (lf 16107552880))) (node (node (node (lf 13624270987) (lf 16108003440) (lf 13624270987) (lf 13624270987)) (lf 12416622771) (lf 68725718605909) (lf 3178821)) (node (lf 12282159239) (lf 1728707) (lf 1612345298024710182) (lf 3391859)) (node (lf 6509830161) (lf 14832738507) (lf 9298226494919463764140) (lf 10469531676)) (node (lf 8633859947400709554314) (lf 119311441748167) (lf 1693419988130267192) (lf 16644489336))) (node (node (node (lf 9731956871) (lf 136355683172466) (lf 9731956871) (lf 9731956871)) (lf 101167352037526) (lf 139103322218701) (lf 3408215)) (node (lf 50029725442067) (lf 1026937276964864194) (lf 66527500755017) (lf 3391869)) (node (lf 1876137) (lf 6510223433) (lf 132507192074449) (lf 1491107)) (node (lf 15906218125) (lf 66526426882121) (lf 1711436585126035516) (lf 14362894422)))) (node (node (node (node (lf 873787397950750854) (lf 123159664394326) (lf 873787397950750854) (lf 873787397950750854)) (lf 132503030849709) (lf 136904298930329) (lf 3547567)) (node (lf 10403094675) (lf 103366643826842) (lf 1585320401054597152) (lf 3195235)) (node (lf 1286173) (lf 14564335817) (lf 131407546245347) (lf 131951059927056)) (node (lf 7046766631) (lf 133605092909203) (lf 134156727894194) (lf 16912769148))) (node (node (node (lf 900812294115631238) (lf 136354072559706) (lf 900812294115631238) (lf 900812294115631238)) (lf 133603213615283) (lf 122610245066907) (lf 3309863)) (node (lf 47830433718279) (lf 1135011022027194524) (lf 827491) (lf 3178861)) (node (lf 14899429526) (lf 1053962173263995074) (lf 110016382146554406048989228) (lf 15369175064)) (node (lf 102816082665643) (lf 16443449557) (lf 139104664576213) (lf 1523894))) (node (node (node (lf 7453250302387237781643) (lf 16913309820) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 12685090997) (lf 68725718605853) (lf 3342661)) (node (lf 7896026202252887867526) (lf 696387) (lf 131407143526567) (lf 3539315)) (node (lf 417827) (lf 14027432077) (lf 16175194287) (lf 123155772080156)) (node (lf 7315234859) (lf 122609976631495) (lf 136905641238713) (lf 14362820694))) (node (node (lf 11745222791) (lf 8120639513) (lf 139103053652125) (lf 3539287)) (node (lf 10537361547) (lf 6912925767) (lf 136905372803303) (lf 3383707)) (node (lf 1026919682631073954) (lf 7583965201) (lf 1085498367919587536) (lf 1597475)) (node (lf 97318524477583) (lf 66526963769417) (lf 139104597410012) (lf 15033983072))))) (node (node (node (node (node (lf 548883) (lf 15436636262) (lf 548883) (lf 548883)) (lf 131403384938639) (lf 123709622509769) (lf 1958111)) (node (lf 936828446616682632) (lf 136901614297241) (lf 9298154428528259072156) (lf 3490139)) (node (lf 102814874558603) (lf 127008023044231) (lf 136905372803273) (lf 11678122000)) (node (lf 127005338443943) (lf 123709085524113) (lf 1085497268139327664) (lf 14631067738))) (node (node (node (lf 9597689991) (lf 131955757547606) (lf 9597689991) (lf 9597689991)) (lf 132503030800529) (lf 9150562459341049888920) (lf 3211543)) (node (lf 12013756563) (lf 4094009373) (lf 123709958095064) (lf 3424615)) (node (lf 846763051944411276) (lf 15638012041) (lf 129207851638955) (lf 10200834072)) (node (lf 12416524455) (lf 8929206032956583854226) (lf 68727597867123) (lf 14362722390))) (node (node (node (lf 2885804043) (lf 131956428636256) (lf 2885804043) (lf 2885804043)) (lf 6863008549520194945170) (lf 990912328639266970) (lf 3195187)) (node (lf 12282175639) (lf 1597507) (lf 1941733) (lf 3408241)) (node (lf 2214830105) (lf 5436448843) (lf 139104127639757) (lf 136349643374616)) (node (lf 129204227498123) (lf 1761367) (lf 9298276040563618513076) (lf 15033876576))) (node (node (node (lf 918828891648401546) (lf 131957099724906) (lf 918828891648401546) (lf 918828891648401546)) (lf 101717107957927) (lf 139103322218715) (lf 3440975)) (node (lf 84628054252200188107210760) (lf 1745091) (lf 1044962122311188646) (lf 3408249)) (node (lf 1859747) (lf 183623811153934) (lf 1974385) (lf 131951865233436)) (node (lf 12684992683) (lf 999917878962077846) (lf 1121530463204868280) (lf 15436562534)))) (node (node (node (node (lf 1335431) (lf 16107724912) (lf 1335431) (lf 1335431)) (lf 1071953480082833550) (lf 119311441666201) (lf 3227907)) (node (lf 936845489248239752) (lf 1116994424494424216) (lf 14967070935) (lf 3408225)) (node (lf 14698111123) (lf 1646665) (lf 9150634525732254580904) (lf 13087408144)) (node (lf 100617059360903) (lf 50033618231379) (lf 1666395641519685682) (lf 15435874339))) (node (node (node (lf 13355835527) (lf 123159932829786) (lf 13355835527) (lf 13355835527)) (lf 1080961228892078224) (lf 1558296054712647754) (lf 3522845)) (node (lf 29139004497941) (lf 139100906021045) (lf 63229100089443) (lf 3342697)) (node (lf 8117414155484147122316) (lf 6107521035) (lf 1062978719843958954) (lf 12483493912)) (node (lf 11879653513) (lf 7852433429) (lf 68727597867093) (lf 1876142))) (node (node (node (lf 11476770955) (lf 15436914790) (lf 11476770955) (lf 11476770955)) (lf 7852171315) (lf 53332555817037) (lf 3506497)) (node (lf 12282159251) (lf 811075) (lf 1612345848116297766) (lf 3506545)) (node (lf 2214797329) (lf 7315496973) (lf 139104396091565) (lf 11678220316)) (node (lf 129205167022219) (lf 1540279456911474710) (lf 2039929) (lf 15704965226))) (node (node (node (lf 1215980696489771014) (lf 133057014022256) (lf 1215980696489771014) (lf 1215980696489771014)) (lf 828762948696850582) (lf 139103053766813) (lf 3342675)) (node (lf 7969822186296669536392) (lf 1745101) (lf 66528037642343) (lf 3187075)) (node (lf 1482915) (lf 6510223437) (lf 1657386792527724592) (lf 1425443)) (node (lf 15906250925) (lf 53332287348809) (lf 1711436585663037532) (lf 16644522104)))) (node (node (node (node (lf 1597579) (lf 16912449603) (lf 1597579) (lf 1597579)) (lf 7583703081) (lf 136903762026649) (lf 3350935)) (node (lf 5570224147) (lf 102816351084699) (lf 1585320401323098192) (lf 3514795)) (node (lf 120409073868947) (lf 14564270279) (lf 1630362445917470762) (lf 15369109520)) (node (lf 6715398561535624495238) (lf 133605092925651) (lf 134706483585203) (lf 16107462768))) (node (node (node (lf 7305658333200028598407) (lf 128657491050586) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 100617462112403) (lf 122610379350227) (lf 3326245)) (node (lf 954862087519248530) (lf 139100905971869) (lf 8634112179769926238370) (lf 3457387)) (node (lf 14966513807) (lf 120410282221707) (lf 59930564993069) (lf 119856968712216)) (node (lf 15637749897) (lf 16443416787) (lf 139104933028083) (lf 16241770610))) (node (node (node (lf 11476885643) (lf 16241279077) (lf 11476885643) (lf 11476885643)) (lf 12685058227) (lf 51133398294557) (lf 3195205)) (node (lf 14429642887) (lf 1859779) (lf 128108608643271) (lf 3424627)) (node (lf 1335331) (lf 15906480331) (lf 9298240007367613317292) (lf 13087506460)) (node (lf 8633913990596238000266) (lf 119311441748119) (lf 1693419988130136120) (lf 16912924796))) (node (node (node (lf 96216999387271) (lf 138554706460786) (lf 96216999387271) (lf 96216999387271)) (lf 100617260679318) (lf 123709890863261) (lf 3424599)) (node (lf 50029725442059) (lf 1630279) (lf 66527500754985) (lf 3416479)) (node (lf 1482925) (lf 7583965257) (lf 132507057856721) (lf 1523747)) (node (lf 8707709976289488486540) (lf 48934106505241) (lf 139104664527069) (lf 14630469699)))) (node (node (node (node (lf 1105927) (lf 14362124374) (lf 1105927) (lf 1105927)) (lf 97318524493969) (lf 136903761928345) (lf 3383707)) (node (lf 12013707411) (lf 103366643761306) (lf 123710025212113) (lf 3309923)) (node (lf 33537319477275) (lf 15638077641) (lf 131407546245323) (lf 133050571571216)) (node (lf 3825606697) (lf 133605361344659) (lf 134156727763122) (lf 1491118))) (node (node (node (lf 900812294652502150) (lf 138553095848026) (lf 900812294652502150) (lf 900812294652502150)) (lf 102816619585683) (lf 999920078253867210) (lf 3326247)) (node (lf 1252013892092182534) (lf 499769) (lf 860261) (lf 3244397)) (node (lf 14899429518) (lf 981896882577490058) (lf 110016824868412175078228012) (lf 126454038577176)) (node (lf 96218878664843) (lf 14564368533) (lf 139104664576181) (lf 1491011))) (node (node (node (lf 24740957888523) (lf 128658296356966) (lf 24740957888523) (lf 24740957888523)) (lf 16443187381) (lf 68725987057749) (lf 3342667)) (node (lf 1253401) (lf 696397) (lf 127008828350631) (lf 3178869)) (node (lf 811043) (lf 15906611405) (lf 16040943847) (lf 10469810204)) (node (lf 7315267629) (lf 122609976533143) (lf 136905641107641) (lf 14631256154))) (node (node (lf 783705509597364358) (lf 101717107974297) (lf 9298167940976811344076) (lf 3359067)) (node (lf 12550643867) (lf 5839052807) (lf 132506789404873) (lf 83572547584016)) (node (lf 1368103) (lf 62128917192721) (lf 1085498367919587504) (lf 1335363)) (node (lf 131403519221927) (lf 66526963769369) (lf 139104597409980) (lf 827459))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 15704342595) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 792729753094504590) (lf 136904298930391) (lf 1949918)) (node (lf 7674638247921714299016) (lf 136901614280857) (lf 15101321435) (lf 3539291)) (node (lf 120407060603019) (lf 1035945575462789314) (lf 136905372803241) (lf 12214992912)) (node (lf 100616656707719) (lf 1008921229187940496) (lf 1990771) (lf 15033720928))) (node (node (node (lf 11208302727) (lf 133055269191766) (lf 11208302727) (lf 11208302727)) (lf 797232803100295312) (lf 9150593986187843141784) (lf 3522841)) (node (lf 14161240211) (lf 8389107757) (lf 123709958095056) (lf 3457383)) (node (lf 990878240020267148) (lf 1663051) (lf 1071986469458690250) (lf 10939990040)) (node (lf 11342766217) (lf 8929206034056095482002) (lf 66528306159701) (lf 14631157850))) (node (node (node (lf 5033287691) (lf 133055940280416) (lf 5033287691) (lf 5033287691)) (lf 8929043885775664726162) (lf 999919527894007962) (lf 3277107)) (node (lf 14429659287) (lf 581699) (lf 2007269) (lf 3441009)) (node (lf 53328528777241) (lf 6241755211) (lf 139104127639725) (lf 138548666662936)) (node (lf 102816082649227) (lf 48934106587159) (lf 9150688575524852891828) (lf 1491045))) (node (node (node (lf 918828892453707914) (lf 133056611369066) (lf 918828892453707914) (lf 918828892453707914)) (lf 101717107957911) (lf 123709890977949) (lf 3457359)) (node (lf 828746454143238280) (lf 1679561) (lf 1071984270166769830) (lf 3424633)) (node (lf 10773348927599370633250) (lf 183623811121166) (lf 62129722695761) (lf 133051376877596)) (node (lf 15906218155) (lf 999917328870719638) (lf 136904768684216) (lf 15704997994)))) (node (node (node (node (lf 1597575) (lf 16241942642) (lf 1597575) (lf 1597575)) (lf 1071952929991475342) (lf 136903762043033) (lf 3260675)) (node (lf 1204243) (lf 103916399648939) (lf 1827035) (lf 3440993)) (node (lf 12550627467) (lf 7047094345) (lf 9150666052578913616040) (lf 117657408552976)) (node (lf 127005875364007) (lf 63228026216531) (lf 1666395090623021106) (lf 15436374118))) (node (node (node (lf 11208417415) (lf 14630559834) (lf 11208417415) (lf 11208417415)) (lf 1466419) (lf 1558296054712647706) (lf 3178789)) (node (lf 46731190542357) (lf 103916399599773) (lf 106994141352965631956762658) (lf 3359083)) (node (lf 10403111055) (lf 7181262859) (lf 1071985919098699946) (lf 10201096216)) (node (lf 15637815465) (lf 102762974726248130400632852) (lf 68727597867061) (lf 15436464230))) (node (node (node (lf 10403045515) (lf 15704342629) (lf 10403045515) (lf 10403045515)) (lf 7852204085) (lf 68725987057755) (lf 3522881)) (node (lf 14429642899) (lf 1630403) (lf 13208337187768711561254) (lf 3539313)) (node (lf 53328528744465) (lf 100344827939109294114947084) (lf 139104127393965) (lf 12215091228)) (node (lf 6862972516324592599178) (lf 1540279456911376406) (lf 66528306077785) (lf 16107618416))) (node (node (node (lf 9731956875) (lf 136355548954736) (lf 9731956875) (lf 9731956875)) (lf 101167352135846) (lf 139103322218709) (lf 3424597)) (node (lf 972878684850667656) (lf 1876173) (lf 62129454243913) (lf 3219847)) (node (lf 1417385) (lf 7583965261) (lf 1657386792259289136) (lf 1425571)) (node (lf 12684992653) (lf 66526963769431) (lf 1711436585663037500) (lf 16912957564)))) (node (node (node (node (lf 1335443) (lf 16913031292) (lf 1335443) (lf 1335443)) (lf 7583703057) (lf 136904298930377) (lf 3449251)) (node (lf 5570256915) (lf 846779546229620890) (lf 1585320401323098144) (lf 3539297)) (node (lf 120409073868939) (lf 15638012103) (lf 1630362445917274154) (lf 126453501706256)) (node (lf 8486285992611741450374) (lf 133605361361107) (lf 133605898215603) (lf 16241680498))) (node (node (node (lf 13745036271623) (lf 131956025983066) (lf 13745036271623) (lf 13745036271623)) (lf 133602945179827) (lf 122610379350219) (lf 3162407)) (node (lf 1237015) (lf 139100905906333) (lf 8929260084949279064226) (lf 3506539)) (node (lf 10335993998) (lf 129206375243915) (lf 68727060930637) (lf 123155503644696)) (node (lf 1400875) (lf 14295916693) (lf 136905641320661) (lf 16644423800))) (node (node (node (lf 13624369291) (lf 16242221170) (lf 13624369291) (lf 13624369291)) (lf 12148170901) (lf 68725718605901) (lf 3227973)) (node (lf 14429905047) (lf 598083) (lf 131407277777095) (lf 3473779)) (node (lf 319523) (lf 14832771277) (lf 16175194347) (lf 117658213859356)) (node (lf 1417261) (lf 122610110881991) (lf 1693419987324829752) (lf 1523779))) (node (node (node (lf 11745239183) (lf 138555109113976) (lf 11745239183) (lf 11745239183)) (lf 1515577) (lf 139103322218653) (lf 3473751)) (node (lf 1270030489893355530) (lf 5839069255) (lf 66528037642281) (lf 3441021)) (node (lf 1876141) (lf 7584096337) (lf 132507057660081) (lf 1523875)) (node (lf 97318524510375) (lf 66526426882073) (lf 139104664527037) (lf 14631329882)))) (node (node (node (node (lf 1543626759) (lf 15369683030) (lf 1543626759) (lf 1543626759)) (lf 132503030849705) (lf 9150593986187843240136) (lf 3211535)) (node (lf 10403111059) (lf 102816283967642) (lf 123709890961617) (lf 3342691)) (node (lf 85837127663781805736280084) (lf 14027399305) (lf 130307900334251) (lf 136349106503696)) (node (lf 7046897705) (lf 8929206034056162730178) (lf 1099011914909499570) (lf 1523886))) (node (node (node (lf 900812294652559497) (lf 15369764960) (lf 900812294652559497) (lf 900812294652559497)) (lf 133603213631667) (lf 8191345281055680184474) (lf 3162411)) (node (lf 10268893331) (lf 466993) (lf 958565) (lf 3309933)) (node (lf 14899396750) (lf 1053954476615417994) (lf 139104396091627) (lf 128653061865496)) (node (lf 129204361732267) (lf 16443482325) (lf 134706483601589) (lf 1597622))) (node (node (node (lf 95117487743115) (lf 131956831289446) (lf 95117487743115) (lf 95117487743115)) (lf 12685058197) (lf 68725987057693) (lf 3440973)) (node (lf 48929945346069) (lf 11953940565911115726914) (lf 131407143297191) (lf 3309941)) (node (lf 1368227) (lf 14832738445) (lf 16040943791) (lf 15369207836)) (node (lf 7315365933) (lf 999917878962176198) (lf 136905574121688) (lf 15033909344))) (node (node (lf 1187857) (lf 136901614297269) (lf 8265136760400524181660) (lf 3391835)) (node (lf 14698127515) (lf 127008023060679) (lf 132506789404841) (lf 85771570872336)) (node (lf 1324080283297005574) (lf 132506252353741) (lf 8892402629997261095088) (lf 1597603)) (node (lf 96218744414351) (lf 123709622509781) (lf 139104597278908) (lf 1597541))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd8a43cc2170e09 0xb34265487b86ee 0xc6c179487d858e 0x220643c856e90ff) (w 0x193a441c6fb0d41 0x1ba4373461b8c36 0x1b9c37486c68c9f 0x1ea40e487de910b)) (q (w 0x222620682f2910f 0x1b9c445c6e90d1d 0x1754447c49b111b 0x224e27685d09123) (w 0x1b8a44ac6fb0dc5 0x224c26588979106 0x1864353489989da 0x9c244ec4d31137))) (q (q (w 0x143a44fc275034a 0xd4443f48a18352 0x229637d86c29147 0x14f432b86e10d79) (w 0x724107465785be 0x229e11f82708d7b 0x22a616882d50a4d 0x6a440c4ed1101)) (q (w 0x190a455c1630486 0x35c0a046438dda 0x22be12e85ca915b 0x14aa458c8a50d41) (w 0x94c12248b380a6 0x7940f385fc916b 0x22e6245813e916f 0x138a45dc53f0af5)))) (q (q (q (w 0x106c2f348bd831e 0x230620c84a8917f 0x230e37986f50d19 0x1e94462c0c70275) (w 0x1fcc3c0801a918f 0x231624888c49193 0x1dcc465c0790035 0x1ee2466c79d0f7e)) (q (w 0x232e3cd88171196 0x1a4a467c61d0de1 0x1b2c33348d18d2a 0x23561c184a891a7) (w 0x6a334c6950cd1 0x19f2083c103020e 0x236634588d78df6 0x1f643bb81070fb9))) (q (q (w 0x1fdc3c2801a820f 0x42408081050f0b 0x235c3784107820e 0x1e6c40b801a91b7) (w 0x1e1c3fd801a8f37 0x1f643bb801a8f0f 0x3e446ec0fb0eef 0xb7c30a865a91bf)) (q (w 0x11bc17948e18c6a 0x100c44448e388e6 0x22260c782088807 0x131426382b90bf9) (w 0x6a472c17702f2 0x44400d478b8f16 0xb4c21e48e7821a 0x131c2fd48e985a2))))) (q (q (q (q (w 0x1ba433a48eb898a 0x23be37d867091db 0x1dcc00d48f18dc6 0x23b433248f38f7e) (w 0x9d247bc3cf11eb 0x11ac17948f9831e 0x1f041f787d291f7 0x23bc34548fd8f8a)) (q (w 0x240637a86f291ff 0x5ea481c1a902f5 0x17f23c0c81f0f02 0x181a40fc4c5098e) (w 0x185431a49058916 0x13c107461582ce 0x294132801b0c6b 0x241e0dd829d0532))) (q (q (w 0x4ea484c0790279 0x178a485c10b017e 0x1224303490d8b6a 0x131c2dc8902921f) (w 0x240e0af85e30bce 0x1304488c4c70b35 0x2456028829e9227 0x1efc3b9890b0035)) (q (w 0x44c0a047738f76 0x1ea40e38786922f 0x57c0b182749233 0x43c08587849237) (w 0x1e40a0491d8226 0xf9a490c10f123f 0x23ca491c2cf05a6 0x14aa492c10f0216)))) (q (q (q (w 0x29400d49278392 0x4fc09d8271009e 0x166a494c48901ae 0x233c330492b8b6a) (w 0x24b62598528919f 0x1a2c497c6fb0cc1 0x19fa499c3671263 0x24d6339867f8dea)) (q (w 0x16d42ef4937885e 0x24ee44d86769273 0x139a49ec6e90cc9 0x83a49fc18f0ac2) (w 0xaa43dc4941831e 0xb5427449438e9a 0x13b42684945859e 0x71c31a829c928f))) (q (q (w 0x1e8c00d46358c0a 0x246c00d49498ede 0x210a4a5c9231237 0x95c05a494d895a) (w 0x13042638598929f 0x254e0e3820a92a3 0x14320cbc15f032d 0x25562c0857d063a)) (q (w 0x255e26184c70bc1 0x3044acc23d04e1 0xc6c190858292b7 0x186630c86c892bb) (w 0x257e3d283ef0f6d 0x1d6c425845b1059 0x7940f8852a9097 0x1abe37d86ae92c3)))))) (q (q (q (q (q (w 0x1b4236ac6e90da9 0x14c42be49638df6 0x15f41ac855292cb 0x259e0b981b30b06) (w 0x175a4b4c6af0de1 0x185c37b496b8dc6 0x6a30bc6e70be2 0x154a4b6c0d5019e)) (q (w 0x96c14d4553898a 0x1bb4304496f84a6 0x25c62d385d48c13 0x1a8a4b9c6f50da5) (w 0x134c369c6d30dea 0xef405a49758b1e 0x25e6191803a92ef 0x25ee06980cd0035))) (q (q (w 0x7524bec9010d89 0x44c220497f83c6 0x260e05b81409303 0x12de0b284c1096d) (w 0x261602a80570a5d 0x261e02880530a5d 0x175a4c4c88d0bad 0x14fc294498b89da)) (q (w 0x22964528660931b 0x17ea4c7c5a30bf5 0x14409e49918a7e 0x11a623488fa9327) (w 0xeec2e348fb887a 0x11242d185fe932b 0x266636586b4932f 0x266e0f281e90415)))) (q (q (q (w 0x171a4cec1a30415 0x267e30085fb04c2 0xe8a358c6f50d61 0x15dc2a849a1876a) (w 0x268e298857a8aef 0x111a4d2c3bf0c01 0x17524d3c2d105a6 0x4343bb49a98b46)) (q (w 0x26b643c87b29357 0x1b0a4d7c5330be5 0xe6422349b191de 0x26d6299856c9367) (w 0xbca4dbc6e90d49 0xcc1f349b988c6 0xee417949bb805e 0x225644a8660937b))) (q (q (w 0x14324dfc3530881 0x14362bd8581035e 0x27061ff840505e5 0xa324e1c41705e5) (w 0x1b442c449c582de 0x9742e446d18c3a 0x26e24e3c5df0bce 0x1bd433949b988c2)) (q (w 0x272e053813a9393 0x8a24e6c3f70ba9 0x142a114c22b02de 0x8ae2ef85e30366) (w 0x273e2b788b109a1 0x83a4e8c1af0bcd 0x6940cb49d38396 0x275e13a89d584e2))))) (q (q (q (q (w 0x1c9e39887270035 0x17ca4ecc6c70add 0x194a30ec61d0de2 0x182616f80070c12) (w 0x2bc0558039006e 0xde0a180e301ca 0xe62b0855f0969 0x50e2fc82610b95)) (q (w 0x12924edc1ab02f5 0x5a400d49dd8766 0x277e1c182f282d3 0x27862ef84c7138d) (w 0x9d24f1c06f0279 0xd5c25249e5847e 0xbb421289e78952 0x15442fd49e985ce))) (q (q (w 0x12924f5c2f30776 0xa7a451c4a71146 0x23840b349ed847e 0x27be1dd85fa91c3) (w 0x15c61bf857105e6 0xaea4f8c5b50bf5 0x12d24f9c5f904c2 0xc5418444b58982)) (q (w 0x1204176848293eb 0x120e1be849a8903 0x16624fbc6950d99 0xac4a449f9877e) (w 0x4ec09f80a5009e 0x122c48549fb8c0a 0x177c0d985e293fb 0x28062ff87b893ff)))) (q (q (q (w 0x6a496c55d1259 0x111a501c0d101b2 0x8fc2d049bf937e 0x137626e84b6940b) (w 0x182211ac23504e1 0x139a503c329065a 0xf82504c31d0626 0x15c19f4a0b880e)) (q (w 0x5ea506c441087a 0x27fc2fd825b03e2 0x16542e34a0f8bc6 0x44c14d4a1184b2) (w 0x10b430e867c9427 0x1f0c1c787c08c3b 0x125250ac48f0922 0x14cc2894a179262))) (q (q (w 0x286e27d85829433 0x28761e788ff0935 0x179c4e385b913b5 0x181445149db8bbe) (w 0xe441c686089147 0x106420982f28c13 0x270e20889c28833 0x1a0a4efc37f13bd)) (q (w 0x146421686b50d96 0xa6250fc32b0d6b 0x175a510c25904c2 0x223e27683fd111e) (w 0x125a4cec99d041d 0x28962178a2391b2 0x15aa4fbc9f70d25 0x8fc2cd4215842a))))))) (q (q (q (q (q (q (w 0x85627b82148ad7 0x155227bc3770931 0x68c14e85830bee 0x18140ca824502de) (w 0x151c2e54a2784b2 0x9940bd85e71453 0x168412c8a270312 0xc4c1d084e30b32)) (q (w 0xc244fa82e9062e 0x289e25986050a52 0x5ec515c5430a1d 0x28aa516c5bf0b6e) (w 0x8dc132817b0bc6 0x28b42cc859b0762 0xe82515c1a905e6 0x5ea516c7a30922))) (q (q (w 0x16642d082591452 0x28ac1748501145a 0x138427481a9032a 0x18143d187ad0ede) (w 0x12445134a298966 0xce419b80571452 0x1eb43b7852f0a52 0x4425986050f46)) (q (w 0x289e0378136866f 0x126c514c93106c5 0x28b629f87b89457 0x94c517c54302f5) (w 0x28c62f189ff0456 0x125a516ca2d0f65 0x1d32445c6751116 0x1ea2519c0fb0296)))) (q (q (q (w 0x7344f64a358916 0x28e627f84e2946f 0x5ec2aa8a3b8312 0x16640e285bf0b76) (w 0x1eb43b784b3066e 0x125a0e2c60505da 0x28dc3cf4a3d87fa 0x123c3d34a3f8f3a)) (q (w 0x290e1bc87049483 0x132a522c1a3032d 0x1e7a523c69d0962 0x29262db859d047e) (w 0x10c401184f3140d 0x19f426984cb079e 0x1a5437d86a90ce2 0x2894349868b0722))) (q (q (w 0x1e9c3a68451092e 0x1e844af848f01f6 0xbec07887ab0eda 0x18ea525c7b70f4a) (w 0x66c0bf86110d12 0x293626984cb000e 0x12ac1d48a4b1469 0x1ebc30280550a5e)) (q (w 0x28cc51a41c5838a 0x124451f8a49038a 0x4b43a641c58f3a 0x71402b8a3e9467) (w 0x22ac0f381ce838b 0x28fe30285a10a5e 0xf8e501830b07c5 0xdac1378a450b05))))) (q (q (q (q (w 0x125413b87b309d6 0x1a342ea88930ba2 0x17b437986f50dca 0x29043d78605089e) (w 0xf8c51a87b712be 0xeec2db85bb0f72 0x1e74120859d0b46 0x6c2988a3f0966)) (q (w 0xf8e3b787a3038a 0xf8c3d1848f0679 0x1d320e2c1c505da 0x113c22887b90566) (w 0x11242278a0107c7 0x16fc4b0817a9403 0x147c2ce81870532 0x280e502823f13ca))) (q (q (w 0x1ca232dc65b05bd 0x9dc070c0e101d6 0x19cc2ea8497079e 0x1bcc37a86e50d1a) (w 0xf0c3dc844f0bda 0x28fe2d183bb0b76 0x126c22783771459 0x280c3cf4a2d892e)) (q (w 0x1e8c3d6876f12f6 0x280e3ce80090c0a 0x2dc37989c9079d 0x1ee42278a3f0bda) (w 0x7124e4c5a30b76 0x1e8c19e4a039406 0x24501848f05da 0x62c51c41c5838a)))) (q (q (q (w 0x138a0c5c17b0aaa 0x28bc1154a038066 0x28e611d8a2f93fe 0x175a51fc8b50bc5) (w 0x1ecc27684cb112e 0x15d42ef4a458f5e 0x292628d86068aeb 0x293e1dd8a4b8b32)) (q (w 0x16dc5254a5187be 0x22c42654a53838a 0x13b41bb88b18ad2 0x19e634a867894ab) (w 0x14c417d89c91495 0x29660e688aa94af 0x1edc3d2895f14ad 0x29761df84a494b7))) (q (q (w 0x7145258a5f8776 0x29445298a5b0f52 0x1ebc3d387a30616 0x440e74a51838a) (w 0xc2c1ef4a53848a 0x1dbc3d188e694b7 0x239e0e28a51088e 0x29462db8a570f6d)) (q (w 0x71428ec51d0c0d 0x22142b448e791ce 0x1ebc3d984ed1126 0x2986029813c94af) (w 0x298e1ef803107c1 0x297c3d44a4f949e 0x292c3d781c514a2 0x7144738a4f0f4a)))))) (q (q (q (q (q (w 0x28e451f4a518f4e 0x28e62db87ad0ede 0x28e451fc2850bc5 0xfc42db87290b3a) (w 0x293c3d2800b12be 0x239e1f481c511ce 0x71452583e914b9 0x239e52888e70f52)) (q (w 0x71421e83bf1495 0xddc52b48e791ce 0x14744734a398f66 0x27dc24a451d838a) (w 0x292e1bb88e78ad2 0x1e7a527c295039d 0x295e1508a518532 0x129252ec36b094d))) (q (q (w 0x7143034a6587d2 0x179a0e2c51d0aba 0x15a424a84eb07d2 0x298c52d451d86ee) (w 0xddc24a83e914b7 0x2243824a678f46 0x20603480810422 0xddc1b384990ada)) (q (w 0x1b1453387a505f6 0x1bcc37a868d0cc6 0x1ee42cc85a30bda 0x35c1f34a678f5e) (w 0xcc018827294d3 0x29b614185e694d7 0xd642988a4914cd 0x113c2a087b306c2)))) (q (q (q (w 0x71417985450f72 0x257a524c7ad0f46 0x1edc27688e70922 0x1a34362851c94cf) (w 0x17b414186f30dea 0x1ee42cc85a30b96 0x14763d6876f02f6 0x17841f484eb11cd)) (q (w 0x299c537c22b0506 0x5ec28e859306ee 0x14c43b7879d046e 0x15043d787b30a92) (w 0xbcc2a287b9089e 0x29243d687a3038a 0x6c404688788a3b 0x1edc2dc85e702f6))) (q (q (w 0xfa427584ed0422 0xddc24a85690ada 0x1bcc37a868d0d8a 0x14742ce85a30bda) (w 0xd64298876f089e 0x1ebc3d983610a92 0xbcc2a287b90a82 0x14763d687a3038a)) (q (w 0x1282362c4070455 0x129c3d44a49880e 0xbcc1ae83590a3a 0x299e0e287ad0f46) (w 0x9c4538c02f032d 0x5c45384a7384de 0x299a538c26f04e2 0x147628e87a90916))))) (q (q (q (q (w 0x22c2527c055149d 0x123c21e4a6789d6 0xd741aa851d0f4e 0x1eb43d181c505e6) (w 0x113c4af8a4a8a3b 0x62452c8a5294eb 0x140c27084e30066 0x14bc12c817b0b96)) (q (w 0x12cc2ae85990b42 0xd542a285490a3a 0x1eb43b781c505e6 0x29bc0bd41c58f46) (w 0x125228ec595046e 0x9bc481868d07d2 0x5ec37982830dea 0x166c2d185b90bda))) (q (q (w 0x1dbc28d83770a3a 0x1ecc0e285310f5a 0x147646c84988a37 0x113c3ce851b0c0d) (w 0x146e2a285490f72 0xec4481c3b50455 0x1e8c3d6851b05e6 0x3c4463451b838a)) (q (w 0x1b2c3948683085e 0x239c1e286c907fa 0x1edc1bb8a750ad2 0x14c42a287b9089e) (w 0x1edc27681c50716 0x1ebc3d987a90a36 0x15a44d883ca918f 0x257c529c37705f6)))) (q (q (q (w 0x231c17983950f4a 0x1ecc28d87b709da 0xe2c29887a30f5a 0x146e3d487af038a) (w 0x178c517827f0f39 0x1d32463c7ad0ede 0xa84078811d0252 0x1a0451685f3085e)) (q (w 0x1bec374868b0de2 0xbec1e586710cea 0x1e94463811d92be 0xedc1d883b50766) (w 0x1ee4179844f072a 0x1eb428d853f0a82 0x7141c585310f46 0x294a28dc7a90f5e))) (q (q (w 0x231e3db895f09da 0xd9a516c2fb0795 0x199424d856d0102 0x1bec374868b0d86) (w 0xddc1e586710cea 0x179c2588a668103 0x5ec34482890d3a 0x1ca416f85b90cb2)) (q (w 0xfb41f883eb0456 0xbec04083e90ceb 0x1dbc3b687a106ee 0x14442c387ad0f56) (w 0x1ebc0e2838b0a62 0x15041a185490f66 0xe5c179835906c2 0xe643d287ad0f46)))))))) (q (q (q (q (q (q (q (w 0x1ea40e2851b0f4e 0xbcc2a087b3118e 0x1e9c1cc83970f4a 0x1e8c3d687a90a36) (w 0x1ebc0e2838b0a62 0xd741ac84a08a37 0x129a529c2f30d3b 0x29be1ae8a6786b2)) (q (w 0x240e17989c31205 0x1e8c0e2851b14de 0x15d42504a758f5a 0xbcc4e183b50766) (w 0x1e8c3d68a750a82 0x194a2bac51b038a 0x194e16f86990dda 0x1282537ca6f0a35))) (q (q (w 0x1e8c17983b10766 0x71428d8a6f0f5a 0x12c41f986528a37 0xd8c45883cb0652) (w 0x1bec33b866105f6 0x15a436486c30d96 0x1e9c3d2851b06d6 0xbcc1d48397072a)) (q (w 0x1e843d984ed14de 0x1e8c3d687ab0eda 0xe2c29885110b0e 0x1ebc2ba87b7038a) (w 0x146e2ab860687e7 0x15d624883f387e6 0x2041f4867512bd 0x15241b0837705f6)))) (q (q (q (w 0x1db43d0834306b2 0x161c3d687ab0ede 0x7141c585310a22 0x15d43d287b30f5e) (w 0x196434486de8ca7 0x231a33ac2df0b66 0xbcc1d883b50456 0x1eb42ba87a50ca6)) (q (w 0x7141c585310f46 0x132a2bac7b30f5e 0x6ac139465389da 0xfcc2ba8a348d93) (w 0x166c28f8a508aeb 0x178c5178a3104b6 0xbcc1da83b10ede 0x1eb43d185750a82))) (q (q (w 0x23b41e648b1838a 0x22c408e48c78d1e 0xedc1c58531089e 0x1ee41cb87a70766) (w 0xbcc1ca87a50a7e 0x1eb43d185750a82 0xfcc51a87af038a 0xede0518270823b)) (q (w 0x140c27181a50bcd 0xbcc2a4817a87e7 0x178c2bac3b50b72 0x22c62ae84b307e6) (w 0x14ba517c25302f5 0x13ac5254a31839e 0x138a525c3db09c2 0x283c2ff4a518312))))) (q (q (q (q (w 0x16d417983b10766 0x2343824a0f8a8a 0x1bd4346849506fa 0x23622785ed0de6) (w 0x1a2c537c3770929 0xc9c216867d0df6 0xbb42aa81e70a5e 0x14bc52784428cfb)) (q (w 0xbcc1aa835d0a92 0x293e2ae84b3072e 0x47453ac55d0c0d 0x12cc1f9857494ef) (w 0x7141f4811d0aba 0x29e63b787ad0f46 0x138c0d381a30119 0xbcc281835906c2))) (q (q (w 0x14c42d183b50aea 0x1ee408e855d0966 0x1eb43d181c5141e 0x19f41d0408d8ede) (w 0x2342cd80a91496 0x1574259838b0a62 0x10ac53b87b3023a 0x71450787b9089e)) (q (w 0x2363b787ad0f46 0x22d414e80fd1285 0x1e941f88729050a 0xbcc19383950c3a) (w 0x79c2a481f10a5e 0x166c12980a902f6 0xfa453c83f31162 0xe2c298844f011a)))) (q (q (q (w 0x1ee408e855d0966 0x1eb43d181c5141e 0x140c2ba408d8ede 0x2a4184859b09c2) (w 0x19f62ae84b30016 0x14bc19e8009066d 0xe84176855503ce 0x2343d484890cfa)) (q (w 0x4742ae84b30856 0x1eb43d181c5141e 0x28ca046ca770ede 0x117c2cd825704aa) (w 0x140c473857502f6 0x20417a84e109d6 0x1574259838b0a62 0x71450787b9023a))) (q (q (w 0xddc3b787ad0f46 0x1ca4143817a8103 0xfa41f883f31162 0xd642a483610102) (w 0x121c3d282f30f52 0x10ec1cc8397086a 0x1dbc53b808d0f4e 0x12cc0e287a30f5a)) (q (w 0x2063d9811d0aba 0x138427180330611 0x138445084e8811b 0xddc2758568866f) (w 0x19c437d86c3011a 0xf6c3d2895f0796 0xe2c29887a314ee 0xcdc17a87b3038a)))))) (q (q (q (q (q (w 0x474259855d0102 0xf4c529443b8f5a 0x1e8c3d683db072a 0x98414d43d3838a) (w 0x17fc147824487b7 0xcf40c5859b0a5e 0xe8417683b50766 0xc40b8816f04e6)) (q (w 0x6a40d980090016 0xf4c04683090a1e 0x7143d1876f0856 0x12cc2ae8081066e) (w 0x10ec3d487ad023a 0x6c2878a028317 0x110c2e5805502e2 0x15141ae859b0a5e))) (q (q (w 0x121c1798a4f06aa 0x62c3d38397073a 0x20419b843b0f52 0x7143d187ad0ede) (w 0x20608e855d0966 0x28c20c5c4fb0bbd 0x6542744245867a 0x8ec12280090612)) (q (w 0x23427f817b046e 0xed42cd855d0966 0x15041798397072a 0x1eb43b780810a86) (w 0x47425981c50f46 0x476534879c8103 0x4fa0e2c7a30616 0x1dbc4b683e7005a)))) (q (q (q (w 0x7160e280090f46 0x1e7a122c3270a55 0x101c52d433793ca 0x10ee2ee827087a7) (w 0x12a22a0c4910389 0x1a24523457587d2 0x1c304861109de 0xf3c1968391003e)) (q (w 0x19c443d83670796 0x1a5437d86a90cc2 0xbec24a86930d16 0x6a428544ef86ee) (w 0x31413985e70cfb 0xfc439488a1850a 0x1db43d084ef07d2 0x14442c387ad0f56))) (q (q (w 0x1e943d787b30686 0x27ec13948b1889e 0x280e089879e92db 0x1eb43d182f3137e) (w 0x1e8c17988b10f4e 0x22c63ce85410f5a 0x9c2507ca650795 0xa7c2ee810f12f6)) (q (w 0x281411f85230b3a 0x16e411b859c92f7 0x25ee4bd879e9463 0x181c3d1876f0952) (w 0x25ec2524a3386ae 0x28cc30387a30ede 0x22c43d4879d05e6 0x1ea2458c7ad0f46))))) (q (q (q (q (w 0x11cc1f487a709de 0x27c4115844908d2 0x22c44bdc7b90b6a 0x161c3d5876d0f42) (w 0xbcc1a187af0a22 0x15043d287ad0f46 0x1e72458c0810f66 0xfa41f887291142)) (q (w 0x1e843d4844f09de 0x1ebc3d687ab0eda 0x122c450c7a50f66 0xbcc1a185110b0e) (w 0x22c42a087ad0f46 0xf3c47f84949467 0x22c45198a40948f 0x1e842a087a512f6))) (q (q (w 0x14442c387ab0eda 0xbcc1a187af0102 0x15063d987ad0f46 0xf7c1f380cb0851) (w 0x25ee32c82de9163 0x18cc265868905f2 0x6742cc81670956 0x15bc2d185ad0b5e)) (q (w 0x1aa436688930bae 0x14e434986950dd6 0xddc27688e7092a 0x1e9c199843c833b) (w 0xfa40ce8449089e 0x1db43d087a914b6 0xbcc1a187af0f56 0x1edc3d987ad0f46)))) (q (q (q (w 0x12ac2cc42f98a82 0x9642e545398b46 0x9ca2d6c5990b42 0x1e7449480d71376) (w 0x1e8c3b78a4504ee 0x17a42d684ab0f6e 0x35c3ce46338f5a 0x18cc17a811c8dd7)) (q (w 0x1e8c17c8a5b07d2 0x113c0ce411d8a82 0x1db43d0895f05f3 0x1ebc3db83430f56) (w 0x27ec139879c8c67 0x168c05b86070b3a 0x291444c83cf04ee 0x1b2c33b87a507d2))) (q (q (w 0x1edc27684cb0d4e 0xbec4f387af0f66 0x1e8c17986330f52 0x16b425587af0f66) (w 0x1e943d685410bd2 0x257c0ce4633823a 0x10f422484630f52 0x47431987a70666)) (q (w 0x1ebc3d5876d0f42 0x1eb43d182f30686 0x4762a087b70f66 0x14f437481dd13b1) (w 0x174451c86bb0dce 0x166434c85a30dda 0x1db43d084ab0962 0x13b428885870f56))))))) (q (q (q (q (q (q (w 0x14f63d983770f5e 0x1a2c24a84490bf5 0x226435085a30df6 0xddc3d784ed0996) (w 0x11244c746338f66 0x1a2c37184951126 0x1aee19988fa8d33 0x14f617d853d0c65)) (q (w 0xd0c3d7808112be 0x23ee3dc87a50f6e 0xe4401180dd0179 0xf3c26889e90c4a) (w 0x19c435086ef0796 0x1b8c25886fb0d36 0x1db43d085d11132 0x13b428885870f56))) (q (q (w 0x168c53287a50f6e 0x1ea447185fb05f6 0x1e9c0e287a511f6 0x20408e87b90d76) (w 0x1eb43d182f30f5e 0x195a05ec7b30a82 0x15bc1fd83f903ba 0x1e8436186990ad2)) (q (w 0x4763dc84ed0f56 0x1eac3b687a105f1 0x7163db83430f5e 0x257c0e2853d0f71) (w 0x1edc3d983430f5e 0x2f451a84910f4a 0x1eb43d182f30a82 0x17ac24a41c58102)))) (q (q (q (w 0x1a8437d868b023a 0xddc2658a551132 0x149c4af84ab05f6 0x1e9c24383330f52) (w 0x181424887a5038a 0x15043db84ed017a 0x1ebc04085110f66 0x1eb43d182f30686)) (q (w 0x134c0cd84f8817b 0x146c05e411d8996 0x15ec283817a838b 0xd4c1ab825512c2) (w 0x16d44f8859d0bfa 0x24c424c41dd8aae 0x7121fcc36505f3 0x176c13943fb8922))) (q (q (w 0x5f405b85990f3a 0x132c26883cf0956 0x1a5437d86a90ce2 0x12c627586930d16) (w 0x88c0bd8a310f39 0x12c424a83790e0a 0x1dbc2bd85810a0e 0x9ca29ec2fb0f5a)) (q (w 0x5f4210817b0512 0x1e7426989db1462 0x1a542be86a903c6 0x2dc34984b10956) (w 0x291c24a85270a56 0x155c29e836b06a2 0x7743dc87a9089e 0x1eb404087a305e6))))) (q (q (q (q (w 0x7763d282fb0ede 0x1e7c0628285114d 0xa261f887290f3a 0x1ea41fd87a503ba) (w 0x71424580bd0f5e 0xe441c68a0683bb 0xd8c1e584f30046 0x198433884cb09a6)) (q (w 0x1a2c34a86fb0d52 0xbec24a8a470d26 0x1804159879e8047 0x113c22887b90e9a) (w 0x12443d2895f0046 0xd5c29387a90956 0x14341b5835113be 0x1e840e281dd0f6e))) (q (q (w 0x1ebc04087ab0eda 0x155c3d687a305e6 0x123c30340bd817a 0xfee499849a83bb) (w 0x2f43d3848f0389 0x1e8c2008a5a817b 0x1bec330887a838b 0x1254277868b0652)) (q (w 0xee44f887b9089e 0x8ac17d837707d2 0x1db43d085570f66 0x14442c387ad0f56) (w 0x15062db87af0102 0x181a312c6950d09 0x15063d487a50a82 0x15044e1851b0455)))) (q (q (q (w 0xbb43d187ad038a 0x10f20e2c0bd0b6e 0x155c290822b0772 0x195e08b84468a83) (w 0x7143d385410c0d 0x2f42db85990f5a 0x21ea2a0c491038b 0xbec1bb8329142e)) (q (w 0x1ecc11583e91142 0x16dc3d785870f5a 0x1a1622784930f4a 0x178411281e3145d) (w 0xe1c24a84b10afa 0x1eb43b7853d06d6 0xbec24986050b3a 0x12c622787af0512))) (q (q (w 0x14f41b58a290929 0xc9c14482fb0c0a 0x144434284b10a56 0x2f42db82ed0102) (w 0x15043d281c50c0a 0x71451a844f0f5e 0x5ec158879e8513 0x17f41dc825513fe)) (q (w 0x1dbc14487b913e2 0x16dc2ce80810f5a 0x7160e28a41017a 0xa26227853709dd) (w 0x2724144851b0f65 0x296c3d2895f05f6 0x1e8c3d5876d0f42 0x7143db85110b0e)))))) (q (q (q (q (q (w 0x16ec3dc83bb0f5e 0x225444944b1817a 0x2dc07044ef90f6 0x19dc2ea83cf04ee) (w 0x199c37d86cb0dc6 0xdac1b18a2b0cc2 0x13bc3d985570a1a 0x296c3d2895f05f6)) (q (w 0x12c43d3843d064e 0x1edc04087a30f5a 0xeec2d187af038a 0x38605e83bf0786) (w 0xeec07084a50f51 0x239a070c0bd077e 0x113c0ce84b18a6e 0x10f41bb84ed0f4e))) (q (q (w 0x1e842ab85210f66 0x1ea430387ab0eda 0x1ebc0e287b707fe 0x17ec3dc83e90b32) (w 0x20407080bd0772 0xf3c05b896c89df 0x1a9c36586770f3a 0x13b452284cb04ee)) (q (w 0x155c3d982fb0a6f 0x1664255859d0f5e 0x13bc3d2860707d2 0x13be07081c50f6e) (w 0x1e844af828914a9 0xbec3db87ab0eda 0x14dc3d9453d8f4a 0x3143ce45378f5e)))) (q (q (q (w 0xdac1b38069027e 0x14dc1fb87290952 0x19942c3853d0f52 0x13b426586a50dd2) (w 0x1ebc3d282fb0f66 0x257c31945378f6e 0x1ee42fd846f0f52 0x16743db85110a6e)) (q (w 0xbec2ab85990956 0x29ba29bc7af0f4a 0x112423087a912be 0x1a2c29b87a7087a) (w 0xbec26586a10df6 0x296c3d987a509da 0x2043d185570a42 0x7143db80bd0f5e))) (q (q (w 0x13bc07085990956 0xffc52d40e18c0e 0x1e7c11f879c89df 0x149c02c833c8a6f) (w 0x1b942e8453d8a52 0x1bcc2bf86f509d6 0x77c0bd85f1044a 0x1a2435f853b03ae)) (q (w 0xde416f87050cb2 0x8c1b5837306da 0x14f414484ab0f66 0x1eac3b7876d0f42) (w 0x10ac28887a30f5a 0x194c3d941df889e 0xddc25842898f5e 0x22620cec4ed033a))))) (q (q (q (q (w 0xbec0ce8a550bd6 0x128e1b584a2833b 0x1ee2258c93d0d49 0x1e843d9819d0c66) (w 0x166425587ab0eda 0x1ee20cec7af05f6 0x8c224844f0bf6 0x29043d5876d0f42)) (q (w 0x257c0ce850d06d6 0x1ebc3d6848b0f52 0x12ac3d286050f6e 0x2040e280e10b32) (w 0x161c0ef89c88047 0x16fc2d183a905da 0x290417d85bb0f72 0x1ea44af86050f5e))) (q (q (w 0x3843d280230916 0x71404080bd0f6e 0x12a2011c0e10922 0x238c2fd40bd8772) (w 0x67617d836281c3 0x73a0e2c2fb10f5 0xcf20efc28f03ca 0xbb402c87a303ba)) (q (w 0x2042598527125a 0x1e7a1d4c0230aba 0x1dbc281817b0386 0x65229dc2590f5a) (w 0xf5c00d83f30482 0x1384271808d0066 0x166430085ad0a76 0x24b42d0805903be)))) (q (q (q (w 0xea417983530ede 0x12cc29387ad0f46 0x181c011855d0102 0x15ea011c0230aba) (w 0xec44ee41df89f6 0xf5e01186050753 0x1e8c1d080a31395 0x9d43ce453b8c0a)) (q (w 0x6c302813f0056 0xf542a0c76f0f46 0xe6c1ab86050952 0xf5c17984630a76) (w 0x8c2cb87ad0f46 0x16fe30284a88aff 0x4ec2f5c04f027d 0x15fc2df83d50c67))) (q (q (w 0x18141ab84630a76 0x1e8c1eb82f30046 0x165c2a0457f8f5a 0x129401183d50736) (w 0xf5c29d857f0c0a 0x181425245418046 0x18ce30286328cb3 0x14ec2a0865907aa)) (q (w 0x15062bf83d70046 0x1a9c3658677141d 0xe643d282fb0512 0x1ebc1c5857f0a82) (w 0x155c01184ab0c0a 0x118c50184428513 0x1b1448183b10a76 0x148414487b70456))))))))) (q (q (q (q (q (q (q (q (w 0x8c3d187ad0b22 0x228a144c5570c0a 0xd5c2df452186a6 0x29c302813a8a77) (w 0x1e8c1eb83a10146 0x23c41e543d78046 0x204290852c8a83 0xf5c1ca82f30512)) (q (w 0x14863d687a30046 0x18cc09d82950231 0xe6c29d83d50c0a 0x1e8c1ca82f308ea) (w 0x18144f3453b8f5a 0x1eb43d1839505e6 0x1e722bfc02307ae 0xf5420388af04e2))) (q (q (w 0x11cc29d859b0afe 0xf5c1ca82f30512 0x14843d687a30046 0x14ee17a83668a43) (w 0x129c1b583811101 0x1ebc3d987b70c0a 0x224c37386e90d8e 0x155c3d984070f6e)) (q (w 0x19641f487af0b46 0xbcc29085370b36 0x1e8c3d683d7072a 0x1e7a1ebc2890046) (w 0x118c2524521852a 0x9c4017826e8aff 0x224c3db85dd0b7f 0xf2c33886fb0dc6)))) (q (q (q (w 0xbec3ce857f07d2 0x6c290859b0b46 0x118c296844300aa 0xe743d282f30666) (w 0x1dbc1eb8399072e 0xe2c04087a30f5a 0x1ecc30287af0046 0xa2648282890aae)) (q (w 0x253a1ebc2d5096d 0xb3c26e44b7813a 0x12d60b284b489bb 0x652124c1630491) (w 0xb4c1d0419582be 0x148626385c68743 0x12e22bfc4c70b91 0xb3c18344b982ca))) (q (q (w 0xc261678308860f 0xe92123c163048d 0x5840e743a585a6 0x7460b081d0839f) (w 0x74a0eac16103a9 0xb4419e41d382c2 0xe7e169839e867b 0xe9a1d1c2d30745)) (q (w 0xb3c18543a785a6 0x171626385c48617 0x172a2e3c4c7115d 0x13142a845c9898e) (w 0xcfe168833e8aa3 0xd0219dc2d10675 0x130c285434185a2 0x143e261850e8a17))))) (q (q (q (q (w 0x22d22aac4c50aa9 0x12344d945cb82c6 0x198616989a08cb3 0x25fa333c4c71329) (w 0x59401c467182c2 0x1a1616789f48073 0x50a349c4c71421 0x122c4f34143877e)) (q (w 0x1a662448a488d2b 0xcc22d9c4bf0b65 0x12f427c43318592 0x16c625f85b089f3) (w 0x5fa0adc15b0461 0xb2c1c9417f82ae 0x6e60ac81b88463 0x15da1c9c15d095d))) (q (q (w 0x122c4f144af898a 0x1a6e03c89d28aef 0x15c2350c2c9140d 0xb2c3044571893e) (w 0x1a960b589068c13 0x1a308c611000d 0x182c00346138c26 0x183630680068c17)) (q (w 0x59a003c60f000d 0x18c40b3460f8c5e 0xb7e32a82de82cf 0xeba1a7c65f069d) (w 0x189a1d7c6e90cde 0x194431646278ca2 0x18be37686368c5b 0x1912318c6ed0c7d)))) (q (q (q (w 0x1bbc30546378dde 0x59e37781668c17 0x183216fc6ef05bd 0x1b04003460d8dc2) (w 0x18863448620800f 0x25ea308c6890c21 0x1924311463f8d12 0x18ae324862a8c47)) (q (w 0x184a31ec6490c79 0x57c00d46138c92 0x5b60b6801a82bf 0x6a0b2c1650035) (w 0x58400d415582aa 0x58e0b1801a82c3 0x6a0b5c16b0035 0x1e2400d46458efa))) (q (q (w 0x19463c7801a8c93 0x6a32ac7970035 0x1d2c00d465f8f2a 0x1a263cc801a8cdf) (w 0x6a353c7930035 0x340bd401b8e06 0x4e009817a801b 0x5ea00bc01702f5)) (q (w 0xb341c9417b8efe 0x20043c543938976 0x1afe16a84b48d77 0xe225cc4c10971) (w 0xed434940398982 0x50e26381428d27 0x5520b2c2d502c9 0xb1432241558ef6)))))) (q (q (q (q (q (w 0x19263ff86488c8b 0x12ba0bdc80102f5 0x157c34d44af86b2 0x194640286508d37) (w 0x197a32ac80f0ca9 0x1d54337465f901a 0x1a2640986888cdf 0x6a353c8090d4d)) (q (w 0xe0c2b8401b8e1a 0x15c649d84ca8707 0xa222a0c5411125 0x79400b46c194ea) (w 0x176c2e3825d0c02 0x13a40d4819504e2 0x28c05483090b36 0xbb41a983a10016))) (q (q (w 0x1224243808d067a 0x157429380590d82 0x8c14484b3125a 0x8e3d687a30102) (w 0x1662040c32b0339 0x8c3d184b514be 0xa261d884a4833b 0x1eb417983a90339)) (q (w 0x19fc331419d8f46 0x1b061b580808753 0x166a363c2670b95 0x14dc2cd46cb8152) (w 0x9d2370c7a3096a 0x8c37046e58056 0x4c00681628dc3 0x166436583a08dcf)))) (q (q (q (w 0x1ba61ae85808d97 0x158a376c6950339 0x181c253837f86fe 0x13cc27a88e08ddf) (w 0x12d429b85a089eb 0x74a379c0230f46 0xa640ba86f580aa 0x238c0a185c90536)) (q (w 0x129c3d687a30f3e 0x1c0e0f281d28df7 0x29c3a5c29f0536 0xe843cf876f8022) (w 0xdfc37686fb080e 0x67417680230c0e 0xdfe37086f30b2a 0x1b8608983350885))) (q (q (w 0x67423180230ddd 0xcd4381419d86fe 0x1e7c221829f0536 0xda21bfca030a6e) (w 0xecc4fc46ed91ea 0x166c1da85a08ddf 0x1bee49a84328de7 0x4f20cec48b0339)) (q (w 0xd94218806901e2 0x286435b86690c4a 0x15641b587b30656 0x181a381c6070952) (w 0x1364303477b8ab2 0x1c0c3d8477d87be 0x12ac3dc87a70892 0xee4230846f0dde))))) (q (q (q (q (w 0x16741dd84a48e07 0x1eb417987030a6e 0x1dfe01187a3033a 0x15ec2c181ed0aa5) (w 0x1c0c144877e8aa7 0x6743d187ad05e6 0x7c42a842898046 0x3f414d47038bfe)) (q (w 0x17bc15089430eff 0x1e7c37c859d0b46 0x14cc50c89990a6e 0x17be3d987b10f72) (w 0x5923c4c5b70315 0xa223c5c0d3019a 0x1e3e4f382898916 0x16b435784ab0a25))) (q (q (w 0x18742f9838b0de2 0x1eb422484751286 0xe823c9c5e905da 0x122c3c747958146) (w 0x286429c85ec8f2f 0x14e629986b11202 0xda41ba82fd0c11 0x1a429c866306ca)) (q (w 0xe2c07880f5027a 0x1db43d5842d0862 0x2a41d045398656 0x6dc2d18a570b32) (w 0x145c2f985ed0956 0x235c4cc86f11432 0x1e9429c87998d06 0x14cc215834305da)))) (q (q (q (w 0x11d43a684490656 0x3c4375813a8fff 0x101c3c948818862 0x14cc3cb82890ffe) (w 0x8c3d8832b0f66 0x16b425585ee8f27 0x1eb421289fd0742 0x17a414482ed0046)) (q (w 0x1ec429c87b28bdf 0xbb43d2879908b6 0x116c144842b0686 0x1ec43d985330656) (w 0x116c44043438046 0x1bc415485f28a73 0x116c1a1853911ae 0x1ec43d9832b0a66))) (q (q (w 0x17bc3cf43438046 0x26412f80b28a73 0x26609d81270256 0x17be04c80fd0f3d) (w 0x10242f7441b8836 0x129c1ad841b0a72 0xcac3c983430e9a 0x10ac14482ed0f62)) (q (w 0xd0e24580230f2e 0x24121adc05103a5 0x1dec0ce44098ab2 0x344a443438686) (w 0x167220dc013002e 0x122c1a145398716 0x1f40c983368687 0x1e74062813f0c66))))))) (q (q (q (q (q (q (w 0x181c23984a70702 0xbb4212878e866f 0xcde0ce8289066e 0x11cc19b8a6713e1) (w 0xcde1a187b90512 0x64c1f3859504e9 0x4fc319807d060a 0xd64070879d01ae)) (q (w 0x181c3d687a30702 0x38623984a7033a 0x4fa0cec00b0231 0x38419b45ef80d2) (w 0x122c14483430f72 0xcde19587b081c3 0xd0e12080cd04e1 0x118c243802306fd))) (q (q (w 0x8e14480e10f4e 0xf9a070c39b07cd 0xdfe06a8289860a 0x193c2b782bf0ba5) (w 0x17c437c86f70c32 0x169423884491286 0x11bc3dc80230f6a 0xdac3d187ad05e6)) (q (w 0xafe3d787b309da 0x1e3e2c486d50cc9 0x155c3d884ad0d82 0x296c3d2838f0c0e) (w 0x1ebc01187b50f46 0x1e5e1d4842c8f27 0x16941d983b90f25 0x11bc3dc80230f6a)))) (q (q (q (w 0x1e9c3db82bf093a 0x1e8c3d682f308c2 0x1eb405e82f2857f 0x12a205ec48b0f46) (w 0xafc05e47938916 0x17b446d842c817b 0x15743d885330656 0x233c1b142bf8c0e)) (q (w 0x1e66299832b0bda 0xbd43cc8a750f61 0xafc1c787a507be 0x12741b587b90892) (w 0x11843d383b30772 0x8c3da87b70b4a 0x1eb4179846f0f72 0x1e4c3d980bd0f46))) (q (q (w 0x1e8c3d682f30772 0x8aa05ec0bd0812 0x1eb417983bf0772 0x1b3215fc0bd0f46) (w 0xcac2b4842d0c4a 0x181c2ae87b10a66 0xe3c24e836b0892 0x14cc195861c8813)) (q (w 0x102620487b88d9b 0x1e941ef84d70c0d 0x1e4c275849d0812 0x11bc1dc82bf0bbe) (w 0x11843d383bf0766 0x1ed43d187ad05e6 0xafe3d980bd0046 0x132c21686250d51))))) (q (q (q (q (w 0x12b4204c32b05f6 0xe3c30385570f62 0x12241e9449d8916 0x13ac24e87a507a7) (w 0x112401187b50bbe 0x1ebc23087a70766 0xefc1dc82bf0316 0x2f43d187ad05e6)) (q (w 0x62e4698368817b 0x129215fc61b0585 0x252224ec48b017a 0x17fa3ccc0d3019a) (w 0x14c42b447ff8566 0x19dc3dc86190bf6 0xbec2a083cb0b4a 0xac0af454189da))) (q (q (w 0x18cc13a810b1103 0x2dc117813f0276 0x23bc4b183cd0b1a 0x1eba449c5d50dc6) (w 0x7c44f5855d0a82 0x16943dc85ff0bf6 0x9ec3ce879f1126 0x122c253860706d6)) (q (w 0xeec1f487b3017a 0x1e941c784130e52 0x1e8c3d682f307fe 0x12743db80230f6a) (w 0xaa430b85d48a83 0x1a8230bc5a508b6 0x225617e889385ee 0x1b0425685a50f1d)))) (q (q (q (w 0xe0c3d887af0f72 0x129c30385570ab2 0x122c1c787ad0f46 0xffc01187b50f4a) (w 0x1e8c3d682f3093a 0xe0e2a087b7017a 0xf2c28989990ced 0xe3c19582fb095a)) (q (w 0x1b0624384a48a83 0x11023c7c073027d 0x1b041d884871406 0x2f43d187ad05e6) (w 0x4fa05ec3830f4e 0xa842f8438381a6 0x226629985688d83 0xbcc05e84110939))) (q (q (w 0x17ea05ec7a30f5a 0x1c0e2e0849d8e06 0x1482450c2610c01 0x1b5434048a384c2) (w 0x22be01683e6914f 0x228e2fd88a30c01 0xda245ac3530a4d 0x1eb420d48cf80d2)) (q (w 0x11241f186008837 0x23c6248860691c3 0x11ec17948fb8ab2 0x1a409c447988f2) (w 0xee44f7413981e2 0x241e29985ec9207 0x10b417a838b07bd 0x28c1d2492990f6)))))) (q (q (q (q (q (w 0x268a499c3e507be 0xbfc270493d89d6 0x25b606383e4929f 0x25ee2c0831d0af9) (w 0x16ca4bfc4b30a4d 0x1662127c5d7049e 0x17422d9c5bb072a 0x32c1f2424f849e)) (q (w 0x263e2de859a8ba3 0xd1e1a4834706c5 0xd8c023801f0c25 0x254118866d06ce) (w 0x181a118c3cb079e 0x155c45d4349891a 0xa2606c82888cdb 0x125a45dc2ff07bd))) (q (q (w 0x26862f889959186 0x138a4d1c32706c9 0x74a4d9c4e9062e 0x125a4e4c29f0562) (w 0x171c53848c7918e 0xd4c29e49cb8b92 0x5fa29ec4b312fe 0xc141f2462f8c5e)) (q (w 0xa7412a824692ff 0xc8433649d3853e 0x22ac14f431b8636 0x276e082829c93b3) (w 0x29413849dd839a 0x1dbe054876e93d3 0x25222aac1c30aa9 0x155429349eb80e6)))) (q (q (q (w 0x70c14e45558a5e 0xba417f893293df 0x156427e855293eb 0xcfc22144fd85ce) (w 0xe8c00880a70aa7 0x8fc13749f9941a 0x281e158841a93f7 0xf92507c5a30bc1)) (q (w 0x230c2f943018602 0x9cc12982489423 0x34c0c98a2984ea 0x28ce1f485e2945f) (w 0x1006205840105e5 0x2324a7c501129d 0xbca51ac4e1062a 0x21fa20ac41d082a))) (q (q (w 0x271a20ec3b906ae 0x65243fc2e90a0a 0x139401781a504d2 0x9fc2f0419587ca) (w 0xac430049c78b86 0x2941234a398a8e 0xf5a123c299053a 0x18c40dc4a418aba)) (q (w 0x13ac27046318c1e 0x291e11e8274948b 0xaac524c2330535 0x293e2818a6c9497) (w 0x141c2be81ab0bcd 0x2f2529c53f0aae 0x252205ec2e905da 0x23642184a55847a))))) (q (q (q (q (w 0xc43424a57892e 0x29961c78a2c94bf 0x166a533c48b0275 0x70c14c443b8876) (w 0x14cc4734a69847e 0x158c30348e786ee 0x29c60f885fe94df 0x24a253bc9f70931)) (q (w 0x10f2494c92f11ae 0x27c253cc35d06aa 0x234435b446b88d6 0x123453c840094f7) (w 0x8fc14d4a798732 0x22661bb889894fb 0x29fe2dc823b0b39 0x11ae2008a7908d5))) (q (q (w 0x281a53cc54d0bf9 0x8fc5394a0784b6 0x2a0618984a894e7 0xbca541c1e7039d) (w 0xc742ef47038e06 0xbcc2a288a2950b 0x1b4625586d08a8b 0x125a543c5a50be1)) (q (w 0xba423f488d911a 0x18fc36f85b09513 0x1b7e1a989bc8b63 0xf824dec117146d) (w 0x1b02545c39b01a2 0xe6c1f046c18b46 0xc6c48182f2951b 0x314138431b8a7e)))) (q (q (q (w 0x2a3e121829e9207 0x1672323c64702b5 0x126a360c29b0d82 0x126a548c56913ee) (w 0xec41d24a9387de 0x2a5e33c86d8952b 0x228e176854b1145 0x15ba54cc2ed0aa1)) (q (w 0x120e1be848313ee 0x25b24fbc38f0799 0xe3c1e544038806 0x2a6e455829a92db) (w 0xf4254ec0cd0275 0x1eda54fc42d126a 0x238c2a24aa187ee 0x2a8e2e185e28a8b))) (q (q (w 0x238a552c3bf05e5 0x105e25484a7082e 0x2a9e19587970101 0x125a554c6690d6d) (w 0x15fa508c45f1422 0x3341244aab8776 0x2682556c26f04e6 0x31409f49a188be)) (q (w 0x2ac60db8514955f 0x57a559c3f10f49 0x50255ac02f0146 0xacc3a74ab781aa) (w 0x2ae622784510faa 0x1f4255dc1c70539 0x9ec3e94abd8b3a 0x2afe0e4829e8fa7)))))))) (q (q (q (q (q (q (q (w 0x582560c2bf0cd5 0x12cc2974ac380aa 0x2b1e1958430958b 0x32564c3790931) (w 0x73414f4acb8476 0x1c1c11087ce959b 0x11c41794acf86ee 0x44c2234ad188ea)) (q (w 0x2b5612a829e95a7 0x1f2400b801311e5 0x2b661bc870695af 0x2b5a56dc4511449) (w 0x12ac5224add801a 0xeec1d88598948b 0x1d603a820c95bf 0x1f0c3a781030889))) (q (q (w 0x82a081c44f08be 0x86c10544458442 0x2b8e1d883a095c3 0x24da572c2550bfd) (w 0x83a49bc96d071e 0x832338c20d0ce2 0x3f409e4ae78442 0xec43ca4ae98916)) (q (w 0x2bae19585188f2b 0x23bc4b54aed9332 0x2bbe1bc8a2a92d7 0x125c46cc8d90859) (w 0xbec3768a6495e3 0xe3c37d8a648ddb 0x14a41aa833c8df7 0xba421343558a5e)))) (q (q (q (w 0x1f2456e44238846 0x2b76121829a884f 0x2bce15981010251 0x225e2eb889709a1) (w 0x180257ac27b09da 0x16e42cd4af783da 0x173c2f645b98476 0x4fc01683e48b9f)) (q (w 0x2bee0c2820895f3 0x2bf614e80a50531 0x2b6257fc35d0a19 0x19256cc79d00ee) (w 0x49e093812903de 0x162201fc1b1007d 0x2c0626986d38da6 0x2c0e1ef8ab507c9))) (q (q (w 0x2c16050802902c5 0x2c1e0b7821b12a9 0x7a4584c2550575 0x2c36135829e9617) (w 0x58a587ca9507c9 0x1543384b118142 0xc541854b13841e 0x2c5e1f383e1162b)) (q (w 0x9ca58cc1c713a5 0x57c1074b1b831e 0x2a0c2934b1d82c2 0x33c09d4a838a5e) (w 0x2c8619084e6963f 0x11fa591cb0f07cd 0x2c962ff85fd06ba 0xf92593c2590bf9))))) (q (q (q (q (w 0x2c52594c321062e 0x2c561f383e1005a 0x2cae015802d09d1 0x2cb608680a30281) (w 0x2cbe06980cd1191 0x110a4e4c9c90535 0x195e32b83a30766 0x9cc13780d31621)) (q (w 0x2cce27d84e29663 0x47a59ac54f0c01 0x162a59bc0f30156 0x16d42b54b39895a) (w 0x2cf617d83669677 0x2a4259fc37b0add 0xdec3894a9186ee 0x2d0e07e813a9683))) (q (q (w 0x14a25a2c45f092d 0xa2a5a3c5570a86 0x44c14e4b49818e 0x114428e84309697) (w 0x1e7450287b48a3b 0x6e43088640969b 0x4c00686548373 0x343bb461190ae)) (q (w 0xa7a320c7e30026 0x1ec09f4b4f8226 0xd925a9c0c316a3 0x2d5621883a98752) (w 0x340b0815f0411 0x28925abc17b0026 0x13c4404b5987de 0x14ea440c20b0412)))) (q (q (q (w 0xe3c5124b5b925e 0x2d7e00b864096bb 0x130426382f10d95 0x2d8e087829c96c3) (w 0x2d5a5b2cafd1101 0x2d9414e4b57802e 0x1a960f486a496cf 0x2da62fe83bf0a41)) (q (w 0x2dae2ad821b1101 0x171a583c55b160d 0x8222e3c59b0de6 0xac09f4b6d8ab6) (w 0x2dc63028b5296df 0x2dce19583790a39 0x2dd603c807b02d9 0x5825bbc0a504e9))) (q (q (w 0x156c10681bd00f6 0x4fa5bcc21b16da 0xe3c5804b7b8922 0x22342ea4b0185f6) (w 0xa7c0f2829a911b 0xde419583f896fb 0x2dfe4d9830887f3 0x4ea5c0c605027d)) (q (w 0x12cc2744b83891e 0x2e1e12d8298970b 0x2e260d581a50411 0xac42a38b691471) (w 0x2e2e2288a7696d3 0x2d625c6c64f1351 0x22743414b59871e 0x2e3e03483f8913b)))))) (q (q (q (q (q (w 0x2e3a5c8c2b1048d 0xecc1d04b9388a2 0x111c4df833e972b 0x26964d28520867f) (w 0x19c24dfca710bf5 0x2252538c20f037e 0x193c1b3836512e2 0x126c345868f125e)) (q (w 0x1dc384815306f2 0x1f741f78a7100d2 0x122c24787db0fbe 0x5c09d86050922) (w 0x1dd43f6879f0fd6 0x8f412087e30fc2 0xa04142827d04ee 0x225613a808f0022))) (q (q (w 0x2e5e14f81c30edd 0x9f43cf8b7d0835 0x2df644a82650502 0x2e6614f81ff026d) (w 0x14a2583c54d160d 0x2e6e2af81bf0a8e 0xbec1bc815307f5 0x1f6c3ef83ef173b)) (q (w 0x4ec5cfc4910916 0x4dc03480770e12 0x63c5cc87ed0fca 0xa1444a826516fa) (w 0x5043028a70912b 0x6ec4cd829c96fb 0x13ac49f86509733 0xd9c2eb82f505f6)))) (q (q (q (w 0x1a2c347892f0c9e 0xde40a983ef0936 0x124424588c90f0e 0x1dc344801b0276) (w 0x4dc034807b00f2 0x2e8644a828504ee 0x139c272855d0971 0x1a3c32785d709d6)) (q (w 0x1e8c4bf895f0936 0xbec1fd497f8f6e 0xf945d1c7a512be 0xb44f2897f0f5e) (w 0x232a4bfc0690056 0xa8450387b5150e 0x1edc14f829d047e 0x1e7c4a481c1050a))) (q (q (w 0x64c140827d0836 0x13ac2d184e71402 0xd9c2eb85d505ea 0x1a3c49789010c9e) (w 0x126c3d7868b0d1a 0x1a43cf82771746 0xa143db87a507de 0x27ae51389ea9197)) (q (w 0x1c141bc81531195 0x123c3d487a713d6 0x4ec30284910916 0x225609b8ba1112a) (w 0x1f34383815307f1 0x8340e4806900ee 0x1e740d581a50412 0x123c3e186050f76))))) (q (q (q (q (w 0x249c49789a29197 0x2e3c24c87cd0d16 0x2b640f8870702a6 0x2e6414e806900ee) (w 0x1e7446584270376 0x25bc24787c30c0a 0x1dc03249a38f76 0x18040958361026e)) (q (w 0x1f543a781bb038e 0x2ae42278451053a 0x123c3e189a30892 0x19644a87bb0f3a) (w 0x4ea1b0c55f0c0d 0x299c3e2406580ca 0x4a032c89500ca 0x82c4b78b990356))) (q (q (w 0x23cc09e81c70c0a 0x1e743dd87c9119a 0x19406280c3017e 0x22561298b8680cb) (w 0x2dcc28e82450f99 0x8643e7870706f6 0x22542138b6b03da 0x1efc3ce80f11102)) (q (w 0x232c0a586050216 0x1f0c07e874f08a2 0x1f1403287bb0226 0x23f451142458916) (w 0x109c19582870862 0x9140e481bb0f9a 0x1f14228814b1196 0x1e7407884910916)))) (q (q (q (w 0x3f43a781130f86 0x2892122c0650f76 0x69410342878716 0x9145a948cb8356) (w 0x1943ce87bb124a 0x17164d285c4848b 0x1dae22784510ed5 0x9140c68b71041d)) (q (w 0x1d445b987dc91fb 0x4444d1c7e70e12 0x268a4d2c0f1021e 0x268e078810b021a) (w 0x19bc3bb8b731239 0x26944d1801b0d4e 0x42c3c349a381e2 0x15ba4d2c7df021e))) (q (q (w 0xdf40a9845114ee 0x1c243a887dd09da 0x4343f687e90fca 0x1f724f5c10b01f2) (w 0x4442b787511716 0x13b41be815301f6 0x1fa43f287090eee 0xa641bec9eb0fda)) (q (w 0x9940c788b9134a 0x266c108821b0432 0x23f45c0820b041e 0x914062828500ca) (w 0x5dc2a1895491fb 0x85c1bd89ce93d7 0xbec4f587e909da 0x7ec3f28b150fb6))))))) (q (q (q (q (q (w 0x157c13a817d031e 0x2c1c3f441fb8fda 0x134422d84ed0fde 0x199433f89b70862) (w 0x1f6c17d83690cc6 0x5f40c787e5162a 0x1a40bb80c501e2 0xa143f680650266)) (q (w 0x1f9c1958275048a 0x1c243a887dd03f6 0x3e4052810d014e 0x1dc14082850216) (w 0x23f412280c50266 0xdec32f41fb80ca 0x11242a6832b16aa 0x2da42ff85fd0d4e))) (q (q (w 0xfa430b88170562 0x148433780e9101e 0x3f401d8a05016a 0xb8416982e5123a) (w 0x6c0b586890eee 0x1e403b81fb02ca 0x9dc47e806900f6 0xa1413e806501e2)) (q (w 0x7ee12280c50502 0x1ee4503854f0bf9 0x3a41f484190c2e 0x9dc05e80b50a42) (w 0x1d343db87a302ee 0xa2458a40b58f6a 0x1e941f4828701d3 0x11441bc8b5912fe)))) (q (q (q (w 0x5243da80b50f52 0x1cc015870513ca 0x3c413b8133004a 0x1edc062828104fa) (w 0x280c3d38245050a 0x1d34085810f1292 0x7ec032879f01fa 0x1e3c5218498850f)) (q (w 0x257c46b84910d16 0x2dea20cca25085e 0x2e342ce454f818a 0x125c3da868f047e) (w 0x153c3d2895f071e 0xa143db82770716 0x52c50187a708a2 0x91406288b90f52))) (q (q (w 0x1943cf80fd0e9a 0x11440a58419102f 0x1d3414388b90f52 0x43c08580fd1292) (w 0x7ec501879f0f4e 0x314142806501e2 0x1f8c00b41fb848a 0x1ec4a542878216)) (q (w 0x314248854f0833 0xa041438641021e 0x52c5ac48fd84fa 0x20fc418885708a2) (w 0x279445c88590ebe 0x3140c6807b001a 0x57c13a497f8836 0x1e044bf891a939f))))) (q (q (q (q (w 0x43c08980fd11fa 0x5ec20d82870c82 0x9f403280f103f6 0x9140628281050a) (w 0x44c07e897e83f7 0xa1c3c081610c82 0xa1e02a80f102f6 0x11440a5895f1449)) (q (w 0x3c445c88170f52 0x1d3408987a7018a 0x7ec14381bb01fa 0x91413e82850502) (w 0x2d43d4481780ca 0x1c144f2814916e6 0x205c01280730056 0x6ec3d3874d0f62))) (q (q (w 0x3c408980fd0386 0xa040fd8287018a 0x194122827d050a 0x2dc410640258016) (w 0x943cf818d00f6 0xa14140828703c6 0x7ec032824504fa 0x193c4d4859e804b)) (q (w 0x2d6435f868f0fd6 0x11440a5818f092e 0x2e044d28a7107de 0x31407882771172) (w 0x1e7c0df87db0fda 0x9f41428281050e 0x1d4405380a5048a 0x1ddc08687dd01f2)))) (w 0x1940fd8055004a 0x16b 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14794586003383372562438),(6,1026919682631073927),(9,1026919682631073931),(11,1026919682631073939),(13,657604719695413264),(17,133605763907758),(18,117660160565383),(27,3122240455364105195389349438561857214248787978),(28,131406874820783),(31,900821640501395593),(50,12416401561),(58,8781442908838572466311),(64,12322906983029065572432),(70,71939646596776410226426050),(76,67103500510853794400239756),(90,963872587255062670),(94,15101239470),(112,8966117537150907105427),(116,67103316034420151432634503),(129,544757093344401430720621060189),(131,86322065752154),(142,7302553858654636807934968194465862),(147,66498447057536491931697290),(156,122055857233935),(161,136355885326525),(170,80273610948643),(173,168228769128466),(175,873790146729820294),(176,873792345753075846),(177,873796743799586950),(178,124804368777350),(179,14499591230488700059682),(180,873791246241448070),(181,873793445264703622),(182,873797843311214726),(189,107214464712872),(191,161630893957126),(197,233651187531790),(202,4706091024657837519533771406647470),(203,1035923583082487942),(206,8043618171440365387911),(220,19948899530793344705839110),(226,12322934004627232448586),(231,837765199746654346),(232,1053944579064430763),(233,1053937981860438154),(234,1053944578930204810),(238,1949915),(239,9187564047075276284112),(253,12416532633),(266,1657391190910009385),(276,131953275027600),(277,75264635363109006095352008),(280,465561775529085388878530137027915274534946),(282,828762948898046099),(290,12416630937),(291,8929070911221921120426),(292,1089973376486105234),(295,931043344219167655751412547668),(323,5030567475357426257845550752948377),(324,8523395679382683443335),(351,1950091627758747680),(367,14499591248083033849922),(380,1508759207657734176),(384,8191327264457543041159),(387,126458200129735),(388,117661167575174),(389,126457260597382),(397,76473450479740094625972418),(408,12175328519691929477130),(411,128654538137675),(413,128657491853515),(414,119860459298954),(415,8634076146023963771018),(416,128657491845258),(417,133603012305043),(419,183624683593798),(420,15973703895),(423,126941195970631135958482956),(426,8781708649257623699594),(429,1053937981860438159),(432,15772401839),(446,5030631862444568762444583470374960),(447,1040453574143393927),(449,122058072768647),(457,194621209362531),(463,1089990970954121427),(464,981902380739747986),(465,1089988771796639890),(466,1089990970819895442),(467,1089990970954113170),(468,190770636734478),(471,127243722573444371188432916),(475,950360688727310483),(489,75264118786712700272050370),(491,16242229475),(493,1103484725191131290),(497,6973711528656550731867),(505,9187550532427432263849),(508,32342344757422825721176078),(509,3579064711052024610830),(512,9187505488733838868674),(513,68916963040788673359003801),(516,264950604278852041718247383122),(522,9187505488733100589209),(523,76473745596118427655340226),(524,549710363957809671759008489610),(525,98967724851368),(526,1026942225639678146),(529,1117015867454570648),(531,100067639132328),(541,75264598406563314047271062),(546,8892402596457995182222),(564,9335079443522806939842),(565,626472924476817990714052501698),(572,9335079443521531822237),(576,1135030266232520860),(577,34155991763778151360233489),(590,9335151511563212128460),(593,1013431976714764369),(599,1067481768574460076),(600,2941263),(602,128658297348290),(603,116560246309013),(604,133056612294850),(622,133056142303399),(631,569520428339951009103682797762),(634,20106703344301110340738612848971055138),(635,1585329197751697440),(636,13282196226605859799080),(638,9298244509318174605513),(645,1080992019110232232),(646,614091106047893552814687387848),(647,1117024664621220008),(653,16175161566),(654,29319808793404826892607514),(656,1117027414004367540),(667,16308920494),(668,134156727500883),(669,183631797157902),(670,601710798886883559748635672770),(672,34760602292582301121052759),(674,5132063721132041249219137427275970),(679,118209782161550),(680,1080994218401956012),(681,70730351792736861997449354),(682,623994324130717185556325417147),(693,1099011914909311159),(696,1544791853705740358),(698,123709957996633),(699,123705394077835),(703,1135041812513849524),(726,76171477315282266889027794),(728,2434178864865468816033824912195636),(729,1139544311555875029),(732,1121529913046163637),(735,101167352135815),(738,9150688575525389566132),(739,9298276039463032791218),(740,1135043461982617780),(741,837771247731761298),(743,114852565094403134571905113),(744,8191327264457341984921),(757,122056193785995),(759,14899396623),(772,2028466291749516060052333485178886),(773,14499438098204019736582),(774,14647012050793696149510),(775,14315123789751604543522),(776,8929034874177625145458),(777,15089733908562725388294),(778,15089887040847405711394),(779,37783396492986990253768733),(780,3481969),(781,3547457),(782,37782916774058281973399612),(784,3318031),(785,3350799),(786,3514715),(787,3547417),(789,3350811),(790,3547421),(791,213857696276486),(792,30225064149931420949954570),(793,16040247435),(794,8228094636420488282251),(795,3219763),(798,3350823),(799,14942313105852063088706),(800,837768498281513106),(801,3186995),(802,80273610948675),(803,219905815633938),(804,80273610948709),(807,3449209),(808,1035908187906162790),(809,13208413754460270772294),(810,1089951383434608754),(811,4908892835657731691631724427624587),(812,1094495120404332698),(813,15052993570294320398402),(815,1080944184179867760),(816,1103514963975757970),(819,1117027414004408500),(820,3514703),(822,1139543212648366288),(823,702641815480746012),(824,71939720181062681064751242),(826,2515308503280075497729613917339700),(828,3514711),(830,8855486620552901755047),(831,3416411),(834,119311374540934),(836,1116972981198831736),(841,136355885244595),(842,15101264077),(844,1121520017039089872),(845,129204361674891),(846,1067476821644869837),(848,247615514018863101733507317766),(850,4827693862928448474993343451209862),(851,1053922586415644778),(855,3383659),(856,3416427),(858,32342381650910976496189482),(861,125903880405126),(862,8781708627814261244046),(863,15705358563),(864,940907879848905379600898433116),(866,616567892894588977933727752392),(867,837771247530205330),(868,824256049930616982),(869,9003105606939157643476),(870,37783101309053563839332412),(872,1860111448459337810),(873,1616856045618741330),(874,3449203),(879,8412710712439840768194),(880,8191345281055344517259),(882,824256598411174023),(883,68915929865480813025755282),(884,8892402621749313249456),(885,14429831319),(886,34760417753075723381850126),(887,133605831188693),(889,133605831123122),(890,1053937981860438171),(893,34760417753075723381850138),(897,5132066196407620016681475903127746),(915,684627416971264024),(933,8633918497494601515146),(949,1134992874514653275),(951,1053958323832209555),(953,999899183103164550),(955,102264380407942),(957,16175128798),(958,8523418201229513908434),(959,103366643826845),(960,963869287847886934),(962,981864992377716826),(963,1008886590141939808),(964,9187573055923462799573),(965,124806851911818),(967,122055858200711),(969,15101264080),(970,981904030141407383),(971,1508756458811572298),(972,100616992120970),(973,1134987379708313724),(1001,136351656124441),(1023,1139544860908806301),(1039,16980418748),(1061,9298167939323382202461),(1084,95667176218673),(1085,1504264404458881094),(1086,196819561537603),(1087,76171514204273961640591561),(1088,71938244396500788295458962),(1089,3383655),(1090,3088753),(1091,129207650050144),(1092,8781690611216795689130),(1093,1544788004676763680),(1094,36574286124867380446691360),(1095,299615645461932312132019552281),(1096,36574286124865180886564896),(1097,2028466291749552949036331521163270),(1098,102816753819818),(1099,36573843430029008950460454),(1100,13577366650333239771233),(1101,3481959),(1102,1562805702123634726),(1103,100617260703894),(1104,1139545411738632373),(1105,9335169527061703000269),(1106,3023183),(1107,3039579),(1108,130857723322563),(1109,8965991420966902775942),(1110,999917327058419854),(1111,8191322758105713991815),(1112,5030592245946530158944270576828599),(1113,8781713157801831948427),(1114,8781713157805590683853),(1115,139104596893867),(1116,15100723342),(1117,8523395679932775022793),(1118,8781695141208057634991),(1119,1121523865665077401),(1120,1013431975909335193),(1121,3121505),(1122,14429667481),(1123,29319845722928921511723030),(1124,963850593868234838),(1125,833262149740863630),(1126,100065357193350),(1127,183628039012422),(1128,3514721),(1129,3481935),(1130,1085491220154351817),(1131,3383643),(1132,1589821252104241226),(1133,3121499),(1134,837755852756762758),(1135,102265118744710),(1136,76473265796096880548749403),(1137,9335079445721964413122),(1138,139103590367388),(1139,37783101309060161311834200),(1140,122060556427459),(1141,16980418780),(1142,3449175),(1143,3383639),(1144,1949911),(1145,100065357152390),(1146,2810191),(1147,1508754259519782934),(1148,1040432131183337622),(1149,16175128791),(1151,2892119),(1152,3416445),(1153,101167352135833),(1154,1949921),(1155,14020088509751939129436),(1156,122057535996043),(1157,122058341294227),(1158,1139547611231617208),(1159,15973753047),(1160,133606032556210),(1161,16309330098),(1162,842270997189091467),(1163,999919526350078094),(1164,8264983612170240573536),(1166,102814740168794),(1167,999895334879674507),(1168,999901933358727307),(1169,122060220686486),(1170,102816552280198),(1171,8781713157803979792559),(1172,8377184876975509462034030915182666),(1173,1139547611231699122),(1174,1094504467595583658),(1175,3383631),(1176,2892111),(1177,73148203422957272563351750),(1178,2842967),(1179,34760011924706101771681818),(1180,1139547611231748312),(1181,2941271),(1182,1085498366039531625),(1183,1044962120432017583),(1184,8781690611216728539278),(1185,138550143320125),(1186,130857387450534),(1187,13208413754460270542886),(1188,95667310641286),(1189,67103315912804819283296390),(1190,8634085096041432768608),(1191,9187550532427432255689),(1192,16309330130),(1193,8781492448984833310859),(1194,614091106047893552814687125672),(1195,16711983288),(1196,842274297670189203),(1197,842274297670213779),(1198,1085498366644265136),(1199,1117010367009792089),(1200,1071985917487980717),(1201,3383667),(1202,1085498367650693229),(1203,623994626362167563072124059817),(1204,3121515),(1205,1544801199621603384),(1206,12618090910408166268998),(1207,102816753819802),(1208,13872496542212319518776),(1209,3416435),(1210,34760417784597621097512998),(1211,977380085656101010),(1212,977373487780929670),(1213,1085498367919333552),(1214,3121521),(1216,999920078253867195),(1217,122056126611479),(1218,1071985919098314891),(1219,1071985919098216587),(1220,1589837195895308344),(1221,13872496541113814548536),(1222,9335137999664885547178),(1223,1139544311555596466),(1224,1139544862318485724),(1225,122057267560587),(1226,1715924790516842528),(1227,139100838338653),(1228,3481963),(1229,1071960626908471438),(1230,1071952929991499918),(1231,76473708765686722736128212),(1232,37783211944479808718897181),(1233,70727916529743920173424672),(1235,122060489121946),(1237,986390583378526342),(1238,131953073455153),(1239,14020088508102268911676),(1240,3023191),(1241,1071983720075436198),(1242,13577366650333239574576),(1243,3449191),(1244,8412728729038447247554),(1245,999917328870465671),(1246,8966176086144348250251),(1247,139104597278893),(1248,8412728726839155589314),(1249,9187505493132019597506),(1250,1116994424494465176),(1251,1139547610493149365),(1252,76473192009122789901680778),(1253,623996742240588306150480822446),(1254,13872496542762007986201),(1255,58639654561363699512197254),(1256,1121515066820534441),(1257,8929066404872709161106),(1258,69519986937908557633470598),(1259,8486326530506415587462),(1260,73449401720555920811966598),(1261,846779545692643467),(1262,1058449279075721355),(1263,8892357587952331268290),(1264,9298280542513307254996),(1265,122056126636171),(1266,1094477526070509718),(1267,123709958062285),(1268,828762947153215635),(1270,1094477526070542490),(1271,1058449279075852442),(1272,1139547611231781084),(1273,1103503417425625244),(1274,73148535482366097423524041),(1275,12618090910408166268950),(1276,4908922547125590342974219367317698),(1277,1094477526137757862),(1278,123707608735891),(1279,136905573990569),(1282,1094498968359362743),(1283,9334903784443359903912),(1284,1071983718934585510),(1285,9187491980683735875734),(1286,70730351792736862400512194),(1287,136904768422005),(1288,37782916796574629366071325),(1289,120409141239986),(1290,122607761252435),(1291,1508759207657799760),(1292,13356005721448725102666),(1293,9187564047074940551344),(1294,29319698144468883111936022),(1295,3948044635120968810538),(1296,134702725243050),(1298,29319845736440270149648410),(1299,84672462856331),(1300,8929061901822569136274),(1301,3579064711052293357600),(1302,1540287703315832914),(1303,8929264565456209068167),(1304,1121529911972389045),(1305,136905573728345),(1306,71939646596776410427867330),(1307,8966176068551893532811),(1308,1139539913106481325),(1309,8892402627248079167657),(1310,12987052816778924392473),(1311,1121530462130856089),(1312,133056947904739),(1313,95667176087633),(1314,1071983718195601507),(1315,842273746773524627),(1316,846779546565255322),(1317,842273747780214938),(1318,7261357683376656222094747609677830),(1319,1121523315305275561),(1320,8781695141208057634985),(1321,9335174030111171870889),(1322,6899906540717149864070),(1323,29319845736440269612777498),(1324,73450914385104509913620614),(1325,69521425955105635693035714),(1326,123709958094929),(1327,119311374540951),(1328,122059415044235),(1329,999917878962176135),(1330,12618090917005437370455),(1332,8966176069101918019757),(1333,109413756493959),(1334,1121523865061089449),(1335,1080992568866226350),(1336,71937949244090909535092874),(1337,73450729886136926427529384),(1338,15772475614),(1340,1139544862318100653),(1341,2974049),(1342,1094478076094898330),(1343,1121529911972421813),(1344,1013431976446206151),(1345,71939757254709658328088714),(1346,1121530462131069129),(1347,14020088512500852293692),(1348,8265136760399987286172),(1349,8966117537701804040339),(1350,8966117537701803770003),(1351,1094477525197996179),(1352,4169450606599229603872),(1353,12987052816778589241376),(1354,1089990971155439762),(1355,3039575),(1356,1080994218402029740),(1357,73449401725068866288173190),(1358,122058072866963),(1359,27808651550416138681237526),(1360,1116988371072901145),(1361,1139547609419415733),(1362,9039931538342447481026),(1363,32342566118351713927315536),(1364,2974031),(1365,1135041812513890484),(1366,8929061902373466046630),(1367,122058072858766),(1368,1630397080600928354),(1369,963865984279191577),(1370,950366185211486346),(1371,999917325112164487),(1372,6973711533054597242971),(1373,846779546028163211),(1374,1098993770014589042),(1375,1058448728716075162),(1376,1508738864276439072),(1377,873792346357121158),(1378,8966189605742276329642),(1379,1558304301117038618),(1380,1585320401322639377),(1381,73450656099157882072006791),(1382,1058448728715903115),(1383,6715412076178099019792),(1384,8412728729037172129949),(1385,999919527894007995),(1386,851283146058317978),(1387,819754099772031110),(1389,29319808829438021958082586),(1390,1094478076094660755),(1391,133605831155925),(1392,8892402596458196713614),(1393,981904030141407378),(1394,1139544860908757171),(1395,8892402596457726746766),(1396,123707608768654),(1397,1630361895557619754),(1398,1914088672081961002),(1399,3579064707753489727505),(1400,29319845736440270149992480),(1401,9335043396029929128083),(1402,36574175471422335722242073),(1403,1139531664621707437),(1404,999917878961684615),(1405,8781690607368437842089),(1406,103366643761299),(1407,5030634340744122614717987021234376),(1408,35063091983885843059892262),(1409,67103352950434546278785162),(1410,873796744135172234),(1411,76473708761179824573505709),(1412,1135011021960085660),(1413,1135011021960126620),(1414,6899906535768877908119),(1415,599230082440861471039386992786),(1416,873796744135131270),(1417,71939720181062681064857742),(1418,8486502191235264069775),(1419,8486502191235264069766),(1420,73146911988719982226849931),(1421,1040432681274695830),(1422,71938244391981243870298246),(1423,122060220350611),(1424,8781690629910171271334),(1425,73148203422956721666179218),(1426,76473561110659443088392348),(1427,1139540460714762419),(1428,1049460773398061206),(1429,1071983720074961031),(1430,999919527960666254),(1431,963870935705796694),(1432,873799495061913738),(1433,9187564047074940698790),(1434,1139531665762648237),(1435,703177750965524787600633831443),(1436,13651113095330943262770),(1437,9335174031210079281335),(1438,1504258906229702670),(1439,1657386792259026961),(1440,1008885488952279121),(1441,122058341326998),(1442,12987070831177165439005),(1443,1085496717980573866),(1444,7932933217693809836183),(1445,120409141239978),(1446,1017928977057431666),(1447,120409074057386),(1448,122057535963271),(1449,122057535987847),(1451,71939498793112749145948328),(1452,299616249703458678613349761050),(1453,227062506455054),(1454,284755528881373903497283764250),(1455,1026922981702860968),(1456,133606032490710),(1457,103366643761291),(1458,589318098538910361980834758811),(1459,71938244450550581296488618),(1462,1085464278964977830),(1463,122056999092359),(1465,32342344752886790299533329),(1466,873797845257437327),(1467,824250001677009043),(1468,8892204438074592379026),(1470,460566591502090734002978799754),(1471,71939609680763666593792134),(1472,16040247438),(1473,14698102934),(1474,8966189605742276296870),(1476,1071958427885191337),(1479,43223046091354514336776209),(1480,76473487157030168680571050),(1481,43223046091353960621514769),(1482,995415378779332754),(1483,63777736868691659132715155),(1484,8781492448434943377550),(1485,1139539913509036205),(1486,3800466176732372803598),(1487,8228085592932516765710)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1872407,get4 s1872407 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1872407 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x29405a81ff04e9 0x154062879f0eee 0x940fd8065048a 0x42c0dd8948816b) (w 0x9f41438025016a 0x1541228281050a 0x9d2012c06503f6 0x42c14a816116de)) (q (w 0x314248892300aa 0x9f62488b52816b 0x29413a81ff0a9d 0x2d43cf827d1296) (w 0x7ec02a80250922 0x960328245018a 0x29413a818f0615 0x29c1f383e1062a))) (q (q (w 0x7ee24880d71296 0x181a13ec3770935 0x9d40fd89d709be 0x252c05383e7014a) (w 0x1d420fdc0d70922 0x166a143c72d028e 0xbb41c344df8072 0x20ec1fe87348a9f)) (q (w 0x12442f581fa8b3f 0xde41fd41fb81ae 0x205e2b086068bd7 0x257247ec2f50bd5) (w 0x7ec09d491b8ab2 0x1e7a0fdc0d70922 0x124406b81fb16a2 0x1f141fc870683f7)))) (q (q (q (w 0x11443a8495d8f9a 0x14fc2be497f8fbe 0x185434f8392934b 0x185619583628727) (w 0x2c7a0fdc1fb0f75 0x6a34fc4910216 0x26a603d807700f2 0xcac24b8a7b0a31)) (q (w 0x1ec0a049eb88a2 0x1244501c0d51403 0x62e0c586829447 0x42c248894b1249) (w 0x29de0c6827494cf 0x249253dc07b1199 0x29ec09f813d01aa 0x4fa06ac69f0922))) (q (q (w 0x106624880d70832 0x4ea56cc55f06a9 0x35c20c8b1f821e 0x1066248869f01aa) (w 0x2dbc4a54b5183f6 0x99414f810f0216 0x1e7406b81fb0922 0x2c3c0744b5596a2)) (q (w 0x43c089894b005a 0x291c4f284910276 0x2d443ce80d716aa 0x35c248813f03f6) (w 0x252a074cb510f3a 0x9d25aac051005a 0x43c14a894b1376 0x35c1f38b55115a))))) (q (q (q (q (w 0x106a5aac69f0922 0x1e7411e8b9712de 0x35c0858a47034a 0x2d443ce80e916aa) (w 0x15742734b6983f6 0x35c248813a96d7 0x181a5b8cb510f3a 0x9740e9859b0a46)) (q (w 0x2dee012828d02ea 0x10ec20d81c30d7d 0xec41d28b7b04fe 0x64c0d2803307ca) (w 0x44c14a894b04ea 0x2d545b48b71021e 0x12443ce80d701d2 0xda2074cb5103f6))) (q (q (w 0x117c41e41fb8f2e 0xa723b5c76b0eb2 0x1e5e087813d00a2 0x2d462ab85590d7d) (w 0x2d5625289e70909 0x2c1609e8b050535 0x28725b4c5b50bf9 0x222c4fb4b7185f6)) (q (w 0x2dee17d87ca9117 0x2c120c5c18b0861 0x25dc07347978f2e 0xd742a8497781de) (w 0x39c12f8426960b 0xa4c10780270306 0x30c09b82451336 0x1e745a9860500f6)))) (q (q (q (w 0x39c12b829884bf 0x14720fbc02703ee 0x266e1958b73159e 0x83c01381f712ed) (w 0x2c4cd87cd0392 0x4dc0788605048a 0x52c5a9848f0f86 0x30c45c87c50e9e)) (q (w 0x7de12f879d00f6 0x2b8c13186fb1579 0x39c3e5832b07d2 0x6443e6842701de) (w 0x6ec14a80270306 0x7dc5b2820d0392 0x3c43e187c104be 0x4dc302848f0922))) (q (q (w 0x1cac061824516a6 0x3c005879d00f6 0x1f145c987c28307 0x1c1c4fe848f0292) (w 0x1e403b88cd0ee6 0x71c47941f78f3a 0x4dc30280bf0416 0x97e492879d027a)) (q (w 0x39c0758afb12f1 0x2a3c56c809d07ae 0x181424781c9053e 0x7dc3b980bf0f9a) (w 0x97c03c8077119a 0x7de3ce892500ca 0x27456b81ad01cd 0x2fc0f4829f04aa)))))) (q (q (q (q (q (w 0x1e740fc88cd15fa 0x1b9a032c92500ca 0xa7414f81a304aa 0x2e6447981c7041e) (w 0x4f409b8605017e 0x249439581f700ca 0x1e743df87c90e9e 0x2d8437340658306)) (q (w 0x82c10782550346 0x2c6414e829f1732 0x4f4302848f0922 0x1e7400a810f038e) (w 0x42c05f81368307 0x7de0b1829e835b 0x1f2a12fc2fb0bd5 0x139c38387c1173a))) (q (q (w 0xec3e281a7036a 0x3ac19183e90d0a 0x27f4058860501ce 0x91434f890b017e) (w 0x1ec03280690e56 0x1e7453d879d00ee 0x60c06188f28077 0xec07e81ad026e)) (q (w 0x231a01dc0650e56 0x1f442248065942a 0xa6c12b823b0252 0xec1f880fd0556) (w 0x139c5bd8a1c8163 0x8740d7870706f2 0x1f041f880b1084e 0xc4017820d02a2)))) (q (q (q (w 0x181405b80db1732 0x2ba409e81370f8a 0x3743ce80d514f6 0x2b62058c0fd0076) (w 0x2043e140bf8392 0x1a2c49787cb0f82 0xde40d7849909ce 0x1fc2478605045a)) (q (w 0x60e24587c5029e 0x285425585a10fa1 0xfc446389eb0716 0x1f1424787c10f86) (w 0xfc403241a78916 0x122c3e287c10fa2 0x87c11d86e680cb 0x11440c18065034e))) (q (q (w 0x123c0a787c90f86 0x6dc106848b0f8a 0x29ec10781c90f9a 0x2b2c0d341838c0a) (w 0x1c1c228821d00ca 0x60c0a387c90f86 0x6dc0e487cd0e9e 0xc4017820d041e)) (q (w 0x36c5cc87c5001e 0x1814245848f016e 0x35453d813d026e 0x2c401d80dd0f3a) (w 0x5f426987ca81b7 0x14bc10784ab0966 0x1a843e682f70392 0x220c21883270656))))) (q (q (q (q (w 0xe3434587d111ae 0x289424b8a150722 0x122c3e283f108a2 0x5143e387710c0a) (w 0x6b62af86bc8307 0x1f0c00e81830c0d 0x3c406a87c10226 0x8b63ce89250076)) (q (w 0xf3c1b585750f89 0x234c476836310f6 0xcac21886830d02 0x15843e787cb05f6) (w 0x1f3405b822d0ab6 0x60c09f802f035a 0x1f0408987c3003a 0x249401d80f101aa))) (q (q (w 0x23dc040422d8f3a 0x181c2b087cb05f6 0x129425383e906d6 0x8b422484510f8a) (w 0x2dc01781ad0f9a 0x1f0c00e8183027e 0x3c401d89250f82 0x1d3c3ce80d50226)) (q (w 0x36c058879d14f6 0x3560e4852e8163 0x1f0a06dc5a30a71 0x1f340a381a708a2) (w 0x1d3c247848b0f8a 0x6dc05b869f0076 0x4dc050829f0392 0x1e74058810b027a)))) (q (q (q (w 0x126446186c0828f 0x1f141bc814f00ca 0x112408141838916 0x16840a880648207) (w 0x8741068185096a 0x1f5408181830e0e 0xacc15587c5084e 0xa7c0e48341028e)) (q (w 0x28c0508b990536 0x1814245848f016e 0xec3ce813d026e 0x1a7c08580110032) (w 0x2ae44ae40658162 0x123c3e2814f0f86 0x1f0a081c7070916 0x181a0a3c14f171e))) (q (q (w 0xa7c0e482030206 0x2c4085803b0536 0x1e74032807700d2 0xb9c17484848207) (w 0x17cc29889268307 0xa741b282a1064e 0x1a340e4892f1202 0x51c24c87cd0d16)) (q (w 0x1f0c03487d5089e 0x1dc383814f06f2 0x2dac5ad868a828f 0x2bec22881af0932) (w 0xacc00b874f030a 0xa7426083d70562 0x1f0c00881c915b2 0x1144579874e834f))))))) (q (q (q (q (q (q (w 0x69c3e68b8f0892 0x1f0c1bc814f028e 0x1814245848f0f8a 0x28404e82430276) (w 0xec38381030472 0x1dc03480b10216 0x212a01dc79d00ca 0x2c142ff40658ed6)) (q (w 0xdac2ba40b18bfa 0xe041c282f28207 0xa4017820c828f 0x9bc5888605029f) (w 0x11a423f41a784e6 0xefc23c835711c6 0x178c190867c845b 0xba42a742398bc2))) (q (q (w 0x79c0f68208848b 0x1440ea42638c0a 0x5bc5c481d5841a 0xd8a1a0c1ab034a) (w 0x13f21c0c3cb11ea 0x11a617482e113be 0x12d629f88a11321 0x180227ec5050b09)) (q (w 0x15f2116c5fd045a 0x17f229cc4fb0ab2 0x1b4c265454f8a7e 0x17ae28184e28aeb) (w 0xbca307c6430c1d 0xadc30146438a02 0xe3c54f467d88f2 0x1b064af87a88d7b)))) (q (q (q (w 0x1cb2369c02501d5 0x1a223a7c7ed07ee 0x181a3b5c72707ee 0x63401a47718ab6) (w 0x2cc201ac07b01a6 0xfdc39b477382be 0xfc442447bf87de 0x1cca3dfc7bf0e8a)) (q (w 0x2a723e2c81b07fa 0x2a923e3c0cd16ee 0x12a44f384a5063a 0x2a412447c98916) (w 0xe223e5c2590b2a 0x12841c4c2e905da 0x1efc3e288288f9b 0x1f1612c826e8f7f))) (q (q (w 0x25023e7c94b1191 0xcd421f47d58ac2 0xfc439f443f88c6 0x2a44a548499086) (w 0x288c1f0827100f2 0x212e06b8491115a 0xf92450c0510411 0x228410648c38616)) (q (w 0x27dc54b858e9143 0x42c3e748c7871e 0x233606b88ad021e 0xc5e1ef83170bcd) (w 0x254a47bc0cd12b1 0x43c55d494180f2 0xfa42f387be92a7 0x3ac25b827092bb))))) (q (q (q (q (w 0xfa41f88731004a 0x1144502880f126e 0x19bc17d82d305ca 0x57c3c381651192) (w 0x42c24584910ca2 0x3c407e810f123a 0xec09b813f031e 0x12b444e843281d7)) (q (w 0x2fc404489d8656 0x19441c782fb113a 0x2494502818f101e 0x57c0b288c905a6) (w 0x43c48e810b14ce 0x24960be80f10226 0xbc426184210bbd 0x2c424afc2eb098e))) (q (q (w 0x25de14d829d038e 0xe225cc2d50971 0x7b4257403985aa 0x25e61698ab4895f) (w 0x249a1eac3d50f29 0x15640ef47958abe 0x249e06b8b2e83bf 0x1b7a456c4911159)) (q (w 0x5c37346df85a2 0x26462478b2c8dcf 0x1e3a4cdc56115f5 0x5dc58340c38186) (w 0x26962ab89a48f1f 0x29da21fc487087d 0xbac43f49e781b2 0xc5e205831690ff)))) (q (q (q (w 0x16b2205c8e91419 0x2c51745ad92a2 0x16c625f85b093d7 0x6e2201c4910805) (w 0x130c3e441b982b2 0x8e64ab82388f93 0x13d233ec1770cf9 0x23a44fc44bd897a)) (q (w 0x14a402c833c89eb 0x5ec37349f98a4e 0x233624888cc8dcf 0x2d7a29ec55d0a79) (w 0x17242cd4a0d8fc6 0xa445745c98de6 0x28561c78ada915f 0x260a511c5611209))) (q (q (w 0x1584478498380d2 0x504004819c945f 0x1c141bc87a8833b 0xde43904a678ab6) (w 0x29de1bc86fe8e43 0xcf211ac0cd0469 0xcac3764a7b86a2 0x2a962278b58951f)) (q (w 0x2c5a55ac2410b41 0x3a4138894b0152 0x130c262857c9573 0x63c0c08954957b) (w 0xa413949558ab6 0x2b3e07c8a9c9597 0x168211cc18f0471 0x90413a4ad7814e)))))) (q (q (q (q (q (w 0x8e41394ad9819a 0x2bce1c7889c8473 0x220257dc9091661 0x23f449f488180aa) (w 0x138c4d9850e91fb 0x2c1e0668160960b 0x197a12fc25f0e3d 0x1541034b1980f6)) (q (w 0x13b44b583ce965b 0xddc5b8496b85f6 0x29762248a5c965f 0x2a7211ac235002d) (w 0x22e24f4c0cd13d2 0x124455c4b5980ee 0x2d6e062813a9573 0x14a42938059039d))) (q (q (w 0x2d7e31c817e839f 0x1e9a5b0c4db0b35 0x13ec2f04b6583ba 0x2cc40c6815e96e7) (w 0x295e2288a5696ef 0x2dee06680d31639 0x4fa5c3c0d30035 0x9641384b8b80ee)) (q (w 0x5c58e4b8d8bc2 0x634069826c971f 0x2e4e2af852a84db 0x248a5bfcb7f09d1) (w 0x3c46489270922 0x2e5e17d88609247 0x9c25cec37916e1 0x6fc5b64ba181d2)))) (q (q (q (w 0xc96192803c9747 0x1e6a5d2c4870885 0xa6a552c655154a 0x1bd414d4ba7813e) (w 0x2eae06582709753 0x16222e3c23f0b8d 0x171453c4bad871e 0x117c4464baf8a9a)) (q (w 0x11d44e04bb187fa 0x29cc0d189fa9767 0x81c132829894e7 0x4c00b8164976b) (w 0x1b9a5dbc4c1001a 0x5c0af4bb98466 0x2ef61da857e9777 0x174a5dfc37b0e39))) (q (q (w 0xfdc4b545d389da 0x7242af8b669783 0xb44171855496cf 0xe6453142e385aa) (w 0x26bc4be89b48aab 0x298e2ad844492fb 0xa7c14e82af1771 0xaac11982969787)) (q (w 0x14ac520852c852f 0x2f1611f82989483 0x8fc4fd802f04e1 0x61c5dc8270978f) (w 0x1e5425c402f805e 0x17162e285fc9793 0x2c42e28a990a41 0x2b2a5e5c25d1533))))) (q (q (q (q (w 0x8cc2bf4acb8056 0x634107457f847e 0xa5e0828296979b 0x25f25e7c1e91141) (w 0x59c5af4bd186f6 0x10261c7840896bf 0x9ba5e9c0d104e1 0x23bc4fb4bd5831e)) (q (w 0x9cc0c48bb897af 0x36c2f84bd984e2 0xbec26940db885e 0x8c617d823097b7) (w 0x2f762f08aab0bcd 0x2eda5efc0d71635 0x2eda5f0c8951712 0xa6a5f1c27f0506))) (q (q (w 0xf6c2b54be5855a 0x15402c865887b7 0x33406987268cb3 0x4c00b872697cf) (w 0x2fa639d800d0e76 0x5825f5c1bb15f9 0x5ec5f6c017001a 0x9d4138825b034a)) (q (w 0x1026256840897df 0x1782507c4eb141d 0x2a3c3ed4bf18b6a 0x1f9c3f587e50fba) (w 0x2fce19586fa951f 0x1e124c6c5571319 0x2fd6337878708a2 0x4c00b800d0ca1)))) (q (q (q (w 0x5c308484d909a 0x2fde03d820e8c23 0x177a519c5a31465 0x16b25fcc4c70986) (w 0x2fee16a82d305ca 0x2dda5fec23f0b39 0x74a5ffc94111ee 0x1112600c0390a46)) (q (w 0x5d44e2444580ee 0x300e0c78262938b 0x4ea602c48b0279 0x2ab23cbc0fd0f2e) (w 0x16bc1c94c078b0e 0xc4c04643938b4a 0x173c24a45af89c2 0x183e307815a8b9f))) (q (q (w 0x4f2604c1bf17c5 0x2cac1844c0b80ee 0x278a606c9b309d2 0x944814c0f81f6) (w 0x30460ff80ea9207 0x17aa609c0251389 0x85c59f45eb830a 0x168437983a0967f)) (q (w 0x240433f80da982b 0x2f4622d8bd081b7 0x110260bc17d0d35 0x104c0a34c19890e) (w 0x17fa209c4a5094e 0x26941a04c1b8b6a 0x223a60ec1b30ab6 0x113c2f84c1f86ee)))))))) (q (q (q (q (q (q (q (w 0x12a423a89c29843 0x155c2c04c23894e 0xc744714c258a7e 0x238c2524c27882e) (w 0x30ae2ee84a49853 0x30b65b584b909c9 0x30be0f181ed0a55 0x9bc450814f1621)) (q (w 0x17f20a7c18f1636 0x87c60e4c3184b6 0x30c612e8c30983b 0x163a0d3c8a1034d) (w 0x3044644c33895a 0x29460d98a50986b 0x9ba4c7c237131d 0x15f261bc25504b6))) (q (q (w 0x6045564c398366 0x30f61c288c09877 0x276a61fcb0b0539 0x4c4e749db838e) (w 0x2ee40bd8017001a 0xa7c0f282ba939f 0xe2c5fe4c418536 0x31160f3829c9887)) (q (w 0xb2c1e84c4783e2 0x15242954c49858e 0x7c40f485388a93 0xfb41b98a1c9897) (w 0x70c2a4437385ee 0x28ce519858c989b 0x2b2424b83ef0e3d 0x1da453b8a929593)))) (q (q (q (w 0x21dc3908a9294ef 0x1c865648a7708be 0x21de1bc83770e35 0x15fa53bc50309cd) (w 0xc842104a93877e 0x2b262f185e10772 0x8323e9c7d30e55 0x832627c21d0302)) (q (w 0x2fb2628c1810d92 0x1b9a5f6c17b0026 0xa62111c223044a 0x215c30842259752) (w 0x2edc5f685288c23 0xac44f74ba98c0a 0x31161588c4493df 0x1712629cbd907ad))) (q (q (w 0xa6c373823f188a 0x11fc475481f903e 0x207a622c2ef05e2 0x1eba40fc16f0562) (w 0x31563d387b514ca 0x2ab262bc4910f49 0x13ec2f34c598312 0xb5416784e098b7)) (q (w 0x311c0e1852898bb 0xef425b4c5f8c0a 0x2f92073c0ef01ce 0x39a077c0131772) (w 0x3242df8273004e 0x39e004830a804f 0x178a1dec2b114d1 0x69427145bf8afe))))) (q (q (q (q (w 0x2522534c6050366 0x256c07e810f004e 0x25846298986804f 0x54c1f183f90f62) (w 0x1440298705053a 0x1a4565894900de 0x1e9c11f8027026e 0x123c062895b04e2)) (q (w 0x1e7c3d680250f3a 0x182c30f40278c0a 0x183431480f687f3 0x303204bc0970c1b) (w 0x54c37f461f8c0a 0x2c9c2e246298296 0x2c9e17d8652930f 0x8c649788ef0461))) (q (q (w 0x303600a80190ca1 0xade15b82b51419 0x197a513c0fb144d 0x314e009800d002e) (w 0x25d2630c3530c01 0x14a24bac2fb095a 0x9c3d44c6383e2 0x10de21b8600804f)) (q (w 0x2fb2632caa91431 0x5c60a4c6783c6 0x174c3f64c698dce 0x30522e9c7e50fd2) (w 0x12446344c6b8dce 0x9ca634cbb7091e 0x2b242ff4c6d818a 0x5c5db8c6a98df)))) (q (q (q (w 0x4c006878498d7 0x214c6294c71802e 0x31c64188c7098a7 0x2a8a639c3fd0fd9) (w 0x2740594c7584fe 0x31ce639872c98ef 0xa7263cc3f10e79 0xf040594c7b81fa)) (q (w 0x24aa059c1250256 0x1424210412b8dce 0xf065f8890d15be 0x73e2ab853f039d) (w 0x2c5a284c02913c9 0x31f613983e70066 0x31fe06880d902c9 0x2eea62cc17118b1))) (q (q (w 0x2eee009817b001a 0x16d448683d50b31 0xf9c18a84289903 0x25fc3ee43e787c2) (w 0xc41ec868492ff 0x6240d784e287b3 0x32160e687729907 0x20da643c0090231)) (q (w 0x21244114c89935e 0x1cb41f887da9093 0x1c8c1f887569917 0x7765b081dc991b) (w 0x2d863b981931661 0x462647c0d7027d 0xc7c01e4c91809e 0x2ec201ec0830112)))))) (q (q (q (q (q (w 0x1fac3f687510b4a 0x226143872d0fde 0x15520dac1b50649 0x35c5d04287891a) (w 0xc960628be6863f 0x2b12246c5591475 0xacc15b45558aba 0x11a61758468856f)) (q (w 0x2332491c0151245 0x158445e48cd878a 0x230624588c0917b 0x3142222c55b0889) (w 0x9fc5c64a3b8c0a 0x2e360508ba6958b 0x2f821edc23307b5 0x15840a74ba18072))) (q (q (w 0x69e30281a6829f 0x2ae240fc175103d 0x5d45d74ab981ae 0x18c60ac8630974f) (w 0x2fba1c9c15d0725 0x644914baf83ca 0xe4e25f83929247 0x32125d8c0530cad)) (q (w 0x34c58342e385c6 0xecc1768552960f 0x2ec42a9c33f0746 0x2ec458381f697c3) (w 0x4f409d8a9d0052 0x2c3a0fbc113134e 0x2fb2457c8af005a 0x2d7432a4b0f83ce)))) (q (q (q (w 0x124c48e8bf51192 0x120a5aec10f01e2 0x12b43284be789da 0x2c540ce8b1697df) (w 0x27a4565894a833b 0x35c09d813f009e 0x31460088bb097eb 0x231a642c4650941)) (q (w 0xcf45204c93895a 0x1d3e3a787da992b 0x325e3ee845b0ea1 0x20ca64cca4110cd) (w 0x326e1e789f705f6 0x2dfa64ecc490fe1 0x34009801702be 0xfdc39f4c9f82f6))) (q (q (w 0x8f40b14ca19046 0x63c2b08b049947 0x1c245f387de960b 0x1f7a5f3c7e90fca) (w 0x191a652c7db07de 0x25140a74007800e 0x14a2323c18f0ac2 0x1dc43cf4ca78abe)) (q (w 0x32ae1d98a5a9953 0x2ddc0c680791199 0xc7c074823d04e6 0x32b61e2892301ae) (w 0x32be16782e51161 0x46261dc1711875 0xbca319c13b0c66 0x1bbc2d648bb9176))))) (q (q (q (q (w 0x32ce3128ac69963 0x822593c4ad164d 0x32943f641d583aa 0x2f4e11e8bd2994b) (w 0x2fb25fac0e917e9 0x82435d8cb58376 0x32de11e82651142 0x32be17082d3195d)) (q (w 0xf9a65cc1811141 0x904068859d0776 0x1c9a1ddc39b1516 0x42c54e43e784f6) (w 0x32f60668a469977 0x26a25aec0fd16b9 0x5443934cbf82a6 0x32fc09e810f1983))) (q (q (w 0x5443964cc39976 0x27ec1008a20998b 0xe426f85c70b92 0x1722100cbfb047e) (w 0x8fc51b86bf07b6 0x8fc4ea89e487b7 0x288613d8c1e89bf 0x275a663c7e50e5a)) (q (w 0x1672664c23d01a2 0x23dc4a44ccb877e 0x3140128b1f199b 0x31465f813e963f) (w 0x333e012895b197f 0x1dca668c0cb0f9d 0x2fee5fd81650b8e 0x265622789951841)))) (q (q (q (w 0x2f9e384821717cd 0x275611e89d5148d 0x1ebc39481511441 0x17e42214a21963e) (w 0x1afc02c856b182a 0x2c7e51b829b053e 0x308614e82b101dd 0x2422669c4511115)) (q (w 0x307c3284cd5821e 0x4ea1f3c72707ce 0x32ec1f34cd78216 0x85c24143e799aa) (w 0x2e2c328801b09da 0x9406288f71242 0x248446443e787ce 0x1efc01280c511ee))) (q (q (w 0x32ee656849307de 0x32ec1f38ccf1985 0x2e2c5f343e79442 0x1e7c2498cc7018a) (w 0x85c1be4a2187ce 0x3144258b8b0e12 0xfa46398ca5004a 0x3e43a8437d8926)) (q (w 0x33140a58b5b197e 0xf9c3cf837d1442 0x33466a865e86fb 0x248466b865e87cf) (w 0xdf43f487b307ce 0xf9e11f8b1e86fb 0x3be61081c101dd 0x5821f3c01107cd))))))) (q (q (q (q (q (q (w 0x212e14e829b047a 0x19ba510c0cb1869 0x43c58fc10b01fa 0x43c085865e9717) (w 0x30865ad872697cf 0xfa41f783e10fb5 0x434493894a986b 0x27c5108726821b)) (q (w 0x3ec06287229297 0x28860a8814b027e 0x1c9a639c3950b39 0x8f414f4cbb99a2) (w 0x58414f4cc38392 0x5b406e828c998f 0x32bc65d877302d2 0x5446104caf878a))) (q (q (w 0x333e159884a9843 0x2cf265fccbf1981 0xdf43db49319262 0x3143df8b2e9983) (w 0x32b44908829016e 0xdf443788630926 0x1dc12f486f9982 0x940a087bf00d2)) (q (w 0x32b447b80cd1052 0x218c43786890926 0x22b212fccc106fa 0xe742d0482980f2) (w 0x97c3f648638482 0xf9c1ed425f86fa 0xdf443787ec9983 0x21bc085868890df)))) (q (q (q (w 0xdf43f6825f06fa 0x42c087868884bf 0x2b3c607868890df 0x52c0a987690e3e) (w 0x315212fc37d04be 0x1b043d2849711fe 0x11443a6437d8926 0x2424660837d0f4e)) (q (w 0xbec1958aee86fb 0x1b043d887a50e0a 0x4b2360c4930f5e 0xe1c2bd412d8786) (w 0xbac17784c3098a 0xa5c4ce821b0026 0x156c0e380791282 0x97c1be8c0f0d82))) (q (q (w 0xe1e12f851b0926 0x267414b821b18e1 0x156c0e380791282 0x97c1be83870f4e) (w 0xba41d888c2852f 0x137c58a837d874a 0x44456882901ae 0x1c45314297852e)) (q (w 0x252406689d480e3 0x1b061c78c32870f 0x97c3b88297070d 0x14bc1688162852f) (w 0xe1e66181c9053e 0x1c7e4fb8b97079d 0x35c1bec37d162d 0x1dc414b879e8ed3))))) (q (q (q (q (w 0x87c65c429784be 0x26340f28ba69187 0xaf444641cf839e 0x1fbc2d2844f132a) (w 0x228c19e42bd8fd6 0x22362ad853f0a4e 0x223419ec3530679 0x604104488d8a4e)) (q (w 0x97a451c55b043e 0x4432b49419952 0x269c5a5884b00b2 0x212e55d884a932b) (w 0x298e00883390cad 0x7de0fb80d70275 0xa5a55dc1631391 0x2a41db41f783ee))) (q (q (w 0x2b9612c8ae4876f 0x97c3b881f70f3d 0xc5418c80ec83ef 0xc661ed8bfa81db) (w 0x247c38480b71739 0x1f943bb805900e2 0x1e7c12f83190fb6 0xe6418c87db07de)) (q (w 0x7dc2208443073a 0x50c5fe43db852e 0x8fc18c829b073a 0xa5c0fb83db0f3e) (w 0xf9a1cec25f0ee2 0x27b428d89c90cb2 0xe7412f879f047e 0x97c3b8829703ee)))) (q (q (q (w 0x232214bc10f03ef 0x3c40858785154a 0xe740858cae873b 0xa5e0fb8493052e) (w 0xaf614b82bd0fb9 0xaf41f787690fb5 0x30d21cec2970022 0x1f6c65d894b014e)) (q (w 0xe7415e83ef07fa 0x26aa14bc1f7052e 0xe7608982bd8222 0xa5a086c1110219) (w 0x2d7214bc1f7073a 0x7dc249810f195e 0x23221cec1f70216 0x124c08783db995e))) (q (q (w 0x42c1ce83ef03ee 0xe760fb811303ee 0x1543cf80711345 0xe7412f81f70232) (w 0x1c61ce81f711ba 0x1fac3ee8a150ea1 0x27c58b43e78fb6 0x3c407c83e7014e)) (q (w 0x1c404f80a7186a 0x2232038c39d03ee 0x155c29f81cf130a 0xa5c1eb81f700e2) (w 0x7da038c39d04be 0x1c61ce8071057a 0x32ba086c3c50219 0x1bcc05383a1021e)))))) (q (q (q (q (q (w 0x7dc249823f140a 0x1c64a086bf00e2 0x7da0e7c0a515ad 0x1dc43cf80710226) (w 0x146c12f407184be 0xee452d407180e2 0x54c0a886fc83ef 0x308406289e3052f)) (q (w 0xe760388a9d0276 0xf9e087814b163d 0x1e7a027c04f1441 0xf9e038839d07ce) (w 0x18a21fec6ef08f9 0x27c07c813f00ee 0x1c41ce804f197e 0x1dc43db804f87ce))) (q (q (w 0x6ac65a407184be 0xf9212fc20d041e 0x2c457439d8066 0x1bce0e3829e87cf) (w 0x2c5a3b4c3351749 0x16ec639488d81ae 0x16de2db86c48b77 0x22be120839b0b41)) (q (w 0x195e00881170cad 0xf7a19ac3350879 0xa32167c2d3059e 0x58c3b98275018a) (w 0x5a60b6816902be 0x15ea0b6c27b0c2d 0x1da221ec4c3098a 0x31fc070457b8222)))) (q (q (q (w 0x102a070c4b902ca 0x43c48a4335866a 0x1bf2205c8cd047e 0x53437f46178292) (w 0x33c54646ff828a 0x185e30b8722819f 0x21404581eb00cd 0x22e15489ae80cf)) (q (w 0x1da63848b3f0fd1 0x1f9c3f4808b0fdd 0xe541e947738ea2 0x5821cac4070f12) (w 0x14fc4fc43d3839a 0x185e37f86168f13 0x237639681450ea1 0x20d219dc3530675))) (q (q (w 0xa41f249159912 0xf941858941805a 0x1d624a5c0d7115a 0x1dda4d5c735028a) (w 0x4ec51380c301f2 0x33140a980c70e12 0x31e46a8ad08187 0x1a543bd8cab0909)) (q (w 0x121234ac1830912 0x14f4259835d0dde 0xb9c174847c9393 0x1cdc0a6871293c7) (w 0xd741fe4297852e 0x1ba21fec53d0966 0x12ac65846e986ae 0xd4c61786e89443))))) (q (q (q (q (w 0x2a362838a6c944f 0xc2a45dc9511175 0xf940c1894b190e 0x2be4185495181ae) (w 0xe161c284a88617 0x13042e44aa58912 0x190c2ef4ad782f2 0x190e238847517f2)) (q (w 0x12443628a851845 0x2a1640b879e8d8b 0x144c44c82f51489 0x24bc35786190c2a) (w 0x14cc1bb86f10df2 0x2b4237cc32b135e 0x35c4a883e51502 0x28436349518912))) (q (q (w 0x12241f083170b42 0x35c18583e4862f 0xa145d5430b8922 0x8ae5fc822a87c3) (w 0x1b1e4d788db158d 0xf7c2ef84d50b31 0x236e24483b3077e 0x179c0ca8561129d)) (q (w 0x253e1bb8836832b 0x100a522c32b1431 0xf92201c8c10626 0x252c06b811901ce) (w 0x14fc2ab897a81cf 0xd742d9847e8233 0x2a2229ec53d0966 0x36418045b385ce)))) (q (q (q (w 0x177c5fc8c268603 0x135c1f248c18b6a 0x2d2226bc0d70c0e 0x135459283e504b6) (w 0x135c2e5892b0b76 0x16d44ff85df121a 0x172c2cd44d5819e 0x33c26a86bf01ce)) (q (w 0x1afa067c90d0b6a 0xba417385991176 0x101620288e281cf 0x12441b044d591ca) (w 0x16ee2ad879e89af 0x23962b5823f1395 0x12024a5c48916a9 0x16ec28646958d2a))) (q (q (w 0x16ee1ae82ef0ef6 0x156c4e5c8e50f39 0x16ec3bd86bf0a1a 0x127c24282ef06ba) (w 0x12240c186950772 0x12ac52245bb8902 0x1bc41c586af0b5a 0x1fa415487730d9a)) (q (w 0x1a563f387ef0ea2 0x60c24488170045 0x80447247738902 0x1dcc35f803b0c0e) (w 0x16ec34a84810912 0x243c24042018892 0xffc1ef8a5b09b2 0x60c10083b30dde))))))))) (q (q (q (q (q (q (q (q (w 0x3242100c4810912 0x4fc0ce813b0736 0x120424487bb01ae 0x12241d984ee833b) (w 0x8044e4819c87ff 0x27941ce84de833b 0xd4c3ca8022873b 0x60c240848506ba)) (q (w 0x8044e483ff033a 0x8a0cec1830902 0x1f7424081830832 0x13646584023833a) (w 0xe544a5419d87be 0x8c2408183080e 0x35c20587ce8403 0x236c2db4395878a))) (q (q (w 0x8045aa840717f2 0x8c20384890306 0x1e402d40238902 0x60e248877080b7) (w 0x80611d81bb0dcd 0x332a11dc9db1535 0x12243b843ff8766 0x10c03580968833)) (q (w 0x235c1b2842d158e 0xde424c868b125e 0x80414d40438656 0x71c5d04097853a) (w 0x32c2e38bfb138a 0x279c13a89fb01a2 0x1d2065c23f031e 0x22ac3a540758322)))) (q (q (q (w 0x64c06c89e481a3 0x15408081608403 0x2bfa240cbc514fa 0x278c23e82ef06ae) (w 0x1afc377855b0832 0x272c3cf435791f6 0x23ec35f86ef06ae 0x10660c1879e86af)) (q (w 0x12242038bf9018d 0x60e0c1879c818f 0xc2c11f80d70875 0x31c4f181830617) (w 0x23ec35f83570832 0xf5421d40c78046 0xd5e07e88c48307 0x29142f682150725))) (q (q (w 0x235c30c89990de2 0x1b3421682a70d06 0x22ea10ac5330656 0x122423884751766) (w 0x1bc42e78898854f 0x1adc35788d10d86 0x29121c9c3770a66 0xa9c3ef83931442)) (q (w 0x1fa43f682150716 0x11243f187e70fde 0x122440b42158992 0xbfc37583e4854f) (w 0x12242608bb315a2 0xa9c3ce4393854e 0x15ac0a18480854f 0xe4c15384198402))))) (q (q (q (q (w 0xe4e0808164854f 0xabc14f835b0279 0x6742cb877f0246 0x31c10a8a2f0c0e) (w 0xd5c214419d8046 0xa9c4f1819d0772 0x124401180c7042a 0x67420c879c833b)) (q (w 0x31c0118215145e 0x140417f8194833b 0x22ec5fc859115a2 0x11c423a84070c86) (w 0x25a44d741958912 0x16e07e805a842b 0xa9e2b0818514ed 0x22ac08081610531))) (q (q (w 0x17aa11dc9db0476 0x414059435b8ac2 0x40456e441982ca 0x4141c941018832) (w 0x103c53f8100820b 0xdfc260840106be 0x674517879f0efa 0x165c3bf41018046)) (q (w 0x8c517879f0202 0x62413741018922 0x1e741bfc23f17c6 0x40415782ab176e) (w 0x28bc0ce80230f3e 0xe4e3cb879e8203 0x1e740688a4f0025 0x139220cc2af0b72)))) (q (q (q (w 0xc140068b030a06 0x48c15784190012 0x1e7c2dc82ef0726 0x60c50243938922) (w 0xe4c3ce8183847e 0x404377847d0f3e 0x8c0ce8195145e 0x41c20580d08203)) (q (w 0x1f743e180cb0402 0xa9c07e80968197 0x25e418823b060a 0x1abc10484ab1561) (w 0x1bc4108818506b6 0xabc48a897d18e2 0x158404b82a10556 0x20dc1bb88350a66))) (q (q (w 0x32c0ca882d0f4e 0x1124080883d0fba 0x12a204bc0c70046 0x1f7c1b584891766) (w 0x1a0c30c88990ad2 0xcac29984ed085a 0x1fbc3f487ed0fca 0x32e22487e30fce)) (q (w 0x280a080c0fd156d 0x676248810781fa 0x8ec09183190075 0xe2c065839b033a) (w 0x1bbc01180c70b5a 0x23c2065c0970d7e 0x25c065819d8ac6 0x15ac3e140cb818e)))))) (q (q (q (q (q (w 0x1afc24487970286 0x239c1ab859e8477 0x20cc276823b105a 0x1f7441a88371076) (w 0x8c22480cb107a 0x2ca2065c097018e 0x178c2ef85cb04ce 0x1bc42f685a30b36)) (q (w 0xe2c1cd842d11ae 0x12242038ad1062e 0x10c4d4423b8892 0x11242488c8f0186) (w 0x22bc3eb87750236 0x1f7c3f3879f0f76 0x1fa419585330476 0x1afc3f187e70fde))) (q (q (w 0x1ec10189d88087 0x181c07e8ae91212 0x10c2448a6f0912 0x8c06380970196) (w 0x80e0e381608187 0x331a02dc1c700b5 0x41c02d88ab0d3e 0x11f41af833b01fa)) (q (w 0x10c06186bf0dde 0x8c06380970196 0x31c04b819d0922 0x16e101829e8087) (w 0x8fc4f384810246 0x1f7401187c3115e 0x30e04b86bf0086 0x243c4f1830b0f85)))) (q (q (q (w 0x10c06185630fba 0x31c04b86bf0196 0x10c24483608087 0x30e26b8042812f) (w 0xd4c3ca40c78f3e 0x30c3ce40cb86ba 0xc040828318820f 0x23945d98ad11516)) (q (w 0x41c11f8a7515ae 0x10c011848908e2 0x7da061c0c3018e 0x148c2e441058766) (w 0x67614d829f0556 0x14b452c89410201 0x10a452d819d0b2e 0x41407e83570c0e))) (q (q (w 0x41423e835d06a6 0xff44f180c70046 0x30e24880c30086 0x4061d983bf17f9) (w 0xf7c0e68595053d 0x4ec014831300fa 0x2ba43628c23154a 0x2b440ca848901fa)) (q (w 0x2b4446a840717f2 0x25c244840717f2 0x8c02180c30f76 0x6545fc895080fb) (w 0x101c03e8a8b0046 0x58204bc4890186 0x120409189ed146e 0x1f45458301012e))))) (q (q (q (q (w 0x12242038bf915a2 0x1f606180430046 0x25e52d85910455 0x1e7a082c557144d) (w 0x2f8c539419586c2 0x155c37481050a4e 0x416065835306ba 0x2a2c06c83d30a59)) (q (w 0x27b204bc39d012e 0x60c2918bc50246 0x278c0118607012e 0x414065835306ba) (w 0xff4083810108fa 0x8e02180c300fa 0x2f8c5e38bd305c5 0x1814293852b189a))) (q (q (w 0xd741a981050046 0x30c063810108fa 0x41c021807d07fa 0x10e1c287688047) (w 0x230203ec03b0f75 0x2edc0954097880e 0x31e2448ca88187 0x2c143f284ed0085)) (q (w 0x1fa4058816f0f3e 0x266428984ab018e 0x14c421686830c32 0xcac07385fd0716) (w 0x36624487e70fda 0x2b1c3cf80f11051 0x2a142e986e311ae 0x1cb413d80d90b46)))) (q (q (q (w 0x2a2c3bb87e70fda 0x36606384890602 0x10a082c7e30805 0x13b421686830c32) (w 0x2a1407387e50716 0x1fa408280d90bf2 0x11cc26a88e3018e 0xcac3f184490912)) (q (w 0x22c2021c7ed0fce 0x10b41dc82f50716 0x24bc46b892910f6 0x32a43f484f70d16) (w 0x1f7c0a5832b0892 0x1d4402185b30922 0x1f9c3ee807d0046 0xbfc2e88cc48087))) (q (q (w 0xc04345804f0932 0x31e1bb87ed1252 0x9ec4478a850fc9 0x31c206872d198a) (w 0x1fb465487e906ee 0x1f9c19584910fbe 0x1f74021847708f2 0x1f401184490fc6)) (q (w 0x2f141808ac28087 0x50c471840514fa 0x31e457856b098e 0x36619583a90859) (w 0x10141008a8b0729 0x8c06384c10d7e 0x2712073c04300fa 0x32bc0e98bc7016a))))))) (q (q (q (q (q (q (w 0x50c53e8bc500aa 0x1dc45a888af0ad6 0x1545e240b58c0e 0x8041ca410594fa) (w 0xf6a083c07d0086 0x15ac4f38143020a 0xf1408386bf0ac6 0x39c05a8607047e)) (q (w 0x2c5a021c07d0086 0x30445780e109b2 0x2c00883bb0736 0x1f430380e70086) (w 0x12440ca80438922 0x2a2c1808394816b 0x31c26088e3080a 0x30603e80b50046))) (q (q (w 0x35c4f28b6f09bd 0x30429e847f0196 0x2d402180230202 0x3f453e404380fa) (w 0x1f405a80430566 0x33a021c4910046 0x16641c58af107d2 0x16cc0a58a850d7e)) (q (w 0xcac2da84490ea2 0x25c3ef87dd0fce 0x24aa04bc0230086 0x140459486bf04ce) (w 0x11e4200890d0bbe 0x16d403e809708f6 0x12443f180230086 0x2eda04bc491032a)))) (q (q (q (w 0x41415682b106fe 0xe6c59d820102ca 0x9c205ac5b517fa 0xef45f1890d07aa) (w 0x8fc5fe80b50d7e 0x10c04b85b51676 0x23ca011c02300fa 0x3c00a8019140a)) (q (w 0x8c3ec82d505a6 0x2ee444a82708047 0x2e241394043939e 0x10e30280430302) (w 0x9ac0b18029041d 0xa45e64097847a 0x18145e78634816b 0x2ffc65b829e8183))) (q (q (w 0x6340c0820b0266 0x181a063c6050412 0xc9c21640cb8ae6 0xa601483e6819f) (w 0x178a041c06f0105 0x12e2070c27f0f8a 0x1d41048b7f037e 0x2dfa03ac5610432)) (q (w 0x2d404b80531792 0x2ab40f181ed0faa 0x158458d814f04de 0x1a1427240b5831e) (w 0x1c72073c503149e 0x156c5704101842e 0x4260848bc2820f 0x7b4091c5591435))))) (q (q (q (q (w 0x1ec106412b83be 0x53e01d87ea8287 0x2b320c1c079020d 0x444404195821e) (w 0x95c04e8248833b 0x7de1bb83fa83bf 0x151c61781e9086d 0x24845bb42018c0a)) (q (w 0x80e01280c512b6 0x298a11dc48b06c1 0x1b944eb4249891e 0x8f404f829e84af) (w 0x163c4538432813f 0x63411e815e8557 0x194a0afc27304e2 0x119c15d42e39136))) (q (q (w 0xc16585820685ff 0x4a185c4250d39 0xc4e0e38b99133a 0xc5e339867f0859) (w 0xf3a18cc8a506c9 0x181409e433b91fe 0x1624126860e86a7 0x2ec40b143578b1e)) (q (w 0x26540f2829f047a 0x9d21aec113091e 0x23d4532435f851e 0x63c274437f967a) (w 0xe560c680ea8727 0x27321cec32b03f5 0x93431843a98b4a 0x2fd401d43b983b6)))) (q (q (q (w 0x32cc36c43bb8922 0x19e44b643bf8b16 0xf6e1b5836287a7 0x17fa1efc38f0865) (w 0x2a5c1e843e784b6 0x4c0068b8e87f7 0x100665986b687fb 0x74e0e980590cad)) (q (w 0x3172201c1130e95 0x13d2202c4fb0ab2 0x4e437d440b88ca 0x51c25341398dda) (w 0x10661c28c28881b 0x10ba167c2cf0fe5 0x8bc078858d114e 0x23662e808c884b))) (q (q (w 0x12e20e8c1d303a1 0x24e42ac83f314a6 0x43c07741d38a0e 0x10a61c783d087e7) (w 0x8b629f88a90459 0x10de00580d31451 0xd46293835113f1 0xcf220cc48b0831)) (q (w 0x30bc51c89ef00ae 0x116c06d443b8c0a 0x9cc52f85e681b7 0x13fc2ac858288e3) (w 0x11e6245802688eb 0x238a20ac4151219 0x74a209c413187a 0x14fc30085c5083a)))))) (q (q (q (q (q (w 0xf5c27f866d02e2 0x2aac62d41d38972 0x14fc37a441d96e6 0x11ee618889512de) (w 0xecc21c80a70741 0x10e64c48b448767 0xfae1f583ed0cb5 0xdbe1ba836f0cb5)) (q (w 0xfc424d88ff13ed 0xfb650b808086eb 0x212a23ec6090795 0x12060c6880d17ce) (w 0x120415682b118a5 0x96c13844818302 0x6044298bb918a6 0x129e0c68be6890b))) (q (q (w 0xbec22d838f0739 0x2094034835d106e 0x219465680c70282 0x27b443683d7194e) (w 0x7941578765094e 0x12140ba81e903e2 0x63c42f818d101a 0x212a063c48110e2)) (q (w 0x2f9c063880d031a 0xd7613980c7831a 0x8245c481e918a5 0x1814490439d84b6) (w 0xd740e380c7073a 0x291c58c435d92a6 0x7a40f28207073b 0x96c1ae80c718a6)))) (q (q (q (w 0x31c1ce88ca8903 0xcac09c439d86ba 0x12041af839c8273 0xd74406815f018e) (w 0xcac25682aa86bf 0x6b442f80f110ca 0x197c03d87d50282 0xe3c1ae822f047a)) (q (w 0x20941af8b4b106e 0x31c4f2886d195a 0x197c3028bf68557 0x31c13a823d0556) (w 0x1ec12f42ab86ba 0x291c13a865f0466 0x31c429860504e6 0x280432f435f86ba))) (q (q (w 0xd7c1ae823d052a 0x31e06382ab04ea 0xaae2b08b2b0fa9 0x34c32f8be70de5) (w 0x99c1aec0c7019a 0x181457d435f818e 0x31c135835f101a 0x25a148c35d0522)) (q (w 0x9ac148820f00f2 0x25e063880d06ba 0x27c04b8b6316ed 0x25e1af80c7101a) (w 0x203404b81c7160d 0xe3c18b4097818e 0x294223429192da 0x71c4d4820e862f))))) (q (q (q (q (w 0x604137823d0c0a 0x9bc139823d170e 0x32f400d435d8302 0x2e2412f81c700f6) (w 0x5c438a860506ba 0x144c403401b8302 0x15b21aec2c9059a 0x1dbc19f43198632)) (q (w 0x31ea08ac011022a 0xacc3bf435f8566 0x111e0e68b62873b 0x142c17483210b7d) (w 0x1206119823f17ba 0x2db4242c21b0dcd 0x15fa253c2331146 0x101c2f18a930f9a))) (q (q (w 0x1b9c24080c1016a 0x129c00a8233047e 0x9ac0e3826712ae 0x3062af80d4816b) (w 0x1e141c78a3313ed 0x19944b988ed134e 0x15844a240d58cc6 0xdec06a8b3d181a)) (q (w 0x25244d487710cbe 0x9ac13380b7045e 0x1a411f865502c6 0x8f4493812f026a) (w 0x15845f786a681ab 0xfec2c7448186c2 0xbec5698785071e 0x181c2b084810ca2)))) (q (q (q (w 0xb4416980b7045e 0x8f432a892702c6 0x319a1fdca55047e 0x83c106842113a2) (w 0x29541fd86050916 0xb9406a88cd018a 0x8f40b186bb05c2 0x35613582670466)) (q (w 0x20b21fdc94d1081 0x1206423881b118e 0x2ef41d183b10bc5 0xec617d84288747) (w 0x1c0c214c2b11669 0x140c280800d11c6 0x10a2254c00f185a 0x70c520442988e6))) (q (q (w 0x35606980d489ab 0x2cca26bc1c7094d 0x2ce441a44d98ab2 0x4b42bf44ef9072) (w 0x184059412d9526 0x43c062823d055e 0x2f7428386e701aa 0x8cc1338957047e)) (q (w 0x1ebc5338b708167 0x1ca43d486ff0f4a 0x20e04182450b02 0x10445b181f103d2) (w 0x135c06281b5016e 0x70406b800904d6 0x2f7428386e701aa 0x99c119841d12ae)))))))) (q (q (q (q (q (q (q (w 0x2ce05983e9047e 0x1ec43d78c930f4d 0x10fc208c7b50f4a 0xfa400a82f30842) (w 0x2cc0f7829c887f 0x31405b822f087e 0x141411e83a3021e 0x2d1c06b826b09ae)) (q (w 0x141c37380d50382 0x10741eb895717ba 0x2ce11f82670466 0x7cc09e86050b01) (w 0x1ea20f7c04903d6 0x30fa0f9c7291566 0x1b9c06a81c1021e 0x8cc4ab8bdd0a0e))) (q (q (w 0x20a1d1c267047e 0xe8c14e81f103e6 0x43c05b824503de 0x35c00480c5036a) (w 0x3540e0826b09ae 0x255c5ee85070dce 0x15fc11f8233083a 0x20e13380b30bc6)) (q (w 0x18615780610259 0x88c037805f0079 0x8cc3738009018a 0x122c06584a080bf) (w 0x2a4c030805f0106 0x141c37380b30bc6 0x255c119823f17ba 0x17e06a810f04ce)))) (q (q (q (w 0x2634208848f1301 0x27cc1ec8c2d07ae 0x35c05b829d06be 0x123c4ca406187d2) (w 0x7340e9848d0822 0xfa43308061051e 0x5bc2838a8d0bc2 0x35c087805f07e6)) (q (w 0x8fc117895709ae 0x9ac13380b7047a 0x17e06a80150012 0x18642383fb0901) (w 0xc4c5bf81f30821 0x2405b8605026a 0x12e408780c501ae 0xddc0a883748107))) (q (q (w 0x1e943d987a70f52 0x35c05b87290f6a 0x242411f805f018a 0x8cc11f822f0106) (w 0x20e06a810f04d6 0xbc426184210bc9 0x99c04182eb098e 0x2cfa041c0c501ae)) (q (w 0x1c5c4fb80b39362 0x1c62065c8611066 0x226c59f84cb095a 0x326c17d86770c32) (w 0x1c74059871e825b 0x2ce065812d1072 0x32e2c6838f09dd 0x30b430389090ac5))))) (q (q (q (q (w 0x4b6087848b08e2 0x81c0d783f30169 0x43c2bb826b038e 0x2d6133895701aa) (w 0x4b400a85d90f91 0x35402f80d70106 0x6d611f826704d6 0x6d42f183e90165)) (q (w 0x9ac06b812d09d6 0x20c06a810f0aee 0x8fc05b826700be 0x2cc04b87b28167) (w 0x2f443a640b380be 0x1c143d887a70f72 0xa7415087b310f2 0xfcc37381c11786))) (q (q (w 0x2cc5bf80e70ac2 0x43c2bb84b90012 0x17c06b808312ae 0x8cc133826b01aa) (w 0x2d43d240b3847e 0x1b0c497836500d2 0x1c3c1958b3f06f6 0x2cc41188251032)) (q (w 0x20c2bb812d09d6 0x17c1358267047e 0x20e06a810f01ae 0x25cc2b78a0f0b19) (w 0xf4433b86730c32 0x122c53a87af05f6 0xdec0a683750f52 0x2ce1c788790e0a)))) (q (q (q (w 0x7cc0a883e31115 0x2d639487a50f52 0x1e9c05a85770165 0x43c3da87a50e52) (w 0x20c34d87b3088e 0x99c05b823f045e 0x31406b805f04d6 0x2ec409e405f81aa)) (q (w 0x35c087805f091e 0x17e06a823d047e 0x7d2041c3b50749 0xf7427440b38382) (w 0x211205ac60516fe 0x257a06ac8771682 0x329a073c957050a 0xd24011412d8392))) (q (q (w 0x10d436541b58c0a 0x125a0e9c6ef0b32 0x4d413941ef8676 0x88e1bd8366826b) (w 0xabe0d2896f17d9 0x29c219dc285117d 0x15845bf80091656 0x28543a64349831e)) (q (w 0xe8e3cf80f101fa 0x7521cac3950359 0x9ca0eacb570302 0xc44f243a580be) (w 0xac28443dd8066 0x27c0f28b8c8057 0x10465db891087f7 0x8fc4f681e5055e)))))) (q (q (q (q (q (w 0x281220ec25b034a 0x10d60b0816505a6 0x281221fcbc5171a 0x27c05183fb1802) (w 0x107453e409f8022 0xfee11f827104ea 0x73c01c84db09bd 0x2c04f827507f6)) (q (w 0x1814205409f847e 0x10760ba8b908817 0x16424e8693053d 0x119460c8ba50dc2) (w 0x156c2c14471822e 0x12761f784968903 0x12021d2c3a504dd 0x34c0a044818a0e))) (q (q (w 0xe9226bc11300f6 0x2c3a0c3c1870506 0x10445f644df898a 0x13be2ad88c28823) (w 0x74a282c5b50b31 0xf8c3cf41b5836a 0xf8e503879e83a7 0x2fd2283cb4d0f3d)) (q (w 0x2c66445098922 0x118e231857a8a47 0xe12086c4910219 0x540ce43858916) (w 0x60e0de8182833b 0x275221fc105087d 0x44c124453d8016 0x806100843a8493)))) (q (q (q (w 0x28d221dc43d0a19 0x23843cf443d98ba 0xe1e2af83868a1b 0x16ba2b4c6050c65) (w 0x5ec1fe456d98ba 0xff6245840c82f7 0xc4a206c17508f5 0x22cc0834313821e)) (q (w 0x11ee0df855b0a86 0x9cc27283d914d9 0xf6628181890506 0x1e22027c5cd009d) (w 0x45c62844e58aae 0xc4e03c83128ae7 0xa1a2bdc44f0df1 0x140c35f440f881e))) (q (q (w 0xac41568bb68aff 0x164608b86f28b17 0x1b9a2caccc50fbd 0x29ec295459b95ca) (w 0x6fc23d821b0b02 0x9ec3f6447b8a86 0x90c2d0459f8e5a 0x68c36442438736)) (q (w 0x19c40de820e8347 0x7c44f8439b8c0a 0x147c61c45a19836 0x18140c088a3034e) (w 0xda20d3c21f05aa 0x1fba2d2caeb1552 0x12122d6c7510552 0x137c2974485843e))))) (q (q (q (q (w 0x12c44a345278a4e 0x8bc47c436786ce 0x161c25583d70b1e 0xc06180816a8963) (w 0x18a43ad81490e25 0x120610f84808293 0x28b2171c2e30ced 0x31da297c27d11fe)) (q (w 0x4a6094829b0786 0x180a1e1c5a316e5 0x15e428545af9856 0x7a457b431d863a) (w 0x17c58d89488a17 0xec2fe82990bb6 0x6400a800f0fb2 0x1fcc24482ce8af3))) (q (q (w 0x14042bc82f2859f 0x11cc23781e302ee 0x14060f481ed0a16 0x5bc280831d0f25) (w 0x3c414e87e6863b 0xc9c1958c988a03 0x41c5df80c68af3 0x141c1c2806906c6)) (q (w 0x10c4341818b11a6 0xa7414c80f104ce 0xbec2bc85e70fa2 0x78c1eb88610fd6) (w 0x238c23288390892 0x7a40f68b69101e 0xe16285831d02ee 0x30b418183f302d5)))) (q (q (q (w 0x1f4457e829904ca 0x203c0f1817702de 0x1fac0f481ed16d2 0x203c47183850bce) (w 0x2da418e850b02ee 0x2d7a0b5c1e903da 0x2cfc26982a30336 0x186c30c889b0586)) (q (w 0xbec25686db0dae 0x86c06388330196 0x29043d388350ac2 0x106400e8711067a) (w 0x99c1f9891d120a 0xa740a28299045e 0x20bc3fb87dd0e6a 0x5dc0b782110f06))) (q (q (w 0x168c23281e303ae 0x7b45b4850b0bbe 0x179c13b833b03d2 0x12b43f340c7863a) (w 0x15841b080cb8fca 0x162411782990f3e 0x290428041d78b1a 0x10bc21683270656)) (q (w 0x1a0436a81d68677 0x2da424589050676 0x11240f180c7071e 0x7b428585df0b46) (w 0x1092063c31d03d2 0x1d6414e8299071e 0x11240f180c70ea2 0x177c2d1846508ee))))))) (q (q (q (q (q (w 0x31e0f4850b063a 0x7b45b481e30839 0x5ac06387bb03d2 0x7b45b4846f073e) (w 0x31e285846503d2 0x208441184ad077d 0x122c482856106c2 0xa64078822f0f4a)) (q (w 0x1f6c40c8827053a 0x2da422481e3018e 0xc742ef85a308ca 0x31e28581ed03d2) (w 0xb3c4998a8111c5 0x2da406383c50912 0x11bc0f481ed02ee 0xd92063c50b08ca))) (q (q (w 0x14c19e416b8656 0x1d7c3aa88e283af 0x16d44ff41e388ee 0xc761ee8308859f) (w 0x6244fd81b309cd 0x20142b089488677 0x1fcc404880f0272 0xfa44e1800f0fee)) (q (w 0x20c50583f3094a 0x26fc214817702de 0xa6402f8afd1472 0x181c158860103ce) (w 0x270c18040838916 0x23a408b840b0e06 0x122c2e086070106 0x28e44df842902ee)))) (q (q (q (w 0x79c14e8afd0a9a 0xe22041c2b10c02 0x15340bb82e50832 0x128429082b10c02) (w 0x5d44df80830cce 0x65c1d240838916 0x5bc4e185dd001e 0x111c64a411782ee)) (q (w 0xac421485470386 0x2ca172c08308ca 0x5402589c3018e 0x2ce158842902ee) (w 0x31c0fe85dd0749 0x2cc5ac806303ea 0x6ec14c829d00be 0x17142fe86070ac6))) (q (q (w 0xac421481750916 0x18e172808308ee 0x1a9c3c2832b0631 0x26a403d821706f6) (w 0x25c11c8bb500d2 0xa6402f89050ac6 0x81407540b395fa 0x7d66098273031a)) (q (w 0x7d4135812f040d 0xa6405986070ac6 0x7b40f383f3053a 0xb9403185310bea) (w 0x122c158808308ca 0x27d2031c16f02ee 0x17bc06c40b39382 0x1ecc3d8870506f6))))) (q (q (q (q (w 0xe3c1f984190f32 0x181c2b0844902de 0x10a44e182e50916 0x5d4290817700c6) (w 0x15843d2808308de 0x7d6031848b0c0e 0x9418184a91389 0xfcc5b0816304ca)) (q (w 0x7d445b829915fa 0x18c158816f02ea 0x20c0bb88e305ca 0x122c30385610f6a) (w 0x158423287a700c6 0x20c031848b0c0e 0x5400c894883eb 0x15840fa8019801e))) (q (q (w 0x7d6031848b0c0e 0x238a0fec3c51245 0x18c0fa81fd0166 0x119421481770916) (w 0x277c27e40638106 0x31c00c846f11c6 0x29e43bd8771022e 0x20c0318ba70a9a)) (q (w 0xac421481770916 0x271406488b88033 0x10d45b48bc70056 0x2f14082809f03ce) (w 0x122c15880190c0e 0xae12e83e68033 0x2d6a031c5e90e41 0x7640dc408388f2)))) (q (q (q (w 0x26d401080f501e6 0x186430a8ac70a2e 0x1a4449788d70d5e 0x35429984f70d16) (w 0x1c4c22f870b0e36 0x24bc0b5409f8656 0x35427b868b013e 0x27e389845f0e36)) (q (w 0x185401083f900d9 0x3cc345892f06ca 0xcac28e849901ea 0x26a40dd81068043) (w 0x9448188f71772 0x125c24083f10dfa 0x32b4387871500c6 0x2ff438e40638e12))) (q (w 0x17c41c5838f0b46 0x1a3446b8901085a 0xdac03140b38d16 0x124c3148021013e) (w 0x2cc08d87010e16 0x1c243828cad0e1e 0xcac22d82a90e0e 0xc7))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,19949194714727321077628934),(6,1026919682631073927),(9,1026919682631073931),(11,1026919682631073939),(12,1139534413333717165),(13,67404514350054094280982544),(16,17780392065163277254802053772567879696),(17,133605495619799),(18,1515673),(19,123160269013145),(20,8929224050653896237191),(21,139102986379445),(23,68915671629080378624761991),(26,891813343278465159),(27,3122240455364105195389349438561857214248787978),(28,16040878255),(29,1532086),(30,53198934853679317580349574),(31,900821640501395593),(33,564568062428483459448483168406),(39,8486502173637977514081),(45,58639802135330033620893830),(47,1121499123834839191),(48,40213893525861085607136952157747953686),(49,43525941674083570227060752),(50,1135030266030686301),(51,62871669594184056575180936),(56,9150621010532305518689),(58,73148535446313658018480273),(62,182),(64,12322906983029065572432),(65,100616992145561),(68,623996742129709652536212594744),(69,14020088508102268911645),(70,8781695141208057888968),(75,1080966727188471920),(76,67103500510853794400239756),(88,9335151511563211866284),(90,8523413698176286384262),(94,15101239470),(95,8670987648018593210506),(96,1058470170803527855),(97,76473745663674068514472104),(99,9335174021313803460781),(101,1053968769125081187),(103,1558357077675171922),(104,601709588411321238805166506118),(106,131956428898385),(108,3948017612972844777486),(109,1032515441575152628214060523546),(112,1121515066753458342),(115,1121522216330772663),(116,1761465),(117,6899870505321450553478),(118,7416487435122425118868),(119,76472970648196653763477643),(128,1089950282312196145),(129,123709957021777),(130,1094478076094898315),(132,68916852234211894783967389),(134,986406528176316550),(138,8634076146022420430995),(140,1139543212648112304),(142,7302553858654636807934968194465862),(145,1121528813870252208),(147,66498447057536491931697290),(148,606657117106733183116873253016),(149,1121528813870252205),(150,1062978719843836079),(154,1004403884255658127),(156,549690716404177469393544609879),(161,1071953480082833543),(163,8412728724089973784721),(164,123155772473377),(167,16241836146),(170,80273610948643),(173,168228769128466),(175,58639802162356030840946826),(176,873792345753075846),(177,873796743799586950),(178,124804368777350),(179,14499591230488700059682),(180,9150458859502760444038),(182,37783396492986990253547545),(189,71939498793112199188775054),(191,161630893957126),(193,132502896615563),(195,1121499123834757255),(197,3394610777815276273678),(202,129205167079563),(203,1035923583082487942),(206,1071953480082743435),(209,100617193595030),(211,72846451623935774507262121),(214,1058448728514674830),(218,1099011914909606109),(226,12322934004627232448586),(231,133605830647955),(232,599233709365912283562754015403),(233,851275993594962011),(234,4827792910523117849955081175556268),(235,121510666264719),(238,9003105609688003526823),(239,133053390676117),(241,1139534415615557660),(247,29319845722928920706416662),(249,1008923975953350745),(251,4169401058205423108110),(253,3394610782213591580686),(256,9335110969817562489005),(257,8191228169871370346649),(266,13392899209596144156732),(273,1504264402646474766),(274,8633923006042299809964),(276,131953275027600),(277,9187577558973267247304),(278,626470506440742850863264497852),(280,68623707732133950399835851584589807650),(282,8412544060559849750675),(285,15772426415),(289,1094498968694907027),(290,123159598211216),(291,8929070911221921120426),(292,8929282597998741119115),(295,931043344219167655751412547668),(299,8486326530506415587471),(303,589328374371474593181169139854),(305,1067475718978773158),(310,828762948696924295),(318,1585329197751664672),(323,1094495120471548039),(324,8523395679382683443335),(328,34760011924706101771714630),(331,123155504037921),(339,1121523314097250473),(341,8523413676186657964167),(343,68915671633577930871070874),(347,139100905865373),(350,120409006760070),(351,1950091627758747680),(359,1139547611231617193),(367,14499591248083033849922),(369,12655011432248984223814),(380,1508759207657734176),(383,76170628665970734161887404),(386,623978908149531051570102501518),(387,126458200129735),(388,117661167575174),(389,5030624433294504206967720870740120),(393,8781677102617205268619),(395,8191340772507713429651),(397,76473450479740094625972418),(398,8966081500107618345143),(399,14429905074),(402,100615448510488),(408,12175328519691929477130),(410,8634076146574324023435),(411,128654538137675),(413,73451025232208186234560681),(415,8634076146023963771018),(416,8781704123665549222057),(417,133603012305043),(419,183624683593798),(420,69823804974938738677637293),(423,126941195970631135958482956),(424,8781713157805590659281),(425,16040280206),(426,8781708649257623699594),(427,7504776309786915115847247598993426),(429,1121523315976298665),(430,199027308986435),(431,139100771664029),(432,15772401839),(435,36574175471417937675730958),(439,15053052125886106181698),(441,436896997509955606),(442,284755528844462396549617623062),(446,599232500440088165882096926854),(447,34760417753075723381899278),(448,3247018815225808371782),(449,122058072768647),(451,581900129672843494267743715462),(457,8781690634857772146863),(458,8670811988390866763918),(461,70730388533078430749868174),(462,139100771729565),(464,981902380739747986),(465,430849983790010438696152260640),(466,1121499123901980838),(467,1089990970954113170),(468,113643639274792352479641625),(471,127243722573444371188432916),(472,12618090917005437362198),(473,121510397894811),(475,116010826260627),(476,35365102064323975211974666),(477,1761467),(478,9335147005211651268781),(480,5132066197314019215469570044534936),(481,1121528813870055541),(489,15827824379233628250182),(490,119861331779735),(491,16242229475),(492,1121523315976364201),(493,183632468197446),(494,1094484123408851079),(495,12765664862997775466522),(496,1121514516997619865),(497,1139514621990125736),(501,123314123386405015691821122),(502,264950301826009187028717723728),(505,9335079424828693086347),(509,1094477526070411414),(510,8412728728488221622417),(511,133605495578802),(512,1634865494782337050),(513,8634062617630748295306),(514,136905372786883),(516,34760565385583354886971479),(518,9335137971623983227054),(519,9187573043827760636039),(520,8965928365623847772328),(521,76472970819354881825120401),(522,626472924476817982466171535513),(523,76473745596118427655340226),(524,9335079445721628819601),(525,98967724851368),(526,9335142475223409205418),(529,1117015867454570648),(531,100067639132328),(538,73449143448125039587704966),(539,1089973376687325319),(540,309521583664748076135027572765),(541,74962293218737005958660296),(542,8781695141208057913558),(543,8965964399369407094918),(546,132502896590993),(547,129205234262155),(561,123709756645515),(564,9298244509318174744777),(565,626472924476817990714052501698),(568,5132063720527541432411227740921995),(570,1085494517749383337),(572,14966702233),(573,8892402629446565486765),(574,465522895143708307142464802077541291606022),(577,34155991763778151360233489),(578,8892357563211104788655),(582,1085494518957400233),(590,12987052816778924843040),(593,1013431976714764369),(595,596756014607177867081553363110),(599,130307833077937),(600,111834013960417611940257874),(602,1139543212648267957),(603,116560246309013),(604,16242262243),(606,2454431560583041301546289728946210),(618,8929287110393656205485),(619,8191340759862054609031),(620,1121528813870399654),(622,133056142303399),(623,130304208887976),(626,9335137998015014060236),(631,1085468127255666827),(634,599233709365916789913845137612),(636,13282196226605859799080),(642,1139547611231699154),(644,1761463),(646,9335115446473114493019),(647,1117024664621220008),(653,16175161566),(656,1117027414004367540),(657,8486470650642897944723),(659,8781708649256550039720),(663,34155954870290006558785568),(667,16308920494),(668,1121528814205984944),(669,183631797157902),(670,8486344547653704138899),(672,34760602292582301121052759),(674,5132063721132041249219137427275970),(676,8781708637711677890730),(679,1139544862318485692),(680,1080994218401956012),(681,599233709365912283561411625098),(682,1094503917571096746),(692,8818525554216984035474),(693,1099011914909311159),(694,8781695141208057888977),(696,1544791853705740358),(697,73148203427459770799480971),(698,35063091988392191936053318),(699,123705394077835),(701,589329278778118739702485573692),(703,1121524965713928361),(709,1139535512979595432),(712,986391134678147211),(714,123157785804833),(717,9335079442970366541992),(719,136351925338169),(720,1139547611231649965),(722,32342381646398030214414350),(726,138550948626493),(727,626472924218550064532705214649),(728,297140974714950986839901093940),(738,9335169527061367193780),(773,14499438098204019736582),(774,19948530528354027813552134),(776,1089970077414260850),(777,15089733908562725388294),(779,85772108693537),(780,3481969),(781,3547457),(782,37782916774058281973399612),(783,8523413698179507732623),(784,3318031),(785,3350799),(786,3514715),(787,3547417),(789,3350811),(790,3547421),(791,213857696276486),(795,3219763),(798,3350823),(799,14942313105852063088706),(800,837768498281513106),(802,80273610948675),(803,1040432681274704047),(804,80273610948709),(807,3449209),(808,1035908187906162790),(809,13208413754460270772294),(810,1089951383434608754),(811,73148203427459771806474379),(812,1094495120404078731),(820,3514703),(823,702641815480746012),(824,71939720181062681064751242),(826,2515308503280075497729613917339700),(828,3514711),(830,76473561164692741804105885),(831,3416411),(834,119311374540934),(836,1116972981198831736),(844,1121520017039089872),(845,129204361674891),(848,247615514018863101733507317766),(850,4827693862928448474993343451209862),(851,1053922586415644778),(855,3383659),(856,3416427),(858,32342381650910976496189482),(862,34760011924705551143452694),(863,15705358563),(864,111829881547431942942285874),(867,37783101309053563839152154),(869,9003105606939157643476),(870,37783101309053563839332412),(872,1860111448459337810),(873,118757524684948),(874,3449203),(879,1026942225639629000),(883,1026919683100868776),(885,14429831319),(889,842270998598467723),(893,34760417753075723381850138),(915,684627416971264024),(933,8633918497494601515146),(935,1117010367815549017),(949,74959009283906837427200087),(952,16175055023),(955,102264380407942),(957,16175128798),(960,963869287847886934),(962,981864992377716826),(963,1008886590141939808),(965,124806851911818),(967,9335169526511208620205),(972,100616992120970),(973,1134987379708313724),(991,1117015867252736089),(995,122058072965267),(997,134704335896755),(1001,136351656902713),(1002,1040432130981970062),(1023,1139544860908806301),(1035,15503966383),(1039,9335169496821240537242),(1044,968374536943911051),(1060,8634085150470546735193),(1061,58639839069354977142194310),(1062,1035926881885814886),(1073,1094498968963309715),(1079,1116995522328051832),(1085,1504264404458881094),(1086,196819561537603),(1087,9298280542513911234761),(1089,3383655),(1090,3088753),(1091,129207650050144),(1092,8781690611216795689130),(1093,284755528881373903497283764246),(1094,8486502191235264340102),(1096,36574286124865180886564896),(1097,2028466291749552949036331521163270),(1099,36573843430029008950460454),(1101,3481959),(1102,284758551601751306392154980378),(1103,100617260703894),(1104,1071953480082833547),(1105,1085468127255675049),(1110,118209782169742),(1114,8781713157805590683853),(1115,139104596893867),(1116,15100723342),(1118,1044962122311065775),(1123,34760233285634986286137366),(1124,963850593868234838),(1125,833262149740863630),(1127,183628039012422),(1128,3514721),(1129,3481935),(1131,3383643),(1132,1589821252104241226),(1134,102265051611169),(1135,102265118744710),(1137,9335079445721964413122),(1141,16980418780),(1142,3449175),(1143,3383639),(1144,1949911),(1147,102816686727315),(1148,1040432131183337622),(1149,16175128791),(1150,4706091011660150428735393293803534),(1151,2892119),(1152,3416445),(1153,12282380441),(1154,1949921),(1155,14020088509751939129436),(1156,122057535996043),(1157,122058341294227),(1158,1139547611231617208),(1161,16309330098),(1163,999919526350078094),(1164,8264983612170240573536),(1165,1085494518353567920),(1166,102814740168794),(1167,999895334879674507),(1168,999901933358727307),(1170,6899870505321786163334),(1171,100615448510550),(1174,1094504467595583658),(1175,3383631),(1176,1589827299149742094),(1178,2842967),(1179,34760011924706101771681818),(1180,1139547611231748312),(1181,2941271),(1182,1085498366039531625),(1183,1044962120432017583),(1185,138550143320125),(1186,130857387450534),(1188,95667310641286),(1191,1080983763846643793),(1194,614091105974070521880817033383),(1196,842274297670189203),(1198,8560298174177856389209),(1199,1121522216330772632),(1200,1071985917487980717),(1201,3383667),(1202,1085498367650693229),(1203,623994626362167563072124059817),(1205,36574175471422336863240214),(1206,12618090910408166268998),(1207,102816753819802),(1208,13872496542212319518776),(1209,3416435),(1210,34760565381070958495154214),(1211,58639839069350577686372486),(1212,116009685147786),(1213,1085498367919333552),(1215,1008926175781945437),(1217,122056125636623),(1218,1071985919098314891),(1219,9335169527061367193779),(1221,13872496541113814548536),(1222,1139543212648317098),(1223,1139544311555612853),(1224,120410684416142),(1225,122057267560587),(1227,139100838338653),(1228,3481963),(1229,1040428282691272873),(1231,76473708765686722736128212),(1232,37783211944479808718897181),(1233,70727916529743920173424672),(1234,1139543212648366256),(1235,122060489121946),(1236,96217066496016),(1237,981870490875019297),(1238,131953073455153),(1241,1071983720075436198),(1242,13577366650333239574576),(1243,3449191),(1244,8412728729038447247554),(1245,999917328870465671),(1246,8966176086144348250251),(1247,139104597278893),(1249,9187505493132019597506),(1251,1139547610493149365),(1254,13872496542762007986201),(1257,8929066404872709161106),(1259,8486326530506415587462),(1262,1058449279075721355),(1264,9298280542513307254996),(1265,1135030266232520905),(1266,1094477526070509718),(1268,122058140213395),(1269,1089998115900416135),(1270,1094477526070542490),(1271,1139539910891774106),(1272,1139547611231781084),(1277,1094477526137757862),(1278,123707608735891),(1279,136905573990569),(1282,1094498968359362743),(1284,1071983718934585510),(1286,102266662387880),(1288,37782916796574629366071325),(1289,120409141239986),(1290,284755528844466903997535723546),(1292,13356005721448725102666),(1294,29319698144468883111936022),(1295,3948044635120968810538),(1297,15503990959),(1298,29319845736440270149648410),(1300,8929061901822569136274),(1301,3579064711052293357600),(1302,1540287703315832914),(1303,15503909039),(1304,1121529911972389045),(1309,8228072111824878878862),(1310,12987052816778924392473),(1311,1121530462130856089),(1312,1090000867967975594),(1313,95667176087633),(1314,13356005721448725102683),(1315,842273746773524627),(1316,846779546565255322),(1317,842273747780214938),(1318,7261357683376656222094747609677830),(1319,1121523315305275561),(1320,8781690634856899731625),(1323,29319808829433623911571482),(1326,123709957054545),(1328,122059415044235),(1330,12618090917005437370455),(1332,1040455773703315625),(1333,109413756493959),(1338,15772475614),(1341,119860794843274),(1342,1094478076094898330),(1345,71939757254709658328088714),(1346,15503966394),(1347,14020088512500852293692),(1351,599233709661055685143284088846),(1352,4169450606599229603872),(1354,1089990971155439762),(1356,626472622208523650349258932396),(1358,122058072866963),(1359,27808651550416138681237526),(1360,1116988371072901145),(1361,1139547609419415733),(1363,32342566118351713927315536),(1367,122058072858766),(1370,1094498968359329939),(1372,1035946124077252742),(1373,5132029044302060292531397067882630),(1374,132507124932784),(1375,1058448728716075162),(1376,1508738864276439072),(1378,1121523862846480534),(1379,1558304301117038618),(1380,75264635291046463315312792),(1381,101167351849095),(1383,122058072891539),(1386,851283146058317978),(1388,133602945056915),(1389,29319808829438021958082586),(1391,133605831155925),(1393,981904030141407378),(1395,8892402596457726746766),(1396,123707608768654),(1397,1630361895557619754),(1398,1914088672081961002),(1400,29319845736440270149992480),(1401,284758551601751309140934049818),(1402,36574175471422335722242073),(1406,103366643761299),(1408,35063091983885843059892262),(1410,74962256293718160435437736),(1411,873798944500670602),(1412,1135011021960085660),(1414,6899906535768877908119),(1416,873796744135131270),(1417,71939720181062681064857742),(1421,1040432681274695830),(1422,71938244391981243870298246),(1424,8781690629910171271334),(1425,73148203422956721666179218),(1427,108203325485551235583762519),(1430,6494042135150420148363),(1431,34155954870290006558375958),(1432,873799495061913738),(1435,703177750965524787600633831443),(1438,1504258906229702670),(1439,202317723664401),(1441,122058341326998),(1445,120409141239978),(1447,120409074057386),(1449,122057535987847),(1451,71939498793112749145948328),(1452,123706803404945),(1453,122058072866969),(1456,8523269561548874596490),(1458,15973335130),(1459,8670843516337842946223),(1461,1058473471284658342),(1464,31133418919791602235080726),(1466,873797845257437327),(1467,7158165463547801387146),(1468,8892204438074592379026),(1469,71938244428025984411877514),(1470,460566591502090734002978799754),(1471,8781690634858845749382),(1472,16040247438),(1473,14698102934),(1474,8966189605742276296870),(1476,1071958427885191337),(1477,102814740168732),(1481,1062978718233125034),(1482,995415378779332754),(1485,1139539913509036205),(1487,8228085592932516765710),(1488,8375664084311025746090),(1489,8892389086209204658342),(1490,1013430877135913114),(1492,71335294353921087464898728),(1494,13651113095330339184727),(1495,68915745411550324989280394),(1499,124806650757288),(1500,8412557571359201657000),(1501,1026919682631073959),(1503,1089950282312196177),(1504,36574175471421785026797590),(1506,1094478076094898346),(1507,1094477526137757831),(1509,5132063722038993922395282962063532),(1513,968376736571383955),(1514,1040432681274720431),(1515,15237528568874922598422),(1516,69823878640316744065187990),(1517,1612345298024849446),(1519,1040449723772100783),(1520,4908922547125553426953226511597711),(1521,1121521114201645228),(1522,1139513522210095258),(1524,810742502202212376),(1525,846779546028318867),(1526,1026919682631098536),(1528,1139547611231748280),(1529,34760565381073157921366042),(1531,1071952929991475335),(1532,16711983320),(1534,1099011913835569335),(1536,1076485117055426698),(1537,8744797145060078903469),(1538,15100756110),(1539,6863017558368784269427),(1540,75264303263144142135746731),(1541,122057535996049),(1544,6899870507521614725254),(1545,16644513965),(1546,8966135553199758000274),(1547,129204361453607),(1548,1013430877135978650),(1549,1139547611231649980),(1550,9335137971074227364009),(1551,36574175471427282584993817),(1554,1139543212648169648),(1558,1089998668676251814),(1559,1071985917487882413),(1560,139104060121269),(1563,103916131229862),(1565,8929061902373466005673),(1568,9298001285247925452954),(1569,1099011912292032595),(1570,1139536614840287388),(1571,130304678666394),(1572,188022327369750),(1573,1121528813870096557),(1575,8781474434036165386382),(1578,103372086837130242600665175),(1579,14966702166),(1580,8929264565456276480169),(1581,1121528813870317752),(1582,130857454854339),(1583,8670987650767372263578),(1584,1139540461855793340),(1585,8781708649255677567146),(1586,12359881541468409315402),(1587,1026919682966642856),(1588,8966144563145510060200),(1589,73450656238788712510881960),(1590,101167352037529),(1591,626472924513693461712236642456),(1594,1139547609419407541),(1596,8486186877131357364311),(1598,69521425950599285541626006),(1600,76473745663672971553079447),(1601,8781690634856765464745),(1602,9335065933273680773328),(1605,963872585040011353),(1606,7895909108658951888924),(1610,73148720008353628869181578),(1611,981886983818158173),(1613,103371644061172647422779414),(1614,188030850195478),(1615,589329282578656984473988858024),(1616,8634040080387332194393),(1617,7158178974346951868550),(1618,1117015867253014617),(1622,118210050842799),(1630,102816619479187),(1633,8670811988390866796691),(1638,6899911046515800490118),(1639,626456299680560257235109888134),(1641,284755528844466903997535723542)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1872407 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c7450c84ab1409 0x1bc41c5838f0d5e 0x1dc438d808b0d9a 0x1c3c03187130916) (w 0x1c1c3848705195a 0x18e154845b0656 0x27e1a2834b0a25 0x2ce0cf81990999)) (q (w 0x32629c83590245 0xb3c5fc825b0185 0x1cda061cc1b121a 0x1d6a079c7230296) (w 0x3d60798151028a 0x2e12083c6ad09f1 0x7c429641178aba 0x1684061416b9612))) (q (q (w 0x14fc45a84e48187 0x270c56441998aae 0x67e2da8415121a 0x42c0dcc07b0ca1) (w 0x122c490813b027e 0x20720ecc7e50f5e 0x12ec4178855175a 0x24c00341e7897e)) (q (w 0xf2a0f8c24d0127 0x2f5c32541f587de 0x9d40d98bb883fb 0xfea102c4c304e6) (w 0x281460a80a70146 0x122c2094239847e 0xa8408285ac859f 0xc062a18a4085cb)))) (q (q (q (w 0x19ba181c96f1881 0x2b5218cc0cd01a6 0xcf64bb8313038e 0xd165dd8bb709b1) (w 0x1eda1a5cc791081 0x5b63a6872902da 0x1eda1acc5610725 0x13ec3788365950e)) (q (w 0x1b3421687b311ae 0x1d344a1832b08b6 0x1fa21c2c5e90f62 0x17c413b859f0786) (w 0x186c37882c30116 0x237457586b90d5e 0x71c3f38751192e 0xb9410887d5036e))) (q (q (w 0x3140b288a100f2 0x1584255842b01a6 0x17a40c784b915b2 0x1fa42bd87de8713) (w 0x16b46358b79120a 0x3a41a082370fce 0xe2458d88f913ca 0x17a421584b915b2)) (q (w 0x63c2b084c105aa 0x8243528ba08713 0x2cc40d681c900f6 0xe24259869b0fd6) (w 0xb5403e8561031e 0x43c61b8c408713 0x27940698799087e 0x1ad21c9c79f047e))))) (q (q (q (q (w 0x31040db82611886 0x8fc082810f13da 0x42c068439f8656 0xe4c0c9839f1292) (w 0x1ed422d84b30f62 0x12ac1c4874d0f3e 0x34603e85e905aa 0x1ed411f831f0471)) (q (w 0x8dc47c43898f3e 0xaac0188a5117da 0x15845bf834914d6 0x22f42618359031e) (w 0xe7e0748bde8727 0x23e41dfc25318cd 0xb40188a51041a 0xe7c5bf8a6b0556))) (q (q (w 0x63c1ac88bd0986 0x3441c482ab8ac2 0xd52068c42b00fa 0x2401882050386) (w 0x13a42718b7f070a 0x1e941c7879f0856 0x1eca018c0d10556 0x15742ac87b10d9a)) (q (w 0x11a43df816c86ab 0x10f404687b310fe 0x161c3d883850d9a 0x116c3d2838f06aa) (w 0x5b62f489430e9a 0x6544a4810b0605 0x64c132816d0607 0xd543cf80250062)))) (q (q (q (w 0x1d3422d87a5071e 0x17a406882ab1286 0x7346318bb88063 0x64c6668195088e) (w 0x2dfa1acc7ad0312 0x3b21e1c4e914d6 0x31448182e9096e 0xe140b6808d09c2)) (q (w 0xd5401883c306b2 0x1e7c4a187a5071e 0x344155874d08b6 0xeec3cf40318bd2) (w 0x2c8a018c2ab0062 0x12445e9827309ba 0x33a076c0e901ae 0x111c36c89610c4a))) (q (q (w 0x64c1178ccd0b1e 0x1574139827117b2 0x64c1328302819f 0x13545f1416d8f3e) (w 0x17cc19387b70a62 0x1b8c378842d0752 0x163c36c89630c4a 0x1ca40b68275045e)) (q (w 0x12ac0678277004a 0x1d3422d89430982 0x3b43d2838f0972 0x17a42c380310f3e) (w 0x231a067c0d10856 0x654117805f1542 0x2dc06287990e52 0x1e7c07687a5019e)))))) (q (q (q (q (q (w 0xc425c84ab0856 0x822067c0d10b0e 0xea410887ed1812 0x258c30d86e30586) (w 0x1cb41c784b10db6 0x9dc2d687db11ba 0x12e434d878b004a 0x592076c5e90b0e)) (q (w 0x6b4523816d80f6 0x1a6c598878b01da 0x1574067818f073e 0x161c01882d50972) (w 0xaaa018c07d01a2 0x1ec0b140cf8972 0x2afc661869b035a 0x244c19e8b0681a3))) (q (q (w 0x279411f89ed01a6 0x251407e80d1019e 0x19c2076c561031e 0x1c220b1c16500f6) (w 0xdbc03587e915ce 0x18ac17e836306d2 0x189456380f70c1a 0xe341c886b70cd2)) (q (w 0x1f540db8a1f15d6 0x12ac0b1804100f2 0x33c1958ad90726 0x1dd40c785610fce) (w 0xe7c3ed87d70fc2 0x1ae25983928083 0x183417e80bb07a1 0x1894216842f065a)))) (q (q (q (w 0x12c404786d90cf2 0x27ac1c7878b02ca 0x1cb403587eb0556 0x10434d8b31004a) (w 0x3b43ba87d70fb6 0x15840c7839f128a 0xcb430640418236 0x2bc451280b90176)) (q (w 0xe22047c38f1116 0x54404787b50966 0x124424587a903e6 0x1e842158a7518ae) (w 0x125a07bc7290eda 0x1ea40f988d102a2 0x1445758ae90d6e 0xc7c3a581b70956))) (q (q (w 0x161c29b89ed0712 0x3f404187290856 0x2bc2155c7b10f3e 0xf32181c7a903e6) (w 0x1a405b80d90206 0x3f42458ae90276 0x1ea40a8830281b3 0x10b434088ed01b2)) (q (w 0x1ca43cf87a5071e 0xaac3da83bb0656 0x20c08d80f70f62 0x106020879f01fa) (w 0x3663d481f3011d 0x36207bcb430f3d 0x1e94394876d0f42 0x1f4020803081b3))))) (q (q (q (q (w 0x26402487988083 0x2f457480830276 0x1e7c3d480fd0916 0x242403d87768093) (w 0x1ec1c14099827a 0xaae07d87770207 0x1f7c24587c70132 0x113c024818f01da)) (q (w 0xc403e80410892 0x10607c82aa8063 0x9d410783bf0419 0x3b63028a3b16ee) (w 0x63403d80d30082 0x1f8c07d80f90eee 0x3b40a040418fb2 0x1f8c3bb818d01a6))) (q (q (w 0x33409b40ed8fb2 0x1262076c04101da 0x113c1bc81531262 0x1f7c2458ace82a7) (w 0x2ae43bb87db02a6 0x1a403b807b0e12 0x1eec01887e501da 0x165464581ee81db)) (q (w 0x113c09b80b7018a 0x1f6c17d8c050fbe 0x104076882900f2 0x10601887e50f76) (w 0xa7c107826b01d5 0x71c03c80090c0a 0x1efc038806081db 0x8bc135805f01a2)))) (q (q (q (w 0x2d6c48f829f016e 0x71c57489ed01da 0x3f4004801500f2 0xfc40474061995a) (w 0x23e5a1804080e3 0x1e1c46988cf15d1 0x1af41e8844f0cee 0x1a9c32a832b071e)) (q (w 0x249c05f823905f6 0x2dc06680d30f16 0x1040308cad011e 0x1952047c42b0062) (w 0x8e4227815100e2 0x249c0aa86450f0e 0x334069878b064a 0x188c03641ef8856))) (q (q (w 0xde4022801f07d6 0x7ec14886b506da 0xcac2568aa70d7a 0xbec32286490d4e) (w 0x257c14642ab871e 0x2ddc51d802504be 0x2c007818d00f6 0x2e2458605195a)) (q (w 0x291c181cc11053d 0x113c1554355847a 0xd5446486550f0e 0xfec1eb80bf0016) (w 0x23c525848b03de 0xc42158cad00c2 0x23e02080fd0236 0x1942155c03b0081))))))) (q (q (q (q (q (q (w 0x122c0f7800b06aa 0x32b407e811b1496 0x10ac018804100c2 0x21821aac2ab011e) (w 0x113c0a8807107f6 0x200c410884103de 0x6e2038c0310f1a 0x1cf40388ae9159e)) (q (w 0x184047835516b6 0x10407e82ab195a 0x106018842b0236 0x2a7a030c3f115e1) (w 0xb0a038c1fb1306 0x2cdc1ab80b30426 0x18b444d86d500c6 0x1a0c34084450c36))) (q (q (w 0x25c0db81db0d0e 0x1b3435a842d0c3a 0x12b40a282a908b6 0x291408e40638656) (w 0x199435586b1136e 0xfdc1b4863f0cc6 0x50409c806907ea 0x1c42298457095a)) (q (w 0x23e19582fb071e 0x2ce13a818d1249 0x18a08ec2fb0d79 0x8e43538655071e) (w 0xc940aa8649017e 0x10ac328878b124e 0x34c0668cad0062 0xa7c135830480c7)))) (q (q (q (w 0x1e40e3810f1096 0xc6200ac0d3002a 0x1042f4801500c6 0x1b64312842c802b) (w 0x1a9c360838f0656 0x8f432888c90caa 0x5e45d74063845e 0x18c14f8c410536)) (q (w 0x10ac1fd83d7017e 0x18c05941b9995a 0x24940b289e5017e 0xc421581b90216) (w 0x542f48cad0082 0x2c09f406388b6 0x1ec05982330373 0x9d20f7c01500c6))) (q (q (w 0x7bc0a0800b0466 0x54031818d00f6 0x43c076891e80c7 0x23c5ad872283df) (w 0xa420fdc7530eba 0x1943ad8025191a 0xcac0fd848b02be 0xf5c3b380bf0ec6)) (q (w 0x1d540f7842b07f6 0x17a4656875705f6 0x16ac04941fb8ec2 0xf442c4858f008a) (w 0x23b436a836915d6 0x1a0c34088d31332 0xe3c19584ad0866 0x27941ca87670ec6))))) (q (q (q (q (w 0x2e2c00e818d00f6 0x1d5c17d81fb01e2 0x18c3b087490ea6 0xc4656801503de) (w 0x305200ac03b0082 0x2b146524063846e 0x1fac204829109d6 0x1f6c24582fb00c6)) (q (w 0xcac2158829123e 0x24143ef40638022 0x18c0ce82211346 0x1e4277818302f6) (w 0x14443f187bb0012 0x12f42d840638ab6 0xd340f0830f095a 0x17cc2f883ad04a2))) (q (q (w 0x48404084d309a2 0x234c44d86f1023e 0x1a1c34188d70c5a 0x24f2049c2fb158e) (w 0x20426885f306d6 0x235c469889b0de2 0x1faa040c2fb0d06 0x10b41c5838f156a)) (q (w 0x2ae43bb87db0102 0x1f94338817d031a 0x156c28886bf0656 0x16640d38c688103) (w 0x10ac303847b1462 0x4862ad87bb0fc6 0x18c1b480690101 0x4843f386bf0656)))) (q (q (q (w 0x1d4449789a10b46 0x1fac516838b0b5a 0x23bc1e780b714ca 0x325c46e84970d16) (w 0x1f6c17d842b0082 0x142464580310fca 0x18e00a87bb0bd2 0x14ac51881bf1419)) (q (w 0xc9c2af813f1476 0x7dc0e287e700d2 0x14c403187e90a66 0x24bc2d687511422) (w 0x29943f58a2d0716 0x1a2c47783cf016e 0x10464b88dd092e 0x1f943ed82fb0856))) (q (q (w 0x17a42848c8b0062 0xf6a031c0150f76 0x1fa410885850d42 0x307c16184eb09e6) (w 0x18c3f6859f0872 0x28b41e783ab0176 0x18b449788ef166e 0x1a5c34585310c36)) (q (w 0x322c24b89a11422 0x325c3a887e10eea 0x1f6c17d85ad0856 0x1f943dd85e90a12) (w 0x1cb402088dd0062 0x2a7404c4063802a 0x1b1c1b087e68103 0x122c04080f10fd2)))))) (q (q (q (q (q (w 0x47c06f83d08133 0x1a1c340862d11da 0x2ee1c78937085e 0x62c0be80691625) (w 0xd843f3832b0126 0x20407880990ab6 0x237403187df0916 0x325c3a887d70eea)) (q (w 0xbec02085ad0856 0x1eec2f485090fb6 0x18e01880150fca 0x7b4295814b1345) (w 0x67402b87df0432 0x283409b88b9037a 0x8dc0c0818d00f2 0x240c139856916ee))) (q (q (w 0x943a887d90686 0x240a049c7bb018a 0x24dc1f486d303be 0x1fac06285090fb6) (w 0x1f7c0a987088133 0x4dc245806900ee 0x24c04c80f10276 0x1f6c17d8063018a)) (q (w 0x1f943dd8c970a12 0xc42158041002a 0x43c5658948802b 0x11e44858b5b155e) (w 0x543cf80250f3a 0xe3c63e87a48083 0x111c3d840638716 0x5bc3d282bb12ea)))) (q (q (q (w 0x5f40cb894906fa 0x14f4565822f0466 0x504031827104e6 0x1e7c3d7879d0856) (w 0x14c429640638b0e 0x1ec448081cd0be6 0xf44193832b0ce6 0x1e9417d838f00e2)) (q (w 0x1e7405b86eb0f32 0x17a44a1879f0f5e 0xf5c00a874d08b6 0x111a049c0310b0e) (w 0x88a04cc05102d6 0x146c3d989ad1582 0x2644a480730e0a 0x1c404783270f62))) (q (q (w 0x3a43d282fb071e 0x18c034825704ee 0xf5c049853d0282 0xc43d7879d0b0e) (w 0x250c3d087ab0f3e 0x1ca40a2845b0bd2 0x18e00a874d0082 0xfec35f81cd160d)) (q (w 0x1e743da838913da 0x2992047c79f0f46 0x1ea40f9849711fe 0x18c62b84910916) (w 0xc43d7842b011e 0x104394814508b6 0x2f6a031c0150e9a 0x36c0be87a50d46))))) (q (q (q (q (w 0x14dc4f284ab063e 0x1ebc21587b50712 0x3c44a1874d0062 0x1e7c031810f0f32) (w 0x24e00a879d0bd2 0x1e9204cc2fb0175 0x3c404980990a12 0x104394814500c6)) (q (w 0x17a43a6894308b6 0x5401887af0f3a 0xdf401488ac8083 0x1e9462b80d70a46) (w 0x23c2c3879f0f3a 0x112422780488053 0x12602080150f3a 0x654150805f06c9))) (q (q (w 0xcac48087b113ba 0x1e641e8811d0ce6 0x1ebc17d879d016e 0x3f40478029071e) (w 0xc400a879f0082 0x362031c0490856 0x3dc24587a902a2 0xa41e2804900c6)) (q (w 0x3f4041808f0e52 0x1e743cf80410236 0x562158031002a 0x5640ae8aeb0f21) (w 0xc60c88bf68053 0x186c16182a11095 0x2cf43a1866b029a 0x21844138277004a)))) (q (q (q (w 0x1f440678cad11ee 0x195438e8bbf0216 0x1a403d807900ee 0x203c4254041901e) (w 0x504524800a8093 0x1f44024800901a6 0x50461b800a8093 0x18e00480d3031a)) (q (w 0x7bc0758a470ca9 0x24e13d8bc08107 0x50403b81010081 0x2afc2c887d1160e) (w 0x1fac14f880f0f6a 0x21d400a8839091e 0x26658382748083 0x1ed43e881c70302))) (q (q (w 0x7940208be517da 0x203c42b829b053e 0x1ec02440418fd6 0x203c3da87d11096) (w 0x1fac14780db8fd6 0x1e432a40df8082 0x24c3a140f780f6 0x2dc062810190e6)) (q (w 0x18c4658083074a 0x344067886101ee 0x32b411e8181104e 0xac430887b50fa2) (w 0x203c06f829d04aa 0x2182031c0410fd6 0x2dc062805f0202 0x209c07b80830faa)))))))) (q (q (q (q (q (q (q (w 0x1f44656823d09ae 0x1fac06d87b5051e 0x5441c848f0082 0x6e2020c06310ea) (w 0x195407b823301a6 0x29408787b50fa2 0x20e02080638fd6 0x1f4432a80d30165)) (q (w 0x1fac087810b0f6a 0x1842020c0830082 0x7944b781f912ce 0x154c14f88f71322) (w 0x123c5098591067e 0x156c43a80151072 0x10443687d1195a 0x20e3f587b5157e))) (q (q (w 0xa7c1898b07175d 0x215c0418be50536 0x21b43e8855b101e 0x20e3da87eb0082) (w 0x145c06dc4490801 0x30c419585ff0a62 0x219c0db829304ba 0x21d41ca820f04be)) (q (w 0x545bd818d04da 0x42c41c80f70caa 0x20c0788113021e 0x215c3da87d10ab6) (w 0x10443687eb101e 0x82a031c0630107 0x3dc2428049051e 0x1fac42b823d0466)))) (q (q (q (w 0x21b42ad80630106 0x1063da814f0082 0x8b2024c55b15cd 0xa1413840638232) (w 0x6ec00c841c8107 0x4ac27d856c81bf 0x40612988f881ef 0x83208cc0c51635)) (q (w 0x18c612411f80ee 0x4860f48ba080c7 0x53e173854b0875 0xa620a9c46316ed) (w 0x63c1048bd50242 0x8dc24241218ac2 0x1cd20accbd50c8e 0x1caa0aec747002a))) (q (q (w 0x3f42ca416b819a 0x1caa0c5c0f30307 0x240c58137064a 0x1020c5c29700ee) (w 0xcf42ca4117822e 0x1814398873b0e4e 0x1c9a0b5c16b0262 0x5ac09b80fb01f2)) (q (w 0x62c14b807701e6 0x60c605416b8e52 0x1ca40b5829701e6 0x11341b6849481e7) (w 0x60e5e580b082d7 0x62e2a882e70615 0x30616a82d10181 0x89454c82590161))))) (q (q (q (q (w 0x2bc2d383ae8163 0xbdc05c83c90d42 0x127c2d7419185fa 0x2fc42bf85048373) (w 0x7162328c18837b 0x20120efc5870b89 0x123c19f41e198ba 0x7e60a880f283db)) (q (w 0x7ee3ee80150fdd 0x2e8a105c6051111 0x24b402042138436 0x8b61cc8040844b) (w 0x10211bc2370081 0x167402042518b7a 0x95e259804084ab 0x12e2136c5870a41))) (q (q (w 0x164c020428f8b0e 0xa662cb80408527 0x102155c5b50081 0x161c1d342bb872e) (w 0x8fe11f804085a3 0xf5a120c2410081 0x161c4f042d58b0e 0xc16502804085ef)) (q (w 0x102185c9f10081 0x161c4cf430f93ca 0xc7e51880408633 0x13d219ec3430081) (w 0x161c4f5433f8b0e 0xd3623580408687 0x15121aac6cb0081 0x2b7c02043578b0e)))) (q (q (q (w 0xd962c38a2886b3 0x102143c2870081 0x15ac020436d978e 0xdf65e2804086df) (w 0x1021c1c9fb0081 0x2fc4020438597fa 0xe3632c80408713 0x29021c8c587151d)) (q (w 0x243402043938b0e 0xe664c78040872f 0x31521cfc5550081 0x161c12343a78b0e) (w 0xeb62c38986848f 0x102044c5870111 0x161c64a41dd83ba 0xeee6408040875f))) (q (q (w 0x31621dfc3c10081 0x161c61d43c18b0e 0xf262c38572878b 0x195a1e6c8630081) (w 0x73c02043d78b0e 0x8e0118040839f 0x102082c1050081 0x161c12443bd877a)) (q (w 0xf6e2c384368493 0x1021f3c5871859 0x161c0e843eb93da 0xfd6635804083a3) (w 0x1021fcc5050081 0x161c03a44019272 0x102653e804080eb 0x1020dac1b50081)))))) (q (q (q (q (q (w 0x10d4020440b8822 0xfee1fd80408823 0x274a209c43f0081 0x161c54a44158b0e) (w 0x103e2078040883b 0x1021eec3dd0081 0xcec02044258b42 0x90e12180408677)) (q (w 0x10218ec31d0081 0x67c02042e585ca 0x1ae0358040833f 0x79a067c587019d) (w 0x30c02041e78b0e 0x10a64de80408187 0x102180c5870601 0x2b6402042398472))) (q (q (w 0x37e2c380de885b 0x1020acc1590081 0x161c0c143ff87fe 0x2c62c380b08307) (w 0x2f82020c1bd0081 0x155c03141bd8b0e 0x14c0b6852880c7 0x6fc10782630a56)) (q (w 0x20b20b6c605031e 0x23442c78499071e 0xb0c325864d12c6 0x4942d6814900ca) (w 0x122c24787db01aa 0x2fac052809d145e 0x7a40f584ab02da 0x82429482110432)))) (q (q (q (w 0x98c10981bf044a 0x9dc117818f0c0a 0x22444341259636 0xc2417389e3024e) (w 0xa7a044ca2f0916 0x8f4085829b175e 0x1e43c380cd107e 0x5a093c7df00f6)) (q (w 0xa0c13f80a516fa 0x441398a4704ea 0x76c25e4011819a 0x20d400a886a802f) (w 0x5b615f86ce8293 0x76e0e5828f16fd 0x7ae3dc80150f4d 0xfbc24e88ff12d9))) (q (q (w 0x314041421388a2 0x1b6433c8a648433 0xe3c3f280cb0b12 0x98e1bb8a2a844b) (w 0x1f9c3f487df0656 0x158410e811e857f 0x2e5412a411f830a 0x1e1268006843b)) (q (w 0x9363a8814b0fbd 0xb9e3aa81450e61 0xc2632784eb0bad 0x165218ac3151641) (w 0x333c3ce443188ee 0x3f4039806f00ee 0x28448c4073852e 0x284069803a8143))))) (q (q (q (q (w 0x7e43fd8073026e 0x10c41af80fd073a 0x5143af407388ee 0x1dc3a640a18e76) (w 0x214025813c8863 0x514394404b80ce 0x122c02580770862 0x28420c8323028e)) (q (w 0x238c30b80f505ce 0x3d423784730142 0x28b2025c07305ce 0x23bc1bb82310756) (w 0xbac261808c80cf 0x216012872c80e7 0x18c091828f0ad9 0x6fc147406389f6))) (q (q (w 0x181410682090c3e 0x18c62583448143 0x2845ab4063957a 0x143c0f040f5831e) (w 0xa3a0a3c60505c2 0x6ac534899b0392 0x1124015806483c3 0x23e414a87d480cb)) (q (w 0x1efc13f803a8413 0x3c407e8065144a 0x123c245849112de 0xb860f0872880cb) (w 0x111c0e18a7b0601 0x4ac07b8c4b051e 0x3de248848f0c0a 0x33c158820116cd)))) (q (q (q (w 0xa2c5f4815d0e52 0x1ccc1c7806505c2 0x3cc39b87350e62 0x122c2488085004a) (w 0x2fac5bb4065891e 0x1cec394872b0626 0x57415881750e62 0x21624780650c0a)) (q (w 0x4ae551850317d1 0x179a145c3e912ba 0x614394412b8256 0x17045f48421062a) (w 0x18140958c6f0b86 0x91c57e8b60830b 0x234147851f088e 0x18140ef826d05d2))) (q (q (w 0x2b6c391408d8922 0x91e14d839d01e2 0x1caa046c2590119 0x1cec44580b717b2) (w 0x13fc548874084b3 0x17fc2cd808d09d6 0xeb429882590892 0x1cdc0c287bf048e)) (q (w 0x1cd41c787310e76 0x3cc0ae80850e66 0x123c248848b00ca 0x224c3e98970811b) (w 0x1a3c17e8bd90c9e 0x2bc410980b70122 0x1d146698a25092e 0x1c9439d80f30f7e))))))) (q (q (q (q (q (q (w 0x1144399838f0e72 0x168c36840918e6e 0x125c2f0843d0d16 0x244145812b0a06) (w 0xab43918be908a2 0x2140ae808d0566 0x1cdc39a8733071e 0x122c248860501e6)) (q (w 0xea042c065091e 0x21424580270232 0x5945bf403b80ca 0x25140ed8b1c810b) (w 0x1ce2608072811b 0x107c20280c905e5 0xec08c87ba8123 0x122c06e802700ca))) (q (q (w 0x91403182f6804f 0x316c27d812304fe 0x2845f6403b949e 0x7cc0c7820b01c2) (w 0x181403987bf149e 0x181403980f480c7 0x1844f7833680cb 0x1e9c228838f0746)) (q (w 0x1ea4394874d03d6 0x1244032841b0f3e 0x326013848f0916 0x31d413f864703d5) (w 0x3762478a4f0192 0x82c45082530131 0x266302818f0c8e 0x1e9c11983a317c9)))) (q (q (q (w 0x2643cf87a903d6 0x123c26480c9028e 0x64403040c98916 0x1144109838f0d1e) (w 0x1db43d5849b06ea 0x1ca43a687b70f4e 0x1a447e40618f52 0x33c10681b3110e)) (q (w 0x62403086470416 0x18142b2837b0192 0x3262458027091e 0x2d5c0fd8c1d0fd1) (w 0x251405081c90132 0x63c323820b019e 0x18142488073091e 0x1ea41bc806081c3))) (q (q (w 0x122c24780c901c2 0x6c0324061804e 0x1c3438487050132 0x18c14b80dd00c2) (w 0x1244245802700fa 0xae40ef80888037 0x6cc0f0809d127e 0x227c0b4828f0a3e)) (q (w 0x4cc30f809916ae 0x28413b8b0700f6 0x82c450820d128a 0x1cc247818f0c8e) (w 0x18601386050922 0x179c12e80650f49 0x209459f84eb0bbe 0x1c3c3028a4f0076))))) (q (q (q (q (w 0xec03087a48077 0xde424c86910c32 0x206440d870f08a2 0x123c03e801b0eae) (w 0x122c01382970922 0x1944a280988037 0xee2488605031e 0x1861b584751486)) (q (w 0xacc13d89971121 0x7ac3d387b701b2 0x384032c79f0e52 0x46c013848f0922) (w 0xa5c2b280610916 0x24fa030c48b004e 0xec0d980690a76 0x18140c78647041a))) (q (q (w 0x126c345892f00ca 0x123c248806101aa 0x122c08d8027052e 0x63c093820c80c3) (w 0x122c30280610f52 0x31d426f850c80c3 0x1ea43cf80d906be 0x293c01d81eb0f4e)) (q (w 0x123c248806300c2 0x46c2458027052e 0x35200dc07d0036 0x242030c36b0246) (w 0x18e48d8123048a 0xee32382830075 0xa3c0c489ef1775 0x13ac21e89c707ce)))) (q (q (q (w 0x25b41d1848305ea 0x7ac3d387050f66 0xec4d6848f0f3e 0x1f4302807300c6) (w 0xa5c24d868b11de 0x6c211806107d2 0x1e9424580270922 0x6c01384230076)) (q (w 0x1ea4245807d0922 0x6c211807d0076 0x6e24580270922 0x72410089270085) (w 0x54067882b0d36 0x20643ed87a5031e 0x1244039848f0f82 0x2d201dc01b0c0a))) (q (q (w 0x1802021c0d30f16 0x7a4617812503ae 0x319c37387d51806 0x6ac02188f904a6) (w 0x63c34d89451662 0x1244039848f019e 0x207a030c01b0c0a 0x2dc0d1822701ee)) (q (w 0x1c141d1837906ea 0x1ca43d481eb0f4e 0x18411481f30f3e 0x9c14b8491091e) (w 0x1f401d801b0916 0x9fc5f18c9e8037 0x23201dc0730506 0x4401d8b770012)))))) (q (q (q (q (q (w 0x124403a894500e6 0x181403e818f041e 0x402008c01b00ee 0xa3c0e58b3116f6) (w 0x83c0bd8011160a 0x47c4a2807515ce 0x1244039818f00ee 0x4603e801b0c0a)) (q (w 0x1ec41bb802101b1 0x311c4f787b30a1a 0x1e7c00d807f01ee 0xe8c3b687a103d6) (w 0x7cc62b848f0f4e 0x1ca43d481510922 0x6e24580270022 0x2f640c483f30f31))) (q (q (w 0x1cc00d803b074a 0x1f43cf86050922 0x6e008848f03d6 0x1d340b881290ffd) (w 0x334c1f9844903a6 0x7ac05b87991116 0x1b62010c48f0f4e 0x8bc2c782f507a6)) (q (w 0x6cc44f84ab09ce 0x25bc20d818914d2 0x6c40f802117b2 0x7ac3d3838f0746) (w 0x1e7c39487a902a2 0x1f400881f318ae 0x12442458073004e 0x1e9a008c605091e)))) (q (q (q (w 0x23bc0a0896d0226 0x28743458069016e 0x5441bb827d03ee 0x1e9c19582908037) (w 0x62c18c844908ca 0x1ea405e8a750f62 0xf9c1fb82f50036 0xa0c0c481b30f6e)) (q (w 0x1dec3d987a50f5a 0x9439480110f3a 0x9d40c989488043 0xfcc4b787990216) (w 0x1eb4010841b1772 0xc241f340218f3a 0x6c13e82f50d1e 0x9ec1fb801102a2))) (q (q (w 0x1e9c0fe82c28037 0x2c4238814d0542 0x15dc53a8705135a 0xfdc13d801b0f52) (w 0x43c0c483a50f6e 0x3143cc872907e6 0x1ecc0108bd9016e 0x1e743d687a50ef6)) (q (w 0xc404240218022 0x2dfa013c5610392 0x4430340318ac2 0x86010803b8ac2) (w 0x24741ef832b0d4d 0x1ea2030c0f10216 0x1edc3948ae90036 0xf640628b090f66))))) (q (q (q (q (w 0x2ee40a08189091a 0x2d2c5a781bd082a 0x4414781d1022a 0x7ac08987a50f5a) (w 0x59200dc0210076 0x6cc5b58a47005a 0x25bc20d818914a2 0x1eb43cc8bd90282)) (q (w 0x6c124879d0aba 0x8401d81eb0226 0xd0c0b4401b8022 0x18e23288ea8043) (w 0x135c19f82ff1095 0x311415b85fc80cb 0x5cc418801510b6 0x2162039c4c5098e))) (q (q (w 0x123c26b804f01ce 0x1f8c656883f00e6 0x1ce26084c3117a 0xbbc031811300c9) (w 0x131c1b7880105e2 0x1314260812d195a 0x106c039848b0fc6 0x5dc0bc8173084e)) (q (w 0x1c407880ba80c7 0x12c2fe84490542 0xcac42d88eb03c6 0x18c4188015071e) (w 0x1cc24582030e76 0x21343c0885105f6 0xdbc45e8cad025a 0x1304213841b0fc6)))) (q (q (q (w 0x131426184c705d6 0x5dc0bc81731002 0x18e24789168097 0x8aa032c8d90931) (w 0xf541d082e9076a 0x12c17940718146 0x1d602589c280e7 0x32009c04b0025)) (q (w 0x12c18d400d8096 0x216025834c80ff 0x105a044c04b06ad 0x12c36f408d8096) (w 0x2660258b568123 0x8d204ec04b1771 0x12c4aa40a18096 0xbe025802e8147))) (q (q (w 0x2fb2058c04b1751 0x12c07740b58096 0x326025825e8177 0xfd206ac04b1371) (w 0x12c1fe40d98096 0x386025810881bb 0xb3a073c04b07e5 0x12c0ea40ef8096)) (q (w 0x3d60258bba81e7 0xaba07bc04b094d 0x12c0cf41018096 0x12e02581588213) (w 0x5d413f802f0749 0xb2c16381f4822b 0xddc0a582f88237 0x11b43fc875310f6))))))))) (q (q (q (q (q (q (q (q (w 0xb24163844908ca 0xdac2458c848247 0xb1c43d83630ff2 0xc143eb41258592) (w 0x2a0a093c7bd04ae 0x26cc1ee80730666 0xb143228193022e 0x1ef412b83cd0aba)) (q (w 0xce44c28ba480e7 0x157409382bb00e6 0x10a43eb411784ae 0x1ef408b846100e6) (w 0x202c10a8a1880e7 0x119c234881505ca 0xb2422480d508ca 0x201c3de82cd058a))) (q (q (w 0x1641f587d681ab 0x1ef406a81110886 0x100a02cc073090e 0x1cc3de87d7047e) (w 0x166243881700b2 0x175c077827b0e5d 0xd8c1bd83e90e16 0x1b8c50c8815024a)) (q (w 0x1a8c44186690d62 0xb1c32984ed0d52 0x202c16682c50592 0xd72039c4870ee2) (w 0x2054232830b0a62 0x201c16682c91432 0x18ec310806c81ab 0x132c26984f102fe)))) (q (q (q (w 0xc00082cd058e 0x19a41b1836906f6 0x35435986b7136e 0xb1c40380731022) (w 0x121c3b8880b0592 0x121c1b080591006 0x2dc04140598f42 0xfbc64e872f1022)) (q (w 0x19941c088ed07e2 0xb24163887b06ee 0x1b63f887bd0596 0x1643fc87bd047e) (w 0x149a039c80b0fae 0xf341ec86450672 0x1244144855d04ae 0x20e3de822d063e))) (q (q (w 0x1ef411684911119 0x1cbc0a8826281ab 0xb1c143840f07d2 0x1cc02c87f90592) (w 0x35403940ef9016 0x48c06140d581de 0x201c50c8815010a 0xb3416280d50106)) (q (w 0x21ec33186b100e6 0x202c16480590ff2 0x4342204083858e 0x201c50c88150246) (w 0x200c14486630d62 0x26dc04188110ca6 0x1643fc887b0cca 0xb3440582c70592))))) (q (q (q (q (w 0x1cc11687bd0922 0xe3419c839e810b 0x21412b83cd0c8a 0x204432988030512) (w 0x21ec33289b70106 0x1ef416682c9058e 0x124440580590ff2 0x1e8202cc073045a)) (q (w 0x16424780738ee2 0xb2c164806480b3 0x23e40e3804280cb 0x8fc3d0818f0242) (w 0x1dec02c87bd0472 0x2052021c7d711f6 0x20e02c87f5002a 0x175c36e82790c5d))) (q (q (w 0x226c37184cf049e 0xfbc08d867711de 0xb6c00082cd058e 0xb341638570810b) (w 0xfc451f872e81ab 0x11f2077c7bd07d2 0x204415580ef01aa 0xb6416384eb010a)) (q (w 0xc00087790ffa 0x200c02c87f505ae 0xd52042c5e90086 0xaac03f86bf06b2) (w 0x8e43eb407f8802 0x35602c87bd0d7e 0x8dc15a83ff08fd 0x2c412885fb0bfa)))) (q (q (q (w 0x3544d2853f043e 0xb14042807f0f1e 0x1fe43f8804300b2 0x1ef42ad86070916) (w 0x69c2c587d680ff 0x1641aa85fd0d7e 0x1ef42ad86070086 0x21603f854b05da)) (q (w 0x36406a81a706a1 0xaac128878f029e 0x181c03f854b010a 0x156c3de804300b2) (w 0x1ca021c7a10106 0xd8a021c0430922 0x30c1b5881518ca 0xb2416384070d32))) (q (q (w 0x8c021880b059a 0x30c40a407380b2 0x28ac03283e9089e 0x1cc3fc837703f2) (w 0xb2416383e10046 0x8fc021880b0fea 0x19602c87bd100e 0xddc0fc83f11455)) (q (w 0x202c16482c70ff2 0x1e82039c72f0086 0x16403282390072 0x157c3d040658f7a) (w 0x1fe478806580ca 0x8fc482821900e5 0x1ef403f87f100ca 0x1ce06b87bc80cb)))))) (q (q (q (q (q (w 0x1b43fc8a230f41 0x8fc021880b00e6 0xb8c624407f8f7a 0x204416682c71006) (w 0x2dc039807f0fe2 0x1ce03280431016 0x1fe18784db11e1 0x191407a82b10209)) (q (w 0x64c03f82430732 0x8fc13881a50106 0x1fe3de8073061e 0x21ec1b184a30ff1) (w 0x1aa444b866907d2 0x1fc401865309da 0xb2416384910046 0x1944088059059a))) (q (q (w 0x9c413b830f02fa 0x202c3de823f00e6 0x300430340238086 0x4143fc848b0032) (w 0x8e42c5806d06fa 0x10c40580590046 0x8fc13881a50106 0x1f5c3de8073061e)) (q (w 0xcc20e83e48047 0x3e41b286451376 0x8c07f80fd01f6 0x4ec3de80d70922) (w 0xce24887bd01ae 0x9406281ef02bd 0x1f5c16283f10e5e 0x262021c7bd0f42)))) (q (q (q (w 0x1dc62781bb1496 0x1c2c2ad84450442 0xe041bb83791016 0x1f5c3d080fd0086) (w 0xb2416380330fe2 0xce3de87f90596 0x6dc0e48519100d 0x202c3858999088a)) (q (w 0xf2c13183790cee 0x32b43f880430702 0xb2416387d70f42 0x52c3de82cb059a) (w 0xce3fc80330ea6 0x27f45a981ef0c89 0x122c3eb87a1018a 0x56a021c0330f7a))) (q (q (w 0x5fc2d486390c6e 0x21f42c4858f0336 0x19cc44d897309a6 0x1cbc1fb83cb0cee) (w 0x1f5c65687f10086 0x416682c71006 0x1e843de82cb000a 0x33a002c0231022)) (q (w 0x1e8401980230476 0x1600280438f7a 0x134c43e819b02fd 0x600082cd058e) (w 0x66c31e8567020d 0xd8c269800106ba 0x1b5c469889b1332 0xb2416385750b12))))) (q (q (q (q (w 0x8c16b82cb059a 0x163c0cd83b88003 0x134c43e835d0a32 0x19cc44d899912e6) (w 0xb3416482c70cee 0x8c16580030ffa 0x2cc0a04003900e 0x163c1b4822f00d2)) (q (w 0x226c35486d70cd2 0xfa42ef84eb0996 0xc64e83cb016e 0x1fc41b080010b46) (w 0x10c656848b1006 0xb2c16682c9058e 0x17343d080330046 0x600287d70f7a))) (q (q (w 0x1fa2001c1870019 0x15fc1c44005812e 0x112c33a4023877e 0x1eca019c001089a) (w 0xecc1fc4005800a 0x4bc5964043884a 0x1f1c1ed83650eee 0x10c25684d302fa)) (q (w 0x2041b087e70d7e 0x1f6c17d84c90f3e 0x2cba02cc7bb0a12 0x31a032c7df0b2a) (w 0x16425781e90372 0x194245808d06c2 0x1e7c1e786771136 0x1f6c17d80250fb2)))) (q (q (q (w 0x47202cc7bb0a12 0x1afc1fc87dd0656 0x11241d984650fce 0x122c252808106c2) (w 0x1641f48c8b0fbe 0x1eec28487db0f3e 0x227202cc4c9004a 0x1f743e383c702fa)) (q (w 0x10c15e87770722 0x1afc034807b00f2 0xd8409f80f10fce 0xbec264879f0102) (w 0x2dc3dd85090fb6 0x151c1938b9280db 0x322c15f8a2b037e 0x1f743ef859506ee))) (q (q (w 0x164036848f0916 0xbec012879f0aca 0x1663dd85090fb6 0x25fc3f38c8b07d9) (w 0x122c3ee847b0fbe 0x1e7c2ad87db091e 0xdac2ed867d0c0e 0x15344bd85810afa)) (q (w 0x1643f4855b0436 0x1eec28487d90f3e 0x1e41cd4059804a 0x44035842d02c6) (w 0x15841a4818f150a 0x1522036c7bb0f3e 0x42435f83210122 0x6d41c48397116e))))))) (q (q (q (q (q (q (w 0x1ce30282ab084a 0x168c4818ac9137d 0x32c4ba8b01045e 0xe3c0be8b9b0fce) (w 0x1f740398c0705aa 0x1f643cf848f0916 0x1b43f287bb0fb6 0x1f740be8af280e7)) (q (w 0x2ddc0218111180e 0x27a407887e70d7e 0x164039808106c2 0x283403687e505f6) (w 0x14243ed87d90f3e 0x2fcc1dd40438f76 0x1f9c35f87e50fba 0x2a1409f80f10222))) (q (q (w 0x1f6c3cf808106c2 0x32a02cc7bb0a12 0x226c26584d1182e 0x1f9451682fb0cee) (w 0x2b8c18f8011071e 0x2dd402c848f0fba 0x28427583e916ee 0x5d44e38c7504fe)) (q (w 0x1f6c3ec879f0086 0xaf2021c7bb0a12 0x1eec24780810206 0x1dc43f440598f3e) (w 0x1543ea87e512d6 0x2dc06680d30eee 0x2abc09f859f0e9e 0x2043f685090fb6)))) (q (q (q (w 0x1d3a02ac79f0f76 0x4bc28483e90da6 0x1ec03c87770136 0x1e7c3dd808100aa) (w 0x24dc52e837e80db 0xe40e7407385f6 0x1f7c03680730c0e 0x29447c87e5009e)) (q (w 0x1ec03c812f0eee 0x204078805500d2 0x1eec28487db0f3e 0xe63f680590fba) (w 0x14fc57382210145 0x7dc19587e90fce 0x1eec3a8824d14ae 0x1563cf80770fbe))) (q (q (w 0x9d401282530519 0x3ec07c818d16ee 0x3c4098805511be 0x18143ee87d90f3e) (w 0x10c01c848b194a 0x1eec284805903f6 0x884026803c80ab 0x2dec03287e9088a)) (q (w 0x4dc05b80d3018a 0x2e7c384807700aa 0x18143f687d90f3e 0x10c01c848b194a) (w 0x1f6c17d805903f6 0xca01ec7bb0a12 0x190451e85d50496 0xdcc3c7868b0dc6))))) (q (q (q (q (w 0x167c2ca87e911de 0x31403283cf0e5a 0x1f843cf80b7019a 0x1f7c3f687dd002a) (w 0x10c01c848b194a 0x1f9417d805903f6 0xce3dd85090fb6 0x1afc138825b0a9d)) (q (w 0x28341288399046e 0x10c3cf87bb0f1e 0x156019805903f6 0x95401580a71729) (w 0xae128823704e2 0x196481828d04e1 0x6741268c2f057d 0x304c5bb80fb00ae))) (q (q (w 0xac50680650482 0x1a4019813700aa 0x1e7c3f282fb007a 0x18143ee87db0fb2) (w 0x10c01c848b194a 0x1eec284805903f6 0x304c09a839a8057 0x17fa019c79f0f76)) (q (w 0x94411b8c37043a 0x1ac2168033141a 0x14243cf802b031e 0x7ec02180390f76) (w 0x169c00b402b80b2 0x8942a084cb15d6 0xbec3ba87e70196 0x28b433b89991136)))) (q (q (q (w 0x5e00087e5071e 0x14ba019c1990969 0xddc276856f0582 0xf651686770c32) (w 0x28341258033002d 0x5ac01e87e90f1e 0x1f9451688ef0d16 0xac008838f05aa)) (q (w 0xe424587df194a 0x1f740fd80430fda 0x1eec28487db00b2 0x221459f40178f3e) (w 0x1fb42cf84ed0bae 0x197448383308057 0x240430982dd08ba 0x25400f80670462))) (q (q (w 0x2dc4345868d008e 0x7dc297827d04c6 0xce00082fb06ee 0xca01ec28518d9) (w 0x1fbc3ba87db1916 0x26d2019c1fb0856 0x288c3ef404382da 0x5341bd82f5143a)) (q (w 0x143ed874f09ce 0x2f7c0d780b70e5a 0x3cc58d81190096 0x5bc0b880cf0682) (w 0x1c243dd85610302 0x11e00b879f023e 0x8447c83170fb9 0x1f6c2928011071e)))))) (q (q (q (q (q (w 0x3a45c482570f16 0x11c34d8b3114a2 0x158400b81810fb2 0x1792010c7bb0f3e) (w 0x2f7c53586850526 0x140c15383c517aa 0x1eec010835b0506 0x7ea010c0170f3e)) (q (w 0x1a6c020805580b2 0x1f6414183c51662 0x1e7c3dd80170302 0x1d3c4b580048083) (w 0x35c277859f0fb6 0x9cc59880b7018a 0x1eec00b81810fb2 0x1f9402bc7ed0f3e))) (q (q (w 0xe3c02c87dc80cb 0x16603280e90fb6 0x13bc2ad814302c1 0x5c0c087d91146) (w 0xe2033c79f0f76 0xac05b89a91476 0x10b4033800512d6 0x6ac3a787db00b2)) (q (w 0x19413b828101d2 0x843f280410fda 0x1e7c3dd80170302 0xa0c30280388043) (w 0x1dda01cc0170f76 0x83403d88a1085a 0x5c0c081ab0072 0x88a02cc79f0f76)))) (q (q (q (w 0x12c417a86d711a6 0xac3f2803107ce 0x1dc02c8b070e12 0x834450806900f6) (w 0x6cc3a780391712 0xa0c14080e90356 0x1e7c00b81810fb2 0x1792015c7bb000a)) (q (w 0xa4c27380470d0a 0x34c64181af00d6 0x2f543238bdf0782 0x5c0c085611636) (w 0x15a018c79f0f76 0xc601887e50082 0x152010c0210056 0x1e7c0108031183a))) (q (q (w 0x2a413a4021802e 0x13bc10f8067160e 0x5c0c087d91146 0xc6010879f0f76) (w 0xe2c018802b00ad 0x54c03a40398042 0x10606b89ff00e2 0x1f7c2ca80230065)) (q (w 0x35c34d87cb0082 0x9cc598826f076e 0x1f9401c803d078a 0x1e7c00b81810fb2) (w 0xc401587bb000a 0xf0a011c0210716 0x2f545ef83c10532 0xc401580230ac2))))) (q (q (q (q (w 0x5c0c080210716 0x7aa00bc7bb0f3e 0x102c073826103ba 0xfac5ea81890382) (w 0x43c204823f0706 0x5c16983b716c2 0xb4453083d68043 0x2d8408780210022)) (q (w 0x8600b82d3076e 0x1edc327827b0751 0x31402f86f70e52 0x11243a689170116) (w 0xcd407083c90f62 0x39c0f587b90492 0x8411e8b610382 0x5c00d816f0022))) (q (q (w 0x7aa011c7a50f46 0x1e640e080e7169e 0x6c0b7802304e2 0x1a6c0134023802e) (w 0x23dc0c78027819e 0x3d2011c0170046 0x43c1308b0d0382 0x2f540c489490826)) (q (w 0xe0c19e836d04e2 0x840118385047e 0x1dec0024021802e 0x39c0f5848f0042) (w 0x1dea011c0170312 0x5c01183830022 0x2d82011c021000a 0x1e8c011879912b2)))) (q (q (q (w 0x9c0254023802e 0x1401188f7031e 0x8628480170042 0x5c24783c9122d) (w 0x17841b387b68047 0x1c141c9837b0bee 0x734034806f00a6 0x1409b8017088e)) (q (w 0x25d43d881cd131a 0xbec01187a7071e 0xb543d785090f4a 0x275c1178017021e) (w 0x7aa013c0090042 0x8e28480270046 0x1e9c24581d1169d 0x19e41e783b103e6))) (q (q (w 0x1ec425684d30d52 0x2dc062826b032a 0x65c0b781a90046 0x1e9417d80170012) (w 0x5f401087af0a12 0x9e03180168047 0x151c1d78c610725 0xe3c4ba87b10386)) (q (w 0x9c0f587a70562 0x9c4565802f045e 0x5f401187991292 0x1ebc28487a5002e) (w 0x7344c640238042 0x71402787a88057 0x163c3d3838b091e 0xac3d884ad0d82)))))))) (q (q (q (q (w 0x25cc37183a90f72 0x141e7867311de 0x1ca4049827b07ee 0x34c062810f045e) (w 0x2cc413787b7016e 0xb5401183a504e6 0x1e9417d87a3002e 0x8e01087af0a12)) (q (w 0x23c1f5848f1325 0x5c1b68949021e 0x2bb43d3402b8042 0x4e43d3402f8cee) (w 0x44c0de89168063 0x8c0154033802e 0x8c066853c8047 0x1fda011c021002e))) (q (q (w 0x24940f68975071e 0x5f4117823f0d4e 0xb4c3f988050182 0x57c1398271001e) (w 0x23dc284802103de 0xec2007c0170046 0x12b43fb84d31276 0x1a9c18281ed05f6)) (q (w 0x25e4493865116ee 0x5f406980b711ee 0x5c0118abf0d7e 0x1bcc010800f04d6) (w 0x3c1358023002e 0xe3c44e88088057 0x2ddc05f830505f6 0x1e2c4bc89270ca2)))) (q (q (q (w 0x3c40878113123a 0x23dc010817d0056 0x3c06980170046 0x3dc04980048057) (w 0x21bc49383250ca2 0x23dc010810f052a 0x3c06980b70046 0xac1378017074a)) (q (w 0x12b446387f68073 0x1dac169880903da 0x2c444938651070e 0x34c05b802311ee) (w 0xb541d2800f018a 0x8bc01080170706 0x3e01c802b04de 0x3c03c80ed0279))) (q (w 0x3e01180170072 0x8e41d8893500c1 0x4bc3c5891d035a 0x3a405b80d304d2) (w 0x5c089810f001e 0x43 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,67),(1,9187320822455069933703),(2,16107626608),(3,35363515423647906922577926),(5,552177781555665661646884388999),(6,98967590600839),(7,1507511),(8,15503974515),(9,98967590600843),(10,1024091),(11,186),(12,1139534413333717165),(13,1040449174217523315),(16,6752296546134771163223),(18,1515673),(19,14698070158),(20,199027308847139),(23,12655448314948212244522),(24,4503234726461606954347415701487703),(25,70730351788230509967065203),(26,891813343278465159),(27,3122240455364105195389349438561857214248787978),(29,15503581299),(31,900821640501395593),(33,309519165923712734732107513888),(36,1085463728604979342),(45,58639802135330033620893830),(48,856725236245711023421824852055),(62,182),(68,626472621950201667229092167795),(73,4464621029226291863574),(78,842273747646120104),(79,1630361895557537869),(89,6899906540167461298326),(90,98967590625448),(93,9334894775043940892811),(94,15101239470),(95,8670987648018593210506),(96,129205704024239),(100,71937986182618902122774670),(104,71031550081333810697650330),(109,1634928167951753242),(110,1013430876666085521),(111,9335065914029274144883),(116,1761465),(117,6899870505321450553478),(123,72844680538322124993282214),(128,6899915544067912818842),(138,1121499123834855559),(156,549690716404177469393544609879),(164,138554170359914),(170,80273610948643),(176,873792345753075846),(178,124804368777350),(179,14499591230488700059682),(191,161630893957126),(193,626472622134709627167687671923),(195,1121499123834757255),(222,4746633558828518260668009528025203),(236,126458937917542),(243,1666451723256750181),(245,16913219758),(246,1053962723422060682),(247,842273747377504395),(248,35363515423647907258122246),(249,1008923975953350745),(258,8597025012095827361942),(260,69822365989283351690920078),(284,8338910223695779127410),(287,102816619585650),(362,15436898419),(367,14499591248083033849922),(385,56523849896095908864639110),(387,126458200129735),(391,842273746773524594),(398,7896107292887120011378),(402,100615448510488),(411,128654538137675),(413,71939609554648032546726002),(419,183624683593798),(421,8486511163792654278743),(423,126941195970631135958482956),(425,16040280206),(439,1099002566443196530),(447,34760417753075723381899278),(458,8670811988390866763918),(467,103371644061205084827746391),(472,12618090917005437362198),(478,9335110950026084720754),(495,12765664862997775466522),(497,1139514621990125736),(499,1044962120431878259),(501,842273747041992818),(509,842273745968218226),(516,846779546565034098),(518,9335137971623983227054),(520,56524034345510701504708722),(525,98967724851368),(534,100616455217266),(606,2454431560583041301546289728946210),(672,34760602292582301121052759),(722,32342381646398030214414350),(773,14499438098204019736582),(781,3547457),(787,3547417),(807,3449209),(808,1035908187906162790),(831,3416411),(836,1116972981198831736),(848,247615514018863101733507317766),(851,1053922586415644778),(855,3383659),(863,15705358563),(864,111829881547431942942285874),(874,3449203),(893,34760417753075723381850138),(915,684627416971264024),(962,981864992377716826),(965,124806851911818),(972,100616992120970),(973,1134987379708313724),(1060,8634085150470546735193),(1089,3383655),(1101,3481959),(1102,284758551601751306392154980378),(1115,139104596893867),(1124,963850593868234838),(1129,3481935),(1142,3449175),(1143,3383639),(1166,102814740168794),(1171,100615448510550),(1175,3383631),(1179,34760011924706101771681818),(1188,95667310641286),(1191,1080983763846643793),(1202,1085498367650693229),(1207,102816753819802),(1208,13872496542212319518776),(1209,3416435),(1221,13872496541113814548536),(1228,3481963),(1234,1139543212648366256),(1235,122060489121946),(1237,981870490875019297),(1238,131953073455153),(1254,13872496542762007986201),(1284,1071983718934585510),(1289,120409141239986),(1290,284755528844466903997535723546),(1301,3579064711052293357600),(1315,842273746773524627),(1318,7261357683376656222094747609677830),(1323,29319808829433623911571482),(1330,12618090917005437370455),(1338,15772475614),(1373,5132029044302060292531397067882630),(1397,1630361895557619754),(1402,36574175471422335722242073),(1427,108203325485551235583762519),(1447,120409074057386),(1452,123706803404945),(1458,15973335130),(1471,8781690634858845749382),(1472,16040247438),(1473,14698102934),(1499,124806650757288),(1521,1121521114201645228),(1545,16644513965),(1560,139104060121269),(1583,8670987650767372263578),(1594,1139547609419407541),(1613,103371644061172647422779414),(1616,8634040080387332194393),(1617,7158178974346951868550),(1630,102816619479187)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1872407 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x7c02280b9000d 0x2bac1e886c10b12 0x266447686d506d2 0x12b4341868111a6) (w 0x1a9c030838f0656 0x43c48e81550e4e 0x417d80170216 0x162402281f0800f)) (q (w 0x12b457586c106d2 0x41c782fb0656 0x21a463a8002803f 0x5244248ca10032) (w 0x3c01280e9002e 0x1b5400f402387d2 0x1a0c34088d31332 0xcac44e83df02ae))) (q (q (w 0xd200fc38f05f6 0xc345ac8307007e 0x285422a86a11086 0x2e40a289370df6) (w 0x1e4439f87630046 0x3c4074801f109e 0x7401082fb01fa 0x132416a80bf000e)) (q (w 0x9400b8113021e 0x2d64421401f801e 0x8c01b84510e32 0xcac196873f0ec6) (w 0x10cc21781e70652 0x266433f89730052 0x19ec33b86730c4e 0x9dc1c7801f0762)))) (q (q (q (w 0x8407e80f101d2 0x132416a80bf000e 0x9400b8113021e 0xd3a00fc001001e) (w 0xcbc1a3809f0a6a 0x182c16f816700ba 0x2ac188817f0c72 0x132c0d080ad015e)) (q (w 0x266407280e309a6 0x23b431388d31136 0x132464d867b0cee 0x8e00084ad05f6) (w 0x8441bd82a90085 0x37c1038005107a 0x3438882950ab6 0x122c5ac80b30c0e))) (q (q (w 0x20ec4168187022a 0x1ec13b83f707e2 0x26ac39a8759031a 0x44c007802501fa) (w 0x156c002400d802e 0x1ec1088217041a 0x27413a4029831a 0x156c0c1402b802e)) (q (w 0xac0b881870192 0xa84154883d0032 0x2d6438880290586 0x63403d800f04ee) (w 0x220c526402b802e 0x126c515868b065e 0x1e0c00e802b105a 0xae0008835095a))))) (q (q (q (q (w 0xde44a780490e21 0x175c4b884bc806b 0x14c428a86b30c9e 0x45461881b71076) (w 0x156c41e80c9041e 0x1415182a9054a 0xa41bd83710586 0xd44168b590e22)) (q (w 0x1ec00782770056 0x12b43c18017031a 0x1462014c001106a 0x182c1978369008a) (w 0x132c0cd817f0c72 0x24bc44186af09a6 0x8c05c80290c96 0x26ac41a84ad001a))) (q (q (w 0x1e0c41787590e6a 0x2fc003801d003e 0x3c012827705aa 0x5c07e8113021e) (w 0x401082fb0992 0x1c11f80b2800f 0x2bd2003c0170042 0x10343db800507ee)) (q (w 0x1afc1de8bb717c6 0xc3c11c817d034a 0x1ca417d84c901d2 0x5c0f5800f004a) (w 0xe08a8002801b 0x2e4350830d0112 0x189c06e8705006e 0x1ea433d80bd0032)))) (q (q (q (w 0x112422c8455065a 0x24dc37d8a1514ca 0x1e8c17d8277002e 0x51400e876d0f56) (w 0x400780250e52 0x6400187b68003 0x3a400b81f307ee 0xe00780250e52)) (q (w 0xc37d8001066d 0x7ac3d3874d001a 0x3c400387991292 0x3f40858113021e) (w 0x28543d44001802e 0x6c00181450032 0x25240f587a70e9a 0x9407487af0e52))) (q (q (w 0x44c08780f1001e 0x400b80fd0216 0x51452b8840800f 0x20cc3b081d90656) (w 0xe54104885d0e7a 0x3c01280d300f6 0x5c07e811301e2 0x43c01d8650801b)) (q (w 0xd2a00cc0170216 0x1ec006820903b2 0x5c003801901a6 0x1e000800f004a) (w 0xc3c05981930f5d 0x8fc11c81650f16 0x3c0748001000e 0x5c0858113021e)))))) (q (q (q (q (q (w 0x17fc06d8aea8003 0x83c156825d036e 0x12b45c080170192 0xc3c41588231042) (w 0x63400a83950412 0x2324493881900f6 0x44c08580010f4a 0x3a400b80f1021e)) (q (w 0x25bc0054001801e 0x24069807b0282 0x1e000800f002e 0x3ac005ca471191) (w 0x1e94003801703de 0x16a006c00f01d2 0x5c00680cd04ce 0x1e9400387f30002))) (q (q (w 0x2a006c00f01d2 0x1c0068079124e 0x3c07480170f4a 0x328c000829e8017) (w 0x5c3f9800d00f2 0x3c07487a5000e 0x640ff800a8033 0x3c07487a5001a)) (q (w 0x1c21684108017 0x1692006c017038e 0x7b43c280198656 0x194416984ad05f6) (w 0x2c00081610d4e 0x1a401d8cbd036e 0x5c0e481c7000e 0x25bc00b401d801a)))) (q (q (q (w 0x1a2200fc001001e 0xc9432882830126 0x50400280b7019a 0x32405a86050ab6) (w 0x3400e801b003e 0x5c00381bb038e 0x2c000800f01d2 0x760008352801b)) (q (w 0x14c416185851359 0x26643828515029a 0x19ec33b80870c36 0xbd418e83cf1412) (w 0x6ac0d981b10676 0x25bc05b82a10026 0x2dfc1fd84090956 0x407482770036))) (q (q (w 0x9439481b70016 0x704004801d001e 0x5c0e687b1009a 0x220c5934009801a) (w 0x2dc2eb83fb0dc6 0x9dc00b809309da 0x2c1fb8001001e 0xe9c256802e803f)) (q (w 0x400b83fb004e 0x2d92010c7af0016 0x168c1b784ad15d6 0x23bc4cc86e3139a) (w 0x8405b83cf0cee 0x243d786bf05f6 0x6dc005827707ee 0x7400780250e52))))) (q (q (q (q (w 0x3400b81cd0f62 0xa0c13f80128013 0x5c0e080090f6e 0x4da004c00d001e) (w 0x3400080090f32 0x14371898a8013 0x7ac1d389a511de 0x1ebc005800f04ee)) (q (w 0x6cc3db80139706 0x70c20d82830356 0x400b83fb001e 0x1e9c24781bc803b) (w 0x1ec42568019148e 0x1a40db800f01d2 0x24028879907f6 0xbec0008017001a))) (q (q (w 0xa0c3db40198016 0x70c00e841b07ee 0x2c00b87af0032 0x1e6400780250e52) (w 0x66006800900a2 0xb445b85db07cd 0x70c0de816103d6 0x6c0088a471826)) (q (w 0xfec3d1800f01d2 0x3400480510f32 0x62004c001002e 0x3c00b800912de) (w 0xfdc00940098002 0x81414181ab0f6e 0x9439483eb0836 0xa7c133896f0016)))) (q (q (q (w 0x3c00b80010012 0x3462f813a801b 0xb54007829f04ce 0x400b800907d6) (w 0x2aec0018138801b 0x6f40f587a70176 0x400780e9002e 0xe3d887a30016)) (q (w 0x123c14e82b103d5 0x502009c001002e 0xfac0b780130006 0xc2001c001002e) (w 0x3c0748017037a 0x4e3d8800b0002 0x160c3d3836b06fd 0x1a40098605091e))) (q (q (w 0x25942a040138016 0x9c0a087a70c0a 0xfdc00f80050026 0x81414181ab0f6e) (w 0x9d411980030836 0x241f5800b148e 0x9439480170002 0x343d887af001e)) (q (w 0x2e14f80168007 0x6f2006c2b10539 0x50400681eb14ea 0x99c001801b0022) (w 0xfac074800b047a 0x5c00780010012 0x99c06880328007 0x123c5a789a7047a))))))) (q (q (q (w 0x241f5800f01d2 0x360018001002e 0xac440982830139 0x54328879b003e) (w 0x1e1406088090076 0x7bc0028ca30e4e 0xa7411e826701ee 0xfac0078025053e)) (q (w 0x1c00080170012 0xc0a001c00d0006 0xc1348265000e 0x160008017001e) (w 0x400b83e30535 0x3c0018265034a 0x7940804007800a 0x2c00381eb1426))) (w 0x40018265000a 0x3e8017001e 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1716 := (m.upC 33 0 [32, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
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
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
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
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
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
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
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
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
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
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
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
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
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
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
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
  intro h31 h32 h39 h55 h59 h61 h79 h80 h95 h96 h123 h125 h128
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u29 := (R u63 (R u32 (R u31 Z1557 31) 32) 63)
  have u27 := (R u63 (R u32 (R u31 Z1560 31) 32) 63)
  have u23 := (R u63 (R u32 (R u31 Z1562 31) 32) 63)
  have good : Claims4 f s1872407 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z4090,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1168,Z2252,(R (R Z3227 u125 125) u128 128)⟩,⟨Z361,Z1428,Z2378,Z3737⟩,⟨Z650,Z1781,Z2681,Z3898⟩,⟨Z948,Z2052,(R Z2909 u128 128),Z3996⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4118,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1218,Z2271,Z3388⟩,⟨(R u65 Z446 65),Z1500,(R Z2482 u128 128),Z3784⟩,⟨Z695,(R u98 Z1839 98),Z2738,Z3917⟩,⟨(R u18 Z986 18),Z2112,(R (R Z2964 u123 123) u125 125),(R Z4020 u23 23)⟩⟩,⟨⟨⟨Z194,Z4135,Z194,Z194⟩,Z1277,(R Z2325 u125 125),Z3524⟩,⟨Z541,(R u32 (R u31 Z1614 31) 32),(R u98 (R u82 Z2577 82) 98),Z3823⟩,⟨(R (R u79 Z776 79) u95 95),(R Z1904 u103 103),Z2782,Z3936⟩,⟨Z1057,(R u98 Z2161 98),Z3003,(R Z4039 u27 27)⟩⟩,⟨⟨⟨Z281,Z4155,Z281,Z281⟩,(R u82 Z1332 82),Z2356,Z3680⟩,⟨Z571,(R u98 Z1730 98),(R Z2641 u123 123),Z3854⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1950 98),(R u127 Z2850 127),Z3955⟩,⟨(R u18 Z1095 18),(R Z2219 u123 123),(R (R Z3119 u123 123) u128 128),(R Z4057 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4094,(R u65 Z24 65),(R u65 Z24 65)⟩,(R Z1177 u95 95),Z2256,Z3317⟩,⟨(R Z403 u80 80),Z1440,(R u127 Z2414 127),Z3756⟩,⟨Z654,(R Z1794 u103 103),Z2693,(R Z3902 u29 29)⟩,⟨Z952,(R Z2060 u103 103),(R (R Z2933 u59 59) u61 61),Z4003⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4122,(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z1232 u96 96),Z2275,Z3445⟩,⟨(R u65 Z452 65),(R u32 Z1516 32),(R (R Z2486 u80 80) u128 128),Z3791⟩,⟨(R Z720 u80 80),(R u39 Z1854 39),(R Z2748 u125 125),(R Z3922 u23 23)⟩,⟨(R u82 Z1000 82),Z2117,Z2969,(R Z4025 u23 23)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4139,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1286,Z2329,Z3613⟩,⟨Z546,(R u34 (R u1 Z1666 1) 34),Z2594,Z3829⟩,⟨(R u32 Z791 32),(R u34 Z1916 34),Z2789,Z3941⟩,⟨Z1064,Z2185,Z3016,(R Z4043 u27 27)⟩⟩,⟨⟨⟨Z300,Z4160,Z300,Z300⟩,Z1375,Z2361,Z3686⟩,⟨(R Z613 u80 80),(R u98 Z1736 98),(R Z2646 u123 123),Z3861⟩,⟨(R u82 Z901 82),(R (R (R u39 Z1984 39) u47 47) u55 55),(R (R Z2880 u55 55) u64 64),Z3959⟩,⟨(R u82 Z1113 82),Z2223,Z3177,(R Z4061 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4099,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1182,Z2261,Z3325⟩,⟨(R u1 Z417 1),Z1479,(R u127 (R u79 Z2427 79) 127),Z3761⟩,⟨(R u79 Z659 79),(R u34 Z1815 34),Z2700,Z3908⟩,⟨Z962,Z2077,Z2946,Z4007⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4126,(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R Z1256 u27 27) u29 29),(R (R Z2300 u47 47) u61 61),Z3489⟩,⟨Z486,Z1535,Z2513,Z3803⟩,⟨(R u79 Z763 79),Z1877,Z2753,Z3927⟩,⟨(R u82 Z1010 82),(R u98 Z2145 98),Z2989,(R Z4029 u23 23)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4144,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u18 Z1308 18),Z2333,Z3620⟩,⟨Z554,(R u98 (R u65 Z1692 65) 98),(R (R Z2619 u55 55) u59 59),Z3833⟩,⟨(R u32 Z796 32),(R u98 Z1932 98),Z2802,(R Z3945 u29 29)⟩,⟨Z1071,(R (R Z2196 u47 47) u59 59),(R (R Z3092 u59 59) u64 64),(R Z4047 u27 27)⟩⟩,⟨⟨⟨Z329,Z4164,Z329,Z329⟩,(R (R Z1390 u95 95) u123 123),Z2368,Z3716⟩,⟨Z618,(R u98 Z1742 98),Z2654,Z3873⟩,⟨(R u82 Z907 82),(R u39 Z2015 39),Z2888,(R Z3983 u27 27)⟩,⟨(R u82 Z1120 82),Z2230,(R (R Z3200 u61 61) u64 64),Z4081⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4114,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1211,Z2267,Z3335⟩,⟨(R u65 Z434 65),(R (R Z1495 u95 95) u125 125),(R (R Z2459 u47 47) u64 64),Z3765⟩,⟨Z669,(R u98 Z1829 98),(R (R Z2726 u55 55) u61 61),Z3913⟩,⟨(R u18 Z972 18),Z2102,(R (R Z2959 u123 123) u125 125),Z4014⟩⟩,⟨⟨⟨Z159,Z4130,Z159,Z159⟩,Z1267,Z2309,Z3500⟩,⟨Z516,(R Z1547 u96 96),Z2539,Z3809⟩,⟨(R (R u79 Z772 79) u80 80),Z1898,Z2768,Z3932⟩,⟨(R (R Z1044 u23 23) u29 29),(R u98 Z2154 98),Z2995,(R Z4033 u23 23)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4150,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1323 82),Z2338,Z3639⟩,⟨Z558,(R u34 Z1715 34),Z2632,Z3840⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1943 98),(R u127 Z2837 127),Z3951⟩,⟨(R u18 Z1077 18),Z2205,Z3111,(R Z4052 u29 29)⟩⟩,⟨⟨(R u79 Z340 79),(R u32 Z1412 32),Z2374,Z3722⟩,⟨(R u79 Z645 79),(R u39 Z1752 39),Z2673,Z3877⟩,⟨(R u82 Z914 82),(R u39 Z2020 39),Z2904,Z3989⟩,⟨Z1158,Z2235,Z3222,Z4085⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4091,(R u1 Z14 1),(R u1 Z14 1)⟩,Z1171,Z2253,(R Z3229 u128 128)⟩,⟨(R Z400 u80 80),Z1429,Z2379,Z3738⟩,⟨Z651,Z1782,Z2682,Z3899⟩,⟨Z949,Z2054,(R Z2910 u128 128),Z3997⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4119,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1224,Z2272,Z3390⟩,⟨(R u65 Z447 65),(R u32 Z1512 32),(R Z2483 u80 80),Z3786⟩,⟨Z707,(R u98 Z1840 98),Z2739,Z3918⟩,⟨(R u82 Z997 82),Z2114,Z2965,(R Z4021 u23 23)⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4136,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1280,(R Z2326 u125 125),Z3553⟩,⟨(R u79 Z543 79),(R (R u32 Z1632 32) u64 64),(R u98 (R u82 Z2583 82) 98),Z3826⟩,⟨Z788,Z1905,Z2783,Z3937⟩,⟨Z1058,(R u98 Z2163 98),Z3004,(R Z4040 u27 27)⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4156,(R Z295 u66 66),(R Z295 u66 66)⟩,(R u82 Z1334 82),Z2357,Z3682⟩,⟨Z588,(R u98 Z1731 98),(R Z2642 u123 123),Z3858⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R (R u39 Z1979 39) u47 47) u55 55),(R Z2855 u103 103),Z3956⟩,⟨(R u82 Z1103 82),(R Z2220 u123 123),(R (R Z3120 u123 123) u128 128),(R Z4058 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4095,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1179 u95 95),Z2257,Z3319⟩,⟨(R Z404 u80 80),(R Z1441 u96 96),(R u127 (R u79 Z2418 79) 127),Z3758⟩,⟨(R u79 Z656 79),(R Z1795 u103 103),Z2696,Z3904⟩,⟨Z953,Z2064,(R (R Z2934 u59 59) u61 61),Z4004⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4123,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1233 u96 96),Z2276,Z3449⟩,⟨Z460,Z1532,Z2488,Z3799⟩,⟨(R Z721 u80 80),(R u39 Z1866 39),(R Z2750 u125 125),(R Z3923 u27 27)⟩,⟨(R u82 Z1007 82),(R u34 Z2125 34),Z2972,(R Z4026 u23 23)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4140,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1288,Z2330,Z3614⟩,⟨Z548,(R u34 (R u1 Z1668 1) 34),(R (R Z2615 u55 55) u59 59),Z3830⟩,⟨(R u32 Z793 32),(R u34 Z1917 34),Z2793,Z3942⟩,⟨Z1065,(R (R Z2191 u47 47) u59 59),Z3017,(R Z4044 u27 27)⟩⟩,⟨⟨⟨(R u39 Z307 39),Z4161,(R u39 Z307 39),(R u39 Z307 39)⟩,Z1381,Z2363,Z3688⟩,⟨(R Z614 u80 80),(R u98 Z1737 98),Z2647,Z3863⟩,⟨(R u82 Z902 82),Z2011,(R (R Z2881 u55 55) u64 64),Z3960⟩,⟨(R u82 Z1114 82),Z2224,Z3194,(R Z4062 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4100,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u32 Z1199 32),Z2262,Z3327⟩,⟨(R u1 Z420 1),Z1481,Z2435,Z3762⟩,⟨(R u79 Z660 79),(R u98 Z1826 98),(R (R Z2721 u55 55) u61 61),Z3909⟩,⟨Z963,Z2089,Z2947,Z4008⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4127,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1262,(R (R Z2302 u47 47) u61 61),Z3495⟩,⟨(R Z509 u66 66),Z1536,Z2525,Z3805⟩,⟨(R u79 Z765 79),Z1886,Z2755,Z3929⟩,⟨(R u82 Z1011 82),(R u98 Z2148 98),Z2990,(R Z4030 u23 23)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4146,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1316 82),Z2335,Z3632⟩,⟨(R u79 Z555 79),(R u98 (R u65 Z1694 65) 98),(R (R Z2620 u55 55) u59 59),Z3835⟩,⟨(R u32 Z797 32),(R u98 Z1936 98),Z2804,Z3947⟩,⟨Z1072,Z2198,(R (R Z3093 u59 59) u64 64),(R Z4048 u27 27)⟩⟩,⟨⟨⟨(R u79 Z331 79),Z4165,(R u79 Z331 79),(R u79 Z331 79)⟩,(R (R Z1392 u95 95) u123 123),Z2369,Z3718⟩,⟨Z625,(R u98 (R Z1745 u66 66) 98),Z2655,Z3874⟩,⟨(R u82 Z909 82),(R u39 Z2016 39),Z2891,(R Z3984 u27 27)⟩,⟨(R u82 Z1121 82),Z2231,(R (R Z3201 u61 61) u64 64),Z4082⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4115,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1212,Z2268,Z3339⟩,⟨(R u65 Z437 65),(R (R Z1496 u95 95) u125 125),(R (R Z2460 u47 47) u64 64),Z3767⟩,⟨Z671,(R u98 Z1836 98),Z2727,Z3914⟩,⟨(R u18 Z974 18),Z2106,(R (R Z2960 u123 123) u125 125),Z4016⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4131,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1268,Z2315,Z3505⟩,⟨Z521,(R Z1552 u96 96),(R u34 (R u18 Z2551 18) 34),Z3810⟩,⟨(R (R (R u79 Z773 79) u80 80) u95 95),(R Z1899 u103 103),Z2776,Z3933⟩,⟨Z1051,(R u98 Z2157 98),Z2997,(R (R Z4034 u27 27) u29 29)⟩⟩,⟨⟨⟨Z244,Z4152,Z244,Z244⟩,(R u82 Z1325 82),Z2339,Z3641⟩,⟨Z562,(R u34 Z1716 34),Z2633,Z3841⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1944 98),(R u127 Z2841 127),Z3952⟩,⟨(R u18 Z1083 18),Z2207,Z3112,(R Z4054 u29 29)⟩⟩,⟨⟨(R u79 Z343 79),(R u32 Z1413 32),Z2375,Z3724⟩,⟨(R u79 Z646 79),(R u39 Z1763 39),Z2678,Z3881⟩,⟨(R u82 (R Z916 u66 66) 82),(R u39 Z2021 39),(R Z2906 u128 128),Z3990⟩,⟨Z1161,Z2240,(R (R Z3224 u125 125) u128 128),Z4086⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4092,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1174,Z2254,(R u127 Z3260 127)⟩,⟨(R Z401 u80 80),Z1430,Z2380,Z3739⟩,⟨Z652,Z1792,Z2690,(R Z3900 u23 23)⟩,⟨Z950,Z2055,(R Z2911 u128 128),Z3998⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4120,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1227,Z2273,Z3424⟩,⟨(R u65 Z449 65),(R u32 Z1514 32),(R (R Z2484 u80 80) u128 128),Z3787⟩,⟨(R Z718 u80 80),(R u98 Z1841 98),Z2745,Z3920⟩,⟨(R u82 Z998 82),Z2115,Z2966,(R Z4023 u23 23)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4137,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1282,(R Z2327 u125 125),Z3555⟩,⟨(R u79 Z544 79),Z1659,(R u98 (R u82 Z2586 82) 98),Z3827⟩,⟨(R u32 Z789 32),(R u34 Z1906 34),Z2787,Z3938⟩,⟨Z1059,Z2170,Z3013,(R Z4041 u27 27)⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4158,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1369,Z2358,Z3683⟩,⟨Z590,(R u98 Z1732 98),(R Z2644 u123 123),Z3859⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R (R u39 Z1982 39) u47 47) u55 55),Z2859,Z3957⟩,⟨(R u82 Z1107 82),(R Z2221 u123 123),(R Z3121 u123 123),(R Z4059 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4096,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1180 u95 95),Z2258,Z3321⟩,⟨(R Z405 u80 80),(R Z1446 u96 96),(R u127 Z2420 127),Z3759⟩,⟨(R u79 Z657 79),Z1799,Z2697,Z3905⟩,⟨Z960,Z2065,(R (R Z2935 u59 59) u61 61),Z4005⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4124,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1234 u96 96),(R (R Z2297 u47 47) u61 61),Z3458⟩,⟨Z471,Z1533,Z2499,Z3800⟩,⟨Z722,(R u39 Z1867 39),(R Z2751 u125 125),(R Z3924 u29 29)⟩,⟨(R u82 Z1008 82),(R u34 Z2137 34),Z2977,(R Z4027 u23 23)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4142,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u18 Z1297 18),Z2331,Z3618⟩,⟨(R u79 Z550 79),(R u34 (R u1 Z1669 1) 34),(R (R Z2616 u55 55) u59 59),Z3831⟩,⟨(R u32 Z794 32),(R u34 Z1924 34),Z2794,(R Z3943 u23 23)⟩,⟨Z1069,(R (R Z2193 u47 47) u59 59),Z3071,(R Z4045 u27 27)⟩⟩,⟨⟨⟨(R (R Z321 u15 15) u23 23),Z4162,(R (R Z321 u15 15) u23 23),(R (R Z321 u15 15) u23 23)⟩,(R Z1388 u95 95),Z2365,Z3706⟩,⟨Z615,(R u98 Z1739 98),Z2652,Z3866⟩,⟨(R u82 Z903 82),(R u39 Z2013 39),(R (R Z2883 u55 55) u64 64),(R Z3981 u23 23)⟩,⟨(R u82 Z1115 82),Z2228,(R (R Z3198 u61 61) u64 64),(R Z4063 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4101,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u32 Z1200 32),Z2265,Z3328⟩,⟨(R u1 Z421 1),Z1490,(R (R Z2456 u47 47) u64 64),Z3763⟩,⟨Z663,(R u98 Z1827 98),(R (R Z2722 u55 55) u61 61),Z3911⟩,⟨Z964,Z2093,Z2948,Z4010⟩⟩,⟨⟨⟨Z139,Z4128,Z139,Z139⟩,Z1264,Z2303,Z3496⟩,⟨(R Z510 u66 66),Z1545,Z2537,Z3806⟩,⟨(R u79 Z768 79),Z1887,Z2763,Z3930⟩,⟨(R u82 Z1012 82),(R u98 Z2151 98),Z2992,(R Z4031 u23 23)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4147,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1319 82),Z2336,Z3633⟩,⟨(R u79 Z556 79),(R u98 (R u65 Z1695 65) 98),Z2623,Z3837⟩,⟨Z830,(R u98 Z1937 98),Z2805,Z3948⟩,⟨Z1074,Z2200,(R (R Z3094 u59 59) u64 64),(R Z4049 u27 27)⟩⟩,⟨⟨⟨Z332,Z4166,Z332,Z332⟩,(R (R Z1393 u95 95) u123 123),Z2370,Z3719⟩,⟨Z627,Z1746,Z2656,Z3875⟩,⟨(R u82 Z910 82),(R u39 Z2017 39),Z2897,(R Z3985 u29 29)⟩,⟨Z1126,Z2232,Z3220,Z4083⟩⟩⟩,⟨⟨⟨⟨Z88,Z4116,Z88,Z88⟩,Z1214,Z2269,Z3341⟩,⟨(R u65 Z440 65),(R (R Z1497 u95 95) u125 125),Z2463,Z3773⟩,⟨Z674,(R u98 Z1837 98),Z2729,Z3915⟩,⟨(R u18 Z981 18),Z2109,(R (R Z2961 u123 123) u125 125),(R (R Z4017 u23 23) u27 27)⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4132,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1273,(R Z2323 u125 125),Z3506⟩,⟨(R (R Z533 u15 15) u27 27),(R u32 (R u31 Z1607 31) 32),(R u34 (R u18 Z2557 18) 34),Z3813⟩,⟨(R (R (R u79 Z774 79) u80 80) u95 95),(R Z1900 u103 103),Z2778,Z3934⟩,⟨Z1052,(R u98 Z2158 98),Z2998,(R Z4036 u27 27)⟩⟩,⟨⟨⟨Z255,Z4153,Z255,Z255⟩,(R u82 Z1329 82),Z2341,Z3670⟩,⟨Z565,(R u34 Z1723 34),Z2636,Z3842⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1948 98),(R u127 Z2843 127),Z3953⟩,⟨(R u18 Z1089 18),Z2214,Z3113,(R Z4055 u29 29)⟩⟩,⟨⟨(R Z349 u103 103),Z1423,Z2376,Z3733⟩,⟨(R u79 Z647 79),(R u39 Z1764 39),Z2679,Z3895⟩,⟨Z917,Z2031,(R Z2907 u128 128),Z3991⟩,⟨Z1162,Z2242,(R (R Z3225 u125 125) u128 128),Z4087⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4093,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R Z1176 u95 95),Z2255,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨Z402,Z1436,(R u127 Z2411 127),Z3741⟩,⟨Z653,(R Z1793 u103 103),Z2691,(R Z3901 u27 27)⟩,⟨Z951,(R Z2059 u103 103),Z2912,Z4000⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4121,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1229 u96 96),Z2274,Z3439⟩,⟨(R u65 Z450 65),(R u32 Z1515 32),(R (R Z2485 u80 80) u128 128),Z3789⟩,⟨(R Z719 u80 80),Z1852,(R Z2747 u125 125),Z3921⟩,⟨(R u82 Z999 82),Z2116,Z2968,(R Z4024 u23 23)⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4138,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1285,(R Z2328 u125 125),Z3559⟩,⟨(R u79 Z545 79),(R u34 (R u1 Z1663 1) 34),(R u98 (R u82 Z2587 82) 98),Z3828⟩,⟨Z790,(R u34 Z1910 34),Z2788,Z3939⟩,⟨Z1063,Z2174,Z3015,(R Z4042 u27 27)⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4159,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1370,Z2359,Z3684⟩,⟨(R Z612 u80 80),(R u98 Z1735 98),(R Z2645 u123 123),Z3860⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R (R u39 Z1983 39) u47 47) u55 55),Z2871,Z3958⟩,⟨(R u82 Z1109 82),(R Z2222 u123 123),(R (R Z3122 u123 123) u128 128),(R Z4060 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4098,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1181 u95 95),Z2259,Z3323⟩,⟨Z406,Z1478,(R u127 (R u79 Z2424 79) 127),Z3760⟩,⟨(R u79 Z658 79),(R u34 Z1811 34),Z2699,Z3907⟩,⟨Z961,Z2076,(R (R Z2938 u59 59) u61 61),Z4006⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4125,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1235,(R (R Z2299 u47 47) u61 61),Z3488⟩,⟨Z472,Z1534,Z2512,Z3801⟩,⟨(R u79 Z761 79),(R u39 Z1868 39),(R Z2752 u125 125),Z3926⟩,⟨(R u82 Z1009 82),Z2140,Z2978,(R Z4028 u23 23)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4143,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u18 Z1303 18),Z2332,Z3619⟩,⟨(R u79 Z551 79),(R u98 (R u65 Z1689 65) 98),(R Z2618 u59 59),Z3832⟩,⟨Z795,Z1929,Z2799,(R Z3944 u27 27)⟩,⟨Z1070,(R (R Z2195 u47 47) u59 59),Z3085,(R Z4046 u27 27)⟩⟩,⟨⟨⟨(R u79 Z328 79),Z4163,(R u79 Z328 79),(R u79 Z328 79)⟩,(R (R Z1389 u95 95) u123 123),Z2367,Z3710⟩,⟨(R Z616 u80 80),(R u98 Z1740 98),Z2653,Z3868⟩,⟨(R u82 Z906 82),(R u39 Z2014 39),(R (R Z2884 u55 55) u64 64),(R Z3982 u23 23)⟩,⟨(R u82 Z1119 82),Z2229,(R (R Z3199 u61 61) u64 64),(R Z4064 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4102,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u32 Z1202 32),Z2266,Z3333⟩,⟨(R u1 Z424 1),(R Z1494 u95 95),(R (R Z2458 u47 47) u64 64),Z3764⟩,⟨Z664,(R u98 Z1828 98),(R (R Z2724 u55 55) u61 61),Z3912⟩,⟨Z966,Z2096,Z2958,Z4012⟩⟩,⟨⟨⟨Z146,Z4129,Z146,Z146⟩,Z1265,Z2304,Z3498⟩,⟨Z512,Z1546,Z2538,Z3808⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),Z1888,Z2767,Z3931⟩,⟨Z1023,(R u98 Z2152 98),Z2994,(R Z4032 u23 23)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4148,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1322 82),Z2337,Z3635⟩,⟨(R u79 Z557 79),(R u34 Z1714 34),Z2626,Z3839⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1942 98),(R u127 Z2834 127),Z3950⟩,⟨Z1076,Z2201,(R (R Z3096 u59 59) u64 64),(R Z4051 u29 29)⟩⟩,⟨⟨⟨(R u79 Z334 79),Z4167,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1394,Z2371,Z3721⟩,⟨(R (R Z639 u15 15) u29 29),(R u39 Z1751 39),Z2665,Z3876⟩,⟨(R u82 Z912 82),(R u39 Z2019 39),Z2901,(R Z3986 u29 29)⟩,⟨Z1156,Z2233,Z3221,Z4084⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4117,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1215,Z2270,Z3384⟩,⟨(R u65 Z443 65),(R (R Z1499 u95 95) u125 125),Z2472,Z3774⟩,⟨Z694,(R u98 Z1838 98),Z2733,Z3916⟩,⟨(R u18 Z985 18),Z2111,(R Z2962 u123 123),(R (R Z4018 u23 23) u29 29)⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4134,(R Z193 u66 66),(R Z193 u66 66)⟩,Z1274,Z2324,Z3517⟩,⟨(R u79 Z539 79),(R u32 (R u31 Z1611 31) 32),(R u34 (R u18 Z2561 18) 34),Z3816⟩,⟨(R (R (R u79 Z775 79) u80 80) u95 95),(R Z1901 u103 103),Z2781,Z3935⟩,⟨Z1053,(R u98 Z2160 98),Z3001,(R Z4037 u27 27)⟩⟩,⟨⟨⟨Z276,Z4154,Z276,Z276⟩,(R u82 Z1331 82),Z2345,Z3674⟩,⟨Z569,(R u34 (R Z1729 u2 2) 34),Z2639,Z3848⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1949 98),(R u127 Z2847 127),Z3954⟩,⟨(R u18 Z1094 18),(R Z2217 u123 123),(R (R Z3118 u123 123) u128 128),(R Z4056 u29 29)⟩⟩,⟨⟨Z353,Z1424,Z2377,Z3735⟩,⟨(R u79 Z648 79),Z1780,Z2680,Z3896⟩,⟨(R (R Z938 u23 23) u27 27),Z2051,Z2908,Z3992⟩,⟨Z1167,Z2250,(R (R Z3226 u125 125) u128 128),Z4089⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
