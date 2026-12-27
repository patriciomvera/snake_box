import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2563740 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 3506547) (lf 141838208024582) (lf 141838208024582)) (lf 11879653543) (lf 15906480331) (lf 13429788193594314162220)) (node (node (lf 5301739535) (lf 138548935098396) (lf 5301739535) (lf 5301739535)) (lf 96768768655502) (lf 14832804051) (lf 1135041812513849524)) (node (node (lf 5838659603) (lf 133056342933606) (lf 5838659603) (lf 5838659603)) (lf 828762948696850582) (lf 121510733373595) (lf 3482023)) (node (lf 121506572230797) (lf 56630151012359) (lf 63229100089443) (lf 3162443))) (node (node (node (lf 11208351879) (lf 3391869) (lf 11208351879) (lf 11208351879)) (lf 58827831861259) (lf 13893157006) (lf 62129722695729)) (node (node (lf 783705509597364358) (lf 117660227125306) (lf 783705509597364358) (lf 783705509597364358)) (lf 1080961228892078224) (lf 14564384979) (lf 13872528070710125199448)) (node (lf 963870385950048390) (lf 1531963) (lf 53332555767837) (lf 3490079)) (node (lf 1288081172622163982) (lf 1035941177416278150) (lf 128108608413863) (lf 3490135))) (node (node (node (lf 900812294115631238) (lf 119856431841296) (lf 900812294115631238) (lf 900812294115631238)) (lf 3288703019) (lf 50033618231379) (lf 1666395641519816754)) (node (node (lf 1812127763) (lf 1982578) (lf 1812127763) (lf 1812127763)) (lf 133602810945683) (lf 66526963769429) (lf 14020102025498824900700)) (node (lf 6107144219) (lf 103366643761306) (lf 123709890928797) (lf 3457327)) (node (lf 123156108116112) (lf 1044953874296258696) (lf 132506789404841) (lf 3514795))) (node (node (node (lf 13624369291) (lf 128653061865496) (lf 13624369291) (lf 13624369291)) (lf 8707709976289488486540) (lf 133605361344659) (lf 68727329415253)) (node (node (lf 7748434236364146507923) (lf 131955757547606) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12685058227) (lf 136903762026649) (lf 8658067577)) (node (lf 120409073868939) (lf 1135011022429913260) (lf 778319) (lf 3391803)) (node (lf 96218610196615) (lf 129207314800843) (lf 1630361895557480490) (lf 3391851)))) (node (node (node (node (lf 9799024774) (lf 3277173) (lf 9799024774) (lf 9799024774)) (lf 12416589993) (lf 1062970472097464460) (lf 139104127639757)) (node (node (lf 43433863536651) (lf 1490998) (lf 43433863536651) (lf 43433863536651)) (lf 62125695688745) (lf 16443449557) (lf 2040023)) (node (node (lf 5838921751) (lf 136355146301546) (lf 5838921751) (lf 5838921751)) (lf 66524279136281) (lf 120960977617050) (lf 3244303)) (node (lf 121508719730829) (lf 12027736550504451858438) (lf 133606435250403) (lf 3440975))) (node (node (node (lf 13356032135) (lf 3383707) (lf 13356032135) (lf 13356032135)) (lf 129204361732267) (lf 6510207049) (lf 16175169768)) (node (node (lf 97316511015053) (lf 128655343566906) (lf 97316511015053) (lf 97316511015053)) (lf 63225878454323) (lf 118211661586583) (lf 16712114409)) (node (lf 84628054252200188107210760) (lf 32439015923739) (lf 105181121517887267174711324) (lf 3195173)) (node (lf 2214830105) (lf 598087) (lf 1044962122311188646) (lf 3440987))) (node (node (node (lf 2885804043) (lf 131951059927056) (lf 2885804043) (lf 2885804043)) (lf 4094042157) (lf 63228026216531) (lf 16443662547)) (node (node (lf 5570256915) (lf 119860592590926) (lf 5570256915) (lf 5570256915)) (lf 133603213598867) (lf 66526426767385) (lf 139104664527069)) (node (lf 3959644171) (lf 68723570860085) (lf 139103053717661) (lf 3277107)) (node (lf 1482925) (lf 58829979639883) (lf 132506789159081) (lf 3309923))) (node (node (node (lf 86321394720907) (lf 100066027552796) (lf 86321394720907) (lf 86321394720907)) (lf 26941189316623) (lf 1089990970819895442) (lf 13724918087124272185396)) (node (node (lf 117108257235091) (lf 126458467762266) (lf 117108257235091) (lf 117108257235091)) (lf 12416622741) (lf 136903761928345) (lf 8658034785)) (node (lf 981886983818403978) (lf 696397) (lf 8657838173) (lf 3244349)) (node (lf 100617059360903) (lf 981897982156300426) (lf 129758144315562) (lf 3539307)))) (node (node (node (node (lf 4764852231) (lf 3375481) (lf 4764852231) (lf 4764852231)) (lf 8560118009301034123400) (lf 5302181903) (lf 132507057627309)) (node (node (lf 81605370723237347941498886) (lf 123157516910646) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 132503030849709) (lf 9003002018649834406036) (lf 1990839)) (node (node (lf 118207768879251) (lf 138554572243056) (lf 118207768879251) (lf 118207768879251)) (lf 11511308765289616048152) (lf 53332555817045) (lf 3522841)) (node (lf 8117414157133615939724) (lf 127008023060679) (lf 1892455) (lf 3211601))) (node (node (node (lf 110510650499207) (lf 3506559) (lf 110510650499207) (lf 110510650499207)) (lf 129205167055019) (lf 7583948817) (lf 16175136944)) (node (node (lf 97317584773257) (lf 138550948364346) (lf 97317584773257) (lf 97317584773257)) (lf 63225610002451) (lf 1777753) (lf 16712016057)) (node (lf 7969822190145161576596) (lf 1414162721943142426) (lf 139103322218715) (lf 3326245)) (node (lf 6509830169) (lf 860233) (lf 62129454243881) (lf 3244381))) (node (node (node (lf 5033517067) (lf 100065759117336) (lf 5033517067) (lf 5033517067)) (lf 12684992683) (lf 12470404365078758055954) (lf 16309313715)) (node (node (lf 12013707411) (lf 131955220676686) (lf 12013707411) (lf 12013707411)) (lf 3825639475) (lf 123709622509769) (lf 139104597410012)) (node (lf 50031738707979) (lf 103916399665309) (lf 6510338139) (lf 3408183)) (node (lf 56628003282983) (lf 12175328513094859710474) (lf 1117024664621220008) (lf 3457383))) (node (node (node (lf 774704907479523466) (lf 117658213859356) (lf 774704907479523466) (lf 774704907479523466)) (lf 1360113478899384334) (lf 6241820755) (lf 139104664576213)) (node (node (lf 954862087519248530) (lf 138553095848026) (lf 954862087519248530) (lf 954862087519248530)) (lf 1499191) (lf 51133398278171) (lf 3195139)) (node (lf 51129505521691) (lf 1745101) (lf 123709890961569) (lf 3195205)) (node (lf 1035923583082487942) (lf 1679437) (lf 62129722712141) (lf 3342701)))) (node (node (node (node (lf 9597689991) (lf 3539321) (lf 9597689991) (lf 9597689991)) (lf 58827831877675) (lf 13893189830) (lf 1135039063399170220)) (node (node (lf 113809185431687) (lf 136351656640566) (lf 113809185431687) (lf 113809185431687)) (lf 132503030833297) (lf 12617996333166656897094) (lf 1117025763931635894)) (node (lf 118209782145159) (lf 136901614297241) (lf 68725718605909) (lf 3359007)) (node (lf 2214813711) (lf 118211393151111) (lf 1612345848116068390) (lf 3359063))) (node (node (node (lf 110511187435657) (lf 100065222246416) (lf 110511187435657) (lf 110511187435657)) (lf 1053944579064430763) (lf 6510157841) (lf 64329148555315)) (node (node (lf 792721505079378056) (lf 1835104) (lf 792721505079378056) (lf 792721505079378056)) (lf 102816619602099) (lf 66526963769431) (lf 2072701)) (node (lf 1269787) (lf 102816351084699) (lf 139103053766861) (lf 3162411)) (node (lf 123705863938201) (lf 13490512009) (lf 13282160193960348811304) (lf 3375457))) (node (node (node (lf 10403045515) (lf 117657945423896) (lf 10403045515) (lf 10403045515)) (lf 15906250925) (lf 133605361361107) (lf 2007157)) (node (node (lf 14161207443) (lf 119861129461846) (lf 14161207443) (lf 14161207443)) (lf 3825639445) (lf 119311441666201) (lf 1139544861982818492)) (node (lf 102814874558603) (lf 139100906021021) (lf 6376087631) (lf 3522871)) (node (lf 56628003266567) (lf 113813212455051) (lf 58830516477995) (lf 3211625))) (node (node (node (lf 1171471) (lf 128653330300956) (lf 1171471) (lf 1171471)) (lf 97318524477583) (lf 7852499029) (lf 139104933028021)) (node (node (lf 3691192343) (lf 136354475212896) (lf 3691192343) (lf 3691192343)) (lf 1396146674501730326) (lf 12765570287955624935450) (lf 3293443)) (node (lf 103914654638235) (lf 56630151028807) (lf 15101296800) (lf 3342661)) (node (lf 7046766631) (lf 761933) (lf 68727060930637) (lf 3359091))))) (node (node (node (node (node (lf 1138823) (lf 3539315) (lf 1138823) (lf 1138823)) (lf 12416524455) (lf 13758980237) (lf 139104396091627)) (node (node (lf 43433863553039) (lf 100067235512366) (lf 43433863553039) (lf 43433863553039)) (lf 96218677297294) (lf 16443416787) (lf 1135043461982617780)) (node (node (lf 47832446984211) (lf 136354877866086) (lf 47832446984211) (lf 47832446984211)) (lf 1515577) (lf 120410684874907) (lf 3514795)) (node (lf 121508719763613) (lf 56630687883271) (lf 194620672491619) (lf 3244363))) (node (node (node (lf 13355835527) (lf 3416479) (lf 13355835527) (lf 13355835527)) (lf 10994520702001000833034) (lf 113813011087502) (lf 8657969261)) (node (node (lf 927820697673220230) (lf 119859250413626) (lf 927820697673220230) (lf 927820697673220230)) (lf 1466419) (lf 14564384967) (lf 13872528070710125199416)) (node (lf 1253401) (lf 33539064487979) (lf 68725987057741) (lf 3522847)) (node (lf 1288081172622131214) (lf 1035945575462789254) (lf 15504007335) (lf 3539287))) (node (node (node (lf 900812294652502150) (lf 123154966773776) (lf 900812294652502150) (lf 900812294652502150)) (lf 4094009387) (lf 63227757764691) (lf 1666395641519685682)) (node (node (lf 3422740499) (lf 2031736) (lf 3422740499) (lf 3422740499)) (lf 102816619585683) (lf 66526426865689) (lf 14020102025498824900668)) (node (lf 50031738724379) (lf 846779546229620890) (lf 139103322218701) (lf 3506479)) (node (lf 160532187676712) (lf 1663051) (lf 128108608430249) (lf 3539297))) (node (node (node (lf 13624500363) (lf 131951596797976) (lf 13624500363) (lf 13624500363)) (lf 1433647) (lf 1089990970954121427) (lf 68727329415221)) (node (node (lf 10182981059645284720658) (lf 136353804124246) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 12148170901) (lf 136904298930377) (lf 8658067569)) (node (lf 837755303000948874) (lf 1135011022027194524) (lf 1843297) (lf 3473723)) (node (lf 127005338443943) (lf 120410416439435) (lf 130307900137643) (lf 3441003)))) (node (node (node (node (lf 1105927) (lf 3309941) (lf 1105927) (lf 1105927)) (lf 11879653513) (lf 1695823) (lf 139104127639725)) (node (node (lf 3154239495) (lf 113261912113206) (lf 3154239495) (lf 3154239495)) (lf 62125695688721) (lf 14564368533) (lf 2039991)) (node (node (lf 47832446984199) (lf 138554169589866) (lf 47832446984199) (lf 47832446984199)) (lf 66524279119897) (lf 120960977551514) (lf 3178773)) (node (lf 6936696433977169445004) (lf 118211393167559) (lf 15705358563) (lf 3457359))) (node (node (node (lf 7305658333200028598407) (lf 3408255) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 102815948431499) (lf 5302198289) (lf 132506990739632)) (node (node (lf 88520417992841) (lf 131953878499386) (lf 88520417992841) (lf 88520417992841)) (lf 63225475784723) (lf 14430134423) (lf 16712114393)) (node (lf 84122774184073) (lf 1414163272303001642) (lf 105181121531399715324264476) (lf 3227941)) (node (lf 2214830097) (lf 5973286983) (lf 1908841) (lf 3473755))) (node (node (node (lf 5033287691) (lf 136349106503696) (lf 5033287691) (lf 5033287691)) (lf 7315267629) (lf 50033618214931) (lf 16443662515)) (node (node (lf 5570453523) (lf 123159127523406) (lf 5570453523) (lf 5570453523)) (lf 1089971177462849682) (lf 123709622509781) (lf 139104664527037)) (node (lf 6107127819) (lf 68723570860077) (lf 139103053652125) (lf 3309875)) (node (lf 12081004712) (lf 50033081278475) (lf 136904835670185) (lf 3342691))) (node (node (node (lf 112709673787531) (lf 102265050841116) (lf 112709673787531) (lf 112709673787531)) (lf 25841409253391) (lf 1089990970954113170) (lf 13724936101522781667380)) (node (node (lf 99516339658901) (lf 128657491050586) (lf 99516339658901) (lf 99516339658901)) (lf 16443187381) (lf 9150593986187843240136) (lf 8657969249)) (node (lf 981886983751221386) (lf 178126521466952) (lf 6510321697) (lf 3350935)) (node (lf 127005875364007) (lf 1053955576194228362) (lf 129207784521898) (lf 3178861)))) (node (node (node (node (lf 2617434119) (lf 3408249) (lf 2617434119) (lf 2617434119)) (lf 1400875) (lf 43435743043599) (lf 1135039063399416012)) (node (node (lf 96216999387275) (lf 126456051843126) (lf 96216999387275) (lf 96216999387275)) (lf 97318524493969) (lf 1761367) (lf 1892567)) (node (node (lf 100615582834823) (lf 138554706460786) (lf 100615582834823) (lf 100615582834823)) (lf 101717107974297) (lf 53332555817037) (lf 3244315)) (node (lf 8117414155484147122316) (lf 118210990497927) (lf 57731273482311) (lf 3293523))) (node (node (node (lf 92919001325703) (lf 3539327) (lf 92919001325703) (lf 92919001325703)) (lf 129204361715851) (lf 7584096333) (lf 132506990739632)) (node (node (lf 720655664502898824) (lf 1687630) (lf 720655664502898824) (lf 720655664502898824)) (lf 63225878437907) (lf 53332287348821) (lf 136905641238745)) (node (lf 7969822186296669536392) (lf 103916399648939) (lf 123709890977949) (lf 3162407)) (node (lf 6509830161) (lf 598025) (lf 66527500755017) (lf 3293533))) (node (node (node (lf 10403029131) (lf 102264782405656) (lf 10403029131) (lf 10403029131)) (lf 15906218155) (lf 12470512453668838203410) (lf 16309182643)) (node (node (lf 14161191059) (lf 133054732320846) (lf 14161191059) (lf 14161191059)) (lf 4094074931) (lf 136904298930391) (lf 139104597409980)) (node (lf 85232590957988797898440714) (lf 139100906021045) (lf 6510338135) (lf 3424567)) (node (lf 56628540153895) (lf 12175328519691929477130) (lf 1925227) (lf 3506535))) (node (node (node (lf 918828891648401546) (lf 119857237147676) (lf 918828891648401546) (lf 918828891648401546)) (lf 1360112928808026126) (lf 7852433491) (lf 139104664576181)) (node (node (lf 1237015) (lf 126458870415456) (lf 1237015) (lf 1237015)) (lf 31339772796951) (lf 50033349713947) (lf 3227907)) (node (lf 51131384569883) (lf 14228750536) (lf 15101296856) (lf 3227973)) (node (lf 1035927981128999046) (lf 630859) (lf 62129722712109) (lf 3285391)))) (node (node (node (node (lf 11208302727) (lf 3187075) (lf 11208302727) (lf 11208302727)) (lf 32438747488267) (lf 113813011087502) (lf 1974385)) (node (node (lf 113811198713999) (lf 138550679928886) (lf 113811198713999) (lf 113811198713999)) (lf 132503030800529) (lf 12617996333166656897046) (lf 2039929)) (node (lf 963853893275631750) (lf 136901614280857) (lf 68725718605901) (lf 3408159)) (node (lf 2214780943) (lf 127007486173319) (lf 1612345298024710182) (lf 3408215))) (node (node (node (lf 110512261177481) (lf 102264245534736) (lf 110512261177481) (lf 110512261177481)) (lf 1053937981860438154) (lf 7584096273) (lf 64329148424243)) (node (node (lf 792721505079361672) (lf 1884262) (lf 792721505079361672) (lf 792721505079361672)) (lf 100617462112403) (lf 53332287348761) (lf 68727329366109)) (node (lf 1946378259) (lf 846779546229620890) (lf 121510733389981) (lf 3309867)) (node (lf 123705863938193) (lf 15638143177) (lf 13282196226605859799080) (lf 3408225))) (node (node (node (lf 11476787339) (lf 119856968712216) (lf 11476787339) (lf 11476787339)) (lf 12684992653) (lf 120410819158163) (lf 68727597867123)) (node (node (lf 12013756563) (lf 123159664394326) (lf 12013756563) (lf 12013756563)) (lf 7852204085) (lf 136903762043033) (lf 1139544861982818492)) (node (lf 120407060603019) (lf 139100905971869) (lf 778331) (lf 3211577)) (node (lf 56628540137479) (lf 129207314784459) (lf 1630362445917470794) (lf 3309929))) (node (node (node (lf 1140973579) (lf 131951865233436) (lf 1140973579) (lf 1140973579)) (lf 96768768688294) (lf 6241820693) (lf 139104664330421)) (node (node (lf 5838675991) (lf 138553498501216) (lf 5838675991) (lf 5838675991)) (lf 1396146124410372118) (lf 12765570287405265141786) (lf 3326211)) (node (lf 121506840682651) (lf 56630687899719) (lf 15101264032) (lf 3162439)) (node (lf 3825606697) (lf 893005) (lf 68727060930605) (lf 3391859))))) (node (node (node (node (node (lf 1204359) (lf 3195253) (lf 1204359) (lf 1204359)) (lf 11342766217) (lf 15906611405) (lf 132507057873101)) (node (node (lf 3154239499) (lf 1425454) (lf 3154239499) (lf 3154239499)) (lf 1450033) (lf 14295916693) (lf 2040051)) (node (node (lf 3691175943) (lf 138553901154406) (lf 3691175943) (lf 3691175943)) (lf 66524279136309) (lf 120960977617098) (lf 3547567)) (node (lf 121506572181645) (lf 12027664488512367419398) (lf 194621209362531) (lf 3342667))) (node (node (node (lf 11208417415) (lf 3539325) (lf 11208417415) (lf 11208417415)) (lf 10994736881380184383498) (lf 6510207053) (lf 13577380161132188991536)) (node (node (lf 927837190347636870) (lf 123157785346106) (lf 927837190347636870) (lf 927837190347636870)) (lf 32439284441139) (lf 14564384919) (lf 13872528070710125068344)) (node (lf 48932092846103) (lf 33539064487963) (lf 68725987057693) (lf 3277089)) (node (lf 1288081172219478030) (lf 1035945575865442438) (lf 127008828350631) (lf 3359067))) (node (node (node (lf 1138699) (lf 126453501706256) (lf 1138699) (lf 1138699)) (lf 3020251149) (lf 63228026200147) (lf 1666395090623021106)) (node (node (lf 5570224147) (lf 2064508) (lf 5570224147) (lf 5570224147)) (lf 133603213631667) (lf 66526963769417) (lf 14020102025498824769596)) (node (lf 3959644179) (lf 102816283967642) (lf 123709890863261) (lf 3522863)) (node (lf 1417385) (lf 50033081294923) (lf 136905372803273) (lf 3162467))) (node (node (node (lf 7453250302387237781643) (lf 136349643374616) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 26941189349415) (lf 981902380739747986) (lf 68727597867093)) (node (node (lf 86321931657363) (lf 138552827412566) (lf 86321931657363) (lf 86321931657363)) (lf 16443154611) (lf 123709622395033) (lf 8658067553)) (node (lf 981870491076804746) (lf 630857) (lf 6510321753) (lf 3506491)) (node (lf 100616656707719) (lf 129206509461643) (lf 129758144512202) (lf 3457387)))) (node (node (node (node (lf 1543626759) (lf 3342709) (lf 1543626759) (lf 1543626759)) (lf 15637815465) (lf 5302214727) (lf 139104396091597)) (node (node (lf 5301723143) (lf 117659958689846) (lf 5301723143) (lf 5301723143)) (lf 11216124826914660876304) (lf 16443482325) (lf 1990887)) (node (node (lf 84023517546404981246148614) (lf 133057014022256) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 66524279021593) (lf 120410617757850) (lf 3162391)) (node (lf 8117288054694580748428) (lf 127007486189767) (lf 16242229475) (lf 3490127))) (node (node (node (lf 84122371432583) (lf 3441023) (lf 84122371432583) (lf 84122371432583)) (lf 129205167038635) (lf 7584096335) (lf 132506990739632)) (node (node (lf 97317584773263) (lf 133053390143546) (lf 97317584773263) (lf 97317584773263)) (lf 32439284424723) (lf 14430036119) (lf 16712114361)) (node (lf 6789122479188201341064) (lf 1414163272303001626) (lf 123709890978005) (lf 3260709)) (node (lf 6509830173) (lf 7047028807) (lf 66528037642343) (lf 3490139))) (node (node (node (lf 2885902347) (lf 138548129792016) (lf 2885902347) (lf 2885902347)) (lf 7315365933) (lf 63227757748243) (lf 134706483585203)) (node (node (lf 10134659219) (lf 126457662455886) (lf 10134659219) (lf 10134659219)) (lf 1089973376486105234) (lf 136903762043093) (lf 139104664395965)) (node (lf 6107389979) (lf 68723570860061) (lf 8265136760400524181660) (lf 3326259)) (node (lf 1368103) (lf 58829174300683) (lf 1080992019110232232) (lf 3408231))) (node (node (node (lf 95118293082253) (lf 1277980) (lf 95118293082253) (lf 95118293082253)) (lf 1360113478899417126) (lf 1744981) (lf 13724936103172250435636)) (node (node (lf 117108525703317) (lf 131956025983066) (lf 117108525703317) (lf 117108525703317)) (lf 12685058197) (lf 9150562459341049888920) (lf 3162371)) (node (lf 1286173) (lf 1679561) (lf 6510288929) (lf 3547567)) (node (lf 127005338427527) (lf 1053962173263995018) (lf 1941613) (lf 3244397)))) (node (node (node (node (lf 4764917767) (lf 3424633) (lf 4764917767) (lf 4764917767)) (lf 32438747504683) (lf 12322848423038629232654) (lf 1080994218401956012)) (node (node (lf 113809185431691) (lf 128655075131446) (lf 113809185431691) (lf 113809185431691)) (lf 132503030849705) (lf 48934106587159) (lf 1892535)) (node (node (lf 118207768879239) (lf 138555109113976) (lf 118207768879239) (lf 118207768879239)) (lf 136901614297269) (lf 68725987057755) (lf 3375389)) (node (lf 8117414157133615890572) (lf 127007083520135) (lf 1612345848116297798) (lf 3342675))) (node (node (node (lf 110511187370119) (lf 83572547584016) (lf 110511187370119) (lf 110511187370119)) (lf 129205167022219) (lf 6510190609) (lf 1990771)) (node (node (lf 792713258540826760) (lf 1753174) (lf 792713258540826760) (lf 792713258540826760)) (lf 11289668611578937106450) (lf 66526426882133) (lf 136905641238713)) (node (lf 7969822190145161576584) (lf 103916399648923) (lf 139103053766869) (lf 3211559)) (node (lf 10625756950164750401552) (lf 14564270279) (lf 66527500754985) (lf 3342685))) (node (node (node (lf 11476770955) (lf 1245208) (lf 11476770955) (lf 11476770955)) (lf 12685025453) (lf 120410953392339) (lf 133605898215603)) (node (node (lf 10403111059) (lf 136353267253326) (lf 10403111059) (lf 10403111059)) (lf 7852171315) (lf 123709622509721) (lf 139104597278908)) (node (lf 102814874558611) (lf 103916399599773) (lf 794719) (lf 3473719)) (node (lf 30239724199943) (lf 120410416455883) (lf 59930565173323) (lf 3539303))) (node (node (node (lf 918828892453707914) (lf 123155772080156) (lf 918828892453707914) (lf 918828892453707914)) (lf 97318524510375) (lf 6241853525) (lf 134706483601589)) (node (node (lf 1677910035) (lf 128657893703776) (lf 1677910035) (lf 1677910035)) (lf 1396146674501828646) (lf 12765570287955625001034) (lf 3260675)) (node (lf 85835946946058649289785356) (lf 1630279) (lf 123709823844512) (lf 3260741)) (node (lf 1384489) (lf 6241755211) (lf 68726792478797) (lf 3375473)))) (node (node (node (node (lf 13355786375) (lf 3219847) (lf 13355786375) (lf 13355786375)) (lf 58827831894059) (lf 113813011087502) (lf 70926084186217)) (node (node (lf 113811198697611) (lf 1523770) (lf 113811198697611) (lf 113811198697611)) (lf 797232803100295312) (lf 12617996333166656798742) (lf 66528305946681)) (node (lf 963870386017198226) (lf 136901614182553) (lf 68725718605853) (lf 3440927)) (node (lf 1812127759) (lf 1035945575865450695) (lf 15638257863) (lf 3424599))) (node (node (node (lf 110512261243017) (lf 1179664) (lf 110512261243017) (lf 110512261243017)) (lf 1053944578930204810) (lf 12396716473472877428808) (lf 63228563054643)) (node (node (lf 1204243) (lf 1917034) (lf 1204243) (lf 1204243)) (lf 102816485367955) (lf 66526426882121) (lf 68727329366077)) (node (lf 1946378251) (lf 103366643826858) (lf 139103053766813) (lf 3408175)) (node (lf 123705863905425) (lf 14564270217) (lf 136905372803303) (lf 3440993))) (node (node (node (lf 13624270987) (lf 123155503644696) (lf 13624270987) (lf 13624270987)) (lf 15906349229) (lf 133605361377491) (lf 66528306159701)) (node (node (lf 14161240211) (lf 126458199326806) (lf 14161240211) (lf 14161240211)) (lf 7852236853) (lf 136904298930389) (lf 1056863)) (node (lf 120409073885339) (lf 139100905906333) (lf 6376054863) (lf 3277113)) (node (lf 10847144907794660253702) (lf 120410282221707) (lf 1630362445917470762) (lf 3342697))) (node (node (node (lf 25839664226311) (lf 133051376877596) (lf 25839664226311) (lf 25839664226311)) (lf 792729753094504590) (lf 102762974726248130400632852) (lf 1135043461982863540)) (node (node (lf 47832447000599) (lf 128658296356966) (lf 47832447000599) (lf 47832447000599)) (lf 12416639155) (lf 121510733439179) (lf 3350935)) (node (lf 103914386186389) (lf 56630687948871) (lf 123709823844512) (lf 3211591)) (node (lf 7046832169) (lf 7315628109) (lf 68726792233005) (lf 3424627))))) (node (node (node (node (node (lf 1204363) (lf 3228021) (lf 1204363) (lf 1204363)) (lf 15637749927) (lf 15906480269) (lf 132507057873069)) (node (node (lf 5301723147) (lf 102266795671606) (lf 5301723147) (lf 5301723147)) (lf 62125695688749) (lf 14832836821) (lf 2040039)) (node (node (lf 5838659591) (lf 131957099724906) (lf 5838659591) (lf 5838659591)) (lf 66524279136297) (lf 990912328639266970) (lf 3383707)) (node (lf 121508719730837) (lf 12027736546106405347334) (lf 194621209395299) (lf 3359055))) (node (node (node (lf 13355901063) (lf 3359103) (lf 13355901063) (lf 13355901063)) (lf 102816082665643) (lf 7583948877) (lf 132507057856689)) (node (node (lf 1187857) (lf 126456320278586) (lf 1187857) (lf 1187857)) (lf 63225610018867) (lf 14430134471) (lf 13872528070709319761976)) (node (lf 84628054252200188107210772) (lf 33539064422427) (lf 105180088500219139439820828) (lf 3178789)) (node (lf 1318945) (lf 1646665) (lf 15503777959) (lf 3391835))) (node (node (node (lf 1812062219) (lf 128652524994576) (lf 1812062219) (lf 1812062219)) (lf 7315234859) (lf 63227623530515) (lf 16443662563)) (node (node (lf 3422773267) (lf 117661569302606) (lf 3422773267) (lf 3422773267)) (lf 133602945163411) (lf 66526963769369) (lf 14020102025498287898684)) (node (lf 6107127827) (lf 1548349) (lf 139103322218653) (lf 3244337)) (node (lf 1482921) (lf 58829979623499) (lf 136905372803241) (lf 3228003))) (node (node (node (lf 42333143965709) (lf 138548666662936) (lf 42333143965709) (lf 42333143965709)) (lf 26941189349391) (lf 1089988771796639890) (lf 68727597867061)) (node (node (lf 99516071190675) (lf 123159932829786) (lf 99516071190675) (lf 99516071190675)) (lf 12685090997) (lf 136904298930329) (lf 8658034801)) (node (lf 981886983818403986) (lf 696393) (lf 53332555800609) (lf 3522875)) (node (lf 127005875314855) (lf 129207314768011) (lf 129758144512170) (lf 3506539)))) (node (node (node (node (lf 2617368583) (lf 3252619) (lf 2617368583) (lf 2617368583)) (lf 15637881001) (lf 5302214671) (lf 139104396091565)) (node (node (lf 5301985295) (lf 119858981978166) (lf 5301985295) (lf 5301985295)) (lf 97318524526737) (lf 14832803989) (lf 1990871)) (node (node (lf 100615582834835) (lf 136355548954736) (lf 100615582834835) (lf 100615582834835)) (lf 11511025036863824265240) (lf 1810525) (lf 3277079)) (node (lf 8117414157133615939732) (lf 113812943986823) (lf 16242262243) (lf 3539279))) (node (node (node (lf 92918464454791) (lf 3473791) (lf 92918464454791) (lf 92918464454791)) (lf 102816082649227) (lf 6510206993) (lf 16175169712)) (node (node (lf 97316510998665) (lf 136351925076026) (lf 97316510998665) (lf 97316510998665)) (lf 63225878470707) (lf 972895731106496662) (lf 16712016089)) (node (lf 7969714099905612644488) (lf 1414163272302936090) (lf 123709890977997) (lf 3309861)) (node (lf 2214797329) (lf 729161) (lf 62129454243913) (lf 3539291))) (node (node (node (lf 5033385995) (lf 85772107743256) (lf 5033385995) (lf 5033385995)) (lf 11879686315) (lf 63228026183699) (lf 16309313747)) (node (node (lf 10403094675) (lf 128656685744206) (lf 10403094675) (lf 10403094675)) (lf 1482805) (lf 119311441764505) (lf 139104127525053)) (node (lf 50031738707987) (lf 11658900734477227950124) (lf 9298154428528259072156) (lf 3359031)) (node (lf 30239724216359) (lf 58829979607051) (lf 1117020816129196200) (lf 3424615))) (node (node (node (lf 112710479126669) (lf 113260167282716) (lf 112710479126669) (lf 112710479126669)) (lf 1360113478899417102) (lf 5973385299) (lf 139104933028083)) (node (node (lf 954862087250813074) (lf 136354072559706) (lf 954862087250813074) (lf 954862087250813074)) (lf 16443220149) (lf 1794139) (lf 3187075)) (node (lf 33537319477275) (lf 1745097) (lf 106390194929471084095537184) (lf 3178821)) (node (lf 819750800968704134) (lf 1053962173398212746) (lf 68727060930667) (lf 3309933)))) (node (node (node (node (lf 4765048839) (lf 3449251) (lf 4765048839) (lf 4765048839)) (lf 58827026571307) (lf 113813078204559) (lf 1135037413930401964)) (node (node (lf 96216999387271) (lf 131953610063926) (lf 96216999387271) (lf 96216999387271)) (lf 132503030849681) (lf 47834326425623) (lf 1761463)) (node (lf 118209782161559) (lf 101717107875993) (lf 53332555816989) (lf 3522845)) (node (lf 2214813719) (lf 127008023109831) (lf 1612345848116297766) (lf 3375445))) (node (node (node (lf 92919001391241) (lf 85771570872336) (lf 92919001391241) (lf 92919001391241)) (lf 837765199746654346) (lf 7584096329) (lf 64329148555347)) (node (node (lf 792721505079378060) (lf 1785946) (lf 792721505079378060) (lf 792721505079378060)) (lf 11289920815357093109778) (lf 53332287348809) (lf 1121530463204868280)) (node (lf 7969822190145161560200) (lf 103916399583387) (lf 121510733455517) (lf 3326247)) (node (lf 88521223381137) (lf 15638012103) (lf 66528037642281) (lf 3318163))) (node (node (node (lf 13624254603) (lf 113259898847256) (lf 13624254603) (lf 13624254603)) (lf 11879686285) (lf 118211795902611) (lf 1099011914909499570)) (node (node (lf 12013723795) (lf 138552290541646) (lf 12013723795) (lf 12013723795)) (lf 4094107701) (lf 136903762043081) (lf 139104060407996)) (node (lf 120407060603027) (lf 139100906021037) (lf 6376087639) (lf 3506487)) (node (lf 56628540203047) (lf 129206509478091) (lf 59930564976683) (lf 3178857))) (node (node (node (lf 918828892453732493) (lf 126454307012636) (lf 918828892453732493) (lf 918828892453732493)) (lf 97318524510351) (lf 7852466261) (lf 139104933028053)) (node (node (lf 1677910023) (lf 131956428636256) (lf 1677910023) (lf 1677910023)) (lf 1396146674501828630) (lf 12765570287955625000986) (lf 3285391)) (node (lf 85837127663781805736280076) (lf 47834058006599) (lf 123709823844512) (lf 3293509)) (node (lf 3825541159) (lf 7315497035) (lf 68726792478765) (lf 3482023)))) (node (node (node (node (lf 10134610055) (lf 3375485) (lf 10134610055) (lf 10134610055)) (lf 58827026554891) (lf 13893189774) (lf 7584194665)) (node (node (lf 113811198697607) (lf 113262180548666) (lf 113811198697607) (lf 113811198697607)) (lf 1080961229026328744) (lf 12617996332616565440534) (lf 70926621024345)) (node (lf 963870386017198214) (lf 1116994424628740264) (lf 68725987057749) (lf 3473695)) (node (lf 1288081172622163990) (lf 963883583378350214) (lf 15638257831) (lf 3473751))) (node (node (node (lf 756688309946753158) (lf 113259361976336) (lf 756688309946753158) (lf 756688309946753158)) (lf 1417261) (lf 1728595) (lf 1666395641519816786)) (node (node (lf 1812111379) (lf 1966192) (lf 1812111379) (lf 1812111379)) (lf 133603213615283) (lf 66526426882073) (lf 68727329235005)) (node (lf 3959660571) (lf 103366643826842) (lf 139103322218709) (lf 3440943)) (node (lf 88521156264080) (lf 15638012041) (lf 132506789404873) (lf 3490145))) (node (node (node (lf 11476885643) (lf 126454038577176) (lf 11476885643) (lf 11476885643)) (lf 15906218125) (lf 120410953375891) (lf 66528306159669)) (node (node (lf 14161436819) (lf 128657222615126) (lf 14161436819) (lf 14161436819)) (lf 12416622771) (lf 123709622493337) (lf 25636634718)) (node (lf 120409073868947) (lf 851282596235411612) (lf 778327) (lf 3309881)) (node (lf 100617059377319) (lf 129206375243915) (lf 1630362445917274154) (lf 3359083))) (node (node (node (lf 3154255887) (lf 136349911810076) (lf 3154255887) (lf 3154255887)) (lf 96768768688270) (lf 14564368595) (lf 1117027414004367540)) (node (node (lf 3691175955) (lf 131956831289446) (lf 3691175955) (lf 3691175955)) (lf 12282388647) (lf 121510733439131) (lf 3449251)) (node (lf 121506572230805) (lf 47834057990151) (lf 1859683) (lf 3342663)) (node (lf 7046897705) (lf 14832738507) (lf 13429734148749316948012) (lf 3473779))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x245e41e828b1109 0x1c6248cc07f04dd 0x16c20f47199052 0x24760a6819e9237) (w 0x205248fc09b083d 0x5344524815902e 0x248e26c83729243 0x1a823dec8170f79)) (q (w 0x1c643dc49258b5a 0x1c1c41386de924f 0x24ae41488109253 0x1ee4413c829104d) (w 0x1edc397492d8dbe 0x24be1b581c30eee 0x166c498c7010fa1 0x209e41388109267))) (q (q (w 0x24de49289358dbe 0x14123a7c92b0e9d 0xdd420c492b87c2 0x24ee1cb84189273) (w 0x142c49ec059083d 0xf5c20f493f87c6 0x1c8e38287229283 0xa0a4a1c0990841)) (q (w 0x75c13649458462 0x25261098340928f 0x1c0c4a5c8310dbd 0x1fdc38f494d8e42) (w 0xdd4210494f8e82 0x6824a9c07912a3 0x8741374955829a 0x2566164800892af)))) (q (q (q (w 0x1b8433383490d85 0x6c407c81a292b7 0x94412986d292bb 0x25860dc88b892bf) (w 0x22dc45c85311189 0x2596301862892c7 0xdac3d8880f0ee5 0x17924b4c52712cf)) (q (w 0x13942bd496b8c06 0x23141ac889c92db 0x208441187ba92df 0x25c6273857a8f77) (w 0x207a4b9c359067d 0xc5c09649758e0e 0x1efe3e087be92ef 0x1e323c5c7f70f15))) (q (q (w 0x25e63a1878d8f82 0x223a9c6ff0ea5 0x1e924bdc15702b6 0x25fe3dc897d9052) (w 0x1d824c0c7030ec9 0x260e38d87619046 0x23124c0c9810f59 0x261e4b089858dca)) (q (w 0x26260aa81590011 0x1b7a4c5c97d103d 0x150c2bc482d905a 0x15ec27284df06e6) (w 0x150c29f8372931b 0x26461f188b2931f 0x264e29c83d50a15 0x15e2491c4cf1245))))) (q (q (q (q (w 0x1c043a049958a62 0x59a4ccc271132f 0x22d20b3c169000e 0x1d3c17c41698abe) (w 0xbe438187569337 0x205c3ce47578e42 0x12744cfc71d133b 0x1e6641487989343)) (q (w 0x1d4c38e49a39022 0x269e06a8120934b 0x1b7c3a087f7105d 0x1d124d4c2710e83) (w 0x1e8c13887458e0a 0x1e264ce87889357 0x22624d6c53906e5 0x26be448888d0972))) (q (q (w 0x1c824d8c8231041 0x207439447038e06 0x1d224d9c1c30eb6 0x1bde39682b70dee) (w 0x1cc24dac76f06d5 0x142a37ec1c30dfa 0x8c42f4473187c6 0x1e1e4148786936f)) (q (w 0x1e6c4dcc8230f4d 0x26f637088c29377 0x10824dfc98f0ae5 0x1b9c46149c1872e) (w 0x27163c5871e9387 0x271e45c86e91185 0x3c24e4c9310f3d 0x61e176848f030e)))) (q (q (q (w 0x15e420c83ff06e5 0x27364d081a29397 0x273e480844911d1 0x22dc4e8c4491181) (w 0x27562d6859893a7 0x239a4ebc58111e9 0x68a4ecc8750282 0x21da4a7c271129e)) (q (w 0x20c24edc8a7027e 0x1c8639088318f82 0x18c24eec94d0345 0x147447349df8776) (w 0xf024f0c87511f6 0x20a43ef49e38b7e 0x10824f2c8110fbf 0x36c16549e78736))) (q (q (w 0x1ff24f4c33d0682 0x20a43fc49eb902e 0x27b62f6862a9053 0x10824f7c20f0c61) (w 0x82414e49f18732 0x27d621d884093e7 0x27de44781d711d1 0x1fe23efc7df103d)) (q (w 0xd3432086c512ea 0xf024bac6dd055e 0x2044353420f841e 0x27ee013842093f3) (w 0x27f616f82e7067d 0xcfc1a282510475 0x280640d86ec93ff 0x280e0e180010e4e)))))) (q (q (q (q (q (w 0x22e2502c217043e 0x208c3fd4a078aaa 0x282e10e82729413 0x1f32506c5ed0c51) (w 0x4b23fdc7fb1046 0xef40204a0f82fa 0x240c34988e29423 0x1a1c34488dc9427)) (q (w 0x171c31848dd9426 0x1bbc37680009427 0x1bbe1f1841e8ddb 0x190a50ac0290841) (w 0x1d3c3534a178cb6 0x93c11e474f85f2 0x1cf6411873c9433 0x286e1418a190501))) (q (q (w 0x84c36287df0bc1 0x1b7419f8345068e 0x17841a389488fbf 0x1bfc40f87e30d8a) (w 0x19043fc87fd0e0e 0x143c1e187df0546 0x1b7636e85090a1a 0x1d9a37fc3d50845)) (q (w 0x196c36247058e0a 0x1f7e0eb859a8ecf 0x17aa380c7010ea9 0x179a3fcc05f00c2) (w 0x108a4a4c2130bda 0x1742f54a1d87c2 0x10ec4684a1f80b6 0x27e62d689f89443)))) (q (q (q (w 0x1b42511c6030bcd 0x180c3684a258cb2 0x28a636785e4944f 0x28ae34386850b19) (w 0x28b634886950b19 0x14144d6c5351359 0x57c22f850c945f 0x28ce1c584189463)) (q (w 0x12ba51ac4890cfd 0x72a51bc9230222 0x28ee1a98a3986ae 0x289631f85ed1449) (w 0x28f628786590da9 0x143251fc15f0a11 0x1fdc3f24a4187c6 0x1b423b1c7631487))) (q (q (w 0x9fa522c6d705de 0x9fa523c25304b2 0x1b5c524c25104aa 0x80413f4a47948e) (w 0x1c0638087d09497 0x1d8e2ef8763065d 0x1d443e8c8230fc1 0x293e2418466949b)) (q (w 0x1f8a528c5810bc1 0x18fc2ed87fd102e 0x294e382832a8ffb 0x1f8252ac5bf0c51) (w 0x123436b473d8e7a 0x295e2d585948fc3 0x15ca3c0c81b0f01 0xf842864a598a62))))) (q (q (q (q (w 0x297631888be94b7 0x230a52fc5ef0d8d 0x156c45b4a618612 0x29962b088b294c7) (w 0x299e23f84810ae5 0xdca3e7c8170f9d 0x14b42b948178a5e 0x29ae297850494d3)) (q (w 0xdca536c34d10d9 0x29a41b94a6f890e 0x22fc218883c94d3 0xa860e482a094e3) (w 0xf54251838b14d1 0x281c2b088b30842 0x8342e74a6994c6 0x5a2539c6290c5e))) (q (q (w 0x13441b94a6994d2 0x138c1b94a758996 0x29e61da837294ef 0x13f40b48a75095d) (w 0x298c1ea8a69082e 0x15cc53a816894d3 0x281c53183d514d2 0x29d42b94a6994ca)) (q (w 0x29f62f588bc94f7 0x158453484191165 0x205e296881694d3 0x22da53fc4bf0d49) (w 0x5a42ad838b102e 0x2a0653485611166 0x2a042b984a302d1 0xd12534ca0714d2)))) (q (q (q (w 0x160445e4a818546 0x176a542c8bb1507 0xf845314a25944a 0x12b42b088b30832) (w 0x25d444e4a6394d2 0x140432d86dd10da 0x12ac28789630a66 0x2224503856314d2)) (q (w 0x160434488c30d2e 0x1a3c46086931176 0x12945038573116e 0x106453188bd14d2) (w 0x29942ad8a69095a 0x12b652185de894b 0x1b1a0b4c4a502d1 0x1dba252c707103e))) (q (q (w 0x1b761b580011402 0x1a0e36682ef0d05 0xdb41b884ed0af5 0x1dbe16283448e0f) (w 0x14124bac4890da1 0xbbc1b14a0188fe 0xec1b94a078d9a 0x298e1f084188077)) (q (w 0x20e2532c5310da9 0x70a441c88300fe 0x249c2b746f78dee 0xffc2844927833e) (w 0x3ec0cf4a698a1a 0x16942c64a878abe 0x2a26411871a8b4b 0x209e36f88270d49))))))) (q (q (q (q (q (q (w 0x24b42b74a8b8cb6 0x2a364dc882a925b 0x1454547c6df09ea 0x1632548c5510dca) (w 0x1b72549c68f0d26 0xcba54ac3c50796 0x1841f549839306 0x19fa54bc5090a0a)) (q (w 0x185a54cc2e50c9a 0xca43224a9b880a 0x12943d24a9d8bc2 0x196435044a589ea) (w 0x17bc2ed47a58b56 0x2a862de8630953f 0x24743d3ca890f4d 0x1b72544c14d09f2))) (q (q (w 0xdca551c44b0882 0x29da552c4e509be 0x50427c4a7789ba 0x96454d4aa78792) (w 0x1eaa554c6310c52 0x178427a87e50fee 0xcf23fbc3c90fcb 0x67a555c2e505de)) (q (w 0x145427c4aad827e 0x292e5258282955f 0x68249ec0611279 0x1e12390c6df0e42) (w 0x41e886fb0ed6 0x2ace30485e49563 0x25340cf4ab587ae 0x26964d282f6956f)))) (q (q (q (w 0x1e763ce87bd0add 0x68a20ec0790839 0x24b23dec49b133e 0x26840cf4ab98a2e) (w 0xdaa55dc1091343 0x24b255ec7790852 0x20c43d04abf8a1e 0x2b0624e88318dbe)) (q (w 0x1b7a4a6c94d1239 0x1494496482b9056 0x2084411882a9587 0x24b2411c6c11043) (w 0x1de41b54ac58a2a 0x2b060848ac08ef3 0x1e82563c095083d 0x6f42bd4ac98f82))) (q (q (w 0x2b3638288329597 0x1d62567c6df0662 0xbdc41987598eda 0x8c20c4ad18dbe) (w 0xd341964ad3883e 0x2b5e0d3857895ab 0xbea56cc4b10ae5 0x2b4c1d14adb8eb2)) (q (w 0x4240cf4add8832 0x2b86202857295bf 0x19ac3bb87b71015 0x1a9c21982db06d6) (w 0x16b42ca4ae38d42 0x2b9e1e185ea95cb 0x4c23b9c77306d5 0x42424d4ae9834e))))) (q (q (q (q (w 0x2bb633786d095d7 0xdcc577c3d715b9 0x29ae1ed8a6a95e3 0xdaa579c14d09f1) (w 0x20bc36f47778eee 0x166c0fc85ba905f 0x16ac3144af58b2a 0x1eb63e087ac95ef)) (q (w 0x1b7a57cc1610a19 0x1f4c52b4acd959a 0x1e863d087c10c52 0xfa23e0c10905ed) (w 0x295e2f385e500c6 0x15ea566cacd0659 0x2a3427b4afb8962 0x121c2bd4a8d8dbe))) (q (q (w 0x16f43144afd8af2 0x2c0604081a095ff 0x2492341c48d0d05 0x15544ae49258dce) (w 0x25761c689e28aab 0x2aba48ec55b1239 0x154456249e38aa2 0x2b161b689ca955f)) (q (w 0x237cc6f90001 0x1bc400046fb8df6 0x1bce37980008de3 0x70a000c6f50001) (w 0x1ca40e146f58e4e 0x1ca639581c28e4f 0x70a395c72d0385 0x1dc41b541c38e5e)))) (q (q (q (w 0xdae3ba836a8e5b 0x1b7a23ec79708f9 0x1db438846df9066 0x1c5e3b687168e23) (w 0x1dea397c81b0f89 0x206c386476d9036 0x1cce40d87328e1b 0x201239cc81b0e71)) (q (w 0x20743784771903a 0x1c9e40e87268de3 0x1f1a396c81d0e59 0x203c4034775901e) (w 0x1bce40786f28ef7 0x1dca394c80f0e51 0x1fcc0004773901e 0x1cae3f9872a8003))) (q (q (w 0x1e4a1b5c7f306d5 0x1edc3d947938f6e 0x1be63db86f88f2f 0x1cda3bbc7b70eed) (w 0x1dac3a647378ed6 0x1bee3b586fa8e9b 0x2b7a3b5c4831531 0x156c54447b38abe)) (q (w 0x1f163728aae8f6f 0x1dda3e3c55f1581 0x10523f9c4bd096a 0x1e2c27d849f033a) (w 0x20b441789b9133a 0x173c31848059056 0x201e30b8259038a 0x50c56a480f94e6)))))) (q (q (q (q (q (w 0x207628785789037 0x2a3a419c9b91055 0x10143174a898792 0x2a661d7892e951f) (w 0x2abe2d985b5125d 0x27fa02fc05f0475 0x1d2a560c00701ba 0xf5456e4ad58df2)) (q (w 0x1e263c4841495bf 0x29ca581c1410f65 0x27140d04b058c1a 0x1741f649c5882a) (w 0x185a583c4210832 0x2c26314863104b2 0x2c2e36a825d0c29 0x2c3608381010df5))) (q (q (w 0xf0c20f4b0f8346 0xdfc1bb86dc9623 0x2c560dd85789627 0x16c11d4b178a8a) (w 0x2c6e37d87949633 0xa7258ec141150d 0x18bc36b85c104aa 0x142258fc60d0c52)) (q (w 0x2c8624d8139087e 0x1b12591c44f1529 0x1eb43e94b259042 0xdf42ca84f5164f) (w 0x17543604b298792 0x17564d884f50c7e 0x17400183a30841 0x2b74596c3ed1657)))) (q (q (q (w 0x206c31d84f6965f 0x120c36a481b8d8a 0x2cce1ac86d49663 0x17ac59ac2530c31) (w 0x3f424d4b378bca 0x2cee01080089673 0x1ef259ec7770fb5 0x2cfe25f80fb035e)) (q (w 0x18fa5a0c6fb0fb9 0x1ddc3f74b439412 0x1c860408720968b 0x12642ed8a430f3d) (w 0x11241e4837d0b02 0x24944f28a9e968f 0x224f2c65b0b02 0x140c49e8b4995a6))) (q (q (w 0x2d3602081329697 0x225a7c1af150d 0x17e44974b51822a 0x1dfc1c34b538bf6) (w 0x2c2c3684b558df6 0x14225abc6771617 0x19dc3684b598272 0x10fc1e1850496b7)) (q (w 0x2d7e1f08b3696bb 0x206e28e81431035 0x13da5b0c37d0b29 0x1b5a5b1c1410a3a) (w 0xbbc33f4b6585de 0x2da64f587a896cf 0x2d9e3688b670dad 0x16e25b5c3ff0bc9))))) (q (q (q (q (w 0x1bec3bf4b6d83fe 0x15242a5837296df 0x18bc12a86d696e3 0x1fc637e87f096e7) (w 0x2d9c4bac48712e9 0x2dde2f786c096eb 0x1b04362824d0bfd 0x2dee3f685fe96f3)) (q (w 0x28325bec69314e5 0xedc3144a0d8b56 0x1274006841496ff 0x16242f24b8186fe) (w 0x1a9c16d866a9707 0x10041f5466b8d42 0x1a845b686a4970b 0xbce17982b496db))) (q (q (w 0x1ec63b987b10a51 0x2e1e30283db0bc9 0x2e261fe83f50bb5 0x2de63bb87ef16f1) (w 0x8425bbc65b16ed 0x268c3504b8b806e 0xd141ab823a9347 0x1b54326833e971b)) (q (w 0x2e460ae833e971f 0x16245c183ff14ad 0x2e0e17082ca8b13 0x25925c9c3450682) (w 0xa8c17b4b958776 0xeec3144b978eb2 0x2e6e0ac83409733 0x4440044b9d846a)))) (q (q (q (w 0x3742334b9f822a 0xf6c5358ba18a16 0x2a525d1c3710a5e 0xdf424c4ba5820e) (w 0x2b0606f8ac0974f 0x27b25d4c4d50ae9 0x13442b949ed8b56 0xdb42df8b089757)) (q (w 0x2ebe1e1850a975b 0x142a5d8c60d16cd 0x1c06e8bb387d6 0x16325daca9708ce) (w 0x180c4b28a570b7e 0x4dc06680f0976f 0x14dc1b940cd826a 0x101459a4bb98a76))) (q (q (w 0x1b4259ac5e50bd6 0xf0c5124bbb8c1a 0x2896284850b087e 0x127a5dec6050c51) (w 0x17925dfc44d0202 0x17141b94bc18c0a 0x135c26683729787 0x13a42708372899b)) (q (w 0x2e865d0850489c3 0x1b5a559c3db1565 0x1b525e2c60b06ae 0x88a5e3c67906a6) (w 0x18fa39cc6f50e72 0x18c25e4c82d13d6 0x16ac2cc4bcb8412 0x2f3e1778680979b)))))))) (q (q (q (q (q (q (q (w 0x2f46305835d0dad 0xa725e9c0370269 0xf0c2f24bd5849e 0x2f66287857297af) (w 0x2e9a591c4451645 0x20c64188ba78892 0x1b525edc2990c65 0x3e40cf4bdd84ba)) (q (w 0x1014200850497bf 0x2f8e30786d297c3 0x26b41b9860d15d9 0xf5c20c4be588b2) (w 0x24e61e1893897cf 0x2e8240dc34d1035 0x2d7e5af8b3506e2 0xdca5f4c19709ed))) (q (q (w 0xed456e4beb95be 0x11fc4954bed8832 0x2fc61ea8ba097df 0x16525f9c253046d) (w 0x2fde1ba8bf58b02 0x2645fcc0950011 0x26d43c083d097f7 0x191416a866c8f03)) (q (w 0xf8c20c4bfd8c7e 0x2ce625d8b3897ff 0x2fc25abcb5706e5 0x2d6c1b94c0186e2) (w 0xf845af4b5b935a 0x9c00e813296bf 0x2ee42854c038746 0x126400a8386980b)))) (q (q (q (w 0x18245b343878936 0xfec5bc4c0786e6 0x246c2f54b798d82 0x2fba604c3e51237) (w 0xe3420c4bef890e 0x2f061eb8bc09817 0x24ac28580dd1695 0x3a40704b4b87c2)) (q (w 0x1df6396877c81d3 0x165a2a6c36f0a99 0x68a606c5b503a6 0xdd42ca4c0f8212) (w 0x1ddc40586689823 0x304e03c84208cd3 0x19a260ac3ff14dd 0x106216ec2dd08ee))) (q (q (w 0xf9420f4669876e 0x1b1c16e86c0982f 0x11840af850c85bb 0x306e20086289833) (w 0x30761b985c51611 0xdca577c36d15dd 0x180c5ca8c1f92ea 0x308e084891c9843)) (q (w 0x201a612c3bb09d5 0x306c58448078802 0x201e4038a729837 0x18ba613c2c90689) (w 0x24d43534c298c06 0x30ae19a8508926b 0x19123a4c7490569 0x1ddc4054c2d8546))))) (q (q (q (q (w 0x16542d58b08985f 0x108420f837507aa 0x30ce11085e09863 0x200261ac3c315a5) (w 0x19643214c379592 0x2ec61b88bb09873 0x18520f7c20103dd 0xe3c2104c3b86e2)) (q (w 0x30fe224849a987b 0x176a620c4490931 0xcfa506c595141a 0x11243de4c4392b2) (w 0x24a44fc47bd81f6 0x13d44dd849e93f3 0x26064c0832e988b 0x2c1a603c98f180d))) (q (q (w 0x2e545834c47876a 0x1de2624c36d076a 0xb5415a874d8e9a 0x15e4271898e9897) (w 0x19cc3694c4d8af6 0x3146382832e989f 0x314e1b984050c51 0x183431486b30da1)) (q (w 0xdcc23f8a9698ab 0x316606f846698af 0x177262dc5870b29 0x19945a94c5d8426) (w 0x100c03946678cce 0x2d4e0a184f68807 0xd0262fc43b1071 0x10b44454c61845e)))) (q (q (q (w 0x222c218883898c7 0x225c216889098cb 0x31a6118834498cf 0x225a635c34d0d8d) (w 0x317c44b4c6d98c6 0x52437d4c5f9122 0x52c37c4c6f828a 0x15041b94c71828e)) (q (w 0x31d62b98c738a8a 0x247a63bc3fb0c01 0xb841a24c7987ae 0x5741a04c7b8682) (w 0x8413c81ee98fb 0x10761e1841c83df 0xd0263fc0970501 0x2742114c818462))) (q (q (w 0x321623f84649907 0x321e52581f30505 0xa0a644c2e10da9 0x18d42d24c8b8052) (w 0x142c06e85048b4b 0x273607d89cc991b 0x1422647cbbd14ed 0x1a62648c48708fe)) (q (w 0x13d2649c58b0cae 0x2e9a4bfc56f12fe 0x12623c4c37d0f12 0xfa24ddc4fb1376) (w 0x32562f585e70802 0x1422617cc2f0cd5 0x14f40ae8359171e 0x325e164833e971f)))))) (q (q (q (q (q (w 0x107c21083ff14f1 0x326658b8aa494f3 0x7ca64dc09b0501 0x33c0ca4c9d8b4e) (w 0x81c0f94c9f8322 0x328e0f1827a9943 0x32961a080db0679 0x682653c6e51259)) (q (w 0xdca654c1410ab6 0xa0a655c993071a 0x26b42844cad839a 0x1c612b8070995f) (w 0xb2a12bc7fb0c7d 0xa4431747fb85ca 0xdcc24385089963 0x32d617083629967))) (q (q (w 0x35c0044cb784aa 0x32ee2fb86c29973 0x280a65ec4311085 0x8bc5c94cbf8486) (w 0x32ce5348cb29983 0x1862661c0e50261 0x2fcc2f24cc5880a 0x1cf42ef4bf38bd6)) (q (w 0x331e1dc812e8e7b 0x280a664c3e10bd5 0x20ea0e8c1d903a2 0xabc3214ccb8516) (w 0xf0c2f685e8999b 0xbec1098a80999f 0x1df41c24a8184da 0x334650486428efb)))) (q (q (q (w 0xbd2669c74504d9 0x1b345e74cd5855e 0x2f3e12e86188d9b 0x143266bc20b0265) (w 0x2e3419f4cd988ce 0x119c240850a971b 0x33761f18cdb95f2 0x108266fc48108cd)) (q (w 0x32ba670cb09076e 0x2cc61b785351662 0x338e15283490655 0x10f639687910879) (w 0x1cb610e85810bb9 0x263a3c8c65b11e1 0xedc1d14ce5871a 0x33a61da83a299cf))) (q (q (w 0x17aa675c5c50c51 0x22ca676c5e70802 0x33c645c8cef885a 0x9ca679c42d1171) (w 0x23c4ee47418e82 0x26a60eb89a899eb 0x22da67bc42d117d 0x1bc05d4cf98f8a)) (q (w 0x33f667888be99f7 0x33fe45c81b31079 0x15ba633cc671115 0x181c2f34d018a4a) (w 0x69c05d8cfe9a07 0x15ec0bd854e9a0b 0xdf420a4d078ae6 0xd02684c8d111fe))))) (q (q (q (q (w 0x2f3e67685e7179e 0x22ca529ca530dbd 0x1be439d4d0b811e 0x2cea111c2231a1b) (w 0x2cee13f827b00b2 0x89c687c341194a 0x13fc24084689a23 0x1b4c246867e88d3)) (q (w 0x72a689c6d709ff 0x10c44594d15844e 0x10ec45c4d17907a 0x346e129862e9a33) (w 0x22d268ec42f1165 0x10bc41e4d1f8972 0x348e06f850c9a43 0xbf42f3825d0679))) (q (q (w 0x20f217ec22d145a 0xdf445a4d199a32 0x1a343478d259176 0x348669088b29a4f) (w 0xcf2694ca2d1929 0x80c13d4d2b85ce 0x13fc5e242038412 0x27a227fc3570c16)) (q (w 0x12042324bc586ae 0x1f863f0867e9a5b 0x1b42697c035025d 0x8a450d4bdd97ba) (w 0x183c6584d318506 0x34d630585e69a67 0x29241a04d378452 0xb7c6954a49844e)))) (q (q (q (w 0x19f63f0867c9a57 0x22023f0c42f1441 0x23b2440c5150a2e 0x213a510c8c9085a) (w 0x18aa427c87f098e 0x29d42bd462b8c06 0x34e667788be90ff 0xfaa69dc42d1091)) (q (w 0x211a534c50d14d2 0x10bc4204d3d885e 0x14944784d3f9192 0x1b4a440c88110e6) (w 0xdf44454d418cde 0x1e763ce8c3e9a87 0x20e26a2c5811125 0xf145514d478106))) (q (q (w 0x101430a4d498796 0xcee15e833a9a97 0x17aa64ac2311929 0x1a346494d4d8462) (w 0x232c65e88f69927 0x1f8469d883e997b 0xdbc2a7483f997a 0x22044f04cbd86da)) (q (w 0x278665e85789103 0x34ee3698d4b0da9 0x78463f4d4b85d6 0x35461148d029a9f) (w 0x7ec16b83f91531 0x189436186c10492 0x56c2854a998dc6 0x15ea6aac3e71aa7))))))) (q (q (q (q (q (q (w 0x16b43124d57834e 0x356e01c812e9ab3 0xbca63ec35918f9 0x289a179c2d10186) (w 0x1b4a5b2c60316ca 0x18c26aec67906a6 0xf2427c4d5f852a 0x358e0ae85089ac3)) (q (w 0x1b5212bc2570b29 0xeec2e84d6586b6 0x359e10e85dc8ba3 0x5aa6b4c50f0dad) (w 0x261445c4d6b80c2 0x1604499882e930b 0x35b62248c449267 0x35be45784bf10a5))) (q (q (w 0x21726b8c44916a5 0x23e242ec4b9097e 0x217642e88650976 0x219646d84c710b1) (w 0x238a6b9c9630ae5 0x242a432c85d10ca 0x12ec43048e38792 0x16c13d486191ea)) (q (w 0x1a5c68f88c29217 0x242c1404d1f8d16 0x35d6552857a9217 0x112461f8c370c89) (w 0x33861b68ce09aef 0x35e61b683ed083d 0x22025efc1a917bd 0x15e26bdc50f0a12)))) (q (q (q (w 0x15146ba4d7d8a66 0x360607581369aff 0x21426c1c08f1115 0x21437d4d8581f6) (w 0x19ec1b94d878ef2 0x138418d8d809b13 0xeec1df81369b17 0x12343664d8d8b9e)) (q (w 0x11a606e84688d9b 0x3272201c0570805 0x156c5794c9d8052 0x1d9e370876695e7) (w 0x2baa52fc6e314bd 0x155c61f4aeb8abe 0x2a9e2ac8aa6987f 0x2c025b1c55b16c5))) (q (q (w 0x156c4aa4b018ac2 0x2e9e2ac8ba692ab 0x2c725dfc55f177d 0x157c6074b1d8352) (w 0x13fe0e484fe981f 0x2df2562c3711589 0x15644184b7d8d12 0x29e62438a789063)) (q (w 0x2a2a49bc6e7126d 0x15643fb4a8b8dc2 0x2e062ae8b808fef 0x2cfa56fc36d15bd) (w 0x155c4dd4b3f8abe 0x31162ab8c449377 0x27323dec55b0f79 0x157c58749cd8abe))))) (q (q (q (q (w 0x2ca62ae8b28961f 0x47a402c5611009 0x2ce208ec11d000a 0x155c620411f8aa6) (w 0x2dde3738b769673 0x2a22620c0071981 0xdb45db4a898ab2 0x1e262ae8788976f)) (q (w 0x2d1a660c5571ad9 0x94c30a4b478aba 0x1bcc38480909adb 0x18428083ec9b1f) (w 0xc00281629b23 0x364e14b863082c7 0x14226cac3e1123d 0x16042cb4d978a1e))) (q (q (w 0x366e1f0841e9b33 0x168601485a11941 0x367646b842f1099 0x367e41b842f10dd) (w 0x178c03182530479 0x368e1b686169b43 0xa026d2c37d0b31 0x161a6d3c079039a)) (q (w 0xdf44824da98f96 0x1a540f84dab91ae 0x368c2e74dad838e 0x36be6bc83a29b47) (w 0x23526d8c063083d 0x1d6c1874db3885e 0x30542bc4db58e4e 0x36e604d84209b6f)))) (q (q (q (w 0x179c2f28063046d 0x36f61bd8aa29b77 0x33b430c4dbf8706 0x35c44b14dc18bce) (w 0xf2427d4d718a1e 0x37161e485e09b87 0x22e21d0c36f0741 0xf845694dc78ae6)) (q (w 0x372e307862e9b93 0x18ba6e6c0d502c9 0x8a413d4dcf9536 0x1d620380749ba3) (w 0xcfa203c09b0169 0x1640514dd382aa 0x17e02f833e9bab 0xc026ebc30d125d))) (q (q (w 0x7c600280d503e2 0x18c26ecc60f0dad 0x19f45f14ddb8b92 0x8c42f3467d8c1e) (w 0x377615c81ca97c7 0x2436488865b1219 0x5926efc65b1131 0x3786652834100c2)) (q (w 0x17326f1c58115c9 0x9dc20f45cd8cd2 0x37962d686a28cd3 0x348e0af8d23067d) (w 0x17b42f789b71129 0x379e1188d0e936f 0x4ee09e813b0df5 0x2be209ec15d0a15)))))) (q (q (q (q (q (w 0xa5c13f4af987ce 0xd041aa8ddc9bd3 0x25c1414deb868a 0x352e0e48d4a9bdb) (w 0x1dae3b584690da9 0x19fa6f7c4bf187d 0x19fe69d8d131876 0x190a61dc5011bc1)) (q (w 0x9642f34643986e 0x11245944c379b82 0x18bc6d186309be3 0x37ce1e1850c9b47) (w 0x36c26cbc43f1b2d 0x20843b34df580b6 0x1eec3b348218dc2 0x17043184df78ade))) (q (q (w 0x37ee0af8b3a9bf3 0x15c636685710d6d 0xc2425f80fd0e9d 0x1d3e15782f68d9b) (w 0x37f669582030395 0x10526ffc353067d 0x3292700c94b0f1a 0x75c4454e03844e)) (q (w 0x4fc4394e05919a 0x37c62c08df09c0f 0x1cf610e873d12ad 0x1d8a6c2c1091b09) (w 0xf244734763843a 0x5347034e099196 0x1ad635a86d29c0f 0x75c6b38a4d05e9)))) (q (q (q (w 0x382e1e487b6949b 0x293615785811499 0x16ec1fb84731679 0x191432083ad03fa) (w 0x9b42cb859b0bc2 0x265c2c0821d149a 0x28243aa8a431262 0x75c15782f50ea2)) (q (w 0x42407c88588ea3 0x8411e827e90b3 0x3ec4504a4d8006 0x3ec4464e0d90a6) (w 0x253a428c85910a2 0x229c07c807f03ae 0x1b7a42cc8531076 0x75c481488d99a6))) (q (q (w 0xfe436e4cd39132 0x27162b089c49c1f 0x1052708c6e3105d 0xbe2709c37d011e) (w 0x12465f4e158212 0x34d270bc27104da 0x1c042cb4d35845a 0x3866109826c8e03)) (q (w 0x70a70dc2ad05f5 0x271a70ec1f705b6 0x253a70fc9850cf2 0x11246664e21811e) (w 0x245e48b88be999b 0x255c44a81d711f9 0x17bc6b34e2384e2 0x2cc105829e9c4b))))) (q (q (q (q (w 0xc740e5429f816e 0x260427c4e278636 0x38a60f082809303 0x3702715c23118f9) (w 0x147c3bc4e2d847e 0xf9c2f54e2f8a46 0x38ce3e485849c63 0x77271ac2bd067d)) (q (w 0xc1437e4e378026 0x187c36046fd860e 0x38ee0aa80089c73 0x366a71ec0690315) (w 0xf8c5634e3f80f2 0x39062308a3e958f 0x2c42721c09913cd 0x290c2ee4e4580f2))) (q (q (w 0x39261f08c8c9c8f 0x2dea725c1490dd9 0x314436f4b7b8e52 0x39360dc857898a3) (w 0xa54727c2910395 0x27b64f686c29ca3 0x1814729c3d70bd1 0x395e3038cb09cab)) (q (w 0x396630283db0bd1 0x13e264ccc990af5 0x2fc272dc6c70bae 0x18c25f8c3710a5e) (w 0x4143764e5d8b7e 0x3986109827c9cbf 0x15da315c5c10c55 0x1b3c3174e63954a)))) (q (q (q (w 0x399e07281209ccb 0x3282734c7a7154d 0x376c1b94e6b8042 0x39362a38e4c9cdb) (w 0x19b2737c1b90aed 0x6f42be466d88e6 0x38e23d80e29ce3 0x289a739c5c50c61)) (q (w 0x19bc36a4e758cb2 0x39e61578acc9cef 0x2fca73dc6e71bc9 0x2f3248dc3e11236) (w 0xeb42dd4e7d86ea 0xdca73fc5970b36 0x3a0631789df080a 0x3a0e18381cf05e9))) (q (q (w 0x3a16139819d05f5 0x392e37a81451c95 0x3a141a581d5039e 0x1d14567832b19c6) (w 0x75636f87050eb2 0x397a671c3071405 0x29dc2bd4e5f81fe 0x3a2628a86c49d0f)) (q (w 0x3a1a529c21d14a5 0x3a1a745c5790a5e 0x3a362bc85458a8a 0x19b6320866d0c89) (w 0x3a3e72f83050de9 0x3a4604580850df1 0x3a02338c6710da9 0x397c37a4e81890e))))))))) (q (q (q (q (q (q (q (q (w 0x3a562a385789d27 0x17a274bc2970c5d 0x2f0a74cc24f04b2 0x184631786310c22) (w 0x1b4a5e1c06d016d 0x191274dc2eb05ce 0xd1c36d4e9d8b02 0x8344b24e9f8a1e)) (q (w 0x1fc63f886009d43 0x2bfa751c3c30835 0x19e469d4ea58c1e 0x20ac3e885e09d4f) (w 0x1f7473f4ea98b02 0x3ab604789549d57 0xdca757c1bb1d19 0x2edc4c74eb18b92))) (q (q (w 0x3ad66248b2c9d67 0x299451aca350ae5 0x391672285de9d6f 0x360275cc1bd0af1) (w 0x33e44624ebb8626 0x36ce25c8db299f3 0x23ba56acad5056d 0x303a75ec9150a2a)) (q (w 0x8bc5cd4ebf8102 0x36ce6d9856e9737 0xcfc1a2825106c5 0x1bcc38981529d83) (w 0x1c4e030841a82a7 0x2212761c09f0501 0x3b1e1348ec58502 0x3b261428079039a)))) (q (q (q (w 0x1eca56ac0c715a9 0x292a4d2c109134a 0xdf43ef4ecb813a 0x3b3e14d8a129d9b) (w 0x54a768c0370265 0xd12769c087011a 0x32d61188341196a 0x25126f6c2311bd9)) (q (w 0x342c4ee4ed5839a 0x12cc36e4ed7910a 0xa0a76cc429084a 0x1e46074edb813e) (w 0x15bc25c884a9dbb 0x14946ce4db39b66 0x367e6d98d9d9b3e 0x249a6d9c43b10f5))) (q (q (w 0x1b8c47b49278282 0x2c9628a8b2491ef 0x3b7e488842d11ad 0x340a530ca6110a9) (w 0x23c0d14d03845a 0xa4c0ef82809dc3 0x394e3048e529dc7 0x3b963d6849509ed)) (q (w 0x2dc41b9860d0dad 0xfcc0458d869dcf 0x13e4654844f08de 0x26e41d7872309ee) (w 0x145c41586df125a 0x12e455c4d878282 0x252c7728ab69573 0x145c4934ee5925a))))) (q (q (q (q (w 0x2b24278849a924f 0x3ba64a5892d156e 0x18a202fc05f0679 0x29546694eeb8b8e) (w 0x18c2f18b8499a7 0x3bb614d862a970b 0x23b2777c05902c9 0x1faa43dc87b0282)) (q (w 0x39a46544ef18dda 0x3b960a68ee49cd3 0x223a6ecc35d1bb1 0x1b72779c8d90212) (w 0x1c0c6544ef5828e 0x3be621b87789def 0xa645e14efb8a22 0x3bf61f984f89787))) (q (q (w 0x3bfe289882b1372 0xd02780c06d0165 0x1b40c84f038456 0x1a404a80b29e0b) (w 0xc00281649e0f 0x72c6ee8dfe9e13 0x3c3655f81909e17 0x226a787c05b0165)) (q (w 0x5344434f118f8a 0x3c161ae8f049e27 0x14de29b80ed0319 0x2ada78ac0eb0259) (w 0xc5c5e94f178202 0x3c661f983d297a7 0x37e278dc4291c5d 0xb0c6e94f1d8536)))) (q (q (q (w 0x3a446388f169ba7 0xa6c6ed4f178116 0x4b41de8b709e3f 0x181c1304f218262) (w 0x3692130c06d045a 0x17bc4684da583ae 0xd6c0e548d1919e 0xa1403c80b69e47)) (q (w 0x144c28887789e4b 0xd8412d818c9e4f 0xd8612a8dca84b7 0xc42794c96f10d9) (w 0xa8c17d49b39366 0x3cb622186dc9e57 0x67437d8eff0ef1 0x1272797c0850116))) (q (q (w 0x19aa6dec49b1b7a 0x144440587790b66 0x1f144968f170df6 0x2146de819b0202) (w 0x24a440884b90116 0x3bf2335c82d133a 0x19ac289892d0332 0x19ae25c882b1372)) (q (w 0x21b2405c1ad10d9 0x33cc45f4efd8a2e 0x11245f48c3e99e7 0x3c5e1e784fa97d3) (w 0x262c3604f318296 0x3cce12781ca9317 0x75c6cc4f35841a 0x233c5d388fc9e6f)))))) (q (q (q (q (q (w 0x34f669e88ce9e73 0x6ce0d681b3106d 0x3cee37586e51221 0x3cf6455821d120d) (w 0x21d2455cccb1155 0xf9c0044ccb8356 0x3d060d888549e7f 0x3ba625d80fb1dd1)) (q (w 0x10b44e6837d11fd 0x131c46a4f43811e 0x131c41a4f4590ae 0x15bc7a2842f1096) (w 0x219c2638914885f 0x219e46888d6906b 0x20b455b899d1641 0x12ec0d88f4291a3))) (q (q (w 0x205423c8c2e8977 0x16b449b843707f2 0x36ea590c92d105a 0x2cc462c4f438c06) (w 0x57429e8d63067e 0x3d1604a842098b3 0x1fc420814d1075 0x2da41dc1a3033e)) (q (w 0x12343404f4780d2 0x8d611a85ea8d03 0x70a7a4c2e50599 0x5044514f4b850e) (w 0x10b44674f4d90d6 0x2ab448e88729e9f 0x28962c08a2490e7 0x276c09f887d10f2)))) (q (q (q (w 0x87452848798272 0x208a7a8c3c314a3 0x14945bb4f538bde 0xf6c59a8ba09eab) (w 0x1a2c68943db86e2 0x20d4292884e9eaf 0x213e43088de906b 0x3642430c65b126d)) (q (w 0x97c03a48df87fe 0x97e131891680eb 0x3cc248bc2e71a95 0x1574709455b8ab6) (w 0x352e2b08e208abb 0x9826acc6e71ab1 0x72433e42618532 0x7c606d81f08cfb))) (q (q (w 0x2aea64cc1b71931 0x1b94592455f8abe 0x249e2a889269577 0x1e72592c56119e9) (w 0xd6462c479d8aa2 0x30ee61d834098b3 0x380267ac1691ae1 0x15843904d718ab2)) (q (w 0x154e2a98d9e8ac3 0x36f2390c55717d1 0x366c6184be98aae 0x361e2a88d869863) (w 0x9826c8c6e51d11 0x15646b0426186aa 0x155e2ab8d768ab3 0x2aea6b0c2990c21))))) (q (q (q (q (w 0x6b449345518aa2 0xf6e5c383da924f 0x2eca55dc1ad1b0d 0x29a4233848106e2) (w 0x23844868a7e970f 0x23b2431c863121e 0x94c0e5490d9ab2 0x26e450485d49767)) (q (w 0x35de2988eb68bab 0x87479e828b108d 0x15ec57e84ec9b0f 0xc024f0c9e11b3f) (w 0x32a26d6c2e11b5a 0x14bc6ba4dbd8356 0xdf44744e019d72 0x367a709c49d187e))) (q (q (w 0x3562623c57b188e 0x1c1c6234e218bde 0x370612e8dc0988f 0x2292744c2c30011) (w 0x1d22450c8a10972 0x108446a47498002 0x106467386309d6f 0x6cc66588429e63)) (q (w 0x23ec25c88e48367 0x332e287882091cb 0xcb279ec07912a9 0x15827acc34d027e) (w 0x24344774561829a 0x32bc703490d91d2 0x2dbc1c24f5b8272 0x228645088ae96df)))) (q (q (q (w 0x2ea457c37515c9 0x21844604f5d80da 0x218645d88bf118a 0x108255fcabf0a15) (w 0x196c2a84daf9b5e 0x1a4468f88609ebf 0x3d8634b88b490c3 0x127445a4f638972)) (q (w 0x305a7b2c0f3022e 0x56c6024f67812a 0x3d1e0498f469ed3 0x22dc216899119b5) (w 0xd041ab8f0a9323 0x1e7628b879c9ed7 0xd645cd8dd30011 0x23043ce89909ba7))) (q (q (w 0x18c55f479d916a 0x21b449388b69323 0x22da493c15902c2 0x12ec77488b319ba) (w 0x1a4434b8885116a 0x22da25dc8550012 0x58455fc86d1576 0x2425d8cdd82b2)) (q (w 0x12ee34888c1110a 0x28a61f08a291919 0x22dc0af8b8d067e 0x22d421688b31dd2) (w 0x12ec00382c30d2e 0x3d0442a86910b1a 0x6dc0348f0c8977 0x1e74786c86d06b2))))))) (q (q (q (q (q (q (w 0x2449386910f3b 0x249e0798117021e 0x1f4432e8b891df1 0x16044158937125a) (w 0x1bec04a8c17117a 0x10b408081071166 0x10ec41e88b50f3a 0x1e7602288c11176)) (q (w 0x4ca60bcabb1e19 0x264c2858923030e 0xc5c01b8cef07c6 0x22dc4c883411ed6) (w 0x249c004879d182e 0x1e76460843b107a 0x22cc55d8a29116d 0xcfc1ac842d10da))) (q (q (w 0x1e7400382c3171a 0x221434888c10b1a 0x57c0aa8abe8f3b 0x23043ce8cdd0012) (w 0x3b423cec8850d22 0x8ac7854927862e 0x347c3ce49919ed6 0x2e74115867e8f3b)) (q (w 0xb0c15c82c50012 0x21b41ac8341067e 0x2624436422b835a 0x8ac55fc1ad1453) (w 0x8ae43084bb0f3a 0x21dc4748abb1201 0x1e76744833e8977 0x1cc2115c22b117d)))) (q (q (q (w 0x10b449688b30a1e 0x15bc37d8efa90ef 0xa7a60bc4c701ea 0x21b40db80691e0a) (w 0x33762b7850f0a2e 0x2754061826b159d 0x1304262877d1e5e 0x305c42a8cdd0972)) (q (w 0x255475680790116 0x1ee438187cf107a 0x252c416843b1dfe 0x22dc0a6894d1252) (w 0x11444288bb113a 0xe45b88f048efb 0x1df266ec0b3053e 0x21da3bec8610456))) (q (q (w 0x33723bec77d1a3e 0x21b46778069012a 0x10ec41e8f41035a 0x1df6430877d034e) (w 0x1c3c0868efb1dc9 0x21460b86fb0002 0x1ee438189550116 0x2534494894b1dfe)) (q (w 0x294445e470f829a 0x143c28583c307c2 0x24a43dc856f1642 0x347c677882b0fa2) (w 0x1ae4178870f116e 0x2405e889d110a 0x3c14791818e90ef 0x294601b803916e2))))) (q (q (q (q (w 0x72c036835d0315 0x29440968313062e 0x43c0d6886d01ca 0x21dc0d38f4119fe) (w 0x21842b188bb0012 0x4b23bec77d0456 0x22f243bc0e5036e 0x22cc7b3841b17ee)) (q (w 0x1f3c2d68b21085a 0x10ec41e8d1f105a 0x18402c88bb0d72 0x1c3e05e870e97ef) (w 0x24ac6468f511179 0x143c459870f116e 0x1ae44968b21085a 0x347c41587d101ba))) (q (q (w 0x22141788bf70012 0x1b6206ec8bb113a 0xa7c12a803916e2 0x35642f680b70166) (w 0x36d236cc9290fea 0x196436c8289050e 0xbc449a893705b6 0x10ec41e81230b5a)) (q (w 0x69c68f88bb110a 0x1647a081ad10da 0x7c20d6c0dd00a6 0x3d040b38877006e) (w 0x55c40541f181aa 0x10ec0f8883c8db3 0x347c36c89350606 0x16b406e81ad0012)))) (q (q (q (w 0x2184115877d1176 0x8cc71840dd917e 0x18dc24c8f60835b 0x26c210837515ca) (w 0x10b421d88b3107a 0x252c56489371642 0x22ec68f882d0f9e 0x7c606e88610d72)) (q (w 0x8ae11882c30689 0x24b431bcefd116d 0x34386810c8db3 0x3bfc6548ab7136a) (w 0x252c38188d910e2 0x1c366e9880a821b 0xb8c0d38e3d1015 0x126a387c2cd05c2))) (q (q (w 0x23023bec4b913a6 0x22ca5fbc8bd0b02 0x165c1be8bf71812 0x163418081cd0b32) (w 0x337629e8508982f 0x3cc24d877d087e 0x158c67f870f182e 0x1c3e45a84b91016)) (q (w 0x126c1bd847315c5 0x12e42d680f31eca 0x1a443874ae38c6a 0x20b43e7894b1592) (w 0x12e44fc83030b5a 0x22ec3868697116a 0xd643ce470d8012 0xc0c52888768e1f)))))) (q (q (q (q (q (w 0x39445a84b913f2 0x202c2b18cff0d2e 0x22ec0d38f41021e 0x7c406e88610e1a) (w 0x1c360ac880a81bb 0x1ae40798ae30ef9 0x2b2449488111e82 0x22d425c89371296)) (q (w 0xb8c790819494a3 0x69c60b82cd05c2 0x22d44058f41000e 0x27e41818a510d22) (w 0x1f3c2d688b50972 0x370c4594195905a 0x652528c8bd116e 0x202c0ad88bb0d2e))) (q (q (w 0x4b2029c0530e1a 0x3c8a0cac1311422 0x25d436a8bf70c16 0x7342758b710b2e) (w 0x4c401b80390d22 0x196434b88770602 0x1f3c4fc89370606 0x3d040d385ad105a)) (q (w 0x22ec405856319fe 0x36c06a80cf1ec6 0x218406e80530012 0x10e4048405383e2) (w 0x1bcc3bc87090852 0x24600681010df6 0x22fa06ec0390165 0x274377405380a6)))) (q (q (q (w 0x14e02988c283e3 0x10e645a8ab910d9 0x15bc37d837b1e4d 0x30fc08381011672) (w 0x22ec46088b50972 0x1b72305c7bf1592 0x2ce4083810106f6 0x182c4a54709987e)) (q (w 0x182e45b8691008a 0x182a386c0931bd1 0x27f46d6460b8d2e 0x231468f87c490c3) (w 0x28462248e9c93f3 0x1a5c21c870f13f1 0x8ac00444398c16 0x230449988bc8457))) (q (q (w 0x10e445b460b9176 0x244c38489048873 0x14444a58ac9008a 0x3ab446649f98a26) (w 0x2c1c38488a71573 0x11459c83751762 0x22b4335895495c7 0x2b243818ae31202)) (q (w 0x252c28985110a1e 0x12e43e2892d13f2 0x14c21c8885116a 0x27e63e288c48cd7) (w 0x126a335c6970cd5 0x30fc480849d1b7e 0x2f465e88f4295c7 0x12ea43ec91310fa))))) (q (q (q (q (w 0x2ce43848dab17a2 0x16340228c0910fa 0x144428b85130972 0x1f144968ac90a1e) (w 0x22d425c88851296 0x14c21c866b0d2e 0x19ae04889548977 0x2b243818709115a)) (q (w 0x24b428985111296 0x244e131804510fb 0x2b8c489866b114d 0x1c0c56485110a26) (w 0x98c022894b125a 0x10e434b88b50972 0xdca25dc6910976 0x1e944b2466b960a))) (q (q (w 0x24b440a850f144e 0xea462547a5905a 0x112459c86451792 0x20b44f5894b1592) (w 0x14442898f611227 0x24a43dc82f10ade 0x229c4548581017a 0x2f4434b88a097a3)) (q (w 0x228645680090ac6 0x112479c855b0e11 0x2f4475688d297a3 0x2fde79e841e97a3) (w 0x1c0c5d883ed17a2 0x27e425d88a10f5a 0x144c288850f00a6 0x22d449487b90ade)))) (q (q (q (w 0x10e4442894b1592 0x5441e684fa982f 0x26d43b686ed070e 0x30fc59c80150752) (w 0x24044e788fd017a 0x2b2445a8c170012 0x12ec450894b0f5a 0x1ee42b785130a22)) (q (w 0x23f634b84391252 0x2fdc4e7cbd11571 0x3d8c47e4ab9916a 0x12e44fc48fd8d22) (w 0x288c128867c93f3 0x27e47b04bd19e86 0x23f421c858d17a2 0x22d247ec69100a6))) (q (q (w 0x160448949f993f2 0x2445688a9017a 0x100453948a9914e 0x244e583841906da) (w 0x244c79c855b0dd9 0xdd400a83a9136a 0x2f42248c3f1672 0x144428980091182)) (q (w 0x252c4968ac90f5a 0x12ec45a84b900a6 0x305e14a862e8977 0x143c625cb650396) (w 0xf0c456844912fe 0x25fe2c686030bca 0x2bca625c6031895 0x143c2b787b912fa)))))))) (q (q (q (q (q (q (q (w 0x17941e1897f1896 0x12ec4fc8d330c06 0x23f421c88b50972 0x1a4434b858d00a6) (w 0xa540ef827a8873 0x10e621c88b68977 0x23f651182511e85 0x25fe031800719b5)) (q (w 0x1a824fccc610f39 0x25fc1a049ed93da 0x289445e497f8f3a 0x143c4f587d1144b) (w 0x24b4416882b0f4a 0x223d2c8bb1182 0x12641f388b508be 0x2f242c08593117a))) (q (q (w 0x143c284850b087e 0x204432d892d0d42 0x347c4a58ac91252 0x10e445d88c1118a) (w 0xb961728c8887cf 0x14c1f387a50871 0x289446043e79ec6 0xee409944399176)) (q (w 0x349445947a5876a 0xf9e34883e6944b 0xee2e4803b0781 0x22625cf6319f1) (w 0x21b2630c15f02c2 0x24b4644c8c50a4a 0x36aa6d6c15b1b57 0x3d8c6d6800902ae)))) (q (q (q (w 0x22625c3e71896 0x56436c4dab82be 0x1b626d6c3e70012 0x1b661f38dad02aa) (w 0x2adc3d680c509ed 0x21c44a5810d0a2e 0x564086c69711b2 0xf9c09c82f10012)) (q (w 0x131426084c70972 0x55408648718db2 0xf9c09c82f110e2 0x131426084c70972) (w 0x4361f38c610db2 0x1c2427d83c91199 0x21f236cc4491e72 0x1b6448088ad139e))) (q (q (w 0x22dc5718511083e 0x1146b58139116a 0x1c0c1f3816b00b2 0xfe44a587ad1592) (w 0x3d8c34b810d125a 0x1ec455c88a88e13 0xdb41d3847107da 0x22d41ba83a30932)) (q (w 0x252c3d68ac90e06 0x14444e747b187f2 0x2b2438188b51142 0x244c1fc894b0f5a) (w 0x5b449688850f62 0xbc435c800702ce 0xf9c3848f631896 0x59e45b8053021a))))) (q (q (q (q (w 0xe8c1b683ed17ed 0x20c445947b19226 0x1b62438c8bb1182 0x1b662248f391e2e) (w 0x234c4aa80870121 0x22a44a687b10db2 0x1eb456487030a22 0x22dc49683f91296)) (q (w 0x4e4178816704c6 0xf9c3848f63000e 0x1a5c08688b500a6 0x72c74d830082cf) (w 0x35460b862f04ea 0x1fe4658800901b6 0x59c3018a2317a2 0x14c625858d07ce))) (q (q (w 0x289424c4167821a 0x24f400446d9887e 0x1c2436c8a968e13 0x252c2878ac91762) (w 0x59c02983e7125a 0x3aa236cc8b51896 0x227446088bd043a 0x2423d8c8851176)) (q (w 0x23440d085210442 0x230445e886d1d52 0x143c45a88bb113a 0x24b41fc894b0e06) (w 0x32341e187b104c6 0x1b640ab892d0a1e 0x4340b383e70272 0x227439688c08123)))) (q (q (q (w 0x242290c8bd1176 0xd7a048cf630d2e 0x245b286d702ae 0x1fe42f28cb10a02) (w 0x59c048860317a2 0x14c2c68c4b021a 0x22da048c69107ce 0xee41d1410d90e2)) (q (w 0x43404a89130166 0x158c67f880b00d2 0x12e40488053034e 0x3820b3c009116a) (w 0x1c821f3c2c31582 0x230445b88c50a2a 0xe8c1da8cc68db3 0x39425c810d1226))) (q (q (w 0x3d0440588b5021e 0x2440d3805302ce 0x11fc5e981ca82cf 0x1e74070835108c6) (w 0x39408782610586 0x26744dc86d88e5b 0x2f4436cc82d1056 0x4347b380090e5a)) (q (w 0x14c0b388b50972 0x33fc7a0858d034e 0x1a5c048880b0ac6 0xee4067812e82cf) (w 0x244c00483a3076a 0x3cc36c8bd1127a 0x22d43be84b9021a 0x26747a0858d034e)))))) (q (q (q (q (q (w 0x59c34b8abf105a 0x59e348809100a6 0x358c1a38ccb12dd 0x1a5c190846712fe) (w 0x2403485371182 0x69c7a0856319fe 0x2ffc51246d99016 0xd24410472d86ea)) (q (w 0x7fc2d9830f1c5e 0x204432d8a8b0d42 0x3374462430f9252 0x1bec3ad830f0efb) (w 0x12745df81070de2 0x22d423384b90e5a 0x2304416899d008a 0x48c1788697113a))) (q (q (w 0x3d0403485371176 0x2436c880b034e 0x2442b1816719fe 0xa6c4ef8bd2861f) (w 0x116c08781cb06e6 0x38413083db06a2 0x1a5c1f3870f0f3a 0x158c67f81a70586)) (q (w 0x39408780070b1a 0x10e21f3c80b1e82 0x1b662c6853d17a2 0x6341a380af13d9) (w 0x21dc01c8bb9031e 0x231432d8a8b0606 0x207c4f587d10db2 0x24a4416882b1022)))) (q (q (q (w 0x33fc0d388c11a3e 0x3d04072810f0ac6 0x59c18783e71016 0x2be34880530122) (w 0x2ba187c1570011 0x2440b3880b12f6 0x59e2c08dc4815f 0xe41d143e79166)) (q (w 0x43404d84210172 0xa5c7a081a7116a 0x37a2086c56319fe 0x1a4408646d98136) (w 0x2bc0488f630d2e 0xa5c7a3410d80a6 0xdc72b81ca8e5b 0xc0c2c08877117a))) (q (q (w 0xa8c32d8a8b0c82 0x43c07082bb0efa 0x36e451242bb81ca 0x117c45a849906ea) (w 0x26744f582bb087e 0x2468f88c1105a 0x202c45d81a70e5a 0x2bc7a0856319fe)) (q (w 0xaee048810d00a6 0xaec23082c701c1 0x1cb4004810f01ca 0x3d0405781a700a6) (w 0x434405856319fe 0x434405897b0122 0x113479640918122 0x2cc1dc8b2a815f))))) (q (q (q (q (w 0x43604a841f0842 0x29da15dc0911185 0xb9c18042c787aa 0x1df60d389948eb7) (w 0x1ec60f4809f1435 0xa0414182091a29 0x21f60ae819290e3 0x2286003816119b5)) (q (w 0x2e82454c03f0781 0x19aa468c3710802 0x240626984cb09a2 0x29d24bfc45f147d) (w 0xf8c45049cf87aa 0x2ae61eb8a7493db 0x24ec539860514e9 0x24ee2b984d11572))) (q (q (w 0x2b0649f8c8d1691 0x263a571c4fd0835 0x37842f54b498716 0x305e4a989d497ef) (w 0x29aa625cc65112d 0x132c6038a7508ba 0x301e00183ec88bb 0x18c41e0820b007d)) (q (w 0x31862f785de807f 0xd12632c22f190d 0xe6c50e4b839706 0x4d417480f0943b) (w 0x180c52b40f1825e 0x24a60b489289997 0x244266dca611111 0x1562373c6e70dc2)))) (q (q (q (w 0x1b8c4874d6b9066 0x53427b4dad8dc2 0x2044264dbf82d2 0x24743d38dbe909b) (w 0x244621689109b87 0x2152419c1691065 0x1d020d4c86d0352 0x23d23a0c16903ae)) (q (w 0x35ae0b488cb1ad6 0x2a3a6e9c40514e5 0xbe2718c3ff1d32 0x22fa0e9c30703a6) (w 0x6ec2bd4e3d8dc6 0x1b9e37389149d33 0x22fa74ec3c9153d 0x2b4444449c39386))) (q (q (w 0x18a2756c16919b6 0x202c45c4ed18d92 0x3be614b82809dcb 0x3bee0728111025d) (w 0x29ca2a6c36d0a99 0x24c0044efd8c06 0x1bae37588be8127 0x2312782c4d1131d)) (q (w 0x13542bd49bd937a 0x1b9e6d686e69e17 0x36b642281d71071 0x342c45d87411111) (w 0x345615f8d149e1b 0xcfa621cb9b1885 0x31fa68ac3411a2a 0x1b411d4c7f83da))))))) (q (q (q (q (q (q (w 0x38ec6214f1780d2 0x38f44624b9b9736 0x38ee11780089887 0x225a70cc2851c31) (w 0x23ea71ec8ff03ae 0x20b247bcf3b11ee 0x1d5c770482d82d2 0x39a445e475782d2)) (q (w 0x1dd43f64e6990da 0x2a360b48a8c8eeb 0x68a0cfc169033d 0x5a424c41a382d2) (w 0x15be0b4856e8933 0x6920d0c1690341 0x5a427c41a582d2 0x13de0b484f689f3))) (q (q (w 0x127227ac16909e9 0x5a424f449d82d2 0x126e0b4849a893f 0x105227dc16909f5) (w 0x5a44ee441582d2 0x253e0b4894e93bb 0x24b2252c1690949 0x5a4545492d82d2)) (q (w 0x2ab60b48aac9517 0x209a568c16915a1 0x5a436f482782d2 0x20ae0b4882a8dbf) (w 0x20ba4a5c1691295 0x5a4567482f82d2 0x2ade0b48ab6959f 0x1f9240dc1691035)))) (q (q (q (w 0x5a41c347e582d2 0x34260b48d08870f 0x24ca5a9c16916a5 0x5a45e4493382d2) (w 0x24de0b489369793 0x208a5efc16917bd 0x5a442c482382d2 0x20860b4882090b3)) (q (w 0x2602566c1691599 0x5a4708498182d2 0x396e0b48e5a9c23 0x752529c16914a5) (w 0x5a475441d582d2 0x329e0b48ca69d53 0x26a2446c1691119 0x5a476b49a982d2))) (q (q (w 0x3b860b48efe9daf 0x10ba628c16918a1 0x5a4774442f82d2 0x39e60b48e789dd3) (w 0x3d4a590c1691641 0x5a47094eff82d2 0x21ce0b488729c27 0x340241dc1691075)) (q (w 0x5a449a4d0182d2 0x2b0e0b48ac2926b 0x37da2eac1690ba9 0x5a40484df782d2) (w 0x182e0b4860a8123 0x14a528c16914a1 0x5a44d0405382d2 0x25360b4894c9343))))) (q (q (q (q (w 0x252a0b4c1690575 0x100459642bb9dee 0x2b7277bc62f15ba 0x3ec4d04f2195fe) (w 0x3c9e4e688549343 0x2fb2796cac90939 0x221a163c4d3058e 0x1e44e6485990b2)) (q (w 0x3cbe20c841f06ea 0x3f40eb89ab0939 0x222418c88549357 0x230279cc10901f6) (w 0x50c4c04f3b8d0a 0x3cf64cf849e9303 0x22a27a1c37d093d 0x641e043a5874a))) (q (q (w 0x205c2b948a98046 0x3d4601081f29e8f 0xa027a3c2c71e8d 0x242e0f9890b0146) (w 0x9fa7a9cc8f0d6d 0x2142735c27b1cd6 0x1a2445a4f658d16 0x3db604081a29ed7)) (q (w 0x6325fbc23117ed 0x6f47854f6f80d2 0x15e4740857a9ee3 0x3dd62878a5e9ee7) (w 0x6820c9c0d30325 0x5746f54f77827e 0xc003811a9bd7 0x11c406486dc8237)))) (q (q (q (w 0x3dee0fb826c9ef3 0x11ee23d80bf0db9 0x13400981f7197d 0x684138826f0182) (w 0xb5c39187450346 0x170418b8b8a8dbb 0x2fc0cf41e783ce 0x2dc205fc0f5024e)) (q (w 0x4e40d24b8b81ba 0x3df639186de997f 0x24a440f4f7f834a 0x35fe6bf85789f03) (w 0x10a74ac1a71d29 0x8745674043877a 0x3e161da8a629f07 0x4ba48cc28b1231))) (q (q (w 0x7a44a24f87836e 0x3e2e61f88b69f13 0x227c6c1bf0af1 0x21527c7cedb013a) (w 0x26e427d4f91835e 0x3e560a0886c9f27 0x22ea6edcddb1ded 0x3645344ef78b02)) (q (w 0x20441e4f9782be 0x19145b484fa9f33 0x3e7634588c29f37 0x23127bac3471ee9) (w 0x181c5e74f9f8cb6 0x2f6427a4bcf8bce 0x3e862248a8c97b3 0x2f7a7d1cf3d0349)))))) (q (q (q (q (q (w 0xabc4d24fa58f4e 0x3ea675889649f4f 0x3ca60a681411e51 0x1b527d5c44909f5) (w 0xc644444fad85ce 0x3ec62c089089f5f 0x2ca23d3c7a709f5 0x3bc43004b298b02)) (q (w 0x21b40dd8f989de3 0x13d4287851d0af2 0x1e6c4dc84490f12 0x137457888b3174e) (w 0x16f445d84b109c6 0x2e8c45b88c5191e 0x29dc6218f3b0c6a 0x26144de84d3116a))) (q (q (w 0x18142de858d17ae 0x29dc79d8635191e 0x1e264c28c43137a 0x16ac2de8bf51175) (w 0x107c2108c1b06ea 0x1ef47b680791166 0x3a3458b81a7107a 0x1c8c4988b1d10da)) (q (w 0x3ec61f87a30f3e 0x134c45a84b11e76 0x26f453b84e710aa 0x1e2445e89851886) (w 0x1e261ea8f2e8b7b 0x2044428e971079 0x2bfc51289cd011e 0x15e40d387891166)))) (q (q (q (w 0x16f445b84e3102e 0x134c45a84e710aa 0x310c25889bd14ee 0x2c5c41e4789930a) (w 0x134c4688788939b 0x22dc40b8f3b0c6a 0x26f453b84e30b7a 0x1a047a945bd930a)) (q (w 0x2f52340c1c70412 0x17ac056878984ee 0x2fd61f08d9b17af 0x3b725ebcbd7083d) (w 0x1c8c3458889034e 0x2f5c1e184f50f5e 0x2fd445b84490a1e 0x16343188aa90d02))) (q (q (w 0x3cec31a85730d0e 0x310c2de857b137a 0x4246604c8f930a 0xf0c647842106ea) (w 0x1a045fa88b717ae 0x18c4554868b1112 0x1a1c2c6850f0af6 0x3cec31a85bd0ae6)) (q (w 0x2f5e4c289bd1886 0x21541ba80fb1981 0x3cec05681bd0842 0x205c45b850f0af6) (w 0x15cc4de8bd70b8a 0x2fd62de8c43130a 0x15ec0df8f391805 0xffc1b9848f18ea))))) (q (q (q (q (w 0x205c45b83751982 0x171456e83c30a1e 0x15cc34388b517ae 0x26f42de89851e76) (w 0x1a2c4444c8f9886 0x108403c8edd981e 0x15ec0d38bf5191e 0xf0c27a87af0e46)) (q (w 0x1124287868715ba 0x171440b88b71e76 0x15cc4de88b517ae 0x2fd62de8c43130a) (w 0x69c03c8edd1379 0x3b762de89850af6 0x339c647801d0169 0x18bc03a8edd0842))) (q (q (w 0x13d43d7872317ea 0x22dc1e18b2b0892 0x171463a881715ba 0x15cc287868717ae) (w 0x26144de8c431e76 0xfa25ebc8b50b7a 0x69c58143e987fe 0x261445a85bd0af6)) (q (w 0x127c3d1872310da 0xdf434588890212 0x2f5c45986871176 0x3cec45a88b70892) (w 0x1fe466c4bf5937a 0x30e47a94c75800e 0x6fc3cd831b1412 0x22ec1be843f093e)))) (q (q (q (w 0x17145eb88b30d0e 0x205c34588890212 0x26f46218f3b0ae6 0x22d44c285bd0af6) (w 0x1d9438187b29873 0x30e428681390662 0x2ecc63a8bf31b26 0x16340d385eb0426)) (q (w 0x1a04675852d0d0e 0x22d42bd85c51ce6 0x1a2c444889d055e 0x18d42b98bf5102e) (w 0x310c2de89851e76 0x32741e04331937a 0x352a3b2c1f30036 0x15ec0d3888503ae))) (q (q (w 0x16f44c286871176 0xcc25f9c285137a 0x2fcc14189450bc6 0x1a0444481090eca) (w 0x17146758e730d16 0x22cc45a8bf5102e 0x18d42b9868717ae 0x310c2de89851e76)) (q (w 0x251444e4331937a 0x112414e87651b86 0x1a2c303868110a2 0x17146758e73116e) (w 0x31cc29981bb130e 0x15ec0d388b50662 0x18d42b986870a1e 0x310c2de89851e76)))))))))) (q (q (q (q (q (q (w 0x2ca445e4331937a 0x171440b88b70892 0x22cc45a8aa90b56 0x1a1c45d850f17ae) (w 0x16f44c28f3b0ae6 0xe92303c9bd1886 0x171473988a90d02 0x1a1c63981bb130e)) (q (w 0x22a405680a28d03 0x205c50f85c51ce6 0x181c198868117ea 0x15ec2b986870b1a) (w 0x26f46218f3b0c6a 0xcc65eb85bd130a 0x107c05a805700e9 0x101e14b84068b7b))) (q (q (w 0x181e056831b037d 0xcc218cc319037d 0x22e2198c9bd0d12 0xd840e546818dd6) (w 0x23043a88888930b 0x26123a8c8bb117a 0x28e4369498785ce 0x179a4dec3311aba)) (q (w 0x180c7d48c290f12 0x263c1c584211226 0x15cc298853f0a86 0x1a244e389c31202) (w 0x1e261988a930d26 0xd842c686470da5 0xcc45ea829d1446 0x3cc3db889c9473)))) (q (q (q (w 0x39c369813306a6 0x72c00486471d36 0x9dc0df8a230b1a 0x143c51c8d33013e) (w 0x22dc2bd81a70a8e 0x18a42e483bf0c5e 0x1064210805d0786 0x29542988b7f1226)) (q (w 0x270c4e38573131e 0x195c46040e78662 0x1ede21f84490c8f 0x308c51cc6911111) (w 0x1a7c2ca85811182 0x1c8c498899d0932 0x2d4c3d787ab0f52 0x22f446188bb10da))) (q (q (w 0x15ec0d385470a1e 0x2c1c1c68375116e 0x15cc4c785430a62 0x1eae45a89c70662) (w 0x22dc594c7231605 0x127434f859897af 0xf1c551810b03b6 0x1ebc3ea84f9079e)) (q (w 0x1a444448bd70f46 0x22ec43688c10286 0x11241d388bd1186 0x2c0a2ccc8b7116a) (w 0x16643d5469f8e06 0x15ec0d385470a1e 0x14c4583838d06ea 0xcc42b9898f0a86))))) (q (q (q (q (w 0x24f40b24599938e 0x22741a08ca50f57 0x1b3c2a387890b32 0x15cc29880e70c06) (w 0x2f5e4e189c70662 0x37d411d82771af1 0x2c1c1db863117ae 0x263c073860f0c06)) (q (w 0x270c2b985310a86 0x8ea073c331138e 0x93c6fa83ed0cd2 0x19a61988543049f) (w 0xdb430683ff1e41 0xcc43348681049e 0x18a43548bba97af 0x15cc12786810c1a))) (q (q (w 0x39c3c48bd70662 0x8f404e8db097e7 0x2c646d8423d8472 0xfb456e4bf58476) (w 0x18c46fa860d0b8a 0x6fa61ccaa10c5e 0x245c4af81cb063a 0x151c2bd80e70d6e)) (q (w 0x310e19886810ae6 0x22d463ac44912c5 0x1bac19886b9191f 0x127c0098b4099b3) (w 0x24c4564859b15ea 0x1f943ff8801079e 0x241c47f85810c7e 0x391a009c8e111da)))) (q (q (q (w 0x18fc12b87ff0c3a 0x4c45e88bb0b02 0x2304621865919b2 0x241d380bd0d0a) (w 0xdd45698add19ce 0x1a6c6fa8b0707da 0x15cc2a1850f0426 0x39c5f98c390d02)) (q (w 0x2c1a009c3310f12 0x1a1c009425799ca 0x4246e1401381ce 0x1ae44b1889d1112) (w 0x1f9645a850f0662 0x1ffe0d386eb0462 0x75c136869f0e85 0x22ec43689631112))) (q (q (w 0x151c37586b9116a 0x97c0d383310d02 0x230466c87ff110a 0x15ec343868b0d0a) (w 0x84c07387890ae6 0x227234fc6810026 0x1adc2e389bd1302 0x267408f88551c4e)) (q (w 0xf0c22484f50f52 0x1a1444485e51182 0x21b445c868b1456 0x143c5b8898f068e) (w 0x84c4af8a270da6 0x2bba08fc3310c06 0x19dc3a1c37315fe 0x33ac45a88b7023e)))))) (q (q (q (q (w 0x1d0a08fc3310c06 0x47c073474399d6 0x4e009869f0f12 0x47e4608fa71111) (w 0x227434fcd2b13d1 0x1a6c34586850ea2 0x171c5e547518606 0x18342e28b2e8fff)) (q (w 0x30a43178aa10c62 0x23864c383309003 0x1ad640086270d69 0x227467f814d023d) (w 0x72c34582df067a 0x1ad431486850c1e 0x4c45a88b711c2 0x1ffc18183310f12))) (q (q (w 0x181c72846b581ce 0x1a1c1c7868b190e 0x183c301829d160e 0x151c2a1898f19d6) (w 0x1ffc35a85730af6 0x1e2407388010026 0x75c44446078662 0x14843f4874504da)) (q (w 0x22ec14a8885043a 0x27a444e81cb117a 0x1a2c34386790d96 0x183c30186270d6e) (w 0xcc434282850bda 0x1b5c52289848d6b 0xfb41ff89078662 0x16342e38b2b1446)))) (q (q (q (w 0x33ac57f862915ba 0x200430386850d6a 0x4c07387890662 0x1a2c5e287e48c0f) (w 0x15ec0d386eb0026 0x1a042b988c119b2 0x39c34287890c0e 0x28ac2f347e58662)) (q (w 0x33345b48b5292bf 0x19644f48889113a 0x172c35b868b0ae2 0x22d445b886d131e) (w 0x15ec00987e50396 0x230466c85470a1e 0x15cc19880e70d0a 0x4e3c486070d02))) (q (q (w 0x222427a8b290f5d 0x1e2445a88b710da 0x1a2c34385cd0786 0x4c0e386790d6e) (w 0x1e2434288c119b2 0x15cc2a3850f01ce 0x1a042bd81a70662 0x151c2bd83190c0e)) (q (w 0xcc430386810ae6 0x323c79d401381ce 0x50438d89b909ee 0x21b400988891606) (w 0x1e2435c88b5116e 0x151c28786eb01ce 0x15ec0d383310ae6 0x9c6070d02)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(9,981903479915282561),(29,596752388752150814567853006993),(31,596757224602989713222991478918),(33,977373488317800582),(41,74962256289190918019350625),(47,8633923006042299809964),(56,797222905616375946),(58,130302598029450),(72,74961887142613322904313953),(73,788210208870621318),(87,34759827421229969580310534),(95,86448526675474819022266387),(102,534854176828936409132123234440),(110,7416311777693990502540),(113,10183021592041931055122),(115,1117011468736397441),(116,64383048328715367900954771),(120,534854175943384603354314457224),(134,69521130766637818761543819),(141,117657945956491),(142,117659959230615),(143,73146727093373502279122970),(157,224852074258438),(158,990912328102273181),(169,27202970889757340920266758),(177,102265051635847),(179,109412029908202684592807978),(180,9150620989088540393569),(195,121508719665298),(201,66498705451566761984024716),(202,455612715245090992391564951686),(207,157232310468630),(208,157232310468622),(209,157232310435854),(210,157231907782670),(212,10470228001),(214,1058470171944280203),(217,123155772473377),(225,222104838832168),(232,31131758528153741401669642),(233,11437526317883373985814),(234,38690238179429178918953002),(243,72846303851798961763590289),(247,100067437764751),(248,120410416210059),(257,101716571013289),(263,7969898772231695442056),(273,17531121683048928624328710),(277,71031291808897980798419078),(282,1058470170803527819),(286,1053956124741828779),(295,8634058125027982057643),(299,626468390562259068386314674380),(301,5111711970866114490478215791067284),(303,131951059410991),(304,8892389092256384262289),(335,72541969418522507976229004),(336,1080963428250878096),(349,576510782230208526),(355,9187514500331408662735),(366,63140926257734053179022696360545189960),(370,139102986346675),(377,1378133375638200343),(382,1058448729185902765),(391,986374640459923590),(408,2064513),(413,6936818044362321772691),(432,139104395698349),(437,220457719136328),(451,846849518089030855946956030024),(464,1035945026109628550),(466,38552277366826182302005448295809417350),(493,76171255918323485374070989),(499,109415387251655096578826282),(500,995415378242396298),(513,111611974123661),(515,8892262984867868934280),(522,1504245711217672206),(526,113812741644303),(535,7140022261010161706786314215194656),(540,7505387898413048040905252072546458),(542,4132503064259890610248),(558,626472621950201671078523887816),(564,133055739748507),(573,28110329535413350150782982),(574,124523639479311455545344020),(588,1540279456911474758),(589,1540279456911474710),(590,1540279456911376406),(591,1540278906820018198),(594,316950432973831408656149200956),(598,1914089222441615402),(605,1085468127255675049),(614,136903762043084),(624,136903761952921),(634,1558296054712647754),(635,1558296054712647706),(636,1558296054712582170),(637,1558295504352788506),(639,9335169527061300076717),(656,109416715953224384858914863),(667,66196547657538609962229900),(674,1121520017105748125),(678,1008927827197239452),(680,563013731606028348),(681,58491143595836943550005854831098126368),(682,1288082823433101326),(683,34760233285634986286137366),(684,12765628834750780792858),(685,1558304301049856011),(686,12322888959833657655343),(687,3247018808627060539418),(688,4722776353870404911121),(695,12987084341976316444704),(696,616567288136508743590943850657),(708,73450951463264434129682638),(716,74962034865228686050730043),(720,128106460790951),(722,124807925784691),(734,71636492556932600411832456),(744,1117024664621359272),(746,8458081755156015649691427482067026),(773,8929278100440655380518),(776,1121528812594921645),(789,9335137998015349260457),(795,119857237205085),(801,1544798451580682290),(803,1099002567986659442),(819,37783396502006285545832488),(820,579423948617354070653589086337),(821,9335169526511208923336),(822,921139219441970303187357696050),(824,1139544311153205436),(830,9335169527061702738093),(831,626472622208523650349258932396),(832,16107962497),(833,136355885326525),(847,8929070911222122463402),(858,616566986089480727932328820865),(870,38690090808156164995727385),(876,1085481321395208337),(878,130868470732792170920804366),(879,3539072),(883,138555110064257),(885,16107184225),(886,213856219643910),(887,120410415939723),(888,216055242899462),(889,218254266155014),(890,213308745809960),(891,34456525915544702910005266),(892,222652312666118),(893,224851335921670),(894,1842038771873669164),(895,986402131606552718),(896,1400676665629884454),(897,3514655),(898,3547451),(899,9150598488137598763160),(900,113809856544902),(902,1085463728873414795),(903,76471457997153916479946886),(904,3547417),(905,932353984919879819),(907,3547421),(908,3383583),(912,856757874586225719177231654945),(913,3547423),(915,216057524879400),(916,218256548134952),(917,220455571390504),(918,8892118861434261217419),(919,3187043),(920,990912328437547147),(921,3186983),(923,3350823),(924,17531343052985563827470346),(926,32644945066125572801159182),(928,4722830383870988599310),(929,75264524664632913168072911),(930,3547439),(932,17531416866987303042629638),(934,168780672630856),(935,11437499272096421175318),(936,616564870210915885059058565167),(937,3449143),(939,23878351220449002249256982),(940,3547447),(941,6973693518111768363158),(944,3416379),(945,32644945066126123295170586),(946,70126184012810431172509863),(947,14020088512500852293692),(949,76473708765672976156090523),(950,3187015),(951,1094477526070542490),(952,3219829),(953,218258695880776),(954,2990435),(955,222656742391880),(956,224306009833544),(957,3252597),(958,139103322202145),(960,32039633624114613744893962),(963,3383631),(964,118211392700545),(965,3481935),(966,3514703),(968,9298140864396686942298),(969,3318099),(971,3318109),(972,3383639),(974,6936818045460759527558),(976,12655551931824233791558),(978,7416487435122425118868),(979,1292583126337929242),(981,981898528690495634),(982,3514715),(984,70729798237272470224715911),(985,1288077325875019802),(987,9003029019348689412179),(989,3121505),(990,34759975017706602023297038),(991,3514721),(992,1396163716999209010),(994,563003285842886688),(995,576509136654090295),(999,3449191),(1000,3416427),(1007,13208332681418425950255),(1008,131955220553745),(1016,37480832969660159670714408),(1017,1824024375511933004),(1019,32342381650910976496230442),(1020,129207784136843),(1021,1103514961828012178),(1022,35063092006408789468790858),(1023,136905372410025),(1024,76473745654661373983580336),(1026,38688983926947801589170246),(1027,76171477306278366437531848),(1029,10469777441),(1031,76171477306278366437540040),(1034,3449209),(1035,123709890977992),(1037,7708172398800220013494626989596701),(1038,15100805213),(1040,563016481593065532),(1041,576529479565672540),(1043,576527280542253112),(1044,3383667),(1045,3408000),(1046,3440768),(1047,3473536),(1048,38689869442725882091987023),(1049,2842752),(1050,76171476923427309207920729),(1053,86446239720610822038487062),(1055,131956429406352),(1062,1134986279256711183),(1063,8634085150470546735193),(1064,117659959230487),(1068,4665414777546231610184400822984736),(1070,1117015863091470423),(1072,467997858884264306003884032134),(1073,62478827583202574600462077227852234808),(1074,1117015867252736089),(1075,9298240005716868702286),(1080,6899915548466227757198),(1081,10552519480646496944150),(1083,55616380669045303061651592),(1084,4126130632637211089326710769436594441137119259),(1085,1080983767806246939),(1086,66499000599488434212601996),(1087,123709488201888),(1088,1135030266030686301),(1089,819750799357165583),(1094,576487143736950822),(1104,8929210537655118815371),(1108,1044953874295808135),(1109,8855274904080005603375),(1111,13208765039629923311714),(1128,8929291605748087439565),(1134,8053899350),(1135,128657693171867),(1136,1085471426461630593),(1137,9298212923638247186507),(1138,9298167937122211668057),(1147,138554573062273),(1150,76473450479738993235148974),(1152,9335137995266167873751),(1155,1085497267333693569),(1157,569514684466392652439331405958),(1158,911198831170329092483483123760),(1160,1135039055814991951),(1161,74962293200719308108980422),(1163,1139542662825058485),(1164,1360149213027319825),(1165,8670987648569691291822),(1166,1288079525166710806),(1167,113813010899089),(1168,1008908577555570715),(1169,119311441690777),(1170,13872496542763753201752),(1171,65288746528713412862705809),(1172,3383424),(1173,1058466873409683663),(1174,576514084792107040),(1175,3099395317540793450536),(1176,3481959),(1177,4722884455657577693222),(1178,576527279736946744),(1179,544999334170386520),(1180,13892149319),(1181,74962293205220159091564751),(1182,13892804747),(1183,120960977592459),(1184,129206509478030),(1185,113812742217863),(1186,1058448728514674830),(1187,11142297321521979711530),(1188,129207783759915),(1189,3506304),(1190,576510784042172438),(1191,1771099121151471960078),(1192,13892698183),(1193,13892116495),(1194,1288079525166710798),(1195,11142315338119512449038),(1196,1094477525801844870),(1197,14020088512500382261301),(1198,8892371093803075444872),(1199,136905037275306),(1200,88521223381088),(1201,121504357154906),(1202,139104396075240),(1203,191870416814152),(1204,29017651170518961222123548),(1205,1139543212648317130),(1206,123708548317337),(1207,103914385932346),(1208,136904298463385),(1209,1139513522008596634),(1210,139104060383445),(1211,55314591967526261657600136),(1212,2744623),(1213,120407060603014),(1214,3383643),(1215,990912328974688403),(1217,1292566082363932698),(1218,1139543209560932520),(1220,102814874558598),(1221,12802616916633994494044),(1222,139103321718937),(1223,139103322218696),(1224,9334894775043940892811),(1225,1139531116141191322),(1226,139103322202272),(1227,3481903),(1228,1914056233065955342),(1229,1697887849535553558),(1230,3449175),(1231,2810143),(1232,3247018808625516986393),(1233,12655042961845294792792),(1234,3209985700644520198170),(1235,963870386218524806),(1236,4722830383871055749134),(1237,2089306092919755649107823954173966),(1238,139103053766856),(1239,9150593984536427307062),(1240,3416445),(1241,4427475311459307946008),(1242,213310893555784),(1243,500184299868763656465291255862),(1244,3416411),(1245,27506309415048039130251290),(1246,9187577556771357917313),(1247,139103322177736),(1248,127008023109774),(1249,16644964481),(1250,2914918868503589240846),(1251,16644833409),(1252,2941271),(1253,8301989710103177642144),(1254,123708816728080),(1255,8302021240799134081227),(1256,133047014580307),(1257,133055537406035),(1258,13208413754460270542886),(1259,8634085096041432768608),(1260,1008926173768187931),(1261,1035930179346415643),(1262,70370891841550),(1263,132505715417264),(1264,623996741502664501104538255512),(1265,12765709902292852490266),(1266,309521584070648513799190675530),(1267,127007485706375),(1268,8929070911221921120426),(1269,3449203),(1270,8929210537655454359691),(1271,132503567728809),(1272,118211392684167),(1273,833263249520951440),(1274,981863891188064346),(1275,8486484158686758821927),(1276,6936818045462168944774),(1277,113809588076679),(1278,102816753819802),(1279,8633918497494601515146),(1280,990912329109119178),(1281,1918659564040838266886),(1282,32340684347767820887670790),(1283,1103503417425625244),(1284,3416435),(1285,11142315338119445266446),(1286,896376796195283413657660768326),(1287,467996951341241270804879163528),(1288,111829881547431942942285874),(1289,136905372336297),(1290,113810661818503),(1291,13651153631026661179442),(1292,1053944579265749130),(1293,8633913992245169733770),(1294,8671010166567827783815),(1295,129207784038539),(1296,1080983771161567322),(1297,1139543212648317098),(1298,126458200178759),(1299,1139544862318485724),(1300,102814740168732),(1301,2040035),(1302,1859767),(1303,1139531116342493384),(1304,986406529451647123),(1305,118211393175753),(1306,9150688575524651630772),(1307,7933045819780329840787),(1308,1990710),(1309,139100906021032),(1310,139100838338653),(1311,990912328639144083),(1312,986403781007851659),(1313,3481963),(1314,139104060407989),(1315,1139531663749259406),(1316,842269349196808334),(1317,96218677321870),(1318,70729023428980979902242951),(1319,1103514963975757970),(1320,12766200861180406939674),(1321,4722848401019082522671),(1322,132506990731465),(1323,8707921672962785788108),(1324,139103322202328),(1325,1058466323049865370),(1326,15570698352),(1327,14020088508102268911676),(1328,136349642858551),(1329,129207314800838),(1330,1139544861244612796),(1331,15101239507),(1332,8634062630277010899082),(1333,1058469622188753101),(1334,85770296074299),(1335,121510599164104),(1336,16107307087),(1337,1117025214578606280),(1338,123709622509772),(1339,136904298930380),(1340,121510599188622),(1341,123709823836364),(1342,124258371321962),(1343,113643749955257344492765209),(1344,6288294749438710112992674367979542),(1345,128650578813027),(1346,128658296430691),(1347,1288077324331466777),(1348,4722848418613416312911),(1349,563016481593032760),(1350,576511335945879578),(1351,132505983885488),(1352,563003285842837578),(1353,1859799),(1354,27506161805062804009533446),(1355,8634067138824709456076),(1356,63145794036037720617211347521329856569),(1357,1135037413930541228),(1358,7505387856700126030729720984199195),(1359,13356005721448725102666),(1360,136905372786864),(1361,27506272503542194532073478),(1362,123709622419609),(1363,12765628834750780792861),(1364,1135039612953886941),(1365,134702725243050),(1366,1288061931168702486),(1367,36573880323514957748928556),(1368,32039412254177976394006534),(1369,1139539913509396685),(1370,1139539913509298381),(1371,70370891874326),(1372,8670983143871089336523),(1373,4722884450159214059549),(1374,1837521979918901324),(1375,842258351462817825),(1376,120960977592522),(1377,4722929486155286315037),(1378,1013423729370775712),(1379,120410415964299),(1380,3514711),(1381,123709554892945),(1382,576493741612089370),(1383,576493191252230170),(1384,576491542320398358),(1385,13893189767),(1386,34456525915544701768908806),(1387,15101296673),(1388,15101296729),(1389,1950088878576943126),(1390,1035945575932575944),(1391,1035948325181448397),(1392,130307229155533),(1393,8154447284910385840270),(1394,13208413754460270772294),(1395,129207784259659),(1396,7969822186296669536289),(1397,1540279456911474743),(1398,1139547611231781084),(1400,8671005660219757420744),(1401,1558296054712582203),(1402,891425031574052344718489616454),(1403,16175169641),(1404,1058466323049701515),(1405,15100805209),(1406,15101239456),(1407,136905372827879),(1408,1288072926284955665),(1409,10551947485560401297437),(1410,9335169526511208865992),(1411,1053962173465329862),(1412,1135039612953886924),(1413,9335151511563212128460),(1414,224855966539786),(1415,15090724729618744590346),(1416,13892698187),(1417,26297235985448724523532298),(1418,123709823361169),(1419,123708816728209),(1420,1053937981860438159),(1421,186368428949510),(1422,1288079527045734425),(1423,76473450461721297264427152),(1424,2596455474971368998528150712025120),(1425,34759974995184208725999622),(1426,576504186167099414),(1427,2941275),(1429,8486466158039729242251),(1430,579425459663930110101102878920),(1432,1139531116543705242),(1433,1139544860908806301),(1434,9298240006267967611082),(1435,9298240006267967471818),(1436,12618090910408166268998),(1437,792729753094414482),(1438,198467486580808),(1439,4464503924086947323918),(1441,1878064824006230098),(1442,200666509836360),(1443,284758853980834210783664201807),(1444,9335065932723656450247),(1445,129207382008015),(1446,4381495706021261461097490666356870),(1447,1288077323928805393),(1448,968358042658816138),(1450,30830486416546749686562822),(1451,76473745650166570851860680),(1452,120960977616923),(1453,9335174027361318961352),(1454,120960976576587),(1455,623994928667413969166757707983),(1456,13208337187768711700559),(1457,1558314196654506013),(1458,1139543212648267957),(1459,9335169527061367455956),(1461,1062978719844114637),(1462,7627077366491404415415201427030088),(1463,25994783138088232987738118),(1464,139103053611165),(1465,1139543212715376813),(1466,9335169527061367455961),(1467,114852565094406983399596124),(1468,7707632599820903830494030546501704),(1469,33853944816841031007174696),(1470,132506990600392),(1471,132506990485703),(1472,103375480398456633684475911),(1473,73146985798218124566413458),(1474,130305953980587),(1475,599233709255209296722970951818),(1476,1630361895557636173),(1477,626464458933601380211784532108),(1478,76473192009122789901680778),(1479,1139544311085883549),(1480,986391685037965469),(1481,8929066404872709161106),(1482,1139543212648243401),(1483,1950157048700657686),(1484,132506990616777),(1485,8965964399368870273158),(1486,1058449279075721355),(1487,118207768879242),(1488,8929215044004330766538),(1489,8929282601297611768013),(1490,225331384385924658206475477010),(1491,103367400792108542938767439),(1492,1013430876867133593),(1493,123709823836361),(1494,1135039612953878729),(1495,120960977158219),(1496,9335169527061703000269),(1497,130304208887976),(1498,599233709292125307270466224332),(1499,76473487400253688167121097),(1500,121510733349021),(1501,1139544862318362829),(1502,132506923630797),(1503,1540294300318351379),(1504,1085496717980852429),(1505,8892109854235006476430),(1506,76473487157030168680571050),(1507,1139547609687875765),(1508,576524531696156754),(1510,1612416766616059942),(1511,76170997623352613229904026),(1512,626472622208528154501192302766),(1513,65288746528717261354746001),(1514,797232803033186448),(1515,5050899414048846771540049217806465),(1516,12766160327676531458122),(1517,1085497268139040913),(1518,139104597278893),(1519,1288059731944095769),(1520,130306826453197),(1521,1062978719843836079),(1522,76473745663681217957617864),(1523,129206509478086),(1524,6936839127603273488371326264623110),(1525,8486488679886760829128),(1526,1035947225669820618),(1527,1058466323519676623),(1528,8929237562002467578061),(1530,1053956123936522411),(1531,71032730812568866141888668),(1532,932325396946477190),(1533,113809252556943),(1534,921139219441970303187357958226),(1535,120410416398475),(1536,8929215044004330725581),(1537,569517707961641409315949715604),(1538,986399382491603098),(1539,1053962173263995015),(1540,129207784562827),(1541,127007486197961),(1542,13208413748962376736809),(1543,1288077325875019790),(1544,1612398074985767010),(1545,13893156879),(1546,121510599155912),(1547,108206498352553511121895439),(1548,1094495119531794579),(1549,1135039612953886923),(1550,9298280541963685626060),(1551,1139540462661107912),(1552,1139543212648243404),(1553,10551947485560669921312),(1554,9150634522432981614804),(1555,1094477525197996179),(1556,139104396075184),(1557,8117553796212002873523),(1558,1666430276136091730),(1559,62476312257366017395436919340032163912),(1560,886441239347285044121161228386),(1561,13355924648406880313355),(1562,13892640843),(1563,9298240006267967250602),(1565,8154375214670621786268),(1566,113812943519879),(1567,12618090910408166268950),(1568,8929066404873044705419),(1570,27808651550416138681237526),(1571,614088989948012807706387939480),(1572,9335137988668561154249),(1573,1080977172481572918),(1574,139104932864160),(1575,1139544312226742453),(1576,576493741612023834),(1577,1085495068377907400),(1578,9335174030110165246157),(1579,70730278001255868154872008),(1580,9335142492817742848157),(1581,108211921663782136115421254),(1582,1630397080600928354),(1583,1080987068086222902),(1584,13356005721448724906026),(1585,927841586380546102),(1586,69520134529876093897367686),(1587,1080987069697146934),(1588,1058448728716075162),(1589,114852675792881974466011165),(1590,1080977172481187894),(1591,224854087524358),(1592,222657211752454),(1593,123709890822301),(1594,8154019390161777516627),(1595,1639378441600868396),(1596,1058459725644292241),(1597,102816485294234),(1598,1139531114798727325),(1599,1040428282691068039),(1600,1058449279075868826),(1601,932356186829086859),(1602,981904030141407378),(1603,8486322025257252274310),(1604,138548934877277),(1605,896312544523829383),(1606,120960977551507),(1608,120411087610010),(1609,614092012926716688527107997874),(1610,71032730812578761746538634),(1611,1094478076094660755),(1612,123705595469969),(1613,932341891634348177),(1614,109413622153383),(1615,8117414157133615882380),(1616,1049465169229701254),(1617,1040428282691272873),(1618,103366643761299),(1619,563003285909995552),(1620,1288079523354746894),(1621,76473081472792229632860314),(1622,96218677100583),(1623,1139531116342476954),(1624,132506990272685),(1625,986407629500252314),(1626,76170997447705630625464474),(1627,1135011021960126620),(1628,98416425255046),(1629,114852675792886373519163437),(1630,1135028616763613340),(1631,157240564826126),(1632,34760011924705551143452694),(1633,65288783381671362860073107),(1634,1135039063399309484),(1635,65289410746611903719719060),(1636,1058470171944542378),(1637,76473450479738995181469900),(1638,111829918476942290041921591),(1639,129204025663563),(1640,1878064824006098994),(1641,614091105973948924137363071015),(1642,11437499272096421175334),(1643,65288783458239153595138196),(1644,8855432568554635812947),(1645,136351656902713),(1646,1139531116342124698),(1647,1089992620221554834),(1648,9298244509316563935374),(1649,299598718729367594470465421318),(1651,1049465171377447046),(1652,1035947225669755014),(1653,136905372827849),(1654,129207784546474),(1655,13825351777),(1656,15034073201),(1657,16107962447),(1658,856721304912327355511609974813),(1659,16106922063),(1660,1135026959375073312),(1661,7563957791726800871560),(1662,16107962574),(1663,15033565217),(1664,106390195055573522660458525),(1665,1085496717980688557),(1666,1008903082950590497),(1667,76170628652458287556034715),(1668,827016490278240978391219650574),(1669,13824811023),(1670,164378196393990),(1671,846779546095444138),(1672,846779546095444141),(1673,9335169527061367193780),(1674,8965964399368870363290),(1675,13825605745),(1676,15033565297),(1677,132502963724459),(1678,13825220625),(1679,12281716825),(1680,13825605729),(1681,986399381686542483),(1682,126458199138375),(1683,16308101191),(1684,8670951612624236003466),(1685,102816753819818),(1686,995415378779332754),(1687,65289410570967669760229511),(1688,6862977020473640075402),(1689,139104395583661),(1690,1139539913509134509),(1691,1139539913509036205),(1692,16107815009),(1693,9335151511563211866284),(1694,1053955572166901857),(1695,981897978128900186),(1696,1139547611231781052),(1697,7600878270131204579382),(1698,8486321992267675230262),(1699,6715263404610951700495),(1700,27506272503543844001349638),(1702,1058470170803527855),(1703,792729753027223687),(1704,1085496717980590253),(1705,990912328102027403),(1706,1058466873409249419),(1707,15101263905),(1708,13577348635934797389872),(1709,65289410570967669760229521),(1710,1139547610761617589),(1711,132506721837225),(1712,1121528812594897041),(1713,990912328639144093),(1714,1139544860908757149),(1715,13355929156955920621615),(1716,139104060145757),(1717,579423645832091459789945266202),(1718,1080994218401956011),(1719,9150422813659485626426),(1720,4722776353871411855374),(1721,1013428671736447066),(1722,123708749643929),(1723,76473708765680674817933492),(1724,8634058125027780444298),(1725,9298167934925336166493),(1726,123709756276893),(1727,123705796829337),(1728,65288783476248604570755208),(1729,927841582420713487),(1730,100065759387671),(1731,594281947880267333963476230187),(1732,1139545409590984885),(1733,75263159357832243644145800),(1734,614088687900872197106937569428),(1735,23575750664013640577925126),(1736,14020088509750865256508),(1737,132506721837201),(1738,1058466322848276625),(1739,120406858768467),(1740,13208386729564038815782),(1741,129207314800782),(1742,9298086840444423774301),(1743,9150598488137263218840),(1744,130305752514731),(1745,623996742093032377854448730280),(1746,108202698242195238399959087),(1747,96768767614991),(1748,224308023345251),(1749,986391133134340230),(1750,8486322008206566809616),(1751,579425459663930110096941596806),(1753,1080949678985674769),(1754,2103172047373022330904),(1755,1013429226794713248),(1756,113812742463633),(1757,8707921672960638042284),(1758,1288079523153321998),(1759,1558296054712647739),(1760,76171182140359338062487722),(1762,13355924648408021327914),(1763,14765719648),(1764,129207314800775),(1765,139104395591853),(1766,981870491076845706),(1767,9298244509317503254700),(1768,1058442681200779430),(1769,9150670554528803823816),(1770,927826745054322822),(1771,299606879753503323454850826265),(1772,1139543211641249949),(1773,596757829582484924594895847593),(1774,842273747646120104),(1775,9150404784419448447030),(1776,8043694750228364476572),(1777,108203325485551235583762502),(1778,113643749955257346237980728),(1779,1058449279075877039),(1780,1085463728873414798),(1781,8080516178031825715357),(1782,8670811983992216232071),(1783,103367622207080622914215958),(1784,284758551638698843234070356047),(1785,120410617364555),(1786,13892935819),(1787,2596457950851484390713205973286944),(1788,132506654736553),(1789,8080516174183870578843),(1790,842274846889312426),(1791,1139513522210095258),(1792,1013430323420274833),(1793,846779546028318867),(1794,8486430115490425069607),(1795,119857236893723),(1796,8265123242997524987979),(1797,32342160285471893740584982),(1798,963872585039691799),(1799,3431472739662302363654),(1800,28455182449),(1801,846820508149126327687409426454),(1802,1396163716999208998),(1803,6125438744705404038538038238920710),(1804,1360184405720948774),(1805,11437247068317056942099),(1806,1819518574713471015),(1807,134705208270977),(1808,111225787635561995961163824),(1809,747786514375139103323181146126),(1810,109412398870107956040917039),(1811,136901614207129),(1812,792729753027199111),(1813,9335110967618539217053),(1814,9298240006267967193133),(1815,1837537373954220104),(1816,1085496717645291693),(1817,222109000056931),(1818,846779546430816403),(1819,10847144907794660253719),(1820,114852675792886373922185308),(1821,842269349062525062),(1822,8855473083357954695207),(1823,129207314800655),(1824,1094495670428459155),(1825,127007485730951),(1826,13356375013869389955087),(1827,1914089222441812010),(1828,1058466873409659027),(1829,2176950012070290743302),(1830,139103321694361),(1831,1085466478122492072),(1832,132503232192687),(1833,1139539912234213546),(1834,1085496716705767594),(1835,132506923163821),(1836,1085496717511073962),(1837,63145347830456800377835441619514777626),(1838,132506654941360),(1839,213858702778378),(1840,792729752825872427),(1841,1013430876128936089),(1842,1139543211708489904),(1843,64684246671374755394920582),(1844,70727916245988002899427342),(1845,8597218666330316988586),(1846,1085484072120484009),(1847,1013430876934217881),(1848,1013430876934185105),(1849,136905372541104),(1850,1139543212648267893),(1851,1139547611231649980),(1852,4722884429816101527578),(1853,13872496542763753201720),(1854,1612416773058781222),(1855,891425031574052344718489354278),(1856,132505983983792),(1857,11437526291494759424041),(1858,767614100285683728870908674075),(1859,136904298823840),(1860,842273747645841542),(1861,136904298946720),(1862,136904298463389),(1863,36572109219889106869477386),(1864,222654258888719),(1865,2029376059480614297610),(1866,139103321694241),(1867,132506990272657),(1868,123709554925713),(1869,139104060121269),(1870,109412398870107956041179215),(1871,1139544861981777981),(1872,1139543212647915689),(1873,113812742193227),(1874,1139547611097522349),(1875,76473745650166568704188588),(1876,4722884455657577725994),(1877,1010267275345448851108805279782),(1878,9150404799263593086998),(1879,136904298438801),(1880,1085495617529675945),(1881,626470808782878217314353496270),(1882,42041724006837904197098694317402849483),(1883,1117001568769474638),(1884,123709823328401),(1885,65288746582760457151651976),(1886,9298276025712023183453),(1887,10551929466763845304337),(1888,9298001285247925452954),(1889,932341891634348167),(1890,96768164479022),(1891,6494001589552519897103),(1892,3288653839),(1893,932341341543014539),(1894,108202661326189092844003375),(1895,136905372278929),(1896,1139545412074275037),(1897,27203745788116975902408719),(1898,1058448728514478119),(1899,927837189340135446),(1900,29319735037956477285384198),(1901,932341341542989959),(1903,1135039061318140001),(1904,576514084724908058),(1905,824254950418817166),(1906,15033663521),(1907,9335137985368885264541),(1908,4722803382067117948953),(1909,136905372827817),(1910,9335137998015349203089),(1911,981870491076804751),(1912,307042983687456023622700843014),(1913,981902378725490711),(1914,27506161791550352840015878),(1915,126451555590243),(1916,1085463728604979342),(1917,65289927079803932852248712),(1918,9335169526511544615112),(1919,4722929496602325114972),(1920,6383294111765278867592),(1921,846779545893945483),(1922,1139534415615697111),(1923,7637672708777528352904),(1924,119857237680263),(1925,123709487841433),(1926,8486430115493780512810),(1927,6309507128873035325576),(1928,76169041687463665823301664),(1929,837769592356388891),(1930,55617266144289887205113992),(1931,8633859946850014077069),(1932,1486246157188947978),(1933,1837537373954220111),(1934,132506654679185),(1935,132504641413265),(1937,1139514621117661341),(1938,720655664367935503),(1939,5608206563008365985806),(1940,103912171069467),(1941,1396214294466838550),(1942,1932092624492609558),(1943,7637861822024833564697),(1944,72846267097939447437983878),(1945,98967926169768),(1946,128105185681579),(1947,108203104088588605979025455),(1949,2039922),(1950,1292580927314640918),(1951,1058466322579603590),(1952,10201341985),(1953,12618036865013211848726),(1954,113812742217867),(1955,9187514500331408580808),(1956,1103514962096447634),(1957,14905478146905801613352),(1958,981886983817609243),(1959,1053955570086527073),(1960,1035927981128999055),(1962,940872213253382008009491488797),(1963,9335142502161846821044),(1964,1414199006430904349),(1965,9334998367180413165595),(1966,6494033124652764766344),(1967,4612231017210728636476),(1968,1499222),(1969,100613434908761),(1970,136903560200215),(1971,129206508986507),(1972,986399382491603083),(1973,2039894),(1974,1288072926284922897),(1975,66496823744058005491163275),(1976,123709487784081),(1977,132506252083360),(1978,14020520895449146466411),(1979,1288061931168702478),(1980,28110587807869520008265734),(1981,11142090152090762821673),(1982,2351232),(1983,70370489188366),(1984,3121280),(1985,4722848400468722704410),(1986,1058466323519627465),(1987,65287787225962336526409864),(1988,8670811988390866698375),(1989,12618554794363924963350),(1990,1013430872907645072),(1991,7637740269920173834383),(1992,10200817681),(1993,1878051077896093722),(1994,10469728283),(1995,70730241049204429214081162),(1997,34760233285631686878838810),(1998,1499256),(1999,138546586230899),(2000,4722884447410435317786),(2001,3210102802479558344718),(2002,1562779309213696025),(2005,12765664862997775466522),(2006,1139544860908789941),(2007,136901614051382),(2008,9150638968851158327395)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2563740,get4 s2563740 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2563740 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc660a087a71605 0x4c1988a590d01 0x171c3ff86b68b9b 0xdd4428849e8c0f) (w 0x21440d147e58842 0x261e03c898199fe 0x22d4073868b0fca 0x1e24198801314b2)) (q (w 0x7c0e0813095df 0x26745778c030842 0x14843f487e30e46 0x10fc22d88850012) (w 0x189c11e84911cd6 0x1adc5e382ed06b6 0x24fc30388e10396 0x1b545ee8a270bda))) (q (q (w 0xdbc1b8867716b6 0x1e2434286870d16 0x4c2e68a5901ce 0xc6c35b4a278662) (w 0x335a594ce1f15df 0x18c459481cb0ffe 0x290c5048438965f 0x105c3f2879f0f36)) (q (w 0x1406c8b2f007e 0x142421f846701a6 0xf8434388b50d16 0xdcc675860f0b8a) (w 0x1e243428ba107aa 0x39c0098a59144e 0x47a3f2c5cd0662 0x286467f86b50606)))) (q (q (q (w 0x1ad609c8a3f113a 0x24597c8a91879 0x18c43f285030d6a 0xf841b98ceb0b8a) (w 0x289c5d083d507c6 0x22d407386850d16 0xcc400985cd14b2 0x27403246b58f12)) (q (w 0x1f961f1893d1bea 0x4fc3a9874f10d1 0x22740d1811f0e3a 0x348c67f885100f2) (w 0x230445a868b083e 0xc6c18186cf0d0a 0xa743f280090d6e 0x14f429c80770c62))) (q (q (w 0x1b2430381cb0f12 0x17145978ceb0c1e 0x296435a89ad01ce 0x47e2e683310026) (w 0x140420b89fd1435 0xc6c01f87e5023e 0x1adc0e58765053a 0x18c459780770c0e)) (q (w 0x171430786c90c06 0x26b429c853d19d6 0x1a2c34385cd0d6a 0x4e19880e70026) (w 0xfe4e184e30d01 0x139419885311f19 0xd6443e40778026 0x14077873d113a))))) (q (q (q (q (w 0x221414e80a1038e 0x39e03c82850662 0x3be0ab81930a11 0x27c0e5835b0012) (w 0x1dc45e80e7052a 0x10844ef853109ca 0xed453185ed06de 0x183c20183e30786)) (q (w 0xfc19883bb0c52 0x1c8c4c040778026 0x22ec2c085db0fd2 0x1e42f688c10d0e) (w 0x108453188bd0786 0x1a2c2748789076a 0xfc3148077138e 0x271c34280130776))) (q (q (w 0x1ffc470407780ee 0x1dc62440e7938e 0xcc41da803f0832 0x261c21040778026) (w 0x1dc1b984dd0f12 0x1a2c00983d509c2 0x176c2c08f3a823f 0x22ec08f871b0fa2)) (q (w 0xf841e18687117a 0xf541b989750bda 0x47e198801300ee 0x2a940bcc179037d) (w 0x47c0c9c9c70af2 0x32bc4d684890daa 0x4c1ea837308fe 0x1b5208fc33100ee)))) (q (q (q (w 0x64e19884890326 0x2152201c2831109 0x22d467f85cd9342 0xdd40c984dd09c2) (w 0x11fc6578139023e 0x12c43c489ad06e6 0xf5419880770026 0x15e40bc8e76823f)) (q (w 0x14c426e850b1742 0x1e244e1868109ce 0x5e608f83310026 0x323423f8be508cd) (w 0x4c3c489ad145e 0x5e408f833100ee 0x64e646800882f3 0x5e44e385311581))) (q (q (w 0x22d208fc331023e 0x2c7c55281799e4e 0x4c2588789013a 0x263c2bc81a700f2) (w 0x1ad64e380770662 0x10240dc80710c5d 0x263c1b984ed0c1a 0x1c426f817880e3)) (q (w 0x2b7400984b10d6a 0x1e420c83750f12 0x263c2bc81a7083e 0x1c64e380770662) (w 0x1dc038868715b9 0x267c24d40718f12 0x22d4797885482f3 0x69c27384b10f12)))))) (q (q (q (q (q (w 0x270c0098331189a 0x2cb2038c0710d02 0x1a02204c9c3160a 0x30841b989c309ba) (w 0x1dc009833107ae 0x18742ed46b580e2 0x24c452183750b2a 0x126c03c879f0842)) (q (w 0x11242c080fb0f7a 0x10040d38aed1182 0x139c53b857910aa 0x12c41988681117e) (w 0x22dc3c488b50786 0x1c460a88bb023e 0x1ad445e80770026 0x2cac62a83ec8c3b))) (q (q (w 0x305408f87890662 0x1ad403b801300e2 0xcc435a84090c3a 0x1c408f80770f12) (w 0x18761ad81be8813 0x1f962048687138d 0xcc436a86951705 0x11240a689ba90fb)) (q (w 0x18d443e88b5113a 0x261e34688c091c3 0x184210837511c2 0x22dc003806300ba) (w 0x122424386b507da 0x4c258878906e2 0x102403883c3023e 0x270c58f8330823f)))) (q (q (q (w 0x238652281ca8d6b 0x18a42e086b50522 0x2a9460a84010c5e 0x1e2419889c309da) (w 0x102403880770026 0x1024343811f0fca 0x5044c988b68027 0x2302038c3310272)) (q (w 0x1e445b8aed0f7a 0x106421083d50802 0x1c445a89a106ea 0x134c53b886d10aa) (w 0x69c2b984b10662 0x4c2bc81bd0376 0x13b405689c080ef 0xdb41b8860d0c5e))) (q (q (w 0x102652a8c1e823f 0xed435ac0ad0841 0x22123c4c3731cba 0x1d41e18763080e) (w 0x101e2f68ac70a0a 0x101c58383750b99 0xd4c45a889d1eb6 0x122423f86d5068e)) (q (w 0x183c0e5878906de 0x29d461088bd0812 0x270c78e8043023e 0x12c41988e4300ee) (w 0x6f40dd81a70ae6 0x10a03bc0130af2 0xd7c0b18407038e 0x4c0de81bb113a))))) (q (q (q (q (w 0xd1c45e89750c1e 0x32bc09c84890daa 0x24045f68b2b07da 0xdc461080770af2) (w 0xcc42b9847f06de 0xa6c2de411f9386 0x240e58099005e 0xfb408f8a3f06a6)) (q (w 0x2cac61086d50c1e 0xdc4244847f12ea 0x2fb400981bb06de 0x15cc4e183311202) (w 0x277a017c0770af2 0xbc27683b50d6a 0x15cc19889c31202 0x1dc0098579037a))) (q (q (w 0x22dc57689d0805f 0xcc45f68adf0802 0x2a1c38e899d0936 0x6ec4368071034e) (w 0x3ec27184dd06e6 0x22d400981bd10aa 0x1dc01784b109a6 0x9f2017c5730af2)) (q (w 0x10c00d809b052e 0x4e43b18407110a 0x126a021c5ed0a12 0x1c6258843f1eca) (w 0x267403880431d69 0x8f41e185db0fc6 0x138426688b517da 0x2f1c44e860d0bda)))) (q (q (q (w 0x23042c0835b068e 0x22ec30188bd0d0a 0x72c70f86d50d0e 0x3b3c19889070c1e) (w 0xbc4e380130d02 0x16f400e84208087 0x2cac22d80090132 0xdcc56e88010922)) (q (w 0x1adc2e286270d12 0xd6c17686870086 0x72c70f86d501ce 0x3b3c483860f0c1a) (w 0x4c01789c70d02 0x2fd43a8402f8662 0x1b2414b86b7110a 0x1a1c31889650d9e))) (q (q (w 0x14d42e28ceb1ac2 0x271c0098331135a 0x1ada021c6810c36 0x1b3c3138bd70ea2) (w 0xa5c442861b0c06 0xa640e58e1f0d0e 0x3b3c19880431002 0x1c64e386810026)) (q (w 0x16341f682371445 0x2b743428b2b07fe 0x1a1c0388ceb1aba 0x200414c82970396) (w 0x3b3c01783310086 0x1a244e380130d02 0xcec44e4043938e 0x26458c80090e7a))))))) (q (q (q (q (q (q (w 0x3d141e1850100f2 0xed462484190842 0x180c3678373117a 0xa1419885ed0c1a) (w 0x3b3c2438d610396 0x3a0414b8885138e 0x1a04009802f0086 0x1c4357862880e3)) (q (w 0x10e4e386810086 0x1c63178b7f0d69 0x2c1c1c585991139 0x15ec03886030a86) (w 0x14c4009898f1892 0x1de198802f0086 0x1a2c4288cc1116d 0x143c45a80771e76))) (q (q (w 0xf0c1c583751596 0xedc31880ad083e 0x1c42a18603160e 0x263c2988c490af6) (w 0xcc4009802f0086 0x19a4056841f1876 0x1b3c58383b70c62 0x31242bd80710c06)) (q (w 0x150c2988013131e 0xcc401780430a8e 0x13dc66c8f3a80e3 0x22d4543871b1372) (w 0x215445b89c30a1e 0x1c434489c280ef 0x2b2c0d3814100ee 0x21b445b803f189a)))) (q (q (q (w 0x151c03889c306e6 0x10c298853f0a86 0x4e0098331005e 0x2fb2017c3b7160d) (w 0x2c1c2668ce9180e 0x1c600988b28087 0x2d1c5d385ed0f41 0x210a056c58106fa)) (q (w 0x11c42b487730856 0x19b4194855909f6 0xa443bd81cb059e 0x180444287ed052e) (w 0x28246e28219043a 0x1f4c3e687ad0fa2 0x1a6c19886b90b2a 0xf24340861b138e))) (q (q (w 0x3e6a073c58100e2 0x3bc208fc44f0566 0x156211bc2210432 0x1eb411ec32f1d3e) (w 0x37143f487e70e0a 0xf2435c811f046e 0x27ac23c863e84fb 0x371422287e30fee)) (q (w 0x53c3768237136a 0xde41c0827d02a2 0x186c19886b901ce 0x39e2c080710d02) (w 0x13c45fe84790ff9 0x9f62ed87e313d6 0x5460a882210479 0x13d208fc14f023d))))) (q (q (q (q (w 0x1de422284fb04fa 0x54408f86fb101a 0x165c2ca801706f2 0x1f9c38287cf0f5a) (w 0x39c2ed87e90fc6 0x18a42d586b30b8e 0x13341f8860d0c5e 0x1ae42c080ad116a)) (q (w 0x1a6c34084b10662 0x3cec03883c9138e 0x315a056c9c7116e 0x351a073c9ad18aa) (w 0x1d143e789571d9a 0x221429087e90fc6 0x1c4340829b052a 0x22ec46085810642))) (q (q (w 0x1c9a08fc285117a 0x17740fc87d90432 0x290c2ca859b15ea 0x214424e879f1262) (w 0x1a2c08f81cb059e 0x1604340861b0d36 0xdf427488bd1182 0x135c45a80711176)) (q (w 0x183c25883a7138e 0x39c4ef8ceb0bda 0xcc445e80ad0d0a 0x22ec34089c70026) (w 0x2b43578964815b 0x2b634089c70662 0x47e77586b31379 0x271c198860312ca)))) (q (q (q (w 0x47c314414f8d02 0x3cea08fc681138e 0x271c25888b7168e 0x19b20a8c8b500e2) (w 0x84c3b8833d0546 0x282457a85dd0fb2 0x1e7c3cd89311486 0x1ae41678851093a)) (q (w 0x1a0430d869b0962 0xe9c03888b506fa 0x23042c083310d16 0x8f645e89c70d0a) (w 0x18e11d80631141 0x8f40e589e9052a 0x1a2c3428bb50d9e 0x138430785ed0026))) (q (q (w 0xcc4340860d099a 0x2ed211dc36f138e 0x277a11ec66f0d92 0x13340a880e70476) (w 0x22f408f85ed0c1a 0x22ec056889d029e 0x1a044e380130662 0x271a056c9c70d0e)) (q (w 0xa640e540e78d0a 0x195c5168c92823f 0x222466d82f6829f 0x361424e87a30eb2) (w 0x1a3434888bb06fa 0x1224258814f0546 0x308403884df08fe 0x132c45a833106e2)))))) (q (q (q (q (q (w 0xe7a0a8c0ad09ba 0x80443e85a9000a 0x22ec10985c10c62 0xd4c5a385df0396) (w 0x2dd436a85ed0c1e 0x13ec09c814d113a 0x1e7c3cd8a431372 0xf24244836f0962)) (q (w 0x11242c788bd00e2 0x132c45a81511182 0x11fc6108a97116e 0xcc4009848706e2) (w 0x361211dc0ad09ba 0x22ec26f8c3f0d2a 0x22d4038823b174e 0x54446084b10996))) (q (q (w 0x11fc6108a97116e 0x2b41988013090e 0x91c197415186e2 0x14c45da423b849a) (w 0x2dd428784f484fb 0x11243cd85ed1372 0x22dc1e48ba7168e 0x29d445d88b504fa)) (q (w 0x22cc05684b10662 0x2ec2194c8bd0026 0xbe4444433b8a86 0x361461f87a30eb2) (w 0x22dc34a81cd19b6 0xed445a827d0b52 0x29d4552858f0776 0xcec610832906e6)))) (q (q (q (w 0x54425880130662 0x29dc13ec0ad1182 0x150c62a4329815a 0x2b413e83310652) (w 0xcc42c8866a84fb 0x9f431a8f3b02a2 0x17044c243298776 0x1b5c52283291176)) (q (w 0x26aa194c6290662 0x1a3445d435f86fa 0x22cc258835f073f 0x29d445a88890026) (w 0x277a1afc0ad04fa 0x1a441af4407850a 0x18345528855110a 0x2b413e83310652))) (q (q (w 0x4c4428d0b080e 0xca4306815106e6 0x187436a435f8662 0x277c14a81cb0ce6) (w 0xdcc1dd835f1b26 0xca4307860d154a 0x15e413e833102a2 0x1a3413e4151815a)) (q (w 0x1e8c5cb87b68653 0x336c6c2849d188a 0x22d445b86911112 0x162c45d837d1da2) (w 0x22f445a83c90652 0x13945ca83bb116e 0x143c4c785311e0a 0x18d479d88b302a2))))) (q (q (q (q (w 0x12c4009833104fa 0x1a144e14151815a 0x1a1c4e1427d82a2 0x31c111432982a2) (w 0x178454e8247001e 0x2d1c2cd80470aae 0x23fc684858106fa 0x1e7c52189310f16)) (q (w 0x1e6c4dc84fb1412 0xd7e1e484490936 0xd7c3118b471175 0x98c25880130652) (w 0x134c45a827d1182 0x3ec0a880ad1386 0x139c42a84d3116a 0x9f60a880ad1386))) (q (q (w 0x27121afc15114e1 0x21b40d48d0b0282 0x139c009835f162e 0xf2401f84dd06e6) (w 0x22ec1be827d110a 0x270c26988b50652 0x67a13ec151015a 0x10fc09c849b133e)) (q (w 0xca62008be10a16 0x22dc46886ab0da1 0x13741b9854304fa 0x270c2698331007e) (w 0xca21afc151015a 0x2bb462681a701f6 0x12c413e88b706be 0x139c42a84d3116a)))) (q (q (q (w 0x270c26e83730a86 0xcc40568151007e 0x2d3c4e6886c84fb 0x30fc3d18723163a) (w 0x2e8c45b80fb1e52 0x182457686d71182 0x150c038827d117a 0x137445a885506e6)) (q (w 0x270c01f84d309ce 0x1ae425880ad02a2 0x6ec2bb403f8662 0x6a403b40ad8a8e) (w 0x50424984ef1596 0xfc34080ad10da 0x1a0401f85730662 0x35cc4e18f6b14e2))) (q (q (w 0x1a0419886b90dd6 0x3b442b94077807e 0x180c54b41518d52 0x3a6c35b427d8c1a) (w 0xca601f83311c3e 0x176c3f387ad17b1 0x13ea1afc3c90b02 0x3aca1ddc595164e)) (q (w 0x5047d244078a62 0x258c43688bd154e 0x1ae42878547080e 0x1dc4e385630026) (w 0x271c34785730662 0x10264448855007e 0x258c3478bb71cd1 0x1ae42878531131e)))))))) (q (q (q (q (q (q (q (w 0x15ec0d385630026 0xcc401f8077138e 0x6e441e80810ae6 0x271c01f857b037a) (w 0x11e434b840888f3 0x21540dc886c8813 0x271c0d18ca901f6 0x2d8445d4479834e)) (q (w 0x332c2c485ab0afe 0x4c301840712ca 0x11e438e87cf0a86 0x22d42b98531116e) (w 0x1dc4e3857b0812 0x22dc7348331007e 0x15cc28785310a8e 0xfc4e3857b034e))) (q (q (w 0x15468744798662 0x382c05a889d00ea 0xefc36788bd116e 0x143c298898f01f6) (w 0x2154318862f1852 0x2b40de82970ae6 0x23c0408885107a 0x102445a847900f2)) (q (w 0xcc44e3857b034e 0x224a02ac077007e 0x20dc1af86871606 0x33ac6c985ed0d16) (w 0x151c01f898f0b8a 0x13d43d787230662 0x1dc02a8f3b0892 0x1d60d3850f0792)))) (q (q (q (w 0x263c056c5c51b25 0x221403a8841016b 0x15403b808f0102 0x183c67540758662) (w 0xfc03a857286bf 0x2d4203884680eb 0x15cc0478081110a 0xfc009833100ea)) (q (w 0x1dc02a8f3b0c6a 0x230203ac03f0af6 0x16ac45e86851be2 0x2a843188c291176) (w 0x22dc02a83310a1e 0xeea05ac077052e 0x53446084490b02 0xf245e3889d01ce))) (q (q (w 0x183c45e837d0396 0x30a445d85ab0b8e 0xcc455086310c5e 0xa5c05a805500ee) (w 0x23c0408885107a 0x1d603b8075116e 0x1d445a868900a9 0x72c5e38a4c80eb)) (q (w 0x18c461485c71942 0x1a2c3438a470502 0x20441e829700f2 0xcc402a808f110a) (w 0x39cc4d640b580ee 0x221441e8297016a 0xcc403a808f0102 0x8e203ac05500ee))))) (q (q (q (q (w 0x1b3c344875100c6 0x72c70f83290d6e 0xa6414d88850d0e 0x1a144b2861b052e) (w 0x14d41b985c50c62 0x1dc02a85310a72 0x2dfa031c331007e 0x1adc1e08689047a)) (q (w 0x4c14e89f30416 0xdcc2e2863112ca 0x1dc02a85390a6a 0xd7c0318331007e) (w 0x15429c853506e6 0x317205ac33100ee 0x22a438d82830fa2 0x1a242c083a51302))) (q (q (w 0x1a2c34387651176 0x33ac0e585ed1652 0x18c05a82950522 0x4c4b288bd0c62) (w 0x171434288c100ea 0x1dc29c853506e6 0xcc42988055007e 0x18e34580548027)) (q (w 0x1e2c24f8b5d0829 0x42438e871f133a 0x18c44440b5981e 0x1a1c45d837d016a) (w 0x18e009807500aa 0x3daa05ac3c30829 0x22e2031c05500c6 0x9473340e79e82)))) (q (q (q (w 0x1a241088137026a 0x1a2c14d831d006e 0x387c6b242398b8e 0x39c11c823d8396) (w 0x69c67f8ee51bb2 0x15403b803f00c6 0x4c2b980130662 0x303c4444013807e)) (q (w 0x154345807500c7 0x22dc1e488bc8653 0x1c7c3c5841512ca 0x1d4198837d0652) (w 0x15403b85c70026 0x15434388b51176 0x39a194c0550d12 0xfc67f8ee50472))) (q (q (w 0xca40d3805500ee 0xfc19481a70af6 0x69c01f857a8473 0x2ca408f86308653) (w 0xfc1988b710b8a 0x33fc11c805500ee 0xfe19480e71dca 0x3b9401f8dd90479)) (q (w 0x8e403b83310652 0x11241be8f3c807f 0x222445a8c0f0212 0x1a14460868b0d12) (w 0x4c45b803f00ea 0x1c402a86871176 0xfe03f81a08027 0x388c45389a9110d)))))) (q (q (q (q (q (w 0x1c622484f680ab 0x228a03ac07913b9 0x21ca03bc8ad1982 0x6a403b8e071306) (w 0x10841ba8c0310a2 0x357445a88fd04ee 0x288c24782130396 0xd1c1b083ed06e6)) (q (w 0x2cac1ff850f16e2 0x2b7436886d30786 0x171c35486b10c4e 0x28ac34586850b8a) (w 0x22da08fc6891002 0xa7408681a7129a 0xfb420b80570506 0x4c4ee410d8026))) (q (q (w 0x3d042bd88b88473 0x1da194c1a7047b 0x1e420f83c3021a 0x1a1442883290472) (w 0x71c64e83750c1e 0x22d4345831b160e 0x18a4306824f1a56 0x143c344880112ca)) (q (w 0x47c35b82e70daa 0x3df441d40778cf2 0xb2c7678345110a 0x1c0e5893d190e) (w 0x1a2c20f83ed0006 0x112424f410d8d0a 0xca403a810c8663 0x183c345801310a2)))) (q (q (q (w 0x18343448801049e 0x1dc08f89650c52 0x27a402a40758d0e 0x181c14a86cb110a) (w 0x1e441789970396 0x183c34282850d16 0x18343448801049e 0x4244418054874b)) (q (w 0x69c417810d132e 0xd144428135116a 0xb2c76787ff0416 0x72c49e8c870242) (w 0x107c1f68003000e 0xa143458013074a 0x1834127860f0d0a 0x1dc03a86891002))) (q (q (w 0x1a1c08f89650c52 0x1de6758b5a80eb 0x20ac4f587d10871 0x2f1c1ad8163105a) (w 0x1b5430180130396 0x43630786770c0e 0xbb4004845b0921 0x1b54303810d0396)) (q (w 0xdcc4d683e30cee 0x1dc307868515ba 0x72a086c68915be 0x183c365811f8c0e) (w 0x1f4443c8ab6849f 0x20ac428885913d6 0x27a40e080cd105a 0x33fc5fa888501de))))) (q (q (q (q (w 0x3b3c14a820b00e6 0x1b5435680090396 0x1a14009893f049e 0x180c3448adf14b2) (w 0x18c4142860f0d16 0x1cc364811e80e7 0x237c07040738c1e 0x1e411c40ef89fa)) (q (w 0x2902077c0ef083e 0x3bc0048467127a 0x1b54428811d0652 0xb7c17482e70636) (w 0x2cbc03986790d6e 0x180c086836f0b8a 0x1a2403a8adf00ee 0x1ce34386850d16))) (q (q (w 0x1b5a03ac2911a21 0x183c5118e3104a2 0x3be4f5882c80ef 0x1cc459410d8c82) (w 0x47e1bd8594823b 0x126a127c36d14ad 0x252a128c4bf01f6 0xe9624f831b9592)) (q (w 0x1b0a1ddcac9093d 0x4c4a544079f02 0x105221ccac90813 0x11e63c681a5092e) (w 0x3bd2244ccd11055 0x146c28c84fb0ab6 0x2a241bf83771372 0x11241e488051056)))) (q (q (q (w 0x123e04781a486ef 0x13ec0d28413093d 0x25c01680b88827 0x12b6256882e8923) (w 0xce019811312ed 0x1022265c5150add 0x135e0cf84cd8e06 0x38a444244df81e6)) (q (w 0x13c610480ba89db 0x13f61a3850f031d 0x252a290c0270781 0x4c49645578f7e) (w 0x15de521882e8ad3 0x101e2f786e3080d 0x162613f8f5104f5 0x16663a287591501))) (q (q (w 0xb2a2dec38d14c5 0x139456545c181be 0x181e75c898f0b9b 0x13ea304c0131251) (w 0x7b476d461d8c7a 0x19a60e48ea68c47 0x19ae1a98aab0da5 0x1772337c2311445)) (q (w 0x108a33bc5810aee 0x6e46bf45a78b4e 0x1a0618488268cf3 0x7be2d481ef0841) (w 0x1aa66148e191445 0x682256c3c90959 0x274c52846ad9efa 0x1ace1e484fa8d63))))))) (q (q (q (q (q (q (w 0x223c44588950892 0x1d3c34e8ccc8d6b 0x1ebc3ac810915d6 0x11243d489eb133a) (w 0xbe1b6802e8d97 0x1bae34984a31225 0x1c7e56e83ff1659 0x22aa1ffc3ff0831)) (q (w 0x1c9e13882731b0e 0x280a39ecae51175 0xcbc024800d0432 0x252c3818ab70342) (w 0x1de2197c82b0ec2 0x16a23a8c4b3096e 0x252a3b1c68d0b1e 0x208a3b2c37d1e5a))) (q (q (w 0xed460a47718cb6 0x107c21085790af6 0x1176268845c8ef7 0xd12268c5811791) (w 0x245c33f478985fe 0x1ea6009882a8f43 0x15e404d8a790af5 0x15de2bb85e08f5f)) (q (w 0x1ede59c8ef30939 0x36da3dec0130f8d 0x2a2a3e6c57b09ca 0x230c46088210dba) (w 0x1b7600986df118a 0x22dc46087211169 0x252c4dc8ac90dba 0x1b7628780131056)))) (q (q (q (w 0x6943e9c1091111 0x1c8c43681410d22 0x22dc45a80130dbe 0xa144c686dd09aa) (w 0x13542588c991c02 0x1e475c857b09ce 0x1f3420f87af110a 0x1ebe5c78c588dbb)) (q (w 0x192419f86830a11 0x2a6a341c6850c96 0x1b7a342c25d0d9e 0x4c41747cd95b6) (w 0x17862f08a430fb3 0x19023f1c2911109 0x4c52947e58cb6 0x1fa61578ace8fcf))) (q (q (w 0x328a1cac3950b51 0x31a40a747f7852a 0x1ff60af84610d06 0x114a3ffcc210239) (w 0x200624e849f08de 0x17aa3a1c6050e85 0x2532402c3e50466 0xd4099480d81f2)) (q (w 0x208e0db8d5a806b 0x4ca41bcea11851 0x1a2423380d901a6 0xdb401e84e1063a) (w 0x8044a240d386de 0x3bba100c23104fe 0xef4537484181b6 0x4c242cc12d0262))))) (q (q (q (q (w 0x62a055c1330156 0x23c20a487382aa 0x21f603f894e90f3 0x220e0848f3d181d) (w 0xae425d8e4f04f5 0x4362c0810c9153 0x231a321c6430935 0x234c46788cd1422)) (q (w 0x275c47948ab9192 0x24b46cb849a915b 0x2fa2463c82d133a 0xdf419848d38866) (w 0x237e7c588b48663 0x102247ecf29116d 0x384c46449019e5a 0x245e1ef85e8920f))) (q (q (w 0x3b9467f81591edd 0x3df47bb493f834e 0x25567be8954929f 0x18c24bbc0fd0939) (w 0x30f457849818b42 0x230c53f88549307 0x2616009871d102a 0x22d44608a11116d)) (q (w 0x23024cfc8bd1176 0x4c45e88bb021a 0x268629c8c00821b 0x37ea2e3c5c71abd) (w 0xa546fc49ab866e 0x26f60e48bc49377 0x24924e1c53114f5 0x26f430a49258972)))) (q (q (q (w 0xe6437f46159ada 0x12e42b746ff813e 0x273666e8ee4938f 0x20f24e8c3591721) (w 0x39a4e9c86d0356 0x1b9468049d78246 0x14e629c8bb093e7 0x132a0f3c29b03cd)) (q (w 0x1ba404844cb8dca 0x234620288d08123 0x1b72513c0071f2d 0x2acc1ed46dd837a) (w 0x28be1b68dd287b7 0x1ff20b4c01302d1 0x1a2437547fd8d1e 0x184e30a86128dd7))) (q (q (w 0x218a0d8c1b11dd1 0x1b8c77f46158dce 0x1b963728ac28dc7 0xea373c6e11bed) (w 0x124c3db403b86de 0x1cb60db872c8f6f 0x2e2a431c0131d59 0x1a6c0484a41836e)) (q (w 0x182e009860a8123 0x1ff2370c6e10ee1 0x134c22e47718592 0x1ff60098ed688bb) (w 0x2f3a522c0131e19 0x1ba455d4a478462 0x293612e86168dd3 0x220a32bc6830cad)))))) (q (q (q (q (q (w 0x38a2341c37d0102 0x4247a14a53813e 0x29fe1a58cba94df 0xa3639487470519) (w 0x24b205ac37d0169 0x287c10047479b3a 0x2a8617281ca9503 0x295a540ca811929)) (q (w 0x3cd43144aa78c32 0x181667686050c5e 0x2e6a12dc25b031d 0x5343594ab386b2) (w 0x2aee3078b728d67 0x5aa560c2290b11 0xa443084ac380b2 0x1400380a28c23))) (q (q (w 0x238e47188f0958f 0x3142565c2d115a9 0x18146654ad5829a 0x2b6e08888768c0b) (w 0x2272576c9231df5 0x22dc459883d0ac2 0x145446b45618026 0x155e0098556960b)) (q (w 0x359258cc11101c1 0x2c144644b1d8ce6 0x2c7e1be8498960b 0x27c2593cf8f0505) (w 0x337c2864b29813e 0x8c0c94b2b8a16 0x298c1f08d9b1aaa 0x143c28a8c89116e)))) (q (q (q (w 0xedc53941938d72 0x9dc5e084210ffe 0x30a4301883717aa 0x2cb62058a2312ca) (w 0x2cbe224883309e9 0x12f41d889a30931 0x15d44b0886c9347 0x2d0645c850f0a3a)) (q (w 0x127c25a80c31749 0x252c2448ac91672 0x4c224865b1346 0x12fc7378854968f) (w 0x21b428788b90962 0x160c5a14b538a3a 0x2d4c24c88310f36 0xfe428c87770f92))) (q (q (w 0x112432d89a3165e 0x12623cdcb470026 0x2a244a58b531592 0x1e6e22480130f36) (w 0xfcc1fd898b09e9 0x12d45a986e3087a 0x196c4d1831b1672 0x262e3cd80130892)) (q (w 0xfcc3c0804f1519 0x268c25a8b53165e 0x1e6c00984490cb6 0xc6c24c479b9316) (w 0x4c224879b1317 0x1e6c25c898a8f37 0x2dea3cdc4490026 0x7fc12682d707f6))))) (q (q (q (q (w 0x1a843528d910d82 0x145432d8811103e 0x13c2068ab09317 0x285c061801507e6) (w 0x20a424d84f509ee 0x1454224879912fa 0x38e4350440d8972 0x1034408881f1316)) (q (w 0x103625c85150cb6 0x145420685d51055 0x306a206c4490cb6 0x204c20c86a10b56) (w 0x4c54485d51166 0x13de2e9865b0d72 0x1f6c494881116d9 0x146421e877706fa))) (q (q (w 0x196c45f84f707f2 0x10341d483750892 0x70a27bc0130f36 0x1d2c17985b714fe) (w 0x207c3bb849b0d42 0x146416b8ac91022 0x24a42448a8b07f2 0x13dc37184071296)) (q (w 0xea4224865b0026 0xfc458342f38f36 0x2a2437188b3087a 0x174c17984b516a6) (w 0xdd422484ef0cb6 0x4c3cd840d0752 0xc9406382b485e7 0x12247d0874b05ae)))) (q (q (q (w 0x1fcc3bc86a30dfa 0x2de42fc861f0bf6 0x204440f86c10d8a 0x196c25a8b531252) (w 0x1e6c20683a90892 0x2de2206c2f30026 0x207c35086c10c3e 0xea432d89291022)) (q (w 0x187c1268b7a89ef 0x1b0436282d903fe 0x207c23e86a10d4a 0x24a41b4865b1022) (w 0x160a16cc44909ee 0x20443508bc90b26 0x14643bb87c91252 0xbcc20682d907f2))) (q (q (w 0x4c224879b0752 0x1e43a042d98cb6 0x17ac20f88850426 0x375a179c3d71a9a) (w 0xc2e26184c90616 0x6e45a08f9509f1 0xc2c2f288550786 0x17bc2fc85fb117a)) (q (w 0x2a621ebc5630bda 0x37941eb86e10a32 0x16442c6865b126e 0x207c40887f5116e) (w 0x18d441589b91252 0x230c2d6857b0026 0x1e458884f887af 0x26e445b82bb0282))))))))) (q (q (q (q (q (q (q (q (w 0x151c43680131056 0xf5c46285730a1e 0x3da21ebc57b034e 0x19dc45d440d87c6) (w 0x11f600988c10d26 0x1fa2261cbab14e5 0x13de44e84c98026 0x314a28cc1091125)) (q (w 0x15b424e4487890e 0x2bac6a185188b27 0x15ba2dbc49b0932 0xff44b445d59e36) (w 0x3ae42e68c148c3f 0x21ca33bc91f0af6 0x2c5c43f479b81ca 0x207c4dc8e5a8f93))) (q (q (w 0x534494882b15aa 0x69c4b881a88fe7 0x20a634988b49027 0x21ce417878b0829) (w 0x4ba4b4c37d1bc5 0xcf2174c13505d2 0x3d32420c3411082 0x20cc35849a39c0e)) (q (w 0x1c0c23c46b18026 0x222c580883888f3 0x2adc4a581090e06 0x2a6610e8c509067) (w 0x18aa56acf13111d 0x290c2ed462b852a 0x22dc45e83c9105e 0x1e2c4174b178026)))) (q (q (q (w 0x2d060848898965f 0x1ea420484791f25 0x28d223cc08f0792 0x28d65ee81c90d16) (w 0x3d5a27fc68b09fd 0x267a5a1c3570392 0xa8c34b87a91412 0x13fc5a18253067a)) (q (w 0x94e1ab8a350a62 0x23ac46c896911d1 0x1a5412944ff91de 0x17442bd42538d22) (w 0x23665de8a748ba3 0x1d0251ac2eb1f59 0x386a044c21b0112 0x1a1c57841038206))) (q (q (w 0x176a26ec4dd09c6 0x165a271c3f307f6 0x1d0a578c1ff03ee 0x39cc1b9474386e2) (w 0x2d1e03f894e9687 0x2d1c43a4b539b66 0x23dc05381b316a6 0x19c62a4867091ef)) (q (w 0x251a5a3cd451129 0x11742b94b53843a 0x2fbc7c2837288bb 0x1e476a889c96b7) (w 0x155448e82f916bb 0x4c36f87230eb2 0x3e42b189d719b6 0x54a5b0c8551112))))) (q (q (q (q (w 0xbe43a7800f008e 0x1d642aa819f017e 0x1a9440c87230e22 0x2594462865b13e6) (w 0x158c4eb84c70026 0x1d3c5ae40bf81f2 0x1c8c3ac855505f2 0x32345fd415381f2)) (q (w 0x10ec1f08d9b107a 0x16ac05f88bf1a72 0x20642b786a70a1e 0x2d8445b81530f86) (w 0x222446184c70026 0x21542b189d719b6 0x54e00986de817f 0x3c04283b308f5))) (q (q (w 0x67c094812705f2 0x1c8c38887590aaa 0x4c2b783f902a6 0x3e42b189d7098e) (w 0x215405f88850aae 0x2fe66d88891186 0xa72093c78d0829 0x3b32094cc29106e)) (q (w 0x1d0441685d90f9e 0xa761be8b2f082a 0xece0098d2510e5 0x10542158d490749) (w 0x1cec11243a5965e 0x52c638814d0857 0x1d044d48f7f0482 0x28e223dc0131472)))) (q (q (q (w 0x174c005847b0212 0x22ec44288b500f2 0xe9223dc8b70d1a 0x289434888890212) (w 0x25c04f883d1166 0x4c03c88b508f6 0x1a3c45b868d0016 0xe940118a62874b)) (q (w 0x1e426681a088f7 0x155e4418a388aab 0x1ee40d184950add 0x10543c787870e46) (w 0x143428483c30a1e 0x155409c8557087e 0x22cc45a801300f2 0x1a341d2868f144a))) (q (q (w 0xf0c1d945d988f6 0x1a3c03c850d0d4b 0x4c18d8b1e8e23 0x4e42af8a388f0f) (w 0x22ec3c3843f0e22 0x316a3c3c68f116a 0xf044da85ab0e5e 0x14141f983af102e)) (q (w 0x1c744e287cf0786 0x11bc38881a30272 0x18d403c843f092a 0x22ec45a80190ba6) (w 0x17643c384b11172 0x11ec459868f144a 0x155c011868d074a 0x22d403c847b144a)))))) (q (q (q (q (q (w 0x3c223dc68d0d1e 0x14cc40b81a909ca 0x15e42ecc1a70a5a 0x15b458f4711834e) (w 0xecc1e18505087e 0x22cc45c88bb116a 0x1a3c3888cff0132 0x7c00c868d074a)) (q (w 0xc6c23d8079000a 0x3ebc461431b8026 0x12c425c8109026a 0x72a3c3cb1f093e) (w 0x216401982990626 0x6040bf8d391a0a 0x69c1d983c30a1a 0x5fe29d88b31172))) (q (q (w 0x5fc44481090b25 0xc6c21c8787087e 0x39c04c88b3144a 0x1c4445c8cff1dca) (w 0x1a3c45a847b034e 0x6434688bb074a 0x5fe03c8005003e 0x31a20c0c059061d)) (q (w 0x1e41d9430f92b2 0x14341e18a5b1166 0x1d4218dc17f0302 0x2c7c212856d161e) (w 0x1b7c4a587231592 0x11400980791166 0x10d416e43a59172 0x244494892d103e)))) (q (q (q (w 0x298c1ba88831112 0x20f467f85e90bda 0x22e446283a5012a 0x143c299853d074e) (w 0x16c02e8d55180a 0xc6c21f84610012 0x4c31a80790302 0x6062c8849302fe)) (q (w 0x274c53183750aad 0x10fc0c08079012a 0x271216ec05d0a1a 0x205a18dc13f1e32) (w 0x3b942ec83a58072 0x1bec3c2831b13a6 0x3ec080810710aa 0x13bc09f8fa301e6))) (q (q (w 0x173440b431b90da 0x274c77281a9086b 0x22743b788891106 0xb744598a250636) (w 0x174286850b087e 0x1e4003804500b6 0x6042c884930ba6 0x143435288b2808b)) (q (w 0x114004846114b6 0x1644249817f00f2 0xb76009894e808b 0xe94097431b913a) (w 0x6a45358aa50aea 0x28c18d81a71dca 0x205a18dc86d00f2 0x298c5358aa5198e))))) (q (q (q (q (w 0x24ac0d38ee50352 0x35444e831b129e 0x24230815f019e 0x604436804500b2) (w 0xe7c0bf801300f2 0x5fe34788b4808b 0xf241d94045808a 0x332a0c0c8b7117a)) (q (w 0x29f218dc60316d6 0x166c14e83c30afe 0x1a3c69388b50766 0x164441789311166) (w 0x4c3a0821303ae 0xecc573860a853b 0x16442c6849306fa 0x16ac2d68a5c873f))) (q (q (w 0x11ee07c8854874b 0x21fc0d381bd0ffa 0x98c69c825f1172 0x12c42b28dc68aaf) (w 0x1b8432d850f0d42 0x17b42ab8a23118a 0x3cdc45e85e719da 0x22d434488c3074a)) (q (w 0xa14460858d073e 0x1d044d4829d0426 0x204441789311166 0x75c2c880131252) (w 0x64c49d88b8853b 0x230c46086e10a1e 0x22f20c9c6890d1e 0x2ac502892305e6)))) (q (q (q (w 0x4141818cdb060a 0x28474182fb05ea 0x2f41518cb901a2 0x2e4c1a28005000e) (w 0x1b7c3a087590426 0x1a244618a930026 0x22ec0eb82630d1e 0x1e434b88890d26)) (q (w 0x3a0c74782fa873f 0x1d64120821b19aa 0xabc36f87411352 0x75c4608013113a) (w 0xe941cf829c874b 0x22ec34b888900f2 0x1a3c34488c30d26 0x1a4c14e88ba873f))) (q (q (w 0x155e03c86971112 0x574004809913a5 0x33fa2b2c05902be 0x164e04c8f090cf2) (w 0x2afc2eccf0b1171 0x21540d385650b26 0x3dfc38180f90342 0xe7c09c85571296)) (q (w 0x1a3c0098079074a 0x1a5c44486891186 0x21521cfc6931176 0x3e40d38abf0bb2) (w 0x22241d28f7f0342 0x4c4a587030d2e 0x22ec34488c30d1e 0x336a2abc1390d26))))))) (q (q (q (q (q (q (w 0x2afc17c88b91e16 0x222434481a70336 0x1ba451445658d2e 0x3e442a8f711172) (w 0x22240eb8565156e 0x22dc36f87590d2e 0x230400986931176 0x4e434488c30d1e)) (q (w 0x15962ab807f107a 0xbec18280ff1c2d 0x335473c82671d06 0x159444e84f7055e) (w 0x75c09c85570116 0x1d643a286971112 0x4c34988bb0dbe 0x1a24461868f1182))) (q (q (w 0xc141218e9289ef 0x39e43f48e8305f6 0x1d64157814d19aa 0x278c4b745578dbe) (w 0x84c502834107a2 0x1aa40c988c487a3 0x92c45f847d117a 0x70c1e8888d050e)) (q (w 0x75c5498307060a 0x1eb420586971112 0x22dc36f87451296 0x1a3c00986931176) (w 0x1e1444e86891186 0x3d7c4b743d18df6 0xbd4151833f068e 0x3b84374886d07a2)))) (q (q (q (w 0x21547488f711172 0x1d6407c819d01fe 0x1fc41e808b0dbe 0x22dc0428557113a) (w 0x230434988bb03ae 0x230c34b88890d1e 0x25ba1e8c0130d12 0x11f443688bd0326)) (q (w 0xa1c12586e9117e 0x3a447b881c31172 0xac466d8267067e 0x74c2cc82a3054e) (w 0x22741e882fb05f2 0x1fc042883d0aae 0x1d6434b888903ae 0x1a4c45d88b70dbe))) (q (q (w 0x230c34788c10026 0x248c57441938d12 0x22f463882f30342 0x336c1828a050386) (w 0xbec17a81050606 0xa8c65c80d11d06 0x2e4c1a28007017a 0x1d044d482130482)) (q (w 0x2a4c27b8193074a 0x1c0c34b888903ae 0x22dc36f87591296 0x1a3c00986931176) (w 0xe7c4f886891186 0x64e2d68f36817b 0x230400989511265 0x1a4c45d81d70d1e))))) (q (q (q (q (w 0x22f2179c6971112 0xe7c05e82f31b36 0x2f4685829c817b 0x1a5c44486931176) (w 0x20f433c8f90817b 0xbce4e98cff053b 0x221cfc4e50ae9 0x290c50643a59286)) (q (w 0x4c2c0882f1262 0x21b40768f8687a3 0x12c407d814110aa 0x1eb459c849f09f6) (w 0x22dc224894b1592 0x25046cd837308fb 0x2b4c1e183d1117a 0x22ec46088b50026))) (q (q (w 0xf0c23e43d18132 0x2640098ad31b36 0x22d44a083731182 0xe3c00e80270132) (w 0x2b947ce447d86ea 0x22f42c0882f1262 0x22ec1e888bf08fa 0xe6c1c7801d004e)) (q (w 0x2400983a506ea 0x6ec6be439b9182 0xe6e348839a874b 0x22121e8c5ab1821) (w 0x3bdc460447d8f62 0x8742bb86910d2a 0x22f41e18013113a 0x11f60048ad308fa)))) (q (q (q (w 0x252c3d68c3509f5 0x112444e814d0026 0x372445b86911182 0x356223ec00908fa) (w 0x22fc12f89191292 0x12e44c544f7907a 0x19e409488b9118a 0x215427b861b1a06)) (q (w 0x174c41e8013167e 0x1fd403c8449110a 0x265c6de886d1f3a 0x24a44a5882f0e06) (w 0x20f400988bb0b1a 0x1a5403c86911182 0x25d41eb412988fa 0x22e42f688c51306))) (q (q (w 0x230c21d8d5905b2 0x22d445f825f0d16 0x1fd446088b7107a 0x1a4400988bb1252) (w 0x146c1d7843c84bf 0x231427a8b391522 0x108459683c306ea 0x1eb4564844915a6)) (q (w 0x186c20580131296 0x30f45e0837308da 0x4a44f3858d04be 0x2444286911182) (w 0x4a645b88b50736 0x4a212fc09f1f11 0x11f4004825f1b92 0x274c01f4129916a)))))) (q (q (q (q (q (w 0x97e41e813902ba 0x15bc0e8866312c5 0x277424b84951266 0x113400989290f72) (w 0x14cc4e941d18a1e 0x13bc0e88cff05b3 0x85c10f850900fe 0x19140868ea9087e)) (q (w 0x27fc59582a30786 0x1024381883d04be 0x1604009882b1412 0x1a4446086951176) (w 0x22d41cd847d110a 0x6920e8c129117a 0x156c3a480c70202 0x11245e482d500fe))) (q (q (w 0x16040e8899f116e 0x1eb450486951176 0x2304204882b0e06 0x4c17888850d22) (w 0xc8441e80090016 0x22f445a839b08fa 0x1b4446241d18252 0x17b47d0850f0d76)) (q (w 0x290c3a485dd018e 0x22ec754882f079e 0xbc446086390d2a 0xc8400588b50026) (w 0xb5432c88b7117a 0x7a476d82130d22 0x1a54077899e84bf 0x3be009825f0d22)))) (q (q (q (w 0x230434a84d11175 0x112407788bd0026 0x22d445b86911182 0x2154189887081df) (w 0xce40138b4f0602 0x1c0c59584230272 0x22ec754894b0786 0x3bc34888c10d2a)) (q (w 0x27c0f48edb0426 0x11f409488bd03a2 0x22d4004839b107a 0x11fc09740ef8026) (w 0x746403841e8253 0x97e001800501dd 0x191432084490f21 0xf5e00f89fa879f))) (q (q (w 0x126a21ec5150dc1 0xc4c78a447d9592 0xb3634882cc892b 0xac076838f09d5) (w 0x72c0f2803317a6 0x1a5c77284951e02 0x69c67f8099005a 0x4a21c7c1130d16)) (q (w 0xb341804129890a 0x125e00187b0859b 0x31921c7c38f01cd 0x9ea04ec003013a) (w 0x13460f482270522 0x6a4275c4d51aad 0x355c77244f79dca 0x15ec67489ca8a37))))) (q (q (q (q (w 0x1434a8afd0b9a 0x3b9427b81a9034e 0x37d4032455793a6 0x25449e83d900d6) (w 0x2dc0358d7480cb 0x155c1cd80950dba 0x274c0d48ee5034e 0x71c150406b89ee)) (q (w 0xe6e21f8a168543 0x38ca1eccdc10bcd 0x8744ab89471d22 0x3a443a0858489ef) (w 0xa2437a81c30e5e 0x87471284f7050e 0x15ec782857889ef 0x156e3d684f48aaf))) (q (q (w 0x379a2b2c1bb0f91 0x15d611883d9186e 0xfa2c2c4b913e5 0x205c2bc403f8356) (w 0x290c72241ab92da 0x4f22c9c82f13ba 0x1b74740413d8a7a 0x16660de8eb90af6)) (q (w 0x51c55b80c509f5 0x12722e6c94b0f5a 0x279a2ecc37d0972 0x7c4a245e9813e) (w 0xc2417c4025804a 0x1a962d18d508d1b 0x1aa614089810841 0x682374c4bf12ed)))) (q (q (q (w 0x94c4de471180f2 0x404209472f844e 0xb9418044138896 0x1408981e9059a) (w 0x7a40f580908f0b 0x1e1e0f68dec83d7 0x6923c7c6271cd5 0x12fc4804791829a)) (q (w 0x1f261e18a9c8f63 0x84c2858f750681 0x17bc54f85dd0786 0xaac22386449033) (w 0x1fac3f686ed0ee6 0x7f431086010fe2 0xeb402580110496 0x1d146cc8273111a))) (q (q (w 0x282441789310dbe 0x16042bb83f71056 0x5c40b787668497 0x5c632d840682df) (w 0x2072155c68f1181 0x4c5444407834e 0x15de2c08e9c888f 0x144628885131369)) (q (w 0x13da0eac21d03a9 0x290c15782a5055a 0x1b7c41781d50e8a 0x20e4040888a854b) (w 0x212c04088d489ef 0x95e29882568103 0x112442d84bf11dd 0x1fea310c49d093e)))))))) (q (q (q (q (q (q (w 0x2fa206dc0db0c96 0x102325c73f133a 0x12bc09987a5003a 0x1062988508803b) (w 0x244a0bfc17f1181 0x18c21dbc5cf076e 0x1da41a741ef83de 0x23c3c8434f8e52)) (q (w 0x332413b8d9a8b9f 0x1a2408488b48d1f 0x1ca63d98f6a8dbf 0x10623b4c6eb15c1) (w 0x1aec5e447738802 0x20bc52185db1512 0x72a35dc0130792 0x8c463d82011492))) (q (q (w 0x24e04b80928f23 0x22fa3d2cc271181 0x1fae46288bd02e2 0x380212bc54304ad) (w 0x150e0d489d3034e 0x333c45e47ed9dca 0x14743f98c6b09f2 0x24a440f87ed116e)) (q (w 0x3144109882b1372 0x274c30388c5069a 0x21b409f8ee50352 0x103c27c434d8026) (w 0x20762bd8ee48fe7 0xea4008804b1545 0x222408487c71efe 0x26e427c80130d22)))) (q (q (q (w 0x50428e8a8d1056 0xfc470088b710da 0x22d43038aa5118a 0x69c28d84b109aa) (w 0x4c77281a913a6 0x4c04786ac87e3 0xa3c14981ca8a37 0xd361a6889c8d5b)) (q (w 0x4c224865b1791 0x52c1e584fa8f8f 0x104e0a384129057 0x374239ec73d117d) (w 0x9ac3e6482f8522 0x1f3600987e9055e 0x131c3408a3d1259 0x1a4446047e98026))) (q (q (w 0xafe15f88c08d23 0x2302160c2c11181 0x19cc46046758cea 0x21664ac88c08ce7) (w 0x23022c7c6350b1d 0x193c46046558caa 0x194632888c08c9f 0x15ba165c6350595)) (q (w 0x4c353456f8026 0x1a8600986a08d4f 0x2302351c0130d45 0x18d4231445988b2) (w 0x119e31a846688c7 0x2302235c63508d5 0x194c460446188c2 0x193632688c08ca7))))) (q (q (q (q (w 0x1b1a360c0130d81 0x4c31246c78026 0x1b0e00986c28c4b 0x1a62362c0130d89) (w 0x192446046998c6a 0xb1616288c08c93 0x293a164c2c91181 0x18d42c6485b8c6a)) (q (w 0x129600984a48b1b 0x2d9a438c01315a1 0x4c41348738c6a 0x20b6009882c904f) (w 0x206a494c013159d 0x18d45d0481b8026 0x250e60c88c0925b 0x20c24a4c6351745))) (q (q (w 0x18d45ba48318026 0x253e31a8bb09297 0x31024abc63516bd 0x4c61749598c6a) (w 0x11a631a846892cb 0x2302499c0131265 0x4c5e4496d992e 0x19f631a867c92df)) (q (w 0x1b324bacd411181 0x18d468946cd8026 0x15c631a857092ef 0x1daa33fc6350cfd) (w 0x4c566476b8c6a 0x260e0098d709303 0x23024c5c63517e1 0x4c75449c59c82)))) (q (q (q (w 0x2236009888c9397 0x2de24d4c0131351 0x4c59249dd8026 0x27ce0098ee093cf) (w 0x154a4fdc01318a1 0x4c21745538026 0x6c600981b0885f 0x39e24f4c63513d1)) (q (w 0x4c5904a0d8026 0x185631a86149453 0x24d251cc6351aed 0x18d41ed49358026) (w 0x182e31a860a87b7 0x2f42029c01300a5 0x4c4a64a3d8c6a 0x234631a88d0929b))) (q (q (w 0x228229cc6350a71 0x18d44f648a18c6a 0x1d06009874093db 0x2a32527cd151181) (w 0x18d419d4a5d8026 0x29ae0098fa08677 0x2e1a3b7c76f1181 0x18d434f4a7d8c6a)) (q (w 0x15600980548d3f 0x1fea0a7c14f1181 0x4c19747fb8c6a 0x2036009880c865f) (w 0xdda3b2c0130ec9 0x4c15d43778026 0x1dc63b888c08577 0x3002256c0130959)))))) (q (q (q (q (w 0x18d40694a898c6a 0x271e00989c681a7 0x184a463c013118d 0x4c7bf46138c6a) (w 0x267e31a899e951b 0x432455c6351155 0x18d44d0410d8c6a 0x2a4631a8b929343)) (q (w 0x12223a3c0130e8d 0x195c46044898026 0x29fe0098a7e8caf 0x2caa4dec6351379) (w 0x4c4194a938c6a 0x1ac631a86b09067 0x230254ecab31181 0x4c7c14ab3963a))) (q (q (w 0x1a060098680956f 0x17524aac01312a9 0x4c04445d58026 0x19c633888c08113) (w 0x230254cc0131531 0x4c6b54045808a 0xc3e18788c0959b 0x1702567c6351e91)) (q (w 0x4c2c945c18c6a 0x173600985cc8b27 0x92a397c6350e5d 0x4c0ea424b8026) (w 0x4e00982a483ab 0x2302152c6350f41 0xfc44604635989e 0x10d621a8eb887e3)))) (q (q (q (w 0xf9e45d83e7116d 0x1e864b68e3b0681 0x1b5c36a860d1b11 0x1b56256888a8c1b) (w 0x23063ec85811c8d 0x23ba4b6c8cd119e 0x1b0a568c8e70972 0x1b5444a4ad38c72)) (q (w 0x327c0b581908dab 0x2b962d68d9882d7 0x2b9e44482af0219 0x22ec45e8f371111) (w 0x2ade1578ab695d3 0x1b0a58ec08d0349 0x28044964b218bda 0x2c9609c84d69403))) (q (q (w 0x196c3b3861f0d85 0x2cae21c8c3e8c3f 0xc7a596c04b1f55 0x1bc7314b2f85ce) (w 0x106a59fc03918e6 0x18bc2d086170802 0x100604d82810c62 0x6cc2b484b91185)) (w 0x5a18ac6 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,220453289410566),(9,4612194984013112729647),(14,4381532852081048213366829793575056),(18,1058448728514551943),(23,1053970420540760265),(25,6752269527285920596103),(26,65289410679054060817121415),(29,72845750544066088493457553),(31,1288055333897584657),(32,1139534415481421978),(33,75264266383184937822576844),(34,129207314276466),(41,9150666050926625734753),(42,747786514375157185341655736334),(47,8633923006042299809964),(49,1288129554824822798),(50,113813211979915),(53,113811735674913),(56,12765664863547799822362),(57,1139547611097399503),(58,1085470876840091821),(59,9335137998015013953709),(64,1117005966950203407),(68,3800385095994014294027),(72,1035928528602734689),(73,96217066512527),(78,8486434621845811880075),(85,65288783350142316842197135),(86,1121528811856715921),(87,34759827421229969580310534),(90,12323339328593024638990),(94,1761327),(95,9150643506538129285217),(102,534854176828936409132123234440),(105,9187428918740993122419),(109,134702389682331),(110,7416311777693990502540),(113,10183021592041931055122),(115,15033630753),(116,64383048328715367900954771),(119,963884131992879242),(120,534854175943384603354314457224),(129,11437373171306787553299),(134,1053968764427460658),(141,117657945956491),(142,1139547611097399374),(143,13208337187768711700553),(147,1932087675817869326),(148,7859263322892843270280),(157,224852074258438),(158,1139531115805499549),(167,74962403881174953736159346),(168,9335174032310597853400),(169,432),(177,102265051635847),(179,109412029908202684592807978),(180,1117019163707097185),(181,544759510679549847462585925770),(183,114852565094406978030247963),(184,4612231017211802509372),(188,1292581477406097430),(191,933974),(192,8634112174271494742030),(195,121508719665298),(201,886401642377635721902182293551),(202,455612715245090992391564951686),(207,157232310468630),(208,157232310468622),(209,157232310435854),(210,157231907782670),(212,10470228001),(213,123709756276889),(214,1058470171944280203),(216,53332421566489),(217,123155772473377),(225,222104838832168),(232,623996742093032377856529334414),(233,11437526317883373985814),(234,4612167936026800963631),(243,8892371075658583056529),(245,824254950284402785),(247,72846340961487381637677238),(248,120410416210059),(256,1058448728514699406),(257,101716571013289),(263,7969898772231695442056),(273,17531121683048928624328710),(277,71031291808897980798419078),(282,1058470170803527819),(283,2515296122368783587787465577086982),(284,2147663886),(285,1414190210337841178),(286,118757994463265),(293,2515303550009019421672902249234470),(295,8707921672962785788105),(296,1540297598853333017),(297,1139534413333717165),(299,9335106470618532126927),(301,623988277582909994478114914452),(303,117661637206151),(304,8892389092256384262289),(318,76473450488742895968469198),(326,4132304886632550826000),(334,123705595396129),(335,72541969418522507976229004),(336,131953543487632),(338,626472622134709627167687671923),(341,1761394),(349,50029926785038),(351,102816485367922),(352,99517816004722),(354,102816619585650),(355,9187514500331408662735),(356,102816350888050),(357,819754100241612915),(358,56221839838157080735432850),(364,1013431426891251745),(366,32437740740622),(370,139102986346675),(372,7969808679346279465096),(377,1179681),(382,1058448729185902765),(389,4464512927989814886425),(391,71031291772857637833588850),(396,27506272499037494252404765),(397,76473450479738995382894798),(404,14496759841),(407,264937304471315608136763785234),(408,103367400792108542871592982),(413,9335169526510873321587),(422,12483526689),(423,4575067281746565627944),(431,1139547611097276589),(432,139104395698349),(437,220457719136328),(443,4612203991214515216463),(451,846849518089030855946956030024),(455,1008920128266493985),(458,8560329705973458714759),(461,13651540942794041221170),(463,1013430875927609497),(464,1035945026109628550),(466,123709756252305),(473,1035945567341592590),(475,614091105900306089425457766568),(477,1932092074401251350),(487,916151799441142539984130727986),(488,1612416773058781282),(491,13892771975),(492,9298240006267967348906),(493,8670987648570161209459),(499,109416273159295822887477290),(500,995415378242396298),(504,10469916705),(511,121509928083654),(512,5111763977948954719381432126767249),(513,93469629595694),(515,15100256289),(516,428),(518,986402131270672523),(521,104584702257691367991533587),(522,1504245711217672206),(526,113812741644303),(533,14905446625006609326090),(535,871584748658467005220858331168),(538,123709756219537),(540,343),(542,4612231017211466883163),(547,481935743771099215),(556,120410819158130),(558,9335110970919289053399),(560,120410684416114),(561,981902380739747955),(563,963886882650996851),(564,121510196109427),(565,981902380672106611),(572,3948013107173992554522),(573,10200997911),(574,1932092624492707862),(579,1085495068377948360),(580,63779392602162),(583,1288072927291588630),(584,6494042131851751071879),(586,55315034689386229911437448),(587,8634008573885799587975),(588,1540279456911474758),(589,1540279456911474710),(590,1540279456911376406),(591,1540278906820018198),(594,37782916774058281973399612),(598,486447589735653418),(605,1085468127255675049),(609,74962293209726507833589975),(612,517946396431958042),(613,12987070831177367224352),(614,287),(616,8892172917275381571719),(619,2147696662),(622,9187537018329411272911),(623,10133700634),(624,136903761952921),(625,199018786078797),(629,123709487783969),(630,792726452680319022),(632,6826056503580221866120),(634,1558296054712647754),(635,927841588460568591),(636,1558296054712582170),(637,1558295504352788506),(638,5903665253400881897533),(639,59487983428382150590640564383324520527),(648,1747449987975569480),(652,1035927976699158551),(653,43433863675930),(656,8560262138231797121159),(667,66196547657538609962229900),(668,9335169526510470668403),(673,123709756244001),(674,1121520017105748125),(678,1008927827197239452),(680,563013731606028348),(681,7140032177226189398194071995605024),(682,9596829722),(683,139103322169504),(684,12765628834750780792858),(685,1932094823784398922),(686,12322888959833657655343),(687,3247018808627060539418),(688,981897980947857440),(690,123709487816849),(692,53332488683552),(695,1585320401323098144),(696,616564265563687257995042103411),(698,9298240006267967332527),(699,896306371617738378730550288463),(706,106390084357094681826557981),(708,8486322025807343861928),(710,15436898419),(711,15705333875),(713,7637438494102201303062),(716,1085491219147202705),(720,9150287701273154912343),(722,124807925784691),(723,1040445326933418126),(731,103371644007166285533864018),(734,1058472920723611849),(736,950359589014364275),(739,136905372328105),(742,50032745381907),(743,10551947481162623344662),(744,9150666052578712027296),(746,123323420671523352985853984),(748,103367622153040725921095702),(752,58830449360938),(756,127007485976711),(770,76473450479738995181469876),(771,139103321661585),(772,413),(773,1053968764359983142),(774,9335137989766931775669),(776,1121528812594913453),(777,72544293987523164351414387),(778,7626810007715084128178995918143544),(782,104576326593708772664172570),(783,63140865400600210088290008187105935388),(784,846825948315481241548315213846),(785,1040445325121503367),(786,1657386792527921200),(789,9335137998015349252265),(794,1139540460714762354),(795,119857237205085),(801,35063091916325800731099158),(803,1099002567986659442),(804,16443400306),(805,6145825153060858341837383464468486),(806,134704335839346),(807,15235440754),(808,15235178610),(809,14161436786),(810,124808731189362),(811,68312389427989571186147442),(819,37783396502006285545832488),(820,9335174029561348718773),(821,1139540460647653546),(822,921139219441970303187357696050),(823,9335137998015013806255),(824,1139527816330846322),(825,139104664068210),(826,134704470073458),(827,8301967174510170022033),(828,15100780697),(830,9335169526508390031475),(831,626472622134709627167352127603),(832,544999332492271641),(833,31133049957884130555592721),(834,130307833176253),(838,11437526291493953937430),(839,8670987648569691218095),(840,1499250),(844,1117019165787865203),(847,6936818046562150465651),(848,1693419988130267224),(849,1693419988130267192),(850,8892389116445774422183),(851,1693419987324829752),(852,8892262988718240293006),(854,98967926202513),(856,8634058124472252817434),(857,12765628834200420999227),(858,7018293144695921571928420030791706),(861,37783175096033157212422223),(864,1711436585663037532),(865,1711436585663037500),(866,1711436585662906428),(867,1711436585126035516),(869,104878779481598909382877239),(870,4464580488031405129753),(874,70729761325728686972256298),(876,1085481321395208337),(878,1013423727491358865),(879,16710557719),(880,563016481593196636),(881,563013732679901276),(882,563003285641101341),(883,309521584070576447957808676896),(884,12618117929805699014681),(885,8892384605702140387535),(886,213856219643910),(887,120410415939723),(888,216055242899462),(889,218254266155014),(890,213308745809960),(891,34456525915544702910005266),(892,222652312666118),(893,224851335921670),(894,1842038771873669164),(895,8080642292017880490119),(896,1400676665629884454),(897,3514655),(898,3547451),(899,9150598488137598763160),(900,113809856544902),(902,1085463728873414795),(903,76471457997153916479946886),(904,157239759601690),(905,932353984919879819),(907,3547421),(908,3383583),(911,70730646945145091893354696),(912,856757874586225719177231654945),(913,3547423),(915,747788327911460538984306098190),(916,1288166386316869658),(917,220455571390504),(918,8892118859784725340299),(919,9335065914029274144883),(920,990912328437547147),(921,3186983),(923,3350823),(924,17531343052985563827470346),(926,13208949747138566045766),(928,463901001343385614),(929,9187564045424532250829),(930,3547439),(931,76169927396920719559032864),(932,17531416866987303042629638),(934,168780672630856),(935,11437499272096421175318),(936,1837521980254511180),(937,3449143),(939,23878351220449002249256982),(940,3547447),(941,6973693518111768363158),(944,3416379),(945,1053969871657287846),(946,463919145969901590),(947,14020088512500852293692),(948,596758736424455115553405264077),(949,76473708626048742719709299),(950,3187015),(951,842273747041992818),(952,9150571451694414192754),(953,130306021105862),(954,2990435),(955,222656742391880),(956,224306009833544),(957,123708950970510),(958,139103322202145),(960,32039633624114613744893962),(962,626464157661498782072014315655),(963,8671010148973494280327),(964,842273747042099354),(965,3481935),(966,3514703),(967,72846525437937515333279914),(968,1058448728514576526),(969,3318099),(971,3318109),(972,3383639),(973,56826413324833400894414988),(974,6936818045460759527558),(976,6936818041062712983666),(978,842266599142613106),(979,1292583126337929242),(980,416),(981,981898528690495634),(982,3514715),(983,1139531116610805917),(984,544983388365463574),(985,1288077325875019802),(987,103371201177185291808202822),(989,3121505),(990,48384350666807),(991,3514721),(992,1396163716999209010),(994,563003285842886688),(995,4612231017210795745367),(996,7505387883296789250697935456788507),(998,34758794277445106273533967),(999,3449191),(1000,3416427),(1001,12214525975),(1004,424),(1007,13208332681418425950255),(1008,131955220553745),(1009,132503030833198),(1010,13651153631026661310514),(1011,481918149437308975),(1012,76471494611385895008600089),(1013,9298240005711164497980),(1014,14698119201),(1016,37480832969660159670714408),(1017,12765561280205808680975),(1019,1085494515534741673),(1020,129207784136843),(1021,1103481976277581939),(1022,113261374865430),(1023,9335174030111171772494),(1024,846853145309220564801958363154),(1026,1058470171138973835),(1027,76171477306278366437531848),(1029,10469777441),(1030,409860005374984217),(1031,76171477306278366437540040),(1033,136904298430497),(1034,3449209),(1035,123709890977992),(1036,7708211984171665776226566818062434),(1037,940939013525403965817992208413),(1038,118757994496033),(1040,563016481593065532),(1041,65289410557456870878118033),(1043,66528238829624),(1044,1892438),(1045,1558295504352829451),(1046,420),(1047,1085496714558021798),(1048,4243215057748501389391),(1049,7600878292671192629274),(1050,76171476923427309207920729),(1051,139104396075177),(1053,86446239720610822038487062),(1055,131956429406352),(1056,8043627195683057139855),(1062,1134986279256711183),(1063,8634085150470546735193),(1064,117659959230487),(1068,842271545871089778),(1069,1103499570611110003),(1070,1117015863091470423),(1072,467997858884264306003884032134),(1073,1116992773346967574),(1074,1117015867252736089),(1075,9298240005716868702286),(1080,30790016974870),(1081,9335169523761758765171),(1083,55616380669045303061651592),(1084,1504245711217672239),(1085,1080983767806246939),(1086,1771099121151471960081),(1087,123709488201888),(1088,1135030266030686301),(1089,3210102802481504583694),(1094,26391433527334),(1104,8080637785668265795699),(1108,72844680538322124993282214),(1109,7505070978810781986970028349177906),(1110,8634112177563386011744),(1111,13208765039629923311714),(1120,517973337956999210),(1123,66194370657973198062354454),(1128,1067473522573025395),(1129,56826788987135334107013435265665548294),(1132,8892389116998886039767),(1134,8053899350),(1135,12618554848791562485782),(1136,1139540462862172328),(1137,9298212975317508284491),(1138,9298167937122211668057),(1147,76171182081769100989030417),(1150,119859452018715),(1152,48384350666774),(1155,6937153602761000305435512970862614),(1157,569514684466392652439331405958),(1158,911198831170329092483483123760),(1160,1135039055814991951),(1161,74962293200719308108980422),(1163,1062978718434410635),(1164,1360149213027319825),(1165,8670987648569691291822),(1166,1288079525166710806),(1167,113813010899089),(1168,1008908577555570715),(1169,119311441690777),(1170,113643491678320666228826199),(1171,65288746528713412862705809),(1172,32438948806682),(1173,1058466873409683663),(1174,8117553798412569755763),(1175,3099395317540793450536),(1176,3481959),(1177,517972787932479526),(1178,66527433523256),(1179,544999334170386520),(1180,13892149319),(1181,74962293205220159091564751),(1182,13892804747),(1183,8265132239754171080737),(1184,129206509478030),(1185,986399381619105906),(1186,1058448728514674830),(1187,11142297321521979711530),(1188,8670983144970533838963),(1189,9335169523761758806131),(1190,50031738748950),(1191,9335169526510537777267),(1192,13892698183),(1193,13892116495),(1194,50031738748942),(1195,623994324019996184869802205299),(1196,6899902034917157068915),(1197,14020088512500382261301),(1198,8892371093803075444872),(1199,136905037275306),(1200,88521223381088),(1201,121504357154906),(1202,7626493056676983223126425174900808),(1203,191870416814152),(1204,886401642377635721902182555727),(1205,1139543212648317130),(1206,70730646877534465519370282),(1207,63779392733266),(1208,136904298463385),(1209,1139513522008596634),(1210,1139547610761625714),(1211,9335169523759611019379),(1212,2744623),(1213,120407060603014),(1214,3383643),(1215,990912328974688403),(1216,32989308665882),(1217,409871001766641678),(1218,10589548074587539562552),(1219,1892466),(1220,102814874558598),(1221,8302021239149329752179),(1222,139103321718937),(1223,139103322218696),(1224,9334894775043940892811),(1225,1139531116141191322),(1226,139103322202272),(1227,3481903),(1228,1914056233065955342),(1229,1697887849535553558),(1230,3449175),(1231,111834272426527470155358258),(1232,9335038907277064642675),(1233,119859250954267),(1234,3209985700644520198170),(1235,963870386218524806),(1236,463901001410535438),(1237,8080525187430506422427),(1238,139103053766856),(1239,9150593984536427307062),(1240,3416445),(1241,4427475311459307946008),(1242,213310893555784),(1243,500184299868763656465291255862),(1244,3416411),(1245,132506654728361),(1246,9334894774494520754291),(1247,139103322177736),(1248,127008023109774),(1249,1139534415481462988),(1250,990912327095312498),(1251,12987052816778924843040),(1252,2941271),(1253,517972787932512298),(1254,9335061428024181473313),(1255,8302021240799134081227),(1256,1139531114798792861),(1257,10470162465),(1258,13208413754460270542886),(1259,15032655897),(1260,1008926173768187931),(1261,1035930179346415643),(1262,940872213068901052624216424520),(1263,132505715417264),(1264,623996741502664501104538255512),(1265,12765709902292852490266),(1266,309521584070648513799190675530),(1267,43433863675926),(1268,6936818044912748806259),(1269,3449203),(1270,8080637788417044865139),(1271,132503567728809),(1272,118211392684167),(1273,53332421484570),(1274,981863891188064346),(1275,8486484158686758821927),(1276,6936818045462168944774),(1277,32989308600346),(1278,102816753819802),(1279,8633918497494601515146),(1280,8117553800061971415155),(1281,1918659564040838266886),(1282,32340684347767820887670790),(1283,1103503417425625244),(1284,3416435),(1285,11142315338119445266446),(1286,517946946456313882),(1287,467996951341241270804879163528),(1288,111829881547431942942285874),(1289,136905372336297),(1290,113810661818503),(1291,13651153631026661179442),(1292,1053944579265749130),(1293,8633913992245169733770),(1294,8671010166567827783815),(1295,129207784038539),(1296,1080983771161567322),(1297,1139543212648317098),(1298,126458200178759),(1299,8634062628076712550547),(1300,307045703955184262902547415072),(1301,2040035),(1302,1859767),(1303,1117025214175879373),(1304,986406529451647123),(1305,118211393175753),(1306,139102986379445),(1307,7933045819780329840787),(1308,76473708689116180537311347),(1309,139100906021032),(1310,626472622171607639805522198643),(1311,990912328639144083),(1312,76472712258655138790621324),(1313,3481963),(1314,1035941176207073322),(1315,76170997623352613364146330),(1316,842269349196808334),(1317,96218677321870),(1318,1135037413930401981),(1319,6936818041063652671602),(1320,12766200861180406939674),(1321,932341891634372743),(1322,132506990731465),(1323,8707921672962785788108),(1324,139103322202328),(1325,1058466323049865370),(1326,50583642456090),(1327,14020088508102268911676),(1328,136349642858551),(1329,129207314800838),(1330,1139544861244612796),(1331,15101239507),(1332,8634062630277010899082),(1333,517964540790104090),(1334,85770296074299),(1335,12618036865013211848759),(1336,16107307087),(1337,1117025214578606280),(1338,123709622509772),(1339,136904298930380),(1340,121510599188622),(1341,123709823836364),(1342,579422134970316159343226077299),(1343,14020088509751536082989),(1344,71032730812578761746538665),(1345,128650578813027),(1346,128658296430691),(1347,1288077324331466777),(1348,8117553798412234236019),(1349,563016481593032760),(1350,1745010702),(1351,132505983885488),(1352,6899902032168378056819),(1353,8080637785666051260531),(1354,27506161805062804009533446),(1355,8634067138824709456076),(1356,481918149437284378),(1357,1135037413930541228),(1358,9334894770645156020338),(1359,13356005721448725102666),(1360,1139531664017686696),(1361,27506272503542194532073478),(1362,123709622419609),(1363,623994324019996184319509495980),(1364,1135039612953886941),(1365,134702725243050),(1366,1288061931168702486),(1367,36573880323514957748928556),(1368,32039412254177976394006534),(1369,1139531664151781490),(1370,1139539913509298381),(1371,4243233054552609906714),(1372,8670983143871089336523),(1373,139104395952301),(1374,1837521979918901324),(1375,842258351462817825),(1376,71032878224385271357874344),(1377,981886983751221391),(1378,1013423729370775712),(1379,113259563843727),(1380,3514711),(1381,34456525938062699905761286),(1382,70730425516595134570651674),(1383,1103484175300837491),(1384,9150593986729276547159),(1385,114852565067381536404766771),(1386,981886985562406939),(1387,15101296673),(1388,15101296729),(1389,64986551913254707258335368),(1390,1035945575932575944),(1391,1035948325181448397),(1392,130307229155533),(1393,8154447284910385840270),(1394,108203325485551235583762470),(1395,8634112154473709068347),(1396,108207494967663784778072111),(1397,1540279456911474743),(1398,64987289796530653948436616),(1399,9187577554574280925337),(1400,1612345298024603689),(1401,1558296054712582203),(1402,891425031574052344718489616454),(1403,16175169641),(1404,1058466323049701515),(1405,15100805209),(1406,15101239456),(1407,136905372827879),(1408,1288072926284955665),(1409,10551947485560401297437),(1410,9298140911124588765262),(1411,1053962173465329862),(1412,1135039612953886924),(1413,9335151511563212128460),(1414,224855966539786),(1415,15090724729618744590346),(1416,13892698187),(1417,26297235985448724523532298),(1418,123709823361169),(1419,1053962166820683855),(1420,64987511238522682488291475),(1421,186368428949510),(1422,1288072925882269703),(1423,12618036865563303231567),(1424,1711498158918238268),(1425,34759974995184208725999622),(1426,10402136086),(1427,932341341542989970),(1428,118211392954503),(1429,517963990832963606),(1430,104576326557677773400432651),(1431,1116996623853338792),(1432,1139531116543705242),(1433,1139544860908806301),(1434,9298240006267967611082),(1435,9298240006267967471818),(1436,12618090910408166268998),(1437,792729753094414482),(1438,198467486580808),(1439,68007981018575742002372745),(1440,1116992771199787031),(1441,1121528812595151024),(1442,200666509836360),(1443,8634112154473641828406),(1444,9335065932723656450247),(1445,129207382008015),(1446,4381495706021261461097490666356870),(1448,968358042658816138),(1449,91277847448039477437923375),(1450,30830486416546749686562822),(1451,76473745650166570851860680),(1452,120960977616923),(1453,1058466323519627468),(1457,1558314196654506013),(1458,1139543212648267957),(1463,25994783138088232987738118),(1464,139103053611165),(1465,1139543212715376813),(1467,114852565094406983399596124),(1470,132506990600392),(1471,132506990485703),(1472,103375480398456633684475911),(1474,130305953980587),(1476,1630361895557636173),(1478,76473192009122789901680778),(1482,1139543212648243401),(1484,132506990616777),(1486,1058449279075721355),(1487,118207768879242),(1492,1013430876867133593),(1494,1135039612953878729),(1495,120960977158219),(1497,130304208887976),(1500,121510733349021),(1501,1139544862318362829),(1503,1540294300318351379),(1505,8892109854235006476430),(1507,1139547609687875765),(1510,1612416766616059942),(1513,65288746528717261354746001),(1517,1085497268139040913),(1519,1288059731944095769),(1520,130306826453197),(1521,1062978719843836079),(1523,129206509478086),(1524,6936839127603273488371326264623110),(1525,8486488679886760829128),(1526,1035947225669820618),(1530,1053956123936522411),(1531,71032730812568866141888668),(1532,932325396946477190),(1535,120410416398475),(1538,986399382491603098),(1540,129207784562827),(1541,127007486197961),(1542,13208413748962376736809),(1543,1288077325875019790),(1545,13893156879),(1547,108206498352553511121895439),(1549,1135039612953886923),(1550,9298280541963685626060),(1552,1139543212648243404),(1553,10551947485560669921312),(1554,9150634522432981614804),(1556,139104396075184),(1557,8117553796212002873523),(1558,1666430276136091730),(1560,886441239347285044121161228386),(1561,13355924648406880313355),(1565,8154375214670621786268),(1566,113812943519879),(1567,12618090910408166268950),(1571,614088989948012807706387939480),(1572,9335137988668561154249),(1573,1080977172481572918),(1574,139104932864160),(1583,1080987068086222902),(1584,13356005721448724906026),(1585,927841586380546102),(1587,1080987069697146934),(1588,1058448728716075162),(1590,1080977172481187894),(1591,224854087524358),(1592,222657211752454),(1593,123709890822301),(1594,8154019390161777516627),(1595,1639378441600868396),(1596,1058459725644292241),(1597,102816485294234),(1598,1139531114798727325),(1599,1040428282691068039),(1600,1058449279075868826),(1601,932356186829086859),(1602,981904030141407378),(1603,8486322025257252274310),(1604,138548934877277),(1605,896312544523829383),(1608,120411087610010),(1610,71032730812578761746538634),(1612,123705595469969),(1613,932341891634348177),(1617,1040428282691272873),(1618,103366643761299),(1619,563003285909995552),(1620,1288079523354746894),(1621,76473081472792229632860314),(1622,96218677100583),(1624,132506990272685),(1625,986407629500252314),(1626,76170997447705630625464474),(1627,1135011021960126620),(1628,98416425255046),(1630,1135028616763613340),(1631,157240564826126),(1633,65288783381671362860073107),(1634,1135039063399309484),(1637,76473450479738995181469900),(1641,614091105973948924137363071015),(1642,11437499272096421175334),(1645,136351656902713),(1646,1139531116342124698),(1648,9298244509316563935374),(1649,299598718729367594470465421318),(1651,1049465171377447046),(1652,1035947225669755014),(1653,136905372827849),(1654,129207784546474),(1655,13825351777),(1656,15034073201),(1657,16107962447),(1658,856721304912327355511609974813),(1659,16106922063),(1660,1135026959375073312),(1661,7563957791726800871560),(1662,16107962574),(1663,15033565217),(1665,1085496717980688557),(1666,1008903082950590497),(1667,76170628652458287556034715),(1669,13824811023),(1670,164378196393990),(1671,846779546095444138),(1675,13825605745),(1676,15033565297),(1677,132502963724459),(1678,13825220625),(1679,12281716825),(1680,13825605729),(1681,986399381686542483),(1684,8670951612624236003466),(1685,102816753819818),(1686,995415378779332754),(1687,65289410570967669760229511),(1688,6862977020473640075402),(1689,139104395583661),(1690,1139539913509134509),(1691,1139539913509036205),(1692,16107815009),(1693,9335151511563211866284),(1694,1053955572166901857),(1695,981897978128900186),(1700,27506272503543844001349638),(1702,1058470170803527855),(1703,792729753027223687),(1705,990912328102027403),(1706,1058466873409249419),(1707,15101263905),(1708,13577348635934797389872),(1710,1139547610761617589),(1711,132506721837225),(1713,990912328639144093),(1715,13355929156955920621615),(1716,139104060145757),(1718,1080994218401956011),(1719,9150422813659485626426),(1724,8634058125027780444298),(1725,9298167934925336166493),(1726,123709756276893),(1728,65288783476248604570755208),(1729,927841582420713487),(1733,75263159357832243644145800),(1734,614088687900872197106937569428),(1735,23575750664013640577925126),(1738,1058466322848276625),(1740,13208386729564038815782),(1741,129207314800782),(1743,9150598488137263218840),(1744,130305752514731),(1745,623996742093032377854448730280),(1746,108202698242195238399959087),(1747,96768767614991),(1748,224308023345251),(1749,986391133134340230),(1750,8486322008206566809616),(1751,579425459663930110096941596806),(1754,2103172047373022330904),(1756,113812742463633),(1757,8707921672960638042284),(1759,1558296054712647739),(1762,13355924648408021327914),(1764,129207314800775),(1765,139104395591853),(1766,981870491076845706),(1767,9298244509317503254700),(1770,927826745054322822),(1772,1139543211641249949),(1773,596757829582484924594895847593),(1774,842273747646120104),(1775,9150404784419448447030),(1776,8043694750228364476572),(1779,1058449279075877039),(1780,1085463728873414798),(1781,8080516178031825715357),(1783,103367622207080622914215958),(1785,120410617364555),(1786,13892935819),(1789,8080516174183870578843),(1790,842274846889312426),(1791,1139513522210095258),(1793,846779546028318867),(1794,8486430115490425069607),(1795,119857236893723),(1796,8265123242997524987979),(1798,963872585039691799),(1799,3431472739662302363654),(1800,28455182449),(1802,1396163716999208998),(1806,1819518574713471015),(1808,111225787635561995961163824),(1811,136901614207129),(1813,9335110967618539217053),(1814,9298240006267967193133),(1815,1837537373954220104),(1818,846779546430816403),(1819,10847144907794660253719),(1821,842269349062525062),(1822,8855473083357954695207),(1823,129207314800655),(1825,127007485730951),(1828,1058466873409659027),(1829,2176950012070290743302),(1830,139103321694361),(1832,132503232192687),(1833,1139539912234213546),(1834,1085496716705767594),(1835,132506923163821),(1836,1085496717511073962),(1838,132506654941360),(1839,213858702778378),(1840,792729752825872427),(1841,1013430876128936089),(1842,1139543211708489904),(1845,8597218666330316988586),(1846,1085484072120484009),(1848,1013430876934185105),(1850,1139543212648267893),(1853,13872496542763753201720),(1854,1612416773058781222),(1855,891425031574052344718489354278),(1856,132505983983792),(1858,767614100285683728870908674075),(1859,136904298823840),(1860,842273747645841542),(1861,136904298946720),(1862,136904298463389),(1864,222654258888719),(1865,2029376059480614297610),(1866,139103321694241),(1867,132506990272657),(1868,123709554925713),(1869,139104060121269),(1873,113812742193227),(1874,1139547611097522349),(1877,1010267275345448851108805279782),(1879,136904298438801),(1880,1085495617529675945),(1883,1117001568769474638),(1885,65288746582760457151651976),(1886,9298276025712023183453),(1887,10551929466763845304337),(1888,9298001285247925452954),(1889,932341891634348167),(1890,96768164479022),(1891,6494001589552519897103),(1892,3288653839),(1893,932341341543014539),(1894,108202661326189092844003375),(1895,136905372278929),(1897,27203745788116975902408719),(1900,29319735037956477285384198),(1901,932341341542989959),(1903,1135039061318140001),(1905,824254950418817166),(1906,15033663521),(1907,9335137985368885264541),(1910,9335137998015349203089),(1913,981902378725490711),(1916,1085463728604979342),(1918,9335169526511544615112),(1921,846779545893945483),(1923,7637672708777528352904),(1924,119857237680263),(1925,123709487841433),(1927,6309507128873035325576),(1928,76169041687463665823301664),(1931,8633859946850014077069),(1934,132506654679185),(1935,132504641413265),(1937,1139514621117661341),(1938,720655664367935503),(1940,103912171069467),(1941,1396214294466838550),(1944,72846267097939447437983878),(1945,98967926169768),(1947,108203104088588605979025455),(1949,2039922),(1951,1058466322579603590),(1952,10201341985),(1955,9187514500331408580808),(1957,14905478146905801613352),(1959,1053955570086527073),(1962,940872213253382008009491488797),(1964,1414199006430904349),(1966,6494033124652764766344),(1968,1499222),(1969,100613434908761),(1971,129206508986507),(1973,2039894),(1974,1288072926284922897),(1977,132506252083360),(1979,1288061931168702478),(1980,28110587807869520008265734),(1981,11142090152090762821673),(1998,1499256),(1999,138546586230899),(2001,3210102802479558344718),(2005,12765664862997775466522),(2008,9150638968851158327395)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2563740 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2d3e45c84b90ad1 0x212c0848cd310f9 0xa440d98885169e 0x183c17882850532) (w 0x6ce298853d0a1e 0x18ba425c9310fb1 0x26b430788b50366 0x261c53941b38556)) (q (w 0x183c0d98b7290fb 0x20c4d441b39e76 0x20e1428291110a 0x2aee55d835f1359) (w 0x2aec1b0c3610cf9 0xd7433e41b38366 0x7241ab89768cfb 0x33fc14c8dca92ef))) (q (q (w 0x15ec25888269577 0x1b4c32c8abb1186 0x18ba413c1a70c1e 0x209e307882704aa) (w 0x69c530898d1575 0x69c6264827904e 0x2d3e2e28bda9577 0x183c5a78b711bb1)) (q (w 0x2aec4138ee519fe 0xd7c5b84827904e 0x2d4c45d435f9bb2 0x19f61af867c969f) (w 0x5fa5aec07f1351 0x18243dc88b9138e 0x19f436b850f0a8e 0x230c413835d0c1e)))) (q (q (q (w 0x212c2cb435d86be 0x19f608484d686bf 0x16260e282270b11 0x1dc665840b0ffd) (w 0x221457b8ae880ef 0x1dc44e835700ea 0x1f3c2c6860f05e2 0x227203ac1b3105a)) (q (w 0x1d603a860f12ee 0x288c369865915cd 0x13245068213068e 0x183c17888b70286) (w 0x21b403a858d0366 0x3a941b0407586ba 0x25d443e407580ea 0x1b5c0d980750a9a))) (q (q (w 0xd743078dcb04aa 0xaac2d088b480ef 0xab403e8ab08287 0x26a4041821b00ce) (w 0x251c0bb832d09f2 0x381c45d883d169e 0x1c144dc88b710da 0x54c3d487450e2e)) (q (w 0x143c1ae88270366 0xa444428299050a 0x2dcc03a89871b96 0x2bdc35140678c1e) (w 0x1964416881500fb 0x19c44e83570da6 0x133401f40678c1e 0x2984303883d0282))))) (q (q (q (q (w 0x6cc45b886d00ce 0x3cec699888506ba 0x3cec461807700ea 0x1f4461403f80ea) (w 0x1b4c32c882d102a 0x183c01f834712ea 0xc1c1a7406780ea 0x1fc45b88c312aa)) (q (w 0xb5c5308607107a 0x1ae4699888500ce 0x25d441381b3047e 0x183c01f834700ea) (w 0x143c0a188b880cf 0x1b5c033862f0532 0xfc1a3897506ba 0x1b1a01fc0750c1e))) (q (q (w 0x38dc17a40678bfa 0x3cc595407585ee 0x360443b88b50962 0x69c74d863515b6) (w 0x22f203bc35b0072 0x53a03ec8b3088e 0x1f421f84490582 0x143c03b86030d92)) (q (w 0x2bb445a853d116e 0x33fc5b880391b16 0x1de2a580e7034e 0x107c1db80a90c61) (w 0xba44ae80d50316 0xfb40e58d8b1892 0x1c301860f0d9e 0x152c01c80e50a7a)))) (q (q (q (w 0x72a041cb711e3e 0x33ac14c8d8d1d36 0x20c52a862f0c52 0x33fc5b881a71e3e) (w 0x1de03b80e701ca 0x72a041c2991eb9 0x1dc04180a99e3e 0x33fc0738b710072)) (q (w 0x60203bcee5034e 0x7c459882309b2 0x1a403c80090132 0x30a468280b9030a) (w 0x14f403b81a71cba 0x33fc07380391dca 0x1de45c086fa8133 0x2b240a3814b0882))) (q (q (w 0x11e403e84250f1a 0x22d445983c90812 0x2e5426c8c49117a 0x1f61d380e70962) (w 0xbe41c881d71175 0x54c01387590242 0x3a6c07986270782 0x4dc09788890606)) (q (w 0x72c075807d1d76 0x26414b829b110a 0x1dc29e88b70a1e 0x33fc07380390106) (w 0x4ba03ec1a71dca 0x2660c2806916a2 0x62c08a89891585 0x72c1ad80eb05d2)))))) (q (q (q (q (q (w 0x2646828a410536 0x39c01c80830a7a 0x1dc1b98cff034e 0x26677285490a96) (w 0x3a6c09086270a41 0x72c75d82e91b02 0xe404180770536 0x2206ac1a71dca)) (q (w 0x614034812f003e 0x26406a8d050172 0x33fc0738039034e 0x15242a5807706e6) (w 0xafc0a740999dca 0x1c840a68673114a 0x312456487ad159a 0x277c14d81cb0812))) (q (q (w 0x13a426c8c85116a 0x1f404c84b1172a 0x22dc1b980390106 0x143c0d38cff01ce) (w 0x152c29e854900ee 0x1f3454640779dca 0x26602089cc80fb 0x47a06ac1790345)) (q (w 0x11241c3411f8762 0x1bb20a1c5110eda 0x344165414f8b9a 0x5e619f818f05c6) (w 0x22420c0c47f08c5 0x1e1c00441b39e22 0xab675e88f88437 0x2082160c3bb0811)))) (q (q (q (w 0x231445b886d0a3a 0xcb63f588c285ef 0xd3e2c187750bfd 0x1c21aeca6d1189) (w 0x1afc24443618a3a 0xabc2248a0d14d6 0xec64d887a8870f 0x17bc46043bb94be)) (q (w 0xfb62998d628783 0x2d72231c4970121 0x3cc65f428b8516 0x2fe467f447980f2) (w 0x1a444f6846a892f 0x14864a8849e89d3 0x33fa2a4c82d133a 0x5343d3454b8af6))) (q (q (w 0x153645b889d123a 0x15ca2d0c9a309ad 0x36407745fd95c6 0x125c20d45ff8956) (w 0xc1f1806b1afa 0x1c4c0c6441b834e 0xc24b8cff00d2 0x632307c3f1034e)) (q (w 0x183a02bc05700c2 0x11ac24281a70afa 0x106c6428d2d08ca 0x3cc1e1854c80c3) (w 0x17fc2748061087e 0x20ea20dc0d90956 0x11ae6418885099a 0x6dc0348b250319))))) (q (q (q (q (w 0x13a420d85a108d6 0x3cc6968465090a 0x12ac2ff811b00c2 0x1862ff8bff01b2) (w 0xdd408dc43f0581 0x18425480f3116a 0x3641eb812080c3 0x239448a406180c2)) (q (w 0xd761ae889c831b 0x3b92030c4ab00c1 0x246202bc1a700ae 0x1a32132ce3d04ca) (w 0x27bc6d143d781fa 0x32458d84528837 0xdf43b282c108de 0x8e426b8047011a))) (q (q (w 0x11962de8bb888a7 0x1422235c1090581 0x15ca254c5310ca6 0x2d5a274c531172a) (w 0x372404845358a6a 0x95e12b85728a9b 0x296a2d0cc0b1809 0x3cc030819f0272)) (q (w 0x17fe5ce879c8b7b 0x7a40d68dab0455 0x189e53384668c1f 0x18d6043814b0341) (w 0x1782346c3511c69 0x22d235fc5d3150a 0x1d6c19e46b18d62 0x251410081f28e27)))) (q (q (q (w 0xb9617282ca83e7 0x3a238bcd9b1a71 0x131c2b440e988ae 0x1db60e28ac08eb7) (w 0x2b2a3bacf790935 0x303c17d8e15008e 0x1e7639187590f66 0x6be42a81af1079)) (q (w 0x145426587bb0d81 0xe5c3de88b48f4f 0x270445a439786ea 0x1f3675184f88f77) (w 0x11c0a3801116a9 0x8e426b82c1096e 0x2caa3f5c4491656 0xeac35048278212))) (q (q (w 0x2d922d9c5b30b2a 0x2e14439431b8636 0x13ec0238e0e9077 0x12d454a898309ea) (w 0x144243bc449097a 0x1c0c21486351cbe 0x2296204856910fb 0x1e4218dc31b0c09)) (q (w 0x303c3d980790272 0xd5411689e88c0b 0x23962088900845b 0x239248cc1090471) (w 0x8e40a4808d1db2 0x75c1eb491d89ae 0x2e459f80b687af 0x55438740b98dba))))))) (q (q (q (q (q (q (w 0x2b12387c007000a 0x103c0d0495d86ea 0x1dc679d877092eb 0x8b226ec68909b9) (w 0x34dc523422d8392 0x1a96352882e92ef 0xb7644e82dd10d9 0x1c249893d1525)) (q (w 0x124e7b0869107c6 0x1c9a4e6c0590ddd 0x2222393c079012a 0x6a24efc89d141a) (w 0x69c77289d30cee 0xc00384968cef 0x69c6be49ed8dde 0x27b416c857893df))) (q (q (w 0xb663778095034e 0x22d43e9c7d30471 0x1bbc03c82d913db 0x193c6044a0d8926) (w 0x205c5198a0c9483 0x2ffa398c3e30e62 0x9946d64a0d894e 0x1432132c0950e4e)) (q (w 0x317a393c3e3141a 0x4244d74a0d981e 0x10241608ac90932 0x23dc4434499916a) (w 0x126457f88831072 0xe342068373080a 0x7c4442841906ea 0xb64377809500f2)))) (q (q (q (w 0x1c9c24988b50e62 0x14342858481087e 0x3cc4132440d87c6 0x54c3a28055050a) (w 0x1e40f888850006 0xf8c24987270dde 0x1064655840c80ab 0x1434285848100aa)) (q (w 0x217406a405587c6 0xee479d80f110a2 0xb6403c8cab19d2 0xc09088b50e62) (w 0x1c54986ef0926 0x1434240843f0e4e 0xf8c285853d135a 0x25429e81c10832))) (q (q (w 0xf8c28587310dde 0x225c1dd889481e3 0xd0408483471136 0x16e02d80790472) (w 0x307444189af0ad1 0x16c20c8adf06ea 0x1cc416c86ef00f2 0x143c21f8727116a)) (q (w 0x3c402a850b0902 0x15624983e30a1a 0x1e402a89191121 0x22d439882d90dde) (w 0x317a02ac4930e4e 0x224465389af15fe 0x220c1b9889b080a 0x15420c8375071a))))) (q (q (q (q (w 0xb64377809500f2 0x1c9c24988b50e62 0x142c240850f087e 0x290407883e30a1a) (w 0x1c393850d1526 0xbea02ac9cd07c6 0x3924004405b8562 0x51448e409580aa)) (q (w 0x21c37d40f189ae 0x176c12382228243 0x22120f8c3c91b8a 0x212c6cc42659436) (w 0x102431d847c85b3 0xc2407e868110e2 0xee647282388613 0x32521f1c0971df1))) (q (q (w 0x101604f8003145a 0x69c0d7849513a5 0x25c00c81cb0ac2 0x27c0018d290452) (w 0x1582114c405003e 0x71c1668317035e 0x7a404f80970452 0x8a62028005003e)) (q (w 0x217c42b80b51525 0x8e40d080fb0272 0x10243c681530e46 0x2d60028679035e) (w 0x10541be89db0341 0x227c7bb886e880b 0x58c54983c3080a 0x1c8c3c680b513a6)))) (q (q (q (w 0x22d400281530812 0x1a4434a86970452 0x2d603c8097013e 0x12ec45487130395) (w 0x72a0b1c1e909a2 0x58c150820305fa 0x8c413d8097003e 0x28e217ec1e9016a)) (q (w 0x15d431385311856 0xc04345858d0d2e 0x58c15082fd0d2a 0x2d4118869104f6) (w 0x1400f80970452 0x8240e5401f83d2 0x39ea05ac281059a 0x22ec46188c50cb6))) (q (q (w 0x58e30488110c2a 0x299434b86950d22 0xc4c18a82e705d6 0xc69880b50606) (w 0x280a114c1e9000a 0x2efc1a58087061a 0x23141d988550656 0x22d444e88b3144a)) (q (w 0x102456481530e0a 0x17941e181631186 0x10d41ed8a650c32 0x1a441518acf05c2) (w 0xc043458a2d0d2e 0x2c6ca82290d2a 0xa8416782830426 0x25140018d31016a)))))) (q (q (q (q (q (w 0x7a400f8281000a 0x2c401687068453 0x2a9c1b6839d0056 0x34c405a82a101de) (w 0x1a5414080050006 0x251434b8a2d0d16 0x2c611481e9003e 0x18842248dbf1c19)) (q (w 0x2b243d68375121a 0x1824204802b0fea 0x143c4c785ed0062 0x2c43038aa10da6) (w 0x1a4456782e1116a 0xa14180868b0d2e 0x34c405a82a1038e 0x1a5414080050006))) (q (q (w 0x7a400f89450452 0x227467a886c8063 0x28d42a384090f5a 0x1a440b185630d72) (w 0xc4c18a8697116a 0x2d434a80310606 0x7c4a280031a62 0xaa018c00503d2)) (q (w 0x15ec6cf83bd076a 0x69c1f185608163 0x251434586970162 0x58e0f4801f0062) (w 0x107c61e85e314e5 0x19e44e985608453 0x1a2c11483e302c6 0xa0c01889450d2a)))) (q (q (q (w 0x2d920b1c01f03d2 0x2e6453942298a62 0xa0c2b98a010bc6 0x58c34b868b0d2a) (w 0xc434881e9003e 0xc041718034859b 0xd60f48313154a 0x14cc01a81bf0161)) (q (w 0x58c4a482cd102e 0xf8c348868b0d2e 0x34c400280b50062 0x7a400f8003128a) (w 0x12c474c883c8063 0x2ab43b28f6d10da 0x3bc45986951176 0x22d40028003113a))) (q (q (w 0xdf45df8ed2806b 0x1c8c01a40b18662 0xc408c80f302a6 0xd60f4801f128a) (w 0x289442a87b11185 0x6a474684210d2a 0x9c0798035034e 0xc408c88b50226)) (q (w 0xf34619401f803e 0xd614b88be8063 0x4da05ac18101c1 0x22070c31d09c2) (w 0x69c05b849100d2 0x33fc049880b1e82 0x17bc25640938ac6 0x44e09c84c881df))))) (q (q (q (q (w 0x230208cc50f14d5 0x13cc61641378496 0x6060e6893282c7 0x49e1be81270811) (w 0xb361ad8b710c19 0x105207ac0f50df1 0x2272175c08d0702 0x26d217ec8b7029a)) (q (w 0x18d472f88a50982 0x33fa186c4090e06 0xa4c67f4313851e 0x45401682e8862b) (w 0xe7641088c2863b 0x34ba049c2970125 0x30121d9c4d9022a 0xe4c10743bd87ba))) (q (q (w 0x1bc03683730396 0x82434b831e841f 0xc7409a80bb0d12 0x152c08a81a7005a) (w 0x8f60d3823d034e 0x15f463981850765 0x4bc076820e830b 0x33fc016831d026a)) (q (w 0x8f41948115030a 0x4560d3881d034e 0x1a5c45d89a91111 0x25c14288850d26) (w 0x1bc05980bb00f2 0x248c7728cff005a 0x45608a81a709aa 0x6a4097c565035d)))) (q (q (q (w 0x45608a818581ce 0x22f40c8834702e1 0x69c0348d5502b6 0x141a0adccff1dca) (w 0x22107c45f02ae 0x3b9408a820f1aa6 0x26a434988ba841f 0x2ec4428079050a)) (q (w 0x1a40d380930166 0xe477281150012 0x22e467b8cff01ce 0x1a5c44440939166) (w 0x1545dc8093047b 0x3b9408a8009041e 0x2ee449188228127 0x14ec049811101ca))) (q (q (w 0x33fc77280e7041e 0x26604c88c48127 0x83e772845f02ae 0x3b406ec0dd06e5) (w 0x1a402b805d07ba 0x83c46280090a7a 0x3b940738115034e 0x37202bc09319fe)) (q (w 0x1a402e83dd0a6e 0x33fc77280e7034e 0x2ee401c8aec81bb 0xb8412d420f8a76) (w 0x117c58c820f031e 0x69c06e800901ca 0x33fc77280e7022a 0x24c02b897b0d72)))))))) (q (q (q (q (q (q (q (w 0x2ea202bc1151dca 0x4bc02b8533034e 0x15e02b854300ae 0x69c0d78f0b19fd) (w 0x37636c88848127 0x37a2097c09b1109 0x83e04d8a731b42 0x222416f81131631)) (q (w 0xaac098869708ae 0x2463c80eb06e6 0x37d45cf8a191e66 0xa0414182930426) (w 0x22747728115034e 0x27540e680930136 0x10841ba820f117e 0x20b43e7809b083e))) (q (q (w 0x355c45d88c30126 0x75c66a82aa8227 0x4c418186971112 0x125c098c11101ca) (w 0x1d647728115034e 0x83e44288bb02a6 0x4c644281a70261 0x22f41428b530479)) (q (w 0x240348f67016e 0x44c442820f0262 0x69c0a987450eb2 0x22747728093022a) (w 0x22089cd571176 0xdb401c8f0715da 0x69c6ab8ee50226 0x33b2089c093022a)))) (q (q (q (w 0x1d042cd82130afe 0x25045f3807906ea 0x4c60eb882d0f9e 0x22f45a98f251415) (w 0x1a5c44481d70262 0x69c44281530e8a 0xdcc03788bb113a 0x3b9404984d9099e)) (q (w 0x22fa098c11309aa 0xd6c15588c513ca 0xa5c189816b0396 0x29e445e83c3006e) (w 0x31e448f80b3016e 0x69c03281310136 0x230c45d84b100ae 0x1364267837300de))) (q (q (w 0x44c26a8ee50126 0x39c2b281a880cb 0x612032c09300ca 0x10f445c409389d6) (w 0x245cf8cc2816f 0x17b42f28a5707be 0x69c73d8303016e 0x3b942c68185022a)) (q (w 0x15c3048811116e 0x230c32d80651176 0x93c53941138126 0x17b42c68113117e) (w 0x230c03288c5016e 0x44e0498057116e 0x190419185511171 0x1f4445e858102ce))))) (q (q (q (q (w 0x230c32d87a91412 0xa5c14c8dba8263 0x24dc2d588bf0c66 0x163408984b10d42) (w 0x4c42f6865b19fe 0x204446288c3016e 0x19445988bb0c12 0x24c44e8057116e)) (q (w 0x1940498cf08227 0xdbc5394131917e 0xf242ed85ed10e6 0x253c66588bd0b02) (w 0x1f4445b858d00ee 0x4c445988bb0f52 0x19402b80930226 0x1e44d4888480af))) (q (q (w 0x2ec05982850d5a 0x19603480eb0256 0x15e34480570555 0x15a089c65b0d41) (w 0x1c3444240578d26 0x4c635688848257 0x4d20b5c2971109 0x19401b80bb0412)) (q (w 0xd440c540659176 0x56478140eb81d6 0x1b41aa879b0012 0x39c02b8115034e) (w 0x15a036ccff1dca 0xa6c67d41358682 0x22dc2f680b6830b 0x5c445e83bd122e)))) (q (q (q (w 0x248c4618185117e 0xaac0d384d909b6 0x1b40e5803702b2 0x23141a38cff01ce) (w 0x62e772805706b2 0x245c2f683b10d85 0x82632d8171117a 0x824107c6891185)) (q (w 0xdc0c288bf0556 0x33fc03681cb01ce 0x2f4a0c2c1a71dca 0x6144624117822e) (w 0x384287839c830b 0x39c01b81a7127e 0xe4403240e199fe 0x38407683731112))) (q (q (w 0x62c0c288c5022e 0x72c09a834706b2 0x3ac67f82ab00da 0x15c0738ee502b2) (w 0x145445c4065834e 0xaac0ad8821116e 0x19401d820f117e 0x384076818706e6)) (q (w 0xd64462818b030a 0xaac67f8135068e 0x56407581cb000e 0x69c02b80e71dca) (w 0x72c01b8f0f00da 0x15c0d3815901d6 0x1b467f8ee501ce 0xdc2788ada800f)))))) (q (q (q (q (q (w 0x240aa80eb0396 0x15c08a81a7000e 0x1b467f8ee501ce 0x72c15e80e8800f) (w 0x394411803706e6 0x248c57681550222 0x1c034806f0012 0x39c7728cff00da)) (q (w 0x24c02b8115034e 0x15ac12486c6800f 0x199c3bb86250386 0x1a8421b86650866) (w 0x1fd44088307060a 0x1ea430489351362 0x1e0c1e940378972 0x19c1b5403b8de6))) (q (q (w 0xc444d9875d0696 0xb5c16d86c480af 0x12cc321405780ae 0x231a032c4430cc2) (w 0x23463740678272 0x1be28b856880db 0x24ca049c14709ad 0x1782070c00f0022)) (q (w 0xbea074c04d009e 0x7ec7bd40eb855e 0x446113888481db 0x221208aca491109) (w 0x26ec44241178402 0xbf453588b6826b 0x2fe05f88b882b7 0x22120c2c6051109)))) (q (q (q (w 0x1d9445d41878f22 0xddc46a418b9166 0x8064778909122a 0x352437d8da9023d) (w 0x82607481a0823f 0x4402383f90ee9 0x8e42b48ac90752 0x1024480820f89ae)) (q (w 0x92659588e7044f 0x232c24e820f0811 0x83e20487651592 0x83e10783b91199) (w 0x50a127c0111b1d 0x15a45648b390752 0x2cac48341438812 0xa062e3888484b7))) (q (q (w 0x21c0d0804f024d 0xfe42148b1f015e 0x15a40838723133a 0xa0e3b28153105a) (w 0x239a16fcd4d1109 0x52454642e19242 0x77439a86f1010e 0xabc3a782fb060e)) (q (w 0x237a189c1530eb2 0x554346431d933a 0x3ae08480ea863f 0xca64498ebf1089) (w 0x1d421adc43b1b1d 0x50c3f589f3161a 0xa46148858886d7 0xe4647485190fd5))))) (q (q (q (q (w 0x2ba1c9c7771c39 0x308c458439d8866 0x223a1d8c8f11136 0xcc21d9c89506ee) (w 0x4642be43b98212 0x2ce416084b1032e 0x11242048ac9034e 0xdac59689548233)) (q (w 0x1eb4448888715aa 0x1fac17041978812 0x1c0c0cb81090f66 0x1ad20cbc8b50812) (w 0x28a444c42e18f66 0xa3c3b6436b9126 0xef62d68036851f 0x23520cac1c10329))) (q (q (w 0x23521e6c42d138e 0x22121e9c90308a6 0x18dc3f9427f84fe 0x1c0c0d088b9116e) (w 0x3b943d484091372 0x3be404043db9346 0x3764470408180f2 0x143c535882887bb)) (q (w 0xf76301862b07ba 0xbf41ee82e11051 0x1c0c3d489b90816 0xf7e1ed86950812) (w 0x1fcc28a887d1135 0x102438181a109ae 0x26e41ef82fd1172 0xf7e45b86950f52)))) (q (q (q (w 0x2dc3e3823b069d 0x22f41e283dd118a 0x11240a686b309f6 0x22d445b889d1186) (w 0x186c2c883df000e 0x1ea44dc876107b6 0x221417e851a816f 0x39d4462434f816e)) (q (w 0x1f2c2c187c712de 0x41c28788bd0df6 0x173c6df86b31056 0x227446184490826) (w 0x16441a78007116a 0x2b2438187a91372 0x22dc05b88850812 0xf240a740b7930e))) (q (q (w 0x1c0c31a8895136a 0x181c23d414f8812 0x253434a88890ac2 0xd3e44e80b70816) (w 0x11ec1ae89611ee5 0x22242b089df006a 0x253428d88850d2a 0x186c44e814d069e)) (q (w 0xd3e05b85630816 0x2b2428784b10e41 0x10242bc857b1372 0x69c00388b50f52) (w 0x261c05b834f078b 0x4240bf40b7916e 0x308452a89be869f 0x180c34981970676))))))) (q (q (q (q (q (q (w 0xf6e34a80b70b22 0xf762c88693032d 0x22241cb833b160d 0x22cc1ee82570962) (w 0xf6e05b869507b6 0x308c43586791add 0xec44448b6315d6 0x1a4c45a81970892)) (q (w 0x10244dc87031592 0x16441ed86950f52 0x3a443a54197816e 0xf6e1ff8b068763) (w 0x20820cbc197130d 0x65c45b43dd8a1e 0xf7e33c8c46832f 0x106403c83751f45))) (q (q (w 0x1b2c7d583c3083e 0x112417e889d1186 0x42405b88b3116e 0x1c45a86951112) (w 0x2f0c20040b7832e 0x261a0cbc09b052e 0x42441440b7816e 0x253434a888907ff)) (q (w 0x6d2200c89d116e 0x41c00087250862 0x10b4224882b0b9e 0x1eb40a987230826) (w 0x10245648007116a 0x42458e83128003 0x94400086951112 0x1c8c56487ad0826)))) (q (q (q (w 0x164445981530812 0x22d4224889d05fa 0xd340b688b7000e 0x247c67f40018802) (w 0x26341c388c4836b 0xf0c0da891f035e 0x1b2c03e8fab110a 0x434a88890212)) (q (w 0x10040d38007116a 0xbf444e88c3117e 0x64c380b7116e 0x215203ec3971825) (w 0x42411340b78dd2 0x222434988b50972 0x6d645c88c30d2a 0xf845a58c0b102d))) (q (q (w 0x215472688c4844f 0xe244b780fb0cb6 0x31bc3e5877f0b06 0xf0c43c83a9002a) (w 0x1e34284850b087e 0xb7420481390a66 0x164468589e70a36 0x22740da80010ba6)) (q (w 0x1d9a07dc8b31186 0x14cc298896306ba 0xe262b184ef0a1e 0x8e40a2808d0625) (w 0x1a4c45a810909ae 0x164407d86951112 0x261c45988c3113a 0x3ee00081b5044e))))) (q (q (q (q (w 0xb0424d84b51625 0x5240a28509087e 0x2b24381848f0272 0xb409441b58812) (w 0x25449680610253 0xf846058bb91256 0xea62998e62844f 0x277407984430935)) (q (w 0x102424a881f1592 0x10b40f381cb0c12 0x27720f3c65b0972 0x100632d8609103e) (w 0x222408482af00ca 0x231445f808303ce 0x14f421683a70072 0x39c0d3850f1772))) (q (q (w 0x1c45a88b919fe 0x148c20041e79166 0x72a1b4c36506d2 0x10065b28dd91dda) (w 0xdfc22681b50625 0x12e43de848906d2 0x231432d82af0212 0x186c34a88890802)) (q (w 0x33fc00388b50b22 0xd340f388b31172 0x174c07d889d1186 0x89c45c8d390002) (w 0xd3400381a70002 0x261c07d8cff01ce 0x6d44f7834c836b 0x3c207dc0fb0002)))) (q (q (q (w 0xf3448740f18212 0x271c41441b5938e 0x12e457541e78a1e 0x1a4c54b88b5087e) (w 0x13042ea42278a72 0xda621284290ef2 0x1a8c66a81f900e9 0x7541b487370dfa)) (q (w 0x1d6157865b14fe 0x2b2400081e7044d 0x222403a88c50812 0x207c41687530d2a) (w 0x22cc30487b91022 0x3ec44e88c3117a 0x1d645c8d390b22 0x2adc0ea81390131))) (q (q (w 0x10fc226837f0626 0xabc0848aeb0f7a 0x1c45a84091592 0x26434a88888133) (w 0x1d400388b50972 0x230c45e88b91166 0x3ec0008591113a 0x32ac2df81ee80eb)) (q (w 0x55c66e845b06e6 0x12e403e8c0e8133 0x54c3918693116a 0x222445c88c300ea) (w 0x26629c809880fb 0x22120abc69500f9 0xabc462819703aa 0x2434a88890132)))))) (q (q (q (q (q (w 0x69c7728cff1c86 0x1d402a858f02ae 0x3ec45e889d0002 0x268429e8b0a8133) (w 0xdc35088c50cb2 0x3b940e685a90b56 0x222403e839701d6 0x12e43ac88110d2a)) (q (w 0x1a4c45a81530c12 0x230c45c8099117e 0x42c78075113a 0x68a01bc98701f6) (w 0x19c26b4075820a 0x8e403684d680cf 0x41407f86fa80db 0x2eb440b406d80da))) (q (q (w 0x11ec431407d95ae 0x2ab443640999112 0x26408487030cf2 0xdc34988b50812) (w 0x1a54444889d055e 0xc9c5464157930e 0xfd40ee85df001e 0x3ac37a85270e66)) (q (w 0x1d4c18384710f6a 0x1b8c2448a430dfa 0xd241a5882d10e2 0x196c0098e110bde) (w 0x22fc19682af02da 0x230c45e834d118a 0x16444ca807d113a 0x158c07d800109de)))) (q (q (q (w 0x22d408481a7006e 0x1a540ab8889000e 0x4c6be83f08027 0x401b8157034e) (w 0x176c2e682368003 0x25344aa800d0bc2 0x4e2ed8af307fa 0x1f2201bce611109)) (q (w 0xa0c45a407d887e 0x130426289dc82af 0x182440f85150f8a 0x8642fb85dc832f) (w 0x2dfc21083e883ab 0x3bf436b827709d2 0x77611986031852 0x270a099caa50265))) (q (q (w 0x1a3c45b41e78a72 0x143c41e8af31a3a 0x186c61486d7006a 0x7be4b583c30c06) (w 0x30a443682951e45 0x7bc1a389fb027e 0x28f45118e570426 0x10243d6889d0b1a)) (q (w 0x2a1c45a41ef8002 0x89e46083270d2e 0x2e24113824d0fe1 0x227442a8cdb0eb6) (w 0x1f4420487031186 0x20b43e78af10f52 0x89e16b80011176 0x90c26b8e931b69))))) (q (q (q (q (w 0x176c4608051064e 0xb5c41687cf15e2 0x93427187f08467 0xb5c11381230466) (w 0x2bc43d487d1113a 0x445d882d0f9e 0x1a5c0ab88b2844f 0xbf20abc8bb08c6)) (q (w 0xa0e35f8139175e 0x55c442821d1532 0x336c263875b0a1e 0x230c44e800110aa) (w 0x1a5c5734313917a 0x15a44e3869d116a 0xd2630487b9113a 0xdfe09c850b05f9))) (q (q (w 0xdfc4ef87850121 0x22141e183490a1e 0x1f4444e8d670bb6 0x22f454283030f52) (w 0x91c141823a879b 0xaa40864283913a 0x2e2414187f10cbe 0xc4c1e683490a1e)) (q (w 0x2a1445e8af1044e 0x22ec461889d03de 0x20b43e7861b118a 0x1ea43e881530e0a) (w 0xa540e542278002 0x27ec17e82291852 0x25ac10981dd068e 0x163451e8a231cae)))) (q (q (q (w 0x3d20eec89d0002 0x90c26b81c301ee 0x23041198051064e 0x20b43e78af10bb6) (w 0x258c36b40f585ae 0xff41fb8af301ef 0x3d42f6824d0fe2 0x1eb4462834705ae)) (q (w 0x2bc43d487d10812 0xdfa114c82d0f9e 0xcba119c2fd0a62 0x135c4c080c30552) (w 0x8cc03e80408627 0xc4c197c13905fa 0x2a1445e8af10452 0x227411388b903ba))) (q (q (w 0x1f3c30d88c51176 0x1ea43e8882d13d6 0x77445c42278002 0x3d8c35341dd83de) (w 0x70c60685b51112 0x3432f80c50df2 0x135c0d0810d0c8a 0x14419382430646)) (q (w 0x22ec44e85db1182 0x102438186091022 0x1f4441689eb0f9e 0x7be45e8a850f52) (w 0x2cc4436853d10e5 0x227409c82fd027e 0x31dc2608b448453 0xd262b484e3075e))))))))) (q (q (q (q (q (q (q (q (w 0x7bc2f6824d1ad2 0x1f44462861b068e 0x7be45e8a850f52 0x1a5c4448e5f0e9d) (w 0xebc26088b5136a 0x1ee42b489c709c6 0x227441687530c12 0x1ea43e885db00a2)) (q (w 0x55a028c8bb1182 0x143c1bf89df1a3e 0x176c44283c300a2 0x1ea43e8889d1ace) (w 0x21b2028c8bd150a 0xa0c17e813f0a7a 0x21ca0abc89d0476 0x53409f852908da))) (q (q (w 0x8ee28788c5113a 0x68400682b3046d 0x8ec26b89fb1302 0x2e2430087ef0f2e) (w 0x1442f681570692 0x186c461889d03de 0x54c38284090e06 0x2a1411387a90fa2)) (q (w 0x23140ee88bd0002 0x299458b88b280a3 0x43403c8659083e 0xf0c19383230342) (w 0x1c0c45d85db1182 0x2a143d487d10812 0x23120abc347117a 0x107c1f340f781ee)))) (q (q (q (w 0x13bc00983c30bae 0x8a40d0807901ee 0x22741a381570bda 0x10243d687030c36) (w 0x454287a90fa2 0x22e446281dd117a 0xcbc44e401380a2 0x1ea43e8882d13d6)) (q (w 0x16d465682d882af 0xc4c442821300f2 0x55c54c89fb0342 0x22f402888b90026) (w 0x102438181dd150a 0x445d88c3113a 0x255445b4013918a 0x1462108a6300f2))) (q (q (w 0x1f3c461873d06ea 0x246a0abc8b3105a 0x77617e8d9b0136 0x22dc17e861d1251) (w 0x179c1e183e10426 0x10243d6889d0bca 0x275476481a083df 0x14441e837503ba)) (q (w 0x7bc2f68d590876 0x22e421688b302ae 0x230c45f889d0b1a 0x1c0c30487f51176) (w 0x4c41687cf0812 0x6ec16e41578002 0x10c42088557107a 0xdd402888b3144a))))) (q (q (q (q (w 0x22fc00088c5113a 0x3b1a028c1570026 0x102438181a100f2 0x345a113c1cd050a) (w 0x8cc43683e1074a 0x275411382fd027e 0x22fc44e8d5900a2 0x18243fa88bb1186)) (q (w 0x4009882d0f9e 0x21ca028c8c502ae 0x10429886d10906 0x1e02113c13905fa) (w 0x111402583f71646 0x263c52e8af3074e 0x231407b86d70a1e 0x17b42b184090f5a))) (q (q (w 0x27ec10985e68453 0x6840068229068e 0x1442f6822709ae 0x22742c685d302ae) (w 0x42048703118a 0x337403e837e80a3 0xbf409f886d0a7a 0x20b44f5889d0272)) (q (w 0x8f203ec7a90fa2 0x22cc5128429061a 0x874110835a82af 0x102c75186bf0b9a) (w 0x22f4271889d02ae 0x5c1ba87a90fa2 0x22ec2d68a850b2e 0x55e03c882d0f9e)))) (q (q (q (w 0x88603c8ea30d7d 0x154110821d04c9 0x22740ab88b719de 0x165c0e6873d06ea) (w 0x1f3c45d88bf0b5a 0x68403c84d7105a 0x231454288bd00fa 0xda0abc4090e06)) (q (w 0x35646b388c1050a 0x1a5c23d814e806f 0xde42ac860708e2 0x22cc512856114a2) (w 0x1ea43e884e30f5a 0x22ec2d68597002e 0x135c204882d0f9e 0x22dc54288bd00fa))) (q (q (w 0x68403c83750842 0x2a14204870300fa 0x2bc43514017917a 0x1b441a386590626) (w 0x5c277853101ee 0x55c45c80370bda 0x73403e81a100f2 0x2a1445e873d0b2e)) (q (w 0x1c0c3e787d100a2 0x1ea42d687f51022 0x22fc3048409105a 0x230c44e88c50026) (w 0x1422009c0011176 0x190421f832507ba 0x20b44f5865b12de 0xe6c28440178272)))))) (q (q (q (q (q (w 0x1b84361850f064a 0x222201bc1390cb6 0x1bec036800b02d2 0x17b40f788b306d2) (w 0x5240a28017006e 0x4c461889d0b1a 0x27ac304881f0f72 0x175200bc001105a)) (q (w 0x15347b188b30242 0x190406282af1112 0x1ee432d889d12de 0x3441689eb0c12) (w 0x1b637e823c80a3 0x12e426288b51c5e 0xd2c55786a30d42 0x1b0c4ad85230a3e))) (q (q (w 0x204432d889d0dc2 0x1bea07bc609103e 0x24a41b480870566 0x179c0f782131166) (w 0x3402880f70bda 0x22dc00b84d70342 0x22ec44e858d032e 0x1ee446180130cb6)) (q (w 0x420487030c12 0x22d200bc61b0ba6 0x10fc42a82510986 0xdc28481b90bda) (w 0x4fc1c4857910da 0x230c44e813905fa 0x10245648609103e 0x146000882d13d6)))) (q (q (q (w 0x11ec5438f611111 0x206c436867910aa 0x182440f889d116e 0x135c0a987050f5a) (w 0x2c82090c4090e06 0xa5c58a862f06ba 0x342c5808885107a 0x366c0d086b91166)) (q (w 0x68403c81210712 0x196c00b88b900a2 0x182440f88c30026 0x1de200bc4090e06) (w 0x131445a85fb00da 0x249407b84330982 0x24dc30488111cf6 0x196c00088bb117e))) (q (q (w 0x15f2028c8c30026 0x17ec185885512c2 0xe2443680370bf2 0x207c44e82fd027e) (w 0x12c441689eb0c12 0x25842bd40379172 0x227445b881b10da 0x1c143d68609103e)) (q (w 0x1b620488b902a6 0x22cc5808e711079 0x215403683891b36 0x135c0d0812500f2) (w 0x12c402888b9006e 0x5c45f89371cf6 0x230c009865b1176 0x1c0c304881f1022))))) (q (q (q (q (w 0x2aba00bc0010812 0x3d8c2b786a10a3e 0x1ee445d80f70bea 0x207c32d8a7f1022) (w 0xde44e82a90c12 0xc9441084710c3d 0x3d82028c14d027e 0x368a036c8b70f8e)) (q (w 0x3b8c14b8de91a36 0x342c5808885107a 0x30c40d080791166 0x68403c86b900da) (w 0x22f4573803700a2 0x20b43e788110b66 0x434542896f1176 0x182440f865b002e))) (q (q (w 0x1c0c44e88c30026 0x3d201bc0010812 0x22fc1968e7b0bde 0x5c54288bd006e) (w 0x18243d488110fa2 0x1ae400088bb113a 0x4e46180130cb6 0x319a00bc39f06e5)) (q (w 0x2ca444240378f66 0x12e41b5889680a3 0x3d674b888480db 0x221207bc1090bb1) (w 0x33840e84097812e 0xfcc027803a8243 0x72a01dc107082a 0x1a44444404f906e)))) (q (q (q (w 0x1a441a78888824b 0x4c44e88b7129a 0x55e0848124829f 0x19a092c7b30249) (w 0xaac45a84b902ae 0x65e009814f1186 0x4fc284853310d9 0x55c22941b98272)) (q (w 0x22ec45982ab116a 0x258400b415789de 0x944285885507aa 0x21b421f84590a66) (w 0x22e409c813f0372 0x55c15588b5024a 0x10243818ac9032e 0x4c44e88c3029e))) (q (q (w 0x41c43b40138002 0x20c41be84130662 0x10243d68ac90e06 0x23541be8118802f) (w 0x1c45a890311de 0x4962cc82f28233 0x21c3b284bd1545 0x13ec093819b011a)) (q (w 0xfe4043c007116a 0x14aa09fc5590792 0x41c08f414f92ce 0x1eb409f87650796) (w 0x112c41687cf0812 0x22ca08fc007116a 0x13e41e1811f17da 0x15ec28784b114ba))))))) (q (q (q (q (q (q (w 0xfc40d382f3162a 0x55e00384090f5a 0x150a094c1290011 0x47c04341979afa) (w 0x12e400b8425163e 0x1eb45648007116a 0xe3c0b440878812 0xd4318411f9172)) (q (w 0x16b404288bf110a 0x144c4b28be90b56 0xe0c22087cd0a2a 0x2bac03c837506f6) (w 0x42418e8a8d0f7a 0x21c459811f1112 0x20b44088ac90f5a 0x22dc17e86090812))) (q (q (w 0x12e467f80011176 0x1c45a88c31172 0x309410840358026 0xc5c0f28bd30916) (w 0x12540e580330536 0x5a469c802d0106 0x1d943de80f31112 0x33fc07388bb034e)) (q (w 0x22d446188b90972 0xce0038a251166 0x14f46ec8ab3009d 0x4019834c8107) (w 0x36e444240878026 0x1e40eb8a0a8337 0x36e421088bd110a 0x1ef43a2837514c6)))) (q (q (q (w 0x33fc45d889d02a6 0x22d446188b90972 0x47c4448035000e 0xd60008013010e) (w 0x56a043ca850e79 0x1c01a88b5080e 0xbf446181570026 0x4c45b80351176)) (q (w 0xd3401a89ef0002 0x23403a40018026 0x171c30881ca8027 0x1d63458000806b) (w 0x208fcf3b0001 0x132c51041578d12 0x74625c806682b7 0x321a0f2c3750f6d))) (q (q (w 0x11420f7c4231916 0x846322864108e6 0x1b8c155865b11b9 0x23a448288ff0a2a) (w 0x8e400889d48443 0x20b43e7810503b6 0x89e4d7836a8023 0x8a64f38e0505f5)) (q (w 0x8ce00383bd1169 0xbea04dc09b0d51 0x20b43a982391b4e 0x11bc2388568846f) (w 0x70c16d848908a2 0x26a466a821503f6 0x8442c181d70e82 0x31bc37c87cb0f2a))))) (q (q (q (q (w 0x5341578105033a 0x27ac3a981450292 0x246c4fb4149905a 0x856442822905f6) (w 0x1d4c10a81090291 0x22142e9814d105a 0x2dba0a4c2af0b1a 0x856084810501fe)) (q (w 0x22c15882a71409 0x20b43a9823905f6 0xbec56582f88453 0x8ee02381d70116) (w 0x13412086f90855 0x4140ce87411352 0x8ec0d1404d81fe 0x8ee3918759033e))) (q (q (w 0x229c4518331113d 0x99622c8508847b 0x2442125c24b0fbd 0x2c1415684b902b6) (w 0x92c6b3415b836a 0x1e8c3ac83d6836b 0x1d1c41a842e8497 0x10fc6f985e08507)) (q (w 0xa5e41689eb0c8a 0x1b3214dc4bf0611 0x3f411e42a98b5a 0x1d0c74340fd90a6) (w 0x15cc2e28aa8847b 0x2212156c2c71e8e 0x8c444241df83be 0x7a60f488848463)))) (q (q (q (w 0x221204fc09f1109 0x78444241ed83da 0x28613180a083c3 0x221213dc27b1109) (w 0x8bc4424295852a 0x9e613c8884845f 0x2212052c2630149 0x78c442427784ee)) (q (w 0xa4e149888483c7 0x221213ac2751109 0x31e444242b39496 0xb666438884858f) (w 0x221216eccb11109 0x256444243099936 0xc361318b8c8617 0x2212189cca31109))) (q (q (w 0x343c44243179a66 0xc9659d88848647 0x2212101c2031109 0x25144424327992a) (w 0xd266f48884865f 0x22121a5c9b71109 0x380c442434f9c56 0xa7e131829e86bb)) (q (w 0x22121b4cdfd1109 0x3b2c44243799bf6 0xdfe76d888486f7 0x246a1c4c2630ff9) (w 0x12ec442439b84c6 0xe964fc8884873f 0x22121d3c26310c1 0x8ac44241ad835a)))))) (q (q (q (q (q (w 0xf2e39688848457 0x27fa1e6ca4f1109 0x31fc44243dd84c6 0xfce1318f1687d3) (w 0x2fd21fbce6b1109 0x242c44243f984c6 0x10165fb88848803 0x2212203cc811109)) (q (w 0x25dc442440d98d2 0x17e131805e8823 0x221220acbe31109 0x2014442442b8cde) (w 0x11066f38884885f 0x2212229c7711109 0x188c44244578fee 0x11b64d5888488c7))) (q (q (w 0x2212237c8a91109 0x294c44244718dfe 0x1206540888488fb 0x2212241cb271109) (w 0x353c442448b9ca2 0x124e35288848923 0x221224ac5e91109 0x274442430f861e)) (q (w 0x12662ba8884813b 0x221225dccb51109 0x9444244bd9d86 0x12fe3978884804b) (w 0x2212261c78f1109 0x1aa444244cf8f0e 0x136654e888489a3 0x221226dc82f1109)))) (q (q (q (w 0x38ec44241eb83d6 0xa46148888489c7 0x221210dc21b1109 0x1e8444240ad815a) (w 0x13ae307888489d3 0x22120f9c1f31109 0x19dc44244f19abe 0xc5618a88848a0f)) (q (w 0x22121f1c3e31109 0x98c0a4401f803e 0x26e04d88848293 0x221211bc2371109) (w 0x7bc44240818102 0x98e147888483df 0x22d201ac0351109 0x97416e428f800e))) (q (q (w 0x144e33c83f085bb 0x153a05bca25016d 0x15e457e8a2f16b6 0x38fc17e45178af6) (w 0x1c8c7b587b3181e 0x34e428fc00102a6 0xb5c4d945239172 0x7dc4ef84c90486)) (q (w 0x16343a780eb03ba 0x227434d82f11e76 0x42400081530eb2 0xa3c67f89d719de) (w 0x77645c88bf0a46 0x90c11280c31a19 0xbd417c8049001a 0x75c4d4894719aa))))) (q (q (q (q (w 0xbf421f81b885af 0x1c8c08487b30582 0x28940dcc89d02a6 0x40ee8689116a) (w 0x3c72542fd8a3e 0x3e60780eb0f66 0x7740008abb05f9 0xbf6303883c83bb)) (q (w 0x252264c7c11ed5 0x149e1f08dc9166a 0xbc445981490a35 0x22dc0a683868293) (w 0x33f20a6c8c5051e 0x2274003814d12ae 0x148e291858d03ba 0x147c4598eaf14e1))) (q (q (w 0xabc2918f5910da 0x1c140ee88c5113a 0xd320eec00102a6 0x148c0ee81a71d1a) (w 0x151456b41dd8002 0x77479d434d834e 0x2ad43ff41dd8002 0x9dc31845238816)) (q (w 0xf0c2f684a48a53 0x26a252c5eb0bce 0x14ae67f809b82d6 0x362a0a6c14d1139) (w 0xe6c0a64537805a 0x147c295858d0a46 0x3cec17881dd0002 0x156c204414d8002)))) (q (q (q (w 0x69c003823c8737 0x40ee814d0a3e 0x22e407888b2829b 0x444e8689116a) (w 0x7dc02b40f1829a 0x1f040328567096e 0x22e408487bd01d6 0x207c0738123051e)) (q (w 0xabc0a987590c12 0xdf40b58c29118a 0x22ec44e8cff1166 0x434d80f1051e) (w 0x479d814d03ba 0x15c0a488b880af 0x2af2032c14d113a 0x1f742dd836506ce))) (q (q (w 0x40c0ff810b0df6 0x2246d28cd505f6 0x22e445982af03ae 0x54c3ac889d1176) (w 0x194147882d0f9e 0x15c0ee861b0d36 0x479d8001029a 0x289445a81b900af)) (q (w 0x3f2032c14d02ae 0x5340008e8b12e2 0x19414781a700ae 0x22dc70383868113) (w 0x2244628e8b1d1a 0xc6c14784091592 0x15c03281a71d16 0x5340ee858d0002)))))))) (q (q (q (q (q (q (w 0x50a02bc0011e76 0x230c45c88b70972 0x22607d805680cb 0x2a4a078c4651c91) (w 0x302c4d640fb87c2 0x1a1c02b40fd812a 0x4bc13f40578112 0x40e1a685068113)) (q (w 0x42e21d812f1079 0x1eca0a4c36f0a69 0x1c8c45e8a8500fa 0x26ca03ec05702a6) (w 0x1d6407587c103ee 0x198c157828f02a6 0x536081800081d7 0x11340fc81db1405))) (q (q (w 0x191433189330b2a 0x2b9c51281d50062 0x231445988bd150a 0x1f443e782f11176) (w 0x20b44f582af0f52 0x55e16a896e8063 0x6e64d089ad16ad 0x63c24280e508cd)) (q (w 0x22e20c7c53d19ba 0x75c0da41db924a 0x22f445d8a85043a 0x20b43d487d10f9e) (w 0x403e8f6a836b 0x2304126832a80fb 0x2bc4404872b0432 0x22ec54282db0cda)))) (q (q (q (w 0x54c38288bd021a 0x77641689eb0f9e 0x1a1c000807d1e75 0x1d643e0407d8002) (w 0xabc03e828f02a6 0x227415781dd113a 0x15c000869b0d72 0x434380011e76)) (q (w 0xdb42438bba80fb 0x230c7cf810c83bb 0x1c8c03d820883ef 0xabc264407b82a6) (w 0x135c0a2845083f3 0x70c07c880d0f26 0x7e457889b3001e 0x198433181d50c8a))) (q (q (w 0x43445d8a85118a 0x54c3ac8723117a 0x1a6c3d487d10f9e 0x3e41689eb055e) (w 0x15c03e8001113a 0x1f9c35e8d66828b 0x22f40868a85036a 0x227415787a90fa2)) (q (w 0x190432d80ea836b 0x39c2c0812303aa 0x51445e88c51176 0x1ea43e8882d13d6) (w 0x2274157805700fa 0x1a2401888b481d7 0xc40a6800e8063 0x3ac44e82af03ee))))) (q (q (q (q (w 0x6d2007c05700fa 0x3e08f800f00ae 0x107c1ba8bcd1835 0x2b7c60e40318842) (w 0x1f60b58f7280af 0x22240008687001d 0x2a1454f400180ea 0x3e45f88bd118a)) (q (w 0x6a203ac3710291 0x3ae0d38e95131a 0x204a07ec3e101f9 0x306c20f411f869a) (w 0x51621a88508247 0x52604881eb07c5 0x53645b8def10a9 0x6d62048ac904b5))) (q (q (w 0x232c43786e511ad 0x7e6190800083ab 0x82645f8d591185 0x2210cc50105c9) (w 0x7bc4a1821d813e 0x4118809d07c2 0xf8416f858d0d22 0x864548423d8002)) (q (w 0x1b3c51f42198002 0x410c8ca501be 0x93611e8cfc8433 0x34ea12dc097107d) (w 0x24e439e42af8ff6 0x22f44618a850d7e 0x21ca16dc7d91262 0x11c421186130a02)))) (q (q (q (w 0x2433d8399013e 0xcdc0af8d3b0cfe 0xb7e000822f0222 0x934190c21305b5) (w 0x42c201432b99fa 0x22e445d8ae5039a 0x24c446188bd117e 0xcac67e810b8fb2)) (q (w 0xf0448a432b849a 0x1c34c434d9206 0xd9e1a6890e86cb 0xdbe46283c11175) (w 0xd1418585c114d1 0x8da1c3c00118f6 0x70419f82930546 0x1adc28480cd140e))) (q (q (w 0x213c71380d3007a 0x42409c80670962 0x54c39188950f66 0x172c7728689116a) (w 0xf600081110396 0x107c03c812f1419 0x1c8c35f80678786 0xf477288b502a6)) (q (w 0x1ebc0dc80750426 0x1a244d086131aba 0xf6000832b049a 0x23cc47a80671395) (w 0x22d43d78ee5007a 0x9340a987230d12 0xf600082130656 0x22f2033c5811209)))))) (q (q (q (q (q (w 0x93401e88bf06de 0xae4000403d8426 0x33615e800080eb 0x2069c2bf0001) (w 0xd4400041b986a6 0x8c611880008573 0x215ec8590001 0x57c000416182c2)) (q (w 0x5760ae800082bf 0x215fc3390001 0x5640004335866a 0x5560aa800082b3) (w 0x219cc33d0001 0xd0c000433d8682 0xcfe19f80008683 0x21a1c3590001))) (q (q (w 0x7e41124345868a 0xade0fc82b6844b 0x215ac1f90569 0x44400042c5858a) (w 0x8be11780008223 0x2164c2c90001 0xccc00042c38586 0xd461ab80008667)) (q (w 0x21a9c3550001 0x27f40004337866e 0xd5e555800086ab 0x21accbc70001) (w 0x1e94000436f947e 0x11466528000889b 0x2185c30b0001 0x7e4111430d861a)))) (q (q (q (w 0xc8e19180008447 0x2193c3270001 0x454000432f865e 0x11966ae8000822b) (w 0x2233cd630001 0x34ac000447198fa 0x121e6ee8000890b 0x2264caf90001)) (q (w 0x3784000434b8696 0x14ae0fc87388a3f 0x229acd230001 0x37fc000434f869e) (w 0xd761ae80008a77 0x21b4c3690001 0x2714000437986f2 0x152e51d80008a8b))) (q (q (w 0x2130c2610001 0x30ec000454d9312 0x15464c880008a9f 0x21d2c3a50001) (w 0x8ac00043a7874e 0x155e45080008457 0x22accabf0001 0x3b0400043cd879a)) (q (w 0xf761ee80008ab7 0x211ac2350001 0x1a7c00045618ede 0x15ae4f480008acb) (w 0x2202c4050001 0x10340004407880e 0x10462088000881b 0x22b7ca270001))))) (w 0x19ac00045759bd6 0x17e02f80008afb 0x20ac4150001 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,186),(3,1761313),(7,109417084915129658790273098),(8,4464621029224144437255),(9,1288072927828508679),(11,4464630036425815547983),(14,4381532852081048213366829793575056),(15,1058469619772219438),(18,1058448726903808046),(23,1053970420540760265),(24,886441239347352598115571785766),(25,9150621011633360838689),(26,1121528812594954286),(27,708174246285483581599295733786),(29,55497418982293728893644781306708639758),(30,4868347825002398681342502373318702),(31,139104395567159),(32,1139534415481421978),(33,75264266383184937822576844),(34,129207314276466),(38,32040334510305875408936983),(39,1139543212647940268),(40,118211392626734),(41,9150666050926625734753),(42,14698537099),(43,5111783787106199810167836115632335),(45,11437499269896189689875),(47,1053945678844493871),(48,14161666199),(49,1288129554824822798),(50,614085967374745421759193399328),(51,9298194909241348546659),(53,113811735674913),(54,337599989490849359727203834295085353582624),(55,436899197539844125),(56,12765664863547799822362),(57,1139547611097399503),(58,12282405043),(59,1139543211910078497),(61,481939038346027019),(62,1085491215993020462),(64,74962293074583327592529935),(65,9335137998014543798386),(67,108207716346633456483983430),(68,932341891298631726),(72,1035928528602734689),(73,50029926727699),(74,1058466873409659014),(75,79724190687278),(76,136351656902706),(77,1085481321864765486),(78,8486434621845811585070),(79,113809051148334),(80,648596970684858415),(82,927820147581829167),(84,1085478023195885713),(85,65288783350142316842197135),(86,1121528811856470062),(87,34759827421229969580310534),(88,56826829551951518652948248394123624463),(90,4422102624257213091369524367876211),(91,846820508001962237850477584439),(92,68009715026031669142495374),(94,1761327),(95,9150643529629887037555),(102,12148170899),(105,12148170866),(106,3247018815222586720270),(109,134702389682331),(110,1085481321059459118),(112,517972787932028935),(113,10183021592041931055122),(115,15033630753),(116,58830448975883),(117,16980385825),(118,1360118426701742121),(119,4612194984015260409898),(120,8671010166567827906707),(122,132506990026798),(123,103367622153040725921095735),(125,71032472540147878844317811),(126,9335110974217756729478),(129,1121520016165290017),(133,5030631863655118206320710406529070),(134,1053968764427460658),(136,11611234350),(137,13872514559911175979096),(138,95118091730990),(139,1058448728111824942),(140,614087781022193188673327882273),(141,116004315774998),(142,1139547611097399374),(143,16711950369),(144,76171477306278366437564558),(145,9298244509318241706126),(146,1085491219147202593),(147,463918595677175822),(148,527426233476203905599208038538),(149,1085460978416574510),(151,113809185431598),(152,98967925956654),(153,68009604453651418717520008),(154,132506654679086),(155,307043890308155370335036063782),(157,224852074258438),(158,1139531115805499549),(159,856691081139593645331272966170),(161,284757040223115862520848039968),(162,8302021239147651538967),(164,72846266958293768692572206),(166,103371201042080603333910550),(167,37480242601796606584487964),(168,9335174032310597853400),(169,432),(170,10537361555),(171,517967838720729139),(172,10537361547),(173,58491143595847221928563082456961048608),(174,14698127515),(175,14698111123),(176,14698111115),(177,111832242766699426004688923),(179,109412029908202684592807978),(180,1117019163707097185),(181,132503030603822),(183,114852565094406978030247963),(184,4612231017211802509372),(188,544750443698991235197847158899),(191,933974),(192,752164366870962246),(194,86446866914381592246206496),(195,1058448727105191982),(197,1035941169899167766),(198,9298276029016866521177),(199,5131991912145547659635698408038515),(201,886401642377635721902182293551),(202,4543715363933071692003986176606342),(203,123709756276769),(205,113812742217774),(207,157232310468630),(208,157232310468622),(209,157232310435854),(210,157231907782670),(212,10470228001),(213,123709756276889),(214,1058470171943985198),(215,10201727009),(216,53332421566489),(217,76170591596771825752129568),(218,69521278336062065973321750),(220,16980091061),(225,222104838832168),(232,8080218893171848118294),(233,11437526317883373985814),(234,76170591704893950937120800),(237,113647291730119498471891031),(238,9335151512112833700045),(239,100616656707630),(240,92919940833326),(241,127004935774254),(242,103371201253783320924979287),(243,76473708761177075190784115),(244,100616522227758),(245,824250549150687278),(246,127004801294382),(247,69520872489714884996612142),(248,60149737269758787654810196241998233606),(249,71032878246906565814698030),(251,9298276034515498328114),(252,59),(256,623996741834705890030578982999),(257,101716235460654),(260,13577920662906461806640),(263,69521499696976107013406742),(264,916177787546131378791088799762),(266,2878016373708214689802),(268,626469296813802820954270023795),(269,71032915140374922225860654),(270,932325396812218414),(272,5111761500860356305956724416454742),(273,1697298636805591089158),(274,1342130966025822218),(275,337598327834239416652502011215532094046240),(276,2332742040212813377453618920423446),(277,8670793958046955520046),(278,8670811987840976789619),(279,11476754478),(280,15771983918),(281,37783396483986388672765985),(282,129207784521867),(283,6493501639416145510422),(284,2147663886),(285,1072090532207288853196399968278),(286,1058472370967797806),(292,67707889196797712646012950),(293,103669853607938883508887577),(294,8855495627751888216110),(295,23576673127319215200657418),(296,1540297598853333017),(297,1139534413333717165),(299,9335106470618532085967),(301,8855446074956411101230),(303,117661637206151),(304,1085496714423672977),(305,8671005642624953622574),(306,990912328840200306),(314,97318256042030),(315,97318255845422),(316,97317987409966),(317,96768433111086),(318,76473450488742895968469198),(319,96768432914478),(320,136905372278830),(321,7140032177226189398198473196314656),(325,508963386433069073),(326,4132304886632550826000),(327,704545),(328,8892366574258851520558),(329,97318121644078),(330,132503030800430),(331,66194370739048437453832234),(333,544998782669348889),(334,123705595396129),(335,72541895577494771071025199),(336,131953543487632),(338,626472622134709627167687671923),(340,36574175471421784959795225),(341,1761394),(342,623997044324487281515031126223),(343,5132043911671826842771677682745459),(345,93469830922286),(346,1378131176279400466),(347,1378164161628233746),(348,12685058205),(349,50029926785038),(350,98415552807026),(351,12013887643),(352,47834259308566),(353,12282388627),(354,12282388594),(355,1058459725644046382),(356,12013690994),(357,819754100241612915),(358,1139543210299138205),(363,51513710409124042249651836107134205999),(364,8486322022506594091054),(365,74962256307231159950925866),(366,132503836139566),(367,2821381867603695898037479314666647900323209262),(368,57494912166266088324436146942078353434),(370,9335043393282626437235),(372,7969808679346279465096),(373,1504258905692782599),(377,1179681),(379,9298140883638408863804),(382,139103321661456),(388,932341891030196270),(389,819739803905843246),(390,9335106441476708581423),(391,71031291678273249297186862),(393,1040428282355720238),(394,1008903634651824161),(395,139104395567150),(396,27506272499037494252404765),(397,9335137998015014060238),(398,15533140412437671641110),(399,102816485187731),(400,74962256307231159951384691),(401,103365905563694),(402,792727003308638254),(403,8670987648019867975726),(404,708171222421128775677394935840),(405,74962256289213463711866926),(406,9298276037814301646908),(407,129203757498414),(408,103367400792108542871592982),(409,12685041835),(410,12685041819),(411,12684976283),(412,12617924778),(413,9335169526510873321587),(414,12617859226),(415,12617924762),(416,103366039781530),(417,16980091037),(418,11946770586),(420,1085460978416599086),(421,61057469068393686743040046),(422,623996741686690534649171370026),(423,1139539913039126574),(424,16980091053),(425,12684992669),(426,12416622746),(427,16443154602),(428,139104932823221),(429,279803768207520847862849159174),(430,103365704048686),(431,57181517660198),(432,104576695600647841765367834),(434,1117019163639832609),(435,623996742056120814831286444074),(436,101716369686574),(437,41210733274188887150868609200074178592),(439,120960977617043),(443,4612203991214515216463),(444,986385086827159598),(445,932338592696590382),(447,932338592495231022),(451,579422134675060176569446064174),(452,113252852039702),(455,1008920128266493985),(456,4665494005707380626330798604795936),(457,35364179619045444489150503),(458,8560329705973458714759),(459,1040445326731444279),(461,50583642456138),(462,284760364769101785602782740486),(463,1085468126920122414),(464,1035945026109628550),(466,846777345595457582),(467,57128497300358411217584175),(468,8302021233648617103513),(472,168778189127695),(473,579421831557904821954267439158),(475,614091105900306089425457766568),(476,103367400792108542871593015),(477,563012083009683516),(478,309521583996816496009446613025),(480,4612203994514123972650),(482,123702776389665),(485,8892037792791872495662),(486,846769099258085422),(487,916151799441142539984130727986),(488,1612416773058781282),(489,5030607096387792982256306088050710),(491,93696215596118192817561625),(492,9298240006267967348906),(493,1053963823470993606),(494,1053940179675463727),(495,614088989948012807706387939485),(497,1085458779393286190),(499,109416273159295822887477290),(500,1040428280677720110),(502,1013430326775996573),(504,10469916705),(505,8633846428353745231919),(507,8597218666330316947502),(508,1053956123802296367),(511,15502598167),(512,569514684466392648589430013998),(513,93469629595694),(514,8670987648018660163630),(515,129205233991726),(516,428),(518,129204562903086),(520,1058470168857100334),(521,104584702257691367991533587),(522,129758144512046),(525,623996742093032377855052742828),(526,113812741644303),(533,9335137998015013806126),(535,1058470171138678830),(538,123709756219537),(540,343),(542,4612231017211466883163),(544,1058449279075876910),(547,481935743771099215),(550,93468824330354),(552,12617859219),(553,986391132597272622),(555,1085494515199189038),(556,120410819158130),(558,9335110970919289053399),(560,120410684416114),(561,1040445324785672238),(562,139104932954293),(563,120960977617053),(564,121510196109427),(565,47834259308599),(566,8080525187430506258478),(567,72844680538322124657705006),(568,139102919147677),(572,157240565883023),(573,10200997911),(574,932341891231440942),(576,71032730812578761746489390),(577,932338592495321134),(578,12416622762),(579,100617327837352),(580,63779392602162),(581,132503232192558),(583,1288072927291588630),(584,792726452881645614),(585,1085496718316118062),(586,127007485648942),(587,8265073670418691309601),(588,9298240006267967332398),(589,1540279456911474710),(590,1540279456911376406),(591,1540278906820018198),(594,581900129045392941349270601788),(596,9335065931621728469106),(598,486447589735653418),(605,76170997447703980284264494),(606,932341891030114350),(607,9335065914029139451950),(609,72846525437937515333238830),(612,129207314825355),(613,12987070831177367224352),(614,287),(615,8671010148971480932398),(616,8892262988718240022574),(619,2147696662),(620,9334894760748007702574),(621,1085496714423746606),(622,1121525514932789455),(623,10133700634),(624,136903761952921),(625,842267148361449518),(628,6936818029516498550830),(629,71032730817071915744944174),(630,792726452680319022),(632,132506721787950),(634,1558296054712647754),(635,927841588460568591),(636,1558296054712582170),(637,1558295504352788506),(638,5903665253400881897533),(639,59487983428382150590640564383324520527),(643,113809922834465),(648,1747449987975569480),(649,123705326714913),(651,5111781311226158132898731801182364),(652,1035927976699158551),(653,43433863675930),(655,981896331814846620),(656,12618505269611363713046),(657,9335174030111171952847),(659,9298240006267967594703),(660,1085495065021898798),(661,1918668573440794230794),(666,120410080772243),(667,616555801459361739932842467463),(668,9335169526510470668403),(669,139100369076378),(673,123709756244001),(674,120960977100914),(676,932323194030407702),(677,16980091048),(678,10537361542),(679,995407130696958108),(680,1139511322314227851),(681,7140032177226189398194071995605024),(682,9596829722),(683,986405979695439987),(684,85221144535073),(685,1135006074090520730),(686,12322888959833657655343),(687,3247018808627060539418),(688,100616723710066),(690,846778446986428531),(692,53332488683552),(693,846776797584769139),(695,1053962723153600659),(696,616564265563687257995042103411),(698,986388935117963421),(699,896306371617738378730550288463),(702,139104060088490),(706,106390084357094681826557981),(710,15436898419),(711,15705333875),(713,7637438494102201303062),(716,1085491219147202705),(720,8523382164185217736858),(722,124807925784691),(723,1040445326933418126),(729,113652235457531251960594505),(731,103371644007166285533864018),(734,10552596076484711604256),(736,950359589014364275),(742,50032745381907),(744,9150666052578712027296),(752,58830449360938),(766,68010158000120707742744718),(767,71031328720404924974973062),(771,139103321661585),(772,413),(773,1053968764359983142),(774,9335137989766931775669),(777,72544293987523164351414387),(786,1657386792527921200),(794,1288079526508888075),(795,119857237205085),(803,1099002567986659442),(804,16443400306),(805,6145825153060858341837383464468486),(806,134704335839346),(807,15235440754),(808,15235178610),(809,14161436786),(810,124808731189362),(811,68312389427989571186147442),(820,9335174029561348718773),(824,1139527816330846322),(825,139104664068210),(826,134704470073458),(828,15100780697),(830,47832447057946),(831,626472622134709627167352127603),(832,544999332492271641),(833,31133049957884130555592721),(834,130307833176253),(840,1499250),(844,1117019165787865203),(851,1693419987324829752),(856,8634058128876406464538),(861,37783175096033157212422223),(863,1035891143395065898),(864,1711436585663037532),(865,1711436585663037500),(874,70729761325728686972256298),(878,1013423727491358865),(879,16710557719),(880,563016481593196636),(883,309521584070576447957808676896),(885,8892384605702140387535),(886,213856219643910),(891,34456525915544702910005266),(892,222652312666118),(893,224851335921670),(894,1842038771873669164),(896,1400676665629884454),(897,3514655),(900,113809856544902),(903,1139513522344140947),(904,157239759601690),(907,1080993117883187297),(908,3383583),(911,70730646945145091893354696),(913,3547423),(916,1288166386316869658),(928,463901001343385614),(930,3547439),(931,76169927396920719559032864),(932,17531416866987303042629638),(934,168780672630856),(936,1837521980254511180),(937,3449143),(939,23878351220449002249256982),(940,3547447),(945,1053969871657287846),(948,596758736424455115553405264077),(949,76473708626048742719709299),(953,130306021105862),(956,224306009833544),(957,123708950970510),(958,139103322202145),(964,842273747042099354),(965,3481935),(966,3514703),(972,3383639),(974,8782565635006407006921444038983686),(979,37783211994024354503131168),(980,416),(981,981898528690495634),(982,3514715),(985,1288077325875019802),(987,103371201177185291808202822),(989,127007485706326),(990,48384350666807),(991,3514721),(992,1396163716999209010),(995,4612231017210795745367),(1000,3416427),(1001,100061396860942),(1004,424),(1007,13208332681418425950255),(1008,131955220553745),(1009,132503030833198),(1010,13651153631026661310514),(1012,76471494611385895008600089),(1013,284757040223115861970487869462),(1014,14698119201),(1020,129207784136843),(1021,1103481976277581939),(1024,846853145309220564801958363154),(1027,76171477306278366437531848),(1031,76171477306278366437540040),(1033,136904298430497),(1034,3449209),(1035,123709890977992),(1036,7708211984171665776226566818062434),(1040,563016481593065532),(1041,65289410557456870878118033),(1043,517963990832963639),(1046,420),(1049,7600878292671192629274),(1053,626472621396740794924316057715),(1056,8043627195683057139855),(1062,1134986279256711183),(1064,117659959230487),(1069,1103499570611110003),(1074,1117015867252736089),(1075,9298240005716868702286),(1080,30790016974870),(1081,9335169523761758765171),(1085,1080983767806246939),(1087,123709488201888),(1088,1135030266030686301),(1094,26391433527334),(1109,7505070978810781986970028349177906),(1110,8634112177563386011744),(1111,13208765039629923311714),(1120,517973337956999210),(1128,1067473522573025395),(1129,56826788987135334107013435265665548294),(1132,8892389116998886039767),(1134,8053899350),(1137,9298212975317508284491),(1150,119859452018715),(1152,48384350666774),(1161,74962293200719308108980422),(1170,113643491678320666228826199),(1171,65288746528713412862705809),(1174,8117553798412569755763),(1175,3099395317540793450536),(1176,3481959),(1177,517972787932479526),(1179,544999334170386520),(1181,74962293205220159091564751),(1182,13892804747),(1184,129206509478030),(1187,11142297321521979711530),(1188,8670983144970533838963),(1189,9335169523761758806131),(1192,13892698183),(1193,13892116495),(1198,1013423729370464327),(1199,136905037275306),(1201,121504357154906),(1202,7626493056676983223126425174900808),(1204,886401642377635721902182555727),(1205,1139543212648317130),(1206,70730646877534465519370282),(1207,63779392733266),(1209,1139513522008596634),(1210,1288072929170685978),(1212,2744623),(1214,3383643),(1215,990912328974688403),(1217,409871001766641678),(1218,10589548074587539562552),(1219,1892466),(1221,8302021239149329752179),(1223,139103322218696),(1225,1139531116141191322),(1226,139103322202272),(1227,3481903),(1228,1914056233065955342),(1229,1697887849535553558),(1230,3449175),(1231,111834272426527470155358258),(1232,9335038907277064642675),(1234,3209985700644520198170),(1235,963870386218524806),(1236,463901001410535438),(1239,9150593984536427307062),(1242,213310893555784),(1244,3416411),(1246,9334894774494520754291),(1248,127008023109774),(1251,12987052816778924843040),(1252,2941271),(1253,517972787932512298),(1255,8302021240799134081227),(1256,1139531114798792861),(1257,10470162465),(1258,13208413754460270542886),(1259,15032655897),(1260,1008926173768187931),(1264,623996741502664501104538255512),(1265,12765709902292852490266),(1267,43433863675926),(1269,3449203),(1270,117659958247438),(1272,118211392684167),(1274,981863891188064346),(1281,1918659564040838266886),(1282,32340684347767820887670790),(1284,3416435),(1287,467996951341241270804879163528),(1288,111829881547431942942285874),(1289,136905372336297),(1290,113810661818503),(1291,13651153631026661179442),(1294,8671010166567827783815),(1295,129207784038539),(1296,1080983771161567322),(1297,1139543212648317098),(1298,126458200178759),(1301,2040035),(1304,986406529451647123),(1305,118211393175753),(1307,7933045819780329840787),(1313,3481963),(1314,1035941176207073322),(1318,1135037413930401981),(1324,139103322202328),(1330,1139544861244612796),(1331,15101239507),(1332,8634062630277010899082),(1333,517964540790104090),(1335,12618036865013211848759),(1336,16107307087),(1338,123709622509772),(1339,136904298930380),(1340,121510599188622),(1341,123709823836364),(1342,579422134970316159343226077299),(1345,128650578813027),(1346,128658296430691),(1348,8117553798412234236019),(1349,563016481593032760),(1350,1745010702),(1351,132505983885488),(1352,6899902032168378056819),(1353,8080637785666051260531),(1355,8634067138824709456076),(1357,1135037413930541228),(1359,13356005721448725102666),(1360,1139531664017686696),(1362,123709622419609),(1364,1135039612953886941),(1372,8670983143871089336523),(1379,113259563843727),(1380,3514711),(1384,9150593986729276547159),(1385,114852565067381536404766771),(1388,15101296729),(1390,1035945575932575944),(1391,1035948325181448397),(1392,130307229155533),(1394,108203325485551235583762470),(1396,108207494967663784778072111),(1397,1540279456911474743),(1399,9187577554574280925337),(1400,1612345298024603689),(1402,891425031574052344718489616454),(1405,15100805209),(1408,1288072926284955665),(1409,10551947485560401297437),(1411,1053962173465329862),(1412,1135039612953886924),(1415,15090724729618744590346),(1416,13892698187),(1417,26297235985448724523532298),(1419,1053962166820683855),(1420,64987511238522682488291475),(1431,1116996623853338792),(1433,1139544860908806301),(1435,9298240006267967471818),(1438,198467486580808),(1440,1116992771199787031),(1441,1121528812595151024),(1443,8634112154473641828406),(1444,9335065932723656450247),(1446,4381495706021261461097490666356870),(1450,30830486416546749686562822),(1452,120960977616923),(1453,1058466323519627468),(1457,1558314196654506013),(1467,114852565094406983399596124),(1470,132506990600392),(1471,132506990485703),(1474,130305953980587),(1476,1630361895557636173),(1487,118207768879242),(1494,1135039612953878729),(1497,130304208887976),(1500,121510733349021),(1503,1540294300318351379),(1519,1288059731944095769),(1520,130306826453197),(1525,8486488679886760829128),(1526,1035947225669820618),(1538,986399382491603098),(1540,129207784562827),(1542,13208413748962376736809),(1543,1288077325875019790),(1545,13893156879),(1547,108206498352553511121895439),(1549,1135039612953886923),(1556,139104396075184),(1566,113812943519879),(1567,12618090910408166268950),(1573,1080977172481572918),(1584,13356005721448724906026),(1585,927841586380546102),(1587,1080987069697146934),(1590,1080977172481187894),(1592,222657211752454),(1594,8154019390161777516627),(1597,102816485294234),(1604,138548934877277),(1608,120411087610010),(1612,123705595469969),(1620,1288079523354746894),(1625,986407629500252314),(1627,1135011021960126620),(1628,98416425255046),(1630,1135028616763613340),(1634,1135039063399309484),(1645,136351656902713),(1646,1139531116342124698),(1649,299598718729367594470465421318),(1651,1049465171377447046),(1652,1035947225669755014),(1654,129207784546474),(1655,13825351777),(1657,16107962447),(1660,1135026959375073312),(1662,16107962574),(1663,15033565217),(1665,1085496717980688557),(1667,76170628652458287556034715),(1669,13824811023),(1676,15033565297),(1680,13825605729),(1690,1139539913509134509),(1692,16107815009),(1693,9335151511563211866284),(1694,1053955572166901857),(1695,981897978128900186),(1707,15101263905),(1708,13577348635934797389872),(1718,1080994218401956011),(1724,8634058125027780444298),(1725,9298167934925336166493),(1726,123709756276893),(1729,927841582420713487),(1735,23575750664013640577925126),(1741,129207314800782),(1743,9150598488137263218840),(1745,623996742093032377854448730280),(1751,579425459663930110096941596806),(1766,981870491076845706),(1767,9298244509317503254700),(1770,927826745054322822),(1773,596757829582484924594895847593),(1775,9150404784419448447030),(1796,8265123242997524987979),(1802,1396163716999208998),(1808,111225787635561995961163824),(1814,9298240006267967193133),(1823,129207314800655),(1833,1139539912234213546),(1834,1085496716705767594),(1836,1085496717511073962),(1839,213858702778378),(1842,1139543211708489904),(1846,1085484072120484009),(1853,13872496542763753201720),(1854,1612416773058781222),(1855,891425031574052344718489354278),(1856,132505983983792),(1858,767614100285683728870908674075),(1860,842273747645841542),(1861,136904298946720),(1862,136904298463389),(1864,222654258888719),(1868,123709554925713),(1877,1010267275345448851108805279782),(1879,136904298438801),(1880,1085495617529675945),(1883,1117001568769474638),(1890,96768164479022),(1894,108202661326189092844003375),(1895,136905372278929),(1903,1135039061318140001),(1906,15033663521),(1907,9335137985368885264541),(1913,981902378725490711),(1924,119857237680263),(1934,132506654679185),(1940,103912171069467),(1941,1396214294466838550),(1947,108203104088588605979025455),(1949,2039922),(1951,1058466322579603590),(1957,14905478146905801613352),(1959,1053955570086527073),(1962,940872213253382008009491488797),(1973,2039894),(1977,132506252083360),(1980,28110587807869520008265734),(1998,1499256),(2005,12765664862997775466522),(2008,9150638968851158327395)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2563740 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2215c42b0001 0x114c00044418882 0x45e08b800088a7 0x22c1c7890001) (w 0x25fc00045898c26 0x166e4e880008b2b 0x22d4cd350001 0x11bc000446d88da)) (q (w 0x16ae548800088df 0x22ddc1f90ded 0x195c00045c79a06 0x173e4de80008b97) (w 0x2129c2530001 0x210400044818902 0x175e59980008bab 0x2187c30f0001))) (q (q (w 0x7e43a4409d813a 0x126624c80008bb3 0x225dc4bb0001 0x12fc0004025804a) (w 0x133e2678000897f 0x22edc8190001 0x136400045dd98f6 0x138e271800089b3)) (q (w 0x20bcc1790001 0x86c00042918522 0x13a627480008437 0x21f6c3ed0001) (w 0x3a2400044eb89d6 0xc7e18f80008bc7 0x22f2ca310001 0x4f400041f383e6)))) (q (q (q (w 0x61e0c38000827b 0x22f4c1f90f39 0x61400045f98bfe 0x8b61168000830b) (w 0x7c22fdc70f0001 0x25cc00041f183f2 0x2c60fc80b08003 0x8ea026c1f90099)) (q (w 0xf467741f983f2 0x127c21f8a688477 0x1ecc084837d0272 0x23cc4658689116a) (w 0x1c8c45f823b1122 0x9342048ac902a6 0xf601e822f0656 0xf041e1813d1189))) (q (q (w 0x22f477288bb1396 0x934109803d117e 0x4f615981ca807b 0x119409e807900c5) (w 0x1a2445a89a10b12 0x18e2e781530e46 0x54c39187b318c5 0x3145a386448477)) (q (w 0x3daa061c0ff0186 0x18c1c381390476 0x2242062c4711dca 0x8ee0a987230e52) (w 0x8ec0628729112d 0xe1c09c81530e46 0x18e2388ee500c6 0x1774062c1150279))))) (q (q (q (q (w 0x303c09c8079022b 0xace444823b8f66 0x54c3918689116a 0x7ba232c32b007a) (w 0x16042ed45ff8786 0x3b9445d88c502ba 0x18c23288bf117a 0x207c521832b007a)) (q (w 0xf612686090fb2 0x33746b6864d0db5 0xd0c2cd853d1326 0x744461406382ba) (w 0xaac45a82270212 0xf445c88bf0d72 0xaf423085ca844f 0x1614434432b89c6))) (q (q (w 0x2452232c8991136 0x225229ec90918c2 0x744084889b18c2 0x14f63ec8a430a7a) (w 0x27c45f8b111172 0xaac45a84530012 0x8bc109803d049a 0x89e01e8f3b044e)) (q (w 0x42445c81d107a5 0xf4e45a84ef18ce 0xf4a229c2930921 0x3cec01e82270556) (w 0x8ec0364227807a 0x54c39188c31172 0x120c04f8a1480db 0x3cec03643d3857a)))) (q (q (q (w 0xf435c82ab116a 0x27c08a406d844e 0x154232800902ba 0x271c28785450476) (w 0x8ec44844659186 0x1c8c15588b508ca 0xf430481530f72 0xf479d806d044e)) (q (w 0x75621681d480db 0x11c2036c06d19f9 0x2312031c3f100c6 0x230c45d88bf077a) (w 0x18c113c889051e 0x22e4126806d007a 0x18c01983f080c7 0xf479d806d007a))) (q (q (w 0xf6028825e8067 0x18e10982db0d21 0x14117869714f9 0xa94180406d80a6) (w 0x4e415f833709be 0x14c0f4811100da 0x6347aa834c8477 0x1a5c43681d51e9e)) (q (w 0x207c11d806d02ba 0x1a4410988bf0c12 0x25a434b88da80db 0x24c447a88f3031b) (w 0x23e446586910fb2 0x22fc126806300da 0x57c1a240638066 0x15401e85e30012)))))) (q (q (q (q (q (w 0x7a412d840280db 0x63447a41d580a6 0x75447c88f31196 0x1a4445f87d91262) (w 0x934019806300da 0x1a42031c0330d16 0xcfc462834702e2 0x3b940ae88bf0b36)) (q (w 0x84c036418d9186 0x16044b482971166 0x230c0c682a3058a 0x3b940ae88bd117e) (w 0x22ec14787d91262 0x1a2c126803300c6 0xa5473240338066 0x6e434c81cb0b2a))) (q (q (w 0x172427840638522 0x3ac2036c5951772 0x2a240c6c4f108b6 0x230c4e3850f06de) (w 0xae40e5806d116a 0x18243dc84e30522 0x215426388c280db 0x117c6bd8b190ad2)) (q (w 0x1b42ad82ed0d32 0xcc19f84e300c6 0x1b614a847c80c7 0x75604f89f10d31) (w 0x29bc46a406380c6 0x16dc4d784b91206 0x3994285423b916a 0x14e40e583eb052a)))) (q (q (q (w 0x93611782310372 0x18c42e488071809 0x8c415c81cb052a 0x96e148833f049a) (w 0x18fa152c16b1a41 0xb165a3889b1bbe 0xb6e11882a51b45 0x96c16d81c706c5)) (q (w 0xcfc45c8063049a 0x1782031c0330522 0x2a1445e88b312ea 0x75410981530e46) (w 0x4e4117815f0012 0x2faa031c0630462 0x8ea12dc09f187a 0x22e4004825b0872))) (q (q (w 0x172c21f846108b2 0x162c03182ab045e 0x19d432342db8462 0x1b412d81cb08b2) (w 0x1b2413e434d8556 0x19cc0e582950c5e 0x5ac2298da284fb 0x10fc323827d0aa6)) (q (w 0x57415588b50476 0x102456486090f72 0xb6c0af8009069a 0xa442c58063045e) (w 0x224213ec2310066 0x54c391827d0f66 0xaac45a82db0272 0x105c268406380c6))))) (q (q (q (q (w 0x122c34c8e81095e 0x33429a836f14d2 0xcc2718cb901be 0x18c19982bf045e) (w 0x240a13ec1d50462 0x2a1432242db9f62 0x29a421f882d13d6 0xa8c117823104fa)) (q (w 0x210a13ec063057e 0x224447988cb0d06 0x10fc45a84390476 0x114c0368a690556) (w 0xccc13e82bd079a 0x8c41178063057e 0xa9445c40638066 0xce41a2846d0477))) (q (q (w 0x60c05d427d847a 0x9ec10283630312 0x37c24581cb06de 0x101c2d585dd158e) (w 0x7414140bb830e 0x1d1c30484b10f72 0x232c58088428307 0x1a640a981830e46)) (q (w 0x5ac14a802505c6 0x140c00482cb0aca 0x5740af833506f2 0x17ac13e80bb0272) (w 0xa442c6842b035a 0x60e11e80630066 0x9f639187b31111 0x9f43e185531171)))) (q (q (q (w 0xa542a582ab116a 0x4e40ae846d02d6 0x8d2141c339068a 0xc3c79f84c90c9e) (w 0x72c13d832503c2 0xa0c06982c90916 0xcc148823d0306 0xfdc278418380c6)) (q (w 0xa442ee848b0396 0xa0e14a81ca846b 0x57c0b081d50011 0xa940198063046a) (w 0x18c11a83791172 0x9f40a942a58066 0xaac09c82bd916a 0x18b21b7c345069b))) (q (q (w 0x2402e850b0d0a 0xc8c13f83f703c2 0x122c0e5827b064a 0xa941b780d30592) (w 0xcc14880630306 0x103405d830e80c7 0xd3c1e58349012e 0x39c7728cff02ba)) (q (w 0xcc1488231047a 0x29a41be811a8307 0xf2c084809b1166 0x3b9467f88bb02ba) (w 0xa3c444818301ce 0x1032031c03300c6 0x127208dc2310176 0x12c42708851144a))))))) (q (q (q (q (q (q (w 0xd5c24287a30d6e 0x8c445a836304fa 0x1384428820e83c3 0xce43fd86b70962) (w 0x5740af81e10aca 0x10ac261811b0272 0x8f472c895f0306 0x1a2445a82910462)) (q (w 0x18c0198f3b1456 0x9dc67484208237 0x1cc6488b4304b6 0x22f2039c6891326) (w 0x9dc20f83c30d7e 0x15c1b886170c5e 0xa4411a821300e6 0x18c79d811b0d12))) (q (q (w 0x1a2415e40578066 0x15c09c80630307 0x15e019809b19fe 0x171407a88d106e5) (w 0x1450986310802 0xc2c53e8a6908b6 0x8ec07acf3b0d12 0x46c02b80630066)) (q (w 0xdf40c083e283c3 0x146444a888b0012 0x1c8c41984d70f66 0x4e40b0815f02a6) (w 0x3cec34488b503c2 0x46c02b80630066 0x5740b580f48303 0x15c0c08ee519fe)))) (q (q (q (w 0x15e01980630236 0x1584237858d09d5 0xc02031c231081a 0x1214004802503d2) (w 0x121c19c854b06c6 0x5840af83790fc6 0x8c41cf857500c6 0x230c04888b880c7)) (q (w 0x1a2c0c0c03d0237 0x14d453e41e180ae 0x14e4117824d07d6 0x9fe2c1827a841f) (w 0x1a2c18b8697041e 0x77c18042a580c6 0x15bc164cda30836 0x8bc34b8a7d0586))) (q (q (w 0xa9434580630222 0x22b43f288fa862f 0xd1413d81eb0546 0x27ac15283171186) (w 0x8ec031868b105a 0x15c01981e10d22 0x78601e800880c7 0x138c0f487111d89)) (q (w 0x5747728139064a 0x18c0af81530e46 0xd1c19c41e980ae 0x78411d81e883d7) (w 0xcc031816102be 0x28dc05f403380ae 0x16ac20b85c10d32 0x61c20685eb0bba))))) (q (q (q (q (w 0x15e2c6823119da 0xccc031c0cd0cfd 0x7a602b832083c3 0x8ee04f8a150979) (w 0x15e02b81e90215 0x33f2085c3e71179 0xf0444d405780ae 0x3fc6c741e99126)) (q (w 0x32a427c84d70096 0x21b40088f290876 0x222445b88bb0c6e 0x10243d681530e46) (w 0xdaa152c6b90686 0xe6445a84b90f7a 0x13a404f842106ea 0x22fc20586b9054a))) (q (q (w 0x114c1e643179186 0x3b9467f84d90686 0xcc18b88b8869f 0xa9218bc057069e) (w 0xc5c69c42a5885a 0xa9445f43179172 0xd3e25c8cf8854b 0xaac45a83579186)) (q (w 0xcc18b805706df 0x31202bc317044e 0x11342ee8009013e 0x15e02b88b8818b) (w 0xc82113c6510931 0x22bc21043178462 0x68411080790b02 0x1f6449881530e46)))) (q (q (q (w 0x12e40f24221916a 0x68403c82210842 0x102456481530e46 0x88602884e283cb) (w 0x22d425c810906d5 0x22d2190c4d70556 0xdae44b82ab0f66 0xaac1908b411169)) (q (w 0x4e435c84d706d6 0xc5c02b81530e46 0x22d41a78b408643 0xc5c19082ab09ae) (w 0xc5e02b81390066 0x4243de89530349 0xa3c44488c30972 0x4e40a98723062e))) (q (q (w 0xa40cd431780ae 0x15ac24180090542 0x274152844108a2 0xa62c684991186) (w 0x120c00482791429 0x27415284510646 0x79445f419b9186 0xcc014819b117a)) (q (w 0xc5c46180570272 0xce422883d28053 0x796388813c8337 0x66c152834f02fd) (w 0x230c04e80330052 0x209c45b4029862e 0xa3c25c8889051e 0x4c411d417f9186)))))) (q (q (q (q (q (w 0x3b9467f85590572 0xc5c014817f0336 0xa602b8033013a 0x34e202bc7f9064d) (w 0x13fc47640298052 0x112402b817f9192 0xa445c419b8b1a 0xa9625882e88053)) (q (w 0x61c174c0790fa5 0x1eb47d58ef2862f 0xc8645a840909ae 0x17ac1e183170272) (w 0xc5e45a858d0462 0xb04224839d11d9 0x36bc210800b06ea 0x92403c8047096e))) (q (q (w 0x54c3918109181e 0xa8c0008868869f 0x22544478a110282 0x27ac45a809d069e) (w 0x55c2ec4371905a 0x22545a384491422 0x12c7798101020e 0xc840cf87b30342)) (q (w 0x54c39188b506e2 0x102c1c8882d13d6 0x225a0abc317116a 0x12c080810706b6) (w 0xc840cf87b30342 0x41e0a98723116a 0x3cec34481570272 0xc2c19341578816)))) (q (q (q (w 0x3cec515831780ae 0x40b185e086b7 0x27ac467886f0b02 0xcf44668213105a) (w 0x225a0b1c86f0686 0x58c21688ff0772 0x22d41708a210282 0x1c8c56487ad0d12)) (q (w 0x55c1ad81530812 0xdc601980291e76 0x1c8c09c82e11ed5 0xd6c20487ad02a6) (w 0xcc1b88f3b02ae 0x4bc4fa41578052 0x2a7c10983c303de 0x23ac47885810782))) (q (q (w 0x1f6452188ed11d2 0x2bd20f7c58d0932 0xd6e72f82150fae 0xb5415a83c70e99) (w 0x2a7c31f84b70966 0x2d1c44d81b31422 0xd3c0a38897112a 0x22d408383910892)) (q (w 0x27420581ef0d12 0x20b44f587d91486 0xa4019858d0932 0x942a6410782ae) (w 0x41c79d41b39b9a 0x17340f841078052 0xad6433896c83df 0x13d424f840f049d))))) (q (q (q (q (w 0x42460781470296 0x1a2445a82e10892 0x3b7c51085150fc2 0x31b43918ac90f5a) (w 0x163424c81530812 0xcc0ab81071e76 0x13340c241078052 0x1e40c34157916a)) (q (w 0x67e0cf81a30272 0xb1c0f985370279 0x33f41318231025e 0xa40738ee519fe) (w 0x1ef2014c107034e 0xdd40138131054a 0x36bc210823b005a 0x33cc459809d025e))) (q (q (w 0x222401480e719fe 0x41c0d38007051e 0xa8c00040278066 0x1ecc508813913b2) (w 0x224479d8689116a 0x9c45c402991ce 0x180c2be804e804f 0x105c0c3402d8462)) (q (w 0x13e421f8139095e 0x67c07983c309ea 0x207c45a872312fa 0x1b0425884b9104a) (w 0x231432d85150f4e 0x179c2f585ed116e 0x230c148802d0b1a 0xfdc31841078462)))) (q (q (q (w 0x1ee426588c48263 0x22d425c81850e32 0x22dc148802d0556 0xcc01388c3020e) (w 0x278c03c85fe833f 0x1ee4391897d0342 0xaac45a89c70f86 0x22dc0cf889b0a2a)) (q (w 0x27408380c50272 0xcc0138291005a 0x1bb2083c2311186 0x145428889050706) (w 0x13d40a3814b096e 0x11247d58c3f093e 0x1c744dc899d116e 0xf0c08481850e36))) (q (q (w 0x22241188a2b0bd6 0x41c79d8689116a 0xcc0138291005a 0x37467f41079172) (w 0x41e1188027020e 0x55a0c2c58d062d 0x41c44481850556 0x153418741578066)) (q (w 0x33fc0958349012e 0x41c0c281571dca 0x41e01380330462 0xf0c2f68a3316f9) (w 0x22ec45e86bf1182 0x792095c2130d32 0x55e35c81b91e52 0x9e453c8b9f0039)))))))) (q (q (q (q (q (q (q (w 0x120c55082e310aa 0x11442b282950ed6 0xcf419c856b0fd2 0x54c39181570646) (w 0x1a64148809b013a 0x222445b812b1186 0x7601381070066 0x1b40e581b90799)) (q (w 0x135c03c81391b5e 0x3b9a036c2ab0472 0x1364338809f187a 0x424036412b8686) (w 0x223c4d7806e80db 0x22d4095806d10d2 0x274019801d0556 0x7601381070522))) (q (q (w 0x1aac35781dd0085 0x22e2021c40b023a 0x41c0198043003a 0x17d4497401d804e) (w 0xa9c26284c10bee 0x231467c88c1181a 0x22ec45e8a8503ee 0x14aa021c7d91262)) (q (w 0xa9c21e807b0bee 0x231441e8043181a 0x22ec45e8a8503ee 0x26c45b87d91262) (w 0x41c00e80271186 0xdba021c8890066 0x10e0218033003a 0x1e421083d10245)))) (q (q (q (w 0x1ec1d7835b0472 0x22f4542883d19f2 0x24c4205861b1176 0x303c7b5406d8fb2) (w 0xcc04d806c80df 0x41c00e80430d36 0x10c79d8889004e 0x9c04d8cff1172)) (q (w 0x10e01988b6803b 0x4c2e682470445 0xf2458b81670c6a 0x22cc45d88bd150a) (w 0x54c39180431112 0x7401987d91486 0x3dc45d4043820e 0x1b646188891166))) (q (q (w 0xaac45a84091592 0x7c2021c01d0086 0x10c45c409b889e 0x2bd409d87dc8087) (w 0xdf42c084290162 0x23ac7798c0f0026 0x2b2444788c911d2 0x22d417087d91262)) (q (w 0x10243d681530e46 0x1bec0468b0e8163 0x58c21285b70ea2 0x11240a3814b0282) (w 0xb8409c8ac90162 0x1eb40a98723116a 0xa447a40f78812 0x186c34480f711e6))))) (q (q (q (q (w 0x27ac0a987230d36 0x2c2014cf3b105a 0x3cec34d861b0d12 0x4c04d86ba8163) (w 0x22cc54288bd0c6a 0x290c0a98723118a 0x2c479d809b8fb2 0x7ba014c0291112)) (q (w 0x22b431a80131c12 0x224447388cb11ea 0x1f643918a430052 0xcc0218f3b02a6) (w 0x9e083801d004e 0x66479d813f11f1 0x2b243d683310ada 0x102408487bd024e))) (q (q (w 0x22dc459837d0792 0xa3c44488bd1176 0xcc083801d004e 0x9e01e8168803b) (w 0x9c193800302d1 0xaec03c8116804f 0xa62c684990a96 0x1a5c252844911b5)) (q (w 0xa421588fb1102 0xce47728875068e 0x10bc11585e30a9a 0x1634118801d007a) (w 0x61a014c03311ce 0xa41938057143e 0x74019858d004e 0x72013c01d0d22)))) (q (q (q (w 0x111422340298302 0x1bec37687790a22 0x109431a84290b9a 0x34f469f88b30792) (w 0x52400581530e46 0x230c0a48cff0122 0x9c00e80331a72 0xe044c140438052)) (q (w 0x173431a81f1011a 0x38244658017051e 0x239c47a88f9115a 0x1c8c521804311e6) (w 0x9c01481530fb2 0x1a2c00e86910066 0xd441ae401d803a 0xbac0f840278396))) (q (q (w 0x8e2014c3c90b02 0x1084257807901e6 0x16544e788170716 0x1a6400e845f0bca) (w 0x1040fb403389c6 0x17741a282a30b82 0x75411e801d0066 0x138c22f8a688067)) (q (w 0xa4c73640438462 0x28c020852d198a 0x104422f85950396 0x17740c38ced082a) (w 0xc2c02183870b56 0xcc2c6801d0d32 0x14c441d850a8087 0xa5c50b8066811b)))))) (q (q (q (q (q (w 0xcb41a3833f0546 0x23410988bd06ce 0x27ac21f801d08aa 0x8c453e8a69105a) (w 0x14019830b0b56 0x9d401540678086 0x2aa431783bf04ee 0x19c2b988171536)) (q (w 0x44425584a1094e 0x29f45348455011a 0x142d5830b0462 0xce00e80330086) (w 0xcaa021c52d04c9 0x3142c582ab04b6 0x740218055047a 0x132432781ac8087))) (q (q (w 0x126432a83ec80cf 0x9ec12a848b0976 0x12a4033830f0042 0x61c20684070bba) (w 0xcaa010c01d0462 0x21444384067845e 0x194c1a240a399b6 0x842c580670163)) (q (w 0x17408a40f78066 0x2407b850d00bb 0x842c58067089a 0x2b242db40f78066) (w 0x14c42b984090962 0x258a083ca69087e 0x143c45e88bf0776 0x4ae512849e822f)))) (q (q (q (w 0x9d41df802b01e6 0x1a146d18b0916fe 0x205c2ad81c7022e 0x12c42b985330a5e) (w 0xd1c2048ac90b6e 0x10fc2778563067e 0x84001810714d2 0x7402182ab116a)) (q (w 0x194c01980f70222 0x8407b800314d2 0x312a08bc0330086 0x1024381813b981e) (w 0x4fc6e78572827f 0x25c21c85b70962 0x10fc08b807904ee 0xc083811114d2))) (q (q (w 0xaac45a802101ee 0x2c400e80330086 0x8407b800314d2 0x1a62019c0330086) (w 0x2c636785731572 0x126407bc48b0261 0x17ac20a85dd0162 0x16341188185080e)) (q (w 0x263c2518572820f 0x8bc08bcd790842 0x1ae447e833e827f 0x1a6409f80790342) (w 0x7408384090e06 0xccc33f413f8066 0x41c0f0813e8293 0x4fe00e81110066))))) (q (q (q (q (w 0xcec53d8b49160d 0x58c09f822082c7 0x7401981070d32 0x1f64521810a827f) (w 0x42a0c0c21302cf 0x41c0c041998426 0xe84736419f803a 0x4fc0cf41a3895e)) (q (w 0xd1c196413f8066 0x41c0d6c33f033f 0x23c41e088ea83ab 0xdd404341e191d2) (w 0xd9c3ec89310842 0x7da0f7c213117a 0x4fc0ea81f18546 0x756019801d020e))) (q (q (w 0x18bc67387690c2d 0x244c04f82770c62 0xcc08381d50242 0x4fe09f8111003a) (w 0x18c46d182071d89 0x41c09f818083ab 0x23b209fc033003a 0x28541bf41e183c2)) (q (w 0x22da0fbc09f03e7 0x55e25f833d02ae 0xcb41a381f10681 0x1024381813f02ae) (w 0x55e019801d020e 0x7c619683470679 0x9c24581630345 0x29d400280df01ae)))) (q (q (q (w 0x16ac2ee83450d32 0x68e00e81070676 0x135466d8a8b1189 0x306c2b984b117da) (w 0x22da103c3b71552 0xa5410388890136 0x230c0ab81a30262 0xcc00e8107027e)) (q (w 0x4c61a586d48137 0x8ec09fc2e91b5d 0x22d4118822f0066 0x9f20abc09b0556) (w 0x12c424e87d3033a 0x10844c783750ae6 0x2b240ab82771af2 0x8bc019840902a6))) (q (q (w 0x7415588b50462 0x2c0c43641578136 0x22d40d1c8b71112 0x102438184d90556) (w 0x886069853a840f 0x114c45a80790275 0x102438182ab09da 0x8ee53888b28277)) (q (w 0xcc10381570275 0x44404d82210396 0x4ec149823a8277 0x26c11081cb02ae) (w 0x4fc45a413b8222 0x8c4117809b0556 0x17bc462413f8066 0x1e5440084f30bbe))))))) (q (q (q (q (q (q (w 0xb0402380c90df6 0x1c0c08487b3181e 0x1f6452184091592 0x22d444488bd117e) (w 0x27c21083750732 0x84c04d813f0016 0x22ca023c2310276 0x4e08485e90026)) (q (w 0x4c03c81cd1d89 0x4c444d4013981e 0x26c1554131911e 0x10243818012827f) (w 0x22fc09888b502a6 0x4ec109809b027e 0x8c4019804707de 0x38844624047845e))) (q (q (w 0x1fd445f88c31176 0x11c14288bd0c12 0x2222023c2310276 0x10240a987030026) (w 0x376c14a82ab116a 0xcc11081cb052a 0x11c15581110462 0x1e44f640138136)) (q (w 0x20f209dc1d50263 0x22ec44488b30d06 0x34c1778647087e 0xa5409081cb079a) (w 0x4c09d827702d6 0x162c02382ab116a 0x4e04d82310222 0x19442408a1f0189)))) (q (q (q (w 0xd142ee83510396 0xcc1138187067a 0x11e04d8013068a 0xbf2062c09d0189) (w 0x26645980990862 0xd0c04c887b06d5 0x88a04cc4090e06 0x12b46ac85cd0482)) (q (w 0x18d400885ef0792 0x22ec46288bd1166 0x1c0c30487f5116e 0x31444488bf0812) (w 0xcc00e80470132 0xcf41a282a31186 0x3dc04d8013018a 0x1622009c0130bba))) (q (q (w 0x14c436b82df11a2 0x225a019c3370462 0x12ba023c89503d2 0x22d426a83990bfa) (w 0x135c07987b308f6 0x11c04cc4090e06 0x57c271809f0066 0x84c0098139003a)) (q (w 0x8c408b40338462 0x7434c8711045e 0x102438180130272 0x1e40f740338066) (w 0x102438181390342 0xce00980330462 0x15cc13b8a8f101d 0x244c37581210716))))) (q (q (q (q (w 0x144271815f02c6 0x8c400e80330d32 0x1a0416d40338026 0x222426a863f10aa) (w 0x2f84570843f0962 0x1b5c32c858911a2 0x20b44f585311a76 0x211c1e088448137)) (q (w 0x11ec21a884d1092 0x1c0c0d084d71602 0x26c02382b50812 0x22cc580883c8137) (w 0x1e40ea816b013f 0x34e20487030342 0x7404d869903ce 0xcdc08882130272))) (q (q (w 0x42c11880330026 0x8c401987d91486 0x117434c40338426 0x23642b940f7803a) (w 0x3dc24c84c30d32 0x742f584150a02 0x1c0c0f240f78b1a 0x6e400981390812)) (q (w 0x12fc29882e50672 0x4c019815f003a 0x22545728896822f 0x100c04c81cd1126) (w 0x1c0c0d0807905b2 0x2663ec89310812 0x230c04c821d0241 0x57c0b08139003a)))) (q (q (q (w 0x45c009803301ee 0x226c0b888968133 0x38a09dc899112a 0x4ec0bb817517be) (w 0x88c3858243048a 0xb3c04d80490dda 0x340cf856b0392 0x740d084d70186)) (q (w 0x1c0c30487150272 0x26441689eb0812 0x45c436803301ee 0x34a04dc01302ba) (w 0x45c04c809b0522 0xcc009813901ee 0x15cc2a384048133 0x126434c8ab90162))) (q (q (w 0x26e2c684150bd6 0x5ec20b8dcd095d 0x236449d82d908d2 0x130c34c887f00a2) (w 0x17ac67684150136 0x14604e858d003a 0x4e42aa81f305b1 0xa2019c0330026)) (q (w 0x22ec45e88b30092 0x10243c6810b116e 0x30c0c287d91486 0x102438184d70342) (w 0x4e40c2882d13d6 0xce04c80330026 0x266105820504f5 0x59406d85470bad)))))) (q (q (q (q (q (w 0xd8a04dc4510672 0xcc1a640b18542 0x1ecc27b40138026 0x6c19740338342) (w 0x51426b40198032 0xfc200dc8b51066 0x1c34c802102ba 0x14408340218026)) (q (w 0x84118801d030a 0x34e50f832680a3 0x34a06dc70105f5 0x61c20680c50ca2) (w 0x8602880210462 0x6ba062c1f70a99 0x283c19c40d38526 0x3854151830319b6))) (q (q (w 0x1e419781cd05f6 0x8c40a98a8d0eb2 0x34a071c1090272 0xd4c1b481cb025a) (w 0x34e0d382b902fa 0x222414781a701c5 0xfc42a68019004a 0x8600980510042)) (q (w 0x274a028c3650025 0x69c1ef40e3853a 0x10c1f880f7800e 0x14400e80130042) (w 0xfc40ae80f68087 0x4c00e80510086 0x1f407140218042 0x28940434043834e)))) (q (q (q (w 0x21e0ae854280fb 0xa3c74c84b10315 0x2224147810905e6 0x114c0e540e387e2) (w 0x38a083c11109c6 0x74009802100a2 0x105410c84988027 0x86118840d0bd6)) (q (w 0x1e420f83c3001d 0x1c0c1098047181e 0x29dc52c88b50812 0x1634010868915be) (w 0x102438182b3003a 0x1ea43e88689116a 0x29bc194400f8026 0x11c15a8689116a))) (q (q (w 0x139c21a85730a62 0x10fc2048ac90e06 0xe1c109830b14d2 0x14600e858d0042) (w 0x12c426985b71169 0x1a2409588b481c7 0x14c4023805108f6 0x38c2b983870426)) (q (w 0x10245648a69087e 0x3c2c680210616 0x8d2007c01d0026 0x4c11e82ad00e6) (w 0x288c05d4021803a 0xa442c68231081a 0x171440b40518042 0xcfc1aa85730ae2))))) (q (q (q (q (w 0x37c0e58ac901c6 0x29f414a8409087e 0x8402880f514d2 0x3c1488e8b0d12) (w 0x3e00e80130616 0x8609c81830025 0x1b3c2b9400f801e 0x26a039c40700a3)) (q (w 0xf9453b807300a2 0x33b420a81850932 0x7400982310bd6 0x2b643db40518b1a) (w 0x10846bc8375131e 0x1a240988689116a 0x1024564801d0026 0x1ce04e800f00a2))) (q (q (w 0x27b408480790a41 0x2b240f080470892 0x452023c8b50812 0x11c109809b8262) (w 0x14400980730d12 0x1440c04047801e 0x267a023c047001e 0x11c1a282a30d12)) (q (w 0x1443d48a090026 0x772010c021001e 0x11e53b86af0d56 0x171401a8aef037d) (w 0x151c4c7853f015a 0x11c2bd81510ae6 0xd6010801d0026 0x8d2023c6890025)))) (q (q (q (w 0xbc55440518462 0x1abc60d402f8e3e 0x3c017857317da 0x8400e8013006a) (w 0xb9c0e5402f808e 0x150424686b70a9e 0x14468384c30ae6 0x17ac676841509ba)) (q (w 0x4c140802f0462 0xa44007858d003a 0x452010c0350042 0x1e43d487d10332) (w 0x3c344818513da 0xaf409c80210026 0x4c79d80130d12 0x69c6be8812801f))) (q (q (w 0x746ab800e8043 0x6d44ae8900805f 0x12c42738a7710a2 0x74009802f0042) (w 0x3c003828f034e 0x6a475781ae801f 0x4c0078f3a8043 0x4e05b88c2801f)) (q (w 0x72c0ef82030601 0xce41a181b91b9a 0x32f45a6402f8462 0x72c2b980cf090a) (w 0x2a942cc8dcd02ca 0xae40e540358cf2 0x11c0df8516808f 0x12641cf803501ba))))))))) (q (q (q (q (q (q (q (q (w 0x8ac19c825d005e 0x1054676842f0bc6 0x8f4348858d0d16 0x8c4007801d003e) (w 0x178c2c68a1e805f 0x7c0c3840d0ac2 0x11e118800f003a 0x1460af81610011)) (q (w 0x11c007801d003e 0x15c2c68690803f 0x11c017800f003e 0x10422d8872803f) (w 0xd1c196802f8a62 0x7456f8d6d074a 0x178c1a284e30d2e 0x3c348803d00aa))) (q (q (w 0x11e007868b003e 0x36bc03c88fd0341 0x1024381803d045e 0xd141bd85e280e7) (w 0x6e40e5869700e6 0x7c00e86b904a6 0x3c01e83a5008e 0xf41d28347065a)) (q (w 0x1a2c0078691003e 0x3dc0354073801e 0x7402380730206 0x9a023c00f003e) (w 0x9e02081b9031a 0x48452682770c5d 0xd1456f84e3004e 0x1541d285e30d2e)))) (q (q (q (w 0x9e00e800f007a 0x14a2020c697001d 0x8bc0208daf19ce 0x1ae489800f007a) (w 0x1f8c039c4870689 0x1ac1cf83b70c62 0x3a013c00f004e 0x11c013809d8d16)) (q (w 0x252c3244027803e 0x142c2b98b850da2 0x8bc534801d0a62 0x3c0cf83a4808f) (w 0x9c2c58067008e 0x29f43484067803e 0x3c1178067000a 0x19e00f80270082))) (q (q (w 0xb0c549805d14f9 0x1040338561068a 0x176007801f004e 0x9c00781670d21) (w 0x19e109805d003e 0xd141518697133d 0x158441689eb00ba 0x17600f800f00ce)) (q (w 0x172033c25300e5 0x42a02ec00f0d16 0x1a443ec8a43008e 0x84c00f8027001e) (w 0x72c1aa8300808f 0xb0c1648275052a 0x1045348a7d01b2 0x8bc088800f0d22))))) (q (q (q (q (w 0x77c13a8da280e7 0x1cc08540ad8222 0x1f645218213008e 0x9c007805d0d22) (w 0x32dc13f4047803e 0x1ce2ba833d068a 0xf2431a85cd0051 0x22ec45e88b3116e)) (q (w 0x290c204878d0e06 0x19c03980298fb2 0x7c0138047073e 0x7402e86910086) (w 0x9e007868b001e 0x1c0c0d0800d09ad 0x1f4461400d8812 0x138c01e80478d2e))) (q (q (w 0x1f64498802702be 0x68202ec01f001e 0x1e4097815513a6 0x3c01e8daf09c6) (w 0x8bc0138139003e 0x290c02e80410216 0x84c20487d90e06 0x1060078691003e)) (q (w 0x138c42d803d152d 0x740af853114ca 0x9c19b801f001e 0x174035802880bb) (w 0x1a44021801f0676 0x3c00e80410d2e 0x1024381809e8053 0x138c01e83e300bb)))) (q (q (q (w 0x9c021813902be 0x10400e8029015a 0xb22033c00f003e 0x135c02e80f302d6) (w 0x10c014806700d6 0x7408882bf0082 0x9c09c800f003e 0x1f6449880468053)) (q (w 0x1d419a867e8083 0x80c23c8300808f 0x6e40e581df027a 0x102438180470672) (w 0x94c00f8029004e 0x3c348801d001e 0x11c0f5832c808f 0x178a02ec029003e))) (q (q (w 0x174013803d127a 0x1e4201403d801e 0x19e20487030342 0x9c014813905fe) (w 0x238a035c00f00ba 0x66c7d58119142e 0xa3c043817f1156 0xa8c01e806b000e)) (q (w 0x1eb449889eb00ba 0x7420487d9105a 0x11c00f80270272 0x72a01ec00f0d22) (w 0x94c19c80478372 0x2bc03d883c80bb 0x1e431f8b890692 0x196c41085b3116a)))))) (q (q (q (q (q (w 0x2a1434b800d0342 0x22ec45e88c3118a 0x10243818139068e 0x290c49886091022) (w 0x1a4441689eb0fb2 0xe7c02e80270672 0x7c014803d0086 0xc92006c01d001e)) (q (w 0x3403a82c30916 0x9c0078029007a 0xa4c68c400d813a 0xcb2007c1e31d8a) (w 0xba400781cb0a76 0x3434988b50222 0x3e19f8347081a 0x230c2cd81711189))) (q (q (w 0xd1c00788bd1dca 0x3e20688bf067e 0x102c34980651169 0x1124235401d8b22) (w 0x22d43db8ad1135e 0x254400fc4091592 0x3c00e8cff025e 0x6b2007c00d0d26)) (q (w 0x1624017801d881a 0x103400686931316 0x42479484d6804f 0xcb435c8889116e) (w 0x3434988b5068e 0x222458188b68053 0x1034014833e805f 0x141a013c00f004e)))) (q (q (q (w 0x72014c1a71afa 0x3dc283401d81d6 0x3c00e8026807b 0x9e24a84e2801f) (w 0x344c3800d001e 0x68a02eccfd001f 0xcb420487030002 0x8bc0078a7d116a)) (q (w 0x103419f83470d26 0x41c4e9406b801a 0x1ac196853b0002 0x1ae206833f068e) (w 0xbc534845b0119 0x4349886d116a 0x1024381822f001a 0x3c1a3832d081a))) (q (q (w 0x3e035805d081a 0x22cc46280ef116d 0x3c19f405d917a 0x5c427e8b76801f) (w 0x39400088c5117e 0x22f40738ee51186 0x3c00e81a7081a 0x261c304881f00d6)) (q (w 0x32007c345001a 0x8c40a4401d804e 0x444007801d019a 0x22fc1e1853c804f) (w 0x22e41ab806b8a6a 0x8c434988b50426 0xe342e1876280e7 0x1ee40b850880eb))))) (q (q (q (q (w 0x68c44486790145 0x1a4c45a807500f6 0x37c11884090e06 0x72c0f1802700e6) (w 0xccc00e8111019a 0x9e006800f0546 0x8c41998111055d 0x8c4199811100c6)) (q (w 0x56c0358a7c80c7 0x1efc34988b51172 0x3264150406b8812 0x4243e0823719b6) (w 0x22d453e81a31112 0x102438182cb0d26 0x18c03581530eb2 0x8c41178333004e))) (q (q (w 0x3400782a30426 0x22fc534805c80d7 0x18c035807381be 0x3c1178213004e) (w 0x18c00740278462 0x33fc18a830880c7 0xa6014803c80d7 0x1aa01ec12d035d)) (q (w 0x3340e581e30052 0x8c4088800d003a 0x5e42878b76803b 0x3b9446188c5117e) (w 0x22fa014c1a7117a 0x8bc1098a7d00ba 0x740398231000e 0x8c4109802700c6)))) (q (q (q (w 0x344c3800f045e 0x70409680be803b 0x17618e871c804f 0x26a031c5a304f5) (w 0x1ae00e800d0d26 0x1ce2e785dd0395 0x72c097835313a5 0x1ac19e85dd022a)) (q (w 0x13946594075803a 0x3b940d480ab05ee 0x170406880d7045a 0x2b1c1a38b2f0396) (w 0x61c20385dd0b56 0x1d40f880731186 0x1ac00e800f00e6 0x34406b803c80e7))) (q (q (w 0x80c04c82cb0526 0x69c03981c70626 0x74007800d00d6 0x1612007c00d130e) (w 0x231443688b90f72 0x1e44618c0f0e32 0x76318859f1d8a 0x22e464484b90dcd)) (q (w 0x1494373403d918a 0x226c43489af1122 0x1dcc526406b9132 0x1ce318862f0b3a) (w 0x9dc210859d0245 0x72c29d833f00e6 0x3c118800d026a 0x125427180cd0222))))))) (q (q (q (q (q (q (w 0x3c00681350396 0x1a4c53e40738222 0x1d6118822f001a 0x219406a803d0101) (w 0x7413a816b032a 0x2cbc1a3806b0212 0x4d40e582ed0572 0x2baa00ec8b50222)) (q (w 0x15cc25888890872 0x22d400e8bad102e 0x1d4002856f08be 0x34534824d087e) (w 0x1cc1178111001e 0x4d40e5401d8462 0x222a035c1110a76 0x80203dc89b0766))) (q (q (w 0xae434988b505ee 0x72c19f8347003a 0x8c4039806b026a 0x76088800d001e) (w 0x22f445b83771165 0x1f62df839480d7 0x21b445b81410d61 0x138c0f6807d059a)) (q (w 0x4d410781cb019a 0x444007800d0d26 0x7403982310b1e 0x22d403588c480fb) (w 0x72c06680750d26 0x444006800f026a 0x8c4039807d003a 0x138c18f81ca803b)))) (q (q (q (w 0x33fc0b583e9026a 0x44400e80431dca 0x22d200ec00f001a 0xb740e5406b807a) (w 0x3c22b833d0bba 0x344c3801d001a 0x22444d78142801f 0x7645a867d111e)) (q (w 0x2224084805d0f65 0x7412b805d8962 0x1a4c45a840b0b22 0x1ce28e8a6a803b) (w 0x4e400686930579 0x6c01b4075801e 0x6e45a84090e06 0xf0c2828a671259))) (q (q (w 0x6e349801a806f 0x22d203ec6930019 0x3b92040c07d05c2 0x1cc462408781d6) (w 0x554043886d116e 0x3424a84e302be 0x3b92039c28f0272 0x1ac40d3815d132a)) (q (w 0x1fb2043c0070272 0x1c03986b102ba 0x8c4007813900ea 0x1d641988b480e7) (w 0x2361ed859d1551 0x1f445a867d00f5 0x68403c802a80f7 0x102426b870301e6))))) (q (q (q (q (w 0x3403989868057 0x24067802680e7 0x16409782030132 0x15340dc813d0396) (w 0x118c00789a70b9e 0x108a013c073001a 0x175428f84830b4a 0x53204dc40508a2)) (q (w 0x9f409987a310a2 0x1a4c06788b5004e 0x80c04c80091b9a 0x6e409e81cb00b2) (w 0x230c09c85cf1ca6 0x118c028854d0136 0x9e039800f001a 0x9ec09782550161))) (q (q (w 0x9c1ec85a30806 0x118c028854d0136 0x9e039800f001a 0xaa02cc051001d) (w 0x7b400c84030046 0x3c09c800d00b2 0x168c197402b80e6 0x4e42d1806680b3)) (q (w 0x1cc013802b00ae 0x22013c00d001e 0x58400d802b88c6 0x3c09c800d02be) (w 0x564015401b80e6 0x6c00e402b82aa 0x340078139004e 0x17bc28e86e0803b)))) (q (q (q (w 0x225c44a889b111e 0xac00e886d0cfa 0x344618693116a 0x9c039800f0272) (w 0x4e4040401d8036 0x1eb4381801b001e 0x6e013801d0812 0x278200ec5cf0059)) (q (w 0x124c49e8035037e 0x14472a80dd08ae 0x1cc006846300fa 0x26c1a3806b001e) (w 0x14400e807d018a 0x6c00784631186 0x72a00ec00d00e6 0x2612013c6030afa))) (q (q (w 0xf432d813319b6 0xae1a382ed118a 0x22240998cdb1349 0xce415182e31172) (w 0x1c643dc85530056 0x1a4c45a84850066 0x9400c81cb1186 0x5ac3f180270012)) (q (w 0x57c0b08e5906f2 0x115c007813902ba 0x7400680730036 0x9e2e78026804b) (w 0x74012806300ad 0xae006800f00e6 0xac0b58dd500b1 0x3c00e802500ae)))))) (q (q (q (q (q (w 0xca015c01b001a 0xa8c1e788030e46 0x72c45a82b90672 0x3c2426d88c30d26) (w 0x9c01584cf03da 0x7401280570afe 0x6c22b800f0272 0x14200ec00d00e6)) (q (w 0xc8a012c00d08c6 0x11443844027808e 0x173c01382830372 0xae006846308ae) (w 0x1ac046805d0ae5 0xb645a8139068e 0x175428f85a70805 0xac349854d005a))) (q (q (w 0x3c23188c3004a 0x7400680730036 0x5ac3498074804b 0x3c09c83790057) (w 0x9400680730036 0x173c0158026805b 0x6c22b800f0272 0x6e012800d00e6)) (q (w 0x74007813900f5 0x6e00d802d004a 0x6a44e986dd0111 0x34231854d1dca) (w 0x7600d8073001e 0x6415080d30ad5 0x1534192821b0366 0x340ae815502b2)))) (q (q (q (w 0x9602888b68033 0x2314461857f0f8e 0x274c30384cf0932 0x3400c8ee50352) (w 0x6c1478073001e 0x23141b080248033 0xa3c09c854d10da 0x9620487ad010e)) (q (w 0x1d8c67f820d0ba1 0xc942018023012e 0x64012800503da 0x1cc007800d003a) (w 0x33fa00cc01b034e 0x554192401d8086 0x10c00e8ee502d6 0x1cc007801b0032))) (q (q (w 0x3434a800d130e 0x1d02006c00d0d0e 0x22ec4448a451c7e 0x66109800f801a) (w 0x222425c81090639 0x1d0200dc8b51186 0x291400ec1d7182e 0x84c45d88c31112)) (q (w 0x22fc00687d91262 0x8540498a028047 0x24dc73d83ab060a 0x4404289d5050e) (w 0x1d040eb89470cb6 0x230c44488c5116e 0x265c30488111176 0x102c45f87d91262))))) (q (q (q (q (w 0x2e44364011948a 0x9e02681a0804b 0x22ec461801d1111 0x291445f87d91262) (w 0x9e0138238803b 0x99c2f385ed0411 0x174c45d8889004e 0x18243fa84090e06)) (q (w 0x8c006858d003a 0x22240c988bc8057 0x24c4016c8bb1186 0x3401588bf0fb2) (w 0x18e430381da8057 0xbec41e835f10aa 0xa2c0eb85ad07ae 0x204445d88c30212))) (q (q (w 0x3441687530c12 0xac45f8889051e 0xa8c1ec83408067 0xb408481d705f6) (w 0x1f64498858d1176 0x22244168753117e 0x8c019802b051e 0x6c41884023801a)) (q (w 0x3abc3af82a71172 0x21b463882fb03ea 0x1ecc0848e150396 0x22dc45a85a91606) (w 0x342c0458d9b0d12 0x16342e9802700f2 0x102438180230d36 0x22ec0eb882d0ea6)))) (q (q (q (w 0x8a2015c00d1112 0x182c2d881370dbe 0x20f401588bd15d2 0x22ec444828b03ae) (w 0x1f6449886b90046 0xc82015c8bf001a 0x70c1538e850d12 0x265c4468289050e)) (q (w 0x75c41687530fb2 0x84c7168224805b 0x1734748873b005a 0x250445b8b370786) (w 0x1e468580850a4e 0x174c2c688bb004e 0x2224016c4090e06 0xa9c3ca82108067))) (q (q (w 0x85450286fb0aee 0x8a406181050212 0x24cc2d785b1043e 0x2ba454281d70782) (w 0x24c445d88c5117a 0x1f4444480358fb2 0x22fc01987a91412 0x8e011800d0056)) (q (w 0x22340768e911e95 0x75c3ec89970e82 0xce10983448057 0xa8c15882a70056) (w 0x22ec0eb8e1505f6 0xa3c084882d0ea6 0xae45f800d1112 0xd0c0c740238046)))))))) (q (q (q (q (q (w 0x16342e3804e807b 0x197c08640438046 0x30c0828a05054e 0x16d449981370452) (w 0x222445e8ae903ae 0x1f6449888bb1186 0x10c023c82d13d6 0xc6a021c00d0d72)) (q (w 0x662918a230032 0x87c73f8e5f0fad 0x72c09b81f50452 0x2a140eb803f0fbe) (w 0x186c45d8889117a 0x1363ec89310d72 0x132027cecf1089 0x34021869b0032))) (q (q (w 0x9a00cc0230b1a 0x32013c4090e06 0x166445c4043817a 0xc7466d883d0972) (w 0x10c45a81091c2a 0x1d4c0118d0b1b36 0x1fc03c81d7105a 0x230c00685d3004e)) (q (w 0xbd2026c8891176 0x70a028c2a7060a 0x85c2c086f9181a 0x9c0618105043e) (w 0x1f6449882390e82 0x1d4c0eb805113d6 0x24c40184051905a 0x1bec75540318fb2)))) (q (q (q (w 0x30c08281fd043e 0x27ac11c89a90e82 0x24c40eb8597105a 0x254430540578fb2) (w 0x75c02880791a16 0x1e40478eb680a3 0x24243ef805706ea 0x24c430d805105b6)) (q (w 0x14600688bb0fb2 0x3842fb804b1405 0x12e3a088c10bc2 0x208436183fd1ef1) (w 0x16606585d905a6 0x1640ec80151265 0x1c0c11c81a101d2 0x27ac320881f0812))) (q (q (w 0x1f6449885b3105a 0x360a00ac6091022 0x225400a80790242 0x226c5a388991bbe) (w 0x27ac0288893058a 0x8c006804d105a 0x1b7c17d404d8032 0x34416875303ae)) (q (w 0xe140ff8e1480b3 0x1f7c2cb8e7f075a 0xb047b5405d83ae 0xdd46098d0a80c7) (w 0x1dfc02e863d00c6 0x186c74886fb0fb6 0x23c042808b0d36 0x16415885d3004e))))) (q (q (w 0x1d4c3ec89310dbe 0x1ba033c00d105a 0x13a035c4090e06 0x72c035804f80fe) (w 0x1342e3800d00ce 0x15a033c58d0046 0xc202bc0270b02 0xc6006807903ae)) (q (w 0xb445788a050095 0x135c17c82fb018e 0x3cdc49983ad06b6 0xc446788d70b02) (w 0x15c045808f010a 0x24c434d861b03ae 0xc641687530fb2 0x4b801a))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,139100167577754),(3,1761313),(6,46),(7,1058472370967593002),(8,343045836792523126750786100763803741650976),(9,846825948758482372526382702647),(10,1393961290849892361498300627416598313674473486),(11,4464630036425815547983),(12,76473044412653300257546272),(13,127248593081402659301122145),(14,9150666050926557913130),(15,74961665939354409436602438),(16,136904298397729),(17,8855473083362518974579),(18,68009715026029469582344220),(19,3911173644627768246286),(20,517271073432325552969222556467180849750049),(21,8855473083360773824545),(22,343046002946034982892440526422607548244000),(23,10552519494942027153437),(24,343046002966314916616013626080507443142688),(25,11946639403),(26,503678055721544838947599581731945821102112),(27,8302025745498205216843),(29,55497418982293728893644781306708639758),(30,626463856462953445856338190451),(31,139104395567159),(32,74962256307231159884374131),(33,215),(34,129207314276466),(35,614088990132318069372699926560),(37,41875732783973988844728225839905693728),(38,74961887138135013789163552),(39,75264524637575024002588687),(40,614091105900292552231383130144),(41,9150666050926625734753),(42,14698537099),(43,318542514434572906367846973927594685366286),(44,136896110321714),(45,11437499269896189689875),(46,4014621474257271621708025832087259142454370310),(47,1053945678844493871),(48,14161666199),(49,136894701158422),(50,614085967374745421759193399328),(51,581901338414182145813450776608),(54,103372308198052530582462551),(56,12765664863547799822362),(59,1139543211910078497),(65,9335137998014543798386),(72,1035928528602734689),(73,50029926727699),(74,1058466873409659014),(80,648596970684858415),(82,927820147581829167),(84,1085478023195885713),(90,4422102624257213091369524367876211),(94,1761327),(109,31435871780642546117820438),(115,15033630753),(116,58830448975883),(120,8671010166567827906707),(125,71032472540147878844317811),(126,9335110974217756729478),(134,1053968764427460658),(137,13872514559911175979096),(141,1117019166458962054),(142,1139547611097399374),(143,16711950369),(146,1085491219147202593),(147,463918595677175822),(148,527426233476203905599208038538),(166,103371201042080603333910550),(167,37480242601796606584487964),(169,432),(174,14698127515),(175,14698111123),(180,1117019163707097185),(183,114852565094406978030247963),(184,4612231017211802509372),(203,123709756276769),(210,157231907782670),(212,10470228001),(213,123709756276889),(220,16980091061),(225,222104838832168),(232,8080218893171848118294),(233,11437526317883373985814),(237,113647291730119498471891031),(243,76473708761177075190784115),(252,130870426294833415283015702),(276,2332742040212813377453618920423446),(281,37783396483986388672765985),(284,2147663886),(292,67707889196797712646012950),(293,103669853607938883508887577),(296,1540297598853333017),(303,117661637206151),(304,1085496714423672977),(326,4132304886632550826000),(327,704545),(333,544998782669348889),(335,72541895577494771071025199),(340,36574175471421784959795225),(347,1378164161628233746),(348,12685058205),(349,50029926785038),(352,47834259308566),(363,51513710409124042249651836107134205999),(377,1179681),(382,139103321661456),(390,9335106441476708581423),(396,27506272499037494252404765),(398,15533140412437671641110),(406,9298276037814301646908),(414,12617859226),(416,103366039781530),(417,16980091037),(428,139104932823221),(434,1117019163639832609),(452,113252852039702),(455,1008920128266493985),(457,35364179619045444489150503),(459,1040445326731444279),(461,50583642456138),(467,57128497300358411217584175),(468,8302021233648617103513),(472,168778189127695),(482,123702776389665),(491,93696215596118192817561625),(494,1053940179675463727),(499,109416273159295822887477290),(504,10469916705),(505,8633846428353745231919),(508,1053956123802296367),(511,15502598167),(516,428),(521,104584702257691367991533587),(526,113812741644303),(552,12617859219),(563,120960977617053),(580,63779392602162),(583,1288072927291588630),(587,8265073670418691309601),(589,1540279456911474710),(619,2147696662),(637,1558295504352788506),(649,123705326714913),(653,43433863675930),(659,9298240006267967594703),(666,120410080772243),(669,139100369076378),(673,123709756244001),(676,932323194030407702),(677,16980091048),(678,10537361542),(680,1139511322314227851),(683,986405979695439987),(686,12322888959833657655343),(687,3247018808627060539418),(710,15436898419),(713,7637438494102201303062),(720,8523382164185217736858),(733,4206091864026900660242),(734,10552596076484711604256),(739,132506923581613),(741,8338914725095779025010),(742,50032745381907),(750,12148097178),(753,100617327558790),(764,8670816491989286207622),(765,139100503122067),(772,413),(774,9335137989766931775669),(786,1657386792527921200),(805,6145825153060858341837383464468486),(820,9335174029561348718773),(828,15100780697),(834,130307833176253),(840,1499250),(851,1693419987324829752),(865,1711436585663037500),(886,213856219643910),(893,224851335921670),(894,1842038771873669164),(897,3514655),(907,1080993117883187297),(913,3547423),(928,463901001343385614),(930,3547439),(937,3449143),(939,23878351220449002249256982),(940,3547447),(957,123708950970510),(958,139103322202145),(965,3481935),(966,3514703),(972,3383639),(980,416),(981,981898528690495634),(982,3514715),(985,1288077325875019802),(989,127007485706326),(990,48384350666807),(995,4612231017210795745367),(1000,3416427),(1004,424),(1013,284757040223115861970487869462),(1034,3449209),(1035,123709890977992),(1041,65289410557456870878118033),(1046,420),(1064,117659959230487),(1080,30790016974870),(1094,26391433527334),(1110,8634112177563386011744),(1129,56826788987135334107013435265665548294),(1134,8053899350),(1161,74962293200719308108980422),(1170,113643491678320666228826199),(1171,65288746528713412862705809),(1176,3481959),(1187,11142297321521979711530),(1188,8670983144970533838963),(1201,121504357154906),(1202,7626493056676983223126425174900808),(1205,1139543212648317130),(1207,63779392733266),(1212,2744623),(1219,1892466),(1221,8302021239149329752179),(1227,3481903),(1228,1914056233065955342),(1229,1697887849535553558),(1230,3449175),(1236,463901001410535438),(1242,213310893555784),(1248,127008023109774),(1252,2941271),(1259,15032655897),(1267,43433863675926),(1269,3449203),(1281,1918659564040838266886),(1288,111829881547431942942285874),(1294,8671010166567827783815),(1297,1139543212648317098),(1298,126458200178759),(1313,3481963),(1336,16107307087),(1345,128650578813027),(1346,128658296430691),(1349,563016481593032760),(1350,1745010702),(1353,8080637785666051260531),(1380,3514711),(1384,9150593986729276547159),(1385,114852565067381536404766771),(1390,1035945575932575944),(1391,1035948325181448397),(1397,1540279456911474743),(1405,15100805209),(1412,1135039612953886924),(1417,26297235985448724523532298),(1438,198467486580808),(1450,30830486416546749686562822),(1452,120960977616923),(1453,1058466323519627468),(1457,1558314196654506013),(1467,114852565094406983399596124),(1494,1135039612953878729),(1497,130304208887976),(1500,121510733349021),(1503,1540294300318351379),(1538,986399382491603098),(1540,129207784562827),(1543,1288077325875019790),(1545,13893156879),(1556,139104396075184),(1594,8154019390161777516627),(1612,123705595469969),(1645,136351656902713),(1649,299598718729367594470465421318),(1651,1049465171377447046),(1652,1035947225669755014),(1662,16107962574),(1663,15033565217),(1669,13824811023),(1708,13577348635934797389872),(1726,123709756276893),(1741,129207314800782),(1743,9150598488137263218840),(1802,1396163716999208998),(1854,1612416773058781222),(1856,132505983983792),(1862,136904298463389),(1864,222654258888719),(1879,136904298438801),(1894,108202661326189092844003375),(1906,15033663521),(1934,132506654679185),(1940,103912171069467),(1941,1396214294466838550),(1949,2039922),(1957,14905478146905801613352),(1977,132506252083360),(1998,1499256),(2005,12765664862997775466522)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2563740 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x1c0c34d8c0f11b9 0xcf2035c04b0812 0xa64317825d1766 0x1fc02788450396) (w 0x19c006804b00d6 0x2224011804d0032 0x7ec120828c8033 0x1d02025c9a90e82)) (q (w 0x108445940338066 0x17431e806306ea 0x3a4437d87db0efe 0x1e4045808f010a) (w 0xac41b2869b0066 0x24c43a982fb0546 0x340eb87d9105a 0xa3c44481090c36))) (q (q (w 0x6645d80230032 0x186c17980a70095 0x34133801c8047 0xce10985dc803b) (w 0x75c00c801d111a 0x22ec00685d3004e 0x164151853a803b 0x7600c801d1176)) (q (w 0x73c4468289117d 0x340078010809b 0x3e00c85dd0426 0x134007802d117d) (w 0x6400e85dd0426 0x11a007c889001a 0x4635c81b90cd2 0x20b44f58a430069)))) (q (q (q (w 0x222400888bf0fb2 0x3e00c800d001e 0x2312008c1d71119 0x1dfc3ee805d15a6) (w 0xac41a086fb068e 0x179c2f680590546 0x207c2c680110426 0x1d4c3ec89310c12)) (q (w 0x214047808b105a 0x1a6c00685d3004e 0x18c473e8c12803b 0xa14016c00d1a16) (w 0x75c007861b003a 0x22ec01387d91262 0x338a00ec00d0ba6 0x22dc12182d70b9a))) (q (q (w 0x342c32d8d9b0d86 0x265c304881f1186 0x1e441687530fb2 0x231401380850116) (w 0xf0c00680110ba6 0x84c2f385eb0bda 0xb201ac00d0022 0xa143ec893103ae)) (q (w 0xb3c007801d006a 0x22ec013858d0032 0x16a00ec00d0ba6 0xcc008402781fe) (w 0x84c1428010805b 0x22ec00e8a231852 0x2224007858d001a 0x9a40138e90803b))))) (q (q (q (q (w 0x1f74541805c8067 0x22c04786fb0efe 0x1a6c0eb861b004e 0xc402840358092) (w 0x3445d801d001e 0x26a401a80468063 0x1d4c3ec89310022 0x472008c6b9105a)) (q (w 0xd6402b808f1d02 0xa1430d800d0d36 0xc435c8011008e 0x7400780191176) (w 0x22ea007c889001a 0x64444800d005a 0x1d7c4eb83108023 0x1e40198d0b0ef6))) (q (q (w 0x1d4c70a81fb0046 0x75c1b2882d0d36 0xa3c167800d1176 0x6400781a71112) (w 0xac00740118022 0x2f445a400f8022 0x4e400684d70212 0x22ca00cc889001e)) (q (w 0x1e43d988b51382 0x760a98723011e 0x8a41a081f50a95 0x1d6417d82a30426) (w 0x3d2c136402b82a6 0x3a44168802b009a 0x1d6401382fb05f2 0x230a013c1530e8a)))) (q (q (q (w 0xa9c43883050d0e 0x67404580851406 0xe4a015c00d039e 0x126c24484770756) (w 0x31c0648bbf10e2 0x164c2f985f10056 0x1024564802704d6 0x22fc0ce8139001a)) (q (w 0x7403c89c1116a 0x342c45e800d0032 0x12e463a4027801a 0xe5c45a82c10c1a) (w 0x6e43498375071a 0x230c78e81cb0842 0x1fc03c86b9107a 0x6740068687007e))) (q (q (w 0x1c8c3d987ba8057 0x342c03c802b02a6 0x9e00c800d004e 0x9c015c3ff0471) (w 0x3f2013c8890032 0xac00c402d943a 0x1522018c00d1a16 0x1e401688b70892)) (q (w 0x1a4c45a81090472 0x22240188019004e 0xb62128b3c804f 0x6dc0c883f30679) (w 0xd1c287817310da 0x2154538832d16ee 0x4e446188bd117e 0x644e080308067)))))) (q (q (q (q (q (w 0x3abc45c403580f2 0x22dc01787eb10da 0x1024381807f107a 0x6f4012403f801a) (w 0x19441e802f029a 0x2b24381840b1186 0x1e4205803f0812 0xd445a800d00fe)) (q (w 0x3400e819d1b36 0xc401580790b22 0x7fc31240258032 0x9ac133822905f2) (w 0x22f41e185ef0bbe 0x54c3ac8079083e 0x1ea43e886090fea 0x740ce88bf001a))) (q (q (w 0x2314006802b004a 0x7600c80270062 0x2b441d5809316a9 0x7e45a8249003e) (w 0x112418c81bb10d9 0x22e2015c8b7107a 0x22d408488c303a2 0x157a017c6870d26)) (q (w 0x15cc258847f16b2 0x108440b837306ea 0x1e40178bad1316 0x1a4c45a81090472) (w 0x424205801e805f 0x7e0458085116a 0x107c3bd83c30055 0x1e403f802f003e)))) (q (q (q (w 0x7434385910472 0x1a4c45a8109004e 0x3400c8031004a 0x7634a80199112) (w 0x6200fc6970031 0xdc2ae40258d16 0x5c080803a804f 0x22d41c48a250a36)) (q (w 0x22ec4598d0b1186 0x94015c4090f1a 0x742e9800d003e 0x9400e8040805f) (w 0x25ba017c02f0032 0x25e41374015802a 0x30a445a82850aba 0x288c34b83c30426))) (q (q (w 0xc6459800d12d6 0xa8c4da865d0219 0xc005830d0dda 0x230c0b484250852) (w 0x14c401388b48007 0xcf2005c8b303ce 0xf9c45b82131e52 0x1f4400188b90016)) (q (w 0x3a43c681390182 0x10244f3851b0f52 0x231401888bd150a 0x22ec459800d0b1a) (w 0x174c34b802a8007 0x22f454280148017 0x230c001865b0016 0x641788d0b1176))))) (q (q (q (q (w 0x9400e800d005e 0x178c0af83dc8007 0x2e00680550012 0x3402a85e307b9) (w 0x25435c8962802b 0x2312013c4ef0a4e 0xaec5b1807f05fa 0x94442a867910da)) (q (w 0x22d445b88b90892 0x1eb4564800d1186 0x9c34b802b8812 0x97a013c58d00a6) (w 0x9e013802f8d2e 0x9c00580530055 0xc012801d0d2e 0x64001802f0032))) (q (q (w 0x230c08988c4804f 0xe9c0548adc805f 0x24050815f0a6a 0x341f085bd083e) (w 0xc6604825f0b8e 0xc412f81690055 0x1c0c2c680270d2e 0xc012801d0812)) (q (w 0x97c08d402b8032 0x11443d5833c8063 0x2c24342854707f2 0x18a41b6857304b2) (w 0x339c1d18ce90c62 0x97c00580311226 0x9c00e802b003e 0x940018019001a)))) (q (q (q (w 0x2e0ae803c8007 0x21b200cc77d0005 0xa6c0b788550752 0x22cc46188c5091e) (w 0x1c0c08481a7001a 0xa3c304881f0812 0x33f44a480190006 0x1a1c0018889000e)) (q (w 0x1c00d88b8803b 0xb042138b128037 0x12d422484130296 0x22fc18e88b7091e) (w 0x1c0c08488b31186 0x20b420487ad1592 0x2224003801d003f 0x1a1c0068003051e))) (q (q (w 0x3b9400580e6803b 0xc00381a70032 0xa6c01988c48017 0x22cc461800b091e) (w 0x102438188890212 0xc1478609103e 0x6600e8687001a 0x1c00c8687003d)) (q (w 0x34001828f1112 0x110c01685b88033 0x2bac01783ad060e 0x22e425c87bd1516) (w 0x230c14d88550356 0x182456488110d0e 0x22cc00588c50812 0x1644001828f034e))))))) (q (q (q (q (q (q (w 0x32640a6401d8c36 0x21b434388c30036 0x102441681411592 0xbcc68588b7151a) (w 0x741478109001a 0x6600188890032 0x22240848d0b1519 0x4e40068003051e)) (q (w 0x1a5400cc019001e 0x22dc00b8f9c803b 0x5e14788bb1166 0xe405281890165) (w 0x155c60280050a6a 0x49c1e1850b1526 0x69c77280e702ba 0x65c047828f000e))) (q (q (w 0x7445d81a7001a 0x5c00188b305e6 0x160018019003a 0x4a200bc15d0b41) (w 0xdcc233845b00c2 0x33fc02a81a71772 0xa200cc0e71dca 0xd1c34a8609103e)) (q (w 0x1a1c45f88c302e2 0x1400b83e1117a 0x3b940ae800b118a 0xe3c00a401d8006) (w 0x742c6800f0a4e 0x140018ee502ba 0xc2a1801d8016 0x7400181a71afa)))) (q (q (q (w 0x1c07880fa803b 0x13ea00fc15d0006 0x10243d68a8d083a 0x6e00d882c804b) (w 0x7400186870d2a 0x20b457d831c804f 0x22240848007034e 0x9c001801d051e)) (q (w 0xdd401240278d2a 0xfd40a740258582 0x3eac1d5856708ea 0x2bac09c82c100e2) (w 0x2b24444800f0212 0x112401384090f5a 0x92014c003051e 0x222400781090272))) (q (q (w 0x22dc2248027000a 0x1a2c001828f003a 0x15440e2829e801f 0x2424b854d00d2) (w 0x1ae4014838f0bf6 0x33fc00281a7001a 0x3b940b6801d116e 0x196c0ed40298006)) (q (w 0x3c4618029118a 0x182440888bb117e 0x3e001828f004e 0xc00783c5116d) (w 0x2eb400c400f803a 0x2c00b801f07aa 0xc772800f000a 0x2c343801a8017))))) (q (q (q (q (w 0x92005c6950006 0x4e40ae88b70892 0xa3c44480110212 0xc0058ee5000a) (w 0x3944114011801e 0x3ec00c8b5b021e 0x15340038adf002a 0x3b9400582f301ce)) (q (w 0xc0028011071e 0x72c05a8926802b 0x178c15c810f01ca 0x302413085f90012) (w 0x2312004c54d0b1a 0x28443e382a30002 0x22dc00488bd115a 0x230c048854d002a))) (q (q (w 0xe3c41689eb0d16 0x39c00588bb0022 0x1414780071dca 0x6001800f05e6) (w 0x106422483c30735 0x143c29983b5116e 0x47c2bc81a91b3e 0x69c00081250af6)) (q (w 0x3c001828f000e 0xe79d8001800a 0x261a002c0010d21 0x39c1c440098002) (w 0x2e006804310a2 0x22ec07c81d70ead 0x3e42a88891166 0x3e4008c1f902a5)))) (q (q (q (w 0x22ec1258012802b 0x3cec66d401390aa 0x40068009001e 0x44c38012801f) (w 0x222474688c3001a 0x69c003828f07e2 0x140058001001e 0x230c0eb82a8800f)) (q (w 0x215444488bf1176 0x222400a88ba8017 0x4348800d10aa 0x1e44cc400f8012) (w 0x3dcc3bd8755050a 0x22ec00581d707ae 0x69c00688550012 0x1c3488889051e))) (q (q (w 0x39c01088c30002 0x440064007801e 0x10c45a81090002 0x2e00488891176) (w 0x20c38b400f800a 0x41f888b9008a 0x266c3534011801e 0x1c8c0a381a48027)) (q (w 0x165c06d87d50b76 0xc1c37e87cb0b0e 0x11cc5754015860a 0x20544ce892512ca) (w 0x9c421b84330e7e 0x4c0008015050e 0x12e400681d70b5a 0x272457540158212)))))) (q (q (q (q (w 0x3a442c3844b0b2e 0x437e81c30f96 0x75c0098305060e 0x234a009c109001a) (w 0x5e08487f50f32 0x91c1fd864b128d 0x4c14380171ab2 0x16b400a808b010a)) (q (w 0x4e00684b90212 0x5630180770dad 0x22ec0088013116d 0xa3c2e988b90012) (w 0x22fc00188c30d72 0x41f88343002a 0x22fa008c889001e 0x22e400888c50466))) (q (q (w 0x17aa008c00f1112 0x3b3410983c30afe 0x1e2c49882730aba 0x342c3d1879f0e8a) (w 0x75c14788b300da 0x4e006800f1112 0x108418280790095 0x1ef43a983751c2a)) (q (w 0x4430d8013105a 0x75c00188c30972 0x3445c80091176 0xa3c4448cff014e) (w 0x19e40034011801e 0x41f880050022 0x75c7954005801e 0x242c588bb0b96)))) (q (q (q (w 0x22e425c8aeb087e 0x1d4c08480031186 0x14006882d133a 0xfc40ae828f1112) (w 0x17a008c00f0002 0xc1415185bb047e 0x75c0e98e1505f6 0x2bac22580091176)) (q (w 0xc46188b90972 0x20b44ce87530212 0xa3c4448005001a 0xfc41a18011116e) (w 0x8a002c001001e 0x22fc18282b70762 0x75c1198e1505f6 0x2bac22580091176))) (q (q (w 0x230c00088b90972 0x26743a981090006 0xa3c444800d105a 0x144628011116e) (w 0xe0008691001e 0x1c00085130015 0x86910006 0x0)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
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
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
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
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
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
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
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
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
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
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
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
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h31 h32 h40 h55 h59 h61 h79 h95 h96 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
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
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u97 := (R (R Z4066 u32 32) u96 96)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have good : Claims4 f s2563740 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3840,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R u82 Z997 82),(R u98 Z1937 98),(R Z2779 u50 50)⟩,⟨⟨(R u15 Z309 15),Z3960,(R u15 Z309 15),(R u15 Z309 15)⟩,(R (R Z1180 u95 95) u119 119),(R u98 Z2148 98),(R Z3016 u114 114)⟩,⟨⟨(R u15 Z525 15),Z4155,(R u15 Z525 15),(R u15 Z525 15)⟩,(R Z1388 u95 95),Z2311,Z3335⟩,⟨Z706,Z1765,Z2499,Z3661⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3874,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1043,(R (R (R Z2009 u104 104) u111 111) u119 119),Z2872⟩,⟨⟨(R Z347 u79 79),Z4054,(R Z347 u79 79),(R Z347 u79 79)⟩,(R Z1234 u96 96),(R u123 Z2199 123),(R Z3092 u59 59)⟩,⟨(R Z564 u79 79),Z1447,Z2342,Z3465⟩,⟨(R (R u15 Z748 15) u31 31),(R Z1795 u97 97),Z2630,Z3722⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3908,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u18 Z1077 18),Z2065,(R (R Z2934 u59 59) u61 61)⟩,⟨⟨(R u1 Z417 1),(R (R Z4076 u32 32) u96 96),(R u1 Z417 1),(R u1 Z417 1)⟩,Z1271,Z2235,(R Z3198 u61 61)⟩,⟨(R u15 Z622 15),(R (R Z1497 u95 95) u125 125),Z2368,Z3540⟩,⟨(R (R Z827 u79 79) u96 96),(R Z1850 u104 104),Z2680,Z3763⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3935,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1126,Z2109,Z2971⟩,⟨⟨Z455,Z4120,Z455,Z455⟩,(R u82 Z1319 82),Z2265,(R u63 Z3265 63)⟩,⟨Z664,(R Z1548 u96 96),(R u63 (R u15 Z2402 15) 63),Z3591⟩,⟨Z949,Z1892,(R (R Z2726 u55 55) u61 61),Z3803⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3847,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R u82 Z1007 82),(R Z1955 u104 104),Z2787⟩,⟨⟨Z316,(R (R Z4035 u32 32) u96 96),Z316,Z316⟩,Z1189,(R u98 Z2157 98),(R u127 (R u123 Z3050 123) 127)⟩,⟨⟨(R u15 Z531 15),Z4160,(R u15 Z531 15),(R u15 Z531 15)⟩,Z1404,(R (R Z2325 u111 111) u125 125),Z3385⟩,⟨Z717,(R Z1770 u33 33),Z2525,Z3683⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3881,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1053,(R u40 Z2016 40),(R (R (R Z2906 u104 104) u119 119) u128 128)⟩,⟨⟨Z382,Z4060,Z382,Z382⟩,Z1242,Z2211,(R u123 Z3099 123)⟩,⟨Z590,Z1464,Z2354,Z3489⟩,⟨(R u15 Z778 15),(R u40 (R u34 Z1800 34) 40),(R Z2643 u119 119),Z3737⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3914,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 Z1087 18),Z2076,(R u123 Z2941 123)⟩,⟨⟨(R u1 Z424 1),Z4104,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1280,Z2243,Z3220⟩,⟨(R u15 Z632 15),Z1507,Z2374,Z3559⟩,⟨(R u82 Z910 82),Z1866,Z2692,Z3773⟩⟩,⟨⟨⟨Z275,Z3944,Z275,Z275⟩,Z1135,(R Z2115 u97 97),(R Z2989 u50 50)⟩,⟨⟨Z489,Z4127,Z489,Z489⟩,(R u82 Z1328 82),Z2269,(R u63 Z3270 63)⟩,⟨(R Z668 u79 79),(R u34 Z1723 34),(R u40 Z2449 40),Z3601⟩,⟨Z960,(R Z1900 u97 97),(R (R Z2750 u119 119) u125 125),Z3809⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3858,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1021,(R u40 Z1965 40),Z2795⟩,⟨⟨Z323,Z4041,Z323,Z323⟩,Z1212,Z2166,(R u127 (R u123 Z3057 123) 127)⟩,⟨⟨Z542,Z4164,Z542,Z542⟩,(R Z1420 u32 32),Z2330,Z3439⟩,⟨Z721,Z1780,Z2594,Z3690⟩⟩,⟨⟨⟨Z174,Z3885,Z174,Z174⟩,Z1064,(R u40 Z2021 40),(R (R (R Z2910 u104 104) u119 119) u128 128)⟩,⟨⟨Z396,Z4064,Z396,Z396⟩,Z1251,Z2223,(R u123 Z3106 123)⟩,⟨Z614,(R (R Z1473 u31 31) u61 61),Z2358,Z3496⟩,⟨(R u15 Z784 15),(R u40 (R u34 Z1811 34) 40),Z2654,Z3745⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3923,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z1107 82),(R Z2086 u33 33),(R u123 Z2953 123)⟩,⟨⟨(R u65 Z440 65),Z4110,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u18 Z1290 18),Z2254,(R (R Z3224 u125 125) u128 128)⟩,⟨Z638,Z1532,(R u63 Z2385 63),Z3574⟩,⟨Z924,(R Z1875 u33 33),(R Z2699 u114 114),Z3789⟩⟩,⟨⟨⟨(R Z294 u66 66),Z3950,(R Z294 u66 66),(R Z294 u66 66)⟩,(R (R Z1154 u31 31) u55 55),(R u34 Z2122 34),Z2997⟩,⟨⟨(R Z510 u66 66),Z4132,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1341,Z2283,Z3319⟩,⟨Z675,(R u98 Z1739 98),Z2474,Z3633⟩,⟨(R Z966 u81 81),Z1905,Z2756,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3864,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1032,(R (R (R Z2005 u104 104) u111 111) u119 119),(R Z2805 u114 114)⟩,⟨⟨Z333,Z4048,Z333,Z333⟩,Z1224,(R Z2191 u59 59),(R u123 Z3068 123)⟩,⟨Z558,Z1430,Z2335,Z3460⟩,⟨(R u15 Z726 15),Z1790,(R (R Z2619 u55 55) u59 59),Z3716⟩⟩,⟨⟨⟨Z185,Z3901,Z185,Z185⟩,(R Z1071 u81 81),(R u40 Z2029 40),Z2921⟩,⟨⟨(R Z404 u104 104),(R (R Z4070 u32 32) u96 96),(R Z404 u104 104),(R Z404 u104 104)⟩,Z1262,Z2229,Z3177⟩,⟨Z618,Z1490,Z2363,Z3517⟩,⟨Z816,(R u98 Z1829 98),(R Z2670 u50 50),Z3758⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3929,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1115 82),Z2096,Z2965⟩,⟨⟨(R u65 Z447 65),Z4114,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u18 Z1302 18),Z2258,(R Z3228 u125 125)⟩,⟨Z652,Z1536,(R u63 Z2396 63),Z3579⟩,⟨Z936,Z1882,Z2719,Z3794⟩⟩,⟨⟨⟨Z300,Z3956,Z300,Z300⟩,Z1161,(R u34 Z2134 34),Z3004⟩,⟨⟨(R u15 Z518 15),Z4139,(R u15 Z518 15),(R u15 Z518 15)⟩,(R (R Z1366 u31 31) u59 59),(R Z2300 u61 61),Z3325⟩,⟨Z700,Z1752,(R (R (R Z2485 u104 104) u111 111) u128 128),Z3641⟩,⟨(R u18 Z974 18),(R u40 (R u34 Z1916 34) 40),Z2767,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3841,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z998 82),(R u98 Z1938 98),Z2781⟩,⟨⟨Z310,Z4017,Z310,Z310⟩,(R (R Z1181 u95 95) u119 119),(R u98 Z2151 98),(R Z3017 u114 114)⟩,⟨⟨Z528,Z4156,Z528,Z528⟩,Z1394,Z2320,Z3337⟩,⟨Z713,Z1766,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3665⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3875,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1044 u17 17),(R (R Z2010 u111 111) u119 119),(R u40 Z2873 40)⟩,⟨⟨(R Z348 u79 79),Z4055,(R Z348 u79 79),(R Z348 u79 79)⟩,Z1235,(R u123 Z2204 123),(R Z3093 u59 59)⟩,⟨Z565,Z1452,Z2343,Z3467⟩,⟨(R (R u15 Z749 15) u31 31),(R Z1796 u97 97),(R u123 Z2635 123),Z3724⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3909,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u18 Z1081 18),Z2067,(R (R Z2935 u59 59) u61 61)⟩,⟨⟨(R u1 Z420 1),(R (R Z4077 u32 32) u96 96),(R u1 Z420 1),(R u1 Z420 1)⟩,Z1273,Z2239,(R Z3199 u61 61)⟩,⟨Z628,(R Z1498 u125 125),Z2369,Z3542⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1852,Z2683,Z3764⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3936,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1129,(R Z2111 u97 97),Z2972⟩,⟨⟨(R Z483 u2 2),Z4122,(R Z483 u2 2),(R Z483 u2 2)⟩,(R u82 Z1322 82),Z2266,(R u63 Z3266 63)⟩,⟨(R Z665 u79 79),(R Z1552 u96 96),Z2435,Z3594⟩,⟨Z950,Z1893,Z2736,Z3805⟩⟩⟩,⟨⟨⟨⟨Z88,Z3848,Z88,Z88⟩,(R u82 Z1008 82),Z1958,Z2788⟩,⟨⟨(R u15 Z317 15),Z4038,(R u15 Z317 15),(R u15 Z317 15)⟩,Z1192,(R u98 Z2158 98),(R u127 (R u123 Z3051 123) 127)⟩,⟨⟨Z532,Z4161,Z532,Z532⟩,Z1410,(R (R Z2326 u111 111) u125 125),Z3412⟩,⟨Z718,Z1777,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3684⟩⟩,⟨⟨⟨Z139,Z3882,Z139,Z139⟩,Z1057,(R u40 Z2018 40),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z384,Z4061,Z384,Z384⟩,Z1245,(R u123 Z2212 123),(R u123 Z3100 123)⟩,⟨Z593,(R (R Z1469 u31 31) u61 61),Z2355,Z3491⟩,⟨(R u15 Z779 15),(R u34 Z1801 34),Z2647,Z3738⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3916,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z1089 18),Z2077,(R u123 Z2942 123)⟩,⟨⟨(R u1 Z426 1),Z4105,(R u1 Z426 1),(R u1 Z426 1)⟩,(R Z1285 u81 81),Z2250,Z3221⟩,⟨(R u15 Z633 15),Z1509,Z2375,Z3560⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1867,Z2693,Z3774⟩⟩,⟨⟨⟨Z277,Z3945,Z277,Z277⟩,Z1141,(R Z2116 u97 97),(R Z2990 u50 50)⟩,⟨⟨Z497,Z4128,Z497,Z497⟩,(R u82 Z1329 82),Z2270,(R u63 Z3272 63)⟩,⟨(R Z670 u79 79),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u40 Z2450 40),Z3613⟩,⟨Z961,(R Z1901 u97 97),(R (R Z2752 u119 119) u125 125),Z3810⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3859,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1023,Z1971,(R Z2800 u114 114)⟩,⟨⟨Z329,Z4044,Z329,Z329⟩,Z1214,Z2170,(R u127 (R u123 Z3061 123) 127)⟩,⟨⟨Z546,Z4166,Z546,Z546⟩,Z1423,Z2331,Z3445⟩,⟨Z722,Z1781,Z2597,Z3704⟩⟩,⟨⟨⟨Z175,Z3886,Z175,Z175⟩,Z1065,(R u40 Z2025 40),(R (R Z2911 u104 104) u128 128)⟩,⟨⟨(R Z401 u104 104),(R (R Z4067 u32 32) u96 96),(R Z401 u104 104),(R Z401 u104 104)⟩,Z1254,Z2224,Z3111⟩,⟨Z615,Z1478,Z2359,Z3498⟩,⟨(R u15 Z786 15),(R u40 (R u34 Z1812 34) 40),Z2655,Z3747⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3924,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z1109 82),(R Z2089 u33 33),(R u123 Z2954 123)⟩,⟨⟨(R u65 Z441 65),Z4111,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u18 Z1293 18),Z2255,(R (R Z3225 u125 125) u128 128)⟩,⟨Z643,Z1533,(R u63 Z2388 63),Z3575⟩,⟨Z926,(R Z1877 u33 33),Z2700,Z3791⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3951,(R Z296 u66 66),(R Z296 u66 66)⟩,(R (R Z1155 u31 31) u55 55),(R u34 Z2125 34),Z2998⟩,⟨⟨Z512,Z4135,Z512,Z512⟩,Z1344,Z2294,Z3321⟩,⟨Z681,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R (R Z2482 u104 104) u111 111) u128 128),Z3635⟩,⟨(R Z967 u81 81),(R u40 (R u34 Z1906 34) 40),Z2757,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3866,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1037,(R (R Z2006 u104 104) u111 111),Z2859⟩,⟨⟨Z336,Z4049,Z336,Z336⟩,Z1227,(R Z2193 u59 59),Z3071⟩,⟨(R Z560 u79 79),Z1436,Z2337,Z3462⟩,⟨(R u15 Z729 15),Z1791,(R (R Z2620 u55 55) u59 59),Z3718⟩⟩,⟨⟨⟨Z186,Z3902,Z186,Z186⟩,(R Z1072 u81 81),(R u40 Z2031 40),Z2922⟩,⟨⟨(R Z405 u104 104),(R (R Z4073 u32 32) u96 96),(R Z405 u104 104),(R Z405 u104 104)⟩,Z1264,Z2230,Z3194⟩,⟨(R u15 Z619 15),(R Z1494 u95 95),Z2364,Z3524⟩,⟨Z818,(R u98 Z1839 98),(R Z2673 u50 50),Z3759⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3930,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1119 82),Z2097,Z2966⟩,⟨⟨(R u65 Z449 65),Z4115,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u18 Z1303 18),Z2259,(R Z3229 u128 128)⟩,⟨Z653,Z1545,(R u63 (R u15 Z2398 15) 63),Z3582⟩,⟨Z937,Z1886,(R (R Z2721 u55 55) u61 61),Z3799⟩⟩,⟨⟨⟨(R u15 Z302 15),Z3957,(R u15 Z302 15),(R u15 Z302 15)⟩,(R (R Z1177 u95 95) u119 119),(R u34 Z2135 34),Z3010⟩,⟨⟨(R u15 Z519 15),Z4140,(R u15 Z519 15),(R u15 Z519 15)⟩,(R (R Z1367 u31 31) u59 59),(R Z2302 u61 61),Z3327⟩,⟨Z701,Z1754,(R (R (R Z2486 u104 104) u111 111) u128 128),Z3642⟩,⟨(R u18 Z981 18),(R u40 (R u34 Z1917 34) 40),Z2768,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3843,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z999 82),(R u98 Z1948 98),Z2782⟩,⟨⟨(R u15 Z314 15),(R (R Z4019 u32 32) u96 96),(R u15 Z314 15),(R u15 Z314 15)⟩,Z1182,(R u98 Z2152 98),(R u127 (R u123 Z3045 123) 127)⟩,⟨⟨(R u15 Z529 15),Z4157,(R u15 Z529 15),(R u15 Z529 15)⟩,Z1398,(R (R Z2323 u111 111) u125 125),Z3339⟩,⟨Z715,(R Z1768 u33 33),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3670⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3879,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1048 u17 17),(R u40 Z2013 40),(R Z2881 u55 55)⟩,⟨⟨(R Z352 u79 79),Z4056,(R Z352 u79 79),(R Z352 u79 79)⟩,Z1236,(R u123 Z2206 123),(R Z3094 u59 59)⟩,⟨Z575,Z1453,Z2345,Z3472⟩,⟨(R (R u15 Z750 15) u31 31),(R Z1798 u97 97),Z2636,Z3733⟩⟩,⟨⟨⟨Z194,Z3912,Z194,Z194⟩,(R u18 Z1082 18),Z2070,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨(R u1 Z421 1),(R (R Z4078 u32 32) u96 96),(R u1 Z421 1),(R u1 Z421 1)⟩,Z1274,Z2240,(R Z3200 u61 61)⟩,⟨(R u15 Z630 15),(R (R Z1499 u95 95) u125 125),Z2370,Z3543⟩,⟨(R u82 Z906 82),Z1854,Z2690,Z3765⟩⟩,⟨⟨⟨Z244,Z3938,Z244,Z244⟩,Z1130,(R Z2112 u97 97),Z2977⟩,⟨⟨Z486,Z4123,Z486,Z486⟩,(R u82 Z1323 82),Z2267,(R u63 Z3267 63)⟩,⟨(R Z666 u79 79),(R u34 Z1719 34),(R u40 Z2446 40),Z3595⟩,⟨Z951,Z1894,(R (R Z2747 u119 119) u125 125),Z3806⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3849,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1009 82),(R u40 Z1959 40),Z2793⟩,⟨⟨(R u15 Z318 15),Z4039,(R u15 Z318 15),(R u15 Z318 15)⟩,(R Z1208 u32 32),(R u98 Z2160 98),(R u127 (R u123 Z3055 123) 127)⟩,⟨⟨Z536,Z4162,Z536,Z536⟩,Z1414,(R (R Z2328 u111 111) u125 125),Z3422⟩,⟨Z719,Z1778,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3686⟩⟩,⟨⟨⟨Z172,Z3883,Z172,Z172⟩,Z1058,(R u40 Z2019 40),(R (R Z2908 u104 104) u119 119)⟩,⟨⟨Z387,Z4062,Z387,Z387⟩,Z1247,(R u123 Z2216 123),(R u123 Z3101 123)⟩,⟨Z612,(R (R Z1470 u31 31) u61 61),Z2356,Z3493⟩,⟨(R u15 Z781 15),(R u34 Z1802 34),Z2652,Z3739⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3917,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z1094 18),Z2080,Z2948⟩,⟨⟨(R u65 Z434 65),Z4108,(R u65 Z434 65),(R u65 Z434 65)⟩,(R Z1286 u81 81),Z2252,Z3222⟩,⟨(R u15 Z634 15),Z1510,Z2377,Z3561⟩,⟨Z917,Z1868,(R Z2696 u114 114),Z3786⟩⟩,⟨⟨⟨Z287,(R (R Z3946 u32 32) u96 96),Z287,Z287⟩,(R (R Z1151 u31 31) u55 55),Z2117,(R Z2991 u50 50)⟩,⟨⟨Z498,Z4129,Z498,Z498⟩,(R u82 Z1331 82),Z2273,Z3317⟩,⟨Z671,(R u98 Z1735 98),(R u40 Z2453 40),Z3620⟩,⟨Z962,(R Z1903 u97 97),Z2753,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3860,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1025,(R Z1984 u55 55),(R Z2802 u114 114)⟩,⟨⟨Z330,Z4045,Z330,Z330⟩,Z1215,Z2174,(R u127 (R u123 Z3062 123) 127)⟩,⟨⟨Z547,Z4167,Z547,Z547⟩,Z1424,Z2332,Z3451⟩,⟨Z723,Z1782,(R (R Z2615 u55 55) u59 59),Z3706⟩⟩,⟨⟨⟨Z176,Z3895,Z176,Z176⟩,Z1069,(R u40 Z2026 40),Z2912⟩,⟨⟨(R Z402 u104 104),(R (R Z4068 u32 32) u96 96),(R Z402 u104 104),(R Z402 u104 104)⟩,(R Z1256 u17 17),Z2226,Z3112⟩,⟨Z616,Z1479,Z2361,Z3500⟩,⟨(R Z803 u32 32),(R u98 Z1827 98),Z2656,Z3749⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z3925 u32 32) u96 96),(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z1113 82),Z2091,Z2958⟩,⟨⟨(R u65 Z443 65),Z4112,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u18 Z1297 18),Z2256,(R (R Z3226 u125 125) u128 128)⟩,⟨Z650,Z1534,(R u63 (R u15 Z2392 15) 63),Z3577⟩,⟨Z934,Z1880,Z2706,Z3792⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3952,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1156,(R u34 Z2128 34),Z3001⟩,⟨⟨(R u15 Z513 15),Z4136,(R u15 Z513 15),(R u15 Z513 15)⟩,(R (R Z1363 u31 31) u59 59),(R Z2297 u61 61),Z3323⟩,⟨Z692,Z1746,(R (R Z2483 u104 104) u111 111),Z3637⟩,⟨Z970,(R u34 Z1910 34),Z2761,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3868,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1038,(R (R Z2007 u104 104) u119 119),Z2870⟩,⟨⟨Z342,(R (R Z4050 u32 32) u96 96),Z342,Z342⟩,(R Z1229 u96 96),(R Z2195 u59 59),Z3087⟩,⟨(R Z561 u79 79),Z1440,Z2339,Z3463⟩,⟨(R u15 Z735 15),(R Z1793 u97 97),(R u123 Z2628 123),Z3719⟩⟩,⟨⟨⟨Z187,(R (R Z3903 u32 32) u96 96),Z187,Z187⟩,(R Z1074 u81 81),(R u40 Z2032 40),Z2932⟩,⟨⟨Z406,(R (R Z4074 u32 32) u96 96),Z406,Z406⟩,Z1267,Z2231,Z3195⟩,⟨(R u15 Z620 15),(R (R Z1495 u95 95) u125 125),Z2365,Z3538⟩,⟨Z821,(R u98 Z1840 98),Z2678,Z3760⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3931,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1120 82),Z2102,Z2968⟩,⟨⟨(R u65 Z450 65),Z4118,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u18 Z1306 18),Z2261,(R u63 Z3235 63)⟩,⟨Z654,Z1546,(R u63 Z2399 63),Z3585⟩,⟨(R Z940 u17 17),Z1887,(R (R Z2722 u55 55) u61 61),Z3800⟩⟩,⟨⟨⟨Z306,Z3958,Z306,Z306⟩,(R Z1178 u119 119),Z2140,(R Z3013 u114 114)⟩,⟨⟨Z522,Z4153,Z522,Z522⟩,(R u123 Z1371 123),Z2307,Z3328⟩,⟨Z703,Z1763,(R (R Z2487 u104 104) u128 128),Z3644⟩,⟨(R u18 Z983 18),(R u34 Z1922 34),Z2773,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3845,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1000 82),(R u98 Z1950 98),Z2783⟩,⟨⟨(R u15 Z315 15),Z4034,(R u15 Z315 15),(R u15 Z315 15)⟩,Z1186,(R u98 Z2154 98),(R u127 (R u123 Z3049 123) 127)⟩,⟨⟨(R u15 Z530 15),Z4158,(R u15 Z530 15),(R u15 Z530 15)⟩,Z1403,(R Z2324 u111 111),Z3341⟩,⟨Z716,(R Z1769 u33 33),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3680⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3880,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1051,(R u40 Z2014 40),Z2898⟩,⟨⟨Z353,Z4059,Z353,Z353⟩,Z1239,(R u123 Z2210 123),(R Z3096 u59 59)⟩,⟨Z588,Z1455,Z2351,Z3488⟩,⟨Z777,Z1799,(R u123 Z2640 123),Z3735⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3913,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z1083 18),Z2074,(R u123 Z2940 123)⟩,⟨⟨(R u1 Z423 1),Z4103,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1277,Z2242,(R Z3201 u61 61)⟩,⟨(R u15 Z631 15),Z1500,Z2371,Z3547⟩,⟨(R u82 Z907 82),Z1860,Z2691,Z3769⟩⟩,⟨⟨⟨Z262,Z3939,Z262,Z262⟩,Z1132,(R Z2114 u97 97),Z2978⟩,⟨⟨Z488,Z4124,Z488,Z488⟩,(R u82 Z1325 82),Z2268,(R u63 Z3269 63)⟩,⟨(R Z667 u79 79),(R u34 Z1720 34),Z2448,Z3596⟩,⟨Z952,Z1898,(R (R Z2748 u119 119) u125 125),Z3808⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3854,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1011 82),(R u40 Z1962 40),Z2794⟩,⟨⟨(R u15 Z320 15),Z4040,(R u15 Z320 15),(R u15 Z320 15)⟩,Z1211,(R u98 Z2161 98),(R u127 (R u123 Z3056 123) 127)⟩,⟨⟨Z541,Z4163,Z541,Z541⟩,(R Z1415 u32 32),Z2329,Z3427⟩,⟨Z720,Z1779,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3688⟩⟩,⟨⟨⟨Z173,Z3884,Z173,Z173⟩,Z1063,(R u40 Z2020 40),(R (R (R Z2909 u104 104) u119 119) u128 128)⟩,⟨⟨Z391,Z4063,Z391,Z391⟩,Z1248,(R Z2218 u111 111),(R u123 Z3105 123)⟩,⟨Z613,(R (R Z1471 u31 31) u61 61),Z2357,Z3495⟩,⟨(R u15 Z782 15),(R u40 (R u34 Z1810 34) 40),Z2653,Z3741⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3918,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1103 82),Z2083,(R u123 Z2952 123)⟩,⟨⟨(R u65 Z437 65),Z4109,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1288,Z2253,Z3223⟩,⟨Z637,(R Z1522 u32 32),Z2380,Z3572⟩,⟨Z922,Z1872,(R Z2697 u114 114),Z3787⟩⟩,⟨⟨⟨Z288,Z3949,Z288,Z288⟩,(R (R Z1153 u31 31) u55 55),(R u34 Z2119 34),Z2992⟩,⟨⟨(R Z509 u66 66),Z4131,(R Z509 u66 66),(R Z509 u66 66)⟩,(R u82 Z1332 82),Z2276,Z3318⟩,⟨Z674,(R u98 Z1736 98),Z2458,Z3632⟩,⟨(R Z964 u81 81),(R Z1904 u97 97),Z2755,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3861,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1027,Z1997,(R Z2804 u114 114)⟩,⟨⟨Z332,Z4046,Z332,Z332⟩,Z1218,Z2185,(R u127 (R u123 Z3063 123) 127)⟩,⟨Z548,Z1428,Z2333,Z3458⟩,⟨(R u15 Z725 15),Z1789,(R (R Z2616 u55 55) u59 59),Z3707⟩⟩,⟨⟨⟨Z184,Z3896,Z184,Z184⟩,(R Z1070 u81 81),(R u40 Z2028 40),Z2920⟩,⟨⟨(R Z403 u104 104),(R (R Z4069 u32 32) u96 96),(R Z403 u104 104),(R Z403 u104 104)⟩,(R Z1260 u17 17),Z2228,(R Z3123 u128 128)⟩,⟨Z617,Z1481,Z2362,Z3506⟩,⟨Z814,(R u98 Z1828 98),Z2665,Z3756⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3928,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z1114 82),Z2094,(R Z2963 u125 125)⟩,⟨⟨(R u65 Z446 65),Z4113,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u18 Z1299 18),Z2257,(R (R Z3227 u125 125) u128 128)⟩,⟨Z651,Z1535,(R u63 Z2394 63),Z3578⟩,⟨Z935,Z1881,Z2710,Z3793⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3955,(R Z299 u66 66),(R Z299 u66 66)⟩,Z1158,(R u34 Z2131 34),Z3003⟩,⟨⟨(R u15 Z517 15),Z4137,(R u15 Z517 15),(R u15 Z517 15)⟩,(R (R Z1364 u31 31) u59 59),(R Z2299 u61 61),Z3324⟩,⟨Z695,Z1751,(R (R Z2484 u111 111) u128 128),Z3639⟩,⟨(R u18 Z972 18),(R u34 Z1911 34),Z2762,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z3873,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1039,(R (R (R Z2008 u104 104) u111 111) u119 119),(R u40 Z2871 40)⟩,⟨⟨Z345,Z4053,Z345,Z345⟩,(R Z1230 u96 96),(R Z2196 u59 59),Z3088⟩,⟨(R Z563 u79 79),(R Z1442 u96 96),Z2341,Z3464⟩,⟨(R (R u15 Z747 15) u31 31),(R Z1794 u97 97),(R u123 Z2629 123),Z3721⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3906,(R Z188 u66 66),(R Z188 u66 66)⟩,Z1076,Z2064,(R (R Z2933 u59 59) u61 61)⟩,⟨⟨(R u1 Z411 1),(R (R Z4075 u32 32) u96 96),(R u1 Z411 1),(R u1 Z411 1)⟩,Z1268,Z2233,Z3196⟩,⟨(R u15 Z621 15),(R (R Z1496 u95 95) u125 125),Z2367,Z3539⟩,⟨(R (R Z824 u79 79) u96 96),(R u98 Z1841 98),Z2679,Z3762⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3934,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1121 82),Z2103,Z2969⟩,⟨⟨(R u65 Z452 65),Z4119,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u82 Z1316 82),Z2262,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨Z663,(R Z1547 u96 96),(R u63 (R u15 Z2401 15) 63),Z3586⟩,⟨Z948,Z1888,(R (R Z2724 u55 55) u61 61),Z3801⟩⟩,⟨⟨⟨(R u15 Z308 15),Z3959,(R u15 Z308 15),(R u15 Z308 15)⟩,(R (R Z1179 u95 95) u119 119),(R u98 Z2145 98),(R Z3015 u114 114)⟩,⟨⟨(R u15 Z524 15),Z4154,(R u15 Z524 15),(R u15 Z524 15)⟩,(R u123 Z1382 123),Z2309,Z3333⟩,⟨Z704,Z1764,Z2488,Z3651⟩,⟨(R u18 Z985 18),(R u98 Z1936 98),(R Z2776 u50 50),Z3839⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
