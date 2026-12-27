import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2531652 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 96716463925156082222497824) (lf 130307833036972) (lf 1785946)) (node (lf 85837127663781805736280076) (lf 14027432077) (lf 1056831) (lf 85837127663781805736280076)) (node (lf 12684992653) (lf 8120901719) (lf 3457359) (lf 12684992653)) (node (lf 3825655849) (lf 6376054863) (lf 136349106503696) (lf 3825655849))) (node (node (lf 13624500363) (lf 1630279) (lf 134706483716275) (lf 2031736)) (node (lf 1482921) (lf 53331750412305) (lf 3514795) (lf 1482921)) (node (lf 35737416622097) (lf 1117012018962530504) (lf 3375457) (lf 35737416622097)) (node (lf 32439015923739) (lf 194621209395299) (lf 102266258800686) (lf 32439015923739))) (node (node (lf 14026940557) (lf 15638012103) (lf 139104664576213) (lf 14026940557)) (node (lf 11879653543) (lf 120410819158163) (lf 3440943) (lf 11879653543)) (node (lf 102816619585683) (lf 53332555817045) (lf 3359083) (lf 102816619585683)) (node (lf 68723570860085) (lf 15504007335) (lf 119859250413626) (lf 68723570860085))) (node (node (lf 1499283) (lf 129207314800843) (lf 136904835801273) (lf 1499283)) (node (lf 129205167038635) (lf 16443482325) (lf 3522875) (lf 129205167038635)) (node (lf 12685058197) (lf 123709890928797) (lf 3416479) (lf 12685058197)) (node (lf 139101174472885) (lf 1630361895557480490) (lf 123159127523406) (lf 139101174472885)))) (node (node (node (lf 4765048839) (lf 96718788228421268019740704) (lf 1925295) (lf 128657893703776)) (node (lf 120958896808076) (lf 1695823) (lf 8658067553) (lf 120958896808076)) (node (lf 11142112670088899674150) (lf 66526963769417) (lf 3408215) (lf 11142112670088899674150)) (node (lf 8120705081) (lf 106390194929471084095537184) (lf 105563585773596) (lf 8120705081))) (node (node (lf 918828891648401546) (lf 56630151012359) (lf 134156727894194) (lf 918828891648401546)) (node (lf 30239724216359) (lf 123709085556881) (lf 3522823) (lf 30239724216359)) (node (lf 106114751783057) (lf 51133398278171) (lf 3514795) (lf 106114751783057)) (node (lf 11584834533905444192282) (lf 16242262243) (lf 1425454) (lf 11584834533905444192282))) (node (node (lf 5570256915) (lf 14564270217) (lf 1135043461982863540) (lf 5570256915)) (node (lf 11879653513) (lf 133605361344659) (lf 3162419) (lf 11879653513)) (node (lf 837769598330101906) (lf 68725718605853) (lf 3482023) (lf 837769598330101906)) (node (lf 68723839311925) (lf 66527500754985) (lf 136351925076026) (lf 68723839311925))) (node (node (lf 14362787986) (lf 1053955576194228362) (lf 1121530463204868280) (lf 14362787986)) (node (lf 837765199746654346) (lf 1540282755513507922) (lf 3440961) (lf 837765199746654346)) (node (lf 11437260579666835947558) (lf 139103053717661) (lf 3441023) (lf 11437260579666835947558)) (node (lf 139100905971869) (lf 130307900334251) (lf 138552290541646) (lf 139100905971869)))) (node (node (node (lf 110512261177481) (lf 12953551032) (lf 128658297176238) (lf 128658296356966)) (node (lf 35736342732817) (lf 1504253957957607494) (lf 8657838145) (lf 35736342732817)) (node (lf 11879702695) (lf 136903762043093) (lf 3539287) (lf 11879702695)) (node (lf 136902151184567) (lf 123709823844560) (lf 123155772080156) (lf 136902151184567))) (node (node (lf 1695889) (lf 126457663258823) (lf 2007157) (lf 1695889)) (node (lf 100617059377319) (lf 1008921229322158224) (lf 3490073) (lf 100617059377319)) (node (lf 1466419) (lf 12765570287405265141786) (lf 3342691) (lf 1466419)) (node (lf 12617998514) (lf 1612345848116068390) (lf 113261912113206) (lf 12617998514))) (node (node (lf 1728659) (lf 58829979639883) (lf 2039929) (lf 1728659)) (node (lf 15637749897) (lf 7852466261) (lf 3473719) (lf 15637749897)) (node (lf 4094074931) (lf 139103322218715) (lf 3309941) (lf 4094074931)) (node (lf 106115557187741) (lf 136904835915945) (lf 123158187999296) (lf 106115557187741))) (node (node (lf 32437539397643) (lf 6241787981) (lf 139104664395965) (lf 32437539397643)) (node (lf 7315267629) (lf 14564384967) (lf 3547567) (lf 7315267629)) (node (lf 12416639155) (lf 9298167940976811344028) (lf 85771570872336) (lf 12416639155)) (node (lf 4362592315) (lf 129207851638955) (lf 128657222615126) (lf 4362592315)))) (node (node (node (lf 5033385995) (lf 1679561) (lf 1666395641519816786) (lf 1917034)) (node (lf 6510092321) (lf 1712209) (lf 3326211) (lf 6510092321)) (node (lf 35737416622125) (lf 136904298930389) (lf 3473755) (lf 35737416622125)) (node (lf 864792845495992488) (lf 123709823844560) (lf 133051376877596) (lf 864792845495992488))) (node (node (lf 113261375783050) (lf 7047094345) (lf 13724918087124272185396) (lf 113261375783050)) (node (lf 126455515512999) (lf 50033618214931) (lf 3195173) (lf 126455515512999)) (node (lf 11289920813158069854226) (lf 14765744338) (lf 3506535) (lf 11289920813158069854226)) (node (lf 35738222026805) (lf 128108608643239) (lf 136351656640566) (lf 35738222026805))) (node (node (lf 5704491029) (lf 12175328513094859710474) (lf 13872528070709319761976) (lf 5704491029)) (node (lf 58827831894059) (lf 16443416787) (lf 3391803) (lf 58827831894059)) (node (lf 12685058227) (lf 139103053766861) (lf 3187075) (lf 12685058227)) (node (lf 103916399599773) (lf 59930564976683) (lf 136352327729216) (lf 103916399599773))) (node (node (lf 50031738707979) (lf 15906480331) (lf 139104597278908) (lf 50031738707979)) (node (lf 15906218155) (lf 5973401685) (lf 3162443) (lf 15906218155)) (node (lf 1515577) (lf 6510338135) (lf 117657408552976) (lf 1515577)) (node (lf 4228341807) (lf 1639370194860736556) (lf 138552827412566) (lf 4228341807))))) (node (node (node (node (lf 1204363) (lf 96718788228421268288241712) (lf 138554371571884) (lf 136354072559706)) (node (lf 103364630315148) (lf 15906611405) (lf 778303) (lf 103364630315148)) (node (lf 15906349229) (lf 66526963769429) (lf 3490127) (lf 15906349229)) (node (lf 8120639543) (lf 1843297) (lf 138548129792016) (lf 8120639543))) (node (node (lf 15944059559947) (lf 47834058006599) (lf 134706483585203) (lf 2064508)) (node (lf 1482925) (lf 123709085573325) (lf 3547567) (lf 1482925)) (node (lf 35737416572945) (lf 1117015867454570696) (lf 3408225) (lf 35737416572945)) (node (lf 11584834534455804051498) (lf 133606435250403) (lf 105564793733166) (lf 11584834534455804051498))) (node (node (lf 936845489248239752) (lf 14564335817) (lf 139104664576181) (lf 936845489248239752)) (node (lf 12416524455) (lf 133605361377491) (lf 3457327) (lf 12416524455)) (node (lf 133603213631667) (lf 53332555817037) (lf 3391851) (lf 133603213631667)) (node (lf 33539064438813) (lf 1044962122311188646) (lf 123157785346106) (lf 33539064438813))) (node (node (lf 1761427) (lf 120410416439435) (lf 136905574121688) (lf 1761427)) (node (lf 102816082649227) (lf 14832803989) (lf 3350935) (lf 102816082649227)) (node (lf 16443220149) (lf 139103322218701) (lf 3359103) (lf 16443220149)) (node (lf 106115557073053) (lf 15906726115) (lf 1687630) (lf 106115557073053)))) (node (node (node (lf 1179981587828244487) (lf 106115557171377) (lf 1892559) (lf 1835104)) (node (lf 2214830097) (lf 44535523139655) (lf 8658067521) (lf 2214830097)) (node (lf 1360121175547961386) (lf 6510288969) (lf 3424599) (lf 1360121175547961386)) (node (lf 106115288719541) (lf 106390194929471084095471648) (lf 113260167282716) (lf 106115288719541))) (node (node (lf 918828892453707914) (lf 56630687883271) (lf 134156727763122) (lf 918828892453707914)) (node (lf 30239724199943) (lf 123709085524113) (lf 3375377) (lf 30239724199943)) (node (lf 106114751766673) (lf 12765570287955625001034) (lf 3539297) (lf 106114751766673)) (node (lf 103916399648939) (lf 1892455) (lf 136351119769646) (lf 103916399648939))) (node (node (lf 1220755) (lf 8560262142083443769480) (lf 1117027414004367540) (lf 1220755)) (node (lf 15637815465) (lf 981902380739747986) (lf 3359031) (lf 15637815465)) (node (lf 1089973376620331187) (lf 68725987057693) (lf 3391859) (lf 1089973376620331187)) (node (lf 68723839311901) (lf 1621353597059530792) (lf 138550948364346) (lf 68723839311901))) (node (node (lf 1261056277933719572) (lf 1679437) (lf 136904768684216) (lf 1261056277933719572)) (node (lf 1053937981860438154) (lf 1540282755513507910) (lf 3473729) (lf 1053937981860438154)) (node (lf 1396149973103861810) (lf 139103053652125) (lf 3473791) (lf 1396149973103861810)) (node (lf 139100905906333) (lf 15772442827) (lf 119861129461846) (lf 139100905906333)))) (node (node (node (lf 11275468937) (lf 12953551024) (lf 1990771) (lf 1884262)) (node (lf 53330676293661) (lf 1504253957890457670) (lf 3162371) (lf 53330676293661)) (node (lf 1450159) (lf 123709622509769) (lf 3359067) (lf 1450159)) (node (lf 136901614297257) (lf 15101296856) (lf 126454307012636) (lf 136901614297257))) (node (node (lf 1433739) (lf 126458200178887) (lf 68727597867123) (lf 1433739)) (node (lf 127005875314855) (lf 1728595) (lf 3522841) (lf 127005875314855)) (node (lf 32439284441139) (lf 121510733439179) (lf 3408231) (lf 32439284441139)) (node (lf 12617998506) (lf 1612345298024710182) (lf 119858981978166) (lf 12617998506))) (node (node (lf 14161436819) (lf 50033081278475) (lf 70926621024345) (lf 14161436819)) (node (lf 1400875) (lf 7852499029) (lf 3506487) (lf 1400875)) (node (lf 4094107701) (lf 123709890977949) (lf 3375481) (lf 4094107701)) (node (lf 139101174472891) (lf 136904835670185) (lf 126456722931776) (lf 139101174472891))) (node (node (lf 50029725442059) (lf 7315529805) (lf 139104127525053) (lf 50029725442059)) (node (lf 7315365933) (lf 118761685926086) (lf 3178821) (lf 7315365933)) (node (lf 12416639143) (lf 9298167940976811278492) (lf 102264245534736) (lf 12416639143)) (node (lf 4362592311) (lf 1062978719843958954) (lf 1753174) (lf 4362592311)))) (node (node (node (lf 1155211) (lf 1745097) (lf 1666395641519685682) (lf 136355146301546)) (node (lf 53330676293649) (lf 53331750412365) (lf 3350935) (lf 53330676293649)) (node (lf 26941189365777) (lf 136904298930377) (lf 3490139) (lf 26941189365777)) (node (lf 1116994424628740264) (lf 1859683) (lf 136349911810076) (lf 1116994424628740264))) (node (node (lf 44533509398537) (lf 7047159881) (lf 139104933028083) (lf 44533509398537)) (node (lf 1384489) (lf 120410953392339) (lf 3326245) (lf 1384489)) (node (lf 102816619602099) (lf 14765744330) (lf 3539303) (lf 102816619602099)) (node (lf 35738222026781) (lf 15638257863) (lf 105565599039546) (lf 35738222026781))) (node (node (lf 10182981059645553156114) (lf 120410416455883) (lf 136905641238745) (lf 10182981059645553156114)) (node (lf 58827026554891) (lf 14832836821) (lf 3440955) (lf 58827026554891)) (node (lf 16443154611) (lf 121510733389981) (lf 3219847) (lf 16443154611)) (node (lf 139100906021037) (lf 1630362445917470794) (lf 138551351017536) (lf 139100906021037))) (node (node (lf 1286173) (lf 13758980237) (lf 139104060407996) (lf 1286173)) (node (lf 12685025453) (lf 66526963769431) (lf 3359055) (lf 12685025453)) (node (lf 3825655861) (lf 6510338127) (lf 119856431841296) (lf 3825655861)) (node (lf 4228309039) (lf 1639378441399271468) (lf 123159932829786) (lf 4228309039))))) (node (node (node (node (lf 1196170) (lf 96718788228421268288241696) (lf 1925351) (lf 138553095848026)) (node (lf 120956816359564) (lf 14832738445) (lf 210015311609918) (lf 120956816359564)) (node (lf 1433647) (lf 6510288981) (lf 3539279) (lf 1433647)) (node (lf 4362543145) (lf 53332555800657) (lf 100066027552796) (lf 4362543145))) (node (node (lf 24740957921293) (lf 56630687948871) (lf 133605898215603) (lf 138554706460786)) (node (lf 12081004712) (lf 123709085573321) (lf 3383707) (lf 12081004712)) (node (lf 106114751783085) (lf 1117015867454554312) (lf 3440993) (lf 106114751783085)) (node (lf 11584834534455804051482) (lf 15705358563) (lf 113261375242286) (lf 11584834534455804051482))) (node (node (lf 1204243) (lf 15638077641) (lf 139104933028053) (lf 1204243)) (node (lf 15637749927) (lf 120410953375891) (lf 3506479) (lf 15637749927)) (node (lf 133602945163411) (lf 68725987057755) (lf 3457387) (lf 133602945163411)) (node (lf 68723570860061) (lf 1908841) (lf 126456320278586) (lf 68723570860061))) (node (node (lf 14429905043) (lf 129207314768011) (lf 136905574121656) (lf 14429905043)) (node (lf 129205167055019) (lf 1761367) (lf 3375425) (lf 129205167055019)) (node (lf 1499191) (lf 123709890863261) (lf 3383707) (lf 1499191)) (node (lf 139101174472877) (lf 15906726091) (lf 133054732320846) (lf 139101174472877)))) (node (node (node (lf 1140924423) (lf 106115490054320) (lf 1892527) (lf 136354475212896)) (node (lf 4362346525) (lf 12322848423588720623686) (lf 8658034785) (lf 4362346525)) (node (lf 1360121175547961382) (lf 8120967257) (lf 3473751) (lf 1360121175547961382)) (node (lf 136901614297269) (lf 106390194929471083827036192) (lf 117658213859356) (lf 136901614297269))) (node (node (lf 1187979) (lf 127008023060679) (lf 1099011914909499570) (lf 1187979)) (node (lf 56628540203047) (lf 941365585509941392) (lf 3178773) (lf 56628540203047)) (node (lf 106114751733905) (lf 12765570287955625000986) (lf 3162467) (lf 106114751733905)) (node (lf 103366643826858) (lf 1612345848116297798) (lf 102266795671606) (lf 103366643826858))) (node (node (lf 12013707411) (lf 1663051) (lf 1135041812513849524) (lf 12013707411)) (node (lf 12416524425) (lf 1089988771796639890) (lf 3408183) (lf 12416524425)) (node (lf 1089971177462849682) (lf 123709890978005) (lf 3424627) (lf 1089971177462849682)) (node (lf 106115557187765) (lf 1621361843598065704) (lf 113262583201856) (lf 106115557187765))) (node (node (lf 1261056277933719560) (lf 5436448843) (lf 14020102025498824769596) (lf 1261056277933719560)) (node (lf 1417261) (lf 1540282755446358086) (lf 3506497) (lf 1417261)) (node (lf 1396149973103861798) (lf 9298167940976811344076) (lf 3506559) (lf 1396149973103861798)) (node (lf 9298010295745849426076) (lf 15772442795) (lf 123159664394326) (lf 9298010295745849426076)))) (node (node (node (lf 13423149193) (lf 12953518256) (lf 64329148424243) (lf 136354877866086)) (node (lf 4362346513) (lf 14027448519) (lf 3187075) (lf 4362346513)) (node (lf 1433771) (lf 136904298930391) (lf 3391835) (lf 1433771)) (node (lf 136902151184565) (lf 15101296848) (lf 128653330300956) (lf 136902151184565))) (node (node (lf 1695883) (lf 1646665) (lf 68727597867093) (lf 1695883)) (node (lf 127005875364007) (lf 50033618231379) (lf 3490077) (lf 127005875364007)) (node (lf 32439284424723) (lf 120960977617098) (lf 3424615) (lf 32439284424723)) (node (lf 12550815914) (lf 15638257891) (lf 126456051843126) (lf 12550815914))) (node (node (lf 1946329107) (lf 58829174300683) (lf 66527500640313) (lf 1946329107)) (node (lf 32438747504683) (lf 14564368595) (lf 3522871) (lf 32438747504683)) (node (lf 7852204085) (lf 139103053766869) (lf 3424633) (lf 7852204085)) (node (lf 103916399665309) (lf 128108541313192) (lf 128655746220096) (lf 103916399665309))) (node (node (lf 50031738724379) (lf 14027432139) (lf 139104597410012) (lf 50031738724379)) (node (lf 11879686315) (lf 1777753) (lf 3293509) (lf 11879686315)) (node (lf 12282388647) (lf 9298154428528259072156) (lf 105562780467216) (lf 12282388647)) (node (lf 4362592303) (lf 1941613) (lf 133055269191766) (lf 4362592303)))) (node (node (node (lf 1400971) (lf 1745101) (lf 1666395090623021106) (lf 138554169589866)) (node (lf 160532187676712) (lf 44535523155985) (lf 3449251) (lf 160532187676712)) (node (lf 35737416622121) (lf 1008925627905638600) (lf 3539291) (lf 35737416622121)) (node (lf 1531963) (lf 63229100089443) (lf 138548935098396) (lf 1531963))) (node (node (lf 10035389090458612408332) (lf 14027399367) (lf 136905641320661) (lf 10035389090458612408332)) (node (lf 7046832169) (lf 133605092925651) (lf 3359023) (lf 7046832169)) (node (lf 133602945179827) (lf 14698561738) (lf 3211625) (lf 133602945179827)) (node (lf 68723839311931) (lf 15638257831) (lf 113262180548666) (lf 68723839311931))) (node (node (lf 99516339626131) (lf 129207314784459) (lf 136905641238713) (lf 99516339626131)) (node (lf 58827831861259) (lf 16443449557) (lf 3473723) (lf 58827831861259)) (node (lf 12685090997) (lf 139103053766813) (lf 3375485) (lf 12685090997)) (node (lf 139100906021021) (lf 1630362445917470762) (lf 117661569302606) (lf 139100906021021))) (node (node (lf 51129237069845) (lf 14832771277) (lf 1139544861982818492) (lf 51129237069845)) (node (lf 11879686285) (lf 6510288983) (lf 3408207) (lf 11879686285)) (node (lf 4362543159) (lf 6376087639) (lf 123154966773776) (lf 4362543159)) (node (lf 1581121) (lf 139104127639757) (lf 126458467762266) (lf 1581121))))) (node (node (node (node (lf 4764803079) (lf 96718788228421268288176160) (lf 1925327) (lf 126458870415456)) (node (lf 120958896808084) (lf 15906480269) (lf 8658067577) (lf 120958896808084)) (node (lf 26941189349415) (lf 8120901717) (lf 3359063) (lf 26941189349415)) (node (lf 66524816023593) (lf 106390194929471084095537232) (lf 102265050841116) (lf 66524816023593))) (node (node (lf 112710479093899) (lf 47834057990151) (lf 134156727894226) (lf 138555109113976)) (node (lf 1368103) (lf 123709085573265) (lf 3424519) (lf 1368103)) (node (lf 106114751783081) (lf 1794139) (lf 3490145) (lf 106114751783081)) (node (lf 11584834534455803985946) (lf 16242229475) (lf 126455514972206) (lf 11584834534455803985946))) (node (node (lf 3422773267) (lf 15638143177) (lf 139104933028021) (lf 3422773267)) (node (lf 12416589993) (lf 133605092909203) (lf 3522863) (lf 12416589993)) (node (lf 133603213598867) (lf 53332555816989) (lf 3309933) (lf 133603213598867)) (node (lf 35738221977629) (lf 66527500755017) (lf 1523770) (lf 35738221977629))) (node (node (lf 1761463) (lf 981897982156300426) (lf 136905573990584) (lf 1761463)) (node (lf 129205167022219) (lf 12617996333166656897094) (lf 3408193) (lf 129205167022219)) (node (lf 31339772796967) (lf 139103322218653) (lf 3408255) (lf 31339772796967)) (node (lf 139101174472861) (lf 15906726059) (lf 136353267253326) (lf 139101174472861)))) (node (node (node (lf 4899086345) (lf 106115490054320) (lf 1695919) (lf 138553498501216)) (node (lf 6509830173) (lf 1504253957957607498) (lf 8658034753) (lf 6509830173)) (node (lf 1360121175480811558) (lf 123709622509781) (lf 3490135) (lf 1360121175480811558)) (node (lf 106115288719529) (lf 123709890961617) (lf 119857237147676) (lf 106115288719529))) (node (node (lf 1433745) (lf 117661570236615) (lf 133605831098546) (lf 1433745)) (node (lf 56628003266567) (lf 1008921229322190992) (lf 3375385) (lf 56628003266567)) (node (lf 797232803100295312) (lf 12765570287955624935450) (lf 3309923) (lf 797232803100295312)) (node (lf 103366643826858) (lf 1612345848116297766) (lf 105565330604086) (lf 103366643826858))) (node (node (lf 1466515) (lf 50033081294923) (lf 1135043461982617780) (lf 1466515)) (node (lf 15637881001) (lf 1089990970819895442) (lf 3424567) (lf 15637881001)) (node (lf 1089973376486105234) (lf 123709890977997) (lf 3506547) (lf 1089973376486105234)) (node (lf 106115557187757) (lf 136904835915977) (lf 119859653066816) (lf 106115557187757))) (node (node (lf 32437539397651) (lf 7315497035) (lf 14020102025498287898684) (lf 32437539397651)) (node (lf 4094042157) (lf 14564384979) (lf 3522881) (lf 4094042157)) (node (lf 1396149973036711974) (lf 8265136760400524181660) (lf 3539327) (lf 1396149973036711974)) (node (lf 9298023808193998979228) (lf 15772246187) (lf 126458199326806) (lf 9298023808193998979228)))) (node (node (node (lf 2885902347) (lf 178126521466952) (lf 63228563054643) (lf 138553901154406)) (node (lf 6509830161) (lf 1695947) (lf 3293443) (lf 6509830161)) (node (lf 1450033) (lf 136903762043081) (lf 3440987) (lf 1450033)) (node (lf 136902151184553) (lf 15101264080) (lf 1277980) (lf 136902151184553))) (node (node (lf 1695919) (lf 5436416071) (lf 68727597867061) (lf 1695919)) (node (lf 100067236446375) (lf 63228026216531) (lf 3178789) (lf 100067236446375)) (node (lf 63225878470707) (lf 120960977617098) (lf 3457383) (lf 63225878470707)) (node (lf 1548349) (lf 128108608643271) (lf 1490998) (lf 1548349))) (node (node (lf 3557007381) (lf 58829979607051) (lf 13872528070710125068344) (lf 3557007381)) (node (lf 32438747488267) (lf 14832804051) (lf 3359035) (lf 32438747488267)) (node (lf 12416622771) (lf 121510733455517) (lf 3449251) (lf 12416622771)) (node (lf 139100906021045) (lf 1925227) (lf 1572928) (lf 139100906021045))) (node (node (lf 50031738707987) (lf 14832738507) (lf 139104597409980) (lf 50031738707987)) (node (lf 12684992683) (lf 53332287348821) (lf 3342661) (lf 12684992683)) (node (lf 101167352135846) (lf 6510338139) (lf 113259361976336) (lf 101167352135846)) (node (lf 4228341815) (lf 68726792478765) (lf 136353804124246) (lf 4228341815)))) (node (node (node (lf 1663115) (lf 14228750536) (lf 134706483716307) (lf 1982578)) (node (lf 1417385) (lf 53331750412361) (lf 3482023) (lf 1417385)) (node (lf 26941189333009) (lf 1117015867454570708) (lf 3318163) (lf 26941189333009)) (node (lf 33539064487963) (lf 194621209362531) (lf 100067235512366) (lf 33539064487963))) (node (node (lf 10035389090458612408328) (lf 14564270279) (lf 136905641320629) (lf 10035389090458612408328)) (node (lf 7046897705) (lf 133605361361107) (lf 3408175) (lf 7046897705)) (node (lf 133603213615283) (lf 1810525) (lf 3309929) (lf 133603213615283)) (node (lf 33539064504349) (lf 15504007367) (lf 117660227125306) (lf 33539064504349))) (node (node (lf 116560313360530) (lf 120410282221707) (lf 136905641107641) (lf 116560313360530)) (node (lf 102815948431499) (lf 14564368533) (lf 3506491) (lf 102815948431499)) (node (lf 16443187381) (lf 139103322218709) (lf 3391869) (lf 16443187381)) (node (lf 106115557138589) (lf 1630362445917274154) (lf 119860592590926) (lf 106115557138589))) (node (node (lf 85837127663781805736280084) (lf 15906513101) (lf 1056863) (lf 85837127663781805736280084)) (node (lf 15906250925) (lf 5973401673) (lf 3440975) (lf 15906250925)) (node (lf 66524816023607) (lf 6376087631) (lf 1179664) (lf 66524816023607)) (node (lf 35737953509409) (lf 139104127639725) (lf 128657491050586) (lf 35737953509409))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x87a314c2c305e5 0x155c260462b8486 0x18be2b284e48c5b 0x18c6310830d0c15) (w 0x1552277c4a309dd 0x18ce27485558aae 0x167a25ec5650979 0x149231ac1f503e6)) (q (w 0x158c24246378aae 0x159429044a5894a 0x18ee2b285628c73 0xe3431ec4850a42) (w 0x135e2b284d68c7f 0x154a320c49f0a6d 0x190e242863b8c76 0x6ba322c2750c55))) (q (q (w 0xd1c2cb46478286 0x15b424246498c02 0x192e0dd85968adb 0x19360f881f30b59) (w 0x193e1bb83790bd5 0x193c2f6837d0bf5 0x194606c810a8c9f 0x1322329c1470009)) (q (w 0x27409c84b70ab2 0x13260de82028273 0x11da32ac1570291 0x191207cc0f701f2) (w 0xce41c9839505aa 0x14a429346578676 0x1402276c4ed0a4f 0x14a428145018a92)))) (q (q (q (w 0x133a32cc4c50a07 0x1584273449d893a 0x159428944e78abe 0x196e25084de8a27) (w 0x146a32ec56109b1 0x122c307465b8cb6 0x85407d81ec8cbf 0x126c27b46618422)) (q (w 0x87a331c4bb042e 0xd8c1af8665854a 0x19a61c983970ccf 0x1212335c34f0cc9) (w 0xd7c10f45698ad2 0x3fc109466d86c6 0xcea337c1e508f6 0x19c61ac825b84b6))) (q (q (w 0x19ce1bf83810bd5 0x130a33ac3510cad 0x19e60868677893e 0xd400244eb89d6) (w 0x19f6151821e8cf7 0x115a265c5650995 0x128426946338c66 0xe5432283348943)) (q (w 0x155c285467f86a2 0x141e2b285068d03 0x121426185490ad5 0x131a341c10d0987) (w 0x1a1608684c78946 0x84a343c68109fd 0x1a2e0f28689824a 0x157a346c359043d))))) (q (q (q (q (w 0x13cc10b468f8ac2 0x27424d84ba8d23 0x12ee21d84668937 0x73c10780f5035d) (w 0x1a560e981b08d27 0x148234bc01d0369 0x13b41034699897a 0x168e0fd85a28d37)) (q (w 0x69434ec65d0999 0x10ec214469f82de 0x1a8e27582068d43 0x145227dc56509f5) (w 0x1a9628485158ac2 0x121c2ec46a7865a 0x10ec23146a98916 0x174424685d88d57))) (q (q (w 0x1244247860c8d5b 0x18b426746ad8d5a 0x18b606580a4899f 0x1672357c2b70bf9) (w 0x158a358c1bd0376 0x18be24282070c5e 0x123431046b38396 0x4ec0d746b58c16)) (q (w 0x183c1a485fa8d6f 0x15942a046b98b22 0x71406c81a68a83 0x27c051819a8acb) (w 0x1af609082088d77 0x1532275c4eb0411 0x9dc134454d8aae 0x81235fc339067a)))) (q (q (q (w 0x17f2273c46d09ce 0x1332360c5b3015a 0x7b2361c54b0ac2 0x18c00246c582ba) (w 0x1b26267810e8d8f 0x6c40da80f701d5 0x17841bf85fa8d97 0x1b3e2ac84928d9b)) (q (w 0x1b4604e8001096e 0x5aa369c5610a95 0x36408746c38d86 0x152c2b085328dab) (w 0x125424980008a67 0x4dc219841a8927 0x13642b084be892b 0x1b5e0be82048a97))) (q (q (w 0x177a36cc1ed041d 0x1b36366837706f6 0x11b2251c4a309c1 0x2b41d944e18866) (w 0x127e24f84d08db7 0x11e236ec43108e9 0x1a3236fc431036e 0xb74225468d86aa)) (q (w 0x1b8e2a485448dc3 0x69224fc49f0a6d 0x3641ef4537826e 0x150e2b085428dcb) (w 0x5a2373c4a30345 0xb8423d46e9815a 0x13e62ac84f88dd7 0xcf2335c34d0cd5)))))) (q (q (q (q (q (w 0x92402146ed84c2 0x1bbe090857e8493 0x113c21446f18b52 0x17660c185d88de7) (w 0xe5237ac30f043d 0xb0c19e46f78c8a 0x14d62ab85348df3 0xcd237dc34f043d)) (q (w 0x7142c446fd869e 0x1c0616d821e8dff 0x87a381c2770671 0x87a382c30f0626) (w 0x1c141c947078636 0xfcc20283a68e13 0x1c3616b821e8e17 0x118c235815f0899))) (q (q (w 0x1c461a686fa8e1f 0x6d2389c30108ad 0x127c0b647158262 0xf14235449f8762) (w 0x1c660ab81988e2f 0x118c23380cf07a9 0x1c76065846a8e37 0x85238fc2a50cf9)) (q (w 0xb5c1794721822e 0xa5614a82f28e47 0x84a392c37f0c01 0x4bc393c21502ba) (w 0x178a394c0a10146 0x1b1c01a87258e4a 0x133e267816c8e57 0x85c00086cf09e5)))) (q (q (q (w 0x154007800d09e7 0x22c035806d00b2 0x5240ac8210801f 0x10241d240598caa) (w 0x4d436846cf881a 0x58c227472d8266 0x1b3c214472f88e2 0x1cce063819a8e63)) (q (w 0x85239ac2130422 0x1cd40f686bb01f6 0x1ca40a681b50e6f 0x14019802d003a) (w 0x1c3c122821e8e73 0xd4c1a8834f0e72 0x19c17783970726 0x1cac16182bb058a))) (q (q (w 0xbcc11e821e858b 0x1c141a7834d072e 0x1ce639582c5069e 0xe4c13a82430de9) (w 0xb1439c8335072a 0xdfc2d842c58e56 0x9f41c945b38b66 0x87419086f5872e)) (q (w 0xdf42ee472b8432 0x11d2339c6730bbe 0x1ce610f82dd0802 0x180239dc2c50be5) (w 0x1cee39d873d86fa 0x1cfe2f183810be5 0xb14028833d052e 0x50c0da473b8e76))))) (q (q (q (q (w 0x1d0e0c782108e83 0x6ca3a2c0b902ed 0x198c04e4747839e 0x85407d82108cc7) (w 0xb16162873e8e93 0x1d2e1ca82430725 0x4ba3a6c2dd08e9 0xb123a7c7490196)) (q (w 0x15da162c73b0cf6 0x11d22bcc5790702 0x1d42c6473b8876 0x1cf42f945eb8bd6) (w 0x46008821e8e7b 0xcf437c805100d1 0x122424885da8ea3 0x8fe11f822e8ea7))) (q (q (w 0xdca3aac69b0711 0xcea1b8c371043a 0x1d5e1ac837384ba 0x11e23acc2e1084d) (w 0xc5c231475b86a2 0x33c233475d87a6 0x1c0c19e475f88c6 0x1d860a1842e8e07)) (q (w 0xe523b1c3150c41 0x18ec22b47658552 0x1d9e219863b890a 0x159a3b4c63d0711) (w 0x1214195876b8a2a 0xddc24483450edb 0x93c12984f28edf 0x122c0e582048ee3)))) (q (q (q (w 0x56c211844a8ee7 0x123c31982048eeb 0x1dde1f881b48c67 0x1de615c82b509e5) (w 0x1462383c3190e0d 0xf8419585450a92 0x54021454584a2 0x15261a2832e802b)) (q (w 0x146c20c85290a9d 0x1dee0a184288a9f 0x5ac250c4a10a1d 0x142c31b83888efb) (w 0x18de07387408a17 0xe223bfc29f0719 0x4b410a4781861a 0x1e1606080b88f07))) (q (q (w 0x12123c3c1e70421 0xd2c3b447898ace 0x1e361a287688f17 0x12142af85610acd) (w 0x13de27b82168abf 0x158e2b18639070d 0x194a287c5290a1d 0x128c2b7456781ce)) (q (w 0x1dca31cc4850352 0x13c426a477389de 0x12140b5856f09ab 0x1da23c8c1830f1f) (w 0x7140d247938132 0x1e5e0bc82148f2b 0xbca2b5c56b0909 0x64c23542318462))))))) (q (q (q (q (q (q (w 0x1e6e18a871a8f33 0xe423cec3150721 0x5da3cfc28304fe 0x4f421447a1831e) (w 0x15843c447a3887e 0x15860d384d989b2 0x8523d2c1630361 0x97437e47a78196)) (q (w 0x31606283d48dfb 0x1c6c3d4c43108d9 0x85e27a82168f57 0x109c217815b089d) (w 0x13d618a8230889f 0x146a2b1c5630909 0xc3c118451b8a52 0x136626c81a48f5b))) (q (q (w 0x11043d7c35f08e9 0x1ece31e838a8f63 0x1dae242876b0659 0xb6c1cb47b580ea) (w 0x7440d847b7872a 0x1eee33684748f73 0x119a3dec6f5043d 0xb8439747bf8322)) (q (w 0x15261bb85488e5f 0x1a7a264c1f10991 0x12443aa469f83ee 0x1e361bb878c8eab) (w 0x2359c48b0d65 0x12640004497892e 0x1266253800a8003 0x272005c4a90015)))) (q (q (q (w 0x12e404e44a7896e 0x12162b78484813b 0x12c224cc5570931 0x14a425a44a98a52) (w 0x12ce27884b28963 0x14b2005c4f10015 0x156c04e44b58ab2 0x125e28f8496813b)) (q (w 0x210bc51f042d 0xb643ba400189c6 0x12e613f8400896f 0x1592264c48b0991) (w 0x12243c644e383f2 0x147e28a84fc89e3 0x1952294c0750f29 0x14c214452d82e2))) (q (q (w 0x8122abc4270596 0x9443b645598376 0xf1c1e486628ab7 0x15963c28176878f) (w 0x13922b7c0030d95 0xa8c1ca476d894a 0x1a1e34382928eeb 0x10ba3acc2d70eb1)) (q (w 0xbca3c6c42905b2 0x40c2004795877e 0x1ebe3d784790f83 0x13ce113822309e5) (w 0x123e1c01b0109 0x78c10947c580c2 0x1f263b682088f8f 0x10ba165c0510595))))) (q (q (q (q (w 0x58402f47cb8736 0x12e04280890096 0xe7c0b0c0010a61 0x1f3e1b287648f9b) (w 0x10aa3e8c01d01d5 0x1f5609887d38566 0x1f2a3ebc3630729 0xcd23e5c1310566)) (q (w 0xd3c3ce82c304ea 0x8a611482908f3b 0x14e23ecc55f08d9 0x8941d6832b0a36) (w 0x65c05247db84a2 0x1f623efc1950fbb 0x105419647e1838a 0x1dc2294c46d0a52))) (q (q (w 0x14fa3f1c2270446 0x85c2a3453f842e 0x14f41e543f987f2 0x3ec097409d813a) (w 0x8421e5c2150422 0x6f4319453d836e 0x6f431747e58312 0xd2403a85288fcf)) (q (w 0x1fa60b1844a8a53 0x11ea2a7c54f0655 0xbca3f4c4750fd2 0xa3419582210566) (w 0x1fae1b5821e851b 0xb6c3a647ed86d2 0x264102474d8fd2 0xbcc02882ce8fdf)))) (q (q (q (w 0x1fc62218428859f 0x1fce23a82d90fd1 0xbca3fac1df0149 0x13b41c447f7845a) (w 0x99419d44ed840a 0x1fee0e981b28ff3 0x1ff621584710361 0x6cc3ffc1590299)) (q (w 0x6d2401c1b51003 0x139410448058ca6 0x20261a78372900f 0x15ba405c22505cd) (w 0x3840d9456f80a6 0x8f4167480d839e 0x9a419d480f8436 0x204e0a181769023))) (q (q (w 0x1b7e31d86df0409 0xd5e1ad8357043d 0x119a1adc191041d 0x119240ac17905ea) (w 0xc4410f481782f2 0xb843874311862e 0xb6c13e862a9033 0x206e0ae80a48c57)) (q (w 0xf0c0618173016d 0x111c0c68464816f 0xffc0ed847a82e7 0x111c0eb8478903b) (w 0x2086122870e903f 0x1bdc19d48238436 0x20960b1844c8def 0x7ae1ff81eb08f5)))))) (q (q (q (q (q (w 0x1132413c3d10f31 0xe4a414c3d50142 0xadc405482b8cda 0x20b6164842e9017) (w 0xcd2417c68d0e75 0x1cea13cc28304f2 0x9e4188435986b2 0x50c0d842798586)) (q (w 0x10fc09f842a9063 0xc4413c83589067 0x11dc0ee836e84f3 0x83a1acc43b0e76) (w 0x50c3a24835839e 0x20e611e8396906f 0xf52294c1c50a51 0x111438d483b8196))) (q (q (w 0x13e412c483d8436 0xffc23b42598d22 0x20fe17e82e889f3 0xcea420c24508c5) (w 0xff43f4435786ae 0x86c1b74843843e 0x211e0c88210908b 0x10e610b85510871)) (q (w 0x155a2a8c2770e01 0x5640a44701874a 0x212e0a381b49093 0x1162386c2770e19) (w 0xb0419c46438c86 0x11d413f87c08583 0xe7c1f047c188f2 0x213e10e8400909b)))) (q (q (q (w 0xb9a428c2b705d1 0x10cc3194853856e 0x196e32d81a68c67 0xcea12dc34f04b5) (w 0xe5242ac707069e 0x216618d88578cda 0x5da421c66d1085 0xd441ca485b8262)) (q (w 0x217e223846690bb 0xe5a430c31b0cd9 0x110c23c485990b2 0x2196221847690c7) (w 0x219e28e84d502d9 0xc6c383866d0ee9 0x21a615187068eeb 0x842435c19708d5))) (q (q (w 0x3fc23b486d82be 0x844170882490df 0xb74226487188ce 0x58c232487388ca) (w 0x5dc030814e90eb 0x21de1d083ac829f 0x16e243cc0750659 0x39c0da487b8312)) (q (w 0xc340c484ec90fb 0x8140aa846c89db 0x47425341558392 0xd8410f41c98232) (w 0xb54213487f86ca 0xadc353488185ba 0x98419d46a790a6 0x1bee16d86fa84c3))))) (q (q (q (q (w 0x1c0c19e80e504d1 0xb541654269836a 0x214e3a583208597 0x1a1e11286871015) (w 0xc8a441c2dd0641 0xe5218fc31f0436 0x4ac3e34323854e 0x22160a381b08f8f)) (q (w 0x1fd2443c1df0421 0x3fc23d488983c6 0x10fc214488b81f6 0x734052488d827e) (w 0x22460018068911f 0x21404381010051 0x206640c84629127 0x1c3e38788290e35))) (q (q (w 0x1220cc5330831 0x131c0854533809e 0x109c0ad81489053 0xcc3634895885e) (w 0x2266161842e912f 0xb0c213815b085d 0x226c0a4842e9137 0xd4363489b8586)) (q (w 0x69a327c64f0d9a 0xe6c1f0454b8a96 0x6d40e6814c8d9b 0x19ec2f1489d8366) (w 0x182c1bd833d00a2 0x1b1c2ee464f8c9e 0xde43278297003e 0x87a327c60b06f6)))) (q (q (q (w 0xa0c1b7489f845a 0x106a450c47908ee 0x34c38a48a3826e 0x106a38ac10902de) (w 0x131c08448a58da6 0x5a609b81688213 0xfca453c4711049 0x97612e833b0506)) (q (w 0xcea454c43b084d 0x102c1d248ab86ba 0xb3416b833a915b 0x14cc0bb48af867a) (w 0x27c06086d89163 0x1b660bb80b90142 0x7dc09981c10345 0xe5c1b0871e8383))) (q (q (w 0xb16162864e9167 0xe523bac7750cd1 0x9436848b590d2 0x6ac0a440238046) (w 0x11dc13b815907e6 0xfca012c3fd08ea 0x11d423b83330356 0xcec23981b2916f)) (q (w 0x195445b83e507ce 0xc44123855708ca 0x109c0298025043e 0x96440843b0852) (w 0x2941ff81db08ed 0x119c3af865502ae 0x10a42138053004a 0x89414840258876)))))))) (q (q (q (q (q (q (q (w 0x11ce261810e87cf 0x130e31a85a30b5d 0xf5405085670291 0x10a42138053048e) (w 0x21410a81ee8b47 0x18d6056868283df 0xa1e141828703dd 0xfcc13b827b03dd)) (q (w 0x940d9805f050e 0x524065809f08c2 0x10a402983d50142 0x109c4408247043e) (w 0x188c3c5859683df 0x15fc04d860a84f7 0x7be2d181ee850f 0x155c37d83730e0d))) (q (q (w 0x2204327831b062a 0x1186404870686e7 0x168e0fd877d107d 0x17bc30385a70b6a) (w 0x17842d185a48b4f 0x16c42ee84070812 0x16d637485a88b47 0x16d62da81fb0b51)) (q (w 0xb9c28884d50b6e 0x168c2f982f5044a 0x118420484070b4e 0x5e415981310586) (w 0x109c0f7846506e6 0x12242b442e78852 0x182c2d4862303f6 0x1f72230c5b5093a)))) (q (q (q (w 0x184a2d1c157101a 0xc5420485b708c2 0x5e41b982e70aae 0x4c401281ef08ca) (w 0x7be20288810852 0x178c30982250525 0x55c2d1819885cf 0x119c3af80530caa)) (q (w 0x7be214842703de 0x6f41b9c6e70909 0x168e28f828e88c3 0x112a2d3c1cf0149) (w 0x11ec2dac47705c2 0x1b9e01980048d07 0x2072374c15d035d 0x16d60ed83ff0b6a))) (q (q (w 0x112a3bec1db0365 0xa0c20046eb8dd6 0x1ba23eec47908ee 0x1bac22446e982ae) (w 0x1bae15085e28893 0x20761a283470b39 0x16ba45bc30d0c05 0x193632685bb03ee)) (q (w 0xe7a45cc4fb051d 0x12298c49b0a62 0x65405248bb805a 0x163c1a58604917b) (w 0x740d9481d903a 0x16a40fd85b6917f 0x230e37a83749183 0x19c46048c58726))))) (q (q (q (q (w 0x55c0d648c7912e 0x232e29981b09193 0x2142466c43b08ed 0x28c097450b8a16) (w 0x97420183f2919f 0x232a12ec01f003a 0x73410848cb917e 0x94c127877891a3)) (q (w 0x234e08a81b48ef3 0x20c04382850051 0x21e37388c08053 0x84246ac2f5072d) (w 0x1f4a46bc1cd0dd2 0x234c46047d38862 0xc02886be9183 0x86410d837491a7))) (q (q (w 0x21c02788c091b3 0x1ae640e86b8810f 0x85240ec8d90e95 0xa6446a48c1832e) (w 0x236e155821e91ab 0x91c06248dd8552 0x2386232846711bf 0xb7410d80c508d5)) (q (w 0xac2062c8e1089a 0xe9a157c2af0432 0x74c10742b18842 0x12440f98792889b) (w 0x1442471c3830c9e 0x94419748e5898e 0x106620c83ac91cf 0xf720f4c1e908f1)))) (q (q (q (w 0x196408648e981b2 0x23b61e7821e91d7 0x17463a9865f0ba1 0x1f2232fc19102ed) (w 0x1d4e04c849102fa 0xab2477c3010b91 0x11aa478c037005e 0xbf430648f38322)) (q (w 0xc342f648f58602 0x23e60c7821491ef 0x87415648fb824e 0x23dc2fb48fd8436) (w 0xbf42ee48f591ea 0x56e0ad817691ef 0x97e1a7825f066d 0x8c219bc111041d))) (q (q (w 0xcda120c2f30482 0x794107433782c6 0x11ac47a48ff824a 0x38c299490185ea) (w 0x1ae2481c1b10366 0x292482c33f0672 0x24260958907825a 0x1c7a485c3530cad)) (q (w 0xe5a486c395061e 0x2374097490f8e0a 0x244e18986fa9223 0xb2a25cc0ff0971) (w 0xb8445342cb85de 0x138624384e0914f 0x203a48ac37d10a1 0xdfc405480f8486)))))) (q (q (q (q (q (w 0x16d605185b49017 0x1d9a3f7c4910fdd 0xdfc2a24767890e 0x139e24584e68a8b) (w 0x552276c48d09d9 0x7c43f341558916 0x7c60f884608fcf 0x1e4a230c1f30ea5)) (q (w 0xe043ed47538922 0x1f6e1bc883e8f27 0x13b22adc37f0ab5 0xdf435344ed8132) (w 0x1a1e1c0868686fb 0x7c2353c48b0fcd 0xa8414841f18916 0x20d21bcc379044a))) (q (q (w 0x1e3437947e78d76 0x1e360e584e68de7 0xa20fbc1f70b6d 0xa600181df00ba) (w 0xce202ec40f0b61 0x78410741df867e 0xa842c1483f8316 0xa842c549178bd2)) (q (w 0x62c10749198ae2 0x247638387be9237 0x238248fc2250761 0x64410a40b5816a) (w 0x248e01988b09243 0x7dc373c0610dcd 0x14f20fbc1f90b52 0xf0421441f982f2)))) (q (q (q (w 0x2496060814e8a7b 0x17e2493c18b0149 0xf822fac5f50866 0x7340d8492984a2) (w 0x1bcc05983a49257 0x24be1b28704925b 0x20de41b80c11025 0x20d2498c13b0149)) (q (w 0x10cc30f4933824a 0x10341d249358c46 0x15402b8022926f 0x109a02ac08100fe) (w 0x75435b40578586 0x2060e881ac80ff 0x16d235bc0f50425 0x16d60e780e10c8e))) (q (q (w 0x112a49cc3011229 0x213e3ee8683109e 0x24ee122824308d5 0x24f642780ff0d05) (w 0x13820efc2b303bd 0x11b2270c4870abe 0x146c2ae832d0fa6 0x23ca2afc56d094a)) (q (w 0x65c23247d390e6 0x250609b816a927f 0x22f6232893f1179 0x24fe0c681930149) (w 0x1dea4a1c1d70361 0xe5c32747a58f4a 0x251e18a8396928b 0xcf24a4c19908cd))))) (q (q (q (q (w 0x15bc215494b803e 0x253e0c780a4929b 0xf324a8c43b08c9 0x9442fd43cd8a7e) (w 0x74c0d7453f8bc2 0x25560e9847692a7 0x5a224fc0ad093d 0x7dc31f416983ee)) (q (w 0x25660f0821092af 0x19660858659051d 0x1852084c1090909 0x18a22dcc5b9015a) (w 0x13624adc23d0486 0x4fc3f844d983ee 0x1fc609a816e827f 0x228a435c3d110d5))) (q (q (w 0x1bbc2eb48a3856e 0x257e056861092bb 0x1f224b0c48f0c41 0x37c32347c982fe) (w 0x21c2de4963839e 0x50c215496583ee 0x1b3c1f680ea92cf 0x25ae095821292d3)) (q (w 0x1fba32dc65b065d 0xc243bf41898312 0x1fbe0e888ca8eff 0xb2421683f10679) (w 0x25b60fb84a487e3 0x25be1c9836111b9 0xcba011c0230079 0x119a01ec46f07b2)))) (q (q (q (w 0x221a4b8c43f032a 0x13c0a44973832a 0x3f4041497582b2 0x67e0cf878e92ef) (w 0xe4a4bcc34710f1 0x7dc29b485390a6 0x25ee21d84788a6f 0x129a4bec13709b1)) (q (w 0x794052497f8386 0x260e0ca82109303 0x2ac4c2c0a90e59 0xe1a4c3c0d501ae) (w 0x60c0b643098612 0x7dc06c83729313 0x1aee35d86c486e7 0x1c7c362c707072d))) (q (q (w 0x4324c5c36106ca 0xd94383498d815a 0x26024c7c395072e 0xf4445e499183c2) (w 0x265602981489327 0xf0a4cbc45f0725 0x68a4ccc4050752 0x57423b499b81b2)) (q (w 0xe7420e499d82be 0x2544123883a883b 0x91c3f6483b8976 0x267e25d895112f6) (w 0x111c1ea824708cd 0x5643ee417382e6 0xf1a4d0c0a3088e 0x5da138c2d304e2))))))) (q (q (q (q (q (q (w 0x1b92169c15902ba 0xb6419c43c784a2 0x263c383896e8dcb 0x1c1c1c949a38f9e) (w 0x19b2154c3950552 0x269642c82a90556 0x152e06c854b0ca1 0x269e052899112d5)) (q (w 0x16662cc84330b39 0x1b6a091c1230411 0xf4c23549a9844a 0x1bac2bf49ab843e) (w 0x20d407a87468dd7 0xb6c123831c906b 0x1f624d6c46708ca 0x5f443d47d9868a))) (q (q (w 0x17660be85d890f7 0x18024d7c43b0aad 0x15ea4d8c623068a 0x188a4d9c583068a) (w 0xf9a4dac5970396 0x1362475c0ad11d6 0x1d42c549b78262 0x2cc0a749b98bbe)) (q (w 0x29449889429377 0x1b26364816e9287 0x16524dec1310f1d 0xde430a49bf84a2) (w 0xc2614f830886f3 0x116248fc0ad123d 0x1166248817f05f6 0x1a8a4e0c62b0109)))) (q (q (q (w 0x14c32a46a383ea 0x26aa4e1c4270852 0x10fc23249ab907a 0x271e2108464938b) (w 0x213a4e4c0f50149 0x7843ee49cb83a6 0x122431149cd8146 0x171c06c8618939f)) (q (w 0x233e05088ce93a3 0x175a4e9c1cf12d5 0x89430949d58132 0xc3618685e693af) (w 0x15c24ecc6eb0c7d 0x25aa4edc08f012e 0xbf42fc496b83ca 0x277e09580a493bb))) (q (q (w 0x1f4a4f0c12d1181 0x28406080cb1026 0x18c41c449e3831e 0x18f631e89e58706) (w 0x1bac2b180971365 0x165a4d9c38311ea 0xb4c0a749e7811e 0x16041bc85f693d3)) (q (w 0x17dc2fa846c86f3 0xb8c02f45f58bf2 0xc72041c0830112 0x254425d888107a6) (w 0x26b44c8897a85c7 0xf0421745f78876 0xed44e348818cbe 0x23cc1dd8628938f))))) (q (q (q (q (w 0x5d417883c293d7 0x271c02b89eb08b6 0xfca02bc2c31102 0x78c4bb445b84ce) (w 0x253e0c5894e9103 0x1e824bbc9b10711 0x26ea496c0a1125a 0x4ec49549b18142)) (q (w 0x148415088b89257 0x109c02b82ca9173 0x12ec1e883b50bee 0x1f7202bc43b12a2) (w 0xb2c21345f790de 0x13e2437c43b0976 0x1b9422549bb83ca 0x11244dd46e588f2))) (q (q (w 0x20c2224c1e507fe 0xbc411f49c783a6 0x108420583c313d7 0x21ac1e8865f08ca) (w 0x3fc09749ed8166 0x233c0b1835a93df 0x27ce062814e93e3 0x29205cc0b9029d)) (q (w 0x24ac05249f5827a 0x204c05981430d26 0x24ac1e086f293ef 0x2921e0c1431026) (w 0x2462409c00512c6 0x276248cc9170696 0x23d42bf80970816 0xf2c4f6838300ce)))) (q (q (q (w 0x7dc2e34963820a 0x17ca4b1c96313b3 0x19c47a49ed85fa 0x1f0c12e836c93f3) (w 0xc7402f82191162 0x1194479843d0562 0x8440f1888700c2 0x26cc31f425d80ce)) (q (w 0x7c1ab89d90dd6 0x97418f824b1162 0x258c20382af0466 0x19c48087a10192) (w 0x85406583830182 0x22c2064c1050796 0x3040648411006a 0x4144b182150796))) (q (q (w 0x9764ed827a8193 0x1042157c2fd0b7d 0x1f842cb42b1820a 0xbf42c6431d870a) (w 0xc743d9834b063f 0x277415784670862 0x19c4ed827b05ea 0x23d413d42af8192)) (q (w 0xabc03389db0706 0x3a2064c9d90192 0x24941e540e9803a 0x3240828887042a) (w 0x233c0ac820e855f 0x9ea18ec9f30db2 0x119218ec31d0c62 0x53a1abc7d313e2)))))) (q (q (q (q (q (w 0xbd423389f1077a 0x276c082835704f6 0xe1606482af13b2 0xe0c1c289f904b9) (w 0x276418e82af13b2 0x41406482af13b6 0xb43e240c98706 0x1da2064c0c904bb)) (q (w 0x78c4a742af93ce 0x1840c5801b0106 0x9ea18ec0c90f8a 0xc744ed85c703ee) (w 0x3240c8838311ea 0xe2064c25d00ce 0x7dc0d2427b803e 0x69e0fb81a6834b))) (q (q (w 0x68a0d4c1f70351 0x7dc32841a383ee 0xe161c083e6863b 0x11221f3c37712f1) (w 0x13c0d844498146 0xa605180288b7f 0x1dfa328c13b0f49 0x7dc2a546d986f6)) (q (w 0x1af60fa86bc8a97 0x1eba184c48d0611 0x7dc32d477f86be 0x1e960a3894c8cb7) (w 0x18e231ac1fb0c69 0x7ec24f463983ee 0x7ce0f987c8893f 0x15823d7c4890fb1)))) (q (q (q (w 0xddc285456183ee 0x1b260fd86c88a17 0x14a23e4c1910fa5 0x22c02a452983ee) (w 0x1f4e1d1842680ab 0x1b623ecc1f71281 0xdec18446d9891a 0xdee1bf88e68613)) (q (w 0x1dfa3f0c1f71335 0x90c411477f8882 0x7ce24781f28487 0x23aa1bbc3770f5d) (w 0xde42f347af83f6 0x208e00f88ae86f3 0x22c6310893508d9 0xb3416b821d1021))) (q (q (w 0x208c00248118d7e 0x17cc49a871291cf 0x214431248eb8c42 0x1a3c0db88b10bea) (w 0x148c30088bf0a0e 0x23d44bb87c50a42 0x141e06483830d72 0x8340d980f50fa1)) (q (w 0x184473420d83a2 0x21444ed850690a3 0x141e0648105041a 0xd5e1ab874f0429) (w 0x292283c1050a0e 0x141a3a7c1cd13c6 0x11bc312450784ba 0x17d430083f50a16))))) (q (q (q (q (w 0x22fc347870b036e 0x1f1429180e7003e 0xe0c35c88f50712 0x276c1ab80c90a0e) (w 0x32442887ef020a 0x20dc10a435784ba 0x324082835713ee 0x84c07e812e86af)) (q (w 0x74407ec0610106 0x23aa283c18b031e 0x1ae41c485250aaa 0x5e4082850713b6) (w 0xd5c0c8838311ea 0x142e12e80c910a2 0x253c0e786b70c8d 0x19c06483570a16))) (q (q (w 0x1a0c07f89ca8193 0x1da21abc1d31256 0x16d4052450b8c92 0x211c1ab818f0316) (w 0x3240e982110426 0x148e467893c86af 0x142a2fac8cf1249 0x27643b4450b93b2)) (q (w 0x19c420087f28c4b 0x171c0fb863f0dd6 0x142c312833f0672 0x8543c38357025a) (w 0x294064821103ca 0x32410881e503c2 0x1e1c09689da8a17 0x23d428580a5042a)))) (q (q (q (w 0xe0c10881e103ca 0x19bc052450b8192 0x27643b4833f0ce3 0x84a35bc38311ea) (w 0x269c4ed81e70a46 0x142c0c7818b0d6e 0x142e1ab80c9020a 0x1124291c9250149)) (q (w 0x78410a83570a16 0x11244a780c90422 0x246a285c0c90a16 0x148a35bc1e1119e) (w 0x8540f0852383ca 0xd5c2858191108e 0xdcc30c43578192 0x171c37589568a17))) (q (q (w 0x1fce1f183a48d73 0x84c45f80f501d5 0x142a458c1d30c8e 0x8540db80c110b6) (w 0xcfc338818f0422 0x22c42e386b70c4a 0x189608280c906ae 0x256242dc12d11f1)) (q (w 0x1e1c4ed48b18316 0x158e375856291cf 0x63c4ed81e701f9 0xe0c47a862511ce) (w 0x3f608280c91162 0x18964b5885b0149 0x3f606488b101fa 0x13ec2aa845706f1))))))))) (q (q (q (q (q (q (q (q (w 0x10c41c385210a4a 0x4bc0f589bb067e 0x63c4ed81e70426 0x1bac35c88e702f2) (w 0x23d42028407138e 0xe0c064835701fa 0x3244588625020a 0x85402b883a81fb)) (q (w 0xe0c1ab80fd0322 0x14844f240578192 0x15e03380568193 0xe4207ec0031045) (w 0x15c30541eb86a2 0xde633d841086af 0xde4203827b0e15 0x41403081770356))) (q (q (w 0x73c060872b0806 0x41410882150796 0x22fc00241ab86ae 0x6b609881ac84f7) (w 0x63c2d3806104f5 0xf0a0d5c1ab0316 0x2cc065881d045e 0x8541e5840b041a)) (q (w 0x83620283a910a2 0x8be1cb87b70641 0x2074117840b0559 0x21440d5820d0a0e) (w 0x6ae1ab81050e56 0x83639582ad045d 0x6ac10a85f50795 0x25b42a9427b820a)))) (q (q (q (w 0x9ec0bc85c711d6 0x101c13341ab8356 0x9740d5427b8e16 0xc8607d874e8357) (w 0xd5e05080cb0f91 0xd5c1bcc25d0795 0x6ac0828191042a 0x22c449282148357)) (q (w 0x2940d5821103a6 0x6ac458821103ca 0xe4c370847886af 0x29422485f68723) (w 0x182c1c8835f0896 0x15c1ab818f0426 0x63c4c081ab1162 0xd5e0d588b106ae))) (q (q (w 0x211c10a81d30a45 0x6ac45883570322 0x191c07a894e8357 0xe4618e861886af) (w 0x112e2b586770b8e 0x10d41c2829d0cc5 0x18ec28083c9086e 0x178c180856b0c86)) (q (w 0x188c2f9857f0c26 0x101c10682350c42 0x4ac4ec844b080a 0x182c08b892701da) (w 0x84c108817906ae 0xd5e02b81ab0e86 0x171a1e0c3c1106d 0x1e8409883c98a16))))) (q (q (q (q (w 0x82c1e081b70182 0x112e08281ab06ae 0x58c169853d0e89 0x82c07d80a5027a) (w 0x112c08281ab06ae 0xbac46a83848897 0x15ac340850108af 0x184c2f182250ad2)) (q (w 0x182c2e381f70be6 0xd5c10583c100ae 0x112c2028407020a 0x73c4a743c18356) (w 0xf0410a85c70897 0x19dc1c844fb86ae 0xe4627d81f70ad6 0x11c32180bd0271))) (q (q (w 0x69c0768301086e 0x27441e480a50e26 0xe4431086230be6 0x12943c485530cba) (w 0x104c0b284fb03ee 0x63c0bc8727036e 0xd5c1e082150896 0x92400a40478356)) (q (w 0x1a041754139872e 0x7dc18082250ad2 0x17cc2e386130bc6 0x11c20284070c42) (w 0xd5c1e082150896 0x92618085f0808f 0x4c40db81d30791 0x84410a80c10f42)))) (q (q (q (w 0x84a1abc047031e 0x22c40e986471392 0x6ac1ab85c70723 0x19dc18e43c1808e) (w 0x18ea18ec1f70ad6 0x7dc18e861b0492 0x45c10881790782 0x11c10985f70862)) (q (w 0x11c45883571302 0x164c03a85fc8493 0xc741128456863b 0x1a0428085eb1372) (w 0x7dc2b4856b09b2 0x6dc106874b06a2 0x1e84098860b0b8e 0x84410a81e70182))) (q (q (w 0x271c02b818f10b6 0x6ac1248405080e 0x1c4c3104357808e 0x10c425285530be6) (w 0x7dc082812f1376 0x84c0bc85c713be 0x9244e388b10422 0x26041ab80470356)) (q (w 0x11e02388b106ae 0x17ba0d5c1410009 0x276c30542498602 0xf0637385a886af) (w 0x4943fa4047808e 0xf2610a8211024e 0x112e05281e30d11 0x21e2023c067008d)))))) (q (q (q (q (q (w 0x135c28981a50faa 0x20744ad839688af 0x1c1411844fb8626 0x83a283c2c30dfa) (w 0x26c2285c1e3024a 0x1944094523831e 0x10140a1892d1256 0x155616183348a7b)) (q (w 0x221a2d3c7f7043d 0x1d6422745eb8316 0x17c64dd80a48bdf 0x2922fac07506f5) (w 0xe42312c8b10d16 0x84c108893d031e 0x11ea1c8c8b103a6 0x79c1ca82130972))) (q (q (w 0x7d42eb44b986ce 0xcea35cc5a90d13 0x1944379426384c6 0x140a18637074a) (w 0x171c0de81888c6f 0x250a328c5d70c46 0x250a3a1c1b303b6 0x232a3a1c74301be)) (q (w 0x6ec276474583ba 0xaf615e842a89db 0x178a1aec35d0671 0x514416474f881e) (w 0x7d43b686bc8f43 0x107615b841c83eb 0x1b7a091c1870245 0x22ba0c3c4a509ca)))) (q (q (q (w 0x1eea010c0210006 0x15ea36fc21907fa 0x1e8433d476d86fe 0x38c0da47a1874a) (w 0x1e84373841081c7 0x1e86033873f080e 0x113a15ec4410579 0x1f2618a830f0596)) (q (w 0x1e863d080670e79 0xb323eac43d0f35 0x193c19e833b069a 0x28c08186e4859b) (w 0xce415d87e90802 0x92a372c64f06a2 0x1b843ad47f58026 0xd443a680a30206))) (q (q (w 0x1b8413084008dc3 0x193c12d83510e9a 0x1400f82cc84b7 0x98603387a100c2) (w 0x1cf2166c2430559 0xb64387426184c2 0x98603382608dc3 0x1702387c3950c9d)) (q (w 0x17a23adc5bd06fe 0x9821bfc60506fe 0x986033873f0816 0x1a5a2bbc76d0aed) (w 0x120c3f2476d8286 0x1c1413f874c8f43 0x1e7c372474d862a 0x1f62372c64f0fd2))))) (q (q (q (q (w 0xb6414a479f82f2 0x1dfc38f42958e36 0x16e435142d98546 0x189c2cd85ab0396) (w 0x18ca23fc26108fe 0x187c31189b5011a 0x1c1416186fc8b57 0x161a351c30f1086)) (q (w 0x16662ce85990f42 0x175a2b8c0950ae1 0x244c32746fd858a 0x1c3e4a2870f0e4a) (w 0xe520f5c1eb0c9d 0x19cc32787a18e22 0xe042f4470f8e1e 0x1fa604685708fcb))) (q (q (w 0x193c20583a50f91 0x19b4387864f072e 0x1fde32783950c9e 0x120c49a89b509cd) (w 0xcfc01887e91027 0x1bf4130887b0c46 0x1c3c327839510fe 0x193a3fbc6210fee)) (q (w 0x204a3fbc7f710ae 0x165c31186010692 0x204e2cb857f0122 0x1662411c0950afd) (w 0x1fda2ccc4830b56 0xe522d5c70f080e 0x25142d5864f0df6 0x69a2d5c64f045e)))) (q (q (q (w 0xc4c1cb46fb9372 0x1c3e39e85ab0c9e 0x162a2fcc7e50bf1 0x212a1c0c58d0702) (w 0xc4c39f43f187e2 0x16362d5864f072e 0x96c0f547e58816 0x113c199875083d7)) (q (w 0x101c3a583a506a2 0x16ac10d82610c9e 0x96e3f2870f0b1a 0xcf42b7859908fd) (w 0xa5c00286f10fd2 0xd4c43d8031006a 0xe5c3a585d705ea 0x102c203840f058a))) (q (q (w 0x1c3c2d582610c9e 0x1c3a199c25b0b1a 0xccc12d858d03d6 0x96e44f862883d7) (w 0x10a2199c43109cd 0x11fe233875f0e32 0x193c1cb83150e79 0xc6c3d044e783d6)) (q (w 0x7ac327858d872e 0x120c3c641eb89ce 0x16661c9864e89cf 0x1c7a2d5c6c70ce5) (w 0xe940f5864f0eb2 0x1882387c7250816 0x193c39282a71026 0x1bf4130887b03d6))))))) (q (q (q (q (q (q (w 0x193c152870f10fe 0x193a153c72503d6 0x1c9415381eb0cce 0x7ac1518708854f) (w 0x1cf4153864f0e4a 0xa542058724854f 0x193c18a871f054a 0x1cf40f58725054e)) (q (w 0xb0c3888338852b 0xa540f5864f12b6 0x15fc04884e6854f 0xd341a988dd0b2e) (w 0x199e0f5864f067e 0x18cc0db80891369 0x1c1446e82811046 0x199c2cc82f5061e))) (q (q (w 0x188430f817f126a 0x98432784830b6e 0x188c14a82a703d6 0x1aec10940898dfa) (w 0x1d3437242a7842a 0xd4419c82c30576 0xa540f5864f0112 0x1c444ad82428113)) (q (w 0x18ce32781eb06a2 0x193c04483150726 0x1994044c73f052a 0x7ac327827d069a) (w 0x103c2d44665852a 0x98c16080048d77 0xa9410f8665052a 0x2240f5864f0546)))) (q (q (q (w 0xb843e982308113 0x22440e837505ae 0x7ac13e864f071e 0x256c39f42638ce6) (w 0xa5632781eb0e22 0x188431189350ccd 0x1c9414a826110f6 0x25419942958dfa)) (q (w 0x5f40de857708c6 0x21fc2eb82ab048a 0xcfc2418263058a 0xdfc32781eb071e) (w 0xab2131c2610b66 0x98c40785ab005a 0x7ac13e86730eb6 0x5e421884e684c7))) (q (q (w 0xb1449d84630bae 0x22c160c1eb048a 0xe0438888dd0af2 0xd341a986330bf2) (w 0xcfc1c7829504c6 0x193a131c1eb0c9e 0x98e13187250cae 0x7ac4ad82c30461)) (q (w 0x1a432983f0852b 0x101439782951122 0x984327838f1196 0x1662199c08903d6) (w 0xce419d82bf0c8a 0x98c0f587250666 0xcce0738004857f 0x22413087ff036a))))) (q (q (q (q (w 0x2374072803886ff 0xdfc001804f036a 0x7ac327834d1196 0x1c94072c6570112) (w 0xafe131864f057e 0x23741c087e90581 0xcfc1a683530e22 0xb142eb864f03d6)) (q (w 0x6d421181ee8583 0xce419d83ef07d6 0x1c1c14a85f90582 0x101413087251012) (w 0x224131864f057e 0x1c6c37084f484c3 0x7ac33983150486 0x394044864f080a))) (q (q (w 0x193c13182bf04c2 0x394203808881cb 0x39433a872481cb 0x1a7429b40e58c9e) (w 0x101c07241eb8fb2 0x2342c340898112 0x98604484a481cb 0x188a131c5d90b5d)) (q (w 0x121c3104295890e 0x6f436b85b6857f 0x26c1c542c1857e 0x22430785db0ba2) (w 0xb1604486a68137 0x22403a81c50cb5 0x173a1c0c25106ff 0x2642ea43ef8132)))) (q (q (q (w 0x7dc4db855e87e3 0x1b3444a44838112 0x121e3c482b30a86 0x139e10c821b06d9) (w 0x1f841f087cb0655 0x144c26b825101b2 0xe2a26bc0890a82 0x13d604482a11172)) (q (w 0x6740fb84870edd 0x94432d44878112 0x245c04d85828a6f 0x2b4239409b8c1e) (w 0x55421c44738112 0x1a3c168829b053e 0xddc27887b309de 0x55604484850f12))) (q (q (w 0x1952168c8b70ed1 0x10ac3df8467009e 0x17521bbc2d705c2 0x1454241837b037a) (w 0x10e604481f70f12 0x13bc2eb80670581 0x2240fb82bf090a 0x208c46d83968583)) (q (w 0xd941b085d70582 0x178c21c80750b2e 0x1862160c33f057e 0xb04300443984a2) (w 0x15064ea860a8583 0x13bc30586510c41 0xafc0ce81f7090a 0xb06160855f8112)))))) (q (q (q (q (q (w 0x120e0e280750905 0xacc2bbc55b0c31 0x236c156823d05e6 0x7dc15f86f5072e) (w 0x178c241859706c2 0x1e422bcc2bf067e 0x18842db84870342 0x1454128837b0c16)) (q (w 0x18c0fb82bf0f12 0xafc02386190112 0xcfc2bc85e30112 0xa32160c6010582) (w 0x3c41fc826f04e6 0x19c2db817f0992 0x11bc2368235086a 0x175c2cb81bd10fe))) (q (q (w 0x120c16085e307ae 0x145424284ef067e 0x15b428187890d1e 0x3c604481f7057e) (w 0x1882146c2ab072d 0x230a078c55f01e2 0x2364202823105ae 0xc1c31d43f98582)) (q (w 0x1dc3b884350306 0x8a4159832d0656 0x87c11a823d05e6 0xa642f186130b6e) (w 0x15b428187890a2a 0x52203bc08903ee 0x101403b4307858e 0xfe41b08365072e)))) (q (q (q (w 0x3c402382c1067e 0x1de3108089057e 0x18c401686eb070d 0x3c6044860b000a) (w 0x3c21fcc02d0e51 0x7dc15f856d0a4e 0xcfc11882c70112 0xb0403b840509ce)) (q (w 0x23b423140778c02 0x552078c36106ca 0x6f4209860b0a82 0x10c407881f70bae) (w 0x175c2cb81bd08da 0x1e24241868f0bc6 0x1dc22881f7067e 0x21044c741558112))) (q (q (w 0x6f43d442c18f36 0xcfc46c85890e36 0x16bc0cf832c886b 0xbcc03381bd0566) (w 0x24ec11e846d02f2 0x145416083970862 0x2240fb87890d1e 0xcfc241843510fe)) (q (w 0x2240fb87890d1e 0x1e2434787aa833f 0x20a21ac08903ee 0x10d40db871b087e) (w 0x8c416b836d050a 0x139c1b8833f00c6 0x55603b8155033e 0x18642cb89d10701))))) (q (q (q (q (w 0x103405b419f833a 0x274429b438188d6 0x10d6044819d0c32 0x3a2228c04f0a59) (w 0x122c2eb448781ee 0x118a0aac1550917 0x14de1708759076a 0x8b449d841f016d)) (q (w 0x169c07880b7879e 0x103429b8375043e 0x15e61bb88c48abf 0x10422ccc08912d9) (w 0x2442225c1970896 0x84c22584091102 0x16642ae846d036e 0x24ec218819700be))) (q (q (w 0xd844b9887f0582 0x1bd41cb855f0af2 0x554031819d067e 0xed4214455f80ee) (w 0x16ae3df846300b2 0x11b42ae84d70c31 0x16bc0db80828b5f 0xdb414285ab0862)) (q (w 0x101429b85a90bc6 0x18c0ce833f081a 0xfca29bc37112e6 0x84c0cb844b1392) (w 0x157423681b70422 0x107c38682830b32 0xddc118843106da 0x139c4b985370e36)))) (q (q (q (w 0x67419f855f06e2 0xe5a1bbc07702aa 0x21fc07885a7016e 0x109a05bc36106ca) (w 0xc1a225c463076e 0x119c2138429032a 0x9144c745378f7e 0x157e3cd846311b2)) (q (w 0x16ae0cb871d1181 0x67a05bc40d016d 0x10342d480b7080a 0x182c2f18077067e) (w 0x15e205bc3770912 0x2204109419f833a 0x294163805f03c6 0x24ec11e819705e6))) (q (q (w 0x10fc0cf887f072e 0x182c05b855f05c2 0x1dc0aa83770912 0xb8422582f280ef) (w 0x1dc30040b785ae 0xb5c3de40778c46 0xa5431341558462 0x78e04487b2833f)) (q (w 0x180415f84830b2d 0x1dc19f8315125e 0xb6c2738324852b 0x182a1bbc29500ee) (w 0x7dc19f80890ea6 0x1dc14a85d705ea 0x15e63e380a48abf 0x278400a45af93c2)))))))) (q (q (q (q (q (q (q (w 0x149c1c386eb1212 0xcfc4b980890ada 0x1224142827d03ee 0xdb4273837105ea) (w 0xa541bb860b05b6 0x56311855f00ee 0x7dc2ad88790b29 0x19c44a40778112)) (q (w 0x145403b429580c6 0x180404481f70f12 0x8f417982b30bc6 0xd9c336833f072e) (w 0x25842eb4077802a 0x186a03bc07706ef 0x156c29386090f02 0x17ea2afc0890ada))) (q (q (w 0x1d4a168c08905a2 0xcfc2f085cd061a 0x17e619f855e8b67 0x173c2fd88b70ea5) (w 0xfc430446338112 0x18cc2fc855b07e3 0x16422fcc6ad067e 0x149c4f286090bea)) (q (w 0x7dc3c4856d0a2a 0x17d62f186ad0112 0x173c2c784ed0bf5 0x2240fb85f50c06) (w 0xdec03a859689db 0x2240fb87890a2a 0x17ea1f8c3f10beb 0xfc42e7858f0126)))) (q (q (q (w 0xfc635685e309da 0x17842ef83e70b15 0x1dc19f83f087cf 0x13b604485b287e3) (w 0xacc356833f0aed 0x13b41b583690b4e 0xfbc16844ed83ee 0x7dc19f84ed0bf6)) (q (w 0x541f880770d5a 0xfc604489e487df 0x17342b685270132 0x1ab40fb833f0bc2) (w 0x1dc0fb85f90112 0xfbc1d282950566 0x192c1024077833a 0x13bc2eb81f710f6))) (q (q (w 0xa5604481f7090a 0xa521f7c8790b2d 0x182a14ac37700ce 0xa5400a84ed86ce) (w 0x86610c8844852b 0xe0c356833f0c79 0xa5614a81f70112 0x2240fb87b50b21)) (q (w 0xcfc11882b30cda 0x21e42b885d68b67 0x23740fb856d0a36 0x8f417982b30436) (w 0x16cc10c8089072e 0x1dc00a833f080a 0x1de00a84ed052a 0x163c46e80910af5))))) (q (q (q (q (w 0x17ec1af8367072e 0xa541bb80770b9e 0x146c1f74077802a 0xfbe04481f70ada) (w 0x175c14a809900ed 0x10a40b8847e80ef 0x12ec33683cf074a 0x66214ac43b08c6)) (q (w 0x195415e88a102ba 0x10ec3af84bb00ce 0x1dc14a819d00c6 0xb1c2964571802a) (w 0xf3c1d282410852 0x12ec0ce85710fda 0x5403b843b08c6 0x6641f1899c858f))) (q (q (w 0x1d7c0ccc067004a 0x175a296c4bb0876 0x14b416344918922 0x178203bc01500ee) (w 0xb1e35a86090bea 0xb1c37589db0f65 0xb1e04481f70d6a 0xb1c2fd89db05a1)) (q (w 0x7dc19f8005005a 0x5433680630d6a 0x180406c8544858f 0xe6c2d485e30c32) (w 0x52415984290e62 0xe5c11e806705e6 0x5264e6819d00c6 0xe943988307084d)))) (q (q (q (w 0x52410c42d1881a 0x1dc00a833f058e 0xb1e2fb82128293 0x5403b814903ce) (w 0x1dc03387348293 0x540a484430e5e 0x21e40c188668293 0x184c2cb85b7015a)) (q (w 0x180404481f70c42 0xe5c11e82f30566 0xcfc20284090b52 0xc1e00a81490cda) (w 0xacc30086b507dd 0xc1c10c84050462 0x12183c149067e 0x79c031873507f2))) (q (q (w 0x5403b8409060e 0x87a0a4c0670292 0xa0c1e783b70e46 0x26444dd88cd074a) (w 0x1d7c29b8195014a 0x52421d84bb08c6 0x1de00a819d00ee 0xc920a4c3130cd9)) (q (w 0x1dc0a482db0432 0x238c2d84307802a 0x24c2cb43b78b9a 0xfbe04487690bae) (w 0xc1a1fcc64b0bad 0x1da2276c01509da 0xcfc04482f513aa 0x13b41bb807703ee)))))) (q (q (q (q (q (w 0x1dc0a4860a89db 0x110c2fb452d802a 0x11c0f382130e6a 0x5427683070d6a) (w 0x14de044852d0706 0x26740ab83e30851 0x79c3c387350886 0x2241c186b5008e)) (q (w 0x542968537060e 0x24dc350430789da 0x128c2d481a50262 0xdec32d851d01b2) (w 0x18242c8853f00ea 0x13b604483150bc2 0x148425184d70df5 0xe2226bc0d90a56))) (q (q (w 0x1476044849113aa 0xf9a26bc4d70c31 0xacc43c832b137e 0x16a420683a5084e) (w 0x1474290851309ae 0x22840db84ed05ea 0xc1c18a843b05b6 0x22419f801500ee)) (q (w 0x115e03a845687cf 0x178c2cb80750869 0x6441d2886e886b 0x10ec4e682d1081a) (w 0xcfc1f384350b52 0xb6c45081b7033a 0xc1c18a80150876 0x543f6860100ee)))) (q (q (q (w 0xb4603b8307062e 0x115a1f3c3150c15 0x147429085970112 0x6dc21d82f507ce) (w 0x65c41d821487cf 0x78421d89bb014a 0xb6c450860107ce 0x5416884050876)) (q (w 0x1dc1838315067e 0xb6c18383170fd6 0x176a00ac01500ee 0x1de3548627091e) (w 0x1fa2168c1b71195 0x175c0318005005a 0xf9e3e488c4860f 0x16b4242817f0ee5))) (q (q (w 0x19c04485bb0c9a 0x16ec2e580e50b0e 0xb5c3d640e5802a 0x5407285c8886b) (w 0x21ec10240e580ee 0x121427785d7136a 0x19c0448077010e 0x171a072c30701ca)) (q (w 0xefc2f74457802a 0x1e442db43bf85e6 0x10ac09886210112 0x21c00288bf0e5e) (w 0x2314165853d00c6 0xc3c1df44d786e2 0x135e1b884d705ae 0x135c0cfc2bf033d))))) (q (q (q (q (w 0xe9421a83e6857f 0x39422b88d9057e 0x2b40b642bf86e2 0x188430985b70306) (w 0x21c044848509aa 0x67c02384090b52 0x5407285c70112 0x12072c2bf080a)) (q (w 0x2dc3ea42bf8eda 0xc5446c88c5062a 0x13d205bc37101ca 0xc341db40e584a2) (w 0x3942ba430d8bc2 0x1b2a072c5cd0baa 0x24bc2d343718ca6 0x178a1dbc36106ca))) (q (q (w 0xacc03b833f0aee 0x10341db80670986 0x1dec3978830876f 0x7643e881b487cf) (w 0x10341df84250362 0xefe00a80b70b8e 0x139c1df82db0649 0x157a1dfc0b7076e)) (q (w 0xc3430585d70132 0xacc1f384c300ee 0x10341df8759089e 0x5419f85c7076e) (w 0x8b41c04077816e 0x169c20f887f079e 0xd841b2831501e2 0x8b6442808281e3)))) (q (q (q (w 0xd8604484390525 0xc4414288330459 0x2dc03b85c70f2a 0x10940d8422d802a) (w 0x8b600a85c7045a 0x141427782030bad 0x11a4110817906c2 0x2574212842105e6)) (q (w 0x143e8802d036a 0x130c2d485d100c6 0x542e385e307a2 0x24fc059817686c3) (w 0x171c1b083818286 0xb42b14361802a 0x182c0448063000a 0x6dc2e8836105ea))) (q (q (w 0x75405283810986 0x3c42e3822d03b2 0x1dc19f8015016e 0x232c2e3422d881a) (w 0xe2c34d80e486c3 0x1bac4ea80e58112 0x194c016895d0c16 0x16a42e887d1036a)) (q (w 0xe060ec81b70986 0x22341c088270149 0x3c42e3836103b2 0x11b404d4361867e) (w 0x12fc262868f0a4e 0x10c41e180a7021a 0x294213895d07a2 0xdc417882cb005a))))))) (q (q (q (q (q (q (w 0x130c2d4888d0ba2 0xbc616587608137 0x232c0db81d90136 0x103411685c706c2) (w 0x5419f807701e2 0x171a03bc601016e 0x1dc04dc0150fde 0x4544024077816e)) (q (w 0x542e384110066 0x122c311401580ee 0x456204801480ef 0x76616b82db0461) (w 0x21ec0db895d0405 0x21fc49788cb051a 0x2240cf84a509ca 0x115c26185a90bae))) (q (q (w 0x1cca116c0b7022a 0xd8610982110e52 0x21fc11681d1051a 0x2dc08a8457125e) (w 0x10140328636845b 0x8b622b8015045a 0x6d40ea83ed0de5 0x159c1f941d58362)) (q (w 0xc9411881d5084a 0xdb4141827703b2 0x139c22b80b703b2 0x7561168015080a) (w 0x8b616b82e112cd 0xbcc07384230369 0x263c146823d0072 0xc5443f80f10582)))) (q (q (q (w 0x540ea8457022a 0xa1c31740f1816e 0x6dc002802d0de2 0x45604481b31096) (w 0x8f630980ad0b6d 0x4540698287821e 0x22424284c70b52 0x4562e884c30bae)) (q (w 0x8c6118841f0e35 0x101422b84090229 0x182a08ac01501e2 0x26c08a42c1939e) (w 0x1d7c4a4409b816e 0x2de16b82e11066 0xfca08ac2e10e35 0x8c611880650666))) (q (q (w 0x8c417883ed0e81 0xdb413b828309ce 0x3c4202809b045a 0x5622b801503aa) (w 0x26e25d875d0331 0x1802078c0890ad1 0xddc0ccc6190ab6 0x169c159840d0986)) (q (w 0xd7c1b1833f0292 0x240a0eac0150bc6 0x662116c4270e5e 0xddc208822d0566) (w 0x7ca0ccc33f074a 0x66422b41f38112 0x115c04381d50bc6 0x1294064860a8333))))) (q (q (q (q (w 0x32619f80890d5a 0x156c15989bd0ff9 0x18220eac089067e 0x3240ea85950126) (w 0x188430086ad02fe 0xcfc18685d7002a 0x24e2db819908ae 0x3260bf80ad09d5)) (q (w 0x24e22b80870125 0x12f40ccc98d0c25 0x1764378820909ca 0xc4c2d48377051a) (w 0x24c20284090cda 0xc1c2db85d7002a 0x75604984090986 0xc240e383030cc5))) (q (q (w 0x13a429282050712 0x12740b641c78112 0x32408e8119038e 0x184c305817f015a) (w 0x9ac19f86210b2e 0x16a42db86ad0bc6 0x10140ec840906de 0x3260ea82190126)) (q (w 0x32404c808d0b21 0x130a064c5d703aa 0x24e04980c90812 0x115c04987450029) (w 0x326044863c8127 0x4fe09f81d30e69 0x74c3ee85f70fcd 0x71c2218734838f)))) (q (q (q (w 0x5422b809303a6 0x254c2108954838f 0x1daa0eac3ed07c6 0x75409f42098112) (w 0x540498457038e 0x4fe18a82948127 0x1c6a0e3c0c71075 0x10341d284270596)) (q (w 0x24c09f82190876 0xb2c23f41d5802a 0xb6c05b422d884e 0x1d5407285ce816f) (w 0x257424889db0dd6 0x118c17a860b0112 0x16a421d83b51176 0xcfc3d2822d0822))) (q (q (w 0x10ec45081b703aa 0x24c09f8457016e 0x19b205bc8c7002a 0x2dc21d83150136) (w 0x175a04dc0150126 0x257430589db0eaa 0x10c072c08905ea 0xa1413e833f01a2)) (q (w 0x130c07285a881a3 0x25440668043036e 0x16a419f81c701a2 0x9f40db84090986) (w 0x2943af836f050a 0x76445081d703b6 0x115c04d84050432 0x24c00a843b016e)))))) (q (q (q (q (q (w 0x6542f882c68137 0xc4425d875f016f 0x26c0e989550506 0x54049843b08ae) (w 0xf3c1d2847e8137 0x34621d831108c6 0xffc1f486e90149 0x267c3ae80d1004a)) (q (w 0x7743f6843b06d6 0x1fb44cf875d016e 0xda41b381dd06b2 0x24c21d809b06d6) (w 0xcaa00ac01508ae 0x24e04482510b46 0x115c00a8065057d 0x196044838c802b))) (q (q (w 0xcba04dc0890711 0x22419640b78112 0x396044832a81a3 0xe1a09fc0890715) (w 0x22417541d58112 0x86604482ec83af 0xcc2116c08905d1 0x22414742318112)) (q (w 0xa460448290851f 0x1aca149c0890525 0x2243b442958112 0xb2e0448766858f) (w 0x1e42174c0890f1d 0x22431d42eb8112 0xbc6044848485db 0x15b2181c0890f11)))) (q (q (q (w 0x2242b543078112 0xc36044854e8613 0x14a2192c0890c71 0x224114432b8112) (w 0xb9e04482e68453 0x7c2196c0890c7d 0x22443c41f18112 0xcc60448460865f)) (q (w 0x1382199c0890cb1 0x22426c43598112 0xf6044803c86d3 0x18ba1b5c08906e5) (w 0x224084436d8112 0xdce04486348213 0x15821c0c0890f5d 0x2244be43878112))) (q (q (w 0x15e04480568713 0x1e2a1c5c0890c85 0x224157438d8112 0x11e0448046855f) (w 0x61a0fac08903e9 0x94414940898112 0x5f424f4187844a 0xefe28781d6876f)) (q (w 0x1fd21bfc34906fd 0x152119c0670466 0x152c26f811f0962 0x203a08fc1c509c6) (w 0xc2c27b43e786a2 0x10342d44305860a 0x94406c83328617 0x6340ad846687d3))))) (q (q (q (q (w 0x209c11f83c282b7 0xd0c09f423f87a2 0x9fc385413f8536 0x107e347830287db) (w 0xc92212c4ef05e1 0x123c044432581b2 0x5060a081b48113 0x8fa213c51f051d)) (q (w 0xe7c49444358166 0x21bc13c84ba8873 0x82615b8208889f 0x1e4a22bc15d08f1) (w 0x9dc1334461873a 0x11a6472821884cf 0x20f223fc4910c15 0xadc30044858816))) (q (q (w 0x26bc30f448b8be6 0x127e1cb847e8923 0x87a252c1370b8d 0x11fc15282a3090a) (w 0xa8e24f837700ee 0x12161bb831b08fd 0x19f423f449f8546 0xddc23f831910b2)) (q (w 0xa8e24f82a300ee 0x1cec24fc2b70c3d 0x18044d7849e897b 0x3aa24fc5f300ee) (w 0x21ec13140218042 0x9fc25e809284c7 0xd8c18a85f30532 0x12141bb8319043e)))) (q (q (q (w 0xd8c1ca807708fe 0x12141bb8319043e 0x26ba25ec07708fe 0xddc18c8315126e) (w 0xc9c1eb807708fe 0x143428082e68987 0x103412882b7045a 0x130c30f82f50546)) (q (w 0x11fc1bb83150be6 0x135e46e83948987 0x1f41e8881700d5 0x165c0528431011a) (w 0x4c40ee81db0836 0x144425981b50366 0x17cc11685090da6 0xd8c40f82f5062a))) (q (q (w 0x12141bb8319043e 0x171c2eb807708fe 0x16a425e80d301b2 0x142428a82310986) (w 0x17cc15b82f5045a 0x94423f8377062a 0x135c4ae810a80fb 0x8b428884c700fa)) (q (w 0xc542f982f5056e 0xddc18c821f06c6 0x16a403b847f090a 0x216203ec4810986) (w 0x1dc1b1873b04fe 0xddc2428319043e 0x1f603e861f08fe 0xe9430986870921)))))))))) (q (q (q (q (w 0xbd4193825100fa 0xddc18c83150be6 0x1f61eb807708fe 0xc6410f83630ded) (w 0x1dc23f848506ee 0xe9203ec07d0c02 0xa8c2f141db876a 0xc9e20485a88463)) (q (w 0x29c09881770b6d 0x804086841b02fa 0x142427784c70da6 0x184a25ec4810a22) (w 0x12f440584c3880a 0x135c2d486f11046 0x6dc30082b70812 0x187c404843108be))) (q (q (w 0xff439d847508f6 0xc542f982f50c32 0xddc18c821f06c6 0x1f403b847f090a) (w 0xe4a03ec5d70462 0xa34415448586ce 0x11fc03e8392897b 0x127c049861889b3)) (q (w 0xf3c20286ab0752 0xddc03e82250c26 0x18041af866d067e 0x1dc23f84d906a2) (w 0x122c10c40938be6 0x1f4355861f093f 0x1dc23f84d906a2 0x127a270c3770be6)))) (q (w 0x1dc23f84d906a2 0xeb41cd84910be6 0x13841e283cf0c26 0xa4427f86810a6a) (w 0xd7c33683770126 0x1dc23f84d906a2 0x127 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,224851335921670),(5,1950097124108599303),(7,84628054342285375062548490),(8,954875282531164297),(10,1094496220117393614),(16,73148646149317538956542123),(17,45195374578215704483761936998206676998),(18,9335174031210683580598),(20,869294244422115472),(30,63145347830456800377835441619514777626),(35,136352395354240),(37,120960507420812),(42,703177749821736581388625387526),(43,869295341987176495),(44,869296994879168658),(46,100067302817846),(50,12987084341976047943712),(59,16913006721),(62,14564196481),(63,842273747780321437),(64,869297544366473373),(65,846775696529440908),(67,12550848575),(68,626464155262989642046774902816),(73,963875882031251535),(77,12987084341976316444704),(78,3874275662226906251304),(90,9187577528183787217063),(91,1558296054712582170),(92,599232499111769452597506064552),(98,76171514204267911373553831),(100,9150161574644729495584),(104,1558296054712647706),(113,102816284008587),(114,1558296054712647754),(116,102266259734699),(120,28186771518),(124,139104596893867),(126,133055605555339),(132,4722645732437975711782),(138,9187514498132184047816),(143,2535566147432336652994530718654470),(145,792320315233275877970132860945),(156,8301971678660090011788),(159,106390194929469433955590176),(160,102816619511955),(164,1139534415615697111),(167,8929061902373466046630),(170,69521536658088626178605256),(173,1121515066753458342),(176,195164521971718),(180,11437499272096421175334),(185,76473745605103084304244904),(195,12322906983029065572431),(196,11806461196059701395516),(204,11142869282523416231983),(207,16913465473),(209,1414163272303001642),(210,1414163272303001626),(211,1414163272302936090),(212,1414162721943142426),(213,102816619585674),(214,103366643761203),(224,11585118260682304167978),(227,9335174031210347634857),(228,1747432393037717551),(234,12987084341976316444752),(235,188022394642502),(236,8486497687635838484680),(237,15705383139),(239,14697603155),(241,4722803382616404246560),(244,1139544860908757149),(245,4243021385370190667802),(247,9187577560622870315190),(248,562985691509047338),(249,544971292731113504),(250,4722659247634904252433),(251,516155),(252,12952510521),(260,38689869393186286123597850),(262,9150598488137666199696),(267,222656742391880),(268,188022327492678),(276,1504258905759932423),(278,188022394642514),(279,1117016417009008840),(280,12885958734),(281,4706088545754927845858890942316688),(286,126456051392551),(287,616563963369094326633557729446),(288,8597218685024632193230),(289,1135044011537080521),(292,1035945570160394329),(300,32039633624114613744893962),(301,73450766923757856256327884),(302,1499281),(303,1013430326776144011),(304,27717009470),(305,136352328237113),(307,995415378242396298),(308,66196437184256244849172618),(312,299616854461565931802300153900),(316,9335174031209609765079),(317,73148720008353628869181578),(323,11142869348494583652394),(326,123709555286161),(327,183623811194954),(328,183623811194950),(329,183623744045126),(330,4611978786491248934941),(337,13893107841),(339,76171477090079192823234716),(340,136904298954897),(343,5755960665082172211262),(344,128658297176111),(350,1139544310817661106),(351,133603213631634),(352,16913268865),(354,562985691509030944),(355,4722803382616941117472),(357,4612231017210124419128),(358,76171514204256367978053776),(359,8929206035155875692742),(360,1531965),(361,103916131229862),(364,9335147004664445804751),(369,626472924476808986263375249577),(371,1504328733204078666),(372,576494840922431538),(373,576527276918104114),(374,4722911482202137542712),(376,28992077886),(385,27918336062),(386,224306882355276),(387,28723642430),(388,28455206974),(389,1892398),(390,35063091961364546388115530),(392,136903762043084),(398,8486484144393913065499),(399,963856088674541596),(400,76171513983568989845381297),(401,123709823770769),(402,4722848400468722704410),(403,1925166),(405,7708172398800220013494626989596701),(406,4722803380417380991008),(407,12765561280206010277917),(408,53330676473904),(409,24181431311156690110767146),(411,9039773892012980691111),(427,123155772473377),(428,4612231017210392854588),(429,1121502422705299632),(430,139102919475357),(432,9150454358654328357008),(436,576493741612089370),(437,4722848401019082522671),(438,4722659250934311682080),(440,1094503364862263434),(441,576517380843634735),(443,16644571265),(444,869295895434608808),(445,12765628834750780792858),(446,34760011924706101771681818),(447,4612095886679368613917),(448,31133049948876931300982831),(450,1504258906229702735),(451,576493741612023834),(452,4722884429816101527578),(453,4722911475605067776056),(454,38690238350584107506073629),(456,9335169522660434993335),(475,3837386676580475396143),(479,235851150450758),(480,1499182),(483,109411771653779054783848495),(484,106115221545117),(485,869295894830579856),(486,4427691501835755520040),(499,76473487328188397346496713),(500,264946674421302481895047954479),(502,8929282592500579123370),(503,58034195302167282558107710),(504,12987624790974366711840),(508,105563585749051),(524,35063091988392191936053318),(526,111829881547431942942285874),(527,25569525822),(530,21542993982),(531,190770636775498),(538,75264155684703897294135465),(540,896375582583990803756034416682),(548,9335169527061300125869),(549,75264635376620353927921863),(550,1139516821147680944),(551,9335174031210079510712),(552,12483764403),(555,1139544860908789941),(556,113643491624268673533354039),(557,584378731273512068515273982090),(560,2332742055024220923773504356761679),(564,166581850751046),(569,4722830387719816208426),(575,15033958529),(577,73446966471072129072193565),(578,139103322177693),(579,103916332499115),(581,119861129666643),(585,213856219643910),(586,111830250545370408382062647),(587,222652312666118),(588,1896053928580153351),(589,224853617901608),(590,3449143),(592,2810167),(593,3547451),(594,102262299353139),(595,213308745809960),(596,3514649),(600,3514653),(601,3547417),(602,3187043),(603,136355885244595),(604,1139539363686260893),(605,1139547611231617208),(606,139103322177681),(609,1925222),(611,3547439),(612,11806479192865622130736),(613,3383607),(615,1364624775712268326),(618,3547447),(619,123709823811729),(620,14765523073),(625,94905289007684416478355482),(631,3547457),(632,4612122917624927993888),(633,26297235985448724523532298),(635,224306009833544),(636,1139544861915447469),(637,9298253511568553222300),(640,3481935),(641,3514703),(643,601709891971112877298493800648),(645,869295894897729693),(647,3514711),(650,3416411),(653,3514715),(657,8929264569304701395113),(659,3514721),(664,4206317070397085155368),(665,1466506),(666,3449191),(672,15033958433),(673,3416427),(676,12765709902292852490266),(677,3947873480190300905498),(678,3449203),(680,121510599155912),(682,1094495670428688586),(683,9003105606939157643476),(684,792320313167227029267520159773),(685,38689574245281106435366974),(690,8486331036855090684078),(695,1053958323832209555),(700,869293695404581009),(710,136904298946768),(716,27717009467),(725,136903694753961),(727,1121502422168215697),(730,76473708734137883092770989),(732,9150620988537844391975),(735,12617998483),(757,106115154485405),(763,1139544861848338609),(786,1139516820879171752),(788,1094495120471548102),(789,14832836817),(790,128105185681580),(792,16644833369),(800,3481959),(802,119311240405195),(803,1094478076094898346),(804,119857237205085),(809,133603213598858),(810,837771247731761298),(814,3416379),(815,1121502422369714342),(816,9298028310144627409052),(817,3099395317540793450536),(820,139103322177743),(821,1013431426891784399),(822,139103322218696),(823,139102986444973),(824,1139531664957276328),(826,16980386011),(827,3481903),(828,1914063929714532390),(829,1695890),(831,9335065931624279081170),(832,3449175),(833,9335169527061367193780),(834,1950092726733496358),(836,12885418031),(837,139101174358189),(838,139103053766856),(839,3416445),(840,213310893555784),(841,869297544769192109),(842,139101174456498),(843,12550815883),(844,2892079),(847,2213875031463086571546),(848,1139547611231699122),(849,626472621950201671078523887816),(850,2842967),(853,1139547611231748312),(855,8486484121853924925523),(856,1134992872366907451),(858,16644833409),(859,9334921796642577694864),(860,12886327359),(861,1695790),(862,96718788228417968880746513),(863,1053962723422486666),(864,8486484158686758821927),(865,1670869550373462066),(866,136904298856652),(867,1761418),(868,247725470450532390),(869,1053945129088696458),(871,1859759),(872,1918659564040838266886),(873,3416435),(874,11142315339769518088230),(876,12987052816778052313120),(877,13208332681418425950255),(878,139104060407925),(879,1139544861915750605),(881,3481963),(883,1499311),(885,113259362132049),(886,129207314825423),(887,79169199677487),(888,95667175825457),(890,15101264077),(891,1013430877136036052),(892,133605361377482),(895,7084252354570109820987),(896,73753441168080973772538068),(897,14698561741),(898,123709622509772),(899,136904298930380),(901,1090000867967975594),(904,123709890977992),(905,13872528070710125060152),(906,767614105155678211924207984678),(907,136903694680169),(911,123709286916303),(912,12953518129),(915,12953493680),(916,106115020210320),(917,136354543091917),(918,17833685210871661313736710),(919,136355885326525),(920,134156727500975),(922,1116998823077920948),(923,76171477090079192823267484),(924,76473192157763020095291564),(925,1139547611231781084),(929,1139513522344231051),(931,106115422855338),(932,12953518253),(933,15101296841),(934,76473487328187847724949713),(935,1433678),(939,139103993290957),(943,136905573990569),(944,1094498968359362743),(945,123709622509688),(946,123709823754385),(952,27506161805062804009533446),(954,139104932864207),(955,1058470720626450610),(956,27506272503543844001349638),(958,139100771688618),(959,9335147004664445837516),(961,106115221495953),(962,126455716888743),(963,139101174431901),(969,2170475350252355925755882562535503),(971,12953452601),(972,1121523865061089449),(974,9187573047126564462797),(975,1396217597028425783),(977,1121529913046130869),(979,128106058154153),(984,1139544312227045589),(987,15101239504),(988,106115422896285),(989,1139544861982859464),(991,1121530462130938039),(992,1139544861848600785),(993,120956816359563),(994,1499274),(995,106114483200145),(998,4206317070394803175430),(999,123708816728209),(1003,139103322112205),(1004,1396179110363332663),(1005,188022998622290),(1007,136902151184556),(1008,11585037196439035723823),(1009,27506272508047443628711954),(1012,85771571175457),(1015,12953542813),(1016,11437260581316103290899),(1017,15906685155),(1020,129207382007947),(1021,139101174456490),(1024,8929066404873313271954),(1025,1089973926376063122),(1027,124524082079557739037982752),(1030,129205569806509),(1031,1089990971021205705),(1032,73148646149317541103812746),(1034,136905572950073),(1036,9298280542513307295960),(1037,103916265373864),(1038,1135030815786868892),(1040,76171514204260216671445193),(1041,9664208929),(1042,1135041812513849533),(1044,1950092726733496362),(1047,9335174031210750632136),(1050,106115422945453),(1052,123709555286215),(1053,9335174031210347692209),(1055,1139516820879220912),(1059,136902151209143),(1060,851282596369686674),(1062,109420847483397314911485994),(1063,76473708765685620539818156),(1065,1117016417411711188),(1066,1121520016971997386),(1068,139104932864208),(1069,106115154387089),(1070,139103322202320),(1071,1139547609419415733),(1072,1139547610023698649),(1073,1139544311153000629),(1074,1139544312226742453),(1076,1121520016837714127),(1077,1121523315305357481),(1078,134703127953589),(1080,76171514204262965718819000),(1081,76171514204269013099806900),(1082,1121523863249158325),(1083,108211921663782136115421254),(1086,129205167079563),(1087,123709890822301),(1088,869292046472683668),(1089,1117027412326662344),(1090,133603280773267),(1092,106115557032093),(1093,139102986313901),(1095,869298644482097320),(1096,14362787979),(1097,8117486213077782364298),(1099,1761455),(1100,1094498968963571890),(1101,73450582456316567458594962),(1102,8929093429220057890962),(1105,111829918476942290041921591),(1106,1878064824006098994),(1107,134706416558269),(1108,1139547611231699154),(1109,139102919409821),(1110,15705333967),(1112,139101174423733),(1113,1013431426690441373),(1114,1121520017039106255),(1117,1196177),(1118,1121530463204679852),(1119,12617998475),(1120,136902151110825),(1124,846779546699473066),(1125,1540283),(1126,1139547611231781052),(1127,99517682008208),(1128,106115422945461),(1129,128657558978707),(1131,106115422920874),(1132,1135028616763613340),(1134,123709286916241),(1135,128108541452455),(1136,1121530463070388391),(1140,13355929156955920621615),(1141,113648325319814054893584440),(1142,1121524415823773900),(1143,1116994968142667834),(1144,114912656949423),(1146,136354475982937),(1147,963883576465236046),(1149,106115154436265),(1150,117112015798416),(1151,1139516820946280621),(1152,1044958273215070297),(1153,12617998511),(1154,1135030265493815389),(1155,869293696008683665),(1156,106114953126033),(1157,15101288605),(1158,1013430877001801935),(1159,123709488234700),(1160,68009899714159784504950952),(1162,1540294300586934359),(1164,76169927396920719559073873),(1166,9187577550725185020087),(1167,108202698242195238399959087),(1168,136902151168176),(1169,101167352111270),(1172,13355924648408021327914),(1173,106115422937269),(1175,1013431426757615773),(1176,842273747646120104),(1177,869297544769167533),(1180,1540297600732454999),(1181,136903225057464),(1187,136904298914000),(1189,14698561675),(1192,1139547611231748280),(1197,1094495120404390089),(1198,105562780344367),(1199,8634112112688173015079),(1202,113261912113215),(1204,124806113878154),(1205,139101174341777),(1207,1013428677441200273),(1208,1121529912375124149),(1209,136902151151773),(1210,103916332564659),(1213,1139547611231649980),(1215,14314948153214964662301),(1216,1139516821281865896),(1217,136902151209141),(1218,146093549247474162481982685190),(1219,2176963526717933445159),(1220,1396182409099534374),(1221,1121520017106133149),(1223,136904298856605),(1224,139101174472872),(1225,9187577554022981533865),(1226,950361788171845811),(1227,1121531012490952889),(1228,1089998668676251814),(1232,1139547610627350707),(1233,136904298438801),(1234,139104932864145),(1236,108202661326189092844003375),(1237,76473745605120677899600041),(1238,9187577550176570228920),(1239,76473745663672971553325268),(1242,138548934615101),(1244,8043708243427744768027),(1245,1139544861915488429),(1248,977396028641804428),(1249,9003105606937009922230),(1250,1121529913448792245),(1252,98967926169768),(1254,1139544861848379573),(1255,16912490593),(1256,128655343083563),(1257,106115422855313),(1258,12885696545),(1259,126449676312647),(1260,1523775),(1262,1135024762163830873),(1264,136902151053457),(1267,10469777441),(1268,8929075414271926919334),(1269,14564311239),(1270,14362091609),(1271,1067450430144184464),(1274,1094475326778867880)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2531652,get4 s2531652 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2531652 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16dc06986470b8d 0x66408581b70376 0x14ec27784c70402 0x10241d685a90de2) (w 0xf3c1cd83a50c26 0x1aac0bc89af078a 0x19b41bb84810976 0x15fc048835f06a2)) (q (w 0x165c2eb807d097a 0x1dc23f84d906ce 0x2940db84f88377 0x5e40c686f10402) (w 0x14ec233840909de 0x1e4c1d684310c32 0x180419f84810832 0x12f42bf809106a2))) (q (q (w 0xf141b3859700fa 0x1364336837707a6 0x2462eb847f00ee 0x14e4100c50f0431) (w 0xfcc00f827a8833 0x11fc26c835106c6 0x11740a7427b80ee 0xffc13d80f901c2)) (q (w 0xec4053815b014a 0x2441ce86190832 0xe9c309861f00fa 0x19b41bb83d3078a) (w 0x24623f807709b2 0x2442d483b70b6d 0xf1423086190812 0xd44300833f0bae)))) (q (q (q (w 0x187c03b847f09b2 0x64c11940918c26 0xa6403e84bd06ee 0x11fc26c866d0126) (w 0x662070c2a300ee 0x1bc407085b708d2 0x12f424084090b52 0x187c245809108d6)) (q (w 0x11fc2eb81bb06a2 0x136403e83770be6 0xe7418640e180ee 0x10c4070861904a2) (w 0x1f4309809108c6 0x17cc300833f06ee 0xd440dd861f0916 0x24603b847f09b2))) (q (q (w 0x39428c85010525 0x244202861904a2 0xcfc0dd861f0916 0x1dc26c83510c02) (w 0x334009409188fe 0x184c1e7846b0496 0xa640488221044a 0xddc03e84bd0126)) (q (w 0x11fc03b84d90cda 0x203c42c40138be6 0x19b41a88013002a 0x1dc1bb847f09b2) (w 0x90423140138546 0x4e009823080ef 0x34203ec261100d 0x10941024091856e))))) (q (q (q (q (w 0x3361a484828127 0xc0a070c8470721 0x23f402540f9914a 0x6661a2809a82b7) (w 0x21d2020c0411381 0x6544e2415d82ba 0x8c637183088377 0x8ce26384d50e29)) (q (w 0xbb204ec0bd0139 0xd140f140bd8306 0x7dc04385ac8483 0x9ee4e8810e8497) (w 0x84c10880c71391 0x12241a581e28547 0x8941df8306861b 0x2161408084868b))) (q (q (w 0x145c1a5c68103ad 0x180418a80b70be6 0xcfc3368711033e 0x2bc1d9437785ea) (w 0x184c2d483a10723 0x1a442028409096a 0x9b415a87790c32 0x145414980d106f6)) (q (w 0x143428485010c82 0x24a2136c1d706fa 0x12d4249839f01b6 0xe7c06d81608527) (w 0x1a4413983db07be 0x245415a82b90526 0x16a43718681045a 0x103428c85170c32)))) (q (q (q (w 0xa2c30980b7080a 0x18041368227044a 0xc6c2f9819f06a2 0xbd419f82350626) (w 0xae41498690846b 0x1a041168915056a 0x145c30c85a90dc6 0x2dc202840d0a32)) (q (w 0x8dc112828b0c26 0x14bc43b4237844e 0x94c3bc84970472 0x67a136c2b904a2) (w 0x9ce1ca8367131e 0xd44388831b033d 0xc540a4819e8517 0x74c267827a8527))) (q (q (w 0x16dc39a80ad0306 0x16a4309800500c2 0x102c20380350e52 0xe9e3108031081e) (w 0x12041d382350bc5 0xe5433688590026 0x232a11ac299072e 0x1d42e383b183a6)) (q (w 0x9cc2cb8013046a 0xe541cb828b0c02 0x101c1b842358532 0x119444888a70072) (w 0x44c06589090642 0x73c05287df1182 0x67c00988cb039a 0x2bc0068498876f)))))) (q (q (q (q (q (w 0x138c08f84db0456 0x15fc2d486130c32 0xc4207840b080e 0x9b41cd8390815f) (w 0x34c30985a907e6 0x69c06884050812 0x128c32085150c32 0x1444286850904a2)) (q (w 0x8dc1be81d706ee 0x1d40e280af0bc6 0xbd419f83b70b8e 0xa4c2f986010b2e) (w 0x9ac46c85510c46 0xa2c3db83750506 0xe5c11a839504e6 0x4a057c60b0532))) (q (q (w 0xc4c35140d18e92 0x1840718004823f 0x5d4491817101c7 0x1c5c1d640e381c6) (w 0x3c41a2853505ea 0xf82115c225073a 0x39c40042318462 0x60c2c0423590fa)) (q (w 0x211c1908214846f 0x12843ec426d8322 0x364084427383ae 0x10c00d802a8507) (w 0xc2b786be8517 0x7760ee81b08527 0x1672189c0e70365 0x8b2190c60f011e)))) (q (q (q (w 0x3c434082c703be 0x9d613a83ec83bf 0x182a1bbc0350355 0x20d4052437d93da) (w 0x10421c8c1710276 0x10d413681d31206 0x19c0a183a90722 0x178c344822a8723)) (q (w 0x4c07186190b52 0x5c41bb83910c26 0xdb20b8c1430c3e 0x16a441186f10d12) (w 0x6dc115c0130bae 0x103405280df0366 0xb41d48171047e 0x6ac03383770722))) (q (q (w 0x17cc0a1813b02ea 0xb4115414380ce 0x9b20b8c313036e 0x39c20481710ff6) (w 0x81a073c1ab0286 0x182a0a1c5d7136a 0x71c0a741718dd6 0x1c7c4c741758182)) (q (w 0x4a609482148357 0x2592115c2fd03ad 0x168211fc40f02ca 0x5940fd823f010e) (w 0x18433d423f83ee 0x8fc2d2859f06ef 0xe7633d85bc8723 0x9b642381d304d9))))) (q (q (q (q (w 0x11c0fb8061073a 0xe4412586890902 0x8fc02e424b847e 0x1c1c235405d8496) (w 0x92c373805c847f 0x102c3c2821480bb 0x292125c0470322 0x216c10a839181f6)) (q (w 0x211c4fa89e8873b 0x64410a812d0256 0xeb602383a98cbe 0x182a1dbc43b0bed) (w 0xcfc45a43bf80ae 0x18721e2c41f08da 0xefc1e285cb06d6 0x101c23289510862))) (q (q (w 0x16ac0db89e90196 0xeb442382150796 0x644125865f0262 0x292125c5a9008e) (w 0xeb642d896b1162 0xf1610a80c10795 0xe42141c0a70505 0x211c10a885b02b2)) (q (w 0x2144c743918322 0x1c1c02f81ed10fe 0x5144a883190636 0x27a407d80cb0b56) (w 0x64442383cb078a 0x16a402b824b0bc2 0x233c023805d0e9e 0x5163a780471242)))) (q (q (q (w 0x6440a283c50cbd 0x8220a2c74f008e 0xcfc1a785df1372 0xc543b285e50bba) (w 0x1efc48e83b90f46 0x2942f5816302ba 0x216c1c880fb0aca 0x51442382150752)) (q (w 0x15c12585bd0bc2 0x11c0c8874f0b52 0xe74423414580ba 0x102c2b241ed9162) (w 0x4a60c88129042a 0x178a0f6c19103d9 0xeb40cf41298252 0x794095835a8413))) (q (q (w 0x8241c881288497 0x2c41e24129828a 0x25421c8c18f0252 0x2841c8814f0f4e) (w 0x6ac2f14391831e 0xb042d586610632 0x63c05081450722 0x101c380814e8357)) (q (w 0x21740a484710816 0x844334871f072a 0xe443d8814e8723 0x19c39583c50802) (w 0x1ad40cf840f080e 0x27c0c781ab0bc6 0x6ae09481450142 0x1742f183a7033d))))))) (q (q (q (q (q (q (w 0x103c1e5405d828a 0x6ec46f865e828b 0x178a09ec13d12e2 0x6ac02e8191028a) (w 0xb4c108405d8252 0x16d407041298316 0x1adc0e9818f014a 0x844023819f0412)) (q (w 0x174023819f03a6 0x39c32f40e18e9e 0x17413680e0828b 0x50407b85be80bb) (w 0x3844b4876081c3 0xafc001814100a2 0x506046807c81c3 0x5da0c5c2fb0135))) (q (q (w 0xb7437b40e781ce 0x82400941ab8726 0xafe10e877e8413 0xe52169c7df0025) (w 0x12240cc42dd86ce 0xe460fb85588333 0xea2091c48f0245 0x86c0ec439d84da)) (q (w 0xe9e0fb83e883b3 0xe321d4c19f11d5 0xc11a438d8912 0x50e0098142846b) (w 0x81a1d6c01307dd 0x1e62103c1fd0026 0x2cc20583c313d6 0xb4c0cf43b987a2)))) (q (q (q (w 0x7ee0fd84728787 0x47a0b9c18d02e5 0xe3c3a6411f862a 0xf4e35a8046831b) (w 0xf4c0238351033d 0xfa60cf804687b7 0x11d41e284b702ed 0x9fc33f818f11f6)) (q (w 0x82415688fd014a 0x19bc1c988b10e96 0x11c02e828910ba 0x5de1ed83d307d2) (w 0x2da1e2c1e110c5 0x6c04140b7884e 0x3fc34183e88107 0x73c15182130c8e))) (q (q (w 0x74c1f443db9256 0xf6c052818f0422 0x145419743db9256 0xfa618182b7067e) (w 0x84c10880c70ce1 0x22c41e981e706ce 0x13fa1f6c047033e 0xe14180834b8696)) (q (w 0x188403385f3044a 0xe9c30c84050c26 0x23ec10a85a9022e 0xf4c1c180af031e) (w 0x171c0bb860100ba 0x3a0c7c3db008e 0xc041c285050966 0x8242bf86210be6))))) (q (q (q (q (w 0x94c12786130b2e 0x11ec19f8015016e 0xe9c30c84050892 0x5e42d489ef022e) (w 0x794068868b0426 0x165c03a818f014a 0x2bc45883ed0b8e 0x11c1048601033e)) (q (w 0xf4c1c1817707b6 0x5d2023c05d0512 0x2de05080470322 0x6441e889510a45) (w 0x2de05b8175808e 0x64410a88b1014a 0x113c1714177808e 0x20bc00a89ac831f))) (q (q (w 0x10440c783e30e76 0x10ec25d8951048e 0x64402e8289029e 0x23820c7c175008e) (w 0x4a40b1815d077a 0x211c06881770cc2 0x11c0c8807b04da 0x2942f585968413)) (q (w 0x64410a80d10182 0x2332123c209008e 0x92c0a7820f13de 0x28c04f81e511fe) (w 0x83e02381450322 0x514107818f0149 0x83c0bb418f808e 0x11c12381450582)))) (q (q (q (w 0x284206817282ef 0x8941a5420f808e 0x17cc309824b870a 0xc5421083b9015e) (w 0x32c2d5846505ea 0x8541c1865f00ba 0x8242cb85eb029e 0x644123814502ee)) (q (w 0x3440524145808e 0x165c2f58145029f 0x51602381910412 0x4a40b180b506f1) (w 0x64410a80fb014a 0xd1205ac047108e 0x1f0c3e2412983ee 0x17c18d866110fe))) (q (q (w 0x197c18c80a1009e 0x16ac0c882150182 0x2d6023826d016a 0x2e20b1c921008d) (w 0x2dc0b980a511fe 0x2e602381911076 0x11c05a816304da 0x5de136804682e7)) (q (w 0x11c0c881ed0795 0x7b605a8177016e 0x7b447f820f0149 0x11c0c88177016e) (w 0x5d40524177816a 0xd6c41f844d03ca 0x64405a817302ee 0x2dc31240b5808e)))))) (q (q (q (q (q (w 0xa0c30440b782c6 0x7dc4588405031e 0x2dc2d480570b86 0x45c05a81450172) (w 0x27243fd40b782c6 0x2dc07380c11256 0x2de023819102c6 0x51405a83bf0b51)) (q (w 0x11c299865e8173 0x142c49986608183 0x11c0c8813d014a 0x103406080b1016e) (w 0xcdc47040b18172 0x2e420680b1018a 0x11c0c880b70182 0x17b448081288163))) (q (q (w 0x15c06585c30c0e 0x85401985a90796 0x514023819100ba 0x15e03380b1016a) (w 0xcb44ee830d063d 0x2c6088878480bb 0x854058839d00ad 0x11e023819104da)) (q (w 0x11e023840d0171 0x15e1968919058d 0x112a058c2fd00c9 0x40c39d40b5887a) (w 0x72c2e540b792f6 0x7a205cc6b10b0e 0x25c19640c18886 0x40e4eb85e2818b)))) (q (q (q (w 0x7ba088c2db0229 0xce208ac43f0f46 0x10f410f41298586 0x178c1c08612827b) (w 0x58e378836c828b 0x1f3c487870512dd 0x5d64cb847c82e7 0x23b20bbc24507a9)) (q (w 0x222c0c7c36306be 0x6440bb83968323 0x233430f4177813e 0x72e07d80ff0323) (w 0x161409b86c31145 0x16da0f4c1f70b1e 0xcbc28b854d1146 0x10c40f48601056e))) (q (q (w 0xd9c19f817908c6 0x11c0bb888b06a2 0x27c09581250796 0x1fa403e41e98396) (w 0xd9c08b8589097a 0x5e400981f71116 0xfa20f6c17708d6 0x5042e741ef83ee)) (q (w 0x11ac0bc81ed03de 0x45c0fb81e90026 0x222c1a881cb02ee 0x171c07a877c8283) (w 0x19b20a0c5f30282 0x23340a082cf1072 0xd441af80fb01fe 0x94414740ff9116))))) (q (q (q (q (w 0x4b4008828a8283 0x72e21d875e82ef 0x1cd20f4c0d9070d 0x7be02381ed83ce) (w 0x184a0fbc1cb0149 0x187c3008619083a 0x1d0c3e242098be6 0x57c22b420f813e)) (q (w 0x2454352832e848b 0x1be400a4247856e 0x6560ca88d084a7 0x206a136c0d703f5) (w 0x72e4bd84bb0396 0x42427281670991 0x6f406c826106d6 0x59e4e184668213))) (q (q (w 0xe52141c2fb0659 0x2dc0e5428b90fe 0xda44c38386816f 0x31615080c48397) (w 0x10aa167c50f0459 0x1c0a171c8490e5e 0x2d4179430d8586 0x21a05ac311043e)) (q (w 0x38e35c89d901c6 0x2762006c00d007d 0xfe0718047010e 0x38e01f84890481) (w 0xa8a120c0cb10e5 0x7e4174431f9306 0x42c08689870396 0x5b2197c2f1098e)))) (q (q (q (w 0x8540db81790396 0x135419781170426 0xa7c27b432f85e2 0xc14163832d0682) (w 0x4fe1838527027e 0x1f608e818500f9 0x61611282fb03ad 0x2fc11d84550799)) (q (w 0x8ee18081d6817f 0x66a14fc2130025 0x63c3554305808e 0x256c388418f816e) (w 0xab21a5c015066f 0x9f613e82cd07ce 0x7dc0b389bb0749 0x25c4023818f0876))) (q (q (w 0xe2419480f882cf 0xb36219813706b2 0x7561a1829b03a9 0x68a14dc0250c3d) (w 0x41e09b8169020e 0x6ba194c8990c3d 0x11c1b0435b863e 0x196246806486c3)) (q (w 0xda602388910071 0x34c00987fb13a1 0xde418a819e86f3 0xe7646b80128703) (w 0xe9e209882508c9 0x120411686850a21 0x5bc33c84d08773 0xee4159842f0262)))))))) (q (q (q (q (q (q (q (w 0xe9411e83a70c3e 0x11c2db85f30902 0xda400943a78026 0x102c1d343b9820a) (w 0x67c16d82f50772 0x85408b83790702 0x32c09680130422 0x4c10a80d1014a)) (q (w 0x242420583b8874f 0x12ba1dec0130702 0x165c007816d0996 0x12042db857f047a) (w 0x9ac1b28013008e 0x5e417a861901b6 0x87c0098909074e 0xde40cf831b05b6))) (q (q (w 0x73c1e1400f877a 0x4c1d3800f0426 0x4c0cf819506f2 0x22d42f1400f86f2) (w 0x5160a285b681b7 0x11c2f980af0512 0x1d1c052426b8026 0xb6e1ce819f032e)) (q (w 0xe9e06983790026 0x36c1dec2890771 0xe7400980a5025a 0x3440698381001e) (w 0x67c00983a7042a 0xb6c438400f86f2 0x16da068c19f0026 0xe0600982db808e)))) (q (q (q (w 0x34606980d10725 0x16ac05281cf1195 0x344009819f12e2 0x3642e38379001e) (w 0x1fec160400f8c32 0x34c009800f13a2 0x130424e816a801f 0x120410881790216)) (q (w 0x3c1c081170262 0x11c39a40d18026 0x346068829e86f3 0x24ec43f8085043d) (w 0x237409c4085931e 0xe541b18176873b 0x25d21d3c01311ba 0x4c02383bf83a6))) (q (q (w 0x2940e78450879b 0x56400988c1042a 0xefc06883d1833e 0xefe0688013008e) (w 0x8fa1e6c3cd01a1 0x19840268085043a 0x56400980471092 0x16ac18a8068809b)) (q (w 0x67c0098047028e 0x214027814c810b 0x67c05280cb009a 0xefc10580fb079a) (w 0x3440ac8013008e 0x2161a88338809b 0x32e1d289930149 0x52c029843b1152))))) (q (q (q (q (w 0xb040e981e51092 0x56400980470d6a 0x43a026c0d1009a 0x34624084dd0cee) (w 0x187a0a3c047054d 0x70c368414b885e 0x54c3c3859700e2 0x5ac05480ab02f2)) (q (w 0x16dc260849d02de 0x68c0d48013008e 0x120408584bf0cba 0x6a420d8049001e) (w 0xedc30f85c7026e 0x10c402386b50b6e 0x12fc369865d0bee 0x3c24081170216))) (q (q (w 0x4c026829f0362 0x54e1db861e8093 0x56606383050025 0x117c1cb80ff1221) (w 0x31c0af8159088a 0xa7c2fb80490422 0x842024c1050026 0xda20acc0130786)) (q (w 0xb8440c871f0696 0x117c22e83970726 0x4ac160819f020a 0x4c02481590422) (w 0x5b44c2816a82bf 0x9f20d4c481044e 0xc541cb83930c52 0xa4411081a90be6)))) (q (q (q (w 0xa242e380af0c02 0xb041c0819f04a2 0xa3a0d4c619139e 0x9540d441c3815e) (w 0x8fe30c89cf0386 0x2b430f81690b8d 0x102c1d286130852 0x5e40af823f0bc6)) (q (w 0x3d409581af0422 0x1274281815901da 0x45c08584c1098a 0xe04026800f0902) (w 0x12614f80490026 0x29443583150779 0x67c00981cf039a 0x4d43e640ed8582))) (q (q (w 0x2ac07685c7026e 0x9541c080ad0c26 0x29442a886a81db 0x68c2e381cf039a) (w 0x934128860101da 0x3c00983df07ba 0x1864160819f036e 0x178c1c080ad0c26)) (q (w 0xee2076c5430cba 0x734052886b062a 0x102c0cf8013039e 0xb041c080ad0c26) (w 0x12d400c884c826b 0x68c253872d026e 0x4d42e381c1034e 0x3c31180ed07ee)))))) (q (q (q (q (q (w 0x2a430c8049036e 0x2b4309840b0156 0x3b62a1865d0702 0x95400987970351) (w 0xf0c10a41358c32 0x2bc1478135039e 0x13f408581170236 0x15fc07684bf099a)) (q (w 0x12400780130902 0x184c20585e3139e 0x292076c381015a 0x73c0e683c30f06) (w 0x94430041358026 0xf3c0e1871102b3 0x1314154815d0a06 0x3ec096810b014a))) (q (q (w 0x1240078481022e 0x178c30c89cf033e 0x3ee16080130816 0x171a0acc1590c31) (w 0x141426a84a3020e 0x187c0ac828f0666 0xd3417082d70856 0xaa409c839d0532)) (q (w 0x23040bc83c30202 0x3b409a80fb042a 0x2b4309840b0bc6 0x13400780130902) (w 0xe040cf8049036e 0x105c0a540ed8582 0x90207dc2b30736 0xe941e58729085e)))) (q (q (q (w 0x5642f1840b0062 0x8b415980fb07c2 0xe0402681050d92 0x1a0425f85430c32) (w 0x130418a85f305ea 0x8540078481021e 0xc6c1ca87110026 0x67c16080ed072e)) (q (w 0x12741c0816d02f2 0x3c240810f0982 0xcd40ac410181da 0x8b42f182b3051e) (w 0xc64434862b0c8a 0xa64160819f05ea 0x1bd409e8870820f 0x4d600984670726))) (q (q (w 0x4d418a81070be5 0x12040b681791276 0x4041608381033e 0x131424e86810a06) (w 0x1204076810f0982 0x76c4a840ed801e 0x1c8408541018d42 0x4dc0d184dd0cee)) (q (w 0x2940cb81010c3e 0x11c24085b70b8e 0x74c0db804d001e 0x12407681e103ca) (w 0x1204143404d8026 0x4060078013008e 0x1ad403a86750c01 0x1ce41868998820f))))) (q (q (q (q (w 0xe4c1108601041a 0xcfc14881410e96 0x40420580550bc6 0x1ad41c1857f015e) (w 0x137c25885010176 0x45c10a80c3019e 0x43c05586190a96 0x41c0d384dd0cee)) (q (w 0x165c0f081e5014a 0x3b40e985c703ce 0x120402481b70026 0x1560268381001e) (w 0xcd41c982d5074d 0x934128860106a2 0x184c20585e30386 0x140408780ad00aa))) (q (q (w 0x41c0d384dd0cee 0x171c05285970706 0x13435a83810c32 0x74c0f381e503c2) (w 0x120402481b701da 0x4a007c00f0026 0x260410940499212 0x13616080131182)) (q (w 0x4bc0ba886101fd 0x32a02ac0c713de 0x2be30f86a10876 0x4a061c4431399) (w 0x1d430040cb9322 0x84c32e81b7034a 0x5ac0958597099a 0xab40bc83c310fe)))) (q (q (q (w 0x1bd41cb88710486 0x4dc00984810726 0xda2067c61f0702 0x4c03a85970f8e) (w 0x3fe17283b881db 0x143c4d480fb0431 0x134426981310c82 0x2b4112816d0d3e)) (q (w 0x84c0db84050c26 0xf0c07680ff0256 0x414009848102f2 0x101c2f182e50702) (w 0xf52076c00f0c02 0x25c408a831b0746 0x3fe00980a10376 0x85408b840504d5))) (q (q (w 0x101c2f180ed0203 0xe0c007801305ca 0x5541a5882081db 0xe4c1cb840703b2) (w 0x40208ac315080a 0x3c00981cf0786 0x134405686788203 0x4c4202816b0c26)) (q (w 0xc7c08b8179035e 0x178c08082130422 0x17cc07685c7080e 0x4c2408381022a) (w 0x7da076c383001e 0x26ec23a8859071e 0x9421d80ff07c6 0x9d2012c013008e))))))) (q (q (q (q (q (q (w 0x41438383b101d2 0x2164009800f004a 0x16ac052402581da 0x3b44d28729004a) (w 0x84a012c013020a 0x940f2874900aa 0x4c07689a5020a 0x23f43228854804b)) (q (w 0x21744d287750726 0xa64125405586a2 0xe4c1ca80db05ea 0x1b1438f836881b7) (w 0xd3c1a6831b051a 0x4542f980db0e22 0x9420280550c26 0x9600781050026))) (q (q (w 0x78414f4055833e 0xacc16740db8026 0x55c0b6842d09a6 0x17cc240821102f2) (w 0x219420287f30026 0x171c123861f0886 0x243c17a85f30762 0x18044888597051a)) (q (w 0xd441af83670cda 0x3c051833f06c6 0x414467838103c2 0x3b6009805501b6) (w 0x1d2c23c87051105 0x9407683930eca 0x36c08288cf03c2 0x130a06dc01300aa)))) (q (q (q (w 0x3c06d8381015a 0x36c0cd814e81b7 0x36e0128013008e 0x7aa076c405001d) (w 0x4c10a810702f2 0x7bc00940ff8702 0x5b40c186208203 0xe040568481093a)) (q (w 0x85408b810c822b 0x4be009848102f2 0xecc229800700d9 0x1cb425a83a1075e) (w 0x19042548621094e 0x4bc0b684d109a6 0xf5c24081150982 0x4cc05680bb001e))) (q (q (w 0x35406b8381026e 0x134432089a8800f 0x10b40b685e30736 0xb540bc83230be6) (w 0x8541af82bd0882 0x120409683a7097a 0x15406d809f0026 0xe040768613015a)) (q (w 0x1c06881a680db 0x187c036857f0116 0x2b434f8131026e 0x6dc1c080ed0c26) (w 0x1cd40e985c7020e 0x4042cb8013008e 0x15401280db0142 0x1c051804c800f))))) (q (q (q (q (w 0x941698214804b 0x5439d40258026 0x217c316846a80ab 0xff4169831100db) (w 0x1c160800f07fe 0xb4c03682c08143 0x1d409b869e80db 0x79c0e985970b8e)) (q (w 0x16dc05682c1036e 0x8440098047000e 0x2202068c01305a6 0x9dc001836f00be) (w 0x11ec222870b04ce 0x28c0f289bb01ea 0x28402a861f01a2 0x101c2028613004a))) (q (q (w 0x180400782c10026 0xc444d54025800e 0x78416980a50eae 0x1c160801303ca) (w 0x156012800f080a 0x3d438582650071 0x1a34024831700da 0x11dc23d88cd088e)) (q (w 0x101c02a829f0142 0x1c1608105004a 0x5c40a24025801e 0x1c08b812b00ab) (w 0x4c02380250be6 0x79400784070426 0x101400382c10026 0x101c02a405f801e)))) (q (q (q (w 0x8540f081170092 0x11c2f9800f0422 0xb4c00982c1004a 0x3c202800700be) (w 0x17da003c0070d6a 0x49c052840910da 0x1c2d4829f024a 0x1c193400f8026)) (q (w 0x16a409380ca804b 0x126009800f000e 0x1560098991001d 0x4c02a80491181) (w 0x4c024821480bf 0x1d2c177820c80db 0x1954398872f0726 0x16a420781d3008e))) (q (q (w 0x144009800f000e 0x79403682bf074e 0x154012800f03ce 0x10ba02ac01300be) (w 0xe9400781d308a2 0x4c00385a9081a 0x4c02a8215004a 0x3fc2cb40258092)) (q (w 0x17c00781e7036e 0x9430f80490026 0x9402686b5004b 0x124009800f03c2) (w 0x4c00781d30b8e 0x16a2012c19f001f 0x9ca024c0070226 0x187c11280cf05ea)))))) (q (q (q (q (q (w 0x1b3c217861311a6 0x18c2f9840d0812 0x178c1e8838100a2 0x171c0128179081e) (w 0xcc002829f039e 0x16a416082150786 0x1240078013000e 0x494093888e800f)) (q (w 0x4e0ab81b0801f 0x4940078211014a 0x4c108400f824e 0x82c1ad4013839a) (w 0x11c06380130336 0x12600382e8804b 0x21c02381790b6e 0x960128131008e))) (q (q (w 0x8440e7890706d1 0x3e012800f0026 0xc1a009c00705e1 0x1f8c1474025800e) (w 0x84c08b810a809b 0x17e161861e80ab 0x187a036c43f0c3d 0x10ac30f40878886)) (q (w 0x31e329861e8143 0x532065c0070405 0x1c04d40cf8826 0x34621d861e8137) (w 0x187a06dc2c90c3d 0x1c23740ed8846 0x3fe003846c81eb 0x187a080c0070409)))) (q (q (q (w 0x1c16341078df2 0x4b639d861e822b 0x187a097c00705d5 0x1e7430f4135857e) (w 0x5160038260827b 0x3c20a6c00705d9 0x1c18140f1800e 0x5560038308829f)) (q (w 0xcaa0abc0070ab5 0x9e430f4159800e 0x57e209880e82bb 0x16620bac5570c3d) (w 0x226c30f4197800e 0x67e003832c8337 0x187a0d1c4131139 0x1a8430f41a9910a))) (q (q (w 0x70e00381e2835f 0x1c4a0e9c413109d 0x1c01e41d9800e 0x76e003836a807b) (w 0x187a0f1c00706d9 0x1c35e41e792f6 0x7de003837283d7 0xfc2101c007070d)) (q (w 0x1c1c44205800e 0x83620983a88417 0x187a10cc5070c3d 0x1c1c5422189f6) (w 0x90600382ae847f 0x7d207ec41301f9 0x104c0c641f5800e 0x5600a861e831b))))) (q (q (q (q (w 0x187a0fdc00703f5 0x96c30f42438aaa 0x187c00380cc848f 0x92e1b8861e819b) (w 0x820e3c1c70c3d 0x104c40840218826 0x956454861e84a3 0x187a12dc6ab0c3d)) (q (w 0x1c1c8426192e2 0x99e003834484cb 0x8c20ddc1bb0c3d 0x104c11a4231800e) (w 0x62e003818a846b 0x2c20efc00703bd 0x38430f40b1800e 0x176003805c81c3))) (q (q (w 0x15a135c4131005 0x1c07c4057800e 0x826209820881f3 0x187a064c0070191) (w 0x94c30f41298252 0x9ce1e2861e84a7 0x58a060c0c10c3d 0x1c0494163800e)) (q (w 0x9d600383248127 0x9b205ec0070179 0x1c03e426d800e 0x7a600381e880fb) (w 0x187a0e5c0070395 0x2d430f427785c6 0x4fe003813e816b 0xcba05bc0b70c3d)))) (q (q (q (w 0xb6430f4279800e 0x4260038108850f 0xa0a062c0070189 0xcdc30f4283800e) (w 0x63e0c7861e8513 0x187a13ec41304f9 0x1c166416782ce 0x1e00381d4853f)) (q (w 0x171a061c0c30c3d 0x5f404941d587f2 0x71401e81a6854f 0x12201ec0750692) (w 0x51427241a7826e 0x16dc0be81a6838b 0x4dc13a41a78bae 0x284218814c84eb))) (q (q (w 0x23e047838c855f 0xaf610f82810095 0xb7c44880411125 0xe5415e821d061e) (w 0x3c2020c3530e96 0x22ea10ec9150d02 0xaac0bb42bf80c6 0x282155c711069a)) (q (w 0x1041c942c18262 0x24341c9404186a6 0xd94152890e8587 0xe4a152c2c310fe) (w 0x263c43482c39166 0xb261cf8230858f 0xb362cd80750c05 0x163a169c4070029))))))))) (q (q (q (q (q (q (q (q (w 0xca216ac57b0116 0xb020cdc19b009e 0x60c16542c18862 0xb2e10e86050c06) (w 0x1f6a16bc2fd0af9 0x5fc08042d9856e 0x80610080248203 0x176a065c1c50195)) (q (w 0x2420e2c0b90dfe 0xd4c19c40918692 0x71405c85ba85bf 0x7162d583ca8173) (w 0x16da170c8290025 0x25fa165c03f0596 0x1bc0ed8493037e 0x2ac13a813700e2))) (q (q (w 0x134148406f8152 0x1c60de8100809b 0x12410e84311029 0x13c431140f981f2) (w 0x54424d41bf86fa 0x124049807d0232 0x2640be8331027e 0x4fe3b2870480fb)) (q (w 0x7aa0a8c08d04c9 0xd1c3004095812a 0x1c42e34115822a 0x188c2eb85b70c42) (w 0x8f4131816c80e3 0x7f4078849d0b6e 0x7f60c6839283d7 0x17402b82a105ad)))) (q (q (q (w 0xbec0324057807e 0x19601f802480bb 0x67a132c03f0025 0xb44049419f807e) (w 0x27542db803f02fa 0x42a13ac5d70c16 0xa4601f85a90de2 0xfc2eb81d50125)) (q (w 0x44c14b80388543 0x6f42eb82131212 0x1b431180ff036e 0xcf4001843101a2) (w 0x1b606d8339067e 0x1a3c03685330141 0x171c06d8003029e 0xfc0a2406d807e))) (q (q (w 0xc0406d82ae8227 0x60c01f86210be6 0xa5e0318621009e 0xa5a157c08d0b2d) (w 0x1b603085b700da 0x1b406387770295 0xa5e00180db067a 0x52c1d2840d0d95)) (q (w 0x36c03680c7052e 0xfc024406d8006 0x7c402a85d681b7 0x55433b835d0c46) (w 0x1bb430c81db036e 0x15601f85a900a2 0x1542cb806f0da9 0x19dc03085b7026e))))) (q (q (q (q (w 0x1b42d489d102aa 0x171c02886ed0c32 0x1b2a02ac40f007e 0x103c02a8003009e) (w 0x10a02ac0510dda 0xa3c0858299022e 0x175a008c011007e 0x178c008829106d2)) (q (w 0x460da80d3020a 0x188c305837d011d 0x10e01f8355069a 0x42037c03f054d) (w 0x19dc01285030086 0x18c01f859702aa 0x7340e880a50056 0x1f142db806f0bae))) (q (q (w 0x6d4381824d01ee 0x6dc001833d0672 0xaaa008c0550b7e 0xce4305857f0e06) (w 0x2942cb89e70116 0xae0e681cf03a2 0x23430582df0b2d 0x4401585d713aa)) (q (w 0x9a42d440118b7e 0x4602a80030022 0xae305837d0189 0x4602780510021) (w 0x1240d381790791 0x171c03085b7026e 0x10e01f806d0022 0x15e2f180570c15)))) (q (q (q (w 0x3401140c58be6 0x3414c858c801b 0x49405281e1018a 0x84410a8117024e) (w 0x5e40c0817b0c42 0x15fc02481a7025e 0x1540228063005e 0x16dc09b81970956)) (q (w 0x1b400885c700c2 0x3601f80430b2e 0x34045802f0afd 0x1afa006c0430b2e) (w 0x1440b7823d080a 0x3c424e80550006 0x171c03085b7026e 0x342d4806d0022))) (q (q (w 0xbdc05f400d807e 0x247c133816d049e 0x178c309823d05ce 0x55432080250a06) (w 0xfc2db80f1093a 0x94281804c8023 0x279c04d4023807e 0x5f404a40438c92)) (q (w 0x1560be81508093 0xc42bf80490d75 0x95c25a82c88093 0x46c30c84a70e5a) (w 0x2ac054810b080a 0x4cc4c3823d015a 0x16dc3ec816b02da 0xfc00984d5098e)))))) (q (q (q (q (q (w 0x182c04b81be812b 0x60c3c38621058e 0xdc2d4809502f2 0x1242eb80310afe) (w 0x34300814509ca 0xfc03085b700c6 0xdc13c85a8812b 0x175c04a859700ea)) (q (w 0x16dc0a284e50092 0xfc006860100c2 0x80c07983fa806f 0x1e41e385470a92) (w 0x18644e882170ee2 0xad4111822709e6 0x1f6c1158007080a 0x674305837d0022))) (q (q (w 0x143c0a285210bc6 0x55437180250a36 0x1e01f81650be6 0x764008c4310141) (w 0x268c31081831272 0x14402785a9000e 0x154c01b8045005e 0x1804012850f028a)) (q (w 0xfc03185f3001a 0xae01f802a800f 0x1a4406e84b50871 0x8c30c829d09e6) (w 0x88c08182b5080a 0x24540eb822d04ce 0x1b8c012850f0bc6 0x12601f860102aa)))) (q (q (q (w 0x18840118299131d 0xac024830105f2 0x18c2f980070afe 0x178c0068601008a) (w 0x1842db4007806e 0x8a003c0070057 0xbd417c83970532 0x16a4017857f0092)) (q (w 0x139402a85d704f2 0x11403185f3028a 0x165c03a80370bc6 0x16dc0068601000e) (w 0x452011c03f00c2 0x18c01f860b06fa 0x165c011860b13ce 0x13c2003c00d000e))) (q (q (w 0x7743dc862313aa 0x19241204023807e 0xdf410e80c70046 0xc30580630be6) (w 0x1c2e3800d0c02 0x1bc0154023807e 0x1c2e381b1036e 0x6dc00880fe8057)) (q (w 0x1a5431180510352 0x43a008c0070b8e 0x96400083d90012 0x601f826f09ee) (w 0x3d40db831f0365 0x23c402685a90002 0x3941cb86f50532 0xbfc03986210402))))) (q (q (q (q (w 0x24e415b82f505f2 0x146c00889150122 0x157426385030a1e 0xd240a28013004a) (w 0x207403186230be6 0x11401585d70d2a 0x1c2e3800d0c02 0x14cc01f85970046)) (q (w 0x230410640018006 0x15740bc80a50022 0x51410a87270aa6 0x274c311800f0692) (w 0x15fc1d8804f0062 0x23404580630bae 0x171c00686010002 0x601f8597000e))) (q (q (w 0xa644c5804d0bc5 0xbe431083970726 0x11410e893905ea 0x140c03185f30c02) (w 0x8c00080250a1e 0x8f2004c03f001a 0xbc2d4824b080a 0x5f4037816d1046)) (q (w 0x6a43dc81b70bae 0x16dc00984d50012 0x171c0008061009e 0x601f8003000e) (w 0x432003c7d7121d 0xfc0854009807e 0x4601f810e801f 0x5b2009c03f040d)))) (q (q (q (w 0xfc0b74023807e 0xae01f8294804b 0x4ba01bc03f09e1 0xfc0a64045807e) (w 0x13601f80f08093 0x55a02ac03f029d 0xfc0e14073807e 0x24601f8358811b)) (q (w 0x78a04ac03f0311 0xfc11f409b807e 0x22601f8088817f 0x9ea062c03f0759) (w 0xfc09140c7807e 0x39601f826681bb 0x8ca078c03f0461 0xfc0ef40f3807e))) (q (q (w 0x3de01f814281eb 0x58a064c03f0191 0xfc04940ff807e 0x2f601f80bc8127) (w 0x9e2085c03f0fe1 0xfc084410d807e 0x43e01f829e8213 0xb8208ac03f0505)) (q (w 0xfc080411b807e 0x23e01f808e8203 0x1b52091c03f0401 0xfc0654125807e) (w 0x49e01f89888197 0x1f207cc03f01f1 0xfc038407d807e 0xfe01f81ea80e3))))))) (q (q (q (q (q (q (w 0x4be13284d50045 0x4ce2db85a9047a 0xeec34980ed05e5 0x21ac2358467014a) (w 0x5f431085d704c2 0x16dc06d81790306 0x60c3b140ed808e 0x188c04780db0c16)) (q (w 0x165c07683b105ea 0x4c402385b70fde 0x5e439080f281db 0x16dc099823d04ca) (w 0x1a5a079c5a9008e 0x3b6000800501da 0x3b6076889701e5 0x252a021c6310085))) (q (q (w 0x36006800500be 0x175c0be840f0265 0x102c07085b701da 0x12416080da81e7) (w 0x50e17a82ef0267 0x9d418a862104c6 0x182a0a2c5b701da 0x180407685d700fa)) (q (w 0x225c2d485b7001a 0x541c980f30bc6 0x19c0a280f3001a 0x166023805880fb) (w 0x1cda076c0470345 0x27c0bb40f3808e 0x20e0018082813f 0xb3a090c121001d)))) (q (q (q (w 0x2f406d8065082a 0x40c11d41458306 0x53625285b68297 0x1e1c0a7c24503dd) (w 0x82c0fc80da82a3 0xafc2bf4155826e 0x25e305809702af 0x52625e8149027d)) (q (w 0x58e2b9808b0b0d 0xc542c082370265 0x5541c982f505de 0x41c12982d500ea) (w 0xd404b80470b6e 0x1ec0b1808b003e 0xc540e24075857e 0x36c0bc8237020f))) (q (q (w 0x22c0b18075026e 0x41402385b700f6 0x50a03ac097057e 0xc5415e859b0306) (w 0xe4c3a58395061e 0xd400f807504a6 0x7e02385b7012e 0x5e40c181070b35)) (q (w 0x4140b1813701b6 0x12a03dc0470b6e 0x184a083c30f125e 0x21fa0a1c0c7015a) (w 0xe5c1a9816382be 0x7c03d81070726 0x6c04b82bf00ea 0x15fc0458596803f))))) (q (q (q (q (w 0x35c3964075857e 0x128c0d2820301aa 0xaf4145407b84ca 0x7e00f86c681ab) (w 0x35e2c1808b0b39 0x5ae2cd808b0b01 0xe400e88c90105 0x1d40e882a50422)) (q (w 0x7c15f8105012e 0x7c44b85a8803f 0xbd436e80bc803f 0x4fe09f839282db) (w 0x11c0f6818d04e5 0x121c151416f862a 0x15d4045858882ef 0x2440b5408b8fd2))) (q (q (w 0xa2446e827d01ae 0xe5c19f834d0cd6 0x97c00240d78726 0x21403180d70e0a) (w 0x10405c80670082 0x10600f808500ce 0x1d41a9874b01a9 0x10604b80410576)) (q (w 0xb0c1c981630029 0x1d600f808b0e0a 0x41a042c01f0115 0x18c1cc8005004e) (w 0x9e042890f06ca 0x6c0ad836500e9 0x21401386c7006a 0x6e15f80970082)))) (q (q (q (w 0x6b2013c0010009 0x16dc06580db036e 0x16dc0be801b00ce 0x257400e85d700ce) (w 0x225c2d4801f005a 0xff4096401b8d8e 0x2d410d8246803f 0x222404140418622)) (q (w 0x5c00c80f080eb 0x96c1e7868c802f 0x6f40374019816e 0x9409880fa80df) (w 0x84a042c0ad1352 0x822045c1e502a6 0x25e02a86d3029a 0x188205ac1610741))) (q (q (w 0x27405f40b98316 0x32e0d08024813b 0xd440d587c110b9 0x23743a5822e81ab) (w 0x22206bc36702e6 0x614309408985ea 0x7c18880b681f7 0x3440ae8076803f)) (q (w 0x1bc311407780be 0xe4c1468710816f 0x17c09e8040820f 0x4c60cc86008083) (w 0x41c154831b0e21 0xe543a582ac820f 0x2b406581fa827b 0xd9c06081ec8197)))))) (q (q (q (q (q (w 0xcfc04640c1808e 0x6dc3cf8210811b 0x920a6c1370fc2 0x50c2d44025826e) (w 0x101c13284c7081e 0x95402980588287 0x102c0a14053835e 0x99426381248287)) (q (w 0x54e0a182da824b 0x94204823d0b51 0x11c13284d50b8e 0x576056802482b7) (w 0xb43fc81710119 0x5dc05180e8811b 0x1704360802481d3 0x58613284d5008e))) (q (q (w 0x9a0adc40502b5 0x58e2d480338066 0x128c26a85c7029a 0x56e0ad861904ca) (w 0x13540b5c14d0615 0x178a0bbc2650946 0x143c07d417b82a6 0x1b400240fb80ca)) (q (w 0x544021406d811a 0x54c0368043802a 0x5c20c0c0650a4e 0x180431180e3057e) (w 0x17cc0368181030b 0x5ec0ad815301f6 0xde207dc60b0c42 0x90c0508277010e)))) (q (q (q (w 0x17c03183eb00b2 0x2302043c0470336 0x1fcc0c88991038e 0x23dc07a40a180a6) (w 0x23604686c70be6 0x162c13085ab0af1 0x38c06682f502e2 0x17a404685df0262)) (q (w 0x23603285270b7a 0x1b60a9815b00d9 0x135411280850245 0x216026853504ca) (w 0x1b40c285f30c26 0x10242d48153011a 0x182c0ad80fb0142 0xcfc102406d880a))) (q (q (w 0x3d202fc05f0672 0x149c02f85f311ea 0x22c057405f80ca 0x54c469805900be) (w 0x1660ad806d0186 0x10e03285270085 0x2e419f81510c91 0x19429380430be6)) (q (w 0xed404588bc8087 0x14e02980d10142 0x14c0a980590085 0x10e305815b00da) (w 0x34469804700d1 0x36036815b02a6 0x188c3008631006d 0x16ac03a86c6806f))))) (q (q (q (q (w 0xafc0b8819f05ea 0xf42cb405992e6 0x146c2e386010c46 0x157413284a300ca) (w 0x16bc0b8403d8226 0x25cc02c85f30162 0x18640328527007a 0x1b40a9800d006e)) (q (w 0x11c2db860b0086 0x6bc4ca8254801b 0xf616c8604806f 0x10e1a8811f0725) (w 0x1663c38367029d 0x13540c187d90b8d 0xb340aa405f84ca 0x16402f80430b92))) (q (q (w 0x11d41f2833a8087 0x8b202cc3510356 0xadc056802511de 0x1354032850f02c2) (w 0xc040a2405f84ca 0x16a402c805f0c2a 0x10e02185f30812 0x179c166822900f5)) (q (w 0x19405e85c70a06 0x16405e861480b3 0x6dc21880a50176 0x1c1414c83610dbe) (w 0x19bc13985a905ea 0xe4c1ca813f02de 0x21c16984070812 0x40c36d40598086)))) (q (q (q (w 0x1724166810c80bf 0x143c20485a90296 0x304036c5f300ca 0x10c02c84070cea) (w 0x9202cc00d0087 0x128c26a814d12be 0x103c2d485c704ca 0x1c238817480eb)) (q (w 0x30c1438379072a 0xe9406a8075026a 0x3540af866c80eb 0x7f4003407b800e) (w 0x22e1bd8610810f 0x35404b807b010d 0x66c429407b808e 0x4d402383a506a2))) (q (q (w 0x180c0a0861a810f 0xa6413f816d0bce 0x541c983950e0a 0x1ec04380650a06) (w 0x131c063408d80ea 0x8ec30d40a184ca 0x8ec0c38602815f 0x22a057c225015e)) (q (w 0xcfc05785fd063a 0x178c2e3821f0e96 0x21c04685f30e56 0x1d403d81350972) (w 0x194281850f0a36 0x59a02cc00d00b2 0xc540a4839304fa 0x10241b44075928e)))))))) (q (q (q (q (q (q (w 0x26943ba807500f7 0x3540238096810f 0x21c3ba807500a6 0x166006805900eb) (w 0x4a410c83530441 0x9402285b8810f 0x10242d485c7026e 0x22e13284d5008e)) (q (w 0x143c2f9814b0c41 0x101c045808700ca 0x2d401d800a810f 0x9b44d4838503ee) (w 0x42c2f181030afe 0x140c13284d5015a 0x2e026853500ca 0xee0068059010d))) (q (q (w 0x9401181830b91 0x17140878616804b 0x6dc01280ad0b72 0x1b1c0b0802d06c2) (w 0x135402384090b52 0x125430b402584ca 0x22e2e286150d5e 0x10242d4815d0b8d)) (q (w 0x942f9808b011b 0x1342a6826509aa 0xa0402580f2804b 0xe54394813d061e) (w 0x54204813f0726 0x100c22d404b804a 0x26a43e388910736 0xf5c023800b00da)))) (q (q (q (w 0x1cac02685350b8e 0x432005c5f30bc6 0x16c256849300f2 0x2ac111877106fe) (w 0xad421b898700d6 0x60c093823b0572 0x92411680bd008a 0x2c30a85fd0c2e)) (q (w 0x16a407485c70bc6 0x9402585f30812 0x994254850f09aa 0xec006840700ca) (w 0x2b4050400b80b2 0x184c019c0330b52 0x232005c00b0077 0x8a022c26509aa))) (q (q (w 0x16a433080ad02f2 0x135448584090e52 0x12e309810704ca 0xc544a3827d0725) (w 0x294095813880b7 0x23741ba81bb050a 0x278440e811107aa 0xe4a035c9a30552)) (q (w 0x178a036c315002a 0x16a403685f3010a 0x12c20380450812 0x268c02d8368808b) (w 0x146c20481590b26 0x157413284a300ca 0x17f42e284070226 0x11602286170096))))) (q (q (q (q (w 0x114036806b00f5 0xcc022c4070096 0x16400580338c26 0x41401c400b801a) (w 0x12e08280ea8073 0x16a2017c02f0b51 0x4142b740598d9e 0x1e608286ca80d7)) (q (w 0xa4a010c1050041 0x41407f407b820a 0x23608283688117 0x43204bc01b0be5) (w 0x2be13284d50196 0x1a205ac2b701f1 0x402380b98036 0x10e021800d801a))) (q (q (w 0x21e02180870019 0x8b40c182b30265 0xc9c05786150492 0x143c04380250b8e) (w 0x2c04b801b00ca 0x112005c4050086 0x2c202800d00ea 0xc2c012c03b0017)) (q (w 0x1cac04f80a48077 0x10e0a4896b11ba 0xb32022c6750019 0x11d40e58431017a) (w 0xe4c09e82f504fe 0x2840468015000e 0x12e41bc81b70086 0x56c18580c3026a)))) (q (q (q (w 0x2c0a185c7008a 0x1862003c025001a 0x45c00740438016 0xc2c02180d9028e) (w 0x1c13284c71216 0x1162e3800d004a 0xf1c49483f70a61 0x178c31181c10c02)) (q (w 0x1542a182650946 0x10c09280a901b2 0x171c0ad80450076 0x1c01283ab0286) (w 0x5ac05a85fe800f 0x135425185c7026e 0x35402d82650be6 0x50c4d2807500a6))) (q (q (w 0x2e003800d0016 0x16c012c08d0615 0xc2c020808c8077 0x2c01981430076) (w 0xee0068007020e 0x92020c02d004d 0x10c020817700da 0x2c01985c70076)) (q (w 0x16dc003800d0286 0x2e2eb8007808e 0x361938165007e 0x9600580990c15) (w 0x99426a80ad0045 0xd9c044403382fe 0x1394038403b890a 0x1dc00a40438226)))))) (q (q (q (q (q (w 0x5f40b44015803e 0x59400585c7047a 0x173200fc26509aa 0x11600385d3010a) (w 0x542f9805f0c25 0x101c00f829b0736 0xc9c026853502ca 0x5f406d400d801a)) (q (w 0x562e381370016 0x34311806f0015 0x7fc0fb400d8b8e 0x101c02280ad025e) (w 0x184c0068097064e 0x6e404e400d880a 0x7cc04988f50232 0x8e405f401f82fe))) (q (q (w 0x7c30588f5022a 0xda00fc17f0be6 0x340b281af1342 0x11602c8037802a) (w 0x15fc36c80dd0cc5 0x18042f183430682 0x66c35d80c9057e 0x182c29083a5002a)) (q (w 0x6e40f980ef02ca 0x44c27286210202 0x1c2eb85c7001a 0x11641388048809b) (w 0x17cc47a818b00ba 0x40407781b9009a 0x182c310826303e6 0x171c0b286130bae)))) (q (q (q (w 0x44c2a9852109ca 0xfc2eb4049800e 0x9400381650092 0x7d40ab801e807f) (w 0x175c31082630616 0xeac00385c702ca 0x7e0038541007e 0x22b401b403f808a)) (q (w 0x312024c00d003e 0x64455833f05ea 0xfd4300824d025a 0x178c474892901e2) (w 0x150c30c860b13a2 0x171c003804900aa 0xdc1d2839b002a 0x188c006803f003e))) (q (q (w 0x6600585c700de 0x8a00fc0b70b8d 0x9400c40238156 0x188401d82a08033) (w 0x594005800704c6 0xee02280258032 0xee01d801f0015 0x59400380250085)) (q (w 0x23a404585d4804b 0x79c26b83f5036e 0x63c18d866d0f76 0xdc068839b074a) (w 0x542e38007026a 0x9402a85430032 0x2c00f800d0076 0x7c0178822803f))))) (q (q (q (w 0x9fc23d40258016 0xbe1b382dd027a 0x237442c80d7055d 0x5400681351046) (w 0xde005801f0032 0xe7c00b80230e59 0x46408e81c9096a 0x7040f8803303d2)) (q (w 0x274431081bd0212 0x1c13186230c32 0x13542e3801502ca 0x3401b82650946) (w 0xaba00ac00b004a 0x186408486ef1346 0x2c01b80150c46 0x171c00c801f004a))) (q (q (w 0xddc006c5b7001a 0x184c1be80e4802b 0x19c2f980150bc6 0x661858017801a) (w 0x48200fc0670019 0x5c42bf80b10d32 0x1420289d1005a 0x6400b801f0be6)) (w 0x5400385d70002 0x178c16 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,147),(3,1581242),(4,166029477404710),(5,1523776),(6,1523894),(7,166029477404714),(8,166029410254886),(9,1441187618913386528),(10,1695930),(11,15033909280),(13,1761313),(16,70730241085224981237751855),(19,138),(20,869294244422115472),(21,562985690770702365),(23,9335065924475506892944),(28,113259362467887),(30,103372455717916840257396823),(32,145),(35,1581239),(37,1053936882281431087),(43,623989487541864368625439924256),(50,428),(53,1053958323831988271),(57,481935743771099215),(60,1053945129088401455),(61,8634062628076712517679),(62,14429937778),(63,842273747780321437),(64,869297544366473373),(65,103366173892747),(69,648554084496171040),(71,68725987016733),(72,563016481593065532),(74,1441218407722131516),(77,35738154827808),(92,12215009313),(100,136345952157728),(103,819754100241612915),(112,12550856818),(115,1121499123901980838),(118,869297543829405811),(123,11807051219843796041760),(126,120410885677171),(141,3221610538),(152,12987489681336278122528),(164,139103322169489),(177,46),(185,123709487816849),(202,136902151200949),(233,76473708729631534216478835),(234,105565599793213),(250,292764765259038737),(263,139100771770541),(282,1058448728984215667),(286,126456051392551),(296,70730241085243671257890931),(302,1499281),(306,432),(309,842273197286113395),(337,106115490021547),(344,128658297176111),(354,562985691509030944),(357,76171477202666979987226711),(393,129205234262155),(400,1135030261869674529),(427,123155772473377),(446,15034138713),(472,16980123835),(480,1499182),(611,3547439),(631,3547457),(647,3514711),(659,3514721),(665,1466506),(672,15033958433),(829,1695890),(929,1139513522344231051),(1015,12953542813),(1030,129205569806509),(1041,9664208929),(1096,14362787979),(1117,1196177),(1119,12617998475),(1125,1540283),(1146,136354475982937),(1154,1135030265493815389),(1176,842273747646120104),(1198,105562780344367),(1257,106115422855313),(1264,136902151053457)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2531652 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (w 0x3200cc3c10019 0xbc311400d84ba 0x6dc2e381d5058a 0x344ae800b0116) (w 0x6400a8017000e 0x175c02088228017 0x1e0058007001b 0x734003400b8276)) (q (w 0x5e0e88006802b 0x1a00cc1b3000d 0x37c003401f8362 0x9603580068047) (w 0x1a017c80d000d 0x232c003403381da 0xee4988006806f 0x1a01fc081000d))) (q (q (w 0x274c003404380fe 0x1263f78006808b 0x1a026c079000d 0x1ec00340538e86) (w 0x16611a800680ab 0x1a02dc313000d 0x39c003405d81c2 0x19e135800680bf)) (q (w 0x1a035c20f000d 0x654003406d8762 0x1c645f800680df 0x17a003c07d000d) (w 0x74a03ac1930166 0x2e035801f0016 0x58a010c0230041 0x34c08d406b8072)))) (q (q (q (w 0x1aa03bc95d00ce 0x1040b180770006 0x9e02c80268083 0x1ae0db808b0bad) (w 0x19c06780a30095 0xdf4098404b809a 0x17cc293850f007a 0x7c011803a807b)) (q (w 0x175c00981b70032 0x994277802d12ba 0x17c05380088027 0x4c016819312ba) (w 0x99400084c7000a 0x433d81630082 0x6dc04a40098a82 0x14132807109de))) (q (q (w 0x24000860b0c42 0x7400240098bae 0x6602c80048027 0x7e2f988f50595) (w 0xe001804f0099 0x3f4128402380d2 0x74033403b80aa 0x11c0318018803b)) (q (w 0x2784064860a8083 0x14400a8905014a 0x12402b8049006e 0x10400485f300da) (w 0x240238019005e 0x2400980328083 0x84002401380c6 0x182a010c1630066))))) (q (q (q (q (w 0x84032806d007a 0x8600480410026 0x1cc02480251209 0x18642f085fb056e) (w 0x154004806d0be6 0x8402a803d02c6 0x104009806d00ca 0x42009c00902c6)) (q (w 0x131c03380d3047a 0x24023816304ca 0x4600080130816 0x244306808f0b35) (w 0x2944f088f50642 0x1440db8015120a 0x6402480370072 0x11c0b18059005e))) (q (q (w 0x44004801b00da 0x278402280a48027 0x224400f803900de 0x5600d806d008e) (w 0x5200cc01d0095 0x6c0b180130076 0xfa009c0110012 0xd5c00b80290546)) (q (w 0xc429980470172 0x440048013006a 0x6dc04d85d68013 0x58c4ae800500b6) (w 0x46013806104ba 0x240b1814900ed 0x99427780f68027 0x4c45d816312ba)))) (q (q (q (w 0x7d40b9857e8027 0x4c2db85d702fa 0x2603481630012 0x44004800302c5) (w 0x58c03a82b08007 0x24035800a8013 0x26016816300a6 0x3c04180d30085)) (q (w 0x188c0db802b0b2e 0xb44ae85d70116 0x140048265098e 0x1840b180110006) (w 0xe000867b0006 0x62002c047004d 0x14023816300c6 0x11c0b180050046))) (q (w 0x140068002800b 0x400380688007 0x1805d0006 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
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
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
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
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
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
  intro h55 h56 h59 h61 h76 h77 h79 h80 h95 h97 h111 h120 h123 h125 h128
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u75 := (R (R (R (R u79 (R Z773 u77 77) 79) u80 80) u95 95) u111 111)
  have u71 := (R (R (R (R u79 (R Z774 u77 77) 79) u80 80) u95 95) u111 111)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u12 := (R (R (R Z3936 u56 56) u76 76) u120 120)
  have u17 := (R (R Z4009 u56 56) u120 120)
  have u81 := (R (R Z4010 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u50 := (R (R Z4145 u56 56) u120 120)
  have u114 := (R (R Z4146 u56 56) u120 120)
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have u7 := (R u71 Z300 71)
  have u11 := (R u75 Z512 75)
  have good : Claims4 f s2531652 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1627,(R (R Z2802 u114 114) u120 120),(R (R Z4129 u56 56) u120 120)⟩,⟨Z695,(R u98 Z1944 98),(R u63 Z3236 63),Z695⟩,⟨(R u82 Z1119 82),(R u12 Z2233 12),Z3684,(R u82 Z1119 82)⟩,⟨(R u12 Z1402 12),(R u63 Z2399 63),Z3916,(R u12 Z1402 12)⟩⟩,⟨⟨(R u65 Z239 65),Z1746,Z2947,(R (R Z4163 u56 56) u120 120)⟩,⟨(R u82 Z907 82),Z2020,Z3337,(R u82 Z907 82)⟩,⟨Z1190,(R Z2273 u76 76),Z3758,Z1190⟩,⟨Z1464,(R (R (R Z2513 u17 17) u33 33) u50 50),Z4018,Z1464⟩⟩,⟨⟨(R u71 Z383 71),(R u98 Z1828 98),Z2997,(R u71 Z383 71)⟩,⟨(R u82 Z997 82),Z2097,Z3539,(R u82 Z997 82)⟩,⟨Z1273,Z2330,Z3801,Z1273⟩,⟨Z1507,(R u119 Z2633 119),Z4055,Z1507⟩⟩,⟨⟨(R u79 (R u75 Z550 75) 79),Z1892,Z3117,(R u79 (R u75 Z550 75) 79)⟩,⟨Z1058,(R u98 Z2160 98),Z3596,Z1058⟩,⟨(R u82 Z1331 82),Z2368,Z3875,(R u82 Z1331 82)⟩,⟨Z1539,(R (R Z2726 u55 55) u61 61),Z4105,Z1539⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1631,(R u127 (R u119 Z2847 119) 127),Z4136⟩,⟨(R (R Z721 u77 77) u80 80),Z1958,(R u63 Z3267 63),(R (R Z721 u77 77) u80 80)⟩,⟨(R Z1151 u55 55),Z2240,Z3718,(R Z1151 u55 55)⟩,⟨(R u12 Z1413 12),Z2458,Z3946,(R u12 Z1413 12)⟩⟩,⟨⟨(R Z296 u66 66),Z1765,(R (R Z2960 u123 123) u125 125),(R Z296 u66 66)⟩,⟨Z922,Z2052,Z3349,Z922⟩,⟨Z1216,Z2283,Z3763,Z1216⟩,⟨(R Z1473 u61 61),(R (R (R Z2539 u81 81) u97 97) u114 114),(R (R Z4030 u56 56) u120 120),(R Z1473 u61 61)⟩⟩,⟨⟨(R u1 Z424 1),(R u98 Z1840 98),(R Z3013 u114 114),(R u1 Z424 1)⟩,⟨(R u82 Z1008 82),Z2109,Z3553,(R u82 Z1008 82)⟩,⟨(R Z1282 u81 81),Z2339,Z3830,(R Z1282 u81 81)⟩,⟨Z1513,Z2656,Z4063,Z1513⟩⟩,⟨⟨(R (R u75 (R Z562 u67 67) 75) u76 76),(R Z1901 u97 97),(R Z3121 u123 123),(R (R u75 (R Z562 u67 67) 75) u76 76)⟩,⟨(R Z1070 u81 81),(R (R Z2193 u11 11) u59 59),Z3616,(R Z1070 u81 81)⟩,⟨(R Z1363 u59 59),Z2374,Z3883,(R Z1363 u59 59)⟩,⟨Z1545,Z2733,Z4113,Z1545⟩⟩⟩,⟨⟨⟨Z186,(R (R (R Z1655 u80 80) u95 95) u128 128),(R (R u119 Z2855 119) u120 120),Z4153⟩,⟨Z791,(R (R Z1983 u7 7) u55 55),(R u63 Z3274 63),Z791⟩,⟨(R u119 Z1162 119),Z2252,Z3724,(R u119 Z1162 119)⟩,⟨Z1427,(R (R Z2482 u111 111) u128 128),Z3952,Z1427⟩⟩,⟨⟨(R u79 (R u71 Z335 71) 79),(R (R Z1795 u67 67) u97 97),Z2965,(R u79 (R u71 Z335 71) 79)⟩,⟨Z948,(R Z2062 u120 120),Z3437,Z948⟩,⟨Z1235,(R Z2302 u61 61),Z3774,Z1235⟩,⟨(R (R (R Z1496 u77 77) u95 95) u125 125),(R (R Z2619 u55 55) u59 59),Z4038,(R (R (R Z1496 u77 77) u95 95) u125 125)⟩⟩,⟨⟨(R u75 (R u65 Z447 65) 75),Z1866,Z3071,(R u75 (R u65 Z447 65) 75)⟩,⟨(R u82 Z1012 82),(R u34 Z2131 34),Z3577,(R u82 Z1012 82)⟩,⟨(R u18 Z1293 18),Z2358,Z3848,(R u18 Z1293 18)⟩,⟨Z1529,Z2682,Z4070,Z1529⟩⟩,⟨⟨Z626,(R u34 Z1916 34),Z3222,Z626⟩,⟨(R u18 Z1089 18),(R u75 Z2205 75),Z3620,(R u18 Z1089 18)⟩,⟨(R u75 Z1370 75),Z2378,Z3896,(R u75 Z1370 75)⟩,⟨(R u63 Z1557 63),Z2745,Z4119,(R u63 Z1557 63)⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),(R u98 Z1735 98),(R (R Z2933 u59 59) u61 61),(R (R Z4158 u56 56) u120 120)⟩,⟨(R u12 Z796 12),Z2011,Z3327,(R u12 Z796 12)⟩,⟨Z1184,Z2261,Z3738,Z1184⟩,⟨(R Z1441 u76 76),(R (R Z2487 u80 80) u128 128),Z3958,(R Z1441 u76 76)⟩⟩,⟨⟨(R u71 (R Z349 u67 67) 71),(R u34 Z1811 34),(R Z2989 u50 50),(R u71 (R Z349 u67 67) 71)⟩,⟨(R (R Z966 u67 67) u81 81),Z2077,Z3489,(R (R Z966 u67 67) u81 81)⟩,⟨(R Z1259 u17 17),(R (R (R Z2325 u77 77) u111 111) u125 125),Z3791,(R Z1259 u17 17)⟩,⟨Z1501,Z2624,Z4048,Z1501⟩⟩,⟨⟨(R u12 Z472 12),(R Z1875 u33 33),(R Z3096 u59 59),(R u12 Z472 12)⟩,⟨Z1038,(R u98 Z2151 98),Z3591,Z1038⟩,⟨(R u82 Z1319 82),Z2363,Z3866,(R u82 Z1319 82)⟩,⟨Z1534,Z2710,Z4077,Z1534⟩⟩,⟨⟨Z638,(R u98 Z1937 98),(R (R Z3226 u125 125) u128 128),Z638⟩,⟨(R u82 Z1109 82),(R u12 Z2227 12),Z3661,(R u82 Z1109 82)⟩,⟨Z1394,(R u63 Z2388 63),Z3907,Z1394⟩,⟨(R u63 Z1568 63),(R (R Z2776 u50 50) u56 56),Z4123,(R u63 Z1568 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1628,(R (R Z2805 u114 114) u120 120),Z4131⟩,⟨(R (R Z718 u77 77) u80 80),(R u98 Z1948 98),(R u63 Z3246 63),(R (R Z718 u77 77) u80 80)⟩,⟨(R u82 Z1120 82),Z2235,Z3686,(R u82 Z1120 82)⟩,⟨(R u12 Z1404 12),Z2435,Z3917,(R u12 Z1404 12)⟩⟩,⟨⟨Z249,Z1751,Z2948,(R (R Z4164 u56 56) u120 120)⟩,⟨(R u82 Z910 82),Z2039,Z3339,(R u82 Z910 82)⟩,⟨Z1199,(R Z2274 u76 76),Z3759,Z1199⟩,⟨(R Z1469 u61 61),Z2525,Z4019,(R Z1469 u61 61)⟩⟩,⟨⟨(R Z405 u80 80),(R u98 Z1836 98),Z2998,(R Z405 u80 80)⟩,⟨(R u82 Z998 82),Z2102,Z3540,(R u82 Z998 82)⟩,⟨Z1274,Z2331,Z3803,Z1274⟩,⟨Z1508,(R Z2644 u123 123),Z4056,Z1508⟩⟩,⟨⟨(R u79 (R u75 Z551 75) 79),Z1893,(R (R Z3118 u123 123) u128 128),(R u79 (R u75 Z551 75) 79)⟩,⟨Z1063,(R u98 Z2161 98),Z3613,Z1063⟩,⟨(R u82 Z1332 82),Z2369,Z3880,(R u82 Z1332 82)⟩,⟨Z1540,(R u119 Z2727 119),(R (R Z4110 u56 56) u120 120),Z1540⟩⟩⟩,⟨⟨⟨(R (R Z113 u7 7) u11 11),Z1643,(R u127 (R u119 Z2849 119) 127),(R (R Z4137 u56 56) u120 120)⟩,⟨(R u12 Z788 12),Z1959,(R u63 Z3268 63),(R u12 Z788 12)⟩,⟨(R (R Z1153 u7 7) u55 55),(R u12 Z2241 12),Z3719,(R (R Z1153 u7 7) u55 55)⟩,⟨Z1421,Z2459,Z3949,Z1421⟩⟩,⟨⟨(R Z298 u66 66),Z1766,(R (R Z2961 u123 123) u125 125),(R Z298 u66 66)⟩,⟨Z934,Z2055,Z3392,Z934⟩,⟨Z1222,(R Z2297 u61 61),Z3764,Z1222⟩,⟨Z1478,Z2594,Z4032,Z1478⟩⟩,⟨⟨(R u75 (R u65 Z434 65) 75),Z1850,(R Z3015 u114 114),(R u75 (R u65 Z434 65) 75)⟩,⟨(R u82 Z1009 82),(R Z2112 u97 97),Z3572,(R u82 Z1009 82)⟩,⟨(R Z1283 u81 81),Z2345,Z3835,(R Z1283 u81 81)⟩,⟨Z1516,(R (R Z2670 u50 50) u56 56),Z4064,Z1516⟩⟩,⟨⟨(R u12 (R Z588 u11 11) 12),Z1905,(R (R Z3122 u123 123) u128 128),(R u12 (R Z588 u11 11) 12)⟩,⟨(R Z1072 u81 81),(R (R Z2195 u11 11) u59 59),Z3617,(R Z1072 u81 81)⟩,⟨(R (R Z1364 u11 11) u59 59),Z2375,Z3884,(R (R Z1364 u11 11) u59 59)⟩,⟨Z1546,(R u119 Z2738 119),Z4114,Z1546⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u76 76),(R (R (R Z1656 u80 80) u95 95) u128 128),Z2912,(R (R Z4154 u56 56) u120 120)⟩,⟨Z793,(R (R Z1984 u7 7) u55 55),Z3317,Z793⟩,⟨(R u119 (R u71 Z1165 71) 119),Z2254,Z3733,(R u119 (R u71 Z1165 71) 119)⟩,⟨Z1429,(R (R (R Z2484 u80 80) u111 111) u128 128),Z3955,Z1429⟩⟩,⟨⟨(R u79 (R u71 Z340 71) 79),(R (R Z1798 u67 67) u97 97),Z2966,(R u79 (R u71 Z340 71) 79)⟩,⟨Z952,Z2064,Z3439,Z952⟩,⟨Z1236,Z2307,Z3786,Z1236⟩,⟨(R (R (R Z1497 u77 77) u95 95) u125 125),(R (R Z2620 u55 55) u59 59),Z4040,(R (R (R Z1497 u77 77) u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z452 65),Z1867,Z3088,(R u65 Z452 65)⟩,⟨Z1023,(R u34 Z2134 34),Z3578,Z1023⟩,⟨(R u18 Z1299 18),Z2359,Z3858,(R u18 Z1299 18)⟩,⟨Z1530,Z2693,Z4073,Z1530⟩⟩,⟨⟨Z627,(R u34 Z1917 34),Z3223,Z627⟩,⟨(R u18 Z1094 18),(R (R Z2217 u111 111) u123 123),Z3632,(R u18 Z1094 18)⟩,⟨(R u75 Z1375 75),Z2379,Z3902,(R u75 Z1375 75)⟩,⟨(R u63 Z1560 63),(R Z2751 u125 125),(R (R Z4120 u56 56) u120 120),(R u63 Z1560 63)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R u98 Z1736 98),(R (R Z2935 u59 59) u61 61),Z4160⟩,⟨Z797,Z2013,Z3328,Z797⟩,⟨Z1185,Z2266,Z3739,Z1185⟩,⟨(R Z1444 u76 76),Z2488,Z3959,(R Z1444 u76 76)⟩⟩,⟨⟨Z372,(R u34 Z1813 34),Z2992,Z372⟩,⟨Z970,Z2091,Z3496,Z970⟩,⟨Z1262,(R (R (R Z2326 u77 77) u111 111) u125 125),Z3792,Z1262⟩,⟨Z1503,(R u119 Z2626 119),Z4050,Z1503⟩⟩,⟨⟨(R Z484 u2 2),Z1880,Z3111,(R Z484 u2 2)⟩,⟨Z1039,(R u98 Z2154 98),Z3593,Z1039⟩,⟨(R u82 Z1323 82),Z2364,Z3868,(R u82 Z1323 82)⟩,⟨Z1535,(R (R Z2721 u55 55) u61 61),Z4078,Z1535⟩⟩,⟨⟨Z671,(R u98 Z1938 98),(R (R Z3227 u125 125) u128 128),Z671⟩,⟨(R u82 Z1113 82),Z2229,Z3680,(R u82 Z1113 82)⟩,⟨(R u12 Z1397 12),(R u63 Z2390 63),Z3908,(R u12 Z1397 12)⟩,⟨(R u63 Z1571 63),(R (R Z2779 u50 50) u56 56),Z4124,(R u63 Z1571 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97),Z1629,(R u127 (R u119 Z2843 119) 127),Z4132⟩,⟨(R (R Z719 u77 77) u80 80),(R u98 Z1949 98),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),(R (R Z719 u77 77) u80 80)⟩,⟨Z1129,(R u12 Z2236 12),Z3688,Z1129⟩,⟨(R u12 Z1411 12),Z2446,Z3944,(R u12 Z1411 12)⟩⟩,⟨⟨Z261,Z1763,Z2958,Z4166⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2042,Z3341,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1210,(R Z2275 u76 76),Z3760,Z1210⟩,⟨(R Z1470 u61 61),(R (R (R Z2537 u81 81) u97 97) u114 114),Z4022,(R Z1470 u61 61)⟩⟩,⟨⟨Z406,(R u98 Z1837 98),Z3003,Z406⟩,⟨(R u82 Z1000 82),Z2103,Z3542,(R u82 Z1000 82)⟩,⟨Z1277,Z2332,Z3806,Z1277⟩,⟨Z1510,Z2647,Z4059,Z1510⟩⟩,⟨⟨(R u75 Z554 75),Z1898,(R (R Z3119 u123 123) u128 128),(R u75 Z554 75)⟩,⟨Z1064,Z2170,Z3614,Z1064⟩,⟨Z1341,Z2370,Z3881,Z1341⟩,⟨Z1541,(R u119 Z2729 119),Z4111,Z1541⟩⟩⟩,⟨⟨⟨(R u12 Z146 12),(R (R Z1653 u80 80) u95 95),(R u127 (R u119 Z2850 119) 127),Z4139⟩,⟨(R u12 Z789 12),(R Z1979 u55 55),(R u63 Z3270 63),(R u12 Z789 12)⟩,⟨(R (R Z1154 u7 7) u55 55),(R u12 Z2242 12),Z3721,(R (R Z1154 u7 7) u55 55)⟩,⟨Z1424,Z2460,Z3950,Z1424⟩⟩,⟨⟨(R u79 (R u71 Z328 71) 79),Z1780,(R Z2963 u125 125),(R u79 (R u71 Z328 71) 79)⟩,⟨Z935,(R Z2060 u120 120),Z3412,Z935⟩,⟨Z1225,(R Z2299 u61 61),Z3765,Z1225⟩,⟨(R (R Z1494 u77 77) u95 95),(R (R Z2615 u55 55) u59 59),Z4034,(R (R Z1494 u77 77) u95 95)⟩⟩,⟨⟨(R u65 Z440 65),Z1852,(R Z3016 u114 114),(R u65 Z440 65)⟩,⟨(R u82 Z1010 82),(R Z2114 u97 97),Z3574,(R u82 Z1010 82)⟩,⟨(R Z1285 u81 81),Z2356,Z3837,(R Z1285 u81 81)⟩,⟨Z1527,(R (R Z2673 u50 50) u56 56),Z4067,Z1527⟩⟩,⟨⟨(R u12 (R Z590 u11 11) 12),(R u34 Z1906 34),(R Z3200 u61 61),(R u12 (R Z590 u11 11) 12)⟩,⟨Z1076,(R (R Z2196 u11 11) u59 59),Z3618,Z1076⟩,⟨(R (R Z1366 u11 11) u59 59),Z2376,Z3885,(R (R Z1366 u11 11) u59 59)⟩,⟨Z1551,(R u119 Z2739 119),Z4115,Z1551⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u67 67) u76 76),(R (R (R Z1657 u80 80) u95 95) u128 128),Z2922,Z4156⟩,⟨(R u12 Z794 12),(R u119 Z1990 119),Z3318,(R u12 Z794 12)⟩,⟨(R u119 (R u71 Z1171 71) 119),Z2255,Z3735,(R u119 (R u71 Z1171 71) 119)⟩,⟨Z1433,(R (R (R Z2485 u80 80) u111 111) u128 128),Z3956,Z1433⟩⟩,⟨⟨(R u79 (R u71 Z341 71) 79),Z1799,Z2977,(R u79 (R u71 Z341 71) 79)⟩,⟨Z961,Z2065,Z3456,Z961⟩,⟨Z1247,(R (R Z2323 u111 111) u125 125),Z3787,Z1247⟩,⟨(R (R (R Z1499 u77 77) u95 95) u125 125),(R u119 Z2621 119),Z4044,(R (R (R Z1499 u77 77) u95 95) u125 125)⟩⟩,⟨⟨(R u12 Z460 12),Z1868,Z3091,(R u12 Z460 12)⟩,⟨Z1025,(R u98 Z2145 98),Z3579,Z1025⟩,⟨(R u18 Z1303 18),Z2361,Z3860,(R u18 Z1303 18)⟩,⟨Z1532,(R (R Z2696 u114 114) u120 120),Z4074,Z1532⟩⟩,⟨⟨Z628,(R u98 Z1932 98),(R (R Z3224 u125 125) u128 128),Z628⟩,⟨(R u82 Z1103 82),Z2223,Z3639,(R u82 Z1103 82)⟩,⟨(R u75 Z1381 75),Z2380,Z3903,(R u75 Z1381 75)⟩,⟨(R u63 Z1562 63),Z2753,Z4121,(R u63 Z1562 63)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R u98 Z1739 98),(R (R Z2938 u59 59) u61 61),Z4161⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2015,Z3333,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1187,(R Z2271 u76 76),Z3741,Z1187⟩,⟨Z1447,Z2499,Z3960,Z1447⟩⟩,⟨⟨(R Z377 u7 7),(R u98 Z1826 98),Z2994,(R Z377 u7 7)⟩,⟨(R u18 Z983 18),Z2093,Z3536,(R u18 Z983 18)⟩,⟨Z1265,(R (R (R Z2328 u77 77) u111 111) u125 125),Z3794,Z1265⟩,⟨Z1504,(R u119 Z2627 119),Z4053,Z1504⟩⟩,⟨⟨Z491,Z1886,Z3112,Z491⟩,⟨Z1043,(R u98 Z2157 98),Z3594,Z1043⟩,⟨(R u82 Z1325 82),Z2365,Z3873,(R u82 Z1325 82)⟩,⟨Z1536,(R (R Z2722 u55 55) u61 61),Z4103,Z1536⟩⟩,⟨⟨Z678,(R u98 Z1942 98),(R Z3229 u128 128),Z678⟩,⟨(R u82 Z1114 82),(R u12 Z2230 12),Z3682,(R u82 Z1114 82)⟩,⟨(R u12 Z1400 12),(R u63 Z2394 63),Z3909,(R u12 Z1400 12)⟩,⟨Z1606,Z2787,Z4127,Z1606⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z1630,(R u127 (R u119 Z2846 119) 127),Z4135⟩,⟨(R (R Z720 u77 77) u80 80),(R u98 Z1950 98),(R u63 Z3265 63),(R (R Z720 u77 77) u80 80)⟩,⟨Z1130,(R u12 Z2239 12),Z3716,Z1130⟩,⟨Z1412,Z2456,Z3945,Z1412⟩⟩,⟨⟨Z282,Z1764,(R (R Z2959 u123 123) u125 125),Z4167⟩,⟨Z917,Z2046,Z3343,Z917⟩,⟨Z1213,Z2276,Z3762,Z1213⟩,⟨(R Z1471 u61 61),(R (R (R Z2538 u81 81) u97 97) u114 114),Z4028,(R Z1471 u61 61)⟩⟩,⟨⟨(R u1 Z423 1),(R u98 Z1839 98),Z3004,(R u1 Z423 1)⟩,⟨(R u82 Z1007 82),Z2106,Z3543,(R u82 Z1007 82)⟩,⟨Z1280,Z2333,Z3816,Z1280⟩,⟨Z1512,Z2655,(R (R Z4061 u56 56) u120 120),Z1512⟩⟩,⟨⟨(R u79 (R u75 Z557 75) 79),(R Z1900 u97 97),(R (R Z3120 u123 123) u128 128),(R u79 (R u75 Z557 75) 79)⟩,⟨Z1069,(R Z2191 u59 59),Z3615,Z1069⟩,⟨Z1343,Z2371,Z3882,Z1343⟩,⟨Z1542,(R u119 Z2730 119),Z4112,Z1542⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),(R (R Z1654 u95 95) u128 128),(R u127 (R u119 Z2852 119) 127),Z4140⟩,⟨(R u12 Z790 12),(R (R Z1982 u7 7) u55 55),(R u63 Z3271 63),(R u12 Z790 12)⟩,⟨(R (R Z1155 u7 7) u55 55),Z2250,Z3722,(R (R Z1155 u7 7) u55 55)⟩,⟨Z1425,Z2472,Z3951,Z1425⟩⟩,⟨⟨(R u79 (R u71 Z334 71) 79),(R (R Z1794 u67 67) u97 97),(R (R Z2964 u123 123) u125 125),(R u79 (R u71 Z334 71) 79)⟩,⟨Z936,(R Z2061 u120 120),Z3432,Z936⟩,⟨(R Z1231 u120 120),(R Z2300 u61 61),Z3773,(R Z1231 u120 120)⟩,⟨(R (R Z1495 u95 95) u125 125),(R (R Z2616 u55 55) u59 59),Z4035,(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨(R u75 (R u65 Z446 65) 75),Z1854,(R Z3017 u114 114),(R u75 (R u65 Z446 65) 75)⟩,⟨(R u82 Z1011 82),(R Z2115 u97 97),Z3575,(R u82 Z1011 82)⟩,⟨(R Z1286 u81 81),Z2357,Z3840,(R Z1286 u81 81)⟩,⟨Z1528,Z2681,Z4069,Z1528⟩⟩,⟨⟨Z624,(R u34 Z1911 34),(R Z3201 u61 61),Z624⟩,⟨(R u18 Z1087 18),(R u75 Z2200 75),Z3619,(R u18 Z1087 18)⟩,⟨(R (R Z1367 u11 11) u59 59),Z2377,Z3886,(R (R Z1367 u11 11) u59 59)⟩,⟨Z1552,(R u119 Z2742 119),Z4118,Z1552⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2932,Z4157⟩,⟨(R u12 Z795 12),(R u119 (R u71 Z2000 71) 119),Z3325,(R u12 Z795 12)⟩,⟨Z1182,Z2257,Z3737,Z1182⟩,⟨Z1438,(R (R (R Z2486 u80 80) u111 111) u128 128),(R (R Z3957 u56 56) u120 120),Z1438⟩⟩,⟨⟨(R u79 (R u71 Z346 71) 79),(R u34 Z1800 34),Z2978,(R u79 (R u71 Z346 71) 79)⟩,⟨(R (R Z964 u67 67) u81 81),Z2076,Z3488,(R (R Z964 u67 67) u81 81)⟩,⟨Z1248,(R (R Z2324 u77 77) u111 111),Z3789,Z1248⟩,⟨Z1500,Z2623,(R (R Z4046 u56 56) u120 120),Z1500⟩⟩,⟨⟨(R u12 Z471 12),Z1872,(R Z3094 u59 59),(R u12 Z471 12)⟩,⟨Z1037,(R u98 Z2148 98),Z3589,Z1037⟩,⟨(R u82 Z1316 82),Z2362,Z3861,(R u82 Z1316 82)⟩,⟨Z1533,Z2700,(R (R Z4075 u56 56) u120 120),Z1533⟩⟩,⟨⟨Z637,(R u98 Z1936 98),(R (R Z3225 u125 125) u128 128),Z637⟩,⟨(R u82 Z1107 82),Z2224,Z3641,(R u82 Z1107 82)⟩,⟨(R (R Z1389 u95 95) u123 123),(R u63 Z2385 63),Z3906,(R (R Z1389 u95 95) u123 123)⟩,⟨(R u63 Z1566 63),Z2762,Z4122,(R u63 Z1566 63)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2946,(R (R Z4162 u56 56) u120 120)⟩,⟨(R u82 Z906 82),Z2016,Z3335,(R u82 Z906 82)⟩,⟨Z1188,(R Z2272 u76 76),Z3756,Z1188⟩,⟨Z1453,(R (R (R Z2512 u17 17) u33 33) u50 50),Z4017,Z1453⟩⟩,⟨⟨(R Z378 u7 7),(R u98 Z1827 98),Z2995,(R Z378 u7 7)⟩,⟨(R u18 Z985 18),Z2096,Z3538,(R u18 Z985 18)⟩,⟨Z1268,Z2329,Z3799,Z1268⟩,⟨Z1506,(R u119 Z2632 119),Z4054,Z1506⟩⟩,⟨⟨(R (R Z509 u66 66) u76 76),Z1887,Z3113,(R (R Z509 u66 66) u76 76)⟩,⟨Z1057,(R u98 Z2158 98),Z3595,Z1057⟩,⟨(R u82 Z1329 82),Z2367,Z3874,(R u82 Z1329 82)⟩,⟨Z1538,(R (R Z2724 u55 55) u61 61),Z4104,Z1538⟩⟩,⟨⟨Z694,(R u98 Z1943 98),(R u63 Z3235 63),Z694⟩,⟨(R u82 Z1115 82),(R u12 Z2232 12),Z3683,(R u82 Z1115 82)⟩,⟨Z1401,(R u63 Z2396 63),(R (R Z3914 u56 56) u120 120),Z1401⟩,⟨Z1623,Z2788,Z4128,Z1623⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
