import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2083891 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 101167352037526) (lf 130307900334251) (lf 141838208024582)) (node (lf 88520417992841) (lf 127008023060679) (lf 4722911483303528562744) (lf 88520417992841)) (node (lf 102265051635858) (lf 132505178595473) (lf 1179664) (lf 102265051635858)) (node (lf 129205167055019) (lf 136903761928345) (lf 131955757547606) (lf 129205167055019))) (node (node (lf 7305658333200028598407) (lf 16711688377) (lf 7584210991) (lf 7305658333200028598407)) (node (lf 14161207443) (lf 14564270217) (lf 16376496348) (lf 14161207443)) (node (lf 8117414155484147122316) (lf 133605092925651) (lf 131951596797976) (lf 8117414155484147122316)) (node (lf 97318524510351) (lf 1761487) (lf 136354877866086) (lf 97318524510351))) (node (node (lf 10403045515) (lf 103366643826842) (lf 1085497268139327664) (lf 10403045515)) (node (lf 3691175943) (lf 15906480331) (lf 3187075) (lf 3691175943)) (node (lf 1008894837687255184) (lf 1761367) (lf 123157516910646) (lf 1008894837687255184)) (node (lf 106114751783057) (lf 15705358563) (lf 106114751783057) (lf 106114751783057))) (node (node (lf 3154239499) (lf 576496490458316848) (lf 136905641320661) (lf 3154239499)) (node (lf 119309428007061) (lf 14027448463) (lf 3227973) (lf 119309428007061)) (node (lf 127005338427527) (lf 66526963769429) (lf 126456722931776) (lf 127005338427527)) (node (lf 133603213598867) (lf 1908841) (lf 133603213598867) (lf 133603213598867)))) (node (node (node (lf 9799024774) (lf 35737953558553) (lf 129758144315562) (lf 9799024774)) (node (lf 7674638247921714299016) (lf 963883583378350214) (lf 136904835801273) (lf 7674638247921714299016)) (node (lf 51131384569883) (lf 132506252353737) (lf 131951059927056) (lf 51131384569883)) (node (lf 128654538793098) (lf 1810525) (lf 1884262) (lf 128654538793098))) (node (node (lf 10268844169) (lf 33539064422427) (lf 7449927759) (lf 10268844169)) (node (lf 7748434236364146507923) (lf 129206509478091) (lf 1056891) (lf 7748434236364146507923)) (node (lf 213006) (lf 6241853525) (lf 136349911810076) (lf 213006)) (node (lf 96768768688270) (lf 70375254491216) (lf 133057014022256) (lf 96768768688270))) (node (node (lf 13624369291) (lf 35738222026805) (lf 67627683438643) (lf 13624369291)) (node (lf 100615582834823) (lf 14027432077) (lf 3244303) (lf 100615582834823)) (node (lf 19596214316) (lf 119311441748119) (lf 136351656640566) (lf 19596214316)) (node (lf 16174817457) (lf 61029808136231) (lf 16174817457) (lf 16174817457))) (node (node (lf 96216999387275) (lf 106115288670369) (lf 8121147507) (lf 96216999387275)) (node (lf 7969822186296669536392) (lf 1712209) (lf 3318163) (lf 7969822186296669536392)) (node (lf 1368201) (lf 119311441764505) (lf 117661569302606) (lf 1368201)) (node (lf 4094107701) (lf 16175145191) (lf 4094107701) (lf 4094107701)))) (node (node (node (lf 10134560903) (lf 66524816023577) (lf 16175177963) (lf 10134560903)) (node (lf 1812127763) (lf 7047094345) (lf 136904768684216) (lf 1812127763)) (node (lf 86322065875085) (lf 8855446076609906966728) (lf 102264782405656) (lf 86322065875085)) (node (lf 26941189349391) (lf 15101305045) (lf 2031736) (lf 26941189349391))) (node (node (lf 900803498022609030) (lf 549472143847866410) (lf 62129856716849) (lf 900803498022609030)) (node (lf 116558702747794) (lf 128656552321162) (lf 70376932425838) (lf 116558702747794)) (node (lf 106113677893785) (lf 14295916693) (lf 128654538260526) (lf 106113677893785)) (node (lf 35737416622125) (lf 15101304993) (lf 35737416622125) (lf 35737416622125))) (node (node (lf 112710479126669) (lf 35738221912093) (lf 134706483585203) (lf 112710479126669)) (node (lf 118209782145159) (lf 8707854109071898132620) (lf 3260709) (lf 118209782145159)) (node (lf 12282355879) (lf 14430134471) (lf 1523770) (lf 12282355879)) (node (lf 1466419) (lf 128108608643271) (lf 1466419) (lf 1466419))) (node (node (lf 113811198713999) (lf 106115221553312) (lf 7986896999) (lf 113811198713999)) (node (lf 1946378259) (lf 62127843434513) (lf 3219847) (lf 1946378259)) (node (lf 1908913) (lf 119311441666201) (lf 128656685744206) (lf 1908913)) (node (lf 531455546046693398) (lf 136905372803273) (lf 531455546046693398) (lf 531455546046693398)))) (node (node (node (lf 13355835527) (lf 12416639129) (lf 131957302051020) (lf 13355835527)) (node (lf 10403094675) (lf 13490512009) (lf 16443613405) (lf 10403094675)) (node (lf 121508719730837) (lf 8855446076609906933904) (lf 1245208) (lf 121508719730837)) (node (lf 495422350444281870) (lf 14832738461) (lf 136354475212896) (lf 495422350444281870))) (node (node (lf 2885902347) (lf 103916399583387) (lf 132506990739664) (lf 2885902347)) (node (lf 5838675991) (lf 7315628109) (lf 8657969249) (lf 5838675991)) (node (lf 106113677861009) (lf 16443482325) (lf 105565330604086) (lf 106113677861009)) (node (lf 62126769446929) (lf 1013430876934635680) (lf 62126769446929) (lf 62126769446929))) (node (node (lf 1171471) (lf 12685107357) (lf 134156727763122) (lf 1171471)) (node (lf 119307280507029) (lf 495439394686681102) (lf 3309875) (lf 119307280507029)) (node (lf 15503646887) (lf 1777753) (lf 136351925076026) (lf 15503646887)) (node (lf 11289920815357093109778) (lf 127558852821158) (lf 11289920815357093109778) (lf 11289920815357093109778))) (node (node (lf 927837190414786698) (lf 1745101) (lf 7986798647) (lf 927837190414786698)) (node (lf 10404224881745549475850) (lf 132505178595533) (lf 102264245534736) (lf 10404224881745549475850)) (node (lf 1044936280432230536) (lf 136903762026649) (lf 1753174) (lf 1044936280432230536)) (node (lf 101717107859607) (lf 1117024664621465800) (lf 101717107859607) (lf 101717107859607))))) (node (node (node (node (lf 1138823) (lf 100617260679318) (lf 129207851638955) (lf 1138823)) (node (lf 114909770817679) (lf 118210990497927) (lf 4722911483303528431672) (lf 114909770817679)) (node (lf 102265051635850) (lf 132506252353741) (lf 123154966773776) (lf 102265051635850)) (node (lf 129204361715851) (lf 9150593986187843240136) (lf 133055269191766) (lf 129204361715851))) (node (node (lf 84122371432583) (lf 16711622809) (lf 7449960551) (lf 84122371432583)) (node (lf 12013756563) (lf 8560262142083443769480) (lf 16376496316) (lf 12013756563)) (node (lf 8117414157133615890572) (lf 133605092909203) (lf 133051108442136) (lf 8117414157133615890572)) (node (lf 96218744414351) (lf 15034138830) (lf 131957099724906) (lf 96218744414351))) (node (node (lf 11476787339) (lf 103366643761306) (lf 1990771) (lf 11476787339)) (node (lf 5838921751) (lf 13758980237) (lf 3227907) (lf 5838921751)) (node (lf 1008911880453062808) (lf 531473140380483606) (lf 126456051843126) (lf 1008911880453062808)) (node (lf 132504104607919) (lf 16242229475) (lf 132504104607919) (lf 132504104607919))) (node (node (lf 3154239495) (lf 70373106745400) (lf 16443662549) (lf 3154239495)) (node (lf 6789122479188201341064) (lf 13893197967) (lf 3293509) (lf 6789122479188201341064)) (node (lf 127005875298439) (lf 66526963769417) (lf 131954281152576) (lf 127005875298439)) (node (lf 102266796662930) (lf 66528037642343) (lf 102266796662930) (lf 102266796662930)))) (node (node (node (lf 2617368583) (lf 66524816023607) (lf 1062978719843958954) (lf 2617368583)) (node (lf 7674638256168252850316) (lf 1035941177416278150) (lf 136905574121688) (lf 7674638256168252850316)) (node (lf 88521223397525) (lf 123709085524113) (lf 133050571571216) (lf 88521223397525)) (node (lf 128655344099466) (lf 53332555767837) (lf 1917034) (lf 128655344099466))) (node (node (lf 110511187435657) (lf 67624059232299) (lf 7449927727) (lf 110511187435657)) (node (lf 86321931657363) (lf 129206375243915) (lf 1007735) (lf 86321931657363)) (node (lf 180238) (lf 14564368595) (lf 105564793733166) (lf 180238)) (node (lf 96768768655502) (lf 70375254458448) (lf 136355548954736) (lf 96768768655502))) (node (node (lf 13624500363) (lf 35738222026797) (lf 4501537042520553046066) (lf 13624500363)) (node (lf 118207768879239) (lf 15906611405) (lf 3244315) (lf 118207768879239)) (node (lf 1368103) (lf 14564384967) (lf 105565599039546) (lf 1368103)) (node (lf 16174686353) (lf 4353927054535982596166) (lf 16174686353) (lf 16174686353))) (node (node (lf 113809185431691) (lf 106115490054320) (lf 8121147495) (lf 113809185431691)) (node (lf 7969822190145161576584) (lf 53331750412361) (lf 3285391) (lf 7969822190145161576584)) (node (lf 1908903) (lf 123709622509769) (lf 1687630) (lf 1908903)) (node (lf 1499191) (lf 136904835915977) (lf 1499191) (lf 1499191)))) (node (node (node (lf 13355786375) (lf 12953526455) (lf 132507057873101) (lf 13355786375)) (node (lf 3422773267) (lf 14027399367) (lf 8255332459) (lf 3422773267)) (node (lf 103914386186381) (lf 8265082710607389065360) (lf 105563317338136) (lf 103914386186381)) (node (lf 26941189316623) (lf 15101305037) (lf 126458870415456) (lf 26941189316623))) (node (node (lf 1138699) (lf 549472143847800858) (lf 132507057856721) (lf 1138699)) (node (lf 116558702772373) (lf 128656686538890) (lf 8658034801) (lf 116558702772373)) (node (lf 123705863938201) (lf 14832836821) (lf 131953073193006) (lf 123705863938201)) (node (lf 35737416622097) (lf 15101272273) (lf 35737416622097) (lf 35737416622097))) (node (node (lf 85771571798154) (lf 11658617006051033448476) (lf 133605898215603) (lf 85771571798154)) (node (lf 819738705199775878) (lf 1695823) (lf 3309861) (lf 819738705199775878)) (node (lf 11745419399) (lf 14430134423) (lf 123157785346106) (lf 11745419399)) (node (lf 32439284441139) (lf 128108608643239) (lf 32439284441139) (lf 32439284441139))) (node (node (lf 113811198697611) (lf 178126521466952) (lf 7986896983) (lf 113811198697611)) (node (lf 3959660571) (lf 62128917192777) (lf 83572547584016) (lf 3959660571)) (node (lf 1515657) (lf 136903762043033) (lf 131955220676686) (lf 1515657)) (node (lf 531455546046595094) (lf 16712081641) (lf 531455546046595094) (lf 531455546046595094)))) (node (node (node (lf 11208417415) (lf 16711622839) (lf 7584211051) (lf 11208417415)) (node (lf 12013707411) (lf 14564335817) (lf 16443613373) (lf 12013707411)) (node (lf 8117288054694580748428) (lf 1728595) (lf 123155503644696) (lf 8117288054694580748428)) (node (lf 495422350444249102) (lf 1008927826794610844) (lf 128658296356966) (lf 495422350444249102))) (node (node (lf 10403029131) (lf 102816351084699) (lf 132506990739632) (lf 10403029131)) (node (lf 47832447000599) (lf 6241755149) (lf 8657969217) (lf 47832447000599)) (node (lf 123705863905425) (lf 14832803989) (lf 113261912113206) (lf 123705863905425)) (node (lf 12953460911) (lf 1859683) (lf 12953460911) (lf 12953460911))) (node (node (lf 3154255887) (lf 12953559197) (lf 133605831098546) (lf 3154255887)) (node (lf 119307817394327) (lf 14027448523) (lf 3277117) (lf 119307817394327)) (node (lf 15503515783) (lf 66526963769431) (lf 113262583201856) (lf 15503515783)) (node (lf 102816619585683) (lf 1044962122311188646) (lf 102816619585683) (lf 102816619585683))) (node (node (lf 927837190414786694) (lf 14228750536) (lf 7986667575) (lf 927837190414786694)) (node (lf 102814874558611) (lf 114912858316945) (lf 105562780467216) (lf 102814874558611)) (node (lf 1400875) (lf 136904298930377) (lf 123159664394326) (lf 1400875)) (node (lf 100617327796375) (lf 4501501009324950700106) (lf 100617327796375) (lf 100617327796375))))) (node (node (node (node (lf 1204359) (lf 1515577) (lf 129758144512202) (lf 1204359)) (node (lf 6493974569610265067656) (lf 127007486173319) (lf 4722911483302723125304) (lf 6493974569610265067656)) (node (lf 102264984453258) (lf 123709085556881) (lf 126453501706256) (lf 102264984453258)) (node (lf 129205167022219) (lf 8265118743802991411352) (lf 136353804124246) (lf 129205167022219))) (node (node (lf 10268778631) (lf 1116998273120780440) (lf 7449960527) (lf 10268778631)) (node (lf 14161240211) (lf 1663051) (lf 16376365244) (lf 14161240211)) (node (lf 1812127759) (lf 117661972979858) (lf 136349643374616) (lf 1812127759)) (node (lf 792729753094504590) (lf 1843297) (lf 133056611369066) (lf 792729753094504590))) (node (node (lf 13624270987) (lf 102816283967642) (lf 67627817787443) (lf 13624270987)) (node (lf 100615582834835) (lf 14832771277) (lf 3285391) (lf 100615582834835)) (node (lf 1008911880453062800) (lf 531473140380385302) (lf 128655075131446) (lf 1008911880453062800)) (node (lf 132503030849681) (lf 16242262243) (lf 132503030849681) (lf 132503030849681))) (node (node (lf 5301985295) (lf 70373106745392) (lf 16712114389) (lf 5301985295)) (node (lf 7969714099905612644488) (lf 13893165199) (lf 3211601) (lf 7969714099905612644488)) (node (lf 1450151) (lf 66526963769369) (lf 133053792796736) (lf 1450151)) (node (lf 133053122240658) (lf 136905372803303) (lf 133053122240658) (lf 133053122240658)))) (node (node (node (lf 4764852231) (lf 66524279136281) (lf 129207784521898) (lf 4764852231)) (node (lf 7674638256168252850312) (lf 1035945575462789254) (lf 136905574121656) (lf 7674638256168252850312)) (node (lf 103914654638235) (lf 132505178546321) (lf 136349106503696) (lf 103914654638235)) (node (lf 4094009387) (lf 53332555702301) (lf 1966192) (lf 4094009387))) (node (node (lf 13490069641) (lf 67624059232283) (lf 7449731119) (lf 13490069641)) (node (lf 117108525703317) (lf 129206509461643) (lf 1007727) (lf 117108525703317)) (node (lf 1745010702) (lf 14832804051) (lf 1425454) (lf 1745010702)) (node (lf 96218677297294) (lf 15101305049) (lf 136355683172466) (lf 96218677297294))) (node (node (lf 86321394720907) (lf 35738222026781) (lf 134706483716307) (lf 86321394720907)) (node (lf 118209782161559) (lf 14832738445) (lf 3178789) (lf 118209782161559)) (node (lf 56628540203047) (lf 14564384919) (lf 113262180548666) (lf 56628540203047)) (node (lf 132504104607889) (lf 4353927054535982596134) (lf 132504104607889) (lf 132504104607889))) (node (node (lf 96216999387271) (lf 106115490054304) (lf 8121147479) (lf 96216999387271)) (node (lf 7969822190145161560200) (lf 62128917192783) (lf 3252619) (lf 7969822190145161560200)) (node (lf 1515697) (lf 136904298930391) (lf 123159127523406) (lf 1515697)) (node (lf 31339772698647) (lf 16712016103) (lf 31339772698647) (lf 31339772698647)))) (node (node (node (lf 10134610055) (lf 106115288719513) (lf 15906726093) (lf 10134610055)) (node (lf 5570256915) (lf 14564270279) (lf 8255332411) (lf 5570256915)) (node (lf 103914654638229) (lf 8855378520966094717072) (lf 113259898847256) (lf 103914654638229)) (node (lf 216198623455920142) (lf 15101304989) (lf 128657893703776) (lf 216198623455920142))) (node (node (lf 1812062219) (lf 103916399648939) (lf 132507057660081) (lf 1812062219)) (node (lf 1237015) (lf 6241755211) (lf 8658034785) (lf 1237015)) (node (lf 106113677893777) (lf 16443449557) (lf 136351119769646) (lf 106113677893777)) (node (lf 62126769446959) (lf 15101272225) (lf 62126769446959) (lf 62126769446959))) (node (node (lf 112159850864778) (lf 106115557187741) (lf 134156727894226) (lf 112159850864778)) (node (lf 963853893275631750) (lf 495439944778072078) (lf 3211559) (lf 963853893275631750)) (node (lf 15503581351) (lf 14430036119) (lf 126456320278586) (lf 15503581351)) (node (lf 32439284424723) (lf 127008828350631) (lf 32439284424723) (lf 32439284424723))) (node (node (lf 113811198697607) (lf 1679561) (lf 7986896951) (lf 113811198697607)) (node (lf 3959644179) (lf 62128917192721) (lf 95667175669776) (lf 3959644179)) (node (lf 1908921) (lf 136904298930389) (lf 133054732320846) (lf 1908921)) (node (lf 531454995955236886) (lf 16175145161) (lf 531454995955236886) (lf 531454995955236886)))) (node (node (node (lf 13355901063) (lf 136901614297241) (lf 7584211047) (lf 13355901063)) (node (lf 10403111059) (lf 15638077641) (lf 16443482301) (lf 10403111059)) (node (lf 8117414157133615939732) (lf 63227757764691) (lf 126454038577176) (lf 8117414157133615939732)) (node (lf 495421800352890894) (lf 1843415) (lf 131956831289446) (lf 495421800352890894))) (node (node (lf 11476770955) (lf 846779546229620890) (lf 132506990543024) (lf 11476770955)) (node (lf 3691175955) (lf 14027432139) (lf 8657838145) (lf 3691175955)) (node (lf 123708011454617) (lf 16443416725) (lf 117659958689846) (lf 123708011454617)) (node (lf 11879702673) (lf 63229100089443) (lf 11879702673) (lf 11879702673))) (node (node (lf 5301739535) (lf 105565801365660) (lf 2007157) (lf 5301739535)) (node (lf 119307280507017) (lf 14027448519) (lf 3178821) (lf 119307280507017)) (node (lf 100617059360903) (lf 53332287348761) (lf 1572928) (lf 100617059360903)) (node (lf 133603213631667) (lf 127558852591782) (lf 133603213631667) (lf 133603213631667))) (node (node (lf 1187857) (lf 1630279) (lf 2039929) (lf 1187857)) (node (lf 102814874558603) (lf 132505178595529) (lf 113259361976336) (lf 102814874558603)) (node (lf 58827831894059) (lf 123709622395033) (lf 126458199326806) (lf 58827831894059)) (node (lf 101167352135846) (lf 4501501009324950503466) (lf 101167352135846) (lf 101167352135846))))) (node (node (node (node (lf 1204363) (lf 35737953558581) (lf 129758144512170) (lf 1204363)) (node (lf 7674566190327676371080) (lf 127008023044231) (lf 136905641238745) (lf 7674566190327676371080)) (node (lf 1286173) (lf 132505178579089) (lf 128652524994576) (lf 1286173)) (node (lf 102266259726474) (lf 9150593986187708924056) (lf 1835104) (lf 102266259726474))) (node (node (lf 13490004103) (lf 1531963) (lf 7449960495) (lf 13490004103)) (node (lf 14161436819) (lf 58829174317131) (lf 15839494332) (lf 14161436819)) (node (lf 213014) (lf 6241820755) (lf 1277980) (lf 213014)) (node (lf 96768768688294) (lf 70375254491224) (lf 136355146301546) (lf 96768768688294))) (node (node (lf 11476885643) (lf 1548349) (lf 64329148424243) (lf 11476885643)) (node (lf 118207768879251) (lf 15906513101) (lf 3293443) (lf 118207768879251)) (node (lf 1008911880453030032) (lf 14564384979) (lf 131953610063926) (lf 1008911880453030032)) (node (lf 12953460881) (lf 1892455) (lf 12953460881) (lf 12953460881))) (node (node (lf 81605370723237347941498886) (lf 70373106712624) (lf 136355885498580) (lf 81605370723237347941498886)) (node (lf 7969822190145161576596) (lf 936862535504150670) (lf 3244381) (lf 7969822190145161576596)) (node (lf 1515687) (lf 136903762043093) (lf 136352327729216) (lf 1515687)) (node (lf 133053390676114) (lf 132506789404873) (lf 133053390676114) (lf 133053390676114)))) (node (node (node (lf 2617434119) (lf 66524816023605) (lf 1941613) (lf 2617434119)) (node (lf 7674638256168252833928) (lf 5436416071) (lf 136905573990584) (lf 7674638256168252833928)) (node (lf 121506840682651) (lf 132506252353681) (lf 100065759117336) (lf 121506840682651)) (node (lf 1433647) (lf 1567303803253391388) (lf 1982578) (lf 1433647))) (node (node (lf 13490135177) (lf 67623924883483) (lf 1974385) (lf 13490135177)) (node (lf 116558434312338) (lf 113263389532298) (lf 974959) (lf 116558434312338)) (node (lf 88521223381137) (lf 16443416787) (lf 126455514972206) (lf 88521223381137)) (node (lf 1450033) (lf 15101305041) (lf 1450033) (lf 1450033))) (node (node (lf 112710479093899) (lf 35738221977629) (lf 134706483716275) (lf 112710479093899)) (node (lf 118209782145171) (lf 15906480269) (lf 3195173) (lf 118209782145171)) (node (lf 1324114368627269638) (lf 119311441649815) (lf 117660227125306) (lf 1324114368627269638)) (node (lf 1080969475564880016) (lf 4353927053985891008550) (lf 1080969475564880016) (lf 1080969475564880016))) (node (node (lf 113809185431687) (lf 106115489988768) (lf 8121147447) (lf 113809185431687)) (node (lf 1269787) (lf 53331750412305) (lf 3187075) (lf 1269787)) (node (lf 1450121) (lf 136903762043081) (lf 126457662455886) (lf 1450121)) (node (lf 531455546046693414) (lf 15638257865) (lf 531455546046693414) (lf 531455546046693414)))) (node (node (node (lf 11208351879) (lf 136902151184567) (lf 16175177933) (lf 11208351879)) (node (lf 10134659219) (lf 15638012103) (lf 8255266875) (lf 10134659219)) (node (lf 121508719763613) (lf 8855446076609906966672) (lf 117657945423896) (lf 121508719763613)) (node (lf 495422350444281894) (lf 14832803997) (lf 131956428636256) (lf 495422350444281894))) (node (node (lf 2885804043) (lf 103916399648923) (lf 132506789224625) (lf 2885804043)) (node (lf 3691192343) (lf 6241787981) (lf 8658034753) (lf 3691192343)) (node (lf 123708011454621) (lf 14564368533) (lf 102266795671606) (lf 123708011454621)) (node (lf 62125695688721) (lf 15101206689) (lf 62125695688721) (lf 62125695688721))) (node (node (lf 112160656171146) (lf 12953559227) (lf 134156727894194) (lf 112160656171146)) (node (lf 963870385950048390) (lf 495439944778039310) (lf 3277107) (lf 963870385950048390)) (node (lf 12282290311) (lf 972895731106496662) (lf 131953878499386) (lf 12282290311)) (node (lf 63225878470707) (lf 127558852821190) (lf 63225878470707) (lf 63225878470707))) (node (node (lf 927820697673220230) (lf 1745097) (lf 7986798679) (lf 927820697673220230)) (node (lf 3959644171) (lf 101553901283135817486237712) (lf 100065222246416) (lf 3959644171)) (node (lf 1908873) (lf 123709622493337) (lf 136353267253326) (lf 1908873)) (node (lf 101717107957911) (lf 16712016073) (lf 101717107957911) (lf 101717107957911)))) (node (node (node (lf 13356032135) (lf 12953526425) (lf 7584211023) (lf 13356032135)) (node (lf 12013723795) (lf 15638143177) (lf 15906611389) (lf 12013723795)) (node (lf 8117414157133615939724) (lf 63227757748243) (lf 128653061865496) (lf 8117414157133615939724)) (node (lf 97318524510375) (lf 1843407) (lf 133056342933606) (lf 97318524510375))) (node (node (lf 13624254603) (lf 103366643826858) (lf 132506722107568) (lf 13624254603)) (node (lf 5838659603) (lf 14832738507) (lf 3162371) (lf 5838659603)) (node (lf 123708011454609) (lf 9003002018649834406036) (lf 1490998) (lf 123708011454609)) (node (lf 16174686383) (lf 133606435250403) (lf 16174686383) (lf 16174686383))) (node (node (lf 43433863553039) (lf 1581121) (lf 16712114419) (lf 43433863553039)) (node (lf 101715631349909) (lf 114912858267791) (lf 3195205) (lf 101715631349909)) (node (lf 127005875364007) (lf 66526426882073) (lf 123158187999296) (lf 127005875364007)) (node (lf 133602945163411) (lf 127008761233574) (lf 133602945163411) (lf 133602945163411))) (node (node (lf 360314359609671692) (lf 56630687948871) (lf 4722911483303528562776) (lf 360314359609671692)) (node (lf 85772310036618) (lf 114912858284177) (lf 117657408552976) (lf 85772310036618)) (node (lf 102816082649227) (lf 136904298930329) (lf 128657222615126) (lf 102816082649227)) (node (lf 101167352135830) (lf 130307900334283) (lf 101167352135830) (lf 101167352135830))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x6de0db81b90a55 0x6dc27a81b509f5 0x107420f856e836f 0x16be14d827a89eb) (w 0x14ba2d8c46b0795 0x14ca297c59d0842 0x14be297841d0856 0x99a2d9c05b0331)) (q (w 0x5341e745b58366 0x16e61b2851c8b6f 0x16ac2cb83650a41 0x16842dc85928b77) (w 0x16f607782408b73 0xf5a2dfc29b070d 0xdc413d45c1877e 0x167417a85048b87))) (q (q (w 0x171e0b381fe8b8b 0x77c00445c98406 0x17360a583cc8b97 0x90a2e7c1810359) (w 0x57410045d182f6 0x113420245d38192 0x175e0da82668bab 0x11fa2ecc0c503fd)) (q (w 0xbd41d545db87c2 0x177e24b85508bbb 0x1786235846d0af9 0x178e20d84230b39) (w 0x17842d084770b09 0x11b423d85488bc3 0x1614237853c8bcb 0x11bc2a145e78bca)))) (q (q (q (w 0x11e42d0454388d6 0x222a1c5430a92 0x11420445e983c2 0x8ac0ce45eb8352) (w 0x17b612385bc8457 0x10e22f7c0b70255 0xdcc24845f18822 0x17d622f84588be7)) (q (w 0x152a2fbc4110809 0x122a2fcc25b04b2 0x12f42ae45fb87e2 0x3f400445fd8b0e) (w 0x1544300c0fb0bff 0xe4c1c8827a8c07 0x170e1b485c28c0b 0x40608180070201))) (q (q (w 0x40e2bb846f0a75 0x135a303c09d01ad 0x131626881d9098a 0x6b226bc4dd04e5) (w 0x117c24746098082 0x18360b584908c17 0x183e1208047047d 0x10e2308c181034d)) (q (w 0x6042044613882e 0x14e423785668c2b 0x150423785988c2f 0x186e0e1826a8c33) (w 0x101a30ec45f08ad 0x117c245461f877e 0x16041f2857c8c43 0x12cc25c85988c47))))) (q (q (q (q (w 0x157c25a85668967 0x12f425b85988c4b 0xfa41ee46258c4a 0x12d42a4462782aa) (w 0x46405846298a82 0x177c2c541198676 0x177e0af83dc8677 0x156a315c15f0359)) (q (w 0x90a295c52b085a 0x1652304c17f0c12 0x5fc0d4462d877a 0x108c20e85a28c5f) (w 0x18ce0dd81aa8c63 0x11c42c1463582a2 0x12d42d5463788ee 0x7fa259c4b30b2e))) (q (q (w 0x10fa31cc0c503b6 0x14ca31dc29b053e 0x14c231ec5a3084e 0x14c631e84210836) (w 0x8ca31ec0bb03e5 0xd7c241423382fa 0x14fc0a685888c7f 0x190e1b284828c83)) (q (w 0x1334277c4ef097d 0x2c2322c1490002 0x6cc0cc4647866e 0x130425f80008c93) (w 0x13061068642897f 0x7ca321c20d03e5 0x6bc132464b8412 0x193e0e881f08c9b)))) (q (q (q (w 0x7ca328c24704c5 0x6bc13346538296 0x82410585248cab 0x15640be85348caf) (w 0x174612385d08a6b 0x9ea32cc20d0905 0x5340ce42fd85fa 0x11c024840c8cb7)) (q (w 0x10c022840c8cbb 0x19860a6819a8cbf 0x101a331c20b04cd 0x5340f746658822) (w 0x19a619c839a8ccf 0x1292335c1810351 0x1044250466d848e 0x19c602c81988cdf))) (q (q (w 0x7c2339c33508cd 0x19de1068675816e 0x9aa33cc1650351 0x10d420c467b8426) (w 0x19fe15081788cfb 0x992340c3e70871 0x2ec0f84683848e 0x1a1e12b84a48d0b)) (q (w 0x1a2614c829702f1 0x14ce29981b30a11 0x14ca345c18f036a 0x8342b34533836e) (w 0x1a3e1f184808d1b 0x1a4621c81710879 0x1a4e19a82a104f5 0xf3234ac37b04f5)))))) (q (q (q (q (q (w 0x8140f84697829a 0x122c0ba848e8d33 0x427784dc8d37 0x75432244dd84e6) (w 0x5b413641d383a6 0xc2413d41d584de 0x13be0ee82028613 0x129a34ec1dd0489)) (q (w 0xcd4250469f848e 0xb6016827a8d43 0x1152351c1dd0b91 0x93413246a58672) (w 0x1aa625482628d4f 0x1aae254835d074d 0x1ab61fb836f0915 0x49a262c4c50291))) (q (q (w 0x11bc26046af81de 0x1ac605c81268983 0xf72359c1dd08b5 0x115235ac29d0526) (w 0x114423346b7877e 0x1aee25b82628d73 0x10ea35ec4bb0961 0xf9421f46bf8392)) (q (w 0x1b0e098826c8d83 0x1b161be837704f5 0xc2234ac3750d29 0x17409443098606) (w 0x1b2607981268d8f 0x1b2e1f183650909 0x115a33cc6790359 0x5ac1ef46cd83ba)))) (q (q (q (w 0x2ec1a246cf87ae 0x1b4e02e812a8da3 0x1a6a36ac0c3024d 0x1a7236bc46106ce) (w 0xfa41ec46d9830a 0xbac1d546db82b2 0x1b760e3827085d7 0xe9a36fc3e10795)) (q (w 0x9fc1a246e18712 0x1b7610f86dc8dc7 0x55c372c2190401 0x95436146e78192) (w 0x55c27746e9843e 0x1bb612d86c28dd7 0xf2a377c2e90751 0x17a2378c42907c6))) (q (q (w 0x87c13846f3830a 0x1bde10681f08deb 0x1962378c27f0de1 0xa34173465986be) (w 0x105413d46f98742 0x1bf610d81fe8df7 0x124237fc16d0401 0x1c061f683d902ce)) (q (w 0xfb4381c15907b1 0x138627082728e0b 0x1c1e1ec801f0511 0xa141ef470987ae) (w 0x1c3611a81e28e17 0x1282387c3e50915 0x2dc093471188be 0x1c5629784b08e27))))) (q (q (q (q (w 0x16c2271c4e304e5 0xfcc21c45b184fe 0x1c6602e82d48e2f 0xe9a1dac3b504d9) (w 0x30c0f8471b86b2 0x1c7e199869a8e3b 0xcfa2d8c3e30b61 0x12c1574721815a)) (q (w 0x1bc2391c407080a 0xe4425046f188d6 0xe241d4472588c6 0x1ca630284a08e4f) (w 0x912395c3e50871 0x84435d472d81de 0x1cc613e82d68e5f 0x7f2399c20904cd))) (q (q (w 0x123a39ac1ff0036 0x26c0584737842e 0x14ce12f85328e73 0x130239dc4bd0755) (w 0x12e42ee44c1896a 0x1cf625e83a68bbb 0x1b2a39fc41d0795 0xd7436846cb896a)) (q (w 0x1d0623d84b08da3 0x2263c4c70001 0x13340a440018986 0x133626781488987) (w 0x522267c4d10291 0x137c139414989a6 0x133627884cc84e7 0x2139c4f104e5)))) (q (q (q (w 0x13b4270400189da 0x133e27584ce89a3 0x138a263c4e9098d 0xcbc35c44d389d2) (w 0x1386163867c89bf 0x1b2a115c4ad0455 0x11ec36844e388d6 0x13ae336826289d3)) (q (w 0x1a42276c2cb0879 0x11c0c444f1882e 0x19f602380fe8cdb 0x3fc12046b98482) (w 0x1b460c482448d97 0x1a9226cc4c709b1 0xcbc22d46a5865a 0x844131432f88ae))) (q (q (w 0x1186230870e8e87 0xc923a2c0a10649 0x58c1004747814e 0x1d2e02181888e93) (w 0x8fa3a6c6550879 0x13ba336c2410cda 0x11bc258474f82b2 0x1d4e02c81288ea3)) (q (w 0x4aa3aac257094d 0x34400447578186 0x5940fe4759819e 0x1d7605a81268eb7) (w 0x223afc2590949 0x124c2584761802e 0x1d9610282668ec7 0x4aa3b3c4650d35))))))) (q (q (q (q (q (q (w 0xdd43b347698172 0x119420c84a08ed7 0x1dbe07786d48edb 0x12823b8c2150d85) (w 0xbb41d5477388ce 0x101415e86908eeb 0xe5c1cc827a8eef 0xea23bdc4a70ef3)) (q (w 0xc84390477d85da 0x564372472188c6 0x1e060e5843c8eff 0x1dcc350c3330d41) (w 0xa041f383d68f07 0xa5c14984388f0b 0x10f414e843a8f0f 0x1e2e0e6843e8f13))) (q (q (w 0x10123c6c41704f5 0xc8422a478f877e 0x564100479188c6 0x1344273838e8f27) (w 0xae415a83fa871f 0xae610c81fe856b 0xa5e1ef829707b1 0x19ba1fdc2570485)) (q (w 0x1c8a268c4110baa 0x139e1df878f057e 0x9ea2eac1e50489 0xa7c2f847958506) (w 0x171c27747978536 0x3f607e82428f33 0x1abc120479b830a 0x1e7e05c86d28f3b)))) (q (q (q (w 0x2c23d0c1dd03f9 0x25e07580ed012e 0x9aa3d1c20504c5 0x79c10147a5842e) (w 0x1ea607781288f4f 0x9ea209c4130809 0x1c221b3c36f06ce 0x9ea3d5c3d7052a)) (q (w 0x16ba3d6c38106f2 0x12422d7c333058a 0x1ec621d87af82da 0x8fc12180a303c9) (w 0x1ed60ed82028f67 0xfb43dbc21b0921 0x10441f987b08f73 0x1eee18485f08f63))) (q (q (w 0xf5a3dec2e9087d 0x86c24647bf8696 0x1f0e22f869a8f83 0x9023a4c0c90e91) (w 0x1d1c22b47c583ba 0xaa413d474788aa 0x1db63b6827a8f8f 0x1f2613d84150ee5)) (q (w 0x10443cb86a10705 0x104e15484128707 0xe6a3e5c14104e1 0x4d413647cd84ee) (w 0xbe617c82fc8f9f 0x10443cb86a104f5 0x1a860b6843e85fb 0x9123cbc3e90d7d))))) (q (q (q (q (w 0x58c38547d183c2 0x58c14283dc8fa7 0x1f5e0b283dc8fab 0x1dce13c84170ee5) (w 0x1f661f682230921 0x9ea3e0c3ed0f81 0x9e420c47db89e2 0x1f7e2f084b08fbb)) (q (w 0x1f223f0c5e90481 0x126c13547c98c0a 0x1f8e0e48221091a 0x1f9625085af0915) (w 0x10e23f3c1d70ce9 0x1fa620b84a1090e 0x1afe1f987e30d7d 0x22161c2c300a9))) (q (q (w 0xf023f1c01b0142 0x1fae0c081ab02c2 0x6623f6c1830811 0x8442a447ef82f6) (w 0x1fce0c082448fe3 0x9923fac35d0755 0x1940cc47f78372 0x1fee03281288ff3)) (q (w 0x130a3fec1b504c9 0xcac22a47ff8362 0x1b40d54335866a 0x200e0c082429003) (w 0xc92402c14501c5 0xf9430948078656 0x20260aa83d88c27 0x10fa405c18b0359)))) (q (q (q (w 0xcac3a2480d87d2 0x101c16082ae8e8b 0x784120480f881a 0x47c04c81229023) (w 0x1bc03580089027 0x205e0aa81a6902b 0x206612180a3047d 0x66a40dc2cb0d21)) (q (w 0x194c1ef481d8296 0x27c00a8008903f 0x208e15e83129043 0x116a412c09f0011) (w 0x634322482783c6 0x20a60af82008c8b 0x6cc2c683010a01 0xc04281482b836a))) (q (q (w 0x20b60da81b30b2e 0xf7a417c1cb0119 0xb2c1cd4831850e 0x20d625284a31067) (w 0xf7a399c1b50e65 0x67241bc0170032 0x6d40cc48398296 0x20f60ba843e9077)) (q (w 0x190a41fc3e507b1 0xa5414646438176 0x210612686ba851b 0x102a1dec3bd0895) (w 0x128425182bf0e1a 0xd9c3a3440b882a 0x115c22a80a70816 0x117c34d833508be)))))) (q (q (q (q (q (w 0x19402d84fc8817 0x1dd625c87748e1b 0x2dc421c0650255 0x30c23d8342908b) (w 0x14fc23d8578908f 0x167413f82d89093 0x1942ad484b8ae6 0x69c0208760909b)) (q (w 0x90c40c87618352 0x128c19c8466909f 0xbbc1d44851894e 0x215614b828890a7) (w 0xf6242bc3bf07bd 0x59c0d34859877e 0xcb4192485b82da 0x5b40b381a490bb))) (q (q (w 0xbbc17a857290bf 0x218e271856290c3 0x21962c883650a31 0xb5a433c309087d) (w 0x104421d486985e2 0x21b60ae820290d7 0x15a437c45f0945 0xb26042808d0592)) (q (w 0x38a438c4110311 0x1062323c0eb0c8e 0x60440748738596 0x21de0c0840c90eb) (w 0x216a33fc29f0cfd 0x29422c48798302 0x21cc252487b9022 0x95c13748738946)))) (q (q (q (w 0x21fe1ce832490fb 0x9ea440c1531001 0x6aa185c3050616 0x2094441c0150036) (w 0x221e10081fd110b 0x1de416286050735 0x5ac24648898672 0xc5c13a83189117)) (q (w 0xc6625e8266862f 0x10ea446c2790625 0x10c0c5488f82ea 0x59c42d88918356) (w 0x95c135489382da 0x128c44484a6912b 0x225e25e84b09113 0x225244cc16d0881))) (q (q (w 0x72444a489b8442 0x227e186827a913b 0x6aa450c3ed07b1 0x1242451c3d902e2) (w 0xd7c28d48a5842e 0xd742cc48a786b6 0x145a453c8a70a4a 0x9c2454c57b06ca)) (q (w 0x22b60dd88ab8426 0xc5613b82790629 0x229e45388a90b09 0x9aa021c043034d) (w 0x27c0f348a98376 0x544457c20103fa 0x22ce0a882009163 0x22d601280cb01d5))))) (q (q (q (q (w 0x6aa2f5c1830bd5 0xb3c02a40438086 0x47409184a70076 0x5c40b581aa916f) (w 0x22ee0aa83c09173 0x904121817f1049 0x22fe0798128917b 0xb0a1a4c3490e89)) (q (w 0x4e436e42c3807e 0x21b6068886c8e8b 0x1df21b4c3690e41 0x11ec32c47218972) (w 0x1d0e25a87428cb3 0x1d32460c4b50755 0x11bc40f474d896e 0x1e4001807a903f))) (q (q (w 0x1ee1cb836880f3 0x1cca1b4c1e110f5 0x108441d487b8976 0x230e25d85d69077) (w 0x19e00084c900cd 0x1c1a264c15d0f4d 0x69a383c5c1077e 0x23160a887a79122)) (q (w 0x1242463c0150401 0x117c44548c987e6 0x296052845a9197 0x7f2445c88b0401) (w 0x1a943a348219042 0x12e0258186919b 0x1e3a467c407080a 0x1232025c61f0096)))) (q (q (q (w 0xbc42b6478f87ca 0x21541ef48d18a06 0x234e04e80fe90ab 0x10a46ac15103f9) (w 0xb3c02b48d782a2 0x23660a881a680af 0x1d5246dc09d0481 0x72433d48dd8822)) (q (w 0x237e06681fe8cf7 0x3fa470c4010875 0x67c13548e3800a 0x133e26784da833f) (w 0x3fa26dc2211151 0x239640c82430092 0x1032473c181109d 0x5641e148e9855a))) (q (q (w 0x23b60ee823e91d7 0x7743d0801b03fd 0x21443ee846691df 0xa1c1ee47dd90e6) (w 0x6ec44a48f18782 0x1194199848e91e7 0x23de1fb849091eb 0x9ea47cc1c70281)) (q (w 0x5c46348fb87ee 0xa7414d8490918f 0xa761bf80d48537 0x7fa47ec15d0359) (w 0x8f60ed823d013a 0x7f236fc27f0dbd 0x56442a48ff82be 0x240e0b288949203)))))))) (q (q (q (q (q (q (q (w 0xe9a377c6ef087d 0x864459490586b6 0x24261d0856a920f 0x242e21584270b35) (w 0x4a4486c0f30a4d 0x244602d819a921f 0x8fa489c45f0919 0x95c251491584ae)) (q (w 0x30c05b8516922f 0x75c23a81f08a2f 0x246625a83a883af 0x48c08e803b00a9) (w 0x5c0c581a89237 0x2e429e491d8006 0x164228bc5170a1e 0x198229ec5871232))) (q (q (w 0x13e627c855500b6 0x247e213817d0b65 0xb62490c301087d 0xb66215827f00ca) (w 0x1912491c0c303e5 0xde0cd8197006e 0x1cfa0cbc1650359 0x824131473f8776)) (q (w 0x249e0ab8200924b 0x24a606380cb0011 0x158a495c05b0255 0x15c20dbc68b036e) (w 0x21a345c42d084e 0x9ba496c08b02de 0x11620e0c13f0382 0x10a416b492f83ba)))) (q (q (q (w 0x1b42f4493184fe 0xbaa499c0430356 0x110c45742eb86c6 0x1c2e0b0870a926b) (w 0x9ea49bc0fb0011 0x8144614297852e 0x24ee0c181a89273 0x2152317c0690c5d)) (q (w 0x1d44054837906e 0x215607b84be9017 0xefc450c1551141 0xaa61548408927b) (w 0xcbe22d832f0649 0x1bd249fc0590355 0x224440b46f58262 0x1bd60dd86f49123))) (q (q (w 0x9ea4a0c0c1097d 0xc1c18687ad08c2 0x1a6413544618d82 0x250e2f384b08d33) (w 0xf7a4a2c3e910d5 0x12c24a3c1ab05ca 0x12ec1334949896e 0x25360b883d89297)) (q (w 0x105c1f987ad0921 0xfc4433494f8446 0x254e24b857e92a3 0x224a4aac45f0949) (w 0x12c24abc17510d6 0x1c8a4acc4790856 0x7b4095495b860e 0x67409281f483db))))) (q (q (q (q (w 0x215607a8854824b 0x12a4a0c0bd1281 0x12f4131404b8822 0x257e23282f892bb) (w 0x15a4208872b0fca 0x108421685810c46 0x15fe213857f0afa 0x131e0318061098d)) (q (w 0x2142053c0a703c5 0x104421e46238822 0xefc23182968fcb 0x227e183889e852f) (w 0x22124b0c4bd04c9 0x57c41481fd0086 0xb8617081aa910b 0x221a4abc1bf12ad))) (q (q (w 0x258e0a888878086 0x7fa4b2c25d1111 0x11a42c1475d8eba 0x259e06280088b07) (w 0x6aa4b4c655034d 0x5d4381496b82a2 0x1a0618686808e07 0x10fa14bc415052d)) (q (w 0x129a4b6c3e7061a 0x6d44b047278e4e 0x1a06340877a92df 0x15fa3bdc3f504f5) (w 0x17c0cc457f8856 0xee427886c492e3 0x178c318859a89e3 0x18c610582628bc7)))) (q (q (q (w 0x15d62d284250ae9 0x169623684730b59 0x198a0ecc4d903b1 0x17440cc44d98366) (w 0x16c3ab45ad84ca 0x5ec0a581948ba3 0x3bc05a82430402 0x994094812b048e)) (q (w 0x221a4b9c1b3032b 0x5fc07e497582ba 0x25de1f4892081fb 0x600084cb01f1) (w 0x14b207cc1dd0eb9 0x1640a581930356 0x24c0ec44cb835e 0x25e602d850083b3))) (q (q (w 0x14fa4bdc3f3087d 0x133c129497d8eae 0x133e039867884a7 0x16da4bfc7210a8d) (w 0x11ec38e45b784fe 0x260642984f68e3b 0x22024c1c0650ead 0x1d40d64881837a)) (q (w 0x261e20d858c930b 0x16424c4c9790ead 0x106c2b94905920a 0xbb4284498b884a) (w 0x802430c86109fa 0xfb41ee498d82d6 0x26462658756931f 0x264e061820b03e1)))))) (q (q (q (q (q (w 0x45e08b810f0481 0xe124cac2090d51 0x123c2468333053e 0xfcc1f6852e932f) (w 0xfcc0e5843e9333 0x1dd42a3499b8602 0x10842c6499d8a76 0x195c3f8850e933f)) (q (w 0x195c34685128fe3 0x1a361a085168caf 0x25aa4d0c0950001 0x1bfc0d5496b837a) (w 0x267c25849a382a2 0x25540f249a58a5a 0x269e12c80fb021e 0x14b44c4c9890a7d))) (q (q (w 0x48420a80549353 0x79400380ab0312 0x26a24d5c955094e 0x27c07449ad825e) (w 0x182c23281e50e72 0x26be01482230d36 0x26c629c85d109f5 0xd644d689af0289)) (q (w 0x3bc36a853e9367 0x26de22f8746936b 0x21ba370c6e1094d 0x1b82419c9551066) (w 0x1eb4370c189082a 0xde441981e5000e 0x1632419c243135e 0x26ee4cd89b98ffa)))) (q (q (q (w 0x20ce2968833048e 0xf043d684150551 0x117c489874707da 0x512154c3790742) (w 0x26cc4da89ad1066 0x174428148338aba 0x20ce41985868ba3 0x1eb411188fb0921)) (q (w 0x12942328189082a 0x45c11f860f094e 0x88c07449ad84b2 0x2744d9c0990052) (w 0x26d6120860f01fe 0x126c21e49bd86b2 0x20ac102858d091e 0x99413181af036a))) (q (q (w 0x1f1c20249bf848e 0x14b44df89bc8f8f 0x15024dec55d06b2 0x26d43d686e10daa) (w 0x90430780ef047e 0x26d64dd852c8dc3 0x26f4370855d048e 0x1b8641989ad028a)) (q (w 0x1574280897912e5 0x1b8410e812f0a5a 0x7f406d860c9067 0x1bec3e3460d83fe) (w 0x25ce4cd89a48f8f 0x241e1818511d1 0x124c2c586e70f72 0x163c10e863912e6))))) (q (q (q (q (w 0xf0c3e348e983ba 0x25cc249858b0f26 0xe041bc81dd0b1e 0x51410e88e901b6) (w 0x163a419c6e11066 0x774419897388e6 0x1b8410e860d0dc2 0x1b8625e89b08c1b)) (q (w 0x4bc37085d10a81 0x9ec20b84a68ba3 0x124423283f10ef2 0xbe43f446e1891e) (w 0xe041bc87ad0ef2 0x12e42b186e18dc2 0x165a3f4c21d097a 0x1fa42af84bb0dc2))) (q (q (w 0x174612c85d1043a 0x12f425c899b0ac5 0x12ec4cd85968dc3 0x17440a286e10abe) (w 0x19822e8c52d0c1a 0x8142da460d8856 0xe842e885788cc3 0x1b861d085788ba3)) (q (w 0x164429f89930ab9 0x9440a447e98bca 0x6d42eb8265041e 0x7442e887e89067) (w 0x267c208858a8fd3 0x19840ca4993884e 0x124c2c546618366 0x14044bc8660935b)))) (q (q (q (w 0x16c33049b18a5a 0x4bc4d8855c8cc3 0x20cc27282f69377 0x11fc14884d304e6) (w 0xe2c1c684a508ba 0xb4c1d383ab0712 0x16441ad81dd0b4a 0xfd401f86f884e7)) (q (w 0xf1449080890db6 0x269417484110396 0x26e2148c06b0756 0xa44249858b0822) (w 0x91c01486e70012 0x1f42d281db04e6 0x7742c8835b0b1e 0xba43c0407d8a5a))) (q (q (w 0x1022139c3ab134a 0x124c2c58291855a 0x8d4373800904e6 0x149c1ad807d10a2) (w 0x16940ed85910b1e 0x26ec0a2855d03ba 0x1f62e886250fd2 0x14042c6835b0bb9)) (q (w 0xc043a642738b22 0x264c2c6820b05ef 0x10842c8853f0aba 0x198c265812a8717) (w 0x248c4c88266871b 0x164429f855d0416 0x82c2eb447f8bca 0x1744312847e8997))))))) (q (q (q (q (q (q (w 0x139609789b089a7 0xf4c0048185080d 0x81431c81fd0e6a 0x162c18085f105ee) (w 0x109c4c9899f0b12 0x1a0c30743d38856 0x86431c87350012 0x14b4208858d036a)) (q (w 0x1be60ac83c0880f 0xe8431c81fd065e 0x124c2c782190f03 0xf4c203858b0962) (w 0xa42203c52d08da 0x1cd40044291830a 0x1fa614882190c72 0x81417b85d70b19))) (q (q (w 0x162c249858f0f02 0xf4c20384b10fd2 0x157423684e5028a 0x1744312852d0b22) (w 0x1f62c384d300fa 0x15e21e9c3010d21 0x90203ec3a100fa 0x260c2a344079356)) (q (w 0xfcc0e5843a89a7 0x174603e83a289cb 0x10442b947818682 0x1fa6216868b0842) (w 0x13ea419c8610751 0x1a0c393485390a6 0x15ac28082ef0366 0x1c6e1c4871a8e4f)))) (q (q (q (w 0x1392490c1b312e1 0x136427e44e5929e 0x10842b949718aee 0x82c27b4983885a) (w 0xe340f949918a1a 0x26ae1fa843e871b 0x249e10e80c9124d 0x260c2b781cb1289)) (q (w 0x26c6216868b0856 0x26ee2d487630b45 0x26f612181850fb9 0xd5a4dfc1b70331) (w 0xcf439c47318e62 0x16d40f6819a867b 0x270621681ed8366 0x156a4e1c28b06ad))) (q (q (w 0x260a4b8c53b12e2 0x13f40f6868b0f62 0x14b4386853b0ab6 0x5343608504938b) (w 0x5ec0cc819d035e 0xba409480ef0486 0x20cc21689c10752 0x63412946c18a5a)) (q (w 0x1c343608980831b 0x90a129c8530a5a 0x26fa203c259080e 0x8fc336817b0822) (w 0xe242538407134e 0x9644e2842d04a6 0x17441b981450e1a 0x1402129c52d00fa))))) (q (q (q (q (w 0x83c0c644079382 0x6cc2da82650332 0x10b420384f70a92 0x1c3408389710aba) (w 0x94c2968227028a 0x27020c6c5fd00fa 0x17e281856d00be 0x1de41f887af0f11)) (q (w 0x12ec2cb894f094e 0x14b403e837300be 0x51412c85410abe 0x17e3c0818d0af6) (w 0x17c31284d90b31 0x6342af85410a06 0x424094405f8a5a 0x194132877d0213))) (q (q (w 0x88c305418d836a 0x3fc06389b2841f 0xdcc4d7860f0482 0x16343fe855c84a7) (w 0x91c11185f307e6 0x94e09783a304a6 0x12f425c84e50ac5 0x98a129c58704a6)) (q (w 0x6342944407849e 0x63629f85d70416 0x129c25183070cd1 0x3fa251c4110fca) (w 0x13660c482431032 0xcc25f84070985 0x7c405e80c109b2 0x6c4251866d03a2)))) (q (q (q (w 0x82c2378267035e 0x14fc29685270b22 0x1574296818d0b1a 0x18c429f418d8c4a) (w 0x634123855d0b22 0x24242c3818d8c4a 0x17c09782530746 0x17ca02fc07d0a5a)) (q (w 0xe8c0668253931a 0x101e02f821d00fa 0x652251c81d0401 0x1940cac267040a) (w 0x9940328108897f 0x13bc0bd88388213 0x139c42844c391da 0x10ac3f4856f094e))) (q (q (w 0x33426144d98d16 0x13960d985008987 0x17c296870d032a 0x65603e84070c4a) (w 0x129415c84df0e61 0xea41d5838906b2 0x14ac27d82ef0bf2 0x1c340ca855f0ab6)) (q (w 0x14b403e8227028a 0x174406684070c4a 0x77415c419580be 0x5ac3de42b9819a) (w 0x163410c82010a7a 0x12fe25f81af036a 0x9ec145833106ad 0x10fc2e1830d01d2)))))) (q (q (q (q (q (w 0x1b9c100879302d6 0x16343b980290432 0x149c08481af036a 0x33415c84bf0712) (w 0x1f4484852d0213 0x17c2e884070c4a 0x17e2ae8195025e 0x1f611189990921)) (q (w 0x1caa0cac9a90af1 0x264c4cf85890602 0x30c36443318856 0x15e42a8853f0a4e) (w 0x17c0ca812f080f 0x137e4958500897f 0xf943c7895f0be1 0x4ac05a84a28a53))) (q (q (w 0x14ae02f85508947 0x10ac4cf83e50b11 0x141429485068a7b 0x14f424845298a12) (w 0x5642c4453d843a 0x14f406d82010856 0x14b229ec21d0a5a 0x87425145d192f2)) (q (w 0x14b429e85d109ca 0xcc4296453d897e 0x17464cd858c8663 0x17e6293824d1369) (w 0x14f6295853d025e 0xe8a334c70d0945 0x16c251453d8a7a 0x56410c88ae8947)))) (q (q (q (w 0x267c2c4858b0096 0x12fc025c4270856 0x12c225fc05f0a5a 0x129c20886c18676) (w 0x11b412389050712 0x17742c682650b22 0x13942c8850106b6 0x1a9e353852689cb)) (q (w 0x104419d82330b15 0x163412680f3087a 0x6d40d785271056 0x12fc272812f0d4e) (w 0x17c2bc852d0a56 0x1ffa079c5870a7a 0x662119c12910aa 0xe8a114c1290452))) (q (q (w 0x59421d40f381e6 0x15742fe80f2897f 0x139647588ae81e7 0x10243f287891045) (w 0x12f44e0452b8822 0x1a9e21689088a7b 0x1c3429d81ed09f9 0x14fa0f6c4bd0742)) (q (w 0x1a9c0f685010a7a 0x94a0f6c3a10e1a 0x7b4129c0cd043a 0xd841c741ed8a5a) (w 0x52c102820086c3 0x1cec15d83608a7b 0x12f403f82eb0752 0x1fe0d9859105de))))) (q (q (q (q (w 0xaee0cd853d04cd 0x7b4484807f0a01 0x41c29683a10e1a 0xd862c380f3028a) (w 0x242229ec3a11361 0x1544353c90f00ca 0x4bc079805f0a5a 0x124202fc55d06c2)) (q (w 0x30c29f40f387ca 0x6cc4b043618af2 0x198625e86608e63 0x19843bec36109bd) (w 0x25f2330c5010a5a 0x201c497478180b6 0x1f23dec45f0c16 0x1ffe25e83a706b2))) (q (q (w 0x1f429883810df5 0x129c25284651336 0x1f63ff838904b2 0x211a298c4bd0bad) (w 0x24c01b47ff9342 0x12f413286d503ea 0x5342988207036a 0x1d5c29f80630ba2)) (q (w 0xd643ec40378a7e 0x49a403c5890127 0x18c03088070ffe 0x14b429f8107044e) (w 0x14b401b853f0eae 0x15e403e884906c2 0x5241288264806f 0x81c36a80f1098e)))) (q (q (q (w 0x149c0da84bd0a62 0x1d5c29f85d10a5a 0x15e429f8661006e 0x1f625e838c806f) (w 0xbda078c4bd08fd 0x3c42bc42078822 0x17fa01bc3a3006e 0x1de2078c21d0c72)) (q (w 0x1ac08f892d05fe 0x249c0788009009a 0x3c610e863904b2 0x225a17bc3310cc1) (w 0x124c2c7433192e6 0x1eb43dc438d8b16 0xa4420684150786 0x18e407f80470092))) (q (q (w 0xe34198447f843a 0x1eb4474447f88fe 0xa440c28415048a 0x249c10e86390012) (w 0x11fc19884ab071a 0xbdc3de8579097a 0x17c10e863901e2 0x1802078c0370cc2)) (q (w 0xc0404342f78dce 0x964026806b137a 0x1b9c0ee81db0012 0xbdc12c82410052) (w 0xcc600188e285ef 0x8dc1e1840d0fb9 0x5940b881fd07ba 0x21c042830105ba))))))))) (q (q (q (q (q (q (q (q (w 0xec02480f90052 0x18e407f806b008e 0x3c417b821901de 0x12602f8661006e) (w 0x3ac07183370e71 0x3e601180c90e6a 0x1e8419786d90df1 0xba4417423783ba)) (q (w 0x16441ad83ab134a 0xcde1c685a5097a 0x90c23fc2471371 0xcdc14881850822) (w 0x1ac11b80290af2 0x14b431c80f90012 0x12410c82f7097a 0xdc330805f01e2))) (q (q (w 0x1408240378746 0x1ac49640498006 0x4443d6810505f6 0xa407180eb0156) (w 0x65411180490c0e 0x123c23288fa80d7 0x24b2078c7ad0922 0x3e60788051102a)) (q (w 0x1eb43bc80510235 0x2ac01480ed0702 0x119424740f981f2 0xbfc17d827b0f5a) (w 0x654035822301f2 0x1ae01b805f0746 0x3c207cc0a30bb1 0x5ac45740f1843a)))) (q (q (q (w 0x1d720cac4910c16 0x3bc0ca82a903ce 0x87407c8105008e 0x80446581e681f3) (w 0x13c08d80d903fe 0x8740ca86e70012 0x5a4071404f8732 0x13c05580c50402)) (q (w 0xe8c10e80f101f2 0x13e035803700be 0x149a02fc1690401 0x1cc4280406b849a) (w 0x1ae296855100d6 0x12f403585f90aa1 0x13e01b804f0746 0x64c0c881d30249))) (q (q (w 0x4ac093806300c2 0x1f2035c1b10186 0x1564061807d8416 0xe2c4c440f18a6e) (w 0x164207cc52d0af2 0x14fc03584bd0cc6 0x15e429680f101f2 0x1f42bb406b8bce)) (q (w 0x1ac1d1407d9086 0x1ac025852c80d7 0x169a025c037009e 0x11b444b406b8a6a) (w 0x3e6116812681e3 0x3e405f84c70251 0x92c124822d0292 0x14b425e80f104ca))))) (q (q (q (q (w 0x16343f286c0817f 0x2fc0d781b51056 0x1644236852d097a 0x13c2bc804b0aa2) (w 0x17ca01bc3a3006e 0x15bc4c183e50446 0xe84296842d0856 0x10b41d084d88097)) (q (w 0x13e25e86830a5a 0x13c0d989b109f9 0xe84296842d0096 0x242401b404b806e) (w 0x4a407785ac809f 0x2fe2968065097a 0x11d42c484610b1d 0x1634280889708f2))) (q (q (w 0x6d40d7804b0a7e 0x12c02780bf0366 0x10444ad40f18a5a 0xf941c683c30fca) (w 0xdcc1d085f30c16 0x6bc2c685010446 0x13c05f81b3036a 0x3c429680370096)) (q (w 0x9ea027c03704a6 0x13c2c840bf80f6 0x3c61058318809f 0x162401988710d01) (w 0x674083814d0002 0x3bc121817b031a 0x91c05e80c10252 0xe8425e826300fa)))) (q (q (q (w 0x14fc2968065044e 0x25b43c686808003 0x6cc000850080fb 0x11bc07881b50b1a) (w 0x14b4484853f0416 0xdc025804f08fa 0x3e6311838c8003 0x67408dc14b0dc9)) (q (w 0x4a4077824302f6 0x14b4066824700ca 0x11a415c858e824b 0x12c0278001112e) (w 0x130c07c4149806e 0x104439340f98a5a 0xae412c838d0212 0xe842c6814901f2))) (q (q (w 0x4943fe806508fa 0x12c02789090002 0x629684bd006e 0x10b42bb853d03d9) (w 0x8ca025c3a10a5a 0x19442182290182 0x1544296804f8492 0x1e8c2f940f99212)) (q (w 0x25642c6858907ca 0x12f429680f90ffa 0x1254107858e81f3 0xdcc2a8853f01f2) (w 0x12e025859104a6 0xda07cc3730f85 0x98a025c0010096 0x14fc216820b009e)))))) (q (q (q (q (q (w 0x14b425e85511212 0x4262168896809f 0x496032842d0451 0x6bc0da807d0b19) (w 0x16242c7807b024a 0x1404084846b08d2 0x91c126807f0a4e 0x1ee484806508fa)) (q (w 0x11ac2c482050f25 0x98c06689090212 0x14b425e855100f6 0xdc000804b009e) (w 0x1f608d822a80f7 0x1fe0cc822f0251 0xc1c05f4109895a 0x1f943c485010d4e))) (q (q (w 0x104408481af0366 0x19403e87fd0b1a 0x154424a89090b1e 0x13c066807b0676) (w 0x12f401b80010096 0x132a000c5870a5a 0x1dbc1204037896e 0x13e0e589768097)) (q (w 0x240203dc4bb0ff9 0x59c1ec407d877e 0x56c41840bf82ea 0x16942c185848213) (w 0x4960ee866c8237 0x232202fc05f01d5 0xd6c24241498446 0x63623d85b682b7)))) (q (q (q (w 0x167a0c8c0ad01d9 0x67631b857d08e6 0x29e22a80a708ad 0x244a03ec6e700f9) (w 0x1ddc39141b187e6 0x86402f41d38822 0x6000855c80bf 0x12320f3c31d09b9)) (q (w 0x1d2448041ed889e 0x8a625c858c841f 0x9ba115c4b50b21 0x87c361422f838e) (w 0x87c44a423384b6 0x92610f889c846f 0x12c2125c065121d 0x92c2b542538a86))) (q (q (w 0x14fa148c5510497 0xd5a154c59108de 0x1b7400042b986b2 0x1bb4386890e85ef) (w 0x429682f70aa2 0x4c4148852c85ef 0x410f800105ee 0x4c412480008263)) (q (w 0x4c412b80008493 0x3bc3f783fa85ef 0x1c344c182fb8252 0x1d1417b826b035e) (w 0x14b40988249043e 0x240c10041318002 0x1bb41d084068493 0xbde0988001043e))))) (q (q (q (q (w 0x1c08c80d701d1 0x118c0c3866f0006 0xb6c17c83c30812 0x21ac3f288cf02ee) (w 0xe842088383128a 0xeac17a85008233 0xbee4bc82fa85eb 0x8a611482f50b19)) (q (w 0x6bc17d42f586b2 0x87c29682f7112a 0x14a217bc0010e8a 0x87c1d0857f0f02) (w 0x109c21584210e8a 0x46413542fb8a5a 0x267c10f81c9112a 0xbec29684270b16))) (q (q (w 0x466000813105ee 0xbde120860f01fd 0x1bb42a88979121d 0x7242968215112a) (w 0xbee00087450232 0x80217ac2f50329 0x5c40b288a501b6 0xbd412b889504da)) (q (w 0x1d141398745042a 0x15e417d80010232 0x62c381310742 0x36e2a884950b1d) (w 0x244208cc7bf0e01 0x2e410084ff0296 0x6bc1d084df016a 0x4c425184f28263)))) (q (q (q (w 0x1e9413681af026a 0xe940c78001042e 0x4d4117413184b6 0x1602117c25b042b) (w 0x8bc27f85dd0cf6 0x85405c84de845f 0x85412d822e842b 0x63c00088a704b6)) (q (w 0x40988519074a 0x4c61d083a5031e 0x5641f68913115d 0x8be47c826c842b) (w 0x9ce29386c90aa1 0x9cc17ac0b90a31 0x8bc13542fb8af2 0xbec12b8213045f))) (q (q (w 0x41d08131074a 0x1622098c3a5031e 0x10ac4cf89930f2e 0x9ac0e6814085f7) (w 0xbec09842ff84da 0xbee109826c8263 0x1da2098c1310ab9 0xd942bb431d80ca)) (q (w 0x1dd42c643378a2a 0x63c000822e8707 0xa42117c213074a 0x15ba117c22f04ae) (w 0x1fa4215842d0f2e 0xd942ac42919306 0x14341b284f28717 0xe9c1d4833705de))))))) (q (q (q (q (q (q (w 0x4d40d7866888c3 0x96c109826d04d6 0x4c42ae8291045e 0x8be1c585108263) (w 0x1632148c9090ad1 0xbb42dd438b8e42 0xe941d383a9066e 0x15e423b858888fb)) (q (w 0x128e1ae851c892b 0x15dc2b984e30add 0x1c842b144c38a2a 0x132e12d87ce898f) (w 0xe1226cc25f0261 0x244c305833507ee 0x14a6421856a87ef 0x13ba298c411119d))) (q (q (w 0x11ac2ac4535802a 0x11a4286453d8aaa 0x11a42d545558a16 0x61420645698b52) (w 0x15fe4a9854e8afb 0x117c305834908a9 0x161636485268b07 0x16022cfc1591299)) (q (w 0x16022d2c52106ba 0x14622d6c59d08ee 0x11ac2d345b786ba 0x6de0c781b68ba3) (w 0x4622ecc1eb0d19 0x27c46d411987da 0x17fe23d89228bf3 0x632300c46d0c7d)))) (q (q (q (w 0x11bc321418d8852 0x188e13b89508c0f 0x24820cac21b0329 0x86c10a4637885a) (w 0x18fe25a8482842b 0x198a175c4b505d5 0x9dc4464643896e 0x13fc236850c8cc3)) (q (w 0x198e0e388aa89ff 0x1442334c2130491 0x162228fc51f092e 0x544308468184fe) (w 0x1a9e0ed80088d1b 0x153e2a7835b0aa5 0x13d42ce84290ae5 0x1624211858a89eb))) (q (q (w 0x1b0e3ba854c8d83 0x1b2610981bb1109 0x15ba215c42b0b11 0xd6c2cb46d9884a) (w 0x156236ec5ab0b02 0x125c2ca454f8a9e 0x95c17d44978aa6 0x16561dd85cc85f7)) (q (w 0x173606a809d1179 0x230a372c0691275 0x84427146ed8422 0x76c2e387b48df3) (w 0x54442f87a08b8f 0x7740bf82450082 0x2ac09780e28e4f 0xc8619084588e63))))) (q (q (q (q (w 0x99a39cc0cf0f69 0x10c625883ab0862 0x23623aec1bf11ad 0xa64074476f837e) (w 0x1b642cd4295852a 0xfd401682a28533 0x108c21485708db3 0x51c48d42998532)) (q (w 0x28e05180a48847 0x6aa052c31f03cd 0x105439441e782da 0x14cc3b2431f84ea) (w 0xc8623183208a67 0x77c394c32308b5 0x1dde3f882668ecb 0x14e23c0c4110e45))) (q (q (w 0x107c2d147a58cae 0x17428047bd9316 0x15ba3dfc56b0256 0x1cf22b7c57708d6) (w 0x1f3e2c3855d10ca 0x1fbe2a087510b31 0x14643fec0b70da5 0x13f23ffc53f0a02)) (q (w 0x18da403c571123e 0x18de2ae850102fa 0x20562c584250ad5 0x172a0bec17d0ff1) (w 0xb1427645cb80da 0x156c214856089db 0x70c403852c903b 0x206a403c1af039a)))) (q (q (q (w 0x27c4e1481b858a 0xfcc3db4823800a 0x159c23585609057 0x262c3de8570905f) (w 0x1ef6363850c8ae3 0x1632235c46b0b39 0x166a2cec56b05da 0xe2c2c3459b8ba2)) (q (w 0x20c606689068ba3 0x16aa41cc39d0002 0x6f4042446b88d6 0x2ac06380e490a7) (w 0x225c41c82a890ab 0x149c12687430a32 0x161c2c882270676 0x9362c58425073a))) (q (q (w 0x23c48e804d0011 0x71409788550f4e 0x163428080010056 0xba417682ef10ca) (w 0x16441138919074e 0x1de4026c39d0b0e 0x18942b5855d049a 0x1e22126c389073a)) (q (w 0x1e441cd44258822 0x139e27383bf0596 0x1f323c4c39d0b0d 0x259434847cd84ea) (w 0x15ac1c588558822 0xe943e682270712 0x16340e2842490bf 0x417782ed0a02)))))) (q (q (q (q (q (w 0xe9431287cf0752 0xe641cb827b0ad6 0x9341c4878910be 0x12e425e8562849b) (w 0x9363e1824c85db 0x15da115c22b0b0d 0x1e9a177c56d096a 0x78c04f835707aa)) (q (w 0x13b41cd86a50642 0x14b21cbc39d0386 0x92e11383970496 0xf04413882308b5) (w 0xe743e682270496 0x70c00087fe8497 0xe6c27681cd100e 0xe74126824b065a))) (q (q (w 0xc8441181e28497 0x139c40d839b065a 0xe743e682270496 0xe5e2e8856a8497) (w 0x92e125839d0712 0x27c3cb849908b1 0xd5c1ee801b01a6 0xe7400083e70502)) (q (w 0x1de425a804c87ab 0xe242b585910b0e 0x1092026c24b073a 0x1de41cb83e78392) (w 0x9341c4824b009a 0x1b241e0404d873a 0x70c276839b0d4a 0x13642c3424b873a)))) (q (q (q (w 0xe7412584ed8a5a 0x80405a85848497 0x734435821302d6 0x1044348839b0cc2) (w 0x7361ce824b1036 0xe5a125c47d0b0d 0xe741268389039a 0x96c33d41cd809a)) (q (w 0x11f612681cd009a 0x92a1f3c3e70ef1 0x1dc423e824b8966 0xe7402681cd04b6) (w 0x1363e1824d0712 0x156a0e6c36b0c09 0x206c17e424d8e7a 0x161c25a871a86d7))) (q (q (w 0x11f602681cd0b22 0xe241ac85fd074d 0x13423e836d0b0e 0x161435f838a8b0b) (w 0xdb41c4856b0b0e 0x662026c04d08fa 0x13da1c5c70d036e 0x14e223ec505029a)) (q (w 0x161642685610cb6 0x93232dc0fd0fc1 0x2002126c56d066e 0x17a4368467b82c2) (w 0x58c06884ee8d4b 0x1f1402389368da3 0x183429c471b91da 0x140a306c84d0ac2))))) (q (q (q (q (w 0x140e2a0851b0ffa 0x13ba130c7f104c1 0x1cf6497815906a6 0xf7a3b8c155131d) (w 0x196a3c4c28702c2 0x14523cbc0fd126e 0x14823e7c53b10f6 0x213a3f0c547108a)) (q (w 0x1ff613181af048e 0xcb61968339125d 0x1a6a3ffc3a70ad9 0x1c842ab43398672) (w 0x201e02685509003 0x156425a86550849 0x1ab43bc46558aa6 0x217e02185e89047))) (q (q (w 0x99c0d783e90ddd 0x16442ae85870416 0xe5c1ce86250712 0x1bbe29f839d0712) (w 0xe6c16287cd0fb5 0xe7437783c10f22 0xe5e1c4839d072e 0x1662273c39d09cd)) (q (w 0x150201bc0370e42 0x71437246ef92fe 0x1a4430a8661055e 0x11404241c58822) (w 0x50c0bb82af007e 0x8d4000886b0812 0x198419081c50396 0x206c34888890736)))) (q (q (q (w 0x99a01fc7cd0822 0x16440c0820b0ffa 0x14b401b858c810b 0x1bbc3128389010a) (w 0x201c1c4856b007e 0x131a01bc39d072e 0x157c2ad8389007e 0xe741cb8807006e)) (q (w 0x1e241f788f0806f 0xfe12c879702c2 0x161a042c8450a35 0x10fc17481c58752) (w 0x17441c483f5037e 0xe543bc856b0c4a 0x1462157c389006e 0x9341cbc53f108a))) (q (q (w 0xe24157852d0002 0x15b201bc037072a 0x1ae448a424d8986 0x1b1c27b42af84ae) (w 0xbbc19b87fe87df 0x12d429244c38ada 0x18a433a8085098f 0x15ac03282d68ab7)) (q (w 0x9f40d5852d0d16 0x1e2c1ee82e90106 0x50413483e902ce 0x95c0ea825705fe) (w 0xdc1c4824b073a 0x92a134c39d100e 0x1e441cd82c50fb6 0x1f341c482690782)))))))) (q (q (q (q (q (q (q (w 0x6ec11b424b873a 0x201c01b824b0002 0xe240e2424b873a 0x131c28d4269873a) (w 0xba413486290cea 0x45c1fa81d1087e 0x70c2a1820504de 0x1de41ce803f0c36)) (q (w 0x201c01b82570496 0xf540e4863a807f 0x70e3c2811708a6 0x10fc174855b0389) (w 0x72444a820507ea 0x70c0e885430986 0xfc29681d5022e 0x92c3bc839d0712))) (q (q (w 0xfe403803704ae 0x4d426184610a05 0xe2401f84b303aa 0xdc12b824b073a) (w 0x201c12586e9100e 0x2224348403f806e 0x6ec42741c38822 0x270a0e2c2570302)) (q (w 0xe1c19883230bf2 0x95c1908241055e 0xb2c18880888497 0x3fc01d84090082) (w 0x1f3412b83fb11ca 0x113c200891684d3 0xafc165840485ff 0x9a2188c7910736)))) (q (q (q (w 0x5040e3889502e6 0x92c0f081d505fe 0xe7418887cd04ae 0x139c0e181c50002) (w 0x201c01b82570f9a 0x752125c03f073a 0x8208bc257022e 0xd1c1a982a302d6)) (q (w 0xbfc391849908aa 0x4d41fd831700f2 0x7541418027021e 0xe641ce81170bd2) (w 0x95c3cd83e70ef2 0xdc01f824b038a 0xccc19c4027900e 0xfe1768832806f))) (q (q (w 0x43e1f988991225 0x5cc047803f0b0d 0x50c1f6891302da 0x1a6c1a384550782) (w 0x127c16282cd021e 0xe2401b88350736 0x1a6a01bc39d08be 0x9c22f803706e6)) (q (w 0x1a6c1a385f4806f 0x127c15f8409046a 0xe7422f88350736 0x117c40380370e3e) (w 0xd9c34d4037804e 0x201c01b89170596 0x117c411802708be 0x19f44764027804e))))) (q (q (q (q (w 0x1d94366849d0f8a 0x1f1402388ec806f 0x1c9c3ac84ee807f 0x127439e410f82be) (w 0x3fa08bc1dd0c1e 0x45c352874f019e 0xda067c6d1021e 0x9c40380cf0782)) (q (w 0xfc4368188806f 0xdc12c871b11da 0xde013880703ba 0xe243e688551001) (w 0xe742a9854d006e 0x114c1ab40cf809a 0x84428880cd11be 0xdac3c38723040a))) (q (q (w 0x156401384110caa 0x1de4400804d073a 0xe742a980cf0732 0x1341c4854d0a96) (w 0x1d6435140cd806e 0xb2c15f8409030a 0xe74013832d0736 0x1c6c06886ea819f)) (q (w 0xdc06680cf04b2 0x8bc1d340cd804e 0x12d4098852d1062 0x97c1c4839d0aa6) (w 0x13401380cd0ab2 0x1c6c0688668821f 0x43c12b8037019e 0x208a01bc027019a)))) (q (q (q (w 0x97441a40cd88be 0x3341ce869b0666 0x7fa066c03708be 0x24bc10d860b0692) (w 0xf02067c45f03ba 0x6ec2c187590bd6 0x1364296888b0d92 0x7341b385530596)) (q (w 0x33c06682170e6e 0x134013803708be 0x54442d8200804f 0x2400a81ac806f) (w 0x23f2026c1db03f6 0xfc43d740cd802a 0x43e1bd80cf8c46 0x1c5c20b876704f5))) (q (q (w 0x1a5420b8716822f 0xc22087c10f022e 0x79c29641178ed6 0x43e08b810e8287) (w 0xd0a08bc78d0e21 0x13e429b41cd8a2e 0x92e13e8344842f 0x45a134c14d03e9)) (q (w 0x4aa15fc45f0bf6 0x1a5406742c5816a 0x1542067c3930c0a 0x5ac0d342cb921e) (w 0xbb61818612859b 0xf1217fc0590255 0x20a40b687030d1a 0xcb60b688b08623)))))) (q (q (q (q (q (w 0x256193809509b9 0x24401c800f0c89 0x4ac094819b0332 0x3e133826503d2) (w 0x3a01cc4650e1d 0x1b141dc409180ca 0xf0a0f4c13b0333 0x108435e4327928a)) (q (w 0x7f402682008663 0x173a19cc18102a2 0x5fc01b434982ba 0x26140398008806f) (w 0x76c04e824486d7 0xf560af83de8737 0x50a1f3c1310abd 0x5220a1c05900ca))) (q (q (w 0xc0c3ed43fb8f5a 0x1eea210c27504f2 0x43c2c844618ef6 0x157425d858d096e) (w 0x119424544998bfa 0x1a8217cc43705f2 0x190c286443787e6 0x12763f887a48917)) (q (w 0x75a24fc3930ee5 0xc2439544b78412 0x131e1f287088987 0xf1226ec7a90485) (w 0xfcc31087010f62 0xe601c84c289cf 0x10de1f984370921 0x146a261c4990961)))) (q (q (q (w 0x12642af8541124a 0x140e208888889f3 0xaf620282bd0e45 0xf5a288c21b12c5) (w 0x21f21ebc7090526 0xaac2044537827e 0x153607d832e8a97 0x228a2adc39f0ad5)) (q (w 0xc7c34a4583906e 0xed61da8490863f 0x174613185ed0d61 0x10f218fc31f091d) (w 0x50c09545ed8602 0x95612a82428287 0xe122fdc0190511 0xfb431045fd8002))) (q (q (w 0x185609e80008c27 0x186e0aa894d102d 0x4aa305c7ad0c15 0x1642e746238a2e) (w 0x5844c246258252 0x18a6077875282c3 0x6ac21f82df07b5 0xb7e0df83e902aa)) (q (w 0x6ac1ed82930bf5 0x190e1f48155101a 0x129c42885af09cd 0xf0c1f485f10822) (w 0x82c35d44e7878a 0x11641b4885c8c8b 0x227c21f43698d0e 0x116c05183248cab))))) (q (q (q (q (w 0x6ac35a85fa8147 0x4b2192c8bb0c4e 0x97c261412d86c2 0x19a612d81d48cc3) (w 0x8f233ec3bf101d 0x84c443419f833e 0x25a211ec1510376 0x22cc0a882050932)) (q (w 0x1d8a346c23d0ac6 0x1a340c085a30ae2 0x242d481e700ea 0x8f424c803703b6) (w 0x54427785691166 0x54410188b30436 0x2d417f81e6806f 0x7f40fcc03703f2))) (q (q (w 0x9942b1468d82a2 0x69c0d781bb0932 0xdc123868d03f6 0x6b4020804c8d1b) (w 0x8fc121804d83f6 0x1a4601b868d8d1a 0x7e447f85e30961 0x1a4424c82350302)) (q (w 0x1f8c1e086b28d43 0x5fc0c087a102be 0x15a431a86a08d4b 0x7e435285a90926) (w 0x1a440c085a3006e 0x68c0d088868c6b 0x18d634881f90c6a 0x5fc0fc81a31041)))) (q (q (q (w 0x178c26146a1806e 0x15a40d581bb0b3e 0x1a942d48493078a 0x6042d1803703f2) (w 0x130a350c6910d42 0x5742f18009033e 0x5fc31a86a102be 0x1a942d484930ad2)) (q (w 0x6042d1803703f2 0xe6c004419f8d22 0x7e401b88ef0d4a 0x20922d1c9bb0ad3) (w 0x57c1ef81fd050a 0xf142d185710bc6 0x168e01b856903f2 0x6041cd80cd0011))) (q (q (w 0x12642d140cd806e 0x1d642c08473019a 0x3362b485a9006e 0x7e401b882511a9) (w 0x136c11a81a48ad3 0x6c00a81fd0376 0x67c0fc80370ad2 0x124c1de40cd819a)) (q (w 0x3340bf868c833f 0xd841a24037806e 0x10c4ba8008819b 0x12643418608834b) (w 0x76c0d281af09f6 0x1d8a0fcc15103fa 0x177c28385e3033a 0x2400e80d10672))))))) (q (q (q (q (q (q (w 0x6940df817103f2 0x1e8410081db0a16 0x6960a8849903fa 0xa6428585550ec5) (w 0x220c03a84ef0622 0x17320fcc5070932 0x2439c87b50ca2 0x79c0bf818103f2)) (q (w 0x86442d821b02da 0x69424c84fb040a 0x1ec20d2c151047a 0x11c42c741f985fa) (w 0xab40c1840c8623 0x49c11686a88673 0x17c21dec0b70412 0x1462249c7e502e2))) (q (q (w 0x12a404844db90f6 0x6a40b285ce8123 0x210c29645558302 0x160602c85548ad3) (w 0x216c0b2804d0401 0x8fc40188e703ca 0x36c1c681811032 0x205c1e18874809b)) (q (w 0x6040de807100d2 0x1fdc2c640718aaa 0x12a40d3816b10d6 0x91c0e2855d0302) (w 0xe3402680710a02 0x134123864d01b6 0xe340e2855d0952 0x84c3d9404d81b6)))) (q (q (q (w 0x16322d1c0db04ae 0x5d443585cd9186 0x39a2efc20502da 0x14fa040c0e90102) (w 0xdf43e445f18416 0xc9c332437786ee 0xc9e0d781b50b1a 0x19622ebc4a90bad)) (q (w 0x11160f884a9088a 0x210c30389090af1 0x100405f8589029a 0x2dc110859110a2) (w 0x146412b804d0a5a 0x14fc1c680db043e 0x11142bc42138426 0x83409580651212))) (q (q (w 0x14b42c784ab016e 0x16cc2804445809a 0x12b422285190272 0x6bc0bd804d0a5a) (w 0x95c109826d112a 0x146209cc53f01b6 0x1df449585f3016e 0x14b40b881c70a02)) (q (w 0x36c1098895009a 0x4e609c85910a7e 0x140449580b50491 0x4e426c8587027e) (w 0x134296821304da 0x137409cc0db04ae 0x14b402d80db04ae 0x168a109c501009a))))) (q (q (q (q (w 0x71c10941398272 0x4e606d8139112a 0x1464071813b0001 0x14b42c681cf10f6) (w 0x4e42ae853f009a 0xaf42d782f8839f 0x129c24984e710a2 0x26c0b781cf0822)) (q (w 0x36c1c681e50bf2 0xe8436a8578839f 0x7943fc856a83cb 0x14fc026852d095a) (w 0x73c12080ef035e 0x5b406d87b302f6 0x2462568090839f 0x12a40d78683039d))) (q (q (w 0x20e7c1390aba 0x11240c6856b073e 0x17cc2bc836103ea 0x163439985190446) (w 0xe3425584a910d6 0x5340e781390aba 0x163c29f804d0a5a 0x12ac05b864a831b)) (q (w 0x7d422483cc83cb 0x7d60a684ab095a 0x7d41b0839d0001 0x6341f081e50a32) (w 0x14b40a681390aba 0x5362c7853f009a 0x1c8a0c6c4a90b69 0x10443f283070bda)))) (q (q (q (w 0x82c0c685010b9a 0xf1c1e1814d0b22 0x1574026852d071a 0x5360e7853f0272) (w 0x134296800109b5 0x4e41d2853f0aba 0x7961b08842831b 0x134296839d0ab6)) (q (w 0x16320c6c18d0b0e 0x5342c4818d128a 0x2420a6c1cf071a 0xe042fe4091836a) (w 0x1341bc837f06e6 0x73e0268000831b 0x14b41cf80910ad5 0x4e42ae81cf009a))) (q (q (w 0x7d43d8858c83eb 0x9920c6c38d031a 0x21440c28247064e 0xf0c31c87490012) (w 0x1574026852d0952 0x36c0c682190272 0x7d61c68411029a 0x73c24f839f0f01)) (q (w 0x6360c6838d03ea 0x5ec20682a505b1 0xe7403285791076 0x83a0e7c58d0ab6) (w 0x16220fac14d0432 0xe7c1ce81f5039e 0x14b409c855d031a 0x134000838d009a)))))) (q (q (q (q (q (w 0x156c05a8842831b 0x6341e1877f0002 0x6360a6804d0a5a 0x14b409c80910ab9) (w 0x177c3c94091809a 0xab42be81cf8786 0x36c0a6804d0a5a 0x7d61c681390aba)) (q (w 0x8040ed81570011 0x1642107c21b0dfa 0x36c0a6820f0dda 0x4e42ae818d0a32) (w 0x15ac0fa804d0a5a 0x2941a140db8122 0x1aac1d582b705e6 0xd7405a84ab0952))) (q (q (w 0x18c030839f0b0e 0x242405a85790256 0x163c048856b01b6 0x63428c804d0a5a) (w 0x14041e9856a80c3 0x134296805b00ca 0xe34030858d0822 0xaf2048c2c500c7)) (q (w 0x14b41d08493039e 0x4e42ae814d009a 0xe34030858d0822 0x1da42bc404d8122) (w 0x63428c8063009a 0x18625d87f6809b 0x18e1a6829d0bf9 0x178c048c04d0961)))) (q (q (q (w 0x167c24c81bf033a 0x173c4ba8633078a 0x34446381fb03ba 0x14b2052c1f70d4e) (w 0x126438a40db89be 0x36c0e381cb0273 0x67414f8179009a 0x636386812a829b)) (q (w 0x77414f83dd0299 0x4406881fb016a 0x1a9c0fb80a5003a 0xed20a6c1f711ee) (w 0x73e12b889502e2 0x29405a85690ab5 0x10dc23f84a683eb 0xac41608279070a))) (q (q (w 0x4c41c482e905ce 0x231c2c383a70756 0x7dc064814d003a 0x1a9c06881f50746) (w 0x20ac35e85a4841f 0x134485819d0262 0x18b42c9413186b2 0x123c22e844b0262)) (q (w 0x7d40e8820f06b2 0x3440ce81f70192 0x4c60ee804d0d4e 0x126444a81c701b5) (w 0x83e05281f7016a 0x77410781310b1d 0x163435e855c8263 0x23d4232866f0d0e))))) (q (q (q (q (w 0xf0c0fb814d0f8e 0x7740268131033a 0x7d435380d10746 0x14bc20981f8829b) (w 0x7741e180a5029a 0x1a9c06883a30262 0x263c052852d03ea 0x296353801d03f6)) (q (w 0x672048c4990121 0x1412098c82b069a 0x16c283850b033e 0x11020a6c1cb0256) (w 0x1a4c0188417060e 0xc60bc82a101ba 0x6fc29681310299 0x20ac246845d0062))) (q (q (w 0x2d40ee81d107e6 0x7dc052800303f6 0x7ec0ee83c5107e 0xaac17e80f28063) (w 0x199420884090786 0x2940ee8031030a 0x1eb406a403183ee 0x9e403140dd86ce)) (q (w 0x3ce371858880c7 0x17f44cb82790ed9 0x7ec0d64131890e 0x2d417f80a502fe) (w 0x9d4031414d8a5a 0x1622031c00301ba 0x126402684b10622 0x7743dc8171112a)))) (q (q (q (w 0x1244018814d1306 0x5340c7806303ee 0xf7a018c1db014a 0x23442cb406386aa) (w 0xe8406a40dd90c2 0xc30480d58002 0x7ec0528031073e 0x133c06a414d83b6)) (q (w 0xe7c001814d046a 0xc60ed80a50062 0x22052c19d0985 0xe84013414d8bf2) (w 0x67e43288c0804f 0x76e2ab822f0d85 0x123a0fac23d09d9 0x113c10141f7889e))) (q (q (w 0x7ee19b83aa83f3 0xa32107c6950921 0x59c1354213869e 0x8f62ad81f4845f) (w 0x13ba018c0310401 0x14d2124c01f003a 0x1bb42bb4017802e 0xa763bd8866851b)) (q (w 0x18c2018c03103f9 0x86c01842ab8952 0x1e8c3d0415782ae 0xd4c19742c182b2) (w 0x53216cc3c10d66 0x6241cd403f807e 0x1acc1e0800902be 0x1e820a6c38d0fc6)))))))))) (q (q (q (q (q (w 0x1c16c838d02b2 0x23bc3d081ff029a 0x98c2ae414d871a 0xb6612b81ff8952) (w 0xe3447682f3848e 0xcba17cc14d040a 0x5340c4816d0fd6 0xe3400b80050006)) (q (w 0xb6200bc2f901a2 0x5c01f8247040a 0xe34351814d071a 0x2e42558342802f) (w 0x5e00b833a807f 0x1152068c1f50931 0x9c466414d88be 0xbe620f886885b3))) (q (q (w 0x212a06ac39f01a9 0x12e41d542ff89ea 0xc462398344860f 0xdda134c47904d1) (w 0x260c1c5432786fe 0xdce13b86d8869f 0x190a066c3410199 0x12f42184377837e)) (q (w 0xe2e40e858486f3 0x97e12f849904c9 0xdca00ec01d0425 0x11cc0664213861a) (w 0xc3613a83f8819b 0xda21b9c3ed0781 0x6ec0c4436984ae 0x1dc0e083a28737)))) (q (q (q (w 0x18cc1ee801905ca 0x2254336816702ea 0x90402383c10736 0x28c1a0891504ae) (w 0xda423182570482 0x161a051c38d0682 0x28c19d43698c7e 0xfe1af803e8147)) (q (w 0xd642c887c30719 0x5c423854886bf 0x7321dac35f0636 0xf041f689130446) (w 0xc6c1af83b50c3a 0xd0400b838d0956 0x7342fa8590839b 0x1e401041cd871a))) (q (q (w 0xd400581d880f3 0x1b542ff871d049e 0x12a005c2630eae 0x82c005404b84b2) (w 0x89c1c684430952 0x157400b853f0676 0x149a005c1cd0146 0x14fc19d800b0096)) (q (w 0xc8c17b400b802e 0xf1c1e0845b0676 0x13540f78193029e 0x110c25584cd098a) (w 0x3041c6800b0af2 0x9440938129017a 0x98c1338247049e 0x210429f81070952))))) (w 0x4b802e 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15033811097),(5,128654806835287),(7,4722861914566005481486),(11,128655142830203),(14,126458401448087),(19,16309264599),(22,116561923940489),(24,1121499123901980838),(27,1080966727188471920),(28,9187564045975429062872),(31,554009280459194393),(33,96768768655499),(36,12483518599),(37,579409740122974833076412325914),(38,1982587),(39,132506654990481),(43,130302598029450),(47,972878135564640406),(48,62126769537041),(49,1040455773166289047),(51,23575750664013640577925126),(53,9150639005139001606187),(56,1090000314990715025),(60,510091144433862215064691474567),(61,62126769537071),(62,73450914551752541345341593),(63,4538394470530375081998),(64,65288783350142316842197135),(66,8264825944947099623471),(72,133053792829550),(73,136904701059161),(74,28110587807869520008265734),(75,65289816507427531120648328),(82,8929260077250348269678),(83,1099011914909302966),(95,15503999161),(102,819718360006320198),(103,136905372737757),(104,15033884801),(106,932340790511943814),(109,11678122006),(110,1080987069696835665),(120,544988885588303920),(121,8486033747046774202390),(124,136905506873497),(126,846779546028187787),(128,12483526811),(129,1117005969500332110),(132,127008761372807),(135,16712081633),(139,9187573055922724569288),(140,136904701657303),(141,136355683942519),(146,8966171565502290649262),(150,117659958198286),(152,338961119039789052106358838853116840231064),(156,8855473088859674198134),(161,101715966287894),(164,136905372663961),(166,136905506963666),(171,136901748514951),(173,38690090871215908446724152),(176,1040445325121503367),(190,4058765624810899111983),(198,113259361722390),(200,65289853400915678606860424),(202,136903694696631),(203,97318524502158),(204,8302025739450220544153),(206,133056343752823),(207,1116976278592561232),(210,842273747377455120),(216,136905507086520),(219,1080969473349263407),(224,1013416031648342161),(225,132506923368636),(226,129205569806511),(231,1121520015226921144),(233,132506923581646),(234,12953551008),(235,517946396499173398),(237,74962256181106177437605946),(242,117659958632495),(243,101716570980494),(244,8302025739450220486801),(246,9187573050975391776947),(250,15033966775),(251,9187573048225874510003),(252,9039999095633983357078),(253,74961001559282895781757006),(255,105561371148344),(259,72846451533820896844718136),(263,1121523865665241272),(265,8892303533211192443025),(266,136904701329591),(267,569508639837150428363871354927),(276,131951059804248),(277,16644833409),(279,106115489988775),(281,12953297049),(283,106115422879897),(286,12953509966),(292,1094484123408851079),(293,896281202939060246),(294,614090803521236687583271567416),(297,9150620988538381877358),(298,869297543829495962),(303,4362567728),(304,74960116115567355575631920),(308,463901001544753174),(313,12483526678),(326,74961001383615020375859225),(328,13825130574),(330,7416487435122425118868),(331,9039999101135031689382),(332,128658297176175),(333,136903225057464),(334,1085491219483164848),(340,16644489335),(341,554009278982619191),(343,869297544366358674),(346,4501501008774590865485),(348,968389381894357081),(349,453131393819546643773136429070),(350,1062978719844016334),(351,9187573055922724602068),(352,73450766779624520398938172),(353,13624279181),(354,1237006),(356,53198639723788536736989320),(357,12483526670),(358,128104917229738),(364,134156727894237),(367,1085494518957596847),(368,941366133386502310),(373,66526963687497),(374,1121528813870391501),(375,1117015866715676750),(377,103916399190072),(378,10201260055),(379,846779546229506194),(380,508950193299922958),(381,106115422937248),(382,132506923507916),(383,72544035606954758604668942),(387,62128917250128),(388,132506252378321),(389,123709286916241),(390,1117024664621465805),(392,517962341498273814),(394,1080981022584717456),(395,1080987069898670224),(396,53330676482096),(398,47834057793561),(399,1121530463406268600),(400,133605092925618),(402,4888640140242279998579472374038703),(403,1090000317541195929),(406,1089973376687415471),(407,1094498968627724434),(408,549504033309073455),(410,133605831155925),(411,9150512885652569923662),(412,1058470171138973835),(413,15704998011),(414,134702188167317),(420,8670811988390866698375),(423,8855365002466603425834),(432,14362787863),(435,136903762043084),(436,8264686345455762341944),(437,7637740269920173834383),(441,136904903041251),(443,8892371099301103386799),(444,36876591438807675395645496),(449,131947905613903),(453,69520835551190734189486122),(454,16242262139),(455,418880949934686236),(459,100065759322159),(461,1053948427556446346),(478,553978492254347289),(490,1040455772025577647),(491,8560329705974331482318),(499,1008911881928704047),(503,819734302320672794),(507,75264598406567164418392216),(509,136905372565657),(515,117660227911836),(517,1121529913650462902),(528,16175079629),(529,4543804506497560939118584090755216),(530,132506923376816),(533,15435948079),(560,1085496717913784524),(565,1117024664419229808),(574,8486322008206566809616),(581,9150233614644098236432),(585,16175161552),(586,15436791927),(587,1053965470590263392),(588,1572993),(590,1116998272919207993),(593,8486186877131357364311),(601,136355549806721),(603,4243043903368260165654),(607,132506990739623),(608,544999333096251417),(609,105561304514670),(611,75264524642109967228846280),(612,73146875099735434166681735),(613,106115221397649),(616,8966203116540420317386),(617,8855256872091256479791),(619,213310893555784),(622,103366643761166),(623,9664061462),(624,130307833077937),(625,4464621029226963206169),(626,1089995916877168823),(628,436896997308817433),(629,1098999263947923512),(631,1094477526070509718),(632,8892344074404401250457),(634,131956832059503),(636,8265006136216093720636),(639,1117010364996706320),(641,1085496716839944380),(648,136901480022191),(651,117659959230487),(655,1053944577587634200),(660,13824811030),(661,72846451610415629306511504),(663,131956831797359),(664,1085496717980680366),(665,8855270416978824659009),(667,1013416031581241489),(670,1117019163908300858),(673,136354878374007),(677,1062978718434410635),(678,73450582433783175621877915),(679,9150593984536695742522),(682,129205167054990),(685,1843278),(692,11677589526),(695,1117019165250478158),(696,131957100494959),(698,1089999766509469807),(703,1053959973032124502),(704,129205167054863),(705,8523413693231168610470),(714,8375573975480476172391),(717,1117021365884346474),(718,131955220553809),(719,127008761110705),(726,1080990368768385136),(728,36574175502955781330493519),(731,83569393999959),(732,9150621011629736509529),(733,9150666047626010296409),(734,103366643826715),(735,9150593986187708997784),(736,1094503917638443206),(737,119311441690777),(738,8855473062466563088465),(739,102816619348115),(740,12282380438),(741,73448995856160250357997706),(744,56523849684382739939655705),(745,828762948495417479),(746,8929066404872709161106),(747,554004880936075311),(748,83568722632727),(749,8596759265629327753304),(750,62128917250065),(752,136354878636151),(753,131957100691567),(754,136351656632407),(755,136353804632183),(756,1094477525801844870),(757,1062978716488294539),(759,3691192334),(760,100063678832697),(762,136905506832562),(763,132506923581642),(764,103366643605651),(765,963883583378350223),(766,8265118743802991411374),(768,4722911482202070384665),(769,86322065752122),(770,15101305032),(771,544983387358937113),(772,846779546028261515),(773,1121529911569744025),(774,69520835551190734189494319),(775,103366643826827),(776,1058448728581857446),(777,136905507004632),(778,106114550341785),(779,1116998272918937664),(780,1117015865104982112),(781,127008761045162),(782,136905506963634),(783,1094504467595583658),(784,136905507012824),(785,117659959230478),(786,1058448728514674714),(787,132506654916783),(788,1269903),(789,1040432130981970062),(791,842269899086766219),(793,106114617491598),(795,7084198301479983341615),(797,132505715417264),(798,4353823445353052291097),(799,4464643554371925901368),(800,126456051392551),(802,66524816048183),(803,55616491363022193669849224),(804,4058576456033222402062),(807,806209208243904534),(809,752166012715458582),(810,1085495067773632657),(811,1116998270905163831),(813,73449180359629785277874310),(814,129207784136843),(815,129207784038539),(816,67078129041473),(817,106115154313361),(819,4353895502947090317359),(820,12953321629),(821,1058448728581857422),(822,1053945679448522926),(823,134156593750236),(824,644075223075119146),(825,136355885498585),(826,531455546046693401),(827,545000429789265945),(828,11745443982),(829,1040428282691068039),(830,8966176092742692978826),(831,977391632407462054),(832,126449676312647),(834,4353823445353052389401),(835,134155184119995),(836,905332938857906342),(837,128656685785135),(839,38690090871222506590363704),(842,136904298930380),(843,35667370430758769427669039),(844,58337607564875981765623830),(845,16712106200),(846,1094477526070542490),(847,15839494205),(849,133603213631638),(851,842273747645841542),(853,553996086655246361),(854,136905573982409),(855,1269782),(856,5838684185),(857,1094498968359362743),(858,127007620407462),(859,1099011915513651410),(861,66524816048184),(863,16712081601),(864,15705358447),(866,123709622419609),(867,5301813265),(869,6936818042712114741386),(870,1099011914909311159),(871,15503999174),(873,5301780497),(875,136905506873557),(877,132506655146167),(878,9150666047630171045977),(879,70424282919606135317782607),(880,1695830),(882,1058442681200550027),(883,12282175623),(884,106115422724249),(886,544997681681260569),(888,4464621029227030569039),(889,8966176068551625236614),(890,106114617417881),(891,4464643520833666621462),(892,4464621029226963279897),(893,130307900211400),(895,100617193570454),(896,136904701657304),(897,127008761127095),(898,136904701657271),(899,73450914556265487358607560),(900,8560329705974331457736),(901,1040455772629491847),(902,113259361722383),(904,136905507045596),(905,3691200537),(908,495439944778072081),(909,8965964399369407144070),(910,47832514355250),(914,133606502310101),(915,1094477526070583435),(916,1094498968694833299),(918,102816283967515),(919,66524816048153),(920,55616380669045303061651592),(922,101167352135815),(925,53332220182593),(927,8375353296349553287238),(928,576527829895405623),(929,544988885588344857),(930,12953264273),(931,1099011914909532372),(932,1040432681274515591),(933,128654538793103),(934,8892393607397393309752),(936,576527830633791543),(937,1171482),(938,129757137608891),(939,5838921742),(940,118209782145162),(941,101167352135857),(942,132503433502859),(943,134155184070813),(944,792729753094414482),(951,132503433502890),(952,136904701427887),(954,62128917250127),(955,9150404799263593209904),(956,14832697501),(961,1117025764334338265),(962,1085494518957662409),(964,1040455773166362759),(967,1121530463808970936),(968,133605831139541),(970,968390481809039495),(971,8965964399368870273158),(972,1094477526070608022),(974,103366643826710),(975,47834057613329),(976,1094477526137757862),(977,101713416036412),(979,1053944579198673062),(980,1269774),(981,8560329705974532849870),(982,136903761952921),(985,1089974476467519658),(987,136904768684215),(989,1085496718383653076),(990,1116971880478793754),(991,13825605654),(992,136905574113463),(993,16712098008),(994,1094478076094898330),(996,9150675060877478756552),(997,67706967170390784600113296),(998,123160135016604),(999,62266395009605503776464943),(1000,1094477525197996179),(1001,1040455772629557383),(1002,1044962121035997319),(1003,127558852591793),(1004,136904701575321),(1005,132505379930312),(1006,1117025764602888380),(1007,9150621006130567921774),(1008,8855256894083166756911),(1010,132506923434160),(1011,4353949547791953354777),(1012,130305953226799),(1014,1062978718233125003),(1015,74961665777177539824697440),(1016,1116992773347090489),(1017,1058448728716075162),(1018,576514084456497177),(1021,5301985306),(1026,4543735175809403536546901261418632),(1028,127558852821167),(1029,70729798237268071574225031),(1030,132506654998704),(1031,1058470171071824010),(1032,1094478076094660755),(1033,8117414157133615882380),(1034,15705161839),(1035,127005405601962),(1039,69823804902845401987997718),(1042,98416425255046),(1043,8966135548799832473746),(1044,1040432681274695830),(1046,67707557569739948162424879),(1047,1117019164310954048),(1050,1099001468609331356),(1051,8523413693231168536719),(1052,14429905049),(1053,508942495175229454),(1054,132505111306416),(1057,5301985302),(1058,43434400669721),(1060,14362787959),(1062,927847080649941007),(1063,846779546095444138),(1064,136355684122812),(1065,6457081081462845964424),(1067,1094503917571063974),(1068,1094503917638443174),(1069,12416573610),(1071,73449143430113391803678854),(1072,1080977169931051089),(1073,594269251760900024081905549337),(1074,136349643186265),(1077,132506923630768),(1079,136905507045564),(1081,134156526633148),(1082,8670987641421523443850),(1083,1058470170803527855),(1084,129205167136943),(1085,508942495712141337),(1087,123709286932626),(1088,11745239175),(1089,96768768532615),(1090,1040432681274704047),(1091,828762948562706598),(1095,132506990354608),(1096,8634116660276386717862),(1097,128655344214191),(1098,106115422945456),(1101,136902151200944),(1103,132505379938449),(1104,136904701657263),(1107,1117015867252736089),(1108,106115490054319),(1110,106115154436256),(1112,1089973376754573487),(1114,7969961814928219381895),(1115,8117414157133615890576),(1116,15637799054),(1117,128658095595687),(1119,3959660558),(1120,66526963761232),(1121,62126769504303),(1122,1053944579668443311),(1125,136905506619559),(1127,1062978719843827886),(1129,85772310077578),(1134,1085496717578084539),(1136,8892389116999019921579),(1142,1094478076094898346),(1143,1094477526137757831),(1144,8634121186418619629703),(1145,106115422945455),(1151,1040432681274720431),(1155,100617059246230),(1157,128658296397871),(1158,10469466139),(1161,136905507012792),(1162,106115422896298),(1170,576496490458308633),(1172,118207768879242),(1173,3154296849),(1174,936836693155233932),(1175,1099011913835569335),(1176,463918595744325646),(1177,73449143430113391803678865),(1178,837770698042949747),(1180,101712409403439),(1182,1121529913650503855),(1183,96768768655375),(1184,213858702778378),(1185,9150548930944343949422),(1186,132506923622576),(1187,8523413689380864647334),(1188,549505682912428097),(1189,62126769504304),(1194,136905506914492),(1195,132503634911407),(1198,53330676514872),(1203,824242854582894726),(1205,100617059180686),(1207,508960088569380911),(1209,16241320023),(1213,136905372598448),(1214,12214525966),(1217,131955220668463),(1219,16107036779),(1224,9150404794861318774800),(1226,553978492321456153),(1227,75264635291046463315312792),(1230,8855364996965891506230),(1231,16107036719),(1233,100617059221646),(1234,1080959576671469686),(1237,132505111437488),(1238,15704481907),(1243,1121529913046384852)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2083891,get4 s2083891 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2083891 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17c2051c1af127d 0x1b82025c04b002e 0x4bc42940bd8016 0x1442e180e48183) (w 0x8c12080c10222 0x194280852d025e 0x32c09486c700b2 0x2c2bc80bd0ad6)) (q (w 0x1c4c28c852704b2 0x12c00b853f0676 0x8c30182408047 0xcec113852704b2) (w 0xe6c11b40238096 0x245412b8241008e 0x1c4c29f40478676 0x15740238519002e))) (q (q (w 0xbcc19d40238046 0xe6441a4047840a 0xd9c1b6804712aa 0xf041f686211226) (w 0x8c2c8861d08be 0xe3400585790642 0x1462011c33b0b7a 0x82c104859101f2)) (q (w 0x14fc0058579071a 0x8c12b855d002e 0x91c25482630676 0xcec01182570aba) (w 0x14643cf85008017 0x4fc09e823d0af2 0x15e2011c1f5073a 0x4aa023c2d70d02)))) (q (q (q (w 0xcea025c13d05ea 0x14b200bc01703ba 0x8f4169870d115a 0x2f601186630046) (w 0x1542060c02305f5 0x2f416540f9921a 0x8c33440bd8182 0x5442964023817a)) (q (w 0x3061d58586817b 0x4462c586370ad5 0x10ac25841298aa2 0x1c0c0b381f8825f) (w 0x64e32f8554829f 0xefc1a8815507bd 0x64c43a41cd8d6e 0x73433784f48327))) (q (q (w 0x10b429683a1004e 0x6444182b8839b 0x22e403b844d1182 0x17ac17482bd113e) (w 0x118c0df849310d6 0xe742c983a10822 0x10a41d085a109ea 0x7660e6842d0a5a)) (q (w 0x14820f7c3e91011 0x26c04081d10cee 0xd44004807708b6 0x10c2a383550696) (w 0x5c445c888707be 0x12bc4048155017e 0x10b429687890742 0xefc0f785ab083e))))) (q (q (q (q (w 0x10b4296841f03b2 0x20422f81cc8103 0x17a4190827a8103 0xa1c3d38043082e) (w 0x189c0aa843b0502 0xa640e6c3e9037e 0x10b429680810ae2 0x2061d0856b0742)) (q (w 0x76628c80b70a7d 0x7be407865d0485 0x6400f81e701d1 0x4e06583570026) (w 0x5fc3048165109d 0x40401d812283eb 0x185c31f403b820a 0x217a0fcc74306ca))) (q (q (w 0x8de0aa880902e2 0x105c1f484bf07b1 0x15ac1b28774847b 0x93e28c85910b1a) (w 0x9461b287511339 0x9442a488450aed 0xa061d0824e84a3 0xa043c2823d04f5)) (q (w 0x211ec1190f22 0x8de1ce823d046e 0x24000817f0c35 0x1bda11ec1e1073a) (w 0x2dc08c85990c32 0x8dc2a0823d0a36 0x4240ee81d1073a 0x46615982d08213)))) (q (q (q (w 0x8de22d83510d9d 0x5641ef41098212 0x424191835103c6 0x18c100423d846e) (w 0x1462031c0bf02b2 0x186c29687ef04a2 0x2fe259833b0316 0x14fc33a820d0b21)) (q (w 0x8c611884ab0a32 0x5ec11881db0aa5 0xfa425382470c3e 0x5dc07480bf052e) (w 0xf6422f81d107d2 0x76e38682ca82ef 0xf7c1a5817502ed 0x9c1ce83a107b2))) (q (q (w 0x27c04d80070102 0x8dc0848063104e 0x12fa04fc23d08aa 0x1e1413d841707d2) (w 0x61c33e80be82ef 0x27c0bb81550002 0x2041ce83a108be 0x209c00384550f22)) (q (w 0x18e084823d00c6 0x27e19e87290161 0x116a05fc65d0209 0x1bfa084c32303c2) (w 0x104082417782ca 0x140038076820b 0x2bc04d872883c3 0x14ec38985148137)))))) (q (q (q (q (q (w 0x454085865a815f 0xb3432a81e08463 0x1c0c581bf0352 0x250415384d6846f) (w 0xff411ec2eb0652 0x103c1d483ab0f7e 0x10fc21d82e9113e 0x62c019804302d6)) (q (w 0x6fc19d84b502f6 0xeac11e82d48317 0x1a417487bf0752 0x2402c843f0066) (w 0x69c0d482cd02a6 0x40df82370316 0x164425a84c10a32 0xe742c5856b0a7e))) (q (q (w 0xe742c383a10102 0xce053845f0f22 0x42c3819f0b21 0x14f20c5c43d05d2) (w 0xd4410984b10222 0x126c22a827b068e 0x8c29680d10676 0x18c462818b082e)) (q (w 0xe841ce80810f22 0x9ec44f89aa8223 0x1c3421182ca833f 0x401180270742) (w 0x105c088819f073a 0x4296809b0316 0xcc1ce8791118a 0x2d40c6852c8317)))) (q (q (q (w 0xe840bb81bf0396 0x45a019c0330316 0x9c019845f0d5a 0x5dc08840338f22) (w 0x12941a38353057e 0xcc22e8455014e 0x5f2019c791004e 0x14f42b7859b036a)) (q (w 0x1d0c290411188d6 0x44419885970b56 0x45e011833b07ce 0x6bc2588265105d) (w 0xcec08b852d118a 0x12c208bc02301a2 0x231429683e70222 0x8c068833b02ee))) (q (q (w 0x51c45b827281a3 0x14a429688c5037a 0x45c12380d1016a 0xe840318081004e) (w 0x26c011839d0066 0x652068c7911072 0x3440a68111868e 0x45e259825281a3)) (q (w 0x117c040833b00c6 0x344019839d014e 0x158c10585aa8067 0x1c6428040d18a8e) (w 0x9ac24d8405054a 0x43a281bb10c2 0x24340ec8126828f 0xcc053856b028e))))) (q (q (q (q (w 0x15441d0839d0102 0x85c03f812e828f 0x6bc0dd852d0e1a 0x150c12d84cb04d6) (w 0xe741d081470966 0x164203fc0630102 0x163428c858909c6 0x18c03f8205043e)) (q (w 0x1624347859080ff 0x51e2c684b30a86 0x51c2c885f10ab9 0x18c03f80a708ba) (w 0x1fe1ce8587073a 0x20e40a3c24f0b0d 0x1fc1ce83a103a6 0x1fe1d0803303a6))) (q (q (w 0x1fc0a681110815 0xd1c34d40338066 0x149203fc45f029a 0x15242d5856710f6) (w 0x14e433a85128223 0x25742ae417d92ba 0xe7424e818b89f2 0x39c0148144832b)) (q (w 0x654000885b01d2 0x91c12c82350162 0x115c36684a50d0e 0x4243c88027073a) (w 0x39e1a9807f0066 0x3fc02081970ec1 0x1b40a24195848a 0x54c012802101ca)))) (q (q (q (w 0x27c0ca817f0012 0xd4c01981090f22 0x4073845106a2 0x1d4c0104195873a) (w 0x54c01280ef032f 0x65412c87970482 0xe74000835106a6 0x65607384510066)) (q (w 0x4240ca86e9055d 0x65607384510066 0x64c0cfc00b0961 0x85e4ae838a83b3) (w 0x127417b82470315 0xcc084839d055e 0x218c289418b80fe 0x8de2af85610ace))) (q (q (w 0x14b2057c7fb015d 0x12642a180af03b2 0x9ec1098422815f 0x3bc05741d9882e) (w 0x16e2057c2590482 0x150c3de863f0d1e 0x16ec31f42138966 0x150c12682130b56)) (q (w 0x5940b780788427 0x5cc0cb40798376 0x4d403c826b02ce 0x3bc00480af03aa) (w 0x62c12c82410c1e 0xe840318081032a 0xd4c03f80330212 0x1e64073845106a2))))))) (q (q (q (q (q (q (w 0xcc1a980e708a2 0x227c149831280f3 0x2be21d843f082e 0xb1c00087550449) (w 0xa4c041827b03ce 0x216c0004083862e 0x129c3aa8235044a 0x37c009885e81cf)) (q (w 0x116c019839d0002 0x10640c281ee81bf 0x4d6001828b04ea 0x95407782130b0d) (w 0x37c11280890282 0x1e44013839d0106 0x1174359807f00c6 0xcc1d0820508aa))) (q (q (w 0x413782248107 0xb3c20a81890106 0xa0c00c827b03ce 0xe7405781350bd2) (w 0x1fc1d080630f22 0x126c01986b308b6 0x7c429f408388aa 0x2d410280630a86)) (q (w 0x1acc22d81d100fe 0x39c04183570066 0x5b40b3817502e6 0x116c03f8027073a) (w 0x20e01980790d66 0x6f40b78145012d 0x1824021825904ae 0x42400440898002)))) (q (q (q (w 0x1a40a240df8066 0x96412b81a9012e 0x2240fa816502d2 0x406580df02fe) (w 0x20c0198791073a 0x91c0be84f88113 0x1062065c1d1073a 0x90c46981d9061a)) (q (w 0x230c2cb41738312 0x151c33a852082fb 0x5cc0e982371186 0x127429680cb094e) (w 0xe7444a81ab02f2 0x116c0e883a1004e 0x20c031807f0a86 0xc3c8809b06aa))) (q (q (w 0x34c00880150036 0x42403c86b30112 0xc640be401b8066 0x18c1ce81d3046e) (w 0x127429681af0742 0x1f6c0a3409b80fe 0xe7404d84e10546 0x129c03f83a10f22)) (q (w 0x71c0c6409b804e 0xd5405a83a10136 0x1acc04480d30022 0x6c0b880330212) (w 0x32a008c0790a5a 0x4404dc257093a 0x1e4359854308b6 0x224031807f0066))))) (q (q (q (q (w 0x440df81468023 0xe841ce80890036 0xfd4057401180fe 0x6e20b81bf04f6) (w 0x144a044c4a7028e 0x13e44ae856703f2 0x2241238257093a 0x11741d08027073a)) (q (w 0x1fc01986b308aa 0x1e4403c801106ae 0x1474333850e8113 0x2bc33a853e815f) (w 0x1bca057c543093a 0x1e440f784150f2a 0x9c25380330742 0x1c340c484dc8197))) (q (q (w 0x9ac0e481c7026a 0x26c25380cb015e 0x9c1d080890a5a 0x1acc2a1845b03a2) (w 0x20c031807f0066 0x22603c801106ae 0x161c2c880f10a7d 0x640d581af0aba)) (q (w 0x6c09a85e9003e 0x18c3598027094e 0xe74044800111e6 0x116c041801106ae) (w 0xe84019807f00f2 0x4c145401b8f22 0x6c12c809f052a 0x441ab80890002)))) (q (q (q (w 0xe7403c84550106 0xcc1d080630f22 0x5a403488048023 0x2012009c1a70352) (w 0x37a00dc16f037a 0x6c0d3801302a6 0x96404f8257069a 0x126c07382350f22)) (q (w 0xd1c22d86b308aa 0x9c019807f0022 0x257411b4013873a 0x127427c829f0872) (w 0x6e1ce83870b7e 0x126c00d80130001 0x1e441ce824704ae 0x1acc22a807f00c6))) (q (q (w 0x4e00883470066 0x16aa00dc1f501fd 0xda42bb85990eea 0x105c0a280e3040a) (w 0x54c01085c300da 0xd641ce80df004a 0x150c22e834b069a 0xe8401384a700fe)) (q (w 0x5fc3c88455013e 0xd1c359801b0486 0x4c03181090022 0x87c454401b8066) (w 0x1640d084dc803f 0x8ec070812080d3 0xfe4034884f02f2 0x842e18417059e)))))) (q (q (q (q (q (w 0x3f406f802502a6 0x18c1b8801f0036 0x116c1a5834d00fe 0x4c2538011068e) (w 0x18ea00dc033004e 0xe1c13a8419037e 0xe741d081930036 0x4403f80330f22)) (q (w 0x6e0138013094e 0x12742a1863f0221 0x424e823702fa 0x2dc134401f8a5a) (w 0x120c2a485a10a4a 0x12cc00f826b040a 0x11740e883590c76 0xcc359854308aa))) (q (q (w 0x116c296801300c6 0x6c0008387068e 0x441ce807f0f22 0x1bcc3388020803f) (w 0x14b420c81ef02f6 0x2ba010c165035e 0xa8400f80210392 0x4296838704ea)) (q (w 0x74400984a70036 0xd341a5845b0d66 0x9c1ce8011068e 0xe8403187910102) (w 0x14a2008c07f0066 0x4e29d8515016e 0x14b200dc33b0985 0x7e29f8519108a)))) (q (q (q (w 0x25ac3ac85cb0405 0x1a24145402182a2 0xd5c33f83868067 0xe741d082250066) (w 0x2ac3d480a88067 0x6ac02c88810066 0x113c23182c5037a 0x129c38884a104ba)) (q (w 0x6ac0c0840100b2 0x841df8027034e 0x4444080090646 0x1562019c1bd0dca) (w 0x163428c83bd09c6 0x157429f8587093a 0x31c39840638b12 0x18e031811680d3))) (q (q (w 0x6a2036c0690595 0x97402c84a70802 0xe74031806900da 0x22040048081004e) (w 0x59c489886b02d2 0x441df803302d6 0x860de86e50042 0x60402c87a90fa1)) (q (w 0x220400480210cd6 0xb32010c1bd0dca 0xce21e843f0802 0x1c4436b86ad0df5) (w 0x98a031c02708be 0x1a613281b91322 0x1a42cb80d112b9 0x1294123855d0932))))) (q (q (q (q (w 0x6e4105894a80d3 0x157429f858d0b22 0x14244c8868e80db 0x1574036850d0a0a) (w 0x11741df85430932 0x44013806300d2 0x7b2034c021073a 0x86c28881fd02e2)) (q (w 0x1be42c8406d82a2 0xefc03cc5890a32 0x16ec460407f8022 0xe7406e807f0b56) (w 0x161c036855d0742 0x8400880691072 0x10044474069873a 0x6fc0a8876f110e))) (q (q (w 0xd64460859080db 0x161c01384d106ae 0x100c03b88830032 0xe840d380430356) (w 0x5ac435407f873a 0x4403481bf00fe 0xcc03182e90042 0x860088069037e)) (q (w 0xce2b680850a81 0x5ec019849d042d 0x227c24940338a56 0x19bc12384630066) (w 0xe8443583f50386 0x400883bf004e 0xce010852d073a 0x7f4034c44f0cdd)))) (q (q (q (w 0x9c435816b02ea 0x1d6a019c0330022 0x1832034c16d00d2 0x129c123849904c2) (w 0xcc0d780690822 0x441df80270742 0x84296839d0002 0xa3428a403380c6)) (q (w 0x230c3f040698ae6 0x18c24e823700d2 0x14b400883bf0742 0xcc1ce80210002) (w 0xf9c03c858c80d3 0x441df8587073a 0xe7403480330002 0x8603180210a5a))) (q (q (w 0x8141f3849909d5 0x80422788c50a5a 0x9c0bb820309de 0x4401083c102b2) (w 0x25bc2c64033873a 0x161c1f384a5048e 0x10c0fe852d089e 0xf741f4817102ea)) (q (w 0x56401983550eb2 0x841e08027073a 0x63c00f80338022 0x4e1d080330026) (w 0xfb43b8834b0921 0x126415484b080d3 0x14b444980690676 0x841e080810026)))))))) (q (q (q (q (q (q (q (w 0x12c2009c0330022 0x1fe24c80798206 0x6bc0de848b09ed 0x20e02c805d0356) (w 0xca41b182b5071d 0x16742c883a90eea 0x12642c3858b0b1a 0x1fc04182cb020e)) (q (w 0x554034855d0676 0xe8400980011126 0xf041dd8081073a 0x4e01980110042) (w 0xe0c30c89490b31 0xd5c1ac80790aba 0x5e4005832307a2 0x19ec01489330012))) (q (q (w 0x1264040839d0742 0x10c49480130066 0x4401083c102aa 0x1e60a2864680d3) (w 0x161a03fc3ab0ad9 0x37424c807f0706 0x114c08a8240810b 0x22d41ab80e90216)) (q (w 0x9403c808506b2 0x1a403b81e1050e 0xe8402181ab1252 0xf040aa8013073a) (w 0x512012c0110042 0xd2c07580e90462 0x6f41ee88f106aa 0xe74012817102de)))) (q (q (q (w 0x841e081550026 0x1ddc2ae40258022 0x9401981af0932 0x91c43284f880d3) (w 0x2143af839d05ee 0x220c1ab8453089a 0x6ac03b81e1050e 0xe741d080690086)) (q (w 0x5540098033004e 0x9400880210782 0x14e405b851280d3 0x1ea412040798256) (w 0x15742c3895d048e 0x24cc0d580590113 0x554009839d037a 0x127400880210782))) (q (q (w 0x212012c033004a 0xe84012806906b2 0x17a40444025873a 0x79c02188f100b2) (w 0x94102816d02ea 0xf040aa8013073a 0x184a009c0110042 0x841e087710696)) (q (w 0x3a009c0110026 0x1e424c8081036a 0x4c000852d0fc2 0x1452007c39d0066) (w 0xe84007853b0bde 0x4c1ce80010066 0x213403287ce801f 0x1942b940258742))))) (q (q (q (q (w 0x4296800f004a 0xcc1ce83a10026 0x4e227866c801f 0x7341ce8001003d) (w 0x441e08033001e 0xcdc03f40258042 0x10fc174889f0dae 0x2dc49584fd0396)) (q (w 0x942b6853b0a2a 0xfa40e680010a5a 0x841e08033001e 0x441ce83a10932) (w 0x15b417781fa801f 0x1a1c12b80128043 0x8c00f80208027 0x734406800105d2))) (q (q (w 0x7241ce83a10782 0x8600780110d7e 0x124c212825b0a05 0x227c3e540258392) (w 0x21ac012846302ea 0x9c1ce84930cde 0x96010800f0392 0x21ac45c80590595)) (q (w 0x437a802711ba 0x7240128021073a 0x22ec4484021801e 0xf3c2c440258782) (w 0x9ec13e86890296 0x113423185c306ae 0x24a402984a105a2 0x9c0c184010806)))) (q (q (q (w 0xc5c37a83bb0102 0x150c01083a10e8a 0x225401283bf00c6 0xe7400081bb043e) (w 0xce00780230022 0x116415183530529 0x126c13d80b10b86 0x78c2f58321082a)) (q (w 0x5a40a981e100ee 0xcc0d381a902d6 0xc5c1358895004a 0x1d1410f81bb0dea) (w 0x441ce83a10002 0x86010800f0046 0x9cc05980b50151 0x1004250844f08c6))) (q (q (w 0xc8c16580590352 0x40437288810012 0x9ac138825b0282 0x6ec1ce8021004e) (w 0xce0078011038a 0x164253825b0595 0x59c42d81ab0802 0x9c0dd81c50066)) (q (w 0x15aa019c00f0022 0x14b401083a1072e 0xce019800f0046 0x22ec12086290355) (w 0x95c009844f0376 0xcc00780270d0e 0x6ec01240138022 0x8c00f856a804b)))))) (q (q (q (q (q (w 0xe840198013004a 0x3e010800f0022 0x6b2008c03b0239 0x20b4132401386d6) (w 0x7e01184990abe 0x31441281830025 0x8641488ff02be 0x15fa012c02f012d)) (q (w 0xdbc24b851f0d56 0x33c31082fd0702 0xfc413a8389009a 0x91c11081fe804f) (w 0x88c305402f840a 0x175c2ae403384ea 0x81442d82210a5a 0xb6419d886f0802))) (q (q (w 0x265c017804d08be 0x1de401380330b1a 0x9e026845f001e 0x244c45c8059117d) (w 0x149c1c285fd0446 0x3c19980270f9a 0x117c34d8551009a 0x1b7c3104027809a)) (q (w 0x9c1cf83ad0ad6 0x12b419d83bf0b12 0xeec00785790956 0x9e026845f05b2) (w 0x14fa017c1bf12f5 0x12ac25685890d2e 0xba439d801e8067 0x15ac06a801505ce)))) (q (q (q (w 0x12b42c483cb04fe 0xd644aa82470956 0x7401183e703be 0x69c29680330402) (w 0xffc2fa81710802 0xe1419583f70776 0x1eb41f08695053e 0x3c2bc8711082a)) (q (w 0x1a6c1f6816b0912 0x56026845f004e 0x146429f89950ab9 0x10543d68955048e) (w 0x86c110845f0d36 0x9c00a89130e22 0x164400ac33b009a 0x964477871a803b))) (q (q (w 0x8e402b84a6803f 0xeb41d9885b011e 0x27404c80e501c6 0x9e003802901f6) (w 0xc14028839f0231 0xdec14d83b88067 0x1b1401286048077 0xe4c1c88395043e)) (q (w 0x2d402f8360804b 0xe741d683b10256 0xe7c2b5805d0087 0x99c102809680a7) (w 0x2340d7855d0932 0x1404015804300b2 0xe441ca860500a6 0xae1d683b1075e))))) (q (q (q (q (w 0x92021c5f905ed 0x232012c02b0762 0x174280802d037a 0x210c296812b00b2) (w 0x15ac2bc85190172 0xe4c1c8839d073e 0x9601283b1075e 0xe742bc82f5024d)) (q (w 0x1c34311402b81f2 0x10c2e382f6805b 0xf141bb82988087 0xe7420f858d0822) (w 0x129c1cf87e90a5a 0x242029c55b004a 0x15e4029805792e6 0x15c2bc4053873a))) (q (q (w 0xa641e181d280af 0x14e12e805280bf 0x18e2c485b10b21 0xa5a034c30b03d1) (w 0x10b427a852d02aa 0x4ec0de808a80f3 0x13fc33084fa80ff 0xb1c167833b00fe)) (q (w 0x1744aa839d082a 0x1642ad80650a5a 0x9412e84a70596 0x13da03fc02b00a6) (w 0x49c05a80c3120e 0xe7403f80690af2 0x194296805d01f2 0x129423182cb0ab6)))) (q (q (q (w 0xac029802504ba 0x15c41df880880ff 0x14b445c807f09ea 0x156c165805900ca) (w 0x10fa03fc053073e 0xfa440481bf064a 0x20634582990a5a 0x76a042c1bf0539)) (q (w 0x118c042852d00d2 0x97425384a5082e 0x14c0158025073e 0xc3c0f4402b80fe) (w 0x30c1f7853a80a7 0x105c14e407f824e 0x2260aa8582810b 0x1f0a046c3bf119e))) (q (q (w 0x1d141f740978d2a 0x15e413985170186 0xac1ce802301f2 0x1644b5402b8ab6) (w 0x1b4c095852d0a02 0xe7c2b5853f063a 0x15e405c839d0af2 0x19a204cc519073a)) (q (w 0x53c100409b826e 0xefc044409f82b2 0x19bc3f484f50a5a 0x1e404640898942) (w 0x94044855b09ea 0x124a03cc39f073a 0x22423180790612 0x1e6012839d073e))))))) (q (q (q (q (q (q (w 0x1e4044c0810ae1 0x1d0203cc39d073e 0x11ec00d40a98932 0x1c4420a80968037) (w 0x7fc0544097804a 0x15e420a84a7048e 0xe7404b865700f2 0x2a6015809b004a)) (q (w 0x1804290868f0a39 0x12641ce85790b22 0x10443928460815f 0x1264492855c8163) (w 0x1484378851c8167 0x29c12383bb0166 0x195c057845d094a 0x164405480b10ab6))) (q (q (w 0x1e40f5801b012e 0x11ec015809b004a 0x25e1ce85790132 0x29c14b81550ad1) (w 0x156c04b83bf011a 0xe7c04d80790036 0x2642ec81eb0056 0x148a00dc39d0af2)) (q (w 0x11ec3f3409783ae 0x104434f8924814f 0x29c2b285750b52 0x1264012839f083e) (w 0x195c04880970ad6 0x15e423d85d90036 0x26c1cf8099073a 0x100441b40978056)))) (q (q (q (w 0x255c42d81ab09ea 0x5b43f4852d1126 0x15e423d81670122 0x25c23286fa814f) (w 0x1572054c025094e 0x242057c5190412 0x131c14c40b388f6 0x2a41e280b30ae2)) (q (w 0x2641ce8579073e 0xac04b809b0036 0xfac27a80b28153 0x2a413a820f07e2) (w 0x941cf84a7014e 0x6c04c839d0af2 0x2a604b802b0136 0x107c2b189250a41))) (q (q (w 0xe205bc4990ab6 0x2dc02f82ed0d2a 0x2a4123849b0166 0x2641ce8579073e) (w 0xac04b809b0036 0x2dc3c7805e8073 0x128425280a7048e 0x25c04d80250072)) (q (w 0xe7404c801b0056 0x6c04d8091073e 0xe742bc809908f6 0x8cc00dc5510056) (w 0xa407240398056 0x48c003809d00aa 0x9e40568011023a 0xf72003c4670ce6))))) (q (q (q (q (w 0xd3c0a5806b0bb6 0x27c14485e70336 0x47c1ac80d90092 0x9d416382cf0772) (w 0x4cc1ce8419036e 0x1c340c7845d0932 0xc240cc4011873e 0x129c01c8011082e)) (q (w 0x22dc03c84a508c6 0xac012801b0266 0xb3c024811e8023 0xf7420c837d0512) (w 0x13840b881bf0772 0x4429681550f4e 0x6c099839d073e 0x4601284a70056))) (q (q (w 0x441df807d104d 0x2ac43f839d073e 0xac00d8133116e 0x4601284a508c6) (w 0x1e401c84990fbe 0x4cc2528007073a 0x126012802b0036 0xb0c02a803d0819)) (q (w 0x1cfa01ec0bf023e 0x9fc2c6803d07c6 0x742c48411082a 0x1784024856b0676) (w 0xe7c45b80ab0022 0x1294003839d0af2 0xac00d8133094e 0x204c0824011804a)))) (q (q (q (w 0xb1c1678087023e 0x118c008802900d2 0x9425384a5000e 0x1e015801b0266) (w 0x5c40b285fb07b9 0x1d1c043808f0782 0x9d413c82c7059e 0x4402984188023)) (q (w 0x941ce839f0936 0x6c014802b0266 0x21c02282d08023 0x1a418580510066) (w 0x4cc01280110e4a 0x4600d80290056 0x233c1dd806305fd 0x21c15281bd00b2))) (q (q (w 0x156c04682d1011e 0x108420a8051060a 0xe742bc8025073e 0xa403c802b0266) (w 0x24c42c440338036 0x15e401281e905d2 0x156c032801b073a 0x35c44187070a5a)) (q (w 0x28410c816d02ea 0x2b4072833f01da 0x1a4362827708c6 0xe7c01480110066) (w 0xac00d8133004a 0x1842ae4011873a 0xce01c858d0a02 0x6c099802509e1)))))) (q (q (q (q (q (w 0x4a4296403d8056 0x17402383d7064a 0x1404219843505d2 0xc0c39280b10ad6) (w 0x44019803d0612 0xe41ce839f00f2 0x15a003c007048e 0x461ce80070072)) (q (w 0x1e0c0b6816f0321 0xfa420889450f76 0xe7c008805f0102 0x6c0998025073a) (w 0xf72008c0070056 0x3b4144803382ea 0x2b418a80291102 0x5541dc86b50f92))) (q (q (w 0x13d44c1852d064e 0x941ce839f0ae2 0x1c015801b0266 0x126402684b10022) (w 0x15e400389730072 0x88c01d4007873a 0xee425382c704f6 0xac00d813306fe)) (q (w 0x1c01284a508ca 0xa624d869a8023 0xe615e87d90785 0x19401dc8b90a59) (w 0x1f64248804700b2 0xdfc1dc82e90446 0x156c01480390ae2 0x1c1bf83b9073e)))) (q (q (q (w 0x4400d8133004a 0xdfc0a4839d0056 0xdfc3e1801b000e 0x292003c01b000e) (w 0x1f640a481cf09ea 0x1c1ce839f0446 0x16401d4011809a 0xc428b812b1086)) (q (w 0xe740ba816b0ab6 0x59c0a1401b800e 0x1edc28b84910ab6 0x1f0c008839d0036) (w 0x6e11081ce8023 0x59c28b81430ab5 0xa61bf839d0436 0x26dc489831f06e5))) (q (q (w 0x3ca015c39d08be 0x67401885790a2e 0x2f201cc3ed02d6 0x3cc2bc403b9086) (w 0xbd42bc403d833a 0xdfc1ba802b007a 0x116014839d06b2 0x1c2434a84150789)) (q (w 0xe41bd839f008a 0xdfc01483750056 0x1161ce800706b2 0x1dc42a5801900ed) (w 0x6040aa81ad00e2 0x14618e85188093 0x15e2029c1590061 0xf14024852d00a2))))) (q (q (q (q (w 0xe41bd87090d2a 0x163201cc35906fe 0x544296855d0662 0x67401e85170062) (w 0xe741cf80450072 0xdfc1ac80070036 0xdd4014802b009a 0x46008810f0ab6)) (q (w 0x20400dc1bf1289 0x14b41ce839f00be 0x107c2c6855b085a 0xbe40d240298ab6) (w 0x2402085d5006e 0x5c41ee827d0032 0x1640f08155102e 0x1c40c985550786))) (q (q (w 0xa404840198302 0xae1ce80110236 0x14b409e813f0059 0xac011825703aa) (w 0xe74003839f0032 0x95c3ee40198ab6 0x4400380190056 0x9ac1db883c8033)) (q (w 0x130c00c81c903aa 0xe74008811b009a 0x95c26140198052 0x46c02680070032) (w 0x660088029073a 0x2c41cf80810985 0x1c12b839d0032 0x14fc15585908053)))) (q (q (q (w 0x1b6c2f0402b802e 0xac014402d8bce 0xb400c80b1048e 0x95c2ae839d0022) (w 0x2042584029800e 0xb416085e6805b 0xa41e0855d0056 0x441ce839f0162)) (q (w 0x95c24c82470032 0x1e82014c421000e 0x7f2015c1590066 0x172405a87a30076) (w 0x912016c55b03ba 0x242f481a3004e 0x4ec31788810592 0x6e403d89910a5a))) (q (q (w 0x98c13280d1093a 0x96412380190022 0x5a401482570932 0x1264016800702ca) (w 0x1c00c824704ae 0x98c03d80d0804f 0xd8409540338932 0x9c019852d0106)) (q (w 0x1264014802d0ab6 0x4400c824704ae 0x95c2ae839d000e 0x8bc3194027800e) (w 0x164032852d0376 0x7440f086ca8053 0x59c0f886330c12 0x6ec04d826b040a))))))))) (q (q (q (q (q (q (q (w 0x1c013839f0382 0x15e406180110bce 0x14da016c39d0046 0x9b2019c007038e) (w 0xe742bc816d0096 0xb433681d10d32 0x9c00885e70052 0x8c2bc80c3000e)) (q (w 0x8c29f855b073a 0x1c34011897c8053 0xcc01481c50a5a 0x1c1ce839f0af2) (w 0xb60ee80428053 0xce2ad839d03ca 0x156c032883b09a5 0x604296839d0af2))) (q (q (w 0xa42ae841102f6 0x940038027094e 0x7742a687c48073 0x100429680330072) (w 0x1c00c839d0302 0xce0128027094e 0xcc11f844f03dd 0x9c2528007073e)) (q (w 0x4b2019c019004a 0x1fc2bc403980ca 0xe4296884f037a 0x3bc1ce839f0ab6) (w 0xe600380270486 0x12942318085094d 0xee00c8025004e 0x22400885e7033d)))) (q (q (q (w 0x12641cf839d0066 0xe4003823b0052 0x5fc4408008807b 0x4ec24e88c28083) (w 0x10642c682cf125a 0x72c01d40438a5a 0xc2c020874b0086 0x12942ae8463094e)) (q (w 0x440148033004a 0xf400c88110072 0x1402008c007004e 0xea020c70d0c92) (w 0x174023403b837e 0x16342c1850105e2 0x240a9803b0ab6 0x44020852d02fe))) (q (q (w 0xf41208811089e 0x2242ae803902f6 0xe7c0128027094a 0x1c00c80290066) (w 0x5b44414011873a 0x494016801f0e36 0xcc00881dd0b92 0x1e0038019004e)) (q (w 0xf9a008c00f0099 0x157200cc023073e 0x1d41a4401f8046 0x9e0118138804b) (w 0xf1200bc0170099 0xa614287d30056 0x16c49580b50575 0xa448585010366))))) (q (q (q (q (w 0x7c01184990a5a 0x17740df80368057 0x6ac45385870a02 0x324483402d82ba) (w 0x55c0158075005a 0xfa4114402b873e 0x942c38001114e 0xb601587d5073e)) (q (w 0xb401883e50a65 0x8c24c81630faa 0xb60158025003e 0x7742e480b501b5) (w 0x4ba019c02b004a 0x17840118499009a 0xb40ab80330073 0x9601580250a5a))) (q (q (w 0x434089816d0115 0x100c34e88ed01fe 0x1bc002800305ce 0x5f2015c24911de) (w 0xac17483010756 0x81419788a70782 0x23bc0ee839f0002 0x1400f80230932)) (q (w 0x14b2015c52d004a 0x1632015c02b0072 0x13408d8331009e 0x58c142802910ae) (w 0x9400f852d0056 0x96012806f12d6 0x244c196402982ae 0x6ac014817102da)))) (q (q (q (w 0x4015c07502ba 0x540158026805b 0xf943ea40278052 0x9e42fe848e8067) (w 0xb9c39a82b1089e 0xfac42b830705d2 0x58c14287d50fa6 0x12541d2802b0006)) (q (w 0xe62bc835d12e6 0x4c201dc0330b19 0x5d41cf87491016 0xe8401487d507d6) (w 0x58c42b80030066 0x7dc0fe403d850a 0x24e401e87d302c6 0xe84015852d003e))) (q (q (w 0xac4d2403b8076 0x5401d857912e6 0x126401983a10052 0x1426440338046) (w 0x12640ce812e800b 0xa400a80330046 0x86c0d8802b0a5a 0xb4251403b8742)) (q (w 0xe7c01983a10af2 0x171401184990756 0x1b8201ec0330076 0x9a01ec03d08ee) (w 0xcc01d803d0742 0x9c46185ac807b 0xe8410280330076 0x11dc01c851c8083)))))) (q (q (q (q (q (w 0xb401385ad0af2 0xec1cf80330742 0xb601e804100de 0x9a015c3a10055) (w 0x164c1d0857b08ee 0xac296839f005a 0x9e00f80330076 0x84428c85d30001)) (q (w 0x61a015c01d040a 0x1044202840900da 0x134001800f0052 0xa616d84928007) (w 0x1622001c0170006 0x16341f083e30faa 0x15e2001c01d0006 0x3c015858702b6))) (q (q (w 0x742ae8003073e 0x12ac0118499009a 0xc1d080248007 0x2843514003804e) (w 0x9e04e85c6804b 0x164435d82110a31 0x91c296801908be 0x1a8c3e287f3018a)) (q (w 0x774005892f004e 0x1c9c06a4019804a 0xc00c80090d46 0x77c2e44019809a) (w 0x9602680030012 0xe7c00086ed0a31 0x8c00c855d003a 0x81c26f40278a5a)))) (q (q (q (w 0x2e410886ed0b1a 0xe7c29680010a32 0x74026800f0af2 0xac03989a28057) (w 0x8c01280170aba 0x16540d640258032 0x12b403981830672 0x1ac2016c3e30956)) (q (w 0x14643978551045a 0xc0168009018a 0x3c2bc801d004a 0x5c2ae802b009a) (w 0x1fb2016c0230032 0x1b422d4033855a 0xcc00488250142 0xac016858d0822))) (q (q (w 0x157401280030b12 0x8c00c8017009a 0x661df86da8007 0x544012c59f128d) (w 0xefc00c858d004e 0xe00b804d0006 0x163a002c0c90009 0x10942814017801e)) (q (w 0x5c43eb40198fca 0xae0df8884804f 0x164011800f0c45 0x95c13581670356) (w 0x6ec12b826b043e 0xce00383a2805b 0x5d40b382e1087d 0x6043ee825704d6))))) (q (q (q (q (w 0x6ec011889b0f66 0xb60198257005a 0xce2c684b90b0d 0x8c016851701b5) (w 0xee44d81c70073 0x13cc286847d0c0d 0xf6011812b00b6 0x71c13582050e39)) (q (w 0x95c0e8853f007a 0xec016852d0a2e 0x145c3ce80230af2 0x14fa01ec02304ae) (w 0x193c33640418046 0x92c1ed4043840a 0x21643d988510802 0x9ac0b381750086))) (q (q (w 0x145c0118257038e 0xb42bc813f114e 0xf4011803b0bce 0x95c0ea80390082) (w 0x87c30a826c8073 0xb601c802d04ae 0xe648983730299 0x1c24c86bf0455)) (q (w 0x250c019c0070066 0xf601984b08077 0x3c4db83350f85 0x81434285188083) (w 0x114c29f80390446 0x15e40e884ab0082 0x3c005801503ba 0xe622b858e801f)))) (q (q (q (w 0xf12020c3bf0b1d 0x113c2c740438886 0x11e0198266808b 0xe9a024c0330755) (w 0xcc241404b8066 0x156019848480a3 0x163a02bc0330901 0x110c1e1405983ba)) (q (w 0x1762e0858e80b7 0x163a02fc40b0b1d 0x244c2c740618f42 0x19649e858e80c7) (w 0x672034c4430235 0x1adc2c7406b8886 0x1be465858e80db 0x22c2038c44309c9))) (q (q (w 0x110c19640758886 0x1e642c858e80ef 0x174203dc0330fe9 0x110c026407d8066) (w 0x162218004809b 0x163a019c0330181 0x13401e400f801e 0x206213852c80ff)) (q (w 0x151a041c9870b15 0x15a042c5450836 0x724435405788ba 0x1c2c0c08042810f) (w 0xd6c1bc408982c2 0x91c322408b8416 0x23638e81d10482 0xfa440b88e11011))))))) (q (q (q (q (q (q (w 0x6bc1238018811f 0x6610580470c8a 0x1b6a02bc3e100ad 0x28c09540918082) (w 0x19041e64047808e 0x26600b83a2812f 0x189201bc0370aad 0x194296409b82be)) (q (w 0x10744cf80830b12 0x2541a140658b1a 0x10bc032803c812b 0x1f0402281fc80cb) (w 0x125410d870502b2 0x18204ec0171092 0x274032801500de 0x5ac0b3806280c3))) (q (q (w 0x27e1f6807880df 0x21e4296887b0a7d 0x86c111855d0a32 0x3c03180a18442) (w 0x28e04e8065002a 0xeec2c480970a59 0x28403084ad00be 0x5c430883e1013e)) (q (w 0x54007806f0146 0x18f200ac09d00ca 0x146429f8641015e 0x17c10d806280bf) (w 0xfcc04e80170af2 0x14b400a858d0d7e 0x1eac16e880c80bf 0x10402e81650e02)))) (q (q (q (w 0x1761f9801700f2 0x17e003800100bd 0x3e02e800f0079 0x3a024c5b70091) (w 0x17c02e858b084e 0x542c6809d0a5a 0x161c1fd8048801f 0x10ec1748007058e)) (q (w 0xfcc00781bf005e 0x5c2bc80150b1a 0x560038000801f 0x10403c80570071) (w 0x7cc0e8814b0016 0x1d5a005c46f03e2 0x11b404540178b02 0xe60618084805f))) (q (q (w 0xce4039862b00b5 0x111c0f840498306 0xf202bc20b00a2 0x107c2c6405d80d6) (w 0xe840df805f8ad6 0x14b4216829080c3 0xe841a0806100c7 0x10a4047858880c3)) (q (w 0x18c2b5881500be 0x17e1a083a100c2 0x4602f80110079 0x14a02fc0431141) (w 0x1644029c2150436 0x14fc238858908d2 0x264008806188ea 0x24d2008c39d0742))))) (q (q (q (q (w 0xb2031c15f0062 0xd742bc40658022 0xe8a037c0110a32 0x1bc2c340738022) (w 0x44034807e80df 0x1be003806e80f3 0x202045c0110af1 0x10c2c5827d07aa)) (q (w 0xba43a68411068a 0x8441bc858d00f6 0x1d32047c4ad003e 0x1ee03d841105d2) (w 0x8441bc858d0d82 0x8c256808f0aba 0x1a42c880b900de 0x23e03c808b0022))) (q (q (w 0x10443a682dd004d 0xb6c2fb4027928a 0x1044013874d00b6 0x23e0478586804f) (w 0x1b0440f827d0199 0x14fc2c680270086 0x12b41bc80110af2 0x145c034806f0fe2)) (q (w 0x83429f40278022 0x14fc0eb855080d3 0xb6016855c812f 0x145c0138069012e) (w 0x4404780790746 0x1642013c5870b22 0xc01e808b08da 0x1e601380038132)))) (q (q (q (w 0x162c04088930055 0x12bc1bc858d0122 0x22e256821100de 0x1634360821100f5) (w 0xde400885790116 0x12b4108806f095e 0x9c03c8591003e 0x84402c807c80f3)) (q (w 0x1e42ae80110af2 0x16601385910046 0xc6c036845d00a1 0xf4108846d007e) (w 0x14602c8586807f 0xfa00ec01d0079 0x138c2c6403f80de 0xfc2c4853f0032))) (q (q (w 0x17943f8801d004e 0x6602880110af2 0x7600880510075 0x2e10680bb0015) (w 0xf8404383e30b19 0x1bc005858900aa 0x10440f400b841a 0x1574005853e8077)) (q (w 0x9c00c8591003a 0x4402885790bca 0x2c19d803c8017 0x4402885790bca) (w 0x6613e86268017 0xec2c483c90c0d 0x1a429f84e904fa 0x164400885790a2e)))))) (q (q (q (q (q (w 0x760058051004e 0x1b0427480190101 0x15e429f80830b16 0x74005801100a2) (w 0x66028853e8017 0x164400c86af0119 0x2c00885790a2e 0xb200cc0510fe2)) (q (w 0x161c00c800b0022 0xd0a005c519000e 0x14c005401980ae 0xd415b8094803b) (w 0x4ac025828f001a 0xcc2c38311024e 0xb6030807e804f 0x242a019c00b001e))) (q (q (w 0x14c296852f0a62 0xcc10d807100ea 0x3c00540358016 0x12dc2a84035806a) (w 0xee05c855d0a7e 0x3a01ec653008d 0x442bc80350076 0x54401840358016)) (q (w 0x14b2018c00b0436 0x74018803b8856 0x19e200ec0350066 0x17c0c0877105ca) (w 0x441d180350016 0x267c02784de8063 0x145c01980310a5a 0x7600883a3003a)))) (q (q (q (w 0x1b0443b82e30aa9 0x441d180350066 0x7401d801d00b6 0x2c00780070066) (w 0x360068066803b 0x15e40378473004d 0x3c01180110a2e 0x1464003801d0016)) (q (w 0x2c10c89348017 0x740c0876e803b 0x24d41028378803b 0x12bc25680110a9e) (w 0x26c353872c804f 0xdc01380890302 0x57c00f8049003a 0x9200ec00b0002))) (q (q (w 0x40af801d0086 0x5c29f401d8016 0x2c00080178aa2 0xb4039801d0af2) (w 0x642c840258022 0x10c16f40198aba 0x2c0008025004f 0x106c2d3403180e6)) (q (w 0xe400c86dd06b6 0x15e40128031010a 0xb42578011003a 0x864010401980e6) (w 0x1dc4a3401d8016 0x140af801d0086 0x1600582270002 0x9c005801b0001))))) (q (q (q (q (w 0x76039800b0002 0x16442ae802f0b19 0x442bc84ad0a7e 0xb40398019000a) (w 0x18a002c587003a 0x2a00cc00b043a 0x5c2bc401d8126 0x400280110032)) (q (w 0x6429f40178016 0x3d407b800c804b 0x49c3ab80cd0bba 0x74012858d0186) (w 0x642bc82d3031e 0x5c2c3801b0022 0x2c0008073000a 0x2c000800500be))) (q (q (w 0x1cc01485f6800b 0x1982006c00500b6 0x15742c4858d083a 0x34026801100d6) (w 0x1402e400d800a 0x1b0400689ad0022 0x16003800d000a 0x44203400d80ca)) (q (w 0x1bd400280178046 0x54002800b001a 0x86401540058016 0x1d744b3400d8016) (w 0x5600589070dce 0x54412f81af110d 0x21ca00cc00b0432 0x84123859f008a)))) (q (q (w 0x1b9c00c88ff110a 0x3400f80050432 0xa006c00b0002 0x60c0044003800a) (w 0x1b9c0a880c50026 0xc2f1800b120e 0x340058001002a 0x1400780050132)) (q (w 0x1644105803c8007 0x17942ae853f06c2 0x442bc800b0002 0xe002800f0006) (w 0x2c00086f5002e 0x19400140018006 0x70002 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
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
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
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
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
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
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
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
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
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
  intro h15 h16 h31 h45 h79 h84 h95 h109 h119 h123 h125 h126 h128 h184
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u84 (R u82 Z901 82) 84)
  have u86 := (R u84 (R u82 Z906 82) 84)
  have u90 := (R u84 (R u82 Z907 82) 84)
  have u114 := (R u84 (R u82 Z909 82) 84)
  have u20 := (R u84 Z970 84)
  have u34 := Z1712
  have u98 := Z1713
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u206 := (R u184 Z3826 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u214 := (R u184 Z3831 184)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3997 u45 45) u109 109)
  have u33 := (R (R Z4083 u45 45) u109 109)
  have u97 := (R (R Z4084 u45 45) u109 109)
  have u50 := (R (R Z4125 u45 45) u109 109)
  have u47 := (R u111 Z2382 111)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3397 u213 213)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3761 u212 212)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have good : Claims4 f s2083891 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R Z1392 u95 95) u123 123),Z2733,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨Z384,Z1780,(R Z3093 u188 188),Z384⟩,⟨(R (R Z667 u79 79) u109 109),Z2047,(R (R Z3908 u45 45) u109 109),(R (R Z667 u79 79) u109 109)⟩,⟨Z1064,Z2269,Z4120,Z1064⟩⟩,⟨⟨Z139,(R u84 Z1438 84),(R u63 Z2815 63),Z139⟩,⟨(R u65 Z447 65),(R u98 Z1840 98),(R (R u126 (R Z3224 u125 125) 126) u128 128),(R u65 Z447 65)⟩,⟨Z722,Z2093,Z3936,Z722⟩,⟨Z1158,(R u127 (R u111 Z2425 111) 127),Z4156,Z1158⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1496 u95 95) u125 125),(R Z2911 u128 128),(R u65 Z231 65)⟩,⟨(R u15 Z529 15),(R u98 Z1937 98),Z3318,(R u15 Z529 15)⟩,⟨(R Z825 u79 79),Z2170,Z4041,(R Z825 u79 79)⟩,⟨Z1216,(R (R (R Z2537 u81 81) u97 97) u114 114),Z1216,Z1216⟩⟩,⟨⟨(R u15 Z314 15),(R (R Z1628 u31 31) u160 160),Z2994,(R u15 Z314 15)⟩,⟨Z607,(R u111 Z1993 111),Z3635,Z607⟩,⟨Z962,Z2235,Z4073,Z962⟩,⟨Z1280,Z2647,Z1280,Z1280⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1400,(R (R Z2750 u119 119) u125 125),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z402,(R Z1794 u97 97),Z3117,Z402⟩,⟨Z681,Z2054,Z3914,Z681⟩,⟨(R (R Z1072 u81 81) u86 86),Z2329,(R (R Z4127 u45 45) u109 109),(R (R Z1072 u81 81) u86 86)⟩⟩,⟨⟨(R u84 Z184 84),Z1455,(R u63 Z2823 63),(R u84 Z184 84)⟩,⟨Z455,Z1881,(R u63 Z3232 63),Z455⟩,⟨(R (R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47) u143 143),(R u34 Z2128 34),Z3959,(R (R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47) u143 143)⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R (R Z2459 u16 16) u47 47) u176 176),Z4162,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z238 65),Z1501,Z2930,(R u65 Z238 65)⟩,⟨Z546,(R u98 Z1944 98),Z3385,Z546⟩,⟨(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u20 20) u50 50),Z2200,Z4048,(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u20 20) u50 50)⟩,⟨(R u84 Z1226 84),Z2613,(R u84 Z1226 84),(R u84 Z1226 84)⟩⟩,⟨⟨Z329,Z1649,(R u63 Z3019 63),Z329⟩,⟨Z615,Z2011,Z3756,Z615⟩,⟨(R u84 (R u82 Z999 82) 84),Z2253,Z4103,(R u84 (R u82 Z999 82) 84)⟩,⟨(R u18 Z1299 18),(R u84 Z2680 84),(R u18 Z1299 18),(R u18 Z1299 18)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1413,(R u126 Z2781 126),(R u65 Z116 65)⟩,⟨(R u1 Z417 1),(R u34 Z1811 34),(R (R Z3122 u123 123) u128 128),(R u1 Z417 1)⟩,⟨Z702,Z2058,Z3924,Z702⟩,⟨Z1132,(R u126 Z2367 126),(R (R Z4131 u45 45) u109 109),Z1132⟩⟩,⟨⟨(R Z189 u66 66),(R (R Z1469 u31 31) u157 157),Z2869,(R Z189 u66 66)⟩,⟨(R (R Z510 u66 66) u90 90),(R (R Z1903 u97 97) u109 109),(R (R u63 (R (R Z3247 u31 31) u47 47) 63) u191 191),(R (R Z510 u66 66) u90 90)⟩,⟨Z815,(R u98 Z2152 98),Z4029,Z815⟩,⟨Z1184,(R u111 Z2465 111),Z1184,Z1184⟩⟩,⟨⟨Z288,Z1514,Z2948,Z288⟩,⟨Z558,Z1955,Z3493,Z558⟩,⟨(R u84 Z948 84),(R u111 Z2207 111),(R (R Z4055 u45 45) u109 109),(R u84 Z948 84)⟩,⟨Z1235,Z2623,Z1235,Z1235⟩⟩,⟨⟨Z336,(R (R Z1657 u95 95) u128 128),(R u63 Z3029 63),Z336⟩,⟨(R u15 Z619 15),Z2021,Z3868,(R u15 Z619 15)⟩,⟨(R u84 (R u82 Z1009 82) 84),Z2258,Z4109,(R u84 (R u82 Z1009 82) 84)⟩,⟨(R (R Z1364 u31 31) u155 155),Z2690,(R (R Z1364 u31 31) u155 155),(R (R Z1364 u31 31) u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u84 Z1428 84),(R (R Z2802 u86 86) u114 114),(R u65 Z127 65)⟩,⟨(R u65 Z437 65),(R u98 Z1829 98),(R u126 Z3220 126),(R u65 Z437 65)⟩,⟨Z716,Z2062,(R (R Z3930 u45 45) u109 109),Z716⟩,⟨(R (R Z1153 u31 31) u151 151),(R u126 Z2375 126),Z4139,(R (R Z1153 u31 31) u151 151)⟩⟩,⟨⟨(R u1 Z211 1),Z1481,(R (R Z2906 u119 119) u128 128),(R u1 Z211 1)⟩,⟨(R u15 Z519 15),(R u34 Z1922 34),(R u63 Z3272 63),(R u15 Z519 15)⟩,⟨Z820,(R u98 Z2160 98),Z4035,Z820⟩,⟨Z1202,(R Z2487 u128 128),Z1202,Z1202⟩⟩,⟨⟨Z300,(R u126 Z1536 126),(R (R Z2961 u123 123) u125 125),Z300⟩,⟨Z595,(R (R Z1984 u47 47) u167 167),Z3560,Z595⟩,⟨(R u84 Z952 84),Z2223,Z4063,(R u84 Z952 84)⟩,⟨(R Z1260 u17 17),(R (R Z2642 u119 119) u123 123),(R Z1260 u17 17),(R Z1260 u17 17)⟩⟩,⟨⟨(R Z350 u79 79),(R u98 Z1739 98),(R u63 Z3036 63),(R Z350 u79 79)⟩,⟨(R Z643 u45 45),Z2040,Z3902,(R Z643 u45 45)⟩,⟨(R u84 Z1021 84),Z2265,(R (R Z4114 u45 45) u109 109),(R u84 Z1021 84)⟩,⟨Z1375,(R Z2694 u114 114),Z1375,Z1375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1393 u95 95) u123 123),Z2745,(R u65 Z24 65)⟩,⟨Z388,Z1781,(R Z3094 u188 188),Z388⟩,⟨(R (R Z668 u79 79) u109 109),Z2051,Z3909,(R (R Z668 u79 79) u109 109)⟩,⟨Z1065,Z2270,Z4121,Z1065⟩⟩,⟨⟨Z172,(R u84 Z1440 84),(R u63 Z2817 63),Z172⟩,⟨(R u65 Z449 65),Z1850,(R (R u126 (R Z3225 u125 125) 126) u128 128),(R u65 Z449 65)⟩,⟨Z723,Z2106,Z3937,Z723⟩,⟨Z1167,(R u111 (R (R Z2430 u79 79) u109 109) 111),Z4158,Z1167⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1497 u95 95) u125 125),Z2912,(R u65 Z232 65)⟩,⟨(R u15 Z531 15),(R u98 Z1938 98),Z3321,(R u15 Z531 15)⟩,⟨(R Z826 u79 79),(R (R Z2193 u47 47) u171 171),Z4044,(R Z826 u79 79)⟩,⟨Z1217,(R (R (R Z2538 u81 81) u97 97) u114 114),Z1217,Z1217⟩⟩,⟨⟨(R u15 Z317 15),(R (R (R Z1629 u16 16) u31 31) u160 160),(R u126 Z2997 126),(R u15 Z317 15)⟩,⟨Z612,(R u111 Z1999 111),Z3639,Z612⟩,⟨Z963,Z2240,Z4075,Z963⟩,⟨(R (R Z1282 u81 81) u90 90),Z2652,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1401,(R Z2751 u125 125),(R u1 Z100 1)⟩,⟨Z403,(R Z1795 u97 97),(R (R Z3118 u123 123) u128 128),Z403⟩,⟨Z698,Z2055,Z3915,Z698⟩,⟨(R (R Z1074 u81 81) u86 86),Z2342,(R (R Z4128 u45 45) u109 109),(R (R Z1074 u81 81) u86 86)⟩⟩,⟨⟨Z185,Z1456,(R u63 Z2824 63),Z185⟩,⟨Z486,Z1888,(R u63 Z3237 63),Z486⟩,⟨(R (R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47) u143 143),(R u98 Z2145 98),Z4019,(R (R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47) u143 143)⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R (R Z2460 u16 16) u47 47) u176 176),Z4163,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z239 65),Z1502,(R Z2934 u185 185),(R u65 Z239 65)⟩,⟨Z547,(R u98 Z1948 98),Z3445,Z547⟩,⟨Z917,(R u111 Z2201 111),Z4050,Z917⟩,⟨(R u84 Z1227 84),(R Z2615 u179 179),(R u84 Z1227 84),(R u84 Z1227 84)⟩⟩,⟨⟨Z330,(R (R Z1654 u95 95) u128 128),(R u63 Z3023 63),Z330⟩,⟨Z616,Z2016,Z3823,Z616⟩,⟨(R u84 (R u82 Z1000 82) 84),Z2254,(R (R Z4104 u45 45) u109 109),(R u84 (R u82 Z1000 82) 84)⟩,⟨Z1341,Z2681,Z1341,Z1341⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u84 Z1425 84),Z2782,(R u65 Z118 65)⟩,⟨(R u1 Z423 1),(R u98 Z1826 98),(R u63 Z3135 63),(R u1 Z423 1)⟩,⟨Z705,Z2059,Z3925,Z705⟩,⟨Z1135,(R u126 Z2369 126),Z4135,Z1135⟩⟩,⟨⟨Z194,(R (R Z1471 u31 31) u157 157),Z2897,Z194⟩,⟨(R (R Z511 u66 66) u90 90),(R (R Z1904 u97 97) u109 109),(R u63 Z3269 63),(R (R Z511 u66 66) u90 90)⟩,⟨Z816,(R u98 Z2154 98),Z4030,Z816⟩,⟨Z1190,(R u111 Z2466 111),Z1190,Z1190⟩⟩,⟨⟨(R (R Z294 u66 66) u86 86),(R Z1525 u62 62),Z2958,(R (R Z294 u66 66) u86 86)⟩,⟨(R Z559 u79 79),Z1958,Z3495,(R Z559 u79 79)⟩,⟨(R u84 Z949 84),(R u111 Z2209 111),Z4056,(R u84 Z949 84)⟩,⟨Z1236,Z2624,Z1236,Z1236⟩⟩,⟨⟨Z342,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u63 Z3030 63),Z342⟩,⟨(R u15 Z621 15),Z2028,Z3895,(R u15 Z621 15)⟩,⟨(R u84 (R u82 Z1010 82) 84),Z2259,Z4110,(R u84 (R u82 Z1010 82) 84)⟩,⟨(R (R Z1366 u31 31) u155 155),(R u84 Z2691 84),(R (R Z1366 u31 31) u155 155),(R (R Z1366 u31 31) u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u84 Z1429 84),(R u63 Z2808 63),(R u65 Z128 65)⟩,⟨(R u65 Z440 65),(R u98 Z1836 98),(R u126 Z3221 126),(R u65 Z440 65)⟩,⟨Z719,Z2064,Z3931,Z719⟩,⟨(R (R Z1154 u31 31) u151 151),(R Z2377 u109 109),Z4153,(R (R Z1154 u31 31) u151 151)⟩⟩,⟨⟨(R u65 Z225 65),Z1490,(R (R Z2907 u119 119) u128 128),(R u65 Z225 65)⟩,⟨Z522,(R u34 Z1923 34),(R u63 Z3273 63),Z522⟩,⟨Z821,(R u98 Z2161 98),Z4038,Z821⟩,⟨(R u84 Z1213 84),Z2488,(R u84 Z1213 84),(R u84 Z1213 84)⟩⟩,⟨⟨(R u15 Z308 15),(R u126 Z1542 126),(R (R Z2964 u123 123) u125 125),(R u15 Z308 15)⟩,⟨Z598,(R u111 Z1986 111),Z3602,Z598⟩,⟨(R u84 Z953 84),Z2229,Z4067,(R u84 Z953 84)⟩,⟨Z1273,(R Z2643 u119 119),Z1273,Z1273⟩⟩,⟨⟨(R Z351 u79 79),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u63 Z3037 63),(R Z351 u79 79)⟩,⟨Z650,Z2041,Z3903,Z650⟩,⟨Z1023,Z2266,Z4115,Z1023⟩,⟨Z1381,(R Z2721 u181 181),Z1381,Z1381⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1394,(R (R Z2747 u119 119) u125 125),(R u65 Z25 65)⟩,⟨Z400,Z1791,(R Z3096 u188 188),Z400⟩,⟨(R (R Z670 u79 79) u109 109),Z2052,Z3912,(R (R Z670 u79 79) u109 109)⟩,⟨Z1069,Z2271,Z4122,Z1069⟩⟩,⟨⟨(R u84 Z175 84),(R Z1443 u90 90),(R u63 Z2820 63),(R u84 Z175 84)⟩,⟨(R u65 Z450 65),Z1852,(R (R u126 (R Z3226 u125 125) 126) u128 128),(R u65 Z450 65)⟩,⟨(R u15 Z735 15),(R (R Z2112 u97 97) u109 109),Z3938,(R u15 Z735 15)⟩,⟨(R Z1176 u95 95),Z2435,Z4159,(R Z1176 u95 95)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1499 u95 95) u125 125),Z2919,(R u65 Z233 65)⟩,⟨Z541,(R u98 Z1942 98),Z3324,Z541⟩,⟨(R Z827 u79 79),(R (R Z2195 u47 47) u171 171),Z4045,(R Z827 u79 79)⟩,⟨Z1218,(R (R (R Z2539 u81 81) u97 97) u114 114),Z1218,Z1218⟩⟩,⟨⟨(R u15 Z320 15),(R (R (R Z1630 u16 16) u31 31) u160 160),(R u126 Z3003 126),(R u15 Z320 15)⟩,⟨Z613,(R u111 Z2002 111),Z3690,Z613⟩,⟨(R u84 (R u82 Z997 82) 84),Z2242,Z4076,(R u84 (R u82 Z997 82) 84)⟩,⟨(R (R Z1285 u81 81) u90 90),Z2678,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1404,(R (R Z2752 u119 119) u125 125),(R u1 Z101 1)⟩,⟨Z404,(R Z1796 u97 97),(R (R Z3119 u123 123) u128 128),Z404⟩,⟨Z700,Z2056,Z3916,Z700⟩,⟨(R u18 Z1081 18),Z2344,(R (R Z4129 u45 45) u109 109),(R u18 Z1081 18)⟩⟩,⟨⟨(R u84 Z186 84),Z1457,(R u63 Z2826 63),(R u84 Z186 84)⟩,⟨Z498,Z1894,(R u63 Z3238 63),Z498⟩,⟨(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143),(R u98 Z2148 98),(R (R Z4024 u45 45) u109 109),(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143)⟩,⟨(R (R Z1181 u95 95) u119 119),(R u111 Z2462 111),Z4165,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z275,Z1503,Z2946,Z275⟩,⟨Z548,(R u98 Z1949 98),Z3488,Z548⟩,⟨Z935,(R u111 Z2203 111),Z4053,Z935⟩,⟨Z1228,(R Z2616 u179 179),Z1228,Z1228⟩⟩,⟨⟨Z332,(R (R Z1655 u95 95) u128 128),(R u63 Z3024 63),Z332⟩,⟨Z617,Z2019,Z3854,Z617⟩,⟨(R u84 (R u82 Z1007 82) 84),Z2255,Z4105,(R u84 (R u82 Z1007 82) 84)⟩,⟨Z1349,(R u84 Z2682 84),Z1349,Z1349⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1426,(R u126 Z2787 126),(R u65 Z125 65)⟩,⟨(R u1 Z424 1),(R u98 Z1827 98),(R u63 Z3137 63),(R u1 Z424 1)⟩,⟨Z709,Z2060,Z3928,Z709⟩,⟨(R (R Z1150 u31 31) u151 151),(R u126 Z2371 126),Z4136,(R (R Z1150 u31 31) u151 151)⟩⟩,⟨⟨(R u1 Z205 1),Z1478,Z2901,(R u1 Z205 1)⟩,⟨Z512,(R u34 Z1910 34),(R u63 Z3270 63),Z512⟩,⟨Z817,(R u98 Z2157 98),Z4032,Z817⟩,⟨Z1191,(R u111 Z2468 111),Z1191,Z1191⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),Z1529,(R (R Z2959 u123 123) u125 125),(R (R Z296 u66 66) u86 86)⟩,⟨(R Z560 u79 79),(R (R Z1982 u47 47) u167 167),Z3500,(R Z560 u79 79)⟩,⟨(R u84 Z950 84),(R u111 Z2214 111),Z4059,(R u84 Z950 84)⟩,⟨Z1247,Z2636,Z1247,Z1247⟩⟩,⟨⟨Z345,(R u98 Z1735 98),(R u63 Z3031 63),Z345⟩,⟨(R u15 Z630 15),Z2031,Z3900,(R u15 Z630 15)⟩,⟨(R u84 (R u82 Z1011 82) 84),Z2261,Z4111,(R u84 (R u82 Z1011 82) 84)⟩,⟨(R (R Z1367 u31 31) u155 155),(R u84 Z2692 84),(R (R Z1367 u31 31) u155 155),(R (R Z1367 u31 31) u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1430,(R u63 Z2811 63),(R u65 Z129 65)⟩,⟨(R u65 Z443 65),(R u98 Z1837 98),(R u126 Z3222 126),(R u65 Z443 65)⟩,⟨Z720,Z2067,Z3934,Z720⟩,⟨(R (R Z1155 u31 31) u151 151),(R u127 (R u111 Z2414 111) 127),Z4154,(R (R Z1155 u31 31) u151 151)⟩⟩,⟨⟨(R u65 Z226 65),(R Z1494 u95 95),(R (R Z2909 u119 119) u128 128),(R u65 Z226 65)⟩,⟨(R u15 Z524 15),(R u98 Z1932 98),(R u63 Z3274 63),(R u15 Z524 15)⟩,⟨Z822,(R u98 Z2163 98),Z4039,Z822⟩,⟨(R u84 Z1214 84),Z2499,(R u84 Z1214 84),(R u84 Z1214 84)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z1547 u86 86) u90 90),Z2965,(R u15 Z309 15)⟩,⟨Z600,(R u111 Z1989 111),Z3632,Z600⟩,⟨Z960,Z2230,(R (R Z4069 u45 45) u109 109),Z960⟩,⟨Z1274,(R (R Z2645 u119 119) u123 123),Z1274,Z1274⟩⟩,⟨⟨Z353,Z1746,Z3071,Z353⟩,⟨Z652,Z2043,Z3906,Z652⟩,⟨Z1038,Z2267,Z4118,Z1038⟩,⟨(R (R Z1389 u95 95) u123 123),(R Z2724 u181 181),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1395,(R (R Z2748 u119 119) u125 125),(R u65 Z28 65)⟩,⟨Z401,Z1792,Z3111,Z401⟩,⟨Z671,Z2053,Z3913,Z671⟩,⟨(R (R Z1070 u81 81) u86 86),Z2275,(R (R Z4124 u45 45) u109 109),(R (R Z1070 u81 81) u86 86)⟩⟩,⟨⟨(R u84 Z177 84),Z1447,(R u63 Z2821 63),(R u84 Z177 84)⟩,⟨(R u65 Z452 65),Z1855,(R (R u126 (R Z3227 u125 125) 126) u128 128),(R u65 Z452 65)⟩,⟨(R (R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47) u143 143),(R u34 Z2122 34),(R (R Z3951 u45 45) u109 109),(R (R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47) u143 143)⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R (R Z2458 u16 16) u47 47) u176 176),Z4160,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z237 65),Z1500,Z2922,(R u65 Z237 65)⟩,⟨Z542,(R u98 Z1943 98),Z3325,Z542⟩,⟨(R Z828 u79 79),(R u111 Z2197 111),Z4046,(R Z828 u79 79)⟩,⟨(R u84 Z1225 84),Z2594,(R u84 Z1225 84),(R u84 Z1225 84)⟩⟩,⟨⟨Z323,(R (R (R Z1631 u16 16) u31 31) u160 160),(R (R Z3015 u90 90) u114 114),Z323⟩,⟨Z614,(R Z2007 u119 119),Z3745,Z614⟩,⟨(R u84 (R u82 Z998 82) 84),Z2252,Z4077,(R u84 (R u82 Z998 82) 84)⟩,⟨(R (R Z1286 u81 81) u90 90),Z2679,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1407,Z2753,(R u1 Z102 1)⟩,⟨Z405,(R u34 Z1800 34),(R (R Z3120 u123 123) u128 128),Z405⟩,⟨Z701,Z2057,Z3923,Z701⟩,⟨Z1129,(R (R Z2354 u45 45) u62 62),(R (R Z4130 u45 45) u109 109),Z1129⟩⟩,⟨⟨(R u84 Z187 84),Z1467,Z2859,(R u84 Z187 84)⟩,⟨(R (R Z509 u66 66) u90 90),(R (R Z1900 u97 97) u109 109),(R u63 Z3241 63),(R (R Z509 u66 66) u90 90)⟩,⟨Z814,(R u98 Z2151 98),Z4028,Z814⟩,⟨Z1182,(R u111 Z2463 111),Z1182,Z1182⟩⟩,⟨⟨Z282,Z1512,Z2947,Z282⟩,⟨Z554,(R u98 Z1950 98),Z3489,Z554⟩,⟨(R (R Z940 u17 17) u20 20),Z2205,Z4054,(R (R Z940 u17 17) u20 20)⟩,⟨(R Z1232 u86 86),(R Z2620 u179 179),(R Z1232 u86 86),(R Z1232 u86 86)⟩⟩,⟨⟨Z333,(R (R Z1656 u95 95) u128 128),(R u63 Z3025 63),Z333⟩,⟨Z618,Z2020,Z3866,Z618⟩,⟨(R u84 (R u82 Z1008 82) 84),Z2257,Z4108,(R u84 (R u82 Z1008 82) 84)⟩,⟨(R (R Z1363 u31 31) u155 155),(R u84 Z2683 84),(R (R Z1363 u31 31) u155 155),(R (R Z1363 u31 31) u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1427,(R u126 Z2793 126),(R u65 Z126 65)⟩,⟨(R u65 Z434 65),(R u98 Z1828 98),(R u63 Z3139 63),(R u65 Z434 65)⟩,⟨Z713,Z2061,Z3929,Z713⟩,⟨(R (R Z1151 u31 31) u151 151),(R u126 Z2374 126),Z4137,(R (R Z1151 u31 31) u151 151)⟩⟩,⟨⟨(R u1 Z206 1),Z1479,Z2904,(R u1 Z206 1)⟩,⟨(R u15 Z518 15),(R u34 Z1916 34),(R u63 Z3271 63),(R u15 Z518 15)⟩,⟨Z819,(R u98 Z2158 98),Z4034,Z819⟩,⟨Z1192,(R u111 Z2470 111),Z1192,Z1192⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),(R u126 Z1530 126),(R (R Z2960 u123 123) u125 125),(R (R Z298 u66 66) u86 86)⟩,⟨(R Z564 u79 79),(R (R Z1983 u47 47) u167 167),Z3559,(R Z564 u79 79)⟩,⟨(R u84 Z951 84),(R Z2220 u123 123),Z4061,(R u84 Z951 84)⟩,⟨Z1248,(R (R Z2641 u119 119) u123 123),Z1248,Z1248⟩⟩,⟨⟨(R Z348 u79 79),(R u98 Z1736 98),(R u63 Z3035 63),(R Z348 u79 79)⟩,⟨(R u15 Z632 15),Z2034,Z3901,(R u15 Z632 15)⟩,⟨(R u84 (R u82 Z1012 82) 84),Z2262,Z4112,(R u84 (R u82 Z1012 82) 84)⟩,⟨Z1370,(R u84 Z2693 84),Z1370,Z1370⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u84 Z1437 84),(R u63 Z2814 63),(R u65 Z130 65)⟩,⟨(R u65 Z446 65),(R u98 Z1839 98),(R u126 Z3223 126),(R u65 Z446 65)⟩,⟨Z721,Z2080,Z3935,Z721⟩,⟨Z1156,(R u127 (R u111 Z2416 111) 127),Z4155,Z1156⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z1495 u95 95) u125 125),(R (R Z2910 u119 119) u128 128),(R u65 Z227 65)⟩,⟨(R u15 Z525 15),(R u98 Z1936 98),Z3317,(R u15 Z525 15)⟩,⟨Z823,Z2166,(R (R Z4040 u45 45) u109 109),Z823⟩,⟨(R u84 Z1215 84),Z2525,(R u84 Z1215 84),(R u84 Z1215 84)⟩⟩,⟨⟨Z310,Z1606,(R u126 Z2992 126),Z310⟩,⟨Z603,Z1991,Z3633,Z603⟩,⟨Z961,Z2233,Z4070,Z961⟩,⟨Z1277,(R (R Z2646 u119 119) u123 123),Z1277,Z1277⟩⟩,⟨⟨(R (R Z377 u16 16) u136 136),Z1763,(R Z3092 u188 188),(R (R Z377 u16 16) u136 136)⟩,⟨(R (R Z666 u79 79) u109 109),Z2044,Z3907,(R (R Z666 u79 79) u109 109)⟩,⟨Z1063,Z2268,Z4119,Z1063⟩,⟨(R (R Z1390 u95 95) u123 123),Z2732,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
