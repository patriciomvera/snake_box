import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s2546965 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 136353267253326) (lf 90119) (lf 90119)) (lf 792729753094504590) (lf 16443482325) (lf 3309867)) (node (lf 113811198713999) (lf 11437260579666835947558) (lf 139103053717661) (lf 3342697)) (node (lf 120407060603019) (lf 3825606689) (lf 1630362445917470794) (lf 10469212184)) (node (lf 96218610196615) (lf 1679563) (lf 136904768684216) (lf 15435874339))) (node (node (node (lf 4765048839) (lf 133055537627226) (lf 4765048839) (lf 4765048839)) (lf 91882494582086001678942224) (lf 119311441649815) (lf 3350935)) (node (lf 10134659219) (lf 66524279136309) (lf 106994141352965631956762658) (lf 3359091)) (node (lf 17044242358287) (lf 1876181) (lf 1135037413527748780) (lf 16643981336)) (node (lf 7046832169) (lf 16174932173) (lf 1056863) (lf 15369355310))) (node (node (node (lf 11476770955) (lf 131956831289446) (lf 11476770955) (lf 11476770955)) (lf 11289920812058490978322) (lf 16711885015) (lf 3342663)) (node (lf 17044108140563) (lf 136351858458792) (lf 1612345848116068390) (lf 3375485)) (node (lf 2214797329) (lf 118210990497927) (lf 16309182643) (lf 131951865233436)) (node (lf 102815948431499) (lf 63228026200147) (lf 3293443) (lf 133053121708086))) (node (node (lf 17043571204107) (lf 4094074901) (lf 990912328639266970) (lf 3490139)) (node (lf 117657878806662) (lf 103916399599773) (lf 108807456308923179341512744) (lf 10939924496)) (node (lf 1482921) (lf 15638143177) (lf 9298276040563618513108) (lf 868382)) (node (lf 11879686285) (lf 1089988771796639890) (lf 3408159) (lf 14630469699)))) (node (node (node (node (lf 1335431) (lf 15369683030) (lf 1335431) (lf 1335431)) (lf 96218677297294) (lf 52232775721043) (lf 3522863)) (node (lf 927820697673220230) (lf 101717107957927) (lf 6376087631) (lf 3457387)) (node (lf 981870491076804746) (lf 11806492702015035408416) (lf 1941613) (lf 11677319192)) (node (lf 100617059360903) (lf 14832738445) (lf 1990875) (lf 16107044899))) (node (node (node (lf 11208417415) (lf 15436914790) (lf 11208417415) (lf 11208417415)) (lf 132503030849705) (lf 118761685827734) (lf 3473729)) (node (lf 12013723795) (lf 66524279136281) (lf 860261) (lf 3277173)) (node (lf 86441664369572614550765582) (lf 56630151028807) (lf 13577380161132188991536) (lf 10940022812)) (node (lf 15637749927) (lf 13893181585) (lf 8658067577) (lf 133052584837166))) (node (node (node (lf 13624270987) (lf 16107044970) (lf 13624270987) (lf 13624270987)) (lf 102816485367955) (lf 1794139) (lf 3457359)) (node (lf 47832447000599) (lf 12550824107) (lf 127558852821158) (lf 3539325)) (node (lf 352291) (lf 127008023044231) (lf 66528306159701) (lf 286750)) (node (lf 837765199679471754) (lf 63227757748243) (lf 3482023) (lf 13825949774))) (node (node (lf 25840603766799) (lf 12685090997) (lf 68725718605853) (lf 3162467)) (node (lf 84628054252200188107210760) (lf 139100905906333) (lf 132506789404841) (lf 9664225296)) (node (lf 1876149) (lf 58829979639883) (lf 66527500640313) (lf 16912449566)) (node (lf 8707709976289488486540) (lf 6241820755) (lf 3522847) (lf 16107044931)))) (node (node (node (node (lf 89070240874630) (lf 133055269191766) (lf 89070240874630) (lf 89070240874630)) (lf 3288719377) (lf 52232641470535) (lf 3309875)) (node (lf 1204243) (lf 828762948696850582) (lf 6375989279) (lf 3342701)) (node (lf 6936696433977169445004) (lf 680003) (lf 68726792478765) (lf 13825064984)) (node (lf 6715398561535624495238) (lf 1504253957890457670) (lf 2072701) (lf 16643981347))) (node (node (node (lf 1138699) (lf 16108003440) (lf 1138699) (lf 1138699)) (lf 1080961229026328720) (lf 48934106603545) (lf 3178821)) (node (lf 14161436819) (lf 8120639529) (lf 1908965) (lf 3375481)) (node (lf 18144022470673) (lf 56630151012359) (lf 16175145137) (lf 10469531676)) (node (lf 15637881001) (lf 1974477) (lf 1056889) (lf 113261912113206))) (node (node (node (lf 7453250302387237781643) (lf 133057014022256) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 8929043885775664726162) (lf 50033349713947) (lf 3359063)) (node (lf 30238650327047) (lf 1548349) (lf 1908841) (lf 3441023)) (node (lf 1400995) (lf 5973286983) (lf 112434528969722038816768052) (lf 1523742)) (node (lf 3020251149) (lf 102158438020455122562727954) (lf 3244303) (lf 1876154))) (node (node (lf 43432789794827) (lf 16443220149) (lf 14832853149) (lf 3408231)) (node (lf 50029859676187) (lf 516151) (lf 136905372803241) (lf 9664503824)) (node (lf 56628540153895) (lf 120410416455883) (lf 13872528070709319761976) (lf 1523875)) (node (lf 26941189316623) (lf 7852499029) (lf 3260709) (lf 117661569302606)))) (node (node (node (node (lf 2617368583) (lf 15369715802) (lf 2617368583) (lf 2617368583)) (lf 7583703085) (lf 12617996333166656798742) (lf 3473719)) (node (lf 5570224147) (lf 101167352037526) (lf 14765719712) (lf 3441009)) (node (lf 8117414155484147122316) (lf 1679561) (lf 110016824881924623227781164) (lf 15435874328)) (node (lf 3825541159) (lf 13893198023) (lf 14020102025498824900668) (lf 12483674158))) (node (node (node (lf 2885902347) (lf 16644874360) (lf 2885902347) (lf 2885902347)) (lf 63225610018867) (lf 66526426767385) (lf 3342661)) (node (lf 117110136348821) (lf 101717040857256) (lf 57731273482311) (lf 3473785)) (node (lf 2214846481) (lf 98531217821732469624815622) (lf 1666395641519816786) (lf 10469810204)) (node (lf 10994466657705893576714) (lf 1974417) (lf 3195139) (lf 15369420854))) (node (node (node (lf 95118293082253) (lf 138554706460786) (lf 95118293082253) (lf 95118293082253)) (lf 4094074931) (lf 12765570287405265141786) (lf 3490135)) (node (lf 84023517546404981246148614) (lf 8389107757) (lf 66527500755017) (lf 9663873040)) (node (lf 1384611) (lf 14564270279) (lf 136905641320629) (lf 14630469662)) (node (lf 7315365933) (lf 133605361377491) (lf 3244315) (lf 16241868914))) (node (node (lf 81605370723237347941498886) (lf 31339772796967) (lf 14832803997) (lf 3539303)) (node (lf 10404368996933625331722) (lf 4228309023) (lf 9150666052578913616040) (lf 131951059927056)) (node (lf 88858040197222780681601030) (lf 6241755211) (lf 136905574121688) (lf 14362632278)) (node (lf 11142112669538808283150) (lf 14295916693) (lf 3211559) (lf 126457662455886))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 138552290541646) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 96768768688294) (lf 14832803989) (lf 3326251)) (node (lf 113811198697611) (lf 11437260579666835947542) (lf 139103053652125) (lf 3359083)) (node (lf 120409073885339) (lf 11806492702015303909424) (lf 1630362445917470762) (lf 245784)) (node (lf 127005338443943) (lf 1810637) (lf 2072819) (lf 15436374118))) (node (node (node (lf 10134610055) (lf 136354072559706) (lf 10134610055) (lf 10134610055)) (lf 97318524526737) (lf 118211661586583) (lf 3375425)) (node (lf 12013707411) (lf 3825655849) (lf 133056209641634) (lf 3391859)) (node (lf 86440483642843358226989070) (lf 125358554317000) (lf 1974385) (lf 16912449560)) (node (lf 7046897705) (lf 13893214353) (lf 1056831) (lf 126455514972206))) (node (node (node (lf 13624254603) (lf 133056342933606) (lf 13624254603) (lf 13624254603)) (lf 102816619602099) (lf 136903762043081) (lf 3359055)) (node (lf 17044108140551) (lf 12685107379) (lf 1612345298024710182) (lf 3391869)) (node (lf 10805813393) (lf 127008023109831) (lf 133605898215603) (lf 133051376877596)) (node (lf 102816082649227) (lf 63227623530515) (lf 3326211) (lf 136351656640566))) (node (node (lf 43431850270731) (lf 7852236853) (lf 1810525) (lf 3539291)) (node (lf 117659959222418) (lf 139100906021037) (lf 108807751488355205353373736) (lf 95667175669776)) (node (lf 1876137) (lf 1663051) (lf 9150688575524852891828) (lf 16107044894)) (node (lf 15906250925) (lf 1089990970819895442) (lf 3440927) (lf 1876035)))) (node (node (node (node (lf 1204363) (lf 126458199326806) (lf 1204363) (lf 1204363)) (lf 1450033) (lf 48934106587159) (lf 3211569)) (node (lf 9731956877) (lf 101717107957911) (lf 6376087583) (lf 3506539)) (node (lf 1286173) (lf 11806492700915523780640) (lf 68727060930667) (lf 12214255640)) (node (lf 127005875364007) (lf 1695823) (lf 1990843) (lf 16107462768))) (node (node (node (lf 13355901063) (lf 868453) (lf 13355901063) (lf 13355901063)) (lf 132503030849681) (lf 118211594469526) (lf 3506497)) (node (lf 14161207443) (lf 3825639449) (lf 893029) (lf 3309941)) (node (lf 86441664369572064459407374) (lf 56630687899719) (lf 1657395039200706608) (lf 95667980976156)) (node (lf 12416589993) (lf 1974479) (lf 8658067569) (lf 136351119769646))) (node (node (node (lf 11476885643) (lf 16241279082) (lf 11476885643) (lf 11476885643)) (lf 102816619585683) (lf 51133398278219) (lf 3490127)) (node (lf 30238650327059) (lf 12550824091) (lf 1044962122311188646) (lf 3359103)) (node (lf 417827) (lf 963883583378350214) (lf 66528306159669) (lf 1335326)) (node (lf 1417261) (lf 63228026183699) (lf 3514795) (lf 14362820694))) (node (node (lf 43432789811215) (lf 12416622741) (lf 14832853205) (lf 3309923)) (node (lf 1269787) (lf 1135011022429913244) (lf 136904835915977) (lf 113259361976336)) (node (lf 1026919682631073954) (lf 50033081278475) (lf 13872528070710125199448) (lf 12214255651)) (node (lf 1433647) (lf 7852433491) (lf 3178789) (lf 16241279043)))) (node (node (node (node (lf 1105927) (lf 136353804124246) (lf 1105927) (lf 1105927)) (lf 7583703087) (lf 47834326425623) (lf 3326259)) (node (lf 1812111379) (lf 101167352135846) (lf 1810649) (lf 3285391)) (node (lf 8117288054694580748428) (lf 811075) (lf 68727060930637) (lf 14362001432)) (node (lf 8486285992611741450374) (lf 1504253957890457614) (lf 68727329366109) (lf 16644333688))) (node (node (node (lf 1812062219) (lf 16241279077) (lf 1812062219) (lf 1812062219)) (lf 1080961229026295952) (lf 48934106505241) (lf 3195205)) (node (lf 7748434236364146507923) (lf 8120639513) (lf 1941733) (lf 3408249)) (node (lf 2214846493) (lf 56630687883271) (lf 132506990739632) (lf 113260167282716)) (node (lf 1400875) (lf 1679505) (lf 1056881) (lf 117659958689846))) (node (node (node (lf 86321394720907) (lf 136355548954736) (lf 86321394720907) (lf 86321394720907)) (lf 8929061900174174208146) (lf 12765570287955625001034) (lf 3408215)) (node (lf 47830836371463) (lf 4094074909) (lf 66528037642343) (lf 3473791)) (node (lf 1466531) (lf 7047028807) (lf 112434676557187076642734132) (lf 548894)) (node (lf 7315234859) (lf 120410953392339) (lf 3211543) (lf 15436562534))) (node (node (lf 25840603750407) (lf 16443154581) (lf 121510733455517) (lf 3424615)) (node (lf 50029859659795) (lf 516143) (lf 136904835670185) (lf 15369109520)) (node (lf 56628540203047) (lf 113813212455051) (lf 136905641238745) (lf 13825064995)) (node (lf 11142112670088899674150) (lf 14564368595) (lf 3309861) (lf 119860592590926)))) (node (node (node (node (lf 4764852231) (lf 126458467762266) (lf 4764852231) (lf 4764852231)) (lf 3288670225) (lf 12617996332616565440534) (lf 3506487)) (node (lf 3422773267) (lf 100617260679318) (lf 1859683) (lf 3457393)) (node (lf 8117414157133615890572) (lf 1745097) (lf 139104396091565) (lf 868376)) (node (lf 7046766631) (lf 13893165199) (lf 14020102025498824769596) (lf 113261375242286))) (node (node (node (lf 5033385995) (lf 16912449637) (lf 5033385995) (lf 5033385995)) (lf 63225475784723) (lf 14564384981) (lf 3162439)) (node (lf 116560313360530) (lf 136351858475188) (lf 57731273482279) (lf 3539321)) (node (lf 18143888220177) (lf 118211393167559) (lf 1666395641519816754) (lf 15369207836)) (node (lf 10994736873683535806474) (lf 1080977173958426768) (lf 3227907) (lf 126456051843126))) (node (node (node (lf 918820095555379338) (lf 138555109113976) (lf 918820095555379338) (lf 918820095555379338)) (lf 7852171315) (lf 14832853203) (lf 3539287)) (node (lf 118209782145171) (lf 8389107741) (lf 66527500754985) (lf 85771570872336)) (node (lf 1417379) (lf 15638012103) (lf 139104933028053) (lf 827422)) (node (lf 11879686315) (lf 120410953375891) (lf 3293467) (lf 16644522104))) (node (node (lf 96216999387275) (lf 31339772796951) (lf 16980353229) (lf 3178857)) (node (lf 102814874558611) (lf 4228243487) (lf 59930565173291) (lf 133050571571216)) (node (lf 88859811084653856798556166) (lf 7315497035) (lf 136905574121656) (lf 14630469667)) (node (lf 97318524510375) (lf 14832836821) (lf 3309863) (lf 13825294414))))) (node (node (node (node (node (lf 1138823) (lf 119861129461846) (lf 1138823) (lf 1138823)) (lf 96768768688270) (lf 16443416725) (lf 3457327)) (node (lf 113811198697607) (lf 11437260579666835849238) (lf 9298154428528259072156) (lf 3391851)) (node (lf 120409073868947) (lf 11806492702015303909408) (lf 1630362445917274154) (lf 286744)) (node (lf 100616656707719) (lf 1941709) (lf 2072795) (lf 868387))) (node (node (node (lf 11208351879) (lf 138553095848026) (lf 11208351879) (lf 11208351879)) (lf 132503030849709) (lf 118761685926086) (lf 3408193)) (node (lf 14161191059) (lf 3825655833) (lf 1876069) (lf 3424627)) (node (lf 86441664369572614550798358) (lf 1630279) (lf 62129722695729) (lf 10469228572)) (node (lf 11879653543) (lf 1695945) (lf 778303) (lf 11677810734))) (node (node (node (lf 10403045515) (lf 136354877866086) (lf 10403045515) (lf 10403045515)) (lf 100617462112403) (lf 16711885013) (lf 3408207)) (node (lf 30238650343447) (lf 12685107371) (lf 128108608413863) (lf 3416479)) (node (lf 10805805200) (lf 118211393151111) (lf 2007157) (lf 136349911810076)) (node (lf 783720904639398026) (lf 63228026216531) (lf 3350935) (lf 138550679928886))) (node (node (lf 17043571204103) (lf 12416622771) (lf 68725718605909) (lf 3318163)) (node (lf 117659959222406) (lf 139100906021021) (lf 136905372803303) (lf 100065222246416)) (node (lf 1482925) (lf 50033081294923) (lf 9298262528114529304756) (lf 16241279006)) (node (lf 12684992653) (lf 1744981) (lf 3473695) (lf 15435874371)))) (node (node (node (node (lf 1335435) (lf 14362165334) (lf 1335435) (lf 1335435)) (lf 3288719405) (lf 52232775721031) (lf 3162419)) (node (lf 11879456909) (lf 101717107859607) (lf 6376054863) (lf 3178861)) (node (lf 85837127663781805736280084) (lf 581699) (lf 62129722712109) (lf 1523736)) (node (lf 127005338427527) (lf 52232104534087) (lf 1794235) (lf 16241279011))) (node (node (node (lf 13356032135) (lf 1876074) (lf 13356032135) (lf 13356032135)) (lf 132503030833297) (lf 1777753) (lf 3522881)) (node (lf 12013756563) (lf 8120639541) (lf 958565) (lf 3342709)) (node (lf 1318945) (lf 56630687948871) (lf 1657395039200673840) (lf 100066027552796)) (node (lf 15637815465) (lf 1695889) (lf 1056893) (lf 138550143057966))) (node (node (node (lf 13624369291) (lf 16643981418) (lf 13624369291) (lf 13624369291)) (lf 133603213631667) (lf 51133398278171) (lf 3293523)) (node (lf 47830836371475) (lf 12550758555) (lf 127558852591782) (lf 3383707)) (node (lf 811043) (lf 1035941177416278150) (lf 68727329415253) (lf 11677319198)) (node (lf 3288703019) (lf 102157552558725185994768402) (lf 3547567) (lf 14631256154))) (node (node (lf 43433863553039) (lf 16443187381) (lf 14832853197) (lf 3342691)) (node (lf 17044376608787) (lf 1135011022429847708) (lf 136904835915945) (lf 117657408552976)) (node (lf 1368103) (lf 58829174300683) (lf 13872528070710125199416) (lf 12215148598)) (node (lf 26941189349415) (lf 5704933397) (lf 3195173) (lf 16643981379)))) (node (node (node (node (lf 1006706695) (lf 138552827412566) (lf 1006706695) (lf 1006706695)) (lf 62125695688721) (lf 12617996333166656897094) (lf 3359031)) (node (lf 1812127763) (lf 101167352135830) (lf 1810593) (lf 3375473)) (node (lf 8117414157133615939732) (lf 696397) (lf 68727060930605) (lf 14630469656)) (node (lf 8486322021408760414342) (lf 1504253957890424846) (lf 68727329366077) (lf 16912449571))) (node (node (node (lf 2885804043) (lf 16242221170) (lf 2885804043) (lf 2885804043)) (lf 1080961228892078224) (lf 66526426882073) (lf 3227973)) (node (lf 99516339626131) (lf 136901614297269) (lf 2007269) (lf 3424633)) (node (lf 18144022437905) (lf 98530627489893313900199942) (lf 1990771) (lf 117658213859356)) (node (lf 58827026571307) (lf 1974473) (lf 3162371) (lf 119858981978166))) (node (node (node (lf 95118293049483) (lf 138554572243056) (lf 95118293049483) (lf 95118293049483)) (lf 1482805) (lf 12765570287955625000986) (lf 3424599)) (node (lf 47832447049751) (lf 8389107765) (lf 62129454243913) (lf 3506559)) (node (lf 1859747) (lf 7047159881) (lf 139104933028083) (lf 13825064990)) (node (lf 4094042157) (lf 133605092925651) (lf 3490073) (lf 1523818))) (node (node (lf 43432789794823) (lf 9002857885867424759956) (lf 121510733389981) (lf 3457383)) (node (lf 50029859659787) (lf 516127) (lf 8855486620552901755048) (lf 126453501706256)) (node (lf 56628003266567) (lf 120410416439435) (lf 136905641107641) (lf 13825761358)) (node (lf 11142112670088899674126) (lf 14832804051) (lf 3326245) (lf 13825253454)))) (node (node (node (node (lf 2617434119) (lf 14630600794) (lf 2617434119) (lf 2617434119)) (lf 7583703081) (lf 119311441748167) (lf 3522871)) (node (lf 5570256915) (lf 1515577) (lf 63229100089443) (lf 3482023)) (node (lf 18144022454287) (lf 1876169) (lf 1135039063399366860) (lf 16107044888)) (node (lf 3825606697) (lf 113813011087502) (lf 14020102025498287898684) (lf 117659421818926))) (node (node (node (lf 5033517067) (lf 16913309820) (lf 5033517067) (lf 5033517067)) (lf 63225610002451) (lf 136903762043093) (lf 3211591)) (node (lf 116560313417877) (lf 1116994424628740264) (lf 1612345848116297798) (lf 3187075)) (node (lf 2214830105) (lf 127007486189767) (lf 1666395641519685682) (lf 126454307012636)) (node (lf 102816082665643) (lf 1728595) (lf 3260675) (lf 12214681654))) (node (node (lf 918828891648401546) (lf 4094107701) (lf 14698569931) (lf 3359067)) (node (lf 118209782145159) (lf 11658900734476825231388) (lf 66528037642313) (lf 9663922192)) (node (lf 1482915) (lf 1777865) (lf 139104933028021) (lf 1875998)) (node (lf 12684992683) (lf 1089990970954121427) (lf 3522845) (lf 16912957564))) (node (node (lf 113809185431691) (lf 31339772698647) (lf 14832738461) (lf 3211625)) (node (lf 120407060603027) (lf 4228325425) (lf 59930564976683) (lf 136349106503696)) (node (lf 88859811120682653817520134) (lf 5167996941) (lf 136905573990584) (lf 14631067738)) (node (lf 97318524477583) (lf 16443449557) (lf 3162411) (lf 131955220676686))))) (node (node (node (node (node (lf 1204359) (lf 14362124374) (lf 1204359) (lf 1204359)) (lf 96768768655502) (lf 1761367) (lf 3506479)) (node (lf 783705509597364358) (lf 11437260579116744491030) (lf 6376087639) (lf 3441003)) (node (lf 120409073868939) (lf 11806492702015303843872) (lf 1630361895557480490) (lf 1335320)) (node (lf 127005875314855) (lf 1679501) (lf 2072763) (lf 1335402))) (node (node (node (lf 13355835527) (lf 15435874405) (lf 13355835527) (lf 13355835527)) (lf 97318524493969) (lf 118761685926038) (lf 3440961)) (node (lf 10403111059) (lf 8120639543) (lf 827491) (lf 3473779)) (node (lf 86441664369572614550798350) (lf 47834058006599) (lf 1657395039200706664) (lf 10469269532)) (node (lf 12416524455) (lf 16174932169) (lf 210015311609918) (lf 131953073193006))) (node (node (node (lf 11476787339) (lf 138553901154406) (lf 11476787339) (lf 11476787339)) (lf 133602945179827) (lf 16711885001) (lf 3440975)) (node (lf 47830836387863) (lf 12685107355) (lf 127558852821190) (lf 3441021)) (node (lf 319523) (lf 127007486173319) (lf 68727597867123) (lf 138548935098396)) (node (lf 837764100167843978) (lf 50033618214931) (lf 3449251) (lf 1523779))) (node (node (lf 43431850270727) (lf 16443154611) (lf 68725718605901) (lf 3514795)) (node (lf 84628054252200188107210772) (lf 139100905971869) (lf 132506789404873) (lf 12483428368)) (node (lf 1876141) (lf 58829979623499) (lf 2039929) (lf 16643981342)) (node (lf 15906349229) (lf 5973385299) (lf 3490079) (lf 868419)))) (node (node (node (node (lf 1335443) (lf 131955757547606) (lf 1335443) (lf 1335443)) (lf 3288719401) (lf 48934106488855) (lf 3277107)) (node (lf 11879587985) (lf 100617327796375) (lf 6376054815) (lf 3244397)) (node (lf 85837127663781805736280076) (lf 614467) (lf 68726792478797) (lf 548888)) (node (lf 127005875298439) (lf 43435743043599) (lf 138554707230906) (lf 16241680498))) (node (node (node (lf 7305658333200028598407) (lf 16107044965) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 797232803100295312) (lf 66526426882133) (lf 3547567)) (node (lf 14161240211) (lf 3825541145) (lf 1876195) (lf 3252619)) (node (lf 18144022470681) (lf 47834057990151) (lf 16175177961) (lf 12483526684)) (node (lf 12416524425) (lf 16174932113) (lf 8658034801) (lf 12483739702))) (node (node (node (lf 13624500363) (lf 16912449642) (lf 13624500363) (lf 13624500363)) (lf 133602945163411) (lf 51133398212635) (lf 3342675)) (node (lf 47832446984211) (lf 846779546229620890) (lf 127008761233574) (lf 3408255)) (node (lf 1368227) (lf 1035945575462789254) (lf 68727329415221) (lf 12214255646)) (node (lf 4094009387) (lf 102158438002440724053245970) (lf 3383707) (lf 1523813))) (node (node (lf 25840603750411) (lf 12685058197) (lf 16980353243) (lf 3359079)) (node (lf 17044376608779) (lf 1135011022027194524) (lf 136905372803273) (lf 119856431841296)) (node (lf 56628003282983) (lf 58829979607051) (lf 13872528070710125068344) (lf 1523747)) (node (lf 26941189349391) (lf 6241853525) (lf 3227941) (lf 16912449603)))) (node (node (node (node (lf 1543626759) (lf 14630559834) (lf 1543626759) (lf 1543626759)) (lf 3288702993) (lf 12617996333166656897046) (lf 3424567)) (node (lf 3422740499) (lf 828762948696850582) (lf 1777825) (lf 3408241)) (node (lf 8117414157133615939724) (lf 11953940565911115726914) (lf 110016382146554406048989228) (lf 1875992)) (node (lf 1384489) (lf 12322848423038629232654) (lf 14020102025498824900700) (lf 16912769148))) (node (node (node (lf 5033287691) (lf 16643981413) (lf 5033287691) (lf 5033287691)) (lf 1466419) (lf 66526426865689) (lf 3293509)) (node (lf 117108525670547) (lf 136901614297257) (lf 1892455) (lf 3449251)) (node (lf 2214846489) (lf 98531217785703672605851654) (lf 64329148424243) (lf 119857237147676)) (node (lf 58827026554891) (lf 1646737) (lf 3187075) (lf 12214640694))) (node (node (node (lf 112710479093899) (lf 136355683172466) (lf 112710479093899) (lf 112710479093899)) (lf 3825639475) (lf 12765570287955624935450) (lf 3473751)) (node (lf 47832446984199) (lf 4094009373) (lf 62129454243881) (lf 3539327)) (node (lf 10773348927599370633250) (lf 1646791) (lf 136905641320661) (lf 14362001438)) (node (lf 7315267629) (lf 118211795902611) (lf 3522841) (lf 16107651184))) (node (node (lf 43433863667727) (lf 1499191) (lf 16980353237) (lf 3506535)) (node (lf 10404098780955983101962) (lf 4228309039) (lf 9150634525732254580904) (lf 9664544784)) (node (lf 56628540137479) (lf 119860459298954) (lf 136904835801273) (lf 14362001443)) (node (lf 11142112670088899641358) (lf 16443416787) (lf 3162407) (lf 15369617486)))) (node (node (node (node (lf 4764917767) (lf 131956025983066) (lf 4764917767) (lf 4764917767)) (lf 7583703057) (lf 119311441748119) (lf 3277117)) (node (lf 5570453523) (lf 3825655861) (lf 106993846205060452603936802) (lf 3539313)) (node (lf 18144022421519) (lf 1745101) (lf 1080994217999302828) (lf 16241279000)) (node (lf 3288670217) (lf 1695949) (lf 1139544861982818492) (lf 119858445107246))) (node (node (node (lf 9597722763) (lf 15435907174) (lf 9597722763) (lf 9597722763)) (lf 11289650596080848748562) (lf 14564384969) (lf 3293511)) (node (lf 1237015) (lf 136351858475176) (lf 1612345848116297766) (lf 3219847)) (node (lf 2214830097) (lf 127008023060679) (lf 1666395090623021106) (lf 10469851164)) (node (lf 96218878664843) (lf 63227757764691) (lf 3285391) (lf 131953610063926))) (node (node (lf 1171471) (lf 7852204085) (lf 14698504347) (lf 3391835)) (node (lf 100065692762246) (lf 103916399665309) (lf 66528037642281) (lf 9663963152)) (node (lf 1417385) (lf 1908937) (lf 136905641074869) (lf 15435874334)) (node (lf 12685025453) (lf 981902380739747986) (lf 3359007) (lf 14362001475))) (node (node (lf 96216999387271) (lf 30239992635415) (lf 16980353181) (lf 3309929)) (node (lf 102814874558603) (lf 4094107697) (lf 58830516477995) (lf 138548129792016)) (node (lf 100617059377319) (lf 7315628109) (lf 1121530463204868280) (lf 1876003)) (node (lf 96218744414351) (lf 14564368533) (lf 3244331) (lf 133054732320846))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x217610f82130dc5 0x217e18683130979 0xc8a430c2b30e39 0xd5c1ce486386ba) (w 0x219e42e852c90cb 0x19ba434c06903e9 0x1b342ef486b8d9a 0x188a436c6230bbf)) (q (w 0x172435c486f8d9a 0x18b2438c6750ada 0x172c315462d8b9a 0x1ad2315c5e70612) (w 0x189e31388738d6e 0x21d635a86b70d31 0x169a43bc4d30ad5 0x1ac243cc5cf0d96))) (q (q (w 0xacc2b7487b8d9a 0x21fe36686ca90fb 0x21dc25e886b0d61 0x172433a488189a6) (w 0x1ac2442c4c31107 0x221e2d3887f90fe 0x1ac42b6488990ee 0x21ee43d86149117)) (q (w 0x13e2438c871097d 0xe04431488d8352 0x22463668694911f 0x169c29688938d96) (w 0xe8c1d48322912b 0x17a62e685e88753 0x1c6244bc17303e5 0x84c18448998566)))) (q (q (q (w 0x227636a85a69137 0x179244fc5e70b96 0xe72450c6050d3a 0x134c43348a3911e) (w 0x2296179879890cf 0x1832453c5690a59 0xa9c140460d8d7a 0x22ae1c285329153)) (q (w 0x149c337c8910cdd 0x22be2728532915b 0x1322447c3f3111d 0x1de400848b18316) (w 0x22d634e86489167 0x185a325c6670c95 0x1b1431246178b8e 0x22de18386258d86))) (q (q (w 0x4245cc4870eb1 0x197207ec0fd0202 0x3f43e648bb8d9a 0x1df400840fd8ee2) (w 0x40c07d80ff0efb 0x22ec36040fd81fa 0x22fe3cb8010917b 0x18e23b8c7710021)) (q (w 0x23062fa83170b8a 0x230e23683a50645 0xc8a368c6d10b4d 0x181223dc47b08ee) (w 0xe7c19148c58b92 0x1d5424787f0918f 0x124424687569193 0x1b3430a48c99192))))) (q (q (q (q (w 0xa14465c6230c2b 0x186e2e5861a919b 0x1952467c5e7050a 0x23462f186558d6e) (w 0x1ac4469c6cd0ca1 0x235e30b85e291ab 0x1b4a3b6c76d0021 0x18162d386050d3a)) (q (w 0x173430448d983ee 0x182632a86468b9b 0x236e3d982a71025 0x1b0a46ec18b0535) (w 0x172c2f348df8d8a 0x179e43786508b97 0x17c412085bf0c1d 0x20243bc816a8b7f))) (q (q (w 0x1de631883168ca3 0x1e5e41e879702d5 0x17160ab85c50be9 0x1d3a2fac0450411) (w 0xf6c21348e185e2 0x23961da847a91c7 0x194c473c6c50cbd 0x13bc1d8832291d3)) (q (w 0x23ae2be85810ab6 0x15e2476c5b11025 0x22d42f245558aaa 0x1d941e2875891df) (w 0x23ce441865691e3 0x23d63ae848f1011 0x1d3247bc6b70c8d 0x1d5a47cc79b0922)))) (q (q (q (w 0x122c40248b99172 0x82245cc8b9091e 0x21bc36548fb8316 0xb6c365c5a7060e) (w 0x16342c588f090df 0x1cac16d87ac91e3 0x1cfc16d884e91fb 0xbd4179874c91ff)) (q (w 0x1d9c24588229203 0x241626984c09207 0x241e3b384911001 0x24263b3848f1025) (w 0x18ae17a862b0251 0x1d823bac7750021 0x24363b2890b893a 0x20c487c1c30409))) (q (q (w 0x7dc45081289223 0xf5c21348a185f6 0x64e0a781929227 0x2456299835f09ed) (w 0x4a236ac6670da9 0x12d42bd4917913e 0x172434d49198962 0x1a0e36686828d37)) (q (w 0x58415d491b8d62 0x84418442bb857e 0x1a9635b86a4857f 0x24761ce838106ed) (w 0xc12366c6cd0d41 0x206a312c59b0c4a 0x1b0248fc7b502e6 0x1b3434a49218d06)))))) (q (q (q (q (q (w 0x249635885709247 0x1ad42cd85c70d8d 0x148625985208b8f 0x17ac35ac6bd0b69) (w 0x6dc493c1570006 0x151c3b34929836a 0x24b636286a29257 0x24be29d86cd0d61)) (q (w 0x1a8e35186c50ce1 0x1da2498c2a71099 0xa94389492b9256 0x16dc2da80029267) (w 0x16de1ab834e8b6b 0x14f234bc8df0d2d 0x21ec2b849358a8e 0x16dc1ce487b850a))) (q (q (w 0x24de0ed81c68b6f 0x24e615282a70e41 0xc8a49dc2a90e05 0x151c2cd43a7874e) (w 0x24fe0b984c2927b 0x24922e4c5c90c31 0x2244321461989a6 0x158e1fe85628c87)) (q (w 0x812344c69d0d11 0x812448c1dd03be 0x172433a4941834a 0x19d636286848b93) (w 0x12f2342c3f707c1 0x151c401494389a2 0x230e23588c2928b 0x84437c49478932)))) (q (q (q (w 0x7ac10989498f4e 0x252642e89489297 0xc8a4a6c50b0b39 0x10ac213833b0876) (w 0x25461ac834c929f 0x10a24a9c42b084e 0x10a24aac43f0676 0x253c19183f30732)) (q (w 0x142c295495792aa 0x1ade35b867292b3 0x256e0c981a70529 0xc8a4aec3430739) (w 0xb4215495f88da 0x59411a49618052 0x223e447842892c7 0xdda4b2c3fd0645))) (q (q (w 0xc8a4b3c04d08be 0x10aa4b4c43b087e 0x111c191496b868a 0x25be11b829a92db) (w 0x14e24b8c15f0581 0x1a8624e85cf0d42 0x15e42c0826d0ac9 0x257e235895e92e7)) (q (w 0x25d62a384350add 0x8c6119815f0461 0x1602119c5450af1 0x6c427a497789a2) (w 0x13024bcc5790afa 0x19be2d0852d0cde 0x14124bdc1ad0b01 0xe94463497d8d12))))) (q (q (q (q (w 0x256e4ad829a918f 0x1672383c7070021 0x18c22e7c5cf0d82 0x18c618b80030d6a) (w 0x1ad621383f50931 0xc8a0acc1590021 0x12d44b9497f876a 0xe0c24c49818af2)) (q (w 0x230646081569307 0x1e724c2c35d0931 0x1e7a4c3c79b091a 0xd2a4c4c79d090e) (w 0x93414d498b86b2 0x15e40d8857c931b 0x264603486e4931f 0x4922dfc5bf02ad))) (q (q (w 0x17824c9c48f018e 0x21fc2b749958d8a 0x265e2a3887f8b4e 0x114c4ccc8e70d9d) (w 0xdac318499b8b4e 0xd5c266436586ca 0x1104213436b86be 0xa0c46b8128933b)) (q (w 0x16b416d830491af 0x12640a183ba933f 0x19724d0c31f0636 0x197622985cf8b9e) (w 0x197a4d1c50b0a01 0x11144b6465f932a 0x26561d8897e92db 0x26961b480f108ad)))) (q (q (q (w 0x269e36c81310e01 0x8224d4c3430855 0x186c32c49419282 0x105c46881288c37) (w 0x61c27484c891a3 0x227e44f81249357 0x1b562d386d50cb1 0x1b3a4d6c6cf0b4d)) (q (w 0x169c361c6c30d8a 0xc5a367c5970d8b 0x22b425e46398c72 0x26be2978578915b) (w 0x167232cc6670cb1 0x149a361c5a70d86 0x18724d8c87710ea 0xa0c36b861d8c5e))) (q (q (w 0xac21349b38b4e 0x1b4c2d349b5884a 0xa1a34ec69d0da7 0x10b42c049b78c3a) (w 0x26d41a684249373 0x26f621684249377 0xac14c49bf864a 0xadc2c049c1805a)) (q (w 0x271622089789387 0x169a4e3c0d50249 0xacc38448939126 0x272e26984bc9393) (w 0x13b426481a70b01 0x273e0c384c8939b 0x18d418b49d189da 0x149c34b85968c6b))))))) (q (q (q (q (q (q (w 0x1324016834a93a7 0xd1c26749d5898e 0x131c44684ce93af 0x27662728578911b) (w 0xc5a4edc1a909e9 0x4f418246378c6e 0x66c27149dd8566 0x26ea0cdc4bd0986)) (q (w 0x199c33049df8882 0x278606a82828cc3 0x26ea4f1c05d0231 0x261e4c389e58876) (w 0x1922339c8f70ce5 0x1a761c886498d3a 0x23de2d3899908a9 0x10924ccc32d0721))) (q (q (w 0x1ac48b49e78686 0x27ae035812693d3 0x1b8a4f6c2a50611 0xeb443349ef80d6) (w 0x94e0a9825293e3 0x15820c8c14f0321 0x12d42b24561896a 0x128e0aa84a28acb)) (q (w 0x71a128c15304a1 0x5440e241c782a2 0x6560a78194838b 0x147a0e4c1510391) (w 0x12c427a451f8966 0x13e625884f889eb 0x13da28ec4b30a39 0x12d42b144f78962)))) (q (q (q (w 0x24de0a889368ac7 0x138243bc5af10ed 0xc3419c44e18952 0x6ee0a481ba8673) (w 0x154a271c4a909c5 0x12b42a84553895a 0x9060a582408aa3 0x5e211fc14b047d)) (q (w 0x12ac28c4179828e 0x145e25585168a33 0xf321e8c31107a1 0xc441e743cd8622) (w 0x6e60a481b8879f 0x5ea0bec14702f9 0xc3419b417b828e 0xcd61868334866f))) (q (q (w 0x127a250c14d0941 0x16bc440449f829a 0x22a617888a89103 0x26824e3c2f9138d) (w 0x52449449a188f2 0x235e17c88d69253 0x23aa1b2c30f06c9 0x16b443748eb9232)) (q (w 0x17062e0800290df 0xa2e1c5c30005 0x16ec00145b98b72 0xe2de80028b77) (w 0x55a2dec5eb02ad 0x17bc0ab45eb8bda 0x17be2f881568bdb 0xc5a0abc5f302ad))))) (q (q (q (q (w 0x1b5c2d343178c66 0x175633385d48b4f 0x17722ebc62f0bad 0x1af433445dd8c5e) (w 0x17ce35e863a8be3 0x17f22fbc6bd0bed 0x1afc2dc45fd8d7a 0x17ae35f85ea8b73)) (q (w 0x16ea18bc6bf062d 0x1abc2f645bb8d5e 0x18be35786348bdb 0x17ba001c6930005) (w 0x19942ed45ef8d26 0x18ce332863e8bb7 0x170231ac6650c99 0x199431b45c18cca))) (q (q (w 0x180e31086028c6f 0x170a309c6210c25 0x53c00845c38c42 0x5760ae8010829f) (w 0x420aac1550021 0x54c008415182a2 0x56e0ad801082a7 0x42310c74b0021)) (q (w 0x1e3c008463b8f06 0x19363c580108c7f 0x42332c7290021 0x1e1c00846678f26) (w 0x4637080108cd3 0x5aa004c00902d5 0x3c0b5400d801a 0x5ae18984a0801f)))) (q (q (q (w 0x5aa24fc313093d 0x129c24f416b894e 0x128625784a2893f 0x219a251c48f138d) (w 0xe5a349c3b30b5e 0x22d422c841b0242 0x1b4436988e70caa 0xda44cc46af935a)) (q (w 0x191235fc79b0d7b 0xeac35f46d791ce 0x1b862c587988d7f 0x14a42cc82ff0ad9) (w 0x21e434d88df0d62 0x54a394c6d3135a 0x267a3a5c00d0012 0x239c4d647838566))) (q (q (w 0x1e2e1b4899a8f0f 0x1e3e26c84db1181 0x1e4e00380ab12b5 0x14aa433c8790c45) (w 0x197c09349999126 0x266e2e086108cbf 0x23562b788d5082d 0x49a4e3c0f10945)) (q (w 0x1e6a4f9c39711de 0x87c29549f593ce 0x248649089a293ef 0x27e61d6885d0a55) (w 0x27624fdc2d90b89 0xf544f349fd8aae 0x2806449852693ff 0x27be1dc89ef0725)))))) (q (q (q (q (q (w 0x2692501c4691349 0x1cac47e84690b9e 0x219c18445cf8b22 0x19263248392934b) (w 0x1662502c0470389 0x173c3a646978d2e 0xc2431385708b9f 0x281e2e1864e8c4f)) (q (w 0xc94268816d0999 0x1e9c28586c29413 0x142c4cc46c38f4a 0x282e4a486ca9333) (w 0x27f2506c3490855 0x1a943234a0f888a 0xcc41ca4a118a72 0x1b5c2294a1380ce))) (q (q (w 0xda424483c50d7e 0x19c235fc3ab0f36 0x22f422a4a1591be 0x262424489f4942f) (w 0x32446a49898f3e 0x165c28587a491ab 0x1b04480887893eb 0x1eac2a387a713ea)) (q (w 0x27d623186e10f52 0x27d450cc48b0e99 0x11dc3d6846b0f3e 0x1e924fac7a10646) (w 0x1b843d486bf8d7e 0xeac4dd4a1b8f46 0xfec2318a1b0f3a 0xc8c235879f07ea)))) (q (q (q (w 0x166a50dc9f50f42 0x114c45d86c105b6 0xf141d5879b06d2 0x1ea423185470f3a) (w 0x11e439587a50dc2 0x1eb43d5846b0f3e 0x27d43d0832308ee 0x239c501874c943b)) (q (w 0x1e6c3d28901135a 0xfec50d8a1d13ce 0x1e7c23c872b07ea 0xc8c23b87ad08d6) (w 0xeac4c34a1b8f42 0xfec4fa8a1b1312 0x1e84191846b07ea 0x1b24316830a930f))) (q (q (w 0x240416d86c28617 0x1b0e39587ad08c6 0x1b0c4ec86bf0f45 0x11e423b84630f3a) (w 0x1b843d4846b0f3e 0xc8c1fd8401130e 0x142c2e746bf8f42 0x279c3cd87a50b9f)) (q (w 0x1b0e3d087a712f2 0x12f435b89010da1 0x27643d187a5093a 0x1afc21283250d86) (w 0x11e423b87ad07ea 0x1b843d4846b0f3e 0x10044c3857909a2 0x28643d0832307f6))))) (q (q (q (q (w 0x1e84191846b0f3e 0x105c2f383088d7f 0x1d3421a82b3018e 0x50c42e89010e12) (w 0x272418445e7825a 0xb6c45b859a8d87 0x1c2245bc54708d2 0x166c364862d0f06)) (q (w 0x4b42a3846905b6 0x261e05f84288f07 0x53a4c4c0f10e55 0xacc4cb49c9804a) (w 0x235615488d493eb 0x11a416d85c70add 0xc9c1b245c78a8e 0x151429c4365865e))) (q (q (w 0x31c09a88d09437 0x24b429c4a1d886a 0x1d340638416943f 0x17ac33e84e09443) (w 0x140434486569447 0xda4196849d082a 0x246c4d14a25878a 0x246e2a3849d10ee)) (q (w 0x2872513c3d31375 0x192c4f74a1d80d6 0x4d44c949ef913a 0x28ae2c387989453) (w 0x171e2e38a2d8f5a 0x1b8c3a689011439 0xacc2e3872b0286 0x171e1e28709086a)))) (q (q (q (w 0x24043d283690d39 0x171c3ce8425064a 0x1e0c51645c78f36 0xf142f3872b1202) (w 0x240444945e78f4e 0x1e744f387a313e2 0x171c1d587a70bce 0x262422c45c78932)) (q (w 0x22744f786611342 0x1d3448087a506d2 0x1eac2e383bd0f36 0x1ea43d083230d7e) (w 0x167c3d645e78dc2 0x1a544fc85090a16 0x1e94505887905a2 0xeb424c812d1202))) (q (q (w 0xfdc2f383ab0f4e 0x1eac3d083230b8e 0x171e35f86e10f52 0x1e7c2f3c58d0f31) (w 0x1eb22e3c5c70d7f 0xf1451046e38a8e 0x161c37147838f3a 0x1ac415988a50ade)) (q (w 0x1eac3c188d30daa 0x171c21d8709085a 0x1b843d487a10646 0x145428988c08b8f) (w 0x1e0e11b853a8dc7 0x1e7a2e3c5c70d7d 0x179c2e388a59432 0x1e9c4d085ce8b8f)))))))) (q (q (q (q (q (q (q (w 0x1e8419184450f36 0x13944ea45c78b8e 0x171e2e387a48b9f 0x1e941b489ef0e99) (w 0x28b4480879b0b8e 0x142c44989f88b8f 0x28b43d389010f4a 0x171e35f85c70756)) (q (w 0x171e2e385e71149 0x179e078846908a9 0x1b0a3a6c0b10f25 0x1b0e0a1812d10ba) (w 0x1c223c9c0270855 0x1a4c3d1489393ea 0x1a541c88325111a 0x1e9c44e88790c96))) (q (q (w 0x1e9425083b106d2 0x171c37087ab0f42 0x1a4e3cf879b1202 0xc8a19cc01b0671) (w 0x1a42240c4810906 0x142c2cb44838b8a 0x109405583e28d23 0x1a3c28b479f8852)) (q (w 0x139e27384c68a2f 0x131a460c49b0a75 0xd7c2994989867e 0xe4c19c839093df) (w 0x27c61bc83908673 0xe4401b80170b85 0xc9426349f5872a 0xf444fa864e93f3)))) (q (q (q (w 0x27d620a84190132 0x230213dc27b047d 0x37450648c1846e 0x283619284289417) (w 0x28661bf83790a01 0x1a4250ec5c50d01 0xd6c26446918a8e 0xd24214435b899e)) (q (w 0x28be1a08322945b 0x171a518c6230611 0xc6c4ca4a338762 0x28ce3d08a33146b) (w 0x1e9251bc32d0829 0x10b44494a398d22 0x1cac47e89dc9127 0x1b0e36189dd8e12))) (q (q (w 0x28ee4ca843b0931 0x28cc3d386c30931 0x1ea42d3862d1126 0x2772361c7ab0f5a) (w 0x23f42cd86c90c5a 0x151c361846308e2 0x224e3d587ad0f52 0x23f618d83570f3d)) (q (w 0x1e7a349c3b50d25 0x1a4a19fc31b067e 0x237c51c46938716 0x118c34987a7135a) (w 0x1eac3d488930d86 0x1a4e51586e10f5a 0x1ab2361c24d0525 0x11cc19147ab8b8a))))) (q (q (q (q (w 0xb40c8447388ea 0x94a23ac4c9098e 0x224e14d829904ca 0x27761e480cd0835) (w 0x10f6221843d0645 0x2622519c4eb098d 0x374516498989d6 0x131c1ac89d49473)) (q (w 0x2764200897286b3 0xe0c4314a3d89ca 0x13bc4b9486387f6 0xad42bd4a3f8636) (w 0xa406f4a418aba 0xc6c1af89729487 0x16f42fe81b8948b 0x1b443528538948f))) (q (q (w 0x292e035862a9493 0xa6a526c4d1098d 0x294606d8a4f8496 0x171a529c2b50af9) (w 0x159252ac31b063e 0x280252bc4f502c2 0x1e7c3ce4a018a16 0x217252cc325065a)) (q (w 0x1a542e3852d0766 0x139427587a710f2 0xe423d3c69309a2 0x1e9c44e864b13f2) (w 0x12843d286bf06d2 0x1e8c52c869c8f4f 0x1e941b48a550f4e 0x28da34ec6bf0892)))) (q (q (q (w 0x288236ac6d5078a 0x1c241e2889d0cb2 0x1a7421684410f3a 0x1a4e34987a90d7e) (w 0x49234ec55914a5 0x1b8434946bf818a 0x1b8600280de8d27 0x131a384c1ad09e9)) (q (w 0x17ac30547a38686 0x156c4bc42218442 0x8e429d460b8636 0xcec3cf47a58a9e) (w 0xef421547a78636 0xc5e18b863c90bb 0x27e610c821d0b89 0x288626d8171097d))) (q (q (w 0x4a251bc2790ad9 0x940c84a5381aa 0x1eae3d5855094b3 0x15c21d0c3a1074d) (w 0x183c11f43a7910e 0x296e0c789d6910f 0x29760c783470999 0x279a52fc3f307c5)) (q (w 0x29861a184290156 0x298e05780a71351 0x105a519c33d1465 0xf1420a4a65878a) (w 0x1e6c52a88c694cf 0x2342349c7a10d26 0x18623cdc0c7078a 0x23a420d461990f2)))))) (q (q (q (q (q (w 0x184c31c47a188a6 0x23462ae857c8c27 0x28ac3d685ad0d25 0x197e32f8a028d27) (w 0x131a329ca1f0ca5 0xe7c4b647ad89ca 0x287e1fe856491d3 0xa4a515c2710af5)) (q (w 0x2ac0a74a698586 0xd142144a6b8052 0x16f42fe81ba94db 0x29c615987c294df) (w 0xdda539c2db0f89 0x228a1d1c39d0746 0x25ac1a2842907e6 0x137426f86e294eb))) (q (q (w 0xab416a830489bb 0xc1412f859a94ef 0x83c2de4a7985aa 0x3d42e04a7b841a) (w 0x11e41914a7d81e6 0x83c0ab4a7f88fa 0x343b64a81841a 0x1cb2541c7b9001e)) (q (w 0x245414a7394e6 0x2a1603f82069507 0x812543c0c70e15 0x8941024a898456) (w 0x2a36041839c9517 0x2a3e4a081950411 0x24de10389370411 0x1322548c1c70405)))) (q (q (q (w 0x234c4924a938306 0x2a0e3dc8a82924b 0x2a5605a80fb0229 0x189e10984d30c4d) (w 0x80a54bc1a90329 0x79402e4a998306 0x49a0f2c113022a 0x25e254dc0f10916)) (q (w 0x149a4b9c97314ae 0x1a8c29c4a579246 0x15fa54fc4c3153b 0x29ac214457f8a8a) (w 0x17242614aa1884a 0x89448a45c9850a 0x1a8c29d4aa382be 0x2a9629882048d47))) (q (q (w 0x14a425f81ed0a05 0x168434d88830d12 0x23364668308954f 0x25ac554ca5f0851) (w 0x2a40a94aab868a 0x2abe0e78926955b 0x822558c18b0531 0x2332559c151029e)) (q (w 0x6a40c848cd854a 0x10a20c8c4c7099e 0x2ad61a2896b07e6 0x133a55bc349099d) (w 0xc942614ab98686 0x2af61a181909577 0x5840d382530529 0x249a55fc8930326))))) (q (q (q (q (w 0x14e20b7c17502de 0x8543734ac1893a 0x2b1619d89729587 0x13442a286970a51) (w 0xcd234bc5810afa 0x1c3218bc30d062e 0x16343d74ac78b1a 0x24b429e4ac98f6a)) (q (w 0x2b2e2e681f28a7b 0x12bc25887a31051 0x2b3e2c687d2959b 0xd0c4ae888f1351) (w 0xfcc20e88a2911f 0xc4c253892695a3 0x141c33a867095a7 0x9c4a84ad58986))) (q (q (w 0x224a4a8c42b084e 0x283256bcabf004a 0x11c0e44ad9885a 0x9401384ce8393) (w 0x21f621a887c95b7 0x132256ec4a1099d 0x11e44634adf89ca 0x2b8e152871495c3)) (q (w 0x25ba572c8e90931 0x14d4250496f82da 0x2ba60f4800c95cf 0x14ea575c2cd0411) (w 0x1dc36e4aed893a 0x1a43754aef80da 0x2322577caef0eaa 0xcb41ca4af18882)))) (q (q (q (w 0x181630281f895e7 0x236257ac077122d 0x35420b48d982e6 0x2be62d9885495ef) (w 0x180257dc5ab0a4d 0x18fa57ec1b90b82 0x2bfe41a800d0012 0x1f4400680090ee1)) (q (w 0x2c0e17b87989603 0x240a8814f0405 0x1144e44b05801a 0x9424e4c2050406) (w 0x2c12583c2cf0b16 0xbd44704b05801e 0x24006862091c3 0x190c1c94b098eba))) (q (q (w 0x2c22585c36912b2 0x2532584c75d001e 0xb6c09f84690616 0x1d5c478865c827f) (w 0x142c234836905b6 0x1d843ac872512a2 0xb3c2c680fb015e 0x6f410285a50b46)) (q (w 0x21c2185c7551612 0x162c3b2890d1256 0x15b232ec7670b46 0x1d94486892b125e) (w 0x1d9c2d18237049a 0x16942d18b0a90e3 0x14cc1c28520925f 0x2c2e162820292a3))))))) (q (q (q (q (q (q (w 0x80a586c35b0695 0x133a587c1ab034e 0x146c5514b11864a 0x2c4e3e8800e9547) (w 0x1eba58ac4a10991 0xda41c84b039606 0x2c661b48392962f 0x82258dc1890535)) (q (w 0x15dc3d14b1d8312 0xb2414d4b1f94c2 0xfcc2c583e29643 0x1ffa591c42b0852) (w 0x151c37d4945928a 0x260c2424b258dfe 0xbdc3ce4b278932 0x2a45834b298f66))) (q (q (w 0x12743dd4b2b859e 0x2cbe1628b0e965b 0x1f121c4c38900b9 0xc6c2424b318b0e) (w 0x1d82242c9850632 0x26d406f4b338a16 0x6341034b35884e 0x6045424b3795b6)) (q (w 0x2c562c58b149673 0x2cee1d983b70645 0x2cf60118029040d 0x2cfe11482251611) (w 0x15ec2be836113b5 0xc6c4ed85809683 0x276e5a0856507fa 0x1da25a1c4bf0ebd)))) (q (q (q (w 0xb8e16882e3129a 0xe425a2c4d30a51 0x9ea304c4150c12 0x192213dc257012e) (w 0x1c0a324c48906d2 0x156c4ca4b47854a 0x2d2e2ae85789693 0x15ea5a6c5870ea1)) (q (w 0x2d3e2ae859f04d2 0x1d7a5a8c3690eb1 0xda422b4b53921a 0x14e422589d296ab) (w 0x1d84486850b0a02 0x16343ac87650b56 0x1d4434a86830d9a 0x1da42d5821f0a5a))) (q (q (w 0x1d8c36e855b0aae 0x1d741d583ad118e 0x274e3af84d10a8a 0x12f25abc50b1159) (w 0x243435e8b598ce6 0x1af619684890ec2 0xd3254eca9d0979 0x2d6e1f1879f000e)) (q (w 0x1d5a5aec9df07ee 0x13442248b5d0d7a 0x1d543af857306be 0x16ac50046bd93a6) (w 0x6c41b084f893a7 0x13b42644a018aee 0xd2c00383de96bb 0x235621a88d487bf))))) (q (q (q (q (w 0xbae175816505d9 0xbb624082e90b3d 0x120624e88850da5 0x1c323d0c3c50f41) (w 0x2a82442c7db086a 0x13e25afc005005a 0x79c48a4b6186be 0x116c2124b6382ce)) (q (w 0x2d9e147820896cb 0x2a961af8aa509e9 0x2da618d831f0775 0xa4a5b5c369109d) (w 0x36c3104b6d84ce 0x2dc644184be96df 0x285425f4b738d4e 0x2dd60238202942b))) (q (q (w 0xa6414980a904a5 0x11dc28f859e84a7 0x2dd4103451f863e 0xeac1dc8aee96eb) (w 0x299447984be96ef 0xa5414980bf02da 0x2de621684d10aee 0x16b45bdcb4d0ed1)) (q (w 0x2dfe064870296fb 0x105c05f82950e9e 0x15dc216889d0cb2 0x2de25becb7d078a) (w 0x14d45be88e1121a 0x29a6534825296f3 0x2df60d681a9040d 0x2e0618c837710c9)))) (q (q (q (w 0x1afa5c1c4f112a1 0x23cc20d46bf825e 0x169424e83c50986 0x2e1617887b291e7) (w 0x1eca5c3c0770f61 0x16ac4ac4a87950e 0x2a5616f8a9492b3 0x24f23a5c00f0e95)) (q (w 0x16ac4a6493d8b52 0x2bde2478af6929b 0x2a8a532c48714c9 0x37458d4aa382ce) (w 0x2c065898b009637 0x27aa2f3c48b0bcd 0x122450149eb8922 0x23f61ae88fc9407))) (q (q (w 0x28fa589c443067d 0x123c4ee4a3f863a 0x29de2d48a7693bb 0x2b4a529c48f14a5) (w 0xc843054ad3829a 0x1b5624486d48c17 0x2d0257ec14915f9 0x59c1764b419232)) (q (w 0x2e0e0af8b8285db 0x265a444c5af1111 0x16a445b49978b52 0x18962d68624916f) (w 0x1372371c4ab0dc5 0x16b453c44dd8952 0x1e6e245879a94f3 0x5ba466c2f11199)))))) (q (q (q (q (q (w 0x12a43c7416f828e 0x4fe2d9813e8f1f 0x189a304c48d0c11 0x1244357462785e6) (w 0x1ca62d487288d5f 0x39234bc5ab0d2d 0x299a071c0e3000e 0x110c3d340e5890e)) (q (w 0x294e17c8a5294cf 0x1a42591c58d1645 0x12243c546918b5e 0x4fe10f813e8f17) (w 0x28923d0c4870f41 0x16cc3134a25891a 0x2a964a08aa48c4f 0x1e62dd85d100f1))) (q (q (w 0x224a2e8c0230f25 0xb6c31247938312 0x2e2e24e84be9713 0x2e3601684c5152d) (w 0x81a290c3190a41 0x25425c7c05f02da 0x12cc2994b9189a2 0xcb43044b938962)) (q (w 0x200c1968846972b 0x2e661cd84ce972f 0x24525cdc34d0851 0xa625cec18b02fe) (w 0x148427b4b9f8046 0x14860c58b4089ef 0x16da5d0cb81069d 0x12c4e44ba3809e)))) (q (q (q (w 0x13241ad84f8974b 0x2496492841889f3 0x2e9e42384d310b5 0x18825d4c4e50af5) (w 0xa4a5d5c0850106 0x99c14a4bad848a 0x134c42b4baf8af6 0x134c4264bb19086)) (q (w 0x3c5594bb3907e 0x340078666976b 0x133a5dbc8390012 0x151c40a4b0d961a) (w 0x141a5ddc8111773 0x29c0844bbd86d2 0x2dd40118088977f 0x22f42cd4bc1840e))) (q (q (w 0x12743ec48bd8bce 0x2f1658c87549787 0x1c0a5e3c3c50a71 0x11f44b44bc9886a) (w 0x127450a859888fb 0x38250ac5a30a16 0x151c41e4bcb8056 0x2bfa5e6c839106a)) (q (w 0x3c33388bf0a8e 0x2bfe5e68009001a 0x147628e805b03d1 0x24006800f02a9) (w 0x62c27c4bcf895e 0x2f4e121874a97a3 0x15925eac00f029d 0x151c4284bd787ee))))) (q (q (q (q (w 0x11a44104bd990aa 0x248c2944bdb8e86 0x168c24e84d30a76 0x2f760e78a469247) (w 0x1d625efc149007a 0x17bc30f4be18b1a 0x2f8e2a387c28c3f 0x25ca5f2c49d1395)) (q (w 0x134c2b64be78802 0x6e4301863897d3 0x43422a81d107da 0xf418785a5021e) (w 0x7461ec89b4821b 0xfb607780ed0b85 0x180e16f8243059d 0xa52599cb330ec5))) (q (q (w 0x1b0e12686c30052 0xa40c28bd30529 0x6e62ff81b897d7 0x2c245e982b50525) (w 0xc9456e4bed8eba 0x6f4104805f072a 0xda45f04bef8b4a 0x2fce0de820297e3)) (q (w 0x2fba5fac18b1629 0x82c2d1852d0c86 0x6f40c582030b16 0x29c16746438ea2) (w 0x2fbe5d5824b149e 0x2fd426886430eaa 0x80c59f81df0ec6 0x2c240de818b11f6)))) (q (q (q (w 0x190e3a882b7056a 0x80c10481df17dd 0x24bc3ac4bef837a 0x161c2c687610ed2) (w 0x2fbc3aa820900be 0x11040704bef837a 0x2fde478841697eb 0x24025fcc5870ed1)) (q (w 0x82c5f74bfb967e 0x2ff6022862097df 0x6c40ac824b0525 0x1d425ffc4c915b6) (w 0x10d44924c018b16 0x36c3b380bf0eae 0x18841928bed149e 0x2b6c2678bff09a2))) (q (q (w 0x1d442d285a30992 0x194a492c703053a 0x10d42c384171256 0x188406d875711e2) (w 0x2f4c14d80bf167a 0x1d9438185a50eba 0x1284492875f121a 0x23840de81c3040e)) (q (w 0x1d9c60089010ea2 0x134c299876297ff 0x1ac428185710a12 0x168c32b88d30d12) (w 0x1d5c21a8bf70ece 0x169452780db017e 0x1c0c14e87610366 0x1284492875f121a))))))))) (q (q (q (q (q (q (q (q (w 0x23840de81c3040e 0x1d9c60089010ea2 0x2c6a32bcbff0362 0x1d440e186210592) (w 0x1d42492c8e11202 0x161c4954bf197e2 0x1d442d1856f17ef 0x184a601c767053a)) (q (w 0x14fc29c823f0a92 0x2fc41ce87548a93 0x130c283832506c6 0x300c358886b0d06) (w 0x249432b816d03fe 0x184e48087610366 0x238430988b10ebd 0x184e48085350942))) (q (q (w 0x5b40c5886b1685 0x6c42b88bff0d62 0x240447085a309a2 0xad43098767053a) (w 0x24340de817f1612 0x1d44470818b0ebe 0x1522309c5351202 0x1d643388367125a)) (q (w 0xef41ed84c315aa 0x10e42148427064a 0x24343b38613085a 0x1d7c0488255056a) (w 0x62c14686211612 0x1d4c0b6818902fe 0x6f40d982f10eb6 0x24043a887610386)))) (q (q (q (w 0x152647085350e06 0x184e2a486571249 0x184c492c2b717d9 0x24040de88e10a92) (w 0x24943a845498ea2 0x188459e8b208c27 0x6f447086130cae 0x184e48087510386)) (q (w 0x134c2848b9d0ec5 0x21ac34184bf0a06 0x1d9c21a8c030d62 0x2c243af82b5121a) (w 0x184c0b6817f0316 0x6f40d988e10eba 0x1c0c48087510ec2 0x15262a487570a6a))) (q (q (w 0x11a41b4892105c5 0x162c2c6890d0eb2 0x1d4417087250b46 0x1b7409f8be085c7) (w 0x240417187550102 0xb8e3a882e10e4a 0x19dc32583ab1789 0x16344868759097e)) (q (w 0x1d8c29984d10b16 0x62c3af876105c6 0x2244101805f02da 0x2c240de81df03ce) (w 0xa743a885a504d2 0x3ec02d42e39202 0x22c1c382cf0c42 0x7a40c48289007e))))) (q (q (q (q (w 0x59459f8203040a 0x1b7202dc751037a 0xc2c3928081027e 0x7f4022862101f6) (w 0x16343ac8761053a 0x3fc310408b8ea2 0x1b7409f872501f6 0xb3c04582050446)) (q (w 0xa740c48289051a 0x24040de816505c6 0x1d442c687590ec2 0x22c5f782028117) (w 0x24040de805b0ec6 0x43202dc75105c6 0x130c281837d06a6 0x1a0c0878457097e))) (q (q (w 0x1b042ee88bb10d6 0xb6c234859d0d92 0x188407d8725027a 0xa2416780eb008a) (w 0x80c102816d0312 0x243402d850903c6 0x16942d1875b0ebe 0x6f42c582f30e06)) (q (w 0x1d643b082e31202 0xb0432187510b1a 0x299202dc90102ca 0x11447d408b886a) (w 0x36c31081c3059e 0x1ac4469808b0eae 0x2fc268802b0ada 0x62c14d84c9099e)))) (q (q (q (w 0x1c0c14e87510b46 0x70c2fa82ce821b 0x1d4414680db0c42 0x5b455d410f9636) (w 0x1d5c087829b0856 0x1b3429c83bd11e2 0x162c486876510d6 0xef454f413f8ea2)) (q (w 0xa6c213832502da 0x10d43ab810f0852 0x4fc358856f085a 0x24ac086875f121a) (w 0x16343b284a10eb2 0x2c2415a87670b16 0x1644171805b17a6 0xa743a885a30eba))) (q (q (w 0x1d9202dc9010e06 0x2fe2086cc010a92 0x80a02dc75100b6 0x24040d581a7021a) (w 0x2c6c5b7405b80b6 0x16e02d88e0821b 0x1602087c025173d 0x287a09fc35f06ba)) (q (w 0x38414a8baf049a 0x15920f1c4410af6 0x1d520f4c24d0486 0x2d340f142e39146) (w 0x78e3a8805b11c2 0x7a40b28beb0525 0x1b0c2bd83fd143e 0x16c3a8875d03c6)))))) (q (q (q (q (q (w 0x24020f1cb4d11c2 0x2fec384430b8312 0x90c48088fb0402 0x1d44087830b0526) (w 0x78c1b088e100b6 0xd7e59f82028617 0x238402d8bf50531 0x11144ca430b8616)) (q (w 0x180a22bc75d06fb 0x115c290454981fe 0x78c2b9830b1202 0x1d620f1c8e100b6) (w 0x1d442c5858d0d7a 0x78c2be858109ca 0x43c58e430b80b6 0x24ba22bc8e100b6))) (q (q (w 0x2eac5ba87550416 0x13d447d818b00be 0x16342b287590636 0x2d343b487510b16) (w 0xc2c22b86210ec6 0x1604470876102ca 0x78c2be805b03c6 0x16c2be445780b6)) (q (w 0x156409f89728acb 0x2fb40c585650abe 0x1d7418584571612 0x2d34470805b0ea2) (w 0x25ec101413f83c6 0x23840bf805b03c6 0x15ea09fc901027e 0x1d642d2857d16f2)))) (q (q (q (w 0x62c3af87510b1a 0x16c47082931202 0x1a9c2688b7083c7 0x9c450f85390b02) (w 0x1d7c48681e30a8a 0x23c43b289010316 0x29c3ab858b059e 0xa4c14a816d01b6)) (q (w 0x1d445a6813f0496 0x22a09fc8e100b6 0x1d5c48688f10ca6 0x2fc06d892b0ebe) (w 0x1d943ac87030316 0x162c2c68293052a 0x92c3b3805b0b0e 0x24f2185c75111c2))) (q (q (w 0x115e2d28469142e 0xa522acc13f0615 0x159612582cf014e 0x2ff22acc5591201) (w 0xacc38145dd8046 0x151c2698a148beb 0x5b42fa865c8c07 0x161c02d88e10526)) (q (w 0x141a2fac7510ece 0x112c288862f0372 0x237c49e85991432 0xf042a385a30cea) (w 0x15bc4df84c28373 0xacc0dc86b30ce2 0xef447887570e06 0x1d842d1875b0ea6))))) (q (q (q (q (w 0xa4c0b6858d0eb2 0x1da42a3805b11c2 0x243417987650b0e 0x2fea0dcc7510b16) (w 0x14243928b9d05be 0x1b0449e859908d2 0x13640dc85390d9a 0x243430187630bea)) (q (w 0xc4480818b0ebe 0x5b401485470c42 0x1d843b487650eb2 0x16341618293052a) (w 0x1d7416885870b16 0x238402d87510b46 0xf062ac813f0ece 0x82412180230521))) (q (q (w 0x16c3a8818906be 0x1d62148c90111c2 0x163407582db08ae 0x90c2a482cf0e4a) (w 0x162c3b2813f0ece 0x18843a888e10782 0x1d5a225c5590522 0xcb414783251646)) (q (w 0x5b43aa82cf0986 0x2cfc1af89111392 0x24041e088e10ea2 0x115e2ac82910c42) (w 0x1da422582db0371 0x90c2a487250b0e 0xc426c88e10ea2 0x134c3b182910c42)))) (q (q (q (w 0x6e62ac813f0ece 0x1a8a148c92d0a75 0x24341678457046e 0x6e4225cb3f1392) (w 0x1d9c26987631202 0x162c3b28559027e 0x112a0dcc7510782 0xf042c587650ab2)) (q (w 0x17d21e0c9010ea2 0x23843a883c10486 0x17d21e0c1b9027e 0xbf4491444b827e) (w 0x1d8443887690a16 0x1d9409f87670b0e 0x8dc3a888e10b16 0x6e41e087630896))) (q (q (w 0xbf610a86dc8373 0x22c410181ad09f1 0x4fc29189010316 0x162c25081b90ebe) (w 0xa4a1e0c75111c2 0x24040c5835f0486 0xd7e470805b0ea2 0x1d7c1af83c10ec5)) (q (w 0x162c3b28bf70372 0x2f4a09fc751027e 0x624087829316fa 0x15145b985388373) (w 0x1d7c0f188f1121a 0x5b40c5830b0eae 0x92c1498295021a 0x1d7426881b90c42))))))) (q (q (q (q (q (q (w 0x70c0de88e100b6 0x1d9409f87511202 0xc9419682e28373 0x16042bd88f307fa) (w 0x163418587570eb2 0x4340b681ff017e 0x1d741258293052a 0x1d840e188e100b6)) (q (w 0xa4a0f1c13f0ea2 0x78c31081890592 0x16c0dc88b10ebe 0x12843b281c311c2) (w 0x16e09f87511202 0xa5209fc4f712a1 0x62c14941b981b6 0x1d442c5805a83c7))) (q (q (w 0x16a4362893c80b7 0xc2e08289c885c7 0x16021afc32d13e9 0x112e2bd83c1943e) (w 0xaa421a80c910f5 0x2274325839688af 0x34004866889ef 0x5422a4c82d001e)) (q (w 0x1dd22acc00f0012 0x1fdc007800d0012 0x11d627284748beb 0x1262301c49d1035) (w 0x161c3e8461388f6 0x35406287128c87 0x195e05f84268ca7 0x1401281c70409)))) (q (q (q (w 0x122424587548cbb 0x1a0e078872e8ce3 0x1c343a880c70f95 0x1a9e3298a868d47) (w 0x1ec2359c0c50e31 0x4235ec7bd1632 0x2431d46c3801a 0x18ee414800d001e)) (q (w 0x2112362cacb0b4d 0x27ca364c7c302e6 0x35414247098922 0x7cc01a8aae90e3) (w 0x84c183487b83ee 0xa9409b83049147 0x844034862a9177 0x238617a805a91a7))) (q (q (w 0x15e2478c2fb00b5 0x2ba2479c4b50962 0x20fa023c047007e 0xe541c9832d06d2) (w 0x1c6409b875e9203 0x248e15389a49243 0xb6c23485ad1179 0x24960b28970917b)) (q (w 0x1d5a497c5ab1331 0xb544fd493d80d2 0x15444fc86ac92e3 0x14d4129425f84be) (w 0x1ab60c689d68aa3 0x13e20bdc01d02f5 0x1d5a4bdc4c916fa 0x3ec45949998d4e))))) (q (q (q (q (w 0x15b42ca85289167 0x26fe09b8712934b 0x71a4ebc07b121d 0x1a2428141c7924a) (w 0x27ce0418204924b 0x24da4facadb1619 0x62410349fb810a 0x80c5ba81c6942b)) (q (w 0x285e0c18b5c838f 0x194228bc5ed0a2d 0x26522f6c229044a 0x17c1034a19941e) (w 0x17c0b68200950f 0x2aee06885b4953f 0x2a5a565c5891171 0xfac2a94a97804a))) (q (q (w 0x2654222849887d7 0x46e1ff811a8aa7 0x138a1ffc5af17d1 0x2b5625f84c306a6) (w 0x25b255dc0cb1575 0xfac29f4ae98766 0x152c29d43eb8a76 0x127e3358157093e)) (q (w 0x2c66039806f0b81 0x2cfe0ea81d90a55 0x2ab2499c9330f65 0x2ac41498b75167a) (w 0x99c4ed4b438316 0x127429f4b5d9682 0x2a465ba8a9096df 0x157427a83610af9)))) (q (q (q (w 0x6c44e74a419482 0x120e2418518939f 0x141a44ac4d31129 0x2dc624e89ad0cea) (w 0x17145b9c68115a9 0x2e7e0bf825296f3 0x26525d5c96d0931 0x26fc3ab4bc588f2)) (q (w 0x2f862a38746937f 0x9025f6c3c51269 0xb8454142419336 0xc94266499b85be) (w 0x16ec2ec80f897df 0x7c4103869297e3 0x2fde105805f02da 0x9060a5809b0481))) (q (q (w 0xa8c10dc21b0611 0xb7630f82dc97f3 0x2fc230fc2db0e65 0x22ba5fdc07100ea) (w 0x8225fec1e703be 0xf142f34bff810a 0x300e27684cc9803 0x812602c40103d1)) (q (w 0x1d3a603c1bd0446 0x29c43854b87970e 0x5b45f74a719272 0x101c3538b7e97df) (w 0x302603b812896ff 0x84c3654c0b818e 0x15660068558981b 0x303e007800d0211)))))) (q (q (q (q (q (w 0x1202608c63d066d 0xa4a609c173065a 0xb6c42a4c15829e 0x3c440f4c178e82) (w 0x17a454d4c198e82 0x30760c382529837 0xc240b6829d0531 0x13942c04c1f83ee)) (q (w 0x201406a87b49843 0x309607986309847 0xcda613c5cb1535 0x3fc4594c2986a2) (w 0x1400381089167 0xc1444d8c169857 0x2400786c2985b 0x30560a98c148d87))) (q (q (w 0x248a06cc5d301b1 0xb722e9c5b10426 0x16cc60641d983b2 0x30be0f4857c981b) (w 0x3de2dd85d901ed 0x2c222ecc9430b01 0x1ff24a1c2e105be 0x2002618c7fb0a16)) (q (w 0x2eda619c7b1054e 0x199261aca83054e 0x19960068009001e 0xb9e17482e71601) (w 0x34004800f0c99 0x14cc0f389509603 0x30de0b68b1083cf 0x11621dfc3bf0c61)))) (q (q (q (w 0x156261cc0f506de 0x5cc5c54c3b83b6 0x198e60d8662987b 0x1f4c3eb8be90fb5) (w 0xbf617e87629837 0x280a61fca9b0f99 0x1dc3a846638cc6 0x2b0c3eb4c418f92)) (q (w 0x30fe61f872e9587 0x3c00680090ef9 0x311606387209887 0x310a580c8311601) (w 0xad44684c439032 0x1b0e37986c291a3 0x200a623c0690dcd 0x100c05d4c499862))) (q (q (w 0x1f2205dc111022e 0x133a201c8f115ea 0x7da625c28d0846 0x311c0944ac39586) (w 0x36c06e8154988f 0x313e0808460989b 0x314642a899710a1 0x2afa629cb610f45)) (q (w 0x10a43a68893005a 0x30760b08c1c98ab 0x1e7a628cc5110a5 0x315e1a189e707ee) (w 0x2f5262cc3430851 0x25425eac00d0012 0x10844c54c5b89d2 0x3c43e6498b8056))))) (q (q (q (q (w 0x94a62fc72f18bb 0x2bb2129c91913b6 0x3186428884917b2 0x1c52631c50b0d9d) (w 0x6b42644c658b1a 0x1cec3324c67830e 0x15062a0829a8ccb 0xb9a39dc27716fd)) (q (w 0xc7451a42e785ca 0x2bce2468af2946b 0x30e258bc489162d 0xad45d74b7f8916) (w 0x1afe17c86be975f 0x226a45dc2f11175 0x16bc5a2489b8b66 0xafe17982be968b))) (q (q (w 0x24525fcc2f117f1 0xc7452249159726 0x29160a48a46863b 0x145a523c14917b9) (w 0x123460545178956 0x236617b88d897bb 0x174a469c13911a5 0x12ac24145d385ee)) (q (w 0x121e24389008907 0x2bd2480c2f11245 0x123460949238922 0x276e48c89da95eb) (w 0x2d7227bc48909ed 0x29c2ee4b5d9232 0x21c617c88708bbb 0x278244dc2f31135)))) (q (q (q (w 0x12245aa49e185f2 0xc761ae831c8913 0x24025aac2fb17b9 0xbec49149018b62) (w 0x2bd617b8af49247 0x21021afc48d06bd 0x1bda246c85318c2 0x1f7a5eec5290a16)) (q (w 0x302e18687eb01ca 0x17462e880271551 0x2aa637e84350db1 0x1182609c8850f95) (w 0x31a624c8c3987e6 0x31ae1d38997174d 0x46e23c811b0931 0x2a6a636c1350db5))) (q (q (w 0x269c38141318262 0x1d8c0978740934f 0x269c0978c6c9537 0x2994196881a98db) (w 0x142c5a24c6f8832 0x2d1443a887698e3 0x31ce125815290eb 0x2ec2443c003110d)) (q (w 0x1c62635c3a718d6 0x1c8a63ac80b086a 0x4fc48a4c778a8e 0x31ae6358c50827f) (w 0x2a425b1cb63027d 0x2a6c38e4c798352 0x12fc01083169537 0x261e1928986862f)))))))) (q (q (q (q (q (q (q (w 0x291263dc6410669 0x5845cf4c7d807a 0x1b8e3718afa973f 0x1e8c55c81a918a5) (w 0x31fe2c68c1898a7 0xecc59d89690d69 0x320609787208d6b 0x25fe235846d12fd)) (q (w 0x269c392813b0db9 0x25bc261413b98da 0x10a41de83250a7e 0x5b45c544c3884e) (w 0x269e2c287cc92df 0x1562641c24b0371 0x31c38e4c85837a 0x238e06d88e2990f))) (q (q (w 0x256a313c2b30c4d 0x224a644c24b01b6 0x1f5a645c29b0162 0xacc38f4c8d8b0e) (w 0x5640ae82c0991f 0x1b5c58b4c91982a 0x324e20281188daf 0xafa64ac32d0ffd)) (q (w 0x2e6a15fc2f310ce 0x219e1f1831b07e6 0x2dba5cdc07b1511 0x32544214b6f878a) (w 0x254a64aca650832 0xac410d486790ce 0x8a40bf82028437 0x326624e87d2992f)))) (q (q (q (w 0x2e4a3a6c74d157d 0x16da117c167045e 0x1d5255fc04d008a 0x2ef264dc7610912) (w 0xf241df4c9d893a 0x28e62208a38877f 0x1f2a175c2eb0a39 0x163428ec751091e)) (q (w 0x3286016891c993f 0x328e3b0848f1019 0x25ca1b8c37112d9 0xf4c1a089950b0a) (w 0x109c0e8842911e6 0x327c06e84411472 0x1fca1a0c8b903a3 0x19c633887590922))) (q (q (w 0x3742208429068a 0x8d20e8c1d10682 0x103454e43418356 0x2a9c35c44098812) (w 0x134c43b849d0a16 0x20d4418883d179a 0x171c41c8829105a 0xe7c21685a112d2)) (q (w 0x10a44aa858903a2 0x103664f80dd068a 0x10342e3c18913f5 0x12443fb440d800a) (w 0xf4c51746b98eba 0x27ee4b489b50852 0x189e3b186270e05 0x200c285821310e9))))) (q (q (q (q (w 0x12443fd87fd128a 0x12443fc46278c4e 0x4e437348758ebe 0x4b435a8a2f8ea2) (w 0x189e21686b90c4e 0x3743138c551369 0x23e443a81d1120e 0x189e09b871083a3)) (q (w 0x1614206879303a1 0x162464f80dd000e 0x1d8c24887fc83a3 0x8240d58c84881b) (w 0x16340e846b5840e 0x27ec18f899483a3 0xeac64f86b901ba 0xf6456e41d183a2))) (q (q (w 0x7440c78a0b0692 0xf6645c81d1993e 0x1d7a47cc48b0f99 0x25aa4dac81b0916) (w 0x15061ec80dd0a82 0x27ee412848b0ed1 0x25ac2a0802515a1 0xf6406e83450852)) (q (w 0x2ad4003896b07c6 0xf6406e81d10ce2 0x1d74245881887b3 0x7460e883d90a83) (w 0x17421ecc0071555 0x280414b45d1800e 0xa5e55c8543099a 0x13363b484911005)))) (q (q (q (w 0x150e310848b0ef9 0x1df640f848b0ec5 0x162c47cc8f90ea1 0x253a505c58912d7) (w 0x28e61cf88c707aa 0x2a76405848f0ebd 0x2a9e407848f0ec5 0x220435884110d41)) (q (w 0x2434495840910ee 0x242424784d30eca 0x74464844099946 0xc941de89bc8823) (w 0x272c560856b091f 0x1b1c43586cd10e6 0x134c24e85a10d82 0x207424587608d43))) (q (q (w 0x21de35086908d8f 0x20b441e8bcd1072 0x165a484c831106a 0x16845e688390d42) (w 0x165e41e850b106a 0x1ffa350c44111e5 0x12443fd49bd8922 0x26f43b24aab8ec2)) (q (w 0x2ad61de8ac0937b 0x21da513ca2712e5 0x10fc3d348778a8e 0x2ad655a84248f4f) (w 0x2b46410848b0ec9 0x1f2a62ac60b118d 0x282c54e8aa70812 0x26c2204c5850b1a)))))) (q (q (q (q (q (w 0x20b441e8bcd0a16 0x231c4d8c4d30b42 0x1f6c21d842d0b0a 0x20c44634a9d8b1a) (w 0x282c567843b153a 0x81452a4a9d8812 0x14b4034820b154f 0x21ac2f486950246)) (q (w 0x1bfc24e89cb0cf2 0x16942d0876910b2 0x2f0c456467989a6 0x134c2d086790a16) (w 0x82c10a8aa68cf3 0x1a452a4aa78b42 0x5b42f482090246 0x2a9c296866f0d3e))) (q (q (w 0x134c33c87610dee 0x16142c685a50b42 0x3ac208804b0fae 0xc941cc839b08c2) (w 0xf4c2138425017e 0x1024471858d1416 0x2a7424c812d075a 0x48e2c687d1118e)) (q (w 0x109419d89090645 0x118c236846b08b6 0x48c3ed44118b0a 0x2a742c68a0b0822) (w 0x1f22091cacf0812 0x10b4440891b071a 0x2ad21c6c547093a 0x22b434a83250d9a)))) (q (q (q (w 0x151c285838d0a4e 0x133448384d3093a 0x21d42068aab137a 0x282c2d084090246) (w 0x512091c5850b1a 0x10941cc846101fa 0x251c1d688c707a6 0x74464f844111e6)) (q (w 0x231a1c6c1230892 0x23cc562440991ea 0x116c2048441084a 0x1614505838d08d6) (w 0x1614513438d8246 0x232435c8af1063a 0x282c2c28123071a 0xe3621d88c68247))) (q (q (w 0x10262a086711172 0x161c206c12311f1 0x116e2c388f88823 0x16842858a571581) (w 0x26d426983bd0d8e 0x10444fd85470efa 0x1336505812315a2 0xc94363849d16ad)) (q (w 0x10444fd84cd084a 0x2b4445c85a10812 0x26d43be84d31416 0x3fc02844098246) (w 0x340a281c100aa 0x142c45684d11386 0x150c20686c7093a 0x36c19283990736))))) (q (q (q (q (w 0x2b942138425075a 0x25cc20083f70abe 0x11044e28c5513f6 0x2b443d384091206) (w 0x26d4338877d0a82 0x7442d081231172 0xc741dd41239416 0x48e1d5812283a3)) (q (w 0x1d42204c5870f95 0x48c206c7c90922 0x48e09186710b1a 0x2ae2208cc9f1171) (w 0xd0c5308aa102aa 0x10362c6840c8923 0x150e1d584cd8ce2 0x279c337c3d3118d))) (q (q (w 0x150c2508c530882 0x133409184b7159a 0x314c625857c8cf3 0x315c21484a113ce) (w 0x2b341a1867912d2 0xe7c0918543096e 0x27fa208c411099a 0x12dc56688c712d2)) (q (w 0x1044266839f0246 0x3072091c4111596 0x26c441c4411939e 0x314c46388291062) (w 0x10b425084410876 0x1614206851d0756 0x29c59a44cd8b1a 0x109c212839908c2)))) (q (q (q (w 0x1334206812307a6 0xe643e888c68733 0x163428e840d0b1a 0x1d3c24587b48733) (w 0x28dc576440d8246 0x21ac3668873097e 0x127429386950d32 0x314c28589b509a6)) (q (w 0x1b1c25083ab0efa 0x103433888b90b42 0xe6456889030a8e 0x133610582028917) (w 0x122e1cc848b13f5 0x10a228ec02301bd 0xd0c5308ab91486 0x22e422086710246))) (q (q (w 0x5cc35a88a48247 0x149e206854102da 0x163a2d2c5a50b91 0x160414e85a50a4e) (w 0xc941cd88ad09a2 0x157c4a78425017e 0x26d44bc849d07ee 0x1b1c250850b0246)) (q (w 0x27ec2068ad10b42 0x231c3be839f063a 0x19c42a088b90882 0xe64338848b0756) (w 0x1624091c39908b6 0x103639d89988733 0x48e1cc896b0245 0xc8c1ab849316c9))))))) (q (q (q (q (q (q (w 0x1ae4091846b08da 0x2b342cb85488733 0x58c0b3883111e6 0x11bc23188c302d2) (w 0x48c1cc83ab0926 0x26d21cccc9f0b12 0x150c3be8c5310ee 0x240c23186c70942)) (q (w 0x1e9c23d89fb15a2 0x48c2a088b90ce2 0x116e1cc896b0732 0x25e2236cbe712f1) (w 0x231c1fa840113ce 0x116c22083ab074a 0xe6445c86710a82 0x10d438841238246))) (q (q (w 0x53c0ac84f88733 0x58c15c891882b3 0x13941ac445b82d2 0x149e28585048917) (w 0x139426481a51705 0xa9438641a588ea 0x157c15c85808a83 0x150e4ec89cd09ca)) (q (w 0x27322cbc9af0b3d 0x29fc24c45a18942 0x17260e18a8e8b4b 0x1f5a338c3570849) (w 0x84c3eb46798b1a 0x1c3409e872e8d33 0x1ae609188788d3f 0x1f243ea86d70911)))) (q (q (q (w 0x16a442a46c78f9a 0x78411a46cd8b5e 0x16a42d588528daf 0x1cbc07886c68e77) (w 0x109419287510f9a 0x118c24a8b2707ea 0x1c5a24ac58b0b06 0x1bfa363c7b9018a)) (q (w 0xa94525477d80d6 0x1c34373821f018a 0x1e9e091812d0286 0x1e2a435c7d11789) (w 0xd5c21283bd11c2 0x29fc43587d70b56 0x1f343e487d50fba 0x160c23184950fa2))) (q (q (w 0x48c3c344958b16 0x1d6409987368f0f 0x21d609b870090d7 0x218a43bc1370e2d) (w 0x12562c584950fa2 0x181609181730c09 0x4e443cc1370db1 0x229647989789103)) (q (w 0x216a456c0c50e59 0x4cc43a48b98d9a 0x23261b489a290eb 0x208a47ac5b11001) (w 0x82c5c948f98b62 0x241e15987169207 0x233e09188cf0249 0xc2221fc43f08f5))))) (q (q (q (q (w 0x22b4380490994e2 0x16b42d8885a915b 0x1c0c09e87249237 0x187c401494790ea) (w 0x253e1fa89e48c3f 0x228a4b5c1330e8d 0x1cec45c48a385e6 0x22e62d688248e77)) (q (w 0x25e639985e70ea9 0x21243b18c190cbd 0x5cc372465f8246 0x57c62d49998dea) (w 0x26d60c68a849363 0x133a4dec1831805 0x1dd21a4c349031a 0x2be24e1c0ff01f6))) (q (q (w 0x70c0a849cd8b5a 0x2796062871c939f 0x27ee42081730f7d 0x1b9a200c4011149) (w 0x48c36849ff80d6 0x240609189008da3 0x1d8247bc12311ed 0xee409d4a0b96a2)) (q (w 0x26ec4a78b5a944f 0x25144004a37892a 0x29fc23e833e928b 0xa141058a9e867f) (w 0x17a430e83090252 0x542521c1230c5a 0x292e14d8b1b01b6 0x4a2092c1230249)))) (q (q (q (w 0x48c20a41298246 0x49e0918126882b 0x1152095c1230255 0x48c22944558246) (w 0x1066091841888a7 0x105a20dc1230835 0x48c22c44178246 0xe4e091839288b3)) (q (w 0xe421cac1230729 0x48c1cb43918246 0x245e0918916872f 0x18aa450c1231141) (w 0x48c437462b8246 0x235e09188d690df 0x26ca4cbc123132d 0x48c43f49b38246))) (q (q (w 0x1ca6091872890ff 0x26b22d3c1230b4d 0x48c44e49ad8246 0x1b4e09186d2913b) (w 0x235219cc1230671 0x48c44f48d58246 0x284e0918a12913f 0x1a4a4f8c12313e1)) (q (w 0x48c4e946938246 0x1206091848093a7 0x2222524c1231491 0x48c35f48898246) (w 0x1af609186bc8d7f 0xb8a367c1230d9d 0x48c49742e38246 0x1b2e09186ca925f)))))) (q (q (q (q (q (w 0x1b1252bc12316e1 0x48c46c46c58246 0x29860918bf691b3 0x27a2469c12311a5) (w 0x48c2e949e98246 0x2a160918c0c8ba7 0x186254ec12318d5 0x48c62846198246)) (q (w 0x2a9e0918c62953f 0x311a555c12318dd 0x48c1d34ab58246 0x100e0918402874f) (w 0x325215fc123057d 0x48c44a4ac18246 0x48e0918c08912b 0x2ea4272851b0781))) (q (q (w 0x8c58e43c1915e 0x2b2e613889c958b 0x1e1e2d687871405 0x2164567c5870fb1) (w 0x16344104ad18b5a 0x28de4af8a3695e3 0x1a4a57cca7f0aa5 0x2c7602f806d040a)) (q (w 0x1d3a593c6590831 0x2052206c6a7081a 0x16b442346a78b5a 0x2d462578994966b) (w 0x1f7241ec5ad1079 0x2d962c58b578b5a 0x1b437f4b718b06 0x26525e1c5ad1006)))) (q (q (q (w 0x2d641cb4bcd91e6 0x16b44014b59865a 0x2fde2d6876897cf 0x2b42601cb7115a1) (w 0x16b44274b6596ca 0x16b62d686fe9813 0x30362bc84ef08f5 0x81a60ec0250329)) (q (w 0x309e0ca8b750112 0x17862f088e708a9 0x2a5e1018a970409 0x200c3f983c512f1) (w 0x121c40649798fe2 0x2bcc402448786d2 0x1a0c0924c479036 0x24f649e86ec8d07))) (q (q (w 0x4a2625c16d15a9 0x8c2e84c5180d6 0x261e4c383948ba3 0x2764610826d17ad) (w 0x11be23788fc98ab 0xae219fc471067d 0x2d0c34942b984da 0x228c182829d0416)) (q (w 0x2db42be4c57860e 0x12845864b6d856a 0x2ac45a181db158a 0xd1c56e4c5b8316) (w 0x16343ec4c63831e 0x6e2637c82118d7 0x36c48941b9848a 0x244e06e8a6c848b))))) (q (q (q (q (w 0xe52536c9770a51 0x23411a4c8580ee 0x10862108580811b 0x324642c82db0e85) (w 0x2e7a64ac8ef0729 0x2c0704c9f8356 0x2743184ca3800a 0x664557463187d2)) (q (w 0x7d404a8039003a 0x1734094812703ee 0x2762557c25d0bd2 0x2abc1834ca58ab6) (w 0x492557c62d0612 0x24e06080e70126 0x307e31685cd183d 0x169a653c0eb0255))) (q (q (w 0x32ae0958ca98bd2 0x2e9246fc8df1359 0x18744384ba58016 0x32be31685a6995b) (w 0x32c638f81370ec9 0x1b2a542c2f31509 0xb6c4514cb38416 0x178c30b8870996b)) (q (w 0x23c410a8868996f 0x2ffc0418152842b 0x624125814e90d3 0x133a65cc299052a) (w 0x2f40594cbb8316 0xf1447b40bd87ba 0x32fe1928c84997b 0x2132660c3c508b1)))) (q (q (q (w 0x12841ac4cc3893a 0x20f41be891a998b 0xeac4e6437d939a 0x340048bb4998f) (w 0xcb43d68b34976b 0x1a9c48d89cd064a 0x2d5a664ccc717ce 0x332e45c8b578b1a)) (q (w 0x22e41e28a11162d 0xdf42bc854516ae 0x12746648be70d4e 0x14d425085cf166a) (w 0x2d946048cc7076a 0x332a353c91b139a 0x12f433b864b162e 0x33245f386a709a2))) (q (q (w 0x12842e78b35093a 0x302466383b50a6a 0x19de48d89cd16ca 0x2d7c2c781c3029d) (w 0x2f0c3498207163a 0x2d9429a85a300be 0xeac5f383b90b5a 0x15e429883d707a6)) (q (w 0x19dc41e899507ee 0x1a9e4e6837d1236 0x96c198816f15f9 0xe425581d30136) (w 0x14fc25e885f097e 0x11645de85010a72 0x239c33a892d0d6e 0xda424e86450c8e)))))))))) (q (q (q (q (q (q (w 0x191c35383928c8f 0xef459a8be706d2 0x15e426883d31172 0x14d451f89df07ee) (w 0x27344ca83ab16ca 0xdf448d8677107a 0x325462846479812 0xc945fb85a300d6)) (q (w 0x31542138425017e 0x2d9429a812d0c8e 0x16b448d837d0cee 0x27341d58be70772) (w 0x28ec51e894e8b5b 0x20f41d589950b5a 0x2d9429a8677147e 0xdf64e6891b06fa))) (q (q (w 0x215a2d6c5b10fb5 0x7742ac46478b62 0x7762be8269131e 0x71450280051745) (w 0x16cc646837c838b 0x2132353c3ab0cef 0x16c45db483d8b62 0x22e62c2837c90bf)) (q (w 0x246e1be85870b59 0x246a323c5830c8d 0x1984244494f888a 0x28163468518939b) (w 0x5b41c98673097d 0x19ce102820300be 0x192c25f8b8f0725 0x2ef4343868b0d6e)))) (q (q (q (w 0x25b441e4687893a 0x1a1e1b486868d17 0x20f6353896d11e9 0x127434381b30ce5) (w 0x25b4422467386d2 0x25b447c46878b62 0x160c3458ad10ce6 0x2e4c41e837d0b0a)) (q (w 0x13942d64a118762 0x13442c38a110d0e 0xec41be8b930a66 0x182419686868b5b) (w 0x12841e2836906b2 0x160c3e588f915a2 0x25a434585870b0a 0xdf447a885f02d2))) (q (q (w 0x18261d8842d0d4e 0x18ec1b483c51729 0x161424585491886 0x2d3c2048b510bea) (w 0x18246018441088a 0x16b429882250452 0x124c21686a706fa 0x124c259896c8927)) (q (w 0x14d466245ad8762 0x25a429786470d4e 0x124c259837d0b5a 0x289447646098762) (w 0x18243438b7115a2 0x16b44b4858511f2 0x12cc284883d0d16 0xec4216837d0926))))) (q (q (q (q (w 0x8be0b1822e8927 0x124c117894f1329 0x2d52117c6770772 0x50c24c4493826e) (w 0xed430945ad88fe 0x156c1178bcc8c13 0x2d6c1ee461386fa 0x1f4a343c55b0c8f)) (q (w 0x12d44ca468b8b0e 0xe4c47789ea896b 0x2d3403586f6907b 0x11dc5e6485f8772) (w 0x1344298867291db 0x156c65285790dea 0x1ac37986ef132a 0xee45bb8693169a))) (q (q (w 0xdf42d18c0310be 0x161448d8677045e 0x15542d0467386fa 0x184c4c7455589e2) (w 0x168611786771236 0xdf424c847f144d 0x184e0968677045e 0x51242fc3b50ced)) (q (w 0xee424c837d05d2 0x167a174c22f0cee 0x59c48d82e91692 0x11ec1be86770a36) (w 0xba60b3837d10be 0x156c1dc82ed0289 0x23aa42fc9950636 0x167c2a488eb84d2)))) (q (q (q (w 0x152247ac9950ab6 0x23d247cc52f1696 0x23b647688f911e6 0x265247ac5870e5d) (w 0x156c4d744b38966 0xdf411786771236 0x14e2259c6770966 0x1344322892d0466)) (q (w 0x12741968b59072e 0x12d2119c3c506d2 0x1a2c25ac9d9194a 0xdf411786771236) (w 0x179445a83928c8b 0x277a345c369024e 0x8cc25a8409076a 0x168417488ed0c8a))) (q (q (w 0x19cc33b8c030d4e 0x8ce1be822f1236 0x8cc2cf83b50d0d 0x3c447a847f05ce) (w 0x23b425984b50d16 0xdf42d182e9169a 0x22e4339822f0d4e 0x300c29a86130b42)) (q (w 0x165a119c6771236 0x1574606855d11d6 0x22e411988191236 0xb9e1be822f0cee) (w 0xb9c621851b10bd 0x168411988190c12 0xdf433b891b1172 0x161c3e4422f845e)))))) (q (q (q (q (w 0x8be11786a706fa 0x49a119c6b91461 0x23643d742e780d2 0xf1422a42e98fa6) (w 0xed602f891686fb 0x1f3222ac3c50835 0x32bc18244b38d06 0xafe0a082be8abb)) (q (w 0x23322d0c6a50da1 0x21c2309c0c5026e 0xd5c26346459196 0xa9c438467393aa) (w 0x1a1e06387108cef 0x1a2e21a80c7082d 0x1b4c119869b114d 0x217e09b89928d4f))) (q (q (w 0x3cc199821f00f1 0x4a444d830901ea 0x31c09b885f0836 0x22e632c841a914f) (w 0x227a465c8df0b31 0x84c11948cd81aa 0x121e243839291bf 0x309229ec53d1359)) (q (w 0x119c232845916fe 0x1e2c197832711ce 0xc9e1b486af135a 0xcbe25684a71491) (w 0x23ae0a4814d0a0d 0x1abc197830d064d 0x26b433a88eb078a 0x1dc095430d86d2)))) (q (q (q (w 0x4ac1c7841a864f 0x3c435f432f88b2 0x23ae45a86d28d5f 0x28aa476c97d0da5) (w 0xae42c048f584d2 0x1a2436942b98af2 0x142c2d588ca91f3 0x246e53082849197)) (q (w 0x253e1028c1d0405 0x16fa4bec0b104a1 0xa1416a89af812e 0x18b430e83050502) (w 0x8cc2d3821d0432 0xa1412c89ae9423 0x18b430e83050502 0x8cc2d3821d0432))) (w 0x135f 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(35,584376614251204040031361687691),(45,516126),(60,1582191371073917348503010435743750),(69,103367622207080622914215958),(70,1080961228892078221),(73,5801462419665033234209012604674067),(93,56826155070416369027793036),(94,40213568967689717743704510118698860691),(108,118477903405421912725274630),(113,14362787991),(114,12618090910408166268998),(123,163418362162067680691423887366),(126,86322065752154),(134,64986515114354246910296094),(135,101167351849095),(141,959370085461631116),(145,86441110967258649668608022),(146,10551816850933027127318),(147,10551816850933027127310),(148,10551816850933027094542),(149,10551816850382935736334),(152,86441553689107622403383310),(157,10470162465),(159,76171477306276163790143656),(167,91819019944070),(168,94018043199622),(169,98416089710726),(170,124804368777350),(171,14905419600110310195234),(172,74962256293718157952106630),(173,95117554827398),(174,99515601338502),(181,194621209362531),(183,2089335797133173826439968242941962),(188,10846928735012546469894),(189,10847144907794660253719),(190,10847144912192706764806),(200,8523413684433464967302),(201,1035923583082487942),(202,1035927981128999046),(205,7302553858654636807934968194465862),(210,76171514199764864320585902),(220,968375087236817043),(221,1342130966025822218),(226,8486466158037782855851),(227,9150422831807266676902),(228,102266259726479),(232,76171514204273410408284304),(236,307042076660982369729160429596),(238,9187577552375257735339),(241,1040432681274720431),(242,544755278406032920444406988938),(243,1135039612819316912),(244,9298262511619103187123),(266,11142342353119804121105),(269,96718788480622846145724433),(272,2271877479334687806636249575604240),(279,129),(280,131953275027600),(281,576494840922374176),(287,1378131176279400466),(288,34456821063449881121734662),(290,972895731307700371),(296,1089971177462849682),(297,5111783787408652625982233968566452),(303,2434178864865948503441732438204450),(317,168229104672791),(328,1878064824006230066),(331,330794342172799683370721218246018749218966),(348,1121523865061081256),(349,16644513974),(351,576491541783322641),(366,307039355139001662269479469084),(369,4612231017210392854588),(371,86440483710397902728937489),(372,69520097636362101646024718),(373,41875550150665483970452032304861806730),(374,9335151509361906786461),(382,1080943078694838302),(389,8080516174183870578843),(390,2596457949037800486361735711146015),(395,487301631484064890391735115939970007236679),(398,138555177189577),(403,86441110967258649601458198),(407,471007626116393116615566973361070117437462),(410,12027664488512367419398),(411,12027736546106405347334),(412,100957333674372041009610824),(415,8929264588548503953565),(416,1080965627274166416),(420,1040455773166362759),(428,8560329705974532849870),(429,127008761258150),(431,465561775529117575924051373723523167567906),(434,2028466291749552967052931537059858),(437,15503794342),(440,9187505489833484738763),(446,12765664863547799822362),(452,995390085313699978),(454,125358889951439),(456,183623744045126),(457,183623744045070),(458,183623744012302),(459,1504245711217672206),(460,927808049665204302),(464,132506453704911),(465,8043712770121613295754),(467,4722911475605067776056),(468,125358554341521),(474,5276345299920243384342),(479,19109680895795185690677187267669344262),(480,616567288468577138173910843565),(486,12470404365078758055954),(487,12470512451469814947858),(488,12470512453668838203410),(492,8929206034605582499975),(495,65894353330339971014918343),(501,921139219441970303187357696050),(502,123615100178952994481725446),(511,13872496542763753201720),(512,75264487744115471537578184),(513,62266542475435415424983062),(516,16980295766),(518,14362787863),(520,8929264587446643253417),(522,1540279456911474758),(523,1540279456911474710),(524,1540279456911376406),(525,1540278906820018198),(528,9187523502031762817175),(542,1121521666105204940),(543,1139536064883138775),(549,9298280542513306992820),(553,1558296054712647754),(554,12618090910408099020822),(555,316949223900415307494430392345),(556,1558295504352788506),(557,16711983286),(566,5111783787408652626005326196048072),(567,1139543761464516809),(569,1026942225773822109),(570,75264524642109965081100456),(573,139103523545288),(574,1026942225639727261),(576,38689869460746876463071270),(577,307042983687456028022492430370),(578,1135026966354985116),(579,12323460986806127419406),(580,12765628834750780792858),(581,75264524642109967430238414),(582,916151800548492188689950965810),(583,118203473354823),(584,8523368657784717525126),(585,10551929466763308425241),(586,1094496220117393614),(591,549957784193497929607120731413282958934050),(592,1982691),(593,10551929453568162258970),(601,708167595791297905581151739926),(602,1139547611097522392),(609,7505377983709173572520184189345890),(614,96218677297201),(622,2535600816102142132265419658395682),(624,13282160193960348811304),(625,13282196226605859799080),(627,1085494518957547718),(634,1080992019110232232),(635,38688983890914605919617038),(636,9150666051479267508390),(651,277331515939561726010775109666),(652,13429788193594314162220),(654,100065692762255),(655,9335151511561802580140),(656,75264635363083714307678375),(659,13356005721448724906026),(670,4722888963653842223154),(672,12482715703),(673,75264524642109967363121334),(676,98967590600810),(680,6863017558368784269427),(681,1121528813669023904),(682,9335174030110903435433),(684,1026919682631098536),(686,576494841190875168),(688,1135043461982863572),(689,1117027414004408500),(690,6936818046012461760659),(703,1121523865061097589),(715,76473745668184817652138172),(720,24898437182),(722,1026939475719356573),(723,28992077886),(726,139102717714577),(730,14351864145614343323654),(731,8486466158039661658246),(732,14499438098204019736582),(733,14647012050793696149510),(734,14315123789751604543522),(735,282280554021248159845097685010),(736,14942159955973048975366),(737,15089733908562725388294),(738,15089887040847405711394),(739,7637789816663504404615),(740,69520134529876093897367686),(741,3514655),(742,3547439),(743,75264524642109967228846280),(744,1089990971020664967),(745,544997681010171936),(746,3514649),(747,3547417),(748,108208048306936699987705926),(749,3318043),(750,85222285762590),(751,3383583),(752,1292583676697788442),(755,12765709898993713274909),(756,3547423),(757,14499591230488700059682),(758,8892294512816187367510),(759,14794739135668052885538),(760,3187043),(761,3187015),(762,927840490828922958),(763,3186983),(766,3186987),(769,8486484121854260568154),(770,38689426536200734379425806),(772,1139543212178473120),(773,9335174029561080512725),(774,3186995),(777,4722614207239980048409),(778,3383607),(779,3449143),(780,38690090848697359949873208),(781,2810167),(782,3547447),(783,1135020366264647741),(784,80273610948638),(786,37783211921947516931080224),(787,113254932422687),(789,38687692479194765440761870),(790,3547457),(791,14647165200672710262850),(792,16617236416925606785221221818539524102),(793,3318087),(794,3318099),(795,14942313105852063088706),(796,15052993570294320398402),(797,1035926881885814886),(799,1089951383434608754),(801,2072805),(802,11843201539279130247199),(803,599232500292505204447992463560),(804,4722848418062855028750),(805,3514703),(806,1080944184179867760),(808,963869287847886934),(809,117651435413527),(810,3449175),(811,118761685925911),(812,3514711),(814,6862981525173181931655),(815,326707296871351480915138795530875704680462),(816,3514715),(817,2535566147130843135409465820684302),(818,810742502202245148),(819,1116972981198831736),(820,80273610948714),(823,1026941125993849039),(824,118761685926089),(825,1044962122311319758),(826,3416427),(827,11437526309087280939039),(828,16107921520),(833,708157923277643610149401911318),(834,1103514963975757970),(835,927789357228875799),(836,3481963),(837,12618117929806504124441),(840,114852565094406983399596124),(841,11677450286),(843,616559428347343398083389521968),(844,131953877983279),(845,3481969),(846,1121529912375042229),(847,12483526689),(848,16711983319),(849,14362820631),(850,3449203),(851,38690090848689661623533600),(854,1040455772629491847),(855,10551947467966604615705),(857,1035883993079472151),(858,68915671633582329186009230),(859,3449191),(860,27717009470),(862,12323352882822884278286),(863,10551785325185745502233),(865,810742502202146832),(866,4722645732437975711782),(867,125906295447575),(868,9150620988537844391975),(869,576494841190809632),(870,138554572284025),(871,4722929496601989447742),(872,28186771518),(873,28455206974),(874,316947410474810426097557692478),(875,1080961228623446157),(880,100065692762251),(881,61147023387112470661561340508800090146),(899,80273610948632),(900,195616893917576365164294520846),(916,37783396497502685851615294),(925,138555110064257),(933,1026919683100868776),(934,599232500034115663481835536518),(950,819735405792378934),(952,102264380407942),(954,927821796849270862),(956,14315123807345938333762),(958,9297807599670978142223),(961,1666430276203339874),(963,37782879876059936514629661),(965,38689574245281106435366974),(967,2454431560583041301546289728946210),(969,73146875099735434166681735),(971,1135006073687965820),(973,2332702436106670082195404007612430),(975,8929206035155875692742),(976,34760011924705551143452694),(977,1044962122311327951),(978,13651153627726985224245),(979,460562359671255113111567786015),(981,2434178864865468816020628893401122),(982,1121528813870399686),(1054,195616893622293351446029148174),(1070,118210788769875),(1071,10551929457416385806361),(1072,131949516423225),(1073,15302631641),(1074,113813011112078),(1075,599232500292500697545736077446),(1076,62568515887658852229988495),(1077,119857237147681),(1078,2629919),(1079,562984041503260701),(1080,11437373169657520111647),(1081,3449209),(1082,10469253151),(1083,15368200223),(1084,79167052046352),(1085,27586958531725566733702461551460960173513735553030),(1086,13872528070710125060121),(1087,4722911482202137542712),(1088,9663946783),(1089,3481959),(1090,136351924822103),(1091,163424407602926079720237907974),(1092,4464634545523806371902),(1093,15200693644017212915768),(1094,74962256293719262832951494),(1095,8523422700980246069390),(1096,103915594293390),(1097,8929061901822569136274),(1098,4722911480553876734000),(1099,91277699689437103546294314),(1100,126451958202425),(1101,1441214006924009504),(1102,28723642430),(1103,4722645723640808816662),(1104,14508844000472858901004302),(1105,11806492730052850343968),(1106,9187577558973267247304),(1107,17176112156332567938463157061723393491577235765449837701750809),(1108,1396182408629731366),(1109,132506722082992),(1110,819740896169000983),(1111,1121528814205984944),(1112,1044962122311065775),(1113,7896048723000072126550),(1114,3481935),(1115,309521584070549409864685453341),(1116,1932092074401251350),(1117,11806492700915456532505),(1118,4612208486017445126173),(1119,1134987379708313724),(1120,1666456668710273139),(1121,125359158419663),(1122,3481903),(1123,15302557903),(1124,109412398870107956041179215),(1125,4612208498113751007292),(1126,38688836240390374667051034),(1127,153521491862174761384094679062),(1128,1139547609419407541),(1129,4722618710289381769233),(1130,38690090862199362336251929),(1131,16926990841650492131688462),(1132,4722830383871055749134),(1133,1117010367546572857),(1134,1040432131183337622),(1135,4722875423716157022240),(1136,63),(1137,986407080079843475),(1138,139104396017885),(1139,3416411),(1140,136904500256975),(1141,22482518078),(1142,4722852930458239877162),(1143,2744607),(1144,516143),(1145,16711983320),(1146,136904768463029),(1147,4722780864068645797914),(1148,24361566270),(1149,1040432130981970062),(1150,133055538454729),(1151,138548934950973),(1152,66524144861216),(1153,16175112241),(1154,13208413754460270542886),(1155,15368921145),(1156,96723215973956399000846368),(1157,63228831621150),(1158,133047819984926),(1159,842269899086741643),(1160,932347939015483531),(1161,972895730905047175),(1162,9150670557827942449320),(1163,4722645723640808783886),(1164,16711983288),(1165,93694038668630720015155215),(1166,981898531508961418),(1167,8486484158686758821927),(1168,15435874337),(1169,4722722293080878473238),(1170,1914089222441812010),(1171,2028404384168011861222355525255174),(1172,2170465435547780508135207559380998),(1173,1135043453391888414),(1174,3416435),(1175,563012083009437744),(1176,136346555850807),(1177,117659958689849),(1178,13651153631026661179442),(1179,837765749099577482),(1180,16643465271),(1181,66524279136286),(1182,963849490866233359),(1183,13208332681418425950255),(1184,96218677321870),(1185,851283145185796126),(1186,9298276038911934242894),(1187,1277985),(1188,131953073455153),(1189,131951059410991),(1190,14020088508102268911676),(1191,8486322025807343861928),(1192,1135039612819210412),(1193,8486470663288824971398),(1194,118211393167510),(1195,8412683685344585539734),(1196,1657393389933256752),(1197,8486326530506415587462),(1198,1040449725315760270),(1199,125359158419656),(1200,118211594215559),(1201,1080963428250878096),(1202,1103507267595632840),(1203,13691871387),(1204,125358889951436),(1205,1134992876326101023),(1206,136904500256972),(1207,13208620921142909927527),(1208,15089999657227509891106),(1209,5111783787408652626005325860470984),(1210,930969599781064652067789275161),(1211,136903694680169),(1212,856730677555863171585989828686),(1213,74962256293718159898493070),(1214,1089987120515678387),(1215,132506453778651),(1216,9298280542513307254996),(1217,14497194144),(1218,14765596832),(1219,12323397936960294281230),(1220,1121523315976626377),(1221,119310837670039),(1222,1094477526070509718),(1223,136905573990569),(1224,6715263390866586460175),(1225,86441406115155582617075737),(1226,16175104212),(1227,4612231017210124419128),(1228,8486322008206566809616),(1229,6973711533059362496566),(1230,136903627784342),(1231,11806479191216153165853),(1232,1080982672120594589),(1233,13356005721448725102666),(1234,62481180045575623294736281731837919280),(1235,16980066394),(1236,1040449725517127830),(1237,1085494518957400233),(1238,27918336062),(1239,21269960407058144568524047765939175456),(1240,1135039612752101545),(1241,4722645736836559159318),(1242,1040428282691068039),(1243,15975159621249294188566),(1244,136904768421977),(1245,8486475169637500305608),(1246,1121523314097250473),(1247,14362001441),(1248,109413756493959),(1249,7600900817820719300686),(1250,75264635363109006095343816),(1251,86441553801710807428620317),(1252,792729753094414482),(1253,13208413754460270772294),(1254,15827788350986566361114),(1255,842269349062525062),(1256,1121523315976364201),(1257,563012083009781822),(1258,8560329705974331457736),(1259,842269899086766219),(1260,1121530463808970968),(1261,623997044361407791257462669479),(1262,12618090908207934595091),(1263,9187514494833246453960),(1264,11437373169657520209951),(1265,4462635249165255837419295248351370),(1266,1080925486911315991),(1267,1040450275608510671),(1268,38688541092472550863323153),(1269,86441110967250403264249873),(1270,96718788214906620309930009),(1271,132506990485680),(1272,1504253408134668358),(1273,932341891634380939),(1274,8523413693231168536719),(1275,1657395039200706577),(1276,15089945614031377539106),(1277,8855473083357954695207),(1278,9187573055923462799573),(1279,837748700829966351),(1280,131957033476281),(1281,104576695564619044209549341),(1282,14315231909132372639788),(1283,12507189738243388162054),(1284,127000640020519),(1285,119852069642270),(1286,118761685434439),(1287,1121529914053157077),(1288,174245343363429132094363984125183658311712),(1289,1504258905692315655),(1290,824255500577259655),(1291,1121523315976298665),(1292,1121529914053157092),(1293,1666466560019808338),(1294,13318999609771288756258),(1295,1135041812513890484),(1296,13208413748962376736809),(1297,2271889873848535090615370251567138),(1300,86441406115155032525709329),(1302,1040450275608019079),(1303,12483428385),(1305,1121523315976560841),(1306,1974473),(1307,69521647338553068435914952),(1308,1094500068206698646),(1309,1085492869287567520),(1310,623997044361412295409798979800),(1311,9298280542513911234761),(1312,626472924366146514227314466984),(1313,71948015114477511934148206463776186390),(1314,30225064158939170161885194),(1315,30225396227355194209665034),(1316,4722888963654916128830),(1317,64986515114354248252702858),(1318,127008761233513),(1319,842273746773524627),(1320,968376736504135827),(1321,10551929453568162258958),(1322,117109666349102),(1323,38689869460746876731506730),(1324,819750800968704143),(1325,1040455772629557383),(1326,1044962121035997319),(1327,1089990971155439762),(1328,34088149114895),(1329,1040449725315375251),(1330,12618090910408166268950),(1331,9187568539678377894089),(1332,8929075413172348158118),(1333,116009685147786),(1334,911199132516133065542171721776),(1335,262473513392650549699564290058),(1336,16644489273),(1337,1135007172124975158),(1338,8412683685340961161351),(1339,11806479223652149010464),(1340,114859759342597480827494432),(1341,14315123789751940145186),(1342,122407096840658888262115334),(1343,125359158263965),(1344,14905419600110645796898),(1345,819754099772031030),(1346,62126433886240),(1347,96768768655375),(1348,1085463728873414798),(1349,1085463729074946190),(1350,932356186829086859),(1351,8486322025257252274310),(1352,837766299459616934),(1353,1044962122311000233),(1354,8117409665079062012051),(1355,8597218666330316988586),(1356,1040428282691272873),(1357,131951865233441),(1358,41875712504042078660114793303865016376),(1359,623996742129952822722539536440),(1360,972895730300936330),(1361,9335169526511208620205),(1362,1049465168759963790),(1363,38690238436166247341850686),(1364,1116971878398484496),(1365,846820508149126327687409426454),(1366,98416425255046),(1367,589390329183402364563005296721503497478158),(1368,1040432681274695830),(1369,788210208669253766),(1370,708157922834791139744841719830),(1371,1040455773166289031),(1372,1040455773166624934),(1373,117570471175457090184601610),(1374,69823804979453883109982342),(1375,8486466158036507517062),(1376,846824135369716858559388114966),(1377,747788326140383911643862843406),(1378,824254950485975175),(1379,1794072),(1380,12214550582),(1381,38688983814330319892619278),(1382,125908511481958),(1383,16980525170),(1385,29922832695026112912244742),(1386,891425031574052344718489354278),(1387,599232499111764944048062873743),(1388,118207567044679),(1389,127008760782983),(1390,133056410730662),(1391,1121528813870399654),(1392,125359158321309),(1393,119852807692343),(1394,1121521666306465952),(1395,1859699),(1396,136904500256913),(1397,842269348727054478),(1398,13651113095330943262770),(1399,113259361722383),(1400,133053457252442),(1401,1504258906229694478),(1402,316947410622438421332469669935),(1403,12617969311018801094687),(1404,9187564041575301644445),(1405,1657393389933265000),(1406,19948973322278186973741062),(1407,76171477310752275358351477),(1408,1080962878159519856),(1409,102266796621887),(1410,8412526042313250930856),(1411,56826413423925238221193362),(1412,98967590600734),(1413,851283145722814630),(1414,8523413693231168536710),(1415,101716571013289),(1416,127008760971335),(1417,9187568546825404866761),(1418,127558852501670),(1419,1504261105521385542),(1420,122406174417886809864421391),(1421,968374537145409671),(1423,75264155684704447117074579),(1424,842273747109200022),(1425,968382784086392978),(1426,9298248963432396005392),(1427,1932092624492609558),(1428,963870387493060671),(1429,56826413423925238221193367),(1430,8486321992267675230262),(1431,851283146326794409),(1432,102816552026166),(1433,131949784834078),(1435,1040455770549117063),(1436,792729753027223687),(1437,15302557841),(1438,96768768532615),(1439,1657395039200321581),(1440,9187577558973266985127),(1441,1040432681274704047),(1442,13577348635934797389872),(1443,3825655838),(1448,16175096020),(1449,133056342810654),(1454,623997044361407791257462661287),(1456,136355549880488),(1457,76171477306276164662591656),(1459,6752314571529672384654),(1460,131955691208848),(1461,1134975281925840971),(1462,1121515066753458342),(1463,111829881547431942942285874),(1465,1010267275345448851108805279782),(1466,96768768655499),(1467,16173621263),(1468,487304290122605574901487157182466651111458),(1469,1015838),(1470,128104850071694),(1472,981898531710288010),(1473,1135044011469701289),(1474,117659958689855),(1475,927841582420713487),(1476,37783211921947516662448157),(1477,13208386729564038815782),(1478,128106460790951),(1480,1135039609061081193),(1481,16175112368),(1483,9298194954321929101383),(1484,1040455772629418127),(1485,1085463728873414795),(1486,614091105974070521880817033383),(1487,8929061902373466005673),(1488,569518312424582741825109966982),(1490,96768768565387),(1491,9298276032309361516649),(1492,1121530463808970936),(1493,1121521666306441376),(1494,828762948898177171),(1495,1121523862846480534),(1496,9150675058121249792105),(1497,1117019159009247337),(1498,8412526041763293757582),(1499,1116991675178483832),(1500,9298122849998177460310),(1501,9298249001915302977622),(1502,13355924648408021327914),(1503,981870491076845706),(1504,7600851288121161212048),(1506,132506453778589),(1507,13651113095330339184727),(1508,66526426882078),(1509,117661100073106),(1511,124806650757288),(1512,74962256293718160435437736),(1513,8412557571359201657000),(1514,1026919682631073959),(1515,1135041812513841332),(1516,9298249016208954138736),(1517,8929206002164486258781),(1518,911167394966475503928498061328),(1519,30225912776724953459679272),(1520,9297861641219789971484),(1521,9150404784419448447030),(1522,108203325485551235583762502),(1524,113643749955257346237980728),(1525,68915671629080378624761991),(1526,111830250545370408986271794),(1527,127558851551271),(1528,222849155601896803509655912454),(1529,842269899086995622),(1530,1121515614361501830),(1532,11806492698165737947153),(1533,1825612478803387970104063732891663),(1534,1121528813870096557),(1535,932341341542989959),(1536,104576695600647841765384221),(1537,1056882),(1538,9298262516566905512115),(1539,842269349196734606),(1541,12618662935181008764995),(1543,68916815309192502525001883),(1544,14462706763836066160646),(1545,136353804664921),(1546,828762946549137542),(1547,1135039057962598461),(1548,8855419025868774957083),(1549,931005871798895159291025457208),(1551,8782736489774992624030804913422350),(1552,1121528813870317752),(1553,8043744286519219970071),(1555,569514684466392652439331405958),(1556,12027736552154121953286),(1557,119857237680263),(1558,6490995067489639504845258354974752),(1559,623997043402050974995499638963),(1560,1080977168656080974),(1561,1117005969499996217),(1562,9150404814659709632569),(1563,127008760193063),(1564,8117553800061904306330),(1565,1026919682966642856),(1566,108203104088588605979025455),(1567,708167595791297905581151739918),(1568,113262180294671),(1569,981883686357368922),(1570,1116958684124274711),(1571,100953792421997815033094158),(1572,1135039061318017102),(1573,891425033308082321392344514600),(1574,1022435325195247754),(1575,8117553796212875042955),(1576,86441110967250403264217105),(1577,9150666051479267893455),(1578,76171514204273961841918163),(1579,792351447360810974626846310432),(1580,1040450275608486038),(1581,599232802376341104124293931181),(1582,981886975428763675),(1583,981886983817388059),(1584,916151800327122187177320833074),(1585,1089998117309702279),(1586,12550094872),(1587,1040455771018895529),(1588,8117553797862142509210),(1589,16242139250),(1590,85771570913311),(1591,16241279066),(1592,111225787635561995961163824),(1593,842273747645841542),(1594,1035945570160394329),(1595,1134973634403524632),(1596,8597020504648110669993),(1597,15052930516600733884422),(1598,30225912736189258144243752),(1599,8855279414280326471707),(1600,1116958680500396061),(1601,968376736571383955),(1602,1504245710949048351),(1603,1080925489058799639),(1604,69521167570066619963170950),(1605,8929174493463661822102),(1606,16980508784),(1607,133049028067385),(1608,1135040157474242621),(1609,74054823978158554413744268),(1611,1085468127255675049),(1612,1035930176594993251),(1613,12766074691113890070554),(1614,109412029908202684592807978),(1615,8929061901823307538601),(1616,8043712753078981705863),(1617,14362534027),(1619,10552235702191046967310),(1620,19261292606),(1621,4722645723090717425678),(1622,15975272211790069809183),(1624,16241279009),(1625,797207506949996576),(1626,96718788498665282604367901),(1627,10588822942266880737311),(1628,6899911046515867697290),(1629,1040455772025577647),(1630,38689869393186286123597850),(1631,1504311682250694687),(1632,12765664862997775466522),(1633,1116958686003912803)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2546965,get4 s2546965 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2546965 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2ffa512c2590b7d 0x10341424a27831a 0x2e1449985a70c3a 0x3e2499c7b3045e) (w 0x6404d8a7d0066 0x10340948283113e 0xb540ab85db0eae 0x1c4c1528305133e)) (q (w 0x26fc3ef8777100e 0x22742e589330f66 0x2e1411785a70c3a 0x1c4c4f68219043a) (w 0x2e1411787b3137e 0x1ae420488150c46 0x132a07cc22f170a 0x13a40c182070736))) (q (q (w 0x288a265c6510bda 0x184c3ab44e98342 0x5944a8822f0416 0xe6c10245db82da) (w 0x131c2f684cb037a 0x1c4a265c81309ca 0x27641ac84cb0bb6 0x176e40984e50992)) (q (w 0x9b451f84cb0b9d 0xe82136c8130aea 0x9b4610835907fa 0x20243d987cb0bb6) (w 0x203c40984e50812 0x82c480426d81f2 0x1ecc265c9bf07fb 0x8dc45982ce8aeb)))) (q (q (q (w 0xc14140873505a2 0x1aec316861d133e 0x1f2c5c288db0ada 0x16a42b387b3137e) (w 0x5b41028025102a 0xe6c33940258406 0x81401284d1098e 0x963d989bf07fa)) (q (w 0x2e1446d86b91115 0xff64a884d10ace 0x2eec01281bd0aea 0x203c3e5826d0b52) (w 0x96204881501f2 0x253c54b815f12a1 0x1f2c0de83fc84db 0x20542d480f9101e))) (q (q (w 0x132c07c880f04da 0x9b601284090f66 0x1a041fec27915a9 0x1a9415189710a76) (w 0x1b4411986cb1106 0x201c406849d0da6 0x132e40589bf0eee 0x2e0c4a745758416)) (q (w 0x1d5a2edc0f9101e 0x14ec530827f0252 0x17a444186a5097e 0x169c36986d109a2) (w 0x20344a884cb093a 0x2e142ba85db037a 0x20443d989bf045e 0x205407c880f0f96))))) (q (q (q (q (w 0x204c012880b0812 0xeac3f8426d84da 0x143c2e286390652 0x12fc28181710a22) (w 0x13444418689097a 0x20344a8849d0da6 0x1f2c2ed81b3037a 0x1ecc3ef8777100e)) (q (w 0x153c40580f9101e 0x204c5c2822f0a9a 0x140a0b8c8150a8e 0xa8c2ca850117be) (w 0x1b4c11986cb0d12 0x5c4105880d093a 0x9b42a7822f170a 0x102440a80251016))) (q (q (w 0x20443d989bf100e 0x21fa012c4a103d6 0x287c61041718552 0xee4407426d9752) (w 0xda4406440981f2 0x1b41c9858d100a 0x1fc444e864b0dda 0x1e7459487cb0812)) (q (w 0x3e440783ab004a 0x3e635c86b0804b 0x1f2c2c5822f0049 0x10261b488ec804b) (w 0x2c12265cca9024d 0x11622a6c2e105be 0x1ef42bac3c506d2 0x1d922edc7b50f62)))) (q (q (q (w 0x1d543ac87610aea 0x184e035883c8bdb 0x1aee1968b271139 0x540ea8261124d) (w 0xc2404980e7033e 0x1b3a049c12901d2 0x31fc3eb419f8a8e 0x1e761de8a488e6b)) (q (w 0x2f4c58082690529 0x12323d9c17f1062 0xa7414a823716ba 0x169c352862d060a) (w 0x2a6c47082d10da2 0x1ecc170822f0b16 0x203a3d9c5870316 0x10d435b86a50986))) (q (q (w 0x2a7c38e86d1085a 0xad414e88530e76 0x20c45e98b01052a 0x1cec2d044c390a2) (w 0x8dc1448b5d091a 0x238426181bd059e 0x162c4288849093a 0x62c420858702fe)) (q (w 0x217440744c38f66 0x120465e88f7064a 0x3ec07f864c8b43 0x212423485a08f67) (w 0x5b4082822f103e 0x1d0407588551082 0x21440c484c30f66 0x20f62c3858b0316)))))) (q (q (q (q (q (w 0x82c1118c6d10dd 0x1140de8741040a 0x161c42a883d0c9a 0x62426187b30ec6) (w 0x212411785a0907b 0x207c2c5846910a2 0x3ac42a8841020e 0x214c5ec8b888b43)) (q (w 0xa7415a8a9b0b16 0x11a465c874110aa 0x16843268105103e 0x62c0b6883d1602) (w 0x1d042c3885502fe 0x23840c484c30f66 0x2c022d0c2990987 0x9a41018b0f03be))) (q (q (w 0x1be409c8232907b 0x824101807b0416 0x70c2d08763053a 0x2176470822f0986) (w 0x80c445c20b0465 0x4e414e822f11c2 0x1ad403f86f90ec6 0x20c42d082430986)) (q (w 0x22ce42e824b0c9a 0x14ec131837b0905 0xc1428185070b22 0x1a2410b8c61093a) (w 0x8cc42086a50c5a 0x65c36885a70da6 0x21242508bd315b6 0x4e445981b3037a)))) (q (q (q (w 0x1ad403f86f90ec6 0x238442888310f12 0x92c3268243046e 0x168414e822f10ba) (w 0x85e261898d10a6 0x22ca42ecadb11f5 0x85c15b8b01037a 0x130c14d82430b42)) (q (w 0x24e0498304842f 0xcc2ea85cb0c46 0x245c44e86b9113e 0x1fa43b188e1026e) (w 0x130e117882f0f12 0x203c10081c31495 0x4dc48b843500be 0x2fc3b188e10986))) (q (q (w 0x85c145828d053a 0x1c74429822f0356 0x1ec11a45a19602 0x17560e18b750412) (w 0x1d8c4708137122d 0x17c117871d017e 0x5842ea48b3842e 0x203c21a84c28bab)) (q (w 0x22cc2ea82091496 0xa7405f88530b42 0x1c7410b828b051a 0xad415b8b008b43) (w 0x1145df45a18b42 0x20f456282cf0f66 0xa34418858d0d6a 0x6f40b282170516))))) (q (q (q (q (w 0x4cc44f45a18b42 0x17563b1822f11c2 0xb3c07587b30e82 0x2b1405f8209051e) (w 0x4e44f446b5842e 0x1ff437c876311c2 0x193435a808300f6 0x2b142d080bf0aca)) (q (w 0x30642ea46b5842e 0x20c42a687630e82 0xb8a2eac217017e 0x1d0423487b391c2) (w 0x17540ef8b0105be 0xb44161829302fe 0x1cec428881f0d6a 0x161c2c5858d10aa))) (q (q (w 0x1c722eac8530b42 0xacc261473b826e 0x130e38e880f086a 0x2fc1498aad01ba) (w 0x85c2d081c310a6 0x320c261483d8baa 0x2fc41e81890c9a 0x85c2d081c310a6)) (q (w 0xc3440f44c38baa 0x1adc21685d88bab 0xcb424e86d10d76 0x2df42c3844a8bb3) (w 0x6f41498bd30486 0x20c456280290046 0x8e26185a1042e 0x29241e2858d103d)))) (q (q (q (w 0x14844208545093a 0x8c55682930316 0x214426185a1042e 0x1932011c8490b16) (w 0x203a41ec0db01ba 0x238410b883d0046 0x9c42904023845e 0x8bc47089ac8a43)) (q (w 0x238409c891691b7 0x1ec37c8763045e 0x2fc0e1820900be 0x8a10bc023042e) (w 0x2c02459c8b3121e 0x168445981df0a42 0x1ad410b817f0986 0x8e01181c3045e))) (q (q (w 0x1cfa10bc13310dd 0x141a261c84f08d2 0x4cc39f452191f2 0x106461187588b43) (w 0xa9c3ed46b581ca 0x23b611782329167 0x32c452948f791c2 0x169a47cc7c10eca)) (q (w 0x146c48a490f936e 0x84c0f9491582be 0x249e1148a9883e7 0xc3c18985010fcd) (w 0x2636152871e9267 0xbe402d49b78466 0x287e03b839693db 0x2dd2450c0691141))))))) (q (q (q (q (q (q (w 0x90c126844b035a 0x30ba511c28f0516 0x112c27a831b06c2 0x1d2a515c243049a) (w 0x325c1018a31844a 0x2da40f44ac58486 0x28ac62d84410afa 0x2b14121824d0e96)) (q (w 0xa3c0e1828b1232 0x288e03d80831446 0x1d82568c2c90411 0x1d943ab875f0bb2) (w 0x1d8a2ecc8e1045e 0x197c40f4b0f8a5a 0x8bc49185d88cbf 0x1fe45b787f08bb3))) (q (q (w 0x2c763f987ff0ff6 0x2562593c8e711b5 0x247458e4b298426 0x133c2ec86d10d4a) (w 0x1766470822f0942 0x29fc1d981431755 0x1da45998528966b 0xcb422a4b498ec6)) (q (w 0x2cd41c3805c88ab 0x13cc09689470176 0x1a4c51585d902be 0x2b4426782cb14d2) (w 0x92c11b844b0b1a 0x43c14780bf0486 0xa2c48c802b01ba 0x9342508c7311c2)))) (q (q (q (w 0x231c474860a8177 0x2ee2c380ba870f 0x251a305c2130ec5 0x1a4c2ec812d15f2) (w 0x112c277858d15a2 0x2fc121824d046e 0xac06e810f051e 0x31cc470828b1232)) (q (w 0x5ba05dc5870176 0x14fc25f854f0796 0x163448687590a76 0x220c3b2875b0ea6) (w 0x1a4c46d86d3125a 0x72c0e08ac5045e 0x1344278875f0e96 0x8dc225826d0ed2))) (q (q (w 0x2ec018828f0486 0x93402d828b1232 0x2bb440e410f8b0e 0x2bb439f41c19042) (w 0x7060e080f10e86 0x70439e80f11035 0x8bc46d889f125a 0x15f42a2894711c2)) (q (w 0x9b408780bf046e 0xa2c12682430b0e 0x141258bf50b1a 0x324c0f4410f8176) (w 0x2fd42be41c1980a 0x43c02a81c104db 0x13c43a582cb14d2 0x92c12685870896))))) (q (q (q (q (w 0xa2c48c80050486 0x227202ac28f0176 0x1fca087c22f05e6 0x70c5b341c19556) (w 0x161c51144ef8176 0xf8a277c0bb09de 0x29540f444f187ee 0x15f22d1c6930b46)) (q (w 0xa2c2d185d98882 0x92c07084ef0b0e 0x28aa277c0bb000a 0x288c47d8201035a) (w 0xa2c121824d0896 0x2ec0e18055051e 0x15c02981d08b47 0x251c07f8a7f022e))) (q (q (w 0x4b448c84f300a7 0x28ac275805280af 0x9342c3844b00ae 0x15448c80bb0486) (w 0xc1a029c28b025a 0x188c2948057982e 0x45e2f285df0d36 0x1ff4401861f0d2d)) (q (w 0x312208bc1170246 0x14b402b44eb8246 0x17942ef869b0c46 0x23c405f811709d6) (w 0x13ae1098854822f 0x22d40708cbf0849 0x23c405f81230bca 0x13ce10987fc8247)))) (q (q (q (w 0x112c26881170246 0x145fa857d17ae 0x84c5998696822f 0x1d8c392876905b6) (w 0x14c02a84ef022e 0x90c05d800517ea 0x8bc145824d0496 0x2fd42be81e91342)) (q (w 0x2ec002828b0496 0x15f2029c58700aa 0x14a08bca5f09e2 0x301424c40538586) (w 0xa2c125826d17ea 0x4b42c380bb000a 0x48e17289468177 0x236a0f4c4a11571))) (q (q (w 0x1d943af890d0522 0x245c34a8b488523 0x2f7437c42e58d72 0xb945a480690dfe) (w 0x1ae434a83ad1296 0x134411780bb017e 0x1a4c121828b0896 0x168c029824d11c2)) (q (w 0xc8a029c0550b0e 0x1561db83ad0fee 0x1d043b180770cbd 0x286205dc7fd10aa) (w 0x1334349424d82ce 0x32aa145cb2912b2 0x25b42c044cd93da 0x12c47d8abe89df)))))) (q (q (q (q (q (w 0x2c140bf8a908b47 0xe061c0839c8bcb 0x197e0348aa91279 0x1d5234bc0530531) (w 0x1a5c149473f8c4e 0x6160c282b70d2f 0x322202ac3b300a9 0x16cc4514753800e)) (q (w 0x225e17b88968fef 0x32d242fc2f510bd 0x16a44ba48a38b66 0x7ce17981f291e3) (w 0x218a10dc5b10435 0xbec55a45b19726 0xbe617c88ce85f7 0x13a210bc2f5042d))) (q (q (w 0x1142d144e98952 0x16ae2d58aa68b47 0x315a44ac5af1129 0xc4431845b38b66) (w 0x1ad620386b48c63 0x15a1dfc311077d 0xbcc6164057845e 0x24f64798972919f)) (q (w 0x11b214bc2971351 0x16bc4d2446d91e6 0x1b363668a9c92e7 0x2aba4bac2f11485) (w 0xbcc60f49a585ea 0x229e17a88a693db 0x188c50cc22f060d 0xbd617a81290bbe)))) (q (q (q (w 0x181230cc5af0c31 0x5941e042f785ee 0x77647981dc8783 0x168a0cfc5a9033d) (w 0xad452045a3800a 0xa5e1a182968c0b 0x294a366c5670d99 0x1a4a511cbf10066)) (q (w 0x24ec3a74a2b80ee 0x29061058a869277 0x311a521c583159d 0x1df43b44487890e) (w 0x121e47584868efb 0x295606e80db02b5 0x29a638a80c50f69 0x2a1e38682b30fb5))) (q (q (w 0x2a4e54981ad1531 0x22254ec4c50b01 0x2092553c0070016 0x23843654aa996d6) (w 0x2ad610f86a6955f 0x1eba55fc93b0ecd 0xa9c42948b39166 0x2fa43b34ad18f7e)) (q (w 0x87c36e4aed8ebe 0x1dc3fe4af98ec6 0xb6c3ee4b4b8ec6 0x8a45184b4d8e5e) (w 0x21a643482089463 0x106a5a7c5f30cf5 0x216230dc2870c36 0x3543af4b5597b6))))) (q (q (q (q (w 0xfec2004b578f76 0x10064a486ca87f7 0x167453c81d70b79 0x6761838305033a) (w 0x2d6638182b30ecd 0x2d6e11182271611 0x4525afc75d1675 0x3ec5af8479016e)) (q (w 0x1e7208ac12d128e 0x254c4a889db1256 0x162c0408765121a 0x2d6c3af805b040a) (w 0x60417081a7058a 0xb7c4a181830352 0xa1405f840d045e 0x1d3c15286d10c2e))) (q (q (w 0x250c02d816d02fe 0x2d6c5858703045e 0x48e091894705be 0x1b320c0c3b71669) (w 0xee424c82b3085a 0x2d7c0c084790ece 0x16c096858b0b0e 0x18820d3c7030eba)) (q (w 0x69c4da89d7022a 0x10b44d041158246 0x2d7c159887f075a 0x6043b2892b0ece) (w 0x1d7402d858b0b0e 0x1c0c08a822b045e 0xee44d0405b928e 0x26144b241159676)))) (q (q (q (w 0x452091c47f0b5a 0xecc4b48115875a 0x16b657c86ca834f 0x23523cec8631479) (w 0x2384484487f878a 0x169c31688d5845e 0xda41c9490d845e 0x26161968be492cb)) (q (w 0xc224d0c50b15f5 0x1f4423d49b58266 0x17862f08124947b 0x172c3d889eb0dc9) (w 0x2bee44f889d01aa 0x2692585c1390ddd 0x8bc4a586f90272 0x1fa63c4882f0fd2))) (q (q (w 0x16b6470822f0b59 0x2014411887d0e29 0x1fdc568487d845e 0x21025adc22f060a) (w 0x214440f884916de 0x84c2954b5f901e 0x20144c2881a96cb 0x1d9a402c823103a)) (q (w 0xc5c25e4b679792 0x2dae07180b2862f 0x125209ec13d0e41 0xacc3804b718b12) (w 0x2e1629a8a3e96ff 0x6660d18199097d 0x1f521c2c385115d 0x2cb43de4b899932)))))))) (q (q (q (q (q (q (q (w 0x2e3e34084e2965b 0x6ea5c9c64b072d 0x5b448746018c02 0x2e5653883a6921f) (w 0x2e8e37c81390ec5 0x211a5d4cb9d040d 0x1a44d24bab8a16 0x1fac3b286fb1777)) (q (w 0x2eee1088bba977f 0x20343b0885f0e35 0x211c16d873c9787 0x2f362c58c629793) (w 0x1f943c088271775 0x2f1c40347e58dea 0x12b425388171066 0x1bf45f686fe900f))) (q (q (w 0x2c2c3ac48178dde 0x2bb64958aec9617 0x1bd437f84d312e5 0x25ce57681390dfa) (w 0x1f8c3ae88a70e2d 0x2b845724bc78efe 0xe2c4908bc715cb 0x2f1e096829d045e)) (q (w 0xf145e3858712e5 0xc0c5d1813b1616 0x1a5435889bf1962 0x8cc2e586590c5a) (w 0x252c44e85a70d72 0x16342c5822f11c2 0xd025d1c29d179a 0x6245ff8207037a)))) (q (q (q (w 0x23845d18693010a 0xc0c4b98cb08683 0x1a542d3862d0466 0x212a181c6b90d62) (w 0x210c42b885918e2 0x2144e0891c92e7 0x27061a0858d000a 0x1f7c3bb8bbb0ead)) (q (w 0x169c34986ed137e 0x27044d6892d100e 0x162c2c6822f11c2 0x1bd45b786f68eef) (w 0x1f7c09c8b528fbf 0x2c2e58583c50a7e 0x1d7c3ac8b6f0ec1 0x1f9c3c289a496a7))) (q (q (w 0x1f943ef8b6f00d2 0x1f845dd86ee8fbf 0x2c2c5a987df0ef6 0x25243498777045e) (w 0x26b449688070b4e 0x2f3411788e11382 0x2efa3bbc58b0b1a 0x1a4c3bb878d1962)) (q (w 0x24b440385a71292 0x8bc47089c1135a 0xa4a3bbc58d0b16 0x1ddc11b82950052) (w 0x1a43b143418682 0xeac1a047778df2 0xa6c0d88bd28683 0xd0214cc4b10532))))) (q (q (q (q (w 0x4dc3b34341875a 0x162c250477b8e42 0x1f965dd85a68fbf 0x1f9e11786990465) (w 0x105a4e0c4e514b9 0x16242504b0b8cb2 0xa5c1ec4ba394b6 0x63c0028c4d145a)) (q (w 0x12c4474429794b6 0x4b411943d994ba 0x252417584790932 0xa7404281c90462) (w 0x160c1bb857d073a 0xeb4463839f0aae 0x23841ec869d0012 0x12c42768347045e))) (q (q (w 0xa5c1a0800514ba 0x296c25089c11746 0x72600387928013 0x172c62f818105f5) (w 0x8c6117810f113e 0x1d4214bc0050b8d 0x1a4c3e886a30462 0x251a118c8e1052e)) (q (w 0x1f44118812d15ca 0xbae22089128463 0x28544a442318462 0xa7412942fb8416) (w 0x4b42ab855f0466 0xc8c1c38499114a 0xe9411788e112da 0x4e41844253873e)))) (q (q (q (w 0x24643ae86f3053a 0xddc461825286ef 0x8c42d3862d075a 0xd04470822f0012) (w 0x2144a4400985d6 0xeac00483ad05f6 0x8c647085a68013 0x20c2e44253845e)) (q (w 0x89410142eb800a 0x258a17dc189037a 0x6344bd437782c2 0x6c427c43d995b6) (w 0x15a437141b18992 0x127a2abc2ad0562 0x2fa426f84dd04b2 0x14542a385af0ada))) (q (q (w 0x1a9428986370aae 0x1b44171819f0d2a 0x1cc439387390d72 0xb8e2a385ab0b5e) (w 0x151c2d78b7f0add 0x3e63a285af01f2 0x1c0224fc4390e01 0x1ac424f82e3086e)) (q (w 0x1d142d780f90d72 0xde419c873281f3 0x1b6c3208639075a 0x242455a8a7713f2) (w 0x1cc4393873904ee 0x10dc44e864b0c46 0x1ae43588be90872 0x126409685470b5e)))))) (q (q (q (q (q (w 0x3e42318701086a 0x1d145bf8997085a 0x1cac25088b085c7 0x4b4171872d119e) (w 0x1cf421684d10932 0x2dfc5f489970ada 0x148c35c86230d62 0x151c29a85910b5e)) (q (w 0x3e607c84630e8a 0x2d42171c21f0ded 0x2f3c56f4339941e 0xa453a449f97aa) (w 0x137655c8abd14b2 0x1c8226fc3810645 0x19c44dd4515818a 0xd0c56684de8aaf))) (q (q (w 0x224a26fc9e707aa 0x2c34003802b1642 0xae22b4c4a115ba 0x2bc4a945ab9316) (w 0x5345de87848b5f 0x20c33345c78292 0x46c02c851e8b93 0x1661d98b3b0246)) (q (w 0x1f040b682a71421 0x2ec43d488b10992 0x24bc4e9821309a2 0x215c25088330f1a) (w 0x48e10f892e8237 0x147e41a81810df6 0x8ca31bc97f0aa5 0x1572157c20f055e)))) (q (q (q (w 0x16d453d82ab05a6 0x20440d3874301de 0x269409380c10186 0x20d403b89230926) (w 0x2eec37d85e911c2 0x1e343f588330eca 0x1c7c658822f0462 0xeb43ff40ef8f52)) (q (w 0x1d945dd86fb01de 0x1fac3c68cb10462 0x3be11787a91066 0x3cc44f809908b1) (w 0x902118c89d0cc2 0xa0c0198261002a 0x23e425180e701d2 0x1fac2f485d70c3a))) (q (q (w 0x1f0406a8cb111c2 0xc1a00ac4350eca 0xa455682cf05a2 0x17c10282090416) (w 0x227c48b862301d6 0x2fc07788e10d72 0x1d94601889e81cf 0x2fc65888e101d6)) (q (w 0x1ffc628876481d3 0x23844eb89f30df6 0x1f02130c0ef0386 0x238411b828f050e) (w 0x1b2a31cc16d017e 0x82431c82cf05a2 0x82c3b2891700be 0x169c2e5861d04c2))))) (q (q (q (q (w 0x70c05f88e1113a 0x32c40748c0301de 0x300c073876481d3 0x1bea073c0e91962) (w 0x214428583ad13ee 0x1a5442c884b0756 0x23842c38c030d72 0x19ac194816a84c3)) (q (w 0x19c2da85c10ef2 0x2c5c37d83e500c6 0x1e341dc899512ca 0x214441a88330fd6) (w 0x2ef4204850b0a1e 0x24442582610ffe 0x39c0d980e90c7e 0x192c2c6882110b2))) (q (q (w 0x300c3698689113a 0x1f02031c8e10b0e 0x323c42b8697131a 0x2cf41058233053a) (w 0xa465880ef11c2 0x1d92014c22f00c6 0x18e410896500d6 0x1fac12080f515e1)) (q (w 0x39e0af8c7880cf 0x3a61e380cd065d 0x2472130c26511b9 0x293a194c39d009e) (w 0x17c17a432f8316 0x22d4031884a85eb 0x31ac4708c030da6 0xeac3ff83b90df6)))) (q (q (q (w 0xef43c587fe80c7 0xa42138c591096 0x300c40888e10fb2 0x31ac5678b551042) (w 0x46c470851e878f 0x300c42c8cb111c2 0xf1c0318851159e 0x46c42543c79096)) (q (w 0x300c42c8cb111c2 0x11040318851159e 0x19ca08dc811078e 0x18e627283c78756) (w 0x354153891b1201 0x46c65887c111f2 0x8bc2d3861d0bd2 0x15a4101463f91c2))) (q (q (w 0x215c1d5863f0316 0x46c20380ef0c72 0x2fcc14c45698942 0x26ba31fc18b1162) (w 0x17c103816d131a 0x17a431f87c111f2 0xa42b488510b4e 0x2384419878d0fb2)) (q (w 0x128408d80ef1962 0x1f0208dc765045e 0xa744c680291562 0x3bc47082330fb2) (w 0x8bc08d820b1962 0x11ec53f8c908237 0x8bc4db4569906a 0x1eaa31fccb111c2))))))) (q (q (q (q (q (q (w 0xf9428882a70546 0x29e42cd859d0aba 0x260c23185690646 0x20d4419878d0932) (w 0x1b04311884b1962 0x15a6470822f0d72 0x87c5d88ae90df5 0x238441a892f1342)) (q (w 0x324560459d8236 0x20441af866b8e3e 0x265451d87ff07ca 0x218c2ce88510756) (w 0x1fac3c68569085a 0x212c08d8843106a 0x196432586b90d2a 0xd7e470822f113a))) (q (q (w 0x1614408866b1041 0x46c41a83ab1476 0x2e521f2c499085a 0x238422288571762) (w 0x15a6216822f0236 0x18fe37d821f0c7d 0xf9442885691676 0xd7c42c847b0932)) (q (w 0x227432c8277106a 0x21421afc8e1045e 0x1d403343e58c7e 0x245c4d987d905a6) (w 0x31435f82a51176 0x1d943a187ff0e3e 0x188c6588143075a 0x23842d385e90d72)))) (q (q (q (w 0x29844b28c6e80cf 0x169c30e884b050a 0x8cc3ff889d0c96 0x1d9223dccb111c2) (w 0x1c7c152847b018a 0xd7c03383e50756 0x5442b4067845e 0x1d0c0d3851f1022)) (q (w 0x15745678859133e 0x32c441a871f054a 0x188c2d3884b04ee 0x26da00ac8e10d72) (w 0x32c400a86fb043e 0x2654428401591c2 0x19c18d8835002a 0x167442540159806))) (q (q (w 0x238442886b90d2a 0x19e5678859045e 0x1c7c35d80c70ec9 0xeac51d87ff1022) (w 0x10b424b886300ce 0x46c42188e1106a 0x142c5364067845e 0x8cc14e884b12e6)) (q (w 0x19c56788591962 0x18c42886b90d2a 0x19e470822f0236 0xa744cf81810e85) (w 0x32c407788351972 0x1ae43118acf10b2 0x87c37d88e1045e 0x543e0806310a2))))) (q (q (q (q (w 0x2ec44e940158052 0x3bc4eb884b002a 0x238408d8acf10b2 0x19c10f86fb0416) (w 0x563ec806310a2 0x28c2014c13518a1 0x18e0f18b43048e 0x18bc11d83c30a7d)) (q (w 0x120c346868f0b6a 0x75c0d085250a32 0x1b141a980370036 0x169c2e68b8b03f2) (w 0x26b449686d31106 0x19e24e852106f6 0x1c42077ca230249 0x1c8a08dc717071a))) (q (q (w 0x287c38141258b06 0x1a4c4588a7083af 0x1344263832503ae 0x1b4c35888b50ad6) (w 0x265c2d483690d72 0x128439187150a8e 0x162c2c3858d002a 0x1c6c2208721085a)) (q (w 0x5208dc8e10236 0x46c38641d78b12 0x8ee2a388ca8237 0x1c8426989d30e35) (w 0x49408d87190882 0x1c8a092c8e10e3a 0x238444485470b0e 0x1104390871d085a)))) (q (q (q (w 0x46c38c8125002a 0x1c5c21d89950e1a 0x4962c580148237 0x1e7a123c7210a8e) (w 0x11c423c83570b16 0x166c16d870114fe 0x16a408d871708c6 0xdb45f8435f8e46)) (q (w 0x27a41c98965012a 0x42c381806b13d6 0x169c2f4870f0e0a 0x51409686d3116a) (w 0x1c441dc86d91426 0x22d41af84990756 0x46c35c86d30d82 0x16a438c871b048e))) (q (q (w 0x91e47087230e42 0xeac4ca83d50aad 0x91e123870c86bf 0x1ac4f5844f0725) (w 0xdb6470812d0e06 0x22d41b6878b0e35 0x23842d386d30bd2 0xf4c36c83bd0e2a)) (q (w 0x26541dc8557045e 0x1c4408d87170932 0x28dc5b88a3e86db 0x91c08d871706da) (w 0x192438d42478756 0xeac388870300d6 0x16a447083b90db2 0x2c5a1b6c7210e46)))))) (q (q (q (q (q (w 0xc9438d838d91d6 0xdb462a8425045e 0x91c1d5871111c2 0x2b1c38a436d8236) (w 0xe3438a436d86da 0x16a4388871b0b12 0x1c84212832511c2 0x26541b689fd07aa)) (q (w 0x1c5c39182470756 0x161c386411b8236 0x126208dc11b048f 0x4b44a3836d88fe) (w 0xf560c58b748787 0x1c6a1f2c49d1191 0x319221dc21f125e 0x1c44380871b0f0e))) (q (q (w 0x10ec36c83ad034e 0x238438687030e2e 0x91c391811b0e3a 0x1ac4c38c508237) (w 0x74423783ba848f 0x1ac3d841d18706 0x10d441143838dca 0x106420d83c50e2a)) (q (w 0x182421f8a3a8777 0x10ee29a858e8833 0x1c3221fc0c50235 0xf1430d412f825e) (w 0x11be21f8652889f 0x10b42208a650049 0x11fe2c389a688f7 0xd0c333804d1519)))) (q (q (q (w 0x117c48e448394c6 0xd14042839d000a 0x8240e186668943 0x1204426451994a2) (w 0x2bc215851f864a 0x147c5464525845e 0x5b42928667009a 0x23842c580150a32)) (q (w 0x14661178483108a 0x2384104805f0995 0x14641a7451f845e 0x17c547891d1702) (w 0x3ac44e85cb024e 0x29c005800711c2 0x8bc25b8767020a 0x149664087448a33))) (q (q (w 0x146607d87670a32 0x237440988cd0f85 0x149428c884514c6 0x29c05680fb0ece) (w 0x2b611788e101d6 0xf1404f82d70b7d 0x106c18382a3053e 0x185c32a8623050e)) (q (w 0x128c17c85e30bbe 0x1f0c0b6832501aa 0x208c3a28209073a 0x1342d188130a4a) (w 0x1d9c08380ff0106 0x20dc51386670906 0x82c47080eb0f22 0x233217cc22f1392))))) (q (q (q (q (w 0x247408187670a4a 0xc1e11788e101d6 0x238402f89170ecd 0x32cc1024483845e) (w 0x8bc47082d10906 0x141c1b18a8c8907 0x12741928199148e 0x199c018884d0902)) (q (w 0x97444186890aca 0x8cc36586d3053a 0x82c0b68189108a 0x20dc102820911f6) (w 0x162c00a88e103d6 0xb3a119c22f0906 0x21433380ad0496 0x8ce24182330106))) (q (q (w 0xed611788e10769 0x26a4192844f1025 0x824547891d02da 0x2c40548767076a) (w 0x8cc3e188e10016 0xb3c11b858b002a 0xed6241858d1046 0x23841da890f10d1)) (q (w 0xb3c11b82330f86 0x2ffa1dac22f0906 0x14227c0851942 0x169a1dac58d076a) (w 0xc1c3e14483845e 0x2b44e481fd0466 0x1284409802d000a 0x7f417c8a8f076a)))) (q (q (q (w 0xed405689c90466 0x2ffc2e482088467 0x8ce1da80ad0466 0xb6424e8a450a05) (w 0x3d4344825d0a16 0x1b2c42d8823109a 0x1634181851f0da6 0x23840f588370b0e)) (q (w 0x82c2c58015032e 0x20437e87670272 0x8a442988451282 0x6b458a822f0406) (w 0x4d439042f98406 0x213409188528607 0x6a42c3885b12a2 0x20437e82f903fa))) (q (q (w 0x48e470815f1282 0x924518828b10a5 0x1594167894f032a 0x216c00381231072) (w 0x1a5405684b70b0e 0x8bc470884d0d72 0x1b2c105854c83fb 0x1bf409881390e8a)) (q (w 0x208c41c805f0102 0x23842d385e90b1a 0xd3a098c22f05a2 0x24745c08bb70372) (w 0x7f40988891151e 0x2c0038123096e 0x35411941fd8b1a 0xd0c16f88130a4a))))))))) (q (q (q (q (q (q (q (q (w 0x48c448891d176e 0x1454119428b8b1a 0xa2c04086fd0272 0x2c16181e30f86) (w 0x8ca0f1c1fd108a 0x26a440980d50ef6 0xb3c3e18aad0162 0x7f442281e30aca)) (q (w 0x78e056800b000e 0x7f612582490579 0x9a45db81311121 0x48c0f181fd059e) (w 0x199a056c767015a 0xeac4294123889e 0x27cc10588e1125e 0x216c42680ad0246))) (q (q (w 0x208a056c58d0b0e 0x48e117884d0c92 0x14043c585931491 0xda447086d30d12) (w 0xcc41c64131845e 0x8bc1b4852115fa 0x78c01a812283c7 0x140428881310796)) (q (w 0xda436985210d12 0x127442d882311c2 0x5442685870b1a 0x7ac3f688450b16) (w 0x7f611780ad1002 0x2004470805f0245 0x14543e141238b1a 0x1d9c622881314a2)))) (q (q (q (w 0x21433380ad03fe 0x1d9a119c1230106 0x1d9c48b86fd0606 0x48c0408233045e) (w 0x2a52091c05f11c2 0xb7c05a81110712 0x4b409d816501f6 0xa2e57c88f68467)) (q (w 0x1dc26542bd957e 0x4e437a42f9845e 0xc1e117889c8607 0x1d8c42485d510a9) (w 0x27a21a7c22f11c2 0x21e436e4389845e 0x50409c8702876b 0xf1445e4141876a))) (q (q (w 0x113e5d98848876b 0x8bc1e285471491 0x119c28986ce8943 0x3cc07444cb845e) (w 0x1f5c4e587d281d3 0xd961b283928a27 0x313a28ac68b0e39 0x1582239c37508e6)) (q (w 0x8bc18445198a6a 0x94629a82508613 0x15ba1f1c53507c5 0x8bc2b8451f845e) (w 0x1586117856a8a4b 0xf722b4c22f0ad9 0x14d41f043dd8a6a 0x14ae117852a87c3))))) (q (q (q (q (w 0x1662294c22f0a51 0x8bc2cd456b845e 0x93e12780148adb 0x14b2182c22f0609) (w 0x8bc48b452d845e 0x15c6117862a8adf 0x158a2c1c5350d09 0x14d44c045638a6a)) (q (w 0x162e11789b28b13 0x522c7c5350f3d 0x8bc35c4599941e 0x167611786d08b37) (w 0x1b4a2d3c22f1359 0x8bc44f45a9845e 0xc7629a831c8b7f 0x2c4a2e4c53511f9))) (q (q (w 0x8bc36a45d58a6a 0x178e29a8a668bbf 0x24f230dc5351125 0x14d456b462b8a6a) (w 0x18fe11786488c5f 0x276a240c22f0901 0x8bc52446498a6a 0x199e29a8b248ca7)) (q (w 0x2bfa335c53517b1 0x8bc22b46718a6a 0x13de11784f688af 0x2d72339c22f0d95) (w 0x8bc59f46858a6a 0x1a361178a568d17 0x2362347c22f0d89 0x8bc491469d845e)))) (q (q (q (w 0x1afe1178bf88d73 0x2bd2362c22f11a5 0x8bc60d46cb845e 0x1b3629a86cc8d9f) (w 0x1232368c535153d 0x14d4605448d8a6a 0xe9e11783a68da7 0x2e7a201c22f0805)) (q (w 0x14d456046d58a6a 0x1b8e29a874c8db7 0x322a2e8c5350ba1 0x28e400a46fb8a6a) (w 0x1c3e29a88668e0b 0x52208c5350821 0x8bc17b4495892a 0x1c7e117897485ef))) (q (q (w 0x2512236c53508d9 0x8bc3d347218a6a 0x1cae29a8c548e4f 0x26921e0c5350781) (w 0x8bc65e4731845e 0x1d0e29a8c9e8e73 0xba23a6c22f13d9 0x14d432342e9845e)) (q (w 0xafe11782be8c8f 0x2f5a05ec5350179 0x8bc4d747658a6a 0x24e11780928f0b) (w 0x1aea353c22f0d4d 0x8bc45346bb845e 0xc36117830c8f0f 0x14823c5c22f1595)))))) (q (q (q (q (q (w 0x8bc2044521845e 0x17b629a85ec8813 0x112a266c22f0999 0x14d408b444b8a6a) (w 0x1e3629a8b1c822f 0x2c3a126c24d0029 0x8bc1724793845e 0x1e7e1178b4885cb)) (q (w 0xa423d3c53514bd 0x8bc29e42918a6a 0x7a629a81e88a7b 0x2d7a278c53509e1) (w 0x8bc24347a98a6a 0x1eae1178afa890f 0x10023e0c22f1369 0x8bc2ae4401845e))) (q (q (w 0x1f6611789f68abb 0x2aba0b8c22f02e1 0x8bc43f47eb845e 0x676117819c8fdb) (w 0xaba3ffc22f1115 0x8bc3f242af845e 0x1e7629a879c8fcb 0x201a408c22f11bd)) (q (w 0x14d40e448078a6a 0x20861178aec8393 0x5219cc3390029 0x8bc5dd44df89be) (w 0x20d61178b649067 0x8c2421c53512f9 0x14d419f4231845e 0x18e0318014867f)))) (q (q (q (w 0x52033c22f00cd 0x8bc1c6401586be 0x74629a81d0845f 0x1b021afcb6907c5) (w 0x2734183438d8b36 0x15a21f1c8e108d2 0x151c2b445359722 0x2146152855c9097)) (q (w 0x215e2d4849d1249 0x216647087f90ff6 0x1a2420486030a05 0x26ea301c8e10b52) (w 0x2d408c46478c8e 0x2e605c811890cf 0x1f4a43cc8e10d25 0x2e2a43fc7d50902))) (q (q (w 0x6b4073488989a6 0x6b60b0860481cf 0x1964302c8e1060d 0x133c19280e51117) (w 0x1f2c521842d15ce 0x13d2072c47f0b0e 0x39e2c3836101ce 0x2e24449c8e10ca5)) (q (w 0x290c2c38545078a 0x1f4c61e87ae913b 0x167435b889f8faa 0x1e640b085511606) (w 0x13441b080e709ea 0x11fc072889d0af6 0x39652185870f96 0xf143d78af70ea1))))) (q (q (q (q (w 0x10b423f83070cb2 0x39e52185870f96 0x161438c80c716a5 0x290c05f829b046e) (w 0x1c6c3c38b5286c3 0x16141b0849d0bbe 0xa6c11b853f029a 0x290c1e28417017e)) (q (w 0x39c14d82370f52 0x18b43698417017e 0x120c2e586590d4a 0x10b42c283070b3a) (w 0x11fc2c387cb078a 0x39450084c9053a 0x3964708a4315ce 0x392073c6a907d5))) (q (q (w 0x29c44cb40e58882 0x2cc43e188e1085a 0x14820a6c7af0882 0x299456443618366) (w 0x238421683070cb2 0x534206814d004a 0x1b4e32a859c829b 0x4943d7478794ca)) (q (w 0x16923d4c14d0f33 0x4dc38545a5863a 0x1ea408a470b8e9e 0x2b8424c47a98f72) (w 0xa744bb852c913b 0x166c48688ed0d2a 0x3144123840c914f 0x1d3c38587a90dca)))) (q (q (q (w 0x192c2e587b1029a 0x229a3d4c8e1060e 0x534470821f0e16 0xeac3df83ad0dca) (w 0x1e663cc87a98f52 0x182609681670c11 0xbb209ec13d0e89 0x5942b1851b06ba)) (q (w 0xd760b3886285db 0x77c29984d1074d 0xbb409e835d0b3e 0x594304842d0ac6) (w 0x24e452182f10a36 0x4b44728552827b 0x191a09ec167027a 0x89423a42ed8b92))) (q (q (w 0x139a1aec15f115e 0xf1429e447586ae 0x82c48087da89cf 0xeec61b82848ac7) (w 0x158c48a870d0192 0x120c2ce861d0caa 0xbc409e8585004a 0x29c45218ae70b0e)) (q (w 0x29844b2459f84ee 0x187414287cd11da 0xbc42d488b50906 0xe54530890c8c13) (w 0x22d40b684cf064a 0x125c50648a78b52 0x182405f87cd045e 0x1826178827714e2))))))) (q (q (q (q (q (q (w 0x1824457c3ab0f91 0x167c2c3813d0b0a 0x922cfc5870faa 0x134445384570832) (w 0x1f242b189150a66 0x2b9c178851b02ce 0x4f452182770b3e 0xeac2c3870d0fb6)) (q (w 0x1a041fe83ea8833 0xa8c2f785c50d52 0x25b42cb43fd853e 0xec4191855b08ee) (w 0x1ffc2ae89ef05a2 0x167435b86a507fa 0x1f3c3b787d31712 0x2b9c20c856706ba))) (q (q (w 0x164429185871486 0x146c0e5816704ee 0x2de209ec2f1027a 0x6f44a742f1841e) (w 0xa9438c415f82be 0xa0c0bd82808647 0x4be097872e82f7 0xf721aecb7d1769)) (q (w 0x2fc3a6441987e6 0x11de2aa82b888af 0xc1a28dc2a70609 0xc7c28c45559172) (w 0x156e1b488228a33 0x122e2e7848b1709 0x25321bec46906f9 0x1e1c40c438d871a)))) (q (q (q (w 0x165e28588568ac7 0x5a410883b90d85 0x84c418816702c6 0x171609287d08b3f) (w 0x31c3e885630249 0x1a8438b842d0ca2 0x58c58488e111e6 0x12822b1c16902ce)) (q (w 0x161c4168797093a 0x4940b3816302d2 0x158c41c881911c2 0x5a40b386510c76) (w 0x14922e7c7d102c6 0xc942c7842d120e 0x134c416849d1396 0x173c2b188390642))) (q (q (w 0x4942ce86b710e6 0x58c0b3863b0fa2 0x2c22292c8e102d2 0x5a40b3816310ee) (w 0x173c48383088b9f 0x18b429288311206 0x23842b188390906 0x1bcc09c87e48907)) (q (w 0x23843f1877f094a 0x7dc5f78c84894b 0xc84252805500ee 0x12c445886930b3e) (w 0x231445a88e1095e 0x58c58484830b52 0x156470816702d2 0x1a8461a86c70509))))) (q (q (q (q (w 0x23840b3816902c6 0x246461a43218f72 0x59c0b18169053a 0x129630e82528907) (w 0x1ee448185cf1201 0x2022292c45b1072 0x120c25288710642 0x20a2190c0550f72)) (q (w 0x171433883ff0992 0x58c24184b1095e 0xc840b6816702d2 0x20e4470859d10e6) (w 0x154292883108b6 0x1f442c6875d0c86 0x58e0b6887080ab 0x7220b3c29d0aa1))) (q (q (w 0x329c2ee416981ba 0x2d9a0e4c05f017e 0x105a190c6210012 0x238465183210da6) (w 0x1d5c05583bd017e 0xffe02a88c68643 0x23dc14e826d16b1 0xeac1d6814115f2)) (q (w 0x107c48983ff07ee 0x15ba136c0ab0642 0x17c03e8707026e 0x2ac05f88e1073a) (w 0x15ba190c41f1226 0x9b405f845b91c2 0x44c09d448380be 0x11401f8483025a)))) (q (q (q (w 0xfd41fc826d0642 0x82c2b8403f87fe 0x44e60a8203053a 0x29ac0a880870282) (w 0x2ac05f805f007e 0x9b4190841f1226 0x2384034856e807f 0xfe01f839c8643)) (q (w 0x24a40f782ab0611 0x8c429080730c46 0x12742b7859b055e 0x1bbc37386f7024a) (w 0x1b6400886f506ea 0xd8c47086f10dd2 0xdac26f42af8642 0x22820f4c4b703d2))) (q (q (w 0xacc2ae43218422 0xb3c16881170dfa 0xa3436c86e7024a 0x7a40b6828f0642) (w 0x12441ba804f009a 0xfc0a088e1055e 0x2ac136841f1226 0xfe446341e9817e)) (q (w 0x114c62f84630232 0x2c9c02a83bd08b2 0xabe16882cf0f9a 0x10c15781410fd5) (w 0x8141058209051e 0x2acc1ba804f009a 0x1a4c055841f1226 0xfc1b188e103d2)))))) (q (q (q (q (q (w 0x44c043404384da 0x17c0248a6b02a2 0x2ac05f81410086 0xfc20f891304da) (w 0xeb432f403f875a 0x15bc2ce8655082e 0xd043e582970d26 0x2fc47080e10012)) (q (w 0xfc13680ab077a 0x10e1d68140807f 0x108c5e5403f807e 0x38c01fc0ab007e) (w 0x13e02a866e8093 0xfc055851d123a 0x2042024c0490846 0x122043c763157e))) (q (q (w 0xfe055803f0dc2 0x1264fd81ed0429 0x255a055c055034d 0x1544b440e180aa) (w 0x54602a888c8227 0x27120d3c0551329 0x1544b641e980aa 0x3e02a800e842b)) (q (w 0x10f2006c0550019 0x15451d426d80aa 0xc8602a8862855f 0x223a1b5c05514e9) (w 0x1543a543f580aa 0x107e02a8b3a87f3 0x2c121d0c0550741 0x1545e9443d80aa)))) (q (q (q (w 0x124602a8b9c8907 0x11a252c05517d5 0x154570404780aa 0x12c602a8c0e895f) (w 0x1c1226fc0550ab1 0x1541b8451d80aa 0x149602a895e86e3 0x29fa23ec05508f9)) (q (w 0x1545da455980aa 0x167e02a8a368ac7 0x30ea2a6c0550a99 0x1541d445c580aa) (w 0x173e02a8b348753 0x2f522f2c0550bc9 0x154562460980aa 0xe1e02a83868c87))) (q (q (w 0x602277c05509dd 0x154518418180aa 0x197e02a879c8ca3 0x127a26ec05509b9) (w 0x1545d4449f80aa 0x16602a80588cdf 0x154a31bc0550c6d 0x15400a455380aa)) (q (w 0xcfe02a833e802b 0x2f12031c05500c5 0x154239467180aa 0x169602a85a488e7) (w 0x227208ac0550229 0x1541ae46a180aa 0x27450383d080ab 0xcb435d855507ce))))) (q (q (q (q (w 0x15bc2df803300ea 0x19cc1f8825e86bb 0x97e465838d0aba 0x4ea1b2c3650729) (w 0x129434b43d180b6 0x31621f3c165056a 0x9b41f8c9e7007e 0x19ce09c88ec894b)) (q (w 0x16a2354c44107e1 0x1f1a361c8b505e6 0xc841f846c7824a 0xc2452081288da7) (w 0x24ca370c62d0bd2 0x239c33a84530b26 0xc4c18785a70ca6 0x16343f088e10622))) (q (q (w 0x1b1c3e385870fde 0x31e0638570861f 0x6161f3818509bd 0x49a188c41d07bd) (w 0x1fc2189c07101ea 0x19ca1efc71110be 0x21b418443e7843e 0x77c11a4453824e)) (q (w 0x18845598a2a8b27 0x2d6a329c05f0eea 0xbce179859b0c46 0x15be3df89e50add) (w 0xa0455d82590b79 0x15bc0f8806f050a 0x240430b820d041e 0x1e24417859d05e6)))) (q (q (q (w 0xc3c56888530f7e 0x96413184e68adf 0x60428a885284c7 0x11441b082ce8a2b) (w 0x3ac29d8539046e 0x1e1a1b0c5a7125a 0x10b4220880f01aa 0x114418e88a488a3)) (q (w 0x1efc2c8854710a6 0xd442b044518a8a 0x8ba26cc4d9097a 0x17a4129422f91c2) (w 0x19ce5d685508b4f 0x3212363c1130849 0x7ac4ad46c38d86 0x166e470859a8dd3))) (q (q (w 0x162a270c68109c1 0x2b44368458b91c2 0x238442846f391c2 0x1c1e24e88488e0b) (w 0x2384183864b06c9 0x1c5e2c3885486cb 0x1c123a5c1250fad 0x294a3aec13705a2)) (q (w 0x1dd6470851b10da 0x1be23bfc73b0ec5 0xc1c3f286590a2a 0x207c4178789078a) (w 0x19e43eb80230d26 0xc3c47087630e96 0xb0422085a4860f 0xafc37c4515952a)))))))) (q (q (q (q (q (q (q (w 0xa7438e85150286 0x256c6418187067e 0xc1c407883d14a2 0x1f5c12580230d26) (w 0x1d2c00580070b22 0x323442a42bf91c2 0xafe3b1873b057e 0xe7c183c3890ff9)) (q (w 0xcfe47081350226 0x11bc19f86a1060d 0x1be409a82bf0f7e 0xcfe47087630e3a) (w 0x1efc23784af060d 0x1c7437c8135057e 0x792183c8e10ec6 0xe7c1ff80eb016e))) (q (q (w 0x196c3fe85e91452 0x10b43cd8a6500d6 0xcfc40783070932 0x207c00586f9026a) (w 0x11bc38e874b0cf2 0x238415f87bf0ec6 0x11bc2168786816f 0x1d2c15f87bf0ec6)) (q (w 0x4544708679103e 0x2ac4074135816e 0xd8205bc0b7026a 0x114424e85bf0eba) (w 0xe243fe83f11082 0x19e440f87d71092 0x4d647087630f7e 0x4d421684410de5)))) (q (q (q (w 0x50c37c858710aa 0x2dc096871d0fae 0x1d2c15f87bf08de 0x175c04941358ec6) (w 0x196c030862d0bd2 0xc3c4708a650f36 0x119c1b387a08127 0x24742da83250ef2)) (q (w 0x1ff4424805f00ca 0x28a40148a5301ea 0x20bc3c480910016 0xc3c3b18679103e) (w 0x10cc21885a711c2 0x50c37c82a50126 0x1efc23780b7025a 0x207c3b1874b057e))) (q (q (w 0x1c743c4882f0cf2 0x1f5c38b8135101e 0xa460c85be8053 0x2a6c47086790ec6) (w 0x24e3b1846f0052 0x2b9c05d8b1f18a5 0x8c64186930ea6 0x1f5c4708a9b0cf2)) (q (w 0x2de01480930f7e 0x203c1e28c870bc1 0x207c42a8469016e 0x19e43b18c190e82) (w 0x323447080291536 0x2de47085be8053 0xa43a540bb88de 0x4d647081f68053))))) (q (q (q (q (w 0x7e20f2c8e103e9 0x238418441f591c2 0x7e64708a1883ef 0x49a094c8e10251) (w 0x2384095412791c2 0xa0e47082828257 0xc12142c8e10509 0x238414042bf91c2)) (q (w 0xa1e47082868503 0x24a2182c8e110dd 0x23844c94307861e 0xcfe470899e8613) (w 0x1ca21b0c8e1132d 0x238445b436791c2 0x1146470859c8863 0x16ea233c8e10b51))) (q (q (w 0xc3c00144af861e 0x145618785c08007 0x1de22cec30f0b85 0xc3c2da45a5861e) (w 0x16d618785b88b53 0x177a2dcc8e10c49 0xc3c53e45bb91c2 0x17064708a768b7f)) (q (w 0x5ba2e1c30f15f9 0xc3c3c7416f861e 0x177e470863e8baf 0x12022f0c8e113a5) (w 0xc3c1f6448191c2 0x2384187887a87db 0x18fe47087088c4b 0x13da32dc8e1125d)))) (q (q (q (w 0xc3c58c44f791c2 0x1a861878aba8d27 0x1a3a346c8e10d19 0x2384530468f91c2) (w 0x90618782408de7 0xe22384c30f17f5 0xc3c07b438991c2 0x1b3647086cc81ef)) (q (w 0x1b4230cc8e10c31 0x23841d346d191c2 0x1c5e4708894874f 0x1a0a38ec30f0e61) (w 0x2384259468391c2 0x1ca647087388967 0x16ca398c8e118a1 0x238456145b391c2))) (q (q (w 0x1cee47087848e73 0x1a9a0cfc8e1033d 0x238410d46a791c2 0x1aee47086ba8437) (w 0x1e2a186c8e10619 0x2384290474b91c2 0x102647084088a43 0x1e2309c8e10c25)) (q (w 0x23843314079861e 0xb9647082e48cc7 0x15a29ec8e10a79 0x2384243405791c2) (w 0x1d4e47087aa890f 0x10023aec8e10f81 0x23842ae440191c2 0x5c647081708abb)))))) (q (q (q (q (q (w 0x6723bcc8e1187d 0xc3c3f2419d91c2 0x2384408478591c2 0xb9e47082e68f17) (w 0x20ca07cc8e101f1 0xc3c443478f861e 0x8c647082308f37 0x19a265c8e10995)) (q (w 0xbe2033c30f11c2 0x238407742f991c2 0x23840f140ef861e 0x238425041e3861e) (w 0x91e47082468943 0x8ea074c8e101d1 0x2384043423b91c2 0x1e76470890c810f))) (q (q (w 0x165a28dc8e10a35 0x23840e4459791c2 0x155647085548393 0xc9a3c3c8e10f0d) (w 0x23841c6432791c2 0x1e864708856871b 0x5ea3d5c8e110fd 0x23843f3417b91c2)) (q (w 0xc3c470835c8f73 0x97e470825e861f 0xc4a1aec8e10dc1 0x23841f3431391c2) (w 0x114e470845287cf 0x15ba329c8e10ca5 0x2384273456f91c2 0x98e470826289cf)))) (q (q (q (w 0x27ec129861d0509 0x188a370c7bf10f2 0x19c42a947c18b36 0x197632e8a908ce3) (w 0x8ca1c3c3ab070d 0xa740fb42338016 0xfc43d389a88f8f 0x1f8610587ea8fa3)) (q (w 0x2a143eb47e3974a 0x1f8c43c83ab0fcb 0x21e23f1c947169a 0x251c1d580830fca) (w 0x8d45ba47e5969a 0x62c4bd89d1037e 0x1d0c11a47e791f6 0x2ebc15a84208e87))) (q (q (w 0x2dd40b687aa8843 0x1d0e19281bf0e86 0x1444a086d713e5 0xdd454687e70e86) (w 0xeac20081d715ce 0x1f8c3f28b4d128e 0x142db4401875a 0x62c02786d786ea)) (q (w 0x2194239803f0df6 0x10040eb83750106 0xc6419d86c6809f 0xfc371431988e6) (w 0x1b1e0eb80050632 0x1b1c36b8ca30c5d 0x131a317c1d70016 0xcf619e8a3316c2))))) (q (q (q (q (w 0x1b1e02f807d0e71 0x252c0a086a70fb5 0x10542bc811510f2 0x1b1c1ce8325098a) (w 0x160c37d83f302da 0x11cc1de803f07c2 0x94c32c85cd067a 0x2b9c20886790c0a)) (q (w 0x75c1ba800b0f96 0x1004027862f10f2 0xfcc1ff433d8756 0x18bc19e83f10632) (w 0x16142c68401009e 0x140258a8e809f 0x13c041837512ba 0xffc1e984608097))) (q (q (w 0xdd404188650a4a 0x2d343f5404b8096 0x41c0808319928e 0xcf65d2820b0b0a) (w 0x21942928c6907fd 0xf860418375067a 0xfc60df81e100a1 0xfc402889410119)) (q (w 0xc8461c40518106 0x9ac0888318811b 0x157c04681dd0afa 0x15411a83a9011e) (w 0x7ec264897b09da 0x82c1f880510082 0x16342c280050b6e 0xdd40eb8ae70096)))) (q (q (q (w 0x1061d58083067a 0x15e415e80d50aa9 0x4b41de85830f5e 0xffc1f08461011a) (w 0x2dd45c683ad0a4a 0x16340eb83ab0082 0xc940258025067a 0x2c0418a8d10ca)) (q (w 0x1552020c04f06ea 0x941ce8325081a 0x11ac23083bd07a6 0x1c92025c375009e) (w 0xffa028c7691146 0x1f40a0404b8096 0x1244cc40558096 0x12603e86c705fa))) (q (q (w 0x94c2e682e90742 0xf4c2c68ae7157a 0x10443c804f000a 0x1f60eb804b00be) (w 0x109c05f81290ea1 0xba410580490b62 0x181412985cb0b9a 0x1f42c684610da6)) (q (w 0x10443c804f06ea 0x12602a804b00be 0x1d442e58a530f5d 0x163402a805f0c0a) (w 0x12c0278049004a 0x12e06a845a8093 0x103405b405580be 0x23606a87ae80fb))))))) (q (q (q (q (q (w 0x13c02481070f5d 0x135463d8480811f 0x1dbc44f81730b3a 0x31438d87d70fa6) (w 0x5c046808f0196 0x2dc2e586b7024e 0xe2c0eb860508a2 0x10443c80eb0062)) (q (w 0x13c02481070756 0x41c0808751025e 0x8f414340418092 0x4041d6813a811b) (w 0x41c3a8408f8092 0x35405b41018092 0x23c08380eb0f5e 0x1044ae80250202))) (q (q (w 0x13c024804506ea 0x19cc268896e8083 0x2fc09440498b02 0x2412047c05f009f) (w 0x170a080c61915b2 0xda45de850103a6 0x4be49b88788223 0x776108806d03c9)) (q (w 0xba65c5888308cd 0x162c30285371615 0x32615480c902e2 0xa9c28f85370505) (w 0xaa6249870c82e3 0x23dc16c82b10b79 0x166c31185c10fd6 0xc6609b870c85fb)))) (q (q (q (w 0xaa63e482a90ea1 0x1da439185a70925 0x1a8c22a43219006 0xcf63e687c90fa6) (w 0x115419689dd0e11 0xf8618c875086eb 0x16f21b5c0dd06d5 0x106405943f38b52)) (q (w 0x105628584088803 0x1812033c0670f41 0x2762230c32d1726 0x2542235c38504da) (w 0x2ac21e0c4e50782 0x1d43cd426184c2 0x18142e5831308b6 0xaac12c82be88e7))) (q (q (w 0x2d0c43c42ab847e 0x1d419883968927 0x3662da80d8872f 0x94a0c7c18f156d) (w 0x187414344d58e3a 0x16d431e44ed84a6 0x1d1c07c87408a4b 0x14de0b6828681f3)) (q (w 0x160e4a380ab0281 0x17122d3c8210ec5 0x6ae10382090356 0x1da22d8c8ef1909) (w 0x24c32645c592d6 0x188409c80108127 0x80610088788023 0x255419d803f0849))))) (q (w 0x2060408878807f 0xae219dc22b10f1 0x84c26a462f8a62 0x141a383a28c7b) (w 0x16942f98336868f 0x66f 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1805962143481282566),(4,136903090692231),(6,98967590600843),(7,98967590600851),(8,657604719695413281),(10,1085493968530759794),(17,1080966727188471920),(18,14362787926),(20,16107331696),(31,118761685901513),(32,14698537099),(33,1695777),(35,71333560143779537324466315),(36,59488003666212613389503346504907972711),(37,391843406298734606),(39,1288112508703596558),(40,96723363430807151021654046),(41,1121499123834839191),(42,644062579161038879),(43,96723363809133163582980128),(44,9335133468572433752209),(45,842269347316768798),(49,8892371076209278574706),(51,20605366676720917908702815054700265506),(60,193132550029904561722414415878),(62,963870377963151386),(64,113809185431598),(67,9150666024529219026974),(69,103367622207080622914215958),(70,11437499269896189689875),(71,1288112516152688671),(73,1080939785864740919),(85,14429692049),(86,9150517408498885935224),(91,17594266632214),(92,66498779238556251163148428),(93,30238717501466),(94,36225803845735123880726898429438091379),(99,26296202828144816400048142),(100,4464630028179209642009),(108,212942008510136900825406062598),(112,968387733030002838),(113,14362787991),(114,1139547611030298790),(115,990463861641951598581708652594),(116,856757880895007686586643243027),(119,389297983337212001704737635417069237452806),(123,10276976397484404739489798),(124,9298276037809067155484),(126,86322065752154),(128,886430053425704782943010357286),(134,64986515114354246910296094),(135,3506223),(136,7342497225312352008637223834566662),(137,14564384972),(138,14496800913),(139,9187460449436949430387),(141,1761304),(145,1116995523670302840),(146,1532018),(147,1288047087694594062),(148,1288047087694561294),(149,1288046537603203086),(151,837760799686606894),(152,37783175096033157212422223),(154,1360113478899384334),(157,10470162465),(158,139104395567159),(159,76171477306276163790143656),(160,1179681),(166,119309226369078),(167,91819019944070),(168,9150666051479267770566),(169,98416089710726),(170,124804368777350),(171,14905419600110310195234),(172,74962256293718157952106630),(173,95117554827398),(174,99515601338502),(175,8486344547104082747565),(177,11437733474670207229983),(179,6863013053118949515321),(180,7932937721842857205875),(181,194621209362531),(183,255045873156951779398740230154),(184,931024605758256128664122351638),(188,10846928735012546469894),(189,767611684168065468537604784168),(190,10847144912192706764806),(192,16711393425),(194,9187320822454533054599),(199,1040455773166428295),(200,8523413684433464967302),(201,1035923583082487942),(202,1035927981128999046),(204,1612345298024603689),(205,7302553858654636807934968194465862),(206,7870515857365382719099762496520224),(207,563016481593196636),(210,76171514199764864320585902),(211,1974484),(213,833264898855452814),(214,9335174029561080242357),(216,9150666051479267647654),(220,968375087236817043),(221,1342130966025822218),(224,6937153602761000305435512970862614),(226,8486466158037782855851),(227,9150422831807266676902),(228,157240565883023),(232,75264487703579775684706419),(235,1794162),(236,307042076660982369729160429596),(238,1360130521329647633),(241,2170472872860861767488477308534794),(242,1360113478899417102),(243,1135039612819316912),(244,9187577558973267239112),(249,1360149213027319846),(250,1360112928808026126),(251,175925618933792),(252,175925887369248),(254,9150620991290315456632),(256,792727004046802990),(266,16711885004),(267,68722698215453),(269,1441218403963764753),(272,2271877479334687806636249575604240),(279,58829979639878),(280,409868250168680467),(281,842272645986779169),(285,4612231017211802509372),(287,1378131176279400466),(288,4206091864025759563782),(290,972895731307700371),(291,827030392408698226813874462737),(294,1121528813869965426),(295,100617327632498),(296,819754100241612915),(297,432),(303,2535598340524442599377111775199264),(304,1040432131384664214),(305,517963990765641781),(310,136903762043084),(317,168229104672791),(320,1396146674501828646),(321,1396146674501828630),(322,1396146674501730326),(323,1396146124410372118),(325,1080943079164477470),(328,1035891693687554078),(331,932347389729431687),(332,8597025012095827361942),(340,1288142755608584239),(341,96725355219765863794286610),(343,132505916858528),(348,1121523865061081256),(349,16644513974),(350,9150666024535728586782),(351,175925887434784),(366,307039355139001662269479469084),(369,79172421369905),(370,76171181541277770264526862),(371,10551749296938616569873),(372,517972787999858726),(373,8486434621845811880075),(374,69521278381153046150889587),(376,3991996744684384869592982791661288652735299618),(377,9150666024530091565088),(378,5276039047449000796182),(379,463901001343385614),(380,355810211233259546),(381,8892172917275381571719),(382,117270416733627991049125920),(385,1035907085977788447),(386,68722698223645),(387,264949393471234821048244518918),(388,10551929440923711389721),(389,8080516174183870578843),(390,37783175096029308653264927),(391,2312449737668424247267662166745110),(392,65894464010804413272228039),(393,10551947481160811274251),(395,59485062437019639940397353020015870024),(396,12482519071),(398,138555176853619),(400,1135020364117237807),(401,126450682765367),(403,10551893420373029634070),(404,981898531509198990),(407,8523238035801190350995),(410,12027664488512367419398),(411,252569994259112268749202841606),(412,1121528813870407794),(413,132503030603822),(414,846820508149572248928349216855),(415,1441220603993653277),(416,963884132261617799),(419,8523377660581765038215),(420,1040455773166362759),(423,76171182054724966793535567),(428,8560329705974532849870),(429,127008761258150),(430,130872677081337733121826838),(431,72543592907666668718784627),(432,563016481593032760),(434,247615514129584102420701659150),(435,4612231017761558331496),(437,968387731620216967),(438,139102717739165),(440,1121516718302814411),(442,465525387689586840804066620640471646650383),(443,131953543487632),(446,104576695600647841765367834),(448,113813212414094),(449,7600878292668978028559),(450,1121528813870227632),(451,139104932905167),(452,355801964828868625),(454,563012083009683516),(456,183623744045126),(457,183623744045070),(458,183623744012302),(459,12322888955435275247623),(460,927808049665204302),(464,16174973135),(467,66527433523256),(468,14228775057),(474,37783212025546253090938909),(477,103372308143959300899389462),(479,2332724718724998253256490438705158),(480,76171514199764861501964403),(481,16980312097),(483,1085495069049110742),(486,12470404365078758055954),(487,12470512451469814947858),(488,842269348054966302),(490,1040432131049119883),(492,9150666051479267565703),(494,981902380739747955),(495,10552501493737053216794),(496,1523745),(497,4612167953620597448730),(498,896306371617738378730550288463),(499,62126165319697),(501,921139219441970303187357696050),(502,15089589791726120427526),(504,61057284826165919385501835),(505,247603725516224686323537100806),(506,1040449725315334286),(508,98968060395688),(509,9187559539076595622088),(510,33801217365467661710479232388333880489371964375074),(511,1736911),(512,4422102624257213091369524367876211),(513,7600896253739697168406),(516,486447589735653418),(518,14362787863),(520,8523413677836462268531),(522,4612194984015260409898),(523,1540279456911474710),(524,981904030141407347),(525,1540278906820018198),(527,1736849),(528,9187523502031762809013),(536,37783396492986987569217565),(541,138553096355955),(542,810744701695393960),(543,118201191227415),(549,9298280537012527595635),(551,1117024664419123305),(552,420),(553,2066251526631850197006),(554,103367400792108542871592982),(555,130872971697813208642543630),(556,1558295504352788506),(557,17594266599438),(560,463918595677175822),(563,424),(565,9187577559523090161840),(566,623997044287575774020696080499),(567,3691241495),(569,15121570896125348696441392511888572434),(570,132506655146185),(571,76473745654669071705899190),(573,103372345032980684209872918),(574,121510599254173),(575,2072666),(576,517972787932479526),(577,842273747646120104),(578,1135026966354985116),(579,1035947775424585742),(580,12765628834750780792858),(581,623997044324473768516387455091),(582,916151800548483175985420566578),(583,118203473354823),(584,74962293209700666021634215),(585,1040432681274703918),(586,995415378846400626),(591,9187564043223227007144),(592,4612231017210795745367),(593,10551929453568162258970),(594,1121523315238363340),(599,1787947744971800582),(600,8043591158639566749851),(601,86446239720617418101612566),(602,1139547611097522392),(609,1134992875118633051),(613,563013732679770189),(614,247715023680618510),(618,30224916589484681816432654),(620,113652235457531251960594505),(622,69823804979453883109982376),(623,98967590625448),(624,15053047625036465766440),(625,13282196226605859799080),(627,522480784801194034),(628,277330306866150144393750085666),(629,1135039055814598703),(630,30239925518358),(631,136904768585912),(632,1103501769634365555),(633,1080977165501472815),(634,1080992019110232232),(635,409871001766641678),(636,9150666051479267508390),(649,108207716328594868718551110),(650,1823976541990764550),(651,277331515939561726010775109666),(652,1135043461982560371),(653,1441218405239021600),(654,118211392749682),(655,1693419988130136120),(656,58830449360938),(658,1472695771055865862),(659,13356005721448724906026),(660,1657386792527921200),(661,202317723697200),(662,202317723664432),(666,931007080761365059990690103352),(667,1396207697397170198),(670,63779392602162),(672,12482715703),(673,75264524642109967363121334),(676,98967590600810),(678,6973711529761297465501),(680,6863017558368784269427),(681,136905372696736),(682,47834259308566),(683,1035946675981140174),(684,14832697501),(685,9150566911256583331915),(686,4026990624),(688,1693419988130267224),(689,810744151738220686),(690,6936818046012461760659),(692,1693419988130267192),(693,1711436585663037500),(694,1711436585662906428),(695,74962256072979097403523103),(696,2066251526631850164238),(698,104576326629737570555781146),(703,1121523865061097589),(705,1761313),(708,9298280537014675341427),(709,30790016974870),(711,8043753311868605218931),(713,1080967826297389200),(715,4612203994514123972650),(716,1121528813870293106),(717,413),(718,1841990940500246534),(719,8486497688185728516296),(720,85769020776479),(721,7896138809287613046923),(723,931007081019907739284209598494),(724,1751918947952836614),(725,75264192488111804217884823),(726,1080943079432912926),(727,69521167655619618109808774),(728,1292576528462635039),(729,11806956639300933353504),(730,1769933346462318598),(731,8486466158039661658246),(732,4612208486565724749856),(733,4243215057748501389391),(734,14315123789751604543522),(735,14942272545964605792262),(736,1441220608355901472),(737,1697298636805591089158),(738,138548935098401),(739,199017712181283),(740,119861197480051),(741,3514655),(742,3547439),(743,136902620717201),(744,981902925864427635),(745,544997681010171936),(746,9187519000082476769395),(747,299613227610234533879222730786),(748,136905573982392),(749,856720401243530424248489656346),(750,85222285762590),(751,58829979639822),(752,68727060914280),(753,9187460451637516640371),(754,6863013053119621095596),(755,12765709898993713274909),(756,3547423),(757,14499591230488700059682),(758,104580127104886311972225050),(759,14794739135668052885538),(760,3187043),(762,927840490828922958),(763,3186983),(766,3186987),(768,1819512526527094794),(769,69521277926230652866912298),(770,428),(772,98967590600871),(773,131944684052510),(774,3186995),(777,2914918847612801204241),(778,3383607),(779,3449143),(780,544997684231733304),(781,6863013045421294633075),(782,3547447),(783,1135020366264647741),(784,80273610948638),(786,411077715827796721407849408258558233034758),(787,113254932422687),(789,623997044287575771271648575603),(790,3547457),(791,9187564034977024057512),(792,2028471242300489109506482273075206),(793,3318087),(794,3318099),(795,136905372688544),(796,1121528813870399702),(797,1035926881885814886),(798,34155843964615892427595790),(799,23879015370781403396653070),(801,72844680538322124993282214),(802,11843201539279130247199),(803,569518312498405754068088193139),(804,623997044287575753677314777203),(805,3514703),(808,1085466478256726191),(809,927821796849270799),(810,3449175),(811,118761685925911),(812,3514711),(813,68727060914224),(814,837766299459616903),(815,9298280541963484373107),(816,3514715),(817,309517351944682983435171766286),(818,810742502202245148),(819,9297807598024261525520),(820,80273610948714),(821,9298239943588489093232),(823,74962293209700666021634190),(824,136905372205213),(826,3416427),(827,11437526309087280939039),(828,16107921520),(833,86445058993852977741291542),(834,623997044287575753677247668339),(835,927789357228875799),(836,3481963),(837,202317723312173),(838,517972787932512298),(839,26391433527334),(840,114852565094406983399596124),(841,14942074387581001416719),(843,1121499123901980838),(844,131953877983279),(845,3481969),(846,463901001410535438),(847,12483526689),(848,14351814606019314769930),(849,14362820631),(850,3449203),(852,136904701567183),(854,1040455772629491847),(855,10551947467966604615705),(857,1035883993079472151),(858,103371201177185291808202822),(859,3449191),(860,355810211233259542),(861,463919145969901590),(862,12323352882822884278286),(863,1441182120080048145),(865,43435407302687),(866,252227419736555537),(868,9150620988537844391975),(869,34760565381070958293868591),(870,76171182108771461058199608),(871,113648177709826069249294392),(872,76171477301709337948520504),(874,6863017558368448749683),(877,846820507706404471567714803734),(880,72544035498902454085812246),(884,8486326530504804843567),(889,3288653839),(893,7785363769252576936051),(898,32989040082969),(899,1080927140004552803),(900,222853084610824062403715678223),(901,12214255649),(903,569518312461471699435135221875),(907,66528037625904),(910,1072086298937728802744458010638),(911,1072108970797892674968132771862),(912,9298276019114752237646),(915,56220991170799260305645599),(916,517964540790104090),(917,76171514199764863649734771),(920,10551893412126692392977),(922,1080949679992332315),(925,282284484801071862511349022752),(927,13825064993),(933,409845160357371918),(934,130872972157180921396854798),(937,62266394973562410019053594),(942,1441182670305615901),(946,1135041810433212531),(950,819735405792378934),(952,102264380407942),(954,36573216047057574356574222),(955,1080943082922696719),(956,86446239720617418101612558),(957,16643981345),(958,1134986279256711183),(959,16107044897),(961,1666430276203339874),(962,3689560502618242146321),(963,517963990832963606),(965,62126165450784),(966,916145150349553544317935140914),(967,130869909533786226404089873),(969,1657456611247390750),(971,1135006073687965820),(972,12215099446),(973,16322417255883433553510406),(974,136351656050720),(975,13577938677304702402590),(976,517973337956999210),(977,1044962122311327951),(978,13651153627726985224245),(979,981904029939548275),(980,100066095161398),(981,1035930176594690086),(982,1121528813870399686),(985,563016481593065532),(988,1080966168908783648),(992,321),(995,175934275977248),(1000,69823509831548701609443443),(1004,202317723697169),(1007,1859771),(1008,11878760480),(1012,130875075059018910893596686),(1013,4026925088),(1014,36574286205931623916429337),(1019,1441214007192444960),(1026,7261716725888061932480330596040783),(1027,1666451723256750181),(1035,7505115550092362133623752429551632),(1040,931007081019862640065883078686),(1050,202317723697199),(1057,950359589014364275),(1061,13872514559911175979064),(1068,8486430078658799058986),(1070,8523413676186657964167),(1072,131949516423225),(1075,66497856869814173953056908),(1076,7637758287067730985106),(1077,119857237147681),(1080,11437373169657520111647),(1081,3449209),(1082,10469253151),(1084,1425454),(1086,13873068555998300373082),(1088,9663946783),(1089,3481959),(1090,136351924822103),(1092,108203325485551235583762470),(1093,343),(1096,103915594293390),(1097,63779392733266),(1099,11142297321521979711530),(1100,126451958202425),(1101,1441214006924009504),(1103,108207347195552811497357359),(1105,11806479219253095694365),(1106,9187577558973267247304),(1108,1396182408629731366),(1109,132506722082992),(1110,819740896169000983),(1111,16174760014),(1112,1044962122311065775),(1113,136351925583929),(1114,3481935),(1119,1134987379708313724),(1120,1666456668710273139),(1122,3481903),(1124,109412398870107956041179215),(1128,1139547609419407541),(1130,1441288232414609440),(1131,16926990841650492131688462),(1133,416),(1134,1040432131183337622),(1137,986407080079843475),(1139,3416411),(1144,113643639274792352479641625),(1146,136904768463029),(1147,3758489632),(1151,138548934950973),(1152,66524144861216),(1154,13208413754460270542886),(1157,63228831621150),(1160,932347939015483531),(1166,981898531508961418),(1167,8486484158686758821927),(1168,15435874337),(1171,1085494515534741673),(1173,1135043453391888414),(1174,3416435),(1176,136346555850807),(1178,13651153631026661179442),(1180,16643465271),(1181,100063678767134),(1183,13208332681418425950255),(1184,96218677321870),(1185,851283145185796126),(1187,1277985),(1189,131951059410991),(1192,1135039612819210412),(1196,1657393389933256752),(1200,118211594215559),(1203,13691871387),(1208,15089999657227509891106),(1212,856730677555863171585989828686),(1218,886401642377635721902182555727),(1220,1121523315976626377),(1221,119310837670039),(1223,136905573990569),(1224,6715263390866586460175),(1228,8486322008206566809616),(1229,6973711533059362496566),(1230,136903627784342),(1233,13356005721448725102666),(1236,1040449725517127830),(1237,1085494518957400233),(1240,1135039612752101545),(1244,136904768421977),(1245,8486475169637500305608),(1246,1121523314097250473),(1247,14362001441),(1249,7600900817820719300686),(1251,86441553801710807428620317),(1252,792729753094414482),(1255,842269349062525062),(1258,8560329705974331457736),(1259,842269899086766219),(1262,12618090908207934595091),(1263,9187514494833246453960),(1264,11437373169657520209951),(1265,4462635249165255837419295248351370),(1272,1504253408134668358),(1274,8523413693231168536719),(1276,15089945614031377539106),(1277,8855473083357954695207),(1279,837748700829966351),(1280,131957033476281),(1281,104576695564619044209549341),(1282,14315231909132372639788),(1284,127000640020519),(1285,119852069642270),(1291,1121523315976298665),(1293,1666466560019808338),(1294,13318999609771288756258),(1295,12322780866295170981919),(1296,13208413748962376736809),(1298,282280554353289553171869614098),(1299,1040445325121503367),(1303,12483428385),(1305,1121523315976560841),(1306,1974473),(1310,139103053611194),(1313,2072690),(1314,30225064158939170161885194),(1315,30225396227355194209665034),(1317,64986515114354248252702858),(1318,127008761233513),(1319,842273746773524627),(1320,968376736504135827),(1321,10551929453568162258958),(1322,968374536809668746),(1329,1040449725315375251),(1330,12618090910408166268950),(1332,981884780364947479),(1335,262473513392650549699564290058),(1336,16644489273),(1337,1135007172124975158),(1341,14315123789751940145186),(1344,14905419600110645796898),(1345,819754099772031030),(1346,62126433886240),(1347,16644522041),(1348,1085463728873414798),(1349,1085463729074946190),(1350,932356186829086859),(1351,8486322025257252274310),(1352,837766299459616934),(1353,1040455770481967273),(1355,8597218666330316988586),(1356,1040428282691272873),(1358,9187518998981891260583),(1360,972895730300936330),(1361,9335169526511208620205),(1362,1049465168759963790),(1363,113259563843727),(1364,1135026961186938955),(1365,846820508149126327687409426454),(1366,98416425255046),(1368,1040432681274695830),(1369,788210208669253766),(1372,1040455773166624934),(1374,69823804979453883109982342),(1375,136351656124446),(1380,12214550582),(1384,1117024661197946937),(1385,29922832695026112912244742),(1386,891425031574052344718489354278),(1389,127008760782983),(1391,1121528813870399654),(1393,119852807692343),(1395,1859699),(1397,842269348727054478),(1399,113259361722383),(1401,1504258906229694478),(1403,12617969311018801094687),(1404,131951059410974),(1408,1080962878159519856),(1411,56826413423925238221193362),(1414,8523413693231168536710),(1416,127008760971335),(1418,127558852501670),(1421,968374537145409671),(1425,968382784086392978),(1428,1657393389933256751),(1429,56826413423925238221193367),(1430,1035927977571672118),(1431,851283146326794409),(1433,131949784834078),(1435,1040455770549117063),(1436,792729753027223687),(1438,96768768532615),(1440,9187577558973266985127),(1441,1040432681274704047),(1442,13577348635934797389872),(1443,3825655838),(1445,1080977167783157775),(1446,138550948626493),(1447,2957639),(1449,111834124798475051578310686),(1451,1035927976699158551),(1452,16643465246),(1457,76171477306276164662591656),(1459,136345415245854),(1461,64685279801646617910739091),(1462,1121515066753458342),(1463,111829881547431942942285874),(1465,1010267275345448851108805279782),(1466,96768768655499),(1467,16173621263),(1468,487304290122605574901487157182466651111458),(1469,1015838),(1473,1135044011469701289),(1474,9298280541962477576307),(1475,927841582420713487),(1476,126456320385123),(1477,13208386729564038815782),(1479,15053083657681976754216),(1480,1135039609061081193),(1483,9298194954321929101383),(1484,1040455772629418127),(1485,1085463728873414795),(1488,569518312424582741825109966982),(1491,9298276032309361516649),(1493,9298194903193631940710),(1500,9298122849998177460310),(1504,7600851288121161212048),(1505,157244524937242),(1508,1135033560404377661),(1512,74962256293718160435437736),(1520,9297861641219789971484),(1521,9150404784419448447030),(1534,1121528813870096557),(1535,932341341542989959),(1536,104576695600647841765384221),(1539,842269349196734606),(1544,14462706763836066160646),(1545,136353804664921),(1552,1121528813870317752),(1553,8043744286519219970071),(1555,569514684466392652439331405958),(1556,12027736552154121953286),(1557,119857237680263),(1560,1080977168656080974),(1561,1117005969499996217),(1563,127008760193063),(1566,108203104088588605979025455),(1568,113262180294671),(1569,981883686357368922),(1572,1135039061318017102),(1573,891425033308082321392344514600),(1577,9150666051479267893455),(1582,981886975428763675),(1583,981886983817388059),(1587,1040455771018895529),(1593,842273747645841542),(1594,1035945570160394329),(1595,1134973634403524632),(1598,30225912736189258144243752),(1601,968376736571383955),(1611,1085468127255675049),(1613,12766074691113890070554),(1614,109412029908202684592807978),(1616,8043712753078981705863),(1617,14362534027),(1622,15975272211790069809183),(1627,10588822942266880737311),(1628,6899911046515867697290),(1629,1040455772025577647),(1632,12765664862997775466522),(1633,1116958686003912803)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2546965 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2da1d1c39b0849 0x6c24045a581e6 0xec29040198032 0x35414345f38072) (w 0x19ce2df8a808c9b 0x21e2353c22510f1 0xbec43c41bd837a 0x1b1e4de887885f7)) (q (w 0x7da369ca651045 0xf6443c46d78416 0x1b8e1058a9087b3 0x1d9c42d830d1001) (w 0x105a391c823109a 0x21cc30b865502e2 0x105e2f9812682e3 0x21e20e0c7870381))) (q (q (w 0x14542fd47399516 0x19540b886d28bf7 0x19562088bd082e3 0xf9a0afc22502bd) (w 0x252c38e4225853a 0x4c2369c25310f2 0x1d643b48761078a 0x1ed2098c7571216)) (q (w 0x30423a1c7bd061a 0x155400d83510b6a 0x300439645b58f0e 0x7d23a3c7990f6a) (w 0x1cb23f1c149028e 0x128c2ed47e58f32 0x1f9e0d58ab08bb7 0x21e23f7ccb714a5)))) (q (q (q (w 0x1a6409a4205840a 0x62c13087e68d33 0x49c05f805f04c3 0x1f9e30285cb016e) (w 0xd723f8c2b30235 0xc9427b8a870242 0x94c0c587e71976 0x1ffe05587ca89ef)) (q (w 0x1c341c4808b0dce 0x11bc341480988de 0xda427b87af1012 0x19642e58ae70faa) (w 0x1b9a27bc7db0c0a 0x13dc43c87850772 0x13a227bc76f0f9e 0xd842b482d90872))) (q (q (w 0x1c34543855d11ee 0x151c2cd86b10ede 0x220221cc5c10fb6 0x13de27b84e98772) (w 0x18e0c581c700c5 0x2dc2c580750481 0x18c3d7846f08b6 0x170454388f70416)) (q (w 0x94c3168a430fba 0x1f6c30285cb0626 0x1b9c05586a280c7 0x1dc35c87850ef2) (w 0x172c3e7806310f2 0x236c33a85c70c0a 0x1c52031c4e909ee 0x18c3e641c7826e))))) (q (q (q (q (w 0x13de553861a80c7 0x18e1d580630f91 0x1f6c45983610fb9 0x19412c82408c37) (w 0x116c05b858b00c2 0x93c0a940658aba 0x2fc10588dd16ea 0x62c316835d03ee)) (q (w 0xbe43f3887882a7 0x93e35085bc8483 0x7623f3c0630fad 0xf9c10d87d9055a) (w 0x1620ecc59b0d2a 0x31740ec86e70286 0x1f5c3b787cf18be 0x195202cc59105a2))) (q (q (w 0x11cc43c853b0936 0x90407982770d72 0x195446088dc81e7 0x2fc090863d10f2) (w 0x1f742a385c101e6 0x24b42d9824100b2 0x1f5c12988db0c5a 0x1f3c3b787c90fb6)) (q (w 0x1ffc34140f380c6 0x22e386846f0116 0xf9c2e586590dce 0x1ebc45987d70c0a) (w 0x1f3403180f30fb6 0x2d0c1bb855081e7 0xf9c43c829d0316 0x1dbc3e786e70f0a)))) (q (q (q (w 0x2b9c32a41d98fae 0x21e4543878a8437 0x18c3eb821b08e7 0x126e1d686e68437) (w 0x1a0e3f388b307ce 0xcda079c0f30436 0x4ac1a8801b085e 0x17a419385550f0e)) (q (w 0x198422c837904a6 0x6e39483c50c0a 0xbf2079c31901e5 0x5ac33685f113f2) (w 0x1643ee89a30b82 0x1f3c3ea85b306d2 0x18b425b82410b8e 0x1f6c33a87c904a6))) (q (q (w 0x3cc03187e711b6 0x3442fd40598f9a 0x8c4512858b02f6 0x174c1b48219043a) (w 0x22cc3ea89010a36 0x18b43e787db0f5e 0x94c2f483130c3a 0x1f2446d86750b8e)) (q (w 0x12dc3f380590f9a 0x25643ee405981e6 0xa5c0a98a4305fe 0x16cc2cd86950faa) (w 0x1f5c23982530c5a 0x18e03180f300b2 0x3ce25484ab0a51 0xc64031868300b1)))))) (q (q (q (q (q (w 0x62c27b826080b3 0x5f401c81f480c7 0x5ee19286c28257 0x84438882b3018d) (w 0x31e5bb83b90dd6 0x1c2210dca710ab9 0x1ecc3ee4327847a 0x21e219bcb4d0fb6)) (q (w 0x161402c43519976 0x94c3168438885f 0x148c25b87db0fba 0x108c37d44398b0a) (w 0x10e621c80588847 0x1e22239c0d10251 0xcda27bc14703e6 0xcde02c846308e2))) (q (q (w 0x2ddc32983d510f1 0xf4c21380bf0252 0xabc24b88e3034e 0x46c15988f70416) (w 0x18142e58ae7031e 0x2ddc3378878831f 0x31c43c43d380be 0x2fc2078063072a)) (q (w 0x14bc29883d308b6 0x31e302864b0772 0xe9c2b082b318ed 0x13442cd86b1018e) (w 0xcdc0c787cb13aa 0x2b9c3ed842f146a 0x1dc31e40c780b2 0x1f5c620863c831f)))) (q (q (q (w 0x21e419bc7cf0ede 0x75c57380c70caa 0x84c09a40c780b2 0x94c2e687d71882) (w 0x5b420884f8874f 0x2b9c32a8879074e 0x1640eb80c709d2 0x7621d3c3ab018f)) (q (w 0x7661d380c7075a 0x20d437b850b0dfd 0x13a433c8139075a 0x21e42cd86950b0a) (w 0x2b9c0ec84e90caa 0x1640eb80c700b2 0x10bc5a6821b018f 0x1dbc19387c883b3))) (q (q (w 0x42c2c5845b016e 0x7643d48a7108de 0x75c06380590892 0x221430d41d980b2) (w 0x2b9c0ec8c530f96 0x31e21780c70872 0x1e6019809b00f1 0xc6402c80c703ad)) (q (w 0x31e301885880b3 0x76643c83290411 0x136c3d08c7d0a01 0x5b42488b8b0a12) (w 0x7ac3ea87cf1522 0x8841c488ae8437 0x86c3d78a2108de 0x1adc291872f05a6))))) (q (q (q (q (w 0x82c3b787cf08a2 0x7ac54388f703aa 0x179412a821a8443 0xb7412c858a8437) (w 0x86c3d78a2108de 0x1adc55182210216 0x1f4c3b787cf08a2 0x23dc0ea820b1712)) (q (w 0x16143bc421b950e 0xeac15487ff1882 0x86c43c87850dce 0x1dbc3e786050b96) (w 0x86c543855c8437 0x16446d86750fb6 0x22c0bc421b8fba 0x17ac2c285f90f9a))) (q (q (w 0x86410e854b0dce 0x1ee447b86cf07ce 0x22242898021150e 0x1f4c3eb87d51712) (w 0x86c3ed87cf0ede 0x19642e5859b0d62 0x16422886b70c0a 0xde41c940218fba)) (q (w 0x1f24284806b033e 0x4541d585330dce 0x10b421b84d10bae 0x15a45a682d90416) (w 0x1c342ae88f706c2 0x192c3588591150e 0x188c2e085470c0a 0x1f4c3b780210b36)))) (q (q (q (w 0x15a2045c7db00b2 0x166c26986b1150e 0x1f6c2a387d30fae 0x8601080590116) (w 0xfa045c20910f1 0x1f7201fc55908fa 0x193a08ac0211486 0x21e20bcc3cf0b3a)) (q (w 0x1fc43c4209852e 0x86e2e5812680ff 0x88615784970029 0x102410c821d1489) (w 0x1f5c19b850b168a 0x1f3c1c584950442 0x170434a87d50fa6 0x3d43ed859b0c46))) (q (q (w 0x2ac37342978f9a 0x1f5c2858b45043e 0xa5c3e4803f0442 0x1f543e987db18be) (w 0x5e201fc59b0d2a 0x1224118845908ca 0x5c330807106d2 0x2dc30285cb024e)) (q (w 0x1c428e87c880e3 0x1f5401f80b7017e 0x45402c876f0f9a 0x1aea01fc4070042) (w 0xda42308121110a 0x2d1410f849a80e3 0x1f241d587d70a16 0x1f6c3e6869500e2))))))) (q (q (q (q (q (q (w 0xc2438640718b36 0x1f2c3e987d500e2 0x16401f86050b96 0x8601081d7022a) (w 0x1a4c2d48a8105f9 0x166c31185c100de 0x46c159855c807f 0x12b4255856a80e3)) (q (w 0x211422a8822822b 0x1f4c22a87cc82f3 0x47c1b242218f92 0x115407485bb07de) (w 0x211441188010e52 0x19642e589bf0f22 0x1a9440386050cc2 0x82074c58308a2))) (q (q (w 0xc0429640218632 0x4b41b6842d0c32 0x2b9c458429789a6 0x27d40d58550855f) (w 0xbf6468818b15ce 0x2fc52a86e30ae1 0xa7402f807b084e 0x15440d584cf0846)) (q (w 0x7da184c18b15ce 0x11ca18cc2a3043a 0xad40dc432780ea 0x9b43b284268373) (w 0x133a1b2c38508d6 0x1344174436d8846 0x2dd40df816d12a2 0x8ac3b887d51736)))) (q (q (q (w 0x110c5c241bf82d2 0xde615b86d48457 0x286a1c2c68708b5 0xe264dd88a5077a) (w 0x1f6c38688850191 0x60437343a78f96 0xf4e064870c879f 0xcd21ccc3991001)) (q (w 0x35406880cb0a4a 0xfbe2cb806687ab 0x1cc11e8239060d 0x114430b845b050e) (w 0xfbc19983068823 0x1eac26b823d0472 0x1f3c0b9889f050e 0x1f543d787d30ede))) (q (q (w 0xfbe22886b70c2e 0xe40e685150c01 0x34409082f70d3a 0x222c11041cd8196) (w 0x32621a80c88443 0xe42211c5e10fb9 0x108c1b488c90972 0x1f743e687c90faa)) (q (w 0xf4c3ed43918fae 0x5540ac43d39826 0x5660bf887882ab 0x21e20bfc18910f1) (w 0x63443c4085810a 0x63610188788313 0x21e2101c20710f1 0x70c43c42078452))))) (q (q (q (q (w 0x62e0c588788387 0x21e20ffc1ff10f1 0x1ec43c40838106 0x60e0c1887880f7) (w 0x21e2113c22710f1 0x7ec43c42238446 0x8a6488887883f7 0x21e20c9c1eb0325)) (q (w 0x250443c44239122 0x10d65478878885f 0x64221bcab310f1 0x7ac55e419183d6) (w 0x110e54c88788873 0x21e2230caeb10f1 0x2c6c43c446b9392 0x10f621e887888e3))) (q (q (w 0x21e2239cb2f10f1 0x2cf443c447d9512 0x124655288788913 0x21e224ac8b110f1) (w 0x43443c44978cba 0xc2e1858878821b 0x21e225ccbff10f1 0x2f4443c44db980e)) (q (w 0x144e54688788a13 0x69228ecc9710f1 0x1c7c43c41a583d6 0x14ce50b88788a4b) (w 0x21e21a4c34910f1 0x2a5c43c45bb9496 0x7160f581c48baf 0x21e22f2cc2710f1)))) (q (q (q (w 0x158c43c45f19972 0x15362a688788ac7 0x21e2011c02310f1 0x249c43c45f990ba) (w 0x180651388788bf7 0x21e22d1c5a310f1 0x275c43c461b8c86 0x16e02d88788c87)) (q (w 0x21e2327c86910f1 0x2ce443c46518ca2 0x197654988788cab 0x21e226ec1eb09b9) (w 0xbac43c466f966e 0xcbe197887885d7 0x21e20fec1fd10f1 0x2b443c41238246))) (q (q (w 0x1a0e4e78878815b 0x21e2343c6ad10f1 0x2a4443c415f82be 0xf461e888788d5b) (w 0x1b821aec35d10f1 0xfc443c46cf83d6 0x7ae0f586d287e3 0x21e20d5c1ab10f1)) (q (w 0xc2443c42af855e 0x18e03188788613 0x21e21bcc37910f1 0x54c43c42fd85fa) (w 0x1b4e5e0887882a7 0x21e2130c26110f1 0x5a443c41bf837e 0x1b562c189be82d3)))))) (q (q (q (q (q (w 0xe32370c7ed0e05 0x843a846e388d2 0x1c2610582028df7 0x1e238fc16d0115) (w 0x128c52989e102ee 0x1d443e987d707ce 0x51c129861d0bd2 0x1dbc3e787d70e76)) (q (w 0x12b4253853a80f3 0x8541d98140828f 0x13442bf43b38786 0xc941de84c10a7a) (w 0xa1c05f8429084e 0x114435b82530c3a 0x13060c08140895b 0x1b9c38682a507cd))) (q (q (w 0x11b239dc3ad0aff 0x110424c8765863a 0x1ea6382870c8f0f 0x18aa3edc727169a) (w 0x1f9e4ce81e907ee 0x1d4434f8139079d 0x1a7e0c0869e879f 0x1fb615280c506b9)) (q (w 0x277407782db0f51 0x94c2f480d5064e 0x11243b786050cb2 0x1126109852881df) (w 0xe523d4c3250aa9 0x291a3ffc1351412 0x864522480985aa 0x20242ae87eb053e)))) (q (q (q (w 0x1f742cb89a3007a 0x1f543eb83190b0a 0x188c3e787d31712 0xf646d86750b36) (w 0x1f5a383c7071081 0x20463a8873b8e76 0x78c40cc0350725 0x1814325853f0796)) (q (w 0x143464e84510d4a 0x236c33a83690a02 0x8e440c8a449053 0xda4280850d1052) (w 0x192c40887c9193a 0x1f3c46d86750c0a 0x1f343ea8b890fa6 0x188c3eb8319007a))) (q (q (w 0xf3c1e9403d8b36 0x1eaa1e9c6d50b06 0x1f241968b6f04fe 0x1f4c3ea87cd0442) (w 0xf61e9803c8443 0x4e413fc1810ded 0x39a286c7610b42 0x6418385ef047a)) (q (w 0xa7c34c81f3039e 0x5cc26984d70fee 0x227c3ea87d70f72 0x1dbc3e787d31712) (w 0x17342cd862304ee 0x114435286b704a6 0x224a073c591007a 0x104c183853f04b6))))) (q (q (q (q (w 0x135c06b80cf03e6 0x1f5c1f78173127e 0x1f4c5c4889f0faa 0x94c2e682770f9e) (w 0xf422886a50d6e 0x1f72073c0e70daa 0x1a543ea87d71652 0xf6073803d0b36)) (q (w 0x16601e80590ea1 0x1c3439786af08fd 0x1f243eb87510e4e 0x1aa451e84410932) (w 0x94c2f48ae71312 0x16d2073c059007a 0xe2c23f83c50b4a 0xfca12dc76f096e))) (q (q (w 0x23dc11e82390432 0xc9c38682a513c2 0x128c019825b0f92 0x17a401e80d514a6) (w 0x1f3c3b782530c3a 0x166c31187d70632 0x39c3a88277004a 0x2d341c640e787a6)) (q (w 0x1b9c20f846308f2 0x1f243ed87d90932 0x166c34a86a90882 0x843ea87dd0a16) (w 0xc9452685e084b7 0xe340778c5e871b 0x1f243ec86e70302 0x96c01284a30e76)))) (q (q (q (w 0x1f743a8850b0042 0x2b9c13b87d50fae 0x166c34a80e7007a 0x1bfa01ec2530bd2) (w 0x1da42e281390302 0xf41e7805881cf 0x1660a484f6807b 0x15fa077c03d1485)) (q (w 0x1e21c6c7d70156 0xe34012838b0a82 0x159c12f8b4d0ea2 0x1f7437d87cf0ede) (w 0x3bc01e87d50fae 0xda4187407984ee 0x291428280790f92 0x35452984a30066))) (q (q (w 0x142c3e9838d004a 0x236c33a86050b96 0x9dc2cd86230632 0x97c16c8b4d05aa) (w 0x1f3c3b786fb0ace 0x1f743ea803d0fae 0x202203cc75101de 0x268c28184a30076)) (q (w 0x12dc12d816b004a 0x172c285875100f2 0x9dc46d86750c0a 0x159c12f89710cda) (w 0x1f3c3ea803d0df6 0x166c31183190ede 0xee07787dd0fae 0xf61a183810949)))))))) (q (q (q (q (q (q (q (w 0x84c2cd86950a55 0x3bc3ee850b00f3 0xee3eb87d50076 0xea077c3fb0931) (w 0x13f41c9403b87c2 0x1b60ee87d900da 0x200c37f8aa90c25 0x188c36b416b8ed2)) (q (w 0x96e11c82dc83bb 0x5b40ca8281032e 0x82c0ea86ad092e 0x164413b855d11ee) (w 0xec3e7876f027a 0x138a187c2530c3a 0x65c1a9838d943a 0x5b40ca87ab1716))) (q (q (w 0xb4c10586ad092e 0x148c2ae88f705ae 0x1f3c3b78567027a 0x114435b87d30faa) (w 0x9dc01d86fb1486 0x754107825a827b 0x18742ae88f70502 0x83444b419584a6)) (q (w 0xb4c178425b836a 0xff42ae88f7032a 0x164401d85231712 0x5cc3e7876f0ace) (w 0x96c22886a50d6e 0x1f4c37d82530b9a 0x4f418741958faa 0x4f65218541032a)))) (q (q (q (w 0x13941d8821508ed 0x1bec01d8277027a 0x4f41d986fa827b 0x17a40308416827b) (w 0x8f42c5406184a6 0x2b540bb85150d42 0x25c40ab85bd0d02 0x188c15f82d505b2)) (q (w 0x5de22886b70b36 0xafc47b82d505e1 0x114435b859b0c46 0xb5e1518b78832b) (w 0x1b9c35f806102ed 0xafc5a686710286 0x166c311803b0a46 0x1f743ea87cf0ede))) (q (q (w 0x15040108567027a 0x1863e98b890ea2 0xec1108637074d 0x10c36a8583025a) (w 0x18622886a500c2 0x50c23780650dcd 0xec15f8b4d0ce2 0x4f42cd862300c2)) (q (w 0xf843a885410042 0x1964b884e080c3 0x18e40d384410a85 0x82c2a088f68287) (w 0x50e573814282ef 0xec03086fb04ee 0x9340bb89508443 0x1bec272813d0442))))) (q (q (q (q (w 0xf1a0bbc03b00c2 0x160c2a9865f0672 0x1bec2728177025a 0x1ebc01d8061027a) (w 0x18614e828a8077 0x2ae41308ca3025d 0x18aa09ec18b15ce 0x5de22085e3048a)) (q (w 0x766097804103b1 0x7640408b590515 0x2e2c25e816d064a 0x1144269849d0d6e) (w 0x1d9c3b0875f0ec6 0xf6c4ce40218042 0xa3405941d981b6 0x229427784050512))) (q (q (w 0x11741ff831d09ea 0x16dc1cf837108be 0x104097843703b2 0xde410483870876) (w 0x8861c38020825f 0x122122c0830ee1 0x1f4c3a886e7044a 0x85422886b70faa)) (q (w 0x10ec33c8245073e 0x8409780810442 0x2562010c03b0412 0x1f741d686e7043e) (w 0x166c34a87d50fae 0x4be5d0891c8093 0x860108a430091 0x1263a886a308b5)))) (q (q (q (w 0x4ec57c82970f3d 0x82110c76309a6 0xe6c1a840218086 0x8401d8ae7027a) (w 0x1a5417f852a827b 0x166c285825f02a6 0x1f5c3a887dd04a6 0x290c3b787cf0faa)) (q (w 0x8437d8567027a 0xeac1f0803b0412 0x4f61cd81aa8043 0x126a0a9c3a502a1) (w 0x1f3c3a882530f1e 0xfaa010c0210ede 0x1bc349879b0d56 0x10c010420980e6))) (q (q (w 0x109c556810c8043 0x4360c5816906da 0xd9a112c0210f91 0x261439088031862) (w 0x916233888309a6 0x9363f983990db5 0xcb40bc8c751555 0xd320bcc3bb049a)) (q (w 0x936220842906ae 0x1b9c5c483b70711 0x11043a887c90e62 0x114435282530bd2) (w 0xec0b4824d017e 0x1bd20b4c0210df6 0x6743ee424d8156 0x16a42c289f1169a)))))) (q (q (q (q (q (w 0x1d421983bf0216 0x1aec2aa83750066 0x1a8c38680b708b6 0x1d443e4832d13ba) (w 0x1f2c010876f0f9e 0x94c3168467116a 0x181432c859b0d82 0x1f2a0cec7d302d2)) (q (w 0x843028659067a 0x75c0b4c19d02d2 0x2d645b38618833b 0x290c1c841d78ece) (w 0x8423388b50d12 0x5a63e98169033a 0x67601083370ea1 0x1ec0d5416982d2))) (q (q (w 0xbf42a88309021a 0x290c0728ae716da 0x62c0108181169a 0x59c47b40e582d2) (w 0x18c369820b06ee 0x5a401d818b0042 0x1f5410f865a80c7 0x18c52186e70fba)) (q (w 0x166c31185b301ca 0x1f5c0b486fb0076 0x74424c4063833a 0x1a7c37d40e58882) (w 0x18e0318a2f00c6 0x1b9a086c3b90281 0x17a42208181048e 0x59e23388b504a6)))) (q (q (q (w 0x16140ec81bf0289 0x5a637d80630c6e 0xc4c03a80c10221 0x5a43e687790966) (w 0x46c3e987d51712 0x19d412985e90076 0x1bec112816711b6 0x1bec2208063002a)) (q (w 0xee44ff8048802b 0x5600a8063044a 0x10a419286c30449 0x540108403017e) (w 0xaa2024c6fb0882 0x54060c10f0b96 0x5602487cb0042 0x1263e580210181))) (q (q (w 0x1d42060c8ab09dd 0xabc01d4015802a 0x12d201dc06309ca 0x1baa087c3b1042a) (w 0xc9436281290b62 0xa744ce8425017e 0x308439583b916ee 0x43c01d80210882)) (q (w 0x12403186fb002a 0x8600a86fb0076 0x1bec0108599034d 0x563a88063002a) (w 0x540968671128d 0x1c6200ac0630df6 0x86388871508aa 0xee30286590381))))) (q (q (q (q (w 0x211c4278b970901 0x18e2c380148093 0x52087c20b0f39 0x165c42d41678b1a) (w 0x24c44254169908a 0x1ef4426884f089e 0x214a0cec59b0d62 0x146c3e2416982d2)) (q (w 0x165c3b441bf8476 0x74612180148383 0x520ecc2490029 0xb2c00a422585be) (w 0x41e08380148487 0x52082c1050029 0xb1c00a41038206 0x3fe07f8014848f))) (q (q (w 0x52124c2cd0029 0xb3c00a40fb81f6 0x496092801484bf 0x52130c2c50029) (w 0x70c00a41bd837a 0xa5e16480148387 0x52125c24b0029 0xb8400a42a98586)) (q (w 0x8a61148014855f 0x52161ca4f0029 0x2c8c00a42c588c2 0xb265958014858f) (w 0x52165cb070029 0x11cc00a42cd962a 0xb7e2418014859f 0x52170c5650029)))) (q (q (q (w 0xc2c00a42f18fbe 0xc2626d801485fb 0x52185c9430029 0x270c00a430f9906) (w 0xcb65288014863b 0x5219bc5f10029 0x266c00a43398a9a 0x8e0118014867b)) (q (w 0x521abc6970029 0x186c00a405380a6 0xdb6321801486cf 0x5202dc05b0029) (w 0xbac00a42998532 0xd061a0801485d7 0x5217dc2fb0029 0x7f400a432f865e))) (q (q (w 0x48e091801483fb 0x52119c2330029 0x1a0c00a40ad815a 0x57e0af801486e3) (w 0x521bac3d10029 0x61400a437998e6 0x6162178562802b 0x25c04c8b2d0a7d)) (q (w 0x149c42d43878196 0x89c32a4389909a 0xd04042836a8723 0x1fc093828a8683) (w 0x1fe12985e900be 0xa2e15b815906ad 0x14e21b5c68506ad 0xe6659687c517c6))))))) (q (q (q (q (q (q (w 0x114a1cdccc31089 0x1e9c4b043a5854e 0x1744101802d1542 0x146c3df402d800e) (w 0x22a43dd41bf837e 0x165c3e243a79112 0x82c0c643b78f76 0x20042ad884c878f)) (q (w 0xa9c2ae43cf8712 0x207c64e87fc87a3 0x24043a743d39082 0x1fcc402881e87b7) (w 0x66a1f5c3c507c3 0x66e35083d50cf6 0x2162118c2310221 0x175c4a843ef9892))) (q (q (w 0xfb4340415f82be 0x2aa424e823087db 0x119c3448847109e 0x8c612985e90626) (w 0x11c4016820705bd 0x572002c2fb000a 0x23d217dc0ff01f6 0x70c2d1825f0922)) (q (w 0xc242b1812f05be 0xfee004828b0102 0xd5a1fec0810611 0x6f40ff84df056a) (w 0x541b844038516 0xe5c0884015837a 0xc4c088c369093a 0x104e49d85a6872f)))) (q (q (q (w 0x105e3dd89050f85 0x172c094874b14d1 0x7043b0441f8c0a 0xf5c1ff41c18ebe) (w 0x20942cb881c87ff 0x294c1cc442f9036 0x9409783c500be 0x114435286050b96)) (q (w 0x2f241f3824c8867 0x220c20b8889054e 0x1c24480424d88ce 0xca4192824d02da) (w 0x166c3118169037e 0x9360d9819d076e 0x93402f846f0251 0x18142e5819d076e))) (q (q (w 0x1d2a126c1b30052 0x934219441780be 0xdc401481c1085e 0x59c03181c30366) (w 0x9420683ba849b 0x10ce3a387c48777 0xca419283450775 0x181432c824d010a)) (q (w 0x2eaa126c3ab02ce 0x6740638345993a 0x6cc1f78029085e 0x934233868900c6) (w 0x80a21dc37102ce 0x113e4a8813f0352 0x2a9a22ec20b11a9 0x10ec087844f0772))))) (q (q (q (q (w 0x93403181bd06e2 0x10be217881e8877 0xf4a016c1c30059 0x10bc0ce80c7068a) (w 0x119c34481b307de 0x4a420f88ac818f 0x1d621a2c6050b96 0x1d7c3b08755193a)) (q (w 0x308c06a86bc87a7 0x9c09482c7004a 0x82c227848900be 0x1c06383d30f3a) (w 0x172c32586890876 0x18c126860508ce 0x9e0b381b3037a 0x632063cca10971))) (q (q (w 0x12341d3816d08ba 0x6fc168825f046e 0x166c31181fd033a 0x119c44182530c3a) (w 0x9c03184510d4a 0x1cb41c1874a837f 0xf6c48087b50f32 0x57c105833b0756)) (q (w 0x9c0fe81bf00c6 0x11bc2c5402782ce 0x1f1416d81f8837f 0x1d9a126c7990e5a) (w 0x29c40df43a787b6 0x1d645998408837f 0xf6e3b087690eaa 0x294c61180f10fc9)))) (q (q (q (w 0x172c012845b024e 0x280c3d844098c0a 0x1e643de872d0f8a 0x9c092441f8f6a) (w 0x1ef41db87be804f 0x7060e08762876f 0x1bd221dc249004d 0x1df437c86f70b2e)) (q (w 0x117e05784f088bb 0x1ef43e2823b0f7d 0x104c3b344618f86 0xbac06384348827) (w 0x12842328316818f 0x134c34884cb09b2 0x24ac3b187591216 0x1d6c3af87610ed2))) (q (q (w 0x172c4418063024e 0x181423386b10d82 0x17c056838b0b36 0x9c07583ab018e) (w 0x109a18bc1670876 0x2ec20f443586be 0x1814330802701d6 0x104c0318167062e)) (q (w 0x104e2cd86b100c6 0x17c23e846f0705 0x172c07580b7024e 0xd42ef44638c0a) (w 0x14041e581d303c6 0x282c1e9890b08b2 0x1d7c3b087550eb2 0x1984344841308c6)))))) (q (q (q (q (q (w 0x59c18b860508ce 0x9e01380eb0876 0x17c3cc8c2b025d 0xbac07581270946) (w 0x9c09241d3804a 0x78e3e0824c804f 0x24ec3b4833f0e49 0x89c0a0424d8ece)) (q (w 0x106c192891c862f 0x9e41f386fe8797 0xc0c5b785971112 0xca404280810126) (w 0x220c352841b064a 0x5a406a83c50cb2 0x10bc302846708a2 0x1c2c36a819d0382))) (q (q (w 0x59c1d581b305d6 0x502042c02700c6 0x59c04280c70102 0x3ec0084085804e) (w 0x21604281248023 0x3274049c30d108d 0x13a40ce83ef085e 0x3540b8842d0786)) (q (w 0x9c38586d507a6 0x214233868908a2 0x24c3fc414182ce 0xa9c12285a71036) (w 0x1c2c36a819d0efe 0x214031859b0d62 0x5040d981fd02ce 0x251a013c027021a)))) (q (q (q (w 0x16c11040858206 0x492081c75f0ece 0x4c43aa4027804e 0x14dc10041318ebe) (w 0x187422d805f0706 0x198420f846f04a6 0x17c1e541418c0a 0xedc1e2840901aa)) (q (w 0x181432c842f0382 0x5120b8c02505d6 0x101418f83ad13c6 0x1e1c0f4862b08da) (w 0x9840b884410bc6 0x18c17581b3037a 0x1f9a100c02702ce 0x116c22085e3017e))) (q (q (w 0xdbc4d142218812 0x16b448583191012 0x1d640e087630ed2 0x1d6c3af874f0ec2) (w 0x31c02f80810442 0x19d401380630402 0x59c129862d11b6 0xbb41fb81e88403)) (q (w 0x88622085c90aae 0xfbc22a8093107d 0x291c0fc4093885e 0x1494105829f0546) (w 0x17c04981b3040a 0x1f420480d50066 0x181432c88e7083e 0x201c01282530c5a))))) (q (q (q (q (w 0x9c10080630442 0x4c40b388db125a 0x9c10080630442 0x1f42f6403382ce) (w 0xe8c0634201804a 0x178c0f4824908be 0x291c2d642458882 0xc6411c808106de)) (q (w 0x1d8c5a980c71982 0x6cc3a787610eb2 0x94403817103a6 0x236c49688e7048a) (w 0x94c31686050b96 0x88410040c781d6 0xcc0758063018e 0x59c01388db11ce))) (q (q (w 0x1792063c3ab0067 0x263c29885d7005a 0x191c1dc83f70af2 0xb62208b8513be) (w 0x5c60fd87ed0041 0x57e0af82070c5d 0x5b401082a510e1 0x19640af81710406)) (q (w 0x10b4129861d0c0a 0x236c473841f0076 0x102403e812100be 0x18c01680250262) (w 0x31c01381670066 0x18c3b24021824a 0x434016c12d0932 0xea019c0270042)))) (q (q (q (w 0x10b410a840d073e 0x1b54013803302ce 0x8609280210b06 0x9e30f87050e21) (w 0x2c042fa83e50f2d 0xce621863b0a92 0x1ca466083690985 0x1cdc571833e8077)) (q (w 0x9c01d807d904a 0x94c31686050cc2 0x5641bc8292804f 0xa74105843d0452) (w 0x894157855d0fd6 0x2ca063c34105a2 0x56416083ff016a 0x70c2dd830f01b6))) (q (q (w 0x57e010834106e2 0x7fc09480bf0585 0x7040af812f00be 0x6cc0e1829706e2) (w 0x18c30285cb02ce 0x57e0108341024a 0x1c5438c8b6f0e35 0x7dc159811b0e26)) (q (w 0x8dc1bc82290416 0x31c0af80ad04be 0x94c31681670682 0x8409284510d4a) (w 0x2cc13584de818f 0x16ec18783ff02b2 0x17c05b812f017e 0x10bc0e0874b01e2))))))))) (q (q (q (q (q (q (q (q (w 0x6f40e1829706e2 0x3e40b383410366 0x8409280c700c6 0x97c168807082bf) (w 0xfc41b980e080e3 0x8a4041828f030a 0x74412583790c9e 0x2b4010834100e2)) (q (w 0x17c0948b5881c3 0x82c14a8205017e 0xb442ae87eb053a 0x5c630285cb04be) (w 0x2f241588a450d19 0x72c1b1825d11fe 0x6142db87eb03ee 0xc411480830416))) (q (q (w 0x201c0b881d106f2 0x18c0af80ad01c2 0x114431686a5018e 0x84092834104a6) (w 0x5dc09740c782ce 0xd040e183710806 0x3860108063024a 0x2674212828d0279)) (q (w 0x18ac27885810abe 0x5dc2f181e909ea 0x18c14581250882 0xce41578234827b) (w 0x2f422280ee82bf 0x5140a782b5090a 0x4a405f829b066e 0x18c1a0812f00be)))) (q (q (q (w 0xb442d686050b96 0x38412f815f024a 0xa2c0b3813d07f6 0x8a205ec021018e) (w 0xa2c12f80bd0b26 0x59c09e83fb01c2 0x1a1205ec021018e 0x2f4125864f0512)) (q (w 0x494063806301c2 0xeac02181670042 0x2ac22e8394817b 0xf9c01780f9064a) (w 0xcdc14e81af067e 0x11c406e823105be 0x8c009817f0ba2 0x192c0e0842f0b06))) (q (q (w 0x84129862d0c0a 0x1bf408086f48027 0x23fc0888bc8805f 0x15741f3802f0156) (w 0xc3c06d816d053a 0x4c1b88091065a 0x192c44186890626 0xfbc30284670b96)) (q (w 0x8c05e842f0382 0x70c0de81b302ce 0x494010858300c6 0x24c08f84868027) (w 0xfbc30286590daa 0x31e40b86ec805f 0x204a035c06b090d 0x2fc0bc880d0476))))) (q (q (q (q (w 0x4942ae829d066e 0x36e01086050cb2 0x16fc5e1850b0c05 0x36c16a82d902ae) (w 0x18142e581310462 0x201c23386890b8e 0x36e09284510d4a 0xa6c14e80bf06b9)) (q (w 0x1d424340dd8526 0x494098821d01b6 0x2034088880a80eb 0xa7419b80bf02f2) (w 0x192c048807503ee 0x1a24129862d0cb2 0x18142e5831308ce 0x1d601081250262))) (q (q (w 0x1d406dc17f029d 0xfbc21781c301ba 0x494098802f04a6 0x59c0d980630026) (w 0xbe01080bd0046 0xb7c1bc8391018d 0x1a94035802f046e 0x49409883ef08a2)) (q (w 0x6f40e180630026 0x59c01080bd0366 0x5fc147870e8027 0x1fc447b820b031a) (w 0x7f42c180710496 0x105c07c402f824a 0x5641058339040a 0x1c616880dd0fd6)))) (q (q (q (w 0xcc0ac82cf0525 0x4cc07c8225055e 0x1a24129825f00e2 0xb7a019c12508ce) (w 0xde2038c2270446 0x1c41b6818d02fe 0x1e3403580c700e3 0x4c41f08033046e)) (q (w 0x220c3528063005e 0x4c092846708a2 0x4e01080bd02ce 0x1b5440683971015) (w 0x19643448093085e 0x2fc0b385cb0c96 0x7041f7860508ce 0xad40d681b9052a))) (q (q (w 0x137c16f8091024a 0xa2c0d981bd002a 0x9c4324402f8042 0x157406e829d1682) (w 0x1c02019c2d104a6 0x4e422386d90b9e 0xb601681370266 0xce092803304bd)) (q (w 0xa7414483c711ed 0x4c4016803306d6 0x4940b380630442 0x2f40108013005e) (w 0x5640fd813e8027 0x374129402f837a 0x17c243878c8067 0xde4227800500d7)))))) (q (q (q (q (q (w 0xcc11b81d10ca2 0x18c0b383d3005e 0x4340d981bd0386 0x114435284670d12) (w 0x2f40108013024a 0x1fac1058b62800b 0x1c3c035402f85a2 0x19440bf828f040a)) (q (w 0x8dc0e8824b06ce 0x18c0b3802f04be 0x114435280050a3a 0x4c092810d017a) (w 0x157c0d340058042 0xad414a80a104ea 0x5426f829704c2 0x56010828b037a))) (q (q (w 0x5142bc85310671 0x191c2a983b907ee 0x1104115859f13be 0x18c1458125017a) (w 0x5412f802102ce 0xa52017c013000a 0x82c14e8205011e 0x172c31687eb057e)) (q (w 0xbc098860504a6 0x43405e825f05a2 0x840b38063024a 0xbe0098005002a) (w 0x3040ad852f008d 0xaa40bf8289040a 0x92c1b3865105be 0xa2c00a802f03a2)))) (q (q (q (w 0x160108013000a 0x172c0938017016d 0x82c3e340138c0a 0xbe1248004802f) (w 0x17c04081270b59 0x172c3f5820b040a 0x72416240338c0a 0x24145e440478536)) (q (w 0x13407f8513064a 0x841a08023029e 0x4ba026c16d015a 0x49c216805f084e) (w 0xb8414e88210d9a 0x13400580a7015e 0x3ac01982d1008e 0x172c0318023000a))) (q (q (w 0x220c2cd86b10c0a 0x841a0816708ce 0x42011c02f015a 0x168c09788750102) (w 0xd0401185830206 0x842cd8695000a 0x2dc5ac401182ce 0x1c3c10580bf11ee)) (q (w 0xbc00280eb08d6 0x8c05385ae8047 0x5c1024023800a 0x49c05f805f052a) (w 0x1ae0988017816e 0x3ac023817f0046 0x18142e5802f000a 0x59c00882530c5a))))) (q (q (q (q (w 0x11a008c02100c6 0x3e407d80ff01b6 0x1400881030266 0x1a5430285cb00c6) (w 0xca008c0210b36 0xde402685a30b06 0x1407583410c9e 0x119c4418063005e)) (q (w 0xce01080110496 0x172c093805f0115 0x24ac148404d8c0a 0x1360bf804c80eb) (w 0x8c401d83e31019 0x3e438783e112f2 0x1341bc810701fe 0x3ac05b8013017e))) (q (q (w 0x220c3028661005e 0xcc002824b08ce 0x18c008823700ea 0x24d455440138042) (w 0x1e341f58cc101d2 0x160c36a808507c2 0x8dc01980750026 0x198444186a50022)) (q (w 0x3ac302846708a2 0x460928063000a 0x18b430285cb002d 0xeac011401384a6) (w 0x1da448584a10eae 0x4c3af87590ece 0x172c023816702fe 0x18c00280eb0c0a)))) (q (q (q (w 0xbc008810d024a 0x194423540138042 0x4400981d10496 0x460028021005e) (w 0x17c170812700c1 0x168c023812f029e 0x59c09e824707f6 0x4400280eb0682)) (q (w 0x8430285cb005e 0x59c110806a8027 0x94c2e5862d0026 0x18c00280eb0c0a) (w 0x4e0108011005e 0x10c0b3802d0261 0x4403180130b06 0x4e0028243024a))) (q (q (w 0xa3416340178756 0x277c1a680af022e 0xad430440238456 0x2fc02f82950e72) (w 0x8c09880b7024e 0x18142e5804702fe 0x18c092828b01d6 0x5400b824302ce)) (q (w 0x140088013021a 0x146c41140058042 0x2092008c461138e 0x4416d87c5138e) (w 0xa12008c0f9049a 0x103453883bb186e 0x187403180110f32 0x94c2e586590c5a))))))) (q (q (q (q (q (q (w 0x1462980250c0a 0xdd2009c16715ce 0x10c009401590ea 0xf641b84017824a) (w 0xe22010cae7000a 0x146c61989310ab6 0x1a24129862d0aba 0x1054377402388ce)) (q (w 0xb637f82e30dd6 0x20ec0ab83130a29 0xb4c1938795104a 0x2ac07c861f067e) (w 0x24041f381d5005a 0xc6430285cb054e 0x2c32016c2530c5a 0xa9c016802502c6))) (q (q (w 0xf6c20f8023079e 0x14014806302ce 0x18143308ae70366 0x119c34482530c3a) (w 0x840488007002e 0xf3c0b686768047 0x18c0b38b0d07b6 0x160c36a870b0052)) (q (w 0x1a2401080070046 0x2b9c12984670c3a 0x49400b81b3000a 0x82c0918204800f) (w 0x5e2ae87eb054e 0x8615782250c11 0x8407c813306e9 0x197423084f9002e)))) (q (q (q (w 0xbc4031812505a2 0x1e002800704be 0x222c1dd4017852e 0x87c2184023864a) (w 0xb63e287b50dca 0xea418d802302a1 0x554128822906ee 0x8e573800518a6)) (q (w 0x9415e80d509d9 0x1cb2017cae718a6 0xa40178799005a 0x8c0ec800f07fa) (w 0x59c32e84f902da 0x1430080ad00c6 0x2b9c00b8007046e 0xb653882808047))) (q (q (w 0xbe1b6820b03c6 0xbc1bb81410579 0x187411b815504a2 0x13e40b683d904a6) (w 0x532017cae7000a 0x2c40548427005a 0x94c30e8237005e 0x2b9c00284f902da)) (q (w 0xa1c06a8abe805b 0x443cc802f8502 0x13e40b6802d004a 0x1c11b800500c6) (w 0x172c00b816715ce 0x94c30e862d0c0a 0x89c55340118046 0x60c22182510116))))) (q (q (q (q (w 0x14011801102c2 0xba008c017000e 0x94c30e84f902da 0x1c11b800515ce) (w 0x1e008870b0daa 0x4400383170885 0x1e0928017000a 0xca2008c645057d)) (q (w 0x5e1a18ab903fe 0x8e10184c50651 0x254401181ff1731 0x14c4166402d837a) (w 0x59c01681fb005f 0x140038ae700c6 0x11e10389b08067 0x1363e287430f61))) (q (q (w 0x219c13a851900b9 0x2d405585590576 0x43c358853480c3 0x182035c1bd0b36) (w 0x18c02384df0386 0x1c23a8261037a 0x2b9c002834906e2 0x5ac078882480c3)) (q (w 0xee42a3892b17c2 0x59c03082a700d6 0x1ae019800700c6 0x1cb403ac0f107c5) (w 0x1ef43e287b10f6a 0x1d43a240858e9e 0x216c42688011046 0x21403580758ece)))) (q (q (q (w 0x59c019806300c2 0x69c02e80b880c3 0x1762ac83b90762 0x93443886f30811) (w 0x94c480862d0c3a 0x1c8c02e8085054e 0x98423a8061004a 0x18c02384df02ce)) (q (w 0x70c0de8007000a 0x43414b803315ce 0x2240454033800e 0x8411280ab001a) (w 0xf44042400d855e 0x141a482d1001a 0x1f84102400d95ce 0xb441d5800d0246))) (q (q (w 0x22a006c0050bf6 0xc2c06a820b05ea 0xb4419e83390042 0x4402f871e808f) (w 0xed2008c2a70eea 0x1f143da872d17c6 0x16e2008c1670022 0x1da4495872508d2)) (q (w 0x1c8a02ecabf0eb2 0x11c02e8011015a 0x59c168800d004a 0x1c2fd806304be) (w 0x1e62006c033000a 0x123c1174061837e 0x24ac3aa853d06c2 0x1d9c3b087590ed2)))))) (q (q (q (q (q (w 0x8dc0318061157e 0x1c00681670756 0xa040b6818c80c3 0x94c480861d0416) (w 0x1840428075054e 0x59c11b80630756 0x1860038033001a 0x5b43cc8a710fdd)) (q (w 0x194439c818d00be 0x9400285fb07f2 0x188c15381f680d7 0x1e6406a82870c2a) (w 0x193c114816d0416 0x8dc03581d902ba 0x2b40028601004a 0x1d6449586e080d7))) (q (q (w 0x2b4012806b0e9e 0x18540ee820480d7 0xa9c46b828300be 0x44539807581aa) (w 0x1c9416d805c8023 0x2b403580110ed2 0x132008c025046e 0x24ac273405d80ea)) (q (w 0x44391805d0eb2 0x8dc0b38061004a 0xcc0038063001a 0x1e0928007021a) (w 0x1d643b484690e51 0x461248006801b 0xce05380af0855 0x1407d80ff02a9)))) (q (q (q (w 0xa9c10b885a80bb 0x17404280f90eba 0x17c1a482050416 0x142ed8127004a) (w 0x2b9c008800701d6 0x181433085cb02ce 0x18c00982530c5a 0xd2402e872480c3)) (q (w 0x17b43b4802507c6 0x1843b087590eaa 0x4c302866100c6 0x3ac0028ae702ce) (w 0x22421b4013800e 0x1861d5801280bb 0xd240128753074d 0xbf4105833b00ba))) (q (q (w 0x1c0758105020e 0x2b9c00280110026 0x22ac089406b80c2 0x6340198427098a) (w 0x1423580af014e 0xcc01380248067 0x3ac23580fb010a 0x1840098011000e)) (q (w 0x1d12013c06300d6 0x2134411880107c6 0xce042890110b6 0x17c09183a50099) (w 0x6241a4808b004a 0xcc07d80ff00ba 0x9c105833b074e 0x2b9c030806b00c6))))) (q (q (q (q (w 0x1c07580050026 0x4e02180118022 0x3f418e85750cd1 0x9e07580fb01fe) (w 0x133408281070ca5 0x16c1be80d510d6 0x9c09d80f90b8a 0x198403186d501d6)) (q (w 0x4c57383d90c0a 0x443858007000a 0x1e0928011021a 0x14240d88c670925) (w 0x1400382f10316 0x59c298802c8023 0xa6401585bb161a 0x26ac264835105be))) (q (q (w 0x62c0de81c315ce 0x14003801100c6 0x4c017818c8027 0x1400380110316) (w 0x10645b54007824a 0x15ec2c082730023 0x100415c401383b2 0x8c009826b01c6)) (q (w 0x6f429984df03b2 0x140038167002e 0x157c1ee401395ce 0x8e0ec82750166) (w 0x103422d8af905c9 0x7fc04084c909a2 0x18c00b801300be 0x4e0028ae702ce)))) (q (q (q (w 0x10ac2b980a504e9 0x1f200bc1d90852 0x15f432c862d08f6 0x18141298085081a) (w 0x5c01180b504e6 0x14cc26f8063098e 0x9840b381bd15ce 0x2ca00bc005000e)) (q (w 0x16041398359083a 0x76400b84c50af6 0x1c573853309be 0x38a00bc1bd000a) (w 0x59c26385730b1e 0x2b9c29984df0abe 0x8e00381bd000a 0x8c262898b0b01))) (q (q (w 0x76400b80a104ea 0x2b9c29984df04c2 0x4c00381bd000a 0x94c656804c802f) (w 0x2804214402387b6 0xc442c4402b898e 0x2cc1eb802b098a 0x2804550402b8baa)) (q (w 0x13142d5402d898e 0x8c012802b005a 0x5b400b829d04d6 0x76403181c30366) (w 0x2b9c29984df02ce 0x4c00381bd000a 0x6cc1a283da802f 0x80c02f80890302)))))))) (q (q (q (q (q (q (w 0x70c0b38013002e 0x4e003837100c6 0x14b200bc3050e49 0xdc4014859b0d2a) (w 0x7ec26484d10416 0x4e002801315ce 0x209440f850b0a51 0x3542aa83c5103a)) (q (w 0x166c1ed8695009a 0x9410584d1064a 0x19bc26484cf02ce 0x18c0c486870692) (w 0x8e57381b3000a 0x4c11981810029 0x14cc26f802306e2 0x6f4002800715ce))) (q (q (w 0x37c3e840138492 0x108c041815a802b 0x310c37186648047 0x8c58085490f2e) (w 0x18c16582d1008e 0xbc400a80250cba 0x8e00281670026 0x57411483ad0469)) (q (w 0xbc432e802302ca 0x26a2011c013000a 0xabc12f82c91086 0xa61a186c7001e) (w 0x7840c6816d09d9 0x1e642ac840d0232 0x11c12f82370146 0x2b9c32e8a33001e)))) (q (q (q (w 0x140038029004a 0x1a014c0230026 0x1ad2015c0050d52 0x23dc32c829d1372) (w 0x247419284c50c0a 0x2be400b402d8116 0x81402f84090ed2 0x102400b8768805f)) (q (w 0xbc105802d00be 0x3c1fe802b004a 0x18c0148ae70cba 0x59c0098005000e) (w 0x4200bc0230016 0x9a4138857d0056 0x5c0ec825f04de 0x59c00980070046))) (q (q (w 0xb443f083388023 0x267400340178596 0xa6326804c8047 0xa1c01c80d701ed) (w 0x1d243a783db0bda 0x94c330861d0052 0x94586816d0c0a 0xb2411b88430046)) (q (w 0x24400782af04be 0x42c573865d002e 0x59c009800500c6 0x195c22d40178022) (w 0x1ec02f8af906be 0xbbc0ad84230fd6 0xb44003844100c6 0x2a8414e8a9c8047))))) (q (q (q (q (w 0x3c0ef818d057e 0x197416880230016 0x94c316800515ce 0x2672005c0070882) (w 0x2c12f82c91086 0x440b38013000e 0x1024381400b802e 0xb44211805f0e0a)) (q (w 0x2c34304808504be 0x18c0b380170016 0x14573865d0022 0xe42e1400f8026) (w 0x24406b83db0bda 0x8dc12882870052 0x5b430481cb001e 0x198430e8025161a))) (q (q (w 0x21430282530016 0x18c00b8ae70cba 0x440b38013000a 0x3e2ec80068017) (w 0x2c340b6840d050d 0x94c30e800f002f 0x99c132857d029a 0x1c112825f046e)) (q (w 0x4c00582f1000a 0xe4522400f8022 0xd3c1ed85ed0432 0x944bc880714a6) (w 0x82c102805f0882 0x15f43f582bf0546 0x954168826904e2 0x181433085cb010a)))) (q (q (q (w 0x114435282530c5a 0x15f422080168047 0x97c11b826704ca 0x214129861d0046) (w 0x2c00782f100c6 0x1400381670022 0x154012400b8026 0x543b684370c42)) (q (w 0x59c00280fb01fe 0x298c00a400f8016 0x5625184328023 0x198400a800d0e49) (w 0x4401286050b96 0x140318167001e 0x18fa006c00b01d6 0x19a432983691622))) (q (q (w 0x3f418e814f0c42 0x3ac00280fb01fe 0x23fc4ac877c801f 0x82c02b87eb0c3e) (w 0x49c02f82050612 0x94c31686050b96 0x326a008c59b0d2a 0x1da43ac872508d2)) (q (w 0x18143308011002b 0x2b9c32e800f0962 0x34075800500c6 0x3e009800b02ce) (w 0x94075843f016d 0x172c33080150946 0xbec07580850c0a 0x2c0068167001e)))))) (q (q (q (w 0xbc456d400b80c6 0x14aa006c1890116 0x16c3b48b3315f2 0x97c11b80290ec6) (w 0x94c30e816d0042 0x3e36a859b0d2a 0x21ac1ba830d0a19 0x198400789790b8a)) (q (w 0x59c0218b0d0c0a 0x160c0318ae70cba 0x4c006800b0daa 0x21aa007c005000e) (w 0x198401389790076 0x3ac0b380430c0a 0x1b542c18063001e 0x14009800d0016))) (w 0xb824a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1805962143481282566),(2,1884206),(3,2031662),(4,136903090692231),(5,16107618350),(12,517972787932028935),(13,20106906165921267037176037952750567446),(18,14362787926),(30,1121523315238363278),(31,20771641853303566356222539050877313030),(32,14698537099),(33,1695777),(36,76170813065805245077708838),(37,391843406298734606),(39,1288112508703596558),(40,96723363430807151021654046),(41,136901480046743),(44,166042362306595),(49,253),(50,2535578530763325079249585648762914),(51,20605366676720917908702815054700265506),(54,911224825362320089969479507985),(56,824257149509181486),(60,7584186415),(63,72540825553699570521997338),(67,9150666024529219026974),(70,11437499269896189689875),(85,14429692049),(91,17594266632214),(93,30238717501466),(99,7505115550092362448891671143137296),(100,544998782669348889),(108,212942008510136900825406062598),(114,75264487676553227031150707),(115,138555176222753),(121,202317723639856),(125,10537361555),(138,208915598712892),(141,1761304),(146,114),(147,1288047087694594062),(149,50184320121860138040179832348880232454),(152,76170813119897924736540702),(154,1360113478899384334),(161,1121528813870039155),(163,203417369485362),(169,9150666051479267827910),(171,14905419600110310195234),(175,8855288428079671803950),(179,219),(180,623996742056120814831286444074),(183,255045873156951779398740230154),(189,109406708949023),(190,10847144912192706764806),(192,16711393425),(197,127005875298350),(198,96768433111086),(199,34155844108738227463258143),(200,8523413684433464639535),(201,1035920284480225327),(202,1393959929055567273604071760462698278040125472),(204,1612345298024603689),(205,32702437332454480851705722888155690388986840408074),(206,76171477301772564564959338),(207,563016481593196636),(210,76171514199764864320585775),(213,833264898251276334),(221,1342130966025822218),(224,9298240003511737991198),(226,8486466158037648629807),(227,119852807495711),(230,262474420197709230964178378775),(235,1116954836907778078),(242,1360113478899417102),(243,1135039612819316912),(245,594254743876049161220111196174),(249,1360149213027319846),(250,1360112928808026126),(251,175925618933792),(252,175925887369248),(260,4125806661722910723192713867073495789887176719),(269,1932061834408574990),(287,1378131176279400466),(288,8523219964218478682138),(295,2028377149487147582856308617043978),(297,432),(301,11142315362309238022189),(303,103366039781530),(305,517963990765641781),(310,136903762043084),(317,168229104672791),(319,136899734618128),(320,1396146674501828646),(322,1396146674501730326),(323,1396146124410372118),(325,136901479964718),(341,96725355219765863794286610),(357,6936795525814429106322),(363,3991996744684384869592982976155753736374108194),(366,307039355139001662269479469084),(368,846777897297723539),(371,10551749296938616569873),(372,517972787999858726),(377,9150666024530091565088),(379,463901001343385614),(380,355810211233259546),(387,264949393471234821048244518918),(390,37783175096029308653264927),(396,1441214006856851488),(400,1135020364117237807),(401,126450682765367),(407,1040432129304059950),(410,12027664488512367419398),(419,8523377660581765038215),(424,1040455772025577518),(427,136901547188390),(429,127008761258150),(432,563016481593032760),(434,5111783787106089062127956420378739),(444,100617327558790),(448,113813212414094),(450,7600450414419017719822),(451,111834124636345461234655251),(454,2434166482744992814041768730624034),(457,183623744045070),(460,916151800548438113600867549238),(461,1117019159479083107),(464,16174973135),(467,1116992766367498270),(473,16980582433),(475,76171182108804996162568234),(479,2332724718724998253256490438705158),(480,76171514199764861501964403),(486,12470404365078758055954),(490,193140409412957761349448032266),(495,10552501493737053216794),(502,13318702360650003472390),(505,247603725516224686323537100806),(506,1040449725315334286),(513,1121496924005982254),(520,156547669236452464418905822690118446866454),(528,9187523502031762809013),(538,4868318112023456614512863277613171),(540,69823804979453883109654575),(548,1657386792527921199),(549,9298280537012527595635),(552,420),(553,2066251526631850197006),(554,103367400792108542871592982),(555,130872971697813208642543630),(557,17594266599438),(563,424),(567,3691241495),(576,517972787932479526),(581,623997044324473768516387455091),(586,1044962122311065646),(591,9187564043223227007144),(593,10551929453568162258970),(598,5050854846392788943917650935169062),(599,1787947744971800582),(608,16711393313),(618,30224916589484681816432654),(620,113652235457531251960594505),(622,69823804979453883109933103),(628,16173506591),(629,1135039055814598703),(633,1080977165501472815),(646,16710975521),(650,1823976541990764550),(651,277331515939561726010775109666),(653,1441218405239021600),(655,1693419988130136120),(656,58830449360938),(661,202317723697200),(670,63779392602162),(686,4026990624),(688,1693419988130267224),(692,1693419988130267192),(693,1711436585663037500),(694,1711436585662906428),(695,74962256072979097403523103),(696,2066251526631850164238),(705,1761313),(717,413),(718,1841990940500246534),(722,409845160357314579),(724,1751918947952836614),(735,14942272545964605792262),(736,1441220608355901472),(741,3514655),(742,3547439),(745,544997681010171936),(750,85222285762590),(751,58829979639822),(755,12765709898993713274909),(756,3547423),(757,14499591230488700059682),(761,58830448975883),(763,3186983),(764,8523413676186322133038),(766,3186987),(770,428),(773,131944684052510),(774,3186995),(779,3449143),(782,3547447),(784,80273610948638),(786,411077715827796721407849408258558233034758),(787,113254932422687),(790,3547457),(792,2028471242300489109506482273075206),(793,3318087),(794,3318099),(798,34155843964615892427595790),(804,623997044287575753677314777203),(805,3514703),(807,7637758284318683316270),(812,3514711),(813,68727060914224),(816,3514715),(817,309517351944682983435171766286),(819,9297807598024261525520),(821,9298239943588489093232),(824,136905372205213),(825,2028466281170160629202035841130502),(828,16107921520),(836,3481963),(837,202317723312173),(839,26391433527334),(841,14942074387581001416719),(845,3481969),(846,463901001410535438),(848,14351814606019314769930),(850,3449203),(851,132503030833198),(857,1035883993079472151),(859,3449191),(860,355810211233259542),(868,9150620988537844391975),(869,34760565381070958293868591),(871,72544035498868365467181078),(872,76171477301709337948520504),(874,704545),(884,8486326530504804843567),(899,1080990362124550243),(901,12214255649),(907,66528037625904),(910,1072086298937728802744458010638),(912,9298276019114752237646),(913,76171477202680174462525527),(922,1080949679992332315),(927,13825064993),(933,409845160357371918),(934,130872972157180921396854798),(955,1080943082922696719),(957,16643981345),(959,16107044897),(961,1666430276203339874),(962,3689560502618242146321),(965,62126165450784),(969,1657456611247390750),(972,12215099446),(973,16322417255883433553510406),(974,136351656050720),(975,13577938677304702402590),(976,517973337956999210),(977,1044962122311327951),(978,13651153627726985224245),(980,109407246106646),(982,1121528813870399686),(985,563016481593065532),(1009,166029410197518),(1010,12214255644),(1012,130875075059018910893596686),(1013,4026925088),(1023,827035228664883611583922954254),(1027,1666451723256750181),(1072,131949516423225),(1080,11437373169657520111647),(1086,13873068555998300373082),(1089,3481959),(1097,63779392733266),(1099,11142297321521979711530),(1100,126451958202425),(1101,1441214006924009504),(1105,11806479219253095694365),(1119,1134987379708313724),(1122,3481903),(1133,416),(1144,113643639274792352479641625),(1146,136904768463029),(1147,3758489632),(1151,138548934950973),(1152,66524144861216),(1157,63228831621150),(1167,8486484158686758821927),(1168,15435874337),(1173,1135043453391888414),(1174,3416435),(1176,136346555850807),(1178,13651153631026661179442),(1180,16643465271),(1181,100063678767134),(1183,13208332681418425950255),(1187,1277985),(1196,1657393389933256752),(1203,13691871387),(1224,6715263390866586460175),(1228,8486322008206566809616),(1262,12618090908207934595091),(1277,8855473083357954695207),(1282,14315231909132372639788),(1295,12322780866295170981919),(1296,13208413748962376736809),(1321,10551929453568162258958),(1335,262473513392650549699564290058),(1341,14315123789751940145186),(1344,14905419600110645796898),(1345,819754099772031030),(1346,62126433886240),(1364,1135026961186938955),(1372,1040455773166624934),(1380,12214550582),(1384,1117024661197946937),(1385,29922832695026112912244742),(1386,891425031574052344718489354278),(1389,127008760782983),(1391,1121528813870399654),(1395,1859699),(1399,113259361722383),(1401,1504258906229694478),(1403,12617969311018801094687),(1428,1657393389933256751),(1430,1035927977571672118),(1433,131949784834078),(1440,9187577558973266985127),(1442,13577348635934797389872),(1443,3825655838),(1445,1080977167783157775),(1447,2957639),(1449,111834124798475051578310686),(1451,1035927976699158551),(1452,16643465246),(1459,136345415245854),(1465,1010267275345448851108805279782),(1467,16173621263),(1468,487304290122605574901487157182466651111458),(1469,1015838),(1473,1135044011469701289),(1475,927841582420713487),(1477,13208386729564038815782),(1479,15053083657681976754216),(1480,1135039609061081193),(1491,9298276032309361516649),(1500,9298122849998177460310),(1521,9150404784419448447030),(1534,1121528813870096557),(1556,12027736552154121953286),(1561,1117005969499996217),(1566,108203104088588605979025455),(1572,1135039061318017102),(1573,891425033308082321392344514600),(1577,9150666051479267893455)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2546965 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x1c00581430249 0x10d41a5400b800a 0xcbc14d80710c9e 0x15dc1ad83510bf2) (w 0x494573849502ce 0xd5c15a81ab0806 0x2c00280070316 0x97c0c0815e801b)) (q (w 0x100c145800d00a6 0x62c1ab82b50356 0x360058005000e 0x193c0a280e50695) (w 0x2fc197829b00e2 0x18a434d879f0ae2 0x1344006894703ee 0x17e41a8849506b6))) (q (q (w 0xa74031812515ce 0x100c0c6820b00be 0x1c1ab82b50356 0x3600580050316) (w 0x17c229807f0c41 0x82c14e80fb0982 0x1140758403031a 0xd5c15a81ab001a)) (q (w 0x14005818b000e 0xcbc0b38108801f 0x3c4a384530bba 0xa7400680eb008a) (w 0x100c0c6820b00be 0x1c1ab82b50356 0x36002800b0316 0x63400686a7093d)))) (q (q (q (w 0xd5c15a81ab0806 0x1c005818b0516 0x2e9c61e4005800a 0x1e3e28847109e) (w 0x1d8c4fd8ad110e1 0x2d5c08e801a8017 0x225c364891f0ebe 0x231410981f303ca)) (q (w 0x201c38586d508ce 0x1446d892d0b06 0xedc2e9856e801b 0x3e0ce81690382) (w 0x59c0068ad10d9d 0x70400786d501aa 0x18c0d98005076e 0x116c0e68126801b))) (q (q (w 0xc1c0d184488023 0x67400780070a16 0x1c7416580730122 0x164168825d01e6) (w 0x220c179878b0426 0x94c0438695118a 0x34002859b08ce 0x14043856f00c6)) (q (w 0x24845a2877a801b 0x1a54002850b0426 0x2c0ce80070b36 0x185c00686d50e16) (w 0x18c23384511106 0x25644234007800a 0x244165400b907e 0x5cc44b86250366))))) (q (q (q (q (w 0xb4414f80730016 0x16418c80f30e3a 0x94c1098a850f16 0x23142cd86950c46) (w 0x2ca43de400d88ce 0x166c34a800d0f8a 0x1d845948768801b 0x166c34a800d0027)) (q (w 0x8e414f8280801b 0x96c16b8194802b 0x5400bc7071092 0x114446288830c2e) (w 0x210442a89fb08ce 0x343c4882f0f7e 0x1c2b3800500c6 0x26640c0873c801b))) (q (q (w 0x143200dc00502e6 0xa8c11e8073060e 0x540f98287026a 0x4e4079801b10e2) (w 0x1406a82130266 0x166c34a870b0daa 0x114430b8467118a 0x1a541d980130037)) (q (w 0x343bf80050b36 0x1acc22d4007800e 0xba42548306801b 0x441c380d1041e) (w 0x18142e5845b0d3a 0x114430b80150d4a 0xaac29d40138292 0xc06c854b0c1e)))) (q (q (q (w 0x16a45024003860e 0x1e84290817506f6 0x8623388c503ea 0x18142e587e30021) (w 0xa12008c467118a 0x544808a7b0d42 0x185c61987f50ee6 0x56037807708a2)) (q (w 0x15a428f835500c9 0xa9c31186b10a36 0x8e415082808047 0x6d41278410804f) (w 0x12045108067036e 0x1e5441d884f093a 0x5cc01384671106 0x55a014c4510c2e))) (q (q (w 0x30f428a8a210952 0x3440db81b5093a 0x1f8c17b8011070e 0x119c44188c508b6) (w 0x185c0b980270d4a 0x16745b9402b88a2 0xe1c06881a1036e 0x1a9422d869d05ee)) (q (w 0x220c0b984bf08a2 0x12a42b4402d88ce 0x1ac41c382a7007e 0x151c22886a50b36) (w 0xa040a5802b00e6 0x185c01482a7050a 0x2002014c17308a2 0xb437e8077075e)))))) (q (q (q (q (q (w 0x1e441cd884d0f0a 0xa62918029106e 0x151c480820f0045 0x1e044138845108e) (w 0x142cd85230052 0xae0f3825e8053 0x64288803707e5 0xbe17b87a10a42)) (q (w 0xcc4019c3ab0ea9 0x9c11e802f060e 0x5cc510893f0a76 0x1d9c3b087691216) (w 0x1d243ad875f1256 0x185c23388830052 0xa600284510d4a 0x1ecc2b5837f0c61))) (q (q (w 0xde04f879b04b2 0xdc0ba801f0901 0x172c22d81270be6 0x1a9429d86c10c0a) (w 0x119c44184d908a2 0x2e1a01bc59b0d62 0x1ef401b803b8756 0x1f1459687c317c6)) (q (w 0x1edc3dd874f0732 0x114435280290ed6 0x1160318007000a 0x354012826d0959) (w 0x5cc1408287053a 0x11e00284510c2e 0xd4c19a81a310e1 0x5cc49f84bf15aa)))) (q (q (q (w 0x1fe41d786f4809b 0xb2029c07700d2 0x23143f18011093a 0xebc37b401188ce) (w 0x19fc320804d093a 0x52c11e86930b3a 0x148c1d0831f008e 0x185c23388830ace)) (q (w 0x1bc03b807308a2 0xba016c00500d2 0x26c12b8199060e 0x66c05b8285050e) (w 0x127461e848106a6 0x1fec40187f50ee6 0x1cc03b806f005a 0x159c29181730022))) (q (q (w 0x114430b84671106 0x14c006802f800a 0xe32017c005005e 0x1a7417b81a1036a) (w 0xd4c3d28b77008f 0x1da44858c3d127e 0x1d243ad875f0ec2 0x114444186a5005e)) (q (w 0x18c291800508ce 0xbe00380450ace 0x9642b6844d1591 0x5bc2a7853b1126) (w 0x166c36087b70396 0x1c72029c4510d4a 0x1dac5418b830416 0x16745c740558f6e))))) (q (q (q (q (w 0x4d400f83530342 0x15202bc48105d2 0xe1c2f9805700a6 0x159c291845b024e) (w 0x172c12987c50ed6 0x1a9423388c50c0a 0x1ef459687bb08a2 0x2e1c1d7899080a7)) (q (w 0x114017874f00a6 0xbe003800500c6 0x2b52022c3010d39 0x24c424e82a70332) (w 0x19fc313802d0a46 0x8f402280770d26 0x5cc14282870296 0x220c36a870b01aa))) (q (q (w 0x14228861708ce 0xb601780071242 0x103c183836100cd 0x288449d8285019e) (w 0x220c3ad8749004e 0xccc228861708ce 0xca013c1730902 0xb43af87610d96)) (q (w 0x1401786d50e16 0xf542084007800e 0x6dc0a484d7031e 0x220c61e83530952) (w 0xb60b9848108ce 0x3e0ce800f0ade 0x73c016806f14dd 0xa8c0f9801301e6)))) (q (q (q (w 0x84c542889b00b2 0x23142cd86950c46 0x2152009c17308ce 0x4c3c4882f002e) (w 0x5cc031800f0ace 0x119c44188c504aa 0x84c031800a801f 0x166c34a800f1082)) (q (w 0xa1c04c853e8017 0x1a7400c8307047a 0x30f426b821303e6 0x1d8c3b0890b02e6) (w 0x954005875b0ebe 0x185c2338883118a 0x1f12005c4510d4a 0x1efc3de80631652))) (q (q (w 0x142cd86950016 0x5cc347400b800e 0x119c46281e4801f 0x5e065808c8027) (w 0x23da016cb4711ed 0x5c349402f8646 0xbc540800d03e2 0x114430b800704aa)) (q (w 0x1d7c4138781000a 0x6ec0e781f8801b 0x1904340804d093a 0x1dc257859d0bfe) (w 0x5cc291801700e6 0xb401a81490ace 0x166c311800f0d3a 0x114430b84671106))))))) (q (q (q (q (q (q (w 0x2c0148005001a 0x2b4c5c884be805f 0x1cc037820f041a 0x9540b280170022) (w 0x185c23388830a46 0x46105817308a2 0x242c107820d16f1 0xbc00887490eb6)) (q (w 0x1c12a80290ace 0x119c441800b0a46 0x18c002800d02e6 0x6d41c3816e801b) (w 0x4c09a845b036e 0x11443528467118a 0x15c106816e8023 0x1dac29182550ace))) (q (q (w 0x2f8c01b40138f6e 0x17cc00987c30732 0x116c0938011070e 0x172c12a87c50076) (w 0x1a9423388c50c0a 0x1eec3db876b08a2 0x18c3de8b2d0e9e 0x1c002800b001a)) (q (w 0x11541d586268017 0x1b5406a8921038e 0x97a006c6050cb2 0x8dc268876711ea) (w 0x2d4c61e8027038a 0x1d7c3b0890b0262 0x220c3528167001a 0x594002846708a2)))) (q (q (q (w 0x1c2c36a8583000e 0xc04438400d8016 0x36031800c8023 0x672009c9210015) (w 0x1cc00d82a3060e 0x185c12a8871002e 0x5cc00386d508a2 0x1c2c009869d001e)) (q (w 0x166c34a80f30016 0xfca00bc005001a 0x96c00c84d7047a 0x5c3b0879f16a6) (w 0xd40b3877f100e 0x954007869d0292 0x119c462859b0d2a 0x1c2c00684510d4a))) (q (q (w 0x1c00585830daa 0x1b52003c013000a 0x114430b870b0022 0x4c0b980070c16) (w 0x14006800b0e16 0x151c011400780c6 0x1bc401f86fc8017 0x1892006c0690dbe)) (q (w 0x3e18c829f04fa 0x4600380eb0175 0x288429d823d060d 0x1e9417b80470a8e) (w 0x12041a984510d4a 0x119c4418c3d02e6 0xe741c089668027 0x24ec00f8284802f))))) (q (q (q (q (w 0x1d2430b80470026 0x114435287a50eb6 0x30f40b9848106a6 0xb2009c4671106) (w 0x1d541c7850703de 0x148c009805f002e 0x119c3b4890b0d12 0x5cc3b08481064a)) (q (w 0x2ca43b140138ebe 0x443b087690026 0x142cd8695000e 0x7bc295401180c6) (w 0x1a543df83b70a16 0xebc3e287bd0b36 0x49c37287b100c6 0x443a782e705f2))) (q (q (w 0x1c07582530bd2 0x3c5424007800a 0x1fd43fe84f31136 0x2fc065802507ea) (w 0x1cc02f80b70946 0x17a42cd862300ee 0x3e12985cd00b2 0x55a008c03d18a5)) (q (w 0x7c448040138d16 0x5603b8801002a 0x10e200bc1f10509 0x46002801115b6) (w 0x2bda00cc04b0049 0x1a4c1e489dd1852 0x16407980130c66 0xa7c32c85cd0d2a)))) (q (q (q (w 0x1814129859b0546 0x1cc109878b150a 0x1e7430e80168027 0x2a00bc93904a6) (w 0x1d6c3a483a7041e 0x1c0a005c7670b36 0x46c012401b8192 0x31430285cb14a6)) (q (w 0x312403c402388b6 0x8c03b8b4b004f 0xe4a011c00500c6 0xc1c0fa40299552) (w 0x54237845a805b 0x18c0038023034a 0x1e200ac00515ce 0x14011c7631666))) (q (q (w 0xbe00a80630ed2 0xbc29181a50015 0x145738007096e 0x2e00a80630ed2) (w 0x5657380110031 0x4e002838b0025 0x207c0c883c50f51 0x4c3bb8679068e)) (q (w 0x4400780250242 0x1400a805f15ce 0x3e003800b096e 0x2ae43d181a909b9) (w 0x69400b845a8023 0x9406a8063001e 0x1c0058ae70022 0x6c3b3400f800a)))))) (q (q (q (q (q (w 0x3c01187688027 0x4a00ac00500c6 0x443ab8015034a 0x14005800f15ce) (w 0x1f92003c063000e 0x1f140b387b50cc6 0x145c387bd0f62 0x2e03180070e9e)) (q (w 0x18b43cc88a30e59 0x1f1400287bf04a6 0x2c1d5800700c6 0xadc0c38356800f) (w 0x94c22b86b88017 0x46109800f80ee 0x214c40f85c10ce5 0x9040c784eb01a6))) (q (q (w 0x164316800f0d72 0x1d32009c2530b9a 0x1a00ac5e9009e 0x18c01380050022) (w 0x60439a4011800a 0x140f582f9002f 0x663fe8789105e 0x109c21688610da1)) (q (w 0x59c009401b90a6 0x24d41de801b101e 0x170453d860d047e 0x2fc04a806310aa) (w 0x116c17c862d0d4a 0x214c129845109aa 0x20bc00282770032 0x224a009c7fd0f12)))) (q (q (q (w 0x19ac42a8019806e 0xbe400b885300c6 0x4c383884103d6 0x1e245a587fd1092) (w 0x1c13b8011105e 0x196c3b44011800a 0x604028401380c6 0x1b745ac800500c6)) (q (w 0x18b42e6869500da 0x94c2cd878b0c96 0x1d543b187610c0a 0x181a008c0050022) (w 0x97c09a80eb0436 0x82c11681db15de 0x2ff4146828906ca 0x5b4210849f0896))) (q (q (w 0x2b7c00587ad0916 0x1c573806309ca 0x15a005c0050022 0x12742f9802103da) (w 0x94c2e687e3012a 0x17dc0be802c8037 0xcd2011c20f14f6 0x2e2c56a8353169e)) (q (w 0x127403981f10902 0xa6c2a78782804b 0x17cc02b816d02de 0x116c09380bf012a) (w 0x1274106820f004a 0x94c2e686050b96 0x9622886a50d6e 0x17ac1ab867d1895))))) (q (q (q (q (w 0xb6416a829d0332 0x1adc2b387eb11ee 0x59c40d402788a2 0x1bd40c0873d0cc6) (w 0x1403b8847107e 0x11040bd8428805b 0x192c579880c805f 0xce00280770c0a)) (q (w 0x7b42ae85950f41 0xa6c14e82370a76 0x17cc02b816d06ae 0xbc019849d0036) (w 0x83410887e3005a 0x173435280bf012a 0x114435c82f9001e 0x148c03b856704a6))) (q (q (w 0xfb41ef402d800a 0xe1403981f115aa 0x83c0128733080e 0x1adc37580270302) (w 0x11443c2849d0b96 0x1dcc3fd88030c0a 0x18c01687f90fea 0x1c00285670016)) (q (w 0x4aa005c0110a46 0x2a0453d85150bee 0xa2016c7e3041e 0x13fc29d402980ee) (w 0x7411f8a1f03ea 0x29ec011860d003e 0x8e0dd81f4803f 0xb42fe8001003a)))) (q (q (q (w 0x6106809514f6 0x204c3a580ab0e89 0x2c39188230dfa 0x18143258028803b) (w 0xa6031800502ce 0x63f1882b0001 0x1a94302864b003d 0x94c2e687e308a2)) (q (w 0xbfc2b4401f80ee 0x400f84a9022a 0x7401485c10a8e 0x1ac436080950422) (w 0xbe4007862d0b9a 0x9dc129859b0d72 0x1403b8063096e 0x24d2000c00702ce))) (q (q (w 0x1cc01f809d0136 0x114435280b708b6 0x25c04c853c801f 0xa6039803e803b) (w 0x1dcc3c283b90dd5 0x4400280010fea 0x1c74106801a8003 0x1ae441b884d108a)) (q (w 0x173403b87e305f2 0xcc4001402d84a6 0x840f684810092 0x1274106820f0be6) (w 0x211c41d884f0e3a 0x1f8c04a802d00c6 0x9dc03b86b905f2 0x94c2e6862d0a46)))))))) (q (q (q (q (q (q (w 0xe00284510d4a 0x1c00180631005 0xe00580010022 0xc541f48517033d) (w 0x183411f8935079a 0x83c5408a7b0c6a 0x17343f1871d041a 0x8a010c62d0b82)) (q (w 0x83453d816f0bfa 0x8e2e687e30e3a 0x14ec20584bb0ac1 0x840fa823f126a) (w 0x29ec07a80390c1a 0x172c093871d0046 0x166c35885cd0c0a 0x18b42e084510d4a))) (q (q (w 0x86007801d04a6 0x184429d827b0ab9 0x5bc28a854f05aa 0x17cc106805702ea) (w 0x2134422839b0e3a 0x1f8c22886a5106e 0x25412985cd00ee 0x1c72011c6b905f2)) (q (w 0x1f8c413883f003e 0x25412985cd00ee 0x6200fc6b905f2 0x17343f18021093a) (w 0x1e6a00cc54704a6 0x51c5c585f302ea 0x6425484a71056 0x8c2a385c1003e)))) (q (q (q (w 0x1ae417c87e3012a 0x94c2e6862d00ee 0x7e22886a50d6e 0x64007801d0051) (w 0x1fd43b988010e42 0xc2c8801f0ff2 0x9dc002800b0002 0x60088523000e)) (q (w 0x1d843ac8b770bbd 0x43aa801102ce 0x16542ae4001800a 0x7b41ab87a1053a) (w 0x17ac33e8ad502da 0x114435b85670a9e 0xe013820f041a 0x84c420801b1091))) (q (q (w 0x116c0938015041a 0x18142e582530ace 0x3b400e80b68017 0x65c0e7862505ba) (w 0x2d040c981f30a8a 0xa7412e835702da 0x1643c58a850426 0x20ba008c2530b9a)) (q (w 0x6625484ab0892 0x49c31e80170fd1 0x173402c86050b96 0x166c34a801904a6) (w 0x3342d24017800a 0x13ec0208209104a 0x6cc170852b117e 0xb441ab816d03e6))))) (q (q (q (q (w 0x1e2c542829d04ba 0x215442784eb102a 0x1a54004856704ee 0x16422886a50b36) (w 0x23fa00fc2530b9a 0x2a14109895904fe 0x86002859b0d2a 0xf140c085e70e81)) (q (w 0x8437c880f103e 0x17c01e801f02ce 0x16400c8785002e 0x17343028661000a) (w 0x5e2cd869504a6 0x6cc1e082890055 0x540fa80eb0416 0x5b427285cd024e))) (q (q (w 0x5c5bb8ae715be 0x18142e58253000a 0x5e03180070002 0x1c1c37480030f05) (w 0x18f405f88491082 0x1144352845b0016 0x6412985cd00b2 0x2152005c59b0d2a)) (q (w 0x166c34a80190022 0x46004800b00e6 0xd5c0c981610c91 0x7e002878b053a) (w 0x1e84195850f077d 0x7bc01288930902 0x1c1c013800303e2 0x4400f88491082)))) (q (q (q (w 0x64005806f00e6 0x159c1c5800500b2 0x1a5412985cd0012 0x6c42340038b36) (w 0x9438d400b909e 0x145406980c30e32 0x157400582d51502 0x51c0188357053a)) (q (w 0x2e0c11b83790326 0x254105820d0dd2 0x49c3f18015017e 0x172c2b3800508b6) (w 0x1a9412985cd0c0a 0xc5bb852308a2 0xe2c0028063002e 0xe00380010012))) (q (q (w 0x55c15682630ab9 0x83410780d30b7e 0x1354429880f103e 0x49c0b388070c7a) (w 0x1a9430285cb08b6 0x94c2e6805908a2 0x7401f4009800a 0x204c40a8bb9001e)) (q (w 0xeb4063400b80e6 0x1e2c542825d0f36 0x2774039806f04ee 0x181432c8153064a) (w 0x201c03480630016 0x2422886a502ce 0x314c12985cd00b2 0x2152007c00515ce)))))) (q (q (q (q (w 0x27740078853007e 0x18c0058153064a 0x240398167100e 0x19642e686a500b2) (w 0x314c302825308a2 0x1c000800515ce 0x226442240078006 0x2e38b885a8013)) (q (w 0x1bbc333801d0b49 0x2c1d6800d0dfa 0x84c03980630012 0x643c2863d0f16) (w 0x1402c859b0d2a 0x2612985cd02ce 0x1e1400483ad0df1 0x1642cd86950032))) (q (q (w 0x1c12985cd000a 0x41d580010006 0x1d8c10980128007 0xeac00280030ec2) (w 0x2ca428640018002 0x1a543bf83b301ce 0xe00280010b36 0x160c43e830d0e35)) (q (w 0x1c8c19085470daa 0x4dc36a859b0d62 0x140b3800300c6 0x13a4000873f0002) (w 0xe00080430002 0x1e4a003c36116f5 0x251c0c08aef0ffe 0x1734302864b0426)))) (q (q (w 0x1d8c2cd869504a6 0xc3aa8001000a 0x1c0c5ac88f0800b 0x1403187690ece) (w 0x1b54001859b0d62 0x1600080430002 0x1d8c0eb84c1128d 0x143af80010daa)) (q (w 0x2d9c00340058006 0x251c338876716b2 0x436a812d000a 0x1250006) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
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
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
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
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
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
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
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
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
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
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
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
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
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
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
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
  intro h29 h32 h55 h59 h61 h76 h79 h95 h96 h97 h104 h112 h117 h125 h128
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u40 := (R u104 Z2011 104)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2546965 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4112,(R u1 Z8 1),(R u1 Z8 1)⟩,(R Z1176 u95 95),(R u98 Z2160 98),Z3524⟩,⟨Z336,(R Z1363 u59 59),Z2374,Z3800⟩,⟨Z653,(R u32 Z1623 32),(R (R Z2721 u55 55) u61 61),(R Z3918 u76 76)⟩,⟨Z949,(R u104 (R u98 Z1932 98) 104),(R (R Z3122 u123 123) u128 128),Z4005⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4130,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1205,Z2205,Z3613⟩,⟨(R u65 Z434 65),Z1398,Z2512,Z3833⟩,⟨Z735,(R u98 Z1742 98),(R Z2804 u117 117),(R Z3938 u76 76)⟩,⟨(R u18 Z983 18),(R u104 Z2040 104),(R u63 Z3235 63),Z4027⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4154,(R u65 Z226 65),(R u65 Z226 65)⟩,(R Z1260 u29 29),(R u112 Z2255 112),Z3651⟩,⟨Z513,(R (R Z1446 u76 76) u96 96),(R (R Z2619 u55 55) u59 59),Z3873⟩,⟨(R u32 Z794 32),Z1781,(R u125 Z2957 125),Z3957⟩,⟨Z1057,Z2070,Z3325,Z4047⟩⟩,⟨⟨Z302,(R u18 Z1305 18),(R Z2324 u111 111),Z3739⟩,⟨(R (R Z560 u76 76) u79 79),Z1534,Z2670,Z3899⟩,⟨(R u82 Z907 82),(R u98 Z1839 98),Z3012,(R (R Z3976 u79 79) u117 117)⟩,⟨(R u82 Z1114 82),(R Z2114 u97 97),Z3462,Z4083⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4117,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z1181 u95 95) u119 119),Z2171,Z3543⟩,⟨(R Z348 u79 79),Z1369,(R u63 Z2396 63),Z3806⟩,⟨(R Z666 u79 79),(R u32 Z1631 32),Z2753,(R Z3922 u76 76)⟩,⟨Z960,(R u98 Z1949 98),(R u127 (R u125 Z3162 125) 127),Z4009⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4142,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1215,(R (R Z2221 u111 111) u123 123),Z3617⟩,⟨(R u65 Z446 65),Z1404,(R u34 (R u18 Z2557 18) 34),Z3847⟩,⟨Z749,Z1752,(R Z2881 u55 55),Z3942⟩,⟨(R u82 Z1000 82),(R u104 Z2044 104),(R u63 Z3265 63),Z4031⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4158 u117 117),(R u65 Z233 65),(R u65 Z233 65)⟩,Z1267,Z2276,Z3684⟩,⟨Z522,(R u125 Z1491 125),(R (R Z2642 u119 119) u123 123),Z3879⟩,⟨(R u18 (R u1 Z836 1) 18),Z1792,Z2968,(R Z3961 u79 79)⟩,⟨(R Z1075 u117 117),Z2080,Z3335,(R Z4053 u29 29)⟩⟩,⟨⟨Z308,(R u82 Z1325 82),Z2339,Z3765⟩,⟨Z590,Z1546,Z2680,Z3904⟩,⟨(R u82 Z914 82),Z1866,Z3091,(R Z3980 u79 79)⟩,⟨Z1126,(R u34 Z2122 34),Z3467,Z4095⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4121,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u32 Z1190 32),Z2181,Z3560⟩,⟨Z406,(R Z1388 u95 95),(R u63 Z2402 63),Z3817⟩,⟨Z718,(R u34 (R u1 Z1668 1) 34),Z2762,(R Z3928 u76 76)⟩,⟨Z964,(R (R Z1979 u40 40) u55 55),Z3177,Z4013⟩⟩,⟨⟨⟨Z194,Z4146,Z194,Z194⟩,(R Z1232 u96 96),Z2227,Z3632⟩,⟨(R u65 Z452 65),(R u32 Z1412 32),(R u98 (R u82 Z2583 82) 98),Z3858⟩,⟨Z779,Z1765,(R u104 Z2904 104),Z3947⟩,⟨(R u82 Z1011 82),(R u112 (R u104 Z2051 104) 112),(R u63 (R u32 Z3271 32) 63),Z4038⟩⟩,⟨⟨⟨Z244,Z4162,Z244,Z244⟩,Z1285,Z2294,Z3716⟩,⟨Z529,Z1500,Z2647,Z3883⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1801 34),Z2989,(R (R Z3965 u29 29) u79 79)⟩,⟨(R u18 Z1082 18),Z2089,Z3385,(R Z4058 u29 29)⟩⟩,⟨⟨Z315,(R u82 Z1332 82),(R u112 Z2359 112),Z3786⟩,⟨Z622,(R u63 (R u32 Z1560 32) 63),Z2691,Z3910⟩,⟨Z926,Z1880,(R Z3096 u59 59),(R Z3986 u29 29)⟩,⟨Z1135,(R u34 Z2134 34),Z3493,Z4103⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4126,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u32 Z1197 32),(R Z2195 u59 59),Z3577⟩,⟨(R u1 Z421 1),(R (R Z1392 u95 95) u123 123),(R (R u112 (R Z2484 u111 111) 112) u128 128),Z3828⟩,⟨Z722,(R u98 Z1735 98),Z2779,(R Z3934 u76 76)⟩,⟨(R u18 Z972 18),(R u104 Z1985 104),(R Z3199 u61 61),(R Z4018 u29 29)⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4150,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1239,Z2243,Z3641⟩,⟨Z504,(R (R Z1441 u76 76) u96 96),Z2597,Z3862⟩,⟨(R u32 Z785 32),Z1770,(R (R Z2933 u59 59) u61 61),Z3953⟩,⟨(R Z1044 u29 29),(R u112 (R u104 Z2057 104) 112),Z3319,Z4043⟩⟩,⟨⟨⟨Z287,Z4166,Z287,Z287⟩,(R u18 Z1293 18),(R Z2302 u61 61),Z3722⟩,⟨Z536,(R u32 Z1515 32),Z2655,(R Z3895 u76 76)⟩,⟨(R u82 Z901 82),(R u98 Z1827 98),Z2995,(R Z3971 u79 79)⟩,⟨(R u18 Z1094 18),Z2102,Z3445,(R Z4062 u29 29)⟩⟩,⟨⟨Z323,Z1343,(R u112 Z2368 112),Z3792⟩,⟨(R Z643 u29 29),(R u63 Z1572 63),Z2699,Z3914⟩,⟨Z938,(R u34 Z1910 34),(R (R Z3118 u123 123) u128 128),Z3996⟩,⟨(R Z1155 u55 55),(R u98 Z2152 98),Z3500,Z4108⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4113,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R (R Z1177 u95 95) u119 119),(R u98 Z2161 98),Z3525⟩,⟨Z342,(R Z1364 u59 59),Z2375,Z3801⟩,⟨Z654,(R u32 Z1628 32),(R (R Z2722 u55 55) u61 61),(R (R Z3919 u76 76) u79 79)⟩,⟨Z950,(R u104 (R u98 Z1942 98) 104),(R u127 (R u125 Z3151 125) 127),Z4006⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4131,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1211,Z2211,Z3614⟩,⟨(R u65 Z440 65),(R u32 Z1399 32),(R (R Z2539 u97 97) u117 117),Z3835⟩,⟨Z745,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2859,(R Z3939 u76 76)⟩,⟨(R u18 Z985 18),(R u104 Z2041 104),(R u63 Z3236 63),Z4028⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4155,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1262,Z2257,Z3680⟩,⟨Z517,(R u125 Z1480 125),(R (R Z2620 u55 55) u59 59),Z3874⟩,⟨(R u112 Z818 112),Z1789,Z2958,Z3958⟩,⟨Z1063,Z2074,Z3327,Z4048⟩⟩,⟨⟨Z304,(R u18 Z1306 18),Z2329,Z3741⟩,⟨(R (R Z561 u76 76) u79 79),Z1535,Z2673,Z3900⟩,⟨(R u82 Z909 82),Z1852,Z3015,(R Z3977 u79 79)⟩,⟨(R u82 Z1115 82),(R Z2115 u97 97),Z3463,Z4088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4118,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1182,Z2174,Z3546⟩,⟨(R u104 Z383 104),Z1370,(R u63 Z2398 63),Z3808⟩,⟨Z671,(R u32 Z1632 32),Z2755,(R Z3923 u76 76)⟩,⟨Z961,Z1958,(R u127 (R u125 Z3163 125) 127),Z4010⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4143 u117 117),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1218,(R (R Z2222 u111 111) u123 123),Z3618⟩,⟨(R u65 Z447 65),(R u32 Z1406 32),(R u34 (R u18 Z2560 18) 34),Z3848⟩,⟨Z750,Z1754,(R (R Z2883 u40 40) u55 55),Z3943⟩,⟨(R u82 Z1007 82),(R u112 (R u104 Z2045 104) 112),(R u63 Z3266 63),Z4032⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4159 u117 117),(R u65 Z237 65),(R u65 Z237 65)⟩,Z1273,Z2281,Z3686⟩,⟨Z524,(R u125 Z1492 125),(R Z2643 u119 119),Z3880⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z1794 u97 97),Z2969,(R Z3962 u79 79)⟩,⟨Z1076,Z2083,Z3337,(R Z4054 u29 29)⟩⟩,⟨⟨Z309,(R u82 Z1328 82),(R u112 Z2356 112),Z3773⟩,⟨Z618,(R Z1549 u96 96),Z2681,Z3906⟩,⟨(R u82 (R Z916 u66 66) 82),Z1867,(R Z3092 u59 59),Z3983⟩,⟨Z1129,(R u34 Z2125 34),Z3488,Z4097⟩⟩⟩,⟨⟨⟨⟨Z88,Z4122,Z88,Z88⟩,(R u32 Z1191 32),Z2185,Z3561⟩,⟨(R u1 Z411 1),(R (R Z1389 u95 95) u123 123),(R u112 (R u104 Z2472 104) 112),Z3823⟩,⟨Z719,(R u34 (R u1 Z1669 1) 34),Z2767,(R Z3929 u76 76)⟩,⟨Z966,(R (R Z1982 u40 40) u55 55),Z3194,Z4014⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4147,(R u1 Z205 1),(R u1 Z205 1)⟩,(R Z1233 u96 96),Z2232,Z3633⟩,⟨Z455,(R u32 Z1413 32),(R u98 (R u82 Z2586 82) 98),Z3859⟩,⟨(R u32 Z780 32),Z1766,(R (R Z2907 u119 119) u128 128),Z3949⟩,⟨Z1023,(R u112 (R u104 Z2052 104) 112),(R u63 (R u32 Z3273 32) 63),Z4039⟩⟩,⟨⟨⟨Z275,Z4163,Z275,Z275⟩,Z1286,(R Z2297 u61 61),Z3718⟩,⟨Z530,(R u32 Z1512 32),Z2652,Z3884⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1802 34),Z2991,(R Z3967 u79 79)⟩,⟨(R u18 Z1083 18),Z2091,Z3424,(R Z4059 u29 29)⟩⟩,⟨⟨Z317,(R u82 Z1334 82),Z2362,Z3787⟩,⟨Z631,(R u63 (R u32 Z1562 32) 63),Z2693,Z3911⟩,⟨Z935,Z1882,Z3111,Z3993⟩,⟨(R Z1151 u55 55),(R u98 Z2145 98),Z3495,Z4104⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4127,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u32 Z1199 32),(R Z2196 u59 59),Z3578⟩,⟨(R u1 Z423 1),(R (R Z1393 u95 95) u123 123),Z2488,Z3829⟩,⟨Z723,(R u98 Z1736 98),Z2794,(R (R Z3935 u76 76) u117 117)⟩,⟨(R u18 Z974 18),(R u104 Z1991 104),(R Z3200 u61 61),Z4022⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4151,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1245,(R u112 Z2250 112),Z3642⟩,⟨(R (R Z509 u66 66) u76 76),(R (R Z1443 u76 76) u96 96),Z2598,Z3864⟩,⟨Z788,Z1777,(R (R Z2934 u59 59) u61 61),Z3954⟩,⟨(R Z1048 u29 29),(R u104 Z2060 104),Z3321,Z4044⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4167,(R Z295 u66 66),(R Z295 u66 66)⟩,(R u18 Z1297 18),(R u125 Z2308 125),Z3724⟩,⟨Z554,(R u32 Z1516 32),Z2656,Z3896⟩,⟨(R u82 Z902 82),(R u98 Z1828 98),Z3003,(R Z3973 u79 79)⟩,⟨(R u82 Z1103 82),Z2103,Z3447,(R Z4063 u29 29)⟩⟩,⟨⟨Z329,Z1344,(R u112 Z2369 112),Z3793⟩,⟨Z650,(R u63 Z1573 63),Z2707,Z3915⟩,⟨Z940,(R u34 Z1911 34),(R (R Z3119 u123 123) u128 128),Z3997⟩,⟨Z1156,(R u98 Z2154 98),Z3505,(R Z4109 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4114,(R u65 Z24 65),(R u65 Z24 65)⟩,(R (R Z1179 u95 95) u119 119),(R u98 Z2163 98),Z3540⟩,⟨Z345,(R Z1366 u59 59),Z2380,Z3803⟩,⟨Z663,(R u32 Z1629 32),(R (R Z2724 u55 55) u61 61),(R Z3920 u76 76)⟩,⟨Z951,(R u104 (R u98 Z1943 98) 104),(R u127 (R u125 Z3153 125) 127),(R Z4007 u117 117)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4132,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1212,(R (R Z2217 u111 111) u123 123),Z3615⟩,⟨(R u65 Z441 65),(R u32 Z1400 32),Z2541,Z3837⟩,⟨Z747,Z1746,Z2872,(R Z3940 u79 79)⟩,⟨(R u82 Z997 82),(R u112 (R u104 Z2042 104) 112),(R u63 Z3246 63),(R Z4029 u117 117)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4156,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1264,(R u112 Z2261 112),Z3682⟩,⟨Z518,(R u125 Z1482 125),Z2630,Z3875⟩,⟨(R (R (R Z824 u76 76) u79 79) u96 96),Z1790,Z2965,Z3959⟩,⟨(R Z1072 u117 117),Z2076,Z3328,Z4049⟩⟩,⟨⟨Z305,(R u82 Z1316 82),Z2335,Z3756⟩,⟨(R (R Z563 u76 76) u79 79),Z1536,Z2678,Z3901⟩,⟨(R u82 Z910 82),Z1854,Z3016,(R Z3978 u79 79)⟩,⟨(R u82 Z1119 82),Z2117,Z3464,Z4091⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4119 u117 117),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u32 Z1184 32),Z2175,Z3553⟩,⟨(R u104 Z395 104),Z1375,(R u63 Z2399 63),Z3810⟩,⟨Z694,(R u34 (R u1 Z1663 1) 34),Z2757,(R (R Z3924 u29 29) u76 76)⟩,⟨Z962,Z1969,(R u127 (R u125 Z3166 125) 127),Z4011⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4144 u117 117),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1224,Z2223,Z3619⟩,⟨(R u65 Z449 65),(R u32 Z1407 32),(R u34 (R u18 Z2561 18) 34),Z3849⟩,⟨Z777,Z1763,(R (R Z2884 u40 40) u55 55),Z3944⟩,⟨(R u82 Z1009 82),(R u112 (R u104 Z2046 104) 112),(R u63 (R u32 Z3268 32) 63),Z4033⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4160 u117 117),(R u65 Z238 65),(R u65 Z238 65)⟩,Z1274,Z2283,Z3704⟩,⟨Z525,(R u125 Z1493 125),(R (R Z2645 u119 119) u123 123),Z3881⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z1795 u97 97),Z2971,(R Z3963 u79 79)⟩,⟨(R u18 Z1077 18),Z2086,Z3339,(R Z4055 u29 29)⟩⟩,⟨⟨Z310,(R u82 Z1329 82),(R u112 Z2357 112),Z3774⟩,⟨Z619,(R Z1550 u96 96),Z2682,Z3907⟩,⟨Z917,Z1868,(R Z3093 u59 59),Z3984⟩,⟨Z1130,(R u34 Z2126 34),Z3489,Z4099⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4123,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1192,(R Z2191 u59 59),Z3572⟩,⟨(R u1 Z417 1),(R (R Z1390 u95 95) u123 123),(R u112 (R u104 Z2476 104) 112),Z3826⟩,⟨Z720,(R u34 Z1723 34),Z2768,(R Z3930 u76 76)⟩,⟨Z967,(R (R Z1983 u40 40) u55 55),Z3195,Z4015⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4148,(R u1 Z206 1),(R u1 Z206 1)⟩,(R Z1234 u96 96),Z2233,Z3635⟩,⟨Z491,Z1424,(R u98 (R u82 Z2587 82) 98),Z3860⟩,⟨Z782,Z1768,Z2912,Z3950⟩,⟨Z1027,(R u112 (R u104 Z2054 104) 112),Z3317,Z4040⟩⟩,⟨⟨⟨Z281,Z4164,Z281,Z281⟩,Z1288,(R Z2299 u61 61),Z3719⟩,⟨Z531,(R u32 Z1513 32),Z2653,Z3885⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1813 34),Z2992,(R Z3969 u79 79)⟩,⟨(R u18 Z1087 18),Z2093,Z3437,(R (R Z4060 u29 29) u117 117)⟩⟩,⟨⟨Z318,Z1337,Z2364,Z3789⟩,⟨Z633,(R u63 (R u32 Z1563 32) 63),Z2696,Z3912⟩,⟨Z936,Z1893,Z3113,Z3994⟩,⟨(R Z1153 u55 55),(R u98 Z2148 98),Z3496,Z4106⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R Z4128 u117 117),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u32 Z1200 32),Z2198,Z3579⟩,⟨(R u1 Z424 1),Z1394,Z2499,Z3830⟩,⟨Z726,(R u98 Z1737 98),(R Z2800 u117 117),(R Z3936 u76 76)⟩,⟨(R u18 Z981 18),(R (R Z2010 u111 111) u119 119),(R Z3201 u61 61),Z4023⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4152,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1251,Z2252,Z3644⟩,⟨(R (R Z511 u66 66) u76 76),(R Z1444 u76 76),(R (R Z2615 u55 55) u59 59),Z3866⟩,⟨(R u32 Z789 32),Z1778,(R (R Z2935 u59 59) u61 61),Z3955⟩,⟨Z1051,Z2064,Z3323,(R Z4045 u117 117)⟩⟩,⟨⟨(R Z296 u66 66),(R u18 Z1299 18),(R u125 Z2319 125),Z3733⟩,⟨Z558,(R Z1525 u29 29),Z2664,(R Z3897 u79 79)⟩,⟨(R u82 Z903 82),(R u104 (R u98 Z1836 98) 104),Z3004,(R Z3974 u79 79)⟩,⟨(R u82 Z1107 82),(R Z2111 u97 97),Z3458,(R Z4064 u29 29)⟩⟩,⟨⟨Z330,Z1349,(R u112 Z2370 112),Z3794⟩,⟨Z651,(R u32 Z1611 32),Z2710,Z3916⟩,⟨Z941,(R u34 Z1912 34),(R (R Z3120 u123 123) u128 128),Z3998⟩,⟨Z1161,(R u98 Z2157 98),Z3517,Z4110⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4116,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z1180 u95 95) u119 119),Z2170,Z3542⟩,⟨(R Z347 u79 79),(R Z1367 u59 59),(R u63 Z2394 63),Z3805⟩,⟨Z664,(R u32 Z1630 32),(R (R Z2726 u55 55) u61 61),(R Z3921 u76 76)⟩,⟨Z952,(R u104 (R u98 Z1944 98) 104),(R u127 (R u125 Z3154 125) 127),(R Z4008 u117 117)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4141,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1214,(R (R Z2219 u111 111) u123 123),Z3616⟩,⟨(R u65 Z443 65),(R u32 Z1401 32),(R u34 (R u18 Z2551 18) 34),Z3839⟩,⟨Z748,Z1751,(R (R Z2880 u40 40) u55 55),Z3941⟩,⟨(R u82 Z998 82),(R u104 Z2043 104),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),Z4030⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4157,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1265,(R u112 Z2266 112),Z3683⟩,⟨Z519,(R u125 Z1483 125),(R (R Z2641 u119 119) u123 123),Z3876⟩,⟨(R u18 (R u1 Z833 1) 18),Z1791,Z2966,Z3960⟩,⟨(R Z1074 u117 117),Z2077,Z3333,(R Z4051 u29 29)⟩⟩,⟨⟨Z307,(R u82 Z1323 82),Z2337,Z3763⟩,⟨Z588,Z1545,Z2679,(R Z3902 u29 29)⟩,⟨(R u82 Z912 82),Z1860,Z3071,(R Z3979 u79 79)⟩,⟨(R u82 Z1120 82),(R u34 Z2119 34),Z3465,(R Z4093 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4120,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u32 Z1187 32),Z2179,Z3559⟩,⟨(R u104 Z399 104),Z1381,(R u63 Z2401 63),Z3813⟩,⟨Z695,(R u34 (R u1 Z1666 1) 34),Z2761,(R Z3926 u76 76)⟩,⟨Z963,Z1971,(R u125 (R Z3175 u117 117) 125),Z4012⟩⟩,⟨⟨⟨Z139,Z4145,Z139,Z139⟩,(R Z1229 u96 96),Z2226,Z3620⟩,⟨(R u65 Z450 65),(R u32 Z1411 32),(R u98 (R u82 Z2577 82) 98),Z3854⟩,⟨Z778,Z1764,(R u104 Z2897 104),(R Z3945 u29 29)⟩,⟨(R u82 Z1010 82),(R u104 Z2047 104),(R u63 Z3269 63),(R Z4034 u29 29)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4161 u117 117),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1277,Z2285,Z3706⟩,⟨Z528,(R Z1494 u95 95),(R (R Z2646 u119 119) u123 123),Z3882⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z1796 u97 97),Z2972,(R Z3964 u79 79)⟩,⟨(R u18 Z1081 18),Z2088,Z3341,(R Z4057 u29 29)⟩⟩,⟨⟨Z314,(R u82 Z1331 82),(R u112 Z2358 112),Z3784⟩,⟨Z620,(R Z1552 u96 96),Z2690,Z3908⟩,⟨Z924,Z1872,(R Z3094 u59 59),(R Z3985 u29 29)⟩,⟨Z1132,(R u34 Z2128 34),Z3491,Z4101⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4125,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u32 Z1196 32),(R Z2193 u59 59),Z3575⟩,⟨(R u1 Z420 1),(R Z1391 u123 123),(R u112 (R u104 Z2479 104) 112),Z3827⟩,⟨Z721,(R u34 (R Z1729 u2 2) 34),Z2776,(R Z3933 u76 76)⟩,⟨Z970,(R Z1984 u55 55),(R Z3198 u61 61),Z4016⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4149,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1235,Z2239,Z3639⟩,⟨Z492,Z1429,Z2594,Z3861⟩,⟨(R u32 Z783 32),Z1769,Z2922,Z3951⟩,⟨Z1039,(R u112 (R u104 Z2055 104) 112),Z3318,Z4042⟩⟩,⟨⟨⟨Z282,Z4165,Z282,Z282⟩,(R u18 Z1290 18),(R Z2300 u61 61),Z3721⟩,⟨Z532,(R u32 Z1514 32),Z2654,Z3886⟩,⟨(R u18 (R Z900 u2 2) 18),(R u104 (R u98 Z1826 98) 104),Z2994,(R Z3970 u79 79)⟩,⟨(R u18 Z1089 18),Z2094,Z3439,(R Z4061 u29 29)⟩⟩,⟨⟨Z320,Z1341,(R u112 Z2367 112),Z3791⟩,⟨(R Z639 u29 29),(R u63 Z1571 63),Z2697,(R Z3913 u117 117)⟩,⟨Z937,(R (R Z1903 u97 97) u117 117),Z3117,Z3995⟩,⟨(R Z1154 u55 55),(R u98 Z2151 98),Z3498,Z4107⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4129,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u32 Z1202 32),Z2200,Z3602⟩,⟨(R u1 Z426 1),(R u32 Z1395 32),Z2511,Z3832⟩,⟨Z729,(R u98 Z1739 98),(R Z2802 u117 117),(R Z3937 u76 76)⟩,⟨(R u18 Z982 18),(R u112 (R u104 Z2039 104) 112),(R Z3229 u128 128),Z4024⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4153 u117 117),(R u65 Z221 65),(R u65 Z221 65)⟩,(R Z1256 u29 29),(R u112 Z2254 112),Z3649⟩,⟨Z512,(R (R Z1445 u76 76) u96 96),(R (R Z2616 u55 55) u59 59),Z3868⟩,⟨(R u32 Z791 32),Z1780,(R (R Z2938 u59 59) u61 61),(R Z3956 u117 117)⟩,⟨Z1052,Z2067,Z3324,Z4046⟩⟩,⟨⟨Z300,(R u18 Z1303 18),(R u125 Z2322 125),Z3735⟩,⟨(R (R Z559 u76 76) u79 79),Z1532,Z2665,Z3898⟩,⟨(R u82 Z906 82),(R u104 (R u98 Z1837 98) 104),Z3007,(R Z3975 u79 79)⟩,⟨(R u82 Z1113 82),(R Z2112 u97 97),Z3460,Z4081⟩⟩,⟨⟨Z332,Z1355,(R u112 Z2371 112),Z3799⟩,⟨Z652,(R u32 Z1617 32),Z2719,Z3917⟩,⟨Z948,(R u34 Z1922 34),(R Z3121 u123 123),Z4002⟩,⟨Z1167,(R u98 Z2158 98),Z3521,Z4111⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
