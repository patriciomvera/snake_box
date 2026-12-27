import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1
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
private def s2546579 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 15704342563) (lf 155659) (lf 155659)) (lf 102816082649227) (lf 16174948553) (lf 13872528070710125068344)) (node (node (lf 5301985295) (lf 14630469718) (lf 5301985295) (lf 5301985295)) (lf 63225878454323) (lf 120960977617098) (lf 3211559)) (node (lf 5838921751) (lf 1532061) (lf 1612345298024710182) (lf 3539291)) (node (lf 319523) (lf 58829979639883) (lf 70926084153393) (lf 9663873040))) (node (node (node (lf 9597689991) (lf 11677769774) (lf 9597689991) (lf 9597689991)) (lf 11879686285) (lf 133604958691475) (lf 1711438235534458972)) (node (node (lf 82209907429036952849072140) (lf 15704342629) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 3825639475) (lf 16980353243) (lf 3309875)) (node (lf 50031738724379) (lf 1450145) (lf 66528037642281) (lf 3309929)) (node (lf 30239724216359) (lf 1053962173263995018) (lf 1990771) (lf 136349106503696))) (node (node (node (lf 1812062219) (lf 133053121708086) (lf 1812062219) (lf 1812062219)) (lf 96218744414351) (lf 16443449557) (lf 3260675)) (node (node (lf 5570224147) (lf 138554572243056) (lf 5570224147) (lf 5570224147)) (lf 1396146674501828630) (lf 778327) (lf 3178821)) (node (lf 981886983818403978) (lf 56630687948871) (lf 1630362445917274154) (lf 3391859)) (node (lf 8486285992611741450374) (lf 43435743043599) (lf 68727329415253) (lf 16241279000))) (node (node (node (lf 15944059559947) (lf 14630469699) (lf 15944059559947) (lf 15944059559947)) (lf 11879702697) (lf 48934106505241) (lf 3522833)) (node (lf 99516339626131) (lf 16711622839) (lf 133606435250403) (lf 3539279)) (node (lf 6375530511) (lf 14027399367) (lf 68727060930637) (lf 3219847)) (node (lf 15637749897) (lf 62127843434569) (lf 2040039) (lf 138548935098396)))) (node (node (node (node (lf 1335431) (lf 16241279011) (lf 1335431) (lf 1335431)) (lf 6862972516324592599178) (lf 1728595) (lf 16712016089)) (node (node (lf 113809185431687) (lf 16107044950) (lf 113809185431687) (lf 113809185431687)) (lf 63225878437907) (lf 120410617757850) (lf 3162411)) (node (lf 31338296188951) (lf 12550774941) (lf 128108608413863) (lf 3162467)) (node (lf 1368227) (lf 99739700883462732043010058) (lf 13577312604388730732592) (lf 95667175669776))) (node (node (node (lf 11208417415) (lf 133052584837166) (lf 11208417415) (lf 11208417415)) (lf 15906218125) (lf 1744981) (lf 16980549853)) (node (node (lf 114909770817679) (lf 16912449637) (lf 114909770817679) (lf 114909770817679)) (lf 1482931) (lf 139103053766861) (lf 3473719)) (node (lf 6107127819) (lf 614467) (lf 132506789404841) (lf 3441003)) (node (lf 56628540203047) (lf 5167996941) (lf 1666395641519816786) (lf 1335320))) (node (node (node (lf 5033385995) (lf 113262180548666) (lf 5033385995) (lf 5033385995)) (lf 96768768655502) (lf 48934106587207) (lf 3350935)) (node (lf 82814444134824463330082835) (lf 828762948696850582) (lf 14832771233) (lf 3293509)) (node (lf 10478164982626875818004) (lf 98530627489893313900199942) (lf 130307900137643) (lf 3539315)) (node (lf 7046766631) (lf 12322848423038629232654) (lf 112434676543674628493180980) (lf 10940022812))) (node (node (node (lf 918828891648401546) (lf 16241279043) (lf 918828891648401546) (lf 918828891648401546)) (lf 16174686383) (lf 16711885013) (lf 3490077)) (node (lf 1237015) (lf 1531963) (lf 827491) (lf 3293523)) (node (lf 1288081172622163982) (lf 14564335817) (lf 132507057873101) (lf 3441021)) (node (lf 58827026571307) (lf 62127843385361) (lf 1892535) (lf 12215148598)))) (node (node (node (node (lf 89070240874630) (lf 16912449571) (lf 89070240874630) (lf 89070240874630)) (lf 3288703019) (lf 50033618214931) (lf 1121530463204868280)) (node (node (lf 783705509597364358) (lf 14630559834) (lf 783705509597364358) (lf 783705509597364358)) (lf 133603213615283) (lf 68725718605901) (lf 3457325)) (node (lf 84628054252200188107210760) (lf 2072757) (lf 1044962122311188646) (lf 3359079)) (node (lf 10773348927599370633250) (lf 129206509478091) (lf 132507057856689) (lf 113259361976336))) (node (node (node (lf 1122313) (lf 12214362166) (lf 1122313) (lf 1122313)) (lf 26941189316623) (lf 5704933397) (lf 25636634718)) (node (node (lf 7674638247921714299016) (lf 136354877866086) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1482901) (lf 16980353229) (lf 3359035)) (node (lf 102814874558603) (lf 1679561) (lf 1117024664621465768) (lf 3285391)) (node (lf 88859811084653856798556166) (lf 15906480331) (lf 16443662563) (lf 548888))) (node (node (node (lf 11476770955) (lf 126456320278586) (lf 11476770955) (lf 11476770955)) (lf 62125695688749) (lf 12617996333166656897094) (lf 3547567)) (node (lf 14161207443) (lf 31339772715033) (lf 14765654176) (lf 3342663)) (node (lf 10805813397) (lf 127007486173319) (lf 129758144315562) (lf 3252619)) (node (lf 11879653543) (lf 114363102478534) (lf 139104933028053) (lf 113260167282716))) (node (node (node (lf 1140973575) (lf 119860592590926) (lf 1140973575) (lf 1140973575)) (lf 11879653521) (lf 50033349713947) (lf 3490079)) (node (lf 5838675991) (lf 172627285327898) (lf 1892455) (lf 3424599)) (node (lf 2214830105) (lf 15638012041) (lf 139104396091597) (lf 3359103)) (node (lf 58827026554891) (lf 14027448521) (lf 70926621122649) (lf 13825064995)))) (node (node (node (node (lf 4764852231) (lf 11677491246) (lf 4764852231) (lf 4764852231)) (lf 11879686315) (lf 102158438002440724053245970) (lf 68727329366109)) (node (node (lf 1187857) (lf 133055537627226) (lf 1187857) (lf 1187857)) (lf 8929061901273753084066) (lf 68725718491165) (lf 3457327)) (node (lf 3959660571) (lf 16980025501) (lf 62129454243881) (lf 3506535)) (node (lf 1482921) (lf 129206509461643) (lf 132506990739632) (lf 126453501706256))) (node (node (node (lf 92918464454791) (lf 12214640694) (lf 92918464454791) (lf 92918464454791)) (lf 1360113478899384334) (lf 14832804051) (lf 1729453183732744304)) (node (node (lf 1204243) (lf 136355146301546) (lf 1204243) (lf 1204243)) (lf 31339772796951) (lf 6376087639) (lf 3506491)) (node (lf 120409073868939) (lf 1630279) (lf 1925227) (lf 3457393)) (node (lf 100617059360903) (lf 15906611405) (lf 16309182643) (lf 827416))) (node (node (node (lf 13624270987) (lf 136351925076026) (lf 13624270987) (lf 13624270987)) (lf 62125695672337) (lf 1777753) (lf 3391755)) (node (lf 7748434236364146507923) (lf 66524279021593) (lf 63229100089443) (lf 3408207)) (node (lf 2214813719) (lf 1646665) (lf 62129722712141) (lf 3449251)) (node (lf 12416589993) (lf 113813011087502) (lf 1117027414004367540) (lf 128653330300956))) (node (node (node (lf 43433863553039) (lf 131955220676686) (lf 43433863553039) (lf 43433863553039)) (lf 8855234388183685070992) (lf 12765570287405265141786) (lf 3227941)) (node (lf 5838659603) (lf 12550758555) (lf 56631493189671) (lf 3359067)) (node (lf 10805813393) (lf 58829174317131) (lf 1135039063399170220) (lf 3473791)) (node (lf 90068884532266470469812234) (lf 14027448465) (lf 70926621024345) (lf 14630469667))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 15704809578) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 129205167055019) (lf 14027399313) (lf 13872496542763149099064)) (node (node (lf 96216999387275) (lf 827478) (lf 96216999387275) (lf 96216999387275)) (lf 32439284424723) (lf 990912328639266970) (lf 3260711)) (node (lf 10134634630) (lf 2072763) (lf 128108608643239) (lf 3244381)) (node (lf 352291) (lf 50033081278475) (lf 70926083956785) (lf 85771570872336))) (node (node (node (lf 10134610055) (lf 126455514972206) (lf 10134610055) (lf 10134610055)) (lf 15906250925) (lf 133605361344659) (lf 1711436585663037532)) (node (node (lf 82209907429036952849072136) (lf 16107044965) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 7852171315) (lf 14832853149) (lf 3359031)) (node (lf 3959644179) (lf 12416589985) (lf 108807751488355205353373736) (lf 3342697)) (node (lf 56628003282983) (lf 1679437) (lf 64329148555315) (lf 138548129792016))) (node (node (node (lf 2885804043) (lf 136351656640566) (lf 2885804043) (lf 2885804043)) (lf 792729753094504590) (lf 14564368533) (lf 3285391)) (node (node (lf 3422773267) (lf 136355683172466) (lf 3422773267) (lf 3422773267)) (lf 1396146674501730326) (lf 778319) (lf 3195205)) (node (lf 1286173) (lf 47834057990151) (lf 1630361895557480490) (lf 3424627)) (node (lf 8486322021408760414342) (lf 12322848423588720623686) (lf 68727329415221) (lf 16643981336))) (node (node (node (lf 24740957921293) (lf 15435874371) (lf 24740957921293) (lf 24740957921293)) (lf 97318524493969) (lf 66526426882073) (lf 3424531)) (node (lf 117108525670547) (lf 16711622837) (lf 128658297348258) (lf 3162451)) (node (lf 1288047087359016974) (lf 14564270279) (lf 68727060930605) (lf 3375485)) (node (lf 8560118009301034123400) (lf 44535523123217) (lf 2039991) (lf 11677319203)))) (node (node (node (node (lf 1204363) (lf 16241680498) (lf 1204363) (lf 1204363)) (lf 8633913991695816810658) (lf 50033618231379) (lf 16712016057)) (node (node (lf 113811198713999) (lf 16241279062) (lf 113811198713999) (lf 113811198713999)) (lf 92484965266054652776169490) (lf 1810525) (lf 3244331)) (node (lf 31337759301641) (lf 16980074669) (lf 15504007367) (lf 3260771)) (node (lf 1400995) (lf 99740291179273090748661770) (lf 13577380161132188794928) (lf 100065222246416))) (node (node (node (lf 13355901063) (lf 136351119769646) (lf 13355901063) (lf 13355901063)) (lf 1433647) (lf 5973385299) (lf 16980484317)) (node (node (lf 114908697043081) (lf 128658296356966) (lf 114908697043081) (lf 114908697043081)) (lf 12148170901) (lf 121510733389981) (lf 3506487)) (node (lf 6107389979) (lf 680003) (lf 136905372803273) (lf 3457387)) (node (lf 56628003266567) (lf 7315628109) (lf 1666395641519816754) (lf 11677319192))) (node (node (node (lf 5033517067) (lf 12482953274) (lf 5033517067) (lf 5033517067)) (lf 96218677297294) (lf 48934106587159) (lf 3449251)) (node (lf 10403094675) (lf 1515577) (lf 14564335777) (lf 3342661)) (node (lf 10478164982626875817996) (lf 98531217785703672605851654) (lf 129207851638955) (lf 3277173)) (node (lf 3825606697) (lf 114912858300615) (lf 112434676557187076642734132) (lf 95667980976156))) (node (node (node (lf 918828892453707914) (lf 16643981379) (lf 918828892453707914) (lf 918828892453707914)) (lf 11879686289) (lf 16711885001) (lf 3408159)) (node (lf 1677910035) (lf 32439015923739) (lf 860261) (lf 3342675)) (node (lf 1288081172622131214) (lf 15638077641) (lf 132507057873069) (lf 3473789)) (node (lf 58827831877675) (lf 14027448525) (lf 136355684073654) (lf 12482723875)))) (node (node (node (node (lf 1105927) (lf 16912769148) (lf 1105927) (lf 1105927)) (lf 3020251149) (lf 63227757748243) (lf 2072701)) (node (node (lf 927820697673220230) (lf 126458467762266) (lf 927820697673220230) (lf 927820697673220230)) (lf 102816619585683) (lf 51133398229021) (lf 3359023)) (node (lf 1269787) (lf 1417373) (lf 1908841) (lf 3408231)) (node (lf 1384611) (lf 129207314784459) (lf 132507057660081) (lf 9664380944))) (node (node (node (lf 13745036271623) (lf 113261912113206) (lf 13745036271623) (lf 13745036271623)) (lf 25841409253391) (lf 7852466261) (lf 8658067577)) (node (node (lf 7674638256168252850316) (lf 138553901154406) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 2007221) (lf 14832738461) (lf 3391803)) (node (lf 120407060603019) (lf 1745097) (lf 1080992019110232232) (lf 3375473)) (node (lf 100617059377319) (lf 14832771277) (lf 16443662547) (lf 13825064984))) (node (node (node (lf 13624254603) (lf 128655343566906) (lf 13624254603) (lf 13624254603)) (lf 26941189333009) (lf 12617996333166656897046) (lf 3383707)) (node (lf 12013756563) (lf 66524279136297) (lf 14497218720) (lf 3162443)) (node (lf 121506572181645) (lf 113263121064070) (lf 129207784521898) (lf 3375481)) (node (lf 12416524455) (lf 936862535504150670) (lf 136905641074869) (lf 10469687324))) (node (node (node (lf 25839664226311) (lf 13825253454) (lf 25839664226311) (lf 25839664226311)) (lf 16174686377) (lf 12765570287955625001034) (lf 3522847)) (node (lf 47830433718279) (lf 1414162721943142426) (lf 57731273482311) (lf 3473751)) (node (lf 2214830097) (lf 8560262142083443769480) (lf 139104396091565) (lf 3383707)) (node (lf 58827831861259) (lf 132505178595529) (lf 66528306077785) (lf 13825761358)))) (node (node (node (node (lf 4764917767) (lf 113261375242286) (lf 4764917767) (lf 4764917767)) (lf 1417387) (lf 102158438020455122562727954) (lf 14020102025498824900700)) (node (node (lf 26939175837705) (lf 136354072559706) (lf 26939175837705) (lf 26939175837705)) (lf 8929043885775664726162) (lf 12839352759550854397980) (lf 3506479)) (node (lf 6107144219) (lf 1135009372759752860) (lf 66527500755017) (lf 3539303)) (node (lf 1482925) (lf 129207314768011) (lf 132506990543024) (lf 128652524994576))) (node (node (node (lf 110512261177481) (lf 126456051843126) (lf 110512261177481) (lf 110512261177481)) (lf 1360112928808026126) (lf 16443416787) (lf 3162371)) (node (node (lf 3422724115) (lf 138554169589866) (lf 3422724115) (lf 3422724115)) (lf 31339772698647) (lf 6376087631) (lf 3522875)) (node (lf 837755303000948874) (lf 47834058006599) (lf 59930565173291) (lf 3482023)) (node (lf 127005875364007) (lf 15906480269) (lf 1099011914909499570) (lf 15435874328))) (node (node (node (lf 11476885643) (lf 138550948364346) (lf 11476885643) (lf 11476885643)) (lf 62125695639569) (lf 66526426882133) (lf 3375377)) (node (lf 15944596496403) (lf 11511025036863824265240) (lf 106993846205060452603936802) (lf 3440975)) (node (lf 2214813711) (lf 5973286983) (lf 62129722712109) (lf 3473785)) (node (lf 15637815465) (lf 1712209) (lf 1135041812513849524) (lf 131951865233436))) (node (node (node (lf 3154239499) (lf 133054732320846) (lf 3154239499) (lf 3154239499)) (lf 1466419) (lf 121510733439179) (lf 3260709)) (node (lf 47832446984211) (lf 102816283967642) (lf 1612345848116297798) (lf 3391835)) (node (lf 10805813393) (lf 43435877294091) (lf 1974385) (lf 3506559)) (node (lf 102816082665643) (lf 132505178595473) (lf 70926620893241) (lf 14631067738))))) (node (node (node (node (node (lf 1138823) (lf 16107044899) (lf 1138823) (lf 1138823)) (lf 129204361715851) (lf 16174948497) (lf 13872528070709319761976)) (node (node (lf 113809185431691) (lf 15435874390) (lf 113809185431691) (lf 113809185431691)) (lf 63225878470707) (lf 120960977617050) (lf 3309863)) (node (lf 12215050386) (lf 12550840477) (lf 15638257863) (lf 3318163)) (node (lf 417827) (lf 58829174300683) (lf 13577380161132188991568) (lf 9663963152))) (node (node (node (lf 11208351879) (lf 128654538260526) (lf 11208351879) (lf 11208351879)) (lf 1417357) (lf 133055538430163) (lf 139104664527069)) (node (node (lf 114908697059469) (lf 16241279077) (lf 114908697059469) (lf 114908697059469)) (lf 7852204085) (lf 139103053766869) (lf 3408183)) (node (lf 6107127827) (lf 12349472928) (lf 136905372803303) (lf 3359083)) (node (lf 56628540153895) (lf 6241755211) (lf 64329148424243) (lf 10469212184))) (node (node (node (lf 5033287691) (lf 138550679928886) (lf 5033287691) (lf 5033287691)) (lf 96768768688294) (lf 16443482325) (lf 3293443)) (node (node (lf 5570256915) (lf 138554706460786) (lf 5570256915) (lf 5570256915)) (lf 1396146124410372118) (lf 14832836817) (lf 3227973)) (node (lf 51129505521691) (lf 56630151012359) (lf 130307900334283) (lf 3473779)) (node (lf 1384489) (lf 12322848423588720623630) (lf 68727597867093) (lf 16912449560))) (node (node (node (lf 42333143965709) (lf 15704342595) (lf 42333143965709) (lf 42333143965709)) (lf 132503030849705) (lf 66526426865689) (lf 3424537)) (node (lf 98966516703378) (lf 16711622825) (lf 133056343859362) (lf 3195219)) (node (lf 10551960966120767406094) (lf 15638012103) (lf 110016824868412175078228012) (lf 3391869)) (node (lf 1400875) (lf 62127843434513) (lf 1990887) (lf 11678277678)))) (node (node (node (node (lf 1335435) (lf 16643981347) (lf 1335435) (lf 1335435)) (lf 8633859947400709554314) (lf 63227757764691) (lf 16711884985)) (node (node (lf 113811198697611) (lf 16643981398) (lf 113811198697611) (lf 113811198697611)) (lf 92487031319405306755432466) (lf 68725718605909) (lf 3309867)) (node (lf 48929945346057) (lf 16980074653) (lf 15504007335) (lf 3309923)) (node (lf 1466531) (lf 99740291233316286277107722) (lf 13577380161131920359472) (lf 102264245534736))) (node (node (node (lf 13356032135) (lf 138550143057966) (lf 13356032135) (lf 13356032135)) (lf 26941189349415) (lf 6241820755) (lf 139104597410012)) (node (node (lf 6493974569610265067656) (lf 131956831289446) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1515701) (lf 16980353237) (lf 3522871)) (node (lf 102814874558611) (lf 811075) (lf 136905372803241) (lf 3506539)) (node (lf 56628540137479) (lf 14027432139) (lf 1666395641519685682) (lf 12214255640))) (node (node (node (lf 80396297311661228071944203) (lf 119859250413626) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 1450033) (lf 48934106488855) (lf 3482023)) (node (lf 12013707411) (lf 31339772813337) (lf 14765719760) (lf 3162439)) (node (lf 10805813403) (lf 127007486189767) (lf 129758144512202) (lf 3309941)) (node (lf 7046832169) (lf 114912858300559) (lf 139104933028083) (lf 100066027552796))) (node (node (node (lf 1171471) (lf 16912449603) (lf 1171471) (lf 1171471)) (lf 16174686381) (lf 136354006204616) (lf 3440927)) (node (lf 1677910023) (lf 172627285393450) (lf 893029) (lf 3359063)) (node (lf 1288081172219478030) (lf 15638143177) (lf 139104127639757) (lf 3506557)) (node (lf 32438747488267) (lf 132505178595533) (lf 2039929) (lf 12483584058)))) (node (node (node (node (lf 1543626759) (lf 100067235512366) (lf 1543626759) (lf 1543626759)) (lf 7315267629) (lf 63228026183699) (lf 70926889558125)) (node (node (lf 927837190414786698) (lf 128657491050586) (lf 927837190414786698) (lf 927837190414786698)) (lf 133603213598867) (lf 68725718605853) (lf 3408175)) (node (lf 1946378259) (lf 2072749) (lf 66528037642343) (lf 3424615)) (node (lf 1417379) (lf 129207314800843) (lf 132506789224625) (lf 119856431841296))) (node (node (node (lf 22541666230281) (lf 12214517814) (lf 22541666230281) (lf 22541666230281)) (lf 1360113478899417126) (lf 7852499029) (lf 8658067569)) (node (node (lf 7674638256168252850312) (lf 131957099724906) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1499191) (lf 16980353181) (lf 3440955)) (node (lf 120409073885339) (lf 1745101) (lf 1117020816129196200) (lf 3408241)) (node (lf 96218610196615) (lf 15906513101) (lf 16309313747) (lf 704536))) (node (node (node (lf 10403045515) (lf 131953878499386) (lf 10403045515) (lf 10403045515)) (lf 62125695688745) (lf 12617996333166656798742) (lf 3424519)) (node (lf 14161240211) (lf 66524279136281) (lf 120960776274080) (lf 3244363)) (node (lf 14832345229) (lf 1035941177416278150) (lf 1941613) (lf 3408249)) (node (lf 11342766217) (lf 114363102478478) (lf 139104664330421) (lf 119857237147676))) (node (node (node (lf 3154255887) (lf 126457662455886) (lf 3154255887) (lf 3154255887)) (lf 132503030800529) (lf 12765570287955625000986) (lf 3178789)) (node (lf 47832447000599) (lf 12550824107) (lf 57731273482279) (lf 3490135)) (node (lf 2214797329) (lf 1663051) (lf 1080994218401956012) (lf 3408255)) (node (lf 90067113590792198824411146) (lf 114912858284177) (lf 66528306077753) (lf 704547)))) (node (node (node (node (lf 4765048839) (lf 11677646894) (lf 4765048839) (lf 4765048839)) (lf 15906218155) (lf 133605361361107) (lf 1711438235534524524)) (node (node (lf 82208726765350394861289480) (lf 138553095848026) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 8929061900174174208146) (lf 14832853205) (lf 3522863)) (node (lf 50029725442067) (lf 1515697) (lf 66527500754985) (lf 3178857)) (node (lf 98967590600866) (lf 981897982156300426) (lf 132506722107568) (lf 131951059927056))) (node (node (node (lf 109962438189190) (lf 128655075131446) (lf 109962438189190) (lf 109962438189190)) (lf 97318524510351) (lf 14295916693) (lf 3187075)) (node (node (lf 1812127763) (lf 133057014022256) (lf 1812127763) (lf 1812127763)) (lf 30239992635415) (lf 778331) (lf 3350935)) (node (lf 981870491076804746) (lf 56630151028807) (lf 1630362445917470794) (lf 3539313)) (node (lf 127005338427527) (lf 1695823) (lf 2007157) (lf 15704342552))) (node (node (node (lf 13624369291) (lf 13825065027) (lf 13624369291) (lf 13624369291)) (lf 11879702701) (lf 48934106603545) (lf 3457297)) (node (lf 29139004497941) (lf 12416639157) (lf 106994141352965631956762658) (lf 3457359)) (node (lf 1812127759) (lf 7047028807) (lf 68726792478797) (lf 3539321)) (node (lf 12416524425) (lf 62127843434573) (lf 1135043461982617780) (lf 133051376877596))) (node (node (node (lf 3154239495) (lf 136353267253326) (lf 3154239495) (lf 3154239495)) (lf 32439284441139) (lf 121510733373595) (lf 3309861)) (node (lf 3691175943) (lf 1532085) (lf 1612345848116297766) (lf 3440987)) (node (lf 1319069) (lf 58829979623499) (lf 62129722695761) (lf 3539327)) (node (lf 129204361732267) (lf 16174948557) (lf 13872528070710125199448) (lf 15435874339))))) (node (node (node (node (node (lf 1204359) (lf 16107462768) (lf 1204359) (lf 1204359)) (lf 129205167022219) (lf 8855378520966094717072) (lf 16712114393)) (node (node (lf 96216999387271) (lf 15704342614) (lf 96216999387271) (lf 96216999387271)) (lf 63225610002451) (lf 120960977551514) (lf 3326247)) (node (lf 12215050374) (lf 16980074677) (lf 15638257831) (lf 3514795)) (node (lf 811043) (lf 58829979607051) (lf 13577380161132188991536) (lf 10939924496))) (node (node (node (lf 13355835527) (lf 131953073193006) (lf 13355835527) (lf 13355835527)) (lf 1941677) (lf 133055135768722) (lf 16980549869)) (node (node (lf 97317584773263) (lf 16643981413) (lf 97317584773263) (lf 97317584773263)) (lf 12416622771) (lf 121510733455517) (lf 3424567)) (node (lf 3959644171) (lf 581699) (lf 132506789404873) (lf 3391851)) (node (lf 30239724199943) (lf 7315497035) (lf 63228563054643) (lf 286744))) (node (node (node (lf 2885902347) (lf 12482797626) (lf 2885902347) (lf 2885902347)) (lf 96768768688270) (lf 9003002018649834406036) (lf 3326211)) (node (node (lf 5570453523) (lf 138555109113976) (lf 5570453523) (lf 5570453523)) (lf 12416639143) (lf 14832836769) (lf 3260741)) (node (lf 10477894764999764770828) (lf 56630687883271) (lf 130307900334251) (lf 3506547)) (node (lf 3825541159) (lf 12322848423588720590862) (lf 68727597867061) (lf 10469269532))) (node (node (node (lf 86321394720907) (lf 16107044931) (lf 86321394720907) (lf 86321394720907)) (lf 11879702673) (lf 66526426767385) (lf 3391773)) (node (lf 116560313417877) (lf 1116994424628740264) (lf 133056612294818) (lf 3277139)) (node (lf 1288081172622163990) (lf 13490512009) (lf 139104396091627) (lf 3416479)) (node (lf 32438747504683) (lf 62127843418129) (lf 1990839) (lf 12214255651)))) (node (node (node (node (lf 1335443) (lf 16644333688) (lf 1335443) (lf 1335443)) (lf 8633913990596238000266) (lf 63228026216531) (lf 136905641238745)) (node (node (lf 113811198697607) (lf 16912449622) (lf 113811198697607) (lf 113811198697607)) (lf 102816485367955) (lf 51133398294557) (lf 3326251)) (node (lf 84628054252200188107210772) (lf 1482909) (lf 15503777959) (lf 3342691)) (node (lf 1859747) (lf 120410416455883) (lf 132507057856721) (lf 9664225296))) (node (node (node (lf 7305658333200028598407) (lf 102266795671606) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 26941189349391) (lf 7852433491) (lf 1056863)) (node (node (lf 7674566190327676371080) (lf 133056342933606) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12416622741) (lf 14832803997) (lf 3211577)) (node (lf 120407060603027) (lf 11953940565911115726914) (lf 132506789159081) (lf 3178861)) (node (lf 88858040197222780681601030) (lf 14832738507) (lf 1666395090623021106) (lf 12482723864))) (node (node (node (lf 9597722763) (lf 12483076154) (lf 9597722763) (lf 9597722763)) (lf 26941189365777) (lf 47834326425623) (lf 3514795)) (node (lf 10403111059) (lf 66524279136309) (lf 14765719712) (lf 3211591)) (node (lf 10537361549) (lf 113812943986823) (lf 129758144512170) (lf 3342709)) (node (lf 7046897705) (lf 113813078204559) (lf 139104664576213) (lf 102265050841116))) (node (node (node (lf 1140973579) (lf 13825130574) (lf 1140973579) (lf 1140973579)) (lf 132503030833297) (lf 1794139) (lf 3473695)) (node (lf 3691192343) (lf 172627285393434) (lf 958565) (lf 3408215)) (node (lf 1318945) (lf 14564270217) (lf 139104127639725) (lf 3539325)) (node (lf 58827831894059) (lf 114912858316945) (lf 70926621122665) (lf 1335363)))) (node (node (node (node (lf 2617368583) (lf 102266258800686) (lf 2617368583) (lf 2617368583)) (lf 11068532859376786292748) (lf 102157552558725185994768402) (lf 70926889558109)) (node (node (lf 927837190414786694) (lf 131956025983066) (lf 927837190414786694) (lf 927837190414786694)) (lf 6863008549520194945170) (lf 68725718556701) (lf 3440943)) (node (lf 1946378251) (lf 2072733) (lf 62129454243913) (lf 3457383)) (node (lf 1417385) (lf 120410416439435) (lf 132506990739664) (lf 9664503824))) (node (node (node (lf 40133852274697) (lf 119858981978166) (lf 40133852274697) (lf 40133852274697)) (lf 1360113478899417102) (lf 14564368595) (lf 8658034801)) (node (node (lf 7674638256168252833928) (lf 133056611369066) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 31339772796967) (lf 9298154428528259072156) (lf 3473723)) (node (lf 120409073868947) (lf 14228750536) (lf 1117024664621220008) (lf 3441009)) (node (lf 127005338443943) (lf 14027432077) (lf 16309313715) (lf 14630469656))) (node (node (node (lf 11476787339) (lf 133053390143546) (lf 11476787339) (lf 11476787339)) (lf 62125695688721) (lf 12617996332616565440534) (lf 3522823)) (node (lf 14161436819) (lf 66524279119897) (lf 1859683) (lf 3342667)) (node (lf 8117288054694580748428) (lf 126457260597382) (lf 68727060930667) (lf 3424633)) (node (lf 15637749927) (lf 114363102445710) (lf 1135043461982863572) (lf 126454307012636))) (node (node (node (lf 5301739535) (lf 128656685744206) (lf 5301739535) (lf 5301739535)) (lf 16174686353) (lf 12765570287955624935450) (lf 3195173)) (node (lf 3691175955) (lf 12550824091) (lf 57731273252903) (lf 3539287)) (node (lf 18143888220177) (lf 50033081294923) (lf 1135037413930401964) (lf 3441023)) (node (lf 90068884478223274941366282) (lf 16174948559) (lf 66528305946681) (lf 1335382)))) (node (node (node (node (lf 79187223900077411688054791) (lf 119858445107246) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 1450157) (lf 120410819158163) (lf 1711438235534524508)) (node (node (lf 82209907356971112272592904) (lf 15435874405) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 1482805) (lf 14832853197) (lf 3277107)) (node (lf 50029725442059) (lf 1515681) (lf 66528037642313) (lf 3211625)) (node (lf 1368103) (lf 1053955576194228362) (lf 1085497268139327664) (lf 133050571571216))) (node (node (node (lf 2885787659) (lf 131953610063926) (lf 2885787659) (lf 2885787659)) (lf 97318524477583) (lf 14832836821) (lf 3195139)) (node (node (lf 3422740499) (lf 136355548954736) (lf 3422740499) (lf 3422740499)) (lf 1396146674501828646) (lf 6376054863) (lf 3547567)) (node (lf 981886983818403986) (lf 56630687899719) (lf 1630362445917470762) (lf 3359091)) (node (lf 6715398561535624495238) (lf 44535523139655) (lf 68727597867123) (lf 16107044888))) (node (node (node (lf 13624500363) (lf 704579) (lf 13624500363) (lf 13624500363)) (lf 132503030849709) (lf 66526426882121) (lf 3490065)) (node (lf 46731190542357) (lf 12416639145) (lf 106994141370980030466244642) (lf 3490127)) (node (lf 6375563279) (lf 7047159881) (lf 68726792478765) (lf 3187075)) (node (lf 15637881001) (lf 44535523155985) (lf 2040051) (lf 136349911810076))) (node (node (node (lf 5301723143) (lf 138552290541646) (lf 5301723143) (lf 5301723143)) (lf 63225610018867) (lf 120410684874907) (lf 3326245)) (node (lf 5838659591) (lf 1532077) (lf 1612345848116068390) (lf 3490139)) (node (lf 1319057) (lf 58829040082955) (lf 70926084153425) (lf 3309953)) (node (lf 129205167038635) (lf 14027432081) (lf 13872528070710125199416) (lf 15436374118))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x13ea2b2c4ed0ac9 0x13f2464c327065a 0xcda465c181030e 0xd841ea48cd86d2) (w 0xce427d48cf87b2 0x234e03a823691a3 0x1a5a388c7730e21 0x235e38a88d58eb2)) (q (w 0x24246cc12b02cd 0xfbc1ea48db80ae 0x237e3ac875691bb 0x1d5c470c7590e6d) (w 0x1a4e3b986928eaf 0x2142471c5150bf9 0x18c2472c8930256 0x1dc2473c6530ee2))) (q (q (w 0x1c443a947718ee6 0x1ac63b986b091d3 0x1404475c64d0e2d 0x23be03a879891db) (w 0x18c43b8c7710ea5 0x17fa479c8e311e3 0xe5424048f58ea6 0x23e61d688cc91ef)) (q (w 0x1dcc39948fb87ae 0xfbc1fa833691fb 0x19ce328867287df 0x8d232fc7070cbd) (w 0x1dec31848ff8352 0x240e338864f1203 0x241634c873b0cdd 0xf62483c12b02d1)))) (q (q (q (w 0x7bc11b48fb91f6 0x63414a80109213 0x24361fc83d69217 0x243e1b285090a69) (w 0x161a488c5c70c39 0x1454489c6050eae 0xcda48ac6330aae 0xd561b0835507da)) (q (w 0xfb612380590aa1 0x165a48bc90502d1 0xe543ec49198ace 0x23e248dc7d50fa2) (w 0x121426784d1086e 0x1d44362491d890e 0x126e24d832f0e06 0x1c0e18b830110b5))) (q (q (w 0x4248fc3f709a5 0x194c3b149218fee 0x248e39d86dc8ca7 0x134a492c2730649) (w 0x1c1c36f49278802 0x1a9a495c69b1253 0x24be161892d8c96 0x1ae237cc7730df1)) (q (w 0x1d9c35949318c9e 0x1bfa49ac66b1267 0x1fec00849319262 0x1be637c87628ff7) (w 0x4249bc8130021 0x192436547ed8fda 0xcda49cc67f065e 0x12c4256893b87e2))))) (q (q (q (q (w 0x24ea49ec4cf09a6 0x1ddc318493b893e 0x12c425683368eef 0x12a41c78486927f) (w 0x250e250891c9283 0x4fa4a2c64d0d31 0xcda09fc1410016 0x1304447414187d6)) (q (w 0x130c260886e928f 0x1a8e3b986a29293 0xb0c4a5c64f0d55 0x1d64378494d8ce2) (w 0x11544a8c66d129f 0x25563b986ec92a7 0x180422a89578ea6 0x256e496866c92b3))) (q (q (w 0xcdc2ec83b50c59 0x1fa63f4801092bb 0x18c434c873b0ef1 0x1a724afc2390d33) (w 0x258611c869d8ca2 0x253c36d49638dee 0xcda4b3c45512cb 0x1d9c3b249698952)) (q (w 0x25b6327867092d7 0x207417e82610339 0x25be10f884b0fee 0x204c416825d0339) (w 0x25ce4a9816492e3 0x19c411c864f0d35 0xa34321869e8c9f 0x98441646438cf6)))) (q (q (q (w 0x1fdc0ce467b92e2 0x25c6360832e8fef 0x19fa409c8130339 0x912324c1910c92) (w 0x24cc352467f8406 0x25de16282ef12eb 0x24fa4bcc4e10a9d 0x1d9c37d497b8802)) (q (w 0x23024bfc6ef12fb 0x20aa4c0c87f07ee 0x18d431988bf04d2 0x21144bd883e9307) (w 0x261e491866e930b 0x23ac3794989878e 0x1a9e46a86a69317 0x23563e286350f7d))) (q (q (w 0x21e44c4c98902d5 0x26264c4881a931b 0x2424c7c4c11039 0x26461eb83d100b2) (w 0x13441e883af066d 0x26564a9816a9327 0xfac4c94997903a 0x2666261881a9327)) (q (w 0x266e26084bd1101 0x9124cec3970901 0xfdc12f859b043a 0x268628a84fe933f) (w 0x21ba4d1c4c11119 0x1bc436e8455078e 0x19b4337864b0c9a 0x1f94008464b82d6)))))) (q (q (q (q (q (w 0x1fce3f98010934b 0x269e11c890502d5 0x7021aac3550b39 0xdac29a41c18312) (w 0x9224d4c59b0b32 0x1f5a4d5c1b304c2 0x1dea4d6c8510232 0x19c6338877b8e0e)) (q (w 0x16724d7c90302d5 0x1ce24d8c36906da 0x26d62c689b38c9a 0x1d4c4dbc7730e49) (w 0x16143ab86049373 0x26f61a883d69377 0xb9a4dfc1ef05e1 0x1d0a4e0c1970336))) (q (q (w 0xeb41d049c38eb2 0x2b24e2c3d707b2 0x1c92028c05100ae 0x23f62c3872591fa) (w 0x1dcc39f49c78a7e 0x16641da85769393 0x27360ef89cb8b3a 0x121424483af073d)) (q (w 0x20dc0d48892939f 0x14f44db876293a3 0x27564e4873293a7 0x1cfa4ebc7670d49) (w 0x16ac30f86538ca6 0xc6a39fc62f050a 0x1d4c30249d9855a 0x27762f2888a93b7)))) (q (q (q (w 0x14544dd49df910a 0x1d524ddc62f0aae 0x1a9c11d49e192d6 0xbec10d820c93c7) (w 0x279e3af863a93cb 0x27a60c880030cea 0x187a4f5c1e903e2 0x1d9c3a049ed8ec6)) (q (w 0x1d043b3871293df 0x27ce2f0888493e3 0xdd429e49f5911a 0x27e62ef888a93ef) (w 0x179c44549fb911a 0x18ec00149fd906a 0xd841ab463b8c7a 0xb5414289fa8c7b))) (q (q (w 0x1cd24ffc2c3058a 0x16fc2d64a0192d6 0xbb44ba82c49407 0xb544974a05850a) (w 0xf6431e83d4925f 0x281e10c820e8c7b 0x1acc504c7670d29 0x92c50382489417)) (q (w 0x6240c5824a940f 0x66418d4a07940e 0x7bc4154a0d832e 0xa141794a0f90b2) (w 0x284e0d4823a9423 0x187a328c6510d75 0x6a428046bb8b7e 0x285e0c784e4942b))))) (q (q (q (q (w 0x154a326c64d0d51 0xf6250cc05b00ba 0x1642a94a1b872a 0x14544ed4a1d80ae) (w 0x287e28a860493b7 0x18b2510c5670a9d 0xb41244a238b7a 0x289e1018246944b)) (q (w 0xafa514c2d50f65 0x159c3164a2b92ea 0x28be16a87b4945b 0x1392518c5e31069) (w 0x1392519c5e10bbe 0x25a2272c5e70bd2 0x28243a044a5894a 0x25a62aa8a228e83))) (q (q (w 0x1caa511c1370909 0x28d635b872b8e76 0x91a51bc2b30c59 0x91a51cc21b043e) (w 0x16c1254a3b83a2 0x1c5a51fca07147b 0xacc2ec464d8c9a 0xa141774a418c5a)) (q (w 0x29160f785409487 0x7bc2a08a3505e1 0x291e3b38726946b 0x109a524ca2f13f5) (w 0x9c40564a4b8876 0x293e1f983d6949b 0x922528c5930ae9 0x13642a14a5384c6)))) (q (q (q (w 0x27d426c89fa94ab 0x1d0c3ac872894af 0xbb2394c5a90a7a 0x149c2cb47438ca2) (w 0x296e0cf851094b3 0x8dc393ca090e4d 0x9342ce4a098a86 0x1b043af86e294bb)) (q (w 0x1b4e3af86d28dc7 0x24ea52fc5bf10fd 0x133c269893b893a 0x298e1fb84cc94c3) (w 0x121a532c3950911 0x2792533c3d50992 0x78a4f2c2fb0316 0x18121b3c36706ca))) (q (q (w 0x18bc50f4a6988c6 0x29ae2ab8620943f 0x1c52536c5570b15 0x127c19b47158eb2) (w 0x29c624f848094df 0x1212539c43f066d 0x76c29a4a75875e 0x8d253bc5970b36)) (q (w 0xfdc2cd4a798d4e 0x29f6235833694f7 0x1bea53fc363066d 0x35c24249d793ae) (w 0x12745374a8185f6 0x25864b0875c9507 0x2a162df84630c01 0xb02543c27b05f5))))))) (q (q (q (q (q (q (w 0x19341614a8992ea 0x18bc4e986208c9b 0x2a2e395854093a7 0xf420a0c3f10281) (w 0x258450f4a8d87ee 0x1ea400849618352 0x2a3e12683248f53 0x284650882851511)) (q (w 0x1b02544c2ad0649 0x279e197800313ce 0x2a4613e828313d1 0x2a4e31482b30bb9) (w 0xcda0c9c1930021 0xecc2674a958802 0xcd42368a9789a6 0x24e40c84a998662))) (q (q (w 0x2a6e10f83249273 0x2a762688369099d 0x18b254fc4410c59 0x194417745cd8b9a) (w 0x220409087d29543 0x29e653c82c49547 0x2a9640e84b9103d 0xcda1b3c36706ad)) (q (w 0xe541e8403b8076 0xd0440d8141154f 0x2aa619c84e11046 0x2054555c0750f15) (w 0x190e3218190955b 0x4ea53aca750911 0x59a557c0d305ee 0x19aa558c4c101e2)))) (q (q (q (w 0xffc2684ab38ece 0x1dc43004ab582fe 0x2ae62df8ab78c62 0x11cc55dc97d0ee9) (w 0x275c1604abd8c62 0x275e207828508ea 0x2afe1bb838313cd 0x2ac4560c93505e1)) (q (w 0x1741cf4ac38232 0x5aa562c4850902 0x15da563c2c112b6 0x152c17d4ac98772) (w 0x2b3613985989597 0x1672567c5570a79 0x2acc37d4ad18a4a 0x4ac23b88d91567))) (q (q (w 0x104420589e695a7 0x1de63bc863095ab 0x1c5e38b8ad78e76 0x2a5253ec46914f9) (w 0x46c23b4a9587fa 0x88c5644ad98702 0x59a56dc59d0b2e 0x5cc3d24add8232)) (q (w 0x8401e4adf8f02 0x92a010c0b70166 0x1541ea403d9476 0x19c40b440b380ba) (w 0x1af436b46718c62 0x28ee001838b0c8e 0xb044a5c94b0de9 0x2b8e4ad82c095c3))))) (q (q (q (q (w 0x159c4164ae582ce 0x2b9e31b8633104e 0x2ba6229895102d5 0x4044a9c95302cd) (w 0x2bb6481816695d7 0x702577c2710649 0x1dd43184af183a2 0x1d9457ac76715e7)) (q (w 0x18c43bd86f495ef 0x236257cc4550ef7 0xc343e549039206 0x1d943b3877495f7) (w 0x2bf657b861a8ecb 0x1eaa365c6cb065d 0x1c5c27d4aff88c6 0x133238bc8270a2a))) (q (q (w 0x23a43024b0187b6 0x208c413851509f6 0x1db6383876c91d3 0x2c0e2bc821d0aa5) (w 0x2c1619a85cf0b62 0x2054583c2d50f55 0x2c2457f86049613 0x1cec3ad85e71617)) (q (w 0x209c28a85850e72 0xf6c2ef882b151a 0x155440e835707a2 0x1c1c37a4b0d9046) (w 0x2be60808af8961f 0x1d9631887650c41 0x2c461a084bb15f1 0xbd414b800b0411)))) (q (q (q (w 0x16ec2a9821d0552 0x135c58388e89627 0x1f9640a87e51626 0x2c3440d8b111039) (w 0x179c40a8823103e 0xbcc328877c91d3 0x2bfc4744b078c62 0x23a640e85df1056)) (q (w 0x23a4586c49d0901 0x238c3ab858491d3 0x2c4641188270a2a 0xf0c36f876d0c39) (w 0x2c441fb881b0682 0x208c2aa84cd07b6 0x177c415881d06ea 0x111422085bd154a))) (q (q (w 0x207457f85cf105a 0x2be236fc5df1056 0x1afc356476d8682 0x18c4160877d0d5b) (w 0x2c4e07a82d51623 0x179c40a8b158f56 0x2a942ef882b103a 0x1b7c58bc5bb04f6)) (q (w 0x2be258cc8e90a8a 0x20ac40e8b1b95fe 0xe5440d83411332 0x177c40a881d1632) (w 0x23a641188e90bce 0x2c661ea802707a1 0x118c07a82d512b1 0x298c40d83410f56)))))) (q (q (q (q (q (w 0x208c36f8aa5160a 0x20ac40e85e7102a 0x111422085bd0bbe 0x118c07a89668dbf) (w 0x13341ed87ab0786 0xe5440d89990682 0x111436f848106ea 0x179c40a88230882)) (q (w 0x1b7e2ef882b103a 0xc924acc2cb0649 0x259e139859d03be 0x16ec582c27b1629) (w 0x2b5e56b8738962b 0x2c641ed8b1d8b0a 0x1f9428a83411036 0x179c4118555104e))) (q (q (w 0x1b7c2ef882b103a 0x2c623f2caa511d2 0x1db440a4b1f87ee 0x2c7c40d881d0bce) (w 0x2a9447488230fca 0x177c415881d15fe 0x1f942a28b168fcb 0x23a658687e58dbe)) (q (w 0x2c12586c16f09a1 0x15141ca85bb1332 0x20ac36f87e511d2 0x179c2ef8815103a) (w 0x1ab416246df8bca 0x2b9c2ef882a8fcb 0x2c641ab46df8dbe 0x11b426648e987a2)))) (q (q (q (w 0xed41dc85df160b 0x59a36fc6df066e 0xed42664b178202 0x23c43024b218772) (w 0x1c243af86c09647 0xf842e284df065e 0x1c642c288e309f6 0x1dcc38387330ea6)) (q (w 0x145422886ed0dea 0x145427d46c18682 0x1bc447085848ddb 0xd04360845107ba) (w 0x114a1eecaff0a2a 0x1b1419746c1929e 0x1ace57a86b28d8b 0x941eb46f185e2))) (q (q (w 0x206c4cc83dc8deb 0x15b41da88e9105a 0x20843f188190762 0x207441185550a72) (w 0xf76413882b15ce 0x1ce439d875b1615 0x10e426683db0b0a 0x14541ee8337086e)) (q (w 0x10242aa85a1104e 0x179c2f288230dbe 0x177c4158ae7103a 0x1ce61a08b1a87bb) (w 0x10e45528a631036 0x15a419b841d086e 0x20744158ae707ba 0x179c2ef8823102a))))) (q (q (q (q (w 0x17321eec6df0bca 0x1b7e31a882d127e 0x5043b9c39111d1 0xe4c53848e1866e) (w 0x2bd6095847694e3 0x18c2364c6c9065d 0x1dc43024b0b897a 0x18b23b8c2d51616)) (q (w 0x23c42fe4b0b8916 0x14040e4852291e3 0x2bec40b41c989f6 0x5a257dc12b0236) (w 0x1b7636e873b0cde 0xcba58dc077078e 0x1c1c37f46e38dc6 0x2c9609c84888dff))) (q (q (w 0x208a593c8f3104d 0x2c9c41147178e2e 0x29da594caff164f 0x17c1ce4b2b87ee) (w 0xbba596c54f0a9a 0x127447b46b38d66 0x18b2598caa5165f 0x2cd62e78b33895a)) (q (w 0x205259bc633105a 0x177c41585e70e72 0x1ce6411881d1036 0x1eaa59ccaff1039) (w 0x145440a8b390ee2 0x11d259cc823104e 0x48455dc6311576 0x134421f84d29677)))) (q (q (q (w 0x20ac2f38b38967b 0x2cbc40f8b2b0bbe 0x1ce62ef83dd0e72 0x18b23b6c76d1045) (w 0x2bfc3b64b2b927e 0x2ce640d88150edb 0x2ce259fca9514ed 0x20ac40e85e711c2)) (q (w 0x1c5a39cc7390bbe 0x2cc44704b398682 0xd041e14b319332 0x1ce659887389683) (w 0x18dc59b8b3f104d 0xf742ef882b0e72 0x2cc629285968e73 0x11d239cc5e50e71))) (q (q (w 0x1dd43b386fb0236 0x1dc4d746fb8c62 0x1f2c24586fa8eeb 0x2cfe0bf8788966f) (w 0x1dc0b44b4380ee 0x20aa5a3c11b168b 0x1e2236fc6df0c6e 0x63c2714b4980ee)) (q (w 0xa760c6829c89c7 0x139a0dfc189037d 0x63414d44e7831e 0x8260c582088537) (w 0x83a105c18b0415 0x62c106420f8316 0x70e0c481c2841b 0xa5a14cc18d0531)))))))) (q (q (q (q (q (q (q (w 0x63c5194297831a 0x13960c784e49467 0x7da549c4451525 0x18dc47141f78306) (w 0x172627785c891c7 0xe2a1c6c3290719 0xca41c4438b8652 0x7e60c181f88713)) (q (w 0x172a291c4eb0a45 0x61414645cb89de 0xa2e0c2828a851b 0x106a0d7c181035d) (w 0xcac20b441b8656 0x10661958418882f 0x6c20fac18303e9 0xc9c1a541b18302))) (q (q (w 0xd2619383488697 0x136a26ec18709b9 0x61c26f44db830e 0x236625e88d889bf) (w 0x28ea5a5ca2f1119 0x60c4f54a3b8652 0x2afe1948abe93d7 0x2c6a56ac32b15a9)) (q (w 0xcc44c94b1b8986 0x26264cc89889327 0x192a4cbc98f132d 0x5d446c464b9292) (w 0x19163228002969b 0xa323c6470005 0x1904001463f8c7e 0x190632a801e8007)))) (q (q (q (w 0x13200fc657003d 0x198c064404d8cb2 0x195633a81908193 0x64232bc6770321) (w 0x19f40c846598cf2 0x85e34882168323 0xcba331c6c3065d 0x1df4318432f8d8e)) (q (w 0x18e63bf86388c63 0x132333c7670ccd 0x1d64332404d8ece 0x19063ac86408ccb) (w 0x1972064c7590191 0x1cec10b465d8e76 0x19a63838668842f 0x7a330c6bf0cc1))) (q (q (w 0x1d7c384401f8d7e 0x19de3af86cc8ceb 0x1b9233cc75f0d11 0x1d8431f467d8ec2) (w 0x195e3b086568c7f 0x1962331c7610cc5 0x1d4436246598ea2 0x1a46398870a8d13)) (q (w 0xa341c7310d05 0x1cc419740038e62 0x1afe38286e8865f 0x1b22322c7050c89) (w 0x1af434346c38e0a 0x1a3e35e868e8d0f 0x42323c6bd0c8d 0x63c00841898312))))) (q (q (q (q (w 0x62e0c58010831f 0x420c6c18d0021 0x1fbc0084195832a 0x1b163ff80108d7b) (w 0x42363c80b0021 0x1f2400846c9900e 0x1b9640780108d9b 0x42374c8030021)) (q (w 0x240ce40118f0e 0x36006819c8013 0x1372007c00f0339 0xcb426d419d865a) (w 0x137619684de89b7 0x136a0cec4e90339 0x13a426e44db89d2 0x137e0eb890e89bb))) (q (q (w 0x2c5a382c3b514a1 0x12f456947078982 0x1c2e0b88ac28e13 0x275a398c4c115f1) (w 0x262c27d473b8972 0x11cc30c85848ea3 0x1de4594897d1366 0x298c413851515e6)) (q (w 0x2cb41ed863306ea 0x16d4266882b0a9a 0x2074595882d0bbe 0x10dc21d881f154a) (w 0xf7419b841d0872 0x186641187390812 0x1d6622f845b0d85 0x1db23afc33907a1)))) (q (q (q (w 0x20b44cc881b0c66 0x2cac40e88e11056 0x179c2d985df102a 0x1ce41ee8619066a) (w 0xe045a043dd8bca 0x20b239cc81b0c33 0x16142aa85571656 0x1d861ee88250a2a)) (q (w 0xbba3b3c97d0db1 0xfdc39c476d9266 0x14d42ce477d87b6 0x1dfe2bb8223032e) (w 0x484177478794ee 0x248c3be8b288f93 0x207c40e8aa50ef2 0x133441686331046))) (q (q (w 0x34004818c8fdf 0x200e3b088268fff 0x1f2a403c3db07fa 0x122c25984750242) (w 0xf6c1f587389017 0x203e1c08abc8e73 0x146e28d851d1271 0x279235fc6bf0d41)) (q (w 0x27b2487c00b01aa 0x2b5c2c5498b91ce 0x27b6559816893af 0x2ac2528c6450d41) (w 0x2b0e4808abd92da 0x255c2294ad38f56 0x3c422949578c02 0x209a58bc77b15f3)))))) (q (q (q (q (q (w 0x1b7e1da83fd0dbe 0x200a594c38f11d1 0xf7441283db0efa 0x207c2ef882b103a) (w 0x111458a4803954a 0x179c40a84e30872 0xcdc2ef882b103a 0x1fba595c3dd154a)) (q (w 0x20942de84410b9e 0x1fbe2ef882b07ba 0x200c26684371629 0x1de439989230fde) (w 0x208c2718b2b11ce 0x20ac40e85e7102a 0xf7455283370bbe 0x9ec20485ba8fdf))) (q (q (w 0x25f41c082ef08f2 0x1b8436c881b0ca2 0x200e40e877d07ee 0x9ec3b6c76d0cd5) (w 0x10dc3d585bb1562 0x200c59e84cd02de 0xc5c40b87cb0242 0x209c49f85cf0606)) (q (w 0x1fbc3198637105a 0x208c412881f154a 0x20ac40e83dd09c6 0x18123f7c3370bbe) (w 0x2ac4231866d11be 0x1454584816f0f56 0x1cf435682c09007 0x1d8407a82d504f6)))) (q (q (q (w 0x298422087ab0b76 0xf6c1fb88271006 0x20541ee84e31046 0x177c415881d0bce) (w 0x2af4355473d883a 0x16ec07a827b0582 0x5bc58484410f56 0x138c39e8b3d099a)) (q (w 0x2b142ef882b103a 0x1074242811307ba 0x20543f78337093a 0x34c14b473d8bce) (w 0x173c2dd83110606 0x121439e8633105a 0xcdc3f7841d093a 0x20ac2f383dd09c6))) (q (q (w 0x25941e4473d8bbe 0xf840208ad48ec3 0xf2423b8473035a 0x248c37f84ff0b0a) (w 0x1de448087150e66 0xe041a0877711ce 0x209c40d85570a2a 0xecc53b88e9105a)) (q (w 0x122c1dc83af127e 0x205441187e31042 0x177c415881d0bce 0x207c552873d0746) (w 0x1c1a1f0c3dd104a 0x1ce458247ef8236 0x208c1f087791246 0x1cf419a85df103a))))) (q (q (q (q (w 0xf74412881f154a 0xf862b88a7687bb 0x18cc31b882d104e 0x1cf42ef882b0dbe) (w 0x16cc56b88068dbf 0xeb41f584811332 0x2c1424f85df1056 0xcd436f83dd093e)) (q (w 0xf7641185df0e7a 0x2b6236fc6dd0791 0xe8239cc9010dfe 0x1cf61eb83d100b2) (w 0x165c2ce82230aed 0x2b3c39587789007 0x15d2403c825104e 0x2af65998999844e))) (q (q (w 0x5ac07f80f90c8d 0x10145a483c4960b 0x125456c4b1587b6 0x2d062f283dc9657) (w 0x2d263c480f10ee9 0x13425a7c33508d9 0x12cc1ff8b5182f6 0x2d5602b820c96a7)) (q (w 0x2692375c6470dd5 0x2d5e006800f0012 0x1dc36ec6dd0789 0xb5455b4afb95f6) (w 0x2bee0bb8afa96b3 0x1b7603b83e50db9 0x1f2c5adc11b1561 0x2d760b7817d0f56)))) (q (q (q (w 0x209441385570ec9 0x2d7e0ba86dc8ecb 0x1b025b0c0f1132d 0x275a360c66d08c6) (w 0x2d3c26649d78aae 0x44c204848496c7 0xeb42404b6588a6 0x2da61fb84d096cf)) (q (w 0x2afa5b5c1731635 0x12ec23a8477082a 0x2dbe3b3847296db 0xe0425d840f0efa) (w 0x20923bec3f71036 0x1be423a4b718e72 0x11d44bf84528df3 0x2dce207846301e2))) (q (q (w 0x207c40e840f166d 0x20a419b84af093a 0x3d44ab4b379682 0x207420786fa92af) (w 0x12745528b368df7 0xb945ab4aa5866e 0x2acc23a4b3785c6 0x5bc3d5811b1562)) (q (w 0x2566126895896eb 0x1be609086f90c3d 0x164002835707ad 0x169423a4b778742) (w 0x166a5bcc61f0f92 0x2dee59b83230ad6 0x5925bec5a50c3d 0x15542a64b7f92a2))))))) (q (q (q (q (q (q (w 0x2b961428ae49703 0x15325c1c21d0af1 0x3c43604b039606 0x1b063d5840f16ba) (w 0x2a942678b85903a 0x2e1e5a088291056 0x6225c4c5550b09 0x116458b4b8b804a)) (q (w 0x20a440e840f0f56 0x2e1e5c38b41171b 0x20524abc2d512ad 0x16f42d44b8f8bd2) (w 0x3c40ba8ae89723 0x2a942674b9388c6 0x2e5e4f785a8972b 0x19c25ccc5671659))) (q (q (w 0x1cac379467180ee 0xd0426c84510a7a 0x2b3a5cdc40f0702 0x16fc26c88e31372) (w 0xc9412680a29373 0x25ca5cec2cb0216 0x2b4a4b9c34100ee 0x2b4e0b784850226)) (q (w 0x2b4c2048b170f55 0x2a94267881d15fe 0x2cc58c89a495a7 0x2b4c415447f88fe) (w 0x18024d2cb87103e 0x205458482c10b4a 0x208c49688df0bd2 0x2ac44b98b930cda)))) (q (q (q (w 0x1eac23180f100ee 0x1dc5c9460182de 0x24a458a4ad38f56 0x10245694aff9202) (w 0x2c544c38b449613 0x2e3a58ac4050f12 0x2c5e2df8b2716b2 0x844021801913d1)) (q (w 0xf0c29082890502 0x162c17782f1078a 0x1ccc32889290b0a 0x205c47386311202) (w 0x20b431683030aaa 0x1f8c40c8821162e 0xf6c2684043904e 0xdd440d804316b3))) (q (q (w 0x10e24281130902 0x1e245cfc1751561 0x18c433984d107f2 0x10e24281130086) (w 0x10c5d0c16f1585 0x10e242811308b2 0x13440bf86010f11 0x121440d811315fe)) (q (w 0x1342300c48106ea 0x10c30083f71742 0x207424287ab0226 0x207c4d284370882) (w 0x20ac5528337170e 0x26964c78b411052 0x1be257fc3a71475 0x158449c46f9892a))))) (q (q (q (q (w 0x9342c645638ac6 0x181416585f5064a 0x1d4c2fe87330ea6 0x26942348b94970f) (w 0x103c40e4b95866e 0x1f2c24a8b749743 0x3c44d74ba382fa 0x253c07a8456974b)) (q (w 0x18b25d3c7770f56 0x2eae2e88ba99332 0x2074318867316b9 0x2ebe5ca881f175b) (w 0x2ec620483750901 0x253c49484570786 0x1eac07a87771202 0x13341ed881b0682))) (q (q (w 0x20542f0882308d2 0x2c0a5d9c81d0bc6 0x44c3834b03872a 0x13644038375090e) (w 0x18c43398b03104a 0x8225dac16f0c26 0x121c2a98a1905f2 0x18b41138575072a)) (q (w 0x298c5da882d0ba2 0x208c40a881d1766 0x2ebc2f085e31466 0x2a945a08829172a) (w 0x269619b89a508d2 0x2de2552c56b0b31 0x26925bcc4950242 0x125423a49a5931e)))) (q (q (q (w 0x2d1c3c44b958236 0x5bc318817f0ce6 0x1e225a3c17d0f96 0x2d1c54b4baf95a6) (w 0x2d1e40f881b134a 0x15a42cb851311e1 0xebc2a648f18b7e 0x106637184189767)) (q (w 0x20941c084d90a79 0x2a7a371c5550ace 0x2ed65208a9f887e 0x186a5dbc5bf1315) (w 0xccc5204bb98aae 0xd941b085969777 0x166c1b58598977b 0x2f0613b859c977f))) (q (q (w 0x2d5a5e1c4e10a99 0xae45c74bc58622 0x187215cc5ad08a6 0x31c20b4b8f8b7e) (w 0x136a20bc5ab0b52 0xe4c2a64bc78e1a 0xc3c0064bc98ad2 0x2f3613b83249797)) (q (w 0x155c5c74bcf82f2 0xeac1d2853c971f 0x2ee62df8bb897a3 0x2f4e09c839b090d) (w 0x153a5eac3750789 0xebc59645b18b62 0xa6a5e1c4e11786 0x2f6617d8bd78552)))))) (q (q (q (q (q (w 0x2f6e1b4836d1231 0x109a5eec36d0b2d 0x29c45efc48701aa 0x2f8619a849f0726) (w 0x2eba4c5c48b1315 0x2074415891d02fe 0x2ebe204842701aa 0xff45a3845911e1)) (q (w 0x23c64d2882b077a 0x18725a3ca9509a1 0xdb44014be38aae 0x2ce659c882297cb) (w 0x134a5f3c5e71029 0x2f844784be997ca 0x2d8a478c9a51052 0x203a5b1c9a507fa))) (q (q (w 0x122c24f881f081e 0x2694478882516c6 0x1802478c829103a 0x207441583bd175e) (w 0x16fc4c583331052 0x20b4478882b1052 0x20ac3608b468c03 0x180440f898b0666)) (q (w 0x20ac41485bf103a 0x1142300c82d11e2 0x118c39846c18682 0x179441183410f56) (w 0x207441585e7102a 0x102402146018c02 0x2c9c55c87ab0572 0x270c4a784cd08b2)))) (q (q (q (w 0x2c5a021c5bf0eee 0xae641687ab08c6 0x109c478c0d7121d 0x20a415c881c921f) (w 0x2d224c5c82b0c02 0x2074593c7ab02fe 0x2d0454e8b4982de 0xd0422a4b639316)) (q (w 0x20542f280f51046 0x134c22c87ab0bce 0x262c3bb894f103a 0x1c341d38758975f) (w 0x13741e18585170e 0x208c59c83410a2a 0xf6c3b285390bca 0x20ac40c8821175e))) (q (q (w 0x24a4473881d105a 0x209c3bc89b31202 0x122c4c585a10c02 0x5bc59343a796c6) (w 0xe9e40e83a70c03 0x133420083fd1349 0xcc429388028eb3 0x121420485ac9317)) (q (w 0x2d8e1ba8486964f 0x26941da83351481 0x249a5d7ca9d09a2 0x1bec40f4beb97b6) (w 0x12d425087cb0df7 0x20a41d38baf0916 0x2fb62b88a40975f 0x3545f7c39f090d))))) (q (q (q (q (w 0x2fc656284270016 0x180640e8601175d 0x24645968527142d 0x2fac5b84baf8ace) (w 0x207c25a87cb0916 0x18045a08a9d0942 0x1cbc2b24beb874e 0x13741e1867506ee)) (q (w 0x184c4158b390682 0x208c30085a1074e 0x16142c68215103a 0x1ce42f288230a2a) (w 0x122c41584d307b6 0x128440f84b50f96 0xe9c3008b41153a 0x209c3bc89b31246))) (q (q (w 0x1a1c0d7421597d6 0x1c3c16c82d501e6 0x137430284ff08aa 0x208c59c85150682) (w 0x168441585390bca 0x237c38a894f0c02 0x1eac5b888270eee 0x122c10a8459103a)) (q (w 0x128440f84b50f96 0xe9c3008b41153a 0xf12079cb4917d6 0x178441141af930e) (w 0x12ac2538336842b 0x154c1dc8b82874f 0x15a42a644a78a9a 0x15962f080f28957)))) (q (q (q (w 0x180621f83b31199 0x1202343c5690b2d 0x4340b5472f97be 0xa042d5410d8146) (w 0x1a3c32481f50b86 0x1cba0fac7e31042 0x26941e1833306ea 0x1ce640e8be10682)) (q (w 0x159441189011252 0x233640f84cd07b6 0x102436585c10b51 0x145c28c821103ea) (w 0x162c2c2853f0902 0x291c1ba838506f2 0x2bcc40387331386 0x208c26c88e70eee))) (q (q (w 0x20a440c88210aca 0x20942ab84cd07b6 0x1d64413882d119a 0xf9459f41f5903e) (w 0x5bc5a189ae870b 0xe142694517924e 0x129c1ba83c307b6 0x4041a08517104e)) (q (w 0x285c2f18815103a 0x178441189011252 0x207c0fa849f134a 0x145c3b2438581e6) (w 0x20b42f188150202 0x7d424f89a50916 0xe1440e80f3103e 0x24a439c821483eb))))))))) (q (q (q (q (q (q (q (q (w 0x128426683db1202 0xe1640f80f303ea 0xcd41e1c3ad0e5d 0x207c0fa84a1099a) (w 0x1ddc4e185a88a2f 0x26941998bf08a33 0x7d425083850a2e 0x29d20fac81f077a)) (q (w 0x59c22981130812 0x23e4268816f01e2 0x127c23484590e5e 0x2404587896d0f56) (w 0x7d440e881f14fa 0xdd45c041f581e6 0xacc2ed43858b0a 0xccc19a89a48a2f))) (q (q (w 0x20541a08ba68acb 0x103c2f085e31046 0x2074079882903ea 0x1ce654a891883eb) (w 0x16723acc3411039 0x103c360480787b6 0x1a1e54a86868d83 0xcda466c0ef02cd)) (q (w 0x177c0fa43b38766 0xdd43af40f381e6 0x129c19a872e83eb 0x10dc397475f9606) (w 0xd8c4744b3991ee 0x10dc47b4b3f87a2 0x2d261c7872e9687 0x172a5b8c21d0411)))) (q (q (q (w 0x2e062d485af0546 0x2d225c1cbab066d 0x45c5824ba7866a 0xe543af4b0582d2) (w 0x15c5e080908ebf 0x154c1ea8b190a56 0x2e443084bab91d2 0xcdc2b68a409723)) (q (w 0x2fae02b83d497bf 0x2d0a5f9c3990aa6 0xe442554b43887e 0x11fe06a847e8957) (w 0x13f25e2c3151789 0x5aa28ec51d034a 0xdd41ea4bf58202 0x29ce1d78a7297ef))) (q (q (w 0x2fe621181370911 0x165a1c8c39111b9 0x14ac40148dd8762 0x1dca5fdc33707e6) (w 0x2a7c19b47738662 0x23625fec56717b6 0xec43bf4bff8202 0xa5e15482968eff)) (q (w 0x29da600c8dd1005 0x14a4566477f8efe 0x301614a82fa9807 0x2fb23a3cb0f0e8d) (w 0x7440df4bed866a 0x18b41da8998837f 0x250423f848083a3 0xd3c1eb447f871e))))) (q (q (q (q (w 0x266620784529283 0x2072603c40f08a1 0x1dc45f34c09974a 0x20a42f288230a2a) (w 0x207c5e08827162e 0x128c1b6882b0f56 0x134422c89a514fa 0x15940a084d316a6)) (q (w 0x5ec41680f31036 0x3c42078ae88ee3 0x3c419c899695d3 0x29f41c7881d07a2) (w 0x5f42684b1788b2 0x206c2b281411817 0x239c4ed4c0d81e6 0x1b460487aa93b7))) (q (q (w 0x134c1b18c0987ae 0x50460684b3134a 0x5d4079881b0aca 0x1dc63b887890f56) (w 0x3036239897f08ad 0x301a3b8c17d0ee1 0x264c19c881d0ef6 0x134c2688459096e)) (q (w 0x3cc40d85650282 0x2dd23bdc771103e 0x303e40e8b75881e 0x1dea608c93105e1) (w 0x20b440f849516ea 0x1dee3b8881d0f96 0x29f415cc2b91055 0x304e3bd881d093e)))) (q (q (q (w 0x1eac1ea806d162d 0x15940a08a7d071e 0x30560b780f31036 0x305441585d70085) (w 0x15940a08c1309a2 0x20742d080f31036 0x200a021c82d0ef6 0x26941b68363154e)) (q (w 0x1eaa2ebc5650282 0x127c268816f162e 0x2c5e1c783d500da 0x175c5a4c49f1691) (w 0x3cc40d85650086 0x26ba021c77b0b42 0x1d7c3b240e981d2 0x133424585a1142e))) (q (q (w 0x3cc40d85650282 0x304e416877b0086 0x207460985e10571 0x285c1ca8baa8573) (w 0x16845d5c5e117f6 0x154c05388da9827 0xd341b28a170b3a 0xe5458c83d107aa)) (q (w 0x30562d085650282 0x13ec2d484490bf9 0x1ddc38a89c311be 0x2b6c411851309b2) (w 0x16fc60a88251316 0xae440e8c131056 0x134c266849f134a 0x15940a0877b0086)))))) (q (q (q (q (q (w 0x10e41680f31036 0xae61b1816f1811 0x50425b84cd09a2 0x1dc4079881b0aca) (w 0x10c4148b410662 0x5bc078816a8893 0x134424587648ee3 0xe5431886730ee2)) (q (w 0x1eac1eb83d100da 0x5041b185d7103a 0x20b4079881b0aca 0x10c4148b410662) (w 0x177c41445d78892 0x1c5a604c0430ef7 0x179458184d71552 0x20a42248b410662))) (q (q (w 0x3cc40d85650086 0x1d94604882b103a 0x504266848b105a 0x3cc40d85d70aca) (w 0x1eac2318b608e2f 0xce4036881d02de 0x15940a083d107aa 0x19cc5fa88148ecb)) (q (w 0xf5c31885e700da 0x1d941ca8adb06ca 0x207438b85df1056 0x10c41484491682) (w 0x175c26684d302de 0x3cc40d85650282 0x29f424f872e8087 0x175e49f8bde8893)))) (q (q (q (w 0x207a38bc3630e79 0x2f6c39e4765971a 0x1bea554c33106c6 0x12d43e588290916) (w 0x15940a08765099a 0x1bee02180f31036 0x11ac41582d517cd 0x14545918b410f56)) (q (w 0x116441385e51046 0x1bec5a0846b1056 0x179c3f788148ecb 0x5bc40f86310ce6) (w 0x133425a87cb09a6 0x1bec3b2881d0086 0x3cc40d85650282 0x2aa45d684d28ecb))) (q (q (w 0x207c37d8b410eca 0x3cc40d85650282 0xae44d246fb8086 0x128426884cd08fe) (w 0x15940a080430df6 0x2f12021c0f31036 0x9cc5e240f38a5a 0x3ce07982b98b3a)) (q (w 0x205a2b2cacd1789 0x2d74268880b05fa 0x1bdc377867312fa 0x29f440e840f0d82) (w 0xf74414882308b2 0x14b45ab852b0a4a 0x18d441386331056 0x18d4413826d0086))))) (q (q (q (q (w 0x303c3e546fb8086 0x134c266817d0916 0x14941ee88290df6 0x20ac31a88270a56) (w 0x209237dc0430c66 0x29f42b4881d1736 0x20ac31a882708b2 0x11d23b2c5550c66)) (q (w 0x2d14335897d1742 0x122c3e587890236 0x13340b7817d02fe 0x1bec2cd876509a6) (w 0x14ac41183dd1052 0x18d4413881b0a4a 0xf7602186331056 0x2d0441487650429))) (q (q (w 0x1bee319882b08d6 0x2c840be85d3096d 0x1bec26984cd0c22 0x9b41398b3716ae) (w 0x207c1ee85970b3a 0x20ac31a88271036 0xf76021882d0c66 0xd1419e897d16d9)) (q (w 0x46c5a28b1b0cd6 0x5bc0be87cb092a 0x207219ec7e31042 0x122c59688250efa) (w 0x208c50b833d099e 0x206c40f858f0a4a 0x2a54234842907b6 0x10143c486331056)))) (q (q (q (w 0x10041fe8b411052 0x20b431a882707ba 0x15ac59643458086 0x1df43088825166e) (w 0xcf4267848b088a 0x17845198823103a 0x2d043c48829068a 0x1014200842908d2)) (q (w 0xf741ed8a9507fa 0x18d431988271056 0x10c40d881f105a 0x1e2408d8b5e867b) (w 0x5f40bf87ab0f96 0x1344235893e868b 0x15b431643dd89a6 0x183e53e860f098e))) (q (q (w 0x2c6c2f087591045 0x1f2c3c4811b07ca 0xf740b7817d02fe 0x20ac19e881b103e) (w 0x18b237dc0430c6e 0x18041da87658c0e 0x28cc2a6477d94fa 0xe0459088250fc7)) (q (w 0x5fc1a2840706ea 0x1df440d893f099e 0x10c41386371056 0x202e1a08b1a868b) (w 0x178408d8823103a 0x26960b7817d0f96 0x18625b0c0ef158d 0x18425b6c38116de))))))) (q (q (q (q (q (q (w 0x2cb42b78625166e 0x20742078b6d104a 0x178451988291046 0x2694267848b0bbe) (w 0xcc41b584030f12 0x1bec1ed877d068a 0x207c41386371056 0xd1619e80431036)) (q (w 0xd0436084d90ea1 0x14943078823104a 0x207441485970a26 0x11ac53e8b410ae2) (w 0x3c4606460f88b2 0x20a440e840f0f56 0x178441185df0eb2 0x14ac48c88250702))) (q (q (w 0x183c266848b127e 0x183e40d881f07ba 0x134237dc3210b35 0x2d0449f8829170a) (w 0xae615c882b06da 0x2b644128ae70df5 0x46c5a2866b12fa 0x5fc24587cb0f12)) (q (w 0x134c266816f02fa 0x207c307882b0572 0xd1419e80431036 0x1f2c1c08afa8573) (w 0x1eac5fe8317104a 0x1e241fe83db1036 0x24a4396460f880a 0x1b8c41286190e5b)))) (q (q (q (w 0x208c3168a2d103a 0xf6c40d85d10bc2 0x2d044148a95095a 0x14a450b46e38802) (w 0x2b9c5968565178a 0x46c58a8381104a 0x1b8c415817d0f96 0x2d0430784cf02de)) (q (w 0x2a541fe8401095a 0x207c19e83450572 0x2caa15cc0431036 0x2e5c377433d93da) (w 0x159635682c2868b 0x183e19b83b90b2d 0x2e8a371c0f50e75 0x2d04414881d081e))) (q (q (w 0x10c319882b08d6 0xee45988b3e8e77 0x29f439d84d1075e 0xfdc319882b103e) (w 0xae40218635104e 0x5f45ba87ca8e77 0x207c3acc81d0ea3 0x1cec2698a630916)) (q (w 0xae431a882707ee 0x20ac3bd8043105a 0x1cee021882d0c66 0x2d74336894f15f1) (w 0x20a4268840f0ef7 0x24fc1f5881d0f56 0x207c2358a7d1682 0x1df622c873b0572))))) (q (q (q (q (w 0x207c5a08b851051 0x18dc41383f709a2 0x10c3be882b0572 0x209c1fb8aa9127e) (w 0x10c3be882b0c6e 0x20a23bec73b0572 0x1df449e881f0eb2 0x177c39d848b0572)) (q (w 0x11523acc77d099a 0x25f44a7847703ea 0x2d74078866b0cda 0x1eac08d881d08c6) (w 0x12d43e587591056 0x24f440f84cd0916 0x7d615c873b0efa 0x13e43acc28512ed))) (q (q (w 0xc0c4118815102e 0x1d2c5c085e10bc6 0x253c2308457065e 0x19b4249877b13de) (w 0x1d44078840f0cd6 0x2064410881d16ba 0x2d0441484290c26 0x50431b882b07e2)) (q (w 0x1f2c40f811b0f56 0x7d41fb882702fa 0x1cec3be893d0086 0x10dc56241f58572) (w 0x15c42b383370573 0x1d241428aa08e77 0x265c1a082148e97 0x1e240b7807701e2)))) (q (q (q (w 0x2ad440e87ab168e 0x20ac53e8469093e 0x116431a8633104e 0x205c08c8b5e8ea3) (w 0xc0c3e58789104e 0x1eac0be817f01e6 0x11a45a0872f06ea 0x20b425084d108d6)) (q (w 0x10c0fa881b0ea2 0x2d0439d8bb481e7 0x2c2440e473b8942 0x1cec1988bdb158a) (w 0x18dc413817f0f12 0x128426880f31056 0x10c40d8751105a 0x11a41e140f383ea))) (q (q (w 0x18dc41343c394fa 0x2d041e1882b0e76 0x20b425080f306d2 0x7d4021881b0ea2) (w 0x7d458b8a7c81e7 0xfac53e43c381e6 0xf0e07983c30e77 0x1c29483571321)) (q (w 0xc84181813b0b3a 0x10dc4ce8485178a 0x13440bf817d066e 0x11fe25083f708fe) (w 0x11fc3a8c3211361 0x209c25083f709a2 0x20ac3198637105a 0x7d402180f30786)))))) (q (q (q (q (q (w 0x16f44b5862281e7 0x15543b886110cd6 0x2b6c2cb881d16f6 0x18d4413852b0916) (w 0x1dc3d586331056 0x20b40bf87891036 0x127424f83370086 0x7d426684d30942)) (q (w 0xd044c443c381e6 0x207410a881b01e2 0x5bc3d5821580ee 0x101424e8789099e) (w 0x20b431a8827152a 0x206c07981f50086 0x1e2223fc3c307b6 0x206c0bf87ab042a))) (q (q (w 0x133c0b783c307b6 0x3cc0fa847f0942 0x12044918bd4842b 0x2b4c3b884090cde) (w 0x133c03b87ab07b6 0x7d4319882d0942 0x10143c4881b01e6 0x20ac1e18637104e)) (q (w 0x85640e8043042a 0x18d441385df1755 0x128424e849f105a 0x286409d43c3899a) (w 0xc0c20f84871466 0x5f45c18b2f072a 0x209c2678635105a 0x5041f883f7093a)))) (q (q (q (w 0x298a1e1c3c307d6 0x20b4413847f8942 0xf0c41586330c6e 0x10c0fa80f3042a) (w 0x3ce0ed85368087 0x7d62e385c50ac5 0x7e210ac12108e9 0x1eb21e1c6550cf2)) (q (w 0xbea29bc84308c6 0x13842a946798406 0x1dc62ab89c689c3 0x158a3bdc1e5048d) (w 0x191a3bec51f0a42 0x19123e5c123024e 0xcda40bc1250252 0x133440cc4b3095e))) (q (q (w 0x262615482fa9043 0x1fa6007800d0fd1 0x6fe012823f037d 0x1fa211fc2690489) (w 0x141c12247e98012 0x21e04382488a0f 0x1f324cbc0f10f59 0x2341ec49a58e16)) (q (w 0xf40e1824a938f 0x28ee0228a3a93db 0x2ce2550c02d0495 0x10fc5374ad3872a) (w 0x121c06a848094df 0x2656078899495cf 0x2be6234868714f9 0x2bee21f84370909))))) (q (q (q (q (w 0x2c2627185bb0bd5 0x1b0258aca9d08d9 0x11423b0c3410ec2 0x11b258bc47912fe) (w 0xec41ce4b2f8882 0x134259bc5530a9e 0xebc53f4b4187f2 0x1f3253fc3d507ae)) (q (w 0xc3c3f44b5d82e2 0xd944744b6f8626 0x143c0e14b758a0a 0x7841b8802096f7) (w 0x75c0e14021816e 0x2e0e0db824486e3 0x2e1617f82fd0fd1 0x1a60ab822500d1))) (q (q (w 0x2e3608d84bd02d1 0x17662d9843b0bb1 0x1dfa252c4a50909 0x27542c24b9797ca) (w 0x2e6e1f983d093ab 0x26a24f8c9f10b51 0x3925d0c19704be 0x8b429f42af855e)) (q (w 0x23ac395858709fa 0x1dac5d1c62f1366 0x121c21c83b29757 0x2eb61b083b38912) (w 0x92a5e2c20117b1 0xbc25eac18b0312 0x28ac1774bdf9416 0x8dc50582ec9457)))) (q (q (q (w 0x154c5b8854c9417 0x2f9e393854096e3 0x6a450986a70589 0xf645d683d48d4f) (w 0x30261ca8552975b 0x68e0d581a313d1 0x1e320d5c4d90b51 0xa142d64c0f84ae)) (q (w 0x30562aa85509827 0x8d416281e5150d 0x305e14282be950f 0x15e228bc6290a2d) (w 0x79460a4629844e 0x109c21c84869833 0x121a60ecb251837 0x278430e4c1f8916))) (q (q (w 0x293e1a78a4e93c3 0xfcc401836507ad 0x308613e82ec87e7 0x308e26984af0281) (w 0x14fa612ca7309a1 0xf72613c1ef09b2 0xd3449f4c298e76 0x180438b893e9857)) (q (w 0x30be39d84d0985b 0x18bc5344c31899e 0x30ce1b2835694d3 0xd5a14ec2a90539) (w 0x18c4f44c3586c6 0x36c0a44c3780c2 0x13642d54c39823a 0x153c1d885529877)))))))) (q (q (q (q (q (q (q (w 0x20403a8790987b 0x31061a083c6987f 0x8ea621c3e50b19 0x2044d746998d32) (w 0x257e0d4895e988b 0x1f42623c10108a5 0x1f6a624c8490232 0x153a625c8550232)) (q (w 0x4045634c4d8ad6 0x30f4314854e989f 0x1d0e3a186308c53 0x1e7a628c6450d19) (w 0x243634c5384ce 0x9740044c55801a 0x9743ff4c5784c2 0x243f64c5984c2))) (q (q (w 0x1d9c1e24c5b801a 0x62c0c482448ecf 0x2e2a62ec00d0012 0x2e2e123824500aa) (w 0x317262dc00f18b5 0x103c37c4c5d801e 0x7640e982448df3 0x3186113862c98bf)) (q (w 0x153a5d0c5731741 0x90a2b7c1fd0ade 0x26a2631c1d903a6 0x2a542ce4c658ad6) (w 0x31a62b3859898cf 0xbea635c1d30385 0xb940044c6d8482 0x297c43d4c6f85c6)))) (q (q (q (w 0x31c62df88b694bf 0x31ce3d185bf0f3d 0x20ea63ac29b05f5 0xedc0354c7789b2) (w 0x2b52056c0ad016a 0x3a1bbc38306ee 0x31e612e826105fa 0x154a63dc203166d)) (q (w 0x17945844c7d8406 0x1794273851098ff 0xbf462f8c5c9903 0xccc25b4c8385fe) (w 0x321e54e8c858662 0x133a644c2e50649 0x272a645c48b08b2 0x21a646c2450406))) (q (q (w 0x100c19b4087836a 0xa412443ff87fe 0x7f462640298046 0x324631a861c991f) (w 0x324e1248057041d 0x7640e9819718be 0x325e28a8586992b 0x262a64cc17f09a5)) (q (w 0x28b24c5c333152a 0x14942cc4c9b8566 0x327602e813a8a4b 0x24e264fca950999) (w 0x1a7437b4ca1867e 0x32961c084769947 0x13ea653c1350909 0x155c58e49f193e2))))) (q (q (q (q (w 0x7bc29f4b1d8c6a 0x24ae49582389953 0x17224abc46312ad 0xd449c45c98e9e) (w 0xe541ea4cab806e 0x13644768778995b 0x30362078c0c91db 0x32be42c84630f5d)) (q (w 0x178c41584631039 0x852658c8150f56 0x89c4d44cb3881e 0x32de16f8324996b) (w 0xcd42034cb984c2 0xeb45f84cbb8666 0x32fe329861c997b 0xfb202bc0570489))) (q (q (w 0x15c12443ed840a 0xfdc2028c3e80af 0x26643a385ae9983 0x75c1244747881e) (w 0xcc41f94cc383b6 0xcc41d088ce87e7 0x331e29689ca998b 0x8e2466c1711199)) (q (w 0x1a3c36b4cc989ee 0x9cc13687e88d1f 0x33360f285509997 0x1fa2667c1190f99) (w 0x2472668c26b04e2 0x333411b4cd38946 0x33564cb8834999b 0x145a111c2230e09)))) (q (q (q (w 0xb45bd4445888a 0x1c1625e8af48a2f 0x1ffa536c63514d9 0x18cc35d47ff801e) (w 0x29ae31a8a6a8d77 0x266257ac4c1188d 0x12ec56c49998972 0x186625d861895b3)) (q (w 0x2d125bdc4bd1729 0x12ec5954b458986 0x241e25e89069657 0x2d6a360c4bb0d81) (w 0xda45544b5b82e2 0x2e562608bf49553 0x2dca4c9c3351325 0xcac20c4b738972))) (q (q (w 0x29fe21f8a7e8833 0x331a5fac19718c9 0x18dc4794c47832e 0x2ae63198ab891e7) (w 0x1b72594c3311651 0x13045c946dd8986 0x158e27685629727 0x1df258bc4b9162d)) (q (w 0x13b40fa477d89d6 0x2ba625e8ae883eb 0x146a0d1c1810345 0x13044ca451b89d6) (w 0x25ce25f8972932b 0x2b0a224c4690891 0x4245ce4c658982 0x2e1e31b8b868213)))))) (q (q (q (q (q (w 0x25604a8005012d 0x25e0828007020d 0x2ee2082c4b9180d 0x180453f41078c6e) (w 0x2ee60058bc4973b 0x2d7a407c4bb101d 0xcc45d74b5f8986 0x1d8625f8760975f)) (q (w 0x30325b6c4bf16d9 0x8742ba4bc58972 0x14003813a980f 0x331e26c84fc981b) (w 0x1426016850906e1 0x83a66bc31118b9 0x152402f8cd9843a 0x91402b8cd899b7))) (q (q (w 0xb7c16e8c5c99b3 0x337e6428c9e99bb 0xcc42bb4ce1954e 0x33961a084fe99c7) (w 0x1d82673c70f09b9 0xb745ab47618702 0xd044594ce985be 0x6cc4d44ceb90fe)) (q (w 0x179c14e4ced8376 0xa7600380230592 0xd5a671cce30a69 0x17c31e4cef998a) (w 0x33ce02d8b8a99e3 0x33d64598515118d 0xcd421c84070999 0x17c1044cf78666)))) (q (q (q (w 0x1bb2104c54f0a9a 0xcfc56a4cf98e22 0x153c61e857899f7 0x22bc28a88c299fb) (w 0x2f560078bd499ff 0x9741308c57001a 0x3400786c49a03 0x340e130825d18ae)) (q (w 0x24006800f0dc9 0x141cc863c9a0b 0x222c2df888e9a0f 0x342e1c085429a13) (w 0x912686c3db0c31 0xe040d74d0f83fa 0xeec035416582ca 0xbfc17e8c5c835f))) (q (q (w 0x166c1e6854c8777 0x33c0e082c89a23 0x103c2d44d13800e 0x2dce24a8b729a2b) (w 0x1b9449b85bf18a9 0x345e004800d001e 0x24006800f031d 0x1e7c1f2887a9a33)) (q (w 0x1f7c24a889a9a37 0x1f7424a88989a3b 0x348628986109a3f 0x28960478a2507b1) (w 0x20d2691c5bf1085 0x132c59f45378a6e 0x349e28a85fe9a4b 0x52406d80dd186d))))) (q (q (q (q (w 0x4543234d298296 0x1840a54d2b822e 0xe6c59240498092 0x29ac5008a6c80c3) (w 0x2c9623189989403 0x1222671cce31395 0x118c4794d2d86ea 0x2ede3198bb69a5f)) (q (w 0x29ea698c3f70b39 0x9845c14d3384e6 0x28741e680929a6b 0x4dc5c54d378aa6) (w 0x34ee1ca88e89a73 0x187269ec2031a69 0x18d42df85151756 0x131c3084bab8aae))) (q (q (w 0xa141604d3f888a 0x350e05480929a83 0x346265fccbf0b55 0x1ed26a2c2ad18be) (w 0x3c3d44d478982 0x1ba23d4c009001a 0x3526007800d0012 0x352e00780090315)) (q (w 0x3c00680090fe5 0x9cc0da82448fe7 0x21d40d488329a9b 0x354608c87d49a9f) (w 0x24226a9c169120e 0x265a5f3c1ef17ce 0x1d0411a49978202 0x113c2d747418b56)))) (q (q (q (w 0x24b44e18501058a 0xbb435b86b511d6 0x8fc5ab81ef0352 0x1b145108d4909b2) (w 0xa1468c81890316 0xc44181831518b6 0xc5418880089aab 0x31540068d549aaf)) (q (w 0x1fa43fb85e10bbe 0x355c18a83110bc6 0x355e1888315001e 0x214442687611095) (w 0x224a3b0c85310ae 0x4ac6a84d5989b2 0x189c26586109aa3 0x14b464485990b3a))) (q (q (w 0x1fda6abcd5704e6 0x243f48c551aaa 0xb8c2b9800d001e 0x177c6ab82e505c2) (w 0xc742cc4d558bc2 0x182e6ab860b1aaa 0x35560cf81e50489 0x1ed26abc07910f5)) (q (w 0x20f26adc10101de 0x91a6aec82f03de 0x357e0028025041e 0x212a6b0c11b0f9d) (w 0x33526b1c7af01e2 0x3bc3dd4cd59ab6 0x8dc48289069acb 0x35a600680109acf))))))) (q (q (q (q (q (q (w 0x3400780090d89 0x22e416a87bc9ad7 0x31560078c549adb 0x3bc03a81a9134d) (w 0x35be3d7878d10a2 0x22c26b3c0751acd 0x16726b8c8430352 0x130c36f4d7387f6)) (q (w 0x35d631a87788dbf 0x23326bbc1010585 0xce40174d798232 0x35f60f282349af7) (w 0x2f46bfc2830589 0x71c1528190817b 0x2acc5bd4d8189de 0x304e2078c129b07))) (q (q (w 0xf141a083811155 0x155c6544d85878e 0x304660884769b0f 0x2b9641a8cd515c9) (w 0x9226c4c1bd0a21 0x1d40b44d8b836a 0x134a6c7c12b1b1b 0x3646546836302fa)) (q (w 0x16f444683230c21 0x188e31086230c66 0x4640b184e519a9 0x19cc13488db0aa6) (w 0x36443e986230ede 0x1b458f86131006 0x327c2458bbd0aaa 0xd8c26980a702de)))) (q (q (q (w 0x2a3419b83650b3a 0x359a311ca9507aa 0x1d7c4a44d6783de 0xe6c2a94d919336) (w 0x3656386819c9b27 0x365e16982cf0c91 0x18726ccc3750e09 0x16a22fac5870bea)) (q (w 0x108c5114d9b8812 0x367e04489bc9b3b 0x91a5fbc06d17ed 0x22c4a44da1840a) (w 0x3696395853e9b47 0x2c626d3c39515cd 0x152c2444da9872a 0x18ea2a5c4230b76))) (q (q (w 0xe5458f4dab824e 0x36be66a8aec9b5b 0x35d26d8c1190fa5 0x166a6d9c5571b4a) (w 0x97c3fb4db5880a 0xccc3114db784ca 0x266a311c3f711d2 0x134a6dcc949072a)) (q (w 0x12bc1ff4dbb87f2 0x1aca6dec4d3099e 0x36fe440899b0256 0xb0a6e0cc370141) (w 0x335446c4dc399aa 0x36ba6e2c6b912da 0x168409589fb0c66 0x372618987f69b8f))))) (q (q (q (q (w 0x371e440899b1b8d 0x1dee178806d0ef5 0x372e251817d1239 0x373608981190fa6) (w 0x18cc4fd4daf9b5e 0x2e0a6d7c5a11b5e 0x371a6e7c1b71926 0x2ca26d7c84b1b5e)) (q (w 0x6940fa4dd187d6 0x17fc161858708ce 0x1a9439a81a5943e 0x1a9628a862f0eaa) (w 0xf5c35483db1369 0x92c0cf851713fe 0x24b44d981a48a2f 0x58c336866f11be))) (q (q (w 0xbc40f2851700da 0x222428a86a51266 0x217c126826904c2 0x69631788350fea) (w 0x67c178897513fd 0x145e123824903ca 0xb0a352c19f0489 0x24cc49682f11aaa)) (q (w 0x1b40b1866b0cda 0x1ed466a81a50a2e 0x17946e6888513f6 0x168441a8daf1292) (w 0x20d4524884b1b8e 0x32246e441a58b42 0xbba4dac17d1512 0xa14440812b1b8a)))) (q (q (q (w 0xcd45a44a49906a 0x28fc1cb8a669693 0x29f46c88a61041e 0xb54125888d1466) (w 0x58c6a0819f00da 0x2d243da8cd513fe 0x1ad44a4896d125a 0x373417786b30d72)) (q (w 0x9a412e88890c6a 0x20d452482850c26 0x90a4ffc84b1116 0x1b40b14243833e) (w 0x1ed466a8a3f8a2e 0x373417786b912da 0x20d4524828513fe 0x37224ffc84b1116))) (q (q (w 0x6944ff4a49861e 0xbc449a816c834b 0x1e4c0ba87b493ff 0x22026c8c26714cf) (w 0x27fa6d7c12b1b9a 0x9240f2806d1b46 0x29240e98daf048a 0x5d40b887930fa6)) (q (w 0xc9442587b519aa 0x6960d2816f1b22 0x18ea6c8ca7d0c21 0x33541604da381fa) (w 0x371e2948c689b8b 0x166a6e4cab315b1 0x173c3138dcd952a 0x375601283709ba7)))))) (q (q (q (q (q (w 0x14542ff89690b0d 0x2c0622c8b0092d3 0x10626ebc1410999 0x30e410a83a901be) (w 0x199c4be814b0292 0xea621785ca81bf 0x1acc4f78113164d 0xafa217cdbf15e6)) (q (w 0x12844cd45cb833e 0x30e62958c66964f 0x37665a38469099d 0x1fda6edc2850d65) (w 0x377612e82610622 0x32526efc1a5111e 0x223a6f0c1df18d2 0x28b41074de3862e))) (q (q (w 0x374e12280571ba6 0x133431683db1711 0x18142ff84590b7a 0x374c44486370a2a) (w 0x26cc44282c3033e 0x19bc2f288df125a 0x2b94466888b0cda 0x5c466a884b0232)) (q (w 0x1ed416a83170fa6 0x377c0d2888f062a 0x1a925c4c835111a 0x24b46dc82c3041e) (w 0x58c490866d15ce 0x145c036808d011e 0x4645c489491336 0x1f4c0b88cd51096)))) (q (q (q (w 0xc543da82d5062e 0x22346ef81a5111e 0x18dc6934517906a 0x1c2457280de8d4b) (w 0x233466a81710cd6 0x122c41a8883164e 0x20d43da82d50f6a 0x24fc1ac87d3111a)) (q (w 0x212c2508aa31102 0x145c0d2888f096a 0x212c52189f881bf 0x28fa28bc0df106a) (w 0x20d428b86b912da 0x1ed44da87d30232 0x1fdc644816f19aa 0x37c6ee8311062a))) (q (q (w 0x37e42581a5111e 0x1fda0d2c9331485 0xd742914517862a 0x1aca291c4fd0a02) (w 0x18c43568283017a 0x1c3426e851c817b 0x26d631d86450caa 0x166c4d883b9066d)) (q (w 0x2a8e010859e947f 0x35ca572c2d313d1 0x3f44da4b8984ee 0x26d613e82eb02da) (w 0xafc07e82cf15c9 0x6a405e89b5058a 0x18c4356890112da 0x79c0f687770e2a))))) (q (q (q (q (w 0x2edc245842e817b 0x179444242cf850a 0x26d60918daa885f 0x20d4509ca13085d) (w 0x37c35b8945103a 0xf541fc879295cb 0x36e4572806d00ea 0x24cc5798949103a)) (q (w 0x37c447888d0c66 0x155c53d888895cb 0x25145094d278aaa 0x2222509c2f10d6e) (w 0x122c5378a6b07e6 0x5fc1fc8dbb09a2 0x284c03680750f26 0x25244cd8ae5110e))) (q (q (w 0x1ac4499876315e6 0x37c40e883505e2 0x2234319884b1b5e 0x2f44ef4a13911e) (w 0x16843fa888310be 0x370a05ec63303de 0x1f41198a9105a6 0x220c42f86b3017a)) (q (w 0x7b46d788350fea 0x18cc31886ad03ce 0xb4e07b8da2817b 0x1e4a572c2330589) (w 0xf6c12b8b3f1932 0x1c443998585192e 0x188c444851509fa 0x374426b85550352)))) (q (q (q (w 0x13842a98551110a 0x2f44a4899b1b72 0x284c0f281ef110e 0x207441a888d0c66) (w 0x2f642580df111e 0x29f2311ccd502d9 0x32666188a13893e 0x2a426d1c17f1b76)) (q (w 0x79c0f681a70342 0xe4453e8dba9b57 0x1d4437879302fe 0x2f21c8c06d0102) (w 0x349c44340bd8bbe 0x1874204848b11ee 0x270c3b185ad0d76 0xbb412686b50d62))) (q (q (w 0x349e31982851416 0x5840af8a2f1421 0x1d0c4a4899b1a4e 0xa1444786331a12) (w 0x6a44f94a119116 0x20d435b89450476 0x36ec61283d493e7 0x21bc3c983f302fe)) (q (w 0x20403a83911982 0x36bc17989f300da 0x27ce41a82851112 0x1e4c03a82571415) (w 0x1d0c4a4899b1b46 0x284444689f30c6a 0x20d44458285111e 0x18cc167888a93e7)))))))))) (q (q (q (w 0x32fa167cd09111e 0x15442a9855509ae 0x18cc68482cf1b72 0xb3e4458285111e) (w 0x188a505cdaf0d65 0x222c1428daf0eda 0x794167888d0722 0x27cc0f78887106a)) (q (w 0x28cc2a94391903a 0xb3c44683911b72 0x27cc0f281ef110e 0x207441a884b017a) (w 0x28bc16140bd81be 0xe460f78742859f 0x1472311c9c113b1 0xa0c548864719ce))) (q (w 0x1d0e53e89268a3b 0x5044f9ca7d09a5 0x29f2508c4af0966 0x309626884d30966) (w 0x16ba65fcc691111 0x1d3c26d85ab0752 0x753 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(15,130868802688602808906743815),(16,8597119583838905966732),(20,96768768532615),(29,954875282531164297),(30,96218677321870),(33,11677712430),(36,85837127731335800146763787),(38,126033247002113479417102347),(40,6494024117452704669832),(43,96768768655499),(48,1058466323049701515),(52,544755278406032920444406988938),(67,792729753027223687),(74,113261375783055),(75,1491095),(86,435806883542358030672054009992),(89,114363102093451),(94,138550948839510),(100,127242468005662085500534803),(111,102266796630102),(116,680113918785617934),(121,1117024664621220017),(130,12618090910408166268998),(131,114852565094406983399596124),(132,673487741355767225429839192078),(134,47525417897482564647499575407050629134),(159,119859250954395),(160,14228791503),(178,2170450587824128617940608669106190),(196,91819019944070),(197,94018043199622),(198,98416089710726),(199,124804368777350),(200,14905419600110310195234),(201,92918531571846),(202,95117554827398),(206,194621209362531),(209,2089335797133173826439968242941962),(210,1878064270491967514),(213,13651113095330943262802),(215,1067447680156934282),(216,10847144907794660253702),(223,100067437764751),(224,1035923583082487942),(225,1035927981128999046),(228,7302553858654636807934968194465862),(232,9335151511563212128465),(250,2535600817311215543840439949131810),(251,10994736874783114616842),(252,10994736881380184383498),(260,8707921672960638042284),(261,1053944579064430763),(262,1053937981860438154),(263,1053944578930204810),(266,104575551798932480008347677),(267,15680218877804174196748),(273,130307833077937),(287,132502896591014),(289,792729753094307879),(325,11289668611578937106450),(326,11289920815357093109778),(331,102266796662930),(332,1089973376620331187),(333,1089971177462849682),(334,6863017558367844556935),(343,101715295772818),(348,70730278001255868624650444),(359,11437526308537525125142),(361,14351864157160289263626),(407,14794739153262386675778),(414,2535566148037980298539400262008846),(418,1544798451580813394),(420,12027664488512367419398),(421,12027736546106405347334),(426,72846340956976084891861126),(435,69520577260741613749321862),(440,1049465169229701254),(443,2028466291749516073564784185065478),(450,911194901644447085988177117259),(452,12175256455500821782538),(453,12175328513094859710474),(454,12175328519691929477130),(456,4722848419710780194863),(467,121510733349021),(468,67798133153083089578344858618671038514),(473,986403230916870298),(477,102816149790888),(481,2150183023526277184971203076702218),(494,139104932724896),(496,76473708761179823231574216),(502,1062978716488294539),(503,116562259992721),(505,9298244509316563935374),(511,14228791441),(523,916177787583101432530488442964),(524,282280555275775397087943393298),(525,12470512453668838203410),(535,16308289622),(546,16443654365),(548,1121529362820833482),(575,1139543211574493391),(589,247616118703174372530829410332),(594,1139531116342476954),(595,9298240006267967611082),(597,1085496717980852429),(621,194620672491619),(622,194621209395299),(623,136355079839911),(624,1094503917571096746),(625,15705358563),(626,1859767),(627,16242262243),(643,1049465718582927530),(644,128106460790951),(651,139100301885526),(652,4722888963654916227154),(653,2454431560583041301546289728946210),(654,267898457993624269404040377557231543195676208783245318),(657,891425031574052344718489354278),(658,1121528814205984944),(667,136351656386614),(677,604188190085763263703031169171),(689,2535581007851665260734022372622370),(690,1950089428668301334),(695,1139539913509036205),(728,1103515515208163498),(740,15053101674829869383732),(741,1396207697464320050),(742,1139547611231781084),(747,9335169527061300281544),(748,136355885244596),(762,7708226811946787259666526789640240),(768,14832836817),(773,16980582641),(775,8892375600151817486536),(780,100949254004974105169363023),(785,9298276008124199911580),(788,1135039063265132714),(792,28992077918),(796,1819525176280154224),(797,14351864145614343323654),(798,1035941727305842822),(799,14499438098204019736582),(800,127242025229758921382625287),(801,2312442300355490579888528234397714),(802,14942159955973048975366),(803,15089733908562725388294),(804,15089887040847405711394),(805,62262926697436830622728206),(806,1616823056242884630),(807,1292559484488826894),(808,3547451),(809,3121523),(810,14315123789751604543522),(811,14499591230488700059682),(812,14647165183078376472610),(814,3481873),(815,3514641),(816,3547409),(817,14499591248083033849922),(818,3449113),(819,3416349),(820,3514653),(824,4722789864667475034129),(825,3547423),(826,3187043),(827,3187015),(828,1058448728716075162),(829,1135006074023149614),(830,3219795),(831,1058448728581857446),(833,3285287),(835,1085496718383546573),(836,14647165200672710262850),(839,2711851),(840,3285347),(841,3383599),(844,4722789847075960176654),(846,3547439),(849,3383607),(850,13872496542763753201720),(851,31131869222130632009891854),(854,3547447),(856,3383611),(857,576512433309761562),(861,1711436585998639196),(862,80273610948675),(863,2777395),(864,103367400792108542938767439),(865,14942313105852063088706),(866,1035908187906162790),(867,1089951383434608754),(868,1080944184179867760),(869,15052993570294320398402),(870,702641815480746012),(873,3187019),(878,4169319985712998858769),(879,2914918868503589240846),(881,2332704912893443004169322554933273),(882,1116972981198831736),(884,1053922586415644778),(885,12507189738243388162054),(886,13208413754460270772294),(888,576512433309696026),(890,936862535235461255),(892,2596457949340327102683570799861789),(893,132506990543009),(895,3514715),(897,10537107514),(898,1558296054712582203),(899,1288077325875019802),(900,3394610777814538125334),(901,391845605993062425),(904,3383655),(906,3449191),(907,70730204205267426326708425),(914,3023211),(915,2973999),(916,35063092006408789468790858),(917,3481963),(918,2974031),(919,1089992070801293514),(920,576509136654090295),(924,1139543212648366292),(925,136903761993935),(926,8634058125577939419334),(927,309520072913306434920503533623),(928,287236849347309189185243791398),(929,1121528812058255520),(931,284755831186615783449415794710),(933,1670898687632924698),(936,132505715417249),(939,3088753),(940,4243016879570331844630),(943,76171255940846431783051471),(944,4908922549543368046539117016072206),(946,1139547610761887961),(947,12802463769505168965646),(950,157783878418458),(952,316950433158366410535554383914),(953,1058472370229600461),(954,4722789864667475001361),(955,28186771550),(956,28455207006),(957,11585348008035242688527),(958,2535600816102142132265419658395682),(959,623996742093032377856596467912),(963,623996742093032377856596476104),(980,98967590600728),(996,1414180314733232157),(997,15089733922307694616582),(1009,136905037275338),(1010,1950088878576943126),(1012,819754099772031030),(1014,837749804301860922),(1015,10551947485560401297437),(1017,927840490828922958),(1019,98967590600790),(1021,981864992377716826),(1023,98968060395688),(1025,9298244509318241714380),(1027,132506721845329),(1029,31133049948876929757298705),(1031,4722848418613416312911),(1033,1135006073687965820),(1035,14942272563556993163270),(1036,14832697501),(1040,118761216082077),(1124,196819561537603),(1125,196819561537571),(1126,10551960978765352484889),(1127,113813011112078),(1128,1612398074985767010),(1129,1360113478899417105),(1130,138554572283928),(1131,2941231),(1132,1288079525166710806),(1133,783720353071489158),(1134,1085495067505434827),(1135,3449209),(1136,1058472370498035912),(1137,13872496542763753201752),(1138,1035947773545725979),(1139,27717009502),(1140,1035942277397692616),(1141,3481959),(1142,38689869460746878073749542),(1143,1035907085977903119),(1144,1053958323832209555),(1145,4464634545523806421080),(1146,15200693644017212915768),(1147,1058466873409683663),(1148,119311240405195),(1149,977397681265098894),(1150,13392912720395093475376),(1151,11142297321521979711530),(1152,28723642462),(1153,4722789871266356789270),(1154,2482463),(1155,1288079525166710798),(1156,11142315338119512449038),(1157,1094477525801844870),(1158,113812742217870),(1159,8929278090550621724846),(1160,14020102025499160444981),(1161,316949224232551299505336025136),(1162,309521583996834513706558095408),(1163,1364642366287462414),(1164,1139543212648366288),(1165,7490080713748104462364),(1166,120960977207450),(1167,132505648357536),(1168,80273610948694),(1169,3481935),(1170,132503500562592),(1171,132505648308384),(1172,3514703),(1173,1508732266602610702),(1174,3449143),(1175,15532703475857474396182),(1176,2842939),(1177,3416379),(1178,2580767),(1179,1134987379708313724),(1180,2028448957264014187371642338213922),(1181,121510733422799),(1182,139102718124192),(1183,16980353224),(1184,936862535436583047),(1185,139102919065754),(1186,3481903),(1187,16912449631),(1188,1687647),(1189,2810167),(1190,1292563883072208918),(1191,3449175),(1192,2810143),(1193,28413003779752411122581526),(1194,3383639),(1195,316949224343168704206558650393),(1196,10737885233),(1197,2547999),(1198,626472622208433566263493066932),(1199,38689426680315922522431502),(1200,20106865603576428544311360690059599886),(1201,1544761063621574670),(1202,2810191),(1203,132505111175328),(1204,62481180355089345362587648679091830832),(1205,3416445),(1206,3514655),(1207,97312550895662),(1208,14315123807345938333762),(1209,255042247670909129261018431505),(1210,2580791),(1211,2176963526167573512214),(1212,1094504467595583658),(1213,139104395960529),(1214,3416411),(1215,2842967),(1216,1135022013384884302),(1217,1116990023025008686),(1218,8154402232965622792246),(1219,2744607),(1220,102816485294234),(1221,1135039612953878729),(1222,4868288370025977775842528279576590),(1223,11677720622),(1224,7674777888649368436870),(1225,113813212414112),(1226,3247018808625516978190),(1227,12214525975),(1228,12618090910408166268950),(1229,1785951),(1230,990912328639307915),(1231,1085481321395232934),(1232,13208413754460270542886),(1233,16643981407),(1234,55011880568462231627710489),(1235,28411527860064937077555214),(1236,9150670557827942449320),(1237,100617059377294),(1238,1035930179346415643),(1239,576512431497592846),(1240,132505715417264),(1241,3481969),(1242,14351864159359312551942),(1243,3383659),(1244,309521584070648513799190675530),(1245,2535600816102068336287974356025400),(1246,1040445877024571527),(1247,1414189110826229786),(1248,136351858475181),(1249,3449203),(1250,8634058125027579117706),(1251,932356186829086859),(1252,3383667),(1253,9298244509318241452204),(1254,76171219020309195453202601),(1255,8634062630277010899082),(1256,8486484158686758821927),(1257,37782916841616125547216970),(1258,13688060625574446301264),(1259,38690238422652149052342320),(1260,1135009373095297180),(1261,38690090848697360352739384),(1262,15503081558),(1263,7651246166),(1264,1697927436652413036),(1265,1400645325454360590),(1266,8633918497494601515146),(1267,2028448957264014187361744988487686),(1268,2028404384168011861222355525255174),(1269,2170465435547780508135207559380998),(1270,8486322025257252274310),(1271,3416435),(1272,35063091988392191936053318),(1273,136903157973152),(1274,8053899350),(1275,1630414672786972770),(1276,16711041110),(1277,8053997654),(1278,7651115062),(1279,3468253621326899757070),(1280,4612194984015327526960),(1281,13651153631026661179442),(1282,4243016879570600378390),(1283,8633913992245169733770),(1284,32342381569822541354450958),(1285,576512435121774642),(1286,138550948733084),(1287,9150422825756194070571),(1288,1121517817142968477),(1289,136904030511321),(1290,13208332681418425950255),(1291,16242229475),(1292,129207784136843),(1293,1058466322848465038),(1294,129207784038539),(1295,113643491664804369251631160),(1296,1139543212648317098),(1297,990912328639144083),(1298,932356185352691847),(1299,1058448728581857422),(1300,927808048926761015),(1301,2176968032516785356826),(1302,1139544862318485724),(1303,66526225309751),(1304,16710811702),(1305,2040035),(1306,3984978645767281827866),(1307,139104060407989),(1308,11745468558),(1309,262466865186225991416331493382),(1310,788221204657979531),(1311,8892326058356893155504),(1312,9335169527061367455956),(1313,1414193508872806426),(1314,13355929156954310008879),(1315,3416427),(1316,11275575382),(1317,134706416476306),(1318,6235720152578331345032),(1319,1085481323139809415),(1320,11326598117525976858630),(1321,788222854663643278),(1322,13355960682153647882282),(1323,65977879126102),(1324,1085497268072218825),(1325,1044962122311188519),(1326,132506722107441),(1327,9298248997517256466510),(1328,120411020452000),(1329,132505916866767),(1330,1058466323049865370),(1331,9664380961),(1332,113643491624267574021652505),(1333,1711436585461702748),(1334,13577366650333239574576),(1335,121510733488328),(1336,129207314825421),(1337,121510599155912),(1338,120410617782426),(1339,9150670557827942711496),(1340,16624574910307145563291670),(1341,132506990534832),(1342,16711885004),(1343,995414828620832910),(1344,8117553783566343815315),(1345,14832853192),(1346,930969599781064652067789275161),(1347,6288294749438710112992674367979542),(1348,12148146336),(1349,1914089222441615402),(1350,132505044336838),(1351,12349341745),(1352,16616688732438838669006218255830958086),(1353,16645005533),(1354,16174973137),(1355,14497194144),(1356,16644677792),(1357,12349448352),(1358,14765596832),(1359,139104060383445),(1360,896312544523829383),(1361,72846488431829688939323532),(1362,1085496718383251629),(1363,1058466322915647686),(1364,9335137988668561154249),(1365,819734300642893839),(1366,819750799357165583),(1367,98416760938634),(1368,1288077324331466777),(1369,2842911),(1370,14765629585),(1371,4722911482202540408888),(1372,4612231017210527285304),(1373,4722789871818260496410),(1374,9335151511563212071116),(1375,2028466290842674116885172300431366),(1376,157783878352922),(1377,4722789869065521545241),(1378,8634067138824709456076),(1379,28411823044005510519111694),(1380,1135037413930541228),(1381,8670992143371883397274),(1382,132506990739625),(1383,13356005721448725102666),(1384,1121528813870252208),(1385,8929282598548832723151),(1386,2028466291749516060052333485178886),(1387,24764219486),(1388,12765628834750780792861),(1389,9298244509318241820880),(1390,10551960980964577091606),(1391,85771570913304),(1392,1544765462205054998),(1393,1292563883072307222),(1394,93693780387187691868045327),(1395,120960977551507),(1396,34759975017706602023297038),(1397,28413003779752412666134554),(1398,576512431497625622),(1399,101166412464273),(1400,1035925232752582790),(1401,27918336094),(1402,1540279456911474743),(1403,25569525854),(1404,1121528814138884313),(1405,120411087610010),(1406,4722929496601989464156),(1407,269902967976462551764787347462),(1408,14764679249),(1409,76171182131347190535807180),(1410,8296213658008971232580548394459150),(1411,4722789853673566847002),(1412,74962403881183749829214386),(1413,139104597409885),(1414,14765654049),(1415,3514711),(1416,4722789852024635015190),(1417,38690090763120168722120729),(1418,1117013668431298720),(1419,27506309415048039130251290),(1420,114363102478471),(1421,2951834874649145196561),(1422,4612194984016132948048),(1423,132505044336775),(1424,15906570445),(1425,4722911475605470642232),(1426,103367622207080622914215958),(1427,16980353119),(1428,1035948324778795213),(1429,12765709907790410670109),(1430,8707921672962785788108),(1431,136355885293768),(1432,1121528814205984976),(1433,139104597410005),(1434,139104530301141),(1435,8670987648019868237962),(1436,73148683047312037668053194),(1437,38689094629935189986861085),(1438,14295892128),(1439,1035947225267167434),(1440,120960171901073),(1441,1058466323519676623),(1442,1288072926284955665),(1443,132505916833952),(1444,133055605498061),(1445,136345213673527),(1446,10551947470165225160721),(1447,136354006147272),(1448,120960238985361),(1449,13758603409),(1450,1053937981860438159),(1451,810743601982406702),(1452,14765260881),(1453,1288079527045734425),(1454,819740897712545817),(1455,4169319985712596197393),(1456,28411823044005510519136270),(1457,120960977158219),(1458,846817485871376203669716557846),(1459,990912328639324365),(1460,132505916792992),(1461,2951834874648943869969),(1462,264950301641537240492568870991),(1463,100066833702966),(1464,8670987639222433071242),(1465,309521584070549423607305682969),(1466,1049453076279804103),(1467,579425459663903088503338655944),(1468,63145348290971402350547985950191345693),(1469,1558314196654506013),(1470,114852675792885822756905011),(1471,12654889790523656290318),(1472,921139219441970303187357958226),(1473,1040428282691272873),(1474,102816552386614),(1475,124525262923408076350095440),(1476,132506722099345),(1477,792729753094414482),(1478,1288079523354746894),(1479,114852675792889122835538027),(1480,916150893263714542975009439826),(1481,4464503924086947323918),(1482,1288077325875019790),(1483,5111781311226121239406186403037387),(1484,76473450479738995181469900),(1485,1085481323207401670),(1486,121510599188622),(1487,1288077323928805393),(1488,9335169526511208620205),(1489,8620303888645783627377463232553007),(1490,4722789869065521537038),(1491,1089992070801252557),(1492,9335151511563212128460),(1493,2535600816706752625042970685202479),(1494,986402131404865678),(1495,626470808782878213465190285513),(1496,120960976576587),(1497,1062978719844114637),(1498,9335169527061367455961),(1499,563016481593081948),(1500,8929066404873044705419),(1501,9335169527061367455945),(1502,132506990485703),(1503,132506990485680),(1504,132506722107537),(1505,73450951463264434129682638),(1506,34760011924705551143452694),(1507,222108463186019),(1508,1085496717980950733),(1509,94569275564171),(1510,132503500488849),(1511,132503500464273),(1512,1630361895557636173),(1513,1058466873409495179),(1514,54408119017795615619891334),(1515,133053122240658),(1516,8929066404872709161106),(1517,1139543212648243401),(1518,1085497267132694729),(1519,166579971375130),(1520,133056679338189),(1521,14020102025498824941675),(1522,76171219020326789786992841),(1523,32644945066125572801159182),(1524,76171219020321841716207776),(1525,936862535503929483),(1526,9335169527061703000269),(1527,70730278001249820706291850),(1528,73148646153823889913397452),(1529,1058470171206344843),(1530,9150670557278186635437),(1531,114363101437967),(1532,1094495119531794579),(1533,76171514199766512648708300),(1534,1139543212648243404),(1535,10551947485560669921312),(1536,9298244509318241714379),(1537,132506990731433),(1538,1094477525197996179),(1539,1080994218401956011),(1540,1058470171944542378),(1541,14765654173),(1542,102265051635847),(1543,6862837375892594237487),(1544,28413151371721600143802394),(1545,111829918476942290041921591),(1546,129206173646957),(1547,11437499272096421175334),(1548,129206173147179),(1549,8929210536005851103378),(1550,73148092670419289255329931),(1551,120410080493661),(1552,1414162722278776874),(1553,995414278797525149),(1554,136903157612701),(1555,109412029912708484048576559),(1556,1139547609486712992),(1557,1139537714150498503),(1558,76473192162267170350948556),(1559,1121517268058628256),(1560,136903963304096),(1561,128108541304966),(1562,126458401448070),(1563,16616688715103144019930474951534026758),(1564,1121528812595126448),(1565,13651113095330943262770),(1566,129207784546474),(1567,113259361722383),(1568,100949106390486919353589774),(1569,111225898279992691517685777),(1570,4722789864668481716246),(1571,9298280541963685331113),(1572,927843788289327131),(1573,1080966175620202523),(1574,1085496717980573866),(1575,28412966746644430125793294),(1576,11031450212346624032774),(1577,1089968428347703312),(1578,1089970077414260850),(1579,98967926202503),(1580,810746351097077906),(1581,837768498281513018),(1582,810744701695393960),(1583,101716571013289),(1584,139104597278893),(1585,833262149740863630),(1586,576508583206928409),(1587,132506722140336),(1588,1139543212648366256),(1589,1035929631335964806),(1590,6899884020519520125071),(1591,136901614207111),(1592,8929278042715825545322),(1593,9298248963432396005392),(1594,73146911988722732079726738),(1595,8486321992267675230262),(1596,102816216899731),(1597,71032730812578761746538634),(1598,1058470170803527855),(1599,74962403921718345498804402),(1600,1053969871657287846),(1601,842274846956445866),(1602,1135028616763613340),(1603,1135026966354985116),(1604,136901010202784),(1605,10738180185),(1606,623994626140594960057253593254),(1607,1085496717980590253),(1608,1711436585663078508),(1609,70729023428980979902275750),(1610,1053944579802652841),(1611,111225898316026438285582384),(1612,1121516718302814368),(1613,1139543212648267957),(1614,914332989407846546),(1615,132505916866772),(1616,140212952286151590811827214222322659819554),(1617,2810159),(1618,104576031423286146071388186),(1619,990912328639144093),(1620,13355929156955920621615),(1621,16617053857904990317674203731435069449),(1622,1058466322915647630),(1623,1116994968142667834),(1624,95663484747822),(1625,856689267271199337875698573341),(1626,9150670554525783662760),(1627,100617126486176),(1628,100617059377312),(1629,1080981022584717456),(1630,599233709292125306170753269963),(1631,9335110974764626083926),(1632,132505177284623),(1633,128104850071694),(1634,8634058125027780444298),(1635,13208386729564038815782),(1636,91277773661069779199713294),(1637,1085467577835462710),(1638,91282607302564259926761486),(1639,819740898048262171),(1640,819754100107386934),(1641,120407261946010),(1642,1490967),(1643,1139507474493440168),(1644,8744810635517526139046),(1645,130305752514731),(1646,833266548190077100),(1647,76171218948268646261661852),(1648,41875570509836438329786362652700229788),(1649,5111781311226231937892171847663784),(1650,13208337187767973437478),(1652,833266548055834670),(1653,9298194954321929101383),(1654,74962293209700666021634215),(1655,579425459663898580501503492230),(1656,8486434613047034208390),(1657,792729752087707787),(1658,9298276032309361516649),(1659,8855410050012246818960),(1660,15237555602568321450054),(1661,17115838912022541379696567684838801414),(1662,9298240006267967209642),(1663,9150675058121249792105),(1664,98967926202510),(1665,1035926882221416550),(1666,1116991675178483832),(1667,1058472370161959051),(1668,1135040155125456982),(1669,13355924648408021327914),(1670,100953017158786137765634127),(1671,1058442681200779430),(1672,72846488553454369823391887),(1673,569508035411287266775788642451),(1674,13651113095330339184727),(1675,76171477310752275358351477),(1676,124806650757288),(1677,8929151952371149840465),(1678,9150566931049000927325),(1679,8929206002164486258781),(1680,1121530462130864233),(1681,9150404784419448447030),(1682,1035947225200017569),(1684,3166841946425577551089311086220187494791651334),(1685,15089733908563463725062),(1686,120410617364555),(1687,36574286196931022201479193),(1688,132506722099376),(1689,132506990534825),(1690,127005338452137),(1691,71032730772026571004960902),(1692,8080516174183870578843),(1693,8671005662968268054728),(1694,1058472918575866025),(1695,9187568547375361753249),(1696,11437499272096421175318),(1697,7711666852854114631814),(1698,1022418831984132266),(1699,778264),(1700,1053941280395296874),(1701,810742502403670154),(1702,1085463728873611399),(1703,8486430115490425069607),(1704,119857236893723),(1705,86446239585475346231984142),(1706,96768767647783),(1707,8929151935873978343439),(1708,8486484121854260568154),(1709,450583),(1710,8633913996085943459883),(1711,70729023428980979902242951),(1712,837755298705260571),(1713,12482723863),(1714,126450682748951),(1715,32342123247851515010088977),(1716,54408008319304680359378960),(1717,1035926881885814886),(1718,1117021357562339383),(1719,4665414766059296114221656133984288),(1720,9150620988537844391975),(1721,1085495067438088337),(1722,233104854622302),(1723,1396163716999208998),(1724,10551960980966120595481),(1725,6124994650490130194503),(1726,1360181098931675174),(1727,11437247068317056942099),(1728,14905496164052754554914),(1729,1292601818639646749),(1730,6774904233074746505169469876854798),(1731,109412398870107956040917039),(1732,8560329705973257461895),(1733,792729753027199111),(1734,10551960974367507300369),(1735,86441664500191848225308689),(1736,1121530463204769976),(1737,1058470171944239243),(1738,222109000056931),(1739,123617129618052973334986786),(1740,1558357077675171899),(1741,1666447868389384290),(1742,1094495670428459155),(1743,1040445877024596103),(1744,1058442681200525451),(1746,1914089222441812010),(1747,1058466873409659027),(1748,1058466322915647623),(1749,2028404386284037923464322595741730),(1750,1085496717511090311),(1751,5771845659),(1752,85767678812187),(1753,4612194984015730294826),(1754,132506990280849),(1755,1085466478122491990),(1756,15772246111),(1757,118761148645521),(1758,118757994504337),(1759,981855093282791474),(1760,203543699298603833271004418297796624095009789440016390),(1761,1396215943801528358),(1762,1396215943801528370),(1763,9335137998015349260457),(1764,10588913034053053702173),(1765,14698127514),(1766,132506990575792),(1767,70730683680984159992774825),(1768,126458535731405),(1770,1049465169229701263),(1771,120960776306895),(1772,136905372696736),(1773,4722884448507799199770),(1776,76473450259040070633119913),(1777,10537107542)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2546579,get4 s2546579 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2546579 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbc411d815d059d 0x145465f42cf8352 0x8e427f824d0a26 0x31a23a7c0150036) (w 0x644448239049a 0x13f428085130a2a 0xb0c6cb870f09ba 0x7b40f3851d0e9e)) (q (w 0x220c42f8887059e 0x145a167c1a90fea 0x9cc63445178622 0x145c28985151112) (w 0x1f403d86448a3b 0xea638783a88e9f 0x1d3a65fc5670b35 0x2d42673c7f510be))) (q (q (w 0x36bc1784d27880a 0xb0a6cbc6951266 0x24cc35682f102ba 0x2a526d1caf30c62) (w 0x374e2b38cbf166a 0x94412a8ce70321 0x8d41268dd31112 0x1fd44418d970476)) (q (w 0xa14445828304fa 0x37760d489de99cf 0x18c46efc6ad1b85 0x145a6f2c8351bba) (w 0x25a26e9cdd304e6 0xb3a4b4c7330ea6 0x1a4c35186b10e22 0x2c9c4b442cf850a)))) (q (q (q (w 0x221c6e98889059e 0x1382349c2851116 0x138644588851b72 0x17fc32484330b91) (w 0x1a4c3a98255143e 0x2224270851d059e 0x7940f38de51ba6 0x220c4438ddd19ce)) (q (w 0x222c13e86130fea 0xb0a167c835050a 0x57c0b082f112ea 0x7bc6cb823b1b46) (w 0x6a414289de82bf 0x14760bf8b4082c3 0x20d4167816102bd 0x147459e8a3e82bf))) (q (q (w 0x21bc3c9817f1b76 0x934660808100ea 0x7bc6cb823b046a 0xb3e21f8a3e82c3) (w 0x221c0b081a9085d 0x57c31b88891ba6 0x57e41a82851116 0x22320b0c07502c5)) (q (w 0x20d44258a2f02be 0x223405e80df103a 0x10be4968dc482bf 0x20d417685c98d6a) (w 0x13840d48a2a8d27 0x18dc2d08a0b1b5e 0x7bc4438dd31112 0x28bc41a869303ca))))) (q (q (q (q (w 0x37c40e884b106a 0x13860af888d017a 0x222c6d785c91485 0x57c2708a2f106a) (w 0x57e41a884b111a 0x133a270c4b51239 0x177c0af45c9927e 0x33540b087928d27)) (q (w 0x1ae428e816f12da 0x290c25089491862 0x20d41428dbf0d66 0xc5c3e941619b5e) (w 0x1ae44b687b5119a 0x18bc6d788351486 0x57c349888b02c2 0x2f406f881d1096))) (q (q (w 0x287402d8bac817b 0x178c05e40df8aa6 0x5860f782ec82bf 0x912349c2651bc1) (w 0x13642d746a399da 0x201e12688068d63 0x13645798a470a85 0x282e391852292d3)) (q (w 0xcda515c4a316a1 0xe045224a3f8a5e 0x2d065fb8540948b 0x24fa5a8ca7d099d) (w 0x2a546124bf78806 0x2f7c4844c31895e 0xb7c5244bdf83de 0x9c45244ce7817a)))) (q (q (q (w 0x1f82673cce7064a 0x280a676c7dd0b7e 0x29441464a03881e 0xc1418487e894a3) (w 0x5ac482823a860b 0x241604782488613 0x365e3f4852d107d 0x368e193832b08ad)) (q (w 0x67c11882490085 0x29426d7c24d00da 0xf4a528c1850186 0x2b8c3834dbf8672) (w 0x23401e4dd38202 0x37861a08a149bbb 0x1496113821f0a49 0x1e0a6f2c08f0495))) (q (q (w 0x103c5bd4de780ea 0x205e03e88169bd3 0xfec29682750b39 0x37ae040816a84eb) (w 0x346a54ded81e2 0x37be69586ca9a97 0x37c6007800d0279 0x1e6a6f9c0750f39)) (q (w 0x225a6fac79d0ace 0x2e326fbc7db0236 0x37c417d4dc99b92 0x19cc5c64df19a96) (w 0x6a44958c409bf3 0x314662881f89257 0x37ee27784eb0bf9 0x37f64408101106d)))))) (q (q (q (q (q (w 0x4f26ffc96d1719 0x37c2700c005000e 0x3c6b44df18ffe 0x4ac4174d698012) (w 0x283e50788b89c07 0xb12702c77d0b19 0x6a467249e393c6 0x381e1a0850099cb)) (q (w 0x382643b855710f1 0x34004800f0d99 0x2400786c88d9b 0x89c4e54e0b801a) (w 0x33ec22a4e0d8b32 0x8646a54cfb88a6 0x6a4663421983b6 0x21dc36088aa998f))) (q (q (w 0x37e66fc87008d83 0x383e1c0811b0db9 0x38464298d8f0f35 0x384e18a83111a31) (w 0x385618a83111a09 0x1f7c70bc119137d 0x242443b4e1990b2 0x7bc45a4e1b9092)) (q (w 0x66c13c4e1d90aa 0x20442442798332 0x303e60788549c3f 0x19aa710c1191689) (w 0x333c41741a5834a 0x1e3408c8782999f 0x389662582571c47 0x64a6d8cdb11095)))) (q (q (q (w 0x384444a4e278736 0x38a618188549c23 0x1e4c715c075135d 0x3400487fa9c5b) (w 0x46457647fb801e 0x38c62b38c029c5f 0x22b2719cc4915d9 0x4ac42c4e358682)) (q (w 0x19840864e379136 0xdc04f410d8ce6 0x38e603a878c806f 0x38ee3d98c491561) (w 0x38f6078807502d5 0x5a455880750f01 0x36366c687929c7f 0x390613881791911))) (q (q (w 0x1f144478b5b0fc1 0x249616f89249c87 0x3152704ce0910fd 0x342430f4e459572) (w 0x3292723c88f111a 0x3152724c1691566 0x39361898e4b861e 0x1ddc576894f16c9)) (q (w 0xe545b84b6581e2 0x2d962458b649c9f 0x3946189830f0ff5 0x822719cc451c65) (w 0xc5450b8e538ace 0x341a72bc5e91cab 0xe545b88e59943a 0x39761ed8aa69cb7))))) (q (q (q (q (w 0x5ac0b380811891 0x5e60bc8ce69cbf 0x339e42d812b1139 0x1d43ca812b0f19) (w 0x3412730c16b02ce 0x2f2a722c8131c8a 0x386445c4bcb8626 0x221468488f29c33)) (q (w 0x2ae445e4e639112 0x238c3eb4e659182 0x7bc45d4ced99da 0x155c6134e6790b6) (w 0x1e743cf87a30f1a 0x178c4464c278f36 0x399673288be9cd3 0x20470f812b10e1))) (q (q (w 0x39b60b581671cd7 0x9cc737c5291395 0x36c46c64e71832e 0x39d608d884c9ce7) (w 0x38142c54e778f9e 0x39e601681c09c0b 0x1e6c3ce8557192d 0x155c6384e7b8f46)) (q (w 0x22bc5c788aa98e3 0x2dc25c7c8ad1166 0x341e2f483951a0e 0x39f656e88d90fa9) (w 0x154a73fc55715f9 0x245c11b4e818316 0x1f6452287d0922f 0x276c3644e838faa)))) (q (q (q (w 0x21f2362c6c50dca 0x1e7a742c7a100f2 0x8a40d74d579aae 0x8a60c08d80835f) (w 0x31024cbc2b5132d 0x9414e4c41897e 0x325e31b8c96853b 0x344a67bc43719ed)) (q (w 0x13046274d1381a6 0x30e61998c38989f 0x37b26c0c1851b55 0x130457544bf897e) (w 0x36ae0b98e0e95d7 0x2a426c2c4b91b09 0x130c6224a91830a 0x2eae26c8baa988b))) (q (q (w 0x2c12261c4c30ce1 0x5d408646718982 0x2c1625c8cfa821b 0x34a267dc6331c09) (w 0x12ec6524d2982ee 0x2af62e78abc8977 0x1d1a25ec4bd1b1d 0x18d44eb44b98972)) (q (w 0x21d452f88e28e8f 0xcd45f749d790f2 0x10e64e784270872 0x352a52fcc97112d) (w 0x9c465b4bef843a 0x17f43be861c994b 0xb5c46f896b092e 0x2ae43bb8af3176e))))))) (q (q (q (q (q (q (w 0xa0428d4cb78b7e 0x16ac2ae855f081a 0x16fc26c8ca90a32 0x1ddc4e187790e56) (w 0x1d45d287c4881b 0x1e7228dcc730b7e 0x2e922aec7bf1c7a 0x1e0c3d28ba580ea)) (q (w 0x1e645d287ba9953 0x1e7c5d287c09b1f 0x1f0c5d2888c9bdb 0x14546c74ba58f42) (w 0x1d4c33985fd0aba 0x2e9447386310a36 0x2e942f48e631bda 0x9ec17d8cae9c0b))) (q (q (w 0x16b40f281130232 0x270c22582371c7e 0x1ddc4d789450ce6 0x1d412b87790c62) (w 0x1f143df87810b7e 0x112e23187a50f82 0x3b41f38def1b19 0x18c4716810d0ce6)) (q (w 0x1194233807504ae 0x217c3e987931112 0x112c3da87f51106 0x27a225cba51c0a) (w 0x26ba04fc09d100e 0x1a84001874f01fe 0x614150828b0d3e 0x270c28c85ab0656)))) (q (q (q (w 0x93c0fc40038eee 0x1e0411d82390d1a 0x3fc078815d0c8a 0x136427984f508aa) (w 0x363c0018187065a 0x45408b81190bd2 0x2adc2fe8ca91c7e 0x1d4c4a28673129e)) (q (w 0x1de431887770a36 0x1eea001c2b511ce 0x224c45987d716e6 0xc6f640ff935a) (w 0x1b2c24c8bb68007 0x116c480896d0ce2 0x1e9c3dc87b108be 0x13ce231878100ea))) (q (q (w 0x1f1227ac6f90f6d 0x118c3d287c109e6 0x45c4f440038006 0x30dc04e8d8d049e) (w 0x3ac085865f12da 0x240416b82d901da 0x220c3fa8ab9135e 0x2763c9807510be)) (q (w 0x34ac36584991c8d 0x1d8c23284671b1a 0x239c04e80ed12da 0x1e4c03a89af1202) (w 0x220c42f87d31116 0xc3da888f0fea 0x5f40bf8ba50007 0x1e0204ec5e702de))))) (q (q (q (q (w 0x1f12076c7a108c6 0xc0c04e410b88c6 0x358c715878c813b 0x38fc65482d98232) (w 0x13ce480896d1ce6 0x5bc0be817f013a 0x25b416c8e3e813b 0x27216cc9011952)) (q (w 0x3c456e409d8bc6 0x16b64918c408a37 0x7bc70e82570f35 0x155c56b8c968cbf) (w 0x134c59e846c8ce3 0x1b2e54c84070d43 0x22144448671110d 0x322c55c4671911e))) (q (q (w 0x32bc42546f9976e 0x32bc27a87a4900f 0x225a27ac5bf08c6 0x12545db49e996f2) (w 0x22344408a490fa6 0x12543e74ad7911e 0x103c59d4b73909a 0x2cee44d8d1d10b2)) (q (w 0x34143fb8463156d 0x231a5bcc7a91a2e 0x2a5259dc7df1676 0xdb43504ca9893a) (w 0x33d26c6c4d30b3e 0x2e9267acb231572 0x2e963d087c302ea 0x22726c7cb9f0f89)))) (q (q (q (w 0x3c45924ded9c86 0x1e540ba87b69bdf 0x222c5ad87dc9c0b 0x5d43c14e0f8f82) (w 0x2edc24a87a51c57 0x2e942258e051c1e 0x38b6480896d1bda 0x1ea43fb8b5b0d99)) (q (w 0xbf47168ca50ff6 0x24044b682ff0602 0x5cc5c64e3d813a 0x22743f08e3f80ea) (w 0x38fc3ee4e438f46 0x2d3271fc79f1132 0x216c44e8b4d81e2 0x5d425e4e638f8a))) (q (q (w 0x1ed43c9884b1102 0x215c5a68898897b 0x21525a6c7c10f3e 0x219c40288b5081a) (w 0x133c22c88e30bfa 0x10365db85bf0916 0x8245c78c271cc6 0x1d4c11585e9142e)) (q (w 0x2bcc52388e70ec6 0x2de2731c90112da 0x2d325bcc2cb05be 0x38b418985791cc6) (w 0x2a6471e8ba5097a 0x2d36480896d013a 0xd743e38abf0fa1 0x1acc23c80bf0036)))))) (q (q (q (q (q (w 0x103c4cc8105092a 0x147c2b1401b8256 0x6c44b88610ff2 0x73c267846d0852) (w 0x17f42458b730c3a 0x2edc2df83f91bf6 0xa7c35084f50df2 0x1d4c18d8c871bda)) (q (w 0x1ddc4a788e70ec6 0x24044b68af312fa 0x39446f787a88037 0x1ddc4a7801b061e) (w 0x37b416586f88037 0x6c1358313064a 0x341200dc90112da 0x2cec082c30f0626))) (q (q (w 0x383a00dcad70036 0x329400d88991c9a 0x274480896d169a 0x5c43f0401b9c7a) (w 0x2b5e0b887da90c3 0x17a45a18b8f0a2a 0x116423686cb0bfa 0x1d4c3b184cf153a)) (q (w 0x16fc5db88e70916 0xc042258adf10c2 0x2cee00d809d174a 0x39143d484630fed) (w 0x2edc2318b64969b 0x1ea440987f702e2 0xbfc18082fd0d9a 0xbf46824b65994a)))) (q (q (q (w 0x32945b28b7385fe 0x2cee00d809d1676 0x2e4c2518409194d 0x1e7c0ba80750896) (w 0x112e461888b0f82 0x2d9617f82fd18a9 0x27459d844b194a 0x23e4397444b8036)) (q (w 0x10346c74b3b89a2 0x2e3c3388113184e 0xc6c2518209123a 0x87c13c8a170af2) (w 0x8ac19285e9049a 0x239c3b187530036 0x24044b68af3148e 0x2742258ba51532))) (q (q (w 0x1f1443084f284f3 0xb745bc86f90626 0x112c5d282790596 0x1af424d4279813a) (w 0x3400781430a3e 0x103618d8e0b0012 0x368c72f81710935 0x1e9c3be449b81e2)) (q (w 0x13b428f849b0f62 0xcec24d44f38756 0x21e43df8081078e 0x126e1d584ed09e6) (w 0x1fd442f8cfb1111 0x103414f830f0936 0x116423685fd0852 0x133c54e851d07b6))))) (q (q (q (q (w 0x122c27683ab09a2 0x1ccc2df8bb70c3a 0x253c47387630ea6 0x25b43bc89230eee) (w 0xeae10f824d1202 0xc3c3f0886115b9 0x1f1442d881301e2 0x25b410f83ab111e)) (q (w 0x218428d43ab9202 0x223c3e2885b0fc2 0xb2c5bc86f90626 0x11bc1d58a89064a) (w 0x112c480896d0036 0xeae04e8279194a 0x1f7a206c17115b9 0x2164078840d020a))) (q (q (w 0x32941d5888d0f86 0x24044b6809d04f2 0x17a467f41058896 0x128c26883db170e) (w 0x118c078840d0fba 0x222c4618857117a 0x6c04e81050f82 0x112c480896d11ce)) (q (w 0x65c27282088037 0xb745a68d04820b 0x9dc00142798596 0x1b3468287a902e2) (w 0x9e4192830105fa 0x27400d892505fe 0x2b7c0b88e2a84f3 0x3522001c0030757)))) (q (q (q (w 0x164c66089090412 0x93411584a309a2 0x3152225cd1918b6 0x3c42258e51164a) (w 0xc524830f0f52 0x9dc10f809d124a 0x253c13b8ba50036 0x9e43bc89450eee)) (q (w 0x5d416c444b8036 0xc44687c30f42 0xc4c1138d8d080a 0x112c544832516f2) (w 0x178c00d809d04f2 0x15d46168bb48007 0x26641a088928037 0x34343db427988aa))) (q (q (w 0x118c26987bd0f76 0x5d42ae42d988b2 0x162a225c79d0f7e 0x126e2aa862b16b2) (w 0x225200dc01b1279 0xb643b089090d82 0x30fc11b8e1b141e 0x126c082801b0456)) (q (w 0x248c4b684bd0896 0x2404399894f128a 0x17a447387770ef2 0x88a00dca990456) (w 0x2cec5da86cb1686 0x128426884cf153a 0x24044b68e3e820b 0x93418b81050036)))))))) (q (q (q (q (q (q (q (w 0xc0c1928ca5062a 0x354a00dc003013a 0x133a082c90112da 0x112e25082d9976a) (w 0x103c10a848b05b1 0x25f424d844b0ff6 0x1b344738af30e66 0x145c62d8c551c16)) (q (w 0xc5418b824d0036 0xc18883250606 0x17a4362401b813a 0x118c004800d001e) (w 0xc5470a85170f52 0xc4400d82cb05be 0x250c3fd401b8006 0x1bc416cc1130242))) (q (q (w 0x316c3668d4903de 0x249418183171cae 0xc44115801b062a 0xe2f1809d0006) (w 0x6e26987170d41 0x310204ec557192d 0x2a6400d444b87ca 0x126e6d1885e8037)) (q (w 0x12f644384630f79 0xa276c4a109a1 0x1d5c47140038bce 0x155c65884f3992e) (w 0x20ac41288230b7e 0x98433d8829104e 0xb222aec199049a 0x19c617a80e981d2)))) (q (q (q (w 0x155c35ec9e111c5 0x20b44118cb10b7e 0x20a4413882b104a 0x1b1608d8b7e8d83) (w 0x26ac122806d0ce1 0x5f418d86c10366 0xc15a85e90aba 0xb7c0cb819902de)) (q (w 0xce472e881a8abb 0x1154621858d103e 0x1d6c4aa89b3164a 0x145407888e30ea6) (w 0x17a43d5882308c6 0x20ac40e87890b7e 0x19ec1388829104e 0x664001824d04c2))) (q (q (w 0x6cc33f46718aba 0x5f418d80430cf7 0x15740cb81990006 0x16fc279455d8ce2) (w 0x118c3df44f38aae 0x33d467f46719112 0x118c3dd467f9646 0x383c44c46c1910a)) (q (w 0x13ca37ccded0b7e 0x215c42a885108c6 0x214c3d7884b10b6 0x1c5e08c8ab089e7) (w 0x23cc2ab8d090f8a 0x31c445d4757992e 0x2e3c64b88f30eae 0x42c447475799da))))) (q (q (q (q (w 0x12f43608c970aae 0x312c558410b8eae 0x25b408588890f7e 0x240439987530ec6) (w 0x38ba085c4f311ce 0x2164279c7df01e2 0x21223abc88d0f86 0x115442683410ebe)) (q (w 0x238c3a989551332 0x21446b184630b7e 0x212c42d885710aa 0x1eae50b88590f5e) (w 0x310c37c875f13ad 0x31cc399875312da 0x145447988e71202 0x1d7c07f481b942e))) (q (q (w 0x1e642618875110a 0x285c40d88af135a 0x25ac3af89e881ff 0x19ac43c893312fa) (w 0x1f6c0788b9f12e6 0x22243ce87bf1896 0x3fc45688bd1182 0x1aec3e240ff942e)) (q (w 0x118c723481f8f82 0x1334245881f903e 0x1ccc3b1858d07b6 0x208e22c851511ce) (w 0x1eac07f86c10ce2 0x223427987c281ff 0xbfc1018cfc89e7 0x237c4718d6a904b)))) (q (q (q (w 0x155c231861d0ed2 0x345c4098e0b0f52 0xbf417f8d490fee 0x32bc2df86bc9057) (w 0x215c42a88510aae 0x1af6429884b10b6 0x195c357851b05b5 0x342463982a504b2)) (q (w 0x23cc6fd8ced0396 0x25b447387530cfe 0x1c5428a88cb1202 0x113437642db8eee) (w 0x1e943e08add09b2 0x2f8c44746af88c6 0xb6c25e86af1a12 0x1ddc38a88e70ec6))) (q (q (w 0x1f6a357c90112da 0x2224376c7bf0a36 0x1d8c4b68b8f0d5e 0x42c35e88e71202) (w 0x38bc42c410b9056 0x1f7c3e180f116e6 0x2d5a085c10b111a 0x1abe17e82ff104a)) (q (w 0x22cc4578cb70f75 0x33b416d87fd10c6 0x38ea16dc8e70ea6 0x46427a84c30ebe) (w 0x1e043d287c10f8a 0x119c2b144c388c6 0x17fc12d82d708ca 0x223c3c987b50c3a)))))) (q (q (q (q (q (w 0x130c46588c91a12 0x25b416d86c10a2a 0x24043a987630e2a 0x1eac50b88e70eee) (w 0x1efc6258ac285af 0x13cc07f82d71112 0x285c08586af0f56 0x5f40bf85e901ff)) (q (w 0x5bc00182b50aba 0xb6e67189a885af 0x24c54683f70efd 0xbd4164802906ce) (w 0x272c12280570a5e 0x17a433d81b31356 0x5fc18f82ff0776 0x30cc2ce402984d2))) (q (q (w 0xa740498a8d07ee 0x91412480570a92 0xccc4d88cde88cb 0x167426f8535154e) (w 0x1be430e446787ee 0x239c480876312da 0x16fc57386c68987 0x2bdc310861d0916)) (q (w 0x33ac03b899489bf 0x223c3d187c510fe 0x1f0c385885889e7 0x130a27ac88d0fbe) (w 0x118c27944c389be 0x130c26fc88f0f8a 0x794102854909ea 0x130e2aa80030086)))) (q (q (q (w 0x130c1238a1d0125 0xb6c23281b908ce 0x283450b89a9044e 0x9a4014831f0bd2) (w 0xb5c0be817f0086 0x2dca16bc00302de 0x119613088251056 0x1194233c0030085)) (q (w 0x33a2232c5e9142e 0x119419282ff19ba 0x1aea232c2d70006 0x22f446084c38916) (w 0x13ce22c8823099e 0x39ec085817515bd 0x239c3998763171e 0x206c0b887d68217))) (q (q (w 0x42c07f8adf15ae 0x17a415a826104ce 0x42e12680030086 0x42c3608af709e5) (w 0x42e16b85e9049a 0x1f0c3d0817701fd 0x98415a810b0fbe 0xc02185e904ce)) (q (w 0x341468b8d2e81ff 0x292468187a91c16 0x97413080ff061e 0x3fe00180430bd2) (w 0x207a085c67f1cc9 0x1164267848b15ee 0x5c428d44f38216 0x21643ef890112da))))) (q (q (q (q (w 0xc4c279888d0f86 0xb2c544846516f2 0x17a416b80ff064a 0x9a45448c5c81ff) (w 0x1a8a232c9250086 0x9b402182270436 0xc16b80ff08ca 0x146c3eb40038bce)) (q (w 0x3fe44288510f76 0xb5e44486ed10a9 0x1f0c42c851b0fbd 0xfa436144f3911a) (w 0x13d656b87be87d3 0x9a45068cb505b5 0x22b412b87988abb 0x59608d81648ac7))) (q (q (w 0x19fe2e284970c35 0xfa60c883e707d1 0x1f72351c11905dd 0x1f0a357c7c102e2) (w 0x385c45b46bd82e2 0x1aea376c7dd10ae 0x1d45c646f9892a 0x1eae42687cf0f1a)) (q (w 0xa40dca5f1135 0x5c4366481f8606 0x208e1d5826b0f52 0x912415c1e505d9) (w 0x9840d9882d9926 0x316c28d87a89197 0x145e18885170d9a 0xb5c27989db01fd)))) (q (q (q (w 0x36bc1f3858c85af 0x3e431d89a112e2 0x1be00a806f089a 0x26ba1f3c6c51649) (w 0x9ec074444d9ac6 0x1b40f2844d05da 0x145c0d989ab048a 0x194416b82cb0642)) (q (w 0x5bc480863112da 0x119c40f817d062a 0x1bc0b440e98006 0x25b438a89b315da) (w 0x24043bb87790232 0x1e9c3d887a50f02 0x1b0423185150f72 0x145a037c45f08b6))) (q (q (w 0x25b40b4806d1356 0x1d5c0378db11202 0x22fa037c80702de 0x5fc074806f0ce2) (w 0x207c001831502fa 0x32cc3fd406f88ce 0x1344366848b0942 0x1bfc5c383db062e)) (q (w 0x316c62a890111ce 0x32e43fb85e70a2a 0x1ea2074c3150622 0x34146b580e908c6) (w 0xc5465c8e0b0fee 0x207c001806f0622 0x67c503406f88ce 0xb5e56e87d681d3))))))) (q (q (q (q (q (q (w 0x159c65f8d111a85 0x26ac4658057053a 0x119450b82df0366 0x2e8418885e718ba) (w 0x1bc233822b04d2 0xe2f48003103e 0x33f2037c0831b41 0xf6c6df40838316)) (q (w 0x21244818870889b 0x8161028d9288bf 0x21ea233c3950c79 0x61c2d744f38682) (w 0x17c5f54517830a 0x163620786b08a37 0x266422a84f3115d 0xf861f0833689e7))) (q (q (w 0x19c6729821b1441 0xf4419883b114ed 0x2bc42ce46b18e7a 0x34c68982c903ae) (w 0x15431e46c5819e 0x88c316475780ba 0x1e9e1e6839c8447 0xf5a40fc38f0905)) (q (w 0x2952471c33907f6 0x23431e48f386ea 0x10740a04955872e 0x275e260888692e7) (w 0x23f24f0c38f14f9 0x23f63178d870aae 0x2eb24f4c5931511 0x95c5ef4a49872a)))) (q (q (q (w 0x46444489d700ea 0x298c6068afa94bf 0xf843508b2702fa 0x2c7c1fb8a4f0efe) (w 0x2e746dd4a779292 0x2b7e0bf8ac38a3a 0x23f647e8de30fa5 0x2b7c3c9825714be)) (q (w 0x212c44484d90a2a 0x29dc26089fd110a 0x17a42f189a3056a 0x139468389d7131e) (w 0x95c47e4a779292 0x275c4448a5f0a2a 0x212c6d88a3491fb 0xfdc2cd8555131e))) (q (q (w 0x128c6054a5f9292 0x28241268a5f15ef 0x23f458f83f706ea 0x212c3c984d903de) (w 0x275c26089fd110a 0x17a42f189a3056a 0x2524044806d131e 0x25240028e4f14ee)) (q (w 0x534530408989ca 0x29240a08c0d1686 0x6e40478a07195a 0x2264a480050112) (w 0x1afc1454a098606 0xa8421680c7082e 0x17fc2d48c3b020e 0x2e8c3ad87450ed6))))) (q (q (q (q (w 0x28244a38d090aae 0x221444484d90a2a 0xad431784c113fa 0xba42f189a308de) (w 0x17a42f389d70112 0xbfc004428b931e 0x1e1c600852f05fa 0xa2c58f83f70606)) (q (w 0x17a46e880890bc6 0xccc252428b9292 0x290417c83070bb2 0x1dc220bcb270c5a) (w 0x221444484d90a2a 0x105c4a384c113fa 0x268c15a862f180e 0x37442f389d70bc6))) (q (q (w 0x9346f281e50bd2 0x23c04481b90492 0x22216c9490516 0x293c1328787060e) (w 0x9240fd842d07ee 0xa2c0dc808f1bca 0x25242f185e91ba2 0xbe42a941b98112)) (q (w 0xfc41d984e5072a 0x2240dc83951632 0x50458c40899292 0x226044899a8373) (w 0x2482145c9b91115 0x1304442442d8982 0x1d6e26088888d7f 0x212c3c984d911f9)))) (q (q (q (w 0xc0c28e84c11116 0x178c4d189d71292 0x222a3b5cb27131e 0x1dac4a384c11756) (w 0x268c4eb85e7131e 0x1dae35f875b0bc6 0x3a3b8c3150ae9 0x29042ea83151196)) (q (w 0x17562f187710c5a 0xa4c17d8c07082d 0x266c4a48b49026e 0x2d2459385d50bc6) (w 0x10b44cd85e71292 0x324220bc76b0112 0x155c56789b70ec6 0xce467c45d589b2))) (q (q (w 0x24ec08383d10ec6 0x1dae26c8ae70916 0x34243b583750ba9 0x105c4a384c11116) (w 0x25244eb85e31346 0x1d6c35f899b0bce 0x2b9a20bc089085a 0x105c1ca875f164e)) (q (w 0x179c50b8089085a 0x307220bc9491336 0x12222eac00b0272 0xe5c3ab876b9836) (w 0x105c2f3899b0016 0x6aa20bc9490112 0x194e317861b0ca6 0x18bc29e87250b09)))))) (q (q (q (q (q (w 0x155c4ea81aa8a7b 0x89c5da41ab8c5e 0x2b4c2ba47258942 0x2d242508bb50e4a) (w 0xcd41d8872e8ee3 0x2cc2f3876a8f0f 0xfdc044842d072e 0x1b1247ec99b082e)) (q (w 0xf8429a8afb03be 0x26440538d731362 0x232c62e46c587ae 0x9a418183111243) (w 0x179c3928c350d8a 0x298c2688a7d17fa 0xfdc59480890942 0x1b1647e899b082e))) (q (q (w 0x29f46928db9172d 0x26e64cd83f71652 0x2cfc5378db917c9 0xfdc594891f09a2) (w 0x5fc04849d59336 0x298c24e833707e6 0xfdc59489d51372 0x29c63349fd9336)) (q (w 0x119c55380911866 0x2c1fb808913fa 0x26e4531849d11fa 0x266c20b86c513aa) (w 0x128c014855c91fb 0x1b144ea89b914c6 0x23f420b85e31336 0x30cc11e8c668053)))) (q (q (q (w 0x36e42338aa70aa6 0x127447e84e50052 0x1b144ea89b914c6 0x266c20b83f70112) (w 0x1dfc1b68c008053 0x2d3a044cb3f072a 0xa44a444178662 0x26fc49a81628053)) (q (w 0xa20b1c8491892 0x2cc24340298bd2 0x13043c94467872e 0x212a362c75b04ae) (w 0x130441a48fd8982 0x18bc30e49fd8052 0x155437d4a098b7e 0x17f43aa896b1412))) (q (q (w 0x277a37dc62f0b7e 0x144c37d87558982 0x11644dc880309e2 0x28243e046fb928e) (w 0x244c39a82d512d6 0x144436285130b0e 0xd440478025131e 0x27f431789bd1b3e)) (q (w 0x275c3ad855709ce 0xa2e260828a9227 0x1bec3ad89130d7e 0x29f44d18459085a) (w 0x13444eb89471692 0x12041ba8949133a 0x244e26080bc8df7 0x288c37d49b98052))))) (q (q (q (q (w 0x31b447846fb9372 0x35406b851107ae 0x1d6a06ac36306da 0x35435f80890516) (w 0x109c397846d06ea 0x11644dc86fb086e 0x25245a48a7d1346 0x3564eb84e7128e)) (q (w 0xa2e4a48db91671 0x2418c83071819 0xd4401285110a52 0x139c01485eb137a) (w 0xa2c06a87710e4a 0x12144a48b4914fa 0x10b45118912860f 0x25242338029060e))) (q (q (w 0x6fc28885ea860f 0xdb41b189b107ae 0x1dc4183843708da 0x29f414584e701aa) (w 0x13344a48b490052 0x155c26c853c81ab 0x1cd44b5861c8517 0x144c6c4898e860f)) (q (w 0x18bc53685850d8a 0x342218cc75b0aae 0xc1c18c453d8982 0x288c1e58307885a) (w 0xf6c317899d0902 0x275c2ab84e707f2 0x252406a83f70eb6 0xf2c2ea842c8633)))) (q (q (q (w 0xe5c2ea435186a2 0x107c1a883068797 0xfe41ed862f0632 0x275c2ab84e70282) (w 0xf2c06a83f70eb6 0x2ec40d543079292 0x130428a888b0516 0x3541fb875b07b6)) (q (w 0x268c29e89471292 0xc1c4dc41ab93ae 0x14f44a381ab0d7e 0x30642c541ab9346) (w 0x1d1434e89b3046e 0x1d52183c62f0e92 0x263c36283070b52 0x63c50d806d011e))) (q (q (w 0xf6c4dc8bd306a2 0x3541fb875b07f2 0x23dc2048db915ce 0x285c27884d71292) (w 0x268c29e81ab0ebe 0x6ae4a480d507ee 0x1d8c30e43078bc2 0x18bc26c8acf136e)) (q (w 0x13044fc43198aae 0x1844157844686a3 0xa2c18c85130b7a 0x26e409a8a2306a2) (w 0xf6c242848106ea 0x251c0a083f70eb6 0x6ac4a480d50e76 0xa2e18386bf13ae))))))))) (q (q (q (q (q (q (q (q (w 0xb042c282cb1a41 0x1d144cb86ad1366 0x23f414285af0e92 0x27f4014862f017a) (w 0x28944c742af8aae 0xe2218cc24d0d8a 0x191c36b8a0117a2 0xca40c1804b050e)) (q (w 0x2724567853f0b5e 0x155c5368733136e 0x31bc29986108713 0x263c1e68a391b16) (w 0xe2412686c50632 0xabc1e5842d0026 0x107c525835109b2 0xc1c35f828b0812))) (q (q (w 0xf6c1de846f13ae 0xfdc3ad89fd07e2 0x1cec4a383f90282 0xa2e0d5894901aa) (w 0xa2c3af85e1142d 0x252406a83f70356 0x35418189b881ab 0xb546a340d59336)) (q (w 0x1b12145c9fd0357 0x2c6421642af82fe 0xc1e4a4846715ce 0xb0c6ce89970179) (w 0x914047819f085a 0x26dc2a081e5048e 0x1d743a9898f0d5a 0x245450f824d055e)))) (q (q (q (w 0xa2c1ba875b0aae 0x119c18386bf0112 0x35401485e509a2 0x268c4eb89fd1292) (w 0x26ea18cc459128e 0x1d6c2f286bf0356 0x116418c83db07ee 0x275c4fe894901aa)) (q (w 0x3920d5c9471346 0x111c58480cb0556 0x237c2ff85bd02fa 0x1afc28a85850e6e) (w 0xa2c20e84850bca 0x133426783db0282 0x268c06a80290c5e 0x6ac531875b0aae))) (q (q (w 0x32e4eb89471292 0x1794268875107c1 0x39606584cd01aa 0x2bec584814d155d) (w 0x6ae2f2841d0b9e 0x1d6c4fe86c512c1 0x10b46ce89128557 0xa4155898f011e)) (q (w 0xa2c036894901aa 0x3941b188fb02fe 0x1afc6e881ab066e 0x134422c85e508ce) (w 0x32c06a8029099a 0x502072c9a31292 0x6ae1fb83eb157a 0x354065894901ca))))) (q (q (q (q (w 0xc1a065c0d50bbe 0x25246dc88f712e6 0x32e4cd80d50196 0x24413483bb0ab9) (w 0x128456d852f02fe 0x172a06ac0cb0946 0x144c17d851104f6 0x79414585ff1372)) (q (w 0x1ab44db88df0a82 0x186c3b787630ed2 0xdd423e875b0aae 0xf4427389d71316) (w 0x17ac29e834d154e 0x122c014862f1346 0x24ec250894713fa 0x127424f83371292))) (q (q (w 0x8f404840e58196 0x2fcc2a980a70557 0x30e41ca8cad0372 0xcdc49d84a117f6) (w 0x29f45308a33093a 0x2524065849f01ca 0xf441ba89d2860f 0x122409b842c8633)) (q (w 0x26dc56783751632 0x23f43b184090796 0x18bc39f861b0ca6 0x136449d89fd0916) (w 0x155c2f086bf06a2 0x28cc4a4875f13ae 0x251c183875b01ca 0x263a1c4c0cb0942)))) (q (q (q (w 0x6a40f28323048a 0x26dc280853f033e 0x136453087630e22 0x28cc3af89d70aae) (w 0x178435f83070eb6 0x27f4250894706a2 0xd9430883391292 0x127c53e849d066e)) (q (w 0x3941c485bd0196 0x28cc3af89d714d6 0x251c07283070eb6 0x32c24589490942) (w 0xf2e13d8dc48713 0x13642ab83890631 0xc1c3ad875f13ae 0xd4451985e10d7e))) (q (q (w 0x12844a3848b01ca 0x39606589491276 0x1ccc26982af192d 0x263c0d489a10e22) (w 0xce41a7842d12aa 0xcdc4a4893b13fa 0x1afc065849d093e 0x18bc31042af8eb6)) (q (w 0x32c25089470916 0x16f41e585ba860f 0x1da435688df0bfe 0x27f4014862f0ede) (w 0xc664d1828b01ca 0xa4435381ef11f9 0x9a466a8009131e 0x27f401480d504da)))))) (q (q (q (q (q (w 0xfcc03689d70d7e 0x16f42dd827b072e 0xc1c2aa859b0c3e 0xc644a3848b0a5e) (w 0x11ec31789d50a26 0x128456d8365151a 0x127424f83371276 0x179427180cb1292)) (q (w 0xc6453540d581ca 0xd8c15784230523 0x127424f83370916 0x179435f851509c6) (w 0x1d6c2ab89a301ca 0x12844a389d701aa 0x11ec14842af8196 0x1d6c28a82af07a2))) (q (q (w 0x122c4eb84e301aa 0x32c49d84a1128e 0x179435f89a31292 0xaac2a940d581ca) (w 0x9a4048429197e6 0xa442da84890166 0x6e46568355014e 0x127c19b8aa706ca)) (q (w 0xe5459f8a61093a 0x24ec07285e501aa 0x351a053c9490196 0x10b45fc80bd14d2) (w 0x122438880b30ea6 0x145426b85b509f6 0xce4053875b1606 0x3541ca8aa70372)))) (q (q (q (w 0x268c14585e50d7e 0x128424e849f0052 0x3944a480cb1276 0xa64cd80e50bbe) (w 0x29e19a841d1589 0x20a059c4630f65 0x1aa041c18f032a 0x32e05780b50442)) (q (w 0x32aa06ac54b1809 0x376087811101ba 0xe7a072c20113d9 0x188c1924195875a) (w 0x88654180a68373 0x290a145c3b50a99 0x239a148cd4112ea 0x18cc46042ab8052))) (q (q (w 0x33642cd42af8c6e 0x18cc31a88be860f 0x26bc03b87948633 0xa422f80291206) (w 0xa4095847486a3 0xf2e03b87a28713 0x10b646c8ab30711 0x304222fc0291201)) (q (w 0x119e01483810256 0x11f601481211821 0x7bc23344c18702 0x14f61398c8888cf) (w 0x152e01481a90d31 0x30922aec40309a5 0xabc46345cb82fa 0x188e1308c888c37))))) (q (q (q (q (w 0x18be014894d02cd 0xbca329c567177d 0x18dc43c469983de 0x18dc45a46bf90fa) (w 0x18dc44b46c59172 0x18dc3d046d79136 0x15760bf855c8df7 0x1c4645886371159)) (q (w 0x1cd631b83e50f41 0x2dea39bc2711911 0xc6430d473f9bf2 0x1f440b887b28633) (w 0x210c08d88cc8c37 0x1d5601487c30fbe 0x216c3e78d830f55 0x2dec3e8475b909a))) (q (q (w 0x22d46fb833c8ebf 0x2042a5433d8052 0x1e640d4878a8ed3 0x1dc60cb8e6e8edf) (w 0x39223d5c0ef1889 0x8040c548e78052 0x23f61268d7c91f7 0x240645681a9107d)) (q (w 0x1da64568769107d 0x1dda489c0770f19 0x25346f547778052 0x2aea48ac0ef0052) (w 0x1d9c239493b8052 0x59a3b3c0290702 0xa40b541678052 0x1146014845082d7)))) (q (q (q (w 0x5b20b4c02902d1 0xa423b416d8052 0x11d6014847488ef 0x1152239c02908e5) (w 0xa422b44558052 0x114e014845288af 0xf1223cc02908f1 0xa41e343c58052)) (q (w 0xf2601483c8878f 0x26324a3c029135d 0xa44d349498052 0x25860148ac692ab) (w 0x2b724b9c0291571 0xa458849758052 0x263e0148b12931b 0x18c24cdc029156d))) (q (q (w 0xa457946318052 0x1de60148778933b 0x2c1a4abc02912ad 0xa457649a18052) (w 0x10e01480429347 0x2c7210ac0290429 0xa447649a78052 0x1466014851891db)) (q (w 0x2bf2466c0291199 0xa46a949af8052 0x26e60148d6e936f 0x1aca4ddc029176d) (w 0xa46bc46b38052 0x27260148d74937b 0xe424e9c0291b65 0xa43a343918052))))))) (q (q (q (q (q (q (w 0x275601489fe8e8f 0x257a4b4c02912d1 0xa4495495f8052 0x1bc601486f09257) (w 0x4323bac0290ee9 0xa45b0410d8052 0x27f60148dda93af 0x245a4ffc0291c21)) (q (w 0xa408549178052 0x276e01489da8217 0x592500c0291cfd 0xa418441658052) (w 0x41601481048613 0x39f213cc02904f1 0xa47304a098052 0x3fe01480fe943f))) (q (q (w 0x1192206c0290819 0xa459144658052 0x292e0148e32944b 0x126a527c0291cd9) (w 0xa4001449b8052 0x13ce01484f28007 0x254a1f3c02907cd 0xa448149538052)) (q (w 0xa601482d69207 0x2dda16bcdff08bd 0xfdc2cd88e90762 0x29a608d862e94bf) (w 0x1d4536c1a912a9 0x9a43cf8cd51052 0x247c126816f04ee 0x178c420846b1872)))) (q (q (q (w 0x11da537c5e1115e 0x46c3f78a779566 0x1f7448f889902de 0x122c40c8a731506) (w 0x182446e4aaf86ea 0x298a46ec3f714fa 0x29bc47488dd155e 0x178c4fd85e11082)) (q (w 0x29da46ec3f70bda 0x254a537cb5b06ea 0x1784457495381e2 0x29da557c34114ef) (w 0x15ec59584dd0392 0x21ec46288a50bda 0x14e44014ab78e2a 0x2a0c24f838d0a56))) (q (q (w 0x226420d84810002 0x1b9c33a86d3156e 0x198c19789710e3e 0xf1c1ba840907be) (w 0x117455783c908ae 0x1dc43488a508c2 0x237443d817f0f3e 0x253c30587c101e2)) (q (w 0x455789948003 0x19b4337897d1246 0x1f04078816b0cd6 0x21ec0bf879f00ee) (w 0x64fc816f11ba 0x29f41dc86090b2d 0x600084d309a2 0x1f740be853d1c99))))) (q (q (q (q (w 0x91c02140018002 0x14ae0368079065f 0x33940cf823f0085 0x86c2cc851309fe) (w 0x8fe1a0826d044e 0x934134892b1051 0x1b9e0b78b948da7 0x1b9c544853d18a9)) (q (w 0x19cc38a823f0da6 0x22bc62086e10db6 0x178c4fd85e11082 0xf6c46e887b0bda) (w 0x10143cf80770002 0x646e887b0002 0x2cfa11fcb0f08a9 0x114a369c3f713c2))) (q (q (w 0x26e441746e795c2 0x6a44b1845491bb 0x2044ca496381ea 0x10a557c87f19d6) (w 0x33040cf8ab78492 0x23ac62084ff00da 0x2ae61a083db1246 0x115a000c5df0001)) (q (w 0x2b242cf4abb92a2 0x21da0ecc19703b2 0x37243e7416382c6 0x2b1e426884910a6) (w 0x1fda569ca831bb1 0x4343d64add9256 0x24ac32586e10f16 0x30fc66a83411882)))) (q (q (q (w 0x2b866a78954821b 0x2bb61908c391505 0xbfc5c28add1ad5 0x20ec4d681a495bb) (w 0x2f446e810d0052 0x43661f8cd515c2 0x2bce370867302d5 0x12041ba8afd878a)) (q (w 0x2b7429686110876 0x1784570810d05fa 0x43661f85e319aa 0xa1c3618c37006d) (w 0x64469482c50932 0xb34333892d0cba 0x18bc335866d0cde 0x1e443d9824f02d6))) (q (q (w 0x21cc42e87f10fa2 0x30fc0d48afd10fe 0x1e2c4058832806f 0x178c66a80371462) (w 0xdc57e8874806f 0x44c1ba8e270026 0x10ec24284811446 0x7142968c470c22)) (q (w 0x10a42f18cd50bc2 0x44c58d4037987e 0x1fcc0088bd90682 0x35ac3fb8d4b001a) (w 0xbfc01b8009001e 0x17842f1860b0b42 0xd0437984568023 0x7bc38540379572)))))) (q (q (q (q (q (w 0x1eec3eb88511156 0x10240b1c163006e 0x31342cc8ac50a26 0x2f418d821b044e) (w 0x1784519860b0022 0xcd42f18cd50642 0x13341ed810d187e 0x5f40bf8aed193e)) (q (w 0x58a008c00102de 0x144c2c784090412 0xbf43088447017a 0x440cd85d30562) (w 0x1784519822b187e 0xc840bf817d02de 0x133464f85e319aa 0xbe4428401195da))) (q (q (w 0xecc0898b8b1486 0x248c1e2837515ce 0x5ac335866f1266 0x21d43cc883b00ee) (w 0x2bcc620410d87b6 0x144c204803682c7 0x174c1588611088e 0x1b41238a391a96)) (q (w 0x182c05e8a0d02c6 0x4341ed8c9f02fa 0x2bb426680110086 0x5fc1908cd51872) (w 0x42f185e102de 0x2f4c0da8092806f 0x14b46238c8d144e 0x43630582ff0776)))) (q (q (q (w 0x312442481a51c75 0x43405e80371066 0x5bc2f180110086 0x2bb4190817f02fa) (w 0x465768a630002 0x134c22285950c21 0x168400883251bb2 0x11ac56940118002)) (q (w 0x165c3c38a7c806f 0x182401b84cb098e 0x4600085a10022 0xde12380250385) (w 0x2a0a086c31f0021 0x18340868dd9124e 0x1e44b140118022 0x1c2c424410d8682))) (q (q (w 0x1f5a0dac7d10f66 0x357a158c8510e16 0x94123821b0776 0x182c62385e10386) (w 0x86c1dd820e8767 0x311c1d98057048a 0x163c59643b38c16 0xac43dd444787fa)) (q (w 0x12666a889d48563 0x174e335897d08e9 0x20bc3f7840f0236 0x122c24c884d0f9e) (w 0x2f466a8447099a 0x5bc0f280010c12 0x29ec2a488e88933 0x2be4308454987ee))))) (q (q (q (q (w 0x1edc38b884c9017 0x2c3c22b840f0faa 0x13fc38d87190ce6 0x12640368249033e) (w 0x6d440583410a26 0x2f466a82b10a92 0x5bc0be831b0566 0x285c61c860b064a)) (q (w 0xecc10181e50bc2 0x6d600085a10022 0x126617282e318b9 0x28346988a1d18f5) (w 0x91c01281c306e2 0xc940da817d048a 0x178450b860b0932 0x42d080110766))) (q (q (w 0x9146ea8246836b 0x15ac0fe85990a93 0x6d62f083b3036a 0x21fc438840f0ebd) (w 0x361444343b390de 0x3104440475f8702 0x24d45c64ad39126 0x22043e9884b0f92)) (q (w 0x2134207875a8f93 0x290c2f188368eb7 0x1edc38b866b1266 0x5f40008d510faa) (w 0x358256ec01102de 0x1f5a570c16711b2 0xecc675834116f6 0xdd42394aed881e)))) (q (q (q (w 0x2bb45318a8d0916 0x266422b84590672 0x19ac336897d129e 0x182c20785e115c2) (w 0x5bc0be80010022 0x4456e884c95e7 0x2bcc2f18cd495bb 0x353a0afc15f15ba)) (q (w 0x2514491823b078e 0x20d4536888495bb 0x2c1e03a879295e7 0x2c463f7840f1b05) (w 0x2b746208aed1125 0x19bc6a7897d1246 0x2b760b583090cd6 0x2cdc50c800b18e9))) (q (q (w 0x30fc1ed8add03ca 0x14b46238d310b3a 0x5bc19082fd1be2 0x44305817f02fa) (w 0x16840af85e319aa 0x28662f08a330002 0x8dc34d896d02d5 0x2bb603a879495bb)) (q (w 0x28660af82ff1431 0xb1438f85a70a45 0x1c54166865716f6 0x844129897d125a) (w 0x19ac336862f0612 0x46c5c681a915e6 0x1ed441a8885160e 0x220c44087d30f26)))))))) (q (q (q (q (q (q (w 0x178450c888f0fea 0x5fc0be816f0bda 0x3354008860b0af6 0x286602180010bc6) (w 0x178c50c82690369 0x382c31a8812836b 0x2bce17282e31433 0x91401285e10385)) (q (w 0x103c39f41c3848e 0x18d444b87db1112 0x11644f78b908e7f 0x2e3457484d90cd6) (w 0x223c45988bb081e 0x33f444e87e10f8a 0x70c0eb85e1142e 0x1b439f824515e6))) (q (q (w 0x2a045ec4b13848e 0x70c0eb8d3f1a72 0x5f40b78af31626 0xbfc1818245036a) (w 0x20fc58888888387 0x2a0631a88970fb6 0x10d42ad82a31941 0x16a42d784570926)) (q (w 0x253c26c84750a7e 0x22cc4be8a4713de 0x7142f0866b0cda 0x204c207811b16b6) (w 0x1f1444788c11176 0x21b4454889d0fc2 0x335454082fd1022 0xa8c2198ca0886b)))) (q (q (q (w 0x115c22985590ab6 0x253c29f85a90b5e 0x19ac3368a4713de 0x27846eb443389b2) (w 0x64c31e8485083e 0x330c6c5887f1a7e 0x2a062f0806d00ee 0x291c2048d2d0a85)) (q (w 0x2a040b5866b0866 0x204c45981c509b2 0x1e8c44788c11176 0x5bc408886d1152) (w 0x366c24444338bc2 0x150c29f83750c2a 0x148a540ca4713de 0x34ac1248723033e))) (q (q (w 0x5ac558806d00e2 0x1364540866b0e26 0x1e7444488ad038a 0x219c70588b50f7e) (w 0x10cc31a88050fb6 0xbf417c84350bc2 0x8040fd830315e6 0x17b40e181e50406)) (q (w 0x6d40bf817d02de 0xc0c46241c399aa 0x70c45e84338c6a 0x1dc0b141c3836a) (w 0x22f443d88af1a36 0x223a0b1c79f1116 0x1dc0b544358606 0x70e2ef81c28e27))))) (q (q (q (q (w 0x70a30bc6171a51 0x1d40b541c38642 0x204486887a90cf 0xb3c2694a8180da) (w 0x2c4e4c383c69623 0x2b7258cc11902d1 0x71c11a4b1d80ea 0x2c8e0ef8c54963f)) (q (w 0xc3c0a78a4d18a9 0x9c462a414f8626 0x77462a4a4d864a 0x53e0b7830f029e) (w 0x3643988d7b0d8d 0xc3c62a829903a6 0x10dc0ab80670156 0x13441ff83010886))) (q (q (w 0xc420888b08b2 0x36f453e88c30c6e 0x2942055cb5302de 0x5b4009812b0252) (w 0x263406c896d0d8e 0x2a0414f82a708be 0x99c138882918aa 0x2bc05a806702a6)) (q (w 0xdbc1b18899084a 0x131440c84af0946 0x25c4e0814f0156 0x21a431b80031082) (w 0x230c3e0888b01e2 0x2d4c0b78dbd14fa 0xdbc35040678596 0x22f413b8405016a)))) (q (q (q (w 0x5bc6de8a7d00ce 0xb3c268406796a6 0x2be13b84050157 0xc74094c155016d) (w 0x29f435084d106de 0x53e5a9816f1b7a 0x5b40a9c6730c61 0x110c0ab811302ab)) (q (w 0x53c1ff80a50c02 0x222c078806700da 0x2bc45e86370f82 0x2d4c6de8a7d1186) (w 0x2a3c2c5406782de 0x289439982a30efa 0x21a4155898d1336 0x230c45e86371012))) (q (q (w 0x18dc0018841118a 0x10a418b88c3117a 0x29f422c83db07fe 0x2965a9816f1b7a) (w 0xdbc09482711c95 0xc4c05286a109a2 0xc420806705aa 0x230c05788bd0c6e)) (q (w 0x36f44458a7d01e2 0x19e3e0816f16a6 0x1e7a052cd810585 0x19e3e0806702ea) (w 0x1aba057c62b0b3d 0x360411c406780ce 0xa8e4b5899c829f 0xf2153c00b19e5)))))) (q (q (q (q (q (w 0xeb43d34a818406 0xda41b18aa68f4f 0x234e12b88d286d3 0x279a593c46d1641) (w 0x3624f3c461068e 0x24ea073c42501ce 0x2aec0b64425881e 0x252e4a584549653)) (q (w 0xff4343852907c1 0x1ce21f0c331066a 0x103c23c4687947e 0xf961f28b6a8e73) (w 0x2b523a5c74b1825 0x11e259cc47903e6 0x1b44ca4ab39566 0x2d3654683d50672))) (q (q (w 0x115a5a7c3af0739 0x19cc0b44b579946 0x44c5acc3c50dc2 0x245ea4b6186ea) (w 0x2c4c3894b6b801a 0x14c0d74b1380ee 0x33c2029c3d50162 0x82c1078005011a)) (q (w 0x25f408984748163 0x2d540028cf0835f 0x30ac39e420b841a 0xde01b8244841b) (w 0x1fba5aac3750e71 0x279a3f7c11b1566 0x115c08e811f0926 0x253c23c84731332)))) (q (q (q (w 0x103c335866d12fa 0x2ace66a816a93cf 0x114a5bcc24b0085 0x48458b495192a2) (w 0xd9439e4b17881e 0x6a4142874096ff 0x16ec2728c7e8e83 0x2e3e2508bf09717)) (q (w 0x1b9a5c8c4b117d9 0xd142284b97850a 0x1d962b68764868b 0x248c22983770789) (w 0x19bc1a1833b129e 0x1dc0b58b130cda 0x2e8614282c486ef 0x18425d1c0f11625))) (q (q (w 0x249c2e44ba58ba2 0x15c42b38ac48b93 0x2c02f8c749757 0x2cce2e88b329763) (w 0x1864620852b0f29 0xd0427d87191252 0x1c7c0e444fb89b2 0xde43a2866311d6)) (q (w 0x13ac2fc835f0652 0x27c41a287290b52 0x2eba1afc4d90682 0xde6250893f0992) (w 0x14ae1e289871689 0x12962408b610949 0xf122fcc3411745 0x248c266866387b6))))) (q (q (q (q (w 0x5a4473866f0916 0x1d40b447198702 0x1d1620784748e53 0x21324c3c06d128d) (w 0x28224f8c857178a 0x115a5b0cd511582 0x44c4d14ba3881e 0x2824570884c975f)) (q (w 0x15341d68b2c9413 0x118c0788452875b 0xe2c34781f695c3 0xe2e31a887e83ef) (w 0x1872347cb0f08ad 0x4044d14bb78546 0x1d7e3af83c4978b 0x26ac0d980570125))) (q (q (w 0x2f4e040816c97a3 0x1e0c3d280f10e25 0x115a5eac16f02fe 0xf0623c816d0782) (w 0x1de25f1c11b1199 0xfec2cd4be59246 0x9a4641832497d7 0x15545664bf38406)) (q (w 0xc943fb862103be 0x164c6664bfb9512 0xf141ba8bfb049a 0x1d8c5f9881d00f2) (w 0x18c415589290d3a 0x2fee17f83db08be 0xbfc13982fd0fed 0x16640ef87f69817)))) (q (q (q (w 0x2b246058a89064a 0x18cc5fd4c1185fe 0x1fdc29e8bfb911a 0x2fea60cc2ff1512) (w 0x30642c983ad1466 0x223c437848b1822 0x1e4c541893f0992 0xa8c5354bfb880a)) (q (w 0x304658381688547 0x2e0c2818aa50fed 0x2a961018db7048a 0x30663e981710f69) (w 0xc0460c417982f2 0x2a2c3bc417982f2 0x5e60bc8a669517 0xd4a533c5290b39))) (w 0xbfc3fb4353804e 0xc1985fa 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16712081522),(1,16644497536),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,16712081627),(13,9150639022733470064800),(15,130868802688602808906743815),(16,8597119583838905966732),(20,86446682307337513307734038),(27,8486322025807343861928),(29,954875282531164297),(30,96218677321870),(33,1425454),(36,85837127731335800146763787),(38,126033247002113479417102347),(40,6494024117452704669832),(41,586846450401634976841080094856),(43,96768768655499),(48,1058466323049701515),(51,16241279009),(52,544755278406032920444406988938),(55,1058442681200550027),(65,9298240006262598221958),(67,792729753027223687),(68,623996742093014357411377053903),(74,113261375783055),(75,1491095),(78,111225787635561995961163824),(79,673512227711312025688995889160),(82,51509613241051774149857492653679403030),(83,8966171583096624423118),(85,1085486821167988896),(86,435806883542358030672054009992),(87,9335137996365410992304),(88,8634112168222302503083),(89,927808049665204302),(94,12483739734),(100,127242468005662085500534803),(101,515044717463179285298995609736),(106,604188190085763268651303256211),(110,209530010094338696736556621852831749666599765115322385),(111,8670987648569691422859),(114,69520134529876093897367686),(115,4908882930020542737563478442295443),(116,8633913992243559088167),(118,1116971878398484496),(121,1117024664621220017),(127,10552573540341209940000),(130,8043483048051938164750),(131,114852565094406983399596124),(132,673487741355767225429839192078),(133,5111781311528574055189794104475704),(134,2089306092920087690501150726103057),(148,66800826171964430960697480),(159,119859250954395),(160,14228791503),(167,50180385245266858240042181398203031566),(169,2351232),(170,70370489188366),(175,136905372418209),(176,1414189110826254383),(177,599235523049731025403778433046),(178,264946674421302465400360058894),(179,157232310468630),(180,157232310468622),(181,157232310435854),(182,157231907782670),(188,704545),(196,91819019944070),(197,94018043199622),(198,98416089710726),(199,124804368777350),(200,14905419600110310195234),(201,92918531571846),(202,1053957225595887754),(206,194621209362531),(209,2089335797133173826439968242941962),(210,1292596318933803034),(213,1139544312092696783),(215,1878086262939410514),(216,10847144907794660253702),(218,16712081569),(220,76171477058551796005601436),(223,100067437764751),(224,1035923583082487942),(225,9187320821904978485377),(228,7302553858654636807934968194465862),(232,9335151511563212128465),(236,623994626214584623076549796009),(250,2535600817311215543840439949131810),(251,262466865186225998015146319882),(252,10994736881380184383498),(258,1058470171944280203),(260,8707921672960638042284),(261,8634112168221497196715),(262,626468390562241052337866662092),(263,1053944578930204810),(266,12765561280206010277917),(267,15680218877804174196748),(268,128105185681579),(272,8966171582546465898696),(273,9335151508263737630897),(276,1819518574713471015),(287,1932092624492609558),(289,792729753094307879),(314,1121528812259319953),(316,846820508149126327687409426454),(325,1058470171273437386),(326,11289920815357093109778),(328,4243016880121228509206),(331,102266796662930),(332,1089973376620331187),(333,1089971177462849682),(334,837770698042761351),(337,576529479364337756),(339,96768768565387),(341,3383424),(343,138554572284025),(344,8486340029205837439018),(348,70730278001255868624650444),(359,1085489020795486384),(361,14351864157160289263626),(363,576510782230208526),(364,626452067886721731470192517147),(365,623996742093032377854448730280),(386,842273197151985718),(387,72846414644858892733243558),(388,1734183115005916004366),(396,138555110064257),(407,96768432914478),(414,326709956584929202385507594057951587049486),(418,35063091961362347096424518),(420,12027664488512367419398),(421,12027736546106405347334),(424,539804123670973337397513945110),(425,113263121064079),(426,72846340956976084891861126),(431,175604977469897564060945623318035337723983),(435,69520577260741613749321862),(436,1058466323519627465),(440,1049465169229701254),(443,16617195864489124715944568878102921233),(444,76473487400253688368447649),(450,911194901644447085988177117259),(452,1558296054712647739),(453,1135020364452995150),(454,12175328519691929477130),(456,576519580135342127),(467,121510733349021),(468,8276139231400080858977336694308914),(469,10470162465),(470,8707921672962785812686),(473,104581381537576552160452686),(477,102816149790888),(480,7018560560291902968519433935601686),(481,2150183023526277184971203076702218),(482,1504246261309063182),(483,1504246261309030414),(484,1504245711217672206),(485,1134986279256711183),(494,139104932724896),(496,9335169526511544410281),(498,4169319983513774276625),(499,2454456315757160032593616063086606),(500,18777373889420711654804180977653661713),(502,1062978716488294539),(503,116562259992721),(505,9298244509316563935374),(511,14228791441),(518,1288061930967343126),(523,16644776141),(524,282280555275775397087943393298),(525,12470512453668838203410),(530,4722884447410435317786),(534,3394610782212584636438),(535,1896115502439653426),(537,1089973922818834545),(538,12550373462),(540,73148646149313139567640714),(546,16443654365),(547,72846451650959023888015566),(548,1121529362820833482),(549,100949475365900790123339790),(550,932356183070220359),(552,1540279456911474758),(553,1540279456911474710),(554,1540279456911376406),(555,1540278906820018198),(559,3506304),(562,1085468127054266414),(563,3948017612972643278895),(569,1558296054712647754),(570,1558296054712647706),(571,1558296054712582170),(572,1558295504352788506),(574,3394610777814538207261),(575,1139543211574493391),(588,1121498023853416620),(589,22951780374),(594,5131994389537595341755426757935118),(595,9298240006267967611082),(597,1085496717980852429),(604,34760233285634986286137366),(605,12765628834750780792858),(606,128650981490777),(607,10551929466763308433433),(608,32342160285471893740666909),(609,1711489362825257075),(621,194620672491619),(622,194621209395299),(623,76170813065816240798244896),(624,1139531112986681498),(625,15705358563),(626,1859767),(627,16242262243),(630,139102919458976),(633,846824135369716858559388114966),(634,131951865233441),(637,296755470419331802401930088609386265706575),(643,1049465718582927530),(644,128106460790951),(651,203417369329699),(652,576524531696156754),(653,114363102224523),(654,14765645969),(657,891425031574052344718489354278),(658,136905372786861),(661,24181431311140195959709710),(667,136351656386614),(670,136905372278944),(676,8597218666330316988586),(677,4722830383870988599310),(686,14497161361),(689,8855473062466562695215),(690,1950089428668301334),(695,1139539913509036205),(710,111829881547431942942285874),(726,15680196381248863199246),(728,1103515515208163498),(740,139104395919520),(741,16711811229),(742,1139547611231781084),(745,1292583676697788442),(746,1089991519904424075),(747,9335169527061300281544),(748,136355885244596),(762,7708226811946787259666526789640240),(764,31133049948876929757290513),(768,14832836817),(773,16980582641),(775,8892375600151817486536),(779,25943092630849457471620001501736549265350976479238),(780,100949254004974105169363023),(781,113260167282721),(785,136900943093920),(788,1135039063265132714),(791,2066283055127843782678),(792,3539072),(796,1819525176280154224),(797,14351864145614343323654),(798,1035941727305842822),(799,14499438098204019736582),(800,127242025229758921382625287),(801,2312442300355490579888528234397714),(802,14942159955973048975366),(803,15089733908562725388294),(804,15089887040847405711394),(805,62262926697436830622728206),(806,1616823056242884630),(807,1292559484488826894),(808,3547451),(809,1139543212648112304),(810,14315123789751604543522),(811,14499591230488700059682),(812,14647165183078376472610),(814,3481873),(815,594281947880267333963476230187),(816,3547409),(817,1504317179809054734),(818,3449113),(819,3416349),(820,3514653),(824,9335137998015013798062),(825,3547423),(826,3187043),(827,3187015),(828,1058448728716075162),(829,8670811988390934077609),(830,3219795),(831,114852675792889122365546525),(833,3285287),(835,9335137998014074421417),(836,14647165200672710262850),(839,1932092074401251350),(840,3285347),(841,9335137971074227364009),(844,11585037195888675905562),(846,3547439),(848,136353402126496),(849,172627285393437),(850,13872496542763753201720),(851,31131869222130632009891854),(854,3547447),(855,133051376877601),(856,614091105900292572028834799814),(857,70372704010266),(861,1711436585998639196),(862,136347495178269),(863,1117024662808698958),(864,126451958202457),(865,14942313105852063088706),(866,1117024664687747178),(867,1089951383434608754),(868,1080944184179867760),(869,9150666037733627265168),(870,810742502202245148),(873,9187564042676088807631),(875,1117024663614005338),(878,4169319985712998858769),(879,2914918868503589240846),(881,2332704912893443004169322554933273),(882,1116972981198831736),(883,26599578134316626766872598),(884,1053922586415644778),(885,12507189738243388162054),(886,94909606117824643493412911),(888,70372703944730),(890,936862535235461255),(892,14020088512500852285469),(893,1116971881083052048),(895,3514715),(897,10537107514),(898,1558296054712582203),(899,1288077325875019802),(900,3394610777814538125334),(901,391845605993062425),(904,1117024664419311718),(905,1288072926284922897),(906,3449191),(907,10551929455767185498137),(908,65285942272292748225888270),(914,9335169527060226580653),(915,2973999),(916,1288055334098911249),(917,3481963),(918,2974031),(919,1089992070801293514),(920,576509136654090295),(922,9150233649832362909775),(923,136900540366993),(924,12765664862997775466522),(925,136903761993935),(926,8634058125577939419334),(927,594277111070116713318106529806),(928,2353044271366085089298874074783786),(929,1121528812058255520),(930,12765664863547799822362),(931,563012083009585200),(933,35063091929836598069747738),(935,14942159963120948363279),(936,132505715417249),(938,10552654602935479500891),(939,1035941724151701638),(940,4243016879570331844630),(941,41875103893079294094929030718045937696),(943,100953940049925979601756174),(944,4908922549543368046539117016072206),(946,9335174026811630362829),(947,32342160285473544417697806),(948,594280738806801738289658585130),(949,1089991519904153746),(950,157783878418458),(951,8486322008206566809616),(952,9298244509318174343337),(953,1058472370229600461),(954,576504185160384529),(955,3440768),(956,3473536),(957,11585348008035242688527),(958,2535600816102142132265419658395682),(959,623996742093032377856596467912),(963,1090001416717295821),(979,981899631356141706),(980,98967590600728),(981,4722722297479931625497),(996,65893320060401534200184846),(997,15089733922307694616582),(1009,136905037275338),(1010,1950088878576943126),(1012,819754099772031030),(1014,837749804301860922),(1015,27506272499037494252404765),(1017,927840490828922958),(1019,98967590600790),(1021,981883686357368922),(1023,98968060395688),(1025,9298244509318241714380),(1027,136351924822074),(1029,9187577559523358736568),(1031,4722848418613416312911),(1033,1135006073687965820),(1035,122407096840666035289022479),(1036,14832697501),(1037,911198831170274988814479605808),(1039,8117553796213210980506),(1040,118761216082077),(1041,810745250981314593),(1042,9298240006267967332527),(1045,172634801659954),(1046,8633913992795529773222),(1072,1134992876326101017),(1075,1288055334098878481),(1124,196819561537603),(1125,8633913996643820470441),(1126,1288059731944095769),(1127,113813011112078),(1128,1612398074985767010),(1129,1360149213027319825),(1130,138554572283928),(1131,2941231),(1132,1288079525166710806),(1133,783720353071489158),(1134,569508639837150399775897935904),(1135,3449209),(1136,1058472370498035912),(1137,1085481319381712967),(1138,1035947773545725979),(1139,32342160285471891928596494),(1140,1035942277397692616),(1141,3481959),(1142,4722884455657577693222),(1143,1035907085977903119),(1144,1053958323832209555),(1145,13356357003319171670058),(1146,15200693644017212915768),(1147,1058466873409683663),(1148,119311240405195),(1149,842269349062525062),(1150,1360184405720948774),(1151,11142297321521979711530),(1152,8855473083357954695207),(1153,576510784042172438),(1154,932341891634348167),(1155,1288079525166710798),(1156,11142315338119512449038),(1157,1094477525801844870),(1158,113812742217870),(1159,8929278090550621724846),(1160,14020102025499160444981),(1161,837748700830187535),(1162,23878351220449002249256985),(1163,1771099123350495248398),(1164,1139543212648366288),(1165,7490080713748104462364),(1166,120960977207450),(1167,132505648357536),(1168,70729023460508926341406892),(1169,3481935),(1170,132503433453728),(1171,132505648308384),(1172,3514703),(1173,255041945181199821217651351566),(1174,3449143),(1175,15532703475857474396182),(1176,2842939),(1177,3416379),(1178,2580767),(1179,1134987379708313724),(1180,2028448957264014187371642338213922),(1181,576511335945879578),(1182,139102718124192),(1183,16980353224),(1184,936862535436583047),(1185,139102919065754),(1186,3481903),(1187,70370891841550),(1188,594273482669123684320260833294),(1189,1400667868462891030),(1190,1292563883072208918),(1191,3449175),(1192,1292581477406097430),(1193,3247018808625516986393),(1194,1771099121151471960078),(1195,38690090862199362336251929),(1196,10737885233),(1197,2547999),(1198,626472622208433566263493066932),(1199,4722830383871055749134),(1200,2066283061724913516558),(1201,2089306092919755649107823954173966),(1202,2810191),(1203,132505111175328),(1204,4722884455657577725994),(1205,3416445),(1206,3514655),(1207,97312550895662),(1208,14315123807345938333762),(1209,563016481593032760),(1210,1288061931168702486),(1211,2176963526167573512214),(1212,1094504467595583658),(1213,139104395960529),(1214,3416411),(1215,2842967),(1216,1135022013384884302),(1217,1116990023025008686),(1218,8154402232965622792246),(1219,78623671582742),(1220,102816485294234),(1221,1135039612953878729),(1222,576491542320398358),(1223,4722911466257004249113),(1224,7674777888649368436870),(1225,113813212414112),(1226,3247018808625516978190),(1227,5838921751),(1228,12618090910408166268950),(1229,576527280542253112),(1230,3408000),(1231,1085481321395232934),(1232,576493191252230170),(1233,70370891874326),(1234,55011880568462231627710489),(1235,563012083009781840),(1236,9150670557827942449320),(1237,100617059377294),(1238,1035930179346415643),(1239,576529479565672540),(1240,132505715417264),(1241,3481969),(1242,14351864159359312551942),(1243,10552519480646496944142),(1244,569508638434810538956750708768),(1245,68727597850716),(1246,1288061932712206361),(1247,1414189110826229786),(1248,136351858475181),(1249,3449203),(1250,8634058125027579117706),(1251,932356186829086859),(1252,28455182449),(1253,9298244509318241452204),(1254,76171219020309195453202601),(1255,8634062630277010899082),(1256,8486484158686758821927),(1257,563012083009732650),(1258,265735469504053262),(1259,2066283061724913541134),(1260,1135009373095297180),(1261,4722911480553876947000),(1262,15503081558),(1263,7651246166),(1264,1121516718302814411),(1265,16624574905800796888285198),(1266,8633918497494601515146),(1267,26216968052684938973397894275280931829429938888726),(1268,1085497816351416480),(1269,2170465435547780508135207559380998),(1270,8486322025257252274310),(1271,3416435),(1272,4908882922159277873238764220268566),(1273,136903157973152),(1274,8053899350),(1275,1630414672786972770),(1276,16711041110),(1277,8053997654),(1278,576523978181894170),(1279,708172432675303137889025908768),(1280,4722929496602325114972),(1281,111830250545370408986271794),(1282,4243016879570600378390),(1283,8633913992245169733770),(1284,10552519497145680920598),(1285,1010267275345448851108805279782),(1286,138550948733084),(1287,9150639005139001606187),(1288,1121517817142968477),(1289,136904030511321),(1290,13208332681418425950255),(1291,16242229475),(1292,9298239976027773534337),(1293,1058466322848465038),(1294,129207784038539),(1295,86446239720610822038487062),(1296,1139543212648317098),(1297,990912328639144083),(1298,576527279736946744),(1299,1058448728581857422),(1300,927808048926761015),(1301,120410483171473),(1302,1139544862318485724),(1303,66526225309751),(1304,16710811702),(1305,2040035),(1306,3984978645767281827866),(1307,139104060407989),(1308,11745468558),(1309,262466865186225991416331493382),(1310,788221204657979531),(1311,1085495617529675945),(1312,9335169527061367455956),(1313,1414193508872806426),(1314,109411771653779054783848495),(1315,3416427),(1316,1058466322848104590),(1317,62266542601580736218923030),(1318,73146801299246691850002546),(1319,86446239810705904330080278),(1320,282270278373146871828672757766),(1321,788222854663643278),(1322,13355960682153647882282),(1323,65977879126102),(1324,1085497268072218825),(1325,1044962122311188519),(1326,132506722107441),(1327,72846414743955678802018480),(1328,120411020452000),(1329,132505916866767),(1330,1058466323049865370),(1331,1085494517749383337),(1332,27505128679287941568372758),(1333,1711436585461702748),(1334,31131869213123432084062222),(1335,61356379956227389966729241),(1336,129207314825421),(1337,121510599155912),(1338,120410617782426),(1339,136905438937190),(1340,16624574910307145563291670),(1341,132506990534832),(1342,16711885004),(1343,995414828620832910),(1344,1058448728514699406),(1345,14832853192),(1346,930969599781064652067789275161),(1347,6288294749438710112992674367979542),(1348,12148146336),(1349,576520133112578090),(1350,132505044336838),(1351,12349341745),(1352,2028404386284037923462673126735878),(1353,16645005533),(1354,16174973137),(1355,14497194144),(1356,16644677792),(1357,12349448352),(1358,14765596832),(1359,139104060383445),(1360,896312544523829383),(1361,72846488431829688939323532),(1362,596758131850873833951036039254),(1363,1058466322915647686),(1364,9335137988668561154249),(1365,819734300642893839),(1366,819750799357165583),(1367,5111736734802547120809442506178585),(1368,1288077324331466777),(1369,157242376847374),(1370,14765629585),(1371,96768164479022),(1372,1052321878884736728598558990415),(1373,1292580927314640918),(1374,9335147007963584700620),(1375,2028466290842674116885172300431366),(1376,157783878352922),(1377,113810192081038),(1378,8634067138824709456076),(1379,4746623651378161906564458566909966),(1380,1135037413930541228),(1381,8670992143371883397274),(1382,132506990739625),(1383,13356005721448725102666),(1384,1121528813870252208),(1385,100953792421929644641083406),(1386,2028466291749516060052333485178886),(1387,1080949679992348697),(1388,12765628834750780792861),(1389,9298244509318241820880),(1390,1771099123350495215630),(1391,13892722830),(1392,1540297598853333017),(1393,1292563883072307222),(1394,93693780387187691868045327),(1395,120960977551507),(1396,34759975017706602023297038),(1397,3247018808627060539418),(1398,981863889644150799),(1399,101166412464273),(1400,1035925232752582790),(1401,9298280541410641150081),(1402,1540279456911474743),(1403,14698545309),(1404,1121528814138884313),(1405,120411087610010),(1406,2951834876848168419342),(1407,269902967976462551764787347462),(1408,14764679249),(1409,76171182131347190535807180),(1410,465523393786755840861655188370248951742470),(1411,79170608947215),(1412,74962403881183749829214386),(1413,139104597409885),(1414,14765654049),(1415,3514711),(1416,1085489020191244448),(1417,2951834874649145163793),(1418,1117013668431298720),(1419,284753715345052506867613786141),(1420,1288061931168702478),(1421,2951834874649145196561),(1422,1771099123350495215633),(1423,11142090152090762821673),(1424,15906570445),(1425,8929273572105506881650),(1426,103367622207080622914215958),(1427,1117023013944533192),(1428,3210102802479558344718),(1429,12765709907790410670109),(1430,8707921672962785788108),(1431,136355885293768),(1432,1121528814205984976),(1433,139104932954325),(1434,139104530301141),(1435,8670987648019868237962),(1436,31606166133276965496078020243272295203887317729286),(1437,8929215044004532093088),(1438,14295892128),(1439,1035947225267167434),(1440,109415461452963107158966287),(1441,1058466323519676623),(1442,1288072926284955665),(1443,132505916833952),(1444,133055605498061),(1445,136345213673527),(1446,596749970716035075243296161817),(1447,995415378242396298),(1448,136903963279520),(1449,13758603409),(1450,12766061192959392145434),(1451,1364638521352568854),(1452,2951834876848168452110),(1453,1288079527045734425),(1454,819740897712545817),(1455,4169319985712596197393),(1456,8043483010117646155798),(1457,120960977158219),(1458,133053457694834),(1459,990912328639324365),(1460,132505916792992),(1461,810744151738220686),(1462,264950301641537240492568870991),(1463,100066833702966),(1464,8670987639222433071242),(1465,136351992578168),(1466,1049453076279804103),(1467,579425459663903088503338655944),(1468,93469629595694),(1469,1558314196654506013),(1470,114852675792885822756905011),(1471,70730757612093237240627401),(1472,921139219441970303187357958226),(1473,1040428282691272873),(1474,102816552386614),(1475,124525262923408076350095440),(1476,132506722099345),(1477,9150684072475383972018),(1478,1288079523354746894),(1479,76473487368719694279852236),(1480,1139547061408899277),(1481,4464503924086947323918),(1482,1288077325875019790),(1483,284752808613771781502900035606),(1484,76473450479738995181469900),(1485,1085481323207401670),(1486,121510599188622),(1487,1288077323928805393),(1488,11437499272096353927190),(1489,12618090910408099020822),(1490,9335174025162094452920),(1491,1089992070801252557),(1492,9335151511563212128460),(1493,76473450488742895968469198),(1494,986402131404865678),(1495,85220741349398),(1496,73147502307052189104947339),(1497,1062978719844114637),(1498,9335169527061367455961),(1499,70377133736044),(1500,8929066404873044705419),(1501,9335169527061367455945),(1502,132506990485703),(1503,132506990485680),(1504,132506722107537),(1505,73450951463264434129682638),(1506,576508584750481434),(1507,222108463186019),(1508,1085496717980950733),(1509,11275575435),(1510,132503500488849),(1511,132503500464273),(1512,62266432011214133220475014),(1513,1288072927291588630),(1514,10552262775469616259100),(1515,133053122240658),(1516,8929066404872709161106),(1517,1139543212648243401),(1518,1085497267132694729),(1519,3947868970543292301326),(1520,133056679338189),(1521,1288079524898250777),(1522,2744448),(1523,32644945066125572801159182),(1524,76171219020321841716207776),(1525,1085497266461343889),(1526,9335169527061703000269),(1527,130304208887976),(1528,73148646153823889913397452),(1529,1085496715363344544),(1530,9150670557278186635437),(1531,139103053684881),(1532,1094495119531794579),(1533,72845935034027572639260758),(1534,1139543212648243404),(1535,10551947485560669921312),(1536,9298244509318241714379),(1537,132506990731433),(1538,1094477525197996179),(1539,1080994218401956011),(1540,1058470171944542378),(1541,132503701954646),(1542,102265051635847),(1543,8855274904080005603375),(1544,10552186175790359248922),(1545,111829918476942290041921591),(1546,129206173646957),(1547,11437499272096421175334),(1548,12550733910),(1551,120410080493661),(1552,1414162722278776874),(1553,995414278797525149),(1554,136903157612701),(1556,1139547609486712992),(1559,1121517268058628256),(1560,1121528813198770333),(1562,126458401448070),(1563,16616688715103144019930474951534026758),(1564,136905372541104),(1566,129207784546474),(1567,113259361722383),(1568,12322888959833724805134),(1569,111225898279992691517685777),(1570,576504186167099414),(1571,9298280541963685331113),(1572,927843788289327131),(1573,1080966175620202523),(1574,1085496717980573866),(1575,3209985700644520198158),(1576,2150098843603310626698781677142022),(1577,1089968428347703312),(1578,1089970077414260850),(1579,98967926202503),(1580,810746351097077906),(1581,837768498281513018),(1582,810744701695393960),(1583,101716571013289),(1584,139104597278893),(1585,833262149740863630),(1586,576508583206928409),(1587,132506722140336),(1588,1139543212648366256),(1589,1035929631335964806),(1593,9298248963432396005392),(1595,8486321992267675230262),(1596,102816216899731),(1597,71032730812578761746538634),(1598,1058470170803527855),(1600,1053969871657287846),(1602,1135028616763613340),(1603,1135026966354985116),(1604,136901010202784),(1605,10738180185),(1606,623994626140594960057253593254),(1607,1085496717980590253),(1610,1053944579802652841),(1611,13577348635934797389872),(1612,1121516718302814368),(1613,1139543212648267957),(1614,914332989407846546),(1615,132505916866772),(1618,100616656650385),(1620,132505984000209),(1622,1058466322915647630),(1623,1116994968142667834),(1628,100617059377312),(1629,1080981022584717456),(1630,599233709292125306170753269963),(1631,1139543212648169648),(1632,132505177284623),(1633,128104850071694),(1634,8634058125027780444298),(1635,108203104088588605979025455),(1636,91277773661069779199713294),(1637,1085467577835462710),(1639,837769596718465051),(1640,819754100107386934),(1641,120407261946010),(1642,1490967),(1643,1139507474493440168),(1644,8744810635517526139046),(1645,130305752514731),(1648,41875570509836438329786362652700229788),(1651,1135026965348057115),(1653,9298194954321929101383),(1655,579425459663898580501503492230),(1659,1080981022718935184),(1662,9298240006267967209642),(1663,9150675058121249792105),(1664,98967926202510),(1665,1035926882221416550),(1666,1116991675178483832),(1668,1135040155125456982),(1669,13355924648408021327914),(1671,1058442681200779430),(1673,69520023853914703256576147),(1674,13651113095330339184727),(1676,124806650757288),(1678,9150566931049000927325),(1679,8929206002164486258781),(1681,9150404784419448447030),(1683,132505916383377),(1684,386577386038278509654456906192164514570246),(1685,15089733908563463725062),(1688,132506722099376),(1689,132506990534825),(1690,127005338452137),(1691,71032730772026571004960902),(1692,8080516174183870578843),(1693,8671005662968268054728),(1694,1058472918575866025),(1695,9187568547375361753249),(1696,11437499272096421175318),(1698,1022418831984132266),(1700,1053941280395296874),(1701,98967590625448),(1702,1085463728873611399),(1703,8486430115490425069607),(1704,119857236893723),(1706,96768767647783),(1707,8929151952371149299727),(1708,8486484121854260568154),(1709,450583),(1710,8633913996085943459883),(1711,70729023428980979902242951),(1713,12482723863),(1714,126450682748951),(1715,32342123247851515010088977),(1716,810742502202146832),(1717,1035926881885814886),(1718,1117021357562339383),(1720,9150620988537844391975),(1723,1396163716999208998),(1727,11437247068317056942099),(1728,247607957310063223079140941863),(1731,109412398870107956040917039),(1733,792729753027199111),(1736,1121530463204769976),(1738,222109000056931),(1739,75264229273503114548084790),(1740,1558357077675171899),(1746,1914089222441812010),(1747,1058466873409659027),(1748,1058466322915647623),(1749,4169446095851568209937),(1750,1085496717511090311),(1752,102265051070491),(1754,132506990280849),(1757,118761148645521),(1758,118757994504337),(1760,203543699298603833271004418297796624095009789440016390),(1761,1396215943801528358),(1763,9335137998015349260457),(1765,14698127514),(1766,132506990575792),(1767,70730683680984159992774825),(1768,126458535731405),(1769,3209985700644520198170),(1771,120960776306895),(1772,136905372696736),(1774,932341341543014539),(1775,1950158697968099366),(1776,108202661326189092844003375),(1778,932341341542989959),(1779,702640709861343247),(1780,12765709912188457246749),(1784,8043622688235273388188),(1785,1080943082922696719),(1786,9335119933581074186256),(1787,1080983767806246939),(1790,119858981978135),(1792,119857237680263),(1793,837769592356388891),(1794,119856431841313),(1795,13208332681419566997542),(1796,9298240005716868702286),(1797,1080962878159519856),(1798,1135039612953886896),(1801,16980402344),(1804,94909827478753528008081455),(1806,8855491099955487432747),(1807,927843781712404495),(1808,10551893426970166534161),(1809,837755302261776400),(1810,72542412068313880431288347),(1812,139104327958586),(1816,1139543212648358057),(1818,8855473044873370263623),(1819,1117012566838542363),(1820,837748699420811279),(1824,136900540342417),(1825,86447494243329625943932975),(1831,71032730817082911062605962),(1833,76473450479738993033724076),(1834,76473487400253688972263598),(1835,76473487400253686019449006),(1836,1058472371437559947),(1837,71032878422567296609763502),(1843,9298212957725321977899),(1844,12281905238),(1845,8043708259918338547727),(1848,1135039612953878697),(1850,981886977240703003),(1851,981886983817609243),(1852,1035937327380496551),(1856,8670987639219748421766),(1857,7342811698354348181614135569932316),(1858,9150512881256066572303)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2546579 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2eda60dc72b0ef1 0x251a60ec5570c6a 0x30ae0368c2799aa 0x2a1a616c8eb0ef1) (w 0x3062543c69d0d5a 0x30ce0bf832504e2 0x2c1c0bc8635184d 0x30cc05e8435103a)) (q (w 0x35c14d4c3b817a 0x31b618180bc8537 0x31be41a8ddf0c61 0x223c31a8c3b0596) (w 0x322c4b94c7198da 0x22142f2888b1376 0x32244468c710352 0x2f418e831f1832))) (q (q (w 0x30ec165881d106a 0x379218ecc6d111e 0xba44b741bd837a 0x2b3a61dc0bd0456) (w 0x187424585a316c6 0x44c21a855714d6 0x2f8c46682c51102 0x5f43da8cd50fa6)) (q (w 0x31bc1658c3b064a 0x24b4395896d0ec6 0x1ddc3bc845f0556 0x221c05e831d106a) (w 0x2f431a843496c7 0x2a7419b4b6396c6 0x14740bf8ab5014e 0x1c41668a5098df)))) (q (q (q (w 0x251c16182c5022e 0x31bc3c98cd5119a 0x29ac24584951102 0xaac496896d0ec6) (w 0x18d43da877708be 0xc0c180888f0fa6 0xba441a817910be 0x2d8c05e888b110e)) (q (w 0x1b45c688808f6b 0x91c69c87d30ce6 0x13f44b783010e36 0x16dc26b85150cf2) (w 0xc0c4428cfd13f6 0xba40bc85a10bca 0xbfc101822b0af6 0x2d8e05e831d0f6a))) (q (q (w 0x306467e8d3d142d 0x2d8c17f82030606 0x2f418e857b0f6a 0x80c4b782448f6b) (w 0x2f418e822b05d2 0x306a5b1c7b5033e 0x2f4181888f0c6a 0x79452b853e98e3)) (q (w 0xc0c4478557048a 0x1ed40cf8b63110e 0x8ac4b78c710bda 0xc7605e82e9063a) (w 0x325c4d3825907d1 0x31bc44287930a2a 0x34242e388810bca 0x187433f848b092a))))) (q (q (q (q (w 0xaac4d9876314d6 0x155c18e888d0ef2 0x223c3e981c50c6a 0x221c18183011832) (w 0x217c3fa888316c6 0x149c633431d817a 0xd4a1f4c93f095a 0x299c124851106c2)) (q (w 0x2f21a9c529036e 0x80c61d8b831832 0xaac47a4361817a 0x30ec3b88c188cff) (w 0xc7444480bd06c2 0x144c33f436198da 0x18cc10181fb1396 0x34da33fc269111e))) (q (q (w 0x272c19287718152 0x65c6a68c5f0b3a 0x9a401b8549048e 0x1ed4517867e8f6b) (w 0xc7444480bd106a 0x306233fc36118da 0x1ed61348203188e 0x353464487710b39)) (q (w 0xdc2a48247188e 0x19fc44682690f6a 0x31b418e8889017a 0xb94405467f86c2) (w 0x1ed401b8549188e 0xc7444480bd04d2 0x19fc2de85bf111a 0x222c636888f06c2)))) (q (q (q (w 0x2a940cc8c1886c3 0x139c18e8889142e 0x266a1b0c0bd06c2 0x44c608467f85aa) (w 0x34243198bb68ee3 0x300c2f08555111a 0xc7444480bd1832 0x1ed6636888f142e)) (q (w 0x202e18e84051111 0x23d60bc8771090d 0x152c11d8a5b1109 0x221c2a9844703ca) (w 0x2fec47a88810702 0x21bc3c980790802 0xf141e3833906ea 0x24a4405879300f2))) (q (q (w 0x18c422f869d0ce6 0x222441a80bd10de 0x1ed41b0881d063a 0xc7444483f707b6) (w 0x2234684861c888f 0x15544478c190a5a 0x167460580bc9017 0x21be223831d1112)) (q (w 0x6fe28881bf07ad 0x222443785291831 0x331a47ac0bd063a 0x25be4458887185a) (w 0x28be65f88fd1441 0x202c2cd88fd0a9d 0x18c43b1869d145e 0x22140d4896f0556)))))) (q (q (q (q (q (w 0x111c437851311ea 0xc744448835017a 0xd863da8361103a 0x111e2bb8ac90f0d) (w 0x22340da853d1831 0xd8421a85778c66 0xd8618e8889017a 0x34aa21ac3811515)) (q (w 0x1ed60b4816b01fa 0xa3426e86910d3d 0xafc16184fd017e 0x14b45a542bf8352) (w 0x1a4641a831d1112 0x202e58381791565 0x1c542ff85c7057d 0x202a15fc8df125a))) (q (q (w 0x1a4415f866d1866 0xd842d082e9106a 0x144c636888f0aee 0x2f40ef852d111a) (w 0xc744448529110a 0x14ec4888654857f 0x8ec0b582d3049e 0x1e4c58381170472)) (q (w 0x23ac61984fd1822 0x1de43b1869d0ce6 0x6a415f82ab0c62 0x77c3e9888d110a) (w 0xc040e2852d0a52 0x217c3fa88831832 0x223c2bb883502f2 0x2f418e888918da)))) (q (q (q (w 0x30ac66142bf8a26 0x223c2bb81791832 0x10c18e888918da 0x5a215fc0bd057e) (w 0x9a4021453b82a6 0xc7460588888bff 0x33541624691817a 0x223c2bb86310d5a)) (q (w 0x6a418e888918da 0x1fd605e827b106a 0xbec0f28b070475 0x5e434e86730ee2) (w 0x202e1ba83c48ee3 0x15dc04c87710c61 0x21be2028bc08ee3 0x1fd444787710f26))) (q (q (w 0x2f418e888918da 0x277c41a81a9057e 0x24a1b0c3610b42 0x309a3b8c247054e) (w 0x1b4447857702f2 0xafc7068203048e 0x2074348831d1112 0x2f663680bd06c2)) (q (w 0x2bd46a085f71825 0x253c38086ad0202 0xafe20786fd1386 0x285c5cc80770949) (w 0x28b42e7843b02ee 0x261419b88330f16 0x34cc1ed840507fa 0x159c65f86531b8e))))) (q (q (q (q (w 0x20fc42283170f9a 0x1c6441b431d8f5a 0x1764562811900ee 0x1e2c316816f0996) (w 0xff44c28833064a 0x166c69981df080a 0x20bc18b87cd0b32 0x1fa418e883d0606)) (q (w 0x21141888ccb062a 0x210c31b8633107e 0x132c03b871886c3 0x5bc0bf859d0f16) (w 0x1a4c66c832503ae 0xe040908a350086 0x20f441783170f9a 0x4644ea44a58aaa))) (q (q (w 0x205466a8cc103de 0x107427385eb06a6 0x20bc18b87cd152a 0x129441b8ac5107a) (w 0x15c431583031066 0xc543f4831d06c2 0x20fc42283111996 0x132e42186370c66)) (q (w 0x133421b89b108d9 0x129441b8ac50996 0x1fa418e83031066 0x15c41888ccb062a) (w 0xd843158637107e 0x12964218633108a 0x2bec40a81131469 0xcdc52f8cd906ea)))) (q (q (q (w 0x26c453381d711d2 0x129453183f70b3a 0xd842aa85710c56 0x332c3f4831d107a) (w 0xc0c1888315105e 0x18dc319883f108a 0xcc45bf431d9086 0xcdc54182b886c3)) (q (w 0x1e2c71087cc8573 0x12960b7817f02fa 0xae615c8a83099d 0x132e47483af16ed) (w 0x303a1d7c3af07a1 0x173e11c823b0cbe 0x5a2295c0770a55 0x17de192816f1582))) (q (q (w 0x132449f84c706e5 0x8fe11f845e86e7 0xedc0ab44c78682 0x29ca1dbc06909a2) (w 0x74c6a5465386c6 0x9241928a891472 0x1e744138267048e 0x1a4603680770102)) (q (w 0xf5c268865309a5 0x1b4348887907aa 0x12846fb89528ca7 0x1a4645f831908c6) (w 0x215437ec1e50e15 0x1a442f181c313da 0x5bc1a6834f1112 0xce43df817d0fb6))))))) (q (q (q (q (q (q (w 0x335438488548d23 0xc6444b85e30386 0x122c348893f1506 0xcda348c37502de) (w 0x44c6fb838f15f6 0x1c244a988888e13 0x1a44266845906c6 0x21e41ea83d70672)) (q (w 0x1efc03a8077104e 0x5bc0bf817d0f3a 0x194e03683db0ca6 0x134425a8c250631) (w 0x2a0c23583188d23 0xcc32047098942 0x20561a3863a8feb 0x13d44c983391329))) (q (q (w 0x207622c8a7d0f7e 0xd8c3df8a6f07a1 0x222440e8319127e 0x1c243ed88971bee) (w 0x134426986910916 0x225c6fb84768d23 0x134440ec48b0942 0x5ac1df866b12fa)) (q (w 0x1a4443c8ad7132a 0x3c418c83db0ca6 0xc6418b88bf08c6 0x2f0c45648278f7e) (w 0xcf44ca88bd0682 0x1efc27a83b90e7e 0x1c2422c8a7d112e 0xf7446084d109a6)))) (q (q (q (w 0x194c34888790fb6 0x309219ec82707b6 0xcf6413833d07b6 0x2222348c4d91159) (w 0x15142dd433d867a 0x20742de862d1612 0xf4427b83750c06 0x237c49688790586)) (q (w 0xce41a0827b12fa 0x26544eb866b0cda 0x118c16a8b950812 0x20fc66a88ad1726) (w 0x1efc2f385e51112 0xe542ba4603917e 0x2ed443c87250762 0x12841a08481099a))) (q (q (w 0x118c44b8409132a 0x22fc44483e71726 0x1f6c18c83db117a 0x3c444447098ca6) (w 0x180c3df87090e4b 0x5f40bf879d0632 0x1c261ed865302de 0x20fc16a8d411c51)) (q (w 0x5ac336892d0bd2 0x1c24456888901e2 0x194c1ed8603117a 0x5f40bf879d02de) (w 0xcf418c88bf0f7e 0x194e1818c4a8c07 0x1c262408c9d0909 0x190601981ad0c81))))) (q (q (q (q (w 0xc6239fc2ff1c15 0x209e001881d8606 0xbf439f48358bc6 0x22ec24a87d88e7f) (w 0x237e60d8542910b 0x1f3a47acaeb1081 0x2e5247ec7d50e0a 0x2152488c84100ce)) (q (w 0x12124b7c8970256 0x26162ef85b31526 0x264e113862b1591 0xa3f2c7e50c61) (w 0x15cc4d44a2f8bc6 0xa144d04a35832e 0x1e0416a87a09343 0x29be49a86a294b7))) (q (q (w 0x117a545c285137a 0x9945c14a938c6a 0x2ace080888a954b 0x22f456bc0011185) (w 0x1f02575c6350c66 0x13c0354b4b937a 0x134205ac0b5016e 0x37a331c9230cc6)) (q (w 0x33dc39740df872a 0x120402d85510ace 0x16e363839b090e 0x19c26683db15f9) (w 0x1b1e5c988c28737 0x1f04078839b08d6 0x102420f83371116 0x2b9c1ba8077090a)))) (q (q (q (w 0x31044574afd8942 0xc846e383db1116 0x2ff462a85c9099a 0x22f449183151936) (w 0x44c5a286dd0cde 0x2b9c1ba839315fa 0x21ec03b84a100ce 0x16e3cf84a100b6)) (q (w 0xe4e08c830310ad 0xe6a363c60b0d8d 0x1b1c67b872f06ea 0x1f043cf80f100ee) (w 0x128443d84cf02fe 0x16a1cdc4091116 0x2e3c59d800702fe 0x12841cd8437084e))) (q (q (w 0x23c44e7405b958a 0x31521cdc00b026e 0x240a363c26d04e6 0xe544674afd81de) (w 0x245e03a891696c7 0x1e9a5bbca330a9d 0xb743fd47a780b2 0x1d44aa4b7f85be)) (q (w 0x40455d8b94976f 0x2fee30082ce9577 0x2d42605c25f0ffd 0x2d4640c8b5302f6) (w 0x24f25a9c3411745 0x12c41d04ba39852 0x9e443843a18942 0x304658e879884f3)))))) (q (q (q (q (q (w 0x5aa609c2030a9d 0x54c4834c1981e2 0x306e1c08b58920f 0x3092613c9231015) (w 0x352a614c8330282 0xc92615c1d3055a 0x3202616c17f04ce 0x14a45c185110a8e)) (q (w 0x1152619cc03036e 0xb44e24c3b81ea 0x1d5e0028756805b 0x25d2636c1191345) (w 0x358c5db4a6f94de 0x1d460c4c718f1a 0x30663c187a50fa6 0x3412638cc0f18e1))) (q (q (w 0xc4418a8e0b0c6e 0xc640bf8ca518eb 0x320651785e318ff 0x1cf21c5c38b10f1) (w 0x18ac1b184e50412 0x134427684b1127e 0x1c5a641c93d0282 0xdd423c87010ce6)) (q (w 0x1b5c5b88121081e 0x2ea446188f71cb2 0xc642f385e909ca 0x10fc21b888d10b2) (w 0x5dc64183350882 0x24f465c83170fbe 0x320e18c87c3032e 0x32460218a0f11a5)))) (q (q (q (w 0x393c5b88b551035 0x82412b8e590aaa 0x275240dc0431922 0x26ac122806d03ca) (w 0x251440d81b304c2 0x19ac337897d1366 0x230c38880f1173e 0x179c2f484e51cd2)) (q (w 0x320c0be87df0232 0x18dc42c87a10f86 0x194c4ea481b832e 0x9140be806d03ca) (w 0x6cc65c82611356 0x1b1470e8a548ca7 0x128424088f706ea 0x19ac20486d7148e))) (q (q (w 0x1d40b58b9315d2 0x5d407886530086 0x1c442f388bd10aa 0x1efc44484630bd2) (w 0x206c3ce88bf0632 0x320451785e30d7e 0x103c078842c8ca7 0x28bc63a83189037)) (q (w 0x204a329c5e30ca6 0x2d566828a558c66 0x25b45b8cb191831 0x1bd2640c2390d36) (w 0x1f020e0c1c11cf2 0x1ebc3d287b7162e 0x254a37ac7c9132a 0x2c1c3c687811aa2))))) (q (q (q (q (w 0x2c1a37ac6f500ea 0x26da076c07501da 0x354407689538eda 0xb2413d86f5100e) (w 0x2cf40b7817d0646 0x2e242ce839511c2 0xac1a785350efe 0xf541ba83d70672)) (q (w 0xe5425b402b87ee 0xcc419983f302fa 0x30d41ab891f14c6 0xfdc1eb83d50056) (w 0xd5c6428a628057 0x254a013c027186a 0x1d6c42b43f39aa2 0x221f9c7c907e6))) (q (q (w 0xb2416e832317ea 0x264401183f304f6 0x70402180270d62 0x5fc0b7806d07ee) (w 0x2bac462402382fa 0x5ac5b88d62804f 0x22ec73388f287e7 0xd9431983d11166)) (q (w 0x396c1fb8adb1c32 0xfcc3358933148e 0x8c0448a631506 0x10c0b7817f02fa) (w 0x8e013806d07ee 0x9b4643830f16a9 0x2cfc04482cf14e6 0xac011891f09a2)))) (q (q (q (w 0x139451783f70382 0x10c2f385e30bd2 0x5f449240238ca6 0x8e3298023141a) (w 0x1f0c44680751329 0x46448b402b8f42 0x7062f38e568113 0xf5c1b285e90a69)) (q (w 0xf3c28e8990859f 0x2dd454643a18742 0x2400682cf0742 0x182c698859b0ae6) (w 0xb3e16f82dd07ee 0x13b459e8aa908d9 0x182c1678323127a 0x2aa449f42cf87ee))) (q (q (w 0xfdc49e84ed09a2 0x30341b389908647 0x14d452f8afb03ae 0x166c2b885e9066e) (w 0x24fc53183211a62 0xb3c1fb860b062e 0xd9e191817f0382 0x22043db84631699)) (q (w 0x221a1d0c3f71136 0x26da25bc7931ace 0x1c0423a45718ce6 0x12dc20785710256) (w 0x212c4038ae8896f 0x12de02184b70f5e 0x215c3cf8d67116d 0x1b402c83a1096e)))))))) (q (q (q (q (q (q (q (w 0x1c1444a43a18086 0x12de2b88be70e02 0x19cc328869913fd 0x2bb409584770e02) (w 0x27c442544b7896e 0xf541ba84b71ac6 0xb2413d818d0742 0x40e1fb80430206)) (q (w 0x40c00580911989 0x16742aa8af1049a 0xd945de834d069e 0x11fc245873d0672) (w 0xd9c198875114c6 0xb3c191816f02fe 0x182c0e083f7062e 0x8e32980230bce))) (q (q (w 0x24cc62489bf10ed 0x1f440b78b190cd6 0x5fc61f884902fa 0x194c0e080230086) (w 0xc5418887f28207 0x8c3298103124a 0xb3e319887c8207 0x21fc2f183678006)) (q (w 0x2f42011c0230206 0xc4462e89ab053a 0x57c1b3887f062a 0x8c1348325185a) (w 0x17a451a41038ca6 0xb7c1b38c5d10fe 0x9a408182dd05c2 0x267a081c6530046)))) (q (q (q (w 0xb7416f8c5d058e 0xc5466b415f84d2 0x28342b38920853b 0x3382163c2690332) (w 0x14d419989b106ca 0xb761fb8d310bc6 0xa7416e85e305b5 0x5f42cd8227058e)) (q (w 0x57c19285e907ee 0x194c01182690206 0x2dca081c8350047 0x279a0afc2fd14aa) (w 0x5ac214889b06ea 0x1d419b8d3b11d2 0x1f7c45880f10a5e 0x203443587a10f86))) (q (q (w 0xfdc2558d31114e 0xc1b386330aee 0x40c01185e90bc6 0x2ba469d889c858f) (w 0x34c403a84630a5e 0x26043d187c5111e 0x57c16388c710fe 0x5fc0b7857b0642)) (q (w 0x8c08185e902fa 0xc0c01385e30006 0x8c17f85e30006 0xb1e2f48a170086) (w 0x29ec297844714bd 0x178c1b382dd9a62 0xb8608182730bd2 0x9cc17082dd10fd))))) (q (q (q (q (w 0x17a42f1800316aa 0xbf418182dd8206 0xb1e01182ff058e 0xbf40af867b05b9) (w 0xbfc16382690606 0x178c00181030046 0xc4419187f2858f 0xb1c49282ff02be)) (q (w 0x178c08180230006 0x12a45d340238bce 0x2b1421d8bf08207 0x28fc63342c797da) (w 0x133c2208b3a85bb 0xd9e2048ac485c3 0x1c5a1d0c3351579 0x12a45f6444782e2))) (q (q (w 0xd861b5836088ff 0x232a1dcc3b90f0d 0xba432f44a9832e 0x12de24a84c08957) (w 0x57a260c6331509 0x77c0ec45718606 0x15ce0ba85f883b3 0x280202ec05d1761)) (q (w 0x3c41f345778c6a 0xd4e132835287cf 0x42a2fcc3ab1831 0x5dc06e410b855e) (w 0xabe1d58c8081bb 0x276a329caf30631 0x5c41f3465f8c6e 0x19ee1308bd087cf)))) (q (q (q (w 0x16ea085c5ed0215 0x1dc55d4699930a 0x23c6c546b18682 0x1504393823a8deb) (w 0x1c5e0be84ce8e03 0x128424284090689 0x36c43ee84d90682 0x1c9e08987d9135a)) (q (w 0x12841a083670689 0x214c425885109b2 0x16a1a2c3bd10ae 0x464393405b8942) (w 0x10c0f780810bee 0x172418f83211242 0xc4418a85e90046 0xc5c5628bf1086e))) (q (q (w 0x17a423f8345077a 0x1ef21b3c4a10046 0x114437b8673088e 0x12841a08ac50812) (w 0xd9c44388ab0fb2 0xc5c23f85e9068a 0x17da1a2c023077a 0xd9e0f787d30232)) (q (w 0x12f440386c106be 0xc5c2f4857b068a 0x10a4001805b0812 0x10c6608555063e) (w 0xc4418a862d1242 0x10dc26682c70642 0x17b423f8ac5171e 0x16e2508023077a)))))) (q (q (q (q (q (w 0x1142163c3671095 0xd161a08ab90de6 0xd143dd8b930f31 0xd141638886868b) (w 0x330402d85ef0be2 0xc7c19089210086 0x2e3c21b84cd0622 0xc5c18a85e90006)) (q (w 0x11fc2508ac50812 0x5fc01183bd0bda 0x2e3c21b83030b92 0x8c1de84a1158a) (w 0x176202dc5ed08fe 0x2c62163ca2d1936 0x46404083459582 0x10c0118be902de))) (q (q (w 0x399c1afc0030632 0x128c3f0804310b6 0x127c24e83371952 0xc25083190c66) (w 0x11fe10e89a886cf 0x5fc25ec63309bd 0x14bc2cf44df82de 0x204c2f8c2730bdf)) (q (w 0xd9c17e899305fe 0x127431983371952 0xc2508319093e 0x2dcc4c985f086cf) (w 0x127c24e83371952 0xc250831906ce 0x2164507835e8be3 0x1f7c19b8ca90be2)))) (q (q (q (w 0x127c251849d06ce 0xd7e00184a10632 0x9a45418993177d 0xc250831906be) (w 0x15740b784bc86bf 0x9a46478bfb08ca 0x285c01183bd0456 0x2aba1b3c5e70bd2)) (q (w 0x1f1413b87a302ee 0x137c269845917f6 0x2a0c54a83670086 0xef431987e1111e) (w 0x17a4251849d0046 0xc250831906be 0x1e840bb802a86cf 0x2fec3e1898304ee))) (q (q (w 0x1f7c46384d308b2 0xd0424e8a950946 0x17a41b388b11cd2 0x8c00184a10632) (w 0xf24024838c8057 0x1a2433389230daa 0xf7c22e866b0cde 0x3c42b9899502d6)) (q (w 0x5fc3e187a100ee 0xd041ac802b02de 0x1f7c4588e691506 0x17a41b3886b114e) (w 0x122c251835f0a72 0x2652015c46f0046 0x1dc1a085731602 0x17a44588e690093))))) (q (q (q (q (w 0x1f0c0b7802b0046 0x22c21afc17f0f42 0xf6c44680230ae6 0x1f0c26884050f42) (w 0xac001831906be 0x15cc3e2435f8bd2 0xd9e268888f07b6 0x13441b384050f45)) (q (w 0x18cc2f488b309be 0x8c1de831906be 0xc0c1afc02b0006 0x1c2467b842686cf) (w 0xef4015836702fa 0xe362f3817f0046 0xf7e5ac85830c05 0x20463882af1c4a))) (q (q (w 0xb2433d819f0086 0x8c1de80d101ae 0xd9c0be816f0006 0xdd400382df02fe) (w 0x346015838d15ce 0x20463883df055d 0xb240cf81b30086 0x121408980cf01a6)) (q (w 0xe34573837501a2 0xac001802305be 0x5fc1b3817d02de 0x34639a8602819f) (w 0x14ac164c6fb1be9 0x28dc1d88ac50a72 0x17a4689831516d6 0x33c0b784850226)))) (q (q (q (w 0x1c049800301a2 0x5fc01183bd0016 0xd7c0158ae706ea 0x15cc31b87c2819f) (w 0xb242958db11896 0x1c441d8839f0a72 0x108c20f85e91482 0x5f40b783bd019e)) (q (w 0xc0bf80d106ce 0x2b9c1ba800b0046 0x33e18f835f0056 0x18dc3ef811910b1) (w 0x18dc3ce42c99896 0x2b8444442df8f42 0x18dc20487bf117e 0x17a438883411cd2))) (q (q (w 0x2c6c5a2866d129e 0x33c38482c905be 0xac001802301a2 0x5fc1b3817d02de) (w 0x26a4003867a819f 0x70416382690e12 0xac01183bd0ace 0xb1e1af85e906ce)) (q (w 0x1e8445880491119 0x17a40b7805b0f86 0x5f40bf80cf058e 0x179c011802b06be) (w 0x10dc5fe8ac48093 0x16e2768b4707fa 0x31fc65d85e712b9 0x133c1888a9d00b6))))))) (q (q (q (q (q (q (w 0xc01183bd09da 0xae024802b06be 0x1f143f083e7111d 0x206c42c4049918e) (w 0x18cc3e1888d1a3a 0x18cc44e40cf8092 0x123c36142c79136 0x18cc3d0435f8926)) (q (w 0x25f46f443678f46 0x2e342f3866b004e 0x5bc31987df111a 0x1dc01582c702fa) (w 0x8c0bf800306ce 0x1242f38026871b 0xb1c1b38077071a 0x5f401580230006))) (q (q (w 0x17a4279438d82fe 0x222c3e0846301e2 0x253c01183bd0bce 0x1f721cfcb8d0cda) (w 0x179c44c43b18bce 0x5bc01583b1073e 0x3c41bb439f82fa 0x1efc451880508c6)) (q (w 0x15321bbc63705be 0xdd41bb856709ca 0x5fc0b78023078a 0xc8465f4377871a) (w 0x5fc01183db01a2 0x2e345ea43b1871a 0x8c1bb86e10ce6 0xdde1d8817d02de)))) (q (q (q (w 0x37dc3018c1b1169 0x1b5c1bb88888763 0x2e621bbc6370056 0xddc1efcb9109ca) (w 0xe340158023077a 0x1ea21bbc39f0b42 0x1fdc3fd86cd07ce 0x123e3af8ad2884f)) (q (w 0x221c3de83e71129 0x354474182f103de 0x11645da87610aaa 0xf9e2d083bd099a) (w 0xf6c1f3862b0b35 0x24cc5238923091e 0x8c1f9866b0cde 0x5fc0be816f0056))) (q (q (w 0x12a402182730bd2 0xddc1cf838d0606 0xf9c188842687cf 0xe340be802b062a) (w 0xec436b439f873e 0x8c31b8377073e 0xdde0be816f0056 0x1b741ba84e50aa5)) (q (w 0x8c45f8dab0d8a 0xbc40f2817f0f42 0x24cc1c6830310b2 0x46c0b78b8d0cd6) (w 0xddc44d817d0fbe 0xef41ef439f8056 0xec6015838d0046 0x239c29583e306bd))))) (q (q (q (q (w 0xec21efc11b0702 0x18e41ef88b90bce 0x1e8444d839f0af6 0xddc43588a70fbe) (w 0x5f40b7802b0046 0xc1c6861302fe 0x9240dd8a3486ef 0x9a44d5831118ba)) (q (w 0x1dc3c4800305be 0xe341bb806d0102 0x11920ddc02302fe 0x6ec1b382df062a) (w 0x31fc51c846486ef 0x20403b804306ee 0xc03681bb0046 0x7042338d4886ef))) (q (q (w 0x15c45aa848b18b6 0x2494011800309a2 0xc945bf8a89080a 0x1194115802b04ee) (w 0x89c55141c18376 0x9dc0e08225844a 0x216a0e0c1bb080a 0x26a21c6c8590c66)) (q (w 0x249413682270bd2 0x193c0b6439f8376 0x179c06780268763 0xb1c0e083770756) (w 0xe7c0dd892502be 0x198a067c02b0006 0xbc423e86b70916 0x4846a4838103de)))) (q (q (q (w 0x1b341818c5b1ca6 0x33c18887fb1a32 0x8ac49283770056 0x8c0dd839f08ca) (w 0xc5c5aa86f0819f 0x33c187846503de 0x57e1cf81bb124a 0x394c0e0cb550005)) (q (w 0xc3c68c84650456 0x6ec492839f019e 0x3524095815e86ef 0xc3c3fd8c5b06ee) (w 0x6ec492802b019e 0xc0c0e0415f873e 0xe7c067830f02be 0x1f52067c1bb124a))) (q (q (w 0x33c413415f82e6 0x225c22588928377 0x1f6a0e0c8810f2a 0x39d21bbc7df0c6e) (w 0xc5c18c439f9aa2 0x21621efc0cf0006 0x39a21f1c8550c6e 0xb7c31b83e50682)) (q (w 0x1c441ef83770242 0x8c63f83e30bd2 0x33c01586d70376 0xd0444443e78006) (w 0x48416f81731636 0x17a438883df06ee 0x8c63f80d107c6 0x33c01586d70376)))))) (q (q (q (q (q (w 0xe2f183e70006 0x8e3f086350fb5 0x33ac225896508a9 0x1e8c44788b300f2) (w 0x112a015c3bd0c6a 0x4641d840cf97ca 0x5fc5e640d18102 0x31ec50e8a808377)) (q (w 0x166c10c85968763 0x86661e8569075a 0xf7e438812b1091 0xf9e6a88ac1136d) (w 0x5a2213c1fd006d 0xc22232c9b71cee 0x2bf43d9446781de 0x1c005809288fb))) (q (q (w 0x12f608d87cc8953 0x294226fc0ef1345 0x139616282c30542 0x2e6220cc42b0831) (w 0x11042ee42198432 0x11f623e88488883 0x20ca295c72d0789 0x21e223ec87108fa)) (q (w 0x99460545838102 0x4dc14a80d484cb 0x15345f7855281ab 0x146e1fb851a852b) (w 0x21e22eecd1f1189 0x6a45bc45f19c6a 0x18043074603833e 0xc05e443f887e)))) (q (q (q (w 0x21e449588ac8c1f 0x193e09a8cd28c73 0x198e612840316a1 0x19ee61f8cc9078d) (w 0x1a2603c82571255 0x1b061b585950a65 0x2d3a36ac3810789 0x354473b46dd80b2)) (q (w 0x1e6c0b987d88df7 0x9c401d80b48e4f 0x2d62e981668077 0x299a2e9c1ef0de1) (w 0xf6c26a472d84e6 0x1d4626d85188e6b 0x1d6e2b38b350d0d 0x10a3afce03106d))) (q (q (w 0xc3e647619986 0x6b4280478785aa 0x25fc10a41ad868e 0x131a10ac40f1332) (w 0x1e1c3d2478981ea 0x3ee07d8d7e8f0f 0x11a423585e111c1 0x73c0e384fc8f93)) (q (w 0x214c26c88508fef 0x209e63b883c9037 0xda65a18369066d 0xf22425c06d13ad) (w 0x1a340fc48819252 0x221e48586788d1b 0x232e2b38bb31731 0x1bc21c2c3850789))))) (q (q (q (q (w 0xe22473c6b31b02 0x271a15fc40f057e 0xe9c47b43898732 0xccc524841d181a) (w 0xfe40bd8b3c8733 0x234628988d0874f 0x23ce207812b08f1 0x14c429a836d123d)) (q (w 0x229468a88828a63 0x13a627784e91122 0x1e543d08a030f45 0x284439d84ce9107) (w 0x231404e88b691ef 0x114a04ec8af1186 0x2340724917961e 0x1b455d40e5800a))) (q (q (w 0x118c3e949218672 0x1f7c3c389730f4a 0x11d64bf84748f0f 0x242447f874f1b29) (w 0x152c0ce47d383de 0x19540c886750e9e 0x361c3e9825104aa 0x43ef419d83de)) (q (w 0x103c5cb42518c66 0x1f4e07787c284ab 0x1d42492c0ef11b1 0x191455f870d0b82) (w 0xeea1c1c3830702 0x77c62e45c18642 0x1d461928a8905fe 0x254e122819f0c5d)))) (q (q (q (w 0x341223fc47f0a91 0x25761928a8903be 0x25fe0c181870a7d 0xc224c1c2d51229) (w 0x10c4087498580ea 0x91402140dd81ba 0x285c69e8b64821f 0x2acc4a34431904a)) (q (w 0x267e0778b1c932b 0xc42084331329 0x20a44cac0750867 0x2b5a4d5c16f0f3e) (w 0x21043e089d705aa 0x1e7c03a827b0006 0x20a44d588bd02de 0xb2c4eb87c09357))) (q (q (w 0x265445e86c7064a 0x19c03a80031082 0x9ec414879f1356 0xbfc52646c7851e) (w 0x1abc42580ac932b 0x9c40ee83010f82 0xc42082cb18aa 0x1b1c0bf899505fe)) (q (w 0x1abe13d800b051e 0x275c03a817f0f3d 0x1b1e0b780031082 0x1abe00186af17ad) (w 0x230a425c2d51185 0xb1416a81a914ee 0x2334336892d0582 0x2656001884101de))))))))) (q (q (q (q (q (q (q (q (w 0x3bc46682d515c5 0x26de0b987289357 0x276e2678ab514f9 0x22f24f3c2571639) (w 0x1f72219c0670866 0x18c43398be30602 0x22643e080031082 0x230c5d188c493e3)) (q (w 0x18824ffc6370c6a 0x155c02e896b183e 0xbf445b89e5133a 0xc0c4628baf1492) (w 0x22f435789ff13e2 0xc42080ef00da 0x10cc040806710f6 0x1e7c0bf87c11052))) (q (q (w 0x176414843300ea 0x1f0400187ab1081 0x9cc16e443380ce 0x20a4219887a9403) (w 0x14a42978d3a8867 0x146c69883f713ca 0xbec5b282730866 0x1764f8805d0d5e)) (q (w 0x5c400184df1081 0x44c18087dd0f82 0xc0c013405d80ba 0x36041f3405d80ba) (w 0x1b1c03a80ef0c5e 0x5f416a879f0256 0x21a419187c102fe 0x215c0018841114a)))) (q (q (q (w 0x230c01380671132 0x2041f344338002 0x10cc43d806703de 0x10ce42b8027062e) (w 0x19c450b8c031c25 0x20a421988b70ace 0xaba219c05d004e 0x5fc3cf825700ea)) (q (w 0x15b43158a7d099e 0x21042f088af0352 0x342157c3170006 0x5fc3cf825701de) (w 0x822068c0031082 0x178450b8857055e 0xabe18a882900ba 0xbc435c896d17c5))) (q (q (w 0x210418b87dd0242 0xabc45b81ef0006 0x1f0441488571132 0x10cc45e86371186) (w 0xb0a157c02700ba 0x1ab419282cb11ce 0x2bf43e044338c62 0xabc001884100ce)) (q (w 0xabe44c805d10ae 0x9c446186370865 0x31542038a7d01ea 0xc441dc88bd1116) (w 0x133c316811300b6 0x13b454e8315123a 0x229443484a105c2 0x2a0a219c0031082))))) (q (q (q (q (w 0x146e6ec849f0e86 0x210421980270f55 0x19c1de88570006 0x20a402e82af0f82) (w 0x234c6c089948867 0x2104452886901a2 0x251408c879f0006 0x1f740338b190cde)) (q (w 0xef40bf8d5702fa 0x25140a7808881a3 0x2b820a7cb190cde 0x230c1bd846301ba) (w 0x2a4461b85e1009a 0x8b415b88af13be 0x46440481a9034e 0x253c332866b01de))) (q (q (w 0x9f41418b190cda 0x19c0a7824f04a6 0x29da338c869114a 0x19c44c188c30a46) (w 0x1924387872309ba 0x9f40a78253049e 0x21a44048539132a 0x4640018841114a)) (q (w 0x19c58c866d0e2a 0x19ac49980d10dda 0x1e7c6ab87dd1632 0x1f04219817f02fa) (w 0x215c41483bd00ce 0xc4462a40d180ba 0x22bc29483150867 0x22f40d48d31004e)))) (q (q (q (w 0x2424469823b049a 0x210445b863103de 0x285a338c0750006 0x32b446d8c090a16) (w 0xe541fb8dad151a 0x2584519884a8d5f 0x8e40f28d811812 0x2294434825711a6)) (q (w 0x1d40b5866f128a 0x393a363c0ef00ce 0x1abc45e46ed81be 0x19cc4a286710d8e) (w 0x3bc03a816b0cde 0x215c00188411052 0x34443d806700ba 0x27fa04cc099055e))) (q (q (w 0x30840ce467182fe 0x48c3ee8317118a 0x251439589330232 0x19c43bc899d1346) (w 0x21a440488bd01de 0x19c0018841114a 0x2d02338c8b703de 0x1b1e3bc89470e56)) (q (w 0x1d0e01384a10a39 0x2e245e7830f1645 0x1f7452483130ce2 0x5ac4de811300da) (w 0x19c001884102ce 0x1e7c3a180ef02a6 0xc42088290132 0x21ec157805d10ae)))))) (q (q (q (q (q (w 0x247a02ec7c101a2 0x2c4426840998156 0x3465f187c08157 0x1a02157c2d50585) (w 0x19c620d81b10cfa 0x2c6233ec50d191d 0x2102351c6a3126a 0x18c433980031696)) (q (w 0x1d0e42b87dd004e 0x84c01f806503ed 0x25f40a582f108ee 0x30ea01fc6671266) (w 0xc543a1414b88c6 0x7de02e8c550b82 0x1d0a3d5c3110e85 0x29fc269482982fa))) (q (q (w 0x184c01386f09097 0x210426f87c091cf 0x137e30980270006 0xbc435c896d1695) (w 0xc5c3ee80031082 0x20b226fc4df118a 0x26f24cac19703ae 0x3e41e049df9582)) (q (w 0x67c27243c18822 0x1b402080710492 0x24b402e8869128e 0x239c42b44118eee) (w 0x139602e81e50406 0x17e1ec805f1389 0x15d46038197006d 0x92428483d691cf)))) (q (q (q (w 0xd4a4f8c59d0a13 0x2a2462a43538a8e 0x280e1a68b9a93ff 0x9c44c806715f9) (w 0x105e2f08416945f 0xcc42eb8829152d 0xcd620b85e1066a 0x1b2c1de803f1339)) (q (w 0x1f742ee8c870242 0x9741308c55061e 0x8ac1928c2d18a6 0x230c31b806700ba) (w 0x315220bc46f117a 0x1742728c5f055a 0x20a420b89c1118a 0xc2f0853910ae))) (q (q (w 0xb0a20bc8570256 0xa0c29084530ce2 0x2c3c35685c50686 0x266c11f898d144a) (w 0x3d416a845f0c62 0x11641b487c110f6 0x2774278805d0456 0x310a272c8990c6e)) (q (w 0x171c3be81f504b6 0x25ac30f86210b8a 0x1e7c4e4899d1366 0x2a0c43d83590806) (w 0x133c2698a610916 0x210420b889909ca 0x21a440480031052 0x230c31b833510ae))))) (q (q (q (q (w 0x7d646288bd0bc2 0x19c22f896d17fd 0x230c31b885713ba 0x17a442088bd0bc2) (w 0x1f7408c8c6484b7 0x1f0431b806702fa 0xcd45d7891c866b 0x18dc42b80670202)) (q (w 0x96c44c84a11186 0x17840fa85e91082 0xc0c0fac8bd13ba 0x7d602e81f50862) (w 0x2d9212dc67d0489 0x7d402e8203154a 0x96e12f825a866b 0x14a46018d3106a5))) (q (q (w 0xc3c62a832518be 0x174134831302fa 0x371c62a435383ea 0x17413483350636) (w 0x96a20bc35303ea 0xd4c3d5841703fa 0x7d619a81f500ba 0x96e2cc85030a9d)) (q (w 0x2fec19ac9271031 0x5f43d581f686a7 0x7de02e83250b82 0x46442b81fb1855) (w 0xc4c4ff441780ba 0x91c20b87dd02fa 0x1aac4b6891100da 0x7dc1658d770c5e)))) (q (q (q (w 0x174033819f036e 0xc42089dd0202 0x1a7c34181b0882f 0x1e7c146801d006a) (w 0x5fc06384550222 0xa7c5448ae108c6 0x315417488c30f82 0x19c115820f0932)) (q (w 0x15c12281f509e2 0xb046bb894f0cca 0x19b449688410202 0x105c124806d1222) (w 0x1740fb89dd0006 0xd42f089c0806b 0x22f201ac00303ee 0x115431b83391866))) (q (q (w 0x230c3e08463128e 0x210408080670bc2 0x1b4488866d129e 0xc02e84170492) (w 0xb2c01a405793ba 0x31b201ac05703ee 0xc3c18887dd004e 0x70c461405780ce)) (q (w 0x215a0fac05d0c6e 0x27740808b6500ae 0x97462a80031082 0xd601a805d04c2) (w 0x31543a383111189 0x9a4130825d117a 0xf6c45b805d049a 0x268c08c841080af))))))) (q (q (q (q (q (q (w 0xa9c09d428d80ce 0x22641ba8ae7090e 0x17403b8165078a 0x1034337892300ce) (w 0x5963ee87c110ae 0x239c31b8b331185 0x5041fb83eb117a 0x9c181816510f6)) (q (w 0x1f043cf80ef051a 0x5f40bf84c90fba 0x22dc15a803500ba 0x22f20b2c05707b6) (w 0x1a4c22c88c30cbe 0xc0c62a84cf1912 0xd44578315127e 0x17419282cb1512))) (q (q (w 0x42c2898e0c854f 0x1e2443d410b944a 0x230c39d87c11116 0xd445784590216) (w 0x42e01383250596 0x22f42cc87510e85 0x122c40c899314d6 0xaac3b1810b099e)) (q (w 0x59415388c5004e 0x15e02b88b700ba 0x429a83031329 0x1e7c077828d004e) (w 0x5f40bf87dd0f82 0x167401a8bfb09a2 0x42e02b805d04d2 0x42c266893f1591)))) (q (q (q (w 0x16742cd8549043a 0xad401a805d04d2 0x25b4068410b80ae 0x1f7446288991526) (w 0x1334410893f1506 0x34608588bd00ae 0x24fc46280270545 0x42c45e88b70916)) (q (w 0x22644f083d482cb 0x21ec08d806d013a 0x268c4a38733049a 0x9c155828d0eea) (w 0x22f402b803500ce 0xe4c4d1421d8216 0xd1c59c42a380ce 0x137c1ba897d067e))) (q (q (w 0xe7c474866b11ea 0x40c42b88991412 0x222c0fa81630746 0xa8c31b88c314fa) (w 0x1e7c3ee80ef043a 0x20240bf817d0f82 0xd44578067114a 0x42c45e88b7056a)) (q (w 0x59426880d108b2 0x11fc16d405780ae 0x9a44018c3905ba 0x3461998331152a) (w 0x1e7c3ee80ef0519 0x1164269855d02fa 0xd445782d50cbe 0x29aa081c24d00ae))))) (q (q (q (q (w 0xaac3b184cd0916 0xd415a80d1117a 0x15c46288b700ba 0x230c081809c8217) (w 0x34445e82ab0e66 0x1f0402e8035056a 0x29f4085409d80ae 0x27602b8331013a)) (q (w 0x33fc4fc80771881 0x100c4d3887b0f3e 0x22f404e83db07e2 0x22bc02e88c501a2) (w 0x15c45b82b5006a 0x27ea04ec45f1252 0xd445788990c32 0xcc445b85ed171e))) (q (q (w 0x27422f89290666 0x15c1f8887b07b6 0x203c08e841881a3 0x22645c386190976) (w 0x2eec24584a10992 0x15542ac83170fba 0x3444618cff0b0a 0x10041f888bd10f6)) (q (w 0xd445788a507b6 0x1ccc02b8359116e 0x117c37f89290556 0x2f8c44c40d1813a) (w 0x1f0425a84a10fba 0x335415187dc8207 0x27415a84d102fa 0x19cc04e810301a2)))) (q (q (q (w 0x190456a409d8c62 0x233c19c806d1116 0xdd41c3837d07a2 0x25f456c847710f6) (w 0x46c335866d016a 0x5fc3cf80ef17c6 0x22bc03388a51012 0x26c2068c359006a)) (q (w 0x18dc45e810384d2 0x17426983dd1186 0x1cf4279410b804e 0x253c22c83631116) (w 0x2f8c245866d099a 0x22dc01a846f01a2 0x1f04077817d0fba 0x11ac2f540d18662))) (q (q (w 0x34444c84a1099a 0x9c15a80350216 0x22bc2b989fa81a3 0xfc443d83db006a) (w 0x18dc3e084030f3e 0x344085c401117a 0xe1202bc09d00ae 0xaac22f87331252)) (q (w 0x22f41ed8035142e 0x42c1f8887b0802 0x22f401a88af0a2a 0x33c4fc409d8802) (w 0x230c45e8035115e 0x21ec2008077013a 0x42c201879f07e2 0x1744128828813b)))))) (q (q (q (q (q (w 0x15a067c035142e 0x9ec33c409d813a 0x15c18180ce81a3 0x3bc03389a28217) (w 0x154c6cc889882c7 0x13340f2848b0942 0x18dc4618a7d09be 0x464335897d02c6)) (q (w 0x5f43e087dd137a 0x22f4067810b10ae 0x15c01a8a1700ce 0xde2085c09d0662) (w 0x8f41b28c9f07ae 0x32fc510891917b6 0x280401b41638666 0x80c199833104d2))) (q (q (w 0x285c08581631052 0x17402b82b5006a 0x40c493410b813a 0x197a081c10b00ba) (w 0x1f0422c816385aa 0x22f44f988c309a6 0xcc404e810b0206 0x233204ec035115e)) (q (w 0x1e7c17480ef0822 0x5fc41487c10fba 0x174134806702fa 0x17aa081c6310ce6) (w 0x42e2f68035056a 0xc5c42b84470fb9 0x10ca0b2c7c10606 0x5944fc41f584c2)))) (q (q (q (w 0x2f8451787c082cb 0xb8c159861114fa 0x10c42998c5510ae 0x174134826104ba) (w 0x230c04e8057006a 0x7f424c421d8216 0x17401a81f7006e 0x322408180ce83ef)) (q (w 0x19cc0b2821d03ee 0x230c02b82b50c62 0x1bf43ee40cf8216 0xc0c18b824510ae) (w 0x7d43e089f900ba 0x3d449682c3033e 0x27e40b287c10cda 0x17406780270ade))) (q (q (w 0x230c02b8035142e 0xf3466141038216 0x133430884070a66 0x154c19b8a7d0ba2) (w 0x1f720b2c93f187a 0x29f20fac7170232 0x215c26f81f50eca 0x30b40b281e50406)) (q (w 0x9c00082cb127e 0x42c46180cf0206 0x19c02e8057013a 0x1522013c035142e) (w 0xc42040358b22 0x5d43894027804e 0x176095816c80af 0x1212033c4590cfd))))) (q (q (q (q (w 0x2b8408984090986 0x1d8c3398b0f02ce 0xaac318845f02e2 0xc03388370f9a) (w 0x2760a286ba80cf 0x33e3d2817d0649 0x3072081c5e5004d 0x9a4706410b8b7e)) (q (w 0x5966aa82ec828b 0x177c01341f5982e 0x9f4141819c83ef 0xe4434e872b050a) (w 0x2c9a0cec6310ef2 0x20ca0fec5750662 0x1e5210ec78b00ee 0x35da11ec89713ce))) (q (q (w 0x3d441f428d8596 0xc66a42a38f7e 0x836250820c854f 0x103c3db84631135) (w 0x222198c45508ae 0x1e2c41e882f03de 0x38e21bcc0430f9a 0x379c4d189470232)) (q (w 0x138444a437d928e 0x464095816f0fb2 0xe160b6816b0226 0x5fc1ee83230d89) (w 0x1d443b879b07f2 0x2944d543878102 0x5b2052c11905aa 0x60c32a89b50eda)))) (q (q (q (w 0x69c0d0823303ce 0x7bc43288a11b02 0xc02182e91aba 0x25dc07a80bc8727) (w 0x376461887d90242 0x17843de88ab0352 0x6d4142851b112a 0x22d4001883d0002)) (q (w 0x35044ad8384873f 0xc41e838701de 0xf46001883d05aa 0x1284191805b0b91) (w 0x19b449680a480b7 0x5f43ec89bd01de 0x21944508003107a 0xd044a582c2814b))) (q (q (w 0x3d42f288ab0352 0x172443b8459017a 0xf4401380a50646 0x1ef4001883d05aa) (w 0xe7c50786331cce 0x29645a822b10a6 0x14f417f82fd1a91 0x22ec31988b9036a)) (q (w 0x29645a80a50606 0x275c1c9c2cd0725 0xe1c077814f12aa 0x1ef43ec879b0956) (w 0x8ac0b7817d02fe 0x21944508003107a 0x18d445d830310a6 0xffa1e8c0a50af6)))))))) (q (q (q (q (q (w 0x360401385cf0742 0x2284001883d050a 0xf74181885310ca 0x22ec2bd86c507a2) (w 0xb021d0c0a50c6a 0x25141d082c50726 0xe14336866f125a 0x20f4115838701de)) (q (w 0x22ec18188530006 0x2963de80a50c6a 0x12d456381710f9d 0x21421c2c48b0942) (w 0xe1e0d480270bca 0x1ab44a782c3164a 0x3d436a86e10db6 0x1e343d7807905aa))) (q (q (w 0x212426883db080a 0x213400180bd0646 0x9dc057439380b6 0x1e3403c8384815f) (w 0x13141b687af015e 0x17244248393127e 0x8ac50783e30646 0x2940f780031aba)) (q (w 0x2f42078766815f 0x1e342ef8079004e 0x1284256884d07fe 0x26621c2c3db0916) (w 0x1cbc42686d512ca 0x1ebc2e680f5004e 0x23e403c83b5017a 0x1e3465d840708b2)))) (q (q (q (w 0xe144ed8a9d099e 0x2e8c1ee884907b6 0xc6ae80af0c16 0x2be18180a503de) (w 0xc921c2c2730ae1 0xbf45aa827303b2 0xe4e262831905fe 0x1bdc37781af150d)) (q (w 0x443fd840f1332 0x1ea46b580f50352 0x429e8ccb1662 0x6be126848b0006) (w 0x103c5b684cb0715 0x7dc2458003017a 0x18d444b80a5115a 0x18d419e8a830bc2))) (q (q (w 0x2bc1c9846b098a 0x1a5c4a78b048743 0x3d44b18239068e 0x22a445980750352) (w 0xc42280bd0f46 0x2a0c1d1889d0bc2 0x9c41d087c514fa 0x93456481af1432)) (q (w 0x7c40c183251536 0xc05e8459014a 0x2bc1c9846b098a 0xbf405783930c1a) (w 0x2d5413989cc835f 0x1fea1c9c31905fe 0x37844cc87f30da6 0x1aa435588eb161e))))) (q (q (q (q (w 0x35ac0d484d90586 0x1ea43f485e101ea 0x1164001800105fe 0xe8e617838a8743) (w 0x20fc3ce80790c71 0x3d43e243b5877a 0x2f431a802b108a 0xcf41da402b8006)) (q (w 0xae00180bd0056 0xb941d082ff1431 0xbf405282cb0726 0xcf60578003017a) (w 0x9c41d185e10055 0xe8612684591432 0x35ac0868b690fe5 0x332c3d48d690bc2))) (q (q (w 0x11641d0853d0376 0xc05e81af05fa 0xc941268a9b015e 0x9cc5aa410d867a) (w 0xc9454d810d0632 0x43605782fd067a 0xc920d7c2cf10fd 0x15c2167c273139a)) (q (w 0x19346f0433d85fe 0x1ea426c81a901ea 0xb2c17187e91ad6 0x1b0426943a18006) (w 0xed619284450c22 0x1e41da87351255 0xbf45c28d691ad6 0xe8419281bb049a)))) (q (w 0x42d082ff0006 0xf4417e87f287a3 0x294167833d0bc2 0x43448f82ff015e) (w 0x1842167c003017a 0xc941da844503b6 0xc642f082ff0ca6 0x3b7))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16712081522),(1,183),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,16712081627),(13,9150639022733470064800),(15,130868802688602808906743815),(16,8597119583838905966732),(17,1135039057962737692),(19,1982578),(20,86446682307337513307734038),(21,41875550215030506814674487323820163119),(22,70730204160208885702017159),(26,72846525437937515333279914),(27,8486322025807343861928),(29,524949448326667491403189420177),(30,96218677321870),(31,567608602161276519391558844322060475514897),(33,1425454),(36,76171476923411917253074958),(38,126033247002113479417102347),(40,6494024117452704669832),(41,586846450401634976841080094856),(43,1288072925815160849),(45,139104395944096),(46,1288079525166628878),(47,8634058125027579355278),(48,1058466323049701515),(51,295391017029750342997252148753497380298774),(52,544755278406032920444406988938),(55,1058442681200550027),(65,9298240006262598221958),(67,792729753027223687),(68,17833426938439130822189073),(74,113261375783055),(75,1491095),(76,1085481873298555040),(78,114852565094406978030247963),(79,673512227711312025688995889160),(82,1053913238418612267),(83,8966171583096624423118),(85,132505111232672),(86,435806883542358030672054009992),(87,9335106431579425464363),(88,8634112168222302503083),(89,927808049665204302),(90,3394610782210772647958),(94,1491030),(100,127242468005662085500534803),(101,515044717463179285298995609736),(103,101166881144856),(104,1058448728514576435),(106,9003105611887026856083),(110,209530010094337335607088938098977896168170038042476561),(111,1058470171944542347),(114,8486434621845811880075),(115,4908882930020542737563478442295443),(116,8633913992243559088167),(118,1116971878398156815),(121,1117024664621220017),(125,11437373171306787553299),(127,10552573540341209940000),(129,1892466),(130,8043483048051938164750),(131,114852565094406983399596124),(132,673487741355767225429839192078),(133,563016481593237611),(134,70730167176644896571645995),(135,96768433111086),(148,66800826171964430960697480),(159,119859250954395),(160,14228791503),(162,1135039612953886895),(165,12618117929805699014681),(167,136123914096138966376646545428456040177678),(169,2351232),(170,70370489188366),(175,981870486713802769),(176,1414189110826254383),(177,4464621029226359218201),(178,11585348008035242885159),(179,157232310468630),(180,157232310468622),(181,157232310435854),(182,157231907782670),(188,704545),(196,91819019944070),(197,94018043199622),(198,98416089710726),(199,124804368777350),(200,14905419600110310195234),(201,92918531571846),(202,1053957225595887754),(206,21270183513565901759080624585122897954),(209,2089335797133173826439968242941962),(210,1292596318933803034),(213,1139544312092696783),(214,13208332681419566800903),(215,1135043459364692046),(216,10847144907794660253702),(218,16712081569),(220,76171477058551796005601436),(221,16174743697),(222,1040445325121503367),(223,574474002033364376239985836209),(224,827016490278295039179135508494),(225,9187320821904978485377),(228,7302553858654636807934968194465862),(232,9335151511563212128465),(236,76171219020328988810092713),(237,623994928667350913272268456065),(250,6369444191570174390305752890138674),(251,2039922),(252,10994736881380184383498),(254,9150666054778339623084),(258,1058470171944280203),(260,8707921672960638042284),(261,8634112168221497196715),(262,76473192207304815288115404),(263,1053944578930204810),(266,284754017687192385712879280150),(267,15680218877804174196748),(268,76473450479738995181469876),(270,927841588460568591),(272,8966171582546465898696),(273,9335151508263737630897),(274,8892267489019131330705),(276,1819518574713471015),(286,594277110627219172277757411350),(287,576509136654090262),(289,792729753094307879),(296,8892033275996763209756),(298,284753715345052498620337020950),(301,72846488553457116522037415),(306,1085466478256726191),(314,1121528812259319953),(316,6937153602761000305435512970862614),(325,1058470171273437386),(326,1396217595149344806),(328,4243016880121228509206),(330,1058470170803470504),(331,102266796662930),(332,1089973376620331187),(333,1089987120515678387),(334,139100033507496),(337,1080963973643952151),(339,23),(341,3383424),(343,11437526291493953937430),(344,8486340029205837439018),(348,8634062628077853802656),(351,36574249208860685067837495),(355,1135043460169998426),(356,9150666026735557943323),(359,72846414550269003752136747),(361,14351864157160289263626),(363,576510782230208526),(364,626452067886721731470192517147),(365,623996742093032377854448730280),(366,1085484072120484009),(367,1117024658647949328),(368,1103514964378476704),(386,842273197151985718),(387,72846414644858892733243558),(388,1734183115005916004366),(396,138555110064257),(398,136351656714294),(401,139104395845792),(407,96768432914478),(408,103372308143959300899389462),(410,1085489020727984285),(418,2176904969476209065998),(420,12027664488512367419398),(421,12027736546106405347334),(424,539804123670973337397513945110),(425,1085489018043629725),(426,72846340956976084891861126),(431,122407429003680743806222365),(432,1053970420540760265),(435,1135043455203942416),(436,1058466323519627468),(440,1049465169229701254),(441,9335097457919906816136),(443,1117024659453255708),(444,4746544415961650002709907979501600),(446,56220806644819972243849238),(449,95792390568091402064855578647472985836203183930753030),(450,9150670530886350766209),(451,6862702237667002015783),(452,1058459725174530187),(453,1135039061318180942),(454,1135043458022514746),(456,576519580135342127),(457,76171477274727327502598273),(460,601709891565230457882338771079),(461,8634062628076712738963),(463,9187532452599926579247),(464,41376886781104150972786614939477991471),(465,623997044287530735821640441934),(467,117111881179281),(468,8276139231400080858977336694308914),(469,10470162465),(470,8707921672962785812686),(471,995409880751382726),(472,71032730812578761746538665),(473,104581381537576552160452686),(474,616567288062703750148481417376),(475,66496823744058005491155082),(476,133056813555917),(477,102816149790888),(480,856757880895007686586643202067),(481,2150183023526277184971203076702218),(482,1504246261309063182),(483,1504246261309030414),(484,1504245711217672206),(485,1134986279256711183),(494,139104932724896),(495,981897980947316763),(496,9335169526511544410281),(497,1117024661466521658),(498,4169319983513774276625),(499,8043483010117646155790),(500,1139543212379840688),(502,1062978716488294539),(503,116562259992721),(505,86445058993882115806068750),(511,14228791441),(518,1288061930967343126),(525,12470512453668838203410),(530,4722884447410435317786),(531,71032878224385271357874344),(534,3394610782212584636438),(535,1896115502439653426),(538,4722852930459380867114),(540,73148646149313139567640714),(543,1085495068377948360),(544,1135043461982658740),(546,16443654365),(548,1121529362820833482),(549,100949475365900790123339790),(550,932356183070220359),(552,1540279456911474758),(553,1540279456911474710),(554,1540279456911376406),(555,1540278906820018198),(559,3506304),(562,10552519497145680920590),(563,16624464202816157068238862),(569,1558296054712647754),(570,1544785255830536218),(571,1558296054712582170),(572,1558295504352788506),(574,65894058065325253196365856),(583,100953940049995798590119950),(588,1121498023853416620),(589,22951780374),(594,10552357353810033074230),(595,9298240006267967611082),(596,113259563843727),(603,37782879876059936313393181),(604,34760233285634986286137366),(606,819740900195745819),(607,10551929466763308433433),(608,113643639274792352479641625),(611,4722830402015615115286),(621,194620672491619),(622,194621209395299),(625,15705358563),(627,16242262243),(628,203425893269605),(630,139102919458976),(634,131951865233441),(637,296755470419331802401930088609386265706575),(643,1049465718582927530),(644,70427603770432002836521102),(651,203417369329699),(652,576524531696156754),(653,136905372688544),(654,14765645969),(657,891425031574052344718489354278),(658,136905372786861),(661,1634850650502807566),(664,9150634525730845032608),(667,136351656386614),(669,70370891874318),(670,136905372278944),(676,8597218666330316988586),(677,4722830383870988599310),(686,14497161361),(689,8855473062466562695215),(690,1950089428668301334),(696,1116995523469181057),(699,563013732679901276),(705,1080977167783157775),(710,111829881547431942942285874),(726,15680196381248863199246),(728,1103515515208163498),(736,102816082624673),(740,139104395919520),(741,16711811229),(745,576519580135317530),(746,1089991519904424075),(747,9335169527061300281544),(748,136355885244596),(759,8892393607402762928297),(760,8855473096552094556231),(762,7708226811946787259666526789640240),(763,6789194485097944006670),(764,1288115264998989852),(767,16174686254),(768,14832836817),(769,765690008891220007),(773,16980582641),(775,86),(779,25943092630849457471620001501736549265350976479238),(781,113260167282721),(785,136900943093920),(788,1135039063265132714),(791,2066283055127843782678),(792,3539072),(797,14351864145614343323654),(798,1035941727305842822),(799,14499438098204019736582),(801,2312442300355490579888528234397714),(802,14942159955973048975366),(803,15089733908562725388294),(804,15089887040847405711394),(805,62262926697436830622728206),(807,120409073909917),(808,3547451),(809,1135039059909247105),(810,14315123789751604543522),(811,14499591230488700059682),(812,14647165183078376472610),(814,3481873),(815,544997684231733304),(816,3547409),(817,136899936362641),(818,3449113),(819,3416349),(820,3514653),(825,3547423),(826,3187043),(827,3187015),(828,1058448728716075162),(829,55501394621795361887564946971713470511),(831,4722911482202137485337),(835,9335137998014074421417),(836,279805581928444819058503049233),(838,14905446625006609326090),(839,1932092074401251350),(840,8855473046524315656291),(841,9335137971074227364009),(844,8966135553749245378714),(846,3547439),(848,136353402126496),(849,265739867953274894),(850,13872496542763753201720),(851,31131869222130632009891854),(854,3547447),(855,73148904475794915921870992),(856,31133049957884130555592721),(857,70372704010266),(862,136347495178269),(863,1117024662808698958),(864,1049465171041722536),(865,14942313105852063088706),(866,1117024664687747178),(867,515045622976736181873918869526),(868,1080944184179867760),(869,9150666037733627265168),(870,810742502202245148),(874,12322906976431257542670),(875,1117024663614005338),(878,995415378242396303),(879,2914918868503589240846),(881,2332704912893443004169322554933273),(882,1116972981198831736),(883,26599578134316626766872598),(884,1053922586415644778),(885,12507189738243388162054),(886,8670987648569691291822),(888,70372703944730),(890,932341891634372743),(892,14020088512500852285469),(893,119859250954267),(895,3514715),(896,32644945066118975328665614),(897,10537107514),(898,1558296054712582203),(899,1288077325875019802),(900,8117553796211801292946),(901,391845605993062425),(904,1117024664419311718),(905,1288072926284922897),(906,3449191),(907,14765719709),(908,65285942272292748225888270),(914,131948911730711),(915,1053928084376207393),(916,1288055334098911249),(917,3481963),(918,132506654998697),(919,1089992070801293514),(920,576509136654090295),(923,136900540366993),(924,12765664862997775466522),(926,8634058125577939419334),(927,131953946067056),(928,2353044271366085089298874074783786),(930,12765664863547799822362),(933,35063091929836598069747738),(935,14942159963120948363279),(936,1049441529327116448),(938,10552654602935479500891),(939,126457729998987),(940,4243016879570331844630),(941,9335147008513407549609),(943,981886985562406939),(944,128104447197230),(948,594280738806801738289658585130),(949,1089991519904153746),(951,8486322008206566809616),(952,62266173752290751940788358),(953,1058472370229600461),(954,576504185160384529),(955,3440768),(956,3473536),(957,11585348008035242688527),(959,623996742093032377856596467912),(963,1116978477884399644),(979,119860794843279),(980,98967590600728),(986,1012721392766761445256486690830),(996,136904970019023),(997,15089733922307694616582),(1001,136347495358487),(1009,136905037275338),(1010,576490992228941846),(1012,819754099772031030),(1014,837749804301860922),(1015,27506272499037494252404765),(1017,927840490828922958),(1018,1042366670682198599163999010823),(1019,1612345298024603689),(1021,981883686357368922),(1023,98968060395688),(1025,9298244509318241714380),(1027,136351924822074),(1029,1504313881341321230),(1033,1135006073687965820),(1034,963148483613934191257938182154),(1035,122407096840666035289022479),(1036,14832697501),(1037,8634112156672665083962),(1038,136355549503617),(1039,8117553796213210980506),(1041,810745250981314593),(1042,9298240006267967332527),(1043,8634112154473641828406),(1045,172634801659954),(1046,8633913992795529773222),(1050,16107659447),(1061,995409880751014030),(1072,1134992876326101017),(1075,1288055334098878481),(1079,16175136913),(1088,1932087675817869326),(1089,7505115550092362133623752429551632),(1090,9298212941231439978587),(1091,73450914353572713774268550),(1124,196819561537603),(1125,76473450479738995382894798),(1126,1288059731944095769),(1128,1612416773058781282),(1129,1360149213027319825),(1130,138554572283928),(1131,2941231),(1132,1288079525166710806),(1133,783720353071489158),(1134,569508639837150399775897935904),(1135,576519582752784426),(1136,1058472370498035912),(1137,1085481319381712967),(1138,1035947773545725979),(1140,1035942277397692616),(1141,3481959),(1142,4722884455657577693222),(1143,1035907085977903119),(1144,1053958323832209555),(1145,12765664862997775466555),(1147,1121511220073201821),(1148,119311240405195),(1149,842269349062525062),(1150,104580127014836859749089308),(1151,11142297321521979711530),(1152,8855473083357954695207),(1153,576510784042172438),(1154,932341891634348167),(1155,576510784042172430),(1156,11142315338119512449038),(1157,1094477525801844870),(1158,113812742217870),(1159,8929278090550621724846),(1161,837748700830187535),(1162,23878351220449002249256985),(1163,1932092624492707862),(1165,7490080713748104462364),(1166,120960977207450),(1167,132505648357536),(1168,7342448203917374709792),(1169,3481935),(1170,10551947470167238508569),(1171,132505648308384),(1172,3514703),(1174,3449143),(1175,15532703475857474396182),(1176,2842939),(1177,3416379),(1178,2580767),(1179,1134987379708313724),(1180,2028448957264014187371642338213922),(1181,576511335945879578),(1182,139102718124192),(1183,16980353224),(1184,936862535436583047),(1185,139102919065754),(1186,3481903),(1187,70370891841550),(1188,594273482669123684320260833294),(1190,1292563883072208918),(1191,3449175),(1192,1292581477406097430),(1193,435807790605207213669982879766),(1194,1771099121151471960078),(1195,38690090862199362336251929),(1196,10737885233),(1197,2547999),(1198,9150634496041682206840),(1199,4722830383871055749134),(1200,2066283061724913516558),(1203,132505111175328),(1204,4722884455657577725994),(1206,3514655),(1207,1080983769819512859),(1208,14315123807345938333762),(1209,563016481593032760),(1210,1288061931168702486),(1211,2176963526167573512214),(1212,1094504467595583658),(1213,139104395960529),(1214,3416411),(1215,199018853261347),(1216,1135022013384884302),(1217,36572920876629999223046169),(1218,1734183115005916004369),(1219,78623671582742),(1220,102816485294234),(1221,1135039612953878729),(1222,576491542320398358),(1223,4722911466257004249113),(1224,7674777888649368436870),(1225,15906717917),(1226,8634125667475641458857),(1227,5838921751),(1228,12618090910408166268950),(1230,3408000),(1231,16624501118824501647450129),(1232,4722884429266077171738),(1233,70370891874326),(1234,55011880568462231627710489),(1235,563012083009781840),(1236,9150670557827942449320),(1238,1035930179346415643),(1239,576529479565672540),(1241,3481969),(1243,1288055333897584657),(1244,569508638434810538956750708768),(1245,68727597850716),(1246,1288061932712206361),(1247,1414189110826229786),(1248,136351858475181),(1249,3449203),(1250,8634058125027579117706),(1251,932356186829086859),(1253,9298244509318241452204),(1254,76171219020309195453202601),(1255,8634062630277010899082),(1256,8486484158686758821927),(1257,563012083009732650),(1258,265735469504053262),(1259,2066283061724913541134),(1260,1135009373095297180),(1261,136903962919057),(1263,2176963521768923021337),(1265,16624574905800796888285198),(1266,8633918497494601515146),(1268,1085497816351416480),(1269,2170465435547780508135207559380998),(1270,8486322025257252274310),(1271,3416435),(1272,72845455409661261185933454),(1273,136903157973152),(1274,8053899350),(1275,1630414672786972770),(1277,8053997654),(1278,576523978181894170),(1281,1085494517682487497),(1282,4243016879570600378390),(1283,8633913992245169733770),(1284,10552519497145680920598),(1285,1010267275345448851108805279782),(1286,138550948733084),(1287,9150639005139001606187),(1288,1121517817142968477),(1289,136904030511321),(1290,13208332681418425950255),(1291,16242229475),(1292,9298239976027773534337),(1293,1058466322848465038),(1294,129207784038539),(1295,86446239720610822038487062),(1297,990912328639144083),(1299,1058448728581857422),(1300,927808048926761015),(1301,120410483171473),(1302,1139544862318485724),(1304,16710811702),(1305,2040035),(1308,11745468558),(1309,262466865186225991416331493382),(1310,788221204657979531),(1313,1414193508872806426),(1314,109411771653779054783848495),(1315,3416427),(1316,1058466322848104590),(1317,62266542601580736218923030),(1319,86446239810705904330080278),(1320,282270278373146871828672757766),(1321,788222854663643278),(1323,65977879126102),(1324,1085497268072218825),(1325,1116971876250738704),(1326,132506722107441),(1327,72846414743955678802018480),(1328,120411020452000),(1329,132505916866767),(1330,1058466323049865370),(1331,1085494517749383337),(1332,27505128679287941568372758),(1333,1711436585461702748),(1334,31131869213123432084062222),(1335,265739867953274902),(1336,129207314825421),(1338,120410617782426),(1340,16624574910307145563291670),(1341,132506990534832),(1342,16711885004),(1344,1058448728514699406),(1345,14832853192),(1348,12148146336),(1349,517946396431851545),(1350,132505044336838),(1351,12349341745),(1352,2028404386284037923462673126735878),(1353,28723617905),(1354,16174973137),(1355,14497194144),(1356,16644677792),(1357,12349448352),(1358,14765596832),(1359,139104060383445),(1360,896312544523829383),(1362,1085494515534741673),(1363,1058466322915647686),(1365,819734300642893839),(1366,819750799357165583),(1368,1288077324331466777),(1370,14765629585),(1371,96768164479022),(1375,2028466290842674116885172300431366),(1377,113810192081038),(1380,1135037413930541228),(1381,8670992143371883397274),(1382,132506990739625),(1383,13356005721448725102666),(1384,1121528813870252208),(1389,9298244509318241820880),(1390,1771099123350495215630),(1391,13892722830),(1394,93693780387187691868045327),(1395,120960977551507),(1396,34759975017706602023297038),(1399,101166412464273),(1402,1540279456911474743),(1403,14698545309),(1404,1121528814138884313),(1406,4722776342875020197913),(1407,269902967976462551764787347462),(1409,76171182131347190535807180),(1412,74962403881183749829214386),(1413,139104597409885),(1414,14765654049),(1415,3514711),(1417,2951834874649145163793),(1418,1117013668431298720),(1420,1288061931168702478),(1422,1771099123350495215633),(1423,11142090152090762821673),(1424,15906570445),(1426,103367622207080622914215958),(1428,3210102802479558344718),(1429,12765709907790410670109),(1430,8707921672962785788108),(1431,136355885293768),(1435,8670987648019868237962),(1438,14295892128),(1439,1035947225267167434),(1443,132505916833952),(1444,133055605498061),(1448,136902620717201),(1449,103367400792108542871592982),(1450,9298276004824792498305),(1451,1364638521352568854),(1453,1288079527045734425),(1454,819740897712545817),(1455,4169319985712596197393),(1456,8043483010117646155798),(1457,1058466322848489614),(1459,990912328639324365),(1461,810744151738220686),(1463,100066833702966),(1465,136351992578168),(1467,136905037275306),(1469,1558314196654506013),(1470,114852675792885822756905011),(1472,921139219441970303187357958226),(1473,1040428282691272873),(1474,102816552386614),(1476,132506722099345),(1477,9150684072475383972018),(1481,4464503924086947323918),(1482,1288077325875019790),(1484,76473450479738995181469900),(1486,121510599188622),(1487,1288077323928805393),(1488,11437499272096353927190),(1489,139104932716704),(1490,9335174025162094452920),(1491,1089992070801252557),(1492,9335151511563212128460),(1493,76473450488742895968469198),(1494,986402131404865678),(1499,1771099121151471960081),(1500,8929066404873044705419),(1502,132506990485703),(1504,132506722107537),(1505,73450951463264434129682638),(1506,576508584750481434),(1507,222108463186019),(1508,1085496717980950733),(1509,11275575435),(1513,1288072927291588630),(1516,8929066404872709161106),(1518,1085497267132694729),(1519,3947868970543292301326),(1520,133056679338189),(1525,1085497266461343889),(1527,130304208887976),(1529,1085496715363344544),(1530,9150670557278186635437),(1531,139103053684881),(1532,1094495119531794579),(1533,132505983983792),(1535,10551947485560669921312),(1536,9298244509318241714379),(1537,132506990731433),(1538,1094477525197996179),(1540,1058470171944542378),(1543,8855274904080005603375),(1544,569495943164133042764090966038),(1545,1062978719843836079),(1546,129206173646957),(1547,11437499272096421175334),(1553,995414278797525149),(1555,1914141447432036366),(1556,75263454510241022623727670),(1558,12349464721),(1560,1121528813198770333),(1563,16616688715103144019930474951534026758),(1564,136905372541104),(1566,129207784546474),(1567,113259361722383),(1568,12322888959833724805134),(1569,111225898279992691517685777),(1570,576504186167099414),(1571,9298280541963685331113),(1572,927843788289327131),(1573,1080966175620202523),(1574,1085496717980573866),(1575,3209985700644520198158),(1576,2150098843603310626698781677142022),(1579,98967926202503),(1580,810746351097077906),(1581,837768498281513018),(1582,810744701695393960),(1583,101716571013289),(1584,139104597278893),(1585,833262149740863630),(1587,132506722140336),(1588,1139543212648366256),(1589,1035929631335964806),(1591,1094503367077224593),(1593,9298248963432396005392),(1594,1139547061274083457),(1596,102816216899731),(1598,1058470170803527855),(1603,1135026966354985116),(1604,136901010202784),(1605,10738180185),(1606,623994626140594960057253593254),(1607,1085496717980590253),(1610,1053944579802652841),(1612,1121516718302814368),(1613,1139543212648267957),(1620,132505984000209),(1622,1058466322915647630),(1623,1116994968142667834),(1629,1080981022584717456),(1630,599233709292125306170753269963),(1631,1139543212648169648),(1632,132505177284623),(1633,128104850071694),(1635,108203104088588605979025455),(1637,1085467577835462710),(1639,837769596718465051),(1640,819754100107386934),(1641,120407261946010),(1642,1490967),(1644,8744810635517526139046),(1645,130305752514731),(1651,1135026965348057115),(1655,579425459663898580501503492230),(1664,98967926202510),(1665,1035926882221416550),(1666,1116991675178483832),(1669,13355924648408021327914),(1671,1058442681200779430),(1676,124806650757288),(1681,9150404784419448447030),(1683,132505916383377),(1684,386577386038278509654456906192164514570246),(1688,132506722099376),(1689,132506990534825),(1690,127005338452137),(1692,8080516174183870578843),(1694,1058472918575866025),(1695,9187568547375361753249),(1696,11437499272096421175318),(1698,1022418831984132266),(1700,1053941280395296874),(1701,98967590625448),(1703,8486430115490425069607),(1704,119857236893723),(1708,8486484121854260568154),(1709,450583),(1710,8633913996085943459883),(1711,70729023428980979902242951),(1713,12482723863),(1714,126450682748951),(1716,810742502202146832),(1717,1035926881885814886),(1718,1117021357562339383),(1720,9150620988537844391975),(1723,1396163716999208998),(1733,792729753027199111),(1736,1121530463204769976),(1739,75264229273503114548084790),(1746,1914089222441812010),(1747,1058466873409659027),(1748,1058466322915647623),(1750,1085496717511090311),(1754,132506990280849),(1757,118761148645521),(1758,118757994504337),(1760,203543699298603833271004418297796624095009789440016390),(1761,1396215943801528358),(1765,14698127514),(1766,132506990575792),(1767,70730683680984159992774825),(1768,126458535731405),(1769,3209985700644520198170),(1771,120960776306895),(1772,136905372696736),(1774,932341341543014539),(1776,108202661326189092844003375),(1780,12765709912188457246749),(1784,8043622688235273388188),(1785,1080943082922696719),(1787,1080983767806246939),(1790,119858981978135),(1792,119857237680263),(1794,119856431841313),(1795,13208332681419566997542),(1796,9298240005716868702286),(1797,1080962878159519856),(1798,1135039612953886896),(1801,16980402344),(1804,94909827478753528008081455),(1807,927843781712404495),(1809,837755302261776400),(1816,1139543212648358057),(1819,1117012566838542363),(1824,136900540342417),(1825,86447494243329625943932975),(1831,71032730817082911062605962),(1833,76473450479738993033724076),(1834,76473487400253688972263598),(1843,9298212957725321977899),(1845,8043708259918338547727),(1848,1135039612953878697),(1856,8670987639219748421766),(1858,9150512881256066572303)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2546579 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcf63d186350f39 0x69c143827f13d5 0xf4616182c10342 0xc4228635107d) (w 0x76e0ed84ce87e3 0x43416783190bbe 0x116448f410d815e 0x2c3c6f089991092)) (q (w 0xb3e35486ab11d6 0x6b41a3801f0e35 0x27ac3c680730066 0xb3416882870376) (w 0xb3c16182c50596 0x7bc423884f01ea 0x146c42687af0352 0x7bc428838d0002))) (q (q (w 0x42f0881b017a 0x399c1c6863510aa 0xc057810d1aba 0x22a200fc0a503de) (w 0x29b2019c8a30c6a 0x1d446088b304ae 0x148c26c81f680e7 0xb0c16686490e46)) (q (w 0x18d43df8901115a 0x7a40c185e100e6 0x24b40e280330bda 0x1d40b5866d0e2a) (w 0x28641f88cd5067a 0x5bc0bf82fd05fe 0xc00f8303014a 0x20fc31b8842815f)))) (q (q (q (w 0x2bc40e410d8006 0x303c2f089b8815f 0x2bc6ae83e302fe 0x5bc05281ef0006) (w 0xf441c340af803e 0x5ac336892d0586 0x1e34507807505aa 0x211c0bf81b50f5e)) (q (w 0x2940f7822b109e 0xb3e057801f02de 0x39c46b886331165 0xc0c17f81b50ae2) (w 0x2bc00182c30352 0x5ac336892d059e 0xe1e00f816f00ea 0x19424b833f0d85))) (q (q (w 0x27ec0a381491652 0x190c05d8115018e 0x39c46b888b1058a 0xc2d082fd1a0a) (w 0x24b4335866703de 0x5bc03a816b0cda 0x64405782cf05fe 0x231c05281e90306)) (q (w 0x19600f817d0fbe 0x22c405dc4d90a45 0x15c2063c0031ae2 0x19401380c71ce2) (w 0x5ac33687150af6 0xb5400f816f00ea 0x1c8c05782cf05fe 0x2940f482cd0c92))))) (q (q (q (q (w 0xc0c0c1838705a2 0x2bc00f81b5059e 0x18cc181886c80cb 0x2bc00f81b510d6) (w 0x18cc18188a8814b 0x31c0da88a6818f 0x7c05280af00ca 0x6d400f4065859e)) (q (w 0x18cc3e140a5815e 0x29418180c78f8a 0xd9a032c2cf00ca 0x194181817f036a) (w 0x196057801f059e 0x29600181b50639 0x2bc0528cd500c9 0xf6200fc003003e))) (q (q (w 0x235c663406586ea 0x113c05e40af91fe 0xc26c85af0a02 0xb1438a869513de) (w 0x6a447f8697125a 0x1b41eb8c3e822b 0x21143198842828f 0xd9c58e80ef0293)) (q (w 0xc0b781b5018e 0xb3e31a87c483d3 0xe1e011817109ea 0x1d411b842f0d2d) (w 0x5cc04443d18006 0x95c4eb87be8113 0x5221e8c3d100ea 0xd9c063807513ae)))) (q (q (q (w 0x10460bf816f0006 0x6d41f883d10679 0xf460b7817f0822 0xffc26884b10075) (w 0x10660b983e6882f 0x10be16f837707c6 0x1c4408081a912ed 0x4341f182c9017a)) (q (w 0xc5c14c85df0bca 0xaa413d80030606 0x2c7435385628863 0x5fc66a833d00ea) (w 0xbfc329832502de 0xc2ef85e10532 0xfc418c82a904f6 0x18d445644338862))) (q (q (w 0x7c21944479166 0x6a466a8a788867 0xc641f885e1088e 0xc219824d0862) (w 0x29a2218c27b003e 0x335416581710352 0x1ea43668d6b0ff6 0x14f41928011170a)) (q (w 0xa642f0830105fe 0xc0da80010b42 0xfca219c4310552 0xeac1f9447f82de) (w 0xa642f289a887e7 0xc5aa82ff044e 0x125e21984310552 0x259c1a98405076d)))))) (q (q (q (q (q (w 0x2c06980cd02fa 0xaa400182970636 0x35c418440cd832e 0xd9c07782d500ea) (w 0x5fc1e880c7014a 0x5221dbc00302de 0x5c43dd41498006 0x1a9c4b083d18fae)) (q (w 0x34c40d7808119aa 0xedc19282cb03be 0x33418081490006 0x125c738827b003e) (w 0x35aa066c4330862 0x352400085e1022a 0x87c1398ccb16aa 0x7c00180cd049a))) (q (q (w 0x33621882a904f6 0x12121dbc273001d 0x248c36a44338942 0x19bc429884d1092) (w 0x7c1d583f307ce 0x125e20283f707b6 0x2f466a86a70561 0x125c5338003063a)) (q (w 0x1ffc219860b04f6 0x7c18b80d3076e 0xc181829701ae 0xaa406683150862) (w 0x5fc52d8dd2876f 0xc744b380bd02de 0x1ffc1db80751982 0x34c06b84330df6)))) (q (q (q (w 0xc5c18a860b052e 0xc21880cd0606 0x305a066c2a904f6 0x251449688ff12b2) (w 0xa1417686b70d6a 0x9443f040d38352 0xa5e08c89de84a3 0xc17389c11399)) (q (w 0x12dc53d8832876f 0x146c11387cd106e 0x34c3f4884516de 0xedc00082e5073e) (w 0xc7c2bd801f0006 0x13ec42440d3855a 0x144c05e8a5f07b6 0xc7068c390b36))) (q (q (w 0xe34000885309e2 0x146c62d821b044e 0xab4069838d05ca 0x1d423343b7863e) (w 0x31c0a483670352 0xc92218c16f036a 0xede00f8431076e 0x2612233cbfb1bb1)) (q (w 0x6a40bb800319aa 0x2e143668d690f52 0xbfc180800305ca 0x10c41db832505fa) (w 0x24b46e14497803e 0x6bc03c823b0d2e 0xd9c0d481df1a62 0xb2c24b81490ae2))))) (q (q (q (q (w 0x10c41db82ff064a 0x22c21dbc01f0006 0x39c424bc8b30c66 0x35aa255c2ff0ae2) (w 0x12ac0da853d0bc2 0x2a22255c2ff05fa 0x119c48f44bb836a 0x167c2968d6a88cf)) (q (w 0x1f5c2aa83db0626 0x1e425b8a450daa 0x1cac25d846710ea 0x224c17686b71246) (w 0x20ec455851b050a 0x1784459879910a2 0x7c00181b50002 0x6e225bc3b70956))) (q (q (w 0x12ac001895d0626 0x12dc31983b71c1a 0x2661fb80988977 0x1d408c80ef13a9) (w 0x5f406387df0987 0x52400f86330976 0x12ac25b838d06ce 0x130c3f044bb876e)) (q (w 0x130e0a4817d018e 0x1d408c81730689 0x132e00181b8868b 0x2d52261c38d0986) (w 0x12ec261830f0626 0x12dc1b384971ce2 0xede00f83b70956 0x204c73880d31165)))) (q (q (q (w 0xc9454483130e06 0xc6a25bc3b702fe 0xb9c1c9c1970726 0x89440944bb8006) (w 0xc9425b84bb0a7a 0xedc202817f1512 0x1fcc1d080bc896f 0x42338ad1064a)) (q (w 0x5fc0018b551a92 0x5fc54443a1880a 0x5fc11283a088cf 0x8961db8467080a) (w 0x5fc192853d0725 0xe4e11283b708ce 0x14f445880d310b1 0x18cc1db817f064a))) (q (q (w 0xc041128e71096e 0xfdc1ea40d38726 0xc3c04487d6844b 0x9b41398d6b10a2) (w 0x178400f80d3049a 0x9cc6b582fd0727 0xc2f0876f04da 0x1f321d0c0d304ee)) (q (w 0xbf4187882f0112 0x1dbc1d081a91996 0x7c0698277049a 0x20ca1d0c0030bc2) (w 0xdd41c08339151a 0x146c2a18501106e 0xc41e883b104e 0xbf442943b78002))))))) (q (q (q (q (q (q (w 0x1fea1cfcd49073e 0x4417e87f31a16 0x11ac21f8dd888cf 0xace17182b30c22) (w 0x204c62d86150e81 0xce454684670566 0x14fc280851306ea 0x426c80af0a86)) (q (w 0x1a5c38a8695148e 0x12ac1c940af846a 0xedc1cf80af0f32 0x1a5434b8a470e2a) (w 0x15ec2f083a1046a 0x9340f4826d04e6 0x2be00f80d304ee 0x8d645d86331171))) (q (q (w 0x2bc069826d0709 0x14c456d84d08567 0xd0405e438587ee 0xe4e00183810792) (w 0x13441ed8c410179 0x2f74269439f8006 0xe7c6548a831592 0x6bc03c8393058e)) (q (w 0x23fc34d8929070a 0x9340f48273092e 0xd9c1368149003e 0x2bc11a80d304ee) (w 0x4ac080816c870b 0x2a6415c43938292 0x25b405e8393058e 0xef403c82370d36)))) (q (q (q (w 0x7c12681e90006 0xe34069827706ce 0xe144c580af0566 0x6bc1fb86a08567) (w 0x2bc1c2898b0566 0x34c126827703d2 0x10245ab40af803e 0x304418e8b0911fe)) (q (w 0x2f43128355049a 0x2ef41a7836519aa 0x5bc0bf820d0672 0x7c00183230e7a) (w 0x12b4250860b019a 0x34e05784b1127e 0xc2412683e91a9d 0x5bc61f80ef15ba))) (q (q (w 0x20cc49f85c90aba 0x1e42106c7b30006 0x2fec12682770112 0x1f4410683031092) (w 0x25ec25a801f01a6 0xc8469840d3815e 0x2b72106c0af0646 0x1ecc61f80ef14ba)) (q (w 0x20cc268816f02fe 0x118c32542b38006 0x135c2888339017a 0x166452385550a7e) (w 0x934335819f1a9e 0x3bc58e816b0612 0xc419816f0f66 0x265c4ea88488573))))) (q (q (q (q (w 0x2f4181832387be 0x21f461f82b900b6 0xf6c00188330c16 0x21dc15984050f22) (w 0x2bc069801f041a 0xc0c6608322841b 0x20cc268805b017a 0xdfc02642b38006)) (q (w 0x44406e8a910136 0x118c5c988491892 0x21cc42e80bd0606 0xb544eb87d10fe2) (w 0x5ac33686650cd6 0x69c001883301de 0x2c74184824f04a6 0x1ecc3c88c3f01de))) (q (q (w 0xacc0b7817d02fe 0xc43e883310ee 0x2bc069860b003e 0x242828990809b) (w 0x318418885eb0a52 0x11b459784371716 0xfdc28e8a6306da 0xc069820d009a)) (q (w 0x2bc30580cd0456 0x1360d281668013 0x119204dc52b0a81 0x1ea2066c69b12da) (w 0x20408c89d501de 0x1b3462d80030fd2 0xc0c18b83150622 0x34e00480af003e)))) (q (q (q (w 0x264c49f8a950bdd 0x2bc0698273095a 0x6a4396885081bb 0xe0404d870107b6) (w 0x214c417884d1c3e 0x241de801f0006 0x5bc1f3420d81a6 0x1c9c1f342b389a2)) (q (w 0x1e5420c87d48573 0x101415c809b0702 0x83404082b307b6 0xc5c1818009003e) (w 0x2bc06e862d0aaa 0x189c1398dcc8137 0x37605780d30136 0x1bec1f3871910a5))) (q (q (w 0x5bc066823b13a2 0x20406e8a9f0b92 0xc04d86271806 0xc0c0698009003e) (w 0xc2204dc0af062e 0x5bc066c00319aa 0x836142810281bb 0xace4ea82ed135a)) (q (w 0x78c16a80310221 0x14a442c87af100e 0x2f466a82b10566 0x19ac33689330cca) (w 0x182c00181a907e6 0x374052819f04e6 0x5bc0bf831f0102 0xc0c18b809b00b6)))))) (q (q (q (q (q (w 0x34c0578009003e 0xc305831c8013 0x29611080268137 0x1e2c12b830306f1) (w 0x241158003107e 0x22ec31a88b4815f 0x5bc00f80cc81a7 0x194c5778a18819b)) (q (w 0x3760bf82ff05fa 0x24e2088c635112d 0x114c16882cd08ba 0x88607a833f0586) (w 0xc15180f5059d 0x95c48042a387e2 0xace11d82370ede 0xae6004801f0006))) (q (q (w 0x7c0bf834505bd 0x250c36b42cf8012 0xcf2168c1130242 0xa1408a432380ea) (w 0xc0b788dd11de 0xf745fb89da822b 0x5cc057433f82fe 0xcfc001878b0286)) (q (w 0x2be18b80030f9a 0x1adc4a285e10571 0x7c013828505da 0x331c3cc434f987e) (w 0x37cc03a81150b02 0xd3c5d185e10572 0xbb435b894511d6 0xc0c004801f050a)))) (q (q (q (w 0x4562ef8027015e 0x303c0b9899f0f5d 0x2400f87cf0f1a 0x2be05783170606) (w 0x4543ec83450f35 0xcfc18b801f015e 0x9341468324815f 0x1ad44a2892d11fe)) (q (w 0xb3c16882f10d6e 0x2f418183e3003e 0x6a418b83770006 0x2bc08685e50e22) (w 0x2f208ac0270012 0xc0b6828d8202 0xae600480af021a 0x1b40408ac30d7d))) (q (q (w 0x26dc16f817f0572 0xb2417986b912da 0x4541f18285003e 0x240578377021a) (w 0x111a057c3170606 0x33408ac1a90bc2 0xc641f8817f0646 0x2332066c009015e)) (q (w 0x21543df89bf126a 0xa5c42d42b99896 0x8c15c86350f8a 0x322450c831305fe) (w 0xfc418c801f1512 0x33400480af01a6 0x204561838a852f 0x22419e8bdf00da))))) (q (q (q (q (w 0x2bc069801f0232 0xa5c12680cd0012 0x5cc4cf87c481a7 0x34c42d80dd067a) (w 0x2405783f1003e 0x1efa15cc297049a 0x37419e8173133e 0xae431a80d310aa)) (q (w 0x2405783f1003e 0x267a069c297049a 0x7c3df82b982ea 0x93400480af07e2) (w 0x198c19e42cf852e 0x8c0668319059e 0x336057800901a6 0x9ac167c30f1431))) (q (q (w 0x1f12135c3191c82 0x18d4135833d0572 0x9340698023019a 0x2bc1f8801f052e) (w 0x18d442d40098012 0x44444e401f90aa 0x4ac08a8976815f 0x290a066c3f1050a)) (q (w 0x332069c9330256 0x33605781f70546 0xc9412680dd0055 0xe2c35682c30596) (w 0x11ac4cc88e10dee 0x6a40ed845908d2 0x9c15183f1088e 0x17840018009017a)))) (q (q (q (w 0x33400f85df015e 0x133a015c003017a 0xeb42b68a7d0c56 0x177c50b83dd1746) (w 0xae01580090bc2 0x133c65d88f90891 0x1284276833f1746 0x16b437940af8bbe)) (q (w 0xd0419e845500f2 0xe8c4ed845907b6 0x2522066c4cf09a2 0xe2c1a080790d12) (w 0xcf41ed814102ee 0x8c235855d13e6 0x128c541849f093a 0x111c05e82a3019a))) (q (q (w 0xac2f080af07e2 0x3459b402b8006 0x2cb4171856b17de 0x14f448f8a97076a) (w 0x16842f08a170022 0x182457c40018002 0xac000cdd90002 0x400440118012)) (q (w 0x1e0434487b28003 0xcfc5d187bb07b6 0x1efc46a85e107ba 0x443d680bd0002) (w 0x53c17740018006 0x19ac3d789330232 0x1d412b8b950606 0x1e943df88d5017a)))))))) (q (q (q (q (q (q (q (w 0x1eb43d887b90f02 0x5f40bf816f0006 0x18a2008c001036a 0x1924391852309ae) (w 0x1c5416282c30542 0x94c12781e5125a 0x2554184866d100a 0x1cc0d4816b0c6a)) (q (w 0xcf4191844701de 0x2372015c0090066 0x101a019c003181e 0x29f4266861106d6) (w 0x8242b6862b0c4e 0x28cc1158315063e 0x4401583030012 0x5bc0da85e10bda))) (q (q (w 0x2822039c00102fe 0x1cc3768d51034a 0x177c66a8a33004e 0x240be822b0006) (w 0x4401583030066 0x5fc0da85e10bda 0x1622015c00102de 0xefc33d8375182a)) (q (w 0x1bb44198b5f07ca 0x464004822b142e 0x1e2c12b808903ca 0xce001883b105e) (w 0xa2406d84150191 0xbba039c11901d6 0x1cc41b40c98502 0x20c427881a30066)))) (q (q (q (w 0x2240f681e71072 0x1e2c12b8239105e 0x9c001822b155a 0xcc2f0883a8067) (w 0x248c2ef80270192 0x19bc49989b3128a 0x2c6408c866b0cda 0x1f345568303105e)) (q (w 0xc015883f07e2 0x5f40bf816f0456 0x60088001036a 0x1245928b7b0fbd) (w 0xae41b34011881e 0x52418c824d04ee 0x2a2410d8b548057 0x7942a38c030056))) (q (q (w 0x2a6a015c3190012 0xce0018b5505ce 0x1260778175176d 0x93418c827706ce) (w 0x5240638a8900e7 0x1cc0a440898002 0x2a441a180bc80e7 0x2c4c1e2804b03f2)) (q (w 0xc1ed83f7035e 0xd9c0a483190a72 0x5ac337892302fe 0x179424b40cd82de) (w 0xa1401384dd09fa 0x167428982fd071a 0x1924345870f019a 0xb5443588a70cb2))))) (q (q (q (q (w 0x24b438a82c50586 0x93c184866d0306 0x3bc039816b04a6 0x5fc1b3804900ea) (w 0x524063808902de 0x400485390632 0x18dc3df4073853e 0x1ce18880728113)) (q (w 0x134c59e8a5908d9 0x19846e040cd8002 0x266425c86f7050e 0x5dc05e80f508c6) (w 0xb1c26b80270fc2 0x2cb45e1881900f2 0xfdc20089811952 0xc06683db07fa))) (q (q (w 0x22a443680090af6 0x406381490c66 0x2a240008367049a 0x26040f484d0819b) (w 0x15ec03c82330462 0x1aa4613848081b7 0x3d412a8d41058e 0x2f422c83db1302)) (q (w 0x2d1c26784d1086e 0xb54319857b0006 0xa7c06640dd8292 0x3ae13b8db4819b) (w 0xa1420880cd01b9 0x6840c082fd071a 0x9c06382d5034e 0x5240d484970bca)))) (q (q (q (w 0x212a066c0eb0002 0x36c0d7898103d2 0x1b403c82330462 0x40758367019a) (w 0x2aa066c6330af6 0x7a206dc277080a 0x27a426840dd82fe 0x45617e838c8223)) (q (w 0x1794013814f850a 0x10420edc1490347 0x6a424b81110346 0x4063814905aa) (w 0x53c0a44111819a 0x125c0ed8410829f 0x2aa0d1c1490352 0x1a820edc58f0b22))) (q (q (w 0x2a242c984d306c6 0x44c69441e98a22 0x128c24487e103f3 0x102435582c70cd2) (w 0x53c37382c10972 0x116405e836701ea 0x52400184d31782 0x22a44368001018e)) (q (w 0x15144f480270916 0x17940ed81e909ae 0xb5406681110346 0x240c0819f0c66) (w 0x125c0d381a1018e 0x403981490352 0x7e43ef40cd8622 0xb1c33484a30912)))))) (q (q (q (q (q (w 0xb0425c84090d56 0xd9c07a814f0dce 0x134c5e08459017a 0x21ac0a4800309a2) (w 0x27a4268848b114e 0x12e424082c68223 0x133c05e8459086e 0xe320d1c003168e)) (q (w 0x1f7c17e817714de 0x13145e08367061e 0x134a0fcc001018e 0xadc0d181f913d2) (w 0x135c2a281110576 0x31c0c0819f03d2 0x6a424b81a70342 0xc4406680730292))) (q (q (w 0x1b7a088c0090002 0x154c28883750672 0x6bc30b85ab09ae 0x44c00882c70d5e) (w 0x253c4c4814f13ea 0xe34333897d13de 0x5ac545866b0cda 0x5f41b387df01de)) (q (w 0x8ac088816f02fe 0x31c0048181033e 0x6a424b81a70342 0xc4446380730292) (w 0x406688a710d6 0x21bc74241118b42 0x3740f48545044a 0x44403682330462)))) (q (q (q (w 0x6a424b8009033e 0xc4400080730292 0x2a2c08a40dd819a 0x76c088c17d0fbe) (w 0x334063814901ba 0x31a06ec0010622 0x44600081490222 0x151c08881db03d1)) (q (w 0x125c004819f01ba 0x403981490352 0x125c08180cd0622 0x403981490352) (w 0x165435040dd8622 0x179401381111512 0x5240d484970a4e 0xaec53741118002))) (q (q (w 0x5bc0be84110fbe 0x31417741158292 0x79c0f681910c8a 0x19444f782370b5e) (w 0x53e37086d90d3a 0xf141ba802b0aa1 0xa1400484d7029e 0x8240a48027071a)) (q (w 0xa7c1c68285022a 0x69c0d080c70302 0x179401388a710d6 0x66c0a481a9092e) (w 0xf6c2cc824d0456 0x165c1fb8e85035e 0x3ac03983110222 0x334000800901ba))))) (q (q (q (q (w 0xc4418c402b85fa 0x31d2015c0010056 0xc0c72940738002 0xc54004822b1a32) (w 0x1f7a039c02b00e6 0x5bc20882d50d46 0x25e401382851536 0x6bc03c821b0626)) (q (w 0x166c1c6836707ee 0x15ac17f80eb17ea 0x5240638b5504da 0xac17380730632) (w 0xae00080090006 0x794491880b0aa1 0x5d438983090cde 0x125c1b383db0352))) (q (q (w 0x3ac2cd81af187e 0x9cc0048d331806 0x524077802b0632 0x17aa039c001018e) (w 0x148c26e80798b42 0x93c324870f0e46 0x12416688a7101a 0x125c0d489151306)) (q (w 0x15ec0e285390006 0x1c5400483190056 0x524077816b0cda 0xf0a066c001018e) (w 0x2034127804b050a 0xc2416282cd114e 0x14e448a89830092 0x5ac336892d0012)))) (q (q (q (w 0xa1c62840dd81de 0x78c16589d71a82 0x28c05080310426 0xca4077822d0096) (w 0x12e0d38181033e 0x13bc3ef8c37013d 0xbc2d48b930062 0x2b9c24081930812)) (q (w 0x4416381391506 0xa1c1c6830105f6 0x71413d827f050a 0x19ac4f7897d0632) (w 0x19bc32e866d129e 0x31c0a480ef02d6 0x1912008c003017a 0x8a420986c306f6))) (q (q (w 0x16ac62785af09de 0x42017c1810652 0xae4127802f0a8e 0x2f404b833b0096) (w 0x6040d3851109ae 0xdd419c80dd033e 0x9c1e283c70652 0x299c29485e507b6)) (q (w 0xc1b38095019a 0xccc0e285390456 0x1cc2b482dd0852 0xac18c82730012) (w 0x19b4496866b13de 0x5ac33789230cba 0x4063814901de 0x5fc0554011877a))))))) (q (q (q (q (q (q (w 0x2a9c700402f880a 0x9ec19c82fb1322 0x28340f282c509fe 0x125c0be84310352) (w 0x34c439680ab0a26 0x6bc496871507ee 0x1d40b580110cda 0x52411580ef02ea)) (q (w 0x9cc0178367018e 0x400483190056 0xbe04487c28023 0x133c2aa8a9f0bad) (w 0x18c2458217153a 0x229c3248d2903ce 0xb0416682d50752 0x270c0c081a70936))) (q (q (w 0x25dc3348b0f125a 0x1adc35c86b501ea 0x9c52180bd050a 0xc8416f85e505a2) (w 0x14e4001824d04e2 0xf8c2788613038a 0xddc086802f0606 0x447188001062e)) (q (w 0xa42018c0090056 0x43419282d10596 0x11fc16481a48097 0x9c07a804b00ea) (w 0xf8c00185e5017a 0xddc086802f0606 0x416f8031062e 0x2401580111c62)))) (q (q (q (w 0x9c07a804a80c7 0x18c0bf85e5017a 0x43418b83770062 0xc0c71883e3005e) (w 0xac00480010006 0x160427e40318022 0x1f433a895509ba 0x7b40f38a910caa)) (q (w 0xa140d480090a72 0xbc445f886b114e 0x18bc499871505aa 0x26f40b8866b0cda) (w 0x6a44bb827d030a 0xc438881c5021a 0xddc18183e305a2 0x44000802b062e))) (q (q (w 0x18e000810d01de 0x95c336892f117d 0x1d402480ef02d6 0x18c0b7817f05be) (w 0x408687110352 0xc0c72a40498062 0xba031c3e10eb6 0x4401880630092)) (q (w 0x2411580010056 0x26040805c8003 0x3132008c1190349 0x34c335402b8436) (w 0x266405e403197fe 0x12d438b404988b2 0x1bec0d289bc80bb 0x20dc3ea884d0f6e))))) (q (q (q (q (w 0x1a1c21740638006 0x1b41818317095a 0xc4418a8c5d1466 0x10c31584b10a9a) (w 0x10ba039c4a10002 0xc0c18b87a7197e 0x1fba044c4a100da 0x25c0734095881e)) (q (w 0x23c09f818b095a 0x177c14c84a10dba 0xc5c00180730112 0x18ac1f683030622) (w 0x1ce0f280010086 0xc26485091a7d 0x177c18f80010086 0x10c31583ed073a))) (q (q (w 0x1f8a044c4b10002 0x1284044409f8c56 0x19aa039c073013e 0x4844928077007e) (w 0xf8c16f86d7005e 0x32fc18e842f06ee 0x79403984a10992 0x14e418183170006)) (q (w 0xfe0b780010916 0x128436e83cf06e5 0x153c68c81d703aa 0xc5412282470aa2) (w 0x4021862b0622 0x1cc616803e80e7 0xfe0008043063e 0x9c09086e30179)))) (q (q (q (w 0x1fa462d87fb0f52 0x322405785df0d9a 0xc5c18a80030c16 0xb2c24583030622) (w 0x10ba039c03f064a 0x105c12481e500da 0xc5463a81d318be 0xfc1928303062e)) (q (w 0x402184ad0942 0xfa44d4408980e6 0xc0c00080430d26 0xfc19280890c56) (w 0x12a4384403f80e6 0x17646618a171732 0x38c4699875b01d6 0xf84516856718d2))) (q (q (w 0xfc62e8303062e 0x40218311062a 0x2262d8862c80e7 0x6b42c0857f1b81) (w 0x11e436b409f89fa 0x16ec60483750812 0x189c04f84d70aa6 0x22fc22586bf0112)) (q (w 0x1b431782d5114e 0x126c1228247033e 0x9f40f28711017a 0x17940c2827b0506) (w 0x248c01382ef05e2 0x25f44a787150cba 0x19b433781a51266 0x3bc4de81190cd6)))))) (q (q (q (q (q (w 0x7140b7817f05be 0xc5c1bb8003063a 0x1cc017830307c6 0xc4418a803f18ba) (w 0x277a044c0010086 0xc941688c5f03ca 0xddc1f1802f0112 0xc5c001831d00e6)) (q (w 0x10c18a8c5d0606 0x2e52039c3110002 0x79417686b912da 0x3174644816f048a) (w 0xc440008043062a 0xa140368003017a 0x22603985df004e 0x2ddc61e86271b21))) (q (q (w 0x22412080a183ae 0xc5424c831118ba 0x1cc51980010086 0x1d3427c8b808113) (w 0x964249835f0442 0x162405a845708c2 0x1bec289840f15d2 0x2b9c308855500c6)) (q (w 0xf3421485d10a9a 0x1fb42668dd707b6 0x112c424808f0f92 0x24b44a789b31246) (w 0x19ac336866f13de 0x21446b187af02d6 0x213c3f588470f1a 0xc5c309808910aa)))) (q (q (q (w 0x126430585ed0606 0xfc62e8c8902de 0x2f42f08311062a 0x1b42ef80270006) (w 0x10c0398a33143a 0x28412240898002 0x20bc08c85f703ca 0x317418180030112)) (q (w 0x10c18a84990622 0x1b40398a330002 0x121c225891a8113 0x6943ea89230226) (w 0x33540b580310cde 0x1f6c3c187cf0fae 0xc0c18b80890f9a 0x32240b7860b0a72))) (q (q (w 0x10c18a803f18ba 0x2f42f083110002 0x1cc2ef80270006 0x30b4021403180da) (w 0x292442440898002 0x59c50487130226 0x28e03b844a8143 0x21243e48ba51bad)) (q (w 0x28433789230146 0x17840b783170562 0x21546618003017a 0x7941538a050f1a) (w 0xc4124819f048e 0x177c01380890606 0xfc62e8c890932 0xc440008043062a))))) (q (q (q (q (w 0x1eb201fc0730c16 0x79401f882f134a 0x2f40448031048e 0x126418183170006) (w 0x4021831500e6 0x290c49887388063 0x9c1ba80bd0242 0x2bc2ef82950ff6)) (q (w 0x384c36687e918b6 0x9a4130832118ea 0x402180030062 0xc0c1888317062a) (w 0x13b425082228063 0x16342d587fb0b7a 0x178405e8d0309b2 0xc46a483210006))) (q (q (w 0x98463a85df004e 0xc54000804304d2 0xb64521403f8622 0xa1401f87490ca2) (w 0x31d419085df004e 0x9a413083170d9a 0xc4418a80010086 0x414e8042807f)) (q (w 0x25da044c03f00e7 0x33641dc819f1aa2 0x40218ba90c5a 0xfc0188303062e) (w 0x18a050c027050a 0xc0c18b8d510e96 0x1cbc6eb8cbc80c7 0x174430384cd00c6)))) (q (q (q (w 0xa9c05e80a10b7a 0x177c4ca80271a7e 0x182c01883030006 0xfc0448c8905ca) (w 0x1afa031c0010086 0x22638882df0d62 0x402184a9048d 0x7f4585842c8143)) (q (w 0x26542d98d310dae 0x10841078cd50142 0xc54001800b0846 0x102403180310606) (w 0x10c192816f185a 0x622050c03f0002 0x2c41228ddd1abe 0xc0c18a80010086))) (q (q (w 0x17ec43e40af8062 0x253c4918af5091e 0x1c1c317866d0cde 0x29c6a88003017a) (w 0x319c03683db0992 0x1524123819f0b3a 0x33540188317048a 0x5bc00180bd0112)) (q (w 0x1024616803f064a 0x402180630bca 0x13240538b60816b 0x26540f2859d18ce) (w 0x33540578089016a 0xc0c18b8003017a 0x10242f280630062 0x10c192816f185a))))))))) (q (q (q (q (q (q (q (q (w 0x3254050803f0002 0xfc03980310606 0x3252044c0010086 0xc400080430606) (w 0x2a441a387f48143 0x1b431782d5114e 0x91c05e849b033e 0x7940f981eb048a)) (q (w 0x24cc4a782f105de 0x4640b3866b0cda 0x1c4401782df1ab6 0xc5c00183770d8a) (w 0x30b401885e5038a 0x1cc050832502de 0xfc000804300c6 0x354413d8976805f))) (q (q (w 0x33645d585bb033e 0x166466a84c90c4e 0xbc4ca8d310b3a 0x138c04480a1064a) (w 0xc0c18b80030bca 0x402180730062 0x6dc2f5402f807e 0xc4ca859919b2)) (q (w 0xc418180010086 0xbc01f806300e6 0x356c08c804c8113 0xc5c0b7808906ee) (w 0x136017802700c6 0x1a4c1bb8d5b0095 0xc0c18b804d064a 0x4021806300e6)))) (q (q (q (w 0xbe0178027007e 0xbc04d8a310219 0x195440a8500807f 0x2e441380c9033e) (w 0x177c0578027048a 0x248c41d80a31066 0x19bc5c189330e2a 0x7cc0f5866b0cda)) (q (w 0x1eb43858b9f03ca 0xcfc3c58119007e 0x98404d883f021a 0x20f43f487cd038a) (w 0xbc3f388311072 0xc5400080430006 0xbe0188311062e 0x1364162827f013d))) (q (q (w 0x2e40368027033e 0x2bc01e85df048a 0x214405188490162 0xc5c3e7803110a6) (w 0x71442387eb109e 0x5fc3c6816f10aa 0x10c1308c891ab6 0xc4418a8c5b0002)) (q (w 0xc017882f0c16 0x19b438a892d0606 0xfe33789230cba 0x316c13080311b9d) (w 0xc0c1888315005e 0xf2025c0010086 0x2e54424806d0162 0x12c018803f0e26))))) (q (q (q (q (w 0x356c0bf878d02de 0x402182611912 0x20bc188831518b6 0x2f41818003005e) (w 0x25340b5403f8006 0x336403b819f1ab6 0x16640b782d51092 0xc943c687af1a62)) (q (w 0x216434981bb132a 0x316c130803f07c6 0xc0c018802f105e 0x10c00183150622) (w 0x5f4506402f8002 0x4ac66982c68063 0x317c0f282f10226 0x9a400183250372))) (q (q (w 0xe3400080430632 0x24cc0178031005e 0x1d4470640318cd6 0xc641348bf3007f) (w 0x12e0008043005e 0x943b880d10589 0x34c45138203033e 0x24b40cb8145191a)) (q (w 0xc641348d5b0cda 0x5fc0a480010086 0x13601780310096 0x13fc16a834114ad) (w 0x24b406382c309fa 0x5246ad866d0e2a 0x80c11a84970a26 0x10c00182690a92)))) (q (q (q (w 0x13429480310002 0x121a031c02f0632 0x342c1ba82c71506 0x121a039c02f0a86) (w 0xe042cd82c71592 0x2c4c1e483db06ea 0x65c031807309f2 0x19bc491866b148e)) (q (w 0xd9c0b781491ab6 0x125c297804b02fe 0xbe40f28cc300da 0x14a42a48203046a) (w 0x134001831904d2 0xbc01880010086 0xfdc3bf88e88097 0x1524101804b035e))) (q (q (w 0xc4026852f0a52 0xbc18c82690006 0x5aa018c0010086 0x76c036816f1ab6) (w 0xfdc6988d330a12 0xc6413481490006 0xc40008043005e 0xd9c6ad87128097)) (q (w 0x5241928c2d02de 0x4021831904d2 0xbc02581af0062 0xd9c6ad8056809b) (w 0x1340ef859d080a 0x31c018804b035e 0xbc18c82690292 0xca018c0010086)))))) (q (q (q (q (q (w 0xbc18c82691512 0xce01880010086 0x1dc0d783f713e1 0xc64134800300da) (w 0x12e0008043005e 0xc4017822716a9 0xc2838036809b 0x4021831904d2)) (q (w 0x942031c02f0062 0x27541768119050a 0x19ac499817d0632 0x5fc1b3804b02d6) (w 0x5bc01781491ab6 0x83416240738066 0x79401b8245033e 0xc17e838d00e6))) (q (q (w 0x4021831904d2 0x5ac336892d0062 0x356c0bf83670096 0xcc0b7802f0292) (w 0xc41dd4033809a 0x4021831904d2 0x1cc1c64031805e 0x18c01781e50062)) (q (w 0xc6413480330b32 0xc60008043005e 0x14f424c8525006d 0xc13481b5064a) (w 0xce01880010086 0xe1c00f811912a5 0x356c18982ff0046 0x10c19282cb0ca6)))) (q (q (q (w 0xbc01983f10002 0x65c0e1831a8097 0x10c00180370332 0x12c0be80310002) (w 0x12e01885e1005e 0x8c00f81190eb1 0x28641f8830f05fa 0x10c025826104ba)) (q (w 0xbc0198cd50002 0x1784018404d8006 0xbc12e82ce80c7 0x10c02582610066) (w 0x177c01840738002 0x1b40088b188113 0xfc417e8603003e 0x8c0b9825d1432))) (q (q (w 0x111c133833d00e6 0xbc0448027009a 0x4021804b04c2 0x1262008c03300c6) (w 0x4401883250436 0x6d4000804304d2 0x8c385801e8067 0xc940be81c3003f)) (q (w 0x440f280010086 0xc446a8003017a 0xbf400f4023805e 0x2f400881e5061e) (w 0x7e01788d50006 0x194a018c0330061 0xbc01880230436 0x7c6a540238022))))) (q (q (q (q (w 0x9a412e801104c2 0x600080430046 0x1b44f6401182a6 0x117c4b681690006) (w 0x44c00084f1000e 0x8e35e87de803f 0x210a00fc12d003e 0x22c42f4888d178a)) (q (w 0x44c0968023003e 0x44383401f8002 0xbe036816a8047 0x18c2018c001130d) (w 0x12e35680338002 0x23c3728c790489 0x1f0a026c03d1bba 0x25b4017806382ea))) (q (q (w 0x9ec3e982c50d56 0x67c04587a105f6 0xf404786e5003e 0x1340d988431bba) (w 0x3014013401f96e6 0xf603187a0805f 0x1acc49d876316f9 0x14ea026c0010556)) (q (w 0x117a031c0010102 0x43ba40738002 0x26e19c83308113 0x60c0c2818113c5) (w 0x103c2df8518813f 0x15844d740a18002 0xf02053c0010922 0x97c68740af824a)))) (q (q (q (w 0xa1411987e48163 0x9a05ac0011342 0x16ec01340b98bce 0x3262d085da818f) (w 0x139a066c90b004d 0x16d401340d18b42 0x3762db802681a7 0x17f2073c0010c09)) (q (w 0x107401340eb8002 0x4462118026821b 0x162a08ac5b9004d 0x431041218002) (w 0x4fe0008586824b 0x187a0a2c0010c39 0x168414c41498002 0x54e0008946829f))) (q (q (w 0x26320c4c5a1142d 0x44c741938002 0x66e00087308333 0x1dda0d1c0010555) (w 0x44ce41a58002 0x6be0008778835b 0x268a0d9c00112ad 0x168439741b58002)) (q (w 0x6ee5fc80268373 0x11220e1c5a117c1 0x16845ec41d58b42 0x78e2d08bb883b7) (w 0x23b20f4c5a10889 0x428c41eb8002 0x7e60008c4283e7 0x34fa0fec5a118e5))))))) (q (q (q (q (q (q (w 0x41c842098b42 0x83e2d08b48841b 0x257a109c00112d1 0x462242178002) (w 0x88e00086f08443 0x412118c00113f9 0x452541058002 0x8e60008902846b)) (q (w 0x1752127c5a10771 0x42a542518b42 0x956000893a84a7 0x1da212bc00106a1) (w 0x168448742598002 0x9ae000842484bf 0x9a136c5a10871 0x457e427d98de))) (q (q (w 0xa0600084c684ff 0x237a141c00105ad 0x421a42898002 0xa562d08ba68523) (w 0x8fa0aac00102a9 0x1684170423f8002 0xa6634c8026852f 0x19fa14ec5a10ed5)) (q (w 0x4483429f8002 0xaae000847c8547 0x174a06ac0d5004d 0x168427442b78002) (w 0xaee44380268573 0xa6a163c0010705 0x6ac013429b8b42 0x9e1cc80268357)))) (q (q (q (w 0x19a164c0010d8d 0x42fa40678002 0x676000819c859b 0xfa000c00106f9) (w 0xa140c9403f84d2 0x6bc26c8da4859f 0xb5e43a887705a3 0x1cac1488d590a7d)) (q (w 0x168c0a24291835e 0x214c0f5885085b3 0xb7e03f816c85bb 0x5de0bb8ab50f15) (w 0x6e2170ccd50369 0x20ba0dcc481086e 0x1cc4b68303081a 0xb8e66a87cd0f5a))) (q (q (w 0x1214178c1130369 0x1eb40bb84530812 0x266441b8a7d093e 0x2f422c8073161e) (w 0x1eb20bbccd50f9a 0x5dc4218d2300ce 0x1cc5878cd51332 0x2f422c82e3108a)) (q (w 0x5d4084816a80cf 0x20fc3c58aad0afa 0xc946658cd104c2 0x5f41878b6f028a) (w 0x1d8c4b680eb0f5a 0x1cc165865b0ea6 0x11642df89730346 0x207c41940eb80ce))))) (q (q (q (q (w 0x1e2c5cf80570226 0x114c41b840916a2 0x1cc4b68b0f1332 0x2f466a84b30f5a) (w 0x3ac4218a7d08d6 0x2112075c06708b2 0x19e03380eb062e 0x2664075c94f0349)) (q (w 0x5de5ae87ac8213 0x40c41d42e3862e 0x19c22c8cd50502 0xbce05e83f91066) (w 0x33440944309961a 0xc2440c860106de 0x1e2a094c17702de 0x1eb4094830982ea))) (q (q (w 0x206420183088253 0x5dc0b784cf09a6 0x5dc18781290f5a 0x2364180882e8253) (w 0x25b43d6812901e2 0x33540a9417780e6 0xc460bd8dbc8613 0x1b418442f385e6)) (q (w 0x5de0bb80bc8633 0xc6e0948cd50471 0x13442518177106d 0x27120bbc17b05e6) (w 0x1154081833901ca 0x54c587806d155a 0x11bc09480730212 0x2ab4540830482f7)))) (q (q (q (w 0x5ec094815300da 0x5dc66a831b105e 0x334a0bdc537017a 0xbc60be8cd505e2) (w 0x5ee0bd88370252 0x12bc61480a30179 0x19c0bb84cf0f16 0x2a3c0fc42f3907e)) (q (w 0x308c26741f9907e 0x1ccc0fc8833060b 0x1d4c35282cb0a2a 0x1e2a0fcc83f0346) (w 0x210c69181f902ee 0x2a4c494806705e6 0x21140be883b107e 0x133a02ec06700ba))) (q (q (w 0x19c02e817d066a 0x1e2c66a871280bb 0x25b4419812902ee 0x17840bd417780e6) (w 0x172a02ec17700ba 0x7da0fcc17d11ee 0x5de0bb817b00ba 0x1f7a05ac0b502a9)) (q (w 0x5ee3ea87cf057e 0x5c43d782150f6d 0x15741ee845902f6 0x356c1d5816f0806) (w 0xc0c0bc800305c6 0xc5c250848b127e 0x424142884c82f7 0x11d44cc42158326)))))) (q (q (q (q (q (w 0x8a42d542bf881e 0x8340f3822989b6 0x69c322870d05da 0xb1409381230352) (w 0x1ab414280b50326 0x6944e180330ca2 0xb8c0ac823085c7 0xbce4a8816a85c7)) (q (w 0x6ca0a7c2a9029d 0xb544b941b38b7e 0x3d4084889d1136 0xc764e181a48553) (w 0x1ca0fac28503e9 0x12543a243238d1e 0xcce2ab82d08653 0x7d219acc130085))) (q (q (w 0x1bec0da41f58596 0xcf6433879a8677 0x1e143cd819d0f45 0xd163c6878f0f2e) (w 0xb32157c0f5055d 0xb361658325049a 0x88a01fc303007d 0x1bac20d434783ca)) (q (w 0xa04191842b018a 0x6d4020807f0682 0x40424d407f82a6 0x3160398b0f10be) (w 0x20c218ec31d0b5d 0x20c21a7c0c50172 0x23221a8c0c50bd2 0x2c3c38a84510be6)))) (q (q (q (w 0x21ac03981f3034a 0xd44431885f0bc6 0x20c4195832d064e 0x1352062c34f018a) (w 0xa2c6d441f38946 0x4ea145cb03072a 0x32a09dc48715ce 0x26245b540cb86de)) (q (w 0xc9e1018a811472 0x2f2195c197084d 0x59a196c3390336 0xd3e062816b102e) (w 0x39a1a8c8cb1935 0x381c3fe43558a2a 0x8621afc181030e 0x256c0b3421986a2))) (q (q (w 0xc41f42c18582 0xd9e39281b486a3 0x1cc4b688cd0f7d 0x20fc09787db0226) (w 0x128c27a412f8006 0x13d462581b486e7 0x121408084a306ef 0x20fc4448111025e)) (q (w 0x2b2c14c43798172 0x12241bc8007019a 0xdee005812f0222 0xdec14c810309c5) (w 0x4441bc8007019a 0x53c1bcc00b025e 0x1c7c05d414f8006 0x178432b88ad1202))))) (q (q (q (q (w 0x52445f855f0b86 0x382c0e289bb024a 0x68c3b188a3100a 0x23ac45a88c10086) (w 0x29941bc82ff035e 0x1ed439140bb825e 0x26ec4b688eb0a46 0x22b426c8073035e)) (q (w 0x1f6c27a806d033e 0xc0412382451706 0x382c0e2826105ea 0xc0c46080bb05fe) (w 0x20fc511848b100a 0x22d40a7828f0526 0xde406b812f14ca 0x4040a940bb818a))) (q (q (w 0x10c2c184f50293 0x153c69e8188838b 0x15e417a8301038a 0xa3c1bc82ff1c16) (w 0x273c149883f14ea 0x71609780d70016 0x712147c5830291 0xc0c444814f0176)) (q (w 0xc0427a40bb829e 0x1b45248582838b 0x22b42f1883f04a6 0x79433c85e10086) (w 0xa4e09780bb05f6 0xaf60f582bd08ad 0x2eb403681c51729 0x10242d782bd0be2)))) (q (q (q (w 0x27bc1ba84891112 0x6b4144896d161e 0x178445684d900e6 0xa4c45a8835107e) (w 0x2ec17d81e506f2 0x11646eb4293825e 0x2a9c1fa8090857b 0xdee0058007069a)) (q (w 0x1d242a886511055 0x135c19b85af049e 0x21540058e4f06f6 0x2eb420f840906f2) (w 0x22d2127c12f08f6 0xde442a8285041a 0x93c532437b8086 0xa14097837b1b4e))) (q (q (w 0x54a127c37910aa 0x1444456437386e6 0x5d415e82f286f7 0x2eb215ec8890f7e) (w 0xdac1bd42f388f6 0xb141eb84d9033e 0x27bc49683390b5e 0x4040d681a50646)) (q (w 0x34445a88890812 0xdae1bc812f1492 0x17a445684d90639 0x22d4204836b107e) (w 0xcdc1bc812f1492 0xf5a18ec41f071e 0x84c456834d0282 0x215417d821383ca)))))))) (q (q (q (q (w 0xc74001883f050a 0x107c1ba838f066e 0x1b452488b501ae 0xbcc2438379025e) (w 0x121a1a6c12f00da 0xc7609782f3063a 0xbec1ba8213066d 0xa1442a8487052a)) (q (w 0x22d417980d7083e 0xc741bc812f1492 0xdcc15e40d786a2 0x1e741a6841f0812) (w 0x20fc08080d70116 0x23c206bc8890006 0x2c00380911492 0x2a9a109c0d7025e))) (q (q (w 0x97c27a8a491242 0x10240018301107e 0xde409783ef1112 0x84e10980d7083e) (w 0x2c727824f0311 0x97e10980d706f2 0xa1412786910b5d 0x6b44f78003107e)) (q (w 0x215406b8409116a 0xd4206bc3790426 0x215206bc0d704be 0xc41f8285041a) (w 0x299445a83790086 0x83642a812f01ae 0x3bc42a82cf06f1 0x54464442138f7e)))) (q (q (w 0x22fc1898e0b04c2 0x3843df821305aa 0x53c06b812f01b2 0xad404b40d9841a) (w 0x312c1b3409781b2 0xd4404b84f50f7e 0xa4c4dd88be812f 0xde406b8a230916)) (w 0x25e04b83031182 0x25b444484bf0f7d 0x71404b887900e6 0x1af)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,6862891436129814577174),(1,183),(4,10551947481162623344662),(6,98967590600843),(7,98967590600851),(8,287),(13,9150639022733470064800),(15,9150517408498885935224),(16,8597119583838905966732),(17,47832447057946),(19,581898015011997952937150177394),(20,86446682307337513307734038),(21,132506923581613),(22,70730204160208885702017159),(23,842266599142613106),(24,9596829718),(25,432),(26,72846525437937515333279914),(27,8486322025807343861928),(29,524949448326667491403189420177),(30,136349106503713),(31,1085496165607530656),(33,1425454),(36,12618550327599749095446),(37,311),(38,4612203982968177778714),(40,6494024117452704669832),(41,586846450401634976841080094856),(43,1288072925815160849),(45,139104395944096),(46,100066095161398),(47,8634058125027579355278),(48,1058466323049701515),(49,43433863675930),(50,113812742193227),(51,119309226369078),(52,544755278406032920444406988938),(55,1058442681200550027),(57,428),(60,136354878374003),(63,2312449737668424247285254487015446),(65,9298240006262598221958),(67,792729753027223687),(68,43432856961041),(74,34759975013195857113907229),(75,1080984320984899696),(76,132505044123808),(77,103372308144005482266943510),(78,114852565094406978030247963),(79,247723820377620494),(80,4612231017210795745367),(81,12322934004626561294353),(82,8634062631926278717554),(83,563013732679770189),(85,132505111232672),(86,435806883542358030672054009992),(87,104584702257691367991533587),(88,1085496714558021798),(89,927808049665204302),(90,4243016879570935824406),(92,1499250),(93,1080984319105851504),(94,1491030),(98,67),(99,1099002567986659442),(100,1135041810500321395),(101,4401797928711388312316342732701834),(102,842271545871089778),(103,101166881144856),(104,15705333875),(105,15235440754),(106,9003069574291767058546),(107,8855423546513182031919),(109,16174547089),(110,15235178610),(111,1058470171944542347),(114,8486434621845811880075),(115,1693419987324829752),(116,8633913992243559088167),(117,343),(118,1116971878398156815),(121,1117024664621220017),(125,11437373171306787553299),(127,10552573540341209940000),(129,1892466),(130,981870484633419790),(131,114852565094406983399596124),(132,517963990832963606),(133,563016481593237611),(134,120410819158130),(135,96768433111086),(136,120410684416114),(138,14161436786),(144,1657386792527724592),(146,208915598770268),(148,12214255649),(151,1080984317495238768),(157,8117553791813754781834),(159,1657386792527921200),(160,14228791503),(162,208915598835820),(163,936857583808274447),(164,47832447057934),(165,12618117929805699014681),(169,2147663886),(170,1745010702),(175,981870486713802769),(176,1414189110826254383),(177,4464621029226359218201),(178,11585348008035242885159),(179,157232310468630),(180,157232310468622),(181,157232310435854),(182,157231907782670),(187,12215099446),(188,704545),(189,139103052914721),(196,15436898419),(197,94018043199622),(198,98416089710726),(199,124804368777350),(200,14905419600110310195234),(201,30790016974870),(202,1053957225595887754),(204,544983387359035417),(205,48384350666807),(206,2535581007247792619711620637384738),(209,413),(210,420),(213,1139539362612633714),(214,416),(215,424),(216,10847144907794660253702),(217,37783396492984790827851801),(218,2147696662),(220,990912329109028979),(221,986399381619105906),(222,1040445325121503367),(223,574474002033364376239985836209),(224,827016490278295039179135508494),(225,129207314784371),(226,131953945608225),(228,7302553858654636807934968194465862),(232,9335151511563212128465),(234,1121516718302773363),(236,76171219020328988810092713),(237,6899902032168378056819),(241,6899902034917157068915),(244,16443482227),(245,517972787932479526),(249,986407079609893021),(250,777520043248326983419626479671),(251,2039922),(252,16711803037),(254,9297807598024261525520),(258,1058470171944280203),(260,9187523505329290879091),(261,8634112168221497196715),(263,120410416455795),(266,539798076422185381665561829398),(267,463901001410535438),(268,9335137998015014060238),(270,927841588460568591),(272,43433863675926),(273,3959767066),(274,132505044336782),(276,67133519155187911042231414372339908647),(280,63225878470682),(282,7600896313664087523350),(284,50031738748950),(286,594277110627219172277757411350),(287,48384350666774),(289,792729753094307879),(296,986399381619040371),(297,463901001343385614),(298,50583642456090),(299,65894058065304357844549654),(300,72544035498868367010684970),(301,72846488553457116522037415),(306,1085466478256726191),(309,517964540790104090),(310,70730241049186286936604787),(314,1121528812259319953),(316,6937153602761000305435512970862614),(318,1053963273781780594),(319,409860005374984217),(320,463919145969901590),(321,50029926785038),(324,58830449360938),(325,76171182131347190535807111),(326,12214263831),(327,72543149739887109530312736),(328,69521277926230652866912298),(331,1103502869682978931),(332,8338914725095779025010),(333,950359589014364275),(334,986399379404505203),(335,544999332492271641),(337,50031738748942),(339,23),(340,623996741243946144036853047321),(341,8043708259927398662176),(343,11437526309087280939033),(344,8486340029205837439018),(345,747788327763868571996120236046),(347,58827831894042),(348,203424281813093),(349,71031291772857637833588850),(351,34760011924706101771321366),(352,2066283061724913549334),(355,11419263973348417458889450578661860031988794277894),(356,62871780058454819286024214),(358,940945656935814674875922874425),(360,517973337956999210),(361,14351864157160289263626),(363,70730646877534465519370282),(364,14020088509201847705651),(365,623996742093032377854448730280),(366,70730646787462470421659686),(367,1288072925882269703),(368,12214075418),(369,34759052549880936172634145),(376,120408738340896),(386,118761148645533),(387,72846414644858892733243558),(388,12214075406),(392,14496800913),(396,12214984736),(397,100061665517622),(401,47834259308566),(403,1058448728514576526),(404,104576695600647841765367834),(405,8671005642625155195053),(406,109413621497911),(407,96768432914478),(408,103372308143959300899389462),(409,4612203994514123972650),(410,1062978719843835950),(413,981886983817396246),(414,86446829827249105673650198),(415,16980582545),(418,623992508823116490248271814672),(419,11476099098),(420,12027664488512367419398),(421,12027736546106405347334),(423,122414291183444772698456086),(424,16107044918),(425,1085489018043629725),(426,13872496541113814548536),(431,1612415116274950179),(432,1053970420540760265),(436,1058466323519627468),(440,1049465169229701254),(443,1080966175620202518),(444,1080984316958097520),(452,1058459725174530187),(461,8634062628076712738963),(467,117111881179281),(469,10470162465),(471,995409880751382726),(472,71032730812578761746538665),(473,104581381537576552160452686),(477,102816149790888),(483,1504246261309030414),(485,1134986279256711183),(488,126454307012641),(495,981897980947316763),(511,14228791441),(537,139102919475354),(544,1135043461982658740),(550,932356183070220359),(553,1540279456911474710),(554,1540279456911376406),(555,1540278906820018198),(562,10552519497145680920590),(569,1558296054712647754),(571,1558296054712582170),(572,1558295504352788506),(583,100953940049995798590119950),(594,10552357353810033074230),(595,9298240006267967611082),(596,113259563843727),(606,819740900195745819),(608,113643639274792352479641625),(613,9298276008123595751580),(621,194620672491619),(622,194621209395299),(625,15705358563),(630,139102919458976),(634,131951865233441),(651,203417369329699),(653,136905372688544),(654,14765645969),(657,891425031574052344718489354278),(667,136351656386614),(670,136905372278944),(676,8597218666330316988586),(686,14497161361),(690,1950089428668301334),(699,563013732679901276),(705,1080977167783157775),(736,102816082624673),(740,139104395919520),(760,8855473096552094556231),(764,1288115264998989852),(767,16174686254),(775,86),(781,113260167282721),(785,136900943093920),(788,1135039063265132714),(797,14351864145614343323654),(798,1035941727305842822),(799,14499438098204019736582),(802,14942159955973048975366),(803,15089733908562725388294),(807,120409073909917),(808,3547451),(810,14315123789751604543522),(815,544997684231733304),(817,136899936362641),(825,3547423),(827,3187015),(828,1058448728716075162),(838,14905446625006609326090),(846,3547439),(848,136353402126496),(854,3547447),(864,1049465171041722536),(868,1080944184179867760),(869,9150666037733627265168),(884,1053922586415644778),(890,932341891634372743),(892,14020088512500852285469),(893,119859250954267),(895,3514715),(898,1558296054712582203),(899,1288077325875019802),(905,1288072926284922897),(906,3449191),(907,14765719709),(915,1053928084376207393),(916,1288055334098911249),(917,3481963),(923,136900540366993),(924,12765664862997775466522),(926,8634058125577939419334),(927,131953946067056),(930,12765664863547799822362),(935,14942159963120948363279),(938,10552654602935479500891),(939,126457729998987),(943,981886985562406939),(944,128104447197230),(951,8486322008206566809616),(953,1058472370229600461),(957,11585348008035242688527),(963,1116978477884399644),(980,98967590600728),(997,15089733922307694616582),(1012,819754099772031030),(1017,927840490828922958),(1019,1612345298024603689),(1021,981883686357368922),(1023,98968060395688),(1025,9298244509318241714380),(1027,136351924822074),(1033,1135006073687965820),(1036,14832697501),(1037,8634112156672665083962),(1041,810745250981314593),(1042,9298240006267967332527),(1043,8634112154473641828406),(1045,172634801659954),(1046,8633913992795529773222),(1050,16107659447),(1061,995409880751014030),(1072,1134992876326101017),(1088,1932087675817869326),(1089,7505115550092362133623752429551632),(1090,9298212941231439978587),(1128,1612416773058781282),(1129,1360149213027319825),(1133,783720353071489158),(1137,1085481319381712967),(1138,1035947773545725979),(1141,3481959),(1144,1053958323832209555),(1145,12765664862997775466555),(1149,842269349062525062),(1150,104580127014836859749089308),(1154,932341891634348167),(1156,11142315338119512449038),(1158,113812742217870),(1161,837748700830187535),(1163,1932092624492707862),(1166,120960977207450),(1167,132505648357536),(1171,132505648308384),(1172,3514703),(1174,3449143),(1179,1134987379708313724),(1182,139102718124192),(1183,16980353224),(1184,936862535436583047),(1186,3481903),(1191,3449175),(1206,3514655),(1207,1080983769819512859),(1208,14315123807345938333762),(1209,563016481593032760),(1210,1288061931168702486),(1214,3416411),(1215,199018853261347),(1220,102816485294234),(1228,12618090910408166268950),(1235,563012083009781840),(1238,1035930179346415643),(1249,3449203),(1250,8634058125027579117706),(1251,932356186829086859),(1253,9298244509318241452204),(1255,8634062630277010899082),(1256,8486484158686758821927),(1257,563012083009732650),(1258,265735469504053262),(1260,1135009373095297180),(1261,136903962919057),(1266,8633918497494601515146),(1269,2170465435547780508135207559380998),(1270,8486322025257252274310),(1272,72845455409661261185933454),(1273,136903157973152),(1275,1630414672786972770),(1281,1085494517682487497),(1283,8633913992245169733770),(1284,10552519497145680920598),(1285,1010267275345448851108805279782),(1288,1121517817142968477),(1289,136904030511321),(1290,13208332681418425950255),(1293,1058466322848465038),(1294,129207784038539),(1295,86446239720610822038487062),(1297,990912328639144083),(1300,927808048926761015),(1301,120410483171473),(1308,11745468558),(1309,262466865186225991416331493382),(1310,788221204657979531),(1315,3416427),(1316,1058466322848104590),(1319,86446239810705904330080278),(1320,282270278373146871828672757766),(1321,788222854663643278),(1324,1085497268072218825),(1325,1116971876250738704),(1328,120411020452000),(1333,1711436585461702748),(1336,129207314825421),(1342,16711885004),(1345,14832853192),(1348,12148146336),(1351,12349341745),(1352,2028404386284037923462673126735878),(1354,16174973137),(1356,16644677792),(1358,14765596832),(1360,896312544523829383),(1362,1085494515534741673),(1363,1058466322915647686),(1365,819734300642893839),(1366,819750799357165583),(1368,1288077324331466777),(1370,14765629585),(1371,96768164479022),(1375,2028466290842674116885172300431366),(1377,113810192081038),(1382,132506990739625),(1383,13356005721448725102666),(1389,9298244509318241820880),(1391,13892722830),(1394,93693780387187691868045327),(1395,120960977551507),(1396,34759975017706602023297038),(1402,1540279456911474743),(1403,14698545309),(1407,269902967976462551764787347462),(1409,76171182131347190535807180),(1415,3514711),(1418,1117013668431298720),(1420,1288061931168702478),(1423,11142090152090762821673),(1424,15906570445),(1426,103367622207080622914215958),(1429,12765709907790410670109),(1439,1035947225267167434),(1443,132505916833952),(1449,103367400792108542871592982),(1453,1288079527045734425),(1457,1058466322848489614),(1459,990912328639324365),(1461,810744151738220686),(1469,1558314196654506013),(1476,132506722099345),(1482,1288077325875019790),(1486,121510599188622),(1487,1288077323928805393),(1488,11437499272096353927190),(1494,986402131404865678),(1504,132506722107537),(1507,222108463186019),(1508,1085496717980950733),(1509,11275575435),(1513,1288072927291588630),(1525,1085497266461343889),(1529,1085496715363344544),(1536,9298244509318241714379),(1558,12349464721),(1560,1121528813198770333),(1567,113259361722383),(1571,9298280541963685331113),(1572,927843788289327131),(1579,98967926202503),(1580,810746351097077906),(1582,810744701695393960),(1583,101716571013289),(1585,833262149740863630),(1589,1035929631335964806),(1598,1058470170803527855),(1603,1135026966354985116),(1605,10738180185),(1607,1085496717980590253),(1612,1121516718302814368),(1620,132505984000209),(1622,1058466322915647630),(1623,1116994968142667834),(1632,132505177284623),(1635,108203104088588605979025455),(1637,1085467577835462710),(1639,837769596718465051),(1641,120407261946010),(1642,1490967),(1645,130305752514731),(1651,1135026965348057115),(1655,579425459663898580501503492230),(1664,98967926202510),(1676,124806650757288),(1683,132505916383377),(1688,132506722099376),(1690,127005338452137),(1692,8080516174183870578843),(1696,11437499272096421175318),(1698,1022418831984132266),(1701,98967590625448),(1709,450583),(1710,8633913996085943459883),(1711,70729023428980979902242951),(1713,12482723863),(1714,126450682748951),(1716,810742502202146832),(1717,1035926881885814886),(1718,1117021357562339383),(1723,1396163716999208998),(1733,792729753027199111),(1739,75264229273503114548084790),(1747,1058466873409659027),(1748,1058466322915647623),(1750,1085496717511090311),(1757,118761148645521),(1765,14698127514),(1768,126458535731405),(1772,136905372696736),(1780,12765709912188457246749),(1784,8043622688235273388188),(1785,1080943082922696719),(1787,1080983767806246939),(1790,119858981978135),(1794,119856431841313),(1796,9298240005716868702286),(1798,1135039612953886896),(1804,94909827478753528008081455),(1807,927843781712404495),(1809,837755302261776400),(1819,1117012566838542363),(1825,86447494243329625943932975),(1845,8043708259918338547727),(1848,1135039612953878697),(1856,8670987639219748421766)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2546579 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x35c0218679139d 0x35e09780970016 0x1b43ce81b714a5 0xa3c0a987130086) (w 0x404039896d10f2 0x115c2f8873f038a 0x102441a883f0202 0x1cc58780d71112)) (q (w 0x1e7205dc0bb012e 0x25b445f80570cc6 0x21e408080730332 0xddc0be883f050a) (w 0xc41f81010f7e 0xde405d8855012e 0x20ac12240579112 0x2ee0d482ae812f))) (q (q (w 0x52c27b81031159 0x116416a82af01ce 0x198c1888889117e 0x1d4c3568b0f0f3a) (w 0x68c019807302ea 0x225c180885504fe 0x20fa06bc7bf00ae 0x35e0be80d70172)) (q (w 0x22fc508808910f1 0x356c25a88c10366 0x1e740ba8003107e 0x35c444840f0f7e) (w 0x1a2044c057112e 0xfac0a0811301c6 0x21e433984d1173e 0x2ba44cc80770dee)))) (q (q (q (w 0x222404484cf08b2 0x225c005879d02ea 0x356c3df80d700ae 0x422044c003107e) (w 0x20fc6ad80d988b2 0x15c44b80d70006 0x5f444480890622 0x2246fb81b48113)) (q (w 0x160c0aa40d780ae 0x22427a80d681c3 0x35e1a880899ab6 0x27aa071cd5b0369) (w 0x31432240e7818a 0x52e0628646825f 0x18ea0a7c0c512e1 0x31431f4151818a))) (q (q (w 0x71606287ca8367 0xb4a106c0c50e9d 0x3145484213818a 0x97e0628a50849f) (w 0x67213fc0c5058d 0x314171419d818a 0x1fe062807e851f 0x332a062c5650065)) (q (w 0xc25242938006 0xad66188dd8852b 0xea15ecd5f1059 0xba412b403b832e) (w 0x2c3ab829c832f 0x2e2f480b9072e 0x2eb212bc3971759 0x18f44e3850f147a))))) (q (q (q (q (w 0x2361cb8005011a 0x2c5214ec3450f39 0x55c38b81f9087a 0x13c1cb84a30906) (w 0x2141d5816f04ae 0x128c1d5404f84ae 0x1b41538152810b 0xb82027c257009e)) (q (w 0x1d5c02741578226 0x4cc1fc83aa84af 0xe5c027805507aa 0x3574111882e858f) (w 0x44c04680230086 0x13c05e82c70272 0x142c06f400b8016 0x15412b83d90016))) (q (q (w 0x3a02005c397009e 0x2c0c7800b1b4e 0x1694081402395ce 0x694459894f15ea) (w 0x21fc140829f0332 0x223c23180f1074e 0x40a027c663118e 0x22cc00188450552)) (q (w 0x118c078887f0502 0x40a02ac88f118e 0x230432f88b30212 0x28ac44e80551712) (w 0x13c19b83ff06da 0x118c422831105aa 0x198c07888c70006 0x5d4430888f0f46)))) (q (q (q (w 0x245a027c16f0f8a 0xa7c0c980730b4a 0x226a02ac2d501ea 0x445e9408d8472) (w 0xbb402382ee8023 0x3d6514887c81bf 0x2a242ce81df05cd 0x54432a4199864a)) (q (w 0x36a41ca802284af 0x66613481988553 0xb1e189830f1ad1 0x99c6168c6b0491) (w 0x220403942cf8006 0x3bc16042d38682 0x882160c28505aa 0x9dc26542e381de))) (q (q (w 0xc147812885e7 0x5442778654851f 0xa140f381ed0b56 0x7b4127431d8306) (w 0x1944177822303ce 0x334c3ca41ed8066 0x1b44ea81130256 0x1e34122824903ca)) (q (w 0x98419281d30602 0x16f40a24245858e 0x93e0d986ce828b 0x552163c7870fc1) (w 0x1b2205ac0b51c3e 0x85c02140898112 0x19dc1a542ef80da 0x3a41624345829e)))))) (q (q (q (q (q (w 0xcc0a986ad00da 0x5c00c81ea81d3 0x72e0e58b1e8697 0x2320fdc1fb0085) (w 0x224a046c46301e2 0x10a078c7f900fe 0x130444e4327864e 0xd3637b875d1332)) (q (w 0x5dc41b84bd0369 0x9e6084827886a3 0xcae001825d0655 0x1a121b3cc7d0085) (w 0x1e321b5c1b1025e 0x4045d043738e26 0x20dc6f487cc86ef 0x9fc39c437982ee))) (q (q (w 0x25b405787c70df6 0x1bfc2078b7b161e 0x60411d427f80e6 0x274194423b8306) (w 0xdf60bb87cc86f7 0xdfe26e814b0e1d 0x26449800910a1 0x5da1c1c19d1129)) (q (w 0xebc39e43859ab6 0xe2e02e87cc870f 0xd6c00c845b0689 0x2f4c191810902da) (w 0x11e41d280330ce6 0x9ac20780730dfe 0x121c0a6813a868b 0x2c1ca84a1127a)))) (q (q (q (w 0x53617582c48277 0x16c14b81d109d9 0x4cc0ca41d18942 0x13442678cd30372) (w 0x6ac27641338946 0x6ae14882d6832b 0x28ea0dcc2430085 0x9ac47980f9074a)) (q (w 0x116432f4015802a 0xf5c036816c81f3 0x115a148c339089e 0xa5e1a082d308e2) (w 0x114c1ff845903e5 0x5642428409021a 0x128c0bc816f0226 0x20044e9881082b3))) (q (q (w 0x30b20c1c183030e 0x24b40cb8d410596 0x36418841f3834a 0x1c4c0f9884d0f1a) (w 0x293c50483df0086 0x25b430781010e0e 0x157449f40d980e6 0x1be410e84cf108a)) (q (w 0x20bc3e68465052a 0x17403388371066 0x1d8c4b680d91086 0x40c00181a300e6) (w 0x71c0c0836a81b3 0x6c411080f485a7 0x5c0e381b30d02 0x10409183770302))))) (q (q (q (q (w 0x6940a981b5125a 0x5e08082850326 0x21643d78caf00a9 0x5e278860f002e) (w 0x6c6267855d1505 0x25b458c8295043a 0x20cc41780730f9a 0xc00b805d00ce)) (q (w 0x44c6e5401781b2 0x6ce0da823501b3 0x40a0d8c17f0361 0x4640314017802e) (w 0x20cc41781770f9a 0x5e2f08016838f 0x350409182d30589 0x1543d782d3850a))) (q (q (w 0xc1419884590032 0x24b40398b0f02fa 0x38dc37d8041034a 0xcc419c890c8033) (w 0x1b43078019143e 0x54c0da896d161e 0x356c00b84f100e6 0x216415787ae8033)) (q (w 0x281c142819f05d7 0x1b40898a4901d2 0x6940a981b5125a 0x6400b860f0016) (w 0x6c407643319ab6 0x10cc14e40ed88b2 0xf5c486840907ee 0x2924076832d15ea)))) (q (q (q (w 0x2c3c03680750226 0xc0398153036a 0x356c00c860f002e 0x5e2f083310086) (w 0x25b4153897506f9 0xc00b882f00e6 0x6d408c837c802f 0x5c0814019905e)) (q (w 0xb2c16a80ce802f 0x2ce059887c819f 0x3b61fb817d0035 0xb546a086ad0699) (w 0xb5608087b708c6 0x1edc16083170df5 0x35b2160c89b05aa 0x4041428d4102c2))) (q (q (w 0xcc32881a5125a 0xc00b812902f2 0x116414f87ae85ab 0x216442d8a610b7e) (w 0x4a40b781d105aa 0x3ca14fc003002e 0xb2c288832506c2 0x4041bb8d41033e)) (q (w 0x40404d40d181a2 0x4a40bc8073161e 0x1164182409b8006 0x21341a281090df6) (w 0x26c06880f390b2 0x24b44e1829f0572 0x4040b784f1034a 0x5c0bc80030252))))))) (q (q (q (q (q (q (w 0xda4530409b8086 0x5c068c16f0386 0x604147409b8136 0x694496828f86ee) (w 0xc00b812902f2 0x6944e182b901e6 0x4a4080816f09e2 0x26c00b81790006)) (q (w 0xb1a04dc5e10086 0x464669891d02f6 0x4a40b782310226 0xb344b940f38006) (w 0x216c39987630aae 0x214c0e884590346 0x216442a80d114c2 0x178400b80f302de))) (q (q (w 0x4ac6168e0481e7 0x4046a082310596 0x3cc0d2892d0136 0xc00b812902f2) (w 0x216c1bd82c682f7 0x42422c893d060a 0x1bfc0bd8859109a 0x5bc0d180730ec6)) (q (w 0x5e400181290202 0x2b0a0bdc0f3002e 0x5d43d7408b8116 0x1bea14fc78d03a3) (w 0x7e40af42b983f2 0xae4118415f8f2a 0x3cc045829f02f6 0xc094816f0136)))) (q (q (q (w 0x136c18e409b802e 0x6944e182371212 0xbb2079c0330d3a 0xa942d5417b845a) (w 0x5ec48480f309b6 0x69c0d081c50e1e 0x1a74328809f06ee 0x56c091892d1386)) (q (w 0x2d40d280330326 0x4a408084f1050a 0x26c00b81790006 0x116402a87ae81e7) (w 0xc09481790362 0x5cc66987ce82f7 0x3cc0b7817b0f1a 0x5e408080b50226))) (q (q (w 0x26c00180170252 0x213459287ae816b 0x4040398b0f016a 0x5c0bc80030252) (w 0x276a05ac0f310b2 0x2d2079c1b11426 0x2f2c3e840b58bc2 0x92c1ed8093078e)) (q (w 0xbb422c81e509a6 0x4c00e8261047e 0xb4c6168325033e 0x46409382cb06ee) (w 0x24a4496865102b6 0x69401982310326 0x5e4080816f00e6 0xc09482850086))))) (q (q (q (q (w 0x134454e8406803b 0x72093c0850127 0x2d404d801709e2 0x5ec0798858803b) (w 0x1bec135409b82de 0x116426783110916 0xb2c04d8215109a 0x740e8878d185a)) (q (w 0x4040b780b50086 0x5c0bc80030252 0x4bc3878228803b 0xbb409181c503ce) (w 0xa14118816101be 0xcc32881a51386 0x4040c981a70302 0x6944968377050a))) (q (q (w 0x26e001812902f2 0x26c0218269012d 0x24b43288377033e 0xa140bc81a50066) (w 0xafa04bc0030252 0x9dc2458e050256 0x247c04c84d108b2 0x5e4080816f07ee)) (q (w 0x25a04dc0030252 0x25e00e801709e2 0x1e343e784051455 0x2d63d7817502e2) (w 0x206442d834304fd 0x249c26785c91092 0xc8c22c835b123e 0x4040b784f10212)))) (q (q (q (w 0x103c42780030252 0x25c00e80b5109a 0x26200bc01702f2 0x760b7829f04ee) (w 0x339c04f88910705 0x4040ad812b12de 0x5c081409782f2 0x21cc0ce887e802f)) (q (w 0x25c0708bd30306 0x5e4039896d0202 0x24b40b282c4816b 0x37e0198651034a) (w 0x1944080877b02a9 0xc09481790066 0x48e22c8dba81c3 0x25c05a8bd310ed))) (q (q (w 0x5e4039896d0202 0x1bec5e9861a812f 0x9140ba87a8816b 0xc0948101061e) (w 0x5860b7831302f2 0xc0bc828f0251 0x227c0ce88b282cb 0x7bc129809f115a)) (q (w 0x27c0ad82b6813f 0x27b204fc0030252 0xb120bdc3d91542 0xc09589d11bfa) (w 0x5c0d2892d0086 0x61c1bf4181850a 0x10c02581648307 0x6a40a68252830f)))))) (q (q (q (q (q (w 0x5e4080815b029b 0x6761a382468327 0x286c19b802706ad 0x9a406f402796c6) (w 0xc09481790202 0xc0948285030e 0x3dc1278348830f 0x97a0d0c10101fa)) (q (w 0x1f416282c30542 0x1a32020c0410352 0x85c0238211025e 0x3dc07e815d04a6) (w 0x59c020816a808f 0x1eba020c6730d5a 0x7e442c880702c6 0x44c0368a491412))) (q (q (w 0x21446b181b502a6 0xc039896d105e 0xab462e41a7802e 0x30b4133832b010e) (w 0x1b4021878d059e 0x358c0a982210e26 0x1cc4b681a71092 0x2c0a0d3c855002e)) (q (w 0xe542a6813b1642 0x4ec0ea80788277 0x5c0c48003072a 0x1bfc00a860e8277) (w 0x20dc3af8073020a 0x14e46ad87e700ba 0x4ec00183bd034e 0x41611c82c0802b)))) (q (q (q (w 0x183c08282b90369 0x41600a813b034e 0x54082875f0369 0x9a00ac0030276) (w 0x5c0018dd10632 0x2340b14027802a 0x25bc4728e370f6e 0x183c046c1b50472)) (q (w 0x7dc01382a70032 0x540d380170006 0x67c415824a802b 0x6944968285058a) (w 0x54c03680330ca2 0x10c08c838b0033 0x9e00181b3036a 0x3fc3e887c700fd))) (q (q (w 0x44c08c860f1b96 0x5c03981b512da 0x602013c02708de 0xc0da875f03e6) (w 0x69c00a82a7004e 0x1fe03f860e81ff 0x8e447283df0ff2 0x3fc082c017036a)) (q (w 0x69c00a82a7004e 0x3d40598354802b 0x3d643c887510fa 0xd9404882691a61) (w 0x127c54183690aba 0x36b46568aa70552 0x2f02048c3f70016 0x1ac202817f0042))))) (q (q (q (q (w 0x323c1028dcb0f1a 0x10c089807704d2 0x356c17181b502a6 0x24441787af1092) (w 0x5c0c48bc90006 0xa9c0134021802a 0x8600a80910042 0x1fac428807f1091)) (q (w 0x54048846f002e 0xa9c0138021054e 0x212a010c0150122 0x13440cc824d05de) (w 0xc0be81f90156 0x358c19d802787ee 0x5c0018851105e 0x1d7c01388e48123))) (q (q (w 0x38c00b80030df6 0x20da013c0150042 0xc04880270636 0x183a013c021002a) (w 0x1cc6b18b0f16a6 0x5c4288849109a 0x10a048c0270042 0x640da81531cd6)) (q (w 0x9c010860f0202 0x125402640ab8122 0x20dc3af87cd108a 0xc04880ab00ba) (w 0x8400b81890432 0x349a026c015004e 0x5f43c6826906a6 0x10450487130086)))) (q (q (q (w 0x1cc0198d5b12da 0x17600b88511092 0x5402e8d5b0209 0x5602680270042) (w 0x20bc41b82a70471 0x560108003002a 0x213414f81230211 0x3812010c17902de)) (q (w 0x5bc09581810116 0x4a40bc81010042 0x8411880150006 0x4a40bc810101a2) (w 0x1e32010c003002a 0xa0405184590362 0x40442888551092 0x1cc494812902f2))) (q (q (w 0x1842013c0170006 0x7a453e89f30d82 0x30b403c82610126 0x594165804301be) (w 0x70c01382851a82 0x4a40bc810102de 0x5401080330d5a 0x2122026c0170006)) (q (w 0x176428884d16a6 0x56c09581c107bd 0xb2c0218231185a 0x13402e8d4102ca) (w 0xcc4948b0f0d5a 0x40400b802100e6 0xc00a812902f2 0x34404d801c8043)))))))) (q (q (q (q (q (q (q (w 0x146c03c401d802a 0x5c001801502de 0x3ac02e404d8042 0x8400e804d030e) (w 0x4a40bc8101002e 0xda200ec003002a 0xbaa010ca611ba2 0x10c3b989f30352)) (q (w 0xcc04583f90d5a 0x5e40b78851053e 0x5c00180150252 0x340418783aa809b) (w 0x4ac0aa806d033a 0x5e4080808b1c0a 0x5bc01080030252 0xa440c9889280bb))) (q (q (w 0xdd422a84530e0a 0x147459f84590916 0x4040b783f91b76 0x246001812902f2) (w 0xb0c0c187f703d9 0x1e643cb876f01f6 0x55403d807d00ea 0x10c0488e050256)) (q (w 0x1bfc356871500ba 0xcc0d2896d161e 0x5e4080853900e6 0x5bc01080030252) (w 0x1efc32f87ba8043 0x9141308175019e 0x5e4080816f02c2 0x1760a180030252)))) (q (q (q (w 0x5400e80210099 0x5641584021802e 0xa0462f81e50446 0x3d422c82ad18ba) (w 0x4040d88c2d04ce 0x2c3c013812902f2 0xc0d1875300e6 0x214267404d802e)) (q (w 0x29c4093409182de 0x24422c84530812 0x5bc19581f7009a 0x7409481790202) (w 0x540108073161e 0x26b2026c0170006 0x11641408bd302b2 0x5bc0d880f301ea))) (q (q (w 0x25b409481790202 0x68c3a98073161e 0x1f5a048c0170006 0x44c08c81931b96) (w 0x4040488c3f02aa 0x1ab4013812902f2 0x24600b80030066 0x54048804d0085)) (q (w 0x2b32026c021003a 0x317c086848119b6 0x317454a8ca903be 0xcac0cc83251512) (w 0x146c00b800304d2 0x55204dc01502de 0x36c61f83ab01b2 0x5bc026809b0086))))) (q (q (q (q (w 0x5409481790202 0x136010801d0006 0x239471b80f90621 0x35c03681550df6) (w 0x21c62f818b059e 0x1bc16582ad18ba 0x5e40808c2d04ce 0x13400180150252)) (q (w 0x740fb80170656 0x102c3cb8abe80df 0xb7c12a870500ee 0xd7c1ac848b02aa) (w 0x1b2c049812b015e 0x5bc54c8e0501ea 0x2c3c4b681790202 0x68c3a980730dfe))) (q (q (w 0xa7c04dc1a50e2a 0x5409481f700de 0x5c026801d0006 0xa04004401d8042) (w 0x40418880f508b2 0x68c3a9807312da 0x5e408080b48013 0x1cc4b6804d0252)) (q (w 0x1be00180150042 0x702004c6630011 0x55447283df052e 0x5bc0378009187e) (w 0x13409481790202 0x840398b0f1252 0x1be00b8003002a 0x76037801d0085)))) (q (q (q (w 0x794095806d13a9 0x74c62f8e050492 0xa7c1928a8918ba 0x40400b82690656) (w 0x134001812902f2 0x540b7801d01b6 0xa5c0c9884c80df 0x2c3c35688e507be)) (q (w 0x30fc039803302aa 0x7406d806f0086 0x5c0b78021009a 0x5409481790202) (w 0x44c03440158006 0xfac00ec443036a 0x504005808b1ab6 0x5f425184d1099e))) (q (q (w 0x356c140860e8043 0x133c22c80211092 0x5c428817d0946 0x27da010c003105e) (w 0xce40c883d90ab6 0x97c40d82dd0fee 0x30b43c68071025e 0x67c16182cb0542)) (q (w 0x30c08b806d140e 0x356c07481b502a6 0x1c5401986ad0016 0x213c0d68a47034a) (w 0x20bc00b88510fd6 0x13600a88530006 0x99c1678a390579 0x54c3c6806d00d3)))))) (q (q (q (q (q (w 0x1344248d5b0e26 0x20bc42a80210f9e 0x5400b807312da 0xc17840218006) (w 0x1be0bf808a809b 0x183c3ef819f055d 0x1b43d281f7140e 0x3a40a98975050a)) (q (w 0x1ab4039896d1ab6 0x1c600580150066 0x1c43e68cd512e9 0x84001807312da) (w 0x1f1c03f4071809a 0x25d400c80291892 0x25b42378d5b036a 0x134010801700e6))) (q (q (w 0x1a410e401980e2 0x643e68b1900da 0x25b4010804d00e2 0xc00a801700e6) (w 0xeac02e803c8033 0x29846e8845914fa 0x9f2010c16f00de 0x1ab4616826703ea)) (q (w 0x2d9c04940298ca2 0x116457a84090052 0x2c3c01984cf09a2 0x99c265402980e6) (w 0x128c25083ab01e6 0x4a401080270052 0xc00c816f02f2 0x11b200cc015002e)))) (q (q (q (w 0x2a7428e8a99003a 0x128c0fc83051ab6 0x2c001817702fa 0x40368ac2803b) (w 0x46415b402182a6 0x358c6ad883d0f9a 0x7400180150042 0x3574469878a8043)) (q (w 0x5fc0008d5b107e 0xcc34e801d0042 0x640218003002a 0xa740ba87bc8043) (w 0xa7c0b28195013e 0x5c00a80330d5a 0x4a40bc810102de 0x2ec3d740298006))) (q (q (w 0x1b470c89ad029a 0xfe44868a2b0522 0x66c57a83390052 0x3744080845914fa) (w 0x5bc0bc812914c2 0x1cc587896d0042 0x5401986510d5a 0x6402180170006)) (q (w 0x10c6ad81b28043 0xc0e380210032 0xa601080190086 0xa401381650121) (w 0x1ab400c80430042 0x32c54140198066 0xfe46dd851d093e 0x54c000806d02fe))))) (q (q (q (q (w 0x2b6a000c01d0016 0x16c26886a106da 0x761fb8a610a36 0x34c44f882410a91) (w 0x5c0018269060e 0x2c62010c3f7002a 0x358c6ad87cd155a 0x5fc1fb8af70002)) (q (w 0x1cc4b68043003a 0xc00a80190042 0x2bdc00e817f0756 0x600c801507ee) (w 0x2a745a381330149 0x400c817d0946 0x9a42654021802a 0x356c6678168804f))) (q (q (w 0x9c0218235187e 0x6428d805b05e6 0xc000807312da 0x1c4c71140278042) (w 0x1cc4b681b51892 0x20bc14a88328053 0x9c0bf80291ab6 0xc000807312da)) (q (w 0x16c17940018042 0x40b783ab0a36 0x2162000c0190042 0x214442a87af02c6) (w 0x5f41fc801a8033 0x17c00289ec8037 0xb0a010c003138a 0x10c03a876f14b6)))) (q (q (q (w 0x4ac0aa806d0042 0x64046801b1c0a 0xcc0cd86ad0672 0xc146ad84590c1e) (w 0xc0bb817d03f2 0x6e00a80170002 0x8637d800305c1 0x1eda013c01b0002)) (q (w 0xdd423b88fd02e2 0x122c0cd833907a6 0xfe46dd851d08b2 0x1bec0aa806d02de) (w 0x5e409481010002 0xeac00180730dfe 0x6200dc01b004e 0x183c66a8459011a))) (q (q (w 0x5f400086630622 0x9e00b800302ee 0xf7a014c0030709 0xa40b3819706e6) (w 0x25b400d8001004e 0x2394070402780e6 0x10c140801904ce 0xc4400480f508b2)) (q (w 0x5f400d80010cc6 0x40400b81a30ea6 0xc0bb802702f2 0x4ac11881f68013) (w 0x2414f8e050136 0x40018177004e 0x38a004c01b002e 0x400480198df6))))))) (q (q (q (q (q (q (w 0x9c1538350804f 0x90a013c0010006 0xb2c4ec82c30436 0x387a014cc2d04ce) (w 0x1ab40148043012e 0x4040aa806d0066 0xc09486fb02f2 0x1440564029802a)) (q (w 0xab417381dd18c6 0x10c6168267062a 0x6c014833f016a 0x1b4039896d02de) (w 0x1bec0bc810102aa 0x9c09480010012 0x2401383ab0006 0x76415682e68013))) (q (q (w 0x9dc6938325096a 0x5f415a8003080a 0x5f415a80ec8037 0x54c0cb8912804f) (w 0xa5c1ef40298556 0xf60bc815b11ca 0x10c134819d053d 0x554036804d987e)) (q (w 0x2c3c0148e05007a 0x356c00d802700e6 0xc00a801702ee 0x2200dc0090002) (w 0xf3c59f402981b6 0x247c26883871096 0x6c00c403d87ee 0x87415140198002)))) (q (q (q (w 0xa400c882f106e 0x4004803d0006 0x13200cc017002a 0x4040aa806d01b6) (w 0xf400c81790252 0x240018015002e 0x26000801b0df6 0x5bc000801b0041)) (q (w 0x43424240018012 0x274415787b68013 0x118c02a40159136 0x2ec28a87be802f) (w 0x6e13380428033 0x10a010cc9914c1 0x23c02140298406 0x13611588da807b))) (q (q (w 0x10a028c2010085 0x6dc021405584c2 0x176131804280b7 0x23c202fc25d0085) (w 0x78c02140698456 0x1c662c804280df 0x10a03fcc570085 0xeec021408d9a02)) (q (w 0x2466c58042811f 0x10a049cd450085 0x81402140979a72 0x27e11589e48137) (w 0x82a051c5490085 0x2dac02140a58456 0x2be33c80428157 0x10a05acbf30085))))) (q (q (q (q (w 0x8ac1cd4037806e 0x33e55280428197 0x10a06bc1bd0085 0xec402140d98dea) (w 0x386132804281bf 0x10a043c0870085 0xaec02140e38b82 0x396072804281d3)) (q (w 0x10a075c8250085 0xd402140f3920a 0x7e00f8042806b 0x10a058c0b10085) (w 0xe2402140f991f6 0xfe01f804281f7 0x10a07fc2cf0085 0xcac02141059a6a))) (q (q (w 0x4660bd8042822f 0x10a045c08b0085 0x25cc45c40438c46 0x298401084591ada) (w 0x129c01141239176 0xb12011c3950516 0x33bc4e241278352 0x4be60083d48257)) (q (w 0x9e2099c48b099d 0x209dc073161e 0xc0c075414385d2 0x20a6c1890002) (w 0xf40c741598606 0xe5408c81bb06ce 0x2e4000802901ca 0x41ca83670312)))) (q (q (q (w 0x4660a681f68173 0xcba0a6c3010001 0xa6c4e7408d811a 0x44c482fb00de) (w 0x56e17e800080df 0x20b0c1ff0001 0xa40004163840e 0x33606680008053)) (q (w 0x209cc1390001 0x4d40004137826e 0x59617b8000826b 0x2098c1310001) (w 0xc34000412d825a 0x5d617d800082cf 0x20bdc1fb0001 0xbfc000405180a2))) (q (q (w 0x60e17a80008303 0x20c3c30b0001 0x1a4000418b85f2 0x646511800080d3) (w 0x2017c02f0001 0x23c000406180c2 0x25e04b8000811f 0x20c9c2510001)) (q (w 0x37c4000409f813e 0x2be0578000832b 0x205ac0b50001 0x32c0004197866a) (w 0x6660ed80008197 0x20cdc3670001 0x193c00040df81be 0x35606a8000833b)))))) (q (q (q (q (q (w 0x2071c0e30001 0x39400040e981d2 0x3ae075800081cb 0x20cfc9890001) (w 0x3e4000401f803e 0xfe01f800081f3 0x11a000c3270001 0x50c02040478286)) (q (w 0x30441385ae8083 0x23205fc0f7017e 0x44414c40c1833e 0x21a066c0f9019a) (w 0x1b40dc405d80ba 0x19cc0808b95058a 0x2a405a40878d5a 0x40cc84a91782))) (q (q (w 0x17fc623808e8153 0xf401680f2811f 0x20ec1998844805b 0x3de0a682c681e7) (w 0x5d40c6803d0119 0x3aa046c02f033e 0x1c740e4411181ba 0xb5a0a1c2130342)) (q (w 0x3c443841a19c12 0x69e0b780b481e3 0x4be09788d107ad 0x246055807f0121) (w 0x2ae0a08941066d 0x2aa004c49d0011 0x138c0668dd1007a 0x2400580b9011a)))) (q (q (q (w 0x184069809a807b 0x9403f810e8137 0x40cf809b01d2 0x14406640258052) (w 0x26e08a817480ff 0x1e401284e300fe 0x122402c80c08157 0xbc0ba818d0156)) (q (w 0x1e401284e300fe 0x2ae0ad809080b3 0x26c18c805902f6 0x9402c8005139e) (w 0x34c2002c079007a 0xa0c6fe40258146 0xf6039896d02d6 0x224c44e83331129))) (q (q (w 0x26e6ad87cc80b3 0x272c16d81d7156d 0x16602c88968173 0x25b40b5803d0135) (w 0x2e4036803d80e6 0x26e01f85ff02fa 0x1540cc819f001d 0xf202fc32f00be)) (q (w 0x17c036803d829a 0xb418c812a80bf 0x1e0a016c0510052 0x3d4036807701fe) (w 0xd440a981b50236 0x53405e8cd501e2 0x15401681a30ea6 0x1e40bd815b1a96))))) (q (q (q (q (w 0xc64055402d800a 0x26a016c17b005a 0xa40bd802d02b2 0x2874046402d800a) (w 0x61c3ff80dd01be 0x4440008175033e 0x1e40168175000a 0x1de072808c8003)) (q (w 0x1f344228b2b1065 0x23641b8177107a 0x23401980870179 0x5d413d80730dfe) (w 0x1dc0cf802f00e2 0x14000815902ea 0x3832000c079005a 0x37405180df02b2))) (q (q (w 0x1dc00080e1006e 0x1e4016819f02ea 0x3cc41f4001800a 0xccc3cc4005907a) (w 0xf2c3ce802d8f36 0x2114085883e805f 0x201bc843107a 0x1c60d3800182ae)) (q (w 0x24c68c80550649 0x3ac014811702b6 0x40b7815900e2 0x53404583aa80e3) (w 0xeaa03bc00102de 0x1741d54087829a 0x5340ad807f1a96 0xffc01d407f8302)))) (q (q (q (w 0x1fc0ba87ff0756 0x56c004891d093e 0x1fe0b78181029a 0x123c046c06d156d) (w 0xc9435081d307b6 0x1cc02a89290c36 0x60403f8c87032a 0x5bc0ad8159029a)) (q (w 0x1746a5407f89c6 0x202ec17b01f2 0x1e4038807700fe 0x1de00d832e80e3) (w 0x5b4036818b010e 0x5e4039896d0202 0x1c408980010252 0xd401280a88003))) (q (q (w 0xa408c81970bfe 0x642012c1890002 0x3e410480c90876 0xc7c06c87610c22) (w 0x84071832102b6 0x29f40a9806d02b2 0x352a01ac2a71ba2 0x1c60bd815b0086)) (q (w 0x356c0a98713005d 0x140d0807102fe 0x1cc4b68159011e 0x9400081e5006a) (w 0x43c1b88208805f 0xa6c190831f090a 0x67c0ba8021000e 0x4017806f0332))))))))) (q (q (q (q (q (q (q (w 0xccc3ec402f804a 0x37dc08d87e10fae 0x1640028d5b036a 0x1c40ac817d011e) (w 0xbc02f800103ca 0x55c00081f7004a 0x2a0c20183aa804b 0x5bc0ce84d3099e)) (q (w 0x2a0c55a83aa805f 0xbe017846b14fa 0x65201ac16f033a 0x56c0218181029a) (w 0x4012803502de 0x1ce41c088848003 0xc000402584d6 0xd644187928003))) (q (q (w 0x2e5402d80550119 0x5640ad80371a96 0x2f4039896d02f6 0xc2021c0af0002) (w 0x1740488101010e 0x5ec0ac815b006e 0xc605780f9017a 0x1ef43e2810b0f85)) (q (w 0x2bc0a682c702e2 0x56402181290112 0x40c018800700a2 0xc60c181750002) (w 0x3a01bc48b020d 0x4140cf81990302 0x408180310002 0x39c4071803e8063)))) (q (q (q (w 0x10e018800102b2 0x15ac12d40298052 0x67c3ff80e10162 0x401880cf015e) (w 0x55c014c0430052 0x10e0c580288063 0x4dc09c818f0335 0x59c0414051872a)) (q (w 0x3a02ac12d0262 0x87c09e810502b6 0x1434285810f01f6 0x3e31480d700a2) (w 0x1460c0815b1a31 0x35c02a8159001d 0x42c374400f8002 0x4e427a8159126e))) (q (q (w 0x406b8135026e 0x1e8c24a857680ab 0x1e540fe87270f3a 0x53416381730116) (w 0x7c007805502de 0xa4018804302b2 0x41402880ea801f 0x7e021800102b2)) (q (w 0x5543ca806d00ed 0xecc0808173004a 0x1bfc09481790226 0x6c1d5402580e6) (w 0x5341638025012e 0xc400781590086 0xfa007c029003e 0xc40b7800f016a))))) (q (q (q (q (w 0x42f480010206 0xaca000c0010bc2 0x3e0d78945187e 0x29200dc7551135) (w 0x5fc39b401f8302 0x47c08e8afe804b 0xca42398517024a 0x17e411e840f092a)) (q (w 0x4c72183ab19aa 0x14e40f28083029a 0x25b405e83bd02c6 0x68c3b180730dfe) (w 0x8c01281a51386 0x5846a5818902b2 0x11ca009c00100f2 0x17e411e840f092a))) (q (q (w 0x7e472183ab19aa 0x1c026863d06ea 0x25b437f80250026 0x62401180bd00e6) (w 0x1e40ac81e50002 0x3a003c1611a96 0x5846a58007004a 0x1e03c81e50002)) (q (w 0x3e6f980750059 0x4e0008007003d 0xdd4065819304d9 0x22cc2ab85410356) (w 0x96404082531156 0x6bc39580130342 0x7940ac8007000a 0x62431440078002)))) (q (q (q (w 0x3354093401382b2 0x29ac42288b3003f 0x335419e402980ae 0x64424583ab0052) (w 0x68c3b1807312da 0xa600081a5125a 0xf41628233001d 0xeac66a80bd06f2)) (q (w 0x69449680730dfe 0x9ec01280291c86 0x6640ba87ff00d2 0x25b40ac814d0302) (w 0x1c03c801300e6 0x11c0b440078002 0x35940a9400f82a6 0x960f080528027))) (q (q (w 0x1cc4b6823b001d 0x282a007c1af128a 0x3f40e681f10296 0x54c10b8253017e) (w 0x6a427e81a51386 0x95a014c1af11d6 0xa241a5855f008a 0x1e8a016c25305a2)) (q (w 0xc6409887f04ea 0x2b34291855505b1 0x7946a581cb0a5a 0x9ec10681750e42) (w 0x1c1c6bb82c50186 0x17b42bd80bd0202 0x1d8c039896d0352 0x6bc47589450346)))))) (q (q (q (q (q (w 0x7a01ec1a5125a 0x7e00081a5125a 0xd741a481cf1aed 0x6a450a84fd0a46) (w 0x10e19180bc807f 0x20403a803d0061 0x6140008539001e 0x9d43cc4031803e)) (q (w 0xf6040807510ea 0x40188d6b0026 0x1c03c802b02b2 0x136401440318312) (w 0x6bc4a2823b001e 0x1e6c4718042801f 0x1b4401f84d90b4e 0xa1c106814b0e42))) (q (q (w 0x15ec146801f030a 0x24b40d788eb0bda 0x20403e806d034a 0x7e000807500f6) (w 0xa843fb80e70059 0x6d416182c50186 0x331c0f5835d0286 0x21fc43987f109b2)) (q (w 0x20403d801f10ee 0x15ec0d4800f00fa 0x24b40d788eb0bda 0x4c007c001034a) (w 0x9bc113859a8027 0x21d43cc8d6b07f6 0x4c0408075007a 0x5640188001001e)))) (q (q (q (w 0x512007c00700f2 0xb9456686110aaa 0x21142bd87e91b2e 0x68c3b180670302) (w 0x1c0ac8079001e 0x5bc5478216801f 0x9cc6b440138596 0x1d40c0832504ee)) (q (w 0x6a416182cb0026 0x5e4094810102de 0x4e00081a5125a 0x1eec45882cb0981) (w 0x35ac139853d064a 0x4c0ac81811166 0x5bc00381a30ea6 0x1e0ad800f02f2))) (q (q (w 0x1cc4b687070179 0x4e0038113001f 0x5341fd802517d5 0xa4c419878b1712) (w 0x5a403680130fd2 0x1c08980630e52 0x25b40ad81890056 0x18a200fc00100e6)) (q (w 0x1fca012c1890316 0x92014c7370302 0x7e0ac8007003e 0x4841ba844d0a01) (w 0x155c5678233045e 0x68c399883f000a 0x6b452381a50e2a 0x1b441e883b104e))))) (q (q (q (q (w 0xfec0974005908a 0x20cc0368159000a 0x1ca403181690f16 0x1c5400988271076) (w 0x44c01981a50ce6 0x160008007003e 0x12009c28d02a5 0x884000401f8bc2)) (q (w 0x2f400b87b2804b 0x4040801f10fa 0x56c014401f8026 0x231c00b87c48053) (w 0x2f1a00bc0bd0bc2 0x1e143ca80a1069e 0x292405e8adf0f42 0x3c4b6811302ba))) (q (q (w 0x1b400b84f100e6 0x56400f801300ea 0x142f085390002 0xf6c11782c88057) (w 0x1ccc2ab89a7027e 0x2b7c3cd402d8346 0x9ec57285408063 0x2c5d6809f06ea)) (q (w 0xcc356806d0002 0x53a005c1ad148e 0x147c0538151091a 0x7f43ca8287020e) (w 0x2c56f80350f42 0xb42ab84eb12fe 0x68c3b1807d00f6 0x6b452381a51386)))) (q (q (q (w 0x1d401885e10226 0xac036800f02ba 0x56400f80170026 0x37ca005c001000a) (w 0x4c036800b15be 0x54a005c01f0002 0x200c0bf8505028e 0x5641fb820f003a)) (q (w 0x7c01580bd0202 0x160058001000a 0x1e0c1ba80950f29 0x1b403a822515be) (w 0x2f400280270292 0x7c000800b0056 0x6c45558308800b 0x403986ff06f2))) (q (q (w 0x19c05e8159108a 0x1eca002c003000a 0x1f143e1809d17a6 0x5640a682c702e2) (w 0x1cc0d1896d0ec6 0x140bc81290202 0x3d2005c5e10002 0x68c0aa87530102)) (q (w 0x4a40808135005e 0x1c089800102f2 0x2ca007c0050016 0x55461f80810052) (w 0x4040b7800f0276 0x400281790252 0x3e00580070226 0x40409a80110c35))))))) (q (q (q (q (q (w 0x44c00081790252 0x116466084d28023 0x3c008813b02aa 0x40400580070226) (w 0x5e40b780010252 0x1f0a005c003000a 0x5c428e804f006e 0x13d416383ab0ec6)) (q (w 0x83c0a681a30246 0x2c0b785e101a2 0x14001812902b2 0x1f0c00c8cc6801f) (w 0x48c16381710f76 0x69435687150042 0x1c01181350066 0x564094800f0312))) (q (q (w 0x5e40b780010006 0x192007c00b000a 0x1bfc0aa847900da 0x6043fd401180e6) (w 0xce4008401382b6 0x1edc207811b0646 0xc094810102e2 0x3c2f080f702f2)) (q (w 0x46002800b02b2 0x5bc0af87370025 0x1d1402481328027 0x4a4080816f0026) (w 0x5e2009c1790006 0x560018129002a 0x540848c8b0e89 0x1c08081130026)))) (q (q (q (w 0x1bfc35680030252 0x440398033161e 0x5e40b78001001e 0x6fa007c00b000a) (w 0x3b45018a590a8a 0xd8c04c80030bc2 0xfdc268881906da 0x1a008c16f123e)) (q (w 0x381415f80110226 0x116424580850756 0x247c06d84d10202 0x3c001812907ee) (w 0x140bc816f0016 0x40a003c1f7000b 0x104019400b800a 0x4666a8024801f))) (q (q (w 0x21d2009c04b0175 0x1401982210082 0x4200bc0ef0002 0x5c41940118006) (w 0xc00580110f66 0x1400780008023 0x1d456f8798801f 0x3354007815300da)) (q (w 0xc00580110002 0x12145ce81b0801f 0x44c41b806d1556 0x2ac45ad81530812) (w 0x2f466a853708a6 0x253c4b681770f9a 0x3c3d681a500e6 0xc0008011000e))))) (q (q (q (q (w 0x208c03580b6801f 0xcdc01d836f001a 0x6c40038a9907fe 0x5bc0a683ab0302) (w 0x25b40b6400d801e 0x1b416582c30d56 0xe413880ad064a 0x594063818f1a32)) (q (w 0x43400480610226 0x3354220800d01aa 0x6040d88159000e 0x5341e881a90756) (w 0x4a4002810302de 0x56c0008003001e 0xc9416580c48013 0x6a40ad819504e2))) (q (q (w 0x41d583d10302 0x3c66a812902de 0x2400281030006 0x56c0064009829a) (w 0x5341d5827d093a 0x16004800f000a 0x1ecc3de8b2b0f49 0x1a84009801507f2)) (q (w 0xeac643801b07a2 0x5640b78a99009e 0x6b44be81a5125a 0x4a40bc807312da) (w 0x14005814d0006 0x3c00080070012 0x0 0x0)))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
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
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1856 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1862 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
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
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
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
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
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
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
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
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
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
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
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
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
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
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h15 h31 h55 h59 h61 h76 h79 h94 h95 h96 h97 h107 h112 h114 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2546579 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z4007,(R u1 Z12 1),(R u1 Z12 1)⟩,Z1063,(R u112 Z2054 112),(R Z3094 u59 59)⟩,⟨⟨(R u15 Z320 15),(R Z4114 u107 107),(R u15 Z320 15),(R u15 Z320 15)⟩,Z1242,(R (R Z2323 u111 111) u125 125),Z3500⟩,⟨(R u15 Z531 15),(R u96 (R u94 Z1529 94) 96),(R (R Z2620 u55 55) u59 59),Z3741⟩,⟨(R u18 (R u1 Z833 1) 18),Z1866,Z2877,(R Z3895 u76 76)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4026,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z1114 82),Z2100,(R (R Z3201 u30 30) u61 61)⟩,⟨⟨Z377,Z4143,Z377,Z377⟩,(R u18 Z1290 18),(R u112 Z2358 112),Z3560⟩,⟨Z628,(R u96 (R u94 Z1646 94) 96),Z2665,Z3799⟩,⟨Z922,(R Z1903 u97 97),Z2912,Z3916⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4047,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1167,(R u98 Z2157 98),Z3323⟩,⟨⟨(R u1 Z421 1),Z4164,(R u1 Z421 1),(R u1 Z421 1)⟩,(R (R Z1364 u31 31) u59 59),(R u63 (R u15 Z2401 15) 63),Z3632⟩,⟨(R Z668 u79 79),Z1763,(R (R Z2724 u55 55) u61 61),Z3835⟩,⟨Z966,Z1971,Z2971,(R Z3937 u76 76)⟩⟩,⟨⟨⟨Z249,Z4083,Z249,Z249⟩,(R u96 Z1213 96),Z2232,Z3399⟩,⟨Z491,(R u96 Z1427 96),Z2525,Z3688⟩,⟨(R u15 Z742 15),(R u98 Z1826 98),Z2767,Z3868⟩,⟨(R u82 Z1012 82),Z2017,(R u127 (R u123 Z3049 123) 127),Z3960⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4011,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1070,Z2064,(R u123 Z3105 123)⟩,⟨⟨Z333,(R Z4120 u107 107),Z333,Z333⟩,Z1254,(R (R Z2328 u111 111) u125 125),Z3517⟩,⟨Z571,(R u94 Z1534 94),Z2630,Z3765⟩,⟨(R u82 (R u65 Z859 65) 82),Z1874,(R Z2882 u55 55),Z3900⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4031,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1121 82),Z2117,(R u94 Z3222 94)⟩,⟨⟨Z388,Z4151,Z388,Z388⟩,(R u94 (R u82 Z1319 82) 94),Z2363,Z3577⟩,⟨(R u15 Z633 15),(R u34 (R u1 Z1666 1) 34),Z2680,Z3805⟩,⟨Z935,(R u34 Z1912 34),(R (R Z2933 u59 59) u61 61),(R Z3921 u76 76)⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4053,(R u1 Z212 1),(R u1 Z212 1)⟩,(R (R Z1180 u95 95) u119 119),Z2172,Z3328⟩,⟨Z429,(R Z1388 u95 95),(R u112 Z2476 112),Z3639⟩,⟨(R Z694 u30 30),Z1768,Z2736,Z3841⟩,⟨(R u18 Z974 18),(R Z1984 u55 55),Z2990,Z3942⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4097,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u96 Z1217 96),(R u112 Z2261 112),Z3456⟩,⟨Z512,Z1447,(R u34 (R u18 Z2551 18) 34),Z3704⟩,⟨(R (R u15 Z748 15) u31 31),(R u98 Z1836 98),Z2782,Z3876⟩,⟨Z1027,Z2030,(R u127 (R u123 Z3062 123) 127),Z3984⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4015,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u18 Z1077 18),Z2077,(R Z3123 u128 128)⟩,⟨⟨(R Z347 u79 79),Z4125,(R Z347 u79 79),(R Z347 u79 79)⟩,Z1268,Z2337,Z3531⟩,⟨Z590,(R u96 (R u94 Z1539 94) 96),(R Z2643 u119 119),Z3784⟩,⟨(R u18 (R Z900 u2 2) 18),Z1881,Z2898,Z3906⟩⟩,⟨⟨⟨Z141,Z4036,Z141,Z141⟩,Z1135,(R u34 Z2126 34),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨Z402,Z4156,Z402,Z402⟩,(R u94 (R u82 Z1331 82) 94),(R u112 Z2369 112),Z3589⟩,⟨Z652,(R u98 Z1735 98),(R Z2695 u114 114),Z3823⟩,⟨Z940,(R u98 Z1937 98),(R u123 Z2940 123),(R Z3926 u76 76)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4059,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1186,(R Z2191 u59 59),Z3339⟩,⟨(R u65 Z447 65),Z1402,(R (R u112 (R Z2485 u111 111) 112) u128 128),Z3651⟩,⟨(R u94 Z709 94),Z1791,(R (R Z2750 u119 119) u125 125),Z3854⟩,⟨(R u82 Z997 82),(R (R Z2005 u111 111) u119 119),Z3003,Z3949⟩⟩,⟨⟨⟨(R u15 Z305 15),Z4104,(R u15 Z305 15),(R u15 Z305 15)⟩,(R u96 Z1225 96),Z2294,Z3465⟩,⟨(R u15 Z519 15),(R (R (R Z1471 u30 30) u31 31) u61 61),Z2594,Z3719⟩,⟨(R u15 Z778 15),(R u98 Z1841 98),Z2793,Z3880⟩,⟨Z1039,(R u112 Z2042 112),Z3083,Z3993⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4020,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1103 82),Z2088,Z3194⟩,⟨⟨Z353,Z4130,Z353,Z353⟩,Z1283,Z2349,Z3540⟩,⟨(R u15 Z621 15),(R u94 Z1545 94),Z2654,Z3791⟩,⟨(R u82 Z907 82),Z1894,(R (R Z2907 u119 119) u128 128),Z3912⟩⟩,⟨⟨⟨Z173,Z4042,Z173,Z173⟩,(R (R Z1154 u31 31) u55 55),(R u98 Z2148 98),(R (R Z3290 u32 32) u48 48)⟩,⟨⟨Z406,Z4160,Z406,Z406⟩,Z1344,(R u63 Z2394 63),Z3595⟩,⟨Z664,Z1746,Z2700,Z3829⟩,⟨Z960,(R u98 Z1948 98),(R u123 Z2954 123),(R Z3932 u76 76)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4063,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1198,Z2223,Z3363⟩,⟨Z455,Z1414,Z2499,Z3682⟩,⟨(R u15 Z725 15),Z1799,Z2756,Z3861⟩,⟨(R u82 Z1007 82),(R (R Z2010 u111 111) u119 119),(R Z3015 u114 114),Z3956⟩⟩,⟨⟨⟨Z310,Z4110,Z310,Z310⟩,Z1231,(R Z2302 u61 61),Z3491⟩,⟨(R u15 Z525 15),(R u94 Z1481 94),Z2610,Z3733⟩,⟨(R u96 Z817 96),Z1855,(R Z2805 u114 114),Z3884⟩,⟨Z1048,(R u112 Z2046 112),Z3088,Z3997⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4008,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1064,(R u112 Z2055 112),(R Z3095 u59 59)⟩,⟨⟨Z329,(R Z4116 u107 107),Z329,Z329⟩,Z1247,(R Z2324 u111 111),Z3503⟩,⟨(R (R (R Z560 u76 76) u79 79) u107 107),(R u96 (R u94 Z1530 94) 96),Z2624,Z3745⟩,⟨(R u18 (R u1 Z836 1) 18),Z1867,Z2879,Z3896⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4028,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1115 82),Z2109,(R (R Z3202 u30 30) u61 61)⟩,⟨⟨Z378,Z4145,Z378,Z378⟩,(R u18 Z1297 18),(R u112 Z2359 112),Z3572⟩,⟨(R u15 Z630 15),(R u96 Z1649 96),Z2673,Z3800⟩,⟨Z924,Z1905,Z2921,Z3917⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4048,(R u1 Z206 1),(R u1 Z206 1)⟩,(R Z1176 u95 95),(R u98 Z2158 98),Z3324⟩,⟨⟨(R u1 Z423 1),Z4165,(R u1 Z423 1),(R u1 Z423 1)⟩,(R (R Z1366 u31 31) u59 59),(R u63 (R u15 Z2402 15) 63),Z3633⟩,⟨Z671,Z1764,(R (R Z2726 u55 55) u61 61),Z3837⟩,⟨Z967,(R Z1979 u55 55),Z2972,(R Z3938 u76 76)⟩⟩,⟨⟨⟨Z261,Z4091,Z261,Z261⟩,Z1214,Z2233,Z3405⟩,⟨Z492,(R u96 Z1433 96),(R (R Z2537 u97 97) u114 114),Z3697⟩,⟨(R (R u15 Z745 15) u31 31),(R u98 Z1827 98),Z2768,Z3873⟩,⟨Z1021,Z2018,(R u127 (R u123 Z3051 123) 127),Z3981⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4012,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1071,Z2065,(R u123 Z3106 123)⟩,⟨⟨Z336,(R Z4121 u107 107),Z336,Z336⟩,Z1256,Z2329,Z3521⟩,⟨Z573,(R u94 Z1535 94),(R u123 Z2634 123),Z3771⟩,⟨(R u82 (R u65 Z862 65) 82),Z1875,(R Z2883 u55 55),Z3901⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4032,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1129,(R u34 Z2119 34),(R u94 Z3223 94)⟩,⟨⟨Z392,Z4153,Z392,Z392⟩,(R u82 Z1322 82),Z2364,Z3578⟩,⟨(R u15 Z634 15),(R u34 (R u1 Z1668 1) 34),Z2690,Z3806⟩,⟨Z936,(R u34 Z1922 34),(R (R Z2934 u59 59) u61 61),(R Z3922 u76 76)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4054 u107 107),(R u1 Z213 1),(R u1 Z213 1)⟩,(R (R Z1181 u95 95) u119 119),Z2174,Z3333⟩,⟨(R u65 Z437 65),Z1394,(R u112 Z2479 112),Z3641⟩,⟨(R Z695 u30 30),Z1769,Z2745,Z3847⟩,⟨(R u18 Z981 18),Z1985,Z2991,Z3943⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4099,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u96 Z1222 96),(R u112 Z2266 112),Z3462⟩,⟨(R u15 Z513 15),Z1464,(R u34 (R u18 Z2557 18) 34),Z3706⟩,⟨(R (R u15 Z749 15) u31 31),(R u98 Z1837 98),Z2783,Z3877⟩,⟨Z1032,(R u112 Z2039 112),(R u123 (R Z3068 u107 107) 123),Z3985⟩⟩⟩,⟨⟨⟨⟨Z88,Z4016,Z88,Z88⟩,(R u18 Z1082 18),Z2080,Z3177⟩,⟨⟨(R Z348 u79 79),Z4127,(R Z348 u79 79),(R Z348 u79 79)⟩,Z1273,Z2338,Z3536⟩,⟨Z618,(R u96 (R u94 Z1540 94) 96),Z2647,Z3786⟩,⟨(R u82 Z901 82),Z1886,Z2901,(R Z3907 u107 107)⟩⟩,⟨⟨⟨Z146,Z4038,Z146,Z146⟩,Z1141,(R u34 Z2131 34),(R u63 Z3265 63)⟩,⟨⟨Z403,Z4157,Z403,Z403⟩,(R u94 (R u82 Z1332 82) 94),(R u112 Z2370 112),Z3591⟩,⟨Z653,(R u98 Z1736 98),(R Z2696 u114 114),Z3826⟩,⟨Z948,(R u98 Z1942 98),(R u123 Z2941 123),(R Z3928 u76 76)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4060,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1188,(R Z2193 u59 59),Z3341⟩,⟨(R u65 Z449 65),Z1403,(R (R u112 (R Z2486 u111 111) 112) u128 128),Z3661⟩,⟨Z715,(R (R Z1794 u97 97) u107 107),(R (R Z2752 u119 119) u125 125),Z3858⟩,⟨(R u82 Z998 82),(R Z2006 u111 111),Z3007,(R Z3950 u107 107)⟩⟩,⟨⟨⟨Z306,Z4106,Z306,Z306⟩,(R u96 Z1226 96),(R Z2297 u61 61),Z3467⟩,⟨Z521,(R (R Z1473 u31 31) u61 61),Z2597,Z3721⟩,⟨(R u15 Z779 15),Z1850,Z2794,Z3881⟩,⟨Z1043,Z2043,Z3085,Z3994⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4022,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u94 (R u82 Z1107 82) 94),Z2089,(R Z3198 u61 61)⟩,⟨⟨Z365,Z4131,Z365,Z365⟩,Z1285,(R Z2351 u48 48),Z3542⟩,⟨(R u15 Z622 15),(R u94 Z1551 94),Z2655,Z3792⟩,⟨(R u82 Z910 82),Z1898,(R (R Z2909 u119 119) u128 128),Z3913⟩⟩,⟨⟨⟨Z186,Z4044,Z186,Z186⟩,(R (R Z1155 u31 31) u55 55),(R u98 Z2151 98),Z3317⟩,⟨⟨(R u1 Z414 1),Z4161,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1349,(R u63 Z2396 63),Z3596⟩,⟨(R Z665 u79 79),Z1751,Z2707,Z3830⟩,⟨Z961,(R u98 Z1950 98),(R Z2963 u125 125),(R Z3934 u76 76)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4064,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1201,Z2226,Z3392⟩,⟨Z460,(R Z1415 u32 32),Z2511,Z3683⟩,⟨(R u15 Z726 15),(R u34 Z1801 34),Z2757,Z3862⟩,⟨(R u82 Z1009 82),Z2011,(R Z3016 u114 114),Z3957⟩⟩,⟨⟨⟨(R u15 Z314 15),Z4111,(R u15 Z314 15),(R u15 Z314 15)⟩,Z1235,Z2307,Z3493⟩,⟨Z528,(R (R Z1499 u95 95) u125 125),(R (R Z2615 u55 55) u59 59),Z3735⟩,⟨(R u112 Z818 112),Z1856,Z2859,Z3885⟩,⟨Z1051,Z2047,Z3090,Z3998⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4009,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1065,(R u112 Z2057 112),(R Z3096 u59 59)⟩,⟨⟨Z330,(R Z4118 u107 107),Z330,Z330⟩,Z1248,(R (R Z2325 u111 111) u125 125),Z3505⟩,⟨(R (R (R Z561 u76 76) u79 79) u107 107),(R u94 Z1532 94),(R u123 Z2628 123),Z3756⟩,⟨(R u18 (R u1 Z838 1) 18),Z1868,(R Z2880 u55 55),Z3898⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4029,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u94 (R u82 Z1119 82) 94),(R (R Z2111 u97 97) u107 107),Z3220⟩,⟨⟨Z383,Z4147,Z383,Z383⟩,(R u18 Z1303 18),Z2361,Z3574⟩,⟨(R u15 Z631 15),(R (R u96 (R Z1657 u95 95) 96) u128 128),Z2678,Z3801⟩,⟨Z926,(R u34 Z1910 34),Z2922,(R Z3918 u76 76)⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4049,(R u1 Z207 1),(R u1 Z207 1)⟩,(R (R Z1177 u95 95) u119 119),(R u98 Z2160 98),Z3325⟩,⟨⟨(R u1 Z424 1),Z4166,(R u1 Z424 1),(R u1 Z424 1)⟩,(R (R Z1367 u31 31) u59 59),(R u112 Z2472 112),Z3635⟩,⟨Z675,Z1765,Z2732,Z3839⟩,⟨Z970,(R Z1982 u55 55),Z2977,(R Z3939 u76 76)⟩⟩,⟨⟨⟨Z262,Z4093,Z262,Z262⟩,Z1215,Z2239,Z3434⟩,⟨(R (R Z506 u66 66) u76 76),(R u96 Z1438 96),(R (R Z2538 u97 97) u114 114),Z3699⟩,⟨(R u15 Z746 15),(R u98 Z1828 98),Z2778,Z3874⟩,⟨Z1023,Z2021,(R u127 (R u123 Z3055 123) 127),Z3982⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4013,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1072,Z2067,(R u123 Z3107 123)⟩,⟨⟨Z342,(R Z4122 u107 107),Z342,Z342⟩,Z1260,Z2335,Z3524⟩,⟨Z574,(R u94 Z1536 94),(R u123 Z2635 123),Z3773⟩,⟨(R u82 (R u65 Z864 65) 82),Z1877,(R Z2884 u55 55),Z3902⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4033,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1130,(R u34 Z2122 34),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z400,Z4154,Z400,Z400⟩,(R u94 (R u82 Z1325 82) 94),(R u112 Z2367 112),Z3579⟩,⟨Z650,(R u34 (R u1 Z1669 1) 34),Z2691,Z3808⟩,⟨Z937,(R u98 Z1932 98),(R (R Z2935 u59 59) u61 61),(R Z3923 u76 76)⟩⟩,⟨⟨⟨Z218,Z4055,Z218,Z218⟩,Z1182,Z2179,Z3335⟩,⟨(R u65 Z440 65),Z1397,(R (R u112 (R Z2482 u111 111) 112) u128 128),Z3642⟩,⟨(R u94 Z700 94),Z1778,(R (R Z2747 u119 119) u125 125),Z3848⟩,⟨(R u18 Z983 18),Z1988,Z2992,Z3944⟩⟩,⟨⟨⟨Z300,Z4101,Z300,Z300⟩,(R u96 Z1223 96),(R (R Z2273 u76 76) u107 107),Z3463⟩,⟨(R u15 Z517 15),(R (R (R Z1469 u30 30) u31 31) u61 61),(R u34 (R u18 Z2560 18) 34),Z3716⟩,⟨(R (R u15 Z750 15) u31 31),(R u98 Z1839 98),Z2787,Z3878⟩,⟨Z1037,Z2040,Z3071,Z3986⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4017,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z1089 18),Z2083,Z3188⟩,⟨⟨(R Z350 u79 79),Z4128,(R Z350 u79 79),(R Z350 u79 79)⟩,Z1280,Z2339,Z3538⟩,⟨(R u15 Z619 15),(R u96 (R u94 Z1541 94) 96),Z2652,Z3787⟩,⟨(R u82 Z902 82),Z1892,Z2904,Z3908⟩⟩,⟨⟨⟨Z158,(R Z4039 u107 107),Z158,Z158⟩,(R (R Z1151 u31 31) u55 55),(R u34 Z2134 34),(R u63 Z3266 63)⟩,⟨⟨Z404,Z4158,Z404,Z404⟩,Z1341,(R u112 Z2371 112),Z3593⟩,⟨Z654,(R u98 Z1739 98),(R Z2697 u114 114),Z3827⟩,⟨Z949,(R u98 Z1943 98),(R u123 Z2952 123),(R (R Z3929 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4061,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1189,(R Z2195 u59 59),Z3343⟩,⟨(R u65 Z450 65),Z1404,(R (R u112 Z2487 112) u128 128),Z3665⟩,⟨(R u94 Z717 94),(R Z1795 u97 97),Z2753,Z3859⟩,⟨(R u82 Z999 82),(R (R Z2008 u111 111) u119 119),Z3010,Z3951⟩⟩,⟨⟨⟨(R u15 Z308 15),Z4108,(R u15 Z308 15),(R u15 Z308 15)⟩,Z1227,(R Z2299 u61 61),Z3488⟩,⟨Z522,(R u94 Z1478 94),Z2598,Z3722⟩,⟨(R u15 Z782 15),Z1852,(R Z2802 u114 114),Z3882⟩,⟨Z1044,Z2044,Z3086,(R Z3995 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),(R Z4023 u107 107),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z1109 82),Z2096,(R (R Z3199 u30 30) u61 61)⟩,⟨⟨Z374,Z4132,Z374,Z374⟩,Z1286,(R u112 Z2356 112),Z3543⟩,⟨Z625,(R u96 (R u94 Z1643 94) 96),Z2656,Z3793⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R Z1900 u97 97),(R (R Z2910 u119 119) u128 128),Z3914⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u76 76),Z4045,(R (R Z191 u66 66) u76 76),(R (R Z191 u66 66) u76 76)⟩,Z1158,(R u98 Z2152 98),Z3318⟩,⟨⟨(R u1 Z417 1),Z4162,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1355,(R u63 (R u15 Z2398 15) 63),Z3613⟩,⟨(R Z666 u79 79),Z1752,(R (R Z2721 u55 55) u61 61),Z3832⟩,⟨Z962,Z1958,Z2965,(R Z3935 u76 76)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4079,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u96 Z1210 96),Z2227,Z3395⟩,⟨Z471,(R u96 Z1421 96),Z2512,Z3684⟩,⟨(R u15 Z735 15),(R u34 Z1802 34),Z2761,Z3864⟩,⟨(R u82 Z1010 82),Z2014,(R Z3017 u114 114),Z3958⟩⟩,⟨⟨⟨(R u15 Z317 15),Z4112,(R u15 Z317 15),(R u15 Z317 15)⟩,Z1236,Z2311,Z3495⟩,⟨(R u15 Z529 15),(R u96 (R u94 Z1527 94) 96),(R (R Z2616 u55 55) u59 59),Z3737⟩,⟨(R u112 (R u96 Z819 96) 112),Z1860,Z2871,Z3886⟩,⟨Z1053,(R u112 Z2051 112),(R Z3092 u59 59),Z4005⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4010,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1069,Z2060,(R u123 Z3100 123)⟩,⟨⟨Z332,(R Z4119 u107 107),Z332,Z332⟩,Z1251,(R (R Z2326 u111 111) u125 125),Z3506⟩,⟨(R (R (R Z563 u76 76) u79 79) u107 107),(R u94 Z1533 94),(R u123 Z2629 123),Z3763⟩,⟨(R u18 (R u1 Z840 1) 18),Z1872,(R Z2881 u55 55),Z3899⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4030,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u94 (R u82 Z1120 82) 94),(R (R Z2114 u97 97) u107 107),(R u94 Z3221 94)⟩,⟨⟨Z387,Z4149,Z387,Z387⟩,(R u82 Z1316 82),Z2362,Z3575⟩,⟨(R u15 Z632 15),(R u34 (R u1 Z1663 1) 34),Z2679,Z3803⟩,⟨Z934,(R u34 Z1911 34),Z2932,(R Z3920 u76 76)⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4051,(R u1 Z211 1),(R u1 Z211 1)⟩,(R (R Z1179 u95 95) u119 119),Z2166,Z3327⟩,⟨⟨(R u1 Z426 1),Z4167,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u123 Z1376 123),(R u112 Z2474 112),Z3637⟩,⟨(R Z692 u30 30),Z1766,Z2733,Z3840⟩,⟨(R u18 Z972 18),(R Z1983 u55 55),Z2978,Z3941⟩⟩,⟨⟨⟨Z275,Z4095,Z275,Z275⟩,(R u96 Z1216 96),Z2243,Z3452⟩,⟨(R (R Z511 u66 66) u76 76),(R Z1444 u76 76),(R (R Z2539 u97 97) u114 114),Z3703⟩,⟨(R (R u15 Z747 15) u31 31),(R u98 Z1829 98),Z2781,Z3875⟩,⟨Z1025,Z2027,(R u127 (R u123 Z3057 123) 127),Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4014,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1074,Z2076,Z3111⟩,⟨⟨Z345,(R Z4123 u107 107),Z345,Z345⟩,Z1267,Z2336,Z3525⟩,⟨Z588,(R u96 (R u94 Z1538 94) 96),(R u123 Z2640 123),Z3774⟩,⟨(R u82 (R u65 Z866 65) 82),Z1880,Z2897,Z3904⟩⟩,⟨⟨⟨Z139,Z4034,Z139,Z139⟩,Z1132,(R u34 Z2125 34),(R u63 Z3235 63)⟩,⟨⟨Z401,Z4155,Z401,Z401⟩,(R u82 Z1328 82),(R u112 Z2368 112),Z3582⟩,⟨Z651,(R u34 (R Z1729 u2 2) 34),Z2692,Z3810⟩,⟨Z938,(R u98 Z1936 98),(R (R Z2938 u59 59) u61 61),(R Z3924 u76 76)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4057,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1185,Z2185,Z3337⟩,⟨(R u65 Z443 65),Z1398,(R (R u112 (R Z2484 u111 111) 112) u128 128),Z3644⟩,⟨(R u94 Z705 94),Z1779,(R (R Z2748 u119 119) u125 125),Z3849⟩,⟨(R u18 Z985 18),Z1997,Z2997,Z3945⟩⟩,⟨⟨⟨(R u15 Z302 15),(R Z4103 u107 107),(R u15 Z302 15),(R u15 Z302 15)⟩,Z1224,Z2276,Z3464⟩,⟨(R u15 Z518 15),(R (R (R Z1470 u30 30) u31 31) u61 61),(R u34 (R u18 Z2561 18) 34),Z3718⟩,⟨Z777,(R u98 Z1840 98),Z2788,Z3879⟩,⟨Z1038,Z2041,Z3082,Z3991⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4018,(R u1 Z100 1),(R u1 Z100 1)⟩,(R Z1100 u30 30),Z2086,Z3189⟩,⟨⟨(R Z351 u79 79),Z4129,(R Z351 u79 79),(R Z351 u79 79)⟩,Z1282,Z2348,Z3539⟩,⟨(R u15 Z620 15),(R u96 (R u94 Z1542 94) 96),Z2653,Z3789⟩,⟨(R u82 Z906 82),Z1893,(R (R Z2906 u119 119) u128 128),Z3910⟩⟩,⟨⟨⟨Z159,Z4040,Z159,Z159⟩,(R (R Z1153 u31 31) u55 55),(R u98 Z2145 98),(R u63 Z3269 63)⟩,⟨⟨Z405,Z4159,Z405,Z405⟩,Z1343,Z2380,Z3594⟩,⟨Z663,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z2699 u114 114),Z3828⟩,⟨Z950,(R u98 Z1944 98),(R u123 Z2953 123),(R Z3930 u76 76)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4062,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1192,(R Z2196 u59 59),Z3349⟩,⟨(R u65 Z452 65),Z1410,Z2488,Z3670⟩,⟨Z719,(R (R Z1796 u97 97) u107 107),Z2755,Z3860⟩,⟨(R u82 Z1000 82),(R (R Z2009 u111 111) u119 119),(R Z3012 u114 114),Z3955⟩⟩,⟨⟨⟨(R u15 Z309 15),Z4109,(R u15 Z309 15),(R u15 Z309 15)⟩,(R u96 Z1228 96),(R Z2300 u61 61),Z3489⟩,⟨(R u15 Z524 15),(R u94 Z1479 94),Z2604,Z3724⟩,⟨Z788,Z1854,(R Z2804 u114 114),Z3883⟩,⟨Z1046,(R u112 Z2045 112),Z3087,(R Z3996 u107 107)⟩⟩⟩,⟨⟨⟨⟨Z113,Z4024,Z113,Z113⟩,(R u94 (R u82 Z1113 82) 94),Z2097,(R (R Z3200 u30 30) u61 61)⟩,⟨⟨Z375,Z4141,Z375,Z375⟩,Z1288,(R u112 Z2357 112),Z3559⟩,⟨Z627,(R u96 (R u94 Z1644 94) 96),Z2664,Z3794⟩,⟨Z917,(R Z1901 u97 97),(R Z2911 u128 128),Z3915⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4046,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1161,(R u98 Z2154 98),Z3319⟩,⟨⟨(R u1 Z420 1),Z4163,(R u1 Z420 1),(R u1 Z420 1)⟩,(R (R Z1363 u31 31) u59 59),(R u63 Z2399 63),Z3620⟩,⟨(R Z667 u79 79),Z1754,(R (R Z2722 u55 55) u61 61),Z3833⟩,⟨Z964,Z1959,Z2966,(R Z3936 u76 76)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4081 u107 107),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1212,Z2231,Z3397⟩,⟨Z472,(R u96 Z1425 96),Z2513,Z3686⟩,⟨(R u15 Z739 15),(R u34 Z1813 34),Z2762,Z3866⟩,⟨(R u82 Z1011 82),Z2015,(R u127 (R u123 Z3045 123) 127),Z3959⟩⟩,⟨⟨⟨(R u15 Z318 15),Z4113,(R u15 Z318 15),(R u15 Z318 15)⟩,Z1239,Z2320,Z3496⟩,⟨(R u15 Z530 15),(R u96 (R u94 Z1528 94) 96),(R (R Z2619 u55 55) u59 59),Z3739⟩,⟨(R u112 (R u96 Z823 96) 112),Z1862,Z2876,Z3891⟩,⟨Z1058,(R u112 Z2052 112),(R Z3093 u59 59),Z4006⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
