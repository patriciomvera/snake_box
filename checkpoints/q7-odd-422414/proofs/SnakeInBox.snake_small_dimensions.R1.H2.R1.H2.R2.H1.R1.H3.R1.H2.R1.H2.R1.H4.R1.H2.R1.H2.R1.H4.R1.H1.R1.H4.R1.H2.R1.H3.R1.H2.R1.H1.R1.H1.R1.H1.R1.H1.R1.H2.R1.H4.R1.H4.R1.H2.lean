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
private def s2523493 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 31339772698647) (lf 13577380161132188991536) (lf 138550948364346)) (node (lf 97317584773263) (lf 15638143177) (lf 3178789) (lf 97317584773263)) (node (lf 2214830097) (lf 8855378520966094717072) (lf 3285391) (lf 2214830097)) (node (lf 8633859947400709554314) (lf 14564335777) (lf 10940022812) (lf 8633859947400709554314))) (node (node (lf 13355835527) (lf 172627285393450) (lf 1666395090623021106) (lf 14630568026)) (node (lf 14161240211) (lf 120410416439435) (lf 3359031) (lf 14161240211)) (node (lf 1417379) (lf 16443449557) (lf 3473785) (lf 1417379)) (node (lf 26941189349391) (lf 1612345848116297798) (lf 12482723875) (lf 26941189349391))) (node (node (lf 10403045515) (lf 1135009372759752860) (lf 1711438235534458972) (lf 131957099724906)) (node (lf 1946378259) (lf 15906513101) (lf 3342661) (lf 1946378259)) (node (lf 3825541159) (lf 12765570287955624935450) (lf 3539327) (lf 3825541159)) (node (lf 62125695688745) (lf 1925227) (lf 11677384750) (lf 62125695688745))) (node (node (lf 43433863553039) (lf 12027628456416746422278) (lf 3350935) (lf 43433863553039)) (node (lf 10477894764999764770828) (lf 113813011087502) (lf 3162467) (lf 10477894764999764770828)) (node (lf 58827026571307) (lf 16980353243) (lf 10469212184) (lf 58827026571307)) (node (lf 63225610018867) (lf 68726792478765) (lf 827446) (lf 63225610018867)))) (node (node (node (lf 1204363) (lf 1396146674501730326) (lf 132507057856689) (lf 16107044931)) (node (lf 7674638247921714299016) (lf 1663051) (lf 3326245) (lf 7674638247921714299016)) (node (lf 10805813393) (lf 12470404363979179180050) (lf 3457393) (lf 10805813393)) (node (lf 7315234859) (lf 14497218720) (lf 113260167282716) (lf 7315234859))) (node (node (lf 110512261177481) (lf 12550758555) (lf 16443408564) (lf 14630715482)) (node (lf 1677910035) (lf 1053962173263995018) (lf 3506487) (lf 1677910035)) (node (lf 98967590600866) (lf 1777875) (lf 3375485) (lf 98967590600866)) (node (lf 1360113478899417102) (lf 1908841) (lf 14631067738) (lf 1360113478899417102))) (node (node (lf 13624369291) (lf 581699) (lf 139104597410012) (lf 16107061360)) (node (lf 50029725442067) (lf 1695823) (lf 3457359) (lf 50029725442067)) (node (lf 11879653543) (lf 121510733373595) (lf 10939924496) (lf 11879653543)) (node (lf 11879702697) (lf 1630362445917470762) (lf 119858445107246) (lf 11879702697))) (node (node (lf 5301723143) (lf 113263121064070) (lf 3547567) (lf 5301723143)) (node (lf 8117288054694580748428) (lf 14027448525) (lf 3424615) (lf 8117288054694580748428)) (node (lf 58827026554891) (lf 16980353237) (lf 442392) (lf 58827026554891)) (node (lf 63225610002451) (lf 132507057873101) (lf 933942) (lf 63225610002451)))) (node (node (node (lf 1105927) (lf 66524279136309) (lf 132506990543024) (lf 119860592590926)) (node (lf 1204243) (lf 99740291179273090748661770) (lf 3326251) (lf 1204243)) (node (lf 352291) (lf 119860996235410) (lf 3391859) (lf 352291)) (node (lf 15906218155) (lf 106994141370980030466244642) (lf 131951865233436) (lf 15906218155))) (node (node (lf 2885787659) (lf 1532061) (lf 13872528070710125199416) (lf 933989)) (node (lf 3691175943) (lf 7315497035) (lf 3440955) (lf 3691175943)) (node (lf 30239724199943) (lf 1777753) (lf 3473789) (lf 30239724199943)) (node (lf 96218744414351) (lf 66527500754985) (lf 16107044899) (lf 96218744414351))) (node (node (lf 42333143965709) (lf 11953940565911115726914) (lf 8658067569) (lf 16912449650)) (node (lf 6107127819) (lf 12322848423038629232654) (lf 3277139) (lf 6107127819)) (node (lf 12416589993) (lf 120960977617050) (lf 113259361976336) (lf 12416589993)) (node (lf 16174686383) (lf 129758144512202) (lf 131953073193006) (lf 16174686383))) (node (node (lf 113811198713999) (lf 7047028807) (lf 3375389) (lf 113811198713999)) (node (lf 1288047087359016974) (lf 16174948559) (lf 3309929) (lf 1288047087359016974)) (node (lf 102816082665643) (lf 16980353181) (lf 14630469656) (lf 102816082665643)) (node (lf 98968060313746) (lf 139104396091597) (lf 113262180548666) (lf 98968060313746)))) (node (node (node (lf 9597689991) (lf 66524279119897) (lf 64329148424243) (lf 131955220676686)) (node (lf 3422773267) (lf 113813212455051) (lf 3506479) (lf 3422773267)) (node (lf 1400995) (lf 14564368595) (lf 3375481) (lf 1400995)) (node (lf 1417357) (lf 893029) (lf 11677319203) (lf 1417357))) (node (node (lf 5033385995) (lf 2072757) (lf 68727329366109) (lf 16107044966)) (node (lf 31338296188951) (lf 14027432139) (lf 3350935) (lf 31338296188951)) (node (lf 88858040197222780681601030) (lf 1777865) (lf 3408255) (lf 88858040197222780681601030)) (node (lf 96218677297294) (lf 108807751488355205353373736) (lf 983075) (lf 96218677297294))) (node (node (lf 1140973579) (lf 14228750536) (lf 3195139) (lf 1140973579)) (node (lf 120409073868947) (lf 114363102478534) (lf 3490139) (lf 120409073868947)) (node (lf 15637749897) (lf 68725718605853) (lf 131951059927056) (lf 15637749897)) (node (lf 16174686377) (lf 1941613) (lf 12482723894) (lf 16174686377))) (node (node (lf 927820697673220230) (lf 15638012103) (lf 3440927) (lf 927820697673220230)) (node (lf 1288081172622131214) (lf 14027432081) (lf 3441003) (lf 1288081172622131214)) (node (lf 129205167055019) (lf 778319) (lf 16107044888) (lf 129205167055019)) (node (lf 1482931) (lf 1974385) (lf 128655343566906) (lf 1482931))))) (node (node (node (node (lf 1138823) (lf 30239992635415) (lf 13577380161132188794928) (lf 13825065027)) (node (lf 114909770817679) (lf 14564270217) (lf 3195173) (lf 114909770817679)) (node (lf 2214797329) (lf 1728595) (lf 3375473) (lf 2214797329)) (node (lf 8633913990596238000266) (lf 14765719760) (lf 95667980976156) (lf 8633913990596238000266))) (node (node (lf 11208417415) (lf 172627285393434) (lf 2007157) (lf 128657491050586)) (node (lf 14161436819) (lf 129207314768011) (lf 3408183) (lf 14161436819)) (node (lf 1417385) (lf 14564368533) (lf 3539321) (lf 1417385)) (node (lf 26941189316623) (lf 1612345848116297766) (lf 12483584058) (lf 26941189316623))) (node (node (lf 11476787339) (lf 1515681) (lf 1711436585663037532) (lf 15704408170)) (node (lf 1946378251) (lf 14027432077) (lf 3211591) (lf 1946378251)) (node (lf 7046766631) (lf 12765570287405265141786) (lf 9663873040) (lf 7046766631)) (node (lf 62125695688721) (lf 59930565173291) (lf 102266258800686) (lf 62125695688721))) (node (node (lf 3154239499) (lf 12027736542807803314182) (lf 3449251) (lf 3154239499)) (node (lf 10478164982626875817996) (lf 1712209) (lf 3309923) (lf 10478164982626875817996)) (node (lf 58827831877675) (lf 14832853149) (lf 286744) (lf 58827831877675)) (node (lf 63225878454323) (lf 68727060930637) (lf 835638) (lf 63225878454323)))) (node (node (node (lf 1335435) (lf 1396146124410372118) (lf 132507057660081) (lf 933955)) (node (lf 7674638256168252850316) (lf 50033081294923) (lf 3309863) (lf 7674638256168252850316)) (node (lf 1319069) (lf 12470512450370236071954) (lf 3482023) (lf 1319069)) (node (lf 7315267629) (lf 1859683) (lf 119857237147676) (lf 7315267629))) (node (node (lf 92368641532038) (lf 102816283967642) (lf 70926621122665) (lf 138553095848026)) (node (lf 1677910023) (lf 1679437) (lf 3522871) (lf 1677910023)) (node (lf 1368103) (lf 1777863) (lf 3391869) (lf 1368103)) (node (lf 1360113478899384334) (lf 66528037642343) (lf 835619) (lf 1360113478899384334))) (node (node (lf 13624500363) (lf 614467) (lf 1056863) (lf 16107110512)) (node (lf 50031738724379) (lf 12322848423588720623686) (lf 3490127) (lf 50031738724379)) (node (lf 12416524455) (lf 120410684874907) (lf 95667175669776) (lf 12416524455)) (node (lf 97318524493969) (lf 1630362445917274154) (lf 11677769774) (lf 97318524493969))) (node (node (lf 5301985295) (lf 1646665) (lf 3383707) (lf 5301985295)) (node (lf 2214780943) (lf 132505178595533) (lf 3457383) (lf 2214780943)) (node (lf 90067113590792198824411146) (lf 14832803997) (lf 12482723864) (lf 90067113590792198824411146)) (node (lf 92484965266054652776169490) (lf 132507057873069) (lf 983094) (lf 92484965266054652776169490)))) (node (node (node (lf 1543626759) (lf 31339772715033) (lf 132506722107568) (lf 13825253454)) (node (lf 1812127763) (lf 99740291233316286277107722) (lf 3408175) (lf 1812127763)) (node (lf 417827) (lf 1744981) (lf 3424627) (lf 417827)) (node (lf 1450157) (lf 1859746) (lf 10469916700) (lf 1450157))) (node (node (lf 1812062219) (lf 2072763) (lf 13872528070710125068344) (lf 983141)) (node (lf 10256632912558071889926) (lf 6241787981) (lf 3473723) (lf 10256632912558071889926)) (node (lf 56628540203047) (lf 66526426865689) (lf 3539325) (lf 56628540203047)) (node (lf 96768768688294) (lf 66528037642313) (lf 16107462768) (lf 96768768688294))) (node (node (lf 918828891648401546) (lf 1679561) (lf 8658034801) (lf 16912449656)) (node (lf 6107389979) (lf 114912858300615) (lf 3359067) (lf 6107389979)) (node (lf 15637815465) (lf 120960977551514) (lf 119856431841296) (lf 15637815465)) (node (lf 11879686289) (lf 129758144512170) (lf 11677876270) (lf 11879686289))) (node (node (lf 113811198697611) (lf 7047159881) (lf 3391773) (lf 113811198697611)) (node (lf 10551960966120767406094) (lf 14027448465) (lf 3342697) (lf 10551960966120767406094)) (node (lf 129204361732267) (lf 9298154428528259072156) (lf 827416) (lf 129204361732267)) (node (lf 1482805) (lf 1080994218401956012) (lf 119859250413626) (lf 1482805)))) (node (node (node (lf 13355786375) (lf 66524279021593) (lf 1666395641519816786) (lf 13825359950)) (node (lf 5570256915) (lf 129207314784459) (lf 3522863) (lf 5570256915)) (node (lf 1466531) (lf 14832804051) (lf 3408249) (lf 1466531)) (node (lf 1941677) (lf 57731273482279) (lf 11678277678) (lf 1941677))) (node (node (lf 5033517067) (lf 1417373) (lf 14020102025498824900700) (lf 933990)) (node (lf 31337759301641) (lf 14832738507) (lf 3547567) (lf 31337759301641)) (node (lf 96218610196615) (lf 1794139) (lf 3441023) (lf 96218610196615)) (node (lf 1450033) (lf 132506789159081) (lf 1335416) (lf 1450033))) (node (node (lf 1140973575) (lf 1630279) (lf 3260675) (lf 1140973575)) (node (lf 120409073868939) (lf 936862535504150670) (lf 3539291) (lf 120409073868939)) (node (lf 8560118009301034123400) (lf 68725718556701) (lf 9664610320) (lf 8560118009301034123400)) (node (lf 16174686353) (lf 68727060930667) (lf 548918) (lf 16174686353))) (node (node (lf 927837190347636870) (lf 14564335817) (lf 3473695) (lf 927837190347636870)) (node (lf 1288081172219478030) (lf 16174948553) (lf 3457387) (lf 1288081172219478030)) (node (lf 129204361715851) (lf 14832836817) (lf 933912) (lf 129204361715851)) (node (lf 1515701) (lf 62129722695761) (lf 131953878499386) (lf 1515701))))) (node (node (node (node (lf 1204359) (lf 1396146674501828646) (lf 13577380161131920359472) (lf 835651)) (node (lf 6493974569610265067656) (lf 15638012041) (lf 3227941) (lf 6493974569610265067656)) (node (lf 18143888220177) (lf 63228026200147) (lf 3408241) (lf 18143888220177)) (node (lf 3288703019) (lf 14765719712) (lf 10469425180) (lf 3288703019))) (node (node (lf 13356032135) (lf 172627285327898) (lf 68727597867123) (lf 131956025983066)) (node (lf 98966516703378) (lf 981897982156300426) (lf 3424567) (lf 98966516703378)) (node (lf 1482921) (lf 9003002018649834406036) (lf 3187075) (lf 1482921)) (node (lf 25841409253391) (lf 1612345848116068390) (lf 13825064995) (lf 25841409253391))) (node (node (lf 13624270987) (lf 1450145) (lf 16980549869) (lf 15704457322)) (node (lf 3959660571) (lf 15906611405) (lf 3342663) (lf 3959660571)) (node (lf 7046832169) (lf 121510733439179) (lf 85771570872336) (lf 7046832169)) (node (lf 11879702701) (lf 59930564976683) (lf 11677491246) (lf 11879702701))) (node (node (lf 5301723147) (lf 13893181639) (lf 3482023) (lf 5301723147)) (node (lf 10805813403) (lf 62127843434513) (lf 3342691) (lf 10805813403)) (node (lf 32438747488267) (lf 139103053766869) (lf 1335320) (lf 32438747488267)) (node (lf 32439284424723) (lf 68727060930605) (lf 15704342582) (lf 32439284424723)))) (node (node (node (lf 1335443) (lf 1515577) (lf 132506990739664) (lf 983107)) (node (lf 7674638256168252850312) (lf 58829979639883) (lf 3244331) (lf 7674638256168252850312)) (node (lf 1319057) (lf 14698586323) (lf 3539313) (lf 1319057)) (node (lf 11879686315) (lf 63229100089443) (lf 10469818396) (lf 11879686315))) (node (node (lf 109962438189190) (lf 1532085) (lf 66528306077753) (lf 835685)) (node (lf 3691192343) (lf 5436448843) (lf 3359035) (lf 3691192343)) (node (lf 30239724216359) (lf 1728711) (lf 3416479) (lf 30239724216359)) (node (lf 1360112928808026126) (lf 62129454243913) (lf 1335398) (lf 1360112928808026126))) (node (node (lf 15944059559947) (lf 680003) (lf 25636634718) (lf 138554572243056)) (node (lf 3959644179) (lf 12322848423588720623630) (lf 3539279) (lf 3959644179)) (node (lf 11342766217) (lf 120960977617098) (lf 9664118800) (lf 11342766217)) (node (lf 132503030849705) (lf 1630361895557480490) (lf 11677777966) (lf 132503030849705))) (node (node (lf 96216999387271) (lf 5436416071) (lf 3375377) (lf 96216999387271)) (node (lf 1812127759) (lf 14027448521) (lf 3539303) (lf 1812127759)) (node (lf 90068884478223274941366282) (lf 16980353229) (lf 548888) (lf 90068884478223274941366282)) (node (lf 92487031319405306755432466) (lf 139104127639757) (lf 16912449590) (lf 92487031319405306755432466)))) (node (node (node (lf 4764917767) (lf 66524279136297) (lf 1085497268139327664) (lf 13825261646)) (node (lf 3422740499) (lf 120410416455883) (lf 3440943) (lf 3422740499)) (node (lf 811043) (lf 5973385299) (lf 3506547) (lf 811043)) (node (lf 11879686285) (lf 827491) (lf 10469965852) (lf 11879686285))) (node (node (lf 5033287691) (lf 16980074653) (lf 13872528070709319761976) (lf 16912449637)) (node (lf 10134634630) (lf 7315529805) (lf 3506491) (lf 10134634630)) (node (lf 56628003266567) (lf 66526426767385) (lf 3359103) (lf 56628003266567)) (node (lf 96768768688270) (lf 66528037642281) (lf 933923) (lf 96768768688270))) (node (node (lf 918828892453707914) (lf 1745097) (lf 3162371) (lf 918828892453707914)) (node (lf 102814874558611) (lf 114912858300559) (lf 3391835) (lf 102814874558611)) (node (lf 12416524425) (lf 120410617757850) (lf 9664512016) (lf 12416524425)) (node (lf 16174686381) (lf 129758144315562) (lf 11677925422) (lf 16174686381))) (node (node (lf 113811198697607) (lf 14027399367) (lf 3359007) (lf 113811198697607)) (node (lf 1288081172622163990) (lf 132505178595473) (lf 3359083) (lf 1288081172622163990)) (node (lf 129205167038635) (lf 6376087631) (lf 835608) (lf 129205167038635)) (node (lf 3825639475) (lf 1135037413930401964) (lf 12483076154) (lf 3825639475)))) (node (node (node (lf 10134610055) (lf 12416614568) (lf 1666395641519816754) (lf 13825409102)) (node (lf 10403111059) (lf 120410282221707) (lf 3277107) (lf 10403111059)) (node (lf 1859747) (lf 16443416787) (lf 3424633) (lf 1859747)) (node (lf 15906218125) (lf 57731273252903) (lf 442403) (lf 15906218125))) (node (node (lf 9597722763) (lf 2072749) (lf 1711438235534524524) (lf 983142)) (node (lf 48932092846103) (lf 15906480331) (lf 3178821) (lf 48932092846103)) (node (lf 92370185240710) (lf 12765570287955625001034) (lf 3473791) (lf 92370185240710)) (node (lf 26941189365777) (lf 16108036264) (lf 16912449571) (lf 26941189365777))) (node (node (lf 3154255887) (lf 56630151028807) (lf 3293443) (lf 3154255887)) (node (lf 837755303000948874) (lf 114363102478478) (lf 3318163) (lf 837755303000948874)) (node (lf 1400875) (lf 14832853205) (lf 9664659472) (lf 1400875)) (node (lf 1466419) (lf 62129722712141) (lf 13825065014) (lf 1466419))) (node (node (lf 1187857) (lf 15638077641) (lf 3490079) (lf 1187857)) (node (lf 1318945) (lf 14027399313) (lf 3506539) (lf 1318945)) (node (lf 129205167022219) (lf 14832836769) (lf 983064) (lf 129205167022219)) (node (lf 2007221) (lf 70926084153393) (lf 12483182650) (lf 2007221))))) (node (node (node (node (lf 1335431) (lf 1396146674501828630) (lf 132507057856721) (lf 15704342595)) (node (lf 7674566190327676371080) (lf 8560262142083443769480) (lf 3309861) (lf 7674566190327676371080)) (node (lf 10805813393) (lf 63228026183699) (lf 3441009) (lf 10805813393)) (node (lf 3020251149) (lf 14765654176) (lf 102265050841116) (lf 3020251149))) (node (node (lf 92918464454791) (lf 1414162721943142426) (lf 66528306159701) (lf 14630666330)) (node (lf 1237015) (lf 1053955576194228362) (lf 3473719) (lf 1237015)) (node (lf 1482925) (lf 14564352199) (lf 3219847) (lf 1482925)) (node (lf 1360113478899417126) (lf 1612345298024710182) (lf 13825761358) (lf 1360113478899417126))) (node (node (lf 11476885643) (lf 12349472928) (lf 16980484317) (lf 138554169589866)) (node (lf 6107144219) (lf 15906480269) (lf 3342667) (lf 6107144219)) (node (lf 7046897705) (lf 121510733439131) (lf 9663963152) (lf 7046897705)) (node (lf 132503030849709) (lf 1630362445917470794) (lf 113261375242286) (lf 132503030849709))) (node (node (lf 3154239495) (lf 13893165191) (lf 3514795) (lf 3154239495)) (node (lf 121506840682651) (lf 62127843418129) (lf 3359079) (lf 121506840682651)) (node (lf 58827831894059) (lf 139103053766861) (lf 11677319192) (lf 58827831894059)) (node (lf 63225878470707) (lf 139104396091627) (lf 16107044918) (lf 63225878470707)))) (node (node (node (lf 89070240874630) (lf 31339772813337) (lf 132506990739632) (lf 16912449603)) (node (lf 7674638256168252833928) (lf 50033081278475) (lf 3309867) (lf 7674638256168252833928)) (node (lf 319523) (lf 14698569875) (lf 3359091) (lf 319523)) (node (lf 1417387) (lf 106994141352965631956762658) (lf 128653330300956) (lf 1417387))) (node (node (lf 1138699) (lf 1532077) (lf 13872528070710125199448) (lf 15704342629)) (node (lf 3691175955) (lf 6241755211) (lf 3391803) (lf 3691175955)) (node (lf 56628540153895) (lf 118761350283414) (lf 3441021) (lf 56628540153895)) (node (lf 97318524510351) (lf 66527500755017) (lf 15704342563) (lf 97318524510351))) (node (node (lf 24740957921293) (lf 811075) (lf 8658067577) (lf 983154)) (node (lf 6107127827) (lf 12322848423588720590862) (lf 3162451) (lf 6107127827)) (node (lf 15637749927) (lf 990912328639266970) (lf 102264245534736) (lf 15637749927)) (node (lf 11879702673) (lf 130307900137643) (lf 128654538260526) (lf 11879702673))) (node (node (lf 113809185431687) (lf 5973286983) (lf 3211543) (lf 113809185431687)) (node (lf 6375563287) (lf 132505178595529) (lf 3178857) (lf 6375563287)) (node (lf 90068884532266470469812234) (lf 14832738461) (lf 13825064984) (lf 90068884532266470469812234)) (node (lf 102816485367955) (lf 139104127639725) (lf 12482797626) (lf 102816485367955)))) (node (node (node (lf 4765048839) (lf 66524279136281) (lf 64329148555315) (lf 128656685744206)) (node (lf 5570224147) (lf 129206509478091) (lf 3457327) (lf 5570224147)) (node (lf 1368227) (lf 6241820755) (lf 3252619) (lf 1368227)) (node (lf 15906250925) (lf 860261) (lf 138548935098396) (lf 15906250925))) (node (node (lf 2885902347) (lf 1482909) (lf 2072701) (lf 15704342630)) (node (lf 31337759301653) (lf 7315628109) (lf 3522875) (lf 31337759301653)) (node (lf 56628540137479) (lf 1777877) (lf 3383707) (lf 56628540137479)) (node (lf 96768768655502) (lf 108807456308923179341512744) (lf 1335410) (lf 96768768655502))) (node (node (lf 1171471) (lf 1745101) (lf 3187075) (lf 1171471)) (node (lf 120407060603019) (lf 113813078204559) (lf 3473755) (lf 120407060603019)) (node (lf 15637881001) (lf 1810525) (lf 128652524994576) (lf 15637881001)) (node (lf 11879653521) (lf 129207784521898) (lf 138550143057966) (lf 11879653521))) (node (node (lf 783705509597364358) (lf 14564270279) (lf 3408159) (lf 783705509597364358)) (node (lf 1288081172622163982) (lf 16174948557) (lf 3391851) (lf 1288081172622163982)) (node (lf 102816082649227) (lf 778331) (lf 15704342552) (lf 102816082649227)) (node (lf 7852204085) (lf 1135039063399170220) (lf 12483084346) (lf 7852204085)))) (node (node (node (lf 11208351879) (lf 1531963) (lf 1666395641519685682) (lf 138552290541646)) (node (lf 12013723795) (lf 129207314800843) (lf 3309875) (lf 12013723795)) (node (lf 10773348927599370633250) (lf 14832836821) (lf 3449251) (lf 10773348927599370633250)) (node (lf 1433647) (lf 56631493189671) (lf 1335350) (lf 1433647))) (node (node (lf 13624254603) (lf 2072733) (lf 1711438235534524508) (lf 16912449638)) (node (lf 1269787) (lf 14832771277) (lf 3195205) (lf 1269787)) (node (lf 1384489) (lf 12765570287955625000986) (lf 3506559) (lf 1384489)) (node (lf 62125695688749) (lf 15638003880) (lf 16912769148) (lf 62125695688749))) (node (node (lf 5301739535) (lf 56630151012359) (lf 3326211) (lf 5301739535)) (node (lf 981870491076804746) (lf 114363102445710) (lf 3514795) (lf 981870491076804746)) (node (lf 32438747504683) (lf 14832853197) (lf 138548129792016) (lf 32438747504683)) (node (lf 32439284441139) (lf 62129722712109) (lf 14630469686) (lf 32439284441139))) (node (node (lf 82209907429036952849072136) (lf 14027399305) (lf 3522847) (lf 82209907429036952849072136)) (node (lf 2214830105) (lf 16174948497) (lf 3539307) (lf 2214830105)) (node (lf 6862972516324592599178) (lf 14832771233) (lf 16912449560) (lf 6862972516324592599178)) (node (lf 31339772796967) (lf 13577380161132188991568) (lf 12483231802) (lf 31339772796967))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x195608781150745 0xe8232bc27b04b1 0x1740d4465984b6 0x139e29b84e68cb7) (w 0x1da32ec0d301e9 0x147c28e465f8086 0x19861d5842e8a3b 0x198e23585350899)) (q (w 0x146229ac5370a69 0xeac33083a109ce 0x12b629b84ac8ccb 0xe9c333c46509d5) (w 0x14d629a85188cd3 0x19b6330866b889a 0x195a337c29f0699 0x14dc28146718572))) (q (q (w 0x11fe234847e8ce7 0x113233ac133034d 0x11f423386778a7e 0x125c285847a8cf3) (w 0x19f606980f68cf7 0x3da33fc1670351 0xf9c20646818cf6 0xe1c18c86708d07)) (q (w 0x19c61a98351070a 0x14a2342c2f10711 0x142c264468788d6 0x1a2e17d83888d13) (w 0x1292265c4df0995 0x1a3e104868d88c6 0x12ba269c53709a5 0x1a4e23b86918a5a)))) (q (q (q (w 0x14a22d4c5a9001d 0x168c007469589a6 0x94423084c08b47 0xbb412c46978912) (w 0xe241b683690d33 0xd7c34c469b870a 0x14ee29d844c8d33 0x1a761b6836904b1)) (q (w 0x1a7e1b3829506a5 0x125a350c3610ce1 0xba412c46a388ca 0x82423384a88d4b) (w 0x19cc23a46a788fa 0x1aa6346847888eb 0x3a355c6a701e1 0x142c29e459f8b3e))) (q (q (w 0x6ac24bc44d092e 0x126e234849a8d5b 0x14aa1b3c36704b1 0x119c23e46af8a5a) (w 0x1ac625e825088cf 0x12222dfc5bf0251 0xd4a230c11f08c2 0x5e40d944898542)) (q (w 0x1ad634884a28d67 0x1a7235bc20b0446 0x14b426a46b985f6 0x1af613282de8d77) (w 0x1afe2f686b90bcd 0x1da360c68908f5 0x1b0e16f82d9008a 0xe1c16c82bb04b1))))) (q (q (q (q (w 0x1b1e1bc85c68d8b 0x18a2364c2a10699 0xeac1d246cb86ee 0x1b3e1bc861c8d9b) (w 0x3a2cdc59b001d 0x19ec07c45a78b4e 0x9f41df46d18356 0x1632369c411081e)) (q (w 0x14fa36ac5f7018a 0x3e223ec47d09be 0xa04209453f8cf2 0x119428446d784f6) (w 0x1b6e16083f68db3 0x146436ec53709e9 0x1b860b382248dbf 0x49e09181270439))) (q (q (w 0x144a371c303065d 0xae415446e58a3e 0x13d2373c2df05c2 0x14dc28746738ce6) (w 0x103c16083f48a6f 0x1bae0ab86e98826 0xa9a376c26705bd 0x1bbe1a883550576)) (q (w 0x1bc62ef81330c41 0xf1c379c6dd0a51 0x144429684a28deb 0x10fc343850e8947) (w 0x143e22581e7083a 0x10d2343c1fb0481 0x19cc1e546f78a32 0x1bee357851a8df3)))) (q (q (q (w 0x1bf6115818f0301 0x120437fc52508a9 0x5a4380c11f0002 0xb54209470382c2) (w 0x1c1e294843e8e0b 0x81a288c52d0a21 0xf1a251c41d0946 0x115400047098512)) (q (w 0x13d41e5445588ae 0x13d6357850488af 0x107a22bc46b08ad 0x85c3474505884a) (w 0x1c2e0c681828d1f 0x6da386c52d0925 0x6e2385c1b90e16 0x1c2e38581170232))) (q (q (w 0x1c3e09181250481 0x1c462ff81670ba9 0x822379c6f30799 0xd5c21f47138266) (w 0xfdc17782588e2b 0xcb418682c505b2 0x89a196c35506a6 0x4cc0d6471783ce)) (q (w 0x11a623484b68e33 0xe4a25bc425087d 0x12b42944393823a 0x11c02483d6895b) (w 0x1c761ec843c8e37 0xf5c1e881910659 0x1bda196c393053e 0xeac21a46f78756)))))) (q (q (q (q (q (w 0x1c861f383d28e3f 0x15ba391c1790369 0xf9c2244725842e 0x1ca60f384208e4f) (w 0xd521b2c36506cd 0xd421b3c0d9061e 0x142c27d472b81b2 0x6d2259c4b30e5b)) (q (w 0x6d2397c18f0326 0x7f421441498292 0x79c11147318892 0xf2c25982248e67) (w 0x14b427b44b382ce 0x18f41c6864e8e6b 0x144c28f84f88e6f 0x13da289c41b079a))) (q (q (w 0x149426744f78e1a 0x187a386c4bd099f 0xd7434c4739884a 0x1cee1c283890d33) (w 0x1bf239ec2f10705 0x1c7a37ec22b0232 0xf6c220473f8896 0x1d0e1ed84028e83)) (q (w 0x962274c51f09d1 0xd7c1a6451f86be 0x1d1e13282d88e8b 0x10023a4c2bb06a1) (w 0xf0e0d383a30786 0x10342088153077d 0x1d3619c82588e97 0xbc4208474f866e)))) (q (q (q (w 0x1d4e13b82588ea3 0xd143aac74f065d 0xd7428f47578576 0x125427583c28a3f) (w 0x11ac23184650a06 0x82425084a5094e 0x4cc22582170756 0x1bd422043c38386)) (q (w 0x1cb41e544638896 0x1a92235c53108cb 0x66c36d44a185da 0x14c62b2800e894b) (w 0x91a2b2c1bb048d 0x1bfc25e46a583f6 0x1c0225ec2510002 0xdca0f2c1df03ca))) (q (q (w 0x96236dc2330462 0xafc1c246f585f6 0x1a5c08f46ff8712 0x64e0c982468d2f) (w 0x1d661c3827b0709 0x88a190c3210891 0xa412c475b88d2 0x1d7614f82d88053)) (q (w 0x17043afc05d0a99 0x1d263a483548ec3 0xe1a3b1c52d08ed 0x10ca3b2c10d05f2) (w 0x109429ac44d0a6a 0x1da635d85388ecf 0x12f23b5c44d067a 0x892145c28b051e))))) (q (q (q (q (w 0x124153428f8d26 0x3e23b6c351069a 0xc023b7c2070d52 0x9541c183850212) (w 0xb141fa477184ae 0x1dd60ec840e8ee7 0x13523bbc3db078d 0x14f422644d58ec6)) (q (w 0x13ac3b1c50b0a7b 0x1bd617b86f489d7 0xa343bcc0c70681 0x10340cb87728ef7) (w 0x142c26b477d8826 0xa341e6833d09f6 0x1dfe06280f489f7 0x1e062a181010ac1))) (q (q (w 0x23c04580190059 0x22e0a481b88033 0x526024804105b9 0x11f6226847d01ed) (w 0x136420d84df0a29 0x1e0e1f683d08a2b 0x113c2e883e70bad 0x19e407a478588a6)) (q (w 0x14e629c844c8f0f 0x14ae29587898a5a 0x160a3c5c6790cb9 0x14ac21d478d846a) (w 0x130626082508a57 0xe823c7c155048d 0x1e462e883ab09d6 0xf5a3c9c2e30705)))) (q (q (q (w 0x159a3cac3f70322 0x15023cbc5c1042e 0x1e66226822708d2 0x1504255c4bb0955) (w 0xb6225dc44d040e 0x1422010c2dd0042 0x1d8e1ff85098ec6 0x82a3cdc2f10041)) (q (w 0xcc41c1479d8956 0xb1416083828f3f 0x19ae33584348f43 0x10ea3d1c3ab0741) (w 0x12ba27ac3ff09ea 0x1e2611284af8f12 0x170a3a2c29b0e89 0x170e06980c70f1a))) (q (q (w 0x1324285847b01ed 0x142e38682508993 0x174226cc4df09b1 0x1e442e644df8cda) (w 0x137e26f85cc8e1b 0xf4c1e8804b0549 0x12be25782228f1b 0x1da62268769067d)) (q (w 0x1e461c3831f0711 0x31c3d2c05f01ed 0x1ea602f854a8f4f 0x5fa0f8c11b03e1) (w 0x4640c1417f8232 0x60608c81808307 0x5b209ec1170279 0x114c330416d8222))))))) (q (q (q (q (q (q (w 0xede1cb83b68cc3 0xa4a131c24904c5 0x92c14842938496 0x5be088816e8523) (w 0x7b21dcc3970771 0x44c0f541ed8226 0x4e6087813883d7 0xc2a184c24d0611)) (q (w 0x4440b5430b849a 0x986124826082d7 0xe421c7c115071d 0xddc32e4115822a) (w 0x197622986648723 0x1c0a332c36b0ee1 0x92c14547038222 0x117622e80008517))) (q (q (w 0x222fc45f0001 0x116c000445988b2 0x116e240811e8003 0x47a240c483023d) (w 0x121c08f4483890a 0x94625f8250823f 0x11ca226c5410899 0x149427044738a5a)) (q (w 0x11662938458890b 0x942240c5270901 0x145c24142518a4e 0x628080008907) (w 0x124222ec4dd08b9 0x12e422f44878972 0x45e08b800e88bf 0x3a08ec11d001d)))) (q (q (q (w 0x46c00741198232 0x486090800e8237 0x3a248c5ad001d 0x16cc00744b98b6e) (w 0x13762c0800e897f 0x3a270c5bb001d 0x1c094400f8a92 0x2e0058128800f)) (q (w 0xe3a006c00d0251 0x93c08a4129849e 0x4a61ca8128822b 0xb6208ac3950229) (w 0xefc209438f84b6 0xe561fa81970246 0x32c11145018e96 0x2c003811a8a2f))) (q (q (w 0x149e1bb85c88a4b 0x1bf2296c28d0ed5 0x1c1a2a0c0090142 0x142420145498cc6) (w 0x127e22e849e8a13 0x1dea2c0c3f10e95 0xaa22d6c67709b2 0xaa616f82d9008a)) (q (w 0x1034209819707e9 0xfce0cd83f2832f 0xb8c17f87a90599 0x16de1ac877a8b67) (w 0xdbc17c8109070d 0x34003859a8b77 0x1324166476b8016 0x170e2e1805f0993))))) (q (q (q (q (w 0x170a3b8c2170a69 0xb9426445c3820a 0x15c07b44c980be 0x14261ed85088f53) (w 0x1c1a3d5c2b90699 0x1de42e444d389a6 0x134c1bb83d10512 0xe4c1b58583094a)) (q (w 0xb8c27a83db0b9e 0x17441ab835d0b92 0xeac12c83690bae 0x175c2e984250ba2) (w 0x134e2e6825906d2 0x14aa383c3070515 0x10943c687ad87b2 0xdd41c985d30baa))) (q (q (w 0x1ebe2e482f10b8e 0xd5c3d785ad0b9d 0xda42eb836b0b06 0x134c17885c706ea) (w 0x9641ae85c90baa 0x1704056878689a7 0x1ec62b380c70f5f 0x1e441bb858301fa)) (q (w 0x9641ae85c906d6 0x106419f44d389a6 0x10fa3d9c43f0a2e 0xf641e844198832) (w 0x1ede0c883f68f6b 0x160a3cac79507a1 0xe1407e810b0f62 0xf641ff47b189a6)))) (q (q (q (w 0x1eee00f81168f73 0x1ec63d8833704b1 0x11f23dec3e70f19 0x160c063847d80be) (w 0x1dda3dfc0fd0216 0x10941c686610dbe 0x91c0dd807e8cc3 0x159a03fc20d0176)) (q (w 0x134c1c280fd0f5e 0x9641868351017e 0x842cd40bb89a6 0x17220a4c34b0292) (w 0x1e9205dc7b10176 0xbfc2a585b30d82 0x137e21284de8697 0x2ee12c83370175))) (q (q (w 0x1c02052c22d0149 0xf1c02c812f07be 0x12ac36e80f10412 0x14640f481e108fe) (w 0x108c21884a30a46 0xe3400880a5064a 0x1e5c06e80b50756 0x29c04e85cd0b82)) (q (w 0x17142e5810b0eaa 0x12414480fd0b32 0x17441a682d3017e 0xe0c179854b0e7a) (w 0xd44363866f0b9e 0xc342e98527070a 0x96405d83370a4e 0x1a5a052c5d509a6)))))) (q (q (q (q (q (w 0x101205dc3e507c6 0x10b412383258376 0x140c28c8435041a 0x11221f1c519085e) (w 0x2fc1a943e587e6 0xa241a6442d8512 0x134e14f8794886b 0x166e1ac80cb0f65)) (q (w 0x11fc2d9c7a70a95 0x160c07e844d021a 0x171c05286ff0216 0x145419e46978b92) (w 0x159c3b885c08a2b 0x17542e984250662 0xe1c16087308dbf 0x95c36f85d706da))) (q (q (w 0xf4236fc697014a 0x142c18547558576 0x142e22f84c48617 0x1cc4190c31f0641) (w 0x10fe357843e8ee3 0x10ea2a4c4250a91 0x954398479587b6 0x9e413a840c8f4f)) (q (w 0x104413e840e8f5f 0x1ece0ed84128f63 0xabe15982af0595 0xa9a159c2390ed5) (w 0xa6c1e842a7857a 0x76c123476b87d2 0xa4a083c1070f83 0xa4e16782cb006a)))) (q (q (q (w 0xd44114818f02fd 0x1e5621287948f87 0xf4c398831d0f85 0x7c23e1c3e70e4e) (w 0x1f1e11587c583f2 0x1f2613d82810d05 0xe1a3e5c2810819 0x28c2a047cd8dea)) (q (w 0x1f3419b83848a83 0xbec17b80a48f9f 0xce434547d18706 0xd7c3e847d38dbe) (w 0x1d9a3e8c0a50d2e 0x17542eb85d30f2e 0x1e5e16487d10662 0x17c29f80ad0b81))) (q (q (w 0x4342b3854b0b83 0x1e5c19c868b01fa 0xe1419884de8f2f 0x1e9421682cc8fa3) (w 0x119c3e880fd00be 0x174c2ea86770996 0x1e5c2e882e50bae 0x17243df86de885b)) (q (w 0xb243b2854b085a 0xdf434b4797814a 0x2943cb835f0dbe 0x31c2e446978592) (w 0x160c2a587a5085a 0x1d6407e810b021a 0x1c5434b867708ce 0x175421285390d5e))))) (q (q (q (q (w 0x1cc2216c5d70ba6 0xe1c05282c104ae 0x1ee43c646978eb2 0x14f42d686d90b9e) (w 0x17341c982e30756 0xce43e983890ba2 0xdc41b085830b92 0x1a5c1ab869d06da)) (q (w 0x16b62ea842d0592 0x119c08687a50a95 0xaf41a98677017e 0x16b407e842d0e62) (w 0xfc4398469784ae 0x160c08685b28dbf 0x172433b84670216 0x16b407e80a50d2e))) (q (q (w 0x3f42e085668b67 0xe0c17e854b0b5a 0x1e322d9c5b30672 0x1a5e1f385c18726) (w 0xc1418380ab0515 0x31c19f834101ea 0x3f42cc85cb0ace 0x172433b846709b2)) (q (w 0xdc41b0826b0b06 0x16b42d983570d3a 0xb32055c5d3085a 0xb143db428b8d82) (w 0xf4219fc3d107ae 0xafc32b442d87d2 0xfa42064599863e 0xa6e14d87828b5b)))) (q (q (q (w 0x16ce29d86e50835 0x172e1ff82890f69 0x195e12a82570149 0x1c1a3acc39307a1) (w 0x1bd42d64707860a 0x1e0e05680f48b5b 0x1e5e16282bd0699 0xe3a3dac2bf04b1)) (q (w 0xc64337438f8512 0x17341c683a08f6f 0x1ea23dcc2d904b6 0xfb439847a9817e) (w 0x10c16e43ed84b2 0x1ede18f87b68f7f 0x522216c2970859 0x94426141498142))) (q (q (w 0xace11e82b284a3 0x4be1d8812f0745 0x10321d8c1ff0861 0xbbc3a347d1857a) (w 0x1f2419082588fa7 0x99415447d587ce 0xe5615e83948faf 0x1d2a3e8c7d1032d)) (q (w 0x12740f54395872a 0x127612b86de83d7 0xa5434f81490699 0x1a7e08583868293) (w 0x2ac2e386570942 0x1bde33186f68dbf 0xdbc3ecc74f0711 0x171c32b84a10dbe)))))))) (q (q (q (q (q (q (q (w 0xc4419746df8156 0x1f6e3618005003a 0x42c36f47dd84ca 0x17543a584de8dbf) (w 0x2ac2e386570942 0xaf43a544df8662 0x10943d684de8fbf 0x17241ac83390baa)) (q (w 0x137e36f85830bae 0xf442e787950ba9 0xd642e885390d5e 0x1e842c185d70b92) (w 0x1b7c1b982bb0726 0x195c25084df0706 0x1ee23d6c0ab0b8e 0xea43ac85cf09d6))) (q (q (w 0xaec3d087ad081a 0x137c1c186df06e6 0x2ac2e386570942 0xd3c33c87a889bf) (w 0xb6416e80fd064e 0x1d3c1af8295070e 0x2ac2e386570942 0x29c29f434f89be)) (q (w 0xb7c16c875700ae 0x171c32b84a104ca 0xd7c05280fd0156 0x12841a783830712) (w 0x137c05585c70cae 0x1a741f6434f8ba6 0x195c26fc33907db 0xe3438644eb869e)))) (q (q (q (w 0x128416f825b0b9a 0x15c05585c70cae 0x42c2c180c701ee 0x128434e838701fa) (w 0xd3c05585c70cae 0x17362ea844d08fe 0x94c33cc2770551 0x128427585cf0b9a)) (q (w 0x172405585c70cae 0x1a7424e44eb8ba6 0x1b7e1a780a50b9b 0x94c13b87c90551) (w 0x128427586df0e1b 0xd3c05585c70cae 0x19dc26c877889d7 0x172413282d90512))) (q (q (w 0xdc42c1869d06ae 0x195c25084eb0706 0x13ae1a780ab0b8e 0xe0c0a4c1490e9d) (w 0x12841a784eb06c2 0x2ae05585c70cae 0xace20981d90565 0x175c1a7c44f0ba9)) (q (w 0x2b43b744eb8156 0x174422985d48caf 0x10423acc0ab0dbf 0x1d3c1f88779848a) (w 0xacc140869d070e 0x173c3c287788567 0x1e9423b86bb0ef6 0xd5c2c1854b018e))))) (q (q (q (q (w 0xe0c07e810b021a 0x17242ea82b30712 0x1d6427580ab0b8e 0x160c14685c28567) (w 0x159c3ea823f0b9e 0x152c17b82e30b8e 0x132c27e454b85fe 0x173c3c285c08b87)) (q (w 0x160c063834b051a 0xe1407e85d50216 0x1bd417b83690a96 0x172427587590566) (w 0x822159c0ab0b8e 0xb14206434b8956 0x12743a7454b84b2 0x175422985d109d6))) (q (q (w 0xbc4386869d0156 0x2ac2ea84530ba2 0xb7a2c1c4eb0566 0x1a741b482650fba) (w 0x160c34d810d0706 0x1b7a2c1c2b309d6 0xacc055858305e2 0x96418c876c8567)) (q (w 0x1d6a2c1c3f107ce 0x160c3b845c183ce 0x114c2e8833906c2 0x2ac1a785d70baa) (w 0xbc40a4434f8566 0x114c2eb85d106c2 0x2ac1a785d5089e 0xd8427541498566)))) (q (q (q (w 0xd3e0a482b30706 0x1db41a682a30f85 0x1bd417b830d0726 0x114c2eb85d106c2) (w 0x2ac1a785d5089e 0xd8439e434f8566 0x113c22985d70ba2 0xacc0a4834f0baa)) (q (w 0x5e411540ab8156 0xecc1da80ba8293 0x33c068845c8177 0xdbc1b582588567) (w 0x7e60fc822a869f 0x1c006800b0b3d 0x13ae03681b6876b 0x160e045813d0371))) (q (q (w 0x171e1a980a10699 0xf5c1e982bd0549 0x173e17983868b93 0xb7416f82bb0ea5) (w 0x175e07f85848bab 0x1b7e11d82370769 0x23c0ac82850031 0x1d4e0a7813c8033)) (q (w 0x14e074819900a5 0x3a6063837701ed 0xb7a0ccc31d0851 0xd42037c26700de) (w 0x19cc202442986ca 0x27c08d4759879a 0xd4c18d87b4813f 0x10c208dc27506aa)))))) (q (q (q (q (q (w 0x5dc3e342758a3a 0x46408b81b886ab 0x1de616283f68eb7 0xb723c2c25b074d) (w 0xf5a08dc2e10236 0xe3420d47a9853e 0x1ed60e1854e8f5b 0x946124825104c1)) (q (w 0x69a288c511083d 0x79c10241a78936 0x1bee37d84308f73 0x1f7621287c3896e) (w 0xd4a3f0c19b07ed 0x9e416f47e386ae 0x882177c2ef032e 0xdac25047e583be))) (q (q (w 0x13c38047e78712 0xe3420e404d809a 0xf4c15e83d6809f 0x1ac02e8550857b) (w 0x1fa636380aa8e03 0x10123f5c0ad0a7d 0x125c0d642e585ca 0x1fb6035853e892f)) (q (w 0x1622356c1330d59 0x16423f7c5f1018a 0xf4a3f8c5fb018a 0x11441ff47f387d6) (w 0xaf43f083d28feb 0x5ac22e848e8fc3 0x2c00384b882d7 0x7240e280068973)))) (q (q (q (w 0x2c00385a28fef 0x46408b81b28b47 0x1eea08bc00b000e 0x1eee0da81b30082) (w 0x45a2d1c00d0b45 0xc6c1884117801a 0xeac13a4347868e 0x52c0d942758a5e)) (q (w 0xfbc1e947f982a2 0xfac36947fb82e6 0x1ffe37a84128ffb 0x4f2400c3e7081d) (w 0x109431348038296 0x201e0f8822a900b 0x152404c38d0bc5 0x216042808d0586))) (q (q (w 0x7140e4822d0019 0x17260bc85c88587 0x45a405c17907ad 0x2036117822d0ff2) (w 0xdce129825506e5 0x203e0d981790dd1 0x962275c13b09d5 0x1fca408c2f905fa)) (q (w 0x114421e481382e6 0x6dc0218182902b 0x52c09187f9102f 0xeac200415182a2) (w 0x7f60fe87268803 0x37240cc0570369 0x1bd41c1481b8092 0x207e1468340903b))))) (q (q (q (q (w 0x1d8e22883db0ec5 0xb72410c1670791 0x19a429e4823853e 0x66c3694669871a) (w 0x95412b8300904b 0x209e14686468603 0x10e0db80430365 0x20a617882ff0e01)) (q (w 0x20ae0a9814f036d 0x1e0a177c25305dd 0x121c263478381fe 0x7640ea83b4890f) (w 0x20be0628584905b 0x74e0e981d70769 0x1282418c3630ce1 0x1772419c387066e))) (q (q (w 0x2841a3483580d6 0xd1e22887428143 0x12da292c00d0a49 0x11443a044b7889e) (w 0x1d0e1ba877a8e83 0x16da3bdc3790f49 0xddc33e45b786ea 0x1c3613d870c8cfb)) (q (w 0x1752185c24d0615 0x4440b545d5863e 0x1e9609187fc82d7 0x1d9a336c4530cd9) (w 0xdd427d4767889e 0x13d622884f489f7 0x2ea264c3790991 0x2e403f40bb872e)))) (q (q (q (w 0x2e622983e280ff 0x17521f1c4530f29 0x241aa45d58b32 0x14b61ba852c86ab) (w 0x37234bc2530d2d 0x15aa3cac003000a 0xe8a3fec5d9015a 0x943a94837871a)) (q (w 0x20ee11c81169073 0x6cc02181910305 0xefc12983f4907b 0x210602387ba907f) (w 0x210e31f83ab0ca5 0xf4c1e8804b02fd 0xf4c15e83f682ff 0x18ec1d5864e87ef))) (q (q (w 0x1d6e006875a908b 0x7140e487f70016 0x2c00684e0908f 0xa341e64849800e) (w 0x213604e80de9097 0x3ce079828d0515 0x152016c2850059 0x8b408b4285858e)) (q (w 0xb541e8428b845e 0xdbc3a742c78822 0x2c006811c909f 0x10943244851800e) (w 0x10942f548538c9a 0x10c242bc5e910ab 0x20fc37448598756 0x15262278548907f))))))) (q (q (q (q (q (q (w 0x1d4242dc2f10825 0x3643dd475183b2 0x21760f382068f77 0x12da041c08300f1) (w 0x15ac115815d0de6 0x15a42be84250a1e 0xd24150801d013e 0xb6416f82890eae)) (q (w 0xe341b0857f06ae 0x1d742bb85750af6 0xd7c1ae825904ca 0x1bce1bb85708a1f) (w 0x1a64379450f8a1e 0xde42b7450f8a1e 0x14c2287c50f0eaf 0x14c6003800b001a))) (q (q (w 0x217e00680070231 0x218630a81330bb9 0x19f4431c0c50b15 0xe34310486581ee) (w 0x218e069886290cf 0x1792434c15d0365 0x6d2435c5d902ce 0x60e001801f0306)) (q (w 0x15d2436c0c70b0d 0x3a437c133015a 0x1c248400f8016 0x12e2248c00b001a) (w 0x85c2bd44b9801a 0x69e0d3844c90e3 0x21ce2f581330c79 0x1e0a43ac2f50825)))) (q (q (q (w 0x4cc31b4877818a 0x21e60d5867f0bca 0x6da410c3db1041 0xa8c1eb413b8276) (w 0x138e271812890f7 0x171a43ec72d0791 0xa7c010487f853e 0x1e6e14f879a8043)) (q (w 0xe22440c2ff0821 0xdac408488385e6 0xd021b5c389070a 0x19c21e2c441078a) (w 0x3ea442c3630216 0x1152349c2250d26 0x1bd420848878162 0x222e3d883649113))) (q (q (w 0x542446c01f0ea5 0x2162447c1571002 0x1a44399489188a6 0xe9c13883b89127) (w 0xb1412c43b98746 0x21d244ac4110dae 0x2bc443489783b6 0x4c409681e4910f)) (q (w 0x1a1a44cc15f02ca 0x18c22e4687824e 0xf9c208406380ce 0x227608685ce9137) (w 0x19c244ac31f1129 0x1a741c2467186e2 0x223e0e6888e913f 0x103a450c4f30771))))) (q (q (q (q (w 0xeec12c48a382ae 0x164c2128596914b 0x7b624f81ec914f 0x127e07c867b0359) (w 0x4ac0d181b70155 0x7b20d1c1bb00ae 0xb6a0f6c1130132 0x1cc045467b84b6)) (q (w 0x22ae03a81b89153 0x3e2456c05d0a89 0x2c42f48af80d6 0x3400580de90bf) (w 0x12c1e782a69163 0x16440638624854f 0x217c458822a9167 0x22de23380e8916b))) (q (q (w 0x37e001800501bd 0x3a45ac5251169 0x1762007c007001a 0x1c4432248b981a6) (w 0x2ce23780b28e23 0x11be30b83db0c31 0x2c003800d09b9 0x1c00684be89bb)) (q (w 0x66c37444bf8016 0xf6c27a48bb881e 0x54c0c6885e917b 0x636099883682a7) (w 0x132614680c70991 0x18dc32088590c89 0x17ec0b38640917f 0x230e03585f09183)))) (q (q (q (w 0x1dea3dac7b50bf5 0x224c23b477b818a 0x20be41785d89127 0x23162a780c50a89) (w 0x153a463c7ef0f0d 0x11bc30f48c980ba 0x3dc26a881e88df 0x231e3f688c689ab)) (q (w 0xe4c0bfc3e702fd 0x1d9c32448cb847a 0x59c32348cd8c9a 0x233432548cf8c02) (w 0x161c06385f2919b 0x1904429804e91a3 0xe442c548538c92 0x4641eb48d38efe))) (q (q (w 0x1a0634081a891ab 0xa12016c1590059 0x114c200419d833a 0x10060898898850b) (w 0x792264c1010991 0xde43f641e58226 0x11f61bc847c8fdb 0x14221bac375103d)) (q (w 0x214c31c450988a2 0xd5c3c9481f8c96 0x23040e185568f27 0xd7437a485382ce) (w 0x19ac3b388429133 0x151608185449183 0x165c02e810101d1 0x165a074c55f0c56)))))) (q (q (q (q (q (w 0x3fc2c848d781fe 0x8bc116884891b3 0x1dfe07f877e91b7 0x15163c080ff0a89) (w 0x1e0633b846710c9 0x1a7434d84a10cf1 0xa1233cc36906c2 0xd841c3428587b6)) (q (w 0xf6c235874091bb 0x11ae32886490c86 0x7aa37cc6f9068d 0x230442241eb8002) (w 0x5e41fb48c18cd6 0x20fc36948df845e 0x10f41ac88a6907f 0x201621e88050882))) (q (q (w 0x15e2453c8c11199 0x209441f48c191b2 0x942412c1d10e1e 0x157200bc3a3002e) (w 0x70c2aa42518206 0x31c07948cd8c72 0x1316262826081e7 0x23662bd80ff0b25)) (q (w 0x12da470c0ff0af9 0x57411048e386b2 0x205e40b81b291cb 0x1c2a285c50b04c1) (w 0xb1c04148e78256 0x4641fb40839136 0xfde171867a858f 0x19ee14f833f0b8d)))) (q (q (q (w 0x23a62f8878b0c21 0x1efa0bdc17b10f5 0x160412c47bf8096 0xb6412987de8b03) (w 0xbac2c047df8552 0x111c44542eb84ae 0x222e16a82a490f7 0x1842475c38d1095)) (q (w 0x46a476c37706f2 0x175444148ef853e 0x23c608685d5913a 0x1e5234fc3630d3d) (w 0xde430a48f381ca 0x23de1bc861891eb 0x18aa47cc3770c41 0xde42d348fb86ee))) (q (q (w 0x23f61bc861e8b4f 0x18922d4c3770b51 0x14a440a48ff86ee 0xe341ed87770dba) (w 0x24061bb8626902b 0x240e47f88f90cc2 0x154a482c3770c45 0xfcc398490786ee)) (q (w 0xfce1b0876d061a 0xae1de802b050d 0xe34484c3790c35 0xffc28186dd0eee) (w 0x185a485c44b07b6 0xc0c3d6490d86f2 0xa24281834d0a6e 0xeac212890b07fe))))) (q (q (q (q (w 0x242448683db0896 0xe3e1c7865c9217 0x112c1e3867307fd 0x23fc0e189068cbb) (w 0xcdc19c85808ce7 0x1402483c2f10b03 0x1f7c132874b058a 0xa7406d8352921f)) (q (w 0x2446187872a853b 0x1542489c3790be1 0xa8c1a6491586f2 0xb043b842a38eda) (w 0xde42ee49178e9e 0xc0c1ca834c86f3 0x10cc28c85370f5a 0x112c24e88fd084a))) (q (q (w 0x85c3a783390662 0xde436783830eae 0x127647a8909121a 0x1db23d6c1790fd1) (w 0x1e841f947ab8f56 0x85c3ab43f38e62 0x10d4330491986f2 0x1274198832911ee)) (q (w 0x23d436789090706 0x1bd447b4435921a 0xb8c3d5890b061a 0x10d647a86cf086a) (w 0x1d3c3b883290f2d 0xc3437a83f2893b 0x23f424e83830f56 0xca43a243f3886a)))) (q (q (q (w 0x27419743298e9e 0x23ca21ac2690b4e 0x56c003449d843e 0x6c116824302b7) (w 0x29c355401b804a 0x20a4099801b065e 0xfac1e787bb0d8e 0x3f41bc84070816)) (q (w 0x1d5a00dc0bf1232 0x12543468209015a 0x1b1c41481330e32 0x6c1e9815d02f2) (w 0xbec21a849d1226 0x24641c188f506f2 0xa8c1a68351070a 0x43448a401b8e8a))) (q (q (w 0x244c0bc86c70386 0xf641e9815d0e2e 0x11a436c83ff080a 0xeac21885230a42) (w 0xd4405f801b11ee 0xb8c47a83790896 0x10941c289190706 0x244c3d683d28037)) (q (w 0x10140f383d90386 0x14dc36c850507fe 0xeac21885190a42 0x1bd440888f7122a) (w 0x109400d8303061a 0xb8c47a83790896 0x23ca00dc9190706 0xbec39084350452))))))))) (q (q (q (q (q (q (q (q (w 0xfae2e0850c879f 0xf64398810d0601 0xe1422583eb07fe 0x244a1f5c38305c6) (w 0x23dc1d583eb0466 0xd4415180bf079e 0xe141c188f506f2 0xca400d88fd0536)) (q (w 0xfcc1c989090d9e 0x9140ad85a68537 0x1fa40bd82390486 0x244c3dc812b0266) (w 0xffc28682330956 0x9fc1ec83ef0756 0xfb439888f704fa 0xa6c187830d0dea))) (q (q (w 0xb8c48c801b11fa 0xfcc1948383070a 0xde41c986cf11ea 0x1d3a00dc44b1212) (w 0xc9c16c415b852a 0xe0c00d815b069a 0x27408580dc84fb 0x215c40a85e284ff)) (q (w 0x179c2f285ed0bd2 0x4cc02e86aa852b 0x402c80f08537 0xc2427f84d108fe) (w 0x6e40ae8513079a 0x128c0f4829b0ba2 0x15e42ac838d042e 0x18e432085b10c12)))) (q (q (q (w 0xd1c23a80f08003 0xa8e2aa88cd00ba 0x6dc0ae81bb0df1 0xf6c15180a50372) (w 0x1972151c44b0c6e 0xc92193c3db071a 0x29429081b70db2 0x155c10b829b0862)) (q (w 0xa8c1d583270aee 0x128214dc4250896 0x109414d80010626 0xbb417982f105c6) (w 0x6ec3ac400185d2 0x2940dc81b702ba 0x157c1c683ab0786 0x191c31f857f0c9a))) (q (q (w 0xbc4171844b0002 0x617482ed05e6 0x6e4281815d08ad 0xf0c1ed80a507fe) (w 0x15ec42286430ca2 0x4324863b0ab6 0x2d40088023052a 0xbcc17882e30896)) (q (w 0x605382e905da 0x1740dd81b70149 0x11fc28180f1068e 0x15743bb84ff0dba) (w 0x192c32986450e6e 0x27405a80010046 0xb54169832f014e 0xd441a680bf0512))))) (q (q (q (q (w 0xbb4179833b0896 0x3f417182e90e9e 0x600d827d05e2 0x4011c30d0941) (w 0x19ba000c01b04fa 0x41c240238046 0x9f401182e90e9e 0x8cc13f40018036)) (q (w 0xb4c19786c9070a 0xc341a88917069a 0x6c13e80010942 0x6e294843c8003) (w 0x1d2a011c3770bbd 0x10cc28d86af0e3a 0xcc419c86f3042e 0x8c476844b0e7a))) (q (q (w 0x448086cb084a 0x23b41c78902813b 0x23e41c688ff084a 0x1b2c04e879f1202) (w 0x13a04ec001120a 0x14dc28e83a30762 0xffc281850709ce 0xf6c47c83ab071a)) (q (w 0x27417182f111fe 0x8c476844b120a 0x448086cb084a 0x29614b874e813b) (w 0xce43a583e90e9d 0xcac16c427d8e7a 0xa6e476827f814a 0xe0a151c3770be5)))) (q (q (q (w 0x447d809d0536 0x8c10b86f28537 0x4ac3dc82a28627 0xb541e98179036e) (w 0x6ec339852707a2 0x1b641ff840507b2 0x10c429185210956 0xe4c011844b0626)) (q (w 0xb8c17988f90756 0x240447d8425013a 0xa6c17888ff0d96 0x120204ec00111da) (w 0x724261800d03e6 0x10141368261038a 0xf7c0ae81b30376 0xf1c1e685a90732))) (q (q (w 0xb7c144829900ea 0x96c29382a905b2 0x4bc0958133026e 0x1b6432a83a30f46) (w 0x146429084e70dba 0x241c47f873f0756 0xcc418988f9071a 0xb24480844b0706)) (q (w 0x241404e802311da 0xa8a0f9c0010d96 0x13c0f382998466 0x108c21885190a6e) (w 0xc4c011844b07ca 0x2404482809d05d2 0x23fc36588f90756 0x447681f305e2)))))) (q (q (q (q (q (w 0xe0c19b84de83e7 0xa8c0f382208537 0xffc286823308d2 0xf441eb83d902ba) (w 0xb8c01189010896 0x1b2c47c83ab0726 0x7cc14d82f111fe 0xaa600088ed013a)) (q (w 0xa8c39980ef10b9 0x143411984ab08d2 0x112c22483d907fe 0x23e41d580231202) (w 0xbc447f86cb0626 0x2740f9829b05c6 0x149a192c00111da 0xa8c09981bb0e46))) (q (q (w 0x1b6442e8209080a 0x148c29080a70956 0x108c18e8431065e 0xaa416a82d3064a) (w 0x1b2c18988f90756 0xb8c01189010896 0x245c17888ff0942 0x23b404e81f30536)) (q (w 0x246436740018002 0x7ce0868700813b 0x744208429b8356 0x10ec09983d90fd2) (w 0x146c27386af0746 0x1df41d484310a32 0xde400083570896 0x9d41f142a991fa)))) (q (q (q (w 0x23d41c682a911ee 0x23f41ab844b084a 0x1b3c000890d06c2 0xa6a13ac09d1212) (w 0xf6421d85330936 0x112c209840d0376 0xd2a14dc00106ae 0x10c41978523014e)) (q (w 0x4cc14d83a904f2 0xaa61c483790896 0x146a16ac1d10825 0xb541d48431087e) (w 0xd5c22582a90fd2 0x1fa2154c4250002 0xe6c1d4829b05aa 0x14dc28e841b0862))) (q (q (w 0xf6421d85290a5e 0xaa4181834507a2 0xd7412c83570896 0x10941af874f0712) (w 0xa6e000836111fa 0xde409981f30359 0x2174077871683e7 0x7cc3f481791226)) (q (w 0x10ec1ec83d302ba 0x126c25584690d5e 0xeac21885230a36 0xe4c47a829b11ee) (w 0x24241ab844b084a 0x9d41b088fd06f2 0xd7c3a78389013a 0x1b1204ec6cf0002))))) (q (q (q (q (w 0x3be1be83390656 0x1dc0e8828b1049 0xeec00e81f3821a 0xd1415087d1065e) (w 0x9943e9875d05be 0xe24000836306c2 0x41ae835f04b2 0xa5410b850e84eb)) (q (w 0x96413282d90512 0xd7c1b084d306ba 0xd7407782750726 0x7ca077c09d0002) (w 0xd8c1b0877d0776 0x9d61ed846283e7 0xcbc00e81f30c96 0xa241a282a10e6e))) (q (q (w 0x1d7416c82df0c8a 0xe24329825904ca 0xd841ab80ef0e9a 0x274000835d06be) (w 0xcac0ad82d881df 0x7cc000429b813a 0x41ae835f04b2 0xb7c00e875d0712)) (q (w 0xa6c1328345065e 0xd7c12c87d30542 0x7ce04e800106ba 0xf2c1c683db0c71) (w 0x1b7428e88bf079a 0x12dc21285290a5e 0x5340d9815d08d6 0x11aa154c1c90896)))) (q (q (q (w 0x53c0d9815d0fba 0x112c15482870752 0x4dc28542a98392 0x3c410487a30186) (w 0x13e423f84ab09d2 0x8ac12040f189fe 0xe3407883cd02ba 0x183c31f864d0b2e)) (q (w 0xaa432886470b7a 0x1dc01581250246 0xd8c1b08357021a 0x9ac1c480fd0002) (w 0xb2405a809100ae 0xa241ae835f04b2 0x27c05380010692 0xb6415082df003a))) (q (q (w 0xd141978289052a 0xd7412c826505b2 0xd84077839309a6 0xd7c14d809d03e6) (w 0xe3413a401d8002 0x194c31e864b0c8a 0xb64144801d0c9e 0x7cc269825904ca)) (q (w 0xd841ab809d0726 0x76000835d06be 0xeac28782170f85 0x23dc36788f5084a) (w 0x24241bc88fd0dea 0xd741b083570896 0x434c8001003a 0x1e1416c401d803a))))))) (q (q (q (q (q (q (w 0x1ddc20e828903fe 0x14a427386dd0a6e 0xf6c1c6844b0876 0x2461a282da8057) (w 0x23b400082f1121d 0x99434e409d803a 0x4178809d0fbe 0x1bea04ec01d11da)) (q (w 0x112c21283e30056 0x8c476800106ae 0x1f5a015c3ab003a 0xac47d869d06da) (w 0x7448288ed0002 0x23ec21288bc8057 0xb8c174837f0cf2 0x27447f83ab0056))) (q (q (w 0x23b40008357120a 0x7447c89010d96 0xea412284128057 0x10ec297851d0862) (w 0x1d2c47d83d9084a 0x41ab844b0d3a 0x1d3c342831305e2 0x744768393085a)) (q (w 0x40858372813b 0x23b43a78685013f 0x2043ed40b5803a 0x2d444d8721035e) (w 0x27412a826505be 0xbc4216874f0d0a 0x741c9890111da 0x109418987c28103)))) (q (q (q (w 0xd5c225869d11f6 0x7447f83ab0002 0xce404f8388813b 0x1ee414c409f803a) (w 0x12ac00e80230266 0x107c05386e2816b 0x7401181e710ba 0x3c622383d281df)) (q (w 0x3bc151812582f2 0x12ac29b80b50a4e 0x112c21885230a32 0x41d5801d1202) (w 0x6ac086867281df 0x217209bc4a70d46 0x884258868d015a 0x428780f102ba))) (q (q (w 0xc4c01181e7013e 0xe4c0158081013a 0x7447c86cb1202 0x812078c01d0546) (w 0x13b41d18417026e 0x740118133016a 0x2d40928526816b 0x15c04f80ef01e2)) (q (w 0x9941c482df0626 0x23b4000809d0672 0x23fc1d583931202 0x1b2c47c802b0102) (w 0x5e4293409d803a 0x217410482a30266 0x85c21885230956 0xcbc1e980a70a1e))))) (q (q (q (q (w 0x109427a82d307b2 0x1a6c18d88fb067e 0xb8c1bf837b0942 0x20447f83ab013a) (w 0x24041c988f90056 0x23b400083570896 0x600e86cb0046 0x7608e8121058d)) (q (w 0x21c046819500a9 0x179437085d88047 0x2060bb85828057 0xf42043c687048d) (w 0x1ad4399409d8582 0x4331409f90ba 0x114c227864c816b 0x3c641e841081df))) (q (q (w 0x48622784510c95 0x1e2c29f805f0aa5 0x49600088e90002 0x125a09bc0010ced) (w 0x1d2a0cac0010266 0xe220f9c2bf058a 0x3bc32941ff85fa 0x9d614687768483)) (q (w 0xa5600086a701e9 0x190214cc3e70f61 0x189214dc64508a6 0x7fa151c62908a6) (w 0x114c31c41ff821a 0xce434e42a98c7a 0x4860908240857f 0x16542f580c70f05)))) (q (q (q (w 0x652120c0010afa 0x4cc2a642c180d6 0x2b43f642c78aaa 0xb6600084d485a7) (w 0x42ee87eb0add 0xc4e0bb811885b7 0xc6e31c81330bcd 0xb0631c82c10bcd)) (q (w 0x22ba192c0010a75 0xc9e05680010d4e 0x145a19dc0010ed1 0x3d21a2c8e3095a) (w 0x407c40f58002 0x3de00080f681f3 0xd0207dc00101f5 0x419e43418002))) (q (q (w 0xd0e0008342867b 0xb3a166c0010599 0x416542cf8002 0xb4600082d08597) (w 0x1b421a3c0010a7d 0x43b7434b8002 0xdde000876686e7 0x14d21bcc0010975)) (q (w 0x4226438f8002 0xec600085388733 0x14521e1c0010a79 0x414943cf8002) (w 0xf9600087988527 0x166a1f5c0010f0d 0x415743ef8002 0x2ae00080aa855f)))))) (q (q (q (q (q (w 0x19a21f9c0010ec5 0x42d9441f8002 0x10b6000866c8847 0x14aa219c0010f05) (w 0x443244358002 0x112e0008548887f 0x21da226c001095d 0x41e244578002)) (q (w 0x118e0008508878b 0x69a235c0010d25 0x435641a78002 0x68e00081a288eb) (w 0x195a240c0010f11 0x434044958002 0x127600088a6892f 0x3ca251c0010ded))) (q (q (w 0x424f40f38002 0x129e0008780893f 0x1dfa256c00111a5 0x433544af8002) (w 0x12ee00088c68963 0x22ba268c0010f15 0x22dc09b40018002 0x137e0da80aa89ab)) (q (w 0x4f2273c1b70155 0x1e3209ec1b5003e 0x6d2276c2f7080e 0x21b227ac1b3111a) (w 0x3e227cc0f50722 0x13fe0d4849908ce 0x141622882330ca1 0xe22283c05f01f1)))) (q (q (q (w 0x1b041674509912a 0x143606280f68a17 0x12f227fc05d09fd 0x12e204dc3170136) (w 0x75c25c431782ae 0x11fc1cc450f848e 0xdaa28ac0fb0a27 0x3f41b5c5bb0e9e)) (q (w 0x145c081855a8a2f 0xec228bc8d90af6 0x24420451b8d5e 0x14860bc808a8a3b) (w 0x222a291c16707c9 0x9dc3ae45278572 0x70c32d427784f6 0x14ae12985cc84f7))) (q (q (w 0xa92297c38d0c89 0x11fc07b45338576 0x2fc16684cd0a6b 0x1c3ad44cd8512) (w 0x142c283400b8016 0xfc0ce450b80be 0x6ca01fc2dd0112 0x6e40554089827a)) (q (w 0x676345889e827b 0x14de1f883e70ed9 0x14e6004804b100d 0x14ee1b086970d39) (w 0x10a61a684cd0851 0x1a241c182e30599 0x3dc16c847b06ae 0x17407b42d9851a))))) (q (q (q (q (w 0x17dc23a85d8899b 0x2fc1f5453d90f2 0x12b427c85f28a7f 0xf4415c878c895b) (w 0xa44243816c89f3 0xa4628d843c82db 0x10ca243c5110761 0x1a541a04511818e)) (q (w 0x166e34483c28a93 0x91a2d3c2f50821 0x16a60bc81d1101a 0x1d022d8c3d90ee9) (w 0x11941e1451b8a36 0x16ce39683c288cb 0x16ee1ed84510521 0x14d22dec0a303e1))) (q (q (w 0x5e4390453580ae 0xa4622782908b83 0x3da232c28d08c9 0x74405545cd8a26) (w 0x183e14482cc8ba3 0x1e2320c06108e9 0x10a232ac1b50a3a 0x4141c987bd00be)) (q (w 0x17742a68727063a 0xbfc17b86bf04b2 0x226c14c875105c6 0x17b411f858507ce) (w 0x177a32bc5690bce 0x1db4062805f05b2 0x112407e83810332 0x1afc2ee82470a9a)))) (q (q (q (w 0x1d440ab82ff05ee 0x8fc2c2840f0822 0x195c2f282330bb2 0x8e4416823d076a) (w 0x114c22785e70bda 0x17c16c465b8bd6 0x434209854d0702 0x20f4123814f01fa)) (q (w 0x32c25980ab111e 0x176411f8585051a 0x1bd2259c3d90bca 0x12cc2ef876d061a) (w 0xfc422382330bba 0x8f41da86570cb6 0x179c2f68239105a 0x12ce2f58453089e))) (q (q (w 0xfc4259874f0705 0x196c22384530bce 0x12ce2f5844f0bda 0x111c259874f0e79) (w 0x179c2f6865b07e2 0xfc62f58453089e 0x1612195c32b0fbd 0x434085854d0ef6)) (q (w 0x214c3da44b381fa 0x178a32bc1ab035a 0x196e2f584530e3e 0xdfc34e837d050d) (w 0xd3440d8350850f 0xdf61198120869b 0x1dca2d9c5b30799 0xe6232ec19b088e)))))))) (q (q (q (q (q (q (q (w 0x79c1f246618f3a 0x150c10b855c87cb 0x1740e184748cc7 0x19ae227864e8cd3) (w 0x152336c4570af5 0xf6046808f007a 0x23606282330bf9 0x2406c85410ddd)) (q (w 0x7540ec84b8811f 0x134605684d081b3 0x149a337c05d092d 0x1ac1684527808a) (w 0x19de02e834a8ce7 0x149233cc5991129 0x5e41e94525838e 0x19f6289867c8d03))) (q (q (w 0x1a1e08681cf048d 0x9c6136827107fd 0xb7a012c0250dcd 0x212215cc2e10572) (w 0x8e411e84bf08a6 0x16fe22785be897f 0x19ac32846939092 0x19be062866e8cd7)) (q (w 0x23741c3870d0d39 0x187234ac2f10d36 0x8f441d46ab889e 0x8b42df88da8d5b) (w 0x1ad645287fe8b7f 0x1a022d6c2570b59 0x8cc2df419b8336 0x9f6178827c8b7f)))) (q (q (q (w 0x14e20f9c25303e5 0x93404d40498092 0x14e622788048137 0x10a2077c0ef0939) (w 0x114c251442986ca 0x128e17884ec893b 0x4ea1bdc37b122d 0x13dc0d644ed80ea)) (q (w 0x42c1c244f78796 0x1b060c886d28d7f 0x17fa362c3bb0829 0x1fc42298595018a) (w 0x157422985588d8f 0xc643ea876c8d93 0xbde46e87cd05ee 0xc66314844f0c55))) (q (q (w 0x1b2e2af844f0ab9 0x18062ff844f0c01 0x1b3e2ca84530b21 0x1b462fd84530bfd) (w 0x103236cc10d0f81 0xfa427c841102a6 0x2b42ef4153857a 0x34c2f8440d8ae2)) (q (w 0xa3c21f46118c22 0x85c314428f90c6 0x5ce0b980888dbb 0x10fe21f88d101ed) (w 0x1e2370c0ad093d 0x18aa371c0050012 0x2b41f546f3904e 0x1be605683468def))))) (q (q (q (q (w 0x82c10481f503d9 0x1ac05680f88df7 0xc2e18a830a8e1b 0xb320a9c1530f79) (w 0x73429245c38b86 0x149617887be839b 0x1d2c38bc3390705 0x4ac099813c8e33)) (q (w 0xc7c2cc854a827b 0x117403480f8863f 0x152e06180c1110e 0x17921a2c1e70689) (w 0x179c2c2854d0992 0x166614682cc8993 0x14ca38fc3db0fe9 0x218c4684045808a))) (q (q (w 0x155c080858e8a67 0x75c014803c8e67 0xf60b384808053 0x2aa39fc8b90bbd) (w 0x16b43a747459056 0x5e00b83a08b5b 0x1d362b082170b09 0xf1a3abc3290705)) (q (w 0xe8a156c2ad056a 0x17da0a0c1470282 0x17920a3c5f9071a 0x9dc12c42b59012) (w 0x15c24a42778f6e 0x1d6e1c983d68eb3 0x1ef2247c48f02dd 0x12f23aac3e70eaa)))) (q (q (q (w 0xc14425803704be 0xb44156826d060e 0x1664296838d06ea 0xf0c3968689051a) (w 0xb3212fc13709b2 0xea432c426d8b96 0xefc1408684855b 0xa143214281877a)) (q (w 0xa1631d864f0ca2 0x20600180730101 0x1632000c8870001 0x114c05a851910b2) (w 0xc162ca874d084a 0x19fc33a806309c5 0x654094430782ce 0x116c08f848500c6))) (q (q (w 0x208418381bf0382 0x113c2ca412982ce 0xef6056857c860f 0x45a1c8c0ad0721) (w 0x91c352822f02ae 0x138e36084f4897b 0xc9a084c10906d5 0x22643ec436b842e)) (q (w 0x11d431d45998f9e 0x70c02e85e90a0a 0x196610b864e8b97 0x7742f4857b092a) (w 0x174c07e855b00ba 0x83424a857a8cff 0x172c32480d9048e 0x19fc28b805d0bd2)))))) (q (q (q (q (q (w 0x7bc0ee85d30ab6 0x143e117850e81b3 0x15ec46c87590109 0x12e40eb81550462) (w 0x143c11785e9041a 0x240f780d9021a 0x4342ad40d983ba 0x3f42f4849500ba)) (q (w 0x36606c87c482ab 0x17a224ac1010999 0x13fa287c57b0df2 0x141428745cb8386) (w 0x164a282c5170c92 0xe6423f85110462 0x143e313857b0bd2 0x110233fc4530c9d))) (q (q (w 0xf6c02486af0fc6 0x8b432186fd0762 0x8cc328853f11de 0x192406c867f0a1e) (w 0x186c2f480ad00ae 0x174c282806b0a2e 0xb4c2f440498af6 0x1ad2169c5170af6)) (q (w 0xb4c30d450583b2 0xcb437e42d38ba6 0x8cc11582d30a4a 0x126287804901b2) (w 0x15ec07f86f70bd1 0x12405f82310b26 0x124119866a8093 0xa54200828e8093)))) (q (q (q (w 0x34c0aa805d015a 0x43408582170ab6 0x18c430586950af6 0x145c31385fd0bd2) (w 0xa3a06cc64f0cd6 0x186c28b816700d6 0x17f4335823f01b2 0x364465864281b3)) (q (w 0x366024866b0ba6 0x3640aac67f0c91 0x145c268857a81b3 0x1242fe80d90bd2) (w 0x4cc31d40d98c4e 0xb4c1b5864e85a7 0x174c2bd85170bd2 0x59c16981ac8a1f))) (q (q (w 0xb4e02e85e90c86 0x208c32f83930f51 0xdca292c2f10f36 0x9ec0d584010cb2) (w 0x1a8c318860b0386 0x145c02e80f908f6 0x14943244373815a 0x11ec35182d306e6)) (q (w 0x174c056805d01f2 0x145c02485fd0bd2 0x1f406c850f0c36 0x19443f2812880fb) (w 0x3140668593047e 0xfac351872d0d22 0x2b433f83c30762 0x18c430585b50c92))))) (q (q (q (q (w 0x190c0b385170bd2 0x19ac1b0889c819b 0x41c11b83168253 0x23bc11d80cd112e) (w 0x115c05f80570b26 0x145c2f480f501f2 0x156c09480ad0a26 0x17f42f485d300fa)) (q (w 0x143c30d80d90092 0x14241c340498af6 0xfac04b834280fb 0x33609b84d9019e) (w 0xe6423f866d0bd1 0x33e2fe85930cd6 0x61c018805102d9 0x1aec07182250682))) (q (q (w 0x1c9a018c4730d22 0x114c240405190f6 0x9140da864f02ba 0x192402485fd017e) (w 0x39411c80ce81b3 0x20ac122880081c7 0x1fec07184b901b2 0x39406780490726)) (q (w 0x6bc3ca808281b3 0x36438d83e70e42 0x20e07283930092 0x205a06cc10b019d) (w 0xd42071c123029e 0x12e444782470106 0xc741b281fd047a 0xa6412c804900a2)))) (q (q (q (w 0x6dc09586fa80a3 0xd1c02b803300b6 0xc9434680490c16 0xb8402586e68067) (w 0x6dc41c82de8097 0x1c12083c4130107 0x1c8c405801f0ea6 0x1a2c1a741298d66)) (q (w 0x118c11c865082db 0x7240e286490972 0x190c02481bb03a2 0x314019418785c6) (w 0x372122c51707d6 0xa242e383530a3a 0x17c07982cd0c4e 0x11ec34485170092))) (q (q (w 0x164c2bd85fd095e 0x186c178815481e7 0x914335823301e6 0x164c2bd855b015a) (w 0x190c085810d06fe 0x1922079c18705c6 0x223c198864f093a 0x1a7411984b9070a)) (q (w 0x834352863b047a 0x22ea12cc049048e 0x193c25880ef0752 0x19ac123820d0662) (w 0x103c25e80ce81df 0xd3c32e87410c92 0x14a4077838506ae 0x964328866b016a))))))) (q (q (q (q (q (q (w 0x61c321804901e6 0xefc11980e281df 0x156c05682450cd6 0x42c08685930af6) (w 0x7442098679070e 0x1dca079c0ef0092 0x64407983830d3a 0x744209841109ea)) (q (w 0x146a079c0ef0092 0xd5c34e86510cd6 0x61e07986490c86 0x91428181bb0509) (w 0x3cc324866b016a 0x145c04683ea8323 0x164c05681910cfe 0x434085857b0ab6))) (q (q (w 0x61c1c380f30c92 0x138c41f408d81de 0x1bd40e881970d6a 0x912077c25504a6) (w 0x42c2ad8593015a 0x1274198838903fe 0x6ec046863b042e 0x2d4281864f050a)) (q (w 0x15ec02480ef0c92 0x21141f940f3811a 0x3bc32480f305c6 0x23432180490ca2) (w 0x14b4064830a81df 0xdfc31380b906ea 0x164c3d3835706c2 0xffc1ec83dd047e)))) (q (q (q (w 0x192430d864f108a 0x18c417182fb05da 0x140c046826b0c86 0x3bc09b84d9016a) (w 0x164c28886268173 0x3262bd837106c2 0x32404680b90e2d 0x2e61cc847f01de)) (q (w 0xd0430d82890e8d 0x31c23b86bb0e86 0x74436b40c98a22 0x193c229864901df) (w 0x1c5a079c0490712 0x164c32180c906ae 0x1c5a064c57b0216 0x3cc064862706c2))) (q (q (w 0xbec0aa40c98cd6 0x2e404680c901e7 0x140c265826c811b 0xb8c1c980b5026e) (w 0xbb430d82fb0c92 0x192431d83ab01e6 0x186c02f864f05f6 0x2e617e855b05da)) (q (w 0xe4c02488df01b1 0x2e605c808c8193 0x322079c1dd0291 0xfaa0aac08d0466) (w 0x31433f80ad0a2e 0x17f4085857b0b26 0x14ea0aac64902aa 0x6bc13c881d05be))))) (q (q (q (q (w 0x226c39086830f92 0x1414044418784aa 0x5e412a825303a2 0xe4c0aa818701b2) (w 0x55605c8049011a 0x55402480ef0d15 0xcc410b849c81df 0x192432783890af6)) (q (w 0x18ec05c815501de 0xd3c46f80ce8173 0x1241c983850d3a 0x115c2fe40cf87f2) (w 0x42c119857b0b26 0x2e404680cf0192 0xe64198847f07f2 0x32631d8453093a))) (q (q (w 0x87c05680330865 0x3642bd85930ab6 0x74428b810b021a 0xce1cc847f0092) (w 0x16a4043834f0f9d 0x74404680b90066 0x14425140338092 0x170444d88010a56)) (q (w 0x12602481d10726 0x1924024866b0065 0x193c438808d0192 0x12620484f48067) (w 0x141a019c0330bd1 0x9fc2b740518206 0x9c41ec8730811b 0x15fc00b87a30d3a)))) (q (q (q (w 0x109421385030cce 0xeac21680b50786 0xce4198857308a6 0x15f419b874f0556) (w 0x109414840178066 0xbac3a5857f07b2 0x5c2bc40b98afa 0x15d4019838d0172)) (q (w 0x15bc250874f0672 0x12840468577066e 0x10b200bc3370ade 0xcc1f6857f084a) (w 0xcdc19c83310afa 0xfa438c408d8aea 0x2342bc86f503e6 0x16ea046c3370e9e))) (q (q (w 0x8cc2bf40b9884a 0xcc421684250193 0x15d4019857d0af2 0xf7c0b183c8819f) (w 0x1e8c12e84c108c2 0x7dc0a084270e5a 0x12c421683c309d2 0xe34067856b064a)) (q (w 0x15e422983ab0066 0xcc42b9856d0ac6 0x2342bb874f0556 0x2362be8575002e) (w 0xcdc04686f50b01 0x7443208566819f 0x105206cc5690376 0xea42a180d90e3a)))))) (q (q (q (q (q (w 0x14a4106842f0db2 0xcc405a838f0a32 0x23437a8575002e 0x33c2bf844f066e) (w 0x109401940178afa 0x33c2bf8017011b 0x2342be40178afa 0x5a4000845a819f)) (q (w 0x11d40ca80fd037a 0x158c06c8061048e 0x150c2b485730ada 0x1c5439e40018db2) (w 0x5c2b380010ade 0x14a41cc847f019e 0x15dc2bf844f016a 0x15f410882150aea))) (q (q (w 0x3da000c20d0ad2 0x116c08f82db0a96 0xf641f080570ea2 0x10f42b080fd1056) (w 0x8c412381171176 0x8bc00081d1045a 0x158c10682150422 0x11fc06785730ada)) (q (w 0x15a405a85290732 0x15f42bb857f089e 0x3660e888ba8003 0x8b421e85b10a61) (w 0x421883a9045e 0x113c05a85190a52 0x62bf80cf0afa 0x109405a83d90035)))) (q (q (q (w 0x113c1c980330d02 0xa243ad401b8afe 0x1840ca82cd02ba 0x15bc17182ff0a86) (w 0x1a2400b827d0706 0xbc427c40618786 0x19d40dd84111132 0x10ec1ec83d302ba)) (q (w 0x126c294806106ae 0x113c1c98399016a 0x159c2b4857d0afe 0x15fc046857d0036) (w 0x62ba80010afa 0x15bc2b0877b0a85 0x1cf435f80fd021a 0x11fc2948715070a))) (q (q (w 0x113c00b8399016a 0x42b5857d0afe 0x62be857f011a 0xf1c27e84d90e85) (w 0x15841ab87af07b2 0xcc2ba838d06e2 0x1a7434b8577051a 0x20741b085710ade)) (q (w 0x4f200dc001002e 0x199c1d1810d0dc6 0x14b426b842b02ba 0xc4419e83cf09f6) (w 0xa34019838d0606 0x434283854280c3 0x1d0c07e84db08fe 0x6c030832f014e))))) (q (q (q (w 0x6742b786970aee 0x15c434e83570aea 0x20741b8856106c2 0x15a42be8001002e) (w 0x159c06384968037 0x61c02b815d0376 0xb7c1f383d30532 0x158400d82650fbe)) (q (w 0x1a741b083710ae2 0x67407e86f5103a 0x6e1c980170002 0x34c2b082350ad5) (w 0x1ef42bb82d9018e 0xe4c0ce80fd0ae2 0xbfc2a1805f04ae 0xda439e856f0706))) (q (q (w 0x18600b80010036 0x17c030830d0851 0xb8c12a819d01fa 0xbfc2a1873d0ade) (w 0x400d83690706 0xe3413a4001802e 0x1c7c3c983e28037 0x2d428185290192)) (q (w 0xcc22980170aee 0x15e42be85750756 0x19a42b340618002 0x15d4030823311be) (w 0x15f422985690726 0x30c0010af2 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1974296),(3,98967590600839),(5,810744151738220686),(6,98967590600851),(7,810742502202146832),(11,1777688),(12,8597119583838905966732),(13,896306371617738378730550288463),(14,9298240006262598221958),(16,1058466322915647623),(17,515044717463179285298995609736),(18,70730204160208885702017159),(20,524949448326667491403189420177),(21,11585609222860608757786),(22,15637487750),(24,567608602161276519391558844322060475514897),(25,114),(30,576519580135317530),(31,586846450401634976841080094856),(33,96768768655499),(34,995415378242396303),(36,1085497817961980074),(37,8634058125027579355278),(38,16616688715103144019930474951534026758),(39,13651113095330943262770),(40,1288072925815160849),(41,544755278406032920444406988938),(48,12549554193),(49,14942159963120948363279),(55,114363102011527),(62,132505111232672),(63,673487741355767225429839192078),(64,113812004266123),(65,8597119600882410184846),(66,435806883542358030672054009992),(67,1135009372491219100),(68,96768768688296),(69,96218677321870),(71,8634062628076712738963),(72,66801232157986431163744398),(77,2028471242300489109506482273075206),(78,1058470171273437386),(79,4243016880121228509206),(80,14832787611),(82,129207180583115),(85,1425454),(89,14462490561363849658374),(90,3383424),(92,563016481593237611),(93,2535600816102142132265419658395682),(102,576510785048805395),(108,1135039612953886895),(111,119857237680263),(113,8634125667475641458857),(116,86447494243329625943932975),(120,72846414644858892733243558),(121,1058448728514576435),(122,157232310468630),(123,157232310468622),(124,157232310435854),(125,157231907782670),(131,8892267506061763010702),(132,1286289),(138,194621209395299),(139,810744701695393960),(140,94018043199622),(141,986402131404865678),(142,124804368777350),(143,14905419600110310195234),(144,16913399937),(146,539804123670973337397513945110),(147,1515693),(148,72846451619423379055313071),(151,13208413748962376736809),(155,3506304),(156,10846928735012546469894),(157,792729753027199111),(160,1612345298024603689),(163,1053944575104409658),(164,1058448728716075162),(168,1053944579802652841),(169,76473450479738995181469876),(173,120411087560907),(181,163425616307353245215308726278),(182,1085489020727984285),(183,10994736881380184383498),(185,1058442681200779432),(189,1058470171944280203),(191,76473450479738993033724076),(192,1053937981860438154),(193,70729023428980979902242951),(198,108203104088588605979025455),(201,12349448352),(202,4722830383870988599310),(204,16443400372),(205,1058470169796796589),(206,139104395919520),(209,3288653839),(211,576487143736950822),(230,1085466478256726191),(233,98967925956662),(242,2028404386284037923462673126735878),(245,1338782651207984607975840436797446),(246,282270278373146871828672757766),(248,12081062034),(252,102816485294234),(254,1139543212648267957),(255,14497161361),(288,157240632737883),(296,79172890533913),(303,174243681686432774924282416076835116040206),(304,1468216364308684806),(305,1468229558448218118),(315,1058466323519627468),(317,1360149213027319825),(318,132506923532495),(320,128106997547168),(323,9335097457919906816136),(325,102816149790888),(327,8043483010117646155790),(329,827043686533867342118183862342),(330,2066283055127843782678),(333,131957099864170),(334,990912328303599755),(337,131956026122330),(339,130305953980587),(340,16107184230),(342,1612416773058781282),(343,1504253408134668358),(345,14942272563556993163270),(346,128650578780214),(348,113813212414094),(350,129207784546474),(351,16980353241),(352,8855013677710841339946),(353,102816216899731),(355,79167991635984),(357,1504246261309063238),(358,1504246261309063182),(359,1504246261309030414),(360,1504245711217672206),(362,132506722107567),(364,65285942272292748225888270),(370,111225898279992691517685777),(375,9298244509316563935374),(379,76473450412181152413106336),(384,1080981022584717456),(386,702630269064978460),(387,85770565034012),(388,1522266157712302098),(393,842269349062525062),(396,138553095888986),(397,131948911910951),(399,1085495068377948360),(400,139104060383445),(402,3440768),(403,23878351220449002249256985),(404,15772377305),(405,8892384605702140330191),(406,1135036313412165786),(413,576511335945879578),(415,9298240006267967611082),(418,37783396492986988307603485),(419,70370891841550),(421,1771099121151471960078),(422,8117553796211801292946),(423,14832697501),(426,102816082509963),(435,120410080764051),(437,36572920876629999223046169),(442,12765628834750780792858),(443,563016481593032760),(444,576491542320398358),(445,16980320465),(446,16107659393),(456,10551947470167238508569),(457,227),(458,9298244509316631060680),(460,3539072),(472,3408000),(474,98967590600758),(475,13282160193960348811304),(476,891425031574052344718489354278),(478,8053514263),(481,3473536),(482,7708172342585058639872490431930394),(498,4722884429266077171738),(501,70370891874326),(503,7708172398800220013494626989596701),(504,1056822),(507,932356183070220359),(518,14630469655),(524,114852675792885822756905011),(527,4722884455657577693222),(529,576524531696156754),(534,544999334170386520),(538,576529479565672540),(543,10552519497145680920590),(549,68727597850716),(550,70372704010266),(554,14351864145614343323654),(555,1288061932712206361),(556,14499438098204019736582),(557,14315123789751604543522),(558,14942159955973048975366),(559,15089733908562725388294),(560,15089887040847405711394),(562,4722852930459380867114),(563,3514655),(564,3547451),(565,265735469504053262),(567,9298240005716868702286),(570,4722830383871055749134),(574,576504185160417297),(575,3547423),(577,14647165183078376472610),(578,3187043),(579,576524531696025650),(580,990912328437547147),(583,14905446625006609326090),(584,98967590600806),(586,1288055333897584657),(589,3547439),(590,544997684231733304),(591,1734183115005916004366),(592,14228791503),(594,138554573168849),(595,8043483048051938164750),(597,3547447),(598,10552519497145680920598),(600,576527279736946744),(601,1288118009416081462),(603,1711436585998639196),(605,62266542601580736218923030),(606,1049441529327116448),(607,139104328417409),(610,1837511533753065478),(612,72544182955744959367077942),(613,3514703),(614,1288055334098911249),(615,3187027),(616,4722776342875020197913),(617,76171182131347190535807180),(618,576510782230208526),(620,3514715),(622,810742502202245148),(623,96768432914478),(624,80273610948728),(627,96768164479022),(628,3449191),(629,792729753027223687),(630,932341891634372743),(634,128104917229738),(635,32644945066118975328665614),(639,1771099123350495215633),(640,9298244509316631068872),(643,1288072926284922897),(645,2951834874649145163793),(646,1288061931168702478),(648,1288079524898250777),(649,2351232),(650,70370489188366),(655,14832853192),(656,1058448728514699406),(657,4722848400468722704410),(659,119860794843279),(661,16980517069),(663,1053908291220725859),(664,98967590600728),(665,119859250954267),(666,238053864243226),(667,76473450488742895968469198),(668,114857251004273410274435180),(670,91282533294870901417173006),(672,1053958323832209555),(674,10470162465),(676,1715922041670549530),(690,12349341745),(705,96218677100678),(716,132505849659552),(717,2744448),(719,80273610948662),(721,837768498281513018),(723,1085497266461343889),(724,1085496715363344544),(726,132506923630809),(729,576519582752784426),(731,12765709907790410670109),(734,14161445043),(735,102815881298049),(737,1634850650502807566),(739,120960977551507),(740,71032730812578761746538634),(741,4169175852932736925713),(742,70370891874318),(743,120960171901073),(744,16174686254),(746,113810192081038),(747,85765531115545),(768,138550948405306),(775,1504313881341321230),(776,981897980947316763),(810,62266173752290751940788358),(811,747788327911460538984306098190),(813,1693415588204314678),(814,15906717917),(816,576490992228941846),(817,79168662855696),(818,1080982672120594589),(819,3481959),(823,17833426938439130822189073),(824,1139531112986681498),(825,1504245711217672239),(826,11142297321521979711530),(827,1771099121151471960081),(828,132505983983792),(829,76171182131347190535807123),(830,576510784042172430),(832,1062978719843836079),(834,132505648357536),(835,12349464721),(836,3481935),(837,132505648308384),(838,3449143),(839,15532703475857474396182),(840,3416379),(841,1135006073687965825),(842,139104395845792),(844,121510733422799),(845,139102718124192),(846,16980353224),(847,14698545309),(848,139102919065754),(849,3481903),(850,12148146336),(851,1292563883072208918),(852,2547999),(853,113258355728462),(854,139100033507496),(855,3416445),(856,14315123807345938333762),(858,1085484072120484009),(859,2176963526167573512214),(860,139104395960529),(862,114363102470286),(863,14765719709),(865,7674777888649368436870),(866,8892393607402762928297),(867,1080966175620341787),(868,131951060066320),(869,138548129832976),(870,13208413754460270542886),(871,131951865372700),(872,131953878638650),(873,132506990280872),(874,102265051201563),(876,16174743697),(877,995415378645057723),(878,981834200615673881),(879,11275575350),(880,16624464202816157068238862),(881,113259563843727),(882,3449203),(883,8634058125027579117706),(884,9298244509318241452204),(885,76171219020309195453202601),(886,114363101986951),(887,8634062630277010899082),(888,119852807610407),(889,9298212975317508284491),(890,16174973137),(894,8633918497494601515146),(895,14497194144),(896,113259361722383),(897,2170465435547780508135207559380998),(899,2332724719933924086383570313297926),(900,1630414672786972770),(901,8633913992245169733770),(902,10551893424772149936153),(903,138550948733084),(904,1053944579064004651),(905,11437445227251558113302),(909,129207784136843),(913,1058448728581857422),(914,927808048926761015),(915,1139544862318485724),(916,13651108582383788974135),(917,990912328639144083),(918,3481963),(919,11745468558),(920,139104060408020),(921,1053928084376207393),(922,3416427),(923,8053940323),(924,9298086821201158496334),(925,120411020452000),(926,132505916866767),(927,119859250118683),(930,128104447197230),(931,114363102478537),(932,120410617782426),(935,1777868),(936,132506990534825),(938,76473450479738995382894798),(939,129207382008016),(941,15772237994),(942,1058466322915647686),(943,79168461463567),(944,95667175735311),(946,14765629585),(949,1085496717980950733),(953,1135037413930541228),(955,13356005721448725102666),(956,1135039063399309484),(958,9298244509318241820880),(966,8707921672962785788108),(967,96768365953161),(968,14295892128),(973,1085496717511090311),(976,15906570445),(977,13208413754460270772294),(978,132506923172013),(980,1058470171944542378),(985,132506722107537),(989,8080516174183870578843),(990,76473450479738995181469900),(991,114363102224523),(994,1466514),(995,102815746965650),(997,1085497267132694729),(998,132505916833952),(999,16175038624),(1000,9298244509318241714379),(1003,8634058125577939419337),(1004,13960315040),(1008,1135039063265132714),(1011,995414278797525149),(1014,576504186167099414),(1015,927843788289327131),(1017,1085496717980573866),(1019,98967926202503),(1020,101716571013289),(1022,12482723863),(1023,132506722140336),(1024,1139543212648366256),(1025,12416508038),(1031,623994626140594960057253593254),(1032,14228791441),(1033,1085496717980590253),(1035,8633913992795529773222),(1036,96768768688143),(1039,13651725653608265285682),(1041,1058466322915647630),(1045,128104850071694),(1046,132503232192566),(1047,102265050808347),(1048,120407261946010),(1049,120960843374752),(1050,113253321924623),(1051,13208386729564038815782),(1054,8744810635517526139046),(1055,9298244509314483323048),(1057,138546787524713),(1059,98967926202510),(1061,13355924648408021327914),(1062,981870491076845706),(1063,14832836765),(1064,124806650757288),(1066,68727329415222),(1069,132506722099376),(1070,11437499272096421175318),(1071,98967590625448),(1072,113254932537383),(1073,119857236893723),(1075,981847947866824794),(1076,96768768655403),(1077,1053944571010342955),(1079,30239724199959),(1081,8053448743),(1082,1085495067438088337),(1086,1914089222441812010),(1087,1058466873409659027),(1088,132506990280849),(1089,118761148645521),(1090,14698127514),(1091,14351864157160289263626),(1092,132506990575792),(1095,9335137971074227364009),(1096,13872496542763753201720),(1097,1292596318933803034),(1099,132506722099345),(1100,132505984000209),(1101,1139543212648169648),(1102,14765645969),(1103,139102718066848),(1104,1010267275345448851108805279782),(1105,1085497264984948905),(1108,932341341543014539),(1109,932341341542989959),(1110,702640709861343247),(1112,8043591158639566749851),(1113,1080983767806246939),(1114,8043622688235273388188),(1117,1135039612953886896),(1120,131951865233441),(1121,927843781712404495),(1122,837755302261776400),(1124,837748699420811279),(1125,1139543212647989422),(1127,9298212957725321977899),(1130,8670987639219748421766),(1131,1134992876326101017),(1133,12550733944),(1135,9298240006267967332527),(1136,8053334045),(1138,172634801659954),(1139,8633913992243559088167),(1141,109412029908202684592807978),(1143,1058466322848104590),(1144,13892722830),(1155,139104395927759),(1160,120960977428627)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2523493,get4 s2523493 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2523493 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a742bf844b0065 0x4340ff838506ae 0x1842a1408d802e 0x1132030c57d011a) (w 0xd142bf408d88a2 0xe1428f869d0ae2 0xc04332810d0ac2 0x15a4000801704aa)) (q (w 0x31e2be80610ad6 0x15fc2b883450ac1 0xbb434d8699069e 0x15f4030856b0ad2) (w 0x32600b83850066 0x8840a588690155 0x1a942a1821d0386 0x3240638811048e))) (q (q (w 0x15a41cc846903ce 0x2d428184050376 0xeac030856b0066 0x15f4229857505c6) (w 0x222063c0010af2 0xf9402b815d0116 0x70c062850d0156 0x42c08685610a86)) (q (w 0x10140dd80c701fa 0x2d41cc850308fe 0xb8c2ba83ab0066 0x15e422980610ad6) (w 0x31e2b4857d0002 0x143434e80570d79 0xe64046847f0afe 0x15a42be845303ce)))) (q (q (q (w 0x158406280fd0706 0x1842b583890216 0x42bc8017018e 0x11f42b7408d8066) (w 0x15842a180c5011a 0xe2407e810b021a 0x15ac2be8453018e 0x5c000857900c2)) (q (w 0x153402f85dc802f 0x18942e58552811b 0xd1c06288c8818f 0x3261a388ad07d6) (w 0x3f42c786710c45 0x3e405f80c501a6 0x1a5414d40cf81f6 0x17430b8557021a))) (q (q (w 0x1aa406740ef80d6 0x179407780ad10ba 0x67415f87ce819f 0x179410b80ce81df) (w 0x1a5417b819c819f 0x33c01940fb86c2 0x1c4422788cf0aee 0x1912067c19f0bf2)) (q (w 0x8cc09ec647089e 0x3bc36840cf819e 0x55611980cf02ce 0xb1420881d90b7d) (w 0x8bc3a786f50f9e 0x58e0aa83370242 0x16fa0c3c6ab0c3d 0x228c1234191845e))))) (q (q (q (q (w 0x1bfc1fa819103b2 0x58e0b18155045e 0x4c40f481e10e05 0x6461048207025a) (w 0x18040aa81630241 0x556067816702aa 0x17aa030c0ad00c1 0x1b420b1c5e708a6)) (q (w 0x65e067816706fa 0x11e434681910065 0x1c4402e821701f2 0x17bc086856b0a9e) (w 0x33c0b3819f0bea 0x18fa0c8c15501fa 0x4cc1198873089e 0x11e434681910412))) (q (q (w 0x55407e805d01f2 0x18f41c683b883e7 0x13a41fc803310e6 0x3f402e80f908f2) (w 0x13cc0cb821702aa 0x33c0b0820f08c2 0x65e08881f30426 0x18cc22782330c69)) (q (w 0x15f20cbc191032e 0x8cc0f9c57f089e 0x1b2a0cbc191032e 0x6440cb8233021a) (w 0xfc4030815582aa 0xfc40aa80ad0ad6 0x17aa030c0cf02ce 0x2b4067c5ed089e)))) (q (q (q (w 0x3f40f986cb09fe 0x59e056801682ab 0x17620c8c1010cdd 0xa20cbc4b30466) (w 0xa6408838706da 0x1b44080c101051d 0xd420fbc6c90d9e 0xc1c2cb421386c2)) (q (w 0x87409386ea8443 0x174370412783f6 0x7cc06786cb0266 0x49c123423581fa) (w 0x9160308235024f 0x94e31f844f0c79 0x4340934245848a 0xbc416e4127848a))) (q (q (w 0xa043be8386848b 0xe34019425585e2 0x1f2c1c442579096 0x1f3c44c851f0ee6) (w 0x9540c382570632 0x94c33a84930e6a 0x1840dd815503b2 0x49c0ed81d5019e)) (q (w 0xd843eb4127827a 0x556093836d0d3a 0x1c040568861093d 0x6740ff80fd04ab) (w 0x95e2b785dd0d3a 0x6ec0ed81910aa1 0x95c11985f10cf2 0xdc403081550b12)))))) (q (q (q (q (q (w 0x15ba0aac1270d72 0x3bc07e810d04aa 0x3be09380610bba 0x55407789070e79) (w 0x224c07a40ef824e 0x6462e183ca82ab 0x95624c8467087d 0x31423580ad0a61)) (q (w 0x13742d183b500d6 0x8cc11f823d0472 0x95e077812700c2 0x197434e86f50d89) (w 0x49c12b81d906d2 0x13dc09985f684b3 0x17642f988c3051a 0x3bc16480610bf2))) (q (q (w 0xe1c07e828e84bb 0x9b6399828e84d7 0xa342a981010b15 0xb8c17f826d0322) (w 0x18412e806b04d6 0xf6411f823301de 0x40609382590892 0x40422281d91111)) (q (w 0x17e20c8c12704ae 0x1bc4299828f05b2 0x67407e8255035a 0x111403581910642) (w 0x8cc07780610202 0x65a080c127047e 0x126423380010e1a 0x11aa0c8c0fd035a)))) (q (q (q (w 0x405685f70daa 0x1ac0c883f10266 0x8cc11f810101f6 0x609380ef00c2) (w 0x6a416381c30635 0x1a8415140ef835a 0x5a080c0bf0196 0x89c25a846708ae)) (q (w 0x1b440f380610d8e 0x436781630066 0x4090823f0466 0x1860f182228003) (w 0x49e349821d0325 0x64605681030ced 0x6ec09081db0d96 0x64e06781f30d4a))) (q (q (w 0x5bc0cbc1e70065 0xbc40c382cd0076 0x33c09083c105c6 0x3f407c847b0d12) (w 0x8b40cb86008077 0x3e423c868d0416 0x434365805d015a 0x33c0f9819301fa)) (q (w 0x64e229857882df 0x22020b7c23902dd 0xbfc03e419d83b6 0x102403e41a983b6) (w 0x4cc12941e3880e 0x5be11c816f019e 0x67c428823302fd 0x5bc25f823d0002))))) (q (q (q (q (w 0x1a4c0ea87a482ff 0x40b7817f0242 0x1a2430783d482df 0x141c24f847b02ba) (w 0x1b2c17181330206 0x10440c3870104a6 0x7640008751033a 0x33c056816f0242)) (q (w 0xd5c3ab417f83e6 0x1c6c1eb8443054a 0x8ac1c58115082e 0x13cc387803b0772) (w 0x1184085848d09ca 0x5740ee82470906 0x194c31985b9037a 0x127c105820d041e))) (q (q (w 0x4cc193836b0322 0xfe409f83c104a6 0xfa41ec816f03b2 0x1abc000812102fe) (w 0x11e4274868d08ee 0x7cc06780ad01f2 0x1f201dc6cb0592 0x37a0bfc2ff021a)) (q (w 0x96c11586c30eba 0x57410583a503ba 0x42c11a81330e1e 0x216c03e83a904a6) (w 0x61c34684e905e2 0x17407c803b08f2 0x33c0cf80ad0206 0x7640bf86cb03e6)))) (q (q (q (w 0xee000812102de 0x27a06fc1930af9 0x58c1238101041a 0x4541fe83a2813f) (w 0x116c03384850696 0xf040b2815f03ca 0x18cc0f381330002 0x85c112864b0c1a)) (q (w 0x11e414a869109d2 0x44c22b80ff08ee 0x58c09986b703be 0x1b4408082a9027e) (w 0x5bc11f86cf0466 0x4060b180ad0076 0x70c23c868f0c95 0x1740c880ad01f2))) (q (q (w 0x40407e810d0d92 0x4060b182a90266 0x37a089c2331195 0x67c01d81130202) (w 0x63c3f940018002 0x4061b886be8077 0xe4402f803108ed 0x1b2415180df0196)) (q (w 0xfc40fb86cf0da2 0x5741b0837f1136 0xd5c1e08233047e 0xa1a018c0fd0002) (w 0x5341b0804505ae 0xf541e98851029e 0x8e411e81b3036a 0x11600080ab088e))))))) (q (q (q (q (q (q (w 0x90c02286870061 0x7da018c0010156 0xa40db815d00ae 0x8f425f814b0ff2) (w 0xc41238233047e 0x4055836906c2 0x2ac44786d28053 0xa422382330002)) (q (w 0xd32014c031048e 0x20ac1c987bd0dc6 0x20043a8819d0332 0x8fc295872707ce) (w 0x8f401481170466 0xa600080ab0472 0x115c06288930065 0x1b4411f86cf07e2))) (q (q (w 0xa601480df0466 0xc60e881c9097d 0xa600080ab0052 0xc600080310155) (w 0x11600086ad0155 0x4055823302a1 0x29c19740df8052 0x60c43186b704d2)) (q (w 0xdfc41e85370256 0x104c20782fb0702 0x405580e310b6 0xa4119823f047a) (w 0xcc0f38031008a 0x59c06281548227 0x3f408981158d9e 0x27a089c033047e)))) (q (q (q (w 0x91c44786cf02ce 0x114119823f0226 0xcc01880010156 0xc406f8044813f) (w 0x218c0b386b681bf 0x1ffc41e812b061a 0x3f408a80e3081e 0x79c04f80df048e)) (q (w 0x405580450066 0xc40148233047e 0x1a9c07c403187e2 0x20f402f812b02ce) (w 0x103c07e82170be2 0x91c2a7856b10b6 0x17fc44786d901c6 0x17642d181c90da2))) (q (q (w 0x8e411980290062 0xa600080ab047a 0xc62018c10b0e1d 0x89405f80d31062) (w 0x91c04387f902ba 0x4055812103a2 0xa401880290c02 0x22ea018c4770d22)) (q (w 0x7442d48045897a 0x405580290242 0x1954079820a813f 0x1c8c0bc812b003e) (w 0x48c06c880f10b6 0x7440b384790d1a 0x33c00080ab0242 0xa4018809f021a))))) (q (q (q (q (w 0xe8c10b8736803f 0x13a434681f30412 0xea4067816708f2 0x13d40bc813d04a6) (w 0xc400080ab03a2 0x3660148121003e 0xa2418c851f06a5 0x37e01483cd1096)) (q (w 0x104418c877306a5 0xb441718289051a 0x36406f839f0a16 0x1a2423b87350246) (w 0x3f4067816708f6 0xeec04f810d0d96 0x574415805704a6 0x13d40bc813d0452))) (q (q (w 0x2ac00f812103a2 0x27e01480310002 0x171c06cc32b0f41 0x4641ca85010ee6) (w 0x61c27682f10ea2 0x13d40218179013e 0xc400f83bb029e 0x2ac014812103a2)) (q (w 0x3e200fc1230002 0x78c02b80fd02ce 0xbc442d87510106 0xa409081d1019e) (w 0xc600f80010156 0x3f436581670a0d 0x74406782470d0e 0x7c00080ab0242)))) (q (q (q (w 0x10e0148031030e 0xbfc365816700a1 0x61c02181570826 0x33c0f9801f0062) (w 0x2ac014812103a2 0x1a94093401f8002 0x2ac014812103a2 0x41a018c01f0002)) (q (w 0x15c02f818705e2 0x2ac014812103a2 0x74404440438002 0x7c00080ab0242) (w 0x31411040838052 0x1b2c021810b08d6 0xa40678167021a 0x7c14540318062))) (q (q (w 0x4055812103a2 0xc430040018052 0x20c014815d0002 0x160a00fc5130003) (w 0x4dc23380f700ae 0xa605f8001000a 0x35401488e10b29 0xc602b80f88053)) (q (w 0x6ca021c0010731 0x22a403a84e10586 0x40c2be40838116 0x82c25484670062) (w 0x157411581dd077a 0x1384014812b00e2 0x17ac454808b00ea 0x1f12014c8db0106)))))) (q (q (q (q (q (w 0x73440c4031800a 0x6c21c864b04be 0x10742dc86330c1a 0xf1c0ee83250dca) (w 0xf0c396838d051a 0x8cc32940838002 0x13840f7861d0106 0xa4019863d0062)) (q (w 0x20c37786288107 0xc427080a30c8a 0x110432940838052 0xf644888357088e) (w 0x14a404185c90d02 0x13841c98029016a 0x8ac1aa80010062 0xcec29484188053))) (q (q (w 0xc600080b5089a 0x20e000806b0b99 0x10d2045c001026d 0x131c14982af0562) (w 0xb3c01a806908be 0x409b84cb0596 0x79c0d28660806b 0x10ba04fc00107ca)) (q (w 0x421840a38002 0x3560008402819f 0x101206fc0010879 0x41a340e38002) (w 0x44e000837881e7 0xc9205ac0010169 0x41d841158002 0x48600083c28233)))) (q (q (q (w 0xfba093c00107d5 0x420f41378002 0x4fe0008422827b 0xf120a6c00105c9) (w 0x40d341518002 0x57e000847482ab 0x129a0b1c0010fd9 0x425841658002)) (q (w 0x5fe00084ba82df 0x4920c3c0010329 0x416041258002 0x646000853c831f) (w 0x13520c9c00109a1 0x42d941958002 0x67600084648333 0x121a0d3c0010a29))) (q (q (w 0x429141b58002 0x756000867c837b 0x33201ec0010079 0x42cd40cd8002) (w 0x600080c883bf 0x892022c1d10089 0x326065835902a2 0x21f2065c1e70225)) (q (w 0x185c089c121071a 0x219c1e441518c2a 0x676090872d033a 0x78e2fc813d0bed) (w 0x17620f2c3ab106d 0x7be2fc85f7031a 0x17b20dec1e70379 0xd5c2f5844b057e))))) (q (q (q (q (w 0x74411786e883e7 0x17b42f280b90bce 0xf6406f41f78752 0x8760e8840f041f) (w 0x7dc10e839311bd 0x146429480a30752 0x8cc2f68855016a 0x15320fbc5eb0662)) (q (w 0x167a082c1050eca 0x6542ef8911053a 0x7aa10ec7650ec2 0x125420e80c30182) (w 0x28c1d485ad056a 0x146423386e50bce 0x22c08a842d0432 0x17b442a8377016a))) (q (q (w 0x8742a680110466 0x1d3c00b81050eca 0x161419885db0b3a 0x7dc05581f3043e) (w 0x412008c5e30bd6 0x5c3a7858503e6 0xd6c10c80ba8183 0x112c1bb80df0146)) (q (w 0xcc42ed859d10aa 0x14a428c85eb0b0a 0xdec2f640bb816a 0x1f341c385e70176) (w 0x2ee0f98017066e 0x179415a815d0331 0x99c14482970b06 0x15c3b082b905ba)))) (q (q (q (w 0xe0425985dd0a1a 0x3040f987650176 0x16143a7808b08ce 0x3e2008c0110bb2) (w 0x1d841fd810300fe 0x74c0e485e70a9a 0x1b7c06f8247105a 0x28c2b4810b046e)) (q (w 0x11b428c852908ce 0xddc05a808b041a 0x17ac0088331084a 0x1fc11f85ec80ff) (w 0x175c2b440118022 0x40c2a6407f8212 0x1afa03fc56900fe 0x1f6205dc10b1066))) (q (q (w 0x2ec1a7836f05da 0x4401940bb8216 0x179c2b2814c8183 0x17743f38384820b) (w 0x8341d58503020a 0x179c05a85191122 0x414084854c820b 0x178c00885eb10aa)) (q (w 0x4408085ed0216 0x42c0b683848203 0xcc080c0110202 0x53602e815e820b) (w 0x2220b6c6670241 0x177a044c12302e2 0x69a0e9c5d903aa 0x7040d5409f813e)))))))) (q (q (q (q (q (q (q (w 0x3ac443845b025a 0x7ae37281148383 0x2aa0f9c3db0225 0x70c0a641f78d02) (w 0x70e0b380f2829b 0xc3425080910705 0x11611980448123 0x7ac126824f0e51)) (q (w 0xb5210cc03303d7 0x17bc0bc86810092 0x17ba10cc3930432 0x77c16541eb83d6) (w 0x1a0420581290c06 0xb8c1c9824b0492 0x4a6019821903d6 0x1714099816d074d))) (q (q (w 0x93c124812902db 0x74420741298c0a 0xe841e383a907b2 0x45409084e90e5a) (w 0x181c127824b0492 0x18140b686050252 0x1832094c24f0492 0x92408a84e90f46)) (q (w 0x18140948609049e 0x50c09c41298bb6 0x19406880f68273 0xa7c04e802080cb) (w 0x171c06e409d89a6 0xa0c01140d186a6 0x1cbc0fc800a8047 0x1ba06ec1790a42)))) (q (q (q (w 0x48c0b9414385ea 0x5b63b2874e8247 0x235c08181090abd 0xe8413780a282e7) (w 0x1d540fe41df875e 0x7f6153873083d7 0x192a0a9c1eb02a5 0x32c01941eb8896)) (q (w 0x32e2bc80ad0bf6 0x15e406582170c95 0xd5c0f540cb8bce 0x1934019830f0e56) (w 0x1562065c0cb0466 0x17ec0c981030212 0x15e406586250462 0x22cc09341938bce))) (q (q (w 0x64c46080cb0326 0xe1a065c5e702ce 0x49a0c9c7d906da 0x4a438141eb82ce) (w 0x876094845c8433 0x1ac2110c12908bd 0x4a422a42238252 0x89e0948458844b)) (q (w 0x5aa11ac1290565 0x4a4026416b8252 0x18e0948062809b 0xd20f6c12903d9) (w 0x4a40e040358252 0x60e0c188168253 0x4920e0c4370a71 0x11c2c14125843e))))) (q (q (q (q (w 0xa8408d80730006 0x1a643a3407380e6 0x8e615084890a3e 0x8e402382a10eb5) (w 0x1041508244808f 0x2fc01540418472 0x8e406d804308d2 0xae03980ab008e)) (q (w 0x8841d684c50279 0x17dc2d081ef0266 0x15dc0dec1bd0bf6 0x4c01580af015a) (w 0x49c23384e901ee 0xb24019808b022a 0x1cc05580bf005e 0x8e406d80470082))) (q (q (w 0x6f40f4820a8057 0x17dc2fc80670266 0x10c255809f034e 0x4a204fc11509d2) (w 0x18bc2fc81bf00c2 0x3ac0de81910b5e 0x13a404f80af0162 0x10c08a849b08d2)) (q (w 0xac03f88c10066 0xbc16480470082 0x35c05f80730156 0x2352015c23901b6) (w 0xac08e802b10fe 0x6240b5402f8b8e 0x106146884b078e 0xba023c7250c39)))) (q (q (q (w 0x3a010c021053e 0x6da007c23b046e 0x1ce0e786871006 0x58a04fc2270165) (w 0x76c04340b3815a 0x1634255871281af 0x76414040db8086 0x1f3c03e8339063e)) (q (w 0xc1203ec2f10d0a 0x21a075c44b06b2 0xca08ec109039e 0x52c40788c1060a) (w 0x8bc07f84dd02ae 0x73c00b8173023a 0x42434380fd03f6 0xbf43a7889e823b))) (q (q (w 0x3f408e819305f2 0x34c4188552823b 0x57402b846b017e 0x8c42a781b3036e) (w 0x3c0e482470296 0x3f403f8103015a 0x3e08e8545002e 0x36a031c063023d)) (q (w 0x5c03f80ff015a 0x34e00780ab0212 0xe1206dc33903fd 0x85c069411d82da) (w 0x42407f807f0b2a 0x112c43940d3802e 0x12943c682310cae 0x1a2c0b980430936)))))) (q (q (q (q (q (w 0xdc41b183930fb2 0xcc1a7836f109e 0x2ec38080fd06ae 0x2ac0698545002e) (w 0x89c26140ff801e 0xecc09882630072 0x26416782cd093a 0x15442ac82070412)) (q (w 0x40c05681a70a8e 0x22c265821702de 0x94438080430956 0xe1c3e7833105c6) (w 0x151405d80ff070a 0x5c00780ab01a6 0x1642007c07f01fa 0x82a03fc597060a))) (q (q (w 0x3cc255805711ce 0xe40cc40d38086 0x5c40554039806e 0x37606e80aa81ff) (w 0x153a081c1c50245 0x71c04441238a0e 0x44408781ac8113 0x4a6084854e821f)) (q (w 0x1612098c1670209 0x394068414b8202 0xa7c1b0869b06a6 0x2c407c40d18056) (w 0x55e046850c81cb 0x3da0b5c19d02a1 0x1b4055416d80b2 0x5be1ca824480db)))) (q (q (q (w 0x3920b8c2f105de 0x7fc34e40e580d2 0x5ce04683850bda 0x6261c281ff0a3d) (w 0x5fc0c8c0bf1109 0x4340c44193824e 0x161406280828313 0x6662ee85d9020a)) (q (w 0x123a038c0710ba9 0x57c01b8185043a 0x2bc05880ed030e 0x3b6061816c806f) (w 0x12b2071c1a301c5 0x2fc02b88ef0176 0x119c3fe812701e6 0x7ec08b416d8116))) (q (q (w 0x1a1c0e7810309d6 0x15c055854f00e6 0x1ff407981630a0e 0x22c233816d0be2) (w 0x3443d084d28207 0xe4c194829f07a2 0x1b3417380e281a3 0xcd419982610446)) (q (w 0x13407040e38756 0x38c32d821b016e 0x16411282270986 0x90408680a90a9a) (w 0x4dc2f6869b0ad2 0x13a4234801300c2 0x1464294846709b2 0x10c0b284710a06))))) (q (q (q (q (w 0x161405a808b022a 0x179c08085df0e7e 0x178c2f0859d0022 0x344164810302ce) (w 0x16605d8532809b 0x136068804d024e 0x5943b0810d1105 0xca030c0110202)) (q (w 0x6240ab404d809a 0x59c00881010b0a 0x12cc0b940b78206 0x16142ee8165026e) (w 0x59c00881010bbe 0x119c26c8469016e 0x2d404580430a52 0x46019804d0206))) (q (q (w 0x82c09588e50371 0x11a408a868d03ce 0x2de07980570086 0x49c05580c50296) (w 0x14ca068c0330326 0x38609381250212 0x40c026801101a2 0x1dc0e8885a8023)) (q (w 0x147c13b81ff04f2 0x208c3ae802106be 0x86178802b0f36 0xbfc08680190f65) (w 0x5ec442854f00aa 0x2fc02f81d11026 0x2cc09380f30156 0x17642b585f102ce)))) (q (q (q (w 0x441c9876b0042 0x177400f84b28033 0x6406881670b32 0x4401083930ed6) (w 0x74402b81068033 0x1034178806103aa 0x440b6801902ce 0xcc00c8059024e)) (q (w 0x640b380e0803f 0xc2010c103003e 0x1cfc2c285ed06b2 0x40c01081010bbe) (w 0x7c00c839302a6 0x4600780330022 0xc8c09380bf00a5 0xac038816705d2))) (q (q (w 0xd8c1c383850942 0x141c09440198216 0x119c00c85f102ce 0x1c2200cc5d90116) (w 0x96c08f82e107be 0x7b40a381e30282 0x1a1c2a7805b043a 0x4ac104820d03ea)) (q (w 0x26406180570e16 0x59c069812701e6 0x13a402184ab0056 0x17d408c8735022a) (w 0x17e42ec85f70b42 0x1cbc0c1401f8022 0x15c010c1cf00e6 0x59c28380f30a9e))))))) (q (q (q (q (q (q (w 0x642c3801f0be2 0x22c23385d90bf6 0x64409340198022 0x34a00fc10502ce) (w 0xac0088167032e 0x4ac0f285ea8063 0x143402b80330e16 0x178c2f285e70b0a)) (q (w 0x22c233802b0062 0x64008811509d2 0x2dc0194031803e 0x232026c01902ce) (w 0x161428680570042 0x6400f8031009a 0x3c008808b08ce 0x402b85d48033))) (q (q (w 0x31401e401f81e6 0x1ff40b385e50b0a 0x7e05d8011003e 0x179c435827b0a99) (w 0x7c086800102ce 0x44021849b0176 0x7e00780190156 0x6405581670325)) (q (w 0x640558199003e 0x147a00cc00f003e 0x220c44e835f0046 0x402b810d05e6) (w 0x605d802b01e6 0x216c08381b109e9 0xbc400881d101e2 0x16143b0850c803f)))) (q (q (q (w 0x1a7c00087fd02ce 0x2ac03e810d05e2 0x6400f808b08ce 0x1a7c03e810d0a8a) (w 0x1f3a000c01905e2 0x7e00c810b06c6 0x3da010c1d1010d 0x5fc3808167105e)) (q (w 0x3ec06b80210156 0x404584670032 0x141c4624021803e 0x22c23381270fde) (w 0x176425985dc8047 0x84086802302ce 0x7c000808b08ce 0x151407d80d68003))) (q (q (w 0x6400f800101fa 0x12c00185828003 0x198c10440038dce 0x17b4060869a8033) (w 0x17942ef85850192 0x11a429487fd03d6 0x10c05a812709b2 0x429980110116)) (q (w 0x4e41d0401f8176 0x96c24582b5027a 0x2a4001821d0066 0x3b402b80130ec2) (w 0x16142a68569099a 0x178c2ce85e503a6 0x49c0f5846709d2 0x14cc008808b022a))))) (q (q (q (q (w 0x405d801f021a 0x48c3084003801e 0x42409880f5024a 0x22c23380030002) (w 0x14cc0f54013801e 0x47200fc0010026 0x22c26c837506ae 0x7c2f285df0bba)) (q (w 0x4c29980030022 0x13242ee40218002 0x8400f80238bbe 0x4c00180010022) (w 0x4340f580228043 0x14cc00180110042 0x4600780010026 0x2340ea40218352))) (q (q (w 0x7c011c5d90bbe 0x4008807d0042 0x7ac0114011801e 0x4407e810d0006) (w 0x600080130a66 0x185430e8739009d 0x460e780aa8007 0x2aa009c1790155)) (q (w 0x67c0c0401f80ea 0x8e0bb80aa8043 0x1ea018c1c90155 0x6bc055403d833e) (w 0x13e0e580aa809b 0x2aa029c19f0a81 0xd5405540558b06 0x16e3fb80aa80b3)))) (q (q (q (w 0x2aa02fc5c90155 0x4ec0554061908e 0x1d63dd80aa80e3 0x1bf203bc8ab0155) (w 0x13d4055407b833e 0x2e00580aa80fb 0x2aa043c1490155 0x67c047408d8336)) (q (w 0x2660e680aa811f 0x2aa040c0810155 0x12405540a991be 0xa601480aa8093) (w 0x2aa059c3130155 0x11405540898112 0x1ce03980aa808b 0xba055c0270109))) (q (q (w 0xbe14f809d067e 0x155a04ec7d105b9 0x87c00040b78a0e 0x411980a88183) (w 0x8cc00040c58726 0x34611880008193 0x34e31e81f30ca5 0x137a06bc0b90c7d)) (q (w 0x16f4377406180c2 0x40fc822b00b2 0x38e116800081c3 0x2076c1750001) (w 0x4c00040f182fa 0x3d611580008027 0x207dc0ff0001 0x8bc00040238046)))))) (q (q (q (q (q (w 0x3fe114800081fb 0x2080c6db0001 0x1cac000405380a6 0x16602c80008207) (w 0x202fc05f0001 0x1ec000407580ea 0x41e45a800080f7 0x2043c0870001)) (q (w 0x7dc000408d811a 0x23e0478000822f 0x2091c9110001 0x20400041258f8e) (w 0x2a605480008103 0x2014c0290001 0x2cc000412983f2 0x22604480008167))) (q (q (w 0x2022c0450001 0x374000413186ce 0x10606080408003 0x108201bc0c1006d) (w 0x2bc04a8097056a 0x1860948060812b 0x106a04bc5350085 0x2be15a85ed10aa)) (q (w 0x18f2060c5d1107d 0x7cc2f640dd8a5e 0x23ac30c41378bc6 0x17a09cc6390c4a) (w 0x16402f413b8e36 0x334020405f8276 0x33623781508083 0x10202fc39300bd)))) (q (q (q (w 0x18fc32386f3071a 0x11fc03281210e5a 0xab416f40418086 0x29c0794065813a) (w 0x99416f832f00ae 0x48c0ad86990a3e 0x276059830f0262 0xd5c25b81c30bd9)) (q (w 0x2d41a882130a52 0x15407a80570b7a 0xa604e80290252 0xb7c048869906a1) (w 0x7c08d815b04ce 0xc3c37740298052 0x1ad2048c0130166 0x84c1ae8779009e))) (q (q (w 0xc3c091800d00f2 0x415e8117011a 0x24407081250252 0x13e014839300b2) (w 0x2361b081fd06a5 0x2e005805b00e1 0x38c00580570385 0xc3404680af01f6)) (q (w 0x1bbc08a86e50606 0xa402c81250026 0x157a005c04f000a 0x2dc2ae85590172) (w 0xa408680aa8053 0x1c00b816700a2 0x2c019400781c6 0x111c05283828017))))) (q (q (q (q (w 0x26403e885a8053 0x4a429380290152 0x404383d7022e 0x61c9801300be) (w 0x59c28886dd0411 0x178c36685ea8027 0x139c12d812b0026 0x1032009c0310096)) (q (w 0x22c23380f9032a 0xa402b80128053 0x34442f807f002e 0x22c23380fb01c6) (w 0x48433380430956 0x7cc31140138002 0x32a018c6210c56 0x2c06480b30026))) (q (q (w 0x7c133804a8027 0x4e00580010026 0x13420880d907e9 0x400982f102e2) (w 0x4e06480fb0016 0x5c03f85110991 0x10200bc07301a2 0x654034824101d6)) (q (w 0x22c23380d100fe 0x12e000815d0062 0x3340458467002d 0x2cc06580310026) (w 0x2c000815d0192 0x10400d8554802f 0x59c07280b70a0e 0x484396808b08ce)))) (q (q (q (w 0x10608284c88037 0x424026c1670b09 0x15c37180f9032a 0x4c0458467002e) (w 0x32405980cb0062 0x5e005800102ba 0x43437480790e89 0x13e02285d10182)) (q (w 0x1ba441f814f09cd 0x3ec027801680a3 0x400980c90046 0xc431240178016) (w 0x12c00385e68063 0x8c07d800101a2 0x4e2003c08b08ce 0x1040b380b70036))) (q (q (w 0x22c23380070022 0xc406681210e5a 0x102003c00102ba 0x15c03680f902ce) (w 0xc40458467000e 0x1e000815d019a 0x119c07c80290099 0x14402b80118116)) (q (w 0x1c02285d10216 0x3ec0648013002e 0x1da000c00b0002 0x3440084007804a) (w 0x2c000806100ae 0x16dc2ee40018066 0x4142f285850bda 0x4dc2f3400b8bbe))))))))) (q (q (q (q (q (q (w 0x3fc00040138bca 0x6e00f86ec802f 0x3dc02b85d100a1 0xe0a00fc08b08ce) (w 0x2a4024840b0b5a 0x45c03a83490192 0x179a011c39307ae 0x17ac2f285ed0172)) (q (w 0x2fc0938167004b 0x406480170046 0xc4044801e8063 0x405f80230192) (w 0x2134197401f802e 0x15405080e705ae 0x1f6400d85ad04fa 0x45c06282f10092))) (q (q (w 0x2041c983d7057a 0x20400380548037 0x405f801b012e 0x2a003c01f002e) (w 0x136400080bf03d6 0x7c003805f0116 0x600780330192 0x3ba003c0d30c89)) (q (w 0x2e09086a30e02 0x18a200bc2f300dd 0x1034063401b8482 0x3a400d84b706b2) (w 0x14a40078017003f 0x1fc04580b508ce 0x3c401780d1003a 0x3240ae80010726)))) (q (q (q (w 0x1ec17987be802f 0x7e007801e8047 0x34403d807f0056 0x14a4045846702ba) (w 0x7c400b8023016a 0x40200bc0c90002 0x173c3c8833f0576 0xe4c33d810d05e6)) (q (w 0x34400f807e8047 0x2d4294808b08ce 0x5741c9867b0046 0x7c07e8020803f) (w 0x32400080170012 0x47428f8010802f 0x21402b800f01b6 0x3c40eb8027021a))) (q (q (w 0x7406880ed10be 0x32400b800b01e2 0x18da008c00102ba 0x1ac003818701ae) (w 0x4400980cd031e 0x5c064815d0002 0x4343c78084800f 0x75c0028009007a)) (q (w 0x57400580ed001a 0x400b800701a2 0x18fc1ed816a800b 0x63c03581870c6e) (w 0x14009808f019a 0x5740008017000e 0xe4c3f040058192 0x1cea003c0050192))))) (q (q (q (q (w 0x14c3a4810d0e9e 0x15c47840098002 0x1fc004800f0052 0x49400380c901a2) (w 0x3ac3114009800a 0x5342ae400b8172 0x210c0c6400d8c7a 0x40a008c63f0c8e)) (q (w 0x44005844b06ae 0x9440f8009001a 0x49407a805303ba 0x199c00280c901a2) (w 0x1c08a86e50242 0x2c00840098002 0x774012881f0036 0x34409280f5011e))) (q (q (w 0x199c04584670192 0x2408a86e50242 0x160028001000e 0x1e079803701ed) (w 0x50c068802d007d 0x157c17a85a7112e 0x56401f40098c3e 0xbd42d381070017)) (q (w 0x62006c0d110ea 0x1a34477800d02ce 0x2b41044011822a 0x5e035856f008e) (w 0x15c02e81bb0022 0x48435181870cea 0x409981150d1a 0x340e0855c8023)))) (q (q (q (w 0x41c004c1d90012 0x17400b829f07b2 0xf4c068805700d6 0x4440ae800707ae) (w 0xf0400081330022 0x14a404584670076 0x4608a868d016a 0x1a8c079886f0359)) (q (w 0x23bc00640198242 0x17430a8555001b 0x764000805700d6 0x83c1e9401b8922) (w 0x6c00c815d003b 0x4431e863f084a 0xec00080b50a52 0x2ec2c240118726))) (q (q (w 0x6619685df032a 0xe7420982e30069 0x161200dc3c10752 0x2f404f80d10186) (w 0x24c2ce80cf0146 0x4fc3838672803f 0xebc1cd839d0036 0x17842ce8135003e)) (q (w 0x2d428c808b0996 0x640d685dd0126 0x21542f580f301ee 0x1a8c04584670bda) (w 0x343af40198242 0x57400c8057106a 0x215405a8529003a 0x442f1882d0bda)))))) (q (q (q (q (q (w 0xe4c01d80c90002 0x43c003400d800a 0x484351808b08ce 0x7841088204800f) (w 0x4bc1cb811e8023 0x5841c6818d043a 0x1c04a80b102d2 0x1a8c079810f030e)) (q (w 0x4437281210cce 0x1e08a868d0266 0x5540c585a500c5 0x7a409782190226) (w 0x185c0018613071a 0x15c033806b02e2 0x4843338011000e 0x4cc08a86e50d1a))) (q (q (w 0x88445040038002 0x254058814502d2 0x1b94079815f030e 0x199c09983a3022a) (w 0x225c2ae40078242 0x1c035805d0c3a 0x37432283a30752 0xfe409980030b72)) (q (w 0xe00081210cce 0x13c426782350611 0xc5413983b709de 0x80c1bb80cf036a) (w 0x2d428c812d0402 0x33a003c0b1084a 0x6b410c8215028a 0x2c400380110356)))) (q (q (q (w 0x119c07980f7012a 0x1a8c05a85190116 0x454372868d0242 0x109431b862d0b56) (w 0xbbc17a816e800f 0x1ac02e86150aaa 0x18f431f800700ae 0xe1fc80010006)) (q (w 0x112c06f82b70135 0x4d400a813c800f 0x3cc07b8039000e 0x77c294808b08ce) (w 0x2d428c81210cce 0x15c0b88834800f 0x17ac42a85e5000e 0x178c05785ed056a))) (q (q (w 0x1b94001859d0bc2 0x14000800d022a 0xe071800f0192 0x18840e083590a91) (w 0x1ea42c683d90512 0x3fc06883d307ae 0x18fc04186150c7a 0xe4c00180bf0002)) (q (w 0xf6400488b0800b 0x3fc06883d30f52 0x38c01d8133002e 0x1a3405a85290726) (w 0x15c2668083022a 0x14045846701ee 0x1600180bf0002 0x34417a800b0b4d))))) (q (q (q (w 0x20b42ee854d112e 0x3dc02b8005076a 0xc05f8083099a 0x119c07183930076) (w 0x1f82002c0010116 0xc002839301fe 0x2fc0f540058192 0xfdc1d340078006)) (q (w 0x6940d080d50512 0x179c00983db0eee 0x45427480b50a06 0x178c15a81190e6a) (w 0x262f680570bca 0x32400482f500c9 0x3dc2a685dd00ae 0xad42f184cd0106))) (q (w 0x45423f84e9000e 0xc00280bf0086 0x19800f0002 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1.H2 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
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
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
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
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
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
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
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
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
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
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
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
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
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
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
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
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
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
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u124 := (R u127 (R u123 (R u107 Z3050 107) 123) 127)
  have u121 := (R u127 (R u123 (R u107 Z3056 107) 123) 127)
  have u115 := (R u127 (R u123 (R u107 Z3061 107) 123) 127)
  have u91 := (R u127 (R u123 (R u107 Z3063 107) 123) 127)
  have good : Claims4 f s2523493 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1349,(R Z2881 u55 55),Z4064⟩,⟨Z387,(R u98 Z1839 98),Z3488,Z387⟩,⟨(R u15 Z779 15),Z2060,Z3823,(R u15 Z779 15)⟩,⟨Z1072,(R u112 Z2479 112),Z3942,Z1072⟩⟩,⟨⟨(R u65 Z127 65),(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R Z2938 u59 59) u61 61),(R Z4127 u115 115)⟩,⟨(R u65 Z450 65),Z1893,Z3572,(R u65 Z450 65)⟩,⟨(R u82 Z902 82),(R u98 Z2157 98),Z3862,(R u82 Z902 82)⟩,⟨Z1132,(R (R Z2615 u55 55) u59 59),Z3985,Z1132⟩⟩,⟨⟨(R u65 Z231 65),(R u94 Z1551 94),(R (R Z3201 u30 30) u61 61),Z4158⟩,⟨(R u15 Z619 15),(R u98 Z1943 98),Z3641,(R u15 Z619 15)⟩,⟨(R u18 Z972 18),(R Z2300 u61 61),Z3886,(R u18 Z972 18)⟩,⟨Z1189,Z2700,(R Z4017 u91 91),Z1189⟩⟩,⟨⟨Z310,(R Z1768 u43 43),Z3328,Z310⟩,⟨(R Z692 u30 30),(R (R Z2010 u111 111) u119 119),Z3765,(R Z692 u30 30)⟩,⟨Z1027,(R u112 Z2358 112),(R Z3918 u76 76),Z1027⟩,⟨Z1239,Z2762,(R Z4042 u91 91),Z1239⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z1366 u31 31) u59 59),Z2898,Z4095⟩,⟨Z402,Z1852,Z3496,Z402⟩,⟨(R u112 Z818 112),(R Z2086 u43 43),Z3829,(R u112 Z818 112)⟩,⟨(R u18 Z1083 18),(R (R u112 (R Z2486 u111 111) 112) u128 128),Z3949,(R u18 Z1083 18)⟩⟩,⟨⟨Z186,(R u94 Z1481 94),(R (R (R Z3015 u114 114) u121 121) u124 124),(R Z4131 u124 124)⟩,⟨(R u15 Z513 15),(R Z1903 u97 97),Z3578,(R u15 Z513 15)⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R u123 (R u107 Z2199 107) 123),Z3873,(R (R u82 (R Z916 u66 66) 82) u114 114)⟩,⟨(R (R Z1153 u31 31) u55 55),Z2647,Z3998,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z238 65),(R u34 (R u1 Z1663 1) 34),(R (R Z3224 u125 125) u128 128),(R Z4162 u121 121)⟩,⟨Z625,Z1958,Z3684,Z625⟩,⟨(R u82 Z997 82),Z2311,Z3899,(R u82 Z997 82)⟩,⟨(R u96 Z1213 96),(R (R Z2722 u55 55) u61 61),Z4024,(R u96 Z1213 96)⟩⟩,⟨⟨(R u15 Z318 15),(R (R Z1795 u97 97) u115 115),Z3339,(R u15 Z318 15)⟩,⟨Z719,(R u112 Z2039 112),Z3787,Z719⟩,⟨Z1039,(R u112 Z2367 112),(R (R Z3923 u76 76) u91 91),Z1039⟩,⟨Z1251,Z2782,(R (R Z4047 u91 91) u121 121),Z1251⟩⟩⟩,⟨⟨⟨Z88,Z1398,(R (R Z2909 u119 119) u128 128),Z4104⟩,⟨Z406,Z1875,Z3525,Z406⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z2115 u97 97) u121 121),Z3835,(R u18 (R u1 Z836 1) 18)⟩,⟨(R u82 Z1109 82),Z2513,Z3957,(R u82 Z1109 82)⟩⟩,⟨⟨(R u1 Z200 1),(R u96 (R u94 Z1529 94) 96),(R Z3093 u59 59),(R Z4147 u121 121)⟩,⟨(R u15 Z529 15),(R u34 Z1911 34),Z3593,(R u15 Z529 15)⟩,⟨Z934,Z2223,Z3877,Z934⟩,⟨Z1167,Z2656,Z4009,Z1167⟩⟩,⟨⟨Z262,(R u34 (R Z1729 u2 2) 34),(R u63 Z3266 63),(R Z4166 u121 121)⟩,⟨(R u15 Z633 15),(R Z1984 u55 55),Z3703,(R u15 Z633 15)⟩,⟨(R u82 Z1007 82),(R (R Z2325 u111 111) u125 125),Z3906,(R u82 Z1007 82)⟩,⟨(R u96 Z1217 96),(R (R Z2747 u119 119) u125 125),Z4030,(R u96 Z1217 96)⟩⟩,⟨⟨Z336,(R u34 Z1802 34),Z3451,Z336⟩,⟨(R (R u15 Z745 15) u31 31),(R u112 Z2045 112),Z3799,(R (R u15 Z745 15) u31 31)⟩,⟨Z1051,(R u112 Z2371 112),(R Z3930 u76 76),Z1051⟩,⟨(R (R Z1285 u91 91) u121 121),Z2793,Z4053,(R (R Z1285 u91 91) u121 121)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1410,Z2922,Z4110⟩,⟨(R u1 Z423 1),Z1882,Z3542,(R u1 Z423 1)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z2145 98),Z3858,(R u82 (R u65 Z862 65) 82)⟩,⟨(R u94 (R u82 Z1119 82) 94),(R u34 (R u18 Z2560 18) 34),Z3981,(R u94 (R u82 Z1119 82) 94)⟩⟩,⟨⟨(R u1 Z212 1),(R u96 (R u94 Z1539 94) 96),Z3194,(R Z4154 u115 115)⟩,⟨Z571,(R u98 Z1932 98),Z3613,Z571⟩,⟨Z938,(R u112 (R u107 Z2254 107) 112),Z3882,Z938⟩,⟨(R (R Z1181 u95 95) u119 119),Z2673,(R Z4013 u124 124),(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u15 Z302 15),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3319,(R u15 Z302 15)⟩,⟨Z663,(R (R Z2005 u111 111) u119 119),Z3739,Z663⟩,⟨(R u82 Z1012 82),Z2339,Z3914,(R u82 Z1012 82)⟩,⟨(R u96 Z1226 96),Z2753,(R Z4034 u91 91),(R u96 Z1226 96)⟩⟩,⟨⟨(R Z348 u79 79),(R u98 Z1828 98),Z3463,(R Z348 u79 79)⟩,⟨(R (R u15 Z749 15) u31 31),(R u112 Z2052 112),Z3805,(R (R u15 Z749 15) u31 31)⟩,⟨Z1064,(R u63 (R u15 Z2402 15) 63),(R Z3936 u76 76),Z1064⟩,⟨(R u94 (R u82 Z1319 82) 94),Z2859,Z4060,(R u94 (R u82 Z1319 82) 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1355,(R Z2883 u55 55),Z4079⟩,⟨Z388,(R u98 Z1840 98),Z3489,Z388⟩,⟨(R u15 Z782 15),Z2064,Z3826,(R u15 Z782 15)⟩,⟨Z1074,(R (R u112 (R Z2482 u111 111) 112) u128 128),Z3943,Z1074⟩⟩,⟨⟨(R u65 Z128 65),(R (R (R Z1470 u30 30) u31 31) u61 61),Z2965,Z4128⟩,⟨(R u65 Z452 65),Z1898,Z3574,(R u65 Z452 65)⟩,⟨(R u82 Z906 82),(R u98 Z2158 98),Z3864,(R u82 Z906 82)⟩,⟨Z1135,(R (R Z2616 u55 55) u59 59),Z3986,Z1135⟩⟩,⟨⟨(R u65 Z232 65),(R u96 (R u94 Z1644 94) 96),(R (R Z3202 u30 30) u61 61),(R Z4159 u121 121)⟩,⟨(R u15 Z620 15),(R u98 Z1944 98),Z3644,(R u15 Z620 15)⟩,⟨(R u18 Z974 18),(R Z2302 u61 61),(R Z3895 u76 76),(R u18 Z974 18)⟩,⟨Z1192,Z2707,Z4018,Z1192⟩⟩,⟨⟨(R u15 Z314 15),(R Z1770 u43 43),Z3333,(R u15 Z314 15)⟩,⟨(R Z695 u30 30),Z2011,Z3773,(R Z695 u30 30)⟩,⟨Z1032,(R u112 Z2359 112),(R Z3920 u76 76),Z1032⟩,⟨Z1242,Z2767,(R (R Z4044 u91 91) u115 115),Z1242⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z1367 u31 31) u59 59),Z2901,(R Z4097 u121 121)⟩,⟨Z403,Z1854,Z3505,Z403⟩,⟨(R u112 (R u96 Z819 96) 112),(R Z2088 u43 43),Z3830,(R u112 (R u96 Z819 96) 112)⟩,⟨(R u18 Z1089 18),Z2488,Z3951,(R u18 Z1089 18)⟩⟩,⟨⟨(R (R Z188 u66 66) u76 76),(R (R Z1499 u95 95) u125 125),Z3082,Z4132⟩,⟨(R u15 Z517 15),Z1905,Z3579,(R u15 Z517 15)⟩,⟨Z917,(R u123 (R u107 Z2204 107) 123),Z3874,Z917⟩,⟨(R (R Z1154 u31 31) u55 55),Z2652,(R Z4005 u115 115),(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z239 65),(R u34 (R u1 Z1666 1) 34),(R u63 Z3235 63),(R Z4163 u124 124)⟩,⟨Z628,(R Z1979 u55 55),Z3686,Z628⟩,⟨(R u82 Z998 82),Z2320,Z3900,(R u82 Z998 82)⟩,⟨Z1214,(R (R Z2724 u55 55) u61 61),Z4026,Z1214⟩⟩,⟨⟨(R u15 Z320 15),Z1799,Z3341,(R u15 Z320 15)⟩,⟨(R u15 Z729 15),Z2040,Z3789,(R u15 Z729 15)⟩,⟨Z1044,(R u112 Z2368 112),(R Z3924 u76 76),Z1044⟩,⟨Z1256,Z2783,(R (R Z4048 u91 91) u124 124),Z1256⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1402,(R (R Z2910 u119 119) u128 128),Z4106⟩,⟨(R u1 Z417 1),Z1877,Z3538,(R u1 Z417 1)⟩,⟨(R u18 (R u1 Z838 1) 18),Z2117,Z3837,(R u18 (R u1 Z838 1) 18)⟩,⟨(R u94 (R u82 Z1113 82) 94),(R (R (R (R Z2538 u97 97) u114 114) u115 115) u121 121),(R Z3958 u121 121),(R u94 (R u82 Z1113 82) 94)⟩⟩,⟨⟨(R u1 Z205 1),(R u96 (R u94 Z1530 94) 96),(R Z3094 u59 59),(R Z4149 u124 124)⟩,⟨(R Z536 u43 43),(R u34 Z1916 34),Z3594,(R Z536 u43 43)⟩,⟨Z935,Z2239,Z3879,Z935⟩,⟨(R (R Z1177 u95 95) u119 119),Z2664,Z4010,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R Z296 u66 66),(R u98 Z1735 98),(R u63 Z3269 63),(R Z4167 u124 124)⟩,⟨(R u15 Z634 15),Z1985,Z3733,(R u15 Z634 15)⟩,⟨(R u82 Z1009 82),(R (R Z2326 u111 111) u125 125),Z3908,(R u82 Z1009 82)⟩,⟨(R u96 Z1222 96),(R (R Z2748 u119 119) u125 125),(R Z4031 u121 121),(R u96 Z1222 96)⟩⟩,⟨⟨Z342,(R u34 Z1813 34),Z3452,Z342⟩,⟨(R u15 Z746 15),(R u112 Z2046 112),Z3800,(R u15 Z746 15)⟩,⟨Z1053,Z2380,(R Z3932 u76 76),Z1053⟩,⟨Z1288,(R Z2802 u114 114),Z4055,Z1288⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1414,(R (R Z2933 u59 59) u61 61),(R Z4111 u121 121)⟩,⟨(R u1 Z424 1),Z1886,Z3543,(R u1 Z424 1)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z2148 98),Z3859,(R u82 (R u65 Z864 65) 82)⟩,⟨(R u94 (R u82 Z1120 82) 94),Z2598,Z3982,(R u94 (R u82 Z1120 82) 94)⟩⟩,⟨⟨(R u1 Z213 1),(R u96 (R u94 Z1540 94) 96),(R Z3198 u61 61),(R (R Z4155 u115 115) u121 121)⟩,⟨Z573,(R u98 Z1936 98),Z3620,Z573⟩,⟨Z949,Z2276,Z3883,Z949⟩,⟨Z1182,Z2692,(R Z4014 u124 124),Z1182⟩⟩,⟨⟨(R u15 Z305 15),Z1746,Z3323,(R u15 Z305 15)⟩,⟨Z664,(R Z2006 u111 111),Z3741,Z664⟩,⟨Z1021,Z2348,(R Z3915 u121 121),Z1021⟩,⟨(R u96 Z1228 96),Z2755,(R Z4036 u91 91),(R u96 Z1228 96)⟩⟩,⟨⟨(R Z352 u79 79),(R u98 Z1836 98),Z3464,(R Z352 u79 79)⟩,⟨(R (R u15 Z750 15) u31 31),(R u112 Z2054 112),Z3806,(R (R u15 Z750 15) u31 31)⟩,⟨Z1065,(R u112 Z2472 112),(R (R Z3937 u76 76) u121 121),Z1065⟩,⟨(R u94 (R u82 Z1325 82) 94),Z2871,Z4061,(R u94 (R u82 Z1325 82) 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z1363 u31 31) u59 59),(R Z2884 u55 55),(R Z4091 u115 115)⟩,⟨Z400,(R u98 Z1841 98),Z3491,Z400⟩,⟨Z788,Z2070,Z3827,Z788⟩,⟨(R u18 Z1077 18),(R (R u112 (R Z2484 u111 111) 112) u128 128),(R Z3944 u91 91),(R u18 Z1077 18)⟩⟩,⟨⟨(R u65 Z130 65),(R (R (R Z1471 u30 30) u31 31) u61 61),Z2966,Z4129⟩,⟨(R (R Z506 u66 66) u76 76),(R Z1900 u97 97),Z3575,(R (R Z506 u66 66) u76 76)⟩,⟨(R u82 Z907 82),Z2166,Z3866,(R u82 Z907 82)⟩,⟨Z1141,(R (R Z2619 u55 55) u59 59),Z3993,Z1141⟩⟩,⟨⟨(R u65 Z233 65),(R u96 (R u94 Z1646 94) 96),(R u94 Z3221 94),(R Z4160 u124 124)⟩,⟨(R u15 Z621 15),(R u98 Z1948 98),Z3651,(R u15 Z621 15)⟩,⟨(R u18 Z983 18),Z2307,Z3896,(R u18 Z983 18)⟩,⟨(R u96 Z1210 96),Z2710,Z4020,(R u96 Z1210 96)⟩⟩,⟨⟨(R u15 Z315 15),(R u107 Z1777 107),Z3335,(R u15 Z315 15)⟩,⟨(R u94 Z700 94),Z2021,Z3774,(R u94 Z700 94)⟩,⟨Z1037,Z2361,(R Z3921 u76 76),Z1037⟩,⟨Z1247,Z2768,(R Z4045 u91 91),Z1247⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1394,(R (R Z2906 u119 119) u128 128),(R Z4099 u124 124)⟩,⟨Z404,Z1866,Z3521,Z404⟩,⟨(R u112 (R u96 Z823 96) 112),(R u107 Z2091 107),Z3832,(R u112 (R u96 Z823 96) 112)⟩,⟨(R u82 Z1103 82),Z2499,(R Z3955 u115 115),(R u82 Z1103 82)⟩⟩,⟨⟨(R (R Z191 u66 66) u76 76),(R u96 (R u94 Z1527 94) 96),Z3086,(R Z4141 u115 115)⟩,⟨(R u15 Z518 15),(R u34 Z1906 34),Z3589,(R u15 Z518 15)⟩,⟨Z922,(R u123 (R u107 Z2210 107) 123),Z3875,Z922⟩,⟨(R (R Z1155 u31 31) u55 55),Z2653,(R Z4006 u115 115),(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨Z249,(R u34 (R u1 Z1668 1) 34),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4164⟩,⟨(R u15 Z630 15),(R Z1982 u55 55),Z3688,(R u15 Z630 15)⟩,⟨(R u82 Z999 82),(R (R Z2323 u111 111) u125 125),(R Z3901 u91 91),(R u82 Z999 82)⟩,⟨Z1215,(R (R Z2726 u55 55) u61 61),(R Z4028 u115 115),Z1215⟩⟩,⟨⟨Z332,(R u34 Z1800 34),Z3392,Z332⟩,⟨(R u15 Z735 15),(R u112 Z2042 112),Z3792,(R u15 Z735 15)⟩,⟨Z1046,(R u112 Z2369 112),(R Z3926 u76 76),Z1046⟩,⟨Z1260,Z2787,(R Z4049 u91 91),Z1260⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1403,(R Z2911 u128 128),(R Z4108 u115 115)⟩,⟨(R u1 Z420 1),Z1880,Z3539,(R u1 Z420 1)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z2119 34),Z3840,(R u18 (R u1 Z840 1) 18)⟩,⟨(R u82 Z1114 82),(R u34 (R u18 Z2551 18) 34),(R Z3959 u124 124),(R u82 Z1114 82)⟩⟩,⟨⟨(R u1 Z207 1),(R u94 Z1536 94),(R Z3096 u59 59),Z4151⟩,⟨(R (R (R Z559 u76 76) u79 79) u91 91),(R u34 Z1917 34),Z3595,(R (R (R Z559 u76 76) u79 79) u91 91)⟩,⟨Z936,Z2243,Z3880,Z936⟩,⟨(R (R Z1179 u95 95) u119 119),Z2665,(R Z4011 u121 121),(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R Z298 u66 66),(R u98 Z1736 98),Z3317,(R Z298 u66 66)⟩,⟨Z650,Z1988,Z3735,Z650⟩,⟨(R u82 Z1010 82),(R (R Z2328 u111 111) u125 125),(R Z3912 u115 115),(R u82 Z1010 82)⟩,⟨(R u96 Z1223 96),(R (R Z2750 u119 119) u125 125),(R Z4032 u124 124),(R u96 Z1223 96)⟩⟩,⟨⟨Z345,(R u98 Z1826 98),Z3460,Z345⟩,⟨(R (R u15 Z747 15) u31 31),Z2047,Z3801,(R (R u15 Z747 15) u31 31)⟩,⟨Z1058,(R u63 Z2396 63),(R (R Z3934 u76 76) u115 115),Z1058⟩,⟨(R u18 Z1290 18),(R Z2804 u114 114),Z4057,(R u18 Z1290 18)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R (R Z1444 u76 76) u91 91) u124 124),(R (R Z2934 u59 59) u61 61),(R Z4112 u124 124)⟩,⟨(R u65 Z443 65),Z1887,Z3559,(R u65 Z443 65)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z2151 98),Z3860,(R u82 (R u65 Z866 65) 82)⟩,⟨(R u82 Z1121 82),Z2604,(R Z3983 u91 91),(R u82 Z1121 82)⟩⟩,⟨⟨(R u65 Z221 65),(R u96 (R u94 Z1541 94) 96),(R (R Z3199 u30 30) u61 61),(R (R Z4156 u115 115) u124 124)⟩,⟨Z575,(R u98 Z1937 98),Z3632,Z575⟩,⟨(R (R Z967 u91 91) u115 115),(R Z2297 u61 61),Z3884,(R (R Z967 u91 91) u115 115)⟩,⟨Z1185,(R (R (R Z2695 u114 114) u115 115) u124 124),Z4015,Z1185⟩⟩,⟨⟨(R u15 Z308 15),Z1752,Z3325,(R u15 Z308 15)⟩,⟨(R Z665 u79 79),(R (R Z2008 u111 111) u119 119),Z3756,(R Z665 u79 79)⟩,⟨Z1023,(R u112 Z2356 112),(R Z3916 u124 124),Z1023⟩,⟨Z1235,Z2756,(R Z4038 u91 91),Z1235⟩⟩,⟨⟨Z353,(R u98 Z1837 98),Z3465,Z353⟩,⟨Z777,(R u112 Z2055 112),Z3808,Z777⟩,⟨Z1069,(R u112 Z2474 112),(R (R Z3938 u76 76) u124 124),Z1069⟩,⟨(R u94 (R u82 Z1332 82) 94),Z2877,(R Z4062 u121 121),(R u94 (R u82 Z1332 82) 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z1364 u31 31) u59 59),Z2897,Z4093⟩,⟨Z401,Z1850,Z3495,Z401⟩,⟨(R u96 Z817 96),Z2083,Z3828,(R u96 Z817 96)⟩,⟨(R u18 Z1082 18),(R (R u112 (R Z2485 u111 111) 112) u128 128),Z3945,(R u18 Z1082 18)⟩⟩,⟨⟨Z173,(R (R Z1473 u31 31) u61 61),Z2968,(R Z4130 u121 121)⟩,⟨Z512,(R Z1901 u97 97),Z3577,Z512⟩,⟨(R u82 Z910 82),(R u107 Z2198 107),Z3868,(R u82 Z910 82)⟩,⟨(R (R Z1151 u31 31) u55 55),(R (R Z2620 u55 55) u59 59),Z3994,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z237 65),(R (R u96 (R Z1657 u95 95) 96) u128 128),(R u94 Z3223 94),Z4161⟩,⟨(R u15 Z622 15),(R u98 Z1950 98),Z3670,(R u15 Z622 15)⟩,⟨(R u18 Z985 18),Z2309,Z3898,(R u18 Z985 18)⟩,⟨Z1212,(R (R Z2721 u55 55) u61 61),Z4022,Z1212⟩⟩,⟨⟨(R u15 Z317 15),(R u107 Z1790 107),Z3337,(R u15 Z317 15)⟩,⟨Z701,Z2027,Z3784,Z701⟩,⟨Z1038,Z2363,(R Z3922 u76 76),Z1038⟩,⟨Z1248,Z2781,(R Z4046 u91 91),Z1248⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1397,(R (R Z2907 u119 119) u128 128),Z4101⟩,⟨Z405,Z1867,Z3524,Z405⟩,⟨(R u18 (R u1 Z833 1) 18),(R u107 Z2103 107),Z3833,(R u18 (R u1 Z833 1) 18)⟩,⟨(R u94 (R u82 Z1107 82) 94),Z2512,Z3956,(R u94 (R u82 Z1107 82) 94)⟩⟩,⟨⟨Z194,(R u96 (R u94 Z1528 94) 96),(R Z3092 u59 59),Z4143⟩,⟨(R u15 Z524 15),(R u34 Z1910 34),Z3591,(R u15 Z524 15)⟩,⟨Z926,(R (R u107 Z2218 107) u111 111),Z3876,Z926⟩,⟨Z1158,Z2655,Z4007,Z1158⟩⟩,⟨⟨Z261,(R u34 (R u1 Z1669 1) 34),(R u63 Z3265 63),(R (R Z4165 u121 121) u124 124)⟩,⟨(R u15 Z631 15),(R Z1983 u55 55),Z3697,(R u15 Z631 15)⟩,⟨(R u82 Z1000 82),(R Z2324 u111 111),Z3902,(R u82 Z1000 82)⟩,⟨(R u96 Z1216 96),Z2736,Z4029,(R u96 Z1216 96)⟩⟩,⟨⟨Z333,(R u34 Z1801 34),Z3424,Z333⟩,⟨(R u15 Z737 15),Z2043,Z3793,(R u15 Z737 15)⟩,⟨Z1048,(R u112 Z2370 112),(R Z3928 u76 76),Z1048⟩,⟨Z1267,Z2788,Z4051,Z1267⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1404,Z2921,Z4109⟩,⟨(R u1 Z421 1),Z1881,Z3540,(R u1 Z421 1)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z2122 34),Z3854,(R u82 (R u65 Z859 65) 82)⟩,⟨(R u82 Z1115 82),(R u34 (R u18 Z2557 18) 34),Z3960,(R u82 Z1115 82)⟩⟩,⟨⟨(R u1 Z211 1),(R u96 (R u94 Z1538 94) 96),Z3177,(R Z4153 u115 115)⟩,⟨Z568,(R u34 Z1922 34),Z3596,Z568⟩,⟨Z937,(R u112 (R u107 Z2250 107) 112),Z3881,Z937⟩,⟨(R (R Z1180 u95 95) u119 119),Z2670,(R Z4012 u121 121),(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨Z300,(R u98 Z1739 98),Z3318,Z300⟩,⟨Z653,Z1997,Z3738,Z653⟩,⟨(R u82 Z1011 82),Z2329,Z3913,(R u82 Z1011 82)⟩,⟨(R u96 Z1225 96),(R (R Z2752 u119 119) u125 125),Z4033,(R u96 Z1225 96)⟩⟩,⟨⟨(R Z347 u79 79),(R u98 Z1827 98),Z3462,(R Z347 u79 79)⟩,⟨(R (R u15 Z748 15) u31 31),(R u112 Z2051 112),Z3803,(R (R u15 Z748 15) u31 31)⟩,⟨Z1063,(R u63 (R u15 Z2398 15) 63),(R Z3935 u76 76),Z1063⟩,⟨(R u18 Z1303 18),(R Z2805 u114 114),(R Z4059 u115 115),(R u18 Z1303 18)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1447,(R (R Z2935 u59 59) u61 61),Z4113⟩,⟨(R u65 Z446 65),Z1892,Z3560,(R u65 Z446 65)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z2154 98),Z3861,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1129,Z2610,(R Z3984 u91 91),Z1129⟩⟩,⟨⟨(R u65 Z227 65),(R u96 (R u94 Z1542 94) 96),(R (R Z3200 u30 30) u61 61),(R Z4157 u115 115)⟩,⟨Z618,(R u98 Z1942 98),Z3633,Z618⟩,⟨Z970,(R Z2299 u61 61),Z3885,Z970⟩,⟨Z1186,(R (R (R Z2697 u114 114) u115 115) u124 124),Z4016,Z1186⟩⟩,⟨⟨(R u15 Z309 15),Z1765,Z3327,(R u15 Z309 15)⟩,⟨(R Z666 u79 79),(R (R Z2009 u111 111) u119 119),Z3763,(R Z666 u79 79)⟩,⟨Z1025,(R u112 Z2357 112),Z3917,Z1025⟩,⟨Z1236,Z2757,(R Z4040 u91 91),Z1236⟩⟩,⟨⟨Z378,(R u98 Z1838 98),Z3467,Z378⟩,⟨(R u15 Z778 15),(R u112 Z2057 112),Z3809,(R u15 Z778 15)⟩,⟨Z1070,(R u112 Z2476 112),(R Z3939 u76 76),Z1070⟩,⟨Z1343,(R Z2880 u55 55),(R Z4063 u124 124),Z1343⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
