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
private def s1761645 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 3178789) (lf 141838208024582) (lf 141838208024582)) (node (lf 1360113478899417126) (lf 3441023) (lf 1360113478899417126) (lf 1360113478899417126)) (node (lf 16174948497) (lf 136355548954736) (lf 16174948497) (lf 16174948497)) (lf 68727060930605)) (node (node (lf 3154239499) (lf 3440955) (lf 3154239499) (lf 3154239499)) (node (lf 11289668611578937106450) (lf 117658213859356) (lf 11289668611578937106450) (lf 11289668611578937106450)) (lf 16644776150) (lf 68727597867093)) (node (node (lf 1946378259) (lf 3318163) (lf 1946378259) (lf 1946378259)) (node (lf 1532061) (lf 1523770) (lf 1532061) (lf 1532061)) (lf 6376087631) (lf 13872528070709319761976)) (node (node (lf 270353) (lf 3359091) (lf 270353) (lf 270353)) (node (lf 128656686538890) (lf 1884262) (lf 128656686538890) (lf 128656686538890)) (lf 1612345848116068390) (lf 3293443))) (node (node (node (lf 11208417415) (lf 3440943) (lf 11208417415) (lf 11208417415)) (node (lf 96768768688294) (lf 3309953) (lf 96768768688294) (lf 96768768688294)) (node (lf 1761367) (lf 138555109113976) (lf 1761367) (lf 1761367)) (lf 13577380161132188991536)) (node (node (lf 10403111059) (lf 3350935) (lf 10403111059) (lf 10403111059)) (node (lf 1396146674501730326) (lf 133051376877596) (lf 1396146674501730326) (lf 1396146674501730326)) (lf 120960977617098) (lf 2040023)) (node (node (lf 50031738724379) (lf 3408231) (lf 50031738724379) (lf 50031738724379)) (node (lf 1515681) (lf 1687630) (lf 1515681) (lf 1515681)) (lf 778319) (lf 1711438235534524524)) (node (node (lf 1368103) (lf 3375481) (lf 1368103) (lf 1368103)) (node (lf 12322848423588720623630) (lf 2031736) (lf 12322848423588720623630) (lf 12322848423588720623630)) (lf 66528037642313) (lf 3482023))) (node (node (node (lf 13624369291) (lf 3309875) (lf 13624369291) (lf 13624369291)) (node (lf 1450033) (lf 117657408552976) (lf 1450033) (lf 1450033)) (lf 12617996333166656798742) (lf 1974448)) (node (node (lf 188423) (lf 3342667) (lf 188423) (lf 188423)) (node (lf 66524279136297) (lf 1490998) (lf 66524279136297) (lf 66524279136297)) (lf 51133398294557) (lf 1990839)) (node (node (lf 10551960966120767406094) (lf 3391851) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 56630687899719) (lf 133055269191766) (lf 56630687899719) (lf 56630687899719)) (lf 14765719760) (lf 1056863)) (node (node (lf 1400875) (lf 3473785) (lf 1400875) (lf 1400875)) (node (lf 114363102478534) (lf 133056342933606) (lf 114363102478534) (lf 114363102478534)) (lf 1630362445917470794) (lf 3490065))) (node (node (node (lf 42333143965709) (lf 3473719) (lf 42333143965709) (lf 42333143965709)) (node (lf 16174686383) (lf 131951059927056) (lf 16174686383) (lf 16174686383)) (lf 8120901719) (lf 1666395641519816754)) (node (node (lf 5838659591) (lf 3424599) (lf 5838659591) (lf 5838659591)) (node (lf 172627285393450) (lf 133053121708086) (lf 172627285393450) (lf 172627285393450)) (lf 16980353243) (lf 66528306077753)) (node (node (lf 1288081172219478030) (lf 3408241) (lf 1288081172219478030) (lf 1288081172219478030)) (node (lf 58829979639883) (lf 131956025983066) (lf 58829979639883) (lf 58829979639883)) (lf 194621209395299) (lf 8658034801)) (node (node (lf 102266259726474) (lf 3416479) (lf 102266259726474) (lf 102266259726474)) (node (lf 44535523123217) (lf 133056611369066) (lf 44535523123217) (lf 44535523123217)) (lf 1925290) (lf 3440927)))) (node (node (node (node (lf 1204363) (lf 3326245) (lf 1204363) (lf 1204363)) (node (lf 1360113478899417102) (lf 3473791) (lf 1360113478899417102) (lf 1360113478899417102)) (node (lf 1728595) (lf 138554572243056) (lf 1728595) (lf 1728595)) (lf 1974385)) (node (node (lf 3154239495) (lf 3473723) (lf 3154239495) (lf 3154239495)) (node (lf 3825639475) (lf 119857237147676) (lf 3825639475) (lf 3825639475)) (lf 12765570287955625000986) (lf 68727597867061)) (node (node (lf 1946378251) (lf 3514795) (lf 1946378251) (lf 1946378251)) (node (lf 2072763) (lf 131953878499386) (lf 2072763) (lf 2072763)) (lf 778331) (lf 16711876792)) (node (node (lf 1319069) (lf 3391859) (lf 1319069) (lf 1319069)) (node (lf 128657491845258) (lf 1917034) (lf 128657491845258) (lf 128657491845258)) (lf 1612345298024710182) (lf 3326211))) (node (node (node (lf 2885787659) (lf 3457327) (lf 2885787659) (lf 2885787659)) (node (lf 96768768688270) (lf 85771570872336) (lf 96768768688270) (lf 96768768688270)) (lf 48934106488855) (lf 13577380161132188794928)) (node (node (lf 14161240211) (lf 3547567) (lf 14161240211) (lf 14161240211)) (node (lf 1396146124410372118) (lf 136349911810076) (lf 1396146124410372118) (lf 1396146124410372118)) (lf 120960977617050) (lf 2039991)) (node (node (lf 6107389979) (lf 3424615) (lf 6107389979) (lf 6107389979)) (node (lf 12349472928) (lf 133054732320846) (lf 12349472928) (lf 12349472928)) (lf 14832836817) (lf 1711438235534524508)) (node (node (lf 56628540153895) (lf 3408249) (lf 56628540153895) (lf 56628540153895)) (node (lf 12322848423588720590862) (lf 2064508) (lf 12322848423588720590862) (lf 12322848423588720590862)) (lf 66528037642281) (lf 3514795))) (node (node (node (lf 13624500363) (lf 3359031) (lf 13624500363) (lf 13624500363)) (node (lf 26941189365777) (lf 1179664) (lf 26941189365777) (lf 26941189365777)) (lf 119311441748167) (lf 16174940336)) (node (node (lf 450583) (lf 3457359) (lf 450583) (lf 450583)) (node (lf 8120639543) (lf 126456051843126) (lf 8120639543) (lf 8120639543)) (lf 51133398229021) (lf 1892567)) (node (node (lf 1288081172622163990) (lf 3539307) (lf 1288081172622163990) (lf 1288081172622163990)) (node (lf 56630687948871) (lf 136353804124246) (lf 56630687948871) (lf 56630687948871)) (lf 14765719712) (lf 25636634718)) (node (node (lf 58827831894059) (lf 3187075) (lf 58827831894059) (lf 58827831894059)) (node (lf 114363102478478) (lf 136354877866086) (lf 114363102478478) (lf 114363102478478)) (lf 1630362445917274154) (lf 3391773))) (node (node (node (lf 3154255887) (lf 3506487) (lf 3154255887) (lf 3154255887)) (node (lf 16174686353) (lf 133050571571216) (lf 16174686353) (lf 16174686353)) (lf 8120901717) (lf 1666395090623021106)) (node (node (lf 100065692762246) (lf 3490135) (lf 100065692762246) (lf 100065692762246)) (node (lf 172627285393434) (lf 136351656640566) (lf 172627285393434) (lf 172627285393434)) (lf 14832853149) (lf 13872528070710125199448)) (node (node (lf 1318945) (lf 3441009) (lf 1318945) (lf 1318945)) (node (lf 12175328513094859710474) (lf 133055537627226) (lf 12175328513094859710474) (lf 12175328513094859710474)) (lf 57731273482311) (lf 1729453183732744304)) (node (node (lf 128655344099466) (lf 3359103) (lf 128655344099466) (lf 128655344099466)) (node (lf 62127843434513) (lf 136355146301546) (lf 62127843434513) (lf 62127843434513)) (lf 15772237994) (lf 3473695)))) (node (node (node (node (lf 11208351879) (lf 3326251) (lf 11208351879) (lf 11208351879)) (node (lf 1360113478899384334) (lf 3506559) (lf 1360113478899384334) (lf 1360113478899384334)) (node (lf 63228026216531) (lf 136355683172466) (lf 63228026216531) (lf 63228026216531)) (lf 70926084153393)) (node (node (lf 5301985295) (lf 3506491) (lf 5301985295) (lf 5301985295)) (node (lf 1499191) (lf 1277980) (lf 1499191) (lf 1499191)) (lf 12765570287955624935450) (lf 2040051)) (node (node (lf 3959660571) (lf 3342691) (lf 3959660571) (lf 3959660571)) (node (lf 2072733) (lf 133053390143546) (lf 2072733) (lf 2072733)) (lf 6376054863) (lf 2072701)) (node (node (lf 1319057) (lf 3424627) (lf 1319057) (lf 1319057)) (node (lf 1695823) (lf 1966192) (lf 1695823) (lf 1695823)) (lf 15503769766) (lf 3350935))) (node (node (node (lf 11476787339) (lf 3506479) (lf 11476787339) (lf 11476787339)) (node (lf 96768768655502) (lf 102264245534736) (lf 96768768655502) (lf 96768768655502)) (lf 47834326425623) (lf 13577380161131920359472)) (node (node (lf 1237015) (lf 3293509) (lf 1237015) (lf 1237015)) (node (lf 1515577) (lf 138548935098396) (lf 1515577) (lf 1515577)) (lf 120960977551514) (lf 1990887)) (node (node (lf 10478164982626875817996) (lf 3457383) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 178126521466952) (lf 1753174) (lf 178126521466952) (lf 178126521466952)) (lf 14832836769) (lf 1711438235534458972)) (node (node (lf 56628540203047) (lf 3424633) (lf 56628540203047) (lf 56628540203047)) (node (lf 114912858300615) (lf 128658296356966) (lf 114912858300615) (lf 114912858300615)) (lf 1925227) (lf 3547567))) (node (node (node (lf 15944059559947) (lf 3408183) (lf 15944059559947) (lf 15944059559947)) (node (lf 62125695688721) (lf 126453501706256) (lf 62125695688721) (lf 62125695688721)) (lf 972895731106496662) (lf 1990771)) (node (node (lf 712727) (lf 3490127) (lf 712727) (lf 712727)) (node (lf 8120639541) (lf 128655075131446) (lf 8120639541) (lf 8120639541)) (lf 68725718605853) (lf 1892535)) (node (node (lf 1288081172622163982) (lf 3285391) (lf 1288081172622163982) (lf 1288081172622163982)) (node (lf 126458200121478) (lf 138552827412566) (lf 126458200121478) (lf 126458200121478)) (lf 14765654176) (lf 8658067577)) (node (node (lf 10994736874783114616842) (lf 3375485) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 114363102445710) (lf 138553901154406) (lf 114363102445710) (lf 114363102445710)) (lf 1630361895557480490) (lf 3359007))) (node (node (node (lf 5301739535) (lf 3522871) (lf 5301739535) (lf 5301739535)) (node (lf 1466419) (lf 136349106503696) (lf 1466419) (lf 1466419)) (lf 8120901705) (lf 16309174450)) (node (node (lf 3825393673) (lf 3391835) (lf 3825393673) (lf 3825393673)) (node (lf 172627285327898) (lf 138550679928886) (lf 172627285327898) (lf 172627285327898)) (lf 16980353181) (lf 13872528070710125199416)) (node (node (lf 270365) (lf 3457393) (lf 270365) (lf 270365)) (node (lf 129207314800843) (lf 136354072559706) (lf 129207314800843) (lf 129207314800843)) (lf 1612345848116297798) (lf 3162371)) (node (node (lf 3020251149) (lf 3383707) (lf 3020251149) (lf 3020251149)) (node (lf 16174948559) (lf 138554169589866) (lf 16174948559) (lf 16174948559)) (lf 68727060930667) (lf 3490079)))) (node (node (node (node (lf 13355835527) (lf 3408175) (lf 13355835527) (lf 13355835527)) (node (lf 97318524510375) (lf 3539327) (lf 97318524510375) (lf 97318524510375)) (node (lf 133055269986450) (lf 138554706460786) (lf 133055269986450) (lf 133055269986450)) (lf 13577380161132188991568)) (node (node (lf 82208726765350394861289480) (lf 3522875) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 1396146674501828630) (lf 131951865233436) (lf 1396146674501828630) (lf 1396146674501828630)) (lf 12765570287405265141786) (lf 2040039)) (node (node (lf 6107144219) (lf 3359079) (lf 6107144219) (lf 6107144219)) (node (lf 1515697) (lf 136351925076026) (lf 1515697) (lf 1515697)) (lf 778327) (lf 14020102025498824900700)) (node (node (lf 160532187676712) (lf 3539315) (lf 160532187676712) (lf 160532187676712)) (node (lf 12322848423588720623686) (lf 1982578) (lf 12322848423588720623686) (lf 12322848423588720623686)) (lf 66528037642343) (lf 3449251))) (node (node (node (lf 13624270987) (lf 3277107) (lf 13624270987) (lf 13624270987)) (node (lf 96218677297294) (lf 113259361976336) (lf 96218677297294) (lf 96218677297294)) (lf 12617996333166656897046) (lf 1974480)) (node (node (lf 188435) (lf 3342661) (lf 188435) (lf 188435)) (node (lf 66524279136309) (lf 1425454) (lf 66524279136309) (lf 66524279136309)) (lf 1810525) (lf 1990871)) (node (node (lf 1288047087359016974) (lf 3359083) (lf 1288047087359016974) (lf 1288047087359016974)) (node (lf 1630279) (lf 126458199326806) (lf 1630279) (lf 1630279)) (lf 14832771233) (lf 2072796)) (node (node (lf 126456052375686) (lf 3449251) (lf 126456052375686) (lf 126456052375686)) (node (lf 114912858300559) (lf 131956831289446) (lf 114912858300559) (lf 114912858300559)) (lf 59930565173291) (lf 3383707))) (node (node (node (lf 24740957921293) (lf 3424567) (lf 24740957921293) (lf 24740957921293)) (node (lf 11879702673) (lf 128652524994576) (lf 11879702673) (lf 11879702673)) (lf 1777753) (lf 1666395641519816786)) (node (node (lf 5838921751) (lf 3359063) (lf 5838921751) (lf 5838921751)) (node (lf 8120639529) (lf 131953610063926) (lf 8120639529) (lf 8120639529)) (lf 68725718491165) (lf 1761463)) (node (node (lf 1288081172622131214) (lf 3375473) (lf 1288081172622131214) (lf 1288081172622131214)) (node (lf 1663051) (lf 1785946) (lf 1663051) (lf 1663051)) (lf 63229100089443) (lf 8658067569)) (node (node (lf 129205167055019) (lf 3391869) (lf 129205167055019) (lf 129205167055019)) (node (lf 1712209) (lf 131957099724906) (lf 1712209) (lf 1712209)) (lf 1925322) (lf 3408159))) (node (node (node (lf 43433863553039) (lf 3391803) (lf 43433863553039) (lf 43433863553039)) (node (lf 63225878470707) (lf 138548129792016) (lf 63225878470707) (lf 63225878470707)) (lf 16711885015) (lf 68727597867123)) (node (node (lf 1269787) (lf 3490139) (lf 1269787) (lf 1269787)) (node (lf 1414162721943142426) (lf 117660227125306) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 6376087639) (lf 13872528070710125068344)) (node (node (lf 2214830097) (lf 3482023) (lf 2214830097) (lf 2214830097)) (node (lf 119860593516682) (lf 138553095848026) (lf 119860593516682) (lf 119860593516682)) (lf 1612345848116297766) (lf 3260675)) (node (node (lf 1433647) (lf 3408255) (lf 1433647) (lf 1433647)) (node (lf 14027448465) (lf 133057014022256) (lf 14027448465) (lf 14027448465)) (lf 68727060930637) (lf 3522847)))))
set_option maxRecDepth 65536 in
private def p1761645 : Prog := (q (q (q (q (q (q (q (q (w 0x14a123c27d048d 0x9bc136430b8096 0x9b4137825a861b 0x9b60b381ba84b7) (w 0xc3e0f7827b03a5 0x9a213dc27d04f5 0x59c136815d048e 0x9ee13d8268848f)) (q (w 0xc4e136831183a6 0x95a18ac0dd0251 0x7b40ff431784fa 0x7c612181f083ff) (w 0x74a18cc06d0101 0x7f40f58285850a 0xc7602580548637 0x8ca041c0730105))) (q (q (w 0x90c11a431f84be 0x79c10b420d841a 0x8960f58224846b 0x7dc190c279043d) (w 0x896112823e8647 0x80c06681e5045d 0xa0614081d2864b 0x86a105c1e90415)) (q (w 0x86e0fe80a903d6 0x7e411cc26f0471 0x9a413e8236864f 0x7d618b81f4846f) (w 0x9da10dc21b009d 0x7ac0fe427784f2 0x19c0f2820283d7 0x7f613c823c83cb)))) (q (q (q (w 0xb32101c31f03f5 0x59c0b04329828e 0x15e18d805682c3 0x93a12ec1e904b9) (w 0xcb6134832b84fa 0x884132c26f04c9 0xc5e18b824e8443 0x98612b827d04c1)) (q (w 0x70210ac2790429 0xc5c0b9427d84d2 0xa6c0d78290865f 0x9ae13b826a8663) (w 0x4100827303b9 0x9d40e541dd80ce 0x98e13c82628403 0x9ce17981b305a5))) (q (q (w 0x9cc0d381a9059d 0x6940d482d084e7 0xc140d782d2859f 0xc8412442cf859e) (w 0x5ce12781728493 0x5ca127c27704b1 0x7b4113417383de 0x89e0b3827c83db)) (q (w 0x94212cc09f0175 0x55c167425184f2 0x5f40e6427384e6 0x62e0be818a84fb) (w 0x622125c26f0495 0x206040815f02de 0x2020b7c2150479 0x7a412b8209049a))))) (q (q (q (q (w 0x85c10c81ef03ce 0x2cc0b380a90426 0x20604a806d03a2 0x3c2033c32500cd) (w 0xd4029418981ba 0x9e40fb4147828e 0x74c13d81be83cf 0x9fa0f7c19f03d3)) (q (w 0x5bc053421383fa 0x5be082809f0246 0x38210ac3230179 0x4609581290022) (w 0x8f210bc17d02e1 0xa0c0e941e783ce 0x36402381248433 0x9360228052847b))) (q (q (w 0x74a029c31b00a5 0x9ee13c826f84fe 0x8ea117c22f0199 0x96c0c3423b8486) (w 0x8ac10e425b84da 0x74c0538287043b 0x3cc00380f0814f 0x542003c0f101aa)) (q (w 0xc440e040d5823e 0x8ae0b3815c81e7 0x93e0c3824f038d 0x2f410fc27b043d) (w 0x33611680cc84f7 0x8cc12f81fb00a9 0x8b6121823e83f7 0x5e40bb801301bd)))) (q (q (q (w 0x2ee10f80ba81bf 0x84e0e982130245 0x15210fc0d301cd 0x7641364233803a) (w 0x90e0a1830a847f 0x2123c1d9048d 0x78c00041e183c2 0x60ef800083c7)) (q (w 0x76a0e9c28703a5 0x9e40f941db8512 0x612a800083bf 0x3320f0c24103c1) (w 0x8a410240cd8482 0x78e11481e283e7 0x3c20b7c13f02dd 0x36410f4205819e))) (q (q (w 0x8061878200843f 0x6fe0df8237021d 0x3d4078800f01c5 0x3ec0fd80e8801f) (w 0x40c09540e3803a 0x6fa078c10f007e 0xc9c02840f5806e 0x3d605980f480a3)) (q (w 0x55c11f832d042d 0x5fc03340fb833e 0x2440c640678302 0x2b40dc80cb02ff) (w 0x6ec12b82690382 0xd402b41b984d2 0x37606e8176837f 0x4d602381350245)))))) (q (q (q (q (q (w 0x71a0e0c19f0401 0x41a0e3c19f02fa 0x4b20fdc12d0056 0x41c001802b01c2) (w 0x7ec09440038022 0xa0413281968057 0x41e06b820481c3 0x89a096c105021d)) (q (w 0x89405e41fb861e 0x5be01b816e8403 0x19a091c0490245 0x1520b4c16902d6) (w 0x61a0b5c0470286 0xc5c0c6420584c2 0x55c0cb417582ea 0x5400b81dc832f))) (q (q (w 0x9400d828e802b 0x3ae06980ea802f 0x89e14f819f0535 0x72203bc07702f1) (w 0x36409241c983ae 0x21610680848453 0x48a07ac11901e9 0x34044420d820a)) (q (w 0x40400b400d811a 0x7cc118401781fa 0x62e0eb818a83e7 0x4b2118c1d704f9) (w 0x50411e412d827e 0x5060a0821e827f 0x8ca09ac1430269 0x50c18e421f8292)))) (q (q (q (w 0x8de0ec83128467 0x93a0f7c1d503dd 0x524071423d83ae 0x6e60ec81b881c7) (w 0x57a0e3c1d9038d 0x4c03c415f82ae 0xc12009c17902ee 0xb5203cc2f102ce)) (q (w 0xbaa11fc2d1033e 0x90617482e7033e 0x93e15c819f0575 0x78a12ac1670379) (w 0x4b20f1c0430082 0x46411b425f8232 0x7060ea81c0846f 0xa8a0a6c14d0385))) (q (q (w 0x1541198261808a 0x70c0a5818e8467 0x12c130426d839e 0x9b4063819084c3) (w 0x9b601a82be818f 0x152100c2010249 0x2bc0f242798036 0x11415040af8162)) (q (w 0x2f4191805883cb 0x9560ec825480b3 0x86011802103c1 0xaba011c1570335) (w 0x41409a41e1811a 0x1b404280ea826b 0x66c11080be810b 0x8860be823c817f))))) (q (q (q (q (w 0x38a11ec06d02bd 0xafa13ec0d9008e 0x55c05f41e583ca 0x9fe00d8056817f) (w 0xb9a13cc2790521 0x8fc0e5428383de 0x8a211fc2d505a6 0x3c202ac05503ce)) (q (w 0xd414080530472 0xa0c1744053825e 0x79413c40f185d6 0x3ae0a280ea83cb) (w 0x6fa0a2c05f04f9 0x79e11381bf8036 0xa52113c1bf0515 0x6fc14d4229837e))) (q (q (w 0xa740df82d284fb 0x8401c8056837f 0x28410782110002 0xa0413281990146) (w 0x56c01a81108003 0x1140da82290002 0x89c0a380410086 0x7fc11c81e90376)) (q (w 0x74c14081e704d2 0x46413e80a5061e 0x24c02181dc8003 0x7ac00a802704f2) (w 0xc4017803d03e2 0x15c14280b5016e 0x56148801b03de 0x78c1178137047d)))) (q (q (q (w 0x9d408d811d04f2 0xc3c00a803103d6 0xa4400d8057050a 0x416a82a105a2) (w 0x18c03281bf0003 0x5606181b100b6 0x114136827f0519 0x7ac0f28147044e)) (q (w 0x18c0328015050a 0x93200ac1ab00b6 0x4640f44021806a 0x9e12082e9059a) (w 0xbe14e8061037d 0xa2a018c03504bd 0x2b4013403980c2 0x8e401882d6804f))) (q (q (w 0xb9c16682e90502 0x4bc09081528063 0x464166403d8382 0x464029404181e2) (w 0xbac166805d0382 0xc417480c1054a 0xf4175404385ce 0x9e01380ca807b)) (q (w 0x93201ec0150079 0xf4174405380ba 0x6e40da8078807b 0xaa409d815501ee) (w 0xbfc08c803500a6 0xf41688305058a 0x7ac1878031002a 0xba2018c043050a))))))) (q (q (q (q (q (q (w 0x201ec0ad0082 0xa94174805d0136 0xc401e80cb0182 0x17401c403d802a) (w 0x4c17140018002 0x4ec0aa80170106 0x5e160809100fe 0x5c16b825f05cd)) (q (w 0x5400082cd006a 0x26c01780310136 0x86410582810472 0x540138031007a) (w 0x4e40e740018356 0x48c09781ce802b 0x7f400a82d7020a 0xb0417382a504de))) (q (q (w 0x406180c5059a 0x5e00a82d68003 0x142000c1b10001 0xcbc0c54027808e) (w 0xc604c8190805f 0x41574039855e 0xba41208236807b 0x6d416682e105ca)) (q (w 0x60d880010072 0x10617780950529 0x9040de816705c1 0x6dc000404385ca) (w 0xf60db803c8003 0xb02028c0c30001 0x8616682a50042 0x82013c02704bd)))) (q (q (q (w 0x18c02d828503d6 0x83416b402180a2 0x554152812f0272 0x8b40dc80f7018a) (w 0xb041738285061e 0x46416681b102ce 0xb9416682e905c2 0x6dc02880010042)) (q (w 0x4018803c8003 0x34c1654001836a 0x8e08280228043 0x4b4088802105e1) (w 0xf60a482c88043 0x722028c14305ad 0x5f410b832b04ea 0x41c123405382ae))) (q (q (w 0xb8c120815701f6 0x5f412d405785ce 0x74417182eb0482 0xc5c0c3406182ce) (w 0x65a041c1d102e2 0x24e0e8817d040a 0xb9204ac1b70651 0xba2030c2e100c2)) (q (w 0xb8417282eb00ae 0x63c06a81b3022e 0xc5202bc1cf007a 0xf402b81890226) (w 0x18202bc32902a2 0x47c17480dd0366 0x14c1594061822e 0xad415e82b9049e))))) (q (q (q (q (w 0x86a029c095056e 0x13a050c06d0036 0x10400d818b03ea 0x2440174041852a) (w 0xabc047808d00e2 0xbe176817d0082 0x1060be81570105 0x9c4046825d02fd)) (q (w 0x2cc05081bd055e 0xbc0b38041052e 0x3dc172819f03a2 0x5d2017c0ff01fa) (w 0x23c04680710122 0x55c0b38081055e 0xbf417a8303053e 0x3f407b81d1005e))) (q (q (w 0x1c40b9402f81fe 0xabc0c3808f04ae 0xbe4183808102fa 0xbfc178833100f2) (w 0xec0048053005e 0x3f407b809503a2 0x782017c02d01fe 0x13c0c5801b0122)) (q (w 0x94c19581ff04ae 0xbec139829d042e 0xbc00483010612 0x45401680290076) (w 0xfc06b80ef01da 0x3fc04a812b0252 0x16c07b80610212 0xf402b80fd0366)))) (q (q (q (w 0xb840b380928013 0xb9c174824105c6 0x2408182e505d6 0x15c07e80f70366) (w 0x1840a981a9007a 0x15c06e80f701fa 0x14419481cf007a 0xac2004c329035e)) (q (w 0xba200dc0950166 0x71a00dc01b0352 0xba4171804304d6 0x37417282eb05ce) (w 0x6c0d481b3031e 0x4e409781d1007a 0x88200dc1af0012 0x90417082e302ce))) (q (q (w 0x37417282eb05d2 0xf407e81a90366 0x3dc0048139025e 0x14419481af0036) (w 0xa1200dc30f0013 0x12410040298012 0x1ac054402d8012 0x76417b402f8162)) (q (w 0x76416c403b85f6 0x2402a403d85ba 0x1060048280807f 0x492021c0090425) (w 0x24088404f8012 0x14e004810e80a3 0x3a202ac009024d 0x2407340578012)))))) (q (q (q (q (q (w 0x1e600480a680c3 0x74a040c00903d1 0x2413740838012 0x23e0048218811b) (w 0x48a049c00901e9 0x2407040958012 0x28e00482328143 0x2ea052c0090381)) (q (w 0x2402c40a78012 0x216004808480b3 0x7ea05ac00904f5 0x2407940b78012) (w 0x600480008177 0x9a010c0090041 0x8ec02840098012 0x14607e818e804f))) (q (q (w 0x1ba060c1a505cd 0x21206ac08b000a 0xa4c15782c9003e 0x26c04c80f701fa) (w 0x63c16682b10122 0x6a40d382e10322 0x75c17540858356 0x69c037409b85ca)) (q (w 0x160458089000a 0x152021c1050085 0x3540444055820a 0x15c101821e80df) (w 0x22e07b80568113 0x3460ac80d102b9 0x1d606d81f300e9 0x20206ac31f011d)))) (q (q (q (w 0x7404440818166 0x35606a81408113 0x9e06980270051 0x582014c1ab0001) (w 0x30418240db8216 0x22c0aa40e183aa 0x25c065408b863e 0x764174409780ca)) (q (w 0x6ac01480e785ca 0x3a60ea82ea8053 0x38418340ed85d2 0xb24028802881c3) (w 0x3be07680008053 0x22078c0510591 0x76405b4009806a 0x2602e8008816f))) (q (q (w 0x3a202ec01f01d5 0x3a617480010272 0x73a079c0c301dd 0xa62074c0ef01d2) (w 0x4a07ac29d03b2 0x2416a40fb8062 0xb7a07ec309055a 0x33207fc2dd03aa)) (q (w 0xa72066c1330262 0x4d2083c29f03aa 0x6c40fb80e103fa 0x75415582d302d6) (w 0x3a407f806300b6 0x4083801d036e 0x382085c02900ca 0x6dc08580fd0362))))) (q (q (q (q (w 0x407f8107003a 0x19403180e90052 0xd40da802081c3 0x3940d882d10232) (w 0x5ac0fc82390052 0xd60d882a88043 0xd401081b105b5 0x6dc031805b01d2)) (q (w 0xa407280de8043 0x24152403581d2 0x3a40db82cd05ae 0x5ea004c02100c6) (w 0x51401d80e301ae 0x19414e80290602 0x30c16380bd00e2 0x5ac0fb832101c2))) (q (q (w 0x18c155804700b6 0x86074800905ba 0xfc04480f90199 0xbea01dc04701b2) (w 0x60c0ed803b006a 0xaac14e82dd0042 0x16c07480290012 0x3840e2806500c6)) (q (w 0x7414940098002 0xa403280090043 0x9401c80e68013 0x22a01ac0010052) (w 0x2f40168223025e 0x12417180d900e6 0xa9406182c10026 0xd407480ef05ae)))) (q (q (q (w 0xa4004803900fe 0x31407680b48013 0x26004803900e6 0x22014c07f0025) (w 0xb0407d82e30096 0x2607980e905ae 0xd615581d9054d 0xe616181d9058d)) (q (w 0x6ac000800901cd 0x98410a80a28003 0xee04381648013 0x15a01fc1050125) (w 0x4f4152404b81b2 0x1ac06d80ba80c7 0x8740b380b1005e 0x90a017c1d90106))) (q (q (w 0x6403a40658066 0x2f4027807d0016 0x77c19081fd009a 0x6605980b68017) (w 0xb9a026c1ad05cd 0x1cc160404f835e 0x26a035c0c305c6 0x1ac039c0ed010a)) (q (w 0x1d600082b080d7 0x58c0d4810d0599 0x81c13181570336 0x82411a80ab0496) (w 0x2203ec06d0632 0x3d401a803900be 0x11401980588013 0x11604280ec8067)))))))) (q (q (q (q (q (q (w 0x27c0af82490171 0xac4012803280b3 0x31415282c10002 0x3c4022806b0186) (w 0xce04f807c804b 0x1b4019818500b1 0xb8c17282c105c2 0x1d4061802500d6)) (q (w 0x9407380c1034e 0x4a012c0250136 0x9403f809b0186 0xce00a809a8027) (w 0x92009c0850025 0x4c07680c30052 0x96064814c8027 0x19400e800b03ed))) (q (q (w 0xe407a803d0092 0x64c1588009006a 0x1c40128139029e 0x5b406180c50002) (w 0x25c02d8013025e 0x4c15780c902f2 0x1240b782cc8013 0xb0416b81a905ce)) (q (w 0xcc0d282a50562 0x30c0628001018e 0x2406580ad025e 0x260e7819101ce) (w 0x12412c822500a9 0xb5c17380d7059a 0xcc0d281770352 0x39c15282b10582)))) (q (q (q (w 0xabc00080090132 0x2606180c50026 0xb341708023002d 0x2417181a9034e) (w 0x26407381a505ce 0xb5a005c013055e 0x7b412c80490066 0xb9c04f800b04ce)) (q (w 0x31415280e7034a 0x2e00982af0132 0x1c40828049017d 0x1416682d705c2) (w 0x40d48033034e 0xb8c06282a5018e 0xabc0d282e70012 0x694173809f0026))) (q (q (w 0x64407340058016 0x4158800b000a 0x1603980c30582 0x6c417340098106) (w 0x4e0ce82e68017 0x72a00bc0050399 0x140c6401d800a 0x9600280788047)) (q (w 0x10200dc0050035 0x140464029800a 0xd6002808e8067 0xaa001c1950005) (w 0x14050402b832a 0xf60ca82408073 0x10a020c005014d 0x140134043800a))))) (q (q (q (q (w 0x11600280d4804f 0xfa02ac0050101 0x6c13a4005800a 0x9604f80248037) (w 0x10a01fc16702bd 0x8e401440598092 0x6c118405b825a 0x37c02282e28037)) (q (w 0xb92022c2d70592 0x1dc171801b0062 0x874054806d055e 0xb8401282c10012) (w 0x2b40d3812f05d6 0x260e180370182 0x70c00480c902a5 0x6ac15881a9059a))) (q (q (w 0x6e06182c08013 0x4bc09c82d700b2 0x30400481cf00c6 0xb5a004c1a9059a) (w 0x52c003402580b6 0x55c0b880d70252 0x40c17282e302fa 0xb24029805101ba)) (q (w 0xcc013823904a2 0x9400a82eb0052 0xac40048117006e 0x6a40d582e1059a) (w 0xba2003c0c1034e 0x154004c0070232 0xba400082b1004b 0x6003803d000e)))) (q (q (q (w 0x96003802505d1 0x3dc164805d055d 0x40402880990526 0x9e170818f0322) (w 0x2bc033824501a1 0x5f40b4802f0302 0xb8401382e5016e 0x92c00582b1009a)) (q (w 0x5c01a831f0052 0x4bc00e81a10346 0x1c174803304ee 0xbac00382e90232) (w 0x29402740018002 0x1c1748001059a 0xba2000c12f05d6 0x92002c007000a))) (q (q (w 0x95200bc007007a 0xb340d982e10166 0xf4014830d002e 0x6200bc00705d2) (w 0xb3400382e90012 0x5c026804f05c2 0x35c030400980ea 0x114069831f0056)) (q (w 0x2c0da82e1006a 0xb240c780f70002 0x42400482e500a2 0x3dc01080ea8017) (w 0xd418f82c9031e 0x33c01d82ae802f 0x5e402b8061003e 0x3dc015800301ae)))))) (q (q (q (q (w 0xb5a001c04d0592 0x13401e8003000a 0xd418f801705c2 0xa4c0c88001000e) (w 0xb94028818f0202 0x2c15881090012 0x35c01080568007 0xd418f82c902ee)) (q (w 0xb5c010804a800b 0x55c01c81030022 0xd418f800505c6 0x6cc02782e1007a) (w 0x3dc1648003059a 0xb940c7810100a2 0x600380010012 0x18c01981fd027d))) (q (q (w 0x5416b81cf025e 0x1ea001c2e30002 0x244037800d0186 0xabc00780f70046) (w 0x8ac11e8069019e 0xb840ab8167007e 0xba40db81b30562 0x974014824b000e)) (q (w 0xb2402882e5006a 0x400a82e30006 0xb3402380428007 0x73c09780630006) (w 0xe000801505ae 0x35c038802d0035 0x18c001817702f2 0x5416b81cf025e)))) (q (w 0x27400940038002 0x25402481030082 0xcc0fe80c30582 0x5409782d70006) (w 0x81cf00c6 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1761645 : (runProg 5 (evenMask 217) (s1761645,get4 s1761645 0) p1761645).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1.H3 := by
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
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
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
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
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h31 h55 h59 h61 h76 h79 h94 h95 h96 h97 h112 h114 h123 h125 h128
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
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u84 := (R u114 (R u82 Z909 82) 114)
  have u86 := (R u114 (R u82 Z912 82) 114)
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u100 := (R u114 (R u98 Z1737 98) 114)
  have u102 := (R u114 (R u98 Z1740 98) 114)
  have u106 := (R u114 (R u98 Z1742 98) 114)
  have u48 := (R u112 Z2435 112)
  have u50 := (R u114 Z2541 114)
  have u113 := (R u114 (R u98 (R u82 Z2577 82) 98) 114)
  have u116 := (R u114 (R u98 (R u82 Z2583 82) 98) 114)
  have u118 := (R u114 (R u98 (R u82 Z2586 82) 98) 114)
  have u122 := (R u114 (R u98 (R u82 Z2587 82) 98) 114)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u12 := (R u114 (R Z3933 u76 76) 114)
  have u17 := (R u114 Z4002 114)
  have u81 := (R u114 Z4004 114)
  have u33 := (R u114 Z4088 114)
  have good : Claims4 f s1761645 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3488,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R (R Z1151 u31 31) u55 55),Z3883,(R (R Z1151 u31 31) u55 55),(R (R Z1151 u31 31) u55 55)⟩,⟨(R u112 Z2057 112),Z4163,(R u112 Z2057 112),(R u112 Z2057 112)⟩,Z2768⟩,⟨⟨(R u15 Z314 15),Z3593,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R Z1256 u17 17),Z3950,(R Z1256 u17 17),(R Z1256 u17 17)⟩,(R (R (R Z2273 u76 76) u100 100) u106 106),Z2977⟩,⟨⟨(R u15 Z619 15),Z3756,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u96 (R u94 Z1529 94) 96),(R u114 Z4058 114),(R u96 (R u94 Z1529 94) 96),(R u96 (R u94 Z1529 94) 96)⟩,(R u63 Z2396 63),(R Z3096 u59 59)⟩,⟨⟨(R u15 (R u12 Z782 12) 15),Z3833,(R u15 (R u12 Z782 12) 15),(R u15 (R u12 Z782 12) 15)⟩,⟨(R (R Z1901 u97 97) u102 102),(R u114 Z4142 114),(R (R Z1901 u97 97) u102 102),(R (R Z1901 u97 97) u102 102)⟩,(R (R Z2619 u55 55) u59 59),Z3325⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3539,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1177 u95 95) u119 119),Z3891,(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨Z2170,Z4167,Z2170,Z2170⟩,(R Z2881 u55 55)⟩,⟨⟨(R u65 Z443 65),Z3613,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R (R Z1366 u31 31) u59 59),Z3958,(R (R Z1366 u31 31) u59 59),(R (R Z1366 u31 31) u59 59)⟩,(R (R Z2323 u111 111) u125 125),(R u127 (R u123 Z3050 123) 127)⟩,⟨⟨Z628,Z3786,Z628,Z628⟩,⟨(R u96 (R u94 Z1644 94) 96),(R u114 Z4107 114),(R u96 (R u94 Z1644 94) 96),(R u96 (R u94 Z1644 94) 96)⟩,(R u63 (R u15 Z2402 15) 63),(R (R Z3199 u30 30) u61 61)⟩,⟨⟨Z917,Z3858,Z917,Z917⟩,⟨(R Z1982 u55 55),(R u114 Z4150 114),(R Z1982 u55 55),(R Z1982 u55 55)⟩,Z2664,Z3335⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3560,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1182,Z3907,Z1182,Z1182⟩,(R Z2195 u59 59),(R (R (R (R Z2907 u116 116) u118 118) u119 119) u128 128)⟩,⟨⟨(R u15 (R u12 Z517 12) 15),Z3670,(R u15 (R u12 Z517 12) 15),(R u15 (R u12 Z517 12) 15)⟩,⟨Z1403,(R u114 Z4043 114),Z1403,Z1403⟩,Z2336,(R u127 (R u123 Z3057 123) 127)⟩,⟨⟨(R u15 Z746 15),Z3803,(R u15 Z746 15),(R u15 Z746 15)⟩,⟨Z1754,Z4121,Z1754,Z1754⟩,(R (R u112 (R Z2482 u111 111) 112) u128 128),(R u63 Z3235 63)⟩,⟨⟨Z1023,Z3862,Z1023,Z1023⟩,⟨(R (R Z2005 u111 111) u119 119),Z4155,(R (R Z2005 u111 111) u119 119),(R (R Z2005 u111 111) u119 119)⟩,(R (R Z2721 u55 55) u61 61),Z3397⟩⟩,⟨⟨⟨Z262,Z3577,Z262,Z262⟩,⟨(R u96 Z1217 96),Z3914,(R u96 Z1217 96),(R u96 Z1217 96)⟩,(R u12 Z2233 12),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨(R u15 Z530 15),Z3719,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),Z4047,(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z1469 u30 30) u31 31) u61 61)⟩,(R u112 Z2358 112),Z3086⟩,⟨⟨(R (R u15 Z750 15) u31 31),Z3827,(R (R u15 Z750 15) u31 31),(R (R u15 Z750 15) u31 31)⟩,⟨Z1866,Z4129,Z1866,Z1866⟩,(R (R (R Z2513 u17 17) u33 33) u50 50),(R u63 Z3269 63)⟩,⟨⟨(R (R Z1070 u81 81) u86 86),Z3875,(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨Z2018,Z4159,Z2018,Z2018⟩,(R (R (R (R Z2748 u113 113) u118 118) u119 119) u125 125),Z3463⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3496,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1153 u31 31) u55 55),Z3884,(R (R Z1153 u31 31) u55 55),(R (R Z1153 u31 31) u55 55)⟩,⟨Z2064,Z4164,Z2064,Z2064⟩,Z2859⟩,⟨⟨(R u15 Z317 15),Z3594,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u18 Z1290 18),Z3951,(R u18 Z1290 18),(R u18 Z1290 18)⟩,(R Z2299 u61 61),Z2978⟩,⟨⟨(R u15 Z620 15),Z3763,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u96 (R u94 Z1530 94) 96),Z4061,(R u96 (R u94 Z1530 94) 96),(R u96 (R u94 Z1530 94) 96)⟩,(R u63 (R u15 Z2398 15) 63),(R (R (R Z3123 u116 116) u122 122) u128 128)⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z3835,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R Z1903 u97 97) u102 102),(R u114 Z4144 114),(R (R Z1903 u97 97) u102 102),(R (R Z1903 u97 97) u102 102)⟩,(R (R Z2620 u55 55) u59 59),Z3327⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3540,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z1179 u95 95) u119 119),Z3896,(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,Z2179,(R Z2883 u55 55)⟩,⟨⟨(R u65 Z450 65),Z3620,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1367 u31 31) u59 59),Z3959,(R (R Z1367 u31 31) u59 59),(R (R Z1367 u31 31) u59 59)⟩,(R (R Z2325 u111 111) u125 125),(R u127 (R u123 Z3051 123) 127)⟩,⟨⟨(R u15 Z634 15),Z3787,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R u96 (R Z1657 u95 95) 96) u128 128),Z4111,(R (R u96 (R Z1657 u95 95) 96) u128 128),(R (R u96 (R Z1657 u95 95) 96) u128 128)⟩,(R u112 Z2472 112),(R (R Z3200 u30 30) u61 61)⟩,⟨⟨Z926,Z3859,Z926,Z926⟩,⟨(R Z1983 u55 55),(R u114 Z4152 114),(R Z1983 u55 55),(R Z1983 u55 55)⟩,Z2665,Z3337⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3572,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1185,(R u114 Z3911 114),Z1185,Z1185⟩,Z2198,(R (R (R Z2909 u118 118) u119 119) u128 128)⟩,⟨⟨(R u15 (R u12 Z518 12) 15),Z3684,(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨(R u12 Z1404 12),Z4044,(R u12 Z1404 12),(R u12 Z1404 12)⟩,Z2338,(R u127 (R u123 Z3061 123) 127)⟩,⟨⟨(R (R u15 Z747 15) u31 31),Z3809,(R (R u15 Z747 15) u31 31),(R (R u15 Z747 15) u31 31)⟩,⟨Z1763,Z4122,Z1763,Z1763⟩,(R (R u112 (R Z2484 u111 111) 112) u128 128),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨Z1038,Z3866,Z1038,Z1038⟩,⟨(R (R Z2008 u111 111) u119 119),Z4156,(R (R Z2008 u111 111) u119 119),(R (R Z2008 u111 111) u119 119)⟩,(R (R Z2724 u55 55) u61 61),Z3452⟩⟩,⟨⟨⟨(R u15 Z308 15),Z3578,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u96 Z1228 96),Z3915,(R u96 Z1228 96),(R u96 Z1228 96)⟩,(R u12 Z2239 12),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨(R (R Z559 u76 76) u79 79),Z3722,(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),Z4048,(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z1470 u30 30) u31 31) u61 61)⟩,(R u112 Z2359 112),(R Z3092 u59 59)⟩,⟨⟨Z777,Z3828,Z777,Z777⟩,⟨(R Z1875 u33 33),Z4130,(R Z1875 u33 33),(R Z1875 u33 33)⟩,Z2597,(R (R Z3290 u32 32) u48 48)⟩,⟨⟨(R (R Z1074 u81 81) u86 86),Z3880,(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨Z2021,Z4160,Z2021,Z2021⟩,(R (R (R Z2752 u113 113) u119 119) u125 125),Z3464⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z3525,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1154 u31 31) u55 55),Z3885,(R (R Z1154 u31 31) u55 55),(R (R Z1154 u31 31) u55 55)⟩,⟨Z2076,Z4165,Z2076,Z2076⟩,Z2877⟩,⟨⟨(R u15 Z320 15),Z3595,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1341,(R u114 Z3954 114),Z1341,Z1341⟩,(R Z2300 u61 61),(R u127 (R u123 Z3045 123) 127)⟩,⟨⟨(R u15 Z621 15),Z3774,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u96 (R u94 Z1542 94) 96),Z4062,(R u96 (R u94 Z1542 94) 96),(R u96 (R u94 Z1542 94) 96)⟩,(R u63 Z2399 63),Z3177⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z3837,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1958,(R u114 Z4146 114),Z1958,Z1958⟩,(R (R (R Z2643 u113 113) u116 116) u119 119),Z3328⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3542,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1180 u95 95) u119 119),Z3902,(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,Z2185,(R Z2884 u55 55)⟩,⟨⟨Z512,Z3639,Z512,Z512⟩,⟨Z1394,Z3960,Z1394,Z1394⟩,(R (R Z2326 u111 111) u125 125),(R u127 (R u123 Z3055 123) 127)⟩,⟨⟨(R Z695 u30 30),Z3789,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u114 Z4117 114),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩,(R u112 Z2474 112),(R (R Z3201 u30 30) u61 61)⟩,⟨⟨Z935,Z3860,Z935,Z935⟩,⟨Z1985,Z4153,Z1985,Z1985⟩,Z2700,Z3339⟩⟩,⟨⟨⟨Z249,Z3574,Z249,Z249⟩,⟨Z1192,Z3912,Z1192,Z1192⟩,(R Z2218 u111 111),Z2912⟩,⟨⟨(R u15 (R u12 Z519 12) 15),Z3686,(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨(R u12 Z1410 12),Z4045,(R u12 Z1410 12),(R u12 Z1410 12)⟩,Z2339,(R u127 (R u123 Z3062 123) 127)⟩,⟨⟨(R (R u15 Z748 15) u31 31),Z3823,(R (R u15 Z748 15) u31 31),(R (R u15 Z748 15) u31 31)⟩,⟨(R (R Z1796 u97 97) u100 100),Z4123,(R (R Z1796 u97 97) u100 100),(R (R Z1796 u97 97) u100 100)⟩,(R (R u112 (R Z2485 u111 111) 112) u128 128),(R u63 Z3265 63)⟩,⟨⟨(R Z1046 u17 17),Z3873,(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨(R (R Z2009 u111 111) u119 119),Z4157,(R (R Z2009 u111 111) u119 119),(R (R Z2009 u111 111) u119 119)⟩,(R (R Z2726 u55 55) u61 61),Z3460⟩⟩,⟨⟨⟨(R u15 Z309 15),Z3579,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1235,Z3916,Z1235,Z1235⟩,(R u12 Z2243 12),(R (R (R Z2963 u113 113) u122 122) u125 125)⟩,⟨⟨(R u12 Z573 12),Z3735,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R (R (R Z1471 u30 30) u31 31) u61 61),Z4049,(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R (R Z1471 u30 30) u31 31) u61 61)⟩,(R u112 Z2371 112),(R Z3093 u59 59)⟩,⟨⟨(R u15 (R u12 Z778 12) 15),Z3829,(R u15 (R u12 Z778 12) 15),(R u15 (R u12 Z778 12) 15)⟩,⟨Z1892,Z4131,Z1892,Z1892⟩,(R (R Z2615 u55 55) u59 59),Z3317⟩,⟨⟨(R u18 Z1082 18),Z3881,(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨(R u112 Z2045 112),Z4161,(R u112 Z2045 112),(R u112 Z2045 112)⟩,Z2755,Z3465⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z3538,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1156,Z3886,Z1156,Z1156⟩,⟨(R (R Z2114 u97 97) u106 106),Z4166,(R (R Z2114 u97 97) u106 106),(R (R Z2114 u97 97) u106 106)⟩,(R Z2880 u55 55)⟩,⟨⟨Z374,Z3596,Z374,Z374⟩,⟨(R (R Z1364 u31 31) u59 59),Z3957,(R (R Z1364 u31 31) u59 59),(R (R Z1364 u31 31) u59 59)⟩,(R Z2302 u61 61),(R u127 (R u123 Z3049 123) 127)⟩,⟨⟨(R u15 Z622 15),Z3784,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u96 (R u94 Z1643 94) 96),Z4063,(R u96 (R u94 Z1643 94) 96),(R u96 (R u94 Z1643 94) 96)⟩,(R u63 (R u15 Z2401 15) 63),(R Z3198 u61 61)⟩,⟨⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z3841,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R Z1979 u55 55),(R u114 Z4148 114),(R Z1979 u55 55),(R Z1979 u55 55)⟩,Z2652,Z3333⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3559,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1181 u95 95) u119 119),Z3906,(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,(R Z2193 u59 59),(R (R (R (R Z2906 u116 116) u118 118) u119 119) u128 128)⟩,⟨⟨(R u15 (R u12 Z513 12) 15),Z3641,(R u15 (R u12 Z513 12) 15),(R u15 (R u12 Z513 12) 15)⟩,⟨Z1398,(R u114 Z4027 114),Z1398,Z1398⟩,Z2329,(R u127 (R u123 Z3056 123) 127)⟩,⟨⟨(R (R u15 Z745 15) u31 31),Z3801,(R (R u15 Z745 15) u31 31),(R (R u15 Z745 15) u31 31)⟩,⟨Z1746,Z4118,Z1746,Z1746⟩,(R u112 Z2476 112),(R (R (R (R Z3224 u118 118) u122 122) u125 125) u128 128)⟩,⟨⟨(R (R Z967 u81 81) u84 84),Z3861,(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨Z1988,Z4154,Z1988,Z1988⟩,Z2707,Z3341⟩⟩,⟨⟨⟨Z261,Z3575,Z261,Z261⟩,⟨(R u96 Z1216 96),Z3913,(R u96 Z1216 96),(R u96 Z1216 96)⟩,Z2223,(R (R Z2933 u59 59) u61 61)⟩,⟨⟨(R u12 Z522 12),Z3716,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u12 Z1414 12),Z4046,(R u12 Z1414 12),(R u12 Z1414 12)⟩,Z2349,(R u127 (R u123 Z3063 123) 127)⟩,⟨⟨(R (R u15 Z749 15) u31 31),Z3826,(R (R u15 Z749 15) u31 31),(R (R u15 Z749 15) u31 31)⟩,⟨Z1852,(R u114 Z4126 114),Z1852,Z1852⟩,Z2499,(R u63 Z3266 63)⟩,⟨⟨Z1064,Z3874,Z1064,Z1064⟩,⟨Z2011,Z4158,Z2011,Z2011⟩,(R (R (R (R Z2747 u113 113) u118 118) u119 119) u125 125),Z3462⟩⟩,⟨⟨⟨Z310,Z3591,Z310,Z310⟩,⟨Z1248,Z3917,Z1248,Z1248⟩,(R u112 Z2255 112),Z2966⟩,⟨⟨Z618,Z3739,Z618,Z618⟩,⟨(R (R Z1473 u31 31) u61 61),Z4054,(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,(R u63 Z2394 63),(R Z3094 u59 59)⟩,⟨⟨(R u15 Z779 15),Z3830,(R u15 Z779 15),(R u15 Z779 15)⟩,⟨(R (R Z1900 u97 97) u102 102),Z4132,(R (R Z1900 u97 97) u102 102),(R (R Z1900 u97 97) u102 102)⟩,(R (R Z2616 u55 55) u59 59),Z3323⟩,⟨⟨Z1129,Z3882,Z1129,Z1129⟩,⟨(R u112 Z2046 112),Z4162,(R u112 Z2046 112),(R u112 Z2046 112)⟩,Z2767,Z3467⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1761645 ok1761645)
