import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
private def s2576655 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 15436914790) (lf 90119) (lf 90119)) (lf 133602945163411) (lf 6241869853) (lf 3440955)) (node (lf 26939175854093) (lf 33539064504349) (lf 136904835915977) (lf 3359083)) (node (lf 1269903) (lf 14564270279) (lf 16175177961) (lf 12214255640)) (node (lf 102815948431499) (lf 50033618214931) (lf 139104597410012) (lf 133052584837166))) (node (node (node (lf 4764852231) (lf 133056611369066) (lf 4764852231) (lf 4764852231)) (lf 34638441930803) (lf 193522637176912) (lf 3457353)) (node (lf 14161436819) (lf 1548465) (lf 1630362445917470762) (lf 3391859)) (node (lf 1876137) (lf 129207314784459) (lf 1099011914909499570) (lf 548892)) (node (lf 90673421238059478307651596) (lf 1744981) (lf 3260675) (lf 12482797626))) (node (node (lf 1812062219) (lf 100617260679318) (lf 1908965) (lf 3391829)) (node (lf 14429905047) (lf 1646787) (lf 68727060930637) (lf 3187075)) (node (lf 127005338427527) (lf 15906480331) (lf 136905641320661) (lf 12483584058)) (node (lf 97318524510375) (lf 188022327492630) (lf 3490077) (lf 1876035))) (node (node (lf 1155085) (lf 34638576115739) (lf 15504007335) (lf 3490145)) (node (lf 14698111123) (lf 6912794631) (lf 9298226494919463764140) (lf 11677319184)) (node (lf 15637749927) (lf 7583965201) (lf 136904835801273) (lf 16241680498)) (node (lf 11879702697) (lf 136354006204616) (lf 3457327) (lf 15369683030)))) (node (node (node (node (lf 1138823) (lf 16108003440) (lf 1138823) (lf 1138823)) (lf 1089971177395601554) (lf 8389369885) (lf 3162431)) (node (lf 10035389090457605750792) (lf 68723570810909) (lf 136905372803241) (lf 3506539)) (node (lf 352291) (lf 15638143177) (lf 1085497268139327664) (lf 14362001432)) (node (lf 129205167022219) (lf 102158438002440724053245970) (lf 1056831) (lf 12214362166))) (node (node (node (lf 11208417415) (lf 136355548954736) (lf 11208417415) (lf 11208417415)) (lf 11437260579666835947558) (lf 106994141352965631956762658) (lf 3391821)) (node (lf 46731190542357) (lf 581699) (lf 15906726091) (lf 3539315)) (node (lf 30239724216359) (lf 981896882577490058) (lf 66528306159701) (lf 1875996)) (node (lf 12685025453) (lf 7852499029) (lf 3449251) (lf 12483076154))) (node (node (lf 5033517067) (lf 66524279136281) (lf 57731273482279) (lf 3424599)) (node (lf 1261021641035644936) (lf 1745097) (lf 139104396091627) (lf 3416479)) (node (lf 8486322021408760414342) (lf 8707854109071898132620) (lf 1117027414004498644) (lf 14362632278)) (node (lf 11745452199) (lf 119311441748119) (lf 3227941) (lf 15436636262))) (node (node (lf 11543879818) (lf 11584825526706189451290) (lf 66528037642343) (lf 3309923)) (node (lf 120409073868947) (lf 118210990497927) (lf 1974447) (lf 1597456)) (node (lf 12416524425) (lf 7583965201) (lf 1121530463204868280) (lf 16912769148)) (node (lf 1080961229026328744) (lf 1558296054712582170) (lf 3162419) (lf 133055269191766)))) (node (node (node (node (lf 1204363) (lf 16912449637) (lf 1204363) (lf 1204363)) (lf 7852171315) (lf 138553297944788) (lf 3547567)) (node (lf 5570224147) (lf 139100906021037) (lf 8855486620552901755048) (lf 3342701)) (node (lf 1400995) (lf 6107537483) (lf 1666395641519685682) (lf 16107044888)) (node (lf 8633913990596238000266) (lf 133605361361107) (lf 1056893) (lf 12214640694))) (node (node (node (lf 1122313) (lf 138555109113976) (lf 1122313) (lf 1122313)) (lf 11437260579116744491030) (lf 8929260084949279064226) (lf 3440975)) (node (lf 47830433718291) (lf 1630403) (lf 15772442795) (lf 3342709)) (node (lf 88858040197222780681601030) (lf 6241755211) (lf 64329148440629) (lf 16241279004)) (node (lf 1433647) (lf 14832804051) (lf 3383707) (lf 131953878499386))) (node (node (lf 13624254603) (lf 12416639145) (lf 1612345848116297766) (lf 3359067)) (node (lf 1269787) (lf 1876181) (lf 139104127639725) (lf 3408255)) (node (lf 3825541159) (lf 183623811153934) (lf 66528306077753) (lf 1335397)) (node (lf 1450033) (lf 118761685827734) (lf 3162407) (lf 16107724912))) (node (node (lf 1140973579) (lf 103916399583387) (lf 66527500754985) (lf 3424615)) (node (lf 33537051025421) (lf 1035937878814244998) (lf 131957100691630) (lf 15435874320)) (node (lf 58827831877675) (lf 1728595) (lf 14020102025498824900700) (lf 13087653934)) (node (lf 63225878454323) (lf 121510733373595) (lf 3408183) (lf 15369715802)))) (node (node (node (node (lf 1597587) (lf 133056342933606) (lf 1597587) (lf 1597587)) (lf 7852236853) (lf 23623073872) (lf 3342661)) (node (lf 12013723795) (lf 4228341807) (lf 59930565173323) (lf 3457393)) (node (lf 10773348927599370633250) (lf 7181393995) (lf 133605898215603) (lf 1335324)) (node (lf 4094009387) (lf 8929206034056162730178) (lf 3162371) (lf 131953610063926))) (node (node (lf 11275411590) (lf 828762948696850582) (lf 860261) (lf 3162451)) (node (lf 12282159251) (lf 630857) (lf 62129722712141) (lf 3424633)) (node (lf 100616656707719) (lf 7315496973) (lf 112434528969722038816768052) (lf 11678277678)) (node (lf 11142049619144025096206) (lf 14564368533) (lf 3424537) (lf 14362001475))) (node (node (lf 11476885643) (lf 136351858475176) (lf 128108608643271) (lf 3375457)) (node (lf 50029725442059) (lf 6912811079) (lf 139104127393965) (lf 3539327)) (node (lf 7046897705) (lf 7583965261) (lf 1693423836756508728) (lf 15704342563)) (node (lf 62125695672337) (lf 1117012018962530504) (lf 3506477) (lf 16912449603))) (node (node (lf 11745222795) (lf 103366643826842) (lf 62129453998121) (lf 3178857)) (node (lf 10478164998020038606868) (lf 7047028807) (lf 13577380161132188991568) (lf 16643981328)) (node (lf 90067113590792198824411146) (lf 63228026200147) (lf 139104664527069) (lf 15369355310)) (node (lf 63225878437907) (lf 990912328639266970) (lf 3522871) (lf 133055537627226))))) (node (node (node (node (node (lf 286727) (lf 15704342629) (lf 286727) (lf 286727)) (lf 133603213598867) (lf 68725718605853) (lf 3473723)) (node (lf 26939175854089) (lf 68723570860085) (lf 136904835915945) (lf 3391851)) (node (lf 1237135) (lf 15638012103) (lf 16175177905) (lf 12482723864)) (node (lf 129205167038635) (lf 63227757748243) (lf 139104597409980) (lf 136351119769646))) (node (node (node (lf 10134610055) (lf 136355146301546) (lf 10134610055) (lf 10134610055)) (lf 34638441930791) (lf 1859683) (lf 3162443)) (node (lf 7748434236364146507923) (lf 1515697) (lf 1630362445917274154) (lf 3424627)) (node (lf 1876141) (lf 120410282221707) (lf 133605831098546) (lf 1597468)) (node (lf 11879686315) (lf 6241820755) (lf 3293443) (lf 13087752250))) (node (node (lf 2885804043) (lf 1515577) (lf 1941733) (lf 3424597)) (node (lf 118209782145159) (lf 1679555) (lf 68727060930605) (lf 3219847)) (node (lf 127005875298439) (lf 14832771277) (lf 139104664576213) (lf 1335363)) (node (lf 97318524510351) (lf 188022327394326) (lf 3522845) (lf 1597541))) (node (node (lf 15944059559947) (lf 11584834534455804051498) (lf 15503777959) (lf 3514795)) (node (lf 12550627467) (lf 56630687883271) (lf 9298240007367613317292) (lf 12214255632)) (node (lf 12416589993) (lf 7583965261) (lf 136905574121688) (lf 16643981347)) (node (lf 16174686383) (lf 1794139) (lf 3506479) (lf 126458199326806)))) (node (node (node (node (lf 1204359) (lf 16242221170) (lf 1204359) (lf 1204359)) (lf 1089973376418857106) (lf 139103053766869) (lf 3211583)) (node (lf 10035389090457605734408) (lf 68723570745373) (lf 136904835670185) (lf 3539307)) (node (lf 417827) (lf 14564270217) (lf 1990771) (lf 14630469656)) (node (lf 6862972516324592599178) (lf 102158438020455122562727954) (lf 25636634686) (lf 13087719478))) (node (node (node (lf 13355901063) (lf 138554572243056) (lf 13355901063) (lf 13355901063)) (lf 11437260579666835947542) (lf 106994141370980030466244642) (lf 3457357)) (node (lf 1736853) (lf 614467) (lf 15906726059) (lf 3178869)) (node (lf 30239724199943) (lf 1053954476615417994) (lf 66528306159669) (lf 15435874332)) (node (lf 15906250925) (lf 7852433429) (lf 3482023) (lf 15369453626))) (node (node (lf 9597722763) (lf 66524279119897) (lf 57731273252903) (lf 3473751)) (node (lf 1261038683667218452) (lf 1876169) (lf 132507057873101) (lf 3506557)) (node (lf 8486322024707295297670) (lf 5436432455) (lf 1135041812513980628) (lf 14630469667)) (node (lf 11745452175) (lf 119311441649815) (lf 3260709) (lf 15704342595))) (node (node (lf 13691363466) (lf 11584834533905444192282) (lf 62129454243913) (lf 3342691)) (node (lf 120409073868939) (lf 127008023044231) (lf 1925351) (lf 14362001424)) (node (lf 15637881001) (lf 14027423944) (lf 136904768684216) (lf 100067235512366)) (node (lf 1466419) (lf 1558295504352788506) (lf 3309875) (lf 136353804124246)))) (node (node (node (node (lf 1335435) (lf 16913309820) (lf 1335435) (lf 1335435)) (lf 4094107701) (lf 138553297944780) (lf 3178821)) (node (lf 5570256915) (lf 16980091053) (lf 9150634525732254580904) (lf 3285391)) (node (lf 1466531) (lf 7181279307) (lf 1666395090623021106) (lf 16643981336)) (node (lf 8633913991695749628042) (lf 133605361377491) (lf 8658034801) (lf 15369420854))) (node (node (lf 13745036271623) (lf 101717107957927) (lf 8929278099347788546210) (lf 3457359)) (node (lf 30238247673863) (lf 1663171) (lf 1062978719843958954) (lf 3252619)) (node (lf 88859811120682653817520134) (lf 7315497035) (lf 68727597867093) (lf 16643981340)) (node (lf 26941189349391) (lf 16443416787) (lf 3375377) (lf 133053390143546))) (node (node (lf 10403045515) (lf 16711622839) (lf 1612345848116068390) (lf 3391835)) (node (lf 32437539397651) (lf 1026937276964864194) (lf 130307900154029) (lf 3441023)) (node (lf 7046766631) (lf 183623811121166) (lf 1693423836756607080) (lf 1876131)) (node (lf 26941189333009) (lf 118211594469526) (lf 3211559) (lf 16241942642))) (node (node (lf 25839664226311) (lf 102816351084699) (lf 57731273269289) (lf 3457383)) (node (lf 51131384569883) (lf 1035945575395639430) (lf 1974385) (lf 15704342544)) (node (lf 58826892337163) (lf 50033618231379) (lf 14020102025498824900668) (lf 117659421818926)) (node (lf 32439284424723) (lf 120960977617098) (lf 3424567) (lf 126458467762266)))) (node (node (node (node (lf 873787397950750854) (lf 136354877866086) (lf 873787397950750854) (lf 873787397950750854)) (lf 7852171285) (lf 23623368796) (lf 3211591)) (node (lf 14161207443) (lf 4228309039) (lf 59930565173291) (lf 3482023)) (node (lf 1384611) (lf 6107521035) (lf 134156727894226) (lf 11677319196)) (node (lf 4094042157) (lf 8043744303020015894674) (lf 3187075) (lf 133053121708086))) (node (node (lf 13422895238) (lf 101167352135846) (lf 893029) (lf 3277139)) (node (lf 14429642899) (lf 696393) (lf 62129722712109) (lf 3449251)) (node (lf 127005875314855) (lf 100344827939109294114947084) (lf 112434676543674628493180980) (lf 12214255651)) (node (lf 11142112670088899674126) (lf 16443482325) (lf 3490073) (lf 14362894422))) (node (node (lf 13624369291) (lf 1531963) (lf 15638257863) (lf 3408225)) (node (lf 50031738724379) (lf 56630687899719) (lf 9298240007368016167116) (lf 196624)) (node (lf 7046766601) (lf 663625) (lf 136905641238745) (lf 15704809578)) (node (lf 62125695639569) (lf 119311374647496) (lf 3359023) (lf 16913031292))) (node (node (lf 11745222791) (lf 103366643761306) (lf 108807751456828358694338600) (lf 3211625)) (node (lf 10478164998020038606860) (lf 7047028745) (lf 13577380161132188991536) (lf 16912449552)) (node (lf 102816082665643) (lf 50033483997203) (lf 139104664527037) (lf 126455514972206)) (node (lf 92484965266054652776169490) (lf 120410617757850) (lf 3211577) (lf 136354072559706))))) (node (node (node (node (node (lf 548871) (lf 15705350250) (lf 548871) (lf 548871)) (lf 837769598262853778) (lf 6241820701) (lf 3506491)) (node (lf 26939175837705) (lf 68723570860077) (lf 128108608430249) (lf 3441003)) (node (lf 10335993998) (lf 14564335817) (lf 16175145137) (lf 548888)) (node (lf 102816082649227) (lf 63228026183699) (lf 139104597278908) (lf 138550143057966))) (node (node (node (lf 11208351879) (lf 138554169589866) (lf 11208351879) (lf 11208351879)) (lf 34638307680279) (lf 63229100089443) (lf 3293515)) (node (lf 15944596496403) (lf 12617973936) (lf 1630361895557480490) (lf 3473779)) (node (lf 125355869667490) (lf 129206375243915) (lf 2007157) (lf 14362001436)) (node (lf 12684992683) (lf 7852433491) (lf 3326211) (lf 117660227125306))) (node (node (lf 5033287691) (lf 31339772813337) (lf 2007269) (lf 3359063)) (node (lf 963870385950048390) (lf 1745091) (lf 68726792233005) (lf 3375485)) (node (lf 8486322024707362447522) (lf 14027432077) (lf 139104933028053) (lf 1597603)) (node (lf 11879702699) (lf 1540278906820018198) (lf 3178789) (lf 1876163))) (node (node (lf 24740957921293) (lf 11584834534455804051482) (lf 1044962122311188646) (lf 3539297)) (node (lf 14698111115) (lf 98531217821732469624815622) (lf 1974507) (lf 12482723856)) (node (lf 11879653513) (lf 7583965257) (lf 136905574121656) (lf 16644333688)) (node (lf 16174686381) (lf 1558296054712647754) (lf 3522863) (lf 128657222615126)))) (node (node (node (node (lf 1335431) (lf 16643981413) (lf 1335431) (lf 1335431)) (lf 3825639475) (lf 139103053766861) (lf 3277119)) (node (lf 1204243) (lf 12685107373) (lf 9150666052579048063176) (lf 3178861)) (node (lf 811043) (lf 8560262142083443769480) (lf 1666395641519816786) (lf 15435874328)) (node (lf 8633913991695816810658) (lf 120410953392339) (lf 8658067577) (lf 117659958689846))) (node (node (node (lf 13356032135) (lf 136355683172466) (lf 13356032135) (lf 13356032135)) (lf 11437233557518980268054) (lf 133606435250403) (lf 3359055)) (node (lf 1237015) (lf 680003) (lf 130307900137643) (lf 3277173)) (node (lf 56628540203047) (lf 1053962173196812426) (lf 68727329415253) (lf 15704342556)) (node (lf 15906349229) (lf 12544308438262509879316) (lf 3514795) (lf 126456320278586))) (node (node (lf 10403029131) (lf 66524279021593) (lf 56631493189671) (lf 3490135)) (node (lf 1261038683667218440) (lf 1745101) (lf 132507057873069) (lf 3359103)) (node (lf 1384489) (lf 5033746447) (lf 1135043461982748884) (lf 14631067738)) (node (lf 11745419407) (lf 118761685926086) (lf 3309861) (lf 15705071722))) (node (node (lf 1171471) (lf 103916399648939) (lf 62129454243881) (lf 3359079)) (node (lf 981886983751221386) (lf 1035945575462789314) (lf 1925295) (lf 14630469648)) (node (lf 8560118009301034123400) (lf 16107839692) (lf 1121530463204868280) (lf 102266258800686)) (node (lf 32439284441139) (lf 121510733439179) (lf 3424565) (lf 138552827412566)))) (node (node (node (node (lf 1597579) (lf 128658296356966) (lf 1597579) (lf 1597579)) (lf 3825639445) (lf 138553297895628) (lf 3260741)) (node (lf 5570453523) (lf 138551150198956) (lf 9150666052578913616040) (lf 3375473)) (node (lf 1859747) (lf 5167996939) (lf 134706483716275) (lf 16912449560)) (node (lf 1417261) (lf 120410953375891) (lf 1056889) (lf 126456051843126))) (node (node (lf 22541666230281) (lf 101717107957911) (lf 1876069) (lf 3490127)) (node (lf 47830433718279) (lf 1728707) (lf 1941613) (lf 3375481)) (node (lf 100617059377319) (lf 6241787981) (lf 68727597867061) (lf 16912449564)) (node (lf 34637904994319) (lf 14832836821) (lf 3490065) (lf 136351925076026))) (node (node (lf 11476787339) (lf 136901614297257) (lf 1612345298024710182) (lf 3490139)) (node (lf 50029725442067) (lf 1630279) (lf 139104396091597) (lf 3473791)) (node (lf 3825606697) (lf 183623408467982) (lf 13872528070710125199416) (lf 15435874339)) (node (lf 62125695688745) (lf 136903762043093) (lf 3162411) (lf 16643981379))) (node (node (lf 1140973575) (lf 846779546229620890) (lf 66528037642313) (lf 3506535)) (node (lf 10478020865789331144716) (lf 1646665) (lf 62129722695729) (lf 16107044880)) (node (lf 58827831894059) (lf 63227757764691) (lf 14020102025498824769596) (lf 119858445107246)) (node (lf 63225878470707) (lf 120960977617050) (lf 3473719) (lf 128657491050586)))) (node (node (node (node (lf 1105927) (lf 138553901154406) (lf 1105927) (lf 1105927)) (lf 93091568025198314593337364) (lf 193522637176912) (lf 3342663)) (node (lf 12013756563) (lf 1432179320012849198) (lf 59930564976683) (lf 3506545)) (node (lf 1417379) (lf 7181262859) (lf 134156727894194) (lf 12214255644)) (node (lf 7315267629) (lf 8929188018558074372242) (lf 3195139) (lf 136351656640566))) (node (node (lf 13423149193) (lf 101167352135830) (lf 958565) (lf 3293523)) (node (lf 12282159239) (lf 696397) (lf 68726792478797) (lf 3473785)) (node (lf 100617059360903) (lf 14027432139) (lf 112434676557187076642734132) (lf 12215148598)) (node (lf 11142112670088899641358) (lf 1761367) (lf 3522841) (lf 14630469699))) (node (node (lf 13624500363) (lf 34638710399019) (lf 15638257831) (lf 3440993)) (node (lf 10404224881745549475850) (lf 6912925767) (lf 9298240007368016167084) (lf 229392)) (node (lf 11879653543) (lf 925777) (lf 136905641238713) (lf 16107044899)) (node (lf 11215841098488869093392) (lf 136354006221012) (lf 3408175) (lf 119861129461846))) (node (node (lf 95667109314694) (lf 102816283967642) (lf 108807751488355205353373736) (lf 3309929)) (node (lf 10478164998020038557708) (lf 12101532530700077023240) (lf 13577380161132188794928) (lf 229400)) (node (lf 96218878664843) (lf 63227623530515) (lf 139104664395965) (lf 128654538260526)) (node (lf 102816619585683) (lf 1810525) (lf 3359035) (lf 138553095848026))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 16107044965) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1089973376620322978) (lf 6241755165) (lf 3522875)) (node (lf 10035389090457605750796) (lf 68723570860061) (lf 136905372803273) (lf 3457387)) (node (lf 319523) (lf 15638077641) (lf 132507057856721) (lf 1597464)) (node (lf 129205167055019) (lf 102157552558725185994768402) (lf 139104060407996) (lf 102266795671606))) (node (node (node (lf 13355835527) (lf 133057014022256) (lf 13355835527) (lf 13355835527)) (lf 34638307581975) (lf 106993846205060452603936802) (lf 3342667)) (node (lf 29139004497941) (lf 1597507) (lf 15906726115) (lf 3506547)) (node (lf 1368103) (lf 129207314768011) (lf 68727597867123) (lf 14630469660)) (node (lf 15906218155) (lf 5704933397) (lf 3350935) (lf 119859250413626))) (node (node (lf 5033385995) (lf 31339772715033) (lf 1892455) (lf 3408215)) (node (lf 31337759301653) (lf 1679561) (lf 110016824868412175078228012) (lf 3391869)) (node (lf 8486285992611741450374) (lf 15906611405) (lf 1135043461982863588) (lf 14362001443)) (node (lf 11879702695) (lf 119311441748167) (lf 3195173) (lf 15435874371))) (node (node (lf 42333143965709) (lf 11584834534455803985946) (lf 1908841) (lf 3162467)) (node (lf 14698373275) (lf 127008023060679) (lf 1974503) (lf 548880)) (node (lf 15637815465) (lf 5436416017) (lf 136905573990584) (lf 16912449571)) (node (lf 16174686377) (lf 1558296054712647706) (lf 3211569) (lf 131955757547606)))) (node (node (node (node (lf 1597575) (lf 16644874360) (lf 1597575) (lf 1597575)) (lf 4094074931) (lf 121510666338508) (lf 3350935)) (node (lf 1812127763) (lf 16980091067) (lf 9150666052579048063144) (lf 3244397)) (node (lf 1368227) (lf 1663051) (lf 1666395641519816754) (lf 15704342552)) (node (lf 8633859947400709554314) (lf 133605092925651) (lf 8658067569) (lf 119858981978166))) (node (node (node (lf 7305658333200028598407) (lf 138554706460786) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11437260579666835849238) (lf 8634112179769926238370) (lf 3408207)) (node (lf 30238247673875) (lf 811075) (lf 15772442827) (lf 3309941)) (node (lf 56628540137479) (lf 1679437) (lf 68727329415221) (lf 16107044892)) (node (lf 8707709976289488486540) (lf 14564368595) (lf 3547567) (lf 128655343566906))) (node (node (lf 11476770955) (lf 11511025036863824265240) (lf 1612345848116297798) (lf 3539287)) (node (lf 1261038683667202056) (lf 1876173) (lf 139104127639757) (lf 3383707)) (node (lf 3288670247) (lf 183623811153990) (lf 2039929) (lf 1876003)) (node (lf 792729753094504590) (lf 118761685926038) (lf 3326245) (lf 16107044931))) (node (node (lf 25839664226315) (lf 103916399648923) (lf 66527500755017) (lf 3408231)) (node (lf 33537051025429) (lf 963880284776317062) (lf 1892527) (lf 1875984)) (node (lf 1400875) (lf 16107839688) (lf 2072701) (lf 11677491246)) (node (lf 63225610018867) (lf 121510733439131) (lf 3506485) (lf 14630559834)))) (node (node (node (node (lf 1335443) (lf 131956831289446) (lf 1335443) (lf 1335443)) (lf 7852204085) (lf 193522637176912) (lf 3293509)) (node (lf 10403111059) (lf 4228341815) (lf 1925227) (lf 3441009)) (node (lf 335907) (lf 58829040082955) (lf 134706483585203) (lf 286748)) (node (lf 3288703019) (lf 133605092909203) (lf 1056881) (lf 128655075131446))) (node (node (lf 40133852274697) (lf 100617327796375) (lf 827491) (lf 3539279)) (node (lf 47832447000599) (lf 1859779) (lf 68727060930667) (lf 3408249)) (node (lf 96218610196615) (lf 7315628109) (lf 68727329169461) (lf 11677319203)) (node (lf 11142112670088899674150) (lf 16443449557) (lf 3522833) (lf 138550948364346))) (node (node (lf 13624270987) (lf 16711622825) (lf 15638257891) (lf 3318163)) (node (lf 32437539397643) (lf 5839069255) (lf 139104396091565) (lf 3506559)) (node (lf 7046832169) (lf 1712209) (lf 1693423836756607032) (lf 15436374118)) (node (lf 62125695688721) (lf 136903762043081) (lf 3309867) (lf 16644595832))) (node (node (lf 3154255887) (lf 103366643826858) (lf 66528037642281) (lf 3539303)) (node (lf 10478164980977407000588) (lf 5436416071) (lf 62129454063665) (lf 16241278992)) (node (lf 58827831861259) (lf 47834460741651) (lf 14020102025498287898684) (lf 11677769774)) (node (lf 63225610002451) (lf 120960977551514) (lf 3506487) (lf 131956025983066)))) (node (node (node (node (lf 1543626759) (lf 131957099724906) (lf 1543626759) (lf 1543626759)) (lf 1499191) (lf 23623368784) (lf 3424585)) (node (lf 14161240211) (lf 1548473) (lf 1630362445917470794) (lf 3359091)) (node (lf 1417385) (lf 99740291233316286277107722) (lf 134156727763122) (lf 12482723868)) (node (lf 7315365933) (lf 8929206032956583854226) (lf 3227907) (lf 138550679928886))) (node (node (lf 1138699) (lf 101167352037526) (lf 1876195) (lf 3342675)) (node (lf 14429642887) (lf 11953940565911115726914) (lf 68726792478765) (lf 3506553)) (node (lf 127005875364007) (lf 14832738507) (lf 139104933028083) (lf 12482723875)) (node (lf 11142112669538808283150) (lf 188022327492678) (lf 3244315) (lf 14631329882))) (node (node (lf 7453250302387237781643) (lf 34638710399003) (lf 15504007367) (lf 3473761)) (node (lf 12550627475) (lf 5839052807) (lf 8855504637150434525356) (lf 1335312)) (node (lf 12416524455) (lf 663569) (lf 136905641107641) (lf 16107462768)) (node (lf 11879702701) (lf 136354006221000) (lf 3440943) (lf 14362124374))) (node (node (lf 9346855575561) (lf 1548349) (lf 136905372803303) (lf 3342697)) (node (lf 1269911) (lf 14027399367) (lf 13577380161131920359472) (lf 11677319192)) (node (lf 129204361732267) (lf 63228026216531) (lf 139104127525053) (lf 131953073193006)) (node (lf 133603213631667) (lf 8389369947) (lf 3391803) (lf 15435874405))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x131a419c3930799 0xd741a748358876 0xaa4157844e906f 0x41c08684509073) (w 0x20f618282d29077 0x177a41fc6cf0cd9 0x1aec35c48418d76 0x1ae435d86969087)) (q (w 0x211e18283e0908b 0x19722edc6cf0bb5 0x212e35c88498d76 0x213e2ab884d883e) (w 0x162a428c4690aa5 0x1ad2429c5b10d9a 0x1b3c32c48558d9e 0x216636786cc90af))) (q (q (w 0x107c42dc58b0cb2 0x113c41f86b490bb 0x17f242fc46910a2 0xda437845fd8d9e) (w 0x16ac3394861902e 0x1ad2431c4550ce7 0x21962c5885990b2 0x1b34433c6cf0d29)) (q (w 0x21ae32c841e90d3 0x6da2dac6630b69 0x176c34a486d825a 0x1fdc200872e90df) (w 0x21ce36b858a90e3 0x21d62c585af0db1 0x6ea43bc369083d 0x80c00d487982ea)))) (q (q (q (w 0x1b042f4487b8226 0x21f606081048bd3 0x163429a82830ae5 0x75423b84fa8507) (w 0xbfc18283d090ff 0x219e433866c9103 0x220e2ac884509f5 0x160a442c46307a1)) (q (w 0x147a443c1a5034e 0x1b2432d48898a7e 0x1d2400d488b8d8e 0x1e400d47bb8f76) (w 0x22363b487db0f0a 0x1982447c5b10d89 0x1a6c31948918cc6 0x18d633186348c67))) (q (q (w 0x16a42f948938bc6 0x194636786508b53 0x16b430248958cb2 0x226636485fe912f) (w 0x6a44bc8970ca9 0x1b123a6c7bf0e9a 0x1f6c00d489b8ca2 0x1d0400d489d8ed2)) (q (w 0x169c30c47418f46 0x162a44fc5cf057e 0x21d42fc46d38da6 0x22862d585e090eb) (w 0x6a3a9c7530035 0xfca451c0e101ca 0x17da452c2b3056a 0x11142c048a78b5a))))) (q (q (q (q (w 0x1aec32448a98886 0x22b636786449157 0x1cf63c5873d0035 0x162c2f0869b0da9) (w 0x16bc2f245e1837a 0x22be20682d28bcb 0xf0c458c8ad0cb1 0x22d636486c69167)) (q (w 0x107245bc1610249 0x4922d6c5ad0cc2 0x204c3b4878503be 0x22e40f087849173) (w 0x1f843a481249173 0x22ee30982be8e93 0x22f622184450b05 0x1da640987690249))) (q (q (w 0x1dc445fc0e310f5 0xa6c3c588be9183 0x169c2e748bf9182 0x19141e145a78232) (w 0x230629f85668b9f 0xa3415281a304ed 0x15ac22288b69187 0x147245bc10f0ace)) (q (w 0x231e21f88c5888a 0x1962464c28f04f1 0x44c12045db8bb6 0x37c3a648cb821e) (w 0x412466c0e701c6 0x234607188cf80f2 0x234e15882b507a5 0x99446ac8990be1)))) (q (q (q (w 0x222c21048d78462 0x236e29f851c91b3 0x18b246ec0e10035 0x238632c88df8d9e) (w 0x1b2432948e386a6 0x158a472c6470ca7 0x16543ce48e78a7e 0x17ce42085f291d3)) (q (w 0x210640c837f0fe5 0x6a475c46908a5 0x6a476c7390ee2 0x206a465c8d31196) (w 0x111428d48ef8b2a 0x43c0a348f1887e 0x23ce33186d6828f 0x23d62cb85951051))) (q (q (w 0x23de22084450ac9 0x1a022d5c5ab0d31 0x47c12c46998d9e 0xc3c1b883fa91f3) (w 0x23f635d86a291f7 0x1b3c34f48ff8c02 0x5160af81449203 0x17c2481c9010d29)) (q (w 0x1a7a482c6a10d92 0x212c210488f911e 0x242635a8558920f 0x242e05f80bb0035) (w 0x1ada486c44309c1 0x17cc11446b7916a 0x1b042cc490f837e 0x46400385c51223)))))) (q (q (q (q (q (w 0x245629485569227 0x1ad2350c6c90d41 0x1a48bc50f1202 0x6a2ccc59b0b32) (w 0x12822cdc0bd0172 0x8c2340c5b10d02 0x24660fa826311aa 0x17fc48dc6c90bb9)) (q (w 0x247e1d88414923b 0x79c490c2950549 0x5d43c14923823e 0x39c1fa49258f6a) (w 0x16be2d78606924f 0x241c303c2490aad 0x24a60568104920f 0x10c608a843f0861))) (q (q (w 0x1442495c4090ae1 0x212c2ac492d920a 0x11a42ac44218842 0x24c62928580925f) (w 0x24ce292827f0b09 0x8a249ac36909fd 0x102c457493791aa 0x152249cc3f3115f)) (q (w 0x12d4498493b876e 0xfbc13d49318a1a 0x24fe2928584927b 0x3a41fa494187fa) (w 0x1a1e34d86869287 0x128a4a2c1f504c9 0x1b24341494782ea 0x160a4a5c5f11293)))) (q (q (q (w 0x1c224a6c4b50a4a 0xecc1ce494f8492 0x254e12882a492a3 0x1a124aac4b50b0d) (w 0x98a342c6a30d76 0x246c34146a38b5e 0x246e1dd85868d07 0x255e15982b507f5)) (q (w 0x108231cc6c10c71 0x188a210c36908d2 0x1f5c46e46238d82 0xa3c2c248dd8ff6) (w 0x256e0e884fc92b3 0x1a524aec4b70aed 0x7ac11e495f915a 0x28c1dc80aa92c3))) (q (q (w 0x2ae1c983fa8147 0x19c21dcc4b709f9 0xb41e946718d76 0xed416949638052) (w 0x259e18083ce92cb 0xfd242ac8550c59 0x2ec1e94969867e 0x25b6070810492d7)) (q (w 0x16c62d8869f0a19 0x73a34fc54b0ac5 0x1b24317496f834a 0x24c424f49718bfe) (w 0x119c29285629263 0x25d6233856a92e7 0x158c2b3816b0921 0x25e619383fa92ef))))) (q (q (q (q (w 0x90411e815f028d 0x1a5e34b84fe92f7 0xafc00389110c25 0x29401b80330c27) (w 0x244606580cd0152 0x25f627784ed085d 0x7b60f681f31225 0x6a0f9c57d0a99)) (q (w 0x111434f411b8236 0x7fc120469f8ac6 0x2606233856492ff 0x9ea4c1c1ff04f9) (w 0x227c08c4985851a 0x261e1db8580913f 0x9924c4c53f0b01 0x10fc217498b8b5e))) (q (q (w 0xbbe18082ee885f 0x104620882cd0825 0xf3a209c6630d39 0x2c03e498d8726) (w 0x103419083f6931f 0x264e1dd851a9323 0x1dea4cac39107ea 0xf5c2b1499785ba)) (q (w 0x5ac2b349998916 0x259c1e9499b8ac6 0x25a64b483fa92cf 0x155a4cec1ff0a45) (w 0x149c42cc58b10b2 0x268642d841a933f 0x162c1f286530da1 0xd412680cc9347)))) (q (q (q (w 0xc4418d8612934b 0xfcc02d832a934f 0x145c2a449a987ea 0x13861a384e09357) (w 0x1e1c4d6c0e704f1 0x238420b49af8532 0xd744d9c3511363 0x26de25b849e936b)) (q (w 0xf0c4dcc8b1083d 0xe041b986129377 0x26f6102852286e7 0x2136234884d0ab1) (w 0x106a4dfc3ff07d1 0x1a9a4e0c3e7112a 0x270e32a850d0cc6 0x1472209c4130cc1))) (q (q (w 0xd7427e49c583fe 0x27261ae841c938f 0xd3a4e5c8750455 0x273e20f89cd91c2) (w 0x162a453c8a70c99 0xd7c37046d58daa 0x274e264878493a3 0x1dfa4eac2570249)) (q (w 0x212420d49d393a6 0x16444e946498c92 0xd7427c48498b2e 0x27660c4898293af) (w 0x51a4edc3fd1341 0x10ac22749dd82ba 0x23cc32649df8cd2 0xb741e188f38b16))))))) (q (q (q (q (q (q (w 0x278e368858a93c3 0x173a4f2c4091341 0x1b2436845cf8d9e 0xafa368c58b0d8e) (w 0x196c20d46198c32 0x15c44f3c6c70d92 0x14942a1878507fe 0xffc1ae89d293d3)) (q (w 0x1b3c32c841b083e 0x115411383c293a7 0x198c36786750c8a 0x146a4f5c6610cb2) (w 0x215c20b49ed894e 0x219c22746cd8d9a 0x215e234835d09f2 0x27b2326c6630c99))) (q (q (w 0x21ea433c4b513d2 0xec0b649ef8312 0x9ac2d786d893e3 0xbc41e649f38b16) (w 0x1ce43b888a293eb 0x214442284f893ef 0x21163bd877f08d2 0x162c14b828f0ed9)) (q (w 0x18442fc49f98ed6 0xf3401583ce8bf3 0x219e433877493f7 0x219c1f983bb13d9) (w 0x1dfc1ae884490cf 0x219e2548866908b 0x13e44f6c413082d 0x1db24ffc35d13fb)))) (q (q (q (w 0x280613f828704ee 0x1dfa501c1e70549 0x16443c24a058b2e 0x21264248866940f) (w 0x2722433c9fb13e9 0x15c436386c90cb6 0x163c28d86c78a4a 0x3041e949f58f0a)) (q (w 0x282e12a856a9413 0x1dfc25a84a713e9 0x133c3c283ff0996 0x1de43b8884905a6) (w 0x119c4ea856493eb 0x1dfc3bc873913fa 0x2196432885093ab 0x8ec11e8029028d))) (q (q (w 0x27d41f98774941b 0x212416983470682 0x2752424c7790ee2 0x27563bf85970a2e) (w 0x1472363c5970d8d 0xd7436384a713aa 0x1b1e3bf8849096a 0xf9c4eac8950839)) (q (w 0x1e141ff86c693eb 0x25da363c4cf09a6 0x1b1c16983af0766 0x1b1e42487710ef2) (w 0x1e141ff859713fd 0x1e0c23484b5099e 0x27fe3bd877f0d8e 0xb7427c895f077d))))) (q (q (q (q (w 0xe3c3b9859706ba 0x1e0c23489ff05a6 0x1dc43bc877f0d8e 0x1dec4248371096a) (w 0xefc4e986448d8f 0x16441c7877305ba 0x1324265878505a6 0xdc43b887790d8e)) (q (w 0xefa363c77b1092 0x26e41df495f85ba 0x21241b882dd06ba 0x1e142c8877f0ef6) (w 0xe4416984cb099e 0xe4c3b987790ee2 0x132e42486c70eea 0x162a363c0e70ed9))) (q (q (w 0x22ac1e0484990d2 0x94411d48698cba 0x274e04d823c9373 0x132a4ffc4090e35) (w 0x1b244f144cb89d6 0x283e13385ff8bfe 0xac508c253047d 0x1dc450482f1005a)) (q (w 0x27bc19284b29427 0x9cc25943258036 0x9c41b8105061e 0xc9405f83d305aa) (w 0x1b3c3168a13137a 0x132c3b887390cb2 0xf4a192c77f0a46 0xc94005809905e2)))) (q (q (q (w 0x1dfc3b8835d082e 0x14fc3c283ff0a46 0x244437043258a36 0x119c2288223137b) (w 0x49438d82570aca 0xa5c3b688bf130a 0x1ddc39b876f0ed6 0x6c01f86ff0ef2)) (q (w 0x282405687390ee2 0x19d41e984230a2a 0x162c33286110b7a 0x105c33086630dae) (w 0x280438d48bf87fe 0x22fc28f85250aea 0x105c33086630d96 0x27e245fc32f07fe))) (q (q (w 0x198433186d71412 0x16042c183fd082e 0xbc445f87850a7e 0xc94258877b0996) (w 0xd743b8877905a6 0x26f438d48bf8efe 0x20dc11382230636 0x242c1e982d508aa)) (q (w 0x1ce439b876f0ed6 0x88e00487710eee 0x88c113c0c31421 0x19d42de862d0b16) (w 0x198c30886cf0dae 0x105c33086650cb2 0x88e4b1835d07fe 0x198c36b822713f1)))))) (q (q (q (q (q (w 0x160c1fe84170cc2 0x88c3c2853f0b02 0x1dec26588bf12c6 0xb4c1928423065e) (w 0x1bfc3bf835d0ef2 0xbc44b542238ee2 0x88e3b882230016 0x89a192c2970d8d)) (q (w 0xc943b588a312c6 0x1b5c3b887390b16 0xd7420b86610cc6 0x25a419083f307fa) (w 0x1dc416982230eea 0x1b32111c77f0ef2 0x7c003422786ba 0xf0c2d1831b0702))) (q (q (w 0x195c41b8353077e 0x1b3c334862d0c8a 0x105c4f586590856 0x89c2c5835d05ba) (w 0x125c3bb87370ede 0x1dcc3b5877b0efe 0x1b342c546c787fe 0xff436bc35d0d9b)) (q (w 0x25a4190832507e6 0x1dc416986c70eea 0x142c3b5877f0ef2 0x1b1e3bf85970446) (w 0x160c1fe822713f1 0x1b1c3c2853f1312 0x89e265877f0b2e 0x168c235865713bd)))) (q (q (q (w 0xe0400f800706e6 0xd4c1df83c30636 0x19d43168645106e 0x198432c86630d9e) (w 0x19161ae82dd082e 0x15ac363c1610921 0x1cdc3b786449147 0xcbc24b850b0eee)) (q (w 0x1dcc3bd877f0b2e 0xf6c2b548bf87fe 0x166c129823f0d8e 0xb4c4b4873901ca) (w 0x22fc3ba87790ee2 0x88c3bc877105a6 0x89e113877f0b2e 0xff445786450ee9))) (q (q (w 0x1dbc11387851312 0x125c28587770e6e 0x1dc4169832f0ef6 0x165c11187730ef2) (w 0x105a111c4cb0efe 0xafa113c3c31162 0x195c16c859b8c2e 0x46421185cd089e)) (q (w 0x14cc29a81550a36 0x21442ac84ff0a4a 0x198c35f86750d3a 0x27f420b84c30cc2) (w 0x185e1ae84690b26 0xffc3ba832107e5 0x1cdc3b7861707fa 0xb4c197877b0eee))))) (q (q (q (q (w 0x1e0c3bf87790ee2 0x153428d46618446 0x1aec0ce86968ceb 0x211434686b9098e) (w 0x199c29286c10aa6 0x1dbc211842b0a36 0x125c28587770e6e 0xd743bd84690b26)) (q (w 0xff42c044c78efe 0x14943678659082e 0x164c227885f0cda 0x1dfc1ae877b08d2) (w 0x1ae61f088668d2f 0x1a5a39cc2230ee2 0x1dec26582dd098e 0x1e143b98783065e))) (q (q (w 0x1dc416986610e72 0x154a111c2230ef2 0x54c23e44c79096 0x88a0a9c44f08aa) (w 0x238c20f422389ca 0x1dc41ea88668cc3 0x1b3c31688368e73 0x105c32286590622)) (q (w 0xed44c4878507fe 0x28144bb82dd06ba 0x1cdc3b784e50efe 0x125c28587790eee) (w 0x18b62a0877b0996 0x1dca32ac6630ca9 0x18b611187390c5a 0x25dc39cc3b507e5)))) (q (q (q (w 0xfea422c4e5095e 0x21143ba485f81d6 0x150428d87790c5a 0x273420b462d8446) (w 0xffc2608644908b 0x242e272877e917f 0x219c3b989e9117e 0x1dc43bb87370ede)) (q (w 0xedc3bd84970a16 0x25ae11185430f0a 0x242c41b885510a1 0xc3c433877305ba) (w 0x1dc44b5877507e6 0x14943bd862d0f06 0x215611183bb076e 0xffc30b84c113f9))) (q (q (w 0xfcc1ae84690eea 0x1dbc27284af0efe 0x18b43c187770e6e 0x16043c2851b0ef6) (w 0x132c42a8223076a 0x1dbc45f88568447 0xb743c187770e6e 0xa5c3b646178ee6)) (q (w 0x1dfc285861690af 0x1a5c3c246178ef6 0x108c3c184970c2e 0x1dcc16e84e50a36) (w 0xff44e446178ef6 0x196430b877507e6 0xb74227866d0d9e 0x219c3bf877308d2)))))))) (q (q (q (q (q (q (q (w 0x132c3b884e5095e 0x108c31687830ef6 0x88e11188550a36 0x219a265c5ff04c9) (w 0xff436645ff876e 0x19b613f82a48c2f 0x18b43c185950445 0x18b60b582a48447)) (q (w 0x88a34bc2dd069d 0x49c22846cf89d6 0x22fe129876a90ab 0x1f40824325864a) (w 0x25ae16a83529217 0x10c24dec2530acd 0x4542174431856e 0x82e089820a885f))) (q (q (w 0xe6a0a5c10f0295 0x11142a4439b856a 0x152e222854a8a93 0xbca219c1150865) (w 0xac417642f38562 0x826089820885db 0x62a1cfc2b5073d 0x4440c6418b8222)) (q (w 0x6460888190831b 0xca20c7c111031d 0xad41cc43298566 0xe7615a839c8733) (w 0xbc20a4c10f0291 0x11142a342f18562 0x81e08982068a8f 0x1532102c1130409)))) (q (q (q (w 0x4440c9454d888a 0x137e22184de8327 0xcb2195c2b30655 0x1104247432d8566) (w 0x1236220848c891f 0x1252248c4410921 0x110c27144958882 0x136e22184da89c7)) (q (w 0x124a26ec44309b9 0x43c0a244938882 0x254615a8950828b 0x25f249dc4451275) (w 0xac4177497d822a 0x26ae22289aa85df 0x21420f9c3bb03e5 0x10f429d48518b26))) (q (q (w 0xb9615482e48a77 0x11ea18fc2ab063d 0x10e423e447b8872 0x14f621e853c88fb) (w 0x7ea29cc43d0a71 0x41c09841fb8216 0xe2e156838a8263 0xe221c3c2ad070d)) (q (w 0x4240bc4389855a 0x4ce083813282f3 0x109a214c10d0851 0x4342154427821a) (w 0x181e2ca86068857 0x21fa43bc59710ed 0x253c3f5487f8b26 0x23763b288dc929f))))) (q (q (q (q (w 0x235a4dac5971369 0x165448348d7852e 0x269e15589a6920f 0x27f21b9c2ad06e5) (w 0x165442649cd8b2e 0x10862cb8420909b 0x1a2d1c5a3000d 0x167400345a58b4a)) (q (w 0x167e2cf80068b3b 0x462003c5a1000d 0x171c08c45a18b8a 0x171e2e481188b8b) (w 0x4622e4c5cb0231 0x17640d041198b9a 0x172e2f6821c8343 0xa7210ec5ef0439))) (q (q (w 0x182c14e45cd8c1a 0xa76304829c8bb3 0xbf215fc615057d 0x187c17e45ed8c42) (w 0x17be315833a85fb 0xeb219dc6290675 0x190c1d646098c82 0x162e36c858a875b)) (q (w 0x182219dc6c90675 0x1aec2dc46098d92 0x172e35d85ca8b73 0xeb217ec6bb05f9) (w 0x1a6c2f643ad8d76 0x17be34d85ee8bdb 0x17022ddc6630b75 0x18442db45c18cc6)))) (q (q (q (w 0x16f630885bc8b6f 0x199a2e1c6110b85 0x1b042e8460b8d82 0x175636085d48ba3) (w 0x167214ec6c10539 0x1b0c2e2459d8d86 0x167e359859e8b8b 0x1a2e3c6b30b8d)) (q (w 0x1a4c2e440078d26 0xafe34982be8b93 0x18f2306c6570c49 0x195c2d146118cae) (w 0x166e32b859a8b47 0x6a2d2c60f0b49 0x45400d410f821e 0x446088801a822b))) (q (q (w 0x6a089c1130035 0x1d0c00d411d823a 0x18563a8801a8c1f 0x6a30fc7570035) (w 0x1d7c00d46218ec2 0x18a638c801a8c4b 0x6a315c7650035 0x1b7c00d463d8eb6)) (q (w 0x3600681248037 0x492009c0130249 0x1d140924017802e 0x10a61578428824b) (w 0x10aa213c2af084d 0x10dc214442b855e 0x109e21b84268853 0x1d4a215c4370855)))))) (q (q (q (q (q (w 0xadc21746418f8a 0x10ce21f84328c87 0x26aa32bc43f12f9 0x11140f946638766) (w 0x45615b811483e7 0x1852153c2a70c1d 0x1f14092460f8f86 0x18563e4861e824b)) (q (w 0x189230fc7d30c41 0x1c8c31446218fa2 0x18a63eb862a8c4b 0x6a315c7cd0c79) (w 0xa6c4d7401b8dd2 0x199e2ca841e8c7b 0x18ba349c3190d2d 0xa5c45f46978ca6))) (q (q (w 0xa5c060876a8d37 0x1aee11a82048d67 0x44a360c0a10a39 0xe6a361c013001a) (w 0x268a360c51b0d82 0x11c444f46c98632 0x1574152447188de 0x8ec05e89dc8db3)) (q (w 0x1640c746df847a 0x2c04d897a8dd3 0x9e40d2818e8e33 0x1d0e008809f04fa) (w 0x17aa3a2c84909f9 0xc8c1fb45eb8b46 0x1d4e2fc822a8ea3 0x148a3abc3b11325)))) (q (q (q (w 0x1dfa3adc51d0766 0x6b426f475f89ce 0x212427c47618b0a 0x1f0e04d839a8ecb) (w 0x8fa3e2c4230a45 0x1540c747d38286 0x5c00688ec9093 0xdc428f48bf8026)) (q (w 0x1364374497d83d6 0x1f124c9c27904ee 0x268e0f587c586e2 0x26ae10080b90479) (w 0x1d124d7c28f0b0d 0xdc41e04745896e 0x277e17583d293bb 0x27a603a82e106a5))) (q (q (w 0x19ba4f5c385134d 0x13ac3be466f916a 0x1de412b88be93df 0x1ace359876c93f3) (w 0x1db24fec63306a9 0xc641f2469b8d36 0x256e25a895a9403 0x281605e80b911d9)) (q (w 0xf02504c3b30b09 0x166c33e4a13816e 0x285e2d2867e942b 0xfda50cc4eb0ef5) (w 0x28761878a1b81ce 0x287e26184c1113d 0x1602510c4b709f1 0x15142c047618ec2))))) (q (q (q (q (w 0x289616e844e9447 0xf9238cc0a10e31 0xb541e949c39386 0x28a62a48580944f) (w 0x107a1c4c2bb0711 0x1de445f4a2b9122 0x28b601082e4917f 0x28a44c3c3b5130d)) (q (w 0x28be25b85709453 0xf9416a83710799 0xe7a519c8371463 0x28d61e883cd0136) (w 0x28b61a88a2d069d 0x14ea1a5c34b089d 0x146a51bc559042e 0x154a51cc543071e))) (q (q (w 0x4c422a4a37946e 0x11400f85a49477 0xe2a51ec353069e 0x28fe1df83c30122) (w 0x2441c58a3d0c7d 0x1b3a048c3bf0786 0x1de43b882d30722 0x290e1ae885c9483)) (q (w 0x143c2868095070d 0xd3c022831e870f 0x274420f4a4586a6 0x107a523c8731122) (w 0x30c4ef4a4986ba 0xcdc198849e93bf 0xcde2d3867e8663 0x28ba525c9e70ae9)))) (q (q (q (w 0xc3c1a84a4d8a4e 0x2946147827a949f 0x294e2c2851704f1 0x106a52ac05d0655) (w 0xbac1e8486990d2 0x2966104827c94af 0x296e1fb809f0739 0x142252ec09d0479)) (q (w 0x2843a14a5f896a 0x298616e83c28e87 0x298e13c81a30dd1 0x2996146818304f5) (w 0xd661ac84c109f1 0x299e16482ff1469 0x27c534c32b07ed 0x29ae4d4839d0022))) (q (q (w 0x1592536c1ff0475 0x188c45d4a6f8a4a 0x94c1524a71948a 0x222e445857694e7) (w 0x29d62048287083a 0xfdc1b8830f1261 0x82c120493187ea 0x29e605e814314ef)) (q (w 0x25ae1e8806d12d5 0x29ee1eb83d505a5 0x20f253ec0590315 0x159a41ec3b50686) (w 0x296c1f94a7f8a96 0x1344148858694b7 0x161c13884b29503 0x2a0e1908991099e))))))) (q (q (q (q (q (q (w 0x9dc13d809d0411 0x2a1e255857b150b 0x2a0c544c4eb0861 0x2a362d286269517) (w 0x2a3e2d085d502f1 0x2a4636988fd0a19 0x16ac2b8897309f1 0x25ce32d88b50cbe)) (q (w 0x1daa549c4831415 0x12ca54ac6ff016e 0xde44f54a97861e 0x2a661bf895e93d7) (w 0x60c13b48f391e6 0x22bc4c44a9b83fe 0xd7425b89cc953b 0x237c3288a32939b))) (q (q (w 0x2a7e129856a9467 0x2a8629c82bb08f5 0xd061a3834107e5 0x29ea551c40d1311) (w 0x1a721a0c3930682 0xd0c1694a2b9456 0x2a9e0ff8278954b 0x18343bf835d1489)) (q (w 0x113c215866909ca 0xefc32586330ce6 0xcbc275877b05ba 0x125c3678a4106e2) (w 0x2882306c7750a16 0xd045514a2186ba 0xb7450c434194f6 0xddc546831e9483)))) (q (q (q (w 0xefc022801f057a 0x22b441b83530122 0x105c113865911be 0x103c4c4404586ba) (w 0xdde26b8582863f 0x2832546c28d0549 0x59c2484aa383fe 0xb242a289769553)) (q (w 0x122423f81469557 0x2abe2a282d2955b 0xb4a558c4d10b05 0x1072511c8af1446) (w 0x104c27e4ab386d2 0x2ade2938574956b 0xf4a425c84b0835 0xa4c45f4ab986e2))) (q (q (w 0x2af6164840e9577 0x169c33f86b11541 0x13e427e81570336 0xcfc4b2467f8432) (w 0x277605689dc9543 0x2afe1c785410a35 0xf62560c3af07b5 0x9f21ecc2c7059a)) (q (w 0x166c3574ac38406 0x2b1e51584f8958b 0x107a564c3af073d 0x193435344c7898e) (w 0x2b3601980c89597 0x13fa567c2cd09bd 0xda443b84138826 0x2b4e1bf83c095a3))))) (q (q (q (q (w 0x8ea44bc89704cd 0x79c45f4ad583d6 0x2aec1a3858295af 0xc24244855b05a6) (w 0x2b661da87790ee2 0x161c2c284d5155d 0x1dc424384891576 0x2aec15244878ef2)) (q (w 0x160c1dd82d2955f 0x12242438abb0686 0x1de43b883070a0e 0x2b6e2bd82a48a0f) (w 0x141455d86d90b05 0x2b5a280c4890a02 0x2b6c2b246d983ca 0x2b5e36c84d713f2))) (q (q (w 0x2b6e2c0883d0ac5 0x10041f488950831 0xa3c38d876d01b6 0x1de43b8883d0b0e) (w 0x2b761ab85910f0a 0xb4c1bf8a670ee5 0x161c1fe83431386 0x2b742b582571576)) (q (w 0x14fc2a28781084a 0x2b5c2848adb0a4a 0x1df418c85010db2 0x1e1427384e50ef6) (w 0x165c2c887830efe 0x1dd43bc87710b2a 0x1a2631a86889387 0x14224e1c9c3148d)))) (q (q (q (w 0x121c533c6d915ae 0xb7405b88b2890f 0x2b6453348b38832 0x1dfc2ca8783090e) (w 0x121e2c887850b2e 0x132416983af1351 0x7d44c54ad789aa 0x8f4286876b0d52)) (q (w 0xe541e484250416 0x1df43b680d106e2 0x296c1fb83f30ef6 0x9fc14785250abe) (w 0xcf427384e50f02 0x261c4c485870b02 0xc1441e8ad71446 0x1e0c3bf8785090e))) (q (q (w 0x1dc42ca85970b22 0x121e4e18a470ef2 0x1dfc3c2850114cd 0x16542cb85910f06) (w 0x281c523483d948e 0x281e12b856a9317 0x15aa511c5871576 0x141c51184d713f2)) (q (w 0x1aa40fa87529447 0x82413c850d0eda 0x2b405d80ff06e2 0x1e0417f8881079a) (w 0x22cc3b947538ed6 0x1e043b584250ea6 0x90c129877b0efa 0x1394292853f0afa)))))) (q (q (q (q (q (w 0x158c2b586ff09ce 0x22bc1fe850706ae 0x1de44c584871446 0x1dfc41e89c30ee2) (w 0x1aba243ca470b2e 0x16543c145078b46 0x160a243ca47090e 0x74415247538356)) (q (w 0x20c0ee483d84fe 0xb642f383530bda 0x14b42978a1f0b8a 0x67439b876f0eee) (w 0x16242d584f909fe 0x12c0344083890e 0x3441878349020a 0xf2453d89c107ca))) (q (q (w 0x1914367877306e2 0xffc2ba80830f02 0x1dbc3bb87790ee2 0x194446f83090e6e) (w 0xd6432d88b50cb2 0x13e425a8a210efa 0x119c20f865f0b56 0xd66243858906ba)) (q (w 0x1b3c30683930ee5 0x15d4041860d8f02 0xd643ba871b0812 0x124413f811f029a) (w 0x74427582a50ef6 0x22d451084ff0efa 0x197c32d88df0b56 0x16241ae841f0cb2)))) (q (q (q (w 0x158418484670efe 0x222c20d4359890e 0xdbc1ac488b8812 0x27ba1acc3090f0a) (w 0x196c45a8577096e 0x9fc38d84090836 0x12540b3816b054a 0x1dfc2438589091a)) (q (w 0x1832246c3090f0a 0x15d4208808307c6 0x1dec248827f029a 0x1df40e884eb054a) (w 0x22d41ae89cd09fe 0x197c32d88df0b56 0x121c2c4841b0cb2 0xc2423387850efe))) (q (q (w 0x12341ac83fd0ac2 0xf542a585648107 0x1e0454c877306b3 0xefc1ba8a70891b) (w 0x12341ac877305ba 0x1ddc275877b08d6 0x12dc3be84c10ede 0xd661ae87810f0a)) (q (w 0x1594246c3b70a95 0x22b446f83588c1b 0x16ac27e84ff0cb2 0x7442c4841f0cbe) (w 0x1dfc243835d054a 0x1914520804486b3 0xdc411183d70ee6 0xa2450f80a9075a))))) (q (q (q (q (w 0x1bfc38d84090aea 0x1dec292846d08d6 0xd6428584eb0aca 0x13f425b84c10efa) (w 0x19742d588b509fe 0xd7420f865f0cb6 0x162439b876f0eee 0xa940e887850efe)) (q (w 0x2ad443b4045890e 0x20c022435986d2 0x22d45378574808b 0x107c38d865b0812) (w 0xd7413f84870b12 0x2e410543ad8f0a 0x1dfa459c23b047e 0x102452543ad875a))) (q (q (w 0x121c2c4871b1317 0xeb402249c384fe 0xf5c3b940458106 0xc441b886450d9e) (w 0x8244df89c10a16 0xc9406f877b0eea 0x9ec275827701a2 0x1dbc3bb84970306)) (q (w 0x27e414685890e6e 0x168a041c2530d36 0x273c05280b3063a 0xbec17c80cf019a) (w 0x19c19d43ad8b12 0xcee1d686190626 0x1dbc3bb87810a5a 0x13e433285bd0e6e)))) (q (q (q (w 0x102432d88b50ae2 0x16ac2c4877d096e 0x121c1b488770cbe 0x3dc06c8774875b) (w 0x2bc04283930b46 0x33c28d87730166 0xeac2178a130196 0x19fc29c8447074a)) (q (w 0x46435883ad0a16 0x15c40ed82890b4e 0x1df425b84fd0aee 0x19442d588b50106) (w 0x196c2de85c3115a 0x102433286590cbe 0x1b8438d836910ee 0x1cdc3b787770ee2))) (q (q (w 0x157c121854f0b12 0x1dac37f89f9032a 0x1dfc022848704a6 0x104c20f40458f0a) (w 0x1dec1ae84690107 0xeb6243858909d6 0x121c2c483590dc1 0xeb43be441383a2)) (q (w 0xa940e88413096e 0x10ac22744138f06 0x287c2d382d90cd6 0x13d43bd855902aa) (w 0x1dbc3bb83ad09d6 0x130c24385890e6e 0x210c2bb84b70efa 0x196c32e883f116a))))))))) (q (q (q (q (q (q (q (q (w 0x14cc204841b0cb2 0x270c38d85270a6a 0x121c2c4841304fe 0x8840fd43ad8f06) (w 0x109c286850f06fa 0x169c2d0866b0bd2 0xda4370437d943e 0x262a213c4ff0827)) (q (w 0xeb43bf442f8b12 0x128418b8178875b 0x14cc50f89c6862f 0x155c23b84750a6a) (w 0x19742d588430ab2 0x1cdc3b787770cbe 0x27222f4c4870b12 0x1562322c4870b12))) (q (q (w 0x210c2f4857709ea 0x19fe32d865d116a 0x13ac2ec833b0ef9 0x169c08c85e703ba) (w 0x13dc0cd82870b8a 0x1dec50f85e90aee 0x11dc23a85350a66 0x210c2ac855708d2)) (q (w 0x196c32e85bd116a 0x1c6c20486450cca 0x1e0c1d682430dfe 0x1cdc3b78777008a) (w 0x1e143bf84870b12 0x14d42998a1e808b 0x11dc23a837c8677 0x21441458289050e)))) (q (q (q (w 0x29342b885570aa6 0x24042c485270aea 0x210c32d88b50cb2 0x9342ac437d8cba) (w 0x1df21d6c58908ee 0x19c2f784eb062e 0x25d427f431783ba 0x197c2d586e106d2)) (q (w 0xa940e885890836 0x11a450c45d9890e 0x12dc3be85d90f06 0x1b841b4835909fe) (w 0x16ac3bf82a503a2 0x121c2c4841b0cbe 0x1dea2ecc785008a 0xf9a322c4eb05b2))) (q (q (w 0x19142f646cf81b6 0xda419d8475006e 0x1e0c37f86e1075a 0x149425b877d0ace) (w 0x176413f89c30aee 0x196c32e88b51086 0x1dbc3bb841b0cbe 0x1dfc24385890e6e)) (q (w 0x1e144ff8785008a 0x121c2c4867e8bb3 0xb1c1b882228bdb 0x1dd4275806b1382) (w 0x38c06f81af0412 0x60c13b80d1064a 0x12d425b877d14ca 0x1a6c14f82a30b12))))) (q (q (q (q (w 0x10744b9825313f2 0x121c2c486e106d2 0x175421483168447 0x1dec33586190bce) (w 0x14cc2d385c50b42 0x13d4234847509ee 0xa242ac855702ae 0x210c0cd828706fa)) (q (w 0x19742f4871b0d32 0x106c2f686590cbe 0x162439b876f0eee 0x90c3c2877f090e) (w 0x17643bf82230f06 0x1e144ff8785008a 0xa404d810e808b 0xc5e200871c8447))) (q (q (w 0x1f227bc18504f5 0x61c13e45338362 0x176614385768bab 0x1c722f4c31907d1) (w 0x62413e45ed8812 0x19fe07383fa8c8b 0x1e4c00b80130e79 0x25d61af86e292e7)) (q (w 0x25ca4e1c4011381 0xebc28d4973801a 0xebc3e149c7876e 0x27fe18c84a48f87) (w 0xf9250cc8ad1211 0xd42511c41b112a 0xb241ef48e191c2 0x2b1451b43dd87ba)))) (q (q (q (w 0x237c349809087bf 0xbf432e4a37915a 0x25ca523c037083e 0x80c13c49738f26) (w 0x29c60d5858694cf 0x39c31e866307f5 0xc3c18c85830f1e 0x1dc3cf8351051e)) (q (w 0x1e542758797096e 0x16ac25a84ff08d2 0x196432f835911be 0x1e7443b836903ae) (w 0x2ad637182990f0e 0x7ac3cf828f0c79 0x109428685130a4e 0xfec05583710f36))) (q (q (w 0xc643c6878f01ce 0xd4c1a882dd061e 0x107c32c88df1202 0x1e5c3ca835f00ee) (w 0x2ad43cc84e509ce 0xa643c3879d0dc6 0x2b161468972956b 0x2b5e13d809d04ed)) (q (w 0xfd256cc1690079 0x23644ae4adb915e 0x241411748d986d2 0x15ac29282430a1a) (w 0x88c1e849058ac6 0xcf41b54add879a 0x25b605d896c867b 0x44a56fcac907a1)))))) (q (q (q (q (q (w 0xec45524ae18132 0x148a552c3fb07ee 0xc041784ae3840a 0x2b9e1e983cf15cb) (w 0x2b8a574c3930a45 0x61452c4aeb8726 0x2fc05d874c95db 0x24de49b826495df)) (q (w 0xb4a48ec91d04c5 0x82c11e42e785ce 0x29dc0a3815f15e3 0x2bd61e3897695e7) (w 0x103a57bc9ed0771 0x2be62c28583068e 0x143257dc51d04de 0x10942864afd91fe))) (q (q (w 0x23fe47f851095ff 0x1b92580c1f504ca 0x7d42884b0383ae 0x2c1e47b880e960b) (w 0x8a2584c5e5036d 0x10dc4894b0b83ea 0x7945464b0d855e 0xc2418183d0961f)) (q (w 0x2c4e14f85669623 0x144a58ac57d0a95 0x2b9258bc4a511f6 0x2b961e983cf004e) (w 0x2c66579802514ed 0x160a48ec91d037d 0x9ec13c84ab0cc6 0x2c76295889e9637)))) (q (q (q (w 0x1540c94b1f8a52 0x2c8e1f083ce9643 0x26e070809b0209 0x2c9605e80b90f75) (w 0x217c1ce83b107ed 0x2400880c4964f 0x2ca65928104818b 0x6dc131812715a9)) (q (w 0x2b82595c5e50b5e 0x2cb611f823b017a 0x2b6a35bc6b70ae5 0x2b6a1c8c2d30722) (w 0x255c164840b1412 0x47c0ae89208817 0x28260d780129243 0x244a597c4b70ae5))) (q (q (w 0x3e2598c06300ca 0x143a599c0d5014a 0x14fc4e24b35884a 0x12cc1368204938b) (w 0x133c2c08583067e 0xfb413684b2966f 0x24f259cc5810b06 0x9bc1fb493d8afe)) (q (w 0x12a4255893d0b0a 0x29ec36082051672 0x146c0508b37056a 0x12a64e3853f0a3a) (w 0x110c1028b39063d 0x28459b89c70952 0xc7e29f851d0a36 0x1b0c26882910b05))))) (q (q (q (q (w 0x266c2b182050882 0x146c15a80a1063e 0xd4a18fc53f0a3a 0xbb401744a985ba) (w 0x2cde13682a4927b 0x2b1e2cb835d158d 0x107a2f0c12d0bc1 0x2ce62cb835d11c2)) (q (w 0x2cee41589e50e5d 0x106a59ec5971491 0x163c27c4b3f8812 0x2d0e1ae83509683) (w 0x9ea4ebc59713ad 0x1a8c2c54b4581ce 0x10044ea83e88d47 0x168c2eb4b478b12))) (q (q (w 0x94c2a6417982f2 0x7fc3ad851d0476 0x187a2ebc79f105e 0x2d264058013001a) (w 0x2d2e0f081df0019 0x2d360f081df0d85 0x1d020d2c1a50321 0x2d3e3d58013001a)) (q (w 0x1d025a8c0e704f9 0x1e3a5a9c73d052e 0x215a5aac7a7052e 0x13bc0a448578536) (w 0x1a5c1a84149839e 0x2d5e1bf89c08d2f 0x9ea5acc017169d 0xec41cf4b5b81c6)))) (q (q (q (w 0xeec2a44b5d87de 0x245c2aa4b5f8b06 0x162435b8554922f 0x153235bc4b708d2) (w 0x2d1a5b0c51d0eb6 0x36c5b1c31906be 0x212e425855696cb 0x26ca5b3c35f1365)) (q (w 0x2da62c4835f0632 0xa442688b5f1501 0x2dae2c48b5696bf 0x2a125b6c06d16d1) (w 0x25a41954b6f8522 0x2dce0508b7187f6 0x137a48dc91b0a91 0x160c0c7834709d2))) (q (q (w 0x2da25bac8870b0a 0xd7c3304b778802 0x2de61fe83f68cc3 0xff420083f70ee9) (w 0x1e5c5b486e296f7 0x2dfe276879696fb 0x73a5c0cb630f2d 0x151a5c1c16302be)) (q (w 0x100439a45479236 0x2d8c3d3491b87fe 0x2e163d786e50e3e 0x2e1e06880e301ca) (w 0x34406f80e11709 0x1d045b188cc970b 0x2e1400d862b0c4a 0x13fa5c2c0d1170e))))))) (q (q (q (q (q (q (w 0x13642c149ed93da 0x2e264ef8ae4970f 0x274120813f05e1 0x27c1e983cf0602) (w 0x29225c5c0c11196 0x75c1ac4b8d8b12 0x118c4bd4b8f8b12 0x2741208b8b08c7)) (q (w 0x304465809f07a6 0x2e4632b851c9717 0xdaa4e1c5891385 0x11a45634b93859a) (w 0x1ccc395872f172b 0x1fdc5ca87f2972f 0x2e5e5cb89c30ff6 0x2e66068813f09d2))) (q (q (w 0x2e6e3ba89c30e35 0x25ec2758b850532 0x4c0d784b51732 0x3441d783e10596) (w 0xdc411980e5009a 0x2e76060805902be 0xa6438f89c30f4d 0x304442897a973f)) (q (w 0x6bc25a8b989743 0x4fc17882cb0026 0xdc45ce83d11742 0x57c072804d00b2) (w 0xa7c15182530466 0x2b9a026c0c11716 0x118c5ccc0c1027e 0x304119804d07a6)))) (q (q (q (w 0x118e5b1877c809b 0x2e763ba871b0dc2 0x3442758b850532 0xdc45cf8b9a9743) (w 0x3940688ba115ce 0x73a5cfc0c11716 0x1345cf8ba18546 0x1365c5805300b2)) (q (w 0x902029c3611099 0x2e2e57280a1039a 0x21f406080791196 0x2c442494b9f809a) (w 0x19862c486609747 0x2845d2c3d305aa 0x1b45d3c13f0482 0x2e7c43e86e50182))) (q (q (w 0x13443e80791196 0x36c4e14b9f8182 0xdc41ca86ed1753 0x2eb62778ae69757) (w 0x1e446586dd1756 0x1345cf80c110fa 0x1b45d38b8a973f 0x232c5cf887d0182)) (q (w 0x304026887d00f2 0x1dd45d4871a9717 0x19843724b9f8532 0xa6433086e0974f) (w 0x3041e882d5174e 0x245458e4ba980da 0x1df43c083ad0626 0x134417c83930efe))))) (q (q (q (q (w 0x15642ab8b9f09ae 0x210c1b8878506a2 0x19741e98a7511be 0x107c16a84b50cb2) (w 0x1541af8661035e 0x90c2c4807d0096 0x1cdc3b7877700da 0x1b8437f871b0f06)) (q (w 0xa6445f81950532 0x245612882530182 0xe4c3d78b770f4d 0x4c58c81af099a) (w 0x2b94008804b00aa 0x1eb402987b100fa 0x1b943d5806d0182 0xb545d344cd8f6a))) (q (q (w 0x160c3db4b1d87a6 0x155c1d685250676 0x2e3c32e84b51086 0xbd427387b110ee) (w 0x133458e83af07c2 0x1db4372871f0f6a 0x1e843d4873f0e06 0xa8c14f8ba9122a)) (q (w 0x1b45c5825304a2 0x90c2c4804d10fa 0x139c24a404d8182 0x1464232816b1622) (w 0x50c4ef82eb0482 0x133600580c114f2 0x107c29385b10cb1 0x135c1af84250f6e)))) (q (q (q (w 0xe4c28487af0f66 0xebc076884709ca 0x258c56e810506e2 0x234c2c4802d004a) (w 0x16c63da800b0012 0x10043d7807716d1 0x24561c987a709ca 0xb5458ec0770cc1)) (q (w 0x1db448a8b8b87a6 0x1ec42d88a7709d2 0x1c7c5a786e500a6 0x3041218ba30546) (w 0x13343d687b50016 0xba41f045b1809a 0x146c1e783d3076e 0x41407686570726))) (q (q (w 0x2c00488d300f6 0xdc41c98b9e922b 0x3b41878738974f 0x4141af89cf07c2) (w 0xf4c5c482d505d2 0x24543708ba7079e 0x242c485b10532 0x2c060825114ee)) (q (w 0x14c3bf4739809a 0x24563c186e10ef6 0x12d43c2835f14e9 0xfbc49d85090b0a) (w 0x2e9c38d86e1122a 0xa7c4238299173e 0xdc41d785b10546 0x944b18add020a)))))) (q (q (q (q (q (w 0x2e8c39c813d005a 0x234c1218589099a 0x13412880090182 0xbc1eb8ad8809b) (w 0x145c57a44cd87a2 0xf3c2af851a8b63 0x136129804c8e73 0x2403d80ed0209)) (q (w 0x41402c8ba095eb 0x13457a8b5300f2 0xf3c2af851e95eb 0x1341028af50726) (w 0xa1c2f688d895eb 0x1e5c3cf871d0dc6 0x17b62c482970f32 0x109425b86810cb1))) (q (q (w 0x1ebc3db87b310ee 0x17b43d686e50f62 0xa7c0e7816f16ea 0x2b9c57280090546) (w 0x13b427484ef009a 0x1ec03c8b528d03 0x157c1e386809713 0x2d742c3854a8d03)) (q (w 0x1a041e78977071a 0x13b40c881a70246 0x73c14f84ef09d2 0x3945a982e90546) (w 0x13340268b89020a 0x73c02c811101da 0x2e2457a81050546 0xa5c4b94681809a)))) (q (q (q (w 0x2fc3404af5969e 0x73c0be8b53001e 0x95c5c48af503be 0x27c5d64681809a) (w 0x2d3e05d800b020a 0xa5c3d78b690dc9 0x100438f4b5396fa 0x2e7c14b8316973f)) (q (w 0xa5c3d5431796a6 0x2d525a9c01712e6 0x13b45728395062e 0x2ec5a7806d09de) (w 0x27d218bc04d0d02 0xe545aa80db0802 0x1c744ba8ba506e2 0xa5c03680bb0b12))) (q (q (w 0x2c0a486e30d03 0x2e1c2f649f5852e 0xf4414f855f14f6 0xa401684e909da) (w 0xc5c4fa8b890292 0x25cc0ef878b0f26 0x7240268257052e 0x5fc5c245ed862e)) (q (w 0x2ec5a98149020a 0x7dc0bc417f8016 0x12844db85130092 0x196425b86991202) (w 0x161443b84250f6e 0xe4c1f7855f0f66 0x13a43d880ed07a2 0x1cfc3d081b1020a))))) (q (q (q (q (w 0x654372829f0f0e 0x1eb4016801d0012 0x5244b183710282 0x2bd40e484ed0f5e) (w 0xa8c18b825702fe 0x52401485ed009a 0xa8c18b82570392 0x50618b81cd009a)) (q (w 0x215c34d82990f0d 0xd420a0c04d0282 0x258c0e7417f91be 0x1e54029879883ef) (w 0x1dac37184ef09d2 0xa5c0a0879d0532 0x244218bc243009a 0x19ac21445ed8166))) (q (q (w 0xc641a749b78b4e 0x2d3e18c835093eb 0x13a43d680530f61 0x5043da824309de) (w 0x13418b878710ae 0x5065c18148809b 0x13618b804d0dc9 0xc5e03d80790035)) (q (w 0x5265c182a30291 0x2fc060801b030a 0x2b7a5c3c317009a 0x2d1a56fc963005a) (w 0x13a418c86f506ba 0x1bb436e84ed0de6 0x2e1c08280e701a2 0xf3a5c3c04d062e)))) (q (q (q (w 0x72c13d40a38146 0x2ec082829f1743 0x2e1e0268b8701be 0x2c5e34c8901162d) (w 0xdc425286850a25 0xff41fb83f5061e 0x109458b8659083a 0x1ec08246858b12)) (q (w 0xe545b84b17817e 0x39c4ab8b170222 0x4125d4c187030a 0x2c5c08880bb0396) (w 0x207a5d5c04d030a 0x2ebe40a882300a6 0x1e3c3cf840916f9 0x149c4834bb18e3a))) (q (q (w 0x12dc27487d09767 0x128c25a89af0fb6 0x100420e86590d32 0xb142c4840f06be) (w 0x1efc18c87230586 0x1efe06088ca8e47 0x2e1c5d587230f99 0x1345d4818702de)) (q (w 0x2eae12b800c8f9b 0xf44017830b15b1 0x162418c89ce95b3 0x2eac02987fa976b) (w 0x90c3f887f30fee 0x2ee61af8bb4976f 0x2ee44028bab175d 0x72456c82d5176e)))))))) (q (q (q (q (q (q (q (w 0x5ec12184ef09d2 0xd7c20f4baf830e 0x1c745c0878e9773 0x2ea45d78b869703) (w 0x1c8c3154baf809a 0x3fc06f8baf0222 0x5bc5c387cd0202 0x1345d48187030a)) (q (w 0x1e443e81488e47 0x73a0a4c00901c6 0x304465807b027a 0x1cd41ff89c08f9b) (w 0x3da5d7c9c30b12 0x166c05783ab1662 0xa2408c822d0ae2 0x11ac2e185f9116a))) (q (q (w 0x199432d88d902ae 0x107c2048359158e 0x1fdc3fe84b706be 0x1c2c3fa878f0fe6) (w 0x1ef43f7874b0e4e 0xcbc1218589175e 0x1fc45db82d3032a 0xf5c2af8afb175e)) (q (w 0xebc12c81eb0412 0xb456e827706e2 0x13b432b812712c6 0x34407384ef09d2) (w 0x1ec58b8b83039e 0xa7c5c3800f003a 0x1340a482a30f9a 0x40413d43ab8e46)))) (q (q (q (w 0xa7c3e683ab0282 0x13439181490546 0x2e1c0368ba48283 0x2ec02680df020a) (w 0x28413e41498282 0x1c8c0a080df0292 0x9c4654141809a 0x258c120414980aa)) (q (w 0x21f407182731196 0x52606083d30292 0x52406f81fd0145 0xa6c4fc41498182) (w 0xeae12b825312e6 0x38c0808ad90225 0x60c5328ad704ee 0xa7c12984eb028a))) (q (q (w 0x1b8c03b8bb08e47 0x2bec02287cd8536 0x13340a284e708c2 0x37c080839f023a) (w 0x1c8c2af83af04a6 0xeac15a83c9078e 0x134071804d0282 0x1df45bd8b6893f3)) (q (w 0xa6c37087750e36 0x1b4443832d1762 0x12dc5c74ad980aa 0x41456c827a95f7) (w 0xf1c2af872313f2 0xeac129804d0792 0x1c8e15a829f0282 0x2c4fcc0bb1215))))) (q (q (q (q (w 0x2e0e013810495b3 0x2b6408880bf07a2 0x2b6615a827b0302 0x1f343ba8bb50ef9) (w 0x157429f850906ae 0x1c6a5c3c2530a3a 0x1f345ce446388c6 0x13c45c38b5d135e)) (q (w 0x60c0d382730c86 0x1f3606883ab04a6 0x2e7414d8b810dc5 0x9dc2d882089703) (w 0x295c3e68b8109ca 0xf4408e82d505d2 0x34407f80e301be 0x94c026872315b2))) (q (q (w 0xa8c0a083ab0246 0x9e22d8c2b5053e 0x1f361c987238412 0x1342d880e7072a) (w 0x29522d8c29f04a6 0xfec4b48b4514ca 0x2b844854a5581ce 0x2b6605f8b829217)) (q (w 0x146a5c1c2b11216 0x2fc2af8209022a 0x2e0c1e983cd0176 0x13413d82790302) (w 0xa7c0a083ab04a6 0x2e2c3714b838b62 0x134c2c180450536 0x157c53d8b8109ca)))) (q (q (q (w 0x34407f88d3079e 0xa7c2d88a551706 0xeac0918253009a 0xe7c59144d38282) (w 0x9ea2d8c2c7059a 0x30446580e30302 0xa7c269804d11f2 0x1dd414d878e94ab)) (q (w 0x2d1402e81109647 0x4a5c0c95707f6 0x1d343f88b2304a2 0x15443e87cc9707) (w 0x255c5a28b810222 0x50402688cd1706 0xf3c4c1839e8f9b 0xb4443e83e100aa))) (q (q (w 0x232c00980e30596 0x1df25c0c0c104a2 0x2ad25c1c6e116d2 0x16245c18ab58536) (w 0x2e040a081891236 0x29543e684d307c6 0x38c13d804d053e 0x1cf25c1c04d053e)) (q (w 0x2ad25c3c8ed0536 0xa2c2bb4ab58b12 0xcc2cc85a1098a 0x2694303821b014a) (w 0x210c48880cb019a 0x196c32e85bd116a 0x1e143c1841b0cca 0x1bfc3b586e10e36)))))) (q (q (q (q (q (w 0x2ad43bb876f0e6e 0x2e0c0368105015a 0xfc12185891236 0xf8c5c08b8701c6) (w 0x134c52a829f0f9a 0x14ea262c04d0282 0x86c05280330a0e 0x32c0668607057a)) (q (w 0x19742de88431222 0x1e0c5bd841b0cca 0x1bfc3b586e10e36 0x2ad43bb876f0e6e) (w 0x1742858105015a 0x15bc13d872300aa 0x2e1c01f80e3098a 0x29543e683e31702))) (q (q (w 0x50402682430b12 0x27e215ec29f09a6 0x13415e801101be 0x280459142bd8282) (w 0x14741b8839303fe 0x13943be86430a36 0x1494293878109ce 0x197432888430aae)) (q (w 0x114204841b0cb2 0x162438d87850f06 0x134c0a0804d0486 0x141e2588642898b) (w 0x25fc13b8b610286 0x10243fe47cd83fe 0x1bb248dc91b0e4e 0x246c4e089f9963a)))) (q (q (q (w 0xf4416a8ad901a2 0x2c2c4839f075e 0x131455a80bf0f9a 0x13414f82bd09a6) (w 0x29941954a0186e2 0xb2c20a800d07ee 0x2b641e883e1058e 0x2450080e7071a)) (q (w 0x2ad412882bd017e 0x280602684d3098a 0x295618c8b1d0de5 0x14ac3b384711039) (w 0x206258ec4390a4e 0x2c7441386f700a6 0x90c2c485590aae 0x20a45c786f8963b))) (q (q (w 0x29542728311163a 0x194442184b507d2 0x19741568195035e 0x106c4e0800d0cb2) (w 0x27e416883a100d6 0xf842d8891b01a2 0xc045a2827b05aa 0x27ec0a483d313be)) (q (w 0x2415185891402 0x2ad43e682510016 0xa7c15e80bf098a 0x20820a4c04d09a6) (w 0x149c37b44c58a4e 0x162442547cd8df6 0x16124fcc52713bf 0xc0449d83e1076a))))) (q (q (q (q (w 0x258c4fd83d312fe 0x340d389ae9403 0xb1c1658277081e 0xebc1cf83e103fe) (w 0x198c2c24a558016 0xb44bf824116ba 0x280452a83d115b2 0x280605f800b04a2)) (q (w 0x34413d8b1b031d 0x103a52ac3711736 0x16144fd8347076a 0x277c2928a550b06) (w 0x2ad438d87830802 0x90c50088f91646 0x2414f84d30282 0x28060268149057a))) (q (q (w 0xf4c58d866316e9 0x39c5a28ad904f2 0x2405f81491402 0x134c026829f057a) (w 0x5263df8b86809b 0xaf627284e70c85 0x134e3cc829b0efd 0x1efe3c6829b0ee5)) (q (w 0x15c2500c53f0b05 0x1ab430c8539097a 0xdc01a85c90b4e 0x32c06680a70152) (w 0x199432d85bd116a 0x1e5c3cf84090836 0x1cec380871d0dc6 0x90c2c487890f22)))) (q (q (q (w 0x196416e85ce8b93 0x139c204841b0ef6 0xa6c022871b0f0a 0x69c5328a010b92) (w 0x16242a783ab032a 0x24521d5c50b04f6 0x26ea2e4c24309ca 0x2ad42e446ad85ba)) (q (w 0xeac47c818f09d6 0x9e413d80990e46 0x172606280ad0f7e 0x1e04324c64915a5) (w 0x3fc2e44a558b12 0x139c4cb45c9809a 0x2ad602687bf132f 0x11258ec00b1215))) (q (q (w 0x22b405b83c3156a 0x1efc2c4841b0cb2 0x2ad614d86ff009a 0x9e439180551639) (w 0x2c8c0738b45020a 0x2dc3b885c914aa 0xa6c37f804d0f7e 0x1abc29d89de94ab)) (q (w 0xe2c1d586110f06 0x22b450983e301ce 0x2a405380a50cb2 0x106c33285bd0196) (w 0x1343df80b70b12 0xa6c37f871b0486 0x29542858ab50ade 0x23e4520818e8717))))))) (q (q (q (q (q (q (w 0x41413d83ab00aa 0x196445683c30b92 0x1bfc05b85890836 0x295402687bf0536) (w 0x3444d383e88757 0x194439b87770756 0x1c6c06580a9014a 0x16f40668033006e)) (q (w 0x196437082430cca 0x1bfc05b85890836 0x2c8c02687bf0536 0x2844a8438b8716) (w 0x161413c83ab94a6 0x2c8c3c280e707ea 0xe2c1fe84010812 0xe2e026829b0e36))) (q (q (w 0x18f41fa83ab0b09 0x1024591879f01ce 0xeae3b583fd0802 0x134c5ba8afb0bad) (w 0x139c28b85190f2e 0xc3c3ca83fb09d6 0xd7c330835105ba 0x1c8c39e850b004a)) (q (w 0x196446f86e30ed6 0x162438e83ab0836 0x15403682790716 0x41402687bf04f6) (w 0x10943ca45198b92 0x1e2c58e85188a77 0x9ec02a82790716 0x1e5228cc5c9020a)))) (q (q (q (w 0x2df433084eb05ba 0x41403685191646 0xe2c38e83ab0dc6 0xe2e02687bf0b92) (w 0x13fa1d5c58910d1 0x237c34e835305f2 0xdc04485b30b6a 0x1b8a28cc3610b12)) (q (w 0xa6c37145b380ee 0xc441b945c98dc2 0xd1c26f45d78636 0x18f60f081248c23) (w 0x1612434c2dd0cc1 0x103a308c5830c22 0x29061dd8343115e 0x15942b383090d8d))) (q (q (w 0xedc16488a28d8f 0x2e4a451c6c70a96 0xb1c1b74a538592 0xb740a9436d86da) (w 0xdbe23484fa82a7 0x161a52ac28f0549 0x124a520c5831482 0x2952249c50909ce)) (q (w 0x95c2b24ab584ae 0x28d400582f095f7 0x12dc3b24a35873e 0xc2424a47658b1e) (w 0x12822b0c56102d6 0x224c0de4b7b82ea 0x2e061fe858696fb 0x2e0e01b8035113d))))) (q (q (q (q (w 0x20c25c3c2531519 0x8ea5c5c5910b2a 0x218c36a4b9384a6 0x43c5964863884a) (w 0x2e96050820a9737 0xb742294baf8a2e 0x384072810e9763 0xda44ea86ce976b)) (q (w 0x27562c487330802 0x1eea5dbc3191049 0x94c3f54bbb9196 0x2eec09e823f0282) (w 0x50607f80e101ca 0x219a447c88f0ae5 0x11425dec3cd0606 0x25bc14a466f8cde))) (q (q (w 0x13a445142958542 0xa4c152496f91ee 0xbc41e84bbf83be 0x2b4c56585129783) (w 0x37c5dd4bc386fe 0x2f16060887d01c6 0x2eac00980170c55 0x15aa5d5c257100a)) (q (w 0x2e125e3c3cd0606 0x1f9a5e4c25b09da 0x1f9437587ed11b2 0xf0c16e88409797) (w 0x2f265e48104979b 0xb4422083db0ac5 0x246a5e7c2cb088a 0x13f25e8c3fd07ea)))) (q (q (q (w 0x1b5c34a83fd12aa 0x25ca5e9c35d10a6 0x1e625eac1e703ca 0xadc2194bd786ba) (w 0x195e15b86568867 0x1f0a111c2b50445 0xeec58a47c38792 0x2d7604f8b5c962b)) (q (w 0x2c92270c44309c1 0xacc5504b258182 0xee62c783b89543 0x2ada361c0170d85) (w 0x163c4ae4ab78b1a 0x2bd65a98af492bb 0x2c32594c87d1651 0x165c4e44b0d821a))) (q (q (w 0x2f1e1eb8bc696a7 0x19d24d4c8a51351 0xb44555467591e2 0x29e60058a789557) (w 0x1402510c5971441 0x255c552450189d2 0x5e60848178954b 0x1b1a205c2d10815)) (q (w 0x164c43246c791ee 0x267e2c6899e90cb 0x287a36bc5970dad 0x165c1ac4a1f8876) (w 0x262e2c8898a97b3 0x291a19dc43b0675 0x165c46c436786ce 0x11c621c84708877)))))) (q (q (q (q (w 0x131a46cc58f15ed 0x16541ac44c78b2a 0x291e4528a6a86b3 0x1b0a535c2991655) (w 0x164c52646c3824a 0x2a0e2068a82949b 0x29d2576c01115d9 0x78c36c4a758b22)) (q (w 0x2a2e2068a8a9657 0x137a5e9c59717a5 0x29843ca4bdb834e 0x1dc1a94a6189de) (w 0x17aa5eec2dd06be 0x2d410881fb008e 0x14341f383e5011e 0x10941bf8ad30a26))) (q (q (w 0x23e47c8a8c808f 0x107a05ac7ab16b1 0x6940e741fb8b12 0x84632c81fa834b) (w 0xd4a2f5c37f1385 0x24a216fc07505be 0x19844dd8b5980da 0x13bc3ca4bdf8b12)) (q (w 0x1daa5f0c2990ed6 0x2f8e14b829909de 0xa5c14c84ed0ed5 0x5440ac845297cb) (w 0x1fc14085a1019e 0x2a407b80f900ca 0x1e5c18988bb080a 0xd3c038859917ca)))) (q (w 0x2f8c3ca82dd0cc2 0x1e4439d878901a2 0x16f438e8701107e 0xb7c0fd86650b86) (w 0xa5c10888df0dc6 0x2f7c16e8be080cb 0x19614b86e300ca 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14794586003383372562438),(6,125355869667463),(9,125355869667467),(11,125355869667475),(13,80273610948624),(34,138554572652590),(35,276898478962457506218146157910980544885236035007823897),(38,14429921343),(41,544997684231471121),(50,55009334886262009747693586),(65,576522881690370096),(71,1116995524140335277),(72,56831271426890306222679197221669847074),(77,120410684416142),(81,7933045805483725865107),(85,1094495120404332698),(90,102266125484090),(98,117659959222411),(135,873790146729820294),(136,873792345753075846),(137,873796743799586950),(138,124804368777350),(140,14905419600110310195234),(141,873791246241448070),(142,873793445264703622),(146,13087637672),(152,10846928735012546469894),(153,10847144912192706764806),(160,66195440920447080005812287),(162,1035929631336022183),(163,1035923583082487942),(164,7932883658303880609855),(165,1035927981531652230),(169,7302553858654636807934968194588744),(188,163425616307353245215308726278),(191,227054520451086),(197,837765199746654346),(198,1053944579064430763),(199,1053937981860438154),(200,1053944578930204810),(201,1053944579064422538),(208,129359047465727611898249228),(210,579413066993516285054074077322),(246,16616688732438838669006218255830958086),(249,136355885326525),(251,64987511229527029246443655),(253,23622975551),(258,102266796662930),(259,133053390700723),(260,133053122240658),(261,133053390676114),(264,27649507391),(270,129359342613637189834522644),(273,116009685147786),(275,4722780861869488390166),(321,14020088512500382261301),(330,9298010295745513832590),(334,1751934893556154414),(339,80273610948675),(350,1974499),(351,14794739153262386675778),(367,1504250109666402311),(370,12027736550504451858438),(371,69823878766432928203858114),(374,126458200129735),(375,119311374540934),(376,126457260597382),(377,126458200121478),(382,15532626928410053623816),(395,96217066496016),(399,9335174031210683580598),(402,75263712778176549886615598),(404,119860459298954),(405,128656552321162),(406,128657491845258),(408,1630361895557636173),(411,13318999609771288756258),(413,2535600817311215543840439949131810),(414,14027415752),(416,626472924476817990714052501698),(421,13208337187768711651403),(428,544997684566949905),(435,4722834897367763984401),(438,1966289),(439,111225898316026438285582384),(441,2028466291749516060052333485178886),(443,1139544862318100653),(446,480499473734255572127530993735287724851229),(451,916177787583101432530488442964),(452,12470512451469747757074),(453,56826413437437136883367999),(456,626471110534645705914879328410),(460,1089990970954121427),(461,981902380739747986),(462,1089988771796639890),(463,1089990970819895442),(469,414378999977336854),(470,13872496541111129808921),(476,13577366650333239574576),(492,136354006221005),(494,16644776150),(495,511805950012342414503419297276739015213122),(517,1139531116543705242),(520,16913244378),(521,95665095581742),(528,4464621029226627661841),(531,111227595448006416687038510),(532,194621209362531),(533,194621209395299),(535,563013729324072989),(536,16242229475),(537,16242262243),(541,4612194984015327363089),(561,70728580324255661438484497),(568,2454431560583041301546289728946210),(573,13282196222757367775272),(574,13282196226605859799080),(579,11677450286),(582,138554908754137),(583,1117024664621465768),(584,1080992019110232232),(585,74962293209714411527602344),(586,1117024664621220008),(596,1504258906229702670),(610,8929278042715825545322),(611,66528238960720),(613,4722645739035850850330),(614,616559126632667573607482900615),(617,1080963977804906559),(621,1135039063399416012),(622,1135039063399415980),(623,1080994218401956012),(624,1135037413930541228),(625,1135039063399170220),(635,846779546028163211),(640,1139547611097538606),(643,15436898475),(652,34154847912501202261254158),(665,78624343506991),(668,13724918087124272185396),(669,8486321992267675230262),(670,13724936103172250435636),(675,1117027414004564156),(676,136355885498580),(677,138554908754132),(678,138555110105300),(688,131957033476281),(709,28992077886),(716,14351864145614343323654),(717,14942313105852063088706),(718,14499438098204019736582),(719,14647012050793696149510),(720,14315123789751604543522),(721,14942159955973048975366),(722,15089733908562725388294),(723,15089887040847405711394),(724,3449143),(725,3481969),(726,235853834846288),(727,3547451),(728,74962330022141614280065170),(729,100059182391311),(730,3514641),(731,3547409),(732,3449113),(733,3514649),(734,3547417),(736,3514653),(737,3547421),(738,14499591230488700059682),(739,14647165183078376472610),(740,100067235586064),(741,127243722429311588778786836),(742,1801474489457229870),(743,227054990180374),(744,3186983),(746,1058448728716075162),(747,247615514129579596624601300998),(748,114852675792881974466011165),(749,2892079),(752,38689426536200734446575630),(754,3547439),(756,1558304301117038618),(757,4243161012352271491098),(758,3122240453370060352856836095339397995703648263),(759,128452353245149422426865676),(761,2548015),(764,3547447),(766,3383611),(767,74055192922060975312011458),(771,1693419988129865753),(772,15385107025613780828180),(773,3187043),(774,9298280542513307263160),(775,80273610948709),(776,9335151511563211866284),(777,2028448957264014187361744988487686),(778,1035908187906162790),(779,121504625459262),(780,15052993570294320398402),(783,1089951383434608754),(784,1080944184179867760),(785,3187019),(786,80273610948636),(788,1116972981198831736),(789,1053922586415644778),(790,128105722544297),(793,3481935),(794,3514703),(796,3187027),(798,107214263410860),(800,125903880405126),(801,15705358563),(802,1058448728715903115),(804,4722884447410435317782),(806,3514711),(808,3383643),(809,3416411),(810,3514715),(811,1859759),(816,38487134969870),(817,136355885244595),(819,23623311440),(822,12349472829),(823,1715928639545819174),(824,3449191),(825,3481959),(826,9298276039463033012434),(831,120410617757883),(832,532370438658602549058057232401),(833,2973999),(834,4442229023492381101036225891287082),(835,3481963),(836,2974031),(841,12322906983029065572432),(843,190770636734478),(844,3383659),(845,9187316319954550644782),(847,9298280542513307254996),(848,3416435),(849,4722645739035850850346),(854,576517382991380502),(857,7932937716893443678254),(859,2535600817008984079946625629782072),(860,74961887286771397437227202),(861,837771247530205330),(864,9003105606939157643476),(865,125356339462312),(867,9187577558973266985127),(868,4722848418613416312894),(870,70374918848574),(871,12765561280206010277917),(872,25569525822),(873,28186771518),(874,28455206974),(875,7584055358),(876,132503030841390),(879,8486331036855090684078),(884,1053937981860438171),(908,1035943925054292115),(913,8929070911221920907410),(924,75264598406562216347639958),(926,819735405792378934),(928,837749804301860922),(929,1053958323832209555),(930,38690238422652148112670768),(932,117659288272982),(934,981864992377716826),(936,990912328303329419),(937,1139544858761240749),(939,133605831188693),(941,133605831123122),(943,127005270868014),(944,9335151511563212128460),(946,4612194984016132833342),(948,138550009200764),(989,963850593868234838),(991,963870387493060671),(993,119861331779735),(994,133602608963667),(998,1135040155125456912),(1001,1040432681274491015),(1049,1094495120471548102),(1050,13429788191944845393964),(1051,183626025746502),(1052,196819561537603),(1053,196819561537571),(1054,12348530737),(1055,3383655),(1056,8929260079443331440723),(1057,3449209),(1058,576511335207616582),(1059,136354006204625),(1060,1053937981860438159),(1061,576527280542285880),(1062,544997684231667768),(1063,576527280542187576),(1064,1693419988130340967),(1065,27717009470),(1066,1612380482799722594),(1067,102266258841655),(1068,576527280542040120),(1069,23690477630),(1070,8590590014),(1071,986403780672577675),(1072,131956831207505),(1073,38689869460746876463071270),(1074,544999334170386494),(1075,8486475169637500256450),(1076,463918594602967054),(1077,27649900624),(1078,91277699689437103546294314),(1079,3023151),(1080,131956025983069),(1081,28723642430),(1082,20871905342),(1083,23623245841),(1084,91277847263391892245962766),(1085,8965991420966902775942),(1086,118209782169742),(1087,13577348635934796931113),(1088,118211527385238),(1089,38690090848700109802635312),(1090,1040450275608158358),(1091,139104596893867),(1092,1139547611231568050),(1093,576529479028408349),(1094,9297816617319285096494),(1095,13688060632172052971580),(1096,3514721),(1097,2744623),(1098,2892123),(1099,12802319643320634392602),(1100,3416379),(1101,3121499),(1102,1134987379708313724),(1103,2028448957264014187371642338213922),(1104,3481903),(1105,623997044361407791260415492263),(1106,14765744323),(1107,2810167),(1108,16980418780),(1109,3449175),(1110,3383639),(1111,9335079443522806939842),(1112,2892119),(1113,1089973376754573478),(1114,3416445),(1115,1121515066820493479),(1116,138550344384558),(1117,14315123807345938333762),(1118,16980418748),(1119,95669055717422),(1120,1139547611231617208),(1121,102816686686381),(1122,133606032556210),(1123,16309330098),(1124,139100771729562),(1125,7932924192900087103622),(1126,102814740168794),(1127,96217603424395),(1128,102816082477195),(1129,14430003350),(1130,2580791),(1131,18136064257745605194104854),(1132,4612194984015327526960),(1133,1139547611231699122),(1134,9150283194377475915866),(1135,3383631),(1136,194069171617806),(1137,194069171585038),(1138,2842967),(1139,1139547611231748312),(1140,136351656714294),(1141,13208413754460270542886),(1142,783706608773414958),(1143,136354877939814),(1144,16309330130),(1145,4722884453457749270590),(1146,16644964481),(1147,16711983288),(1148,136351858475181),(1149,120406858686539),(1150,3449203),(1151,1418697662014308402),(1152,3383667),(1153,3039601),(1154,41376927422658410936198717563786805270),(1155,4464634533977390506009),(1156,1855553423341846584),(1157,7158142940600452857990),(1158,1135037413930401964),(1159,153521491862228812826698629134),(1160,381132867843024945416319464148066944294922),(1161,2028404384168011861222355525255174),(1162,9150666050926021115950),(1163,316949224343263289145656016946),(1164,284744949599716521441556217878),(1165,16913219677),(1166,153522700935622380045549748238),(1167,138553297887436),(1168,1135009373028163751),(1169,1135039609732268201),(1170,9150422825756194070571),(1171,120960977617083),(1172,10335928343),(1173,14020102025498824900637),(1174,1400683263504826418),(1175,13872528070709923864632),(1176,7505387898412236316570225952514146),(1177,139102985822269),(1178,13577380161131920097297),(1179,153522700935649406041897353242),(1180,76472970792326687528386754),(1181,136355885498585),(1182,569517102982069618609310728327),(1183,139102986403957),(1184,139100838338653),(1185,990912328639144083),(1186,94904919870141509616984090),(1187,13355929156954310008879),(1188,3416427),(1189,2974007),(1190,139100838338669),(1191,1117010361103884343),(1192,1103514963975757970),(1193,103366375375017),(1194,139102986403949),(1195,14698438810),(1196,139104597278907),(1197,13577871088677286715472),(1198,14020088508102268911676),(1199,188023401275474),(1200,101167351906355),(1201,118211594215559),(1202,8412710712439907877058),(1203,118211594494102),(1204,120410617782426),(1205,12323397936965059993680),(1206,120410952851598),(1207,76171514204267911373512871),(1208,2744635),(1209,100067102228534),(1210,12214476854),(1211,75264635363109006095352008),(1212,1058466323049431179),(1213,8486326530506415587462),(1214,134156726722611),(1215,1094477526070509718),(1216,136905573728361),(1217,1094477526070542490),(1218,102815948423322),(1219,139104060383445),(1220,1139547611231781084),(1221,68727261855773),(1222,1094495120471548054),(1223,95667377791114),(1224,1139539913039519898),(1225,626469297367214153663883133102),(1226,1094498968963555482),(1227,1085463173546958894),(1228,1121530462063894697),(1229,136905573990569),(1230,1094498968359362743),(1231,563016481592819768),(1232,8590688318),(1233,133597307232307),(1234,10330721639373927006225),(1235,247615514018863101733507317766),(1236,1053963273782313164),(1237,133603012305043),(1238,120409141239986),(1239,139104060407995),(1240,184176788340816),(1241,576511335207616526),(1242,62128581591054),(1243,282281160255261575416230772770),(1244,100617260703910),(1245,576508586428514326),(1246,136905573990583),(1247,1558314196654440474),(1248,576511335945879578),(1249,409872650295549978),(1250,9335174031210079281335),(1251,133605831155925),(1252,193522637348956),(1253,4722645736836559159318),(1254,563012083009781852),(1255,70374113493062),(1256,11677605934),(1257,950360688727310483),(1258,614054531429511088533861261329),(1259,202317723697256),(1260,8966176068551893532811),(1261,14832107582),(1262,188030649557079),(1263,544999332760772664),(1264,576517382991233046),(1265,27918336062),(1266,70377133293597),(1267,25569525852),(1268,1504258905759424519),(1269,284756435538809090376894529542),(1270,4722875446808317394992),(1271,127005270818862),(1272,70125077064037075755778182),(1273,4722645738485490991130),(1274,1504261105521393734),(1275,986383986308726830),(1276,4612231017210392862776),(1277,118761685926023),(1278,233651187531790),(1279,1630361895557619754),(1280,1139547611231781052),(1281,132503769120937),(1282,824254399454986286),(1283,136904768684201),(1284,584376614251186022334317297803),(1285,1121523865061089449),(1286,8486331036855090659496),(1287,4722645739035850784794),(1288,136901479940246),(1289,1540278906819895321),(1290,13318999627365622546498),(1291,13318846477486608433158),(1292,1544805049053282360),(1293,120960977551547),(1294,120960977428555),(1295,2535581007851665260734022372622370),(1296,1657393389933256808),(1297,576511335945879626),(1298,1612345848116297815),(1299,118211594076231),(1300,9335169527061367455961),(1301,24764219472),(1302,100957333674372041076719688),(1303,114852675792886373922201692),(1304,104580053358429769665429575),(1305,124829560836986353281097802),(1306,599232500292505206097327055048),(1307,68623707742041399686125640182605037602),(1308,1139544311555875029),(1309,7261830577983853547571568783458310),(1310,1012735900393173226457181380626),(1311,103375628089504463476916294),(1312,76473265980763713637466300),(1313,8590860350),(1314,100957481266341228285886534),(1315,73148646153823890047664332),(1316,23623368817),(1317,576529479565541436),(1318,114852565094406983399596124),(1319,183632065593358),(1320,139100771664026),(1321,1745105),(1322,139100771778736),(1323,1040450275608019079),(1324,8929066404872709161106),(1325,8929215044004330766538),(1326,828762947153215635),(1327,1085495067505197165),(1328,12618392697762621079574),(1329,70729097265498520244568235),(1330,129205167038618),(1331,1094478076094660755),(1332,8634067138824306376842),(1333,1072111691360620170398830813226),(1334,1094477526137757862),(1335,136904768422005),(1336,1139531664621707437),(1337,136901815623856),(1338,563009332418404381),(1339,8929061901822569136274),(1340,1089998115900416135),(1341,9187505488733838868674),(1342,837765199746654363),(1343,9298280542512233480376),(1344,1139539913106481325),(1345,9335110971468977643707),(1346,1089974476467519658),(1347,76473598085222830704124086),(1348,16242270435),(1349,9335142501614171562171),(1350,102816686669997),(1351,2028384577127457100133599765872650),(1352,4722888963654916128830),(1353,1121523315305275561),(1354,819750795531894807),(1355,1062978719843696715),(1356,1540294301392265303),(1357,8966176069101918019757),(1358,626472924476854024459007885506),(1359,136904768684215),(1360,1026942225639629000),(1361,73450729886136926427529384),(1362,8412701700842472407194),(1363,1094478076094898330),(1364,1080992019110232241),(1365,9335174029561080512725),(1366,9187564044322335940742),(1367,9334881260397170851886),(1368,1139544861915447469),(1369,1585337445162647569),(1370,1139547607473193129),(1371,14020088512500852293692),(1372,118210788769875),(1373,1139514621251878958),(1374,121510666272969),(1375,1121529913046393045),(1376,119311374639304),(1377,1094477525197996179),(1378,851283146125410358),(1379,7584186472),(1380,1089990971155439762),(1381,3039575),(1382,10330289283364003389447),(1383,1080994218402029740),(1384,576522881690107921),(1385,1540294300586926102),(1386,101167352037427),(1387,103366643761299),(1388,118210855911559),(1389,76472970792326687394119834),(1390,7969961822627082592394),(1391,73148055835466941607329927),(1392,873796744135131270),(1393,8966135548799832473746),(1394,1035946125889290383),(1395,1035946125889290374),(1396,1094498968963571890),(1397,73450582456316567458594962),(1398,8929066404873044705419),(1399,981902926401323098),(1400,8929061902373465800850),(1401,599232499111764944048062873734),(1402,837769597793140799),(1403,38690238422652148918124592),(1404,1139544860774793404),(1405,136905574121641),(1406,1418697662014439506),(1407,13651113095330943262802),(1408,287236848757067428619941765146),(1409,837731656990597167),(1410,13651113095329265180727),(1411,15369437304),(1412,15975159617400802197542),(1413,93695994050526330485137446),(1414,29922832695026112912244742),(1415,132503702012077),(1416,128107534688406),(1417,136905573990589),(1418,134706416558269),(1419,118209245298823),(1420,599232499111764944048062873743),(1421,76473708734147778764562586),(1422,7158142940600452931722),(1423,20106946762926914808466907235166257186),(1424,1053944579064422543),(1425,981884786002575423),(1426,100615448510550),(1427,599229175598864247485581377675),(1428,824243403734728790),(1429,16174686254),(1430,873799495061913738),(1431,114852675792886373922201660),(1432,16616688715103144019930474951534026758),(1433,85837127803408787347546131),(1434,13651113095330943262770),(1435,842274297401966763),(1436,7583907854),(1437,1135039056083550270),(1438,2883697),(1439,193522637447197),(1440,13577366650333306880080),(1441,183626025746446),(1442,120409141239978),(1443,3357667750071486357530),(1444,1089965679099134066),(1445,125356205269127),(1446,8412589094357435801746),(1447,1504261105521393678),(1448,120409074057386),(1449,23623245916),(1450,981886985562701887),(1451,4722884447410435317786),(1452,10334953487),(1453,103366643761291),(1454,133055739748507),(1455,9335169527061300076717),(1456,1135043461848514738),(1457,3948013093976497405969),(1458,3948013093978510696465),(1459,576511334804496398),(1460,3948017612971569192974),(1461,4243165518152533008410),(1462,5276250740824702705681),(1463,9335142475223409205418),(1464,1053962723422060682),(1465,8634062613231090950282),(1466,9335151508261589835914),(1467,3948013093976497332238),(1468,120410080493661),(1469,13355929156955920621615),(1470,12359597778953730048014),(1471,100067303047222),(1472,139104060145757),(1473,16617053857904990317674203731435069449),(1474,1053927533948952634),(1475,1121499123834814637),(1476,6863008546769201127487),(1477,16913465473),(1478,23623245887),(1479,508966135749009425),(1480,1099011912761753775),(1481,136901480038566),(1482,66528037666919),(1483,614090803521209612104739840026),(1484,7933045808233914359942),(1485,7158165463545855164550),(1486,8634058106876576776218),(1487,102260823253050),(1488,846779546028163215),(1489,9150634525731381903510),(1490,133055068455091),(1491,8966086009752880930875),(1492,986406528444915883),(1493,1121524962492252266),(1494,968389380350853254),(1495,134704335896755),(1496,1612345848116207654),(1497,37783396492987539472703513),(1498,986394982230483078),(1499,1135035757280059467),(1500,23623368721),(1501,6752183951195412414550),(1502,8597218685024632193218),(1503,139100570378413),(1504,8486475169636828758150),(1505,4243192539750297124886),(1506,7932942225440269975638),(1507,1121514518809747640),(1508,6899870495975064780863),(1509,623994323983048603490887319612),(1510,103372086837130236762152982),(1511,16711983318),(1512,138552559222877),(1513,1139514067401556016),(1514,132503366410294),(1515,131953609809974),(1516,62129655119889),(1517,1080994218401956011),(1518,1504258906229432337),(1519,5681989031855286378513),(1521,127005807337531)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576655,get4 s2576655 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576655 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1dac03280b114c1 0x1c0410888ad0532 0x175c1f44065852e 0x1dac5b28b7e80ff) (w 0xa5c371871d0532 0x11cc2128a3a82a3 0x2445228be30f2a 0x167431385d302a2)) (q (w 0xbf403880b1147a 0xdc16b86611376 0xb7c03282b90576 0x1cec3c482990b12) (w 0x84441f88ad11be 0x197414b86e30e02 0x13a43cc406583f6 0x1dac3408b888123))) (q (q (w 0xa5c12d86e30532 0x101c0cf889e82a3 0x29407b80f5080a 0x78457a40f581a6) (w 0xa5c14c876b03be 0x6440fb40f784b6 0x39445283710236 0x2d54498850d12da)) (q (w 0x13b43cb8b65084a 0x14fc2be8af50f36 0x14944c5879f177e 0x119c234879d0aca) (w 0x240434c82990ed6 0x9fc38e86e30422 0x96c02680f7054a 0xa5c032878d02a2)))) (q (q (q (w 0xb5407f8ab883ef 0x2d5422789310a1a 0x13b43cb8b65084a 0x1dac29f857d0f36) (w 0x240434c883f0532 0xa9438e86e30422 0x1943c6804d01ee 0xa5c12d84c70f3a)) (q (w 0x2d944578b548577 0x6442c08797002a 0x266436381cf09da 0x1e4c263879d0576) (w 0x1e540a8871d0dc6 0xa643b58bbf15ea 0x1943c6804d01ee 0x3ea15dc25b052e))) (q (q (w 0x83413081f91662 0x2b43cd89110d0a 0x1745aa81050156 0x2d9425c803f00b2) (w 0x1e5c0b7819107fa 0x58427681cf0b02 0x1c043c8873b0f12 0x19942e185bd0e3a)) (q (w 0x1b8c4f4827f03f6 0x2bd425a821111be 0xa9414c876b177e 0x1943c6804d01ee) (w 0x2baa07bc25b052e 0x10945aa879b12da 0x96c38e86e316ca 0x11445bf8423052e))))) (q (q (q (q (w 0x92c2d085d10262 0x3dc2b2879d00a6 0xa643b582bb0a4a 0x1c0441f87910e76) (w 0x1e340a884f3009a 0x84446f89e900ca 0x16ac49a81db03b2 0x1b8c2c481fb0cbe)) (q (w 0x1e540fb8ac7096a 0x27345bf4065852e 0x7dc032879f0812 0x1c7414c876b0f2a) (w 0x1dac0488be3052e 0x2d5a032c2970532 0x3de200809181b6 0xa92048c5890121))) (q (q (w 0xa5c4ba413191f2 0x13a44e8406580ca 0x7de2c4888a82a3 0x1b72106c35f0df5) (w 0xa1c0fb421186be 0xaee14c815084c3 0x2a6422a866b0855 0x237c456883f147a)) (q (w 0x162420b82270cb2 0x11ce5da810485fb 0x1bc43958b650fe5 0x100403f45d3902a) (w 0x265c5ef407f81b6 0xa6427487730dc2 0x189e032887d0576 0x8f446580a115cd)))) (q (q (q (w 0x8cc5574681809a 0x1e0453a85230f0a 0x4e41b884250932 0x27dc4e783bf08aa) (w 0x1dec3be8b9d05ba 0x19427382bd09ca 0x20fc456871b01a2 0xaec2c4841f0cb2)) (q (w 0x22fa342c1270532 0x274105488b84a2 0x28f41d28618932f 0x156423783130162) (w 0x273c4dd83bf109e 0x90c12982dd0f06 0x1a1411f877b0efa 0x22b442184e709ca))) (q (q (w 0x1bfc32c865d11be 0x1942c480ff083e 0x1dbc3bb87370576 0x258a237c2990ee6) (w 0x2b9a342c9f70726 0x270400484eb06e2 0x1dd40768b9d0802 0x8fc04e820b0d0a)) (q (w 0x3fc237804d047a 0x19412d85890e36 0x189c274829901a2 0x82c005814688df) (w 0x1a1616e881c8c4f 0x242a4ccc103047d 0x82a4e8c0190022 0x1dcc00880570156)))))) (q (q (q (q (q (w 0x943ba82dd00fa 0x8fc11e8b770cc2 0x96c08081030dc2 0x139c3bd846f00da) (w 0x19438d84e50efa 0x2dc251dc29909d2 0x2c008877513ee 0x146c3c08b191532)) (q (w 0xf0c2928371015a 0x210c4558557077e 0x1e0c16e83530c62 0x90c02682530ee6) (w 0xaf4272877b1476 0x11bc03684e709d2 0x19414c825b0b12 0x8c11f42bb8576))) (q (q (w 0x28ee09f86c688df 0x2f7a51ec09f0a45 0x265c11e4a6185ba 0x7344cc4997820a) (w 0x82a0e6c06504a6 0x4ec363853f13a2 0x8fc11e8abb004a 0x7340808103008a)) (q (w 0x194129829904b6 0x2462008090839b 0x1c6c3c087730eea 0x49408749998532) (w 0x4d44b782930026 0x25441fa899909de 0x2f406080ff0172 0x96c4598997162a)))) (q (q (q (w 0x153c0328253160e 0x26661af86f492df 0x2abe2c4841f171a 0xf04392842f0fd9) (w 0xdc45578659115a 0x2b406082370a46 0x1a4c3fe4ab980ca 0x2f2c40e8825041a)) (q (w 0x237c2c4891b0aea 0x2abc32d88b50cb2 0xb0c20a88a49633 0x2ebc5d68b19176a) (w 0x4f455c8105047a 0xa5427784ed0cae 0x25bc29f8541008a 0x94c14c825b0a4a))) (q (q (w 0x7360e6827f00ca 0x30445989c707b5 0xc2432b8a3b047e 0x261c1ed42958aca) (w 0x8fc27c80c1096a 0x2aec32f81610b56 0x1b84022887706d2 0x119c18482950efe)) (q (w 0x16240e689bd0aca 0x194129829904b6 0x73603282bb14e6 0x44214aca3b047d) (w 0x21a437c496f8172 0x210c49788698fd6 0xaec2c48aaf0cba 0x2072497c06d039a))))) (q (q (q (q (w 0x149c4c3c3f7115e 0x244427830f0fe6 0x1cac00c83691672 0x185437888190fc6) (w 0x162449788011036 0x24be080806d039a 0x3fc0608a610fcd 0x2dc251dc35f00ca)) (q (w 0x29dc050801101c2 0x2d943fb8a3b0482 0x19412d872f0dea 0x13b440f84ef102e) (w 0xe941df4a618576 0x155c3f382dd146e 0x22b44218243009a 0x28ec32c865d047e))) (q (q (w 0x162437a8aaf06be 0x20a43e7875d00ca 0x298428582bb039a 0x13bc15d8817103e) (w 0x28641e14a6189da 0x18542c482dd08d2 0x2b405e8b250c52 0x14c00d4a1980ca)) (q (w 0x2e3255cc6150c52 0x11a42ac86bf1122 0xd408c46bf8b12 0x9a40548281019e) (w 0x16f42d78a370b46 0x199432c80710162 0xda455788691376 0x1be4411873305ba)))) (q (q (q (w 0x1f5440687130fd6 0xaec2c486bf0ec6 0xa1c40e4a37839a 0x14942d78b7504d2) (w 0xda4557884f0cca 0x28dc40d86f10e56 0x3440b78191032a 0x7403d8105039e)) (q (w 0x162453b850b1572 0x13bc0e682bb04b6 0x1341218a6109da 0x19412081eb053e) (w 0x414186892e946f 0x80404e82f30072 0x29841208a370016 0x944247824306da))) (q (q (w 0xf7427782bb00ca 0x2862497c1cd009a 0x194121892f0172 0x24be53084ef039a) (w 0x8fc15281030349 0x13b4032825b125e 0xb741b48bde925f 0x1b0c3a488010dde)) (q (w 0x1ab62c486ac9433 0x2b1c51bc4bb0b41 0x34c234824b0b32 0x1c2439287eb0fca) (w 0x1ab43a387b90fbe 0x16bc46f826913d2 0x2abc1af86650cb2 0x1ab2557c1cd0576))))))) (q (q (q (q (q (q (w 0x2abc3758ab986ba 0xdc41fe83aa955f 0x1f8c2e983fb07ee 0xd7435687ea9633) (w 0x53455746bf8d7e 0xa940f5827f1432 0x2c6435f82430476 0x174082887d015a)) (q (w 0x73c0b7805902fa 0x2984497803f00f2 0x13b427781cd00ca 0x207423488308d7f) (w 0x286625487e6925f 0x2662530c4010dd9 0x2abe15d899986ba 0x2e643f382dd05f9))) (q (q (w 0x36c4e1840106e2 0x1d7409e812716ca 0x19409f88170f9e 0x1a040368a1885fb) (w 0xbf43fb80e1020a 0x4f4008808d0172 0x19435f813f102e 0x196446f86f50e5e)) (q (w 0x2abc2c482bb083e 0x2ed451d81049633 0xe045cc87e69477 0x36c4e182fd06e2) (w 0x205c09e8a3b0fee 0x1e437a8065027e 0x1cbc58c8621002a 0x19435f813d0576)))) (q (q (q (w 0x4434042fd955e 0x3845ef43818172 0xefc47586f11082 0x107c32c883f115a) (w 0x149c4c54a3b8b12 0x261c5abc2871633 0x4140368351061e 0x206404887f301c2)) (q (w 0x19405c80191002 0x162420f865911be 0x2f7a4c3ca3b05ba 0x20b416e8a9911ba) (w 0x444c3881b0df2 0x123c1b682f3061a 0xf7409a80390576 0xe0420f8659115a))) (q (q (w 0x19409f82fd027a 0x16240e686bf024e 0x1f1422a48dd955e 0xefe40d82dd077e) (w 0xefc42785251721 0x23744d582010486 0x196441f88ad0032 0x49c032813f083e)) (q (w 0x2abc2c481cd0d7e 0xd4418a88348f8b 0x1fa40388691084a 0xcec4d58b0d0b4e) (w 0x13e4121824b033a 0xb644f4845109fe 0x214423488eb109a 0x1f8c3f586eb075a))))) (q (q (q (q (w 0x1d1c3dc87df0e12 0x20fc2d588430f8a 0x196432f865d11be 0x16240468381083e) (w 0x4fc09e8127039a 0xbf455780650d7e 0x186419c80f4811b 0x1fa401f85290b46)) (q (w 0x21f218ac43d0f76 0xebc03c839f176a 0x234c57383d10d02 0x1a4609f813d0182) (w 0x1a4416c89e90629 0x179c2fd81dd049e 0x85c08c85a70b8a 0x156416a819d02aa))) (q (q (w 0x20e441d84ff09f2 0x20fc2d5884311d6 0x197421e85c311be 0x131c33286590cbe) (w 0xa5c14c8589083e 0x11a4032813d024e 0x2ed427685d282ab 0x1f8c00a807910fa)) (q (w 0x1afc09f813d0c2a 0x27543fd41dd80ca 0x21f40a0824f86e2 0x1be403c80c115ce) (w 0x7740aa86290fd6 0x1afc09f813d039a 0x23417e8aaf00ca 0x2b423987fa8283)))) (q (q (q (w 0x5403c86ad0122 0x4f440d8629105a 0x23aa0aac065027e 0x196441f829785ba) (w 0x4144ee8ada862b 0x2d5c3f9881d176a 0x206400a80790122 0x22b418a88010c2a)) (q (w 0x49c2c4841f0cb2 0x554032813f027a 0xef417983dd061a 0x73409f848f0282) (w 0x1afc09a813d0072 0xdb417e8aaf00ca 0x322048c08d0576 0x29407a80b1010a))) (q (q (w 0x85c0ce81190b46 0x131c27f84f90ab2 0x16ac33285c30b7a 0x197442183ad0cbe) (w 0x1b3a0a0c589083e 0x1d4203fc40100fe 0x55600a8391115e 0xa1c4c5833b04c1)) (q (w 0x1fcc5da8155103a 0x1f1c3ff880100fe 0xd9a03fc0150eaa 0xb7c03f847505ae) (w 0x185438686f1075a 0x194441f8843052e 0x107c32c865d11be 0xbf455781270b12)))))) (q (q (q (q (q (w 0xf741868091011a 0x73415d848f06da 0xef417981350072 0x19435f813d027e) (w 0x29d45df883080ff 0x10ac11984990026 0x20fc33483bf08aa 0x2c432c85a3115a)) (q (w 0x1ab420f801f139e 0x1c4c434803f05ba 0x1f54407881b0c52 0x16241de807f0ec6) (w 0x4f409a8127039a 0x2abc03286bf027e 0x1fe048850b011a 0x3045738393049d))) (q (q (w 0x2c603287eb0df2 0x1ff2127cbbf0025 0x1fd425b8013177e 0x13b44e18b970fe2) (w 0xe4c43e837101a2 0xaec02680c115ce 0x4fc09e8135039a 0x19404882fd0d7e)) (q (w 0x12641a8426180f2 0x19ac07a842b0102 0xb640ce85a7161a 0x27a4475845109fe) (w 0x170c46f883f0b56 0x196432f824d0496 0x107c563884d0cca 0x1ee43ef87090dd6)))) (q (q (q (w 0x162401f82610e8e 0x11a42858aaf024e 0x4f409f80910162 0x7740e680650d7e) (w 0x20617e808d00fe 0x2043dd8b250d01 0x4fc09e808d00fe 0x232a03fc0650d7e)) (q (w 0x3041c08735049e 0xb7416c87250676 0x93432c883f11d6 0x107c2638ac70486) (w 0x1bf43958469109a 0x1ca439987210e2e 0x162455782fd00fe 0x4f409a8127039a))) (q (q (w 0x1fe03286bf027e 0x22ec31c82dd147d 0x1fc15d80448103 0x26da046c56f0532) (w 0x1a6442184a1075a 0x3f2048c6590cba 0x3ea042c0cf010a 0x46459885a301ae)) (q (w 0x2c604280a7014a 0x169c18985290c31 0x97414084a30122 0x1ddc39b82df0162) (w 0xda4427871b0ede 0x237c33285c30b7a 0x11d41d686590d32 0x21dc32e88430ab2))))) (q (q (q (q (w 0x7343c185890dfe 0x1343b9888b032a 0x1dfc03286e117b2 0x12d414c82bb00fe) (w 0x14942c1858507fa 0x1dfc3708369109e 0x7343c185890576 0x1fc0468785053e)) (q (w 0x2b406640918532 0x4ec0b6823f0062 0x1dec04882a51576 0x156423386650b7a) (w 0x1b8443b865d1086 0x1e0c15d877f0dfe 0x2343c28589039a 0x27bc14c806500fe))) (q (q (w 0x1b841b48915109a 0x1fc3c182bb0efe 0x22a046c299039a 0x127c05284f51662) (w 0xc3c01884230192 0x12141fd816d08ca 0xb5c0aa83710282 0x1dd416f83c105aa)) (q (w 0x2d943b9803f17be 0x2b43598a0501fe 0x13ac459823f0efa 0x1ddc39b87790276) (w 0x2aec0a6871b0ede 0x2341258243054a 0x16dc1b481cd0f06 0x22b446f86650b7a)))) (q (q (q (w 0x1b8443b86590d32 0x19415d877f0dfe 0xc603f829904b6 0xfc17182db0281) (w 0x16240568a051376 0x1c6c3b787770e6e 0x19437083690dfe 0x1dfc0e6878308d2)) (q (w 0xfe14c82bb00fe 0x126c0a080d704d1 0x23ac22882e305b6 0x8fc11e812703d6) (w 0x1dbc3bb8737007e 0x90c152827f0e36 0x20fc33285af011a 0x1e0c23484f90cb2))) (q (q (w 0x16ac2c48369039a 0x1bfc37088770cbe 0xa6403282bb0efe 0x2e9c3c0403f80fe) (w 0x114416a842507a6 0x30411f812711d6 0x234121803f0ee6 0x1b8443b8659107e)) (q (w 0x7343c1846900ca 0xa6415d807f0efe 0x27a403885a2807f 0xccc19c8b3901ea) (w 0x1a3c01f88350572 0x13fc0ce85c70232 0xc43bd846909f2 0x1dbc3bb87370b12)))))))) (q (q (q (q (q (q (q (w 0x2aec0a6871b0ade 0x2341258243054a 0x170c1b481cd0f06 0x16ac32c88df0cca) (w 0x1bfc37088770cbe 0x1fc14c82bb0efe 0xa6415d807f008a 0x3fc3e989f68063)) (q (w 0x28b41ba8428807f 0xfc1fd830f094a 0x2a43048371173a 0x27bc24b84b90c32) (w 0x186c305871b0dfe 0x84c2e285a10b4e 0x1cdc12f819f04ba 0x194223876f0eee))) (q (q (w 0x227a01fc2990486 0x1bfc07c824b0152 0x1dbc3bb87370e36 0xcc03a808880ff) (w 0x92c2d08599011b 0x1bfc37080d301ae 0x1cdc01881d10e36 0x1fc14c876f0eee)) (q (w 0x170c2db84b90976 0x154401f82990cca 0x16ac27e847708ea 0x1a6401881d10cbe) (w 0x105c32d865911be 0x1fe14c89ef0b12 0x149425a82a10b05 0x210c2ab833b0f0a)))) (q (q (q (w 0x197c2d584fd0cba 0x162401881d1082e 0x1fc14c876f0e6e 0x87203fc47708ea) (w 0x2460f88281014e 0x184a058c33708f5 0x29419c8063003e 0x33404580890152)) (q (w 0x244058815b019e 0x22400f80c880c7 0x24c06b859d0066 0x7c410a851101f2) (w 0xfc23d80b10cf6 0x1cdc0e8806302b2 0x1494223876f0eee 0x1b840ca871b0f02))) (q (q (w 0x4ec37f8031117e 0x119c2b2853f1166 0x1a6c279804500ca 0x7e14c825b0f06) (w 0x224060806d132d 0x7c17a82fb07b6 0x1141db853f0dc2 0x1e0c34d8a9f0aca)) (q (w 0x24042d584fd00fe 0x16f42e188df0d32 0x197c32d88910b6e 0x162420b86650cb2) (w 0xa6412d803103a2 0x7e279846700ca 0x119428a85810089 0x2f644dd84b505aa))))) (q (q (q (q (w 0x8ec05686b30ee6 0x7a40ae88b3047e 0x13cc0e885891116 0x194018825b0826) (w 0x112019c2990dc2 0xcc0d481ab1702 0xc4209801f07fa 0x7e27984670532)) (q (w 0x1d7a019c15d1165 0x109a00fc299003e 0xa6401881d10b12 0x1dfc2098a2b003e) (w 0x7e27382990b12 0x3f201fc47f0ac9 0x1b6401840639662 0x94c48a407f8532))) (q (q (w 0x7c14c80650486 0x2c05e8af08117 0x14fc459815d028e 0x119c23487830aca) (w 0x21dc32f85ab09fe 0x11437083690116 0xc40e880650b12 0x1dfc00f877b04b6)) (q (w 0x43a00fc29900fe 0x20b203fcb2d027a 0x14a045c81908d2 0x5c30a40918496) (w 0x7840ef8b4b0026 0x5c31440f59002 0x3f6407800d0026 0x1940b181df04a6)))) (q (q (q (w 0x297209fc01f0062 0x12dc5ec41418172 0x1fc007862882b3 0x8fa0adc80f002e) (w 0x2c94469419f81fe 0x1fa0e6c00f0f76 0x56c47b8017024a 0x7840ef813f00ca)) (q (w 0x4a0adc031003e 0x203c00941dd91ee 0x7c0f0815b03be 0x7840ad81dd0062) (w 0x7c018813f03be 0x1940e3823e827f 0xc4151801f0062 0x1fa429387ec82b7))) (q (q (w 0x1a7444881fa83bb 0xc40e8858909fe 0x200400941fb86ba 0x2f405c84ef0c2a) (w 0x7840ef806502b6 0x7ec2348031003e 0x2d2c3104065827e 0x4c00b81e31012)) (q (w 0x78c0ef81e11012 0x7e032801f0062 0x8f2018c35f0d59 0x5c3104065809a) (w 0x56e1d983ce827f 0x9e20f1c1e5170d 0x1ba413c41fb812e 0x8760f38952842b)))))) (q (q (q (q (q (w 0xdda125c1ff16c1 0x277a127c4d70a8e 0x19bc2b9425d8812 0x97e2c484b7084a) (w 0x29b2130c28b0231 0x204a134caa302ba 0xa5e407880b0a4e 0x18a444e85271691)) (q (w 0xa5c0068013002e 0x1ae03581ae852f 0x8cc13b429989b6 0x5c08a42b9839e) (w 0xaee21f800d0026 0x152a16dc1df1519 0x149c41342f38766 0x100c3fd42fd9056))) (q (q (w 0x240c27d43158e66 0x162421284690a1e 0x6660cc8a8e866f 0xa9219cc5270f39) (w 0x155219dc25703c2 0x29c598436788d2 0x3ee07d80f9014a 0x27ea1bac3930a35)) (q (w 0x162455943778726 0xe46193885e8703 0x12ca1d6c5ab0771 0x7fc13b43bf9512) (w 0x29b4014823c8827 0x1b0c11e442783fe 0x2bda014c0290272 0x151c2c1442986d2)))) (q (q (q (w 0x11ce2c489168857 0x106a242c3850b31 0xc044b2448f8b12 0x12661e783d311a6) (w 0xa340c1841316bd 0x131e1f7839a8937 0x18442158acf0a91 0x16241b4884e89b7)) (q (w 0x15141da85668aa3 0x96012846e8aab 0xc1e18383050ad5 0x8f2237c1ff0a95) (w 0x17160fe8275012e 0x97e293846904bd 0x174e26d81ab0855 0x8f411f813b0d85))) (q (q (w 0x16343688ab68bcf 0x182e3068a9e8bf7 0x12342b5461b8912 0x95c24186398aca) (w 0x19ae0fa822a8cd3 0xaea337c88f0a1d 0x95415d468195f6 0x152c1d989fa8d23)) (q (w 0x12ac0c7454b891a 0x2aa34dc1a709de 0x9aa359c05900ba 0xfcc068837111fe) (w 0x18aa35fc01f07ee 0x201400b8013001a 0x5c00681108db3 0x94415d8b608dc3))))) (q (q (q (q (w 0x238420c46e984a6 0x1db237ec0770632 0xf6a384c487003e 0x8ec5ea47478182) (w 0x19942f288788ea3 0x1d4420c87410536 0x43c03b835f04ee 0x3436c81110036)) (q (w 0x1b0c09280170026 0x161c5838b2b07fa 0x7440f284e50a06 0x1d462a78a03054a) (w 0x6fc22a834d0949 0x180c45086730d0e 0x1094096817504c6 0x139445f86150db2))) (q (q (w 0x7d400f84e909ce 0x2d2414780b504fe 0x3415d86c311b6 0x153c58380170026) (w 0x25ca1a6c7510526 0x34087834d0476 0x2c1c00986c3002e 0x1d4414981250a9e)) (q (w 0x5b44cb814a869b 0x2c1ed803b0176 0x1424274830700fa 0x15ec29f854509ce) (w 0x2c00885650ad6 0x79c3a88489051e 0x14fc2b2403b869a 0x1d7e50a847c82db)))) (q (q (q (w 0x1e9c37284010df9 0x2b9a37ec7af0e3e 0x1db6004805f0206 0x46c05f8ad907a5) (w 0x484552839f0eda 0x3b40048ae68edb 0x2bfc3d947bb873e 0x1f1644c86a104ce)) (q (w 0x1e1c3cd8afd04cd 0x6fc1a9812d089a 0x11363e285dd0c5e 0x1f1600f829b0f0d) (w 0x1eb437280770899 0x2bfc37b47d38f8a 0x11363e2844d00ee 0x1e5440c81f50d7d))) (q (q (w 0x99c30088fd089a 0x1f141f983710fa6 0x101416c875e889b 0x19cc07d835308a2) (w 0x1aa435285c30c66 0x109403b812d0a1a 0x1eb437287030f0e 0x1ecc3d487a10e3e)) (q (w 0xdc4226810902ea 0x2c043cb40fb87e6 0x1f1407d88210f5e 0x3941b8811b003a) (w 0x4044cb87bb07e6 0xd143b680d101fe 0xdac1ed82c3065e 0xcf42b5818d0e12))))))) (q (q (q (q (q (q (w 0x14242748357060e 0x15f42bd854509ce 0x153c27985650a4a 0x534149828f04fe) (w 0xec0f3875109ca 0x761a6848902da 0x4b45bd894b0451 0x3ee27488be8077)) (q (w 0x63600e825709ae 0x7d414d84250075 0xd1614782768077 0x139c30a803b016a) (w 0x236c30f8111031a 0x1b0c00b800d0db2 0x25cc15d81250026 0x110c25a84c909ae))) (q (q (w 0x7412b82530486 0xccc1d28a14831b 0x143c17c815708fa 0x114422a84a50a26) (w 0x10940ba803b036e 0x17d434386731142 0x7d411485f10d42 0x2eaa01dc29b025a)) (q (w 0x2d4199c03b09ca 0x185446d8b49068a 0x44c088860f054e 0x25cc121854f09e6) (w 0x95c09282bb04a6 0xccc5a442a7803a 0x96c199c20511b6 0x25cc121854f09e6)))) (q (q (q (w 0x7412b82bb04a6 0x11361478582869b 0x1f04400834d0f56 0xa9c0068445086a) (w 0xa9e0c6801d04ae 0x200422683330169 0x4c22284350f82 0x90c2a784f3054e)) (q (w 0xaec1298973031a 0x202a153c01d04ae 0x160401d840f06ea 0x153c27984e50db2) (w 0xaec12989730486 0x20043e08435059e 0x11042b182d107b6 0x111422680b50596))) (q (q (w 0x95c0c682a7002e 0x95c07d84e7003a 0x22c420c40fb803a 0x103a153c0b715a6) (w 0x15141a1838b064a 0x161c38484870a12 0x94c27485010b06 0x3ec14981e5003a)) (q (w 0x15142074325831a 0x160c2ae85090686 0x3ec0f2801d0526 0x2dcc3914333831a) (w 0x2d14073818104f2 0x7412984e50666 0x63407d82931402 0x1ae0c9806a8667))))) (q (q (q (q (w 0x144421281f50f5d 0x1dc0df4193920a 0x1ecc37b8175069b 0x228435081931042) (w 0x4b411785f50be2 0x19ac0fa892c8327 0x64e0c987ad1032 0x143435388910831)) (q (w 0x1e5c3cd8795084a 0xfec05683710326 0x12c0288193820a 0x64a028c3570f8a) (w 0x1440d78b2100ba 0xd5c27387c50362 0x103c03580e50a12 0x14241a183fd0362))) (q (q (w 0x157c2a284e503ca 0x90c2c185250aba 0xa4c500801d04a6 0xccc192818d01f6) (w 0x63407d82930b0e 0x1462ca89a0803b 0x3ee31284010e99 0x2c2a0c6c59510b9)) (q (w 0x7c42e4193803e 0xc965a78796835f 0x18c200dc0130035 0x3430a43338b52) (w 0x14064008013002e 0xd422aec0171691 0x162a307c1bb1126 0xd7c37e46a79612)))) (q (q (q (w 0x12641fa46bf8dca 0x20ca37ec39312d2 0x20ca3a8c3030612 0x2ef217fc2ff060a) (w 0x2a843ab883308b2 0x255c055875105a6 0x1d461c983f512d2 0x1d7e00f858f0da9)) (q (w 0xf3a265c01f0995 0x120c503476d95c2 0x1f4e05c807e8f77 0x158a3efc37f1609) (w 0x28223ffc4450882 0x2052025c0550096 0xd4c1a882dd0632 0x20ee25b8b7a9027))) (q (q (w 0xadc15a82c50ce9 0xa340c0841290bf 0x2a0c2768a7c90d3 0x7fc28f48798966) (w 0x163c1b08744911f 0x225e44b83e89127 0x8ea46ec3710a19 0x274c29148e18d86)) (q (w 0x1a1c25048eb8402 0x169430e82e491ff 0x2574204872485cb 0x7c429490384fe) (w 0x245e2388450920b 0xe6a496c6d10ae5 0x1b324a5c5230eb6 0xfa24a9c40906be)))))) (q (q (q (q (q (w 0x73a4b2c577093a 0x10243664973824e 0x1faa4cbc369130f 0x16ac3af49d3831a) (w 0x265e2c7899693ab 0xd7c4e949dd8e4a 0x1c942c8895293a7 0x254e3d2801f0dd6)) (q (w 0x1b3a4e9c9d30dd5 0xe9429e49f78802 0x251600f89449407 0x2132504c53f0b09) (w 0x7c4e94a1586ba 0x12d45ec49d38f4a 0x28ee1b486cc9457 0x165c3758369035d))) (q (q (w 0x1fb44e9801d0fce 0x1baa4a9c7a512a6 0x11f24e9c5971476 0x11f6228845505f2) (w 0x1a8a51dc3ff0ae9 0x24da351c01f02ea 0x280c2894937803e 0x10b418f4a038a1e)) (q (w 0x29760eb86ea947f 0x1612340c4830d01 0x2841024a7d915e 0x13ac21984649507) (w 0x2a660ba82629513 0x1612551c4250a25 0xc2455449db93b6 0xd42552c8c102da)))) (q (q (q (w 0x1dc3754aa980ee 0x251e18c8946955f 0x22ca55bc1351165 0x217255dc1bd024e) (w 0xd7c4354acf86be 0x2b6e1b4882a90d7 0x2bde169848b0ad5 0x107a57dc211083d)) (q (w 0x106c57d8409041a 0x2a340d1898495f7 0x10241be838095fb 0x2c065ee87f295ff) (w 0x15941da830907b5 0xffc3244b058ace 0x49400986e09613 0x2c2e22185828dc3))) (q (q (w 0x9da590c8f11015 0x202c2ae4215842a 0x2cae4cc885c8abb 0x1b3259cc0770ded) (w 0x176c20c4b499332 0x21644a089a08bb7 0x4c087823a9283 0xd744f64b57801a)) (q (w 0x1bec1ff86ec96bf 0x4b45be84a896cb 0x2df646f8bdc96e7 0x154a5bfc13b1165) (w 0x15aa5c0c43d0872 0x1b0c5064b8d88fe 0x3400b801a972f 0x2e660b088b28037))))) (q (q (q (q (w 0x208a5abc6c316ad 0x241784925924a 0x2e9e1488a9a973b 0x372237c46f0acd) (w 0x24c06ec59f0b7e 0x16fe5ee881a8b3f 0x27ae1f489eb07cd 0x18925d5c12d1761)) (q (w 0x2eb6009800d002e 0x4fa5d8c35b10b9 0x1fd209fc013001a 0x14725e5c82507fe) (w 0x2d5a5eac51b1506 0x2aac57b4b57802e 0x2f7e28a85649557 0x99a44dc89b0ae1))) (q (q (w 0x1b645d6817501b6 0x103c2c34be1816a 0x2f960d186e097c7 0x22f426d81e70d85) (w 0xa4c1274be7851e 0x207c00e882297d3 0xa4c5f04beb904a 0x1dc3784be184fe)) (q (w 0x20545ee86f297db 0x1eb45ee86e497df 0x1ec41b387b497e3 0xa4c15d43678f5a) (w 0x8344f2821097e7 0x16444154bf590ba 0x5d440f4bf78b2e 0x4945ab4bf98f62)))) (q (q (q (w 0x24760ba891c96af 0x1baa581cb030f61 0x265e39287ed132e 0x2fee15983270235) (w 0x1cac5fec42516f5 0x30060f282a497ff 0x5c009800d0e99 0x120c0b688b29807)) (q (w 0x202409f4c058276 0x301e16e8816827f 0xd12601c7f11805 0x22f4604c6c30dc2) (w 0x842606c28f1817 0x106c20f835f14c2 0x1bbc00d485b90b6 0x303e20487328037))) (q (q (w 0x304641584090e5d 0x182a607cc0f1061 0x9440ae816714da 0x20a421d88229827) (w 0x23644114c158df2 0x1dc3764c179052 0x30640eb81bc9833 0x157260dc7f70dda)) (q (w 0xdf43fc4c1d933e 0x1c9c3fe874b0fee 0x1faa1bec7bd0ff6 0x2fb22dfc6f90b7e) (w 0x2fb65f788130d26 0x1fb43f581dd0ae9 0x30860f28998983f 0x562611cb070d85))))))))) (q (q (q (q (q (q (q (q (w 0x2d945e587f703ae 0x236a0acc56f07fe 0x122c1ed4bcb8d86 0x30960b688c1138e) (w 0x28241ed8bf3138d 0x5b44608b050612 0xea41ef4c278a7e 0x30a61468a9a87bf)) (q (w 0x20ac3fb8b09104d 0xf4c0168ae69613 0x11842914c2b847e 0x2f7a617cb93185b) (w 0x116c4194bdf88ae 0xf2c232445b953e 0xdd422d855b046e 0xf2e1c98c2f17be))) (q (q (w 0x19d222dcc2d0475 0xb242ff455b938e 0xeec4d445ff8a9a 0xdd25efc54d059a) (w 0x2d922ffc3930bfe 0x1ba25dcc41b1772 0x211c5e04c2d8d86 0x56456d4bc19102)) (q (w 0x56620f841b16ca 0x190a56dc2cd07c1 0x94c1258b6588c2 0x30be0ff823d12fe) (w 0x30763b48c1d01f9 0x209a618c35f0ded 0x2092619c82b133e 0x2e5a61ac7b702ea)))) (q (q (q (w 0x2e5e12988f703c6 0x2401683e115b9 0x1d240a382cb05a2 0x2c3c11f86c3024a) (w 0x182a016cb97141a 0x119256ec25308ba 0x2eec1758a570ac2 0x9ec0fe82330302)) (q (w 0x290c09f456184f2 0x2eee619882894af 0x1244164830914fd 0x200253fc2530c16) (w 0x3f4361829710a2 0x1f344284c33827e 0x30de37c88610dea 0x1b0c14b88651001))) (q (q (w 0x186a61cc13f01fa 0xd7c0bf461b84a2 0xa4c600417f8cb2 0x14244408a409803) (w 0x25ea440c4d703ca 0x22024bdc6c3001a 0x2e8c469897b0526 0x2422440c4e7003a)) (q (w 0xf2c3e1490990a6 0x115c613823f0a36 0x5b4460848308ba 0x28e41f043cb8a7e) (w 0xf3c1e9830108be 0x1d4e3a9861088bb 0x14fc46087c30a35 0x2ac61498ab09877))))) (q (q (q (q (w 0xf3c1e9830107c1 0x30fe29f86c6987b 0x1b92620c4691211 0x1ed43d687b100a6) (w 0x13442a38ab09887 0x2e7c3d345478526 0x24ec0ad8548988b 0x944213811082b7)) (q (w 0x267437082b50e32 0x22f42788c290962 0x104c0ff827900b2 0x5743614c29851e) (w 0x22f452a823d047e 0x9444bd4c47851e 0xd8c1b283de9893 0x6344d088650d6a))) (q (q (w 0x14221b1c46910a6 0x186c5cb43659732 0x2196321824a87bf 0x6ac0f44b999536) (w 0x11fe23f8a9e9897 0x11a41b481d709fd 0x283431388b2989b 0x1b9435186f28c4f)) (q (w 0x207c17e8b34989f 0x12dc2624c51904e 0x20542938b2e898b 0x2cbe40b881d1032) (w 0x24c2629c1d715a1 0x4c1114c55884a 0x8f458388c308b6 0x88e536813b03fe)))) (q (q (q (w 0x214c32c8a491675 0x29b42308b6088b7 0x1ca45d64a4983fe 0x30dc1b48c109677) (w 0x214c35a89a110ba 0x1caa608c54f175b 0x206640e88191632 0x2bec5becb7d0cb1)) (q (w 0x316640e8c578df6 0x13c259acb351001 0x3b45944c5b877e 0xe4c0a38009004a) (w 0xef40608c2b047e 0x2fc43d24b299356 0x2ca462ec8df17e3 0x1c7c204848f0cb2))) (q (q (w 0x248c5fa801f0f6e 0x242a62fc1b109ce 0x318610580110282 0x842631c01f17e1) (w 0x189a632c20d0812 0x139c62f81b11246 0x1b741b4872e98bf 0x31a64ae87f698cf)) (q (w 0x1ec40eb84090851 0x1edc37287af0e3e 0x31ae2758bf5003e 0x248411f4c6d98be) (w 0x2fd2490c0c11652 0x107c32f863318c6 0x317c63689991242 0x279463349218362)))))) (q (q (q (q (q (w 0x2bfc3da4b2990ba 0x7c3d087a90e7e 0x16ac27f84670c16 0xda40eb83810cbe) (w 0x1c7c3d987b10812 0x318e00f87b70dca 0x31b636e8c530e5d 0x31be37d8c531055)) (q (w 0x182c2338c6d13ca 0x31c64908c5f18c6 0x20c441583690319 0x318c6388b290df6) (w 0x31ba0c6cc5f1242 0x2cb2490c82b125e 0x310a62fcb9b0286 0x190c5b04c63803e))) (q (q (w 0x63412984e509ce 0x24846318b2898e3 0x8d46388c6b18c7 0x31c60c682530486) (w 0x2274312801f13c9 0x51c12082010e82 0x63412881b109ce 0x7c3a04c7398e2)) (q (w 0x24841208b290402 0x94c0d88c6b028e 0x31c4639818d04a2 0x106c62e86588403) (w 0x7c3db871f0812 0x31ce2738b2997ea 0x31d639389470e59 0x176441289470ff9)))) (q (q (q (w 0x22d432c869918ea 0x190c2ff49478cb6 0x2f0428445ff89ca 0x2ee44a3838f096a) (w 0xa8c48d8ba315ce 0x17fc638825109ca 0x80400a8c7309ce 0x1ed25e0c18d04a6)) (q (w 0x246c5e0805180a2 0x31cc02684e70bfe 0x80400a818d04a6 0x39447886fc8403) (w 0x80463548f18726 0x94c121820118c6 0x139c6354201831a 0x211c52f89469783))) (q (q (w 0xf441e9838f0d7e 0x246c0768bb915b2 0x139459485ff1746 0x17fe007800b0012) (w 0x211e621801f17e9 0x251e1c98bdf06e9 0x2f45e085ff108d 0x94c12182a30402)) (q (w 0x30b2100c18d04a2 0x944129885f023a 0x149c12e45ff8c82 0x1edc3d987b50e3e) (w 0x90c5fa8847803e 0x6360c682530402 0xc1c100c90d0a11 0x122445b83db058e))))) (q (q (q (q (w 0x2e5c0f18b9304d2 0x2d843ad80c104a6 0x139c27282bd185e 0x139c1ef426983fe) (w 0x2c94324874c87bf 0x297e05c80ad0c3e 0x2aba56cc0770df1 0x192660c8b390c92)) (q (w 0x2ca607e829713bd 0x187c31489f91139 0xd441e08aae93f3 0xc3c32c88df115a) (w 0x31941fb8371083e 0x206259cc3fd17a2 0x2d1413f85bf05ba 0xf0c1b883fb00ba))) (q (q (w 0x196445688df0756 0x3fc0c68b390836 0x79c3364ba3815a 0x22d45d18749183e) (w 0x2e6c59c841b0cb6 0xf7c2738bf512ae 0x2e405e80ad161e 0x6c40c6826901fe)) (q (w 0x2f065e683aa9747 0x1c943f28b770fb9 0x22b43248bc10dd6 0x1925e0c41b0cb2) (w 0x11043a840658182 0x99600f82648ea3 0x9aa133c01f04cd 0x7c131426b803e)))) (q (q (q (w 0x173600f85cc84c7 0x73214ec01f0539 0xef45e241cd802a 0x2f3600e8be8978b) (w 0x24aa0fdc09903f5 0x164c1b7492b8b22 0x2f4600e861a86df 0x2c25efc5931899)) (q (w 0x42454740b18872 0x6660848198951f 0x178244bc01f112d 0x95460245e18536) (w 0x27ce00f89f297d3 0x2b42427c595109d 0x42c0f64ad18b2e 0x283e00f8a0e83db))) (q (q (w 0x228a5c2c01f1709 0x1fbc1be48a391ee 0x11e00f804686fb 0x19aa0e6c0190399) (w 0x164451d466b803e 0x2a6600f8a989477 0x1d125afc59716bd 0x133c43c47458b1e)) (q (w 0x2dce14d8b7290f3 0x2e8c5fa891b1781 0x63413484e709ca 0x22725d1c0ad0362) (w 0x187c31286291632 0xa7c11a82789783 0x2e8e0c680ff1746 0x6e42a984491001))))))) (q (q (q (q (q (q (w 0x3f414b86e10a1e 0x79c0f5816f0aba 0xa9413c827b03a2 0x240433285e5161e) (w 0x112632e88430cb2 0x200660f857718b1 0x12a2602c35f06a1 0x154c0ee87cd06be)) (q (w 0x30b602b8b268aa7 0x7f461680250225 0x255c272884904fa 0x6c413480e7020a) (w 0x31360c68b0f1746 0x149c1ab8bed0ff1 0x315c23385090aea 0x200440c8553096a))) (q (q (w 0x210c32c88df0b7e 0x196c45a8c1f0cba 0xa84272891b0836 0x414036844904fe) (w 0x246c20d8ba309ce 0x63413483df189a 0xa5c59a44498362 0x7ac36186d90aba)) (q (w 0x2c3c152827703ce 0x154c137823c8aa7 0x112407184e5031e 0x246c20d86591202) (w 0xf7c2738b0f189a 0x2e8c0d8818d04d2 0x2dc44098b008893 0x14241ab8a53073a)))) (q (q (q (w 0x15640ee87cd08ce 0x237c42185bf0aae 0x2bec0d386590cba 0x7f402a84e51092) (w 0x41413c827b00da 0x63413483df09ce 0xa8c1218ba30362 0x2c022a9c449053e)) (q (w 0x1f345f7807716d2 0x246c2df89df03ba 0x196446f84e51342 0x154c073891b0836) (w 0xf7c27384490486 0x11260d8818d04d2 0x154e1a383430a11 0x204e1c683f7082a))) (q (q (w 0xe7c4868a530a11 0x46c02b88130b62 0x79c0b08b85178a 0x8fc0168c2b0272) (w 0x19402681fd161e 0x3041ef84e717ea 0x6c413483bd039a 0xb60c6844909ca)) (q (w 0x2e6c134c9d909e1 0x1b1c2a083db0582 0x109c2a788b70446 0x7fc13c828d14da) (w 0x29242838b608447 0x26ac07f827d0446 0x30ba111c1ff047a 0xa7c54d827901fe))))) (q (q (q (q (w 0x88e0ff82230dd2 0xf7e3348add11c1 0x255c5fd8b271735 0x112605e8a5e884f) (w 0x7dc25a8a4f0965 0x237c6368c6f0c92 0x266448d841d0cb2 0x109c48d86cd0a0f)) (q (w 0x1bca334c4311332 0x1f9a409c95d18a6 0x196c45a88131612 0x13c2409cc6f02b2) (w 0x2b405e80b90cd2 0x8fc11d827f04da 0x29fc609816114e6 0x182c2338afd07be))) (q (q (w 0x6340168223179e 0x12dc49543df8362 0x4fc3b482971676 0x2364379460b8db2) (w 0x1dc0da86fb0dea 0x2e6c593830f06a2 0x2fd44cc89571672 0x6c40c6802d0446)) (q (w 0x2b457d865911be 0x204a0dac0b9017a 0x119423381670cda 0x246c324835305aa) (w 0x266421980ad036a 0x182c09d865911be 0x2bf457d865b116a 0x63411183df09d6)))) (q (q (q (w 0x4842f3802d0362 0x2bec32d88b50c16 0xb411184eb15fa 0x19a61ef81b1031a) (w 0x624213891b14bd 0x88c152827b03d2 0x204e05c80bd14ca 0x141c32484691431)) (q (w 0x9f461984271236 0x2f040c4845b1032 0x2f405c881304fe 0x6c41118431015a) (w 0x210c016899914ca 0x196446f85bf0cba 0xf7c334818d15f6 0x9fc25a88008a0f))) (q (q (w 0x15c152891b077e 0x1f40ae84270312 0x8fc0fe8c33004a 0x210c283823d020a) (w 0x2bec32d865d116a 0xb433483df0446 0x109e0c68a650362 0xbf2283c0bd12dd)) (q (w 0x30542ba8577098a 0x20a46288816898b 0x1be41b48c168c93 0x204e1b48c369003) (w 0xee427f84691029 0x13fe32488011026 0xa9413c81d103d6 0x22d442184c504fe)))))) (q (q (q (q (q (w 0x196c32e89010b56 0x246c0ac86590cbe 0x109c0da84c59242 0x6c411183df0cd2) (w 0x29a20dac18d005a 0x2dc41ce83b1059a 0x1f2400cc2d059b 0x414400800b0022)) (q (w 0x88c21384c5036a 0xf7c0d8818d005a 0x210c27f41b58cd2 0x197c32e89010b56) (w 0x74420d89210cb2 0x7ac13788a3054a 0x3fc111823d047e 0xb40c680e71236))) (q (q (w 0x2caa1efc1b50362 0xf7c62f800f170a 0xb40da80df01c6 0x2a5c1f443df831a) (w 0xdf40ae86511896 0x2ee45fa82a50cb2 0x8fc13782731146 0x10c448d80d1047a)) (q (w 0x3fc07383df09d6 0x6340168223036a 0x75c60b41b58362 0x156463786f91052) (w 0x2664278846508ce 0x27e432e80271086 0x116c219891b02b2 0xb2424a43df8362)))) (q (q (q (w 0x13c45b88465073a 0xf7c4ab811d004e 0x8d4082884900aa 0x9e413d81fd0466) (w 0x94c14f82510486 0x63401682230866 0x20821efc1b50362 0x1d64401882515fe)) (q (w 0x1bcc40f88230e5a 0x19444e082ad0bd2 0x246c0ac865906fa 0xf7c22d80d101ce) (w 0x6c40c6802d0446 0x1bba0acc1b504a6 0x10d43a787c115fe 0x4fc2ae8b3b1872))) (q (q (w 0x9e453286c301fa 0x1f34210884087bf 0x16fc42781dd05fa 0xdf446f89c11332) (w 0x246c22d841b0cb2 0x24841ef80d101ce 0x944121815909d6 0x88c0da8253053e)) (q (w 0x5660d8818d005a 0x13c20dac01318bd 0x8fc4c2860b0276 0x43c02a865b116a) (w 0x8fc11e81fd004a 0x21f41de81cd0182 0x106c5bc8bb883bb 0x94087805703ba))))) (q (q (q (q (w 0x8fc1de81cd10fa 0x776060823d03fa 0x4040738adf1789 0xfdc2d842238182) (w 0x29941df84e3068e 0x43c02a805703ba 0x21f41de81cd004a 0x8fc11e81fd0446)) (q (w 0x2b7445140558182 0x156060823f00aa 0x9ec424856109e1 0x15e43e80c1077a) (w 0x6c402a804d17e9 0xb60ac802d031a 0x9e40a180df0bfd 0x94c14688691732))) (q (q (w 0x7fc4bf823d0dd2 0x6340ac80c1005a 0x2f9c255842a805b 0xa3c52882790346) (w 0x2f9c13b4055805a 0xa3c21581ab031e 0x43c24d8c46821f 0x6c402a80ff01c6)) (q (w 0x2f8a02ac02d14aa 0x62402e8bdb07f6 0xf6c16082c7165a 0x15942b589510a8a) (w 0x1b840fe815d02ce 0x22f4528827915fa 0x43e00e8a55051e 0xb0c19f8c5f18b5)))) (q (q (q (w 0x68c2c38555081e 0x38c06f8c470356 0x7408780ff01ce 0xa3c0d88a5500aa) (w 0x69c3704055805a 0x1bac5b586ec821f 0x17ac39741598dee 0x63641387f70fce)) (q (w 0x1bb436e840102b1 0x29820acc18d171e 0x21744388c6706d2 0x135c0ac818d9342) (w 0x2d1413d86c301a2 0x10ac25a810f04ee 0x22f402a825104a6 0x2d202ac02d051e))) (q (q (w 0x1d242ae8b3b01ee 0x2ffc39640f79806 0x2ff43fa41598e62 0x56420087f30ff2) (w 0x152400f89da82b3 0x7c62e41dd816a 0xf7e20d89a10cb2 0x291a210c58707fa)) (q (w 0x108426a83df07fa 0x139c0f380f70816 0xb415285d31802 0x2f6437243df80aa) (w 0x15242c244218f62 0xcc0f4442787fa 0xa941ef854709ca 0xce02a802d0362)))))))) (q (q (q (q (q (w 0x75c1efc46915a1 0x1ec43d687b50dca 0x1ed45ef86e4886b 0x7c2d587b10f5a) (w 0x125620d89a10cbe 0x10d4262c01f1655 0x295c00f80b489c7 0x15562718b7f09ff)) (q (w 0x22b43288901008d 0x1e9c622848f0cb2 0x1eb43d9873f0e06 0x7c3d787a50f42) (w 0xd9425a8158808f 0x2174622894906ae 0x87c02389a113c6 0x3174435415989ce))) (q (q (w 0x123e27383658dca 0xf043f28c550fc5 0x30c409c8af3015a 0xdc427388b30e32) (w 0x22ac47e894907ea 0x1b4c4f1885d07fa 0x564247801f1342 0xa4c2aa82a10362)) (q (w 0x123e01680550066 0x342b0c4250c29 0x22a449880170026 0x278c1fe88fd1292) (w 0x7c27389a10da6 0x3dc05a855d0db2 0xa4c02a8555091e 0x138a019c02d0066)))) (q (q (q (w 0x2c7a247c4e509d6 0x65425c847508ee 0x75c5c78ad10aa2 0x1ea43da86e5016a) (w 0x1ec43d087b30e7e 0x109a25cc01f0f5e 0x12e40c689a10816 0x109e12780b4831b)) (q (w 0x93c07b840b03b9 0x90c128829f031a 0x154016848f0066 0x5045da8a768067) (w 0x10d42f58a790f4e 0x1e943d187b30e3e 0x15459580d1003e 0x2caa0a0c03301fe))) (q (q (w 0x94412180550972 0x151c27f418d8282 0xb40a08251031a 0x384578414180aa) (w 0xcc07f81e702b2 0x56602a814109ca 0x504600805501ed 0x3207bc159005a)) (q (w 0x26840a383fd1152 0x2d4105801f0472 0x3fc07b80e109ce 0x300402a81b10066) (w 0xce0ac802d0282 0x93c07e893f10b1 0x109c00f89a107fa 0xcc1218251053e))))) (q (q (q (q (w 0xce02a802d0282 0x741298b7f09e1 0x49400b81b481ef 0xd4424e81b8802f) (w 0x19642f288df00ee 0x108443b83690cca 0x13143d787b10dca 0x7444598127003a)) (q (w 0x189c00b8293054a 0x23dc0d8805501ee 0x5e016803304a6 0x196446f890517e1) (w 0x5c2758999083e 0xb4019801d00aa 0x252c2588b64802f 0x3fc07380df0482))) (q (q (w 0xa3c0ff841304f2 0x313c43b881e8067 0x6c427840558d46 0x1dc47d835081ef) (w 0x1e9437286bf0782 0x22b446f885d003e 0x2b407f841f0cb2 0x3dc09d823f1332)) (q (w 0x49600b802d0066 0x1b0c13f8a710549 0xff432c88a900aa 0x10d400f849510a6) (w 0xcc0d88a0d03d6 0x506092802d002e 0xd4c01c82d50619 0x24072815508ce)))) (q (q (q (w 0x1afc62f8c5300ee 0x1eac3d186e50f62 0x196446f836d1356 0x26640d78999083e) (w 0x5c01981250282 0x155a01cc3dd005a 0x1ed43d88b8f129a 0x210c42e801f0dca)) (q (w 0xa7c4cc841f0cba 0x5c01980390486 0x2ec40404039805a 0xcd437586e70de2) (w 0x21cc32689a110ba 0x10142df8b8106be 0x84435a86350802 0x217442988731342))) (q (q (w 0x139c1b2801f0a16 0xe401680170066 0xb400b8033091e 0x20625386428073) (w 0x309c5828c251312 0xe412983cb0a7e 0x63a00bc02d002e 0x2d7424c40398346)) (w 0x1614152834700ae 0x56c2e9842b0866 0x15e14788bd0182 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,14794586003383372562438),(6,125355869667463),(9,125355869667467),(11,117660026142767),(13,11544100880),(14,16980582641),(15,516155),(18,101167351849095),(20,8412544060559849742471),(22,138550747070511),(24,463918594603008017),(25,1139544310750339255),(28,1053939631262097546),(29,163354646046384696539016463816118745096239),(31,1121530463808970936),(34,138554572652590),(35,599233709661055685143283884086),(37,71335035919334231107559563),(38,14429921343),(40,1116994968343789626),(41,544997684231471121),(42,7140002462433268184506352317906991),(43,5132063721132225743675973051015342),(49,25942769225118331704216396750799578304220217090054),(50,118209782366271),(53,4787228084062333391904306187575434),(63,7158165463547801387146),(64,15906685155),(65,576522881690370096),(66,47193273152852639137864074471179190289),(69,9150675058121249792105),(70,10035389090458142646279),(71,1116995524140335277),(72,4464621029224010162193),(77,120410684416142),(81,7933045805483725865107),(85,1094495120404332698),(88,297137347494716228791800496162),(90,102266125484090),(98,117659959222411),(110,163425615864559321056148537350),(122,126455716896870),(123,131957100691503),(125,981864992377716829),(126,136350985945208),(135,130307430113448),(136,873792345753075846),(137,873796743799586950),(138,124804368777350),(140,14905419600110310195234),(141,873791246241448070),(142,873793445264703622),(152,1116996073896149165),(153,10847144912192706764806),(159,131952939434096),(162,1035929631336022183),(164,7932883658303880609855),(165,1035927981531652230),(168,16173899822),(169,7302553858654636807934968194588744),(173,1117027414004392086),(182,1139547611231748280),(188,163425616307353245215308726278),(191,194068768497678),(197,837765199746654346),(199,1053937981860438154),(200,1053944578930204810),(201,11437499272096421175334),(204,247606446115881703097323814922),(207,101167352037531),(208,129359047465727611898249228),(210,579413066993516285054074077322),(215,8590590011),(230,13087727702),(241,1121528810917257389),(246,2028404386284037923462673126735878),(249,136355885326525),(251,563009331277561885),(253,103366643605651),(256,623994626214584615929455706284),(258,102266796662930),(259,133053390700723),(260,133053122240658),(261,133053390676114),(262,16912449617),(266,8633923006042299809964),(270,132503769112745),(273,73147945028910507017592978),(275,4722780861869488390166),(293,9298276039463032807607),(295,9335169527061702738093),(302,4612231017758202462237),(303,2535600816706752625042968336105510),(304,1000293334364073782189368819741),(305,1414163272303001642),(306,1414163272303001626),(307,1414163272302936090),(308,601711403128216239005160915083),(309,1414162721943142426),(321,14020088512500382261301),(330,75264635363083714307678358),(331,9298276038909652959349),(332,5111761502068765495178037701197962),(334,213859239903278),(339,34760011924705551545983001),(348,465521978879489530049099808910),(349,15235121320),(350,1974499),(351,14794739153262386675778),(358,73148646149317537614151818),(365,102816686661805),(367,1504250109666402311),(370,2069018727022511956627962493747206),(371,69823878766432928203858114),(374,126458200129735),(375,119311374540934),(376,126457260597382),(377,138554908754131),(382,9298249016208954138736),(383,1094495120404390089),(387,136903225057464),(394,1117012562744901725),(395,96217066496016),(399,9335174031210683580598),(402,100953939833753197487767566),(404,119860459298954),(405,128656552321162),(406,128657491845258),(408,1630361895557636173),(409,2744631),(411,20106926480521241346459497879342301232),(412,9150404784419448447030),(413,136901815558313),(414,14027415752),(416,626472924476817990714052501698),(418,139100771729578),(421,13208337187768711651403),(422,11142112669538808283153),(428,544997684566949905),(433,2596455474971368998528150913171518),(435,7626800101776549144912080545464376),(438,1966289),(439,13577348635934797389872),(441,2028466291749516060052333485178886),(442,1099011914909573335),(443,1094495120471548039),(446,7160314586831169612534376628437055),(448,1585329197415915537),(451,916177787583101432530488442964),(452,12470512451469747757074),(453,56826413437437136883367999),(456,1058466323049701515),(460,1089990970954121427),(461,981902380739747986),(462,1089988771796639890),(463,1089990970819895442),(469,414378999977336854),(470,15680295474736128458800),(476,13577366650333239574576),(479,1090000867967975594),(485,9335174031210414801079),(492,136354006221005),(494,16644776150),(495,544997684231405585),(520,16913244378),(521,1094478076094898346),(528,1080966172398534704),(532,38690238422652148917862417),(533,1139547061408858300),(535,563013729324072989),(536,16242229475),(537,16242262243),(538,9150666050926826438703),(541,4612194984015327363089),(548,73148055691342956632997980),(550,139104597409979),(557,138554572275774),(558,76473708770187572711932054),(561,70728580324255661438484497),(567,623997043402050974995499638963),(568,2454431560583041301546289728946210),(569,299616552599050415966396022834),(573,13282196222757367775272),(574,891425031574052344718489354278),(575,1121528813870317751),(578,963152110539021030930667094022),(579,11677450286),(582,138554908754137),(583,1117021912687444015),(584,1080992019110232232),(585,74962293209714411527602344),(586,74962256289192566883844143),(588,8412710711340798935190),(589,9335169523209788121261),(596,1504258906229702670),(611,8154424767462272884882),(613,576493741612089370),(614,616559126632667573607482900615),(617,1080963977804906559),(621,76473708765688922161774764),(622,1135039063399415980),(623,1080994218401956012),(624,1135037413930541228),(635,846779546028163211),(640,126455381295206),(643,873798944500670602),(652,34154847912501202261254158),(665,78624343506991),(668,13724918087124272185396),(669,8486321992267675230262),(670,13724936103172250435636),(675,1139547061408850093),(676,136355885498580),(677,1135041812513874055),(678,138555110105300),(680,4464634545521121755153),(681,1085495068377850032),(685,9298276039463033053394),(688,69518621698681124309262435),(709,28992077886),(716,14351864145614343323654),(717,14942313105852063088706),(718,14499438098204019736582),(719,205517995937372217347250667526),(720,14315123789751604543522),(721,14942159955973048975366),(722,15089733908562725388294),(723,15089887040847405711394),(724,3449143),(725,3481969),(726,235853834846288),(727,3547451),(729,100059182391311),(730,3514641),(731,3547409),(732,3449113),(733,3514649),(734,3547417),(736,3514653),(737,3547421),(738,6936818046012461760659),(739,14647165183078376472610),(740,100067235586064),(741,127243722429311588778786836),(742,219906553856046),(743,227054990180374),(744,3186983),(745,76473708765688922161774769),(746,1058448728716075162),(747,247615514129579596624601300998),(748,114852675792881974466011165),(749,20334739536),(752,4722830383871055749134),(754,3547439),(755,8523422683936205406358),(756,1558304301117038618),(758,3122240453370060352856836095339397995703648263),(759,128452353245149422426865676),(761,2548015),(764,3547447),(765,4612231017210392854588),(766,3383611),(771,1693419988129865753),(772,15385107025613780828180),(773,940910601334199794188202377384),(774,9298280542513307263160),(775,24181246789665060838260750),(776,9335151511563211866284),(777,2028448957264014187361744988487686),(778,1035908187906162790),(779,121504625459262),(780,15052993570294320398402),(781,9298280542513910964393),(783,1089951383434608754),(784,1080944184179867760),(785,3187019),(786,80273610948636),(787,73148498426729669506482344),(788,1116972981198831736),(789,1053922586415644778),(790,128105722544297),(793,3481935),(794,3514703),(796,1135044011537268920),(798,107214263410860),(800,125903880405126),(801,15705358563),(802,1058448728715903115),(804,7505115550093248009750285254524978),(806,3514711),(808,3383643),(809,3416411),(810,3514715),(811,1859759),(816,38487134969870),(817,136355885244595),(819,23623311440),(821,11437499272096421175318),(822,12349472829),(823,316950433269082905973854011442),(824,3449191),(825,3481959),(826,9298276039463033012434),(831,120410617757883),(832,9187577554025263235241),(833,2973999),(834,1135033558256771143),(835,3481963),(836,2974031),(840,1121521114201645228),(841,12322906983029065572432),(843,190770636734478),(844,3383659),(845,130307631440010),(847,9298280542513307254996),(848,3416435),(849,4722848401019082522671),(851,4722645732437975711782),(854,463918595744194582),(857,1094495120404078731),(859,2535600817008984079946625629782072),(860,74961887286771397437227202),(861,837771247530205330),(863,1053962172054847535),(864,9003105606939157643476),(865,125356339462312),(867,9187577558973266985127),(868,4722848418613416312894),(870,70374918848574),(871,12765561280206010277917),(872,25569525822),(873,28186771518),(874,28455206974),(875,7584055358),(876,128654404550762),(879,8486331036855090684078),(880,125355869692072),(894,8966144560948835467414),(900,12483674158),(908,1035943925054292115),(913,8929070911221920907410),(924,75264598406562216347639958),(926,819735405792378934),(928,837749804301860922),(929,1053958323832209555),(930,4612194984014522073136),(931,977397680795213975),(932,117659288272982),(934,981864992377716826),(936,1094502817254269082),(937,9335151511563211866289),(939,133605831188693),(941,133605831123122),(943,233104854622267),(944,9335151511563212128460),(946,4612194984016132833342),(948,138550009200764),(950,65289927305004256930644102),(989,136904701575337),(991,963870387493060671),(993,119861331779735),(994,102266795712559),(1001,7158165463547801428106),(1007,111829918476942290041921591),(1023,16711983320),(1049,1094495120471548102),(1050,13429788191944845393964),(1051,183626025746502),(1052,196819561537603),(1053,109412398870107956040917039),(1054,12348530737),(1055,3383655),(1057,3449209),(1058,576511335207616582),(1059,9298276038910591623224),(1060,1053937981860438159),(1061,576527280542285880),(1062,544997684231667768),(1063,66528238764088),(1064,1693419988130340967),(1065,27717009470),(1066,1612380482799722594),(1067,102266258841655),(1069,14630780990),(1070,8590590014),(1071,138555110088899),(1072,131956831207505),(1073,38689869460746876463071270),(1074,76171477315285565692141751),(1075,8486475169637500256450),(1078,91277699689437103546294314),(1079,3023151),(1080,131956025983069),(1081,28723642430),(1082,20871905342),(1083,23623245841),(1084,626468692609219500911581560987),(1085,8965991420966902775942),(1086,118209782169742),(1087,13577348635934796931113),(1088,626470506071717872655165358230),(1089,38690090848700109802635312),(1090,1040450275608158358),(1091,139104596893867),(1092,1139547611231568050),(1093,833266548055834670),(1094,9297816617319285096494),(1095,1099011913835569335),(1096,3514721),(1097,4612194984013313998865),(1098,2892123),(1099,27808651491857247890653210),(1100,3416379),(1101,12802616916633994494044),(1102,1134987379708313724),(1103,2028448957264014187371642338213922),(1104,3481903),(1105,76171514204273412018733223),(1106,14765744323),(1107,2810167),(1108,16980418780),(1109,3449175),(1110,3383639),(1111,9335079443522806939842),(1112,2892119),(1113,1089973376754573478),(1114,3416445),(1116,138550344384558),(1117,14315123807345938333762),(1118,16980418748),(1119,95669055717422),(1120,1139547611231617208),(1121,102816686686381),(1122,133606032556210),(1123,16309330098),(1124,139100771729562),(1125,7932924192900087103622),(1126,102814740168794),(1127,96217603424395),(1128,102816082477195),(1129,14430003350),(1130,2580791),(1131,18136064257745605194104854),(1133,1139547611231699122),(1134,1666447868389384290),(1135,3383631),(1137,194069171585038),(1138,2842967),(1139,1139547611231748312),(1140,136351656714294),(1141,1094498966614499475),(1142,783706608773414958),(1143,136354877939814),(1144,1094495120403906699),(1145,4722884453457749270590),(1146,16644964481),(1147,16711983288),(1148,136351858475181),(1150,3449203),(1151,1914089222441812010),(1152,3383667),(1153,114855848921102375919116374),(1154,27717009467),(1155,4464634533977390506009),(1156,576527279736733752),(1157,7158142940600452857990),(1158,1135037413930401964),(1159,153521491862228812826698629134),(1160,381132867843024945416319464148066944294922),(1161,2028404384168011861222355525255174),(1162,9150666050926021115950),(1163,487304456093550977346198510397108112375842),(1164,284744949599716521441556217878),(1165,16913219677),(1166,264937908971150434294726705166),(1167,138553297887436),(1169,1135039609732268201),(1170,9150639005139001606187),(1171,120960977617083),(1172,10335928343),(1174,4722929496601989201980),(1175,9298276032309361516649),(1177,139102985822269),(1178,13577380161131920097297),(1179,18136064262251954405949466),(1180,76472970792326687528386754),(1181,136355885498585),(1182,569517102982069618609310728327),(1184,9334899248403843629112),(1185,990912328639144083),(1186,11585073225236054728730),(1187,76171477315285565423968471),(1188,3416427),(1191,1117010361103884343),(1192,1103514963975757970),(1193,14362820694),(1194,139102986403949),(1195,14698438810),(1196,139104597278907),(1197,13577871088677286715472),(1198,14020088508102268911676),(1199,188023401275474),(1200,101167351906355),(1201,118211594215559),(1202,63145347830456800377835441619514777626),(1203,118211594494102),(1204,120410617782426),(1205,12323397936965059993680),(1206,120410952851598),(1208,2744635),(1209,792729753094307879),(1210,12214476854),(1211,75264635363109006095352008),(1212,1058466323049431179),(1213,69521647167393189965660310),(1214,134156726722611),(1215,1094477526070509718),(1216,136905573728361),(1217,1094477526070542490),(1218,102815948423322),(1219,576529477149376541),(1220,1139547611231781084),(1221,68727261855773),(1222,1094495120471548054),(1223,95667377791114),(1224,1139539913039519898),(1225,626469297367214153663883133102),(1226,1094498968963555482),(1227,1135024761425543230),(1228,1966161),(1229,136905573990569),(1230,1094498968359362743),(1231,563016481592819768),(1232,8590688318),(1233,133597307232307),(1234,10330721639373927006225),(1235,247615514018863101733507317766),(1236,1053963273782313164),(1238,120409141239986),(1239,139104060407995),(1240,184176788340816),(1241,576511335207616526),(1242,62128581591054),(1243,282281160255261575416230772770),(1244,100617260703910),(1245,576508586428514326),(1246,136905573990583),(1247,1558314196654440474),(1249,409872650295549978),(1250,9335174031210079281335),(1251,133605831155925),(1252,193522637348956),(1253,4722645736836559159318),(1254,563012083009781852),(1255,70374113493062),(1256,806240001146904710),(1257,963832448838975550),(1258,202868284858427),(1259,202317723697256),(1262,7895769475629288243217),(1263,544999332760772664),(1264,576517382991233046),(1265,27918336062),(1266,70377133293597),(1267,25569525852),(1268,1504258905759424519),(1269,7017998479299053705291418459914246),(1270,4722875446808317394992),(1271,127005270818862),(1272,70125077064037075755778182),(1273,576493191252230170),(1274,1504261105521393734),(1275,1558295504352665629),(1277,118761685926023),(1278,233651187531790),(1279,1630361895557619754),(1280,1139547611231781052),(1281,921139219441970303187357696050),(1282,824254399454986286),(1283,136904768684201),(1284,1139547611231649980),(1285,1121523865061089449),(1286,8486331036855090659496),(1287,576493741612023834),(1288,136901479940246),(1289,1540278906819895321),(1290,66528037625912),(1291,13318846477486608433158),(1293,120960977551547),(1294,120960977428555),(1295,2535581007851665260734022372622370),(1296,1657393389933256808),(1297,576511335945879626),(1298,1612345848116297815),(1299,118211594076231),(1300,9335169527061367455961),(1301,130299711586321),(1302,100957333674372041076719688),(1303,114852675792886373922201692),(1304,104580053358429769665429575),(1305,124829560836986353281097802),(1306,599232500292505206097327055048),(1307,960675626661731354803788120098),(1308,1139544311555875029),(1309,1711436585662898236),(1310,1094498966211616915),(1311,9335174031210683621558),(1312,76473265980763713637466300),(1313,8590860350),(1314,100957481266341228285886534),(1315,73148646153823890047664332),(1317,576529479565541436),(1318,114852565094406983399596124),(1320,139100771664026),(1322,139100771778736),(1324,8929066404872709161106),(1325,8929215044004330766538),(1326,963832448436019247),(1329,70729097265498520244568235),(1331,1094478076094660755),(1333,1072111691360620170398830813226),(1335,136904768422005),(1337,136901815623856),(1338,563009332418404381),(1340,1089998115900416135),(1341,9187505488733838868674),(1342,76473561128674390548431036),(1344,1139539913106481325),(1345,116010960470195),(1346,1089974476467519658),(1347,76473598085222830704124086),(1348,1089998668676251814),(1349,9335142501614171562171),(1350,102816686669997),(1351,247605539200129040543652315146),(1352,4722888963654916128830),(1353,1121523315305275561),(1354,819750795531894807),(1356,11585037196439035723823),(1358,626472924476854024459007885506),(1359,136904768684215),(1360,1026942225639629000),(1361,13651108587333000773682),(1362,76473745663680668939780273),(1363,1094478076094898330),(1364,1504246260973297681),(1365,42041886280970014250817021570335572137),(1366,9187564044322335940742),(1367,117653515919375),(1368,139104597401773),(1369,1585337445162647569),(1370,1139547607473193129),(1371,8929061902373466005673),(1372,508963388580683798),(1373,6125886919503658430177322694205454),(1374,121510666272969),(1375,1121529913046393045),(1376,119311374639304),(1377,1094477525197996179),(1378,851283146125410358),(1379,7584186472),(1380,1089990971155439762),(1381,3039575),(1382,10330289283364003389447),(1383,8590442513),(1385,1540294300586926102),(1386,101167352037427),(1387,103366643761299),(1388,136347495292943),(1389,136354006147272),(1392,873796744135131270),(1393,8966135548799832473746),(1394,1035946125889290383),(1395,1035946125889290374),(1396,1094498968963571890),(1397,73450582456316567458594962),(1398,8929066404873044705419),(1399,981902926401323098),(1401,599232499111764944048062873734),(1402,837769597793140799),(1403,616563056305785725889457619113),(1404,1139544860774793404),(1406,102816686645402),(1407,20771641890461717245930946389485002769),(1409,1080966169043017775),(1410,1121530462466654392),(1411,15369437304),(1413,139104597352636),(1414,29922832695026112912244742),(1415,132503702012077),(1416,128107534688406),(1417,136905573990589),(1418,134706416558269),(1419,118209245298823),(1420,563016481592803357),(1421,76473708734147778764562586),(1422,7158142940600452931722),(1424,15369650290),(1425,981884786002575423),(1426,100615448510550),(1427,599229175598864247485581377675),(1428,623996742129646608734472364088),(1429,16107175998),(1430,873799495061913738),(1431,63143441566239147381290725659529494588),(1432,16616688715103144019930474951534026758),(1433,85837127803408787347546131),(1435,842274297401966763),(1437,11544100892),(1438,2883697),(1439,193522637447197),(1440,13577366650333306880080),(1441,183626025746446),(1442,120409141239978),(1443,3357667750071486357530),(1444,131949986021438),(1445,125356205269127),(1446,8412589094357435801746),(1447,1504261105521393678),(1448,120409074057386),(1449,23623245916),(1450,981886985562701887),(1451,1026921882392559784),(1452,10334953487),(1453,103366643761291),(1454,133055739748507),(1455,62129387044912),(1456,1135043461848514738),(1457,3948013093976497405969),(1459,576511334804496398),(1462,5276250740824702705681),(1463,9335142475223409205418),(1464,1053962723422060682),(1465,31133049948863736691679246),(1466,9335151508261589835914),(1467,3948013093976497332238),(1469,13355929156955920621615),(1470,1589827299149471761),(1473,16617053857904990317674203731435069449),(1475,1121499123834814637),(1476,6863008546769201127487),(1477,16913465473),(1478,1121528813870317752),(1479,508966135749009425),(1480,1099011912761753775),(1481,136901480038566),(1482,66528037666919),(1483,75264524637584925044097192),(1485,7158165463545855164550),(1486,126457260597387),(1487,102260823253050),(1488,846779546028163215),(1490,133055068455091),(1491,9335147005211651268781),(1492,986406528444915883),(1493,13208337187767973240879),(1494,76171477310785264599171134),(1495,134704335896755),(1497,37783396492987539472703513),(1499,1135035757280059467),(1500,193530959708288),(1501,76171477310785256679784504),(1502,8597218685024632193218),(1503,139100570378413),(1505,4243192539750297124886),(1506,968376736503939206),(1507,1121514518809747640),(1508,6899870495975064780863),(1509,76473745663674071601479848),(1510,139104463233197),(1512,1121529364296949929),(1513,1139514067401556016),(1514,1099011914909302966),(1515,131953609809974),(1516,62129655119889),(1518,1504258906229432337),(1519,13577348635934461386769),(1520,52177330863612526015074710044312846383),(1522,125356205236392),(1523,626472622208496602912367452332),(1524,9335174024610325127337),(1525,1053910490579599466),(1529,139103456174248),(1530,16912482366),(1531,16913399937),(1532,8855491099955487432747),(1536,139104395657389),(1537,119858311528538),(1538,183623408033806),(1539,1080990361923018823),(1540,1139536062601068712),(1541,1139514072368513192),(1542,139100771680424),(1543,138555109081181),(1544,76171255940843676426510398),(1548,119852807610383),(1549,91282754799894084226244646),(1550,76171477310747877042536504),(1552,11879686225),(1553,828760749270958200),(1554,76473745663672971284644009),(1556,76473524289235485099221166),(1557,8486470663287348846742),(1562,9298212957725321977899),(1565,76473745663672971553079447),(1566,1117010919316668566),(1567,76473745663680668939780263),(1568,4722911480553876734008),(1569,9150666050926826438712),(1571,9334894775594703487126),(1572,69521647176405337156976790),(1573,1080994214576505000),(1584,599221618779392920934866600070),(1588,940906973449409311594649436220),(1594,109416420733194532735541276)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576655 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x37c465814309e1 0x25fc209827900b2 0x304147805703fe 0xa7c4b0805480af) (w 0x214c32c858504fe 0x125421a83fd003e 0x5c02b80c102b6 0x242a02ac1b1005a)) (q (w 0x82c092c011013a 0x5040328b2a8283 0xef40e6805514f2 0x6c4016801700ae) (w 0xf841658be080ab 0x4ec4428af91836 0x8f411f8517024e 0x50622e838f0726))) (q (q (w 0xb1c63a840f12a9 0x221460d83e113ee 0x2be43318241024e 0x194434c8141053e) (w 0x199432c85e50b5e 0x266435f841f003e 0x11741b88393071e 0x6c402b80c101ee)) (q (w 0x156016801700aa 0x126c02bcc49188d 0x304247828f117a 0x5c02a84eb0362) (w 0x2f7c3fb4055805a 0x5063f986ed0ff6 0x15e14788bd00ad 0x139c02b811f1101)))) (q (q (q (w 0x30aa02bc28f117a 0x25ea0a3c23d174a 0x51c128829f1616 0x55602b8bcd02b6) (w 0x1a8c26580db0e59 0x1fd460c891c82b3 0x9fc35f801f02b2 0x7ac28b812715f2)) (q (w 0x190c51c823d047e 0x111457c41598726 0x564128829f1102 0x55451c8c3d0726) (w 0x15402b84e50c86 0x6c401680170182 0x2bf202ac05509ce 0x8f462381fd0446))) (q (q (w 0x4920aac0c1047e 0x7340aa820b0016 0x304129823d077a 0x4941e58c3e824b) (w 0x154129801d047e 0x5c060802d0362 0x311c07f827a802f 0x29542e981ab0956)) (q (w 0x2952016c28f0856 0x43c0d38be704a2 0x10ac45e8a5104f2 0xb7440d4055851e) (w 0x55615a851a824b 0x5d45fc81d70de5 0x56e19483be82b3 0x6363d384030e3d))))) (q (q (q (q (w 0x6d6484899f125d 0x30720eec28d01f9 0xb743f942118486 0xdba111c3c315a6) (w 0x10dc4db4241896e 0x12dc41d887f0506 0xc360f080448507 0x8fc1368103039d)) (q (w 0x11409a88b30476 0x94400b830d054a 0x49c56a866e861b 0x97c29384b7084a) (w 0x1df43c2877b04bf 0x1e043bf84870f06 0xd9611b8274866b 0x112411c82730209))) (q (q (w 0x70e0e081850386 0xd920cfc19f04f5 0x67c09e8bc901fe 0x1d345b6862a833f) (w 0x67c03c831700f6 0x11c15181c30b8a 0x67e48d8bad043e 0x9d416181fd0225)) (q (w 0x1e4080807b0532 0x8420e1c17b0572 0x2eb2108c2431652 0xa9410881c3008e) (w 0x114186821f033e 0x1be2023c91b002e 0x20c441488230852 0x1edc25b87b0833f)))) (q (q (q (w 0x4fa108c4210f5e 0x2cb211cc2970aa2 0x2d144ab81c1030a 0x304400f821101ce) (w 0x114152804703a2 0x303c0cf41c1802e 0x67e15281d10382 0x2d1411c86ef0dc1)) (q (w 0x90c60888470386 0x5ec5a241c18546 0x7c60789a08423 0x70407e82110f6a) (w 0x1141868047033e 0x5c02284ef002e 0x1eb41ef86e4808f 0x11a0cfc01f0f62))) (q (q (w 0x11e00b804509da 0x22e48481b50115 0xa5c3b4842f1821 0x6d613f828d1676) (w 0x1cfc3728aff0e3d 0x1ecc3d887a90f42 0x6d4608801f0f6e 0x2eb425b81f6836b)) (q (w 0x20c441488230e66 0x13bc276827f036a 0x11c1868017008a 0x1c2414688be808f) (w 0x1684126825c836b 0x1e043bb87370a4e 0xa740e0c2890516 0x1c6c293898b090e)))))) (q (q (q (q (q (w 0x13a43c087850dfe 0x11c2748783043e 0x13a43844047802e 0x8e60fb871e8423) (w 0x2d82045c08b1775 0x9360ff80450cae 0x2b1a12ec86110b9 0x1ebc3d887b7096e)) (q (w 0x1ec43d68469003e 0x1c24276801f0f6a 0x116c0238017049a 0x5c126870909de) (w 0x1394432424d808e 0x93400b8211052f 0x11e12684e7008e 0x20fc126c8550475))) (q (q (w 0x13ec19b869503d6 0x11a42938425096e 0x1e143bd87810efa 0x5c3bf84870f06) (w 0xcd214cc1d10546 0x5c022430d8cda 0x205c0eb86f0862f 0x4f403c8bc4866b)) (q (w 0x1340fe823f00fe 0xef40e680c100ca 0x8fc09a860a80cb 0x70c305433785b6) (w 0xcdc12882a3053e 0x19442986c50182 0x4fa032c317008e 0x74407a86d90482)))) (q (q (q (w 0x1920e1c1df03c2 0xc5c27686430496 0xa6400b830c80cb 0x4fc4ea81c28483) (w 0x7840d880b51172 0x8f20e1c06503be 0x70c120424b8182 0x1be400f88928387)) (q (w 0x20c441487b51046 0x70e03281d10386 0x1ec43d7825f0f59 0x114a120c01f0f66) (w 0x49c11b80a1144e 0x92c105c8b30416 0x904369867108d2 0x49c48b424b84fe))) (q (q (w 0x7c4548823b0746 0x12f425f842503d6 0x19243d885fb0ae6 0x1d743e782fd103e) (w 0x19c4597824b104e 0x278c36986c50d42 0x7c613f824110a6 0x1b4c338820b0499)) (q (w 0x24bc3db8425003e 0x20bc4158825103a 0x11b4235889e8417 0x5c4459812708a2) (w 0x1284297852d0662 0x19cc34385730aee 0x1d7c25b84250d8a 0x206c3da8823120a))))) (q (q (q (q (w 0x1d8c3ea880d1052 0x9fc10581f1105a 0x70c0238065054a 0x7c600b87088387) (w 0x124547420b80ca 0x12841b78049829e 0x1a642d58451093e 0x1ad435e820f107e)) (q (w 0x1adc0ca836708e6 0x149c23484b7084a 0x1ea43d787ad016a 0x7c3db87b30f62) (w 0x19410581b10116 0x22e0e182510486 0xcc41d4852f113d 0x1ccc14385d90ae6))) (q (q (w 0x1f543b1846d08d6 0x65421284b7101a 0x1d7c34389050d8a 0x2d41a58764816b) (w 0x10943398687093e 0x3f400f875f096e 0x20a440d87b51046 0x944045882d1062)) (q (w 0x2e52045c0650386 0x7c3db87af096e 0xda42d640b580ca 0x25720a7c6cb0812) (w 0x14941ba827f1236 0x744152827f0ae6 0x70e02384b706de 0x19c441c881106c5)))) (q (q (q (w 0x82e28584690da6 0x82c0e189e50e59 0x2d442986950d8a 0x29aa05ac08b0c86) (w 0x70e0ba8283050a 0x7440e180f5090d 0x3d600f87550a16 0x14941ba83ff0fe5)) (q (w 0xa9413f895d0ae6 0x16ac34386c501ea 0x1d7c25b858b10a6 0x20743d68815003e) (w 0x1943218047016a 0x14941ba40b58116 0x7c4f2882a81eb 0x19405a872f0f62))) (q (q (w 0x2d41218c42816b 0x7c62041c380ca 0x2d605a82430386 0x2d43d6801f04b9) (w 0x259450740b580ca 0x251c3fb840301b6 0x1b1440f882b050e 0x7c4f1865310a6)) (q (w 0x11c05a87b10e5e 0x2d604580650c86 0x17642b980f50629 0x214c3628733050e) (w 0x12dc3da801f008e 0x2d441888291046 0x11e03286430116 0x1944132897d0d9d))))))) (q (q (q (q (q (q (w 0x13b40f8408b8bfa 0x1e12023c04700ca 0x13bc18b4065802e 0xe4c1f94047808e) (w 0x3d600b8782816b 0xa7429381c11315 0x121c38d87810dfe 0x3d4032821f002e)) (q (w 0x11c14b81f080cb 0xc6444b406580ca 0x11c273806481eb 0x70632a85e880cb) (w 0x11e02384e900c9 0x1282032c251156d 0x1a64228849f0092 0x220c29586b5107e))) (q (q (w 0xd140f584730ab2 0x2a3425a810f0486 0x174c212811f032a 0x96c3be84db0856) (w 0x1e043bb828f117a 0x1263c1877f08d2 0x1242a3888b0059 0x1dec0238017090e)) (q (w 0xb60238c29002e 0xa3c10e824f1815 0x2f402b80328093 0x16415a87190222) (w 0x104c32182790a46 0xb402484e503fe 0xae2016c047051e 0x10ac02a810f0202)))) (q (q (q (w 0xa3c45e8a5504a2 0xb4023828f0ba6 0x302a019c02d09da 0x104c0e4817b1372) (w 0xb4274803303fe 0x27ca016c047051e 0xb40f8403382ea 0x7c0cf87b48093)) (q (w 0x76c04885a080ab 0x1eb438186e503b2 0x1ed43d887a90e7e 0x2cac00f829d00aa) (w 0xb402481b1043e 0x156060823e805b 0x10045a988950bd1 0x13a4024405781b6))) (q (q (w 0xc4c4e7402d805a 0x11942d3861905aa 0x11dc23a852b0a52 0x2b1c427823308ce) (w 0x1e04121834506ba 0x1cdc3b7877f0efa 0x6540d387830eee 0x136c00b84b514aa)) (q (w 0xa3c219842b0ba6 0x126016804709d6 0x5c3c189df090d 0x230c29283fd0486) (w 0x1a6c0c78b75135e 0x7fc209827900b2 0xb4275828f0092 0xb427781f1008e))))) (q (q (q (q (w 0x1b82023c02d09ce 0x279c51d404982f6 0xa44009409187fe 0x604009419f84f6) (w 0x7f40884013833e 0x18920cfc27b04f2 0x18820e1c0e301be 0x147a0e4c0e301be)) (q (w 0x38c314420b871e 0xdfc551420f81be 0x90619f83288467 0x2bca0cfc4f7033d) (w 0x27451e424b8e32 0x9761da8866849b 0x9f212fc26f0549 0x2f1c1694283830a))) (q (q (w 0x82e2a1820a850b 0x3ae00880eb164d 0xf3214bc32307e5 0x250a14cc2b50562) (w 0xa5c4d4429d872a 0xac64b6811c852f 0x9f2000c0010bd9 0x35c2cc42b99752)) (q (w 0x31408242fd81a6 0x20cc14c82e6861b 0xc5605380ca85cf 0x32c06680a71705) (w 0xcc60f789128653 0xcde1d883bb0a41 0xadc15a801915c5 0x164c2c6882a86c7)))) (q (q (q (w 0x20942f487fc86cb 0xdbe63487f486cf 0x8e013802307a1 0x9e2c6858f1051) (w 0x21f41e8802305e1 0x2fc57040238182 0x12944d183e485e3 0x17f418c81751532)) (q (w 0x10721d1c6990ca2 0x5fe1af807702fe 0xea61068aa90df5 0x3d21e5c3970409) (w 0x3d612d881f17f2 0x17a2205c0990d75 0x25da210c4b71136 0x116428d44278ffe))) (q (q (w 0xf2c28e44298ac6 0xf32217c9bd0a36 0xd9441844358852 0x10de1ae87f686cb) (w 0x1cb2224c6d70fed 0x194c00f86c90d9e 0x27da229c01f13c6 0xf4222dc6050caa)) (q (w 0x8c06080ed173a 0x2b8c04c85228047 0xb1c55e40ed879e 0x11de36b872e88e7) (w 0x7c43986550d9e 0x14740118204891f 0x139c321851b072e 0x2d22011c47304b6)))))) (q (q (q (q (q (w 0x12e600f849591ea 0x8e01184c587fa 0x190c5c883cb0a35 0x181c38543cb89de) (w 0x1ad422987fb0f1e 0x1422229c01f10a6 0x3f2249c4930c5a 0x79c0f284cb8b2a)) (q (w 0xff452084530926 0xaf4076837108e6 0x7cc2bc84450a4a 0x3b612d84110046) (w 0x3b410e80c11101 0x8c0f9844509d2 0xff424a40238822 0x8e01184c481db))) (q (q (w 0x96c229c5951249 0x138e2ca87fa898b 0x306a247c8f5091d 0x1fcc096814110de) (w 0x219c1b8848f0f1e 0xff4272847309d6 0x8c2768709003e 0x139447a414184b6)) (q (w 0x8c0a08047091f 0xb4c1d883cc8047 0x190c1a3848108b2 0xaec5f98ab11402) (w 0x1ffc2b1899b085e 0x104412d80230a7e 0xed423983e08047 0xe8c32c41418046)))) (q (q (q (w 0x22e06d808a8747 0xe8e32c83a30e5a 0x165c39780db01e9 0xa5207ac3a30836) (w 0x13bc12986431876 0xe8e29f801d0796 0x1c221e5c6810c85 0xff400e80f50746)) (q (w 0xed457c827f04b6 0x8c0a084110a7e 0x3d400e844881eb 0x10440a0801f07fa) (w 0x10be4cc841881eb 0x22e00f808b08ed 0x740458659085d 0x3e2045c27f0a7e))) (q (q (w 0x291405382e105fa 0x1a3434786230b8e 0x275c5af819d106a 0x170c46f85ab08ce) (w 0x199432c865f02da 0xd745a9814d04ae 0x7455887f71806 0x1d2c38587270fe6)) (q (w 0x9fc04587bd0fde 0x13ac2078af9065e 0x14fc1da856f07fa 0x125c01181410822) (w 0x7341b1402381ea 0x8e1de825b0046 0x2e5a013c02706c9 0x1b8a045ca9f0912))))) (q (q (q (q (w 0x5fa07ac6f1025a 0x5ec36141418632 0x10403a859e839b 0x19441a883e50bd2) (w 0xd7c20e865911be 0x73413c42e18632 0x30c4bf41cd84f6 0xd7440f40c38286)) (q (w 0xbf61aa83530632 0x7fc348813b0475 0xd960c2811086c7 0x1e6212ec3b104b9) (w 0x142224c817025a 0x1463c384ef10ae 0x196427489c90f61 0xf94364865110ae))) (q (q (w 0x14412e86b906e2 0x1e9c3d7831907fa 0x8c3da85950f0e 0x1afc384405188e6) (w 0x14401184110746 0x1ec45818b5e80a3 0x1c2427287b108d2 0x1eb43da83fd09da)) (q (w 0xe8e028802309d6 0x171c06c80a701f1 0x4bc346868f0b32 0x2b1c228819d106a) (w 0x95c0b6846716be 0x170c41f8b33029a 0x199432c827f17e6 0x105c57c8703065e)))) (q (q (q (w 0x1c7c21383b514f6 0x1eac2b783fd08e6 0x1e843d487a70e7e 0x165c3d684230a7e) (w 0x28fc00e87b106ba 0x14424b83a3063e 0x14620880230f0e 0x2d4c32c83e11465)) (q (w 0x13a424a419d8632 0x1d4c04743a387fa 0x3b2047c28f0c22 0x79460440ed89ce) (w 0xd0c1a3849303ce 0x22f412e84f1081e 0x3b420bc411051e 0x3b623980510746))) (q (q (w 0x129c1a285150899 0x266447143a38962 0x1b8a22cc8f50836 0x2b6436d8999120e) (w 0xf4416a845900ee 0xf844338b1b01fe 0x149422cc4e5051e 0xe8c51c847315f2)) (q (w 0x3b427584ed090e 0x1044028828f07fa 0x11de225879481db 0x1341a281c514a9) (w 0x11cc1f088670a2e 0x13a432b808f1472 0x104402880ed09de 0x124e14d877c838b)))))))) (q (q (q (q (q (q (q (w 0x134c2a1819d0f2e 0x11cc20b84e7011e 0x10441fe81c51646 0x1e0a076c05101da) (w 0x1dac48a86ff0492 0x2be4239852508b2 0x13b427283a31472 0xa3c1fe80ed09d6)) (q (w 0x2a92076c0510822 0xaec5e5419d82c6 0x109c1d88434838b 0xd1c53d847315f2) (w 0x74147844d117a 0x1044076853f00a2 0xc6434b83e480a3 0x2a9c02c841281db))) (q (q (w 0xe8e2ca804680b3 0x109e01180510f6a 0x139c2748473082d 0x144213804711ea) (w 0x13942758c28882f 0x105c0ff8345030e 0x105e0288411084e 0x16414883630575)) (q (w 0xe5c4e280c3022a 0x8f202cc53f111e 0x2e9c34888c10f86 0x7fc44780590c86) (w 0x190a02cc53f138a 0xa542778c3b09da 0x1ec42cb80170e12 0x14fc02c8253003a)))) (q (q (q (w 0x8c2088051082e 0xb0c162840e8047 0x97451a40238046 0x20ba028c02310ce) (w 0x165c2c88827003a 0x30e2448a0680b3 0x7424482570c1a 0x55615b8154852b)) (q (w 0x2a1201ec03d005d 0x5ec3a44363851e 0x105e3f68ab506c6 0x2ad41b188bd0091) (w 0x5d43074049851e 0xbbc23244278632 0x1242177c4831526 0x38c32244359622))) (q (q (w 0x12c61b4884e88b3 0x1662ca80591059 0x13de0fe809704f9 0x2d9a27dc5cf0d69) (w 0x4ec17744ff8b12 0x30ec1a088c08277 0xf1656583c485df 0xfaa290c09b0739)) (q (w 0x1741a443eb870a 0x115c321404f809e 0x135426489a888af 0x4e07180128993) (w 0x1292293c37f07cd 0x2a22294c109021a 0xffc20d452f85aa 0x63c424830c8a8f))))) (q (q (q (q (w 0x15562008724861b 0x149425b858f1259 0x95c14785650fda 0xa343a4848304fe) (w 0x13bc3df84eb0fca 0x224c375455d92a6 0xd743a245798fca 0x164e3b987bf14ba)) (q (w 0x1fb450483fd13a5 0x1efc2ae87e50b26 0x1baa2aec4ef09d6 0x13bc3df459393ba) (w 0x12c22c9c7ed0b26 0x253c04786eb0a4a 0x15743f589530f1a 0x12c627584f30b26))) (q (q (w 0x21da2aecaaf0ee5 0x75c0de85e31122 0x1e342ae812d0dd6 0xd622aec7730f7e) (w 0xd663f5842b096a 0x2a241db830107b5 0x59c1ac87bb0aca 0x7445428be502ba)) (q (w 0x1f8452a828f0dd6 0x254c2ae87e30962 0x822180c7bf132e 0x14c37543598142) (w 0x254c30b89ae80a7 0x1bac2cb83691456 0x15763b987bf14ba 0x1a9a2c9c8750451)))) (q (q (q (w 0x163c3b987bf14ba 0x267a2cfc55d0fda 0x12c43f483010486 0x15743f687bf0fc6) (w 0x16c652e87728b5b 0x95c37081830af1 0x16c454285ad0fd6 0x1e3409687e30962)) (q (w 0xc043b987bf0fc2 0x15e64a9855d0fda 0x7ac2c9459f8b3e 0x90c3df878d04ee) (w 0x15743f6858f0602 0x167c0b7857912a6 0xfa2180c301053e 0x21dc37543e98802))) (q (q (w 0x1d222aec8731122 0x2a122bcc1e103be 0x1fac19d874902f6 0x2acc32d88b5149a) (w 0xc0428585970812 0x14942a8459392a6 0x1fb420b87eb011e 0x13cc15282430b26)) (q (w 0x15e437587250fca 0x105e4a983010a16 0xa3c3f6814f1205 0x1c943758417029f) (w 0x1f944a985970aba 0x39c5b187dc882f 0x1fac19d81cd01a2 0x53c1528243109a)))))) (q (q (q (q (q (w 0x15e439286eb06d2 0x1f8c3f287e10b12 0x254c18087e90962 0x1f742aa86cc829f) (w 0x1f8419d81cd01ce 0x1fac4a78052839b 0x1bac1b48597039a 0x1fa425887e30f1a)) (q (w 0x105c0a789530602 0x1fb4368890280a7 0x254c2cb8053051e 0x13b420b814f0fca) (w 0xfc412040538602 0x136c19d86e0829f 0x13a43f341cd82f6 0x12345c6430180a6))) (q (q (w 0x16544a0403f807e 0xa9412184e90f7e 0x254c147874903ce 0x14c3f3801d0fd6) (w 0xfc647c8c0086d3 0xda402987e7003a 0x148c12684c680a7 0x27c1cd436984f2)) (q (w 0x1f7204fc3b107de 0xff41ff8c05143a 0xd7c43986cd0c6a 0x1fb4375859100ee) (w 0x1e3414d895300a6 0x14c180877280a7 0x6fc0ac8b0280a7 0xe4c1044159837a)))) (q (q (q (w 0x743cf4301872a 0x107c4588ad28737 0x12362c88986882f 0x1a4a1f4c0db07d1) (w 0xa2c2d044b19362 0x4d409f44c78512 0x4f40cf4551851a 0x4f40e485510fa2)) (q (w 0x154647a8046833f 0xa0a2aac19f1422 0x2e405e86210392 0x2e62aa82350aaa) (w 0x13bc016828f004d 0x9c5ad807e804f 0x2e42aa87d109ee 0x9c0c28506804f))) (q (q (w 0x1f4a013c5550fa2 0xb605c85550fa2 0x2c545e182970fed 0x4fc0b3856512a2) (w 0x207c212827b0352 0x8ec27681cf03d6 0x13bc4138817033e 0x72403c87e71306)) (q (w 0x2e42aa80ad0182 0x6140088009004e 0x82422c4027805a 0x1fe0f983f4805b) (w 0x2e60d6857f09c1 0x67e36d82490df1 0x6a61e188a70cd5 0xaac157849f0f95))))) (q (q (q (q (w 0x3a43a18b708477 0x6245ad40e98022 0x13861da8af88507 0x13de1fb891f07f5) (w 0x1244164830908dd 0x18aa237c1ff0c72 0x141e27684ef0ac2 0x15562cb80171409)) (q (w 0x139c2aecbd1172d 0x7f408985550fa2 0xf14289455583fe 0xb7433f874d06fe) (w 0x7ac27785070c2a 0x44c15982b5015a 0x7fc0fe861f164a 0x2cdc0e743c58aaa))) (q (q (w 0x2f41e24507969a 0xfc274855c878b 0xfe00e823503fe 0x15565288bf7002d) (w 0x38c11a8afd0d85 0x141c278455d878a 0x8dc11a81fd0206 0x157409d803f002a)) (q (w 0x7fc21983c50012 0xf6c2b4413b8182 0xb2c22282d10882 0x4ee06082350276) (w 0x13b452885550089 0x38c01f813b0312 0xecc1cf413b878a 0x73c0b3846e83fb)))) (q (q (q (w 0x7fc31c807909de 0x61401f8237046a 0x7f42b3403f878a 0x179c45142359592) (w 0x1b0c12a861b047e 0x5a11bc13b03fe 0x94407e888b0b2a 0x9562ca884a84a3)) (q (w 0x7c3d88ab90f49 0x2c1c5ab439f90ba 0x22ca1d9c54f04a6 0x10621e2c15d033a) (w 0xbe427c443396fa 0x2dc1e142f785ee 0xe2e14f838a88df 0x11a27cc53f0ea5))) (q (q (w 0x165437c45079716 0x2e4c09d823e8aab 0x8a2aec2530277 0x161c553836907de) (w 0x1d6c4ce829109ae 0xaec46241ff83fe 0xae607382b88523 0x29f22b0cba90599)) (q (w 0x4122b4c2c90a8a 0x110c087457983f6 0xa4614886e0821f 0x2cfa2bfc53f0a35) (w 0xa6c43645938b22 0x16b62cb8ab28b3f 0x9422a3c5910a8d 0xb442b4425184a6))))))) (q (q (q (q (q (q (w 0x15a600f891c85a3 0xe62048c5910121 0xa6443343998a42 0x16c614c8bbc8a43) (w 0x20a190c32110f1 0x164452540838b2e 0x22e23f808a8b7f 0x109a12ec2c904b9)) (q (w 0x16444f24427803e 0x14614c805088ff 0xb219bc33706d1 0xc000402d8022) (w 0xe0c381cc8003 0x9720e6c2c505a1 0x165c521425d858a 0xda62c7842085a3))) (q (q (w 0x73a000c0050001 0x147a002c07b026e 0xa3c13c8959013e 0x38417581148843) (w 0xe4c47886fd07a6 0x171634181be8b1f 0xfa439945c78946 0x1be21f4c62f0ca6)) (q (w 0x2b6418c8595180a 0xfa618c859507d2 0x109409385c516f5 0x17163da882d1166) (w 0x7ac5ee897104c5 0x17141c9851d0fd6 0x9fc05c857b1352 0x135426b8251054a)))) (q (q (q (w 0x131440d8589096a 0xfa43fd84e70c86 0x11c3da84e51046 0x1be4274878315b2) (w 0x7ac4dc40b98a0e 0x16bc0df8a99024e 0x15f41ba44d78bca 0x2f7418787eb016a)) (q (w 0x9fc26b863706a2 0x162412880fd054a 0x139c32184c51036 0x139441183e90ff6) (w 0x1e0c56c80470f6a 0x141c37c835f09d2 0x21f421987ea89af 0x1034035804b01ca))) (q (q (w 0x47c149858707fa 0xfa43fd84e71036 0x13a43c184e51046 0xd7c02387b5101e) (w 0x12e05c85070df2 0x11f44f480d7142d 0x2264338863504ce 0x7e42ee85df0bc6)) (q (w 0x49c3998569037e 0x20b4459827f084a 0x3f426b82a5029a 0x1d8c3ea804b04a2) (w 0x139c40d858909e6 0x208c02387b5098a 0x13a43c18ad909ca 0x3f2025c6f906be))))) (q (q (q (q (w 0x12e02581e503ce 0x93c24d864303fd 0xa3c10e80fd051e 0x154428384e70096) (w 0x94c1e2404b8746 0x2fa4025406b8096 0x3f61d9804a8173 0x3182035c0b900d5)) (q (w 0x6ac500814714f2 0x94c060823d177e 0x280455d41f98096 0x94c5df81ab090e) (w 0x7fe0e885890096 0x2e43218c2500c9 0x1bd210ec04b04a6 0x9c243824f80ee))) (q (q (w 0x4d402a821c84a3 0x13b409f804b04a6 0x94c03b8487177e 0x162437a82510096) (w 0xc2417783da80ab 0x23040b689c7047e 0x2e403281350c86 0x2c1c5df84ed01fa)) (q (w 0x19602582530a9e 0x2c1210ec2ef1849 0x129c4c48a9d0046 0x5b418484f1043a) (w 0x8fc459853f1182 0x12c129854f160e 0x2f7437a421d8172 0xb741e1864b0c66)))) (q (q (q (w 0x94605680c10fce 0xfd4163818b02b5 0x92c1ed8011013a 0x94411e814715e6) (w 0x15ec2be8a0b09e2 0x30fc09c81610a8a 0x121c129821d0d8e 0x205c2c487d100ca)) (q (w 0x3f40358a730172 0x296a05cc5970096 0x1fdc20c81cd07fa 0xc3c5f581f9084e) (w 0x2244313835109d6 0x7442f18a010c6a 0xa940ff89991896 0x121c05c811f0526))) (q (q (w 0x12c129854f00ca 0x1542b787d10b12 0x106205cc5970f62 0x6ac61089af07fa) (w 0x6f42f18891181a 0x49c24381d102ba 0x2e409d802714aa 0x1624025825300aa)) (q (w 0x1cba013cbf70b2e 0x14fc0aa40558b2e 0xeb43d7406580ca 0x12c5c380fc8173) (w 0x295401381f08273 0x2ada0a3c04b04a6 0xa4c07e814700ca 0x12c1298a7314aa)))))) (q (q (q (q (q (w 0x94c5df80fc80cb 0x7c4032806b0096 0x2c1c009406b804e 0x94c09d815d0a9e) (w 0x4e035804b00ca 0x50c009801711d9 0x71c5f28ad7004e 0x4ec0ae854f160e)) (q (w 0xa3c032804b04a6 0xa0c0a7401380d6 0x26bc00984f1077e 0x3f452884130356) (w 0xa3c0ae81c717ca 0x2c1c032806b0276 0x4e02582530a9e 0x1960098027062d))) (q (q (w 0x694539406b89da 0x940358b4b0287 0x1574129854f160e 0x50a012c04b00ca) (w 0x18f2035c04b0aba 0x40c035414383be 0x942768b9b0286 0x94c5c9823f0132)) (q (w 0x23aa012c0650096 0x29d2035c04b04a6 0x1d04312835d096e 0x1ac44e86210c56) (w 0x12c12980fd05b6 0x9409e81350026 0x228c03284ef0c86 0x12c27782530026)))) (q (q (q (w 0x1942768065004a 0x2b9c5d786c6804b 0x94c060823d047e 0x1ae01280090096) (w 0x1e943d784b10f59 0x11400f84ed0f4e 0x246c00b89990d9a 0x4f6009802700d6)) (q (w 0x2b40d7839f0f59 0x5c4cc8045119e 0x940728013004e 0x4e2013c13d00d6) (w 0xfc09a82750542 0x4ec00988d1030a 0x94071804b04a6 0xfc13488a2807f))) (q (q (w 0x94c013813b01c6 0x4e01280130096 0x4e00984ef00c9 0x139c48686df0a11) (w 0x7412982c7060e 0x4a012c04b0026 0xedc3a3402789d2 0x22c5568565004a)) (q (w 0x139411b823d004e 0x2c1c09d81e30052 0x12c00e82530a9e 0x1dc37d40258026) (w 0x4c2738a0c804f 0x2faa014c04b04a6 0xa40f5856909ca 0x6c4279854f1246))))) (q (q (q (q (w 0x943db8a7304fe 0x4c00e8253004e 0x164400b40298096 0xa60938029002f) (w 0x3f201fc4e50025 0xa400981e503ce 0x7940f38c228053 0x4c02582530a9e)) (q (w 0x1fb4342835280cb 0x18cc060820d09ce 0x9fc0138a990c06 0xfc412806514e6) (w 0x4c00e80170f6e 0x8fc5c981eb004a 0x84402582530052 0x2892009c013004a))) (q (q (w 0x18d425440178ce6 0x9e2a08428804b 0xa61cb82030a45 0x164401fcbb70ff9) (w 0x20ac01f8b428097 0x1ae010859880cb 0x22e2c3895b0549 0x30650481ad1311)) (q (w 0x285207ec68906a1 0x4e63fd81358492 0x14a09dc21304c1 0x2dc386413d8026) (w 0x50e4af83c10f2a 0x257a0a3cb73102d 0x2d020a7cb3d1162 0x14fc4cd415b896e)))) (q (q (q (w 0x5d60ba8a0e8317 0x22644a289330fbd 0x62c0e241a58d42 0xb8c0978454835b) (w 0x2b4c47286ce839b 0x2ac01141e386fe 0x65c0d9817883e3 0xee401080d901aa)) (q (w 0x16ac4fa85e90946 0x197c46f86510d32 0x266425b8b530cb2 0xc6420486e70dea) (w 0x5e446f8b4e82f3 0x26645a980570cb2 0x172202bc4090dea 0x15c009847f09d2))) (q (q (w 0x62c3ff81c480af 0x1d6c4e3876c82f3 0x1eb20c5c38f058a 0x1e5a0cbc7af084a) (w 0xfbc20741b38a76 0x7e62c2851b0762 0x2ad2060c0c102f1 0x14fc21086c3033a)) (q (w 0xdfc1c282e482f3 0x17a41f280210082 0x237c3288b4f069e 0xd0c1f940418632) (w 0xbfc1c9836b067a 0x7fe2d78262833b 0x8462ca859117d5 0x187431f83891459))))))))) (q (q (q (q (q (q (q (q (w 0x26fc1f280930b4a 0x8762ad89fa8427 0x163c07080e715d5 0x7cc13d42378dfa) (w 0xe4c1fa8ae306ea 0x8140f9851e847b 0xf541c78520847f 0x9c1e6424b8592)) (q (w 0x462013ca7b05a6 0x11ac23686190a6e 0x94e3e2870884a3 0x14b43cd842d0d81) (w 0xe8405486090a4a 0xdcc4e180d5134e 0xb7416f82d70f2a 0x1cec3c8865b077a))) (q (q (w 0xc6c188871d0e02 0x1dc192835302fe 0x107432c88df0536 0xd7c2c483e31236) (w 0x986009856f0b92 0x12d4030834914f5 0x2f7c5c780870f3a 0x1e543cc836d03ae)) (q (w 0xd7c27584e507a2 0xa6c3c9878b00ee 0x17a134c01300a6 0x75c0c4808700c2) (w 0x2ec05f87990292 0x9a427280ff0206 0xd4c16a826100a6 0x5fc03b830f064a)))) (q (q (q (w 0x19942db84110536 0x197c2d5865911be 0x246c2e4835f083a 0x94c2b7858907c6) (w 0x12f42f7405f8026 0x14d44d289111662 0x1862c482490aae 0xe94123813b0ae9)) (q (w 0x29ec19786191222 0xf3405680610f06 0xdc42d185a5020a 0x35403682d505b2) (w 0x27d41f280d101b2 0x1df418c85e9169e 0x197c4f4804509ca 0x194446f86650b7a))) (q (q (w 0x1dc432d88b50cb2 0x1cdc3b787770ef2 0x17c3b586ff0e36 0xd7c20e865d1086) (w 0x16241f1891b0b92 0x134a030c56f0026 0x10417c8a2109ce 0x27d406c80750426)) (q (w 0x1df418c85e9169e 0x16ac32c865111be 0x1c6c39b876f0cbe 0x246c2e4835f083a) (w 0x1dec2b7858907c6 0x17c009805300c2 0x14c030877b09d6 0x27ba030c01300be))))) (q (q (q (q (w 0xdcc03385ef097a 0x1dec2eb8b4701b2 0x11bc50982dd05ae 0x1bfc38d806105be) (w 0x17c3b587770e6e 0x196432f88df115a 0x246c2e4835f083a 0x4c2b7858907c6)) (q (w 0x18605b83aa80bf 0x17a033c52f06a5 0x13bc3d6410389da 0x1ec41ae84b10277) (w 0x13402983ff09d2 0x1ebc009805f0b12 0x1ec20a4c01f0206 0x9fc11c418989d2))) (q (q (w 0x1ebc25b801f054a 0xe02109c01f0206 0xee434e8891031a 0x84c0e886e506c2) (w 0x7c08187af07c6 0x52400f805f0312 0x2bc05486128293 0x22406680cf00e2)) (q (w 0x10e4000803508f2 0x7840ef86d88313 0x16ac1dc805f0206 0xf8c48d841d0cbe) (w 0x13cc4cc81d10b12 0xa240cc418d8ade 0x10c04980dd02ae 0x128c27e85770042)))) (q (q (q (w 0x17a41f285290476 0x16ac45a89f5169e 0x196c46f86510d32 0x162400f86590cbe) (w 0x246c081805f0362 0x15bc279899907c6 0x10e25b83190872 0xf8c2b7891b16a6)) (q (w 0xf8c48d89cc81bb 0x107402181998ade 0x246c08185890e1e 0x15bc279899907c6) (w 0x16640598acc8087 0x24c06c806a8167 0x2d1c4e789b51446 0x1d4242406b8b12))) (q (q (w 0xbe423a82fd0a72 0x10e427983a50c32 0x3bc05940938d62 0xc6c04989c301aa) (w 0x16842d3806b0622 0x15c4145828902ae 0x26642c481f717b2 0x1e5c21c804309e6)) (q (w 0x19942de87cb0eb2 0x196c45a865911be 0x374379872d0702 0x15bc009891b0206) (w 0xbec23d406b87c6 0x24406782510a6a 0x16842638245014e 0x16642d185a50cf6)))))) (q (q (q (q (q (w 0x287a048c4390b3a 0xa24064837b05f6 0x2ccc05280af07ce 0x1d643cb804301aa) (w 0x19942e185bd0f96 0x1cb41c086590ca2 0x246c08180dd0de6 0x1ac1f1856f0026)) (q (w 0xc6c06c8b468127 0x1e5c0498090814b 0x130c2de87cb0eb2 0x1ac27a808d0982) (w 0x246c1c086650b6e 0x29402186f307c6 0x266408180dd0e5a 0x246009856f09e6))) (q (q (w 0x13d404882470311 0x16dc2de806b0982 0x1cb437983810cca 0x3743cb87590f96) (w 0x26641f1891b0206 0x10c2b7801309e6 0x131c053808480d7 0x244405785990b42)) (q (w 0x13bc40a40018002 0x9fc599859913d2 0x90c12285a1054a 0x16f42e188df0002) (w 0x196426184c103b6 0x2b1c0528b5f0cca 0x200c39686f30702 0x6643cb87590f96)))) (q (q (q (w 0x26640c6804300d6 0x246c081805f09e6 0x61f1856f0026 0x17a021c4e9103d) (w 0x91418a406b89d2 0x7dc25f85a11252 0x16640358807098e 0x1b401080d101aa)) (q (w 0x10c4fa8b4f0bd2 0x246c081805f014a 0x16f400083e30ade 0x196432888df0cca) (w 0x15c37940858a8e 0x1ac3cc40578206 0x15c1af8001010a 0x28c44fa406b8026))) (q (q (w 0x27fc3ac40858632 0x1f2a048c109021a 0x1ac049c2a913ea 0x196446f86990122) (w 0x162402b835f083a 0xf8c2b7891b0206 0x1b74170872c80d7 0x332048c7170e42)) (q (w 0x1c2e68929048e 0x1b401080d101aa 0x45c4fa8b4f0bd2 0x29401a81b10086) (w 0x19942de801f0122 0x107432c865111be 0x16241f1891b06be 0x107432c88df0126))))) (q (q (q (q (w 0x24402b806b06be 0x40c02f8589003e 0x41f1856f1236 0x1c2748710800f) (w 0x2172003c00100be 0x1282021c0070b22 0x32a02bc109021a 0x208202fc329074e)) (q (w 0x1bdc2ea84090876 0x1e6c398829b008a 0x9fc279882f0026 0xa3c00f87b304f2) (w 0x1ae00f87b304f2 0x1e6c001829b0f01 0x13cc405826d0026 0x2944035801f0f66))) (q (q (w 0x2962049c01f0f66 0x2bb45b880a10ac2 0x1e6c14d878109da 0x20bc00087f90026) (w 0x7c3d9806b0126 0x9cc0098a848003 0x400f87b304de 0x20bc0c3834480d7)) (q (w 0x1fe45b180071042 0x1e0407387310dee 0x1ac009879b0536 0x7c3d9800101a2) (w 0xa6c27487808003 0x441380130f36 0x456786f68003 0x16344f2400180b2)))) (q (q (q (w 0xc3c1fe89b280b3 0x1232035c3fb07ea 0x1c385409386ba 0x2ba400040b38e2a) (w 0x1c4c00e87108193 0x1c54066c5950b2e 0x149c38540d98b22 0x16b432c80e70ca2)) (q (w 0x37606886db0002 0xbb2077c1011741 0x26bc01784df058e 0x9cc12683370236) (w 0x40e0828c0d051e 0x2b442781251375 0x61447a89990206 0x57c0b480ef039e))) (q (q (w 0x184460685250a7e 0x13b4152824300a6 0x13bc32b84e9051e 0x27c2bf40ef8026) (w 0x145c4ac41039412 0x40c47c409f813e 0x195c077817b130a 0x3be14782a50026)) (q (w 0x149416e84fb10a1 0x2dc0aa87c90fa2 0x1f5c38384ef09d2 0xadc15a878b0afe) (w 0x3be009805301de 0x3bc0f081df1819 0x40e0f08c0c81df 0x2a140c384e909b5))))))) (q (q (q (q (q (q (w 0xa3c00981030092 0x5ec5b7404981de 0x12600980ef0092 0x242a077c5970f31) (w 0x2324391800b0032 0x4c5b7828f0302 0x5043b541038092 0x4363cb86e30f1e)) (q (w 0x134c59182a701b9 0x14c08680010d9a 0xa9c3fb40dd9332 0x37407780cd0b2e) (w 0x12402980e71332 0xff40c18bcd0002 0x2dbc0d389af0206 0x14fc09840dd8026))) (q (q (w 0xa3c00988870346 0x282462581308207 0x47c1478013135e 0x4345b18492822f) (w 0x26842e48b230122 0x2d14207833f0966 0xff42a1851511ea 0x6ac08b85831402)) (q (w 0x96c0098a551802 0x9dc4c280d10092 0x24614780dd0206 0x45422f84610079) (w 0x38c08080ff08e6 0x261456b811f168a 0x14fc2bf8ab10c86 0x27c04882591412)))) (q (q (q (w 0x374081898504ee 0xf61478013023e 0x14fc3088a3f02f1 0xf414788bd0026) (w 0xed42b64091803a 0x2be455a816302ce 0x27e14789ad181a 0x12b42b6867f09c1)) (q (w 0xd6455a816302ce 0x11340098c0d150a 0x27c00e828f0c22 0x9cc00589d0813f) (w 0x24f408840dd8412 0x103c23984eb0586 0x116406f810101fe 0x37413c8215135a))) (q (q (w 0x2a1455a815d02ca 0x4c04f83bb181a 0x24401e8049051e 0x3762cb87f6813f) (w 0x45e36d8bd90e21 0x12401e84ab0429 0x4c04f8a85135e 0xa9a092c28f0122)) (q (w 0x4c63cc87f710e2 0x4c45ec85c917a5 0x14c0008999022e 0x440c784ad07f2) (w 0x494104835904e6 0x30345428ab503a2 0x24404f89af096a 0x1241478013003a))))) (q (q (q (q (w 0x2a1c4d74091807a 0x1e6204fc01312b2 0x1e5208bc711016e 0x1ab2092c77b0536) (w 0x19841af8077152a 0x4c09282dd0b92 0x5065be841e8263 0x121c38680cd0db6)) (q (w 0x12400980530262 0x502066c6db06be 0x23a43ca86e306be 0x4c424380cd016e) (w 0x4c02480530122 0x8bc5ee819e819b 0x193c32585f90c66 0x121c09682dd0786))) (q (q (w 0x4c02980910262 0x1bc20a0c0cd0092 0x4c40a088ef159e 0x12400980530122) (w 0x14c09889e08283 0x24447480cd0092 0x33600981410f2a 0xc94331867f0f1d)) (q (w 0x13ac27382150c22 0xc3c20f865911be 0x107c32c88df180a 0xf414788e906be) (w 0x1dac03b8091019a 0x4c37180490026 0x55e27380cc8283 0x39c5a284eb0619)))) (q (q (q (w 0x4c1868a5082bb 0x2c8a0afc03d0092 0x216c2e4829b08c6 0x574275815f01a2) (w 0x4c01e8049051e 0x24447a8141019a 0x79c606403d82ae 0x742cb8bf88093)) (q (w 0x842048c70908a6 0x164461a40cd8b2e 0x51a048c1b10122 0x5063cc86f500ee) (w 0x239a0a3c5910ed1 0xd1c53d81f908ae 0x14fc5008a0902aa 0xf452888bd150a))) (q (q (w 0x4c5fb88f5051e 0x57e048816f02bb 0x1f620b1c5911039 0x20420b2c01d0b22) (w 0x164437d41698b22 0x2c3c0248a5482f3 0x23a42c8839a8093 0x198c61e41818026)) (q (w 0xaf40118a3912b2 0x29445a280ff150a 0x2e2c147803d068a 0x2440af816f0026) (w 0x17d416a89fc8313 0x5140898229099a 0x38c15288d30486 0x1624137810101fe)))))) (q (q (q (q (q (w 0x412080c1eb0026 0x52c4f8414595ca 0xf5c28b8145017e 0xa7c24480c30aca) (w 0x4c4c2827b028e 0x4020a5c4e7003a 0x1dc0a580e70096 0x139c1018163025a)) (q (w 0x2440d8816f0302 0x6240af801d02f2 0x4c1378a848203 0x63e4c28146831b) (w 0x5bc0808295031a 0x57c0c4801d0122 0xb1c18282008203 0x30c2b283b707b6))) (q (q (w 0x26140c7829f0912 0xd52061c01d04f6 0x1dc16e82290666 0x12c1218163025a) (w 0x9bc07382a509ce 0x7ac08080530186 0x5bc0c080130b12 0x62400e81790122)) (q (w 0x12c602410182be 0x9f403b80e70303 0x5e4048816f0202 0x6360af8189003a) (w 0x18bc329859106cd 0x344073891b031a 0x74048816f04fa 0x246080815f0312)))) (q (q (q (w 0x51a080c28d028d 0x740c6c1e703ca 0x246048815f0312 0x1e7a0afcb590461) (w 0x132a0c4c0130b22 0x79c0f2818d003a 0x63e22286c2831b 0xe20ccc18d17ed)) (q (w 0x67e54282090022 0x13e410384f90026 0x6340d8801311ea 0x165456c418d8332) (w 0x22840d5c1bf0333 0x23bc09682290bea 0x4c474858909ce 0x90c0f58091003a))) (q (q (w 0xf3a0edc18d054a 0x8ac05b805314f6 0x108c250868b0bf2 0x102c10280a10afe) (w 0xd1c25a810f02ba 0x282450088bd02aa 0x90c0f585890a7e 0x95c00980ef019a)) (q (w 0xf3a0aac8f501b2 0x30340fd88870abe 0x8241ac803d06c6 0x23d412b8155040e) (w 0xa94048801303b6 0x1dc0bc4155831a 0x162448741db82aa 0x7e6273816283ef))))) (q (q (q (q (w 0x6240ed81f7025a 0x244152824317ee 0x5560aa818d03d6 0x1eda0c6c5950f69) (w 0x1a0415d41db8b22 0x28429f857f0c86 0xa3c1498205040e 0x7de00988f517ee)) (q (w 0x4b40afc15f0ad1 0x18042d484e711de 0x23a40c6809d04c6 0x1624147801d040a) (w 0x7ee13f81eb0026 0x98c46a858902bd 0x4c10281db013a 0x2760c4827f03d6))) (q (q (w 0x79c14a814b0185 0x274136826f0202 0x6242738163025a 0x3340fb81fb1716) (w 0x27604881b102aa 0x50c0298ae90301 0x177c2f188ab0c6a 0x148c03b8371037e)) (q (w 0x4c2c4829502f2 0x4b45c5809d0122 0x30e22386430312 0x164410680ed0ff9) (w 0x334574891b00ee 0x274291837102f2 0x177c4558a1281db 0x1dc0968589037e)))) (q (q (q (w 0x148c1b880ed00a6 0x62404e80910026 0x3640bc84470c86 0x7d403b85688297) (w 0x3340bc814b0002 0x76c0c4812d04fe 0x4060fc80c30202 0x1bc057810b0661)) (q (w 0x12c252406f80e6 0x74c037404b819a 0x167c0df822f0452 0x12c34585e50bf2) (w 0x36401d81db135a 0xa940bc81650486 0x6540f2812d084a 0xa54273814702c6))) (q (q (w 0x27404885890a16 0x6240b480cd09e6 0xee0808b8b0a9e 0x4c05b80ed00a5) (w 0x22841a6404b8312 0x364025822f0bea 0x79415281790486 0x4b40618643028e)) (q (w 0x6240488589088e 0x7e401d80010202 0x12e29180008077 0x10aa037cbcd0429) (w 0x14a039c01d0a16 0x6fc0ce85e3004a 0xd5c2aa8077081e 0xa940b585090aa6)))))))) (q (q (q (q (q (w 0x42c385830776 0x4b40f3858900e6 0x7447484e711de 0x2ac27140258026) (w 0x2d3c0688053061e 0x18d413384a906a2 0x6fc2ee85e31132 0x16241ab855500ee)) (q (w 0x1ce00988e9025a 0x14c3a883e909c5 0x19c41338bab01a2 0x23a42ee85df1132) (w 0x14240d584670026 0x4b40f3858900e6 0x4c47484e711de 0x94147818d04fe))) (q (q (w 0xec00e8091019a 0x7d40cc856880e7 0x30e00988e9025a 0x23bc06180730001) (w 0xa3c0c6827f09ce 0x7404880cd004a 0xdc44af40258076 0x138c57480530a46)) (q (w 0x171c2ef83191156 0x2442c48199037e 0x9425a80cd013a 0xec00e88e9025a) (w 0x1ce22386430026 0x23ba061c0fd0945 0x7403980ed89ce 0x1a0c25040738076)))) (q (q (q (w 0x16240968425037e 0x1cc000819901da 0x3340488025096a 0x4c01d801d11d2) (w 0x941f884ca804b 0x9601d801d0026 0xa94012825711e9 0x9ac07882628077)) (q (w 0x1ce18e808703da 0x14fc444839315f1 0x45c00080530416 0x23d42c4822f0326) (w 0x183a043c01301de 0x4a4095899900e6 0x22642d485b5010e 0x6ec2ee85df0bc6))) (q (q (w 0x90c04e80910b12 0xa9400980ef019a 0x1bd439787cf100e 0x9401d813f032a) (w 0xdc29888ba80e7 0xa0405380cf0b96 0x166411b81190002 0xc7418980dd0b46)) (q (w 0xde2dc80130632 0x129406b82811619 0x16bc4a4826b04c6 0xdc60286370c5e) (w 0x2b408b80af00a6 0x4c07785890456 0x1f3c403875d01b2 0x280425a80c2806f))))) (q (q (q (q (w 0x7d40f68001063a 0x30e1408912814f 0x18041a88263063a 0x8ac01b80af0c62) (w 0x36400980ef0b12 0xde3e788070eba 0x98c18e80d30185 0x18cc44c835104d6)) (q (w 0x29c01b85f50be2 0x24409584491332 0x3bc0668243117a 0x201c3ae82a50026) (w 0xec09f81950f9e 0x9437a81d311ea 0x5642f98086806f 0x1cbc3d88073006e))) (q (q (w 0x90c04e85890b2e 0xf3a01bc2a5004a 0x161c2af8b5d01fe 0x8540d388870206) (w 0xdc01e83451192 0x2740d882a511ea 0x298c1a24037804a 0x1ce2cb87b08077)) (q (w 0x372043c3fd085d 0x15404380db07ea 0x9ac288837101a2 0x13e4000807303ea) (w 0x149400988f501de 0x1a8444c80250ea6 0x6ec2f188910bba 0xec048858903a2)))) (q (q (q (w 0xde0d8809d006e 0x2fda043c4f90001 0xde01b80a7804a 0x2be46d845702d9) (w 0x19a061c597027d 0x6ec19a84831332 0x49c09688a10c66 0x7d413185690c06)) (q (w 0x30c12b80af0002 0x162406680ef00e6 0x9404e80910026 0x29c149828f04fe) (w 0x9447a4037806e 0x165c1274037806e 0x205a012c025006e 0xf2c0e240378b2e))) (q (q (w 0x1f42033c8db0a7e 0x139401240918b2e 0x157c2398050813b 0xa4c55882a50b0e) (w 0x2740128bf709d6 0x2be12b80c2814f 0x18142e0840101f1 0x235c49b8265018e)) (q (w 0x9fc0fa805501b6 0x2bc52a82a500e6 0xdc09680dd014e 0x3bc0128bf709d6) (w 0x53c013013a 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1982578),(1,626470808745953183626295632043),(2,792729753094529159),(3,8389353535),(6,125355869667463),(9,183),(11,1914087023150121047),(13,11544100880),(14,16980582641),(15,516155),(17,133605495619799),(18,15704530991),(19,5050921699992237396808295236829378),(20,1094498968694907027),(22,1090000314990772363),(24,463918594603008017),(25,4722848400468722704410),(27,131956831428710),(28,1053939631262097546),(29,76473192013631337600000174),(30,16980295867),(31,1135035763588563019),(32,68623728024450701290840126407183974434),(33,8389353552),(34,138554572652590),(35,16644497536),(36,139104395681976),(37,124258908258418),(38,14429921343),(39,8707854109071897878667),(40,8486497689285307326664),(41,14362787926),(42,16107184156),(43,199018853261347),(44,68727597416477),(47,3122240454533337698023777386954379473126080529),(48,3394592767814343778329),(49,25942769225118331704216396750799578304220217090054),(50,100954604177827253762097166),(51,76473745663677370270630060),(53,8080619744877517340686),(55,626470808782873693371478982830),(57,131953878638650),(63,9150688562879261024410),(64,15906685155),(65,62129386946608),(66,856755460461382744358739730512),(67,76473745650166568704155762),(69,911200341589544677946864574544),(70,10035389090458142646279),(71,76473708774696121416507574),(72,16107724929),(73,68727060545565),(77,120410684416142),(78,16174293039),(79,1139543762404081851),(81,7933045805483725865107),(82,409871550783922187),(83,5050904364902198696706063720636441),(85,1094495120404332698),(87,1121528261027135617),(88,297137347494716228791800496162),(89,138553095348248),(90,1094495670428688586),(92,1052319762415772496972126568496),(96,1139547611231650008),(97,131952939434113),(98,117659959222411),(100,1017933926738837618),(102,15704531050),(108,1056792),(110,131956026122330),(116,1053962721878720659),(117,8929210537655118815371),(119,131953610203190),(122,1035927973007777808),(123,131957100691503),(125,981864992377716829),(134,70730204047622742368550966),(135,15906201768),(136,873792345753075846),(137,873796743799586950),(138,124804368777350),(141,873791246241448070),(142,873793445264703622),(146,1035927981531119679),(152,126455514849343),(153,10847144912192706764806),(154,544997684231462937),(156,74961444105486534978232345),(157,102266326270010),(158,1753174),(159,131952939434096),(160,594280738806729666951792427055),(161,1540357528612429906),(162,1035946125889323158),(164,102262970736703),(167,62129319895122),(168,16173899822),(169,7302553858654636807934968194588744),(171,139104395903163),(173,13577366650333239771216),(174,1080992565980119169),(182,1139547611231748280),(186,4722848401019082498074),(191,576511334804742161),(197,8966135551550423122054),(198,136351925149754),(199,134702188298408),(200,1053944578930204810),(201,11437499272096421175334),(203,8634112156672665083962),(207,599233708111389553770578190510),(208,129359047465727611898249228),(210,8458391268877788209022059355234330),(212,34759827362673827502284822),(214,9335174031210213736620),(215,8590590011),(217,8634112154473641828406),(218,103915527143470),(224,1932103070188789786),(225,102814740168732),(228,1080966725309087856),(230,13208332681419566800903),(238,1116996623987441784),(241,34760011924705550136483862),(248,1094496219915960474),(249,136355885326525),(251,1080992566114410625),(254,1103514964244193426),(255,1950091627960090666),(260,133053122240658),(263,1116995522328051832),(266,8633923006042299809964),(270,76171477315281166639186055),(273,12618608894186114179094),(275,4722780861869488390166),(281,111829881547431942942285874),(282,9187568539678109270162),(286,5030639288877096410457339300364434),(287,614091709883496945490031198354),(288,121510666264714),(293,1121529913314828501),(294,133605830647955),(297,102266796621887),(298,66528238862392),(302,126458670014677),(303,842274297401966747),(305,1414163272303001642),(306,1414163272303001626),(309,1414162721943142426),(321,129205234262155),(322,616563056268892241041244569784),(328,1094472577530028200),(330,136905439977641),(331,1053963273782313099),(332,14497276099),(334,990912328974688403),(344,66196621597646087418626182),(348,986406528444940463),(350,1974499),(351,14794739153262386675778),(358,73148646149317537614151818),(360,925758),(365,102816686661805),(371,601708682971479263127449272524),(376,968380584526274698),(377,138554908754131),(379,13577380161132188737607),(384,986406530055585971),(399,9335174031210683580598),(400,76473229078273864857125019),(402,100953939833753197487767566),(405,128656552321162),(406,128657491845258),(412,9150404784419448447030),(413,136901815558313),(416,626472924476817990714052501698),(418,139100771729578),(421,13208337187768711651403),(428,133055068422323),(433,1139543759182545066),(434,7158178969948368552070),(435,104581381609640741120475162),(436,37783212016547850265255962),(438,1966289),(439,940906974040123966614305194044),(442,1099011914909573335),(443,1094495120471548039),(446,7160314586831169612534376628437055),(451,916177787583101432530488442964),(453,6899915549565672177727),(456,1058466323049701515),(460,1089988771796639886),(462,1089988771796639890),(468,1504340822328950831),(476,13577366650333239574576),(479,1090000867967975594),(492,136354006221005),(494,16644776150),(495,544997684231405585),(501,12765664862996902658067),(520,16913244378),(523,4722884446860411011094),(535,23624286300),(536,16242229475),(538,8855486620552029077654),(539,131956025802833),(541,4612194984015327363089),(550,139104597409979),(557,1418683915904180253),(558,76473708770187572711932054),(567,1540278906014588953),(568,2454431560583041301546289728946210),(569,14832845001),(571,8486321986767700803623),(573,13282196222757367775272),(575,8389115933),(579,11677450286),(583,16644923521),(584,1080992019110232232),(586,136355548725310),(588,8412710711340798935190),(596,1504258906229702670),(604,136355548725307),(612,9335137999114123043026),(617,1080963977804906559),(622,1135039063399415980),(635,1135027516312469658),(639,414371851876311054),(640,126455381295206),(652,34154847912501202261254158),(665,78624343506991),(670,13724936103172250435636),(675,23623344219),(676,136355885498580),(677,1135041812513874055),(678,138555110105300),(700,846779544618819726),(709,28992077886),(713,23623344157),(716,14351864145614343323654),(717,14942313105852063088706),(720,14315123789751604543522),(724,3449143),(725,3481969),(726,193521630543889),(727,3547451),(728,1049465171511795922),(729,100059182391311),(731,3547409),(733,3514649),(734,3547417),(735,68727262117948),(737,3547421),(740,100067235586064),(744,3186983),(749,20334739536),(752,4722830383871055749134),(754,3547439),(764,3547447),(771,1693419988129865753),(776,9335151511563211866284),(788,1116972981198831736),(789,1053922586415644778),(793,3481935),(794,3514703),(800,125903880405126),(801,15705358563),(806,3514711),(808,3383643),(811,1859759),(819,23623311440),(821,11437499272096421175318),(824,3449191),(825,3481959),(826,9298276039463033012434),(831,120410617757883),(834,1135033558256771143),(835,3481963),(844,3383659),(847,9298280542513307254996),(848,3416435),(849,4722848401019082522671),(854,463918595744194582),(857,1094495120404078731),(870,70374918848574),(873,28186771518),(874,28455206974),(875,7584055358),(876,128654404550762),(880,125355869692072),(894,8966144560948835467414),(924,75264598406562216347639958),(926,819735405792378934),(936,1094502817254269082),(939,133605831188693),(944,9335151511563212128460),(948,138550009200764),(1049,1094495120471548102),(1051,183626025746502),(1054,12348530737),(1057,3449209),(1058,576511335207616582),(1060,1053937981860438159),(1064,1693419988130340967),(1065,27717009470),(1069,14630780990),(1070,8590590014),(1071,138555110088899),(1073,38689869460746876463071270),(1081,28723642430),(1085,8965991420966902775942),(1094,9297816617319285096494),(1096,3514721),(1102,1134987379708313724),(1106,14765744323),(1108,16980418780),(1109,3449175),(1111,9335079443522806939842),(1112,2892119),(1114,3416445),(1117,14315123807345938333762),(1118,16980418748),(1119,95669055717422),(1120,1139547611231617208),(1123,16309330098),(1124,139100771729562),(1126,102814740168794),(1128,102816082477195),(1129,14430003350),(1131,18136064257745605194104854),(1134,1666447868389384290),(1135,3383631),(1139,1139547611231748312),(1140,136351656714294),(1145,4722884453457749270590),(1146,16644964481),(1147,16711983288),(1150,3449203),(1151,1914089222441812010),(1152,3383667),(1154,27717009467),(1160,381132867843024945416319464148066944294922),(1164,284744949599716521441556217878),(1165,16913219677),(1171,120960977617083),(1172,10335928343),(1178,13577380161131920097297),(1180,76472970792326687528386754),(1181,136355885498585),(1186,11585073225236054728730),(1195,14698438810),(1196,139104597278907),(1198,14020088508102268911676),(1201,118211594215559),(1203,118211594494102),(1204,120410617782426),(1205,12323397936965059993680),(1209,792729753094307879),(1210,12214476854),(1212,1058466323049431179),(1216,136905573728361),(1217,1094477526070542490),(1220,1139547611231781084),(1222,1094495120471548054),(1223,95667377791114),(1224,1139539913039519898),(1225,626469297367214153663883133102),(1226,1094498968963555482),(1228,1966161),(1229,136905573990569),(1232,8590688318),(1236,1053963273782313164),(1238,120409141239986),(1239,139104060407995),(1251,133605831155925),(1253,4722645736836559159318),(1255,70374113493062),(1259,202317723697256),(1268,1504258905759424519),(1269,7017998479299053705291418459914246),(1270,4722875446808317394992),(1274,1504261105521393734),(1277,118761685926023),(1280,1139547611231781052),(1281,921139219441970303187357696050),(1284,1139547611231649980),(1289,1540278906819895321),(1293,120960977551547),(1296,1657393389933256808),(1300,9335169527061367455961),(1303,114852675792886373922201692),(1307,960675626661731354803788120098),(1308,1139544311555875029),(1311,9335174031210683621558),(1315,73148646153823890047664332),(1320,139100771664026),(1322,139100771778736),(1324,8929066404872709161106),(1331,1094478076094660755),(1335,136904768422005),(1341,9187505488733838868674),(1342,76473561128674390548431036),(1344,1139539913106481325),(1345,116010960470195),(1346,1089974476467519658),(1349,9335142501614171562171),(1358,626472924476854024459007885506),(1360,1026942225639629000),(1362,76473745663680668939780273),(1365,42041886280970014250817021570335572137),(1368,139104597401773),(1372,508963388580683798),(1375,1121529913046393045),(1376,119311374639304),(1377,1094477525197996179),(1378,851283146125410358),(1379,7584186472),(1380,1089990971155439762),(1383,8590442513),(1385,1540294300586926102),(1387,103366643761299),(1389,136354006147272),(1392,873796744135131270),(1397,73450582456316567458594962),(1398,8929066404873044705419),(1399,981902926401323098),(1402,837769597793140799),(1403,616563056305785725889457619113),(1404,1139544860774793404),(1406,102816686645402),(1415,132503702012077),(1417,136905573990589),(1419,118209245298823),(1420,563016481592803357),(1422,7158142940600452931722),(1424,15369650290),(1425,981884786002575423),(1432,16616688715103144019930474951534026758),(1438,2883697),(1442,120409141239978),(1445,125356205269127),(1446,8412589094357435801746),(1447,1504261105521393678),(1448,120409074057386),(1449,23623245916),(1450,981886985562701887),(1455,62129387044912),(1456,1135043461848514738),(1464,1053962723422060682),(1466,9335151508261589835914),(1467,3948013093976497332238),(1476,6863008546769201127487),(1479,508966135749009425),(1480,1099011912761753775),(1487,102260823253050),(1492,986406528444915883),(1497,37783396492987539472703513),(1500,193530959708288),(1503,139100570378413),(1507,1121514518809747640),(1514,1099011914909302966),(1515,131953609809974),(1522,125356205236392),(1530,16912482366),(1531,16913399937),(1536,139104395657389),(1539,1080990361923018823),(1542,139100771680424),(1543,138555109081181),(1566,1117010919316668566)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2576655 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x362063c0231311 0x2fdc0638001014e 0x15ec2b340a7813a 0x133c0578a7b054a) (w 0x94053844309a2 0x29e04e809117ee 0x33e2b581670185 0x134426780af14f6)) (q (w 0x2445fb80250886 0x2bc06740ed813a 0x5bc2ed81b6819f 0x161c1fe8aa10966) (w 0x33c1eb89990542 0x2fdc2c480af11ee 0x274077812d004a 0x3c607681d10026))) (q (q (w 0xb4c0fe82a3178d 0xefc120833f0022 0x2ac40d185870a8a 0x10c407881230526) (w 0xdc05380ed018e 0x945fb809109d6 0x60c1b140a7813a 0x31e558853f0026)) (q (w 0x2ec07f89790239 0x14441b889fb079e 0x7d40c985f10d42 0x157c00080c700e6) (w 0x2bc55885250a7e 0x2fdc04882a50486 0x942758037025a 0x4c04e80ef014e)))) (q (q (q (w 0x3c61908990818f 0x3e647b8a7b1555 0x133c0788a9d0861 0x30c47b80f9058e) (w 0x2445fb8293015e 0x29c01284eb013a 0x27ec03e82b081e3 0x68c1df83ed064e)) (q (w 0x280445783d7019e 0x22f406380ed0b0e 0x2440d880a701e2 0x1f6012809d17ee) (w 0x7444cc85970281 0x4c03e8053013a 0x17dc448842e814f 0x29c15282430326))) (q (q (w 0x4c0778037025a 0x403e803d00e6 0x161c1fe8ab10a7e 0x2fdc149802509a2) (w 0x29e01284eb013a 0x5b400083fd03c5 0x6943238ad2818f 0x2dc0b68001018e)) (q (w 0x7a406c80db02ce 0x14c07781b100aa 0x1f401e80730026 0x27405380af17ee) (w 0xdfc22d8944818f 0x9fc009805301de 0x31c152805501b6 0xf403980a7015e))))) (q (q (q (q (w 0x27406e8bf700fa 0x7ac560851e819f 0x114433b85af04ca 0x108c2338309025a) (w 0x14fc0d6816d006e 0x33c0008a3f063e 0x15406180db0242 0x37406382a504fe)) (q (w 0x1cc009802501de 0x2bc5fb807d007a 0x2a72063c09d014e 0x5b421f83090102) (w 0x9451f831f1182 0x2bc5fb80130122 0x206063809d014e 0x19342cb8c0708dd))) (q (q (w 0x36405b82310bee 0x40fa858900a6 0x1f401e80730102 0x3bc01b812d17ee) (w 0x942758013013a 0x23d2012c025091e 0x1624012848709d2 0x121c0bd815c80fb)) (q (w 0x73a040c589004a 0x2dc093805312d6 0x18cc3358193015a 0x3bc35486a50bf2) (w 0x9424380d90026 0x13bc01b409d8b12 0x157c04e850f084a 0x26645df82430a4a)))) (q (q (q (w 0x1624012848703be 0x4c00e80ef03ea 0xf5453e8af8814f 0x19ac05b805307ae) (w 0x3bc354809d0bf2 0x2efc12181230122 0x77c4cc801301b2 0x742c48025090e)) (q (w 0xb740d4409d80fa 0x136453d8053016e 0x3bc2778583006e 0x1f400e80910026) (w 0x121c5df82430246 0x31e06c8589004a 0x2dc33580170be9 0x144c1b883cd00a6))) (q (q (w 0xdc24884250606 0x31c2b1846709de 0x40fa80a7013a 0x90c03980cd01de) (w 0xcec00e80d9177e 0x94243807d0026 0x195c5ea40178b12 0x162401284870026)) (q (w 0x5e03e80170a7e 0x19ac13580d11251 0x143c35485f90b5e 0x72c01b8525084a) (w 0x40fa84ef16ea 0x5bc0be810f1402 0xcec5df8243002e 0x3bc2c48025090e)))))) (q (q (q (q (q (w 0x7403980cd0026 0x121c19d80c300fa 0x1f400e8589004a 0x5c04080c2802f) (w 0x162401284870676 0x121c276807d003a 0x12a200bc589004a 0x162448c40819332)) (q (w 0x942768486813b 0xa8400b40a78b12 0x1abc122853c818f 0xb64056859b0cd6) (w 0x119c22782d507a6 0x15bc07c8565065e 0x180c33980910a9e 0x10f415683710b52))) (q (q (w 0x149406c8513074a 0x7d430088fd0a1e 0x3342778037084a 0x4840338001128a) (w 0x121c13f80a703ee 0x30c0578589004a 0x5c149807d003a 0x5dc18e84a4819f)) (q (w 0x91450186ab0b32 0x2dc46b866b020e 0x33c02981cd0706 0x23f428982ad01b2) (w 0x180433986870b52 0x15bc00989450c06 0x10940fa854f04fe 0x9424384ef006e)))) (q (q (q (w 0x19c00080cd0b12 0x7dc14980c30242 0x29c00b807d003a 0x5c40ff86a8819f) (w 0x166435585a11406 0x9fc2b78107025e 0x10940fa814d0a9e 0x9424384ef006e)) (q (w 0x19c00080cd0b12 0x7dc14980c30242 0x33c06980d7014e 0x5c03e801d00aa) (w 0x16840e6859881db 0x17e408481710cee 0x9fc0768231013a 0xdc21281f5029a))) (q (q (w 0x1624012848709de 0x4840338001019a 0x34c06b80a703ee 0x15406780d9016e) (w 0xa4c03e801d0186 0x165c3e7409d802e 0x17dc2dd80ca81a7 0x27410b821b0cd6)) (q (w 0x4840338001087a 0x2dc06980a703ee 0x1f400e80c301b2 0x20204ec0170526) (w 0x49c0b781cf00da 0x16bc319823104c6 0x9fc35486a50bf2 0x13bc01b800103ea))))) (q (q (q (q (w 0x29c0fb812100ce 0x2dc2c48025090e 0x1f400e80c301b2 0x20606380170526) (w 0x7d4040809d0a1d 0x121c2778037084a 0x40668589004a 0xa4c061812100ce)) (q (w 0x5c03e801d03ee 0xc8c08d4037814e 0x10344b483f7072a 0xdc02980f9162e) (w 0x33c06880db01ba 0x24402a80c309de 0x4c03e801d015e 0xa4c2c48025090e))) (q (q (w 0x740774037802e 0xde01b801311d2 0xa3c01b801d00e5 0xa3c01b818d002e) (w 0x2d840004017802e 0x15628e8000806f 0x121c274801717ed 0x16ca00bc589004a)) (q (w 0xc0403f40258026 0x7844b9406786ea 0x162c2fc823103ba 0x9f40f589830f3a) (w 0x2344056807904f6 0x8f43fd4073802e 0xa3c41880c5000e 0x9ec56188d100e6)))) (q (q (q (w 0x772039c6571306 0x21ec4078b4b000a 0x1f5c13e827b00e6 0x1ec05e8104800b) (w 0x1ce00580050412 0x1f60398ad70c51 0x2b8411981450fd5 0x1cc31480a10fae)) (q (w 0x23f400280011036 0x1fe00b81eb0da6 0x208c03f8b710ff5 0x13b403986290142) (w 0x1fec2768b7080ff 0x1fc1478831000e 0x1cc31480a100fa 0x1cc0238aec80e7))) (q (q (w 0x1613e8017000a 0x83a023c18709de 0x11e023807380f6 0x1fac01e8c0f00c1) (w 0x1fec5b88371072a 0x1e74399871316ee 0x1be4411806d0026 0x1ec03c80730c52)) (q (w 0x2845a84047808e 0x2b3c37c407396e2 0x1eda023c017008e 0x1f600f8b550292) (w 0x1b9203fc01710e5 0x246147808180ee 0x38c52886b310b5 0x5c01e80250536))))))) (q (q (q (q (q (q (w 0x13c428b845c813b 0x3fc02489591412 0xe45a2827b0046 0xec0cf82a3013a) (w 0xf40d880130122 0x2a140118a808093 0x4c5f28c0d168a 0xb4437a409d807a)) (q (w 0x2740f3829b00ee 0x22f40408049004a 0xe4c00040258122 0x20628d80008093) (w 0x1522048c51f0001 0x21ec000409d8a16 0x29e28582088143 0x106a057c017083d))) (q (q (w 0x14fc00040bd802e 0x31e2a180008187 0xe72065c0170ab1 0xe5c00040cd8a16) (w 0x34e28b8000819f 0x107206bc0170ae5 0x80c00040d9802e 0x2ae055800081b7)) (q (w 0x1a7a06ec50b1275 0x5c4d040ed8a16 0x3c64ca800081df 0x273a07ec6750001) (w 0x5c4e54101802e 0x41e00b82268207 0x214a084ca390001 0x5c2c5410b802e)))) (q (q (q (w 0x45e00b86d2821f 0x208cc0170da9 0x2afc00041298eae 0x4be41980008257) (w 0x20a0c50b148d 0x142c54541458682 0x52600b88f2828f 0x24120a5c50b1451)) (q (w 0x271c0004155802e 0x576575800082b3 0x29620afc01710b9 0x142c57641638a16) (w 0x59e39c800082cb 0x20b4c01710c5 0x5c49a416b94ce 0x5de5c8800082db))) (q (q (w 0x20bcc3770001 0x5c366417d86ea 0x60e42f80008303 0x20c3c50b0a95) (w 0x1d4400041898d66 0x64e37e8000831b 0x20cac0170d45 0x2a9400041999412)) (q (w 0x68e51f8000833b 0x2a120d2c0170bc1 0x142c1be41a78a16 0x6ae00b8bb88353) (w 0x2075c50b01d5 0x5c0bf41ad849a 0x8e011800082ff 0x205ac0b50001))))) (q (q (q (q (w 0x142c14a41b785ce 0x6fe28582cc8377 0xe620e2c8e70001 0x142c17941cd8a16) (w 0x76e00b841683a7 0xb2001c50b0005 0x5c0d7402d8a16 0x7762858234835f)) (q (w 0x20efc01705ed 0x142c56441e38522 0x7a600b8bf483cb 0x216a0f6c8c70001) (w 0x7c400041f7802e 0xce00b803283e3 0x20fcc017145d 0x5c04540298052))) (q (q (w 0x5d600b81748117 0x27b20fdc23f0001 0x9c00041fd802e 0x3060608000804f) (w 0x20c5c18b0001 0x5c03541ff931a 0x806285835880d7 0x2b3a101c21d0001)) (q (w 0x92c0004205802e 0x82611e8000840f 0x432105c0171089 0x142c04f4017802e) (w 0x1be285806e813f 0x67a000c0670001 0x246c21d40678a16 0x1b6400d813f0ed2)))) (q (q (q (w 0xa9416d8a5504fe 0x6c026807e8037 0x39c4cc80af1122 0x4dc27684e9162e) (w 0x29ec57b401b838e 0x13740958349001a 0xb6c0ee88f700d2 0x13a432b800f0016)) (q (w 0x262768009065a 0x24006c04d0301 0x2c5c073891b0822 0x26274899906da) (w 0x2d2c606817b039d 0x1a614788bd0676 0x26004801b00f6 0x1ec00d8069030d))) (q (q (w 0xa8c21a8564821b 0x4de27784e903c2 0x73c138800d0549 0x246c05f810d026e) (w 0x39c03d801b00d2 0x2d2c12f400d962e 0x34590804b02ce 0x195c05f8b170012)) (q (w 0xba004c4e91332 0x30f41f083c70616 0x6a4003803e801b 0xb540c081ab0416) (w 0x56404783d31236 0x266400683b7075e 0x4e43fb400d8026 0xf9c3c7870b0fe6)))))) (q (q (q (q (q (w 0xbe05e86590ca2 0x246c4548b4b14a9 0xf3c1b8804d005e 0x341e882e900a2) (w 0x6c00484ef0026 0x34432b84e909da 0x2c5c073807b017e 0x2658b80e703ee)) (q (w 0xa62006c09d15f1 0x62c06182c107c2 0xc32186110142 0x2324277817b030a) (w 0x24528828f117a 0x9ea001c4e909da 0x1e7a00dc16b06ca 0x8b2017c78f000e))) (q (q (w 0x17e401780b30492 0x49c24a81ab0cca 0x234448d81cf015a 0x284000800500f2) (w 0x190c01b81eb04da 0x60c00d82a109de 0x13a427680130012 0x59403940018006)) (q (w 0x13b40098ba902c6 0x11c5d98064800b 0x1c44e404780da 0x4140b280bb15de) (w 0x6ac32c88df008e 0x246c24a802f0166 0x4c0048999000a 0x400184e909da)))) (q (q (q (w 0x11e48d81808003 0xee2025c2f913e9 0x1c3fb836f107a 0x91c1228a3680d3) (w 0xcbc45d891103be 0x24a453d83790b32 0x2144fa83e501aa 0xd9c036807500e2)) (q (w 0x1943ec87fd007e 0x204437d882b0e6a 0xbc03487db0ece 0x16f402688f70166) (w 0x196432888df0cca 0x196c45a865f0b56 0x13b4009804701b2 0x44cc80051236))) (q (q (w 0x209203cc4e90006 0x1e403dc7f5000e 0x26642768005008e 0x18a002c4e90006) (w 0x22ec48880a9048a 0x9fc53d8599065e 0x3540a682d91252 0x1d4038808513ea)) (q (w 0x1da440e888d0036 0x1943ec87fd06ce 0x1d9c40886fb0e6a 0x22d403d80690fb6) (w 0x170c46f86510b56 0x196432f865b0b7a 0xbc05980d90cca 0x4c00481b11236))))) (q (q (q (q (w 0xa427480031332 0x1427684ef0c86 0x402682db11ee 0xbc419182848037) (w 0x64c4ab80ab0092 0x13447b801b0572 0x1400084ef040e 0xc8c20a89268037)) (q (w 0x255c05580490226 0x9f2031c0090572 0x15ac069848b03c6 0xb4c53d8bc71626) (w 0x18c023406591ee 0x6c10386430052 0x44cc800509de 0x600184ed09d2))) (q (q (w 0x1c20181c100fd 0xb1419d800c8007 0x69c0bd81110dc2 0x1614786410026) (w 0x2272006c0ff11a5 0x70c0688003000a 0x13b431580e7119a 0x406f800901c6)) (q (w 0x360068000800b 0x2274292840306d1 0xd94089834500aa 0x1427481c9001a) (w 0x70c46681150c56 0x406880df01c6 0x2dc2000c00909da 0x33c05140058092)))) (q (q (q (w 0x23fa004c0bb01b6 0x1dd2006c119084a 0x6e3c28487000e 0x1e62023c3fd01dd) (w 0xd74080405585a2 0x7c3d787b10632 0xce0fa803280c7 0xf82034c47f0f3d)) (q (w 0x1c61da8415058e 0xd7c03b830100d5 0x39c3b588c90dc6 0xed41f084730002) (w 0x11dc0dc407180e2 0x20c1a9816f09d6 0x69c3cc8999002e 0xa3c00e81d1004a))) (q (q (w 0x4026876b14aa 0x1e2c3c98a7b081a 0x19942f2801f0f0e 0xff405e865911be) (w 0x5e00f8787007a 0x9600f803d0f0d 0x12d43cc8b8f0dc5 0x43b589af003a)) (q (w 0x7c3c38017004a 0x5b422581b8802f 0x13ac3cc879503ae 0x16ac1af835309ca) (w 0x1b442485e511be 0x196432f86e302de 0x164c0b181050cca 0x1dac57e83950792)))))))) (q (q (q (q (q (q (q (w 0x29ec000804d12d2 0x1e1c073878b0f26 0x3ac4c74025803e 0xc3c1d780cd039a) (w 0x1dc20484ff00d6 0x39c3b586e306be 0x1ca03ac01f0f0e 0x6fc1d781cd0396)) (q (w 0x1d4276816516e2 0xbc3cf80e7004a 0x7c3c3871d002e 0x9606e8958802f) (w 0xd441878a1b005e 0x1dc057865911be 0x1e1c3b586e306be 0xf740388001003e))) (q (q (w 0x5e00f8787002e 0x29c1478993135d 0x1e2c53d829d028e 0x100407740718f26) (w 0x402380710f1e 0x1c74034871d002e 0x5c0774069802e 0x5c02c871c80e3)) (q (w 0x943cf40598f3a 0x5c023806900b2 0x11e1638ada804b 0x5c429584710695) (w 0x6cc0068387093e 0x23f4338873b0f2a 0x18ec08c8687022e 0x125c3c48791057e)))) (q (q (q (w 0x342738054801b 0x3617a815f077a 0x1e5c02cc4e500a9 0x139c0d9400d801a) (w 0x1643cb8761093e 0xedc1c68939061e 0x12d4023800d05a6 0x101c202878f0296)) (q (w 0x1a1c3cf83fd0802 0x1e7408c847f01de 0x1e1c00b878b0f26 0x152006c71d004a) (w 0x5c23f879f003a 0x502006c00d0e3a 0xf6427289a9075e 0x10043c783fd001a))) (q (q (w 0x6cc0a940258e3a 0x45c33884e70f2a 0x3402980170f22 0x166c33e854f0f32) (w 0x101c3c4879106b6 0x1e6401284e5080a 0x3659e871d015e 0x5c006810b0cb1)) (q (w 0x1964057400d80e2 0x11e0f58090804b 0x300202ac6730231 0x47c10f801d04b2) (w 0x16606a83ea803b 0x1eb4034c0010079 0x2640fd4071803e 0x12d4048844d0b06))))) (q (q (q (q (w 0x11a44288ac70a4a 0x13943cc84eb0f2a 0x1e4c20680490932 0xff405e865d1086) (w 0x2640c940758f3a 0x1e60ae80c9035a 0x9ec5a681890071 0x3f412a824314aa)) (q (w 0x1e2c53d879d03e6 0x32406d817d0a4a 0x190c078879300f2 0x1241fa83fd12d2) (w 0xb544ba820a8073 0xff41878039025e 0xe602483f50156 0x1e4c03c8049124d))) (q (q (w 0x1cf41c8803880f7 0x25a453d8179036e 0x32406d80490f16 0x1e2042c79300f2) (w 0xe2048c79301ce 0x258c015846500ea 0x3f43c98193031a 0xae0248129010a)) (q (w 0xac39e81890411 0x1e406480db010a 0x1ec04881290f26 0xd7427287988057) (w 0xb5417586430202 0xc3c015804907a6 0x1cf201cc0bf016a 0xfd402d803901c2)))) (q (q (q (w 0x11a01cc049016a 0xa1c2df82650a4a 0x344073879f0f0e 0x22bc550871d03e2) (w 0x19942d783fd0092 0x1e2c3c98039167a 0x140c48a50808f 0xed420a807501ce)) (q (w 0xe402382c707ae 0xff425c878680b7 0x16c01c804707ae 0x11e01582bd0f32) (w 0x7c404b80e50e79 0x7fc22f8643095e 0xe40238179025e 0x29bc06b402b8056))) (q (q (w 0x16ac51084b708ce 0xe632d88b50cbe 0x284a023c29b005d 0x314468405b86fe) (w 0x1ee009816280eb 0x7c372835f015d 0x7b45418b20810b 0x13a45a988088123)) (q (w 0x1b5c404409787fa 0x121c0ca880509ca 0x2bd40aa8659012e 0x4c3c9809103ea) (w 0x4840918c0d0f56 0x22a445e83fd04fe 0x1b5c20487288123 0x48c09080910ed2)))))) (q (q (q (q (q (w 0xcac27b40979012 0x13b400080e700ea 0xa6c00387790fe2 0x1da40098793059e) (w 0x25c09181210122 0x48c57a80968123 0x24600980910242 0x1dc28481d10349)) (q (w 0xb3c16586ef06d6 0x4c3c984430882 0x48c09084e70a02 0x24604884e90ef2) (w 0x1e3c38e84010b59 0xb4a04bc7990dc6 0x24445740998122 0x2860488a7a813b))) (q (q (w 0x64a051c0910289 0x2440db40a98122 0x9e0488026816b 0x115203cc09100f1) (w 0x13a43b7812d00aa 0x139c3e382af0552 0x1c1405b803080ab 0x1dbc00087b90dce)) (q (w 0x15400f829b0f42 0x182018c4e70f8e 0x1f6438287210812 0xab400080690f72) (w 0x464319883680ab 0x1f3c14d82ab0552 0x1e8402a876f0062 0x20da02ac07f003e)))) (q (q (q (w 0xc43e782ab0552 0x1e22018c0550c6a 0x26a2018c0310026 0x9741fa4055882a) (w 0x237c0124091871a 0x4d43d8402586a2 0x1e1c38187b50f5a 0x100421b40c5803e)) (q (w 0x6a064c0ef02be 0x39c1c5401b808e 0x94c02681570036 0x1c02023c01309d2) (w 0x4c2066c6ff0536 0x4c274805309ce 0x6cc46e806a819f 0x1dc015879f0672))) (q (q (w 0x39c1af88bf0536 0x139c272801b04a6 0x3b428282a481ab 0x4c015800d158a) (w 0x14140c7856481af 0xa6c0da82a5135a 0x139c04880d501ae 0xd7c05786591202)) (q (w 0x39c0238b0f0b92 0x4c274801b04a6 0xa6c3ce4091819e 0x2c3c6068090819f) (w 0x4c2748253008e 0x1e1458c87828123 0x2c6438e40d58e36 0x35414d879d0f3e))))) (q (q (q (q (w 0xa9413f8a550376 0x94c023809103ce 0x14a06ac01309d2 0x139c2a6817d0262) (w 0xaf407380d501e2 0x2440f38a550036 0x4c274804704a6 0x14191806481af)) (q (w 0x35c09880530156 0xaf427380d501e2 0x255c1528b0f09ca 0x79c52a801b01ce) (w 0x13a402382530122 0x2c643ce40478026 0x26b4233827f0ada 0x10240e9820103fa))) (q (q (w 0x343cf871d00d6 0x39c14d807703ae 0x266412984d3008a 0x3600985c9008e) (w 0x29c035806d0af1 0x3414788c90602 0x266412980e7009a 0x4032c013008e)) (q (w 0x15ec4c089d680db 0x5cc0d04091896a 0x17c48881d90976 0x88411281ef1662) (w 0x1494286850f012a 0x22c13f80910b02 0x16ac197840d13d2 0x2842de88df1202)))) (q (q (q (w 0x199432c865f1122 0x1ea439f8787167a 0x1ec41ae80710e3e 0x65c3d787030dca) (w 0x3142768af5029a 0x13bc00f87a3008e 0x1340328bbf0026 0x64202fc03100da)) (q (w 0xe545c481cf009e 0x15ec2be81610b62 0x15ac07c81e10676 0x13b457a805f1336) (w 0x2efc277836d018a 0x1e8c0098065008e 0x13e036804d003e 0x13b43d780390109))) (q (q (w 0x134023801f0f62 0x4c02380c48073 0x13c3db84ef0072 0x9fc032806d003e) (w 0x13b405c865e8073 0x266438f840916a6 0x1ec401c82a503a2 0x13c3db804d008e)) (q (w 0xe6032806d003e 0x32c3d782f90081 0x92409a84eb00c6 0x1cfc3c387b5018a) (w 0x210c32c87031332 0x2d545cf8b530cba 0x4c01c80470f62 0x1c2020c031003e))))))) (q (q (q (q (q (q (w 0xcbc27788bb05b2 0xde42cc83cd0142 0xf9402c82d506e2 0x2d3c18c89f50042) (w 0x194402084ed0f5e 0x2945a9865911be 0x2d5438f8999173e 0x1cfc3d487a300fa)) (q (w 0x4c00f82530f62 0x860188039008e 0x13452a80670075 0x8414780130002) (w 0x232458e80a68063 0xa6c39b89eb01a2 0x23400b843908d6 0x1442db865116be))) (q (q (w 0x199432c82c303a2 0x103c52a85c908e6 0x974026828316a6 0x334591812507fa) (w 0xc427684eb013e 0x4c0108039051e 0x400d401786ba 0xee00080208063)) (q (w 0x11c01d801709a5 0x4c01c80210062 0x2ae42778070802f 0x94c0298703016e) (w 0x7c3c380470f62 0x8600b803d0026 0x4ea018c4ef04a5 0x11c3d882531572)))) (q (q (q (w 0x5c0298703016e 0xe6009801f0f0e 0x6fc03981cb0135 0xe403a80e716e2) (w 0xee27680170026 0x39c01d838b0019 0x3600980390042 0x76c35684ef0fe5)) (q (w 0x6c01780b3016e 0x14c0108999001a 0x360238013002e 0x2cc48d80b7020d) (w 0x1d45b84017805e 0x1843f9837101ce 0x1cac38680070812 0x1a416e86850f2a))) (q (q (w 0x13bc009800100a6 0x2bc4588142800f 0x39c03a8b7106e2 0x26640348007002e) (w 0x4c0008053008e 0x1e0a000c4ed09de 0x6741ef8007819e 0xf40268a5503a2)) (q (w 0x172402384d3001a 0x5e0098001024a 0x1ac0298371029d 0x11414d80770056) (w 0x49400b801b01ce 0x26642e484d3001a 0x5e0008013008e 0x12742e881330371))))) (q (q (q (q (w 0x13ac23d87970cf2 0x94044808d006a 0x75c5c780830a32 0x334269876b00ee) (w 0x179400b84470b92 0x266405786650b6e 0x6e0098001008e 0x68c02680870549)) (q (w 0x34023803d051e 0x6a010c0170026 0x153c01080450536 0xf200dc001008e) (w 0xee43c7879f0056 0x75c2758797064a 0x134c006829b00ee 0x196446f80170b92))) (q (q (w 0x1c333865f0b56 0x402389990036 0x13ac04740218026 0x181c29280450026) (w 0x197442180210ed6 0x5c00d80070cce 0x4c00080cd1332 0x4c0188001808e)) (q (w 0x2dc4cc86ac800f 0x190c03c80530e06 0x1eb43c3800d008e 0x4009807d000e) (w 0x4c12984ed003e 0x2a0c04040078002 0x314061865702ee 0x1e8c129804709de)))) (q (q (q (w 0x4003800d003e 0x1e0f480018026 0x43a006c00100fd 0x408540178002) (w 0x7e000815e8037 0x1bd2010c0010205 0x322012c001040a 0x40de402f8002)) (q (w 0xd600080ee8063 0x52201cc001022d 0x4243403b8002 0x11600081688083) (w 0x11fa023c0010301 0x40fb404d8002 0x1460008204809f 0xd2000c0010125))) (q (q (w 0x37c0b5405987fa 0x186147806e80bf 0x1bcc07a80450de1 0xa60148078808b) (w 0x16608880591149 0xda031c95705e1 0xf4a01bc1150226 0x262032c3d103ca)) (q (w 0x2d42033c8d312ce 0x144379406380c6 0x1ae1fe804680d3 0x3040e284810139) (w 0x1e3c01d879480db 0x1c64cc801e80df 0x88a01ac91b0069 0x1bc01c80b71156)))))) (q (q (q (q (q (w 0x1be13f81748073 0x2d2036c0a300d9 0x1ce16382c907ae 0x1d60578547086d) (w 0x1e3a035c99900d5 0x4b401840438086 0x1b74395807703ae 0x3cc0ca40318e5e)) (q (w 0x1c2019c0410066 0x16c3fe407789ca 0x144372405b8e2a 0x14602886dc80fb) (w 0x1a40fa84e90065 0x1f40068891017a 0xce03b807100a2 0x161c068806f02a1))) (q (q (w 0x50c1b884c907ea 0x7c0278079027a 0x2f41fe807d0066 0x4c006864d1122) (w 0x1c403b864300d2 0x7e03884e7000e 0x852019c4e90081 0x6c407440418362)) (q (w 0x1460d88060809f 0x1b8c1af81af0f0d 0x1e7a00fc013003e 0x39c00f40438086) (w 0x1be071801e80c3 0x7a03bc0df003d 0x233400f4079851e 0x1fe540801e80fb)))) (q (q (q (w 0x7a040c9af003d 0x294400f407b80f6 0x2165a2801e8107 0x7a043ca55003d) (w 0xd1400f40898722 0x2360e1801e8117 0x7a047c1c9003d 0x286c00f409192b2)) (q (w 0x106020801e8127 0x7a027c04f003d 0xa0c00f402d805a 0x26e33f801e812b) (w 0x7a04ec163003d 0x232400f409f981a 0xf601e801e8143 0x7a028c051003d))) (q (q (w 0x17c00f40098012 0x7e031801e80bf 0x1240148203006d 0x153409482968053) (w 0xa60be80490052 0x1f201bcbd70085 0xe068808d0006 0x19640198999015d)) (q (w 0x2664023401b8036 0x44404e40339236 0x18e17580648087 0x14cc02180bb0209) (w 0x16a016c02d0036 0x2244326803700ea 0x444e403780a6 0x1dc037808d011e))))) (q (q (q (q (w 0x1c3401d870a8003 0x18403140398072 0xb201dc0bf00ee 0xf4003402d8026) (w 0x282016c02d00b7 0x24a031c013014e 0x1ec021805d00d6 0x10e03180350026)) (q (w 0x6c028c0a700a1 0xb402180070026 0x2ec29981048087 0x4600d80430022) (w 0x13c01b84e70071 0xf4029800d0086 0x4c00d802d0022 0x2c03180068023))) (q (q (w 0x1394034400b8022 0x22c3b480010006 0x44c088811b023a 0x6005807700de) (w 0x224404b802f0061 0x4c00b85e5001a 0xec03084e50036 0xca001c00b0002)) (q (w 0x14407b401189ca 0xd7c02240178026 0x246c023806505aa 0xec05f8003002e) (w 0x18403b80130036 0xd2000c0010016 0x2c0308001007a 0x7a001c06d0003)))) (q (q (q (w 0x2a404480bf00b2 0x2603080490012 0x184024896900a9 0x2140c480048017) (w 0x2b4033400580c2 0x13540f580d30042 0x4242c385850082 0x5e000801b003a)) (q (w 0x40cc80030045 0x1244b480268007 0xf4a00ec00100e6 0x46c17480ff01a6) (w 0x27c04c80830116 0x1fc26784ab018e 0x17c2c380950122 0x400480790046))) (q (q (w 0x2600080090022 0x1e4001401180b6 0x76030801c8007 0x1bb200fc03f0751) (w 0x7540eb80b10096 0x56c02b82190336 0x12dc4ae81f90772 0x16ac45a8999003e)) (q (w 0x197c32d88df0d32 0x6c03480bd0cb2 0x139c01284470a9e 0x16c001801d1236) (w 0x5f457c40038022 0x7609580790186 0x4ac01a80010015 0xc0008643003a))))))))) (q (q (q (w 0x1c2001c05b0022 0x1e4014400b89ce 0x160098001000a 0x5c2818243010d) (w 0x8c00380790102 0x2c3218071000a 0x16c00080110006 0xc640bf86e28007)) (q (w 0xac3c784010036 0x1a400980010e3a 0x1e7a000c0030012 0x1c74000803d009a) (w 0x3c000c0130006 0x1615a80008007 0x2003c0150001 0xacc00040098032))) (q (w 0x26c07d80bc8003 0xc003800d1122 0x80050012 0x0) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z885 := (m.upC 17 0 [16, 19] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1856 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1862 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2071 := (m.upC 40 0 [41, 44, 8] (by decide))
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
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2975 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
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
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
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
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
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
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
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
  intro h39 h44 h48 h55 h59 h61 h79 h80 h90 h95 h96 h112 h119 h123 h125 h128
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u78 := (R u96 (R u80 (R u79 Z806 79) 80) 96)
  have u76 := (R u96 (R u80 (R u79 Z809 79) 80) 96)
  have u72 := (R u96 (R u80 (R u79 Z811 79) 80) 96)
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u48 (R u39 Z2390 39) 48) 63)
  have good : Claims4 f s2576655 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4142,(R u1 Z8 1),(R u1 Z8 1)⟩,Z1277,(R u48 Z2333 48),Z3593⟩,⟨Z356,Z1506,Z2681,Z3801⟩,⟨(R u80 (R u79 Z752 79) 80),(R u98 Z1827 98),(R u119 Z2886 119),(R Z3923 u76 76)⟩,⟨Z1057,Z2077,(R (R Z3224 u125 125) u128 128),Z4031⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4159,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1342,(R u48 (R (R Z2461 u16 16) u44 44) 48),Z3656⟩,⟨(R u65 Z452 65),(R u96 (R u80 Z1646 80) 96),(R (R Z2722 u55 55) u61 61),Z3835⟩,⟨(R u82 Z909 82),Z1886,(R Z2962 u123 123),(R Z3947 u78 78)⟩,⟨Z1100,Z2117,Z3323,Z4051⟩⟩,⟨⟨(R u1 Z205 1),(R (R Z1393 u95 95) u123 123),(R u98 (R u82 Z2583 82) 98),Z3708⟩,⟨(R u79 Z557 79),(R u98 Z1730 98),Z2767,Z3866⟩,⟨Z962,(R u98 Z1937 98),Z2994,Z3986⟩,⟨Z1156,(R (R (R Z2193 u44 44) u47 47) u59 59),Z3456,Z4088⟩⟩,⟨⟨Z247,Z1459,(R u119 Z2633 119),Z3762⟩,⟨(R u79 Z657 79),(R u39 Z1765 39),Z2804,(R Z3900 u72 72)⟩,⟨(R u82 Z1000 82),(R u39 Z2021 39),Z3117,Z4012⟩,⟨(R u96 Z1213 96),(R (R Z2275 u76 76) u112 112),Z3540,Z4117⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4146,(R u65 Z24 65),(R u65 Z24 65)⟩,(R Z1285 u90 90),(R u48 Z2345 48),Z3606⟩,⟨(R Z378 u16 16),Z1519,Z2691,Z3808⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1839 98),(R Z2911 u128 128),(R Z3929 u76 76)⟩,⟨Z1069,Z2088,(R u63 Z3236 63),Z4036⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4163,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1363 u59 59),Z2512,Z3672⟩,⟨Z472,(R u34 (R u1 Z1663 1) 34),(R u119 Z2729 119),Z3841⟩,⟨Z922,(R Z1900 u103 103),Z2968,(R Z3954 u78 78)⟩,⟨(R u82 Z1113 82),(R u34 Z2134 34),Z3333,Z4057⟩⟩,⟨⟨(R u1 Z213 1),Z1404,Z2598,Z3719⟩,⟨(R (R Z587 u16 16) u44 44),(R u98 Z1736 98),Z2781,Z3875⟩,⟨Z967,Z1955,(R Z3015 u90 90),Z3996⟩,⟨(R u119 Z1168 119),Z2200,Z3491,Z4092⟩⟩,⟨⟨(R (R (R Z294 u66 66) u72 72) u78 78),(R Z1472 u61 61),Z2652,Z3773⟩,⟨Z663,Z1781,(R u127 (R u119 Z2841 119) 127),(R Z3905 u72 72)⟩,⟨(R u82 Z1010 82),(R u48 Z2031 48),(R Z3121 u123 123),Z4016⟩,⟨(R Z1231 u72 72),(R (R Z2300 u47 47) u61 61),Z3553,Z4121⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4151,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z1297 18),(R (R Z2378 u78 78) u112 112),Z3620⟩,⟨(R u1 Z421 1),Z1535,Z2696,Z3817⟩,⟨(R u82 (R u65 Z862 65) 82),(R u39 Z1854 39),(R (R Z2935 u59 59) u61 61),(R Z3936 u76 76)⟩,⟨Z1074,Z2096,(R u63 (R u48 Z3267 48) 63),Z4042⟩⟩,⟨⟨⟨Z141,Z4167,Z141,Z141⟩,(R Z1367 u59 59),Z2538,Z3683⟩,⟨Z516,(R u98 (R u65 Z1689 65) 98),(R u119 Z2739 119),Z3849⟩,⟨Z938,(R u34 Z1910 34),Z2975,(R Z3958 u78 78)⟩,⟨Z1129,(R u98 Z2148 98),Z3341,Z4061⟩⟩,⟨⟨(R u65 Z227 65),(R u96 Z1425 96),(R (R Z2616 u55 55) u59 59),Z3733⟩,⟨Z618,(R u98 Z1742 98),Z2788,Z3882⟩,⟨(R u18 Z972 18),(R (R (R u39 Z1982 39) u47 47) u55 55),Z3086,Z4003⟩,⟨Z1182,(R (R Z2221 u111 111) u123 123),Z3498,Z4096⟩⟩,⟨⟨(R u39 Z304 39),Z1481,Z2656,Z3787⟩,⟨Z679,(R Z1795 u103 103),(R u119 (R Z2855 u103 103) 119),(R Z3912 u72 72)⟩,⟨Z1032,Z2064,(R Z3198 u61 61),Z4021⟩,⟨Z1242,Z2311,Z3574,Z4126⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4155,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u18 Z1306 18),(R u48 (R (R (R Z2457 u16 16) u44 44) u47 47) 48),Z3641⟩,⟨(R u65 Z446 65),(R u63 Z1568 63),Z2706,Z3829⟩,⟨(R u18 (R Z900 u2 2) 18),(R u39 Z1866 39),Z2958,(R Z3942 u78 78)⟩,⟨(R u18 Z1081 18),Z2111,Z3317,Z4046⟩⟩,⟨⟨(R (R (R Z188 u66 66) u72 72) u76 76),(R Z1388 u95 95),(R u34 (R u18 Z2557 18) 34),Z3697⟩,⟨(R u79 Z550 79),(R u34 Z1719 34),Z2756,Z3860⟩,⟨Z951,(R u34 Z1924 34),Z2989,Z3982⟩,⟨(R Z1152 u55 55),(R u98 Z2158 98),Z3434,Z4081⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1444 u76 76) u90 90),Z2623,Z3758⟩,⟨Z627,(R u39 Z1752 39),Z2799,Z3886⟩,⟨(R u18 Z985 18),(R u39 Z2014 39),(R (R Z3096 u44 44) u59 59),Z4007⟩,⟨Z1198,(R Z2270 u112 112),Z3533,Z4101⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z1496 u95 95) u125 125),Z2666,Z3793⟩,⟨(R Z694 u16 16),(R u34 Z1802 34),(R Z2880 u55 55),(R Z3916 u72 72)⟩,⟨Z1044,Z2070,Z3220,Z4027⟩,⟨Z1254,(R Z2327 u125 125),Z3579,Z4130⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4143,(R u1 Z10 1),(R u1 Z10 1)⟩,Z1280,Z2339,Z3594⟩,⟨Z359,Z1507,Z2682,Z3803⟩,⟨(R u80 (R u79 Z755 79) 80),(R u98 Z1828 98),(R u119 Z2889 119),(R Z3924 u76 76)⟩,⟨Z1058,Z2080,(R (R Z3225 u125 125) u128 128),Z4032⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4160,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1346,Z2488,Z3661⟩,⟨Z455,(R u96 (R u80 Z1649 80) 96),(R (R Z2724 u55 55) u61 61),Z3837⟩,⟨(R u82 Z912 82),Z1887,(R (R Z2964 u123 123) u125 125),(R Z3948 u78 78)⟩,⟨(R u82 Z1103 82),(R u34 Z2122 34),Z3325,Z4052⟩⟩,⟨⟨(R u1 Z206 1),Z1394,(R u98 (R u82 Z2586 82) 98),Z3710⟩,⟨Z558,(R u98 Z1731 98),Z2768,Z3868⟩,⟨Z963,(R u98 Z1942 98),Z2997,Z3991⟩,⟨Z1158,(R (R (R Z2195 u44 44) u47 47) u59 59),Z3458,Z4089⟩⟩,⟨⟨Z249,(R Z1469 u61 61),(R u119 Z2639 119),Z3763⟩,⟨(R u79 Z658 79),Z1766,Z2805,(R Z3901 u72 72)⟩,⟨(R u82 Z1007 82),(R u48 Z2025 48),(R (R Z3118 u123 123) u128 128),Z4013⟩,⟨(R u96 Z1217 96),Z2276,Z3542,Z4118⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4148,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1286 u90 90),Z2361,Z3608⟩,⟨(R Z379 u16 16),Z1520,Z2693,Z3809⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1840 98),Z2912,(R Z3930 u76 76)⟩,⟨Z1070,Z2089,(R u63 (R (R (R (R Z3247 u47 47) u55 55) u59 59) u61 61) 63),Z4037⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4164,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1364 u59 59),Z2513,Z3675⟩,⟨(R (R (R (R Z511 u66 66) u76 76) u78 78) u90 90),(R u34 (R u1 Z1666 1) 34),(R u119 Z2730 119),Z3842⟩,⟨Z934,(R Z1901 u103 103),Z2969,(R Z3955 u78 78)⟩,⟨(R u82 Z1115 82),(R u34 Z2137 34),Z3335,Z4058⟩⟩,⟨⟨(R u65 Z221 65),Z1410,Z2604,Z3721⟩,⟨(R (R Z588 u16 16) u44 44),(R u98 Z1737 98),Z2782,Z3878⟩,⟨Z969,(R u39 Z1959 39),(R Z3016 u90 90),Z3997⟩,⟨(R u119 Z1171 119),Z2205,Z3493,Z4093⟩⟩,⟨⟨(R (R (R Z295 u66 66) u72 72) u78 78),(R Z1473 u61 61),Z2653,Z3774⟩,⟨Z664,Z1792,(R u127 (R u119 Z2843 119) 127),(R Z3907 u72 72)⟩,⟨(R u82 Z1011 82),(R (R (R Z2059 u72 72) u103 103) u112 112),(R (R Z3122 u123 123) u128 128),Z4017⟩,⟨Z1235,(R (R Z2302 u47 47) u61 61),Z3560,Z4122⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4152,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z1299 18),(R (R Z2379 u78 78) u112 112),Z3632⟩,⟨(R u1 Z424 1),(R u96 Z1541 96),Z2697,Z3823⟩,⟨(R u82 (R u65 Z864 65) 82),(R u39 Z1855 39),(R (R Z2938 u59 59) u61 61),(R Z3938 u76 76)⟩,⟨Z1075,Z2102,(R u63 Z3269 63),Z4043⟩⟩,⟨⟨Z146,Z1369,Z2539,Z3684⟩,⟨Z520,(R u98 (R u65 Z1692 65) 98),(R Z2751 u125 125),Z3854⟩,⟨Z941,(R u34 Z1911 34),Z2977,(R Z3959 u78 78)⟩,⟨Z1132,(R u98 Z2151 98),Z3392,Z4062⟩⟩,⟨⟨(R u65 Z231 65),(R u96 Z1427 96),(R (R Z2619 u55 55) u59 59),Z3735⟩,⟨Z624,(R u98 (R Z1745 u66 66) 98),Z2789,Z3883⟩,⟨(R u18 Z974 18),(R (R (R u39 Z1983 39) u47 47) u55 55),(R (R Z3092 u44 44) u59 59),Z4004⟩,⟨Z1188,(R (R Z2222 u111 111) u123 123),Z3500,Z4098⟩⟩,⟨⟨Z306,Z1490,Z2657,Z3789⟩,⟨Z681,(R Z1798 u103 103),Z2859,(R Z3913 u72 72)⟩,⟨Z1033,Z2065,(R Z3199 u61 61),Z4023⟩,⟨Z1247,(R (R Z2323 u111 111) u125 125),Z3575,Z4127⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4156,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u18 Z1308 18),(R u48 (R (R (R Z2458 u16 16) u44 44) u47 47) 48),Z3644⟩,⟨(R u65 Z447 65),(R u63 Z1571 63),Z2707,Z3830⟩,⟨(R u82 Z901 82),(R u39 Z1867 39),(R (R Z2959 u123 123) u125 125),(R Z3943 u78 78)⟩,⟨(R u18 Z1087 18),Z2112,Z3318,Z4047⟩⟩,⟨⟨(R (R (R Z189 u66 66) u72 72) u76 76),(R (R Z1389 u95 95) u123 123),(R u34 (R u18 Z2560 18) 34),Z3703⟩,⟨(R u79 Z551 79),(R u34 Z1720 34),Z2757,Z3861⟩,⟨Z952,Z1929,Z2990,Z3983⟩,⟨(R Z1153 u55 55),(R u98 Z2160 98),Z3437,Z4082⟩⟩,⟨⟨(R u65 Z238 65),Z1447,(R u119 Z2626 119),Z3759⟩,⟨Z628,Z1754,Z2800,(R (R Z3895 u72 72) u76 76)⟩,⟨(R u18 Z986 18),(R u48 (R u39 Z2016 39) 48),Z3111,Z4008⟩,⟨Z1201,(R (R Z2271 u76 76) u112 112),Z3536,Z4102⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z1497 u95 95) u125 125),Z2671,Z3794⟩,⟨(R Z695 u16 16),(R u34 Z1815 34),(R Z2881 u55 55),(R Z3917 u72 72)⟩,⟨Z1051,Z2071,Z3221,Z4028⟩,⟨Z1256,(R (R Z2328 u111 111) u125 125),Z3582,Z4131⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4144,(R u1 Z11 1),(R u1 Z11 1)⟩,(R Z1282 u90 90),(R u48 Z2342 48),Z3595⟩,⟨Z365,Z1509,Z2683,Z3805⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R u98 Z1836 98),(R u119 Z2892 119),(R Z3926 u76 76)⟩,⟨Z1063,Z2083,(R (R Z3226 u125 125) u128 128),Z4033⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4161,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1353,Z2499,Z3668⟩,⟨Z460,(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R Z2726 u55 55) u61 61),Z3839⟩,⟨(R (R u82 (R Z916 u66 66) 82) u90 90),Z1888,Z2965,(R Z3950 u78 78)⟩,⟨(R u82 Z1107 82),(R u34 Z2125 34),Z3327,Z4054⟩⟩,⟨⟨(R u1 Z207 1),Z1397,(R u98 (R u82 Z2587 82) 98),Z3716⟩,⟨(R Z562 u76 76),(R u98 Z1732 98),Z2773,Z3873⟩,⟨Z965,(R u98 Z1944 98),Z3003,Z3992⟩,⟨(R u119 Z1159 119),(R (R Z2196 u47 47) u59 59),Z3488,Z4090⟩⟩,⟨⟨Z261,(R Z1470 u61 61),(R Z2644 u123 123),Z3764⟩,⟨(R u79 Z659 79),Z1770,(R u127 (R u119 Z2834 119) 127),(R Z3902 u72 72)⟩,⟨(R u82 Z1008 82),(R u48 Z2028 48),(R (R Z3119 u123 123) u128 128),Z4014⟩,⟨(R u96 Z1223 96),(R (R Z2297 u47 47) u61 61),Z3543,Z4119⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4149,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z1290 18),Z2363,Z3610⟩,⟨Z406,(R u96 Z1528 96),Z2694,Z3810⟩,⟨(R u18 (R u1 Z840 1) 18),Z1850,(R (R Z2933 u59 59) u61 61),(R Z3934 u76 76)⟩,⟨Z1071,Z2091,(R u63 Z3265 63),Z4039⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4165,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1365 u59 59),Z2525,Z3680⟩,⟨Z512,(R u34 (R u1 Z1668 1) 34),Z2736,Z3847⟩,⟨Z935,(R Z1904 u103 103),Z2971,(R Z3956 u78 78)⟩,⟨(R u82 Z1120 82),(R Z2140 u44 44),Z3337,Z4059⟩⟩,⟨⟨(R u65 Z225 65),Z1414,Z2610,Z3722⟩,⟨(R (R Z590 u16 16) u44 44),(R u98 Z1739 98),Z2783,Z3880⟩,⟨Z970,(R u39 Z1971 39),(R Z3017 u90 90),Z3998⟩,⟨(R u119 Z1174 119),(R (R Z2217 u111 111) u123 123),Z3495,Z4094⟩⟩,⟨⟨Z300,Z1478,Z2654,Z3784⟩,⟨(R Z669 u78 78),(R Z1793 u103 103),(R u127 (R u119 Z2847 119) 127),(R Z3908 u72 72)⟩,⟨Z1021,(R (R (R Z2061 u72 72) u103 103) u112 112),(R Z3123 u128 128),Z4018⟩,⟨Z1236,Z2307,Z3566,Z4123⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4153,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u18 Z1302 18),(R (R Z2381 u78 78) u112 112),Z3637⟩,⟨(R u1 Z426 1),(R (R Z1551 u78 78) u90 90),Z2699,Z3826⟩,⟨(R u82 (R u65 Z866 65) 82),(R u39 Z1856 39),Z2947,(R Z3939 u76 76)⟩,⟨Z1076,Z2103,(R u63 (R u48 Z3270 48) 63),Z4044⟩⟩,⟨⟨Z158,Z1370,Z2541,Z3686⟩,⟨Z521,(R u98 (R u65 Z1694 65) 98),Z2753,Z3858⟩,⟨Z948,(R u34 Z1916 34),Z2978,(R Z3960 u78 78)⟩,⟨Z1137,(R u98 Z2154 98),Z3397,Z4063⟩⟩,⟨⟨(R u65 Z232 65),Z1429,(R (R Z2620 u55 55) u59 59),Z3739⟩,⟨Z625,Z1746,Z2793,Z3884⟩,⟨(R u18 Z981 18),(R (R (R u39 Z1984 39) u47 47) u55 55),(R Z3093 u59 59),Z4005⟩,⟨Z1189,Z2252,Z3517,Z4099⟩⟩,⟨⟨(R u39 Z307 39),(R Z1494 u95 95),Z2664,Z3791⟩,⟨(R Z692 u16 16),Z1799,Z2872,(R Z3914 u72 72)⟩,⟨Z1038,Z2067,(R Z3200 u61 61),Z4024⟩,⟨Z1248,(R (R Z2325 u111 111) u125 125),Z3577,Z4128⟩⟩⟩,⟨⟨⟨⟨Z88,Z4157,Z88,Z88⟩,Z1311,(R u48 (R (R Z2459 u16 16) u47 47) 48),Z3651⟩,⟨(R u65 Z449 65),(R (R Z1574 u15 15) u32 32),Z2710,Z3831⟩,⟨(R u82 Z902 82),(R u39 Z1868 39),(R (R Z2960 u123 123) u125 125),(R Z3944 u78 78)⟩,⟨(R u18 Z1089 18),Z2114,Z3319,Z4048⟩⟩,⟨⟨(R (R (R Z193 u66 66) u72 72) u76 76),(R (R Z1390 u95 95) u123 123),(R u34 (R u18 Z2561 18) 34),Z3704⟩,⟨(R u79 Z555 79),(R u34 Z1723 34),Z2761,Z3862⟩,⟨Z960,(R u98 Z1932 98),Z2991,Z3984⟩,⟨(R Z1154 u55 55),Z2170,Z3439,Z4083⟩⟩,⟨⟨(R u65 Z239 65),Z1449,(R u119 Z2627 119),Z3760⟩,⟨(R Z639 u15 15),(R u39 Z1763 39),Z2801,(R (R Z3896 u72 72) u78 78)⟩,⟨(R u82 Z997 82),(R u48 (R u39 Z2019 39) 48),Z3112,Z4009⟩,⟨(R Z1203 u32 32),(R (R Z2272 u76 76) u112 112),Z3538,Z4114⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z1499 u95 95) u125 125),Z2673,Z3799⟩,⟨(R Z697 u16 16),(R Z1824 u44 44),(R Z2883 u55 55),(R (R Z3918 u76 76) u78 78)⟩,⟨Z1052,Z2074,Z3222,Z4029⟩,⟨Z1273,Z2329,Z3589,Z4132⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4145,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R Z1283 u90 90),(R u48 Z2344 48),Z3596⟩,⟨(R Z377 u16 16),Z1510,Z2690,Z3806⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1837 98),Z2897,(R Z3927 u76 76)⟩,⟨Z1064,Z2086,(R (R Z3227 u125 125) u128 128),Z4034⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4162,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1358,Z2511,Z3670⟩,⟨Z471,Z1659,(R u119 Z2727 119),Z3840⟩,⟨Z917,Z1898,Z2966,(R Z3951 u78 78)⟩,⟨(R u82 Z1109 82),(R u34 Z2126 34),Z3328,Z4055⟩⟩,⟨⟨(R u1 Z212 1),Z1402,Z2594,Z3718⟩,⟨Z568,(R u98 Z1735 98),Z2778,Z3874⟩,⟨Z966,(R u98 Z1948 98),(R Z3013 u90 90),Z3995⟩,⟨(R u119 Z1162 119),Z2198,Z3489,Z4091⟩⟩,⟨⟨Z262,(R Z1471 u61 61),Z2647,Z3765⟩,⟨(R u79 Z660 79),Z1780,(R u127 (R u119 Z2837 119) 127),(R Z3904 u72 72)⟩,⟨(R u82 Z1009 82),(R u48 Z2029 48),(R (R Z3120 u123 123) u128 128),Z4015⟩,⟨(R u96 Z1226 96),(R (R Z2299 u47 47) u61 61),Z3546,Z4120⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4150,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u18 Z1293 18),(R (R Z2377 u78 78) u112 112),Z3613⟩,⟨(R u1 Z417 1),(R u96 Z1530 96),Z2695,Z3813⟩,⟨(R u82 (R u65 Z859 65) 82),Z1852,(R (R Z2934 u59 59) u61 61),(R Z3935 u76 76)⟩,⟨Z1072,Z2093,(R u63 Z3266 63),Z4040⟩⟩,⟨⟨⟨Z139,Z4166,Z139,Z139⟩,(R Z1366 u59 59),Z2537,Z3682⟩,⟨Z515,(R u34 (R u1 Z1669 1) 34),(R u119 Z2738 119),Z3848⟩,⟨Z937,Z1905,Z2972,(R Z3957 u78 78)⟩,⟨Z1126,(R u98 Z2145 98),Z3339,Z4060⟩⟩,⟨⟨(R u65 Z226 65),(R Z1415 u32 32),(R (R Z2615 u55 55) u59 59),Z3724⟩,⟨(R (R Z591 u16 16) u44 44),(R u98 Z1740 98),Z2787,Z3881⟩,⟨(R u18 Z971 18),(R (R (R u39 Z1979 39) u47 47) u55 55),Z3071,Z4002⟩,⟨(R Z1176 u95 95),(R (R Z2219 u111 111) u123 123),Z3496,Z4095⟩⟩,⟨⟨Z303,Z1479,Z2655,Z3786⟩,⟨Z677,(R Z1794 u103 103),(R u127 (R u119 Z2850 119) 127),(R Z3911 u72 72)⟩,⟨Z1023,(R (R (R Z2062 u72 72) u103 103) u112 112),Z3177,Z4020⟩,⟨Z1239,Z2309,Z3569,Z4125⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4154,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 Z1303 18),(R u48 (R (R Z2456 u44 44) u47 47) 48),Z3639⟩,⟨(R u65 Z443 65),(R u63 Z1566 63),Z2700,Z3828⟩,⟨(R u18 Z885 18),Z1862,Z2948,(R Z3941 u78 78)⟩,⟨(R u18 Z1077 18),Z2106,(R u63 (R u48 Z3272 48) 63),Z4045⟩⟩,⟨⟨Z159,Z1381,(R u34 (R u18 Z2551 18) 34),Z3688⟩,⟨Z522,(R u98 (R u65 Z1695 65) 98),Z2755,Z3859⟩,⟨Z949,(R u34 Z1922 34),Z2984,Z3981⟩,⟨(R Z1151 u55 55),(R u98 Z2157 98),Z3399,Z4064⟩⟩,⟨⟨(R u65 Z233 65),(R u96 Z1438 96),(R u119 Z2621 119),Z3756⟩,⟨Z626,(R u39 Z1751 39),Z2794,Z3885⟩,⟨(R u18 Z983 18),Z2011,(R (R Z3094 u44 44) u59 59),Z4006⟩,⟨Z1192,Z2257,Z3524,Z4100⟩⟩,⟨⟨(R u39 Z310 39),(R (R Z1495 u95 95) u125 125),Z2665,Z3792⟩,⟨(R Z693 u16 16),(R u34 Z1800 34),Z2878,(R Z3915 u72 72)⟩,⟨Z1043,Z2068,(R Z3201 u61 61),Z4026⟩,⟨Z1251,(R (R Z2326 u111 111) u125 125),Z3578,Z4129⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4158,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1341,(R u48 (R (R (R Z2460 u16 16) u44 44) u47 47) 48),Z3654⟩,⟨(R u65 Z450 65),(R u96 (R u80 Z1644 80) 96),(R (R Z2721 u55 55) u61 61),Z3833⟩,⟨(R u82 Z906 82),Z1877,(R (R Z2961 u123 123) u125 125),(R Z3945 u78 78)⟩,⟨(R u18 Z1094 18),Z2115,Z3321,Z4049⟩⟩,⟨⟨Z194,(R (R Z1392 u95 95) u123 123),(R u98 (R u82 Z2577 82) 98),Z3706⟩,⟨(R u79 Z556 79),(R u34 (R Z1729 u2 2) 34),Z2762,Z3863⟩,⟨Z961,(R u98 Z1936 98),Z2992,Z3985⟩,⟨(R Z1155 u55 55),(R (R (R Z2191 u44 44) u47 47) u59 59),Z3445,Z4084⟩⟩,⟨⟨Z244,Z1450,(R u119 Z2632 119),Z3761⟩,⟨(R u79 Z656 79),(R u39 Z1764 39),Z2802,(R Z3899 u72 72)⟩,⟨(R u82 Z998 82),(R u48 (R u39 Z2020 39) 48),Z3113,Z4010⟩,⟨(R u96 Z1210 96),(R (R Z2274 u76 76) u112 112),Z3539,Z4116⟩⟩,⟨⟨Z354,Z1500,Z2678,Z3800⟩,⟨(R u80 (R u79 Z751 79) 80),(R u98 Z1826 98),(R Z2884 u55 55),(R Z3922 u76 76)⟩,⟨Z1053,Z2076,Z3223,Z4030⟩,⟨Z1274,(R u48 Z2332 48),Z3591,Z4141⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
