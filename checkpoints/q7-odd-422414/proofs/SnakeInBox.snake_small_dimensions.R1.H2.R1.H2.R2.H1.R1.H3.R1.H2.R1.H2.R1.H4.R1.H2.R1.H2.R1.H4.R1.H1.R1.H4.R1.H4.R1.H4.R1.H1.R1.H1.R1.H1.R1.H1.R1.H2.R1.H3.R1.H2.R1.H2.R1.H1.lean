import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def s2575367 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 3825541145) (lf 12986944728738600517664) (lf 3482023)) (node (lf 118759605084296) (lf 127008023060679) (lf 59930565173323) (lf 136349643374616)) (node (lf 7046766631) (lf 132505178546321) (lf 2039929) (lf 123157516910646)) (node (lf 3288670225) (lf 123709622509781) (lf 3522863) (lf 15705350250))) (node (node (lf 9740205152083657170950) (lf 172627285393450) (lf 8929260084949279064226) (lf 3187075)) (node (lf 990895282651824268) (lf 14027399305) (lf 7584194637) (lf 133051376877596)) (node (lf 32438747488267) (lf 133605361377491) (lf 1990891) (lf 128655343566906)) (node (lf 92487031301390908245950482) (lf 9150593986187843240136) (lf 3473729) (lf 136355683172466))) (node (node (lf 14026940553) (lf 4094107697) (lf 1612345848116297766) (lf 10939924496)) (node (lf 1859747) (lf 5436448781) (lf 132507057856721) (lf 1876003)) (node (lf 7315234859) (lf 14832836821) (lf 3162371) (lf 16107044931)) (node (lf 7852204085) (lf 53332555817037) (lf 3293523) (lf 7852204085))) (node (node (lf 954862087519248530) (lf 11953940565911115726914) (lf 66528037642313) (lf 10200834072)) (node (lf 30239724199943) (lf 7583965261) (lf 16309313715) (lf 13087653934)) (node (lf 1360113478899417126) (lf 14430126278) (lf 3293473) (lf 14630559834)) (node (lf 1396146124410372118) (lf 1008927827197329612) (lf 3342691) (lf 1396146124410372118)))) (node (node (node (lf 1335443) (lf 136901614297269) (lf 123709823844560) (lf 3506547)) (node (lf 1794205) (lf 1646665) (lf 1630362445917470762) (lf 100066027552796)) (node (lf 11879653543) (lf 1728595) (lf 66527500640313) (lf 128655075131446)) (node (lf 132503030849705) (lf 136904298930391) (lf 3359031) (lf 16242221170))) (node (node (lf 900812294652502150) (lf 4094124085) (lf 860261) (lf 3416479)) (node (lf 2214797329) (lf 6107537483) (lf 132507057873069) (lf 12214255651)) (node (lf 90068884478223274941366282) (lf 8929206032956583854226) (lf 1925307) (lf 14362001475)) (node (lf 133602945179827) (lf 52233044189267) (lf 3178821) (lf 133602945179827))) (node (node (lf 3422724115) (lf 175925887434800) (lf 128108608413863) (lf 13087408144)) (node (lf 1417379) (lf 14832771277) (lf 132506990543024) (lf 15436374118)) (node (lf 7315365933) (lf 14832803989) (lf 3449251) (lf 16643981379)) (node (lf 12685090997) (lf 51133398294557) (lf 3211609) (lf 12685090997))) (node (node (lf 47832446984211) (lf 1679561) (lf 108807751488355205353373736) (lf 102264782405656)) (node (lf 100617059377319) (lf 7584096337) (lf 2007157) (lf 11677769774)) (node (lf 11879702695) (lf 53332287348809) (lf 3260709) (lf 131956025983066)) (node (lf 101167352135846) (lf 6510338139) (lf 3211625) (lf 101167352135846)))) (node (node (node (lf 2617434119) (lf 136901614280857) (lf 123709823844560) (lf 3342709)) (node (lf 1532051) (lf 7047094345) (lf 130307900334251) (lf 117658213859356)) (node (lf 15637815465) (lf 63228026216531) (lf 1693419987324829752) (lf 12482797626)) (node (lf 797232803100295312) (lf 136903762043033) (lf 3391803) (lf 131956831289446))) (node (node (lf 1187975) (lf 4094124085) (lf 1908965) (lf 3383707)) (node (lf 1335331) (lf 7181262859) (lf 1974385) (lf 1597475)) (node (lf 129205167055019) (lf 6241853525) (lf 7852630077) (lf 15033983072)) (node (lf 8929061900174174208146) (lf 1558297154291458122) (lf 3293509) (lf 8929061900174174208146))) (node (node (lf 1220755) (lf 581699) (lf 1044962122311188646) (lf 9664503824)) (node (lf 1876137) (lf 14832738445) (lf 64329148555315) (lf 16107462768)) (node (lf 15906218155) (lf 12617996333166656897046) (lf 3383707) (lf 14362124374)) (node (lf 16443154581) (lf 6510321741) (lf 3318163) (lf 16443154581))) (node (node (lf 1253401) (lf 1876173) (lf 136904835915977) (lf 119856968712216)) (node (lf 100617059360903) (lf 62128917192777) (lf 7852679221) (lf 131953073193006)) (node (lf 3288719405) (lf 66526426882073) (lf 3309863) (lf 15369764960)) (node (lf 3825655861) (lf 778331) (lf 3391851) (lf 3825655861)))) (node (node (node (lf 13355786375) (lf 1531963) (lf 106994141352965631956762658) (lf 3424633)) (node (lf 1286173) (lf 14564270279) (lf 1941613) (lf 15369207836)) (node (lf 1400875) (lf 102158438020455122562727954) (lf 136905574121656) (lf 123157785346106)) (node (lf 32439284424723) (lf 136904298930377) (lf 3350935) (lf 133056611369066))) (node (node (lf 1187857) (lf 499757) (lf 57731273482311) (lf 3506559)) (node (lf 811043) (lf 6241755211) (lf 1657386792527921232) (lf 14630469667)) (node (lf 1053944579064422562) (lf 14564368595) (lf 208914994790460) (lf 15435874371)) (node (lf 3557187605) (lf 1810651) (lf 3490127) (lf 3557187605))) (node (node (lf 14161436819) (lf 1630403) (lf 66528037642343) (lf 131951059927056)) (node (lf 1026919682631073954) (lf 183624750727238) (lf 1666395641519685682) (lf 16644333688)) (node (lf 15906349229) (lf 118761685926086) (lf 3277079) (lf 131955757547606)) (node (lf 30239992635415) (lf 123709890977997) (lf 3514795) (lf 30239992635415))) (node (node (lf 119309428007049) (lf 5839069255) (lf 8855486620552901755048) (lf 126454038577176)) (node (lf 8486285992611741450374) (lf 123709085556881) (lf 136905641320661) (lf 12214362166)) (node (lf 7583703087) (lf 66526963769417) (lf 3359023) (lf 133055940280416)) (node (lf 66524279136297) (lf 53332555800609) (lf 3342701) (lf 66524279136297))))) (node (node (node (node (lf 1204359) (lf 8120639529) (lf 12986944728738600452128) (lf 3359091)) (node (lf 972878684850651272) (lf 127008023044231) (lf 59930564976683) (lf 10469269532)) (node (lf 3825606697) (lf 132506252353681) (lf 66528306077785) (lf 12214640694)) (node (lf 7583703081) (lf 136903762043093) (lf 3162419) (lf 16107044965))) (node (node (lf 84122371432583) (lf 1532083) (lf 8929278099347788546210) (lf 3219847)) (node (lf 2214830105) (lf 15638143177) (lf 7584194605) (lf 136349911810076)) (node (lf 58827831894059) (lf 120410953375891) (lf 1990875) (lf 131953878499386)) (node (lf 92487031319405306755432466) (lf 9150562459341049888920) (lf 3506497) (lf 92487031319405306755432466))) (node (node (lf 14027202705) (lf 4094107681) (lf 1612345848116068390) (lf 95667175669776)) (node (lf 434221) (lf 7315628109) (lf 132507057856689) (lf 1335397)) (node (lf 4094042157) (lf 16443449557) (lf 3285391) (lf 16107724912)) (node (lf 12416622771) (lf 6510321755) (lf 3359063) (lf 12416622771))) (node (node (lf 47830433718291) (lf 1646787) (lf 66528037642281) (lf 10939990040)) (node (lf 56628540203047) (lf 6510223433) (lf 16309182643) (lf 117659421818926)) (node (lf 166029477404714) (lf 1777753) (lf 3178789) (lf 15369715802)) (node (lf 101167352135846) (lf 1008927827197329564) (lf 3359079) (lf 101167352135846)))) (node (node (node (lf 1597587) (lf 101717107875993) (lf 15101296856) (lf 3539315)) (node (lf 12550643859) (lf 5973286983) (lf 1630362445917274154) (lf 102265050841116)) (node (lf 12416524455) (lf 50033618231379) (lf 1693419988130267224) (lf 131953610063926)) (node (lf 132503030849681) (lf 123709622509721) (lf 3424567) (lf 16643981413))) (node (node (lf 5033517067) (lf 4094124077) (lf 893029) (lf 3473789)) (node (lf 6509830169) (lf 7181279307) (lf 132507057627309) (lf 12215148598)) (node (lf 102816082665643) (lf 1744981) (lf 1794235) (lf 14362894422)) (node (lf 102816619585683) (lf 51133398278219) (lf 3195205) (lf 102816619585683))) (node (node (lf 3422740499) (lf 175925887434784) (lf 127008828350631) (lf 117657408552976)) (node (lf 1482915) (lf 15906513101) (lf 132506722107568) (lf 15704342563)) (node (lf 11879686315) (lf 1761367) (lf 3482023) (lf 16644595832)) (node (lf 12416622741) (lf 6241869901) (lf 3359067) (lf 12416622741))) (node (node (lf 47832446984199) (lf 1745097) (lf 136905372803303) (lf 10201096216)) (node (lf 127005338443943) (lf 6510223377) (lf 8121131123) (lf 15369355310)) (node (lf 11745452199) (lf 66526963769431) (lf 3309861) (lf 133055537627226)) (node (lf 12349530278) (lf 6510338135) (lf 3309929) (lf 12349530278)))) (node (node (node (lf 4764917767) (lf 136901614182553) (lf 1859683) (lf 3252619)) (node (lf 1794195) (lf 7047159881) (lf 15906726059) (lf 119857237147676)) (node (lf 12416524425) (lf 50033618214931) (lf 136905641107641) (lf 13087752250)) (node (lf 1466419) (lf 136904298930389) (lf 3473723) (lf 133056342933606))) (node (node (lf 1433745) (lf 4094124077) (lf 1941733) (lf 3408255)) (node (lf 319523) (lf 119860459299010) (lf 62129722695761) (lf 1597603)) (node (lf 837765199746654370) (lf 7852466261) (lf 7852499005) (lf 1876035)) (node (lf 1482805) (lf 1558297154224275530) (lf 3342661) (lf 1482805))) (node (node (lf 12013707411) (lf 614467) (lf 127558852591782) (lf 15369109520)) (node (lf 1482925) (lf 5436432455) (lf 64329148424243) (lf 16241279011)) (node (lf 12685025453) (lf 12617996333166656798742) (lf 3293449) (lf 15369683030)) (node (lf 1499191) (lf 6510321693) (lf 3375457) (lf 1499191))) (node (node (lf 31338296188951) (lf 1876181) (lf 136904835915945) (lf 123155503644696)) (node (lf 127005875364007) (lf 53331750363153) (lf 8121131093) (lf 133052584837166)) (node (lf 3288719401) (lf 66526963769429) (lf 3162411) (lf 126458870415456)) (node (lf 3825655849) (lf 778327) (lf 3457387) (lf 3825655849)))) (node (node (node (lf 1368199) (lf 1414163272303001642) (lf 106994141370980030466244642) (lf 3449251)) (node (lf 10478164998020239958036) (lf 15638012103) (lf 7584194667) (lf 126454307012636)) (node (lf 32438747504683) (lf 120410953392339) (lf 136905573990584) (lf 12483076154)) (node (lf 63225878470707) (lf 123709622395033) (lf 3375425) (lf 136355146301546))) (node (node (lf 44533509529617) (lf 499741) (lf 57731273482279) (lf 3539327)) (node (lf 1368227) (lf 7315497035) (lf 1657386792527921200) (lf 14631067738)) (node (lf 3288703019) (lf 14832804051) (lf 208914994659388) (lf 15436636262)) (node (lf 7852171315) (lf 1794259) (lf 3539279) (lf 7852171315))) (node (node (lf 86321931657363) (lf 1663171) (lf 62129454243913) (lf 133050571571216)) (node (lf 1368103) (lf 183624750678086) (lf 1666395090623021106) (lf 100067235512366)) (node (lf 15906218125) (lf 14497276114) (lf 3375389) (lf 133055269191766)) (node (lf 1396146674501828646) (lf 123709890977949) (lf 3539297) (lf 1396146674501828646))) (node (node (lf 101165338624136) (lf 6912811079) (lf 9150634525732254580904) (lf 128653061865496)) (node (lf 8486322021408760414342) (lf 132505178579089) (lf 136905641320629) (lf 13087719478)) (node (lf 62125695688721) (lf 53332287234073) (lf 3408175) (lf 136354475212896)) (node (lf 66524279136281) (lf 53332555735073) (lf 3285391) (lf 66524279136281))))) (node (node (node (node (lf 1335431) (lf 8120639513) (lf 12986944728738332016672) (lf 3391859)) (node (lf 1286291) (lf 963880284776317062) (lf 58830516477995) (lf 10940022812)) (node (lf 7046832169) (lf 1008921229187940496) (lf 66528306077753) (lf 15369420854)) (node (lf 7583703057) (lf 119311441764505) (lf 3277107) (lf 16108003440))) (node (node (lf 92919001391241) (lf 1532075) (lf 1876069) (lf 3375485)) (node (lf 2214830097) (lf 14564270217) (lf 110016382146554406048989228) (lf 11677319203)) (node (lf 58827026554891) (lf 133605092909203) (lf 1990843) (lf 133053390143546)) (node (lf 102816619602099) (lf 9150593986187708924056) (lf 3522881) (lf 102816619602099))) (node (node (lf 936845489248239752) (lf 4094042145) (lf 1612345298024710182) (lf 100065222246416)) (node (lf 10773348927599370633250) (lf 14027432139) (lf 132506990739664) (lf 1876131)) (node (lf 3288702989) (lf 14564368533) (lf 3293443) (lf 16241279043)) (node (lf 12148170901) (lf 53332555816989) (lf 3424599) (lf 12148170901))) (node (node (lf 47830433718279) (lf 1679555) (lf 108807456308923179341512744) (lf 95667712540696)) (node (lf 88858040197222780681601030) (lf 7583965257) (lf 133605898215603) (lf 119858445107246)) (node (lf 166029477404710) (lf 53332287348821) (lf 3195173) (lf 126458467762266)) (node (lf 101167352135846) (lf 1008927827197264028) (lf 3424615) (lf 101167352135846)))) (node (node (node (lf 106663500726406) (lf 136901614297257) (lf 15101296848) (lf 3277173)) (node (lf 14698127507) (lf 7047028807) (lf 1630361895557480490) (lf 10469531676)) (node (lf 15637749927) (lf 63227757764691) (lf 1693419988130267192) (lf 133053121708086)) (node (lf 132503030833297) (lf 136903762043081) (lf 3522871) (lf 16644874360))) (node (node (lf 112711552868493) (lf 4094124061) (lf 958565) (lf 3539325)) (node (lf 6509830161) (lf 7181393995) (lf 1067481769849749676) (lf 12482723875)) (node (lf 129204361732267) (lf 5973385299) (lf 133056612221114) (lf 14630469699)) (node (lf 133602945163411) (lf 12765570287955625001034) (lf 3227973) (lf 133602945163411))) (node (node (lf 5570224147) (lf 175925887369248) (lf 127558852821190) (lf 119856431841296)) (node (lf 1417385) (lf 14027432077) (lf 1085497268139327664) (lf 15704809578)) (node (lf 12684992683) (lf 48934106587159) (lf 3514795) (lf 119861129461846)) (node (lf 16443187381) (lf 6241869853) (lf 3391835) (lf 16443187381))) (node (node (lf 10256632912558071889926) (lf 1876169) (lf 132506789404873) (lf 13087473688)) (node (lf 100616656707719) (lf 7583965201) (lf 66528306159669) (lf 126455514972206)) (node (lf 96768768688294) (lf 53332287348761) (lf 3326245) (lf 136354072559706)) (node (lf 12282380454) (lf 794719) (lf 3342697) (lf 12282380454)))) (node (node (node (lf 4765048839) (lf 833265998702641304) (lf 63229100089443) (lf 3375481)) (node (lf 1794235) (lf 5973286921) (lf 15772442795) (lf 123155772080156)) (node (lf 15637881001) (lf 63228026183699) (lf 136904835801273) (lf 117660227125306)) (node (lf 32439284441139) (lf 123709622493337) (lf 3506491) (lf 136354877866086))) (node (node (lf 1433735) (lf 4094124061) (lf 2007269) (lf 3441023)) (node (lf 352291) (lf 1679437) (lf 62129722695729) (lf 14362001443)) (node (lf 1053937981860438178) (lf 5973385237) (lf 7315628093) (lf 1597541)) (node (lf 3825639475) (lf 14832853203) (lf 3359055) (lf 3825639475))) (node (node (lf 1466515) (lf 680003) (lf 127008761233574) (lf 126453501706256)) (node (lf 1876141) (lf 1504253957957566534) (lf 1666395641519816786) (lf 16241680498)) (node (lf 11879686285) (lf 12617996332616565440534) (lf 3490065) (lf 126458199326806)) (node (lf 31339772796967) (lf 6241755165) (lf 3408225) (lf 31339772796967))) (node (node (lf 48932092911641) (lf 1026937276964864194) (lf 136905372803273) (lf 10201374744)) (node (lf 127005875298439) (lf 62128917192721) (lf 8121131061) (lf 136351119769646)) (node (lf 62125695688745) (lf 53332287332377) (lf 3244331) (lf 128657893703776)) (node (lf 3825655833) (lf 1843297) (lf 3244397) (lf 3825655833)))) (node (node (node (lf 1630343) (lf 172627352576050) (lf 133606435250403) (lf 3473785)) (node (lf 10478164998020239958028) (lf 14564335817) (lf 7315742797) (lf 128653330300956)) (node (lf 58827026571307) (lf 133605092925651) (lf 1121530463204868280) (lf 15369453626)) (node (lf 63225610002451) (lf 136904298930329) (lf 3408193) (lf 133057014022256))) (node (node (lf 10035389090458612408332) (lf 103916332548252) (lf 57731273252903) (lf 83572547584016)) (node (lf 1400995) (lf 6241787981) (lf 1657386792527724592) (lf 15033172003)) (node (lf 4094009387) (lf 16443416787) (lf 208914457788476) (lf 15704342595)) (node (lf 4094107701) (lf 1810525) (lf 3162451) (lf 4094107701))) (node (node (lf 99516339658901) (lf 1728707) (lf 66527500755017) (lf 136349106503696)) (node (lf 30239724216359) (lf 1712209) (lf 16443662563) (lf 102266258800686)) (node (lf 1433647) (lf 118761685926086) (lf 3490077) (lf 136353804124246)) (node (lf 1396146674501828630) (lf 123709890928797) (lf 3162467) (lf 1396146674501828630))) (node (node (lf 118757524668552) (lf 6912925767) (lf 9150666052578913616040) (lf 131951596797976)) (node (lf 1384489) (lf 132506252353737) (lf 1103514964915290292) (lf 117659958689846)) (node (lf 3288702993) (lf 66526963769369) (lf 3457327) (lf 15436914790)) (node (lf 3825639449) (lf 53332287299617) (lf 3375473) (lf 3825639449))))) (node (node (node (node (lf 1597575) (lf 101717107974297) (lf 123709890961617) (lf 3424627)) (node (lf 1532061) (lf 1035937878814244998) (lf 1630362445917470794) (lf 95667980976156)) (node (lf 7046897705) (lf 1080978823225868432) (lf 66528305946681) (lf 126456051843126)) (node (lf 132503030849709) (lf 123709622509769) (lf 3326259) (lf 16241279077))) (node (node (lf 900812294115631238) (lf 1548349) (lf 827491) (lf 3391869)) (node (lf 6509830173) (lf 15638012041) (lf 132507057873101) (lf 11678277678)) (node (lf 90067113590792198824411146) (lf 8929206034056162730178) (lf 1925339) (lf 136351925076026)) (node (lf 100617462112403) (lf 1794139) (lf 3547567) (lf 100617462112403))) (node (node (lf 1204243) (lf 3825606689) (lf 128108608643239) (lf 102264245534736)) (node (lf 1384611) (lf 14832738507) (lf 132506990739632) (lf 15435874339)) (node (lf 7315267629) (lf 16443482325) (lf 3350935) (lf 16241942642)) (node (lf 16443154611) (lf 6241869909) (lf 3490135) (lf 16443154611))) (node (node (lf 47832447000599) (lf 1745091) (lf 108807751456828358694338600) (lf 100065759117336)) (node (lf 88859811084653856798556166) (lf 5436416017) (lf 1099011914909499570) (lf 123156980039726)) (node (lf 166029410254886) (lf 66526426882133) (lf 3227941) (lf 128657491050586)) (node (lf 12349530290) (lf 995415378645057692) (lf 3457383) (lf 12349530290)))) (node (node (node (lf 2617319431) (lf 136901614297241) (lf 15101264080) (lf 3309941)) (node (lf 14698373277) (lf 5973352521) (lf 15906726115) (lf 13087506460)) (node (lf 12416589993) (lf 63228026200147) (lf 1693419988130136120) (lf 136351656640566)) (node (lf 132503030800529) (lf 119311441666201) (lf 3359035) (lf 128658296356966))) (node (node (lf 112161729937549) (lf 499771) (lf 1876195) (lf 3359103)) (node (lf 10625756950164750401552) (lf 6107521035) (lf 1080994217999302828) (lf 12483584058)) (node (lf 129205167038635) (lf 6241820755) (lf 7852630109) (lf 14631329882)) (node (lf 6863008549520194945170) (lf 1558297154291458130) (lf 3260741) (lf 6863008549520194945170))) (node (node (lf 5570453523) (lf 175925618933792) (lf 127558852821158) (lf 123154966773776)) (node (lf 1482921) (lf 15906611405) (lf 1990771) (lf 16107044899)) (node (lf 11611234445) (lf 12617996333166656897094) (lf 3547567) (lf 123159664394326)) (node (lf 16443220149) (lf 6510321749) (lf 3490139) (lf 16443220149))) (node (node (lf 10256777027746147745798) (lf 1745101) (lf 132506789404841) (lf 117657945423896)) (node (lf 127005875314855) (lf 62128917192781) (lf 7852679253) (lf 128654538260526)) (node (lf 1450033) (lf 66526426882121) (lf 3162407) (lf 15033213024)) (node (lf 1515577) (lf 6376087639) (lf 3359083) (lf 1515577)))) (node (node (node (lf 1122439) (lf 1116994424628740264) (lf 106993846205060452603936802) (lf 3408249)) (node (lf 119859250954386) (lf 14027399367) (lf 1062978719843958954) (lf 10469810204)) (node (lf 15637749897) (lf 102157552558725185994768402) (lf 136905574121688) (lf 119859250413626)) (node (lf 63225878454323) (lf 136903762026649) (lf 3522875) (lf 131957099724906))) (node (node (lf 11678122118) (lf 499765) (lf 1892455) (lf 3473791)) (node (lf 417827) (lf 5436448843) (lf 62129722499121) (lf 14362632278)) (node (lf 1053944578930204834) (lf 7852499029) (lf 208914994790492) (lf 1876163)) (node (lf 4094074931) (lf 14832853203) (lf 3457359) (lf 4094074931))) (node (node (lf 1728659) (lf 811075) (lf 1908841) (lf 128652524994576)) (node (lf 1876149) (lf 183624750727242) (lf 1666395641519816754) (lf 16643981347)) (node (lf 15906250925) (lf 118761685926086) (lf 3162391) (lf 128657222615126)) (node (lf 31339772796951) (lf 123709890978005) (lf 3490145) (lf 31339772796951))) (node (node (lf 119309428007061) (lf 1630279) (lf 136905372803241) (lf 15369175064)) (node (lf 6715398561535624495238) (lf 132506252353741) (lf 112434528969722038816768052) (lf 102266795671606)) (node (lf 3288719377) (lf 66526426865689) (lf 3326251) (lf 131956428636256)) (node (lf 8120639543) (lf 53332555800657) (lf 3309933) (lf 8120639543)))) (node (node (node (lf 13356032135) (lf 172627352576042) (lf 8634112179769926238370) (lf 3539321)) (node (lf 14832345237) (lf 15638077641) (lf 7315742765) (lf 131951865233436)) (node (lf 58827831877675) (lf 118211795902611) (lf 136904768684216) (lf 126456320278586)) (node (lf 92484965266054652776169490) (lf 136903761928345) (lf 3440961) (lf 136355548954736))) (node (node (lf 10035389090458612408328) (lf 103916332482716) (lf 1612345848116297798) (lf 85771570872336)) (node (lf 1466531) (lf 7315529805) (lf 1657386792259289136) (lf 15033720928)) (node (lf 3020251149) (lf 14295916693) (lf 3129438) (lf 15705071722)) (node (lf 3825639445) (lf 53332555817045) (lf 3277139) (lf 3825639445))) (node (node (lf 954862087250813074) (lf 1859779) (lf 66527500754985) (lf 85772107743256)) (node (lf 56628540153895) (lf 6510223437) (lf 134706483716307) (lf 11677491246)) (node (lf 26941189349415) (lf 14497276102) (lf 3522845) (lf 123159932829786)) (node (lf 1396146674501730326) (lf 123709890863261) (lf 3309923) (lf 1396146674501730326))) (node (node (lf 118759605084308) (lf 5839052807) (lf 1925227) (lf 133051108442136)) (node (lf 3288670247) (lf 123709085524113) (lf 1117027413064843444) (lf 119858981978166)) (node (lf 7583703085) (lf 103972048106303450790821912) (lf 3506479) (lf 15704342629)) (node (lf 8120639541) (lf 12986944728738600517712) (lf 3457393) (lf 8120639541))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x190a3d1c32106ad 0x10fa3d2c18502f2 0x11023d3c25104ae 0x9d23d4c0b30172) (w 0x18c42f147ab853a 0x1dcc22c877a8bc7 0x1ebe318859a8f5b 0x18622d2c54f0b49)) (q (w 0x1ec62cf86198c36 0x11323d9c185049d 0xe3c13a47b5883a 0x1ede3188578871f) (w 0x14fa3dcc4590a15 0x174a2a8c5510c5e 0x18c431747bb8c62 0x1efe29f85d30f7b))) (q (q (w 0x18c42c747c1880a 0x179e2a585e68b1f 0x1ef430a47c3888a 0x14323e2c53f0f7b) (w 0x1ebc2bc47c78c2a 0x1f260f781e68af3 0x1eaa3e5c10d08f9 0x18c42fe47cd858a)) (q (w 0x12fc3e8c62f0f9f 0x6b40f347d38a7e 0x15562ec85548fab 0x17f23ebc0e302c1) (w 0x5e412747d98f6e 0x1da41e2869e8fb7 0x1f7e31c853e8fbb 0x1f8629f854f0c75)))) (q (q (q (w 0x58a3f1c22d0d3d 0x142425f47e58246 0x17f412784050fcf 0x160a3f4c59b0ba6) (w 0x3140d085630c42 0x160e0fb81da8343 0x13fa3f5c22f0491 0x15e43f547ed839a)) (q (w 0x1fbe0bc857982c2 0x1fc627a82310a71 0x1fce26582cb098d 0x5d60ba84630975) (w 0x1fd614b829d06bd 0x131a3fbc58f0b35 0x3cc22747f988d6 0x1ff61c8851e8ff7))) (q (q (w 0x17523ffc39b081d 0x32400c6270c52 0x175a401c72b0d6e 0x20162d185d78bb2) (w 0x18042db48078806 0x202e17e840e9013 0x15fc2dcc5d90b71 0x15262a4858a8aff)) (q (w 0x162e31386290b39 0x172a046c08d0019 0x15342ca45cb8c62 0x23438b454d8b9e) (w 0x32046c7130d5e 0x22c2cac72f0d76 0x1892046c08d011e 0x1cc4006408f8b96))))) (q (q (q (q (w 0x1abc00646bb8d7e 0x1afe04286af8e26 0x15b413085470b65 0x18d631a853e901b) (w 0xe3a3f0c7e10b19 0xfcc3a64385870a 0x152c2be438f87e2 0xfb41f9874e901f)) (q (w 0x1b16362800c9023 0x24c006481384ea 0xfcc39586b70e9a 0x18c42c4481587e2) (w 0x205e3d8850e8b13 0x17122c4c5890b35 0x18c42e145c58c36 0x1aac00645c38c2a))) (q (q (w 0x180431b46ab8df6 0x5942bec53f0afa 0x16062a785809033 0x206e37e81f70eb9) (w 0x189a40ec0f303d9 0x7dc3bd481f8c52 0x150c2c248218e02 0x3620d1c5690346)) (q (w 0x9822a1c7530d6e 0x151c2b645858b52 0x6fc2d98547818a 0x201412641bf84c2) (w 0x2ec05f81ec8adb 0x25404885948d6f 0x96412e8360900b 0x209631885b49047)))) (q (q (q (w 0x18a42e648278ba6 0x1d6423587548b9b 0x3ac23784529053 0x20b618887649057) (w 0x1ebc317482f8f26 0x8ec3d7c53f049a 0x1c7c116869a9063 0x1a8411687249067)) (q (w 0x20de11d8686906b 0x110a41cc23b0d39 0x1adc006483b88b2 0x18241ec8230d6f) (w 0x20fe0288349013e 0x182420c4150ee9 0xc7c1ad4061838a 0x3e605d80f8838b))) (q (q (w 0x1324263829f08f5 0x18e62ec86389087 0x211621884350a31 0x132a423c1ab03cd) (w 0x17fa424c29d0546 0xdac37a484b8a96 0xf343af484d8dc6 0xb2c257484f8d2a)) (q (w 0x18c42f744af8866 0x2146091821e8bdf 0x5dc1274853846a 0x181e30d860690ab) (w 0x180a42bc3f10ebd 0x43c0c846038c62 0x96412e83588c63 0x21662c5824a86b3)))))) (q (q (q (q (q (w 0x12b242dc6150a21 0x207c30b485d8866 0x21862cd824a90bf 0x158c2a0c6210a81) (w 0x1812431c0c50002 0x5bc26446058c52 0x219e091816690cb 0x1362434c19303c5)) (q (w 0x7dc340486b89d6 0x1fdc10f486d83ea 0x21c61f6877890df 0x215a439c3ed0e01) (w 0x66c110485787da 0x153e2a7859690eb 0x10822cbc0e30889 0x93a210c0c1085e))) (q (q (w 0x1164288487783ee 0x16d63e785b490f3 0x152e2ff854b0b41 0x17ca2ffc1f70e95) (w 0x66c10e45f38c02 0x17c631485f08f9f 0x86a43dc3ed0d75 0x1f640b1487d8a9e)) (q (w 0x21fe24c84c48fb3 0x16a42dec6210b79 0x10fa440c261062e 0xa94022488388ae) (w 0x1bc40bb8658910b 0x22260ae8179110f 0x14f2443c7a5110d 0x126c25e488b8936)))) (q (q (q (w 0x179630d85e4911b 0x9d230dc3d904e9 0x1fd41ad888f8682 0x44423d48918592) (w 0x9d2449c4c50992 0x9d244ac381070e 0xcec13a48978732 0x147c0e684fc9133)) (q (w 0xf5c30d489b8a2e 0x227e1b8850e913b 0x7bc450c4570a3d 0x146c08a84789147) (w 0x17cc24548a58a2e 0x164c40781628917 0x22a608580f8914f 0x154455c1ed03ce))) (q (q (w 0x19b4331800c915b 0x22be1f885948cc7 0x16a2458c3f10ec5 0x150613080010a82) (w 0x16a60ca819910c5 0x102a431c3f10ed9 0x32459c35b0676 0x15c45740c7818e)) (q (w 0x22de17e8274916b 0x22e628b84351135 0x19c245dc3f10dfd 0xb2420548bd87e2) (w 0x9bc1d188bf881e 0xfcc3a948c184d2 0x23161f988029187 0x102a406c80d0189))))) (q (q (q (q (w 0x1caa463c40d053a 0xfcc3ab48c987e6 0x23361f986e29197 0x107a467c3f30eb1) (w 0xa64142441f885e 0x15b62b6840091a3 0xf8e1f1826f07c9 0x10820d1c1a30189)) (q (w 0x69c0f343e58896 0x234e17c840c834f 0x1ef629f87bd0a1d 0x1efc20048d589d6) (w 0x23662e6863291af 0xf0c46dc53f075a 0xabc2a048dd87d2 0xa5c22948df8552))) (q (q (w 0xe241ad48e1853e 0x239611d824a91c7 0x12b240bc8170495 0x209c1ff44ad859e) (w 0x121a473c2e905ae 0x11ac26548e98936 0xc4c185854091d7 0xe6c1ca827491db)) (q (w 0x23c622b84ca91df 0x814127851102de 0x225e1c9889691e7 0x12b245bc2f7116d) (w 0x23d626584c502ae 0x212426384ab04e9 0x9d4165849691ef 0xa23e6c29d0f9a)))) (q (q (q (w 0xec2014c045002e 0x176430448f98786 0x9a304c5cf09aa 0xbc425c41138226) (w 0xba420148fb88b6 0x1f863f081dc91fb 0x180431bc6370a7d 0x113a2dbc2db0b6e)) (q (w 0x1012300c0ef08de 0xef446b48ff85c6 0x14fc31c85c69203 0x240e319853e8c73) (w 0x235a482c3d311ad 0x18a431949078786 0x242629f86338c4e 0x16cc130490b8a6e))) (q (q (w 0x243631285388b67 0x92c487c58b0a79 0x100a488c22f0156 0x1eec1ff491385ba) (w 0x17642e3462f8c5e 0x14fc319853c8b8f 0x8842a7863a8c67 0x169c2c642218a7e)) (q (w 0x1eee11a86868b1b 0x87248ac20f0a35 0x83428f4917846a 0x1f163e287b89233) (w 0x14fa48dc27d069d 0x116421f47d18fa2 0x247e17483fe923b 0x247a2d6c5ad04c1))))))) (q (q (q (q (q (q (w 0x189e31386290baa 0x1134227801f0509 0x1152490c457123f 0x240a3e5c44d0f96) (w 0x87c2c8c5910c52 0x248e23585168c53 0x147c492c10d08f1 0x24a6274853a924f)) (q (w 0x1042495c2dd0819 0x16c4130492d85ba 0x10fc2e8827b0b63 0x11140808468925f) (w 0x18bc29f4101887e 0x214018800c8c5f 0x29c05686870c86 0x146a321c6e10d4e))) (q (q (w 0x17642e746a7872e 0x1bb43e286f08b9f 0x16462c8821c9263 0xeba3dfc7bf0805) (w 0x103a46cc53f11b2 0xb52499c40d0682 0x11ac262493584fa 0x108612f8420926f)) (q (w 0xf92029c05300c1 0x30420f406184b2 0x6c605f81b087cb 0x13f207bc0bb01ed) (w 0x304211441f886a 0xa1612c82848847 0x4ca194c25d0651 0x2f409b4133817a)))) (q (q (q (w 0x4d605e8134826f 0xc9a159c25b0565 0x2ec07d432784ba 0xa1e12c828681f7) (w 0x1fb20d7c0bf035d 0x10d427f44fd886a 0x4e605e813889ff 0x11f223cc43108f1)) (q (w 0x10c423d447d8862 0x1fb612c88d088f7 0x1192094c0b50251 0x10a423344658852) (w 0x11a6214846888cf 0x67a27bc42d09ed 0x2cc072419f816e 0x129621584a481cb))) (q (q (w 0xc5a18cc2550631 0x2d4093431784aa 0x39e05980e6824f 0x105a20cc0b90831) (w 0x2e420d44178172 0x23461f488f88837 0x22420d0c0b70341 0x94c46f48919046)) (q (w 0x23e61f4890691bf 0x2476c25511d9 0x158c06240018a8a 0x158e2b280c48a8b) (w 0x3122b2c5670189 0x15ac06245678ad2 0x15a62d58260818b 0x14fa130c5af04c1))))) (q (q (q (q (w 0x17642ae453f8c76 0x157e2d3855e8abb 0x155a2b5c6210bb9 0x18842b745578c42) (w 0x15ce31085728adf 0x15a22b1c6230ac5 0x184c2b245698c46 0x169e30985ac8acb)) (q (w 0x9822b3c5fb0acd 0x17442a942618bf6 0x15862e885608aa7 0x22d5c5d10b81) (w 0x17442d840018ba2 0x15de2cc85768b5b 0x322c3c5990b0d 0x32c00640bb8176))) (q (q (w 0x306060800c8197 0x32058c0b10019 0x2fc00640bd817a 0x326064800c817f) (w 0x322ccc6c30019 0x1b5400645af8d92 0x1706368800c8b63 0x322e8c6850019)) (q (w 0x1b3400645d98db2 0x36320800c8bbb 0x362002c00501b1 0x1acc06c40098012) (w 0x106612b841881b3 0x106a20bc257082d 0x109c20c441b84ae 0x105e21384168833)))) (q (q (q (w 0x1b1220dc4270835 0x97c1f245fb8e6e 0x108e217842287cb 0x2c2060c25f0181) (w 0x1cd42cc40b18d62 0x36639b80d88b33 0x16c22d7c73b0b5d 0x1d0c2e045b18e8e)) (q (w 0x174634785d08b83 0x17722ecc74b0bb1 0x192400645dd8e7e 0x184e1f688e6801b) (w 0x18861b783670b59 0x12e2311c2ad1269 0x11ec265463b8936 0x224c42e8157019a))) (q (q (w 0x14e4120850c8c83 0x212c40f86150976 0x1a1631b89030aa2 0x1032359c005017d) (w 0xfc437246c3877a 0x1b2615683b28d8b 0xeba366c22d0495 0x173448146d1877a)) (q (w 0x1b6615688da8dab 0x203246dc2cf0991 0xfc449848e7851e 0x117c406490785ee) (w 0x1eec29d493188ba 0x24d600188aa8f77 0x12f249cc5510b35 0x170c1a8493b8fa2)))))) (q (q (q (q (q (w 0x202416b45c38a1e 0x217249ec2ad0c6e 0x24fe26284cb02ae 0x1bc447485f30c6d) (w 0x8e42a349418dde 0x251616e840e9287 0xef44a3c6d50761 0x23c1d84949855a)) (q (w 0x252e11a83cd0a7a 0x15024a6c4f91245 0xb5a2a0c27f04f2 0x1f7c2dc840d05ba) (w 0x148437782ad1292 0x1b941f885230dca 0x1f4425c494f8a46 0x254e487824c92a3))) (q (q (w 0x234a490c4131241 0x24e4127495587be 0x256608181a092af 0x115c12787b10a21) (w 0x1ec626484c502de 0x9dc22b80db08a5 0x24f616e893c92b7 0x25a4aec2ed0979)) (q (w 0x47c406495f8006 0x18ce24d863292c3 0x1f224b1c46b11e9 0x5bc4a947c98326) (w 0x11ac26284cb0932 0x24ee24d893a92a7 0x25324b2c5230dc9 0x169412549678726)))) (q (q (q (w 0x23e04783ae92d3 0x170a4b5c9090a75 0x24e412545c380ce 0x14f424c84c892db) (w 0x20c440f896f82de 0x23c29d49719206 0x8d44b5408f846a 0x120429b49738dba)) (q (w 0x25d640f83ad09aa 0x185430b85cb0c06 0x13ac4b9497789d6 0x1bbc49e840e92e7) (w 0xd041de89730a52 0xf5c37283dd0d0e 0x9d44a786f30dea 0xf5c36286e10dd6))) (q (q (w 0x24f637086eb04ea 0xef44b9c31111b1 0x1bcc1eb86e50dc6 0x1b843758275129e) (w 0x245c26983ae92f3 0x134c29d497b8a76 0xcec471897892fb 0x1b843758275127a)) (q (w 0x1bac13a83d70d8a 0x247c37646c58dc2 0x81446a493d88ae 0x170e0fd85c292f3) (w 0x9fc4bfc27911bd 0x260e27484d49303 0x248626a89210a15 0x17de25285ad0bed))))) (q (q (q (q (w 0x17a423249858292 0xe0446645638ac6 0x261e362840a919b 0x2032047c3cd011d) (w 0x1bca4c4c4a30942 0xd8c37a894f12f2 0x9d44c383950cca 0x205a4c3c6e10dd6)) (q (w 0x102a4c5c205045e 0x1b843758275119a 0x247a466c9870d8a 0xc241ad498788d6) (w 0x263e25484c6931b 0x14ec0f784e90a35 0x264e1c9840a9323 0x1b1437086eb04ea))) (q (q (w 0xf344bd46c5919a 0x265645f86c492f7 0xeb249ac0591269 0x14402f46098c12) (w 0x105449e49978142 0xab44bb86090a16 0x1b7429486ef0846 0x1b843718311011e)) (q (w 0xd82304c6f309d6 0xc44490493d803a 0xd8c48386e10dc6 0x1b1431a86190c0e) (w 0x1a1a483c94f0de6 0x10341de83df0c12 0x13ac1b186c5120e 0x1992304c94f0de6)))) (q (q (q (w 0x1824483c38b12f2 0xd8c4a786f30dea 0xd5a304c9950dca 0xb4c1ff49218612) (w 0x17342eb834f075a 0x18d448187df0b8a 0x18be174862e85a7 0x1ef4285810708c9)) (q (w 0xb4e18882d292ef 0xb5a4bcc98d0db1 0x2ac12543f787ee 0x12fc081850c9333) (w 0x116420b499b88c6 0x6dc0de84d70a1a 0x16b42ef899b018a 0x14dc29d84a30942))) (q (q (w 0x207c425837906e6 0x18dc31786070c32 0xba427586351206 0x267e24d8536933b) (w 0x207c1e184eb133a 0x1b7c35286f51206 0x9dc490499d8dd2 0x14ec0a484a49243)) (q (w 0x169c2fa84eb0a6e 0x1ba4321840305be 0xde4481881f0dbe 0x12924d0c6f506e6) (w 0x11b422645f58bea 0x25e44d049a38502 0x175c4ce8363109a 0x115c43f49798fbe)))))))) (q (q (q (q (q (q (q (w 0x1864275850b0a6e 0xb74481881f0c6a 0x25e43ef85d707fe 0xf0c4ce86f10dea) (w 0x25e6140844c90ff 0x267614d82970989 0x2686264829f098d 0x251a4d2c5210de5)) (q (w 0x269e3778947855a 0x21fe4d3887f1349 0x21fa4d3c16f0f5d 0xb8c16c487f8786) (w 0x26a636f86e904c2 0x6f42d682390189 0x142c29c810708ba 0x16fc18c84eb11aa))) (q (q (w 0x1ba424c83d11352 0x207c30c86a50dbe 0xcbc3ef85b91206 0x17141a78353009a) (w 0xb524d5c27d0c6a 0xb624d6c2bd0572 0x1b8c13e84c505ba 0xc64275850b08ae)) (q (w 0x26ac4d689a90b7e 0xd3c1a9832f009a 0x1f7c2e286190b72 0x21fc37a827d0c6a) (w 0xc622dfc84d0dc6 0x1361a78353009a 0x1b9418cc5230de5 0x18d430c89769353)))) (q (q (q (w 0xb622f4c5690bd2 0x17a4171897784f2 0x1ba44d483d109d6 0x1b8c43f86f50dbe) (w 0x16e42df84b1109a 0x14e22dfc3cf0fbe 0x31425184bd0286 0x177c20b84d7036a)) (q (w 0x266c28584610b5a 0x186430384eb11aa 0x212c481881f0c6a 0x14bc28549a98c6e) (w 0x26a44d249ab8972 0x1a9436f86e908fe 0x26b612388d4934b 0x4ec06287f1024d))) (q (q (w 0x10644a084890562 0x1bbc24d84bd135a 0x17c435286e9134a 0x18dc4258903103e) (w 0x15d422c85df0de2 0x118c23085a70b5a 0x1ba41e883cf1356 0x212c31a86190dbe)) (q (w 0x1f7c2eb84050c6e 0x21342df86f105d2 0x13c18b45758dea 0x101218bc4d709aa) (w 0x13ac2f482e30c86 0x1f7c2eb86df0dd2 0x1bd418c84370962 0xf3c1e8887f0dca))))) (q (q (q (q (w 0x14e40a3824c8b4f 0xfec0ff80c50472 0xb622dfc6a50dd2 0x16f42df83170872) (w 0x117c22e85ad0b0a 0x1ba446a84eb0a16 0x181c29f85a50dbe 0x240c40f86350c32)) (q (w 0xf3c1e887df0b72 0xb8c17485e90873 0xf3c1e886df0dd2 0x10e437645bf89d6) (w 0x1bcc1a586f50b4e 0x21fc37285750a46 0x126c4d684bc8873 0x10e437887b91352))) (q (q (w 0x1bcc27585bf080a 0x1ba41e883cf0a46 0x1b9437a86a50dbe 0x18642ba834b10fe) (w 0x212c3ef85d70c6a 0x8bc29c44398c6e 0x1b741fb84810b4f 0x13ac293852b0dde)) (q (w 0x207c2dc83170dca 0x18d448187df0c0e 0xf4427585850b7a 0xde41a586df0dd2) (w 0x15d437a843906e6 0x9dc1af43f790fe 0xb0c15c84868873 0x148c1fb86f28573)))) (q (q (q (w 0x17b21fbc87f0dca 0x90c29d45758a8e 0x16fe481881f0f7a 0x235c2df84eb0631) (w 0x21fc37283f70dea 0x16fe40084008633 0x14ec295822f0db9 0x13ac3728903103e)) (q (w 0xd8c1ad45e98de6 0x21341fb85e90642 0x1bd418c887f0dca 0xfde275899e8633) (w 0x17a622a829b089d 0x93a321c28306bd 0x1540f347f18b36 0x21fe45b840c909b))) (q (q (w 0x21fa4a0c3bd11b1 0x269637586e104de 0x1eea4d4c3190dce 0x24fa3ddc3bd07b6) (w 0x233417e84090546 0x149c18c86e71352 0x1bc424d85a69353 0x1bd437984eb1352)) (q (w 0x149c3778903103e 0x1b9c481881f0f76 0x1bd437984eb0632 0x18244a088c68f77) (w 0x1bcc3dd86e50622 0x1b7437183190dce 0x60c10187ea8f77 0x26a611787ae9283)))))) (q (q (q (q (q (w 0xc64373894f0f75 0x26ae15683b08f77 0x1b124d6c4990999 0xc4436c49a5934a) (w 0x26941de83d90dca 0x1b9c36285290dde 0x269637986e30632 0x1eea4d7c5290f75)) (q (w 0xef443f49b18a56 0x26c437283110db2 0x269413589af0dde 0xc6437386eb0dc2) (w 0x269637987bb0dc6 0x1eea4d7c5070a75 0x26964d289b18a4a 0xc64373852b0c11))) (q (q (w 0x14a437746098f76 0x182446383bd07ee 0x207c3dd83190dce 0x1bcc4d286f11206) (w 0x922304c9b10dea 0x13cc4c482030306 0x1eee29e853b09ea 0xb844d2c4a10971)) (q (w 0x21fc1c0840a9363 0x241e1b189069367 0x102417e82f70d89 0x1824483840a936b) (w 0x1bd437983190dce 0x26e614b835e936f 0x103a4ddc28106bd 0x20dc1ef88cd1372)))) (q (q (q (w 0x240c483881f0a76 0x1bcc27589b7077a 0xc6437386090dea 0xc6618c86e7129e) (w 0x11b6134846d127d 0x18260c9830909b1 0x184237ac41709a9 0x13a428c48378a8e)) (q (w 0x207c125853b03de 0x100c2ed85d50b4a 0x2336235895305ba 0x8d420188010a79) (w 0x8d44b8490787a6 0x1bc4044868707a6 0x1a1a4a9c2dd05d2 0x100c1e986878112))) (q (q (w 0x1b743ef85d712a6 0x1b7637386e50a56 0x1b9436e80a70d0d 0x7c07b46878dce) (w 0x6c236ec44f089a 0x254e0f681eb0386 0x9f4371497181ea 0xd8c28d49b786be)) (q (w 0x92c46b81ef137b 0x27060f7824e937f 0x9d24e1c47504e9 0x25e21c1c38d0706) (w 0xd941ff497988e2 0xa6448f49c5879e 0xe5c13a49c7889a 0xd1c44d439f873e))))) (q (q (q (q (w 0x272e23589231393 0x1eae1a082c90f55 0x273613584751135 0x226a4e7c4a70989) (w 0x8bc12549d188e2 0x2756117824c93a7 0x15c607280010ae1 0x275e135829f1135)) (q (w 0x103a4ecc40b0d0d 0xf6436286eb13ae 0xc6434386e513b2 0x15142b9812693b3) (w 0x18d430384d4824f 0x220a4edc4150ae7 0x115c2264883882a 0x9f424d86ed0972))) (q (q (w 0x22dc16c86f104ee 0x1b84375840d05ba 0x16e42a885fd0726 0xe2437186ef0fbe) (w 0x149c21183d90632 0x1b9437086eb112e 0x1a1e343831913b2 0x1bca0d5c1ab03d9)) (q (w 0x1b9c34383c312e6 0x173c4c683ae8dc3 0x1a1c37183c30fbe 0x26d2370c6e70dc2) (w 0x1b843ef85cf0da2 0x1b4634386f30622 0x1b16135826f0d89 0x1b962ef89770b59)))) (q (q (q (w 0x440ec82af0ae1 0x110c16a804b01fe 0x1b9420b827d06aa 0x12e429784d509b2) (w 0xef41e3892d097e 0xc4435286df0dd2 0x27444ca45719362 0x1b7e18c86c50dd6)) (q (w 0x17943038571075d 0x17f42dc85c70b9e 0x115c2a887df0c6a 0x1bac368889b0de2) (w 0x1b84362831908fe 0x15c634386f30622 0x1bac44d829b1329 0x15c437186c506be))) (q (q (w 0x23422b8c6e10632 0x1bbc15687df0b9e 0x1b7e36f86e08da3 0x22e2372c277136d) (w 0x1794372843f08ae 0x1b7c37684150c6a 0xc642b886ef0de6 0x23e22b8c6e10d8a)) (q (w 0x1b8c1c886650156 0xd8c379831905a6 0xb4e34383c30ae2 0x1b9a2b6c22f0ad9) (w 0xc4448d42d385a6 0x1b7e45b89ce8d8b 0x19413c88df0765 0xf1c1a8834f00c6))))))) (q (q (q (q (q (q (w 0x1f7c4b985c70b9e 0x19941b186a50dd2 0xe243718311073a 0x1bcc2b8831905a6) (w 0x18e436240658d0e 0xc6642c853a85a7 0x11b22b8c22f1199 0x14843684639853a)) (q (w 0x1944b286e700ca 0x25e2032c065129e 0x15ac2a24665883a 0x8d44bd46878836) (w 0x1b1625382748d4b 0x1b4623b846b01f1 0x1b8627481ef0a39 0x151a372c4eb0a75))) (q (q (w 0x13da374c17f0306 0x223a307c5ad0c1e 0x115c22942c7858e 0x1bb641b84f68dd7) (w 0x132a377c32506b5 0xdac202410f821e 0x20de19c83288de3 0x223e22682a30f95)) (q (w 0x147a468c6150a15 0x146248dc4730426 0xd42239c473041a 0xc441a7494f8622) (w 0x25ce275881692cb 0x16ca4bbc54d043d 0x9d20cfc19f0b0e 0xb3c2624587868e)))) (q (q (q (w 0x11ac226497984ea 0x226e291889a92f7 0x14624cac343083d 0xac400041cf839e) (w 0x212c17484be8563 0x26de410850c936b 0x6fa2b6c3c30ad9 0x40c0a282c1066a)) (q (w 0x1aaa0a2c09d0136 0xe2c1af41bf810a 0xcd6102870e8583 0x27524e7c15d006d) (w 0x1faa403c3c3100e 0x8d429e49d19272 0x2776175840293b3 0x277e23084631311))) (q (q (w 0x22324f0c90f13a9 0x8dc125454b8a96 0x70429d49e383fe 0x15124f2c2370496) (w 0x27524f3c17102e6 0x27a6117886f90de 0x27ae1ef83dd04e9 0x27b60b881730189)) (q (w 0x1438280090d55 0x27c60c5830493df 0x186a4f9c04f0341 0x1b7c44b461b8682) (w 0xab424649f58726 0x27e604886aa93ef 0xa24f7c70513dd 0x45e0228117054e))))) (q (q (q (q (w 0xd7a153c10d01f5 0x3ac0b649fb803a 0x27f6167889281d7 0x27fe38485210e19) (w 0x7d441083910ce5 0x27264e485169403 0x210a501c19b09ad 0x1222421c0cd030e)) (q (w 0x17cc25d844102be 0x58a502c84b0bce 0x48c3ec4a078b02 0x281431547d9911a) (w 0x281616283048c57 0x21ee43d809310ad 0x46443a4a09806a 0x282e41b835e90eb))) (q (q (w 0xa1a506c49f0a71 0xd841ad8a0f8532 0x2752191c3231423 0x7aa509c1850a96) (w 0x43407b4a1581e6 0x93207bc44d08aa 0x1c02086c22d014a 0x2a43d94a019402)) (q (w 0x66c0f688728f67 0x166c2c7821d0326 0x5dc190810d10e2 0x74116864f06c2) (w 0x1c6434a80310036 0x1b9c04a808910f6 0xfb442b88111412 0x42c0d881e6821b)))) (q (q (q (w 0x33e4a980f9019e 0x1e32085c41509a9 0x181426c46e7908a 0x215e2c081609023) (w 0xd7a438c19b03b5 0x283a14dc2a30536 0x21ce1b0835b003a 0x33c43dc01b12a5)) (q (w 0x283e1a0835a9413 0x12f250bc17713a9 0x36c4344a1985ba 0x153c0b0821b10d3) (w 0x217c29c4a1b8b02 0x2876071877290bf 0x23c250fc46b089d 0x8c410d48f185ba))) (q (q (w 0x13ac3b54a21832a 0x1b1642486c49447 0x105426b4a258992 0x28a613e82d8944f) (w 0x59a515c2ed097d 0x38c40c4a2d8afa 0x287650e87009033 0x1a52517c2ed0c9d)) (q (w 0xf4c2004a318476 0x28d643e853e9467 0x28de3c480050b61 0x36400280bd02d9) (w 0x1aba51cc0050176 0x28e251dc71d000a 0x2451d4a3981b2 0x28e60048a389477)))))) (q (q (q (q (q (w 0xede1db833b0651 0x217242fc85f0a19 0x131c265885d8596 0x28fe01a80ca947b) (w 0x61c0b680350179 0x290e2f482849483 0x1152522c05503d9 0x24435d4a47883a)) (q (w 0x25a525c7191493 0x3cc01b4a4d8642 0x9bc182487390e6 0x1c641e2868a949f) (w 0x209641282d694a3 0x294e2a385e10831 0xb5a52ac2ad05a9 0xb340504a57855a))) (q (q (w 0x284252cc3df081a 0xcc0064a5b864a 0xc441e4a5d806a 0xf0c1e9869294bf) (w 0x298e275879894c3 0xf9a532c4eb0cb5 0x1c1a533c40b117e 0x9f43834a69882a)) (q (w 0x9a413583e694d7 0x213e530884e94db 0xef4537c3630815 0xbe417f827494e3) (w 0x125c290842094e7 0x146c151892494eb 0x9ac49349258a32 0x249e492841f0686)))) (q (q (q (w 0x40c0de82bd11cd 0x14e429b84b90286 0x3c01044b98976 0x154c062400f852a) (w 0xf401f813f001e 0x861358a4e801f 0x5e401ec4590975 0x98c45b846c807f)) (q (w 0x22dc204429584d6 0x240c2f8848888db 0x9d2473c1230aa7 0xc1434a4f8602) (w 0x254253bc32906be 0x4342b649518936 0xa8c23e456d87ea 0x45628a811514f3))) (q (q (w 0x166c3dbc7b702c5 0x1eda53dc1230492 0x48c24447b78246 0x170e1b885c294fb) (w 0x8f611e80d3047d 0x8fe05581f512ad 0x1f0e20a87c30c6d 0x29fe39383710cd1)) (q (w 0x2a0638783710ccd 0x1762541c29f08f9 0x7aa542c66306e2 0xa7c2c34a878176) (w 0x161e20788bf0816 0xc1a544c27d0885 0x2ea545c26b04de 0x71c0f24a8d8126))))) (q (q (q (q (w 0x2a4641e8802951f 0xd7a549c05706b5 0xa840134a95850e 0x9a4477880a952f) (w 0x14641a186c49533 0x28f2362c51f147a 0xba43854a9b88ee 0x2a7e44a840e953b)) (q (w 0x22ec37e83870c35 0x43438286fb07e6 0x108e12f84229543 0xeda551c34b071d) (w 0x10cc25643b780ae 0xb1e12d82c6895b 0x253a359c0090d65 0xfc4311494f87de))) (q (q (w 0x27161f589c48c47 0x25c24e6c26d1399 0x10b430749718006 0xb4e1f882d28c1f) (w 0x24922c3c4310b0d 0x33454d4925908a 0x23de06a88f69537 0x201a4c4c42b1311)) (q (w 0x10a44ef480787d2 0x24c6214893093bf 0x1aca439c01b10e5 0xfbc4b246b381b2) (w 0x23f61f688fc92cb 0x18ba421c0d51085 0xfc436c462f87da 0x2a9611687ae8db3)))) (q (q (q (w 0xfac13e82eb05b1 0x28ee38e8a3a954f 0xc62554c0f112a5 0x10542204aab8476) (w 0x2abe175863e955b 0xaca4c7c457131d 0xc07c42c5858a 0x10cc26340f98362)) (q (w 0x3cc49241b18862 0x2ace0d681ec9563 0x11f622785e908f9 0x19322f4c1a70011) (w 0x9f441d4ab5878a 0x15d62ba8466956f 0x2ea55cc46b0a31 0x28255dc1eb01e2))) (q (q (w 0x71c0f3405d80ba 0x8d43724abd8a32 0x1e4c22c87a0957f 0x1400485d89583) (w 0x290c22a4ac38f1a 0x1c41188029487 0x2b1e275875a958b 0x1352564c12d02d9)) (q (w 0xf7c44a4acb8622 0x1e342758788959b 0x17642758a36959f 0x28de56780050012) (w 0x10bc00280090181 0x6960d286b295a3 0x107a569c0090175 0xbb432d433d867a))))))))) (q (q (q (q (q (q (q (q (w 0x2b5e275879c95ab 0x2b6635083cd0ed5 0xac09ec13d024d 0x13ac3874adb816a) (w 0x2a0654086fc95bb 0x79a56fc4590a19 0x16ca076c0ed034a 0x14a421141a58dd2)) (q (w 0x2b8e00d81ea95c3 0x2b9614f829d0a3d 0x1112484c9090dc9 0x265428f4ae784fa) (w 0x142a574c519132b 0x2bae4c489df06de 0x13ac22c862b0a71 0x66c0ee462b8936))) (q (q (w 0x8241068ad095db 0x19dc44a835695df 0xa5c1da866f0cda 0x19dc1ec83d704ea) (w 0xfcc45e866d021a 0x2bce207810c95e3 0x22f41ec889515e2 0x19bc336810d0cee)) (q (w 0x142ee4af187e6 0x1b7257ac7810012 0xab43af4af788d6 0x36c08c816c95f3) (w 0x226644c835a95f7 0x165257ec2c90609 0x2bfe2e886bb078a 0x2c0600480050d75)))) (q (q (q (w 0x2952581c02f0141 0xfc43644a5587e2 0x295e52b87088d93 0x16ba580c7711601) (w 0x1df63be8009000a 0xb5a453c8a7043d 0x79a2bfc1630afe 0x215c29f4b058326)) (q (w 0xa5c14e87a290af 0x13f61a184fc8f47 0x782583c1790499 0x161c28f4b098332) (w 0x26f22c3c39d0a36 0x10401349bd89d2 0x14403e80418542 0x10d421885169617))) (q (q (w 0x9f4156878e961b 0x1e3a587c2d905ae 0x5943f2870901c6 0x243e48787ea9623) (w 0xe8a4abc1f712ad 0xbb449d4b138686 0x25de4bb83b0962b 0x1a1e27584f50d0d)) (q (w 0x2c5e29d853d028e 0x31428381470a71 0xfe42d689e30496 0x169440f8b1707a2) (w 0xde41b9853f1206 0x2c661e785ac962f 0x250a58dc3f90a75 0x26d431b4943846e))))) (q (q (q (q (w 0x269617789a4936b 0x222a58ec6e90c21 0x166c11789d507f6 0x2c7e2fe888d0c4a) (w 0x2c861e883cf0b65 0x2c760e08b1d09ed 0x23fa591c9430a71 0xf4458c48ff86f2)) (q (w 0x2c9600e8a429633 0x13d45294b2788aa 0x247a529c53909d6 0x39a594c44d052e) (w 0xba43f440e78022 0x22e04588029657 0x141625d85050a71 0x280e3ad8ac71405))) (q (q (w 0xea61d4832f1101 0x100a440c5f30911 0x24ec3ab4b2d8786 0x2cc61e98690965f) (w 0x154431289af11ad 0x146a430c55110c2 0xba43e049af873a 0x15962b285f49667)) (q (w 0x13222a9c49b0aa5 0x12642fac64b0606 0x2cde2548542966b 0x2ce620583dd14e5) (w 0x25544778b3b881e 0x2cfe0c28a2a967b 0x200c05280850d21 0x2d0601980350c96)))) (q (q (q (w 0x2d0e01a80931005 0x14ea5a2c38f0aa1 0xf0c47c89bd937a 0x7d433785870e9e) (w 0x1cac12581ef1036 0x18945a08b478dfa 0x1d341178b450b36 0x120c1d84b498a46)) (q (w 0x24ac44644838a7a 0xef41e1884b0e9e 0x8bc3f5890f0b42 0x2d2438a490f8936) (w 0x166c2c7821c9257 0x1d6c0cd822f0496 0x166c5a3874c9693 0x240c2a8881f1686))) (q (q (w 0x7d43378587021a 0x1cac5a481ef1036 0x24ac5a086fd045e 0x259c45b492b8e2a) (w 0x2cb617a8b2c9687 0x103a5a3c0351029 0xbbc0d24b4994e6 0xa9e00d82a69697)) (q (w 0x15125a6c3c5075d 0x178420b4b4f8ade 0x264e4c9887e96a3 0x200a5a9c0330c95) (w 0x2825aac035010a 0xe545394b57868a 0x16425acc40b081a 0x244c2644b5b8336)))))) (q (q (q (q (q (w 0x2d761e287be9227 0x1b1428f834311ed 0x1d6441487f91572 0xd0e3aa872b0ea6) (w 0x106a47bc1791351 0x4c0b384450246 0x279c2b5855700de 0x77c43881950332)) (q (w 0x2352037c0e303b6 0x14843ad8a03162e 0x1ad43a8872908fe 0x18d4303874f045e) (w 0x1d320ccc10d13a2 0x15ac291841913ee 0x28840cd89e70eb6 0x6643ab81230442))) (q (q (w 0x5cc48185f10a9e 0x1d3c2d2899900de 0x163431a85e5045e 0x1d4435a853f0b02) (w 0x1d7440d810d13a2 0x1c5437e892b0dc6 0x23e414984688333 0x148c20d874d0882)) (q (w 0x1d6a20dc501099e 0x17b420d85578f9e 0x7c44f385470ad6 0x26a4125817302e2) (w 0x38c11786b50ea2 0x179429f854f0b4a 0x91c037441b8c6a 0x1ad43a880ab1032)))) (q (q (q (w 0x179429f858d0b02 0x5e420d406f8c6a 0x1d5423f806f1352 0x1bc428875680df) (w 0x1be29f854f045e 0x106e29f85a5137d 0x1104222828d08d1 0x5e40f78342888b)) (q (w 0x8bc4d4824b02de 0x24da234c53f0b4a 0xe7c4ccc4a705f6 0x1d4c3ac88290a3e) (w 0xb624dfc4370e56 0x12f42518575051a 0x7c44df82e9097e 0x1d444e881ef03e6))) (q (q (w 0x16e421b85010d6a 0x26fe2a885fd0fbe 0x1fe41098211166d 0x5bc0bc87590686) (w 0x192c055866f137e 0x1bc21b8469015a 0x27440ea81608427 0x11a6110853f0b02)) (q (w 0x1fe420c849914f9 0x5e44f387590ad6 0x28840cd846902de 0x84c3ab81230442) (w 0x14fc481854f0be2 0x1bc21b86b50ea2 0x1c54086874f0332 0x1be49586e30dfa))))) (q (q (q (q (w 0xc0c4998a25081d 0x5e40bb87590c96 0x666395875302de 0x166c2c785210aad) (w 0x1bc0cc82138fd6 0x24ac371822f1036 0x24c220cc7150dfa 0x13cc288853d093a)) (q (w 0x1ef430a8625032a 0x11a611785510442 0x21242abc2cf04e9 0x56c25649bf8992) (w 0xa8c15284cd008a 0xd8c234838f0c36 0x24cc43f840f077a 0x5dc0b8864b0606))) (q (q (w 0x1fbc3ac857902de 0x1ad43a9872901c6 0x56e3ab81230e56 0xa963f587b70b35) (w 0x1324499855710fd 0x1d6432582950606 0xa940b7817902ee 0x10643ab815b0eaa)) (q (w 0x1cac3a9875d1036 0x24ac03786e30dfa 0x14843ad415b8e2a 0x8bc10986fc8833) (w 0x7d42c3866e8427 0x664109846983de 0x13320ccc6fd0e56 0xe7416782d1022e)))) (q (q (q (w 0xc0c207840d112e 0x5e40bb87590c96 0x45e395875302de 0x1d5c08b84690549) (w 0x1cac037815b0332 0x1c5449586e30dfa 0x56e1e1853a80df 0xe3a0ccc1231469)) (q (w 0x225c40542138a46 0x103c1ef8896854b 0x149c1c74469881a 0x155e4e38922895b) (w 0x31420b84ed09ad 0xc0c20644ed8bbe 0x1ede1a089be8af3 0x2d5434880a710c1))) (q (q (w 0x1d3c086874d0786 0x1d742918715045e 0x1a440428a908fdf 0x92c32580a70062) (w 0x15444e8859b02ee 0x1c54117874f021a 0x1fbc495c6e300de 0x8bc5a083188fdf)) (q (w 0x2d5459849e78e2a 0x2b1c495874f13ce 0x290a3f7c75d0fde 0x224348492b883a) (w 0xf0c1e9874d13cf 0x192c0188a909407 0x4345018861015a 0x1bc38a822f0e9e))))))) (q (q (q (q (q (q (w 0x1fbc0f7806f0faa 0x280c48447ef8eba 0x4343ae87ef0eb6 0x1fbe38a822f0e9e) (w 0x172c40f8483043d 0x21862cd859d0b1e 0x1264325818b0991 0x14f43ac82dd05d6)) (q (w 0x167440f88fd0806 0x150a512c5a30bae 0xdfa51ac209041a 0x270a1bfc5690b92) (w 0x12ae26484cb0956 0x15a625582fb149d 0x7bc2e4c7d51575 0x1cac51289c38496))) (q (q (w 0xf0c38a822f021a 0x1d3c03785230e9a 0x244e24c8912944b 0x61c2d189110bae) (w 0x83c51a824b0cde 0x1d3c086806f03de 0x17243f78715045e 0x148c3a683c30e56)) (q (w 0x86a488c74f00de 0x30c0dd85f70246 0x14ec15f83330c1e 0xa3c2c7881f0a7a) (w 0x201c2b6859b0b3a 0x30e1e1822f049a 0x207c2eb89130a79 0x79a0ddc59d0b46)))) (q (q (q (w 0x11dc2a181a98352 0x15b626484cb0952 0x207c29d89e50dd9 0x100c13a85d50656) (w 0xbee16e82fb0602 0x48c316819310f9 0x12643ab853d03ce 0xbec0f784c90ada)) (q (w 0x5c432581bb0496 0x30c0b7817702e6 0x1d341e189110dc6 0x1d4c3a887290a46) (w 0x1d3c086872b0d6a 0x1fbc2808715045e 0x30e258806f099e 0x83c3ea80311005))) (q (q (w 0x2ac056866f0c96 0x1bc3f7874f0186 0x5e417488068187 0x148c3a68a250dc6) (w 0x30c3ac874f0e2a 0x189449489248377 0x874401858f01ea 0x1f540f381eb0326)) (q (w 0x2ac337820f1406 0x8bc3a780c30376 0x30e03787ef0e2a 0x1c54117810d134d) (w 0xbee494841a8377 0x11141468b190bd5 0xc0620a87c30882 0x13244d08a0514e9))))) (q (q (q (q (w 0x4b425480330ff2 0x150c2f48a3e8837 0x106c51a81eb01d2 0x1fbc39587530376) (w 0x7bc4b6441b80de 0x15b638a822f021a 0x92c17d81030601 0x18d42cd86250bca)) (q (w 0xd0c06d89a90aa2 0x1d5c0dd856d03d6 0x1d4439484b10836 0x1c54117874f021a) (w 0x1d6c03787ef0a02 0x2d4a061c6e30186 0x92c2d185d7165a 0x1c54117810d03de))) (q (q (w 0x13a44b541bb8e9e 0xf0c0dd81eb1562 0x1d3c08685270e9a 0x1bc3f78715045e) (w 0x6ee06187590dc6 0x1d3c0868551163d 0x1d640dd87570e2a 0x6145a941bb8186)) (q (w 0x1b8c06187590376 0x6ee1e188fc8187 0x4342b68b050331 0xc063ab806f045e) (w 0x8bc2a8862505f5 0x1d3c293874d0786 0xc0438a87ef021a 0x1642061c0c30e2a)))) (q (q (q (w 0x64c38a822f021a 0xbee037820f03ce 0xc0649281c7124d 0x30c05582fb0cdd) (w 0x136a061c74f0fde 0x36c0f442fb882a 0x106e091886e83d3 0x1f4a2b6c1790f5d)) (q (w 0x1d743aa85a388b2 0x17de2c087e48bab 0x105448185f10919 0x151c2f684448ddb) (w 0xb0c0a385648fa7 0x1d6c56389090a72 0x278c12582030a42 0x26a42a8859b0c4a))) (q (q (w 0x8bc35a87510962 0x1f123f7c47f0e2a 0x1d6c563890914e2 0x30c3f787590a42) (w 0x1fbe3aa8715045e 0x1726037872b0b91 0xcbc0628931125d 0x14e415c84d5093e)) (q (w 0x1d6c5638909082a 0x92c0f782030b92 0x17c430285e513c6 0x240c31a859b0c4a) (w 0x1d543f787570aa2 0x8bc35a87510e52 0x28522e4c75d0e2a 0x1fbe117824b03de)))))) (q (q (q (q (q (w 0x1bc38a85c91272 0x10fc145850a8b93 0x127c49883a910df 0xcbc02781970572) (w 0x42c51386e50a72 0x17bc301881f0c32 0x166c2ce859f0bc6 0x2d1c2e4410b882a)) (q (w 0x1a1c22043a98dc6 0x14e410f812302be 0x1324265849908ae 0x17943ac864b0606) (w 0x5e40bb817302e2 0x18d4312854f02de 0x1d542a8853f1352 0x8bc06186b50ea2))) (q (q (w 0x17d22e4c75d0e2a 0x126420d816f02ee 0x106e38a822f0186 0x17cc3128a5314f9) (w 0x164c2c7817302e2 0x48c117821f13d2 0x1d5c2b687590836 0x8bc35a87510a42)) (q (w 0x172421b875d0e2a 0x2cd429c441b8752 0x26a4312816f02ee 0x2b1c47b87590aa2) (w 0x1c5411780c30836 0x84c20dc3a90eba 0x164e256841a8427 0x172649989bf081d)))) (q (q (q (w 0x192c2f1c303081a 0x275450b875902de 0x1ca420a810b0c56 0x1cac35a87530ea2) (w 0x25c440a410b845e 0x164c3ab810b0eaa 0x106c109875b158e 0x1c54061875d0752)) (q (w 0x21455d410b80de 0x1a940f786910427 0x18942a785cf0496 0x2d1429f87df0b36) (w 0x8bc39585270e9a 0x1c5403785210eb6 0x45c4d443a9895a 0x1b8c08587150186))) (q (q (w 0x1d621d4c4ad0752 0x614446441b8936 0xbdc17c87590c96 0x11a420582dd112e) (w 0x212c1de83cd0d22 0x1cac3a985a110c2 0x1cac29689c3045e 0x42c38a822f0186)) (q (w 0x1d341d4875700de 0x48c08b89e8895b 0x1c5425681178dc6 0xea43ab810b0186) (w 0x1fcc20d8538895b 0x147c28c889709d2 0x18942f2844108ae 0x10542a880db0c6a))))) (q (q (q (q (w 0x5bc0f7875503d6 0x24e44ea824b0fde 0x1d4c37185230eb6 0x1c5411780c30e56) (w 0xea43ab806f0216 0x1264473441b895a 0xc0c1a184c9082a 0x5e432581ef0eb2)) (q (w 0x275450b824b02de 0x8bc061875b1272 0xea43ab810b0e2a 0xe3c256841b0a46) (w 0x24c55488028687 0x45c1a1852300de 0x1c5408583a90eae 0x3a40f5410b8186))) (q (q (w 0xd0e44b840a822f 0xbe444b43a985f2 0xea61d4840c8837 0xe54256c0a90cdd) (w 0x15e4205887f0c96 0x25da2c9c72b0ea6 0x16863ab8123055a 0x8bc484875b0a42)) (q (w 0x125a2f7c74d0e2a 0x146c08c8475058e 0x12642748a1b0a32 0x14fc29e853b03de) (w 0x10842a8862513a2 0xef438a822f0ea6 0x27d44e5442180de 0x1d4c290842108d6)))) (q (q (q (w 0x1b8c06185930e56 0x11a2210c10b1682 0x16822fac3dd116e 0x1b8c2f7875d0842) (w 0x30c2c983bd1682 0x1d3438a822f0216 0x168609188a68843 0x9d405187ff0cdd)) (q (w 0xf5c1ec8691116e 0x1cac3a9859307b6 0x192c18185c88c57 0x164c5a086e302ee) (w 0x10840b7872b0ea6 0x1086061810b0c56 0x200c3ab852112e1 0x29434880850fb2))) (q (q (w 0x1b8c20682dd0e2a 0x1bc061810b1682 0x235420c87568b27 0x2d643378205121e) (w 0x1d742ea85930c96 0xb7438a872b0ea6 0x30c2058363081a 0x10663a684210eb2)) (q (w 0xea41ce84ad0c95 0x12b6205872b0ea6 0xb7420c8527165d 0x12b42108759081a) (w 0x1b8c0bc80c30216 0x10843ac810b1682 0x2d042f786e28833 0x1d6a210c3bd0216)))))))) (q (q (q (q (q (q (q (w 0x83c2c344ad8dca 0xf7453984688b27 0x2a4051864b0d22 0x1cac3a985930cde) (w 0x192c53987fe8b93 0x9d405180a50cde 0xf6c1eb83d90d22 0x10842eac72b0ea6)) (q (w 0x1bc20c85c90eba 0x1ffa20cc10b0186 0x279c1c7442185fe 0x2d6432580a50b93) (w 0x17222f7c72b0ea6 0x17262f7866f0146 0x10642e485d5071d 0x131a061c10b0186))) (q (q (w 0x13ac350410b8d8a 0x17260fb86888833 0x21da2eac3c30ed9 0xafc29e45ef82ee) (w 0x18ae0f889ed0b5a 0x7cc343c181049d 0x165e13e85968d8b 0x54c3fc47538bca)) (q (w 0xdac32e415382b2 0x1bc20acc9dd0802 0x5641e986a3155e 0xbac174865882b3) (w 0x15442cd88548de3 0x19140fa863c8fdf 0x21861e1896a902b 0xcd643683350ccd)))) (q (q (q (w 0x21de32e81f70c89 0x21f6126824b02ee 0x1a7a453c3c30c99 0x1b6439e48e78476) (w 0x242212ac2550e5a 0x10a4285473d8476 0x7bc0f5490f885a 0x59412780db1223)) (q (w 0x2496235851e9227 0x14dc29d82bf1309 0x97c12c844c9253 0x173415b83b0925f) (w 0x25ae1e089030f7e 0x25b612587db11cd 0x324bbc9431641 0x3da4c2c0050012))) (q (q (w 0x97c00389a184b2 0x26fe10381a8934f 0x255a307c2910c1d 0x2b431f49c382f2) (w 0x9f448e49d1814e 0x84427d851a923b 0x7dc1b5851093bb 0xd041a4807c93cb)) (q (w 0x17262e486a293cf 0x27a64f781f71585 0x27be00280090ba1 0x27da501c0a71549) (w 0xc4426d4a058246 0x1cb44064a1b8336 0x2ab2512c7610d72 0x2b7c3cd4a3581c6))))) (q (q (q (q (w 0x1c9a51fc78f0f2e 0x293e38f872315be 0x294e39381230f35 0x1c9c3cd88530d45) (w 0x1c8c0918796954b 0xbac55a8aae9563 0x26163298984956b 0x196a256c4ad0eb9)) (q (w 0x23543ce4ac385d6 0x10643dc869a960b 0x254c00f80ce8833 0x2c5e1ad835f126a) (w 0x1e7a58fc4310899 0xbac4124b2d960a 0x1456948258ba6 0x154442d4ad381b2))) (q (q (w 0xd8414c83a490b7 0x116442d429986b6 0x29465288716965f 0x1f460bd87d11455) (w 0x249e422892703d5 0x3e60f380f903d5 0x2232531c49b14c5 0x126c4854b3185ea)) (q (w 0x27be34c89ee966b 0x1da2557c3d3155d 0xdb438a4b379116 0xdb43484b418cd2) (w 0x2b8c5434b458cbe 0x7aa5a9c7d5168f 0x1f125aaca8701ea 0x13942284b5f89d6)))) (q (q (q (w 0x176459785c088a3 0x5c02044e58b5e 0xa5613682948083 0x2d32514c3f31451) (w 0x9c436f4b4d87d2 0x2af61048abc8dbf 0x23fa54cc2631531 0x9b44eb43ed87da)) (q (w 0x15d6214857491ff 0x4f2093c0b5024d 0xc585413d816a 0x1596215856493af) (w 0x16a21f7c3ef161d 0x35425545a9816e 0x15a606a85688957 0xc022dbc3f10b6d))) (q (q (w 0xfac0ac4301908a 0x42e0d8810a82b3 0x2b12007c0b5001d 0x99436f43eb8016) (w 0x2a661368a988dbf 0x23fa4d5c3f11355 0x6c43db48ff853a 0x15a60c685688f6f)) (q (w 0x282a1f4c3e910c1 0x20f2430c93d003a 0x1dd2505c84d15c6 0x18144ba4ac58936) (w 0x16d451449758b9a 0x21345aa45b5897e 0x103c49983a295c7 0x1c521d1c8c1060e)))))) (q (q (q (q (q (w 0xf343454b0b94fe 0x2d5c2054b0f8e2e 0x213c4844b5787ba 0x21fa5b0c77b0ef2) (w 0x28a25b1c40b072a 0xbb45144b6585ba 0x103c442802896cf 0x2405d8a428053)) (q (w 0x19ea442c0d9000a 0x1c625b4c75706e2 0x2b0238ac71506d6 0x20a5b5c85b11aa) (w 0x2cb2041c40f152e 0x13c44064a9796d6 0x276429c82b9066e 0x262425c480d846a))) (q (q (w 0x297c049852c8973 0x22ca596c971006e 0xbe44118a73112a 0xc526893c9167) (w 0x13f627e84e6949b 0x1bbc0d683610896 0x29345488325148a 0x2936505844b8696)) (q (w 0xa0c08a845103d9 0x2a4449e864301ea 0x112c1a58a0b010a 0xf3455f41159416) (w 0xf6414a827488a3 0x24725b5c52707ae 0xdac3bb491d882a 0x1c9a5b6c79f0eb2)))) (q (q (q (w 0x7bc5054b6f8e2a 0x1c7c5af872496e3 0xba45144b738e46 0x2dde102866296eb) (w 0x19a25bcc0ad14b9 0x211c5bc4b7b8156 0x16c45af85ae96fb 0x211c45481aa96bf)) (q (w 0x1da2454cb5f0357 0x17025bfc8f90a56 0x2de20d5c1ab1152 0x6ac59988a98122) (w 0x2c140f78b7c9703 0x6ae0d58b8116fe 0x18261ad86091155 0x154403281791655))) (q (q (w 0x2cae4a185b2960b 0x128448486c70e72 0x10a4560845908c6 0xff40bc84bf097a) (w 0xde41b98b0507f2 0xfe62a885fd00ca 0x2b5c3ce860916d9 0xfd4481860507f2)) (q (w 0xf21fcc1ab06c6 0x1b4c3a28793034a 0x140c2758a63134a 0xf61bc8373085a) (w 0x1164304c49b0d09 0x1e6239cc7550eae 0xfda304cac10c12 0x93c51f86e91642))))) (q (q (q (q (w 0x109c0c981e703de 0x135426c80b904ae 0x1ce41ad83090c12 0xdac1b189e3007a) (w 0x18542fe859b06f2 0x240c30285510c4a 0x95e4548529007b 0xd6c3cb830913b5)) (q (w 0x2b5c3ce8b6d0a52 0xd8c1fc82570f22 0x6ae29283f50356 0x280c20c808516bd) (w 0x46c10f425782f2 0x142c1e883cf1262 0x1e4456b822f0a76 0x7fc12b86cf0e82))) (q (q (w 0x18540328b73152e 0x14fc2a785510c4a 0x1ab44c442578356 0x7fc25d822f0e22) (w 0x1f6c2b685090406 0xdcc2a885fd0b36 0x30a1fcc17906f2 0x95c1b1836b162e)) (q (w 0x12dc29c42578356 0x1e4c11789a909d6 0x1ba411587ae8c13 0xcdc2d685b3018a) (w 0x11643d387a90f8a 0xbbc178890f0c12 0x18942f2820303fe 0x2a5c3e088d70c2a)))) (q (q (q (w 0x2de2177c5510c6a 0x18540538419010a 0x95c5b9855105de 0x50410f42578356) (w 0xf3c28585391262 0x18942a781ff07a2 0x14fc54b89090c2a 0x1e443a086cf0aa2)) (q (w 0xbbe117879d15ae 0x10661e185bf02b5 0x6ac5b9825705dd 0xbbe117872484af) (w 0x16fe28384eb0496 0x1c9452787c909b1 0x14ec1e88a248c13 0x2504117817f07d2))) (q (q (w 0x149c2df86091352 0xde41b9803d13c6 0x30c1b1835b0612 0x189430a859b06d6) (w 0xf648186050aa2 0x16fe0f6805912a5 0xf411784eb1635 0x179441d871f0f26)) (q (w 0x9dc2a886350c4a 0xd6c2df80db06be 0x95c1b580c306c6 0xfa43b4403d8356) (w 0x8bc3e187970a4e 0x1e443918ad70f3a 0x9dc2df80db007a 0xdac061835b06be))))))) (q (q (q (q (q (q (w 0xf60d5825706c6 0x26d212bc8ad0b5d 0x5e412b860988b2 0x91c304471180ca) (w 0xcc32a4609965e 0x1c4459980ad0c12 0x23e429187688c13 0x1ce645685c08e23)) (q (w 0x1c4405680330cb1 0x182601e86090e72 0x5e41fe85a304ad 0x6ac304806507f2) (w 0x7ac37489c084af 0x269421380db0b66 0x1e9c3d4843f1076 0x222a1fcc9e308b2))) (q (q (w 0x1d943c7822f0786 0x2de41fc43fd8e3e 0x17f431285e507fa 0xdcc2a886350b36) (w 0xd8c1af827706f2 0x95c290836b0186 0x30c1ad83210dde 0xf4304836306d6)) (q (w 0x120421f42578356 0x18942f285030a7a 0x23742a8863507d2 0x8bc1e185210f2e) (w 0x95c3c887230ed2 0xd7c184832104ee 0xd8c1b580c306b6 0xf60d5803d0c12)))) (q (q (q (w 0x6ae04880870ba1 0x30a12bc0910b81 0xfe61b1836b06b6 0x1db21fec0931079) (w 0x6ec3cf44818a56 0xf424085510ba6 0xcb40da81a48377 0x235c4b5859105e2)) (q (w 0x280c5ae8b4d0496 0x15442cd822d078a 0x1a8a0d2c7df0b9e 0x1d2436b81a5010a) (w 0x1e7c3b687270f16 0x24c01e81bb0bb2 0x17620d2c03d0bb2 0x29c35181bb810a))) (q (q (w 0x2a5201ec03d034a 0x696194826b0672 0x2de05b80b909b5 0x135c18a82bf033d) (w 0x2b1c11b89751216 0x18d43038903095a 0x1d4439485510c4a 0x213c39e419f8eb6)) (q (w 0x67c3df43158d26 0x1d6c3ab83c3082a 0xdac1b983790eaa 0xc4417d419f91f2) (w 0x1a84169869a85f7 0x6960d28a108903 0x2842256c2030d0d 0x8bc20c44db926a))))) (q (q (q (q (w 0xb4c2d8441989d6 0x1abc20c85b08a07 0x14e40a389308833 0x8bc4d489e30a16) (w 0x18542cd83cf09d6 0x235c15e85510c4a 0x1d9435c872d0f82 0x5b20a3c76b0e2e)) (q (w 0x210a074c18901d2 0x1f542ca45a38952 0x15442cd824b03de 0x79a304c717045e) (w 0x23418a405980b2 0x8641fa819f0ed6 0x234048883c811b 0x694061408d83a6))) (q (q (w 0x10642ca419f86d6 0x23447c8146862b 0x2a4402b83f8828f 0x2340a3841986d6) (w 0x22448285d0811b 0xff406141478126 0x23404a814706d6 0x213a0a3c529011b)) (q (w 0xc541fa88d7010a 0x149c0a38419028e 0x51e292808d811a 0x30c1b588f90c11) (w 0x20f40a3c147011a 0x1bbc27e81e6862b 0x51c18a805500ae 0x23429183e5011a)))) (q (q (q (w 0x18f2046c08d0a42 0x6aa0a3c0ad0156 0x140c2ca4315814e 0x67e18a819f0b5e) (w 0x21405384810d25 0x67e046819f06d6 0x67e0cf88ad1521 0xb6c15685210bb9)) (q (w 0x165431b880904fa 0x67c4568a910b5e 0x106605385d0833f 0x2340cf80930112) (w 0x120620a89f6833f 0x2de4042803313a1 0x7a2046c19f011a 0x148c43d419f83de))) (q (q (w 0xe3c0f4c52b0006 0x24f427181ec89fb 0x2cfa281c4fd0036 0xc430460988b2) (w 0x13f40f485030d0f 0x13f61f8876883d3 0x288a281c3f10c99 0xc9454846b987e2)) (q (w 0x148c551838f1422 0xe24586471183d2 0x1ce61f9875c8e5b 0x1cf60f480931189) (w 0xc1a3a0c1e907fa 0x15c0d247a791fe 0x1c443a0838f1422 0x10c4320471183d2)))))) (q (q (q (q (q (w 0x10cc2624641927e 0x8ec40b47418862 0x2186206810c9087 0x2c462487b8772) (w 0x1cf639e838e9153 0x1c5a462c1e907f9 0x2c7c447493587e2 0x108c20787ed111f)) (q (w 0xe3c38885230a4e 0x226a3f6c10d03d2 0x9d43f6839908e2 0x43443083d907ae) (w 0x22a4461838f0e22 0x2dac206447183d2 0xe3c46188a908e2 0x11c638881e9021a))) (q (q (w 0x11c23f6c1790975 0x52c099489b918a 0x21cc5968029092e 0x24407780f300c2) (w 0xb441b0883d148a 0x22541db82c7059e 0x434207838b070e 0x226c1f588b103d2)) (q (w 0x218438884710696 0x20f404881148053 0x434014840f0712 0x186388847103d2) (w 0x26ca08ac3f10d25 0x11c41a583eb0e82 0x7b20a5c061021a 0xd6c1af84e30892)))) (q (q (q (w 0x282c1ef844a858f 0x23d44b182c7112a 0x52c01485210a4a 0x1d04238834b07d6) (w 0xa60308711021a 0xdc0798a45115d 0x7a4086838114e6 0x1c441a583eb0052)) (q (w 0x7a445a40299162 0x1cf4462802906b6 0x186205810c8053 0x9d20a5c8590a71) (w 0xe241c3878d0e96 0x143c0fd8af083d3 0xb1e086836311de 0x210a224c2050f61))) (q (q (w 0x2c457444b8d72 0x29431e4471800e 0xd8c290844a89c7 0x4341c588bd03f6) (w 0x28c43180291176 0x112e086838b117a 0x205a388c0291541 0x1a6439ec23b0146)) (q (w 0x13ac39e4843959e 0x1c00587470ba2 0xf6c1b188430c36 0x2bc40fd8523021a) (w 0xe041ec81e90716 0xfc43b3461b821a 0x277c44586ca8e7b 0x210c3d884fc9087))))) (q (q (q (q (w 0x13d427982cf04aa 0x167440f853d102e 0x1864288823b077a 0x45405188e50b3e) (w 0x22c4238889507be 0x186c43181fb06c6 0x1c44086838b15e2 0xf7c08a844b10c2)) (q (w 0x4344588471112a 0x95643087110c36 0x6143d982ed0a95 0x95612a8af28897) (w 0x1ba2a5c0930bf5 0x2274206459f87e6 0x954461838f1192 0x2a431f4255821a))) (q (q (w 0x138c32f45fb8146 0x1964054867c89c7 0x2ec063847c8c37 0xfc61f8876a88fb) (w 0x43412a8387081d 0xc623d9c38f0f63 0x1eca40bc23b09d6 0xfcc3ad48438a46)) (q (w 0x98c163871087e7 0x232a163c26d04d2 0x131446783f70a4e 0x185c40f85370932) (w 0x210c1f984eb058e 0x2bcc46382a3077a 0x1ce43d98255021a 0x6144ae42558f62)))) (q (q (q (w 0xfce11d888a858f 0x2112388c0a90019 0x1ce606b80d1042a 0x1c2434488530ded) (w 0x1ece59f86568f63 0x167a421c46b138d 0x2166295859f8052 0x1a2c39083f30e45)) (q (w 0x113c0848a9a87e7 0xe3a084caf708d6 0x954086840f0712 0xcec448425590f6) (w 0x22c41c7847104ea 0xe3c3fa82550592 0x26cc086486184aa 0x21ee23888b1071e))) (q (q (w 0xe3c3778031115d 0x22ec0fd844b0a06 0x140c53983810052 0xe3c12a810d0896) (w 0x22ec0fd84711162 0x21ec27e88630052 0x102a377c73d10c2 0x1bbc45e88918716)) (q (w 0x1bbe430838f021a 0xe04539844b0a05 0x95408681fb00c2 0x22ec23888b1071e) (w 0x1a1c45a45038052 0x22f444dc38b06b6 0xe3c08686ef0a06 0x218443d84fd10c6)))))))))) (q (q (w 0x224408644fd8e7a 0x1bbe1c4840a8a07 0x21841c7810d09fa 0x26ca39ec52309fb) (w 0x434430c2fd113a 0x294555487b84aa 0x29cc34f86591123 0x4341de83d707b6)) (q (w 0x22447343d784aa 0xe04539861b12e6 0xf5c03083630716 0x1e7c3ce81f715ae) (w 0xa4086887b0e16 0x13f439e882304aa 0x7af 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14942159955973048975366),(2,1026919682631073927),(4,1026919682631073939),(6,80274013601808),(7,3033037474736217297269997036726999104165707793),(16,123159598211216),(20,1499231),(30,74962256289190918019096670),(31,13577348635934797389871),(32,14027128969),(38,6937420966373282454330931436748870),(41,116560246309013),(44,116010826260627),(46,8117414168678488023180),(48,14765719647),(50,11677712430),(55,117660227911766),(65,557138306461838821665126088838),(69,963873135131672662),(70,74961887142613322434355294),(71,4280068013498871275549),(88,9798991907),(91,203417369329699),(93,106663836270726),(94,106664104706182),(95,106664641577094),(96,15234908294),(97,14362820694),(98,14905419600110310195234),(99,106663970488454),(100,106664238923910),(101,106664775794822),(103,73148498426729119146459270),(108,107214464712872),(114,10846928735012546469894),(115,10847144907794660253719),(116,1085468127255675049),(117,1040428282691272873),(118,68915671629080378624761991),(123,8523413684433464967302),(124,599232499111769452597506064552),(125,1035927981128999046),(128,7302553858654636807934968194465862),(132,75264524655623515695136942),(133,75264524646595972656660652),(134,1835103),(135,1085495067505270953),(137,900821639964467334),(138,119857237188636),(139,101167352111273),(147,247605539200129040543652315146),(148,10994736874783114616842),(153,102266259734699),(154,128654538801323),(155,128655344107691),(156,128655344124075),(158,247606446115881703097323814922),(162,25942769225122153660684405521167855167062856171549),(163,83572548182049),(165,522476934429868064),(169,1121528813870096557),(172,106394622413788640529014816),(173,1711431636585504828),(186,13577348635934796931113),(204,3948026603128125538351),(207,100617259786279),(208,282280554095039643588122443794),(209,2312442300355490579888528234397714),(210,8929260079450915225734),(211,101167352160403),(212,133603012305077),(213,12550455324),(215,837769598330101906),(216,16175112368),(221,136349979033720),(223,100066095317046),(226,118761685950611),(231,1121523863249158325),(244,8302012232500166361208),(265,873799495061987485),(272,51681006338090),(286,12685099164),(287,436900844592824345),(298,1704031),(299,131953945788528),(304,14794739153262386675778),(322,117661167575174),(323,126457260597382),(330,1085496168560730313),(332,9150593985088197378200),(333,15638126793),(338,75264524628598617919791298),(339,128108541165735),(344,122407687177019236001398790),(345,14631403723),(348,1630361895557636173),(352,123709488152729),(354,14631444683),(355,202317723697169),(361,517970588104065111),(375,133053390143549),(381,111829881547431942942285874),(384,75264561576132708304052391),(394,102813330579489),(395,916177787583101432530488442964),(396,522468138336845856),(401,1035948325248065670),(403,1089990970954121427),(404,1089990970819895442),(410,136351656902713),(414,134706416476340),(417,9187505493132220924098),(428,14497276099),(447,2434136767347830231678982132613144),(449,9187505488733838868674),(450,8412692696941886718105),(455,14631485535),(463,9187505488733100589209),(465,74962256266689966742110352),(468,9187505493132220842129),(475,16242155731),(491,9150639028231497187423),(497,123160135155868),(498,15705358563),(500,63778184716348),(501,1597526),(502,1585333595798052896),(503,12323479010000729989200),(504,133055537627231),(505,114856808354489730037678138),(507,14020070494803673833564),(508,945858184450154585),(510,120410953146502),(523,194620672491619),(524,702641815212007457),(525,75264044999737504878313617),(527,134706416484532),(528,123708548259985),(529,16242262243),(540,14497275975),(546,891425031574052344718489354278),(548,72846488431799447536795673),(549,508965585523253265),(552,14020070494802197045277),(562,13282160193960348811304),(563,13282196222757367775272),(564,9187505493131415535773),(566,72846193360509896266252482),(568,14631329887),(569,1121530463137489065),(572,1080992019110232232),(573,1117020816129196200),(574,74962256293718161173397638),(576,13355960682153648021546),(577,940939005888312295069405642795),(581,1914089222441615402),(594,13429734148749316948012),(597,75264524556531677361733805),(598,1441218403963764753),(599,131957301846188),(604,284383374390356128959444418741978210379772631227629602),(621,8486470648443270488198),(625,702645114417455128),(626,614090803520885367226025836600),(630,549957784193497929607120731413282958934050),(635,13724918087124272185396),(638,15705260127),(639,136355885252788),(641,120960708714591),(642,940945655496914586780666634288),(671,3539038),(672,2028456387322249135360833805762570),(673,963869287847886934),(674,14315123789751604543522),(675,15089887040847405711394),(676,3449143),(677,15369724038),(678,2842939),(679,3547451),(680,3383390),(681,508965588342390826),(682,3514641),(683,616567892931491474929736138946),(686,3514653),(687,3547421),(688,3318049),(689,2271889873848535090615370251567138),(690,277331515939561726010775109666),(691,14794739135668052885538),(692,9187564032778806075537),(693,3187043),(694,508958438966288416),(695,3186983),(696,616566985867583821208428699680),(697,522480785271013458),(698,297137347494716228791800496162),(699,3350827),(700,132506252443793),(702,2482270),(703,3468348214512737181738),(704,3547439),(705,1396182408629731366),(706,14315123807345938333762),(707,1121520015294005401),(708,2629943),(709,3121473),(710,3547447),(711,3383611),(712,51681073520690),(713,1121520015293997209),(714,119856566419546),(715,13208332681419566800943),(716,9798991973),(719,14362820703),(720,481918149437292591),(721,9150670557278186627245),(722,3547457),(723,208914994790459),(724,2028404386284037923462673126735878),(725,3318099),(726,14942313105852063088706),(727,126453636186214),(728,133050705952882),(729,15052993570294320398402),(730,4169432591650293153840),(731,6107512902),(732,3514703),(734,3187027),(735,1089987120784138406),(736,131951194325104),(737,36574286111353832382849049),(738,3449175),(739,3514711),(740,1116992773615460380),(741,3383643),(742,3416411),(743,3514715),(744,85771705958428),(746,1117012562409168989),(747,3514721),(748,136349240836216),(750,128652659441770),(753,8892357587951123038353),(754,3449191),(755,3481959),(756,8412544060559849750675),(759,11806461172968749006865),(760,3416427),(761,3481963),(762,75264524628598619060584605),(763,1950117466483327023),(765,85771570913305),(767,136352528539703),(768,1085494518957400233),(769,3383667),(770,3416435),(771,3449203),(772,1657391190909968401),(775,2434178864865653283477311055216692),(777,508960090381549642),(780,3449209),(781,1080947483117223969),(784,122408203798455938494070850),(785,12322906983029065572432),(787,14056927944257194131544),(788,51681073520682),(789,34711779049106740402409148945044988408885317853218),(791,62128917282904),(792,833263249520951440),(793,508965588073939004),(794,3440734),(795,3473502),(796,1085496168560664777),(797,1657386792460812368),(800,74962293200719307437867208),(801,127008090284167),(817,83572682702872),(818,9187573052624927908041),(834,4464634545524142047326),(835,133055538454663),(850,940939013525358918276846411805),(851,1121530461929537689),(853,100065357119542),(855,102264380375098),(857,1026919683100868776),(859,106664910012550),(860,1089990964712218719),(861,123155101302880),(863,102265118572602),(865,15101198429),(866,1441182120080048145),(868,190222692999250),(870,1441184320109936669),(872,9187564044322335940742),(874,2842718),(876,58830046847058),(878,8560329705972183711912),(879,8892389116998885998797),(880,1121523865060548665),(882,1711434386572542012),(883,15369437304),(884,15089945614031377539106),(885,127006881923177),(886,4243233078744483184682),(887,136904298954967),(888,131951059804241),(890,111838699131638170830815314),(904,657604719426150425),(906,8265105217604838694970),(918,136904567431383),(924,136904567079064),(926,16309370975),(928,16175112400),(937,15532622434706970304559),(958,1035926881885814886),(977,1094495120404390089),(978,95667176218673),(979,9187568551772603121808),(980,196819561537571),(981,1026942225639678146),(982,9150621011627119288416),(983,51681073430560),(984,94909310753744483003056175),(985,13577857559735456055400),(986,1094503917638443206),(987,8892326058356624605360),(988,13872496542763753201752),(989,63144820470472317848695823777978089506),(990,544999332895195192),(991,436900847076114464),(992,436900846807679008),(993,4243233078744483151910),(994,4464634545523806421080),(995,1855549574715605048),(996,12281389107),(997,74962256293719262832951494),(998,581900735574752482063663251626),(999,1414193508939948087),(1000,508963938806128657),(1001,487304290122605574901487157182466651111458),(1002,133603012305043),(1003,11142297321521979711530),(1004,4169446089802912235567),(1005,1441214006924009504),(1006,8855419025868775497821),(1007,3506270),(1008,423369154989801494),(1009,1080949679992578107),(1010,1360145915297792047),(1011,111225640025567413313937456),(1012,1020099166546597750554042433568),(1013,175925820325936),(1014,1657386792527921199),(1015,423369154452783121),(1016,226503153811488),(1017,132506722082992),(1018,14430118089),(1019,2629947),(1020,1121528814205984944),(1021,1044962122311065775),(1022,1121523864993988761),(1023,123709018415257),(1024,3121505),(1025,117657543163990),(1026,12550455386),(1027,3579078221850168655904),(1028,3481935),(1029,132506252411081),(1030,284382826316084952122706882718765975769634922863804445),(1031,3481903),(1032,1878064824006098994),(1033,7822338331541016559750),(1034,819738704729284624),(1035,4464630030376152334365),(1036,463922442357047343),(1037,1117010367546572857),(1038,127005875388591),(1039,3416445),(1040,1117015865104793657),(1041,1761475),(1042,1589824001084571665),(1043,2892111),(1044,9187528005075795230806),(1045,1085494517078286505),(1046,8486484121853924925523),(1047,8929260079443331440723),(1048,51680267993117),(1049,1035930179346415677),(1050,1089973374874959933),(1051,1089990971155439762),(1052,128653330300989),(1053,13208413754460270542886),(1054,118209782104198),(1055,14832533653),(1056,8634085096041432768608),(1057,75264524642109967430238402),(1058,16711983288),(1059,102816686727315),(1060,132505715417264),(1061,3481969),(1062,12349530259),(1063,123159933321309),(1064,1414189110893436975),(1065,1414189110826229789),(1066,1441182670238515217),(1067,423364756406353958),(1068,14698594399),(1069,544992735825428536),(1070,130307833077932),(1071,4464634542775094181944),(1072,72846193360509346443305154),(1073,136354072559711),(1074,132506990542897),(1075,1360145915297783846),(1076,101167351095335),(1077,1666398390298755122),(1078,136349642858551),(1079,931039112868096016611281748041),(1080,11437499272096421175334),(1081,968389380887863440),(1082,1414224298956513335),(1083,1116992772810154000),(1084,13872496541113814548536),(1086,96723215973965194959642656),(1087,8892357587952868163778),(1088,1914089222441812010),(1089,13208918158718316372038),(1090,69823878815973622005727400),(1091,131953073455153),(1092,131951059410991),(1093,1711429987989159996),(1094,1657386792460615728),(1095,9150666051479267909830),(1096,522468138068189201),(1097,74962293209726508034818248),(1098,8412728726839155589314),(1099,9187505493132019597506),(1100,68916926151810173283926210),(1101,8929237561452778430559),(1102,8412728729038447247554),(1103,13872496542762007986201),(1104,136903694680169),(1105,136903694032953),(1106,75264635363109006095352008),(1107,981863890114289680),(1109,1035928531555958918),(1110,1035928531287302278),(1112,15369715807),(1113,1026944424528715921),(1115,8892357587952331268290),(1116,1121529363693240532),(1117,119858982019126),(1118,119856968753176),(1119,15101264077),(1120,1117016417008984216),(1123,15101296841),(1126,616566985867583821208428707872),(1128,1855549574715605080),(1129,123709823754385),(1130,544998783139381304),(1131,436900847076180000),(1132,51683221266514),(1133,1085489020191482032),(1134,53332421525578),(1135,247615514018863101733507317766),(1136,127007620407462),(1137,136904298914002),(1138,175925618802717),(1140,1630365194696540234),(1141,1121528813870252208),(1142,2028466291749516060052333485178886),(1143,8412728726838417309849),(1144,132502963167313),(1145,931027632500442595834974175257),(1146,8892384613399460028624),(1147,508958438899179552),(1148,53332421574688),(1149,13577312604388663763017),(1150,1585329197751697440),(1151,136905439715529),(1152,995348850271780896),(1153,3407966),(1154,436900846807285789),(1155,32644576221327636767703069),(1156,544998783139414076),(1157,63778922938460),(1158,226507180834876),(1159,206716307021912),(1160,12282282041),(1161,11807276394870114476064),(1162,1121530462130856089),(1163,172627285393437),(1164,1121523865061089449),(1165,1121523315305160857),(1166,108203325485551235583762519),(1167,8560329705974331408578),(1168,118761684885575),(1169,1121530463808970968),(1170,1121528813870317752),(1171,75264561576132708304085172),(1172,63140682836628136580608174587552268354),(1173,8966176092743229816966),(1174,123709823844433),(1175,15571148995),(1176,2454431560583041301546289728946210),(1177,15101239504),(1178,119859250454586),(1179,1121528814205984976),(1180,2629726),(1181,508965588073840688),(1182,14430126215),(1183,1085496168627699916),(1184,1441218408795824169),(1185,1842027227269890082),(1186,15101263953),(1187,58830181072987),(1188,121503216287835),(1189,3984920108318981578781),(1190,9187573055923462799573),(1191,12618090910408166268950),(1192,508965588745044048),(1193,1089973376687325330),(1194,123708816728209),(1195,544987235649716256),(1196,2312442300053332916468614301057042),(1197,127000640020519),(1199,119859250954375),(1200,145657470096019569166547312004427082432546),(1201,75264524655623515829674192),(1202,12618090910408166268998),(1203,9187573055923462873301),(1204,238048294404128),(1206,11806997156850347401248),(1207,14020610977884839313457),(1208,1089998115900416135),(1210,1032477055856009047308482863186),(1211,247617327739620402908436430882),(1212,596757225045801650684908077250),(1213,1121528813870399686),(1214,14020043460559512240179),(1215,2028466291749552949036331521163270),(1216,247615514129584100224161562642),(1217,1666466560019808338),(1218,810742502202146832),(1219,75264524642109967228797122),(1220,279807395206457740615961870370),(1221,4464634531776957775897),(1222,14497275987),(1223,1085496714625130601),(1224,14020647011079904788537),(1225,9187564041576979857602),(1226,9187582063672540201140),(1227,66498742345067553988214924),(1228,9187564045425673085073),(1229,113652604392412726822567977),(1230,132506990485703),(1231,1711431637659377756),(1232,8523413682784197525638),(1233,1085494518957662409),(1235,127006680727726),(1236,51681006321696),(1237,190222693007451),(1238,1085495067505197165),(1239,1121530462734844057),(1240,202317723664461),(1241,8892357587952868188354),(1243,931005871208383140415272714336),(1244,118761685917897),(1245,127008090284233),(1246,14020646993487718981692),(1247,133602945179801),(1249,4464621024276342235168),(1250,1585320400987529296),(1251,8560329705974532849858),(1252,9187568547375831818456),(1253,75264561580636860640370904),(1254,1121529364297220297),(1255,9664774191),(1256,85771571437601),(1257,175925820325920),(1258,175925820260384),(1259,972892429752672403),(1260,1711427238203187229),(1262,1121529912375025817),(1263,299615645683329272013247643682),(1264,3984911084076289884192),(1265,175929981050912),(1266,13872496536165609562167),(1267,121510330310792),(1268,9150404814659709632569),(1269,8412728729037172129949),(1270,14905419600110645796898),(1271,810742502202245148),(1272,72846045714490915384860847),(1273,282280555164959807612756787240),(1274,616566986015765833424005963970),(1276,102816552108086),(1277,14497276039),(1278,614091105752709613889171071176),(1279,100063209406518),(1280,8265118744350733107257),(1281,436900844861259805),(1282,13355924648408021164079),(1283,238047489024042),(1284,8929260061856581927058),(1285,14429913271),(1286,1711431637256339501),(1287,121510465020114),(1288,126458267320454),(1289,4169446089802912104465),(1290,127005942538415),(1291,1441184319505956881),(1292,1657439569421631536),(1293,111829881506892948957519927),(1294,8486511180284925698087),(1295,1121528813870399654),(1296,1414162722278776874),(1299,13651113095330943262770),(1300,183625354764368),(1301,1657386792259026961),(1302,51680200966182),(1303,1008885488952279121),(1304,123155772080189),(1305,12986944728738331623453),(1306,108203104088588605979025455),(1307,9150675030637351862389),(1308,8412526042313250930856),(1309,837768498281513018),(1310,1085496168627437740),(1312,8892204438074592379026),(1313,1040455773099180166),(1314,12282282131),(1315,1094503917571063974),(1316,123157852766304),(1317,123154295685178),(1318,74962366974176555580186780),(1319,931005871798895159290219675704),(1320,8265123232005697019962),(1321,9150639005135377129515),(1322,1504261105521393734),(1323,100953939833754847493619766),(1324,1013422628717961364),(1325,1094501167717834886),(1326,11745247248),(1327,118209782104209),(1328,119857237205085),(1330,1089950282781990928),(1331,1013429777423040668),(1332,8486321992267675230262),(1333,1035927975692394550),(1334,121510666248348),(1335,15101296729),(1336,15100256345),(1337,8412728724089973784721),(1338,1062978720112394410),(1339,599232500292505206097327055048),(1340,1117024664621359272),(1341,3947873480190837784623),(1342,13355929156955920621615),(1343,9150422813659485626426),(1344,9150548930945954291766),(1345,1117024664621293736),(1346,9150269687976640061527),(1347,873799495061749894),(1348,1612345848116207654),(1349,131955691233424),(1350,120409543729286),(1351,1103483076057931942),(1352,100615112933462),(1353,14497276051),(1356,132506252288153),(1357,1121528814071316649),(1358,1080963972637270070),(1359,8412728725739174199490),(1362,94909827478753528008081455),(1363,1504258906900848657),(1364,8929061901823173083271),(1366,13208386729564038815782),(1367,702640713217318993),(1368,8855491099955487432747),(1369,133602945056915),(1370,8043483056850581823569),(1371,13208413754460270682150),(1372,1121530463808970936),(1373,873799495061987474),(1374,136904768413877),(1375,14020070494802264154141),(1376,9150675058121249792105),(1377,1089950282312065105),(1378,1053965465691201632),(1379,1089988765688963158),(1380,1058442681200779430),(1381,13651113095330339184727),(1382,68917073748281861346967709),(1383,136355684065397),(1384,124806650757288),(1385,1026919682631073959),(1386,1089950282312196177),(1388,1089990967061004381),(1389,247610677466957843638193053736),(1390,1116992770998689846),(1391,13872496542763753201720),(1392,16242204859),(1393,127006613635255),(1394,136903225057464),(1395,1612345298024849446),(1396,1121529363692978356),(1397,511804786775567017320404041085301027045410),(1398,11437499272096421175318),(1399,1121521114201645228),(1402,1053941280395296874),(1404,1008926170479853643),(1405,96768767647783),(1406,1008927826593251472),(1407,8265123215512351850589),(1408,1008905284121591904),(1409,66498447197157976588845200),(1411,1441214007192444960),(1412,11437247068317056942099),(1413,9150548933144977547322),(1414,16711983320),(1415,981886983817895994),(1416,91282533493058972573630511),(1417,9150688561780017922200),(1418,508965588073578513),(1420,14942313113000029519938),(1422,2434178864865948503441732438204450),(1424,15052993577442286829634),(1425,123626685103568789487026210),(1426,1040455773099450534),(1427,127008761364646),(1428,8560329705974331482306),(1429,247613398103517356857493880866),(1431,4464621029226762141752),(1432,13577312603838504894481),(1433,508960090515767328),(1434,522479686363365468),(1435,114856808282388700995469372),(1436,68917073725759463754014865),(1437,8412728726287990104209),(1438,8412728714190879137937),(1439,202317723664401),(1440,7896044216647773003834),(1441,616567590700032066023480500418),(1442,7895909108658951888924),(1443,106664977424530),(1444,8412728726289198366865),(1445,18777373921608059924081185396179214370),(1446,1558298803491717149),(1447,10884029392041627942946),(1448,224307486441571),(1449,133603683401911),(1450,1040438178900009106),(1451,1013427026764472460),(1452,8412728728487013326993),(1453,517965638221127735),(1454,3579091738697773875229),(1456,614091407762758516924031418428),(1457,8892357587952868016281),(1458,183632468435031),(1459,1504264404861640721),(1460,8634040080387332194393),(1463,9150593984536695742522),(1464,14429904953),(1466,1504264404861722711),(1467,684627416702722105),(1468,96217066119201),(1469,837753100084658209)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2575367,get4 s2575367 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2575367 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xef41ed88910d31 0x14ac38e4659821a 0xd8c33b80a91316 0x194c32c840b0a06) (w 0x27a42918303159e 0x34406a878d0f0a 0xa408683d701ae 0xd5a1ebc4fd04aa)) (q (w 0x101c44e83b5052e 0x19fa1dac255021a 0x196632d87990896 0x223411781850c8d) (w 0x187440f884b0a72 0xb74275850f0c2e 0x1a0230bc49b04aa 0xcd430b865d0896))) (q (q (w 0x2a44c5444b8052 0x19ec32b872109d6 0x29cc32c844b0f36 0x102c19a83630702) (w 0x14ac41183b50a06 0x13f412a8029021a 0x152a1dac73d07ae 0x9b413883070062)) (q (w 0x9541eb84b1076a 0x1e8c47f43b589fa 0xd645868255113a 0x102c1ebc10d0712) (w 0x4341da838909fa 0x9d21dac4fd10b2 0xed2225c7850e86 0x153c3e744fd8a42)))) (q (q (q (w 0x8d41f886e50c5a 0x22ec1de811509fa 0x1fd44f541158052 0x11c44318935022a) (w 0x954086838f1162 0x238a08ac3b50a4e 0x11c43fa82750676 0xb24086838f1162)) (q (w 0xf5c2cf450384aa 0x1f3208ac1150a06 0x180c26b841310ea 0x143c30f86150a9e) (w 0x66c03083630702 0x7ec27e83f10d72 0xed412a810d10c6 0x22c41c788bd022a))) (q (q (w 0x24d401488bb08e2 0x454086838f0dde 0xa429383b48053 0x226a014c3b50a52) (w 0xa4086838f09fa 0x138a014c3b50a4e 0x28c34540618bf6 0xa42a8410d8cd2)) (q (w 0x95659b8766822b 0x27ec2ee86d90b29 0x14841ad8309064a 0x18944b787ea864b) (w 0xe3e2a8822f0b36 0xe3a192c3bd0649 0x19321dac0291042 0x2b432b43d7815a))))) (q (q (q (q (w 0x11c601489a887e3 0x101c3db84e382de 0x172c4d544fd864a 0x5bc4ea859b0a07) (w 0x13f41f082c90f6e 0x13f61928341077a 0x255c4498a4d0dfd 0x1db44f582cf02de)) (q (w 0xe241c388950f6e 0x13f43af8763080e 0x13f601483250a4a 0x1e6c33d82cf0891) (w 0x101c1c4838b112a 0xd8c29087750f02 0x2752224c32509fa 0x252227ec16f0b4a))) (q (q (w 0x162c4e9454b8052 0x126c102869313b2 0x1da43b6867113d6 0xe241de854b0ec6) (w 0x274a2a8c3870716 0x1e6c33d82051272 0xc941c4838b0aa2 0x28022a8c0290a42)) (q (w 0x16944e981ef1416 0x1ddc117888b0c5a 0xc941de85510eea 0xe3a224c4490a42) (w 0x28c34e45518052 0x293419a85508b17 0x1edc4f584c31126 0xe2c1c3874111ea)))) (q (q (q (w 0x14841de84070712 0x192203c3250a4a 0x2c040f7818714f6 0xe941da89bf1416) (w 0x5bc11785210eea 0x28041c743a58052 0x4441d285151416 0x9a416488f50f6e)) (q (w 0xef420383e10ee2 0xa419283410a42 0x26ac01486d48223 0x19c40518692871f) (w 0x112a1dac38f074b 0x8bc1da83df0c66 0xe1c1c58341077a 0x27ac2c543b58052))) (q (q (w 0xe1c1da87810cf6 0x140c31243b58716 0x1dd43bb822f1116 0xef408883b50ebe) (w 0x44619284490a42 0xed601483631201 0x195a203c22f0b41 0x101c2ee80ad0062)) (q (w 0xa40428b7900ca 0xfd41f183b50893 0xb2429087b702de 0xc941a083f507c2) (w 0x8bc12a43b58222 0xa41b188d684ab 0x2de4018888687c3 0x112404286130b82)))))) (q (q (q (q (q (w 0x189c12a4449855a 0x177212ac0290ed2 0x195c261c031010a 0xf8412a8449015a) (w 0x14841de83b506c6 0x44419283f507c6 0x29344ab86f68223 0x1eac3db889302de)) (q (w 0xe2c08683890e4e 0x2254167838713d6 0x95601485250e3a 0xfcc31685a511c9) (w 0x434345820504aa 0xe1c4f587270cd2 0x14841de83890716 0x1afa12ac5250e3a))) (q (q (w 0xed605686470062 0xed420085030ba5 0xef412a83e30e32 0x1c8438b832506c6) (w 0xa429281110a42 0x202c4f541119046 0xc961f8877484ab 0xed617588250805)) (q (w 0x193a1f0c4fb1245 0x51e0a386730152 0x28b21f1c0ab0d75 0x236a1f8c02901c6) (w 0x251c3ba43f38592 0xb244fe44498052 0x154623b89188a07 0x22922c5c2ff081d)))) (q (q (q (w 0xa43df459f961a 0x180e56287768bf7 0x23a2309c08514bd 0x5bc0d84617855a) (w 0x189e0ff85448c3b 0x1a4a316c0a50c99 0x5e41244633814e 0x18bc053869e8cb3)) (q (w 0x1eba317c02911ae 0x104c30b46b98052 0x174405186628dab 0x1bbc01880608ddf) (w 0xa42be46ef8122 0xa415683b48afb 0x6340c78a3a876b 0x1cf619d8a0e831f))) (q (q (w 0x1e8e3c880e30e15 0x255a31ac0290c69 0x29c34e47af8052 0x1a7c05387768f7f) (w 0x1fd608a85d28f9b 0x29da410c02911b1 0x1cf6088835b0e7a 0x20964f58acd1375)) (q (w 0x10121a7c029069d 0xa420044058052 0xec601483b08803 0xeb21d7c029075d) (w 0xa420143ad8052 0xffe01483fe8807 0xd521a9c02906a5 0xa41a843558052))))) (q (q (q (q (w 0xece01483b286a3 0xb5a3f4c0290fd1 0xa416c42d78052 0xb5601482d485b3) (w 0x20c216dc02905b5 0xa446b48318052 0x218e01488d490b3 0x23a3f0c0290fc1)) (q (w 0xa43de408f8052 0x1a1601486848f7b 0x240a29fc0290a7d 0xa43ef48758052) (w 0x18de01486368fbf 0x8822e1c0290b85 0xa402642218052 0x1a9601486a4809b))) (q (q (w 0x15c243dc0291295 0xa448345718052 0x226e01488cc9123 0x1f02032c02900c9) (w 0xa44a847c18052 0x1f0e01487c2914b 0x8fa2b9c0290ae5 0xa43e2423f8052)) (q (w 0x22a60148a568f8b 0x242a2bfc0290afd 0xa448448af8052 0x164601485909163) (w 0x154a45ac0291629 0xa424145538052 0x66601481988907 0x23da45dc0291275)))) (q (q (q (w 0xa45ae48bd8052 0x1bb601486ec9187 0x206242bc02910ad 0xa431448198052) (w 0x23160148a028c53 0x15b2464c0291385 0xa45ad456d8052 0x23360148b2e9197)) (q (w 0x1f42467c0291669 0xa45b047d18052 0x139601484e491ab 0x216a46bc0291465) (w 0xa4482485b8052 0x236e014897491b3 0x1fba046c0290119 0xa401e47ef8052))) (q (q (w 0xa60148b32807b 0x238e55c846b1329 0x9f4473c2ad05b5 0x1cf644e873c91ef) (w 0x210a480c5c706a5 0x22da421c97b04b2 0xd52481c25f085e 0x9f43be490584fa)) (q (w 0x3ee00d80fa920f 0x5b2484c54d075d 0xfbc3ab42a7854e 0x28a43a643ef855a) (w 0x5242ba490b8eca 0x26ba48cc4bf097a 0xdec2d9493583de 0x48c2bf437586ea))))))) (q (q (q (q (q (q (w 0x2854032437b855a 0x92c49cc1ef0aff 0x1edc207493b960e 0x228645084ba928f) (w 0xf0616f83c10805 0x11e24a4c23b0d41 0x2a3c55c429b8536 0xba420244798412)) (q (w 0x24dc0ab88ea9297 0x136e00184da82af 0x1fe21dac3c30769 0x41c2ba49518952) (w 0x16942c089128aeb 0x255e04285b09227 0x8a4124495d8062 0x48400080c503e2))) (q (q (w 0x58c06e80e10236 0x25ae2d2858102ca 0x196a3fac7f507fd 0x29c35080ad12ba) (w 0x1fd61b587f492df 0x25ce03e87ab0089 0x36c21e84530f25 0x5ec0b28a2b05b2)) (q (w 0x14a439249758cb6 0x102c41f807c92f7 0x262e08a8624907f 0x18943dd49958a7a) (w 0x8bc29f81150b4a 0x26a62948798934b 0x1e1c4d287251176 0xa241de86d30e8a)))) (q (q (q (w 0x27ac54c879d030a 0x1d1c3c480a50d42 0x1e824dac96f0ef2 0x1ffc16e89b50f4e) (w 0x1a844f58a9907be 0x1de43a38789014a 0x1c323d3c65b12de 0x25ac1248165033e)) (q (w 0x5e429f85a50b02 0x24402a86f30e4a 0x1e1c2d88033008e 0x8ec01886d30e8a) (w 0x1563d3895d0d42 0x7dc3868ae31125 0x23bc1678a9903de 0xc0c207839d0f42))) (q (q (w 0x25bc3bc80550f3a 0x67e3d387890e8e 0x9244dac1150b35 0x67c264816f137f) (w 0x1a84477823b059e 0x1e741818b3d081e 0x1d1c3c487a700aa 0x2d6202ac96f0ef2)) (q (w 0x25bc3bc87470f12 0x9dc4ba419f80aa 0x202459f82d908ae 0x45431b85fd101e) (w 0xb7447782f70f3a 0x1d1c3c4840d0816 0x1bcc02a896f0ef2 0x1a8404285b1006a))))) (q (q (q (q (w 0x1560cf865b014a 0x19fc05480330cb5 0x1edc12a419f80aa 0x5e43ce83030af2) (w 0x1e240b7819f0de6 0x196c4b787790e8e 0x19fc05186a10152 0x21c392419f80aa)) (q (w 0x1a8408a859b0fd6 0x81402a867f0146 0x29cc23487a78f42 0x1de43a3878907ba) (w 0x1a84054865b12de 0x25d602a867f0146 0x25d420588970f4d 0x1de44aa87470f12))) (q (q (w 0x1a84054865b12de 0x15602a867f0146 0x1523d3c03300c9 0x48c1104055833e) (w 0x101441382d8833f 0x8ec583482785d2 0x50e0a1854692df 0x227a4bac0f308a9)) (q (w 0xc44410489f89d6 0x270e18883b29383 0x1c8a4ecc16500c9 0x11ac49749db8336) (w 0x27f6539840c93ef 0xc9a500c3590e55 0x24bc48f432794ee 0x32501c46b123f)))) (q (q (q (w 0x4543f84a0f8016 0x1c7c40c86f68fe3 0xc441d74a239622 0xd561888354875f) (w 0x289638c86cd0d29 0x18da515c00312a5 0x212c3f34a2d9096 0x1fc23f3c6370fe2)) (q (w 0xfbc16b4a3382f2 0x2046408887487df 0x1ae251fc8090c6d 0x25a429f4a4d82ee) (w 0x1d5a52bc1ef12d3 0x251c2bc4a638a52 0x2444014a778606 0x18da53dc0c30062))) (q (q (w 0x21c061448b8916 0x1a4254ac691151f 0x29ec3258a8f014a 0x2a644f58b6294f7) (w 0x22e0458690951f 0x1eba54bc3c30801 0x7240e74aa182de 0x126c08a890c8393)) (q (w 0x243617488ba839f 0x2a5207dc0fb02d9 0x68a54aca7b1062 0x77c11b8aa38096) (w 0x16942c6824b03b6 0x1fc429f818302fe 0xe744a5874e9557 0x1ba562ca7b06c6)))))) (q (q (q (q (q (w 0x9044504acf8a52 0x126c28d84e90a72 0x206c0f78acf0eae 0x2b1408a86250bfa) (w 0x1bf40fa866f1036 0x1a42450c1150ba6 0x4542cd88e5010e 0x22860378a7b1142)) (q (w 0x22d2562c1851661 0x2ca426548b5830a 0x4142b14ad788ae 0x11ac39585568ac7) (w 0x27344c345578eba 0x144e3ae872b0a26 0x155c28989c71249 0x1d643ae846b0e56))) (q (q (w 0x29ec55045139142 0x239404545578dfa 0x206c286861f0b4a 0x6c2808a7b00de) (w 0x1d643958ad702da 0x1bf453d8aa11142 0x206c08a87c68117 0x28f422b861f8a02)) (q (w 0x22c09585570e57 0x1bc2898ac7159e 0x28f2045c8a10eb2 0x3ec15380cd0a52) (w 0x4c4095872a8a27 0x144c450875900de 0x2a84450875900de 0x144e04586fd14f6)))) (q (q (q (w 0x135c2f681d50889 0x179c30381f31286 0x18dc31a87f10d72 0x1ad43a88757082a) (w 0x5bc294875514f6 0x3ec2948a9a888b 0x155e450875900de 0x127c0ce82b10189)) (q (w 0x122426b801501be 0x181c21f81b30882 0x115c2a185e70be6 0x105437686370c6a) (w 0x4ac3ab8a3d1536 0x11142ab81190262 0x1bf439486b50ea2 0x22843ac806f0eb6))) (q (q (w 0x144c3ae808b0eaa 0x151c13d85b2802b 0x122406f849f093a 0x179c2f9843f0882) (w 0x28f420a863708ae 0x464098812b0eae 0x1ad43a8806f0aae 0x22843ac86fd0e52)) (q (w 0x1d7427784f10eaa 0x2b6c24440df89d6 0x17cc0f98531090e 0x105431b87f10d72) (w 0x37c0b785290eae 0x22c3aa801509e2 0x86437e8a7b0ea2 0x2b840ae875b00de))))) (q (q (q (q (w 0x7ec3de401580de 0x37e0fb89688117 0x14ac3a682ad14c5 0xb743ef85b905ae) (w 0x2b1c30f412b80de 0x28d4414875c833b 0x228437e8457033a 0x18dc2f386e30eb6)) (q (w 0x5bc54a4015802a 0x2b3c3ab80150996 0x149409588a10eb2 0xab4245401580de) (w 0x4ae1e185fa80df 0x1c1a0cec89d0815 0x188a0d9c70f10f2 0x1854479427b947e))) (q (q (w 0xf4c2fd42b18b36 0x29411686b88883 0x122e275808e888b 0x9f424ec9010fbd) (w 0x155e0c284708a27 0x22ba30fc22f1329 0x604313462389d6 0x189e126824b02fa)) (q (w 0x1fc235ac8ed069d 0xf3434e46e382de 0x1bf60fb87268ddb 0x15922bec57d02c9) (w 0x66c11042c38586 0x5860bc81608e53 0x274a075c18901d5 0x13da2c4caed0b12)))) (q (q (q (w 0x8bc30f8539066e 0x2492395c1150c4a 0x7dc33f87a1073e 0x1d1c3c481ef03ea) (w 0x206e0c28a188f8f 0x1aca3dbc7ab0f6d 0x281c29f46b3830e 0x210642087729053)) (q (w 0x22321b6c36d0c79 0x25541a1487982f2 0x9f41aa434393d6 0x228651684be86ab) (w 0x23b63b58a270ecd 0x23b2479c2dd1149 0x1dda26cc4d90622 0x18fa378c6f1145e))) (q (q (w 0x186431a48ed8476 0x261e5868b489203 0x13124cac179097d 0xe5c10a49c7916e) (w 0x15a427c894d1572 0x55a10ac0cd01a6 0xb621cbc0d51686 0xa442ba456985da)) (q (w 0x8240d44a078976 0x28664fb87428353 0x11b2513c06706a5 0x1ee2424c2751092) (w 0x11dc26547b986d6 0x1b7e13786de945b 0x69a0f4c38103d1 0xc1914a2f840e)))))))) (q (q (q (q (q (q (q (w 0xe5e4fb83968647 0x23d23dbc1b10f6d 0x1d0444948f58e82 0x224e58689c88e83) (w 0x140a456c0031159 0x24bc594450384d2 0x158e21485629393 0x1cf210ac9f70429)) (q (w 0x904315473d86b2 0x236280808c8c57 0x238a281c2710a05 0x85442e48e381a6) (w 0x158a10ac7f911d6 0x137c1ab485d82e2 0x8ce1198a0c89bf 0x26aa1f7c3ef1215))) (q (q (w 0xb742bd85cd0d86 0x1d921bdc37b0fca 0x1d34326876916ce 0xba424d88908af7) (w 0x1f042208b448d87 0x242e51f8b669123 0x193a46bc8d70ba1 0x2abc42c4a0d82ee)) (q (w 0x149c1624a358f82 0x13644174a6394ea 0x1c6226cc8110c0a 0x814393482f96f6) (w 0x1eb44db4a758cd2 0x1bda4dbc7770ef6 0x7dc3cf46fd8dfa 0x7dc4e94a958e16)))) (q (q (q (w 0x8bc11d868a9543 0x1ace0c486b2955f 0x2782563c27d069d 0xe1c20449e1845e) (w 0x1eac4bc4acf8e82 0x29432743418682 0x147a4bcc9d10d2a 0xba43914ad7912e)) (q (w 0x28b60c48a2c95b7 0x2c82570c8870d71 0x2bb6200840505c6 0xd0a0a2c28f0289) (w 0x2ce21a1c46905fe 0x25564aa8a9f112a 0x2bc623583411395 0x26ba2e1c3110b85))) (q (q (w 0x295c28d49af841e 0x16d622c85b495e7 0xb5a2ddc5bb05b1 0x72c03e4af7855a) (w 0x5dc22241cb8102 0x2c1609186289603 0x19c2583c4170ae5 0x17cc2434b1183ea)) (q (w 0x1e5c17d8790962b 0x2c5e3ac879d0ed2 0x103a58dc1790979 0x256253cca791506) (w 0x93409f80490372 0x169404e809b0496 0x148c08840498abe 0x27611686288137))))) (q (q (q (q (w 0x1f0209fc00314b5 0x197a0dcc859156a 0x133c4e6455f840a 0x296e09083f092b3) (w 0x121a541c0691611 0x23aa15bc2b7057e 0x1faa15fc7f90596 0x66442b859b03aa)) (q (w 0xb2e1178123022a 0x2ad632f80a70ce5 0x2ad405580a30d29 0x1c8420a871e9613) (w 0x29a65348708963f 0x1f5a594c36b0f81 0x27ac2064b2d8246 0x18d42428752965f))) (q (q (w 0x9f451f82db07e2 0x1d4e210889c890b 0x23323fac3c30fe9 0xce403e4b31840a) (w 0x1e1c56587509667 0x1d4621684270ec2 0x195a26cc4d910e9 0x1fc23b0c65505f6)) (q (w 0x22f43bb4887910e 0x171c1a84acb8e32 0x2aa60018aa8966b 0x103a599c33f1665) (w 0x23ba59bcb0d1166 0xb462078b5905a2 0x672575c94115d5 0x12dc30f419d8842)))) (q (q (q (w 0x1f02210c4710bf6 0xfa23f3c1790fce 0x141e4b488590a0e 0x13cc3de83310a6d) (w 0x166c12489430b66 0x12ec23081150c4a 0x14e259cc1150bfa 0x12e25a1c249096a)) (q (w 0x12e60ff82030a12 0x174c1ff84b30c45 0x12cc5914b45822a 0x12ce08386830d2e) (w 0x14e425e81bd0285 0x6d60da84ec8287 0x50c24d84a313be 0x11845908b190966))) (q (q (w 0x1a5c3e2850b020e 0xf3c275868d0d06 0x45431286150bfa 0x12e20a1c6350c0e) (w 0x17f4312814306f2 0x1a343418697022a 0x1a8a0a1c3cf09d6 0x250c0e744b390c6)) (q (w 0x18d43038317082e 0x18542868adf08c6 0x16142ef85bd022a 0xdac1bc8b211632) (w 0xf3c1e881430966 0x1a3434186970786 0x50e34a86a309d6 0x118c4ef81b709d9)))))) (q (q (q (q (q (w 0x128c275850d15be 0x181c25085ad0972 0x22c431185fd0c4a 0x1a0c34b81150c6a) (w 0x118e27588cf0d1a 0xdcc1bc81150c2a 0x12ce0a186950d46 0x12cc08a8b4511a1)) (q (w 0x1a8c27586950286 0xc3c29386928287 0x151c2f084170ae6 0x188c0de84a313be) (w 0x1a3434186971162 0x41c27588cf0d3a 0x13ac3e2850f0a16 0x12fa259c6a31202))) (q (q (w 0x1184147850d0482 0x15ac3048416851f 0xb7431f899b0a8a 0x1a642078a67033a) (w 0x6dc34186970d1e 0xcb432f88110ae6 0xa3c231832b06ee 0x188c2fe86150946)) (q (w 0x12cc1b181151162 0x50c35184eb119e 0x103440d863e836f 0x14d4347869916b2) (w 0xa3e08a85fd077a 0x7fc34983c713bd 0xd8c431850b0a4e 0x73c29c869d0816)))) (q (q (q (w 0xef43468683051e 0x6dc08a86250c2a 0xa3e35184eb0286 0xa3c2af8a6f10c5) (w 0x6dc1de81430d46 0x157c44f865e8287 0xa3e0c28656836f 0x268a196c9671205)) (q (w 0x24fc13a829709be 0x253449182750cca 0x27dc0d882bf0706 0x2b4450f437788d6) (w 0xe24207446395a6 0x11dc087851e8967 0x177c2778b06821f 0xabc156800111be))) (q (q (w 0x3cc5928974855f 0x12e601a80c088ef 0x134426fc6110e55 0x288424482210dd2) (w 0x153c31b85f30936 0x13b611781cf0a7e 0x12ea26fc6e909bd 0x88427684d10c1e)) (q (w 0x17cc4258a210912 0xcdc29f854f0c6e 0x187c15e822f039e 0xa444b044d18936) (w 0x12ec0f982bd09a2 0x18dc42587eb1176 0x73c19b853f0b4a 0x134624d861f045e))))) (q (q (q (q (w 0x1b5c26887cf09bd 0x14fc2a7878b0e92 0x1c9c3cd849b045e 0x13be0ca859089db) (w 0x13b6393822f09da 0x17863b58ad9071d 0x36c0fb89d31555 0x1bcc3fd844f0e1a)) (q (w 0x22940bc84571582 0x108c3c386d31176 0x14fc2d287a108fe 0xe9c4ae85e08c1f) (w 0xd42d843a795aa 0x19fc2c387a08b63 0x2a6444e8b628bc3 0xf64152889c8c23))) (q (q (w 0xb8c2d942a59326 0xdd442c87c1077e 0xdd63ef85d70782 0x8060b982010fe1) (w 0x10321dfc9130a7d 0x178c32d43c1928e 0x5bc0bc81770f3a 0xf6637987470f12)) (q (w 0x178e39280870d41 0xf6435c89d50476 0xf6602a81150b36 0x196a332c22f12f5) (w 0x154379895d149a 0x196c1da876a8d07 0x1a843cc895d0a56 0x8bc11d86650e4a)))) (q (q (q (w 0xed61ec80550ef2 0x1a0a332c0550d72 0x15740a24683876a 0x1f7c46c844112d2) (w 0x1a84332868d87a6 0x1d1436983b50d06 0xf6402a87790f0e 0xed401a8956876b)) (q (w 0x19960fd81de87b3 0x1a0e0fb8a150e19 0x8bc1da896903de 0x15dc2fc46978e4a) (w 0x289a094c129094a 0x8bc314437186e2 0xb561d582d4894b 0x46409884a50e49))) (q (q (w 0x70c40e4131876a 0xeae05388c28387 0x250c0e781c112d1 0x250c06f41c18dd2) (w 0x11041ec86a081bf 0xcc1da457780aa 0xed22bbc5771586 0x24922fcc1ef0d06)) (q (w 0x7bc2fc87a10712 0x1543f885770ef2 0x11c2341c16f0eb6 0x1bce392816f00aa) (w 0x8dc11c85f9140d 0x1fc445d849b0bfa 0x1b4c3cc81150d72 0x5bc294843700aa))))))) (q (q (q (q (q (q (w 0x17e634186f30f3a 0x1a0e2bb840b0ef1 0x1de43a387891365 0x2262379c75b0aee) (w 0x1bcc1f987b71376 0x17e43ad87470f12 0x26ec459830687e7 0x1d1c3c487ab0592)) (q (w 0xfcc3ad85770ef2 0xe2434b87a08593 0x15dc3bc8055081e 0xb2629482c90eb6) (w 0x207c44588251291 0xef4164879910ea 0x15dc3bc87470f12 0x1a0c1f9879d0eb6))) (q (q (w 0x1e641d3860e8593 0xe241f9879d00aa 0x15dc3bc875b0592 0x1a5c295876b0a52) (w 0x1d6c16483890f42 0xb262bb877900aa 0xe9e3d080550d2d 0x2b6416b82dd165d)) (q (w 0xc2c18988df0762 0x12741a8827f04f2 0x1e243c386d300ce 0x1dac2bb87790e8e) (w 0x18dc40486350b8a 0x24ea13cc8750b9a 0x9e4386827f845e 0xb2402a81150b36)))) (q (q (q (w 0xd8c1d3839d0cfe 0x1de429382690e4a 0x15dc3bc88bf0aee 0x9d41a38af284f3) (w 0x8bc205840f11fe 0x1e2444b872500aa 0x9e42bb87790e8e 0x9e629483a70f3a)) (q (w 0x8f629483d90479 0xbdc24b85270565 0xace26384c9088e 0x14f42d8809315b1) (w 0x1f1c125859d103e 0x1c341598499094e 0x8d402a816d01e6 0x9e429486a10e4a))) (q (q (w 0x4c41da85770ef2 0x14a4392805509c6 0xac15d81288263 0x172c4f083b10282) (w 0x2d5a094c9d50b36 0x21fc137802f805e 0x5742528129077a 0x15dc3bc87890962)) (q (w 0xed40c581870e8e 0x1c9423f805502de 0x9e42948131047a 0x952094c5270ed6) (w 0xacc0b641418f6e 0xc0c581812d0952 0x1034205826f068a 0x1d1c3c4814110fe))))) (q (q (q (q (w 0x15dc3bc8279076a 0x4a60948131047a 0x7bc0fb81f50bc1 0x4b62bb87790e8e) (w 0x16c44b4809105dd 0x4b609683b500aa 0xed409684770e19 0x4a421182c90696)) (q (w 0x1e244f589488253 0x4c62bb87790e8e 0x614560841b0cb5 0x1d1c3c488bb0c76) (w 0xb7409485770ef2 0x23bc158867e82db 0x1543a3878906c6 0x19fa11ec5770ef2))) (q (q (w 0x225c47787a11662 0x15dc3bc87470f12 0x9e61b181290f26 0x20d404e80490439) (w 0x153c02a87870e4a 0x126350812d0a7e 0x4b62bb840d0ef1 0x1ae411e82690261)) (q (w 0x5bc02a87a1022a 0x8f63a3812d0f6e 0x8f41cc81310d71 0x1543a387b702de) (w 0x8f62bb8779025a 0x4c444589a90091 0x45413483df0c4a 0xef411e879d04f2)))) (q (q (q (w 0x1262bb8779025a 0x6143cc847112f5 0xbe42fe865b02da 0x1543ce8279022a) (w 0x4b602485770ef2 0x166c4e988e50bc5 0x1e8433f8115040a 0x4b417b899311de)) (q (w 0x1d1c3c480490f56 0x1262bb877900aa 0x28a416c84390eb5 0x124094879305ba) (w 0x12420787df0b72 0x19c2024c5770ef2 0x13ac3e240558a4e 0x148434080490253))) (q (q (w 0x4b61c4867906c6 0x22dc28184a7159d 0x22541c4812d0cfa 0x4b61c086770cda) (w 0x12427589010a15 0xe2434083630a42 0x19b444a86df08ae 0x15ac37a41318cee)) (q (w 0x5244ef8545061e 0xf1c595414989d6 0x19840de81490c46 0x18d430386750cd6) (w 0x6d20a4c461020e 0xf1c25189df0b5a 0x19840a4853b0a72 0x189427586750cd6)))))) (q (q (q (q (q (w 0x41c31a8607022a 0x1854285805508c2 0x1242758863022a 0x19b444a82b506c6) (w 0x4b421b847f0cee 0x4c433e83890d02 0x14a433440558a42 0x113413b85b6825b)) (q (w 0x45430a850b08ae 0x108c33884eb055a 0xd8c292852b0092 0x15433d83890d02) (w 0x19f424c89c68263 0x142c0e7853908ae 0x1220a4c66d0cee 0x524275816d8a46))) (q (q (w 0xe24340838106c6 0x19ec08a86250c2a 0x4c4334822f00aa 0x9dc4048a548293) (w 0x12c417687cb0c6e 0x19dc33689b2836b 0x9e611a88b0847b 0x27ac088865f0092)) (q (w 0x19b433b823d077a 0x19a41c48681070e 0x1b5211ec1490262 0x18f431b81b50be6) (w 0x126c43d865f12aa 0x19c4156823d0cfa 0x19dc09886690292 0x19ec1c483870cda)))) (q (q (q (w 0x13ac0e7413180aa 0x148c08888d28293 0x225445282ed0c7a 0x15433d86770cda) (w 0x19e41c4868108b2 0x4a20dac67d0262 0xe24340867d06c6 0x4c433c81b50092)) (q (w 0x8bc197853a8253 0x8cc26b81971262 0x185431286070a16 0x13ac08a86350ae6) (w 0x19ac3308049082a 0x6d63408679056a 0x6d429181111365 0x19ec09881290cd2))) (q (q (w 0x19dc336889500aa 0x2c520dac3630712 0x18dc24c8415055a 0x14ac3a080490ce2) (w 0xe1c33d86790a4a 0xe0409488b70262 0x1540da86770cda 0x149402440558712)) (q (w 0x4c634084eb0253 0xd7a0dac1770c79 0x8ec32f89eb133a 0xef429b853b0932) (w 0x102c02a866d0cee 0x4c402a81150c4a 0x8d412a865e8263 0x19b433b83bd0a76))))) (q (q (q (q (w 0x454312840b00aa 0x4c6098866900aa 0x26c236831d06b5 0x19dc09884eb0092) (w 0x4c634080550cda 0x2732119c0550815 0x19dc119873d0136 0x103a04dc13100aa)) (q (w 0x28fc52a413180aa 0x22c411a812c8467 0xd5c13b82330cf6 0xef41ee833b0cbe) (w 0xb7402a86811366 0x4c433b866d116e 0x272c205412d8092 0x15404d8677025a))) (q (q (w 0x26c43086708137 0x26e33b866d0262 0x19ec29182330ce1 0xc741ab82770a42) (w 0x4c416e88b70136 0x26e02a866d0cee 0x1544fd8a930cc5 0x4c619a8968825b)) (q (w 0x8f6117899113a5 0x153c4388afb0435 0x12212ac19b0b1a 0x21433142b1948e) (w 0xaee16a83fe8567 0x51c55a80310565 0xb564568a5e8593 0x66c438815f0435)))) (q (q (q (w 0xbbe290804882bf 0x14b200cc019004d 0x14bc2b942f7899e 0x18dc2f984870db2) (w 0x4fc024430b855a 0x6761ce819c827f 0x1644410862512f9 0xf84231430f822a)) (q (w 0x91c42d431382ae 0x17f423082e5097e 0x262428242e5822a 0x1ba412481ff0406) (w 0x2434391431d8b66 0x13ac2b9433b8e42 0x128445743458622 0x260416b43478796))) (q (q (w 0xd5e0c38ac885af 0x122190c3210091 0x139c02443a789f6 0xed620e80488763) (w 0x108a1ecc4cf083d 0x138402443e1899e 0x106e26e804887e7 0x122194c4cf0651)) (q (w 0x6b4024441d89f2 0x107e26788b8835b 0x122211c9670091 0x1f5402444398f6a) (w 0x113626789ca888f 0x23fa236c4cf12e1 0x133c0674487899e 0x12762678952819f))))))))) (q (q (q (q (q (q (q (q (w 0x224a263c4cf1411 0x133c1db44dd899e 0x13862678a64876f 0xc02273c4cf146d) (w 0x133c4934301899e 0x3e626780f889f3 0x12227dc4cf11a9 0x133c343450396a6)) (q (w 0x148e26785be8a43 0x1220d2c4cf0349 0x133c51541118222 0x14b626788e28a4b) (w 0xcf2193c4cf064d 0x854024433d899e 0x14be2678ae8842b 0x20da1cbc3970091))) (q (q (w 0x6a40244545899e 0x15ae2678b168353 0x13622bbc4cf15e1 0x133c3a844d9899e) (w 0x133e2678aa88b63 0x122196c32d0091 0x2acc024437786ee 0x171649580488b7f)) (q (w 0x122189c3130091 0x1e944ec404993ba 0x17863a98b588b9b 0x1aba2f1c7e30e45) (w 0x17e60b385dd0246 0x1dd2307c7ad167d 0x1ddc3e18443131e 0x18dc485827d0bce)))) (q (q (q (w 0x5a42f488730186 0x45c02c877301b6 0x2854423844703d6 0xd435d864f0ee2) (w 0x5a60018a4a80b3 0x7bc221c22f12d1 0x83c0a381690bd3 0x18d202cc03300b2)) (q (w 0xab437641698a92 0x18ee1e6838e8a93 0x14a42ee88050356 0x205a32dc091006a) (w 0x7d44b4466b83ee 0x14761b1851c8cff 0x87a341c83d0d55 0x120e1e682350906))) (q (q (w 0x77a343c909122d 0x66c3f0416982d2 0x1bfc35286888d2f 0x18dc20a88808d43) (w 0x1d7c1b5876c8da7 0x124c11281368dab 0x1f0c34d415182a2 0x1f0c38f42258d3a)) (q (w 0x2d3435144938e42 0x281c25e46df8ef6 0x1bce2e387de8ddb 0x1aea37ac2f11695) (w 0xa438c470d8062 0x294442c47258e46 0x66c0cf472b8e32 0x1d1619a88628e83))))) (q (q (q (q (w 0xe2c38047478e1e 0xd8c43188d9066a 0x23623a4c70f0d12 0x1d463448363014e) (w 0xe2c09680a30e91 0x1a243a887010712 0x1d4601a80648e93 0x14ac04987b10d56)) (q (w 0x1d4e29f854f0a4e 0x1d4c37f83cd1381 0x1d263a480150d12 0x15641d683c704c1) (w 0x4c025806d055e 0xc444a7896510d6 0x1c437c86a90e06 0x23bc15a838b002a))) (q (q (w 0x181c3ef85cf0b8e 0x142c23087c50c6a 0xd8c08a861515ba 0x1bec3a48a8f0e16) (w 0x1b61ce870f0e0a 0x1d2403680890dfd 0x18c4bf89c280db 0x173c1a783510026)) (q (w 0x543ef83110b8e 0x1aa4381832b0702 0x22437f866706c6 0x1c1a009c74900da) (w 0x5416988a10dd6 0x74032817b0a42 0x191416e80350036 0x4c43f870b13fa)))) (q (q (q (w 0x22437f81bf081a 0xd8c3a487050df6 0x1eac23487468027 0x1bec382806d0026) (w 0x26e2009c74906c6 0x18e38286fb0f56 0x922036c2ef0f61 0x25cc2cd817b82de)) (q (w 0x1dc03c82d1022a 0x1bec3828b590f56 0x279c5ac426183de 0x1bec2f0826114ce) (w 0x8ec05186670e0a 0x29c38080a50c8a 0x9402042af8d12 0x8ec130840f055e))) (q (q (w 0x29432280a30cce 0x98634480a70e02 0x29c38080411265 0x199c0528645004a) (w 0x1b2157c6890146 0xcc2a786db13f2 0xabc53380130a7e 0x29c38085e10046)) (q (w 0x1c1405286450df6 0x8e34480a30cce 0xc4355805100f5 0x29432280a30cce) (w 0x8e01182610d12 0x8c04280310d55 0x61445d89fe80db 0x1034385801305ba)))))) (q (q (q (q (q (w 0x2b43808a8f0816 0x191401186fb0e0a 0xa8403e426180da 0x1c044f5839b0ffe) (w 0x8c37d8705015a 0x1f6130806d0c8a 0x5438785b50e0d 0xe2c1ce82dd0562)) (q (w 0x1034384870b0026 0x1c042d08a8f0816 0x1bdc0568177045e 0x1bec382809f010e) (w 0x1b432280350db6 0x16c355801b003a 0x2cba02dc02300fa 0x22a2036c6fb0e0a))) (q (q (w 0x1bfc3ef85b905de 0x8c16e80130112 0x1f4463806c80fb 0x4a437b406d8046) (w 0x26b4385407d8fd6 0x5bc12287bb0a7a 0x1aa4381833500fa 0x1894387805b0df2)) (q (w 0xa8c1cc81150b36 0xef44f587ab0512 0x8c37d870500da 0x2a4322406d8026) (w 0x8c37d87051676 0x8e036805b0cce 0x199c01180ab0e01 0xcd40d9402380b6)))) (q (q (q (w 0x1f2a02dc1150c2a 0x8cc30b82770826 0x1b40b686fe80db 0x17cc02d82ef0e12) (w 0x1c2c00987050c6e 0x2a0416e829d0606 0x2cec4aa8343167a 0x1c2202dc7050df6)) (q (w 0xf6c37f82ef071e 0x4c02d840d077a 0x16e38286fb1676 0x52036c01305dd) (w 0x1c2c566829514d6 0xb74176840d165e 0x1f7c2dc88a905b6 0x1bfc0368709055a))) (q (q (w 0x16c32286fb0e0a 0x10e4383406d8112 0x544e088a91216 0x1c2c3ef85b900c6) (w 0xa5c45b829f0dfe 0x27ac1ed83dd05ba 0x1c14205840f077a 0x1b402d86450df6)) (q (w 0x18e1ed811080b7 0x135a036c10712ed 0x29c38c407d83aa 0xc44408409f8d16) (w 0x6ce2cd86cc8157 0x98639387150e55 0x232a14bc6df0ed9 0x5cc3e9429d845a))))) (q (q (q (q (w 0xa8e0b787f88543 0xd2403f811313cd 0x77407381da8227 0x7761b588cc81cf) (w 0x1a62157c24502bd 0xd6a15ac6770146 0x2944f742d18716 0x294351434f930a)) (q (w 0x7bc3f843518cba 0xc3419b85728737 0x4c47c8700861b 0x4e37f802306c6) (w 0x4e00980890e91 0x1aea1edc0ad114d 0x247a1eec03516f2 0x28ea21cc26d0862))) (q (q (w 0x2b435d450b8422 0x10bc21c453d801a 0x27dc15f82748873 0xdb432743a18742) (w 0x156610287ee86db 0x249449181cd08c5 0x1dea0e6c189030e 0x2bbc44245b58baa)) (q (w 0x175621c820d0412 0x209a30bc1f70495 0x210c4ac466784ee 0x24c35746db9406) (w 0x1be61e683ae8dbf 0x232c4e085331021 0x222a299c19b0622 0x10441f47479316)))) (q (q (q (w 0x1b4e24d86d28083 0xc443be84150615 0x35c06a85430ec6 0xc2e21c812901a2) (w 0xc2e18585290f01 0x107a3a4cb710cb1 0x9cc138878d03d2 0xf3411d88b10862)) (q (w 0x1d8c18580870d32 0xc4409430b8252 0x2a404289850ea7 0x9c41368969056a) (w 0x35c068873704e6 0x10d44d7867701aa 0x1c74117884503de 0x241c11942b58616))) (q (q (w 0x10c426282dd0872 0x35c06a85430866 0x1184479423381a2 0x207c2cd831d081a) (w 0x13d443a81151096 0x18dc1de83370796 0x8cc3c28747039e 0x1b0421282ef0f02)) (q (w 0x8ce11787630e66 0xf1c0cb8aeb0a71 0x204430c881f0b36 0x18d443a81151162) (w 0xf1e18887330d82 0x6444df81ef1575 0x13140d8830302de 0x1a6404283c70f0a))))))) (q (q (q (q (q (q (w 0x10cc21884e70916 0x8cc188822f0e6e 0xc2c38e82b50f1a 0x34406b80d50a86) (w 0x26d43a442b58ec6 0x1a640f78212878f 0x194c0c28445137e 0x1cdc1e380650066)) (q (w 0xc0c4c24213845e 0x35c0b78177099a 0x10cc21880d501a2 0x5bc5b889be878f) (w 0x8bc10987850362 0xc2c15a82138e3a 0x5e41e38784856b 0x7bc42289e88617))) (q (q (w 0xf1e06a80d101ae 0xf2e39c839d1619 0x1e3411981290e39 0x232a119c2b50796) (w 0xad43828439845e 0x218c53888da88c3 0x1c7429484e70f02 0x1e3443a83c708c2)) (q (w 0x8cc18882b50796 0x34406b80d50a86 0x118438e42338ec6 0x186604386ee88c3) (w 0x1ebc048832905a2 0x118432d80650616 0xf2c3c6870504e6 0x1e9a194c233056a)))) (q (q (q (w 0x1c7411789bf0616 0xca415a83c70252 0xb0400c80808653 0x66068826d0716) (w 0x1fc430e81850f09 0x194c00c86770152 0x34410b83c70652 0x8cc15a83cb01ae)) (q (w 0x8ce221871c8033 0xad6396878d03ee 0x196c032830b0f5d 0xad6396878d056a) (w 0x84c160c52b0031 0x8ca109c2b50e0a 0x6429581d3078e 0x36c55b86e68467))) (q (q (w 0x179430e81eb0f0a 0x25a431a86b903de 0x10c421787fb0efa 0x1c7411782330e0a) (w 0x35c06a82130a86 0x1ae2109c2c101a2 0x8bc10980650616 0x1d4a109c2c10e3a)) (q (w 0x9b406b834f0126 0x9cc13880d501a2 0x22410980190e6e 0xf0c1c740198032) (w 0x6c402181908427 0x3442198431098a 0x27c40d8404381aa 0x10c4138826d098a))))) (q (q (q (q (w 0x10e02180190866 0x26120c8cb0500c9 0x3440d8c0ad0066 0x643b880d501ae) (w 0x9b6267803c8467 0x1dc4218842f0ff6 0xc3a138c0430032 0x13e413842738786)) (q (w 0x22f44e9806503de 0x1e1438e81150b36 0x2612138c0d70086 0x9c4056823305aa) (w 0x1dc406a80d701a2 0x232c38242718032 0x9c638e822f04e2 0x126c0e088fb1641))) (q (q (w 0x1dc439986c1084a 0x10c3c281830032 0x70429387808383 0x10844ea83c30ec6) (w 0x1e1438e80190ee2 0x166c2fe81b10086 0x643b8877d022a 0x6c606b80d501a2)) (q (w 0x211437384e70f71 0x6c4032865903de 0x166c30a82710a86 0x643b8877d022a) (w 0x34411780430f0a 0x34638e80d501ae 0x1dc429382730ec5 0x35638e822f0032)))) (q (q (q (w 0x1bd40f7851d0809 0x66c26881db0466 0x1fec227870501b6 0x10c42128435085e) (w 0x175c06887330d82 0xf3c0a4878d0fbe 0x14fc2c681cf09e2 0x8bc06a87810e8e)) (q (w 0x1dc402187850e3a 0x3543c081910032 0x1d8a068c71d045e 0x1dc43a383c302da) (w 0x8bc02187850032 0x1e0206ac0d10e3a 0x34606880d505de 0x1dc405380870d31))) (q (q (w 0x34206ac0d10032 0x23f43b840d18cb6 0x4542e980d50032 0x1b206bc0430f0a) (w 0x14d458d84bb05e2 0x1dc439986c1084a 0x28cc2b681790032 0x19408a85fd01aa)) (q (w 0x35c021878501a2 0x10e0f781e48033 0xec2036c19b10d5 0x2552068c2ef07ca) (w 0x6413a40d58032 0x64600c838481af 0x1f2a0d8c0191129 0x6445b41c18032)))))) (q (q (q (q (q (w 0x8ce00c889683cb 0x22138c01912c5 0x6400240098032 0x9ce00c844c800b) (w 0x26ca13ac0190705 0x6443f42b58032 0xb5600c839e8583 0x29ca178c01913e9)) (q (w 0x6451c430b8032 0x3b600c80ec861f 0x11a2194c01916b1 0x6444e43838032) (w 0xe3e00c8acc870b 0x2cea1cfc01913d5 0x6439e43c78032 0xf9600c8a8e8797))) (q (q (w 0x2b4a212c019153d 0x641a0442f8032 0x10c600c8ad68683 0x1aca1a1c0190685) (w 0x642bb44338032 0x113600c8462886b 0xa92227c0190c21 0x641d442a58032)) (q (w 0x118600c89928753 0x2122231c0190bc1 0x640a044698032 0x67600c819c8283) (w 0x17d2189c0190625 0x641d044bb8032 0x6600c81cc8743 0x9bc134839f0581)))) (q (q (q (w 0x19c33241cd84ca 0x1ae419b8b1c84d3 0x9be0e7874712d2 0x7aa160c2d705b1) (w 0x3b6069820901da 0xb5e3ef85b905b5 0x1f3a128c25304a2 0xd8c11e4253845e)) (q (w 0x139e05186cc898b 0x1c8a278c0a910a9 0x13e6385879f1542 0x9441ba82010a8d) (w 0xdd622e886e8403 0x239a22ec65b00c9 0x16da28ec6371012 0x14d61b7836711be))) (q (q (w 0x2cc05c8ae70d8d 0x28d4175836c8a87 0x8420f436d9122 0x9442a0457791d6) (w 0x16de2f189688a83 0x11922f0c15d1155 0x5bc02244658bda 0x91c157404585ba)) (q (w 0x156e2ad8144855f 0x1d643ef85b90581 0x102c206838b05ba 0xef43ee83c90eee) (w 0x1da43c186cf008e 0xb06042869f0126 0x173c4d582ef0f2d 0xb443ac89c10fbe))))) (q (q (q (q (w 0xb0404980570ed2 0x23142ad83aa8793 0x1f3431781150b6e 0xb041e487770bc6) (w 0x95c04287230d3e 0x1da43c186cf0006 0x16fa12bc2510126 0x7d427842c181e6)) (q (w 0x13c63e485908793 0x86434f85e309ce 0x139a2adc1150b36 0x156c33e44e783ea) (w 0x139a2adc08504ae 0x95c33e81150b36 0x156c38580850d3e 0x95c048872284af))) (q (q (w 0x156e128862084af 0x16b2000c2510001 0x9442c245ad84a2 0x16ce12885b28b0b) (w 0x2c622dfc2511261 0x9442d445f584a2 0x1846128862a8b53 0x203230ec2511251)) (q (w 0x9444d2462184a2 0x18be128896a8c57 0x5121bfc25106fd 0x944576414584a2) (w 0x134612884d08ca7 0x1a32332c2511671 0x9444bb467784a2 0x946128831c8d1b)))) (q (q (q (w 0x1c2c03287a302d1 0xc7625d846082d3 0x11c225dc0f50939 0x61443b469982ee) (w 0x14fc2d286b90496 0x1bdc50986448d67 0xc62360c70b0e12 0x2a843cd431987a6)) (q (w 0x58a373c7090e42 0x3cc23c416382ee 0x2ab42f3863688f3 0x41c11489188deb) (w 0x22843f886b90bfa 0x134c59a4107822a 0x19c04587e10fbe 0x642bb408b83f6))) (q (q (w 0x14a426744d388d6 0x126c037457785de 0x6bc1d884ff1432 0x4dc2ee859501a6) (w 0x30408c82ef02da 0x1be05e826704ba 0x2f412c816b08a9 0x3040e980f70182)) (q (w 0xda09bc0bd04b2 0x265c4d78a790af2 0xf341e185d10e62 0xeba0b5c267077a) (w 0x8bc0b5821f0a9a 0x149c2ca83d907d6 0x3340a7814d125e 0x25d409c813301a6)))))))) (q (q (q (q (q (q (q (w 0x30408c81370df6 0x1abc05e826704b2 0x25d41778138819b 0x96406080cd00de) (w 0xf3436c406f817a 0xc4404385950ba2 0x177429583eb0b2a 0x2f40378129025e)) (q (w 0x4d4294806e819b 0x2f4060825912ea 0x196c07b40cd819a 0x1bc05e82590182) (w 0x12042ca406f819a 0x2f6294852b0bba 0x1abc06787290d55 0x46431b85f3017a))) (q (q (w 0x4e2037c06f0b5e 0x1be03782ef0252 0x1ae205ec36511bd 0xb5a066c23b0cee) (w 0x196c037412f84fa 0x1bc25286ae80df 0x276c385406f8232 0x4d6005806e8267)) (q (w 0x252c0de82930ae9 0x166c2e9824d049e 0x4e621d84d6826f 0x248a0a6c8010805) (w 0x42a0a7c2bf04ea 0x42e4fb846b0a5a 0x185a0b5c1c31429 0x14320d7c7cf0fee)))) (q (q (q (w 0xf0c2ca41bd8ac6 0x70e04288a70062 0x292210fc0850e19 0xbbc3ba425d8062) (w 0x46c09085a884cf 0x14fc2a7821d0c52 0x22c41e681428237 0x44420641218a02)) (q (w 0xd2c0f48a008287 0xa0406b429384ca 0xb5e2fa80c48503 0x101e3ba84070e31) (w 0x173c4d582ef0bb9 0xe2c41f443b8fbe 0xf5c1ed88208903 0x168413343db8612))) (q (q (w 0x1c64327822f02ee 0x194290893d07b6 0x25e40438089006a 0x5c24082678062) (w 0x72c1c5826687b7 0xd820e5c01707b6 0x1dca133c35f0a8a 0x46a1edc655015a)) (q (w 0x7dc12181f30f16 0x216c054865c8903 0x4b41c48457066a 0xc400d814708a6) (w 0xa0c32183630396 0x114c295846c88a7 0xe141800304ce 0x195a229c1cb0c31))))) (q (q (q (q (w 0x2a4323864d06f6 0x4b415a80651112 0xc40a38111006a 0xbbc22981cb000e) (w 0xa0c1b0832106f7 0xedc20540038006 0x149c290432186ba 0x288c291893c86bb)) (q (w 0x25401a80650036 0x1c1c282b51112 0xd7429f8581070e 0x74190803500ca) (w 0xc0e58031028e 0x5b41bd80038a42 0xa740b640038006 0xff436f85d10046))) (q (q (w 0xd604980030112 0x59204acaaf1195 0x16e42c082d9008a 0x10bc01687df0a7e) (w 0x36c077807904ee 0x291442688ad06c2 0x27c04a8023145e 0x2c0c8803300ca)) (q (w 0xd404b805706b6 0x1efa016cb0912f2 0x1f7c2dc82db055a 0xb4177836104ee) (w 0xd4319809700ae 0xbbc5828774805b 0x8b41ad839109f6 0x25c02b802d0d2a)))) (q (q (q (w 0xcc032809f006a 0x10ea016cb0912f2 0x2142ca80390386 0x8c01a84390006) (w 0xc04286af0c26 0x116016821f005a 0x11400180850a79 0x2a4323402d805a)) (q (w 0xe2c3888054808b 0xc1ef80850822 0x103c1c5806080ab 0x1e402a842480f3) (w 0xe2c02040559046 0x32c06380a9025a 0x2144118003001a 0x15c168404180aa))) (q (q (w 0xd40208061012e 0x32c10b4041805a 0xc7c03f802514be 0xc2c1ad833f1666) (w 0xe2c1ac8b370006 0x1a8a012c38b081e 0xe3c55780a31162 0xe24005840d077a)) (q (w 0x1e63a285d880ab 0xe240a1805514be 0x4b4001840f06c6 0x125c57a4055804a) (w 0x17040bc84af0fb2 0x1abc06580c9018e 0x1940e280c100de 0xb74001830b0066)))))) (q (q (q (q (q (w 0x16ba037c3590606 0x2c5bb88cd111e 0x7a4225825f04b2 0xd8c1c483810362) (w 0xbe417f82c500de 0xc01280550606 0xb6020802d006a 0x1a5a01ac2570b81)) (q (w 0x169a020c8cb0486 0x151c2d9405589d6 0x1fe0c5806480df 0xda077cb430a19) (w 0xde001802d0cb6 0xb401280d50ddd 0x30440c85af1342 0x196c0328179107a))) (q (q (w 0xc04886830b82 0x1e206ac037005a 0x12cc377806306c6 0xc0c0128579081e) (w 0x244001883d006e 0x972012c0d5005a 0xb40018979062a 0xe0168087004a)) (q (w 0x177429381a505dd 0x1abc2d783f10246 0xa2c16c4025810a 0xba40148107005b) (w 0x1f7c2dc88c902f2 0x113455085d8806f 0x96406580c70192 0x166c01b85c101ee)))) (q (q (q (w 0x1940128437022a 0x30435786ab0006 0x184c01880850162 0x96043821f0066) (w 0x1a72019c2470c5d 0xfd419280a70986 0x36c375885a806f 0x1f04478885a80c7)) (q (w 0x29e0c3806480f3 0x1dca063c22f0cfd 0x8ac12640d585a6 0x41e2a086b481ef) (w 0x23aa075c0eb0899 0x144a0a1c2dd02de 0x28b4032418780ce 0x35606a875e8317))) (q (q (w 0x21d430281330ad5 0x2be2b080ae8267 0x122a047c311011d 0x1452141918622) (w 0x6c6117826e800b 0x1af43b787770eea 0x2b1c13e82ba8387 0x1bc43e083db07ae)) (q (w 0x171c2dc81150ba6 0x83c50a41cb8fbe 0x85e0b786b883d3 0x1a2438486c30e15) (w 0x6c4385421f8dee 0x1c0c35486f70e12 0x9be26f84d084bb 0x2c12073cb4f01cd))))) (q (q (q (q (w 0x2abc4b4428b845e 0x6f611c81bc853b 0x6ba15dc2530e1d 0x1bf443142c5845e) (w 0x2dbc54b42db8e4e 0xbd43f442f98e32 0x4dc25f42ff830a 0x248452a413785d2)) (q (w 0xb7c1e884028617 0x2abc1e988b085bf 0x8dc0de43158d16 0xb6c4b4861506f2) (w 0x13ac37e86ad022a 0x17f409b41bd8e4e 0xcd207bc59b01ee 0x8b435989690652))) (q (q (w 0x16c09bc6890e16 0xc864ba8064863f 0x1c6437b81bd0f5d 0x16cc1b98652837b) (w 0x1b3a192c2df07da 0x14120b0c0b302c2 0x5d417086650486 0x1c8c24d817910f2)) (q (w 0x17f438d87270e42 0x1c8a170c1150c4a 0xca639387210292 0xcfe54a81f709d9) (w 0x270a1acc4490ebd 0x6921aec75f15f2 0xe06508837b80ae 0x18721c3c35d0ee9)))) (q (q (q (w 0x4ac47c837306f2 0xdce08a86250786 0xe2e08f849f0911 0x1cec34d83e50cf1) (w 0x14240088512876f 0x9f43e1843f01ca 0x12640a540e5882a 0x20ec434886a8297)) (q (w 0xd7c1ad82770612 0x128c062855b0186 0x7bc37e82030942 0x181c286868513c6) (w 0xd8c2cd86150bca 0x1f1408a863508b2 0x1c6c356871f0e46 0x1b2438443d789d6))) (q (q (w 0x10ac29c43db8dfe 0xab409743df885a 0x29ec1b782e4825f 0x13d407742e58006) (w 0x18c449240ef83fe 0x24dc253827509a6 0x10464fb815711d6 0x1462189c10f0625)) (q (w 0x93a212c3a70422 0x4ac38b424f8306 0x10ee4da893a885f 0x69a127c1f3049d) (w 0x115c37041a78412 0x8bc45281cf13a6 0x5460a884c88413 0x53c13a833d06b5))))))) (q (q (q (q (q (w 0x7bc085414f857e 0x256213ac9d302de 0x83408b433d871a 0x83613a8470822f) (w 0x7bc274814b0ff1 0x24944918019045e 0xc244c1414b8026 0x1b2a13ac35b0b3e)) (q (w 0x2e605a80b90aa6 0xe36205858b0709 0xd6c1af831b0501 0xc6e20e86a68503) (w 0x97c13182590381 0xf361e686868383 0xe12045c08b0cd1 0xe161c683a90732))) (q (q (w 0xe3620688c7060d 0x66201bc0370ee9 0x14420cbc1970462 0xd5438b41fb83f6) (w 0xe6637982318e3e 0x38c33482690e4d 0xdce27583728753 0x1c5a206c31111b9)) (q (w 0x2b6c21742f985f2 0x1ac03480bc8893 0x8c417188f911ba 0x2dc3ef85c7085e) (w 0x2f631a86070622 0x112e28b84571149 0x13a42b9830b062d 0xa242c285bd0896)))) (q (q (q (w 0xd8c19882b904ea 0x2c7c3928adb11fa 0x175c2dc871b0e46 0x17c431a86070fbe) (w 0x1c8a185c34b10ea 0x1f7c2dc871f16ea 0xcc601885c0862f 0x112e293812b0dfd)) (q (w 0x2362135c26b083d 0x18941e98235137a 0x7ec3934235822a 0x1a9433841fb8cd2) (w 0x6dc35143d38cbe 0x18fc241864c836f 0x1a2c175844088a7 0x4e428644898c8e))) (q (q (w 0x4e60cd84eb10e2 0x122e3cd83710cf5 0x127e33480670461 0x128639386a50ed9) (w 0x9f4034806b0a69 0x171c38b823105a6 0x20b403642318fbe 0xe7a036c71f0f2a)) (q (w 0xe3e15a838f1016 0x30c585808b0e4d 0x11f6060847c8117 0x156c43181d7129d) (w 0xd1c05584170bbe 0x1c9c38b84eb068a 0x75e3ef85c70e46 0x192078c0f100c9))))) (q (q (q (q (w 0x3cc03241898312 0xd160ae86dc81e7 0x33a1a3c82b00c9 0x57426340cf82ba) (w 0x128e5208064882f 0x192187c30f00c9 0x2aec03244a594ba 0x12ce0ae86d0895f)) (q (w 0x3e225fc7fb00c9 0x57445640f982ba 0x3a607480648987 0x422263c5a300c9) (w 0xa9c032410982ba 0x136e0ae84da854f 0x19227fc81d00c9 0x57457040fb81f6))) (q (q (w 0x10ce21980648a0b 0x192284c15d110d 0x12e4032447788ee 0x95612a80648973) (w 0x17321abc35700c9 0x64032450d82ba 0x16602c80648033 0x1921eec3dd00c9)) (q (w 0x5740b442c18582 0x134e269806482d3 0x19223cc47900c9 0x5ac03241e983d2) (w 0x14462bb806482d7 0x192075c0eb00c9 0x5744d3426d84da 0x45e08b806482bb)))) (q (q (q (w 0x192267c4cf00c9 0x1c09a40658296 0x52e0018a7a826b 0x1afa23ac47501ad) (w 0xf144d545138ea2 0x1656880048a43 0xed62098a1b0769 0x7ec1b8895b04d1)) (q (w 0x7ee393866914fe 0xdc4134827700c5 0x1f7c2e3801516d2 0x18e33d853f0b1a) (w 0x22fa088c1110569 0x10d42304269873a 0x1c7c0ee8722856b 0x1e9c32341dd8e32))) (q (w 0x52c17f88c906e3 0x1c8c38c81dd022a 0x7760e986fd0e4e 0x139404987a70395) (w 0x2141ee41cb8ea2 0x772272c7a713a2 0x296c1f70886 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1823976541990764550),(1,1761313),(2,8523359631341660733606),(4,98967590600851),(6,80274013601808),(7,3033037474736217297269997036726999104165707793),(9,119309226369078),(10,14362787926),(12,9187564043225642967086),(16,123159598211216),(17,12214255649),(18,123159732002961),(20,62128917250080),(22,183624415182921),(23,68009936585135980966813840),(25,8782530964222789385488143158091794),(26,16107225200),(27,128657893703713),(30,9150666050926625734753),(31,13577348635934797389871),(32,517946396431884310),(33,100617260679225),(34,837748699420696601),(36,1121515066619011186),(38,846853145309220565352855535686),(41,116560246309013),(42,1711434386572673083),(44,9187487455639067426862),(45,123707273224246),(46,8117414168678488023180),(48,85772108693537),(49,4746655840236887373729822247682103),(50,5050916748230382704389428429045792),(54,7505105641131881851466907306876983),(55,247613398103517349159771635746),(60,72844274430684240670031904),(62,111829918476946136319320103),(63,132503030603822),(65,557138306461838821665126088838),(69,74961296860323657812492343),(70,1035928528602734689),(71,4280162589091381600285),(74,837755300315881527),(77,1085491219684065304),(78,3959767069),(79,1008908581581832225),(83,132503030833198),(85,522480784801194034),(87,14942295063412785479696),(88,9798991907),(91,203417369329699),(92,15704399907),(93,106663836270726),(94,313096002802961468058812172488462691655712),(95,106664641577094),(96,15234908294),(97,14362820694),(98,14905419600110310195234),(99,32439284269081),(100,106664238923910),(101,106664775794822),(102,450413291332960285),(103,69520097640875602649964591),(104,1099004767009914994),(106,69521499751034146553266263),(107,116561924391106),(108,107214464712872),(111,123617129618051872816644128),(114,487333201014085295931335507327623463551016),(115,421967084667289578646179748031015021772834),(116,1085468126920122414),(117,75264524642084675642540078),(118,1121499123834855559),(119,114861826256151609975734325),(120,100616522227758),(121,127005875298350),(123,8356649896469834682718156923093024),(124,569508639911113083534466506799),(125,8486322025807008301102),(128,7302553858654636807934968194465862),(131,3813563557017258452113489657841407308654002182),(132,75264524655623515695136815),(133,9187564043223495475315),(134,837755302798901281),(135,1121528812863619241),(136,8892344073305359663218),(137,66801121486524786490343558),(138,413),(139,136901479964718),(141,30225359365397192252915718),(144,5755929149781794578492),(147,247605539200129040543652315146),(148,1532018),(149,53332421509152),(150,123709487775768),(151,58830785044567),(152,1116992773347049504),(153,4868357730336064831845895062315120),(154,1597611),(155,41210936204776784217576136015568355360),(156,7627102180298314910977776543006775),(158,247606446115881703097323814922),(159,126458266804338),(160,8892344074953217671325),(161,1121528813869211697),(162,386577386038335467288713041540026365902877),(163,123155504037921),(164,544998784414605372),(165,704545),(166,1715924790516776992),(167,616566985868115300945946345587),(168,132505111232683),(169,1121528813870096557),(171,1121528813870252205),(172,106394622413788640529014816),(173,1711431636585504828),(174,127006680727599),(175,6369444173129812637842476311650351),(176,1360219032015683619),(177,166029410254865),(180,72544035498868365467181078),(181,127005875413038),(182,1794162),(186,13577348635934796931113),(189,175933739204664),(195,463919145969704985),(196,132503030800430),(197,1121528812326428718),(199,8892168412026620747834),(200,4464630029828477116445),(203,517972784979550255),(204,481918149437308975),(206,9187491979033058680977),(207,58827831918639),(208,282280554095039643588122443794),(209,2312442300355490579888528234397714),(210,8486484176832459489395),(211,136901480063123),(212,136901480063090),(213,12550455324),(214,100617327632498),(215,4464630012784167804960),(216,297140067983796383705297338400),(217,1855515485828022301),(218,684626311486234648),(219,113648177331480814831722524),(220,8043483056850581782560),(221,136349979033720),(222,41210611589652315237776952317257924640),(223,100066095317046),(224,136355549864131),(225,594281949282111827414069239840),(226,118761685950611),(228,136904768463029),(229,5030631862445970453754617528778798),(230,132506252320925),(231,63779258589244),(235,337599989247470345283061521753244340535351),(238,74962256289213461496807479),(242,1085491219483205826),(244,1121523313090437166),(253,62480653153573281178749314392631230519),(256,2028481148237769475477909100822553),(260,792356888744416792031225405472),(262,96723253133213552840499232),(265,7181443163),(266,616566985978867816384903127154),(267,11878760480),(271,594281947880438524078851538976),(272,3959832618),(274,70730646652354481600380956),(280,313096002802976327872976822067902047248418),(281,1121520016837673154),(282,9187307264369066508317),(286,114859759901112006355673120),(287,53330005327897),(295,1441214006856851488),(296,4237642536536500301073356450880533675463049250),(297,172631043563575),(298,1072109271000223747116519317550),(299,16107331696),(302,594281947880438504288783089696),(304,614085967375191324306421792800),(307,981902929555505267),(308,136904298832025),(309,1121523865061236851),(310,614090803521065538150564896814),(311,19940732411275648207664597181636444194),(312,9187564044875917402320),(313,9187564043225978830963),(314,7505108120034717828284770050531426),(316,544998783004925981),(317,481941791085092944),(319,11806956639300933345312),(320,8523382169133892862146),(322,117661167575174),(323,126457260597382),(325,7181131823),(327,1053921485226065969),(329,123709488128120),(330,1085496168560730313),(331,104581233990652157318070354),(332,9150593985088197378200),(333,1080992019110355112),(334,102265050824736),(336,3991996744684384869592982791661288652735299618),(337,1121528814205984817),(338,1121528813467689154),(339,8597218666330316947502),(343,777520040665255825968759955489),(344,1058472919313989746),(345,86321864425496),(346,75264524642109416533409907),(347,1630361895557537869),(348,1630361895557636173),(349,11585672271060798431291),(351,1121528813870227632),(352,1040432129102463022),(353,277331515939638287204440408098),(354,544998780790300704),(355,202317723697169),(356,123155503128600),(357,481917599413043247),(360,123709488251033),(361,517970588104065111),(362,1121515617918664857),(363,247617327739620395210714185762),(364,22415016006),(365,9150422830153904881722),(367,193520556679200),(368,614090803668639422016200654881),(370,66528037380129),(375,1925234),(376,75264524660127665011499202),(379,128657491705971),(380,871584749322847067938688024608),(381,111829881547431942942285874),(383,15200662114420499152913),(384,75264487744095128089059443),(389,2776769487173891067625875156563137566404460576),(390,517967839459205205),(391,810744701494034478),(393,9187564043225643221106),(394,6862891423489994793018),(395,8855473085555971645498),(396,4280081507253578104861),(397,1121513417552896114),(398,1121528813467484317),(399,5030631860934666042184580406362144),(400,1040455772025577518),(401,126458535796883),(402,15054128497742993694752),(403,69521278381151396816289907),(404,74962256307206964520648762),(406,75264524642110517722882162),(408,131951194415216),(410,136351656902713),(413,8855491099954480889904),(414,1121528812796452979),(415,74962256307206969016918071),(416,8892375600152152965314),(417,1121520015293784209),(418,8560329705972183662639),(419,1085494517078237230),(423,6641602578040793202721),(424,1116978479159509025),(425,1540279456911376406),(426,12618090917005437362198),(427,1085496714423746606),(428,1053965472737525852),(430,104580348519858393358008407),(438,554661820887268523127742324768),(440,102258474074128),(441,299616250256924056167893393440),(442,113652235457531251960594505),(443,9187564043225575850098),(445,8486484176836821565555),(447,297135835857889432578000748568),(448,1035947775492145267),(449,1121520016233611421),(450,1121520016971808913),(451,104580717481818090698965079),(453,1630361895557357613),(454,1080987620392665232),(455,1085491219684409501),(459,9187564043226246914162),(460,69521278245990073358565398),(461,12415533088),(463,1013431425616593053),(464,596756922666754781139208569008),(465,74962256266689966742110352),(466,981870490875019297),(467,136905640812658),(468,6288161051612162266237256459542575),(469,53332421509149),(470,1558296054712647754),(471,1558308699163549783),(472,1099002567986659442),(473,190221619183690),(474,916146661986501892092209881143),(475,8892366595144202551320),(479,100608535552032),(480,1085491219214647472),(483,1013428676434567313),(484,1441182120482643985),(485,8486515705333084250312),(486,409872650027286557),(489,7708172398803540567059825733099544),(491,614090803521065504065704116256),(492,134704402956403),(493,12766200861178796326966),(494,123155100581921),(495,25502195772),(496,15705333875),(497,1008886589872676889),(498,1085491218274820249),(500,63778184716348),(501,1597526),(502,1585333595798052896),(503,12323479010009253855312),(504,56628540203050),(505,15235178610),(507,14020070494803673833564),(508,945858184450154585),(510,120410953146502),(511,1585320401323098192),(512,1585320401323098144),(513,1585320401323032608),(514,1585320401054597152),(515,8634085135073625374767),(518,517967289569173578),(520,5050916749441116795901412765728883),(523,8486340044052197433391),(524,702641815212007457),(525,16443531378),(526,136905641074802),(527,1121523865061326963),(528,508960090381312032),(529,9187564043226247241842),(530,1121523862712033394),(535,8043618138999738548256),(536,9187523507529656582328),(537,1085466478256726062),(538,75264524642107217510154355),(540,7718002743),(541,1040432126820319264),(544,53331682918429),(545,3959881760),(546,32438814482449),(547,101167351881842),(548,8855419042360442961952),(549,8670789423107353788448),(550,9187564043223227007144),(551,1085491219952844953),(552,14020070494802197045277),(553,7708172398803540567055427149717520),(558,1531950),(560,1121528813467697346),(561,1013430325701976209),(562,15053047625036465766440),(563,13282196222757367775272),(564,72846082657523057020125360),(566,1040433780785995891),(568,3959816224),(569,1121530463137489065),(570,9187564044324886380738),(571,1040455773099319342),(572,9187564043223428407342),(573,1117020816129196200),(574,9150666051477119844486),(576,74955577788643125043142662),(577,114860719424477891580616733),(578,481941790816395311),(579,136903225057395),(580,6862891436133170233376),(581,846825948905777046959218540599),(585,70730646787462470421659686),(590,837770147146121331),(591,6937153602760262602319494629507127),(592,7708172398804647650946117236842525),(593,8892204436974610825262),(594,9798270992),(597,75264524556531677361733805),(598,1441218403963764753),(599,873799495061749806),(601,9187564044321865908271),(604,15234908206),(605,8523233532199616700531),(607,1044962122311065646),(609,126456119320623),(610,114859759901043836433424416),(611,9150670557278186610734),(615,837770145065492526),(616,2434168959229534236064487764787234),(617,616566985868155845434804166702),(620,70730646931578211273465906),(621,1035946124077326383),(622,1121523865396904051),(623,2434171436923296868801944423374882),(624,648584874647511056),(625,11878752288),(626,123151812247585),(627,1441184320042803225),(630,9150639005135377670199),(631,32989308706869),(632,100609340956729),(635,13724918087124272185396),(636,96723216235197071279128608),(637,74961665939322519102947388),(638,238056146165792),(639,127005875388462),(641,106664977424498),(642,1080943079433035808),(643,4464548965585208705056),(644,1080943079164600352),(645,75262495293066586417733690),(646,1360166259886776358),(648,129204898291758),(649,102265117949998),(654,7181393990),(656,1558304301452582941),(657,950361788238839923),(658,837770147146031219),(662,614090803521236676586074726432),(663,1121523862913581171),(665,517963990765625399),(666,2454419177556055505882184025260038),(671,432),(673,196828017123363),(675,15089887040847405711394),(676,1053928080953532491),(677,14831935579),(679,3547451),(680,1121528812863414441),(682,3514641),(683,62126366654481),(684,544961395582771217),(686,3514653),(687,702645112874147868),(689,277330306866150144393750085666),(690,277331515939561726010775109666),(691,14794739135668052885538),(692,183626025713681),(694,62126433886240),(695,3186983),(696,75264524642039040540368928),(700,132506252443793),(701,100954161410924692097859674),(702,3221610534),(703,127005942538286),(704,3547439),(705,1396182408629731366),(707,1121520015294005401),(708,4243016880121228558358),(710,3547447),(711,3383611),(712,4027015218),(713,1121520015293997209),(714,119856566419546),(715,13208332681419566800943),(716,9798991973),(722,3547457),(725,3318099),(726,1824012830304206920),(727,126453636186214),(728,1666451723256750181),(729,1837523629186318408),(730,1117015867520909405),(731,8855274910680699306016),(732,3514703),(733,28991684678),(735,299613227610234533879222730786),(736,131951194325104),(737,36574286205931623916429337),(738,8671010163816297185394),(739,3514711),(740,1116992773615460380),(741,3383643),(743,3514715),(744,85771705958428),(746,9187518997881440100524),(747,3514721),(748,136349240836216),(750,128652659441770),(752,1035928531555631151),(753,1080966175620202557),(754,3449191),(755,3481959),(756,12415623200),(759,11806461172968749006865),(760,3416427),(761,3481963),(762,1824012831176761416),(763,1950117466483327023),(764,91282533294880802793185318),(765,53332488618016),(767,136352528539703),(768,1085494518957400233),(769,1080992568462647392),(771,3449203),(772,1657391190909968401),(775,111230326025557511192182801),(776,517245814935963457858698758852144938737698),(779,1441218405239021600),(781,1080947483117223969),(783,7248511035),(784,34714700478037713882166367519380580743122765758493),(785,66528171884636),(787,960738189015586722443776229393),(788,4027015210),(789,36574175457913735997775906),(790,981863889644036125),(791,1072086299343593208860675162130),(793,981870487184031777),(794,420),(795,424),(796,1085496168560664777),(797,7181393949),(800,74962293200719307437867208),(809,15054128486197920202784),(812,1441214007192518703),(817,83572682702872),(818,2454451369135417437953835462361122),(819,896278454763978784),(821,4464630030376085225501),(831,32989040082969),(833,118207298977846),(838,30226724577590380878692386),(844,32438747398161),(848,7708172398803540684155615067988022),(857,9150404794864540024864),(859,106664910012550),(860,4026925088),(861,123155101302880),(864,594281947880438517480640921632),(866,1441182120080048145),(870,1441184320109936669),(873,517976086736068650),(874,9150593986729276547159),(877,9187564043226314358899),(879,120409006587962),(881,11878727712),(882,1711434386572542012),(883,96723216208175473514856480),(884,15089945614031377539106),(886,61146921975065661993044060364001869858),(888,131956428898385),(890,517972787999858726),(892,1558308699096408093),(894,1116994974383554617),(906,8265105217604838694970),(916,63225878470698),(917,67707889516590669651984416),(928,517972784979566639),(931,62129588371516),(936,1105966),(944,7505070978808051422927532427984912),(977,8855473083357954695207),(979,1187886),(980,196819561537571),(982,9150621011627119288416),(983,66524144861216),(985,13577857559735456055400),(990,66528238829624),(992,53332220182560),(996,12281389107),(999,1414193508939948087),(1000,62129386676241),(1001,487304290122605574901487157182466651111458),(1003,11142297321521979711530),(1004,4169446089802912235567),(1005,1441214006924009504),(1007,428),(1008,30790016974870),(1010,1360145915297792047),(1011,4464621025927287398432),(1013,175925820325936),(1014,1657386792527921199),(1015,30789479956497),(1016,3758489632),(1017,132506722082992),(1018,544988887333396560),(1020,1121528814205984944),(1022,1121523864993988761),(1025,117657543163990),(1026,12550455386),(1027,3579078221850168655904),(1028,3481935),(1031,3481903),(1034,819738704729284624),(1036,56628540211247),(1039,3416445),(1040,6174761042),(1044,3221610538),(1047,1008908581313396769),(1048,3221487645),(1049,1035930179346415677),(1052,128653330300989),(1053,13208413754460270542886),(1054,118209782104198),(1056,8634112177563386011744),(1061,3481969),(1062,12349530259),(1063,123159933321309),(1064,1414189110893436975),(1065,1414189110826229789),(1066,1441182670238515217),(1067,26391433527334),(1068,53332488683552),(1069,66527433523256),(1070,277330306866150144393750110242),(1071,4464634542775094181944),(1073,66528171720760),(1074,132506990542897),(1075,1360145915297783846),(1078,136349642858551),(1080,11437499272096421175334),(1082,416),(1084,1657386792460615727),(1086,96723215973965194959642656),(1089,13208918158718316372038),(1092,131951059410991),(1094,1657386792460615728),(1101,75264524642039040540377120),(1104,62129386946608),(1105,136903694032953),(1111,7785513052),(1112,66528171753532),(1114,7584178193),(1117,62129588273200),(1118,62126366777376),(1119,15101264077),(1120,1117016417008984216),(1122,53330273763357),(1124,544997681010171936),(1125,63225945612343),(1131,106391228167837584139681824),(1132,53332219789341),(1135,247615514018863101733507317766),(1136,127007620407462),(1138,175925618802717),(1140,1630365194696540234),(1141,1121528813870252208),(1142,85771571142672),(1146,1085496168627806416),(1147,1504261106326790231),(1148,53332421574688),(1150,1585329197751697440),(1154,1540287703248683030),(1157,62129319895057),(1159,206716307021912),(1160,12282282041),(1161,1950159247186976800),(1162,1121530462130856089),(1165,1121523315305160857),(1166,108203325485551235583762519),(1169,1121530463808970968),(1170,1121528813870317752),(1174,123709823844433),(1175,15571148995),(1177,15101239504),(1178,1121530462734590009),(1179,1121528814205984976),(1180,127005874397230),(1181,11806956639300933353504),(1184,1441218408795824169),(1185,1842027227269890082),(1186,15101263953),(1192,9187564045425672847533),(1199,119859250954375),(1204,4026990624),(1206,11806997156850347401248),(1207,1441214006319906845),(1212,123155772473377),(1219,9187491977384999534737),(1222,14497275987),(1226,1657386792259289135),(1227,66498742345067553988214924),(1228,9187564045425673085073),(1231,1711431637659377756),(1240,202317723664461),(1242,321),(1243,931005871798895180185370263648),(1247,4026990640),(1248,63228093358167),(1249,1558308699096408138),(1250,1585320400987529296),(1252,1044962122311319761),(1255,9664774191),(1257,175925820325920),(1258,175925820260384),(1259,972892429752672403),(1265,175929981050912),(1266,13872496536165609562167),(1267,121510330310792),(1270,14905419600110645796898),(1273,282280555164959807612756787240),(1275,136905372786883),(1279,100063209406518),(1282,13355924648408021164079),(1285,14429913271),(1286,1008885487811043375),(1287,107212048482320),(1288,126458267320454),(1291,1441184319505956881),(1292,136904701403248),(1294,8486511180284925698087),(1295,1121528813870399654),(1297,91282533493061179851276335),(1298,96722330548270654896406560),(1300,183625354764368),(1304,123155772080189),(1305,62126165450784),(1309,837768498281513018),(1310,1085496168627437740),(1314,12282282131),(1317,123154295685178),(1319,931005871798895159290219675704),(1321,9150639005135377129515),(1323,12415631392),(1324,1013422628717961364),(1325,463903200903553035),(1327,118209782104209),(1328,119857237205085),(1329,1062978720112451754),(1331,1013429777423040668),(1332,8634112154473641828406),(1334,121510666248348),(1336,15100256345),(1338,1116994972370288697),(1339,1085491218274975889),(1342,13355929156955920621615),(1345,11437373171306787553299),(1346,9150269687976640061527),(1347,873799495061749894),(1348,1612345848116207654),(1349,131955691233424),(1350,120409543729286),(1352,100615112933462),(1356,132506252288153),(1357,1121528814071316649),(1358,1080963972637270070),(1360,1441218405171912736),(1361,2312442300355490579888528234397719),(1362,94909827478753528008081455),(1363,1504258906900848657),(1367,12483526717),(1368,8855491099955487432747),(1372,1121530463808970936),(1374,136904768413877),(1375,14020070494802264154141),(1378,1657386792460754961),(1381,8855446063958139985952),(1384,124806650757288),(1389,1080966171660525626),(1390,1116992770998689846),(1393,127006613635255),(1394,136903225057464),(1395,1612345298024849446),(1403,183625623232592),(1406,1008927826593251472),(1407,8265123215512351850589),(1408,32438747373585),(1410,58827899101231),(1412,123155772538913),(1413,9150548933144977547322),(1415,981886983817895994),(1416,981868287690743863),(1417,9150688561780017922200),(1423,8634112156672665083962),(1427,127008761364646),(1428,544988887064903712),(1430,91277847448039477437923375),(1439,202317723664401),(1440,7896044216647773003834),(1443,106664977424530),(1448,224307486441571),(1450,1040438178900009106),(1458,183632468435031),(1463,9150593984536695742522),(1466,1504264404861722711)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2575367 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2a0c52d806b0001 0x1e443d18169018a 0x19640b881730d9e 0x72c11787eb09ea) (w 0x74c1b587bd121e 0x77429681f70296 0x163408a86150b36 0x13d412840018a7e)) (q (w 0xb944d8822f09e6 0x1dbc3bb87ad136e 0x185431280010d7a 0x77408a859b0bfa) (w 0xbba000c52d03a6 0x2a0c01941698872 0x5a60b487268067 0x945b740018002))) (q (q (w 0x60422f864710b6 0x174c557832501be 0x1c7c3d7811512d2 0x72e0fb86ad0e36) (w 0x72c296c1f70885 0x72c22187188397 0x5c44df41cb83ee 0x77c02581a30472)) (q (w 0x163422f84f50b06 0x14fc42d88630f7a 0x1ab438d871f01c6 0x1ac08d41a383ee) (w 0x14fc2c680e303be 0x7dc22fc9bf02e6 0x16ac3fa804c8a7b 0x158c4f6828d0522)))) (q (q (q (w 0x13d40b8853d0d8e 0x26fc2e3842909e6 0x1f7c42d88630f7a 0x68c11781f706d6) (w 0x13940a5836b0962 0x25e2000c0010396 0x1d443d386bb010a 0x1dcc117853d009b)) (q (w 0x52c00087190ede 0xb5a000c1690396 0x1f0442c817d05e6 0x1e9c32e41cb88e2) (w 0x72e3c586d70396 0x26fc03581730235 0x46e29f858d03be 0x1ebc0c289d306e1))) (q (q (w 0x166c0e984f903ee 0xe4017428d822a 0x1c4c1b8814108d2 0x89c55789d3039a) (w 0x7dc3d7896902de 0x166c000828d098e 0xe6464802f822a 0x1c4c32381410af1)) (q (w 0x5bc55789d3039b 0x7dc3f787af12d2 0x166c017803909f2 0x600081d3022a) (w 0x185409c86ad0461 0x181c29f858d022a 0x181c2d8806d0c6a 0x52c00185270c6a))))) (q (q (q (q (w 0x617781f70002 0xc3348b0b030d 0x29432a402f8296 0xe603887a7076e) (w 0xeb2036c4eb149d 0xdbc1a688df161e 0x68c38b83e506ce 0x4e6035871b0cd2)) (q (w 0x5dc1e083030ca9 0xd420c3c73b02de 0x40b4423187ca 0x5a60b78a768003) (w 0xa36117847110fa 0x135a16bc8190e3d 0x21c21a6c42d084e 0x6141b840338066))) (q (q (w 0x298a1b7c7f106cf 0x91408c84bd0932 0xeb616e88cb0e52 0xb5e391817905ad) (w 0x191a195c32b06fd 0x149c224437f804a 0xb5a1dbc4390e32 0x144c04f44278872)) (q (w 0xedc234c4390853 0x131e21c82d7097b 0x7bc0fa85870cd1 0x1c4c391836f09af) (w 0x150621c84c70002 0xe7420583bd1381 0x171c2938717093e 0x52c00084c70fbe)))) (q (q (q (w 0x1d4401a45458a82 0xeb61c183ad006b 0xeb4299c5330e5d 0x4542fe8527012a) (w 0x42a0814b0a8a 0xeb61778427098e 0x166c1e184c511f1 0x147a213c1150c4a)) (q (w 0x11d616a831b08ea 0x103638c840d0e2d 0x13160fa80670b11 0x1c6421782eb06e1) (w 0x2142d744c78a4e 0x10e426345418ea2 0x136272804c898f 0xcaa263c2ef098e))) (q (q (w 0xd6c55783270cfe 0xd8c323833d004a 0x23e417582e3002a 0x1c5c21782df017a) (w 0x174c28081d30e36 0x1c6205ec439022a 0x429380bd0872 0xf0c4e040bd875a)) (q (w 0x52c29384390e2e 0x287401942df817a 0xb7c38c86bd0ede 0x16340e980bd0296) (w 0x1c7a019c4c70a7e 0xcc17740bd8b2e 0xcf41e584608067 0xa9216fc7130712)))))) (q (q (q (q (q (w 0x2c3c4e042e38e26 0xb8c38b849f07ca 0x74c38982df002a 0x1f7c2e38033075a) (w 0x617784390002 0x1c9c39183670f5d 0x3fc05980e68067 0x1fc4438822b0452)) (q (w 0xd3429f858d12d2 0x39e0cd86350c0e 0x75a07fc4390065 0x75e21b847f0a4e) (w 0x407f871b0296 0x1d44042847c81ff 0x8ae3a881ba8453 0x25216fcaaf0b21))) (q (q (w 0x3fe07f80010452 0x3fa114c7a700c1 0x1a2a07fc0010382 0x13ac2898aaf0632) (w 0x74c38c87270dfa 0x1e9c4bc41c18872 0x70602681c085c7 0x5427585c30e2d)) (q (w 0xf941c786690a4e 0x1c9c0e080ff03a6 0x19ac2938b0e8633 0xc9e39383190d16) (w 0x5416284c50d01 0xb160e983e5071e 0xc9c1628aaf035d 0x12820d7c0ff0382)))) (q (q (q (w 0x163c2e5881f0a4e 0x8b4125859b0b3a 0xc9c0d782c50d46 0x52195c0ff0382) (w 0xf34184831105a2 0xcac436844f0eda 0x66c16281af0d46 0x70407f81d3064e)) (q (w 0x1e9c0528646835f 0xb160d783190d16 0x19e03387510565 0x74c1f283350fc2) (w 0x18b434942b38336 0x16940bd825485a3 0xb14159809482f7 0x3fc0e081af0296))) (q (q (w 0x8bc22b885e81ff 0x125c24c892f09d6 0x4d42ff87130e96 0x407f825f04b6) (w 0x1c9c464872281ff 0x22f43cf41af81fe 0x4542cd84f884ab 0x95407f81d31192)) (q (w 0x18ba0d7c0ff035e 0xd340598591048a 0x1634303806910e2 0x52c29f86350fc2) (w 0x75c00040b38336 0x75e38d81af0296 0x16342a7815f0fd5 0x75a0afc22f0b4a))))) (q (q (q (q (w 0x6bc07f81f70166 0x2cc121859083af 0x75c39382438336 0x1c9a0d7c0ff035e) (w 0x421b81d3037a 0xaec29681bd8962 0x74c0de853f0a9e 0x73455741bd835e)) (q (w 0x1ebc3f7896902de 0x7360e987270dfa 0x75e0de81af01fe 0x75c08a859b0519) (w 0x6bc07f81d3037a 0xc5b782da837b 0x1ac07081e083af 0x74c21c81d681c3))) (q (q (w 0x1be434541d7837a 0x113c1f285cf0e2e 0xc0d7808b0fbe 0x6be0eb81bd0296) (w 0x163407084810165 0x6f40a580ff0a7e 0x3fc0ae81af0336 0x2ce177800103a6)) (q (w 0x18941b483650c21 0x23e4095847112d2 0xc12070c22f022a 0x24dc3fc848700fe) (w 0x96c09a849681ff 0x112438c41af84be 0x119a0ebc439037b 0x16b42f5816501ba)))) (q (q (q (w 0xffc45082a906d2 0x10340bc83c3138a 0x1c8c38c871715b6 0xc0a585b10486) (w 0x174c2c0860703ae 0x12f408a853f0c6a 0x2cc2808001086e 0x6447541d78a4e)) (q (w 0x10bc47c82dd06c6 0x144c55740198e2e 0x1e9c1b184d283c3 0x149c38c871711f2) (w 0x95600080b303ae 0x176a12dc3c30ae1 0xe442028b1102f6 0x104426982dd06c6))) (q (q (w 0x72402e42a9804a 0x3fc07582cd00bb 0x123c24a8671126e 0xaa400a86db098a) (w 0x15c412d83bd109e 0x726117846b03a6 0x96e3d3839109a5 0x92c2cd858f0f9d)) (q (w 0x8bc12d867303ea 0x1fe427e860a84b7 0x5436d848f076a 0x9540e4875f04b6) (w 0x75c293800103a6 0x1744bc41c98166 0x121c57e82cd028e 0x24dc07f87a701d6))))))) (q (q (q (q (q (q (w 0xc36d848f092a 0x40eb846b0392 0x844226405d8166 0x27dc16a89251236) (w 0x2494285866881d7 0xb741b18201021e 0x17ec42c82370472 0x1c6438b83c31136)) (q (w 0x83207fc6ad0e36 0x3fc087c1150b36 0x75c29380b30002 0x266432340ff80ba) (w 0x1c6441780ad01d6 0x75c02e80ff0486 0x1f202ec0b30002 0x181c37681650a62))) (q (q (w 0x14fc31a85fd0b02 0x5e42b681f1022a 0x10dc35687231466 0x1f605985010002) (w 0x2ae2016c02d0b65 0x63401083d90736 0xedc0ab895102de 0x17406980010166)) (q (w 0x107c03b8ab881d7 0x25e401080a107b2 0x6340aa8435028e 0x55c4a88153090e) (w 0x3ac0eb89f708d6 0x4059805d01a6 0x1de38984d680bb 0xdba050c4630c8d)))) (q (q (q (w 0x2cc02e80d380ee 0x2d4403e40eb8e46 0x3ac2b682391286 0x1c8c08a859b049e) (w 0x10dc23f86ad0e36 0x118203ec4390002 0x27dc23582f109ba 0x174000807d01d7)) (q (w 0x9a4334407d8166 0xd0c2438045060e 0x129207fc7130706 0x54e1ce840f13ae) (w 0x54c16e84571329 0x102c052840f09ba 0x434345839d1236 0x1c8c08a85fd01fe))) (q (q (w 0xe74033804082a7 0xd0c2438307117e 0xb7c299814b0706 0x1f40a9819b0296) (w 0x4059805d0a4e 0x17400081530486 0x174075807d0166 0x617780010166)) (q (w 0x74c18b830b0029 0x77438c80010e42 0x17604480948083 0xfba020c4390081) (w 0x1f7c2dc87a70de2 0x104214805d0006 0x8dc09e40418002 0x7c40bf812680fb))))) (q (q (q (q (w 0xac03e89690d72 0x1c8c12786d311d2 0x1c6c38f8b1f0e42 0x21d42f881150b36) (w 0x139c34e402b8002 0x155c32a407d8cf6 0x2ce1de823c812b 0x18942cd839d0816)) (q (w 0xae21c802a81d7 0x9f417d81d90925 0x1c7c39087170732 0xbb43b041278002) (w 0x4f63d383ef0af6 0x1b639386fd00d9 0x191c0ce83430219 0x126c0368127058e))) (q (q (w 0x74c38987210e46 0x181c08a86150bfa 0x52c02080010c6a 0x1b602e80418056) (w 0x54e3c7890b0cad 0x66c036813d0265 0xac001814b0082 0x181c3ef85b903a6)) (q (w 0x94c16b80010c6a 0x1a8a015c53f0a9e 0x7dc465822d0456 0x193a020c43701ce) (w 0x161c096406d8f4e 0x1b7c0de40e78526 0x1c6456286470062 0x439081150bfa)))) (q (q (q (w 0x34c019412d8e46 0x10e4019c723025a 0x17602e82f681a7 0xd8c1de892d1175) (w 0xca416d83f7048a 0x45431281d30e4e 0x439080d308d2 0x28417b41338e46)) (q (w 0x4cc07f82c7021a 0x1c4c39087230936 0x11a400081150bfa 0x286000805d01a6) (w 0x1bb205ac0b502c1 0x23240f8849b0472 0x1c8c0bc87db0ada 0xac21b86ad0e42))) (q (q (w 0x28408a85fd0b36 0x1c62015c4390002 0x2840bc80d38676 0x103a07fc7230002) (w 0x1c4c1c1810d073a 0x5d415e8664821b 0x43439386fd07ee 0x21e424d82dd01fe)) (q (w 0x1c6c390872302f2 0x45431285fd03a6 0x14fc2c080b50056 0xda07fc0a10002) (w 0x284000802b033e 0x19ea099c0ff0336 0x7bc19f81f50b0e 0x166c0e9873f0fd6)))))) (q (q (q (q (q (w 0x4cc07f8001022a 0xabc05080ff0e82 0x16342a7802b01fe 0x13da015c0a10a7e) (w 0xe0c55740a18666 0x1c4c45d856d05ba 0x232439381790e42 0x1c8c019812d0002)) (q (w 0x126c16383708067 0x4542fe80010e42 0x406940ff8e46 0x34e39180ff02f2) (w 0x22ec16e810d05c1 0xcc07f817901a6 0x435687210e46 0x166c19f89d28067))) (q (q (w 0xcc00081d3022a 0xda07fc04d01a7 0xcc069812d8516 0x4aa07fc0ff0002) (w 0x5b43d387690de2 0x12dc01687c08267 0x137c37483cf07a2 0x11c428080b90842)) (q (w 0x18941ef87df0b72 0x7c4099822f022a 0x3fc000802b12d2 0xac0e18033045e) (w 0x3fc28080010066 0x1e4455883f0805b 0x40168033117a 0x45405c80f68267)))) (q (q (q (w 0x407f85010066 0xb40bc8133086e 0x16040ea816681ef 0x8bc29f822112d2) (w 0xb401980f71562 0xb60168acb0002 0xfec45d84ef09bd 0xf7c05c849b0e8e)) (q (w 0xd408a8625045e 0x61403640f7806e 0x180c13781f10fd6 0x3dc35e876f0eee) (w 0x4b401b81150b36 0xac01980ff0a02 0x6c2016c02d0002 0xf7c33d867d0cc2))) (q (q (w 0x3aa07bc22f018e 0x189407b40eb822a 0xb401980eb022a 0xac06985010002) (w 0x3de18d898681a7 0x1a7207fc39d03de 0x1952096c657014a 0x9ec34d413384f6)) (q (w 0x4ce0a58133014a 0x166c3f587a7051d 0x2bc062413d822a 0x2504077817f030a) (w 0x26411783df0fd6 0x1c431286150b36 0xb941ea82508133 0xf7c19b81850c7e))))) (q (q (q (q (w 0x1d1c0e780ef137e 0x4f43d38099155e 0x74c19f802d07ea 0x166c27680330172) (w 0x45431286150bfa 0x18aa04cc00101a6 0xe8c1c68289077a 0x1e9c11783df1182)) (q (w 0x2e4001802d0132 0x45431284ed0066 0x26601a800101a6 0x1faa057c39d01ed) (w 0x13a449a40c5851e 0x8bc3a3853b018a 0x166c1ce840b077a 0x65426f40ef8c4a))) (q (q (w 0x3143f587e10936 0x8bc1ef80b90b36 0x19ea05cc1150c4a 0x2e412381f5111a) (w 0x184033838305ba 0xb401987a701de 0x17f401580990a02 0x4069814b022a)) (q (w 0x126c16384a48057 0x17f4015800b0e7e 0xae01a8001022a 0x26633e80a30d3d) (w 0x166c01981790fd5 0x1e5a05cc02b022a 0x74c19f80b90516 0x31601580010066)))) (q (q (q (w 0x34e2c382cb0cf5 0x34c39a84d10e7d 0x2e40f781f103ea 0x2d4016803302f2) (w 0xac000853f0b02 0x1a7a05ac0c50a02 0xb2c444834310a6 0x31405a87430f2e)) (q (w 0xb4015853f0a9e 0x219a015c0010066 0x14fc2c0819903aa 0xce58f80bc805b) (w 0x1f5a05ac0450cd1 0x1fc205cc11d02e2 0x87205ec7c10286 0x14fc2a788190482))) (q (q (w 0xdfc18a40c58336 0xb6c38c85ef16de 0x7043a081d30e4e 0x4542cd81d30dce) (w 0x144c24440d38002 0x3ea077c7190f4e 0x8840b781191536 0x74c077819b08e2)) (q (w 0x3be06980010056 0x92c3f882370541 0x18d42f281150b36 0x7c40f987d281ef) (w 0x1c7c07180b901ee 0x1ab438d8721163e 0x14fc2c0802b0962 0x3de00086350bca)))))))) (q (q (q (q (q (q (q (w 0x1d043c780c502bd 0x140407780f7018b 0x34e000853f01a6 0x34c0a580330851) (w 0x3be00086350bca 0x3bc3a0846901a5 0x34e00080d3006e 0x2abc0b781410815)) (q (w 0xb6c30b87af06c6 0x1c4c01581d30e4e 0xf9c1a4808281df 0x113c3d38751117e) (w 0x19a454d839d0816 0x1ae433f81ef02de 0x3bc18e8aaf12d2 0x4542cd80d30e26))) (q (q (w 0x20e21c802b0002 0x49c152844f0115 0x52c001802b0e26 0x34c31a86070106) (w 0x20c000805c8107 0x1cfc18e812c80bb 0x191c1e38aae8107 0x68c2f7861706c6)) (q (w 0x166c069871301ee 0x14fc062805d022a 0xca045c05d0002 0x17400086350bca) (w 0x153c129808b0296 0x29c25540338a7e 0x1c9c0f0861680bb 0x3ea045c1150b36)))) (q (q (q (w 0x19a2062c18b02a2 0x29c11f8a3b0092 0xd8c0c580c502de 0x1c5c09588f905ba) (w 0x74c38c808b02da 0x9ea024c02b0066 0x1c5c00a80d385ba 0x5bc0b6838f0782)) (q (w 0x74c30b87af155e 0xac00087210e26 0x2abc03b824a81df 0x1240778727063a) (w 0x4542cd80330056 0x2aba024c71f0e26 0x185c5b78647004a 0x1de39381a30bde))) (q (q (w 0x77c11b81731545 0x166c12587f103b6 0x3be29f858d022a 0x13a40b683e90e2d) (w 0x174c32983630a36 0x7bc0f881f30a8e 0x14fc2c080b901de 0x1c6c38f80e30e42)) (q (w 0x1c6403b80330d5a 0x408a859b0092 0x1dc1208a2280ef 0x1c6c07180ef03a6) (w 0x160402480b90066 0x4390871f0a7e 0x22fc23a40778d5a 0x19a403b86fd073a))))) (q (q (q (q (w 0x2e407781ef03ea 0x1c8438f804901c6 0x74c356871b0e26 0x14fc2c080330056) (w 0x5b43b640498002 0x159c30680a107d2 0x1e9c0e5865d02fa 0x1b5c3bd81f103e6)) (q (w 0xf7c550847113a6 0x166c0198077845e 0x28602481150c4a 0x3ec05cc1190c51) (w 0x5bc01580a11536 0x8bc00081d308e2 0xcc0b640a18092 0x1a8c241876c81df))) (q (q (w 0x1d2c34083e5089e 0xac00081d30dce 0x19ec069867081ef 0x5b406280150cf2) (w 0x7bc07b80e701d6 0x31c23889d302de 0xac0e980a11542 0x454312859b0066)) (q (w 0x1f7c2e7853f0a9e 0x52050c0490002 0x16d43b6802501c2 0x21f43bd86d7154a) (w 0x3bc11783df1542 0x454312859b03a6 0x124000853f0a9e 0x109c3b340c58142)))) (q (q (q (w 0x3bc01680e18eea 0x166c062822f13a6 0x2840248001022a 0x2a8406380f6818b) (w 0x153c08a86250b36 0x39e3ef85cf0a7e 0x19ea075c0c50092 0xb439f8657015e)) (q (w 0x31c4e98a1703de 0x28406280eb045e 0x4542cd80330092 0x117c0a540498002) (w 0x10a4242871e8143 0x12400080370296 0xa2c0268048815f 0x1240008037015e))) (q (q (w 0x191c052868a815f 0x1c7c01787a707ca 0xac05780490e26 0xf943d3812c805f) (w 0x1cfc3c7827d0916 0x1fc1e040c58296 0x64c06840c78606 0x102c3f08b130672)) (q (w 0xbf41f2814100ce 0xb42075c3c103ca 0xcd407540ef8266 0xb740b680ef07ca) (w 0x52c00181d30782 0x31c3ef85c7018a 0x7dc118886c818b 0x31c062816f0fd6)))))) (q (q (q (q (q (w 0x1cea062c1150b36 0x190416e82d904fa 0xbc062826304ca 0x43ef85b90066) (w 0xac02480af0296 0x4340698716805f 0x3160a587210e3e 0xe7401c894504f5)) (q (w 0x31c11482d1025a 0x1240a58001063a 0x2bc019802f02da 0x4bc397402f8056) (w 0x5b4017873f0e76 0x1240a580330002 0x77c0348138805f 0x1bf40718071089e))) (q (q (w 0x1ab438f83a90e4e 0x14fc2c6802b03a6 0x1240a587df0b9e 0x14f2038c02f015e) (w 0x34e3bf879b045e 0x8bc12383df0235 0x52c07180d3165a 0x1e3c0c382ca81a7)) (q (w 0x160408a862501a6 0x1c4c03840d38a7e 0x124000802b01a6 0x282038c02f015e) (w 0x1e3c041807d01fe 0x28203ec31d0efe 0x2c1403e4083848e 0xc741528aaf018a)))) (q (q (q (w 0x4542cd80330056 0x2bc01780710002 0x8bc04140338092 0x1c4c39f873b0596) (w 0x12401780330e6a 0x166c03b402f8002 0x22c02081150c4a 0x39c0454033805e)) (q (w 0x37c19240338066 0x1c9c38c87af02e6 0x4542e986ad0e36 0xb44e940418066) (w 0x166c3738041045e 0xcc0e98001022a 0xcc0e6802a805b 0x5741464041805a))) (q (q (w 0x74c019802d0082 0xac08a859b005e 0x2941f2868a805b 0x31c02286470cd2) (w 0xf9403140338e26 0x7dc00181d3025a 0x11657b82d08083 0x64c1d880850971)) (q (w 0x102c3f08b130672 0x1141f2839f00ce 0xf0416e81e50082 0xc3ef85b9018e) (w 0x1fac0b782950296 0x5ec0b681150b36 0x134019822f03ee 0x4015853f005a))))) (q (q (q (q (w 0xec57b4045805e 0x1cfc39787a7141e 0x5ec0b68045000e 0x4542cd81f70fd6) (w 0xcc11787df0b72 0xb4000853f009a 0xf9434040338056 0x31c32e83510152)) (q (w 0xac02680330e96 0x41442b4033805a 0xee0fc80dd10b6 0x41a022c94308c9) (w 0x104c0358069056e 0xec1a281df024a 0x26fc02280fd01ba 0x1c5c3fa829110ba))) (q (q (w 0x115c27a84f30112 0x27c38a89e50a1e 0x74c356871b0e32 0x185401784370962) (w 0x171c29f858d022a 0xac43a85f10fbe 0xdc019814b0006 0xa2c0fb802d0002)) (q (w 0xb400080370066 0xec14587268077 0xcc0168001006e 0x5bc53b86468077) (w 0x2abc34589bf014a 0xbc38981fb07ca 0x14fc2c681150c2a 0x52c01587df0b8e)))) (q (q (q (w 0x1160fb803b005a 0xf041818b050081 0x57411787eb02de 0x166c0e981f7008a) (w 0xec019802d022a 0xb60158001005e 0x5dc1e083030cb9 0x1d2c3cd82cb02de)) (q (w 0xcc01d802d0e4e 0x2722016c02b0002 0x5bc47582bf0502 0x286405e87f106c6) (w 0x41f0846b0962 0xce016802f0056 0x1ae432382f30d19 0x5bc03f87c110b2))) (q (q (w 0x7cc492810b06c6 0x1c6400c803303de 0xb401586ad0e36 0xbc015810f005e) (w 0xc36d4019805a 0xbc00083e10032 0x1a3200cc02b005a 0x126429b83690d8a)) (q (w 0x1fe427480150c8e 0x5bc4918377042a 0x2f44b487f106c6 0xb4017802b03a6) (w 0x408a86250b36 0x28ea019c71b0d5a 0x1ff41d080a70312 0x19a431c841d074e))))))) (q (q (q (q (q (q (w 0x7bc0fa89251572 0x11ac00087190066 0x64015802f005a 0xafa020c4430077) (w 0x18e420e80d709c6 0x1160f789251572 0x2864000803b0082 0xbc01584b1005a)) (q (w 0x2ae200cc04d0032 0x1c6401981ef0836 0xac00c810907c2 0x401681d3005e) (w 0xcc02284428067 0x4241f084b11432 0x74c017802b0032 0x852019c001005a))) (q (q (w 0x2b42128647031e 0xf842358719105e 0xbc01580190212 0xcc000802d03a6) (w 0x1fe40b782ca8077 0x17c401d8a7d0932 0x104c019803710ea 0xac0e980190212)) (q (w 0x66016802f0002 0xe740fa84710cd1 0x286415a40338fe2 0x6414a84b1005a) (w 0xee0158001005e 0x7940b780330625 0xec1cb8423147a 0x11ac2588a190002)))) (q (q (q (w 0x64015802f005a 0x10d419689c88067 0xcc001846104e2 0x28642358019052a) (w 0xbc2588001005a 0x2a433d40018056 0x2ec50f40198cae 0xa3c238402b8182)) (q (w 0x191417a86c0805b 0x1a52017c0010e16 0xce3bd875f0322 0xf141d581450801) (w 0x157411688c50d9a 0x4542cd87df0bae 0x1db40dd803b8d46 0x106046878b0dae))) (q (q (w 0x22c410181710585 0x274c4ea89e300aa 0x1dec23f84b1045e 0x283420340458d7a) (w 0x294c0b1865c8093 0x48c0bc8828809b 0x218a031c7750eee 0x19e27580ab0f92)) (q (w 0x437b88bd0e15 0xae4fb802a80d3 0xbfc035c7a70c89 0x4385870f022a) (w 0x1de1b1866680e3 0x12741ad836104ae 0x1f613680f30a46 0x1e9c03fc5570cb9))))) (q (q (q (q (w 0xba40148b2916de 0xd4038807d0186 0x1c6000844a8053 0xa408a859b0411) (w 0x1c438480130dee 0x1c6000870b153a 0x40178025043d 0xd7c1358286805f)) (q (w 0x45c14d87c106c6 0x1f603884cf0052 0x148c1ad807706c1 0xba4038807d01e6) (w 0x2dd42a0869a80ef 0x1f63ef85b90882 0x1f40f4827f1681 0x4542cd82e90f82))) (q (q (w 0xa403b807d8186 0xff41bd402980e2 0x69203bc4cf1422 0x133c24e80f307fa) (w 0x274c0f784ae8107 0x166c12b87430117 0xa4050c723022a 0x11b42e0402980e2)) (q (w 0x1b6307806c80e3 0x1c64000870104fe 0x1ddc08a85fd0b36 0x1cc404540ab8052) (w 0x166c055808b80b2 0xa43808719022a 0x228c45040298002 0x1c3c00981791466)))) (q (q (q (w 0x1c2c0148a9d0fce 0x5e41df80ab8002 0x244c2dd40af8052 0x95c20b8028817b) (w 0x2ac03880ab015e 0xa456580af04ae 0xa4177802e8053 0xf63a8803c805f)) (q (w 0xbc09f87511079 0x1d4454840718052 0xd2c01780710582 0x1aa40d8402f8052) (w 0xbbc3848b290e06 0xa400086f7153a 0xf4038c02f0186 0x13fc1f98b26807b))) (q (q (w 0x1c4017803d01e6 0x1d442d7403d8052 0x1c403e803c8157 0x1d4405f402f805e) (w 0x201c37f403d89fe 0x1bdc54e816d02f2 0x5e401483bf0002 0x284385402f805e)) (q (w 0xefa038c001005e 0x1f6000870b1112 0x95c198802f00e2 0x212c036402f805e) (w 0x1694045406d8c6e 0x1c0403687190a7e 0x1b601787770002 0x1b6036802f1595)))))) (q (q (q (q (q (w 0x1cc4038c2c10079 0xa4000802f0e02 0x18c38c406d80da 0xa4177806d005e) (w 0x18941de8abe8053 0x1c3c08a831f0d12 0x437b86fb00b6 0xc8c041402f8052)) (q (w 0x1b61eb872680c7 0x2472045c4450d45 0xb403f86370bce 0x30c0368527012a) (w 0x1b63d3802f00c6 0xbc03fc4cf0701 0x182432340a180da 0x32057c7270e3e))) (q (q (w 0x20ec0088535008e 0x193413e835505a6 0x171c2888471030a 0x179c22c87a90fbe) (w 0x24743d940118c6e 0x179c42584590022 0x242c32e40118c6e 0x20ca008c7a70022)) (q (w 0x19540c286b90a82 0x212c3d380af0022 0x28406185b10c6e 0xbc03686350c0e) (w 0x11e12b849c8023 0x95c02380f10175 0xbc00880478e86 0x9d424384088023)))) (q (q (q (w 0xbe31a86070712 0xbc2cd86250165 0x149c37b8a69022a 0x44000838900c6) (w 0x149436f402f8052 0x9f4293849301b6 0x1882036c0010dee 0x194431f845b096a)) (q (w 0x60c0bf8185087e 0x2abc01686b9082a 0x1e9c2a1827d0112 0x179c061806d0a4e) (w 0x45431286370be6 0x20cc35c402f805e 0x1e9c32a8089030a 0x16c350402f805e))) (q (q (w 0x45431280010dee 0x1f7c2e7853f0a9e 0x71414d841e80db 0x28608b83890106) (w 0x2cfc1b188a30fe1 0x1c5c32382d3030a 0x32059c1150bfa 0x1b32006c0851216)) (q (w 0x34e31f822d09e2 0x2cc08a859b1216 0x28406184cf001a 0xa4008806d0f4e) (w 0x1e9c04a4011805e 0x1c2a008c0110e3e 0x460008011008e 0x152c09b402f82da))))) (q (q (q (q (w 0x16c17786ff0e12 0xa400086f70df6 0x1ada023c02f0022 0x2ba036c0850ea2) (w 0x61422940958f4e 0x1694557802d049a 0x454312853f0a9e 0x1b43d387df0b9e)) (q (w 0xbbc31b884b012a 0xb6023802f0022 0xecc2c8811f13e5 0x40c156809d03fe) (w 0x1da43cf8797049a 0x1a7c2db87830e46 0x4036802d0bc6 0x1f7c2e7853f0b4a))) (q (q (w 0x44017804705de 0xbb43d38648805b 0x1cec397873f04f6 0xbbc01683eb0e86) (w 0x972016c011005e 0x4417780010a02 0x267c2e0402f805a 0x145c3a884e90bba)) (q (w 0x35c1c6829f077a 0x17c1138a590466 0x2a2c0f7820f12d2 0x2141a18383095e) (w 0x454312802905de 0x17e22384ae808f 0x2abc4b4809583de 0x440d480470143)))) (q (q (q (w 0x1cfa017c02d005e 0x1cd438987430362 0xbbc280802f0d62 0x15b2008c02d0022) (w 0x1bdc02d8689045a 0xa400880010e16 0xbe01886b6805b 0x130c35b40478126)) (q (w 0x4401680b38062 0x69400f849c805b 0x2ba06ec4db04ce 0x4431b884b117a) (w 0x38e238872281bf 0x44016888901be 0x39e21e87d081bf 0x2cfc2b4843d02c9))) (q (q (w 0x1462075c71f0c8e 0x2964166899703a2 0x228406b839f08ae 0x161c16e8a8b15ca) (w 0x39c41940d78706 0x35c31f856902ca 0x212c01480eb045a 0x89c28481ef1112)) (q (w 0x18dc40788090a0a 0x38c00880df005a 0xb6008802d1112 0xb438988bd0e85) (w 0x1e9c35940118022 0x1c2c02d8689045a 0xb601480010dee 0x440368aaf0875))))))))) (q (q (q (q (q (q (q (q (w 0x95c01e40d7805a 0xb6008802d01ae 0x35e0148343155d 0x37e32388b50e41) (w 0x8b435c818500d5 0x1bdc385805b0d12 0x1fc2014c0290002 0x1ae32381851272)) (q (w 0x21404180c1164d 0x1aa060c0f30a4a 0x166c49d80d7045e 0x44014802d022a) (w 0xb60348029806a 0x28cc034c1ef15c5 0xb6014802d0022 0xb412b833100f9))) (q (q (w 0x22f419040298052 0x1c4c3a1825f04b2 0x400880290df6 0x4405980228023) (w 0xd42014c7a70002 0x149c03682d10242 0x18dc42580af045e 0x400880230052)) (q (w 0x6ec1a8402d85de 0x8bc0a581530292 0x1d4431b884b015e 0x13a4068406b8022) (w 0x1adc0e781ad00ae 0x1ac036812d155e 0x40118751005a 0x1492016c0290022)))) (q (q (q (w 0x8c28689cf01b6 0x18dc40780010022 0x1ae177802d0052 0x37c29f85f702a5) (w 0xa4016888900d6 0x1ada016c0110296 0x1a432c406b810a 0x4542cd8aaf00fb)) (q (w 0xb43d3803100d6 0x2be00080110046 0x2b8c0f78aaf137d 0x3cc522803c81a3) (w 0x26fc11780de807b 0x11b407a801d0562 0x222457189cf03de 0x4011802d007a))) (q (q (w 0xcc200ec0af0022 0x7bc3f5402d84ae 0x6c08a81eb0b36 0xb401a88890b82) (w 0x4401182570e46 0x2a1a00ec01d0002 0xd6107802d909a 0xb24584808507c5)) (q (w 0x105a057c031006a 0x83c257850315c6 0x2bc4bc8147010a 0xb2057c0010046) (w 0x166c03e402d8062 0x401187a7022a 0xa40578343155e 0xc41a180350132))))) (q (q (q (q (w 0x7405780010046 0x2145a340298022 0x52c00680aa806b 0x8bc075400d810a) (w 0xd40f788890492 0x212c01480010046 0x166c31b8809101e 0x3203ec011022a)) (q (w 0x44014807d0ea2 0x7405785930c36 0xa400080110046 0x4542cd87ea801b) (w 0x164c05a80c11112 0x2bc014803503de 0x440008023003a 0x3242ea407d801a))) (q (q (w 0x1f6400c40998ea2 0x1f417780991112 0xe0c16e8035001a 0x2d430d8003010a) (w 0x8c00e80af0b26 0x18400880290002 0x7405780290b26 0x3600080110046)) (q (w 0x171424c803f0e75 0x1cfc06d81af093a 0x212c40785f702ca 0x1e9c0bc86370a7e) (w 0x2c3a187130006 0x4011800d000e 0x76006874b0022 0x273c48583210e75)))) (q (q (q (w 0x1c12f814b141e 0x36c2be402984b2 0x83c3d3817903d6 0x1d40398352806b) (w 0x166c3d381790fd6 0x9f43ef81150b8e 0xfe014814b0e76 0x126449784570fd9)) (q (w 0x1f9439f4073835e 0x18dc2fe880f00e6 0xfc1908179022a 0xd4336825904be) (w 0x1c4c3a18029003a 0x3400880010046 0x1b942fa89ec801b 0x4623889e3045e))) (q (q (w 0x8b400ec93912d1 0xd6544871e8053 0x10c201fc4c10811 0xd5c56840738fe6) (w 0x11e4079811707c2 0x19437b4075897e 0x11ac03a800d0002 0x11fc1b94065801a)) (q (w 0xc241dd83db0dfe 0x173c59480c306b6 0x4c32287df05d6 0x438187010e1e) (w 0x14e203ac00d0962 0x278c101817d0aca 0x93413c83d509d6 0x1dec34a8a250c9e)))))) (q (q (q (q (q (w 0x18940ac87190d7a 0x12c408a859b0ba6 0x30c03ecaaf001a 0x26603a80630112) (w 0x2140dd808d0d75 0x1fc06140ab8ea2 0x1d404c80ab00fa 0x2ca203ec7a708fe)) (q (w 0x2663cd865705d6 0xdac36a88f70f29 0x6e403f80c30132 0x176203fc6371012) (w 0x2ac0ac4099811a 0x18c06181150ba6 0x16fc21f40c180ea 0x1b941c582b9061a))) (q (q (w 0x1dd411789e304fa 0x1af43bd87731082 0x18c06180c10e32 0x454312859b00ea) (w 0x30631b85f30bce 0x2ac557807f09f5 0x1e9c03a807d0182 0x18941f6801080eb)) (q (w 0x4608a859b0ba6 0x1aa438187010e1e 0x26203ec0010dee 0x16b203fc0310126) (w 0x13541ba89ed065e 0x13ac238822f0a76 0x48c24682ab032e 0x1dec3b988410eea)))) (q (q (q (w 0x185438c876f0d7a 0x17cc2f381150c4a 0x26631a86070c6e 0x5943e081ff001d) (w 0xbac3f784ad02c6 0x155438d864702ee 0x160408a859b0fbe 0x2c0434e400f8a7e)) (q (w 0x1f2410d40c18cae 0x58c31f822d0d9a 0x4542cd80c10246 0x35e29f854f0b02) (w 0x35a06fc0890629 0x1fc02680df0112 0x149c29f85810132 0x10203fc07500fa))) (q (q (w 0x175c06e82f90062 0x1dd204cc07d0fbe 0x1d7c0228841140a 0x18942cd800d0e32) (w 0x11631b85f3022a 0x56406fc085082d 0x175c03e80dd0186 0x1fc02280990fbe)) (q (w 0xde4037404580ea 0x5f41e889e3079e 0x1f042fd85a50302 0x1914175853f08e2) (w 0x1aa438187010e1e 0x20a037c0010dee 0x1d61f08477148a 0x1e9c03780f30a4e))))) (q (q (q (q (w 0x5340ad406f808a 0xbac56e822f0786 0x1bdc38086450dfe 0xa64142407d8002) (w 0x1244266802111c2 0xd1c237820b0c02 0x148c004843301d2 0x15fc35b816b09fe)) (q (w 0x3cc236800d06ae 0x1e9c03e80f300ea 0x44010c04500de 0x1bdc35487030e02) (w 0x1ada008c0010e1e 0x44236806f8126 0x1a643224075808a 0x1c9c34c865c80fb))) (q (q (w 0x1c6434c864e80ff 0xd6c02b8a5e8133 0x38e130872b06c6 0x15c0f783f900f1) (w 0x244c04b8ae302de 0x1ac010853f001a 0x1d4008804508da 0x1b5c01d876c80af)) (q (w 0x38c02b803b8f16 0x1d4008846d00d6 0x8b427d4057808a 0x1ac02b87190d2a) (w 0x114008846d00ea 0x44236806a80af 0xdf40074045808a 0xbac05e400f8e4e)))) (q (q (q (w 0xd7c069827702ee 0x4542cd836b0186 0xec0dc800f06c6 0x8402281b9001e) (w 0x26402b801100ea 0x1aa007c02100ae 0x219435c40118062 0x24cc1f38aaf059e)) (q (w 0x4c2bc80470022 0x40068303081e 0x6cc3444021801e 0x1bdc02d8335022a) (w 0x3942b2403b8002 0x9e42b7853907aa 0x30c313817d09d6 0x19d433c86610c7a))) (q (q (w 0x81453a855f00c6 0x1ae400e81ff0406 0x18942f38aaf12d2 0x408a86370b36) (w 0xec03680210962 0x116007800d089e 0x25a435c82050369 0x1140448021155e)) (q (w 0x116007800d089e 0x105408082e71451 0x9f42f685270f36 0x18c3ca85470186) (w 0x179c0c0817d03fa 0x11144b4801d1012 0x1b5c3c584b10c6e 0x8b434080210cba))))))) (q (q (q (q (q (q (w 0x113c01d806d0d46 0x114393800f001a 0x2240bb808a8077 0x114393865d0076) (w 0x1894228403b8042 0x1c3c37f81150d12 0x11600086f700b6 0x16542d78a8505a5)) (q (w 0xe3c04287510186 0xec007800d07ca 0xe54089840a808f 0x15e54c83c103ca) (w 0x81402b83d314e9 0x2abc35c896902de 0x14fc2a780210a22 0x18943ef85cf008e))) (q (q (w 0x3c01d8045022a 0x18e01d82f7001a 0x18c00e806d155d 0x76007803b008a) (w 0x18942a785cf0941 0x45429f87df0d46 0x11e00e803b008e 0x11c03680290d45)) (q (w 0xec022801d0e4e 0x29d442a401d801e 0x285c31e40298c8e 0x4542cd8443040a) (w 0x341f280298052 0x3c08a859b0042 0x23c31f4047803a 0x5dc323864d09c2)))) (q (q (q (w 0x30c0238aaf0d72 0x11400e802101ba 0x244a023c03b001e 0x110a031c64702ee) (w 0x14fc023806300d2 0xec022801d0042 0x8403f400f801e 0x198a007c01d001e)) (q (w 0xf7425283e50152 0x763a8800d010a 0x24c2e880a50949 0x7417140218ea2) (w 0x144103807a8077 0x62404b834f004e 0x18454c8057014e 0x74010803b018e))) (q (q (w 0x3c011800d0ea2 0x37c011401d8002 0x12ec35b40218002 0x84000800f0046) (w 0x86007801d010a 0x213c01989c10c65 0x25e4018814b00de 0x3c04f80010046)) (q (w 0x2abc45840278042 0x344e78579077a 0x760138021003a 0xc44af844f00c1) (w 0x113c2504033801a 0x18942e7854f0d02 0x4543ef853f0146 0x9c019801d0d46))))) (q (q (q (q (w 0x3e006800f0042 0x1d4400ec001037d 0xc3c02186e28043 0x32405d80bf0196) (w 0x842678117010a 0x3c006831d015e 0x2bc018807c8043 0x34007831d0dee)) (q (w 0x7600e80210002 0x340158085019d 0x8400e8085001e 0x9c2368416804f) (w 0x76010801d010a 0x7bc28f80b9054d 0x8b435c896902de 0x8c009868900ca))) (q (q (w 0x2a32010c0010dee 0x8410781eb099e 0x14ea013c00f003a 0x2454274884f155e) (w 0x189401381b906c6 0x161c05787a7022a 0x3c00e8021041e 0xae02c86ba804f)) (q (w 0x133c1078587004e 0x9e007801d0042 0x30c1fa87a706d9 0x841fa80af00ee) (w 0x10e013800f003a 0x7401084cf0055 0x172015c043001e 0x69c0e2800903ca)))) (q (q (q (w 0x45c00680830712 0x26007801d0042 0x115c0c985910069 0x7ac03981e701b6) (w 0x1ae44b4816f03de 0x3400e8021155e 0x3c31b85e70186 0x182004c02b0012)) (q (w 0xac0048043818e 0x26013801d001a 0xc0028a450945 0x2403280f308f2) (w 0x3c0068021022e 0x7bc11a4003803a 0x74344822d12d2 0x4011800f0dee))) (q (q (w 0x1c04181840e800b 0x1ae40bb8645000a 0x8c0098689045a 0x7400680010dee) (w 0x71c07c40058006 0x342a8851b03ce 0xd8c42c80d48013 0x30c4b481ef0012)) (q (w 0x149c4278aaf01ba 0x1426d84168043 0x210457340278006 0x9f4112402b8ee6) (w 0x236401540458d36 0xd8c48880db008a 0x2abc4b481ef0012 0x18dc2f380270186)))))) (q (q (q (q (q (w 0x7400180050042 0x35c3234021801e 0x9e55786b902ee 0x1400e83850a4e) (w 0xae001800f0042 0x35a022c4a70991 0x115c25980350062 0x11426c84e90a32)) (q (w 0x36c0f281e70326 0x240f583930466 0x1ae44b4816f03de 0xac06e80c3155e) (w 0x7400686370bce 0x84002800f0006 0x130c01980ce8013 0x3c0028009015e))) (q (q (w 0x2492001c003003a 0x4c344822d14ae 0x1600680010dee 0x149c1f08a8d143d) (w 0x34001800f08da 0x2abc10b814e8013 0x14006846b157a 0x4e007801d0006)) (q (w 0x1b6c35c848f0545 0x4c0068aaf05ee 0x7400180050012 0x29b41a04005801e) (w 0x2bc23082a504e6 0x74001846b000a 0x141a001c00d001e 0x5b437f83c3045e)))) (q (q (q (w 0x1c0400086f70006 0x4c2002c0010e1e 0x1a24116800d089e 0x437b800500b6) (w 0x13c48280c28013 0x7fc0d081110096 0x16442e3813b0206 0x2743ef86b912d2)) (q (w 0x16c344822d0012 0x1c0c3878707000a 0xc00680010dee 0x4e001816c801f) (w 0x2ac03185e91415 0x7600780250a7e 0x86018804101c5 0xc2414b895f0119))) (q (q (w 0x840dc836306b6 0x13c2010c7df0b9e 0x1c6434a8a25045a 0x166c009801d0042) (w 0x140a00ec00f022a 0x4c17c844303de 0xc00781150ba6 0xa4026401d803a)) (q (w 0x166c1f2806d0022 0xbbc29f8581022a 0xc006801d0043 0x3c050801d801e) (w 0x2cc01340258006 0x3c177801d004a 0xc038800f8006 0x191a012c005003b))))) (q (q (q (q (w 0x2b8c0f787ef0886 0x140078011004a 0xa600182ee804b 0x25a40f7844716a9) (w 0x3c0018025155e 0x18ec3444005800a 0x1bfc4ff800f80b6 0x1400180010012)) (q (w 0x3400280210013 0x7400440218006 0x9c0b486b8803b 0xbbc0108aaf003a) (w 0xc00680050012 0x67c0568646800b 0x64c17780370092 0x21435b801b03da))) (q (q (w 0x401180030022 0xda004c0050076 0x27c1778aaf160a 0x14001803b0012) (w 0x8bc58280188013 0xf940368011016a 0x14011800905de 0x4600680030002)) (q (w 0xb44096812f0071 0x52c063803d00c2 0x8c00482ef0026 0x340018001000a) (w 0x34426140198022 0xb3c26486b702de 0x15e4181893307ce 0x401180190066)))) (q (q (q (w 0x2400980050022 0xcc00c89cf001a 0x1600280090022 0x1c0401186f7084e) (w 0x2600080130dfe 0x24009800f0dfd 0x2600080290e12 0x1c6438b82130e41)) (q (w 0x3e001801305de 0xc057809513a5 0x1408a859b0012 0xa2c0704011801e) (w 0xc1778011001e 0x3e0098005015e 0x17c0f7831d0539 0x140018009001e))) (q (q (w 0x3c18e8043001a 0xc006805f041e 0x2142008c0050012 0x6629f80c10a9e) (w 0x7bc0bb802d0c8d 0xbbc06289690d72 0x2abc00180110012 0x14007831d0026)) (q (w 0x7bc0164013801a 0x23d200cc9690032 0xc0c016840f0a2a 0x640198461139e) (w 0x4400482ef0026 0x3c18e8aaf0006 0x1802008c00d000a 0xe5c22684730836)))))))) (q (q (q (q (w 0x2400781a90022 0xe0068003000a 0x1e9c1f58aa7141d 0xc8439d86371012) (w 0x1bec12c800704be 0x1600187310002 0x2c00380cf02d9 0x400186fb000a)) (q (w 0x22420c88d6800b 0x1d2c1b581150ba6 0x20f4061800513ee 0x1bec0058007001a) (w 0x1600187310002 0x1cbc38984e5084d 0x1c046874b000a 0x400186fb0e62))) (q (q (w 0x64c0cf873e8013 0x2406785e105de 0x1bec00580070e26 0xbba004c0010006) (w 0xdac002872f00ce 0x244fb874b0e62 0x1c41e80c3001a 0x400186fb0016)) (q (w 0x36c29f85810bf2 0x97c004832108aa 0x1bec0058259000e 0x132a002c0030002) (w 0x1114404816f16ca 0x1c4c044868f0c6e 0x20f4061873b001a 0xc37d800b000e)))) (q (q (q (w 0x29c431140098002 0x6bc177849905a6 0x20f4061873b000a 0x24397874b0016) (w 0x11ec00387a7141e 0x4d400086fb01d2 0x3e001800d04c6 0x1cbc007851d0e7d)) (q (w 0x1e9c23d8a0f0012 0x4d4131800d01d2 0x1c41e80c304fa 0x1cec00086fb0016) (w 0xee42bc400f8006 0x1c002800d139e 0xbba008c00f0006 0x3c00086fb019e))) (q (q (w 0x3e00180070016 0x3c009c12f0e7d 0x30c39d80110e5e 0x1bec0058007107a) (w 0x1cfa007c0010006 0x149c0b680091106 0x1bec41e80c304fa 0x2c31b85e70002)) (w 0x1c3d38a0f0e76 0x98006 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1523767),(1,1589434),(2,1835194),(4,126458535559214),(6,1966266),(7,16644882618),(9,1053949522101362775),(10,14362787926),(23,106664910012561),(31,8892398124747896619224),(41,116560246309013),(42,1711434386572673083),(45,123707273224246),(48,85772108693537),(77,1085491219684065304),(88,9798991907),(91,203417369329699),(97,14362820694),(102,450413291332960285),(103,69520097640875602649964591),(108,107214464712872),(116,1085468126920122414),(118,1121499123834855559),(132,75264524655623515695136815),(138,413),(148,1532018),(154,1597611),(165,704545),(172,106394622413788640529014816),(213,12550455324),(215,15839617219),(219,113648177331480814831722524),(307,981902929555505267),(325,7181131823),(360,981870490338148385),(361,517970588104065111),(375,1925234),(384,75264487744095128089059443),(400,1040455772025577518),(410,136351656902713),(428,1053965472737525852),(430,104580348519858393358008407),(451,104580717481818090698965079),(466,981870490875019297),(471,1558308699163549783),(484,1441182120482643985),(496,15705333875),(513,1585320401323032608),(558,1531950),(637,74961665939322519102947388),(656,1558304301452582941),(663,1121523862913581171),(671,432),(673,196828017123363),(676,1053928080953532491),(684,544961395582771217),(694,62126433886240),(704,3547439),(716,9798991973),(722,3547457),(728,1666451723256750181),(740,1116992773615460380),(743,3514715),(747,3514721),(750,128652659441770),(754,3449191),(771,3449203),(783,7248511035),(794,420),(797,7181393949),(833,118207298977846),(890,517972787999858726),(1007,428),(1015,30789479956497),(1025,117657543163990),(1026,12550455386),(1034,819738704729284624),(1040,6174761042),(1048,3221487645),(1052,128653330300989),(1054,118209782104198),(1063,123159933321309),(1068,53332488683552),(1075,1360145915297783846),(1086,96723215973965194959642656),(1092,131951059410991),(1111,7785513052),(1138,175925618802717),(1142,85771571142672),(1150,1585329197751697440),(1204,4026990624),(1206,11806997156850347401248),(1207,1441214006319906845),(1212,123155772473377),(1222,14497275987),(1242,321),(1248,63228093358167),(1249,1558308699096408138),(1255,9664774191),(1267,121510330310792),(1275,136905372786883),(1285,14429913271),(1295,1121528813870399654),(1304,123155772080189),(1317,123154295685178),(1328,119857237205085),(1331,1013429777423040668),(1374,136904768413877),(1407,8265123215512351850589),(1416,981868287690743863),(1450,1040438178900009106)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2575367 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0xd8c1de803f1579 0x126416980d90c3e 0x1c4c0d782ef0952 0x14007883d0186) (w 0x3a439d80070016 0x4d400680010df6 0x4c00180090e5e 0x20f406180090e5e)) (q (w 0x1c00580010df6 0x1bea002c0030e76 0x1c0058001019e 0x1cfa004c003000a) (w 0x1400482ef0516 0x152002c0030e26 0x1c4c0d782ef0932 0x27dc3a581150c4a))) (q (q (w 0x26001800d000a 0x160400488670e7d 0xc8422a80db0a7e 0x96437d8713000a) (w 0x6000800304be 0x14ac00040038432 0x262948000800b 0x2005c2230001)) (q (w 0x244000400d810e 0x460948000801f 0x292a009c8050001 0x6ac00040038006) (w 0x7622e80008033 0x1a7a000c0ed0001 0x1b3c3c18777019a 0x8e18081ea8043)))) (q (q (q (w 0x96216842b115d 0x9e00c863b0025 0x1d5c3a685210d21 0x4c57f83ae8053) (w 0x1932009c00f001a 0xae4e082eb0062 0x932016c0131005 0xce02d86890476)) (q (w 0x15244e14035936a 0x2c4447240379382 0x1f7c2e780370d26 0x13ea01cc53f0b4a) (w 0xa0c133403b9462 0x15b447e8a30807b 0x213c3ef80210bae 0x19f44b7865e8043))) (q (q (w 0x4a01fc96d03ea 0x25e43ef80310b9e 0x4e0a58005001a 0x1400680210039) (w 0x42400e40218026 0x166405880cc8083 0xe00780190006 0x6600780050079)) (q (w 0x56201ec0cd0d25 0x6400a803b0062 0x3402087df0bae 0xf840108003000a) (w 0x208401e40038012 0x9431a8607016e 0xd6442c8363131a 0x66002800d109e))))) (q (q (q (q (w 0xe1c2a180370079 0x181c00c80150b62 0x1f7c31a85cf0bca 0x1400680090006) (w 0x7c00581ec8007 0x74c341800504ce 0xb2001c003001e 0xa2005c005001e)) (q (w 0x173c1ac84030056 0x1d3a00cc7df0bae 0x64530877506ba 0xc3ef85cf0016) (w 0x4c002800d0012 0x1fbc47689688007 0x2a009c1ef0017 0xfc0194019866a))) (q (q (w 0x1564337401f9112 0x1972010c75d0c96 0x20c40bb863d040a 0x45430a81b70016) (w 0x8e01181e6804b 0xa60a580370749 0xc4015c0270bb9 0xce004802d801e)) (q (w 0xe41e4809b0029 0x7c40a8177006a 0xc29f85a50016 0x18400e8009000a) (w 0x8a00ac00d0066 0x34009800f16aa 0x3c0154013803a 0x287a011c009003f)))) (q (q (q (w 0x1bd43aa402b81ea 0x1bd43b240358eae 0x115c01a80370ece 0x7ac505852f01b6) (w 0x1f7c00585cf03de 0xac00680050002 0x18400a80130046 0x241f0800d0066)) (q (w 0xc40134001803a 0x173c01489691072 0x1400683350fbe 0x4004800f005e) (w 0x4e0308018801f 0x7bc50580250041 0x3400980610016 0x600e8001001e))) (q (q (w 0x1722007c01713cd 0x4e005887d0476 0x1ec0f1839500a5 0x3c00f40158102) (w 0x341ce840b14ce 0x240018001000a 0x14fc2d28012801f 0x52c01b82d08027)) (q (w 0x7c01880130033 0x1400687df0b9e 0x2c2e780188027 0x6c00a81ef0fbe) (w 0x4c01689cf002e 0x740008009001e 0x44002800d0006 0x23000e)))))) (w 0x0 0x0 0x0 0x0))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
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
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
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
  intro h31 h32 h39 h55 h59 h61 h62 h75 h79 h80 h95 h96 h123 h125 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u126 := (R u62 Z3177 62)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u64 := (R u63 (R u62 (R u32 Z3268 32) 62) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u77 := (R (R (R (R u79 (R Z773 u75 75) 79) u80 80) u95 95) u111 111)
  have u71 := (R (R (R (R u79 (R Z775 u75 75) 79) u80 80) u95 95) u111 111)
  have u69 := (R u77 (R u71 (R u65 Z231 65) 71) 77)
  have u7 := (R u71 Z300 71)
  have u13 := (R u77 Z618 77)
  have good : Claims4 f s2575367 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u32 Z1411 32),(R Z2458 u64 64),Z3830⟩,⟨(R (R Z616 u75 75) u80 80),Z1780,Z2706,Z3938⟩,⟨(R u18 Z974 18),Z2056,Z3071,Z4041⟩,⟨(R u32 Z1199 32),Z2250,Z3543,Z4144⟩⟩,⟨⟨(R Z165 u2 2),(R (R (R Z1473 u13 13) u31 31) u61 61),Z2538,Z3866⟩,⟨(R Z723 u80 80),(R u98 Z1838 98),(R u62 Z2767 62),Z3958⟩,⟨Z1037,Z2102,(R u127 (R u125 Z3161 125) 127),Z4060⟩,⟨Z1259,Z2270,Z3617,Z4165⟩⟩,⟨⟨(R u71 Z386 71),(R u32 Z1617 32),(R (R Z2616 u55 55) u59 59),Z3899⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1918 34),Z2897,Z4002⟩,⟨(R u18 Z1083 18),(R u98 Z2154 98),Z3317,Z4095⟩,⟨(R u18 Z1303 18),Z2331,Z3704,(R u18 Z1303 18)⟩⟩,⟨⟨(R Z510 u66 66),(R u34 (R Z1729 u2 2) 34),Z2664,Z3920⟩,⟨Z934,(R u39 Z2014 39),(R u125 Z2956 125),Z4021⟩,⟨(R (R Z1151 u31 31) u55 55),(R (R (R Z2222 u75 75) u111 111) u123 123),Z3473,Z4125⟩,⟨(R (R Z1367 u31 31) u59 59),(R Z2376 u126 126),Z3774,(R (R Z1367 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1424,(R (R Z2482 u111 111) u128 128),Z3840⟩,⟨(R u79 (R u77 Z648 77) 79),Z1799,(R (R Z2722 u55 55) u61 61),Z3944⟩,⟨(R u82 Z997 82),Z2064,Z3091,Z4045⟩,⟨Z1215,Z2255,Z3572,Z4148⟩⟩,⟨⟨(R Z191 u66 66),(R u32 Z1501 32),(R u34 (R u18 Z2557 18) 34),Z3875⟩,⟨(R u32 Z794 32),(R u39 Z1854 39),Z2783,Z3983⟩,⟨Z1046,Z2115,(R u127 (R u125 Z3165 125) 127),Z4081⟩,⟨Z1265,Z2277,Z3632,Z1265⟩⟩,⟨⟨(R u1 Z414 1),(R (R u32 (R Z1628 u31 31) 32) u64 64),Z2630,Z3905⟩,⟨(R u82 Z902 82),(R u98 Z1942 98),(R (R Z2909 u119 119) u128 128),Z4006⟩,⟨(R u18 Z1094 18),(R u98 Z2161 98),Z3333,Z4099⟩,⟨(R u82 Z1325 82),Z2336,Z3726,(R u82 Z1325 82)⟩⟩,⟨⟨Z528,(R u98 Z1735 98),Z2673,Z3924⟩,⟨Z948,(R u39 Z2019 39),Z2965,Z4026⟩,⟨(R u71 Z1161 71),Z2228,Z3493,Z4129⟩,⟨(R (R Z1391 u75 75) u123 123),(R u63 Z2385 63),Z3794,(R (R Z1391 u75 75) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1436,(R (R Z2487 u80 80) u128 128),Z3849⟩,⟨(R u79 (R u77 Z656 77) 79),(R u34 Z1811 34),Z2733,Z3950⟩,⟨(R u82 Z1009 82),Z2076,(R (R Z3096 u59 59) u64 64),Z4051⟩,⟨(R Z1229 u96 96),Z2259,Z3591,Z4154⟩⟩,⟨⟨(R u79 (R u71 Z331 71) 79),(R u62 Z1507 62),(R u98 (R u82 Z2583 82) 98),Z3881⟩,⟨Z830,(R u39 Z1868 39),Z2859,Z3990⟩,⟨Z1064,(R u34 Z2128 34),(R u62 Z3195 62),Z4086⟩,⟨Z1286,(R (R Z2300 u13 13) u61 61),Z3639,Z1286⟩⟩,⟨⟨(R u77 (R u65 Z437 65) 77),(R u34 (R u1 Z1663 1) 34),(R Z2644 u123 123),Z3910⟩,⟨(R u82 Z909 82),(R u98 Z1949 98),Z2921,Z4010⟩,⟨(R u82 Z1109 82),(R Z2193 u59 59),Z3341,Z4116⟩,⟨(R u82 Z1334 82),(R u62 Z2343 62),Z3756,(R u82 Z1334 82)⟩⟩,⟨⟨Z565,(R u98 Z1740 98),Z2681,Z3930⟩,⟨Z960,Z2028,(R u62 Z2972 62),Z4030⟩,⟨(R u32 Z1184 32),Z2233,Z3505,Z4134⟩,⟨(R u32 Z1395 32),(R u63 (R u39 Z2396 39) 63),Z3803,(R u32 Z1395 32)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1447,Z2512,Z3860⟩,⟨Z671,(R u98 Z1827 98),Z2753,Z3954⟩,⟨Z1023,Z2089,(R (R Z3119 u123 123) u128 128),Z4056⟩,⟨Z1247,Z2266,Z3613,Z4159⟩⟩,⟨⟨Z353,(R u62 (R u32 Z1515 32) 62),Z2597,Z3885⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1910 34),(R (R Z2880 u55 55) u64 64),Z3997⟩,⟨(R Z1075 u69 69),(R u98 Z2145 98),(R (R u62 (R Z3199 u61 61) 62) u64 64),Z4091⟩,⟨(R u18 Z1296 18),(R u125 (R u77 Z2312 77) 125),Z3686,(R u18 Z1296 18)⟩⟩,⟨⟨(R u65 Z452 65),(R u98 (R u65 Z1689 65) 98),Z2652,Z3914⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R u39 (R Z1983 u7 7) 39) u55 55),(R (R Z2935 u59 59) u61 61),Z4014⟩,⟨(R u82 Z1120 82),(R (R Z2218 u75 75) u111 111),Z3427,Z4120⟩,⟨Z1355,Z2357,Z3763,Z1355⟩⟩,⟨⟨Z611,(R u39 Z1751 39),Z2696,Z3934⟩,⟨Z966,Z2052,Z2994,Z4036⟩,⟨(R u32 Z1191 32),Z2240,Z3536,Z4138⟩,⟨Z1403,Z2448,Z3817,Z1403⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u32 Z1412 32),(R Z2459 u64 64),Z3833⟩,⟨(R Z617 u80 80),Z1792,Z2710,Z3941⟩,⟨(R u18 Z981 18),Z2057,Z3085,Z4042⟩,⟨(R u32 Z1200 32),Z2252,Z3553,Z4145⟩⟩,⟨⟨Z172,(R u125 (R u77 Z1492 77) 125),Z2539,Z3868⟩,⟨(R u32 Z789 32),(R u98 Z1839 98),(R u62 Z2768 62),Z3959⟩,⟨Z1038,Z2103,(R u127 (R u125 Z3162 125) 127),Z4061⟩,⟨Z1260,Z2273,Z3618,Z1260⟩⟩,⟨⟨(R u71 Z389 71),(R u32 Z1618 32),(R (R Z2619 u55 55) u59 59),Z3900⟩,⟨(R u18 Z894 18),(R u34 Z1922 34),Z2898,Z4003⟩,⟨(R u18 Z1087 18),(R u98 Z2157 98),Z3324,Z4096⟩,⟨(R u82 Z1316 82),(R u62 Z2332 62),Z3716,(R u82 Z1316 82)⟩⟩,⟨⟨Z516,(R u98 Z1730 98),Z2665,Z3921⟩,⟨Z935,(R u39 Z2016 39),(R u125 Z2957 125),Z4023⟩,⟨(R (R (R Z1153 u7 7) u31 31) u55 55),Z2223,Z3488,Z4126⟩,⟨(R (R Z1388 u75 75) u95 95),(R Z2378 u126 126),Z3784,(R (R Z1388 u75 75) u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1428,(R (R (R Z2484 u80 80) u111 111) u128 128),Z3841⟩,⟨(R u77 Z650 77),(R u34 Z1801 34),(R (R Z2724 u55 55) u61 61),Z3945⟩,⟨(R u82 Z998 82),Z2065,(R (R Z3092 u59 59) u64 64),Z4046⟩,⟨Z1218,Z2256,Z3575,Z4149⟩⟩,⟨⟨(R u1 Z213 1),(R u32 Z1502 32),(R u34 (R u18 Z2560 18) 34),Z3877⟩,⟨(R u32 Z796 32),(R u39 Z1855 39),Z2795,Z3984⟩,⟨Z1051,Z2117,(R u127 (R u125 Z3166 125) 127),Z4082⟩,⟨Z1273,Z2281,Z3633,Z1273⟩⟩,⟨⟨(R u1 Z420 1),(R (R u32 (R Z1629 u31 31) 32) u64 64),Z2636,Z3907⟩,⟨(R u82 Z903 82),(R u98 Z1943 98),(R (R Z2910 u119 119) u128 128),Z4007⟩,⟨(R u82 Z1103 82),Z2170,Z3335,Z4100⟩,⟨(R u82 Z1328 82),(R u62 Z2337 62),Z3733,(R u82 Z1328 82)⟩⟩,⟨⟨Z532,(R u98 Z1736 98),Z2678,Z3926⟩,⟨Z950,(R u39 Z2020 39),(R u62 Z2966 62),Z4027⟩,⟨(R u71 Z1167 71),Z2229,Z3495,Z4130⟩,⟨(R (R (R Z1392 u75 75) u95 95) u123 123),(R u63 Z2388 63),Z3799,(R (R (R Z1392 u75 75) u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1440,Z2488,Z3854⟩,⟨(R u79 (R u77 Z657 77) 79),(R u34 Z1813 34),(R u125 Z2735 125),Z3951⟩,⟨(R u82 Z1010 82),Z2077,Z3113,Z4052⟩,⟨Z1235,Z2261,Z3594,Z4155⟩⟩,⟨⟨(R u79 (R u71 Z334 71) 79),(R u62 Z1509 62),(R u98 (R u82 Z2586 82) 98),Z3882⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z1900 u69 69) u103 103),Z2871,Z3992⟩,⟨(R Z1070 u69 69),(R u34 Z2131 34),(R u62 Z3196 62),Z4088⟩,⟨Z1288,(R (R Z2302 u13 13) u61 61),Z3641,Z1288⟩⟩,⟨⟨(R u65 Z440 65),(R u34 (R u1 Z1666 1) 34),(R (R Z2645 u119 119) u123 123),Z3911⟩,⟨(R u82 Z910 82),(R u39 Z1959 39),Z2922,Z4011⟩,⟨(R u82 Z1113 82),(R Z2195 u59 59),Z3357,Z4117⟩,⟨Z1341,(R u62 Z2345 62),Z3758,Z1341⟩⟩,⟨⟨Z571,(R u98 Z1742 98),Z2682,Z3931⟩,⟨Z961,Z2029,(R u62 Z2977 62),Z4031⟩,⟨(R u32 Z1187 32),Z2235,Z3517,Z4135⟩,⟨(R u32 Z1399 32),(R u63 (R u39 Z2399 39) 63),Z3806,(R u32 Z1399 32)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z1469 u31 31) u61 61),Z2513,Z3861⟩,⟨(R Z694 u13 13),(R u98 Z1828 98),(R u62 Z2755 62),Z3955⟩,⟨Z1025,Z2091,(R (R Z3120 u123 123) u128 128),Z4057⟩,⟨Z1248,Z2267,Z3614,Z4160⟩⟩,⟨⟨Z373,(R u62 (R u32 Z1516 32) 62),Z2598,Z3886⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1911 34),(R (R Z2881 u55 55) u64 64),Z3998⟩,⟨(R u18 Z1077 18),(R u98 Z2148 98),(R (R u62 (R Z3200 u61 61) 62) u64 64),Z4092⟩,⟨(R u18 Z1297 18),(R u125 (R u77 Z2321 77) 125),Z3688,(R u18 Z1297 18)⟩⟩,⟨⟨Z486,(R u98 (R u65 Z1692 65) 98),Z2653,Z3915⟩,⟨Z917,(R (R u39 (R Z1984 u7 7) 39) u55 55),(R (R Z2938 u59 59) u61 61),Z4017⟩,⟨(R u82 Z1121 82),(R (R (R Z2219 u75 75) u111 111) u123 123),Z3451,Z4121⟩,⟨(R (R Z1363 u31 31) u59 59),Z2359,Z3764,(R (R Z1363 u31 31) u59 59)⟩⟩,⟨⟨(R (R Z612 u75 75) u80 80),(R u39 Z1752 39),Z2697,Z3935⟩,⟨Z967,Z2053,Z2995,Z4037⟩,⟨Z1192,Z2241,Z3538,Z4139⟩,⟨Z1404,Z2450,Z3823,Z1404⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u32 Z1413 32),(R Z2460 u64 64),Z3835⟩,⟨(R u79 (R u77 Z645 77) 79),(R Z1794 u103 103),Z2719,Z3942⟩,⟨(R u18 Z983 18),(R Z2059 u103 103),Z3086,Z4043⟩,⟨(R u32 Z1202 32),Z2253,Z3559,Z4146⟩⟩,⟨⟨Z184,(R u125 (R u77 Z1493 77) 125),Z2541,Z3873⟩,⟨(R u32 Z791 32),(R u98 Z1840 98),Z2776,Z3981⟩,⟨Z1039,Z2106,(R u127 (R u125 Z3163 125) 127),Z4062⟩,⟨Z1262,Z2275,Z3619,Z1262⟩⟩,⟨⟨(R Z405 u80 80),(R u32 Z1620 32),(R (R Z2620 u55 55) u59 59),Z3901⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1932 98),(R (R Z2906 u119 119) u128 128),Z4004⟩,⟨(R u18 Z1088 18),(R u98 Z2158 98),Z3325,Z4097⟩,⟨(R u82 Z1322 82),Z2333,Z3719,(R u82 Z1322 82)⟩⟩,⟨⟨Z521,(R u98 Z1731 98),Z2670,Z3922⟩,⟨Z938,(R u39 Z2017 39),Z2958,Z4024⟩,⟨(R (R (R Z1154 u7 7) u31 31) u55 55),Z2224,Z3489,Z4127⟩,⟨(R (R Z1389 u95 95) u123 123),(R Z2379 u126 126),Z3787,(R (R Z1389 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z1429,(R (R (R Z2485 u80 80) u111 111) u128 128),Z3847⟩,⟨(R u77 Z651 77),(R u34 Z1802 34),(R (R Z2726 u55 55) u61 61),Z3947⟩,⟨(R u82 Z1000 82),Z2067,(R (R Z3093 u59 59) u64 64),Z4047⟩,⟨Z1224,Z2257,Z3579,Z4150⟩⟩,⟨⟨Z289,(R u32 Z1503 32),(R u34 (R u18 Z2561 18) 34),Z3879⟩,⟨(R u32 Z797 32),(R u39 Z1866 39),(R Z2804 u126 126),Z3985⟩,⟨Z1053,(R u34 Z2119 34),(R (R u125 Z3175 125) u126 126),Z4083⟩,⟨Z1277,(R Z2297 u61 61),Z3635,Z1277⟩⟩,⟨⟨(R u1 Z421 1),(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R Z2641 u119 119) u123 123),Z3908⟩,⟨(R u82 Z906 82),(R u98 Z1944 98),(R Z2911 u128 128),Z4008⟩,⟨(R u82 Z1107 82),Z2174,Z3337,Z4114⟩,⟨(R u82 Z1329 82),(R u62 Z2339 62),Z3735,(R u82 Z1329 82)⟩⟩,⟨⟨(R Z533 u15 15),(R u98 Z1737 98),Z2679,Z3927⟩,⟨Z951,(R u39 Z2021 39),Z2969,Z4028⟩,⟨(R (R Z1177 u95 95) u119 119),Z2230,Z3496,Z4131⟩,⟨(R (R (R Z1393 u75 75) u95 95) u123 123),(R u63 (R u39 Z2390 39) 63),Z3800,(R (R (R Z1393 u75 75) u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z1441 u96 96),Z2499,Z3858⟩,⟨(R u79 (R u77 Z660 77) 79),(R u34 Z1814 34),(R u125 Z2744 125),Z3952⟩,⟨(R u82 Z1011 82),Z2083,Z3117,Z4054⟩,⟨Z1236,Z2262,Z3595,Z4156⟩⟩,⟨⟨(R u79 (R u71 Z343 71) 79),(R u62 Z1510 62),(R u98 (R u82 Z2587 82) 98),Z3883⟩,⟨(R u18 (R u1 Z836 1) 18),Z1905,Z2872,Z3995⟩,⟨(R Z1072 u69 69),(R u34 Z2132 34),(R u62 Z3197 62),Z4089⟩,⟨(R u18 Z1290 18),(R u125 Z2308 125),Z3680,(R u18 Z1290 18)⟩⟩,⟨⟨(R u77 (R u65 Z449 65) 77),(R u34 (R u1 Z1668 1) 34),(R (R Z2646 u119 119) u123 123),Z3912⟩,⟨(R u82 Z912 82),(R (R u39 Z1979 39) u55 55),(R (R Z2933 u59 59) u61 61),Z4012⟩,⟨(R u82 Z1114 82),(R Z2196 u59 59),Z3397,Z4118⟩,⟨Z1343,(R u62 Z2349 62),Z3759,Z1343⟩⟩,⟨⟨Z584,(R u98 (R Z1745 u66 66) 98),Z2690,Z3932⟩,⟨Z963,Z2031,(R u62 Z2978 62),Z4032⟩,⟨Z1189,Z2236,Z3521,Z4136⟩,⟨(R u32 Z1400 32),Z2435,Z3813,(R u32 Z1400 32)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z1470 u13 13) u31 31) u61 61),Z2525,Z3862⟩,⟨(R Z695 u13 13),(R u98 Z1836 98),(R u62 Z2761 62),Z3956⟩,⟨Z1027,Z2093,(R Z3121 u123 123),Z4058⟩,⟨Z1251,Z2268,Z3615,Z4162⟩⟩,⟨⟨(R Z377 u7 7),(R (R Z1549 u96 96) u126 126),Z2604,Z3895⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1916 34),(R (R Z2883 u55 55) u64 64),Z3999⟩,⟨(R u18 Z1081 18),(R u98 Z2151 98),(R (R u62 (R Z3201 u61 61) 62) u64 64),Z4093⟩,⟨(R u18 Z1299 18),Z2329,Z3697,(R u18 Z1299 18)⟩⟩,⟨⟨Z497,(R u98 (R u65 Z1694 65) 98),Z2655,Z3916⟩,⟨Z922,Z2011,(R u125 Z2943 125),Z4018⟩,⟨Z1129,(R (R Z2220 u75 75) u123 123),Z3456,Z4122⟩,⟨(R (R Z1364 u31 31) u59 59),Z2368,Z3765,(R (R Z1364 u31 31) u59 59)⟩⟩,⟨⟨(R (R Z613 u75 75) u80 80),(R u39 Z1763 39),Z2699,Z3936⟩,⟨Z970,Z2054,(R Z3016 u126 126),Z4039⟩,⟨(R u32 Z1196 32),Z2242,Z3540,Z4142⟩,⟨(R u32 Z1406 32),Z2453,Z3826,(R u32 Z1406 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z1423,Z2472,Z3837⟩,⟨(R u79 (R u77 Z647 77) 79),(R Z1795 u103 103),(R (R Z2721 u55 55) u61 61),Z3943⟩,⟨(R u18 Z985 18),(R Z2060 u103 103),Z3087,Z4044⟩,⟨Z1212,Z2254,Z3561,Z4147⟩⟩,⟨⟨(R Z190 u66 66),Z1500,(R u34 (R u18 Z2551 18) 34),Z3874⟩,⟨(R u32 Z793 32),(R u98 Z1841 98),Z2782,Z3982⟩,⟨Z1044,Z2111,(R u127 (R u125 Z3164 125) 127),Z4063⟩,⟨Z1264,Z2276,Z3620,Z1264⟩⟩,⟨⟨Z406,(R u32 Z1623 32),Z2624,Z3902⟩,⟨(R u82 Z901 82),(R u98 Z1936 98),(R (R Z2907 u119 119) u128 128),Z4005⟩,⟨(R u18 Z1089 18),(R u98 Z2160 98),Z3328,Z4098⟩,⟨(R u82 Z1323 82),(R u62 Z2335 62),Z3722,(R u82 Z1323 82)⟩⟩,⟨⟨Z522,(R u98 Z1732 98),Z2671,Z3923⟩,⟨Z940,(R u39 Z2018 39),(R Z2962 u123 123),Z4025⟩,⟨(R (R (R Z1155 u7 7) u31 31) u55 55),Z2226,Z3491,Z4128⟩,⟨(R (R (R Z1390 u75 75) u95 95) u123 123),(R Z2380 u126 126),Z3789,(R (R (R Z1390 u75 75) u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1430,(R (R (R Z2486 u80 80) u111 111) u128 128),Z3848⟩,⟨(R u77 Z654 77),(R u34 Z1810 34),(R u125 Z2731 125),Z3948⟩,⟨(R u82 Z1007 82),Z2070,(R (R Z3094 u59 59) u64 64),Z4048⟩,⟨Z1227,Z2258,Z3589,Z4153⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R u62 (R u32 Z1504 32) 62),(R u98 (R u82 Z2577 82) 98),Z3880⟩,⟨(R Z799 u15 15),(R u39 Z1867 39),(R Z2805 u126 126),Z3986⟩,⟨Z1058,(R u34 Z2122 34),(R u62 Z3194 62),Z4084⟩,⟨Z1282,(R (R Z2299 u13 13) u61 61),Z3637,Z1282⟩⟩,⟨⟨(R u1 Z426 1),(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R Z2642 u119 119) u123 123),Z3909⟩,⟨(R u82 Z907 82),(R u98 Z1948 98),Z2912,Z4009⟩,⟨(R u82 Z1108 82),(R Z2191 u59 59),Z3339,Z4115⟩,⟨(R u82 Z1332 82),(R u62 Z2341 62),Z3739,(R u82 Z1332 82)⟩⟩,⟨⟨(R Z534 u15 15),(R u98 Z1739 98),Z2680,Z3929⟩,⟨Z952,Z2025,(R u62 Z2971 62),Z4029⟩,⟨Z1182,Z2231,Z3498,Z4133⟩,⟨Z1394,(R u63 Z2394 63),Z3801,Z1394⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z1442 u96 96),Z2511,Z3859⟩,⟨(R u77 (R Z669 u69 69) 77),(R u98 Z1826 98),(R Z2749 u119 119),Z3953⟩,⟨(R u82 Z1012 82),Z2086,(R (R Z3118 u123 123) u128 128),Z4055⟩,⟨Z1242,Z2265,Z3596,Z4158⟩⟩,⟨⟨(R (R u71 (R Z349 u69 69) 71) u103 103),(R u62 (R u32 Z1513 32) 62),Z2594,Z3884⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1906 34),Z2875,Z3996⟩,⟨(R Z1074 u69 69),(R u34 Z2134 34),(R (R u62 (R Z3198 u61 61) 62) u64 64),Z4090⟩,⟨(R u18 Z1293 18),(R u77 Z2309 77),Z3684,(R u18 Z1293 18)⟩⟩,⟨⟨(R u77 (R u65 Z450 65) 77),(R u34 (R u1 Z1669 1) 34),Z2647,Z3913⟩,⟨(R u82 Z914 82),(R (R u39 (R Z1982 u7 7) 39) u55 55),(R (R Z2934 u59 59) u61 61),Z4013⟩,⟨(R u82 Z1115 82),(R (R Z2217 u111 111) u123 123),Z3422,Z4119⟩,⟨Z1344,Z2356,Z3762,Z1344⟩⟩,⟨⟨Z607,Z1746,Z2691,Z3933⟩,⟨Z964,Z2051,Z2989,Z4034⟩,⟨(R u32 Z1190 32),Z2239,Z3525,Z4137⟩,⟨(R u32 Z1401 32),Z2446,Z3816,(R u32 Z1401 32)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z1471 u13 13) u31 31) u61 61),Z2537,Z3864⟩,⟨(R u77 Z704 77),(R u98 Z1837 98),(R u62 Z2762 62),Z3957⟩,⟨Z1032,Z2094,(R (R Z3122 u123 123) u128 128),Z4059⟩,⟨Z1256,Z2269,Z3616,Z4163⟩⟩,⟨⟨(R Z378 u7 7),(R (R Z1550 u96 96) u126 126),(R (R Z2615 u55 55) u59 59),Z3896⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1917 34),(R (R Z2884 u55 55) u64 64),Z4000⟩,⟨(R u18 Z1082 18),(R u98 Z2152 98),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z4094⟩,⟨(R u18 Z1302 18),Z2330,Z3703,(R u18 Z1302 18)⟩⟩,⟨⟨(R Z509 u66 66),(R u98 (R u65 Z1695 65) 98),Z2656,Z3918⟩,⟨Z926,(R u39 Z2013 39),Z2946,Z4020⟩,⟨Z1130,(R (R (R Z2221 u75 75) u111 111) u123 123),Z3458,Z4124⟩,⟨(R (R Z1366 u31 31) u59 59),Z2370,Z3773,(R (R Z1366 u31 31) u59 59)⟩⟩,⟨⟨(R (R Z614 u75 75) u80 80),(R u39 Z1764 39),Z2700,Z3937⟩,⟨(R u18 Z971 18),Z2055,(R Z3017 u126 126),Z4040⟩,⟨(R u32 Z1197 32),Z2247,Z3542,Z4143⟩,⟨(R u32 Z1407 32),(R Z2456 u64 64),Z3829,(R u32 Z1407 32)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
