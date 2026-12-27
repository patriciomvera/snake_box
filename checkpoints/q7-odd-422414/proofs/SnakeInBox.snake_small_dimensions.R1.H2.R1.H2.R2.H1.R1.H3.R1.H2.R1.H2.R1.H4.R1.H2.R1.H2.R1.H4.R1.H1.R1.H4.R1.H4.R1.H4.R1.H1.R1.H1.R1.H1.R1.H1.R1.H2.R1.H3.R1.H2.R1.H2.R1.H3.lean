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
private def s2577050 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 16107044931) (lf 90119) (lf 90119)) (lf 1360112928808026126) (lf 12617996333166656897094) (lf 3547567)) (node (lf 82209907429036952849072136) (lf 3691405351) (lf 6510321741) (lf 3490135)) (node (lf 12550627467) (lf 1745097) (lf 127008761233574) (lf 10939924496)) (node (lf 8486285992611741450374) (lf 1504253957957566534) (lf 1990771) (lf 1876003))) (node (node (node (lf 9597689991) (lf 14630559834) (lf 9597689991) (lf 9597689991)) (lf 3288702993) (lf 48934106505241) (lf 3244331)) (node (lf 10403094675) (lf 33539064487963) (lf 6376087639) (lf 3457383)) (node (lf 1261710) (lf 127008023060679) (lf 136904835915945) (lf 10200834072)) (node (lf 58827026571307) (lf 53331750363153) (lf 7852679221) (lf 13087653934))) (node (node (node (lf 5033287691) (lf 15704342629) (lf 5033287691) (lf 5033287691)) (lf 63225610018867) (lf 136904298930389) (lf 3391803)) (node (lf 14429905043) (lf 4094124085) (lf 15101296848) (lf 3506545)) (node (lf 1400995) (lf 14027399305) (lf 15906726059) (lf 136349643374616)) (node (lf 129204361715851) (lf 50033618214931) (lf 136905641238745) (lf 123157516910646))) (node (node (node (lf 1171471) (lf 136355548954736) (lf 1171471) (lf 1171471)) (lf 1482805) (lf 50033349713947) (lf 3293509)) (node (lf 50031738724379) (lf 175925887369248) (lf 1876195) (lf 3219847)) (node (lf 30239724216359) (lf 6241755211) (lf 1080994217999302828) (lf 133051376877596)) (node (lf 12684992683) (lf 6241853525) (lf 7852499005) (lf 128655343566906)))) (node (node (node (node (lf 1335431) (lf 16643981379) (lf 1335431) (lf 1335431)) (lf 96218744414351) (lf 119311441748167) (lf 3162395)) (node (lf 114910844559501) (lf 450613) (lf 123709890978005) (lf 3490139)) (node (lf 1286173) (lf 1876181) (lf 62129454243881) (lf 13087408144)) (node (lf 7046766631) (lf 1712209) (lf 1666395641519816786) (lf 15436374118))) (node (node (node (lf 13355835527) (lf 131956025983066) (lf 13355835527) (lf 13355835527)) (lf 7583703057) (lf 66526426865689) (lf 3408175)) (node (lf 1728659) (lf 1414163272303001626) (lf 53332555800657) (lf 3342697)) (node (lf 53328528777233) (lf 1646665) (lf 9150634525732254580904) (lf 102264782405656)) (node (lf 58827026554891) (lf 132505178579089) (lf 136905641320661) (lf 11677769774))) (node (node (node (lf 10403029131) (lf 16241279077) (lf 10403029131) (lf 10403029131)) (lf 63225610002451) (lf 123709622395033) (lf 3350935)) (node (lf 963870386017157254) (lf 499757) (lf 106993846205060452603936802) (lf 3424627)) (node (lf 10773348927599370633250) (lf 6107537483) (lf 1941613) (lf 100066027552796)) (node (lf 8633913990596238000266) (lf 102158438002440724053245970) (lf 136905574121688) (lf 128655075131446))) (node (node (lf 3154239499) (lf 7852171315) (lf 12765570287405265141786) (lf 3244363)) (node (lf 10404368996933625331722) (lf 811075) (lf 1892455) (lf 3441021)) (node (lf 56628540203047) (lf 7315628109) (lf 62129722499121) (lf 12214255651)) (node (lf 11879686285) (lf 14564368595) (lf 208914994659388) (lf 14362001475)))) (node (node (node (node (lf 1597579) (lf 14362124374) (lf 1597579) (lf 1597579)) (lf 96768768655502) (lf 1777753) (lf 3178789)) (node (lf 936845489248256136) (lf 8120623129) (lf 123709890863261) (lf 3490145)) (node (lf 85837127663781805736280076) (lf 6912811079) (lf 66528037642281) (lf 9664503824)) (node (lf 11879653543) (lf 7583965257) (lf 16443662563) (lf 16107462768))) (node (node (node (lf 1122313) (lf 15369764960) (lf 1122313) (lf 1122313)) (lf 97318524493969) (lf 103972048106303450790821912) (lf 3162419)) (node (lf 1253523) (lf 12550824107) (lf 12986944728738600517712) (lf 3539307)) (node (lf 6509830169) (lf 5973352521) (lf 59930565173291) (lf 119856968712216)) (node (lf 90068884532266470469812234) (lf 132506252353681) (lf 1103514964915290292) (lf 131953073193006))) (node (node (node (lf 11476885643) (lf 128658296356966) (lf 11476885643) (lf 11476885643)) (lf 102816619602099) (lf 8265118743802991411352) (lf 3473729)) (node (lf 14563877013) (lf 103916332548268) (lf 8634112179769926238370) (lf 3309941)) (node (lf 1417385) (lf 7181262859) (lf 7584194637) (lf 117658213859356)) (node (lf 4094009387) (lf 8929206034056162730178) (lf 1990875) (lf 12482797626))) (node (node (lf 9731956871) (lf 7852236853) (lf 53332555817045) (lf 3457359)) (node (lf 14698127515) (lf 1859779) (lf 1612345848116297766) (lf 3383707)) (node (lf 100617059377319) (lf 15906513101) (lf 1657386792527724592) (lf 1597475)) (node (lf 15906218125) (lf 14832836821) (lf 3187075) (lf 15033983072)))) (node (node (node (node (lf 1105927) (lf 131955757547606) (lf 1105927) (lf 1105927)) (lf 3288719401) (lf 53332287348809) (lf 3309861)) (node (lf 3422773267) (lf 991273) (lf 995415378645057692) (lf 3309923)) (node (lf 990895282651873428) (lf 5839052807) (lf 136905372803303) (lf 131951059927056)) (node (lf 15637815465) (lf 7583965201) (lf 2007157) (lf 16644333688))) (node (node (node (lf 900812294652502150) (lf 133055940280416) (lf 900812294652502150) (lf 900812294652502150)) (lf 797232803100295312) (lf 136904298930391) (lf 3522871)) (node (lf 1761433) (lf 4094124085) (lf 123709890961617) (lf 3375473)) (node (lf 352291) (lf 14564270279) (lf 1630362445917470762) (lf 126454038577176)) (node (lf 102815948431499) (lf 50033618231379) (lf 8121131113) (lf 12214362166))) (node (node (node (lf 95117487743115) (lf 131957099724906) (lf 95117487743115) (lf 95117487743115)) (lf 133603213631667) (lf 9150593986187708924056) (lf 3178821)) (node (lf 32437539397651) (lf 499761) (lf 827491) (lf 3408249)) (node (lf 1876141) (lf 1053962173263995074) (lf 132507057873069) (lf 15369207836)) (node (lf 3288702989) (lf 1744981) (lf 1794235) (lf 123157785346106))) (node (node (lf 11745222791) (lf 16443220149) (lf 6241869909) (lf 3342675)) (node (lf 120407060603019) (lf 1646787) (lf 127558852821190) (lf 3506559)) (node (lf 127005875364007) (lf 8707854109071898132620) (lf 132506990739632) (lf 14630469667)) (node (lf 26941189316623) (lf 14832803989) (lf 3350935) (lf 15435874371))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 16107724912) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 97318524510375) (lf 1540282755513507922) (lf 3383707)) (node (lf 114908697059469) (lf 170427993702438) (lf 6510321693) (lf 3211609)) (node (lf 14698111115) (lf 1876169) (lf 1908841) (lf 95667175669776)) (node (lf 8486322021408760414342) (lf 1504253957957566478) (lf 64329148555347) (lf 1335397))) (node (node (node (lf 11208302727) (lf 15369715802) (lf 11208302727) (lf 11208302727)) (lf 7583703085) (lf 66526426882073) (lf 3309867)) (node (lf 14161191059) (lf 33539064422427) (lf 778331) (lf 3506535)) (node (lf 2214830105) (lf 127008023044231) (lf 136905372803273) (lf 10939990040)) (node (lf 58827831877675) (lf 62128917192721) (lf 8121131093) (lf 117659421818926))) (node (node (node (lf 2885902347) (lf 15705350250) (lf 2885902347) (lf 2885902347)) (lf 63225878454323) (lf 123709622493337) (lf 3473723)) (node (lf 1499271) (lf 4094124077) (lf 15101264080) (lf 3539313)) (node (lf 1466531) (lf 15638143177) (lf 130307900137643) (lf 10469269532)) (node (lf 6862972516324592599178) (lf 63227757748243) (lf 136905574121688) (lf 12214640694))) (node (node (node (lf 1140973579) (lf 136355683172466) (lf 1140973579) (lf 1140973579)) (lf 434227) (lf 12765570287955625001034) (lf 3342661)) (node (lf 50031738707987) (lf 581699) (lf 1908965) (lf 3375485)) (node (lf 56628003282983) (lf 6241787981) (lf 1974385) (lf 136349911810076)) (node (lf 11611234445) (lf 7852466261) (lf 7315628093) (lf 131953878499386)))) (node (node (node (node (lf 1597575) (lf 16644595832) (lf 1597575) (lf 1597575)) (lf 792729753094504590) (lf 14564384979) (lf 3244315)) (node (lf 792713258540826760) (lf 450601) (lf 123709890977997) (lf 3318163)) (node (lf 33537319477275) (lf 1026937276964864194) (lf 66527500755017) (lf 117657408552976)) (node (lf 401449) (lf 6510223437) (lf 1666395641519816754) (lf 15704342563))) (node (node (node (lf 1368199) (lf 133055537627226) (lf 1368199) (lf 1368199)) (lf 91882494582086001678942224) (lf 66526963769417) (lf 3457327)) (node (lf 86321931657363) (lf 1414163272302936090) (lf 53332555800609) (lf 3359083)) (node (lf 6509830173) (lf 5436416071) (lf 9150666052578913616040) (lf 10201096216)) (node (lf 58827831861259) (lf 132506252353737) (lf 136905641320629) (lf 15369355310))) (node (node (node (lf 10403045515) (lf 16242221170) (lf 10403045515) (lf 10403045515)) (lf 63225878437907) (lf 136904298930329) (lf 3375425)) (node (lf 1253401) (lf 499741) (lf 106994141352965631956762658) (lf 3506547)) (node (lf 1384611) (lf 7181279307) (lf 7584194667) (lf 102265050841116)) (node (lf 8633913991695749628042) (lf 120410953392339) (lf 16712007896) (lf 131953610063926))) (node (node (lf 3154239495) (lf 499765) (lf 14832853203) (lf 3342667)) (node (lf 10537361555) (lf 1630403) (lf 57731273482311) (lf 3473789)) (node (lf 56628003266567) (lf 14027432139) (lf 62129454063665) (lf 12215148598)) (node (lf 15906250925) (lf 14832804051) (lf 208914457788476) (lf 14362894422)))) (node (node (node (node (lf 1335443) (lf 15369683030) (lf 1335443) (lf 1335443)) (lf 96218677297294) (lf 53332287348821) (lf 3195173)) (node (lf 936845489248239752) (lf 434201) (lf 1008927827197329612) (lf 3514795)) (node (lf 121508719730837) (lf 4899528711) (lf 108807456308923179341512744) (lf 15369109520)) (node (lf 11342766217) (lf 5436416017) (lf 16443662547) (lf 16241279011))) (node (node (node (lf 13745036271623) (lf 126458870415456) (lf 13745036271623) (lf 13745036271623)) (lf 132503030849705) (lf 123709622509781) (lf 3326259)) (node (lf 14429659283) (lf 12550758555) (lf 12986944728738600517664) (lf 3244397)) (node (lf 6509830161) (lf 7047094345) (lf 59930564976683) (lf 123155503644696)) (node (lf 102816082665643) (lf 1008921229187940496) (lf 1117027413064843444) (lf 133052584837166))) (node (node (node (lf 13624369291) (lf 131956831289446) (lf 13624369291) (lf 13624369291)) (lf 133602945179827) (lf 9150593986187843240088) (lf 3506497)) (node (lf 14563877001) (lf 103916332548252) (lf 8929260084949279064226) (lf 3342709)) (node (lf 1482921) (lf 99740291233316286277107722) (lf 7584194605) (lf 119857237147676)) (node (lf 3020251149) (lf 8043744303020015894674) (lf 1990843) (lf 13087752250))) (node (node (lf 96216999387271) (lf 12148170901) (lf 53332555817037) (lf 3490127)) (node (lf 102814874558611) (lf 630857) (lf 1612345848116068390) (lf 3408255)) (node (lf 127005338443943) (lf 14027432077) (lf 1657386792259289136) (lf 1597603)) (node (lf 1433647) (lf 16443449557) (lf 3227907) (lf 1876035)))) (node (node (node (node (lf 2617368583) (lf 133055269191766) (lf 2617368583) (lf 2617368583)) (lf 3288719377) (lf 66526963769431) (lf 3326245)) (node (lf 5570256915) (lf 991257) (lf 6510338139) (lf 3342691)) (node (lf 990895282651873420) (lf 6912794631) (lf 132506789404873) (lf 133050571571216)) (node (lf 15637749897) (lf 62128917192781) (lf 8121131123) (lf 100067235512366))) (node (node (node (lf 1138699) (lf 136354475212896) (lf 1138699) (lf 1138699)) (lf 1080961228892078224) (lf 123709622509721) (lf 3211577)) (node (lf 14429905049) (lf 4094124077) (lf 123709823844560) (lf 3408241)) (node (lf 417827) (lf 15638012103) (lf 1630362445917274154) (lf 128653061865496)) (node (lf 129205167038635) (lf 63227757764691) (lf 8121131097) (lf 13087719478))) (node (node (node (lf 95118293049483) (lf 133056611369066) (lf 95118293049483) (lf 95118293049483)) (lf 6863008549520194945170) (lf 1794139) (lf 3195205)) (node (lf 50029725442067) (lf 499745) (lf 860261) (lf 3424633)) (node (lf 1876149) (lf 1053954476615417994) (lf 132507057627309) (lf 126454307012636)) (node (lf 7315267629) (lf 5973385299) (lf 133056612221114) (lf 12483076154))) (node (node (lf 783705509597364358) (lf 16443154581) (lf 6241869901) (lf 3359063)) (node (lf 120409073885339) (lf 1679555) (lf 127558852821158) (lf 3539327)) (node (lf 127005338427527) (lf 5436432455) (lf 132506990543024) (lf 14631067738)) (node (lf 1360113478899417126) (lf 16443416725) (lf 3449251) (lf 15436636262))))) (node (node (node (node (node (lf 1138823) (lf 16241279043) (lf 1138823) (lf 1138823)) (lf 97318524510351) (lf 1540282755513507910) (lf 3490065)) (node (lf 114908697059465) (lf 12282388647) (lf 6241820701) (lf 3359067)) (node (lf 14698373275) (lf 1745101) (lf 66528037642343) (lf 100065222246416)) (node (lf 8486322024707295297670) (lf 1504253957957533710) (lf 64329148555315) (lf 1876131))) (node (node (node (lf 1171591) (lf 126458467762266) (lf 1171591) (lf 1171591)) (lf 3288670225) (lf 66526963769429) (lf 3326251)) (node (lf 1269907) (lf 32439015923739) (lf 778327) (lf 3211625)) (node (lf 53328528777241) (lf 963880284776317062) (lf 136905372803241) (lf 95667712540696)) (node (lf 32438747488267) (lf 132506252353741) (lf 8121131061) (lf 119858445107246))) (node (node (node (lf 5033517067) (lf 16107044965) (lf 5033517067) (lf 5033517067)) (lf 32439284424723) (lf 136903762026649) (lf 3506491)) (node (lf 1761415) (lf 4094124061) (lf 1859683) (lf 3359091)) (node (lf 1859747) (lf 15638012041) (lf 15772442795) (lf 10940022812)) (node (lf 8633913991695816810658) (lf 63228026183699) (lf 16712106216) (lf 15369420854))) (node (node (lf 1140973575) (lf 4094074931) (lf 12765570287955625000986) (lf 3211591)) (node (lf 50031738707979) (lf 614467) (lf 1941733) (lf 3391869)) (node (lf 56628540153895) (lf 7315529805) (lf 62129722695761) (lf 11677319203)) (node (lf 15906218155) (lf 5973385237) (lf 208914994790492) (lf 133053390143546)))) (node (node (node (node (lf 1204363) (lf 119861129461846) (lf 1204363) (lf 1204363)) (lf 96768768688294) (lf 14564384967) (lf 3490077)) (node (lf 936828446616682632) (lf 450585) (lf 123709890977949) (lf 3375457)) (node (lf 51129505521691) (lf 1630279) (lf 66527500754985) (lf 119856431841296)) (node (lf 7046832169) (lf 7583965261) (lf 1666395641519685682) (lf 15704809578))) (node (node (node (lf 1630343) (lf 136354072559706) (lf 1630343) (lf 1630343)) (lf 97318524526737) (lf 53332287234073) (lf 3522863)) (node (lf 99516339658901) (lf 1414162721943142426) (lf 53332555735073) (lf 3391851)) (node (lf 2214797329) (lf 5973286983) (lf 1925227) (lf 13087473688)) (node (lf 90067113590792198824411146) (lf 123709085524113) (lf 134706483601589) (lf 126455514972206))) (node (node (node (lf 11476787339) (lf 16643981413) (lf 11476787339) (lf 11476787339)) (lf 92484965266054652776169490) (lf 136903761928345) (lf 3408193)) (node (lf 5972959257) (lf 103916399665309) (lf 106994141370980030466244642) (lf 3539315)) (node (lf 1417379) (lf 7181393995) (lf 7315742797) (lf 10469531676)) (node (lf 1417261) (lf 133605092925651) (lf 136905574121688) (lf 133053121708086))) (node (node (lf 9731956875) (lf 434197) (lf 990912328639266970) (lf 3359055)) (node (lf 10537361547) (lf 1663171) (lf 57731273252903) (lf 3539325)) (node (lf 88858040197222780681601030) (lf 15906480331) (lf 1657386792527921232) (lf 12482723875)) (node (lf 12684992653) (lf 16443416787) (lf 3129438) (lf 14630469699)))) (node (node (node (node (lf 1597587) (lf 126458199326806) (lf 1597587) (lf 1597587)) (lf 1450033) (lf 66526426882133) (lf 3227941)) (node (lf 1204243) (lf 991285) (lf 1008927827197329564) (lf 3539297)) (node (lf 846763051944411276) (lf 56630687899719) (lf 108807751456828358694338600) (lf 126453501706256)) (node (lf 15637749927) (lf 7584096337) (lf 16309313715) (lf 16241680498))) (node (node (node (lf 92919001391241) (lf 128657893703776) (lf 92919001391241) (lf 92919001391241)) (lf 132503030849681) (lf 136903762043093) (lf 3408183)) (node (lf 1253511) (lf 846779546229620890) (lf 12986944728738600452128) (lf 3309933)) (node (lf 1335331) (lf 7047159881) (lf 58830516477995) (lf 10201374744)) (node (lf 96218878664843) (lf 1080978823225868432) (lf 2039929) (lf 136351119769646))) (node (node (node (lf 13624500363) (lf 133056342933606) (lf 13624500363) (lf 13624500363)) (lf 102816485367955) (lf 9150562459341049888920) (lf 3522881)) (node (lf 118757524668552) (lf 103916332482716) (lf 8929278099347788546210) (lf 3252619)) (node (lf 1876137) (lf 129207314784459) (lf 110016382146554406048989228) (lf 123155772080156)) (node (lf 7315234859) (lf 8929188018558074372242) (lf 1925339) (lf 117660227125306))) (node (node (lf 11745239183) (lf 16443154611) (lf 6510321755) (lf 3162451)) (node (lf 120407060603027) (lf 696397) (lf 1612345298024710182) (lf 3441023)) (node (lf 127005875314855) (lf 15906611405) (lf 132507057856689) (lf 14362001443)) (node (lf 26941189349415) (lf 14564368533) (lf 3293443) (lf 1597541)))) (node (node (node (node (lf 4764852231) (lf 136353804124246) (lf 4764852231) (lf 4764852231)) (lf 7583703087) (lf 53332287348761) (lf 3162407)) (node (lf 5570453523) (lf 11511308763640348606488) (lf 6510338135) (lf 3359079)) (node (lf 8117414155484147122316) (lf 56630687883271) (lf 132506789404841) (lf 136349106503696)) (node (lf 1400875) (lf 53331750395921) (lf 66528306159669) (lf 102266258800686))) (node (node (node (lf 1812062219) (lf 15435874405) (lf 1812062219) (lf 1812062219)) (lf 1466419) (lf 136903762043081) (lf 3326265)) (node (lf 1499283) (lf 4094124061) (lf 123709823844560) (lf 3457393)) (node (lf 811043) (lf 14564335817) (lf 1630361895557480490) (lf 131951596797976)) (node (lf 102816082649227) (lf 63228026200147) (lf 8121032793) (lf 117659958689846))) (node (node (node (lf 112710479126669) (lf 136355146301546) (lf 112710479126669) (lf 112710479126669)) (lf 8929043885775664726162) (lf 52233044189267) (lf 3227973)) (node (lf 32437539397643) (lf 4094042145) (lf 893029) (lf 3449251)) (node (lf 1026919682631073954) (lf 1679437) (lf 1080994218402152620) (lf 128653330300956)) (node (lf 7315365933) (lf 6241820755) (lf 7852630109) (lf 15369453626))) (node (node (lf 44532435656719) (lf 1098981675319574676) (lf 6241869853) (lf 3424599)) (node (lf 12550627475) (lf 1745091) (lf 1044962122311188646) (lf 83572547584016)) (node (lf 127005875298439) (lf 5436432399) (lf 132506722107568) (lf 15033172003)) (node (lf 1360113478899417102) (lf 1761367) (lf 3482023) (lf 15704342595))))) (node (node (node (node (node (lf 1204359) (lf 16241942642) (lf 1204359) (lf 1204359)) (lf 97318524477583) (lf 1540282755446358086) (lf 3522833)) (node (lf 114910844559503) (lf 12282380454) (lf 6241755165) (lf 3391835)) (node (lf 8043618171440365453450) (lf 1876173) (lf 62129454243913) (lf 102264245534736)) (node (lf 335911) (lf 1504253957554880526) (lf 64329148424243) (lf 15435874339))) (node (node (node (lf 11208351879) (lf 128657491050586) (lf 11208351879) (lf 11208351879)) (lf 7583703081) (lf 53332287332377) (lf 3359023)) (node (lf 1466515) (lf 1414163272303001642) (lf 1843297) (lf 3309929)) (node (lf 2214830097) (lf 1035937878814244998) (lf 8855486620552901755048) (lf 100065759117336)) (node (lf 58827831894059) (lf 123709085556881) (lf 112434528969722038816768052) (lf 123156980039726))) (node (node (node (lf 9597722763) (lf 16108003440) (lf 9597722763) (lf 9597722763)) (lf 63225878470707) (lf 136904298930377) (lf 3522875)) (node (lf 1761463) (lf 499765) (lf 63229100089443) (lf 3391859)) (node (lf 434221) (lf 1663051) (lf 1062978719843958954) (lf 95667980976156)) (node (lf 8633859947400709554314) (lf 102157552558725185994768402) (lf 16712106200) (lf 126456051843126))) (node (node (lf 3154255887) (lf 3557187605) (lf 12765570287955624935450) (lf 3162443)) (node (lf 10404224881745549475850) (lf 680003) (lf 2007269) (lf 3416479)) (node (lf 30239724199943) (lf 5436448781) (lf 62129722695729) (lf 11678277678)) (node (lf 12685025453) (lf 7852499029) (lf 208914994790460) (lf 136351925076026)))) (node (node (node (node (lf 1335435) (lf 123159664394326) (lf 1335435) (lf 1335435)) (lf 96768768688270) (lf 118761685926086) (lf 3522845)) (node (lf 936845489248256140) (lf 991287) (lf 123709890928797) (lf 3408225)) (node (lf 85837127663781805736280084) (lf 5839069255) (lf 66528037642313) (lf 123154966773776)) (node (lf 860201) (lf 6510223433) (lf 1666395090623021106) (lf 16107044899))) (node (node (node (lf 13356032135) (lf 15033213024) (lf 13356032135) (lf 13356032135)) (lf 132503030849709) (lf 66526963769369) (lf 3211569)) (node (lf 954862087250813074) (lf 12685107371) (lf 53332287299617) (lf 3457387)) (node (lf 53328528744465) (lf 7047028807) (lf 59930565173323) (lf 117657945423896)) (node (lf 90068884478223274941366282) (lf 132505178546321) (lf 1117027414004498644) (lf 128654538260526))) (node (node (node (lf 13624270987) (lf 16644874360) (lf 13624270987) (lf 13624270987)) (lf 92487031301390908245950482) (lf 9150593986187843240136) (lf 3440961)) (node (lf 5972893705) (lf 103916399599773) (lf 133606435250403) (lf 3277173)) (node (lf 1482915) (lf 6107521035) (lf 7315742765) (lf 13087506460)) (node (lf 3288703019) (lf 133605361377491) (lf 1990891) (lf 136351656640566))) (node (node (lf 96216999387275) (lf 958517) (lf 1810525) (lf 3408207)) (node (lf 12550643867) (lf 1728707) (lf 1612345848116297798) (lf 3359103)) (node (lf 88859811120682653817520134) (lf 14832771277) (lf 1657386792527921200) (lf 12483584058)) (node (lf 15906349229) (lf 14295916693) (lf 3162371) (lf 14631329882)))) (node (node (node (node (lf 873787397950750854) (lf 128657222615126) (lf 873787397950750854) (lf 873787397950750854)) (lf 3288719405) (lf 48934106603545) (lf 3260709)) (node (lf 3422724115) (lf 335897) (lf 1008927827197264028) (lf 3162467)) (node (lf 990878240020267148) (lf 6912925767) (lf 108807751488355205353373736) (lf 128652524994576)) (node (lf 11879653513) (lf 6510223377) (lf 1099011914909499570) (lf 16643981347))) (node (node (node (lf 900812294115631238) (lf 131956428636256) (lf 900812294115631238) (lf 900812294115631238)) (lf 132503030833297) (lf 123709622509769) (lf 3424567)) (node (lf 1499289) (lf 1548349) (lf 12986944728738332016672) (lf 3285391)) (node (lf 319523) (lf 14027399367) (lf 1630362445917470794) (lf 15369175064)) (node (lf 129204361732267) (lf 1728595) (lf 66528306077785) (lf 102266795671606))) (node (node (node (lf 7453250302387237781643) (lf 136354877866086) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 102816619585683) (lf 9150593986187843141784) (lf 3547567)) (node (lf 1269787) (lf 103915929829532) (lf 1876069) (lf 3375481)) (node (lf 1482925) (lf 120410282221707) (lf 132507057873101) (lf 10469810204)) (node (lf 4094042157) (lf 8929206032956583854226) (lf 1925307) (lf 119859250413626))) (node (node (lf 11745222795) (lf 12685058197) (lf 53332555816989) (lf 3277139)) (node (lf 102814874558603) (lf 11953940565911115726914) (lf 127008828350631) (lf 3473791)) (node (lf 100617059360903) (lf 14832738445) (lf 132506990739664) (lf 14362632278)) (node (lf 26941189349391) (lf 16443482325) (lf 3326211) (lf 1876163)))) (node (node (node (node (lf 4765048839) (lf 123159932829786) (lf 4765048839) (lf 4765048839)) (lf 62125695688721) (lf 66526426882121) (lf 3162411)) (node (lf 1220755) (lf 1531963) (lf 794719) (lf 3424615)) (node (lf 990895282651824268) (lf 98531217821732469624815622) (lf 136904835915977) (lf 85772107743256)) (node (lf 32438747504683) (lf 62128917192777) (lf 7852679253) (lf 11677491246))) (node (node (node (lf 2885804043) (lf 15436914790) (lf 2885804043) (lf 2885804043)) (lf 32439284441139) (lf 136903762043033) (lf 3359035)) (node (lf 1761427) (lf 499771) (lf 15101296856) (lf 3482023)) (node (lf 1368227) (lf 15638077641) (lf 15906726115) (lf 133051108442136)) (node (lf 129205167055019) (lf 63228026216531) (lf 1693419988130267224) (lf 119858981978166))) (node (node (node (lf 918828891648401546) (lf 133057014022256) (lf 918828891648401546) (lf 918828891648401546)) (lf 8929061900174174208146) (lf 51133398278219) (lf 3260741)) (node (lf 50029725442059) (lf 401441) (lf 958565) (lf 3187075)) (node (lf 1368103) (lf 5436448843) (lf 1067481769849749676) (lf 131951865233436)) (node (lf 11879686315) (lf 7852433491) (lf 7852630077) (lf 126456320278586))) (node (node (lf 44533509398543) (lf 1499191) (lf 6510321749) (lf 3473751)) (node (lf 14698111123) (lf 1679561) (lf 127558852591782) (lf 85771570872336)) (node (lf 6715398561535624495238) (lf 5033746447) (lf 1085497268139327664) (lf 15033720928)) (node (lf 1360113478899384334) (lf 48934106587207) (lf 3514795) (lf 15705071722))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1c0a1e7c3cf081d 0xe02432c229043a 0xc2a433c395093e 0x21942b94869867a) (w 0x1a76378869c90d7 0x192a436c42f0e71 0x180432a486f8de2 0x215c43688328cab)) (q (w 0x1b6e36e86da90db 0x133c27c48718c9e 0x21d6378862690e7 0x17b243bc5050b7d) (w 0x1a32301c6030dde 0x1bc437748798de2 0x21f62f6868d10f7 0x1bc431f487f896e))) (q (q (w 0x1a862fe86a08c7f 0x21ec36b488189ea 0x21bc313487b8bda 0x220e0ca852a8c4f) (w 0x1ae2442c36b10d1 0x222637788878de2 0x1812445c5ed0ae6 0x6fc10946058d26)) (q (w 0x223e0b481fa911b 0x224641484770ebd 0x1d7a449c6f90bd9 0x14144354895857a) (w 0x225e0d381fc90d7 0x18c244cc5bd0ae5 0x52412786110dbe 0x15f41b88578849f)))) (q (q (q (w 0x226e01180388c63 0x15e244ec63f0c95 0x5e427d489f8a32 0x228e21f85ca9143) (w 0x130a452c44b0b95 0x1b9c34748a78892 0x2e43d148a98dca 0x2dc05c87bc9157)) (q (w 0x1fac3bb8016915b 0x1dac03b8016915f 0x1a42458c79b0f76 0x22ce32986918d26) (w 0x1afc33848b5896a 0x173622585cc916f 0x19ca45cc3ab0985 0x17ec31b46738d26))) (q (q (w 0x1b94373864c8bf7 0x3d407c80168c6f 0x1a1637886849177 0x17fc32248bd8d1a) (w 0x191637386408bff 0x1f5a2ffc5ff0d11 0x22ee3e9876f1176 0x1dee3f7877b002d)) (q (w 0x22ec07d80f301ee 0x3ee34286e281e7 0x1dfe3bf87f1002d 0x1dbe3e9876f002d) (w 0x198a45dc0eb01da 0x22fe30d82f70bf2 0x203237ac6f50bd9 0x18aa460c4a3094a))))) (q (q (q (q (w 0x129440748c38bfa 0x1e1400b48c5893e 0x5a463c30b0f0b 0x2034464c0ff0206) (w 0x128c25287eb0eee 0x19f636e867c9197 0x5a33dc6f10cf5 0x1bda3b5c7bb0ed6)) (q (w 0x18ae2f6862b0d7e 0x180431648cd83fe 0x1ef4147881c8c5b 0x1ef420d87ce919f) (w 0x1b9c37248d18f82 0x23560ca815c91a7 0x235e3e0828f1075 0x52431d86e10c25))) (q (q (w 0x236608080168c77 0x236e409877702b9 0x186a46ec65905ed 0x198c2fcc1490bf2) (w 0x482136c2f704da 0x1fac46c461b80ee 0x16ac46a47778eee 0x4fc2e385cb09ce)) (q (w 0x236643a868c91ab 0x1dea459c8b305c1 0x237e082810101fa 0xa0c15486450c69) (w 0x2386378866c8c6b 0x2052343c6e70d0d 0x13fa471c8190a32 0x5e410948e582f2)))) (q (q (q (w 0x23a61df882491cf 0x21bc37748eb90aa 0xb2c437c5ed05c2 0x1f7c15e875a91db) (w 0x1d8415e87e491df 0x23ce165874691e3 0x140247ac2cb0eb9 0x13ca47bc2eb05e2)) (q (w 0x18ec14e48f98a0a 0x1e8400b463b909a 0x131c41a48fb8ece 0x60609f818091fb) (w 0x15ec2bc833f0a51 0x1be634986f891ff 0x240627184e70b89 0x240e19e83430af9))) (q (q (w 0x1ed2482c5fd0d79 0x207a483c7a30836 0x1582484c75508fa 0x1aaa485c4e506e2) (w 0x69c15546ab8de2 0x1b74364490d858a 0x1b1637886c48d93 0x1bc63df81691049)) (q (w 0x243e06280bf002d 0x1b62488c4e50abd 0x1b7c2f7491391a6 0x5240018611122b) (w 0x6a60d081a9122f 0x15ea363c6e70d8d 0x69c1004919842a 0x7f431382e09237)))))) (q (q (q (q (q (w 0x17c42f78002923b 0x17c646986ba8bdf 0x72248fc59b0b19 0xa3c3a0492183be) (w 0x22741554923851a 0x1f9c0d387b4913b 0x249e24f87c0924b 0x13d2300c6010c8d)) (q (w 0x1384269464782d2 0xcfc1d944d3828a 0x19b2494c5790af6 0x17f4328466d910e) (w 0xa3c40545fd8d7a 0x221e123858e8d7b 0x24ae028804d0241 0x83a357c6bf0d5d))) (q (q (w 0x83a496c1e103ce 0x91c154492f8322 0x24ce0d3853a9263 0xa9a356c6e70d59) (w 0x15242bb49358c02 0x19d636f8674926f 0xbdc1e389398cb2 0x24f628184ee9277)) (q (w 0x1c62333c6df0ccd 0x87449fc7b10436 0x219449f494183e6 0x250e2a585ea927f) (w 0x15c233dc67b0d71 0x1b7434f49458a96 0x1b76245830a8d3f 0x15dc2bd81990a51)))) (q (q (q (w 0x10cc21b830a928f 0x252e223830a9293 0xc2a4a6c36b0981 0x122436e494f87d6) (w 0x254e28185ca92a3 0x14ea4aac1c10425 0x1c8c00b49578d5e 0x128c3bd47238e5a)) (q (w 0x256e251882292b3 0xbdc00189150cb1 0x2456251882c8cb3 0x5a4aec3eb097d) (w 0xeac185414b8296 0x2586036812092bf 0x1cc24b1c4a30f7d 0xdbc25f49658946))) (q (q (w 0xc1422a89678986 0x1294409496985fe 0x25b625288ae92d7 0x12fa45fc8bf0291) (w 0x1faa4b7c4c1067a 0x122c1858971894a 0x129440b49738912 0x25de252870a92eb)) (q (w 0x20624bcc4a50f45 0xcfc261497b894a 0x1e8c25087a492fb 0x152c23e85ea92ff) (w 0x134627084d09303 0x12ca4c1c3390649 0xc1424b48b39166 0xe9c2604495892a))))) (q (q (q (q (w 0x261643e84b2892f 0x118c4c3c6870de5 0x126c23a89898bda 0xd241a786589317) (w 0x157e1ba855e931b 0x15f24c7c54b0a6d 0xee432c49918a32 0x110c18549938782)) (q (w 0x140c2be49958892 0x11044a54997842a 0x257e1d2895e9297 0x15f42bb81eb0abd) (w 0x15e42ad830a9333 0x8401c499b9206 0x119a4cec093011e 0x24bc109499f88ea))) (q (q (w 0x162434986ca925f 0xe542b849a18d12 0x269607881209347 0x17b24d3c3950969) (w 0x19c435f86f78dee 0x1afe1ca856c8ce3 0x26a60ba851d09f5 0x26124d5c38f096d)) (q (w 0x6440c049ad88de 0x17b437c8680935f 0x26c618b84050df3 0x26124d9c6f30bd9) (w 0x11d44c249b58906 0x1b9437386f2936f 0x17944dcc5ed0de7 0x198e33182f69377)))) (q (q (q (w 0x13ea4dec6e30bcd 0x18dc2f549bf805e 0x1bbc43c84b08c6f 0x1a0634986808ddf) (w 0x1bce2f686f30bd5 0x1bea43cc3890701 0xab62f682ad0c02 0x23224e0c327081d)) (q (w 0x18e2464c7670f42 0xb143a346398cae 0x2716016840e9387 0x27024e3c2c50551) (w 0x10e42e349c1938a 0x272e21c84ba9393 0x60243dc87b10ed 0x10024e6c2870056))) (q (q (w 0xdc425d49cf862e 0x22242f649d186ea 0x274e28284ee9113 0x12c24eac5210b95) (w 0x197417b49d7872a 0x1b9c34789d68cbb 0x17c42f246e58dca 0xbc19249d78ada)) (q (w 0x140c4ecc4f909f6 0x13e4441850093b7 0x190437389b29107 0x170a373c2ab0c83) (w 0x1a3425a49dd8a32 0x1e843b3890e93bf 0x243e21c89c08ecf 0x172c4f0c1950a4d))))))) (q (q (q (q (q (q (w 0x27962cc85e893c7 0x11624f3c3890981 0xbda4f4c40f0176 0x62428b46618cc2) (w 0x17b20c4c4ef09ea 0xff445546ef8dde 0x24e649c82f693d7 0x1a224f6c4450b8d)) (q (w 0x21ec3d846898d26 0x10cc4e049ef8f5a 0x190632082a893e3 0x119243ec87d0969) (w 0x130a4c3c5ed130e 0xe024f9c4c107e2 0xc5c43349f5862e 0x27de28c857690cf))) (q (q (w 0x226a269c2f109a5 0x514268489b8326 0x97e0a1825e89a3 0x6120bfc13f02fd) (w 0x139c2d74185827e 0xf4e17783d28b5f 0x13522d8c4e70b61 0xbac19244d5828a)) (q (w 0x9760a1825c864b 0x70a1ebc2ef07ad 0x5040e241c38282 0x7260a081c8838b) (w 0xf420e3c141038d 0xbbc1ea43d185de 0x60e09f818287ab 0x96a193c2eb064d)))) (q (q (q (w 0x139c2d9425b8286 0x72e0a081ca8b67 0xd621adc2ed06b5 0xbb4442435985da) (w 0x149e2718526910b 0x1582295c4e30a55 0x13942ae456189ca 0x14a627185288abb)) (q (w 0x260a490c1411241 0x4e40d7498385d6 0x144e26d8512835f 0xd4a18fc2e3063d) (w 0x4e40d8435385ca 0x145626d85148363 0x169a28bc4db0a2d 0x4ec12645a789be))) (q (q (w 0x5b609b816c849b 0xf1a2aac4dd0aa9 0xb9c1e443c785ce 0x6b609c81ac8793) (w 0x132a0b7c13702dd 0x4f426444cb827a 0x133609e84cc8993 0x267a4aac07712a9)) (q (w 0x4ec127499f8936 0x18ee3cb863a849f 0x6a24fcc48f097d 0xb944c641a98272) (w 0x27ee24d89b6931b 0xa4c9c2e71325 0x17dc00145f58bea 0xe2f980028bef))))) (q (q (q (q (w 0x5222f9c6110291 0x18540a446118c26 0x185630b81488c27 0xbda0a4c6190291) (w 0x197c17b46178cb6 0x17b637d85ec85ef 0x181a306c6930c19 0x195c30746078cae)) (q (w 0x186636f86968c1f 0x1872304c6df0c11 0x1b7c30f461d8dbe 0x184637086108c3f) (w 0xa30bc6e10c2d 0x1b5430940038daa 0x195e36a865c8c27 0xbda30ac6b70c29))) (q (q (w 0x1a2c2fa42f78d6e 0x196e34586608beb 0x18ca312c6490c49 0x192431e46338c92) (w 0x17de32485f68c7b 0x5a09fc13f002d 0x51400b414f829e 0x4d609a8016828b)) (q (w 0x5a0a0c141002d 0x53400b41438286 0x19263c18016829b 0x5a32ec789002d) (w 0x1e4400b465f8f2a 0x1a2e3a280168cc3 0x5a349c799002d 0x1c0400b46978f1a)))) (q (q (q (w 0x26004815c802f 0x572007c00f02b9 0x1dcc0ae40138026 0x132e17484ca82bb) (w 0x1332264c2e90991 0x136426544cd85d2 0x132626c84c88997 0x1e12266c4d90999)) (q (w 0xbc426846b78fee 0x135627084d48dab 0x4d20a2c2f10289 0x1fd432441358ee2) (w 0x5763fb815c8c93 0x197a32ec7fb0cb9 0x200c330465f900e 0x1a2e3a7868a8cc3))) (q (q (w 0x1a5a349c80b0d25 0x1c2400b46978ffe 0x107c20a865a802f 0x1b7e1a689f4882b) (w 0x1414370c54b0ad9 0x19ba37dc5cf0f5e 0xd3436f84670d0e 0x130c2e787af0712)) (q (w 0xfc4247874701c2 0x279c37d466f88de 0x1d161c486de8e03 0x7ac0a885290af9) (w 0x1e0e4a387739222 0x241438087b10e8a 0x1ed433786f7116e 0x1e943d087ab0616)))))) (q (q (q (q (q (w 0x25fc3ce85cf0f5e 0x271a337c7ad0f46 0x123c3a3870181c2 0x22dc32287450976) (w 0x19bc22086f71366 0xc2c3d687a312fe 0x1ebc3d287a10f56 0x27c43ce823d0b9e)) (q (w 0x174c2cb87ab0616 0x19be2e787a109a2 0x19bc1f983f7097d 0x19be3d087ab0616) (w 0x234c2b782d90bcd 0x1e1637b89b3120a 0xc2c33783e912b9 0x19be2e887a10f56))) (q (q (w 0x50a011c0230301 0x1ec23c4c00f0012 0x1bee1c483a50df6 0x1c043a384910982) (w 0x1bdc4d989050c8a 0x174c3ce823d0946 0x19bc3d084d10b2e 0x1e363d685cf0f4a)) (q (w 0x1e923c8c46f0981 0xd3423447958946 0x119407087468f33 0x1bec260846f0922) (w 0x1bdc44989050d12 0x1e7425183b70f6a 0x1eb43da878d0ba6 0x130237dc7a50cde)))) (q (q (q (w 0x1d1c24887458e8a 0x26cc45b86450e02 0x10e43d1897f0dee 0x174c11e879d12ce) (w 0x1e8426887ad0b2e 0x173c3d787a50cde 0x1a1c4d944d18df6 0x25761a689888f1b)) (q (w 0x10e41e9c0a907a5 0xc1437d84d10b8e 0x259c33744d18cde 0x262619888be8df7) (w 0x27be1d284a313dd 0xb144c0891310ed 0x12444cc87470f62 0x1ebc4f787ad0f56))) (q (q (w 0x142c28688be9227 0x27bc48984c09303 0x16cc3ce81530a52 0x1ed437d84110ba6) (w 0x173c3d2866f060a 0x322489c4d10b32 0x30c4d749f1804a 0x270c2f449af850e)) (q (w 0x1d1423784911387 0x180c37b86e3116e 0x1bec21c87a312fe 0x1eb448985d30f3a) (w 0x173c3d787a50cde 0x192a268c4d10b32 0x22242b8466f8c06 0x1d16151853a8df7))))) (q (q (q (q (w 0x482268c5d109a1 0x25fe030891381ae 0x22dc344838308ce 0x27d61a686f71126) (w 0x15dc2be81eb1221 0x263c35786f693fb 0x17e24ffc7af0f62 0xe242614a018592)) (q (w 0x28163c684669407 0x11bc247874701c2 0x119a503c34d0f3a 0x11f407085eb01f6) (w 0xc344414a09858a 0x27fc33984c50702 0x252c505c7ab1126 0x28243a389e713f2))) (q (q (w 0xd343ce87b10a96 0x174c2e887a5140e 0x13443d087ab0616 0x27724fcc5cf0f5e) (w 0xc3c32c4a0d8b52 0x11c08b4a0f8632 0x264a508c0ed0242 0x35c233846908f6)) (q (w 0xc3c03080630242 0xe041c187030632 0x1ea426083890762 0x224c34386730eca) (w 0x12fc21987a31366 0x1ebc1a68a0713f2 0x1e843d5830b0b9e 0x128c2e887a50ba6)))) (q (q (q (w 0x15b24fcc5d10f4a 0x18dc1704a079112 0x276e26289da8c6f 0x46c04f8277015d) (w 0x19c41c14277822e 0x284e24884968ce3 0x93a50ac0d70235 0xc3c4c94a178316)) (q (w 0xc3c4c984029433 0xe0c1c0801d00c6 0x224c1a686730d02 0x1ea41c483a70e06) (w 0x10443d7835d0eca 0x28761cc85709437 0x1eba50fc1a3117d 0x1bca510c5cf069a))) (q (q (w 0x1bce3d787b10a96 0x3842378a211409 0x174c3ce84910e8e 0xd345054a0593f2) (w 0x27e42688389074a 0x281426085cf0f5e 0x10e450d87a2940b 0x173c4fc8a0512ce)) (q (w 0x286e28c89989417 0x1ec42a5834d1411 0x130424887471436 0x18da510c7af0f56) (w 0x15dc2be8549042a 0x282c51046378a32 0x173c2e9879d140a 0x1bea268c9f909a2)))))))) (q (q (q (q (q (q (q (w 0x17443d246fb8a96 0x1e52268c4d113f3 0x2832268c4d10ba2 0x234c2f44a058882) (w 0x19418d83849417 0x288607d8464941b 0x1b02511c9b90bd1 0xd342b684630d12)) (q (w 0x118c34486a28d83 0x131c1a6831709de 0x15242bd46a38f5e 0x234c10a85eb144b) (w 0x17a2513c9b311da 0x288616280e11442 0x28a63ce82c51445 0x118c2c4852f0bc9))) (q (q (w 0x1a143628a2b91a6 0x1b662cd86d70db2 0x27d2514c59b1451 0x1ebc261846f0712) (w 0xfc42378a290bae 0x12243d2848f0e8e 0xc2c26887b30f6a 0x12243ca87a10f56)) (q (w 0x27d63d087ab0616 0x28a63ce80e1130d 0xe243604a2d877e 0x1ebc261854b08de) (w 0x11bc3d88a2d0bae 0x1a8a360c3bf0e8e 0x27743d68a290bae 0x11bc3d183bf0d82)))) (q (q (q (w 0x12243d2848f0e8e 0x170c28184d10f66 0xc2c1f883f713ea 0x1192351c7a10f56) (w 0x1b062f487010b0e 0x26cc37186450d0e 0x28a607082c50c06 0x19b41c04a2d8f3a)) (q (w 0x152c1a68a030ada 0x1ec451685d70f5e 0x140c3a384d10f66 0x28b6207830d0b86) (w 0x1a8c51689dd121d 0x1e9424783eb08de 0xfc41fb89f50912 0x1e543d087ab0616))) (q (q (w 0x1e843d5830b0912 0x140c4ec87ac8d47 0x28b6013813e93eb 0x1a9a517c5990b11) (w 0x276c2df4a318cb6 0x196c35a49db8b12 0x28ce0ee86b58aaa 0x23ea51ac3b50975)) (q (w 0x12fa51bc9c5014a 0x11f45104a398d46 0x154c2a888be9443 0x1c9414d87b49477) (w 0x1eac1858a390886 0x16642e34a398f42 0x12fa51fc5e9147b 0x1eac1858a418882))))) (q (q (q (q (w 0x1a8e51c86a30f42 0x1b0623e80e10d81 0x118a521c9670d45 0x34408b49a19342) (w 0x46c05080ae948b 0x131c4fa40a1823e 0xd3436c89a10b7e 0x1e742eb87af09aa)) (q (w 0x1e843d183bf1442 0x291236cc7b30b36 0x140c2bb49a181de 0x1e8c1df89da93eb) (w 0x1b2420889ef0f42 0x1ecc35186f50db6 0x1b643a349db89a2 0x276c260846f0922))) (q (q (w 0x1ecc2cd84110d46 0xa6c39246d989a2 0x1ed436c89db8876 0xc7a36cca430f4a) (w 0x103a4f7c6170cca 0x24e41e44a47876e 0x118c1bd84b08793 0x19f434386910802)) (q (w 0x24e637a89b31126 0x1bba18fc01d063d 0x63c2894a49872a 0x2e439245138b7e) (w 0x29361df89389497 0xe0c1c08665063d 0xc7e21584a90c2e 0x12a6288818b0ae5)))) (q (q (q (w 0x196c254826b0291 0x17942f485530aa2 0x234c482842b084a 0x166c4d986f71492) (w 0x152c2f24665872a 0x1ed423a8664949f 0x19963d4879f0eca 0x118c523c30d148d)) (q (w 0x103c05483d694a3 0x1c944f589068153 0x294e3da89eb885e 0x24da2aac6b30aa9) (w 0x16fc2f286b38a06 0x234c37a86db0b36 0x1a4425883891366 0x1ec43da8a531126))) (q (q (w 0x4c452546658cca 0x199623a86649497 0x15da52ac5cf0f5d 0x15e252bc33b066e) (w 0x292252cc57b067e 0x173c3d94a5b94a6 0x15241ef85e494bb 0x26c1c7838b0792)) (q (w 0x234c34884670962 0x25744d988930d0e 0x1ea452e87af069a 0x297252fc3fd0f3e) (w 0x27d42df4a618cca 0xe3c1c583c907be 0x119c258809b0712 0x224c36d86870d22)))))) (q (q (q (q (q (w 0xd344ae86f51366 0xff452f8a610f5e 0x19943da879f0f52 0x27d652d87b114a6) (w 0x132a52dc3190809 0x10c1c3853d062e 0x1a6452d85ef007a 0xe3c1c5865b11ba)) (q (w 0x19cc34884670962 0x224c33e86870d5a 0x1ebc1a686f51366 0x24e41e083b914ba) (w 0x1ea44fa89398f46 0x294c33287650f3e 0x27d610a886e8ccb 0xe02332c4750cc9))) (q (q (w 0x1e8a529c36306c2 0x1eca52fc9071362 0x298e3d28a618ba2 0x144a1adc36d06b5) (w 0x185c35286f50db6 0x2994187840494cb 0x1ea453184810b36 0x1e8c33287b50f3e)) (q (w 0x19f452f8563120e 0x179a52fc47f0dea 0x5242a9857103ae 0x1a64264858b04c6) (w 0x12a42df850f0cb6 0x1bd436d86c90b36 0x1bdc48289b311a6 0x15b42ee85be94c7)))) (q (q (q (w 0x14b45318a5c94cf 0x29763b2879f0f52 0x29a62a582df0ae1 0x1bdc4828a5d0f5e) (w 0x11fc53385050f62 0x241437a86db0902 0x224c34884b70dee 0x241c52f87b1072a)) (q (w 0x2741e349078f6a 0x12da52ec58b0b12 0x166c532838f1496 0x224c348879f0f52) (w 0x1ed453084e90ac6 0x120433287a5120e 0x76c1704a4b88fe 0xa540a482c90bce))) (q (q (w 0x297e3b287a9095a 0xe141c0804106a5 0x297427584c70083 0x2374334867514be) (w 0x143428586570cb6 0x1e7c3d4859b0b7e 0x1b6c36485ed0caa 0x19cc4d988d30dea)) (q (w 0xd4e23f84811126 0x1ea41c7839514ca 0x166c23f84810f3e 0x292c1a987ac89d7) (w 0x17443d983fd0f6a 0xd4e33287a5120e 0x1ec443b8a6914c5 0x166c27584b706a6))))) (q (q (q (q (w 0x120423f85d10f66 0x1ed43b2879f0f52 0x241c1fe86650f4a 0x224c34886f50db6) (w 0x179a1a9c6f7120a 0xc7c29784eb857e 0x17643d7879d098e 0xff43cf87a90baa)) (q (w 0x1e942cd8481084a 0x1b24469867314ba 0x19d437a89b31126 0x1ea4240859b11ba) (w 0x109421583fd0f3e 0x199448387b506a6 0xda41b08536863f 0x174418f87b286a7))) (q (q (w 0x1aa218fc6650f4a 0xb6c2f4452f8bf2 0x2982334c9b311a6 0x1ed44c286690b36) (w 0xc7e33287a5063e 0xc7a332c5d50f49 0x293a18fc7b513d6 0xcec27d46698b36)) (q (w 0x257c26049078a02 0x119415085e893d7 0x1b2434388d30b1a 0xa8623786f51366) (w 0x1eac3d0830513d5 0x297e18f87a71497 0x270e237848d1385 0x12ec530c34313f9)))) (q (q (q (w 0x1e9c52f8a390756 0x13aa52fc5d5063e 0x166c52f87b10a96 0x26cc46987b50f66) (w 0x234c4e185d50f5e 0x166c18f87a71366 0x25ba4e1c7b50f66 0x1e941df86d90542)) (q (w 0x1ed43d9859b1386 0x1e743d1831f0f4e 0x21ba4e1c5d10543 0x173c1504a5f857e) (w 0xbfc53084c294c7 0xc043d587a112be 0xc7c3d382a109a2 0x1d142334a6194c6))) (q (q (w 0x1ebc379834d0a96 0x270c3d2879d14c6 0x1ec44d986ad0d0e 0x11bc4b746f394c2) (w 0x1e9c15084d10de6 0x15242bf42a1863e 0x1d1652586a28de7 0x122c3d283bf12b9)) (q (w 0x175c3d7874508de 0x1e8c18f87a70d46 0x175c15047458f66 0x292e2ec82a09387) (w 0xefc4ae846f13d5 0x270c3d78a4b0f4a 0x1eac3d087450602 0xa843d1831f0f4e))))))) (q (q (q (q (q (q (w 0x16ec2f447458f66 0x292e2e982a09387 0x176436c47458e8a 0x1b66150831f0f4e) (w 0x11bc33485d70f5d 0xc7c3d386d912de 0x1ec44d988d30542 0xa863da87b30e8a)) (q (w 0xa82334c3170809 0x152c3d742a19496 0x21943d6857110e6 0xeb419f833710d6) (w 0x28ea36cc4d10712 0x17a42d285a30532 0x10cc25f45a38bd6 0x276c25f474593d6))) (q (q (w 0x1ed418f87a70542 0x12344798a2290d7 0xc7c3d3886b08de 0x292e3da87b30b36) (w 0x298618083370151 0xc8618083210151 0x130a379c5030de5 0x23cc2488a3914c2)) (q (w 0x26cc4ed88d30bd2 0x166c525886b08de 0x1e9c15087b50f66 0x222436c486b863e) (w 0x1ed445c87b10986 0xa8443584d1086e 0x27f2150c31f0f4e 0x162218fc2ff0a36)))) (q (q (q (w 0x37c4c946d98992 0x21ae2fc86d281bf 0x234c2f485990b89 0x18dc1c484b50d1e) (w 0x184c31081ae8c6f 0x18de28c8636835f 0x1c94036812f0e05 0x1e8c45581210ece)) (q (w 0x10433388dc8ecf 0x120451885148ccf 0x12dc0c6833508fe 0x1a442b68571096a) (w 0x152c37b8893120a 0x14da479c7b1072a 0x102423649db8bba 0x27f44ec836d0b96))) (q (q (w 0x146427c831f0aee 0x10442e5440989aa 0x14644498691096e 0xbc46484090712) (w 0xa8428c84fb09f2 0x28e63d084d50f4e 0xb1425a88a90bd5 0x28e44794a4b8906)) (q (w 0x16d43cf87a909d2 0x23ce3d787a70542 0xc5c47d80bf0f45 0x4840c4802500da) (w 0x1ea423f865b0d4e 0xe2c1ca838f0f3e 0x1c9251cc3970e06 0x2fc05887a3083a))))) (q (q (q (q (w 0x484012806d11f6 0x16d451c898511f7 0x1c0c37a869f0542 0xb145134a39872e) (w 0x28e407887470906 0x289e1c483950f62 0x22ac23683ef04ed 0xc5c1a380471422)) (q (w 0x941c2838300f6 0x3c409088fb00c2 0x12dc24187471157 0x22dc3488a27096a) (w 0x1eb426386f71126 0x1ecc2ec879d11e6 0x19943d787a70f4a 0x10244d887ac91e7))) (q (q (w 0x4ac3a380f10ece 0xe2425783950f62 0xe12204c7a10542 0xc3409089b180c2) (w 0x14643a384f901e2 0x1840904a278256 0xc3401783851192 0x15b428184fb09f2)) (q (w 0x241451387b10a96 0xa8437b8a27916e 0x19a6334876694c7 0x1d1a455c0f11156) (w 0x19f445b88ab0256 0x298c3d686f50dee 0x1e9c3d288f30812 0x19943d787a109aa)))) (q (q (q (w 0x13e4017817e8813 0x30c3cd48ab89f6 0x286c3d848f3848e 0x298e3d58389072a) (w 0x224c3488a270969 0x298c15087af0dee 0x271a513c46f0542 0x3c43ce874711e6)) (q (w 0x232606b81051192 0x26cc32284b51472 0x19a2479c8930d22 0x12bc095874701e2) (w 0x48418b89b08cd3 0x23cc33488c90ece 0x1bdc33e8645116e 0x1eb426386f51366))) (q (q (w 0x19a623787af144e 0x2614464c4110b8d 0x1354334840891e7 0x1e9c3d987a10cca) (w 0x148c18544098f4a 0x10f421a830a8ccb 0x11fc20984b0886b 0x13e419c89d88cd3)) (q (w 0x1134222830a8673 0x113628c85ca888b 0x21a61f8836f10d1 0x15da4d8c5230b95) (w 0x147c2e549c78aae 0x289e15f82e08a3f 0xc5c1bd89db14b9 0xcfc2e549db8312)))))) (q (q (q (q (q (w 0x298e25f84089473 0x122c3518a390985 0xa8420487a514c6 0x17cc30f81ac9473) (w 0x1bd4364858894c7 0x24f6263893c94cb 0x1eb42b6850309f1 0x1ec418683170a96)) (q (w 0x13041c4895f080a 0x11043d087ab0822 0x224c34086030d72 0xa8421c87a30f5e) (w 0x252c2ea84d50916 0x28e43d287a10f56 0x101a204c4090542 0x163c04c898d0632))) (q (q (w 0xefc3b284e90992 0x1ea41a4865b0d32 0x9e42d847ab8f3e 0x1b243d584649473) (w 0x1bd44c586810d12 0x293420c84131126 0x11d429687b3077e 0x28da3d5c7a70812)) (q (w 0x35c0768465076e 0x1a243a384b50ece 0x180c4498a290d1a 0x1ecc3a3c7a308ea) (w 0x11343d883950812 0x1e743d382a10f56 0xc5c20347ab8bae 0x224c34083bf1453)))) (q (q (q (w 0x27ea51bc7b30812 0x119406b876711f6 0x1c0c4d889c1076e 0x1d1c1ca83970f62) (w 0x224c34482a10f42 0x1eb451b87a30f66 0x1e743d5840908ea 0x1a8a381c7a70bae)) (q (w 0x290a351c301060a 0x1c0c3a3c2a10a3e 0x1e7451487ac8f3b 0x1ecc1df88930d02) (w 0xcec521479d8812 0x1a8c22d80a90b96 0x1c0c150879d0f46 0x54c2d847038812))) (q (q (w 0x160c4eb479d8a4e 0x1ec44ff83950a96 0x102423a895d069a 0x19623d5c7af0f66) (w 0xc6c18880430a9a 0x131c277853d0a6e 0x267c3d585190f5a 0xf14344869f0d5a)) (q (w 0x224c37a89b3077a 0x1d943cf87a912ba 0x1ebc1a687b30542 0x1eae281840908ea) (w 0x1e9c3d585cb0541 0x1d1e3a387ab8e06 0xc3418b80a90f45 0x275e4a984ee91f7))))) (q (q (q (q (w 0x131c37a869f11f6 0x1ecc22d87470f5a 0xa8420487030f5e 0x27ea381c7ab0d46) (w 0x1e8c21f87250262 0x10443d982a1149a 0x1d1e20484750e06 0x1e9a3d5c2bf1165)) (q (w 0xefc4e747478e8e 0x224c340840291f7 0x10e43d183bf0822 0x1ecc38182a10e8e) (w 0x257c4e344098812 0x1be637c88fa8e07 0x18da3a3c5ab0b8d 0xcf418f4637857e))) (q (q (w 0x267c06b876691f7 0xd3444989fb0d12 0x10241fe85cf0f5e 0x10223b3c4110f4e) (w 0x1d9c49c49c78b9e 0x1d943cf87a908ea 0x10443d384090b02 0xe54370476793f2)) (q (w 0x1d9e3b384089273 0x12c42f28389126d 0x24de23a868d0dc6 0x14644ee85990c06) (w 0x1d9c1508a490f62 0x29524e7c7a708ea 0x1ec435c89ff9272 0xa8428185190c06)))) (q (q (q (w 0xe02514c7a70812 0x26c1e4838f065a 0x25742a6899f07b6 0x17942e787af069a) (w 0x19cc34485c30b32 0x1ea430188930dc6 0xa8420485810f3e 0x273c3d384750ece)) (q (w 0xedc4e049cf9452 0x1ec251bc7af12ba 0x180c35c87a713fe 0x28da4ffc4090a06) (w 0x1e844ff85230b9e 0x11d43b382a10812 0x172c4e787a30f4e 0x19623d0c7670542))) (q (q (w 0xe3c1c5803d0036 0x267c1c383b90782 0x11d41a6895d0dbe 0xc5c44986890ce6) (w 0x1a7c18b84f314aa 0x140c51486f50f5a 0x10243b2879f0f52 0x170c15047658f4e)) (q (w 0xffc43c47678ece 0x17942a489370aee 0x152c3d884750dc6 0x271c3d7834d12ba) (w 0x19cc3b385990bca 0x11d430188930dc6 0x27e43d087650f4e 0x111c4be47658812))))))))) (q (q (q (q (q (q (q (q (w 0xa84204876509a2 0x152c4e387ae8ecf 0x166430186e30bca 0x134422387670b86) (w 0x1d9e15087650812 0x111c3b389b10f61 0xa843b2840909a2 0x1e7e23784be8ecf)) (q (w 0x1d9426884470ece 0x17ca150c2a10812 0x1b02204c4cd0c32 0x155c18544d1858a) (w 0x8ac308862e8d83 0x18be1f6830a8457 0x1d9629285190301 0x162a2e4c5990b91))) (q (q (w 0x17a2120c5a10482 0x89c2fc47678b36 0x59427847a18446 0x98c127450d8a1a) (w 0x196c36885a68f4f 0x1ea643585a68da3 0x179413883e30da1 0xdb42bb47b18bd6)) (q (w 0xbfc182844e90d7 0x14e029812090f3 0x27f21b6c36d0ee5 0xdb44a3477390d6) (w 0x21ae19984ee86db 0x220a49bc3e907ad 0x16fa4bec4f90686 0x1a0436549c78dae)))) (q (q (q (w 0x273e2cc858c8d97 0x100a4fcc5210b89 0x17fc15549ff877e 0x28de11e82869453) (w 0x93612686330cc5 0x15da319c3f70615 0x13e2521c30b06ea 0xfcc2d84a4d8a32)) (q (w 0x299e13c85c494ab 0x29a614380bd04bd 0x15ca535c3510be9 0x3842324a6d872a) (w 0x17cc30f81b094df 0x1eae23a87aa8c3f 0x7641b383e504d9 0x766088810f0316))) (q (q (w 0x1f3a136c0eb0ed5 0x7cc03d43678536 0xf9605c872680f7 0x289a538c0510281) (w 0xf9245ac475116a 0x1f3c46883e5885e 0xb142f54a73894e 0x29de1a6846694eb)) (q (w 0x144628785111475 0x2512136c0ed04d9 0x9bc2f445fd8bfa 0x8642f94a79858e) (w 0x22745134a7b842e 0x123c185489d857e 0x8640a44a7d8922 0x3c3b54a7f842e))))) (q (q (q (q (w 0x1d22540c7c50026 0x2a02541c4910596 0x1cc1084a818012 0x2a1611a83b280e7) (w 0x83a543c235041d 0x2741274a89845e 0x1b761f886dc9517 0x2a3610889210425)) (q (w 0x252a547c1c90419 0x842548c4410e06 0x5cc27d4a93846a 0x2a5e2a0857a952b) (w 0xf4a54cc0ef0241 0xd3429e43d387d2 0x12cc45e84629537 0x40407e876a917b))) (q (q (w 0x114c1808456953b 0x115e3e28a8088a7 0x24c0cd83451339 0x26760ca81828127) (w 0x251a540c1730419 0x7b402f4a9f86ea 0x1f3202fc1170232 0x243208cc7c90b9e)) (q (w 0x10fc39941ed81c2 0x171a550c28d11ae 0x9723cec5cb0f3a 0x7d429c4aa384ea) (w 0x1a84357856f09e2 0x18b40fe4aa5920a 0x1bae55286ea954f 0x1dfa552c36b0765)))) (q (q (q (w 0x29c0a14aa9818a 0x84c0288a8c9557 0x2abe2a785e6955b 0x17f611485fd144d) (w 0x2ac60a0813f0425 0x2ace06280bf0ef5 0x13e4280819502fd 0x2ade0988730956b)) (q (w 0x1cca550caa10f81 0x2e44938ab9851a 0x231624f88c5018e 0x1cbc493c0bf0e45) (w 0x5ac0b189169577 0x2af6263858882c7 0x163255fc901109d 0x18b40fd4ac18d8e))) (q (q (w 0x189e31381fa9587 0x245e17484d9122d 0x1402562c06703fd 0x289a014c0270052) (w 0x2f44574ac78436 0xe242b84ac98186 0x1400680c89597 0xa9c0af8a36959b)) (q (w 0x28de316860103f6 0x2b3e14380c31555 0x13ea568c1691065 0xb041534ad38a32) (w 0x2d43bd423f847e 0x240c3604ad58162 0x2b5e2a585e68d83 0xe1256cc4c70b15)))))) (q (q (q (q (q (w 0xe642b94adb862e 0x2b7e315820095bb 0x1f02466c1691199 0xe643874ad195a2) (w 0x2b8e165875495c3 0x17b2572c3950705 0x2ba615f8ae7926a 0x188e0d685f50c45)) (q (w 0x212c00780090cbd 0x240a0820c95d7 0x2409f815d001e 0x243b74aed801e) (w 0x2bb2577c7dd001e 0x1dc1074aed82ba 0x12c5164af1837a 0x2bba025c20f041a))) (q (q (w 0x174c12e4a2d8026 0x4c576425d856a 0x2bbe1b8891095db 0x53a579c5790afa) (w 0x50257ac07700f2 0x83410881b500f2 0x241c1924af7845e 0x2bee267850095f3)) (q (w 0x84a57ec5d90f7d 0x3f43bf4aff82ee 0xeca580c7d90202 0x10bc38f4b03860a) (w 0x10bc3984b058ec6 0x11dc3a54b07905a 0x23841c14b098fb2 0x17e434d84ca9617)))) (q (q (q (w 0x2c3e1a68380961b 0x47a588c34d0705 0x2c4e24884c106e6 0x1e403a8077002d) (w 0x2c5e1cb84b6962b 0x2c6623a84830ea5 0x1c6a58dc3970e39 0x259c24c4b1d8b36)) (q (w 0x29c12e4b1f897e 0x131c3e34b21856a 0x2c9618b87c69647 0x2c9e1a783491325) (w 0x84a594c1010241 0xc0424c4b2b80f2 0x2c644844b2d85fe 0x2cbe596896e9213))) (q (q (w 0x2cc62378411097d 0x2cce014817b0421 0x175c2e984d509f5 0xe9c1d6830a966b) (w 0x940158210966f 0x151c2e784d29673 0x171c1a189e089a7 0xc044f149e18b8a)) (q (w 0x278e4f085b107e6 0x62c13583631311 0x179c2f2856d03ae 0xc0458149898ade) (w 0x2cee282856e9607 0xc0417c895f063d 0x128c1a68670967b 0x2cfe364858e8ce3))))) (q (q (q (q (w 0x14e25a0c95f0975 0x69c5a1c9b30d5a 0x26cc3438a76968b 0x2d261d7830a968f) (w 0xf5c0548007064d 0x281e2a58a06864f 0x1eae25388c50f55 0x14e25a5c3430a55)) (q (w 0x55c16a4b4d834e 0x220437b42d385a6 0x108c39342d5898e 0x1d41da48818f9e) (w 0x14ae19f852a969f 0x2d4639184230d25 0x1cca5a9c13f159d 0x20ea5aac41b0846))) (q (q (w 0x2d565aa8741083a 0x2d5e407842f0e5d 0x259c25f833f0c65 0xc5c27946338986) (w 0xc0418283b496b3 0x20725aec4bb16b7 0xa1a5aacb5516ae 0xd5c2364b5784ea)) (q (w 0xcec4e043578916 0x107439d4b5f881e 0x107441c4b61906a 0x1341064b638e7e) (w 0x2d9e1a0803696cb 0x22e25b2cb650421 0x1b025b4c2ff132a 0x172c57985c507e6)))) (q (q (q (w 0x27fc365858e8d83 0x65410846cb877e 0x4ac45a4b6b8332 0x2dbe2928af296db) (w 0xcee207833b0b95 0x2dc620885cb16a9 0x1f2a5b9c5d70ffd 0x25242614b75872a)) (q (w 0x2de605680d496ef 0x258c3de84370db9 0x23143e287bb094a 0x2c405a876a96f7) (w 0x135617884d496fb 0x28e21e9c40b07a5 0x13942af4b7f87ee 0x2b260638ac88abf))) (q (q (w 0x1e225bec0b716f9 0x12844ff47898026 0x1b7e25186de93ff 0x2982334c49d0cd1) (w 0x4f448b4a61867a 0xcee21e833a922f 0x1b421e4c2e70791 0x128c37c46d189be)) (q (w 0x188e09c86228df3 0x2782319c4e30c65 0x5445b749e19202 0x266e0ac899a96df) (w 0x28ea52dc4a514b5 0x126c45a4a3b89ba 0x144626d8510916b 0x26020b1c13702c5))))))) (q (q (q (q (q (q (w 0x126c5b6498189b6 0x1e260ae878896db 0x269a572c49f15c9 0x127c52449a7893e) (w 0x2576251895c9493 0xe125c0c2bd10dd 0x127418b839700ce 0x28b63ee8a2c893b)) (q (w 0xc925c1c5d50f91 0x26fe43984cf137e 0x1bfa5c2c4c709e1 0xedc2364b87872e) (w 0x2e2e17f89109713 0x6025c6c94b0985 0x15e212fc25f000e 0x13525c7c4e309ca))) (q (q (w 0x5c447f4b918b2a 0x2e2c2944b9382f2 0x27860bc89e08a53 0x5025c5c0510095) (w 0x3b40904b95817a 0x23e25ccc077172f 0xfac51a48f9862e 0x20251ac301060a)) (q (w 0x1452019c03300ca 0x135427c4b9b8a5e 0x2e7e28c85c4973b 0x2e865678177027d) (w 0x2e8e05e80c31561 0x1d9a5d2c0ad023d 0x27841434ba7858a 0x218a5d4c2530b56)))) (q (q (q (w 0x21725d5c8550a0a 0x2ac25d6c8510a0a 0x4c3494baf8026 0x2ec64278009001e) (w 0x48257ccaf90a01 0x2ed603b8bb38206 0x2ede40f89ff101d 0x166c40d4bb99072)) (q (w 0x2ef618b88549777 0x8322d6c5ad0b2d 0xd1401c4bbf836e 0x2f061df8588868b) (w 0x2b725e1c4911291 0xe644a24bc58a0a 0x213c2cd884a978f 0x1a4c2cd8aea9793))) (q (q (w 0x2f24004800f0026 0x3c009814495d7 0x4fa5e4c4e10012 0xfb42d84bcb8026) (w 0x2f3e1cc871a979b 0x2f463b1847d1059 0x2f4e3b0847d1055 0x1145eac1d114c5)) (q (w 0xfb413e4bd78272 0x166c3e743ef87de 0x220644087bc97b3 0x25123cec3f70f39) (w 0xad22f8c9430be2 0x198a5edc2cd04a2 0x175c26a4bdd8f42 0xcfc19e85ca97bf))))) (q (q (q (q (w 0x96412885b0867b 0x3de07b8bda97c3 0x2f6e12b80a50569 0xa1a294c52915e5) (w 0x26e43b34be382f2 0x2f9618b84f49373 0x171452aca550b95 0x144420f85be97cf)) (q (w 0x1bac2f3441f9476 0x1bae2a5859b0a0a 0x2fa6061817915f1 0x1cb439b8949081d) (w 0xc2c19b846b0e5e 0x231439b848b0912 0x2fae25289650e5a 0x2fac5f6c4c31189))) (q (q (w 0x1cdc4b2848b1292 0x1294397872d118a 0xff40628aba97d7 0x2f406187229577) (w 0x3c004869697df 0x5025f8c8430026 0x22aa5f9c0130012 0x28c428b4bf58a32)) (q (w 0x2fde26388249463 0x27125fcc34d103d 0xeca4a7c00b129e 0x11dc3bd49c586de) (w 0x1dfa5fdc68b0efe 0x2ff600780130012 0x2ffe09481250df9 0x1e62587c4a3161d)))) (q (q (q (w 0x2c443e447998946 0x300600780169623 0x19725fec83117f9 0x20fc00780130012) (w 0x301611e89cc9807 0x215a561cac30bd9 0xb82603c7cf02d2 0x9141414c09843a)) (q (w 0x171c31985ca9817 0x2322607c44b181b 0x21401b4c118b32 0x138c2e140378682) (w 0xd34428408589ce 0x139e1c28383062e 0x225c3e4816910a1 0x1fac4ca4c1383fe))) (q (q (w 0x10ec40987510922 0x305e5b28ace982b 0x1bea60cc075150d 0x28a42334c1b8732) (w 0x166c2d284089453 0x307623f865a8813 0x22ba500c2c71401 0x308605a8c1f81da)) (q (w 0x12f260fcc1f0241 0x1b4a25ec46f0822 0xfc0d84c238f42 0x289c25689428363) (w 0x2514371864b057e 0xe544a24c258d72 0x30a630186b9184f 0x30ae240847f0cc5)))))) (q (q (q (q (q (w 0x308e1378c230b4d 0x7fa616ca010bcd 0x26aa0d8c1fb0362 0x120460e49ab8856) (w 0x30be2c08a68983b 0x179c2cd85a51619 0x7f400d816e961b 0x24146134c3183f6)) (q (w 0xf22613c2e10ca2 0x16e42f34c338136 0x187461845b98ade 0xf7449d4c318be6) (w 0x1d4090445d88ba 0x30d60e0820e9277 0x241c28080290649 0x241e35785388053))) (q (q (w 0x180c37189c31309 0xa544d585f91856 0x25824e1c6030d1a 0x1dc5d04c3781da) (w 0x30ee22585c69873 0x155261ec39510fd 0x79457945558c26 0x152c5a14613913e)) (q (w 0x1c2c1d8857a9687 0x2cda620c549187f 0x130c621c4bf091e 0x311e5098995188b) (w 0x1cba624c22915b9 0x1c2c457812d0162 0x312e03a807900ee 0x1cba626c051115d)))) (q (q (q (w 0x2c44574c4f816a 0x1e4629c07718a3 0x67410a820e98ab 0x180a62bcae914be) (w 0x30442f44c599182 0x203c23a89fb18b7 0x233c146872f181e 0x313262ec7bd0fd6)) (q (w 0x3136052820f1672 0x22bc09580ed0ea1 0x1cbc60780b5101e 0x48405288cf051a) (w 0x31643718c5d1896 0x203415f87bd0fd6 0x14cc2334c598ba2 0x30843a84c5d8bd6))) (q (q (w 0x29409681270e5e 0x1f52610cc4b0242 0x315462b4c5998b2 0xa343978c0f118a) (w 0x206c12387eb119e 0x313c4574c578f7a 0x57c1098051051a 0x48406b80a50c6a)) (q (w 0x206c1238c571896 0x1f543de82bf18b2 0x2816502895e9897 0x2a32627cc550241) (w 0x232c6274c558056 0x2cdc2614c4f816a 0x2676013899c98af 0x17ca62cc47714dd))))) (q (q (q (q (w 0x314c0904c5f8c3a 0x290652089ea98a7 0x307e05880b5183d 0x22ba626cc4d0241) (w 0x307c629807701d6 0xfd408f4c1f816a 0x13042218b36823f 0x91c3204c53897e)) (q (w 0x318e23b887c98c3 0x1b042e583f31335 0x2064471889f173e 0xfce40a87eb1026) (w 0x145a4cdc21d14bd 0x203427889fb066a 0x16d42c085d1099a 0x319e123828298cb))) (q (q (w 0x18643548c651036 0x85c1448a7b0bf2 0x1dd44088a5f0432 0x1a7c2f6863902d2) (w 0x38c3204c658dea 0x26942f7880d048a 0x67c030806b0be6 0x7fc1458289034a)) (q (w 0x1dd440887e903f6 0x17b43168169057e 0x31a6095875105be 0x31a452f821d18c9) (w 0x17ba632c8150a5a 0x91453d803d00d6 0x2ba411f82ab0402 0x319440b81a703f6)))) (q (q (q (w 0xafc3ba88110fd2 0x17b4300862d02d2 0xcbc28b4c65902a 0xfca634c4f109ea) (w 0x297c635c215043a 0x155c1d489f698db 0x238c2e5844518df 0x13a43f588131032)) (q (w 0x12c423a804098e3 0x2e6c208866b065e 0x154c2a885cb0bf2 0xe542b985710a06) (w 0x2044145828918e2 0x19cc27485b50eea 0x180c35c88930d22 0x4c43978c6b0a5a))) (q (q (w 0x13a463681330e16 0xa040fd4c6b98ca 0x31b657485ed0c5a 0x227c26585491699) (w 0x87453d88190c32 0x8fc1238c6d042a 0x31ac40b81a715d2 0x17b44d986010d5a)) (q (w 0x319427487751022 0x1f54462880f119e 0x312e62587a30f7a 0x15ec48183750615) (w 0xa34607872e9207 0xddc049857e98cb 0x13044a5844b06ea 0x206438583b10986)))))))) (q (q (q (q (q (q (q (w 0x204c10a821d0436 0x319446740938fd6 0x312e3de87eb1896 0x2b9a632c4750bd1) (w 0x17444604ae7834e 0x31b64a588b898d7 0x130426184911295 0x31ce2ea88c098e3)) (q (w 0x524264859d0b15 0x67c0fd459d8d32 0x31de1d884c098eb 0x1cba63cc3f11205) (w 0x312c14d8c7b816e 0x307453f4c7d903a 0x320605b8c4a98ff 0x22b43974c838e5e))) (q (q (w 0x234c62e82aa990b 0x192c326863f0d0a 0x1c2c11a857a990f 0x20641c483970a92) (w 0x234c4d384b50bd6 0x322632986910c9a 0x10c630b86830861 0x185e15f821d184d)) (q (w 0x15ec2be855b0cc9 0x19941d48b488ccb 0x2e8403b8c348ccb 0x32245138215017a) (w 0x1f5415f88c50fd6 0x312c2e8880d08ea 0x10443a34683901e 0x8bc11987ab11b6)))) (q (q (q (w 0x165a5a4c7d5042a 0x16ac14283d387a6 0x83c0da88db11aa 0x2d2460b8b6f11ab) (w 0x1b5405e8ba100ee 0x11d431b87eb0d06 0x203c62585d1101a 0x1a0e3ea8c7d118a)) (q (w 0x1ad45a4c1a7054d 0xf8c368814704d2 0x234c2f585e906ca 0x192c32683310c7e) (w 0xafc17088b50f56 0x94c4e6414788ea 0x15f42ac852511b6 0x29e43d442698af6))) (q (q (w 0x1a3c1ec88d30bd2 0xea41d784b50616 0x8f449a43a98712 0x17ac4e681a70dda) (w 0x9a42a48525102e 0x1c2c1d4857b0afa 0x85410d8219042e 0x18dc34187a3028e)) (q (w 0x1fa42e8880d08ea 0x1fac3ba88131022 0x1f5415f880f118a 0x312c2c08c7d0b6a) (w 0x231452f41478ac6 0xa9c04c87a684d3 0x4c463d43a98556 0x312c40781470d07))))) (q (q (q (q (w 0x83c0da88da828f 0x305c5d08b1502e2 0x8541148ba9017a 0x23143f58c89144e) (w 0x51c40c87d5057e 0x31f42e8880d08ea 0x22d2347c80f1896 0x1a3c3d1821d072a)) (q (w 0x203c3ea85d1101a 0x203c34181471032 0x23144fa41479896 0x23ca341c7d5057e) (w 0x3074353468f93ca 0xb542788c69065e 0x2a9426946b5898e 0x306444f857b14b2))) (q (q (w 0x2e823d3c1b70ab2 0x236c05e8af5186a 0x1a0c3d38c1702e2 0x1e9e6258c7d0fd6) (w 0x1a7c347818b0d69 0x297c30186f50dc6 0x1a0c60b83f302be 0x1fa42b187a7102e)) (q (w 0x203c46287eb1022 0x31f42da87d5057e 0x1e8c0a3881b1896 0x231464482e08d07) (w 0x203423a87d5057e 0x288a35ac80f0baa 0x85460b89e10b32 0x175440684750d6a)))) (q (q (q (w 0xafc40788c50fd6 0x1e8c6258c7d0faa 0x180c61246b58d06 0x205c3ea880f118a) (w 0x1e9e34188190d6a 0x2d0a3d4c179182d 0x5e40ce8815098e 0x1c2c03a8211041e)) (q (w 0x205c3d382150452 0x1e8c34188190d6a 0x51c40d88c51896 0x1a0e23a89a6828f) (w 0xfcc2748c0515cd 0x2064134821516de 0x312c63e82bf118a 0x1a3a134c81703e6))) (q (q (w 0x11d415f86030dc6 0x231440785d5101a 0x9a4347c7d518fa 0x205c30b81470faa) (w 0x203c3ea81470d1e 0x51c0988c82828f 0x131c2c74147901e 0x185e5b28a8e84d3)) (q (w 0x1c2a347c02d0649 0x18fc1d446b580ce 0x69c170864b0532 0x146c1d7857c8f4f) (w 0x146e10e886e875f 0x14f23d5c5051115 0x222e26389b30d5a 0x23ce2fc86a918d1)))))) (q (q (q (q (q (w 0x1fac05e8c391899 0x1f5452f82151896 0x289c10a87a8926b 0x2796639893493c3) (w 0x27d6277832d0b7d 0xd4c2a7898108ba 0x179c1ee809d0486 0x1b6c55e8ad90ece)) (q (w 0x1a7435586c511a6 0x131c325864d0c9e 0xa6c627872e88bb 0x193e3d18935103a) (w 0x69c0fa840909e1 0x140c2f3859b0752 0xec42bd857d0a92 0x85c34f88190e16))) (q (q (w 0x85410e821b0432 0x297c37a86e30c02 0x204440a86030bda 0x51c625827f0eea) (w 0x102640e87d5057e 0x2b2410d89610e15 0x244c030891d0d3b 0x35c3ea82bf1896)) (q (w 0x85410d8c3e8d57 0x20442a4854f0f4e 0xafc0a38c4b04fe 0x2c345a647a78faa) (w 0x86410b86af0dc6 0xaac44e86430c7e 0x1e9c35581a7057e 0x205c0d3851b1032)))) (q (q (q (w 0x1dd440885810b9e 0x13a440e87d5057e 0x179a204c64f0812 0x1b8c10a821b1882) (w 0x266c40c860314be 0xafc0a384091776 0x1026327881d0faa 0x31cc204463f98d6)) (q (w 0x27cc48184c28c87 0x85438583b10982 0x1bac5138ac71032 0x20443f484c708ba) (w 0xafc3f587751026 0x1a743138a2688bb 0x30c4658af902be 0x117440a81a709aa))) (q (q (w 0x206c5dd8643102e 0x207432784090c7e 0x102662587d5028e 0x1f540a3809314bd) (w 0x31cc4f287a30812 0x189e2a5881888bb 0x312c48980771591 0x1c2c11489448c7f)) (q (w 0x252c1d283a71032 0x1d4463884bf0712 0x321c482846f08fa 0xafc3f588130ca2) (w 0x5c403b88d48c87 0x1b5405e8c171742 0x190c51389e1042a 0x51c3f585db0c7e))))) (q (q (q (q (w 0x205c62584090faa 0x227231fc80d08ba 0x1e8c0d380930d56 0x10240a387d50c7e) (w 0x179a31fc45d102e 0x252c2cc86310c4e 0x13c428185cb0b8a 0x57c37a86e30d3e)) (q (w 0x205460b84c70c06 0x19bc51389e1042a 0x204c3d185d11036 0x1f5415f81470fd6) (w 0x117440b8c4b0812 0x15245a246278c7e 0xec41f9857b098e 0x85410e870b1032))) (q (q (w 0x206c3378a27158e 0x205c20487d5028e 0x18fc31385d108ba 0xf541ab43f39182) (w 0x1fac409894b0882 0x18c60818ac88c4f 0x1d4107463f9896 0x1fac6064643833a)) (q (w 0x189c5d0464f828e 0x18fc32780bd0fd6 0x10240a383f30ba2 0x258435a43f39896) (w 0x227448e80d71592 0xfcc3d181a70126 0xafc204845d102e 0x24e0a38c4b0faa)))) (q (q (q (w 0x29a21f9c34d1265 0x252c25f440982e2 0x252a313c3a708bb 0x189c260463f874e) (w 0x193e096872e8c4f 0x31c2328c29b0e5d 0x3212337c48f12be 0x312c049827f025a)) (q (w 0x1c2c62986508d3b 0x1fac409881d0d3a 0x193c385469d828e 0x1fac40986270896) (w 0x51c049869d097e 0x1aae3b3881a8d3b 0x1d442478b3718e1 0x1cbc09681230e16))) (q (q (w 0x31f43f58813181e 0x24e04981470d3a 0x15e20a3c3ad114d 0xa3c3a4469d8d82) (w 0x1b061df891e8d6b 0x20b2375c9fb0f7d 0xc3427f47a788ea 0x232e5128860913b)) (q (w 0x17aa46ac9a710c1 0xa2453f865b06ca 0xb8c17384069207 0x7e410882a0923b) (w 0x7e610a806102be 0x191a499c21516dd 0x278634f8935862e 0x227a4f2c5991415))))))) (q (q (q (q (q (q (w 0x1c620f3c1ef03ce 0x13fa505c397072a 0xfdc5f04a258a42 0x29e65bf85c694b3) (w 0x2a3e382828d0df9 0x83a511c4751445 0x2af60d98aa5845a 0xd9e49183670e4d)) (q (w 0x2fca44ec15f1139 0xb52586c15d001e 0x1c6a5a2c169062e 0xa3c3824b4d80ce) (w 0xb8410d8b7f8e3a 0x1542a1835a9753 0x150e10e89a286b7 0x26e24d1c4750e19))) (q (q (w 0x26c2f74bf38596 0x1a41be846708c6 0x5d4534437d80d6 0x137c26d85be82eb) (w 0x17a41b28a32980b 0xbac27c4a338bca 0xd7c2334c2585e2 0x11cc4d9887d0d0e)) (q (w 0x30e65008c2a984f 0x300600480131801 0x2ad2492c92510b9 0x30fe178800b05d6) (w 0x171a620c3330da1 0x182c0734c4d97c2 0x39e04d80038006 0x182e09581330dfd)))) (q (q (q (w 0x2d624e9c31713a5 0x21a408b4b5982d2 0x1ad635a8762989f 0x115e22b828f1761) (w 0x3c00480130d15 0x2e060958b8098d7 0x163a639c1a71535 0x22fa63dc247077e)) (q (w 0x31f63c788451002 0x2bca011c1930045 0x209a0c9c57903de 0x16ac5cf457988ea) (w 0x321607285f49907 0x3212643c30d1569 0xeec32c40e381c6 0x2e160b48b84990b))) (q (q (w 0x32263f381a710b9 0x21743b181ed1059 0x69c42c4c8b8fce 0x1b8c4a14c8d8fc6) (w 0x3246098873c991f 0x1bf2649c42f0fcd 0x12d41cb871d085e 0x1c4c6004c958966)) (q (w 0x1c7c09786fe8e27 0x324c3944bff97fe 0x324e24187629803 0x1ce264bc4751929) (w 0x11d43984c99883a 0x1bbc4d1812f1937 0x1bbe2538b551416 0x327639e81250ebd))))) (q (q (q (q (w 0x1aac40e4c9f9492 0x46c1fc80ae8d57 0x2c1c58b40af822a 0x2c5e64a8c971346) (w 0x1c6a64ac39510bd 0x54c0ba4c97872e 0x328627184f882eb 0x2c2e34683971615)) (q (w 0x3c0ae80091795 0x2c2658487d69797 0x260a651c51d15e5 0x2b72206c02d081a) (w 0x29a2444c21f1112 0x2b5a12fc9cd04be 0x214c42a88510b36 0x32961d1894495af))) (q (q (w 0x31aa653c54b1375 0x120c5c34c6b8eb2 0x1cf420e88189953 0x32b64a188289957) (w 0x205a657c1ed058a 0x1bbc43f4cb196c2 0x10743ea46ef9416 0x10743a84cb38e52)) (q (w 0x30c5a94cb58e3e 0x2eca65cc0bd196f 0x5f45674cbb80da 0x1b4029417d96a6) (w 0x2b3e2cd887a80a7 0xe264fcc9f1309 0x32f6045808f0682 0xd1265fc0670e39)))) (q (q (q (w 0x8401b419b8336 0xde05c8aba8043 0x2cf21a2c0b717dd 0x445644b3d8606) (w 0x2b6e2528ada97df 0x1c0a62cc49b18b1 0xbe45b44703860e 0x127e24f89aa96d3)) (q (w 0x2e6a47fcb8f11fd 0xfa451a49ab89b6 0x298e09c8a62946b 0x15525cdc13917a9) (w 0x1284273455589ba 0x19960ac866489cf 0x278a5a2c4a51689 0x2e3c34e49e39202))) (q (q (w 0xdf6251837c8d3b 0x2da2381c2fb0e05 0x128c53b4b698606 0x128625086ca94ef) (w 0x1992365cb8f18f1 0x126c5114665846e 0x288e1cb83828937 0x2e525eac39715b5)) (q (w 0x7945864b958186 0x31e62a58834961b 0x28ae34386c71455 0x330656e866d15b5) (w 0x1282661cc370efd 0x27cc22a4cc5898e 0x11f43a54cc78986 0xfa42364cc98fae)))))) (q (q (q (q (q (w 0x3336027846c9997 0x33460818ccf8242 0x47e247811f097d 0x334e25f844313d5) (w 0x10144ff83171049 0x335e1c48ada99ab 0x32fc66cc39915b5 0x330266dc71d10ae)) (q (w 0x1f7c28280670732 0x1f543f387e30e0e 0x247648e87e89983 0x209266ec13f15f1) (w 0x1f6266fc75b01c2 0x1cf23eac7d50836 0x108c39c4ce18846 0xb1456b4ce3902a))) (q (q (w 0x5e447b87a895af 0x14a629488fe99cb 0x2d9e2618b6701a9 0x2bcc29481950c2d) (w 0xbac17e89e899cf 0x1f7c56b875a99d3 0xf9c2d088be95af 0xb1453a85e706a6)) (q (w 0x29d60d38a36917f 0x165a582cb050ea9 0x6741554ceb847a 0x54c2044ced841e) (w 0x262651d89888813 0xc2a677c47d174d 0x1754244848b167a 0x274e26389d299e3)))) (q (q (q (w 0x236c5d8841b17f9 0x206420d883697fb 0x1f543f34cf390c2 0xbe41778ce899eb) (w 0x33de0b88b6499d3 0x2b6a61ac06f1869 0xa6c3914cf9872a 0x1ce4567873e99f7)) (q (w 0x129c5aa829b0e7a 0x33f603b8b28959f 0x1ca267fc1331629 0x1b43774d018262) (w 0x327a377c4a716aa 0x2d543778b971632 0x33ea377c5d1094e 0x31c56786ef017a))) (q (q (w 0x29fc43746ef816e 0x26146158c1d1402 0x327e5008662959f 0x198267dc0bb0125) (w 0x3bc3454d03986e 0x1c8a682c10101fa 0x2dc38f4d07816e 0x3426098812b01da)) (q (w 0x2d4a685c0a51a0d 0x4c46834ce999d2 0x33b63008cec9a0f 0x8742eb8c2910b9) (w 0x1ed2614c7b510c2 0x30a43f388611336 0x2f434947b58dde 0x1ed630d87b49853))))) (q (q (q (q (w 0x2182686c5d91059 0x3434301868d0d06 0x98c5ee4d0d8dde 0x309c320839f07b6) (w 0x3846318c59130a 0x1a2415e84771702 0x2c45aa4bdd9126 0x1a4c43084a7187a)) (q (w 0x1a4c06086ef0f6a 0x404060c6ef0f6a 0x2f7407687628f6b 0x21344048797105a) (w 0x3043da81030fce 0x1d8a3dac6ef10c2 0x20243cb8bdd01d6 0x218441687e7109a))) (q (q (w 0x343406087b50d26 0x1ed434980ff0dde 0x1a4a060c0c10dde 0x1a4a3dac0fd0202) (w 0x1c7405e8bdd986e 0x30409581330ec6 0x2dc5aa40c18dde 0x309e1fd811c8ddf)) (q (w 0x129c05b8b55136d 0x316614d8730936f 0x26de06380b7136e 0x162c1e283650499) (w 0x2eec1638a2b1376 0x1bd436489b30d56 0x20443f486030dc6 0x1bc543424d9036)))) (q (q (q (w 0x1d4c4848bf280df 0x131c126887c8d57 0x205440d881708ea 0x27ec20d84250856) (w 0x9a61df8268849b 0x16fc14c850b159d 0x1bd436d859b052a 0x27fc5de84049457)) (q (w 0x2ef606380929777 0x2ef25f9c23319ed 0x76c4c04bbd8836 0x297c14a85bf0bce) (w 0x1b5c23f859b057e 0x26141b186030dc6 0x20943bc87ed10fe 0x24c20d882b0fae))) (q (q (w 0x8cc0b8820c8ef3 0x26e42158c7e8fdb 0xafc5158a5f052a 0x1dd4515881a98ff) (w 0x2476201891d102a 0x166c40287931385 0x20143c98ace9387 0x16fc37985e69457)) (q (w 0x2b3e2ec89b68de7 0x1cfc395872118fd 0xedc063891c98ff 0x224c34082a108da) (w 0x11bc30186d7180a 0xca4515491d930a 0x16fc1b682990b36 0xa543b9850309c6)))))))))) (q (q (q (q (w 0x21fc6028389123a 0x175430186d70182 0x31fa48ec2a1136e 0x2ec600886d0e6a) (w 0x247420d842f0126 0x21b656784a70542 0x15dc61585491859 0x4ec281833305d2)) (q (w 0x247c2df8a650532 0x1bd436486e30b36 0x180c36b8c050712 0x1bcc0e689c2923b) (w 0x297c10a829919ce 0xedc48e87e5057e 0x261423786e308da 0x1b5c602887f0712))) (q (q (w 0x68c2fc46f38c06 0x1e4c42d8c2b0a76 0x166c19487e5100a 0x16fc1b682990bba) (w 0xd1c3b9850309c6 0xe2414a8c050de6 0x261443f86d70d5a 0x21b42ea86031366)) (q (w 0xdb606089b7159e 0x17441b68acf1779 0x1bce080836d936e 0x93441580f30d55) (w 0x33a2079c29f094e 0x9fc37980f301fa 0x1de2079c36d094e 0x2ef406380f313f6)))) (q (q (w 0x26d434540f381e6 0x93608180ff01e2 0x3cc126841b0c61 0x17544db40f386da) (w 0x17444db40f381e6 0xfc44e040f381e6 0x4cc09886fc849b 0x341c05b896106db)) (w 0x1aae0798631817a 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,163425615864559321056148537350),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(16,114910240563337),(17,126455515504777),(20,1040455773099180175),(25,82209907429036953385967623),(27,14429536280),(32,827043686533885362014318592070),(37,7158129430352400441490),(41,13624287371),(47,66498447057536491931697290),(55,1085463728873414795),(57,792729752825897095),(61,648596970684858415),(66,16711983320),(73,14362820694),(80,66498742345067553988214924),(84,8929206035155875692742),(87,56826155056903920744022156),(96,74962256289190918019096670),(111,16617195862012035563948715911860674566),(113,122407096840672632358789126),(115,205517995937372217347250667526),(121,614087779472288337382238568480),(123,6899906541816393212043),(125,3121499),(140,100063209406518),(143,1013427026764472460),(154,80273610948643),(159,873790146729820294),(160,873792345753075846),(161,873796743799586950),(162,124804368777350),(163,123708548259985),(164,14905419600110310195234),(165,873791246241448070),(166,873793445264703622),(167,873797843311214726),(174,107214464712872),(177,2089335797133173826439968242941962),(182,10846928735012546469894),(183,10847144912192706764806),(186,1089998115900416169),(190,1040438178832597130),(191,819750800968704134),(192,1035923583082487942),(193,1035927981128999046),(194,1035927981531652230),(196,7302553858654636807934968194465862),(201,1085496168627544240),(205,128103306305670),(212,2170465435547780508135207559380998),(214,10994520702001000833034),(215,2150183021712667094620374800023562),(216,747805852612901954708832616486),(225,837765199746654346),(226,1053944579064430763),(227,1053937981860438154),(228,1053944578930204810),(229,1053944579064422538),(236,25942769225122153660684405521167819130019365756954),(243,1121528813870096557),(246,11585037213481465929757),(252,51680335159311),(277,2271877479334687806636249575604240),(287,1414162722278776874),(288,1666395090622799925),(294,69521389057112789134934210),(295,282280554095039643588122443794),(301,837769598330101906),(302,56826413423925238221193362),(303,73148498426729119549341864),(308,111829881547431942942285874),(310,819741454247182390),(315,8117522241875204046988),(336,11677712430),(342,423370803921633306),(361,12685099164),(362,4243233078744483151910),(379,14794739153262386675778),(399,1085496168560591049),(400,8929264583050610270409),(402,117661167575174),(403,599232500292505206097327055048),(412,8560329705974532849858),(413,136903627784393),(414,16711819465),(418,12282052632),(425,1630361895557636173),(427,8302021236950171861131),(428,128657491853515),(429,15906463915),(435,16644489368),(438,83572548182049),(446,7890714018136336801451453955981327),(468,6368958896100940945218756199923752),(471,1085494517279621265),(483,12470404365078758055954),(484,282280555275775397087943393298),(487,1094495120471548102),(488,1089990970954121427),(489,9003105606939157668018),(490,1089988771796639890),(491,1089990970819895442),(498,7932919673354252394550),(503,959382731724595378),(505,13355929156955450859567),(516,1089973376687399081),(518,1777863),(522,122408203798455938494070850),(527,511804786775567017320404041085301027045410),(536,2434136767347830231678982132613144),(538,9187505488733838868674),(546,9187505488733100589209),(550,136905372786904),(553,1117015867454570648),(555,1116992775227015336),(558,9187505493132220924098),(586,123160135155868),(587,123709823754385),(589,63778184716348),(590,12322888965331752443921),(591,1585333595798052896),(592,4243192539750364536882),(596,1657391190909780009),(606,123709017530457),(612,194620672491619),(613,194621209362531),(614,194621209395299),(616,940939013525358918276846411805),(617,1062978720112394410),(618,16242262243),(627,100953940049925980071526414),(629,208914994790459),(646,13208413748962376736809),(648,299615645683329272013247643682),(649,931039717331005828323848421448),(650,13282196222757367775272),(651,13282196226605859799080),(653,508958438966288416),(655,136904701575369),(659,1080992019110232232),(660,74962293200719305290121384),(661,1117024664621293736),(663,13318999609771288756258),(673,1657386792527863855),(682,277331515939561726010775109666),(686,131957302050988),(687,130307833176236),(688,131957301805228),(700,1053962166686457949),(718,549957784193497929607120731413282958934050),(721,7707615265032985990425249738883106),(723,13724918087124272185396),(726,8966135550450710519986),(727,136355885498580),(728,134706416484532),(729,136355885252788),(732,114861530212025706394124336),(740,136904768684149),(742,1121530463204941977),(758,3539038),(759,14351864145614343323654),(760,4169446096401391386672),(761,14315123789751604543522),(762,14942159955973048975366),(763,15089733908562725388294),(764,15089887040847405711394),(765,3449143),(766,4169446089802912104465),(767,2842939),(768,3547451),(769,3383390),(770,3514641),(771,3547409),(772,3186971),(773,85771571437601),(774,3514653),(775,3547421),(776,14499591230488700059682),(777,75264524655624065786445995),(778,14794739135668052885538),(779,8633913992795529773222),(780,3187043),(781,11745312907),(782,3186983),(783,2150183023526277184971203076702218),(785,163425616307353245215308726278),(786,3350827),(787,9187505493132220842129),(789,2482270),(790,3547439),(791,9039931532844889342146),(792,824243403197521953),(793,1103510016911671490),(794,2213875031463086571546),(795,616566985867583821208428699680),(796,3547447),(797,74957828277907669257617432),(798,3350841),(799,75264044999737504878313617),(800,423371354281492506),(801,96768768483371),(802,3416379),(803,13208332681418425950255),(804,80273610948709),(807,963853888912629777),(808,117657945710678),(810,3547457),(811,14647165200672710262850),(812,2028448957264014187361744988487686),(813,14942313105852063088706),(814,1035908187906162790),(815,1089951383434608754),(816,1080944184179867760),(817,15052993570294320398402),(818,9187564032778806075537),(819,454634856505791657618867499522093308493890),(820,1585320400987529296),(822,3023183),(823,75264524628598619060584605),(824,58829979648014),(825,3514703),(826,3187027),(829,3023191),(830,3449175),(832,3514711),(833,1585329197751689248),(834,3383643),(835,3416411),(836,3514715),(837,702641815480746012),(839,14362935495),(840,3514721),(841,1116972981198831736),(843,1053922586415644778),(846,9187564043773922377900),(847,3449191),(848,3481959),(849,123709353738286),(853,614087779472378416523222196318),(854,3416427),(855,3481963),(857,132505110683753),(858,136351656935452),(859,125903880405126),(862,16644595767),(863,1657386792527921249),(864,13651135613328006242354),(866,3383667),(867,3416435),(868,3449203),(869,8892326058356624605360),(872,297140974714950986839901093940),(874,15705358563),(876,111838699131638170830815314),(877,3449209),(878,68917073748282960992862402),(879,12322906983029065572432),(880,1657386792460812368),(882,14056927944257194131544),(883,423371354281426970),(885,8043600124601765904416),(887,1117015867252990041),(888,8486484158686758821927),(890,3440734),(891,3473502),(892,517970588104065111),(893,508965588073840688),(896,1414180314733232157),(897,8892389116998885998797),(905,810742502202146832),(913,684627416971264024),(930,8892357587952868188354),(931,136905506881717),(946,9187564044322335940742),(947,1711434386572542012),(949,819735405792378934),(951,837749804301860922),(955,7896048721899956518998),(957,981864992377716826),(959,1008886590141939808),(961,614091105900292577526392914120),(962,522479686430556254),(964,1026919683100868776),(966,2842718),(968,15101198429),(970,119858445148206),(972,1558304301049856026),(974,616568195199875894981376540872),(975,15101263965),(976,15089945614031377539106),(979,1117012562409168989),(980,1040438178832842927),(981,4464621029226762076208),(984,63140763971218915807341201539184787522),(986,1116995522328051832),(1002,8265105217604838694970),(1014,1085468127255675049),(1074,95667176218673),(1075,12322934004627232448586),(1076,1026942225639678146),(1077,13208332681419164295238),(1079,51681073430560),(1080,3088705),(1081,1094503917638443206),(1082,3383599),(1083,13872496542763753201752),(1084,1117015867454570701),(1085,4464634545523806421080),(1086,436900847076114464),(1087,436900846807679008),(1088,9150548930945954291766),(1089,74962256293719262832951494),(1090,1026940026280878283),(1091,13651108582383788974135),(1092,508963938806128657),(1093,4243233078744483184682),(1094,1058448728514674830),(1095,11142297321521979711530),(1096,8855419025868775497821),(1097,3506270),(1098,1080949679992578107),(1099,11142315338119512449038),(1100,13577348635933522133040),(1101,109962371203209),(1102,127558851551271),(1103,1121528814205984944),(1104,1044962122311065775),(1105,136904768675993),(1106,136904768757913),(1107,123709018415257),(1108,3121505),(1109,8560329705972183711912),(1110,10268360758),(1111,963850593868234838),(1112,6715272446999947296814),(1113,29319919527920163138961440),(1114,3579078221850168655904),(1115,3481935),(1116,132506252411081),(1117,837755852756664378),(1118,240188780772735502628699062304),(1119,284382826316084952122706882718765975769634922863804445),(1120,14631485535),(1121,3481903),(1122,1835103),(1123,64080595611984007657504902),(1124,16712106073),(1125,9150521906047507890285),(1126,3800452647788931833870),(1127,136353804632150),(1128,9150593984536427307062),(1129,3416445),(1130,106394622792077815088644128),(1131,136354475720800),(1132,2892079),(1133,963869287847886934),(1134,14315123807345938333762),(1135,102814740168794),(1136,3383631),(1137,9187528005075795230806),(1138,1044962120432017583),(1139,1040432130981970062),(1140,8486484121853924925523),(1141,8929260079443331440723),(1142,51680267993117),(1143,1035930179346415677),(1144,1089973374874959933),(1145,487304290122605574901487157182466651111458),(1146,128653330300989),(1147,15503745190),(1148,13208413754460270682150),(1149,1085496168560664777),(1150,8634085096041432768608),(1151,9150670557827942449320),(1152,2040037),(1153,4237277715955412646778460564580685961717211170),(1154,3481969),(1155,1914089222441812010),(1156,123159933321309),(1157,131957301846188),(1158,11585037195888474431514),(1159,75264118786712700272050370),(1160,130307833036972),(1161,1163291),(1162,136354072559711),(1163,29922832695026112912244742),(1164,132506990542897),(1165,11142315338119445266446),(1167,1666398390298755122),(1168,1053944579265749130),(1169,16644243511),(1170,9150639005139001606187),(1171,968357492030488600),(1172,8892393616199057277072),(1173,1400971),(1174,103915594293390),(1175,96218677321870),(1176,11585073225236054728730),(1177,1121528814071259185),(1178,13208332681419566800943),(1179,1089990971155439762),(1180,1657386792460812385),(1181,11745312913),(1182,13208918158718316372038),(1183,131953073455153),(1184,131951059410991),(1185,1711429987989159996),(1186,1657386792460615728),(1187,74962293209726508034818248),(1188,8412728726839155589314),(1189,9187505493132019597506),(1190,123709823754443),(1191,68916926151810173283926151),(1192,8412728729038447247554),(1193,16711876713),(1194,129204361674891),(1195,1914089222441615402),(1196,981864992377716831),(1197,15369715807),(1198,58830046847058),(1199,8892357587952331268290),(1200,10335953035),(1201,119858982019126),(1202,119856968753176),(1203,15101264077),(1204,1117016417008984216),(1205,15369683039),(1206,963850593868234847),(1207,15101296841),(1208,14362894431),(1209,68917073748282960791535711),(1210,128657222615135),(1211,117657408626704),(1212,117659421892654),(1213,131955757547615),(1214,74962256293719262833090758),(1215,221199),(1216,2454431560583041301546289728946210),(1217,119311374540934),(1218,436900847076180000),(1219,423388948615282714),(1220,34714767381635269648369680022214137009249253130274),(1221,53332421525578),(1222,247615514018863101733507317766),(1223,1630365194696540234),(1224,1121528813870252208),(1225,2028466291749516060052333485178886),(1226,8412728726838417309849),(1227,132505110650929),(1228,8892384613399460028624),(1229,508958438899179552),(1230,1049465169229701263),(1231,1558298803491651610),(1232,8117544776366216650892),(1233,981863890114289680),(1234,14698127502),(1235,1585329197751697440),(1236,1085494518957400233),(1237,297137347494716228791800496162),(1238,995348850271780896),(1239,1035928531555983534),(1240,136905372664009),(1241,3407966),(1242,436900846807285789),(1244,544998783139414076),(1245,63778922938460),(1246,226507180834876),(1247,8966176093294126874824),(1248,8486475169637500256450),(1250,1008927826593251472),(1251,1855549574715605080),(1252,136905574064343),(1253,1121520017039089872),(1254,1035928531555958952),(1255,1666466560019677234),(1256,130307229155533),(1257,108203325485551235583762519),(1258,136904701575337),(1259,13208990271837423026246),(1260,8560329705974331408578),(1261,152227352245898735853383168925775443311276603399633691749269512264),(1262,1121530463808970968),(1263,15200554017583746646048),(1264,15532622434706970304559),(1265,9187568551774012211367),(1266,229264616816700),(1267,15101296721),(1268,614085967264501865862003212471),(1269,8892357587952868163778),(1270,136905573965977),(1271,2069053393575331976329668780900358),(1272,963870386017157263),(1273,15101239504),(1274,931039112868096016611281748041),(1275,1121528814205984976),(1276,136905574113449),(1277,53332421574688),(1278,1085496168627699916),(1279,1540294300586934359),(1280,1842027227269890082),(1281,15101263953),(1282,616567590700032066023480500418),(1283,508965588745044048),(1284,3984920108318981578781),(1285,131951059804241),(1286,12322888963682014994439),(1287,2028456387322249135360833805762570),(1288,120956816359563),(1289,123708816728209),(1290,990895282651758619),(1291,282280554095039643588458020882),(1292,2028466291749516060051783729364998),(1293,75264524655623515829674192),(1294,1657386792527462417),(1295,145657470096019569166547312004427082432546),(1296,4280068013498871275549),(1297,12322861942083848118286),(1298,1121523314097201318),(1299,175925820260384),(1300,232760536037143348928926007322),(1302,837768498281513018),(1303,1666466560019808338),(1304,2434166482744992868098160277864488),(1305,63140682836628136580608174587552268354),(1306,1080987619922960528),(1307,130872971751863002314694698),(1308,134706416484541),(1309,279807395206457740615961870370),(1310,16711876725),(1311,1711504762094714940),(1312,9187564041576979857602),(1313,596757225045801650684908077250),(1314,8117544759873340907660),(1315,118761684885575),(1316,62128917282904),(1317,32644576221327636767703069),(1318,1121528813870399686),(1319,1711431637659377756),(1320,856719797112265680849350508615),(1321,1504253958830006342),(1322,1121531013631901876),(1323,132506990485703),(1324,1103503417291497651),(1325,188022394642439),(1326,916177787583101432530488442964),(1327,51681006321696),(1328,1089990971021205705),(1329,247605539200129040543652315146),(1330,522480785271013458),(1331,136904768463029),(1332,1089973376687440038),(1333,122407687177019236001398790),(1334,1657386792259428400),(1335,104575551798932480008347677),(1336,873792346357121158),(1337,1116992769656299574),(1338,130872971963532735295127599),(1339,1558304301117038618),(1340,1121529362955043005),(1341,14315123789751940145186),(1342,8412728729037172129949),(1343,14905419600110645796898),(1344,1040428282691272873),(1345,8302030241399103266870),(1346,72846045714490915384860847),(1347,1085463728873414798),(1348,1085463729074946190),(1349,282280555164959807612756787240),(1350,8633913992245169733770),(1351,100065759854608),(1352,616566986015765833424005963970),(1353,1085463728604979342),(1354,1044962122311000233),(1355,1085496716772638891),(1356,12550643854),(1357,1630361895557619754),(1358,842273196279382070),(1359,614091105752709613889171071176),(1360,1008925627972501600),(1361,1103514961828012178),(1362,788225053955334286),(1363,1950085030084952078),(1364,1008924523830001760),(1365,106664641511558),(1366,8633913992245169840270),(1367,1711431637256339501),(1368,7158124910807975280774),(1369,119861196963930),(1370,8523413684433464967302),(1371,981868288160776225),(1372,123155503644727),(1373,118207701663768),(1374,842269349196734606),(1375,1876088),(1376,1878064824006098994),(1377,423364756406353958),(1378,1360113478899384337),(1379,1441184319505956881),(1380,12282052694),(1381,1657439569421631536),(1382,117659959230603),(1384,8486511180284925698087),(1385,1121528813870399654),(1386,119857036214362),(1387,7707914884910832174187432563908710),(1388,13651113095330943262770),(1389,1504258906229702670),(1390,1657386792259026961),(1391,423364206314962958),(1392,1008885488952279121),(1393,123155772080189),(1394,1504264404458881038),(1395,3948026603128125538351),(1396,51681006338090),(1397,9150675030637351862389),(1398,8412526042313250930856),(1399,130307833077932),(1400,102816149790859),(1401,1085496168627437740),(1402,873797845257437327),(1403,8892204438074592379026),(1404,1040455773099180166),(1405,1094503917571063974),(1406,102816551747638),(1407,824254950485901447),(1408,1008891537675518010),(1409,123159598211216),(1410,9150593952648576835612),(1411,9150566928848098377817),(1412,8265123232005697019962),(1413,13023838216884811079694),(1414,1067478468093370536),(1415,1504261105521393734),(1416,827014675118119710667733123086),(1417,1013422628717961364),(1418,96217066496016),(1419,871584749101188862989887586336),(1420,119857237205085),(1421,1116971880478941265),(1422,1089950282781990928),(1423,1013429777423040668),(1424,6936818044912748806298),(1425,8486321992267675230262),(1426,1035927975692394550),(1427,247615514129579596624601300998),(1428,12550520971),(1429,96218677297287),(1430,121510666248348),(1431,123709689503900),(1432,15100256345),(1433,1040455770549117063),(1434,1044962120163614886),(1435,8412728724089973784721),(1436,11812593799),(1437,13577348635934797389872),(1438,1085496168560730313),(1439,1896078671618916402),(1440,72846193360509896266252482),(1441,508965588342390826),(1442,4243233078744013266991),(1443,481936843349909530),(1444,11585037196439035723823),(1445,1117024664621359272),(1446,1089950282311655439),(1447,8855378519866314449039),(1448,74959009283906837427200087),(1449,873798942822842502),(1450,1117015867252736089),(1451,134702456807590),(1452,13208337187767973240879),(1453,131955691233424),(1454,8855450586257519452304),(1455,8597218685024632193218),(1456,8634085116382599127127),(1457,8929233021562488823895),(1458,96768768655499),(1459,68010047103451593574580358),(1460,132506252288153),(1461,128104850071694),(1462,3579078221850168655901),(1463,1121528814071316649),(1464,1044958273214808153),(1465,13087760490),(1466,1080963972637270070),(1467,8412728725739174199490),(1468,972877035851686024),(1469,995414826875084854),(1470,10268786742),(1471,136351656837136),(1472,436900844861259805),(1473,120408737923126),(1474,108203104088588605979025455),(1475,702640713217220636),(1476,990912328102002771),(1477,7158129430351393734795),(1478,9187505493131415617730),(1479,16175112368),(1480,15705333939),(1481,614091105974070521880817033383),(1482,106664910217354),(1483,10537255051),(1484,11745337483),(1485,247606446115881703097323814922),(1486,1089999768255258822),(1487,136905574195431),(1488,873798944769065098),(1489,873798944769032330),(1490,8117414168678488023180),(1491,14020070494802264154141),(1492,96723215973965194959642656),(1493,9150675058121249792105),(1494,9150639029324163661929),(1495,4624869764775942602002249773301894),(1496,1116991675178483832),(1497,14698004619),(1498,14698274955),(1499,103371422700298190545748056),(1500,103372086810108647520862296),(1501,103372086837062067309707351),(1503,1058442681200779430),(1504,13651113095330339184727),(1505,68917073748281861346967709),(1506,13577348635934461394961),(1507,1657386792460353553),(1508,124806650757288),(1509,1026919682631073959),(1510,134706416476340),(1511,1089950282312196177),(1512,1117012564825276509),(1513,1089990967061004381),(1514,12322888965331752198158),(1515,247610677466957843638193053736),(1516,1116992770998689846),(1517,846779546565165203),(1518,9150292205975515480184),(1519,16242204859),(1520,1103498469489172659),(1521,127005875388591),(1522,1612345298024849446),(1523,136905439903924),(1524,1040455773099319471),(1525,121506236194840),(1526,14497218655),(1527,13087727702),(1528,1053941280395296874),(1529,1085468127255666827),(1530,75264524642109965081100456),(1531,8486484121854260568154),(1532,1008926170479853643),(1533,67707889381477186628796509),(1534,74961665921321318558793817),(1535,702645114417979425),(1536,9150422813660022513722),(1537,1035926881885814886),(1539,9150620988537844391975),(1540,1441214007192444960),(1541,1396148323769171987),(1542,136904298922178),(1543,136904298741913),(1544,16711065689),(1545,747786514375139103323181146126),(1546,8302030247994227081244),(1547,873798944836411558),(1548,132502896590993),(1549,508965588073578513),(1550,14942313113000029519938),(1551,963866538062061654),(1552,963866533296349201),(1553,297140974715081604424039538722),(1554,15571148995),(1555,74054823978158554413744268),(1556,1116993322163945592),(1557,15052993577442286829634),(1558,123626685103568789487026210),(1559,837770148085809267),(1560,411078048925814595148352666896638757109794),(1561,282280555275775397087943393307),(1562,1058442681200550027),(1563,10537279627),(1564,247617327739620402908436430882),(1565,136905574064281),(1566,508960090515767328),(1567,127006680727726),(1568,2434178864865653283477311055216692),(1569,68917073725759463754014865),(1570,8412728726287990104209),(1571,8412728714190879137937),(1572,202317723664401),(1573,117660227911766),(1574,9187451442787652133043),(1575,564566249851460306447029665932),(1576,963854442158932054),(1577,8412728728487013326993),(1578,8633913992243559088263),(1579,8412728726289198366865),(1580,119856968966234),(1581,1711504753773191228),(1582,7708172336237054321208571025776666),(1583,10884029392041627942946),(1584,4243174508307478405146),(1585,3579091738697773875229),(1586,1711431636585504828),(1587,1396179110363324454),(1588,891425031574052344718489354278),(1589,810742502202245148),(1590,75264524628598617919791298),(1591,9187564045425673085073),(1592,9187505493131415535773),(1593,13355924648408021164079),(1594,11142099159290017587238),(1595,132506252443793),(1596,1053965465691201632),(1597,111829881506892948957519927),(1598,594245071879327059109264850984),(1600,117660227674198),(1601,1121529914053157045),(1602,156546505898354161178027518096747805097990),(1603,8523413675636834746439),(1604,9150639005135377129515),(1605,777501306706093033125370069039),(1606,8855491099955487432747),(1607,1855545176065015868),(1608,1080947480969617441),(1609,1116978477548707933),(1610,1090003058870198353),(1611,1089950282312065105),(1612,8486186877131357364311),(1613,981868288160800792),(1614,8855139800492855271457),(1615,247613398103517356857493880866),(1616,127008962789574),(1617,8892384612846214152361),(1618,13577312603838504894481),(1619,522479686363365468),(1620,702640713217318993),(1621,8855401009271242760281),(1622,114856808282388700995469372),(1623,7708093148275898419142221608902685),(1624,8634085150470546735193),(1625,7896044216647773003834),(1626,7895909108658951888924),(1627,106664910012554),(1628,13020618890),(1629,14698029195),(1630,53198934853679317580349574),(1631,1116971880478531599),(1632,5030631862445601919724294553075759),(1633,8264848490437457002592),(1634,34760565381073157921366066),(1635,9150598488137800417432),(1636,981886983817895994),(1637,8117553800061904306330),(1638,8117553796209653702795),(1639,990912328638873739),(1640,120960977617035),(1641,8892357587952868016281),(1642,103371644061172647825440855),(1643,1504317181419773966),(1644,12322934004626560786446),(1645,827018908129600988872463540271),(1646,69823804974943134240817286),(1647,8486484144393913065499),(1648,8855121769051915493463),(1649,8486466127797655748697),(1650,127005875372207),(1653,1099011914909499443),(1654,130872714015405558066536474),(1655,14020070494802197045277),(1656,72846304054487886520344770),(1657,9150666047630171045977),(1658,9150593984536695742522),(1660,12322934004627232448526),(1661,102266863558742),(1662,12550791307),(1663,788210208736026657),(1664,837753100084658209),(1665,8855144300796162654320),(1666,102814740168732),(1668,824243953288880161),(1669,824243953222074392)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577050,get4 s2577050 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577050 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1aac68481311a15 0x131c54d40f381e6 0x2dc5aa89fa8d57 0x20b431884a7018e) (w 0xf0c64246f381e6 0x100c18e83150ee7 0x26143408363080a 0x1e5c431889310fe)) (q (w 0xec42b884d1012 0x129c05b8b55103a 0x3cc34985d1018e 0xc5605e86f30c62) (w 0x312218eca3507a9 0x128c41446318a0a 0x1de615f8b488de7 0x16b2436c4a51591))) (q (q (w 0x16a44e445ad84a6 0x26de06388c0923b 0x10e404249c38ba2 0xbbc175840e9393) (w 0x28d6252881c9457 0x333c18ec31d1189 0x30c4b6810312c2 0x2ecc4b64acf9386)) (q (w 0x2b5a5a4c0c3017a 0x1ae451a897b178a 0x225c314887511a6 0x175410f8cc112ea) (w 0x18403b85d912f2 0x258424689771692 0x2f44b68acf0206 0x270c06188c512f6)))) (q (q (q (w 0xcf41da4629818e 0xd5c4a584c310eb 0x440818961063a 0x2f44b588c512da) (w 0x31c31489c30186 0x138c3c1431d936e 0x13942bb462993fa 0xd0c314478389c6)) (q (w 0x2314260848b1332 0x23124bac96b1182 0x4443649778982 0x25d422389770dba) (w 0x2304462831d0baa 0x544b646dd92d6 0x1b74261486d8022 0x33444b646dd918a))) (q (q (w 0x122406183e9017a 0x12fc4bac8c51182 0x21b436e895f0912 0xc7406188c112d6) (w 0x1f5a18ec0c7118a 0x32844be46dd8946 0x175426a84c31306 0x30c460831d0ba2)) (q (w 0x111c28f4979918a 0x122c244830b12f2 0x230418e88c512ee 0x147e061886d12d6) (w 0x21b428f8cf10981 0x30c46288c112d6 0x8742b7451f863a 0x147e063851e92f3))))) (q (q (q (q (w 0x11b24bdc4a30ea5 0x22141ea896d0206 0x147c0618975017a 0x221606388c112d6) (w 0x221644284bf1189 0xcfc19b85d51739 0x221424584890616 0x23144b5886d1182)) (q (w 0x31c28f831d0186 0xc2a18ec9b70ba2 0x10e421b884f1016 0x147e1488bea8913) (w 0x171a436c8c5132a 0x544ac479d8f3a 0x1bf2442c00b0022 0xa444b2496d824e))) (q (q (w 0x25f618e8b7a92eb 0x122c244843b0a3d 0x209a28fc8c50866 0x1bcc2a584a38946) (w 0x26de14889149307 0x231421d8beb0a3e 0x147e5f6897712fa 0x312a35bc0bf0d6d)) (q (w 0x254426044a5894a 0x147c4b588c112e2 0x4b437f4971918a 0x25b438f49778246) (w 0x1c64096873c92db 0x17c611485f09387 0xbfc17c886d12f9 0x23145f6896f0606)))) (q (q (q (w 0x147e28f8a3512e2 0x250a436c2291439 0x8a45e349718596 0x1c1462487ca92fb) (w 0x287628c833893fb 0x1764252c31d0949 0x2b3e0c88b6e946b 0x2b5e5fa851909f6)) (q (w 0x231426184391181 0x25ac4b94b498a3e 0x130c22384390982 0x147e5a488c50a3e) (w 0x57c27b8ceb0c69 0x176c36e8213058a 0x1dc06b810100a2 0x25ec18e89630c36))) (q (q (w 0x103c4e083f714fa 0xc2c1f580bf12b2 0x12e4460894f110a 0x147c1b7895b118a) (w 0x258c05c897489ef 0x18d64608915063a 0x25ae18e829112c5 0x234c6578b290db9)) (q (w 0x15b436186bb0c02 0xed4379898300da 0x2fc4ee850312b2 0x13dc48785c30f2a) (w 0x253c4bd83eb07ee 0x128c1c48a7d0616 0x12e4237888512b6 0x18d428f836f118a)))))) (q (q (q (q (q (w 0x164c20744a39182 0x13de19f83370b86 0x12e431a84a314c2 0x128e460851f118a) (w 0x12fa2b6c96b1229 0x15b44b286358876 0x1aee25188c1118a 0x12fa31ac6351189)) (q (w 0x231435d86c38872 0x165a251c4a31182 0x12fa35dc3eb07ee 0x25443a246dd94fa) (w 0x147c46286f38756 0x1f2c14788608f2b 0x1e5618e8795121f 0x44405829b006d))) (q (q (w 0x115a3cac4a30f2a 0x1e540ad815502b2 0xa4401b4795863a 0x2c008880b0ed6) (w 0xcdc2074915863a 0x12e44a8846b129f 0xd9a235c51f118a 0x2fc48a846b0c6a)) (q (w 0x1ada235c4a3063a 0xc1c1da8cbb018a 0x1e542b1846b0606 0x2542235c4a30a3e) (w 0x28ac042851f067a 0x12fc31ac8c50872 0x231423584390946 0x15b2235c4a3146a)))) (q (q (q (w 0x128e5f5846b0baa 0x231425c88851819 0x18d425244b98a3e 0x2592251c4a30972) (w 0x1b0c18e8963136e 0xc7625188c51182 0xc7618e85d508d5 0xc72251c10112c1)) (q (w 0x230218ec46b0bae 0x11ac2ea831d0172 0x11ae4bb896c863b 0x129639481230e95) (w 0x2e425cc0c706cd 0x15b618e86028a3f 0x21427b891d0615 0x13de261836f0a3e))) (q (q (w 0x180e55581450d75 0x22d231accad104d 0x1ade41a8717072e 0x171a35dc0b906cd) (w 0x147c50d8b5f0b26 0x147e2e787831332 0x2c0c61b80bf0c05 0x31428f836f0926)) (q (w 0x2c3a28fc4f7092a 0xd34470868514a2 0x2b842fe4593863a 0x277a301c8370e1e) (w 0x180c50586c38b26 0x8a435b4603863a 0x180e30188590e2e 0x1c344148a0b0bf9))))) (q (q (q (q (w 0x180e301881f104e 0xe544d385930d19 0x1dec330877f0d2e 0x180e3018c37018a) (w 0x1c3c15f8ae10be1 0x1c622f8c837106a 0x1b8c15f81331286 0x1e56099870c8d6f)) (q (w 0x1c5a35bc5930d6d 0x1e5435b88858266 0x323a2f8c5f11416 0x1a5c1ca82bf0b26) (w 0x30dc3bd86610efe 0x2fc30180c50be2 0x147c24a85cf08de 0xc74361451f89ee))) (q (q (w 0xe546818a0a8b27 0x30dc062876e8be3 0xe5c09985928c07 0x174c05f86028b27) (w 0x125423785930e0e 0x1f642e787e10fae 0x13de2e9851f09ee 0x1a141c1897f14ed)) (q (w 0x147e18e834d11c2 0x8542c9c31d14bd 0x217414d873a8c07 0x85432a8a268d6f) (w 0x230662c882c8d87 0x12e2462c0c71541 0x231427b84390876 0xc743c644b989ee)))) (q (q (q (w 0x1d4a462ca770f1b 0x28a248ac7310246 0x247618e80e1058a 0x10444d64959869a) (w 0x304c150495b863a 0x48405f806119fe 0x4c439d4963863a 0x35c55b8a7712cb)) (q (w 0x17b4344862d12c6 0x116450d80c71126 0xbfc237895b0172 0x129c249836f060e) (w 0x1b2c10a831d07e2 0x129c249836f0b9e 0x256e25c84f707e2 0x261231ac2bf0c69))) (q (q (w 0x1a324b1c31d0822 0x32441ca84b10a3e 0x18d24b5c31d0172 0x18d618e88290dca) (w 0x25ac09880b90e75 0x256c20889630c6a 0x12e427b85cf08de 0x1c405f85f08973)) (q (w 0x147c06b8a0b0242 0x1ca22f8c68514ee 0x10ec31ac7e70536 0x22b2372c5d30872) (w 0x11663f38459051e 0x288c50680630005 0x2aaa001c31d072e 0xc3838c37018a))))))) (q (q (q (q (q (q (w 0x170436a87df0b2e 0x119c04d84591436 0x1a341db88e10d0a 0x11bc1fe84b3117a) (w 0x1f443b683f10822 0x1f8437287d9069a 0x21a42e789990212 0xe18e85d30fba)) (q (w 0x1a3222cc0b91a01 0x116425980030be2 0x125424987d905fe 0xfc4208846f0dca) (w 0x173c3f087d709ee 0xe18e85d30972 0x1cb406382910ed5 0x28ac24984890876))) (q (q (w 0xbf4008801505f6 0x29f2001c0030016 0x69c4ac44599172 0x12e64428834892b) (w 0xe5c0338b0b0969 0x4b438744f7863a 0x1dfa1b6c36d0e66 0x5a456f45f18262)) (q (w 0x2d1c41a46e5863a 0xdbc54f4885863a 0x22f629285ca915b 0x1a5a4acc3ad0985) (w 0x3ec53b495b986e 0xc7443e40fb9286 0x258e63c883690fb 0x5a4b5c28d0751)))) (q (q (q (w 0x152c1f9496d80ce 0x25ce1ca882887e7 0x2e3a4bac34d131d 0x259441a4977842a) (w 0xebe11a83ae92cb 0x21ba4bdc1270e19 0x13144ba486f863a 0x19364f2864c9307)) (q (w 0x266638a81690e09 0x18aa4d6c1511945 0x194073462b863a 0xe0c2318a77007a) (w 0x12d434688e10d0a 0x39e18e834d072e 0x1c8a039c17b00e5 0x5cc5124685986e))) (q (q (w 0xc8c0bd8500936f 0x277e0de81408647 0x124a126c3eb0499 0x1f2a249c3070612) (w 0x171a4f2c85302d2 0xc7437a43f787ee 0x1d7c09588368deb 0x261e18e89869437)) (q (w 0xc4e0824d064d 0x29f45e18320849b 0x100618e8400944b 0x12ca25bc31d096d) (w 0xc7423344b3863a 0x119618e846488cf 0x12d2231c31d08c5 0xc7425844b5863a))))) (q (q (q (q (w 0x101618e84048963 0x100a203c31d080d 0xc742344403863a 0xe0e18e838288d3) (w 0xe021c2c31d0709 0xc741c34381863a 0x23b618e88ec870f 0x22ca4c2c31d1309)) (q (w 0xc7451048b3863a 0x1e1618e87849443 0x26ca2f6c31d0bd9 0xc7444949b3863a) (w 0x1bde18e86f69127 0xab2020c31d0081 0xc7426842ad863a 0x282618e8a0889a3))) (q (q (w 0x294a506c31d1419 0xc7431b4a35863a 0x292e18e8a4a8c6f 0xa82333c31d0ccd) (w 0xc7443f42a1863a 0x294618e8ae890ff 0x281a529c31d14dd 0xc7416a4a07863a)) (q (w 0x297e18e8a6485ab 0x2c4243dc31d10f5 0xc744dd4a65863a 0x26e618e89b89377) (w 0x28a2320c31d0c81 0xc7460d4a29863a 0x2a7e18e8b4294df 0x2b9a55bc31d18b9)))) (q (q (q (w 0xc7437d4adf863a 0x266e18e899a8df7 0x222a573c31d18c5 0xc74561488b863a) (w 0x233618e88cc9587 0x1b9a0fcc31d03f1 0xc745c046e7863a 0x146e18e851a95d3)) (q (w 0x329a585c31d18c1 0xc744444b11863a 0x2ca618e8cd49113 0x2c5a511c31d1445) (w 0xc744da4b17863a 0x3ce18e80f2936b 0x3025a1c31d1775 0xc7461e40c1863a))) (q (q (w 0x1eae18e87aa968f 0x295218ac31d0629 0x2bfa18ecb9f0a32 0x25441264a55804a) (w 0x2bfe10782a0849b 0x10125a4c06100ce 0x7bc2bd4b7b8d02 0x29341758a1c83df)) (q (w 0x293618b8406943b 0x60a5c0c3171805 0x17fc5294b9d804e 0x8344ce820e94a7) (w 0xd342738816933b 0x209456d880c89cf 0x29e653c84ba9777 0x28925dec4751055)))))) (q (q (q (q (q (w 0x10b43314a25891a 0x2fc32f4bc5884e 0x175c5678b34978f 0x1ea41504acf8a32) (w 0x2fae1708c09042a 0x27544db84470d1d 0x29545ef8af88d1f 0x5e43d48a6903be)) (q (w 0x1ea636584c283bf 0x15c24dbcc970969 0x1a3435c84b506d2 0x254c2b74a558736) (w 0x171c291862e94d3 0x11cc25a462f8b96 0xb2c3b04bed8716 0x7c60f8811c97eb))) (q (q (w 0x12da5abcb57173d 0x26c32c4c05872a 0x61c0fd4c0d87ba 0x27dc0f589909837) (w 0x39e23a80e683d7 0x26aa2acc559113d 0x306c6184c3d831e 0x17d414481489837)) (q (w 0x5840b3819f034a 0x30c631681ff03fa 0x3166038806d0cbd 0x2c405a8c370cbd) (w 0x1cfc3b0871b18bb 0x3186098812b0266 0x2d4631c0b10cbd 0x31fe2eb87e498f3)))) (q (q (q (w 0x1b8a642c0771511 0x32862f58c8f8ada 0xafc2b686e30b45 0x328e2eb885a8b47) (w 0x21242d187e50df6 0xca42378793100a 0x29f45b4885f0452 0x201c42581270ec2)) (q (w 0x218a653cc611072 0x229c1c48ca710ea 0x1d8453e8b690922 0x20e4403884b024e) (w 0x218a43ac71b18c2 0x17a42cc828f1876 0x2dc3e6856d0dc6 0xb2c2378c611072))) (q (q (w 0x21d643a8c5d0ec2 0x218c14780b70f99 0x329e2b6864a9877 0x314a5c5c00d1715) (w 0x318441c88071096 0xdcc5224cad90ea 0x32b438d81270ec2 0x12fc403884b132a)) (q (w 0x1304630883910ea 0x21d643a8c611072 0x3ac07680b50cbd 0x1c6c093876110ea) (w 0xa6c4314875995a 0x123c59b8c71148b 0x318441c88071096 0x48c3b0812d0e36))))) (q (q (q (q (w 0x2912656c8750e7e 0x212c65684bf1296 0x318441c8a13100e 0x48c3b0812d0e36) (w 0x24ba43ac8750e7e 0xb2c6044a45837e 0x75e0eb85f898c3 0x32b64a2866d0705)) (q (w 0x261a657c1790a01 0xefc2344cc1877e 0x33460ff82a0999f 0x2ebe0078009175d) (w 0x309266ac2470fc5 0xd0c19c4ce78a32 0x1faa674c30b1292 0xc9c1e84ceb9456))) (q (q (w 0xf4661289d8864f 0x5400b49d98a32 0x23343db40178022 0x1192609cc130fbe) (w 0xefc2034465877e 0x340e48286f699ef 0x226637b89051131 0x101a0dbc1b71549)) (q (w 0x139c1c14aa58d02 0x2b0656089b289cf 0x205c656c34d1959 0x22dc37b4d078bae) (w 0x24c1cc8d069a13 0x343610d886e9a17 0x31da687c5d7102d 0x3142688c3b10f52)))) (q (q (q (w 0x22ba628c0b5186e 0x24c05880b50946 0x314439744a38e5e 0x128a689c80f0262) (w 0x252c1b344a38246 0x25845098c451592 0x1d4440987eb188e 0x255c37b4d158946)) (q (w 0x24c0778d1492af 0x1d4468984a30ea2 0x4cc40744a38946 0x24a689c4a30e16) (w 0x2d43274d1581de 0x334a327c4a30e16 0x284268bcb6914fa 0x203268ccc1501a2))) (q (q (w 0x346425f848d1a16 0x1e8c10d8d171032 0x2a6461088af00c2 0x49c39787510162) (w 0x344c3278093025a 0x204c3f584a30e16 0x87c6838c4a8947 0x123440680b700ce)) (q (w 0x1e8c26184bf0712 0x2064623870b183e 0x87e3f588131a2e 0x13041b989a10125) (w 0x1fac10f8995182a 0x22ca10fc1091026 0x11bc08a821b056e 0x128c20880d11422)))))))) (q (q (q (q (q (q (q (w 0x1c2c10f880f0f46 0x22bc0238c1f18a2 0x193e09080b1016a 0xadc0188b7904b9) (w 0x195430382e10102 0x11d440640318436 0xc434a46078bb2 0x193c30384a3096a)) (q (w 0x184457804d072e 0x2dc090870b016a 0x1e8c64080b118a2 0x345410f880f183e) (w 0x87e23a84b28063 0x1cba041c083189d 0x1abc37b40318062 0x152c2b689bc8c0f))) (q (q (w 0x204e1ca86fa8c9f 0x26861078b9d0419 0x2c405a87770241 0x1d4414680308eef) (w 0x1ef425188ed0063 0x112c602880e937b 0x312a508c4a30822 0xb645344b798bae)) (q (w 0x152c2e385990bce 0x1ae44678b79102e 0x233c508856d0dc6 0x1a343de828d0e5e) (w 0x8a465248cf8ada 0x29a61148a6e9423 0x1132537c0750421 0x207428c87eb0672)))) (q (q (q (w 0x1ef25cec8cf1032 0x2e765ce8c15851e 0x162c354828118d1 0x1a84364828b1402) (w 0x131c37b86f510de 0x128c3ba8811102e 0x307e10a85d7102a 0x312c4d085d716dd)) (q (w 0x522610c8cf1032 0x5942a7824914d6 0x13c429c858b003e 0x1abc36484ef04c2) (w 0x1bd428188db0d42 0x2dbc263888b0dee 0x6fc0d9881715e6 0x204460f8c21033a))) (q (q (w 0x206c3de87e90eea 0x205446788191896 0x222e60a881d173a 0x15342fc83110cc5) (w 0x13c429c81650a9e 0x140c35086af09de 0x205c57984c70dee 0x30840ce81bf0366)) (q (w 0x1fa43ba88111896 0x205446788190f7a 0x166c40e859f0b42 0x14dc5eb853882cb) (w 0x21bc357828b0bbe 0x175c40b84c70dee 0x222c2d08165042a 0x128c4088b9d102a))))) (q (q (q (q (w 0x206c625829f0f7a 0x5966258bdf03e6 0x203c3de84830061 0x21f446788190762) (w 0x233c40c83b1101e 0x343a018c3890946 0xe0c2ec880d069a 0x224c339870b00ce)) (q (w 0x1e8c62580310712 0x238c40e403182ca 0x1ef42818c15170a 0x1a843d1881b119e) (w 0x26f20b2c1650dee 0x205c0b2857d042a 0xc4467881916f2 0x59606b84668063))) (q (q (w 0xc662585d30061 0x21f22d0c34d12ad 0xb3457645df88ea 0xefc3cc4775859e) (w 0x12fa3ccc7bf0f92 0x106433147bd92a2 0x342436f488b8826 0xe441c68662919f)) (q (w 0x26f6241887c92af 0x29ae109892f0305 0x21ba5bcc22910dd 0x28825cec127057a) (w 0x2dec4494bd78b36 0x1efa5efc31716f7 0x8a42c94c159536 0x308615f8ca0983f)))) (q (q (q (w 0x1002625c59b1375 0x5ac27a44019326 0x10e4126416b899a 0x10444eb49cb9396) (w 0x131c37a8bdf0d3e 0x11f43ae4c4f862e 0x181e303853c98a3 0x7fa640c28f0fcd)) (q (w 0xda42aa4ca18c56 0xab612382ac86d3 0x2a02652c21d03f5 0x61c0b74d078466) (w 0xba429b87fc82df 0xd0c2934d0b85ca 0x179c1f385a69a1f 0x15b437182bf1842))) (q (q (w 0x2b2e1148aca9a2b 0x3132365c8690d95 0x2f9c29383010686 0x1e22180c25104b2) (w 0x1fb41068343845e 0x2d745f0452784a2 0x77c21c85c714b2 0x94412c87890602)) (q (w 0x6f448085270022 0x232425041df850a 0x8f42ec877b17c2 0x50c17e82590cbe) (w 0x23dc32e84c704ae 0x95c32f8143050a 0x1a5a0a1cac904b2 0x50e12b81430bae)))))) (q (q (q (q (q (w 0x20ca180caa70bd9 0x128440f47ed91fa 0x171a250c839101e 0xfa65e683d507d2) (w 0x251247ec41d0df9 0x284c22e4b5d843a 0xc5c67b445d94fa 0x31366818572979b)) (q (w 0x149a0a1c0c30285 0x2b644134527837a 0x309c5f04cf79056 0x16c0574c2794b2) (w 0x40405b8257059e 0x2f9c29287890286 0x340e128890104b2 0x19f45dc8bff1309))) (q (q (w 0x176448489610dea 0x9640638101016e 0x10440a184411773 0x33143d24bff9a06) (w 0x1ecc3d187af0f5a 0x1c545ef870a8f4b 0x2f7c47584028f5b 0x128c10d88ec8f5f)) (q (w 0x19f43d687af0ea2 0x25841ab87a50dea 0x1044008830b08a2 0x2dc11e8d0317fe) (w 0x148c12b83e90202 0x175c06382850a4e 0xc744808be70286 0x1d4212bc25904a2)))) (q (q (q (w 0x16321abcd1311da 0x2d8c62783e991d6 0x1bd4364835716c2 0x2dc11e82151772) (w 0xc740a185d7018e 0x171c2cc825904a2 0x15244dd435784ae 0xd5c48485990af6)) (q (w 0x2c0c12b85c70bb2 0xd5e12b85c717c2 0x16e167805b184d 0x16402b85d906b1) (w 0x1e240dc810100da 0xefc5a6405984a2 0xc5c67b8adb080e 0x6e41f488548373))) (q (q (w 0x206c56c88168373 0x1b2433981b911c6 0x176437a88930cfa 0xd5c25d86a30712) (w 0x2f84182805b00b2 0x95c2e3859914b2 0xc7429287890bae 0x94412c823d17ce)) (q (w 0xa1448085270ac6 0x1660a18101018e 0x16e41c87ed0941 0x6e641b896312f1) (w 0x281a12bccab106d 0x2d1c40c43578712 0x224c34087af0946 0x24e40dc405b80b6))))) (q (q (q (q (w 0x2dc428182571962 0x16c150856d0d72 0x31c00284d515f2 0xa140a18059016e) (w 0x84a02dc23d04b2 0xa1402d81bd00ee 0x19ec624405b8286 0x209438a89ff0427)) (q (w 0x131c38b435990aa 0x24143508c4909de 0xfa659483170cfe 0x20ac38d82131685) (w 0x273a109c35907d2 0x104435c85c70d8a 0x1c5447583591892 0x77a1acc85310aa))) (q (q (w 0xa140de820b0332 0x77e0a1810112c2 0x2f9c00885c10c65 0x964128814300b6) (w 0x171c208821287d3 0x9445f3850307d2 0x9640a1810112c2 0x84c62788588427)) (q (w 0x9445f3850306b2 0x1640a1810112c2 0x1b7a109c23d04b2 0x1c6c5e78c490cda) (w 0x84c42d882b10be 0x140c080896106b2 0x9440a1805917ce 0x1457c823d04b2)))) (q (q (q (w 0xa140a180c709aa 0x77c3d1421384b2 0x23841c1806100ce 0xd3462483990d72) (w 0x205c40c880d0e16 0x25845f385030426 0x164128825900b6 0x175c0a18101018e)) (q (w 0xfb41eb40598bb2 0x20da02dc9370b8e 0x1bd20a1ca0b15c2 0xe5412b41df8db6) (w 0x20d424a87548427 0x96648487d9103e 0x15da1acc08518ad 0x16a45cf43d792be))) (q (q (w 0x28140f543e98cca 0xe641c243ed82b2 0x15bc1998c3c892b 0x16ac1e987468943) (w 0x339c40143d384a6 0x2bb40b886168a4f 0x194c34889b68b1b 0x18ce20d88768b83)) (q (w 0xa1a329c41b0965 0x14942be466580b2 0x19b62728b0c8a4b 0x1c0a33dc21d1919) (w 0x10cc244467f860a 0x1a8e0088b8a8913 0xfb2362c1b51909 0x2e43bb43ed99ce))))))) (q (q (q (q (q (q (w 0x1b2e5c786ca8dbf 0x2702381c783128d 0x309419c470b9456 0x1dde5158b5e8673) (w 0x2eba3c4c2ff1159 0x4e40d7415d82ba 0x18be177862e835f 0x30321f4cce707d1)) (q (w 0xb9c3b947a385ce 0x936515824c8ee7 0x3ca3d2c2d91205 0x339c56740f38b6a) (w 0x1e26183878890ef 0x2bba18ec1570639 0xfa644f899107d2 0x2eea161c2c3155d))) (q (q (w 0x11c05744e789ce 0x20a466c8824915b 0x1992470c80d0e1a 0x19c38c48e382be) (w 0x240e68785c491d7 0x24de1ca854b1495 0x251e43f89bd1969 0x1c3a4dbcd0919b1)) (q (w 0x32a44c249c18436 0x107464d49cf90fe 0x1f62502c4b7096a 0x6444d64a0b9a02) (w 0x664540419182fe 0xf6c1e44199952a 0x32043db49ad8136 0xafc165874a9457)))) (q (q (q (w 0xd0e11983429497 0x296638184370975 0x290a3c1c7831a2d 0x1c3a521c3f110d2) (w 0x182e3058755024e 0x1f8a1f8c3f107ed 0x8cc2924a81872a 0xd8417286668a4b)) (q (w 0x2cec3e746678702 0x21ba54ac7cb0f8e 0xe3c6154aaf927e 0x6ba567c4b3096e) (w 0xaa41538043039e 0x76619881d895b3 0x1172570c3f901a9 0x310a1d6cc71075a))) (q (q (w 0x11765098b771292 0x284e28c8a430899 0xe0a576c4390499 0x86c5ce4aef869a) (w 0x2cee2648a5e961b 0x243a5a1c28d0e61 0x1abc29b4b5f9812 0x2164134885296c3)) (q (w 0x2dc640c885f1052 0x209c40689d31049 0x14ac2614b77905a 0x99c50b452b9696) (w 0x43c17081d3012e 0x25e30786550222 0x1b9a087c5d10005 0x1c72088c0e1057a))))) (q (q (q (q (w 0x1c7a0e9c83b0266 0x31d42f942678536 0x183e144828b14f6 0xd7e1af83650a6d) (w 0xd9644f83711321 0x69c56f82811585 0x4ac3994a17857e 0x48c3aa4b4b8e3e)) (q (w 0x1f7a5c5cb4b0262 0x1f225d7c7e1098e 0x106c43f4b239646 0x2eee0d3888e9773) (w 0x29c25f0ca7d0981 0x24ec60c80b50162 0x1bd429a89e094e3 0xc5c68483870dca))) (q (q (w 0x2ffe0a3895093c3 0x2a6c021831b0cb1 0xd7c19583c5077a 0x25742638a77070e) (w 0x1abc45b834d15de 0xd7e44986890dee 0x49c38a83f1166d 0x2e3232cc83f0ff6)) (q (w 0x170a5c6c83f0ff6 0x196419f8c610c9a 0x1d6c165846f171a 0x2544245894b091a) (w 0x214a326c83f0ff6 0x25444a5864d1172 0x193641f87fb0916 0x21fa32ccb930421)))) (q (q (q (w 0x2692097c397025e 0x1fb44c7483f804a 0x20425c6c837106a 0x136441088491782) (w 0x1b0438e481189be 0x9a438b46c18e1a 0x266c41b48218e2a 0x1a042014b938fb2)) (q (w 0x30261148b9c9783 0x130c62983771329 0x303614c841e86ef 0x30823dec1470f79) (w 0x309e2c9887d0ad2 0x21fa621c68908cd 0x126a44cc21d1132 0x26222ddc9850b76))) (q (q (w 0x262614a82990b7a 0x313e05e80c30d15 0x1a3425885651895 0x15946164c578ada) (w 0x15960c787430eae 0x179c2b8826b03ad 0x98e131859c83af 0x75c2a585530a22)) (q (w 0x143c6158c1d0aca 0x1d5c43d85bf031e 0x11fc2cd874d0e86 0x15b437186d70d72) (w 0x26220ebc6f50d92 0x1ae437181d70856 0x1d343a187570ada 0x1d543b1847f0b36)))))) (q (q (q (q (q (w 0x1ae4371898883af 0x1d343a187570ada 0x109421585658b36 0x271a2cec7550ec6) (w 0x75c2ce856d18ae 0x75e3b1859b0eaa 0x297c1de85d50ea5 0x14442fc869b0992)) (q (w 0x26e4625826b0aa6 0x1d743a687430eae 0x16fc0c7859b1622 0x1d8c0ef859b10f6) (w 0xcc416c85728b3b 0x18c426449898a1e 0x1bfc25485f30c32 0x130c58f87bd0712))) (q (q (w 0x1d0c3ab874f0eb2 0x1c7c5608a5f04ca 0x15941ec842907b6 0x312c35c85531312) (w 0x1674208856d1372 0x75c3b1859b1622 0x130456586fe87b7 0x178c3a7875918a6)) (q (w 0x10a62b686b908de 0xa543a984790a21 0x12fc20885bf0baa 0x10a432785e70eba) (w 0x1b5c237874d0e86 0x75c1ed856d0dc6 0x1d8c13387630b36 0x3b4075869283af)))) (q (q (q (w 0x10a62a58a0887b7 0x2b4a254c2290e2d 0x130a2b2cbcb1792 0x253c385459d8872) (w 0x1a642cf8b3a8e87 0xd3c1a685f5131a 0x1d3664c88328beb 0x1e2a359c3890d65)) (q (w 0x1d5e09c813d1536 0x16144a7c6d31a29 0x8fc29c8a510f42 0x180437b86af0a96) (w 0x262615f864f0bda 0x15ba4a7c7a1129d 0x29444c485851882 0x1abc482823f0a72))) (q (q (w 0xf9c2f686010dee 0x30841b182bf0c9e 0xccc50f423f8a96 0x15bc1458363047e) (w 0xf9c37b89050df6 0x152c61082bf0c9e 0x19cc29a8380847f 0x26c20283c68a6b)) (q (w 0x14d42c7898f08be 0x2024331832f066a 0x1abc4498681109a 0xf9c4d986c70dee) (w 0x152c61082bf0c9e 0x26aa1e3c6790fce 0xf1c1798353098e 0x308437b86af0ad6))))) (q (q (q (q (w 0x1f9c2a5894f0f42 0x213411387970446 0xbcc4ab8a0685e7 0x1e844a782471262) (w 0x20243cb823f1312 0xf9c2f68601109a 0x152c61082bf0c9e 0xbce14487e710ba)) (q (w 0x8341e3c15f0505 0x17b431c87cf042a 0x35c49d871c8a6b 0x2c43a04679924a) (w 0x1dc349886f025a 0x854498c12100f2 0x9c03b8c289313 0x24c4106820f0a6a))) (q (q (w 0x24940ce86791312 0x1f9c15182a501ae 0xa8e080865e804f 0x257453b80df0ec1) (w 0x33a4237849106ba 0x130c26089f310aa 0xe2418783170632 0x19cc3448aef070e)) (q (w 0x21243c9834d1126 0x135441588071096 0x2f4c46240df90b6 0x2d3418042a59056) (w 0x19e614787cc8a6b 0x140c5d587b31142 0x135437d8a07043a 0x2f1a492c8630a5a)))) (q (q (q (w 0xf22498c0c5186e 0x257458880db07be 0x24c43b08bd3054a 0x36e22d884907fa) (w 0xf2623c83b912b9 0x1ebc25ec4bd14ed 0xe1c030812101ae 0x1a6426584e9062e)) (q (w 0x36c40d83c90cb6 0x25d41c68391179e 0xe244248805069a 0x1a24340867308b6) (w 0x36e37b86af1126 0x155436982f50b4d 0xa4c2f585e90bf2 0x1e4c4d988d30536))) (q (q (w 0x17545e942f59092 0x216c3b082cb05ea 0xf260bd8b2a85eb 0x2d4151c2a30241) (w 0x2cd222dc0b118b2 0x303c43144cb8a06 0x254466946d38e7e 0x31b44a847af96d2)) (q (w 0x1cfa498ca410916 0xb641d449898536 0x289a4e3c8491357 0x287e2f686550262) (w 0x85c10c82bf12d5 0x216c42481a7143e 0x25ae3d985ed0c02 0x25ac50fc5d90fc9))))))))) (q (q (q (q (q (q (q (q (w 0x1cfa4b5c5d50e7e 0x238c0fd4acb851a 0x1ecc15d81d10fca 0x11c41c7866291c7) (w 0x2fb45e2898510fe 0x21ba238c8930d22 0x230c3d9821711c6 0xa4c2fc48e38dee)) (q (w 0x201442484710f26 0x2624431882b11c6 0x4c44b58acb0f9a 0x25ae39f82970e7e) (w 0x187440d8adb02dd 0x17cc01981ff018e 0x238c30286731186 0x1f3443188930dee))) (q (q (w 0xa3414b829b0526 0x86c4248793169a 0x1cfc38d812d0f66 0x238c63882f48067) (w 0x4b429688071096 0xa343e682970e36 0xe245e7896b1072 0x1cfc14d88630066)) (q (w 0x5be3d484c08067 0x8544b58839100e 0x146c42f886f0762 0x197c090810111e2) (w 0x2f406183ad18b2 0xa3414d87cd10c6 0x1ecc403884b0066 0x1cfc4b5883910ea)))) (q (q (q (w 0x14d41d688f08067 0x1f940d383a91356 0x1804403884b1092 0x1f3447182970bda) (w 0x216c14d8863051a 0x20e443a87b30066 0xa8a019c73f12d6 0x1840ce8bdb0186)) (q (w 0x21bc0ff81fb056e 0x1ecc2f6862d10ea 0x1f34019866502be 0x1cfc14d8863051a) (w 0x2f462c809083f7 0x1c6c1d889910046 0x85410e821b10be 0x218c019866503f6))) (q (q (w 0x1ecc146829b0f9a 0xce4b588390e7e 0x201c60740919876 0xca048c0330122) (w 0x32ec63141fb98ba 0x31fa151c033016a 0x343438d42f5857e 0x14d643a87b303f6)) (q (w 0x176438d80e71055 0x1f943b0885b03f6 0x1e4c15f82cb05ea 0x24443a8839100a) (w 0x7ee43a886f01cf 0xb8217ac0e70a69 0xa8c38d821b0b82 0x120c07388750f66))))) (q (q (q (q (w 0x24441c82f50ec2 0x26f430681d88547 0x14d62418893136a 0x1c6c22d87e501c2) (w 0xa8c41581fb0436 0x1e4c07382f50ec2 0x20e43d98849100a 0xce019809110ea)) (q (w 0x63c19a85bd1461 0xcc5cc8c788123 0x217c549871a81cf 0x2d8c0198b47025e) (w 0x1e4062802b1036 0x1cfc25388750066 0x24ec38d41fb98f2 0x2fc40d8b63025e))) (q (q (w 0x1cfc0fd865f01fa 0x7ee253803318f2 0xcc57882150df5 0xa8e0fd885f072a) (w 0x325c2ec8bbd10f9 0x21d442d82a300de 0x175c01981fb037a 0xa8e1018af283f7)) (q (w 0xbd6080861b0065 0xbd432f80a50241 0x2fc06f881a88b7 0x20e42ec845b00c2) (w 0xbd432f85d703f6 0x35c08282a481bf 0x9442d8a990242 0x1f3206fc0df0bae)))) (q (q (q (w 0x164c10a828f19ca 0xb820fdc7e50066 0x3e432f42a5842a 0xafc37340f581ea) (w 0x39e073873e81f3 0x2b9a17ac45f0701 0x21d42ef445b8256 0x2804137864e88bf)) (q (w 0xcd4615826f8f42 0x634402887d10fe 0x15b435c8945140e 0x1e4c424887510b6) (w 0x218c21780e68b83 0x20ac2ea85c081cf 0x1754415445f88be 0x170643a887d08ea))) (q (q (w 0x26aa309c5190c25 0x16642f3818b03b6 0x9fc2e382bf0b26 0x7240028b650306) (w 0x1b8c43a80331092 0x1f944d986450ada 0x78c08d461d833a 0x3e406b861d03c2)) (q (w 0x1f942378411033a 0x1d842e08b6f0bb2 0x117c42f887f137a 0x21d443e84751056) (w 0x179c29889c68237 0x171c27885990586 0xafc2c980910316 0x8344d0815f04fe)))))) (q (q (q (q (q (w 0x212440288550236 0x19142b686e30d3e 0x1f9442d84111366 0x12042e08b6f0bb2) (w 0xcc37a887f07c2 0x11d4415845f10be 0x7c2048c87510fa 0x3d40c98af307f6)) (q (w 0x146444f89dd0616 0x26c404883651666 0x11bc20888071096 0xcc22f885f10fe) (w 0x26f43b085c109aa 0x21d443e84751056 0x21fc4de876101ce 0x287c415409190ea))) (q (q (w 0x24410a8475144e 0x15b4325887510fa 0x289c06f87e48123 0x39e43a856d0c96) (w 0x216a07ac0750065 0x83c0ce8a970a76 0x1bdc357837b01ea 0x854019857b0a92)) (q (w 0x24464b838901ce 0x13cc0af8a6e8237 0x21542818c970236 0x1bd434f89910afa) (w 0x39c10a80910712 0x10944c2411b8066 0xe740a48c1d0cb6 0xa5414c82210742)))) (q (q (q (w 0x5dc0bc80f28327 0x3d4108867902ef 0x64c38d8033042a 0x244073811b10c6) (w 0x1e4c402884910ea 0x1d12048c091192a 0x212c20780a907d6 0x3d60488839100e)) (q (w 0xa6c3e680bb0e7d 0x10e4226411b851e 0x24441c811b10c6 0x21d42c941939036) (w 0x12820f8c7e5042a 0x1ae416382c90236 0x15b443786fb0a96 0x13a443a879310b6))) (q (q (w 0x7c442f82150bae 0x20e208dc81b0326 0x2f1a0f8c091097e 0x175419083b5186a) (w 0x212c434836f1672 0x46c40d8033100e 0x7ec431411b8326 0x20e443a84c30872)) (q (w 0x175c08d881b0122 0x250c5128bf48237 0x46c42d89b311a6 0x20e4403884b08de) (w 0x64c42f881b0122 0x36c492411b83e2 0x10e40c9885f10b6 0x24441c881b0236))))) (q (q (q (q (w 0x7ec2ec882b0bae 0x206c08d843910c6 0x36e048883910ea 0x46e431887503f5) (w 0x2f4c1c1838917c1 0x39407c8467007e 0xee41e0898d1326 0x2dec2018319061e)) (q (w 0x201c42588490f26 0x19f441580911072 0x1a1c37b88b70dea 0xafc5f541939366) (w 0x10440c980da83e3 0x17541ae82ff0fca 0x64e048883912ce 0x130c19e83f70615))) (q (q (w 0x201c425894b097e 0x46c0c980911072 0x244c07c411b8bae 0xa3c14686d281f3) (w 0x64e0488839100e 0xcc0c98be90f99 0x46c26a80db07fa 0x212c53e8bf481b7)) (q (w 0x46e0488839100e 0x8a45d5863f0e35 0x201c42586fb0dc2 0xe2406d80911072) (w 0x212c4ca898883f7 0x83e0488839100e 0x252c4ca898910c5 0x24441c88071096)))) (q (q (q (w 0x44404b82a88643 0x21243f288f101c2 0x64c2f6860110ea 0x130441c40978ec2) (w 0xbfc08d436f8122 0x21d4431886f041e 0x201c1b786cb042a 0x111c08d886e841f)) (q (w 0x201c3658215041e 0x24441c836f10ea 0x250c6518096841f 0x122c371811b1056) (w 0xc842b682ff0922 0xdbc237820f10be 0x31fa04bc0911072 0x7ec114885b0b26))) (q (q (w 0x15b41d386b90e36 0x20e443a885f0642 0x206a08dc0970122 0x21a408d874517be) (w 0x201c4258411012e 0x36c42a80911072 0x1c2c1e580f4812f 0x2b6c1c2881b061a)) (q (w 0x8844d5819d1692 0xafc2c982a50316 0xec438d80df0fca 0x21241c483ab12be) (w 0x20e443a88071096 0x25c06d88550122 0x17b4300856d0c96 0x130c0c988930ce6))))))) (q (q (q (q (q (q (w 0x2460488839012e 0x37c3f286431355 0x8a411182270e36 0xcc42480e7042a) (w 0x24442f85ed0c02 0x94c1a140338326 0x482048cbe319ca 0x42c3b34097915a)) (q (w 0x175439840db821a 0x39e2cd887a81bf 0x10442e787410066 0x296207ac4390e72) (w 0x1cf44af87890aae 0x1cb44a4843901ea 0x16fa07ac4330e6e 0x173c019859b03be))) (q (q (w 0x140c21c87410822 0x1cdc39689490cfe 0xef430c86d88217 0x166c0ee85110be6) (w 0x312c23c8c9e821b 0x1cac390826b021a 0x63c37a86c90e6a 0x196c131410d8a1e)) (q (w 0x179c23c85530a22 0x1cac390810d0bd2 0x15b4371859b0e6a 0x143c0c786f50d92) (w 0x15b436b85bf01be 0xd7420880330b36 0x14b439b872d1292 0x10e43a080f509d2)))) (q (q (q (w 0x37e2e7810b0e7a 0x13e207ac5d70e51 0x1b5c2df8503081a 0xcc26a859b0ada) (w 0x10e43a084110ba6 0x15241eb410b81be 0x193c2f385030e7a 0x43639687370b7e)) (q (w 0x166c08dc5d10065 0x1d042198411021a 0x15b437186d70872 0x1ca415f80df0e76) (w 0x22dc587410d8216 0xe6444186f7061a 0x1cb43a241938ac6 0xb144dc41df8e6e))) (q (q (w 0xc38f803303f7 0x1cdc0ef846f14fa 0x10e43a084370e5a 0x77e086810b0e52) (w 0x1bdc0c986af1305 0x282438f845d0dfa 0xd340ef873d0a96 0x42c394810d0e62)) (q (w 0x10e421b872d0e6e 0x193a085c0df0e76 0xc24b410d8b36 0x281c1cc86fd0ba2) (w 0x1cec39b872d1292 0x10e43a0850501be 0x64e39e810b0e72 0x1d0439e841101cd))))) (q (q (q (q (w 0x1ce40c980330872 0xf742f440e78216 0x162c1218981057e 0x1b8c36485bf0586) (w 0x15b437a8a5f0dae 0x1c8401984c70b36 0x1d0439c835d0e56 0x174400187448327)) (q (w 0x42c07387290326 0x1cb44a480df0e76 0x64e20884390e6e 0x1524263834d16c1) (w 0x1c0c01987310dee 0x1cec39c85d30bb2 0x39c4af810b086e 0x64c39b872d0866))) (q (q (w 0xca06fc43901be 0x1d042cd80e78ba6 0x64e10d86fc8217 0x123c52b85d30151) (w 0xb2c38f8a7d091a 0x11bc2f285e90a92 0x12fc06f872d0e6e 0x42c06f856d0dc6)) (q (w 0xb1422c871e8217 0x1cb439b846f0bd2 0x15b437184bf01be 0x42e085872901be) (w 0x12ec5a083cd0e85 0x42c2cd8033021e 0x1d0406f872d0e6e 0x43e06f84be8217)))) (q (q (q (w 0x1cdc08789b10499 0xa085c10b01be 0x33c4054410f879e 0x12ec20783eb021e) (w 0x43e06f84c28153 0x3d20efcd09161d 0x77c39d89b9058a 0xfac38f840f061a)) (q (w 0x1d043a2846f091e 0x1cb44af838901be 0x1134019810f0e6e 0x1cc207ac0df0216) (w 0x1cb408780f50de6 0x77c39840f58e6e 0xc342e7873b0ba2 0x257c07a83cd081e))) (q (q (w 0x1cb439b810f0712 0x280c37d40f581be 0x85457880368217 0x37c2eb873b0216) (w 0x1ce206fc0f50e7a 0x3132085c727119a 0x42c650815f0996 0x48403080c70732)) (q (w 0x37c392821d0e5a 0x258437e80f50e7a 0x10a206fcabb0202 0x1cf42e7873b069a) (w 0x1c7c398872901ea 0x43e2e7873a8217 0xaf4585810b0065 0x35c08180ed0e3e)))))) (q (q (q (q (q (w 0x37c39487270242 0x227424a40df818e 0x230c45b850303fe 0x233439c86f7189a) (w 0x24fc1cc80c70e4e 0x1b403b86fd0e4a 0x3d439e80df00c2 0x8a437e40df806e)) (q (w 0x83e15f8a3e8217 0x502129c4c712e9 0xe02131c0ed01d6 0x101c20c84af164e) (w 0x1a04339831717be 0xc641c242a59126 0x12ac231898d00d6 0xc8620c84af0826))) (q (q (w 0x2b6c1b7c06b0549 0xdee4498673095e 0x2c9a17ac2f50961 0xdf41c3834d02d6) (w 0xe2c25688dd0c32 0x1a4435082f5071e 0xefc44986f70d12 0xa920b5c3170772)) (q (w 0x24ec07587230032 0x2d2c39a87211732 0x5aa17ac36d0e66 0xbd439288930ce6) (w 0x1ccc39a872b0e42 0x31461b892682d7 0x5ac1cec72f06fb 0x1cba0b5c36d1696)))) (q (q (q (w 0x2d2c5cc82f5006e 0x1c941bd839c806f 0x1cd4390816b006e 0xde1b687331696) (w 0x5ae1b6837d1695 0x39461882dd0dcd 0x12c2072c069034a 0x34020d2c4730716)) (q (w 0x1cac39080e50ba6 0x2bec54640e58e6a 0x3bc07587230056 0x394392893b00ea) (w 0xc641ff81a51326 0x1cd4390830d061e 0x3961df80330782 0xe1c256803d08cd))) (q (q (w 0x100201ec34f0702 0xe3c1c584af14b6 0xd3408740eb8702 0x2b34072803d01d6) (w 0x1a3433986810d12 0x1c9c2f6856d1126 0x1ccc5a587350e42 0xcc01b873906da)) (q (w 0xde0b5872f077e 0xf606180bd0d09 0x1a0434483210805 0x1c8c44980950ce6) (w 0xdf4090872f00e2 0x24ec39287350e42 0x100c3974095986e 0x261c34084ab06fa))))) (q (q (q (q (w 0xdc04a80d71126 0xdb43998b4b007a 0x1bec2ea873a806f 0x24ec3928395043a) (w 0x2d2c39980f106da 0x276204ac0370e62 0x174439c89b109aa 0x10442ea873b13c2)) (q (w 0x135464340e58e5e 0x27842e88b7b0e72 0x175439387250e76 0x1cbc392872701ca) (w 0x3ae2e7803281cb 0x25439e80e51245 0x2694030893b0e4e 0x3c41b6803d107e))) (q (q (w 0xde01b87311696 0xda01ec24714a1 0xde1b68b4b06fa 0xefc39884231059) (w 0x176a04ac405080e 0x2c8c60a40e58b02 0x10e4385410f8f92 0x69617782f902d7)) (q (w 0x10e416ec9ff0061 0xd4429e42f58822 0x19c441643218356 0x177452f434f90ba) (w 0x1bdc357853712ba 0x21ac0ef437b869a 0x188c310831b0cae 0x1a7c1a68607035a)))) (q (q (q (w 0xe2452c439d8dea 0x267c1a7846f1076 0xe74021803f14ee 0xf141df83bd103a) (w 0x15242a6854f06f6 0x1abc129853710c2 0x224c37b86070d12 0x1764263882d069a)) (q (w 0x174c01985d710ba 0xa7c426880910ae 0xcac4f7425383e6 0x401f834f070e) (w 0xd34296884d1012 0x2a1c38e4001905a 0x77c1c3839300c2 0x188c31086570626))) (q (q (w 0x15344308001035a 0x7cc426880912ea 0x14dc0ea88930ce6 0x1bdc3578a9b069a) (w 0xb345d8432b905a 0xadc2f48bd1059e 0xe9e1c4834e873b 0x15241a1857b1692)) (q (w 0x213c32785e710c2 0xeae296856d0dc6 0x19432b8313070d 0x40d686230c42) (w 0x1c741d585e30b42 0x11d423d883b08ba 0x213c426880917a2 0x224c33981f31016)))))))) (q (q (q (q (q (q (q (w 0x734416834d103a 0x627481991762 0x2a242bd8061074d 0x26ec43085490686) (w 0x213c5d88001149e 0x664296856d0dc6 0x2a421d83668003 0x288c1c4830d1076)) (q (w 0x202c427834f070e 0x19414589168153 0x2184037871d0152 0xd34296854b0a9e) (w 0xec3e78261105a 0x4740238a9880cb 0x1944dd846f17a2 0x94412a82730d26))) (q (q (w 0x160c1ce82b50002 0x13540cc83230656 0x19cc2c0829f0a5a 0xf142b686e31126) (w 0x20b41df881d077a 0x1ed2000c25309d2 0xe64465406580f2 0x20b41a785a10712)) (q (w 0x8140ce885d0bb2 0x1d438e85d700c2 0xc7c5f08bd080df 0xe641cb88611076) (w 0x41a7895d0712 0x174c01985d9105a 0x213c030806f04a6 0x175c032885d1016)))) (q (q (q (w 0x1ef2000c0750e3a 0x28ec2dc40658896 0x198c3d082950532 0x1f8440987e280df) (w 0x47603084e68153 0x297a0cccbad10b1 0x26ea0d6c3bf0b36 0x2b620e6c47b0aa2)) (q (w 0x9460c582470512 0x2662129c22f177d 0x16ac019431380ce 0xc8e2cb8032863f) (w 0x16ba195c4cf0065 0x16042d843438b02 0xe762c084d4869f 0xca1d3c5950065))) (q (q (w 0x16041ea43ab8b22 0xef62d480328773 0x29821e0c8730065 0x160451c43c58b02) (w 0xf362c089e28797 0xca1e7c5811639 0x160457543d5937e 0x97e2c0825e87af)) (q (w 0x10220bac58102e9 0x16b401943eb8b02 0xe001803287ef 0xc721fdc5810f39) (w 0x160453c431d8b02 0xc9e2c0832687ff 0xca200c5811545 0xfa401944079906))))) (q (q (q (q (w 0x10262c08be687d3 0xca02dc58100b5 0xf4c01943ed87da 0x103e2c08b7087a7) (w 0xca211c5811021 0x1d1c01940918122 0x10a64328cd08067 0x1f8a21bcbff18a5)) (q (w 0xd346284459912a 0x117e5fc8b8c88bb 0x35c231c47d1189 0x175c34b88df1a0a) (w 0x11ce07e80c50202 0x2e4248c28d0e45 0x1daa24bc0bf018a 0x133e05f84cb818e))) (q (q (w 0x186a26ac0c5092e 0xaaa239c4d508e6 0x38423e82c5156e 0x8c4116800e89ab) (w 0x13ce52987008463 0x1403b81c114d5 0x85467686948a23 0x186a298c8b30966)) (q (w 0x13443a4453b80a2 0x40c076854d8f7e 0x1bdc26389068b03 0x16845fb85388b07) (w 0x7122c8c6f70d5e 0x20b20e2c1c90a76 0x164229dc81f0836 0x179a2cac19d0a92)))) (q (q (q (w 0x2ebc52882bf0b0a 0x1bdc37186af0a72 0x15242ca85d90ada 0x1c2a2c2c541033a) (w 0x27ec2088595864e 0x2ec4e5883512ca 0x37a05dc8270ffe 0x314441a87830536)) (q (w 0x2ec42e8c4b08ea 0x209c3ff854909ca 0xa4406f40bb8bb2 0x11d462888350f06) (w 0x176441387ff1896 0x27ec21f89648b2f 0x272c41a85950822 0x2ec3e4859710ba))) (q (q (w 0x15743ff854909ca 0xbfc2c285d9104e 0x7944888371060a 0x28f442e40bb8a82) (w 0x20d42bc841b1376 0x205c37c841113a2 0x176448888270176 0x1614428854903ca)) (q (w 0x2f3441340bb8a82 0x11b418283b886e3 0x7942a0855f1222 0x24c1b88051001a) (w 0x224c34081e50392 0x31c3e443718a82 0xdc43f08a51048e 0xd6c0ce88510176)))))) (q (q (q (q (q (w 0x184a05dc5410b0a 0x13ea101cad30406 0x16843eb42a38546 0xac404f827c86b7) (w 0x80c1828343055e 0xbec2ba8b330282 0x71c151851d0cda 0x24442ae80bb073a)) (q (w 0x7942a0892b0392 0x39c0f281c4813f 0xf4a04fc541013e 0x1d6a05dc4070daa) (w 0x1f7a0e2c75d05aa 0x15c20f2c7e105aa 0x1a04449427d8942 0xabe37c87c68547))) (q (q (w 0x1f62158c0c51985 0x26121a1c7e3168e 0x1f021b8c7d91612 0x1f2a1e9c7cb168e) (w 0x2df2203c73d051a 0x4944da44a1986e 0xd9c21d87c0824b 0x14763a48411136a)) (q (w 0x1d24208812b1369 0x37c091851c8a83 0x15043e084390876 0x120c0fd451d8e92) (w 0x2c465d876a8a83 0x4a43938705016a 0x252c245894c8253 0x1dca2aec7c50f76)))) (q (q (q (w 0x1dac0d58019061e 0x35c2c080ff0556 0xedc3b487c308da 0x1d243db82c50f92) (w 0x122c2ea85d90aba 0x1eec3e2894b06ba 0x1804344856d0dc6 0x27fc3df84030bda)) (q (w 0x10445bd88930d02 0x26d20d5c51d0062 0x6ac3e081250252 0x1d2420889ff0f7e) (w 0x147401888930d02 0x4a603c82a0824b 0x12144f5841f0f95 0xa543b385e708de))) (q (q (w 0x1da41b384430596 0x1d243dd87c50f72 0x1b5c2df818f0dc6 0x14740188bd90ada) (w 0x6ae20881250f9e 0x36c6608afd0f6d 0x10444da84830a82 0xc42b686e30e92)) (q (w 0x36e09287cf0a3a 0x36e06d81ab0f81 0x224c340843b05b9 0x28c1dc41258822) (w 0x1efc078846d022e 0x2f841b58373024a 0x11244ca844314fa 0x36c3dd87c50876))))) (q (q (q (q (w 0xc2c1b982768147 0x2b34041805e822f 0x45c182843307ea 0x12344b784c10242) (w 0xefc5e0405f81e2 0x49601880839126 0x17c3df84110866 0x36c3e287bb0146)) (q (w 0x9b406281248357 0x1eec051805f0f7e 0x45c20880db0f8a 0x1f144b784c10356) (w 0x49605180db0f76 0x4944348c7106cd 0x36c3dd87c50146 0x49605a826c8147))) (q (q (w 0x35c66080fb0231 0x8401887cb0242 0xb2c4f980b90762 0x10dc3df8c5308de) (w 0x1f1409587c10f76 0x1c9c0938705006a 0x2c7a010c7490246 0x1f0421b802101a6)) (q (w 0x49c38287bb0256 0x1d2409187270f8a 0xd60368b7c8043 0x49c38281230e4e) (w 0x2b8459b40d38e92 0xddc04640fb90d2 0x314c01080d301f6 0x49c3e087270e0a)))) (q (q (q (w 0x1f143a4812b0246 0x49409040218f76 0x46201ac0350042 0x28c1c482290df6) (w 0x345c25f84c10f96 0x1eec3e281330f82 0x34e01a87050042 0x1124453834101a9)) (q (w 0x1f1409987c114fa 0xd438280210f76 0x303c3e740d381a6 0xafc3e480eb1372) (w 0x9743df87b7195a 0x11bc089848d0712 0x345c25f84c30f96 0x1f14099821b0f82))) (q (q (w 0x19c05580ad0f76 0x2e643cd80350e0a 0x48402680d301a2 0xd65be802101da) (w 0x2ae3dd87c517c1 0x1eec1d6803506cd 0x1c12010c0210f8a 0xd43938021025a)) (q (w 0x34619e86dc8043 0x1c9c01081310f81 0x311c1b34021806a 0xd63e287bb075a) (w 0xc2069c0a301d5 0x1f2c5e18b3d164a 0xe241cc84c117c2 0x224c3398a65070e))))))) (w 0x1efc06987c9069a 0xd438287bb0f8a 0x17e3dd87c500be 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1116995523670302840),(1,121510666362994),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,107212048482320),(16,12214255649),(17,126455515504777),(19,9150639005135377096731),(20,1040455773099180175),(24,14362787926),(25,136903694655602),(26,1013409982253768758),(27,123155503128600),(30,63225878470698),(32,100957481266341228285886534),(37,7158129430352400441490),(41,13624287371),(44,136901748514995),(45,1121516168143847539),(47,68010084059992335067824142),(50,75264044999738603382972561),(55,4237642503471791614455467879170672932505944098),(57,1040428282691068039),(61,648596970684858415),(65,63228026224727),(66,16711983320),(72,8892371100398534385778),(73,14362820694),(74,103372308143979643743690822),(75,56826155056903920744022155),(79,1941675),(80,66498742345067553988214924),(81,1013429225384730678),(84,8855491099954480889904),(85,8301971691855169167414),(87,56826155056903920744022156),(93,75264524655616365983866994),(96,9150666050926625734753),(104,75264044999736955122499741),(105,1058469622054305846),(109,977381185167450166),(111,123709487775768),(113,122407096840672632358789126),(114,128657491705971),(115,1532018),(117,1925234),(121,1035928528602734689),(122,1085491219684065304),(123,6899906541816393212043),(124,9529942058),(133,684626315781218328),(134,544998784414605372),(135,896339319089546933522122850346),(136,50031738830877),(139,4624934147330646503405674399219864),(140,100063209406518),(141,1794162),(142,100953940049995807583232080),(143,1013427026764472460),(148,9597673518),(151,53332219731985),(154,80273610948643),(159,873790146729820294),(160,873792345753075846),(161,131956428898385),(162,124804368777350),(163,123708548259985),(164,14905419600110310195234),(165,873791246241448070),(166,873793445264703622),(167,873797843311214726),(174,8412526041763293757582),(177,2089335797133173826439968242941962),(178,1558330689396105290),(181,9187514500331140169928),(182,10846928735012546469894),(183,1085491219214647472),(186,1040433780786274419),(187,824254950284402785),(190,1040438178832597130),(191,819750800968704134),(192,1035923583082487942),(193,1035927981128999046),(194,1035927981531652230),(196,7302553858654636807934968194465862),(200,72846414748439485005226118),(201,684626311486234648),(204,9150666053128802877545),(205,128103306305670),(210,1121522766153703619),(212,2170465435547780508135207559380998),(214,544998783407841367),(215,262473513392659557448776220682),(216,747805852612901954708832616486),(219,1058442131310518414),(220,111230030895666729744859183),(225,837765199746654346),(226,70730646652354481600380956),(227,1053937981860438154),(228,1053944578930204810),(229,1053944579064422538),(230,63779258458189),(233,1117015862554853409),(235,1116978477213294620),(236,3166841946426044148030950735705782375495737370),(239,58829979648070),(242,70730646787462470421659686),(243,1121528813870096557),(245,1121528813870252205),(246,11585037213481465929757),(247,1085481872090595501),(248,96722588838731328396943392),(252,3288653839),(253,544998783004925981),(257,75264524655623515695079595),(263,1711504762094714939),(265,72543814282076662012780625),(271,1585320401255989280),(277,2271877479334687806636249575604240),(280,8412526042863006523531),(287,19940712114008344720112716849116217378),(288,1666395090622799925),(294,69521647356570215791648968),(295,282280554095039643588122443794),(296,6368961373795883989433495669055534),(297,1085496714558021798),(299,8855446079355061403737),(300,70730425570687812417355823),(301,837769598330101906),(302,56826413423925238221193362),(303,69520097640894297032425587),(305,873792346491412614),(307,85772108505116),(308,111829881547431942942285874),(310,819741454247182390),(311,123616834501696630471065634),(315,8117522241875204046988),(318,7464223873909382567507512227364898),(336,1425454),(337,343),(338,255045874817356928055368753158),(342,517946396431958042),(343,69519949760647998655356982),(344,8265109705263225643104),(353,1711431637256331309),(361,12685099164),(362,517972787932479526),(377,9150639005135377670199),(378,103372345069028727178813531),(379,14794739153262386675778),(384,26391433527310),(393,8486322008206566809615),(394,9150620989089882620001),(398,1121528813869965427),(399,136905640812658),(400,1630361895557357579),(401,1099002567986659442),(402,117661167575174),(403,69521278381151396816289907),(405,129208120270962),(412,1044962122311344342),(413,136903627784393),(414,16711819465),(417,8855446063957603205152),(418,12282052632),(423,134704402956403),(425,1630361895557636173),(427,114906549280872),(428,9187491977384999534737),(429,8043618145048864440362),(431,2332742054721878788405403396096014),(434,1121528813870227632),(435,16644489368),(436,277331515939638287204440408098),(438,123155504037921),(439,2089335806503787954636727718780943),(440,67707889516590669651984416),(445,517972787597107282),(446,968360241749172248),(448,183623811153990),(449,183623811153934),(450,183623811121166),(451,183623408467982),(462,15705333875),(467,15235178610),(468,6368958896100940945218756199923752),(469,16443531378),(470,9187505493130475708561),(471,1085494517279613073),(478,136905641074802),(480,1058473471284658290),(482,981902930294153331),(483,170435509936178),(484,127005338452103),(485,134704403030131),(486,9187559539073843781747),(487,648584874647511056),(488,1044962122311319752),(489,8855446061758579916832),(490,8671014676764995158130),(491,9150395803062139527283),(493,1116979029653635192),(498,7932919673354252394550),(500,75264524655623512339390578),(501,837770147750289523),(502,9187564043226246914162),(503,959382731724595378),(504,16711917781),(505,13355951674953587712047),(507,8338887703498350567538),(509,75264487744115471537471603),(511,9187491977384731058291),(512,1103481976277581939),(513,188022394642514),(514,188022394642502),(515,131953610391664),(516,136904768389235),(518,1777863),(519,7505085835300621971024521898885170),(522,122408203798455938494070850),(529,1666451723256750181),(532,11142617126028152455182),(536,2434136767347830231678982132613144),(538,9187505488733838868674),(539,8412728727937257513105),(546,9187505488733100589209),(550,136905372786904),(553,1117015867454570648),(555,1116992775227015336),(556,1080966175620202557),(557,53332421509149),(558,1053928080953532491),(559,7342826558471408634656740676034656),(561,58829979230234),(562,12765664863547799822362),(563,1558296054712582170),(564,1558295504352788506),(565,85772108693537),(568,123314123386406113793802265),(569,14429937839),(580,1013429227600052344),(584,684627416971264055),(585,125909115576538),(586,1504264402646474766),(587,14429536311),(589,63778184716348),(590,12322888965331752443921),(591,1585333595798052896),(592,86321931624502),(593,14362001441),(594,837755302798901281),(596,1053921485226065969),(600,1585320401323098192),(601,1585320401323098144),(602,1585320401323032608),(603,1585320401054597152),(604,1053965467771551777),(606,104580385368306145383096346),(612,194620672491619),(613,968354193495605302),(614,194621209395299),(615,118206762106934),(616,114860719424482289627127837),(617,1062978720112394410),(618,114860719424477891580616733),(627,100953940049995807582715918),(629,208914994790459),(633,3394610782212584783901),(635,3579082722150455705617),(646,13208413748962376736809),(648,1058472368484507787),(649,931039717331005828323848421448),(650,13282196222757367775272),(651,13282196226605859799080),(653,62126433886240),(655,1860045476150861904),(658,1121528812326477993),(659,136904701403248),(660,74962293200719305290121384),(661,1117024664621424808),(663,13318999609771288756258),(664,3549773284930045095102916887576602),(666,2028481140682278259793357674094618),(669,9150593986729276547159),(672,544998783340470301),(673,1657386792527863855),(678,7708172398803540684155615067988022),(682,277331515939561726010775109666),(684,9187564045425672847533),(688,131957301805228),(690,75264524642111064458494120),(694,413),(700,1053962166686457949),(705,517973337956999210),(710,579424854020289055635369484460),(712,8486484121854327742506),(713,3959816224),(718,136904298914000),(720,59380809293866),(721,299615645351229325294250188834),(723,13724918087124272185396),(729,136355885252788),(732,114861530212025706394124336),(733,4464548965585208705056),(740,136904768684149),(742,1121530463204941977),(751,53332421509152),(758,432),(759,14351864145614343323654),(760,8264798946442770391065),(761,14315123789751604543522),(762,156546838469044241108595462569802571333638),(763,15089733908562725388294),(764,15089887040847405711394),(765,3449143),(766,4169446089802912104465),(767,2842939),(768,3547451),(769,11878752288),(770,3514641),(772,3186971),(773,123155772473377),(774,3514653),(775,960732748074450555184060088354),(776,14499591230488700059682),(778,14794739135668052885538),(779,8633913992795529773222),(780,3187043),(781,11745312907),(783,2150183023526277184971203076702218),(786,3350827),(787,9187505493132220842129),(788,74962293200719307437867208),(789,303),(790,3547439),(791,9187564041576375804108),(792,1657391190909968401),(793,113643491678320666228826199),(794,136351925338170),(795,75264524642039040540368928),(796,3547447),(797,74957828277907669257617432),(798,3350841),(800,32989308665882),(802,3416379),(803,13208332681418425950255),(804,80273610948709),(806,75264118786715999410110511),(807,63779258589244),(808,117657945710678),(809,12987052816778924843040),(810,3547457),(812,614091105974070521880817033358),(813,14942313105852063088706),(814,1035908187906162790),(816,1080944184179867760),(817,15052993570294320398402),(818,136901748514982),(819,6774587281134563412350251209130054),(820,1585320400987529296),(823,75264524628598619060584605),(825,3514703),(826,3187027),(829,8855491099951259574315),(830,3449175),(832,3514711),(833,1585329197751689248),(836,3514715),(837,702641815480746012),(839,9187519003930700144809),(840,3514721),(841,1116972981198831736),(843,1053922586415644778),(846,9187564043773922377900),(847,3449191),(848,3481959),(849,96768768565387),(853,13355960682153648021546),(854,3416427),(855,3481963),(857,132498466873425),(858,136351656935452),(859,136355146563690),(861,16644759734),(862,16644595767),(863,1657386792527921249),(864,916150590515426508145647042576),(865,238056146165792),(866,132502896615563),(867,3416435),(868,3449203),(872,297140974714950986839901093940),(874,15705358563),(877,3449209),(879,102814606016598),(882,463901001343385614),(883,32989308600346),(885,8043600124601765904416),(887,1117015867252990041),(888,8486484158686758821927),(890,420),(891,424),(892,517970588104065111),(893,62129588273200),(896,1414180314733232157),(901,1035946675981140168),(905,810742502202146832),(913,684627416971264024),(930,8892357587952868188354),(934,8486511163792654278743),(939,199027308847139),(946,9187564044322335940742),(947,1711434386572542012),(949,819735405792378934),(951,837749804301860922),(953,2332724718724998253256490438705158),(954,68915745429563624255717533),(955,1049465171511795922),(956,1414189110826254383),(957,981864992377716826),(959,1008886590141939808),(962,63779258597480),(966,347),(968,15101198429),(970,981863890114265121),(972,856725237389530740534217719834),(975,15101263965),(976,15089945614031377539106),(977,2028471242300489109506482273075206),(978,517245814935963457858698799384541585072162),(979,1117012562409168989),(981,544997684231667760),(982,1035945571703783440),(983,8892357587952800907417),(984,63140763971218915807341201539184787522),(1002,8265105217604838694970),(1014,8634112177563386011744),(1033,62129588412464),(1040,7505070978808051422927532427984912),(1055,14698127495),(1075,12322934004627232448586),(1076,1026942225639678146),(1078,202317723697169),(1079,4026925088),(1080,3088705),(1083,1121528813870080169),(1084,1117015867454570701),(1085,544999334170386520),(1086,53332488618016),(1087,53332220182560),(1088,9150548930945954291766),(1090,8634085085595334041626),(1091,13651108582383788974135),(1092,62129386676241),(1093,123314123386405015691821122),(1094,1058448728514674830),(1095,11142297321521979711530),(1096,8855419025868775497821),(1097,428),(1099,11142315338119512449038),(1100,4464621025927287398432),(1101,109962371203209),(1103,1121528814205984944),(1104,1044962122311065775),(1105,136904768675993),(1106,136904768757913),(1108,3121505),(1109,8560329705972183711912),(1111,963850593868234838),(1112,6715272446999947296814),(1114,3579078221850168655904),(1115,3481935),(1116,132506252411081),(1117,837755852756664378),(1118,136905372663977),(1119,284382826316084952122706882718765975769634922863804445),(1120,136354072821850),(1121,3481903),(1123,64080595611984007657504902),(1124,16712106073),(1126,463901001410535438),(1127,481941791085092944),(1128,9150593984536427307062),(1129,3416445),(1130,106394622792077815088644128),(1131,136354475720800),(1132,2892079),(1133,963869287847886934),(1134,14315123807345938333762),(1135,102814740168794),(1136,827016490278295077665666449422),(1138,1044962120432017583),(1139,1040432130981970062),(1140,8486484121853924925523),(1141,1080943082922696719),(1142,3221487645),(1143,1035930179346415677),(1145,487304290122605574901487157182466651111458),(1146,128653330300989),(1147,15503745190),(1148,13208413754460270682150),(1149,1085496168560664777),(1150,5608458770086332391440),(1151,9150670557827942449320),(1152,2040037),(1153,9187577558973267255464),(1154,3481969),(1156,123159933321309),(1157,131957301846188),(1158,11585037195888474431514),(1159,136355549462640),(1161,1163291),(1162,981870490875019297),(1164,132506990542897),(1165,11142315338119445266446),(1166,3394610777814538207261),(1167,1666398390298755122),(1168,1053944579265749130),(1169,16644243511),(1172,8892393616199057277072),(1174,103915594293390),(1175,96218677321870),(1176,9187564041576979849410),(1177,1121528814071259185),(1178,13208332681419566800943),(1179,4169446099148760940573),(1180,1657386792460812385),(1181,11745312913),(1182,13208918158718316372038),(1184,131951059410991),(1185,1711429987989159996),(1186,1657386792460615728),(1187,7895909108658951815200),(1189,9187505493132019597506),(1191,2434171436923296868801944423374882),(1192,8412728729038447247554),(1193,16711876713),(1194,129204361674891),(1195,15053052125886106181698),(1196,123709555286161),(1197,8633783371911648034922),(1198,58830046847058),(1199,8892357587952331268290),(1200,10335953035),(1201,1080992568462647392),(1202,1053965468308422689),(1203,15101264077),(1204,1117016417008984216),(1206,5387097863744825712655),(1207,15101296841),(1208,1711429987989159965),(1209,1080983763846643793),(1211,16175112241),(1212,1657386792527921199),(1213,981863889644036125),(1214,202317723688977),(1215,221199),(1216,2454431560583041301546289728946210),(1218,53332488683552),(1221,53332421525578),(1223,1630365194696540234),(1224,1121528813870252208),(1226,8412728726838417309849),(1227,132505110650929),(1229,62126366777376),(1230,8597218666330316988586),(1232,8486322025807343861928),(1233,981863890114289680),(1234,14698127502),(1235,1585329197751697440),(1236,1085494518957400233),(1238,282280555386464868729455443995),(1239,1035928531555983534),(1240,136905372664009),(1241,416),(1242,53332219789341),(1243,508963388580306958),(1244,66528171753532),(1246,53331682918429),(1248,1008885487811043375),(1249,1080947483117223969),(1250,1008927826593251472),(1252,136904567431383),(1253,616563661211475943816483635394),(1254,1035928531555958952),(1255,702640713217277984),(1257,108203325485551235583762519),(1258,136904701575337),(1259,13208990271837423026246),(1260,9187564043226314358984),(1261,152227352245898735853383168925775443311276603399633691749269512264),(1263,7158178969948368552070),(1264,3948067150367910387726),(1266,8855473083357954695207),(1267,15101296721),(1268,614085967264501865862003212471),(1269,8892357587952868163778),(1270,136905573965977),(1272,963870386017157263),(1273,15101239504),(1274,931039112868096016611281748041),(1275,1121528814205984976),(1276,136905574113449),(1277,53332421574688),(1278,13577884602226021564470),(1279,1540294300586934359),(1281,15101263953),(1282,106393515591103980252037152),(1283,62129588469840),(1285,1008908581313396769),(1286,1504258905759424519),(1287,2028456387322249135360833805762570),(1288,1657386792460754961),(1289,75264524642111067210186946),(1290,990895282651758619),(1291,481917599413043247),(1292,2028466291749516060051783729364998),(1293,1080987066341130273),(1294,9187564043226314383574),(1296,522467590057451549),(1297,1504255606821888014),(1299,175925820260384),(1300,27808651491857247890653210),(1301,136351925583930),(1302,837768498281513018),(1303,1666466560019808338),(1305,63140682836628136580608174587552268354),(1306,183624683593798),(1307,130872971751863002314694698),(1309,279807395206457740615961870370),(1312,9187564041576979857602),(1313,72846340947973834647601346),(1314,1058448728514699406),(1315,118761684885575),(1316,62128917282904),(1317,12483526717),(1318,188023401275474),(1319,1711431637659377756),(1320,3959832618),(1322,15200626076826045120544),(1326,916177787583101432530488442964),(1327,63779392733266),(1329,247605539200129040543652315146),(1330,100953939833753197487767566),(1331,136904768463029),(1332,7584178193),(1333,8486322025257252274310),(1334,1657386792259428400),(1336,1085474174569488529),(1337,1116992769656299574),(1338,130872971963532735295127599),(1339,1558304301117038618),(1341,14315123789751940145186),(1342,8412728729037172129949),(1343,14905419600110645796898),(1344,1080966171660525626),(1345,8302030241399103266870),(1346,72846045714490915384860847),(1349,282280555164959807612756787240),(1350,8633913992245169733770),(1351,100065759854608),(1352,616566986015765833424005963970),(1353,1085463728604979342),(1354,911198831170329072692273528880),(1355,1085496716772638891),(1356,12550643854),(1358,842273196279382070),(1359,62129588420650),(1360,1008925627972501600),(1362,235851083300934),(1363,1950085030084952078),(1364,1008924523830001760),(1365,106664641511558),(1366,8633913992245169840270),(1367,1080959577744703520),(1368,7158124910807975280774),(1369,119861196963930),(1370,8523413684433464967302),(1372,123155503644727),(1374,842269349196734606),(1375,1876088),(1376,63779392602162),(1377,26391433527334),(1378,1360113478899384337),(1379,1441184319505956881),(1380,12282052694),(1382,117659959230603),(1383,123323420558933362301485088),(1384,8486511180284925698087),(1385,1121528813870399654),(1386,119857036214362),(1387,75264524655623515695136942),(1389,1504258906229702670),(1390,1657386792259026961),(1391,481918149437308975),(1393,123155772080189),(1394,1504264404458881038),(1396,53330273763357),(1398,75264118800228997450621128),(1399,1504261105521393678),(1400,102816149790859),(1401,1085496168627437740),(1402,873797845257437327),(1403,8892204438074592379026),(1404,1040455773099180166),(1407,96768432914478),(1408,1008891537675518010),(1409,123159598211216),(1410,9150593952648576835612),(1411,9150566928848098377817),(1413,517946946456313882),(1414,32438747373585),(1415,1504261105521393734),(1417,1013422628717961364),(1418,96217066496016),(1419,106394622693016218626695200),(1420,119857237205085),(1421,1116971880478941265),(1423,1013429777423040668),(1424,6936818044912748806298),(1425,8634112154473641828406),(1427,247615514129579596624601300998),(1428,12618608894186114187351),(1430,121510666248348),(1431,123709689503900),(1432,15100256345),(1435,8412728724089973784721),(1436,11812593799),(1438,1085496168560730313),(1439,1896078671618916402),(1441,119856968712247),(1442,4243233078744013266991),(1443,62128917250080),(1444,96768431890447),(1447,8855378519866314449039),(1448,74959009283906837427200087),(1449,873798942822842502),(1450,1117015867252736089),(1451,9187564043223428407462),(1452,13208337187767973240879),(1453,131955691233424),(1454,1657386792460615727),(1455,96723216235194864068059168),(1458,96768768655499),(1459,68010047103451593574580358),(1461,128104850071694),(1462,3579078221850168655901),(1463,1121528814071316649),(1465,13087760490),(1466,1080963972637270070),(1467,7261716727097430492021553269448794),(1468,62126433763345),(1470,10268786742),(1471,136351656837136),(1472,8486313016408595423303),(1473,120408737923126),(1474,108203104088588605979025455),(1475,702640713217220636),(1476,990912328102002771),(1477,123155772538913),(1478,896341132625904374340834295882),(1479,16175112368),(1480,15705333939),(1481,8855446063958139985952),(1482,106664910217354),(1483,10537255051),(1484,11745337483),(1485,247606446115881703097323814922),(1486,32438814482449),(1487,136905574195431),(1488,873798944769065098),(1489,873798944769032330),(1490,8117414168678488023180),(1491,14020070494802264154141),(1492,96723215973965194959642656),(1495,8634112156672665083962),(1497,14698004619),(1498,14698274955),(1499,103371422700298190545748056),(1500,544988887064903712),(1501,91277847448039477437923375),(1505,68917073748281861346967709),(1506,123314123386405014953541657),(1508,124806650757288),(1509,1026919682631073959),(1510,1540294301392265303),(1514,12322888965331752198158),(1515,4464630029828141572125),(1516,1116992770998689846),(1518,9150292205975515480184),(1519,6912933975),(1521,127005875388591),(1522,1612345298024849446),(1524,1040455773099319471),(1525,96722588838731328396951584),(1526,1585320401255899168),(1527,13087727702),(1528,1053941280395296874),(1529,1085468127255666827),(1532,1008926170479853643),(1533,67707889381477186628796509),(1534,74961665921321318558793817),(1536,9150422813660022513722),(1537,1035926881885814886),(1538,1585329197751664672),(1539,9150620988537844391975),(1540,62126366629905),(1541,1396148323769171987),(1542,62476170260689333168994633921545535522),(1543,136904298741913),(1544,16711065689),(1545,747786514375157185341655736334),(1547,873798944836411558),(1548,132502896590993),(1549,50180425894264476946820393908281098274),(1550,14942313113000029519938),(1551,62126366654481),(1552,7248511035),(1553,297140974715081604424039538722),(1554,15571148995),(1555,508960090381312032),(1557,15052993577442286829634),(1559,837770148085809267),(1560,71946493676244855658828510660783128590),(1561,282280555275775397087943393307),(1562,1058442681200550027),(1563,10537279627),(1564,247617327739620402908436430882),(1566,36271648864101102147436578),(1567,127006680727726),(1569,1932094823784333338),(1570,8412728726287990104209),(1571,8412728714190879137937),(1572,202317723664401),(1574,62129386946608),(1575,100615784054812),(1577,8412728728487013326993),(1578,8633913992243559088263),(1581,1711504753773191228),(1583,10884029392041627942946),(1584,1441214006319906845),(1586,1711431636585504828),(1587,1396179110363324454),(1588,891425031574052344718489354278),(1589,810742502202245148),(1591,9187564045425673085073),(1592,9187505493131415535773),(1593,13355924648408021164079),(1595,132506252443793),(1597,111829881506892948957519927),(1598,594245071879327059109264850984),(1600,136351924568119),(1604,9150639005135377129515),(1605,777501306706093033125370069039),(1606,8855491099955487432747),(1607,381),(1608,1080947480969617441),(1609,1116978477548707933),(1614,8855139800492855271457),(1618,1360149213027319846),(1619,321),(1623,1040455772025577647),(1625,7896044216647773003834),(1627,106664910012554),(1628,13020618890),(1629,14698029195),(1630,53198934853679317580349574),(1631,1116971880478531599),(1632,517964540790104090),(1635,9150598488137800417432),(1636,981886983817895994),(1637,8117553800061904306330),(1638,8117553796209653702795),(1639,12765664862997775466522),(1642,8855274888140710928435),(1643,1504317181419773966),(1645,827018908129600988872463540271),(1646,69823804974943134240817286),(1647,8486484144393913065499),(1648,8855121769051915493463),(1649,8486466127797655748697),(1650,127005875372207),(1651,136905372786883),(1653,14497112150),(1655,14020070494802197045277),(1657,9150666047630171045977),(1658,9150593984536695742522),(1660,12322934004627232448526),(1661,102266863558742),(1662,12550791307),(1663,788210208736026657),(1666,102814740168732),(1667,1085494515534741673),(1668,335),(1669,199027308986435),(1672,1085491218274975889),(1675,8892357587951122882713)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577050 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2a640698c5504d9 0x19c3cd8121172e 0xd4382805f00c2 0x2a642d187b680bf) (w 0x1ee43b487c300c2 0x1f2c194846f0f9e 0x12fc53e848f12be 0x34e26187c50f76)) (q (w 0x220418c8b270805 0x1a043b487c30062 0x224c33983850706 0x3541e2800281ab) (w 0x12343df83290712 0x1f143dd84bf14fa 0x1f1a069c0d30986 0x35653289b70782))) (q (q (w 0x2d45cc80b10ed5 0x44e033879b01f7 0x330448f80990be9 0x26dc06a8319077e) (w 0xc40898383070a 0x34c33986c90172 0x1efc3e588930dea 0xcdc4af8329067e)) (q (w 0x29f4246848f0712 0x1f0c25f84c308de 0x1eec3e287b90ed2 0x2663e780350e0a) (w 0x19cc069c0eb14c9 0x44c08d87bf1126 0x17c22480ab0712 0xd438280990146)))) (q (q (q (w 0x100c50c840480bf 0x19cc34080d300c6 0x643b487c31126 0xdcc13b803104da) (w 0x252c220886906ba 0x1c14208844b0872 0x17c6388389006a 0x1f143dd811b0f7e)) (q (w 0x293c28f86e28033 0x11bc1c480eb0f92 0x19bc3e5811b0f7e 0x29f419f85c30b32) (w 0x1f143dd8c71097e 0x34200cc05f0032 0x17c63880190146 0x27f200cc7bb0f8a))) (q (q (w 0xa9a01ac5030a32 0xa3c013405f804e 0x1d2c09587d8804f 0x1d3c091872c80c7) (w 0x2ae1df895c8133 0xdc2068c3bf1581 0x2682069c7e70faa 0x227a06ac1510366)) (q (w 0x2fc5544113842a 0x1cdc0918758824b 0x1c4c0938c6a8357 0x1c74093876285bb) (w 0x196c3538512861f 0x11fc36d85bf0666 0x261437a887f06c6 0x13a456b87cf17b2))))) (q (q (q (q (w 0x104401087b90f86 0xe743e580a30f82 0x841c4887e8633 0xcfe05187c10822) (w 0xc5c0c485d51645 0xa5c61c43418f8e 0x1f0c4c8821505c2 0x192c01087b90ed2)) (q (w 0x196c35383410ada 0x1efc1ca838f0f96 0x1ee43e189fb08fe 0x21fc4c28363067e) (w 0x28c3e084110042 0xc42da86f50d3e 0x1f142228727086a 0xf9c52f433f8f76))) (q (q (w 0x30e408643418776 0x63c32d86a70a26 0x11fc5ec85bf0666 0x10443dc87690f86) (w 0x1f3c1b180a30f82 0x28c4fd87c086c7 0xdae3df80210822 0xe5c1bbc4a10e09)) (q (w 0x104405187c110fe 0x132a1dcc0db0042 0x269441f840b199a 0x3c41dc8453017e) (w 0x10444c2833f08de 0x28c3e080db0042 0x131c1b1433f86d6 0xccc17b867714ba)))) (q (q (q (w 0x21fc3e786db0b7e 0x1b243dc835d0f86 0x2f644c2847f0dea 0x8420887c113f6) (w 0x28c19f887907fa 0x10444fd87bf1706 0xcce05187c10042 0x1f042088021168d)) (q (w 0xc6459143638146 0x1f044fd87bf0baa 0xd8c01084110146 0xc644ed87c686d7) (w 0x1a7c19985b50f92 0x26cc35686f50d92 0x19dc60e86a706d6 0x27ec1b1838f05ee))) (q (q (w 0x261423f87c310fe 0x28c3e080210822 0xbde3dc833f06ba 0xbdc1aa855706f1) (w 0x1f2c1cb870500ba 0x1efc237838906c6 0x10444fd898510fe 0x28c3e080db0042)) (q (w 0x2e64267405d867e 0xbde02e80db018a 0x36c17b80fb08a1 0xcfc18282ff0146) (w 0x33fc3bf405d80ba 0xf42051c07700f2 0xf4a06dc30309c6 0xa4441640fb8042)))))) (q (q (q (q (q (w 0x20c39842f78106 0xcce36486f48633 0xcfe0a786bd0ed5 0x2c004817b15ed) (w 0x22341ce4009800e 0x36e27080da86ab 0x113c67383650615 0xdae47e870e86c7)) (q (w 0xde6399828d0f81 0x1a5a1dcc7a71075 0x3f446f8ccf069a 0xe721ddc78d01ae) (w 0x166c06843c18bae 0x2be21e2c5d90ef6 0xf121e8c0790782 0xeec15a823d04aa))) (q (q (w 0x1a5c5348526878b 0x412a8b15027e 0x175c1dd83c5056a 0xc4104807700f2) (w 0x25f4384420982f2 0x2d0a1e2cb730a4e 0xf1409f80b10106 0x299c2e380350822)) (q (w 0x176401886f7120a 0x2c4133427984f2 0x23021e2c9b908fa 0x1daa1e2c3c50162) (w 0x9e400083c5051e 0x82415b87750bb2 0x5e410380db1796 0x1dc03a83d102e6)))) (q (q (q (w 0x40419f400180f2 0xd9c05880b50242 0x2dac1ce84fa80f3 0x5ce22b8a4502e6) (w 0x5ca103c3bb0241 0x140203cc00100f2 0xe7457c802d805a 0x276450e89b082e7)) (q (w 0x5ec67e82068413 0x42eb803102e6 0x5e41aa8be882e7 0x6150800102e6) (w 0x3fe07f81030edd 0x2c2c66085e11581 0x250a0b9c247077e 0x152c2c1417b991e))) (q (q (w 0x9e661b88c6840f 0xdea1aaccbb118d 0x208c1df8c03098e 0x5540ad815911b6) (w 0x210a1ddc0db01ce 0xeee06383bb0bae 0x4b405e82790e25 0x554181815b0356)) (q (w 0x1fdc184830702b2 0x2e040ef41ab8e6e 0x138c2bb838901b6 0x56c0ac88db09ca) (w 0x143c1ab40db82aa 0x2414469806f0982 0xf9c23d85a51366 0x5ec32786f708de))))) (q (q (q (q (w 0x3ac42180db108e 0x208c3f9878109ae 0x30342f3406f857e 0x1b6c46984790486) (w 0x1bd44d989b91582 0x36e1df87f30f02 0xec411c8b991741 0x36c4238577171e)) (q (w 0xf5c5eb8759017a 0xafc3fb84e509c6 0x2404427806f077e 0x56446d83bb0fba) (w 0x1be411815502b6 0x86c2bf83b10e25 0x5640aa815b042a 0x1ba06dc4e509c6))) (q (q (w 0x36c423406f818e 0x240422b40db843a 0x77e0ac815502b6 0xa3c427406f80de) (w 0x176403742799392 0x9e406387c486af 0xeee13f81de84f3 0x211c0af88f9157d)) (q (w 0x21bc34f8977185e 0x13844508c030dea 0xafc1dd87c509c6 0x56413c88db0fba) (w 0x9e61ab815502b6 0x9e415080db10dd 0x46c1ab87dd057e 0x22840ef40db80de)))) (q (q (q (w 0xd5e06381de84f3 0xb7405e80c306a9 0x5640aa830302b6 0x1bc3fb8309060e) (w 0x20fc46342dd81b6 0xc241838303017a 0x1bc0ef82dd0fee 0x6ae05b81aa80df)) (q (w 0x77c03780db000a 0x26e416d887c80df 0x138c2bb8abf0712 0x11d4037883109ca) (w 0x1bc41885d91046 0x2a145c740db81ce 0x138c18383030aee 0x208a0efc06f09ca))) (q (q (w 0x150424d8759134a 0x1bc418884f07ae 0x56c0ac8155057e 0x28543ac42dd9202) (w 0x2db41a681a71452 0x208c249884308ea 0x20c416e811b01d6 0x22404382bf00de)) (q (w 0x2e3c1c482150472 0xb4427284e30aee 0x5640aa80db0fba 0x21e0ef82a102b6) (w 0x240455f83d70c65 0x15b436b835711b6 0x211c03788311806 0x5640ad8155010e))))))) (q (q (q (q (q (q (w 0x22ac0d5899a8113 0x55404388470542 0x13e427d802f0fba 0x9e404484e109c6) (w 0xbe04484e309c2 0x5ec23a811b1045 0x21c423806f1062 0x22601787dd057e)) (q (w 0xbc04480eb1085 0x11d42ec8822805f 0xbe017806f1062 0x2924208808517f9) (w 0x21c423806f1062 0x5540ad815906ae 0x2a94449402f805e 0x1c3c4d184b480df))) (q (q (w 0x1bd41238b3e810b 0x1a5c32e876f098e 0x23fc2ab8528810f 0x2a9a044c8ff0ab6) (w 0x36e56185ed0626 0xbdc01086eb0f81 0xbc18541558632 0x56e017899482b3)) (q (w 0x3a009c02f0025 0xbc3a2400f805e 0x77e01789ea8357 0x111213cc02f10d1) (w 0xbc54842d1805e 0xbde0178b3685bb 0x31c2181c02f18a5 0xbc6234307805e)))) (q (q (q (w 0xc2e01789508613 0x29f2189c02f1785 0xbc0ae4319805e 0xd560178c4482bb) (w 0x18ba126c02f0499 0xbc3ba4357805e 0xf160178d168777 0x16321e8c02f1395)) (q (w 0xbc5e543d3805e 0xfd60178a4287af 0xeb2205c02f15d9 0xbc50943ad805e) (w 0x10ce0178564883f 0x1eba21ac02f0cb1 0xbc498443b805e 0x111601786268887))) (q (q (w 0x10da224c02f1481 0xbc0324437805e 0x246017809080cb 0x8c2227c02f0cdd) (w 0xbc08b4231805e 0x260178008822f 0x308a017c02f06c5 0x193c0bd886f07ce)) (q (w 0xf9e015866486c7 0x152414789f71011 0x1ab41c08d0b0712 0xb8c44989b30ce6) (w 0x289a229c52d05ca 0x221a242c2bf04a2 0x1ff2245c2e705d2 0x122a247c45301d6))))) (q (q (q (q (w 0x122e24783338666 0x122c247c5d70fa1 0x1ba229c4530ffa 0xb9e3f482e705c6) (w 0x3aa245cd09070d 0x14da199c48f0666 0x1abc27783810d66 0x1bd437b869f116e)) (q (w 0x1fe417482e505c6 0xb8e19987fd08a6 0x263a1c0c1d10c3d 0xccc3fe86f70d5e) (w 0xb8c40082e905ca 0xb96208820e85c7 0xb8c3dc80c705cd 0x2b04608808285c7))) (q (q (w 0xba61e080e685cf 0x1c22199c33913a9 0x2d7a19cc7f10266 0x5621e0c56d0c96) (w 0x51e0a383031506 0xe544fe83d915a2 0x17e43d5850512ae 0xa3c3dd87c30f8e)) (q (w 0x4dc0c38c0703a2 0x230c48281ff03fa 0x8741e0826b0dee 0x51a0c3c2e306ce) (w 0xe4432d87c107b2 0x1eac0a4838d072a 0x1f3c3e381dd0532 0x1eec3b487c3152a)))) (q (q (q (w 0x9ac10e86f7120a 0x1ad20a3c2e306ce 0x266c63087e71532 0x19c5bf8147051e) (w 0x15b4325818700c2 0x1a42f741478782 0x243a034c2e300d6 0xa5c2fc4147828e)) (q (w 0x1e3c42282e308e2 0x61e41b8c910e7a 0x9c43f180d101cd 0xb240c382b904ca) (w 0x27d20c3c819094e 0x11cc15041d18a16 0x4f45f2878684cb 0x1d3440a4271826e))) (q (q (w 0x273c1cb836a8573 0x107425b438d928e 0xf061718a0e8723 0x1804170818b0751) (w 0x18ac44b44538caa 0x2f4058840688e3 0x123e5778858880f 0x124e4488c9d0965)) (q (w 0x10520d4c2e30351 0xb8c2fb441585c6 0x133e171865a8943 0x198a26bc2e311b9) (w 0xb8c2f744e185c6 0x139617187b089c7 0x28ea27cc2e30da1 0xb8c0b144fb85c6)))))) (q (q (q (q (q (w 0x142e171898082c7 0x30aa287c2e31839 0xb8c3d2451385c6 0x147e1718a328a3b) (w 0x22fa071c2e301c5 0xb8c5e2453785c6 0x156e1718c308aaf 0x222a218c2e30861)) (q (w 0xb8c0ec455d85c6 0x157e1718ace83b3 0x8fa1afc2e306bd 0xb8c29a423f85c6) (w 0xb8e1718c388a6b 0xf422b2c1270ebd 0x113c22443d1834a 0x6160c88184889f))) (q (q (w 0x25a03cc47300f1 0x86c2c94097801a 0x15d613387628323 0x2dfa2bfc1510305) (w 0x1c122c0c86f0452 0x1f2c3e487b70bfa 0x6d40f480568b07 0x6d613c8cca80af)) (q (w 0x1f240f4c28f10b9 0x86c03381fc84f3 0x16360bc8b568b0b 0x165608080ed1495) (w 0x10e15380430551 0x17b430082db054d 0x152c2d04597848e 0x96c19185b30a4e)))) (q (q (q (w 0x72434b877b02ae 0x5140ce80eb0236 0x96e0a082fd05de 0x91c37a85fb0505) (w 0xbac280815f0ede 0x282191c1450282 0x11bc23e868b016e 0x17fc23245a185fa)) (q (w 0x2dc05745a38556 0x2bc0708c4e815f 0xafc2d085a301ae 0x7842ea877b17de) (w 0x72c0e1815703c6 0x67419187bb195e 0x1dbc0a082eb028a 0x32bc07581ca8387))) (q (q (w 0xbac0a281c304b6 0x11f44ae41c38282 0x2ba12dc77b0d16 0x1dec1df825b01de) (w 0x1a5c0ab85d917de 0x39c0dd81e303c2 0x70a057c1410386 0xbac65781c70bae)) (q (w 0x2be0578141028a 0x14040d9819507ad 0x6561758ab5184a 0x55c0f984730001) (w 0x5140738195156a 0x2bc0e1814105d6 0x1a5c355877a815f 0x2fba0cac5d70bb2))))) (q (q (q (q (w 0xf43b541bb979a 0x1dec3b7865d0376 0x1abc0ca81cb0baa 0x67444986f70d02) (w 0xf6057865d0282 0xf407580e70395 0x7242bf8a8c807b 0x39c07c876e832b)) (q (w 0x22ba07cc061033a 0x224c34080c7179a 0x1dac48982ac8377 0x1ffc0df876f0376) (w 0x3e437b86af0d56 0x184057865d033a 0x3e60a0803d0ef6 0x6ee165853510dd))) (q (q (w 0x131c0af8be517dd 0x1a5c54681950d42 0x197408d85d50dee 0xf407c85d900c2) (w 0x1a2a07cc141015e 0x35c07886e7058a 0xe2456d88ae837f 0x200c405857b034a)) (q (w 0x2484345820703f6 0x1754237848d0d2e 0x6fc236811b013e 0x19740ce88930ce6) (w 0xbbc2ec876f01f2 0x70e0a080af05da 0x6fc401893b1251 0x175434b8921040e)))) (q (q (q (w 0xbec0ce811b013e 0xf42ec876f0cba 0x6fe0e18141015e 0x22ba0e1c3170915) (w 0x19741a681c308e6 0x175c34b80f9015e 0x71e0df877b007a 0x70c1a680eb0ffd)) (q (w 0x6fc3bd80f917de 0x726057865d0282 0x6541a68a231629 0x3e40e480eb0d2e) (w 0x1dec0e388930ce6 0x656057803d037e 0x2b6c49d83970e11 0x91c06b84cb115e))) (q (q (w 0x65415f8a510dce 0x71c3b788930ce6 0x3e4057865d033a 0x132a01ec141007a) (w 0xbbc17c816b0d7a 0x70c230806e82d7 0x1b9c0b588af062e 0x71c3b7865d057e)) (q (w 0x6fc3bd803d0fe2 0x6740a080af01f2 0x2be66a87ca807b 0x30f207cc0150079) (w 0x3014135816b866a 0x656325868d05c2 0x1a720dfc8a90969 0x71e6738519063a)))))))) (q (q (q (q (q (q (q (w 0x6520e4c7a109c1 0x72e2b9857103ba 0xa820f0cce50541 0x239415041b7836e) (w 0x96e05f82b083c7 0xbec1fe848919d5 0x75e0eb875e855b 0x1f62158c50f0291)) (q (w 0x20ca18ec83508e2 0x2e2a191c7150266 0x292c58543358172 0x23c0cb803888c3) (w 0x15ec4a04039811a 0x4b43834197842a 0x11ce60c82a088e3 0x31c06f828d0041))) (q (q (w 0x122e20386608913 0xa82280c2db1615 0x166c275420b8416 0x14d62fc84e089d7) (w 0x4522bfc2350541 0x1222056c0ad059a 0xcd619a81158172 0xdc1b6813104b5)) (q (w 0x45608a83350172 0x1dac05c828d06f9 0x30dc06280bf018e 0x2d4058895a84b7) (w 0x67c14082a6866b 0x156c03485f30c1e 0xb7c145828905b6 0xcd43ae437d8c5a)))) (q (q (q (w 0x129c4b284b90256 0x6c00e82d48257 0x7611782a08037 0x20ca0d9c1b30541) (w 0x27fc41643358df2 0xabe15787be8913 0x10ca25cc2bb05c1 0x19f4594455b9a0e)) (q (w 0x149415045a18dea 0x94616c82508a4b 0x122633e828f0911 0x35219ac335103d) (w 0x2d1c42940d5845e 0x1b1c057840e845f 0xefc1bd40af9366 0x15b4325848486f7))) (q (q (w 0x266c207c9b30c8a 0x4e409b8200890b 0x11ec23c83c08b47 0x11e646880fa8783) (w 0x2f5a23dc3bf1441 0x1dcc03745a5877e 0xd8e15f83628b53 0x1df44178837106a)) (q (w 0x1f2449b87ca8b57 0x1f2a2d6c7b70e92 0x1da43db87c906c6 0x253c11f45af8f86) (w 0x114e10b84528b63 0xafc2c981a70bda 0x80433d81fe8b67 0x1f6467a821e8403))))) (q (q (q (q (w 0x289c43885be8b83 0x15ec2bb82150a06 0x265c2df45778b36 0x1ba432a86db144e) (w 0x15dc2a485e70dda 0x164a2bbc59b057e 0x15ca229c5ed08a6 0x2c3a0cac395032a)) (q (w 0x13742b745bf948e 0x120425a45cf89b6 0x155c2af44b58716 0x155e25a82930bf2) (w 0x192c25c86b90329 0x16041818366832b 0xc0e3a487cb057a 0x32bc15044b98032))) (q (q (w 0x174e32988d48ba3 0x15647380551519 0x176e26d84dd0d7d 0xb0e27c82c30bf1) (w 0x1e3a0f0c21503c1 0xa8227cc137194a 0xb6c2dc4435886a 0x1f843f1854b043a)) (q (w 0x15b437186b90fce 0x243c14782f28b73 0x1776442881e85e7 0x178640f8bf9199d) (w 0x147a2f1c4771239 0x177c4fd84250856 0x10962b686e308ea 0x10ae0d1854f0a71)))) (q (q (q (w 0x76e0d181db0a71 0x1fec3ad83c50e71 0x13bc2de8bde8a3f 0x216229cc4c7062e) (w 0x33ea0ccc1990ae6 0x15442a98149082a 0xa5451586350532 0x1f8c43d85050f0a)) (q (w 0x166c3ed876d0fbe 0x16f614d873c8a9f 0x179626f84dd0bcd 0x17be42b8bcd1059) (w 0x1842fac34d0385 0x17ee2ef87d68bef 0x17222fecca717d5 0xafc503864f0a06))) (q (q (w 0x15ee04f857a8b93 0x26c22ffc215038d 0x1ddc2e1443d887a 0x17fe2ff85928c0f) (w 0x103a309c05d0899 0x72c437461d9082 0x28ba0e5c56d0d72 0x187e38585c7076e)) (q (w 0x4e409e8a9f0f15 0xebc1ea83e8827b 0xc2a11ac519046a 0x25ca1d7c4bf12b2) (w 0x27b210fc4b7043e 0x11f427943d5877a 0xd861b087a287d3 0xebc22284470615)))))) (q (q (q (q (q (w 0x13044b783b48617 0x4ae0958834875f 0xb0612182c115bd 0x11163ef8bcd0fad) (w 0x166c21242a38546 0x111e1df898a884b 0x199a23ec5c10fad 0xe544d383170bb6)) (q (w 0x17ea25bc4190826 0x2d434944f39502 0xee420d821e8b83 0x140c50345d38ba6) (w 0x16fc52e45c38b86 0x19d42e1859914be 0xd4c30f832909ae 0x2a044d3841107c2))) (q (q (w 0x1f6c3f18baf0686 0x1b2444986910ce6 0xff44d986ad0dea 0xd4400d85a88653) (w 0x33e44d38419146a 0x1f8c1a1831710ce 0x1a4433987db0fbe 0x1bd434f82711126)) (q (w 0xd0e28885c08037 0xe5405a8cbb0cc1 0x13543af43518286 0x16a62ef87be89af) (w 0x13242c745bf8baa 0xb1462d89b48b83 0xb162b686e30906 0xa4639482910fcd)))) (q (q (q (w 0x120e38f84d10e61 0x170e3a58c011369 0x188637f84d50e19 0x1ca43838c01025d) (w 0x1d2c1cb89bc825f 0x134441646238e0e 0x1844db46278fce 0xc4c45c83188c57)) (q (w 0x10544ff43138356 0x6b40e684c90d32 0x1f8c3f387d70b36 0xa820d6c8930d02) (w 0x7cc0bf417182e2 0x7060e082a082ff 0xa820e6c20d0541 0x8cc150420d8422))) (q (q (w 0x8ce0f982388423 0xa820dec1bd0541 0x1dc150417982f2 0x1d603a82a080ef) (w 0xa82102c2050541 0x7cc0c0422d845a 0x8e649682a08303 0x22aa20ac9550541)) (q (w 0x2ac4150462f83e6 0x18fe0f98ab48c67 0xa82025c04b0541 0x2c54150464395ee) (w 0x195e5b282a08ca7 0xa8232ccba10541 0x7cc3b2465b9746 0x198e59c82a08cbf))))) (q (q (q (q (w 0xa82333caf50541 0x239c150466d95e2 0x19c645082a08cdf 0x273233acc170541) (w 0x2d3c150467783e6 0x19ee49782a08cf3 0x97a33fcabd0541 0x7cc4d7425f83e6)) (q (w 0x186e30d82a08d0b 0xa82343cbf30541 0x7cc0114695986a 0x1a760f98ad68047) (w 0xa82039c0730541 0x2674150468f8d1e 0x1ace49d82a08d57 0xa820aec15d0541))) (q (q (w 0x1b1415046a38d46 0xeee1dd82a08d6b 0xa8235fc9a10541 0x2f8c15043d387a6) (w 0x1b1e0f98aae8d8b 0xa820c2c1f30309 0x29c415046cb97d2 0x1b4e54982a08da3)) (q (w 0xa8236cca6b0541 0x94c15046db9732 0x10a60f9842884a7 0xa820bbc1770541) (w 0x14c415046dd93be 0x8c611882a08a63 0xa8206ac0d50541 0x144415042038406)))) (q (q (q (w 0x2600482a08a23 0xa821e4c3c90541 0x28c150407980f2 0x1b8655682a08147) (w 0xa8230bc6170541 0x15c150458d8b1a 0x156e2ad82a080af 0xa820f9c1f3187d)) (q (w 0xfac15040918122 0xd0e1a182a087d7 0xa8202ac0550541 0x2ed41504235846a) (w 0x2c00880f88543 0x128e08a84a281f3 0xb9a291c52302b1 0x1d457f42e7877e))) (q (q (w 0x2c436d876e8dd3 0x11dc53b46eb816a 0x4544f881208ddb 0x131463d832a8de7) (w 0x6ae00181aa8657 0x1122262c44b12cd 0x38c0a4441f883e 0x2c405186328e07)) (q (w 0x1c260988037016a 0x3aa389c2b710dd 0x2184426852d090a 0xdf6605837c8e37) (w 0x1c6c058834302d2 0x17b431c86011246 0x1f9c3cb884d10ae 0xce21a1c27f051e))))))) (q (q (q (q (q (q (w 0xce638480f908e6 0x2c43bf47098a22 0x103c075471b816a 0x1c24392c84d0a5a) (w 0x9fc3f3883b0686 0xe841584709851e 0x164c43f89850442 0x1c7403a89a48563)) (q (w 0x27ec1588763105a 0xac64268797136a 0x1a946348c670999 0x183c10b86190c22) (w 0x1e5c2c9828b0512 0x17b431c862d109a 0x18041be86f50d3e 0x1c2460385ed0c72))) (q (q (w 0x1f9c3cb884d10ae 0x9fc1a18563051e 0x7540d744cd8a5a 0x75605a8660835f) (w 0x1b4428f81270e29 0xec438a40cb8196 0x1fec10a821b02de 0x183e1e2830e8a3f)) (q (w 0x133439289230da2 0xd0c147880b0fce 0x186610a8d108c23 0xdf415f85931752) (w 0x17b432586390c02 0x9fc3088c070ada 0x202c42687970fce 0xd0e2668343051e)))) (q (q (q (w 0x2334447803f0701 0x162a01fc76d0fbe 0x15c21bec4df09b2 0x94402182a7035e) (w 0x14b416d828b0512 0x6be12386010712 0x146c1458289007d 0x18b43ed87e3043a)) (q (w 0xf64218403f8bda 0x1f642ea84f284a3 0xf661be840e8703 0x14b4207c6f50d92) (w 0xe061c08431848e 0x13364cd89e50505 0xfc2f682470c72 0xe06296827f0702))) (q (q (w 0x2d438388bb0d65 0x1f6450580630266 0xdb405880a289b3 0x137e35981210147) (w 0x136415f8b0b01ae 0x13ea308c3810ae3 0x2d642a186690a0e 0x1f8c14582891502)) (q (w 0x128c3b687d90fbe 0x15b435c868d0702 0x13ee30886f50d3e 0x138c34d83c30b81) (w 0x59c1e1c5f90be6 0xa0c145828902d2 0x29440218139033e 0x13ec123837d057e))))) (q (q (q (q (w 0x1bd431c86010d92 0xe0425186110bda 0xcf41fd43818a5a 0xfee21c859d097e) (w 0x1f4c1468c0f0e51 0x16761c0834309f7 0x1674207c247081d 0x1754151459d8a5a)) (q (w 0x270a2e0c59d0946 0xc1c0d7848b016a 0x6be13f8511075a 0x1acc2358bcd15a9) (w 0x292c58580d719be 0x184644986810946 0x6bc3fd8bcd0fdd 0x1b241be85d50c22))) (q (q (w 0x224c37a86b90d02 0x1704123856d0bda 0x9fc2ce84a30a22 0x13320d7c3810686) (w 0x91c2f6863904fe 0xfe0d7852d007e 0x15442cf85070a69 0x17ac2f485730aa6)) (q (w 0x12fc261846f0712 0xa2c14487290896 0x1f8c10e828d05b6 0x1ae43b687db0fbe) (w 0x1bc2266c56d0dc6 0x38c22584bf0c9a 0x5a40b381490e72 0xa0c146828b0512)))) (q (q (q (w 0x29445858139033e 0x1334123837d057e 0x1bd431c86c9007e 0x9fc1c081af0bda) (w 0x308201fc0eb0686 0xc243af41498aaa 0x11d417289fa835f 0x172a172c56d0dc6)) (q (w 0xe0616883d50a46 0x111e3ec84470fad 0x1c1c2bf8a9708e5 0x1f642fd8389072e) (w 0x1972266c03f0baa 0x1332291c0b50162 0xda266c52d081e 0xce438d8535851a))) (q (q (w 0xfc13f8511099a 0xa3412844cd81d6 0x104421e870b064e 0xa8c4fd838f0062) (w 0x1f6c3eb85fb096a 0x15b434685b504fe 0x7d60fa828284a3 0xc9e1238a510b26)) (q (w 0x9462f6863904a2 0x9443ec8ad118cd 0x17b431c827f0baa 0x946266803f0686) (w 0xa240b387030de1 0x67c58582830516 0x91c52882bf0272 0x9fc2ea8423088a)))))) (q (q (q (q (q (w 0x224c34085ed0c72 0x128c08a86f50d92 0x1f7a128c4cd04a2 0x94407544cd926a) (w 0x10f4126844884a3 0x110a126c7d30872 0xc4222c4450fa6 0x94401f827f049a)) (q (w 0x9361a188930d02 0x1b24126824707b1 0x29421ecc52d0dea 0xc9c12641f583ea) (w 0x3ac1ec85ed0c72 0xd0c222803e849b 0xc9e12684a304a2 0xc9c13f85110c21))) (q (q (w 0x9342ea88930d02 0x111617387ee87b3 0x91c1ec8551889e 0x128c4498681064e) (w 0xd0c128824d0baa 0x5a41414327807e 0x17b431c8cdf07b3 0xafc2a88b0b048e)) (q (w 0x128c19382a3048e 0xfc128824d0baa 0x320201fc0eb0686 0x6b2126c52d081e) (w 0x128c274852d0baa 0x6b601f824d0fb6 0xa0c037801f01c5 0x31ec26486990a02)))) (q (q (q (w 0xa3c3cb882d077e 0x128c274852d0baa 0x1bd436485ed0c72 0x35c35940e3848e) (w 0x934071803e84a3 0x29408340e3835a 0x45423586b3159a 0x2d40588692835b)) (q (w 0x1cc13143278db6 0xdb42bf84730d66 0xd0e36d83390e36 0x132630586d11715) (w 0x38c01f824d0686 0x9fc1e28366849b 0xefc05c80308687 0x248c21d882d07d2))) (q (q (w 0x91c1a1828f0ec6 0x934071827f1902 0x9364bd875281c7 0x289a071c6bd01c5) (w 0x17b4325863903ea 0x38c64082470ada 0x59e0b3828283eb 0x10c141c19f0785)) (q (w 0xafc528828b0512 0x59c1be828f0f2e 0x1bd431c86010d92 0x91c251852d0bda) (w 0x13a4071827f1456 0x38e075803f03ea 0x1b8c20c84130a39 0x15b44fd85df0b26))))) (q (q (q (q (w 0xcce290833283eb 0x227c19e857f0765 0x3e42a3434393ee 0x1f621d9c2f105da) (w 0x14b420783c389e6 0x1acc06b864087d3 0xb9c40f82bf0f2a 0xfa426c82470946)) (q (w 0x20a2173c5d501c6 0x1bd4364837d090a 0x4e414143e9848e 0xa2414582a70086) (w 0x1b240b3837d05b6 0x17b437a86390c02 0x5220b3c2470946 0x1e3c0cf82190512))) (q (q (w 0x2fb4528859308ea 0xf0c12383e91336 0x15b4346852d1726 0x6c40b085148293) (w 0x157426786250d4e 0x31341a485530832 0x11d42a186690962 0x1f5c5408447043a)) (q (w 0x108c0b387e30fb2 0x1b240a481150946 0x1bd434686b90c5a 0x14b4173856d0bda) (w 0x38c2da803f09d2 0x104422641498baa 0x5863ec87d713f6 0xfc07181490baa)))) (q (q (q (w 0x6c623a8636833f 0xa0e226843f1685 0xdcc153ca671749 0x1cc44fb83430ab6) (w 0x824146853f0a8a 0x6c423789090506 0x2ae20d8c5190c6e 0x1b0c36642838172)) (q (w 0x82429f832b113e 0x6c440f82830062 0x175401f827f033e 0x182a0cfc0e30292) (w 0x27141b9836d054e 0xd0c239855b067a 0x82429f854513ee 0x52428c819f022a))) (q (q (w 0x11320cfc0e3007e 0x5820d8cce705a2 0x1754071803f0bfe 0x31bc38341618292) (w 0x1f6450581330362 0x13a429681668363 0x5240cf81610362 0x1020b0c0e3007e)) (q (w 0x10633584e1065a 0x8dc581834f173d 0x55c0a481eb0ab2 0x52601f80e302c2) (w 0x149a0b0c4370e0d 0x14b43fa87d3090a 0x5220cfc0e3007e 0x1cf20d8c0e309f6))))))))) (q (q (q (q (q (q (q (q (w 0xa3438086c7035e 0xfa430082bf1336 0x6c412384310bda 0x524296819f0baa) (w 0x146416e85ca833f 0xfc0cf81af99ce 0x1ca20cfc0e30292 0xcf423883b5098a)) (q (w 0x6c63e98307075a 0x6c425287d3181d 0x8de06b850083d7 0xc644b3844b022e) (w 0xeb419e83b516b6 0x19e40904283860e 0x112c06b89670986 0x292c0d68b2f0c82))) (q (q (w 0xa9c2228282854f 0x7ac12384a304fe 0x38c0a485d5033e 0x13a429681eb02ce) (w 0x67c0718149007e 0xfc0718149035e 0xca4018403f81d6 0xfc3f0827f0036)) (q (w 0x118200dcc810fb2 0x2e22071c0d701e2 0x5262c7834708de 0x59e01f827f05e5) (w 0x15b434688c91809 0x1b24263858b0b32 0x5aa0cfc2470dea 0x65414489390446)))) (q (q (q (w 0x1ae409e819f045e 0x5ae2da861d0ada 0x138c2af83311419 0xf7c04d8c7d0456) (w 0xa2414585f30bf2 0x163c2c583211616 0x131c15f81db096a 0x5ac3c788530b26)) (q (w 0x19cc2b6868d02ce 0xdf44d986ad1126 0x91c30e86f50d92 0x30820b5c01b007e) (w 0x258c3f68b8d0292 0x1bd436480e302d6 0x91c01f89b30d5a 0x5ac22f41498036))) (q (q (w 0x1ab400d81490c3a 0x48200dc03f1366 0x50c2734149846e 0x19cc0a4806100ea) (w 0x137a0b5c1151126 0x6c26c816b01c6 0xb1c5cd401b807e 0xa241118a6282d7)) (q (w 0x263c022816b10de 0x1f843f1828b040e 0x1ab43ed87df175e 0x1cea022c03f1366) (w 0x307c38a416b851a 0x67e237820e832b 0x6be371844b097e 0x6bc146810b0b25))))) (q (q (q (q (w 0x38c359856d02ce 0x1cf20edc0450036 0x76c487828d035e 0x6c2b6827f008a) (w 0x7ae21c860683b7 0x1804147805f1615 0x17e123803f0bda 0x13bc5a185030b99)) (q (w 0x7ac0188269062e 0x163c2c583b70b32 0x1b2434f827f098e 0x5ca0f5c2470dea) (w 0xc4412819504a2 0x9fc0b383fb03d6 0xfc0ed861d0036 0xfec4874045808a))) (q (q (w 0x9fc0ed8045015e 0x2082022c01b007e 0x1d427388e10732 0x12920b9c14900c2) (w 0x21b43838065075a 0x1f8c2a58a2b0546 0x1ae413f87d30fc2 0x128c00d803f0ada)) (q (w 0x26dc38b401b808a 0xa2411f806590a2 0x4a4245813d05be 0x38c0a486b300c2) (w 0xdf40b385b50542 0x6c37a86c9048e 0x38e01f80450946 0x91c0718173015d)))) (q (q (q (w 0x11408a84a30036 0x1b24449867304fe 0x165a00dc03f0dea 0xdfc1004045834e) (w 0x1f8c0b48647131e 0x18b43ef8baf0fc2 0x1ab437a869f0bda 0x2be00d803f1366)) (q (w 0x91c071c1a714a1 0x5cc1ec885082e7 0x18e400d80af048e 0x1d8a00dc03f0bda) (w 0x17c49182bd064e 0x303c06f40af851e 0x1d405141db855a 0x1acc07f83c28147))) (q (q (w 0xa343838729016a 0x15b435c87d91422 0x7ae3f1803f0fc2 0x7ac100c4fb1901) (w 0x6741e381cc83d7 0x18e42c98a51042a 0x7360f582470bda 0x21b4252816101c9)) (q (w 0x1f8c2a58c810362 0x15b435c87d30fc2 0x5860e68571007e 0x91c0a483c70051) (w 0xe742f6863902c2 0x73408a801b007e 0x6c609c84f882c3 0x7362a582c904f9)))))) (q (q (q (q (q (w 0x87428d828f0512 0x13a43b687e10fc6 0x5842b686b90036 0x121442c401b807e) (w 0x1bd4364824706fa 0x180400d82470ef2 0x6e01f81610bda 0x874054c0a90fb1)) (q (w 0x81e3f1803f02c2 0xc1c252844b0985 0x81c515822b8fa6 0x1f843f18b5d0712) (w 0x6c2b686b904fe 0x4aa103c161007e 0x58401f801b01c6 0x1cea071c207048e))) (q (q (w 0x1ffc179828d181e 0x114071803f04fe 0x6e0b082070036 0x2612022c3e30b4d) (w 0xa2c37182e309ca 0x146c2b6839f0736 0x152c147821d0df6 0x1f6c3b6801b0fb2)) (q (w 0x7ac3f1803f0fc2 0xe241838a4a81c7 0x1f843e986fb0a36 0xfc14787e7043a) (w 0x38e3f181eb01c6 0x1c1c10a819d0dd1 0x46c43686fb06b6 0x1ae4640822b0712)))) (q (q (q (w 0x6c26c856d0a96 0x38c3f1803f0fc2 0x87401f80a882c3 0xe0a054c7e302c2) (w 0x21b403383990a66 0x8ac2dc41eb8b0a 0x87405486fb0712 0x1f843f180e302c2)) (q (w 0x1b6c0ea40a9807e 0x104c16140e3880e 0x21fa0b0c55d0832 0x11d424085690082) (w 0x253c3d0836308fe 0x164c2da813d184e 0x1b8c2f288930ce6 0x87a020c2bf0ada))) (q (q (w 0xc40b0887f06a2 0x1cf425a84070172 0x1794020878f10b2 0x1a3437182890516) (w 0x6c13f856d051a 0xafc0b385b5007e 0x2a400d85ab0152 0x1060b385b5007e)) (q (w 0x5ec25682df0df5 0x38c50d4161857e 0x4ac098803702c2 0x258c14485b082c3) (w 0x5843be882f106e 0xb7c50b41618256 0x16d40b0812b02f7 0xfc00d80a902ce))))) (q (q (q (q (w 0x1c841b140418082 0xa342f2873b0e7a 0x15b40d74161857e 0x15b4371816083ab) (w 0xfc02080a903aa 0x58600d81670b6a 0x81e22583d506b1 0x8be38b81270eb9)) (q (w 0x1d6a11bc8cf0e29 0x128c11b8127119e 0x1c640718564846f 0x1cd411f40e39386) (w 0xa24146820702d6 0x16d4020801b05be 0x2a401f813d02ce 0x251439d425182c2))) (q (q (w 0xc1c1c482df051a 0x2a412881af08d6 0x15b435c81670082 0x5720d7c03f02c2) (w 0x2bfc33d8261045a 0x21b42d880170ca6 0x1fd407c87ff0a96 0x4f40d7800b002a)) (q (w 0x6c0b385b50152 0x4f601f856d0d72 0x38c14682070e79 0x10400d813d1006) (w 0x1cea00dc16702c2 0x1ffa071cc0f142e 0xa3407187f5047e 0x104054821d0512)))) (q (q (q (w 0xfc2f6862d0362 0x38e0b385b50036 0x7b439e84371051 0x25041d6875f0246) (w 0x38c4018859142e 0x6c2f6860102ce 0xfc054804102c2 0xa04034891a8037)) (q (w 0x21bc56f8a7b048a 0x10614485ed0c5a 0x1ca2034cbaf0999 0x14bc28b40a988e2) (w 0x68410b888e81c7 0x26e04d80e8827b 0xf62074c6db0a45 0x57612385ed0c72))) (q (q (w 0x17a0b0c38909cd 0x59e640805f857e 0x1ca436886eb0c45 0x6c3e987d9051a) (w 0x6745b786be835f 0x7b62c98a51042a 0x6c13f81af048e 0x23ca0d7c167007e)) (q (w 0x5a409e82890516 0x1f6c3f08baf0fbe 0x18b400d85630eda 0xfc37a869f0bda) (w 0x5cc0ae8850845b 0x16d40d7822d02bb 0x13620b3c03f02ce 0x1a7c0b384a300d2))))))) (q (q (q (q (q (q (w 0x59a034c03f0dea 0x4ac03481730ae2 0x2d9a034c03f02ce 0x2d44b3849907f2) (w 0x112c25f843b0da2 0xa3410a872916de 0x32042278a4b10de 0x6c01f80690fa6)) (q (w 0x91c0f6805e82cf 0x6c01f827f02ce 0x110c21d829080bf 0x128c00d87d30546) (w 0x165a0b3c06900be 0x17c01f8501004e 0x113c117402782ce 0x113c30841738ffe))) (q (q (w 0x1dc034801b0886 0x9c0b3805f0292 0x2f34093809a835f 0x543fd8017010e) (w 0x68c2f98609035e 0x4e4144828b02e6 0xafc5288b0b0086 0x4a403b8075004e)) (q (w 0x59c123837d0292 0x1a400d805f0946 0x224c34085ed0c02 0x9e01f86f50d92) (w 0x574013828f0459 0x1afa013c027007e 0x28b2021c5250af6 0x1494021801d0066)))) (q (q (q (w 0x177c4fd83890822 0x1f64640811b0fae 0xce00d802704fe 0xca02fc389119d) (w 0x126c3eb40338402 0x10442e385990236 0xa2c2fc868d0abe 0x17b4316813d0512)) (q (w 0x1db43ed87df0fc2 0xcc3ec8c81004e 0xc2034c03f0ada 0x19c2ae870704b6) (w 0x292c16c8c130abe 0x32041c0835d00d2 0x1a3400d827f0fb2 0xa3439487d30ada))) (q (q (w 0x1f6c144828b0bf2 0x18b4019813d004e 0xfc3f087df0bda 0x259c1c040338eda) (w 0x1ca40198a2b0896 0x6c13f87d3051a 0x46c4164033804e 0x185436780450936)) (q (w 0x1b44158871d0442 0x20ec49182890516 0xa3c2c9880b0f2e 0x6c022c2bf0bca) (w 0xcc2b686e3004e 0x18405984e680d3 0x60c30b820d0c86 0x46c4498673016a))))) (q (q (q (q (w 0x3e401380430712 0x6c0348b6f0d7e 0xfc13f8593042a 0xb9439840878066) (w 0x46c14680870e66 0x1a6019802700d2 0x20b2043c0270235 0xf1421d876309aa)) (q (w 0x9fc13c880b0e82 0x1cc204dc01b007e 0xc439c873b00be 0x76c0ea811b0086) (w 0xa342c982150136 0x6c13f8069051e 0x18042b686e3004e 0xfc44986890bda))) (q (q (w 0x4ec02040698066 0x7d401840b395be 0x322c1dc882d04b6 0xa3c5d4883b0f2e) (w 0x9fc04382bf0bca 0x18042b686e30c96 0x1a4019803f0bda 0x20d417288268273)) (q (w 0x179404380b30277 0x15b43718139057e 0x21e0348033007e 0x1b8c147828d0135) (w 0x1a242f686010ada 0x21c019809b9126 0x1c5c103873a8273 0xa3456380b30ffe)))) (q (q (q (w 0x21c09c82bf0bca 0x192c013803300d2 0xce01f856d0dc6 0x248c35e86d103a5) (w 0xa943eb4069851e 0x27840358061134a 0x13643ef87d900c6 0x4ac251876d0fb6)) (q (w 0x1b62031c033007e 0x1b8401582ab033a 0x28c09082db01ae 0xfc2f6860104fe) (w 0x18c0bd80630066 0x18e019803f0256 0x1ae1d8857f02dd 0x248a043c2370499))) (q (q (w 0x28e035828f0c1e 0x1841c283170ff5 0x3e431486d90712 0x28c00582f905f6) (w 0xfc449867304fe 0x6c01980630946 0x8ac02f87d68147 0x17e25187e10fbe)) (q (w 0x112c0658a03119d 0x1ac0d6824d045e 0x128c01f827f089e 0x9c051811b0066) (w 0x1b62051c01b00c6 0x1ffc3fd87ef0bee 0x46c051800b01f2 0x128c013803f04fe)))))) (q (q (q (q (q (w 0xb7c5dd40a38066 0x147c50b40b383d2 0x17b431680b310a2 0xcc01f801b1902) (w 0x5aa059c0a300c6 0x17c0bd8173040e 0xfc013801b0886 0xcc03180a30166)) (q (w 0x1f4c0bd87fe804f 0xfc01980a3004e 0x15b43718044804f 0xce64080af0036) (w 0xce019809b1901 0x21343cb82bf0081 0xfc13c8c81051e 0x6a019c03304fe))) (q (q (w 0xf143a0404180d2 0x1ac38e830f025a 0x6c020828f1016 0x5ec3f340418066) (w 0xcc01f812b051e 0x33244dc40338082 0x5bc1d8871c808b 0x217450b82150436)) (q (w 0xcc14787e71016 0xce00d803f0082 0x21bc38383a105c5 0x8542bf887f130a) (w 0xa2c22681c70822 0x6c3b687db0fb2 0x6c2ff80270066 0x822020c033004e)))) (q (q (q (w 0xfc1ce8041022a 0x10600d8033004e 0xbc00e82111459 0x23ec1de831f1146) (w 0xa342268b9f0e52 0x9c0198519007e 0xd92017c0410036 0x23ec1de81590c06)) (q (w 0xfc017844d173e 0x6c2b180330a4e 0x1c6a017c041004e 0xdb430586db0672) (w 0x1040178115046a 0xbe019801b004e 0x1a741ce83ab173d 0x9fc013801b005e))) (q (q (w 0x107a017c03f0066 0x2cf42b180330a4e 0x6c01f8027005e 0x1c5c096873a8037) (w 0x51409f8ad2804f 0xce2548592805f 0x1f2c38283a30b05 0x22ec252403f8036)) (q (w 0x1dfc61b87548083 0x764259406386da 0x2ba423b80e108b6 0x224c348860d057a) (w 0x20b41ed876300d3 0x3cc18a884d0f2e 0xa6410b83688137 0x289c14a84eb1372))))) (q (q (q (q (w 0x20ec2968563057e 0x270418e40a38efa 0x1c7410d81fc815f 0x16cc41a40b39912) (w 0x32e00d87d9105e 0x4e639885a50e3d 0x11209ec0b71715 0x9ac0e640459496)) (q (w 0x51615f8452827f 0x6c3db899b0f95 0xbe673802e8293 0x1f3c23c83e501f5) (w 0x307c38e40fb8036 0x31c3778b4682bb 0x30c060416781f6 0x1cf20b5c39d0d96))) (q (q (w 0x1054330829b016a 0x59c430840702ee 0x3ee07d80c702d6 0x3ea0b5c01b0b7d) (w 0x1f2402e87b70b92 0x6c3e58b7502d6 0xfc12d85ac81f7 0x31c07d403f8036)) (q (w 0x1d6c074874c82d7 0x21fc2ef89bd096e 0x19cc2b686b90d1a 0x7c465940e99126) (w 0x3a40bc80b711ee 0x15b4325839510fe 0x3ec296816b0126 0x144c113826e82df)))) (q (q (q (w 0x176c20c80e91026 0xe541388b47134e 0x1bd434686b90d3e 0x5ac04986cb0ada) (w 0x5ae07d816f073a 0x196403b81c115fd 0x200c2c9816f842a 0x95c5ef4173880e)) (q (w 0x31c0498853016e 0x5ee07d816b02ef 0x1b2c33084150739 0x31c0bd81790186) (w 0x3ee07d816b080e 0x5ae00d80c70f81 0x2dc0bdc29b0e65 0x6c3e081839076))) (q (q (w 0x19620d7c0fb035b 0x854114870f0d2a 0x71e05e87f10b26 0x10442c9856b0b91) (w 0xc5c3f684ef17be 0x1bd434f87d91066 0xe7436541cd906a 0x24c0d781c7039a)) (q (w 0x1f043ec883702d6 0x313207dc01b01f6 0x1f3c02e821d12a6 0x1f2c07d8b751132) (w 0x6be063816b8036 0x33d420e82bb0c75 0x2264626818f04d6 0x6c1ca851b168e)))))))) (q (q (q (q (q (q (w 0x3ec10e81af0126 0x22643cb81ca831f 0x13a40e6c395043a 0x142431e829c83a7) (w 0x31341c881cb0aba 0x9ac52a8395168e 0x15b435c85cf0a36 0x1a4431681b1043a)) (q (w 0x16d40eac8930bda 0x6c0d78093031e 0x32ec38c418f81f6 0x18b42ea8c8d0b0a) (w 0x3ec06186610bda 0x7660c7840702d6 0x30dc05b81870d8d 0x76441480690ebe))) (q (q (w 0x101c0d780c30cc2 0x63c3c788450fc6 0x3ec5c980fb02d6 0x3ec075803e81f7) (w 0x1da41b1403f818e 0x3ac3e48bb90f86 0x3ec00d87b716ea 0x32ca0b5c03f0126)) (q (w 0x21fc07484110b92 0xfc0b38093072a 0x1b12074c16b016e 0x5e40618af9074e) (w 0x3ec01f816b01d2 0x87445a87be807f 0x6c3db8b750236 0x3a601f80fb018e)))) (q (q (q (w 0x59c2da801b03a9 0xfe01f80e90126 0x3a643080b70b79 0xfc3e581730fc5) (w 0x5dc3e541678036 0x1b120b5c03f0036 0x30c0638af91722 0x1f2c0b3816b02f2)) (q (w 0x1f2a0b3c01b007e 0x46a0b5c01b018e 0x23642c2417381f6 0x5de0a187190722) (w 0x5cc414834d0bc5 0x32340bb8c370ebe 0x198439e80eb10b2 0x5ac04980c3016e))) (q (q (w 0x1f2c3f1840702ce 0xfe07d801b007e 0x1f641b181c71069 0x6b42da877d105e) (w 0x20dc00d87c101f6 0xfc5c940fb807e 0x11bc5d3403f81f6 0x15b425c87490dc6)) (q (w 0x1edc3dd80190f9e 0x1f9a07dc03f0036 0x2e743b141678a9e 0x1bdc35089d282d7) (w 0x17540ca803302ba 0x3ec063809302ce 0x19745a88bde82bb 0x2dc06180bd0206))))) (q (q (q (q (w 0x31c049815d0d66 0x31c07d415d81f6 0x1f7c318870682cf 0x338c59441738fce) (w 0x5de04a83170bde 0x1a040b38093016e 0x57607d815d1126 0x195c10681290cc1)) (q (w 0x33845ef4167880e 0x3ec0638093016e 0x3ee0ae886110a6 0x5760638bcd0125) (w 0x10e430f833d0975 0x67a0c3c6f50d92 0x2c8c2b681870dc6 0x10e406385d50f6e))) (q (q (w 0x61e01f80fb0036 0x5b40ee829318bd 0xe64506886d10de 0x1acc39487070452) (w 0x140c28480ff114a 0x7945d784ef0186 0x1f6c3db83170baa 0x22dc482801b0eda)) (q (w 0x275a07fc6f70d42 0x17418b85d51646 0x5b637b86a10036 0x1904327858700dd) (w 0x40c34b8a4b062e 0x30c05e80d701e2 0xbec08b418f8d66 0x25bc26080b7060a)))) (q (q (q (w 0x45e24680f1075e 0x1bfc28385670a6d 0x88c11484ef0e22 0xcc43784c7044e) (w 0x9c418b81171496 0x3fc0b685d5031e 0x1abc3508093007e 0x61c2b686e30dee)) (q (w 0x40c32e40ff81f6 0x40e35980c3017a 0x45c11488ef10dd 0x3fc3e381030e2a) (w 0x153207fc03f0036 0x1b8c00d87b70032 0x1a242f686010ada 0x2f343bd41039126))) (q (q (w 0x1243018cbc82db 0x31c04982a302da 0x1d405b80c3017a 0xfac44986810d66) (w 0x31242088952830f 0x1ae43eb87070df2 0x1b6c0b6418f8ada 0x3024386419f817a)) (q (w 0x30c0cf8bcd0ea6 0x61c0638093031e 0x3ec44986810206 0x1f1a081c0ff007e) (w 0x7220c3c01b018e 0x105c210886f0692 0x23bc20184690526 0x2dc1d680d70e72)))))) (q (q (q (q (q (w 0x1fec00d87c70d66 0x1a24340883d0f0e 0x24c47481951126 0x40c41287df030e) (w 0x3ee07d803f01fe 0x1dc5e68bb31051 0x30c04986810cc2 0x101c42980c71126)) (q (w 0x3ee00d80fb0f96 0x11bc62140ff8236 0xc0c449834d01c2 0x3ac3df87c90e92) (w 0x6c3db87bb0032 0x40e07f80fb007e 0x61e05e86db196d 0x2bfa0c7c0b70c69))) (q (q (w 0x14452582e1042a 0x1acc03a80bd020e 0x41e0c385ed0caa 0xcc17082290c41) (w 0x17b430086551496 0x224c344856d0dc6 0x63c0c381070067 0x40c07f80fb01d6)) (q (w 0x19040d18a8a820f 0x384088829508d2 0x2164170818b069a 0x21143f1882910c2) (w 0x61c08384590ebe 0x1a242f686550036 0x3fc08180eb1126 0x2dc663410781f6)))) (q (q (q (w 0x31c4678389032b 0x2fbc3fd87ef0ffe 0xfc075810705f2 0x40e07d810301fe) (w 0x3ac00d85b50b5d 0x82a083c10301f6 0x144597808b1136 0x1dc35980b70092)) (q (w 0x8a4019870680a3 0x20a426b88588067 0x196402880330fc6 0x292c4378215017a) (w 0x3ec01f80eb030e 0x17b4300810701fe 0x224c344856d0dc6 0x200c1b187fe8067))) (q (q (w 0xcc3b887f50fa6 0x40c07d80eb0b6a 0x14611880508067 0x643a482bd0a35) (w 0xcc00d87cb0f6e 0x32ec65b40fb807e 0x45c52540ff817a 0xcc01f80ff0d8e)) (q (w 0xaf42ba410381f6 0x2182083c6350a36 0x30dc05b81070b7a 0x3ec06180bd16a6) (w 0x266c0b941078066 0x45e01986f7120a 0x45c0b9c5930fc5 0x41e01981071282))))) (q (q (q (w 0x45e1d68a4b0a35 0x7dc0248cd7011d 0x4444b0806d042a 0x11643af866110de) (w 0x45c3f188531052 0x30c05e80c70126 0x40c019803f075a 0x41c37b88b701f6)) (q (w 0x3ee2768888811f 0x19c24a84ed03fd 0x40e3ef87071892 0xdcc050827b0b89) (w 0x56418c85031626 0xe245ad833d189a 0x23ba050c307181e 0x19c24a81ff01f6))) (q (w 0x40c15e80a10dfe 0xadc4a08905007e 0x1bdc46188b70d8e 0x5cc0198107011e) (w 0x23e019808f1282 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,8523359635189950996526),(1,121510666362994),(4,8892371074009248358446),(7,98967590600843),(9,98967590600851),(11,107212048482320),(12,123707273224246),(13,1523767),(14,132503030833198),(16,12214255649),(17,126455045496879),(19,1053925885352951841),(20,1040455773099180175),(22,127008760971399),(23,9187564043220945027206),(24,14362787926),(25,1080990366888738848),(26,111230362932560310414999606),(27,123155503128600),(28,62871522002217068389302406),(30,94018043199622),(31,131956429242400),(32,6862886936934072401953),(33,75264524637596469849096238),(34,8043618171438083498042),(37,7158129427602614665262),(40,557138910887909185676888858670),(41,13624287371),(42,579425761341856577560853463086),(43,61057284817148273964965934),(44,136901748514995),(45,1121516168143847539),(46,119309226369078),(47,616564870211082536388286431265),(49,67705454366216860805111836),(50,70730646598310188976627726),(52,30226724568576032986365981),(53,1085491218274721838),(55,5839142982),(57,1040428280677720110),(58,9731956782),(59,9597706286),(60,74961924054142260064706606),(61,648596970684858415),(65,63228026224727),(66,106393737249296278226206736),(67,69521278110898028798410785),(68,9150670554527729844392),(71,1080990367426756640),(72,1085494516071153710),(73,14362820694),(74,103372308143979643743690822),(75,6936786505969716887691),(76,107212853936161),(77,614087780763781106070473629728),(79,1941675),(80,5050914270537358454881358806130736),(81,517282371870292200936451935681342150664224),(84,837753103238774817),(85,517972787194454103),(86,6899897521421925163148),(87,70730425426549530570383374),(89,747790745763099768247554531342),(93,75264524655616365983866994),(96,9150666050926625734753),(101,70730425426533037895966752),(104,522480784801194034),(105,614085967375191324306421792800),(106,8892366574258851520558),(109,8486322008206633984042),(111,123709487775768),(113,2434166482744992814041768730624034),(114,128657491705971),(115,1532018),(116,136355549470832),(117,1925234),(121,1035928528602734689),(122,1085491219684065304),(123,6899906541816393212043),(124,1597611),(127,120409543860369),(133,684626315781218328),(134,544998784414605372),(135,896339319089546933522122850346),(136,50031738830877),(137,1121528814205984817),(138,1761313),(139,616562148799647149643014725664),(140,100063209406518),(141,1794162),(142,100953940049995807583232080),(143,1013427026764472460),(146,123159731847264),(148,9597673518),(149,128657893703713),(151,9150422813663176695866),(154,80273610948643),(156,539789010843745967584204775448),(157,75264266356163332608057376),(158,123157584511009),(159,911160140858074423098670972962),(160,873792345753075846),(161,131956428898385),(162,34458075473573741372719136),(163,9150666050926557913120),(164,1080966177364500512),(165,873791246241448070),(166,873793445264703622),(167,873797843311214726),(170,614085967375047190423897047127),(172,116561924391106),(173,1013429226861772953),(174,12618410716561056522331),(176,100953940049995807583772686),(177,255045873156951779398740230154),(178,1558330689396105290),(179,1080960678733152302),(181,9150287688076464881681),(182,846816878715439945267786080343),(183,8670843513586311372846),(184,100616656707630),(186,1040433780786274419),(187,846825948758500391322938925143),(188,127005875298350),(189,123155503849568),(190,1040438178832597130),(191,819747502366441519),(192,1035920284480225327),(193,136354475728992),(194,8892384585907574980655),(195,106664910102574),(196,7302553858654636807934968194465862),(199,136351925592122),(200,32438747398161),(201,684626311486234648),(202,9150598488137800417463),(203,1062963870932803631),(204,911198831170347113478928072752),(205,128103306305670),(210,1121522766153703619),(212,264949393471234821048244518918),(213,8892344073305359663218),(214,136354475753568),(216,166042362306595),(217,102815948431406),(218,66196695470210570413162650),(219,1058441029919817774),(220,111230030895666729744859183),(221,3689785682599610654746),(222,102815813951534),(223,1715924790516776992),(224,129204093018158),(225,56630687907854),(226,70730646652354481600380956),(229,297139765346468063434265346080),(230,9150094023399433429024),(232,113652235457531251960594505),(233,9150625454202777100320),(235,1117024659453141020),(239,1085491220020101314),(240,127005874331694),(241,1044962120432017454),(243,1121528813870096557),(245,111233499189736339107340305),(247,1085481872090595501),(249,127006680727599),(252,3288653839),(253,544998783004925981),(257,75264524655623515695046702),(258,97318255845422),(260,1121528813870399702),(263,1711504762094714939),(264,132503030800430),(265,72543814282076662012780625),(271,12987588811655370965024),(279,1053928084376207393),(281,797231703320035375),(284,103915459821614),(288,1666395090622799925),(295,282280554095039643588122443794),(297,1085496714423746606),(300,70730425570687812417355823),(301,14429692049),(302,56826413423925238221193362),(303,69520097640894296629338159),(305,873792346491412614),(306,14429937710),(307,85772108505116),(310,819741454247182390),(312,196828017123363),(315,8117522241875204046988),(343,69521278227975674916429878),(348,8486511197880870289497),(352,517972784979550255),(354,1121449637488885789),(361,12685099164),(362,517972787932479526),(370,1121449639636590624),(372,1859771),(378,103372345069028727178813531),(379,1013426478418247825),(384,26391433527310),(387,1121520016233611421),(388,1013416579323601041),(389,1121520016971808913),(393,1085491219684409501),(394,9150620989089882620001),(396,1013431425616593053),(401,1035951069262037025),(402,117661167575174),(409,1121523315976618153),(410,69521499751034146553266263),(413,136903627784393),(414,16711819465),(415,9150404815207720370310),(416,517967839459205205),(418,12282052632),(425,1630361895557636173),(426,1013428676434567313),(427,1121528812863643852),(431,284758551601791844287768707086),(432,2028471242300452216018334853971974),(435,16644489368),(437,8264825971336050040848),(438,123155504037921),(439,2089335806503787954636727718780943),(440,67707889516590669651984416),(443,819741454112309264),(444,123157517369440),(445,517972787597107287),(446,203417369485362),(451,183623408467982),(454,554661820887268523127742324768),(456,12986944724889504055321),(462,15705333875),(468,6368958896100940945218756199923752),(469,16443531378),(470,1121520015293784209),(473,15839617219),(477,6973711529760827613230),(478,136905641074802),(480,247616118740081368725801025546),(482,1085491218274820249),(484,127005002620974),(485,134704403030131),(486,9187559539073843781747),(487,648584874647511056),(488,9187514500331140153544),(489,70729023460508926341382190),(491,98967590600871),(499,136901748514951),(501,837770147347193902),(502,9187564043226246914162),(503,959382731724595378),(504,16711917781),(505,13355951674953587712047),(506,8892375600152152965314),(507,8338887703498350567538),(511,9187491977384731058291),(512,1103481976277581939),(514,188022394642502),(515,16107331696),(516,136904768389235),(517,9187514500331542864072),(518,1777863),(522,129203757473838),(529,1666451723256750181),(530,299616250256924056167893393440),(532,11142482000992471924750),(533,1630361895557357613),(537,9187564043223227007144),(538,74962293209700666021363758),(541,1085491219952844953),(542,136905372655817),(545,1121528813467689154),(548,1121528813467697346),(550,136905372786904),(551,1121528813467484317),(555,1116992775227015336),(556,1080966175620202557),(558,1053928080953532491),(561,58829979230234),(562,12765664863547799822362),(563,1558296054712582170),(565,85772108693537),(569,132502560841774),(573,4280162589091381600285),(574,871584749322847067938688024608),(577,7708172398803540567059825733099544),(580,127248593081348227167084599),(583,100954161428880808236154894),(584,684627416971264055),(585,871582331249567652529100824664),(587,14429536311),(589,63778184716348),(590,12322888965331752443921),(591,1585333595798052896),(592,1841990940500246534),(593,704545),(594,837755302798901281),(601,1585320401323098144),(606,104580385368306145383096346),(612,8892339556507632123937),(613,968354193495605302),(615,1824012830304206920),(616,114860719424482289627127837),(617,1062978720112394410),(624,1837523629186318408),(635,3579082722150455705617),(645,299613227610234533879222730786),(646,13208413748962376736809),(647,1824012831176761416),(648,1058472368484212782),(653,62126433886240),(658,1121528812326428718),(660,74962293200719305290121384),(661,1117024664621424808),(664,2880342351894699312315700334559258),(666,123155503308833),(668,13208413755560050876503),(669,9150593986729276547159),(672,544998783340470301),(682,277331515939561726010775109666),(683,871540014381264609934122942489),(688,131957301805228),(694,413),(698,136349912072220),(699,72845455022314853686009888),(700,1053962166686457949),(701,132505111232683),(703,132503030603822),(704,9150404794864540024864),(706,166029410254865),(710,9187564043223428407342),(712,8486484121854327742506),(713,3959816224),(714,10403012669),(720,1035947768780882007),(721,166029410197518),(724,8043600124601229033504),(729,34458333912641107277504544),(733,4464548965585208705056),(737,74960263707547540048527392),(744,1040455772025577518),(745,871584749913169902088208703520),(750,8634085152665811779610),(751,53332421509152),(752,856722215074679958388804870170),(754,25502195772),(758,432),(760,8264798946442770391065),(762,481941791085092878),(764,15089887040847405711394),(766,8523269560994420457504),(768,3547451),(770,3514641),(777,9187564043223360757814),(780,1085491218274721841),(781,10335903790),(787,7708172398804647650946117236842525),(789,644076876033875985),(790,3547439),(791,8560329705972183662639),(793,7157994304219489812526),(794,136351925338170),(799,8523413684433464639535),(800,32989308665882),(802,3416379),(804,80273610948709),(808,117657945710678),(809,80273945772048),(810,3547457),(812,873798942822842414),(813,873798942554406958),(814,1035908187906162790),(815,9187564044321865908271),(816,1080944184179867760),(817,11812266030),(818,136901748514982),(819,873797843311255598),(822,102816149495854),(823,1040432130646196270),(824,1044962122311065646),(825,3514703),(826,873798944836337710),(827,1035928531555909679),(830,3449175),(831,842268247806033966),(832,3514711),(833,1585329197751689248),(834,1035928531555983407),(835,1085468126852767790),(836,3514715),(837,702641815480746012),(839,9187519003930700095534),(840,3514721),(841,1116972981198831736),(843,1053922586415644778),(846,75264524655623515695136815),(848,3481959),(849,96767426256942),(853,8597218666330316947502),(855,3481963),(857,10335952942),(858,132502762119214),(859,136355146563690),(861,16644759734),(862,16644595767),(864,916150590515426508145647042576),(867,1080943079433035808),(868,3449203),(869,1040455773099319342),(872,1085474173093027886),(873,1085458779393343534),(874,15705358563),(876,8486322022506594091054),(877,10537230382),(878,7158178967747667476526),(879,102814606016598),(880,8633913987296629211182),(882,463901001343385614),(883,32989308600346),(885,837755852621824046),(886,12765628837499559452698),(889,819739804778512417),(890,420),(891,424),(892,517970588104065111),(893,62129588273200),(901,1035946675981140168),(905,12683968544),(913,684627416971264024),(939,199027308847139),(947,1711434386572542012),(949,819735405792378934),(951,837749804301860922),(956,1414189110826254383),(957,981864992377716826),(959,1008886590141939808),(968,15101198429),(972,856725237389530740534217719834),(975,15101263965),(982,1035945571703783440),(1014,8634112177563386011744),(1055,14698127495),(1075,12322934004627232448586),(1079,4026925088),(1083,1121528813870080169),(1086,53332488618016),(1087,53332220182560),(1092,62129386676241),(1097,428),(1099,11142315338119512449038),(1111,963850593868234838),(1112,6715272446999947296814),(1115,3481935),(1118,136905372663977),(1120,136354072821850),(1121,3481903),(1126,463901001410535438),(1127,481941791085092944),(1129,3416445),(1131,136354475720800),(1135,102814740168794),(1141,1080943082922696719),(1142,3221487645),(1146,128653330300989),(1153,9187577558973267255464),(1154,3481969),(1156,123159933321309),(1157,131957301846188),(1158,11585037195888474431514),(1159,136355549462640),(1161,1163291),(1162,981870490875019297),(1164,132506990542897),(1177,1121528814071259185),(1182,13208918158718316372038),(1184,131951059410991),(1186,1657386792460615728),(1187,7895909108658951815200),(1198,58830046847058),(1200,10335953035),(1203,15101264077),(1204,1117016417008984216),(1206,5387097863744825712655),(1208,1711429987989159965),(1212,1657386792527921199),(1215,221199),(1218,53332488683552),(1221,53332421525578),(1229,62126366777376),(1233,981863890114289680),(1234,14698127502),(1235,1585329197751697440),(1236,1085494518957400233),(1238,282280555386464868729455443995),(1240,136905372664009),(1241,416),(1242,53332219789341),(1243,508963388580306958),(1244,66528171753532),(1249,1080947483117223969),(1264,3948067150367910387726),(1267,15101296721),(1268,614085967264501865862003212471),(1273,15101239504),(1275,1121528814205984976),(1276,136905574113449),(1277,53332421574688),(1279,1540294300586934359),(1282,106393515591103980252037152),(1286,1504258905759424519),(1297,1504255606821888014),(1307,130872971751863002314694698),(1317,12483526717),(1318,188023401275474),(1320,3959832618),(1327,63779392733266),(1332,7584178193),(1334,1657386792259428400),(1337,1116992769656299574),(1338,130872971963532735295127599),(1339,1558304301117038618),(1343,14905419600110645796898),(1351,100065759854608),(1356,12550643854),(1358,842273196279382070),(1360,1008925627972501600),(1365,106664641511558),(1369,119861196963930),(1377,26391433527334),(1378,1360113478899384337),(1379,1441184319505956881),(1380,12282052694),(1382,117659959230603),(1385,1121528813870399654),(1389,1504258906229702670),(1390,1657386792259026961),(1393,123155772080189),(1394,1504264404458881038),(1399,1504261105521393678),(1401,1085496168627437740),(1404,1040455773099180166),(1407,96768432914478),(1408,1008891537675518010),(1409,123159598211216),(1410,9150593952648576835612),(1411,9150566928848098377817),(1414,32438747373585),(1419,106394622693016218626695200),(1420,119857237205085),(1421,1116971880478941265),(1423,1013429777423040668),(1424,6936818044912748806298),(1425,8634112154473641828406),(1430,121510666248348),(1431,123709689503900),(1432,15100256345),(1438,1085496168560730313),(1441,119856968712247),(1442,4243233078744013266991),(1443,62128917250080),(1444,96768431890447),(1448,74959009283906837427200087),(1449,873798942822842502),(1450,1117015867252736089),(1453,131955691233424),(1454,1657386792460615727),(1459,68010047103451593574580358),(1466,1080963972637270070),(1467,7261716727097430492021553269448794),(1468,62126433763345),(1470,10268786742),(1474,108203104088588605979025455),(1475,702640713217220636),(1477,123155772538913),(1482,106664910217354),(1483,10537255051),(1486,32438814482449),(1492,96723215973965194959642656),(1499,103371422700298190545748056),(1500,544988887064903712),(1508,124806650757288),(1510,1540294301392265303),(1514,12322888965331752198158),(1516,1116992770998689846),(1518,9150292205975515480184),(1519,6912933975),(1522,1612345298024849446),(1525,96722588838731328396951584),(1528,1053941280395296874),(1533,67707889381477186628796509),(1543,136904298741913),(1544,16711065689),(1549,50180425894264476946820393908281098274),(1554,15571148995),(1561,282280555275775397087943393307),(1563,10537279627),(1584,1441214006319906845),(1586,1711431636585504828),(1593,13355924648408021164079),(1595,132506252443793),(1605,777501306706093033125370069039),(1606,8855491099955487432747),(1609,1116978477548707933),(1619,321),(1627,106664910012554),(1628,13020618890),(1630,53198934853679317580349574),(1631,1116971880478531599),(1632,517964540790104090),(1639,12765664862997775466522),(1643,1504317181419773966),(1645,827018908129600988872463540271),(1646,69823804974943134240817286),(1651,136905372786883),(1655,14020070494802197045277),(1657,9150666047630171045977),(1660,12322934004627232448526),(1666,102814740168732)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577050 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23c3e9899b1005 0x1a8c5be40338066 0x160410a83670d66 0x643a482bd10de) (w 0xfc00d87b70f96 0x61c52585fc811f 0x23c074808f0066 0xfc1d68a4a811f)) (q (w 0x1c1c53487e081f7 0x29435186328207 0x1c14359807500e6 0xaf443782150452) (w 0x1edc3e580190e92 0x41e019803f0036 0x140c0f1840d0b95 0x2414383822915ba))) (q (q (w 0x2fac07d82bf0dee 0x41c047856d0c96 0x1acc11d40fb8066 0x1054370805500ae) (w 0x31c330868f00ee 0x3ec20381670186 0xfc047810702f2 0x15e0a480558066)) (q (w 0x15c05b899b0c69 0x25042c9408f80aa 0x23c07440fb8fc6 0x7ac3f0408f80ae) (w 0x28452541078e0e 0x87428d82b7022e 0x28602a808f007e 0x12407581751979)))) (q (q (q (w 0x258410a8c8d016e 0x1984437811100da 0x30c22c875f1052 0x101c07d83ad01fe) (w 0x15c04780a10fc6 0xfe019803f00aa 0xbc4175899b0ba1 0xfc3dd87d31006)) (q (w 0x6b2019c01b0066 0xcc01080c30182 0x2dc1b6403f8036 0x6c019802100ab) (w 0x242c17f803880af 0x70402484d30ac2 0x30c0db865b00a6 0x14e03a80b70d66))) (q (q (w 0x63c0eb84d11229 0x26cc344864511a6 0x3fc0c380b71126 0x23e00d80330042) (w 0x2cbc0ac83ef07ed 0xaa411e896900a2 0x1043228a4b05a6 0x2d4c07f808f1366)) (q (w 0x35c02986d5030e 0x45435980b7017a 0xcc01080c3007e 0x8c045403f8036) (w 0x190411e8685050e 0x2dc06b80410b2a 0x2d4c03689610092 0xcc01080c3017a))))) (q (q (q (q (w 0x11aa011c03f0036 0x1060c3803f816e 0x8c019801b0042 0x14e05b802080a3) (w 0x2222045c01b0066 0xa6c39c86fd0a0a 0x1bdc45b8cdb0116 0x14401180330946)) (q (w 0x2f461b8b528047 0x196c20a86e080a3 0x23e359817900ea 0x189c02280b70271) (w 0x191446981d70246 0x3ac44989b30d12 0x3fc06180510946 0x11600d80330042))) (q (q (w 0x1ada050c0bd16a5 0x292c07dc5ed14ea 0x114045821d094a 0x8c0618051011e) (w 0x11600d80330042 0x5d4295405780ae 0x175404a830d09fe 0x8425188930d02)) (q (w 0x1ada047c01b0066 0x57c0478107034e 0x2e5c030842903fa 0x22dc23580bd16a6) (w 0x30c37b89051186 0x8c02b80411282 0x114019801b0042 0xafc07d40238116)))) (q (q (q (w 0x22c01180eb0206 0x8402280411282 0x82011c01b0066 0x8c00d803301d2) (w 0x2f409880628047 0x2dc01b8b8b0212 0x6c01080418186 0x20c5988cc0808b)) (q (w 0x258406b891500af 0xc2c25180bd16a6 0x30c05b8045075a 0xcc00d80210046) (w 0x110417b808c80c7 0x20e2e285c70336 0xef417b8b2f0071 0x1b44b080490106))) (q (q (w 0xeb418580bd16a6 0x18c01cc0c3016e 0x8c022801b0042 0x35c02b40498066) (w 0x3b465b405792c2 0xed418c837304ee 0x2d6c05e8c0f067a 0x61c0104063860e)) (q (w 0x18c01040838036 0xcc02480450036 0x124607846b0046 0x8e0198023008a) (w 0x126078848d08d9 0x224c34080cd0809 0x22e25187fb062e 0x1524612850312f1)))))) (q (q (q (q (q (w 0x25fc667408d8766 0x2343ff834d112e 0x224c35c88c30d12 0x23610e856d0dee) (w 0x69c1f98a370d61 0x23407587ff057e 0x1fbc04585d1043a 0xbac17782f10092)) (q (w 0x1cb409887f105da 0x843e98803016e 0x8c01984a30036 0x8401180b70132) (w 0x29fa011c01b0066 0xa5415f87670a1e 0x78443740338b26 0x155a046c2bd0117))) (q (q (w 0x2f22047c593042e 0x5e41f5839d04a6 0x184a04cc6710b1a 0x264066c0230036) (w 0x10d204cc0230a32 0x1aca04fc023013e 0x1ad429440e984c6 0x1d42bf809e81db)) (q (w 0x1b441b3802308e6 0x29cc43f409f8046 0x6c3e08705072e 0x41e079877e8207) (w 0x20ea084c0b70205 0x1a3458b811782f6 0x4242ea856d0263 0x15dc58d4109813e)))) (q (q (q (w 0x2d54097887f0712 0x40c0638023016e 0xd0428584ee825f 0xc5c3b3842b06a6) (w 0x1fb441a82bf052a 0x1f643be883b1066 0x40c0638093025e 0x1abc350856d0dc6)) (q (w 0x2dc098412f8dee 0x27c084812e8263 0x1b8c24f8032813f 0x1f3c019c56d0d1a) (w 0x1edc3b487c30f82 0xa5c04741098036 0x21343cb8741011f 0x30c079412f8fce))) (q (q (w 0x224c34880b7025e 0x29fc1ee84ce81e7 0xafc2f4858903a2 0xd2c160859b0b26) (w 0x1fb441a81a70a7a 0x20bc3be883b1066 0x15b437186d70fb2 0x1b2437b86af0d42)) (q (w 0x2c343ae412f8dea 0x32fc05941398e2e 0x1754079812e8167 0x26a079c09f0212) (w 0x1a44063847d0186 0x20d2084c1091126 0x207c05187ed18e6 0x1b8c32580230fb2))))) (q (q (q (q (w 0x42437b86af0ada 0xd9a04fc09f01e6 0x1d436886d302f2 0x31c36540a38046) (w 0x40c2ea80f3873a 0x14c2051c09f0146 0x10bc15e847701c2 0x1f3c3df87270e92)) (q (w 0x1b4c0bc87b70f82 0x1b442bf807301d2 0x8c00d847300ea 0x11d40df8c6480e7) (w 0x1efc1cb8bd9057e 0x6c3db87c10e0a 0x30c20a80a081d3 0x1cc07480f302f2))) (q (q (w 0xcc039c09f0146 0x1edc3b487c30f82 0x99a019c01b0f9e 0x170c4c28c930a82) (w 0x2dc0638b55022e 0xce01980c300a2 0x6c3db81910e09 0xe5c14d86fc813f)) (q (w 0x2dc06380931772 0x64438e409f813e 0xcc04f80a18fce 0x644387409f80e6) (w 0x1cc019809f0fb2 0x1ce06380d28067 0x2c14390873500d1 0x1a605b842f160e)))) (q (q (q (w 0x21ba04fc0c300a1 0x126452583751232 0x31dc07f809f13e6 0x8c1d884c300ba) (w 0x6d2051c0330036 0x12fc41f8b53009e 0x2f44d284c103be 0x14e42aa404f81e2)) (q (w 0x166c0fd85e7090e 0x1c8437e80930442 0x18d413380c70e72 0x22c14a82990536) (w 0x1b8c3508a4b10de 0x28c2b1856d0dee 0x8c21d8367030e 0x123402740d38066))) (q (q (w 0xa6c0c9404f8046 0x13c0518a4b10de 0x8c21d836701a6 0xe4c56d40d38066) (w 0x131c16a818903f2 0xc5c35485d510ba 0x31c42b85f90126 0x1a8411282210526)) (q (w 0x1bdc5ce808b116e 0x1c743cb884d0ac6 0x1d8c15e87410146 0x8c21d8367030e) (w 0x3a606987e70066 0x3a4027821b02d5 0xd9c06987e70e3a 0xcc011843b0146))))))) (q (q (q (q (q (q (w 0x1d243718cee81a7 0x643e787bf0ada 0x1be2074c01b0f6e 0x24c3bd865d16a2) (w 0xc4c05e80c30db6 0x34c0198023078a 0x2dc241863481e3 0x3c42f686010536)) (q (w 0x15b437188930d12 0x3ce01980d301d2 0x3cc04581871495 0x22e01980d301d2) (w 0x1b8c30086890c4d 0x15b42f688930ec6 0x34c01980e901e2 0x2343b140f18116))) (q (q (w 0x22c3f380f1030e 0x22e01980d301d2 0x192c14d8ac70df9 0xf14046c6350ada) (w 0x22c01980a30046 0xf3c23d86fe81e3 0x21bc10d87070e1a 0x19c2fa40f39496)) (q (w 0x1c1c3eb87df0fc2 0x24c07880f281ff 0x3a404580a3018e 0x1bfa019c0d30066) (w 0x18b42c2870d0222 0x28c05040d38bda 0x8a019c08b0066 0xfa045c0830992)))) (q (q (q (w 0x8c041808b00d6 0x20e00d80330042 0xdc0618c370be1 0x8405e80b706da) (w 0xf0201bc01b0066 0x230406885e90496 0x168c04a859b057e 0x1a04371862d0bca)) (q (w 0xafc449856d0bda 0x2a401d8b9700c2 0x128c061805116a6 0x13c01183c5017a) (w 0x6c0198021006e 0x30c5ee404f8106 0x13c3a0812d0e3a 0x8c05e8037078a))) (q (q (w 0xde00d80330042 0xcc00d813d0041 0x292c4dc404f806e 0xca028cc7708de) (w 0x8a029c01b00a6 0xcc029846b00a2 0x82028c04f006e 0x189a029c01b0186)) (q (w 0x1a2430087410876 0x224c2f681230dc6 0x13c02887630ada 0xce0118033006e) (w 0x294201bc6db16f9 0xd4c27084a10496 0x1b6459187c9033a 0x1dac458803b0a22))))) (q (q (q (q (w 0xe442168093017e 0x28341f080370e4e 0x1c141cb887f10fa 0x1f0c3b4826d0d66) (w 0x1edc2b6868d0f8e 0x1bdc35788b70036 0x24c20e82ae806f 0x2d439380c5107e)) (q (w 0x6c3e080370036 0x113c02281870132 0x1ce201bc0330046 0x1ce201dc6fd17aa) (w 0x24a027c731179a 0x12741bb40518172 0x8c22787c100a2 0xcc37b88b70f8e))) (q (q (w 0x1c9a028c0370036 0x15b43468051011e 0x1f0c3b487b7008a 0x8c019844f0f82) (w 0xcc22680370036 0x14600d805d0046 0x1c8c32e841d17bd 0x22e1b587ac8107)) (q (w 0x19c1cb83910075 0x1a340418c370116 0x24c37b88b70ada 0x19c2ea80ae8077) (w 0x2f3461b836b103e 0xec419877f17be 0x24c05e88930d02 0x11442e5403b818e)))) (q (q (q (w 0x14fc4fb833d1606 0xbc61b8209073a 0x2dc063803b0a32 0xcc011844f008a) (w 0x30c01b8051017a 0xc441b0403780a2 0x13bc29e820f003e 0x2c8c3e484f10b12)) (q (w 0x1b9c3df80dd0baa 0x140c355819d0222 0x1b242e385cb0b32 0x85437186a10d5e) (w 0x21bc2b686f70dea 0x1d2404c82bd0f8e 0x1da43e1802100ba 0x2dc00fc01b0f6e))) (q (q (w 0x15ea01dc033006e 0xe341c484730afe 0x24c2538023128e 0x7c2538045018e) (w 0x14601d8033006e 0x57c0e087ed09e9 0x1a8410a867515fe 0xc5c37b807710de)) (q (w 0x20cc049877f057a 0x31c05e87d90eaa 0xdc00f80c3008a 0x8a028c0510066) (w 0x22e02880330886 0x2f4525816f10dd 0x3940198037003e 0x1ac235401f8116)))))) (q (q (q (q (q (w 0xdc0118051003e 0x7e01980990076 0x1edc01b82c50e91 0xee00d80210066) (w 0xec3e083b10985 0xaf4437821b0e0a 0x1edc010805d0e92 0x7c01b80230036)) (q (w 0x19dc13a825e8077 0x14601188bd0b8e 0x14420889850669 0x175448480c70126) (w 0x22e063803a80d7 0x23e41987ed17c9 0x1ce41be85571065 0xa1c05b823d17be))) (q (q (w 0x1d6c18b81c48133 0x2844da808e8143 0x1044138809902be 0x21bc10c821700a2) (w 0x1a3404580931496 0x1b2437b86a10ada 0x7c01d806b0dea 0x1682035c033006e)) (q (w 0x24c028808f8822 0x10442024099818e 0x86c38a8051062e 0x22c0498a4b10de) (w 0x1ac01d80370616 0x7c01988930d02 0xec019801f0132 0x48c02b868a803f)))) (q (q (q (w 0x1a04027846b122a 0x110c05e80531126 0x7c2518045181e 0xdc01180330076) (w 0xe740638208803f 0x8c00f80330baa 0x21bc29f81128077 0x8c52580e50412)) (q (w 0x7c066803b0116 0xfd201dc033006e 0x1124221844d165a 0x7c28c803b008a) (w 0x7e0118033006e 0x1efc23a82bf0b75 0x6c3db801f0236 0xce00d87cf0f82))) (q (q (w 0xcc011843b06cd 0x2745268092806f 0x62c14a824f0356 0x21bc3208681039e) (w 0x1efc08880e11126 0x643a482bd006e 0x1f0c3e787c70066 0x7c011801b0f6e)) (q (w 0x14600f811a8077 0xea029c56d0261 0x1465c4057818e 0x1a34028847d0136) (w 0x60c02b803b0ada 0x23405940578076 0x18b41e28187013e 0x15c035c0eb0bda))))) (q (q (q (q (w 0x22e01d801f0046 0x2f432c817101d9 0x292c43782150cea 0xec045802301d6) (w 0x69c069408d803e 0x115204cc18f0272 0x130c4f98b2d016e 0x26463b83b10006)) (q (w 0x3ac028808b011a 0x8c00f803b00ae 0x14404f80528007 0x7c048403b8066) (w 0xcc001c0230006 0x15e00f80ea80a7 0x322c4c2806900e5 0x17b4300805704b2))) (q (q (w 0x144019803b1212 0x11d427b403380a6 0x1f5c3f08707069a 0x1d2407084628077) (w 0x1efc08c80538032 0x7c00d87b7006e 0xcc03580378066 0xda034c01f0046)) (q (w 0x186443740038006 0x1a452580030132 0xcc01b811b01d6 0x152001c01f0046) (w 0xc00d8021013e 0x6c0018021027a 0x8416f80fa8067 0x27c05482bf0036)))) (q (q (q (w 0xcc07583c5030e 0x7c00d80030042 0xec40ca40378046 0x2cbc00d8021022a) (w 0xcc0288003006e 0x8401b803f0046 0xb94001c01b0006 0x1efc3e080210f6e)) (q (w 0x1efa019c01b00a2 0xcc3db805100a6 0xce00d80570f92 0x109c20e838b1865) (w 0x262c3448467085a 0x1ca423a89fb0bbe 0x1bac3f08893069a 0x3ac3ed87d90fae))) (q (q (w 0xde00f8051008a 0xf4c05e86b50cb1 0x2ec0228593042a 0xcc00f80eb00a2) (w 0xdc029c0030046 0x3ac12d803a806f 0x1f6400f8051008a 0x30c61b876e80ab)) (q (w 0x3ac02a809301fe 0xcc05e8051003e 0xafc2f2814480ab 0x4ec0d3856d0dc6) (w 0x3ac00d805500af 0x7c0018051008a 0x30dc0174055806e 0xcc00180230186)))))))) (q (q (q (q (q (q (q (w 0x1a402b803a80d3 0xdc05e80550196 0x7c01980eb0036 0xde0288003008a) (w 0x1f5c1b88c110935 0x14400180450fb2 0x14c01dc0371496 0x4ec2f285b280a7)) (q (w 0x15b4371803b1496 0x3ac00d803700a6 0x1440018045003e 0x1ad4343800e806f) (w 0x11605e86588077 0x3ac08d80bb0076 0xc019801f0046 0x69c38883a88077))) (q (q (w 0x62c10b821b0c02 0x14e43785ed0272 0x21bc10d80390e0d 0xec01980eb00be) (w 0x113c0288a4b003e 0x1560118003006e 0xfa029c03900a5 0x6c02a80530072)) (q (w 0x7c01d803301d6 0xc01b844f1496 0xeac4d440398046 0xe41f6843313f2) (w 0x3ac01b80510176 0x8c00f80030066 0x24c05b80828007 0x2c0088015018e)))) (q (q (q (w 0x1fc4001801b0f76 0xa6c1a2401f8006 0x7c673880b0067 0x6c3dd80110046) (w 0x2d2466b401f8006 0x2e7445b82150afa 0xbbc024874f0dee 0x8c3e980f905da)) (q (w 0x31c04987fb003e 0xde00d80030f76 0x6c3dd80110065 0x1ffa019c0031016) (w 0x175408d8037127a 0x1eec0638093062e 0x1fec37b86a10036 0x8c07c8473002e))) (q (q (w 0x3aa01bc0030016 0x1a040638093179a 0x6c3dd87fb1126 0xe600180370fde) (w 0x70c03f807d0b25 0xe43ff834d119e 0x11cc00b80370fde 0x24c3e980f90046)) (q (w 0x2c00d87bb018e 0x58a01bc0030ff6 0x90c26382d50856 0x1de406e80d90236) (w 0x1243ff874f121a 0x1fd417682ef0baa 0x31c04983170fa6 0x17b4300801b0f76))))) (q (q (q (q (w 0x1fec00f86f70d5e 0x1eea00fc0370006 0x224c340801b02ba 0xc00f87ef0ff6) (w 0x1b9c4bf81c28073 0x1ffc0d3834d057e 0x7c3f7803901d6 0x1fec0638093006e)) (q (w 0xc3e9801b0f76 0x6c67380328037 0xa7c001c0030046 0x7e2ec80028037) (w 0xa011c2550005 0x175c0014033859a 0xe60828002806f 0xa01dc1010005))) (q (q (w 0xacc001404981de 0x14e07e800280a3 0xa02ac2b50005 0x6cc001405781ce) (w 0x1a60de800280bf 0xa035c2cf0005 0x2a74001407391be 0x1fe54c800280fb)) (q (w 0xa00dc01b1601 0x97400140839642 0x23633680028117 0xa048c0f70005) (w 0x341400140938cfe 0x26e43b80028133 0xa04ec3bb0005 0x1994001409f8dbe)))) (q (q (q (w 0x16602c80028143 0xa051c6dd0005 0x99400140a981aa 0x1e603c8002815f) (w 0xa000c0010005 0xba400140b387ce 0xe05680028177 0x2b63e58b790e09)) (q (w 0x211441b81bb0ebd 0x41c34940cb8f1e 0x3465ba85a8819b 0x2bca069cb771051) (w 0x20b206ac0a90d56 0x217206cc7bf051e 0xd344c540dd884a 0x36606c83bf01ba))) (q (q (w 0x1a3401885d30ac6 0x1bd436484230ada 0x207a06ec0af006e 0x374070c833179a) (w 0x7c01886f50cfa 0x168401840dd815e 0x12ac05540e5815e 0x4ac01880e50a76)) (q (w 0x7c057803701ba 0x7c37a867d01c2 0x2ae02b80af0062 0x35c04c846300e5) (w 0x386061831481bb 0x205c40686ed0ea1 0x14c06180cc81cb 0x297a066c0e10076)))))) (q (q (q (q (q (w 0xefc37c84ef0b6e 0x1bdc02b84c70d42 0x20cc18b881f106a 0x33441d8037101e) (w 0x2ae05580af003e 0x1972066c41d0b41 0x1b6403b80e182da 0x33402780b10146)) (q (w 0x2bc44986810062 0x13a073c057003e 0x2d402b80e9819a 0xc444980e70d02) (w 0x1192073c01f015e 0x12406b807317f6 0x3a2075c0530076 0x2d439840ed816a))) (q (q (w 0x207c1df806e81df 0x39c02b8833062e 0x1be0578031003e 0x152034c0691729) (w 0x16410a80e78e26 0x1bc0348045011a 0x3ac45740698156 0x1a401d8044811b)) (q (w 0x1a6037804100de 0x643a482cb05c1 0x472055cca700df 0x2bc26181210712) (w 0x3c601b88930ce6 0x3302079c069003e 0x1a407980d70f3e 0x1bdc35080d30062)))) (q (q (q (w 0x34e057801f006e 0x34c208848900b9 0x2bc00f80310dea 0x115c05a833e81a7) (w 0x14406a821106ce 0x2a401b803b00a6 0x14404780f080a3 0x7c018806901a6)) (q (w 0x26dc3304051815e 0x18409486530cba 0x1460288056811f 0x194c32e862b0cc1) (w 0x2c405a861b0242 0x356146810a81a7 0x2aa078c0af1599 0x198c0278215051a))) (q (q (w 0x224c34080310c66 0x1a407880af003e 0x34c078808f01e7 0x43a047c0af0062) (w 0x1b640ce804f051a 0x1abc449868101e3 0x2bc01880d30dee 0xadc14680ac81ef)) (q (w 0x1a04053804f00aa 0x152c2c8819d1126 0x101c07b806100ca 0x34c359808f000e) (w 0x2bc0188037003e 0xb5c045404f80ae 0x186c0a780658146 0x23e22780b1016a))))) (q (q (q (q (w 0x2a404780f300ad 0x28e0348051009e 0x28c094866700c9 0x2a40288069089e) (w 0x3c40184065809e 0x1bdc35788930d02 0x8c07340a3815e 0x10c0098215040a)) (q (w 0x1840b080a90a4a 0x23c03280070146 0x19cc02780a900ae 0x2bc034801f1126) (w 0x1ca009c03700a2 0x12fc05a846f1982 0x333a011c0d70896 0x2d0c021ccc108ba))) (q (q (w 0x8c027c8930d12 0x35c03480310f32 0xe444986890092 0x2bc02880370026) (w 0x584261401380ae 0xc42d0841100cb 0x18402b88930ce6 0x7c03480af0242)) (q (w 0xbd425f4073806e 0x8c48a8cc108de 0x12406b80af0062 0x4c034807300ae) (w 0x14400f88930d02 0x274035823a8027 0x186c02280128047 0x30c0708ac8808b)))) (q (q (q (w 0x14c449868100a3 0x7c02b80450076 0xcc1eb40138026 0x740f7403380d6) (w 0x20c052804a808b 0x26c21981e7003a 0xdc02b839d0406 0x1e402b401d8026)) (q (w 0x1a6009805f0097 0x20a039c1570095 0x23e35980238046 0x1604487409b82a2) (w 0x27415b8082813b 0x11aa04ec0690d66 0x186c0a680a38162 0x404d809d0d66))) (q (q (w 0x4c03483c9015e 0x1a6009807300ae 0x4c02f83c90299 0x12c039c0530076) (w 0x24a025c01300d2 0x25c43aa406980ea 0x242443e8835106e 0x1b8c00f808f0286)) (q (w 0x11041ff40758ada 0xbd45a1408f96b6 0x2c404783cb0b8e 0x8e40568077029a) (w 0x224c340801f056e 0x12c1e4803700ea 0x54402f807300d2 0x4c057800102ae))))))) (q (q (q (q (q (q (w 0x2b406a886e80ef 0x2d0c3ab813e811f 0x23c47a82d900de 0x1dc04584070162) (w 0x1ae435780750046 0x7c2b686f70c96 0x12c2da84e9006e 0x55c02f807302a2)) (q (w 0x4c057800100d2 0x53403580a28047 0x1a4011861b0106 0x55c02f80730792) (w 0x15c05780130002 0x53405883668047 0x54435a801d0012 0x2bc009800102ae))) (q (q (w 0xa2004c0570046 0x17c3378037073a 0x240bc80af0002 0x2142000c0570026) (w 0x6840714009827e 0x4e46686e5031a 0x6a200ec5030add 0x166c286858b0492)) (q (w 0x1b2412086e50026 0x5a416a832f0dea 0x4e37b86a1170a 0x136c26e89791089) (w 0x6040a983cc8047 0x1022025c0010142 0x28432f818102a6 0x209c16d810c80bf)))) (q (q (q (w 0x662034c829105a 0x9403d407396ba 0x124403e40758242 0x1a2a03bc0530076) (w 0x405f866118c2 0x1cf203ec5ed0caa 0x34443e828d072a 0x10342e585030372)) (q (w 0x27c00f89090c7e 0x15b435c807d00da 0xe74062825b0002 0x5fa03ec031006e) (w 0x4047caf90666 0x1f41fe8037073a 0x1f4015802c80fb 0x2aca015c037073a))) (q (q (w 0xb600f81250bbe 0xde447581370395 0x50c4a083011586 0x674200805480fb) (w 0x2e4206807d0b8e 0x18fc36382b70b6a 0x4274802d001a 0xdc1ce802b0286)) (q (w 0xe74047402d818a 0x1f60008037005a 0x2d40dc8a6d0e79 0x18bc2818035051a) (w 0x15b435c807d0666 0x250401b839d005a 0x124a015c0010056 0x1c2c2088aa1168e))))) (q (q (q (q (w 0x2fc02d80b90676 0xb6449869104b6 0x1dec33086830efd 0x2814109821e806b) (w 0x20d203ec0310d22 0x1f43e08093968a 0x2c410e851b0012 0xc44b08035080e)) (q (w 0x1a442da801f005a 0x6c42b686b91126 0xac01b85ed0c5a 0x1c409040098002) (w 0x171a004c009005b 0x22c20081531206 0x154555800d00e3 0x36c363819d056e))) (q (q (w 0x400489410056 0xadc038805480fb 0x1c06d86c7033a 0xac004894100fa) (w 0x269c57140078002 0x224c06586910a36 0x35c01c80491212 0x1e00080070013)) (q (w 0x25040a18ac50109 0x2ec57c815f12c2 0x224c348817d003e 0x1c06385ed0c5a) (w 0x1c05e80c30002 0x1c06180070096 0x1c7a003c0010012 0x26146873d18c2)))) (q (q (q (w 0x1684015c4af1065 0x2ec095808f0df6 0x45410e88cd006e 0x9403080210946) (w 0x1b438c404b8242 0x12c41b86610266 0x14d2025c121004a 0x7c010804b0162)) (q (w 0x3aa025c0070002 0x2e2c44980b50d12 0x1c625180390092 0x1c03880410095) (w 0x13a40e688d6800f 0x4003890f028e 0x60c0e980c08097 0x1f602580070002))) (q (q (w 0x31c40c8cf313fd 0x1f441488930d02 0x30c0258007003e 0xac37d404b8096) (w 0xdc05d812b0052 0x87446681ff02be 0x17b437a862d0912 0x4542518001003e)) (q (w 0x840908061000e 0x1c487804b00e2 0x132a003c04b0082 0x1a740004029892e) (w 0x2bbc06787308057 0xe5c033808110fe 0x15e461b89a30436 0x224c33986051632)))))) (q (q (q (q (q (w 0x104402d870a8097 0xdc21e804b130a 0xe7401580b906f2 0x1c0008029006e) (w 0x2d145f84029803e 0x5343b5865d006e 0x4017814f0296 0x17ac2a48196805f)) (q (w 0xe245c382cb11da 0x15b4371890910fa 0x21bc499800e8097 0xc04582b700d6) (w 0x48402680470096 0x2812007c961006e 0x33400786fd072e 0x82401888930d22))) (q (q (w 0x3e4b08037073a 0x207c3f6837b1069 0xdc1ce8209001e 0x7c0148031005e) (w 0x3a2007c0070002 0x20ca014c8930d02 0xac01487c10126 0xc400f8037073a)) (q (w 0x400780b1017e 0xa635d800f800e 0x235a017c18515f1 0xa4018842301b2) (w 0x7c37a86c9006e 0x3e00780070ac6 0x2d40188b5502a9 0x224c34080ec8053)))) (q (q (q (w 0x7c1ce80070056 0x3c01b80c50062 0x3c00f80c50052 0x20cc10480288057) (w 0x7c0628031168a 0x1f0401b839d106a 0x1c000800f0056 0x17a014c0c7001f)) (q (w 0xe74000802b8412 0xa4003800f006e 0x2edc4b08b168097 0x2dc05e8b5516a6) (w 0x12c44986910d02 0x30c007801f0052 0x4d40dd400f801e 0x35c04c801b0c92))) (q (q (w 0x13a00dc0530076 0x3140188799016a 0x12406b88930d12 0xdc007801b0072) (w 0xec046401b818e 0x3ba014c03900a6 0x12cc0728cc1083a 0x224c34886890bba)) (q (w 0x20d42f0880e8097 0x1a24014804b1632 0x35c01b801b1126 0x3e00780390092) (w 0x6e5a9806d06d9 0xe74012802f000d 0x3c08a8121006e 0x2dc00d40078002))))) (q (q (q (q (w 0x4840128007017a 0x27841914007801e 0x2d1415c401b8946 0x6c4b080e10162) (w 0x18425181150042 0x16840208121004a 0x224c340801f000e 0x128c00080370256)) (q (w 0x1e0078071001e 0x20a007c4110911 0x5340a0814f05ae 0x1954004401b92c2) (w 0x44a085ed0156 0xe941ab4029800e 0x2b4c4d883d10e16 0x1c21c8029030a))) (q (q (w 0x6c0008037073a 0xa3400c402986ce 0xa600380df0052 0x1064a0800900dd) (w 0x12fa014c0290191 0x16842088b1f07e2 0x2cbc192863f02ee 0x12e01888930d02)) (q (w 0x641d6800f06a9 0x1bd400f839d0096 0x400380bf0062 0xa40068075001f) (w 0x2d4c006c001006e 0xa6328881c8033 0x2b0c0ce805900a9 0x1b1c15b80a102be)))) (q (q (q (w 0x41ce802b1282 0x25c0ce80908057 0x23b416481d71836 0x12e13582b704fe) (w 0x7c02584e902ed 0x6c436380290046 0x224c34089611282 0x15b435c85ed0c5a)) (q (w 0xa6c38e4023818e 0x15d4476821b0dfa 0xcc02680548097 0x2584142804b00fe) (w 0x5da025c9a915f2 0x8c014804b003e 0x258401588930d02 0x34063839d0032))) (q (q (w 0x3405e8001006e 0x1403a8000801b 0x6a002c00d005a 0x2dc05880b50612) (w 0x303c003400d800e 0x7ac4874019800a 0x23d457c815b0112 0x1b040bf8b670466)) (q (w 0x9cc0a981570006 0xadc02a808b047a 0x18b435c86c91752 0x15b437a86730caa) (w 0x13402388930bda 0xe7405c803100f6 0x2c405a8037003e 0x400380b70242))))))))) (q (q (q (q (q (q (w 0xe00c8005001a 0x484012800f0de5 0x1601b800d0006 0x1405e8cdd00a1) (w 0xe7400f88930d02 0x9408a8961006e 0x11aa002c0030242 0x454566800700c6)) (q (w 0x14000802500f6 0xfa006c0030242 0x2b34003800d089e 0x484000802500f6) (w 0x360018115000a 0x57c2a5801d09f9 0x270c4a08429004e 0xcc08f400f80c2))) (q (q (w 0x25a457c815908d6 0xc3400789a9167a 0x2b340068177012a 0x45400f839d000e) (w 0x14012807b008e 0x18b444986810242 0x42b686b90bda 0x3600184a3006e)) (q (w 0x184225808f00c9 0x19cc08a801f073a 0x1c00680b71126 0xc0908025006e) (w 0x18fc039400f8002 0x1a41da848f066e 0x224c339839d1282 0x661c4856d0d72)))) (q (q (q (w 0xf140178087045d 0x130c4b383890032 0x8400784890822 0x7c37a800d016e) (w 0x128c08a80070002 0xc090802500c2 0xe01b839d000a 0x2406287990061)) (q (w 0x17b4344865500ee 0x35c01c80491126 0x128c0218914800b 0xc4027805c8013) (w 0xec434e840b0986 0x1a24004800518ee 0x2cbc1ce80d71126 0x1a5a002c0490072))) (q (q (w 0x14061800981ba 0x14c01d80070002 0xc2002c0370006 0x2ac027828d01ea) (w 0x19540208a8f0436 0xe406b80070bda 0x142358001006e 0x22000c0030092)) (q (w 0xc002c0530076 0x600080b3006e 0x14c01d8cb706cd 0x12000c0010006) (w 0xdc0008003016a 0xe005800180ae 0x2003c2f90001 0xbac000400985de))))) (q (q (q (q (w 0x3617e80008017 0x2007c0110001 0x1dc40004011802a 0x663fa8000802b) (w 0x3c00180110079 0xc13f863e8037 0x1fc200ec0bb0016 0x11bc5728aef13ce)) (q (w 0xefc449895d0ce6 0x7426587eb00ae 0xdc3ff834d0cc2 0xc000801f0fde) (w 0xd2010c00f0022 0x3c00f88930d22 0x333a011c0110006 0x15c44986891226))) (q (q (w 0x18400e84cb0fd6 0xdc3ff834d0042 0xc000801f0fde 0x1aca00ec00f0022) (w 0x160018037000a 0x2bbc5a482151289 0x241400280170732 0x7444986f70ce6)) (q (w 0x7c3f780370ffe 0xc00d80010cc2 0x33e2002c011001e 0x19cc01184a306de) (w 0x1fec33087f11126 0x5400f87ef000a 0xc00780010032 0x69435e401d8022)))) (q (q (q (w 0x4002801d0fd6 0x740b68056803b 0x1fec4498681003e 0xc0078011000a) (w 0x14402b401d8002 0x224c340801d0f76 0x44007801f000a 0x12f45ef401d8002)) (q (w 0x1fc400b86b301ae 0x1a2443383890732 0x224c1a688cf0ce6 0xdc05787ff0fd6) (w 0x1fec00f87ef003a 0x40018661000a 0x7ca002c00f0022 0x2c0008ce713d2))) (q (q (w 0x1e004800d000e 0x257423389ad1309 0x96c3fd8bfb06be 0x1a2425187eb000e) (w 0x5c577838b071e 0xd3444986731446 0xdc3ff801f0fde 0x5400c87f1000a)) (q (w 0x40088003001e 0x7c4fd87ee800f 0x2600087f10836 0x12b44ae83bf00ad) (w 0x1fec673880b0012 0x19cc57780070386 0x7c3f7834d1126 0x1fc400280370ffe)))))) (q (q (q (q (w 0x2fec53b40078002 0x18409080d70092 0x1a2400f87ef000e 0x3c01b87ff1126) (w 0x1e00080110006 0x2c05d80030c7d 0x158c26380128013 0x1fbc1a683870636)) (q (w 0x1fec4498673003e 0x1ffc26580c70012 0x6400a8005006e 0xc008800f0002) (w 0x1e444ae400980ae 0x243f58057077e 0x7c3f78aef0712 0xdc3ff88930ce6))) (q (q (w 0x592004c001000e 0x25b463b812108de 0x1a24003800900c2 0x7c3f7834d1126) (w 0x3c00280370ffe 0x1e00080110006 0x55c02280d70115 0x174402b8079199e)) (q (w 0x70c1c487fb19ce 0x7c3f7834d15de 0x1fac44986890ce6 0xdc3ff8007015e) (w 0x2c008801b000a 0x23b2004c0010176 0x1fc10a874f024e 0x5c00480611692)))) (w 0x6c002800708e6 0x30002 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.H3 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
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
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  intro h28 h31 h32 h39 h55 h59 h61 h62 h75 h79 h80 h95 h96 h123 h125 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u92 := (R u28 Z1394 28)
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
  have good : Claims4 f s2577050 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4095,(R u1 Z8 1),(R u1 Z8 1)⟩,(R (R Z1155 u31 31) u55 55),(R Z2191 u59 59),Z3339⟩,⟨Z378,(R u28 Z1343 28),(R u62 Z2343 62),Z3722⟩,⟨(R u79 Z658 79),(R u98 Z1736 98),(R (R Z2646 u119 119) u123 123),Z3899⟩,⟨Z966,(R (R u39 Z1979 39) u55 55),Z2912,Z4002⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4125,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u32 Z1196 32),Z2232,Z3521⟩,⟨(R u65 Z437 65),Z1453,(R u63 Z2394 63),Z3789⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),Z1780,Z2682,Z3920⟩,⟨Z1027,Z2029,(R u62 Z2972 62),Z4021⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4143,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1239,Z2261,Z3591⟩,⟨(R u75 Z554 75),(R u62 Z1507 62),(R (R (R Z2485 u80 80) u111 111) u128 128),Z3831⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1838 98),(R u125 Z2735 125),Z3938⟩,⟨Z1065,Z2077,Z3111,Z4041⟩⟩,⟨⟨⟨Z300,Z4163,Z300,Z300⟩,Z1288,Z2294,Z3639⟩,⟨Z628,(R (R u32 (R Z1630 u31 31) 32) u64 64),(R u98 (R u82 Z2577 82) 98),Z3868⟩,⟨Z922,(R u34 Z1910 34),(R Z2805 u126 126),Z3958⟩,⟨(R u82 Z1107 82),(R u34 Z2128 34),(R u62 Z3196 62),Z4060⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4099,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1167,Z2198,Z3441⟩,⟨Z395,(R u32 (R u28 Z1395 28) 32),Z2356,Z3739⟩,⟨Z671,(R u98 Z1742 98),Z2654,Z3905⟩,⟨(R u18 Z974 18),Z2011,(R (R Z2933 u59 59) u61 61),Z4006⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4129,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u32 Z1202 32),Z2239,Z3538⟩,⟨(R u75 (R u65 Z447 65) 75),(R (R Z1470 u31 31) u61 61),Z2446,Z3800⟩,⟨Z792,Z1799,Z2697,Z3924⟩,⟨Z1039,Z2053,Z2994,Z4026⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4147,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1251,Z2267,Z3613⟩,⟨(R u75 Z562 75),(R u62 (R u32 Z1515 32) 62),Z2511,Z3837⟩,⟨(R u18 (R Z900 u2 2) 18),(R u39 Z1854 39),Z2753,Z3944⟩,⟨Z1074,Z2088,(R (R Z3121 u92 92) u123 123),Z4045⟩⟩,⟨⟨(R u39 Z316 39),(R u18 Z1297 18),(R Z2302 u61 61),Z3665⟩,⟨(R Z640 u15 15),(R u34 (R u1 Z1669 1) 34),Z2594,Z3876⟩,⟨Z935,(R u34 Z1922 34),Z2875,Z3983⟩,⟨(R u82 Z1114 82),(R u98 Z2145 98),(R (R u62 (R Z3200 u61 61) 62) u64 64),Z4081⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4116,(R u65 Z30 65),(R u65 Z30 65)⟩,(R (R Z1180 u95 95) u119 119),Z2223,Z3488⟩,⟨(R Z404 u80 80),(R u28 Z1404 28),Z2370,Z3762⟩,⟨Z695,(R u39 Z1752 39),Z2665,Z3910⟩,⟨(R u82 Z997 82),(R u39 Z2017 39),(R u125 Z2943 125),Z4010⟩⟩,⟨⟨⟨Z141,Z4134,Z141,Z141⟩,Z1214,Z2247,Z3553⟩,⟨(R u79 (R u75 Z539 75) 79),(R u125 Z1491 125),(R Z2456 u64 64),Z3809⟩,⟨(R u32 Z796 32),(R u34 Z1810 34),Z2707,Z3930⟩,⟨Z1048,Z2057,(R Z3016 u126 126),Z4030⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4153,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1262,Z2271,Z3617⟩,⟨(R u75 Z595 75),(R (R Z1548 u96 96) u126 126),Z2537,Z3848⟩,⟨(R u82 Z906 82),(R u39 Z1868 39),(R u62 Z2767 62),Z3950⟩,⟨(R u18 Z1081 18),Z2111,(R u127 (R u125 Z3162 125) 127),Z4051⟩⟩,⟨⟨(R u79 Z331 79),(R u18 Z1306 18),Z2330,Z3684⟩,⟨(R u79 Z648 79),(R u98 (R u65 Z1695 65) 98),(R (R Z2616 u55 55) u59 59),Z3881⟩,⟨Z948,(R u98 Z1943 98),(R (R Z2883 u55 55) u64 64),Z3990⟩,⟨(R u82 Z1121 82),(R u98 Z2154 98),Z3318,Z4086⟩⟩⟩,⟨⟨⟨⟨Z88,Z4120,Z88,Z88⟩,(R u32 Z1187 32),Z2228,Z3495⟩,⟨(R u1 Z423 1),(R u32 (R u28 Z1412 28) 32),(R Z2380 u126 126),Z3773⟩,⟨(R Z720 u80 80),(R u39 Z1764 39),Z2678,Z3914⟩,⟨(R u82 Z1009 82),(R u39 Z2021 39),Z2965,Z4014⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4138,(R Z191 u66 66),(R Z191 u66 66)⟩,(R Z1229 u96 96),Z2255,Z3579⟩,⟨(R u79 (R u75 Z545 75) 79),(R u32 Z1501 32),Z2472,Z3826⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1827 98),(R (R Z2722 u55 55) u61 61),Z3934⟩,⟨Z1057,Z2065,(R u28 Z3086 28),Z4036⟩⟩,⟨⟨⟨Z276,Z4158,Z276,Z276⟩,Z1274,Z2275,Z3632⟩,⟨Z624,(R u32 (R u28 Z1617 28) 32),(R u34 (R u18 Z2551 18) 34),Z3859⟩,⟨(R u82 Z912 82),(R Z1899 u103 103),Z2783,Z3954⟩,⟨(R u18 Z1088 18),Z2117,(R u127 (R u125 Z3166 125) 127),Z4056⟩⟩,⟨⟨(R u79 Z343 79),(R u82 Z1332 82),(R u62 Z2335 62),Z3706⟩,⟨Z653,(R u98 Z1730 98),(R (R Z2641 u119 119) u123 123),Z3885⟩,⟨Z961,Z1955,(R (R Z2907 u119 119) u128 128),Z3997⟩,⟨Z1135,(R u98 Z2161 98),Z3328,Z4091⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4096,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1156,(R (R Z2193 u11 11) u59 59),Z3341⟩,⟨Z383,(R (R (R Z1367 u11 11) u31 31) u59 59),(R u62 Z2345 62),Z3726⟩,⟨(R u79 Z659 79),(R u98 Z1737 98),Z2647,Z3900⟩,⟨Z967,(R (R u39 Z1982 39) u55 55),Z2920,Z4003⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4126,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u32 Z1197 32),Z2233,Z3524⟩,⟨(R u65 Z441 65),Z1455,(R u63 (R u39 Z2396 39) 63),Z3791⟩,⟨(R u32 Z789 32),Z1792,Z2690,Z3921⟩,⟨Z1032,Z2031,(R u62 Z2977 62),Z4023⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4144,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1242,Z2262,Z3594⟩,⟨(R u79 (R u75 Z555 75) 79),(R u62 Z1509 62),(R (R (R Z2486 u80 80) u111 111) u128 128),Z3832⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1839 98),Z2736,Z3941⟩,⟨Z1070,Z2080,(R (R Z3118 u123 123) u128 128),Z4042⟩⟩,⟨⟨⟨(R u39 Z304 39),Z4165,(R u39 Z304 39),(R u39 Z304 39)⟩,(R u28 (R u18 Z1290 18) 28),(R Z2297 u61 61),Z3641⟩,⟨Z637,(R u34 (R u1 Z1663 1) 34),(R u98 (R u82 Z2583 82) 98),Z3873⟩,⟨Z924,(R u34 Z1916 34),Z2859,Z3959⟩,⟨(R u82 Z1108 82),(R u34 Z2131 34),(R u62 Z3197 62),Z4061⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4100,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1176 u95 95),(R u75 Z2200 75),Z3445⟩,⟨(R Z400 u80 80),(R u32 (R u28 Z1399 28) 32),Z2357,Z3756⟩,⟨Z674,(R u98 (R Z1745 u66 66) 98),Z2655,Z3907⟩,⟨(R u28 (R u18 Z981 18) 28),(R u39 Z2013 39),(R (R Z2934 u59 59) u61 61),Z4007⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z4130,(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,Z1205,Z2240,Z3540⟩,⟨Z486,(R (R Z1471 u31 31) u61 61),Z2448,Z3801⟩,⟨(R u32 Z793 32),(R u34 Z1800 34),Z2699,Z3926⟩,⟨Z1043,Z2054,Z2995,Z4027⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4148,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1254,Z2268,Z3614⟩,⟨Z565,(R u62 (R u32 Z1516 32) 62),Z2512,Z3840⟩,⟨(R u82 Z901 82),(R u39 Z1855 39),(R u62 Z2755 62),Z3945⟩,⟨Z1075,Z2091,(R (R (R Z3122 u92 92) u123 123) u128 128),Z4046⟩⟩,⟨⟨(R u39 Z319 39),(R u28 (R u18 Z1299 18) 28),(R u125 Z2308 125),Z3670⟩,⟨(R u79 Z645 79),(R u98 (R u65 Z1689 65) 98),Z2597,Z3877⟩,⟨Z936,(R u98 Z1932 98),Z2878,Z3984⟩,⟨(R u82 Z1115 82),(R u98 Z2148 98),(R (R u62 (R Z3201 u61 61) 62) u64 64),Z4082⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4117,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z1181 u95 95) u119 119),Z2224,Z3489⟩,⟨(R Z405 u80 80),(R u32 (R u28 Z1406 28) 32),(R Z2376 u126 126),Z3763⟩,⟨Z716,(R u39 Z1753 39),Z2670,Z3911⟩,⟨(R u82 Z999 82),(R u39 Z2018 39),(R u125 Z2944 125),Z4011⟩⟩,⟨⟨⟨Z146,Z4135,Z146,Z146⟩,Z1215,Z2250,Z3561⟩,⟨(R u75 Z542 75),(R u125 Z1493 125),(R Z2458 u64 64),Z3813⟩,⟨(R u32 Z797 32),(R u34 Z1811 34),Z2710,Z3931⟩,⟨Z1051,(R Z2059 u103 103),(R Z3017 u126 126),Z4031⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4154,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1265,Z2272,Z3618⟩,⟨(R u75 Z600 75),(R (R Z1549 u96 96) u126 126),Z2538,Z3849⟩,⟨(R u82 Z907 82),Z1877,(R u62 Z2768 62),Z3951⟩,⟨(R u18 Z1082 18),Z2112,(R u127 (R u125 Z3163 125) 127),Z4052⟩⟩,⟨⟨Z332,(R u82 Z1322 82),Z2331,Z3686⟩,⟨Z650,(R u34 Z1719 34),(R (R Z2619 u55 55) u59 59),Z3882⟩,⟨Z950,(R u98 Z1944 98),(R (R Z2884 u55 55) u64 64),Z3992⟩,⟨Z1129,(R u98 Z2157 98),Z3321,Z4088⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4121,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u32 Z1190 32),Z2229,Z3496⟩,⟨(R u1 Z424 1),(R u32 (R u28 Z1413 28) 32),(R u63 Z2385 63),Z3774⟩,⟨(R Z721 u80 80),(R u39 Z1765 39),Z2679,Z3915⟩,⟨(R u82 Z1012 82),Z2025,(R u62 Z2966 62),Z4017⟩⟩,⟨⟨⟨Z194,Z4139,Z194,Z194⟩,(R Z1234 u96 96),Z2256,Z3582⟩,⟨(R u75 Z548 75),(R u32 Z1502 32),(R (R Z2482 u111 111) u128 128),Z3827⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1828 98),(R (R Z2724 u55 55) u61 61),Z3935⟩,⟨Z1058,Z2067,(R u28 Z3087 28),Z4037⟩⟩,⟨⟨⟨Z281,Z4159,Z281,Z281⟩,Z1282,Z2276,Z3633⟩,⟨Z625,(R u32 (R u28 Z1618 28) 32),(R u34 (R u18 Z2557 18) 34),Z3860⟩,⟨(R u82 Z914 82),(R Z1901 u103 103),Z2795,Z3955⟩,⟨(R u18 Z1089 18),(R u34 Z2119 34),(R (R u125 Z3175 125) u126 126),Z4057⟩⟩,⟨⟨(R Z349 u103 103),(R u82 Z1334 82),(R u62 Z2337 62),Z3716⟩,⟨Z654,(R u98 Z1731 98),(R (R Z2642 u119 119) u123 123),Z3886⟩,⟨Z962,(R u39 Z1959 39),(R (R Z2909 u119 119) u128 128),Z3998⟩,⟨(R (R Z1151 u31 31) u55 55),(R u98 Z2163 98),Z3333,Z4092⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4097,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1158,(R (R Z2195 u11 11) u59 59),Z3397⟩,⟨Z386,(R u75 Z1381 75),(R u62 Z2348 62),Z3733⟩,⟨(R u79 Z660 79),(R u98 Z1739 98),Z2652,Z3901⟩,⟨Z969,(R (R u39 Z1983 39) u55 55),Z2921,Z4004⟩⟩,⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z4127,(R u75 (R u65 Z125 65) 75),(R u75 (R u65 Z125 65) 75)⟩,(R u32 Z1199 32),Z2235,Z3525⟩,⟨(R u75 (R u65 Z443 65) 75),Z1464,(R u63 (R u39 Z2399 39) 63),Z3794⟩,⟨Z790,(R Z1794 u103 103),Z2691,Z3922⟩,⟨Z1037,Z2051,(R u62 Z2978 62),Z4024⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4145,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1247,Z2265,Z3595⟩,⟨(R u79 (R u75 Z556 75) 79),(R u62 Z1510 62),Z2488,Z3833⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1841 98),(R u125 Z2744 125),Z3942⟩,⟨Z1071,Z2083,(R (R (R Z3119 u92 92) u123 123) u128 128),Z4043⟩⟩,⟨⟨(R u39 Z307 39),(R u18 Z1293 18),(R Z2299 u61 61),Z3644⟩,⟨Z638,(R u34 (R u1 Z1666 1) 34),(R u98 (R u82 Z2586 82) 98),Z3874⟩,⟨Z926,(R u34 Z1917 34),Z2871,Z3981⟩,⟨(R u82 Z1109 82),(R u34 Z2132 34),(R (R u62 (R Z3198 u61 61) 62) u64 64),Z4062⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4114,(R u65 Z28 65),(R u65 Z28 65)⟩,(R (R Z1177 u95 95) u119 119),(R u75 Z2205 75),Z3456⟩,⟨(R Z401 u80 80),(R u32 (R u28 Z1400 28) 32),Z2359,Z3758⟩,⟨Z675,Z1746,Z2656,Z3908⟩,⟨(R u18 Z983 18),(R u39 Z2014 39),(R (R Z2935 u59 59) u61 61),Z4008⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z4131,(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,Z1211,Z2241,Z3543⟩,⟨Z497,(R (R Z1473 u31 31) u61 61),Z2450,Z3803⟩,⟨(R u32 Z794 32),(R u34 Z1801 34),Z2700,Z3927⟩,⟨Z1044,Z2055,Z3001,Z4028⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4149,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1256,Z2269,Z3615⟩,⟨(R u28 Z584 28),Z1532,Z2513,Z3841⟩,⟨(R u82 Z902 82),(R u39 Z1866 39),(R u62 Z2761 62),Z3947⟩,⟨Z1076,Z2093,(R (R Z3123 u92 92) u128 128),Z4047⟩⟩,⟨⟨(R u79 Z328 79),(R u28 (R u18 Z1302 18) 28),(R Z2324 u111 111),Z3680⟩,⟨(R u79 Z646 79),(R u98 (R u65 Z1692 65) 98),Z2604,Z3879⟩,⟨Z938,(R u98 Z1937 98),(R (R Z2880 u55 55) u64 64),Z3985⟩,⟨(R u82 Z1119 82),(R u98 Z2151 98),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z4083⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4118,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1182,Z2226,Z3491⟩,⟨Z406,(R u32 (R u28 Z1407 28) 32),(R Z2378 u126 126),Z3764⟩,⟨(R Z718 u80 80),Z1754,Z2671,Z3912⟩,⟨(R u82 Z1000 82),(R u39 Z2019 39),(R u125 Z2956 125),Z4012⟩⟩,⟨⟨⟨Z184,Z4136,Z184,Z184⟩,Z1218,Z2252,Z3574⟩,⟨(R u79 (R u75 Z543 75) 79),(R Z1494 u95 95),(R Z2459 u64 64),Z3816⟩,⟨Z830,(R u34 Z1813 34),Z2719,Z3932⟩,⟨Z1052,(R Z2060 u103 103),Z3071,Z4032⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4155,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1267,Z2273,Z3619⟩,⟨(R (R Z617 u80 80) u92 92),(R (R Z1550 u96 96) u126 126),Z2539,Z3854⟩,⟨(R u82 Z909 82),Z1886,Z2776,Z3952⟩,⟨(R u18 Z1083 18),Z2114,(R u127 (R u125 Z3164 125) 127),Z4054⟩⟩,⟨⟨(R u79 Z334 79),(R u82 Z1323 82),(R u62 Z2332 62),Z3697⟩,⟨Z651,(R u34 Z1723 34),(R (R Z2620 u55 55) u59 59),Z3883⟩,⟨Z952,(R u98 Z1948 98),Z2898,Z3995⟩,⟨Z1130,(R u98 Z2158 98),Z3325,Z4089⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4122,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u32 Z1191 32),Z2230,Z3498⟩,⟨(R u1 Z426 1),(R u28 Z1418 28),(R u63 Z2388 63),Z3784⟩,⟨Z722,Z1766,Z2680,Z3916⟩,⟨Z1023,Z2026,Z2969,Z4018⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4141,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1235,Z2257,Z3587⟩,⟨(R u79 (R u75 Z550 75) 79),(R u32 Z1503 32),(R (R Z2483 u80 80) u111 111),Z3829⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1836 98),(R (R Z2726 u55 55) u61 61),Z3936⟩,⟨Z1063,Z2070,(R u28 Z3091 28),Z4039⟩⟩,⟨⟨⟨Z288,Z4160,Z288,Z288⟩,Z1285,Z2277,Z3635⟩,⟨Z626,(R u32 Z1620 32),(R u34 (R u18 Z2560 18) 34),Z3861⟩,⟨(R u82 (R Z916 u66 66) 82),Z1905,(R Z2801 u126 126),Z3956⟩,⟨(R u18 Z1094 18),(R u34 Z2122 34),(R u62 Z3194 62),Z4058⟩⟩,⟨⟨Z362,(R Z1337 u92 92),(R u62 Z2339 62),Z3719⟩,⟨(R u79 Z656 79),(R u98 Z1732 98),(R Z2644 u123 123),Z3895⟩,⟨Z963,(R u39 Z1962 39),(R (R Z2910 u119 119) u128 128),Z3999⟩,⟨(R (R Z1153 u31 31) u55 55),Z2170,Z3335,Z4093⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4098,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1161,(R (R Z2196 u11 11) u59 59),Z3399⟩,⟨Z389,(R (R (R Z1389 u92 92) u95 95) u123 123),(R u62 Z2349 62),Z3735⟩,⟨Z669,(R u98 Z1740 98),Z2653,Z3902⟩,⟨(R u28 (R u18 Z972 18) 28),(R (R u39 Z1984 39) u55 55),Z2922,Z4005⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4128,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u32 Z1200 32),Z2236,Z3536⟩,⟨(R u75 (R u65 Z446 65) 75),(R (R Z1469 u31 31) u61 61),Z2435,Z3799⟩,⟨(R u32 Z791 32),(R Z1795 u103 103),Z2696,Z3923⟩,⟨Z1038,Z2052,Z2989,Z4025⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4146,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1248,Z2266,Z3596⟩,⟨(R u79 (R u75 Z557 75) 79),(R u62 (R u32 Z1513 32) 62),Z2499,Z3835⟩,⟨(R u18 Z894 18),Z1852,(R Z2749 u119 119),Z3943⟩,⟨Z1072,Z2086,(R (R (R Z3120 u92 92) u123 123) u128 128),Z4044⟩⟩,⟨⟨(R u39 Z310 39),(R u18 Z1296 18),(R Z2300 u61 61),Z3661⟩,⟨(R Z639 u15 15),(R u34 (R u1 Z1668 1) 34),(R u98 (R u82 Z2587 82) 98),Z3875⟩,⟨Z934,(R u34 Z1918 34),Z2872,Z3982⟩,⟨(R u82 Z1113 82),(R u34 Z2134 34),(R (R u62 (R Z3199 u61 61) 62) u64 64),Z4063⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4115,(R u65 Z29 65),(R u65 Z29 65)⟩,(R (R Z1179 u95 95) u119 119),(R (R Z2217 u111 111) u123 123),Z3458⟩,⟨(R Z403 u80 80),(R u32 (R u28 Z1401 28) 32),Z2368,Z3759⟩,⟨Z694,(R u39 Z1751 39),Z2664,Z3909⟩,⟨(R u28 (R u18 Z985 18) 28),(R u39 Z2016 39),(R (R Z2938 u59 59) u61 61),Z4009⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4133,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1212,Z2242,Z3546⟩,⟨(R Z509 u66 66),(R u125 Z1482 125),Z2453,Z3806⟩,⟨Z795,(R u34 Z1802 34),Z2706,Z3929⟩,⟨Z1046,Z2056,(R Z3012 u126 126),Z4029⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4150,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1259,Z2270,Z3616⟩,⟨(R u28 Z585 28),Z1534,Z2525,Z3847⟩,⟨(R u82 Z903 82),(R u39 Z1867 39),(R u62 Z2762 62),Z3948⟩,⟨(R u18 Z1077 18),Z2102,(R u127 (R u125 Z3161 125) 127),Z4048⟩⟩,⟨⟨Z329,(R u28 (R u18 Z1303 18) 28),Z2329,Z3682⟩,⟨(R u79 Z647 79),(R u98 (R u65 Z1694 65) 98),(R (R Z2615 u55 55) u59 59),Z3880⟩,⟨Z941,(R u98 Z1942 98),(R (R Z2881 u55 55) u64 64),Z3986⟩,⟨(R u82 Z1120 82),(R u98 Z2152 98),Z3317,Z4084⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4119,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u32 Z1184 32),Z2227,Z3493⟩,⟨(R u1 Z414 1),(R u32 (R u28 Z1411 28) 32),(R Z2379 u126 126),Z3765⟩,⟨(R Z719 u80 80),(R u39 Z1763 39),Z2673,Z3913⟩,⟨(R u82 Z1008 82),(R u39 Z2020 39),(R Z2962 u123 123),Z4013⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4137,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1224,Z2254,Z3575⟩,⟨(R u79 (R u75 Z544 75) 79),Z1500,(R Z2460 u64 64),Z3823⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1826 98),(R (R Z2721 u55 55) u61 61),Z3933⟩,⟨Z1053,Z2064,Z3085,Z4034⟩⟩,⟨⟨⟨Z244,Z4156,Z244,Z244⟩,Z1273,Z2274,Z3620⟩,⟨Z618,(R (R Z1552 u96 96) u126 126),Z2541,Z3858⟩,⟨(R u82 Z910 82),Z1887,Z2782,Z3953⟩,⟨(R u18 Z1087 18),Z2115,(R u127 (R u125 Z3165 125) 127),Z4055⟩⟩,⟨⟨(R u79 Z340 79),(R u82 Z1331 82),Z2333,Z3703⟩,⟨Z652,(R u34 (R Z1729 u2 2) 34),Z2636,Z3884⟩,⟨Z960,(R u98 Z1949 98),(R (R Z2906 u119 119) u128 128),Z3996⟩,⟨Z1132,(R u98 Z2160 98),Z3327,Z4090⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4124,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1192,Z2231,Z3517⟩,⟨(R u75 (R u65 Z434 65) 75),Z1447,(R u63 (R u39 Z2390 39) 63),Z3787⟩,⟨(R Z723 u80 80),Z1770,Z2681,Z3918⟩,⟨Z1025,Z2028,(R u62 Z2971 62),Z4020⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4142,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1236,Z2259,Z3589⟩,⟨(R u79 (R u75 Z551 75) 79),(R u62 (R u32 Z1504 32) 62),(R (R (R Z2484 u80 80) u111 111) u128 128),Z3830⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1837 98),(R u125 Z2731 125),Z3937⟩,⟨Z1064,Z2076,(R (R Z3092 u59 59) u64 64),Z4040⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4162,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1286,Z2281,Z3637⟩,⟨Z627,(R u32 (R u28 Z1623 28) 32),(R u34 (R u18 Z2561 18) 34),Z3866⟩,⟨Z917,(R u34 Z1906 34),(R Z2804 u126 126),Z3957⟩,⟨(R u82 Z1103 82),(R u34 Z2125 34),(R u62 Z3195 62),Z4059⟩⟩,⟨⟨Z363,Z1341,(R u62 Z2341 62),Z3721⟩,⟨(R u79 Z657 79),(R u98 Z1735 98),(R (R Z2645 u119 119) u123 123),Z3896⟩,⟨Z964,(R u39 Z1971 39),(R Z2911 u128 128),Z4000⟩,⟨(R (R Z1154 u31 31) u55 55),Z2172,Z3337,Z4094⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
