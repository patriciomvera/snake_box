import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s2575824 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 119861129461846) (lf 155655) (lf 155655)) (lf 8486285992611741450374) (lf 14832771277) (lf 3178785)) (node (lf 3154255887) (lf 97318524510351) (lf 1761367) (lf 3359067)) (node (lf 100615582834835) (lf 1396146674501828646) (lf 778331) (lf 117657408552976)) (node (lf 18144022454295) (lf 1679555) (lf 7315529777) (lf 1597603))) (node (node (node (lf 2617434119) (lf 15705350250) (lf 2617434119) (lf 2617434119)) (lf 32438747504683) (lf 1504253957554880526) (lf 3359023)) (node (lf 114908697043081) (lf 401453) (lf 118211594469526) (lf 3506535)) (node (lf 119307280507017) (lf 3825655849) (lf 860261) (lf 13087473688)) (node (lf 2214846481) (lf 127008023060679) (lf 16376553650) (lf 100067235512366))) (node (node (lf 110510650499207) (lf 129204361715851) (lf 102157552558725185994768402) (lf 3359035)) (node (lf 5570453523) (lf 92487031319405306755432466) (lf 51133398278219) (lf 3309941)) (node (lf 32437673615371) (lf 172627285393434) (lf 127558852591782) (lf 13087506460)) (node (lf 1400995) (lf 13490512009) (lf 1693419988130267224) (lf 119858981978166))) (node (node (lf 13624254603) (lf 11879686285) (lf 1744981) (lf 3293509)) (node (lf 117108525703317) (lf 7852171315) (lf 1810525) (lf 3539325)) (node (lf 51129505521691) (lf 3825606689) (lf 1630361895557480490) (lf 14362001438)) (node (lf 30239724199943) (lf 129206375243915) (lf 3326211) (lf 12483231802)))) (node (node (node (node (lf 1204359) (lf 128657222615126) (lf 1204359) (lf 1204359)) (lf 7046897705) (lf 15906480269) (lf 3178789)) (node (lf 2080497671) (lf 792729753094504590) (lf 47834326425623) (lf 3244381)) (node (lf 118209782161559) (lf 101717107957927) (lf 778271) (lf 126453501706256)) (node (lf 52229017165847) (lf 1876169) (lf 202317387923504) (lf 14631067738))) (node (node (node (lf 10134560903) (lf 1876088) (lf 10134560903) (lf 10134560903)) (lf 58827831894059) (lf 663569) (lf 3522863)) (node (lf 7674566190327676371080) (lf 97318524493969) (lf 66526426882073) (lf 3391851)) (node (lf 6789122479188201341064) (lf 66524279136281) (lf 1941733) (lf 15369175064)) (node (lf 2214797329) (lf 963880284776317062) (lf 8121131123) (lf 117659421818926))) (node (node (lf 110511187435657) (lf 8633913990596238000266) (lf 133605092925651) (lf 3506491)) (node (lf 14161191059) (lf 102816485367955) (lf 12765570287955625000986) (lf 3408249)) (node (lf 120407060603027) (lf 103916399648923) (lf 7047274569) (lf 15369207836)) (node (lf 1384611) (lf 15638143177) (lf 7852630109) (lf 128655075131446))) (node (node (lf 11476885643) (lf 15906218125) (lf 7852466261) (lf 3342667)) (node (lf 30238247673875) (lf 12685058227) (lf 6241820701) (lf 3441023)) (node (lf 103914654638235) (lf 175925618933792) (lf 129758144315562) (lf 15435874334)) (node (lf 88859811084653856798556166) (lf 1053962173196812426) (lf 3514795) (lf 14631329882)))) (node (node (node (node (lf 1335435) (lf 15369715802) (lf 1335435) (lf 1335435)) (lf 15637749927) (lf 5436432399) (lf 3309861)) (node (lf 79174434898054) (lf 1450033) (lf 12617996332616565440534) (lf 3162467)) (node (lf 963853893275631750) (lf 101167352135846) (lf 1777825) (lf 85772107743256)) (node (lf 10551960966121102950414) (lf 1026937276964864194) (lf 64329148424243) (lf 15435874339))) (node (node (node (lf 11208351879) (lf 133056611369066) (lf 11208351879) (lf 11208351879)) (lf 90068884478223274941366282) (lf 1728595) (lf 3326259)) (node (lf 7674638256168252833928) (lf 32439284441139) (lf 14564384981) (lf 3408241)) (node (lf 7969822190145161576584) (lf 8120639513) (lf 1612345848116297798) (lf 10201530392)) (node (lf 10805813393) (lf 5973286983) (lf 8121131061) (lf 126455514972206))) (node (node (lf 1812062219) (lf 3020251149) (lf 133604958691475) (lf 3408193)) (node (lf 12013756563) (lf 133603213631667) (lf 121510733439131) (lf 3539321)) (node (lf 120409073868947) (lf 103366643826858) (lf 1049465172316979368) (lf 10469965852)) (node (lf 1482921) (lf 6107537483) (lf 25502253148) (lf 13087752250))) (node (node (lf 95117487743115) (lf 26941189349391) (lf 14564368595) (lf 3490127)) (node (lf 30238650327059) (lf 12416622741) (lf 14832853197) (lf 83572547584016)) (node (lf 121506572181645) (lf 680003) (lf 893035) (lf 11677319203)) (node (lf 100616656707719) (lf 7315497035) (lf 3211543) (lf 15435874371)))) (node (node (node (node (lf 873787397950750854) (lf 14630715482) (lf 873787397950750854) (lf 873787397950750854)) (lf 12416524425) (lf 6375956495) (lf 3162411)) (node (lf 97316511015053) (lf 3288719401) (lf 118761685926086) (lf 3359079)) (node (lf 48930482233365) (lf 100617260679318) (lf 106994141352965631956762658) (lf 95667712540696)) (node (lf 18144022470673) (lf 6912925767) (lf 1666395641519685682) (lf 16241279011))) (node (node (lf 13356032135) (lf 129204361732267) (lf 63228026216531) (lf 3473719)) (node (lf 3422740499) (lf 63225610002451) (lf 119311441666201) (lf 3539313)) (node (lf 50029859676187) (lf 101717040857256) (lf 128108608413863) (lf 95667980976156)) (node (lf 352291) (lf 7047159881) (lf 134705476960436) (lf 102266795671606))) (node (node (lf 5033385995) (lf 12684992683) (lf 133605361344659) (lf 3522881)) (node (lf 10182981059645284720658) (lf 8929043885775664726162) (lf 120960977617050) (lf 3391869)) (node (lf 981886983818403986) (lf 103916399665309) (lf 58830516477995) (lf 12214255646)) (node (lf 1876149) (lf 58829979607051) (lf 3195139) (lf 15369453626))) (node (node (lf 918828891648401546) (lf 1360113478899417102) (lf 14832836821) (lf 3473751)) (node (lf 47830836371463) (lf 16443154581) (lf 14832803997) (lf 95667175669776)) (node (lf 8117414157133615939732) (lf 1728707) (lf 130307833233612) (lf 12482723875)) (node (lf 127005875364007) (lf 14027432139) (lf 3408159) (lf 16241279043))))) (node (node (node (node (node (lf 155659) (lf 14362124374) (lf 155659) (lf 155659)) (lf 8486322021408760414342) (lf 15906513101) (lf 3244321)) (node (lf 25840603750411) (lf 96218744414351) (lf 48934106587207) (lf 3391835)) (node (lf 118207768879251) (lf 1396146674501828630) (lf 6376087583) (lf 119856431841296)) (node (lf 18144022454287) (lf 1745091) (lf 7047094321) (lf 14362001443))) (node (node (node (lf 4764917767) (lf 16241279077) (lf 4764917767) (lf 4764917767)) (lf 58827026571307) (lf 1712209) (lf 3440943)) (node (lf 114910844559501) (lf 401449) (lf 1777753) (lf 3539303)) (node (lf 119307280490633) (lf 3825655833) (lf 893029) (lf 117657945423896)) (node (lf 18143888220177) (lf 118210990497927) (lf 134156727763122) (lf 102266258800686))) (node (node (lf 92919001325703) (lf 129205167022219) (lf 102158438002440724053245970) (lf 3391803)) (node (lf 10134659219) (lf 102816619602099) (lf 52232909905995) (lf 3342709)) (node (lf 50029859659787) (lf 172627285327898) (lf 15503769766) (lf 117658213859356)) (node (lf 1466531) (lf 14564335817) (lf 1693419988130267192) (lf 12214640694))) (node (node (lf 10403045515) (lf 15906250925) (lf 5973385299) (lf 3342661)) (node (lf 954862087250813074) (lf 7852204085) (lf 6241869909) (lf 3359103)) (node (lf 10477894764999764770828) (lf 21475295280) (lf 130307900137643) (lf 14630469662)) (node (lf 56628540203047) (lf 129207314768011) (lf 3350935) (lf 14362001475)))) (node (node (node (node (lf 1335431) (lf 133055269191766) (lf 1335431) (lf 1335431)) (lf 11879653543) (lf 8707854109071898132620) (lf 3195173)) (node (lf 3154370575) (lf 96768768688270) (lf 12617996333166656897094) (lf 3342685)) (node (lf 118209782145171) (lf 101717107859607) (lf 1810649) (lf 128652524994576)) (node (lf 17044242358287) (lf 1745101) (lf 202317119488048) (lf 1876003))) (node (node (node (lf 11208302727) (lf 128658296356966) (lf 11208302727) (lf 11208302727)) (lf 58827026554891) (lf 14027432081) (lf 3162419)) (node (lf 7674638247921714299016) (lf 97318457409704) (lf 66526426865689) (lf 3457387)) (node (lf 7969714099905612644488) (lf 3825639449) (lf 2007269) (lf 126454038577176)) (node (lf 10625473221738958618640) (lf 1035937878814244998) (lf 66528306159669) (lf 119858445107246))) (node (node (lf 900812294115631238) (lf 8633913991695749628042) (lf 118211795902611) (lf 3522875)) (node (lf 10403111059) (lf 133603213615283) (lf 12765570287955624935450) (lf 3424633)) (node (lf 102814874558603) (lf 103916399583387) (lf 8121032777) (lf 126454307012636)) (node (lf 1417379) (lf 15638012041) (lf 208914994790492) (lf 133053121708086))) (node (node (lf 13624369291) (lf 8707709976289488486540) (lf 7852499029) (lf 3359055)) (node (lf 30238650343447) (lf 12148170901) (lf 6241755165) (lf 3473791)) (node (lf 103914386186389) (lf 1597507) (lf 129758144315562) (lf 15704342558)) (node (lf 100617059377319) (lf 1679437) (lf 3547567) (lf 1876035)))) (node (node (node (node (lf 1597579) (lf 126458467762266) (lf 1597579) (lf 1597579)) (lf 12416589993) (lf 5436399631) (lf 3326245)) (node (lf 95667109314694) (lf 3288719405) (lf 119311441748167) (lf 3260771)) (node (lf 963870385950048390) (lf 101167352135830) (lf 120960776274080) (lf 10200793112)) (node (lf 10551960965571011592206) (lf 1630279) (lf 63228563054643) (lf 15436374118))) (node (node (node (lf 13355835527) (lf 15704457322) (lf 13355835527) (lf 13355835527)) (lf 90068884532266470469812234) (lf 50033618231379) (lf 3522869)) (node (lf 1204243) (lf 63225878454323) (lf 119311441764505) (lf 3441009)) (node (lf 7969822190145161560200) (lf 94300641405253634983526424) (lf 1612345848116297766) (lf 10469228572)) (node (lf 10805780625) (lf 7047028807) (lf 112434528969722038816768052) (lf 128654538260526))) (node (node (lf 2885804043) (lf 7315234859) (lf 133605361377491) (lf 3440961)) (node (lf 14161240211) (lf 133602945163411) (lf 121510733373595) (lf 3187075)) (node (lf 120409073868939) (lf 103366643826842) (lf 128108407095464) (lf 286750)) (node (lf 1876137) (lf 7181393995) (lf 3129438) (lf 117660227125306))) (node (node (lf 95118293082253) (lf 26941189316623) (lf 14832804051) (lf 3342675)) (node (lf 47830836371475) (lf 16443187381) (lf 14832853149) (lf 85771570872336)) (node (lf 121508719730829) (lf 811075) (lf 893005) (lf 11678277678)) (node (lf 127005875314855) (lf 6241787981) (lf 3375389) (lf 15436636262)))) (node (node (node (node (lf 1105927) (lf 15435874405) (lf 1105927) (lf 1105927)) (lf 15637881001) (lf 1504253957957566534) (lf 3244331)) (node (lf 114908697059469) (lf 401455) (lf 972895731106496662) (lf 3408231)) (node (lf 48932092911641) (lf 1515577) (lf 106994141370980030466244642) (lf 100065759117336)) (node (lf 2214846493) (lf 5839052807) (lf 1666395090623021106) (lf 16241680498))) (node (node (lf 7305658333200028598407) (lf 129205167038635) (lf 50033618214931) (lf 3506487)) (node (lf 5570224147) (lf 63225878437907) (lf 14564368537) (lf 3359091)) (node (lf 50031738724379) (lf 101716906541208) (lf 15571148998) (lf 100066027552796)) (node (lf 417827) (lf 14027399367) (lf 66528306077785) (lf 12214362166))) (node (node (lf 5033517067) (lf 11611234445) (lf 8043744303020015894674) (lf 3547567)) (node (lf 86321931657363) (lf 8929061900174174208146) (lf 120960977551514) (lf 3416479)) (node (lf 981886983818403978) (lf 103916399599773) (lf 1630362445917470794) (lf 12482723870)) (node (lf 1026919682631073954) (lf 99740291233316286277107722) (lf 3260675) (lf 126456320278586))) (node (node (lf 918828892453707914) (lf 1360113478899384334) (lf 16443449557) (lf 3490135)) (node (lf 47832447049751) (lf 1499191) (lf 14832738461) (lf 100065222246416)) (node (lf 8117414157133615939724) (lf 630857) (lf 130307833233580) (lf 12483584058)) (node (lf 127005338427527) (lf 14832738507) (lf 3473695) (lf 16241942642))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 15369683030) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1384489) (lf 14027432077) (lf 3293473)) (node (lf 2080497675) (lf 792729753094504590) (lf 48934106587159) (lf 3440987)) (node (lf 100615582834823) (lf 1396146674501730326) (lf 778327) (lf 9664503824)) (node (lf 52229017165851) (lf 1679561) (lf 202317388120144) (lf 14362632278))) (node (node (node (lf 4765048839) (lf 16242221170) (lf 4765048839) (lf 4765048839)) (lf 58827831877675) (lf 663629) (lf 3457327)) (node (lf 114910844559497) (lf 401425) (lf 66526426882133) (lf 3342697)) (node (lf 119309428007061) (lf 8120639543) (lf 958565) (lf 119856968712216)) (node (lf 2214830105) (lf 127007083520135) (lf 16309174450) (lf 11677491246))) (node (node (lf 110511187370119) (lf 6862972516324592599178) (lf 102158438020455122562727954) (lf 3440955)) (node (lf 10403094675) (lf 100617462112403) (lf 50033349713947) (lf 3252619)) (node (lf 50031738740763) (lf 1414162721943142426) (lf 1908841) (lf 119857237147676)) (node (lf 434221) (lf 15638077641) (lf 1693419988130136120) (lf 15369420854))) (node (node (lf 11476787339) (lf 12684992653) (lf 6241820755) (lf 3342663)) (node (lf 954862087519248530) (lf 11363716797751741530132) (lf 6241869901) (lf 3383707)) (node (lf 10478164982626875818004) (lf 21475295264) (lf 15839617226) (lf 827422)) (node (lf 56628540137479) (lf 981896882577490058) (lf 3449251) (lf 14362894422)))) (node (node (node (node (lf 1597575) (lf 14362280022) (lf 1597575) (lf 1597575)) (lf 12416524455) (lf 5436432455) (lf 3227941)) (node (lf 96216999387275) (lf 96768768655502) (lf 12617996333166656897046) (lf 3318163)) (node (lf 118209782145159) (lf 100617327796375) (lf 1810641) (lf 133050571571216)) (node (lf 10551960966121102983190) (lf 1876173) (lf 1990771) (lf 1335397))) (node (node (node (lf 13355786375) (lf 133056342933606) (lf 13355786375) (lf 13355786375)) (lf 58827831861259) (lf 14027399313) (lf 3277107)) (node (lf 7674638256168252850316) (lf 97318323159184) (lf 66526426767385) (lf 3285391)) (node (lf 7969822190145161576596) (lf 8120639541) (lf 1892455) (lf 128653061865496)) (node (lf 88521223381137) (lf 1646665) (lf 7852679253) (lf 11677769774))) (node (node (lf 900812294652502150) (lf 1417261) (lf 133605361361107) (lf 3350935)) (node (lf 12013723795) (lf 133602810945683) (lf 12765570287405265141786) (lf 3449251)) (node (lf 120407060603019) (lf 102816351084699) (lf 8121032745) (lf 128653330300956)) (node (lf 1482915) (lf 8560262142083443769480) (lf 25502318700) (lf 12214796342))) (node (node (lf 13624500363) (lf 1433647) (lf 6241820693) (lf 3408207)) (node (lf 47830836387863) (lf 16443154611) (lf 12839352759550854397980) (lf 3506559)) (node (lf 103914386186381) (lf 581699) (lf 15772237994) (lf 16241279006)) (node (lf 96218610196615) (lf 5436448843) (lf 3383707) (lf 1597541)))) (node (node (node (node (lf 1335443) (lf 128657491050586) (lf 1335443) (lf 1335443)) (lf 11879653513) (lf 6376005647) (lf 3162407)) (node (lf 1187857) (lf 3288719405) (lf 119311441748119) (lf 3309923)) (node (lf 1253401) (lf 828762948696850582) (lf 63229100089443) (lf 10200834072)) (node (lf 1318945) (lf 5839069255) (lf 1666395641519816786) (lf 15704342563))) (node (node (node (lf 11208417415) (lf 16241328242) (lf 11208417415) (lf 11208417415)) (lf 102816082665643) (lf 63227757764691) (lf 3359031)) (node (lf 1543675923) (lf 32439284424723) (lf 14564384969) (lf 3457393)) (node (lf 1269787) (lf 101717107974297) (lf 1612345848116068390) (lf 10469269532)) (node (lf 1335331) (lf 5973352521) (lf 134706483601589) (lf 133052584837166))) (node (node (lf 5033287691) (lf 7315267629) (lf 120410953375891) (lf 3473729)) (node (lf 14161436819) (lf 133603213598867) (lf 120410684874907) (lf 3219847)) (node (lf 837755303000948874) (lf 103366643761306) (lf 1925227) (lf 1335326)) (node (lf 1482925) (lf 6107521035) (lf 3162371) (lf 119859250413626))) (node (node (lf 112710479126669) (lf 25841409253391) (lf 16443416787) (lf 3359063)) (node (lf 47832446984211) (lf 12685058197) (lf 121510733455517) (lf 9663922192)) (node (lf 6936696433977169445004) (lf 1630403) (lf 892973) (lf 12214255651)) (node (lf 127004935774343) (lf 7315529805) (lf 3490077) (lf 15704342595)))) (node (node (node (node (lf 1543626759) (lf 15436914790) (lf 1543626759) (lf 1543626759)) (lf 15637749897) (lf 1504253957957566478) (lf 3309867)) (node (lf 97316511015049) (lf 3288719377) (lf 118761685926038) (lf 3424615)) (node (lf 101715094462613) (lf 3825655861) (lf 1876069) (lf 102264782405656)) (node (lf 18144022437905) (lf 6912794631) (lf 134706483585203) (lf 983075))) (node (node (lf 84122371432583) (lf 102816082649227) (lf 63227757748243) (lf 3522871)) (node (lf 3422773267) (lf 92484965266054652776169490) (lf 14564270233) (lf 3391859)) (node (lf 32437673615379) (lf 1531963) (lf 15571148966) (lf 102265050841116)) (node (lf 811043) (lf 14564270279) (lf 66528306077753) (lf 13087719478))) (node (node (lf 10403029131) (lf 15906218155) (lf 8929188018558074372242) (lf 3178821)) (node (lf 99516071190675) (lf 1482805) (lf 990912328639266970) (lf 3441021)) (node (lf 981886983751221386) (lf 103916332548268) (lf 1630362445917470762) (lf 548894)) (node (lf 1368103) (lf 129207314784459) (lf 3285391) (lf 128655343566906))) (node (node (lf 1171471) (lf 1360112928808026126) (lf 16443482325) (lf 3178841)) (node (lf 47832446984199) (lf 31339772796951) (lf 995415378645057692) (lf 102264245534736)) (node (lf 8117414155484147122316) (lf 11953940565911115726914) (lf 130307430383788) (lf 1597475)) (node (lf 127005875298439) (lf 15906480331) (lf 3490079) (lf 983107))))) (node (node (node (node (node (lf 1138823) (lf 126458199326806) (lf 1138823) (lf 1138823)) (lf 3825606697) (lf 15906611405) (lf 3326241)) (node (lf 25840603750407) (lf 96768768688294) (lf 48934106488855) (lf 3490139)) (node (lf 118207768879239) (lf 1396146124410372118) (lf 6376054815) (lf 15369109520)) (node (lf 18144022421519) (lf 1745097) (lf 202317388120112) (lf 14630469667))) (node (node (node (lf 9597689991) (lf 983141) (lf 9597689991) (lf 9597689991)) (lf 32438747488267) (lf 663625) (lf 3506479)) (node (lf 6493974569610265067656) (lf 97318524526737) (lf 66526426882121) (lf 3359083)) (node (lf 119309428007049) (lf 66524279136297) (lf 1908965) (lf 10201374744)) (node (lf 2214830097) (lf 127008023044231) (lf 2007157) (lf 13087653934))) (node (node (lf 92919001391241) (lf 8633859947400709554314) (lf 120410953392339) (lf 3473723)) (node (lf 12013707411) (lf 133602945179827) (lf 12765570287955625001034) (lf 3375481)) (node (lf 102814874558611) (lf 103916399648939) (lf 8121032807) (lf 10469810204)) (node (lf 10773348927599370633250) (lf 14027399305) (lf 1693419987324829752) (lf 126456051843126))) (node (node (lf 13624270987) (lf 15906349229) (lf 6241853525) (lf 3244363)) (node (lf 1237015) (lf 12416622771) (lf 6241869853) (lf 3408255)) (node (lf 10478164982626875817996) (lf 21475229728) (lf 15839617194) (lf 1875998)) (node (lf 88858040197222780681601030) (lf 1053954476615417994) (lf 3482023) (lf 14630469699)))) (node (node (node (node (lf 1204363) (lf 14630559834) (lf 1204363) (lf 1204363)) (lf 11342766217) (lf 6376005707) (lf 3260709)) (node (lf 96216999387271) (lf 96218677297294) (lf 12617996333166656798742) (lf 3514795)) (node (lf 819738705199775878) (lf 828762948696850582) (lf 1777873) (lf 9664659472)) (node (lf 10551960966121102983182) (lf 1876181) (lf 64329148555315) (lf 1876131))) (node (node (node (lf 10134610055) (lf 15436021862) (lf 10134610055) (lf 10134610055)) (lf 90067113590792198824411146) (lf 114912656949392) (lf 3309875)) (node (lf 7674638256168252850312) (lf 1466419) (lf 12691760790363645214744) (lf 3375473)) (node (lf 7969822186296669536392) (lf 8120639529) (lf 57731273482311) (lf 133051108442136)) (node (lf 10805813401) (lf 5436416071) (lf 8121131093) (lf 15369355310))) (node (node (lf 1138699) (lf 3288703019) (lf 120410819158163) (lf 3375425)) (node (lf 14161207443) (lf 102816619585683) (lf 121510733439179) (lf 3473785)) (node (lf 120409073885339) (lf 846779546229620890) (lf 108807751456828358694338600) (lf 133051376877596)) (node (lf 1417385) (lf 1663051) (lf 25502318684) (lf 12482797626))) (node (node (lf 86321394720907) (lf 26941189349415) (lf 7852433429) (lf 3457359)) (node (lf 47832447000599) (lf 12685090997) (lf 14832853205) (lf 3539327)) (node (lf 121508719730843) (lf 614467) (lf 1941613) (lf 983070)) (node (lf 127005338443943) (lf 6241755211) (lf 3178773) (lf 1876163)))) (node (node (node (node (lf 1597587) (lf 133055537627226) (lf 1597587) (lf 1597587)) (lf 15637815465) (lf 5033746447) (lf 3211559)) (node (lf 79724190736521) (lf 3288719401) (lf 118211661586583) (lf 3342691)) (node (lf 48930482233367) (lf 101167352037526) (lf 106993846205060452603936802) (lf 10939990040)) (node (lf 18144022470681) (lf 56630687899719) (lf 1666395641519816754) (lf 15704809578))) (node (node (lf 13355901063) (lf 96218878664843) (lf 63228026200147) (lf 3424567)) (node (lf 1812127763) (lf 63225878470707) (lf 14564384921) (lf 3482023)) (node (lf 32437673631771) (lf 101717107875993) (lf 1612345298024710182) (lf 10940022812)) (node (lf 319523) (lf 7047094345) (lf 134706416615604) (lf 11677925422))) (node (node (lf 2885902347) (lf 11879686315) (lf 133605092909203) (lf 3506497)) (node (lf 7748434236364146507923) (lf 6863008549520194945170) (lf 120960977617098) (lf 3375485)) (node (lf 981870491076804746) (lf 102816283967642) (lf 59930565173323) (lf 11677319198)) (node (lf 1876141) (lf 7181262859) (lf 3187075) (lf 12483076154))) (node (node (lf 112711552868493) (lf 1360113478899417126) (lf 14295916693) (lf 3424599)) (node (lf 30238650327047) (lf 16443220149) (lf 121510733389981) (lf 10939924496)) (node (lf 8117288054694580748428) (lf 1663171) (lf 130307900154029) (lf 12215148598)) (node (lf 100617059360903) (lf 7315628109) (lf 3359007) (lf 15705071722)))) (node (node (node (node (lf 2617368583) (lf 15704342629) (lf 2617368583) (lf 2617368583)) (lf 1400875) (lf 1504253957957533710) (lf 3326251)) (node (lf 114908697059465) (lf 3288702993) (lf 118761685827734) (lf 3457383)) (node (lf 119307280507029) (lf 66524279136309) (lf 827491) (lf 10201096216)) (node (lf 2214846489) (lf 98531217821732469624815622) (lf 16376553682) (lf 1335416))) (node (node (lf 92918464454791) (lf 129205167055019) (lf 63228026183699) (lf 3211577)) (node (lf 5570256915) (lf 92487031301390908245950482) (lf 1794139) (lf 3424627)) (node (lf 50029859659795) (lf 172627285393450) (lf 127558852591782) (lf 10469531676)) (node (lf 1368227) (lf 15638012103) (lf 66527500640313) (lf 117659958689846))) (node (node (lf 11476770955) (lf 12685025453) (lf 8929206032956583854226) (lf 3227973)) (node (lf 99516339658901) (lf 3825639475) (lf 120410617757850) (lf 3473789)) (node (lf 1286173) (lf 103915929829532) (lf 1630362445917274154) (lf 1597470)) (node (lf 56628540153895) (lf 120410282221707) (lf 3293443) (lf 133053390143546))) (node (node (lf 2080514063) (lf 97318524510375) (lf 9003002018649834406036) (lf 3342681)) (node (lf 84023517546404981246148614) (lf 31339772698647) (lf 6376087639) (lf 13087408144)) (node (lf 8117414157133615890572) (lf 1646787) (lf 7315726385) (lf 1335363)) (node (lf 6715398561535624495238) (lf 13758980237) (lf 3522847) (lf 1597560))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1be241bc4530931 0x127241cc2a50536 0x14ca2cec3130b3a 0x162a41dc1b7037a) (w 0x1b9434c483d9072 0x17de37285f6907f 0x1b3431148418c9e 0x210e372864e8c47)) (q (w 0x632422c84106cd 0x17ac32c4847828a 0xda42f486568cb3 0x1b3436548498bfa) (w 0x1aca426c6531097 0xe42365c6cb0d9a 0x1b94310484f8972 0x1702429c6c710a3))) (q (q (w 0x5143ed48558a8e 0x1b8c2e948579026 0x1b9437148598bda 0x1906372864090b7) (w 0x1b1a42ec5e70d3d 0x217e2e9885b90b6 0x1882430c6c70b85 0xc6c18946219086)) (q (w 0x2196108855290c7 0xc4a433c6e50d5d 0x1692434c10105a6 0x17ac2ff486b85a6) (w 0x21be10f856690db 0x9da438c23f051d 0xb44189487383c6 0x21de42886ae90eb)))) (q (q (q (w 0xda243cc2d106a1 0x1bb42e9487b8536 0x174c2f586ee90fb 0xe4c24545ff8bfe) (w 0x1d5c11f875a90ff 0x220e07383129103 0x63a442c107093d 0x86c1884887828a)) (q (w 0x20f62a3883c9113 0x162a445c22904f1 0x7ec2a045bf8b7e 0x70c16a8018911b) (w 0x18ae369862a911f 0x22460e382bf0c12 0x16e2449c3250601 0x16c42e6489585e6))) (q (q (w 0x2266015804c912f 0xf0e1dd83c3093d 0x15a234cc8670d31 0xd9244dc28b00ce) (w 0x193a44ec5ed0c9e 0x1b1432f489f8c82 0x1a26276837d0d12 0x642450c1f90a79)) (q (w 0x62451c3671082 0x1b5a452c7e50f0a 0xcdc09448a78bda 0x19be35b866e9153) (w 0x189c338c68f0ce1 0x22ae2f286368c4f 0x22b636c86db0ca1 0x22be0a4814d0031))))) (q (q (q (q (w 0x17e4458c6db0c85 0x1dec45787d49167 0x1e2400c48af8fa2 0x51c0a587898fd2) (w 0x62457c8af029e 0x198a3bdc7d10ef6 0x22d6309837d0bc6 0x213a374c6e90ba5)) (q (w 0x1414400484f8966 0x179c31248b78a02 0x56c00781589173 0x4c00b815482b3) (w 0x1424282876082b7 0x1e3e3c780189177 0xde426b48bd8722 0x1b9431a48bf86ee))) (q (q (w 0x230642685c48c6b 0xd02461c6350c9d 0x17a431d48c5855e 0x19de3668676918f) (w 0x1b1c464c6e50ce9 0x17f446383069197 0x1ef43bb8018918f 0x233635b86ea8eef)) (q (w 0x9ec312c5d30c4a 0x18a62f58628919f 0x203211bc2370515 0xc62468c7bf064a) (w 0x1b6c36c48d383f2 0x17a62f485fc91ab 0x182a2fec8430ce9 0x182e0e3863f0daa)))) (q (q (q (w 0x183c16085dd0c59 0x20143c281da8bbb 0x18fe32e837c8c1f 0x178e0e385e30c25) (w 0xd42309c52b0b41 0x12723c2c35300d2 0x70c18c48d788aa 0x8fc14348d9837e)) (q (w 0xdd41bc84a091b7 0x237e11f856891bb 0x19aa470c0d10031 0x1b6c34148e38dca) (w 0x17ee33785fa8d07 0x1d5a311c6230c6d 0x7e42a048e58a12 0x23a60fc828e91cf))) (q (q (w 0x1b8a475c4391025 0x210e2e983671086 0x14d2476c3750a85 0x14243b748ef8a8e) (w 0x2126424819091e3 0xcce413860b0665 0x182e3b987a70031 0x236646e88d90031)) (q (w 0x1db4479c5150ed5 0x23de17580e491eb 0x167a47cc4f702ed 0x8f414548fb8a56) (w 0x23fe225849c91fb 0x6fc10049018966 0x1da409b874a8403 0x1a3c37649038fb6)))))) (q (q (q (q (q (w 0x24162ff81908ddb 0x241e08082cf0625 0x1a9a484c5e70d69 0x21dc2c346a78dca) (w 0x1afe36686be9217 0x193c486c6e50d75 0x73c0ea8338921f 0xdd41bc849a9223)) (q (w 0x22b645683648937 0x1aea489c6a70dad 0xbbc1a946bb914e 0x235436448a785ce) (w 0xd9444f83408d93 0x188e311827c922b 0x182448bc6d30ba9 0x8ac48cc1c7000a))) (q (q (w 0x16a43b742238446 0x246e36d86bc8457 0x1a6a48ec90d0d8d 0x20ca34dc6bd0db6) (w 0x18841b346bd864a 0xabc187462184f2 0x175c2ea8004923f 0x175e2d485988bab)) (q (w 0x1cc2490c2570491 0xd0a491c323064a 0xc943d04925913e 0x24a61948712924f) (w 0x14da2f5c5eb0c95 0x179c31c464b83c6 0x1a4035856c8c73 0x194033856c9257)))) (q (q (q (w 0x24be1928368925b 0x19aa498c5470b8d 0x1952433c58b10ce 0xda42f3c6b50bce) (w 0xc943ff49338b12 0x24de15b859a926b 0xc0a49cc90b04f1 0x1362461c3651186)) (q (w 0x1adc355493b82a2 0x96412f828a8d57 0x24fe105828a927b 0xd0231cc6390d3d) (w 0x1b6c3544941856e 0x250e2f5833e8d53 0xc0243bc87704f1 0x179615785e50c6e))) (q (q (w 0x18de1bb837909bd 0x137a4a2c5710ba1 0x15c42c4494788a6 0x1a76366869c9293) (w 0xe42366c90b04f5 0xe4250490b89e2 0x11e41c8494b806a 0x253e1fd84d8929b)) (q (w 0xe42156c1d50559 0xcea4a8c4b1096a 0x11cc1c84953839e 0x255e277890a92ab) (w 0x1aba4acc4a90b89 0x18e4182495b8c6a 0x1aac2af46398a6a 0xc4c106820092bb))))) (q (q (q (q (w 0x1c5c00c495f8632 0x1b5c2e847178e42 0x19722f6c5ed12c3 0x245e1be8005122e) (w 0x258e15882b51231 0xc620e4c1c90031 0xc6c188496585a2 0x25a6168835692cf)) (q (w 0x1ea245ac8b5038d 0x13fc3d5496b8a0a 0xef41d4496d8f52 0x25c6229849c92df) (w 0x167a442c84f1109 0x113426c897388fa 0x17762ee81c692eb 0x25de148828b1071))) (q (q (w 0x6324a7c94f09bd 0x16924bcc50701da 0xb14189497b85a2 0x174c42d85c492fb) (w 0x1b9a4bfc5a910b7 0x174c26389818d06 0xf441ea89169307 0xf141dd8540930b)) (q (w 0x135c03583e6930f 0x23041b2498989b2 0x1a062f686809183 0x15c42ad498b898e) (w 0xb41e0804c931b 0x10ec2198916931f 0x12f425d83909323 0xf4c09c84ca9327)))) (q (q (q (w 0xbb417b8350932b 0x266609b818c932f 0x66637881990e21 0x2c405680270099) (w 0x24fe49f828e9337 0x267638c83310b8d 0x168a4cfc2d10b41 0x1bb433d49a1855e)) (q (w 0x268e24786ed8ba6 0x174a4d2c5ff108d 0xcdc18b49a78dce 0x1b6c37349a983e2) (w 0x172c36cc5d30db2 0x198e331837c8dcf 0x1b8c37286c710a9 0xe429e49ab8ba6))) (q (q (w 0x73c2a9853b135b 0x1a7a4d7c38b0afa 0x151c29885d3119a 0x233608487188d3f) (w 0x17b62e985ed0dc5 0x1a662c286990a61 0x268a4d8c68f0cf5 0x139c39c49a381f6)) (q (w 0x1bae37585d29367 0x1a7c3d849b58d6e 0x15f412e856c8d3f 0x1bba4dbc38b0f5e) (w 0xd162e983450bd6 0x269a4dcc3ab0931 0x1b642e646db8db6 0x169c2b7896d1377))))))) (q (q (q (q (q (q (w 0x238426c49bd8b3e 0x11f44dc89bd07c6 0x1dcc2cf85a508f6 0xd92470c9b70f4e) (w 0x196c31e49b78cb2 0x174c18186ef0c7b 0x26fe0778329137b 0x270624c80370939)) (q (w 0x11ec4e0896b1375 0x23842b7859f0b4e 0x270e1a6824491c3 0x154c29e830d03fd) (w 0x27140e7857c938b 0x1ebc4d7838b093a 0x167c2d2847b0ee6 0xea429d49c591c2))) (q (q (w 0xc1a4e3c1cf0aa6 0x271c2be49c98c7a 0x26bc1c587a7138a 0x26e2470c8e10f5e) (w 0x128c24c49af9382 0x271601b83169373 0x8024e3c2ed0b71 0xc4418989cb806a)) (q (w 0xc4c0e889ca939b 0x1a44e149cb8622 0x167c4e385a49387 0x23863d788e1138f) (w 0x16144dac9b50d69 0x27461cc848a939f 0x171a4e9c0fb0319 0x1c64198885f90be)))) (q (q (q (w 0x1c624eac4a3096e 0x20e419889d78366 0x1b1c2c385c713b3 0x6c44d949db8d5e) (w 0x1abc2c3883912c2 0x144c2e986e30dca 0x114c3d5850113aa 0x19724b0c7b10a8e)) (q (w 0x19761be86910da6 0x14c421385af0a36 0x1b1c350858510aa 0x19ec372868f0d5e) (w 0xe642a3848b0cea 0x1a5428d86988ceb 0x198437c868d0852 0x144c1be87190366))) (q (q (w 0x128c25384a50952 0x1ea44b583990cea 0xfac203840312c2 0x16343d687710f4a) (w 0x2384218856f0aaa 0x19d63d887b70a8e 0x19ee24588c913b5 0x15b427383cf1315)) (q (w 0x12a438c81af0e72 0x15f412e83990cf6 0x25b43d485470a26 0x11cc22687ab0892) (w 0x1ebc3d3839108e2 0x10c43d887b70cea 0x197233dc56f11c2 0x122c1e8851b094e))))) (q (q (q (q (w 0x19ac1cc841b0d32 0x1abc35b86e50cf2 0x19ec21185850d6a 0x11243d5896d0f52) (w 0x19d41c88461089a 0x1eb43b887a50a8e 0x15542c687a70f5e 0x1edc47084310ade)) (q (w 0x151c298466b8f62 0x19e606783128ceb 0x15dc00782450ad9 0x19ee1c8845b07fa) (w 0x136a34cc1f30a79 0x101c2bb856d1386 0x1a86226839107fa 0xea232fc65f06f9))) (q (q (w 0x1ad629d853d0072 0x1ad235bc1cf0aa6 0x21942a146e58a8a 0x1b6c32148658a76) (w 0x51436dc3430c87 0x87c12187a30eae 0x641fe85010ada 0x112422b83a70722)) (q (w 0x23843d387af0ee6 0x26ce17b835292c3 0x34c06a85a10b72 0x1e9c3b9845b0cf6) (w 0x21944b084bf11c2 0x15f233dc66b0f5e 0x1e9c33d838b0d6e 0x19ac3d7886512c2)))) (q (q (q (w 0x642a989ac8cf7 0x136c2dc806903a2 0xff420385a10ada 0x113422c83910d42) (w 0x1dcc432867b0f56 0x19ac47087a70f5e 0xf7427884d68cd7 0x154610885508cf7)) (q (w 0xdf2350c1450995 0xcc438c437d8cc2 0x23863d789c68cc3 0x258619881a506c9) (w 0x137a343c68f0d0d 0xd143d149c382a6 0x3ec18147a3869a 0x27764d587b093ab))) (q (q (w 0x26ba4efc0e108fd 0x27863d3896b0962 0x159c2b2806d07c9 0x279633587a713c7) (w 0x279e47084bf0716 0x2332321c6430681 0x1e8a466c9270662 0x16942b382af043e)) (q (w 0x167c23e84d9026a 0x279c3d588e10cd6 0x174c44e86e28f47 0x23844f087a28dc7) (w 0x174c4c084c88f47 0x23861cc841a913b 0x6412289c10d6d 0xf9426c80d1069a)))))) (q (q (q (q (q (w 0xe2c23d847d00da 0x91235bc5a50b3e 0x1ada4c0c34704b2 0x271c3d387af0ee6) (w 0x1e8c2b385650f5e 0x1fc0c746b78cd6 0x1e8e10788988ee7 0xb6a44cc0c711ed)) (q (w 0x6fc0ff42db8386 0x116e1bc845a83ff 0xb621d4c3750751 0xde422f42d98386) (w 0x9160e0824488bf 0x91a124c1c10491 0xddc1f242478382 0x11761bc845c87cb))) (q (q (w 0xeaa101c1bf0405 0x14ac2db43ab86ea 0xb5e0e182d68b6f 0x16e244ac52b1129) (w 0x70412545b98a56 0xf9e1bb83e68497 0x154a1f4c37707d1 0x14a42be45538a4e)) (q (w 0x15e629485788afb 0x24822bdc5290af5 0xdd44b748f78382 0x25be0e189809243) (w 0xe7a118c1b90461 0xdbc1ed439f86da 0x8ce0dc823287b7 0x16ca2a7c5210a9d)))) (q (q (q (w 0x6ec16045b38a4a 0xafe0dd82be8583 0x79a15ec1bb0579 0xdc422241e7836e) (w 0x11061b88440888b 0x8ba221c3710885 0x6dc0f4422f8372 0x14660de851883d3)) (q (w 0x146a28bc1bd0a2d 0x40c480451b837a 0x211e28188469203 0x22424c0c1051351) (w 0x1e7419948918376 0x88e0dc82228667 0x26424c2c36f1309 0x177c002499186e2))) (q (q (w 0x17862f080048bbf 0x122ecc5d90009 0x18240e340058bb6 0x182630681c68bb7) (w 0xb920e3c611038d 0x1bbc2e942e58c66 0x17d634785f48ba7 0x1a42172c65b05c9)) (q (w 0x1b4c30a460d8da6 0x185636986188c23 0x18222ecc6d50bb1 0x1b1432f46098d8a) (w 0x18ce35686928c33 0x1812002c6ad0009 0x1a342ef46058d1a 0xdf6346837c8bbf))))) (q (q (q (q (w 0x187a303c64d0c0d 0x1934318461f8c9a 0x178632685e08c63 0x620dfc1bf0031) (w 0x6d400c41cd839a 0x7060e08018836b 0x620e1c1c30031 0x1dfc00c41cb8396)) (q (w 0x196e3c680188c9b 0x6232fc7550031 0x1e6c00c468d8f26 0x1a4639b80188d1f) (w 0x62349c79f0031 0x1bdc00c46ad8f2e 0x2e00581da8033 0x76a008c01103b5))) (q (q (w 0x1e040ed4015802a 0x14661b9851883b7 0x146a28bc3730a2d 0x147c28c451b86e6) (w 0x145e28f85168a33 0x1e3a28dc51f0a35 0x1df40da46c58fde 0x19361b5864c836b)) (q (w 0x76a32dc7ed0cb5 0x1d7c32f41db8fde 0x1a363f9868c8cbf 0x1a42347c7fb0d1d) (w 0x1ffc34946918e82 0x1ab63fb86ac8d27 0x274a00cc6ff0031 0x141c4d146d38a0e)))) (q (q (q (w 0xe4422689e48dab 0x1bbe3d787a70d6e 0x1bde25384a506f9 0x19dc34a87378916) (w 0x1edc34f86e90a36 0x15542c687a50f5a 0x1adc37783eb0862 0x1ec44b687a90732)) (q (w 0x108c215883c8d3f 0x5f417580e28eab 0x139c09a8739035e 0x131c266896f0a26) (w 0xf3c1ff83e107f6 0xe2c21885650ace 0x6541b2417d8a02 0x1a0c0be85a08eff))) (q (q (w 0x1bac4848755134e 0x5f63d884570a02 0x1e0625184b71339 0x151c374884b02fa) (w 0x249a0bec5010f62 0x22542e188cd0b3a 0x212c3c0817d0b4e 0x1ec43db85470dd2)) (q (w 0x1adc280866b0716 0x5f63d5869f0dde 0x1334248818b0841 0x1bac34186770cde) (w 0x15922cec9a70dd2 0x1bbc335817d07ba 0xe4422683e482fb 0x7f416b469f80da)))))))) (q (q (q (q (q (q (q (w 0x70c1d3845a8ddf 0xe40df478181aa 0x9141a9853d01a6 0x7440ea82f70aa6) (w 0x21943c085a10b72 0x1e9c34f838b07ba 0x159c03686b70f5e 0x5f60be866b0aca)) (q (w 0x108c335c3d311c1 0x1d5a34fc6eb0cde 0x169c2b889bb0a06 0x5f43d987ab0b3e) (w 0x5f434f87b28d6f 0x1ebc1c884490f52 0x20e234fc7b10f4e 0x276c2c384a913ae))) (q (q (w 0x1bac42c85131212 0x1edc2b885470d3e 0x112423887a912da 0x1ec43d586b708e6) (w 0x1ebc1c8817d0f66 0x13bc4c4469f8f4e 0x1ebc1c8869f089a 0x70a34fc17d0f4e)) (q (w 0x1eaa35bc0110016 0xf4c266478d8a02 0x1e4e19883648f1f 0x260a3cbc683134d) (w 0xcc41b4479b87a6 0x24067895e8f3f 0xd4c12c824691c3 0x3c069824786ae)))) (q (q (q (w 0x25be42c864e92db 0x260e42c86d70b9d 0x16224cec65906cd 0x179c2c449a3936a) (w 0x274e2ef862e9353 0x249c46681dd062d 0xebc2e385350636 0x178c22d8663076a)) (q (w 0x168415082a301aa 0x16c42d785850b0e 0x1abc363885d0b4e 0x1eb442c86eb1376) (w 0x14042a387710f4a 0x1eac3db89c70ae2 0x5f43d987b10f5e 0x14d634f83eb0716))) (q (q (w 0x232e2e288cb0919 0x23363aa896b1369 0x1bdc15082a3038d 0x1abc4ed85b10b0e) (w 0x1e943d688591376 0x128c24549278ee2 0x21f449389b10a26 0x1ea4466896b0732)) (q (w 0x15c421884530a8e 0x14d427889c70f6e 0x1ebc34f838b07d6 0x14d60be87b30f62) (w 0x169234fc47312e5 0x1eaa23ac5a108ea 0x25ac28084491312 0x169c4dd48cd8f4e))))) (q (q (q (q (w 0x1ecc2b889278b3e 0x16743ab497382fa 0x1ea41e988650726 0x10c422684490f56) (w 0x5f43d985350f5e 0x1e9c3d7839112e6 0x276e41c836692e7 0x5f44b9869f1199)) (q (w 0x23363d387af0722 0x25ce20d839310c9 0x27863d7887d0ce2 0x27961cd8395122d) (w 0x167a4f3c4e71329 0x238c4b949e98862 0x10ac41c85890d5e 0x10c44e349738846))) (q (q (w 0xe2c3d784e11316 0x139c34089949317 0x10a449946818e72 0x1c6437c88390662) (w 0x24ce0ca81af0362 0x144c49986810ead 0x1edc2b889731316 0x233429a87af07a6)) (q (w 0x116a340c17d0f66 0x7f418b493381aa 0x262e4d4836692e7 0x21fa4cac96f06d1) (w 0x26c44e388650862 0x21fe3d787a910fa 0x249c4d4c49310c9 0x21fc3d985710f5e)))) (q (q (q (w 0x128c466838b0a6a 0x2642340c17d0d02 0x27ae0428089084e 0x168a4f6c5e10ce5) (w 0x7742a049ef8862 0x27ce1c989f18a8a 0x22d24fac5ff0319 0x15c42f649f7844a)) (q (w 0x27861e989e08bdb 0x268a431c2af10c5 0x10ac41c89a38ae2 0x23340be87b30846) (w 0x178c213866293f3 0x13a42de82a10b0a 0x17341b3832f065a 0x1eb439c83650ba2))) (q (q (w 0x6bc2b887710f4a 0x12a42898719032a 0x193c357887f0946 0x1ea44d3885911aa) (w 0x13c41f5838b0a6a 0x1edc46686810f56 0x5f60be87b313f2 0xcc41b2819f0ead)) (q (w 0x5f422989c68a6b 0x1a043d5838b0f5e 0xfe426b417d919a 0x5f6472817c8d03) (w 0x16a443fc4e11305 0x23360be87b50f6e 0x2332465c0ef1195 0x1ebc1c884ef0f1a)))))) (q (q (q (q (q (w 0x17f41b448cd8f4e 0x12a419880ed091a 0x6bc41c87190eae 0x1cda2fec1950362) (w 0x145c43286950726 0x21f448d89b10b2a 0x159239bc52d134e 0x17324fcc3cf0ade)) (q (w 0x1e9c4f189fb8ade 0x27f642c86d7097e 0x27fe0be87b50b52 0x15b4500c25d0af9) (w 0x27fe4ff87b69407 0x26ea502c8650f61 0x1edc0be87b50b52 0x27fe4ff87b30ae2))) (q (q (w 0x220a503c031037d 0xca44654a09855e 0x282e1ca89849197 0x1b942e04a0d8736) (w 0x283e4b785348dcb 0x28161c983991409 0x1ebc26b83cf0836 0x1eca508c87d0ce2)) (q (w 0x17342b785710aca 0x1ebc5024a1389aa 0xf3c50984da940b 0x19c45088a050836) (w 0x16a442c887d0dae 0x5f43da84230f6e 0x27fc3d588cd0a26 0x32c035860a940b)))) (q (q (q (w 0x12744e084d709b2 0x2764421460b888e 0x1edc42c864f06ca 0x182c3d48a05032a) (w 0x23343d387af0722 0x1c624ecc9ff0f56 0xe444ec84bb141e 0x27663db87a70f5e)) (q (w 0x182e3c6860b12d5 0x276430584b112d5 0x23343d387af0722 0x15d42b988b48c17) (w 0x22d62b885848f1b 0x23361e7813509b5 0x162a4b5c4310939 0x13222f3c3690bce))) (q (q (w 0x23824ecc13909ce 0x1e7c38c48e181aa 0x6c40ca81af1072 0x5ec06280e28f3f) (w 0xcc25049ff82fe 0x1ba442586e4940b 0x14f2372c7a713ba 0x81c2e149dd83ba)) (q (w 0x172a508c54d0b16 0x33c22f45cb8ae2 0x127a509c49f0932 0xfbc20d4a158212) (w 0xf8c26d4a1787e6 0xaf250dc14d1433 0x1541ed4a1d85fa 0x127a1edc41f0836))))) (q (q (q (q (w 0xfbc2ad4a1f8726 0x178c3524a2187ee 0x288e03180a88d4b 0x28622e5c5a90b95) (w 0x22640974a1982a6 0x136c034856c944b 0xefc29e4a2787c6 0xbdc2dc4a298a86)) (q (w 0x15941fd89e29457 0x28be1d3849e945b 0xd54518c2e905b1 0xe8c24f4a3386ae) (w 0x28de1d18390946b 0x90c51cc14b06a9 0x28f632783689477 0x28fe26d80d308b9))) (q (q (w 0xe2c27883dd0cf6 0x1ec43aa85129483 0x242437287370946 0x182c1f585fd0dd6) (w 0x16a43d287ad0f5e 0x1eac21c85550f6e 0xe144fe45fd8f52 0x1edc3d585a90bfa)) (q (w 0x4d446245fd8e72 0xd8a372c4d90b46 0x170a39bc2a3065e 0x3c22d48c58afe) (w 0x3e44c249fd87ca 0x25b606a896c9487 0x29163d985711375 0x17f2523c7b50b52)))) (q (q (q (w 0x1eac4c184e109ce 0x16a43058a471482 0x25fa2fec7b70f6a 0x128c25e86618cc2) (w 0x20f429d87b09307 0x10b41e2883d8776 0x1bac4848a478846 0x20e44214a498f6e)) (q (w 0x25fa525c1950366 0x144a526c4a90662 0x1c6452589831492 0x260e3db87a9149a) (w 0x23544c184e10b9d 0x1edc3da85a9134e 0x258439c45fd8bfa 0x1ce40d389da92c3))) (q (q (w 0x25844eb46f98df2 0x14d438c46f98df2 0x5f229ac17d097a 0x14d42894961948e) (w 0x14d62e986590f6e 0x16c42d787370f19 0x15f24c1c5d10b9e 0x13844c149d78476)) (q (w 0x1edc3b887a50f5a 0x269c46a85d30cb2 0x17f43b8c17d075a 0x1be63cf86f88f5b) (w 0x17f44b087ad0a6a 0x24242e986590f6e 0xf1428945358dd6 0x275c2b245fd8792))))))) (q (q (q (q (q (q (w 0x15cc2c2479f8ada 0x100c28947ad884a 0x283c38c84b70aca 0x10b441e49d787ba) (w 0x25442fe85130846 0x242437c89d70c16 0x1e9c2e986eb0cb2 0x17f63db85350f5e)) (q (w 0x198625184b70cc1 0x1ed42d485fd1489 0x1ed42d4887f0f6e 0xfe42b245fd8f6e) (w 0xeec50947a78806 0x27843d947af870e 0x182c3aa87a70f62 0x1be428984230f5e))) (q (q (w 0x1bac33086591212 0x1edc3da85350ba6 0x284a2fec5fd0f56 0x17f2305c3870742) (w 0x1edc3da85a910fe 0x19864da89608bfb 0x1984289896f0df1 0x17f40be84b50f6e)) (q (w 0x23544c145358a6a 0x19862e989a70cb2 0x14d62fe87710a69 0x136a2fec3cf09b5) (w 0x3c06986f987ce 0xc423aac98908ba 0x13d41c8477185a2 0x101c50047ab89ee)))) (q (q (q (w 0x8c23d7c5650ada 0x7fa3d8c6090c36 0x1ece29e853b0072 0xc6418b82e705b5) (w 0x10f407984908f6f 0x15dc0348244887b 0x28ba41ec5650ada 0xef435a487f821a)) (q (w 0x28fc26b49618a76 0x275e0a484d892df 0xd441aa80d105b1 0x176c30a822e93b7) (w 0x1ba435f859493c3 0x283e16783189403 0x11c0984a3f8216 0x1bb421c89d0948b))) (q (q (w 0x274622c85a48ddb 0x632523c4950625 0x197428c4a4981d6 0x25ce08289729497) (w 0xc42200c4010721 0xb441a94a4d83fa 0x29461d8841a949f 0x168232ec65d0a35)) (q (w 0x2aa499c59f1266 0x18342ed4a5384c6 0x9741224a558a36 0x29663d584da94af) (w 0x178a52dc5a90b9d 0x64252ec2a10546 0xb7c4484a5f81f6 0xdf436085b294c3))))) (q (q (q (q (w 0x115c085849c8d83 0x299622b849c94c7 0xd5a533c0fb108d 0xfec4aa4a6985aa) (w 0x29ae31682bc92ab 0x275a536c2b71185 0x11c422f4a6f88b2 0x14ec1e4886494e3)) (q (w 0x29d621c848c94e7 0x230253bc4390915 0x223c1a948c18b52 0x29ee157831094f3) (w 0x154a53ec2bb0ba9 0x1e3253fc3c9042e 0x1e2540c5b10b5e 0x7542be407987fe))) (q (q (w 0x33c0df4a838b72 0x15a43e44a85806a 0x9e2543c56f0ae2 0x12dc24f4a89843e) (w 0x2a3611f87c89517 0xd5a547c3310f99 0x15c42af4a91847e 0x2a561e984ca9527)) (q (w 0x1e842b88a8d150d 0x152c2a6878c950f 0x2a5e2b98588951b 0x2a6609e81410bc1) (w 0x173a54dc32d06c9 0x176a54ec36505c6 0xd9a149c293052e 0x50c2ef4297924a)))) (q (q (q (w 0x13e41c84925827e 0xcac1b24a9f89f6 0xd5417483569543 0x5400887769547) (w 0x167a552c00b0f8a 0xa32553c47b08e2 0x8fc1aa4aa9811e 0x2ab6238845a9557)) (q (w 0xa3a485c4791215 0x135a47bc28d11ee 0x14f2557c4db01a6 0x8fc1f34ab183de) (w 0x33c1ab894f09be 0x2ad61e985609567 0x15b42b383fd07c9 0x2a963e28aa4956f))) (q (q (w 0x263a55cc2d506a5 0x2aee05480ad042a 0x3160bd80c502fd 0xe42501ca030ac9) (w 0x258655389610792 0x1ef43bb888f13a1 0x2afe0f78286957b 0x2b061aa80d106a1)) (q (w 0x2b0e09c8503031d 0x9ea562c1dd0a85 0xadc2cb4ac783ba 0x1a6e34d85949593) (w 0x2b2e24c8a85093d 0x1652566c47909b1 0x157248ec855123a 0x1aac2c3853304de)))))) (q (q (q (q (q (w 0x21da137c90910ba 0xe4243bc9490452 0xd7a566c94f159a 0x2b4612f8acf85d2) (w 0x70a569ca71093d 0x11cc2004ad5819a 0x922200c4df09b6 0xbb416b4ad7839e)) (q (w 0xeaa56cc5a50b3e 0x128424e8adb877a 0x169256fc45515bb 0xbb42d24ae188a6) (w 0x1692571c4530b3e 0x2b962298ae305ae 0xc5a573c23d1465 0x6fc1474ae983f2))) (q (q (w 0x8440ff4aeb8382 0x9da576c53b0a86 0x295c2b24aef8452 0xf242a04a578ada) (w 0x2bce1d0839095e3 0x165257ac1dd130d 0x18542ed4af78a2a 0x2bee48d859895f3)) (q (w 0x246257ec2b70601 0x2b6a57fc3730a3e 0x2b6e250849d0066 0x15f2580c7af09b5) (w 0x128c50f4b0384ce 0xc40198542943f 0x2c1e2d485c2960b 0x128424e83a11599)))) (q (q (q (w 0xe8424f4acd91ba 0x2c2e01b85429613 0x270c22e847309b5 0xcfc0ee8a7a961b) (w 0x2c3e31485eb04ee 0x1172364c6c90b99 0x33c2d14b1188e6 0x2c56158833e9627)) (q (w 0x165a58bc5a9102d 0xff42b64b198a2a 0xa6c49c43fd8ace 0x20404586f49273) (w 0x2c7647285349637 0x162a58fc399083d 0x22c4824b218852 0x2c9607d848c9647))) (q (q (w 0x2c9e1ee84f109b5 0xff42b38b0306a9 0x250e4a185d29607 0x8be11785df0c39) (w 0x2094008800b0d1d 0x7040df82869653 0x2cae0ed80110016 0xa2c1438063140d)) (q (w 0x2caa596cac1140f 0x2cb41aa4b2b802a 0x1d9c5958235165b 0xe643b44b2f8ebe) (w 0x1344239845e9663 0x2c008865e89a3 0x2cce3b380150ece 0xc6259ac6c90b85))))) (q (q (q (q (w 0x225259bc1f7020a 0xea259cc5a108ea 0xbbc1a84b3b9452 0x84c1068286967b) (w 0x2d06239845a967f 0x2d0e26f894f07cd 0x23da022c0450255 0xd525a2c28f0472)) (q (w 0x2cf25a3c235127a 0x7dc1474b3d85ce 0x2d2e17383189693 0x178c5a6c6970a31) (w 0x2d461e9841a969f 0xa325a9c45715b9 0x11545a14b55841a 0x2d660fb831896af))) (q (q (w 0x1f1a2ccc90d0b31 0x101403d4b5b8a2a 0x26425aec0a7015e 0x2ada1e8c3d507a2) (w 0x8fc2b64ab7847e 0x27be2d389ee96bf 0x2d861c2838709f9 0x137c5b1c0d506a5)) (q (w 0x15c43b54b6582a2 0x12744e0810e96cf 0x2dae0f68aa896d3 0x8d411e81c11666) (w 0x2340df4b6d8ebe 0x2db41458287011e 0x23432f4b6d8ebe 0x23c1424b6f811e)))) (q (q (q (w 0xe425b8c2a903da 0xa325b9c42b085a 0x2cba5bac02f006a 0x99c13181cf03aa) (w 0x159c0368564965f 0xa34032824896ef 0x2de62a385868493 0x1240954b7b8536)) (q (w 0xb7c05c8a1c96fb 0x21f4338841c943b 0x5525bfc50107a6 0x1aa42ae415580d6) (w 0xf4c3b14b81934e 0x2e160a784d89707 0xeaa34dc69b0a61 0x2e1e22f8a130012))) (q (q (w 0x154a4e7c571139d 0x2e2e10d8b898792 0x14ea5c6c2290ab9 0x271a5c7c3c9077a) (w 0x1eca5c8caa70ece 0x24a42e14b938aa6 0x21645c886c7025e 0x1dbc2cf85a70a02)) (q (w 0x24a456687629253 0x151410d821d0752 0x9140f7853d1452 0x24a603687671666) (w 0x2b341f2838b138d 0x8e43d983bf0752 0x3343ac8929039e 0xb3416980d1018e))))))))) (q (q (q (q (q (q (q (q (w 0x1b43b3800901aa 0x2e4610d83169253 0xf941c58781138d 0x2e5e45d8942972b) (w 0x1d6c494865f074e 0x24a6157806d043e 0x1d7c1ee89750721 0xd341d28b950ece)) (q (w 0x1d9c3af8929111e 0x2422d492980da 0x115c32f4b958752 0xf745ca4b99874e) (w 0x116432f4b9b8722 0x2e6c1c283a513c6 0x24a42d284751732 0x1d9c3af856300da))) (q (q (w 0x11641f1865e9253 0x9ea4fec9fd13c7 0x27f44e346278c4e 0x1d9c1c383a1074a) (w 0xea24fec92907fa 0x2406880cd159a 0x1ad40e78552959b 0x2b3432f83a70afa)) (q (w 0x11d42b383e3089a 0x24a41fe89fd0722 0x249a566c75f0ece 0x140400383a90892) (w 0xe44566876307ca 0x159c1fe856f13fa 0x249e3b3875f1252 0xc4a494c38b1405)))) (q (q (q (w 0x1ecc16389fd9672 0x14f2566c1d10aa6 0xb5c0f98b919722 0x2b342dc8b330b42) (w 0xea449489c7092e 0x1c00782410486 0x15b42b2825d0ece 0x24a44e34acd924e)) (q (w 0x2e6649387671732 0x2e644948b95138d 0x2b364938767159a 0x18625cdc38b0af9) (w 0x122c33384a5094e 0x1abc47188c907b6 0x2ac37a84290b0a 0x154c4e382170862))) (q (q (w 0xe441f584090806 0x1514582802d1736 0x1d8445d86b50752 0x1d943ae87670ebe) (w 0x15bc3b783930aaa 0x249c2b6856504ba 0x2e62333cacd097e 0x2b34333894700d2)) (q (w 0x2aa333c9270ada 0x9f413b8b1b0522 0x90402f87570c4a 0x249c2b6821f125a) (w 0xe8445d83c10776 0x17e3338a2903ba 0x232a35ac459138d 0xc4c3ac48c98952))))) (q (q (q (q (w 0x4bc38984a91196 0x10c406a8a850192 0x24cc2d389c7112a 0x22ec02f865f0d6a) (w 0xe941e08a290ec2 0x199c1c383bd0742 0x17e3b3875f0ede 0x280a1d2c31705ad)) (q (w 0x1ad62a98667870a 0x150c108889580da 0x912465c05f0a76 0x354165865f03f6) (w 0x1ad2471c59f0b42 0x14ec2a182110ac6 0x3a42ee46b580be 0xc1418082950532))) (q (q (w 0x1b44314863d04ee 0x914194833d0b86 0x7f40fd87590eae 0x87c0ee87650ea6) (w 0x4bc38940e98ede 0x2bb40158a7301d2 0xb7429d85450b1a 0x2a1418982f90b4e)) (q (w 0x1d7c3b385b5138e 0x75447182ed05e6 0x3a602f85431196 0x138439981af02f1) (w 0x177626684c70276 0x1a1442583250b85 0x22dc46487130bba 0x115c06987630ec2)))) (q (q (q (w 0x7ec440865f13c6 0xc4c3ac80e904da 0xbe44e38431150a 0x16d417682f705e6) (w 0x754471876f0b4e 0x15142a187670ebe 0xf3c465805f0a76 0x197a074c6b50aca)) (q (w 0xbce06a82ed8dde 0xbe62d084750b71 0x2ccc11d88cb05e6 0x14ec2a1821101d2) (w 0xb4c57642f380be 0xbb62a182ed0012 0x8ec17682f30b49 0x232c0748b330472))) (q (q (w 0x17c29d85430422 0x7e459782d681d3 0xa7436642f383aa 0x24b405586f51636) (w 0x77429d854505da 0x159c2b7805f0a86 0x2be2176c75701d2 0x14c119831f064e)) (q (w 0x18f413b827b0602 0xa742c386b90c52 0x2bb458280ab0dea 0xbb419e82d10eb2) (w 0x168415782f30eae 0xe1c1e283cb0b72 0x1d943a9876f0aa6 0x8440ee85450aaa)))))) (q (q (q (q (q (w 0x15bc02f853b0a86 0x9a4131824d03aa 0x3a42b383fd0afa 0x271c1c388648157) (w 0x2ac02f876701aa 0x168423a8a8280bf 0x3a42b383fd00be 0x2ae035815c80bf)) (q (w 0x3a61c3838b085d 0x1732176c8d91149 0x19414342f38d76 0xc4406682da8b6b) (w 0xacc17245dd862e 0x1a161d5849e85cb 0x226a35ac3c70095 0x16d414646bb8482))) (q (q (w 0x1b3602f876c8b6b 0x1bbe10b82110519 0x5ea3abc1971491 0x18403d489b87fe) (w 0x22de06f813280f7 0x242a464c08b0321 0xde454248cb896a 0x134606984d091b3)) (q (w 0x154203cc06100f1 0xde44aa45518a4e 0x1a8628186a091c7 0x2c9235bc0150d6d) (w 0x13fc53a490b8a0e 0x25560868b58924f 0x19aa3c0c3790f01 0x140c4ec466b8a02)))) (q (q (q (w 0x1dce284877293b3 0x221a4f1c50113cd 0x141c21e48878a06 0x141e2838a5e887b) (w 0x22124f3c1bd15fd 0x22fc4c44885801a 0x297e47d89c69493 0x1bb2360c5250d81)) (q (w 0x18dc20046ed8a02 0x8be0dc822e8803 0x2a323c6c5230f19 0x148c5404a758a42) (w 0x1d5645f87549503 0xf922cec5090b39 0x2a162b2856700da 0x29da35bc1db0d6d))) (q (q (w 0x3c5734a7789fe 0x1e6e280879a951b 0x1eda502c02f1409 0xdc2a04acd83ee) (w 0x14ec4d683a895cf 0x2be628a8532935b 0xa32012c02503cd 0x146a0f3c07d03ba)) (q (w 0xfe41f24aff8d2e 0x2cbe2948a84964b 0x154a5acc069140d 0x23ba5ccc53d1452) (w 0x1b41224b9b8732 0x153a5cec5670aca 0xdc56a454f8d4a 0x159c1fe857c8d4b))))) (q (q (q (q (w 0x20b42a38834973f 0x20ac2a388329743 0x2e9600a8aea9747 0x2c00880150d25) (w 0x2cec2a14ba79052 0x2ea62d4880a9677 0xc4a5d5c0cb06a5 0xb4459c4bad8212)) (q (w 0x2ec616882f8975f 0x25425d9c4390b29 0x16a44124bb589f6 0x16a45944bb79052) (w 0x2c00880150d26 0xb0c35b4bb9976e 0x2ef600a81be9777 0x1f325dfc4290e19))) (q (q (w 0x2d8c49d4bc18b52 0x151c2e14b6382a2 0x2f1611f8b2c9787 0x2f1e1bb83810f3d) (w 0x27025e4c4530b3d 0x53c26d4bcb88a6 0x2f3e2d1876c979b 0x2eea5e8c3e31385)) (q (w 0x2f4e1ab835506b6 0xd3a5eac08f051d 0x29344e64bd7828e 0xd418949cd9776) (w 0xc4a526c2d10ee2 0x2f6601a81f11776 0x25325edc08f0cbd 0x127425088dd077a)))) (q (q (q (w 0xc40178316929b 0xd5c031893c97bb 0x4243894bdf86a2 0x2f8e48d859697c3) (w 0x2f965cf82630acd 0xc4a5f3c29d0de9 0x7e41884be98216 0xc5c0f98bba97d7)) (q (w 0x1b6452d4bed8626 0x13244f785ce97df 0x216434386d713df 0x2fce2808bf190fa) (w 0x14da5fac151140d 0x17c3b545378732 0x17025fcc76d17ef 0x2fee3c68a75094e))) (q (q (w 0x165a5fec2b70605 0xc42179c2b705e6 0x23b410d8bed0d4a 0x1a960f9853d0a86) (w 0x10824d9c9b3133d 0x251a5ffc87d0ce2 0x1ab2600c06900da 0x208400a80110016)) (q (w 0x301611a8ac09807 0x301e00a800b0381 0x1d12162c2c50621 0x14544094c09826e) (w 0x30260a28c089817 0x30360e582030b69 0x303e07d80eb0e45 0x1cca31cc1e30c71))))))) (q (q (q (q (q (q (w 0x2d42608c13b028a 0x14043c74b518a02 0x1d6c07687d28f1f 0x3b43df4c138e3a) (w 0x6260acc0f0e36 0x2c3464c178022 0x306640e8011002a 0x157a594c0151651)) (q (w 0x78c4174c1b879e 0x253426c4c1d8f9a 0x20da60fc453129e 0xe421e4c3bf0792) (w 0x253c31b83c90d3e 0x1082610c45309b2 0xc12611c3990116 0x2b5424e4c2581f6))) (q (q (w 0x30a614d8366984f 0xcfc1a080570461 0x2c4e56a8b129857 0x702204c4090af9) (w 0x161a616c103020e 0x18c43614c2f8aea 0x18c617082bf0b66 0x10741cc83d31055)) (q (w 0x78c4154c31883e 0x30ce13d888b0f92 0xaaa5c6c5711719 0x30d605680a9042a) (w 0x30de395819f0ed1 0x297a4cac3251329 0x168a61cc3790706 0x33424e4c3b85a2)))) (q (q (q (w 0x254a61fc0d5187b 0x10a44d1495383aa 0x9a413180ac9883 0x73c0ee8b989887) (w 0x91610f824504ee 0x2162622c1ed0519 0x10662a389390832 0x24e659c89cb05f1)) (q (w 0x156420c86af16f5 0x155c2b288088833 0x224a2abc3cf0ade 0xb4449c49cb8c7a) (w 0x16c452a49398fa6 0x13843304a558b52 0x108c1da81950a26 0x242432c858b06ce))) (q (q (w 0x2ce625186eb0ba6 0x16bc1da85730cb9 0x170c2c585870b52 0x194c32a884b1212) (w 0x22ec59c465d86c6 0x20343c188030fc6 0x171c42683629673 0x29544848c2e909b)) (q (w 0x22ec2a389ab0dd6 0x200c59c884d065e 0x30be40685470f06 0x2132623c1051149) (w 0x26044e6465d8cba 0x159c5bb823b114a 0x2162426c907100a 0x170c36389cd9176))))) (q (q (q (q (w 0x1e0c4018a551893 0x29443c64c4b901a 0x19bc23385570b02 0x1bac5f789ab1376) (w 0x146c3f18a551176 0x312c1968a5d0d2e 0x20342a382a10546 0x155e61788030f06)) (q (w 0x2e7c5f282671659 0x2ea22c0c23f0ace 0x1d82528c5a7133e 0x6143b04c2f8312) (w 0xabc625c341030b 0xd9c2e685a70b42 0x161c4e686ae989b 0x3146213837c989f))) (q (q (w 0x16c42d781c7084a 0x1e0c40187e3166a 0xd92629c5710a8e 0x23c4474c4b9896) (w 0x224c0ee85b5051a 0x312c3e98a510f7e 0x170c2d385a1055e 0x196431e85eb1096)) (q (w 0x273c2c286b90d66 0x15c42a387e518a6 0x17441f98c508d67 0x269c4dd88d50b5e) (w 0x312e45d88030fc6 0x312c628c8bb139d 0x1c04359832d038e 0xa4415282a10546)))) (q (q (q (w 0x151c3c18803189e 0x24e2359c571101a 0xd8c2af88d10452 0x1ae435786590d4e) (w 0x1ea414d8b7b0832 0x1454405852d0d66 0x10662ab8571101a 0x265a2abca5d0d85)) (q (w 0x238422d493980d2 0xb8c2ab85b29897 0x93410f8b9e8aaf 0x2b52629cc2b067e) (w 0xc440828b9f0482 0x7e45748723049a 0x2344198832d0bc6 0x200c1b187370636))) (q (q (w 0x202440387e50f06 0x203420c85170d2e 0x31544e6864e98ab 0x159c5bb824498ab) (w 0x152c1f9837c848b 0x17442c385890b5e 0x2424122856f0b9a 0x194432a885111aa)) (q (w 0x22ec2e942458c9e 0x178c1108c57961e 0x1cdc18d88d1065a 0x31543d4824506c6) (w 0x1e0c40187e30fa6 0x1a5c34a8809100e 0x91640684190a2e 0x151435288d10b85)))))) (q (q (q (q (q (w 0x9dc0ee853d1732 0x159c5bb821f0476 0x203420c8807100a 0x194c425864f10a2) (w 0x9142c087a913f6 0x194446a87e51012 0x14f42a2865c93f7 0x2344157830103ba)) (q (w 0x2ea452885a10f7e 0x201c40187e30b4e 0x1976122880d0832 0x27ea62ac3e30ad9) (w 0x18d632786350cba 0x2e7c5f68243188d 0x1c8c2f18907049a 0xcbc4688331065a))) (q (q (w 0x1e0c40288030636 0x145c34b8809100e 0x18d41b1880d0832 0x90c4cb4245848a) (w 0x21d43b882f911b2 0x2ebc4cf82d112f6 0x87c0ea8b9e8bc7 0xabc06a833f05ae)) (q (w 0x225a31ac5a10b3e 0x297452a832d118a 0x200c40682a10546 0x106428b86970f06) (w 0x212c32888d5048a 0xa6c3d4465d8ca6 0x1efa462c7e50b02 0x2c5429e82af1112)))) (q (q (q (w 0x183c2f581ef18a6 0x170c10f82390da2 0x201c2b7857f0ace 0x145c34b861f1012) (w 0x222616e87a90832 0x228462982b10f7d 0x2cd437085450bd6 0x29541968889112e)) (q (w 0x200c39b82a114ba 0x187c40488070f06 0x1a5c122865d101a 0xa6c3d484190a2e) (w 0x23143e9465d848a 0x91612288090cba 0x146232ec58d0bb9 0x16a452548898d2a))) (q (q (w 0x161c1db83f308d6 0x15c44a489450b9a 0x29742d48b4c918b 0x23144cbc8970b9a) (w 0x1e0c40187e30ae2 0x242432888d50832 0x27ee122880d0caa 0x292e2d485b1169d)) (q (w 0x21624cbc571132d 0x1ae435785eb189a 0x1f8c2e688c51752 0x20342b884191006) (w 0x1ea2462c9fb048a 0x14f445081dd15de 0x18a448485870a8a 0x234446286e10dbe))))) (q (q (q (q (w 0x27ec20c880706c6 0x2b5a462c2450ae2 0x29565cc82870b6a 0x14641588a5d0d2d) (w 0x1efc4688afd1126 0x18f452a81dd03f2 0x1ea440689970dc2 0x200c46282910536)) (q (w 0x155420c88070f06 0x9ea462c7d3048a 0x22840ee87a9082a 0x25242c385450a7a) (w 0x1b7c31488591212 0x29442e686e10dae 0x1064403836311a2 0x15c44fd88c5101a))) (q (q (w 0x73c3524415848a 0x1a960fc8b990b6a 0x14f40ee8c2f0609 0x23441b28b350a8a) (w 0x18f442c86a50f7e 0x1ea452586e10dae 0xa6c15182a1132e 0x200c2b884150522)) (q (w 0x10644038783100a 0x9144fd88c5101a 0x51c1648352848b 0x184401081e8882b) (w 0x2e6220cc8930606 0x2f7a352c53d0dde 0xcc56a4805847a 0x1bbc2da8ae90622)))) (q (q (q (w 0x150c5cc82170436 0x2e5a462c8a103f2 0x169c5d485a1055e 0x27343638b3910aa) (w 0x201c2a38567043e 0x16043e9880d118a 0x15bc62749978fca 0x23144038547132e)) (q (w 0x20024cbc80d0fca 0x130c1e784e109ae 0x2bdc4c685cb0862 0x26ec353890d11aa) (w 0x202c5d486af0d62 0x20242b886b30b0e 0x201c2a38245132e 0x130e40687e5118a))) (q (q (w 0x1f4c2d386351751 0x159c10f8b148c6b 0x15342b784670f1a 0x17342e785c50a96) (w 0x235442586350b86 0x193c32886530c82 0x1f8c2c087d306c6 0x20343df87e50f06)) (q (w 0x103e20789488d63 0x1a9c42c8909131a 0x1ace1b1864f0caa 0x234412286b11012) (w 0x6141a144c38986 0x87c62b87d28d63 0x21363d48567109a 0x161c4cbc5bd0b99)))))))) (q (q (q (q (q (q (q (w 0x1c8c426856f13f7 0x1b5c1b1831b0662 0x20344e6864f0d5e 0x193c1b147238986) (w 0x1c8c426c8d1139a 0x242420747239012 0x29442b885cd0dbe 0x21644c68b8d0fa6)) (q (w 0x103e40682450d4e 0x161c2b889970d65 0x203420786af0dae 0x15c426187a9048a) (w 0x2b22207c84d0e46 0x1e32261c80b1752 0x2182359c32d065e 0x130c179890d0afe))) (q (q (w 0x202c12287bf11a2 0x2032179c80d1752 0xec433a44c39892 0x26ac42e8465095e) (w 0x22ec3758bef1402 0xcc41968a5d0cfe 0x231440385470986 0x200c4058ba905e6)) (q (w 0x1ea412287e50f06 0xbce406840f0536 0x17ac42586350b85 0x1062232c5d30dd2) (w 0x16c42d085db055e 0x212c45585c30b4e 0xd0c2b7886e8833 0xd9431a81850b9a)))) (q (q (q (w 0x106432986450dba 0x1f4c3c1880308ca 0x17320c2c7bf0a5a 0x269c2f588d50c6a) (w 0x22ac44944198ba6 0x18d42d08645055e 0xd9231ac7bf0b4e 0x18f418287610312)) (q (w 0x18d42e686e10cb2 0x15fc29e81dd0832 0x1efc46881850a8a 0xa8c15087e5118a) (w 0x2034207829b0f52 0x14ca0c2c7d305e6 0x2174012c675004a 0x186c3088c2b0c8e))) (q (q (w 0x168430485db055e 0x6262a385a70b62 0x1baa012c5470049 0x1844012885d1176) (w 0x624261832d0bb6 0x9143c1880305f6 0x103c14d82a30542 0x96406854705e6)) (q (w 0x16d4146808f1149 0x16842cf81dd01aa 0xd920c4c5a70c6a 0x19642f5821f0d62) (w 0x170c2b786d10ace 0x23442328189166a 0x6144038547004a 0xa6c3d4829105e6))))) (q (q (q (q (w 0x202420782a50e02 0x1612012c7d3101a 0x1604012418587e6 0x103c14d87a90fca) (w 0x90414540259012 0x152c2138c508313 0xfbc52e846b0cc6 0x263444b85d10b9a)) (q (w 0x1bac4d386ab11aa 0x9143c188030fc6 0x942b8880d081e 0x23447e40259176) (w 0x8de0468236848b 0x150c59d821b1389 0x29ea179c53d1732 0x10660fc840f8636))) (q (q (w 0x11965ee81f70519 0x2e02261c1410ba9 0xa9459045818ae2 0x169423a845a8c13) (w 0x235434189ee8c37 0x1f40ee82848c6b 0x3dc2ea4285860e 0xa2610f82888c8b)) (q (w 0x362323c1dd050d 0x17fc3b940d988da 0x17fe14d884288db 0x176c261c13d0985) (w 0x191607886448ca7 0x224a33fc2291285 0x1ac60f18b7b12b6 0x71c28b85ab0b2d)))) (q (q (q (w 0x20c2ef45978d2a 0x30543b04087810e 0x95c13185688b57 0xcfc05e8a6084c7) (w 0x1841f347238686 0x16d45ba8ad48f07 0x1ea60fc8ae90622 0x19044238a090681)) (q (w 0x5141b3864f0bee 0x1efe28a859a8c83 0xc4234cc21b0d31 0x221a3e9c2e905de) (w 0xb4c4e848078116 0x218619a88b6909b 0x1d3a468c06704c5 0xc9439d48fd8b52))) (q (q (w 0xb064e982c092b7 0x265e1ac835b1549 0xd7a4e2c23d1471 0x27361a9835704b2) (w 0x27461b683710921 0x774139828d0a69 0xb02139c29100fa 0x15a2160c1bb017a)) (q (w 0xe6432545778aee 0x274e18e85da8c97 0x15da4f7c23f17a9 0x1fc4824a398476) (w 0x2956153828a94a3 0x22c3ac4a7b846a 0x248c547871a9593 0x30540778712951f)))))) (q (q (q (q (q (w 0x3b446440ef8902 0xaa40f5828c95af 0x76c0088c0695df 0x2ce64da858a966b) (w 0x2092467c1e3119d 0x20945944b4d91f6 0x1c3c19286fa9653 0x2e060df8310969f)) (q (w 0xdc43f3879b0fe9 0x2ea618d8bac972f 0x189e0f18627163d 0x17725eac2af0c85) (w 0xc6c18b4bdf83e6 0x9ec1b48c0783ba 0x311e1e9870a985f 0x1dbc3ac83250dc5))) (q (q (w 0x200407d87c09893 0x313e09f8916989b 0x14ea561c5e91585 0x240ab4c5186ea) (w 0x5460b4c53800e 0x240ae4c178016 0x5143dc4c57800e 0x316e03a817698b3)) (q (w 0x2e0262ec0e102ed 0x83c18b4b818386 0x291619b8a4498bf 0x9f207fc5f101fd) (w 0xedc36045f18c4a 0x188e31183068d83 0x190a630c3e50ad1 0x77459d4c63856e)))) (q (q (q (w 0x319e0048b3a98cb 0xce2634c3990ce9 0xd645994c6b8426 0x256c3a84c6d86b6) (w 0x2a941928ba692b7 0x31c6070813298df 0x4400580150d21 0xd74132817698e7)) (q (w 0x317e62f813098eb 0x128c0964c77866e 0xf3c27084dc98f3 0x7d60fa854289bb) (w 0xf660a183d90999 0x20ca12bc2571669 0x4aa63dc82b1786 0x10c43cd4c7d806a))) (q (q (w 0x4245128bac98ff 0x3206045875a944b 0x1e22641c8770eb5 0x321600a80110016) (w 0x321e40c81450fc1 0x305a642c8111909 0x2fdc3b44c178e0e 0x322e3e985dc9913)) (q (w 0x2b72646c02f12c9 0x323e18b84a10072 0x1d2a648caa714bd 0x2f7a649c8fd10aa) (w 0x149c29d4bdf83a2 0x1adc005895e992b 0x76c0058bbc992f 0x151c42f4bbd8022))))) (q (q (q (q (w 0x1cf409c87d49933 0x25f6080897c9937 0x127409684771131 0x2c8264ec109175a) (w 0x80214ec29d136a 0x2c6c13c42018072 0x2c862a38b38936b 0x2de259cc08b04f1)) (q (w 0x15c43734c9f8ae2 0x7cc10b853c9943 0x329645c8ac69947 0x310a639c74918e5) (w 0x100e2bd85790806 0x15e60988c5f0095 0x13262fc4531409 0xf1e05380ad078e))) (q (q (w 0x3082134c2690811 0xd6420a44098a4e 0x8de1538236882b 0x2c7a077c2fb01dd) (w 0x140c1ec4b1f8a0a 0x140e0668baa87b3 0x26ca5d5c5051845 0x2458949b38586)) (q (w 0x153e290854e9627 0x292a4f0c1b913c1 0x141456b4a4b837a 0x296631b8a588a0b) (w 0x258a27fc4ff1861 0x142459149638376 0x2c8e0e88bb095af 0x2ffa5d8c1cf1819)))) (q (q (q (w 0x14242364bff8a02 0x2c4e00b8b1288db 0x292a54ac5011529 0x19c5864a4b8a4a) (w 0x11cc1c586f8981b 0x303437ccb4308ba 0x30862e5870a981b 0x2816502803315a5)) (q (w 0x55212ec25d1669 0x169426c84d705a6 0x6760ce86f282ab 0x6720ccc1990e25) (w 0x204a0cbc199032e 0x123c493819d8732 0x308e2148b1e95a7 0x2e7a4e8c9d10fc5))) (q (q (w 0x1b2c42a4c3184ce 0x7ac46d46cb96f2 0x329e16781c291b7 0x2e6248ec5151239) (w 0x2f1c5964ca983f2 0x145354cab847e 0x217c4bf8ba0800b 0x7e447687a894d7)) (q (w 0x32be47e85cc995b 0x17442e684e711f9 0x198a58bc5cd162e 0x25444d74cb18b5e) (w 0x1732659c4530cf6 0x114c26b4cb58f1a 0x1bd42148c82996f 0x2f9e58d876b17ce))))))) (q (q (q (q (q (q (w 0x297a641c1370681 0x55622981550d3e 0x66439981a30de9 0x14546344197832e) (w 0x68e12482868333 0x9266088c090ec5 0x2cd2634c2cf17d1 0x2340c44cb9846a)) (q (w 0x32ee0ee8b9a8313 0x235a65ec1c1173d 0xa6c13b48d78216 0x330632c887a997f) (w 0x26ce16889b305f1 0x257e167810b12bd 0x2294661c10905d9 0x30e45d78b80998b))) (q (q (w 0xc6406a87b6998f 0xd5c10f86209993 0x332e56a83568c43 0x333606d81ad0251) (w 0x168a62ac24118a9 0x330c38b4ccf8892 0x33460d681749987 0x7240e681150675)) (q (w 0x2cd2661ccc31702 0x33c2958a0f03d6 0x1a12507c97b133e 0x1a1622f838708e2) (w 0x334e0dd81bd0b35 0x33564968be50515 0x2b723dfc4390f7d 0x90466a46858d0a)))) (q (q (q (w 0x335e1fd83e499ab 0xd0a66cc33112b1 0x22c4454cdb845a 0x19e606a867899bb) (w 0x4be1de83c1025d 0x169266fc24f1121 0x26ba670c0d101a6 0x145455a447988f2)) (q (w 0xd94431834099c7 0x1272324c6570c92 0x14243b146578946 0x2ebc52645018a02) (w 0x2f2425885b890c7 0x2b8e45d8bcb15c6 0x28da672c5090ecd 0x25444e0849f088e))) (q (q (w 0x14243b44a37801a 0x2f9e2848be699cf 0x15c414d822b0d95 0x1b2e284876d0ed6) (w 0x1edc01c849f0946 0x23c4086800911ca 0x4340048acd19ce 0x2392674cae31176)) (q (w 0x1b2e67388f10d96 0x1db43b5822b1631 0x1b1c58cc90d0a12 0xc5c157831b1262) (w 0x128c36581f712aa 0x1b2e67388f1021a 0x24c643d8b190c9d 0x53c0cb88990255))))) (q (q (q (q (w 0x144c1fc8b730802 0x13c41c58385032a 0x339c49888e48803 0xa3c1098cb89133) (w 0xc6c2008899051a 0xc6418b82af0586 0x127c01c8033005a 0x33a46728a370d96)) (q (w 0x2b8c45d810d001a 0x1b2e28487128803 0x226628488c10ed9 0x10040fe83a70a85) (w 0x23ec51b44019176 0x20f2460c4530cf6 0x28dc41ecb2707ba 0x22ec086840119ca))) (q (q (w 0x2b8e6728a369263 0xc4c5ec834d0aed 0x2e7a2bbc38d021a 0x2c6651c8319069a) (w 0x87c2e3885304ed 0x127c18d8b3d0946 0x7c401c8577192e 0x28e414d8b1903ba)) (q (w 0x339c47888e50a8e 0x2b8c1c68b2707ba 0x22ec08684011262 0x1edc11f83fc83e3) (w 0x240f881f715c6 0x22ec08684011182 0xc545f682da83e3 0x154c5c581d1039e)))) (q (q (q (w 0xe9c2a084b50a4e 0x23040f881fd10fe 0x2445d810d0802 0x2450241f18a02) (w 0xc5648785d684ef 0x197a200c23d06ad 0x5344ba45778a12 0x114c4bd8a5f02aa)) (q (w 0x5560f8884d0aee 0x22ea429c28f1639 0x19641b1415582aa 0x179a351c6a31183) (w 0x14022f3c5470662 0x54c586415582aa 0x7c42bb490f801e 0x28160858ade9263))) (q (q (w 0x140445d81f11262 0xe4c21889b89263 0x212c33a8af70b82 0x1b5c36e883f121a) (w 0x26e62e585470a2a 0x254451cc3df09ad 0x23d256fc013092a 0x1abc353898d0a12)) (q (w 0x1daa353c5710b0a 0x14243b64ae38a12 0x24342188af6961b 0x16141e786af09ae) (w 0x15c42a385a90d4e 0x16d2353cb0d15c6 0x14cc58e829103ba 0x196441f826f06d2)))))) (q (q (q (q (q (w 0x1b4436386cf032a 0xcc421185c30a26 0x23c42a385a90d4e 0x22ec0848adf0d96) (w 0x14542b88ce51262 0x339c5718155161a 0x23c42d4891c84df 0x16a434d46a78946)) (q (w 0x127c1c988f10a8e 0x9bc56e84310d4e 0x2c3428a88bb03e2 0x9be6738ae302aa) (w 0x23c434dc5a91371 0x2b8c586826f09c2 0x55645d815519ce 0xf8c3d78931144e))) (q (q (w 0x4aa0aac93102aa 0x554280426f88ee 0xde41ba849882ab 0xf7c0a984da8d4f) (w 0x22661988898907f 0x29ca48ec29b04f5 0x115449d4931992a 0x29ce41f85771373)) (q (w 0x2b7e00980170aed 0x292257bc5090eb5 0xcc46604a399472 0x4242c386cb0d72) (w 0x55429d849f0a8a 0x294a58cc29b1176 0x102c0d9857b0f46 0x136c031805d17ce)))) (q (q (q (w 0xe4453983df1992 0x239458c83a1092e 0x28e42298447118a 0x65428888d70aee) (w 0x23c467288bb02aa 0x2b8c2b881f115be 0xaac4cd819694a7 0x254c0f981f91132)) (q (w 0x524189831910d6 0xffc2bb810b01a2 0x26a426c84d71472 0x12dc25a89510d96) (w 0x55452985130946 0x2b7c4788ce51176 0xa6c4ce486b83e2 0x235c513857692a7))) (q (q (w 0x26a645d81f10a22 0x1e8c44c80a9032d 0x33240a6806300ba 0x2abc24a84530aee) (w 0x29cc1ee8b270cf6 0x12dc25a89510d96 0x21ac4d485130946 0x2b7c4788ce51176)) (q (w 0xa6c2c3419783e2 0x23942a2890910d7 0x172c462853b0dbe 0x23c40aa8ae30ae2) (w 0x1ebc58681f115be 0xe8441b8499099e 0x13c427789510722 0x339456f819709c2))))) (q (q (q (q (w 0x140445d815503e2 0x1b7e28486f4832f 0x226652483e309ad 0x20fc13d8af5085d) (w 0x21dc35c8af70c52 0x2dcc14d8b1b0b12 0x15c4462844711ca 0x108c0aa8ae31472)) (q (w 0x235c2bb8adf19ca 0x140445d81970a1e 0x235c2bb8a2703e2 0x22ec0cb81f10a1e) (w 0x5560cb850d0a02 0x1d620cbc69917bd 0x2b7a0aac1550a12 0x1b242e241f1801a))) (q (q (w 0x22ec25b86cb0652 0x2b8c2b884a302aa 0x1732284c8f10b52 0xe9c4324699915a) (w 0x339445d838514e6 0x144c0ca86988d93 0x23c419285a90a12 0x2c34571857102aa)) (q (w 0x1b1c21885988a13 0x128c4a885c50cf6 0x243421885d68b33 0xd94073864f093a) (w 0x1664289819514da 0x166619285a9056e 0x339445d86c912a1 0x24ec2bb469983e2)))) (q (q (q (w 0x150a364c8bb1382 0x15dc51783a7006a 0x22ec34c86c908aa 0x2dec47246999432) (w 0xff42b2823f0ade 0x8fc58e48ad87ba 0x654581887b11af 0x1e7c28986c909aa)) (q (w 0x196448488ad12a2 0x151c2e186d10d9e 0x2bdc50c869919ce 0x16a419285090b32) (w 0x2c3467288bb11e2 0x262226ac1f102aa 0x230435c45098d02 0xc9415289490b33))) (q (q (w 0x111c5b986df11e2 0x339445d8ae30a12 0x135421181f102aa 0x226406585768a13) (w 0x270424e867b09b2 0xc541b146819176 0x179a18ac325056e 0x15043658ce70352)) (q (w 0xf141dd88d9020e 0x15dc3d38391146e 0xa9418a8af71432 0x11542238b730dbe) (w 0x143c47886810862 0x5545868ce51176 0x142426a842303e2 0x13561488286862b)))))))))) (q (q (q (q (w 0x297a18ac3150a01 0xc542298a490716 0x3bc2d545099176 0x19ec4a8868081df) (w 0xc5445f845311f6 0xc5628088bb0a12 0x14260aa832511e1 0x212c18289f10b85)) (q (w 0x39c37086dd0c7a 0x13841d0849f0b96 0x16a45718155062a 0x15dc34d8ce68aef) (w 0x1384571850911e2 0x7c41c88951161a 0x339418a84ef09e2 0x126426787ae8aef))) (q (q (w 0x13c40f88ce512a2 0x2a4458e45ab862a 0x2ff431c8af70b97 0x253456a863d01ce) (w 0x133c26983e30da2 0x339c2a387af0b86 0x16ac1c983a10746 0x15dc28488f10b52)) (q (w 0x2c340aa81f10722 0xc5427784f119ca 0xc542778a5e82ab 0x55645d815508a6) (w 0x1a7c52f88e30f5d 0x5560aa850083e3 0xc561c5844d1491 0x2e62269c1cb1979)))) (q (w 0x1bea278c1bf0392 0x5c56c45018c12 0x324071450986f2 0x4c417880e48aef) (w 0x55442c45ab8256 0xbcf 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1338782651207984607975840436797446),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,657604719695413264),(18,1753174),(34,65289410570967669760229511),(47,133606435250206),(60,111611974123661),(61,918845935957803149),(67,122406174417886809864421391),(85,981896331680506002),(98,8117414157133615882380),(108,10183021592041931055122),(116,14295900304),(119,963870386016411671),(127,118477903405421912725274630),(151,7416487435122425118868),(170,95),(172,119859250954395),(173,107214867234971),(190,133604085973038),(194,1657384043480326221),(196,1058442681200550027),(203,1089998115900416169),(204,13208413755560050876503),(206,1035947767103152199),(209,8633913992795529773222),(218,80273610948643),(223,873790146729820294),(224,873792345753075846),(225,873796743799586950),(227,14905419600110310195234),(228,873791246241448070),(229,873793445264703622),(230,873797843311214726),(237,107214464712872),(243,96768767614991),(244,10847144907794660253702),(248,1094503917369925832),(250,127006881947783),(255,819750800968704134),(256,1035937327380496551),(257,1035927981128999046),(273,2170465435547780508135207559380998),(277,7852679198),(279,163425616307353245215308726278),(280,10994736874783114616842),(281,10994736881380184383498),(283,96218878451851),(290,842269899086766219),(291,8633918497494601515146),(292,119857236893723),(293,1053944579064422538),(299,1026919682966642856),(302,1067478468093370536),(305,129206173704365),(308,1941645),(311,65289853522512868277403784),(313,51680335159311),(315,8929206034601757237383),(322,767576023550124882096065527823),(324,792729752825872427),(329,14315123789751940145186),(331,265738769112760346),(334,57180913262609),(342,99517681959056),(350,11289668611578937106450),(351,11289920813158069854226),(352,282270278373146871828672757766),(354,828762948898177171),(363,837769598330101906),(364,1089971177462849682),(365,1089973376486105234),(370,130870500135855105277075476),(374,6752183951195412414550),(377,127007955804326),(380,16308928690),(394,1094503367077224661),(409,36269877760486248263516184),(418,423370803921633306),(446,14942313105852063088706),(463,12027736550504451858438),(466,56221839824645732097507474),(468,117661167575174),(469,126457260597382),(481,118211527385238),(483,435805674616520401644369838214),(484,1094502817254269129),(488,247615514129579596624601300998),(492,12765628834200420605963),(493,827043686533885362014318592070),(498,119860459298954),(499,128656552321162),(500,128657491845258),(510,15772262570),(512,842270998598467723),(513,1067481765285863566),(516,1094502817254269082),(519,100616454479923),(522,102816485187731),(524,1040432130981044275),(542,12618090908207934595091),(544,12470404365078758055954),(545,12470512451469814947858),(546,12470512453668838203410),(557,981902380739747986),(558,1089988771796639890),(559,1089990970819895442),(562,828762948562706567),(566,17594266632209),(570,16309199026),(572,69521389057112789134934210),(589,118761685803158),(609,117570471193471488694116358),(616,133055739748507),(617,1058452574858985606),(618,96218677297201),(622,986403777450582091),(632,1040438176349503622),(639,100953940049925980071526414),(640,1657424728094998582),(641,103366643605651),(642,10551929449170115747865),(643,10551929453568162258958),(644,133603750527158),(651,194620672491619),(652,194621209362531),(653,194621209395299),(666,11677712430),(667,1612345298024849446),(679,297137347494716228791800496162),(680,128108541313191),(681,15638003880),(683,297140974715023048830978760738),(699,954879131560116373),(700,4381495706021814894946548746158214),(701,15906717868),(702,15906472108),(704,58830449524778),(715,549957784193497929607120731413282958934050),(716,24763629616),(718,3357699279667662995487),(725,534854175943384603354314457224),(729,13724918087124272185396),(730,96768768655499),(731,16443654324),(732,16443408564),(735,13577348622738778431536),(741,1058448728715903022),(745,3539038),(746,14351864145614343323654),(747,1666398390298755122),(748,14499438098204019736582),(749,14315123789751604543522),(750,8929061902373466046630),(751,14942159955973048975366),(752,15089733908562725388294),(753,133606434889911),(754,1896113853172211750),(755,413),(756,3514655),(757,3547451),(758,7181418588),(760,423364206314962958),(762,3514653),(763,3383583),(765,2744607),(766,120960977158219),(767,6308618272),(770,3318049),(771,3350817),(772,24696913937),(773,8929264583050610270409),(774,3187043),(775,963869287847886934),(776,3186983),(777,16309330098),(778,3186987),(780,14647165200672710262850),(781,1094494570581213330),(783,3350827),(784,56523849801454888566390798),(785,16624574905800796888285198),(786,2482270),(787,255044061059643067450268180494),(788,3547439),(789,3186995),(792,36272091640008663909163026),(793,3285347),(794,126039482614137331198418970),(795,14698438810),(796,31435871654542306642878486),(798,3547447),(799,14315123807345938333762),(800,55617339620463924637597727),(801,51681006338074),(802,117570471175457090184601610),(803,96768768688167),(804,15791237168294516752410),(805,13208332681419566800943),(806,80273610948675),(809,16616688732437931716369072554770653190),(811,118211594076249),(812,3547457),(813,80273610948709),(814,6863017558368784269427),(815,80273610948638),(816,36573695815546221785268258),(817,15052993570294320398402),(819,15772238025),(821,12322906983029065572432),(823,3481935),(824,3514703),(826,1612355193965133894),(827,3449175),(828,116010826260627),(829,129207314825421),(831,481936841134981167),(833,3416411),(834,73148498570861897797746822),(835,3514715),(836,247616118703174372530829410332),(838,1035908187906162790),(839,1089951383434608754),(840,702641815480746012),(841,80273610948728),(846,3449191),(847,16309264597),(848,12765561280205473407007),(849,24092540976),(850,127005338419342),(851,14497276099),(852,3416427),(853,3481963),(854,1053922586415644778),(856,4464598511226007732271),(857,36574027811892556764487714),(858,941344690761965702),(859,1026919683100868776),(861,1062978716488294539),(862,128649974456375),(863,3449203),(864,2434178864865653283477311055216692),(866,125903880405126),(870,129208119345182),(873,10551929453568162258970),(874,396364600662482975),(876,3121246),(877,51681006272538),(881,6308692000),(882,94909679945352030904270907),(883,63778922938460),(884,3440734),(885,3473502),(886,517970588104065111),(887,128104850071694),(891,122408203798455938494070850),(892,73148646149317537614151818),(907,684627416971264024),(913,6368958896100904042723409526079528),(923,21475827753),(938,73148646153823890047664332),(939,86441664338046867269173273),(952,1094477526137757862),(953,1288047087694594065),(955,819735405792378934),(957,837749804301860922),(959,21476155448),(960,69823509818040105039192202),(961,128656552321165),(962,103366643826827),(964,981864992377716826),(966,32946327961798488759795746),(967,1558304301049856026),(969,175929980878873),(971,2842718),(973,58830046847058),(977,109962371203209),(980,8523269561548874842287),(981,8412710713539151020189),(982,24696913997),(983,15772393674),(984,2150183021712667094620374800023562),(985,1044962119358202024),(987,8929061901822569136274),(991,111829881547431942942285874),(1001,103916131229862),(1026,842270998598623371),(1027,10551947470166701637663),(1051,1094495120471548102),(1052,11678122033),(1053,196819561537571),(1054,1058466322714149038),(1055,990912328303599755),(1056,2629919),(1057,6308626464),(1058,19260637216),(1059,10551947470165694996502),(1060,28411823012470417455759374),(1061,3449209),(1062,133605361115283),(1063,8412692696941886718105),(1064,3383599),(1065,93469629595694),(1066,1693419988130259032),(1067,8486484160886587252763),(1068,3383390),(1069,544999332895195192),(1070,3481959),(1071,544992735825428536),(1072,65288746582760457151651976),(1073,133603213631623),(1074,127008895467718),(1075,184175177629744),(1076,1094475876802961555),(1077,202317388120111),(1078,3547423),(1079,15839617067),(1080,1058448728514674830),(1081,11142297321521979711530),(1082,1094477526137757846),(1083,3947963552182848315406),(1084,1094478076094898346),(1086,3506270),(1087,1040450275608289415),(1088,1058439924568932382),(1089,101167352135703),(1090,8412683683694915035271),(1091,10551947470165694996494),(1092,222109000056931),(1093,11142315338119512449038),(1094,1044962120431952007),(1095,8965991420966902775942),(1096,282280554095039643588122443794),(1097,1396182408629731366),(1098,1058474017013694603),(1099,208915330334773),(1100,990912328639283339),(1101,66498484158208914712928410),(1102,423388948615282714),(1103,2629947),(1104,127558852468911),(1105,3468204076233776087054),(1106,963850593868234838),(1107,102816753819802),(1108,55314591967526261657600136),(1109,3449143),(1111,707150362641645626),(1112,3416379),(1113,2580767),(1114,202317321011280),(1115,65288783476248604570755208),(1116,3481903),(1118,64080595611984007657504902),(1119,14765744323),(1121,252231819058216982),(1122,127006613627055),(1123,1292563332980850710),(1124,10551960974367507341334),(1125,8412710713540292042946),(1126,120960976511003),(1127,3800452647788931833870),(1128,1058443230822129803),(1129,1040432131183337622),(1130,3416445),(1131,129205167022126),(1133,8670811988390934077609),(1134,14430003350),(1135,1062978718233223343),(1136,1035943925054292115),(1139,1044962120432017583),(1140,1040432130981970062),(1141,8486484121853924925523),(1142,15503745190),(1143,1612355193964904486),(1145,1053905541636317214),(1146,1089999759597133854),(1147,8633913992245169733770),(1148,66196252509633430609363084),(1149,16309330130),(1150,1089956879851757596),(1151,972895731307430035),(1152,118211795427475),(1153,1035930179346415643),(1154,423355959239426062),(1155,842274297670213779),(1156,3481969),(1157,12617969311018801094687),(1159,8929210537655118815371),(1160,12416630957),(1161,3121515),(1162,265743167696142362),(1163,2028448957264014187361744988487686),(1164,2028404384168011861222355525255174),(1165,3416435),(1166,166029410222094),(1167,828762947891413043),(1168,119311374540934),(1169,10201014327),(1170,122407096840658888262115334),(1171,12618090910408166268950),(1172,15772328138),(1173,15771852939),(1174,15771754635),(1175,1441218404903419936),(1176,15503925446),(1177,1099011914372661460),(1178,13086695479),(1179,13651108582383788974135),(1180,1103484725190942859),(1182,103915594293390),(1183,96218677321870),(1184,1414193508872806426),(1185,51681006338090),(1186,25502244956),(1187,1094495120404332698),(1188,202317320814640),(1189,118211594215559),(1191,120410617782426),(1192,1026940026482163906),(1193,29058523168),(1194,968374537145409671),(1195,1026942225773822146),(1196,13872496542762007986201),(1197,100066027577372),(1198,1914089222441615402),(1199,69521167570066619963170950),(1200,73450766964290802591301826),(1201,2028404386284037923462673126735878),(1202,1094477526070509718),(1203,100617260679225),(1204,1094477526070542490),(1205,118761685434451),(1206,1053958323832209555),(1207,8929215044004330766538),(1208,1094495120471548054),(1209,1040432681274515591),(1210,133605361361050),(1211,93468153200689),(1212,10551929440923711389721),(1213,133604757168311),(1214,828762948898070675),(1215,544998783139381304),(1216,100616656593031),(1217,940931148387020655640126701602),(1218,247615514018863101733507317766),(1219,127007620407462),(1220,8634067138824709439682),(1221,59378997002272),(1222,199018786078794),(1223,109412682498185),(1224,2028466291749516060052333485178886),(1225,1026940025743884441),(1226,544987235649716256),(1227,6973711533059362496566),(1228,86441664356061815668711446),(1229,515043509127709532471063355532),(1230,29058531360),(1231,134156727574711),(1232,134156727762995),(1233,58830180974640),(1234,3468397745861227175958),(1235,3407966),(1237,544999333499224152),(1238,127558852722888),(1239,8486475169637500256450),(1240,3514711),(1241,133603213631642),(1242,1360166255524700202),(1243,29058596896),(1244,990912328974688403),(1245,7785513054),(1246,423369154989801494),(1247,4464535452035131523097),(1248,118761685926023),(1249,986403780672577675),(1250,846779546028187787),(1251,133605965332690),(1252,1950088878576943126),(1253,1950125162796302374),(1254,842272098311438490),(1255,58830852178000),(1256,1540348726613663766),(1257,117269494108169190139822114),(1258,11437373169657520209951),(1259,990912328638898323),(1260,1558295504352436253),(1261,8929070911221921120426),(1262,15571148839),(1263,73752592536779443454320793),(1264,247605539200129040543652315146),(1265,1558304301049438237),(1266,2028456387322249135360833805762570),(1267,29922832695026112912244742),(1268,16376553555),(1269,2028466291749516082572530645458959),(1270,12507189738243388162054),(1271,8670811983992216232071),(1273,127000640020519),(1274,423355959239458838),(1275,145657470096019569166547312004427082432546),(1276,15771476043),(1277,14021182887209833275440),(1278,133602945155222),(1279,544757697290793403921059741836),(1280,522480785271013458),(1281,15772254410),(1282,8486488680434569994374),(1283,7158129430352400441490),(1284,101167351095319),(1285,2028466291749552949036331521163270),(1286,247615514129584100224161562642),(1287,601695383127080872644326023315),(1288,13873608934620693921833),(1289,8929206035155875692742),(1290,972895730301067417),(1291,1504253958830006342),(1293,1058466873409249419),(1294,1378133375638200343),(1295,118207567044679),(1296,1630361895557636173),(1297,62870046276201970373058696),(1298,534855084556336815274632355976),(1299,129207382007947),(1300,15503794342),(1301,16443408573),(1302,1062978719508545730),(1303,1040450275608019079),(1304,1089975025887764626),(1305,8929066404872709161106),(1306,972895730502123655),(1308,1053963273782313099),(1309,1058449279075721355),(1310,226503153811488),(1311,968376736504135827),(1312,1090000317138518221),(1313,16617195862012337758510131421869432850),(1314,65288746528717261354746001),(1315,8006855317920656318642),(1317,4464639043075850993704),(1318,1094477526137757831),(1319,1094478076094898330),(1320,423355959239426065),(1322,788225053955334286),(1323,1058456975590146186),(1324,8412701696994047139994),(1325,208915330392156),(1326,1842027226665984034),(1327,16309190866),(1328,282280554205729115229634494482),(1329,1094493471136735379),(1330,1094493471136465043),(1331,86441553801713007995387935),(1332,1094477525197996179),(1333,8929260026116480630840),(1335,1094495670428213395),(1336,1089990971155439762),(1338,36574027906474746008993826),(1339,12618090910408166268998),(1340,73449401725068866288173190),(1341,842269349196734606),(1342,963152109616575732607795412998),(1343,15638143153),(1344,36574323072387726801436706),(1345,134706080940236),(1346,129758144446668),(1347,7453326878971850571822),(1348,1360181098931675150),(1349,118210788794518),(1350,8929066404873044705419),(1351,12215058489),(1352,1058448728716075162),(1353,199018785882154),(1354,1558304301117038618),(1355,202315508850736),(1356,123615100291544634567647238),(1357,175929981050912),(1358,1711543786435682336),(1359,1026942224498704541),(1360,175925417476121),(1361,102816485294234),(1362,819754099772031030),(1363,16309231829),(1364,792729752825897095),(1365,1058449279075868826),(1366,981904030141407378),(1368,127558852403369),(1369,542274261056892649167654117514),(1370,1630361895557619754),(1371,1058465771750285450),(1372,1094478076094660755),(1373,62871485144761566481203340),(1374,73450324057766202285539382),(1375,1040428282691272873),(1376,103366643761299),(1377,15827716260403152658446),(1378,15503769639),(1379,1360178899908419598),(1380,100059182391311),(1381,7969961822627082592394),(1382,73146875099735434166681735),(1383,103915862720668),(1384,103915862761628),(1385,846820508149126330986011484182),(1386,873796744135131270),(1387,25840670990358),(1388,1094490170655686802),(1389,1035946125889290383),(1390,1035946125889290374),(1392,133605361377458),(1394,8966104026351219949714),(1395,1044962118284271751),(1396,1040432681274695830),(1397,7158124910807975280774),(1398,1040440377788973190),(1399,824254950418817166),(1400,1040450824424702118),(1401,69823878766432928203858114),(1404,13208386729564038815782),(1405,1878064824006098994),(1406,11437499272096421175334),(1407,224308023345251),(1408,129207314759834),(1409,129205167014042),(1410,15503319175),(1411,1693419988063158328),(1412,1040450275608436886),(1413,127004734316679),(1415,130873009199293903900368938),(1416,1089992620221554834),(1417,1099011909875818634),(1418,1414162722278776874),(1419,14020615486986320289900),(1421,9664061455),(1422,1425454),(1423,1504258906229702670),(1424,544992186069549104),(1425,133603213631657),(1426,119860794843274),(1428,1089970077414260850),(1429,8412526042313250930856),(1430,7158183480145401471146),(1431,129207985979596),(1432,126449676247070),(1433,98967590600734),(1434,1026919682631098536),(1435,824256600088977543),(1436,1360113478899417119),(1437,127007955665030),(1439,101716571013289),(1440,995415378779332754),(1441,1053962723422060682),(1442,6862977020473640075402),(1443,842269349196808334),(1444,824254950485901447),(1445,833266548525547670),(1446,15369650290),(1447,100065222270992),(1448,1504261105521393734),(1449,8966153565944704819334),(1450,833262699832221838),(1451,8634062633022300250250),(1452,7158129430351393734795),(1453,8486321992267675230262),(1454,435806883542358030672054009992),(1455,129206173786287),(1456,121510666248348),(1457,990912327162749075),(1458,986399381686542483),(1459,15704367134),(1460,7969961829223346929810),(1461,792729753027223687),(1462,56523923687580200839815198),(1463,788210208870621214),(1464,788223404620783751),(1465,1026937277300359313),(1466,96768768532615),(1467,15839617163),(1468,1657391190574424112),(1469,1657391190574424111),(1470,65289410570967669760229521),(1471,58829979648014),(1472,7158165463545855164550),(1473,119853948690462),(1474,990912328639144093),(1475,599232500292505206097327055048),(1476,15638143144),(1478,1630361895557357615),(1479,15503925449),(1480,1040432130579284118),(1481,1040441477300601000),(1482,8043744303020015943879),(1483,128657490935875),(1484,15503524006),(1485,1612355193965043750),(1486,1062978717159375020),(1487,15771992234),(1488,133056342933609),(1489,128658296356969),(1490,4624869764775942602002249773301894),(1491,98967590600824),(1492,968374537145229369),(1493,12322888959833321889823),(1494,968375087236792473),(1495,133603213648055),(1496,569511057688933808552142848134),(1497,13651113095330339184727),(1498,8412710712440646025373),(1499,16242221173),(1500,1089970077414260853),(1501,8412557571359201657000),(1502,1026919682631073959),(1503,133050571571281),(1504,100063410806838),(1505,1693419988130259000),(1506,8670843516337842946223),(1507,15772180667),(1508,134156727836887),(1509,1094495120471548039),(1510,990912328102273181),(1511,1098993769745629214),(1512,1058466323049701515),(1513,68915671624569631903293594),(1514,98412599402522),(1515,6936818042713054355603),(1516,68915671629080378624761991),(1517,6457018031068129869854),(1518,101167351849095),(1520,968374535332282392),(1521,1878064824006230066),(1522,15772033194),(1524,968375087236792467),(1525,1040432681274720431),(1527,66528171769948),(1528,8965919312239735300122),(1529,1094472572160663578),(1530,66195846802871445708161179),(1531,133606165790750),(1532,127001244287006),(1533,62476170260688123431504759353724174370),(1535,50032745693198),(1536,1094495120404078731),(1537,1053941280395296874),(1538,846779546028318867),(1539,100615380738087),(1540,981870484633411611),(1541,8486484121854260568154),(1542,599233709255209286277610487951),(1543,963853886832238615),(1544,85768014356507),(1545,963872585039691799),(1546,963870386016215063),(1547,810742502202146832),(1548,1035926881885814886),(1549,1630414672786972714),(1550,1035927977906790439),(1551,8966144560948835467414),(1552,114856586588201142180347920),(1553,1504258906229186574),(1554,11437373169657520111647),(1555,65289927305004256930644102),(1556,21475221536),(1557,94911671576630320557309996),(1558,7932973744041330139274),(1559,792372905794208177751364730894),(1560,130307900022954),(1561,747786514375139103323181146126),(1562,62870562861605474578579596),(1563,126454038577185),(1564,1990851),(1565,1099011913835569335),(1566,972895731106341011),(1567,118761685672083),(1568,58830180712465),(1569,8744693534779314937998),(1570,792729753027199111),(1571,1053921483749416976),(1572,100061866623006),(1573,69521278372144197561409710),(1574,8043744286519219970071),(1575,136128068440738034159215693611858126782470),(1576,15571148995),(1577,119857237680263),(1578,129207314538635),(1579,119859250946183),(1580,6863008500583537827867),(1581,66498483964537087903039633),(1582,66498779112442267255906444),(1583,1094495120403849351),(1584,8707921668563799457930),(1585,517965638153986074),(1586,127007955402791),(1587,127007955665043),(1588,968376736571383955),(1589,101717040857265),(1590,851283145185796126),(1591,819754099772031033),(1592,65289853400915678606860424),(1593,810742502202245148),(1594,544750745893543643508466991252),(1595,7969817691493806317718),(1596,6789122479188201341017),(1597,13873005512194010202168),(1598,65288156192370657376403591),(1599,116005658132571),(1600,102258474082319),(1601,1414162721943052317),(1602,981883686357368922),(1603,981886981401468955),(1604,133597777149982),(1605,8929075414271926919334),(1606,8965959893569615552647),(1607,8486470663287348846742),(1608,16309231826),(1609,113647956303820502168436764),(1612,544992186069614648),(1613,8043618171433854951451),(1614,65289927187904618030137497),(1615,1657391190507315248),(1616,63778855829596),(1617,127005875380393),(1618,1914121654074990606),(1619,7158178974346951868550),(1620,127005875364008),(1621,1058449279075877039),(1622,1040432681274704047),(1623,14020615452899110912028),(1624,123314898239734150616121410),(1625,601709891971126388097375862978),(1626,940869491805035133013149941794),(1627,1094495670428688586),(1629,1612380483940573271),(1631,166029410254886),(1633,64986920965225922866233430),(1634,6752197461994294526038),(1635,8965959893568273334406),(1636,8929174493463661822102),(1637,58639802099289691528446086),(1638,55616380669045303061651592),(1639,1099011914171326642),(1640,56825306493165181198278796),(1641,203417369329699),(1642,15772016779),(1643,121510666264714),(1644,1693419988130127897),(1645,1414189110826057739),(1646,11142315338119512449055),(1647,2312442299146564760276648040136722),(1648,16308723859),(1649,13355960682153648021546)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2575824,get4 s2575824 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2575824 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1324340c9451029 0x1a660aa88d50d06 0x127a34dc1551891 0x1bca35cc033005e) (w 0x1ca2364c1a10336 0x1a62365c7c501d6 0x1e5a34cc0e712d6 0x1b4654a86cf82aa)) (q (w 0x1b763b1819b0e89 0x17b236fc19f0e21 0x2f545f846e182aa 0x1a7c27e479782aa) (w 0x210a27eca2d080e 0x5143cb479f82aa 0x210e148879e8f4f 0x17c60aa81e30be1))) (q (q (w 0x21ee27086e10ed5 0x1a023d3c4e10f4e 0x13843d386818db2 0x4ec3cb46d982aa) (w 0x17442b78a2c8277 0x5544d388d509c2 0x77c18246d98db2 0x66c36f4797864e)) (q (w 0x1e9e1e9898c8dbf 0x1eca442c3a31109 0x4aa456c1d30a4e 0x28d245dc0db0206) (w 0xa6c1b148c1821a 0x127c01a8aec91b3 0xd02471c3a11452 0x31fc41048e59822)))) (q (q (q (w 0x30e436c48f191f6 0x1e6c2188a5e8db3 0x2a3c37148fb8fba 0x22c31046e382aa) (w 0x18d42e8813516ce 0xa6c1b3865111aa 0x694399462182aa 0xd7a36fc6df0e26)) (q (w 0x1e140fc88050fa6 0x1e14310817c8f0b 0x298c43f82d1198e 0x1b6447d8b610dc6) (w 0x331a0bec50b09c2 0x26cc4cf82f91272 0x115c37182d110c6 0x23ec5b0817d135e))) (q (q (w 0x1b7c28584e10db2 0x269c34c89f482fb 0x17b43a6450b82aa 0x55434d850b0272) (w 0x4244fe450b89c2 0x5f425b850b05a2 0x5f627086d911f6 0x5540cd85ed0ed5)) (q (w 0x1e6c2d389e88a17 0x554285874d1942 0x25120bec4e102fa 0x1a7c0be450b9226) (w 0x17b60cd875a82fb 0x1a020bec4fd02f9 0x5540be862189c2 0x8d435b417d89fa))))) (q (q (q (q (w 0x30f45b444fd8596 0x1a665ba8a2e8d03 0x18923c2c9c514f1 0x13f41a9462582aa) (w 0x7ec55444fd86aa 0x51c0e08a068fa7 0xe9c44648058296 0xe9c0fd854290ff)) (q (w 0x51c0e08350911b 0x1e164e28785111e 0x260a310c1550c41 0x2a7c46a864f075a) (w 0x2e5c3ca881f1066 0x1e6c47889a710b2 0x1a7c52f843109c2 0x1886310815502fa))) (q (q (w 0x1b8234fc23d0381 0x1de4330481f89c2 0x5543f087cf0fae 0x5f42708a9f075a) (w 0x11e2330c6d90fb2 0x271455b447988e6 0x1b640b78b028db3 0x5be310823f02fa)) (q (w 0xfee20383fb11bd 0x238a0b7c16f0cc1 0x7c645681f1176a 0x2472203c5470a01) (w 0x1dbc60e85018116 0x238e19283628db3 0x55414d88590c9e 0x1dd43e1898291e3)))) (q (q (q (w 0xeb427088f10f76 0x269c46a8535153e 0x5f40b788590c9e 0x22e429a86d902aa) (w 0x18840b781f10dd6 0x1884597815502fa 0x18842f1817d09f6 0x11f461d416f8cc2)) (q (w 0xa94424417d88e6 0x1bd20f8c15500fe 0x22720d3c733034e 0x2e0c3b5447d82aa) (w 0x293c03488788a6b 0x5be61c816e8bc7 0x2e1a0d3c6c9034d 0x18860b789af08f2))) (q (q (w 0x198654f8bb50c15 0xc644aa810b0381 0xc6c15789148d93 0x1b660fc8ae90632) (w 0x6420c6c1550319 0x554245419182aa 0x63e0aa818e8917 0x132a0c9c1550325)) (q (w 0x55426444cb82aa 0x131e0aa84c68993 0x1242247c155091d 0x554246449182aa) (w 0x13360aa84cc891b 0x107a20ec1550839 0x55420d441f82aa 0x10860aa84208837)))))) (q (q (q (q (q (w 0x2412424c1551145 0x5544bf485982aa 0x228e0aa8998913b 0x26fa47dc1551379) (w 0x55442d490582aa 0x24360aa89ba90b7 0x1ba22e9c1550ba5 0x5544d346e982aa)) (q (w 0x21f60aa887c9227 0xf6a375c1550dd5 0x5541a243db82aa 0x24560aa89f4868b) (w 0x250a48ec155142d 0x5544e7493982aa 0x250e0aa8a009277 0x1d5a4a6c1551355))) (q (q (w 0x554373475782aa 0x25ae0aa8bee8dcf 0x2652321c1550c85 0x554620497f82aa) (w 0x16060aa8580932b 0x268a33fc1550cfd 0x5542ff499982aa 0x18d60aa86348bff)) (q (w 0x189a467c155119d 0x554139462782aa 0x1b6e0aa86da84e7 0x318a4d1c15514a1) (w 0x55453549a782aa 0x26ae0aa8c989353 0x2b4a14ec1550539 0x55442f49b382aa)))) (q (q (q (w 0x26ee0aa89d090bf 0x26924dec1551641 0x55446449a582aa 0x232609a84cc82ab) (w 0x18824dfcac310f9 0xa2c58e462192ae 0x27464d8848e939f 0x3be60a80ef0eb1)) (q (w 0x2c724f4c4310921 0xe6460c49f1851a 0x2806018820293eb 0x13fe1e984ff1011) (w 0x9da50bc07f0321 0x1bc0bb4277805e 0x198627986609433 0x2c72516c393083d))) (q (q (w 0xd9418d82910f52 0x23fa3d4c3671852 0x22c20f48ff8216 0x28de2708944946b) (w 0x2f4a524c137031d 0x108c20f4a51829e 0x1c007811094a7 0x19643148c2e8223)) (q (w 0x29b6045819294d7 0x64c539c5e910f9 0x2aa60b980b094f3 0x260a302c605038d) (w 0x174c2f386590dae 0x1c340d0876c955f 0xeb455788349587 0x1db40cd874f153e))))) (q (q (q (q (w 0x1fe441187fb104a 0x193a569c4e10f32 0x2b8e1b18adf8bce 0x19c34781011999) (w 0x97c61a4af58152 0x48c04e8ae902fe 0x1db257acaf50242 0x2bd457bc74f0336)) (q (w 0xc6c0ca851312e6 0x2b4c41a83250f96 0x161c2138a8095eb 0x25342f386af0b16) (w 0x2b8c19787990ff2 0x2c3641a85470946 0x2b8c5868af51059 0x65428989930816))) (q (q (w 0x2bd63fd882515a6 0x2bd457bc07515ed 0x65456985131326 0x264a57ac7fb104a) (w 0x2bde3fd882515ee 0x1f7c40b81450c85 0x1db415780d1129e 0x1f2c1898679120e)) (q (w 0x49c3478ae3064a 0x2c401380670242 0x2bd457b840b015a 0x6542898993106a) (w 0x253e3fd882515a6 0xc940c9884106c5 0xbbc18987cb01f6 0x4d40a380d106ba)))) (q (q (q (w 0x36c062817704ce 0x1abc5d0858695eb 0x2c453f85e70a82 0x2bde01e80310066) (w 0x36c57a80cb02ed 0x20d403e8af70d1e 0x1f2a57ac2690ade 0x25f432c88e391c6)) (q (w 0xf4594868f0ba6 0x2a46218047024e 0x1db40cd874f15ea 0x9a425b880b106a) (w 0x6545698513129e 0x2bde46a891295eb 0x47c0908a2302ed 0x99c5cf857a8243))) (q (q (w 0x9a4031806502f6 0x196418988e29447 0x2ca40bf85d305d2 0x310c02381270246) (w 0x1d3c0908a230152 0x9a457a876d0336 0x20d40ca8513129e 0x179c357412195a6)) (q (w 0x1d3c0378c5c91c7 0x253e0ca876d0336 0x1a42b689991061 0x2dcc211894f00d6) (w 0x1fec4128ad30242 0x32c017868e929f 0x1f7a511c09f0256 0x2e7c0a7821f0db6))))))) (q (q (q (q (q (q (w 0x4144888135150a 0x4cc09580cb0d1e 0x11fc17785b695eb 0x5fc06580d3025a) (w 0x2bd401e80a10d1e 0x22c5444af581c2 0x33c51887b506ae 0xcdc106887110a2)) (q (w 0x2ca41ae864f08fe 0xc6c17783630b6e 0x26c05081330256 0x3840bc817704ca) (w 0x9a4133817e84cb 0x99457a82698afa 0x26643a7883101c2 0x2dcc4a7876d0336))) (q (q (w 0x484211850f0856 0x1fec4128ad3032a 0x9960078b588243 0x2e843ef87d31009) (w 0x20c410f893b0db6 0x9a45118af50516 0x1db40cd874f01c2 0x108c287842b16e6)) (q (w 0x2c741328135032a 0x2b4c09082910536 0x30922dbc7fb104a 0x174c0ee88518c7a) (w 0x154c57485410f96 0x2c402381271242 0x1db40cd874f00ea 0x20b43e9868f0196)))) (q (q (q (w 0x264c25e880b1356 0x16dc28984a3096e 0xa4441a819504ca 0x2b4c14d8b1d06c2) (w 0x49e09087fb104a 0x16de0bb81230161 0x202e289899300ea 0xbbc594809b16a9)) (q (w 0x5e405080730266 0x143c5b980e102ee 0x1db40cd874f1016 0xa4414d8b1d024e) (w 0x6543fd88250242 0x1db2090cac315a6 0x486090872f033e 0x1332093c23f127d))) (q (q (w 0x33c5a1480b8d06 0xa3a4a7c151127f 0xc345dd828711a2 0xb3c0df48d1847a) (w 0x288e18b831303ee 0x150a559c00f1565 0x16a44ac4ac383f2 0x2b4e21c847c92b3)) (q (w 0x106a57ac3350625 0x10e42664b0d8846 0x2c8628a88329633 0x2e92593c27b1639) (w 0xd0a594c0110016 0x1a9c3f24b2f84a6 0x2d5600783e4967b 0x1ee251ec5e71479))))) (q (q (q (q (w 0x2d6661987db119e 0xd0a264c4390991 0x10e424848b39166 0x2e1e35f86e89707) (w 0x16fa1cbc3970a61 0x16fe3758a3d1212 0x18d209dc4e70275 0x8e452a463589ce)) (q (w 0x2e2e0cf897894ab 0x19c40c984890841 0x2e9614d8a3c972f 0x244a27fc4ff0839) (w 0xf646274afb95f6 0x1a0c27284e3099a 0x244c3cd839b072a 0x250a5eac3d30b3a))) (q (q (w 0x15825efc5250a3e 0x2f525f3c1b9037a 0x10e42ce8bdf06da 0xf4c48986a917ce) (w 0x64c20b849097ab 0x26dc2e94417899a 0x23c01e80ae936f 0x25764ae86ea97bf)) (q (w 0x22a25f3c4fb18b5 0xaaa021c043020a 0x63a454c1d103aa 0x1aac3754bed8116) (w 0x2fc62b8890c97df 0xa1a516ca2d0a81 0xb62500c28b1402 0x19c443e4bfd81aa)))) (q (q (q (w 0x30761e9895c982b 0x2cae1ad83591655 0x1f24617c4390f1d 0x30bc3b64c338f82) (w 0x1742617c7630ed6 0x89448c4c3d95ee 0x63c1a18053003a 0x22c443e85e9122a)) (q (w 0x305433542259226 0x109c21286628cd7 0xe644e8887c9233 0x31064b587cc93a3) (w 0xd92624c5a90dcd 0x66c3cf4c4f8336 0x318e273874c98b7 0x144a2b0cbef0ac1))) (q (q (w 0x31343b14bef9326 0x1f82626ca77091e 0x7241554c7f864a 0x1a8439e4c958396) (w 0x1d42350c7330e8a 0x27242e94c978336 0x326610f89389393 0x1112650c2b70689)) (q (w 0x32e6247849108c6 0x30f42e6846b0b65 0xd022d9c5e70dae 0x130c4e94cbd8316) (w 0x258c65e891511f6 0x2df265ec5d30bd6 0x2cc2f04b7d835a 0x33360a381749983)))))) (q (q (q (q (q (w 0x18e2672ccd70ac9 0x22c21046398a8e 0x33a60458b1c99cf 0x33ae148829b13e1) (w 0x17fa4dac29b1369 0x2d9c2c34ced833e 0x33c61cc8b8299df 0x339a03dc3ff00f5)) (q (w 0x24521ffc1550bf6 0x17fc58e45fb81ce 0x23d45f1891299e7 0xf1a5f1c76d0ed2) (w 0x159a1e3c00700e2 0x29cc4434cf5847e 0x33e6214841e99ef 0x2cd267dc07f0df5))) (q (q (w 0x263267ec20d114e 0xecc2c24cff879e 0x3440e04d01875e 0x341633b86e89a07) (w 0x190a683c13502ed 0x1542684c9151412 0x10c424545398a72 0xe401b89648aa3)) (q (w 0x32360188c8c9a17 0x25a412c861319f9 0xde44bd4d0d85a2 0x21e42818d0f8382) (w 0xc646868a4e8a07 0x2fd2686c2d10626 0xe642a8434b8696 0x2dcc22389888aa3)))) (q (q (q (w 0x140e2f185029313 0x1c3a12ec52904b9 0x3c58945e380fe 0x25f619a897c9627) (w 0x28124afc00912bd 0x4c1324a058012 0x2f9e0d88be684cb 0x2212565c6a71595)) (q (w 0x3c4a74885870a 0xf1e0e783c6929f 0x283a4d7c6a7135d 0xe1c23c4a0f846a) (w 0x2ca60ed8b2888f3 0x31323d8c1b90f61 0x1a9c3104c4d8902 0x344611f828a8c43))) (q (q (w 0x11e2442c3891109 0x6840f844798706 0x2c0e11f8b0283e3 0x63a689c4b71795) (w 0x54c2004845908a 0x345619287588803 0x2ad2586c3cf1619 0x216a2c9c4cd0b26)) (q (w 0x6744004d178b4e 0x23ba0cec4ff083e 0x1d843b787691662 0x34664b5876c89ff) (w 0x1dbc68dc4390bad 0x308c4094d1d8ec6 0x14e268fc8010e06 0x305461143bf877e))))) (q (q (q (q (w 0x67660a819c8a73 0x2a12611c6710839 0x5e436f4d218afa 0x1740bf4d23832a) (w 0x5e202ec15d02b2 0xcc43f0415998ea 0xca442d4c758e3a 0x2ac410b8abe9a4b)) (q (w 0x1e3e0a2878e9563 0x1692693c2391401 0x572694c45705aa 0x19c1f44d2b80c6) (w 0x2400780909a5b 0x34c6539818e9a5f 0x1e3a699c2df0581 0xa942df4d358d06))) (q (q (w 0x34de68a876e8b7f 0x1dba63fcc7f0f71 0x1b6a69cc7691786 0x17a45f64d3b9822) (w 0x11ec2dc4bed90fa 0x34f6192836488f7 0xa9437a4d3f9032 0x213e42788ba9a83)) (q (w 0x5e26a1c2a50f3d 0xe64245405d80ba 0x136c58884de9a8b 0x159412e856c9623) (w 0x144c5bb8ce484bb 0x1f1c07d876899cb 0x3526218848c9a8f 0x16926a5c07d0841)))) (q (q (q (w 0x27041f1849d15aa 0x351a65bccb708a6 0x3536246848b0732 0x174454e82550bb5) (w 0x353e1b38365040e 0x15c6a8c24f0f61 0x1ec26a9c341067e 0x1dba001c8910006)) (q (w 0x2eb46aac7130662 0xaa45994d578636 0x2cfc0944d59854e 0x356e06680c7068e) (w 0x2fc42d3822b179d 0x1dac4c9812b019e 0x51c06d8a9117ce 0x1d7c3b3835f1ab6))) (q (q (w 0x35645b68047039e 0x1aa460d8b649ab7 0x87c60e89130ec6 0x2f14596876b16ce) (w 0x1d7c0ca8b6d1ab6 0x13846914c1b9ab2 0xd4c3b680c71892 0x1b7c3b781470f0a)) (q (w 0x348e004875f16ce 0x1d7c5e28c1b16da 0x17943744d5b9ab2 0x20140ee83231522) (w 0x236c04782870eb2 0x1d7c1368d111102 0x2d9c2ae45e5867a 0xd5c10f8d2911ea)))))))) (q (q (q (q (q (q (q (w 0x1dac3af8b6d100a 0x244c35481ed1ab2 0xd6463681ef0ed2 0xc0418282af01de) (w 0x1d6419186e91156 0x35642f281dd03d6 0x7b63898c6d06b2 0x2fc41508a4b0ab9)) (q (w 0x1dbc198836316ce 0x87c3b582050a5a 0x193c48986a9050e 0xfdc34441ef8bce) (w 0x2ad425684ab100b 0x23d444e8a5b0aba 0x1dac3b2875d0eda 0x3bc25489d09abb))) (q (q (w 0x35746948a0f0ec2 0x283e10f87130662 0x1dba6aecc1d0ec5 0x23540f78769141e) (w 0x2db414389130d52 0x31b46ac85e503da 0x1c4c36f81a506b2 0x7be0e88d5a83db)) (q (w 0xca418281171355 0xa340ee81f70eb2 0x23c3b786e91156 0x1da43898d230cbe) (w 0x1dba194c1ed138a 0x348c32f45e59356 0x7b419487d3048a 0x283e0f68d228653)))) (q (q (q (w 0x1bc1a782eb02e9 0x1da21a7c14b047a 0x3bc08b888d0bca 0xb0c3ac832311f6) (w 0xd3c32f8713055e 0x6540f683291ab2 0x14f43b44117941e 0x15742c388f50a8a)) (q (w 0x244c37586a91212 0x53c6ae434f8ed6 0x9fc5b3834f09fa 0xa4408b8351043e) (w 0x7bc3b3876b0652 0x18f42e9411783da 0x1d640ee83230602 0x197c15782c313de))) (q (q (w 0x28ec6ac814706a2 0x45c4408bc51556 0x1c4c19e875f04da 0x13fa08bc6df03da) (w 0x34c3758adb10ba 0xc2418581f9139a 0x34620f6c1dd1222 0x5443b184e70c6a)) (q (w 0xc0415789cd026a 0x34dc48986e91156 0x7740f689070eb2 0x2db453d82870ede) (w 0x45c59982350e66 0x25ac2188bce83db 0x25720f7c4e70f36 0x1b8427084db079e))))) (q (q (q (q (w 0x1d8c1a58357043e 0x1d7c3b58b6703de 0x168c68c41ef8ede 0x281c3b180d309ce) (w 0x7bc4408a910696 0x1dbc19e875f04da 0x1ccc0f682e905ee 0x1dc03883e683db)) (q (w 0x2d8c32f407180f6 0x1240468d2d12ae 0x1d9c5ef80b1015a 0xf9a03bc75f178a) (w 0x1c403b842b048a 0x2fc2038c75f178a 0xc543b680778456 0x2dcc216876b12ae))) (q (q (w 0x1b820f7c75f0ece 0x7bc3b1830989ce 0x7be3af8bc50ed6 0x2f143b183090ed5) (w 0x91432f43098ebe 0x7bc5ef830916ca 0x45c39981ed00e2 0x74460d4071832a)) (q (w 0xb2c2d041ed822e 0x17342d3822b0eda 0x2e7a0f7cb6715ee 0xcf413681ef1102) (w 0x7b40388d59054e 0x22045f28bc480e3 0x7be19e875f04da 0x4a40738d370605)))) (q (q (q (w 0x197c374803d1156 0xb0c16482e70eb2 0xc2606f8195055e 0x53c3b18c1d0ed5) (w 0xc241a88353043e 0x31b44e281ef16ce 0x45e08b807103da 0x9ac6028bdb0805)) (q (w 0x3564599823500e6 0x7bc0ca89c5022e 0x45e03881ed18da 0x2fda0f6c0db1999) (w 0x25ac3b741ef903e 0xc263b684e104d7 0x4ec3ad41ef83de 0x13842d385ce8653))) (q (q (w 0x5ba1a5c5e70dae 0xc243b3875f12ae 0x1796477876e869f 0x5f4625463583c6) (w 0x18d43ac83291876 0x1ccc4ab876304da 0x21740f78769153e 0xd2c3b3875f0dd6)) (q (w 0x5f41c843298612 0x1d9c09d875b07f6 0x33045b7417d8ebe 0x108437a891907aa) (w 0x1f42308539083e 0x1d9c1fd88710722 0x1d943a9875d0ebe 0x132c02d89628697)))))) (q (q (q (q (q (w 0x34ec47285d1165e 0x7941a5875b1822 0x1d642f281dd03be 0x2cc41948b1d02fa) (w 0x1d943ae834f0ec2 0x1ccc4ab876309c2 0x21f43438671153e 0x179c36b81ef0ed2)) (q (w 0x1bac42e85d30bd6 0x21ec18487670ebe 0x151c4338b1e80b7 0x1f24497883282fb) (w 0xc261e9841c83df 0xca609882f10255 0x326a1a5c06719ad 0x17a45cb434f9812))) (q (q (w 0x14e60cd874087f7 0x190a2f2c2290db5 0x6842364635855e 0xc2458f8c8888db) (w 0x21ee0d086fa90cf 0x1f02440c1a10e05 0x2cc45c148f598b2 0x1c92497c7630eda)) (q (w 0x2576400881919b2 0x27163a8894d0e95 0x34da507c39b1971 0x162251dc95b0336) (w 0xfec40545998b32 0x22c1e9891310fa 0x202e14d858887f7 0x205440081991025)))) (q (q (q (w 0x12a438948019032 0x251c0b744a98ede 0x2b6e0048b5294f7 0x15b25a9c3310e21) (w 0x156a5b1c23f06ee 0x1bc21f6c3ed07ea 0x1bfc383819f1326 0x2e445cc47078dea)) (q (w 0x1124259849c96cb 0x2e3c5658a288967 0x2a9c6134b6d8742 0xe0e224838308ea) (w 0x10825adcb5b0f91 0x1a743254b838ce2 0x10842f886e90ab2 0x1242325c399182a))) (q (q (w 0x223c5484b919a0a 0x2e7e42e86ea972f 0x2ad402b839d122d 0xfb41d7843f086e) (w 0x1e6c28a8a950842 0x1aac33783d30612 0xe7643e86870dd6 0xe4221bc87b0eb1)) (q (w 0x275a21fcaa7171e 0x31f2227c44f0f56 0xbd40bd487b807a 0x3c03780e3171f) (w 0x2f6e0a284cc979f 0x4aa471c8e30b15 0x2ecc4014bdf88e2 0x149428f880f1046))))) (q (q (q (q (w 0x1c0c68d870e8a3f 0x220644087629007 0x20c25d9c22b1a71 0x20b64168835193e) (w 0x1da43b187bf0ed5 0x1cc40cf876e97ef 0xd944208846980b 0x2b360048acc9083)) (q (w 0x34325efc47717bd 0x25ec30d80d3019e 0x80424f4c1185a2 0x1ccc273826a9837) (w 0x1d9c0cd874884d7 0x21f43388a34984f 0x4411b8b1d146b 0x484016826b05da))) (q (q (w 0x111c2598bdf0dba 0x10b421583911202 0xe4c46e84810846 0x12740d38a451516) (w 0x6540848c9d066a 0x9ae61386df096e 0x3544e6834f08f9 0x11cc27084d108be)) (q (w 0x127464e83350862 0x42446e89570dba 0x12dc1358c270a26 0x255c0b781950dbe) (w 0x42446e8513184e 0x65436f84b704d6 0xe8450285aa89a3 0x11cc26883c116c2)))) (q (q (q (w 0x2a2c25b8513093a 0x1b7c0ca826b0212 0x13460cd869088e7 0x29164be82c7166e) (w 0x2ca2625c6df05f2 0x23c4c081f7168a 0x312c16982d109a2 0x309c0d386df148a)) (q (w 0xe645cf88ee948b 0x2fac188874b03ba 0x2bbc0088335058e 0x309c522808d046e) (w 0x9464b81a70dbe 0x32ec3a54a4588e6 0x2fea625cbeb0622 0x175c21a85cd0e6e))) (q (q (w 0xb7419a8c4b055e 0x23411b8aef0022 0x173219ac73f0e6a 0x2f0c25386b38d66) (w 0x10d4462874b1926 0x1cfc39a87410bae 0x234c3a54c5991fa 0x1a4418d81011786)) (q (w 0x31641578b371896 0x217432c884b066a 0x174c374891b11aa 0x48447e89130dd6) (w 0x309c2398025148a 0xcd664b81a70dbe 0x2f0c2a2853d0e95 0x2916374884b0b86))))))) (q (q (q (q (q (q (w 0x1eb43318a5d06c5 0x10c448584a70b76 0x169c2d885af0b46 0x19dc18281dd148a) (w 0x174c37486590c7a 0x3ec39f87350e8e 0x1bac48489d5055e 0x2c722ddc5d30c7a)) (q (w 0x16ec39d833511b2 0x16ee64b85d30cb2 0x4d460483e31601 0x19fc32186910e9a) (w 0xc5c39e82af020a 0x9ec0ee87710622 0x21a419a8b1d0116 0x16ec18d83611476))) (q (q (w 0x16ee36f86eb1172 0xa2a51dc5150b01 0x4d436d4a459086 0x2cde5ba8b1c9603) (w 0x3026148829b139d 0x2992625c31b136d 0x10943444a659626 0x25d41c88999075a)) (q (w 0x1d043a484bf07be 0x3166035873f0e8e 0xa4462c88e50e89 0x1b41148b1d0516) (w 0x16bc2af88b100ce 0xf3c35485a1055e 0x23542e688fd0b4e 0x1d2a472c7510ae2)))) (q (q (q (w 0x2c740ff86b11732 0xd7c49e873b039e 0x1cf41aa89690596 0x23f42d082af11ca) (w 0x1d4446a85cd0b4e 0x19c036806b000e 0x308a0ffc9130ae2 0x1ac6289887d0846)) (q (w 0x1ccc36f808b1326 0x23963a08749032a 0xd9c4ad83350e65 0x316656f8c2386c6) (w 0x316458e88e50f3d 0x19c03683cf1812 0x13840ff874d07c2 0x1d341f186a083ff))) (q (q (w 0x244c34188d5128a 0x2b8a1f0c1ff079e 0x1d3c1f0896912b6 0x19c0ff896b1812) (w 0x7fe3a8806b00da 0x224c18280f712c5 0x16d439e873303ba 0xa8458e86f3048a)) (q (w 0xa4414d82a50546 0x174c32c863d06c6 0x1cfc3a3873b12b6 0x157a1f0c04f0ea2) (w 0x87c2b88585081a 0x30243a6854711de 0x7e404681890e96 0xa942da86f303ba))))) (q (q (q (q (w 0x179c35787510522 0x1bac42e89130d52 0xf842e986591846 0x15bc2dd8cae881b) (w 0x1d3423985690e86 0x2c3c10f82290e66 0x196436b83630636 0xa6c2e985e70bfe)) (q (w 0xf843a8840d163a 0x138c5fd46a183fe 0x23f458b896b0e8a 0x1d0c2dd874f121e) (w 0xcb4197873308e6 0x196436386d706c6 0xa6c2e985e70bfe 0xf843a8873f0e6a))) (q (q (w 0x7fe350873d03fe 0x7fe0ff840d1639 0x26da156c1d10559 0x25d452f43e192b6) (w 0x256a206cce108b2 0x1cca350c31b0cf2 0x299c39945bb8b76 0x16ec1b2864f0bee)) (q (w 0x28ac39d83530e7a 0x10343a28ce113fa 0x115c3a18451019e 0x103635080d50b42) (w 0x1d0c16985bb07c1 0xb342cf85b90706 0x7fc004840d0b4a 0x103664889c0859b)))) (q (q (q (w 0x183428d8b9f0a65 0x31cc33f824d0bb6 0x151c15782c7163a 0x1d2c18981dd03ee) (w 0x4144c083170e7a 0xcbc4ad8a4d12e6 0x1d1c18d8b53065a 0x1a442c687510e6a)) (q (w 0x2c2a228c1ff059a 0x96c5ae45bb806a 0xa9460486f3014e 0xd941b181950522) (w 0xc40158adf03fe 0x11440ff82cd0d22 0x1bcc04787388057 0xd8c67582a50536))) (q (q (w 0xb34348802b15be 0x1a92015c45103fe 0x2d9212dcb0503f6 0x86c5cc42cd83fa) (w 0x8742a944518a7a 0x305420f421d8796 0xc6c18b895a8797 0x1bce5e187508d43)) (q (w 0x28f23a2c1050d21 0x41c348474d8522 0x33ac51e48e58206 0x127c01c86a1121f) (w 0x256c48746a18d72 0x1ae4350810d006a 0x30fc6258be88d43 0x7fc350869107c2)))))) (q (q (q (q (q (w 0x1cd439b8cb48d43 0xac3a888fd0e7e 0x193c36b8a9b121f 0x1d0c25284a70bce) (w 0x1a863a884a30d42 0x170a2dfc4290b7d 0x119c53a873b1752 0x173415782b70566)) (q (w 0x10c447e85d712d6 0x1cfc39a88e5093a 0x1b5c36384a303fe 0x1d4437486bf0bce) (w 0x258e015874f0e7a 0x15cc379837d0b2d 0x17340e2832d0566 0x23f4487873717e2))) (q (q (w 0x258c3a184a7094a 0x193c36386d70d7e 0x1cd43a385e70dd2 0x1d3c39e87510e7e) (w 0xb9448741c58056 0x179c2e9864f0dae 0xac47e874f0e7a 0x12ac08c84ad0ea2)) (q (w 0x1d440e28b530e22 0x1b7c35041198d42 0x4b412c8cfc838b 0x34c064835706a6) (w 0x1514517853d0d22 0x256c5e185c30e96 0x175c157873308e6 0x1d24472849d0862)))) (q (q (q (w 0x1a840ca84a303fe 0x1afc2f386c711fa 0x1d44015874f0dd2 0x4b208cc119038a) (w 0x34c06489cd114e 0x35c06e89cc838b 0x15fc2e640d7838a 0x170c12cc36301bb)) (q (w 0x129c25286b305cb 0x1b1c36b81190e86 0x1cd447e85e70c9e 0x4663a8802b0e7e) (w 0xac3a7889d0ea1 0x1d1451144738232 0x12ae0ff8741120e 0x2712256c1051599))) (q (q (w 0x1a440808ae911fa 0x2d4c4ad84ab095a 0x7fc3a884730636 0x1ce2239c1190056) (w 0x1baa239c4730bfe 0x241c04585dd194a 0xcd4348873912fa 0xc6c4ad836112e6)) (q (w 0x271436f873303fe 0xac08c875111fa 0x1d3c3a8889d08e6 0x165a015c1190056) (w 0xc944ea411985be 0xcd6618856683ff 0x77c42f848711dd 0x18f42a383270f2e))))) (q (q (q (q (w 0x21c44441df8ba6 0xc9e114888b10e6 0x183404385f10a31 0xa5414c85db038e) (w 0x21e1148b8d064e 0x1a542d685171285 0xf541e985df130a 0x6f455a8794852b)) (q (w 0x1b0c2d942998372 0x24e452e858f064f 0x1aac2b88b150aba 0x2fc42e985eb0dd6) (w 0xc9e52e832688e7 0xd9432181810605 0x18f432c831d0562 0x1b042c344878ba6))) (q (q (w 0x157449c84730b1e 0x1bac3558909162a 0x2fc423585d30bd6 0x12ae2b88c3d07e6) (w 0xfcc25583b713ed 0xd8c4cc85870642 0x174c32c86eb1212 0x15c461e8bf108d6)) (q (w 0x19c42ac841a8957 0x107c00e848e895b 0x130405f84410bbe 0xee4256859b131a) (w 0x1ff43ce86630766 0x21f44d88671104e 0x244c48d86eb0d56 0x15c461e8bf108d6)))) (q (q (q (w 0x8b633987e1045a 0xdec51085150a9d 0x1bac3558583045a 0x15c41938a5d187a) (w 0xa8c3ce82a1038e 0x246449d422d904e 0xc9c15b8941045a 0x1e74255847314ba)) (q (w 0x174c2f588270ffa 0x15c461e8bf108d6 0x1dba116c7e11066 0x8b63f0822d090e) (w 0x1f2c193c325136d 0x15145d087b51142 0x20d44cc893b0536 0x24342d7891886f7))) (q (q (w 0x208c3fc879914ba 0x10cc3cd43b98ae2 0x2a84329443389c6 0xcd45f28caa8883) (w 0xa6c3da4473847e 0x121e09085d3133a 0x1332255c1710265 0x1a1c09f89150176)) (q (w 0x1eac0bb44ad90fa 0x36c0958b7d012e 0x6b42db454f835a 0x1f414888488ab3) (w 0x28cc468812711b6 0x3c07388251522 0xd9a2c1c487047a 0x193c122858f8522))))))))) (q (q (q (q (q (q (q (q (w 0x4844d185e70e1a 0x165e243876d01ce 0x16ce01a802f10e1 0x1a3c56a80cb1521) (w 0x16ce24385b30ff6 0x24ac2d985830ed9 0x332a2c1c1210b66 0x165c34780cb0ff6)) (q (w 0x205c2b88c1c8b67 0x87c2c18831129e 0x160e2cb868f0b66 0xcc43e581050e5d) (w 0xa4451e8835064a 0x160c090848716ea 0xd401788f68b07 0x1db22cbc487000e))) (q (q (w 0x157c20885b390b2 0x24fa208c121043e 0x29122dbc68f0196 0x121c5df808d0822) (w 0x1bac35580e70242 0xc9418244118ae2 0x22840ee87cb0bbb 0xa442a28ba10b6a)) (q (w 0x20d42438949116a 0x104441886eb1212 0x20c42e9863d01ce 0x205c4d2876c8823) (w 0x4842cb84110b6e 0x10462c187df01ce 0x17722c1c1210f3d 0x1e4c397459781ce)))) (q (q (q (w 0x1a3c2cb87cb0202 0xa2c146824103ba 0x4842c1829116ea 0x174c31e85e70c9e) (w 0x1f42d9428b890e 0x39c09084110516 0x32b43e5428b906a 0x26dc148831b064a)) (q (w 0x2242208c4870f3e 0x3cc20b45838546 0xb9c46944178876 0x2fc417189b685cf) (w 0x82c2a0459794ba 0x7ec4f745b3842e 0x48420888348b6f 0x177655f8b2a8823))) (q (q (w 0x1a3e1928121136d 0xdea350c6731971 0x1a3c41a437b8242 0xdee1dc837a8d1f) (w 0xc4c30a82af1856 0x1cdc150831b0bb6 0x208c3cc879f06ca 0x174c2f5848704da)) (q (w 0x48441a8a9b0516 0x1a3c3e585e70c9e 0x20c41bd882c8517 0x2a6c14587df08e6) (w 0x193c0908487106a 0x48620885e70d5e 0x2532145c5bd136d 0xdee39881210b52))))) (q (q (q (q (w 0xee643a84951875 0xd041578a470b45 0x1c4c1dc871d028a 0x17ac2d3831b151e) (w 0x1c942e9894d1356 0x12d4251837b1966 0x1cc439587290e42 0x29d41be811886f7)) (q (w 0x173c2e684e30aea 0x16a4393871f0e2a 0x1ba435f85e70dae 0x24c208cc54b0412) (w 0x464392867b0926 0x22742f386c70b82 0xfac25181210b52 0x1554394872112a2))) (q (q (w 0xdf6398837b0a5a 0xdf44328493138d 0xdec25884b50e52 0xdf622986e486f7) (w 0x1bac1c9866f16a1 0x2aea1dcc42910ca 0x19bc49883931a96 0x104603a86eb07a6)) (q (w 0x10c4243ca5f0241 0x15c4273879b1892 0x10441dc86f08927 0x254425a84930e22) (w 0x1cc425887290e42 0xdec39685110a1e 0x104647b8b1c8773 0x297a249c5a917e1)))) (q (q (q (w 0x124c24ac12108a6 0x1cc425883b90e4a 0x2de21dcc37b0e5a 0xb8c2d7866314ba) (w 0x217c4a684270d5e 0x1c542b8893b0bce 0xfac25187270e3e 0x1cb4394872112a2)) (q (w 0x1cac398854706f6 0x30545a842e38772 0xee60d0879e86f7 0x2fa438b4511854a) (w 0x2a3c35d82af08ca 0x2c741488d530636 0x2a6c2ff879f136e 0x1cc439b872d0e4e))) (q (q (w 0x170c1b0858a88cb 0x96408c86888c2b 0x118430a85470a96 0x66c289842316e6) (w 0x15bc2b98465032a 0x1b5c45884e10b9a 0x2424378864f0d8e 0x14442f3891312d6)) (q (w 0x1cc424985a90dd6 0x1ca4393871f0242 0x1c7438982e30e42 0x1c9c43787228233) (w 0x15bc2ba872d0b1a 0x1cc41b0892313f6 0x1caa232c6eb1212 0x1a5c34c851b0cea)))))) (q (q (q (q (q (w 0x299452e83b10e2e 0x171c2d385b11502 0x1c7c38a857f0b86 0x1a3e148858d0e4e) (w 0x144c1578ccf16e5 0x225c27085a71aa6 0x6243478c3d0b9a 0xd8c148829b163a)) (q (w 0x464393872d08ca 0x235445886eb10ba 0x1cdc2f386c71226 0x1cc438e85d30cb2) (w 0x1bc43948721032a 0x119617187130342 0x51422489a10c85 0xdf4289872516e6))) (q (q (w 0x2fc44a285a709c2 0x244c45888d508ca 0x1ca439081950232 0xb8c38981a10de2) (w 0x39c4d2437d8e3a 0x11965e58a2f0e4a 0x1c5c2da82171951 0x11943718a6303f2)) (q (w 0x1c4c38e811906fa 0x2284371421785c6 0x25c210bc37d042e 0x201c0aa872501ce) (w 0xa6c1b3864f0bee 0x1c7438982170e32 0x85e171811906fa 0x109c5f88a5d1961)))) (q (q (q (w 0x1e7c45a87ad1536 0x1c7c38a87310a8e 0x85c395837d0e4e 0x11962f386af0c9e) (w 0xa8404287b10685 0x33dc54d87371162 0x1cc42ff89130f3e 0x179c327837d0e4e)) (q (w 0x1cb465b8725028a 0x1c84171811908ca 0x155a1a1c71d0e26 0x4dc0b2898308de) (w 0x1c441b383650b9e 0x18840b783ad09e6 0x17cc36b834309c2 0xdf410b85e70c9e))) (q (q (w 0x1c5438e81190b1a 0xb8c39487270e3e 0x2fd45cb41198e26 0x2c74148823f17a2) (w 0x251461483670e5a 0x17e42fb88d50c9e 0x13cc07386df031a 0x1c845e5845312e2)) (q (w 0x138408c871305c6 0x25ac398421782de 0x85c1a1c12109c2 0xdf6279816e842f) (w 0x298c16884010e2d 0x1a0455944019796 0xffc58e840116d2 0x251c1c980e7079e))))) (q (q (q (q (w 0x1c9441b845312e2 0x1c4c38886df0272 0xdf417181350232 0x2da210bc2170686) (w 0x14543d3434388be 0x1cac565854086fb 0xdec2a285470726 0xa6c58e82451276)) (q (w 0x262439289990522 0x46439087290856 0x155439882e3042e 0x9144aa871687ff) (w 0x2c7453182d10803 0x124c148829b0242 0x144c0ca898b0dc6 0x85c08c857107fe))) (q (q (w 0x2c721ffc73105c6 0x11be14d846588e6 0x4640ca85578f3e 0x9622dac3ff0e5a) (w 0x16242c58a75065a 0x179c32c86af0dae 0x1c7c38a85a90ba6 0xb4422485a484b3)) (q (w 0x96623082590242 0x1cc412c8a8f15c5 0x16d42898b7308de 0x1c8439483ff0e5a) (w 0x96610b811905c6 0x1734484828b0b0d 0xa2e1b38af70caa 0xa4414d84011639)))) (q (q (q (w 0x48453182d10516 0x155c39685710926 0x108c28981950dc6 0xb8c10b811904b2) (w 0x144437841198e62 0x2aea08cc7130232 0x15bc61e421780ea 0xac415a808684b3)) (q (w 0x19fc31486ab056e 0x482043c5d30dd6 0x3ac08c428b95c2 0x1f021ffc0ef056b) (w 0x10063e48b5b156a 0x279a230c5a50241 0xf244ab446f8736 0x127c01243c982de))) (q (q (w 0xad615a8c0e8aaf 0xa441dcc3b90e1d 0x1dbc1478287011a 0x26dc14f89d28b4b) (w 0x209c3fe86450f3e 0x684102804f0f3a 0x8144638a16840b 0x1dbc1ab82af0342)) (q (w 0x91438781dd0f9a 0x25a400382030416 0x2dfc40c42058b4a 0x67c461429f9066) (w 0x1dbc39880eb151e 0xa1442c45a58f9a 0x2a2a142c5d30c7a 0x3ec40684d50072))))))) (q (q (q (q (q (q (w 0x1e7c148828501ce 0xabc2d287cd0ede 0x2e9a142c96906ae 0x6841ad870f16e2) (w 0xd545518285192e 0xd5c102888f0ede 0x23c1dc42058ffe 0x7dc26a876f1692)) (q (w 0xd5400482051462 0xa145608692850b 0x1bac355837c8773 0x1efc56e880c89ab) (w 0x1a4c06a87ff15aa 0x814090882f050a 0x169615786e90d7e 0x20cc2d28b431031))) (q (q (w 0x1696142869301aa 0x26e42dac4e10ba1 0x1f42108399101a 0x15bc1338ba7024e) (w 0x2d7c55b8cf5079e 0x179c33886d70b4a 0x1a4c164882f10fa 0x20ca142c3b9050a)) (q (w 0x48440c84d508e6 0x26321dcc205105e 0x166c218894509ba 0x1bac35f86d70d56) (w 0x20cc28a86e90bce 0xabc14283b918aa 0x8161028121105e 0x156c3cd85c91285)))) (q (q (q (w 0xa161e986eb0d56 0x159a102c20506ad 0x2a8c1aa8ba704ce 0x2ac410243b9847e) (w 0x21121dcc23f0772 0x34bc50382910342 0x4d43ff807d0ede 0x1356387823f0772)) (q (w 0x21f42f48c97031d 0x13540478693028e 0x1dbc031813500fa 0x10a414f43b98772) (w 0xc6c18787cc89ab 0x153a187c3650a0e 0x325c6028be71326 0xa0c32785e9061e))) (q (q (w 0x20341ab85e710fa 0x253c22a80d50192 0x3c0a88d2f1686 0x1dbc3ff882900fa) (w 0x23434942838772 0x6843b7430f811e 0x19c4e144dd8e1e 0x153e62f84530122)) (q (w 0x223404888c51519 0x17a43b981350ffe 0x1dbc26e854f10fa 0x246141830f0e1e) (w 0x17542d2c4e11a9d 0x6c1e783d709b6 0x87c11e81c10ac2 0x24441782050a2a))))) (q (q (q (q (w 0x17a43b98135016e 0x21f44d1864f0dae 0x1ff42a781210bce 0x20cc3ff879d104e) (w 0x137438783b90ede 0x3032048c283061e 0x21f42f48773026a 0x137438783b90ede)) (q (w 0x153e0488283061e 0x1f322e8c1351a61 0x268c07380fb1a1a 0x244406854f0ba2) (w 0xa0c187870f09ba 0x1352048c76f00fa 0xa0e04883b900fa 0x2cb226aca690241))) (q (q (w 0x307410f82050bba 0x20a464b81470ae2 0x2f5a26ec76f0ffe 0x2e9c64b82c906b2) (w 0x1dbc14082a70552 0x1374419454f861e 0xc3c1dc80911032 0x1376141870f0a9e)) (q (w 0xe742a7cadb0241 0x1224406839f0a5a 0x1e7441387fd0f36 0x19bc210802301ce) (w 0x18fa1cec3d30dd6 0x19941ce83f309c6 0x8c0a185d50bc2 0x17a4210818f075e)))) (q (q (q (w 0x1bac43e88590cde 0x1e7441387fd053e 0x2cc419881907a6 0xa0c387830f09ba) (w 0x1dbc1dc807d0122 0x11d45158ab88123 0xa0e16a8ce10b42 0x34dc14fcd411479)) (q (w 0x154c10d813285ab 0xd8442f421b843a 0x1abc2a584270b16 0x1e344fd430f8bce) (w 0xe761b1832d065e 0x122a1cfc19b0055 0x19ec2188b311a0a 0x264c251839f00be))) (q (q (w 0x12dc0128c39184e 0x29741ce43af8dbe 0xd8467743b98cc6 0x1b5c1dc854b10be) (w 0x16bc2d8864f0d5e 0xebc3b58bf10bce 0x309c251899307d6 0x1d743b28c390dbe)) (q (w 0xebe1cf876f0ea6 0xee4211854b0b09 0x251427084eb0a26 0x16c432786af0dae) (w 0x2d9c5f885e70b5e 0x1d4c3ae87650ed6 0x94253830e8917 0xeb44ab8cb7061f)))))) (q (q (q (q (q (w 0x108c2d8861489bb 0x13ac27485130772 0x1b5c26e898309c2 0x179c425864f0d5e) (w 0x1d743b281950dd2 0x17c3b485470ea6 0x309c0ca83af0916 0xac1cf876f1872)) (q (w 0xa6c21388e280bf 0x1c44c18b1d0a96 0x179c3ad864f0dae 0x17c36e84e70276) (w 0x1d943ae87530ede 0x17e0d3802b073e 0x3562000c001141d 0x1c65f58cad058e))) (q (q (w 0x1845b9806b18b9 0x4ee215837707ca 0x10721d7c1a10e11 0x97c4ff448b9636) (w 0x67c378426184c2 0x68438944dd8dea 0x188a0d4c4dd0352 0x13760dc81bb036e)) (q (w 0x250a275cbc70fed 0x174621c858b8b52 0x1b9a2eec1450681 0x19a41ed891d07e2) (w 0x107c02a80890bc2 0x15643e86710836 0xf6e27285730dcd 0xfc60a183d50999)))) (q (q (q (w 0x1f6a20bc13f082d 0x283420e46238cea 0xadc18e8d528c7f 0x9d44e44655840e) (w 0x1d7a13acca1056e 0x114c09046658116 0xb6e2c682da88a7 0x482163c2c70241)) (q (w 0x168409042cb8596 0x167e2cf81208b43 0x4822d1c5a30241 0x163416c4669911e) (w 0x117e2c6845e85b3 0x482224c4490241 0x163422e444d889a 0x116622c812088bb))) (q (q (w 0x48222bc4570241 0xb4c09042d185a2 0x19fe4bd812085a7 0x482340c9750241) (w 0x1634509468f92ca 0x11d623a81208d33 0x1d52305c58d0c15 0x16344b746bb8b1a)) (q (w 0x1b0e49981208d83 0x482372c58d1481 0x29bc09046e7954e 0x1bce57281208de3) (w 0x2a32386c58d0f6d 0x2af409047118b1a 0x1cbe4b081208e33 0x48239acab90241))))) (q (q (q (q (w 0x2f2c09042f985f2 0x1cfe5e481208e73 0x4823a0c58d176d 0x16345dc4743949a) (w 0x1d1e4cf81208e8b 0x4823a5c8790241 0x2c8c090474f8ee2 0x1db661c81208eab)) (q (w 0x4823b8cad90241 0x2fcc090478d9802 0x1e564b881208f27 0x482204c4090241) (w 0x2ebc0904797983e 0x1eae58981208f33 0x48230dc61b0241 0x21a409047b593fa))) (q (q (w 0x1efe2c689a88f6f 0x4823e5c58d1915 0x163413b47df909a 0x1fe62c68cc884ef) (w 0x482342c58d0d09 0x331c09047fb90c6 0x65e2c68196901b 0x48240bcce10241)) (q (w 0x1e14090416f82de 0xc5618a81208f0b 0x48227ec4fd0241 0x25a409045098a12) (w 0x1be62c686f89047 0x482412c58d13b5 0x1634617482d949e 0x20d668781209063)))) (q (q (q (w 0x48241bcd0d0241 0x163451945038a06 0x21262c68a70908b 0x482426c58d17c5) (w 0x184c0904863991a 0x21a668581208c27 0x482439c58d1621 0x29ec0904875996e)) (q (w 0x219e433812090f3 0x24ba444cd290241 0x10fc090488b8b1a 0x147e2c6851e887f) (w 0x482447c58d1599 0x299409048979a26 0xe0e1c18120914f 0x2ff2259c4b30241))) (q (q (w 0x103409048c38b1a 0x231e6088120881b 0x1982468cc5f0241 0x16341a146618b1a) (w 0xf261e481208687 0x482141c2830241 0x1c4090405f80be 0x48641c8b2680e3)) (q (w 0x164a2c6c3d318c5 0x21244a5459387a6 0x1cd434f83549073 0x1b4627386d08e6b) (w 0x23ea424c4531685 0x302c2ae48d3856e 0x157637586ab183a 0x5ea46dcc1d0f91)))))))) (q (q (q (q (q (q (q (w 0x2be20aec0c502ba 0x345c2d148e58a8e 0x243e044819291fb 0x1b0626b84710d81) (w 0x17043ac80dd18b5 0x1b1c36b87cd1782 0x376251873b0bce 0x17542618cdb0a2d)) (q (w 0x15d42ed460d8c1a 0x145a306c5cd0c1a 0xaf431686330926 0x175c4a1852f0c1a) (w 0x1eec3ba87c30912 0x17ac37486bf0dae 0x1b1c2e082090ba6 0x227419685a90bce))) (q (q (w 0x82607980f90946 0x31343728bf10f91 0x1a244b542bd804a 0x824493848d086a) (w 0x941f582bd0766 0x1eec3e184b71326 0x3740af87bd0f8a 0x170443e89b10eb2)) (q (w 0x128c2d485e70d8e 0x296c40285cc81bb 0x37454742098b52 0x3763e684a3113a) (w 0x1f2215ecd05124d 0x66c3ac43b38926 0x12ac28944898e76 0x14be03a84ab9326)))) (q (q (q (w 0x6543de87c50152 0x143c638460d8912 0x1f14306862d96e6 0x183624481950f7a) (w 0x1ef40ca862d0911 0xbc3bb462d8f8a 0x32c5f389928c67 0x12243de87c50eee)) (q (w 0x654094802f0266 0x37443c48058c1a 0x19c031811302ee 0xbc402800f00de) (w 0x12240ca81330252 0x25ac43c41338c1a 0x144c402c7cd09c2 0x44c3bb806700c6))) (q (q (w 0x18b40ca802f023e 0x1834244813301b6 0x16e452c86c2823f 0x18c06e84bd096e) (w 0x37c07087c500ce 0x4c430684890266 0x121a43cc195023e 0x14bc058492388b6)) (q (w 0x12240ca87bd0f8a 0x11ac344452f8c5a 0x109c25f8aaf129a 0x15043e3817d1246) (w 0x1eec3ba87c3004a 0x128c06d80e102be 0x29fc3e680dd0522 0x1f14244899307d6))))) (q (q (q (q (w 0xcc29784b70f7a 0x4c443c87770062 0x1f409980db023e 0xc624481950c1a) (w 0x34606980d10b45 0x47e10982ef1549 0x13ec48880b102fe 0x6543de87c516e6)) (q (w 0xc4092838b0912 0x4963de87c51326 0x1f1409280751325 0x144a092c4890f7a) (w 0x3840b8813396e6 0x1dd43e18aae87d7 0x144c27087cd0f76 0x1d41c88b73075a))) (q (q (w 0x6543e287bd0912 0x193c6758362875b 0xbdc55285e7041a 0x33c06589df02f2) (w 0x654095831b0912 0x1f1c564817c89f7 0x33ac2a080250f42 0xdc01a810716ea)) (q (w 0x26c05184fb0eee 0x13e410d85130846 0xfac09583ad070e 0x1f1403780730f9a) (w 0xc424481950f7a 0x18cc0534035824a 0x2a941ae82130296 0x5dc0bf80cb05de)))) (q (q (q (w 0x12240ca84f91222 0x26e12f835c806f 0xc408e8035006d 0x244408f80b0806f) (w 0x1ddc0658b7319a2 0x12240ca87bd0f8a 0xc401a8037023a 0x47e2708c408147)) (q (w 0x18c089880502ed 0xbc051800f00ce 0xd408e8489032a 0x2dcc05440a38062) (w 0x1ef43e280370146 0x2c201bc035032a 0x1f145b983390426 0xca401a80310f7a))) (q (q (w 0x65401b812b01c2 0x1dda018c489024a 0x5fc0318a2b01a2 0x48c06e85590976) (w 0x27404b8a9f0a26 0x6543de87c5013e 0xc401e80490912 0xde1778338806b)) (q (w 0x15a456488770f91 0x1a403587a11812 0x4b4065877704ca 0x108c287842b04d2) (w 0x25e2448195015a 0x34c3bb814d1559 0x12dc17b82e90b46 0x97c2898aa501ba)))))) (q (q (q (q (q (w 0x1ee401b8097014a 0x11c01e816b132e 0x12454f8195006a 0x1f1424487bd0062) (w 0x3840918132806b 0x2fba04bc049153e 0x12454f80750142 0x5fc01a8176813b)) (q (w 0x1f1454f8097013a 0x12424481950f7a 0x12aa018c4370062 0x2a405780750426) (w 0xfac0954035808e 0x1d6204fc0751326 0xc6018871b033e 0x2aaa050c4310b3d))) (q (q (w 0x26da051c127132e 0x1abc30440d18062 0x4c208ec5e70a8e 0x94616812d012e) (w 0x1f2437b8b770ace 0x15cc2ba8571038e 0x2a6c486832f0ade 0xc6c08e86fb151e)) (q (w 0x1f345e088551786 0x1f143dd87750f86 0x193c06e80310f7a 0x4763e385e70d8e) (w 0x6c437d82a506cd 0xc42f3864f023a 0x166c1708004823b 0x249434a85170b2a)))) (q (q (q (w 0x2dc0a18023098a 0x33e467b8309083a 0x1bec67d8a170ee6 0x17a401887bb0eea) (w 0x1ba435f887d0ce2 0x131400285d68247 0x107405b81430046 0x216467b818f083e)) (q (w 0x1f0401887bb0eea 0x1afc43e86710bd2 0x1b6c3dc40058dd2 0x15f42b488df043e) (w 0xf3c1e987c914aa 0x2c641c985568047 0x39c0c580230836 0xa844cc402380fa))) (q (q (w 0x249405181c70f92 0x269448a87b9026a 0x2b2404487a10046 0x284454d800500fa) (w 0x48c21587cd1782 0x1eec3ba87c30846 0x14b406e87590062 0x1abc32787c1023a)) (q (w 0x1a1c33885e70d8e 0x13844b5400590fa 0x6c408f85128047 0x10a409140a381ba) (w 0x14051411f8df6 0x14b43ac87c1023e 0x16fc44e4005823a 0x6c454786fb0f9a))))) (q (q (q (q (w 0x3740188513035e 0x1072051c00509e6 0x1bec67d8773119a 0x17a427987590062) (w 0x2a3c068411f8ce2 0x22644e087768247 0x38410d89ad088e 0x10b4215844f0246)) (q (w 0x21f408f81b116e6 0x47406e87bd0f8a 0x28c211800509e6 0x28e27985fc800b) (w 0x302208ec2a11121 0x47e3cf86db043e 0xc40a2888700fa 0x2542091c7b90eb2))) (q (q (w 0x6c4250850f042e 0x39c03e8739112e 0x6340c787770df6 0x136409a814d0ee6) (w 0x1ef43e2802508a6 0x13cc37887590062 0xa843294125800a 0x1e7c08f832f065a)) (q (w 0x1f0c03e808901a2 0x1d6401887bb0eea 0x176a08fc7cd0f72 0x1e7c197832d0542) (w 0x63c07c84c301a2 0x1f04092811f0322 0x1eec3ba87c30246 0x1f343dc87590062)))) (q (q (q (w 0x11cc3d9411f94e6 0x4961ee8bcc8247 0x16bc2de89190b09 0x1e7c4db8bf10b2e) (w 0x1f0c23987c90ae2 0x1f3401887bb0eea 0x47e08f85e70d5e 0x174c08f89530f41)) (q (w 0x2bf43ad411f8062 0x5c4274133984a 0x4c5798aec82fb 0xef4578417f800e) (w 0x9d613a8a78842f 0x69639481a50e91 0xa2c40b80cd0f2d 0x1a0424342e18de6))) (q (q (w 0x1b9c24a42e988a6 0xb840a987190e72 0x160a17bc2e90f8a 0x190c068832d0542) (w 0x1cec09b87cd0f3e 0x1ee401887c3023e 0xeb617b802501e6 0xb621cbc3b7072d)) (q (w 0xd4c0bc82eb018e 0xede0738a6a82f3 0xef658c83d30d59 0x20621f5c43915f5) (w 0x139c264443787a6 0x129c18f8cb48913 0x1e2c4a68bc3094a 0x244c46a884b0fd6))))))) (q (q (q (w 0x77e374869d03be 0x2b8a142c4390509 0x33d458e431f8636 0x12ae28a85d0892b) (w 0x1d1c2948cf51042 0x1bb43a344bb8a56 0x75c60c860f0a56 0x3182264c1d903a6)) (q (w 0xe3402780831512 0x94c119404f8a52 0x198c30f804f1672 0x20845bc89bd07ea) (w 0x12ac19e87eb0a3a 0xa6c26484a5094e 0x242445c84bb163a 0x204429587470dd6))) (w 0x183c60c88291666 0x13e0e981d903ae 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,103375628089504463476408327),(1,18943649122957368540276134029824450600),(2,100066095161398),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,657604719695413264),(17,14832050291),(18,1753174),(21,1277980),(24,12214255649),(26,4624904431328061546323022441488526),(27,103916265455784),(33,6752269527285920596103),(34,65289410570967669760229511),(39,8486533718082191843511),(42,2353021984515705005465369804267538),(45,14832697374),(46,544759510679549847462585991314),(47,10469916705),(56,69822255308818908762226718),(59,7718395934),(60,111611974123661),(61,111611974221965),(67,264949393987797704905180069919),(72,102816082419832),(75,564559296720049967720167514249),(77,103916332548273),(78,564559296720049967719899046025),(79,4624869758730649335564162032574600),(80,16375496787),(81,120407060594763),(85,981896331680506002),(98,8117414157133615882380),(104,12214272054),(107,4381463517766556177396218415202451),(108,10183021592041931055122),(110,119309226369078),(116,14295900304),(119,117659959230487),(127,118477903405421912725274630),(136,117657945956491),(139,842269347316768798),(140,14429650968),(142,282280554095039643588457988114),(143,12215099446),(144,1360182754641494030),(145,8671014676763183071400),(146,8670960626971792859293),(147,1058448728514699406),(151,7416487435122425118868),(153,93698613726890970654892070),(157,4624934149144035246319725345710225),(170,1288055334098952214),(172,66497783078335928956305556),(173,107214867234971),(174,544759510679549847462585925770),(183,121510666362994),(188,544750443698991235197847158899),(190,564565645203929936007949082760),(191,571997214854618547844864655499),(194,1657384043480326221),(196,1058442681200550027),(198,1288047087694594070),(199,1288047087694594062),(200,1288047087694561294),(201,1288046537603203086),(203,1040433780786274419),(204,13208413755560050876503),(206,8634112174271494750222),(209,8633913992795529773222),(210,125904551608353),(211,10470162465),(212,10201727009),(218,80273610948643),(223,873790146729820294),(224,873792345753075846),(225,873796743799586950),(226,4381522941609189070584480781222035),(227,14905419600110310195234),(228,873791246241448070),(229,873793445264703622),(230,873797843311214726),(237,107214464712872),(239,8449153785092473806903),(243,96768767614991),(244,10847144907794660253702),(246,56826413324833400894414988),(247,11806970149549589790752),(248,30788406132753),(250,127006881947783),(255,11437526309087281037343),(256,1035937327380496551),(257,1035927981128999046),(258,8486344543255389225080),(260,7707615265637448891231962543964188),(267,127008157278374),(269,8597155625830064529556),(270,1908873),(273,2170465435547780508135207559380998),(274,145657469730894100293893100078064612884498),(277,7852679198),(278,128655343681591),(279,163425616307353245215308726278),(280,10994736874783114616842),(283,96218878451851),(290,842269899086766219),(291,8633918497494601515146),(292,119857236893723),(293,1053944579064422538),(299,1026919682966642856),(300,1941596),(301,15503581319),(302,129206173728936),(304,544757696995631995089851752600),(305,129206173704365),(306,96768768565387),(308,8744747595017273712788),(309,968388831131959329),(311,65289853522512868277403784),(313,3288653839),(314,34758794277445106609111062),(315,981902925864427635),(321,12550561906),(322,517972787597107287),(324,792729752825872427),(325,120410953105522),(329,14315123789751940145186),(330,156546838469044241108595462569802571333638),(331,265738769112760346),(332,199027308847139),(334,6979706897),(335,79168595558430),(342,12148154512),(346,83566574952471),(350,517963990832963606),(351,11289920813158069854226),(352,282270278373146871828672757766),(354,828762948898177171),(355,100617462112370),(357,102816485367922),(358,127005875159175),(360,102816619585650),(361,100617327632498),(362,100065222066206),(363,837769598330101906),(364,819754100241612915),(365,837768498751094899),(368,8412701704139933401202),(369,119311441264664),(370,14021219025409132101688),(371,8523229028602338467990),(372,120410952908914),(374,6752183951195412414550),(377,127007955804326),(379,986406528108871734),(380,12081053810),(388,1504261105521393678),(391,117655864942625),(394,1053963273782337650),(399,1515568),(403,8120623136),(404,7969808679346279465096),(409,36269877760486248263516184),(410,15772131498),(417,539807147055739804713321906291),(418,32438948806682),(421,121510666264719),(423,981886983817388059),(445,58829979648070),(446,1630366294208208987),(449,968391027135135858),(459,13208332681419567013961),(462,7708226869975078860560408479399970),(463,10469253151),(466,56221839824645732097507474),(468,117661167575174),(469,126457260597382),(470,66195551632414175236710423),(471,1035907085977788447),(473,1053942376483938358),(475,130872971697813208642543630),(476,517290348698303255478769461793977677545506),(478,7018293122932747845498288541982746),(479,15637995687),(481,118211527385238),(483,53199119357152700186869899),(484,8597209680574156390514),(485,5369282574),(488,247615514129579596624601300998),(492,12765628834200420605963),(493,7785373773),(496,100066027372572),(498,119860459298954),(499,128656552321162),(500,128657491845258),(501,522480784801194034),(502,1630361895557537869),(504,1558295504352436235),(509,3948013107171844939802),(510,15772262570),(511,819738698756382743),(512,896339319089546933522122850346),(513,1067481765285863566),(515,13577623372555369635894),(516,1049459124130234482),(518,118211593953394),(519,100616454479923),(520,8633913987295756763182),(522,102816485187731),(523,104584702257691367991140371),(524,1040432130981044275),(525,183623811153990),(526,183623811153934),(527,183623811121166),(528,183623408467982),(537,58829979705429),(539,119854821367883),(542,12618090908207934595091),(543,8523422702079556730994),(544,3568255355678995814374085643310471410817900550),(545,12470512451469814947858),(546,12470512453668838203410),(548,118211795902578),(550,120410819158130),(551,68916852351314832554958995),(552,15503663270),(553,120410953375858),(555,118211661160562),(556,120410684416114),(557,981902380739747986),(558,963886882650996851),(559,981901281160478835),(560,14094319730),(562,15772114990),(566,2080587793),(567,245138424534753782453896364042),(569,15772115119),(570,14295646322),(572,126458670014677),(573,16443449524),(574,50583642456090),(579,14228799602),(580,12765664862997775097882),(581,1504281445748260911),(582,1540279456911474710),(583,1540279456911376406),(584,1540278906820018198),(585,8121114731),(586,129758144192558),(589,118761685803158),(596,83568857112606),(598,409868250168680467),(601,968391028141899890),(609,117570471193471488694116358),(611,1558296054712647754),(613,1558296054712582170),(614,1558295504352788506),(616,5756041752418271371295),(617,1058452574858985606),(618,842266599142613106),(622,247723820377620494),(629,13087760490),(632,1040438176349503622),(638,68915708536074926610923634),(639,1612415124797440030),(640,166029410222111),(641,6936818045460558168178),(642,10551929449170115747865),(643,10551929453568162258958),(644,107214867447922),(645,24361394268),(648,253969),(651,194620672491619),(652,194621209362531),(653,194621209395299),(655,1666451723256750181),(666,128657490796574),(667,1612345298024849446),(668,107212852961311),(679,1035946121862733938),(680,1540347077950373975),(681,15638003880),(686,8486484121854327742506),(688,58830449360938),(699,954879131560116373),(700,4381495706021814894946548746158214),(701,15906717868),(702,15906472108),(704,7181451306),(709,66528171802706),(710,1053928080953532491),(711,21476286496),(713,896373164769245056595105497114),(715,15089918592433411866656),(716,59378997067824),(718,3357699279667662995487),(719,16376283250),(720,16376021106),(721,134154512908402),(722,117279825469388432710320160),(725,534854175943384603354314457224),(729,127006882013353),(730,25503178860),(731,8671010148973494280327),(732,16443408564),(733,15503384711),(741,1058448728715903022),(744,544998783407841367),(745,432),(746,14351864145614343323654),(747,1666398390298755122),(748,14499438098204019736582),(749,14315123789751604543522),(750,1414180314733232159),(751,14942159955973048975366),(752,15089733908562725388294),(753,79172890517519),(754,58827831894042),(755,413),(756,3514655),(757,3547451),(758,102258473967645),(760,463901001343385614),(762,3514653),(763,3383583),(765,83015275634714),(767,385056),(770,10662668463157113323554),(771,3350817),(772,24696913937),(773,8523377665534265466995),(775,963869287847886934),(776,3186983),(777,15369388146),(778,113652604392412726218588193),(780,14647165200672710262850),(781,981902378457514098),(784,8486529216131966361800),(785,108207347195519275251580986),(786,303),(787,31133049948863736691679246),(788,3547439),(789,3186995),(792,36272091640008663909163026),(794,12012970010),(795,14698438810),(796,36573806387904480635379734),(798,3547447),(799,55497297290311987246705499096362401806),(800,55617339620463924637597727),(801,3959832602),(802,117570471175457090184601610),(803,96768768688167),(804,15791237168294516752410),(805,3948067150367910387726),(806,80273610948675),(810,6368961373795883984928796530057262),(811,118211594076249),(812,3547457),(813,80273610948709),(814,6863017558368784269427),(815,80273610948638),(816,69823878793456174564089971),(817,15052993570294320398402),(818,13086613519),(819,15772238025),(820,7158178972145177116786),(821,481941791085092944),(823,3481935),(824,3514703),(826,1612355193965133894),(827,3449175),(828,116010826260627),(829,129207314825421),(831,115461271773298),(832,120410818691186),(833,3416411),(834,69521278376613707965841523),(835,3514715),(836,247616118703174372530829410332),(838,1035908187906162790),(839,842273746773524594),(840,702641815480746012),(841,80273610948728),(844,8043753311868605218931),(845,12214075422),(846,3449191),(847,7158178969948368552070),(848,1010262439420710375717817466898),(849,24092540976),(850,127005338419342),(851,14497276099),(852,3416427),(853,3481963),(854,1053922586415644778),(856,990910676015333390),(857,940871004142955318512032620578),(858,941344690761965702),(859,1026919683100868776),(860,118761685377159),(861,70730278001254219290083443),(862,128649974456375),(863,3449203),(864,8117553800061971415155),(865,1098998170208862322),(866,125903880405126),(868,532372856547274895651708911754),(869,1031424380426772503),(870,129208119345182),(871,347),(872,58829979230234),(873,10551929453568162258970),(874,396364600662482975),(876,69822218379288214656778266),(877,3959767066),(878,119857237147681),(879,10470228001),(880,876636),(881,12215058464),(882,1058466323318284403),(884,420),(885,424),(886,517970588104065111),(887,128104850071694),(888,990912325082046578),(891,122408203798455938494070850),(892,70730241085215083955568755),(899,977393278989377552),(902,6863013045421294633075),(904,6899902034917157068915),(907,684627416971264024),(913,6368958896100904042723409526079528),(919,69823878775441226970185842),(922,58639839069350577686233202),(923,21475827753),(924,986407080079450226),(927,134155117191282),(928,15368888435),(929,842274297670066290),(930,810742502201925747),(931,134152969445490),(933,846779546565165170),(934,11878727712),(935,842274297670320242),(938,102816619503730),(939,10551785325185745502233),(950,1597554),(952,945858188544196722),(953,1288047087694594065),(955,819735405792378934),(957,837749804301860922),(959,21476155448),(960,69823509818040105039192202),(961,128656552321165),(962,58639839069350577887559794),(964,981864992377716826),(966,986406527370879090),(967,12765628834200420835359),(969,801703412009492506),(970,986407080079573106),(971,8412701704137785655410),(972,102816753836146),(973,58830046847058),(975,393248),(977,109962371203209),(979,199018786078811),(980,1441278887372185632),(981,134150553231474),(982,24696913997),(983,15772393674),(984,262473513392659557448776220682),(985,1044962119358202024),(986,100617260548210),(987,828762947018973298),(991,1035894442466934840),(997,6973707030560253460595),(1001,1040428282691068039),(1007,120408805367922),(1020,7785363769252576936051),(1021,102816619225202),(1024,108207494967683582631239770),(1025,111833681743350910123655184),(1027,10551947470166701637663),(1029,202317387923503),(1030,6899906522572792053874),(1035,10403078258),(1039,1810539),(1041,842273747041992818),(1042,6936818044912748806259),(1046,846779546565034098),(1048,104580717454739866206322714),(1050,56524034345510701504708722),(1051,842273745968218226),(1052,65894464024291018871464051),(1053,196819561537571),(1054,1058466322714149038),(1055,990912328303599755),(1056,3357573164581626568726),(1057,1450016),(1058,6899902032168378056819),(1059,10551947470165694996502),(1060,8634062633022300176498),(1061,3449209),(1062,8634112118189757710366),(1064,15975272211790069809183),(1065,93469629595694),(1066,1693419988130259032),(1067,8486484160886587252763),(1068,17594266599438),(1069,66528238829624),(1070,3481959),(1071,66527433523256),(1072,65288746582760457151651976),(1073,842273745229897842),(1074,127008895467718),(1075,100949512205345742081212430),(1076,896319142465953906),(1077,202317388120111),(1078,3547423),(1079,15839617067),(1080,1058448728514674830),(1081,8080637785666051260531),(1082,71032509456158976296632434),(1085,65288156192370657376477319),(1086,428),(1087,1044962121572802695),(1088,119856431841313),(1089,101167352135703),(1090,118210990121095),(1091,10551947470165694996494),(1092,118210050547826),(1093,103371644061172647355203606),(1094,127008022847623),(1095,6863013050369096867955),(1096,282280554095039643588122443794),(1097,1396182408629731366),(1098,1058474017013694603),(1101,66498484158208914712928410),(1102,66528171720760),(1103,2629947),(1104,127558852468911),(1105,10551803340134145040406),(1106,963850593868234838),(1107,1098997070763810930),(1108,12148154542),(1109,3449143),(1110,127008962429102),(1111,707150362641645626),(1112,3416379),(1113,157783878352922),(1114,202317321011280),(1115,65288783476248604570755208),(1116,3481903),(1117,65289927079803932852248712),(1118,64080595611984007657504902),(1119,14765744323),(1120,972895730502393991),(1121,950359589014364275),(1122,127006613627055),(1123,981902379061796978),(1124,1558330689328922698),(1125,8412710713540292042946),(1127,463901001410535438),(1128,986406525491798130),(1129,517946396499173398),(1130,3416445),(1131,129205167022126),(1132,21475295279),(1133,8633895941007986835498),(1134,14430003350),(1136,1035943925054292115),(1137,6979977264),(1138,13208413755560050876454),(1139,1044962120432017583),(1140,1040432130981970062),(1141,8486484121853924925523),(1142,15503745190),(1143,1612355193964904486),(1144,8120623151),(1145,1053905541636317214),(1146,8043618185727237677083),(1147,8633913992245169733770),(1148,66196252509633430609363084),(1149,30790016974870),(1150,7748434218219788238904),(1151,972895731307700371),(1152,118211795427475),(1153,1035930179346415643),(1154,544983387359035417),(1155,842274297670213779),(1156,3481969),(1157,12617969311018801094687),(1158,950380),(1159,1288046537603203079),(1161,416),(1162,17594266632214),(1163,2028448957264014187361744988487686),(1164,1837523629186359362),(1165,3416435),(1166,183624683593798),(1167,828762947891413043),(1168,119311374540934),(1169,981902380739215474),(1170,122407096840658888262115334),(1171,12618090910408166268950),(1172,15772328138),(1173,15771852939),(1174,15771754635),(1176,15503925446),(1178,13086695479),(1179,13651108582383788974135),(1180,3959832618),(1181,7181500496),(1182,103915594293390),(1184,1414193508872806426),(1185,63779392733266),(1186,25502244956),(1188,202317320814640),(1189,118211594215559),(1190,66528238952536),(1191,1053962721878532243),(1192,1026940026482163906),(1194,968374537145409671),(1195,1026942225773822146),(1196,13872496542212252172313),(1197,100066027577372),(1198,13872933445806295253082),(1199,8486470650642897944723),(1203,100617260679225),(1205,8121114716),(1206,1053958323832209555),(1211,93468153200689),(1212,10551929440923711389721),(1215,66524144861216),(1216,100616656593031),(1218,247615514018863101733507317766),(1219,127007620407462),(1220,4746648414411405733706732735578257),(1222,199018786078794),(1223,109412682498185),(1224,2028466291749516060052333485178886),(1225,1026940025743884441),(1226,7181041681),(1228,7181303856),(1229,515043509127709532471063355532),(1235,63225878470682),(1237,66527366414392),(1238,127558852722888),(1239,1035946675981140168),(1240,3514711),(1241,103371644061172647422779414),(1242,166035919855658),(1243,458784),(1245,188030850195478),(1247,409845160357371918),(1248,118761685926023),(1253,1950125162796302374),(1255,96768432914478),(1256,56630755123222),(1258,11437373169657520209951),(1259,990912328638898323),(1260,1558295504352436253),(1262,15571148839),(1264,247605539200129040543652315146),(1265,1558304301049438237),(1266,2028456387322249135360833805762570),(1268,1540347076876484630),(1269,2028466291749516082572530645458959),(1270,12507189738243388162054),(1272,96768164479022),(1273,127000640020519),(1274,8486313016408595423303),(1276,15771476043),(1277,14021182887209833275440),(1279,544757697290793403921059741836),(1280,8486322025807343861928),(1281,15772254410),(1282,1035948325248360595),(1283,7158129430352400441490),(1284,101167351095319),(1285,2028466291749552949036331521163270),(1290,972895730301067417),(1292,66496823744058005491163275),(1293,1058466873409249419),(1294,1378133375638200343),(1295,118207567044679),(1296,1630361895557636173),(1297,58639802162356030840946826),(1298,534855084556336815274632355976),(1299,129207382007947),(1300,15503794342),(1301,16443408573),(1302,12323470003356264169486),(1306,43985163116575),(1307,25503178859),(1308,1053963273782313099),(1309,63229100089386),(1310,3758489632),(1311,968376736504135827),(1313,16617195862012337758510131421869432850),(1316,10551803340134145040398),(1317,4464639043075850993704),(1320,68916852234211894783967389),(1321,183632468164622),(1322,1058442131310518414),(1323,1058456975590146186),(1324,8412701696994047139994),(1326,1842027226665984034),(1328,282280554205729115229634494482),(1334,1288055334031802390),(1339,12618090910408166268998),(1340,17044175241230),(1342,963152109616575732607795412998),(1343,15638143153),(1344,36574323072387726801436706),(1345,134706080940236),(1346,129758144446668),(1347,7453326878971850571822),(1349,118210788794518),(1351,12215058489),(1353,199018785882154),(1354,1558304301117038618),(1355,202315508850736),(1356,123615100291544634567647238),(1357,175929981050912),(1358,1711543786435682336),(1359,1026942224498704541),(1361,102816485294234),(1364,547232368480420023590592848008),(1367,4464562476382815797282),(1371,1058465771750285450),(1373,62871485144761566481203340),(1375,1040428282691272873),(1377,127006882062511),(1378,15503769639),(1379,1360178899908419598),(1381,972895730300936330),(1383,103915862720668),(1384,103915862761628),(1385,517964540790104090),(1386,873796744135131270),(1387,25840670990358),(1390,1035946125889290374),(1391,321),(1393,458800),(1395,1044962118284271751),(1396,1040432681274695830),(1397,7158124910807975280774),(1398,1040440377788973190),(1399,824254950418817166),(1402,824258249557745814),(1404,13208386729564038815782),(1405,63779392602162),(1406,11437499272096421175334),(1407,224308023345251),(1408,10402357290),(1409,129205167055002),(1411,1693419988063158328),(1412,1040450275608436886),(1414,183632469254214),(1420,12765664862997775466522),(1421,9664061455),(1422,1425454),(1423,1504258906229702670),(1424,1053908291220725859),(1426,119860794843274),(1428,8412526041763293757582),(1429,68915745429563624255717533),(1431,1414190210337841178),(1433,98967590600734),(1434,1026919682631098536),(1435,96767157788718),(1437,127007955665030),(1438,14497112150),(1439,101716571013289),(1440,995415378779332754),(1441,1053962723422060682),(1442,6862977020473640075402),(1443,842269349196808334),(1445,833266548525547670),(1446,15369650290),(1447,100065222270992),(1448,1504261105521393734),(1450,119860459298963),(1451,8634062633022300250250),(1452,747786514375157185341655736334),(1453,8634112154473641828406),(1454,435806883542358030672054009992),(1456,121510666248348),(1457,129205704024239),(1459,15704367134),(1460,7969961829223346929810),(1461,792729753027223687),(1462,127008023060618),(1463,788210208870621214),(1464,788223404620783751),(1465,1026937277300359313),(1468,1657391190574424112),(1469,1657391190574424111),(1471,58829979648014),(1472,7158165463545855164550),(1473,235850210787342),(1474,990912328639144093),(1475,371),(1476,15638143144),(1477,1288077324264357913),(1479,66497598520821549844570252),(1480,47834259308566),(1481,1040441477300601000),(1482,8043744303020015943879),(1484,15503524006),(1485,1612355193965043750),(1486,1062978717159375020),(1487,359),(1489,128658296356969),(1490,3758481440),(1491,98967590600824),(1493,12322888959833321889823),(1494,968375087236792473),(1496,569511057688933808552142848134),(1497,1693479911446478878),(1498,8412710712440646025373),(1501,8412557571359201657000),(1502,1026919682631073959),(1504,100063410806838),(1505,1693419988130259000),(1506,8670843516337842946223),(1510,990912328102273181),(1511,4462655047742850250367179798225035),(1513,68915671624569631903293594),(1514,517972787127312415),(1516,68915671629080378624761991),(1517,12765556771658043711519),(1518,101167351849095),(1519,7859263322892843270280),(1520,968374535332282392),(1522,15772033194),(1523,923324245609709713),(1524,968375087236792467),(1526,25840670990362),(1528,950379),(1530,66195846802871445708161179),(1531,916146359718112981084990226462),(1532,127001244287006),(1533,62476170260688123431504759353724174370),(1535,50032745693198),(1537,1053941280395296874),(1538,10201530401),(1539,100615380738087),(1540,11409670193),(1545,963872585039691799),(1547,810742502202146832),(1548,1035926881885814886),(1549,69521204589650608743833750),(1550,59380809293866),(1552,114856586588201142180347920),(1554,11437373169657520111647),(1555,15369207841),(1556,21475221536),(1561,856725237389530740534217719834),(1562,62870562861605474578579596),(1563,126454038577185),(1566,884828),(1567,118761685672083),(1569,8744693534779314937998),(1570,792729753027199111),(1571,1053921483749416976),(1572,66528171884636),(1575,175925618794525),(1576,15571148995),(1577,119857237680263),(1578,129207314538635),(1579,119859250946183),(1581,3221479453),(1586,127007955402791),(1587,127007955665043),(1588,968376736571383955),(1589,101717040857265),(1591,819754099772031033),(1594,102264782405689),(1595,7969817691493806317718),(1596,6789122479188201341017),(1597,13873005512194010202168),(1599,102266795671609),(1600,102258474082319),(1601,1414162721943052317),(1602,981883686357368922),(1603,981886981401468955),(1607,8486470663287348846742),(1610,7158133933400661246086),(1611,85769960300575),(1612,11476099122),(1616,517946396431958042),(1617,127005875380393),(1618,1914121654074990606),(1619,7158178974346951868550),(1620,127005875364008),(1622,1040432681274704047),(1630,1115127104275570395223909618900013957127421958),(1631,166029410254886),(1633,64986920965225922866233430),(1634,6752197461994294526038),(1641,203417369329699),(1642,15772016779),(1646,11142315338119512449055),(1647,2312442299146564760276648040136722),(1649,13355960682153648021546),(1650,8707921668564605075616),(1651,1504242962169978911),(1652,11677196303),(1653,11141234737),(1654,3154370585),(1655,1657453312712507422),(1656,12618090917005437362198),(1657,1425440),(1658,129758144192687),(1659,409860003831472142),(1660,183623139598350),(1661,819734300642762767),(1662,68915671633577930871070874),(1663,199025228603490),(1664,202317387866183),(1665,7158142938951252525190),(1666,343),(1667,8117288054694178029595),(1668,6789226010294664552474),(1672,1058448728581857422),(1674,100063678767134),(1678,13651572462491592441886),(1679,100953792421997818657062926),(1680,129207247667372),(1682,544999332492271641),(1683,71032878224385271357874344),(1685,981886983751221391),(1687,9866182799),(1689,282270278373169389826809610246),(1690,15385066492667177164831),(1691,12214280222),(1692,1693479911513587742),(1694,175929981067296),(1695,1441271733566234656),(1696,9664077854),(1697,262161),(1698,1540287703315832914),(1699,1035927976699158551),(1700,1540347076943732758),(1702,12618608874393092939858),(1703,117279825469321911719968800),(1704,262473513392673069347169959946),(1705,6368939089060275454118814315561000),(1706,10201014302),(1707,968374537144442910)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2575824 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf3c2b4878f1041 0x1b6c341821f1632 0x1f640a285291226 0x7640eb860f0872) (w 0x6bc0ac408383a6 0x11f4069874909c2 0x10c422d80c913b2 0xabc5c585a30e52)) (q (w 0x190c04186830bd2 0x1f640a2891310fa 0xe3c295860f009e 0x74c0eb8b331022) (w 0xabc2d0404f83b2 0x20e0a2852b0c86 0x159c119c4931041 0x51404186db043e))) (q (q (w 0x2ccc40885290fb2 0x7640e981d71052 0x80419d83168107 0x76424e84a1096e) (w 0x33b4394420183a6 0x257c22f82010212 0x14a41c78cf5163a 0x7640e981d71666)) (q (w 0x14ac0418747009e 0x171c19887288403 0xe4c34c84a3096e 0x80441085150cea) (w 0x13c414838f0a8e 0x1d1c374869d1096 0x75c60c852b0106 0x9ea027c1d903a6)))) (q (q (q (w 0x22e4293808b13ba 0x228458e829b0dd6 0x74c2938b33009e 0x31ba027c1d703b2) (w 0x20e0eb81d303b2 0x18ec4d889270d85 0x12dc30780fb184a 0x14ac0e981d90946)) (q (w 0x806408838f03ae 0x127409680c908bd 0xabc100877f0b42 0xc1418080e70d96) (w 0x14ac2e986590c7a 0x1f1419c8083071e 0x8060ec81d3009e 0x80430788510ba5))) (q (q (w 0x74c02780830f8a 0x27d2100c1d703b2 0x10e424883930a7e 0x149c0eb81d303b2) (w 0x14ac361867703ba 0x183c07d8811071e 0x1ba40e981d903ae 0x94e100804f0f8a)) (q (w 0x19141da867d095d 0x3ac41083d9116a 0x10c416b88fb19ea 0x184c5a688a7055e) (w 0x128c58e874108d2 0x26ac0f185471786 0x74c0ec853d1832 0x14a429381d70a56))))) (q (q (q (q (w 0x12040ee87eb0f16 0x244c34186e91096 0x1f1441486eb1212 0x80402780831022) (w 0x20a2027c76704a6 0x115416d40eb864e 0x138439484d9175a 0x26dc4b5831b0662)) (q (w 0x13c295873f1052 0xc6c684420183b2 0x8044db813504a7 0x7640e987d91666) (w 0x33d4119420183ae 0x14a43cf829b163a 0x14ac39f82011052 0x20c4db4201809e))) (q (q (w 0x19e422e42018402 0x13cc5c24233871e 0x1aec5f6849485b7 0xe3426c8b33026a) (w 0x7640eb8529071e 0x14ac3a3823303a6 0x33d437088208467 0x8cc27085ff163a)) (q (w 0x13c29489b70636 0x8ce07587c50402 0x19740ee8b9b1051 0x26dc374831b0d3a) (w 0x1f1429388a11832 0x75c100860f01d6 0x33cc11981d303b2 0xfcc2d784ec8403)))) (q (q (q (w 0x22d43708bf10d16 0x151c4108c8314ba 0x20a42b38b33065a 0x24e44588909043e) (w 0x30644db89130dd6 0x1e7c14d8b1d1142 0x1f641008613055e 0x147407587c50466)) (q (w 0x74c3c585290a4e 0x13c25f81d703b2 0x1d243c1817a81d7 0xe34270816109b6) (w 0x30f43218135032a 0x184c3ec835d055e 0x15c4075852b0e8e 0x13c0ec81d71042))) (q (q (w 0xcb42528bfa82c3 0x170c4a6890d065e 0x1ba442587eb0f16 0x32642b342018a8e) (w 0x184c0b087d9055e 0x20a410087410e8e 0x75c30785290a56 0x1d9a0b0c1d303b2)) (q (w 0x22ac30982af13aa 0x77a100c7c50dd2 0x20c41482010e8a 0x75c30781610f8a) (w 0x1d9a0b0c1d303b2 0x20c29e81dd184a 0x58440e88a10f8a 0x7640e985270c1e)))))) (q (q (q (q (q (w 0x58637488ab03ae 0xc14289818714a5 0x309c0ee839309e6 0x207429e853b1666) (w 0x1f1407581950a4e 0x1cfc041889d0946 0x74c02788290a56 0x20c5e181d903ae)) (q (w 0x19bc37488ab1096 0x14ac39f87450dd6 0x74c02781d703b2 0x144a0efc1611052) (w 0x12dc30a82018846 0x67c27987290a8e 0x228460c8b33184e 0x1cfc3a2882903be))) (q (q (w 0x1bac425890902c2 0x74c293852b0dd2 0x3ac0ca81d703b2 0x61c1824161809e) (w 0x22b460c81e3119e 0x20c37488ab1666 0x2c7414d80eb0f8a 0x75c0ec81d302c2)) (q (w 0x42460d83188107 0x175c22e82af096e 0x14ac0e9874711c2 0x18d20efc431071e) (w 0x117424686130302 0x4c425184b70c1e 0xc6c45e803d020a 0x1f640ac83630192)))) (q (q (q (w 0xe240cf872903be 0x6543f7838f071a 0x58458e829b01d6 0x19dc04181d903a6) (w 0x179c32786e90d7e 0x1e403d84d90862 0x1d9c0eb804f09b6 0x15dc0bb40799052)) (q (w 0x6541c781d9034a 0x77c1ae817a80f7 0x65403d8829184e 0x1ee0ec81d701d6) (w 0x136c03d806100f1 0x20c0b0804f09b2 0x168203cc6e90d7e 0x89c11085db14fa))) (q (q (w 0x6c16f832f055e 0x22f41b186430db6 0xe240a781490fb2 0x14741c7838d0a56) (w 0xa6c3f787eb0f16 0x13c4148c27026a 0x193c0b08b1d01d6 0x534613401b8bce)) (q (w 0x3ac02780790036 0x1e661380ea8037 0x13c03c84f30035 0x1ee08282cc8037) (w 0x36c0ac831f120d 0x1ca403d86c50292 0x3ac0ca8b33033e 0x7640e98b1d0536))))) (q (q (q (q (w 0x20c03c84f303ae 0x6e0b0801b009e 0x5ec1ae84930e8d 0x2ccc0d08c1700de) (w 0x53450d88211052 0x74c07581950a56 0x1e427981d903ae 0x6e041801b009e)) (q (w 0xad2027c10d111d 0x13cc45f40799516 0x3414246408382b6 0x184035817681d7) (w 0x6b450c406b835e 0x5662678b408293 0x2d620adc45f02dd 0x6c58e817f0c4a))) (q (q (w 0x5fe00d839082c3 0x21920d2c01b12a1 0x6c4c941ad8036 0x5600d801483a7) (w 0x2a008c01b0021 0x6c35b400b8036 0x76600d872e83af 0x2eea0efc01b16e5)) (q (w 0x6c5e942218036 0x8ce00d8bd8844f 0x2cd2166c01b0f2d 0x6c52c43018036) (w 0xe3600d84fc8713 0x2ed21c7c01b12ad 0x6c54f43918036 0x11a600d8b2887b3)))) (q (q (q (w 0x294224ac01b0c41 0x6c59544ab8036 0x95e00d8256895f 0x2ef225dc01b1311) (w 0x6c67e44c98036 0x10fe00d843e899f 0xf22227c01b089d 0x6c33043c98036)) (q (w 0x4ee00d813a89db 0x27204bc01b012d 0x6c01a409d8036 0x27e00d809e806b) (w 0xb820bec01b02f9 0x6c46542e18036 0x13ee22c8b428037 0x118c05f89ed0889))) (q (q (w 0x2241cc89d11722 0x2fe42c891500a2 0x26ea222c63f083d 0x1582231c7e301f6) (w 0xdcc1b78b1d0452 0x1d72287c7cf09fb 0xdb443e867119ce 0x24da28ecb1d06de)) (q (w 0x2f6a293c37106e6 0x162a294c37106de 0x2632295c37106e6 0x2b8a297c6eb0d56) (w 0x155e3fe853f864a 0x14a2293cb870a4d 0x26343fa45598d9e 0xdbc37586ab06e6))))))) (q (q (q (q (q (q (w 0x344414885568ac3 0x149c03e87cf0ac2 0x14741b7836d0842 0x1d72293c87d0ce2) (w 0x118c3ae45298a52 0x26c429487e705c2 0x11cc3e7887d0d0e 0x118e17d851d0a4e)) (q (w 0xdbc231852f0fe9 0x4d4321446386e6 0x118426c87cf055e 0x147623187bb0cfe) (w 0x21a40bf83dd14ad 0x19340fe85431452 0x118c3dd87df06d6 0x14742268a270a4f))) (q (q (w 0xf8c12c85648a3b 0x147427084ef0a4e 0x1384285898c84b3 0x142e3fa837306de) (w 0x17c3e78229052d 0x1fd409a8153029a 0x1b4411850e8453 0x142c14d822909b6)) (q (w 0x1fd43d284630f76 0x17c2ff422984b2 0x1f3c1688247029e 0x1e9423187bb09fa) (w 0x231411482590fea 0x8a623187bb06d6 0xdb43fe8b9f0ce9 0x8a611487f106e6)))) (q (q (q (w 0x39c34188c9106d 0xdbc1b68b911226 0x1f9c23187bb06e2 0xb443da42598452) (w 0x26da14bc4630f76 0x1c7c3ae8331033e 0x9643f182970212 0x9663fe84630f76)) (q (w 0x1f3c11485590fcd 0x1ff2114c75d04b2 0x248a114c2290a56 0x24c40d68acb070e) (w 0x96600480070a86 0x154c1c283e51405 0x150c29d821119aa 0x121a12cc25915da))) (q (q (w 0x6b214bc1ad070e 0x2a0c2d0436b870e 0xdac22d849f061a 0x159c1fe843f052e) (w 0x3c00982590a86 0x150c29d8211112a 0x231c1f28a56852f 0x24c42a98acb070a)) (q (w 0x9640fc853b0422 0x248a12cc2970a86 0x5fc1d083e5001e 0x9641ba83fd0ada) (w 0x73c2a989ac852f 0x1c1d4436b8afa 0xff42b6844907ca 0xdb614b838704b2))))) (q (q (q (q (w 0x154c18681230ee1 0xdac0e7849d1732 0xff421f85670afa 0x11d41c3825906ea) (w 0x15b45aa836d052e 0x115c0e6412387fa 0x1e045ca82f9074e 0xdd45428385090e)) (q (w 0x48c2b2806d04b2 0xa5c1c58a84852f 0xa5c2b18928852f 0xb1c3d9436d8246) (w 0x7cc16b436f83a2 0x7ce29e836f04ba 0x154c22881d10749 0x2e4a0f9c1f3077e))) (q (q (w 0x7cc17c87b503a2 0x115c0e08cd50486 0x121c5ca8497074e 0xa5c2b1825906ea) (w 0x199a0f9c36d0246 0x48e09182970ac6 0x7ca12cc1d10b71 0x50c0c741238246)) (q (w 0x97c15541f3810a 0xa44571425d9336 0x9c43180b1151e 0x53c0a581c904ee) (w 0x73c1ae8c35028e 0xe14136825d03a2 0x9761c081b100ea 0x27fc0e888a91335)))) (q (q (q (w 0xe1413681b104ba 0x203212ec0750716 0x26da14bc14b028e 0x84c10c80a70352) (w 0x1d0c005831b066e 0xd641ad829710c6 0x29e3a5816902da 0x5a615281a11479)) (q (w 0x7020b6c4f30a25 0x8ce121823b0466 0xa5e223847909b1 0x111c16bc1df0a25) (w 0x197c5758ce8866f 0x2a8c234436d80fa 0x49e11f8127168e 0x6321b7c1cf1a4d))) (q (q (w 0x14469943719166 0x1b4c2838307184a 0xdce114886d0c7a 0xe063af819f0e41) (w 0x114c43a867b0349 0x5fc21f8b08870f 0x2db40d6438b91ba 0x12721d2c007074e)) (q (w 0x237421f838b0892 0xb34681828a8717 0xff409188dd0f1a 0x245a1c5c3a50716) (w 0x131c2668051123a 0x129c252898517fe 0x1e42028c2290872 0x6f60db81bd0a6e)))))) (q (q (q (q (q (w 0x2792129c253136d 0xb1432e43a98452 0x22ec10c812c858b 0x86606d84b7035e) (w 0xefe1ad823b1049 0xd9c1b282070e45 0x27a1f2c6590bd6 0x19c4222409f813a)) (q (w 0x2aa222dc42310fa 0xf0454544638a1a 0x40c45d82190096 0x7160e2849c8097) (w 0x88a24bc1030939 0x8a437b42238452 0x142e11485de89fb 0x1862287c2290bc1))) (q (q (w 0x8a4331451d8452 0x14a611485d48a4f 0x1a22295c2290bb1 0x8a4492452f8452) (w 0x155e1148a808a6f 0x8ba2acc2291531 0x8a45fd422f8452 0x130e11484c28ac3)) (q (w 0x2aba160c2290581 0x8a411245638452 0x15b61148cbc844b 0x1aca2c1c2291231) (w 0x8a422045858452 0xa5611482948883 0xee2043c229010d 0x8a41ce43b98452)))) (q (q (q (w 0x1561148054873b 0x2fa104c2290411 0x29c41140bf8452 0x56e0ad8b40814f) (w 0xefa114c1d504c1 0x7f438641d583aa 0x1de03b876a84c3 0x2d3a1dfc1370db5)) (q (w 0x19643cf8365054a 0x34f4419458b8ba6 0x114c26c45b98f92 0x26ac50f88ee8b7b) (w 0x171e5cf8af88b7f 0xc4a2eac13517d9 0x140e16887430a06 0xc942e285910605))) (q (q (w 0x17161278a608607 0x10a437e85dd0de9 0x22c443e86711a3e 0x5a438445d99226) (w 0x176468f8b1f10ce 0x5a643e8671004a 0x1d822eccd4106c5 0x1c55b45df9116)) (q (w 0x2413081228bc3 0xbc2f0888e8bfb 0x6a454581688c1b 0xc6418d82af136e) (w 0x17842fe860d17ba 0xbc019807d03ee 0x304c0f84169811e 0x2cfc10f89390dfa))))) (q (q (q (q (w 0xa1a0f8c31b0676 0xa7a19dc2390e9a 0xcec005898103e2 0x7c6157831b03ee) (w 0xf3c1ee81d30d61 0x2c11c828704c6 0x6a40d3898109e6 0xc6416381f1032a)) (q (w 0x7dc00688d117ba 0x5a4047802f00fa 0xbc0fb80090e1a 0x84c234416988e6) (w 0x2d145a5828d062e 0x21c418b81f7000e 0xa320f8c1f702d2 0x98e0fb81691086))) (q (q (w 0x1c741b1840f1271 0xa7e2f3864f033e 0x193c14f8d5506c5 0xa3c10f82630bce) (w 0x7c4082828d0522 0x5a60fb816910e2 0x335426982d30f69 0x169c05041f18eda)) (q (w 0xd02050c8551a8a 0x245202bc33f00ae 0x176a131c64305fa 0xdd40d6429f8a52) (w 0x14240e041ad86fe 0xbf607d875e85a7 0x39c17e88dd0049 0xadc37488ab060e)))) (q (q (q (w 0xdd42a181dd0ef6 0x295c12542fd8382 0x1ef419dcac30497 0x7041bb837505fa) (w 0xbf419d82d285fb 0xb4e0e0837706ea 0x23b40ee862504f9 0xdd45618b1d0cca)) (q (w 0x2b4a13ec1c1043e 0x84426442fd89c2 0x2bb46288543046a 0x7442a9421186ea) (w 0x9f41bf821118a2 0x43a108c1c105a6 0x2374353827d896e 0x17c219dc8a505a7))) (q (q (w 0x87c3bb8b1d0cca 0xdd60e082110d1a 0x10e42ce83d309d5 0x17521bfc3990f12) (w 0xde416d86370a72 0xdfe1bf8cc4881f 0x55428280e705d9 0xdfc2f487170702)) (q (w 0xdd432f840f10fa 0x1a3458e83770496 0x17c21bac1c10422 0x92c41a8777043e) (w 0x1a341ba81c106ee 0x2c743328b1d0422 0x51436d424b8382 0x338c3fb823f0ef6)))))))) (q (q (q (q (q (q (q (w 0x70410f86eb0d56 0x1e24108868d0496 0xbec07d833a847f 0xed44c88b9086eb) (w 0x19ac1cc89d107ea 0xb4c35688a5183a 0x5143e8883516c6 0x196c0da821f0316)) (q (w 0x844346824b0382 0x11821bbc0850112 0x20d43bd8345055e 0xddc48a83750f7a) (w 0x1e240e08379043e 0x8fe0e0875f047e 0xc121a2c1130261 0x44a182c1dd126a))) (q (q (w 0x37c45b8129096e 0x44c63c89d086eb 0x37c0ca82d3114a 0xc7c15382a903b6) (w 0x1344182828d0522 0x22ac32f87770702 0x1dea089c68d0dd2 0x338c35641db8db6)) (q (w 0x44c0ed883516c6 0x1a3410f86eb0d56 0x70412587890422 0x1fc0c381830dfe) (w 0x1f40e0823f0cbe 0x76c16d85388227 0x76e32f83790306 0x353c48a80b50a51)))) (q (q (q (w 0x1b5c09a84e102ca 0x2d0c45f85f50c9e 0xb6c348887d0bce 0x2d8c1bc865b036a) (w 0x21410f824b03b6 0x704089865f0112 0x44c5808636816b 0x2d43bd821f0382)) (q (w 0x20e0418636816b 0x702089c135031d 0x14e40c741658106 0x17a416d8637026a) (w 0x197c05a837910fa 0x21f20b2c1c102ca 0x1d7a0dac3991706 0xcea0edc6db028a))) (q (q (w 0xf4c67181b5106a 0x2d410f8b630d5a 0x59437586ab0f12 0x84434681c10496) (w 0x2d40ed877a816b 0x87c0e081650f12 0x2d63648955002e 0x34f20b2c2e715d1)) (q (w 0x26da0e0c941113e 0x32b458e41db85fe 0x22429580fe8423 0x3fe0f98887108e) (w 0x349211fcbed1639 0x1514516424b8b52 0xb9e43e88e30ce2 0xaa125c24b0fc1))))) (q (q (q (q (w 0xb4a17fc96b09ce 0x320453c4305802e 0x9bc24e427584ea 0x41c022426f8b56) (w 0xf7c1c440458972 0xcee58d83ca863f 0xe1c0d4825d0821 0x3400384b7034a)) (q (w 0x16f44a588d10e72 0xe44229805f170a 0xdde006805f0e72 0x13cc1c788850dbd) (w 0x97447c437f801a 0x23c4548b1d01c6 0x12c400480a90162 0x6a400681a500ea))) (q (q (w 0xdfc28984b70dbe 0x2e3c5f34387832a 0x3284125438980ea 0xa425087f90062) (w 0xe2409a814f131e 0xaac005828f043e 0x1e8c013899b0452 0x6a403a8387007e)) (q (w 0x12c425a81a50dbe 0x144c25184b705c6 0xdfc1bb800d032a 0xb8e35c80a88497) (w 0x654289888507b1 0x1041714377801a 0xddc0d4851307b2 0xf22171c00d032a)))) (q (q (q (w 0xe8c02083cd0686 0x144c27c83d91182 0x3400481950352 0x5c402240418496) (w 0x104006851307b2 0x9ba020c19505c6 0x1b7c0d38107007a 0x10600481950082)) (q (w 0x38c5f34045896e 0x23c58e88a904ba 0x12c400480a90162 0x6940d480750722) (w 0x1b7c0ca8041001a 0x100c20540e3808a 0xe2462b887107d2 0x266c11482ab0016))) (q (q (w 0x38c01f87a3004e 0x12d40d2839100ea 0x11436f81a90962 0x1c0ca824b0082) (w 0x2a2c0d4400b801a 0x127a01fc029005a 0xa401f81df0962 0xa6005800d005a)) (q (w 0x19c420d819f0a69 0x127c1c98a8510fa 0x2eca01fc00b0846 0x16ec2f386c7033e) (w 0x9a401f810d151e 0x2704223844908ee 0x77c21583d90962 0x1b7c0d48119085a)))))) (q (q (q (q (q (w 0xfe005800d032a 0x95a020c33b1639 0x116146828f0426 0x1ae41c980390082) (w 0xca409884231516 0x41c09580e103be 0x2c0148195096e 0x12dc137803f001a)) (q (w 0x240ca803f020e 0x134c25d400b8052 0x12dc289842b0106 0x6840cf80190232) (w 0x13cc00581950cbe 0x2c7458d81608053 0x14ec0848bb112ee 0xeec1e1809b06ba))) (q (q (w 0x37c217817b078a 0x1b4030806703be 0x136c223806b07f2 0x2c25b85131472) (w 0x286c0ca8013029a 0x28e201fc02909e6 0x1bc0bb8bcf08ee 0x53450d803f0352)) (q (w 0xa60ca84f30052 0xf8c270833709ad 0x66c3b7807712d6 0x17c0ca80130056) (w 0xfe36f84b7034e 0xa401f84d10cbd 0x12dc24b40298016 0x275a020c4550dbe)))) (q (q (q (w 0xa422a804109e6 0x2b410a804c8053 0x12dc24d40418152 0x18614d8ae2809b) (w 0x4d44d3819f0eb5 0x2da4224847702ee 0x1b7c00781950062 0x1de249876a80d7)) (q (w 0x9a42b5819f180a 0x1b7c0ca844908ee 0x1a400780290156 0x67c6aa80608157) (w 0x26bc47480ad963a 0xf1a055c0690156 0x5dc17a835d0136 0x1bc0ca80ab02f6))) (q (q (w 0x234056409b8dbe 0x13e4037806b0136 0x77c21686df0232 0x1ae2158013034a) (w 0x17944578c8116fd 0x28d43b5409b826a 0xeac4748b1d0136 0x2c084849f0726)) (q (w 0x4ac02380368137 0x9d43ad4037825a 0x17943b54047934e 0x12641c98a350eb6) (w 0xdd2023c0470892 0x9941ae80a505de 0x3840a4800f046e 0x29600981df09f2))))) (q (q (q (q (w 0x39c05280471639 0x15a404d8031006e 0x9a409a806300d2 0x38409d805d0292) (w 0xa4005819509f2 0x77c007842d0846 0x4c035842b034a 0x11e12489a6806f)) (q (w 0xc402385ed0e79 0xa401b805f04d6 0x77c4808118806f 0x1dec3ad87d1033e) (w 0x191c57e40478016 0x162458e829106c2 0x191c58e40699016 0xa441b0829b15fa))) (q (q (w 0xc942b4822c80d7 0x1a42b7806b06c6 0x18f42f5833f043e 0x179c2e9864f0d5e) (w 0x11e0238423056e 0x77c0d288ff1985 0x1a6215800b0902 0x1a41c084b70d4d)) (q (w 0xc141c181de80d3 0x1ae01b80690016 0x1ac03480470061 0xde0148037164a) (w 0x40c45d82190d69 0x11e25b800b032a 0x6632f81a10031 0x117c1bd81230e15)))) (q (q (q (w 0x2a2c24e83930756 0x3a425b84230016 0x87c4bb40698786 0x29e436d8ae300fa) (w 0x51403480e7169e 0xa444081a10dfa 0xdc0d481a7008e 0x2b7c2ec406b85f6)) (q (w 0xdc035809b9a6e 0x34d46a0406b85f6 0x15c45a885990cda 0x2fe40d0870a814b) (w 0x1bf40d0875a8157 0x15e418d80ab014a 0xeac218845f0246 0xf0c24f849d0726))) (q (q (w 0x3a403580310212 0x69c44084b7008e 0x2c0ca80370352 0x227201bc4230052) (w 0x207c63d40478662 0x11c251811b0a26 0x6542d485e70d8e 0x5dc1c4857680d7)) (q (w 0x1d422b80411a56 0x12c425a81a5090e 0x2c035816f0a26 0x65401b81190052) (w 0x30141c081a90dbe 0x2965e7817680d7 0x1eaa055c4d31a56 0x2ac2a780c51456))))))) (q (q (q (q (q (q (w 0x12d40d280750082 0x2c0b785130962 0x1b7c0ca80370052 0x2ae03583810352) (w 0x3394270856f1891 0x2ac02384a30a26 0x65408c8c0500d6 0x310a023c0370052)) (q (w 0x33943d78d210696 0x23dc64a406b8a26 0x2a4057820300de 0x6fc0d14035806a) (w 0x1bc03980990126 0x1e240a2877a80e7 0x2c745b7808d14f2 0x1cc058829116b2))) (q (q (w 0x18a4035803500fa 0x311c21040358ba6 0x1fc610406b99f2 0x2c72035c06b0bc6) (w 0x1ebc66a83cf19ce 0x220404d801900d6 0x1a140738109006a 0xf0433888d502fa)) (q (w 0x1a6443e89130726 0x11e459e838516c2 0x12dc28984e1092a 0xa400581950902) (w 0x144a01ac047006e 0x11c01a816f096e 0xd601b8029032a 0x182c276839f00b5)))) (q (q (q (w 0xa40ca851302de 0xd42408b3d006e 0x29202dc4b7008f 0x99c2bd406380c6) (w 0x227409183e90816 0x104031815d0662 0x12c425a839100ea 0x11c0d28c050946)) (q (w 0xe0436f81a90232 0xa401b803500b6 0x5d2014c00b032a 0x27201ac0df06b2) (w 0x73201bc4b70d4e 0xdc0be886105a6 0x12dc005819500ea 0x7b435381cc806f))) (q (q (w 0x2c0ca8359006e 0x1d7a01bc4b70052 0xb240e240418a72 0xdc02081cd0206) (w 0x12dc014800b032a 0x35c02483d8806f 0x35406485130256 0x240424e81df01a6)) (q (w 0x2cf401481950206 0x300a020c4b70902 0x134c5d382f90926 0x2cf402081cb0386) (w 0xdc25b800b0902 0x2cf402081c8806f 0x12dc0058481006e 0x69c0258018806f))))) (q (q (q (q (w 0x2c0ca84b7006e 0x77c01185128033 0xde24e84570896 0x2aec23182810125) (w 0x144c1ec81730782 0x33c24c83570016 0x51c61f8353006e 0xe040ca8c050052)) (q (w 0x10600c86df0352 0x235432786c705c9 0x11fc2d389130bce 0x2a3c020850d03be) (w 0xdc061810b019e 0x6a41c08195180a 0x67c32f40378032 0x128c198885a8083))) (q (q (w 0x11ec06485a30b52 0x6945f380c7082a 0x1040148147006e 0xe0460281190016) (w 0x6600c81a90dbe 0x144c0bb847703bd 0x13cc27c815a806f 0x3840ef4037806e)) (q (w 0x10600981490a26 0x2a40b780651089 0x10428683d90092 0xdc16d849d0212) (w 0xa40ca814b00de 0x12dc00c800f0026 0x1062b78a84806f 0x87c11e89b51639)))) (q (q (q (w 0x2d3c0d08d36808f 0xabc02383568093 0x11e2e988fb0c52 0x39c025c0310092) (w 0xa41dd83c3142a 0x16e0d484b70032 0x2b8c07382a500d1 0x3c0188049008e)) (q (w 0x5fc41f88810352 0x143400980e900b6 0x31da023c0190052 0xd6c00880470212) (w 0x5fc202803502f6 0x65428680e900b6 0x64014814b0026 0x12a008c1a9096e))) (q (q (w 0x13b434280e70212 0x440b6851302de 0x2c0ca81a9096e 0xa40a5800f0026) (w 0x18458e400b8032 0x30140cf8331022e 0xa400580370232 0xfc17f86dc8017)) (q (w 0x17c015819b0ede 0x1562005c0190016 0x8d458e400f8112 0x4e5a38b1c8023) (w 0x2c7200cc9271031 0x49c58e402984b6 0x20cc5ea876e806b 0x2bfc1cb40379032)))))) (q (q (q (q (q (w 0x123201fc3d10a1e 0x212c45586770606 0x1da43768762808f 0x11c00c404b8ec2) (w 0x65c65440198cee 0x1d8c2888702808f 0x1d8c142876a80b7 0xd92031c76111e6)) (q (w 0x179c327879f0caa 0x17fc032c9131162 0x60417e851280d3 0x65453b8b910946) (w 0x1ae21c887d1362 0x2ba2037c6d31865 0x3ec1d64073808a 0x28427e869480eb))) (q (q (w 0x3092046c7ad0a36 0x50c4c8409386c2 0x7e40b280728133 0x24540c780e700fa) (w 0x3542039c87d0bd2 0x39c36c409b8f86 0x210420c85dc813b 0x27442385f91162)) (q (w 0x2760a2823f028a 0x1ce5f680731639 0x2860a289a70f99 0x29640c83270f81) (w 0x17fc054c0471639 0x2b663f89b68157 0x2844d3800505fd 0x28605580ad028a)))) (q (q (q (w 0x174c32c87e90f51 0x2ac69e87c08157 0x28440c85d30cb2 0x17341fe80408143) (w 0x179c36d86d7043e 0x142c1cd8a768083 0xfc428b869509fa 0x2f542e883db082e)) (q (w 0x21b44d886870b52 0x1de43f085d310fa 0x1aa057c4390fae 0x2c7451a80b18846) (w 0xfc427180470752 0x26c42e9886d082e 0x246c669887d0d0e 0x2c01284391226))) (q (q (w 0x246c266851f07de 0x21f44898ad30d0e 0x9405781450872 0x30e29680a10016) (w 0x19743e582eb00b9 0x2b1a062c2c50622 0x236418d80c50116 0x13840238b1d0536)) (q (w 0x174c32c862912d6 0x65406188190dba 0x5144d340c38142 0x2be0058025015e) (w 0x2064062c32511a5 0xc407d80af0faa 0x2c012852d0186 0x142c31740a18142))))) (q (q (q (q (w 0x2743f040af857e 0x1a5c52e879e813b 0xf4c4c68a9b0a32 0xa640a287d70fba) (w 0x174c32c852d00e6 0x244c04e86a90246 0x1ee2039c0ab0142 0x14643d3409d9a7a)) (q (w 0xf4c256850f0d2e 0x2b467b80890b72 0x21b432c81f30532 0x2ae48986a90ba6) (w 0x1cc05580730149 0x1ce050852d0246 0x2960fc88ed1189 0xfec673839b0a6d))) (q (q (w 0x14644628695163a 0x15c433886a90ab6 0x1f7443e891307a6 0x14b43e887790246) (w 0x1cc050800b004a 0x39c60383628157 0xa6c0458a6d04f6 0x18a443680a5163a)) (q (w 0x2ac0a285d30cb2 0x2c7414d8cdc814b 0x20542e98629118a 0x2943f487d50246) (w 0x77463340a58142 0x2ae1578c250c36 0x23ea061c0a10245 0xc407d8c7f0156)))) (q (q (q (w 0x2c2e9863d004a 0x2860508073014a 0xd8c36d82910511 0x1f40a285d30cb2) (w 0xc9461281dd19d2 0x2840a28a79045a 0x18f4012803101f6 0x294061800b0ba6)) (q (w 0x87c2c040a180e6 0xa4415082871496 0xd8c39b8bf1163a 0xc9461281dd010e) (w 0x1e1c40787d51032 0x196431e80a1102a 0x29401880c30ba6 0x1cc00580250a5a))) (q (q (w 0x8c4285861c80e7 0x28604580a8810f 0x29641380690f99 0xa8c04280890ad9) (w 0x1f343cf88590542 0xa4a055c8270f3a 0x26dc07c84c3065a 0x30e56b8bed0f3e)) (q (w 0x2b5429e892b0811 0xe2c1d2828b061a 0x179c32787a88193 0x35e0398083019f) (w 0x2b2052c0a50fc1 0x4dc2fd40df81ae 0x6c1d0802b093e 0x6e039838f09e6))))))))) (q (q (q (q (q (q (q (q (w 0x38e3d880851491 0xa84151832d0bd2 0x1e7c068887d0db6 0x4dc0e08bed0f86) (w 0x115426940d18056 0x2a2c25b83a7093a 0xc9446980e7056a 0x155406880051436)) (q (w 0x37c00d80730106 0x35c05280730106 0x3ec062401b8aaa 0x9405680d1000a) (w 0x155406b80a50036 0x1ebc0ac8486800b 0x73c5ce401b89de 0x7f45148b9906d6))) (q (q (w 0x32452b84d307ba 0x289c052c8c50fbe 0x20c06487df0036 0x1dc200dc00500e6) (w 0x316340844d102e 0xc9c39d81371229 0xc9c08f40c98156 0x1d405680ab0192)) (q (w 0x1400d82e1004a 0x284090400580e6 0xeec4c388e703ba 0x144c45c842f078a) (w 0x6840ca87070dd6 0x1b940cd802b09e6 0x6e03980050016 0x9e2055c10504c1)))) (q (q (q (w 0x2c74050821f0536 0x17342b780470ace 0x179c2e986d70c52 0x2860028c050b52) (w 0x77c22780ab09a5 0x286c0e98513085a 0x65400d80a109e6 0x1b940cd80830056)) (q (w 0x6e03980050016 0xc402488d30df9 0x18544f980548143 0x22ac2d484230266) (w 0xae428986af0d8e 0x23ec0e985e70dd2 0x1de43f08c7f0e3a 0x67c0ca8555097e))) (q (q (w 0x9401880fb0dca 0xac279801b0016 0x14039819b0106 0x32654788d28157) (w 0xf443d8ae70255 0x384227821b09a6 0x74c289842d03be 0x2ac06484f31436)) (q (w 0x6c01880fb0142 0xac0d08025032a 0x2c372819b0106 0x29200dc073000a) (w 0x2b1461240a18106 0x1ba45c888ab0726 0x9403a80310092 0x2843b884310016))))) (q (q (q (q (w 0xac27986f11436 0x6c03980050336 0x76412d883c80eb 0x134c03a81df0a26) (w 0x2c0ca80a1018a 0xac27986f11436 0x1cc002819b0106 0x98c62740058036)) (q (w 0x6e2f3864f026e 0x7a203ac0f70321 0x19cc308800111b2 0xa841518a5d0bb6) (w 0x26c42f3864f15c6 0x6dc65f400190fa 0x216400789148143 0x174c3148500801f))) (q (q (w 0x1f8424987dc814b 0x7740cb8b988157 0x11e0238b1d014a 0x2b8a062c76d1189) (w 0x1f742b8829b13f6 0x179c36b86af0fc2 0x2940ee82f28193 0x11c00580c5163a)) (q (w 0x2e4112404781ae 0x228c3e1877505be 0x81c09b801b1906 0x17a44db879f12b6) (w 0x6e2e985eb10fa 0x6c08f83270459 0x179c32785b901be 0x33fa052c047000a)))) (q (q (q (w 0x4d434b84db0a32 0x8b2007c915001e 0x234c05540c5864a 0x9407d8031018a) (w 0x29402380310016 0x22bc18f40ab800a 0x96c0e984bd0ef6 0x3240ef8b1d02da)) (q (w 0x65425f86fd0e3a 0x9438280008193 0x9642a940018016 0xe4c21885410b46) (w 0x128c10b86d51216 0xac400081df02da 0xabc61281dd0192 0x23ec4d888ab0376))) (q (q (w 0x14b418a887d0dd2 0x68437880fb097e 0x17c27980c5033e 0x9401880ab0eda) (w 0x1cc05281950016 0x16fa000c005008e 0x1fe433c81dd0636 0x11e0278add0d0a)) (q (w 0x514261880f0bb5 0x1ce5d68024809f 0x21f42f480e3077d 0x7415d8086814b) (w 0x6e4138824f00a6 0xefc4518a491906 0x174c2f5887d0bd2 0x11040448858810f)))))) (q (q (q (q (q (w 0x2fa4012897901da 0x209c1958d53055e 0x179c32787e10f3a 0xc6c10385d30bd6) (w 0x6243498555136e 0x2ae58e81690522 0x27c32184e11a0d 0x40406d82b3153a)) (q (w 0x1a4c05587310666 0x1f340d881690312 0x155404380650056 0x17fc58e87ff104e) (w 0x1b5c32785110e1e 0x26dc10382910bce 0x1963f0879f0542 0x149c2a48d010a61))) (q (q (w 0x2fc42cb8a210b5a 0x20cc2b885150dc2 0x242442e86ab00ca 0x21f4375879f0bd2) (w 0x196413879d105e 0x23bc2eb81dd123d 0x285424e83930862 0x71c27e80250212)) (q (w 0x31d419785730aea 0x243454d831b18fe 0x1b1c34e86bf0b86 0x1ba42a384a30c9e) (w 0x1de43ed894d0bce 0x9204fc5a90fae 0x46442a81c709fa 0x1ca055c7150e56)))) (q (q (q (w 0x354c2e082af09fa 0x1e442ff857f038e 0x1ca062c2550a46 0x20ec23382af0ac2) (w 0x17fc2a388551aa6 0x21c015811f018a 0x17ac374869d0d8e 0xc9418d82070ba6)) (q (w 0xfdc29189b7065a 0x179c36b85cd12d6 0x15c43cf80650b52 0x148c1fb82550156) (w 0x81c19683310b9a 0x26dc4b586c70dae 0x27c2d485e70f3e 0x1362032c00100ca))) (q (q (w 0x16a44a184310046 0x3ec05f4023826a 0x62c05f40738f9a 0xb1c0224087836a) (w 0x4340fb8955062e 0x2ae1638af4813f 0x27e03e809f03e1 0x316221850f0ce5)) (q (w 0x323c251831b1355 0xa064c4530f2a 0x30a416f82a10546 0x22c432785dd06ce) (w 0x211c1b885f90bee 0x1922001c1451082 0x6c402e40d18bd2 0x19043a882ef05e2))))) (q (q (q (q (w 0x2e9c2188c0913b2 0x2bbc56e86870482 0x5a452a864906da 0x63c403807d163a) (w 0xc073854f01a2 0x417d846d0e1e 0x5143ff88270aaa 0x1940b787e11032)) (q (w 0x1f3413189b68007 0x20640a2800300bb 0x3cc2e240038fc2 0x1b6c32189b7040e) (w 0xc012879f122a 0x20640a2805d05f6 0xe03288270fc2 0x1e7c28d82730a65))) (q (q (w 0x1a7404485370d2a 0x335417640d18dd2 0x3440c880e70a9e 0x17fc2a38b1d02d2) (w 0x1f6c3ea887d0bd2 0x34624085550ef2 0x6bc28981df00b5 0x1c9408484b3096e)) (q (w 0x3440a289b70662 0x3461a7876d02de 0x39c58e809f031d 0x21f448a8bed0bd2) (w 0x23e0478b1c813f 0x19400180d1013d 0x34f447a409f8002 0x272068c5e70c9e)))) (q (q (q (w 0x26a04ec5e70c9e 0xd9469e86db065e 0x2fb4042809d0f3e 0x179c3278a9b0aaa) (w 0x17a400180d1031e 0x23204dc09f10fa 0x1f6c1cc86230a8e 0x179c36386af0fae)) (q (w 0x1ba434e887d1362 0x2bc6a9408d804a 0x2fc19780c301f2 0x1e7c1b28813101e) (w 0x2340a28141027a 0x940328555037a 0x174c2f586e90d3a 0x26c2f3864f1536))) (q (q (w 0x23617d80030002 0x2fb458e816903e1 0x23404ec91501ce 0x794160408d80ca) (w 0x1b4c61289d50286 0x1f6c3ea87b918fe 0x337a04fc0650002 0x245432186db01e6)) (q (w 0x34f419788f50f86 0x23404f879f06ca 0x193c2f488ab1536 0x942f3887d0dd2) (w 0xe03280030136 0x307415082a313c1 0x1f5c2ff857116f2 0x2a6c35787dd0fb6))))))) (q (q (q (q (q (q (w 0x50c3f085e70c9e 0x138c062408d8faa 0xf4c54a84ad099a 0x63c00e8687010a) (w 0x23448a887d0bd2 0x43bc87d50fba 0x23624080650006 0x4b4098809700b5)) (q (w 0x1fa41a784b7035e 0xc6c19887250212 0x94c0a28819136e 0x143c2c1405b811a) (w 0x10cc0da8089012f 0x1de43eb866b07a6 0x26e3ea813f0286 0x19ac0f98433012d))) (q (q (w 0x3cc07c87790fae 0x1f543ee809b122a 0x21f42f480250fb6 0x3e4150804e812f) (w 0x204c3cf8207017e 0x193c1b28a9b0f0e 0x51440c81450bce 0x16c012809704a6)) (q (w 0x13e00180650002 0x16e47a81451a7d 0x6ec05c80ff0f81 0x16c48a864304c6) (w 0x2341b28a8f022a 0x193c43e85e90902 0x27a046c04f0bce 0x47a04bc7e11536)))) (q (q (q (w 0x25c00d805b0da6 0x22ac2dc808d004a 0x21f4374864f0bd2 0xe001804f0bce) (w 0xb340848c75136d 0x136c29485a48037 0xf3c02c80b701f2 0x193c25f8087017e)) (q (w 0x9409a85e70dae 0x19400181350036 0x43ed87790fae 0x16bc52e85828037) (w 0x151c4868b791276 0x6c04e87dd0ae2 0x179c32786af1536 0x1f843bc87d700ca))) (q (q (w 0x121a00dc0010fb6 0x26da027c75109ea 0x42402781190662 0x4d422982cd0b7a) (w 0x136c1e78086809f 0x1e74417875109e6 0x13c0128135097e 0x4746a94059826e)) (q (w 0x81c05f81551036 0x17ac43e85e9136e 0x1ba434e81bd0ba6 0x149429185cc80b7) (w 0x16c5048d52810f 0x174c2f5820705f6 0x3a02dc9b70636 0x12fc05f890309e6))))) (q (q (q (q (w 0x3e374869d037a 0xb1c2ed824d03ad 0xc5c18984c303d6 0x16c00780e701f2) (w 0x12fc0de80c3163a 0x1a743cf8207027a 0xc6c48986a90dd2 0x1b5c04389b7065a)) (q (w 0x13c01280590bce 0xc0328001026e 0xabc145400f8036 0x323a027c8b10682) (w 0xd940c6831b01ce 0x114c02786510bf2 0x93c0438890809f 0x81c36b80f305be))) (q (q (w 0x26dc48a86430db6 0x13c012879f0bce 0x417d801b001e 0x2b4007c00300ca) (w 0x1e74039882e8037 0x3c1708025097e 0xe03280030002 0xf840018d3d023d)) (q (w 0x6c2f3864f026e 0x2e466f4003801e 0x190c36d8915065a 0x21c001805d04c6) (w 0x179c4db82070dae 0x194007801b0f3e 0x33c407c80508007 0x17a43768399082e)))) (q (q (q (w 0x21f434389b10ce2 0x20bc6788818801f 0x215c67882088037 0x26cc00d84a7094a) (w 0x1b5c0cd80250302 0x147c43e89b10bce 0x13e00586e90d7e 0x1ac233818708b5)) (q (w 0x2b4c67884170dda 0x1e7441788190732 0x1a1c4d885e9004a 0x1ba435f851f10fa) (w 0x16a402040598016 0x204c475878f1056 0x21f434380250fb6 0xc02780590016))) (q (q (w 0x12942c240418002 0x25345e184a700b7 0x940de80410b52 0x1a742f386d70d8e) (w 0x13c02c800b0dd2 0x2642020c0010006 0x22404289d1094e 0x9426681b5030e)) (q (w 0x129c521404f8016 0x13c2608d451722 0x26c420b84e509c6 0xe6443e86870bd2) (w 0x13a02ec00b004a 0xe6454a83d3123a 0x23ba027c00b004a 0x120c0c98991003e)))))) (q (q (q (q (q (w 0x2de200fc485094e 0x21544d585c906c2 0x1ce005830e80cb 0x23619685b105c9) (w 0x17041b085c90b0d 0xee4253854b10be 0x1e4c27284e3011a 0x1b5c2f585dd055e)) (q (w 0x174c32786af0d8e 0x1e4440988570bce 0x943ed882f1036 0xc02080010016) (w 0x6d44f5841a812f 0x173204dc399099a 0x15a407d856f0c62 0xf4c26088331722))) (q (q (w 0x105c1cc809b079e 0x19c42f485e70dae 0x209c43e86871362 0x1e4c27184e50f3a) (w 0x177436d82af043e 0x10401287e1190e 0x2c2e985eb012e 0x1314248409b8006)) (q (w 0x6040c18399036a 0x21f44d88097004a 0x2c7a04ec0030016 0xf540c380f9007e) (w 0x19c40de804f13a2 0x1ba434e887d0d0e 0x7c00580250876 0x2c01287ad07aa)))) (q (q (q (w 0x20ec2f485e70d5e 0x11f4374869d0a8e 0x27443e86870996 0xc02080970136) (w 0x20ec04e805d0002 0x1a7404b809b0a8e 0x1b5c04380030dd2 0x119c032401f8bce)) (q (w 0x1cc3d685630a5e 0x151c2f386c70d5e 0x20643c3880f007f 0x25c001819b003e) (w 0x30428786a0803f 0x64c4878491010a 0x1362020c9b10bd2 0x9409a818113d2))) (q (q (w 0x2fc402a404f8016 0x143c21a85910b06 0x64c4878491010a 0x21f44d8843d0bd2) (w 0xf3c360816c80ab 0x61c58f81b50846 0xe64027864300aa 0x20bc3f08c9709e6)) (q (w 0x940ca88270f3a 0x26c4338801f097e 0x4001800b10fa 0x8c2ba846e80ab) (w 0x1cdc04685cd009e 0x240c0a0813d09e6 0x193c00f80250fb6 0x26c42f386d70d8e))))) (q (q (q (q (w 0x4001800b10fa 0xc2011c0550b52 0x10407380fb0f6a 0xe640278643055e) (w 0x1e7441787e100aa 0x21f44d884bf004a 0xac27980010016 0x13e00f80030336)) (q (w 0x2c7c251842302d9 0x2c012819513a2 0x19c40c081830046 0xc0cd802b10fa) (w 0x21bc4154023803e 0x173424986db0ade 0x42f386d70fb6 0x8e011804f0b52))) (q (q (w 0xfa02ac05b1299 0x12fc01281bd010e 0x1ba434e85e70dae 0x7c001819b0016) (w 0x8e011804f0002 0x12340ef84a302d9 0x60426c8431089a 0x2c0128195026a)) (q (w 0x2cbc3d8405b89e6 0x30241b189fb1292 0x10403e80850826 0x17a4357819314da) (w 0x1cdc2e985eb10fa 0x193c36386d7011a 0x1b6c10f86430bce 0xc6c15083628083)))) (q (q (q (w 0x3ec07983131122 0xabc02080e71a8e 0x1cdc046805b0c86 0x1f6c40d8791075e) (w 0x1b1c32784bf004a 0x21f44d885e70dae 0x66c01580010016 0x8c041804f0006)) (q (w 0x2c3426b4001803e 0x1244251843102da 0x1542011c4f3091e 0xf3c0b684d70946) (w 0x61c58f81b50846 0x940ca83990046 0x21f44d886710016 0x66c015800109e6))) (q (q (w 0xda2000c01f0006 0x1d2001c3210546 0x42c2a7401f8112 0x109c21289908047) (w 0x13e25b82b48083 0x22ac42c81e7060d 0x7ac58e405d8dd2 0x1d611c8b1c80cb)) (q (w 0x2c72041c1f71639 0xa1c58e408783f6 0x26e11e8b1c812f 0x2c7204ec1f91639) (w 0xa9c58e409f8552 0x2be13f8b1c815b 0x25b205bc93d1639 0x9b447040bf84da)))))))) (q (q (q (q (q (w 0x30e3888b1c8183 0x2c72062c26d15d9 0x2dc458e40d1957e 0x36e5038b1c81af) (w 0x2c7206fcb3f1639 0x255458e40e1956e 0x3a63778b1c81c7 0x2c72076cc451639)) (q (w 0x91458e40f397ea 0x3fe6548b1c81ef 0x2c72081cc551639 0xe3458e41078f0a) (w 0x46e13682468217 0x2c7208ec88d1639 0x21fc58e41218fa6 0x2d605a8b1c824f))) (q (q (w 0x2c72095ca231639 0x2c0c58e412d88d2 0x4f62578b1c8277 0x2c720a0cbc51639) (w 0x45c58e41459402 0x5265b78b1c822f 0x2c720a6cb6b1639 0x81458e41558b6e)) (q (w 0x2460488b1c82b3 0x2c720adcb631639 0x1a7c58e407180e2 0x5863528b1c82bb) (w 0x2c720b2c7351639 0x11458e416f86de 0x5a60b48b1c808b 0x2c7202ec05d1639)))) (q (q (q (w 0x2c0124047808e 0xbec000869a82e3 0x155c0c283b882e7 0xa8c2b18d39011a) (w 0x242446a864f0d8e 0x179c57184a5094e 0x151c4d586eb1226 0x5d63b487650ea6)) (q (w 0x5cc0b882fb1a6e 0x77442941778002 0x5f624285d682f7 0x5de0bb80010edd) (w 0x15543ad876500d1 0x14aa034c177000a 0x4cc0f4861700ae 0x18f407e80f50a9a))) (q (q (w 0x174c47d885f1162 0x5f202bc2b71226 0x244c47d80571236 0x1d4c17d8d1502e2) (w 0x14b43b7875b056e 0x15e0348177000a 0x1863b78d1500c1 0x15c0bb800505f6)) (q (w 0x1a610684c880af 0x5dc00280570d99 0x15e0bd8306800b 0x3d613d89f3083d) (w 0x8aa07ec45908c1 0x6e405041338002 0x149c2a5885e8143 0x11ac5258a2109fa))))) (q (q (q (q (w 0xa845f88a5d038e 0x1cdc04689450a5a 0x1d4c3b2817506c6 0x469b876f0ed6) (w 0x244c46a86a905f6 0x5c42f386c70c9e 0xf92002c00502e6 0xb7c0524173843e)) (q (w 0x190c4db824f0546 0x29609b83bf0f3e 0x4de2a38d4119dd 0x5de00080050eb1) (w 0x1d41e7857d0ac9 0xa441398097036a 0x13fc372879f03ba 0x40c32f8a05004a))) (q (q (w 0x2174000876902d2 0x1c3203ac1770dd6 0x171c01281dd140a 0x151c03a876b0332) (w 0x217400087690ede 0x3472081c1770dd6 0x841cc80510576 0x177c01284ff0096)) (q (w 0x1d4c0818763008e 0x244c48d86830eca 0x26c4375885d0cde 0x1da43b7817710fa) (w 0x2eca010c0010eb6 0x94023cbe10662 0x1dbc03a876b0332 0x43b485e70d8e)))) (w 0x840bb86eb10ba 0x97 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1523743),(1,175925551767584),(2,1523767),(5,1761313),(7,299616249924855636294883360799),(8,102815948431406),(9,842268248410013742),(10,98967590600851),(12,127247485812818199500480534),(13,103371644061175398013788182),(15,1288059732145463303),(16,8486340025908174635040),(17,1035946124077326450),(18,1753174),(20,15503253550),(21,1277980),(24,12214255649),(26,1058448727105191982),(27,1053962167626129495),(31,36573806523031159744765980),(32,247615514129579599920585850886),(33,6752269527285920596103),(34,833264898251276334),(35,931000430710158001349852028958),(36,100065222271009),(37,8486488664487087161376),(38,118210587467926),(39,977399320330625047),(42,940871004143040895151692521506),(43,93698023552660209299472406),(44,69521277948752494328012826),(45,6937126360824773463583645875036187),(46,53194765430097064021450774),(47,10469916705),(48,12214198302),(49,8634058128870299459614),(50,100616656707630),(52,101716906573991),(53,62868385780973069826007071),(55,57494912166266087438690674832132268058),(56,69822255308802414006878238),(57,8120770593),(59,128650981564446),(60,7932991746888389877783),(61,127005875183751),(65,100616522227758),(67,127004801294382),(70,1711574588062638133),(71,79724190687278),(72,102813934747694),(73,93694961001327506592374815),(75,96768433111086),(76,16617195862012035563948715911994892294),(77,102815813951534),(78,127005875298350),(79,97318121644078),(80,20267261987),(81,120407060594763),(82,32040223834340083970072605),(83,842273747042017394),(84,1040433780785831982),(85,824258247879999602),(86,97318390079534),(87,97318256042030),(88,34759975013199706411245599),(90,64986515114352048893673518),(91,103915459821614),(95,1053958323831988271),(96,1035943925054070831),(97,6899902023371278147630),(98,1040440377788645423),(100,569518614692823020299321491559),(103,127006613626912),(104,1040428282355720238),(107,765704855117422638),(108,10183021592041931055122),(109,7158129427602614665262),(110,119309226369078),(111,101716235460654),(112,1058465771749982254),(113,968374537145081902),(116,128104447197230),(117,48384350765078),(118,792726452680319022),(119,117659959230487),(121,66195846802871445372493870),(122,827035228664883612133678768142),(123,842269897073451054),(126,120408469823602),(127,127005875306542),(131,58639839069340680739242030),(133,6936818037214422122542),(136,117657945956491),(137,1288114707726852110),(139,842252847998574622),(140,14429650968),(141,8633918497493259206703),(142,127008022519854),(143,12215099446),(144,1040428280677720110),(145,129208120197234),(146,8670960626971792859293),(147,1044962121572474926),(149,58639802162356029163126830),(150,810742502202130478),(151,7416487435122425118868),(153,12483207283),(155,13577857559735992901662),(157,129205166882862),(158,6973711529760827613230),(160,8670843516337842946094),(162,8486322025807008301102),(164,657605269786050590),(166,792726452881645614),(170,8671010148971480932398),(172,8486344540505536135214),(173,129205704024110),(174,7158178967747667476526),(176,127004734242862),(178,58639839069339031471800366),(180,129204898291758),(182,986407079609893021),(183,8671005642625155178542),(184,704545),(185,1072107759806235884667592343584),(186,1035894440587624478),(187,1523894),(188,544750443698991235197847158899),(191,116561924391106),(198,1288047087694594070),(199,1288047087694594062),(200,1288047087694561294),(206,8634112174271494750222),(211,10470162465),(212,10201727009),(214,1892547),(218,56630687907854),(223,873790146729820294),(225,873796743799586950),(227,14905419600110310195234),(228,873791246241448070),(230,873797843311214726),(233,119310703411353),(234,8670811987840976789619),(235,98968060395688),(237,30239187271703),(239,116562259886225),(247,11806970149549589790752),(249,1288079523354763275),(250,127006881947783),(255,11437526309087281037343),(256,120960775880785),(264,1040432681274703918),(270,1908873),(272,842273747646120104),(273,264949393471234821048244518918),(275,6899906535768945041562),(277,7852679198),(279,17531121683048928624328710),(281,581890458266291085233161035922),(315,981902925864427635),(318,8006855301975522820230),(321,12550561906),(325,120410953105522),(330,19109721492803252088451594549830238214),(331,1035948325248606362),(332,199027308847139),(334,6979706897),(335,247603725516224686323537100806),(342,12148154512),(346,83566574952471),(350,517963990832963606),(357,102816485367922),(360,102816619585650),(362,100065222066206),(363,8117540286512967712913),(364,819754100241612915),(365,120410617634973),(371,1040422778756792334),(372,120410952908914),(379,986406528108871734),(380,12081053810),(383,85770028081243),(384,98967590625448),(388,1504261105521393678),(404,7969808679346279465096),(410,15772131498),(418,4381530368342877992106098234032262),(438,873778601320824847),(441,71946777681972486200700469567958466566),(446,1630366294208208987),(453,1058472920454709362),(462,940945662838754743720752840738),(463,10469253151),(466,15503908999),(468,247614305093047990154204168202),(469,126457260597382),(471,1035907085977788447),(473,1053942376483938358),(475,130872971697813208642543630),(478,7018293122932747845498288541982746),(499,128656552321162),(500,128657491845258),(501,522480784801194034),(502,1630361895557537869),(504,1558295504352436235),(509,3948013107171844939802),(511,819738698756382743),(512,896339319089546933522122850346),(515,13577623372555369635894),(518,118211593953394),(523,104584702257691367991140371),(526,183623811153934),(528,183623408467982),(537,58829979705429),(539,119854821367883),(543,1040450824625995890),(546,6774572423133787505701352387002382),(548,118211795902578),(550,120410819158130),(552,15503663270),(558,963886882650996851),(560,14094319730),(562,15772114990),(570,14295646322),(574,50583642456090),(580,12765664862997775097882),(581,1504281445748260911),(582,1540279456911474710),(585,8121114731),(596,83568857112606),(597,8080516178031825715357),(601,968391028141899890),(611,1558296054712647754),(614,1558295504352788506),(615,6899915544067912818842),(617,1058452574858985606),(618,842266599142613106),(622,247723820377620494),(632,1040438176349503622),(637,8634062599486725767282),(639,1612415124797440030),(641,846779546632380530),(643,10551929453568162258958),(645,1823976541990764550),(652,194621209362531),(654,1787984033285242952),(655,1666451723256750181),(660,1751918947952836614),(666,128657490796574),(667,14942272545964605792262),(668,107212852961311),(671,8120623152),(686,8486484121854327742506),(689,544990536667824162),(705,224307083640913),(709,12214992928),(710,1053928080953532491),(711,21476286496),(713,896373164769245056595105497114),(719,16376283250),(720,16376021106),(725,534854175943384603354314457224),(729,127006882013353),(730,25503178860),(741,1058448728715903022),(745,432),(747,1666398390298755122),(751,103371644061227075059826710),(753,79172890517519),(755,413),(756,3514655),(767,385056),(770,10662668463157113323554),(771,3350817),(772,24696913937),(781,981902378457514098),(787,31133049948863736691679246),(788,3547439),(789,3186995),(796,36573806387904480635379734),(798,3547447),(805,3948067150367910387726),(811,118211594076249),(812,3547457),(815,80273610948638),(818,13086613519),(820,7158178972145177116786),(821,481941791085092944),(823,3481935),(824,3514703),(828,116010826260627),(831,115461271773298),(832,120410818691186),(834,69521278376613707965841523),(835,3514715),(839,842273746773524594),(845,12214075422),(846,3449191),(849,24092540976),(852,3416427),(853,3481963),(862,128649974456375),(863,3449203),(870,129208119345182),(872,58829979230234),(873,10551929453568162258970),(878,119857237147681),(881,12215058464),(884,420),(885,424),(892,70730241085215083955568755),(923,21475827753),(924,986407080079450226),(931,134152969445490),(935,842274297670320242),(938,102816619503730),(939,10551785325185745502233),(953,1288047087694594065),(972,102816753836146),(973,58830046847058),(975,393248),(987,828762947018973298),(991,1035894442466934840),(1007,120408805367922),(1021,102816619225202),(1024,108207494967683582631239770),(1025,111833681743350910123655184),(1030,6899906522572792053874),(1035,10403078258),(1041,842273747041992818),(1042,6936818044912748806259),(1046,846779546565034098),(1048,104580717454739866206322714),(1050,56524034345510701504708722),(1051,842273745968218226),(1052,65894464024291018871464051),(1057,1450016),(1058,6899902032168378056819),(1060,8634062633022300176498),(1062,8634112118189757710366),(1065,93469629595694),(1068,17594266599438),(1069,66528238829624),(1070,3481959),(1077,202317388120111),(1078,3547423),(1081,8080637785666051260531),(1086,428),(1089,101167352135703),(1092,118210050547826),(1097,1396182408629731366),(1101,66498484158208914712928410),(1102,66528171720760),(1109,3449143),(1111,707150362641645626),(1116,3481903),(1119,14765744323),(1121,950359589014364275),(1123,981902379061796978),(1127,463901001410535438),(1128,986406525491798130),(1130,3416445),(1131,129205167022126),(1132,21475295279),(1133,8633895941007986835498),(1134,14430003350),(1138,13208413755560050876454),(1144,8120623151),(1146,8043618185727237677083),(1149,30790016974870),(1150,7748434218219788238904),(1154,544983387359035417),(1156,3481969),(1161,416),(1162,17594266632214),(1168,119311374540934),(1173,15771852939),(1174,15771754635),(1176,15503925446),(1191,1053962721878532243),(1196,13872496542212252172313),(1198,13872933445806295253082),(1203,100617260679225),(1215,66524144861216),(1216,100616656593031),(1226,7181041681),(1228,7181303856),(1237,66527366414392),(1240,3514711),(1243,458784),(1247,409845160357371918),(1248,118761685926023),(1253,1950125162796302374),(1255,96768432914478),(1258,11437373169657520209951),(1265,1558304301049438237),(1272,96768164479022),(1276,15771476043),(1277,14021182887209833275440),(1285,2028466291749552949036331521163270),(1294,1378133375638200343),(1298,534855084556336815274632355976),(1301,16443408573),(1307,25503178859),(1309,63229100089386),(1311,968376736504135827),(1340,17044175241230),(1343,15638143153),(1347,7453326878971850571822),(1349,118210788794518),(1351,12215058489),(1353,199018785882154),(1355,202315508850736),(1361,102816485294234),(1381,972895730300936330),(1383,103915862720668),(1384,103915862761628),(1385,517964540790104090),(1387,25840670990358),(1405,63779392602162),(1411,1693419988063158328),(1420,12765664862997775466522),(1421,9664061455),(1423,1504258906229702670),(1424,1053908291220725859),(1435,96767157788718),(1437,127007955665030),(1438,14497112150),(1441,1053962723422060682),(1451,8634062633022300250250),(1453,8634112154473641828406),(1454,435806883542358030672054009992),(1459,15704367134),(1469,1657391190574424111),(1472,7158165463545855164550),(1476,15638143144),(1480,47834259308566),(1489,128658296356969),(1490,3758481440),(1493,12322888959833321889823),(1494,968375087236792473),(1497,1693479911446478878),(1504,100063410806838),(1510,990912328102273181),(1514,517972787127312415),(1519,7859263322892843270280),(1522,15772033194),(1524,968375087236792467),(1526,25840670990362),(1531,916146359718112981084990226462),(1537,1053941280395296874),(1538,10201530401),(1540,11409670193),(1548,1035926881885814886),(1550,59380809293866),(1554,11437373169657520111647),(1563,126454038577185),(1567,118761685672083),(1577,119857237680263),(1581,3221479453),(1586,127007955402791),(1588,968376736571383955),(1589,101717040857265),(1602,981883686357368922),(1611,85769960300575),(1617,127005875380393),(1618,1914121654074990606),(1619,7158178974346951868550),(1649,13355960682153648021546),(1651,1504242962169978911),(1653,11141234737),(1656,12618090917005437362198),(1661,819734300642762767),(1666,343),(1674,100063678767134),(1687,9866182799),(1691,12214280222),(1692,1693479911513587742),(1694,175929981067296),(1696,9664077854),(1697,262161),(1699,1035927976699158551),(1700,1540347076943732758),(1702,12618608874393092939858),(1706,10201014302),(1707,968374537144442910)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2575824 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x39c02580470bbd 0x21f436389b10042 0x5dc000876f0bce 0x4246aa89b68043) (w 0x1e7a023c76f0192 0x7743ef814919d6 0x182437a804709fe 0x1bac2a3890910ba)) (q (w 0x840bb80010ede 0x12e0008768808f 0x1b440524047808e 0x47c3e088f50e76) (w 0x143dc87c30eb2 0x5cc6044047808e 0x8c0a4879f0542 0x174c3b2875b000a))) (q (q (w 0x355425489aa8047 0x1edc0a440518ede 0x5d43cf831b19d6 0x9427f81dd00a2) (w 0x217430486f50046 0x1dbc37585471212 0x12c02380210002 0x33c3ac40218bfe)) (q (w 0x6b40108001000a 0x138c1ce40218042 0x242446a864f06c2 0x179c03981750ac6) (w 0x57c01f86eb1226 0x1d4c3b7817100be 0x8e00087690eca 0x1b5c09980551765)))) (q (q (q (w 0x5c42f380730d8e 0x1da43a980210ede 0x8e01080230002 0x1b3400280a90061) (w 0xfe01080010046 0x13a40d585750c09 0x2341ce833113f6 0xa6c1b185630e6e)) (q (w 0x1abc36386d7007e 0x1dbc2f380730c9e 0x43b287530042 0x11440384047812a) (w 0x14018809d0152 0x27ea002c0010042 0x1414d836316ce 0x179c48488d50c9e))) (q (q (w 0x1dbc02386eb1226 0xb9a002c0230002 0xfc58d86eb194a 0x1bd42148d410046) (w 0x1daa010c001000a 0x350437a8021132a 0xc5a000c001000a 0x21ca002c1050106)) (q (w 0x2010c4df0182 0x44c32f4023867a 0x201fc001108a 0x28ec417404788ca) (w 0x2e8c35e8b068097 0x179c36387c91066 0x30c4618b4280ab 0x1c60008aa306ae))))) (q (q (q (q (w 0x203ac2c30001 0xd64000408d8596 0x29611d8000812b 0x2054c2430001) (w 0x19a400040c991ae 0x40e0a98000819f 0x2089c1510001 0xd340004133829e)) (q (w 0x53e1a480008293 0x20a5c14b0001 0xd440004147828e 0x54e1aa800082a3) (w 0x20b9c3530001 0xb44000417586ae 0x46008800082ef 0x204dc09b0001))) (q (q (w 0xd1c000417b859e 0x60e1ad800082fb 0x20c2c023115d 0x1a3c00041898cfe) (w 0x2fe05f80008317 0x20c9c4d50001 0x8c11740c38186 0x3860708000832f)) (q (w 0x20ccc0231439 0x88400040138026 0x68e11380008343 0x20d2ca870001) (w 0x1d3c00041b18e8e 0x6ee3aa8000836f 0x20dec7990001 0x3dc00040f381e6)))) (q (q (q (w 0x706634800081ef 0x20e2c7fb0001 0x41c00041cb901a 0x42e0858000820f) (w 0x208dc11b0001 0x28fc00041d9979a 0x79e411800083cb 0x2095c12b0001)) (q (w 0x172c00041e9904a 0x4ee09d800083d7 0x20f6c94f0001 0x4f400041f18956) (w 0x5060a08000827b 0x20fbc82d0001 0x20d400041f9899e 0x7f641b800083f7))) (q (q (w 0x2101c8450001 0x22240004117822e 0x8264638000840b 0x20aac1550001) (w 0x564000420d8506 0x84e551800082b3 0x2048c0910001 0x574000415b82b6)) (q (w 0x5e60bc800082bb 0x20b2c1650001 0x494000421785b6 0x8666538000824b) (w 0x2053c0a70001 0xd4000421b8466 0x8e0118372806b 0x20eac1d50001)))))) (q (q (q (q (q (w 0x350c37d40018a06 0x2ec5ad859a8443 0x3f205cc0f10172 0x20ca05dc15d019e) (w 0x52442440cf9526 0x27c0a640f18516 0x536099802a81fb 0x8965ad8bc10b29)) (q (w 0x20ba113c1d106bd 0x3ca114c5a91642 0x7e40e0422d9086 0x20e456541c183ca) (w 0x224c3e341e58072 0x28ec3e3422f91ca 0x33c21b88328463 0x8d649580e08467))) (q (q (w 0x1a14429800703c9 0x63c01280e700fa 0x174c436806f122a 0x1d62003c87d0d0e) (w 0x8d440041e592fe 0x30c07042378872 0x60c18040e1846a 0x2eca0f8c1f1012a)) (q (w 0x2d5c0ae42399a2a 0x34f4025423b8192 0x193c35f822500aa 0x2d0c2f386e90862) (w 0x30e061821f0192 0x30e061813b00e1 0x4ee02a84930095 0x4b205dc09b0175)))) (q (q (q (w 0x4c4e788530416 0x73c0a240138426 0x136c279835f15a2 0x5d4109801300ce) (w 0x64c0e18165025b 0x2ee06180bb02ea 0x5cc0b2ca2b0b41 0x136a0e1c0c30d02)) (q (w 0x15c42af83cf0b6a 0x193c36b86ab03de 0x3b414885e70dd6 0x87c0e1808d0602) (w 0x30c02380bb0022 0x141c2038d468387 0x179c35782d50322 0x646047887d0bd2))) (q (q (w 0x2ec0e1807d0122 0x70e06182e9004a 0x564009807d0321 0xba401280bb0386) (w 0x28ec3b540bb8186 0x28ec40a40c38ed2 0x15c42ae41919026 0x70e070821f00aa)) (q (w 0x1da43b58ce30ec5 0x70e05d81c2839f 0x2ec070849300a9 0x236a0e1c1c302b2) (w 0x7c01141a5834a 0x7744f8402381f6 0x8e283802300fa 0x8c0d2c1a50f81))))) (q (q (q (q (w 0x87c0ae8205004a 0x7be04d80c907d2 0x1e20bec17d02c9 0x2cdc076805d0066) (w 0x42c0b982af034a 0x87c206844902fa 0x17a40f7809b07d2 0x70c06485d310fa)) (q (w 0x17a4011405d8176 0x69401285d310fa 0xfa410f81c300ba 0x8e04d80c90176) (w 0x1dac3b18b671839 0x1742c7802280bb 0x87c05d85e70c9e 0x278c39d40238192))) (q (q (w 0x1e63e0811f0f92 0x179c32780ed9a7a 0x11c34d887d0d0e 0x8e01181590176) (w 0x1c2205dc2310f91 0x2702085c70b1476 0xf40d985ab17be 0x39c15a84b70216)) (q (w 0x21f42f489150ee6 0x2ec06186d3004a 0xa7a05dc87d0bd2 0x2ec0ae410b87ae) (w 0x87c09a81330226 0x8ba0d2c0c90046 0x154025859303b6 0x21742e9863d0322)))) (q (q (q (w 0x2454200887d0d0e 0x1bac35581cf026a 0x8c10f80c9034a 0x70e5f280f2834b) (w 0x7320edcd3d0bc5 0xd7c5458329005a 0x9425b81db0366 0x39c0c786d3056a)) (q (w 0x7be1d987cc83b7 0x1f40f780b703b5 0x1d5c06c40b7831e 0x9440f7816702c6) (w 0x14c29481970bde 0xb740e680bb0372 0x2e400e80b703d2 0x40c09a818f122a))) (q (q (w 0x179c2f9864f0226 0x1ba435f887d0bd2 0x4cc01581a50386 0x8e43b7401d8046) (w 0x179c363801d00a7 0x12740698006803b 0x1a1c2f4806f004a 0x38448a80e710fa)) (q (w 0x9415a84b7026a 0x4d40378079122a 0x1a1c2f481a50046 0x14c00e80e110fa) (w 0x25a003c5e70d8e 0xd7a00ec215041e 0x1b4c67d40b7855a 0x51c11340b9831e))))))) (q (q (q (q (q (q (w 0x5bc0a080db028a 0x2ee01188430192 0x3bc0d9803d16b9 0x9405c818d011e) (w 0x1dbc68a8364807b 0x2e42c7803c8173 0x174c2f48659007b 0x44078815d10fa)) (q (w 0x4cc05d8007026a 0x8b401181130206 0xca417c40b98046 0x12dc54581af005a) (w 0xb648a80e7056a 0xb43b185350999 0x55c0ae8431023e 0x21f4343820508c2))) (q (q (w 0xb60a4809b026a 0x1a1c2f486d300f1 0x17206cc02510fa 0x1c01680d9043e) (w 0x8c09a80bb0172 0x3860b28150805b 0xe6083803910a5 0xeac0978c6b139d)) (q (w 0x53c01c8c5301ca 0x2a2c25980e1011a 0x39c03e8079056a 0x1a1c2f48915031e) (w 0xb4011813510fa 0x1c05d82050172 0x169c69b8d38805b 0x14d426684310b3e)))) (q (q (q (w 0x1a1c003802d0ec6 0x2e42f386c710fa 0x1e05d8023026a 0x13fc0ee8ceb03c9) (w 0x1dbc29a81b500fa 0x1c01280d90ed2 0x2ec05c86eb10ba 0x17a003c023026a)) (q (w 0x7fc5fb40238266 0x1c410f813a805b 0x2f540c84039808e 0x1c0b881cf00aa) (w 0xe402386eb0d56 0x5d4157802c80e3 0xe4038821f02b2 0x18f4003803102e2))) (q (q (w 0x11c37486bf0ba6 0x69c0cd8116805b 0x266201cc1330056 0x77402a8ceb0826) (w 0x29e4192807d184a 0x8dc07d80591722 0xb409a80391062 0x1bac343863d10ba)) (q (w 0x5c4005887d0ba6 0xb602380070062 0x26c0be889b07cd 0x128c6828d4c80ab) (w 0x4b41f383f90a26 0x764218805502a6 0x65434084f3042e 0xb4023805f02e2))))) (q (q (q (q (w 0x45c09b4055800e 0xc02038c7690ede 0x2e6008815d01fa 0x12405c832502b1) (w 0x186c157808d13aa 0x18f43578071041a 0x2c02a85d30bce 0x11c003803102e2)) (q (w 0x52402b4049805a 0x29e403e861b055e 0x18f4357807101f6 0x4cc0a385d30bce) (w 0xb4024813500be 0x2c0b88031008e 0x18c3b44007800e 0x33c45ea882a805b))) (q (q (w 0xdf460140498322 0x2c6202acc851832 0x86202bcad30b1a 0x5a401a81eb125a) (w 0x40c2694035800e 0xd400381690226 0x46201ac035046a 0x26dc18d8331175a)) (q (w 0x166c1148afa80c7 0x2d0c0718431055e 0x1ba435f809b0476 0x289205cc00705d2) (w 0xeac03283c103e2 0x42425b8a8b062e 0xc6c1988119000a 0x2e40ac8153136e)))) (q (q (q (w 0x2e6003800b052e 0x7b433c81f90631 0x44003815d0432 0x2ee01a809b1686) (w 0x2ec00486f90389 0xd405c80070136 0x1be403380128177 0x79c0ba817b10e6)) (q (w 0x1c01a80b90176 0x2e64b389b680cf 0x43403a80450255 0x1c041827701c6) (w 0x1140e0815c808b 0x1c04d801100ce 0x7dc23a817c808b 0x116003804502ee))) (q (q (w 0x71c4df80890a15 0x15409e82dd0056 0x19405782070542 0x7cc05c89b70f3e) (w 0xa6443e85e90022 0x87c0c886eb0d56 0x109c007829480cb 0x3e40ce84cd00b2)) (q (w 0x12421c81870302 0x21f434389b102e2 0x64437586ab0532 0x12637486bf0a3e) (w 0x1afc28f821f00ca 0x2e2032c2090dd2 0x105c0ae81710106 0x6440b980650166)))))) (q (q (q (q (q (w 0x21f434389b10bd2 0x1960038209043e 0x67203ac8030e01 0x12203fc07f0852) (w 0x17a40c88171082e 0x12643e86871362 0x11410480650059 0x19601a800700ce)) (q (w 0x68410c80fd00e9 0x1afc03f8065055e 0x114104802d0dd2 0x1c01a80110136) (w 0x424342404580ce 0xc6c1988119000a 0x2c031817b136e 0x682002c1e702b2))) (q (q (w 0x862031c09f015a 0x18c07b80970106 0x5d4157807f00ea 0x1ba435f8005005a) (w 0xd4033804503ce 0x2fa45c04005800e 0x39c18c404581c6 0x5740418039122a)) (q (w 0x140a481350226 0xd4003821f0186 0x12e025883280c7 0xc2c06986570f7d) (w 0x2d4022815d0636 0x52404d800701c6 0x20c18c4045800a 0x39c17f814702ba)))) (q (q (q (w 0x12c0228049122a 0x4d406180630322 0x1c0028149043e 0x205c0e54045806a) (w 0x26c0038045038a 0x141168045800a 0xb2024c0050072 0x220c48a402d9aae)) (q (w 0x19641b2831b005a 0x12400281350ba6 0x6a2016c007006a 0x1540e480d70086) (w 0x1c0b580950306 0x52c0a38195006a 0x66c0158151000a 0x114024802d00e2))) (q (q (w 0x1bac35585e70d5e 0x1f4429402d806a 0x10e43e85e9031e 0x10a024c22b1099) (w 0x1b4440440438106 0xac342880100ae 0x10c10c81030296 0x11409a891501ce)) (q (w 0x1bac42e887d0d0e 0xabc024800502f6 0x10e0038035005a 0xe411b85d700b1) (w 0x124021800b02e2 0x217435f802d055e 0x1409a86eb0dd2 0x11d40704005806a))))) (q (q (q (q (w 0x114003800502ee 0x1e014815c800b 0x7c085402d800a 0xa84413879d019e) (w 0x1e7c69e86bd063a 0x1a6c0f78003136e 0x196443e85e9043e 0x7ac37586ab0ba6)) (q (w 0x3092001c02d0166 0x1dc00fc32518ca 0xd60b8800b000a 0x1dbc06780a3192d) (w 0x8ca01ac1eb006a 0x1401a805d003e 0x1aac2e9863d043e 0x5c400581eb0dd6))) (q (q (w 0xb400480030062 0x162c14881208007 0x3b411940098f3e 0x1aac004815d09f6) (w 0x174c37586870cb2 0x7ac04d821f10fa 0x26001869b000a 0x5cc02f809505f1)) (q (w 0xe0ba80030012 0xad401284b7187d 0x1e419288fb13aa 0x3545a1823300ba) (w 0x1a1c31e86ab005a 0xabc43e85d30dd6 0x324001809b043e 0x7e09481a88013)))) (q (q (q (w 0x4c0488d3d03dd 0x11c2e986590012 0x60c1cf8116805b 0x4c10180151a5e) (w 0xb400481530426 0x31c066801e802b 0x37c00e82d9013e 0x65400a81d101a2)) (q (w 0x240018005005a 0x174c4e58220802b 0x7740488003055e 0x21c0df801301ee) (w 0x97c0c98005012e 0x7e00a800902a6 0xa44567897f023d 0x23400f81d701a2))) (q (q (w 0x4c04881530006 0x7e0028009002a 0x6a401989210689 0x37c00e809f0b66) (w 0x17c0c181d701a2 0x4c00f81950016 0x540c9808d02a6 0xe00280030012)) (q (w 0x1f0439d81390da1 0x1a004c7590f92 0xc003c0050226 0x17402789148027) (w 0x32c069849d01ba 0x4d4002811d02ba 0x4c0648003043e 0x940378830802b)))))))) (q (q (q (q (q (q (q (w 0x17a43438013002a 0x324001813510fa 0x30940ee81608027 0x3ec53c807d064a) (w 0x18f40038831006e 0xc443e85d30d0e 0x4d4002801302e2 0x2e22003c0c90006)) (q (w 0x1ce4468812701d2 0x63c03e803a8027 0x21f448a85e901ce 0x44c009815c802b) (w 0x5402e4013800a 0x21c09383a7043a 0x57200ac0c9043e 0x4d40098015102e))) (q (q (w 0x4e00380050006 0x4cc089803d02b9 0x17a409a809b0022 0x4c2e9865910fa) (w 0x36402e40118006 0x87c09a80130022 0x186a008c0c90006 0x8c0a4800b028e)) (q (w 0x1c008805f0006 0x44c2788004800f 0x2da008c0030206 0xab40f4401384be) (w 0x3cc00881550026 0x1c00180050266 0x4411a80028023 0xa41b6803e8023)))) (q (q (q (w 0x44c081887d0bd2 0x4e0038003000a 0x140a3814b09e1 0x5462d802a802b) (w 0x1f408e89cf0522 0x14037818f004a 0x4c0038003026a 0x4443e86870bd2)) (q (w 0x47400a8732803b 0x1d8c41880250da2 0x21f4343801d0ed6 0x4d400280110026) (w 0xef40c240118006 0x4e09a81470296 0x29e4089810306d9 0x45c24480fb0dba))) (q (q (w 0x4d400981a70056 0xa443e868702e2 0xc40018005008e 0x205c06d40118022) (w 0x210c0018011000e 0xce453f81308027 0x6a415685b30a82 0x23c0178033004e)) (q (w 0x5406d808710a6 0x4c0ca805f028e 0x1c00880050006 0x114465182108007) (w 0x14001809d01fe 0x233a002c5ff0007 0x20ba003c29b0116 0xa6c01880070a7e))))) (q (q (q (q (w 0x179c363800500a6 0x22e413c40078006 0x22ac04940118dd6 0x565f680028027) (w 0x22c2e983b715ad 0x21aa00ec0030536 0x31200fc5210a46 0x230c0ba830103ea)) (q (w 0x2e440ea80950726 0x85c279843102f2 0x3ec0ca802b0266 0x66c00181710062) (w 0x23c440c4023800a 0x138410040258006 0xe6c14a84c7083a 0x10e420b8b910762))) (q (q (w 0x17a40ca808b004a 0x21f434389b10ce2 0x7c2e986290142 0x128c00185e70d5e) (w 0x5c407d86e90032 0x1401880230033 0x1b410140238a5a 0x13cc05f81d90df2)) (q (w 0xc0158133042e 0x140cd80230016 0x14b400280310032 0x11141f984c68033) (w 0x8e1cd83a91416 0x1072003c019000d 0x660b684230116 0x10c40ca848d0946)))) (q (q (q (w 0x13cc0ec83cf042e 0x5c443e89b10ce2 0x108c4988512804b 0x654673841d0726) (w 0x19c40128187079e 0xac27981d910fa 0x9600180050336 0x1cb2013c39f0009)) (q (w 0x5c4005895d17aa 0x87c19a81508053 0xa41f58011055e 0x301439285a90536) (w 0x67c0b885e70d8e 0x68c4c08b3a8053 0x1ec0c2402b8016 0x9ec10f81dd0056))) (q (q (w 0x174c314829b0022 0xa5423384c68057 0x2e441d8839b0046 0x21f43438671057a) (w 0x2c422240238872 0x11f414a84e3072a 0x8c0c080f9099a 0xac21c841707e2)) (q (w 0x19c42f4852d0052 0x28443e86871362 0x1afc28f85d30c52 0x9c00581710dd2) (w 0x140038003004a 0x62012c0030116 0x30422e83cf08e2 0x9c09982170042)))))) (q (q (q (q (q (w 0x2c0ca887d0ce2 0xc0128007000a 0x2eac4fc8b7a800f 0x2c40988011032) (w 0x60402c401982e2 0x5c443e89b10036 0x3e414a84cc8037 0x3c01180730302)) (q (w 0x10e420b83f10036 0x19c42f4808b0032 0x1abc43e86871362 0x1afc28f869d0bce) (w 0x18a4050800b0dd2 0x9400381710ba6 0xe72003c003000a 0x1ccc11585cf09d2))) (q (q (w 0x174c32c829b0ea6 0xc2f386d70d5e 0x2562007c0070ede 0x663b787131aaa) (w 0x180c28e8583152d 0x664246401b8c0e 0x129421a889d15f6 0x26c4300862b0036)) (q (w 0x6e2f386af10fa 0x20421480f50c11 0x6408a801b0356 0x1cc007815f0456) (w 0x19c414d87650ede 0x1abc2e9862910fa 0xc00385e70d8e 0x6aa00cc00502e2)))) (q (q (q (w 0x3c0af822b0036 0x151c0398115053a 0xa6c3b2876f00a2 0x1da400281710006) (w 0x42003c0070032 0x814087400f8536 0xa008c3a50716 0x1c366801995ae)) (q (w 0x1a0421f82d68037 0x6a409984f3024a 0x1c091819500be 0x1c00880ef0036) (w 0x6e5d280028023 0x301461b83990c71 0x5c401880ef151e 0xc00886e30016))) (q (q (w 0x410d83348023 0x11840de8679036e 0x6008800702ee 0x2b5a008c0ef0031) (w 0x47c004401987fe 0x4003801905ee 0xfb2004c0110006 0x108434a83a90a32)) (q (w 0xf4c29b83090286 0x309439281e10866 0x18f435480bd00b6 0x29e447d86711362) (w 0x21f42e989130c96 0x13740cf87270e5a 0x6a4077808b151e 0x2c0b8805f0062))))) (q (q (q (q (w 0xc00080070012 0x1c4c191801a8013 0x352447e40118eb2 0x241443e82af1362) (w 0x5c40778c050952 0x1d6419180110016 0x2600380090e26 0x2c00e8d571749)) (q (w 0x2400381770006 0x7f4088811a8023 0x6600381770006 0x53439683fb0e49) (w 0x540b8819f0336 0x4400c81350006 0x6c2000c0010012 0x3554254885b0b4e))) (q (q (w 0x4400087610ede 0x492000c0070012 0xa6c351400989ee 0x4140fd401189fe) (w 0x5600080070202 0x62c18980ab00d1 0x29c05480a5002a 0x56000800702ee)) (q (w 0x2c6c14d8627075d 0xeec21181df0a76 0x74c0bf816d078a 0xc09980090d02) (w 0x540188171032a 0x1c002805f0002 0xc478882e8003 0x5401880010246)))) (q (q (q (w 0x6002800700be 0x22c3748013119d 0xc00081e302e2 0x1c02f80150062) (w 0x78c0084001800a 0x436687691a6e 0x2c02f80150062 0x60038003000a)) (q (w 0x122a004c0070375 0x128c0b6842303be 0xf3c37580eb0cde 0x85c0ec8431089a) (w 0x17c0ca817109e6 0x2e0018007000a 0xc8418e81e10445 0x236413c827b0d7a))) (q (q (w 0x22e4327813f0536 0x179c357801f0dd6 0x3ec000800314f2 0x4600281710062) (w 0x4440c832511b1 0x3ec00585e70c9e 0xc002803102e2 0xc03080030116)) (q (w 0x4cc0f881f68017 0x87c00780028023 0x22c002805f014e 0xe00580070006) (w 0x2410f801100b9 0x1c002805f014e 0x600180010016 0xde40004003801a))))))) (q (q (q (w 0x1e00b8000800b 0x2004c77d0001 0x6b4000400b8fda 0x3e0b885fe801b) (w 0x2643cd846701d5 0x109c212839b0752 0x29e418484210286 0x105c33880fb07a6)) (q (w 0x21f434389b10bd2 0x233a008c00b0012 0x1ac3f440138536 0x2c7c29c8423042e) (w 0x62400785ff0732 0x21f433880130f7a 0x1d7c00687f30cca 0x22fa007c0050002))) (q (q (w 0x40ad87f7146e 0x39c02683fe8027 0x440b887e510b2 0x2cf2008c00105f6) (w 0x1c3f288dd04fa 0x2e42001c0010006 0x3ec1cc866b0082 0x4404280890006)) (q (w 0x1fa40ad87f705f6 0x1d7c48988d50026 0xe00080090016 0xc3de837d0311) (w 0x1aa446a80130fd2 0x3c0ad87f71226 0x14000800d0fe6 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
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
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h30 h31 h32 h39 h55 h56 h59 h61 h62 h79 h95 h96 h112 h113 h126 h128
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u48 := (R u112 Z2435 112)
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u124 := (R u128 (R u127 (R u112 Z3296 112) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2575824 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4114,(R u1 Z9 1),(R u1 Z9 1)⟩,Z966,(R u98 Z1942 98),Z3469⟩,⟨(R u39 Z310 39),Z1158,Z2170,Z3733⟩,⟨Z541,(R (R Z1363 u31 31) u59 59),(R u63 (R u39 Z2396 39) 63),Z3907⟩,⟨Z725,(R u98 Z1731 98),(R u56 Z2875 56),Z3992⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4144,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1025,(R (R u39 Z1984 39) u55 55),Z3536⟩,⟨Z392,(R u56 (R u32 Z1197 32) 56),(R (R Z2222 u111 111) u123 123),Z3791⟩,⟨Z600,(R u32 Z1399 32),(R u34 (R u18 Z2557 18) 34),Z3927⟩,⟨(R u32 Z785 32),Z1780,(R (R (R Z2960 u113 113) u123 123) u125 125),Z4017⟩⟩,⟨⟨Z174,Z1065,Z2086,Z3589⟩,⟨(R u1 Z426 1),Z1260,Z2281,Z3848⟩,⟨Z632,(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R Z2645 u119 119) u123 123),Z3948⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1829 98),(R (R Z3092 u59 59) u64 64),Z4040⟩⟩,⟨⟨(R u65 Z227 65),(R u82 Z1114 82),Z2117,Z3639⟩,⟨Z498,(R u18 Z1297 18),Z2329,Z3879⟩,⟨Z675,(R u32 Z1623 32),(R (R Z2726 u55 55) u61 61),(R Z3970 u79 79)⟩,⟨Z934,Z1888,Z3327,(R Z4063 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4119,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z985 18),(R u98 Z1950 98),Z3488⟩,⟨(R u39 Z318 39),(R Z1178 u119 119),Z2185,Z3745⟩,⟨Z548,Z1369,(R u63 (R u39 Z2402 39) 63),Z3912⟩,⟨Z731,(R u98 Z1737 98),(R (R u56 (R Z2883 u55 55) 56) u64 64),Z3998⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4150 u124 124),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1038,(R u56 (R u39 Z2021 39) 56),Z3543⟩,⟨Z401,Z1214,Z2233,Z3803⟩,⟨Z612,Z1404,(R u98 (R u82 Z2586 82) 98),Z3933⟩,⟨(R u32 Z794 32),(R Z1794 u103 103),(R u62 Z2966 62),Z4023⟩⟩,⟨⟨Z185,Z1074,Z2093,Z3595⟩,⟨(R u65 Z441 65),Z1267,(R Z2299 u61 61),Z3859⟩,⟨Z651,Z1479,(R u56 Z2653 56),Z3954⟩,⟨(R u82 Z901 82),(R u98 Z1839 98),(R u62 Z3194 62),Z4045⟩⟩,⟨⟨(R u65 Z237 65),(R u82 Z1121 82),(R u34 Z2131 34),Z3670⟩,⟨Z515,(R u82 Z1319 82),(R u62 Z2348 62),Z3883⟩,⟨Z700,(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R Z2750 u119 119) u125 125),(R Z3975 u79 79)⟩,⟨Z940,(R Z1904 u103 103),Z3337,Z4084⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4126,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1000 82),(R u39 Z1962 39),Z3495⟩,⟨(R (R Z348 u79 79) u103 103),Z1182,(R Z2196 u59 59),Z3765⟩,⟨(R Z560 u79 79),(R (R Z1389 u95 95) u123 123),(R u128 (R u112 Z2480 112) 128),Z3918⟩,⟨(R Z749 u31 31),(R u98 (R Z1745 u66 66) 98),Z2922,Z4005⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4159,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1046,Z2064,Z3561⟩,⟨Z405,Z1236,(R u112 Z2250 112),Z3827⟩,⟨Z616,(R u32 Z1413 32),(R (R Z2615 u55 55) u59 59),(R Z3938 u124 124)⟩,⟨(R u112 Z818 112),(R u34 Z1801 34),(R u62 Z2978 62),Z4028⟩⟩,⟨⟨(R u1 Z205 1),(R u18 Z1082 18),Z2100,Z3615⟩,⟨(R u65 Z449 65),Z1274,Z2309,Z3864⟩,⟨Z663,(R (R Z1495 u95 95) u125 125),(R Z2696 u120 120),(R Z3959 u124 124)⟩,⟨(R u82 Z907 82),(R u39 Z1854 39),(R (R u62 (R (R Z3201 u30 30) u61 61) 62) u64 64),Z4052⟩⟩,⟨⟨Z276,Z1132,(R u98 Z2145 98),Z3686⟩,⟨Z524,(R u82 Z1328 82),(R u112 Z2357 112),Z3895⟩,⟨Z715,(R u34 (R u1 Z1668 1) 34),(R u62 (R u56 Z2755 56) 62),Z3981⟩,⟨Z951,(R u34 Z1911 34),Z3424,Z4091⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),(R Z4131 u124 124),(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u82 Z1010 82),(R u39 Z1973 39),Z3517⟩,⟨Z382,(R u56 Z1189 56),(R (R Z2217 u111 111) u123 123),Z3784⟩,⟨Z578,(R (R Z1393 u95 95) u123 123),Z2512,Z3922⟩,⟨Z779,(R u39 Z1763 39),(R (R Z2935 u59 59) u61 61),Z4011⟩⟩,⟨⟨(R u65 Z130 65),Z1053,Z2076,Z3577⟩,⟨(R u1 Z420 1),Z1251,Z2258,Z3832⟩,⟨Z622,(R (R Z1442 u96 96) u124 124),Z2630,Z3943⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1813 34),(R (R Z3017 u124 124) u126 126),Z4034⟩⟩,⟨⟨(R u1 Z212 1),(R u82 Z1107 82),Z2109,Z3619⟩,⟨(R Z483 u2 2),Z1285,(R (R Z2325 u111 111) u125 125),Z3874⟩,⟨(R Z667 u79 79),Z1532,Z2719,(R Z3964 u79 79)⟩,⟨(R u82 Z914 82),Z1872,Z3319,Z4058⟩⟩,⟨⟨(R Z296 u66 66),(R (R Z1153 u31 31) u55 55),(R u98 Z2154 98),Z3721⟩,⟨Z530,(R u82 Z1334 82),(R u112 Z2368 112),Z3900⟩,⟨Z720,(R u98 (R u65 Z1694 65) 98),(R (R Z2800 u120 120) u126 126),Z3985⟩,⟨Z961,(R u98 Z1932 98),Z3462,Z4097⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4116,(R u1 Z12 1),(R u1 Z12 1)⟩,Z967,(R u98 Z1943 98),Z3471⟩,⟨Z314,Z1167,Z2172,Z3735⟩,⟨Z542,(R (R Z1364 u31 31) u59 59),(R u63 Z2398 63),Z3908⟩,⟨Z726,(R u98 Z1732 98),(R u56 Z2878 56),Z3995⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4147,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1027,Z2011,Z3539⟩,⟨Z395,(R u56 (R u32 Z1200 32) 56),Z2223,Z3792⟩,⟨Z606,(R u32 Z1400 32),(R u34 (R u18 Z2560 18) 34),Z3929⟩,⟨Z788,Z1781,(R (R Z2961 u123 123) u125 125),Z4018⟩⟩,⟨⟨Z175,Z1069,Z2088,Z3591⟩,⟨(R u65 Z434 65),Z1262,Z2287,Z3849⟩,⟨Z633,(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R (R Z2646 u113 113) u119 119) u123 123),Z3950⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1836 98),(R (R Z3093 u59 59) u64 64),Z4042⟩⟩,⟨⟨(R u65 Z231 65),(R u82 Z1115 82),(R u34 Z2119 34),Z3641⟩,⟨(R Z509 u66 66),(R u18 Z1303 18),(R u62 Z2335 62),Z3880⟩,⟨(R Z692 u30 30),(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64),Z2736,(R Z3971 u79 79)⟩,⟨Z935,Z1898,Z3328,Z4081⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4121,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z997 82),Z1955,Z3489⟩,⟨(R u39 Z320 39),(R (R Z1179 u95 95) u119 119),(R Z2191 u59 59),Z3749⟩,⟨Z554,Z1375,(R u128 (R u112 Z2473 112) 128),Z3913⟩,⟨Z735,(R u98 Z1739 98),(R (R u56 (R Z2884 u55 55) 56) u64 64),Z4002⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4153,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1039,(R u112 Z2052 112),Z3553⟩,⟨Z402,(R (R Z1230 u96 96) u120 120),Z2239,Z3806⟩,⟨Z613,(R u32 Z1406 32),(R u98 (R u82 Z2587 82) 98),Z3934⟩,⟨(R Z799 u48 48),(R Z1795 u103 103),Z2969,Z4024⟩⟩,⟨⟨(R Z190 u66 66),Z1075,Z2094,Z3596⟩,⟨(R u65 Z443 65),Z1268,(R Z2300 u61 61),Z3860⟩,⟨Z652,Z1481,(R u56 Z2664 56),Z3955⟩,⟨(R u82 Z902 82),(R u98 Z1841 98),(R (R u62 (R Z3198 u61 61) 62) u64 64),Z4047⟩⟩,⟨⟨(R u65 Z238 65),Z1126,(R u34 Z2134 34),Z3680⟩,⟨Z518,(R u82 Z1322 82),(R u62 Z2349 62),Z3884⟩,⟨Z703,Z1659,(R (R Z2751 u113 113) u125 125),(R Z3976 u79 79)⟩,⟨Z948,Z1905,Z3339,Z4088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4127,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u82 Z1007 82),(R u39 Z1965 39),Z3496⟩,⟨(R (R Z352 u79 79) u103 103),(R u32 Z1184 32),Z2198,Z3771⟩,⟨(R Z564 u79 79),(R (R Z1390 u95 95) u123 123),(R u112 (R Z2483 u111 111) 112),(R Z3919 u79 79)⟩,⟨(R Z750 u31 31),Z1746,Z2932,Z4006⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4160 u124 124),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1048,Z2065,Z3570⟩,⟨Z406,Z1242,Z2253,Z3828⟩,⟨Z617,Z1418,(R (R Z2616 u55 55) u59 59),(R Z3940 u79 79)⟩,⟨(R u112 Z821 112),(R u34 Z1802 34),Z2989,Z4029⟩⟩,⟨⟨(R u1 Z206 1),(R u18 Z1083 18),Z2102,Z3616⟩,⟨(R u65 Z450 65),Z1277,Z2311,Z3866⟩,⟨Z664,(R (R Z1496 u95 95) u125 125),(R (R Z2699 u120 120) u124 124),(R Z3961 u79 79)⟩,⟨(R u82 Z909 82),(R u39 Z1866 39),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z4054⟩⟩,⟨⟨Z287,Z1135,(R u98 Z2148 98),Z3706⟩,⟨Z525,(R u82 Z1329 82),(R u112 Z2359 112),Z3896⟩,⟨Z717,(R u34 (R u1 Z1669 1) 34),(R u62 (R u56 Z2767 56) 62),Z3982⟩,⟨Z952,(R u34 Z1916 34),Z3451,Z4092⟩⟩⟩,⟨⟨⟨⟨Z88,Z4141,Z88,Z88⟩,(R u82 Z1011 82),(R (R u39 Z1979 39) u55 55),Z3521⟩,⟨Z383,(R u56 (R u32 Z1191 32) 56),(R Z2218 u111 111),Z3786⟩,⟨Z584,Z1394,Z2513,Z3923⟩,⟨(R u32 Z780 32),(R u39 Z1764 39),(R (R Z2938 u59 59) u61 61),Z4012⟩⟩,⟨⟨Z139,Z1058,Z2077,Z3578⟩,⟨(R u1 Z421 1),Z1254,(R u112 Z2262 112),Z3833⟩,⟨Z628,(R (R Z1446 u96 96) u124 124),(R (R (R Z2641 u113 113) u119 119) u123 123),Z3944⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1826 98),Z3085,Z4036⟩⟩,⟨⟨(R u1 Z213 1),(R u82 Z1108 82),Z2112,Z3620⟩,⟨Z486,Z1286,(R (R Z2326 u111 111) u125 125),Z3875⟩,⟨(R Z668 u79 79),Z1534,(R (R Z2721 u55 55) u61 61),(R Z3965 u79 79)⟩,⟨(R u82 (R Z916 u66 66) 82),Z1877,Z3323,Z4059⟩⟩,⟨⟨(R Z298 u66 66),(R (R Z1154 u31 31) u55 55),(R u98 Z2157 98),Z3722⟩,⟨Z531,Z1341,(R u112 Z2370 112),Z3901⟩,⟨Z721,(R u34 Z1719 34),(R (R Z2801 u120 120) u126 126),Z3986⟩,⟨Z962,(R u98 Z1936 98),Z3464,Z4098⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4117,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z970,(R u98 Z1944 98),Z3473⟩,⟨(R u39 Z315 39),(R Z1176 u95 95),Z2174,Z3737⟩,⟨Z546,(R (R Z1366 u31 31) u59 59),(R u63 (R u39 Z2399 39) 63),Z3910⟩,⟨Z728,(R u98 Z1735 98),(R (R u56 (R Z2880 u55 55) 56) u64 64),Z3996⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4148,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1032,(R u56 (R u39 Z2014 39) 56),Z3540⟩,⟨Z398,(R u56 (R u32 Z1202 32) 56),Z2226,Z3800⟩,⟨Z607,(R u32 Z1401 32),(R u34 (R u18 Z2561 18) 34),Z3930⟩,⟨(R u32 Z789 32),Z1782,(R (R (R Z2964 u113 113) u123 123) u125 125),Z4020⟩⟩,⟨⟨Z176,Z1070,Z2089,Z3593⟩,⟨(R u65 Z437 65),Z1264,Z2294,Z3854⟩,⟨Z634,(R (R Z1473 u31 31) u61 61),Z2647,Z3951⟩,⟨(R u18 Z894 18),(R u98 Z1837 98),(R (R Z3094 u59 59) u64 64),Z4043⟩⟩,⟨⟨(R u65 Z232 65),(R u82 Z1119 82),(R u34 Z2122 34),Z3651⟩,⟨(R Z510 u66 66),(R Z1311 u30 30),(R u62 Z2337 62),Z3881⟩,⟨(R Z694 u30 30),(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64),(R (R (R Z2747 u113 113) u119 119) u125 125),(R Z3973 u79 79)⟩,⟨Z937,(R Z1900 u103 103),Z3333,Z4082⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4122 u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u82 Z998 82),(R u39 Z1959 39),Z3491⟩,⟨Z329,(R (R Z1180 u95 95) u119 119),(R Z2193 u59 59),Z3756⟩,⟨Z558,Z1381,(R u128 (R u112 Z2475 112) 128),Z3915⟩,⟨(R Z747 u31 31),(R u98 Z1740 98),Z2912,Z4003⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4155,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1043,(R u112 Z2055 112),Z3559⟩,⟨Z403,(R (R Z1234 u96 96) u120 120),Z2243,Z3823⟩,⟨Z614,(R u32 Z1407 32),Z2594,Z3935⟩,⟨Z814,Z1799,(R u62 Z2971 62),Z4026⟩⟩,⟨⟨(R Z191 u66 66),Z1076,Z2096,Z3613⟩,⟨(R u65 Z446 65),Z1271,(R Z2302 u61 61),Z3861⟩,⟨Z653,Z1490,(R u56 Z2665 56),Z3956⟩,⟨(R u82 Z903 82),Z1850,(R (R u62 (R (R Z3199 u30 30) u61 61) 62) u64 64),(R Z4048 u124 124)⟩⟩,⟨⟨(R u65 Z239 65),Z1129,(R u34 Z2135 34),Z3682⟩,⟨Z519,(R u82 Z1323 82),(R Z2351 u48 48),Z3885⟩,⟨Z705,(R u34 (R u1 Z1663 1) 34),(R (R (R Z2752 u113 113) u119 119) u125 125),(R Z3978 u79 79)⟩,⟨Z949,(R u34 Z1906 34),Z3341,Z4089⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4128,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1008 82),(R u39 Z1967 39),Z3498⟩,⟨Z353,(R u56 Z1186 56),Z2200,Z3773⟩,⟨Z565,(R Z1391 u123 123),Z2499,Z3920⟩,⟨Z777,(R u39 Z1751 39),(R (R Z2933 u59 59) u61 61),Z4007⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4165 u124 124),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1051,Z2067,Z3572⟩,⟨(R u1 Z408 1),Z1247,(R u112 Z2254 112),Z3829⟩,⟨Z618,Z1423,(R (R Z2619 u55 55) u59 59),Z3941⟩,⟨Z830,(R u34 Z1810 34),Z3001,Z4031⟩⟩,⟨⟨(R u1 Z207 1),(R u18 Z1089 18),Z2103,Z3617⟩,⟨(R u65 Z452 65),Z1280,Z2320,Z3868⟩,⟨(R Z665 u79 79),(R (R Z1497 u95 95) u125 125),Z2700,(R Z3962 u79 79)⟩,⟨(R u82 Z910 82),(R u39 Z1867 39),Z3317,Z4055⟩⟩,⟨⟨Z288,Z1141,(R u98 Z2151 98),Z3716⟩,⟨Z528,(R u82 Z1331 82),Z2362,(R Z3897 u79 79)⟩,⟨Z718,(R u98 (R u65 Z1689 65) 98),(R u62 (R u56 Z2768 56) 62),Z3983⟩,⟨Z953,(R u34 Z1917 34),Z3456,Z4093⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4142,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1012 82),(R (R u39 Z1982 39) u55 55),Z3524⟩,⟨Z385,(R u56 Z1192 56),(R (R Z2219 u111 111) u123 123),Z3787⟩,⟨Z594,(R u32 Z1395 32),Z2541,Z3924⟩,⟨Z782,(R u39 Z1765 39),Z2948,(R Z4013 u124 124)⟩⟩,⟨⟨Z172,Z1063,Z2080,Z3579⟩,⟨(R u1 Z423 1),Z1256,(R u112 Z2267 112),Z3835⟩,⟨Z630,Z1447,(R (R (R Z2642 u113 113) u119 119) u123 123),Z3945⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1827 98),Z3086,Z4037⟩⟩,⟨⟨(R u65 Z225 65),(R u82 Z1109 82),Z2114,Z3632⟩,⟨Z488,Z1288,(R Z2327 u125 125),Z3876⟩,⟨(R Z670 u79 79),(R (R Z1548 u96 96) u126 126),(R (R Z2722 u55 55) u61 61),(R Z3967 u79 79)⟩,⟨Z917,Z1886,Z3324,Z4060⟩⟩,⟨⟨Z300,(R (R Z1155 u31 31) u55 55),(R u98 Z2160 98),Z3725⟩,⟨Z532,Z1344,(R Z2380 u126 126),Z3902⟩,⟨Z722,(R u34 (R Z1729 u2 2) 34),(R (R Z2805 u120 120) u126 126),Z3990⟩,⟨Z963,(R u98 Z1937 98),Z3465,(R Z4099 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4118,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z981 18),(R u98 Z1948 98),Z3475⟩,⟨Z317,(R (R Z1177 u95 95) u119 119),Z2179,Z3739⟩,⟨Z547,(R (R Z1367 u31 31) u59 59),(R u63 Z2401 63),Z3911⟩,⟨Z729,(R u98 Z1736 98),(R (R u56 (R Z2881 u55 55) 56) u64 64),Z3997⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4149 u124 124),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1037,(R u56 (R u39 Z2017 39) 56),Z3542⟩,⟨Z400,Z1211,Z2231,Z3801⟩,⟨Z611,Z1403,(R u98 (R u82 Z2583 82) 98),Z3932⟩,⟨(R u32 Z791 32),Z1792,Z2965,Z4021⟩⟩,⟨⟨Z184,Z1072,Z2091,Z3594⟩,⟨(R u65 Z440 65),Z1265,(R Z2297 u61 61),Z3858⟩,⟨Z650,Z1478,(R u56 Z2652 56),Z3953⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1838 98),(R (R Z3096 u59 59) u64 64),Z4044⟩⟩,⟨⟨(R u65 Z233 65),(R u82 Z1120 82),(R u34 Z2128 34),Z3665⟩,⟨Z512,(R u82 Z1316 82),(R u62 Z2339 62),Z3882⟩,⟨(R Z695 u30 30),(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64),(R (R (R Z2748 u113 113) u119 119) u125 125),(R Z3974 u79 79)⟩,⟨Z938,(R Z1901 u103 103),Z3335,Z4083⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4125,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z999 82),(R u39 Z1960 39),Z3493⟩,⟨Z332,(R (R Z1181 u95 95) u119 119),(R Z2195 u59 59),Z3763⟩,⟨(R Z559 u79 79),(R Z1388 u95 95),(R u128 (R u112 Z2478 112) 128),(R Z3916 u124 124)⟩,⟨(R Z748 u31 31),(R u98 Z1742 98),Z2921,Z4004⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4156 u124 124),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1044,(R (R Z2060 u103 103) u120 120),Z3560⟩,⟨Z404,Z1235,(R Z2245 u48 48),Z3826⟩,⟨Z615,(R u32 Z1412 32),Z2597,Z3937⟩,⟨(R u112 Z816 112),(R u34 Z1800 34),(R u62 Z2977 62),Z4027⟩⟩,⟨⟨Z194,(R u18 Z1077 18),Z2097,Z3614⟩,⟨(R u65 Z447 65),Z1273,Z2307,Z3862⟩,⟨Z654,(R Z1494 u95 95),Z2671,Z3958⟩,⟨(R u82 Z906 82),Z1852,(R (R u62 (R (R Z3200 u30 30) u61 61) 62) u64 64),Z4051⟩⟩,⟨⟨Z275,Z1130,(R u34 Z2137 34),Z3684⟩,⟨Z522,(R u82 Z1325 82),(R u112 Z2356 112),Z3886⟩,⟨Z707,(R u34 (R u1 Z1666 1) 34),Z2753,(R (R Z3979 u79 79) u124 124)⟩,⟨Z950,(R u34 Z1910 34),Z3412,Z4090⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4130,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u82 Z1009 82),(R u39 Z1971 39),Z3500⟩,⟨Z380,(R u32 Z1187 32),Z2211,Z3774⟩,⟨Z572,(R (R Z1392 u95 95) u123 123),Z2511,Z3921⟩,⟨Z778,Z1754,(R (R Z2934 u59 59) u61 61),Z4008⟩⟩,⟨⟨(R u65 Z129 65),Z1052,Z2070,Z3575⟩,⟨(R u1 Z417 1),Z1248,(R u112 Z2256 112),Z3830⟩,⟨Z621,Z1428,(R (R Z2620 u55 55) u59 59),Z3942⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1811 34),(R (R Z3013 u124 124) u126 126),(R Z4032 u124 124)⟩⟩,⟨⟨(R u1 Z211 1),(R u82 Z1103 82),Z2106,Z3618⟩,⟨Z455,Z1282,(R (R Z2323 u111 111) u125 125),Z3873⟩,⟨(R Z666 u79 79),(R (R Z1499 u95 95) u125 125),Z2706,(R Z3963 u79 79)⟩,⟨(R u82 Z912 82),(R u39 Z1868 39),Z3318,Z4057⟩⟩,⟨⟨Z289,(R (R Z1151 u31 31) u55 55),(R u98 Z2152 98),Z3719⟩,⟨Z529,(R u82 Z1332 82),Z2364,Z3899⟩,⟨Z719,(R u98 (R u65 Z1692 65) 98),Z2789,Z3984⟩,⟨Z960,(R u34 Z1922 34),Z3460,Z4094⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4143,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1023,(R (R u39 Z1983 39) u55 55),Z3525⟩,⟨Z386,(R u32 Z1196 32),(R (R Z2221 u111 111) u123 123),Z3789⟩,⟨Z595,Z1398,(R u34 (R u18 Z2551 18) 34),Z3926⟩,⟨(R u32 Z783 32),Z1770,(R (R (R Z2959 u113 113) u123 123) u125 125),(R Z4014 u124 124)⟩⟩,⟨⟨Z173,Z1064,Z2083,Z3582⟩,⟨(R u1 Z424 1),Z1259,Z2276,Z3837⟩,⟨Z631,(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R Z2644 u113 113) u123 123),Z3947⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1828 98),Z3091,Z4039⟩⟩,⟨⟨(R u65 Z226 65),(R u82 Z1113 82),Z2115,Z3635⟩,⟨Z497,(R u18 Z1290 18),(R (R Z2328 u111 111) u125 125),Z3877⟩,⟨Z671,(R (R Z1552 u96 96) u126 126),(R (R Z2724 u55 55) u61 61),(R Z3968 u79 79)⟩,⟨Z926,Z1887,Z3325,Z4062⟩⟩,⟨⟨(R u39 Z309 39),Z1156,Z2166,Z3732⟩,⟨Z536,Z1349,(R u63 Z2394 63),Z3905⟩,⟨Z723,(R u98 Z1730 98),(R u56 Z2872 56),Z3991⟩,⟨Z964,(R u98 Z1938 98),Z3467,(R Z4100 u124 124)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
