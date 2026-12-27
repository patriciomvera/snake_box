import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s2400952 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 136353267253326) (lf 90119) (lf 90119)) (lf 90068884478223274941366282) (lf 63228026183699) (lf 3490077)) (node (lf 43431850270727) (lf 98968060313746) (lf 119311441666201) (lf 3490139)) (node (lf 10268893331) (lf 172627352436762) (lf 860261) (lf 117657408552976)) (node (lf 352291) (lf 5973286983) (lf 16175136944) (lf 868387))) (node (node (node (lf 4764852231) (lf 933978) (lf 4764852231) (lf 4764852231)) (lf 12685025453) (lf 16443416787) (lf 3162419)) (node (lf 13892706439) (lf 12416622741) (lf 50033349713947) (lf 3211625)) (node (lf 1253401) (lf 1441222253529727024) (lf 127558852821158) (lf 113259898847256)) (node (lf 1876141) (lf 58829979607051) (lf 1117027413064843444) (lf 15369355310))) (node (node (node (lf 900812294652502150) (lf 1876082) (lf 900812294652502150) (lf 900812294652502150)) (lf 96768768688270) (lf 12617996332616565440534) (lf 3473729)) (node (lf 3422773267) (lf 101167352135830) (lf 123709890928797) (lf 3482023)) (node (lf 10537361547) (lf 1679555) (lf 136904835915945) (lf 13087506460)) (node (lf 100616656707719) (lf 14832738445) (lf 1121530463204868280) (lf 131953610063926))) (node (node (lf 13624500363) (lf 132503030849705) (lf 48934106505241) (lf 3490127)) (node (lf 117108525670547) (lf 101717107974297) (lf 6510321697) (lf 3219847)) (node (lf 1261718) (lf 56630687883271) (lf 13429734148748914294828) (lf 1597475)) (node (lf 11879653543) (lf 7584096335) (lf 3195139) (lf 1597546)))) (node (node (node (node (lf 1204359) (lf 15369683030) (lf 1204359) (lf 1204359)) (lf 1417261) (lf 963886882651390098) (lf 3227941)) (node (lf 9961593089371192508422) (lf 3557187605) (lf 136903762026649) (lf 3375457)) (node (lf 12282175639) (lf 499757) (lf 1908965) (lf 126453501706256)) (node (lf 1400995) (lf 14564270279) (lf 1666395641519816754) (lf 933923))) (node (node (node (lf 9597689991) (lf 126458870415456) (lf 9597689991) (lf 9597689991)) (lf 8707709976289488486540) (lf 14564368533) (lf 3424567)) (node (lf 3288473615) (lf 9002857885867424759956) (lf 12765570287405265141786) (lf 3391851)) (node (lf 828746454143238280) (lf 1597507) (lf 66528037642343) (lf 10201374744)) (node (lf 30239724216359) (lf 1679437) (lf 13872528070710125199448) (lf 11677876270))) (node (node (node (lf 5033287691) (lf 131956831289446) (lf 5033287691) (lf 5033287691)) (lf 3288719405) (lf 118761685926086) (lf 3178821)) (node (lf 12013707411) (lf 3825655861) (lf 14832803997) (lf 3473779)) (node (lf 85837127663781805736280076) (lf 1876169) (lf 9150634525732254580904) (lf 123155772080156)) (node (lf 127005338427527) (lf 5302214727) (lf 1941693) (lf 14362001475))) (node (node (lf 112709673787531) (lf 797232803100295312) (lf 66526963769417) (lf 3359063)) (node (lf 954862087250813074) (lf 136901614280857) (lf 15101296856) (lf 3408255)) (node (lf 18143888220177) (lf 127007486189767) (lf 15906480301) (lf 13825761358)) (node (lf 11879653513) (lf 6510190609) (lf 3449251) (lf 1597554)))) (node (node (node (node (lf 1335435) (lf 14362230870) (lf 1335435) (lf 1335435)) (lf 7315234859) (lf 6241820755) (lf 3162407)) (node (lf 96216999387271) (lf 7852204085) (lf 136903761928345) (lf 3162467)) (node (lf 12282159251) (lf 12684992669) (lf 57731273252903) (lf 136349106503696)) (node (lf 10773348927599370633250) (lf 14564270217) (lf 66528306159701) (lf 100067235512366))) (node (node (node (lf 13355835527) (lf 136354475212896) (lf 13355835527) (lf 13355835527)) (lf 1360113478899417126) (lf 48934106587207) (lf 3277113)) (node (lf 96766755192972) (lf 1396146674501828646) (lf 53332555816989) (lf 3539307)) (node (lf 972878684850651272) (lf 811075) (lf 66527500754985) (lf 131951596797976)) (node (lf 56628540203047) (lf 761933) (lf 136905641238745) (lf 113261912113206))) (node (node (node (lf 9597722763) (lf 933994) (lf 9597722763) (lf 9597722763)) (lf 62125695688721) (lf 1777753) (lf 3293509)) (node (lf 14161207443) (lf 66524279136297) (lf 6510338127) (lf 3277173)) (node (lf 846763051944411276) (lf 1026937276964864194) (lf 1630362445917470794) (lf 10469851164)) (node (lf 8486322021408760414342) (lf 113813011087502) (lf 25636634718) (lf 15033172035))) (node (node (lf 112710479126669) (lf 3557187603) (lf 103972048137830297449857048) (lf 3490135)) (node (lf 47830433718291) (lf 1116994424628740248) (lf 1859683) (lf 3539327)) (node (lf 53328528777233) (lf 118211393151111) (lf 62129722695729) (lf 1335386)) (node (lf 1400875) (lf 7584096273) (lf 3383707) (lf 13825163342)))) (node (node (node (node (lf 873787397950750854) (lf 1876058) (lf 873787397950750854) (lf 873787397950750854)) (lf 7315365933) (lf 5973385237) (lf 3408175)) (node (lf 11745222795) (lf 12685058227) (lf 9150593986187708924056) (lf 3408231)) (node (lf 14429642887) (lf 8657543225) (lf 1612345848116068390) (lf 95667712540696)) (node (lf 1417385) (lf 58829979623499) (lf 13724918087123332661300) (lf 117659421818926))) (node (node (node (lf 13745036271623) (lf 1876074) (lf 13745036271623) (lf 13745036271623)) (lf 97318524477583) (lf 12617996333166656897094) (lf 3522875)) (node (lf 3422724115) (lf 101717107957927) (lf 53332555702301) (lf 3342701)) (node (lf 6107127827) (lf 1859779) (lf 136905372803303) (lf 10940022812)) (node (lf 88859811084653856798556166) (lf 14832738507) (lf 136905574121688) (lf 12214640694))) (node (node (node (lf 11476787339) (lf 16643981426) (lf 11476787339) (lf 11476787339)) (lf 7583703057) (lf 53332287348809) (lf 3342663)) (node (lf 7748434236364146507923) (lf 3825541145) (lf 1843297) (lf 3375481)) (node (lf 8117414155484147122316) (lf 56630687899719) (lf 1941613) (lf 11677319203)) (node (lf 7046766631) (lf 6510207053) (lf 1056881) (lf 1876163))) (node (node (lf 1171471) (lf 7717969971) (lf 123709622509769) (lf 3359067)) (node (lf 47832446984211) (lf 4093992987) (lf 106994141370980030466244642) (lf 95667175669776)) (node (lf 6509830169) (lf 8486430125394151096454) (lf 132507057856689) (lf 1335397)) (node (lf 3154468875) (lf 63228026200147) (lf 3293463) (lf 126457662455886))))) (node (node (node (node (node (lf 155655) (lf 14362034262) (lf 155655) (lf 155655)) (lf 96218878664843) (lf 102157552558725185994768402) (lf 3522845)) (node (lf 43433863553039) (lf 1482805) (lf 136903762043033) (lf 3244381)) (node (lf 100615582834835) (lf 172626681348122) (lf 893029) (lf 9664413712)) (node (lf 417827) (lf 7047028807) (lf 132506990739632) (lf 1335402))) (node (node (node (lf 2617434119) (lf 16643981402) (lf 2617434119) (lf 2617434119)) (lf 11879686285) (lf 14295916693) (lf 3391797)) (node (lf 113811198697607) (lf 16443187381) (lf 12765570287955625001034) (lf 3228009)) (node (lf 48930482233367) (lf 1441222253529727008) (lf 127558852591782) (lf 117657945423896)) (node (lf 1876149) (lf 99740291179273090748661770) (lf 2039929) (lf 126455514972206))) (node (node (node (lf 1138699) (lf 16643981413) (lf 1138699) (lf 1138699)) (lf 96768768655502) (lf 119311441748119) (lf 3506497)) (node (lf 5570256915) (lf 101167352037526) (lf 15101305037) (lf 3539313)) (node (lf 85772310036618) (lf 1745091) (lf 136905372803273) (lf 113260167282716)) (node (lf 127005875314855) (lf 15906480269) (lf 2007277) (lf 12214747190))) (node (node (lf 7453250302387237781643) (lf 132503030849681) (lf 66526426882073) (lf 3162451)) (node (lf 99516339658901) (lf 136901614297269) (lf 6510288929) (lf 3416479)) (node (lf 1261710) (lf 98530627489893313900199942) (lf 16175177933) (lf 1335363)) (node (lf 12416524455) (lf 6510206993) (lf 3293443) (lf 16107044931)))) (node (node (node (node (lf 1335431) (lf 126458199326806) (lf 1335431) (lf 1335431)) (lf 3288703019) (lf 116562394103954) (lf 3260709)) (node (lf 9731956875) (lf 7852171315) (lf 136904298930377) (lf 3490145)) (node (lf 14429659287) (lf 499741) (lf 1941733) (lf 9664544784)) (node (lf 1466531) (lf 15638012103) (lf 1666395641519685682) (lf 1335410))) (node (node (node (lf 13355786375) (lf 15033253984) (lf 13355786375) (lf 13355786375)) (lf 1433647) (lf 16443416725) (lf 3473719)) (node (lf 3288473613) (lf 1499191) (lf 1810525) (lf 3441003)) (node (lf 972861642219094152) (lf 581699) (lf 62129454243913) (lf 15369175064)) (node (lf 56628003282983) (lf 630859) (lf 13872528070710125199416) (lf 136351119769646))) (node (node (node (lf 2885902347) (lf 15435972710) (lf 2885902347) (lf 2885902347)) (lf 3288719401) (lf 118761685926038) (lf 3195205)) (node (lf 14161191059) (lf 3825655849) (lf 14832738461) (lf 3506547)) (node (lf 86322065875085) (lf 1745101) (lf 9150666052578913616040) (lf 10469810204)) (node (lf 127005875298439) (lf 12322848423038629232654) (lf 16443613405) (lf 14362894422))) (node (node (lf 95118293049483) (lf 1080961229026328744) (lf 53332287234073) (lf 3408215)) (node (lf 954862087519248530) (lf 136901614182553) (lf 1843420) (lf 3441023)) (node (lf 2214830105) (lf 113812943986823) (lf 1080994217999302828) (lf 14362001443)) (node (lf 15637815465) (lf 7584096329) (lf 3482023) (lf 16643981379)))) (node (node (node (node (lf 1597579) (lf 136353804124246) (lf 1597579) (lf 1597579)) (lf 4094042157) (lf 7852433491) (lf 3211559)) (node (lf 11745239183) (lf 7852236853) (lf 9150593986187843240136) (lf 3309923)) (node (lf 14429642899) (lf 103915929829532) (lf 56631493189671) (lf 85772107743256)) (node (lf 1384611) (lf 15638012041) (lf 66528306159669) (lf 11677491246))) (node (node (node (lf 11208417415) (lf 15435874405) (lf 11208417415) (lf 11208417415)) (lf 1360113478899417102) (lf 48934106587159) (lf 3326265)) (node (lf 96766755192968) (lf 1396146674501828630) (lf 51133398294557) (lf 3178861)) (node (lf 1269787) (lf 1630403) (lf 108807456308923179341512744) (lf 10201481240)) (node (lf 56628003266567) (lf 893005) (lf 136905641238713) (lf 117659958689846))) (node (node (node (lf 10403029131) (lf 16643981418) (lf 10403029131) (lf 10403029131)) (lf 7583703085) (lf 53332287348821) (lf 3342661)) (node (lf 12013756563) (lf 66524279136281) (lf 6376087639) (lf 3309941)) (node (lf 990878240020267148) (lf 1630279) (lf 1630362445917470762) (lf 131951865233436)) (node (lf 1384489) (lf 13893189774) (lf 8658034801) (lf 15033983072))) (node (node (lf 112711552966797) (lf 7717953587) (lf 123709622509781) (lf 3539287)) (node (lf 30238247673863) (lf 1116994424628641944) (lf 63229100089443) (lf 83572547584016)) (node (lf 6509830173) (lf 127007486173319) (lf 7584194609) (lf 15033172003)) (node (lf 3154485291) (lf 1728595) (lf 3211535) (lf 123159127523406)))) (node (node (node (node (lf 1105927) (lf 15435874394) (lf 1105927) (lf 1105927)) (lf 11879686315) (lf 7852499029) (lf 3440943)) (node (lf 13892706443) (lf 12148170901) (lf 51133398278219) (lf 3424615)) (node (lf 14429905047) (lf 4094042145) (lf 1612345298024710182) (lf 100065759117336)) (node (lf 1482921) (lf 58829979639883) (lf 16712114389) (lf 11677679662))) (node (node (node (lf 84122371432583) (lf 16107044965) (lf 84122371432583) (lf 84122371432583)) (lf 96218744414351) (lf 103366625961301253300994070) (lf 3350935)) (node (lf 1812127763) (lf 101717107859607) (lf 12839352759550854397980) (lf 3285391)) (node (lf 6107127819) (lf 630857) (lf 132506789404873) (lf 95667980976156)) (node (lf 88859811120682653817520134) (lf 15906480331) (lf 136905574121656) (lf 15369420854))) (node (node (lf 13624270987) (lf 97318524526737) (lf 66526963769431) (lf 3162443)) (node (lf 1220629) (lf 8120639529) (lf 6510321753) (lf 3424633)) (node (lf 990895282651824268) (lf 56630687948871) (lf 62129722712141) (lf 11678277678)) (node (lf 3825606697) (lf 5302231057) (lf 1056865) (lf 15435874371))) (node (node (lf 25839664226315) (lf 7717937171) (lf 136904298930391) (lf 3391835)) (node (lf 47832446984199) (lf 3422904347) (lf 125359560868002) (lf 100065222246416)) (node (lf 6509830161) (lf 8486466154191170060422) (lf 16175169768) (lf 1876131)) (node (lf 7181033515) (lf 63227623530515) (lf 3522841) (lf 13825294414))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 123159664394326) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 94569476931722) (lf 118211795902611) (lf 3178789)) (node (lf 43433863536651) (lf 3825639475) (lf 136904298930389) (lf 3277149)) (node (lf 118207768879251) (lf 1548349) (lf 958565) (lf 123154966773776)) (node (lf 811043) (lf 729161) (lf 64329148555347) (lf 16107044899))) (node (node (node (lf 4764917767) (lf 15033213024) (lf 4764917767) (lf 4764917767)) (lf 15906250925) (lf 14832836821) (lf 3359031)) (node (lf 13892968591) (lf 12685058197) (lf 12765570287955625000986) (lf 3309929)) (node (lf 48932092846103) (lf 1441222253529661472) (lf 127008761233574) (lf 10201284632)) (node (lf 1026919682631073954) (lf 113813212455051) (lf 66528306077785) (lf 11677810734))) (node (node (node (lf 1812062219) (lf 16644874360) (lf 1812062219) (lf 1812062219)) (lf 96218677297294) (lf 119311441649815) (lf 3522881)) (node (lf 10134659219) (lf 100617260679318) (lf 123709890863261) (lf 3391859)) (node (lf 1286173) (lf 1679561) (lf 136905372803241) (lf 117658213859356)) (node (lf 100617059360903) (lf 1062970472097464460) (lf 2007261) (lf 136351656640566))) (node (node (lf 86321394720907) (lf 132503030833297) (lf 66526963769429) (lf 3277139)) (node (lf 117108525703317) (lf 136901614297257) (lf 106390194929471084095537184) (lf 3359103)) (node (lf 1228942) (lf 98531217785703672605851654) (lf 16175177901) (lf 1597603)) (node (lf 15637749927) (lf 7583948817) (lf 3326211) (lf 16107724912)))) (node (node (node (node (lf 1597575) (lf 14362165334) (lf 1597575) (lf 1597575)) (lf 4094009387) (lf 1744981) (lf 3309861)) (node (lf 96216999387275) (lf 4094107701) (lf 123709622395033) (lf 3514795)) (node (lf 100615582834823) (lf 4094074909) (lf 2007269) (lf 131951059927056)) (node (lf 1859747) (lf 13490512009) (lf 1666395090623021106) (lf 16643981347))) (node (node (node (lf 10134610055) (lf 131956428636256) (lf 10134610055) (lf 10134610055)) (lf 26941189349415) (lf 9003002018649834406036) (lf 3506487)) (node (lf 97316511015053) (lf 31339772796967) (lf 53332555817045) (lf 3457387)) (node (lf 972878684850667668) (lf 614467) (lf 62129454243881) (lf 126454038577176)) (node (lf 56628540153895) (lf 6241755211) (lf 13872528070710125068344) (lf 12214362166))) (node (node (node (lf 5033385995) (lf 136354877866086) (lf 5033385995) (lf 5033385995)) (lf 3288719377) (lf 118761685827734) (lf 3227973)) (node (lf 10403111059) (lf 3825655833) (lf 6510338139) (lf 3178869)) (node (lf 121506572230805) (lf 1876173) (lf 59930565173291) (lf 15369207836)) (node (lf 6715398561535624495238) (lf 113813078204559) (lf 134156258083004) (lf 737347))) (node (node (lf 112710479093899) (lf 1466419) (lf 66526963769369) (lf 3424599)) (node (lf 1237015) (lf 833265998702641304) (lf 1843416) (lf 3473791)) (node (lf 53328528777241) (lf 127008023060679) (lf 1974385) (lf 14362632278)) (node (lf 15637881001) (lf 6510157841) (lf 3514795) (lf 16644595832)))) (node (node (node (node (lf 1335443) (lf 15033172058) (lf 1335443) (lf 1335443)) (lf 3288702989) (lf 6241853525) (lf 3244331)) (node (lf 13892722831) (lf 93091568025198314593337364) (lf 8265118743802991411352) (lf 3342691)) (node (lf 118209782145171) (lf 4094107697) (lf 1612345848116297798) (lf 10200834072)) (node (lf 1417379) (lf 1663051) (lf 66528305913909) (lf 13087653934))) (node (node (node (lf 13355901063) (lf 15436914790) (lf 13355901063) (lf 13355901063)) (lf 1360113478899384334) (lf 48934106488855) (lf 3359035)) (node (lf 96766755176584) (lf 1396146674501730326) (lf 51133398229021) (lf 3244397)) (node (lf 50029725442067) (lf 1663171) (lf 108807751456828358694338600) (lf 136349643374616)) (node (lf 56628540137479) (lf 630797) (lf 136905641107641) (lf 12214550582))) (node (node (node (lf 13624254603) (lf 16107061360) (lf 13624254603) (lf 13624254603)) (lf 3288670225) (lf 66526426882133) (lf 3162439)) (node (lf 14161240211) (lf 3825639449) (lf 6376087631) (lf 3342709)) (node (lf 990895282651873428) (lf 47834058006599) (lf 1630362445917274154) (lf 10469916700)) (node (lf 3288670247) (lf 13893157006) (lf 8658034785) (lf 1876035))) (node (node (lf 918828891648401546) (lf 63225475784723) (lf 136903762043093) (lf 3178841)) (node (lf 47830433718279) (lf 1116994424494424216) (lf 106993846205060452603936802) (lf 85771570872336)) (node (lf 2214797329) (lf 127008023044231) (lf 7584161841) (lf 15033720928)) (node (lf 58827026571307) (lf 50033618231379) (lf 3293455) (lf 13825253454)))) (node (node (node (node (lf 1543626759) (lf 868442) (lf 1543626759) (lf 1543626759)) (lf 12684992683) (lf 14564368595) (lf 3457327)) (node (lf 113811198697611) (lf 16443154611) (lf 51133398278171) (lf 3457383)) (node (lf 118209782145159) (lf 3825606689) (lf 128108608413863) (lf 10201096216)) (node (lf 1876137) (lf 50033081278475) (lf 16712114357) (lf 123156980039726))) (node (node (node (lf 110511187435657) (lf 16108003440) (lf 110511187435657) (lf 110511187435657)) (lf 792729753094504590) (lf 12617996333166656897046) (lf 3375425)) (node (lf 3422740499) (lf 828762948696850582) (lf 12839366271999003951132) (lf 3375473)) (node (lf 10404368996933625331722) (lf 11953940565911115726914) (lf 132506789404841) (lf 100066027552796)) (node (lf 100617059377319) (lf 13758980237) (lf 136905573990584) (lf 126456051843126))) (node (node (lf 11476885643) (lf 132503030849709) (lf 53332287348761) (lf 3342667)) (node (lf 46732801122323) (lf 8120639513) (lf 53332555800609) (lf 3449251)) (node (lf 10335993998) (lf 47834057990151) (lf 62129722712109) (lf 12214255651)) (node (lf 7046832169) (lf 6510207049) (lf 3162371) (lf 15436636262))) (node (node (lf 43431850270731) (lf 92487031301390908245950482) (lf 123709622509721) (lf 3440987)) (node (lf 10256632912558071889926) (lf 172627352502314) (lf 1876069) (lf 13087408144)) (node (lf 1335331) (lf 1646665) (lf 132506990739632) (lf 15435874339)) (node (lf 58827026554891) (lf 63228026216531) (lf 3162395) (lf 131955220676686))))) (node (node (node (node (node (lf 1138823) (lf 14362124374) (lf 1138823) (lf 1138823)) (lf 95668988559498) (lf 117661972979906) (lf 3195173)) (node (lf 43433863536647) (lf 4094074931) (lf 123709622493337) (lf 3318163)) (node (lf 10268893319) (lf 499765) (lf 1876195) (lf 15369109520)) (node (lf 1368227) (lf 860233) (lf 1666395641519816786) (lf 16107462768))) (node (node (node (lf 4765048839) (lf 15369764960) (lf 4765048839) (lf 4765048839)) (lf 15906218125) (lf 16443449557) (lf 3408183)) (node (lf 7600842263877932630150) (lf 16443154581) (lf 12765570287955624935450) (lf 3342697)) (node (lf 84628054144109948558278664) (lf 1441222253261226016) (lf 1908841) (lf 123155503644696)) (node (lf 1368103) (lf 112163810721930) (lf 66528306077753) (lf 131953073193006))) (node (node (node (lf 2885804043) (lf 15435907174) (lf 2885804043) (lf 2885804043)) (lf 1450033) (lf 118211661586583) (lf 3547567)) (node (lf 10403094675) (lf 1515577) (lf 15101304989) (lf 3424627)) (node (lf 85837127663781805736280084) (lf 1745097) (lf 8855486620552901755048) (lf 10469720092)) (node (lf 127005875364007) (lf 1695823) (lf 1941725) (lf 13826023502))) (node (node (lf 95117487743115) (lf 132503030800529) (lf 53332287332377) (lf 3293523)) (node (lf 117110136348821) (lf 136901614297241) (lf 15101296856) (lf 3383707)) (node (lf 10335993998) (lf 118211393167559) (lf 132507057627309) (lf 13825064995)) (node (lf 12416589993) (lf 7584096333) (lf 3350935) (lf 933955)))) (node (node (node (node (lf 1204363) (lf 131955757547606) (lf 1204363) (lf 1204363)) (lf 3020251149) (lf 5973385299) (lf 3326245)) (node (lf 9731956871) (lf 3825639445) (lf 136904298930329) (lf 3539297)) (node (lf 118209782161559) (lf 12685058205) (lf 1892455) (lf 9664610320)) (node (lf 368681) (lf 15638143177) (lf 2007157) (lf 16644333688))) (node (node (node (lf 11208351879) (lf 15033319520) (lf 11208351879) (lf 11208351879)) (lf 25841409253391) (lf 1761367) (lf 3522871)) (node (lf 79724123619464) (lf 31339772698647) (lf 53332555817037) (lf 3506539)) (node (lf 972878684850667656) (lf 680003) (lf 66527500755017) (lf 10201415704)) (node (lf 30239724199943) (lf 7315497035) (lf 13872528070709319761976) (lf 13087719478))) (node (node (node (lf 5033517067) (lf 16107044970) (lf 5033517067) (lf 5033517067)) (lf 7583703087) (lf 118211594469526) (lf 3260741)) (node (lf 12013723795) (lf 8120639543) (lf 6510338135) (lf 3228021)) (node (lf 121506572230797) (lf 1876181) (lf 58830516477995) (lf 126454307012636)) (node (lf 8486285992611741450374) (lf 13893189830) (lf 1056863) (lf 1597530))) (node (node (lf 95118293082253) (lf 3691421747) (lf 103972048106303450790821912) (lf 3473751)) (node (lf 30238247673875) (lf 1116994424628740264) (lf 15101296856) (lf 3506559)) (node (lf 2214830097) (lf 127008023109831) (lf 7584194665) (lf 737315)) (node (lf 15637749897) (lf 7583899665) (lf 3547567) (lf 117661569302606)))) (node (node (node (node (lf 1597587) (lf 827482) (lf 1597587) (lf 1597587)) (lf 7315267629) (lf 7852466261) (lf 3359023)) (node (lf 113811198713999) (lf 12416622771) (lf 9150562459341049888920) (lf 3359079)) (node (lf 12282159239) (lf 4094107681) (lf 1612345848116297766) (lf 10939990040)) (node (lf 1482915) (lf 50033081294923) (lf 13724904574675183108148) (lf 113261375242286))) (node (node (node (lf 13356032135) (lf 868453) (lf 13356032135) (lf 13356032135)) (lf 1360112928808026126) (lf 47834326425623) (lf 3391803)) (node (lf 1204243) (lf 1396146124410372118) (lf 53332555767837) (lf 3309933)) (node (lf 6107144219) (lf 1728707) (lf 108807751488355205353373736) (lf 10469269532)) (node (lf 88858040197222780681601030) (lf 7315628109) (lf 136904835801273) (lf 123157516910646))) (node (node (node (lf 10403045515) (lf 136355548954736) (lf 10403045515) (lf 10403045515)) (lf 7583703081) (lf 48934106603545) (lf 3211591)) (node (lf 14161436819) (lf 8120639541) (lf 6376054863) (lf 3252619)) (node (lf 990895282651873420) (lf 56630151028807) (lf 1630361895557480490) (lf 136349911810076)) (node (lf 3825541159) (lf 113813011087502) (lf 1056889) (lf 1597541))) (node (node (lf 918828892453707914) (lf 3691405331) (lf 119311441764505) (lf 3211609)) (node (lf 47832447000599) (lf 4094058539) (lf 106994141352965631956762658) (lf 10939924496)) (node (lf 53328528744465) (lf 7896134315035445444742) (lf 13577380161132188991536) (lf 1876003)) (node (lf 7181017131) (lf 63227757764691) (lf 3162391) (lf 15369617486)))) (node (node (node (node (lf 2617368583) (lf 16107044954) (lf 2617368583) (lf 2617368583)) (lf 15906218155) (lf 14832804051) (lf 3522863)) (node (lf 11745222791) (lf 12685090997) (lf 51133398212635) (lf 3506535)) (node (lf 7896026202252887867526) (lf 1441184869865881632) (lf 127558852821190) (lf 13087473688)) (node (lf 1482925) (lf 58829174300683) (lf 16443416757) (lf 11677769774))) (node (node (node (lf 900812294115631238) (lf 933989) (lf 900812294115631238) (lf 900812294115631238)) (lf 96768768688294) (lf 12617996333166656798742) (lf 3440961)) (node (lf 5570224147) (lf 101167352135846) (lf 15101305045) (lf 3457393)) (node (lf 10537361555) (lf 1646787) (lf 136904835915977) (lf 10469531676)) (node (lf 127005338443943) (lf 15906611405) (lf 136904768684216) (lf 12214681654))) (node (node (lf 13624369291) (lf 97318524493969) (lf 66526426882121) (lf 3457359)) (node (lf 86321931657363) (lf 94300641405253634983526424) (lf 8657838173) (lf 3187075)) (node (lf 10335993998) (lf 56630151012359) (lf 13429720636300764741676) (lf 12215148598)) (node (lf 7046897705) (lf 5302198289) (lf 3187075) (lf 868419))) (node (node (lf 25839664226311) (lf 100617462112403) (lf 136903762043081) (lf 3473755)) (node (lf 10256777027746147745798) (lf 172627352502298) (lf 827491) (lf 113259361976336)) (node (lf 319523) (lf 598087) (lf 16175169712) (lf 15436374118)) (node (lf 7181000715) (lf 50033618214931) (lf 3375389) (lf 13825359950))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x216e38282510f39 0x1be242ec5030abd 0x200242fc259049e 0x215c418886187c2) (w 0xcac198851490c7 0x5fc0c2851690cb 0x1a5e373869690cf 0x20c2434c6dd0c35)) (q (w 0x1cb2435c8290a52 0x1b9c31e486d88da 0x20b4236873090df 0x17bc322487190ae) (w 0x213443688288c8b 0x1b6e36e86da90db 0xc9c2d5863f8c7e 0x21d601683d490e7))) (q (q (w 0x185a43bc48106a1 0x14a42d448798dce 0x17c437285d090f7 0x21fe37386e490fb) (w 0x1b62440c5d10d12 0x1b9c31a48838d2e 0x21241f88708910b 0x1944343860c910f)) (q (w 0x222e19e88898322 0x146c446c5eb0d39 0x22460f182c0911f 0x174443fc87f0db1) (w 0x185a44ac87b1127 0xd4c1e7461790de 0x226616382c0912f 0x152a44dc36f079d)))) (q (q (q (w 0x15c1e9489d83ca 0x182436b86b4913f 0x6c4118455f8abe 0x228e43c86bc9143) (w 0x1d4a452c24f064d 0x1742453c81f0962 0xc2c3a948a98dde 0x22b61a983d49157)) (q (w 0x41c0b248af80f2 0x22ce05282429163 0x22d626684cf1005 0x22d440284d31029) (w 0x22de0fd8232916b 0x9f430286df0c41 0x46c0b3427d8322 0x22e616782b08c43))) (q (q (w 0x18f245dc3a5079d 0x71c29048bd910a 0x230624185be917f 0x13b2461c48d09d9) (w 0x42c0b248c5891e 0x23260858160918f 0x42c3d948cb8f32 0x58a466c1610212)) (q (w 0x1db400c48cf814a 0x234e04c88d18f96 0x23563c880a50f61 0x190c345c68d0d15) (w 0x197e360865e8c87 0x198246bc48f0b81 0x17a431446618d1a 0x19e637386788bd3))))) (q (q (q (q (w 0x1b8c31b48d98d12 0x23762ed881491b7 0x1dc63e787710031 0x6246fc8c91169) (w 0x17423bac7750fa6 0x130c27546eb8dd6 0x1234243835111c3 0x12fc1a848e389da)) (q (w 0x11dc43b44bf8986 0x1e6c05287f088ef 0x135426b880290ef 0x20243e588e291cb) (w 0x26c3f848e789a6 0x17ac30e48e98ee2 0x1906320823511d7 0x23b63ba809b0fe5))) (q (q (w 0x23be3f980a50f39 0x23c63d984d30f69 0x23ce40484d31031 0xd443bdc77b0031) (w 0x1896373862491eb 0x18b247bc2b50c7a 0x1b7433645ed8bda 0x1b9e37386688cdb)) (q (w 0x1d7e3d7875f0031 0x187447cc6c10dd9 0x23ee11a861d8ba2 0x204a30fc5ef0c3d) (w 0xb1247ec7b3059e 0x116c3e248ff838e 0x19a2480c7b70f66 0xb3c418466990de)))) (q (q (q (w 0x2940b349038f6e 0x241e04d8162920b 0x692484c0a50481 0xcf23b6c8090eda) (w 0x179c307490b8c92 0xa3c44445e78322 0x2640b1460f867a 0x243608081609113)) (q (w 0xb12487c6430649 0x59a488c1870316 0xcdc22749138132 0x157c0c849158666) (w 0x19ee371867a8abf 0x12fc27349178cd6 0x246e2df85431233 0x204a48ec36f07a9))) (q (q (w 0x12fc275491f8bae 0x248e2b1857e9243 0x24962ed85d71061 0x12fa314c8690c51) (w 0xccc1bd48698a76 0x24a60e38244924f 0xf541e9837b00c2 0xff440d492b813a)) (q (w 0x1b92497c84b125b 0x1b962e8832510de 0x1d52437c30b0e9d 0xce429249318616) (w 0x14a428c49338666 0x1d6c3ca8018926b 0x24544888018926f 0x1f1c3b480189223)))))) (q (q (q (q (q (w 0x24e6279882a8ed3 0x24ee265831102b1 0x73a49ec4050895 0x1a3437741cf830e) (w 0x142428685ba8ddf 0x25061c78580927f 0x1eaa35fc5eb0d7d 0xf524a1c79908b6)) (q (w 0x149c2c0494586e6 0x17c431a8300928f 0x18d60fd83008be3 0xbc6179819b05e1) (w 0xc9a179c24d064d 0x19062e7824d0c82 0x1b1a451c8a30aed 0xdc41ea49498dba))) (q (q (w 0x25360f382689297 0x1c0a4a7c3f10e05 0x21dc04a81b10c82 0x1e426884cd0fe2) (w 0xccc19a83ce8c83 0x1ed40d8881a92a3 0x255609f816092a7 0x624abc6d90b5d)) (q (w 0xf524acc1190226 0x22f417f495b806a 0x135440a48bd8646 0x1b7c2ee495d8fe6) (w 0x644002860512bf 0x258e2c885ac92c3 0x1b124b2c46d0b59 0x91c2bf46c58dc6)))) (q (q (q (w 0x25a60fd823692cf 0x214a4b5c391007d 0x185c192496d859e 0x9b415e496f8466) (w 0x17740024971834e 0x86c10245dd8bbe 0x18dc37186188bbf 0xb3416787348c6f)) (q (w 0x25d60fd87aa92e7 0x1fc24bbc2cf0f21 0x13464ae84cd09a2 0x18e24aec1b1046d) (w 0xb4c4b245ef8bde 0x259607681668c73 0xf4a4bcc0a507a5 0x2840b2497b8142))) (q (q (w 0x17ae2f5862a92fb 0x1ff24bfc2cf064d 0x14a44ab498187e2 0x69c0f8824492af) (w 0x173c18588bc9307 0xf4c3f748bd84f2 0x261e16787ec930b 0x58a4c4c2790b19)) (q (w 0x1c024c5c05d00b2 0x228c119498d87e2 0x263e06881609147 0x1ab24c8c4270b41) (w 0x88412049938d82 0x7841204995843a 0x17ae2f5869c932f 0x15524ccc27905fd))))) (q (q (q (q (w 0x1b8c354499b83f6 0x1aaa4cec6270d53 0x1544363c6c70dba 0x17bc17e499f8b0e) (w 0x268e29d857a9343 0x28447684cd11d1 0xac24d2c4d1078e 0x91c2c049a78362)) (q (w 0x20a4266881a9353 0x198e36f86629357 0x196a4d6c5270a29 0x29449b465b8dbe) (w 0x28445849af8142 0x1e9c126870c9163 0x26ce115824f1363 0x59242fc85f1361))) (q (q (w 0x4440b049b18066 0x1a6e36e869a936b 0x113a36ec891039d 0xd42448c033006e) (w 0x7ac2a449b7884a 0xd424dcc57b0afe 0xc4a4ddc47308f2 0x122c1a849bd8442)) (q (w 0x27062ac8966937f 0xbd24e1c26d0589 0x220c28b49c58332 0x271e20f83509107) (w 0xb144e4c0d302c1 0x273623185ac9397 0x16e24e7c9bb09d9 0x264c2aa49d18b1e)))) (q (q (q (w 0x275619983ce93a7 0x23424ebc0a507ad 0xb124ecc77109a6 0x276e06986dd8dba) (w 0x624eec11102c2 0x13b238bc71f0e2e 0x135440c49df88f6 0x257c32449e18fee)) (q (w 0x2582324c33d000a 0x13b24afc26f04ee 0x64c00c49e38886 0x1dc426a87688327) (w 0x279e045816293cb 0x27a638183e5103d 0x23943f884d30fdd 0x27b6066816493d7))) (q (q (w 0x27be40181370e89 0x27c640584d31035 0x27ce39184d30e49 0x27d640784d3103d) (w 0x13924fbc38906ed 0x7b42de490f921e 0x9fc16049f98b72 0x174443f85ac93f7)) (q (w 0x27f644084e490ff 0x128c4ffc67b0dd1 0xe743244a018ba2 0xbec2c6439d872e) (w 0x11142164a038aae 0x163c2d44a05888e 0xe340204a078a4e 0x14e42c0438d8056))))))) (q (q (q (q (q (q (w 0xffc1fa86489413 0x1234243835087ff 0x12361238946890f 0x282e16e83270b5e) (w 0x19fa4dfc485137d 0x155c25186ad0d82 0xd42356c39b0cff 0x1b064a0857d0ace)) (q (w 0x2d405880290081 0x2d61b7844e8053 0x227a4cbc9970489 0x2364272489f80be) (w 0x18ec32e48d9894a 0x197600283a30bca 0x572506c09502c9 0x17b43384a0f8116))) (q (q (w 0x28462c087a68bdb 0x1482509c3e10f4d 0xcf250ac1c30a7a 0x73a50bc65307ba) (w 0x1bbc3384a1983c2 0x1ba42e846ef8ba2 0x194e329833c8dd3 0x1a7250dc12d0e31)) (q (w 0x14a428a85d111f2 0x43c38c469d8f4e 0x287604d816691f3 0x1bc250fc68d0ce1) (w 0x17441818a218bde 0x18be323862e9447 0x28962e882b30de2 0x289e22480350895)))) (q (q (q (w 0x139a514c17913f9 0xde42244a2b88a2 0x25437c4a2d944e 0xf3c4bd837a945f) (w 0x28c623d84e686f7 0xafc1608033039d 0x28d60aa873a9467 0xb0251bc5290a29)) (q (w 0x78c2df4a3981a2 0x148251dc5410a42 0x28fe2a08a3d8386 0xf4a326c64d0679) (w 0xdc1bb4a41812a 0x1492521c51f0a42 0x16e244ec51f113a 0x1d6c4ac4a458a72))) (q (q (w 0x1144276475b8f2a 0x291e25584ea92b3 0x13ba524c1e50a8d 0x43c24c4a4b8956) (w 0xcf2526c449089e 0x1bb42e846518ca2 0x146c0ec85368ddb 0x5ec5174a4f8a2a)) (q (w 0x1a06346868094a3 0x26b2510ca210ba1 0x19c4346857b0d3e 0x26b644a87a68ce3) (w 0x1e8a34ec69d0f45 0x28bc1ea49ad935a 0x288417f4a2f87e2 0x25dc16e88f89443))))) (q (q (q (q (w 0x17444ff84a491f3 0x13ac21284ec92ef 0x294e1b7844893ff 0x58252ac5390af5) (w 0x15c0b24a578266 0xb341934a5982c2 0xa060c5828094b7 0x10220e6c1870399)) (q (w 0x14342d04409866e 0x13ee0c684fa8b43 0x102a1bbc33306ed 0x624102440b866e) (w 0x101e19b8406840b 0xde20e8c18703a1 0x62410343798666 0xe9e19a83a6840f))) (q (q (w 0x151a2b5c50b0ad5 0x14242a545478a12 0x152628485488a97 0x26424d7c09b135d) (w 0x6242ef49918a1a 0x27de19989f68bbf 0x21ea100c1810401 0x1404299487b8ba6)) (q (w 0x165e28285968a67 0x14d21d1c32d0745 0x140429b45358a02 0x166628285988a6f) (w 0x15820dbc17f036d 0xcbc20145618a06 0x6ee0bf81ba8807 0xd920dcc17f0371)))) (q (q (q (w 0xcac1b143658656 0x13de0c284f686c7 0x13e227ac18509e9 0x1cc49d44f9830a) (w 0x18e62ea86389277 0x197213ec18304f9 0x4c495465d865a 0xe76196839c9257)) (q (w 0xffa487c5db121d 0x133446c43ff865e 0x246e49f891a91b3 0x122f1c5e30009) (w 0x178400245e58bca 0x17863028190800b 0x642302c6070321 0x182c0c846078c12))) (q (q (w 0x64630681908c13 0xcf214ac6230529 0x193c19e460b8c96 0x174637885d0867b) (w 0x180214ac6e30529 0x191c2fd46018d1a 0x180e32386028bf7 0x1952306c6df0d21)) (q (w 0x1b7c2fb46238dbe 0x17f636f85fc8bef 0x12308c6df0c21 0x1b8430240058dc2) (w 0x182e370860a8c0b 0x1b3a323c6d70d45 0x1b5c303464b8dae 0x193636b864c8c0f)))))) (q (q (q (q (q (w 0xcf2304c6bb0c11 0x1a1c2fa433d8d76 0x17e634385f88beb 0x178a327c6870ccd) (w 0x1a1c32845e38d0e 0x18ce31d86328ca3 0x622f2c63b0bc9 0x65c00c4187830e)) (q (w 0x6360c68018832f 0x620bec17d0031 0x62c00c41898312 0x6560ca80188317) (w 0x6231dc7630031 0x1dfc00c46558ef2 0x1a1e3c580188ccf 0x62346c7870031))) (q (q (w 0x1e3c00c46918e72 0x1aee3c180188d47 0x69200cc6f70031 0x440d2400b8016) (w 0x5600a81a48023 0x13da0d2c7650349 0xcc427a44f78662 0x13e619884f889eb)) (q (w 0x13d227bc4ff09ed 0x13fc27c44f589fe 0x1b3e3ec877a89f3 0x63227dc50709f5) (w 0x1d840be418d8672 0x18ee194863a82fb 0x69232ac7d70ca9 0x1f7433341a58fb2)))) (q (q (q (w 0x1a1e3f486868ccf 0x1a42346c7e50d19 0x1fb435146918e82 0x1aee3f086ba8d47) (w 0x24aa00cc6fd0031 0x115432846d7800e 0x27fc1a8445f88be 0x13aa36fc7950f42)) (q (w 0xc2c19146e1898a 0x1bc633d86e88dc7 0x222a37bc39b1401 0x2862297c52f0a62) (w 0x1ce616082bf022e 0x1d8e00480d10db9 0x1b7a3b2c87d0c79 0x158c4dc477991c2))) (q (q (w 0x1dfe09981628ef7 0x16c1d3478380f2 0x1e2e1ea83cf0f0f 0x19223c7c39507a5) (w 0x3a2495c35d06aa 0x54c0ab80c5054a 0x179434a40e982c2 0x28060ee85e6854b)) (q (w 0x1e5a52ec765064d 0x297e1ca839b1136 0x16ba530c1db04f9 0x149c31fc3270c7e) (w 0x298e2bf857b048e 0x4400a800b126d 0x149c0d3852294cb 0x29a6004814294cf))))) (q (q (q (q (w 0x15ea535c1330951 0x1bc42534a07940e 0x29b613688988de3 0x24da537c6a90aa1) (w 0x1e9a538c115023a 0x19141914a738af6 0x128c340869e94eb 0x29de1cd835b0a2a)) (q (w 0xf523b2c7650645 0x16c0038a79924e 0xdec53ec3a714f7 0x23e416e8a1a94ff) (w 0x3dc21e4a1b858e 0x2a0e01781869503 0x14ca542c6510d49 0x13d2543c6050d42))) (q (q (w 0x264c33742a5854a 0xd6c27984390aa2 0x29e2544c3fd0736 0x24da53cc0070136) (w 0x23c0b24a8b80b6 0x2a3e08b8164951b 0x592548c95b02c9 0x3b40b04a9381da)) (q (w 0x55254bc133152b 0x35c3b14a998266 0x19f254dc40b0ec7 0xc42274a9d9292) (w 0x15441088560953f 0x1e845324aa18aae 0x2a8e0ef853294cb 0x13cc2c2887f0b52)))) (q (q (q (w 0x1ad455086eb0db6 0xfe4305864d0d42 0x1ba4354839b0dee 0x112c08587189543) (w 0x1542552c4e502f2 0x15643d2839b09e6 0x2aa6085844a954f 0x2aae26484cb06a1)) (q (w 0x1bdc556c3f31551 0x13c6278858c955f 0x12a2558c5e70d71 0x14449b4ab39406) (w 0x384513816302ae 0x4dc21687990e76 0x129c1f983fd0266 0x1ba433d839b0dee))) (q (q (w 0x14840f08580944f 0x10b40738a650a7a 0x108c54c84a881cf 0x1cec0738a9987e6) (w 0xd443d18a270962 0x171c2b18565154e 0xe6c3d085c30b92 0x1ba433d86a91426)) (q (w 0x1ea43d2879509f6 0x2a94236871881cf 0xff409987991196 0xe6c37b84a707e6) (w 0x22a434586e90cf6 0x149c47c85ae944f 0x1c6247cc44b0af6 0x232c552c32302f2)))))))) (q (q (q (q (q (q (q (w 0x108c54c83051436 0xfcc2548133085e 0x108c4c7840a8847 0x23e41f984a90266) (w 0x1744322839b09b6 0x1ba433d86eb0db6 0x289c258873b0956 0x10f2211c79b0f52)) (q (w 0xff4465c4a9152e 0x108a47cc7991286 0x19ec47c8a1301ce 0x1eac375866d0dd2) (w 0x1e6c3d487a50736 0x4cc09b8a3481cf 0x161416e887e8847 0x10a438c84230952))) (q (q (w 0x158c2a8835108ee 0x1e542ac85c90b8e 0x1aa433d87a50f42 0x108e22887a90dd2) (w 0x10a61ee83d91541 0x17324c7c1790645 0x26e2503c451140e 0xc3c532857b0a7a)) (q (w 0x12c439d8a070622 0x114421184290956 0x284c2b688f901ce 0x1ba433686db0cf6) (w 0x1ea43d2839b0dd6 0x1e743c9879f0f42 0x39e3cd87970f56 0x102a211c3f30891)))) (q (q (q (w 0x23e6226844901a2 0x14ec28f4a0786da 0x1e92513c36d1437 0x250c2368719155e) (w 0x1e9251ac7ab08a2 0x1e4c3cf8a350852 0x10a626d83e10f56 0x13ec3d18a2701cd)) (q (w 0x13641e38795154e 0x15ec1c588f8946b 0x39c1a384811533 0x282a240c4d9078e) (w 0x28d4240871902f2 0x13ec28f44818f56 0xd4c3d180e70a76 0x1e641fe843906b6))) (q (q (w 0x191436d86a90902 0x174437586e9143e 0x13641e387951152 0x39e21483e10f4e) (w 0x165a214c38b0af5 0x12062d485af0522 0x642073c0e70f51 0xf743284a3585b6)) (q (w 0x16a455185ac9543 0x12ea2d6c60b0d42 0x13d225dc64d0d06 0xd4c22646838d26) (w 0xedc1d685508d27 0x191e32386b4875b 0x1392551c5e70d4d 0x1e6a321c3230c86))))) (q (q (q (q (w 0xe2c29040e781ce 0x18f41934aa78a4a 0x2ad606982c0955f 0x13b255bc35b0871) (w 0xd1c5034ab988f2 0x2aee1f9858a940f 0x115455ec35d0739 0x584076843d0882)) (q (w 0x12942518133026a 0x1bac374866d0cf6 0x1eac3ac879f07fa 0x2ae43cc413586fa) (w 0x131c39d879b026a 0x1e5427584ab097e 0x1ea4073879d0f42 0x4c406280ea81cf))) (q (q (w 0x185410040eb825e 0x1e40b141318c0e 0x147c01b81cc826b 0xa5c14042018a42) (w 0x72c22ac2c50586 0x16f230ac1170c0f 0xc9a55fc2c708a2 0x150c1a84ac1858e)) (q (w 0x11fc23a83509587 0x2b1e29f851e958b 0x2b2628f83891485 0xd42560c6451581) (w 0x16ea244c4910912 0x194a565c59d05c6 0x25242c34acd8822 0x79c2c04acf8dd6)))) (q (q (q (w 0x2b4e51d8a6495a3 0x16fa56ac2e50b7d 0x2b5e2a2857d03ce 0x1b7e1a3834b0dbd) (w 0x284a518c4bf1461 0x15ec5094ad98a72 0xc3c1888a6495b7 0x2b6656c80e695bb)) (q (w 0x10042f24adf8f3a 0x12b43298ab303fe 0x1d643c9879f095e 0x108c37b4ae18aae) (w 0xd7c1ab879915c2 0x13cc28a835306b6 0x25243548adf0f46 0x1bac37486810d36))) (q (q (w 0x1e941cd87a91152 0x108e293879d0f36 0x2b6c509856515a5 0x2a92509c5b90b3a) (w 0xbdc13c879105ce 0x16fc2c782c70b12 0x1e8c27985570b72 0x18f44a486a91426)) (q (w 0x1ea443e86eb0dd2 0x1e941cd879509f6 0x108c073879d0f36 0xd6c47c87988847) (w 0x292c37b4a1386a6 0x1e6c21187a907fa 0x281c5184a4b8f4a 0x1e543d08a4b0f32)))))) (q (q (q (q (q (w 0x1582518c0e70846 0x15bc1088a4f0c8e 0x15442ab83870766 0x1ba434d86a90a2a) (w 0x1e8c2798a130dd6 0xe6c21186df1462 0x39c2d1879f0f4a 0x29ca211c7a90f36)) (q (w 0x28fc53283e10ad2 0x1e843ca8ac51596 0x191e56c842301ce 0x2b6421183c71591) (w 0x284236fc79509f6 0x148410081e107c2 0x1e5427d86df0c8e 0x1392323c79d15b2))) (q (q (w 0xff455b46df82f2 0x1a2436f879c9423 0x1b7e241871910fa 0x22a450f8a110f32) (w 0x1e6c22886470f46 0x284e07384230f52 0xe6c1af835715c1 0x7c5704a3189e6)) (q (w 0x28c41e5851b07ba 0x1e941cd84f31426 0x1a0434d89490d52 0x22a437586e90cc2) (w 0x1e6c3ce86470f46 0x1bbc50846478f52 0x287c34088ca9427 0xff43d2839b1152)))) (q (q (q (w 0x1144323847b0f32 0x39c3d4879b0846 0x108e51d820081cf 0x225a323c2650b05) (w 0x2540b14897872a 0x1292518c1331197 0x287c340843d152e 0x1e64525c3fd1152)) (q (w 0x294652883d2949f 0xdea539c36f0a3d 0x1b7a552c3cf0712 0x11443d48a4f08a2) (w 0xcec1b246df8f36 0x2ec2f2865d0cb2 0x128c2528025009a 0x145219dc43d0872))) (q (q (w 0x19661a987a309e6 0x112232ec3cf1136 0x19661f98a530cb2 0x1132527c11312a9) (w 0x128a43ac37110ea 0x196632e83950cb2 0x194c53282090bcd 0x1e9c3c8852b05ca)) (q (w 0x170c2bd827304f2 0x149c3ac87930f3e 0x7641fc83a90b3a 0x146c2c3858906a2) (w 0x23e4279835306ce 0x29cc2c7859b0f46 0x196429385b90b7e 0x1e843ca87a509f6))))) (q (q (q (q (w 0x22a434080e70f2e 0x1ea437589490d36 0x19762ba832683b3 0x76255bc42106a1) (w 0x196c1d141d98dbe 0x14e40e743a39216 0x1e9c2df82c30a8a 0x1be43c883f105ce)) (q (w 0x2ec2ee809501f6 0x25ec1a9844101da 0x1d643c983cf07a6 0x166232dc0e70f2e) (w 0xa2e2c3858d0516 0x1e941cc865b1215 0x114c22c87930f3e 0x292c22e8719143e))) (q (q (w 0x128c252804d072a 0x1ea41fe88a90d02 0x196e03781508733 0x1e740ec83990f31) (w 0x117454041d98dbe 0x1b7e12b85e68733 0x25820ecc1d90f35 0x2a2c1ea4a81808a)) (q (w 0x2a2e1b7889b10ea 0xd922e0c58f0b81 0xd9621e8439004a 0xdbc54580d10899) (w 0xff419d4a8b94a6 0xd1c1b388f88677 0x1b6c44c85ae95a7 0xfcc06b84a30cfa)))) (q (q (q (w 0x7341a58a71149a 0x16c01783a7126e 0xf5452f8451071e 0x7643d58a8b1136) (w 0x14940f285270f4a 0x1e5427d8a7306de 0x19f63cd80e70f2e 0x1e6444cca4b0f35)) (q (w 0x1e7433e89430f52 0x195c1b1467d83b2 0x164428b860b004e 0x26b429483eb07ce) (w 0x1e4c3cf87a70d3a 0x1bac34d87a301ce 0x1d6c1f9844e8d3b 0xf541ca805b0946))) (q (q (w 0xe54528475b879e 0xd9c4dc85590aa2 0x27f434e87a10eb6 0x1a0427980e70f2e) (w 0x1e8c37486a91152 0x161a34ec42f0f56 0x1c6432c85a5155a 0x1e6c34e845108da)) (q (w 0x1a0427980e70f2e 0x1bac4a4869b1152 0x19663d487ab0f46 0x15742bb820b0aa5) (w 0x145c32881d70322 0xf9c2c885930b5e 0x1e9c4d6852907d6 0x13cc3ac87930f3e))))))) (q (q (q (q (q (q (w 0x1a6c43e86d90d7a 0x1e8c37486a90dd6 0x1e644a188988d3b 0x19663d487a50cb2) (w 0x196232bc60b0cad 0x7660ec879d0cfa 0x145a32cc2530dbd 0x9f2298c531035a)) (q (w 0x1e41ea427d850a 0x1b7e1dc89b68cfb 0x15ea3adc1150895 0x226629c889b0776) (w 0xdbc44d878707a9 0xd141a584928f0f 0x250e02f81628927 0xd9c3c549ad87ae))) (q (q (w 0x227c0b14a4b868a 0x271e1dc89c694a3 0xcea449c8930b5d 0x139434486e70cf2) (w 0x297e32886d28677 0x16b2538c53914e5 0x16b636c85a9070e 0xf52556c1ff0aad)) (q (w 0x28bc3cb4ad9812a 0x102a517c7a701ce 0x2b7e05a8adb883a 0xf5402d8937005a) (w 0x24de1b7889b1516 0xdbc22680d114a5 0x1e641b78a2e9517 0x28be3ce80e70f2e)))) (q (q (q (w 0x5640e680cb1499 0x24dc1de802f0696 0x79444d83d50f0e 0x1e5427d851f0a4a) (w 0x289c0f28add06de 0x13ec292851f14e2 0x1cec2558795145e 0x1e740ec879b0962)) (q (w 0x1e64073879706de 0x35406680b4944f 0x1e645138937145f 0x145249bc0e70f2e) (w 0x2b842b78517004e 0x1a74145849b0aa2 0x22a434087a309e6 0x1a6c37486c50d52))) (q (q (w 0xfac32886d30dd6 0x12b43c9879f0f4e 0x1e940ec879d095e 0x100401385e48adf) (w 0x7fc28b85150d72 0x84429385611566 0x158c2a885570af6 0x1e4c1e7878b072a)) (q (w 0x15b43cd84af0eb2 0x36234ec7a509e6 0x163c1368a05027e 0x161c2c6840501c2) (w 0xe5424d83d3135e 0x15642b1855106a2 0xd9c28a85270af6 0x1b1434d869d06a6))))) (q (q (q (q (w 0x1ba437586810d52 0x15bc3d284f31152 0x1e843ca89370f46 0x12c439d87990f52) (w 0x764255879d0f36 0x1e7206cc0e70f2e 0x36606c81d909b6 0xd9e28f838f1139)) (q (w 0x1bbc485862306c9 0x1e4c3cf87a707d6 0x2b2c0e6456f81ce 0x15ec0f0822514ca) (w 0x147c29083730b02 0x29ac0ac42258a72 0x16842d682a70cf2 0xef456e85cd0b1e))) (q (q (w 0x14f41a58563072a 0x1e7c28f878b079e 0x1e5427d879b0f26 0xa9e3d5856d0a1e) (w 0x28c425483951481 0x173429e8adc86e7 0x3840ac43bd8af6 0x26bc04d813f00ea)) (q (w 0x3d401c812680eb 0x179406d80e50e32 0x12a402181590272 0xe541d3805f00aa) (w 0x17241a8807507a6 0x194c1de85650ac6 0x163c1b986f907da 0x1b9c2fd867b0b5a)))) (q (q (q (w 0xda421c86730cd6 0x1e7c3d082a706a6 0x1cec25587590f26 0x8943d5856d0962) (w 0x12bc256850f0ade 0xff43ca84fb03b2 0x1e7406c87a90f36 0x179201cc0e70f2e)) (q (w 0x2f43298ae10742 0x10e42c6802506b2 0x1a0435486c5087a 0x13cc45486e9143e) (w 0x1e7c3d280390f46 0x12b425787590f26 0x3641fe879d03b2 0x16fa01cc79b0f52))) (q (q (w 0xe202ac54105d6 0xe60ec879d09b6 0xa2a03ac369158d 0x19742d740bd94be) (w 0x1bac43e86db0c7a 0x36e1b583d481b3 0x1e740ec84e10071 0x3861fe843c8073)) (q (w 0x10e2072c13f02bd 0x21f44ab40f587fa 0x7662458920824f 0x1e2a112c7790071) (w 0x894153c3450712 0xafa073c0e70f2e 0x172c2dc422584da 0xe407384ec85d7)))))) (q (q (q (q (q (w 0x39e2ce85bc8073 0x13b21b5c5db0f39 0x1e843ca81d983b2 0x175c3d5436b86d6) (w 0xe601c836b0072 0x15ea1b5c5ef0601 0x14521b9c351077e 0x178c36943bd8bd6)) (q (w 0x15be2d8857a89c3 0xafc16181110501 0x172e08481648b5b 0x17ae1c781eb0a95) (w 0x12922fdc3e70ca5 0x3440c3465d826e 0xf8c3d8466b8066 0x1a761f886fa8cf3))) (q (q (w 0x183a373c3e10f61 0x76c10a83b50832 0x1d7a10ac149028e 0xf8c3db43b5827e) (w 0x183e1f887c08833 0x1be63e083e10f6d 0x1a7238cc3e30df5 0x24c38c469d812a)) (q (w 0x1f1239dc79111aa 0x1a74373475985ba 0x1de6085871a8d3b 0x1de23c9c05d0311) (w 0x13643e2890108da 0x1e560f882408ef3 0xed2373c6e70f81 0xb7432143b58282)))) (q (q (q (w 0x92c2f0464388da 0x13041a847978492 0xecc2b044c1898a 0xc1c16a83228f3f) (w 0x92412581908f47 0x54008875e8f4b 0xb6c2f347a78f76 0x1e9e00587a68f57)) (q (w 0x902048c0910485 0x2741eb493784ba 0x26be20e840892af 0x265e4cb81d10489) (w 0x912513c4eb0f6d 0x1482518c2430bbe 0x2941ea4a6b837e 0x106620c86fa94e3))) (q (q (w 0x245e25489170871 0x1e9a240ca5f0901 0x227c3af47a78f76 0x2c40f4838c94bf) (w 0x25c1214ab3815e 0x93c294863e958f 0x55c063815a8c7f 0x2b860f281d095bb)) (q (w 0x1c9a52fc0cd14bd 0x2b8e16689030906 0x2b96224866b0899 0x1342573c25d0afd) (w 0x23dc1934ae9814a 0x2bb656d844c95d7 0x28c2577c0cf0315 0x812578c0070066))))) (q (q (q (q (w 0x28c44cb81d10332 0x28c2579c99700ba 0x59257ac24500ba 0x23dc1914af795d2) (w 0x23de2e7830b059a 0x1744eb836f132d 0x1dd457cc16300be 0x2bdc578811b0226)) (q (w 0x2ba657484d1116a 0x112c578c38906f1 0xf943824afb889e 0x836106896095fb) (w 0x91257fc1c70585 0x275a580c189030e 0x252a4ebc333066a 0x2940b2494b814a))) (q (q (w 0x44c57c87709607 0x200c4a58af70236 0x133426880a5099e 0xb34575494b95d2) (w 0x26b604d89ac95d3 0x2bae08c81130ee1 0x5940b08a2f1349 0x13441b789ad15d6)) (q (w 0x7940e64af7916a 0x1dc20e6c51f0a4a 0x2aa40af80d50282 0x1c943a380950216) (w 0x5ec0bc81730e06 0x2c1e06a89a4960b 0x237c24181650896 0xb3c39288230216)))) (q (q (q (w 0x1d1a46fc8b5059a 0x2bac392814111ee 0x5940b180ed0216 0x111450646418c82) (w 0x19040bd8b050e06 0x5e43924b0586e2 0x190608586411613 0x5940b08b07089d)) (q (w 0x6c446f8b050c82 0x1e6c40a88b509a2 0x190657b89ab1296 0x5844d280a113b5) (w 0x13444a5811b02ca 0x8c23cdcaf7116a 0x18dc18048df83f6 0x1e6c32087b48c6f))) (q (q (w 0x44c51781608c83 0x2bde08c81648f37 0x26b43cd89a50eea 0x133445a84d106de) (w 0x5ac47b479b8c82 0x1edc0a081b10e92 0x42c08d87750e4e 0x5940b180ed0232)) (q (w 0x13343ce88b5134a 0x1e6c4d5894b0c82 0x6c416287b691ef 0x18f443c8235034e) (w 0x9340b7830b064a 0x4fc06987050e92 0x5940b08079012a 0x1e6c4d588f70226))))))))) (q (q (q (q (q (q (q (q (w 0x1e7445a84d10b9e 0x13464a58641099a 0x1906185816f0649 0x2a3a3cdcae30f6d) (w 0x2844a2479d8142 0x148e1c78522916b 0x23de39181130e2d 0x7324a2c36f0a49)) (q (w 0xa04160494b86de 0x11540e7819b03c6 0x6cc0d58960934b 0x26ae13c858a92c3) (w 0x195e195865706c5 0x162a4d6c24f15d1 0x187c1184a8f8d8a 0x2c1613c82b095c7))) (q (q (w 0x141c2848a731069 0x296e1278a5a960f 0x20f230bc6170461 0x2c2e284850b0af6) (w 0x2c361c7838b0899 0x2bc2587c0830469 0x2bc6227844b0062 0x2694588c02f08a9)) (q (w 0x1a4e22886929627 0x2c5601780310a49 0x2c5e08b811111a1 0x2c66003800f023d) (w 0x155258dcb1702cd 0x69c112478f8f1e 0x17bc112c23105fa 0x45c5774b1d8c3e)))) (q (q (q (w 0x148258fc2c3057e 0x3dc5744b218a72 0x1dc2574c1750b9e 0x592591c101020e) (w 0x238c3924b2580f2 0x1f3c47984d115d2 0x2c8c0b24ae989a6 0x256c3b84b27812a)) (q (w 0x28344f58163019a 0x27ac5748703012a 0x7bc1c64ae989a6 0x2c9c2c080b307aa) (w 0x93c38189f5012a 0x27ac5748247049a 0x1f3c25f49f589a6 0x134427584d311e6))) (q (q (w 0x2ba41b4852295d3 0x27d40d889f1034e 0x148e26884ed13d6 0x272608889c90581) (w 0x27243b880a11361 0x27ac29187b5163e 0x154a291c4d30f9e 0x13424f8c1fb09e6)) (q (w 0x4444ec49f583b2 0xda425f49d9822e 0x21e431e864095d3 0x1c0c03c85cf046a) (w 0x69c09f8747012a 0x23a40b080d3058a 0x59405084d311ca 0x1c0c12689eb13b2))))) (q (q (q (q (w 0x27ac4ec8165012a 0x22f44104b2989a6 0x4cc09f874702de 0x5940b080a111d2) (w 0xbc2474c9eb11ca 0x23cc4748b2313ea 0x148c16384d30f9e 0xf42474cb2911e2)) (q (w 0x26fc1dc83c11566 0x2c9c27684eb05e2 0x13444748703012a 0x134c3e789eb11e6) (w 0x1342178cb290a46 0x69c4e143c189d6 0x148e1dc83a687a3 0x249a474c38b124d))) (q (q (w 0x26c4a148f18712 0x26c1e989eb11e7 0xbc64f582f11567 0x1dc2591c14102c5) (w 0x3341ea889f006a 0x134c43b816502c6 0xbc64f582f111ca 0x15ea472c4f30b11)) (q (w 0x93c4514b278a86 0x2bf43f948a38bb2 0x187630e82369653 0x1ec247dc1b111f5) (w 0xf843fb44198832 0x269e4d380389657 0x212237cc6f90f61 0x26842e84b2d87c2)))) (q (q (q (w 0x4400586869343 0x27c0b24b2f9082 0x61c11f4b31820e 0x694008800b0312) (w 0x8fc02b8a829667 0x545994a838482 0x2cd608481609667 0x8fa59bcaa706ed)) (q (w 0x1ff259cc1e703c6 0x15945734b3b87c6 0x26061f1898095cf 0x29a59ec11b02c9) (w 0x207a59fcaf1038e 0x1c4a5a0c7f107c2 0x1c925a1c75708da 0x15225a2c82308da))) (q (q (w 0x11e44904549961a 0x1b844e74b4789da 0x24c04c80189693 0xf843864b4b813e) (w 0x2d3e08d8910969b 0x46c045808f1221 0x2d4e1f1870a96a3 0x1fc45aac3e30e05)) (q (w 0x2d661f0872096af 0x2d6e40083e30e21 0x1eda5aec4f30f79 0xfc43794b5f89da) (w 0x2d8e1f2872096c3 0x2bf63f98afd1059 0x1bfa5b2c3e31059 0x2bf44c0c981169a)))))) (q (q (q (q (q (w 0x2d361f187fa95fb 0x90a515c4ab1455 0x90a5b3cb150392 0x2922019c02d0066) (w 0x29262dd85bd071e 0x2ce412180590409 0x2ce60f381e30332 0x93c5b4c5290aed)) (q (w 0x2db62a1858296d7 0x16025b7c5390af9 0x9842c04b718a8a 0x1d960bc876496e7) (w 0x16742e6829f0b75 0x2dde1cd84a696eb 0x102c47c800906f1 0x2dee1c7854a96f3))) (q (q (w 0x154a5bec5b703da 0x15042904b7f83f6 0x249c1dc878a9703 0xc442e64b8386f6) (w 0xb3452e4b859556 0x1bb25c3c1790bb6 0x1bc2447c4f3111e 0x118c35146f1826e)) (q (w 0x61c58f4b898e2e 0x116c23187269717 0x1cd422e8830971b 0x11b43914b8d971a) (w 0x4444e54b8f900a 0x2e461ca89789397 0x2e3e5c68b8f1025 0x2e4e390845d0fdd)))) (q (q (q (w 0x23425cac29d057d 0xe2c5164b979222 0x11744174b998892 0xf843984b9b8e66) (w 0x16602c823e973b 0x90a57cc09d15f1 0x121c276405980b2 0x2e860898b00973f)) (q (w 0x2e8e1a283a707a5 0x2e9622885bf171d 0xd3c28484950b71 0x1da25d3c3490a1a) (w 0x1d7a5d4c18713ae 0x12525d5c101020e 0x13ea5d6c3450696 0x10bc17844fb8672))) (q (q (w 0x19ae19b866a85e3 0x1b7a58bc11b162d 0xcdc4e346df866a 0x2eae0848baa938f) (w 0x382473c8e709a1 0x41c54640e189a6 0x284626a8a10975f 0x2daa58dc6211635)) (q (w 0x176c4c74b6b8ba6 0x18560048614931f 0x284a1d1c32d0745 0x1c57c4a1389aa) (w 0x292649f8a4895f3 0x22525c2c1a11709 0x135435648958ba6 0x1b060d086c08d5b))))) (q (q (q (q (w 0x245a321c5d50c85 0x5fc4b0491789a6 0x14be280852e92c3 0x2cfa514c5db1451) (w 0x135c53b4b3f805e 0x298e2eb8a6294ef 0xcea505c5d71415 0x133c1cc433b899a)) (q (w 0x3d626980f48733 0x1bda267c5d914b5 0x5e432144d389aa 0x135e26b8a888c87) (w 0x18fa37bc5d91359 0xc2c372463f8bb2 0x296e0168a9e935b 0x222a544c1c508a9))) (q (q (w 0x13cc28b4a9f8432 0x29a60038a689763 0x14745704bb382ce 0x9c0db4bb5806e) (w 0x1bd41f18742976f 0x16410f82049773 0x26fc2764bbb847e 0x2efe1ad8518977b)) (q (w 0x59a5e0c11113f5 0xf8c3844bc381aa 0xa0400481ce978b 0x1424285857c978f) (w 0xde61bc844c8afb 0xb0a5e4cbbb0afd 0x4fc4da4bcb805a 0x2f3e5d18926979b)))) (q (q (q (w 0x152a541c05d1505 0x1c422a5c521154e 0x20025e8c80107ca 0xf9400c4bd387c6) (w 0x1b7c2754bd58ed2 0x2f065e0801497af 0x5924cacb4b1329 0x184c0db4bd98126)) (q (w 0x2a8e551853497b7 0x2f764f38053015d 0x18825efc5390b75 0x36a5f0c11b1626) (w 0xd641ff40a18142 0x7140c340db86c2 0x45c5804359963e 0x2bbc15f4be38222))) (q (q (w 0x16ec14e82c097cb 0x4400a86a297cf 0x14925f4c8450016 0x44455a4b37966e) (w 0xd645f18905156b 0x59a5f1c9d7014a 0x2c5c48a4beb8222 0x20125f6c00d11a2)) (q (w 0x20bc5f7c81501c2 0x2fce4bc8b3697e3 0x5925fac39b0aad 0x15942bf4bf78222) (w 0x2fee1fe858697f3 0x1ffa5fec4c51375 0x6325ffc70f07ca 0x141c0058011002a))))))) (q (q (q (q (q (q (w 0x300e00a81869803 0x2a92602c4f3146d 0x14a42d549d593aa 0x301e1318240954b) (w 0x2f2a604c6590ca5 0x18145ed4bcb805e 0x302e0f5854a97b7 0xafa606c1150581)) (q (w 0x14f42c04c0f838e 0x304e08d8afe9823 0x24a4518806117e5 0x18540e38b37014a) (w 0x9e41594bf389f6 0x305e55c84be982b 0x134438f872b13e6 0x10bc08c88f693e7))) (q (q (w 0x44408b87169833 0x4400a87169837 0x3076395800b0e56 0x54008800b0d75) (w 0x2c0c44c1f9072 0x2ac0a44c21802a 0x4400587688157 0xafa611c7f7002a)) (q (w 0x1b1c2c44c2584fe 0x1b1e13c84f316fe 0x309e284850b0af5 0x6c45bf899d0561) (w 0x2a124cec27909e6 0x77429b83af0826 0x155c2c685890706 0x267411885170a36)))) (q (q (q (w 0x223447584f303f6 0x189c362862b1326 0x189e0d882790562 0x1efa315c5390401) (w 0x11b44fe499d83f6 0x134441787330baa 0x540058774950b 0x5b43794c298022)) (q (w 0x8141204c2b82e2 0x62616c007005e 0x209c6144c2f8022 0x5400586669853) (w 0x2c12618c8350022 0x7ec0d882310c52 0x20bc3db882b1052 0x2cbe00a8b2e8c53))) (q (q (w 0x2132571cae30ba1 0x1632619c7c50362 0x131c27340c38186 0x8c4023820c986b) (w 0x185c1904047846a 0x185e1278324841b 0x64261bc277056d 0xa4628281d70522)) (q (w 0x26aa61cc59d1249 0x14242dc49ab87fa 0x6c44234c3b8a1a 0x30f611a88b70f7e) (w 0x30fe2ec85d710ad 0x2c7a52ec2cf14b9 0x24c6034c4180b2 0x27160cf89c49887))))) (q (q (q (q (w 0x2c0a622cb1702c1 0xb744c74b038212 0x311e0a088d0931f 0x311c0b14c499662) (w 0x15dc1f38a9e988f 0x313632c86d49897 0x16ac23282930b2e 0x1db2627c3230b5e)) (q (w 0x2a8a628c25b04be 0x314e2bb83eb03be 0x302e45f81c71815 0x8c4119801f0375) (w 0x315601181b88377 0x312c23285910b51 0xc2418387aa9897 0x1eae1278325114a))) (q (q (w 0x243262bc0971319 0x18440dd4c59827e 0x106c43d4c5b8bc2 0x119430889fd0376) (w 0x174432985e10c3e 0xc940fd87ab0612 0x1eae45282db05ae 0x145a43dc09302c5)) (q (w 0x2ede2948a37176e 0x317617b85710aa5 0x154a2fdc6590bf5 0x2741204c5f9326) (w 0x318e58a8b3698c3 0x2342632c14113cd 0x123c2de4c67813e 0x6fe0df8b8098d3)))) (q (q (q (w 0x1db21b5c36b0ba1 0xf525c0c26104ba 0x13ba635c9b90852 0x1b845cf4c6d891e) (w 0x31be09989048dc3 0x9144cb803714e1 0x3b4099816698e3 0x1c8c62c874498e7)) (q (w 0x1c04468817502de 0x31d6049809f0132 0x39263bc05d11a1 0xcc63b40e58202) (w 0x21f263bc0cd0482 0x31243a24c7993d6 0x3340ba816f0e46 0x312663a816502c6))) (q (q (w 0xbfa63ac4eb1009 0x69c11e4c7b952e 0x14ee29d8580847b 0x13aa570c02f15c1) (w 0x158c4df4c7d898e 0x1976258865c98ff 0x1782640c4130b31 0x15943b64c838c22)) (q (w 0x2aee2c78aba990b 0x2042643c5430b01 0x234a644c7b304f2 0x234e0b081630202) (w 0x82c2f085dd0036 0xc8c17e82cb0592 0x17bc099813b0272 0x17443728a210c8a)))))) (q (q (q (q (q (w 0x201c3e4880311ce 0x6e64487b30ed6 0x22143d98c7b0565 0xb34191863d0c4a) (w 0x1ecc644801b0e46 0x239e2ed8c748037 0x311e0728b31188d 0x6c62487010126)) (q (w 0x5e463a4c4991ce 0x6c6248c7b8e46 0x4fc468401b91ce 0x2cc462388d30132) (w 0x4fc0a08c66988f 0x3054076816102ca 0xc9c31e86251022 0x1c8c16688e7048e))) (q (q (w 0x59463b816291cf 0x59409f8c669893 0x4ec5114c6782c2 0x17740218c6698ef) (w 0x3cc58281d50bc2 0x2e1c31780ed01de 0x134440285d1144a 0xb343b588070f92)) (q (w 0x3140aa40f384f2 0x2644688c67027e 0x239c062cc49013e 0x6c18287b3188e) (w 0x6c6238c7a8037 0x6c4d687448037 0x204a473c3c1048e 0x176c2eb880518da)))) (q (q (q (w 0x5cc63a48e791ce 0x6c3a288e71893 0x20444f7899891cf 0x31fc2734c67910a) (w 0x1d141858c6698db 0x1ecc166831f0c7a 0xc2c473872302d6 0xc7e123801b0e8a)) (q (w 0x4cc51088e309a1 0x1f2c4048b3111a6 0xb3445e8a2091a7 0x9e4469872313de) (w 0x1d1418587b31022 0x31b42bf48bd8036 0x17644028813101e 0x1f2c40485db0bae))) (q (q (w 0x312445e431f863e 0x6e00d8745063e 0x50a18fc2791441 0x58c06688c31632) (w 0x1f2c40484bf17b2 0x1d9245ec0930036 0x3cc4084765859a 0x13443b28309060e)) (q (w 0x131c6238723100a 0x18f2079c01b0f66 0x234e192876598ce 0xc2c3d9880502e6) (w 0x239e12380f30e8a 0x22f438087650c81 0xc2c3d9824711ce 0xc8a473c0f30e8a))))) (q (q (q (q (w 0x1ecc40281730eca 0x23f407987450616 0x7c44848c788ecb 0xc8c31e88850602) (w 0x22f44f7870102de 0x1d1418588fd0eca 0xc7a3b2c8e701e6 0x1344185881113de)) (q (w 0x242607987b30e8a 0x321c407825911a5 0x1c043a2816f0616 0x1d9448484bf117a) (w 0x1f2c40480f311ce 0x2662079c01b0f66 0x15ea3b2c63d110a 0x12fc2a188bd8b8e))) (q (q (w 0x17644028813101e 0x202407985db0bae 0x321200dc01b0f96 0x174c55240f39672) (w 0x1b0621386c091a7 0x8dc28d81fb09f1 0x17dc07f801d004a 0x9bc13b87970c1a)) (q (w 0x6c415882b5160a 0x146c1c1853684df 0xefc1a842778a2e 0x13b41dfc57f1282) (w 0xac227cc9ff09d6 0x2032168c2d10352 0x7ec4d048e783f6 0x13ac2628bbc9213)))) (q (q (q (w 0x13e627c880e9343 0x204413c89091019 0x1ecc40285db09a2 0xd424f7c01b0f32) (w 0x32042c64aa58ac6 0x1b5427a8c498b12 0x319e2f085e70c1a 0x165a636c2cb0592)) (q (w 0x11b431c8a290836 0x92c2f386d504de 0x22e458282f70462 0x187c31786db0d36) (w 0x176c0d885d10dd6 0x31da137c3070612 0x2fc20185e303f2 0x1b142c4858d0b22))) (q (q (w 0x155231cc64f0dd2 0x5e402684cf0f3e 0x288c05d80ff0bc6 0x1ae431c84f503f6) (w 0x17842f385f90c1a 0x2c1416881af0322 0x289435486450c5e 0x204413c86e90ba2)) (q (w 0x1dac40387c904de 0x134400d87990f66 0xc1c18488050bb6 0x13647e881313de) (w 0x200c20b841b11b1 0x178c05f858b0b32 0x1b540fc82f9003a 0x6442f38231046a)))))))) (q (q (q (q (q (q (q (w 0xadc1658317062a 0x18bc4088279160a 0x1ba42e886c50c3e 0x1dac40387c90362) (w 0xc2440285db09a2 0x31b207fc5a3060e 0xc24158831511be 0x4ec401426f84f2)) (q (w 0x178c09c880285a3 0x13d40fd8a2305a2 0x179c30686d51892 0x6bc0d481910bc2) (w 0x1b1430f862f04de 0x204413c86e90ba2 0x1dac40387c901fe 0xc2440285db09a2))) (q (q (w 0x27bc02685a3060e 0x13600d87990f66 0x8c207fc07918e5 0xe1c29a426f83e6) (w 0xb4610982190aee 0x13ac0598391097d 0x1f2c404807909da 0xc0454b82b48a6b)) (q (w 0x186430d88db0bd2 0x934380853512ba 0x20340fd820d048e 0x1d12106c1b10bae) (w 0x83429ac30b18fa 0x160443484ea841b 0xc84123824f101e 0x7ec17e88850c7a)))) (q (q (q (w 0x1f2c4048c89101a 0x23f4106880b0bae 0x6c3cc804d1026 0x6e02685350f66) (w 0xc0a106c425077d 0x7621dfc8db11ce 0x6c02687cb1012 0xb8c172876c8037)) (q (w 0x182c33b846e809b 0x16042b38ac288df 0x7ec17e45678afe 0xbf4060827c8bf3) (w 0xcc57740c18602 0x71c57f82bf00b2 0x1c8c5c78a0a84fb 0x21f436c863d1026))) (q (q (w 0x186626888050bb6 0xb84079c0f30afd 0x18f419382470c32 0x176c26882c710fa) (w 0x163230dc01b100a 0x1e7c2a9463989e6 0x81411f464f85ee 0x26a4193467780b2)) (q (w 0x162429385a70f3f 0x69c40584f30a2e 0xb041618aff04da 0x18f4362869b0212) (w 0x21f437486eb0c32 0x176c268880d1022 0x186c409801b100a 0x2e04079461b901e))))) (q (q (q (q (w 0x1b92079c01b05c6 0xc142e647b3860a 0x27f437288698956 0x16742bc85bd08a2) (w 0x176c1238b811596 0x1db246cc01b101e 0x2b2c2df85bb0d82 0x1bac34d85170a4e)) (q (w 0x69c0de881109e6 0x236413e8c411016 0x203c30d80f3101a 0x176c268801b0f96) (w 0x313c19340f3900a 0x186e2ed863d0db2 0x152a360c10311a1 0x6c59c81c709f6))) (q (q (w 0xc1c6418bb691b3 0xc8c279825704a6 0x18f430d869b064e 0x202c294887d0dd6) (w 0x6c155876b100e 0x236430dc8130bb6 0x201426882c7101a 0x23663cc80f30ada)) (q (w 0x1b941f58c4b1021 0x201c3e4824711bf 0x21f436c86bd0ed6 0x1e5406048e78bb6) (w 0x2edc3f784f3012e 0x1814380861307c2 0x201c1298259062a 0x6c3cc82ab0ed6)))) (q (q (q (w 0x17442f782d705b6 0x176c26886eb0d36 0x1b6447388df100a 0x21f416d82d70d7a) (w 0x1f24405861b0a52 0x176c268876b100e 0x2632060c813100a 0x13ec605461b98a2)) (q (w 0x6c2b687cb04fa 0x3cc46c880d0182 0x9c2f140c18f32 0x15c41d085170a2a) (w 0x9ec17b85530aae 0x19640c886d51892 0xc9c19187a304ae 0x18f435486c50d36))) (q (q (w 0x13cc43e86e90dd6 0x1f2440588111006 0x168c2ed876b100e 0xb9c39182c7101a) (w 0x1e5600d804d0412 0x13ec58a8c57166d 0x1e540e3861b0486 0x16f230dc01b05c6)) (q (w 0x2b2c2ce8547071e 0x27f41f38acc8f2b 0x16fc13984510bce 0x14b41048589159e) (w 0x1db42c785270a56 0x69c0de8a490a2e 0x1dac40387c90b5a 0x1b14408801b0ada)))))) (q (q (q (q (q (w 0x202c375869b0dd2 0x23640cd879491b3 0x6c405881109e6 0x23662b6880509a2) (w 0xd41bb86d715dd 0xafc27d8aa70a4a 0x186c46c81c715fe 0x1e6407980c1101a)) (q (w 0x176c268801b0f96 0x7b451e40c1900a 0x16bc20b859681e7 0x2ac42b043778b56) (w 0xc2418382db0b2f 0x21f431e86e5064e 0x155c2ac83af12ce 0x15b440884f316fe))) (q (q (w 0x7ec409876b100e 0x134437486a91016 0x1eaa30dc8050bb6 0x93c36bc3e707d6) (w 0x18f436c861b101e 0x1dac40387c910fa 0x176c268801b0556 0x186e4068813100a)) (q (w 0x2dfc2ab83af0ac1 0xb6c62d47ab8d52 0x187c1848307064e 0x21f42e886e50c7a) (w 0x6c155876b100e 0x204c40285db09a2 0x233246cc50f03f6 0xc04099801b0556)))) (q (q (q (w 0xaa2473c1fb11bf 0xefc1a8826d0b3e 0x5540ad813300e2 0x2aac00d82e101c6) (w 0x237a154c8090f96 0x10ac2d043bf860a 0x1bc5c2859f82b6 0x2aac154876d0aca)) (q (w 0xefc473830b0e8a 0x1ba430c85ef142a 0x1c0429d84fb0ba2 0x202446c8247049a) (w 0x176c268801b0f96 0x186c40681fb100a 0xefe12786e48553 0x21f431e86d90dad))) (q (q (w 0xaa4407824f0bb6 0x201c3e48813101a 0x134400d82ab0ed6 0x165a154c0c1100a) (w 0x155c11883af0356 0x1bb435488eb16fe 0xc1c40884f30dd2 0x1dac40386e50612)) (q (w 0x158230cc1fb0ada 0x155c2f383af0d72 0x2424354827316fe 0x201c40884f30dd2) (w 0x92c0fd856d0ed6 0x1ba230dc6190492 0x1ae440884f30f56 0x92430d83070bce))))) (q (q (q (q (w 0x20340fd86190496 0x176c3b588071016 0x159452a46198ada 0x13ec51f876d0c37) (w 0x134430c85391596 0x1b9230cc01b100a 0x176c3d946d78bb6 0x1b5462447ab849e)) (q (w 0x25842f3827b0f67 0x22dc11881d70092 0x1b1447583270aae 0x1ba4376863d0d52) (w 0x1f2440884f310fa 0xc1c0fd876b100e 0x168c40586e50612 0x2366406880f049e))) (q (q (w 0x18f443c88850449 0x7ec12785db064a 0x13600d804d101a 0xf841dd80791309) (w 0x17342ac856b1146 0x1674293853f1556 0x13ec51f876d1596 0x2024026830b0e8a)) (q (w 0x236440681fb0f96 0x6c30c880f0f56 0x13626888050bb6 0x2342112c24f0dad) (w 0x1cc1e283a515ba 0xe2456483511556 0xb1c2dd85bf0b36 0x8c443c863d064e)))) (q (q (q (w 0x148428f81a70396 0x20142ed87cb1012 0x1864407824f0036 0x1fbc56c870080e7) (w 0x16b428e83e107e2 0x1cc29f8b850b66 0x203c00d88050f96 0xc9a039c19f0c32)) (q (w 0x21e431e86bd18a6 0x2b042d6451d8bb6 0x148429385770d86 0x156428e8231034e) (w 0xc1c3a284fb00e6 0x67c10482250616 0x1eac46c850f009a 0x203c127880d03f6))) (q (q (w 0x30415485a30c32 0x134400d876b100e 0x22da026c8050bb6 0x15c4684073964a) (w 0x2f344668165175e 0x1ca060c1090556 0x30438040738c3e 0x1d140bc872302f6)) (q (w 0x306402801b02e6 0x13cc37486a90aad 0x136060804c844b 0xafa060cc470e45) (w 0x27aa154c299053e 0x4245ec451d9606 0x1dfc04c8c448a7f 0x1d122b5c01b0266))))))) (q (q (q (q (q (q (w 0xc9c4d682dd0182 0x131c06240c18bae 0x316182830b0e8a 0x69c3f7835f111d) (w 0x90411f85dd014a 0x7fc0fb827b0bc2 0xbfc16d82d703e2 0x91c06283230602)) (q (w 0x1f2437488db0182 0x3062eb876b100e 0x18f40608bf31015 0x175c026856b10fa) (w 0x6c40688111026 0x3162eb887c8183 0x1e416e85cb0e45 0x6c2eb88b7064e))) (q (q (w 0x91c12784f88c33 0x18f42e8861f0c32 0x1f2c404880d018a 0x1e6440985d7009a) (w 0x76402640c18182 0x30606088090f96 0x16b2062c39b1335 0x29463544f9837a)) (q (w 0x6c40489eb17e6 0xc044c185168c33 0xc8c31e88850d2e 0x24a4405852909e6) (w 0x18f4442830103e2 0x1c8c16e85350646 0x27ac28e856b014a 0x204c2e7804d101a)))) (q (q (q (w 0x1864407801b1022 0x1dfc2f8451d8182 0x25bc19280790c7a 0x15ae40681fb0b9e) (w 0x14743cc857f048e 0x17c602680c10a6a 0x17c4407824f0ad5 0x1e64060804d0a6a)) (q (w 0x171c275451d8a3a 0x27d228ec04d0a3a 0x147406087cb1012 0x7ec31b88b68183) (w 0x5ac46187228a3b 0x13ac26384bf0e8a 0x30402687cb1012 0x30622d8bd2809b))) (q (q (w 0x139229ac0e10d0d 0x15143e040c18182 0xcbc220456b8f4e 0x95419345f18656) (w 0x18661f0885484ab 0x18de3fd83e1109d 0x1c4234bc26716e1 0x30606084e508b6)) (q (w 0x1c3a1c9c393007d 0xbca361c7ff07c6 0x1c8236bc87d0c7a 0x1d6438d476b973a) (w 0x44610475992e6 0xba42de4799834a 0x78410047ab8b3a 0x228e1a980f4910b))))) (q (q (q (q (w 0x2ee246cc841165d 0x1bea060c0c10962 0x93446fc711059e 0x1aca473c3250646) (w 0x12dc32948fd8bba 0x134c3ef44b78972 0x201225cc32f0f9a 0x2a843d2495d8bb6)) (q (w 0x1fc409b874292cf 0x260e0e185ac92df 0x16a628285010b51 0xb5c16d83090321) (w 0xfb417986e50ca2 0x69c16382c2930b 0x16fa4c6c235064e 0xccc28f499b8a72))) (q (q (w 0x13ec29049a98672 0x19ec1d584a693df 0x2ba253c4af0dd2 0x54617414b8296) (w 0xc3c0aa49f58016 0x16745ef40e381c6 0x25d64ba8852947b 0x2ac62eb824f14b9)) (q (w 0xefa560c2671821 0x5ec37a43bf8bb2 0x6c45df4ac382e6 0x2c0e1ad851a959b) (w 0x2c9600980170ccd 0x576083808f02b9 0x2cbe3d882cf1001 0x2e063d382cf17d1)))) (q (q (q (w 0x4400580150d21 0x2ede0a08a0e973b 0x2fd24d6c1731359 0x5cc3a14bd383f6) (w 0x9e41fe858c97d3 0x26b62ed89ac9817 0x205c3b787cd1115 0x20ec3f1888a9823)) (q (w 0x8845fc488b8f0a 0x19c13280b09843 0x4ec2f140678116 0x31162b18a54985f) (w 0x228a617c139185d 0x86c3cc4c4788a2 0x312e0d88bb08f33 0x214a5a9cb530ff5))) (q (q (w 0x7ec4274c4f83f6 0x314e4f8874e98a3 0x1dc262bc1790e61 0x31ae00a80110016) (w 0x2002636c35b1091 0xf84639c72108da 0x20646354c7590e2 0x39e17180e698d7)) (q (w 0x1bd24fac70713e9 0x30ae615871302ee 0x220426c8c7509c9 0x1cc40b687529103) (w 0x2cb659687f882db 0xec436d841b0901 0x1bac294889507d6 0x227c0ca448193fa)))))) (q (q (q (q (q (w 0x31de1a5849898eb 0x2c1c1b38a071139 0x215a1b3c50f06de 0xdc4d2486190c2) (w 0x260a63cc76308aa 0xdbc22649838336 0x6940058c0298f7 0x12c43a141a58022)) (q (w 0xa741404c038fe2 0xd422289f698ff 0x27ee08189fa93ef 0x2f1e5198bc70b59) (w 0x203a5cec74d1739 0x241a640c73108ba 0x26c4c049078282 0x2e2c0e58b1e990b))) (q (q (w 0x322604589428397 0x2cf2645c1171519 0x26c48e4c8d96a2 0x29c5178910991f) (w 0x49c3464c9180ae 0x582649c6670d46 0x32440b24c958282 0x2002648c11b02c2)) (q (w 0x306264bc7110106 0x42460d4c198216 0xa460bf82909837 0x19725f6c01317d9) (w 0xb8c5f344cd899a 0x22962ec88a48cbb 0x2a8a5b4c5d316d1 0x140c2cb4aa38a02)))) (q (q (q (w 0x63e0c782d08b2f 0x159a168c18312bd 0x5c5f645678342 0x135626a8b7692bf) (w 0x83252ec5d714b9 0x9942b3420d8afa 0x1f9c07a87c896ef 0xc45764be78656)) (q (w 0x2da440f403194b6 0x1d54629875094b7 0x4d609a88b697db 0x2bea629c61f0266) (w 0x1d42578caf11766 0x2f2c4884c99826e 0x5840b280571392 0x2d8c3984bcb8236))) (q (q (w 0x27240e54b638de6 0x327663287749937 0x327e27689ff092d 0x206a650cb891925) (w 0x328e21f80e106b6 0x1cba2f8c5f10f91 0x206a406c80d08c6 0x152a652c74f026e)) (q (w 0x118c3964ca7838e 0x24cc13e480b9016 0x79433b427d838e 0x145c01386569953) (w 0xccc1a18a4c8caf 0x32ae1f28708949b 0x1d22656c3e50e15 0x7c41804b439686))))) (q (q (q (q (w 0x66c27c4caf8482 0x32c62a4858089f3 0x296e40d8a5b1045 0x215c407845b1059) (w 0xd4c0d389349967 0x16341e8851a996b 0x112c22683f306a6 0x32de1638bca87a3)) (q (w 0x293619f83371499 0x18fa65cc1bd00b1 0xb7438b4cbb85ba 0x24140498980997b) (w 0x5ec5a54cbf82ce 0x330e0bc87169983 0xf52650ccbd1941 0x49a5e7c097179e))) (q (q (w 0x32f640d872505ba 0x33160848cc102c9 0x283e5078c8502cd 0x1152642c10f172d) (w 0x172a663c2c501ae 0x31943464cc9812a 0x5ec29f870c9997 0x275e4eb8b008a7f)) (q (w 0x1bca666c09502cd 0x221c31f83f105ba 0x1b0608786c08c7f 0x32f450f80e11261) (w 0x18fc63288a9077e 0x136408d804d171e 0x18fe08480ed0072 0xb6c16b8503153d)))) (q (q (q (w 0x2dac1f3886510ce 0x18f435e869b114a 0x14a443e86eb077e 0x18fe31f8a0e953f) (w 0x5e459a89e70de5 0x225231fc63f02f6 0x140c23284810b22 0xfac5b58865153e)) (q (w 0x21f437586bd0d36 0x2a7e01c8a0f8a52 0x18fc54f89b50ccd 0x2dae59a8716953f) (w 0x18fc54f8179136a 0x116c225804c8c7f 0x28d44524a9f88a2 0xc1c25683eb0ca2))) (q (q (w 0x27f4253863d0612 0x206c51ac87d077e 0x20cc3ed877d0266 0x333e01c863f141e) (w 0x21b4026810f1349 0x13645078ccf08b6 0x28d2667c00f0072 0x283c41987db0efa)) (q (w 0x35454f881b0072 0x4cc5078667019a 0x283e66780390c7e 0x1b0606686c10e2d) (w 0x28d60a081090e25 0x333e0bc817302ca 0x334631f8057141e 0x334e06681090e2d)))))))))) (q (q (q (q (w 0x17bc11a897105fd 0x174416383170c3e 0x25c603c824f024e 0x25c4333813f0e9d) (w 0x334c0b9813302ca 0xe42718cd102f2 0x261231fc63f141e 0x12b4632870d1366)) (q (w 0x1e144fe83b1114e 0x21f431e883b0fc6 0x23344384971903e 0x25c426c82ab08b6) (w 0x1e92438c63f0072 0x51c3288323051e 0x1194234830b135a 0x5044b88753114e))) (q (q (w 0x18f441d87e30f0a 0x207c253887d0bfe 0x18fc43880390266 0x11a64da868c851f) (w 0x2a7c4fe813f114d 0x11a4438c0cd01aa 0xa3e31f828f0d1a 0x1d4c3868bcd1995)) (q (w 0x18fc147817302f6 0x120453887f8851f 0x17c421f80e106a6 0xf8436c8a1f0b52) (w 0x13465e887d1152 0x18840768109171e 0xa3c26c809902ce 0xf8460189fc88d3)))) (q (q (w 0x24d44d6874e8c7f 0x91412081a7048e 0xf4c1ea806106a6 0x1bac34d863f013a) (w 0x1b9410c8b68813b 0x106c32986590bce 0x49c44a82db05ae 0x1af4294886510ce)) (w 0x1b642d486eb0d36 0x63f90fa 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14499438098204019736582),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,657604719695413264),(13,14362787926),(20,7379490355387416322188),(24,968356393055805575),(25,96768768532615),(28,11677712430),(35,3367548648892260790728930442054176270729756678),(38,1753174),(42,1121523315305160857),(44,96768768655499),(51,132502762168459),(57,1950141109204549679),(58,1121523315976560841),(72,792729752825897095),(78,313088857594071265611697180162925362085920),(80,13893181575),(85,703177749821777115434740563985),(90,1040449725517127830),(94,61479228978961233119319965065135325250),(96,479158782871113348119044920772067567788064),(97,13651108582381641228307),(98,13355929156955451023407),(108,38690090848692412147499040),(109,2089335804690251633263741172465674),(112,12618090910408166268950),(113,990891434361176217),(114,86321931640974),(115,136903694672053),(116,8117522241875204046988),(117,65289816507438526236926088),(121,1040455771153162409),(122,12618090910408166268998),(127,1812127759),(147,38690090848697360352739384),(152,2150183021712667094620374800023562),(154,1360171757042270255),(165,5792975779010389852296),(174,84672664182919),(182,8855139800492855271457),(190,80273610948643),(195,873790146729820294),(196,873792345753075846),(197,873796743799586950),(198,124804368777350),(199,911232676960712175905661231149),(200,14905419600110310195234),(201,873791246241448070),(202,873793445264703622),(203,873797843311214726),(210,1026919682631073959),(219,10846928735012546469894),(220,10847144907794660253702),(221,747804643539490373091471999016),(223,1121523315976298665),(229,8523269561548874596490),(230,8523413684433464967302),(231,1035923583082487942),(232,1035927981128999046),(236,136904500322498),(256,8560329705972183711912),(258,11544125578),(259,11678343306),(262,1085489020795371696),(266,25942769225122153478127861994331950864809295323162),(274,38689869460746878073782314),(286,792729753094307879),(298,11806492698715493761041),(311,1360113478899441702),(315,891425031574052344718489354278),(318,1040432681274704047),(320,12081062034),(325,112443752355270242096283730),(327,41210936217145001308512552325196030046),(328,1819518574713471015),(330,126034796609696959604080660),(338,262474119589653374185372729350),(339,14564319433),(340,103916131229862),(360,247607957162471252242194317318),(373,1121526614914212056),(376,778327),(377,11806492698715896414225),(399,4722884448507866308634),(413,11693295535792812055505823179131254668426733699104),(414,14794739153262386675778),(428,7158165463547801387146),(433,12027664488512367419398),(434,6937391252185562137352696987500616),(435,9150666051479267893455),(437,576512433376804890),(441,72846340947973834312057026),(443,931043344366741608341088698420),(444,69521204589668203077222534),(445,8486466158039662133442),(454,109412682498185),(457,1049431081818857606),(460,12618009843415447429145),(462,2028466290842674116885172300431366),(465,262473514573395310948597170186),(467,13691871370),(470,1630361895557636173),(474,819741454247182390),(478,1400676665629884486),(479,508958438966288416),(480,1802335),(488,7505377983709173572520184189345890),(511,2028466291749516060052333485178886),(513,12470404365078758055954),(515,14363033811),(516,117661972979858),(517,14228807826),(524,1008919578443644982),(529,75264192600716640590938286),(532,132506990485703),(554,100616455241874),(559,122408203798455938494070850),(564,22655951781143005688436332327208867606707821068320),(567,2434136767347830231678982132613144),(571,8412692696941886718105),(576,174244678749431240544524034151255879729184),(579,8412728726838417309849),(580,9187505488733100589209),(582,16174096433),(585,1117015867454570701),(595,4722803383716654194714),(603,123314123386407213708361757),(604,70374918840387),(605,247616118703174372530829410332),(607,1026944424931295426),(608,8412728729037172129949),(614,1558298803491717149),(615,11806425144171730042905),(616,1835103),(617,4722848418613416312911),(618,12765628834750780792858),(619,284758853980834210783664201807),(624,13761568335255637671942),(632,1666456664415027250),(634,194620672491619),(635,194621209362531),(636,101167352111273),(637,227),(654,3947873474142919671822),(657,14832722058),(663,2454431560583041301546289728946210),(664,13208413748962376736809),(665,13282160193960348811304),(666,846795117755520938723466993686),(667,13282196226605859799080),(669,132506654941360),(671,72542301473422783124611105),(675,1080992019110232232),(676,9150634525731381903510),(677,9150666051479267508390),(687,269902968788123804504984715298),(688,1639371844329504812),(691,9187564032778806100141),(693,75264229273503114548084790),(695,1121531013564825817),(702,16175112368),(715,33853944681719847509622818),(716,1675405039931916340),(719,74962440711598410707476620),(720,136355885252788),(724,1693423836756484184),(726,101167352152230),(736,1121523865061097589),(741,12282175630),(744,28992077918),(750,14351864145614343323654),(751,11879669898),(752,14315123789751604543522),(753,14942159955973048975366),(754,15089733908562725388294),(755,15089887040847405711394),(756,3449143),(757,1117024664621359281),(758,2810167),(759,3547451),(760,1540348726613663766),(762,3318031),(763,3186967),(764,1414189110893363247),(765,2292159902540046336915620455915554),(766,3186971),(768,3514653),(769,3547421),(770,14499591230488700059682),(771,1040432129304051847),(772,14794739135668052885538),(773,14499591248083033849922),(774,3187043),(775,1080963972637048849),(776,3186983),(778,15503646855),(779,11806492730052850343968),(780,131949046538319),(781,136905372786861),(782,4722789847075960176654),(783,3547439),(784,118209782169742),(785,3187015),(786,3383607),(787,19940752691209069401735408180477222959),(788,69521499588894111922782255),(789,75264524642109965081100456),(791,3547447),(793,3350841),(794,1414189110893338650),(795,131955220627553),(796,13651108587333000773682),(797,80273610948675),(799,21270102383926278005339998416695525408),(800,1441222252724199441),(801,4464548966684787441689),(802,3547457),(803,1085497268139040913),(804,2028448957264014187361744988487686),(805,3252597),(806,14647165200672710262850),(807,901329760518984575618105368620),(808,14942313105852063088706),(809,15052993570294320398402),(810,80273610948709),(811,487301631484064890391735115939970007236679),(812,15089945614031377539106),(813,6936754980772325261457),(814,1121523862846480534),(815,3481935),(816,3514703),(817,3187027),(819,1035908187906162790),(820,2810177),(821,116009685147786),(822,3449175),(824,12655551931824233791558),(827,96768768704678),(828,927841585306451985),(829,3416411),(830,13893156879),(831,264948790558054204299589271594),(832,3514715),(833,222108463186019),(835,80273610948722),(837,3514721),(838,1080944184179867760),(840,702641815480746012),(841,118207567044679),(843,136905372278929),(845,3449191),(846,819733754846912566),(849,1116972981198831736),(852,3416427),(854,32342381650910976496230442),(861,80273610948714),(863,3481969),(864,55314075418151553732362264),(865,113259362271329),(866,3416435),(867,35063092006408789804113967),(871,125903880405126),(875,4722789852024097996817),(877,3449209),(878,8486326530506415587462),(879,1026942225639629000),(880,1026944423119003801),(881,1441222253261094941),(882,576512433376854048),(883,1080977172481187894),(884,27918336094),(885,28186771550),(886,28455207006),(887,23019389022),(888,4722789871818260430877),(891,34154183757651457591156758),(892,1080987069697146934),(907,684627416971264024),(908,819734303528837174),(924,8486331036855090684078),(925,819733753772818478),(940,136351656902713),(941,972895731106373779),(943,819735405792378934),(945,1035943925054292115),(946,1445718706331508762),(948,927821796849270862),(949,1080977170467921944),(950,963869287847886934),(952,80273610948698),(954,1008886590141939808),(956,9150404798711757217846),(957,9150670554529273585864),(959,1163291),(961,221199),(963,127008023109836),(965,13893206214),(967,13356375032561155268650),(969,873792346357121158),(970,75264487744095128357609640),(971,14315123789751940145186),(972,1026919682966642856),(973,8265118744350733107257),(974,13893034119),(975,11807001702236248539168),(977,1441222253059768345),(978,14905419600110645796898),(979,819754099772031030),(981,136903694655641),(985,123324084731801904668377138),(1029,8486466127797655748697),(1030,963853891262038105),(1069,8264925050529462878257),(1070,1639370194860736556),(1071,131953073455153),(1072,1117024662808625249),(1073,1117024664017289336),(1074,196819561537603),(1075,196819561537571),(1076,134156257042493),(1077,9150621011627119288416),(1078,9150621011629736509529),(1079,126454307012669),(1080,4868162110721326151950184926134304),(1081,38690090862208706440200224),(1082,118761685901447),(1083,78621121822766),(1084,3383599),(1085,11745312913),(1086,27717009502),(1087,4722911482202540408888),(1088,5030631855189759344536765025976352),(1089,1697914241036337190),(1090,70126220951324129169359015),(1091,1080990364070625377),(1092,11745312907),(1093,594245071879327059109264850984),(1094,3481959),(1095,38689869460746878073749542),(1096,118211594215559),(1097,4722911475605470642232),(1098,4464634545523806421080),(1099,13892149319),(1100,9187564043225576104141),(1101,127008023109834),(1102,74962256293719262832951494),(1103,13892804747),(1104,11142297321521979711530),(1105,12618469225971206258775),(1106,1441214006924009504),(1107,1080949679992873053),(1108,28723642462),(1109,131951865233469),(1110,13892698183),(1111,13892116495),(1112,13892788359),(1113,113811266068646),(1114,15503843463),(1115,1360145914559586318),(1116,1396182408629731366),(1117,113813212414091),(1118,16175136989),(1119,1044962122311065775),(1120,1121523864993988761),(1121,15101141145),(1122,16711950489),(1123,14429659278),(1124,14429667481),(1125,13892796561),(1127,13892968602),(1128,963850593868234838),(1129,13872496542763753201720),(1130,819733752497750062),(1131,9187577554574884929689),(1132,98967590600818),(1133,3416379),(1134,15033442394),(1135,1116992772810154000),(1136,1843405),(1137,125359426650265),(1138,13651113095330943262770),(1139,792356585258722914493660520480),(1140,1049465171377447046),(1141,3481903),(1142,8264798949191549976654),(1143,1008884938055467054),(1144,1035947225669755014),(1145,13893197963),(1146,64080595611984007657504902),(1147,5608490317826732245016),(1148,118761685942470),(1149,38689426680315922522431502),(1150,13466420430076284846086),(1151,1040432131183337622),(1152,9150593984536427307062),(1153,1117015865104793657),(1154,113811198787734),(1155,13892821131),(1156,4722848419710847303727),(1157,14315123807345938333762),(1158,10336018579),(1159,29319919527920163138961440),(1160,7932924192900087103622),(1161,96217603424395),(1162,14430003350),(1163,27506309415048039130251290),(1164,1026944424595751106),(1165,9187564039927108223160),(1166,127008023109774),(1167,136353804197974),(1168,125359426699458),(1169,16174915760),(1170,16644833409),(1171,1035945575462789254),(1172,1040432130981970062),(1173,16617114724944771795730637837180223498),(1174,1035891143059628115),(1175,126450683011155),(1176,10469916733),(1177,15503745190),(1178,13208413754460270542886),(1179,1085463729074946190),(1180,1008869545362612320),(1181,923333041904107668),(1182,972895731307430035),(1183,16711983288),(1184,132505715417264),(1185,13624262795),(1186,1040455773166624934),(1187,16174678121),(1188,3449203),(1189,69823804979453883109982342),(1190,833263249520951440),(1191,79172421296218),(1192,1695939),(1193,1035927975893524519),(1194,10537320595),(1195,932356186829086859),(1196,1843289),(1197,113809588076679),(1198,123159664664662),(1199,13087727702),(1200,2089335797133173826439968242941962),(1201,113643749955256794804297784),(1202,10335928343),(1203,16617317549040808312412351615981707298),(1204,1360145914492403726),(1205,977373487780929670),(1206,136346555850807),(1207,113260167282715),(1209,136349642858551),(1210,136351119769643),(1211,4722789871818260496410),(1212,13893189807),(1213,13893189767),(1214,13892763783),(1215,11806492734450561318944),(1216,131955220938849),(1217,127005942538409),(1219,136352528539703),(1220,1666395090623021111),(1221,1400971),(1222,6491118844266153752427700827717646),(1223,1441218407722090521),(1224,136355885293748),(1225,3481963),(1226,851276548451483664),(1227,8486322025257252274310),(1228,1414193508939915290),(1229,1121528813870317752),(1230,100059182391339),(1231,35063092006408789468790858),(1232,1121521666641903773),(1233,132506990731465),(1234,8486326528305781686406),(1235,93698170950993854387904562),(1236,15571148995),(1237,13651113095329869389879),(1238,53332622573597),(1239,119311374639250),(1240,11208343687),(1241,131951059410991),(1242,12282183827),(1243,8412710712439907877058),(1244,9150670557827942875336),(1245,8412728726839155589314),(1246,103915929870492),(1247,9187505493132019597506),(1248,16174129201),(1249,100616455241779),(1250,136351858401432),(1251,1026942225236975816),(1252,12349530259),(1253,12282282131),(1254,113643749955257344492765209),(1255,1026944424528675010),(1256,136904768684149),(1257,1914089222441615402),(1258,1035947225669820618),(1259,7637740256724423622790),(1260,963870935705796703),(1261,69519986919883712622649478),(1262,1035928531287302278),(1263,16711950551),(1264,15369617503),(1265,123709488259223),(1266,927821796849270879),(1267,10335953035),(1268,131951059746895),(1269,14362984543),(1270,10403078286),(1271,15571148966),(1272,13355960682703672369199),(1273,121506236194840),(1274,810742502202146832),(1275,119310837670039),(1276,136905573990569),(1277,828762948898070675),(1278,4722803383716721393696),(1279,1843413),(1280,123616539322239865447612450),(1281,916185041101089603360561643547),(1282,73752592532275843088703636),(1283,127008090284233),(1284,136905372786864),(1285,113650834045416353091026969),(1286,13892763793),(1288,103367400792108542938767439),(1289,38689869442725882091987023),(1290,1085494518957400233),(1291,123314123386402266375880770),(1292,1035925232752582790),(1293,1085494518957547718),(1294,113809789468811),(1295,3514711),(1296,576512433376870426),(1297,576512432705716250),(1298,4722789852024635015190),(1299,120958493655094),(1300,436900847076179993),(1301,15100256345),(1302,69521204589670402503540930),(1303,1040449725315375251),(1304,96218408665226),(1305,8486331036855090659496),(1306,6752206471942394576920),(1307,13208413754460270772294),(1308,950360688727310483),(1309,1121523315976634537),(1310,1121528813870055605),(1311,1121523315976364201),(1312,13893189777),(1313,70126220951341723301773506),(1314,1121530463808970968),(1315,1843293),(1316,9187577558973266985127),(1317,14430101705),(1318,1117015867320197303),(1319,14429692051),(1320,13892698251),(1321,1040450275608510671),(1322,136905372827879),(1323,1228827),(1324,1228939),(1325,111230326070596805665177648),(1326,544987235649716256),(1327,7637771786870221488182),(1328,2312442300053332916468614301057042),(1329,8892393559566422835232),(1330,810743601982406702),(1331,127006881423399),(1332,10470252679),(1333,1044962122311000233),(1334,100615380738099),(1335,1878060425422848074),(1336,13893157039),(1337,1044962122311327951),(1338,1950129011422593056),(1339,2170475350252355925755882562535503),(1340,1035945575932559499),(1341,8486466158039729242251),(1342,8486466158039796375752),(1343,8486466158039796351170),(1344,16616688715104353167133541411229655046),(1345,7158129430351393734795),(1346,8264825958693344084000),(1347,2271889873848535090615370251567138),(1348,824254949143756935),(1349,1040450275608486035),(1350,10067517575),(1351,1878064824006098994),(1352,13892698247),(1353,1163287),(1354,1261591),(1355,221207),(1356,8892393611801749258441),(1357,1035944476689227950),(1358,3039579),(1359,945838393240854617),(1360,122407429021691294494851138),(1361,297137347494716228791800496162),(1362,8892398121998244970690),(1363,127008761258150),(1364,118761685926041),(1365,1026942224498704541),(1366,1630361895557480459),(1367,1855553418979311648),(1368,4464621024276342235168),(1369,117661636845663),(1370,101167351947411),(1371,9039931532844889342146),(1372,15101255881),(1373,1666466566462398514),(1374,16617195862012337906097615703833329682),(1375,136905572950073),(1376,132506654679185),(1377,85771571437601),(1378,9187505488733838868674),(1379,932341891634348177),(1380,70126220951343373106135234),(1381,136904768413877),(1382,108202698242195238399959087),(1383,4722888963654916227154),(1384,132506721919145),(1385,118761685901513),(1386,1121523865061089449),(1387,1121528814205862057),(1388,13893157009),(1389,14564352146),(1390,990895282651816076),(1391,8523373161384344993938),(1392,1049465169229701263),(1393,4722789847626051567654),(1394,7969961822627082592394),(1395,16174669997),(1396,69823878811473872481214658),(1397,118207634554970),(1398,968389931650171026),(1399,873796744135131270),(1400,8486470663288825020566),(1401,8486322025256245641350),(1402,96218408771726),(1403,14429569159),(1404,968387731553378443),(1405,8486470663288824971398),(1406,131956429406352),(1407,1040432681274695830),(1408,7158124910807975280774),(1409,13208332681419566997542),(1410,1396179110161997862),(1411,125908511481958),(1412,83569394008097),(1413,1876080),(1414,128107534688406),(1415,11142189231282564939793),(1416,824241204979949703),(1417,8486326528305781686415),(1418,127008760782983),(1419,100615448510550),(1420,963870386017198219),(1421,824243403734728790),(1422,130873009199294453656182826),(1423,873799495061913738),(1424,1121528813870399654),(1425,10537255051),(1426,126456924520550),(1427,136905372827849),(1428,1008919575893254240),(1429,125907906732129),(1430,1080990368231374945),(1431,1117005969499996217),(1432,11745304711),(1433,8412526042313250930856),(1434,12282183833),(1435,8523413693231168536710),(1436,12416573609),(1437,1080977167783567377),(1438,14429905038),(1439,4361238061868040971532107659731082),(1440,131955220553818),(1441,9150593952648576835612),(1442,1116976276981891161),(1443,125359426822338),(1444,1026944424528593053),(1445,96217066496016),(1446,113256811995153),(1447,968374534997622918),(1448,968374534997680271),(1449,113259362205793),(1450,79171347497039),(1451,113259362132058),(1452,927825093706129432),(1453,1117005966950203489),(1454,8486321992267675230262),(1455,118759470399542),(1456,684626315781611544),(1457,1080977170468306968),(1458,1080987063388069905),(1459,1040455770549117063),(1460,13577348635934797389872),(1461,6752201965593921896472),(1462,1121528814205739184),(1463,1121528814205984944),(1464,136905372336297),(1465,132506721837225),(1466,1121526065158389941),(1467,9187564032778806075537),(1468,69521204589671502350762184),(1469,1117024664621359272),(1470,131957033476281),(1471,1630362445917470767),(1472,9150404814659709632569),(1473,69521389052605890301542534),(1474,9003074067446503940253),(1475,436900844592824345),(1476,74959009283906837427200087),(1477,7158165463545855164550),(1478,1117015863091470423),(1479,1117015867252736089),(1480,13892968523),(1481,7896134288640320413774),(1482,1103483076057931942),(1483,6752183951195412414550),(1484,70428415467721786926940354),(1485,1008889887065841751),(1486,810742502202245148),(1487,1026944423790395545),(1488,64986920929199874894807174),(1489,113812943519882),(1490,8560298174177856389209),(1491,1121522216330772632),(1492,6457112607209724887118),(1493,84122774093878),(1494,1008925627905581208),(1495,10268844167),(1496,13208386729564038815782),(1497,85771974459527),(1498,128106460790951),(1499,86321730297995),(1500,927827294809759772),(1501,130303940485286),(1502,1121521666641985730),(1503,13208337187767973437478),(1504,8412544060559849750675),(1505,116008544264334),(1506,1035907085978312783),(1507,8486331036855224877224),(1508,132502963740838),(1509,14429913271),(1510,12282208403),(1511,69521130766646065098735750),(1512,1117005966950203505),(1513,13355924648408021327919),(1514,7600716163088030679153),(1515,1026944424662884552),(1516,11745280145),(1517,2028374673607142817089751238328326),(1518,79724123611272),(1519,1121530463808970936),(1520,8486470648443270545554),(1521,932346290217803914),(1522,58639691477378641496719494),(1523,1540348726412509251),(1524,927827291655487521),(1525,100615649910926),(1526,13356478623049165692956),(1527,103371422682229364935557142),(1528,12618581870388051640342),(1529,127007955804335),(1530,13355924648408021327914),(1531,12282126478),(1532,16174678189),(1533,13651113095330339184727),(1534,68917073748281861346967709),(1535,113259362271345),(1536,124806650757288),(1538,108203325485551235583762502),(1539,1085463728873414798),(1540,2292159898610742275262896285294626),(1541,13651108582384393183287),(1542,968375087236792467),(1543,1040432681274720431),(1544,27203930336646697224339496),(1545,1040449723772100783),(1546,1396179110161997846),(1547,1026944424931418306),(1548,118207634554904),(1549,100615448510488),(1550,810742502202212376),(1551,98967590600810),(1552,16174784685),(1553,927840490828922958),(1554,828762948898177171),(1555,1974501),(1556,1008905284121591904),(1557,702645114417979425),(1558,792729753228730503),(1559,14942272563556993163270),(1560,1035926881885814886),(1561,9150620988537844391975),(1562,15101264029),(1563,1396146123604934675),(1564,134705208270977),(1565,16711983320),(1566,11142869348493644128270),(1567,16644964481),(1568,7158165463547868733606),(1569,132502896590993),(1570,136905372786893),(1571,12618550336945597931607),(1572,112443752355270242096021554),(1573,108203104088588605979025455),(1574,13761780040724289822754),(1575,136347495292971),(1576,131948911910955),(1577,1950117465745121307),(1578,10847144907794660253719),(1579,1080947480969617441),(1580,10537345171),(1581,411078048925814595148352666896638757109794),(1582,896302744545095595916033155121),(1583,1914089222441812010),(1584,932341891634380939),(1585,8523413693231168536719),(1586,10537279627),(1587,503637843795665278203456558679590902759458),(1588,1121530462734844057),(1589,98967590600794),(1590,8855473044873370263623),(1591,113811198754843),(1592,8486434619096563007630),(1593,9150512885652569923662),(1594,7637825839961623117958),(1595,9150593986187239162008),(1596,8486452642841458229398),(1597,1040450275608486038),(1598,1843357),(1599,16443138194),(1600,8855401009271242760281),(1601,10884029392041627942946),(1602,64986515001748312434982998),(1603,136905372541104),(1604,13624287371),(1605,12282110087),(1606,118209782104209),(1607,127008023109771),(1608,8523364136590689566854),(1609,41210936217133817416515543696430268472),(1610,10537320587),(1611,9150512881256066572303),(1612,85769021251611),(1613,1040438178900009098),(1614,8264848490437457002592),(1615,1117016417008943256),(1616,337599989490775089974565998746595251437655),(1617,846820504349002472911067013142),(1618,126454307012635),(1619,74962256293718160435437736),(1620,1049435481946030249),(1621,1035907086716551247),(1622,79172421369935),(1623,11585348008040813002778),(1624,74962293182696660443398294),(1625,9150666047630171045977),(1626,13208765064919227703399),(1627,14429904953),(1628,824255500577480843),(1629,36574175471422334178689049),(1631,1080960128172343393),(1632,788210208736026657),(1633,5608467799828595482657),(1634,6752296545034923941921),(1635,116010759012502),(1636,113811735650449),(1638,113809789468817),(1639,6752206466994592817185),(1641,6752206471942328336408)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2400952,get4 s2400952 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2400952 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x132466cc4d06ed 0x50404e845b167a 0xfac31f409d80ae 0xa3a31fc9fd07ce) (w 0x331a04ec469013a 0x45454f844d196a 0x25c6642871688d3 0x116c236804d08d2)) (q (w 0x1bac34d863f08a2 0x10fc076890488d3 0x1fe404b83d506a6 0x22a41f08a1f110e) (w 0x24143fc4985809a 0x26164c2811507c2 0x964182865b0e11 0xc9c1918c310e9e))) (q (q (w 0x1a0416382e1099a 0x6f4606881b0c7a 0x32c06b887d1152 0x43c54f8cc707e6) (w 0x261422d886d009a 0xa3c26c84690cce 0x48417a465b813a 0x25c45c58193032e)) (q (w 0x2e5a4b8c42f149a 0x18fc22d846d0d82 0x2f3c3fc463f8cce 0x27423483e1110e) (w 0xb1c06c4469851e 0x35454f8469181a 0x27431f80d3019a 0x5e45b5409d8cb6)))) (q (q (q (w 0xa3c4da888908d3 0x5e4389463f813a 0x3c662814102e6 0xa3c6628ca08cb7) (w 0x4b44b581288d83 0x6f40498c2b110f 0x31c5e682bd02ca 0xb1c36080d3019a)) (q (w 0x18fc32d845b024e 0x2bc2360c28f013a 0x59406a8bcd014a 0x22260268b1712e2) (w 0x5cc4b5cbcd0e9d 0x136444486c10cce 0xa3c04e863f0cb6 0x18fe6628cc2813b))) (q (q (w 0xd4c1ad8a710ff9 0x3b44078cb3087e 0x22a40b38621143e 0x196e42484d90132) (w 0x196c3468111197d 0x2aa32dc09d051e 0xc2c43e89ad0bfe 0x1cc40848bd90e1a)) (q (w 0x1d4c453830b0c86 0x32ba055c1330282 0x21c434646438bde 0x274147865b0156) (w 0x224c184852e8157 0x18f416e898f0f46 0x14fc62b465b90fa 0x276147809d0156))))) (q (q (q (q (w 0x215c1f889e70e21 0x26d435140ab813a 0x2ae04e80ab051f 0xfac20782851811) (w 0xc8c4fe84a71442 0x12c44d68137099a 0x1a0443e863d0616 0x26431042859152)) (q (w 0x1b0608889048a7f 0x208c14281410ead 0x2ac42187eb0f1a 0x1d5a438c09d10ae) (w 0x1fac3c68285027e 0x1a8c42b88231086 0x2ae04e80ab10e2 0x1c445e68c650d45))) (q (q (w 0x2ac0b9817b0eae 0x26c456409d813a 0x284c50f874301ea 0x1d143aa845b1152) (w 0x1ffa055c4b10e9e 0x10741bc474586b6 0x16321bcc40b068e 0x301a0c1c183030a)) (q (w 0xff431c408d811a 0x10fc3a2884a8c73 0x2cd4399474581c2 0x22b608d89a490e3) (w 0x1e2406d4985801e 0x36e070843f087a 0x212a4c7c00f1349 0x263a06dc0e101b6)))) (q (q (q (w 0x12bc2d480db01da 0x1bac4fe8a1f0db6 0x13422d80431152 0xde61bc8afa931f) (w 0x244a4c2c985131d 0x12bc2d480db01da 0x1bac4fe8a1f0db6 0x13422d80431152)) (q (w 0x95616d825481b7 0x36e4c2853f01b5 0xd424c2c24d116d 0x98465c498f8ef6) (w 0x3b40888534941f 0x17dc50580fc8a6b 0x3d4012837f1216 0x2f9c2d48a4d81c2))) (q (q (w 0x21c6505887095e3 0x14d44d280b715e2 0x287c36c863d0556 0x139425784ad1152) (w 0x36c026887d0d12 0x26143794535813a 0x26d44b849858e5e 0x14d606d84d90a6a)) (q (w 0x46c2268c79153d 0x14d4228845b009a 0x18f45058b6a8a6b 0x2cf622d887d0db2) (w 0xd141a683bb1371 0x29325b5c78b079e 0x21c405b85a90556 0x12b42578be7167a)))))) (q (q (q (q (q (w 0x27f431e86d9143e 0x116c04e887d1152 0x1e7a438c0db009a 0x30340de82c70a92) (w 0x1b0457d80d7198e 0x25c443e863d022a 0x14d4438809d09b2 0xd2c4c740db81b6)) (q (w 0x152616e89cc8a6b 0xa0414e82990b99 0xf3c1ad87f08d83 0x15ec29388e90a2a) (w 0x154c1ca85591036 0x1aa40fd84f3044a 0x1bac374881d0d36 0xa423cfc8211036))) (q (q (w 0x224c28b83ed0ca2 0x7dc046852f0e06 0x15641fb855303e2 0x9b4360858d0b12) (w 0x116c3b788170f9a 0x1aa437589490d36 0x23641084f30dd2 0xd4c1ad8b6b0fe1)) (q (w 0x42415e81a7111e 0x1c9414182e1011a 0x2b9c5058c6b103a 0x18f436c84ab0762) (w 0x208440d887d13fa 0xe43b88a0f08b6 0x23604e804d0f3e 0xa4613081bd047d)))) (q (q (q (w 0x5413f82e10581 0x81439281030522 0x18f436c8ae71416 0x13422d881910fa) (w 0x1e7c01c808d001e 0xaf606d809d009a 0xf4457d82a71371 0x252434d81150ec6)) (q (w 0x1564456809d0dd6 0x20740fd84f30aa6 0x206401c86e90d52 0x11da360c8211036) (w 0xde41e88a4b0a6a 0x2d145054871821e 0x207427988710e4a 0x18f436c869b1292))) (q (q (w 0x1f3c04e887d0dd6 0x21c6410881b1032 0xeb44b1865b0e49 0xb044fe82c705c2) (w 0x31ac1e8827f08a2 0x81440e829109e6 0x1a6c4a486a915ce 0x21f437586e90db2)) (q (w 0x3c40d876f0f9a 0xaf43608871022a 0x36e06d809d1042 0x112a06bc0d71471) (w 0x25c446842918236 0x50c055808c857b 0x227c1bc408d81b6 0x27f4046811b0157))))) (q (q (q (q (w 0x2daa046c0db0286 0x1da450f843906a6 0xaf450988a907fa 0x5043b886870cce) (w 0x27406d84d9011a 0x46c05582bc811b 0x2ae22d804d09b2 0xe2046c0db011a)) (q (w 0x156405289ad17da 0x16042bd8ba3048e 0xaf65b588e9124e 0x12c42568af10ea9) (w 0xf461d8804d0f3e 0x81462180c116ad 0xaf41e8803915ce 0x1a2436c8a1f0d52))) (q (q (w 0x22a437489fd0c7a 0x1b72060c04d10fa 0x34c007842f1112 0xaac09f80c1019a) (w 0x2dc007809d09b2 0x23406680d5153e 0x5e4379408d81b6 0x4244f380c182f6)) (q (w 0x2344da816108d2 0xaf602b8cce81b7 0x646698a0d0ed1 0x1a1c0bd81791426) (w 0xaf405586670ee2 0x284c04a87428157 0x1d1c3aa874f0dea 0x4fc0b2817302f6)))) (q (q (q (w 0x234055845b019a 0x2c5c4ed8b968157 0x36c04682bd0156 0xf462798bf48157) (w 0x4fc0b280931585 0x36c15e863f019a 0xf52046c0ab011a 0x2e3c07040ab812e)) (q (w 0x26c0b380ed0212 0x2f8426c881316b6 0x208c42c86eb0cda 0x1a8c4f3808d0d46) (w 0x1bbc07040db811a 0x3b40848b8f10b2 0x36c29f89131026 0x23441184d90d46))) (q (q (w 0x29b417f40db936a 0x1c4ec897c857b 0x28c518446993d6 0x13ec29240a3838a) (w 0x11a408e81648a7f 0xc600480308c7f 0x11a6234811d0c7e 0x13231fc0a513ad)) (q (w 0x2464268465b85e2 0x1bbe23c8ad28d83 0x1e7e19b83330891 0x2e2c162810905e9) (w 0x65c0c981870316 0x59405289dc9027 0x11a4468887188d2 0x22261788ab3162e))))))) (q (q (q (q (q (q (w 0x46c23488711221 0x25e44d248719112 0x3c04d862100be 0x11a4444811b10e2) (w 0xde406a89b480bf 0x17c4f5811b15f6 0x11e44c7405f88d2 0x309c360847b08e6)) (q (w 0xccc44e46c189a2 0x6343678813067e 0x2b940c689448d9f 0x2f5a438c36f1516) (w 0xcd402d887108f2 0x2c1c44d836f07aa 0x17c287846909a2 0xf94381405f8cb6))) (q (q (w 0x278460b84d088d3 0x196c217805f12be 0x3cc4c1405f8782 0x22266468c9081e7) (w 0x34009801713c9 0x24460b786f2915b 0x12fa48cc1191519 0xf0426889e1115a)) (q (w 0x22b60858bd88783 0x1bd24b1c4630e41 0x24124b8c16b02ea 0x29c41b8844515e6) (w 0x25f602f8371814a 0xf044a8892109a1 0x6c444185ae9307 0x25f44f987a105a6)))) (q (q (q (w 0x13b4275845108fa 0x20d441e84f30a52 0x20e442087870d82 0x260c1a688450f76) (w 0x254402f84d10b9e 0x244438943c18782 0x1c340ba87308b9f 0x1e1e00383a68d83)) (q (w 0x152a1e0c3c10cb5 0x13423d0c1870326 0x17c00d83c11572 0x88c03b405f85e2) (w 0x6203bc0af0166 0x14e456442f182ea 0x14840f08b708783 0x196a0f0c62b0a72))) (q (q (w 0x134402f84ed08f6 0x20f43f2835080bf 0xa9619882a489a3 0x21f22e7c9710b9d) (w 0x5ec381465b80be 0x220e0bd870a90fb 0x2446392816b0e8d 0x20aa4b8c1790e5d)) (q (w 0x5d438248839106 0x1dd2060c0c10e4e 0x6c430e497d82f2 0x151456a461d80be) (w 0x273604588f49307 0x1aea4ebcb411029 0x2f3464649d998ca 0x27862eb880093b7))))) (q (q (q (q (w 0x15f24f2c5d71045 0x25c4415457d848e 0x27ae131824292e3 0x20524f9c16f0e05) (w 0x5cc3a34a0f89da 0x292e12783209473 0x1d4a526cc3b03b1 0x27f45f483e102e6)) (q (w 0x17c3724a8b80be 0x2a3623e84ec8dcb 0x1492048c1c90121 0x1f020e4c3750392) (w 0x1baa559c8490362 0x17c52e46eb80be 0x2ae60b9875094bb 0x20b2569cbe90fe5))) (q (q (w 0x2202578c75302e6 0x17c4bb488180be 0x10e602f843892ef 0x1292272c05f09c9) (w 0x17c25144a580be 0x10fe02f843e8947 0x10f2220c05f0881 0x17c254443d80be)) (q (w 0x10ee02f843a8953 0x27f21e5c05f0795 0x17c48749fd80be 0x289602f8a24921f) (w 0x174243fc05f10fd 0x17c37445d180be 0x22a602f88a88dd3 0x288a376c05f0dd9)))) (q (q (q (w 0x17c01c4a2380be 0x19fe02f867e8073 0x269a1b2c05f06c9 0x17c37849a780be) (w 0x223e02f888e8de3 0x28a2567c05f159d 0x17c5c34a2980be 0x225602f889495e7)) (q (w 0x2422510c05f1441 0x17c112490980be 0x2b8e02f8ae2844b 0x129a47dc05f11f5) (w 0x17c1b544a780be 0x26b602f89ac86d7 0xefa558c05f1561 0x17c18f43bf80be))) (q (q (w 0x120602f8480863f 0x328a093c05f024d 0x17c6494b1780be 0x224e02f8892967b) (w 0x2322f8c05f0be1 0x17c36b408d80be 0x1d1602f87448daf 0x36204ec05f0139)) (q (w 0x17c14240d980be 0x17e02f80da850b 0xffa06dc56516dd 0xf2c1ed807d0102) (w 0xbaa5a0c35b0736 0x2ed412242eb8a86 0x90401c4b5b97c6 0x7625b8c0790106)))))) (q (q (q (q (q (w 0x10fa5c3c8410fd2 0x1c2914b97943e 0x742291cb8306f6 0x2b841204b83805e) (w 0x2b343da4ae1847e 0xc2566c81b1006 0x1b0c4174031805a 0x119c23586528d87)) (q (w 0x2f3e15182ec976b 0x271c20f89791535 0x16f24e3c11b0896 0x326a54dc2e3172a) (w 0x8342764b9580ae 0x2f5e13f8c0c841b 0x2ada49ec1151279 0x2ade2df85bd0a86))) (q (q (w 0x13e2586cb0d0a8d 0x75c1184be183ce 0x2fb62b288d897d3 0x2bea601c59b1489) (w 0x2362603c0090ec6 0x7ec42e4c0984ca 0x2a8e0ef8aa2981b 0x263260bcbe918b5)) (q (w 0x1a1a4c6c6450c3e 0x2ebc615c161027e 0xc1c1904c4d976e 0x7e42f181910592) (w 0x8cc0d481af03e6 0x31e6322861f046a 0x1c3a0a7c14f015d 0x5cc3aa817b189a)))) (q (q (q (w 0x1a1a642c1790e66 0x3236080810718ca 0x1ccc3aa870f190a 0x32160bc817302f6) (w 0x324608381010d0d 0x20ba649c3cf0ffd 0x328e6428ca189d6 0x1ffa49bc099126d)) (q (w 0x230c25f497992f2 0x321441787e91082 0x31366468c4c995f 0x328a541c00f1505) (w 0x8342754c8d995e 0x321463e882e9947 0x3234399816b0eaa 0x1940a08152990b))) (q (q (w 0x32360fd8a2282a7 0x32be1f084e7105d 0x2a762c68a9d0951 0x149265ac35314e1) (w 0xff44bb4cb9838e 0x32fe50f80f4997b 0x1582661c3fd0951 0x176c61448fd91fa)) (q (w 0x55c56e8c74998b 0xe940314c758996 0xb343144063913e 0x18a665c9c90f6e) (w 0x1c9c665819511da 0x88c63a80eb0bb6 0x97410d80391842 0x21d41a8803f198a))))) (q (q (q (q (w 0x16f42a185451872 0x246c61d85bf1336 0x18e123879f078e 0x309c075c6ef097d) (w 0x86e3cf892509ce 0x3ae61d80eb09cd 0x15942dc8c391989 0x31d659385430ddf)) (q (w 0x332e57c80a51461 0x253466282e303a2 0x31d41a8889910ea 0x1e7c61d80eb03ce) (w 0x18a2667c21b00c6 0x173401c89c70bb6 0x91c6678c2104ba 0x15ec2d98899058e))) (q (q (w 0x79c63a83510ac6 0x18c3cf8c3b01d6 0x150c55240638436 0x30ec03185810afe) (w 0x20b2031c79f0436 0x30fa314c5db0bb2 0x18c314879f149a 0x271e276862880c7)) (q (w 0x293614f8c211989 0x16f44fc879f01d6 0x18c4e3821b0b36 0x20bc31387b6954b) (w 0x20943e888291056 0x16401c8ccf8bb6 0x21d4171819703a2 0x17342b28579198a)))) (q (q (q (w 0x168c2b68405083e 0x27e42dc879f01d6 0x300c2cd85bd058e 0x30524fcc9c70436) (w 0x20bc3db84f3077a 0x149c2ed88291056 0x3b42de82c70b72 0x112c22483530236)) (q (w 0x166c6018aa513f2 0x18c4e3821b01d6 0x308413440638f3e 0x15ec2db8bca8437) (w 0x33121dec47b0c52 0x2a960d1819d0342 0x15fc12383190a39 0x20aa18cc6290ac6))) (q (q (w 0x4cc18c851d8bb6 0xf3c03c844502c2 0x173466783b907a6 0xdc401c82691842) (w 0x15ec2d88545077a 0x2b142b188990afe 0x2a94314856d0b46 0x1f4a18cc06308f6)) (q (w 0x11ec18c83718bb6 0x8e429f431980c6 0x30844c885cc877b 0x14f41de8269033e) (w 0x24742b1857f0af6 0x263c25f835106de 0x11cc23c8c2712a2 0x18c18c8925187e)))))))) (q (q (q (q (q (q (q (w 0xc662eb885880c7 0x20a229fc4ed1249 0x176442a48998bb6 0x2544574878a99a3) (w 0x2b462a28ad095d3 0x16042b1854314fd 0x29fe4a8857f1412 0x15e42d985230b99)) (q (w 0x29fc4a885430a72 0x148c377857a8a47 0x14fc5688063149a 0x12fc1758b268ddf) (w 0x309c37784e705d7 0x20ba377c53f12a2 0x154c2798cd38bb6 0x335628e81fb1132))) (q (q (w 0x1b1a66bc5790b7d 0x1edc16582c90b2e 0x333c2ed8773105e 0x82412e8039178e) (w 0x16f42c7859d198a 0xee4273851d1132 0x151453d83a70752 0x2c9c52a857b06f6)) (q (w 0x254453f86ef19ae 0x14fc2d180630ada 0x122c31446c7938e 0x175c42946ef987e) (w 0x24945688a4c99af 0x336615386c695a3 0x248266dc5d70d45 0x24946138cd912a2)))) (q (q (q (w 0xdec622835099bb 0x27ba66fc48512a2 0x109c5ef894d0472 0x295430d856306a2) (w 0xdec1e98a7f0a72 0x309c66e8cdf06e2 0xdee03186c719b2 0x762213c5d909a1)) (q (w 0x109c1a683418682 0x30fc31484d1890a 0xdee66c86c706f6 0x1214213834d03b1) (w 0x1fc07885dc890b 0x8cc07086cd00f6 0x106c30f866d0516 0x155c33f86b10d56))) (q (q (w 0x23f203dc3fd0b0e 0x7d40fe80f1004a 0x38407a84a3076e 0x287c34085510aae) (w 0xff436486cb1326 0x151410d85cc80ff 0x158c53f857b0b62 0x29f2078c6c700c6)) (q (w 0xd463741f58a6a 0x29c41a988f1122e 0x86e1fe81fd88a2 0x21140fa43b799a6) (w 0xcd466c8063187e 0x86a0fac5d706f6 0x1b1c1bd804d072a 0x2d6c538421b80c6))))) (q (q (q (q (w 0x16dc2ef821b10ee 0x29fc078857b0456 0x18c53d83c7170e 0x26fc1dd8cd90dbe) (w 0xdec19a81f50d8e 0x1fc628807a8437 0x1f8c3c2803910be 0x13cc0fe884f0e1a)) (q (w 0x1cc44278cd107fa 0x86c407881f1092 0xdec1ca845100c6 0x1b1c24785d90bae) (w 0x1ee2ec8b0b03ea 0x29ec1d383b701e1 0x2a944ae88dd0dbe 0x18c0fa807b0c52))) (q (q (w 0xdec1ca8cd90d8e 0xe9c02d894280c7 0x24943148a550ac6 0x27fc031c06306f6) (w 0x20742fc8c9880f7 0x3c62fc82ff00ff 0x109a0fac4eb00c5 0x7d436f84c3184e)) (q (w 0x33641bd806300f6 0x1bbc24240638d8e 0x1ee3148c3f12a2 0x12fc2dc838b0f15) (w 0x139c61d85c50986 0x254461f862900f6 0xb8c1638cce80f7 0x33142d18a550b7a)))) (q (q (q (w 0x98c01c84ed124a 0x15fc2bd81eb04ca 0x15b403185c70b8a 0x2b442e641f580f6) (w 0x9946628c390b7a 0x139c49286970afe 0x7f603d806303ea 0x148c15089f90859)) (q (w 0x33141a885b90b7a 0x15942b185c90b86 0x249434b8c7503fa 0x254403181f509ce) (w 0x33520fac07b184e 0xe456582011326 0x3d413185790cde 0x2b141a9895d14fe))) (q (q (w 0x15942b18cc50f16 0x309c27d89510ab2 0x334c46e81f508a2 0x1ec03189250d2e) (w 0x23c43c389d483fb 0x8064a8878b158a 0x1a6c61e88af0a29 0x86e35886ab0c3e)) (q (w 0xe541e280ad07a5 0x28cc100821b0aae 0x173427981fb0532 0x16dc44c8cc50072) (w 0x99413185270b62 0x15fc2bd8a55048e 0x1474669869703fa 0x1ec6138063124a)))))) (q (q (q (q (q (w 0x2902056c4eb03ea 0x7d415380ad0dbe 0x18e031807b184e 0x1ee03185db0fe5) (w 0x135c50885590ce1 0x1c12056c4f306b6 0x137c197864d07be 0xbec26a84a90822)) (q (w 0x192c66282831892 0xe435a826304ba 0x2fd40fb81fb0ac2 0x1a6434086a90d8a) (w 0x24942d185150d3e 0x1ec1cd86290ada 0x12a20fac50309e6 0x1adc2ee8c2f0802))) (q (q (w 0x7fc0fb85610d66 0x1a043548bf50302 0x7f61cd869f0d32 0x86e200827b1539) (w 0xa660ff81f711f9 0xc06180886909a9 0x1ac435785ef0d02 0xe6c10d829917ea)) (q (w 0x252420d858686f7 0x2fd41fc86ab0d5a 0x4e42ee82991216 0x7f4433837b0276) (w 0x7d4195835706be 0x1ec314856d0a06 0x106c4cf41fd89e6 0x1aac4a4849d0516)))) (q (q (q (w 0x176c412428b8aa2 0x4ec0ff83008533 0x86e09c821a8603 0xfe4254828b0945) (w 0x86c2f286d50ca6 0x145401383570602 0x1a0443288670a2e 0x1aac35785ef0d36)) (q (w 0x15140fe85510d62 0x15fc2bd85270b62 0x257456283a90ac6 0x18a422884f3015a) (w 0x24942d18371154a 0x334c03d839b0532 0x7f644c851d11ba 0x158c56284fb1591))) (q (q (w 0x18c0fe853914aa 0xdc45528629124a 0x17342d8858083fb 0x2dd412e8cc48437) (w 0x249429c8b6f037e 0x26fc66b428b8c52 0x278214cc1fd0fc2 0x7f403187c7137e)) (q (w 0xc665c383188603 0x175c42687dd137d 0x5c66d435783fa 0x26a21bdc00d0026) (w 0x27fc0fe438b8a72 0x26ec1c78ac8876f 0x7f403188e106a2 0x109e613837b076e))))) (q (q (q (q (w 0x11e41ab80ad123d 0x2794213898f068a 0x11446138cd709f6 0x27840fe8319076e) (w 0x2c921abc37b00c6 0x1f2c1c587cf015a 0xc044df8299001a 0xd5c23d831908a2)) (q (w 0xd5c613834103fa 0x134461f40ad83fa 0x2b60fe80ad0dde 0x7f603185d90ff9) (w 0x13b214cc0ad138d 0x1e7c3e54301815a 0x29145cc85b88633 0x14e414584228683))) (q (q (w 0x171421484e7145a 0x112403183410b86 0x2b429f428b815a 0xdee180895c86af) (w 0x2b43cf84fb0515 0xd5c1bd844b0236 0xfcc14c80ad07fa 0xdee5c38cd28517)) (q (w 0x2372145c28b06ae 0xa62145c28b0602 0x2de420343018af6 0x2adc52685cc86af) (w 0x18c1ab834b0b36 0x150c1b88aa5015a 0xa6418085390a8a 0x107c1ab43b7924a)))) (q (q (q (w 0xc042a18539076e 0x249414c80ad00c6 0x12a41af8c2e8603 0x1b4c28a886710ca) (w 0x1abc2cc869b0d02 0x13cc2a8899f0d56 0x2264206828319a6 0x151429c8351198a)) (q (w 0x2a9414c85270a86 0xe6c49285a306e2 0x27444cf43b78a3a 0x2b4669839b09e6) (w 0xdb4203440d924a 0x2264601851f06a2 0x14741db84fb081a 0xc042ac85650ac6))) (q (q (w 0x24941458299015a 0xc0646e8371154a 0x2b452a85c31489 0x1a621dbc299124a) (w 0xec428a81f514de 0x2e644ae835b14ee 0x18c2bd857f0a4e 0xe6c1b8828b015a)) (q (w 0x226428e84f311ba 0x2494180837b076e 0x24940568ad70532 0xd044ae41f58532) (w 0x1aac34d851506b6 0x267c2a885270b1e 0x14741cd84f3081a 0xedc44c81f50ab2))))))) (q (q (q (q (q (q (w 0xdc446e830106f6 0xa640568063124a 0x1142ee41f58516 0x2b427681f48517) (w 0xa664d48a4283eb 0xc0600980170031 0x2dda1b8c4fb1475 0xdee2b28b850b36)) (q (w 0x1ea1dbcc210b99 0xbac05681f509ce 0x1ec3fb80ad0f8e 0x7d40fe806313c2) (w 0xdc430d8c2280c7 0x23d203dca450b3a 0x44005856300ea 0x186c52a8c01002a))) (q (q (w 0xdc4286859d00f6 0x291460185391352 0x2b632d8aae80f7 0x7d62bd85c30b71) (w 0x1aa428a88970aa1 0x13cc37586e90d36 0x159460f8c3111b2 0x151429380630ab2)) (q (w 0x13b461441fd83ea 0xb9c1938c1d02f2 0x6c42b58b8b058e 0x1bac31e869b0a2e) (w 0x149c0318a650cb6 0x13cc0058011002a 0x32d428a42eb91b2 0x149c03186eb0d36)))) (q (q (q (w 0x1aec17588d909e6 0x151400880150016 0x1514618856d184e 0x7f42bf824703ea) (w 0xbb420f8aa88017 0xd442cd85bd0b9a 0xf4c53d83a50c42 0x309c0ca809b113e)) (q (w 0x30840fa85450a86 0x148a175c1fd0016 0x28642d687630eb6 0x32c09543a58afe) (w 0xbb429181050896 0xf345e140cb8a8a 0x23a408988f90896 0x17141a883c507aa))) (q (q (w 0x309c06585bd0b36 0x150c2a2803f0446 0x1bb44758c3d00f2 0x97417583a50072) (w 0x2c61081f504ca 0x18c0fe857f048e 0x6c427987c28197 0x1cb2082c5190a2a)) (q (w 0xbae41487bd15e6 0x14640d881050f7d 0x30f403c8a90820b 0x18c01c86ed11d6) (w 0x32c2bf825d048e 0x1ce2176c1fd0016 0x21d412e8c210a46 0x2417682810afe))))) (q (q (q (q (w 0x7d40fe800b0196 0x32e1fe84a48017 0x65c0fec89f1439 0x1e2c2168a05080a) (w 0x15e415085c714fe 0x309c2a1856306a2 0x7d4005859d0b7a 0xd4c34d810485db)) (q (w 0x2541ea86eb05d6 0x91c66582690072 0x21d40e882ed0afe 0x149c031852301d6) (w 0xb8c3d5819f0a8a 0x2c2ce85bd053e 0xff4220400b83ea 0x254403d800a81d7))) (q (q (w 0x18c37187488017 0x7d608b8454820b 0x18d2134c1750dad 0xa443f742eb826e) (w 0x1d0a176c3f307fa 0x308c390816b170a 0xb1c17182e7064e 0x18f4567858f0b7a)) (q (w 0x91c32d84f305da 0x15fc59387fb0fe2 0x1ffc4c187f90f8e 0x260c0738c230aca) (w 0xbb6005806300f6 0x163c1f983410fdd 0x25242c4858d1816 0x1ffc13c84f30dd6)))) (q (q (q (w 0x1fe43e387fb0fe2 0x1ec00582ed0f62 0xb74390400b80c6 0xd0650f844080f7) (w 0x1ba21d2c24f0159 0x18c3724405951e 0x103653a85d0880f 0x229220fc9d30dd9)) (q (w 0xf843e944238c7a 0x16e45e785be884f 0x12164c986ec885b 0x13461208b83047d) (w 0xe9226bc06311f5 0x18c32d44df8bb2 0x148e29d84be8a3b 0x9da29ac1dd150d))) (q (q (w 0x149c4394277855a 0xab62bf857b048e 0x174220fc39b083d 0xe6c254453b80c6) (w 0xee61dc83ce8a7f 0x15ae22984590ca5 0x170e31e86d91415 0x171e37d857f0c1d)) (q (w 0x172609b830b06d5 0x5bc2efc30b080d 0x183e5cb88a88bcb 0xed40b0462986b6) (w 0x192e5d581608c6b 0x10e2337c09f15ed 0xe2436f43ff87fe 0x19c627683d307aa)))))) (q (q (q (q (q (w 0x288a242c4850aad 0x93c118467f84f2 0x10fc2f68c148463 0x253c40a45ed81ee) (w 0x4b41c889b68d33 0x18e43f7469f8252 0x1fc43ff87fb0ff2 0x1ab649c88288d57)) (q (w 0x3aa357c45d0de5 0x130c1d340eb86b6 0x1b1e472881c8d63 0x18a438046c99042) (w 0x18c45446cb8e12 0x1bbe640882c8dbf 0x1b262c583fd0d91 0x102a380cb170fe1))) (q (q (w 0x102e56d85bd0842 0x1ce649f82e7174d 0x20bc40a8cbd1009 0xe8e20783a28eb7) (w 0x2a8a207c9510f8d 0xe2c3f24763870e 0x1eae07b843e8f0f 0x27b446747cb88ba)) (q (w 0x26fc2df47ef814a 0x2ccc0de8676900b 0xccc19a83d6837b 0x13ac15384be90d3) (w 0x2152439cc2709da 0x15145b94897874a 0x229622d84e49133 0x27ea457c24f18a1)))) (q (q (q (w 0x28d460d48dd85c2 0x17662ec861691cb 0x24da30bc0131505 0x1e7c57242038406) (w 0x2362ea808c91eb 0x26e212ac5d704a9 0x1e7c51645d5984e 0x23f63cf8b9891f7)) (q (w 0x4c248bc00913b9 0xcdc55b41318302 0x14d62808534923f 0x36210dc5630435) (w 0x84460640d98bb6 0x24960318a8a8423 0xa12156c5d70559 0x168c046428582e6))) (q (q (w 0x49e2e98126811b 0xf022e9c2e30f29 0x45460343c18716 0xa162ed8284822b) (w 0x24722ebc0ed0879 0x24723cac94b162a 0x4dc3a4493780f2 0x12d425986509273)) (q (w 0x12d6041870c8967 0x216e382885b161d 0x24ba4a1c24d0e09 0x1b2620286c50d92) (w 0x215a497cac515a9 0x32ea4aec7c1059e 0x1ff4390880118e6 0x14bc29a498f8ff2))))) (q (q (q (q (w 0x267e1ad84388a5f 0x64432c82d9064d 0x11be23786510ca6 0xdca4d4cc6d0ff9) (w 0x3dc3964373884a 0x26de4cf843d0f7a 0x2b0c3a4816f0e09 0x4ae01d812a9373)) (q (w 0x4c242fc85f0dc9 0xbfc17e804b0416 0x8561c282148263 0x9240f983091639) (w 0x271e0768a24870b 0x214a4e8c2e718d1 0x2b24bfc7bf12fe 0xb3c15649d380c6))) (q (q (w 0x27561858750855b 0x12fa4eec35b1809 0x2786263874d0e82 0x1fea4f2c30b0e85) (w 0x9342f249ed83f6 0x27e623185c293df 0xcf24fdc1fb06d5 0xb3439249ff8752)) (q (w 0x208c2a48724940b 0x25722a4c0631006 0x176603183230bb2 0x207c42786391091) (w 0x206a4aec80f10aa 0x208c40e880313ba 0xf5402d88709007 0x145243ac8751136)))) (q (q (q (w 0x238c41846578cae 0x1fb40b581730e6a 0xa245304a1d908a 0xc8c192820f0172) (w 0x180c3228149028e 0x2ee42588b568173 0x3dc314414793fa 0x83e16e87128293)) (q (w 0xb2c3cb826f0bc1 0x21430e426f8592 0x3e461b428983f2 0xeac1d98550864b) (w 0x77c0eb85168757 0x180e64383508a2f 0x288e38981730e4d 0x288c0bc816b0e91))) (q (q (w 0x28d65ae87be945b 0x2282521c0a518e1 0x13042754a4d83f6 0x2cc408087928983) (w 0x1e4e5ec887b1886 0x2fd4025835f0c91 0xeac1bf840107f2 0x134c27984d50796)) (q (w 0x1bb44c9865f0736 0xe4a1afc8a90d02 0xb7409341ef83de 0x20fc5fd88068727) (w 0xfe628284ff102e 0x1c2a324c6c90dd1 0x256a364c7090c72 0x32ec393402d805a))))))))) (q (q (q (q (q (q (q (q (w 0x256e0048a88900f 0x28a530c2590bc9 0x22ec48f40a3800e 0x239245dc93f0892) (w 0x43c57f491f82f2 0x14840f6854a94cb 0x44408b869083db 0x29d6086895a94df)) (q (w 0x29de1cd81371985 0x1a8a53dc0951239 0x6253ec141027e 0x44c08c8c1902ee) (w 0x6946008b2082ef 0x2a1e2418aa89507 0x592544c0a51239 0x2a2e0498c651742))) (q (q (w 0x2a3e0e38615166d 0x2a4604f81071765 0x8fc0d38a95056d 0x18bc3e282470266) (w 0x21ec3884a9d8ba2 0x1cd2551c9750266 0x1b940b081750202 0x58c04f80990d46)) (q (w 0xa3a552c2470e6b 0x90454e802f0132 0x2a8c5528735047e 0x4cc4ba81f100c6) (w 0x1a1a017c2f905f6 0xa3e48c8c65149e 0xbe604f80990d0d 0xbee39988c510b1)))) (q (q (q (w 0x106c1c383d90a5d 0x21fc44982930426 0x1e242068a85015a 0x5e426c80630fce) (w 0x14be399846d05ba 0x1cd634b8bed0afd 0x2bcc206830712cd 0x1e3a4b3c2cd02f2)) (q (w 0x7ec3768993012a 0x21542bf855910a2 0x18c3d482cd074a 0x1e3c1238af28f1f) (w 0x12b425789670ffe 0x1ea441f87e70f12 0xac23c7c06302f2 0x212c2f381b1050e))) (q (q (w 0x9241258a090ca6 0x11ac2f483d9048e 0x2bcc206885908ce 0x1e2429789fd0dd6) (w 0xe9442a883f0fce 0x1ccc0bc87a9059a 0x1144005496780c6 0x136454289fd10b2)) (q (w 0x1ea416683a510aa 0x1e3c4b3806302f2 0x23623c7c7331042 0x216429c861b1596) (w 0x191437586db1416 0x18c27d85d1142a 0x302439a496782f2 0xa6c0a947358d2e))))) (q (q (q (q (w 0xb8c6128a330d0e 0x1a5c3ce81cf0e6a 0x18f43aa8a0b10b2 0x196c25584b10db6) (w 0x18c4b389fd0dd6 0x179a0a9c82102f2 0x12bc1f586530612 0x27f416c82d5095a)) (q (w 0x54c42a83a5077e 0x1ea441f87e70f12 0x54e410817900c6 0x18f41f3830908dd) (w 0xe941df865b05aa 0x1ea441f87e70f12 0x11ac233817900c6 0x191429d41cf88da))) (q (q (w 0x73c17688548537 0x11445cd846d10b2 0x1ccc26c83c702a6 0x2fe20a9c78f0f86) (w 0xb9419388d9048e 0x18f40bc82c705c6 0x2f1a0e7c0630cb6 0x21640e788d901b6)) (q (w 0x54c3ff856d0a5e 0x36e399878f0f86 0x204429b822d177d 0x156449786a1083e) (w 0x212c2c1821b0c16 0x285425584ad07ba 0x114427d885113fa 0x20fc3f385451306)))) (q (q (q (w 0x1bac34d87e91082 0x21642b6806307b2 0x73e3d4824b048e 0xa0c2cb80c510a1) (w 0x1e2418281cf01b6 0x15b429786ed1326 0x1ffc031817907b2 0x20843c787c302a6)) (q (w 0x92c12482470e66 0x12b455040db8f52 0x1e942f38bb513fa 0x92c06d832305aa) (w 0x20fc3f387890492 0x1ea41ec865b0c7a 0x1ffc410873302f2 0x285a06dc06302a6))) (q (q (w 0xf645da89fd095a 0x92418486e4839f 0xc9a10dc0630f52 0x1e242f382d501b6) (w 0x20fc0e7865b0c7a 0x2084031821b0fce 0x1ccc0bc81530ffe 0x92c16c80ac81b7)) (q (w 0xbb406d861885db 0x18c3d481530ffe 0x208206dc73302f2 0x2ed432889fd095a) (w 0x179c0c883e907da 0x1e2436b82d50436 0x5e4031883f0fce 0x36c39987a90e1e)))))) (q (q (q (q (q (w 0x5e436b870e82a7 0x1ccc06d815305b2 0x274a06dc0630f52 0x1fa46514153990a) (w 0x86e12380db105e 0x18c3d4889702a6 0x86c3724153990a 0x268449883bf10aa)) (q (w 0x21040a982dd10b2 0x321403187a90fd2 0x36e39980db105e 0x36c3f4884111c5) (w 0x86e6488c2a82a7 0x1d5216acc4d01b5 0x174416a85ef05d6 0x18c126870f10a2))) (q (q (w 0x18c37287a91042 0x2c8c34342d9990a 0x22dc03c88b101ca 0xb5449840e59262) (w 0x54c36142d585b2 0x39406d415385aa 0xb54387824d05b2 0x1ea403185d10c3e)) (q (w 0x233206dc85102a6 0x39641f8789062a 0x1d120a9c3b30abd 0x1a1c5cd803514e2) (w 0x20440768c911042 0xa3c4d08165027e 0x21040498c6510f6 0x2ffa147c0db0fd2)))) (q (q (q (w 0x2c8a16ac0db17c6 0x1f0c16a82d98132 0xc9c06d8733059a 0x196c31e870f04b2) (w 0xb6410d42d5990a 0x1cca10dc0db1662 0xb3c16e87c3021a 0xbae16982b4821b)) (q (w 0xc1c2f081dd06ed 0x297420686db0426 0x18c41f87890dd6 0x118c3d543778d9a) (w 0x74428784f6874b 0x15945dd8553185a 0xfa642880db0ab2 0x1cca233c1991951))) (q (q (w 0xe544bc446b8436 0x14be17382c088df 0x2e8a14bc29711fd 0x14de49383d300c2) (w 0x2e6a2a2c2f71171 0xd4c47a88110436 0x1a6c26c81a70a32 0x157e22880630dd6)) (q (w 0x36c20f846f0aa9 0x215220fc6ed1326 0x1c3c2cd83f10c06 0x88c113806f0b9a) (w 0x34c064893b02b2 0x1fa4420819f0502 0x2e2c30b891282b3 0x174c13f85cd0af2))))) (q (q (q (q (w 0x56446c859d1596 0x1fa457f895b0582 0xbe2113c0db09f2 0x7c42bc82411782) (w 0x20842bb841f10aa 0x2b2c2e685270ab2 0x1af442088d90b3a 0x36c42884ab0cb6)) (q (w 0x2e2c101885484ff 0x86c147811105aa 0x67c2d681c50fd2 0x564607820381b6) (w 0x36c27c822704fe 0xb1c18286eb0cda 0x24c44fe84ab015a 0x56664280630dca))) (q (q (w 0x89e3e18af308d5 0x18c372893102b2 0xb742354159990a 0x1b94498815910b2) (w 0x5666428063015a 0x2a1422d810f1021 0x43e26d84d9190a 0x16b446c81c70405)) (q (w 0x43c42c80e709f2 0xb1c375866d01b6 0x24c40ac8451015a 0x80e64280630dca) (w 0x149c63f800f0abd 0x16fc2de85ad0582 0x2bfc425845101ce 0x29d4046427f81b6)))) (q (q (q (w 0x2bfc13f8859150a 0xb1c26c80db0406 0x24c40ac84db015a 0x89c64280630dca) (w 0x321403186e51262 0xb0c0e2808c82b3 0xe1c29a420384fa 0x331c54f85af01b2)) (q (w 0x256c046850f038e 0x9fe2c08854844f 0x43c2d780d90a4e 0xc8c1098307044e) (w 0x1b6c64280db0f12 0x18c32d863d0dd6 0x232087c159048e 0xb1c13e8203021a))) (q (q (w 0x56412380db021e 0x15d4072410d90b2 0x69c2a283e881cb 0x15fc2c08bc908ce) (w 0xc1c30680e510aa 0x17a436d80db06ee 0x91c37689930dd6 0x32143e182cf0646)) (q (w 0x18c086865b0c7a 0x324a072c85902b2 0x4361ca83530792 0xfc43ff8ac70e1d) (w 0x36c5e4885507c2 0x1ffc055870e821f 0x2ae06d83e107e2 0x1ffc562835b1021))))))) (q (q (q (q (q (q (w 0x158c0de878b01ce 0x2ac42a857f0aca 0x71c425851906a6 0x1fa4420810f034e) (w 0x18c375869b01b6 0x14640d38bc88157 0x13440f88555021a 0x28242ac88511096)) (q (w 0x1a6c06d88990afe 0x18c37689930dd6 0x2142055c2470156 0xf4c0f883950aaa) (w 0x1ffc38780970482 0x21541f083f10ae6 0x1bb44c980db0156 0x9fa055c24700c6))) (q (q (w 0x39405585270aea 0x1cca055c159048e 0xb3c16e87c314ca 0x266a072c2c701b6) (w 0xb1c072885908f6 0x18c05680ab105e 0x3961238811190a 0x4361b783bd07a9)) (q (w 0x43e276847b0bd5 0x12fc27389f702c9 0x147c290836d0472 0x39427d810d021e) (w 0x2ac41787e91082 0x2ffa072c81101b6 0x12fc65789f717b2 0x29cc28f87ff06da)))) (q (q (q (w 0x204427d87e91082 0x36c055882f10aa 0x43e23d8b7a821b 0x12fc42a8caf0ffd) (w 0x43c42087e9140e 0x43406d80e508ce 0x566055882f1022 0x21c4630806112ad)) (q (w 0x119c087815906de 0x2d9c40887e9021a 0x36c055882f09f6 0x148c273410d81ca) (w 0x1fa4055882f01ca 0x26ea087c10d1082 0x2104086810f1246 0x2044055882f0fd2))) (q (q (w 0xb3417d40e581ca 0x436055882f059e 0x3dc399821b1261 0x174431782b5081a) (w 0x18c0728c85034e 0x29459b410f821a 0x36c0878243013e 0x43e27d80e5085e)) (q (w 0x1f0c0e388b3151d 0x39421780db021e 0x227c467410f89f6 0x4343e18a8f1936) (w 0x10bc06d87e9058e 0x321405684fb01ca 0x2b6031810f048e 0x20bc3f48841097d))))) (q (q (q (q (w 0x5243ff40e58156 0x20bc07284ea821b 0x29c4086410f8156 0x273c22883891022) (w 0x2b442580db09da 0x20bc1a28b9f0e66 0x43c42087e90156 0x170c39940db80c6)) (q (w 0x1fa44208451090e 0x436055882f190a 0x121c42c83930e65 0x20bc3f48841137e) (w 0x1144056884b0156 0x172405c82fe815b 0x321441f8931026e 0x36c03185d10bde))) (q (q (w 0x328205cc8210eaa 0xd1407240db8156 0x18c42c865b021a 0x122c072410d81b6) (w 0x2ac41780db021a 0x2b426280b881cb 0x36c25580e510aa 0x20bc27680ab105e)) (q (w 0x169c20640ab8156 0x40c4e240ad80c6 0x22da05cc205032a 0xfec2c640db9366) (w 0x1ad42ee864d04ea 0x15c42b085970d66 0x124010821703ba 0x2ec411b8ae30706)))) (q (q (q (w 0x1bb444685d10c3e 0x12141d786e90d8a 0x1c7c490402189e6 0x13b4072c4790e56) (w 0x4361b788748207 0x19ec087c0630dd1 0x131c389813709aa 0x1cbc39284eb0956)) (q (w 0x4fc0c441498e42 0xc6c57141598282 0x12bc48541bd86d6 0x293c38b4203895a) (w 0x288c109c91918ca 0xff4055421b8182 0x10f210dc21b0e46 0x3b44548a1f09c6))) (q (q (w 0x176c10981610e46 0x5942eb8722844f 0x25dc50f84dd0426 0x1c5c04785db1152) (w 0x89c0998141027e 0x3043938a230436 0x89e1278a4c8437 0x1f02120c21b0e49)) (q (w 0x208a13ac73101ee 0x11041fe872508c6 0x3dc5f8427f887e 0xff400d428f8e4e) (w 0xbe621b801a85ab 0xbf217dc3fd0945 0x2214290436d85a2 0xc3413982fe86ef)))))) (q (q (q (q (q (w 0xe0e2618ae8861b 0x292a1c9c0f70481 0x1ac0ab43bd80c6 0x9e4164813080d7) (w 0x18c4e3413183b6 0xfee25a87fc87d3 0xc82193c063064d 0x18c272432180c6)) (q (w 0x11ae03185ae883f 0x15da237c0630b55 0x18c191448780c6 0x12d603189fc8647) (w 0x21fa268c0631449 0x18c37544d580c6 0x137603186ec89b7 0x284a269c06309a5))) (q (q (w 0x18c3d144e580c6 0xcee031833a8a47 0x1bc22a2c0630c81 0x18c447455f80c6) (w 0x15ce0318ace8ae3 0x24222bac0631441 0x18c0c7457780c6 0x8960318224831f)) (q (w 0x12e22c1c06315c5 0x18c2d444b980c6 0xbce03182f28b53 0xdaa253c063094d) (w 0x18c18f436b80c6 0x12060318480863f 0x224a2d5c0631679 0x18c36b45af80c6)))) (q (q (q (w 0x276031809c8ba3 0x187202fc06300bd 0x18c4bb45d780c6 0x17ae0318cbc8bb7) (w 0x31e2301c0631319 0x18c134461980c6 0x1876031867e84d3 0x239a320c0630dc5)) (q (w 0x18c314464d80c6 0x121603184848c53 0x183a32dc0631149 0x18c365460f80c6) (w 0x1a1e031875a8cff 0x51a202c0630809 0x18c440414780c6 0x1ace031885e8d43))) (q (q (w 0x10322e4c0630b91 0x18c646440d80c6 0x1b0e031897e8d6b 0xbb2144c0630511) (w 0x18c4fd42ed80c6 0xd7e031835e8d97 0x73a324c0630c91 0x18c01041cf80c6)) (q (w 0x18e03181bc8043 0xae406780c90259 0x20740fd82308193 0x32414040cf903e) (w 0x7ec35d40c981ce 0x1e402b8237037b 0x20aa15cc16102ca 0x2cfc026835b0ae2))))) (q (q (q (q (w 0xb0c06b8829034e 0x23bc0528aff0156 0x2643ba81110456 0xc2c20646d7813e) (w 0x9645fc882c8dc7 0xb1c38289d3048e 0xb9417180c1002a 0x2fdc04986d705ce)) (q (w 0x4fc4dc46d7904e 0x1b960b28161012a 0x1872374c5e909b5 0xb3420646eb83e2) (w 0x1bc65a7875e8ddb 0x42387c6e9056d 0x244a12dc25f04b6 0x190c347425f8282))) (q (q (w 0x190e487841f048e 0x3052347c6e90569 0x1c3a374c63d0c4a 0x2bf2387c0ed04f2) (w 0x1c3c0b24723915a 0x1c3e04c8521034e 0x72438b8c8f16b1 0x14e4398810b0226)) (q (w 0x1c5c081870f0e4e 0x44c0e482cd0eb2 0x1342089c11b0216 0x3b408981c984f2) (w 0x13742798c5e8227 0x1cce4c582048e1f 0x1cd640a845b1045 0x14ea1abc35711f5)))) (q (q (q (w 0x15e429047558c3e 0x87c399475b9776 0x1cce226804c843f 0x1e263a885710e9d) (w 0x9cc2fc82930809 0x1d5a3c7c53b0bde 0x1342266c831099a 0x208c3da8279059e)) (q (w 0x112402647a38156 0xb6c23584510862 0x16342c883f31822 0xafc141826d0d8e) (w 0x207405584f30b5a 0x138c507428386a6 0xb1c23589d308a2 0x2ec41bf81a70506))) (q (q (w 0x14a42ae855b146e 0x329c40d8a5b09e6 0x207427d824717c2 0x137444686bf103e) (w 0x136c36d810f0d8a 0x8fa141c0ab1046 0xcc15d80590172 0x69c02c8be48173)) (q (w 0x9f440d85291762 0x1f3c14180330172 0x1374446881f103a 0x3b43d180ab1046) (w 0x13cc06189608067 0x152c35a881b008a 0xafc183819b04da 0x13ec1c28b1d0b5a)))))))) (q (q (q (q (q (q (w 0x43c36288170f9a 0x93c11980cf034e 0x7ec40f80ed0f46 0x187c40e80330072) (w 0x304202cc0ab0a76 0x156c51b837f0b22 0xc1c27981ab11a6 0xef440d8a5b0612)) (q (w 0x69c02c82c703da 0xcc01c80cf049e 0x191440f881d09f6 0x223435f853b0c3e) (w 0x208c26d86db09ba 0x270c3d140338156 0x13421884350b1a 0x28dc2288353089a))) (q (q (w 0x7b440d84f3024e 0x223440f881d09f6 0x208c08786c509ba 0x16616380330156) (w 0x206c061c5291761 0x1ed40678039194e 0x1640d381e3160a 0x207c40e84fb058e)) (q (w 0x223429d862f0c3e 0x166055882309ba 0x69c0e380cf0071 0x7b652b86b483c7) (w 0x1ed4141c2791171 0x69c061881b03c6 0x18bc30f881f103a 0x208c26e888d0a76)))) (q (q (q (w 0x19dc01c42bb8156 0x6640f581ed070b 0x30c40d854b0a42 0x223440f881d09f6) (w 0x1ed413c882309ba 0x16401982bb0586 0xd4c39944318156 0x28dc2c684510866)) (q (w 0x10d605584f3024e 0xc241278a810c31 0x164c35a85f90176 0x7ac233846f0072) (w 0x152c29081d30a4e 0x8c15784351036 0x1ed43d182790862 0xcc02c82bb0586))) (q (q (w 0x17bc44686c50db6 0x14ec26e810f09b6 0x1f3405584fb1046 0x207c40e88170ede) (w 0x16607681ec8067 0x184c17e83070c09 0x8fc0dc820903e2 0x1dbc12381d50cee)) (q (w 0x14ec2f78279102e 0xe40d3850f0156 0x21dc049846883a7 0xe4076813302ce) (w 0x13842cc42bb903e 0x16342098293017e 0xc7c2a681ff0b12 0x74c24382bb0c3a))))) (q (q (q (q (w 0x8c290852700b2 0x13ec58282b3034e 0x207c40e876f0f9a 0x18bc13c80330b46) (w 0x1b1426e86bf0a76 0x1382011c0ab021e 0x1662c68c49017e 0x100a0e9c763090d)) (q (w 0x2fc36680fb0cc6 0x163462480590826 0xa340e9854d0b12 0x187418f81ff03ee) (w 0x1b1426e86bf04f2 0x1dbc3e68a57021e 0x3b428785a3103a 0x2f6438140598156))) (q (q (w 0x166076805904b2 0xe44b480ff0d69 0x9e440e82af00b2 0x166055853b0c3e) (w 0x1ad43c1824f116d 0xbf207fc53b0c3e 0x91c11f81f1062a 0xc2c09e861c83a7)) (q (w 0xc000854d05fa 0x184436a81b91892 0x15742f085e70bfa 0xe416481d3090e) (w 0x75c290852701fe 0x8c02c82b7034e 0x205c3b784fb0a1e 0xcc2d1881f103a)))) (q (q (q (w 0x14ec2f7862f04f2 0x43c36284dd0d7e 0x7ac23340018156 0x312c2a380390007) (w 0x16ec2de8527071e 0x13744468033103a 0x440d86c70b1e 0x2ac08786c504f2)) (q (w 0x145421b804c8047 0x1660768527161a 0xd4c21b844f0099 0x199207fc0ed07e6) (w 0x1342018ac513fe 0x2f642478698827b 0x14ac09e80f70e4a 0x1642dc80ff0a2a))) (q (q (w 0x3b405f80391672 0xb1c58282b312a6 0x16342c784130046 0x440d84f30d8e) (w 0x43c317888d0d8a 0xaac13c853b09ba 0x205c3e688190156 0xcc40f881d0f9e)) (q (w 0x148c32c87b28003 0x26843a34023864e 0x166584816b102a 0xb1c17387250046) (w 0x2064363858f0b76 0x168c3e788170ede 0x3fe40e80ab09e6 0x1c943e7881900b1)))))) (q (q (q (q (q (w 0xc9c62e840c80b3 0x14ba09ec4dd1326 0x19420dcc0590212 0x11ec1d4804d07ee) (w 0x12dc25d41d3900a 0x205451483b10822 0x179c31882df03a6 0x31ac10486090322)) (q (w 0x15cc067803909f2 0x16b4228858f034e 0x4f416385bf0b76 0x3fc13682730372) (w 0x149c296852b1596 0x205c3b787cd1032 0xcc2d1881f0f9e 0x207427980010f6a))) (q (q (w 0x14ec30f851d0c7a 0x33e055810f0d8a 0x2f6a07fc19b0ba5 0x148c19384df03aa) (w 0x31ac39280590412 0x16b416382e505ce 0x14540d3802701fe 0x18f444680cf1762)) (q (w 0x143c28e84f309ba 0x207440b876f0156 0x43da8033103e 0x2eec5c28746804f) (w 0x137c123830b0072 0x16cc3e789d3081a 0xb1c40f8521154e 0x206c07982e318d6)))) (q (q (q (w 0xb9c02c84fb004e 0x33e01980010f6a 0x71c43c84230071 0xb9c02c80cf03c6) (w 0x1ed4019881f058e 0x166013881b0002 0x43da875503c5 0x132067c0271036)) (q (w 0x2a6c22884450c1e 0xb0c2d6835301da 0x206c02c80cf0a4a 0xcc00087b5004e) (w 0x287c36f400189f6 0x14941a980f5004f 0x134055845109f6 0xc2a340338002))) (q (q (w 0x9e451a4003871e 0x16742d685730c92 0x16605583fd0b1e 0x26dc24783e10d59) (w 0x114436f8a1f07fa 0x4f633e8c3c819f 0x4f41288a0d0d91 0x9e44ae80cf0d56)) (q (w 0x187c26d8949146a 0x3b407a83530a76 0xff436f8a1f087a 0x13422880ab0002) (w 0x4f61d08960819f 0x2ec45bf82250aba 0x1ef44ce827b04e6 0x302c2c687bf0f82))))) (q (q (q (q (w 0x264c34d83fd019e 0x1b7c50f8be709ba 0x25241fc84510002 0x16b4055804d09b6) (w 0xc2a380390336 0x1642dd8527071e 0xe02680010066 0x9e44d381ed108d)) (q (w 0x3b426d85e9058e 0x2ac36f8a1f087a 0x4f2019c03908a2 0x18e4112855d04f6) (w 0x26743c78bb116fe 0x1efc3e087bd146a 0x264c34d83fd0066 0x1b7c50f8be709ba))) (q (q (w 0x25241fc84510002 0xe4055804d09b6 0x2dfc288802080b3 0x1d743de8a35133a) (w 0x13744c980330f7e 0x2f9c02c80390156 0x3d426d894907f2 0x41fe86df143e)) (q (w 0x8602684510156 0x2945c28ac3028d 0x2f640b285690d5a 0x30c4244848f0922) (w 0x144c41a872d0fba 0xb1c60580f7160a 0x136c4a485e90b6a 0x287c21e80ed01ea)))) (w 0x114405583fd0dbe 0x19cb39009a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1966170),(1,9187559531929300041894),(2,14499438098204019736582),(5,136905372663886),(8,1026919682631073931),(10,1026919682631073939),(12,657604719695413264),(13,14362787926),(16,72544035656550436176314542),(17,4126073443098576776100174675393694752867352601),(19,343),(20,7379490355387416322188),(22,13892771975),(23,136347495260187),(24,14429577351),(25,5050889509319458964311398438101047),(28,1425454),(35,3367548648892260790728930442054176270729756678),(38,1753174),(42,1121523315305160857),(47,9150620989089882620001),(49,211692274781003802),(51,132502762168459),(53,8117414164280441520267),(57,1950141109204549679),(58,1121523315976560841),(59,7526974223339490459784),(61,927825094242844729),(63,94906432701313936800473115),(70,1035928528602734689),(72,1040428282691068039),(78,9150666050926625734753),(80,13893181575),(81,113811735830663),(85,114),(86,544999883388977184),(90,1040449725517127830),(92,74960558986074156327886999),(94,61479228978961233119319965065135325250),(96,123155504037921),(97,108203325485551235583762470),(98,13355929156955451023407),(100,9187451426844196528281),(101,12765664863547799822362),(107,116010826260627),(108,4464621025927824343072),(109,11142914363603156328462),(112,12618090910408166268950),(113,990891434361176217),(114,1013429227599626264),(115,136903694672053),(116,8117522241875204046988),(117,103367400792108542871592982),(120,1414216048928243759),(121,127008761110697),(122,12618090910408166268998),(127,1121528264047124661),(129,123709487775768),(130,11806925099258993901600),(134,1040450275608486082),(135,416),(137,69823804979436288843079735),(138,8486470661088258408595),(147,544997684231733304),(149,7969682573058819367047),(152,6368961373795883989432396157427758),(154,1360171757042270255),(163,7600761199081552543776),(164,123708883795992),(165,5792975779010389852296),(167,8154168030943002083464),(169,32947139744630824428175394),(172,873792346491412614),(174,84672664182919),(182,8855139800492855271457),(187,7932780074412939157537),(190,80273610948643),(193,203417369329699),(195,873790146729820294),(196,873792345753075846),(197,873796743799586950),(198,124804368777350),(199,111234457600773039487164461),(200,14905419600110310195234),(201,873791246241448070),(202,873793445264703622),(203,873797843311214726),(210,1026919682631073959),(219,10846928735012546469894),(221,747804643539490373091471999016),(222,657601420891381803),(223,1121523315976298665),(228,63225677144086),(229,8523269561548874596490),(230,8523413684433464967302),(231,1010189298781438891347935494169),(232,1035927981128999046),(236,136904500322498),(240,9187564043226314096814),(241,11142914411437013393498),(247,128102769434758),(250,100616455209095),(254,13892763787),(256,9187514501980541804748),(257,117269494288334069109948482),(258,11544125578),(259,11678343306),(262,1085491220087062704),(263,702645112874147868),(264,1639370192847233067),(265,968360241749172248),(266,3166841946426044110890936057734487742502641690),(269,1008889885521879064),(271,1941675),(274,517972787932512298),(275,11142342386109246791727),(280,1360149213027319846),(286,792729753094307879),(288,123155503128600),(298,1441218403963764753),(301,8412526042863006523531),(303,96217804750987),(308,30789479899153),(311,960732748074441547984805347362),(314,8855256894083166822423),(315,59822521210098784730594229708680224808),(318,1040432681274704047),(319,103372307846721725492936726),(320,12081062034),(321,1396182412656304166),(322,34155844189827212159238173),(324,463914196019830795),(325,117570471080877648846643206),(327,846818694612989590738297348151),(328,118761685926071),(330,126034796609696959604080660),(331,8523229028602338467990),(332,8560329705974331457736),(333,321),(338,32040297801453765893636102),(339,14564319433),(340,103916131229862),(342,8892393559568301875232),(348,11142509040738016550950),(350,11585379519488806297626),(360,247607957162471252242194317318),(362,963870383533678675),(364,11745337483),(373,11437526291493953937430),(374,25841274978329),(376,5387097863744825597977),(377,1441182670238515217),(380,963870381386031127),(381,12765664863547799822410),(384,107212048482320),(390,1414193508469940250),(396,14497112150),(399,63225945579546),(400,175925887434800),(401,175925887434784),(402,1396163716931960851),(403,175925618933792),(413,1282437145588709876344517400990511179273355296),(414,14794739153262386675778),(416,1932092074401251350),(427,8486475169637634523336),(428,7158165463547801387146),(431,19109822912281631034617071769791774734),(433,12027664488512367419398),(434,846849518089030855946956030024),(435,9150666051479267893455),(437,4026875930),(438,52174227238944534280821267149520715782),(440,136904701575337),(441,72846340947973834647601346),(443,8560329705972183736494),(444,8486470661086043586694),(445,75264524502480783842451601),(449,1040456873349456079),(450,96768567328814),(453,136905372786883),(454,109412682498185),(457,8264825939997686505495),(460,12618009843415447429145),(462,2028466290842674116885172300431366),(465,2150183032896596138257680794451978),(466,12618117929805699014681),(467,13691871370),(469,199018786078797),(470,1630361895557636173),(474,819741454247182390),(475,1099010816069042349),(476,121509928083654),(478,1441214007192518703),(479,62126433886240),(480,75264524642109967430238414),(485,1504245711217672206),(488,109412029908202684592807978),(500,83016886444082),(508,24832032869),(509,8855364976076176875535),(511,465522895143708307142464802077541291606022),(514,63779392602162),(515,4026925088),(516,117661972979858),(517,136903359135890),(518,4026990624),(519,1597518),(524,1008919578443644982),(527,1585320401323098144),(531,123158389465167),(532,132506990485703),(534,9187523502580377649304),(540,1540279456911474758),(541,12617969311018801217558),(542,1540279456911474710),(543,1540279456911376406),(544,1540278906820018198),(554,100616455241874),(559,122408203798455938494070850),(565,1693419987324829752),(571,8412692696941886718105),(576,2454453846526764071806047716130848),(578,58830449360938),(579,1657386792527921200),(580,9187505488733100589209),(582,16174096433),(585,1117015867454570701),(593,1558296054712647754),(594,1558296054712647706),(595,53332421484570),(596,1558295504352788506),(601,122407429003680743806222365),(602,53332488683552),(604,6174662723),(605,247616118703174372530829410332),(607,1026944424931295426),(608,1026944423521960093),(614,104581233990618070041452626),(615,11806425144171730042905),(616,30790016974870),(617,481935743771099215),(618,66528238829624),(619,463901001410535438),(621,420),(622,424),(623,62126165450784),(626,4243215057748501389391),(632,1666456664415027250),(634,194620672491619),(635,194621209362531),(636,101167352111273),(637,227),(651,1612345298024603689),(654,413),(657,175925417476121),(663,1121496924475826326),(664,13208413748962376736809),(665,13282160193960348811304),(666,277330306866150144393750085666),(667,69521130766659260983132294),(669,432),(671,12765628834200420999194),(674,175925081907217),(676,13873068553795116367962),(677,9150666051479267508390),(687,50583642390557),(688,1639371844329504812),(691,9187564032778806100141),(693,123314123386405015691821122),(695,1121531013564825817),(696,517972787932479526),(697,63779392733266),(698,4026941466),(699,58827899027503),(702,16175112241),(705,26391433527334),(715,33853944681719847509622818),(716,1675405039931916340),(719,74962440711598410707476620),(720,136355885252788),(724,206716307021912),(725,614090803520885369427733446712),(726,101167352152230),(727,66527433523256),(736,1121523865061097589),(737,15201202550773226143769),(739,8707682954689777508406),(740,6107250717),(741,12282175630),(743,85772108693537),(744,30789479956497),(746,1117025214578606280),(747,463901001343385614),(748,96723216235194864068059168),(749,50583642456090),(750,14351864145614343323654),(751,3221487645),(752,14315123789751604543522),(753,14942159955973048975366),(754,3221463057),(755,15089887040847405711394),(756,3449143),(757,517964540790104090),(758,34759864332729215900639257),(759,3547451),(760,188030850195478),(762,3318031),(763,3186967),(765,2292159902540046336915620455915554),(768,3514653),(769,130872972157180921396854798),(770,14499591230488700059682),(771,1040432129304051847),(772,14794739135668052885538),(773,14499591248083033849922),(774,3187043),(776,3186983),(778,15503646855),(779,96768768565387),(780,8782530966338335751312251983904782),(781,136905372786861),(782,63225609928730),(783,3547439),(784,118209782169742),(785,3187015),(786,3383607),(787,19940752691209069401735408180477222959),(788,463919145969901590),(789,75264524642109965081100456),(791,3547447),(793,3350841),(794,819741453911638070),(795,131955220627553),(796,111829881547431942942285874),(797,80273610948675),(799,932341339932147846),(800,175925618802717),(801,433321934195562145398305062938),(802,3547457),(803,1085497268139040913),(804,1035891693687857202),(805,84672664125494),(806,96723215973965194959642656),(807,901329760518984575618105368620),(808,14942313105852063088706),(809,15052993570294320398402),(810,80273610948709),(811,59485062437019639940397353020015870024),(812,15089945614031377539106),(813,12987052816778924843040),(814,1121523862846480534),(815,3481935),(816,3514703),(819,1035908187906162790),(820,2810177),(821,116009685147786),(822,3449175),(823,14429839495),(824,1026944424931352718),(828,927841585306451985),(829,3416411),(831,69521130482871455388450832),(832,3514715),(833,222108463186019),(835,1008923970718367770),(837,3514721),(838,1080944184179867760),(839,30790016876566),(840,702641815480746012),(841,118207567044679),(843,136905372278929),(845,3449191),(846,819733754846912566),(847,564567458592812495182448738452),(848,74962256181087482048905248),(849,1116972981198831736),(852,3416427),(853,13651626560120932646962),(854,1035951067315855456),(855,5608458770086332391440),(856,123709890846858),(857,1080959577744703520),(858,58827227914266),(861,80273610948714),(863,3481969),(864,1080947483117223969),(865,11807033199944372977696),(866,3416435),(868,916145147618989501822013947920),(869,58827899002906),(871,74962256293694518452109446),(875,9187487455640946892896),(878,8486326530506415587462),(879,428),(880,1026944423119003801),(881,3758358557),(882,1008920126051999777),(883,1080977172481187894),(884,1445718706063073302),(885,94015962144794),(886,32989040082969),(887,8855446079355061403737),(888,968354193495605302),(891,34154183757651457591156758),(892,1080987069697146934),(896,846820507706404471017958989846),(903,517973337956999210),(907,684627416971264024),(908,819734303528837174),(913,8855446079908441612441),(922,1117015858930720855),(924,1121522216330772663),(925,819733753772818478),(930,103371644007116257754800150),(938,303),(940,136351656902713),(941,8892398123648451731622),(943,819735405792378934),(946,1445718706331508762),(948,927821796849270862),(949,1080977170467921944),(950,963869287847886934),(952,80273610948698),(954,1008886590141939808),(956,9150404798711757217846),(957,9150670554529273585864),(959,1163291),(961,221199),(963,136904701403248),(964,8486204898674880069660),(965,13893206214),(967,517972786523054127),(969,1085474174569488529),(970,8523413693780991590574),(971,14315123789751940145186),(972,1026919682966642856),(973,8265118744350733107257),(974,13893034119),(975,14497276099),(976,614090803558139176332473483398),(978,14905419600110645796898),(979,819754099772031030),(997,12618009843414642122777),(1015,13892968595),(1025,886440030015614491292758392911),(1027,4543636121564092401994488598618144),(1029,8486466127797655748697),(1030,963853891262038105),(1033,9150458859502760444038),(1069,6125842350033990642884361899597862),(1070,1639370194860736556),(1072,1117024662808625249),(1073,1117024664017289336),(1074,196819561537603),(1075,196819561537571),(1076,13893132430),(1077,9150621011627119288416),(1078,9150621011629736509529),(1079,126454307012669),(1080,69823436044572409723961478),(1081,132506252337346),(1085,11745312913),(1086,79171347496993),(1089,123154966855713),(1091,55616786497414924738887814),(1092,8523364136590689583238),(1093,594245071879327059109264850984),(1094,3481959),(1096,118211594215559),(1098,544999334170386520),(1101,127008023109834),(1102,74962256293719262832951494),(1103,13892804747),(1104,11142297321521979711530),(1105,12618469225971206258775),(1107,1080949679992873053),(1109,131951865233469),(1110,118209245290641),(1111,131944684052523),(1112,13892788359),(1113,113811266068646),(1114,15503843463),(1115,1360145914559586318),(1116,1396182408629731366),(1117,616566985314712985882693402763),(1118,16175136989),(1119,1044962122311065775),(1120,1121523864993988761),(1121,15101141145),(1122,16711950489),(1123,14429659278),(1124,14429667481),(1125,13892796561),(1127,13892968602),(1128,963850593868234838),(1130,819733752497750062),(1131,9187577554574884929689),(1133,3416379),(1134,100617461899411),(1135,1116992772810154000),(1136,1843405),(1137,125359426650265),(1138,824243954093621272),(1140,1049465171377447046),(1141,3481903),(1142,8264798949191549976654),(1144,1035947225669755014),(1145,13893197963),(1147,5608490317826732245016),(1148,118761685942470),(1150,8597218685024632193230),(1151,1040432131183337622),(1152,9150593984536427307062),(1153,1117015865104793657),(1154,113811198787734),(1155,13892821131),(1157,14315123807345938333762),(1158,10336018579),(1160,85772108251169),(1161,96217603424395),(1162,14430003350),(1163,126456119541907),(1164,14429593735),(1165,9187564039927108223160),(1166,127008023109774),(1167,6752206471939576045596),(1170,8855364982672240377944),(1172,1040432130981970062),(1173,16617114724944771795730637837180223498),(1174,1035891143059628115),(1177,15503745190),(1178,13208413754460270542886),(1179,127008023109647),(1180,1008892084881154075),(1181,923333041904107668),(1182,972895731307700371),(1183,16711983288),(1184,132505715417264),(1185,1008885487811043375),(1186,1040455773166624934),(1187,16174678121),(1188,3449203),(1189,69823804979453883109982342),(1190,833263249520951440),(1191,79172421296218),(1192,1695939),(1194,10537320595),(1196,1843289),(1197,100617059221639),(1198,13651671604913836523570),(1199,13087727702),(1200,2089335797133173826439968242941962),(1201,7600743172038122463310),(1202,10335928343),(1204,1360145914492403726),(1205,1035928529474994204),(1206,136346555850807),(1207,113260167282715),(1208,123155503726625),(1209,136349642858551),(1213,13893189767),(1214,8264798946442770391065),(1216,131955220938849),(1217,1121528812863414441),(1218,11142518046831921004558),(1219,136352528539703),(1220,1666395090623021111),(1223,5030631862445306618670890688569376),(1224,136355885293748),(1225,3481963),(1226,851276548451483664),(1227,8486322025257252274310),(1228,1414193508939915290),(1229,1121528813870317752),(1230,100059182391339),(1231,12618036865563303231567),(1232,1121521666641903773),(1233,132506990731465),(1234,8486326528305781686406),(1235,11437765008663691845682),(1236,8855473096552094556231),(1237,13651113095329869389879),(1238,6509953053),(1239,119311374639250),(1240,11208343687),(1241,131951059410991),(1242,12282183827),(1243,846820506821127387566534443087),(1244,123155772473377),(1245,8412728726839155589314),(1246,103915929870492),(1247,9187505493132019597506),(1248,16174129201),(1252,12349530259),(1253,12282282131),(1254,524948239253372990730749993094),(1255,1026944424528675010),(1256,1121530462734835865),(1257,3758489632),(1258,10469851197),(1259,131956429406298),(1260,707145415577878634),(1261,118209782194321),(1262,886401642377635721902182555727),(1263,16711950551),(1264,123709890822172),(1265,123709488259223),(1266,113260167282749),(1267,10335953035),(1268,131951059746895),(1269,1085463728604979342),(1270,113254932537387),(1271,3154354193),(1272,13355960682703672369199),(1273,79170877267997),(1274,810742502202146832),(1275,119310837670039),(1276,15201202550773159034905),(1280,123616539322239865447612450),(1281,916185041101089603360561643547),(1282,83568923975735),(1283,127008090284233),(1284,136905372786864),(1285,113650834045416353091026969),(1286,13892763793),(1288,103367400792108542938767439),(1292,1035925232752582790),(1293,1085494518957547718),(1294,136347495178269),(1295,3514711),(1299,120958493655094),(1300,53332488683545),(1301,15100256345),(1302,123155772538913),(1303,1040449725315375251),(1304,96218408665226),(1305,8486331036855090659496),(1306,1035927977571672118),(1307,13208413754460270772294),(1308,85768417263649),(1309,1121523315976634537),(1310,1121528813870055605),(1311,1121523315976364201),(1312,13893189777),(1313,1035941725963935914),(1314,1121530463808970968),(1315,1843293),(1316,9187577558973266985127),(1318,11142315362309238030383),(1319,14429692051),(1320,13892698251),(1321,1040450275608510671),(1322,136905372827879),(1323,1228827),(1324,1228939),(1326,66524144861216),(1327,7637771786870221488182),(1328,7583539217),(1329,8892393559566422835232),(1331,127006881423399),(1332,10470252679),(1333,1044962122311000233),(1334,100615380738099),(1335,824244503850336284),(1336,13893157039),(1337,1044962122311327951),(1339,104576326629737570555781149),(1340,1035945575932559499),(1341,127008023109777),(1342,1116979029653635192),(1343,1121528812729393328),(1345,75264524642111064458494120),(1347,136903627784345),(1348,127008023109807),(1349,7932973746240621781126),(1350,15101255833),(1351,8523413693231168676015),(1352,96217737666695),(1353,1163287),(1354,1261591),(1355,221207),(1356,8892393611801749258441),(1359,945838393240854617),(1363,127008761258150),(1364,118761685926041),(1365,1026942224498704541),(1366,1630361895557480459),(1368,544997681010171936),(1369,8855473083357954695207),(1370,101167351947411),(1372,85769021300769),(1373,1666466566462398514),(1374,16617195862012337906097615703833329682),(1375,136905572950073),(1376,132506654679185),(1378,9187505488733838868674),(1381,136904768413877),(1382,886434589258986293865833160751),(1385,1008919576698273825),(1388,13893157009),(1389,14564352146),(1390,990895282651816076),(1391,8523373161384344993938),(1392,8597218666330316988586),(1395,16174669997),(1397,118207634554970),(1398,968389931650171026),(1399,873796744135131270),(1400,1080987066341130273),(1401,53330005327897),(1402,96218408771726),(1404,968387731553378443),(1405,8486470663288824971398),(1406,131956429406352),(1407,1040432681274695830),(1408,7158124910807975280774),(1409,13208332681419566997542),(1410,1396179110161997862),(1411,125908511481958),(1416,824241204979949703),(1417,8486326528305781686415),(1419,103371643597287042329468950),(1420,963870386017198219),(1421,824243403734728790),(1422,130873009199294453656182826),(1423,873799495061913738),(1424,1121528813870399654),(1425,10537255051),(1427,136905372827849),(1428,1008919575893254240),(1429,125907906732129),(1430,1080990368231374945),(1431,1117005969499996217),(1432,11745304711),(1433,8412526042313250930856),(1434,12282183833),(1436,12416573609),(1437,1080977167783567377),(1440,454635022720153215127120197213664087130129),(1441,9150593952648576835612),(1442,1116976276981891161),(1443,125359426822338),(1444,1026944424528593053),(1445,96217066496016),(1446,113256811995153),(1447,968374534997622918),(1448,968374534997680271),(1449,113259362205793),(1450,79171347497039),(1455,118759470399542),(1456,684626315781611544),(1457,1080977170468306968),(1458,1080987063388069905),(1460,13577348635934797389872),(1461,1117025214175764678),(1462,1121528814205739184),(1463,1121528814205984944),(1464,792726998207307791),(1466,1121526065158389941),(1470,131957033476281),(1471,1630362445917470767),(1472,9150404814659709632569),(1474,9003074067446503940253),(1476,74959009283906837427200087),(1477,7158165463545855164550),(1478,1117015863091470423),(1479,1117015867252736089),(1480,13892968523),(1481,7896134288640320413774),(1482,8523269561548874670223),(1486,810742502202245148),(1490,8560298174177856389209),(1492,6457112607209724887118),(1493,84122774093878),(1494,1008925627905581208),(1495,10268844167),(1496,13208386729564038815782),(1499,86321730297995),(1501,130303940485286),(1502,1121521666641985730),(1506,1035907085978312783),(1507,8486331036855224877224),(1509,14429913271),(1510,12282208403),(1512,1117005966950203505),(1513,13355924648408021327919),(1514,7600716163088030679153),(1515,968375087236817043),(1516,11745280145),(1518,79724123611272),(1519,1121530463808970936),(1524,11142090152090762821673),(1525,100615649910926),(1527,103371422682229364935557142),(1529,127007955804335),(1530,13355924648408021327914),(1532,16174678189),(1534,68917073748281861346967709),(1538,108203325485551235583762502),(1541,13651108582384393183287),(1543,1040432681274720431),(1545,1040449723772100783),(1546,1396179110161997846),(1547,411078048925822023393198867443441444667426),(1548,118207634554904),(1549,100615448510488),(1552,16174784685),(1553,927840490828922958),(1555,1974501),(1556,1008905284121591904),(1559,14942272563556993163270),(1560,1035926881885814886),(1561,9150620988537844391975),(1562,15101264029),(1565,16711983320),(1566,11142869348493644128270),(1568,7158165463547868733606),(1569,132502896590993),(1570,136905372786893),(1571,12618550336945597931607),(1572,112443752355270242096021554),(1575,136347495292971),(1576,131948911910955),(1577,1950117465745121307),(1578,10847144907794660253719),(1579,1080947480969617441),(1580,10537345171),(1581,411078048925814595148352666896638757109794),(1585,8523413693231168536719),(1586,10537279627),(1587,503637843795665278203456558679590902759458),(1588,1121530462734844057),(1589,98967590600794),(1595,9150593986187239162008),(1597,1040450275608486038),(1598,1843357),(1601,10884029392041627942946),(1604,13624287371),(1605,12282110087),(1610,10537320587),(1611,9150512881256066572303),(1613,1040438178900009098),(1614,8264848490437457002592),(1615,1117016417008943256),(1617,132506252230832),(1618,126454307012635),(1619,74962256293718160435437736),(1621,1035907086716551247),(1622,79172421369935),(1624,74962293182696660443398294),(1625,9150666047630171045977),(1627,14429904953),(1628,1040455772025577647),(1631,15827824379233628250182),(1632,788210208736026657),(1633,12765664862997775466522),(1635,116010759012502),(1636,113811735650449),(1638,113809789468817)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2400952 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ec411588d507a9 0x3d41a987bd09ca 0x16605586df143e 0xcc28982e90e59) (w 0x16460580f7160a 0x3d42f482c70042 0xff436f8a1f087a 0x136c4a484510002)) (q (w 0x1152010c0ab009a 0xff421e80ed1396 0x1b7c50f80210156 0x1484000804d08a2) (w 0xe27d800316fa 0x46c22a828512d5 0x863ed88330efa 0x12b4019c3eb0bf5))) (q (q (w 0x5e45148af30a46 0x1ef402cc53b0c8a 0x21244148021019f 0x1df441987db0e5a) (w 0x11ec24184510002 0x28b408240218006 0x2e1209ec53b0c8a 0x89c3db419b8ad2)) (q (w 0x20ac59c82e50072 0x2dd41e1815a8373 0x6e4614829f0542 0xd4409e8aab0336) (w 0xb1c3e98827105a 0x86a0adc53b0c3e 0x27c442741b982f2 0x15645dd803909be)))) (q (q (q (w 0x91c18284ab0b9a 0x6e44e9840d096a 0x13744c9802102b6 0x11fc22880010156) (w 0xb1c23a847b0906 0x8600185b516fa 0x1dd20adc1b91851 0x246464e41d39232)) (q (w 0x293c06081b903af 0x120c0f5c001145a 0x33c42441ed88f6 0x1df441987db0e5a) (w 0x1d2c39f8058819f 0x229c38987370e7a 0x2d2c12140598962 0x2bcc1668247134e))) (q (q (w 0x1bca10dc4db0bd2 0x86e527821b0426 0xcf429186d11891 0x213c3f1873109e6) (w 0x86c1f883ed1076 0x136c4a480ab04f2 0x12b41d8853b0c8a 0x86e0008451096a)) (q (w 0x58c3d8811914bd 0x1f0434e83e102ca 0x12d406780590436 0x8a067c4510002) (w 0x1e6c39387b704f2 0x20b43b988250d5a 0x136c4a480ab019e 0x7b45e5853b0c8a))))) (q (q (q (q (w 0x120c23d85a30042 0x2a2c01c40218006 0x1e6c26f813d1652 0xa2011c1eb105a) (w 0x1c40cd8a8b04d6 0x425a898100b2 0xd4416181eb0046 0x2df42d889f706ea)) (q (w 0x14944a285090a82 0x11d401089330a42 0xc23f848308f6 0x1ad2001c4fb08a2) (w 0x2eac31a402184f2 0x124a011cc65175e 0x4dc2f540298986 0x33e47087b680b3))) (q (q (w 0x114425a84b10f69 0x33c09ec73d02e6 0x1d640b9840c819f 0x26ec56284770f6e) (w 0x1cf418587af0f76 0xd1463b40cf819e 0x6c52380588337 0x33c09e87b70f6a)) (q (w 0x295c2f540cf8e7a 0x7ae01380e0827b 0x274a0f6cc7d019d 0x169c32983091402) (w 0x2b62c88593015a 0x1f0210dc56f0b99 0x7b43db83e10afe 0x131c0b5873c844f)))) (q (q (q (w 0x8fe38d81790f6e 0x1eec0b988e30f6d 0x9ae11f82518f5e 0x1cf4263817b0f6d) (w 0x23c0a7429f84d6 0x1945d5414f82ba 0x192a032c15f015e 0x53c1da80650116)) (q (w 0x1eec3d78aab007a 0x9ac39e829f0df6 0x94439e403d847e 0x5e451340658046) (w 0x196032871b007a 0x1bec01e817b144d 0x7b4276403d80ca 0x16040f3842c80cb))) (q (q (w 0xbe01782fc829f 0x97401c808309ad 0x3b40e4423f848e 0x67c177812d04a3) (w 0x1522096c1990556 0x189450f86d901c2 0x2e3c1c98c150c5a 0x4b6155801b025a)) (q (w 0x4cc34385eb10f9 0x26e42e681510956 0x15fc13282210446 0x4b20a8c01b0aca) (w 0x9440b0412d89da 0x8844dc85cd029a 0xd1c2d0857f04ca 0x15fa128c565033e)))))) (q (q (q (q (q (w 0xa7e4dc826b84ca 0x67c2d082a1970a 0x28743ab42af8aca 0x10cc13c84048577) (w 0x2e1415d84d50392 0x4b412882af0856 0x13b4155801b0aca 0x13b42b282a0825b)) (q (w 0x1fe2128c12d0b1e 0x206c4968b6b09a6 0x1e426b89a3108e 0x1734255814d02c6) (w 0x97411089b90072 0x10a40a8824704ca 0x4b42c782510afe 0xaac00d856509da))) (q (q (w 0xe3c45e85cc825b 0x26442b28b850622 0xe3c45e414d833e 0x684212802906a2) (w 0x67c0968991076e 0x5bc4ca40298aca 0xc442bb87410072 0x4b63f08017060a)) (q (w 0x173425584d3081d 0x16841fe8279025a 0xa41a187cf0fc2 0x1594155801b033e) (w 0x4b60b783008053 0x1732014c0290155 0x5ac2c7815193c2 0x11f4081833f09aa)))) (q (q (q (w 0x2d1c3f6879f08a2 0xa461085650342 0x132454c8aaa8443 0x9442cf85cc84a3) (w 0x99411189b9029a 0x2fe42b281a1033e 0x6e4085891484a3 0x88412887cf0fa6)) (q (w 0x652014c0291842 0x886014898714b2 0x8a403782cf0575 0x15941328793040e) (w 0xa44b9800f130e 0x24ec34f815480df 0x1bc4dc80df027e 0x261c4b982c70342))) (q (q (w 0x5ec46f406f8052 0xa4155890301bf 0x25cc0378221175e 0x19c06f406f8052) (w 0x1bc0838101032a 0xa4481898712e6 0x25cc4c388e30556 0xa661080290342)) (q (w 0x9e418f857700fd 0xe429d85ef0156 0xc4418289b91886 0x5ac38f4067843a) (w 0x23140ec806f8e82 0x684188806700ff 0x159414f40678052 0x5ec135830081bf))))) (q (q (q (q (w 0x5562b2800d0fa6 0x15941bd85430c8d 0x8865988038843b 0x4cc0a086b5032a) (w 0x15fa114cadd02ae 0x159444182290446 0x2aa400d4223843a 0x163c20283f307fa)) (q (w 0x2aac24485430b72 0x90413c82230996 0x2ac0d082ab02f2 0x19c0aa821d10fa) (w 0xb52114c02901be 0x8fc4148405140e 0x2c2dc858f16da 0x132c55584890a86))) (q (q (w 0x205406082790446 0x55410e82290e0a 0x2ac0d082ab01be 0x19e014856500ce) (w 0xa40338c7d00fd 0x86c27340298342 0x19e1888565098e 0x18aa03fc5650435)) (q (w 0x37e0cc8b6f04ba 0x6c01c89ab1599 0x25241ab825d0a4e 0x2c9c2bf857b0d36) (w 0x2c1e380df09b6 0x163c2cd84fb00fe 0x159405582ab0b9a 0x189c01c407f8622)))) (q (q (q (w 0xb1c3eb87e10fba 0x15fc2de8aab04ba 0x6842b685c5164e 0x2ac30d84b90b46) (w 0x1fc255800b0aca 0x55625a87d281bf 0x136c25a866d051d 0x55456284890036)) (q (w 0x12ac26580df08a2 0x684155806700fe 0x131c0aa40678052 0x5344c885cd0956) (w 0xa42b2819f08a2 0x2ea203fc0670622 0x24cc0e683fd09a6 0x5c3e787e10632))) (q (q (w 0xaac00683330026 0x5362148a1a81bf 0x68425580df1555 0x159427d814d00fe) (w 0x1344554897281bf 0x163c01482ac829b 0x159418880df0b9a 0x112c076814c82ab)) (q (w 0x6c1fe8404829b 0x5544118279029a 0x17342c785a10842 0x15940cf82ab01be) (w 0x1fe03f80670622 0x297406fca4d1099 0x14ec322861f0d86 0x2b9c5fc8039048e))))))) (q (q (q (q (q (q (w 0x19c01482ab00fe 0x133441140298156 0x1fe371874280cf 0x4dc320830b0ec9) (w 0x14ea0a6c81d0ea2 0x97401c802118a6 0x5560558bf9048e 0x1d4409b830b063d)) (q (w 0x5540558029103a 0x1a9c13b8c488053 0xb2c30485e70da2 0x24e440a41558592) (w 0x1d5c09b8822833f 0xacc62a82b0843b 0x2fbc070894e8447 0x5e45f74229943e))) (q (q (w 0x232c55e87f2847f 0x129425181330272 0x1dcc50f86810882 0xff406086df104a) (w 0x11742308457102a 0x131c255804d0482 0x944013823e84a3 0x25c211fc4c70482)) (q (w 0x30450687f309a6 0x3b40bc881507fa 0x12ac0268241047e 0xfa45db423f898e) (w 0x94452781d284a3 0x74e0bc82cd04f2 0x3040e989db0079 0x74e263823f0482)))) (q (q (q (w 0x128c38a839d0e41 0x3ec07b85010b22 0x16bc26a868101f2 0x8fe1fe86df03d6) (w 0x2bc58c805302bd 0x25411f415f80ee 0x327c1be82ab02be 0x57e27684510b46)) (q (w 0x8fe395816b0e99 0x1d6415d839102bd 0x28b403784ed177a 0xaac026823f0b9e) (w 0x94609985ea82bf 0x4f60458a6f0279 0x26d203bcbdd00ed 0x4f40b5871704a2))) (q (q (w 0xf464580770116 0x13b41c8804d02be 0x13b44dd85cf145a 0x130c11f84bf1222) (w 0x74c255806f145a 0x27d40b78b9c80ef 0x28441fb84ba827b 0x1eb43dc87bd136e)) (q (w 0xf743e084fb0782 0x51422883c707c2 0xec40f687b7019e 0x1ebc562801b0912) (w 0xb1c51e415f8f76 0xddc53583270f4e 0x186c29c84fb048e 0xf428e863d1412))))) (q (q (q (q (w 0x4451878a83a7 0x1eec562801b03a6 0x19b40af87b10f5e 0x7b43db84b509b6) (w 0x8020e9c03d08a2 0x106c2b942518f76 0x74c128426587ee 0xf425a815f0f62)) (q (w 0x19b40f687b708a2 0xff41b2415f89b6 0x7740ef89d283a7 0x143c01e83e10a66) (w 0x8e404b85c683bf 0x251448e83bb0f2a 0x1ec40e9801b1136 0x26740dd42518a1e))) (q (q (w 0x1f143c885af05b6 0x15fc52a824704c6 0x77c3e086fb0ac6 0x1a9412883e107c6) (w 0x80c32886230c22 0x13ec3d687b9095a 0xec426d866d0a1e 0x11440f687b7096a)) (q (w 0x6ee29d861f007a 0x7dc13d81390605 0x19442fb819101fa 0x941bf87bf0406) (w 0x11dc00d81eb01ea 0x1d6416e82db05ae 0x1ebc3d6875d0f72 0x19b425784ad0f76)))) (q (q (q (w 0x1f1408788db09b6 0x7b43db84b502be 0x77e3da803d08a2 0x16bc26a83870159) (w 0x1eb43ae87b903be 0x12d40af87c5095e 0xf422881ed0f6e 0xa4c2cc40ad8f6a)) (q (w 0x9ec09c858b0aea 0x242c36985f701fa 0x12b4012837f0ca2 0x12d40f583fd01ea) (w 0x1ed426d89490cda 0x124c24a85a30242 0x1eb43dc84510036 0xd140f687b7007a))) (q (q (w 0x9605683a90696 0x7b40cd8023019d 0x6ec3bd4023815a 0x1bec1f883ed0f82) (w 0x7b43db87bb0046 0x2f2011c0ad068a 0xfb425689490936 0x28d425a84db090a)) (q (w 0x1efc01e87ad0f72 0x2f43ca8678817b 0xea43c884fb133a 0x99c11340bd8b46) (w 0x158c10d830f0f4e 0x1ebc1f087c106f6 0x132c1a281ed0f6e 0x1e9a09cc0ad019e)))))) (q (q (q (q (q (w 0x158c10d8697061e 0x132c1a287af06f6 0x6ec51a848482bf 0x2b41ca87bf133a) (w 0x2674387419b8f22 0xf143de85590f7e 0x1f041f5819b1136 0x1c409c87b102be)) (q (w 0x8c22880bd0df6 0x33c26580250f6a 0x7b43db80ad0f22 0x1bc2012c66f0047) (w 0x33c01282d9149e 0xed40b340258046 0x2cc439d8bab00e3 0x33c012849505b2))) (q (q (w 0xd2c1a281ed0f6e 0x8e011822b015a 0x26404f8cc10ee9 0x1c942588058804b) (w 0x3052056c7130e4e 0x252426d40bd81ee 0x640bd8774819f 0x57e1848c668273)) (q (w 0x1c120cdcb930fe5 0xb742e841bb8d5e 0x7b633482f283bf 0x266c52282a31505) (w 0x10b210dc26104ba 0xb3c191422786e2 0x99e1a086de84a3 0xc82135c7ef0c7d)))) (q (q (q (w 0xf9437e42778536 0x172c5888812851f 0x2062090c12111ca 0x32dc1de429383d6) (w 0x27d404789cc853f 0x8fc0ba8165179a 0xd24149840d01da 0x6743ec834f069a)) (q (w 0x1db439581a10346 0x27440ce81a30342 0xb1c61d84510a1a 0xc2c0a8423f927e) (w 0x142c2868349060a 0x54411f884082a3 0x2cd40a08120847f 0x5145e68c35092e))) (q (q (w 0x4863ec834f0692 0xc4c02c84ab0b99 0x142c28681210e9a 0x684420876d1032) (w 0x16611f81a3033a 0xd62090c29b053d 0x1d341638bcd04be 0x1c1c12c85e504ee)) (q (w 0x1f64090803917b2 0x9da090c11b02a2 0x48441e857d196e 0x137202cc05902a2) (w 0x24fc5c041218cbe 0x6840ce81a3058e 0xc7c54b8c14847f 0x14ec317823f02a2))))) (q (q (q (q (w 0x16642080590f76 0x1caa0a8c47d1551 0x4cc0bc87bb166a 0x15dc365840704f2) (w 0x8fe01c8059104e 0x366167845b01b1 0x27408ec11d12b5 0x142428388bf04ef)) (q (w 0xa4e6138059104e 0x5ec0ad88ad13e9 0x209c0d081a3033a 0xd4c602415b80b2) (w 0x30ec47c8b07108a 0x12d41f084510fee 0x164413834f02b6 0x309c41e84db0d36))) (q (q (w 0x128c5c887f6853f 0xa7c3b683fd09a6 0x674087867b0956 0x27214fc1a10346) (w 0x141c45f87390146 0x309c02c88270a12 0xc7c09988ce8147 0x173418280a30f76)) (q (w 0x14342858839053e 0x309c00080ab085e 0x20f402c88271656 0xa4c5c04059984e) (w 0x56c19182c7127e 0x173418280591012 0x143428e863d053e 0x6840d1819d0a16)))) (q (q (q (w 0x309c41c80010156 0x30bc20085da80b3 0x17840c883a10bba 0x30c427981ab090a) (w 0x22dc29084ab003e 0xc2430f81a70b9a 0x14ec2c18305060e 0xe412781fb047e)) (q (w 0x2ac000883900b2 0x142427e850d0a0e 0x6743ea87770a16 0x309c41e81a10346) (w 0x3444d784ec80b3 0x46c02640a393c6 0x67604d8a5082b7 0x620d0c2c7057d))) (q (q (w 0xc9c17982470166 0xf3421d86730c8a 0xfcc0768353071a 0x18fc01c81930212) (w 0x6840bc815b08ba 0x19ac60d833715de 0x620d1c0d1022e 0xe40d18ad904d2)) (q (w 0xcdc57781a10c7e 0x34408b866b1836 0x640f6843a8347 0xf4c1e7809506a6) (w 0xe41f980ed0346 0x5e40ad845d0c7e 0x306c19b8aef0342 0x67406881170cd6)))))))) (q (q (q (q (q (q (q (w 0xfcc07682668347 0xf541a9815b03db 0xf1c08b81a311da 0x47a0adc0a301a2) (w 0x56c068811f805a 0x16c2e880188347 0x29c41ea8ad90072 0x47c0688119088e)) (q (w 0x1c5a00cc15b01a2 0x111c45d875f059a 0x1d640d181190886 0x56c0688019058e) (w 0xe40d886f68033 0x306431f875f0cce 0xcdc076868d10e2 0x110c08c815b01a2))) (q (q (w 0x1d64068840a80b7 0x3b415a81a3858e 0x2acc267872c847f 0x137a11fc23f0362) (w 0x17a411f87c10346 0x68e28e863d09b6 0x56c0d189970071 0x43402d809b0232)) (q (w 0x16c0308443066e 0xd2c20440198032 0x34400c811e80b7 0x23cc1d3401982b6) (w 0x34400c810b00b6 0x16e1a982668033 0xd4c22384410035 0x7b2030c3f301da)))) (q (q (q (w 0x56c223801b06a6 0xb4200cc019079e 0x7e40ed826706c2 0x175c26b801b0416) (w 0xf5456c807902ee 0x17a403082b5056e 0x6c436f84db143e 0x6401e83f301da)) (q (w 0x18ec051877502b6 0x34431f80390caa 0x3b402d81cc8033 0x199c4a5801b07e6) (w 0x3440c6863f0032 0x660ce802d02b6 0x238a016c0591691 0x16425f405b80b2))) (q (q (w 0x28e02c847680c3 0x2272068c0591375 0x1644df411f80b2 0x5602c801482b7) (w 0x2b12008c0590021 0x1640ec417780b2 0x76602c84888347 0x2cca0f6c0591555)) (q (w 0x1644d0423f80b2 0xa4e02c86e084cf 0x80214fc05917f9 0x1644e7420180b2) (w 0xab602c87988543 0xdca0d2c0590349 0x16433842af80b2 0xace02c8a828563))))) (q (q (q (q (w 0x2d1a15fc0590981 0x1641c142d180b2 0x96e02c825a85ab 0xbaa02cc0590435) (w 0x7ec242421b81ee 0xbae198832d0072 0x226c2bf83bb0145 0x6463d40a3821a)) (q (w 0xcc44c4401994a6 0xf2a086c0cf065e 0x11ec00c41218242 0xc3e067858c85df) (w 0x434055431184da 0xcac0138438821b 0xb542734027865e 0x224401b8aec85ab))) (q (q (w 0x50409f84550c76 0x58408687ad0236 0xc4e08687ad0236 0xc6618980270f91) (w 0x1c7408483110a5d 0xc6422d845d0fd6 0x4343d6832f0662 0x1f4405583130f92)) (q (w 0xcbc198830e8623 0xc4e136830f8156 0x1fac38e81090a5e 0x1eb4013845b08ba) (w 0xb1c3714027821a 0x1f2408d83130582 0xc4439f8173004e 0x9e3e8810d0f5a)))) (q (q (q (w 0x1f22175c2eb0fbd 0x21942d2843905a2 0x15cc26d8a1f0d36 0xcc4194832b0dbe) (w 0x1f6c0558027065e 0xa4c4de43118fd6 0x303c15480b905ea 0x163c13685cd11fe)) (q (w 0x1d6c06785870b1a 0x2a9c0798061194e 0xca418881c709f6 0x9c055832f0662) (w 0x2e608687ad05d6 0x2c84030800309cd 0x9c19484fb154e 0xbac08687ad038e))) (q (q (w 0x11ec2f840cf8172 0x149c16285b901da 0x1a6c28d8865034e 0x136c50f826d0b1e) (w 0x1f6c36f830f0ae6 0xcbc198832b019e 0x1eb405c80270156 0x163c55f4027821a)) (q (w 0x2e620284d103d6 0x165a019c0270065 0x33e10b824f0496 0xbb412482870bcd) (w 0x2bcc0e784d1081a 0x4360138179059a 0xbca143c16b0c81 0x18f42ec42a982ea)))))) (q (q (q (q (q (w 0x2142ee42eb8a3a 0x179a042c027010e 0x20ec01381cf05da 0x20b462b87310f0a) (w 0xbce26c8309060e 0xf2c254828b0ce9 0xa2e013839d08e2 0x5fc0c28b030ef9)) (q (w 0xc3e013892a830b 0xc4600c848306cd 0x1b72189c8ab0819 0x1d5445b43198456) (w 0x213a194c84f0643 0x99c42b432b89e6 0xcbe3748640865b 0xcc64d685ff0429))) (q (q (w 0xb04163813f0625 0x3144031434181a6 0x5bc3868bd90072 0x1d4c16281a70682) (w 0x2434099813f01a6 0x13ac41642c58202 0x243409f84ab114e 0xd1600b805a8683)) (q (w 0x1d4c0b88a0d0e19 0xfb41d14171905a 0x129c25a804f03f6 0xe42af85d70bb6) (w 0x231c3868079014a 0x21241e3883b141a 0xd043a98133103e 0x4fc1a28171105a)))) (q (q (q (w 0x203c4868a2f0202 0x2aa0b8c2c50f82 0x4cc40f81710bd6 0xc4a0b8c341121a) (w 0x2bc4492851d0662 0xd1441681711156 0x4cc09f87530682 0x9c41d8785121a)) (q (w 0x229c0b6841e82e3 0xaa616682a882db 0x1c340b482cd065d 0xfcc27841698f82) (w 0x20b2162c0b51296 0x215c527816d0346 0x2c1415b812505a6 0x2401c82c51566))) (q (q (w 0x9e40b88731002e 0x14ec317851d0d12 0x4963e0810f0d8a 0x2a2409986eb132d) (w 0x1f040928905014a 0xb1c13441258012 0x2d453d80d70e1a 0x4943f78039122e)) (q (w 0x49605581710e62 0xa1c0b6ca6d0ae9 0x18f43a988ab026e 0x1cc45e682698a3a) (w 0xa1a162c81f02e2 0x5a4055432f859a 0x203c3a98275141a 0x5c439882c5024a))))) (q (q (q (q (w 0x91c459412592aa 0x1b0415483270072 0xad40d388cb0e1a 0x3b40b88731059a) (w 0x18bc28e863d019a 0x49408887c10a76 0xdac10c8560824b 0x194409d80c50d6e)) (q (w 0xd54187884f18a2 0xe643e583d907ea 0x1cc441d8785105a 0x264c36f8a1f0ffa) (w 0x4ee013880f09ba 0x86c1a98a671351 0x118c16983a508d6 0xe409d826710ae))) (q (q (w 0x1cc405b801710f6 0x147436c813f024a 0x1b7c50f853b0c5e 0x5c4527880f103e) (w 0x183427b8bf48277 0xf6c187890b03fe 0x18a41aa83f5109e 0x1e14070843f087a)) (q (w 0x1b7c50f87fd1076 0x9c40f84dd1326 0x384231832c81c3 0x9d409d870d16ca) (w 0x2dc00b8a4f101e 0x4943fe81710e62 0x2f343e040e18556 0x44413440e181c2)))) (q (q (q (w 0x207c07081710e62 0x147431e832e824b 0x3843a981710e62 0x13aa070c1250f82) (w 0x9c22f41258562 0x5a601385e28277 0xcf20b8c0270975 0x9c32841ff804e)) (q (w 0x9a601386528437 0x177213ac0270c15 0x9c00242a9804e 0xac6013833a800b) (w 0x11a162c02712c1 0x9c6174047804e 0xcb60138480861f 0x1862142c0270509))) (q (q (w 0x9c2b5432f804e 0xcee01384b28663 0xd7a10ac0270429 0x9c0e7433d804e) (w 0xd06013836c839f 0x6e2013c0270405 0x2b7c00c41b989b2 0xd1613d86b48407)) (q (w 0x7421a3c20f0ead 0x96446f41998332 0x14ec32284070646 0x49c349893483a3) (w 0x93404182328647 0x2ec444684dc8693 0xd3e02c8a08869b 0x2ab203bc07709d5))))))) (q (q (q (q (q (q (w 0x9c414a4351873e 0xc1c16b859501ba 0x184c00282750c0a 0x2cc434640dd836e) (w 0x13439888c90282 0xaa405b80f901de 0x20ec45583070bc2 0x12c17f40ef8f0a)) (q (w 0x25240aa404b85fa 0x274c2798309111a 0x297420384dd09b6 0x6de3c2883b109e) (w 0x18fa138c2a90bc1 0x22c413542759362 0xc5c17e426b920e 0x14ec2f485ef182a))) (q (q (w 0xada14ac27909b6 0x136c09985e912ca 0x69c13c81f10c3a 0x62419985250476) (w 0x63415581cd031a 0x81a11dc1890666 0x63411d87af1972 0x8ee05581890666)) (q (w 0x149403c81a7046d 0xbfe65c803907ae 0x6221aaca9301d5 0x6645184357881e) (w 0xd544684199840a 0x1b7c50f8079169e 0x1d7c3bf861c86ab 0xd5c0f880ab06aa)))) (q (q (q (w 0x1dc403c823b0cce 0x4861ad812086ab 0x257c090839b0fc1 0xd5c0c4877106aa) (w 0x2d2a1aac23b0cce 0x81c1aa819907c6 0x1a42103c23b06ae 0x1f4c2e4823b98fa)) (q (w 0x7c40c48771040e 0x81e13c87c08313 0x2bfa1aac0170311 0x19641344297852e) (w 0x9f613e803886af 0x3a20ebca4f03ad 0x7ba074c473053e 0x4be097844d0056))) (q (q (w 0x16ba0f7c3211055 0x2b6c227429f928e 0xc40b24321889a 0x79c15640318232) (w 0x2ae208cc243048a 0x1b7c33083cb0736 0x254569844f06a6 0x28b408589b900f2)) (q (w 0x59451c814301aa 0x20aa0f3ca2d0216 0x79c3a4830b0d96 0x26e45ec80390266) (w 0x42c0b08a2d0216 0x22c0b241e7945a 0x28b44dc810b03ce 0x2aa121c1d703cf))))) (q (q (q (q (w 0x9435d80390042 0x5840b28a4f0266 0x79c4ed803d0062 0x42c0dc8aea855b) (w 0x79c6328243055a 0x2c40f480408373 0x293c09c4041815e 0x3040858c950062)) (q (w 0x23da057c1e70372 0x1bf448a815102ea 0xc421783370026 0x50403680e882a3) (w 0x11f407282f108fa 0xc42628a4f09de 0x13b423e85ce80db 0x3a403682a081d3))) (q (q (w 0xe2036c0af02a2 0x5c16840e99886 0x5440b5823a82a3 0x2bc54681030062) (w 0x344034804082a3 0xc454684ed08f2 0x1b40a8808b0026 0xc5c0e44031815e)) (q (w 0x25c01c4041863e 0x1b6131803880d3 0x1a3a04bc10d0ee1 0x3b460c81b1059a) (w 0x252c01c81650cce 0x6343af863f012a 0x25c60c40af9232 0x5f432a816501da)))) (q (q (q (w 0x6f42eb4097949e 0x1e404b40d18cce 0x346527876901a2 0x1d7c05780970ed1) (w 0x24646328a4f13b6 0x1dc41cd86ba812f 0x7341a983cb149e 0x25c03c86df0cc2)) (q (w 0x6343af803901a2 0x293c63280af0ed2 0x8f204bc9db1232 0x3b431782b5048e) (w 0x59429d82cd15e6 0x25c45680930426 0x75c632875f0312 0x25e4ed8919149e))) (q (q (w 0x16fc460876b0f35 0x4044ec40af858e 0x4fc35d40d182c2 0x1d445d780d10282) (w 0x13644b8888302e6 0x43610f857e81a3 0xe209fc1db17d1 0x13943de415184ba)) (q (w 0x305a0bec7b10f6a 0x1d6426841898612 0x74c31180268373 0x12d450f80f506fe) (w 0x7ac38041bd8dbe 0x136c07b866d0393 0x91c4e941cd82fa 0x4c618a813083a7)))))) (q (q (q (q (q (w 0x2d520ebc0f3194d 0x81c4ae41e789ca 0x2bfa0f4c10f0d8a 0xcb43e242078232) (w 0x2002109c7bd0f72 0x88a10fc3e10cb6 0x22bc11a42239906 0x16a44214237846e)) (q (w 0x71c14b8206847b 0x90e16e8286840f 0x298a12ec3b90f15 0x1e2c27383bb08a2) (w 0x13212ec25d079e 0xa86228845b0032 0xab62808503090d 0x88a0ebc1d70071))) (q (q (w 0xad6184830704ae 0x215a178ccb90071 0x331a10fc65b043e 0xad4128432d888e) (w 0xcde0fb82fc856b 0x9f612382c704f9 0x1e121afc5350b5d 0xde21b2c17f0462)) (q (w 0xdb657d805f01aa 0x35c0d382c70645 0x47457d8379198e 0xb3c55882b48647) (w 0x1df43de827914ba 0x147431e88491066 0x312215ac4db0bd2 0x179c35c86d50c9e)))) (q (q (q (w 0x136c4a483070612 0x7dc10b855286e7 0x7740ea834c83ef 0x13cc20689d306e6) (w 0x1d3c149872c83bb 0x8640a942178fba 0xb5c16d831516d2 0x4ec2c7889482a7)) (q (w 0x131c2ac855b0b9a 0x83c5b4804d0322 0x40c39487150e5a 0x137a09dc72f0e62) (w 0xc4a1a6c3bf02a6 0x208a1bac73105ba 0x1a121bbc84d01d6 0x266a0ffc4bd03fe))) (q (q (w 0xf04504834f129a 0x2b2c315434f8c36 0x282456082b304c6 0x22fa131c5390c36) (w 0x4642d6437b89f6 0x39c0e384fb18c6 0xb2c12b832681cf 0x95e1718bd68233)) (q (w 0xd3a0d2c61b0349 0x1492171c4fb04c6 0xb9427c4327865a 0xcb647e85b885cb) (w 0x1e9a131c4fb04c5 0x10b41748b6f0aca 0x8c1b8899b00b2 0x7dc0aa40598a72))))) (q (q (q (q (w 0xdc60db84f303ba 0x12621bfc9631001 0x2d448a841d0146 0x47a051c0191282) (w 0x47e19c833f0666 0xe0e45b80d103dd 0x17ca068c0d11055 0x302a002c089000a)) (q (w 0x1872152c0fb054a 0x9d457a438d83f2 0x9d646780a50fde 0x15542c785590b99) (w 0x12ac24e849f080a 0x1dc21c7c10f0d52 0xc3c341439198b2 0x227c13a43939816))) (q (q (w 0x17413a4399919e 0x1a8a02ec8cf1486 0x1284181427598b2 0x14ec2f782730f1e) (w 0xb14187834484e7 0x15741d082730322 0x1ee451a870f0aae 0x6ac08786a90eba)) (q (w 0x1a82181c7bd0366 0x35457d43458e46 0xfac32b439d82c2 0x13cc29484af095a) (w 0x1fd43f887fd1002 0xe7e26d869b0ff2 0x208c39282d30179 0x114400c886c817b)))) (q (q (q (w 0x186c15942d3971e 0xe9603084ea8747 0x1f1a1d3cb410e21 0x91c651428f851e) (w 0xede0c687a08753 0xe20e2c1c50071 0x8ac053409f813e 0x9861308038814f)) (q (w 0xe2122c2450071 0x26401c41c7838e 0x24e04980388133 0xe211cc2390071) (w 0x8ac4d240a5814a 0xeee57c80388773 0x2c4a1e0cb010071 0x2b9c01c43c38456))) (q (q (w 0x8fe11f8038878b 0xe21e5cb4b0071 0xd6401c43cd920a 0xf3e494803886b3) (w 0xe21ebcbd90071 0x22fc01c43d997e6 0xfd6609803887d3 0x28ca200cc410071)) (q (w 0x2ce401c44038456 0x10461158bc68813 0x222220dc22b122d 0x244c01c441d8456) (w 0x108e1158a188843 0xe20f0c22b03c1 0x24401c41bf837e 0x109657080388123))))))))) (q (q (q (q (q (q (q (q (w 0x452214c87b0071 0x185c01c41158456 0x10b647f80388857 0xe2218c8ad0071) (w 0x8ac42d443394d6 0x8ae11586b2886b 0xe221cca430071 0x1e4c01c443b951e)) (q (w 0x110e54880388883 0xe2222c9eb0071 0x190c01c42d985b2 0x44e0898038888f) (w 0xe212dc25b0071 0x97c01c44498dae 0x96012803884bf 0xe2077c0ef0071))) (q (q (w 0xa5c01c41998332 0x9ae1358038852f 0xe213bc2770071 0xdec01c445f8cde) (w 0xd161a2803886f7 0xe2172c2e50071 0xc8c01c40e781ce 0xe661cc80388647)) (q (w 0xe2103c2070071 0x47401c405d80ba 0xe602c8038823b 0x166006801306a9) (w 0x23a21aac0310099 0x199a015c0b30056 0xff405c40b398b2 0x5a4099838c8173)))) (q (q (q (w 0x5a607680f902c2 0x114422e80190035 0x119e0498afc871b 0xf02234c3d715f9) (w 0x31644dc446f804a 0x4cc076804088e3 0x13ac036820c88e7 0xa0e0d88282841b)) (q (w 0xaea23acc7d0ead 0x2aec47e42bb98fa 0x11a23bc5bf0b7a 0xadc192818101f6) (w 0xbdc023c1b11142 0x11c3be8c6688f3 0x137c14682790612 0x18f412783bf0232))) (q (q (w 0x14ec317861f0a3a 0x1622023c4db1292 0x2c1223fc50509fe 0x6a463344818362) (w 0x9e41848b05060e 0xef61de84810efa 0xaa2240c47b08ed 0x135c19282b7003a)) (q (w 0x7cc63385e10362 0xb2402582fd0302 0x93c1de83170596 0x7613c847f06aa) (w 0x146420285270b81 0x1134225835307e6 0x14ec31782b701da 0x7ce24184db0d36))))) (q (q (q (q (w 0x4cc66644058036 0xa341658478889b 0x187c20389d31142 0x179a23cc53b0c5e) (w 0x148c5828309035a 0x18f40e782cd0dda 0x11fc29d862f0a3a 0x6b613c84db1292)) (q (w 0x2e2059c2210165 0x9644e941cf952e 0x25c57e44898e0a 0x7540bf82228923) (w 0x274c5828309060e 0x11fc29d862f081a 0x75613c84db1292 0x10a458c80cd0285))) (q (q (w 0x88e01885cf07ae 0x9d616c822104e9 0x124e4dc84411459 0xcba24ac9f30e8d) (w 0x15d430e831b045e 0x11fc0bf81610266 0x252407680f9160a 0x14ec26d84d10c5e)) (q (w 0xada197c27906aa 0xd7a24cc0fb035e 0x1e146598249060e 0xb3c26f8a5d081a) (w 0x32cc1c385ae86bf 0xd7e16784df06be 0x15d21c3c24f090d 0xb240af44878266)))) (q (q (q (w 0x57e26f83bf0232 0x266c02a82e90565 0x6620ecc38b03b2 0xf3401a85370776) (w 0x7c41ea861d0266 0xd615580a50872 0x6a0ccc6371055 0x213210fc345043e)) (q (w 0xc1c13842b5856a 0x5fc0da80bf04a6 0x2c1460a89d3081a 0x9e423f853b0c5e) (w 0x18f408c84db1292 0xf841cf40bf8a3a 0x94c06c886084a7 0xf740fb888a81b3))) (q (q (w 0x6dc3fe85310b26 0x87c1d680d910ae 0x1aa434d851d0d12 0x16242c68413021e) (w 0x252415582b509e6 0x2fa06cc27909b6 0x240c41687f306a2 0xad4279858d01b2)) (q (w 0x136c4a482ab0332 0x36613c810f0d52 0xb641108c590d75 0x6b4142872f0ea2) (w 0x213c3fd8847103a 0x9e423f882b0f02 0x1d0a0ccc4db1292 0x1d9c3f882850922)))))) (q (q (q (q (q (w 0x136c4a4847f0d56 0x21220d6c27907c2 0x1aa434d878506e2 0x252413c847f021e) (w 0x1e6c196421f89b6 0x6c1f9858f017e 0x18e42c6858906a2 0x20a43f988150d5a)) (q (w 0x168c0cc821f035a 0x2524155803501b2 0x9e408786a909b6 0x5942398162806b) (w 0xd402e846701b3 0xcac42440358556 0x176155805c8333 0xcb20d6c259080d))) (q (q (w 0x31f40a6425388f6 0xb1c0a6428592da 0x53623d8477186a 0xa2c274837d00c1) (w 0x3e407d8451082e 0xff44d584e501ee 0x53400d835b01d6 0x211c40e82850b46)) (q (w 0xaac3c087e10ff6 0x1b7c3408a1f0cc2 0x252413c847f09b2 0xd441b140f789b6) (w 0x49c05f81b50702 0x312416780c3146e 0x178430486230da2 0x11fc08786a90d36)))) (q (q (q (w 0x163428e863d0232 0x9e426d894909e6 0x1d9a093c309060e 0x5360c0876f07a2) (w 0x18f4128802f063d 0x9e429d85ef0a3a 0x18e440186aa805f 0x5340178127085e)) (q (w 0x252434d82ab056a 0x9e408786a909b6 0x281429388d6824f 0xd6c05f8515058e) (w 0x6c355863906a2 0x16241f9858f04a6 0x1a6c15584f30b1a 0x43c35484db1292))) (q (q (w 0x12ac26940bf84f2 0x6c24784e9125a 0xb1c16684810e5a 0x2fc0ea87f91036) (w 0x252415580f7024e 0xd402e827909b6 0x30540da80ee806b 0xb3c12888b906a2)) (q (w 0x87c0cc81f70a62 0x212442781b70ffa 0x18bc28e863d006a 0x1aa426d869b0a76) (w 0xd602e8279021e 0x24c4f483e50d91 0x1740f486ab01b2 0xd4018835504f2))))) (q (q (q (q (w 0xd626d89490556 0x11c0d882c70809 0x213c42383bd0e5e 0x18bc28e863d0556) (w 0xd44a4827908fe 0x214c2d1853b09b6 0x18f44278ab1099e 0x2c12023c0350a3a)) (q (w 0x15dc0d88a4d062a 0xc3c000405d84f2 0x4641188191035e 0xc2402e8849017f) (w 0x842bb8365060e 0x9e423f804703f6 0x18bc30f851d0c7a 0xd426d89490a76))) (q (q (w 0x211c141801c808f 0x18bc28e863d109e 0x136c4a4853b0bde 0xa5200ec047006a) (w 0x7ec077c021152e 0xd4023801d01ef 0xc2c13a8756803b 0x754167802f12e6)) (q (w 0x1a45b040358a1e 0xc4448e879b0e62 0x153c41540478032 0x4cc0de861d1986) (w 0x3b42de83cd08a2 0x302c4d580b90b1e 0xaac1e380470036 0x11fc36f868109f6)))) (q (q (q (w 0xb1c26d894904f2 0x11e28781d5059a 0x1c842188483025d 0x1c9c218870480d3) (w 0xb1c03483e507c2 0x2a1a034c1d5059a 0x1a407087310816 0x13ec1558113015e)) (q (w 0x143c0ea82cd058e 0x3b42344069808e 0x11c034801b0172 0xd413c82ab0002) (w 0x311c16a4047803a 0xbbc052801b07aa 0x296462810280d3 0x3b463483d716c5))) (q (q (w 0x6c4d580b90b1e 0x11c0008069014a 0x75416382cd006a 0x136c50f894904f2) (w 0x7428782ab0dbe 0x9423880c0808f 0xe4424a40258126 0x1a8a034c355017a)) (q (w 0x2a5408084d1059e 0xa92052c27902c2 0x330c02780f90a9e 0x1b7c340861d0082) (w 0xd541fe81831816 0x6e2020c4db1292 0x1040998a95014a 0x14ec31782ab00d2))))))) (q (q (q (q (q (q (w 0x73c020404f84f2 0x264049804f0002 0x143c13c80d9013e 0x11e0238355003a) (w 0xd92052c02501b1 0x93c36140af8302 0x93c09a40b9909e 0x26ca05ec53b0c3e)) (q (w 0x215c52e835f012e 0x8409980bd0ea6 0xaac175830b0172 0x2f628e863d0a1e) (w 0x147431e815f109d 0x136c4a4827908fe 0x44e29d861f015e 0x11fc28e863d017d))) (q (q (w 0x187c05784db1292 0xc1c01081fb0a76 0x2fe13c85770612 0x1a34071806b0021) (w 0xe3445a8a3b0e62 0x207c1c784b508a2 0x4cc27d807503da 0xbea008c0e10fca)) (q (w 0x6c40f839b071e 0x1ff41a4870d012e 0x2fc41687530022 0x842bb83050616) (w 0x2f42d1811303f6 0x14ec30f850f0556 0x4613c86df0d02 0x2fc035cc7d0ea5)))) (q (q (q (w 0xbac05c80758616 0x2e628e863d0556 0x168c08980750aed 0x7428780110172) (w 0x9c2008c279008e 0xc1c18480f90352 0x11602282950462 0x252440e83930081)) (q (w 0x22da020c35509b6 0x7ec0108577008a 0x11fc30f824f0082 0x9e424c84db1292) (w 0x1061aa853b0c5e 0x1044278c5101dd 0x187c00e850f015e 0x2ac00880470a76))) (q (q (w 0x40400981428023 0x761eb842900b6 0x1d42020c48b0749 0x173a022c70b02de) (w 0x31f4022404798fa 0x16040158ad880eb 0x69c12383848057 0x2f645c8a5d0173)) (q (w 0x2134279815503b9 0xc2405e88530f1a 0x18bc014856d005e 0x43c354869b0a76) (w 0x9e426d894908fe 0x29401ac0350022 0x13c2798074817b 0x26404980691816))))) (q (q (q (q (w 0x3643178949013e 0xd41aa853b09b6 0x278201ac0ab017a 0x230c2758061025a) (w 0xaac111801d0886 0x295c30e401d98fa 0x305458280ed045a 0x297429d862f059e)) (q (w 0x254015404f806a 0x13e02780aa8057 0x21c3cb83070681 0xc9440080850512) (w 0x210c04b801b0056 0x21341558c330f1a 0x1c441258249048e 0x1724411402b849a))) (q (q (w 0x25a401580618eae 0x214c15580df1866 0x18bc30f8035189e 0x44027853b0bde) (w 0x22dc49b8b2e8057 0x1c4412685d10692 0x1a629d861f012e 0x274c60a81690f49)) (q (w 0x6c24c878d1086 0x9e429d862f0556 0x644187882280eb 0x6c24c80750596) (w 0x84184830700d2 0x210c155802f04f2 0xd4627878d10a6 0xac027853b0c5e)))) (q (q (q (w 0xbc05540218156 0x13c01087570616 0xae19780aa8043 0x8406880f70155) (w 0xc2c23a4021806a 0x2ac0278021005e 0xbc0158034805f 0x8401782bb059e)) (q (w 0xae27d81e08043 0x274a017c33702a9 0x18bc0148b050172 0x2d3201ac0110a76) (w 0x11043a8870b04d6 0x20ac098872f135a 0x11fc29d85ef0fc2 0x4426d894904f2))) (q (q (w 0xdcc017404f859a 0x1a6c29d85ef09e6 0x9e423f810f0d52 0xbe16584db1292) (w 0x2662034c2d90165 0x1cb4034886f194a 0x17bc2d1856d005e 0xb3400880210a76)) (q (w 0x7cc17c402f806a 0x1df438a8571056e 0x13c017817f0306 0x9e401a82c7059a) (w 0x252429d862f0556 0x13e055802109b6 0x167458282c717bd 0x6fc29082b3034e)))))) (q (q (q (q (q (w 0x1d629c802909f6 0x14ec317804f0156 0x206a027c0210022 0x1e9430e8085861e) (w 0x6c40d78307045a 0x2c1420689d302fe 0x9e423f853b0c5e 0x21e02784db1292)) (q (w 0x11e415483150095 0x7cc00d80fb064a 0xadc3c0872f04de 0x187c15581b100ba) (w 0x11fc29d85ef0c5e 0xb1c26d894904f2 0x7c042404b859a 0xc540c888b70b06))) (q (q (w 0x7ec35a85770612 0xb2c02588470efa 0x9e423f80870592 0x136c4a4853b0c3e) (w 0xac055804f0042 0x8400882ab009e 0x18b465f87248057 0x5dc00d80750bda)) (q (w 0xba41578b750ac6 0x2f7c2288389058e 0xd4c159859d148a 0x13ec0f0851f0866) (w 0x15b43c380290556 0x13e00880210a72 0x6c42068c7d10dd 0x18bc0158b05006a)))) (q (q (q (w 0x11ec48d40358a76 0x101c14989d480bb 0x14ec2f781310e5e 0x136c4a4827908fe) (w 0x10dc15b4075859a 0x5fc0c1877d0ae2 0x17400d8075005e 0x18bc01580110556)) (q (w 0xb1c26d89490a76 0x1760108279006a 0x1743b0802f0fc1 0x85c1858576805f) (w 0xb34017804b108e 0xac0108279006a 0x764113402f8156 0x1e1c29c8c4502b6))) (q (q (w 0x15b4155802b005e 0x4601080110052 0x86008832f0149 0x8418b85770149) (w 0x8600880d104f2 0x44010832f0039 0x4400e80208053 0x741178c3c803b)) (q (w 0xbf40998a95056e 0xa418e8317063e 0x187c31785ef04f2 0x2ac00882ab0a76) (w 0x159a008c0ab009e 0x5d4397401d82a2 0x61c59040218e16 0x280c6614029831a))))) (q (q (q (q (w 0x136c4a486df0d02 0xae1fe810f0d52 0x75a017c2430e8d 0x34c1dc403589f6) (w 0x12e08d86210632 0x119402482250425 0xfac1f882690112 0x22dc2ad85f50f6e)) (q (w 0xe1c2f3819100b6 0xc243ac86bd0c3e 0x14a40d981ab060e 0x137c2c1851d0a76) (w 0x1ef43df82eb049e 0xf43e0899d0f8a 0x443ae87b90f5e 0x211a024c399078e))) (q (q (w 0x1af441b884f069a 0x14ec30f80af0a3a 0xb6c16e813a809f 0x177c18283070612) (w 0x1af412783bf09be 0x9b435a405d8a3a 0x188403ac3190266 0x1d40b340858236)) (q (w 0x1e404a80da80eb 0x13e0278852810f 0x20b44148b8f100d 0xb7463e83128113) (w 0x214044805d0e62 0x13c04e80750212 0x11d202ec0490732 0x215c418824f0bbe)))) (q (q (q (w 0xe64024809d00ba 0x13c29d861f010e 0x13e024879d0732 0x1aec02ecc891481) (w 0x5942e581110042 0x1145e686ba8043 0x8601080950136 0x3043ba8c650e91)) (q (w 0x2c8c23185aa808b 0x29ba03ac16314fa 0x239403a85cf00ba 0x4cc36583170616) (w 0x5942e581630222 0x13c1cc802106aa 0x187c01080870092 0xe64024804f0a76))) (q (q (w 0x1752024c0490f3a 0x25ec1ca85550ab2 0x1760088070809f 0x12c409b8215083d) (w 0x180418589ad0c82 0x147431e86df0d16 0x1b2c226864c80e3 0x4402e873d0616)) (q (w 0x1761cc851d0c7a 0x1c6c21f810b0035 0x1de41ea85c306a6 0x1b7c50f851d0f8a) (w 0x4943db401b81da 0x1243df805d0036 0x7e4162401b8022 0xc2405b8233046a)))))))) (q (q (q (q (q (q (w 0x19343af824d060e 0x1e404a809b0df6 0x14ec31e861f0036 0x443de87b90a3a) (w 0x13c3df401b8732 0x6c35480a1133a 0x1241cc8011021e 0x13e03887568037)) (q (w 0x210c3c6882314fa 0x1c5a02ec08d00be 0xb45e6804d13f2 0x894055405f8526) (w 0x20a40fd83d3072a 0x3b40fe40759056 0x23c427386b104fe 0x16c1a9804b009a))) (q (q (w 0x1d41e983d50156 0x17436f8a1f10d2 0x7ba03ac3990036 0x174437a40859286) (w 0x147431e82dd0486 0x1c4412682328113 0x11f447840a1989e 0x2244c284ed16d6)) (q (w 0x21420780a100be 0x1d403c80950136 0x147429d861f00ba 0xe6400d8049078e) (w 0x1d5a00dc01b0f3a 0x2340b986a3179a 0x1dd408886e480bf 0x103c43940758f3a)))) (q (q (q (w 0x67402f8075012b 0x12400d803d0f3a 0x84200dc3c70022 0x16242d383870766) (w 0xbdc34a86b909ea 0x187c4a48c5b0bce 0xc1c18482db0d7a 0x137c28e853b09b6)) (q (w 0x622024c24f077e 0xefc26f861f060e 0x204a052c24f0a76 0x2f3447640b3979a) (w 0x29f459a40b78b96 0x1340de87b48173 0x143c1e380230032 0x1f1400d82a10f72))) (q (q (w 0x443db80ab0022 0x78c11e81bc8033 0x1474026861f0db2 0xf1c1b3854b0a76) (w 0x6427d80f30a1e 0x298a05ec01b0542 0x28c2bc80d7058e 0x46c539844f0406)) (q (w 0x241c05940a386de 0x13415884b10ea2 0x13ec28783c70146 0x6405e82a10c2a) (w 0x20743f087810036 0x91c16b8c168167 0x8242b2857f14c6 0x7f43b888dd18d6))))) (q (q (q (q (w 0x1dbc39281fb0212 0x28c505804d037a 0x185428783c70022 0x191405e84fb01e6) (w 0x1b6411e853b0c3e 0x641cc80b30a3a 0x132051c01b0542 0x2840de80790c42)) (q (w 0x29f405c88cb05a6 0x1c429d87570c3e 0x28c421878d1046 0x18542878399078e) (w 0x16ba051c0190036 0x1c9c16e89d3091a 0x17243a480b705a6 0x7ec052882d102a))) (q (q (w 0x20c441287731056 0xe641e380110146 0x6400d86150a1e 0x28e0fd80a48033) (w 0x20943b9882b105a 0x6405540b38022 0x1f041d485de8033 0x31f439e830b077e)) (q (w 0x641cc80110f5e 0x1cc404d85ca816f 0x7ec05280e10d1a 0x3d42e5880d08c6) (w 0x8dc03c83d506a6 0x78c1fc83fd0306 0x69c50f861f1292 0x1b7c29d84db009a)))) (q (q (q (w 0xe6400883670a96 0x13ec07986150a1e 0x97204dc0b70036 0x2de1b780e505ba) (w 0x287c4fc80f50e49 0x1e2c1a986df0a3a 0x2dc02684970696 0x16c16a8451054e)) (q (w 0x641e3809b081e 0x18204dc0ab0036 0x1863f68369057e 0xf5456c80790141) (w 0x313c29d861f00c2 0x6400d83990136 0x1862e58a2c8033 0x1e745e68907076d))) (q (q (w 0x26e46648a2c8137 0x241c2078812816f 0x1e741e380b7179a 0x172411887528173) (w 0x69c0f1802103f6 0x1e7427d80f30a96 0x187c00d811f0136 0x6401e83990a76)) (q (w 0xf405c80950022 0x661e380110032 0x31f439e830b077d 0x160c18187b48037) (w 0x1f044ce87bf049e 0x13204dc3990022 0xbdc03c86490096 0x292411882370b1e)))))) (q (q (q (w 0xefc16385ad034e 0x26c07f879d09be 0x641cc853b0c3e 0xdcc0678b1c8097) (w 0x145c1d78273058e 0x664387848503ba 0x212440f8c51109e 0x1aa4057804b1076)) (q (w 0x136c087861f0d36 0x26c1cc85a30a76 0x2faa025c0ab0032 0x180c1638079156a) (w 0x2674052409b89be 0x443ae87b90f82 0x2e61cc804b0a1e 0x217205ac11b0169))) (q (q (w 0x161c0c7813f0a9a 0x1a9435b82df070e 0x86c31985270b1e 0x117419885bf0b7a) (w 0x6f4228845908a6 0x102c05a804d07fa 0xf9c15682c7051a 0x4412784df077e)) (w 0x143c2d18399078e 0x14ec30f851d0d7a 0x2d600c84db1292 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1966170),(1,136905305563302),(2,23575307942155871548686342),(5,136905372663886),(8,55),(10,98967590600851),(12,2031823),(13,8301854550427510890528),(14,9187564032778806075438),(16,932345737173090337),(17,119309226369078),(18,123154899255329),(19,14315123814493904920648),(20,75264524642092370478841990),(21,4243233075995502895178),(22,123709488119965),(23,1441237650786435097),(24,1761313),(25,34155844189823362929139746),(26,1117024664486862894),(28,75264524642085771328012334),(30,12214255649),(32,136904298930370),(34,67705454366216860805111836),(35,123705259851809),(36,20106906193157761696070746210423816224),(37,131956832067616),(38,1753174),(39,614065412020182577873229725728),(42,1121523315305160857),(44,1597611),(45,15101083801),(46,9150620989088540139552),(47,74961887142615522330026017),(48,1008906932315078689),(49,211692274781003802),(50,123707272880182),(51,12766263914870369878098),(52,1035914236226486318),(53,131956495745052),(54,132503030603822),(55,107212853936161),(56,3689785713935826288669),(57,1950141109204549679),(58,8265073690759320567841),(59,123705259614241),(61,927825094242844729),(63,927827290380238880),(66,1008885487811026958),(67,11142914398240189014063),(68,5756032735867329314841),(70,1035928528602734689),(72,1040428280677720110),(73,9731956782),(74,132506252337230),(75,123159732002961),(76,9597706286),(77,1072111387912072000731101913120),(78,9150666050926625734753),(79,9597673518),(80,11142950392401047707662),(81,279806791407756814147079389216),(82,279805280176488150134287515680),(83,7600707155339020124207),(85,114),(86,8264843990134350864408),(87,166042362306595),(89,8855446017778651619360),(90,4685749180933543229980517281259552),(91,1008920128266666017),(92,131955288358944),(96,123155504037921),(97,108203325485551235583762470),(98,13355929156955451023407),(100,9187451426844196528281),(101,12765664863547799822362),(103,4021732510230953451554),(104,15033253921),(107,116010826260627),(110,38091735754146744303186143841199561371474802589702),(112,16107331696),(115,75264155639667901020430382),(116,132502560841774),(117,103367400792108542871592982),(120,1414216048928243759),(122,12618090910408166268998),(127,1121528264047124661),(129,123709487775768),(130,11806925099258993901600),(134,16174678187),(135,416),(138,8486470661088258187311),(142,118209782013998),(144,463918595677175822),(149,7969682573058819367047),(156,8264798949741574537249),(158,6641602578040793202721),(163,7600761199081552543776),(164,123708883795992),(165,5792975779010389852296),(167,75264524646608067351724184),(168,132503030833198),(169,7464226349789387355821755966365730),(172,873792346491412614),(174,84672664182919),(182,824241199207882778),(184,30226576990133590396829724),(190,69520835506117905887191094),(194,1612415116274950179),(195,873790146729820294),(197,873796743799586950),(200,14905419600110310195234),(201,873791246241448070),(202,873793445264703622),(203,873797843311214726),(205,8265105228602035347534),(207,123155772080155),(208,100617260679225),(209,16711950530),(210,9187564043223226974375),(214,62126433763345),(221,8264825971336050040848),(222,2332729674414680884921992781348896),(226,100616522227758),(227,127005875298350),(228,103371644007129451894333462),(229,8523269561548874596490),(230,69520835506117905887191065),(232,9150404794864540024864),(233,11878727712),(238,60150000983179944356001973506333229088),(239,544961395582771217),(243,43525572721187697325695055),(245,517963990832963606),(250,100616455209095),(255,30226687684108831536250908),(256,1121522765616767180),(258,11544125578),(259,1040432129304018990),(262,1085491218274721838),(263,702645112874147868),(269,1824012830304206920),(270,136349911810075),(272,10268762158),(275,9187523510828996673688),(276,8701708381787010991888500267868182),(277,1080943079433035808),(284,97317987409966),(285,1013390189769310236),(287,810744701494034478),(288,123155503128600),(289,175929980854297),(290,93469629595694),(298,1441218403963764753),(299,1121514516997644435),(301,810745249437671470),(303,86321730248750),(304,132503030800430),(305,136905372786833),(306,517967839459205205),(307,136904298741917),(315,74962256289208513493475374),(318,1040432123062132782),(319,103372307846721725492936726),(320,12081062034),(323,175925618778137),(327,113262785069169),(328,118761685926071),(329,123708078530713),(331,1040432131384459310),(332,8560329705974331457736),(333,321),(335,1085464275340427320),(339,14564319433),(342,202317723639856),(348,11142509040738016550950),(350,11585379519488806297626),(360,15101255874),(364,10537230382),(369,1121528813870301390),(370,136901479964718),(374,25841274978329),(376,1040455772025577518),(377,594257162170635459568094126127),(383,747785607533313108377456795690),(384,107212048482320),(390,1414193508469940250),(400,118210788769938),(401,59487618297960308521250482874301079598),(403,8523413693781260034214),(404,1080925486441685006),(413,14942313110800872046621),(414,2332742054721878788405404268511246),(419,1116978479695863836),(420,1360130521329647633),(423,75264524642109967228846224),(426,704545),(427,279804675123381625397363220514),(428,7158165463545855164462),(437,4026875930),(438,614087780653204251361238106209),(441,60150000983179944355988461608275083298),(442,8855139800493459374112),(443,846825948758058984129268670486),(444,8486470661086043586694),(445,127558852468782),(447,9150512885652033036366),(449,11142842253228533620750),(453,136905372786883),(460,1695790),(462,8486470661086043594886),(465,1121528813870022824),(467,30511612167709800151641673470340260763679257591842),(469,199018786078797),(474,819741454247182390),(476,8486326515111373619247),(479,62126433886240),(480,7157994304219489812526),(481,8486326515111373692975),(482,16174653486),(485,80273945772048),(487,1040432130646196270),(488,109412029908202684592807978),(491,10067517486),(492,127007955804206),(500,1044962122311065646),(506,1040449723772100654),(508,24832032869),(509,8855364976076176875535),(511,465522895143708307142464802077541291606022),(512,7158165463547868659758),(513,8486331036855090610223),(515,4026925088),(516,12416524334),(518,4026990624),(520,8486331036855224827951),(524,1008919578443644982),(525,126456119320623),(526,8523364136588810436655),(528,84672462807086),(529,1035925232282550319),(530,8597218666330316947502),(531,123158389465167),(532,10335952942),(533,96767426256942),(534,1040432131183132718),(536,118207768829998),(538,747783488887439358040958427174),(541,8523413693231168675886),(542,1540279456911474710),(544,1085474173093027886),(546,1085458779393343534),(547,351604291002770912147040108570),(548,9187487455639067426862),(554,100616455241874),(559,14429511726),(563,1080987069696827438),(565,1693419987324829752),(567,67707003892721253980946465),(579,10402365490),(580,8264789925497070354464),(585,8892339556507632123937),(596,1558295504352788506),(602,53332488683552),(617,481935743771099215),(621,420),(622,424),(623,62126165450784),(626,4243215057748501389391),(637,227),(651,1612345298024603689),(654,413),(657,175925417476121),(663,1121496924475826326),(669,432),(671,12765628834200420999194),(674,175925081907217),(696,517972787932479526),(705,26391433527334),(724,206716307021912),(726,101167352152230),(727,66527433523256),(737,15201202550773226143769),(740,6107250717),(741,12282175630),(743,85772108693537),(754,3221463057),(757,517964540790104090),(759,3547451),(763,3186967),(769,130872972157180921396854798),(771,1040432129304051847),(778,15503646855),(783,3547439),(784,118209782169742),(788,463919145969901590),(800,175925618802717),(802,3547457),(804,1035891693687857202),(813,12987052816778924843040),(814,1121523862846480534),(815,3481935),(819,1035908187906162790),(831,69521130482871455388450832),(832,3514715),(838,1080944184179867760),(840,702641815480746012),(845,3449191),(854,1035951067315855456),(858,58827227914266),(863,3481969),(869,58827899002906),(871,74962256293694518452109446),(879,428),(883,1080977172481187894),(887,8855446079355061403737),(892,1080987069697146934),(907,684627416971264024),(908,819734303528837174),(922,1117015858930720855),(930,103371644007116257754800150),(938,303),(940,136351656902713),(948,927821796849270862),(952,80273610948698),(954,1008886590141939808),(961,221199),(964,8486204898674880069660),(974,13893034119),(1029,8486466127797655748697),(1033,9150458859502760444038),(1073,1117024664017289336),(1075,196819561537571),(1077,9150621011627119288416),(1079,126454307012669),(1091,55616786497414924738887814),(1094,3481959),(1115,1360145914559586318),(1118,16175136989),(1121,15101141145),(1122,16711950489),(1125,13892796561),(1138,824243954093621272),(1141,3481903),(1152,9150593984536427307062),(1155,13892821131),(1160,85772108251169),(1165,9187564039927108223160),(1166,127008023109774),(1167,6752206471939576045596),(1174,1035891143059628115),(1182,972895731307700371),(1188,3449203),(1192,1695939),(1196,1843289),(1199,13087727702),(1204,1360145914492403726),(1207,113260167282715),(1214,8264798946442770391065),(1217,1121528812863414441),(1223,5030631862445306618670890688569376),(1225,3481963),(1229,1121528813870317752),(1230,100059182391339),(1231,12618036865563303231567),(1236,8855473096552094556231),(1241,131951059410991),(1244,123155772473377),(1248,16174129201),(1252,12349530259),(1253,12282282131),(1257,3758489632),(1259,131956429406298),(1261,118209782194321),(1262,886401642377635721902182555727),(1263,16711950551),(1266,113260167282749),(1267,10335953035),(1270,113254932537387),(1271,3154354193),(1286,13892763793),(1295,3514711),(1301,15100256345),(1302,123155772538913),(1306,1035927977571672118),(1307,13208413754460270772294),(1311,1121523315976364201),(1314,1121530463808970968),(1328,7583539217),(1332,10470252679),(1334,100615380738099),(1339,104576326629737570555781149),(1340,1035945575932559499),(1342,1116979029653635192),(1343,1121528812729393328),(1359,945838393240854617),(1370,101167351947411),(1381,136904768413877),(1405,8486470663288824971398),(1406,131956429406352),(1416,824241204979949703),(1419,103371643597287042329468950),(1421,824243403734728790),(1423,873799495061913738),(1424,1121528813870399654),(1425,10537255051),(1430,1080990368231374945),(1434,12282183833),(1437,1080977167783567377),(1440,454635022720153215127120197213664087130129),(1441,9150593952648576835612),(1442,1116976276981891161),(1447,968374534997622918),(1448,968374534997680271),(1449,113259362205793),(1455,118759470399542),(1460,13577348635934797389872),(1464,792726998207307791),(1471,1630362445917470767),(1476,74959009283906837427200087),(1477,7158165463545855164550),(1478,1117015863091470423),(1479,1117015867252736089),(1482,8523269561548874670223),(1490,8560298174177856389209),(1493,84122774093878),(1494,1008925627905581208),(1495,10268844167),(1496,13208386729564038815782),(1506,1035907085978312783),(1510,12282208403),(1512,1117005966950203505),(1513,13355924648408021327919),(1514,7600716163088030679153),(1547,411078048925822023393198867443441444667426),(1549,100615448510488),(1553,927840490828922958),(1562,15101264029),(1576,131948911910955),(1586,10537279627),(1598,1843357),(1605,12282110087),(1611,9150512881256066572303),(1613,1040438178900009098),(1617,132506252230832),(1618,126454307012635),(1621,1035907086716551247),(1622,79172421369935),(1624,74962293182696660443398294),(1633,12765664862997775466522),(1635,116010759012502)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2400952 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x2cd402686ef0379 0x21c3a9891d0282 0x3144427868d0b92 0x143c1e380b51076) (w 0x2e400080ab0f3a 0xe6429d861f0096 0x12c28783990166 0x44404d853a8003)) (q (w 0x38405c8399049e 0x8c05540018002 0x4400c83c70016 0x106c1dc409b8002) (w 0x2d63ce83990236 0x108c5d682e7163d 0x254453f820114f2 0xa9c3ce8399016a))) (q (q (w 0x6404d83c70016 0x2b2c0d2400b8002 0x2c29c8b21147e 0x6404d800109f6) (w 0x2e1c580288003 0x6e008801b0f81 0x252014c01100c9 0x12e000804b078e)) (q (w 0x19600c81a30001 0xcd43f081fb05fd 0x14ec30f80650666 0x12c1cc80b909f6) (w 0x14e445e84ea80cb 0x19400c804b0002 0x283448f88ca8003 0x2f34483813900ea)))) (q (q (q (w 0x663ce80b7028a 0x5d400280430475 0x9ec45b88e5003e 0x1ad4031831b0616) (w 0x58c08881330d96 0x2bc0fd808702ca 0xf1c29d861f0042 0x4401e80190f3a)) (q (w 0x25405583990002 0xf1c000803d0032 0xc9c14840018022 0x4437c4005838e) (w 0xd413b40198002 0x240e281f4803f 0x13ec21d809d0043 0x6600c801f0002))) (q (q (w 0x7e00080110dcd 0xde406a84670c41 0x46c08e800115f6 0x16dc2254043803e) (w 0x71c1fa83e9064e 0x6400f811b0086 0x4241eb404389f6 0x274c28b81908097)) (q (w 0x148c13280330436 0x12c0cd8721096a 0xf9c07f8c230412 0x1fe42798afd07d6) (w 0xb943fd87670fea 0x18f427d801f0876 0x13426d869b0a3a 0xf8400c80010086))))) (q (q (q (q (w 0x11540e383788033 0xce000811d0236 0x3b408486ef0c51 0x15c40d384550087) (w 0x1ff442489a9109e 0x384019804d0002 0x10ea031c01f0032 0xcc031806589f6)) (q (w 0x400f801901c2 0x419188288033 0x1222031c0110f6e 0xfd410382c70126) (w 0x20c426d869b00c6 0x1edc08d80330892 0xb7423540638022 0x1c140258b8d0e4e))) (q (q (w 0x1d641883e510d6 0x1fcc00887b7006a 0x18c026851d0db2 0x21e00c8001105a) (w 0x3b404ac0eb1029 0xd6c2b881a708aa 0x287c00087f31052 0x20ac00887b70dbe)) (q (w 0x134043844900ca 0x643db882d00c6 0x54a00cc0010022 0xefc4318b2d0186) (w 0x1af415684db0d36 0x187c057824f0a3a 0xb1c16181a70a76 0x2792031c11b09be)))) (q (q (q (w 0x1960e5814107c2 0x1e43108ab500c6 0xefc29d82c70c06 0x257c08d800109be) (w 0x64127801f085e 0xa0403280fe80c7 0x1e4160862101a6 0x137c1df8603058e)) (q (w 0x400c853b049e 0x7c217895f0236 0x44f6406380c6 0x263c5d78afc80cb) (w 0x7c04e80010032 0x7ec024408787c2 0x20043b387f5014a 0x143c1f080010022))) (q (q (w 0x8a2043c019010e 0x3b40848c65174a 0xb040f281c1030e 0x2f3414084110b5a) (w 0x1b7c3e389e501fe 0xefc26f82c70002 0x305a04dc04d0032 0x26c184850f00ca)) (q (w 0xa3415680af07c2 0x137c1df86bd0c3e 0x93c043851d0a76 0x7c00c801100c6) (w 0x21e1e1816480c7 0x46c03180e10032 0x26cc301409b803e 0x29608d807916a2)))))) (q (q (q (q (q (w 0x5044eb80710ea5 0x185434680a50c42 0x20ec3c2801f0136 0x64031853b01c2) (w 0x322c1dc409b8002 0x212459d870d0086 0x402687fd01c2 0x2cd4179822a8087)) (q (w 0x1c43a9814118ca 0x10c30a868d103e 0x20ec07087fd0136 0x6400f80630f0a) (w 0x54c024401f8002 0xb74393810900e6 0x93c3b988250f6e 0x147435e84df0a76))) (q (q (w 0x319421a4043877e 0x16b40e08193034e 0x20b43e980ff0822 0x1edc0008bcd0fe6) (w 0x143c05940498022 0x1d2402188310092 0xefc30f82c70616 0x7c416853b09be)) (q (w 0x6605580110032 0x10b404f80990315 0x457e401f840e 0x1d2412187268087) (w 0x1c1402689db0862 0x191436c83e500ea 0x1edc418853b0a3a 0x12600087f30022)))) (q (q (q (w 0x1bd2031c0290031 0x40c4e9828704b2 0x3545e682c7166a 0x2bec1eb837901ae) (w 0x18c00c811d0236 0x1d6000853b0c8a 0xfbc1d0836101b9 0xac51b83ab0432)) (q (w 0x13cc0618b69080e 0x1fec3f8825904aa 0x43c00080110dfe 0x14ec32289930d7e) (w 0x1374446852910ce 0xac4ee8cac8057 0x45e884dd111a 0x1a4396402b87ae))) (q (q (w 0x274c20382dd10de 0xac426870904b2 0xdfc3a2402b87ae 0x202c58b40698fe2) (w 0x9fc034835b06ee 0xfe401580ed0212 0x287c4a48075009a 0x18c00086df09b6)) (q (w 0x1a607084548057 0x7140c3809902c9 0x13407580ed00d2 0x1b7c50f881f0066) (w 0x1f9407087fd1092 0x4031802b00d3 0x96443784068057 0x1dc4075876880c7))))) (q (q (q (q (w 0x2c407f825a80eb 0x46c026807500a6 0x24c07681170222 0x1b7c50f83d70852) (w 0x2f52029c02b0002 0x6b203acbcd05b2 0x26e00086ff13ca 0xc2c09b816d0c81)) (q (w 0xf94052c7030dea 0x2be04d851d0c7a 0x3ac3a38a610e05 0x1d404d80af01da) (w 0x14c4ef804d0042 0x436f8a1f0052 0x292029c0190056 0x46c5e683d700c6))) (q (q (w 0x191400887bd0066 0xe5c1ab40638a76 0x148c22b8461080e 0x1cb4437843d0952) (w 0x12c13380ed0266 0x443de83d70852 0x1fe4419877d0fba 0x287c29d86450002)) (q (w 0x24b465586df0d02 0x43fc8063009a 0xac00c80531036 0xac03487c08057) (w 0x204a015c0010022 0x14e5e682d90042 0x6c015c02b0155 0x6c00c40638032)))) (q (q (q (w 0x137c18583468037 0xdd442b4069877e 0x22c63285cb00d2 0x18c645841b1026) (w 0xdc22a40638056 0x46c08a832106f2 0x31f400c40378002 0x1bd41f2809a80eb)) (q (w 0xac1df830b00ea 0x26e1fd832880eb 0x403189b300ea 0x68c00c40638056) (w 0x1d02031c06300eb 0x1f941df830b18fa 0xae00c802b00c6 0xf5c214842b1755))) (q (q (w 0x10340e882470eb2 0x31f439e830b080e 0x18e00c80110f82 0xd603180350055) (w 0xc27d800501cd 0xe01581c70002 0x244066842b0781 0x1bec1eb84290126)) (q (w 0xc2c203824704b2 0x443e08c7d0e7a 0xd2002c02b0032 0x6c001c0050006) (w 0x2cd45ca85ca800b 0x14426381568037 0x2f340e58b2300ae 0xc14163801b00d2))))))) (q (q (q (q (q (q (w 0xac00c83bf09be 0x1cc200cc003000a 0x22c3a985cb0486 0x26cc04d401b98ca) (w 0x6c34640358002 0x147431e80351916 0xc00c885701c2 0x1f82001c075000a)) (q (w 0x1ebc3f282f10146 0xce419987610fae 0x44015850f0006 0x22c63280608007) (w 0x274024841b1026 0x44001803d1916 0x16c03b40058086 0x2ac00280030033))) (q (q (w 0xf3c0ac8a2c800b 0x322c012804b0852 0x69c1278234804b 0x1e402b86cf1396) (w 0x4401e8b350b96 0xae00184dd11d6 0xd65e68c651025 0xd4012802b1459)) (q (w 0xc01e80051916 0x2ac00180190022 0x137447583828033 0x172c00f80791366) (w 0x26e40608bcd0212 0x140088003007a 0x42400f40258032 0x71c02989cb0b9e)))) (q (q (q (w 0x15c30a80a6803f 0x7c0008b350b96 0xc008803d000a 0x11c01240058032) (w 0x1600280190006 0x322c346829b0035 0xc01e80e110ae 0x1ac41640198022)) (q (w 0x64386817b02de 0x2e2a002c0050006 0x2cd42e589c900ae 0x5e4022401985ce) (w 0x9045168145179a 0xf0a00dcc8b0032 0x4242e583591936 0x2f3459a814105ce))) (q (q (w 0xf400d89b90182 0x28ac2f5401b8022 0x59409980ed03d6 0x6a00fc08b13ce) (w 0x1600180050346 0x1f82012c4270fc9 0x12c127853b00e6 0xf400287e50212)) (q (w 0x30d2015c0030022 0xcfc018802b092e 0x43e380250686 0x2cd2012c003000a) (w 0x4c012806f0286 0x4401e8005002e 0x1d5411a40258006 0x93c1618079034e))))) (q (q (q (q (w 0xb9c084804b0b96 0x139409180ea8057 0x1b7c50f80ab06aa 0xc63e787c70fba) (w 0xe6c45b87831985 0x1b7c47586810fc2 0xbc4055824f09ba 0xccc19c87cf0062)) (q (w 0x94015871f0f8e 0xf43f28001051e 0x1400183550022 0x103413e84068007) (w 0x1b408640058616 0x441bd8038804b 0x10a2015c0030a72 0x94074403182b2))) (q (q (w 0x106201cc003004b 0x1dd2021c0010022 0x2f3453e8045811a 0x42412f8b350442) (w 0x408e836c808f 0x21341d380668093 0x116439a878d1002 0x1341fc8b5308b6)) (q (w 0x137432f81470092 0x136c4a486df0d02 0xc2c15e40498002 0x1243a48105033e) (w 0x18f40218109008e 0x11e29d85ef0a3a 0x71404f82050489 0x27042a84007800e)))) (q (q (q (w 0x20ac16e839b13a6 0x20c43568727102a 0x11c003805d0fe6 0xe40218003078a) (w 0xe600084dd1326 0x1efc4ce83d10f69 0x1ec43de84dd1326 0x1cba023c0010022)) (q (w 0x1d42024c7510486 0x1d0a025c70b13de 0xbf2028c6ff13de 0x1bd4185864114da) (w 0x12c0fd80510692 0x17bc30f851d0c7a 0x282030c0010a76 0x172031c001192e))) (q (q (w 0x20aa02ec0471916 0x1fcc40a86ad17a6 0x19e00084dd1326 0x4245e683c30b95) (w 0x2458885ca80d3 0x77c37f4009822e 0x79c5e2406b8e42 0x1bc004806a80df)) (q (w 0x174031808d08b6 0x13429d861f00ce 0x401c8047006e 0x10ec4e580328013) (w 0x4dc223403989f6 0x1cf4236830b0962 0x1edc3e287b50e36 0x2440188445038e)))))) (q (q (q (q (q (w 0x3a4049844100da 0xe2018c0030022 0x40188043038e 0x93438540318012) (w 0x1e40d3860312d2 0x187c08d862108aa 0x330c05d80fc8073 0xd741e485c30bee)) (q (w 0x196c07a81eb004e 0x1ee4001804d1202 0xf7436f8681143e 0x1ec43db851d0d12) (w 0x9e00887c50002 0x9c021c0970e31 0x1ec43da80710e7a 0x443ae87b90f6e))) (q (q (w 0x27941b540278002 0x11e000806512de 0x3541638a9f053d 0x180c0a18c9b048e) (w 0x5940b080790116 0x17629d80030212 0x2d0c38a872900e1 0x1c4a032c46d168a)) (q (w 0x170c38a872500e2 0xc02e80650b52 0xd4018851d0db2 0x17601380090c2a) (w 0x210c3c6804f1045 0x185401a805d009f 0x20aa02ec009004e 0x20543a485c903f6)))) (q (q (q (w 0x1854018803500ba 0x1bca02ec009004e 0x1ac5c783e30b86 0x50459a80630072) (w 0xc0008bcd1026 0x2401386150062 0x14ec30f851d00ba 0x4241f180a48013)) (q (w 0x14428e863d00ca 0x240278001028e 0x2602e80270062 0x1fcc38280830109) (w 0x4018805d0012 0x9e64580348013 0x13402483fd09a5 0x13ac25582d100b6))) (q (q (w 0x16c0238149005e 0x147431e820d0002 0x13b401180270006 0x132017c0090022) (w 0x208c10e80cb05a2 0x1b7c3408027005e 0x4427680230956 0x1392013c00909d6)) (q (w 0x1dc43b486671712 0x2f3401082d9009a 0x240008293005a 0x274c1638886805b) (w 0x50c1238261018e 0x172c11080991946 0xbe0018109166a 0x2c6c20482391961))))) (q (q (q (q (w 0x3c06b8cc701aa 0x10bc08d803315f6 0x1fa018c0030002 0x139201ac00100f6) (w 0x21bc389874708c6 0x147431e840d0c82 0x29dc3924039806a 0x13401c82dd041e)) (q (w 0x1241e280070062 0x9c01780350c7a 0xc28e86df0d02 0x1e0048029005a) (w 0x46c1fa829705e9 0xbc1bd83d90a7a 0x9c001800700a6 0xcea003c0090052))) (q (q (w 0x644429833d07be 0x82c12381db16e2 0x17242f2864103e2 0x1d5c31e85ef061a) (w 0xb428e853b043a 0x210c0048029109a 0x208c00088010f1a 0xb601380070e22)) (q (w 0xb402980050ead 0x160048029000e 0x1bca003cc7d0011 0x1840fd81090692) (w 0x1c028804b0112 0xa400280270002 0x1e29d861f0012 0x9c29d861f00c5)))) (q (q (q (w 0x1c5a002c005000e 0x11bc1e5829302ea 0x845e682d90782 0xa003c011007a) (w 0x4a2004c0070926 0x4f401f80c705c2 0x2640a882610286 0x2cd446185cb1946)) (q (w 0x2410685cf0212 0xf40018021000e 0xf2003c011000a 0x25f2004c01100d2) (w 0x3041208c8b18ca 0xf43038812804f 0x24014c011000a 0x9c0848b350282))) (q (q (w 0x1401e8007179a 0xa4c03b40098022 0x112004c0050012 0x15c4dc8c8b0836) (w 0xf45168b350b96 0x25a406840278022 0x42401489cb034e 0x2cd42e5805700f2)) (q (w 0x187c008803d145a 0x2400280070a76 0x17c01388308053 0x2cd42e580570052) (w 0xf44dc8a2d1916 0x2400380050022 0x1403b805b000f 0x29a40b04005800e)))))))) (q (q (q (q (q (q (w 0x1e008803d022e 0x1ec41da84290e31 0x5f2004c0110002 0x422f804d08ba) (w 0x2400882210e36 0x2601580110f6e 0x65c11f81a103a5 0xb640ca81870316)) (q (w 0x2401082e5179a 0x2600282670036 0x1cb200ac01d0029 0x76390872501d6) (w 0x9e36f8a1f0391 0x1ec43db80430099 0x2eaa014c0110002 0xf8c37d816118ca))) (q (q (w 0x141da82670f6e 0xb600880010f62 0x155c1d780cf080d 0x1efc4ce8b7f06e6) (w 0x1c6c1768523146a 0x137431e8993005a 0x6c2d1856d0a3a 0x1413387b90eba)) (q (w 0xb600480110006 0x291415180550745 0xc00880231336 0x14e44cd814f005f) (w 0x8c0018005005a 0x52c0ae402d8022 0x41c047803b0256 0x1413387b70e32)))) (q (q (q (w 0x4400087b10046 0x98c0e6402d805a 0xa422e83e30df6 0x1edc3d8802d0e36) (w 0xc13380010022 0x19741d14029800a 0xee422a85390386 0xb65e680030236)) (q (w 0x1c5c333845d0c51 0xfdc0b840318ed2 0x1d1421e83ed0762 0x1fd40cd86ff096a) (w 0x13400086df143e 0xf8c0dd867e806b 0x5140188c65006a 0x20a201ac04d0002))) (q (q (w 0x287c01a87f3012a 0x2f341dc86df01da 0xd6016804d0002 0x2c63284fb069d) (w 0x6c00c802d006a 0x2f34002800304ce 0x2e00480010052 0x2c30a8117010d)) (q (w 0x260048029179a 0x10940f885c90f69 0x103412382c70b7e 0x1cf4015830b080e) (w 0x2e008803d0046 0x32200cc0710fe1 0x1104000814708a2 0x6c084852f0586))))) (q (q (q (q (w 0x2c1738003118a 0x1082014c0050012 0x1d243ba830b090e 0x14bc13680290892) (w 0x2c0108109118a 0xca014c0050012 0x84000811b073a 0x117401281468043)) (q (w 0x13640018001015a 0x136400d8021009a 0xa400280090016 0x69c356851a804b) (w 0x223412382c70802 0xd6c26e8407081a 0x1d24414804d0616 0x400d80210fe6))) (q (q (w 0x9400280090016 0x95c49e80148043 0xb94001803308f6 0x5600280090016) (w 0x69c2938bb10ff5 0xb1c12384010b02 0x1fe44f2807f080e 0xc004800b0002)) (q (w 0x9600284dd111a 0x1904016c1dd0ea1 0x13744c9851d0c7a 0x19242c2899e8067) (w 0x69c13684510a36 0xb1c16182c11236 0x168c2b6835b0066 0x22340c286df143e)))) (q (q (q (w 0x14fc423403389ba 0xcc40d8ca5125a 0x134004800b0006 0xfe401286df0d02) (w 0x5400284db1292 0x256458b400b8042 0x287c012800b01da 0x8400a804d0dbe)) (q (w 0x2c10685ce8017 0xa400480030042 0x1ed2005c0050056 0x1cf43dc875d00e2) (w 0x2d7c008803d0012 0x1d0a00ac0110046 0x43f987670032 0x100c14e84108033))) (q (q (w 0x8600189830b7a 0x19043a5802d0e9d 0x13744c9851d0c7a 0x1d3c1ad8788804b) (w 0x114407680268053 0xae00080210586 0xc2b682c70049 0xfe400c81850b46)) (q (w 0x137444684db1292 0x9b40784025809a 0xa4076830b0582 0xac22881a7004e) (w 0x429d85ef0042 0xfe40268019004a 0x2426d8949006e 0x6600a80050016)))))) (q (q (q (q (w 0x6427680050082 0x5ac00f86908033 0x3b400e85cf1222 0x1c36f83b9143e) (w 0xd5400d88c50836 0x1400080150032 0x89a003c00b0012 0x14e40088023005e)) (q (w 0x3c05340098006 0x46c000841d02ca 0x24001861504c6 0x26002800b000e) (w 0x24001800105c5 0x160558005000e 0xc07483e30601 0x43e38059001a))) (q (q (w 0xc2003c0050fa6 0x13400080ed0212 0x340098017169e 0x2600280110f5e) (w 0x1f4c00483b9000d 0x143d78017001a 0x306c15c40078022 0x16bc29d82dd0c3e)) (q (w 0x1fb40d3852708b6 0xe2c17885250532 0x1f4c5a7804d000e 0xcfc00683390006) (w 0x1ebc00b80130666 0x1e00080050022 0x1514269841503fd 0x1f40408b4107fe)))) (q (q (q (w 0x4841ed83df0152 0xc043e787e10736 0x1f5c3b0800301d2 0x1341ad84d900b2) (w 0x18f400887af169e 0x287c26e865f0a3a 0x3400b80070dbe 0x143e387dd0026)) (q (w 0x3b41dc40078002 0x1ebc5a7804d01d6 0x5c36f8a1f0022 0x1f1c3ee8013001a) (w 0x143e780070002 0x27042c140078156 0x1f3c3f081fb018a 0x14940d384dd1326))) (q (w 0x1ebc3e3800705e2 0xc00283390666 0x110002 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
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
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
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
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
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
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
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
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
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
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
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
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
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
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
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
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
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
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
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
  intro h29 h32 h40 h55 h59 h61 h62 h79 h80 h95 h96 h111 h119 h123 h126 h128
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u93 := (R u29 Z1447 29)
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u119 119) u123 123) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u31 := (R u63 (R u32 (R u29 Z1557 29) 32) 63)
  have u121 := (R u127 (R u126 (R u125 Z3151 125) 126) 127)
  have u117 := (R u127 (R u126 (R u125 Z3152 125) 126) 127)
  have u109 := (R u127 (R u126 (R u125 Z3153 125) 126) 127)
  have good : Claims4 f s2400952 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4112,(R u1 Z8 1),(R u1 Z8 1)⟩,Z1046,Z2083,Z3456⟩,⟨Z307,(R (R Z1286 u93 93) u121 121),Z2258,Z3739⟩,⟨(R u79 Z539 79),(R (R (R u29 Z1471 29) u31 31) u61 61),(R u34 (R u18 Z2557 18) 34),Z3907⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1801 34),(R (R (R Z2910 u104 104) u119 119) u128 128),(R Z4007 u117 117)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4130 u109 109) u121 121),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1113 82),(R u98 Z2151 98),Z3553⟩,⟨(R u79 Z344 79),(R u82 Z1328 82),Z2294,Z3794⟩,⟨Z565,(R u32 (R Z1628 u31 31) 32),(R (R Z2642 u119 119) u123 123),Z3928⟩,⟨(R u82 Z912 82),Z1872,(R Z3015 u121 121),Z4027⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z4148 u121 121),(R Z191 u66 66),(R Z191 u66 66)⟩,(R (R Z1179 u95 95) u119 119),(R Z2196 u59 59),Z3617⟩,⟨(R u1 Z423 1),(R (R Z1390 u95 95) u123 123),Z2368,Z3830⟩,⟨(R u79 Z646 79),(R u98 Z1731 98),Z2682,Z3948⟩,⟨Z951,(R u98 Z1949 98),(R Z3123 u128 128),Z4046⟩⟩,⟨⟨(R u65 Z239 65),Z1215,Z2232,Z3686⟩,⟨Z492,Z1423,(R u40 Z2450 40),Z3868⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),Z1766,(R Z2779 u62 62),Z3990⟩,⟨(R u82 Z997 82),(R u40 Z2019 40),Z3319,(R Z4094 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4117,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1076,(R Z2112 u109 109),Z3491⟩,⟨(R Z322 u15 15),(R u18 Z1296 18),Z2265,Z3758⟩,⟨(R u79 Z544 79),(R u32 (R u29 Z1502 29) 32),(R u98 (R u82 Z2583 82) 98),Z3912⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1827 98),(R (R Z2934 u59 59) u61 61),(R Z4011 u121 121)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4135,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1126,(R u98 Z2158 98),Z3575⟩,⟨(R u40 Z363 40),Z1337,(R Z2302 u61 61),Z3803⟩,⟨(R Z612 u80 80),Z1659,Z2652,Z3932⟩,⟨Z922,Z1905,(R Z3092 u59 59),(R Z4031 u121 121)⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4154,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u32 Z1184 32),(R (R Z2217 u111 111) u123 123),Z3632⟩,⟨(R u65 Z440 65),(R u32 Z1395 32),(R u126 Z2374 126),Z3839⟩,⟨Z695,(R u98 Z1737 98),Z2697,Z3952⟩,⟨Z962,(R u40 Z1959 40),(R u126 (R u125 Z3212 125) 126),Z4081⟩⟩,⟨⟨Z277,(R Z1229 u96 96),Z2240,Z3716⟩,⟨(R Z509 u66 66),Z1436,(R (R (R Z2484 u80 80) u111 111) u128 128),Z3882⟩,⟨Z788,Z1778,(R u126 Z2799 126),Z3994⟩,⟨(R u82 Z1008 82),(R u40 Z2026 40),Z3333,(R Z4098 u121 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4121 u121 121),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z1083 18),(R u34 Z2122 34),Z3498⟩,⟨Z332,(R u18 Z1303 18),Z2269,Z3765⟩,⟨(R u79 Z550 79),(R u126 Z1546 126),Z2604,Z3916⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1840 98),Z2968,Z4017⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4139,(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R Z1151 u31 31) u55 55),Z2172,Z3585⟩,⟨(R (R Z403 u80 80) u104 104),(R (R Z1363 u31 31) u59 59),Z2333,Z3809⟩,⟨(R Z617 u80 80),(R u34 (R u1 Z1669 1) 34),Z2656,Z3936⟩,⟨Z935,(R u40 (R u34 Z1916 34) 40),Z3111,Z4038⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4159 u117 117) u121 121),(R u65 Z221 65),(R u65 Z221 65)⟩,Z1192,Z2223,Z3639⟩,⟨(R u65 Z447 65),Z1403,(R u63 Z2390 63),Z3847⟩,⟨(R Z718 u80 80),(R u98 (R Z1745 u66 66) 98),(R (R Z2721 u55 55) u61 61),(R Z3956 u117 117)⟩,⟨Z967,(R (R Z2006 u104 104) u111 111),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4085⟩⟩,⟨⟨Z288,(R u29 Z1241 29),Z2249,Z3722⟩,⟨Z516,(R Z1443 u96 96),Z2488,Z3886⟩,⟨Z792,Z1790,Z2872,(R Z3998 u109 109)⟩,⟨Z1023,(R u40 Z2031 40),Z3341,(R Z4104 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),(R Z4126 u109 109),(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u18 Z1094 18),(R u34 Z2132 34),Z3538⟩,⟨(R u79 Z340 79),(R u82 Z1319 82),Z2275,Z3786⟩,⟨(R u79 Z556 79),(R u32 Z1619 32),(R (R Z2619 u55 55) u59 59),Z3922⟩,⟨(R u82 Z906 82),Z1860,(R Z2991 u62 62),Z4023⟩⟩,⟨⟨⟨Z146,(R Z4144 u117 117),Z146,Z146⟩,Z1161,(R Z2191 u59 59),Z3596⟩,⟨(R u1 Z414 1),Z1369,Z2344,Z3817⟩,⟨(R u29 Z637 29),(R u98 (R u65 Z1695 65) 98),Z2678,Z3942⟩,⟨Z940,(R u98 Z1936 98),(R (R Z3118 u123 123) u128 128),Z4042⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4165 u121 121),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u32 Z1202 32),Z2228,Z3651⟩,⟨Z455,(R u32 Z1411 32),Z2435,Z3858⟩,⟨Z722,Z1754,Z2753,Z3981⟩,⟨(R u18 Z974 18),(R u40 Z2013 40),(R u63 (R u32 Z3273 32) 63),Z4090⟩⟩,⟨⟨Z300,(R u29 Z1248 29),Z2254,Z3733⟩,⟨Z528,(R u29 Z1455 29),Z2513,Z3900⟩,⟨(R u32 Z796 32),Z1795,Z2898,Z4003⟩,⟨(R u29 Z1037 29),Z2070,Z3428,Z4108⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4114 u109 109),(R u1 Z9 1),(R u1 Z9 1)⟩,Z1052,Z2086,Z3458⟩,⟨Z310,Z1288,Z2259,Z3745⟩,⟨Z541,(R (R (R u29 Z1473 29) u31 31) u61 61),(R u34 (R u18 Z2560 18) 34),(R Z3908 u109 109)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1802 34),(R (R Z2911 u104 104) u128 128),(R Z4008 u117 117)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4131 u109 109),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1114 82),(R u98 Z2152 98),Z3564⟩,⟨Z345,(R u82 Z1329 82),(R Z2297 u61 61),Z3795⟩,⟨Z572,(R u32 (R Z1629 u31 31) 32),(R (R Z2645 u119 119) u123 123),Z3929⟩,⟨(R u82 Z914 82),Z1875,Z3071,Z4028⟩⟩,⟨⟨⟨Z194,Z4149,Z194,Z194⟩,(R (R Z1180 u95 95) u119 119),Z2200,Z3618⟩,⟨(R u1 Z424 1),(R (R Z1392 u95 95) u123 123),(R u126 Z2369 126),Z3832⟩,⟨(R (R Z669 u93 93) u109 109),(R u98 Z1732 98),Z2690,Z3949⟩,⟨Z952,(R u98 Z1950 98),(R u126 (R u125 Z3208 125) 126),(R Z4047 u121 121)⟩⟩,⟨⟨Z244,Z1218,Z2233,Z3697⟩,⟨Z497,Z1424,(R u40 Z2453 40),Z3875⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),Z1768,(R u126 Z2793 126),Z3991⟩,⟨(R u82 Z998 82),(R u40 Z2020 40),Z3325,Z4095⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4118,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z1077 18),(R (R Z2115 u109 109) u121 121),Z3493⟩,⟨(R u79 Z328 79),(R u18 Z1297 18),Z2266,Z3762⟩,⟨(R u79 Z545 79),(R u32 (R u29 Z1503 29) 32),(R u98 (R u82 Z2586 82) 98),(R Z3913 u117 117)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1828 98),(R (R Z2935 u59 59) u61 61),(R Z4012 u121 121)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4136 u117 117),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1129,(R u98 Z2163 98),Z3577⟩,⟨(R u40 Z369 40),Z1341,Z2329,Z3805⟩,⟨(R Z613 u80 80),(R u34 (R u1 Z1663 1) 34),Z2653,Z3933⟩,⟨Z924,(R u40 (R u34 Z1906 34) 40),(R Z3093 u59 59),Z4032⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4155 u121 121),(R u1 Z211 1),(R u1 Z211 1)⟩,(R u32 Z1187 32),(R (R Z2219 u111 111) u123 123),Z3633⟩,⟨(R u65 Z441 65),(R u32 Z1399 32),(R u126 Z2375 126),Z3840⟩,⟨Z702,(R u98 Z1739 98),Z2699,Z3953⟩,⟨Z963,(R Z1984 u55 55),(R u126 Z3220 126),Z4082⟩⟩,⟨⟨Z281,(R Z1230 u96 96),Z2241,Z3718⟩,⟨(R Z510 u66 66),Z1440,(R (R (R (R Z2485 u80 80) u104 104) u111 111) u128 128),Z3883⟩,⟨(R u32 Z789 32),Z1779,(R Z2802 u117 117),Z3995⟩,⟨(R u82 Z1009 82),(R u40 Z2028 40),Z3335,Z4099⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4122,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u18 Z1087 18),(R u34 Z2125 34),Z3500⟩,⟨(R u79 Z334 79),(R u18 Z1306 18),Z2270,Z3773⟩,⟨(R u79 Z551 79),(R (R Z1547 u93 93) u96 96),Z2610,Z3918⟩,⟨(R u82 Z901 82),(R u98 Z1841 98),Z2969,Z4020⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4141,(R u65 Z128 65),(R u65 Z128 65)⟩,(R (R Z1153 u31 31) u55 55),Z2174,Z3587⟩,⟨(R (R Z404 u80 80) u104 104),(R (R Z1364 u31 31) u59 59),Z2336,Z3810⟩,⟨Z618,(R u98 (R u65 Z1689 65) 98),Z2670,(R Z3937 u121 121)⟩,⟨Z936,(R u40 (R u34 Z1917 34) 40),Z3112,Z4039⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4160 u117 117),(R u65 Z225 65),(R u65 Z225 65)⟩,(R u32 Z1197 32),Z2224,Z3641⟩,⟨(R u65 Z449 65),Z1404,(R u63 Z2394 63),Z3848⟩,⟨(R Z719 u80 80),Z1746,(R (R Z2722 u55 55) u61 61),Z3957⟩,⟨Z970,(R (R (R Z2008 u104 104) u111 111) u119 119),(R u63 Z3269 63),Z4086⟩⟩,⟨⟨Z293,(R u29 Z1242 29),Z2250,Z3724⟩,⟨Z520,(R Z1445 u96 96),Z2499,Z3895⟩,⟨(R u32 Z793 32),Z1791,(R u40 Z2875 40),Z3999⟩,⟨(R u29 Z1025 29),Z2064,Z3384,Z4105⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4127 u109 109),Z88,Z88⟩,(R u82 Z1103 82),(R u34 Z2134 34),Z3539⟩,⟨(R u79 Z341 79),(R u82 Z1322 82),Z2281,Z3787⟩,⟨(R u79 Z557 79),(R u32 Z1620 32),(R (R Z2620 u55 55) u59 59),Z3923⟩,⟨(R u82 Z907 82),Z1866,(R u126 Z3003 126),(R Z4024 u109 109)⟩⟩,⟨⟨⟨Z172,Z4145,Z172,Z172⟩,Z1167,Z2192,Z3613⟩,⟨(R u1 Z417 1),Z1375,(R Z2354 u62 62),Z3823⟩,⟨(R u29 Z638 29),(R u34 Z1719 34),Z2679,Z3943⟩,⟨Z941,(R u98 Z1937 98),(R (R Z3119 u123 123) u128 128),Z4043⟩⟩,⟨⟨(R u65 Z233 65),Z1211,Z2229,Z3661⟩,⟨Z459,(R u32 Z1412 32),(R u40 Z2446 40),Z3860⟩,⟨(R Z723 u80 80),Z1763,Z2756,Z3982⟩,⟨(R u18 Z981 18),(R u40 Z2015 40),(R u63 (R u32 Z3274 32) 63),Z4091⟩⟩,⟨⟨Z303,(R u29 Z1254 29),Z2255,Z3735⟩,⟨Z532,(R u29 Z1464 29),(R (R Z2539 u117 117) u121 121),Z3901⟩,⟨(R u32 Z797 32),Z1796,(R (R (R Z2906 u104 104) u119 119) u128 128),Z4004⟩,⟨(R u29 Z1038 29),Z2074,Z3439,(R Z4109 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4115,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R (R Z1074 u93 93) u117 117),Z2094,Z3488⟩,⟨Z316,(R u18 Z1290 18),Z2261,Z3746⟩,⟨Z542,Z1500,(R u34 (R u18 Z2561 18) 34),Z3909⟩,⟨(R u18 (R u1 Z840 1) 18),(R u40 (R u34 Z1810 34) 40),Z2920,Z4009⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4133,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1115 82),(R u98 Z2154 98),Z3572⟩,⟨(R u79 Z346 79),(R u82 Z1331 82),(R Z2299 u61 61),Z3799⟩,⟨Z575,(R u32 (R Z1630 u31 31) 32),(R (R Z2646 u119 119) u123 123),(R Z3930 u109 109)⟩,⟨(R u82 (R Z916 u66 66) 82),Z1882,Z3085,(R Z4029 u117 117)⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4150,(R u1 Z205 1),(R u1 Z205 1)⟩,(R (R Z1181 u95 95) u119 119),Z2205,Z3619⟩,⟨(R u65 Z434 65),(R (R Z1393 u95 95) u123 123),Z2370,Z3835⟩,⟨Z671,(R u98 Z1735 98),Z2691,Z3950⟩,⟨Z960,(R Z1955 u104 104),(R u126 (R u125 Z3209 125) 126),Z4048⟩⟩,⟨⟨Z275,Z1224,Z2235,Z3703⟩,⟨Z498,Z1429,Z2458,Z3880⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),Z1769,(R u126 Z2794 126),Z3992⟩,⟨(R u82 Z1000 82),(R u40 Z2021 40),Z3327,Z4096⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4119 u117 117),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u18 Z1081 18),Z2117,Z3495⟩,⟨Z329,(R u18 Z1299 18),Z2267,Z3763⟩,⟨Z546,(R u29 Z1506 29),(R u98 (R u82 Z2587 82) 98),Z3914⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1829 98),(R (R Z2938 u59 59) u61 61),Z4013⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4137,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1130,Z2166,Z3578⟩,⟨Z382,Z1343,Z2330,Z3806⟩,⟨(R Z614 u80 80),(R u34 (R u1 Z1666 1) 34),Z2654,Z3934⟩,⟨Z926,(R u34 Z1910 34),(R Z3094 u59 59),Z4036⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4156,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u32 Z1190 32),(R (R Z2221 u111 111) u123 123),Z3635⟩,⟨(R u65 Z443 65),(R u32 Z1400 32),(R u63 Z2385 63),Z3842⟩,⟨Z704,(R u98 Z1740 98),Z2707,Z3954⟩,⟨Z964,Z1997,(R (R u126 Z3229 126) u128 128),(R Z4083 u109 109)⟩⟩,⟨⟨Z282,Z1235,Z2242,Z3719⟩,⟨Z512,(R Z1441 u96 96),(R (R (R (R Z2486 u80 80) u104 104) u111 111) u128 128),Z3884⟩,⟨Z790,Z1780,Z2859,Z3996⟩,⟨(R u82 Z1011 82),(R u40 Z2029 40),Z3337,Z4100⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4124 u109 109),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 Z1088 18),(R u34 Z2128 34),Z3521⟩,⟨(R u79 Z335 79),Z1311,Z2271,Z3774⟩,⟨Z554,(R u32 Z1617 32),(R (R Z2615 u55 55) u59 59),Z3920⟩,⟨(R u82 Z902 82),Z1852,Z2981,Z4021⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4142,(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R Z1154 u31 31) u55 55),Z2179,Z3589⟩,⟨(R (R Z405 u80 80) u104 104),(R (R Z1366 u31 31) u59 59),Z2338,Z3813⟩,⟨Z625,(R u98 (R u65 Z1692 65) 98),Z2671,Z3938⟩,⟨Z937,(R u40 (R u34 Z1918 34) 40),Z3113,(R Z4040 u109 109)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4162 u121 121),(R u65 Z227 65),(R u65 Z227 65)⟩,(R u32 Z1199 32),Z2226,Z3642⟩,⟨(R u65 Z450 65),(R u32 Z1406 32),(R u63 Z2396 63),Z3849⟩,⟨(R Z720 u80 80),Z1751,(R (R Z2724 u55 55) u61 61),(R Z3958 u121 121)⟩,⟨(R u18 Z971 18),(R (R (R Z2009 u104 104) u111 111) u119 119),(R u63 Z3270 63),Z4088⟩⟩,⟨⟨(R Z296 u66 66),Z1245,Z2252,Z3725⟩,⟨Z521,(R Z1446 u96 96),Z2511,Z3896⟩,⟨(R u32 Z794 32),Z1792,(R u40 Z2878 40),Z4000⟩,⟨Z1027,Z2065,Z3388,Z4106⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R (R Z4128 u109 109) u117 117),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1107 82),(R u98 Z2145 98),Z3540⟩,⟨Z342,(R u82 Z1323 82),Z2283,Z3789⟩,⟨Z558,(R u32 Z1623 32),Z2630,Z3926⟩,⟨(R u82 Z909 82),Z1867,(R u126 Z3004 126),Z4025⟩⟩,⟨⟨⟨Z185,Z4146,Z185,Z185⟩,(R Z1176 u95 95),(R Z2193 u59 59),Z3614⟩,⟨(R u1 Z420 1),(R Z1388 u95 95),(R Z2355 u62 62),Z3826⟩,⟨(R Z640 u15 15),(R u34 (R Z1729 u2 2) 34),Z2680,Z3944⟩,⟨Z948,(R u98 Z1938 98),(R (R Z3120 u123 123) u128 128),Z4044⟩⟩,⟨⟨(R u65 Z237 65),Z1212,Z2230,Z3670⟩,⟨Z469,(R u32 Z1413 32),Z2448,Z3861⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),Z1764,Z2757,Z3983⟩,⟨(R u18 Z983 18),(R u40 Z2016 40),Z3317,Z4092⟩⟩,⟨⟨Z304,Z1259,Z2256,Z3737⟩,⟨(R Z533 u15 15),(R (R (R u29 Z1469 29) u31 31) u61 61),Z2541,Z3905⟩,⟨Z830,Z1799,(R (R Z2907 u119 119) u128 128),Z4005⟩,⟨Z1039,Z2076,Z3441,Z4110⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4116,(R u65 Z24 65),(R u65 Z24 65)⟩,(R (R Z1075 u93 93) u117 117),(R (R Z2111 u109 109) u121 121),Z3489⟩,⟨Z319,(R u18 Z1293 18),Z2262,Z3756⟩,⟨(R u79 Z543 79),(R u32 (R u29 Z1501 29) 32),(R u98 (R u82 Z2577 82) 98),Z3911⟩,⟨(R u82 (R u65 Z859 65) 82),(R u40 (R u34 Z1811 34) 40),(R (R Z2933 u59 59) u61 61),Z4010⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4134,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z1121 82),(R u98 Z2157 98),Z3574⟩,⟨Z349,(R u82 Z1334 82),(R Z2300 u61 61),Z3800⟩,⟨Z587,(R u32 (R Z1631 u31 31) 32),Z2647,Z3931⟩,⟨Z917,(R (R Z1903 u109 109) u117 117),Z3086,Z4030⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4153 u117 117),(R u1 Z206 1),(R u1 Z206 1)⟩,Z1182,Z2211,Z3620⟩,⟨(R u65 Z437 65),Z1394,(R u126 Z2371 126),Z3837⟩,⟨Z694,(R u98 Z1736 98),Z2696,(R Z3951 u109 109)⟩,⟨Z961,Z1958,(R u126 (R u125 Z3211 125) 126),Z4080⟩⟩,⟨⟨Z276,Z1227,Z2236,Z3704⟩,⟨Z504,Z1430,(R (R (R Z2482 u104 104) u111 111) u128 128),Z3881⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z1777,Z2795,Z3993⟩,⟨(R u82 Z1007 82),(R u40 Z2025 40),Z3328,(R Z4097 u121 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4120,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z1082 18),(R u34 Z2119 34),Z3496⟩,⟨(R u79 Z331 79),(R u18 Z1302 18),Z2268,Z3764⟩,⟨Z548,(R u126 Z1545 126),Z2594,(R Z3915 u121 121)⟩,⟨(R u18 Z890 18),(R u98 Z1839 98),Z2965,Z4014⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4138 u121 121),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1141,Z2170,Z3579⟩,⟨(R (R Z401 u80 80) u104 104),Z1349,Z2331,Z3808⟩,⟨(R Z616 u80 80),(R u34 (R u1 Z1668 1) 34),Z2655,(R Z3935 u117 117)⟩,⟨Z934,(R u34 Z1911 34),(R Z3096 u59 59),Z4037⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4158 u117 117),(R u1 Z213 1),(R u1 Z213 1)⟩,(R u32 Z1191 32),(R (R Z2222 u111 111) u123 123),Z3637⟩,⟨(R u65 Z446 65),(R u32 Z1401 32),(R u63 Z2388 63),Z3845⟩,⟨Z706,(R u98 Z1742 98),Z2719,Z3955⟩,⟨Z966,(R (R (R Z2005 u104 104) u111 111) u119 119),(R u63 Z3235 63),(R Z4084 u109 109)⟩⟩,⟨⟨Z287,(R u29 Z1236 29),Z2247,Z3721⟩,⟨Z515,(R Z1442 u96 96),(R (R (R Z2487 u80 80) u104 104) u128 128),Z3885⟩,⟨(R u32 Z791 32),Z1789,(R u40 Z2871 40),(R Z3997 u109 109)⟩,⟨(R u82 Z1012 82),(R u40 Z2030 40),Z3339,Z4103⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4125 u109 109),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u18 Z1089 18),(R u34 Z2131 34),Z3536⟩,⟨Z336,(R u82 Z1316 82),Z2273,Z3784⟩,⟨(R u79 Z555 79),(R u32 Z1618 32),(R (R Z2616 u55 55) u59 59),Z3921⟩,⟨(R u82 Z903 82),Z1854,(R Z2990 u62 62),Z4022⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4143 u117 117),(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R Z1155 u31 31) u55 55),Z2185,Z3591⟩,⟨Z406,(R (R Z1367 u31 31) u59 59),Z2342,Z3816⟩,⟨(R u29 Z628 29),(R u98 (R u65 Z1694 65) 98),Z2673,Z3941⟩,⟨Z938,(R u34 Z1922 34),Z3117,Z4041⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4163,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u32 Z1200 32),Z2227,Z3644⟩,⟨(R u65 Z452 65),(R u32 Z1407 32),(R u63 Z2399 63),Z3854⟩,⟨(R Z721 u80 80),Z1752,(R (R Z2726 u55 55) u61 61),Z3959⟩,⟨(R u18 Z972 18),(R (R Z2010 u111 111) u119 119),(R u63 (R u32 Z3271 32) 63),Z4089⟩⟩,⟨⟨(R Z298 u66 66),(R u29 Z1247 29),Z2253,Z3726⟩,⟨Z522,(R u29 Z1452 29),Z2512,Z3899⟩,⟨Z795,Z1794,(R Z2881 u55 55),Z4002⟩,⟨(R u29 Z1032 29),Z2067,Z3422,Z4107⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z4129 u109 109),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1109 82),(R u98 Z2148 98),Z3543⟩,⟨(R u79 Z343 79),(R u82 Z1325 82),Z2285,Z3791⟩,⟨Z562,(R u32 (R Z1627 u31 31) 32),(R (R Z2641 u119 119) u123 123),Z3927⟩,⟨(R u82 Z910 82),Z1868,(R u126 Z3010 126),Z4026⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z4147 u121 121),(R Z190 u66 66),(R Z190 u66 66)⟩,(R (R Z1177 u95 95) u119 119),(R Z2195 u59 59),Z3616⟩,⟨(R u1 Z421 1),(R (R Z1389 u95 95) u123 123),(R u126 Z2367 126),Z3829⟩,⟨(R u79 Z645 79),(R u98 Z1730 98),Z2681,Z3947⟩,⟨Z950,(R u98 Z1948 98),(R (R Z3122 u123 123) u128 128),(R Z4045 u117 117)⟩⟩,⟨⟨(R u65 Z238 65),Z1214,Z2231,Z3684⟩,⟨Z486,Z1418,(R u40 Z2449 40),Z3866⟩,⟨(R (R (R u79 Z772 79) u80 80) u111 111),Z1765,(R Z2778 u62 62),Z3984⟩,⟨(R u18 Z985 18),(R u40 Z2018 40),Z3318,(R Z4093 u117 117)⟩⟩,⟨⟨Z306,Z1264,Z2257,Z3738⟩,⟨(R Z534 u15 15),(R (R (R u29 Z1470 29) u31 31) u61 61),(R u34 (R u18 Z2551 18) 34),Z3906⟩,⟨(R u18 (R u1 Z833 1) 18),(R u40 (R u34 Z1800 34) 40),(R (R (R Z2909 u104 104) u119 119) u128 128),Z4006⟩,⟨(R u29 Z1043 29),Z2077,Z3451,(R Z4111 u121 121)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
