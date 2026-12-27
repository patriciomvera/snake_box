import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s2577436 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 133051376877596) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 12685025453) (lf 925769) (lf 68727329415253)) (node (node (lf 1140973575) (lf 1597541) (lf 1140973575) (lf 1140973575)) (lf 12685090997) (lf 5973401673) (lf 3350935)) (node (node (lf 14563877015) (lf 138554572243056) (lf 14563877015) (lf 14563877015)) (lf 4094124061) (lf 778319) (lf 3162439)) (node (lf 1417385) (lf 8486430125394151096454) (lf 1630361895557480490) (lf 3375481))) (node (node (node (lf 10134560903) (lf 1876003) (lf 10134560903) (lf 10134560903)) (lf 7583703057) (lf 120410953392339) (lf 9298262528114529304756)) (node (node (lf 1204243) (lf 13825253454) (lf 1204243) (lf 1204243)) (lf 101167352135846) (lf 136903761928345) (lf 3277083)) (node (lf 14698127515) (lf 139100905971869) (lf 827491) (lf 3211609)) (node (lf 127005875298439) (lf 50033081294923) (lf 68727060930637) (lf 3539327))) (node (node (node (lf 900812294115631238) (lf 13087719478) (lf 900812294115631238) (lf 900812294115631238)) (lf 63225878470707) (lf 7852466261) (lf 136905574121656)) (node (node (lf 7748434236364146507923) (lf 138552827412566) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3825541145) (lf 120410684874907) (lf 3440943)) (node (lf 10537361557) (lf 1630403) (lf 128108608643271) (lf 3424615)) (node (lf 11879653513) (lf 129207314768011) (lf 1925351) (lf 138548129792016))) (node (node (node (lf 13624500363) (lf 119859250413626) (lf 13624500363) (lf 13624500363)) (lf 8929061901273753084066) (lf 12617996333166656897094) (lf 139104127525053)) (node (node (lf 10268893319) (lf 16242221170) (lf 10268893319) (lf 10268893319)) (lf 1414163272303001626) (lf 8389369885) (lf 3522875)) (node (lf 10470228112) (lf 47834058006599) (lf 136905372803303) (lf 3342701)) (node (lf 837764100167843978) (lf 1062970472097464460) (lf 1666395641519816786) (lf 136349643374616)))) (node (node (node (node (lf 1597575) (lf 12215148598) (lf 1597575) (lf 1597575)) (lf 3288686631) (lf 1728595) (lf 112434528969722038816768052)) (node (node (lf 9961593089371192508422) (lf 15704342595) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 1499191) (lf 8120901717) (lf 3514795)) (node (lf 7969822186296669536392) (lf 68723570860061) (lf 761945) (lf 3293515)) (node (lf 1876141) (lf 7047028807) (lf 130307900334251) (lf 3187075))) (node (node (node (lf 11208351879) (lf 15704342563) (lf 11208351879) (lf 11208351879)) (lf 132503030833297) (lf 120410953375891) (lf 66528306077753)) (node (node (lf 5570224147) (lf 131955220676686) (lf 5570224147) (lf 5570224147)) (lf 100617260679318) (lf 1794139) (lf 3178789)) (node (lf 120409073885339) (lf 1135011022429847708) (lf 1876195) (lf 3244381)) (node (lf 1384489) (lf 58829174300683) (lf 110016824881924623227781164) (lf 100065222246416))) (node (node (node (lf 1812062219) (lf 12214640694) (lf 1812062219) (lf 1812062219)) (lf 92487031301390908245950482) (lf 14832804051) (lf 1121530463204868280)) (node (node (lf 1237015) (lf 128657491050586) (lf 1237015) (lf 1237015)) (lf 136901614297269) (lf 990912328639266970) (lf 3277107)) (node (lf 14832607389) (lf 11953940565911115726914) (lf 15504007335) (lf 3211625)) (node (lf 15637749897) (lf 1679437) (lf 1974385) (lf 100065759117336))) (node (node (node (lf 86321394720907) (lf 128655343566906) (lf 86321394720907) (lf 86321394720907)) (lf 3825639475) (lf 119311441748167) (lf 139104060407996)) (node (node (lf 118209782161559) (lf 16913309820) (lf 118209782161559) (lf 118209782161559)) (lf 103916399648923) (lf 139103053766861) (lf 3408193)) (node (lf 417827) (lf 56630151012359) (lf 136905372803273) (lf 3457393)) (node (lf 1417261) (lf 43435743043599) (lf 134706483716307) (lf 100066027552796)))) (node (node (node (node (lf 1335443) (lf 1335363) (lf 1335443) (lf 1335443)) (lf 166029477363726) (lf 63227623530515) (lf 136905641320661)) (node (node (lf 113809185431687) (lf 16241279043) (lf 113809185431687) (lf 113809185431687)) (lf 1396146674501828630) (lf 8120901657) (lf 3162383)) (node (lf 32437539397643) (lf 8389107757) (lf 106993846205060452603936802) (lf 3211601)) (node (lf 3691323431) (lf 14564270279) (lf 15772246187) (lf 3416479))) (node (node (node (lf 13356032135) (lf 16241279011) (lf 13356032135) (lf 13356032135)) (lf 131953275011216) (lf 8043744303020015894674) (lf 1693419988130267192)) (node (node (lf 12013707411) (lf 119861129461846) (lf 12013707411) (lf 12013707411)) (lf 3825655849) (lf 50033349713947) (lf 3309861)) (node (lf 14698111115) (lf 21475328056) (lf 1892455) (lf 3440993)) (node (lf 3825606697) (lf 120410416455883) (lf 139104396091597) (lf 117657408552976))) (node (node (node (lf 5033385995) (lf 131953610063926) (lf 5033385995) (lf 5033385995)) (lf 133602945179827) (lf 14564368533) (lf 68727329235005)) (node (node (lf 47830433718279) (lf 138553095848026) (lf 47830433718279) (lf 47830433718279)) (lf 136901614280857) (lf 6241869901) (lf 3424567)) (node (lf 1269903) (lf 1679561) (lf 66528037642343) (lf 3391851)) (node (lf 7181017131) (lf 893005) (lf 1657386792527921200) (lf 113259898847256))) (node (node (node (lf 112711552868493) (lf 138550948364346) (lf 112711552868493) (lf 112711552868493)) (lf 3825639445) (lf 118761685926086) (lf 3162371)) (node (node (lf 12282159239) (lf 136354877866086) (lf 12282159239) (lf 12282159239)) (lf 103366643826858) (lf 139103053652125) (lf 3522881)) (node (lf 1466531) (lf 113812943986823) (lf 9150634525732254580904) (lf 3391859)) (node (lf 4094042157) (lf 13893165199) (lf 134156727894194) (lf 113260167282716)))) (node (node (node (node (lf 1543626759) (lf 14362001443) (lf 1543626759) (lf 1543626759)) (lf 401453) (lf 63228026183699) (lf 139104933028053)) (node (node (lf 927820697673220230) (lf 16912449603) (lf 927820697673220230) (lf 927820697673220230)) (lf 101717107957911) (lf 136903762043081) (lf 3162391)) (node (lf 10404368996933625331722) (lf 139100906021045) (lf 8634112179769926238370) (lf 3359063)) (node (lf 6912532487) (lf 14564270217) (lf 68727060930667) (lf 3408255))) (node (node (node (lf 110511187370119) (lf 16912449571) (lf 110511187370119) (lf 110511187370119)) (lf 63225610018867) (lf 1744981) (lf 136905641238713)) (node (node (lf 14161207443) (lf 128657222615126) (lf 14161207443) (lf 14161207443)) (lf 66524279136297) (lf 12765570287405265141786) (lf 3162411)) (node (lf 8043618171440365453450) (lf 581699) (lf 1612345848116297766) (lf 3162467)) (node (lf 12416524455) (lf 120410282221707) (lf 9298226494919463764140) (lf 128652524994576))) (node (node (node (lf 11476787339) (lf 12482797626) (lf 11476787339) (lf 11476787339)) (lf 133603213631667) (lf 1761367) (lf 1711436585662906428)) (node (node (lf 10256777027746147745798) (lf 15705350250) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 1531963) (lf 8389369941) (lf 3391803)) (node (lf 1286297) (lf 1876173) (lf 66527500754985) (lf 3539307)) (node (lf 90068884532266470469812234) (lf 13758980237) (lf 132506990739632) (lf 126454038577176))) (node (node (node (lf 918828892453707914) (lf 14362894422) (lf 918828892453707914) (lf 918828892453707914)) (lf 12416622771) (lf 118761685827734) (lf 3260675)) (node (node (lf 7896026202252887867526) (lf 136355146301546) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 102816283967642) (lf 1135028616763637916) (lf 3227973)) (node (lf 10773348927599370633250) (lf 118211393151111) (lf 59930565173291) (lf 3277173)) (node (lf 11879686315) (lf 925775) (lf 2007157) (lf 15369207836))))) (node (node (node (node (node (lf 1138823) (lf 136349911810076) (lf 1138823) (lf 1138823)) (lf 15906349229) (lf 598033) (lf 68727329415221)) (node (node (lf 5301739535) (lf 1876163) (lf 5301739535) (lf 5301739535)) (lf 16443187381) (lf 8120901719) (lf 3416479)) (node (node (lf 14563877013) (lf 136355683172466) (lf 14563877013) (lf 14563877013)) (lf 8389107771) (lf 6376087639) (lf 3211591)) (node (lf 1482921) (lf 8486466154191170060422) (lf 15906726115) (lf 3408249))) (node (node (node (lf 11208302727) (lf 1335397) (lf 11208302727) (lf 11208302727)) (lf 7583703085) (lf 133605092925651) (lf 9298276040562678857908)) (node (node (lf 3422724115) (lf 15369617486) (lf 3422724115) (lf 3422724115)) (lf 101167352135830) (lf 1117012018962530504) (lf 3293467)) (node (lf 120407060603027) (lf 139100905906333) (lf 860261) (lf 3359067)) (node (lf 819747502366670982) (lf 58829174317131) (lf 68727060930605) (lf 83572547584016))) (node (node (node (lf 900812294652502150) (lf 113261912113206) (lf 900812294652502150) (lf 900812294652502150)) (lf 63225610002451) (lf 5973385237) (lf 136905573990584)) (node (node (lf 954862087250813074) (lf 14630559834) (lf 954862087250813074) (lf 954862087250813074)) (lf 8120639529) (lf 120960977617098) (lf 3457327)) (node (lf 14832345243) (lf 1663171) (lf 15638257863) (lf 3457383)) (node (lf 15637815465) (lf 8043708269824413548682) (lf 1925327) (lf 85772107743256))) (node (node (node (lf 7453250302387237781643) (lf 12483076154) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 8929043885775664726162) (lf 12617996333166656897046) (lf 139104597410012)) (node (node (lf 12282175639) (lf 16643981413) (lf 12282175639) (lf 12282175639)) (lf 1414163272302936090) (lf 105181121517887267174711324) (lf 3277117)) (node (lf 1335331) (lf 56630687899719) (lf 136904835915977) (lf 3285391)) (node (lf 1053944578930204834) (lf 1695823) (lf 1666395641519816754) (lf 138548666662936)))) (node (node (node (node (lf 1204363) (lf 12482723875) (lf 1204363) (lf 1204363)) (lf 3288686607) (lf 50033618231379) (lf 112434676543674628493180980)) (node (node (lf 9731956875) (lf 15705071722) (lf 9731956875) (lf 9731956875)) (lf 31339772796967) (lf 5973385241) (lf 3547567)) (node (lf 1269787) (lf 4094074909) (lf 193520355475544) (lf 3457359)) (node (lf 1876149) (lf 729161) (lf 130307900137643) (lf 3219847))) (node (node (node (lf 13355835527) (lf 15704809578) (lf 13355835527) (lf 13355835527)) (lf 132503030800529) (lf 133605092909203) (lf 66528305946681)) (node (node (lf 3422773267) (lf 133054732320846) (lf 3422773267) (lf 3422773267)) (lf 1515577) (lf 51133398278219) (lf 3195173)) (node (lf 12550627475) (lf 1135011022027194524) (lf 1908965) (lf 3318163)) (node (lf 3288670247) (lf 58829979607051) (lf 139104396091627) (lf 102264245534736))) (node (node (node (lf 2885804043) (lf 15369420854) (lf 2885804043) (lf 2885804043)) (lf 92487031319405306755432466) (lf 16443416787) (lf 2072701)) (node (node (lf 30238247673875) (lf 131956025983066) (lf 30238247673875) (lf 30238247673875)) (lf 101717107875993) (lf 120410617757850) (lf 3326259)) (node (lf 121508719730837) (lf 1646787) (lf 15503777959) (lf 3309929)) (node (lf 8560118009301034123400) (lf 630859) (lf 62129722695729) (lf 102264782405656))) (node (node (node (lf 95117487743115) (lf 131953878499386) (lf 95117487743115) (lf 95117487743115)) (lf 4094074931) (lf 119311441748119) (lf 1139544861982818492)) (node (node (lf 12282159251) (lf 128658296356966) (lf 12282159251) (lf 12282159251)) (lf 103916399583387) (lf 121510733389981) (lf 3440961)) (node (lf 811043) (lf 56630687883271) (lf 136905372803241) (lf 3482023)) (node (lf 3288703019) (lf 12322848423038629232654) (lf 134706483585203) (lf 102265050841116)))) (node (node (node (node (lf 1597587) (lf 1597603) (lf 1597587) (lf 1597587)) (lf 166029477330958) (lf 63228026216531) (lf 136905641320629)) (node (node (lf 13892722831) (lf 16241942642) (lf 13892722831) (lf 13892722831)) (lf 1396146674501730326) (lf 103972048106303450790821912) (lf 3211535)) (node (lf 50031738724379) (lf 8389107741) (lf 106994141352965631956762658) (lf 3162451)) (node (lf 6912548903) (lf 15638012103) (lf 129207851638955) (lf 3539325))) (node (node (node (lf 7305658333200028598407) (lf 16241680498) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 131953274978448) (lf 8929188018558074372242) (lf 1693419988130136120)) (node (node (lf 14161191059) (lf 14362124374) (lf 14161191059) (lf 14161191059)) (lf 3825655833) (lf 12765570287955625001034) (lf 3326245)) (node (lf 14698373275) (lf 21475328048) (lf 57731273482279) (lf 3490145)) (node (lf 7046832169) (lf 129206509478091) (lf 139104396091565) (lf 119856431841296))) (node (node (node (lf 10403029131) (lf 133053121708086) (lf 10403029131) (lf 10403029131)) (lf 102816485367955) (lf 16443482325) (lf 68726792364093)) (node (node (lf 47832447000599) (lf 15435874405) (lf 47832447000599) (lf 47832447000599)) (lf 136901614182553) (lf 8389369947) (lf 3473719)) (node (lf 1237135) (lf 1745097) (lf 62129454243913) (lf 3441003)) (node (lf 3959775243) (lf 630797) (lf 16175177961) (lf 117657945423896))) (node (node (node (lf 112711552966797) (lf 13825065027) (lf 112711552966797) (lf 112711552966797)) (lf 7852204085) (lf 972895731106496662) (lf 3187075)) (node (node (lf 14429642887) (lf 138553901154406) (lf 14429642887) (lf 14429642887)) (lf 103366643826842) (lf 1135028616763703500) (lf 3547567)) (node (lf 1859747) (lf 127008023060679) (lf 9150666052578913616040) (lf 3424627)) (node (lf 3288702989) (lf 113813011087502) (lf 134156727763122) (lf 117658213859356)))) (node (node (node (node (lf 2617368583) (lf 14362632278) (lf 2617368583) (lf 2617368583)) (lf 401449) (lf 102157552558725185994768402) (lf 139104933028021)) (node (node (lf 1187857) (lf 16913031292) (lf 1187857) (lf 1187857)) (lf 101717107859607) (lf 119311441666201) (lf 3293463)) (node (lf 10537361555) (lf 103916399599773) (lf 8929260084949279064226) (lf 3424599)) (node (lf 88859811120682653817520134) (lf 15638012041) (lf 62129722712141) (lf 3441023))) (node (node (node (lf 92919001391241) (lf 16912769148) (lf 92919001391241) (lf 92919001391241)) (lf 63225878454323) (lf 5973385299) (lf 136905641107641)) (node (node (lf 12013756563) (lf 131955757547606) (lf 12013756563) (lf 12013756563)) (lf 66524279136281) (lf 121510733439179) (lf 3309867)) (node (lf 1286173) (lf 614467) (lf 1612345848116068390) (lf 3342691)) (node (lf 11342766217) (lf 129207314800843) (lf 1974507) (lf 131951059927056))) (node (node (node (lf 13624270987) (lf 13087752250) (lf 13624270987) (lf 13624270987)) (lf 133602945163411) (lf 48934106587207) (lf 1711436585126035516)) (node (node (lf 10268893331) (lf 16107044965) (lf 10268893331) (lf 10268893331)) (lf 33539064487979) (lf 6241820701) (lf 3440955)) (node (lf 1286289) (lf 1876181) (lf 108807456308923179341512744) (lf 3178861)) (node (lf 102815948431499) (lf 15906611405) (lf 1990771) (lf 128653061865496))) (node (node (node (lf 918828892453732493) (lf 14630469699) (lf 918828892453732493) (lf 918828892453732493)) (lf 12685058227) (lf 118211594469526) (lf 3285391)) (node (node (lf 1253401) (lf 138554169589866) (lf 1253401) (lf 1253401)) (lf 1548349) (lf 1135028616360984732) (lf 3260741)) (node (lf 1384611) (lf 127007486173319) (lf 1630362445917470794) (lf 3309941)) (node (lf 12684992683) (lf 647185) (lf 68727597867123) (lf 126454307012636))))) (node (node (node (node (node (lf 1204359) (lf 138548935098396) (lf 1204359) (lf 1204359)) (lf 15906218125) (lf 925713) (lf 68727597867093)) (node (node (lf 5301723147) (lf 15435874371) (lf 5301723147) (lf 5301723147)) (lf 12685058197) (lf 5973401625) (lf 3449251)) (node (node (lf 14564139161) (lf 138554706460786) (lf 14564139161) (lf 14564139161)) (lf 33539064504349) (lf 6376087631) (lf 3162443)) (node (lf 1876137) (lf 1646665) (lf 15906726091) (lf 3424633))) (node (node (node (lf 13355786375) (lf 15435874339) (lf 13355786375) (lf 13355786375)) (lf 3288670225) (lf 133605361361107) (lf 2039929)) (node (node (lf 1812127763) (lf 126457662455886) (lf 1812127763) (lf 1812127763)) (lf 828762948696850582) (lf 977398781112287384) (lf 3490077)) (node (lf 102814874558603) (lf 851282596235411612) (lf 893029) (lf 3391835)) (node (lf 1035927981128999074) (lf 58829979639883) (lf 110016382146554406048989228) (lf 85771570872336))) (node (node (node (lf 900812294652559497) (lf 117659958689846) (lf 900812294652559497) (lf 900812294652559497)) (lf 63225878437907) (lf 7852499029) (lf 1121530463204868280)) (node (node (lf 954862087519248530) (lf 15369715802) (lf 954862087519248530) (lf 954862087519248530)) (lf 8120639513) (lf 120960977617050) (lf 3522863)) (node (lf 121508719730843) (lf 1728707) (lf 128108608413863) (lf 3539303)) (node (lf 12416524425) (lf 8634004080183119200394) (lf 1892559) (lf 10200834072))) (node (node (node (lf 1155085) (lf 15369453626) (lf 1155085) (lf 1155085)) (lf 8929061900174174208146) (lf 12617996333166656798742) (lf 139104597409980)) (node (node (lf 14429659287) (lf 16644874360) (lf 14429659287) (lf 14429659287)) (lf 1414162721943142426) (lf 139103053766869) (lf 3350935)) (node (lf 319523) (lf 56630687948871) (lf 136904835915945) (lf 3375473)) (node (lf 1053936882281627786) (lf 5302214727) (lf 1666395641519685682) (lf 10469269532)))) (node (node (node (node (lf 1335435) (lf 12483584058) (lf 1335435) (lf 1335435)) (lf 2886000655) (lf 63227757764691) (lf 112434676557187076642734132)) (node (node (lf 113809185431691) (lf 16107044931) (lf 113809185431691) (lf 113809185431691)) (lf 31339772796951) (lf 8120901705) (lf 3383707)) (node (lf 32437539397651) (lf 8389107765) (lf 1859683) (lf 3490127)) (node (lf 1026919682631073954) (lf 860233) (lf 15772442827) (lf 3375485))) (node (node (node (lf 11208417415) (lf 16107044899) (lf 11208417415) (lf 11208417415)) (lf 97318323159184) (lf 133605361344659) (lf 66527500640313)) (node (node (lf 5570256915) (lf 136353267253326) (lf 5570256915) (lf 5570256915)) (lf 3825655861) (lf 51133398278171) (lf 3227941)) (node (lf 14698111123) (lf 4094107697) (lf 1941733) (lf 3375457)) (node (lf 3825541159) (lf 99739700883462732043010058) (lf 139104127639757) (lf 13087408144))) (node (node (node (lf 5033287691) (lf 126456051843126) (lf 5033287691) (lf 5033287691)) (lf 102816619602099) (lf 14832836821) (lf 68727329366109)) (node (node (lf 47830433718291) (lf 133055537627226) (lf 47830433718291) (lf 47830433718291)) (lf 136901614297257) (lf 1810525) (lf 3359031)) (node (lf 8117414155484147122316) (lf 1679555) (lf 1044962122311188646) (lf 3342697)) (node (lf 1400875) (lf 7315497035) (lf 7584194609) (lf 10201096216))) (node (node (node (lf 95118293049483) (lf 133053390143546) (lf 95118293049483) (lf 95118293049483)) (lf 7852171315) (lf 119311441649815) (lf 1139544861982818492)) (node (node (lf 14429642899) (lf 131956831289446) (lf 14429642899) (lf 14429642899)) (lf 102816351084699) (lf 139103053766813) (lf 3473729)) (node (lf 1368227) (lf 98531217785703672605851654) (lf 136904835670185) (lf 3539313)) (node (lf 4094009387) (lf 113813078204559) (lf 133605898215603) (lf 10469531676)))) (node (node (node (node (lf 873787397950750854) (lf 13825064995) (lf 873787397950750854) (lf 873787397950750854)) (lf 166029074677774) (lf 50033618214931) (lf 139104664576213)) (node (node (lf 13892706443) (lf 16643981379) (lf 13892706443) (lf 13892706443)) (lf 1396146124410372118) (lf 136903762043093) (lf 3244303)) (node (lf 50031738707987) (lf 95509714816837451367415836) (lf 106994141370980030466244642) (lf 3277139)) (node (lf 3691307015) (lf 13490512009) (lf 1062978719843958954) (lf 3359103))) (node (node (node (lf 84122371432583) (lf 16643981347) (lf 84122371432583) (lf 84122371432583)) (lf 1466419) (lf 8929206032956583854226) (lf 1693419987324829752)) (node (node (lf 10403111059) (lf 15369683030) (lf 10403111059) (lf 10403111059)) (lf 8120639543) (lf 12765570287955625000986) (lf 3162407)) (node (lf 120409073868947) (lf 21475295280) (lf 57731273252903) (lf 3514795)) (node (lf 7046897705) (lf 113813212455051) (lf 139104127393965) (lf 15369109520))) (node (node (node (lf 11476770955) (lf 136351656640566) (lf 11476770955) (lf 11476770955)) (lf 133603213615283) (lf 14832803989) (lf 1711436585663037532)) (node (node (lf 47832446984211) (lf 15436914790) (lf 47832446984211) (lf 47832446984211)) (lf 833265998702641304) (lf 6241869853) (lf 3522871)) (node (lf 10403111055) (lf 1876169) (lf 62129454243881) (lf 3457387)) (node (lf 7181131819) (lf 14832738507) (lf 16175177905) (lf 119856968712216))) (node (node (node (lf 774704907479523466) (lf 13826023502) (lf 774704907479523466) (lf 774704907479523466)) (lf 4094074901) (lf 118761685926038) (lf 3195139)) (node (node (lf 14429905047) (lf 131957099724906) (lf 14429905047) (lf 14429905047)) (lf 103366643761306) (lf 995415378645057692) (lf 3178821)) (node (lf 368681) (lf 118210990497927) (lf 1925227) (lf 3473779)) (node (lf 7315267629) (lf 647245) (lf 1099011914909499570) (lf 119857237147676)))) (node (node (node (node (lf 4764852231) (lf 14630469667) (lf 4764852231) (lf 4764852231)) (lf 401425) (lf 102158438002440724053245970) (lf 9298276040563618513076)) (node (node (lf 26939175854093) (lf 117661569302606) (lf 26939175854093) (lf 26939175854093)) (lf 100617327796375) (lf 136903762043033) (lf 3375385)) (node (lf 10537361547) (lf 139100906021037) (lf 8929278099347788546210) (lf 3490135)) (node (lf 100616656707719) (lf 1044953874296258696) (lf 62129722712109) (lf 3473791))) (node (node (node (lf 110511187435657) (lf 102266795671606) (lf 110511187435657) (lf 110511187435657)) (lf 63225475784723) (lf 6241820755) (lf 136904835801273)) (node (node (lf 14161240211) (lf 133055269191766) (lf 14161240211) (lf 14161240211)) (lf 3825639449) (lf 121510733439131) (lf 3359023)) (node (lf 10478164998020038606868) (lf 680003) (lf 1612345298024710182) (lf 3359079)) (node (lf 15637749927) (lf 120410416439435) (lf 1974503) (lf 133050571571216))) (node (node (node (lf 11476885643) (lf 113262180548666) (lf 11476885643) (lf 11476885643)) (lf 133603213598867) (lf 48934106587159) (lf 139104664527069)) (node (node (lf 100615582834835) (lf 16108003440) (lf 100615582834835) (lf 100615582834835)) (lf 33539064422427) (lf 8389369933) (lf 3473723)) (node (lf 1253521) (lf 1026937276964864194) (lf 108807751456828358694338600) (lf 3244397)) (node (lf 129205167038635) (lf 14832738445) (lf 64329148424243) (lf 131951596797976))) (node (node (node (lf 1171471) (lf 14631329882) (lf 1171471) (lf 1171471)) (lf 12148170901) (lf 1777753) (lf 3293443)) (node (node (lf 10330573028832560988180) (lf 133057014022256) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 4094124085) (lf 778331) (lf 3293509)) (node (lf 1417379) (lf 127008023044231) (lf 1630362445917470762) (lf 3342709)) (node (lf 11611234445) (lf 925773) (lf 66528306159701) (lf 128653330300956))))) (node (node (node (node (node (lf 1335431) (lf 12214255651) (lf 1335431) (lf 1335431)) (lf 8707709976289488486540) (lf 12396716463577138528272) (lf 68727597867061)) (node (node (lf 5301723143) (lf 15436636262) (lf 5301723143) (lf 5301723143)) (lf 16443220149) (lf 66526426882073) (lf 3482023)) (node (node (lf 119309428007049) (lf 138555109113976) (lf 119309428007049) (lf 119309428007049)) (lf 33539064438813) (lf 6376054863) (lf 3244363)) (node (lf 1482925) (lf 598087) (lf 15906726059) (lf 3449251))) (node (node (node (lf 10134610055) (lf 15436374118) (lf 10134610055) (lf 10134610055)) (lf 7583703081) (lf 133605361377491) (lf 66528306077785)) (node (node (lf 3422740499) (lf 128656685744206) (lf 3422740499) (lf 3422740499)) (lf 101167352037526) (lf 1117012018828214424) (lf 3522845)) (node (lf 120407060603019) (lf 1135011022429913244) (lf 958565) (lf 3490139)) (node (lf 1035920284480454790) (lf 50033081278475) (lf 110016824868412175078228012) (lf 10939924496))) (node (node (node (lf 1138699) (lf 119858981978166) (lf 1138699) (lf 1138699)) (lf 92484965266054652776169490) (lf 14564368595) (lf 136904768684216)) (node (node (lf 954862087519273109) (lf 126458467762266) (lf 954862087519273109) (lf 954862087519273109)) (lf 101717107974297) (lf 120960977551514) (lf 3162419)) (node (lf 14832345237) (lf 1859779) (lf 15504007367) (lf 3178857)) (node (lf 15637881001) (lf 8634058123378647646346) (lf 131957100691662) (lf 10939990040))) (node (node (node (lf 9887797121270329483274) (lf 126456320278586) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 1482805) (lf 12617996332616565440534) (lf 139104597278908)) (node (node (lf 100615582834823) (lf 16912449637) (lf 100615582834823) (lf 100615582834823)) (lf 103916399648939) (lf 121510733455517) (lf 3375425)) (node (lf 352291) (lf 47834057990151) (lf 128108608430249) (lf 3408241)) (node (lf 1053944578863022218) (lf 5302214671) (lf 1666395090623021106) (lf 10940022812)))) (node (node (node (node (lf 1597579) (lf 1597475) (lf 1597579) (lf 1597579)) (lf 166029477363750) (lf 63228026200147) (lf 139104933028083)) (node (node (lf 9731956871) (lf 16107724912) (lf 9731956871) (lf 9731956871)) (lf 1396146674501828646) (lf 5973286937) (lf 3244301)) (node (lf 50029725442067) (lf 4094009373) (lf 63229100089443) (lf 3539279)) (node (lf 1368103) (lf 7047159881) (lf 15772442795) (lf 3391869))) (node (node (node (lf 13355901063) (lf 16107462768) (lf 13355901063) (lf 13355901063)) (lf 131953275011240) (lf 8929206034056162730178) (lf 1693419988130267224)) (node (node (lf 5570453523) (lf 138552290541646) (lf 5570453523) (lf 5570453523)) (lf 31339772813337) (lf 51133398212635) (lf 3260709)) (node (lf 12550627467) (lf 175925887434800) (lf 2007269) (lf 3408225)) (node (lf 7046766631) (lf 99740291179273090748661770) (lf 139104127639725) (lf 113259361976336))) (node (node (node (lf 2885902347) (lf 128655075131446) (lf 2885902347) (lf 2885902347)) (lf 100617462112403) (lf 16443449557) (lf 68727329366077)) (node (node (lf 30238247673863) (lf 136354072559706) (lf 30238247673863) (lf 30238247673863)) (lf 136901614297241) (lf 6241869909) (lf 3408183)) (node (lf 1269911) (lf 1745091) (lf 1908841) (lf 3359083)) (node (lf 3959791659) (lf 761933) (lf 7584161841) (lf 13087473688))) (node (node (node (lf 112710479126669) (lf 136351925076026) (lf 112710479126669) (lf 112710479126669)) (lf 4094107701) (lf 118211661586583) (lf 3129438)) (node (node (lf 118209782145171) (lf 133056342933606) (lf 118209782145171) (lf 118209782145171)) (lf 846779546229620890) (lf 139103053717661) (lf 3506497)) (node (lf 1400995) (lf 118211393167559) (lf 8855486620552901755048) (lf 3359091)) (node (lf 7315234859) (lf 13893197967) (lf 134156727894226) (lf 13087506460)))) (node (node (node (node (lf 1105927) (lf 13825761358) (lf 1105927) (lf 1105927)) (lf 1450033) (lf 63227757748243) (lf 139104664576181)) (node (node (lf 13892706439) (lf 16644595832) (lf 13892706439) (lf 13892706439)) (lf 101717107957927) (lf 119311441764505) (lf 3293455)) (node (lf 50031738707979) (lf 103916399665309) (lf 133606435250403) (lf 3293523)) (node (lf 6912663591) (lf 15638143177) (lf 1941613) (lf 3383707))) (node (node (node (lf 92918464454791) (lf 16644333688) (lf 92918464454791) (lf 92918464454791)) (lf 32439284441139) (lf 8929206034056095482002) (lf 136905641238745)) (node (node (lf 12013723795) (lf 126458199326806) (lf 12013723795) (lf 12013723795)) (lf 31339772715033) (lf 12765570287955624935450) (lf 3326247)) (node (lf 120409073868939) (lf 1597507) (lf 1612345848116297798) (lf 3539297)) (node (lf 11879653543) (lf 129207314784459) (lf 8855504637150434525356) (lf 126453501706256))) (node (node (node (lf 13624254603) (lf 138550679928886) (lf 13624254603) (lf 13624254603)) (lf 102816619585683) (lf 16443416725) (lf 1711436585663037500)) (node (node (lf 47832446984199) (lf 15704342629) (lf 47832446984199) (lf 47832446984199)) (lf 1116994424494424216) (lf 68725718605853) (lf 3359035)) (node (lf 10335993998) (lf 1745101) (lf 66527500755017) (lf 3506539)) (node (lf 7181000715) (lf 15906480331) (lf 16175145137) (lf 10201374744))) (node (node (node (lf 918828891648401546) (lf 14362001475) (lf 918828891648401546) (lf 918828891648401546)) (lf 7852236853) (lf 972895731106496662) (lf 3227907)) (node (node (lf 118209782145159) (lf 133056611369066) (lf 118209782145159) (lf 118209782145159)) (lf 846779546229620890) (lf 1135028616763703452) (lf 3195205)) (node (lf 434221) (lf 127008023109831) (lf 59930565173323) (lf 3539315)) (node (lf 7315365933) (lf 647241) (lf 133605831098546) (lf 10469810204)))) (node (node (node (node (lf 4764917767) (lf 14631067738) (lf 4764917767) (lf 4764917767)) (lf 925745) (lf 102158438020455122562727954) (lf 9150688575524852891828)) (node (node (lf 792713258540826760) (lf 119860592590926) (lf 792713258540826760) (lf 792713258540826760)) (lf 828762948696850582) (lf 136903762026649) (lf 3162395)) (node (lf 12550643867) (lf 139100906021021) (lf 1876069) (lf 3539287)) (node (lf 127005875314855) (lf 1663051) (lf 68726792478765) (lf 3506559))) (node (node (node (lf 110512261243017) (lf 12214362166) (lf 110512261243017) (lf 110512261243017)) (lf 32439284424723) (lf 7852433491) (lf 136905574121688)) (node (node (lf 14161436819) (lf 136353804124246) (lf 14161436819) (lf 14161436819)) (lf 8120639541) (lf 121510733373595) (lf 3408175)) (node (lf 10478164998020038606860) (lf 811075) (lf 15638257891) (lf 3408231)) (node (lf 12416589993) (lf 129206509461643) (lf 1974479) (lf 136349106503696))) (node (node (node (lf 13624369291) (lf 117660227125306) (lf 13624369291) (lf 13624369291)) (lf 6863008549520194945170) (lf 47834326425623) (lf 139104664395965)) (node (node (lf 118207768879251) (lf 16241279077) (lf 118207768879251) (lf 118207768879251)) (lf 1414163272303001642) (lf 6241755165) (lf 3506491)) (node (lf 10537345169) (lf 1630279) (lf 108807751488355205353373736) (lf 3309933)) (node (lf 129205167022219) (lf 15906480269) (lf 63228563054643) (lf 133051108442136))) (node (node (node (lf 1140973579) (lf 1876035) (lf 1140973579) (lf 1140973579)) (lf 16443154611) (lf 5973401685) (lf 3326211)) (node (node (lf 12416393367) (lf 136355548954736) (lf 12416393367) (lf 12416393367)) (lf 4094124077) (lf 778327) (lf 3342661)) (node (lf 1482915) (lf 7896134315035445444742) (lf 1630362445917274154) (lf 3252619)) (node (lf 15906218155) (lf 630801) (lf 66528306159669) (lf 131951865233436))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x169a484c42708e1 0xfe4456490b8a4a 0xcfc29b490d91fe 0x5ac29c490f8672) (w 0x1e5c39e491182ca 0x244e3c386c08e7b 0x1f621f0c1fd07c1 0x245e2a889158922)) (q (w 0x1f7248cc7970dcd 0x1bc248dc8ff0922 0x245447846f18d16 0x24763c38784922b) (w 0x126c1ae491f8dd6 0x248e3cb86bc9243 0x1e163c287870e61 0x19ba492c5510c5d))) (q (q (w 0x1e02493c68d0f2a 0x1e5c3ca49298f2e 0x24b6337872d1257 0x1eda497c7970dad) (w 0x1ac2498c8ed080a 0x24ce0bc86fd0e56 0x1a1c3a149358692 0xa8a49cc53d126f)) (q (w 0x24ac3c0493b8372 0x249449ec66f1257 0x1af648c86bc927f 0x130a494c9290d99) (w 0xaac15149418776 0x1ab43bf875c9287 0x65c10745a78b4e 0x251e20287be928b)))) (q (q (q (w 0x1ffa4a4c21f0669 0x19ba4a5c8cb09aa 0xc043ff494d8f3e 0x13f427f88b0929f) (w 0x254e0ea821092a3 0x25560b8825d0029 0x1aa4363c7890d8d 0x55a124c1790492)) (q (w 0xad4147495781ea 0x256e181832e92b3 0x10a4aec2830c45 0x9e412f495f8046) (w 0x7ec0ff866492c3 0x259649786e692c7 0x17ca4b3c49d0c8d 0x206c00a49698c1e))) (q (q (w 0x1cd4399496b90f2 0x1c2a4b6c6ef0e67 0x1cd4386470b8ed6 0x1a1634286d08e1b) (w 0x25be3c787910dd1 0x1e5c39149718666 0x1b7a4b9c72d0e47 0x1e4436c46898d12)) (q (w 0x1a26344872692eb 0x207e43e881f0029 0x25de41d889b0029 0x203642d880d0029) (w 0x131a3cdc79b0cdd 0x24824bcc4e90762 0x25444f4497892e 0x1a1c3614921903e))))) (q (q (q (q (w 0x25f6376821312f7 0x25fe1a183450985 0x23424c0c4fd1189 0x1e5c366498389fa) (w 0x261648f86328d9b 0xa4c4c3c6cd0dcd 0x14b429786629313 0x1c6e3c3871a9317)) (q (w 0x5238cc7970e31 0x1e72404c8411012 0x1b0e33786c30ed6 0x1a2c362498d8426) (w 0x263e15a88be8d8b 0x13a41ae4991908a 0x211424188549327 0x265e3c8878e932b))) (q (q (w 0x1abc125867b0d91 0x22d440d818c8cf7 0x206e37a83488d93 0x2666296852f0cc9) (w 0x20ee474883b0319 0x1a060bc86810d65 0x9c61a482711265 0x17c2359c60f0c85)) (q (w 0x266e29489338a5e 0x207a4cec05905f1 0x25b4199499f89fa 0x268e09981569343) (w 0x11d24d2c4ff10bd 0x5c415449a78852 0x4ac40f49a982da 0x11ea4d5c133025e)))) (q (q (q (w 0x5e24d6c341068a 0x183c2f845a78b4e 0x25f64be8332935f 0x18fa392c7910e49) (w 0x158445b49b18c1e 0x244c36849b39176 0x244e15586428da3 0xa1422a814b0189)) (q (w 0xe0e1a08382936b 0x23bc4dbc413118d 0xc0c18088049373 0xccc48c87949377) (w 0x246618987958cde 0x26f643383010ff5 0x26fe400830110d9 0x27063fe831311f5))) (q (q (w 0x26a64d689a90029 0x205e43a88170029 0x17ba4e1c27d0189 0x69a4e2c5290a5e) (w 0x1cd43cf41a782da 0x14ac29786408f3f 0x37412b82a2938f 0x1da634387689393)) (q (w 0x1d3a4e5c5fb0c65 0x754171474f8f2e 0xcd24e7c309139b 0x102426549d1843a) (w 0x1e1c3b949d3873e 0x1dba4eac6db0ee7 0x1a2c3bb476f8f2e 0x8b60df822c8f2f)))))) (q (q (q (q (q (w 0x1eca0d2c1b90349 0x25bc19849d7880a 0x65c46349d98cb2 0x1e4436749db908e) (w 0x14b42dc49dd8ee2 0x9e414082f293bf 0x1e0e4cb878293c3 0xb824f1c6e70661)) (q (w 0xa3a4f2c33112ca 0x9040ea82150da2 0x27a63c4867093cf 0x27ae0bc80010d52) (w 0x1eca4f6c1d103ae 0x27be09989ab011e 0x1dc24f8c4910c65 0x24a414749f38f22))) (q (q (w 0x27d63b787809253 0x23e24fbc1d50429 0x1af419949f9856a 0x19c400049fb8422) (w 0x25d439f46718ce6 0x1cfe4cb87668ce7 0x17923b3c5f90cad 0x25ec10749fd8bf6)) (q (w 0x28063c886be93ff 0x52427d4a038db2 0x281e22484fa940b 0x282615982b50fc1) (w 0xcc44b2c96505c5 0x21ba506c3031417 0x14044554a0f83aa 0x284e28088429423)))) (q (q (q (w 0x22ba50ac5011159 0x4cc2624a178a02 0x13f4280889e9433 0x28760cb82929437) (w 0x85250fc24105c9 0x1a2c3704a21832e 0x1b862fd86588d17 0x55a4f8c2bb13e1)) (q (w 0x65c29e4a238192 0x5cc294851a944b 0x289e497878c8a37 0x1792514c6870da5) (w 0x22724eec28f13ba 0xad419a4a2b89fe 0x28be20288a8945b 0x198a518c5510c69))) (q (q (w 0xc044f24a338bf2 0x28d617d866693cb 0x16ac3314a378bf2 0x28ee12089e49473) (w 0x1ec251ec2b5112d 0x13944c94a3f880a 0x21d24c9c4c309cb 0x14045154a418a02)) (q (w 0x290e227861e9457 0xcc4522c9870521 0x279e0cb89e6948f 0x28ca3b8ca010ee1) (w 0xbd2500c5e10b2e 0x17e43334a33897a 0x4d42624a49899a 0x1dae3b587549497))))) (q (q (q (q (w 0xa1c3314a4d8dba 0x28a43a14a4f8cd2 0x28a629e828f0e87 0x19a433182870c3d) (w 0x14f43398a1e94a3 0x143c0cb81d514a7 0x295e12082e094ab 0x1d4252cc1d50afd)) (q (w 0x140440b47518f22 0xb8c526857c94b7 0x29762878580949b 0xb7a52fc5970cd1) (w 0x140442e4a618d16 0x25c27e892094c7 0xa3a490ca1b07c6 0x13f44304a65832e))) (q (q (w 0x29a6096812b14cf 0x2322535c4fd118d 0x114c3344a6d89fa 0xd0c1a284ca94df) (w 0x29ce28088a494e3 0x1c4a53ac2b51429 0x29de37a87138f12 0xeb437a87890e09)) (q (w 0x17ec45747058692 0x29ee1dd84ca94f3 0x29f610f821d0f75 0x132a53fc5990cb5) (w 0x1e1c3a04a81884e 0x1e1e49d81a68e83 0x24ee016803108f5 0xfca541c44d06b9)))) (q (q (q (w 0x179a542c0290062 0xa5428786d50f2e 0x2a1e01884788f2f 0x11d23b8c7710bcd) (w 0x4b40ab4a898722 0x113c1cc835c9517 0x2a361bc847a8733 0xaa2368c6d1041d)) (q (w 0x60416b4a8f846a 0x2a4e1ea84c49523 0x17ec31989f50bc9 0x2a56224835c93eb) (w 0x18fc32382830c41 0x83c299857c952f 0x1d9435f87550ba2 0x1b7434686830d0e))) (q (q (w 0x166417186d70db2 0x8c2341c1d50612 0xfca118c2330302 0x28042bd423388de) (w 0x1a362fc863e8d0f 0xb5236bc54f0c8d 0xed41f946d984f2 0x190c0e3856e8eab)) (q (w 0x1dac2bf4a018c7e 0x2a6e04983f29533 0xaa254ec1b9034d 0x1f1c00a4a9f8f0e) (w 0x27a437a47c78f9e 0x27aa37ac3490002 0x188a4f4c237047e 0x52550c65f050e))))))) (q (q (q (q (q (q (w 0x14bc54b417b82f6 0x14342f84aa38c7e 0x2a9e12c82a8954b 0x1762554c25905f1) (w 0x113c3314aab842e 0x2abe22384c2955b 0x2ac645d85071151 0x2ace45881130fe5)) (q (w 0x29f42df821d0f5d 0x65c3688294956b 0x2ade0cb87d88da3 0x2ae632f82870655) (w 0x229a28cc5290a31 0xe441bf4abb8a02 0x26864d0850a86ff 0x13de27b835709f1))) (q (q (w 0x131a27cc42708e9 0x17ba55ec4e9076e 0x10942628abf88a6 0x15b424c863e9583) (w 0x18fc0e386429587 0x2a26544847a838f 0x261e14889870669 0x27a33dc67b02f1)) (q (w 0x2a4c2654ac587ba 0x2b1e12c85f69527 0x24ae337892b0c65 0x24b42854ac98bf6) (w 0x2b3639287989597 0x134c567c66f0966 0xe9c37a4ad189fa 0x17c1e243a78742)))) (q (q (q (w 0xcc2569c4c50986 0x17ac30f4ad58626 0x26141984ad784fe 0x16e61ed85b8930b) (w 0xbe256cc13305e5 0x16642bd45938b26 0x105420586f495b7 0x9fc14382f08817)) (q (w 0x2b761bb847a882b 0x142a56fc4d3096d 0x17c2570c4b512e6 0xbec17a4ae384b2) (w 0x2b9e0ef8aa895cb 0x2ba637f83f70691 0x2b2a575c4910a15 0x1e7c38e4aed899a))) (q (q (w 0xd94232879f8cde 0x1e663cc866e95df 0x1e62578c4e11595 0x1954579c78f0f22) (w 0x67416582a695eb 0x2be62698aca95ef 0x142a37fc6ff0691 0x1cbe3c787910e5e)) (q (w 0x1c723c7c09502ad 0x77c4aa471d8e6a 0x2bee34587a08f23 0x196a57ec66f05ca) (w 0x2bfe18482e1144e 0x2c0639b86f115a9 0x1e8436ac6f30da9 0xaec581c66f0522))))) (q (q (q (q (w 0xbc23a4b0581a6 0xb3c3214b0788e2 0x2c2e18482e09613 0x2c36583838108e1) (w 0xa8c587c02d034d 0x60c5874b118542 0x2802587c2a10546 0x6fc1534b138bf2)) (q (w 0x1cc438d8462962b 0x184c12885f0962f 0x1be637c83489633 0x18fa58dc28705e5) (w 0x183c3314b1d8ac2 0x2c8631d82a2963f 0x1962591c1bd0add 0x3a42534b258bf2))) (q (q (w 0xd22593c47108f6 0xedc26146fd8dfa 0x17dc13f86229653 0x1e743374b2b8bde) (w 0x14f40d7855e8f3b 0x29dc1a441af8a6e 0x2cb624f864294ef 0x132a393c7350e4d)) (q (w 0x2bec3374b2f826e 0x2c06580850a95f7 0x12d257dcafb05c1 0x11c2566c66f159a) (w 0xacc19a4b3186ee 0xa8c01682a09667 0x146e1a3851a966b 0x270a4afc1bb12bd)))) (q (q (q (w 0x5cc28c49c38162 0x9960b882648a33 0x10c20d1c16d0345 0x14bc30f4431868a) (w 0x188629786208c3f 0x98a28ec1730a39 0xd1421a426382e2 0x7860b781e0886b)) (q (w 0x7920f1c16f03c5 0xd0c1e141e582de 0x10be1a2842e8787 0x10da219c3450865) (w 0xd041c04437868a 0x1876297861c8703 0x97a130c17104c1 0x14bc4ae425f82e2))) (q (q (w 0x188e297862292bb 0xf1a0f3c16f03cd 0x14b42db43c78686 0xf161a183c48b6f) (w 0x15ca2b7c52b0add 0x14ac2b845738a56 0x25860b889608ae3 0xe620d2c16d0349)) (q (w 0x14bc52143998a5e 0xdfe1a0837e9487 0x2a8256bc52f15ad 0x148c2ad4aa188a6) (w 0x182e293860a8ab7 0xeb21d7c33b075d 0x59c0ec43ad8676 0x1576291855c83b3)))))) (q (q (q (q (q (w 0x18322afc5230abd 0x149c304460d8a4e 0x92e0b4824a8c13 0x16a2123c169048d) (w 0x14942d245a98a4a 0x107e19e841e8b4b 0x107220dc33d0835 0x5940cd441d867a)) (q (w 0xdb619c836c8337 0x1442289c16b0a25 0x5ac28a451182d6 0x2bde0738af68a2b) (w 0x92256fc4fd15bd 0x59c4f6424982d2 0xe9e19d83a693db 0x102a57cc4fd15f1))) (q (q (w 0x13f4570440b867a 0x19f633e800095c3 0x233fc67f0001 0x19dc00046758cea) (w 0x633c80008cef 0x5e233cc6a902f1 0x1ab40bc46a98d56 0x1ab635781788d57)) (q (w 0xd220bcc6b102f1 0x1bec1a446af8dee 0x19be3d0866e8693 0x1a9a352c7350d49) (w 0x1e2439c46a78de6 0x1bce3c487008d63 0x1a62348c7890d21 0x1e2434f46998f12)))) (q (q (q (w 0x1ad63c486b48d3f 0x19d235cc7890d71 0x1e2c35446758f16 0x1abe3c586ae8d53) (w 0x1aaa33bc77f0ced 0x1dfc37c46ab8efe 0x63b180008def 0xd22356c7630d59)) (q (w 0x1cac34b43498ec6 0x1a6e395869a8d2f 0x1c22351c72b0d45 0x1cac38b46f98e56) (w 0x19f6395867c8df7 0x1ada37ec72b0df9 0x1b9436546b78dca 0x19fe372867e8d97))) (q (q (w 0x520b6c16d0029 0x5cc00a417f82fe 0x58e0b1801482e7 0x520b7c16f0029) (w 0x5f400a417182e2 0x1b96408801482fb 0x52380c8230029 0x20cc00a4709904e)) (q (w 0x1cae41780148e2f 0x5239ac7e70029 0x20ac00a4739906e 0x563d380148ec7) (w 0x632003c0070319 0x440c6400d801a 0x636409818c8023 0x1442289c33f0a25))))) (q (q (q (q (w 0xcfc28a4511867e 0x144e29085128a2b 0x1452288c5210a21 0xd1c28c45158a42) (w 0x1476294851c8eff 0x2a823c4c44b15ad 0xd1c0b9478b8a5e 0x58e407816282e7)) (q (w 0x1c02372c3370dc9 0x220c0c647019102 0x1c264438708831b 0x1caa38bc8930e2d) (w 0x1fbc39a472b911e 0x1ce644b87388e6b 0x523b1c88b0ec5 0xf840f040158f5a))) (q (q (w 0x1e860898b0a87c3 0x18c23d3c29912c1 0x1e042e88657065a 0x1e644938769132e) (w 0xa415447e78f3a 0x3400381709023 0x208e18083309027 0x17c2413c3a5159d)) (q (w 0x24d2415c431017e 0x792417c5570ab2 0x2a74154483380ba 0x1405c8a9e906f) (w 0x2a860fd832a9107 0xbcc567c1fb03c9 0x2f4585c2f915af 0x249c3734b378016)))) (q (q (q (w 0x2cee1af83f29673 0x2afa59ec3b9098d 0x112c2fb4abf8892 0x80c2db4b3f8be2) (w 0x47c1794b418cce 0x2d1618886809687 0x2d1e1b383610de9 0x2d2607880eb02e5)) (q (w 0x7925a5c0b90861 0x1cfc32b4b4d80b2 0x2d3e59c83348e7f 0x247e19a891f0c69) (w 0x20ca5a8c4090be5 0x19a417982f10b6a 0x2d4e00281389067 0xb8a552c2351549))) (q (q (w 0xa8a513c65b144e 0x250a5aac25b01d6 0xf5c3344b57846a 0x2d6e1f2857a96b3) (w 0x2b5e12c8ad71551 0x11ea5aec42b08f5 0x265c32c4b5f86fa 0x2d8e20c83a696c3)) (q (w 0xcc25b2c6f10661 0x2d843cc4b679672 0x17842bb865496c3 0xe9a5b4c9970966) (w 0x17e42f0436186c2 0x2db637e874a96d7 0x2dbe2d286fd0ebd 0x156e35487490ab5)))))))) (q (q (q (q (q (q (q (w 0x24d25b8c30116cd 0x198a5b9c5a30b42 0x2dd630c8b419682 0x11d25bbc6190cc5) (w 0x17e43214b798812 0x220a5bec2ab16f7 0xa1c30f4883817e 0x42c11a82f296ff)) (q (w 0x2e0e015847a9703 0x2dfe3318b7f0cd1 0x11d220eca770839 0x13c41ae4a7781ca) (w 0x102453b4b8589de 0x2e263408760970f 0x11c2556c44d1559 0x2e421a4b8b8812))) (q (q (w 0x16925c6c47908e2 0x39423c45a58eba 0x119400c83ea971f 0x9cc3054b9186ce) (w 0x108c2f74b938c6a 0x2e4c3174b958c2a 0x2e5e07484789727 0x107a5ccc6170be1)) (q (w 0x107e23084650152 0x1bf25cdc3d70789 0x1ca42714b9d87ee 0x10242f744e38dee) (w 0x1784057841a8e53 0x3dc5af4b9f8bc6 0x2e861af847896bf 0x142a5d1c6810e99)))) (q (q (q (w 0x2e96198896d92da 0x131a5d3c1fb03c1 0x2eae09b8ba98782 0x17c24e1c9c30211) (w 0xc740f24bad8bf2 0x17ac1794baf85f2 0x2c5c2854bb18cce 0x188c4ae8b0e962f)) (q (w 0x2ed609482f29767 0x11e25dbc3011341 0x9ec1314bb986fa 0x2ef617c8bbb85ea) (w 0xbe25dfc2350521 0x49417a4bc192aa 0x1b9c19a4bc383be 0x131c05e8432978b))) (q (q (w 0x2f2605d82a2978f 0x2f2e11382c312b5 0x17625e6c3030f29 0xd942304bcf8b2e) (w 0x2f4e315865897a3 0xcba5eac0bf166d 0x18145b982c3044e 0x2f5e32d86590c0e)) (q (w 0x8d45ecc4090bc9 0x2f761e284c697b7 0x2b4c219800b017a 0x2f8612c82a097bf) (w 0xcc25d6c50d1759 0x1df251bc92b146e 0x139c1ae4be38d02 0xdd423c44e789d6))))) (q (q (q (q (w 0x2f9e5be865897cb 0x1a1a5f4c5b10cc5 0x13142638409073e 0xa9c13c82648d0f) (w 0x3c40d08beb8552 0xdcc24c847897db 0x2fc623e864297df 0xcc45658bf38556)) (q (w 0x126424a835c97eb 0x128424f835c97ef 0xd4c2b48a9697f3 0x2f1e5e384c297f7) (w 0xa9a5fec3030661 0x13125ffc4790a8a 0xc0c1994c018246 0x6e414d81a29807))) (q (q (w 0xa6e23c854d005a 0x301630d82c90c81 0xdcc14dc29b0c8d 0x16bc18e8668980f) (w 0x186c18c86669813 0x303603c809e9817 0x16b433482eb0b29 0x98a607c3b7157a)) (q (w 0x304617882f50176 0x303c609c5c10a35 0x1e6c3b985e0981f 0x305e12b82a8982b) (w 0x188260cc2c90c85 0xb343234c1b850e 0x188260fc565183b 0x2d8a610c56f0306)))) (q (q (q (w 0xc0c4d04b63881e 0x1e7c2098bd09847 0x2c8659085f097a3 0x2c7a60cc6131831) (w 0x8a42ec4c2589ca 0x30a61018666984f 0x1992615c1f90bb1 0xf5c2614c2d8b2e)) (q (w 0x13a458f4c2f87b6 0x109c6178bf69863 0x30d612c82f29867 0x30de30982550be5) (w 0x30c65fb8c331861 0x13d2619c30d0661 0x183c58f8665063e 0x30ee2d986649873))) (q (q (w 0x13941ae85b1163d 0x20ac2f74c3d884a 0x30fe052867c9057 0x15ba620c2591621) (w 0x11f45654c438386 0x311e1d88bc6988b 0x31261a986191401 0xd722e7c5cf0669)) (q (w 0x15840d34c4b8896 0x16bc3324c4d8ad6 0x114c2258940989f 0x2dd65ba835c9283) (w 0xd72623c357188d 0xcca5bbc4e516ee 0x17e43244c5185f6 0x314e27384c68c93)))))) (q (q (q (q (q (w 0x118c230801f06d9 0x31563c4866a86db 0x1c0a3c2c7850a15 0xd4c27a47038d5e) (w 0x88c113868098af 0x316e134824898b3 0x182262ec35f0a6d 0x2a0a62fc6fd0ef6)) (q (w 0x110462f4c6187aa 0x3bc23a4c6384ee 0x18442f74c658856 0x318c32a4c678846) (w 0x10ac23a46558cb6 0xd441ab84a298c7 0x31a607182a28947 0x2a52635c25d05f1))) (q (q (w 0x24f431a4a9587aa 0x31b62b1863e927b 0x30023bdc6fd0ef5 0x111c21a4c01885a) (w 0x11e405c8b3098df 0x2d456e4c7186ee 0x17e42f24c73817a 0xd5c2d88b7e98eb)) (q (w 0x1594166864098ef 0x1b9c2e7863498f3 0x173e3cd8927123a 0x2e3a63dc41308c5) (w 0x104c2304b8f892e 0x31fe34482e298fb 0x3206213836f08e1 0x1bfa641c2350541)))) (q (q (q (w 0x9b4123c2470d96 0x321630d86428d97 0x1882643c68b05c5 0x3ac1324c89889e) (w 0x2dca645c2a1054e 0x1bfa302c6070c0a 0x44c25a4c8d87fa 0x2ac454088ca991f)) (q (w 0x2e40b64ab18a0a 0x3cc0ab4c91805a 0x32561bc84789927 0x1ae633c86b903b1) (w 0x1ea264bc4050f51 0x134c6114c9982b6 0x326e1fc88429847 0x9c264ecb870969))) (q (q (w 0x6c40f983d30886 0x8420f9c13f027a 0xfe44284271839a 0x2c062708b008887) (w 0x327e18984e11341 0x132a650c3fb0f51 0xfb6214847b07da 0x5e2651c2c510a9)) (q (w 0x32960fb82c304de 0x265424880e50f91 0xc2432d4ca790aa 0x32ae64d88509953) (w 0xbe264bcc9710a1 0x56c6504cad83be 0x32be05582489943 0x2e9624882c51749))))) (q (q (q (q (w 0x1962619c2bf1865 0x32c6186833104e6 0x32ce10c821b0cf1 0x32d618189651805) (w 0x2eda65bc3d10b51 0xaf41984bb789aa 0x86c0bc4cb985fa 0x4cc2654cbb8432)) (q (w 0xbd413d82f8997b 0x440068808997f 0xb0c3404cc19096 0x331609482f49987) (w 0x3302663c4d515c1 0x111c2f74cc1800e 0xc7c17a4cc9889e 0x333622384309997))) (q (q (w 0x2d2a667c27b0ccd 0x25cc2594b4b888e 0x4ac40449738a16 0x1dec5c94cd1825e) (w 0x33064258cc08ef7 0x247e10f8551123d 0x334e12a86130be1 0x3356178812f03c9)) (q (w 0x11266bc113139d 0x2daa022c107038a 0xbec3a986670ee6 0xde404883f2820f) (w 0x336627284c496d7 0x336e3a889f30d0d 0x2a5e54b8c211401 0x98a610c5970af9)))) (q (q (q (w 0x1aac3834cdd84fe 0x11c464884788e0f 0x337e22684c49923 0x338605b80bb08ea) (w 0x8423a1c7430a79 0x337c1ae4ce38d8a 0x2a2e0768a8a99bf 0x291a4b2c9650665)) (q (w 0x9ec1954a478566 0x339e1808a4699cb 0x261a674c29d05f1 0x262419a49878566) (w 0x33b6637847899d7 0x5c2677c379151a 0x9fc12f4cf1816e 0xcc2679c5f70bde))) (q (q (w 0x262618082b31312 0x11d467ac3910701 0x33e62148cf788f6 0x17da67dc4270bed) (w 0x33f621385ef04fe 0x17da67fc1ed13d5 0x34062138cfd04be 0xa9c11a82ab13c9)) (q (w 0x41425349e58552 0x4c40968a5a9a07 0x2a4c66f4d059436 0x285453a89ca99bf) (w 0x341e50a84911397 0x26260ad89890fe1 0x8d4684c2fb148d 0x33aa685c2f905ea))))))) (q (q (q (q (q (q (w 0x1d0c14a4ceb8566 0x75410747438a1e 0x2a3422384789a1b 0x74c33e4d0f86f2) (w 0x1a2c19782e31976 0x1d1411f82370de2 0x28a60cb853d1452 0x8d412082a91425)) (q (w 0x280e50182de9a23 0x3b43e34d138422 0x28a45394d158fa6 0x11ec286835f06fa) (w 0x28ec50884271a02 0x28a61808a13002e 0xd7251dc56f0c81 0x143c5294d1786e6))) (q (q (w 0x65c2e1876303aa 0x1dcc20485e694a7 0x287c1af86db08f6 0x1c240ea850f14a6) (w 0x9042e185c50ec6 0x340438b89a91012 0x4b40b9880d1352 0x294e08581330262)) (q (w 0xa8a57fc4e115fd 0x69c0c181b904ca 0x33b423d4d1997d6 0x34644238a5506be) (w 0x170c2e288c914d6 0x13f4430810b0bb6 0x53c529899f025e 0x75418082e29a37)))) (q (q (q (w 0x347e10f820e9a3b 0x65c68e86dd12f6 0x23244658a6b03aa 0x42c2e185bf0b8a) (w 0x218408e87f509fa 0x4bc0a78a5309fa 0x53c08589e49a43 0x3474339853a9a47)) (q (w 0x19ce0858d23031e 0x183c2f784691401 0xdbc3398551119e 0x1a0c4c1898106be) (w 0x29ac465810b043e 0x232428c83f309fa 0x211c2e185bf0b8a 0x218468d88cd1a42))) (q (q (w 0x4744d684fd0fea 0x294c4cf812f00be 0x64c4f54673829e 0x170c46446838332) (w 0x17dc466498189fa 0x26042ba8a550a32 0x11ec1af84fd108e 0x2ec05e8a6b153e)) (q (w 0x294c3398c7314d2 0x19ce0a789ad0216 0x1384189897114fd 0x21840ea8cb492e3) (w 0x42c4b887f5023e 0x275a4b8c4fd043e 0x13d24c0c4fd02b6 0x267e333866507b6))))) (q (q (q (q (w 0x247a529c5f105d2 0x5743ea8a69858a 0x13f423e84050f66 0x4e4529860f119e) (w 0x29ac4b889831302 0x171446485191196 0x26b421a85c30b7e 0x2a3468780050006)) (q (w 0x53c339837908f2 0x27542f0451989fa 0x143c2f0497185c6 0xbec2fc89709303) (w 0xfca4b8c6690cc6 0x2a3428c89838982 0x14660a7867306f2 0x153c2fc873f0ba1))) (q (q (w 0x2392339c6470c86 0x87c675473f938e 0xef411984ca93ab 0x3b4079880918e7) (w 0x255c27e884702ae 0x27cc2f24cb58a32 0x347628c8c729a37 0x1eca690c6c5041d)) (q (w 0x65c4ea4d2389fa 0x349665a80c913ab 0x347469284fd0fa9 0x27543e34d1d81ca) (w 0x3b407280f31a3a 0xa3a65accb50192 0x32d40ab4d1d8482 0x31cc3844cb58a32)))) (q (q (q (w 0x55c54580f30b8a 0x2cca692ccb50a32 0x13f44234b33843e 0x34942e28a6a9a4f) (w 0x13f44654cb5996a 0x1af635e820e9a4b 0x27aa694c4fd1199 0x34924f5c33f0a42)) (q (w 0x1caa695ccb50b7e 0x3b407985bf18e6 0x55c6958519196a 0x140445145198a32) (w 0xe5c1c9847898e7 0x1f440ac87f0996b 0x2ccc19983011a57 0xdf45394d2d843e))) (q (q (w 0x14640c781970066 0x34c66808a109a5f 0x2852699c5bb1575 0x34d615582c9123e) (w 0x285c15182ab1419 0x7ec0c3866904ca 0x289a506c1e10b0e 0x333a513c4e10612)) (q (w 0x2fdc69a82a30f12 0x34d62d785ad000e 0x16542cb8a27115e 0x29cc0ce8c73141a) (w 0x29040188c9108fa 0x109c28d85c71152 0x21744f281a11276 0x34d2506ca1b0a02)))))) (q (q (q (q (q (w 0x34d623e8c731482 0x101433b868f00cd 0x4f417083d30146 0x1e4c353868b027e) (w 0x285c27083090cb6 0x74c2ca85971a6a 0x171c50681cd039e 0x205443980171152)) (q (w 0xc46488a73033a 0x24ec213851b1482 0x140442e89e50342 0x41c45740679436) (w 0x1404513857d149a 0x19404f87ae8147 0x85409f8217013a 0x1b7c4bd86a5041e))) (q (q (w 0x138418489cf0dba 0x28c2cb8971142e 0x16ec55d81d50a1e 0x12f42138a1100ce) (w 0x24ec53984090982 0x27940c780230342 0x21740988d050216 0x48428087f10266)) (q (w 0x19628c8a1b02ae 0x143c033c5bd14e5 0x287c36d87730bce 0x2844699824103aa) (w 0x27650d8409084e 0x2aec3bf8a551a61 0xd7c1be8a730b76 0x217450d809d08f6)))) (q (q (q (w 0x28c204eca130a02 0x28e50a8a751252 0x1ebc36e822113fd 0x7840fc8ac5143e) (w 0xedc2ca84c3039a 0x9040518bf7185e 0x290450d8a110a36 0x29cc23e885d18e6)) (q (w 0x1bc469641078a32 0x3404286853d0e8a 0x29cc2e38d2f020e 0x11d41af837d004a) (w 0x274454813108f6 0x4cc032885d1426 0x55c0858d051436 0x285a083c5190a02))) (q (q (w 0x4f62cb85ad15fe 0x2fdc09e83e10b29 0x13040988c731482 0x171c5088241097a) (w 0x34140328a13013a 0x140442e81210fe2 0x146c0ab810b0266 0x146450d8107084e)) (q (w 0x19a45d38594827f 0xdd41ae8a97027a 0x31cc520813f08f2 0x28441208421097a) (w 0x2742e384270a36 0x42c09087f11a0a 0x19450981070982 0x4cc098850110ba))))) (q (q (q (q (w 0x27628c8a1b02ae 0x274083ca751451 0x205443988a10a62 0x42c68281210fe2) (w 0x55c099850110ba 0x14640328a131436 0x21cc4508106813b 0x42c09087f1102a)) (q (w 0x286c099850110ba 0x55c68280651426 0xacc51441078a32 0x12743e88a131436) (w 0x2745398bb9020e 0x205442e87f100ca 0x48428088a110e6 0x55c0858d050266))) (q (q (w 0x286c54585191436 0xdcc48440658a32 0x114c319835d08fa 0xa4411a85f30bf2) (w 0x31cc5208a1514ea 0x131407a8a130192 0x53c28c8a1b1526 0x2584322409d80ca)) (q (w 0xdcc1ae84530be6 0x2745fb89090a82 0x1d643a986d5123a 0x3404286877f0b02) (w 0x131407a8c731482 0x75416c839f1526 0x53c26583c11576 0x19407680f314b6)))) (q (q (q (w 0x1f4204ec5191436 0xc243ff41078a02 0x25d42bf82df0b32 0xa4436986cf0ed6) (w 0x285c2de84531226 0xdcc66c835d09ce 0x7540a780c91436 0x3d45098a110482)) (q (w 0x31cc5fb847100ca 0x1d0a09ec5191482 0xd7c09e8a73032e 0x31cc5208bf708e2) (w 0x284c50882410192 0x4f628c806501ea 0x286c66c8d07142d 0x285a09fcc731482))) (q (q (w 0x18cc4e585f90cca 0x4fc1b9847108fa 0x165c28782fb14e6 0x1e042bf858105be) (w 0x1b3c366876b12ea 0x285453a82910da6 0x2745088241027a 0x3d450980c903aa)) (q (w 0x2a4c26280e5020e 0x132c1e08abb073e 0x3b40798a5b029e 0x27628c8a1b00ca) (w 0x18404e8d0b14c5 0x53c0648a1b0996 0x3cc52d80f51426 0x194072810701da))))))))) (q (q (q (q (q (q (q (q (w 0x17ec68d409d8a32 0x19941488a170d9e 0x158c2db8a1514ea 0x284c064854d0b7a) (w 0x194237840901ea 0xd74213851d1422 0x286c04e842118e6 0x1e5a09ec5191482)) (q (w 0x190c2b9413f832e 0x153409e85bd06a2 0x2aec28e813f14e6 0x9fc0d182f503be) (w 0x60c0c3827b04f2 0x324520823504c6 0x296c07a8a13029e 0x11ac20480ed01e6))) (q (q (w 0x109c508806508de 0x4f628c8a1b013a 0xdd617d86cd13c5 0x139418c85670019) (w 0x1b843c1863087a7 0x153c1e98a170bf6 0xdd4149818f0a9a 0x290450d8a1514ea)) (q (w 0xf4e26682fb18e6 0x190c0e3828105a9 0x159e32f8c1a87c3 0xf4c1ba8a1d14e5) (w 0x131c2b383e114ea 0x77c03081db0a3a 0x290409e82f905e6 0x284c0a780e50192)))) (q (q (q (w 0x3b40798a5b01ea 0x1084032846f08d6 0x286c04e84271422 0x904684413d8a32) (w 0xdd60838a131422 0x285a14dc5630535 0x17942cb864f16fe 0x25d44f9857f05be)) (q (w 0xa4436986cf0ed6 0x4fc539829b14ea 0xd7455d851d03aa 0x131c1cf83b90782) (w 0x53c0648c731482 0x102407680f314b6 0x904210846f08d6 0x109c508813d14c6))) (q (q (w 0x3d45098a1b013a 0x18a14dc51900ca 0x19a102c1ff040a 0x13a455d85b7027e) (w 0x27cc2f285fb142e 0x32453a82910d9e 0x4f453182410812 0x284450a80f51426)) (q (w 0xa6c25d8205084e 0x3cc52d8a1b013a 0x1940a780ed0a32 0x1ec280898880cf) (w 0x161c5398063032e 0x199410280670b82 0x3cc52d8375020e 0x12ec072814f01da))))) (q (q (q (q (w 0x285c27684e90bf2 0x1b3c4f985e50bf6 0x10240648a750522 0x284c09e8a630482) (w 0x284450a806501ea 0x146450d809d084e 0xc0c52340678536 0xa445be85e480f7)) (q (w 0x285a09fc6850ee6 0x158c539407b80f6 0xa5415581970c8e 0x2ccc3ff42058522) (w 0x17e431f856919ce 0x81436789f30bca 0x1bac03d84ed09ca 0x90414d8067027e))) (q (q (w 0x109c508813d14c6 0x286c04e840908d6 0x284c0648c731482 0x194072810701ea) (w 0x140445440658a32 0x285431e85d880cf 0xa9c033847500f7 0x165c2cc84090bf6)) (q (w 0x179c2f18217031e 0x1dcc10882150afa 0x1b7436d897b0ed6 0x1940a9807d05be) (w 0x2a7a04ec30303aa 0x27411a8d110052 0x29cc287806502a6 0x28841208a02813b)))) (q (q (q (w 0x754181809d1426 0x276539806500fa 0x27cc2c089d30bcd 0x143c51086bf0ea2) (w 0x33845498a04827b 0x9ec13184291496 0x4f40e682f905ea 0x1940a8807d1426)) (q (w 0x33d209fca1b1422 0x81623d84750056 0xe0423c849d02c1 0x13ec3708351142a) (w 0x16c26384cd0292 0x10840a88a5b0116 0x285c0328153040a 0xcc214dc2fb1436))) (q (q (w 0xa415383758556 0xbd412b82fb0536 0x298c09f815105f2 0x1ddc3788a17013a) (w 0x10242f3876f0f1a 0x143c0328153040a 0x1ea14dca1114e6 0x11f41ba864f0c66)) (q (w 0xa9c03384790556 0x7e40c785990056 0x8542be8a5b03fe 0xa6c0e6805903ca) (w 0x1bc4362876b0f02 0x179c3bb87750ede 0x10a4204807d027e 0x15d40328153040a)))))) (q (q (q (q (q (w 0x2745318a730a1e 0x1ee50d8a171422 0xbe41798059159d 0x274531807b046a) (w 0x285c03281511422 0x2ccc083407b8aea 0x272c2dd849d00ce 0x1b04491891d0dce)) (q (w 0x11e4509847d1442 0x296c014802b0552 0x8d417c81cd00b2 0x10a4539815100fa) (w 0x1ec55d8a171422 0x1940a98205084e 0xe1c29d409d9436 0x196c5b98553027f))) (q (q (w 0x41c26382b7099a 0x16ec24e83b700ce 0x1484300860317ee 0x272c147816b067e) (w 0x1a143a085e70bca 0x1b044f98997123a 0x284c0cb8a210d7e 0x1f417982a905f6)) (q (w 0x29cc63989ad02a2 0x2aec50b8a110812 0x73404e842700f6 0xac23c847d0052) (w 0x814214805914b6 0x41e03281531436 0x272c24c85bb1475 0x9e413f86c1123a)))) (q (q (q (w 0x284c1318a210306 0x28442148a7300fa 0x109c03d8abb142e 0x286c0328153040a) (w 0x27d450a429b88fa 0x9341558007059a 0x11f4083829b054e 0x296c014802b08f2)) (q (w 0x31cc0e6805903ba 0x285c50884290812 0x814213807b1576 0x27450d806502a6) (w 0x11e423e8924820f 0x296c2dd802b00ce 0x1e3437084cd1756 0x17ec2f2876f0f02))) (q (q (w 0x2844214840914e6 0xbd417d809d142e 0x109c03d8abb020e 0x54450d8153040a) (w 0xf6c2ca409d80ca 0x2a8a14dc3b7098e 0xa6c1ae8bf7196a 0x41c04e8a1506eb)) (q (w 0x108463989ad02a2 0x109c03d8abb0a36 0x286c0328153040a 0x1ec1ba8aba813b) (w 0x31cc0a884270a36 0x26b450d82050842 0x277203dc06502a6 0x41e0cb824114ea))))) (q (q (q (q (w 0xdd668c802917d5 0x41e50a85fb020d 0x1ec0e68a030429 0x284c0cb8241020e) (w 0x274531830306ea 0x1024539807d142e 0x8142138a110852 0x1ee50d806502a6)) (q (w 0x28c29d847d1741 0x24dc2dd80670aa2 0x279c1478abb0da6 0x65c03e8a1514ea) (w 0xdd4509824114e6 0x8142138a110852 0x298c50d806502a6 0x179465a868c813b))) (q (q (w 0x2af44f9835d17ee 0x279c1478abb0d9e 0x31cc4d6815100fa 0x29cc0cb84210812) (w 0x10a41ba8a130482 0x54c10284271422 0x2745318a1b00ca 0x32d432340a380f6)) (q (w 0x41e4d6835d17ee 0x2aec09ec1d50279 0x28c1558107157a 0xdd45098241013a) (w 0x31cc0a8807d14c6 0x2844214842114e6 0x1940a98205084e 0x2ad204eca1b00f6)))) (q (q (q (w 0x296c04783330a02 0x19a402d86e905f6 0x13a42d884c719b6 0xbd2051ca1b02a2) (w 0x16c02c84c70ace 0x11e431f802b14b6 0x5441ae8bf7196a 0x10a42108c73135a)) (q (w 0x1940a98205084e 0x28a083c09d1436 0x2af455d85c70a1e 0x10a45398151020e) (w 0x54c10284271422 0x28e50d807b00ca 0x2af42748c770b8d 0x54c102842702a2))) (q (q (w 0x28c50d807b00ca 0x131c2768160820f 0x23c01583c5171e 0x54c4d681510006) (w 0x286c03d8c7300ca 0x1e2433243b7820e 0xee617a82f30b0e 0xf442fe85ff1269)) (q (w 0x17940c9852503de 0x8d4109890f0ba2 0x248c39e876f0ed2 0x73437386ed05f2) (w 0x87c4fd833302ce 0x15442e383b905f6 0x29cc0a8807d00ce 0x1ec2138a110812))))))) (q (q (q (q (q (q (w 0xe140518a15013a 0x1084639810706ba 0x54c4d68a1b040a 0x70408440a380ca) (w 0x17640068497045a 0x198413d831d02c2 0xbe417a84ed136a 0x22c02d8059098e)) (q (w 0x10a40a883b714b6 0x32d405185bb013a 0x1084639810706ba 0x54c4d68a1b040a) (w 0x18c203dc07b00ca 0x14043d7409d8bf6 0x41e2de807a8147 0x11ec23a837319bd))) (q (q (w 0x101405141c1935a 0x41c03380650116 0x7542e08aba845b 0x1f41818d111a26) (w 0x88401484271422 0x10a452d808f0146 0x54c639807b0382 0x1941168a1b02a2)) (q (w 0xbd21dbc10700ce 0x1b1410881cd18a2 0x153c2e8876d0de2 0x2aec28e85990a9a) (w 0x285c1db8a630b82 0xa421389ad00fa 0x23c05182210056 0x1ec0e0842914b6)))) (q (q (q (w 0x286c0a8815318e6 0x41c0338065045a 0x2dfc31b866280cf 0xd7427284c707ae) (w 0x26b428e854d196a 0x17045dc802b0052 0x10842148a5b00ce 0x1ec11681c1084e)) (q (w 0x54c0a88a1b18e6 0xbec4fd406780ca 0x1dc4109407b839a 0x349c53381970482) (w 0x34a454f8b370a1e 0x29ac21580bf0442 0x34944908d2314da 0x16fc04b809300fa))) (q (q (w 0xfc423d84090b8a 0x28e032815300ce 0x2032083c2410279 0x1d8c384810705f2) (w 0x26a40b8816f1012 0x28c54083ed0e2e 0x1f42e185c507de 0x2540a989ad02a2)) (q (w 0x1960328067012e 0x300a033c25b153d 0x2e40ab40a3843a 0x183c2f74107825a) (w 0x48427684c6827b 0x3c4075896a8443 0x18e0e68062845b 0x22e21dbcbaf05e5))))) (q (q (q (q (w 0x27ec1e9c1d50b86 0x87c0328a2b0602 0x1942e18a2a87db 0x248c13882f887df) (w 0x2ccc4c386e7046a 0x1ec17c4271843e 0x10cc12c83f185e6 0xef459784c70892)) (q (w 0x9c442280eb045a 0x217c09981570192 0x1f4c3f9821f07da 0x1ec4049815d02b6) (w 0x1944a88a2b080a 0x17143bf427189fe 0x52455c85f107db 0x1124219825905e6))) (q (q (w 0xef459781db098e 0x4cc0ab80eb045a 0x146e2e288b68a33 0x1b9c491820f032e) (w 0x146a300c2fb0666 0xbcc11a851b8da2 0x32428c88450c02 0x146a28cc13302ae)) (q (w 0x146e09981570192 0x2cbc2198449098d 0x8b412c83bd0c03 0x2dc28d8603908a) (w 0x55c28c82f9046a 0x2c07c45198266 0x1464515451b8006 0x9c403e84ff07de)))) (q (q (q (w 0xcca28cc06512a2 0xbd417d86cd0dce 0x18f414a86028c7b 0x83417c8235016e) (w 0x13fc5158519039a 0x9c403e81570192 0x83603289510266 0x1b9c49783d305c5)) (q (w 0x4843f983010666 0x26944a88a2b0216 0x19427f821f041a 0x26c09d816087a7) (w 0x1a4c35080890232 0x211433a800101c6 0x6c0cb80490156 0x24bc10782e305be))) (q (q (w 0x140419986e71246 0x21dc40c89510952 0x56c51f400180ca 0x22dc00083010fe6) (w 0x22e40ea85c502ae 0x8344d283d307de 0x13fc138807d043e 0x15fa000c0651456)) (q (w 0x63c641420d94be 0x1b14345820f05be 0xa840788cf084e3 0x112421943d3854e) (w 0x14063bf85f087df 0x403284ff1175 0xd742128cd88003 0x28ac2df80008a33)))))) (q (q (q (q (q (w 0x113c320400180ca 0x180e0c78a8e80cb 0xe0a31ec50f1191 0xe441c1464f8726) (w 0x1a3617682a88707 0x2b8a347c50f0bc5 0xb9c12f46a18c1e 0x19941ea827b0b2a)) (q (w 0x1652353c5ad0cc6 0x198c33284bb05ce 0x1b063308a328d7f 0x1b0433382e9098d) (w 0x258435f85850b0e 0x2fdc1cb882b0c82 0x2fc353834506ba 0x332430785f10bde))) (q (q (w 0x97c35f8c388b0b 0x33242c2818b0a5a 0x17c42f780bf0d4e 0xc7433245858c1e) (w 0x9e429588130b5e 0x190c0e3863f12c2 0x17bc1a280bf0b0a 0x1eea2c2c60f0be2)) (q (w 0x2be444f458787f6 0xfe43d746a7915e 0x1b0c10a46bf880a 0x3cc2638b4a8d83) (w 0x29f403e8157158a 0x65c361820f042a 0x22a442888ed1562 0x3cc07084a48d87)))) (q (q (q (w 0x1afc36146cf872e 0x724295834506ba 0x23c1cb856f0386 0x17bc66486cf02ae) (w 0xbb43c885910b86 0x60c12f8345039a 0x17bc05f83970ade 0x2be446541c38be2)) (q (w 0x65c4c646c39202 0x1a9c1fc86c28d9f 0x170c23e85850536 0xd14664839706ba) (w 0x5ea14dc52b0bde 0x11a40a88033025e 0x33241a2882b08d6 0x17bc05f818304be))) (q (q (w 0x2bc43ff46a78be2 0x4cc35346c39202 0x17bc05f818304be 0xa6c0e48b230be2) (w 0x14ac1cb81c30ade 0x170c1fc88a28387 0x2994342879a8537 0x22941fc88ec8d4f)) (q (w 0x170c65586a70da3 0x70c32082ab0002 0x142a0e1c5f1046a 0x17040e146a789c2) (w 0x39416a41c38b76 0x17045008cb50da7 0x71c32182790b76 0x70c31f852b0be2))))) (q (q (q (q (w 0x23b41b283ea8db7 0x1c3a35fc6bf1152 0xfe444e46dd96ca 0x1afc387c8bb0ddb) (w 0x1f404780010dba 0xb5417d80e10066 0x13041e082f502e2 0x204c0ee82ab073e)) (q (w 0x25841a2852b04f2 0xbd20d2c1a5017e 0x165410186bf8266 0xe6c36d882b034a) (w 0x170450083530726 0x204c0ee85bb0b86 0x18fc4b082790a56 0xd140e18643038e))) (q (q (w 0x6962f885ef017e 0xc0c0e1ca610cdd 0x3400387168db7 0x1c40646dd91c2) (w 0xbe23a1c865001a 0x104c57047458266 0x21741fd87aa8ea7 0x1d0e00887428eb3)) (q (w 0x10d23b6c12f05e9 0x25723b7c4bd0892 0x55a3b8c5f1167e 0x29da3bac0db0256) (w 0x1e143194777820a 0x1e1614082f08f07 0x10c23c9c31d1821 0x29bc30f47978892)))) (q (q (q (w 0x248661486629227 0x2172494c789097a 0xfec454495187f6 0x1e1613c878492e3) (w 0x28ba30ec9130c39 0x1354402491387f6 0x10143d5498789a6 0x26224c6c86b1313)) (q (w 0x414648498982ba 0xbb40b782a90062 0x38c4d6805d0256 0x26d61fc87f0934b) (w 0x227c4e5c3f91195 0x233c24887d4939f 0x21ac2df895093a7 0x1124a8c7ab080a))) (q (q (w 0x11623c80330932 0x277623a863b0bdd 0x33da4f2c4d50fd5 0xc467649e78856) (w 0xfe43dd49f59276 0x132c54983c493ff 0x281607a89a89407 0x3d4045808f1351)) (q (w 0x28460158156941b 0x33c4509c09902ad 0x28460798a10942b 0x1eca50bc3fb0f71) (w 0x287e44f8a1b87f6 0x288645683fb0f7d 0x261c3fa84e111a1 0x289e1fd889e930f)))))))) (q (q (q (q (q (q (q (w 0x1ef2514ca791155 0x251c47f4a2b880a 0x1f042fd87bc928f 0x16ec2de877e945f) (w 0x28ce30786649463 0x16da51dc50f1099 0xc641784a3f87b6 0x291e2fc8b509483)) (q (w 0x1eba526c3fb0f61 0xbca489c91313fe 0x28fc33349ff863e 0xe5c5914a3f8cca) (w 0x191a52ac6410c86 0x188422783531646 0xd940d74a5b94aa 0x298e2a885d094c3))) (q (q (w 0xc7c6624a67843e 0x29b62b485d894d7 0x29be2ec85bd0ae1 0x29ce30d83190cc9) (w 0x2b2a53ac7730bcd 0x116c0d74a798002 0x116e2d58664835f 0xe02547c3a5096d)) (q (w 0x2ac621a8b8d000a 0x199a55dc0011845 0x2fdc6664acf8642 0x84402482e295ff) (w 0x2cde0ea8923125e 0x19e25a8c1d50af9 0x61c19446c78d8e 0x17142b74327864e)))) (q (q (q (w 0xacc5a743298b7e 0x143c49c879c96fb 0x1f1c24387389273 0x2e860b683d296ff) (w 0x1f825d3c4830e7d 0x1f4a5d5c483090a 0x2fc1324baf8922 0x5b25dcc27f0bd6)) (q (w 0x22fa60dc12d0262 0x22725d7cbab175e 0xa82611c7d1090a 0x26a44b54c2984fe) (w 0x11c41c98b0c985f 0x31ce24287da98a3 0x1f72641c4850fbd 0x1dfc2fb4cc587f2))) (q (q (w 0xebe38383ae99b7 0x4bc670c12b185d 0x2eba673c0f512ae 0x18fa676c47d0c8e) (w 0x14bc1ad852b094a 0x3844044cf586aa 0xc943344d0581b6 0x1292037c3df00de)) (q (w 0x1472683c35106ae 0x11ac5a5451d868e 0x159e22985669697 0x16e23b7c0bd0edd) (w 0x14ac59145b98a5a 0x8b607a822c9647 0x2a52630c34318c1 0x38c6824a95868a))))) (q (q (q (q (w 0x204e00888129a0b 0x2fea63dc50318f5 0x5ac4f54bfb86aa 0x2bfe1a28afe93d7) (w 0x2caa569c97f15a5 0xcf420e4b2b938a 0x31261ad8c48883b 0x317a5f6c00517d9)) (q (w 0xd1461e4c5f8a4e 0x2f462828bd0987b 0x2e4252ac9c714a9 0x14945b94b918a0e) (w 0x1816292860496e7 0x20ba341c1650d05 0x25fc5ef482f8a46 0x337e5388cde97bf))) (q (q (w 0x204a037c07100dd 0x140c63e4813831a 0x2ede27e8bb698fb 0x303a413c505104d) (w 0xf740374c0f89d2 0x3426180879480df 0xf1a2dbc1ff0b6d 0x1d0a25fc05f097e)) (q (w 0x188c2f8474390ca 0x9c5c14d0b967e 0x344618989d89707 0x1312511c07d1445) (w 0x7dc49a4d13899a 0x349628785389a47 0x142a5a9c00316a5 0xfec3e04d278e66)))) (q (q (q (w 0x1fc2696c8af1a53 0x14ea697c7a507f6 0xfec3db4d3186ca 0x34d605d82649a67) (w 0x34de1328005034d 0x34e6457836511e5 0xa9a69dc38108f1 0x9fc69a4d3d804e)) (q (w 0x5ba69ac1570546 0xfec4564d3f81d6 0x23cc2a889069a83 0x14642728b3c9a87) (w 0x2e8c2ae4519801e 0x2cf62a485f08abb 0x102a6a2c5610c81 0x35261b58d4786c6))) (q (q (w 0x352e47785511205 0x3536475855111f1 0x1ce26a7c3250ccd 0x2394003800d0022) (w 0x2f260758bc89aa3 0x26b26a9c0eb02ad 0x3556004896b045a 0x355e45e85fb1181)) (q (w 0x11d26acc3a50b01 0xe6c0214d5b8896 0x357e05a82f29abb 0x1dc26b0c0e90545) (w 0x16cc3344d6384b2 0x359e20985e09acb 0x35a62d9861d1875 0x23a26b5c54f0bb1)))))) (q (q (q (q (q (w 0x35b647288e10bf6 0x1c006801102e5 0x9344094d6f8a52 0x35ce008816c9ae3) (w 0x23f26bac44b0c41 0x1b8a6bbc9010bf6 0x109c2f746e38d5a 0x35ee2138b069af3)) (q (w 0x2cba6bec129098d 0xc6c6b84b2f8782 0x16526bfc2f905ea 0x9641784c139826) (w 0x360e01782a69b03 0x9645f0802d0545 0x6746b882a29b0b 0x316437f402d805a))) (q (q (w 0x187630e86649b0f 0x1dbe3c4876f0ccd 0x11ec4d683911505 0x121c63d4a8388ea) (w 0x362e25e84309b13 0xfca69ec0291a79 0x934310437186e2 0x2d4151462184b2)) (q (w 0xa8a6c6c25705de 0x10246894d8f81de 0x2bce57986e09a27 0x291e25a8a470cb1) (w 0x253449387270f1a 0x364e2418aca9b23 0x32263208c890c8d 0x365616482cd1add)))) (q (q (q (w 0x2b8a6cbc31905e5 0x1845404b1b9636 0xb543214d9980ba 0x11640798d149b37) (w 0x3ac07887c69a2b 0x367e5ea85f29b3b 0x3686008800702dd 0x440068007102d)) (q (w 0x65c4214da39146 0x183c3204da5914a 0x2db65b6855e9b4f 0x36a641e81d5109d) (w 0x1f2c6d5c4911595 0x36ac3ef4dad8002 0x135440f4dab8002 0x1c3844daf8e6a))) (q (q (w 0x36c646a800d0022 0x19ba36ec0110db9 0x65c4784d219a42 0x2a0c2624db390aa) (w 0x24226dac4271526 0x31426dbc393072e 0x150405b8171077a 0x2afc6bd89090be6)) (q (w 0x36dc1ae8c6108a6 0x2a4c5388db51502 0x33fa630c427098a 0x33fe109820f0096) (w 0x256429c85f91549 0x247434287410c62 0x36e612a8b98954b 0xcca6ddc1dd1b01))))) (q (q (q (q (w 0x8fc14a4dbd843e 0x199a6e0c0a51b7f 0x230445887f309da 0x2fc62fc8bf09b87) (w 0x3716297852b0c7d 0x254c427819711d5 0x6fc1174dc78426 0x2d3e15a8b4e9b93)) (q (w 0xd1c1a2834f1655 0xb441698da29b97 0x373e12c85f29b9b 0x2a426e8c58f03c9) (w 0x31fc25b4a91830e 0x374e26c86fc98ff 0x2d126eac2c50661 0x31643be4b45861a))) (q (q (w 0x137426c86fe9baf 0x376e2208c5e9bb3 0x18261398dd70c11 0xa9a6e9c4dd1ba5) (w 0x322a6ebc1a101ce 0x10046ec4ddd8bb6 0x84400d819a9bbf 0xbf46614de1841e)) (q (w 0x87c199894905fe 0x13641fc87049987 0x29fc20084d309ba 0x1c1619986e9132e) (w 0x37826f1c0ad0839 0x24926f2c6790d6a 0x1ad45658de1088a 0x1bfc33c86c50912)))) (q (q (q (w 0x75466182ff0cde 0x252416182bf0666 0x330e1618b728d6b 0x15f2646cc591919) (w 0x13843f94de18ed6 0x1e345e98aca9bcf 0x1a046ec8bd3924e 0x37a6619833107ee)) (q (w 0x2f4e4938bd313c5 0x37a649386e71bd1 0x1e722d2c6ab0b49 0x19ba6f5c5991bc2) (w 0x44934c87990e 0x195c6f7c78d1bdb 0x17dc59f84309be3 0x265c3928a469be7))) (q (q (w 0xc8419186c8948f 0x37de26a8c8e9beb 0x2f6221fc43f0c19 0x45c57e4bd98bf2) (w 0x37ee000866e9bf3 0x37fe1988dfd8de2 0x2bea700c60f0ccd 0x5743d84e038482)) (q (w 0xc1c33c4e05880a 0x381e10f8bcc860f 0x14523b3c5970ecd 0x7c10a853d03aa) (w 0x1ac434c80d90032 0x347411b823f1966 0x1a660cb828f0526 0x1ec4159815d0fa5))))))) (q (q (q (q (q (q (w 0x1bc418180a30662 0x1bc45fa4e098cde 0xe242af4bf58cde 0x2bea705c5390a7a) (w 0x19bc36a823f1b82 0x470488c09b83 0xa3a704c84510be 0x195a15cc2b90322)) (q (w 0x17425d6cb51175a 0x25ec10a4e0d8b32 0x38462de88b69c1f 0x1962709c5c50e1d) (w 0x7540e14e1589a6 0x375434c832e8387 0x1bc436286d50e82 0x22ea70bc66f0f36))) (q (q (w 0x386e10f8e198b76 0x264470b4e1d865e 0x440c88b3117e 0x8d40e14e17908a) (w 0x387e2c289af1172 0x19042a785390a1a 0x1e6c3a081970c1e 0x386c1094e21908a)) (q (w 0x73c0bc867d0032 0xb7c14a88b903a6 0x388445e82410386 0xcc415582b1055a) (w 0x25d437886c50daa 0x21dc3cc866f1b82 0x65c00088191166 0x382442f8e17108a)))) (q (q (q (w 0x386e2e088b89c2f 0x36400c821503aa 0x86411b81790d36 0xcbc4ac82930436) (w 0x1bc436286d51baa 0x2064459866f1b82 0x3706000884510be 0x144c70e85811171)) (q (w 0x27a465980510d62 0x82416f82e3046e 0x1d44378832f0432 0x176c3cc866f12ea) (w 0x217c40c88b310ee 0x21140c881950002 0x3876104832e846f 0x19bc4ba86f105be))) (q (q (w 0x8dc45e82410f32 0x4422885f1b82 0x385c45f8991116e 0x87c2de88ba9b83) (w 0x22e40ea8e21841e 0x19bc3628e1f0a2e 0x70c70d4e1f916e 0x387c42282370516)) (q (w 0x217c7048001116e 0x178c21f85e6846f 0x1ac43be8511087f 0xab470dc6790d02) (w 0x38741474e1f8562 0x1b5416f81cf1c3e 0x19bc4ba89f30de2 0x22f412081c30f32))))) (q (q (q (q (w 0x217c40c88b3046e 0x4704864b108a 0x145c2c242378c4a 0x385c11b8dc09c3b) (w 0x2b2c222860a846f 0x1df434c849113e2 0xb6c107821b0d02 0x24743a089591a3a)) (q (w 0x19bc3cd86c50daa 0x1a6617e82ff032e 0x37064ac82db1c41 0x1342d4821f12a5) (w 0x22e42c0857d079a 0x21dc16d89e90b82 0xbfc45986810ec2 0x30fa70bc2fd1032))) (q (q (w 0x7542c08afd00a2 0x385c58185c11172 0x5e433c86b10a26 0x1b546e081950322) (w 0x1e6433787510d8a 0x22dc17e82ff0bb6 0x8dc45f89910d32 0x2114704864b0002)) (q (w 0x21dc459881910be 0x19f40e98df8987f 0x179c2fe80a90836 0x1bec3cc89f30bc6) (w 0x2ccc65b857e8837 0x29406c867d00a2 0x106c28881d515fa 0x1a0434d86b10ec2)))) (q (q (q (w 0xae40ca81790cf2 0x1d4437886d51a3a 0x9043cc866f1606 0x21dc34c8c3f117a) (w 0x192c42288191166 0xbf417f80011c12 0x264445f885f046e 0x2fe45be87d281b3)) (q (w 0x153c45d863f043e 0x14343bf85390b56 0x13bc27884ed1056 0x22d43078a331c02) (w 0x65c298800110f2 0x11042228ae08573 0x17942fc860d1b86 0xb7400c867d0152))) (q (q (w 0x83c109877d03a6 0xac419681790d02 0x22f41208d1d052a 0x1b1436a87410572) (w 0x1e64337879b13e6 0x20644598877032e 0xbfc17d80010c96 0x189418087f305fa)) (q (w 0x2d4469387568153 0x143428b847d1172 0x13b42b1882b0c7e 0x165c26684ef170a) (w 0x22d43078a331c02 0xae645b800110f2 0xa3c1968d0d1c3d 0x297a20dc24105fe)))))) (q (q (q (q (q (w 0x22c42bf851789da 0x370a306c11700a2 0x19f408a80ad18ea 0x14440ea8afd0c1a) (w 0x1a04358877d087e 0x6540c881790cf2 0x27cc36286d50836 0x9043cc866f0ea2)) (q (w 0x21dc05482b9117a 0x432588191166 0x1fcc17e82ff05f6 0x8dc06c86250602) (w 0x2a6704884510be 0xd4c1ab8abf16e9 0x8de272866681b3 0x97a15cc1cf041d))) (q (q (w 0xc0c6ff441b817e 0x379a306c8c110be 0x374c65d469982b2 0x1d5e0ac87f28d37) (w 0xc0c000869917a5 0xb143e988c110be 0x1b22306c8bf0c1a 0x124a34cc2c9059a)) (q (w 0x15fa249c6af0e42 0x7542cc8b370e0a 0x87c19986e70e9e 0x1d9c2ec47058606) (w 0x57c25247218c82 0xd745498bb90c86 0x1c842b585691622 0x1d9e0548879116a)))) (q (q (q (w 0x2dbc52fc1d505bd 0x110462f817704da 0x265c32d865907a2 0x1b9c374838b125e) (w 0x134c18183331576 0x8ac11486c882ef 0x27ec04187b104db 0x45e64abb842e)) (q (w 0x2eb431c8bce95c3 0x265c16f82350be2 0x1b9c374892f0e9e 0x75418182ab0662) (w 0x15ac390474f90be 0x265c16f82351622 0x1c8637386e9125e 0xe9463f815b1565))) (q (q (w 0x442f88b109a6 0xb7c0558c5a9567 0xfd46ed4b3785c6 0x142c658865907ee) (w 0x4845608766975b 0x1e345d684e10fe6 0x2cdc36f892f0e66 0x1d3c39083311566)) (q (w 0x87410d82190f62 0x22e40ea8abb15c2 0x28c42dd8b19113a 0x22cc43b85bf0b7a) (w 0x230418180010512 0x176c306862510be 0x170c37647218152 0x22cc43b87051172))))) (q (q (q (q (w 0x1c8445d885f1182 0x1c865928bf48ddb 0x382c1c48dd30e95 0x1d3e28789390a72) (w 0x1c823b3c15b0fe5 0x1c8618189270f1a 0x16043a780510d05 0x8643a8874105c6)) (q (w 0x91411d868b0436 0x19bc5e687990f36 0x143c39081d50386 0x16f42dd88b71172) (w 0x445988771176 0x381c45e86250606 0x1834460800110be 0x9fc52d460d8dda))) (q (q (w 0xa0433246ed94aa 0x143c2f347218506 0xb6c65b857c8e9f 0x2aee06e896a9567) (w 0x1acc6d383971885 0x38041cb8b84964b 0x190a5d6c6b31b4e 0x301430d856f072e)) (q (w 0x2ce659c8948979f 0xcc25e9c2511731 0x11043054bf5966e 0x16a2305c6310c6a) (w 0x100435a4b899712 0x87c3ca46b587fa 0x1b9c3c086b4987f 0x1a6235ac21f124e)))) (q (q (q (w 0x22d43078bad1876 0x64c5c44c4390f2 0x2d442c0820f079a 0x1e643ce875112f6) (w 0x1fcc62188bd0a1e 0xbec17f830105fa 0x2a440c88b30f2a 0x217c0ea85c90c96)) (q (w 0xf343b085a898b7 0x2d442c0868118eb 0x9143be843e9a1b 0x6b402686830d02) (w 0xcd42c08953041e 0x1b9c3a889f312f6 0x143c49387990f3a 0x20644598877117a))) (q (q (w 0x13b44154d2783aa 0x349c30780d91c02 0xbfc18082fd0fe6 0x22d445b877f0f2a) (w 0x87c312864b10f2 0x1ec206cc8b91176 0x1d442c0415f82be 0x1c3a693c50f0f32)) (q (w 0x2d426e0c5bb0b86 0x143c693868118ea 0x25d43a88bf50476 0x1e6410d82190dce) (w 0x1ad40e18795124e 0x20644598877116e 0x75445f80a90512 0x30fc45d4bf590be)))))))))) (q (q (w 0x1f4a5facbf50b7a 0x254c162808302be 0x1ec20afc85f066a 0x22740af821d02b6) (w 0x22ec373897b0b7e 0x21dc35a89270f3a 0x2a414488191166 0xc043f988bf0002)) (w 0x15f90be 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,95),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(22,68915671629080378624761991),(34,5050852365374812762992500056113287),(49,7453178238195995861035),(50,1121523865128444088),(51,8966153548352518774918),(55,9334975841487306236045),(61,103915324833806),(78,13872514559911175979064),(81,175930249535505),(84,117660227911766),(108,42041886280971223250414596492289032251),(131,120410684416142),(158,1139547611231699154),(159,1612345848116092966),(175,9150548933141957623869),(177,80273610948643),(182,873790146729820294),(183,873792345753075846),(184,873796743799586950),(185,124804368777350),(187,2535598340524405674358819565035568),(188,14905419600110310195234),(189,873791246241448070),(190,873793445264703622),(191,873797843311214726),(198,107214464712872),(205,10847144912192706764806),(209,100066833784966),(210,9187577560622870315190),(211,126455112851590),(215,490066093753129244513101901416082075967560),(224,69823878784448976383066262),(225,481936841202163762),(227,136905573990569),(236,10994736881380184383498),(240,102266125508746),(241,128655344107691),(242,128654404575370),(243,128655344099466),(249,3166841946426044125748030028604974470801891354),(258,8486470663288824971407),(262,109417121718520516639801386),(272,139102919409821),(278,100615448510550),(280,16107577488),(281,7933050325029493072014),(283,76473561128674390548431036),(291,16617053857906804222975521130776256530),(292,282280554095039643588122443794),(293,11289920815357093109778),(303,837769598330101906),(304,1089973376620331187),(305,1089971177462849682),(306,1089973376486105234),(310,8892294512816187121750),(312,130873009199294454394388522),(333,15772459121),(348,1360119526280503334),(387,960671695881713977011655163933),(403,138551150198940),(404,128106997809320),(420,14794739153262386675778),(432,16617195862012337906097615151594356742),(438,6937391252185562137352696987500616),(440,932356187030143111),(442,73148498426729117535846543),(447,977398780709625990),(448,1035941177416278150),(449,1035947225669755014),(460,1103501219409182857),(467,2028466290842674116885172300431366),(470,12175256455500821782538),(471,17614299378252118969355661541422415882),(475,9335106446426121650314),(476,76473708734147778764562586),(481,981897982156300426),(482,1053955576194228362),(483,1053962173263995018),(489,873799495061913738),(496,9187577545776375971992),(502,15705333967),(503,1089992620221554834),(504,842270997188313102),(517,2028466291749516060052333485178886),(522,134702725243050),(525,950361788171845811),(526,282280555275775397087943393298),(527,6937420966373282454330931436748870),(535,1089990970954121427),(536,981902380739747986),(537,1089988771796639890),(538,1089990970819895442),(539,1089990970954113170),(543,921139219441970303187357696050),(545,131953609793590),(557,1139544862318485692),(585,2434136767347830231678982132613144),(587,8412692696941886718105),(593,136354006221005),(607,1053963822531436699),(625,2515266406971510306941989988876316),(626,9335079443522806939842),(627,8412710713539151020189),(635,138553297944732),(636,1094495120471548054),(640,1099011915446534322),(648,194620672491619),(649,194621209362531),(650,194621209395299),(651,1139531114865729645),(652,76473524235186243129000075),(653,963870386017198219),(654,16242262243),(685,2271889873848535090615370251567138),(686,2434149150677748454006948261855266),(687,13282196226605859799080),(691,134706416558269),(695,1080992019110232232),(696,1117020816129196200),(697,1117024664621220008),(706,9335174031210683580598),(707,131951059927119),(713,8670992143371883397274),(722,2271899778577775211286597128749090),(723,2515288693821595256373964144181282),(724,13429788193594314162220),(731,1080994218401956011),(732,1135037413930541228),(743,544997683627753528),(768,599229175598864247485581377675),(769,100615380688935),(770,2535600817311215543840439949131810),(772,2434178864865948503441732438204450),(773,931043344219167655751412285492),(774,138552827920470),(782,9335169527061367193780),(783,1117027414004367540),(784,9298262511619103187123),(785,1135043461982617780),(798,8634058074443668545626),(804,1121523865061097589),(807,1049465171377447046),(810,517249969341432039186687935647780430217282),(823,3539038),(824,14351864145614343323654),(825,616559428347343398083389521968),(826,14499438098204019736582),(827,14647012050793696149510),(828,14315123789751604543522),(829,2312442300355490579888528234397714),(830,14942159955973048975366),(831,15089733908562725388294),(832,15089887040847405711394),(833,255045873673483131460744527882),(834,3449143),(835,7505387898412236316570225952514146),(836,2842939),(837,3547451),(838,6899906536318566621334),(839,13651113095330943262770),(840,3186959),(843,3318031),(844,9187442420744721891414),(845,309515236398254127624669765666),(847,3186971),(848,9335174031210079281335),(849,3318043),(850,3514653),(851,1585335794620104733),(852,14499591230488700059682),(853,14647165183078376472610),(854,14794739135668052885538),(855,14499591248083033849922),(856,3187043),(857,1139547611231617208),(859,3350823),(860,2150183023526277184971203076702218),(862,176474837827622),(863,120409141239978),(864,51679865389070),(865,9298239962829606862936),(866,3547439),(867,11326751249810657181730),(868,963869287847886934),(869,19441987887311658655405553198144315410),(870,3383607),(871,463922442357047310),(872,131956832059494),(873,7932933217693809836183),(874,3547447),(875,136903694680169),(876,833265998635532440),(877,563001634427650090),(878,8929251051358054056050),(880,14020088512500852293692),(881,11695686131284848214050),(882,80273610948675),(886,5111783787408652626005323712716967),(888,3547457),(889,3187015),(890,2028448957264014187361744988487686),(891,14647165200672710262850),(892,3318091),(893,3318099),(894,14942313105852063088706),(895,15052993570294320398402),(896,80273610948709),(897,12064621030353373036610),(898,4612194984015864283195),(899,12212194965348715659298),(900,1035908187906162790),(901,3481935),(902,3514703),(903,131955758317654),(905,3187027),(907,1089951383434608754),(908,3383639),(909,3449175),(910,3514711),(912,139104060121269),(913,3383643),(914,3416411),(915,3514715),(916,134156727894099),(917,1080944184179867760),(919,209463274078296),(921,3514721),(922,702641815480746012),(924,1116972981198831736),(926,3383655),(927,15369437304),(928,3449191),(929,837768498281513018),(930,120409074057386),(935,13651108587333000773682),(936,3416427),(937,4243165518152600313882),(938,932357836096258187),(939,117658012532764),(940,113262181089338),(945,1053922586415644778),(947,117657475661852),(948,3481969),(949,3481963),(950,103366643761291),(951,76473708765672976156090523),(952,9298276039463032791218),(953,3449203),(954,102814606057614),(955,118211594363033),(957,511805285337479959051515661745160391819330),(959,15705358563),(961,4464634535077707710520),(962,102816753819818),(963,8486326530505945825414),(964,136355885244595),(965,136355885326525),(967,113809789468811),(968,73450914385104509913620614),(969,76473487157030168680571050),(970,6308724784),(971,995415378779332754),(972,3407966),(973,3440734),(974,3473502),(975,2809950),(976,11585118278274758623261),(979,837771247530205330),(995,684627416971264024),(1011,37783396497502685851615326),(1028,819735405792378934),(1030,837749804301860922),(1032,824256598411174023),(1033,1026919683100868776),(1035,927821796849270862),(1037,14315123807345938333762),(1039,981864992377716826),(1041,175925820325917),(1043,481935743771099215),(1045,9003105606939157643476),(1047,2454431560583041301546289728946210),(1049,76473192157756421951676594),(1051,8486335540454717833350),(1053,1135006073687965820),(1089,126457998663827),(1156,1094495120471548102),(1157,13429788191944845393964),(1158,136355549659256),(1159,196819561537603),(1160,196819561537571),(1161,16107815056),(1162,1117019161626460249),(1163,8486186887577791701081),(1164,68725785362461),(1165,1117024659184681049),(1166,3449209),(1167,544997684231733304),(1168,139104597278893),(1169,3383599),(1170,13872496542763753201752),(1171,3383390),(1172,76473708662090184122540187),(1173,544999332895195192),(1174,2891870),(1175,3383611),(1176,131956831551590),(1177,133606032556210),(1178,2028448957264014187371642338213922),(1179,3481959),(1180,4243233078744483151910),(1181,118211594215559),(1182,544992735825428536),(1183,4464634545523806421080),(1184,1103511116020621519),(1185,100617260548153),(1186,1360143716006101034),(1187,136355549151352),(1188,21475762232),(1189,1080983767806247005),(1190,3506270),(1191,1080949679992578107),(1192,12483428410),(1193,1360145915297792014),(1194,8965991420966902775942),(1195,118209782169742),(1196,1396182408629731366),(1197,1441220604195176496),(1198,1135043461982617785),(1199,109962371203209),(1200,837771247731761298),(1201,139104596893867),(1202,270248416456818714),(1203,1121523864993988761),(1204,1139547611231568050),(1205,963850593868234838),(1206,176477925245016),(1207,3121473),(1208,131955220676625),(1209,3468402267056799105098),(1210,3416379),(1211,1134987379708313724),(1212,1139531116141191322),(1213,3481903),(1214,32988570370062),(1215,14765744323),(1216,13651113095330943262802),(1217,8080624277618901082254),(1218,544999332492312632),(1219,138553096110173),(1220,102264849965114),(1221,16980418780),(1222,131953878761530),(1223,1117010361103884343),(1224,1117010367546572857),(1225,76472970792326687528386754),(1226,1117010367546597430),(1227,3416445),(1228,16980418748),(1229,16309330098),(1230,842270997189091467),(1231,9335151499467107565724),(1232,423388948413775920),(1233,120409073827982),(1234,64986662719836433367130265),(1235,986407080079573139),(1236,7932924192900087103622),(1237,102814740168794),(1238,14430003350),(1239,1139547611231699122),(1240,1139547611231748312),(1241,9187528005075795230806),(1242,113260167569436),(1243,8486484121853924925523),(1244,8929260079443331440723),(1245,138548934582331),(1246,1035930179346415677),(1247,1089973374874959933),(1248,1135035759427665981),(1249,534854176828931903333271257224),(1250,16309330130),(1251,16711983288),(1252,842274297670213779),(1253,131956025802831),(1254,1414189110893436954),(1255,131956026753114),(1256,21475295249),(1257,1117012564556595289),(1258,508963386432888854),(1259,119856432029786),(1260,563013731270230072),(1261,1035947773277192231),(1262,75264598406562216347639958),(1263,1135037413930401964),(1264,102816753819802),(1265,27649343544),(1266,837755298839748666),(1267,73450730012249808406995078),(1268,16616688732438838669006218255830958086),(1269,29922832695026112912244742),(1270,264949393987766173110248816646),(1271,842258352066740240),(1272,1693419988129865753),(1273,3416435),(1274,73148055835466941607329927),(1275,1360145915297710094),(1276,1117021357562339383),(1277,32988570402830),(1278,13651153631026661179442),(1279,1139513522008596634),(1280,75264635363109006095352008),(1281,8634062630277010899082),(1282,968374534997622918),(1283,1135028616293875868),(1284,136349642858551),(1285,270248416993689626),(1286,968374534997680271),(1287,1116994970223206443),(1288,118210855911559),(1289,7600752195183987212422),(1290,62266837853083007162859654),(1291,128652524994639),(1292,120960977617083),(1293,119856431841359),(1294,1396172513092231190),(1295,119860593033306),(1296,136353267449976),(1297,10334953487),(1298,1612345298024710199),(1299,119860592590865),(1300,9298248997517256466510),(1301,133050571571313),(1302,175929981067312),(1303,9298248963432396005392),(1304,1974499),(1305,1139547611231781052),(1306,139104597278781),(1307,96723400612530075793555512),(1308,1139544862318485724),(1309,8486321992267675230262),(1310,136352528539703),(1311,9335151511563211866284),(1312,1139513522210095274),(1313,1117027414004408500),(1314,1445686270402904086),(1315,8458366497383650343857979038072858),(1316,139100838338653),(1317,990912328639144083),(1318,117657408553039),(1319,139104060407989),(1320,76473708765686722736128212),(1321,5132053817913626334644123978662043),(1322,9187577558973266985127),(1323,11585073225236054728730),(1324,1630362445917274171),(1325,5111783787408652626005323712725159),(1326,13355960682153647882282),(1327,1414189110893436978),(1328,59822521210098784730603259450071048264),(1329,13577348635934797389872),(1330,1396172513092231218),(1331,1657391190910009447),(1332,544997684231733273),(1333,1139531114798727325),(1334,1121528814205739184),(1335,9150670557825929183400),(1336,14698438810),(1337,1139547610761617589),(1338,1896078671618916402),(1339,118761685926041),(1340,753752),(1341,1058466323049865370),(1342,16107307057),(1343,14020088508102268911676),(1344,1094495120404332698),(1345,8412710711340798935190),(1346,113813010833543),(1347,972895728220422279),(1348,118211594494102),(1349,120410952851598),(1350,968389382498336903),(1351,104576031423286146071388186),(1352,136351858401432),(1353,120410617782426),(1354,1026942225236975816),(1355,5111783787408652626005325860470984),(1356,1914089222441615402),(1357,113813011087505),(1358,126456253702278),(1359,1035928531555762310),(1360,1135011022027186332),(1361,9298280542513307254996),(1362,1042418959786412277014991396902),(1363,1094477526070509718),(1364,1094477526070542490),(1365,132506990739505),(1366,139104060383445),(1367,990912329109119178),(1368,4908912642396202648349303235002568),(1369,60487216347533177735584826015986638892),(1370,9664315441),(1371,1035911480870232088),(1372,1103503417425625244),(1373,64684283546847403920375894),(1374,1139539913039519898),(1375,133605831188693),(1376,1094498968963555482),(1377,1121530462063894697),(1378,8154384215269987958920),(1379,1094498968359362743),(1380,4612231017210527285304),(1381,6308986968),(1382,423388948615282714),(1383,1139544860908757149),(1384,68725584314442),(1385,8634067138824709456076),(1386,175930249510941),(1387,8966171564952266162314),(1388,120409141239986),(1389,13356005721448725102666),(1390,1040449725517127830),(1391,1558314196654440474),(1392,8389091376),(1393,1099011914909311159),(1394,102815746965565),(1395,8966176068551893532811),(1396,15052993570294521757762),(1397,1585333595596881945),(1398,14831829080),(1399,3800452665933491200022),(1400,68725785690141),(1401,4612231017210527318076),(1402,563013732344250460),(1403,100616656593031),(1404,8389353560),(1405,423371354281492506),(1406,423370803921633306),(1407,75264044968212307621019794),(1408,563001636373856285),(1409,423369154989801494),(1410,4464535452035131523097),(1411,118761685926023),(1412,1121530462130856089),(1413,1053945129088532618),(1414,69521204589670402503540930),(1415,1035929081647374514),(1416,1035929081647349928),(1417,75264487744119319828168821),(1418,824256049930616982),(1419,3468402265407464554518),(1420,1121529913046130869),(1421,73450582312183786861117594),(1422,1121530463808970968),(1423,1139547611231781084),(1424,75264598406563314047271062),(1425,1080992019110232231),(1426,76473745663680668939780273),(1427,74961333870937287085834423),(1428,1058466873409683661),(1429,9298276039463033012434),(1430,1121530461929537689),(1431,1058466323049701515),(1432,1040450275608510671),(1433,175929444196377),(1434,101167352135815),(1435,52174511276858908223245567086349860904),(1436,7584071736),(1437,113813010628679),(1438,1099011915244781735),(1439,133605831123122),(1440,9335151511563212128460),(1441,103366643826845),(1442,15089999657227509891106),(1443,16617114724944771795730637837180223498),(1444,124806851911818),(1445,119861331779735),(1446,128654404575375),(1447,66526762164272),(1448,1630362445917470779),(1449,981886983818403975),(1450,133603012305043),(1451,100615380738099),(1452,1139531665762771132),(1453,13355929156955920785479),(1454,1094492920239800467),(1455,1040449725516931207),(1456,563013731404709948),(1457,2332724719933924086383570313297926),(1458,29058629688),(1459,6308724792),(1460,567652471836953652352421959925243681923154),(1461,968387732895309959),(1462,2434166482744992868098160277864488),(1463,2271899778577775247328590166507564),(1464,51681006387229),(1465,2535581007851665260734022372622370),(1466,5132066196407620016681475903127746),(1467,626472924218563573681246240962),(1468,118761685434451),(1469,136903694680181),(1470,51680737886233),(1471,74959009283906837427200087),(1472,103366642786331),(1473,118211594018951),(1474,9335079443521531822237),(1475,118761685459027),(1476,2515296122368525333366585419956258),(1477,118761685827667),(1478,8929206035155875692742),(1479,8412683683694915371161),(1480,103375480398456633684475911),(1481,931043344219167655751412547668),(1482,1139544311555875029),(1483,972895730301067417),(1484,1139544311555596466),(1485,1067481768373346442),(1486,14942313105852264448066),(1487,916177787583101432530488442964),(1488,7158165463545855164550),(1489,13318999609771288756258),(1490,544987238132842521),(1491,125906430140503),(1492,1058466873409224843),(1493,136349643120727),(1494,626472924476817976968210743453),(1495,136353804386393),(1496,76473524199153047258488986),(1497,76171477324290564715634866),(1498,986391685037965469),(1499,409875948562153501),(1500,134704335896755),(1501,73146911988722182323912850),(1502,8929066404872709161106),(1503,1396214294534086678),(1504,73449401720555920811966598),(1505,1058449279075721355),(1506,27649310768),(1507,8929215044004330766538),(1508,101167351947411),(1509,11806479223655571611689),(1510,68725785452592),(1511,626472924366146514227314466984),(1512,4243215057748501389391),(1513,1139544311555612853),(1514,128657021952147),(1515,517282369375258677201055587897399556145186),(1516,1666466566462398514),(1517,1666447872617250931),(1518,70730278001249820706291850),(1519,599233709292125307270466224332),(1520,1094477526137757862),(1521,13761721467540317995042),(1522,972895730502123655),(1523,114857140314784724117061689),(1524,1139544862318362829),(1525,8929061901822569136274),(1526,1089998115900416135),(1527,1121523315238314134),(1528,136901546647641),(1529,136905572950073),(1530,614082943879645299614740561980),(1531,9187505488733838868674),(1532,9187505488733100589209),(1533,9298280542513911234761),(1534,175930249535544),(1535,70428452361209932601024662),(1536,1094495670428213395),(1537,175930249535536),(1538,1139547610493149365),(1539,75264192600716640591208649),(1540,1139539913106481325),(1541,1139547609687875765),(1542,505132735110880798464608911496),(1543,9335142501614171562171),(1544,8929070911221921120426),(1545,1090000867967975594),(1546,522480785271013458),(1547,842273746773524627),(1548,1121529912375042229),(1549,986394982230483078),(1550,1121523865061089449),(1551,1121523315305275561),(1552,1630433364417462314),(1553,963883580156223566),(1554,626472924476854024459007885506),(1555,1085497268139040913),(1556,1103483076057931942),(1557,1085497268139040939),(1558,139104597016685),(1559,6752183951195412414550),(1560,626472924476817990714052501698),(1561,175930250043445),(1562,1094478076094898330),(1563,1121529911972421813),(1564,626472924476854018960980017339),(1565,1139544862318100653),(1566,626472924476876542457144828104),(1567,7584071740),(1568,8966153550553824026792),(1569,5132066197314572572741491339010134),(1570,14563393628),(1571,8929215044004330725581),(1572,9335174029561080512725),(1573,9039931532844889342146),(1574,1121528814004134022),(1575,1139544861915447469),(1576,70428415467721786926940354),(1577,68916852301775236653883546),(1578,76473708738656327737770163),(1579,995415378108162204),(1580,15089945614031377539106),(1581,42041886283441057076091873520400384048),(1582,1612398074985767010),(1583,297140974714950986839901093940),(1584,8966167083895043580058),(1585,1094493471136465043),(1586,1094493471136735379),(1587,1121529913046393045),(1588,101167352135833),(1589,1094477525197996179),(1590,1121530463137759433),(1591,1089990971155439762),(1592,1040450275608486035),(1593,1053925882802675799),(1595,9335169527061703000269),(1596,1121530463137489065),(1597,12618090910408166268950),(1598,12618090910408166268998),(1599,232760536037143348928926007322),(1600,8966104026902922125513),(1601,1089954680358510679),(1602,1139547609419415733),(1603,423371354281426970),(1604,9298280542513306992820),(1605,8929061902373466046630),(1606,279804675123363607700318855202),(1607,104575551798932480008347677),(1608,7969961822627082592394),(1609,118207835914375),(1610,972895730904776839),(1611,131953610326070),(1612,100066094661648),(1613,113261912399926),(1614,856719797112531394326944243738),(1615,563001636373790749),(1616,100066094866486),(1617,1116992766971658265),(1618,122105972384090723415695394),(1619,1116992773280178230),(1620,14020088505352482938909),(1621,131955221250102),(1622,1058448728715903115),(1623,282280554095039643588122443803),(1624,1711543788650594357),(1625,1747451634491203618),(1626,128107534688406),(1627,1639378441600868396),(1628,175925820301337),(1629,1819509228529131554),(1630,120410617757883),(1631,102816485294234),(1632,819754099772031030),(1633,20771641885508747572701023550583504930),(1634,131951596527640),(1635,409875950105501722),(1636,133605831155925),(1637,1139513521471725722),(1638,981904030141407378),(1639,1139544860908757171),(1640,842273196279382070),(1641,1121529913046163637),(1642,8633923006042299793563),(1643,11585118287072999202845),(1644,76472970792326687394119834),(1645,1094503367748239538),(1646,1103514961828012178),(1647,8412701705241055789210),(1648,56524034273455306490036310),(1649,238047488983054),(1650,1135011021960085660),(1651,7932942225440269975638),(1652,6899906535768877908119),(1653,247724370334785558),(1654,1044952773643403353),(1655,73148055835488931839885447),(1656,873796744135131270),(1657,8966135548799832473746),(1658,136904567341208),(1659,8486470663288824971398),(1660,69521315270132641979064454),(1661,1094498968963571890),(1662,1094498968963571893),(1663,411077715929231053555777610326019267510278),(1664,73450582456316567458594962),(1665,1117012018828214457),(1666,84122774093878),(1667,119311374590104),(1668,51681006321693),(1669,9298276039463032750258),(1670,4036603679599397980529884507149926254457978914),(1671,968391031765778567),(1672,563013731270197277),(1673,120406858768467),(1674,968357492902936600),(1675,69823878766432928203858114),(1676,73148498426729117535846534),(1677,1878064824006098994),(1678,11437499272096421175334),(1679,166033839439910),(1680,51680268075046),(1681,18112759891526742782501747786997104674),(1682,13208386729564038815782),(1683,4243233078744483184682),(1684,138548129792079),(1685,113254932381720),(1686,138552290705532),(1687,113260167823388),(1688,13208337187767973437478),(1689,126453501706319),(1690,74055635513298410416554126),(1691,73148498426727470214742183),(1692,9298194954321929101383),(1693,69521204589668203077222534),(1694,101167351849095),(1695,7158160953349493571718),(1696,136353267253265),(1697,9298276032309361516649),(1698,1121530463808970936),(1699,17115838912022541379696567684838801414),(1700,2089335804690251633263741172465674),(1701,9150675058121249792105),(1702,9150639029324163661929),(1703,76473561092627450245251228),(1704,1116991675178483832),(1705,100615649910926),(1706,878302542450212950),(1707,9298249001915302977622),(1708,13355924648408021327914),(1709,1103500670391722134),(1710,1049431082355728518),(1711,846779546229465235),(1712,968375087236792473),(1713,76171477315281164759933111),(1714,1139543211641372845),(1715,13651113095330339184727),(1716,76473708765689468830515373),(1717,132506990280809),(1718,1135043461781430389),(1719,124806650757288),(1720,8412557571359201657000),(1721,564559297457987292910505246854),(1722,1135041812513841332),(1723,9298249016208954138736),(1724,1099011914909573335),(1725,1094495120471548039),(1726,990912328102273181),(1727,68915671624569631903293594),(1728,1094478076094898346),(1729,896317493198766215),(1730,1094477526137757831),(1731,2292159898610742275262896285294626),(1732,103367622207080622914215958),(1733,8154424767462272884882),(1734,6936818046012461760659),(1735,968375087236792467),(1736,601692660903777071975251804186),(1737,66526762467415),(1738,1121521114201645228),(1739,1139513522210095258),(1740,1094495120404078731),(1741,75264635254996223537774744),(1742,824242304827080728),(1743,9003105611335123484819),(1744,68915929865476964667949194),(1745,927840490828922958),(1746,1035941176207327271),(1747,1139547611231748280),(1748,1053944579600334891),(1749,1089954680828477532),(1750,837753101695549498),(1751,8043483057952845250653),(1752,1035926881885814886),(1753,1117019163639873575),(1754,8966144560948835467414),(1755,1094502817254269129),(1756,1139544311555645621),(1757,8966176069101918019757),(1758,21475762236),(1759,11437247068317056942099),(1760,15772336214),(1762,16711983320),(1763,91282533493058972573630478),(1764,131953811923116),(1765,138555110088899),(1766,9187406391946964574286),(1767,1099011913835569335),(1768,124806113878154),(1769,14942425704639981224002),(1770,175929981108249),(1771,1040432681274515591),(1772,15053106169082238533698),(1774,6863017558368784269427),(1775,15053106176229534048322),(1776,1914089222441812010),(1777,282280555275775397087943393307),(1778,50180425894264476946820392258879422498),(1780,20771641853317772894963115909533990946),(1781,4612194984015730294826),(1782,413),(1783,381),(1784,68727262249020),(1785,8966135553199758000274),(1786,9335016375532414804054),(1787,12765570287405265018909),(1789,432),(1790,321),(1791,491576),(1792,1139547611231649980),(1793,4243174508307478405146),(1794,117658012754006),(1795,68727060807739),(1797,891425031574052344718489354278),(1798,13577366650333239771184),(1799,233649039785998),(1800,132505513279574),(1801,131956899233878),(1802,1711436585662898236),(1804,129206978478166),(1805,4125806661722910743014263376384913609589063714),(1806,9335174031210683621558)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577436,get4 s2577436 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577436 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2fd235ac5bd1c25 0x370445c864b02be 0xf9c707415f8002 0x322c693879d031e) (w 0xb342b58da7117a 0x7540548df50642 0x11f4359432190be 0x1334198850b0556)) (q (w 0x24bc58f87330dce 0xc9416f85b30dbe 0xbec4d78bd3046a 0x1a043a68e0a925f) (w 0x8ec3a0868317eb 0x70c3cd83a9048a 0x24bc45e850f1a4e 0x22ec2df889d0642))) (q (q (w 0x1e5410f821b0432 0x22cc43b88b70efe 0x57c31280a91032 0x370445c885f03aa) (w 0x1ad417d80010c1a 0x22c428b8b508643 0x349c3cc83a50ea2 0x2a462188bd0a1e)) (q (w 0x369a28bc85f03aa 0x28cc61d85d30d32 0x2e245a846998c1e 0x70c1d187510476) (w 0x22f42878d270f32 0x145c3f983010d32 0x316c44e821b0432 0x22dc06c85c90b7e)))) (q (q (q (w 0x192c05488191166 0x1ad445c885f03aa 0x46e0815f0642 0x5643e940d98c1a) (w 0x9ec14082a082bf 0x145e1d28a588643 0x842306c61b1915 0xad43f446998106)) (q (w 0x24be2418d408d6b 0x35fa52cc21d1459 0x10144804c43824a 0x31d60fe814c98b7) (w 0xbe2497c92f0a15 0x32ea550c2f31542 0xcf42334d418cfa 0xffc37f4dc18672))) (q (q (w 0xcd26e1c48108fe 0x2682112c2b1044a 0x1b8c18a4ddb88fa 0x1b8e2098acc862b) (w 0x1fc26f3c3f911f9 0xfe447a4df58626 0x38261b28a249bf3 0x6962f585ed0349)) (q (w 0x1efa707cbf10bc9 0x24bc2858e138906 0x34bc2708d2c925f 0x1ef2497c92f1c2f) (w 0x23fa70fc8ab07f6 0x388628584050906 0x2742711c4530c41 0x289a712c9270dce))))) (q (q (q (q (w 0x1292513c50b09a6 0x190c320844d072e 0x2d862698b609c4f 0x38a648083f9115d) (w 0x1f22715ccc50fa1 0x3682651ca091946 0x190a6d0c18d001a 0x20aa716c61b05a2)) (q (w 0x16c43344e2f8c1e 0x38ce5c2835d1c63 0x38d6114822b1025 0x38de3dd85ab0f71) (w 0x24e271cc9c511c1 0x1b7271dc19706ca 0x20c4fd46dd91c2 0xc746b249fb843a))) (q (q (w 0x1efc15a87a89c7b 0xccc198821d1c7f 0x390e1fc88fe9c83 0x2e6e030858b1735) (w 0x1eca722c22b013d 0x2402723c7c109a6 0x32ea724c7ff0626 0x136c37f4e4b8dfa)) (q (w 0x209c4444e4d89be 0x32ea727c33d10f6 0x8d457d4e51973a 0x35961918d649ca7) (w 0x395644f81130fe1 0x229a72bc387083d 0x148c3174e598b76 0xaac1534e5b8a4e)))) (q (q (q (w 0x39761098335031e 0x397e2cb85171c6d 0x12da6e1c6811b85 0x13443cc87250796) (w 0x398e0b98df29cc3 0x399619889491c91 0x399e0068d711b2d 0x39a609b8135102d)) (q (w 0x1e92735cb451bb1 0x9fc4094e6d87f6 0x39c657c88569cdf 0x23e2739c2fb040d) (w 0xc1c04a0f941e 0xc5413589589ceb 0x39e618e8dba9cef 0x39ee2d783231465))) (q (q (w 0x2d3a73ec3f71bb1 0x13543714e7f843e 0x1b8e45f88031206 0x14f2740c3f910d5) (w 0x63c6904e838a1a 0x1dfc0d081729d0b 0x12dc5b184b49d0f 0x3a260cb8d3096c7)) (q (w 0x22a2745c3650a79 0x1b22746c8a70b32 0x1ad44014e8f862e 0x210c15a88ac8d6b) (w 0x330415a8d509d23 0x3a4e740885c9983 0x1caa74ac4ed0cd1 0x3a5e00680070022)))))) (q (q (q (q (q (w 0x24d274cc2290f5d 0x3a6e461881d10f6 0x20b446d888d1269 0x23ec26988c89d3b) (w 0x17c405f89609d3f 0x184c6a24ea18bde 0x3a8e1fc88169a8b 0x369a752c1170cf9)) (q (w 0x4547524ea78ad6 0x3aa618e88129d4b 0x351e2318d4708c9 0x3492755c1f91b41) (w 0x285c4534ead832e 0x3ac6241892a9d5f 0x17c2759c1d50f71 0x335c4674eb5850e))) (q (q (w 0x21bc47c89071006 0x21ac0ea88f499af 0x3ae623e84769d6f 0x270e07489c31ac1) (w 0x3aee30d8e270ccd 0x440068007103d 0x3a5e46e8e968023 0x22b275ec36511d9)) (q (w 0xfe475fc7d10922 0x23140084ec19236 0x3b0e248886e8023 0xfec3df84910f45) (w 0x3212762c50b1d7e 0x12444834ec78592 0x3b0c3e54ec98fc6 0x3b2e27088029d87)))) (q (q (q (w 0x3b363f884e1115d 0x3b3e28584d31a59 0x3b461a883c706e1 0x3b4e76284d31d91) (w 0x3b563f184851181 0x3b3a765cecb120d 0x3b042854ed39da6 0x3b5e08f82f49d83)) (q (w 0x196a76cc3211915 0x1962746c8af1d1a 0x3b6e46088bf1aae 0x26ba76ec4051c8d) (w 0xe5c1944edf9026 0x1292770cda70d66 0x369c3598cc90ada 0x2b5e2c78ad69dc7))) (q (q (w 0xf3c48e84450ef5 0x1e6c2a8893f0802 0x9c553477b9596 0x11ec0188cf69dcb) (w 0x152c23d4ee7854e 0x25764a0895c8a97 0x289a311c9410c45 0x3b4c72388d113a6)) (q (w 0x2ee432049419d8a 0x391e035809e944f 0x5ca769c357094d 0x23f2774c0ef01ee) (w 0x3b32775c9011592 0x23ea776c50b07f2 0x3462777c87103aa 0x3bc64418beb0062))))) (q (q (q (q (w 0x23fa779c47508f2 0x28bc4924eeb9dd6 0x24963df89310f76 0x11e2496c92d1dd9) (w 0x1c6b94a2f86ee 0x17ba0c6c00d031a 0x35ce30786b31696 0x11d423d8391094d)) (q (w 0x3bde029809e9deb 0x187a4f2c9e510c1 0x1f026adca431ab6 0x10143da4ef9880a) (w 0x3a1674282a08f6b 0x322a77dc031034d 0x259a69bcb111a6e 0x2ffe24e80e917fe))) (q (q (w 0x1a1a510c5bf1441 0x3bb436146878a1e 0x2bd2361c9270e5a 0x281c2654eed8b32) (w 0xef45d04a07898e 0x121445d4efd8686 0x316c3e04eff8fba 0x3c0663988b898b7)) (q (w 0x3c0e3e5848510bd 0x3c163e184850fe5 0xf4a783c0951225 0x24fa784cba10342) (w 0x36b44374f0b8bf6 0x4c44e28db49e1b 0x109c5c149c5884e 0x3c464ef85d89e1f)))) (q (q (q (w 0x3c4e3df80831159 0x357225fc3d5097d 0x39468a4d5d8392 0x36760718d9c9a2b) (w 0x3552630c52b18c1 0x11646734d55801e 0x37de27e8df699cf 0x2c6a6afc0b71abd)) (q (w 0x148c2ae4b1b849a 0x35a60c38d688abb 0x367a5b7c52516dd 0x14942d24d9f84ba) (w 0x2e262928b888b4b 0x27a2629ca7118a5 0x13fc71049e982d2 0x141e2838e3a9c43))) (q (q (w 0x1bb252dc9c714b5 0x13fc49746ed938e 0x140e2818d4689ff 0x2a3a497c0131aa9) (w 0x13f45b04a8f8a0a 0x14162828b6289fb 0x17625b0c05b0c01 0xfcc2e34b6387b6)) (q (w 0x355620280149a8f 0x249269fc0f11a7d 0xd5c5ee4925880a 0x2f7650184330892) (w 0x21da492c91d1249 0x38ee19c889118fa 0x54409989f519cd 0x1d4c38b49f581ea))))))) (q (q (q (q (q (q (w 0x42c4d58daf12d6 0x44c6634753825e 0x3c562fe8934998f 0xa7a78bc5bf17bd) (w 0x3bf42634f19831e 0x3c762c1877e9e37 0x1ff278fc1f903c9 0x2c5b04f218226)) (q (w 0x1c944f98b6896c3 0x3c8e10b8d6a96d3 0x22b2792c5df0b01 0xd142f74f2786ca) (w 0x1e7e3cf8d889e53 0x350a6c4c1131009 0x231a6a1c93d1592 0x3cae2328c7b06ca))) (q (q (w 0x231a6e0cdc110ed 0x5c2796c7fb0226 0x120c42f4f2f84ae 0x24f46a18d4a90bf) (w 0x120c4604d439dd6 0x3bae3bd88f29a97 0x2c9e1a0834f164d 0x3482798c0f50545)) (q (w 0x11f45bc45338a66 0x3a8e751872a96f3 0x298a799c1d515f9 0x120c6a84c2d985a) (w 0x120c45d4d518d92 0x217c4374f3591fe 0x3cde26a88ce90bf 0x14f279cc5ff105d)))) (q (q (q (w 0x10241af85e70c06 0x363a301c47508f2 0xd145934f3b84ae 0x24943cd4b278696) (w 0x3cf62878602924b 0x21ac4338f0b10d9 0x154404e4f3f90e2 0x3b2448d87810fbe)) (q (w 0x350c4938491122a 0x17cc2278ef4813b 0x10ac632825b01de 0x269e07789a69e83) (w 0x1c243958a690f8d 0xef409884c69e87 0x56c36189871e8b 0x1f8a361cacb099a))) (q (q (w 0x1f7a7a3c7dd1c0e 0x1f743f187d91e16 0x1d4a785cd43058a 0x2ebc7854f49823e) (w 0x1dfc58d8d0a9e97 0x2a9a58dc25915ce 0x2c6a7a6c2590f0e 0x2aa27a7cf43025e)) (q (w 0x220c05a8ac715ae 0x2ebc7a68f4f0016 0x2f344c64ad79e96 0x1b0e3618c5b14fa) (w 0x263657c8e0710c1 0x263462dc8991dd5 0x263649387811cb6 0x3bae1e083bd0b8d))))) (q (q (q (q (w 0x1b0e5d78ad70d85 0xf3c26c8607105d 0x2b2c495893d0432 0x21ac3ee82c5179a) (w 0x20b4446890111da 0x10b457684c49e9f 0xa940c181a69ea3 0x48c496895d0c46)) (q (w 0x17dc3bf8f51016a 0x3d0c12d842d0be6 0x176c7a7898d0d86 0x48e5d78f4b15ae) (w 0x261a311c3031ba9 0x188c3ee46c382b6 0x2a7a311c90110d6 0x330a496c25701de))) (q (q (w 0x30fc04e87e704de 0x1f143e687df0bf6 0x1234764891b122e 0x27678584910912) (w 0x27412c80f5153d 0x3d1c761409d8246 0x245e78587e78922 0x1314261805f1e85)) (q (w 0x263426684271e82 0x245c2ed8f4f1596 0x2743f3809d0246 0x48e0ac8734813b) (w 0x1f9e0ae8f0702ad 0x305a48bc15d1249 0x272492c9c9153a 0x226449a4917922e)))) (q (q (q (w 0x249606e8924926b 0x13340928eeb098d 0x2be456587ff1196 0x245c395890115e2) (w 0x1e52092c09d124a 0x37646e98b451976 0x2f6c54f49179596 0x2dca4aec0e908ea)) (q (w 0x1fc24c6c8291112 0x3bb44c685c31786 0x20e449a498d9232 0x14940fb898d126b) (w 0x18b431582c30ba2 0x9bc28483f907fa 0x87c61f894905f6 0x1d94373848d0912))) (q (q (w 0x3a4617498d924e 0x24944c6896b1393 0x257479a49258906 0x27cc4928d7711fa) (w 0x49423e809d0f32 0x24960748f3c824b 0x372c0b98d631741 0x4940718f4c92bb)) (q (w 0x17f437e4125813a 0x100417f8179127e 0x2264479890507fa 0x26367038c3f1072) (w 0x18bc54ec557122d 0x223448088ed1aee 0xb0c15f898d105a 0x1e0479f8d431cb6)))))) (q (q (q (q (q (w 0xa924c6c125124e 0x202c5b942a58556 0x7dc49a830310b2 0xafc2e883fd0a4a) (w 0x252461f862d0586 0x122449387650dce 0x3bca49ac21f091a 0x11f424180d901d2)) (q (w 0x2636092809d131a 0x38524c4c98910d5 0x21b2397c4d30e5e 0x18ac2fd83310606) (w 0x194c533886695af 0x1e0472d8c5b1c0e 0x249c61f8acb0eca 0x2dce092898d0bb6))) (q (q (w 0x3adc1e0812718a5 0x245c59b872b070a 0x232c10d82191802 0x30cc19884cd0ffe) (w 0x2b2c5788af9179a 0x236c446882d0bb6 0x249c373830311ba 0xa24435866f0d16)) (q (w 0x26340928b731202 0x2f6e0ae891296e7 0x24d6092893516e5 0x7d41e681931d39) (w 0x181c32d853b12b6 0x1e343a086270c56 0x249c3cd84fd0dce 0x23b4246848915a2)))) (q (q (q (w 0x232c269886b0606 0x109c1af89351202 0x3a423a84790812 0x2dcc23e848301b2) (w 0x27604e8125131a 0x49612b8787182d 0x2b8c6f9865f098d 0xbcc17c877f00c2)) (q (w 0xc74733478795ce 0x9643c3493585ea 0x263604581568f0f 0x24d649a81db1ccd) (w 0x19aa3c3c00b0f0d 0x133417d8a670b2e 0x2b2c3ca87650bf2 0x87c335c927127e))) (q (q (w 0x1f641628b3896e7 0x2eba59cc09d16e6 0x332c0b04b7381ea 0x30060ab808b00b2) (w 0x24b43e38b73025e 0x27459c8491175e 0xfc412b8d549673 0x55c0ae807d1e0e)) (q (w 0x5ba1f8c21f01c6 0x2dce17a82f304ae 0x4bc1f8c3f11671 0x47c4d4875298a7) (w 0x1d4e0718f4d0256 0x1d4c09a866b0e11 0x87c04e83f118a6 0xfc4e1466b9672))))) (q (q (q (q (w 0xfe49a84e50596 0x4bc67080e91575 0x2ce4335848307e2 0x249c17d89e287e3) (w 0x232c300806105ea 0x22ec3c388fd0f3e 0x32407a82c50016 0xfc404e87dd1802)) (q (w 0x19ac07187e68cd7 0x131c2c586628cd7 0x2614266894b0bf2 0x25f22c5c2c5174a) (w 0x55c0ae807d14fa 0x1af635e83328ea7 0x37414f818f0ea5 0x36842c587dd0596))) (q (q (w 0x3cd417d831f063a 0x2dcc1db82f91b2e 0x1cac0098257125a 0xfc446e809d0cd6) (w 0x4bc095872a8b17 0xfc61f8858b0cd7 0x2c5a2c5c9bd187d 0x132c2638409099a)) (q (w 0xafc2928d228ea7 0xff448789110586 0x1d943a0894914ce 0x249c3cd8c3f0dce) (w 0x17f449f479f8aa2 0x1e7c29284890ef6 0x1d042008a67121e 0x1544493879b0eca)))) (q (q (q (w 0x56c49845fd8c96 0xfc404e85fd0b16 0x120c23a80d8813b 0x8b44d4458b88fa) (w 0x118c06c45fd825a 0x1f7416289d08f3f 0x1f9e0ad81590f76 0x29f4487c15d0fb9)) (q (w 0x1ffc1808d091baa 0x21ac49386e70fce 0x17ca04ec09d07e2 0x3bc60b43f18846) (w 0x24c64e487c68fcf 0x5ec0bf80fb05ad 0x116459389311742 0x272627684c49263))) (q (q (w 0x20ba4f1c31f16e5 0x375465c893d05fe 0x2aee49386e7058a 0x15f4046839f00c5) (w 0xfe428788ad15b6 0x251c47c80690b32 0x1d4417d88031786 0x240c3cc8c3f1232)) (q (w 0x87c47889071636 0x16745f1406391fe 0x23e4287857d087e 0x9640e681df1206) (w 0xbcc17a826f046a 0x1d444f982fb1292 0x249c3cc8c3f0dce 0x24d40d488e3106a)))))))) (q (q (q (q (q (q (q (w 0x23c447280630c96 0x734742406391fe 0xbec4a482ef0556 0x95c4938c3f0dce) (w 0x23fc10f80630e72 0x6a60ad87be80c7 0x21bc6848803080a 0x27403188ff043e)) (q (w 0x10ec1348d8680c7 0x2b2c7308afb0802 0x34240898df70662 0x249c373830109aa) (w 0x12d2134c94d0e4e 0x25343938acb16f2 0x251e3c38b1a85df 0x200a58bc12f00c5))) (q (q (w 0x20d44678269023a 0x4c443788e3112a 0x2ce607a82ee964f 0x23fc0318b17164d) (w 0x4ac39c4b17813a 0x2c9e031809d162e 0x20d4134811b1005 0x233c43788e3112a)) (q (w 0x18c58b873911fe 0x1ce4096809d164e 0x18e031809d162e 0x2ebc44e815d1499) (w 0x29362df8acb0906 0x1fc258bc0e302c1 0x20042418bd10b7e 0x2c9e26a87fb0fe6)))) (q (q (q (w 0x3243d9815d1801 0x16fc44f8f2b07f6 0x2334241894d0e3a 0x29344c38b271162) (w 0x115c0a64a4d928e 0x9fc30f805508af 0xc7c33382f505e6 0x1cb45658ecf099a)) (q (w 0x16fc031461f924e 0x5645d7815b0c3e 0x187e0318947149a 0x38924a3c3651155) (w 0x187c3ea87b3058a 0x18c526815b02b2 0xd4c2238d3a8c3f 0x3d341028a4d886a))) (q (q (w 0x2c4ab80f5012a 0x5ac2f3461f8c3e 0xf441234b7982d2 0x2da457a85e30832) (w 0x3b6c6a58d57061a 0x1e343cd87730f32 0x22f44598877124e 0xee01d809e96d3)) (q (w 0x2da25f1c0eb0249 0x22dc45c8b698a1e 0x2b2c2418489091a 0x364c4b54c17930e) (w 0x120c45e4c539b5e 0xedc4c38c171596 0xb641448c5304ae 0x314e4968930982f))))) (q (q (q (q (w 0x179c1c385ff048d 0x104c23080a1182a 0x241447989770a1e 0x133c2688e9f1182) (w 0x2b2c57c8e3b1cb6 0x1dcc48e894d0e3a 0x134c5b442478f36 0x352c45b88bd1172)) (q (w 0x91c2418489091a 0x104c3a742478512 0x224c11a870916d3 0xedc00988791116) (w 0xb6460b824713c6 0x187c3cd877318a6 0x792123c0630b76 0xbcc17c81fb0b76))) (q (q (w 0x187c031824704b2 0x18bc1618a9c848f 0x24742fd8ac91866 0x278e49386e70f36) (w 0x187c1238be3103d 0x11944a388ee848f 0x3464064861f98f6 0x3d468c49478b7e)) (q (w 0x3522564c00b153b 0x31ec23284631062 0x316e0058d18982f 0x305e63d8c1711dd) (w 0x396c60b80c918b5 0x2b2c38e891d09a2 0x120c023894d0f36 0x293467b4c1781b2)))) (q (q (q (w 0x91c5648c16949b 0x305e0ac87da9593 0x59c0b48afd1015 0x23ac10e895298b7) (w 0xdac00e840710ce 0x1c4462d840b1722 0xe1c25684ab0d5e 0x3646e0846508c6)) (q (w 0x102e0ac87e2880f 0x20e444c89871576 0x133c2418871095b 0x56c3ac471189a2) (w 0x19a2665c9e51987 0xbec10e8ab51cbe 0x22c75781c312a6 0x8d4665815700fa))) (q (q (w 0x2c3888df30b7e 0x2be43cc87510efe 0x134420380c9099a 0x1e6c48e8e5b099e) (w 0x1c7433786c51596 0x364241894d0e1a 0x1bd2203c5c9008e 0xfdc1d28b91022a)) (q (w 0x16fc11a88a515fa 0x219c47581d51be6 0x2c2038825110a 0x1c74386877f008e) (w 0x1e6c48e8e5b129a 0x120c56584d1099e 0x12bc106411581b2 0x7540e18afd05f6)))))) (q (q (q (q (q (w 0xafc65d420d899a 0xbec203cb670f2a 0x1e241fb86670dfa 0x16fc54f8cf710ba) (w 0x2164405887101ea 0x247472d8af900c6 0x134426784cd0f36 0x133c25644af9596)) (q (w 0x2aec60b44ad89a2 0x83441488890ffa 0x12b407a8a9f046a 0x133c26a84d1095e) (w 0x1e643a88af91596 0x142441344ad848e 0x12be43485bf10ba 0x1b6c4dd81591d91))) (q (q (w 0x1ff2388c1d50386 0x37dc3888c17982e 0x305a388c94d0e4e 0x1c9c6fb8d2b104e) (w 0x83460b4ccb929a 0x37dc38885bf1996 0x2a7c2048235095e 0x45424880f50b16)) (q (w 0x253439380631592 0x12be12387990ea2 0x23cc54f82350419 0x12b443388eb01ea) (w 0x4542578af91596 0x1e643a880631592 0x16ec0314115848e 0x1b2a08ac115041b)))) (q (q (q (w 0x31f42f38c15070e 0x1dcc4a6871d0826 0x16fc67b44ad8f36 0x364257c0ef1106) (w 0x142c26784d1095a 0x218c493872d0512 0x21a428780a110b2 0x180a256c06310ce)) (q (w 0x12b423e885f01ea 0x20343cd87730e82 0x21b443388690a1e 0x180e55d87c2895b) (w 0x2640ad815d0fca 0x16fc4a380eb02ae 0x142c26884d5099e 0x38ec06c89270e5a))) (q (q (w 0x454256894d0e3a 0x12e2365c24700c6 0x19c41b681170752 0x7c1c3881b0de6) (w 0x23ac0508c7b18fa 0x209438488ef1372 0x1c7406c8e3b0d96 0x454256894d0e4e)) (q (w 0x134426787811cb6 0x91c493872d0a16 0xea425789308753 0x162a1d4c063022a) (w 0x36407a84791de2 0x91c1d4847d0906 0x96c44185f68753 0x1b2e3bf880d095b))))) (q (q (q (q (w 0x36746e081631575 0x253438e80c901d6 0x1f943f686028e23 0x55c04c815b02ba) (w 0x134426a84cf0e22 0x1c24493872d0a16 0x1b2c3bf85bf095a 0x91c08a83a900c6)) (q (w 0x1b2e25689308c07 0xea43bf81150c06 0x120c36580d88c07 0x91c3bf81150c06) (w 0x45603185bb0752 0xbec1fb86fd080d 0x2944334889f0872 0x143c2be85970b7e))) (q (q (w 0x1d4426683cf03aa 0x16ec3cc8acb1192 0x230c43d89e311a2 0x218446388c5103a) (w 0x18c06c8483119a 0xb1e16382a28753 0x101e12381150751 0x30cc579848d0d35)) (q (w 0x1b9c18189e3179a 0x12bc0314603924e 0x101e1238407153a 0x32ec48b86fb1cad) (w 0x2f3426c8c330436 0x249c37384831596 0x14ca257c94d0e3a 0x3ac43178b51065a)))) (q (q (q (w 0x199c33485f90b2e 0x249c3c0848305f6 0x14ce0ea87990ea2 0xafc1618219195d) (w 0x2d9c3ca81c305c6 0x16ec46481d50a66 0x1a2c26684af11a2 0x230c43d866f1596)) (q (w 0x120c2ed8861103a 0x20bc09f8e9a8df7 0x36209fc81d10f6 0x1bee46382890df6) (w 0x86c59b8209027d 0x30cc26c83310432 0x1b9c4618303179a 0x1a2c3cd8741124e))) (q (q (w 0x4fe56583cf0cde 0x251e49386e7146d 0x63c0e1832d1a41 0x7546b082a7046a) (w 0x1f5451bc0e90556 0x16ec4648947058a 0x2b2c266813f11a2 0x4fe46385db0512)) (q (w 0x32ec3158dd30cb1 0xc0c5e68c330662 0x1234493878d0dce 0x267c0ad87b294a3) (w 0x70c51b82fb1c4a 0x16ec11a87891192 0x23440318423153e 0x274c07a858b14a2))))))) (q (q (q (q (q (q (w 0x2074461887b027e 0x4fe03186fb10c2 0x4561238115080e 0x2dcc030800b0c01) (w 0x1802123ca710d7e 0x278c46044078782 0x370445b8819117a 0x20c46f44a3788c6)) (q (w 0x28a62fd8a291122 0xe344488831122d 0x1dcc514862f0bca 0x8643c08e5b0f36) (w 0xcc415f87950436 0x1182317c9270dce 0x8d431788c11a72 0x18417a82f905f6))) (q (q (w 0x245e4a6871d077a 0x1b9438b89e312ed 0x2f5448b870902c6 0x13142638e5b0812) (w 0x2b2c49384cd0f02 0x2c2034917822a 0x1b944f18716880f 0x28a6380870902c6)) (q (w 0x245e03185bb122d 0x23cc482874f11f5 0xbe417d82350c5e 0x10241de806105ea) (w 0x13343b984c5098e 0x4546298acb0f36 0x18be03185bb122e 0xbec32c869b0f29)))) (q (q (q (w 0x21dc4598d571866 0x120c6a582471032 0x249c3c686e7091a 0xbd402c89568e9f) (w 0x454317874f122f 0x20c46f488aa9577 0xbe411a85e51122 0x131c2048efd00c2)) (q (w 0x195c2668525098a 0x1e6c3b9878d0cb2 0x249c37383310556 0x23ec4928ec89593) (w 0x18ac56488f3120a 0x1e5419882190436 0x24b46298abb05f6 0x1b9c3a087730e9e))) (q (q (w 0x11f408a89270f36 0x18be03185bb0c5e 0x32407184630fa5 0x1d3e38e805b02ae) (w 0x1d3a492c171076d 0xec3ef474f8812 0xcfc78a403b8f7a 0xec2f385e502d6)) (q (w 0x1d3c210835d070a 0x1e5410b8219043a 0xbd417c82fb046a 0x24d402d806100ae) (w 0xafc16182c5124a 0x251c72d840917aa 0x13142638c771316 0x13341e787810ee6))))) (q (q (q (q (w 0x2b2c493894d0f36 0x18c08a862f14e2 0x22e23a7c0630b76 0x1c4c5cf850f0b76) (w 0xcc431582bf1966 0x249c3cd86e70ee6 0x22f445982fb0f2a 0x12a412388b71032)) (q (w 0x1f6a55dc4890906 0x179428782351ac2 0xcc4155862b182a 0x249c373891705f6) (w 0x270a564c79b0ee6 0x24d427282cb007a 0x13344708dab1c3e 0xfc48a403d89da))) (q (q (w 0x13b401e8ac911aa 0x132c26384090892 0x16ec248847d14e2 0x179401d403d8b7e) (w 0x13144c58409126a 0x198462885d88077 0x874315803b0976 0x8d43ca8331042e)) (q (w 0x15c17a82f905f6 0x1dcc01e805b00c2 0x16fc493879b0dce 0x11f42488abb18a6) (w 0x18bc08a8a710e9e 0x32468c403b80c6 0x396c4a6871d146e 0x255c20489270f02)))) (q (q (q (w 0xf601d800b00b6 0xfe4fe816913c5 0xfc7778d2711f5 0x300c619869a8c5f) (w 0x1a6e412886711e6 0x21b44828831095d 0xce41c3869b0c5e 0x1b9c56580d908c2)) (q (w 0x1e6c3b9894d0e3a 0x18be49387811cb6 0x10a43a7ca2912ed 0x10241cf803d0c5e) (w 0x2b2c26684c5098e 0xf608a803b0952 0x1a6c1b2803f1155 0x118469c8339070e))) (q (q (w 0x131426384090776 0x1c743b984cd1cb6 0x1e6c56586e70f02 0xfe06c8927129a) (w 0x131c21483c10e9d 0xf401f8aed098a 0x21a201ec1150076 0xc0c433886d1302)) (q (w 0x317201fcad70cb2 0x3a460a84790c4e 0x241447d87e30a1e 0x1024266803f11e6) (w 0x1b9c23e84cb098e 0x1dcc3a089270f1a 0x180c43443bb8f36 0x5a419f85210a1e)))))) (q (q (q (q (q (w 0x2942301c9fd0bc2 0x21b446f88911062 0xcfc290869a8c4f 0xfc31385e10c06) (w 0x1e34373848d15ae 0xfe3cd8773124e 0x24147778a5d11f5 0xc0c761460391e6)) (q (w 0x162c26680e915e6 0x189c01f8409098a 0x1d441dd839f0c06 0x120c06c84910f32) (w 0x45401d803d0b76 0x1a1c3ed403d80c6 0x1e7a01fc7d90fbe 0x34621ddc0c901d2))) (q (q (w 0x9fc667458b9106 0xfc1dd858a8c07 0x13144a38409058a 0x1c7408a8acb099a) (w 0x1d443cd8773129a 0x18c01e85bb0f32 0x269c54e403d8076 0xf424180d908fa)) (q (w 0x42201dc1150076 0x257201ec391072a 0xd9434d403f9636 0x21721ddc33901b2) (w 0xce469c8815095e 0x20340b184ae8b17 0xeec2c583bd12ee 0x396c2308339070e)))) (q (q (q (w 0x2b2c37387810e3a 0x120c2548927129a 0x10b4213803f01b2 0x176c26284c70812) (w 0x373a1ddc1150076 0xfc179842d0f16 0x3d423a403f84b2 0x120c06c84270b17)) (q (w 0xfc313cacb08fa 0xeec26681150076 0xedc6cc8786807f 0xeee12c8aa90b76) (w 0x324263805b02ad 0x253438e80d908c6 0x131420483bb084e 0x5c415289468c5f))) (q (q (w 0x118c064862f02da 0x3644a684830e3a 0x1314204842d084e 0xec01f83bb14e2) (w 0x189a152c063022a 0x18c1dd82a5099a 0xee08a803b007e 0x36401fc1310bf9)) (q (w 0x7ac12441158906 0x4bc4988f4883d7 0x92601d812b0076 0x4bc152c93112d5) (w 0x4ac12484830076 0x92601d81330076 0x9240318b270751 0x3d42df8a4c8753))))) (q (q (q (q (w 0x18c56583a90777 0x2f442df88168753 0x207c38b8709054a 0x18c01d83a9023a) (w 0x120c1dd80d8854b 0xa961248063054a 0x2d405d88371791 0xa7a152c03b054a)) (q (w 0x25fc11a82ab1836 0x1b9c3888afb0662 0x136c26f8301099a 0x1c2439a8acb124e) (w 0x42c0988121101a 0x7542998c86853f 0xea63b1880d0e12 0x924152829f0075))) (q (q (w 0xa7e152803b025a 0xec01fc459007d 0xec08a82a5053e 0x24c208ac2a50492) (w 0x2cfc05e8431025e 0x45401d8259158e 0x4744c342498efe 0x3ccc3fe429f92ee)) (q (w 0xa9611a811d13ca 0x1dfc14f83a91be6 0x1354266810b15f2 0x36424186fb1596) (w 0x17e44a18eb0853f 0x2ec05a80bd0bea 0x18c06c877f053e 0xa7e12481150076)))) (q (q (q (w 0x3d436582a5153d 0xbbc26a877f0216 0xa7c01d810b01ea 0x4fe1248115027e) (w 0x92605d80bd0bed 0xa7e09f81330075 0x203438086e5095d 0x42c0988c5b12ee)) (q (w 0x24a46a742a58952 0x118c0648a9f0f12 0x17c09384c30812 0x2b2c38d84cd0752) (w 0x2f4c241810b0f36 0xec2ed813f054a 0xa7c06c877f022a 0x1dfc09f8249007e))) (q (q (w 0xee106803b022a 0x18a08ac50f1ab1 0x2b2a093c03b1442 0x255c4018baf09aa) (w 0x49c045815b02ba 0x4fe01d8739119e 0x283a106c2ab1e31 0xa7e10e82110b76)) (q (w 0x13540898b390dc5 0xa7c3df815b1006 0x19bc362812510de 0x55c03e88cf00c6) (w 0x19c01d813f01d6 0x91a033c13f01d6 0xef4793413f922e 0x32445f860108ca))))))))) (q (q (q (q (q (q (q (q (w 0x5740ab8957175e 0x1c7410e87bf0116 0x4fc17d894d0f2a 0xef411042a58e72) (w 0x34244838f131006 0x1efc10e80a3053e 0x105c33842ef90de 0x11942318cb306d6)) (q (w 0x32445f8d091972 0x255c40187e1175e 0x22c0ad815d02ae 0x1b9c38e86c505de) (w 0x21bc493894d0cde 0x20d40318903054a 0x11c03388e3112a 0xa9601d88f10e72))) (q (q (w 0x22b2177c0f51b69 0x3243a983bd15de 0x22c0ae8157175e 0xa9417788bf024e) (w 0x1ce403388f111ca 0x393456541278076 0x238c44a8baf07ee 0xa942148204854b)) (q (w 0x32e410c821b0d02 0x200c3f088ad1a12 0x1efc0ad815d0126 0x19bc37386c5053e) (w 0x18c5f1886f124e 0x1f403388e3106a 0xec09380eb02ae 0x49e0778db480cf)))) (q (q (q (w 0x1b7c1988b5705c1 0x1304542429f8dde 0xbbe4908d4e854b 0x1faa1b5cd631b09) (w 0x33ba1d4c3030626 0x2541f943bb800a 0x130e4dd8a5e895f 0xfc2299c1310f1d)) (q (w 0x10ac2fb43f18c2a 0x170c3bf45fd84b6 0x18be12b83b68c4f 0x4dc3004687826a) (w 0xd0423846018016 0xf5c5e3469b868a 0x16c4d446cb86ae 0x33dc0ab84c70852))) (q (q (w 0xb5a371c0f5007e 0x5c45d082a901c6 0x1bee0bf817b02da 0xe02388c0ef19f1) (w 0x3ba45ae474f8726 0x292a3c4c51d02e6 0x4bc4ce479f8852 0x180241bcce704b2)) (q (w 0x14c03a4917877a 0x1d60cb895880a7 0x1f42494c23912b1 0x1d44764943890e) (w 0x3b4631495d90a2 0x260628d815692ff 0x1afa4cec1311751 0x1a6c68b49c3839a))))) (q (q (q (q (w 0x1b642f849e39212 0x19ca36cc643038e 0xb544e346738b32 0x189a510c18b030a) (w 0x223c1ae46278b8a 0x4c6794a2991ba 0x30a51bc347068a 0x77c0b740b38166)) (q (w 0x22bc54788d094a3 0x36244684a5d91f6 0xac0138478953b 0x255c23c83811577) (w 0x209c50b4ac981ea 0x2b5e0ad8912942f 0x29fa577c15b0f55 0x1e342bf8a8f05ba))) (q (q (w 0x2534493876b0e4e 0xe9400085990f3a 0x47298d9085bb 0x2e9410e81769637) (w 0x5640ad87d10f5e 0x418188731142 0xd441a984f282ef 0x176c2668176964f)) (q (w 0x5de44f84f70b92 0x23243d981d513f5 0x16f45868409142e 0x2c9c27b84cd02b6) (w 0x5de2dd830302ee 0x13dc4fdc15b1a59 0x65c360417782ee 0x32c462f46c18002)))) (q (q (q (w 0x265c22083f507ee 0x1e6427e8af90de2 0x307250bc0010cde 0xc0c7464b398ad6) (w 0x1ffc16e87fc96bb 0x2dce1fb8bd685bb 0x149441488f511f2 0x29dc3114ba98cb6)) (q (w 0x209c2cc840911fe 0x393c181865b1752 0x1e64378899716ba 0x133400082d90cde) (w 0x2c6a5d4c177139e 0x188a5e6c3090226 0xeba311c2d902b2 0xfdc30243af902a))) (q (q (w 0x18125ebc8250c0b 0xebc5eb85511222 0x2c3420484b30676 0x168c3038525022e) (w 0x188c5e580010b42 0x1bc458d865b0cb2 0x1e644cb87250cde 0xc0c000879b0e82)) (q (w 0x13dc59385c1121a 0x2ea42ba8177099a 0x1bc44cb8b72822f 0x21ec266866f0f32) (w 0xc0c44f881d1186 0x5dc46788cb0002 0x2b5c16e4117822e 0x1e645e6899716ba)))))) (q (q (q (q (q (w 0x17040008177099a 0x265c589865885bb 0xd6418180010f32 0x1334586844909e6) (w 0x5dc08b82dd164e 0xb760a18ac8822f 0x17ba1d7cdc51401 0x1686238863f0a82)) (q (w 0x38a40bb8117139d 0x1ca4413411782ee 0x168e23e8a7882ef 0x2cda08bc4cd022e) (w 0x470346058566 0x188e04180148c0f 0x282a394c47d15d9 0x229c18082c503aa))) (q (q (w 0x22b472a87f10fa2 0x209c64787fc9223 0x3d46794a018002 0x2802576c97f08ea) (w 0x280600087990e4a 0x1fc43e882c516e1 0x2bb2589c001115a 0x1c9c6fb4b1b8812)) (q (w 0x29dc17184090dbe 0x229c488830103aa 0x1b7e44f8e550fe2 0x3d409c8e7508f1) (w 0xad419841399592 0x1fd442383011223 0x37b43738a01119e 0x13d420483510272)))) (q (q (q (w 0x16f43bf8b9515da 0xb644bf84cd0dbe 0x23e457587da8dbf 0x44a688270e66) (w 0x44e98aca9593 0x56475f8aca93a7 0x2b22575c001099a 0x56426689d3099a)) (q (w 0x2bb44e9c40915d6 0x45c36f85bd0efe 0x9a445446df85b2 0x21cc40a889f0fe2) (w 0x3b02134c0011142 0x2b26000894d0e66 0x2b2453b84091401 0x133413489cb04d2))) (q (q (w 0x56476042698dbe 0x253439980011403 0x9a436f8001099a 0x33cc05b85f684d3) (w 0x327458946df88ea 0x1ffa564c0011caa 0x2b2464783f90b76 0x2c3420487990e4a)) (q (w 0x315a564c001099a 0x16ec4e54aeb86a2 0x17045758ac9113e 0x16ec5004ac984d2) (w 0x4266894d0e66 0x2f92134cac904d2 0x87c1974a0181ee 0x3d42a184789593))))) (q (q (q (q (w 0x11e414086d28a87 0x26bc1f88541133e 0x18fc359854312c2 0xfc64bf860f038e) (w 0x1dfc09c89610be1 0x1acc307897f07e2 0x45c13482d915d6 0x17c421587a68273)) (q (w 0x158c65a877f18a2 0x1acc16c8139170a 0x9a4307863f1b8a 0x160c3904139822e) (w 0xfc607a858505aa 0x183c57585bb075d 0x2e3c1f845418b82 0x13c45c28393196a))) (q (q (w 0x371435981390a82 0x9a4307863f038e 0x45e0008729022e 0xcd209cc0010e51) (w 0x428542699946 0xd341a784f287e3 0x45c4978a368a83 0x1e5208bc45905b2)) (q (w 0x9645d945438002 0x328c5b3458395c6 0x37d445746d38002 0x2a9c5438f4c8e43) (w 0x1e560008c3e8e53 0x30ba3d3c2b30fa9 0x258622c80f5106e 0x1ea2543c96f1b79)))) (q (q (q (w 0x29e2576c7b7032e 0x11f45c34b139d7e 0x21a47868acb104e 0x2c2a5aec00110ba) (w 0x3dc5534b6792aa 0x274c5954b718342 0x16f43bf8abf09ee 0x2b4423e8b1a93a7)) (q (w 0xe943bf80011596 0x21c4266885d10d2 0x2ad258dc5bd022e 0x210c3e88b7d02b6) (w 0x7dc5b74ab58002 0x1f6c32a8a170916 0x265c1c588fb11ae 0x1e645658e4f104e))) (q (q (w 0x285e31285db0002 0x2cae2048c451619 0x2ad400085c9142e 0x13cc1e48b27099a) (w 0x5642de877f157e 0x2c8250bc9d309ee 0x285c16e825901ea 0x1dfc4e98b1b164e)) (q (w 0x2c8216ec4f70b7a 0x7dc36349d39696 0x2bd432c824b0ab2 0x342c2fc82670c62) (w 0xa4c11a80a70be2 0x265c3c0868512b2 0x249c3cd82b5032e 0x233c2c188470f32))))))) (q (q (q (q (q (q (w 0x230c55f85db099a 0x231c43088d1103a 0x32c4725424b8002 0x2df4565848f0916) (w 0x2074461887b0faa 0x265c37381590002 0x15660008799124e 0xc6c31c8c2b05e1)) (q (w 0x274c59c80111882 0x211c12c8ac715c6 0x13cc1e483db0ab2 0x2344430824b19a6) (w 0x16f43bf8abf05ba 0x92e27b8117099a 0x2cca16ec1cd05ed 0x22a442187d112da))) (q (q (w 0x67c15045598002 0x29fa2c1c2591b2a 0x274c56346c7950e 0x2b5c27b496d84b2) (w 0x47c649424b8496 0x3a042dd824a93a7 0x3a0250bc11710ba 0x11345864a7f8b76)) (q (w 0xad45524a878892 0xc5c2c78d0a954b 0x274a55ac2f305f2 0x17b42ca87911576) (w 0x5642538b0d156a 0xf6c1ea8a87023e 0x285c27b8a8709e6 0x17b612585c1164e)))) (q (q (q (w 0x2ad622484531b9d 0xbd258dca7f10b9 0x357a590c11f0292 0x274c0ab816f0292) (w 0x65c42849d3823e 0x84410f8b6f91da 0x77c4e9807d042a 0x19bc3628b21039a)) (q (w 0x17a41d74b218002 0x16ec5904b73961a 0x92c2e08a1709ee 0x30dc0e38d9a9643) (w 0x16525c3c44908a6 0x2dcc63280f714a2 0x5145544a518e52 0x29444b6858f1b02))) (q (q (w 0xf541ed8b2709ee 0x2c8455a84f30b76 0x285c12585ed0b82 0x2a943758334828b) (w 0x13345ae424b843e 0x21a43bf817689e7 0xbec1598b6482ef 0x142c4cf87cb0e6e)) (q (w 0x133423e844d093a 0x2c7474044f78002 0x13de307883d09ee 0x13c45c28bf718d9) (w 0x13cc307817709ee 0x21844328145099a 0x45c58d811710ba 0x13ce000879a82ef))))) (q (q (q (q (w 0x17dc36a80c9177d 0x209c204866f1506 0x2d3a27bc001099a 0x2f6c58945ed8002) (w 0x3b0423e8a7692db 0x1024493872d14f2 0x13346fc8001104e 0x16f4266896d1396)) (q (w 0x210c2de8442942f 0x85c6b58aa494a3 0x22946d28b4f0f36 0x1e6e00088ad1086) (w 0x2c4e0008b2b104d 0x21405384890de9 0xa4c2ab850b010e 0x2a94399821312b2))) (q (q (w 0x1bac37789230d9a 0xad40cb83350dce 0x31ac3b14b1b8002 0x2d340a8808f0116) (w 0x1ee40e48181158a 0x85c10e85d914de 0xf6c1e484cd1636 0x23ac47c88d71052)) (q (w 0x2492590c4cd1626 0x2d34047808b18d6 0x7240c08ac513de 0x8742ec8a6f0f66) (w 0x233c4638b1b042e 0x5dc59088c3103a 0x2bac3cd8e4f0792 0x1dfc5ca84f507b6)))) (q (q (q (w 0x207650b84cd028a 0x20744238b13109d 0xf6c2668aeb0f36 0x285c3bf8b9509ea) (w 0x2c4c6fc43db828a 0xf6c4b68aeb1396 0x92a1edc4cd142e 0x22942a888431b4a)) (q (w 0x92e4568e911152 0xfdc18584891d39 0x1bac39883310a16 0x2aec562450b8002) (w 0x168c23c8381004a 0x142c34282930192 0x85c53e821b0432 0x23b415a81971636))) (q (q (w 0x236c416888d0ffe 0x92c1e484cd11fe 0x110c1258aeb07f2 0x2a1c27a85bb0496) (w 0xf6e57583db0b82 0x22b473f85bd1151 0x168c5c544438002 0xfe446588f5104e)) (q (w 0xdcc26684430b7a 0xf6c18f8999170a 0x110e5288177028a 0x1b9c36a8e770661) (w 0x249c337821b0432 0x22b47488da5169e 0x142e00088a1102a 0x1b5452c8a650f6d)))))) (q (q (q (q (q (w 0x8d476287370de2 0x47c0ac82f302b6 0xad40a2831f099a 0x38d42ec466f8002) (w 0x17bc2fb8c510cba 0xfec204847d0f7e 0x233c47c88271596 0x45c266850b0cde)) (q (w 0xc7c4cc813b0c96 0x110c3bf8db907b6 0x142e0008177028a 0xfe446584f711e9) (w 0x92c721877f056a 0xc7c4cc84f10a16 0x110c0a283db02ee 0x2b2c6538a828497))) (q (q (w 0x210c42788270812 0x13c4266824b108e 0xf6c0bb831f1332 0x274a125c001028a) (w 0x2f0c3c883b91706 0xc7c08f82f505e6 0x5141ed81770496 0xee60008acc8497)) (q (w 0x5821edc1bf1649 0x3004409817b011e 0x267c5a5831d02ae 0x334c2f78a530db2) (w 0x16f45188a87135e 0x5dc5108aeb0c1e 0x2e1a221c1450496 0x23c0bd44f7889a)))) (q (q (q (w 0x71404f808b0a17 0x14fc6b78da71b92 0x55c600850a8a7f 0x17bc52988131696) (w 0x5841f0853f135e 0x267c18e83191442 0x367c22185c70c1e 0x13dc27a83dd0c1e)) (q (w 0xf760a2824b02ee 0x2a1c4d78ea9133d 0x92c30781770efe 0x3b7a1f0caeb028a) (w 0x267c18e84439ade 0xb441f085a10892 0x12746e286b3038e 0x92c307817707ba))) (q (q (w 0x29f44d042d1828a 0x2f021eec00108fa 0x2b140458151011e 0x13340e483dd07c3) (w 0xf8417d83dc8393 0x163c0e48da7038a 0xbec26685bb07b6 0xc746b781c709ea)) (q (w 0x2bac543899f0632 0xb442c281770b82 0x72612581450c1e 0x1dfc36c80ff1969) (w 0x2fdc31f8563175a 0xb46307831f1332 0x35bc12a814305ed 0xb442c285af0b12))))) (q (q (q (q (w 0x2e1430784f11586 0x13bc61c831f1332 0x5dc12581c909e2 0x16f45894143828a) (w 0x21742668e8110ba 0x45c434886115d6 0x28042de803a82ef 0x126c6d641c98002)) (q (w 0x2e14740886f0392 0x1334432885d02ee 0x7260a18145022e 0x7946c289a51521) (w 0x30d46c0805d1262 0x28c42fe8ae30f16 0x30d402e8d808497 0x7245b8896085a3))) (q (q (w 0x72412585c70286 0x151c67b41c98286 0x10ac06e85fd0f12 0x724002800b1e82) (w 0x217453f80dd8286 0x340c15141c9822e 0x170412c80f50e52 0x72406e8ab515d6)) (q (w 0x47c61a40dd8286 0x50c0e480dd063e 0xa644d740dd828a 0x18fc2b18cb50efe) (w 0x13c45c28bf70d66 0x374307814302ee 0x5de08b8865028a 0x21ac1d7821f1bb5)))) (q (q (q (w 0x2a1c4cf82fb0b76 0x183c2668aeb0b82 0x51406e8177022e 0x30643a141c98002) (w 0x39ec5c28bf71586 0x724432860f09e2 0x3740a1811702ee 0x160c6b74177828a)) (q (w 0x5cc1688319063a 0x373c21586a116e2 0x2d2c15141c98c1e 0x39e46ca86b30497) (w 0x9646e781c90efe 0x3740bb860f0d42 0x3ae206ec1450286 0x4581892b0192))) (q (q (w 0x2b1c4048341147a 0x8d4004800f0026 0xd142f785f90bee 0x17bc3078897068e) (w 0xd1c1a2885b0a82 0x1e0a06ec11701ba 0x423041178002 0x51600084b68287)) (q (w 0x12ca0bbc0010969 0x423241c98002 0xf76000846687b7 0x12e21f0c00108c5) (w 0x41f544618002 0x118e000891887d7 0x2c0a232c0011341 0x458244678002)))))))) (q (q (q (q (q (q (q (w 0x12ce000892a8937 0x253225ac0010f31 0x43ce44b78002 0x13be0008afc8973) (w 0x2e9220fc001083d 0x41b644f18002 0x13de00086da86db 0x323a285c001193d)) (q (w 0x449c453f8002 0x151e0008c148a83 0x24fa2c1c00116f9 0x457a45a18002) (w 0x19760008af28bfb 0x31fa337c00115f5 0x46f546db8002 0x70e00081c28dd7))) (q (q (w 0x349a394c001148d 0x469047318002 0x1b3e00086ce8f07 0x39823c4c0011601) (w 0x464347918002 0x1e6e0008d088f33 0x380a3cec0011cfd 0x43bd481d8002)) (q (w 0x24660008eec8ef7 0x1a9a493c0011e55 0x44a046a78002 0x24c6000893c9257) (w 0xea49cc00115e1 0x4712403b8002 0x1cbe000872e927b 0x18a30fc0010c3d)))) (q (q (q (w 0x404e40638002 0x173e00085ce813b 0x251a3a9c0010ea5 0x44b9493f8002) (w 0x600080669283 0xf6a033c3471e51 0x16ec3bf49478e3a 0x258609984c6929b)) (q (w 0x360a125c24b0be9 0x44c36d45f58062 0x14fe344853e8db7 0x1a26245848f0dfd) (w 0x190a4b6c28305a9 0x15324b9c2c91852 0xdfe2b28c1f06fe 0x32524b9c9731915))) (q (q (w 0x15a462549a181ee 0x1b724e5c6470c86 0x32d42b749d383d2 0x27be0948d7e8adf) (w 0x33da500c1ad041d 0x242a50bc0051106 0x1572510c1d51806 0x28046f2455d836a)) (q (w 0x1bc43628e5c9403 0xe4c59182a6947b 0x127416784790c8e 0x29460978cac948f) (w 0x304a32dcdef0cb5 0x86459b4a538b5a 0x2ad60ea84ee94ff 0x113c2268a350f29))))) (q (q (q (q (w 0x1bfc1c68b92946b 0x86c15f86810efa 0x24fc3c083cf0432 0x192c6f68a790a86) (w 0x11f4418889111be 0x113433382fb0872 0x8242bf4ac3889e 0x50c20f853b0956)) (q (w 0x1c4c37e8387071a 0xaf44778cb31976 0x1c741e783310b7a 0x150c37389370ed6) (w 0x37b425c84b714f2 0x2fdc24f88bd0fbe 0x165c17d8ac31206 0x28e447b86630cce))) (q (q (w 0x224c4708a3511fa 0x11f4418889111be 0x1134227843906ae 0x113e1898dbc8873) (w 0x294a255c15b1001 0x204454f43b38766 0x27d66c289f49023 0x28d612b80b505f1)) (q (w 0x37cc1958149098d 0x30d412c877f0f0e 0xfcc2e184be8f0f 0x4ac4fa82a69473) (w 0x30c435949f581e6 0x104c1dc4a539ae6 0x2b2e20984609587 0x30421e1c3d50785)))) (q (q (q (w 0xbc443543d58f0a 0x2bc618e82f4959b 0x3c82579c24110d5 0x297c17088c914be) (w 0x794030860095eb 0x1f84069885495f7 0x2c0634d887895fb 0x2c0e58e8c510c7d)) (q (w 0x2c162d885ab15a5 0x10be30c8ab1085d 0x52558c5bb1115 0x78a589c00f0026) (w 0x37b45e241e395f6 0x2c6e097893495f7 0x371c43386cf1079 0x2c862098176963b))) (q (q (w 0x2faa592c41307b9 0x38ba593c00501e2 0x309406e8a31157e 0x15a46d185b3163e) (w 0x228c43a89b11832 0x44c4e64b2b9672 0xc8c18e87f110ba 0x162c44e49cd85f6)) (q (w 0x368a2c5c4090826 0x190c33282c9139a 0x1a2c2c585470bf2 0x15a4272458b9bf6) (w 0x3a624e6c63f0cc6 0xaac31c85d9127a 0x178c6d182351622 0x227c4e685f90c36)))))) (q (q (q (q (q (w 0x143c27987730b16 0x228c43a85bb114e 0x2cac4558b39114a 0x2ce47638da30b66) (w 0x22722c5c5bf0b7a 0xd7c064845f08ee 0x153c155853708ce 0x13cc3a0863f0c86)) (q (w 0x2c14331445f8812 0x179c2fc845e88ef 0x1dcc45282410bc6 0x16f42c5884309e6) (w 0x2aac2a1445f8b7e 0xbec18e8da30ad6 0x117c42e8b050cd2 0x17e42a384090c36))) (q (q (w 0x15024e6c5bf1156 0x22945c6835f1b4a 0x227c209889d1156 0x17e42a38619139a) (w 0x16fc2c588ab0b7a 0x740268d40939b 0x1b042c0820f0a82 0x197c60881cd1b4a)) (q (w 0x178c1218239139a 0x21cc45085f90c36 0x13cc3b988a5102a 0x12e44bd84b50ea2) (w 0x21742de858b1086 0x117e2df88ab08be 0x18fc2a78da50a71 0x13cc3a088a508be)))) (q (q (q (w 0x117e2df85bd0b16 0x2fc61d831d04bd 0x17bc2f88e2d1b9a 0x162c359860f0db2) (w 0x143c22f425f8b7e 0x15d43bf825f1156 0x39642de85bf114a 0xd8c29b425f8b7e)) (q (w 0x117e26b872886c7 0x37ea1eec71d07b9 0x87c57d458b8daa 0x1b6668d84b48cbf) (w 0xfc2394ca990971 0xc6c74749cd89a6 0x2cae39984b69533 0x8be0c18187045d))) (q (q (w 0x25b631f896d0c8d 0x37c25a7c76b0971 0x171444e4b5d8b32 0x1acc5fc8e2696cb) (w 0x2d961fc8b6496e3 0x12e25b9c2fb1bfd 0xfe40444b7d926e 0x12c04d86770d2a)) (q (w 0x55c107811f02c2 0x32406780cb1246 0x1f4c5998ceb0dce 0x87c03e88771032) (w 0x2a442281971c0a 0x19de5fc86b28137 0x26c422821f0d9d 0x26c5b288b68137))))) (q (q (q (q (w 0x1fcc159815e8137 0x1a5605f826282bf 0x2d9611a858b051d 0x19ea5c1c0a70cf5) (w 0x186c51f467b84d6 0x10543324b87830e 0x6cc2ad44158632 0x2e2e1458e0a8ab7)) (q (w 0x57a5c6c2bb0965 0x211419983350626 0x22e45be8eac82bf 0x16e43654b8f917a) (w 0x80c60845b993be 0xe9445885b9030e 0x165c2be857b039a 0x143c2df889d0152))) (q (q (w 0x22f42de88b71172 0x22ec2dd84b90ed6 0x85c0af457d8136 0x153c460857d0bb2) (w 0x21142de88b7171e 0x22ec2dd8ded0dce 0x1054136415f8136 0x83c04181cd0f62)) (q (w 0x227410b85d50d9e 0x16f445b81970b7e 0x17642cb8b5a84db 0x2274054815f04da) (w 0x22e42a0850f0b7e 0x2e3c2a788bd032e 0x1b1442285bd116e 0x16ec25c876b1bf6)))) (q (q (q (w 0x1ca20afc09b1176 0x3a9c4c8426d874a 0x335417944158556 0x26c20a88ba8afb) (w 0x2d942be441582be 0x10545b980a9108a 0x22dc6dc81970d92 0x21142de85bb1462)) (q (w 0x2a40af809b1176 0x17dc1248d8a882b 0x3c8c31845b985e6 0x1b343738781066a) (w 0x65c2dc8235051e 0x26442de8a31116e 0x19a42fc8615117e 0xc742d98c3b1466))) (q (q (w 0x26c45d8845082a 0x10c220ac0a902be 0x112622484bd017a 0x26c45d856b131d) (w 0x11f435345d5908a 0x105446089910c86 0x175454c87f30c2b 0x1cb436a828f0556)) (q (w 0x65c6f68dfb046a 0x16f451888b70be2 0x26c45d815f108a 0x13843b345d58152) (w 0x15e436080830f62 0x24dc32b86590a72 0x65c6f684b90f1a 0x16fc45b88b9113a))))))) (w 0x21142bcc5bd0b76 0x26c45d84151182 0x17542fc82fb0a9e 0xbab))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1117019163707261062),(3,1026919682631073927),(6,1026919682631073931),(8,981883686357368922),(10,657604719695413264),(22,68915671629080378624761991),(29,1117019163707097209),(30,7416487435122425118868),(31,986406528176316550),(34,5050852365374812762992500056113287),(41,774704908217745549),(49,1117024664419754118),(50,1121523865128444088),(51,16376553667),(55,9334975841487306236045),(58,1396182411850997810),(61,103915324833806),(77,117659958911062),(78,9150666050926625734777),(81,175930249535505),(84,117660227911766),(89,954879131560116373),(108,14362820694),(110,1094496220117393614),(131,120410684416142),(138,109412029908202684592807978),(139,544999332760977464),(145,689131016598634524),(146,8486344547652093501574),(147,73450656243292862095245459),(156,1810649),(158,1139547611231699154),(159,599229174639565999459250823302),(161,1540279456911474758),(162,1558296054712582170),(175,133055269748822),(177,80273610948643),(182,873790146729820294),(183,873792345753075846),(184,873796743799586950),(185,124804368777350),(187,1558296054712647706),(188,14905419600110310195234),(189,873791246241448070),(190,873793445264703622),(191,873797843311214726),(198,1026919682631073959),(205,10847144912192706764806),(209,100066833784966),(210,9187573052623585460403),(211,126455112851590),(212,136349978918928),(215,490066093753129244513101901416082075967560),(224,69823878784448976383066262),(225,58827899101234),(227,136905573990569),(228,1558296054712647754),(236,10994736881380184383498),(240,102266125508746),(241,8929278094399113625771),(242,128654404575370),(243,128655344099466),(245,2312442299146564760276648040136722),(249,3166841946426044125748030028604974470801891354),(258,8486470663288824971407),(262,824256598410469415),(272,139102919409821),(274,175925551767569),(278,100615448510550),(279,16107610289),(280,16107577488),(281,7933050325029493072014),(283,76473561128674390548431036),(291,599229175598801197092744413318),(292,133605830647955),(293,604188189753717388217981264050),(303,1139547611097399374),(304,1089973376620331187),(305,1089971177462849682),(306,1089973376486105234),(308,1441288232415461424),(310,486447589735653418),(312,130873009199294454394388522),(333,15772459121),(335,15791237168294584082458),(338,8080624277616820707463),(348,1360119526280503334),(355,824258249557745814),(360,1094478076094898315),(366,846779546229489707),(375,9335151500564874297500),(387,960671695881713977011655163933),(394,2515266397298923014271456770277404),(400,103916131229862),(403,138551150198940),(404,128106997809320),(420,14794739153262386675778),(432,16617195862012337906097615151594356742),(433,13208337187768711700553),(437,76171477315281164759916679),(438,846849518089030855946956030024),(440,932356187030143111),(442,73148498426729117535846543),(447,5050891987919620723782104919621766),(448,1035941177416278150),(449,1035947225669755014),(460,1103501219409182857),(467,2028466290842674116885172300431366),(468,102265051390013),(470,12175256455500821782538),(471,9187577558973267247304),(473,9335142501613366255786),(475,9335106446426121650314),(476,50583642456090),(477,8929206034605582499975),(481,995415378242396298),(482,1053955576194228362),(483,1053962173263995018),(489,873799495061913738),(490,8929070911222122463402),(493,1540279456911376406),(494,1932092074401251350),(496,1540279456911474710),(501,1504245711217672206),(502,15705333967),(503,1089992620221554834),(504,23623073880),(515,73148683042805687247913099),(517,138549002207256),(522,139102583701590),(525,950361788171845811),(526,282280555275775397087943393298),(527,846853145309220565352855535686),(535,42041886293353041494925658299154677960),(536,981902380739747986),(537,1089988771796639890),(538,1089990970819895442),(539,1089990970954113170),(540,1139543761196064882),(543,921139219441970303187357696050),(545,76473745663674068514472104),(548,121510397894811),(551,175930249977885),(555,74054823978158554413744268),(557,1139544862318485692),(559,1032515441575152628214060523546),(560,1558295504352788506),(561,8389001245),(562,50583440949296),(563,30790016974870),(571,76473561187221736735260878),(585,2434136767347830231678982132613144),(587,8412692696941886718105),(589,544983387359035417),(593,136354006221005),(597,133050638680092),(598,1094501168456327315),(599,113813011087499),(601,66528238829624),(602,416),(603,428),(604,424),(607,128657693171867),(609,11585690271164783878194),(625,2515266406971510306941989988876316),(626,9335079443522806939842),(627,8412710713539151020189),(631,32438948806682),(632,66526627987481),(633,420),(635,68723436568618),(636,1094495120471548054),(638,68727262109756),(639,106394770402106484743864407),(640,1099011915446534322),(641,465523393786755840861655188370248951742470),(642,57491443542417847953778846112267059206),(643,4243233078744013463607),(645,68725382709277),(648,194620672491619),(649,194621209362531),(650,194621209395299),(651,13355929156955451023419),(652,76473524235186243129000075),(653,963870386017198219),(654,16242262243),(665,120410416005259),(671,11621863147636018077725),(672,517972787932479526),(673,491568),(675,63779392733266),(677,1040449725516800150),(684,72543150055174820057514062),(685,2271889873848535090615370587144226),(686,297137347494716231541116469282),(687,13282196226605859799080),(691,134706416558269),(695,8855486620552029077654),(696,1117020816129196200),(697,1117024664621220008),(700,596751781079111168326764036151),(702,1053945679448522924),(705,3691380761),(706,9335174031210683580598),(707,131951059927119),(709,311),(713,8670992143371883397274),(720,544999334170386520),(721,1777756),(722,277331515939561726010775109666),(723,2515288693821595256373964144181282),(724,13429788193594314162220),(731,1080994218401956011),(732,601707171555927807610074914994),(743,66528037503032),(746,1049456373606563926),(758,8120623152),(762,109413756493959),(766,68727262249052),(768,8929210537655118815371),(769,139102986346675),(770,52174511276858908223245561588657487897),(771,8389533755),(772,2434178864865948503441732438204450),(773,931043344219167655751412285492),(774,626472924550667999259517182118),(778,871583540027939431849094750237),(782,9335169527061367193780),(783,846824135369716858559388114966),(784,9298262511619103187123),(785,5387097863744825974799),(787,1859791),(791,76473192009125537338515594),(798,8634058074443668545626),(804,1121523865061097589),(807,1049465171377447046),(810,517249969341432039186687935647780430217282),(813,68726725247036),(814,563016481593065532),(815,925752),(821,1080966725309087856),(823,32989308665882),(824,14351864145614343323654),(825,616559428347343398083322413104),(826,14499438098204019736582),(827,626472924476817982466171535513),(828,14315123789751604543522),(829,2312442301262406305528384630046738),(830,14942159955973048975366),(831,15089733908562725388294),(832,15089887040847405711394),(833,255045873673483131460744527882),(834,3449143),(835,76473192153242926383784074),(836,15052993573043099418649),(837,3547451),(838,6899906536318566621334),(839,13651113095330943262770),(840,3186959),(842,1089987120515678387),(843,3318031),(844,1360130521396756497),(845,14497276099),(847,3186971),(848,9335174031210079281335),(849,3318043),(850,3514653),(851,193522435817501),(852,14499591230488700059682),(853,14647165183078376472610),(854,14794739135668052885538),(855,14499591248083033849922),(856,3187043),(857,1139547611231617208),(858,1116992773615460380),(859,3350823),(860,2150183023526277184971203076702218),(862,32988570402854),(863,120409141239978),(864,56628540162062),(865,138553096020061),(866,3547439),(867,563012083009683516),(868,963869287847886934),(870,3383607),(871,56628540211214),(872,131956832059494),(873,136351656902716),(874,3547447),(875,136903694680169),(876,63779392602162),(877,27808651491857247890653213),(878,1089970077414260850),(879,73450582442805770187129014),(880,14020088512500852293692),(881,69521352181640139468365958),(882,80273610948675),(885,563012083009732650),(886,623997044361407791257462661287),(888,3547457),(889,3187015),(890,2028448957264014187361744988487686),(891,14647165200672710262850),(892,3318091),(893,9150458859502760444038),(894,14942313105852063088706),(895,15052993570294320398402),(896,80273610948709),(897,12064621030353373036610),(898,4612194984015864283195),(899,12212194965348715659298),(900,1035908187906162790),(901,3481935),(902,3514703),(903,131955758317654),(904,69521315270132644193656966),(905,3187027),(907,1089951383434608754),(908,3383639),(909,3449175),(910,3514711),(912,1135020366264647741),(913,3383643),(914,3416411),(915,3514715),(917,1080944184179867760),(919,563013731203350588),(920,517972787932512298),(921,3514721),(922,702641815480746012),(924,1116972981198831736),(926,3383655),(927,15369437304),(928,3449191),(929,837768498281513018),(930,120409074057386),(935,1049465170840576134),(936,3416427),(937,8080583716077814079510),(938,932357836096258187),(939,117658012532764),(940,113262181089338),(945,1053922586415644778),(947,117657475661852),(948,3481969),(949,3481963),(950,103366643761291),(951,76473708765672976156090523),(952,9298276039463032791218),(953,3449203),(954,102814606057614),(955,118211594363033),(957,307045703955184262902748741698),(959,15705358563),(961,3221569574),(962,102816753819818),(963,2709859084136554524754204197894198204979888267),(964,68725382774813),(965,136355885326525),(967,113809789468811),(968,6107537434),(969,76473487157030168680571050),(970,925756),(971,995415378779332754),(972,32989308600346),(973,3959816221),(974,8121098295),(975,990912328974688403),(976,11585118278274758623261),(979,981868287690743863),(986,15369109617),(995,684627416971264024),(1011,968376736504135827),(1028,819735405792378934),(1030,837749804301860922),(1032,1035928531555762319),(1033,1026919683100868776),(1035,927821796849270862),(1037,14315123807345938333762),(1038,517946946456313882),(1039,981864992377716826),(1041,175925820325917),(1043,481935743771099215),(1045,9003105606939157643476),(1047,2454431560583041301546289728946210),(1049,76473192157756421951676594),(1051,8966085996559346000006),(1053,1135006073687965820),(1071,1117010367815032890),(1089,126457998663827),(1156,1094495120471548102),(1157,13429788191944845393964),(1158,136355549659256),(1159,131951127035928),(1160,175929981108279),(1161,16107815056),(1162,1117019161626460249),(1163,8929210537655454359691),(1164,563013732679901276),(1165,1117024659184681049),(1166,3449209),(1167,544997684231733304),(1168,139104597278893),(1169,3383599),(1170,626468389197028833307495841926),(1171,846820508149126327687409426454),(1172,11437526324480443850790),(1173,106394770402113085169139856),(1174,8486470650642897723526),(1175,13087727702),(1176,66527433523256),(1177,133606032556210),(1178,76472970648196653763477643),(1179,3481959),(1180,8389328925),(1181,118211594215559),(1182,458769),(1183,1139531660124684344),(1184,414381199403401290),(1185,7600743172038122463310),(1186,1360143716006101034),(1187,1932092624492609558),(1188,21475762232),(1189,1080983767806247005),(1190,16175120611),(1191,1080949679992578107),(1192,12483428410),(1193,1360145915297792014),(1194,8965991420966902775942),(1195,118209782169742),(1196,1396182408629731366),(1197,1441220604195176496),(1198,93700606493217119598936114),(1199,109962371203209),(1200,120960977551547),(1201,139104596893867),(1202,270248416456818714),(1203,1121523864993988761),(1204,1139547611231568050),(1205,963850593868234838),(1206,9187523502580377649304),(1207,3121473),(1208,131955220676625),(1209,75264561468022127991382182),(1210,3416379),(1211,1134987379708313724),(1212,1139531116141191322),(1213,3481903),(1214,32988570370062),(1215,133605160050835),(1216,7896026203352466571403),(1217,8080624277618901082254),(1218,544999332492312632),(1219,138553096110173),(1220,131953878835258),(1221,16980418780),(1222,84672462856331),(1224,1117010367546572857),(1225,76472970792326687528386754),(1226,1117010367546597430),(1227,3416445),(1228,16980418748),(1229,16309330098),(1230,129207382007947),(1231,9335151499467107565724),(1232,972895730905047175),(1233,120409073827982),(1234,64986662719836433367130265),(1235,986407080079843475),(1236,7932924192900087103622),(1237,102814740168794),(1238,14430003350),(1239,1139547611231699122),(1240,1139547611231748312),(1241,9187528005075795230806),(1242,113260167569436),(1243,8486484121853924925523),(1244,8929260079443331440723),(1245,138548934582331),(1246,1035930179346415677),(1247,1089973374874959933),(1248,1135035759427665981),(1249,120409141239851),(1250,1094495120403906699),(1251,16711983288),(1252,1139531116342124698),(1253,616566985757439349450776002744),(1254,193522435842136),(1255,131956026753114),(1256,21475295249),(1257,1089970077145382957),(1258,508963386432888854),(1259,119856432029786),(1260,563013731270230072),(1261,1035947773277192231),(1262,75264598406562216347639958),(1264,102816753819802),(1265,601708682971479263127449272524),(1266,981886983817895994),(1267,73450730012249808406995078),(1268,2028404386284037923462673126735878),(1269,29922832695026112912244742),(1270,264949393987766173110248816646),(1271,68916852234211894783967389),(1272,1693419988129865753),(1273,3416435),(1274,7932942225992777425031),(1275,1360145915297710094),(1276,1117021357562339383),(1277,138552290812028),(1278,13651153631026661179442),(1279,1139513522008596634),(1280,50180425894265383714990096123265630242),(1281,8634062630277010899082),(1282,968374534997622918),(1283,9298145413631751454874),(1284,136349642858551),(1285,270248416993689626),(1286,968374534997680271),(1287,1117021362931564587),(1288,118210855911559),(1289,7600752195183987212422),(1290,62266837853083007162859654),(1291,8486470661088258211987),(1292,120960977617083),(1293,119856431841359),(1294,1396172513092231190),(1295,119860593033306),(1296,901317066687058524539715944491),(1297,10334953487),(1298,1612345298024710199),(1299,9187523499831867146419),(1300,1080980472493310064),(1301,133050571571313),(1302,175929981067312),(1303,1040450275608486038),(1304,1974499),(1305,1139547611231781052),(1306,842273747041968275),(1307,133603750527158),(1308,995409330391179406),(1309,8486321992267675230262),(1310,1950159254032089102),(1311,9335151511563211866284),(1312,1139513522210095274),(1313,1117027414004408500),(1314,1445686270402904086),(1315,75264487744112170787610774),(1316,139100838338653),(1317,990912328639144083),(1318,599232500292500697545736077446),(1319,139104060407989),(1320,129205167079563),(1321,5132066197314093011453614564507799),(1322,9187577558973266985127),(1323,11585073225236054728730),(1324,175929981067281),(1325,623997044361407791257462669479),(1326,856730678146176996341057290266),(1327,1414189110893436978),(1328,59822521210098784730603259450071048264),(1329,13577348635934797389872),(1330,1396172513092231218),(1331,1657391190910009447),(1332,544997684231733273),(1333,1139531114798727325),(1334,1121528814205739184),(1335,9150670557825929183400),(1336,14698438810),(1337,1139547610761617589),(1338,1896078671618916402),(1339,118761685926041),(1340,753752),(1341,1058466323049865370),(1342,16107307057),(1343,52174511276858908223245567086685405224),(1344,1094495120404332698),(1345,8412710711340798935190),(1346,113813010833543),(1347,69521389057112788866498754),(1348,118211594494102),(1349,120410952851598),(1350,968389382498336903),(1351,12765628834750780792858),(1352,136351858401432),(1353,120410617782426),(1354,1026942225236975816),(1355,5111783787408652626005325860470984),(1357,113813011087505),(1358,9298140883638609731611),(1359,1035928531555762310),(1360,9298001285247925452954),(1361,9298280542513307254996),(1362,127248408177052279909048358),(1363,1094477526070509718),(1364,1094477526070542490),(1365,132506990739505),(1366,139104060383445),(1367,990912329109119178),(1368,16174833770),(1369,60487216347533177735584826015986638892),(1370,58827831918618),(1371,1035911480870232088),(1372,1103503417425625244),(1373,118761685377159),(1374,1139539913039519898),(1375,133605831188693),(1376,1094498968963555482),(1377,517964540790104090),(1378,8154384215269987958920),(1379,1094498968359362743),(1380,175929444237368),(1381,12765664862997775466522),(1382,8855283929978474725434),(1383,1139544860908757149),(1384,68725584314442),(1385,8634067138824709456076),(1386,175930249510941),(1387,16107815069),(1388,120409141239986),(1389,13356005721448725102666),(1390,1040449725517127830),(1391,1558314196654440474),(1392,8389091376),(1393,1099011914909311159),(1394,102815746965565),(1395,8966176068551893532811),(1396,15052993570294521757762),(1397,121510666248348),(1398,1035927979517337616),(1399,102265117949968),(1400,1139513521673158810),(1401,8855274888140710928435),(1402,94909310897845370985340978),(1403,100616656593031),(1404,8389353560),(1405,458800),(1406,9150404799263056519191),(1407,75264044968212307621019794),(1408,14497112150),(1409,616567892931419408538531381442),(1410,76473450488742895968469198),(1411,118761685926023),(1412,1121530462130856089),(1413,1053945129088532618),(1414,69521204589670402503540930),(1415,1035929081647374514),(1416,1035929081647349928),(1417,107212048482320),(1418,824256049930616982),(1419,100615784161424),(1420,1121529913046130869),(1421,9335079424828693086347),(1422,91282533493061179851276302),(1423,1139547611231781084),(1424,12765664863547799822362),(1425,1080992019110232231),(1426,12618090910408099020822),(1427,1089973376687325319),(1428,1058466873409683661),(1429,353),(1430,1121530461929537689),(1431,1058466323049701515),(1432,1040450275608510671),(1433,175929444196377),(1434,101167352135815),(1435,52174511276858908223245567086349860904),(1436,1121528812863414441),(1437,113813010628679),(1438,1099011915244781735),(1439,133605831123122),(1440,9335151511563212128460),(1441,103366643826845),(1442,15089999657227509891106),(1443,16617114724944771795730637837180223498),(1444,124806851911818),(1445,119861331779735),(1446,128654404575375),(1447,363),(1448,1630362445917470779),(1449,981886983818403975),(1450,133603012305043),(1451,100615380738099),(1452,1139531665762771132),(1454,563013732679901244),(1455,1040449725516931207),(1456,73148092724462484783751307),(1457,1085495068377850032),(1459,73450877491616360816525446),(1460,111829881547431942942285874),(1461,968387732895309959),(1462,2434166482744992868098160277864488),(1463,1080990366620844071),(1464,42041886290877463574036334810712522936),(1465,1548344),(1466,5132066196407620016681475903127746),(1467,626472924218563573681246240962),(1468,203417369329699),(1469,136903694680181),(1470,359),(1471,74959009283906837427200087),(1472,103366642786331),(1473,2312442300355490579888528234397719),(1474,9335079443521531822237),(1475,9335174029561348718773),(1476,307042983687456028022492430370),(1477,59822521210098784730594229708680224808),(1478,544999332492271641),(1480,103375480398456633684475911),(1482,1139544311555875029),(1483,972895730301067417),(1484,1139544311555596466),(1485,130305953980587),(1486,14942313105852264448066),(1487,916177787583101432530488442964),(1488,7158165463545855164550),(1489,13318999609771288756258),(1491,125906430140503),(1493,136349643120727),(1494,626472924476817976968210743453),(1495,136353804386393),(1496,76473524199153047258488986),(1498,986391685037965469),(1499,409875948562153501),(1500,134704335896755),(1501,73146911988722182323912850),(1502,8929066404872709161106),(1507,8929215044004330766538),(1508,101167351947411),(1511,626472924366146514227314466984),(1512,4243215057748501389391),(1513,1139544311555612853),(1514,128657021952147),(1516,1666466566462398514),(1517,16107815065),(1518,599233709255209296722970951818),(1519,599233709292125307270466224332),(1520,1094477526137757862),(1523,114857140314784724117061689),(1524,1139544862318362829),(1525,8929061901822569136274),(1526,1089998115900416135),(1527,1121523315238314134),(1528,136901546647641),(1529,136905572950073),(1530,487304290122605574901487157182466651111458),(1531,9187505488733838868674),(1532,9187505488733100589209),(1533,9298280542513911234761),(1534,175930249535544),(1535,9187518998431128805529),(1537,175930249535536),(1538,1139547610493149365),(1539,75264192600716640591208649),(1540,1139539913106481325),(1541,1139547609687875765),(1542,505132735110880798464608911496),(1543,9335142501614171562171),(1544,8929070911221921120426),(1545,1090000867967975594),(1548,1121529912375042229),(1550,1121523865061089449),(1552,1630433364417462314),(1553,963883580156223566),(1555,1085497268139040913),(1558,911200342474988358849300062256),(1559,6752183951195412414550),(1560,626472924476817990714052501698),(1561,175930250043445),(1562,1094478076094898330),(1563,1121529911972421813),(1565,1139544862318100653),(1566,626472924476876542457144828104),(1569,68915671624569631903293579),(1571,8929215044004330725581),(1572,9335174029561080512725),(1574,1121528814004134022),(1575,1139544861915447469),(1576,70428415467721786926940354),(1578,76473708738656327737770163),(1580,15089945614031377539106),(1584,1094502817254269082),(1587,1121529913046393045),(1588,101167352135833),(1591,1089990971155439762),(1592,1040450275608486035),(1593,1053925882802675799),(1594,66497856833793073716871316),(1595,9335169527061703000269),(1596,1121530463137489065),(1597,12618090910408166268950),(1598,12618090910408166268998),(1600,8966104026902922125513),(1601,1089954680358510679),(1602,1139547609419415733),(1604,9298280542513306992820),(1606,279804675123363607700318855202),(1608,7969961822627082592394),(1609,118207835914375),(1611,131953610326070),(1612,100066094661648),(1613,113261912399926),(1616,100066094866486),(1617,136351656902713),(1618,122105972384090723415695394),(1619,1116992773280178230),(1620,14020088505352482938909),(1621,131955221250102),(1624,1711543788650594357),(1625,1747451634491203618),(1626,128107534688406),(1627,1639378441600868396),(1628,175925820301337),(1629,1819509228529131554),(1630,120410617757883),(1631,102816485294234),(1632,9150404814659709632569),(1633,113262181195834),(1634,131951596527640),(1635,409875950105747485),(1636,133605831155925),(1638,981904030141407378),(1640,842273196279382070),(1641,1121529913046163637),(1643,777502516148493557006649753720),(1644,76472970792326687394119834),(1645,1094503367748239538),(1646,1103514961828012178),(1647,8412701705241055789210),(1649,238047488983054),(1650,1135011021960085660),(1651,968376736503939206),(1652,6899906535768877908119),(1653,247724370334785558),(1654,1044952773643403353),(1656,873796744135131270),(1657,8966135548799832473746),(1658,136904567341208),(1659,8486470663288824971398),(1661,1094498968963571890),(1662,1094498968963571893),(1663,411077715929231053555777610326019267510278),(1664,73450582456316567458594962),(1666,84122774093878),(1667,119311374590104),(1669,9298276039463032750258),(1670,4036603679599397980529884507149926254457978914),(1671,968391031765778567),(1672,563013731270197277),(1673,120406858768467),(1674,118207634554904),(1676,73148498426729117535846534),(1678,11437499272096421175334),(1679,166033839439910),(1682,13208386729564038815782),(1684,138548129792079),(1686,138552290705532),(1687,113260167823388),(1688,13208337187767973437478),(1689,126453501706319),(1690,74055635513298410416554126),(1691,73148498426729669506531496),(1692,9298194954321929101383),(1694,101167351849095),(1695,873798944500670602),(1698,9187573055923462537397),(1699,8855491124150784278670),(1702,9150639029324163661929),(1704,9150548929847785488473),(1705,100615649910926),(1708,13355924648408021327914),(1709,9150688575523980214422),(1710,128103306305670),(1711,103366643605651),(1714,1139543211641249949),(1715,13651113095330339184727),(1716,9335169527061702738093),(1717,132506990280809),(1718,1135043461781430389),(1719,124806650757288),(1720,8412557571359201657000),(1722,1135041812513841332),(1724,1099011914909573335),(1725,1094495120471548039),(1726,990912328102273181),(1728,1094478076094898346),(1730,1094477526137757831),(1734,6936818046012461760659),(1735,968375087236792467),(1738,1121521114201645228),(1740,1094495120404078731),(1743,1099011915446182035),(1744,1026919682631098536),(1745,927840490828922958),(1746,1035941176207327271),(1747,1139547611231748280),(1748,1053944579600334891),(1749,1089954680828477532),(1751,8043483057952845250653),(1752,1035926881885814886),(1753,1117019163639873575),(1754,8966144560948835467414),(1755,1094502817254269129),(1757,8966176069101918019757),(1758,21475762236),(1759,11437247068317056942099),(1761,2028461339988731621130943947096081),(1762,16711983320),(1768,124806113878154),(1769,14942425704639981224002),(1770,175929981108249),(1771,1040432681274515591),(1772,15053106169082238533698),(1774,6863017558368784269427),(1775,15053106176229534048322),(1776,1914089222441812010),(1777,282280555275775397087943393307),(1778,50180425894264476946820392258879422498),(1779,133057014022223),(1782,413),(1783,381),(1785,8966135553199758000274),(1787,1558295504352665629),(1789,432),(1790,321),(1791,491576),(1792,1139547611231649980),(1796,13208332681419566997559),(1797,891425031574052344718489354278),(1798,13577366650333239771184),(1799,111834825621627465345155122),(1800,132505513279574),(1801,1116971878398484496),(1802,1711436585662898236),(1803,1135020366265188445),(1804,129206978478166),(1805,4125806661722910743014263376384913609589063714),(1806,9335174031210683621558),(1807,133054732566642),(1808,12987624852546682282001),(1809,9298262516566905512115),(1811,9187577548526832779416),(1812,138554572914812),(1813,131955221004312),(1814,1139547609419391129),(1815,76473745663672971553325268),(1816,1139543211641512124),(1817,626470506071704371203474423965),(1818,8892357563211104788625),(1819,9335119933581074186256),(1820,15369650290),(1821,12618662935181008764995),(1822,1139543211641364653),(1823,1116992772810154000),(1824,1441288232415395900),(1826,8892091831589153112200),(1827,6494033116405420875912),(1828,1135039057962598461),(1830,15052993575241854238749),(1832,247613398214215835697656766498),(1837,206716307021912),(1841,73450287285873046319087750),(1842,1441290435331063864),(1844,8080601748622762098766),(1845,309515236398254127625273671714),(1846,85771571290140),(1847,1103507265045233832),(1848,1135007167763120182),(1849,8707655931444491026493),(1852,9335147005211651268781),(1854,15053106169082238591042),(1857,1612413468081176614),(1859,8634098644228005576842),(1860,13208337187767973437495),(1861,13208332681419566997542),(1862,940910601039015841510602686524),(1864,1117005969499996217),(1865,131955221282874),(1866,1139540462795194525),(1867,1080962878159519856),(1870,594245071879327059109264850984),(1872,9003105606937009922230),(1873,1080977170065604742),(1874,122407096840672632358789126),(1877,1026919682966642856),(1878,13208386729564038815799),(1879,128656686055530),(1881,1053921481601671184),(1882,1094498966950027442),(1883,1080992565912535083),(1885,76473745533047689356681368),(1886,8855473044873370263623),(1887,1117005967486820430),(1889,1116994972370542650),(1891,1139547609419407541),(1893,1135043456009175133),(1894,1135020366264770638),(1896,70730204160227577399689351),(1897,1117012018358452376),(1898,1135024764043100249),(1899,103366643761309),(1900,8929075414271926919334),(1902,1135026962529394781),(1904,9335174031208804188328),(1905,626472924476808980763803721880),(1906,8965959893569615552647),(1907,69521167673662056447795350),(1909,1080990369104617611),(1911,1135035761441079339),(1914,9150553451042148909206),(1915,6493952051612128206984),(1916,138548129792113),(1917,126457193234599),(1919,1080981568514555993),(1920,1053959970750283865),(1921,963872585039945786),(1922,963856092365529116),(1924,8523269561548874596490),(1927,1094495120403849351),(1928,76171219020335035855536300),(1929,1117005966950203407),(1931,599235825428822973283930112204),(1933,544759813611972031365770264710),(1934,15906685155),(1935,128654740119690),(1938,109412029908191688335450154),(1942,8486484144393913065499),(1943,7158178974346951868550),(1944,118209849516210),(1946,1117024663345430617),(1947,1117012562409136157),(1948,20106946762928426961919654196513439778),(1949,968376736571383955),(1954,120960977592459),(1958,8966153550553756647558)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577436 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ec43738ad50ecd 0x1054460893d1bda 0x26c70c46cb9322 0x1cc081814c8e53) (w 0xd743e9812909ce 0x111c66682b30fe6 0xa3c15586430c2a 0x17c42f7823504ba)) (q (w 0x175445a884510f2 0x2a466986c90ad2 0x26c45d856b02be 0x40e196857880e7) (w 0x40c19983130ead 0x21142a782b30fa6 0x26c45d84151182 0x8d45a187f28207))) (q (q (w 0x17e4081828f15aa 0x1b9c39686d500e6 0x1ca43bf8ded1bf6 0x10544608845032e) (w 0x22ec2b085d50152 0x1ce04d86cb1366 0x11f40ac86a70fe5 0xaac15986470fa6)) (q (w 0x1b544ac828f117e 0x23046f68dfb0e5a 0x21140cb8073082a 0xbec5a14103846a) (w 0x5643e982b30662 0x2a637888450152 0xaac4c885a30c8d 0x2a43f984e115aa)))) (q (q (q (w 0x1bc403984151182 0x15f2039c1031bf6 0x61c2dd8a311d6a 0x1cc70840a984aa) (w 0x1182039c09b1176 0x213c04dc413074a 0xeb2081c8471086 0x120437f415f8796)) (q (w 0xc043cc441588fe 0x251c25b44e78226 0xc0c32d456186ca 0xc6418e8e968af3) (w 0x23ec26b87fc8bab 0x18565a7858089af 0x2eea32dc2b510dd 0x12d2365ca5103be))) (q (q (w 0x904277472992ea 0x23dc0ea87828eaf 0x2f54501476790da 0x4223e9c00b026a) (w 0xc7c76b40398072 0x304402f83d2908b 0xc7c5a1405f85ea 0x1db60ef876c90f3)) (q (w 0x31ea45ac2b30525 0x29c440f84131c1e 0x12d427989f30e36 0x5c414c80c9046a) (w 0x8b412c82570e2e 0x25d63b985e2928f 0x22724a3c14f128d 0x22ac45388a516d2))))) (q (q (q (q (w 0xbec3ca498f913e 0x26ce7118e269323 0x25be199896f1c29 0x10cc4efc4470c85) (w 0x12143d14a719aea 0x29e468983e08f47 0x2c9254cc4f30e36 0x7f40f24b2586ca)) (q (w 0x3c44a34b43813e 0xe642d885d8928f 0x1a3c46441cb8396 0x1a3c3fe4399919a) (w 0x388c22b86208d1f 0x26cc228814c88af 0x3d418d806d094a 0x15a44a3812f01c6))) (q (q (w 0x964644856b1026 0x11461268299138e 0x584310ce35013d 0x3574071824d02a6) (w 0x32244a3800301c6 0x96414c824d138e 0x15843d8415388a2 0x8742314b4f8f6e)) (q (w 0x582460c8c10fe6 0x38c228815300d6 0x32242b58813128e 0x96414c824d138e) (w 0xc6c036845680d7 0x38d40458e4680db 0x204c00180e31aba 0x190c0368b17049a)))) (q (q (q (w 0x32242b5881300d6 0xa644e3824d04b2 0x150a035c947025e 0x54e17a806d85f6) (w 0x263a228c083169d 0x1b1410884510b7e 0x91c2798dfb0ee6 0x73417381df0b7a)) (q (w 0x72c10b822b02a6 0x15ac59c864108fa 0x3d4097806b1636 0x32412c8235138e) (w 0x3c001829d0532 0x18402f406b928e 0x252c6de83f305f6 0x254007815b14f2))) (q (q (w 0xfca0a9cded0dce 0x150c17d82f500c2 0x4bc04a815314fa 0xa7414c824d08fa) (w 0xc1c1825900d6 0x150a0e5c0f5128e 0xbec0a9824794fa 0x9341f9806100be)) (q (w 0x193c0358095001e 0x96414e81cb0c8e 0x3d44a380030532 0x54e284891880bf) (w 0x31242b6875506b9 0x3c0a98ed51636 0x193c780847d012a 0x191c77f852b0006)))))) (q (q (q (q (q (w 0xa6423e8b7b08fa 0x3d4035894701c6 0x3bfa02fc5c500be 0x29e20a9cc2307f2) (w 0x76c6218153130e 0x171c1bf8b1b1026 0x147407180f50006 0xa744a3806b00be)) (q (w 0x191202fc259049a 0x14bc1ad852b094a 0x3d414c805f06aa 0x104c1cc405f81c6) (w 0x249c44f41538bca 0xb9e4c8876c8397 0x12dc38e8eff18f5 0xb9c47e88cb1176))) (q (q (w 0x1ac064825900be 0x17e4a380e301ea 0x2c6c53889b31431 0x95c4e38eeb06fe) (w 0xc14e8299049a 0x101c28e80e300d6 0x3d448b8601025e 0x17e4a3805f04b2)) (q (w 0x2402035c44b0869 0x1ac32142e7843e 0x4dc78d406b98de 0x87c70643558006) (w 0xdfe3ee87db0fc6 0x33d21ccc3130f49 0x1572203c9c7059e 0x27846d04451871a)))) (q (q (q (w 0xb246a244578372 0x184c1258c188abb 0x223a125c2c904a2 0x34c1ed456d8b7a) (w 0x184e54282a68c03 0xe0a3aac0610f0d 0x3b8469b446d88da 0x151459147878b8a)) (q (w 0x245e02f82a68a8b 0x30d42dc84bd01b9 0x2b1c18e85b30cd2 0x17622dcc259167e) (w 0x228c6c081ff1d56 0x16e468585f10c72 0x60458880a91462 0x249e2df85bd04b2))) (q (q (w 0xbec18d8ecd13b1 0xaac2dc88af124e 0x16fc2de81811622 0x96451885f10bf2) (w 0x39a454c889c8b73 0x3245a5846b19da 0x3614151856b1672 0xcc46ea82ab115a)) (q (w 0x15f417d8ded0dce 0x2a42dc8da30b76 0x3ec12c8a31158e 0xb2c63449278b7e) (w 0x16e46d189270fa2 0x16e612c85bf0152 0xddc21580ef08f5 0xc40178aa686ef))))) (q (q (q (q (w 0x251e0148ee4924f 0x26ce51a81fb1abd 0x7ec22b8d6f1265 0xa040dc82591552) (w 0x5cc1a28ac688af 0x36046af893382de 0x26cc6e88ac693b3 0x26ce0058a350172)) (q (w 0xa8c15484571869 0x15247a6445784b2 0x26cc15484570492 0x227a4d9c259000a) (w 0x22bc3f8845f0266 0xcbc73c831b0dd2 0x1e1410f82fb1ade 0x170c2c788a91b02))) (q (q (w 0xaac2dc85490efe 0x96415482a30372 0x351a22fc4570216 0x11e46f984c10b2a) (w 0xc74101836b0c76 0x2b1c22b89b305d6 0x1c0d08947124e 0x6e42f882830a5e)) (q (w 0xbae12c82a90546 0x96456389831be5 0xb5a1b5c947124e 0xdac4d0863b134a) (w 0xbac6c08dbb0b8e 0x115c4d981a1000e 0xa0c29782a90372 0xbae12c82a30be2)))) (q (q (q (w 0x16e4175812f02d9 0xd1415484571366 0xbae12c845f158e 0x4cc07880f51cc5) (w 0xc7418d8aa1025e 0xdae4d98259030e 0xa1c1908b3d034d 0x29443aa42878306)) (q (w 0x22a222fcaa904b2 0x16e417d85c50f2a 0x2aa422f89328b73 0x4bc0998e6288bf) (w 0x3d414385b908be 0xdac4d9825901e2 0x3c44ec428785d6 0xa1e175828705a2))) (q (q (w 0x1d1a175c8751a7d 0x13470580890d22 0x86c10e87310a1e 0x347c1078215114a) (w 0xbac154818f0342 0x22ac0e68625002e 0x13cc3a08dfb0d8a 0xbac095817c85d7)) (q (w 0xbcc02e8875114e 0x1caa175c2f103ba 0x2d654f80b50cbe 0x8c3c1809f14f9) (w 0x3c41548811031e 0x171458882ab016a 0x7e40fe82eb0b7e 0xbcc17881cd00ba))))))) (q (q (q (q (q (q (w 0xe202ec181050e 0x98a01cc2cf17f2 0x2ef403083b70c06 0x2864099896117aa) (w 0x7e60c38792816b 0x8da0fec3b107e5 0xfc211bc3530c32 0x245c15042eb8906)) (q (w 0x87c2ec88f486d7 0xd561aa8ba088bf 0x55a2dcc00b0d0d 0xb341b54619812e) (w 0x357c0ab4687833a 0x1d1e10f8eb68d23 0x24b23aac31f1769 0x13a463b4785800a))) (q (q (w 0x1c4600287108f27 0x8da408c2d113b1 0x1a6c648423786b6 0x4960028124922f) (w 0x18ba41bc003106d 0x1a6c586462f8016 0x1a6e34d8c50925b 0x272a4a3c353150d)) (q (w 0x148c2ad4983868a 0x4fe097813e8ab7 0xe2365c00b0d95 0x371454b40398696) (w 0x7be0f78a20934b 0x10ba22fc21708bd 0xbc236442f8c6e 0x8de1a7823688db)))) (q (q (q (w 0x251a01dc6250075 0xb245e74947869e 0x272e09b8b609367 0xe24ecc0ef142d) (w 0x189404e403981ce 0x3a60748a46813b 0x1dfa217c60f085d 0xc646b749e18aca)) (q (w 0x5040624a17863a 0x288650b86668283 0xb8a51ac5230a71 0x63c1b54a479dde) (w 0x15161c9854494e3 0x2952542c0830f75 0x385c53c4a879772 0x27cc0a989b8952f))) (q (q (w 0x10240bb41538db2 0x1f2c162886e82ef 0x2c365fb8c1c9373 0x10720dbc1b71629) (w 0x246220ec0ad0876 0x80c4094b1589a6 0x204e4d78e01163e 0x23fa32dc65b1079)) (q (w 0x2c7a58bc851056a 0x2ff2101ce010406 0x3afc5344b3d856a 0x229445487d1115a) (w 0x2d8626988ae96b7 0x2d9642185830fa1 0x26ec3f5831310e1 0x185e30b8ace9377))))) (q (q (q (q (w 0x156a567cb61113d 0xd940a14b61905e 0x2e3e160833496f7 0x1bf437f817918b2) (w 0xfbc2654b938926 0x3af445443ef898e 0x213406987d8974b 0xe25d4cb7b07c2)) (q (w 0xe6c08441418282 0x2ece73e83f08737 0x7ca5dac2ab1e61 0x36147a641f38716) (w 0x10ac1bb8cda9777 0x28b447c437784b6 0x209c43a4a2d909e 0x2df47444bbf8b8a))) (q (q (w 0x2f0e1558afa9783 0x2bea5e2c2170c8e 0x183c0e34bcb842e 0x2f3e18087f0979b) (w 0x1e6a5ebc1d5114d 0x7543cc4be3843a 0x30061e781c897cb 0x3056465826d11e9)) (q (w 0x305e1988dbd162d 0x232c47a8b6911d9 0x1b6260cc8bb11fa 0x2e062098ac31702) (w 0x279a60dc2cf1bad 0x135450f49e7800a 0x1f0a60eca791a5e 0x176c5fd4c1f858a)))) (q (q (q (w 0x32cc15c867897f7 0x1b0215cc2ad0562 0x36fa612c1d3010a 0x10240e440d581aa) (w 0xf2c1e8857a9853 0x6d40d685389857 0x37141408442835b 0xa0670086b3179a)) (q (w 0x256a61cca090661 0x70c3c186e70516 0x30fe18181d51bda 0x27aa620cea10c85) (w 0x1a8419240cf819e 0x310e5e982031c02 0x3116434850f10cd 0x251251dca3b109d))) (q (q (w 0x80c1404c4b83aa 0x13c1b486f48503 0xe1c20c840f1ab2 0x143c54783eb1856) (w 0x1dac38583a5104e 0xda625b87270972 0xa9a37ac60f16e1 0x18625b8c0e7059e)) (q (w 0x314e0998c5181e2 0xeb262bc3e3050d 0x14941e681f70e0e 0x71412682d6875b) (w 0xcc15482a7006a 0xd678f8b428067 0x1c1e01a8ae50f29 0x2b9647983130ff5)))))) (q (q (q (q (q (w 0x2d0e1f9802f0c25 0x22ca62dc0031da1 0x148446188df1ace 0x23043d848b38a4e) (w 0x234423187f49183 0x29f457d44639596 0x12d262fc2ab18bb 0x3084332415382a6)) (q (w 0x17e420c88c113da 0x178c2f38c51023e 0x143c0d682fb04de 0x22c445c893d0f2a) (w 0x5c3d888b710ee 0x22cc25c876b126e 0x171425a89f31832 0x10661f1828718a6))) (q (q (w 0xbec33384bf1685 0x12fe04b8c510f2a 0x184e5a180270c25 0x47c0858463073e) (w 0x54c2fc84bf18a2 0x1c9c53e8c5f0832 0x12d44f98c19096e 0xf8c1438c530b8a)) (q (w 0x12d44f98c191456 0x314c1f182870b8a 0x106411a8b348833 0x10662df85c318be) (w 0x20b40f884451e71 0x2bec31988fd111a 0xb1431a8a691baa 0x37b43c08dfb0de2)))) (q (q (q (w 0x200a231ca79079e 0x118c46784d502b6 0x118e6298a790832 0x173c20086fd1949) (w 0x1f74267879514ce 0x1f543f087c50f9a 0x1d9453c83cf08c6 0x12d44f988b31bda)) (q (w 0x173a231cbaf18a6 0x23c447687d9058a 0x16fc62b8baf08c6 0xca231c41902ba) (w 0x118c0d0837b01e2 0x2d62019c4190122 0xfcc38383c71472 0x1bb44f9831d1832))) (q (q (w 0xc2e185bf096a 0x314c2fa84190122 0xdac01680231b0a 0xcc3438b11046a) (w 0x25242e18c188047 0x27cc6fd86f1046a 0x314c2df8259096a 0x1721bdc0230556)) (q (w 0x1c1bd8dff05f6 0x1a1c01182ab0592 0x8e2e2803307c6 0x8e01184070065) (w 0xe2019ceef09dd 0x241ae84fb028e 0x81c0ac83268073 0x8c00181e70462))))) (q (q (q (q (w 0x170c1ec83d702ba 0x1e1c4e3818d0c26 0x6842df8a5504fe 0x2dc40ce80e70546) (w 0x131202ec2cf0046 0xd741e381410072 0x296c308861300ba 0x29545dc827f0f0e)) (q (w 0x170c2df82a3138e 0xb3c5b881a1033a 0xc002800901ce 0x4844dd40398046) (w 0x21a410f867280bb 0x39e39482e110d6 0x174073803310e1 0x121453c40338216))) (q (q (w 0x37b43b2837f01cf 0x1e1c01984c5099a 0xca45dc827f18b6 0x36432386430a9e) (w 0xe42df85c30046 0x171458882351a7a 0x1e54337886a8067 0x2ee4262810b00ba)) (q (w 0xe5c1b88641078e 0x1920a0c2350006 0x502032c4a50652 0x1e1c53c84cd06a2) (w 0x1941cb864104fe 0x34f4588803308fa 0x16fc2e285c30046 0x56c4a740338072)))) (q (q (q (w 0x37fc57d821f10d6 0x8c01982ab18ba 0x13dc48040338b7e 0x67416683d28073) (w 0xce00180090066 0xf4c1518b23144d 0x16fc2e280090006 0xa5c2e1850080cb)) (q (w 0x25c03280450c76 0x2a341bc8c570b8a 0xcc4d0849901ee 0xd743da8a28808b) (w 0x184c02283bb0762 0x126407b8d0f0012 0x317c2df80331342 0x7f451440458b7e))) (q (q (w 0xeec24c8afb043e 0x268407b83791a1e 0xcc02280910b7e 0xd641e38b6a80cb) (w 0x85c73940918006 0xfc20a0c3350662 0x50437787330d86 0x2dac54a83d70406)) (q (w 0x2440038bf700e2 0x126421385c303ce 0x3dc546828708fa 0xb3403280331342) (w 0xc1f182ab0592 0xa8a022c0450012 0x3dc54682a7150e 0xce01985bf0b8a)))))))) (q (q (q (q (q (q (q (w 0x19a2032c045138d 0x2fdc2da831d09d2 0x3dc1dd802d0dda 0x36141b58b111342) (w 0x171400480230d0e 0x11403280330b7e 0x11607b8a8c8067 0x37cc05e80b908ad)) (q (w 0x11e2032c259158e 0x17342bc40719df6 0x3b439c409195c2 0x1e2c17a414181e6) (w 0x109c2628cf31af2 0x47408d8738828f 0x7f624e8a76831b 0xd4c24a84231259))) (q (q (w 0x1b943828762840f 0x8c64bb872b0e02 0x37fa193cdf70ff9 0x20c43408b45057a) (w 0x170c455432991be 0xdee2df88fc86e3 0x2d821ebc2c50cbd 0x9dc0f88445071a)) (q (w 0x37fc57d84b31262 0x20c459583f1079e 0xf5c24882c51122 0xe341fa8b6087af) (w 0x24c413b81f1088a 0x37fc6d58afb0966 0x124416288911062 0xf5c3ef43d98fbe)))) (q (q (q (w 0x101e2768d7c87af 0x20044368905077a 0xc3c17f83110e2e 0x2e4c4558033134e) (w 0xff41fc8853117a 0x122c641848f0dce 0x37b42c182bd08fa 0x87c32f879514f2)) (q (w 0x1f7c46f88911062 0x2e3c34044199206 0x1954658859f1976 0x118e46f88911062) (w 0x3214340856b13a5 0xaac16082bd0c8e 0x532252c8df1062 0xd4406183c500d2))) (q (q (w 0x13b4719879f1afa 0x99c18588010252 0x2bec17d8cbb046e 0x118c48284a51bfe) (w 0x16ec34486fd11ee 0x123c4cb86e707ea 0x12d46f6847d0916 0x20c42df88ab14f2)) (q (w 0x224c47088df1122 0x106447e89030fbe 0x39c45e406987ae 0x2412034c7df00d2) (w 0x32ec2318335094a 0x224441886890dfa 0x122c23e890311be 0xf442bf40c3891e))))) (q (q (q (q (w 0x23dc0ea80c30796 0x265c3738cb90b76 0x12e425a8ded0ed6 0x23f4034886d14f2) (w 0x1a61eb87df0832 0x63c4b940c38a12 0xcd43b388530556 0xf166fd86f10b06)) (q (w 0x1b721e5c32d166d 0x26fc4828ec71aca 0x2ce41e58dff17fa 0x106616c88df10a6) (w 0x2e244f5804d0afd 0x2ff4705823f0032 0x65c14786c10526 0x23bc3a484190566))) (q (q (w 0x86410d85bd0d52 0x172446f8831078a 0x1d0434586d51206 0xb6425c876b09e6) (w 0x1bc465c88f703aa 0x38c448243c59bf6 0x10666ff8bfd05f6 0x86c20c82b30795)) (q (w 0x1a2c37888df0432 0xf2e47b81d51bf6 0xbec4df8e331209 0x12641e583331806) (w 0x224c470849517ee 0x106616c8dfb0de2 0x63c482860d0ccd 0x300c42982fb0556)))) (q (q (q (w 0x160c19983350ece 0x118e16c8dfb0de2 0x2ff221cc4391e2d 0x10e448283030c0a) (w 0x118c10c821b0796 0x237c0ea83c50832 0x1a2c37888f71206 0xca45d943c59bf6)) (q (w 0x22aa194c8df1122 0x12dc39983290b7e 0x2d2194c21b0432 0x10245bd88bd161a) (w 0x15ac2ec8b050b62 0x16fc4558e3d0dba 0x23bc19489051816 0x224c47082170b7a))) (q (q (w 0x21b425b871d1206 0x2d626683cf078a 0xdac0c789c30f05 0xcd442982fb0556) (w 0x21b405a85830666 0x133406183cf078a 0xf5c48187df00d2 0x2d62dd8dfb0de2)) (q (w 0xcc0e68d8d06a9 0xfe40c788ab0f06 0x87c266889306d6 0xfe41b840c385f6) (w 0x214c061886d08c6 0x197c3ca85830556 0x1f7c05a88fd043e 0x1a426683d71206)))))) (q (q (q (q (q (w 0x22ac104826c80d3 0xc5413585bf051e 0x160c6ff82190436 0x16ac47b8dfb0daa) (w 0xb6418f86690b2e 0x200426688df1062 0x23f4269890509aa 0x394205ac2b30cbe)) (q (w 0xacc2c18dff05fa 0xacc32f837a8187 0x21b406183299156 0x20c426784d1016a) (w 0xa3a05ac8df1122 0x23bc340819704d6 0x86410d85bd0dfe 0x122c247868507ea))) (q (q (w 0x29e427985831bfe 0x23f446f88911062 0xca43ef82b30cbe 0x1a43ef88cd016a) (w 0x29e426a84aa816b 0x29c468f40c3919a 0x2e4c17f81ed10da 0xaf44bd86e707fa)) (q (w 0x1e5425c8ded0556 0x237c44888310cbe 0x1244481848f0916 0x1f7c0618c8306f6) (w 0x30e05a885300d2 0xca64e68b450d11 0x16cc2ec86391875 0xbec194890506ab)))) (q (q (q (w 0xcc436e82170436 0xaac16482cd066a 0x1ccc46f88911062 0xca66f686e7096e) (w 0x122c641848f1bc5 0x23dc1f88827151e 0x16cc33485bb099a 0xfd439388df0dba)) (q (w 0x30c45584b70e66 0xdc63ef8069119a 0x22f42af82091a61 0x165c586874904da) (w 0x23bc2ec8e310d5e 0x16f426684cf07ee 0x16ec23e88f714f2 0x237c448856b1672))) (q (q (w 0x13cc3a0889311c2 0x85c48185c907ea 0x145c18a437b8436 0x116c53c88f709aa) (w 0x3b1c30d8b8908fa 0xbec1bd837104ce 0x12e43b588df1062 0xfd42e483d91206)) (q (w 0x2d442980c31156 0x8644828069119a 0x133c5ce42678436 0x32ec340868914f2) (w 0x86c1338331057a 0x237c44888310432 0x1f7c1fa8ded0dce 0x30c4558069119a))))) (q (q (q (q (w 0x21b4538820e84cf 0x2ba2107c2ff03da 0xfd43448a79099e 0x864107854286e3) (w 0x99a107c4b912f6 0xaf419a8331168a 0x37b437388310d02 0x83c44888df06e2)) (q (w 0x240c46683f50652 0x30c45585c907b2 0x1f7c03480b510a6 0x86c1608afa80d3) (w 0x2d40348de6816b 0x1a63ef80c31156 0x16ec1e240c39456 0x136c26688cd062a))) (q (q (w 0x1bf453c84cf09b2 0x5e41ff84030d12 0x214c481820f0d02 0x150c15582c5057a) (w 0x2244418893d0b06 0x1f7c3de821d11be 0x30e06188fd00d2 0x30c160893d0f79)) (q (w 0x1a60ae87df00d2 0x24e46ff86a503e5 0x2db2061c4e1096e 0x83e0da838f0c5a) (w 0x23f42df80691c3d 0x1a603487bd080a 0x19a2133c3d10b4d 0xaec14942c19736)))) (q (q (q (w 0xca624386008577 0x37fa1bdc2cf0545 0x31645a28b5d04e6 0xb14243893e84e7) (w 0xf2e53e8952878b 0x1bdc11e84110bcd 0x2e243ad875d0ce2 0x7d40d985cb0b52)) (q (w 0x1e0c1c4804d003a 0x37ec3628d25042a 0x12d44f984b9126e 0x8f62878615079a) (w 0x30bc04c8c710f09 0x30b21ebc4591576 0x2ff21ecc2fb065a 0x145a208c30317ce))) (q (q (w 0xae468e44198b2e 0x133c268881a8873 0x118e2c2806888b7 0x90468e820905bd) (w 0x129667d8068890f 0x2852021c043013d 0x34c42844ab94f6 0x16f442844bf8fba)) (q (w 0x145e366869c8a03 0x42401e80250081 0x8140ab403d88e6 0x161651182948aff) (w 0x422cfc52f1cdd 0x1a2008cda31ab2 0x16fc43a45a78bee 0x14342ef85a68b53))))))) (q (q (q (q (q (q (w 0x25a403445ab8812 0x172e06e8b1e8b6b 0x15ec413864d0a8d 0x177e1d284b90ed6) (w 0x5122fbc9e700d1 0x1c8474643e787ce 0x18166a688f48c03 0x17ee20985fb0a8d)) (q (w 0x3692306c623102d 0x22a2309caed0106 0x292453c461b950a 0x1a2311c491171a) (w 0x176c1324427884e 0x946128806884cb 0x1a212ac25500d1 0x17bc03445f18be2))) (q (q (w 0x17ce2f980688bdf 0x1472316c95500d1 0x17a4034451d8bb6 0x98e2ed82628bd3) (w 0x1a221ac5db0869 0x108c034460f8c1e 0x109621280688847 0x10da219c5db0865)) (q (w 0x10b403444378bb6 0x10ae2158068885b 0x1a22f5c5eb00d1 0x176c130425984b2) (w 0x1846308806884c3 0x1a212ec25d00d1 0x2a04034425b84b6 0x19362ed8a428c73)))) (q (q (q (w 0x1a2339c5db1545 0x2b9c034469d9582 0x1b0e58f80688d53 0x1a236ecaa700d1) (w 0x2d5403446e5972a 0x1bde55f80688ddb 0x1a2383cb3f00d1 0x2424034471798ce)) (q (w 0x1ce62ed8bde8e53 0x1a23adc5db17d9 0x176c5e347679862 0x1ed62ed8c0e8f0f) (w 0x1a23decc3d00d1 0x2ec403447df9056 0x20ae2ed8c769003 0x1a2418ccc900d1))) (q (q (w 0x340403448539902 0x22462ed8d1890db 0x2faa449ccfd00d1 0x1a8403448ab8bb6) (w 0x22f62ed89a48d43 0xdd2460ccd300d1 0x176c2b343758bb6 0x23364ee80688acf)) (q (w 0x1a246fc5db14b5 0x26bc03447718ee2 0x23be685806891c3 0x1a247bcd7b00d1) (w 0x146403448fd9af2 0x240e2ed8d6c8a33 0x1a2482c5db1ad1 0x2b8c03449099b0a))))) (q (q (q (q (w 0x25a65f0806892ab 0x34d24b9ca3300d1 0x2e6403449a58bb6 0x18762ed861c934f) (w 0x1a23b7c5db0edd 0x30dc03449af9b4e 0x270e6798068937f 0x1a24e9cd9900d1)) (q (w 0x318403449dd9b76 0x27ae6da806893cf 0x304a4f9cd9f00d1 0x36dc0344a158bb6) (w 0x289e70080689447 0x1a2359c6b300d1 0x2f4c0344a29975a 0x28ce58c80689457))) (q (q (w 0x1a2521cdf300d1 0x176c69b4a499c3a 0x299e2ed8d5a94b7 0x38ea534c5db1db1) (w 0x3b8c0344a718bb6 0x27164e2806894ef 0x187a4e5c5db1395 0x12b4034461f8bb6)) (q (w 0x1e4e2ed8792895b 0x29321ddc5db0775 0x49c0344a4d8bb6 0x4fe2ed813e824f) (w 0x1a241bc83700d1 0x37403442498492 0x1b7e36f806881bb 0x1a2168c2d100d1)))) (q (q (q (w 0x278c0344a819cf2 0x2a16552806893c7 0x1a251bca3700d1 0x694034497f92fe) (w 0x2a1e5b38068834b 0xeca546c5db164d 0x2aa403443b38bb6 0x78e2ed81e2952b)) (q (w 0xf52551c5db17b9 0x176c60843d58bb6 0x2a9e7178068954b 0x1a209ec13d00d1) (w 0x26c4034406780ce 0x294e52980689363 0x1a2554c5db19b9 0x30d403446778cee))) (q (q (w 0x2a605480689577 0x311a365c5db0d95 0xa1c0344abf8bb6 0x15762ae8068850f) (w 0x1aa560c5db1911 0x176c4c7406b8bb6 0x24ce4998068931f 0x1a222bc45700d1)) (q (w 0x176c5de48119022 0x2b8e2ed8c6e958f 0x1a24cdc99b00d1 0x249c034424b8496) (w 0x7e62ed81f8924f 0x1a21f7c5db07dd 0x110c03442038406 0x185e30b80688887)))))) (q (q (q (q (q (w 0x1a2409c81300d1 0xddc0344ae7979a 0x2ba65dd806886ef 0x54a37ac6f500d1) (w 0x176c45941538bb6 0xa0614080689167 0x1a5227cc4f900d1 0x310403445db8bb6)) (q (w 0x2c1662180688d2b 0x1a2103c20700d1 0x51c034406580ca 0x2c367878068828f) (w 0x21aa034c5cb00d1 0x57402045cb929e 0x2c400281090376 0x3a2020c297016e))) (q (q (w 0xe6a0ddc2cf17fe 0x191c13280410162 0x37fa020c2cf1d8e 0xfdc28240b18602) (w 0xe6e1598dfe852f 0x202258cc4271405 0x11f449c4b1f940a 0x14fe29f87a09647)) (q (w 0x210a3d0cca315f5 0x143c6f04b2784da 0x1b146fd4b2b8972 0x2c9e593884e966b) (w 0x92e2ae877f0495 0x15763fe85410ff5 0x2cfe434854110cd 0x18a07ec51701f9)))) (q (q (q (w 0x9dc36c41bb8376 0x37ec345823b14be 0x297e6fb88028a2f 0x17425a1c5511a49) (w 0x5743d9445188a2 0x26ce0c189b296ab 0x21a44338ead1079 0x2d860ad87fa96b3)) (q (w 0x29e25b3c4011919 0x279453c4b6b899a 0x2db63bc843e93cb 0x2ad25b8c40515dd) (w 0x1c9c14b4b8f8482 0x24e442b4297896e 0x2c8e59187e89727 0x302c3cf82631065))) (q (q (w 0x212c4208bf70f6a 0x16c43ca88508f3f 0x2aac42847b585f6 0x198c31b87950a86) (w 0x2fdc3cf82fb0f6a 0x29e23cfc84b1082 0x11f43cf884709aa 0x11f45c987e90272)) (q (w 0x1714421479f8fd2 0x24fa280c50107f2 0x210442584971946 0xf623dac85508fa) (w 0x16843ca87650bf2 0x20ac428891f1bda 0x213459188570f6a 0x4e43cf88550a02))))) (q (q (q (q (w 0x1e4c42343d988fa 0xc043ca84e710a2 0x8645c44501907a 0x1e6c05a8b2b057a) (w 0x17242de884d1bfe 0xf2441e8301100e 0x326a2d0cda9109e 0x2594423810b12f2)) (q (w 0x1684428821f176e 0x11f4280849d0f92 0x215c41e87e90602 0x32aa280c3d91b52) (w 0xc940fd83b30b76 0x2dac2d68a4f0cd2 0x215c1ec847d0a02 0x2fdc24b86d2864b))) (q (q (w 0x1fa418088411096 0xc921d9c3d9107a 0x3b4a192c3b31646 0x170c65543b386a2) (w 0x2abc3c343d98b76 0x2b4c22387388a03 0xc9425185bb0b7e 0x1fa426a8847099a)) (q (w 0x213451d8a60888f 0x212427987410b7a 0x1894428832500e6 0xfdc37e874b1086) (w 0x20fc42485bf1086 0x111c2dd84db09be 0x19a2223c7e910a2 0x15ec2cb85cd00da)))) (q (q (q (w 0x17143c38a3b073e 0x21044258b7506a6 0x1dac4278abf0b92 0xc3c2a1406d8972) (w 0xb0c15f8b670d02 0x170c03688550b9e 0xfe420088431c9a 0x20fc4038849088e)) (q (w 0x136c266832508fa 0x168c3f484d5108e 0x1b4591885680db 0xc9638d84f280db) (w 0x23c404444798f6 0x10242f744a38116 0x16860da8e6a8af7 0x21ba2e6c48314f1))) (q (q (w 0x17b4401879b0d7e 0x61c10b8eab0402 0x173e27681890302 0x22b42ec854f1781) (w 0x16fc144807311e2 0x173c2e685b30b7a 0x173e266828900e6 0x1afa369ca4504d1)) (q (w 0x17643c589c31d56 0x288c47e84a5016e 0x28c42e784271506 0x6040c3828909ca) (w 0x173e27485b30312 0xd141a18cbd146d 0x13122e7c2890b9e 0x12ca39cc9c30492))))))))) (q (q (q (q (q (q (q (q (w 0xa240398483056a 0xae404386708e97 0x27dc61280d50662 0x22b44788db310de) (w 0x2254471883511f2 0x1b5436286f10512 0xa24039874b1bf6 0x16ec5188739084e)) (q (w 0x24842fc82fb0b7e 0x173c33482891c7a 0x2dda2e7c5bd0b66 0x13a4033820114da) (w 0x173c101860f12e6 0x13922e7c5b30312 0x8042d9818914da 0x42c26547399876))) (q (q (w 0xd141a1885b103a 0x30ec17d831d0e72 0x6bc5cf47398b9e 0xd2435787150e92) (w 0x1dac2a38c2b0876 0x29e41c587410ee6 0x221c27984b90a1e 0xcdc440856d1562)) (q (w 0x17620d7c6250b92 0xd262b485b3178a 0x1ce42fc81af09ca 0x173c0c484a9099a) (w 0x10ee23e83f0835f 0x37b439684cd035e 0x1324085881c835f 0x13261a2834310b6)))) (q (q (q (w 0x1794085840919b1 0x15a45ac8241103a 0x17e40c482890a9e 0x132427987730e82) (w 0xbec49085bd0b76 0x6bc71e85b30cd2 0x19a410085d90b9e 0x37fa0d7c5b3035e)) (q (w 0x1d447542018cb6 0x90416f81c3141e 0x37ec36a868b0402 0xc7417d82890b76) (w 0x16f42e781af120a 0x61c18e861c80eb 0x13262b48c26835f 0x143c279824112e9))) (q (q (w 0x15b4558888710b6 0xb7430a456d8b92 0xe94547850f0216 0x2ac4443856d04c6) (w 0xd245c2801310fa 0x12d439286650bf2 0x6240c382890b7a 0x1d419185b312e6)) (q (w 0x168c12f8d65099a 0x1b6212fcd65099a 0x312c47843498826 0xc8c482456d90de) (w 0x2f2c6b545a384be 0x13cc48e82b50c62 0x16cc19186650bf2 0x153c74480728b9f))))) (q (q (q (q (w 0x16fc61388ad01ba 0x312c18a45e58512 0x274410e8225055a 0x1d042f28e410f7e) (w 0x37ec27986f10d8a 0x238c41a88f911e2 0x7a4144864b0b9e 0x19a412f813b00ea)) (q (w 0x16f419185b30b46 0xc8e5be853884bf 0x233a12fc5bb04bd 0x2c442e45a394be) (w 0xc0440e40b18fe2 0x1d345c5843e8b9f 0xac435686810ef2 0x82c1b445e5855a))) (q (q (w 0x13342df885d1ab2 0x2bec6ff82fb0cd2 0x202c43488610bca 0x192c2e4886310b2) (w 0x1dcc3a085b303d2 0x1d425c876b09e6 0x1abe10d8bf48c63 0x65c51a8715832e)) (q (w 0x1d040f485c915f6 0xa2c51a473989e6 0x5a411c87390bca 0xc7433285f90bc6) (w 0x7a432585c90c62 0x13cc3b987410b66 0x1ce62df88a68c63 0x10be31b842f0d35)))) (q (q (q (w 0x1cc3c1845f0ad2 0xf8c0fc8b81039a 0x13342fc81970e72 0x232418e86690cca) (w 0xa24318850f188a 0x1d42dd86250b66 0x6bc32d8b7283f3 0x1ca0d7c5b3120a)) (q (w 0x13245c085d9085e 0x2f2c49e87b70b7e 0x17e433484cd118e 0x10be18e85b30cca) (w 0x10244db81fd00e5 0x22920fec8c7104e 0xacc3ec81fd0b7e 0xc7433484cd085e))) (q (q (w 0x16ec0fc886711d6 0x1d42d98289035e 0x3cb42e787fa835f 0x16ec31e85e483f3) (w 0xad408981671186 0xc044118a5705be 0x9040f4864b0b92 0x1d046fd868b0de2)) (q (w 0x6bc0fc84f30ee6 0x1ff20fec07504be 0x16ec347442f8a1e 0x117e2d986650bf2) (w 0x16ec15a842f0bc9 0x1fdc22f82fb1bfe 0x1dcc0fc81fd0fca 0x6bc12084f30e82)))))) (q (q (q (q (q (w 0x97c0f4864b0b92 0x44c46741af80ea 0x6be2de81ae83f3 0x1a520fcc1f91005) (w 0x7f65188a7908fa 0x10be10184cd0c1e 0x10bc0fc82b51bfd 0x6bc12f80750512)) (q (w 0x27e46ff41f985b2 0x7e60fc85bb17ca 0x133430782d903f9 0x6bc14481f90406) (w 0x2d8c10b854283f3 0x2bac37b857109ea 0x7f471e820083fb 0x60414485bd1462))) (q (q (w 0x7e40d7825f00ea 0x25cc18e842e83f3 0x6bc2d9828903f2 0x7f61fd8e9083f3) (w 0x8a41448e3f0b7e 0x1d4575818114de 0xbec4b9825f0cd2 0x2bec0d785b303f2)) (q (w 0x25cc5758a6f042e 0x6bc0fc82fb0cd2 0x6042d9807504be 0xac410d832e80eb) (w 0x90c17889ed05f6 0x6be0e682350472 0x7e638e8c7b13ad 0x27aa100c19513d9)))) (q (q (q (w 0x21b42528249016e 0x21546518116816f 0x210423e849717ee 0x1dfc42588fd0bf2) (w 0x109c26284cd1526 0x214431087a8822f 0x15c42583f907f6 0x20241ca884300b6)) (q (w 0x45c47b872910a6 0x1a7431c8a9306ba 0x97444984271082 0x212c3bf80b7094a) (w 0x2dc2138a1880af 0x2cbc02b41179096 0x2fdc47b89e31012 0x97421388411526))) (q (q (w 0x92642580b7094a 0x97e4258133016d 0xbc2a683d900ad 0x212c4f589e71276) (w 0x274c0a34057884e 0x97412480571012 0x1bdc42580b7094a 0x32aa02bc11704be)) (q (w 0x15c31380571462 0x45e2df885080af 0x45c03684051931 0x56c03641179086) (w 0x1b608b83fb0f52 0x45e20684450a8d 0xdb20a3c38d06c5 0x328442142498826))))) (q (q (q (q (w 0xd8e31d864c84bf 0x386a1b6c77309e5 0x331c3ff438d85fe 0xb1449e439590d6) (w 0x22cc381824887b3 0x100c1ff84cf14e2 0x29e438e877307f6 0x12fa1ffc4b709e6)) (q (w 0x12da217c4670cbe 0x246476a43dd87ba 0xcba22fcf011dfe 0x1e9c149432f9bfa) (w 0x22d43f14497908e 0x4c440644a590ae 0x111c46244c9825a 0x15c62cc8b2a8a8f))) (q (q (w 0x11f454f80c90a8d 0x239445186730046 0x2da42fd85df046a 0x14ac1ad8db10a1e) (w 0x1dcc46284131076 0x62c0c486c909e6 0x14a42978955030a 0x16ce2de88d48a8f)) (q (w 0x2aaa197c2ab065d 0x173e2a1852d0a56 0x2dec14782ab174d 0x228c342871b032e) (w 0x16f42df84f31b62 0x8d4204884b0d92 0x266c71c895511fa 0x14bc0c285290316)))) (q (q (q (w 0xfa436045df8312 0x4a456381cd0b02 0x98c2a0857d0656 0x6240c58289032e) (w 0x12d43a888d90a1e 0x18861558dfe8bf7 0x6142be8b1105f6 0x4e433946278312)) (q (w 0x178c204890315a6 0x212c31382350bce 0x143c27987730bf6 0x23646d888a30fa6) (w 0xd642dd85bd0b7e 0x6142ef852b06b6 0x255a2efc18b0312 0xda4547807d0216))) (q (q (w 0x147c2a385bf1146 0x2314269887f1042 0x6240c2883b0bbe 0x14c425a87250316) (w 0x151c2dd88d88a8f 0x16fc0d780108a8f 0x23642878541003e 0x65c14782930b76)) (q (w 0x21fc28f85471096 0x177c0c58189030a 0x12d43a884f30d0a 0x6be2d98ded0dce) (w 0x271c66085470b65 0x6240c281af0556 0xaac39f41af8316 0x13cc342828f12b2))))))) (q (q (q (q (q (q (w 0x6142de8db1032e 0x8d442581890316 0x14a40d7899b12aa 0xcbc52d41af8a5e) (w 0x13da197c18b030a 0xcbc294c99b046a 0x7541818c3f1096 0x754294432f90ca)) (q (w 0x4ec08c452990ca 0x4465d8a070d46 0x42c1cf8051074a 0x18543a880ab0476) (w 0x143c25a81c317ca 0x228c0ea832f0a52 0x16f42df88d91b62 0x6bc43283030b76))) (q (q (w 0x208428f83591076 0x460c4818b030a 0x444cc82fb0b9d 0x2ae07b83ba8023) (w 0x3de008879511b9 0x377a0d7c99905f6 0x21fc410851f04e6 0x9ce00888dd044e)) (q (w 0x300c139829b11b1 0x4446e88650122 0x6240c281af1076 0x2466f686e70316) (w 0x2720d7c2cf12cd 0x17144728cc11342 0xfe423e88a30c8a 0xaac295852f14f2)))) (q (q (q (w 0x6240c581850cbe 0x168204ec01111ba 0x147c32985d10802 0x1e5410f887f1042) (w 0x23746f687650cbe 0x23a2139c09d0022 0x27426682730cda 0x14b4297879505f6)) (q (w 0x532008c01111ba 0x56403080770166 0x1afc0ad8a1912c2 0xd6c1ac81890316) (w 0x1fe407b82fb0252 0x20ec26984e1118a 0x62404884cd1316 0x354203bc1850316))) (q (q (w 0x6140c5847d1b8a 0x1dc53c80110312 0x8b424287528023 0x1b0468288090f8e) (w 0x254013807d0192 0x1dc2e28db080ef 0x1d0c2e1876303aa 0x5f40bf817b05f2)) (q (w 0x9c04a8cf102de 0x9e25d80b9068a 0x1dfc359829911c1 0x2341f9407780c6) (w 0x24632f886a811b 0xcca04ec2ab0cbd 0x61c13140f794fa 0x2b1c585814d83ca))))) (q (q (q (q (w 0x5f62418db282f7 0xa520c2c47d1531 0x1b541f0899502fa 0x12dc6fd82350e3a) (w 0x170c1d7877f0e0e 0x5f61a980730b8a 0x143c279824114e9 0x20243b18709101a)) (q (w 0x62e30783ae8313 0x9ce1a9844b075d 0xa6605c8b4b0862 0x18fc2fc845f14f1) (w 0x1334236864f00ee 0x4c47a283ef07e6 0x17140318299077a 0x3d404a80f101c6))) (q (q (w 0x2e8203bc5c30172 0xd1403b872b013a 0xf7203bc0f10172 0x1da14cc4090192) (w 0x12ec3cb40778b7e 0x20244ea87088537 0x32439585c51a2a 0xcbe07980770172)) (q (w 0x2e41a2806b14a5 0x2b44252806b8022 0xa4c24b82ab1946 0x1f621a9c4090192) (w 0xd4c0cb8b6f1666 0x328c035885686a7 0x214432f8ad10556 0x1a142048353108e)))) (q (q (q (w 0x1dfc6f686e709e6 0xef41df85c500ee 0x1ae2df839f065e 0x2a643b2848506fd) (w 0xa041ce854f1bda 0x1cc1a2843306ba 0x1cc0c282730022 0x6145d78a98830b)) (q (w 0xbc14d80730192 0x171405c80f90042 0x146c1e384c10b7e 0x10c2017c07700d6) (w 0xba0c2c3570762 0x2e403581850b86 0x1ae2d1886e805f 0x14240e48643119d))) (q (q (w 0x1c7439383e10906 0x3fc039839f096e 0x2d2c03b84090192 0xbc07284310896) (w 0x2f8c00a40ff8172 0x5bc3a2880d02ba 0x3fc1de834519e2 0x48c01780b901c2)) (q (w 0xbc07080ff077a 0xbe11980158172 0xbc0398b3b07b9 0x5403b84090192) (w 0x9e00a84c7004e 0x9c0aa801507e5 0x11bc1ee8072804f 0x1024064802706be)))))) (q (q (q (q (q (w 0xd7c14c402780ee 0xbe03b846f00e6 0xaac3598b1512ed 0x1a144f882930282) (w 0x34542fc84f3123a 0x290c2f887630e56 0x1c240cb85c30b7e 0x207c678880902e6)) (q (w 0x1dc05c83450192 0x3fe2e280271696 0x48e00a802f095d 0x16fc218844b02f9) (w 0x32409180ff01e6 0x2d2c03b80b90812 0x5ec0c440ff804e 0x170c1f98155012a))) (q (q (w 0xbc03b84090b8a 0x3fc21b80f3002a 0x2dba00ac0b9004e 0x1502013caed080a) (w 0x20243848763032e 0x1de2b58966805f 0x1e0c6fd861319c5 0x48e008835c81ff)) (q (w 0x320a0c01109c9 0x44003400d8022 0x5560088bf6800f 0x1ef20bec0110ecd) (w 0x445fc41858022 0x8ce0088cde8313 0x3362139c0111325 0x440e042998022)))) (q (q (q (w 0xa6e0088afe8383 0x1462197c0111ae1 0x4401643538022 0xd5e0088a82805b) (w 0x28a21acc01113d5 0x446d0435b8022 0xdfe008893486bb 0x38d2093c011024d)) (q (w 0x444f1439d8022 0xec600889ee875f 0x260a1dfc0111635 0x4433b43c78022) (w 0x10de00884428863 0x1bd2221c0111025 0x4405b444b8022 0x19c418283068023))) (q (q (w 0x904088810d0386 0x2de0c88195171e 0x1822086c0d30575 0x1b1c6ff8543088a) (w 0xb41b5411196ba 0xa6a016c1870592 0xe0a14dc3bd076a 0x75430a42bb88d2)) (q (w 0xc1642c833f0676 0xc1e5988015145d 0x65c1c1cb7d0a79 0x117e19f8339076b) (w 0xce42de83b51109 0x7b435c43b5867e 0x17141fc887288d3 0xed4446845f110a))))) (q (q (q (q (w 0xc142e18888876b 0xdb61b685e688bf 0x50a236c5e90c7d 0xc9619e8339064a) (w 0xdea237c70b0971 0xf743e688950192 0xce419284850906 0xed441f8259067a)) (q (w 0x20fc1fc8286892f 0x117c43944a5876a 0x129644684a507f2 0x16ec0a0806f15a5) (w 0x1e241ce8899013e 0xaac13c810502c2 0xac2fa87ed0552 0xde41c88031004a))) (q (q (w 0xfc099812108fa 0x3d41ac84f908f6 0xed441f8337084e 0x125c182406f894a) (w 0x21dc25285bb1112 0xcec568406f80de 0x16ec4444337867a 0x9644ff4305860a)) (q (w 0x135408587ed060a 0x12dc39381c908c2 0x1bc43d833d0676 0x552182c3b5107e) (w 0xcee307828117d2 0x22621c8c47d0821 0x1bc43d8305066e 0x1bc1fc888c80df)))) (q (q (q (w 0xed441f828700df 0x1be037887308be 0x1bc19e833f06d9 0x38c1bd806f846a) (w 0x120c24288950f9a 0xc161da883f064a 0xc9619f83390705 0x221432f85bd1119)) (q (w 0xaa4155818f064a 0x21dc07a806f0546 0x1be1da883f060a 0x2b4a182c46f07d5) (w 0x17e45f9432589f6 0xce606e833a866f 0x1a19dcacf0ab1 0x17fc2ad433d8d0e))) (q (q (w 0x324a19fc6350c66 0x23c0ab436d8266 0x4cc1cec0f30707 0x117e3018262876b) (w 0x3bd2237c0f30c31 0x2402226c475089a 0x125e57c8a791dba 0x129653b89e1135d)) (q (w 0x10be32f842f10a1 0x12be47f85ed10a1 0x7d410f821b1711 0x140ad8a1283eb) (w 0x12ee075811b0016 0x2d410c826b0d01 0x160c1b884671bfe 0x273a260c06f0566)))))))) (q (q (q (q (q (q (w 0x305a272ca7909aa 0x197a28ccded0dce 0xfe428fc8a91d22 0x21c04286708a53) (w 0xb6c566452b80de 0x14ac10a852d839a 0x8d4053826b1966 0x2c5c149828f0bda)) (q (w 0x20b44288b6f11fe 0x1a1428f852911b6 0xbec25c897b09e6 0xbec296452f8a32) (w 0x252c0a2452d846a 0x56c2e589a31196 0x64338804d0092 0x23b4049852d0d82))) (q (q (w 0x29c25a872518ba 0x2dbc58b82930192 0x1a144ae826b1966 0x17b446d851909e6) (w 0x1bc41688ff10a2 0xdc405a86808a5b 0x1f7441688db00de 0x292450486d28a8f)) (q (w 0x156655d8851097e 0x1e0c06886b70335 0x156422383710b06 0x305408f8879046a) (w 0x7dc480886b0ffe 0xbfc10c830f03da 0x22ec46d81750622 0xbec29884a90fba)))) (q (q (q (w 0xa42068c06f1dfe 0x2aec42884bf01fa 0x1ffc435811f0692 0xbf4135827504ee) (w 0x3442a382bd0616 0xbec3ee88bb1dfe 0xb6016833c81a3 0x209207ec15909fd)) (q (w 0x5d60b2816b1d16 0x29020cdc06f168d 0x200213ac007065e 0x252c230831f0216) (w 0x240425b88270e4e 0x3cc23d840915a2 0x23d446583a506fa 0xcf61f180dd0b82))) (q (q (w 0xcf619e85c51151 0xd2630d8a7d0421 0x4d609a81370e55 0x2cda2a3c5cb1bfd) (w 0x1a2c19983310362 0x3b41ac45598de2 0x3bfc54c455b825a 0x156c45d812d097e)) (q (w 0x4f411a80388ad7 0x3adc30a850d0b4e 0x2f6c4358a7b11ea 0x4b42b584cb073e) (w 0x37bc32c456b885a 0x13342e645a18bf2 0x22ec216812d098a 0x156e2b5855b11fe))))) (q (q (q (q (w 0x96c2f983030b41 0x15ae4358901085a 0x16d42d0cf3514f1 0x49c26284cd0ad6) (w 0x10b42ad825b025a 0x18b42c985a6824f 0x132c0938013000a 0x2c2c005812d085a)) (q (w 0x49c00980050c5a 0x8ca093c00b025a 0x23fc3208643072e 0x2fc11a812d0936) (w 0x22ec5ed88510fba 0x8ce093826104f2 0x2e72130ceff07e1 0x98465d84db09be))) (q (q (w 0x1ffc2e585431972 0x37b439986e70976 0x2f6c3ee8233096e 0x22a443588db105a) (w 0x704388423380de 0x14005801319e2 0x2a2a1cbc12d017e 0x11cc1af83eb00fa)) (q (w 0x13141cf84cd0876 0x1c3409688a90996 0x8cc6f684b70e5a 0x14005801319e2) (w 0x3adc3984233817e 0xfae53d88f511da 0x2fc265839f024e 0x8ce11985c5025a)))) (q (q (q (w 0x84410982ad0401 0x1eec53e893d044a 0x236c4d1807d0126 0x12e44bd8ded0dce) (w 0x28453d88f500de 0x14005801319e2 0x2fc119825710a2 0x33c41ab4201825a)) (q (w 0x2a4c52580050026 0x8cc09680bf0016 0x37fc159890e86af 0x49c55282fb01ee) (w 0x94c6f686e710a2 0x98221dc23304ae 0x1ccc4bd834902ba 0x10ec0e684b70972))) (q (q (w 0x2fc1008a4b099a 0x3bfa100c3570466 0x4c53c84ab02ba 0x280c52584cd000a) (w 0x8ce09680bf0016 0xd2600582571615 0x1714093812d07d5 0x29ec265839f0692)) (q (w 0xbec1234349825a 0xfae05f8ad906af 0xfac05c80931345 0xfae03e81068173) (w 0x170c47a8b3512a5 0xfac05c886b14fa 0x2e404981068173 0xe21a4c3490173)))))) (q (q (q (q (q (w 0xe609680b91392 0x1ffc05b858513ed 0xd2442882410072 0x12e4279897b0d0a) (w 0x49c46d882d1d6e 0x4b405c8a7b11ea 0x2c2a01cc06f10d6 0x73435f85670402)) (q (w 0x2c2e288ed0e62 0x132c1cf8a4b11ea 0x4b405c8a7b0072 0x2de1198039824e) (w 0x4c67881c119ed 0x2dc05f80050016 0x4b4179812d0072 0x2640ae80c6816f))) (q (q (w 0x268c14284550296 0x286400580050182 0x21441cd87dc8173 0x1d1405c8d3f01b6) (w 0x2dc17d800b0026 0x161a05cc12d0072 0xe448940c182b6 0xe1c05a8e9c818f)) (q (w 0x50c26d8219057a 0x984108833107ea 0x31c0ae87dd1dfe 0x1f40e680c10ffe) (w 0x1c744bd81070e8a 0x12dc25c86e70e5a 0x102421488bb1bda 0xbec01c88a90172)))) (q (q (q (w 0x159c50c40b9816e 0x2dc05c80bf0402 0x143c47a40b7824e 0x31e01c8bda8173) (w 0x363c15584bb0a8d 0x41e05b8039072e 0x137c10c83f71d39 0x1ffc130879b09b6)) (q (w 0xe445484bb016a 0x37b43738cb90e5a 0x31c3ee80b710d6 0x29f42c14107820e) (w 0x4b656b87fe824f 0x41c42882b31046 0x37b437380c70fba 0xe605b886b0072))) (q (q (w 0xfc4156830f1b85 0x1cb44e880f7044a 0x1eec46d882d0dce 0x1ffc4a58ded00de) (w 0x214401c815d02b2 0x1dd42e540b79176 0x5740ac80f70132 0x37b4373800b000a)) (q (w 0x19c421c886a818f 0x1f403f80810eea 0x13cc367897b0d0a 0x28bc4768b6f0972) (w 0x236c41680a112fe 0x1fe037885101b6 0x1ccc1f881591295 0x127458b89d10dde))))) (q (q (q (q (w 0x1eec53e807f08fa 0xe405b80c702ba 0x119479d85ca80ff 0xe44a5847d020a) (w 0x20451781ba8103 0x14fc4804081800a 0x3774209886b0082 0x8d412d8f2f049e)) (q (w 0x4c002837b059e 0x10601c88cb0016 0x2de01c894b0b41 0x3cbc23e84130729) (w 0x2dc1bd804104b6 0x1453e80811176 0x36c465800b0026 0x5644a587ff02ba))) (q (q (w 0x574489803900fe 0x1fe4a583f08083 0x3472040c2b313a1 0x1f742e28b6f0566) (w 0x21446fd86d50082 0x31e53e8a3c816f 0x37ec4ab807d0126 0x17140028a9f0176)) (q (w 0x170c1bb40b7816e 0x73c0e980ce81b7 0xabc36082950a7a 0x299403e8b6f056e) (w 0x28411a80bb02ae 0xd7c47680410fba 0x37ec36a885108f6 0x2b7406d84b9126e)))) (q (q (w 0x2402067c0b70856 0x2e3447f860f15f2 0x1f7406785f30bf2 0x21444bf847d0082) (w 0x232c05b842b01b6 0x2dbc45a40b78072 0x1043ee80d30512 0x2dc6fd86d51176)) (q (w 0x208c5ab866e816f 0xb643ff85cb0226 0x28f2067cded0dce 0x36e0ab8a7d00fa) (w 0x2144067811b02b6 0xe44658dfb016e 0x16f 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1117019163707261062),(3,98967590600839),(6,98967590600843),(8,8338914727845095194738),(10,14161666199),(17,963884132261617799),(19,1080990366621106215),(22,1121499123834781831),(23,579425458335458254081504469062),(25,136903090692231),(26,8633846421756474114184),(28,131956093378672),(29,126456119214201),(30,4381532852081048213366829793575056),(31,986406528176316550),(32,131951664193648),(33,495229214649005789277230039174),(34,968389382498607239),(41,774704908217745549),(43,986406528108871734),(46,1135027515104124989),(47,1121499123834839191),(49,1117024664419754118),(50,8338910223695779127410),(51,16376160370),(52,76473745632143375913828466),(53,104581233963612967367802962),(54,119309226369078),(55,67),(56,8486475169634681413782),(57,14362787926),(58,139104395567159),(59,9187564034427402395801),(61,103915324833806),(63,12987588811659330584664),(64,175925551636497),(70,932356186828841099),(72,131953878057016),(77,104576326629737570555781146),(78,1515633),(81,175930249535505),(84,132503701987442),(85,8043748803868984664179),(88,927843788289327160),(89,954879131560116373),(90,335897),(91,72544035611479252979810363),(92,8855491060922825105507),(96,131951932342351),(97,309515235402075895101768572954),(99,15975961332358422069262),(103,72542301387852740937080891),(104,594281042218956349056226025533),(106,11437373171306787553299),(108,14362820694),(109,15975961332358690554000),(110,995415378846400626),(115,6174728217),(116,9187559539076192723097),(126,106394770402106484542537815),(127,8486430115494854262826),(129,7018293144695921571928420030791706),(134,11437526309087280939033),(136,309521281802300121994276339746),(138,109412029908202684592807978),(139,517967839459205205),(145,116561924391106),(146,1035930730914562195),(147,131951059460121),(150,131955220676636),(154,8855423546513719083120),(156,1810649),(158,1139547610090717298),(159,66195625441946407068024947),(160,1139532216458084546),(162,1558296054712582170),(163,1612345298024849481),(166,70728875868536988339617907),(169,70730646931578211273465906),(170,1121515618656944322),(175,1486237360290619402),(177,80273610948643),(182,873790146729820294),(183,873792345753075846),(184,873796743799586950),(185,124804368777350),(186,1612415116274950179),(187,1558361475721682970),(188,14905419600110310195234),(189,70729060349479178468409459),(190,76473745555581632492617842),(191,873797843311214726),(194,76473745654661923538010226),(196,1121515617918664857),(197,76473745650164371560136818),(198,1116979029653635192),(205,2028456387322359838346022978994186),(209,100066833784966),(210,9187537010630480781426),(211,126455112851590),(212,136349978918928),(214,1612345298024603689),(215,1121523864993980569),(219,100617193595030),(225,58827899101234),(227,136905573990569),(228,1558296054712647754),(229,6937153602761000305435512970862614),(236,10994736881380184383498),(240,102266125508746),(241,8634062632473752592499),(242,128654404575370),(243,128655344099466),(245,2312442299146564760276648040136722),(247,110024055992072573796352043),(249,386577386038335462755241217985166960730138),(250,4575283464424284102690),(252,1062218445477205542467281805334),(254,1117005969499824145),(257,1139547609687761010),(258,8486470663288824971407),(259,9187514494833447780466),(262,824256598410469415),(263,277330306792439746886575341625),(272,139102919409821),(278,100615448510550),(279,16107610289),(280,76171182126799605006909499),(283,1139547609620979900),(286,168799163856272483143475468785030770507810),(291,16107307068),(292,6937391256114866212516770131591240),(293,75264524655616365983866994),(296,100617462112370),(298,102816485367922),(300,102816619585650),(301,100617327632498),(302,102816350888050),(303,113261912760374),(304,12987588809460038893660),(305,819754100241612915),(306,837768498751094899),(307,307042076882518938999410982946),(308,1441288232415461424),(310,486447589735653418),(312,130873009199294454394388522),(313,9335038905077705801922),(314,76471457997162163891142791),(320,1139547609688113266),(323,102816619053134),(331,284756435575738609517805649926),(332,9335038905077571535002),(333,75263639108311990523805835),(335,15791237168294584082458),(338,8080624277616820707463),(348,960732748074450556284108587042),(349,1035947225468428422),(352,9335043406478376927403),(355,824258249557745814),(360,846779546564911218),(366,846779546229489707),(371,138554572242993),(373,193522167414871),(375,9335151500564874297500),(386,43435675926542),(387,127008090284239),(394,2515266397298923014271456770277404),(400,103916131229862),(401,57181517660198),(402,623992510040907897224212086940),(403,104580717175511741775888443),(404,12618117929805699014681),(407,842273747646120104),(411,136897050124345),(412,626472924402985976223178965106),(413,623994323392716794026003202126),(414,594281042366814069657065898096),(415,511804786755282129721090455014657052999714),(425,9335038899576925937778),(426,76473745654644879362752685),(427,16107675792),(428,986406526230118514),(429,76473745442975696809074802),(430,98967590625448),(432,16617195862012337906097615151594356742),(433,1103501218133999731),(436,19109822912281631034617071769791774734),(437,1121499123901980838),(438,986406528444645511),(440,15052993574142812373017),(442,69520097640877802478755955),(445,1121496924475826326),(447,9334894775043940892811),(448,1035941177416278150),(449,84672462856327),(454,33798608172834084806772845579677294219875745857570),(456,114859759901061978576855099),(460,702640715096104976),(461,4026982425),(462,118207835938951),(467,2028466290842674116885172300431366),(468,102265051390013),(470,2211005499581924213504224828604426),(471,69823546729544850863652978),(472,8080516178031825715357),(473,136354006147224),(474,986406528444670087),(475,9335106446426121650314),(476,50583642456090),(477,8043748803866770071667),(479,1139513522344231051),(481,995415378242396298),(482,1139531660124676121),(483,9187564034978970435768),(485,11142914363603156426766),(489,873799495061913738),(490,6936818046562150465651),(491,534855083633995089846780158090),(492,8120377361),(493,1540279456911376406),(494,47834259308566),(496,1540279456911474710),(499,12765561280205808680975),(502,15705333967),(503,8080637785666051260531),(504,23623073880),(511,539806538902985736665738960913),(515,1139531115805499549),(517,138549002207256),(520,114859759901112008570535995),(522,15052993573043837698114),(524,13356510121307381817403),(525,950361788171845811),(526,282280555386464868729455443995),(527,846853145309220565352855535686),(529,118211795902578),(530,120410819158130),(531,120410953375858),(533,118211661160562),(534,120410684416114),(535,8855256894081488846898),(536,76473745488014991617630322),(537,963886882650996851),(538,981901281160478835),(539,9335173996571838972018),(543,921139219441970303187357696050),(545,76473745587108476802629746),(547,517963990832963606),(548,121510397894811),(549,626472923665098192828168077426),(550,9150580474289180573846),(551,175930249977885),(552,61146921975065661993044060364001869858),(555,842273745968218226),(557,14315123812294747291714),(559,9335043393282626437235),(560,1558295504352788506),(561,9335174026812032729202),(562,50583440949296),(563,30790016974870),(564,2150183024433192946639856491315210),(566,9187523508629973655666),(567,118211392782471),(571,76473561187221736735260878),(579,777520040665260331767880409137),(585,2434136767347830231678982132613144),(587,9298239996916614783064),(593,819735406262214710),(594,626472924144713527747822157938),(598,1035952171391279218),(599,1117024661197946928),(601,66528238829624),(602,416),(603,428),(604,424),(605,113261979869331),(607,8855256894083166822423),(608,30226503153601753919987734),(609,11585690271164783878194),(612,986390583378493498),(619,9298212941231439978587),(625,2515266406971510306941989988876316),(626,1080983771161493533),(627,50031738830877),(631,32438948806682),(632,66526627987481),(633,420),(635,68723436568618),(636,986407080079573106),(638,68727262109756),(639,106394770402106484743864407),(640,8117553800061971415155),(641,465523393786755840861655188370248951742470),(642,57491443542417847953778846112267059206),(643,4243233078744013463607),(645,68725382709277),(648,194620672491619),(649,194621209362531),(650,194621209395299),(651,517972786523103285),(652,136355549462588),(653,963870386017198219),(654,15705333875),(655,1117024662809133134),(660,1117024662809133169),(661,1751943688038268943),(662,9150666050928236740720),(663,1117024664419942582),(665,120410416005259),(672,517972787932479526),(673,491568),(674,131957033328807),(675,1080966175620202552),(677,1040449725516800150),(684,1072090532096617398152890515498),(686,70730646652354481600380956),(687,13282196226605859799080),(688,463919145969901590),(694,747790745615525802462866235440),(695,8855486620552029077654),(696,4612203994514123972650),(697,1117024664621220008),(700,68726725247035),(701,134155586125907),(702,1053945679448522924),(703,8486470663288825004182),(705,3691380761),(706,11437674910282462576655),(709,311),(719,134702188298408),(722,277331515939561726010775109666),(723,124258908258418),(724,16174833742),(725,97863179329587),(730,1139547609016713330),(731,1080994218401956011),(732,9335106464018911912083),(746,9335133469124001595504),(749,950359589014364275),(754,33801217365467661710479232388333880489371964375074),(757,134704335839346),(758,8120623152),(759,134155586912370),(760,134155586650226),(761,134154512908402),(763,8486470661086043594866),(766,68727262249052),(768,940910601039015841514897768526),(769,139102986346675),(770,9150666053128802877545),(771,8389533755),(773,931043344219167655751412285492),(774,7600716163088030679055),(775,139104933027954),(776,136905641074802),(778,58830449360938),(779,1139531664151781490),(780,113809789468807),(782,9335169523759611019379),(783,846820507706404471567714803734),(784,1515580),(785,1139514067938369561),(790,7158178972145177116786),(791,9335106446426457194643),(796,986406529451376754),(804,1121523865061097589),(810,517249969341432039186687935647780430217282),(814,563016481593065532),(815,925752),(821,1080966725309087856),(823,32989308665882),(824,14351864145614343323654),(826,14499438098204019736582),(828,14315123789751604543522),(829,2312442301262406305528384630046738),(830,14942159955973048975366),(831,15089733908562725388294),(832,15089887040847405711394),(833,255045873673483131460744527882),(834,3449143),(835,1121499123834757255),(836,15052993573043099418649),(837,3547451),(838,6899906536318566621334),(840,846779544618819726),(842,75264635300050911911919730),(843,3318031),(844,1360130521396756497),(845,8597218685024632193230),(847,3186971),(848,9335174021861613166706),(850,3514653),(851,193522435817501),(852,8670811988389457387634),(853,14647165183078376472610),(854,14794739135668052885538),(855,487304290122605574901487157185215698616354),(856,3187043),(857,1139547609419415666),(858,1116992773615460380),(862,32988570402854),(863,120409141239978),(864,56628540162062),(865,1139547610761887858),(866,3547439),(869,8670811987839701573747),(870,3383607),(871,56628540211214),(872,131956832059494),(874,3547447),(875,136903694680169),(876,63779392602162),(877,27808651491857247890653213),(878,842273746773524594),(879,68312278770055771986509938),(880,14020088512500852293692),(881,69521352181640139468365958),(882,1139534964968824946),(885,563012083009732650),(886,101167351881842),(888,3547457),(889,3187015),(891,124259646742642),(892,3318091),(893,9150458859502760444038),(894,14942313105852063088706),(895,15052993570294320398402),(896,80273610948709),(898,4612194984015864283195),(900,1035908187906162790),(901,3481935),(903,131955758317654),(905,3187027),(906,487304290122605574901487170697664183762978),(907,1121520566459342962),(908,3383639),(909,3449175),(910,3514711),(912,1135020366264647741),(913,3383643),(914,3416411),(915,3514715),(917,1080944184179867760),(919,563013731203350588),(920,517972787932512298),(921,3514721),(922,702641815480746012),(926,3383655),(928,3449191),(930,120409074057386),(931,1080992565912018987),(935,1049465170840576134),(936,3416427),(938,1139531114798792861),(939,517946396431958042),(940,113262181089338),(941,1040433780785995891),(945,1053922586415644778),(948,3481969),(949,3481963),(950,129205234262155),(951,76473708626048742719709299),(952,9298276030114432434290),(953,3449203),(954,102814606057614),(955,118211594363033),(957,307045703955184262902748741698),(959,15705358563),(961,3221569574),(962,1035946124346056851),(964,68725382774813),(965,136355885326525),(967,113809789468811),(968,6107537434),(970,925756),(971,995415378779332754),(972,32989308600346),(973,3959816221),(974,8121098295),(976,136351656902704),(977,684626314170916880),(979,981868287690743863),(995,684627416971264024),(1001,1053962723153895571),(1007,9003029041347177382002),(1011,968376736504135827),(1028,819735405792378934),(1030,837749804301860922),(1032,6936818045460558168178),(1035,927821796849270862),(1037,14315123807345938333762),(1038,517946946456313882),(1039,981864992377716826),(1041,175925820325917),(1043,481935743771099215),(1045,9335169526510537777267),(1047,2454431560583041301546289728946210),(1048,124259378307186),(1051,968376736503914610),(1058,139100771664029),(1071,1117010367815032890),(1084,139100771729565),(1089,126457998663827),(1096,69520097640877802478682227),(1109,6863013045421294633075),(1113,1666451723256750181),(1114,1396146123604959254),(1118,623997044287575771271648575603),(1120,1121520564580032626),(1126,75263971167721363864731762),(1135,623997044287575753677314777203),(1136,1139547610090455154),(1143,9298276030114096889970),(1156,842274297670066290),(1157,13429788191944845393964),(1158,136355549659256),(1159,131951127035928),(1160,175929981108279),(1161,16107815056),(1162,1117019161626460249),(1163,972895730300936330),(1164,563013732679901276),(1165,1117024659184681049),(1166,3449209),(1169,3383599),(1170,626468389197028833307495841926),(1171,896319142465953906),(1172,11437526324480443850790),(1173,106394770402113085169139856),(1174,8486475169637500305608),(1175,13087727702),(1176,66527433523256),(1177,56524034345510701504708722),(1179,3481959),(1180,8389328925),(1181,118211594215559),(1182,458769),(1183,1139531660124684344),(1184,414381199403401290),(1185,7600743172038122463310),(1186,1360143716006101034),(1187,1035949424760234190),(1188,21475762232),(1189,1080983767806247005),(1190,16175120611),(1191,1080949679992578107),(1192,12483428410),(1193,1360145915297792014),(1194,1099002566443196530),(1195,118209782169742),(1196,1396182408629731366),(1197,1441220604195176496),(1199,109962371203209),(1200,120960977551547),(1201,139104596893867),(1202,270248416456818714),(1203,1121523864993988761),(1204,842274297670320242),(1205,963850593868234838),(1206,9187523502580377649304),(1207,563013731203121200),(1208,131955220676625),(1209,1139547610761625714),(1211,1134987379708313724),(1213,3481903),(1214,32988570370062),(1216,7896026203352466571403),(1218,544999332492312632),(1219,138553096110173),(1220,131953878835258),(1222,84672462856331),(1223,7505070978810781986970028349177906),(1224,1548401),(1226,1117010367546597430),(1227,3416445),(1230,129207382007947),(1231,9335151499467107565724),(1233,120409073827982),(1234,74053569468954403721560179),(1235,1139534962686836850),(1236,7932924192900087103622),(1237,102814740168794),(1238,14430003350),(1239,1139547610493157490),(1240,1139547610493419634),(1241,9335174029561080242357),(1242,113260167569436),(1244,1116994972370288697),(1245,138550948626493),(1246,1035930179346415677),(1247,1121511768487010418),(1248,1135035759427665981),(1250,986406525961592946),(1252,1139531116342124698),(1253,8080637777418975797363),(1254,193522435842136),(1256,21475295249),(1257,986406527370879090),(1260,1035946125621125267),(1261,1035947773277192231),(1262,8670816494190054449266),(1263,1121530461929758904),(1266,981886983817855034),(1267,1049459124130234482),(1268,2028404386284037923462673126735878),(1270,264949393987766173110248816646),(1273,1099006964489412722),(1274,7932942225992777425031),(1275,1360145915297710094),(1276,1117021357562339383),(1277,138552290812028),(1278,13651153631026661179442),(1280,50180425894265383714990096123265630242),(1281,8634062630277010899082),(1282,968374534997622918),(1285,270248416993689626),(1286,968374534997680271),(1287,1117021362931564587),(1288,118210855911559),(1290,1062978718233084019),(1291,1139535512979595432),(1292,120960977617083),(1293,119856431841359),(1294,1396172513092231190),(1295,119860593033306),(1296,9335151504415446753448),(1298,1612345298024710199),(1299,1139547609687883890),(1301,1139534962821079154),(1302,11807033228536776048688),(1304,1974499),(1305,1121520564311597170),(1307,107214867447922),(1308,995409330391179406),(1309,8634112154473641828406),(1310,1950159254032089102),(1311,9335151511563211866284),(1313,8338910223695174844530),(1315,777502515631768498475165507610),(1316,9335174026812368273522),(1318,569518312461471699435135221875),(1320,129205167079563),(1322,9187577558973266985127),(1324,175929981067281),(1325,69520097645399546329890931),(1326,856730678146176996341057290266),(1329,13577348635934797389872),(1331,9150688560678224183411),(1332,6973707030560253460595),(1333,1139531114798727325),(1337,1139547610761617589),(1339,626472923849565622568469332082),(1340,753752),(1342,16107307057),(1343,52174511276858908223245567086685405224),(1344,9335110950026084720754),(1346,127243907139973097386860582),(1347,70729318626414208002080882),(1348,118211594494102),(1350,837770147146031219),(1351,12765628834750780792858),(1352,136351858401432),(1353,120410617782426),(1354,842273747041992818),(1355,1135020366265188440),(1356,986372986695770134),(1357,113813011087505),(1358,9298140883638609731611),(1359,1035928531555762310),(1360,9298001285247925452954),(1361,579422134970316159343226077299),(1362,6936818044912748806259),(1363,76473745587107379573063794),(1364,1103481976277581939),(1366,139104060383445),(1369,60487216347533177735584826015986638892),(1370,58827831918618),(1371,1035911480870232088),(1372,1103503417425625244),(1374,1139539913039519898),(1376,9298280537012527595635),(1377,517964540790104090),(1378,8154384215269987958920),(1379,6899902032168378056819),(1380,175929444237368),(1381,12765664862997775466522),(1383,1135026966689980494),(1384,68725584314442),(1386,175930249510941),(1387,16107815069),(1388,120409141239986),(1389,13356005721448725102666),(1391,1558314196654440474),(1392,8389091376),(1393,981904029939548275),(1394,1135033560404377661),(1395,1139547609419292786),(1396,8486344548204063932530),(1398,1035927979517337616),(1399,102265117949968),(1400,1139513521673158810),(1401,8855274888140710928435),(1402,94909310897845370985340978),(1403,100616656593031),(1404,8389353560),(1405,458800),(1406,9150404799263056519191),(1408,14497112150),(1409,616567892931419408538531381442),(1410,76473745587108477003858034),(1411,118761685926023),(1412,1121530462130856089),(1413,1053945129088532618),(1414,986406525491798130),(1415,1035929081647374514),(1416,1035929081647349928),(1417,107212048482320),(1419,1117024661197946937),(1420,70730241089747271422132338),(1422,91282533493061179851276302),(1423,968354193495605302),(1424,12765664863547799822362),(1426,103367400792108542871592982),(1427,70729761325728686972256298),(1428,1058466873409683661),(1429,517973337956999210),(1430,1121530461929537689),(1433,175929444196377),(1436,1121528812863414441),(1438,1441220608355950647),(1439,70730646787462470421659686),(1440,9335151511563212128460),(1441,108203325485551235583762470),(1442,15089999657227509891106),(1444,124806851911818),(1446,128654404575375),(1447,69521130482871455388450832),(1448,1630362445917470779),(1449,981886983818403975),(1450,119857035821072),(1451,100615380738099),(1452,886435798775119776134854410298),(1453,9150666050928169386062),(1455,1040449725516931207),(1456,126453568815132),(1458,927841588997636144),(1460,111829881547431942942285874),(1461,1810520),(1462,990463861641951598581708652594),(1463,1080990366620844071),(1464,102265118400570),(1465,1548344),(1468,203417369329699),(1469,12618036865563303231567),(1470,359),(1471,74959009283906837427200087),(1473,2312442300355490579888528234397719),(1475,9335174029561348718773),(1479,517972784979566618),(1480,103375480398456633684475911),(1483,972895730301067417),(1485,130305953980587),(1489,13318999609771288756258),(1490,8855473096552094556231),(1492,846820506821127387566534443087),(1493,136349643120727),(1495,136353804386393),(1497,123323420671525002253295682),(1498,118209782366265),(1499,409875948562153501),(1503,8523274022811196940370),(1505,1515568),(1508,101167351947411),(1511,927827290380279867),(1512,4243215057748501389391),(1514,128657021952147),(1515,1053955567737331755),(1516,1666466566462398514),(1517,16107815065),(1521,3959660561),(1522,58827899101210),(1524,1139544862318362829),(1527,1121523315238314134),(1528,136901546647641),(1530,487304290122605574901487157182466651111458),(1533,9298280541962477576307),(1534,175930249535544),(1536,1558295504352813130),(1538,1139547610493149365),(1539,75264192600716640591208649),(1540,1139539913106481325),(1542,505132735110880798464608911496),(1549,1121523313090437255),(1550,981897978934591576),(1551,702645112874147868),(1553,963883580156223566),(1554,463914196288331787),(1556,1558361475721683018),(1557,199018786078797),(1561,175930250043445),(1564,1441288230401441847),(1567,563008781253271600),(1570,8634112156672665083962),(1572,9335174029561080512725),(1573,11142315362309506523184),(1574,1121528814004134022),(1575,1139544861915447469),(1578,76473708738656327737770163),(1582,16107307064),(1593,1053925882802675799),(1594,66497856833793073716871316),(1596,1121530463137489065),(1597,12618090910408166268950),(1598,12618090910408166268998),(1611,131953610326070),(1617,136351656902713),(1619,1116992773280178230),(1620,14020088505352482938909),(1621,131955221250102),(1624,1711543788650594357),(1625,1747451634491203618),(1626,128107534688406),(1627,1639378441600868396),(1628,175925820301337),(1629,1819509228529131554),(1630,120410617757883),(1631,102816485294234),(1633,113262181195834),(1634,131951596527640),(1638,981904030141407378),(1640,842273196279382070),(1643,777502516148493557006649753720),(1650,1135011021960085660),(1651,968376736503939206),(1652,6899906535768877908119),(1653,247724370334785558),(1654,1044952773643403353),(1656,873796744135131270),(1659,8486470663288824971398),(1663,411077715929231053555777610326019267510278),(1667,119311374590104),(1670,4036603679599397980529884507149926254457978914),(1672,563013731270197277),(1673,120406858768467),(1674,118207634554904),(1678,11437499272096421175334),(1679,166033839439910),(1682,13208386729564038815782),(1684,138548129792079),(1686,138552290705532),(1687,113260167823388),(1689,126453501706319),(1692,9298194954321929101383),(1694,101167351849095),(1695,873798944500670602),(1705,100615649910926),(1708,13355924648408021327914),(1710,128103306305670),(1711,103366643605651),(1714,1139543211641249949),(1738,1121521114201645228),(1746,1035941176207327271),(1748,1053944579600334891),(1751,8043483057952845250653),(1753,1117019163639873575),(1758,21475762236),(1769,14942425704639981224002),(1770,175929981108249),(1772,15053106169082238533698),(1774,6863017558368784269427),(1778,50180425894264476946820392258879422498),(1782,413),(1789,432),(1791,491576),(1796,13208332681419566997559),(1801,1116971878398484496),(1805,4125806661722910743014263376384913609589063714),(1808,12987624852546682282001),(1811,9187577548526832779416),(1812,138554572914812),(1813,131955221004312),(1814,1139547609419391129),(1819,9335119933581074186256),(1822,1139543211641364653),(1823,1116992772810154000),(1824,1441288232415395900),(1826,8892091831589153112200),(1828,1135039057962598461),(1830,15052993575241854238749),(1837,206716307021912),(1842,1441290435331063864),(1845,309515236398254127625273671714),(1846,85771571290140),(1848,1135007167763120182),(1857,1612413468081176614),(1859,8634098644228005576842),(1860,13208337187767973437495),(1864,1117005969499996217),(1865,131955221282874),(1866,1139540462795194525),(1867,1080962878159519856),(1870,594245071879327059109264850984),(1873,1080977170065604742),(1874,122407096840672632358789126),(1878,13208386729564038815799),(1879,128656686055530),(1881,1053921481601671184),(1883,1080992565912535083),(1885,76473745533047689356681368),(1889,1116994972370542650),(1893,1135043456009175133),(1894,1135020366264770638),(1898,1135024764043100249),(1907,69521167673662056447795350),(1911,1135035761441079339),(1914,9150553451042148909206),(1915,6493952051612128206984),(1916,138548129792113),(1917,126457193234599),(1919,1080981568514555993),(1921,963872585039945786),(1922,963856092365529116),(1924,8523269561548874596490),(1928,76171219020335035855536300),(1929,1117005966950203407),(1934,15906685155),(1938,109412029908191688335450154),(1943,7158178974346951868550),(1946,1117024663345430617),(1947,1117012562409136157),(1949,968376736571383955)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577436 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2da07bc2b31045 0x2043dd40b78b8a 0x1f7407b87ff02b6 0x3de77f807e8103) (w 0x37b437380410101 0x2dc075808190a2 0x23844d382d6816f 0x2dc06088a8820f)) (q (w 0x2dc07580ce816f 0x20604080391196 0xfd4185830f1d39 0x2d41cd848b091e) (w 0x56c3ff894b14f2 0x2c00288a90132 0x55c01c80410fba 0x20443580ed0256))) (q (q (w 0x2dc0498126816f 0x4ac0ab80410fba 0x2de040886b01da 0x1b1417d82dd0429) (w 0xaac0c78dfb1bfe 0x214412b8f3b0fce 0x3b40ab807d016e 0x2de040886b0256)) (q (w 0x29e448088791295 0x232c12b80c195f2 0x3bfc040886b0072 0x302067c041016e) (w 0x33c25f84470c5a 0x1405b88bb1dfe 0xe4465800b0026 0x106040886b0082)))) (q (q (q (w 0x27b2040c1970219 0x1bc33e40b780de 0x33e037867e8183 0x1bf208dc06f09c5) (w 0x1bc40d412780de 0x52e03786fe8287 0x19d20ddc06f0ce1 0x1bc32a41c180de)) (q (w 0x806037868283a7 0x374a112c06f105d 0x1bc67f423380de 0xa160378dd8849f) (w 0x27a2157c06f0e09 0x1bc72642b780de 0xc3e0378ea485bb 0x1a221a4c06f0ef5))) (q (q (w 0x1bc249437780de 0xe5e0378414872b 0x2eca0f9c06f03e5 0x1bc1b443eb80de) (w 0xdc6037837086d3 0x30a107c06f041d 0x1bc11e40c380de 0x10560378e6a847b)) (q (w 0x1c52037c06f08b5 0x127c553850d0432 0xacc15687dd093a 0x15944b488ed10a2) (w 0xcc41558641037a 0x1cdc39686f10e7a 0x252c0e3846507e2 0x236c17d831f0baa))))) (q (q (q (q (w 0x71e3078625105a 0x24040e38b6b144d 0xa4a0e3caf90952 0x2dbc21ccdfb0daa) (w 0x2144159843b90a2 0x3994307852e88ab 0x8d4286815b0be2 0x24f4147853d0f76)) (q (w 0x32423c835f16de 0x214447682b308aa 0x37ec36a8ded0dce 0xd6222ac4f30e82) (w 0x2c341b6445b826a 0x60416a864486db 0x26c41d78ce508a6 0x13c447f843b02aa))) (q (q (w 0x1f7417d81490566 0x3943a286bf197e 0x3244f38a93111e 0x109c26284cd08b6) (w 0x1cac4e98a9510a2 0x4d61b681350072 0x11521b6c15b0ffd 0x74a1bcc92706f2)) (q (w 0x24042698ad10aee 0x18940e3818b071e 0x14ec2e188f50a5a 0x265c3a08b6f0a7a) (w 0x48c1e484b509e6 0xc1c1b7828711da 0x232c44788db07c6 0x252a0c5c35f026a)))) (q (q (q (w 0x170447a882715ae 0x22a409a88cb0702 0x11e420484230316 0x18c297430788ea) (w 0x165c236859486df 0xe8447a81d303be 0x2b444138997073e 0x189420488db096a)) (q (w 0x71c140890109a6 0xe141b9839306de 0x22a4465872b060e 0x10ac211818b01ba) (w 0x4d423c84750812 0xde45ed87dc860f 0x108c0c58307067a 0x4d423c84750812))) (q (q (w 0x11f4272812c8317 0x14b2183c1350316 0xc1c1f182870b8a 0x232c0c5847d038e) (w 0xd7c741418b826a 0x127411a84710b4e 0x1a143a087dd052a 0x2dbc27982b3162e)) (q (w 0x5406488ed0876 0xf8c14388510316 0x3943ee41c78b8a 0x232c41688db0982) (w 0x21440c580c9026a 0x62c07a81c71152 0x62e1418362826b 0xb420e3c523041d)))))) (q (q (q (q (q (w 0x91455a413f827e 0x14cc00a84ca841f 0x2cf447c4245877a 0xb4647d884f10d2) (w 0x1312122c1310489 0x6ec0a14307884e 0xd8e10e8698867b 0x2344273815b1009)) (q (w 0xdce5be8d2486df 0x96448488110545 0x18cc2ee829086f3 0x2ff43e04291856a) (w 0xe162fc857a8703 0xb8616f804f05c1 0x1ccc1f08d1307e1 0xe3e37386ef0e32))) (q (q (w 0xe4e4d88ae70add 0xffa1d0c5c103cd 0x56c3e387ad090a 0x2efa1d7c81f02b2) (w 0x2c7c29883af1b5e 0x32f440f84130512 0xebe4978343068a 0x1d8a073c0e70f8d)) (q (w 0xe8449981dd075e 0x32f443e43af82de 0xebc2e081e4877b 0x17040c381e4875f) (w 0x68c2b9854c87ff 0x17042de81e50302 0x5bc1a0834b02e6 0x13340a241a3875e)))) (q (q (q (w 0xe940fd810b0cd2 0x205c0f28b0b0e4e 0x1d8c2db85c5096e 0x16f409e82630b82) (w 0xd140b9881f0346 0xe841d7816f069a 0xd0c1a28cbd07fe 0x26aa0d1c3a102de)) (q (w 0x166440b817b04da 0x207a0bdc9770ec6 0x169c1768a0304da 0x1d8c395859902f6) (w 0x17142e085bd102e 0xe841d781a312ee 0x5bc1a28173039a 0x1b040cb858482f7))) (q (q (w 0xbb40d1c4f30d0a 0x24cc2d38809046a 0x5bc1a28173039a 0x1caa136c17b0e12) (w 0x2caa176c5bb043e 0x1d8c017823d847a 0x1c040b1864b05da 0x1c240cb87830512)) (q (w 0x223c1f485a882c7 0xbc28785710b02 0x1c2425c876b0ec6 0x1e0c0b1897705da) (w 0x73414481970d82 0x5bc136817b0e12 0x22f40ae8b7e805f 0x24bc40f8bd108fa))))) (q (q (q (q (w 0x205c1b187ad197a 0xd141a585c30b76 0x58e3848343069e 0x16fc40b83a50779) (w 0x143c2b88581111e 0xd144bb81630ec6 0x12e43b5897b0686 0x39c58041638e12)) (q (w 0xdac266863b059e 0x258c30e81a70cd2 0x61c0c081ff03f6 0x9b4017884102c6) (w 0x39e0e6816f02f6 0x2c94064868d02ad 0x1f465e892f103e 0x87c68f8211031e))) (q (q (w 0x170c2dd88170e56 0xbc42080e703ca 0x12dc25c871d12f6 0x5bc1a18345039a) (w 0xbe0bd870904da 0x13dc44d813d00c5 0x5cc51b85a7046a 0x2522073c80d068a)) (q (w 0x68a0b1cddd0556 0x202412087570216 0x39c6f686e702c6 0x61c0c0872b034e) (w 0x20340f381e10b76 0x1c240b781cd005e 0x11fc1d3402f82f6 0xc4c061854281cf)))) (q (q (q (w 0x58e1b283048187 0xe520bdcaf310a1 0x133449f41878716 0xa0c13c85f28347) (w 0x79e24e8e2c83c3 0x9b60b9817111dd 0xbb623c8ae308f5 0xc164d68a890245)) (q (w 0xa0205ec0bd0869 0x37c2fb434b893a 0x5fe0bf826c81bf 0x34540cb82b30871) (w 0x259c715426d8192 0x16b4361434d8556 0x191c0e2896c869f 0xe1c1ed43a19aba))) (q (q (w 0xe9e26e8285072e 0xebe21480ed08e9 0x6e00d801d0a81 0x13e02780510c29) (w 0x502028c13706fd 0xdfe14089b10ac6 0x16aa1dec3030735 0x382414a83db846a)) (q (w 0x31ec46743ff832e 0x211c5e8884c8847 0x68c53c442b9086 0x10d617f8a008347) (w 0x29e425986511bfd 0xfd40934439858a 0x1c6c14883e088a7 0x1ba148c91d0d0a))))))) (q (q (q (q (q (q (w 0x31f41c382490de6 0x1be25b8a790e3a 0xfdc20f87130285 0x29e438d83cf09b2) (w 0x111c0e5414389e6 0x13cc069871b0397 0xa4421142498856 0xe439542918e36)) (q (w 0xe1e5e88a1a8073 0x107e0b381650429 0x2134424834910a9 0x2bec4fc884e8693) (w 0x101471f44238c2a 0x115627686168857 0x116e1fc82eb1159 0x37ec236c2190ab1))) (q (q (w 0x11c61818ae103aa 0x11ce28a80cf0e75 0x85610a87470425 0x208a249ce5b11c5) (w 0x217c4e642c5858a 0x37ec2368ae08937 0x5e42678126893f 0x148c29285d08953)) (q (w 0x131634083968957 0x1a041bbc37707d5 0x197226cc3f5057a 0x21c43f589bb09c2) (w 0x138e06086ba89bb 0x23fa273c5ed10dd 0xfaa22dc2eb08b6 0x3c9455a4515872e)))) (q (q (q (w 0xa64139810b073e 0x17c2139c40903aa 0x7542ac452d8a1a 0x347c41645338432) (w 0x181c457453f82ca 0x2b84181846c8a9b 0x21ac46d89011d6e 0xc9c464455b9bf6)) (q (w 0x233c04d88ac864f 0x26e000803b0216 0x159e185845302f1 0x15ae26a83010db5) (w 0x15be476879d1099 0x1d843be8ab3087d 0x1dcc17e82ff0d02 0x6ac1b9443f89e6))) (q (q (w 0x37fc57d843f0366 0x75468641ab8a1e 0x1fec3f287f70a1e 0x7dc13343738ffa) (w 0xafc161832d14c6 0x15ce093875e84cf 0x30ac1c58cb70912 0x99c32f438b94f2)) (q (w 0x253400845778f2a 0x1c9c26a83e68af7 0x1df430543e7896e 0x94416345858d02) (w 0x149c292865684a3 0x161e1d28162858f 0x12a22c9c30312f9 0x73e4b28465039e))))) (q (q (q (q (w 0xd2a19ac2270669 0xac419a434b81ba 0xd3c0aa8280866b 0x126624c8c06869f) (w 0x24b2254c17d06fd 0x239a24ac421092a 0x29e423e83970822 0x10466f6878d0dce)) (q (w 0x109c307817d1605 0x5f434d863e8b2b 0x2f3a0bec4270c1e 0x1e5415582fb06b6) (w 0xf1c34d45a18cbe 0x13dc47943c78c8e 0xacc2a7834c8b47 0x5ac4128d1d0a72))) (q (q (w 0x13cc3a0868502ca 0x20a4375883882cb 0x13e22d3c16702d6 0x184459645a9893a) (w 0x16ce4a188ac8b57 0x215a2dbc5f90db1 0x213c4288da90dd6 0x148429c45cb9476)) (q (w 0xff40e945398a46 0x5ae0b584728b9b 0x1a4a239c3f91b49 0x21c20e0c0890382) (w 0xb9224dc8610936 0x1a2c11d85170962 0xc3c10742e59bf6 0xeac17281790402)))) (q (q (q (w 0x28ec59585810b3a 0x12d43a888071092 0x80642681990326 0x2c09883c107dd) (w 0x35c1ff83dc841f 0x382461280d502d6 0x1b542ba819706ca 0x5ae27987411bf6)) (q (w 0xeae4568acf05d5 0x50a1eecec313c9 0xffe1b2814395f2 0x1962258c4e11951) (w 0x1384184893917e2 0x4f2184cded0f1a 0x24e220dc8e10836 0x145e43887eb1d86))) (q (q (w 0xca408685351261 0xca65d28a24821b 0x48a29ac4091751 0xa24297459d8ad2) (w 0x16122e7c5bb0b86 0x1e04113822305fa 0xad46f685ed1bfe 0x31740ad85468447)) (q (w 0x161615a879d044f 0x1eda2eac15b1375 0x56c3e045dd82b6 0x1f442d9810c8bbf) (w 0x12dc38e8dfb0daa 0x190c5ec869a821b 0x5f406e45b38c8e 0xbec513434f869e)))))) (q (q (q (q (q (w 0x35c12745e9899a 0x251414a80d502ce 0x17d616d85f3832e 0x1b3c4a2804b08d1) (w 0x386a234c80b10ce 0x90417f85f3104a 0xcd432f826f08d2 0x37b4373821f0f2a)) (q (w 0x1dcc6fd86d50d8a 0xd6c4cf45f389e6 0x1e5432f82fb0556 0x112c51345f78c1e) (w 0x1e5432f82fb0556 0x149c29085e28bf7 0x1d740b286aa8a43 0x7dc1e8890b08d2))) (q (q (w 0xd342a785d10a4a 0x1b146f687650c96 0x596137821f1bf6 0x148c4698e891141) (w 0x197c0b280730be6 0xa245998795066a 0x37b4373864b0c4a 0x16ca0b2c4f30e82)) (q (w 0x35c0dd41f7893a 0x1f740fb807301aa 0xae461282ab0566 0x22a40bd8d1d052a) (w 0x236c476886b16de 0x1b141448165105a 0x13cc3b98dfb0daa 0xbec2d6897282cb)))) (q (q (q (w 0x23b20bdc7950bf6 0xd3c039817b0652 0x5942318a370a1a 0x1d042ba82890b86) (w 0x138a0b2c5cf09e6 0x59c0f681d9014e 0xa3c149804b0032 0x65c36789451a3a)) (q (w 0xbf40c88e1a8033 0x209412082ff1a3a 0x87c564801910ce 0x12e0cb83228033) (w 0x1e5419a82ad08d1 0x218c4358091043e 0x37ec3628ded0dce 0x1b642a7864882f7))) (q (q (w 0x11d41af84090a76 0x1b5414a80c908f2 0x127427987411bf6 0x65c0ecc0730323) (w 0xaac47985f30fc6 0xa2432f86071666 0x14846f686e70c4a 0x7de12084f30ee6)) (q (w 0xc0c1de890f048d 0x134c08c43239202 0x169405285790962 0x86410d82ad0d3e) (w 0xa541fa8c25103a 0xc0c5708bfd0572 0x20b44768b6f1152 0x14842e181f71202))))) (q (q (q (q (w 0x1e3436286d50ee6 0x37ec27982410dce 0x15d4144817b1bda 0x16a208cc1650b9e) (w 0x1f740b5807301ca 0x181c1de88ed1152 0xa240b285c31c52 0x15d42e7817b0232)) (q (w 0x134c2d285788233 0x86410d82ad07ea 0x2ff441688a91196 0x170c714860715c2) (w 0x37b4373817b0232 0x2be208cc1650aea 0x1e3437384d30722 0xac42fa41659bda))) (q (q (w 0x150c57d894504de 0x5ae6fd86d50d8a 0x6242d5859d0c8d 0x2fec24a812282f7) (w 0x160c3f1412382aa 0x33c28a418995c2 0xca61fa80d501ae 0x4621a6c93d0701)) (q (w 0x120c03741198b76 0xe0606987e080df 0x256a08cc5c10231 0x1bc436a868b090e) (w 0x177c4dd43918606 0x121e0ad87ba88d3 0x22a224ac21f0ba1 0x2dc44dd44b18a9a)))) (q (q (q (w 0xcd4156838c89c7 0x23b21c6c65f0f2a 0xacc3ec40b98172 0x1ab41218b6c8a2b) (w 0x7b400d854d816e 0x36f415682151a3e 0x2440cb85510aaa 0x31145ac886910d6)) (q (w 0xa24405886310ce 0x37ec3628ded0dce 0x46427987730e82 0x65c15581d883db) (w 0x23ac00c87db0be6 0x37b4373828911ea 0x1dcc12085210daa 0x37ec36284f303da))) (q (q (w 0x2ccc47c86250232 0x37b437388f50f3a 0xcb468e40198232 0x9040e181971896) (w 0xc3c74a89da83b3 0x11440bc81950b2e 0x87c32f83351a3e 0x764476856f137a)) (q (w 0x14fc17d82fd05fe 0x640ea8b8f0386 0xa240f682410a42 0x1b146f687650dce) (w 0x13cc3b98dfb0daa 0xfcc42e40198c96 0xd7c1cf83e900fa 0x65c5128adb042a)))))))) (q (q (q (q (q (q (q (w 0x3114434886b10e2 0x1d046fd86c510ce 0x46425a875109e6 0x7dc16841ed8032) (w 0x37b4373828911ea 0x7de0f680190232 0x9040ea81d90b45 0x640f681f706bf)) (q (w 0x666fd86c50daa 0x3a4a0b3c1670a7d 0xc4422841ed8b8a 0x7b400c41f78b32) (w 0x23d410f8a2c83db 0x9a40ac86b48623 0x37b4373821f1292 0x9a614485190602))) (q (q (w 0x23fc2f6815b14f9 0x146418082690ffe 0xe3447a42698512 0x9042908ded0dce) (w 0x1b140b384f30ee6 0x16dc332438d9bf6 0x1242cb81bb015a 0x254c33c8451032a)) (q (w 0x87c19a89491a3e 0x14846f687650dce 0x1b140b384f30ee6 0xbec5c781d51bf6) (w 0x9040e182ff05fa 0x8dc21989c8815b 0x22a41b18486846f 0xc0405687ff0b8a)))) (q (q (q (w 0x18941c681d50386 0x37ec362853104d2 0x46400c864b0482 0x181c47d401983da) (w 0x5640c440ad91ea 0x13dc173868b0986 0x64056824103aa 0x6608c8dfb03da)) (q (w 0x238420d827b170d 0x6408c82890313 0x21ac10f84e683db 0x16ac274899e84d3) (w 0x1f2c1ad8431144e 0x1e542c182ab05f6 0x183c10f885b0cbe 0x9a6435801904d2))) (q (q (w 0x1e3420a81d314f1 0x37b420083fd0562 0x16643ce865f0f2a 0x64134887105cf) (w 0x46443488631016 0x88c47c426990d6 0x88e46b88290c0a 0x15b21adc15d1871)) (q (w 0x643ce8223043e 0x37ec362864b04d2 0x161447f42238232 0xc3c1d642238446) (w 0x144c55a8423009e 0x5e439d81950516 0x1a041fc8d1f08a2 0x238c50782ad05fe))))) (q (q (q (q (w 0x197c3ca8311066a 0x1b140b3821f0f3a 0x37b46fd86e70eca 0x9a400c81190512) (w 0x89a027c2230a62 0x13e144804f162e 0x46402783ed03d9 0x89e1fc85a08447)) (q (w 0x232c361813906fd 0x22a45a88d590b2e 0x1d4411388f51d6e 0x28dc1348223096a) (w 0x1dfc28680190512 0x13e08c804f03da 0x181c47d8c4b11e5 0x37ec3628323043e))) (q (q (w 0x7b608c804f04d2 0x1604024830f02bd 0x654145851309de 0x19e468f86f90d62) (w 0x239c777895302f2 0xbf417f82b111f6 0x181c362875107f2 0x12d42d387950cbe)) (q (w 0x13c13480191bf6 0x87c0f685310232 0x29f41de890e8033 0x6448088f5187e) (w 0x6608c804f04d2 0x65c49440498b7e 0x202c4318867062a 0x34740ad8aec809f)))) (q (q (q (w 0x24f43258289009e 0x37ec36a82b51bfe 0x4ec2f6821b0432 0x2caa027c0190b7a) (w 0x7c16e80b70716 0x29c11c86810aae 0x31143f58b59167e 0x2564405886310d2)) (q (w 0x26f40cb8d1d0526 0x642e481190512 0x37ec36a82b51bfe 0x12d43a884f30e82) (w 0x2de2f6821b0432 0x202c43185670fd5 0x13c2de80b682bf 0x19a2027c0190c96))) (q (q (w 0x1ee43d787b30832 0xa240ad801101ba 0x120c0d140b78232 0x12405b8073032b) (w 0x1d4408c82890efe 0x13c57782fb096a 0x16f415a8dff127a 0x14ac4fb40b78032)) (q (w 0x5a41358cb303db 0x148c0af8327014e 0x2c4204829312b2 0x15ec36f8197150a) (w 0x4643bf89bd0092 0x12dc3938dff09e6 0x8646fd86d50d8a 0x122423e85ed0436)))))) (q (q (q (q (q (w 0x65403981a3091a 0xa2400c82b5016e 0x12600c85bd009e 0xd6a027c21d0351) (w 0x1efc02788030602 0x23e4437856d043a 0x37ec3628ded0dce 0x7b2024c1190092)) (q (w 0x70c659823f0516 0xab46fd86c50a86 0x642de8048809f 0x2d4411a852c8093) (w 0x198c17d85970386 0x115420d40a78cce 0x2de11c83148163 0x2da0afcba30abd))) (q (q (w 0x2bec14781f10436 0x2de6fd86d51bfe 0x6a60e882191289 0x2bec05b830b0d5d) (w 0x172462285e51bfe 0x202c312864b0032 0x1dcc3a0819710c6 0x37ec36281a909e6)) (q (w 0x46443488670092 0x1a5409c8602816f 0x2dc30788e10836 0x12408c82890efe) (w 0x4e62ca8338816f 0x2de00c85bd016d 0x208c0cb8b610f6d 0x37b43738d1d127a)))) (q (q (q (w 0x7b605b8dfb0daa 0x5ac0dd832d05c1 0x64403980d701aa 0xa5441487db0572) (w 0x1b14144819703b2 0x14846fd868b0daa 0xaac27987730482 0x5644de416b8566)) (q (w 0x5ac47587d90386 0x46412081ed0566 0x26ba05bc049016e 0x9ec13c89730ba6) (w 0x1dfc05b88e10836 0x12400c81190512 0x1372024c0190b7a 0x1244378a5915de))) (q (q (w 0x1b9c14482d106be 0x37ec36a86c51bda 0x1aba05bc1190092 0x1b9c1988afb061a) (w 0x64627987411bda 0x64415682b117e9 0x219c43881970352 0x202c4318869188a)) (q (w 0x37ec36280190b92 0x46402484f30e82 0x23ac0b583908323 0x18940c8835f11f6) (w 0x37ec36286d5016e 0x1eaa05bc1190092 0x21bc52c89110baa 0x86c5c1416b8092))))) (q (q (q (q (w 0x2bec1478293061a 0x1b546f686e70662 0x13f443041919bf6 0x190c03985f90022) (w 0x21741f5847d072e 0x1cb43bf82890b7e 0xf2415682b10d02 0x216c15987cb02f6)) (q (w 0x1b140d481910556 0x219c0cb88691bf6 0x2dc405886310e2 0x37b4373816b0032) (w 0x2bba0b5c1190092 0x2c742df885d0106 0xa240b589bb065a 0x21c40cb81910032))) (q (q (w 0x1b140d480b710c6 0x21a443380491bf6 0x26ea0b5c80b0232 0x241c48880810816) (w 0x1b9c6fd86d511e6 0x4403980491bda 0xa2405b81190efe 0x39040ae87e08103)) (q (w 0x2041818b3d077a 0x5ac1448ded0dce 0x296423489108103 0x1246f686e7120e) (w 0x39040ad8cd68377 0x2040dd8303167a 0x1a2c6f686e70512 0x5ac08c80491bf6)))) (q (q (q (w 0xadc15c828e8103 0x22bc61280870a56 0x4403985bf01aa 0x1b5405b877f0512) (w 0x65c47388390032 0x23ec625821b0352 0x1b046fd86c502d6 0x4640248eef11e6)) (q (w 0x312c10e87c106de 0x1b1447d8eef11e6 0x5ac08c80491bf6 0xca41d3841081ab) (w 0x1a040cb83f5184a 0x1cb441488eb114e 0x12dc38e8dfb0daa 0x8643c68303058e))) (q (q (w 0x2ff41568ae10436 0x19620ddcded0dce 0x1a042f885f9074e 0x70c0b48235051a) (w 0x4403985bf0376 0x12dc38e877f0512 0xb1c05b80810032 0x86c10c878d0606)) (q (w 0x3545fe82ad15c2 0x4640248ded0dce 0x594464401182d6 0x2de0b2889e8093) (w 0x1240e18169009e 0xb1c5fe80110b7e 0x6404080d50606 0x4646f6878d0dce))))))) (q (q (q (q (q (q (w 0x4600c85bd02d6 0x173200cc0150725 0x16642698af90802 0x21a4435887110c2) (w 0x13e6f6878d10c6 0x3c41c1815b16a5 0x35630385768103 0x255c54f80bb1121)) (q (w 0x1cc41a4411981ea 0x52c0448489009a 0x166c34b8401080a 0x1254340817912a6) (w 0xbf417f87650d8a 0x37ec2a881990326 0x181c10f87831bda 0x2154426884f0a32))) (q (q (w 0x201c42488511b52 0x170c1f18011107a 0x23d406a88ea809b 0x37b43b288d710d2) (w 0x2266fd86c502ce 0x2a3206ac0630099 0x18640558045054a 0x26244dc404581e2)) (q (w 0x83468f414b8122 0x15cc65b416b8cbe 0x2e45958117028e 0xbfc11a816b11da) (w 0x7541718ab50606 0xbac24983cf0296 0x22402280d90906 0x1e0425b87330b86)))) (q (q (q (w 0x37ec34586c51bda 0x186408584f30e82 0x11606a804d01e2 0x23e455a823502d5) (w 0x11443788ff141e 0x35407886190216 0x1342e18dfb0d8a 0x42c11a8ab4808b)) (q (w 0x3d44ab8117953e 0x45e08b8156828f 0x24e03e80930795 0x28f2044c08911f1) (w 0x28ac16b417981c6 0x1ffc2ad819d02b2 0xc040b582a90546 0x75455a8be5046a))) (q (q (w 0x446fd86c50296 0x42c07880890efe 0x11406a80f10c32 0xfc2022c04d0b86) (w 0x208c26a811303e6 0x1ccc35283010f36 0x1366f686e7096e 0x200a022c5bf0089)) (q (w 0x20d4467818d009a 0x22601d800111c6 0x84206ac21d1479 0x52e50787bf043a) (w 0x18a424a83d103dd 0x1cec3b085110bc6 0x1dcc6f2868105b6 0xb0c37387650d8a))))) (q (q (q (q (w 0x37ec27982fd05fe 0x87c3ca865f1bda 0x1b1417e8434831b 0x87c6fd87950cbe) (w 0x1162e280448327 0x1cda0ddc5590e6d 0x277c2fb41d988da 0x197c307813d0556)) (q (w 0x189442d886b009e 0x3122027c77f008a 0xa6c04641ed9062 0x4f400a83930576) (w 0x9bc0fb408d8066 0x33343cb828083df 0x96c21685b483e3 0x5cc0b885f083e7))) (q (q (w 0x19c019824503e6 0x7b455340678c1e 0x12447d406780ce 0x5ce181849e8093) (w 0x178c20280af0381 0x17e40eb801d0bc2 0x295468f82150a7a 0xf8c4d98ddd031e)) (q (w 0x1dcc3a08dfb0d8a 0x3114271804509e6 0xaac2a185c310d2 0x21ac4338091043e) (w 0x76008880b107a 0x8041cf8221108d 0x1e6c3c186150fd2 0x172c6d4884f043e)))) (q (q (q (w 0x24600888511476 0x1f43b180eb1349 0x295468f821503aa 0x197c1558ddd031e) (w 0x26cc01982450072 0x1146fd86c50122 0x54c08c80d88073 0x8542fc82db00fa)) (q (w 0x37740c78a551a3e 0xcc32f87950556 0x37ec36280911366 0x9c2057c039008a) (w 0xb94155843f03ea 0x18540d581ad079a 0x3adc47a80b91656 0x2bc46d88ed1196))) (q (q (w 0x1d043a881670072 0x37ec27984b50d8a 0x742e180910c4a 0x140a01cc64b008a) (w 0xff44688ed50332 0x1c743038d1f0326 0x2be25b8dfb0d8a 0x232c4808eff15f1)) (q (w 0x11c12288b3015e 0x32407580e30462 0x7540a3811701b2 0x1dcc0b380ad0126) (w 0x446fd84f30d8a 0x742e180910066 0x215a00ec039008a 0x214442782af0312)))))) (q (q (q (q (q (w 0x114008883d1092 0xe62e1877f003a 0x23424e811d02c1 0x3d458f83930f1e) (w 0xcc0088067095a 0x9144064067808a 0x740228033009e 0x125a027c5c30072)) (q (w 0x23440a381591daa 0x181c04a824502b6 0xcc0278231015a 0x442ad87951376) (w 0x1dfc01c8067008a 0xaac376801d0b86 0x19c008855b0cbe 0x742e1877f0072))) (q (q (w 0x3c2404e872a803b 0x1f45e48d528073 0x11632f8a3d0556 0x37ea00ec5c50039) (w 0x11610f80eb008a 0x126200ec5bf0039 0x44655404f8ac6 0x3bfc2b04067803a)) (q (w 0x99a046c0c901c6 0x243436889fd1686 0x1d043ca8ee70812 0x2ed411a84f30ee6) (w 0x87c6f687650956 0x63c6fd86c502ce 0x3d432f82ab054e 0x3a4c1fc8bce8123)))) (q (q (q (w 0x244049cf09023a 0x28f403e89571792 0x197c3ca8dfb0556 0x116449780f5003a) (w 0xbb2048c21f00ce 0x3d477d89b300ba 0x2ec13280930306 0x1f415382a312ae)) (q (w 0x197c3ca8a3d0556 0x3d400e8dfb043e 0x2440338459125e 0x10a402d8b1e80bb) (w 0x2460a08299098e 0x24e00e8bd710b9 0xfe400e8bdb16b5 0x64c0ea818c812b))) (q (q (w 0x217445688151142 0x14c41fc801d0022 0x8dc0fc409d812a 0x38c08e815b19da) (w 0x6f40ce816d0192 0x99452d8ddd0546 0x12c45e789b30976 0x7425b885d10ea)) (q (w 0x1e5417d865f0556 0x24c50040ad81b2 0x2b417f85310b82 0x12ac0b383f910ba) (w 0x1e543b286c504de 0x2746f68dfb0cbe 0x74008805d043e 0x3754487405d80ce))))) (q (q (q (q (w 0x1f450680c6813b 0x37543ee40ad81ea 0x244c0ad815d129e 0x21ac47f8ded0dce) (w 0x2e602e80af803a 0x150c26d82191d39 0xf244a787ff07ee 0x11f40aa812114f2)) (q (w 0x2d465c847905da 0x1f7401889570dce 0x3a444883751bda 0x74454886b111e) (w 0x17402080f51156 0x240205dc0670172 0x28340488a7d0b26 0x4401f895700fa))) (q (q (w 0x31e020886b111e 0x29f45068ef712ad 0x1412074c041042e 0x2edc0438727091e) (w 0x252c085897d053e 0x56c4ab894f0ffe 0x257c0748913141a 0xbb42a281af0fba)) (q (w 0x2fbc39580c71196 0x22ac0c780bb0eb6 0x21ac46d882d01ea 0x17400e88a90082) (w 0x19ba05cc0670172 0x253c0858b7b07b6 0x56c1c1853d1dfe 0x22ac448818f02ba)))) (q (q (q (w 0x2e944b887bb011a 0x22a4020886b11da 0x13cc3a084b70e3a 0x3a7205dc01d01b2) (w 0x86411d84df09b6 0x70c0d8826107ee 0x1ffc2a3815d0a86 0xd8c3dd815b129e)) (q (w 0x22a410788f51d6e 0x1b144358ded0e5a 0x1d6c395801d1bf6 0x10403380b90176) (w 0x34412340c780ba 0x1343ff815b02b2 0x2e405d80c71196 0x20b446d886b1152))) (q (q (w 0x17600e806700ba 0x2ca44dd84cd08c9 0xc1423e81210efe 0x13e41ac8ee7119a) (w 0x24bc07a817d084e 0x19e00e820708b2 0x12c205cc34f0b8d 0x7442e8875044e)) (q (w 0x25604a83f900ba 0x109c1ac8b5f007d 0x24c0c9403f81ea 0x228440a885d0022) (w 0xfe429885c1003a 0x2be0578095812a 0x3adc1d2856b0259 0xfc2e088cb11ea))))))))) (q (q (q (q (q (q (q (q (w 0x22a4435801110a2 0x2b14594403f803a 0xc1410b8a7d004a 0x19c23d8cf7040a) (w 0x25442880f5084e 0x2bc02e82070022 0x744894067803a 0x33dc39381768177)) (q (w 0x255c0898b53053e 0x2ec0ad8a0d0ffe 0x3d402088cb09a6 0x2bc05c89010606) (w 0x174447801110a2 0x2e604a886b003a 0x19c773877f1199 0x7407a80b9084e))) (q (q (w 0x4404a885100ba 0x4c44c64067815e 0x150c06681ea8173 0x32e42b087990cde) (w 0x3bfc085894f016a 0x5741c1815b0fba 0x23443588db00ba 0x4442888a911da)) (q (w 0x25c43dd8dfb0de2 0x25400e806701b2 0x2e40ae80f6818f 0x1eec063872b02b6) (w 0x2346f6872d12e2 0x104476806701b2 0x4404a88511152 0x253c5054067803a)))) (q (q (q (w 0xe0c0ad82ab0216 0x3adc05c872b1e12 0x104435888f0b82 0x19c008809510a2) (w 0x15ac1b6408d8176 0x170447a8eb7074a 0x21ac05d808d1196 0x19c04a801d1152)) (q (w 0x9840f481ba811b 0x2d0460284cd1d2e 0xd4c63c8d070ac6 0x21ac46d860f06fe) (w 0xfc2e08eb701c6 0x17444780af00ce 0x234078872b0262 0x254020801110a2))) (q (q (w 0x142c0ec86a6815f 0x253c3ff80af1202 0x38c77f886b11b6 0xfc04685c11d6e) (w 0x174008885100ce 0xe942b5403f812a 0x56c3ff803f1196 0x170447a8eb71226)) (q (w 0x25443588a900ce 0xf143e8403f803a 0x2c9440b405d915a 0xc44554067903e) (w 0x3d44ec82ed149a 0x8cc65d408d803a 0x2b8461983030dc2 0x2be34082dc812b))))) (q (q (q (q (w 0x127403b8071054d 0x86426c4071859e 0xfa05dcae117fa 0xfd41bb40c78b7a) (w 0x74396892a81a3 0x1e6c15f81f481d3 0x211c11087e91046 0x160408a83cd073e)) (q (w 0x28ec4278da916a2 0xfdc04a88570b76 0x12e4373878d0ed6 0x210c42688551bda) (w 0x4441e88071092 0xfa04ac01d007e 0x2d405d41138b76 0x20d445687e1120e))) (q (q (w 0x55a08bc86f11c6 0xb143ed411986ea 0x68a08ec8690ffa 0xdca096c9b91d86) (w 0xbfc18087c3016a 0x4b455a8be50476 0x56c1c1810b023a 0xfc2e4803b01e2)) (q (w 0x12e43b58ded0dce 0x7d419941318c96 0x32e42c0843f0746 0x283c2878b2b016a) (w 0x22b447887e111f2 0x4c443788e3106a 0x1b9c01f85c90c96 0x7425c876b1bda)))) (q (q (q (w 0x2f9408e413182ba 0xe0c4dd85170216 0x1b9c01d80f102b6 0x57409881171bda) (w 0x37b437384b70e66 0x2f8c3fe4117803a 0x2f8c3f8411d8f72 0x2d5c16f41318f5e)) (q (w 0xd8c3d283011046 0x1b9c08e81d50262 0x37ec34586c51bda 0x3c4c0a5411d803a) (w 0x48408c4131803a 0x140788951023a 0x1b1408b81310076 0x45e04a81131bf6))) (q (q (w 0x16ec01d809b11f1 0x1c9c04680d9007e 0x254040801d096e 0x1f441ec87ae8137) (w 0x4761c38d328233 0x307408e81590231 0x26c08981310906 0x23406c8dfb0d8a)) (q (w 0x16f400e8095022e 0x49c65d4095807e 0x45e0ae83dc8137 0x4663d589b913a1) (w 0x4766f686e70699 0x219c43480830b0d 0x7442e87ab10c2 0x20c10e8178824f)))))) (q (q (q (q (q (w 0x7442e87ab0232 0x4400e825e8233 0x1f5459287d8828f 0x1c740e5414b8fa2) (w 0x7d42a14177896e 0x2d4421f8581079a 0x16ec51d884f1b52 0x1f2405a8cb90176)) (q (w 0x1b9c396876b02b2 0x18942e48ded0972 0x2544248807107a 0x4400e8843007e) (w 0x224205dc03f0b7a 0x12ec01f80f50b7a 0x12142b04179803a 0x5f640b87c70e12))) (q (q (w 0x28c1e7840d0235 0x29e430f83e10806 0x21744508c230f5e 0x37b425b871d0dce) (w 0x2d3a08dc0d9003a 0x56c08d83fb0f46 0x224406480d90276 0x16f40bc801d0976)) (q (w 0x5e605d803f02b2 0x334268824f039d 0x2d465c821d0806 0x1ebc08d889f14f2) (w 0x217440a8c230fa2 0x37b46fd86c50dce 0x13cc3b988b301b2 0x2f443d940cd803a)))) (q (q (q (w 0x35208dc7b70f46 0x334041c11b0106 0x4840468dfb01b2 0x63c0ab81590216) (w 0x3c40ad8a8d06ea 0x12ec0bc80170eb6 0x2ee00e813b0176 0x1782066c1ab0ff9)) (q (w 0x16ec51d884f04e6 0xc242fc856910ae 0x13442386430c8e 0x1b44248807007e) (w 0x13cc3b984b90ed6 0x1fa41808dff0556 0x4404a883d0176 0x1fc4026889e80db))) (q (q (w 0x35600e885d102a 0x190c588827f14b5 0xfba09dc03f1672 0x26920bcc4cb1106) (w 0x31142f341898316 0xaac15182350cde 0x6245f489bb1bfe 0x11e420484bd02aa)) (q (w 0x255c018893b0216 0x27641ba88911156 0x1b405d803f01ea 0x7404a84f30ee6) (w 0xf3411d81f48313 0x143c5a881c30e62 0x2f3c45380930f36 0x217440a88a50fe2))))) (q (q (q (q (w 0x62e00e84b90ed6 0xe7c57d82090e61 0x13246ee81790556 0x63c2a78a8d180a) (w 0x21a41b28b3f0a6e 0x12e449b8867188a 0x38c75d417981b2 0x6361538ddd14d2)) (q (w 0x208c3fb80cd0ff5 0x12e43b58ded0dce 0x21446b833c819b 0x58c2a08417087a) (w 0x1a020c9c36516f6 0x70c10d82190476 0x1fec47582dd0a86 0x2e440c988d3137a))) (q (q (w 0xf3c1fb8501073e 0x1c743858a79099a 0x12e449b8175096e 0x6340c7847d01b2) (w 0x5e406682ab0276 0x1724325818b02ea 0x44c25c89370c4a 0x22ba0bcc0d9007e)) (q (w 0x23ca0c5c7f11272 0x15843ec852109b2 0xa8406480e3046a 0x15020c6c2ab054e) (w 0x64e47988fb1a72 0x6663fd83650ab9 0x6340c781931272 0x4ec23e818b02ea)))) (q (q (q (w 0x37fc10d82190556 0x3640bc89bb0a86 0x24dc6f6872d0312 0x7427987730972) (w 0x25405d806d0226 0x11f4064817682f3 0x62600e813b054e 0xb3c0668f0313c9)) (q (w 0x189401f85c90556 0x1dcc45980d502ea 0x36425c893709e6 0xa8c11a8af4819b) (w 0x5dc0cc80c90602 0x62423e818f13ca 0x746fd868b0276 0x3341d48dfe8277))) (q (q (w 0x36406a813b0556 0x44c0bc808d1166 0x25405d84f30ee6 0x1b601f85bd00da) (w 0x86c10c82bf015d 0xc043cd8dff14f2 0x15c4ca83f7011b 0x744218849100e)) (q (w 0x20f40a387e910aa 0x211a02bc06d0022 0x2124403883d009a 0x51c3f480570022) (w 0x2dec699404d8022 0x12dc38e805d02b6 0x10245d780d9003a 0x1b427689c9060e))))))) (q (q (q (q (q (q (w 0xd6202bc12102b2 0xaac69e409581ea 0x16c3ac811d02fe 0x324263815702b6) (w 0x36453c8a99099a 0x12ec0368121012a 0x1b404a8baf003a 0x15c026812102b2)) (q (w 0x2a440db8c0c80af 0x1ddc16b81610766 0x11ec10281e1004a 0x109c4e28ee719ee) (w 0x7402680f509f2 0x4c204ac05700da 0x3642418baf02ba 0xc04299879a815f))) (q (q (w 0x4469781191d5e 0x1b9c6fd806d003a 0x23460f40bb9bda 0x124c09681a3011b) (w 0x29fa066cded0f02 0x208c05a879b0602 0x21bc3f08a0f1006 0x1740ba83f7019a)) (q (w 0x29e426680bb02ba 0x36400880af0926 0x1b146f687810dce 0x12e449b8dfb0d16) (w 0x15c04a803f0b76 0x176036804d003a 0xfdc0ba808d1d95 0x26e40c5849314f2)))) (q (q (q (w 0x7427f815d175e 0x37b43c0872d01b2 0x26ec6ff84b9126e 0x15e04a805700ba) (w 0x198c05389d11c6d 0xa9c15485eb0556 0x1c57b819d1dea 0x4c408c86e50076)) (q (w 0x16ec30b8d651462 0x37b4373803f0b92 0x12e43b58dfb0d8a 0x74036805701ba) (w 0x1760ad804d01ea 0x37b4046c15901d1 0x17602b805d02b6 0x2560408089022d))) (q (q (w 0x1ac01d8b531421 0x11f423a84790812 0x1c9c00e8095183a 0x15c02e80f5096e) (w 0x6742cf405d809a 0x49c6b283d3014e 0x20426682ab1d5e 0xec17581950006)) (q (w 0x12e43b58ded0e5a 0x28c452185bb01b2 0x15c00e803f0976 0x1ae02e806d009a) (w 0x21bc09880810111 0x15c01f85bb00d6 0x1ae0268dfb0d8a 0x126c04480810119))))) (q (q (q (q (w 0x37b4396805700d6 0x4c2035c05d009a 0x25460e85bb0906 0x1b1402b803f00d6) (w 0x36400e804d1bf6 0x291a026c0c700ba 0x215a02bc9bb153a 0x36a451881730162)) (q (w 0x44424883d0b76 0x17601f806d009a 0x23844b9827b0835 0x185442b85970a1a) (w 0x1b40268165164e 0x210c42783a5107a 0xfc2035c011003a 0x1aa040c3310bd2))) (q (q (w 0x17442381131b52 0x11b43cd405d8022 0x44c6d483011bf6 0x1fa4424883d00da) (w 0x3b9a02ec01100ba 0x1ae07a8427119a 0x219c53c8d1316f5 0x36400e885d1e06)) (q (w 0x29da044c4b70e3a 0x28cc2768443059a 0x22bc0498172811b 0x2242dd80111142) (w 0x1ac0908159011a 0xfc518801d0b7a 0x24e036804d00ba 0x28c1638eb302e5)))) (q (q (q (w 0x440ad8d290606 0x37b43c686e70b76 0x4840ac808d0112 0x28c400e85bd00d6) (w 0x1b4026805d007e 0xb3c044408d8126 0x4f427484bd0896 0x16f4518806b160a)) (q (w 0x1b4026805d007e 0x1312044c08d003a 0xfd40d882191962 0x37fc2a184e11272) (w 0x1fac04489bb10e2 0x364405886310ba 0x742de8a3100d6 0x1746f6878d0dce))) (q (q (w 0x234026803f00da 0x208c7828a788113 0x13a422582ab059e 0x28c40358b05099a) (w 0x37b4373801d0b7a 0x13401f806d00ba 0x1562035c089011a 0x16ec00888e71dde)) (q (w 0x1ff2049c03f00da 0xb1c0b981d50612 0x150c15582190126 0x22403589bb1bfe) (w 0x37b46fd878d011a 0x13403685bb0022 0x2dc457406b807e 0x23600e8cc28113)))))) (q (q (q (q (q (w 0xd8c3d981650f81 0x56c024808903aa 0x1b1403585bb0272 0x1b400e803f1bf6) (w 0x7c409e4089809a 0x25600e89fa8127 0x1e3418182c702e5 0x1240ea80951bda)) (q (w 0x1dfc04680890126 0x13403585bb0022 0x7425d806d007e 0x22601f85bd00ba) (w 0x21c46ff833709f9 0x1ac026886113ca 0x3c0a046c0891376 0x11f409c860f1612))) (q (q (w 0x22403589e5011a 0x7401f804d00ba 0x1bdc553408d80da 0x4e430782ef1462) (w 0x1b42dd824b003a 0x17602e803f009a 0x15c02482c708e1 0x1a2c046805d1376)) (q (w 0x2246f68dfb0f1a 0xfc03685bb0022 0x5f2024c06b009a 0x36400e80c901c6) (w 0x240078013140a 0x7602480111082 0x222c44d81d509ed 0x2a7c2dd813d046a)))) (q (q (q (w 0xec00e88971122 0x216c1a28347007e 0x12442080130012 0x4601f85bd0022) (w 0x2e6c62a401d85b2 0x101c3aa84ed1392 0xfe0088129063e 0x42024c24d0021)) (q (w 0x954008404d84a6 0x17618c801080af 0x42035c3170021 0x77c008406d83ba) (w 0x23631680108113 0x4204ac1370021 0x4bc00840a38266 0x2be1748010814f))) (q (q (w 0x42058c11f0021 0xbc400840b78256 0x31e17a80108177 0x42066c2f70021) (w 0xc7c00840d585e6 0x3a617c801081b3 0x42089c2590021 0x95c008411784ba)) (q (w 0x4760ed80108233 0x4208fc31d0021 0x26ac00841218636 0x4a63548010824f) (w 0x42095c6dd0021 0x3024008412d97aa 0x4c66688010825f 0x42099c9a30021))))) (q (q (q (q (w 0x230400841378d42 0x51e1db80108277 0x420b2c6bf0021 0x29cc00841738eea) (w 0x5f6535801082f3 0x420bfc32f0021 0x2554008418999ce 0x6364b480108317)) (q (w 0x420c9c9bf0021 0x27cc008419993ba 0x6ae4e580108347 0x420d6c7850021) (w 0x24940084125824a 0x6c65508010835f 0x420ddc66b0021 0x2a1c00841bd9616))) (q (q (w 0x70e3f380108383 0x420e5c3d50021 0x294400841cf954a 0x76650c801083ab) (w 0x420edc3b10021 0x27d400841dd92c2 0x7a6317801083bf 0x420f5c3bf0021)) (q (w 0x15f400841ed908a 0x7ce3e9801083e3 0x420facd5f0021 0x1b2c00840a98152) (w 0x7e63b6801083ef 0x42100ccbd0021 0x285c0084205850e 0x83634380108413)))) (q (q (q (w 0x42107c36b0021 0x1a44008405f80be 0x88e22b8010842b 0x42113c8110021) (w 0x21e40084231958e 0x8de56c80108467 0x4211dc5b90021 0x2884008423f924e)) (q (w 0x92e57480108483 0x42126ce3d0021 0x8c008406580ca 0x93e41b80108047) (w 0x42129ca810021 0x4fc00842558e8a 0x95e1eb8010827f 0x4212ccf2f0021))) (q (q (w 0x33a4008402d805a 0x9761da801084b7 0x4212fcaf10021 0x4d4008426584ea) (w 0x99e1bc8010826b 0x19ea008c0510021 0x740c84051803a 0x88427682c0803b)) (q (w 0x30c3ff40d981b2 0x64641688db1202 0x886426857110ad 0x213442381151085) (w 0x9ae27289b484d3 0x2f623a8c490179 0x213c1fe859903a5 0x6520e9c84910a2)))))))) (q (q (q (q (q (q (w 0x17f2137c8cf056a 0x2b0a138c5270a4a 0x3a440ca427389aa 0x13545474275915a) (w 0x22c444e87f304f3 0x9cc3f8427b9172 0x3640be4273913e 0x926242824881b3)) (q (w 0x52a033c0670e11 0x36bc590414b8492 0x29c058810b024e 0x3840a5427f816e) (w 0x2d543ea42878192 0x4841ae428d87f6 0x25aa035c1db00d6 0x884428412184fe))) (q (q (w 0x9a44274221909e 0xbec0e680c684d3 0x1c841cd87d08533 0x2b2c1d284d68537) (w 0xbec06a429f9586 0x3c4033822c8543 0xab414740678192 0xb4c03b42398472)) (q (w 0x6cc0e8815e80ef 0x1e0a0afc6cf0d82 0x25ec10841b3832e 0xa9603e82118972) (w 0x153211ec23d0a81 0x82c2f68afb036a 0x1d0475687730036 0x8e411e81d109e6)))) (q (q (q (w 0x6e6fd86d5032e 0xa4c121801f0181 0x32ec0af82b512b2 0x8e400d8213043e) (w 0x75c6fd86d50d8a 0x1d047568389047a 0x6e0cb854109e6 0x7e1e080891429)) (q (w 0x83a01fc03f02f9 0x2852060c2cd033e 0x1b409785af0786 0x1984063412f805a) (w 0x2244ce8095003e 0x1b6036825e803f 0x3bc096854b0385 0x1e543b281ee8113))) (q (q (w 0x2564538ded0cbe 0xcc202ec05d170d 0x86410d84d9168a 0x1b9c39680d181a2) (w 0x132c03080e881df 0x125446d415f9406 0x2b020bec5230a4a 0x83c62681a70306)) (q (w 0x91412c81bc834f 0x5bc0fa816a836b 0x1e5417d80bb039a 0x2734483416b84b2) (w 0xd8460041c3919e 0x83a0cdc3670336 0x5bc11841d1859e 0x9740aa83af02df))))) (q (q (q (q (w 0x7720aac0a300e6 0x50411881af00c2 0x50605181f304ba 0x75e40b83f90375) (w 0x176c23a847d04d5 0x3520f7c14719e2 0x7bc00582631322 0xe6a0f7c5c100ba)) (q (w 0x1f7442882630542 0xe740f7420b8082 0x13c0a0805d0416 0x75a0f7c5c10a3a) (w 0x53c05b82ed06fa 0x13c0a081ef014e 0x13e2e0851d00e6 0x8ec551825d035d))) (q (q (w 0xdf417641418146 0x5043878089140a 0x170406081eb045a 0x2240ae804e8113) (w 0x2af400f8154809f 0x1e54020401f8146 0x15fc05f80d505f6 0xe740b7408981da)) (q (w 0x1f1a044c1f70112 0x29c09881bb1666 0x9ac03f40bf816e 0x2fc07980bd08fa) (w 0x37ec37884b70e66 0x171c00f808902ba 0x7e0ad804f00e6 0xb431d811f189d)))) (q (q (q (w 0x62409981df017a 0x6b407a8a0d12ae 0x13c00f85c70e1e 0x98c0a3401f82b6) (w 0x582027c003000a 0x17040f481af1836 0x244a03fc0c103d6 0x22c4c0401f803e)) (q (w 0x2f60d7808982ba 0x84417d81cd039d 0x55c03e821f0f2a 0x2c020814719e2) (w 0x1f0a027c04f017a 0x1e9c6118c7304f2 0x3dc32f826b1666 0x42c051810302ba))) (q (q (w 0x1c9c22c815b009e 0x37ec37884b70e66 0xe0a05fc913009f 0x7a40a381af00be) (w 0xaac4a480f6829f 0x2dc13f8f091836 0x11640ad8141029e 0x50606081eb0b82)) (q (w 0x17c0e682a502ad 0x170403f814703da 0x3c2203fc0c103d6 0x29f403f80b71786) (w 0x2fc06081eb0282 0x37ec39387330de2 0x7c2e0805d096e 0x2fe23986bc80ff)))))) (q (w 0x7d412a82fb039a 0x3520a0c21f19e2 0x25f203dc25500f6 0x87c0e782fb08e6) (w 0x1ec2ed82010b22 0x1f403d804d043e 0x10410f814102ae 0x1360fb807f02de)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1117019163707261062),(3,98967590600839),(6,98967590600843),(8,1139531114530275467),(10,14161666199),(12,5132066196407472388682942389018738),(13,307043890308155386281377325090),(14,309519467896805132216826118178),(15,76473745650151175943512150),(17,117661637206151),(19,1080990366621106215),(22,136901479989383),(23,94018043199622),(25,136903090692231),(26,8633846421756474114184),(28,72544072446438747118059654),(29,126456119214201),(30,4381532852081048213366829793575056),(31,1139547059865108637),(32,16107331696),(33,495229214649005789277230039174),(34,12282126449),(36,12282405043),(37,57181517660215),(38,344407132413718733422633820449952807043187),(39,42041703724421046104909222374227730519),(40,282280554353289553171869614098),(41,774704908217745549),(43,12148170866),(46,1139547611030438069),(47,136901480046743),(49,1117024664419754118),(50,1017933376915955826),(51,6937153602761000611713826629435507),(52,76473745632143375913828466),(53,986392234525261981),(54,139103992914074),(55,36574249253901629412532302),(56,75264524637600318206714006),(57,14362787926),(58,139104395567159),(59,1121528812796190873),(63,76473745650164920644812915),(64,106397279181842144060702776),(65,71949130765864582598275051670595100751),(68,963870386151366795),(70,873796743262683250),(72,5131991912448221989517862055755830),(73,76473745587107379572523122),(74,4746593916334036046374605462831138),(77,30226244885683270161145890),(78,11806997150807396057148),(81,1794203),(83,1269899),(84,16174719090),(85,8043748803868984664179),(86,15975961349952822722703),(87,12685041819),(88,1286299),(89,954879131560116373),(90,335897),(91,1269907),(92,120406590759051),(93,12617924778),(94,5132029050346947681050371894157446),(95,69520835506116804496195626),(96,136904701305001),(97,563004931284639770),(99,12617859226),(102,103366039781530),(103,1841990940500246534),(104,871606506334613305687082811417),(106,12617924762),(108,139102919442589),(109,15975961332358690554000),(110,995415378846400626),(111,8486470661086244921458),(115,16617195866965004757603847772827697158),(116,11946770586),(119,124523971556728629117599769),(123,106394327545145124940087408),(126,106394770402106484542537815),(127,8486430115494854262826),(129,7018293144695921571928420030791706),(131,76472896852210410891444338),(134,5030547658945445563152518718357559),(136,309521281802300121994276339746),(137,12282388594),(138,109412029908202684592807978),(139,12013690994),(140,12282388627),(141,569518310136902703725421387792),(142,11611234443),(143,16980091053),(144,856720401538556749283756916851),(145,41875732783972779513228910411382276211),(146,126456119345299),(147,10402971738),(148,1058446528081911922),(149,100616455241842),(150,15705202835),(151,5132066194895872347253293532110963),(152,100065961099318),(153,14698070158),(154,131955824672880),(155,1139547610090496114),(156,76473745654659724179161202),(157,136904365744242),(158,1139547610090717298),(159,986391684769210502),(161,37783138171014314575126598),(162,1558296054712582170),(163,1139539360531824778),(165,6937153602761000607210774677086230),(166,70728875868536988339617907),(169,70730646931578211273465906),(175,8634062630277011095706),(177,463918595677175822),(178,14698381482),(179,20268843043),(181,11142707219462855114865),(182,873790146729820294),(183,58639617559786961476042867),(184,873796743799586950),(185,10268860558),(186,1612415116274950179),(187,69521278336062065973321750),(188,139104932954293),(189,75264524520495183090098290),(190,24698028133),(191,100617327837352),(194,76473745654661923538010226),(195,36271464338121268625244184),(197,134155586691186),(198,101167352037490),(200,1135039057962598426),(201,136903292002418),(202,139096341798968),(204,1058449278807416946),(205,470967413014440845771327252779559565803530),(209,134156123267186),(210,9187537010630480781426),(211,623997044324469241824934936691),(212,1360145918250639405),(213,986405975736017011),(214,126458267099283),(215,76473192040634791274561670),(216,1135006074090520730),(217,56628540211242),(218,70730241053711879279689862),(219,100617193595030),(221,131951798304880),(222,128654807089290),(224,8633950009495437492338),(225,12987642871351694262360),(227,4132543599405718667321),(228,1558296054712647754),(229,846778446986428531),(231,846776797584769139),(232,136901479940249),(233,517269079306234507152666870127609204244534),(234,15772041355),(236,14765744338),(237,986388935117963421),(238,14765744330),(239,968375087236604039),(240,115461137539186),(241,8634062632473752592499),(242,128654404575370),(243,1139547609352282265),(244,1139539360867369107),(245,139100503212171),(246,16979935389),(248,128655478374572),(249,128657558978707),(251,1058445978326098035),(252,15772123275),(254,1117005969499824145),(256,14698561738),(257,1139547609687761010),(258,12281856078),(259,9187514494833447780466),(260,139103456174248),(261,72542264602453186282676336),(262,136901479964807),(263,136901547188390),(264,3221569550),(266,103364428980366),(272,623994323983120690773282439210),(273,100615649935474),(274,299613227610234533879222730786),(275,846777345394131058),(279,16107610289),(280,819748601005752435),(281,16980000925),(283,14698381490),(286,307043890308155386277619089442),(287,109413688991858),(288,1139544861378838696),(290,14698537099),(291,16107307068),(292,69521278336098901424791577),(293,1035929081647120498),(294,139104395952301),(295,118209782046834),(296,824258247879999602),(297,1139539910623338610),(298,14698299562),(299,65289927183382875387060362),(300,873798945037435014),(301,824252201505603735),(304,12987588809460038893660),(305,819754100241612915),(306,9334876754598251790471),(307,103366442541170),(308,7342811701981568587536459180195882),(309,8855419053359519113304),(310,968356942274420791),(311,9335169513857428938807),(312,8389435484),(313,65894057930180427984257050),(314,9335169507266533187662),(316,12765628834200219263002),(317,856725237389674905754703413274),(319,12766128768946921168983),(320,1139547609688113266),(322,1837537374155546696),(323,6937153602761000607210226263679063),(326,119852807872536),(328,1042420474522404676952757035030),(331,284756435575738609517805649926),(332,10335264811),(333,9298086840444960489527),(335,7018337715371194147915092969775130),(338,9596960810),(371,37783138229571555963625506),(373,193522167414871),(374,8043748798918967836787),(386,968390482211733654),(387,990912328974418034),(400,103916131229862),(402,623992510040907897224212086940),(413,623994323392716794026003202126),(415,511804786755282129721090455014657052999714),(421,76473745551076932749303922),(426,76473745654644879362752685),(427,16107675792),(433,166031557738513),(436,2332742054721878788405404268511246),(440,1837523629656104985),(445,1121496924475826326),(448,9150269673679834505239),(449,84672462856327),(450,124252666609747),(455,11843796068308227907606),(458,297135835857889432578000748568),(460,702640715096104976),(461,4026982425),(464,9187451426292628529286),(469,106394770402113085168607310),(473,136354006147224),(476,50583642456090),(477,8043748803866770071667),(483,616566985831226327944771764408),(499,409870998746382351),(503,8080637785666051260531),(504,23623073880),(511,37783138184531710594179151),(526,282280555386464868729455443995),(527,20267163662),(530,120410819158130),(531,120410953375858),(533,1116992772810612793),(535,8855256894081488846898),(539,9335173996571838972018),(540,68727597629465),(541,8855473083357954768918),(545,76473745587108476802629746),(547,517963990832963606),(548,121510397894811),(550,9150580474289180573846),(551,175930249977885),(553,1824012830304231496),(557,12987624852554332733527),(559,9335043393282626437235),(560,1558295504352788506),(561,9335174026812032729202),(563,30790016974870),(567,118211392782471),(571,76473561187221736735260878),(586,202317723697256),(593,819735406262214710),(594,626472924144713527747822157938),(596,76473745609625927532691570),(599,1117024661197946928),(601,66528238829624),(602,416),(603,428),(604,424),(605,113261979869331),(607,8855256894083166822423),(608,30226503153601753919987734),(632,66526627987481),(633,420),(639,106394770402106484743864407),(643,4243233078744013463607),(650,1035911484024496183),(652,136355549462588),(653,963870386017198219),(655,1117024662809133134),(660,1117024662809133169),(663,1117024664419942582),(666,846820507891173687014948790351),(668,196819494412326),(688,463919145969901590),(703,8486470663288825004182),(705,3691380761),(709,311),(725,1121513417552896114),(750,126454374121488),(757,134704335839346),(759,134155586912370),(763,76473745551075282676236401),(768,940910601039015841514897768526),(774,7600716163088030679055),(775,139104933027954),(780,113809789468807),(784,1515580),(785,1139514067938369561),(796,986406529451376754),(815,925752),(834,3449143),(857,1139547609419415666),(858,1116992773615460380),(862,32988570402854),(865,1139547610761887858),(866,3547439),(870,3383607),(874,3547447),(875,136903694680169),(876,63779392602162),(881,69521352181640139468365958),(882,1139534964968824946),(888,3547457),(893,9150458859502760444038),(896,80273610948709),(900,1035908187906162790),(907,1121520566459342962),(908,3383639),(910,3514711),(912,1135020366264647741),(913,3383643),(914,3416411),(915,3514715),(917,1080944184179867760),(919,563013731203350588),(921,3514721),(922,702641815480746012),(928,3449191),(935,1049465170840576134),(936,3416427),(945,1053922586415644778),(948,3481969),(951,76473708626048742719709299),(952,9298276030114432434290),(953,3449203),(955,118211594363033),(959,15705358563),(961,3221569574),(964,68725382774813),(965,136355885326525),(967,113809789468811),(968,6107537434),(970,925756),(971,995415378779332754),(974,8121098295),(976,136351656902704),(979,981868287690743863),(1007,9003029041347177382002),(1035,927821796849270862),(1043,481935743771099215),(1045,9335169526510537777267),(1113,1666451723256750181),(1114,1396146123604959254),(1135,623997044287575753677314777203),(1136,1139547610090455154),(1161,16107815056),(1162,1117019161626460249),(1163,972895730300936330),(1164,563013732679901276),(1165,1117024659184681049),(1169,3383599),(1173,106394770402113085169139856),(1176,66527433523256),(1182,458769),(1183,1139531660124684344),(1184,414381199403401290),(1187,1035949424760234190),(1188,21475762232),(1189,1080983767806247005),(1195,118209782169742),(1199,109962371203209),(1201,139104596893867),(1205,963850593868234838),(1206,9187523502580377649304),(1207,563013731203121200),(1211,1134987379708313724),(1213,3481903),(1218,544999332492312632),(1219,138553096110173),(1223,7505070978810781986970028349177906),(1224,1548401),(1227,3416445),(1231,9335151499467107565724),(1236,7932924192900087103622),(1239,1139547610493157490),(1240,1139547610493419634),(1248,1135035759427665981),(1254,193522435842136),(1257,986406527370879090),(1260,1035946125621125267),(1261,1035947773277192231),(1281,8634062630277010899082),(1282,968374534997622918),(1294,1396172513092231190),(1295,119860593033306),(1304,1974499),(1308,995409330391179406),(1310,1950159254032089102),(1311,9335151511563211866284),(1316,9335174026812368273522),(1318,569518312461471699435135221875),(1326,856730678146176996341057290266),(1331,9150688560678224183411),(1340,753752),(1342,16107307057),(1351,12765628834750780792858),(1352,136351858401432),(1353,120410617782426),(1355,1135020366265188440),(1356,986372986695770134),(1357,113813011087505),(1359,1035928531555762310),(1361,579422134970316159343226077299),(1364,1103481976277581939),(1366,139104060383445),(1371,1035911480870232088),(1372,1103503417425625244),(1377,517964540790104090),(1384,68725584314442),(1386,175930249510941),(1391,1558314196654440474),(1394,1135033560404377661),(1395,1139547609419292786),(1405,458800),(1406,9150404799263056519191),(1409,616567892931419408538531381442),(1411,118761685926023),(1415,1035929081647374514),(1417,107212048482320),(1419,1117024661197946937),(1420,70730241089747271422132338),(1423,968354193495605302),(1433,175929444196377),(1436,1121528812863414441),(1440,9335151511563212128460),(1442,15089999657227509891106),(1444,124806851911818),(1446,128654404575375),(1458,927841588997636144),(1460,111829881547431942942285874),(1463,1080990366620844071),(1465,1548344),(1468,203417369329699),(1483,972895730301067417),(1485,130305953980587),(1492,846820506821127387566534443087),(1493,136349643120727),(1495,136353804386393),(1498,118209782366265),(1505,1515568),(1512,4243215057748501389391),(1517,16107815065),(1550,981897978934591576),(1553,963883580156223566),(1556,1558361475721683018),(1582,16107307064),(1594,66497856833793073716871316),(1597,12618090910408166268950),(1598,12618090910408166268998),(1611,131953610326070),(1617,136351656902713),(1619,1116992773280178230),(1621,131955221250102),(1626,128107534688406),(1629,1819509228529131554),(1634,131951596527640),(1653,247724370334785558),(1667,119311374590104),(1672,563013731270197277),(1679,166033839439910),(1686,138552290705532),(1694,101167351849095),(1695,873798944500670602),(1738,1121521114201645228),(1746,1035941176207327271),(1751,8043483057952845250653),(1753,1117019163639873575),(1758,21475762236),(1782,413),(1789,432),(1791,491576),(1801,1116971878398484496),(1808,12987624852546682282001),(1811,9187577548526832779416),(1823,1116992772810154000),(1824,1441288232415395900),(1826,8892091831589153112200),(1828,1135039057962598461),(1842,1441290435331063864),(1846,85771571290140),(1848,1135007167763120182),(1859,8634098644228005576842),(1860,13208337187767973437495),(1873,1080977170065604742),(1879,128656686055530),(1885,76473745533047689356681368),(1894,1135020366264770638),(1916,138548129792113),(1919,1080981568514555993),(1928,76171219020335035855536300),(1934,15906685155),(1946,1117024663345430617),(1947,1117012562409136157)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577436 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0xcc203dc21f017d 0x214477f82b3071e 0x35417d807b0fba 0x7345cd817904c6) (w 0x57411883ef0192 0x116402680050706 0xe0a026c07f003e 0x12dc38e816f050e)) (q (w 0x8540e682a480f7 0x50617d80bf818e 0x1ec020821f1b7a 0x7dc0268dfb0de2) (w 0x13a026c07f003e 0x1f0a027c01f00ba 0x36944ed824907ce 0x37ec3628d1f0422))) (q (q (w 0x3aec0e7407b843e 0xbec155807b039a 0x57407b8dbd0cbe 0x12dc6fd87330de2) (w 0x13c026810b0146 0x1fc00f845902b6 0x5ac395404d9226 0x22c02f8156809f)) (q (w 0x104027407b83aa 0x13e6fd86c502d6 0x1ec02780f10705 0x1ee03f804d0b8e) (w 0x12dc393812f04fd 0x7e2097c0a70146 0x13e2e3804f06ae 0x1ec027806d0059)))) (q (q (q (w 0x1fc02685c7025e 0x113c39a401f803e 0x3312026c9770e56 0x3994655829b0566) (w 0x7c0ae8dfb0de2 0x534118404f82b6 0x13c489406d837a 0x87c0a08794809f)) (q (w 0xfe4390407b8082 0x42c05881910f2a 0x2b410f804080ff 0x255c03e80f5147a) (w 0x347c07b40ad9bf6 0x18419083ef031e 0x3a406a81b1039a 0x22c0ab815d00be))) (q (q (w 0x4740bf412f82b6 0xccc17d80c701aa 0x12dc399812f14fa 0x2b46fd86c50de2) (w 0x13c00f80c10072 0xa8c1558e648073 0x30608c80eb0976 0x36e078838301b5)) (q (w 0x37ec37880c10072 0x237a01cc04f003e 0xaac02f820f161e 0x56c0458e6502ae) (w 0x1bc40608ea31226 0x7c02780391bf6 0xe60278dfb01b6 0xe2027c3831225))))) (q (q (q (q (w 0x171400fc01f00fe 0x3943ca820a8073 0x1fe00f878f00ba 0xbec03f80bd048d) (w 0x6bc02e826301aa 0x1f0a03fc01f0b86 0xacc3f187dd089e 0x9c3c140c19cca)) (q (w 0x884060815b14fa 0x1e3c0fb81cd01ca 0x37ec378816f0462 0xbc0b880cc81b7) (w 0xe406d801e805f 0x22402640db80fe 0x1b5c025404d82b6 0x2b944e0850f192e))) (q (q (w 0x7dc28d810102b2 0xbec155802f0f1e 0x1bc4026824718ba 0x7c03f80db1bf6) (w 0x98a025c07b0072 0x1362e181bd00ba 0x145203dc5c30441 0x56c53e8c5d0366)) (q (w 0x8c40e6807b0182 0x3840268dfb0de2 0x12c00180050c32 0xe5201cc01f0072) (w 0x2b0c53c840f0b06 0xee43c8821f0802 0x49c0dd87011b5e 0x2c4053810b0262)))) (q (q (q (w 0xeea025c0a3016e 0x9451c404d81e6 0x73c0ff8669006a 0x3dc3ca82fb03e2) (w 0x25c05880a702ba 0x17413180a3009a 0x325a03dc0b70b86 0x17e43c181530516)) (q (w 0x7c40e78963039a 0x29f41238c5d05f6 0x98c25b873300f6 0x2dc2e1805d0b8a) (w 0x1894025804d00e6 0x1ee00f80390146 0x1e5446883130fe9 0x1ec4c381911586))) (q (q (w 0x42c00f804d00e6 0xe402580a30162 0x17140d640398c4a 0xcc07a878f140a) (w 0x3544c880f68097 0x1ccc071805f0466 0x6d40d784b70f1e 0x12c01985c303d2)) (q (w 0x6d2026c01f0072 0x734066407b8b86 0x1e3c0c7829d1a3e 0xbec155802f041e) (w 0xcc3ca865f008a 0x3bfa022cdfb0d8a 0x232c3c789cd01c6 0x114020872b1202)))))) (q (q (q (q (q (w 0x1ec02584b70e66 0xe400f804d0066 0x2814561896a808b 0x2c405b81271b5e) (w 0x11408580a70146 0x7e00f80390066 0xcfc019c15d1235 0xfdc57d8a7d0432)) (q (w 0x14c42948b1711fe 0x37b43c0852f0a3e 0x7c6fd86c502ce 0x57404c81728073) (w 0x197c21d40458016 0x3240728ca30b8a 0x87c05f404b8f1e 0x12c017c02f0082))) (q (q (w 0xe400f851905f6 0x87c0a085188097 0x136122816f0082 0x38fc3ce8f371c41) (w 0x2bec64b86b5162e 0x22428d8a7d02b2 0x12dc39980730f1e 0x13428c82fb005e)) (q (w 0xbe01c801f0096 0xbec4658235046d 0x111c28c865f085e 0x3840398bab1946) (w 0xbc30c846f0192 0x10aa017c01f0072 0x87c32f87a102ba 0x31740198a788073)))) (q (q (q (w 0x2c401c8b171296 0xbe00f802f0146 0x1b1417d813f02d5 0xce0178dfb0f2a) (w 0x1bc417d809d048d 0x23fc3958dfb027e 0xbc00f80330082 0x227c037889c8067)) (q (w 0x18c29883f9115a 0x2b46f6876502fa 0xe6019802f003e 0xf9423080a50335) (w 0x104c63d8c7d099e 0x2b445d8f3508b6 0x11c38e87270e66 0x20b439588cb096e))) (q (q (w 0xe402088a911b6 0xce017801f0066 0xcc00f85c500c5 0x18640274033805e) (w 0xce017803301e2 0x2eba01ccbc303bd 0x87c01c826b17b6 0xbc05380b70df6)) (q (w 0x7c01980a30162 0x232c4a582968073 0xe445488db105a 0x5c05880a30216) (w 0xcc05380b70df6 0x8a00bc01f005e 0x2dc37d80170156 0xbc01980a70146))))) (q (q (q (q (w 0x175c4b64017803e 0x48a00fc09f0456 0x8e2de80d909d6 0xe84011801f02c1) (w 0x7740ab846b01ca 0x15402c83ef0996 0x5c118816f00c2 0x1c241368a4c803f)) (q (w 0x1f62017c5bd163e 0x234c41288c70982 0x369445a87d08067 0xacc08a87da8073) (w 0xcc0cb82930f4e 0x37ec36a82690072 0x8c2019c4b50ea2 0x7dc0198041839a))) (q (q (w 0x16f452680c901ca 0xbe00f8017005e 0x1ebc3db85070f71 0x11e13480ff043a) (w 0x7dc04485bd0082 0x1cc25a875102de 0x7e00b801f005e 0x16f42bf85bb0259)) (q (w 0x16ec0f9402f81da 0x722020c017003e 0x2f4420984d301ce 0x1f543f180d707ee) (w 0x1f143e487d10fb2 0x1c9c38e82490296 0x141c3ed404b896e 0x924026c7c90fb2)))) (q (q (q (w 0x1cc2798773131e 0x8d40a3804a809f 0x22cc2dd85bd009e 0x1cc02084f30ee6) (w 0x2c0508045005e 0x2452005c017003e 0x32453c8ca7143a 0x328c2de8dfb0daa)) (q (w 0x7740ab84cd01ca 0x5bc030805907de 0x5ba00fc0170462 0x16f400b404183ee) (w 0x32407280328097 0x5bc0e6805902ae 0x2c00f80410462 0xfec70940338096))) (q (q (w 0x56427f8c1d04ea 0x164044815701f2 0x12dc399823102de 0xcc039800b003e) (w 0x92402687d08017 0x1cc02585bb03e6 0x2c0228017005e 0x7e2dd80168017)) (q (w 0x2c002800300da 0xbe07e892a8017 0x6dc3308cb50bb1 0x3d44ab86e30122) (w 0x22fa019c5bd0512 0x2ebc01dc03b1532 0x95406480e300be 0xcc0d581e302ae))))))) (q (q (q (q (q (q (w 0x6bc09f8011023e 0x34f2008c5bd03e6 0x55c12b8161020a 0xc07883831546) (w 0x2c00b80d90022 0x61a008c01f03e6 0x2a5c29384410c56 0xf2407d86d91bfe)) (q (w 0x52411a84fb02c2 0x95417d84090842 0x16409f84cb03ba 0x255c58f80b900b6) (w 0x7cc144845901ea 0x2ebc2de803a8067 0x95406480e300be 0xfbc0d5806102ae))) (q (q (w 0xce0f980331546 0x8c0358c7503b5 0x3c42011c20d005a 0xb5c5488cb5036e) (w 0x2cc01183b3094e 0x12469e810502c2 0x6f40ab82570842 0x3c41c18a031546)) (q (w 0x7cc00880330006 0x4600f800b002e 0x22da011c0f51499 0x73440c88b9047a) (w 0x22cc064825b02ee 0xce0c784f30ee6 0x22c02c81ed1839 0x11f4107803302ae)))) (q (q (q (w 0x7ac3258b39059a 0x6bc01180010b7a 0x1ec2011c5bd03d2 0xfec3db87b316d2) (w 0x13cc3b9898f1d5e 0x55c11a802b05da 0xc0788383037a 0x8e0f485bd0046)) (q (w 0xce07a85bd1499 0x5c01985bd0359 0x3a2019c00b0022 0x17c033800d023a) (w 0x3625b871d01d6 0x263c041893d0f61 0x55c11a82590116 0x1dcc0068a9f059e))) (q (q (w 0xb241668dfb09e6 0x8c2de81a70556 0x5c005801f0022 0x16f4000400d8066) (w 0x600b800b001a 0x8743d7811b0f61 0x83c0e882ab15f6 0x261c1b4400d8b7a)) (q (w 0x56444e88b1116e 0x1ccc495802f1d5e 0x37ec362841f096e 0x16f427987731166) (w 0xac01482ed001a 0x3c41c1815700fa 0x440118001000a 0x600b800b003e))))) (q (q (q (q (w 0x600085bf002d 0x1c9c2dd8a8f0ec5 0x49c40b8daf096e 0x2dc05880a70216) (w 0x30c3fa40058146 0xa440ca83808017 0x1cc2798baf1946 0x13345618a1e801b)) (q (w 0x390417d81f108be 0x1bc403a800d02ba 0x1c9c03981031bf6 0x143c00d400d896e) (w 0x1f5c3ed87d90f8a 0x117c4a3899e8023 0xe6c17d81f11552 0x6e32580750022))) (q (q (w 0x1fa44238279109d 0x79c00340239086 0x6e03a801b00ee 0x188c11a8db3051d) (w 0x446ff82fb03e2 0x192c6fd86d51946 0x60c13e803c8023 0x7c40e781cb0ede)) (q (w 0x390460e82fb08fa 0x1bc4058801102ba 0x79407980a31bf6 0x2dc00d8075014e) (w 0x12dc3938023000a 0x4608580a30162 0x1dcc5bc83b90015 0x2c1a00dc27109e6)))) (q (q (q (w 0x29e423e801b0812 0x14008898714ba 0x28c05884b70e4e 0x114c65d40058216) (w 0x1bc46ff8333055a 0x2b0c46340119bf6 0x117c2a784cd1d12 0xbec0f881cb0c8e)) (q (w 0x11f4240847f0022 0x5d4026815d183a 0x13cc3a082730492 0x22cc011800d00ea) (w 0x11c0e684f30ee6 0x9cc124804d02ba 0x1c9c25a875100e6 0xa7c005400d896e))) (q (q (w 0x5d4006898714ba 0x1403988b304e6 0x13cc39387410ee6 0x5c00f804b096e) (w 0x28c05b80b10216 0xd5401640058002 0x199c3bb844c8017 0x2bc0ef8a670ede)) (q (w 0xbb401882a90092 0xa240538b1f0146 0x582006c0f5016e 0xb4038800b0452) (w 0x77c0588017001a 0xbb401882a9015e 0xa240538b1f0146 0x1fd2005c0f5016e)))))) (q (q (q (q (q (w 0x270452e8a8f15aa 0x37fc39386f10e42 0x2c4c384b71bf6 0x42c58f81df0556) (w 0x28c05b80b1014e 0x7c00282890002 0x29c090400b8096 0xa32006c0a3016e)) (q (w 0x9ec5618273090a 0x12dc399872707e2 0x23c01b8e448023 0x1e400dc509183a) (w 0xb40f282651056 0x442668987049a 0x2c25b8727001a 0x42c00b8005003e))) (q (q (w 0x405180b1014e 0x1f02000c0170b7e 0x1649e8dff0732 0x1124066400b8556) (w 0x199402b81930b12 0x2b9c140820905aa 0x36231860f0d66 0x4646980d111e5)) (q (w 0x21243e480d110ad 0xa4c36680ee802f 0xfe409a401f99d6 0x389c12084428053) (w 0x12a2015c60f094a 0x3bc2c1402d8002 0x4014402f9bda 0x36545a4824a8063)))) (q (q (q (w 0x75412981370b82 0x88a019c0010226 0x44c05182551a7e 0xc45b240378002) (w 0xee0008135043e 0x28c26581a504a9 0x2ab436181ed09ea 0x163478e858f1a0e)) (q (w 0x365248463001a 0x2dbc48082b3003d 0x1f7446d882d097e 0x7e03983f910a2) (w 0x22a4069838f1665 0x7c3e888431846 0x3403980a30b82 0x232a00fc0010076))) (q (q (w 0x20b425f803d8982 0xfe442887dd11b6 0x104611833a8083 0xec039800d003e) (w 0x1704297400d8002 0x23c0e0400d801a 0x6fc04f81510116 0x159448989af038a)) (q (w 0x80c5a0843707be 0x174016806901ba 0x180200fc0010c1e 0x265c489815b1d9a) (w 0x1f444218b330dd2 0x4d4006801f0062 0x5240b2401f8002 0x2c645498061064a))))) (q (q (q (q (w 0x28c2138639060e 0x3400f85c6805b 0x1ccc32f8260803f 0x2d0419884cd0dde) (w 0x2b9c51f8d0705f6 0xac15582d50302 0x7c000860f00ba 0x254457401f801a)) (q (w 0xc610f83f9102a 0x236c416802f1201 0xbe45488510fba 0xbc01885310b8d) (w 0x360068625003e 0x12fc01e80a31531 0x21443ee88db105a 0x1cc5d7865f1152))) (q (q (w 0x360068ca30076 0x14200fc5dd15c9 0xa3c06581690a72 0x86400f81970526) (w 0x160c49e80b50736 0x37ec36a80010566 0x107200fc4f30e82 0x27345688adf07ee)) (q (w 0x1f6c3ea83f5074a 0x1c9c00f87d70fc6 0x46f684b70e5a 0x30a4581402f88b2) (w 0x1b9c23e85f90e46 0x134c56a87891a22 0xf2404d896e8063 0x123c32183c70bf2)))) (q (q (q (w 0x1cba01dc47d0916 0xaf401d8941070a 0x1fa418980310556 0x134c1fd87a902b6) (w 0x1f2442b8847074a 0xbc4038849109e 0x16f4103802d1462 0xb600085bb0272)) (q (w 0xb43e8801f1085 0xb600085bd0272 0x1c64378872d0101 0x2b9c23e8ba90e3e) (w 0x4f415582d50812 0x42015c0730056 0x1584373872d02d2 0xacc6f6858308ce))) (q (q (w 0x72008c48501a6 0xfd40d4847f038e 0x1b143a081430a76 0x37ec2798365032e) (w 0x1f143f187db0fb2 0x4600080110fae 0x213442b848507fd 0xac00888490f92)) (q (w 0x1cc0548a310b92 0x42de802d0b76 0x162c01c401d801a 0x743e8884301a6) (w 0x342de802d00e6 0x5944e98b18803b 0x16f4006402b8146 0x119c0648304805b)))))))) (q (q (q (q (q (q (w 0x7c42d882350bd6 0x1d437286690cce 0x7c3e840318002 0x3743bf8031005e) (w 0x46ff82fb0056 0x5c248893e803f 0x201c42187c910aa 0x1cb43738afb003e)) (q (w 0xbec01580dd1bda 0xb400085bb1bfe 0x5e00e8ca3001a 0x23ca00fc5bb0019) (w 0x194413b8175044a 0x8641d583cf088a 0x2bec259893105d6 0x37b439681c31bfe))) (q (q (w 0x792016c4f30e82 0xbec0b281610112 0x28c01f80751bfe 0x746518017003e) (w 0x434456402f801a 0x16f40178011114a 0x1cc651800d0b92 0x4600b801f003a)) (q (w 0x133438c853508ed 0x261427886e70bf2 0x8401a402f8662 0x128c04480bd0266) (w 0xbc17d816502c2 0x16f421c8857007e 0x4442187c910aa 0x328c00680a303e6)))) (q (q (q (w 0x7c00e8baf00e6 0x65457e4011802e 0xbec0f8823508ce 0xb2010c0751bfe) (w 0xb2010c0210b7a 0x8442a85bd032a 0x1cc5d7801f0022 0x3400e8ca3002e)) (q (w 0x197c25f843a801b 0x432f81348023 0x76310818c802f 0x7e00081eb033e) (w 0xd440c1822f0085 0x1dfc00f84fb0656 0x5240b08ab90316 0xbec0af81dd084a))) (q (q (w 0x7ec0308b4d00aa 0x95411b80030252 0x3408980a3006e 0x73468f40038002) (w 0x67437382651246 0x26a40958949031e 0x3d45da89d9026a 0x4129811303aa)) (q (w 0x1e5c336401f8b82 0x82414181e10b12 0x4940ce82d704ca 0x2d24031812b0546) (w 0xcc2e0801f00ca 0x3408981d504a6 0x41a00fc0030002 0xa8c05b8e870372))))) (q (q (q (q (w 0x93c07a81bd0256 0x86000800d0226 0x197c6f6872d01ed 0x99c0cf8208805b) (w 0x1dfc01682ab031a 0x8cc00f802100ca 0xc000800d0226 0x40148204803f)) (q (w 0x1ccc1fc80f68053 0x2c41558e650dde 0x81408982230546 0xc00f80290002) (w 0x152400e401f801a 0x2d2417d81d50efe 0x19400f80f1044e 0x400681130052))) (q (q (w 0x1e2c26340038006 0xdc12a823700c2 0x62c03281370146 0x16ec2de80210efe) (w 0x76000800d0226 0x62c3b8863b122d 0x2dc0b68e87047e 0x3d40de812b0546)) (q (w 0x7e0008113049e 0x27c0c782170d79 0x6c41a8832112be 0x7740a484fb02c2) (w 0x2d3402a82fb084a 0x57c0e681fb00c2 0x28c01b8255046e 0x742dd80010226)))) (q (q (q (w 0x192010c00d0006 0x16ec00f80211462 0x40068003003a 0x3600880728007) (w 0xa00ec5c50005 0x18640d7401f8b86 0x17da010c0a3048a 0x8404981350e2e)) (q (w 0x183c09e81a3002a 0x8600085bf0efe 0xa61598ab70529 0x215c427891910a1) (w 0x37ec00886d50052 0x17bc0ec85f9099a 0x8d403980c9002a 0x7040de846f0c32))) (q (q (w 0xf8c10280a3048a 0x8400085bf0efe 0x46001801d003e 0x29f412382990f05) (w 0x304058815b004e 0x42df83e3040a 0xc0108ded0dce 0x74a00ac01d003e)) (q (w 0x2d147388553050a 0x2d42cc8111092a 0x211c42b884f10a2 0x59c00a87c9109a) (w 0x1d943c686c502fa 0xf8c1028ded1bf6 0x4400085bf0c4a 0x7c001801d0042)))))) (q (q (q (q (q (w 0x328c00b800c8023 0xf8c102801d0022 0xc2df80010006 0x12842b489b08007) (w 0xc000813d030a 0x127400c834a801b 0x238409e81170126 0x36ca008c0030002)) (q (w 0x1a142338295056a 0x38430c401589e6 0x1e541898ef8802f 0x91400b81c08033) (w 0x17145ed8002802f 0x40518016803b 0x16f400e40178006 0xc2e18bda803b))) (q (q (w 0x171c00b8010803f 0x4600e801f0efe 0xa00bc15d0005 0x1014257402182b2) (w 0x5c53e8c5d1c7e 0xb9c40240118022 0x44e08c970032 0x12e43b4817d048e)) (q (w 0x25ec0b380211c92 0x7c00884b9048e 0x340494011802e 0x38fc002400d8002) (w 0x7e2dd80108033 0x4e430781a30019 0x943a7400d8002 0x31400586470212)))) (q (q (q (w 0x127410380df08f2 0x5c00180e502b2 0x1dfc00680010276 0x2e008801f003a) (w 0x17ac321847d152d 0x9605181b11526 0x196439083131cd9 0x16ac4c387df0bf2)) (q (w 0xaac4cb817b004a 0x4ec0018005096a 0x340058d2d0002 0x74008801f0efe) (w 0x2e0018159002e 0x7c42d885eb0609 0x267c06e824d0cd2 0x1bc472082fb0056))) (q (q (w 0x407286e51bf6 0x7c3bf80170006 0x84008801d0016 0xcb40ca87be801b) (w 0x12e44bd80ff06c6 0x966fd86f11c82 0x9bc00d845d104d 0x1c0298eaf183a)) (q (w 0x8c0468075002a 0x42c053823500ae 0x7340b280c70176 0x1bc472082fb004a) (w 0x9d425a8dfb0e4a 0x4010800d00e6 0x2c00f80170022 0x7f400c400d803a))))) (q (q (q (q (w 0x340018159000a 0x442df80170016 0x1dfc5b98198800b 0x6840828b9700ca) (w 0xb2c37d8007047e 0x29c05180b70556 0x88c151837b04a2 0x1408980e30256)) (q (w 0x24000c0030002 0x161a280008007 0x2003c3410001 0x4c0004009801e) (w 0x361a180008017 0x2007c80f0001 0xfe439540119102 0x4001800b10ea))) (q (q (w 0x107453c40138012 0x36bc1b48827028a 0x1c9c2de815b110e 0xfec58983f507ee) (w 0x80443e83a5096e 0x21d400985bb1116 0xc004800f0022 0x3400280010016)) (q (w 0x58c2de8886802b 0x80443e83a5002a 0x4c2dd888b10ea 0x4e0068001000a) (w 0xdc41f3810f019d 0x5740ad87cf0fde 0x3c100887d10ea 0x3400280010022)))) (q (w 0x4c3068085010e 0x2c001800910ea 0x1c54d80058002 0x16fc4474007801a) (w 0x140038b13080a 0x30002 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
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
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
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
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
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
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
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
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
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
  intro h23 h31 h32 h40 h48 h55 h59 h61 h79 h80 h95 h111 h112 h123 h125 h128
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u87 := (R u23 Z1129 23)
  have u96 := (R u32 Z1606 32)
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u64 := (R u63 (R u48 (R u32 Z3274 32) 48) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577436 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3958,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1113 82),(R u48 (R u40 Z2028 40) 48),Z2971⟩,⟨⟨(R u23 Z306 23),Z4089,(R u23 Z306 23),(R u23 Z306 23)⟩,(R u82 Z1325 82),(R u48 Z2228 48),Z3328⟩,⟨⟨(R u80 Z598 80),Z4164,(R u80 Z598 80),(R u80 Z598 80)⟩,(R u32 Z1503 32),(R u63 (R u48 Z2390 48) 63),Z3642⟩,⟨(R u82 Z906 82),Z1795,(R (R Z2726 u55 55) u61 61),Z3858⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4002,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u23 Z1192 23),Z2091,Z3016⟩,⟨⟨Z406,Z4106,Z406,Z406⟩,(R (R Z1389 u95 95) u123 123),Z2269,Z3446⟩,⟨(R u79 Z648 79),Z1545,(R u34 (R u18 Z2551 18) 34),Z3726⟩,⟨Z963,Z1854,Z2767,Z3886⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4037,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1248,(R u34 Z2131 34),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z455,Z4123,Z455,Z455⟩,(R u32 Z1411 32),Z2320,Z3539⟩,⟨(R u80 Z698 80),(R u98 (R u65 Z1689 65) 98),Z2623,Z3787⟩,⟨(R u82 Z1008 82),Z1898,(R u127 (R u119 Z2843 119) 127),Z3917⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4055,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1283,(R Z2191 u59 59),Z3223⟩,⟨⟨(R u79 Z543 79),Z4148,(R u79 Z543 79),(R u79 Z543 79)⟩,(R (R Z1470 u31 31) u61 61),(R u48 Z2345 48),Z3596⟩,⟨(R (R (R u80 Z829 80) u96 96) u112 112),Z1751,Z2678,Z3817⟩,⟨(R Z1070 u87 87),(R Z1955 u104 104),(R (R Z2933 u59 59) u61 61),Z3938⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3984,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u23 Z1130 23),Z2064,Z2989⟩,⟨⟨(R Z322 u15 15),Z4093,(R Z322 u15 15),(R Z322 u15 15)⟩,Z1341,(R u48 Z2235 48),Z3337⟩,⟨Z615,Z1510,(R u48 (R u40 Z2446 40) 48),Z3668⟩,⟨(R u82 Z912 82),(R u34 Z1802 34),Z2733,Z3866⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4007,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1224,Z2103,Z3086⟩,⟨⟨(R u1 Z421 1),Z4110,(R u1 Z421 1),(R u1 Z421 1)⟩,(R (R Z1393 u95 95) u123 123),Z2276,Z3488⟩,⟨Z654,(R Z1550 u96 96),(R u98 (R u82 Z2577 82) 98),Z3745⟩,⟨Z970,Z1868,Z2779,Z3901⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4042,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1259,(R u98 Z2148 98),(R Z3123 u128 128)⟩,⟨⟨Z512,Z4128,Z512,Z512⟩,Z1424,(R Z2327 u125 125),Z3559⟩,⟨(R u80 Z713 80),(R u34 (R Z1729 u2 2) 34),(R u119 Z2633 119),Z3794⟩,⟨(R u82 Z1012 82),Z1905,Z2859,Z3923⟩⟩,⟨⟨⟨Z275,Z4060,Z275,Z275⟩,(R u18 Z1290 18),Z2198,(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z548,Z4152,Z548,Z548⟩,Z1479,Z2363,Z3615⟩,⟨(R u18 (R u1 Z838 1) 18),Z1765,Z2690,Z3829⟩,⟨Z1076,Z1971,Z2946,Z3944⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3991,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R (R u23 Z1153 23) u31 31) u55 55),Z2074,Z2994⟩,⟨⟨Z333,Z4097,Z333,Z333⟩,(R (R Z1364 u31 31) u59 59),(R u48 Z2242 48),Z3382⟩,⟨Z626,(R u32 Z1515 32),Z2511,Z3690⟩,⟨(R u23 Z922 23),(R u98 Z1827 98),(R u119 Z2742 119),Z3875⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4011,(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R Z1232 u87 87) u96 96),Z2112,(R (R Z3093 u59 59) u64 64)⟩,⟨⟨(R u65 Z440 65),Z4114,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u32 Z1399 32),Z2294,Z3495⟩,⟨(R u79 Z659 79),(R (R u32 (R (R Z1629 u16 16) u31 31) 32) u64 64),Z2594,Z3760⟩,⟨(R u18 Z981 18),Z1880,Z2793,Z3907⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4046,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1265,(R u98 Z2158 98),Z3196⟩,⟨⟨Z521,Z4132,Z521,Z521⟩,Z1436,(R u48 Z2331 48),Z3575⟩,⟨(R u80 (R u79 Z752 79) 80),(R u98 Z1735 98),Z2652,Z3803⟩,⟨(R u23 Z1027 23),(R u40 (R u34 Z1917 34) 40),(R (R Z2881 u55 55) u64 64),Z3928⟩⟩,⟨⟨⟨Z289,Z4064,Z289,Z289⟩,(R u18 Z1302 18),(R (R Z2217 u111 111) u123 123),Z3317⟩,⟨⟨(R u79 Z555 79),Z4156,(R u79 Z555 79),(R u79 Z555 79)⟩,(R (R Z1495 u95 95) u125 125),Z2375,Z3619⟩,⟨(R u82 (R u65 Z864 65) 82),Z1779,Z2697,Z3835⟩,⟨(R u18 Z1087 18),(R u119 Z2003 119),(R (R Z2960 u123 123) u125 125),Z3949⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3995,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u32 (R u23 Z1184 23) 32),Z2083,Z3003⟩,⟨⟨(R Z349 u87 87),Z4101,(R Z349 u87 87),(R Z349 u87 87)⟩,Z1370,Z2257,Z3422⟩,⟨(R Z640 u15 15),Z1533,Z2537,Z3716⟩,⟨(R u23 Z936 23),(R u98 Z1840 98),Z2755,Z3882⟩⟩,⟨⟨⟨Z176,Z4015,Z176,Z176⟩,Z1239,Z2117,Z3112⟩,⟨⟨(R u65 Z447 65),Z4119,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1403,(R Z2302 u61 61),Z3517⟩,⟨Z669,(R u34 (R u1 Z1663 1) 34),(R (R Z2616 u55 55) u59 59),Z3765⟩,⟨(R u82 Z998 82),Z1887,Z2804,Z3913⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4051,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1274,Z2170,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨(R Z534 u15 15),Z4144,(R Z534 u15 15),(R Z534 u15 15)⟩,Z1447,(R u48 Z2341 48),Z3591⟩,⟨(R u80 (R u79 Z804 79) 80),(R u98 Z1740 98),Z2656,Z3809⟩,⟨Z1048,(R u98 Z1938 98),(R (R Z2911 u104 104) u128 128),Z3934⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4082,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u82 Z1316 82),(R (R Z2221 u111 111) u123 123),Z3323⟩,⟨⟨Z562,Z4160,Z562,Z562⟩,(R (R Z1499 u95 95) u125 125),(R Z2379 u112 112),Z3635⟩,⟨(R u18 (R Z900 u2 2) 18),Z1790,Z2707,Z3847⟩,⟨(R u82 Z1103 82),(R u48 (R u40 Z2019 40) 48),Z2965,Z3954⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3959,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1120 82),(R u48 (R u40 Z2029 40) 48),Z2972⟩,⟨⟨(R u23 Z310 23),Z4090,(R u23 Z310 23),(R u23 Z310 23)⟩,(R u82 Z1329 82),(R u48 Z2229 48),Z3331⟩,⟨⟨(R u80 Z604 80),Z4165,(R u80 Z604 80),(R u80 Z604 80)⟩,(R u32 Z1504 32),(R u63 Z2394 63),Z3644⟩,⟨(R u82 Z907 82),Z1796,(R u119 Z2727 119),Z3859⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4003,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u32 Z1197 32),Z2093,Z3017⟩,⟨⟨(R u1 Z414 1),Z4107,(R u1 Z414 1),(R u1 Z414 1)⟩,(R (R Z1390 u95 95) u123 123),(R Z2270 u112 112),Z3447⟩,⟨Z651,Z1546,(R u34 (R u18 Z2557 18) 34),Z3733⟩,⟨(R Z964 u87 87),Z1855,Z2768,Z3895⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4038,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1251,(R u34 Z2132 34),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨(R Z509 u66 66),Z4125,(R Z509 u66 66),(R Z509 u66 66)⟩,(R u32 Z1412 32),(R (R Z2323 u111 111) u125 125),Z3540⟩,⟨(R u80 Z701 80),(R u98 (R u65 Z1692 65) 98),(R u119 Z2626 119),Z3789⟩,⟨(R u82 Z1009 82),Z1900,(R u127 (R u119 Z2846 119) 127),Z3918⟩⟩,⟨⟨⟨Z244,Z4057,Z244,Z244⟩,Z1285,(R Z2193 u59 59),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨(R u79 Z544 79),Z4149,(R u79 Z544 79),(R u79 Z544 79)⟩,(R (R Z1471 u31 31) u61 61),Z2354,Z3602⟩,⟨Z830,Z1754,Z2681,Z3823⟩,⟨(R Z1071 u87 87),Z1958,(R (R Z2934 u59 59) u61 61),Z3939⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3985,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u23 Z1132 23),Z2065,Z2990⟩,⟨⟨(R u79 Z328 79),Z4094,(R u79 Z328 79),(R u79 Z328 79)⟩,Z1343,(R u48 Z2236 48),Z3339⟩,⟨Z618,(R u32 Z1512 32),(R (R u48 (R Z2458 u16 16) 48) u64 64),Z3684⟩,⟨(R u82 Z914 82),(R u40 (R u34 Z1810 34) 40),Z2736,Z3868⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4008,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1227,Z2106,Z3087⟩,⟨⟨(R u1 Z423 1),Z4111,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1394,Z2281,Z3489⟩,⟨(R u79 Z656 79),(R Z1552 u96 96),(R u98 (R u82 Z2583 82) 98),Z3756⟩,⟨(R u18 Z971 18),Z1872,Z2781,Z3902⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4043,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1260,(R u98 Z2151 98),Z3177⟩,⟨⟨Z515,Z4129,Z515,Z515⟩,Z1428,(R (R Z2328 u111 111) u125 125),Z3561⟩,⟨Z716,(R u98 Z1730 98),(R u119 Z2639 119),Z3799⟩,⟨Z1021,(R u40 (R u34 Z1906 34) 40),Z2872,Z3924⟩⟩,⟨⟨⟨Z276,Z4061,Z276,Z276⟩,(R u18 Z1293 18),Z2200,(R Z3228 u125 125)⟩,⟨⟨(R u79 Z550 79),Z4153,(R u79 Z550 79),(R u79 Z550 79)⟩,Z1481,Z2364,Z3616⟩,⟨(R u18 (R u1 Z840 1) 18),Z1766,Z2691,Z3830⟩,⟨(R u18 Z1077 18),(R Z1984 u55 55),Z2948,Z3945⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3992,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R (R u23 Z1154 23) u31 31) u55 55),Z2076,Z2995⟩,⟨⟨(R u79 Z335 79),Z4098,(R u79 Z335 79),(R u79 Z335 79)⟩,(R (R Z1366 u31 31) u59 59),Z2247,Z3384⟩,⟨Z628,(R u32 Z1516 32),Z2512,Z3697⟩,⟨(R u23 Z924 23),(R u98 Z1828 98),Z2745,Z3879⟩⟩,⟨⟨⟨Z139,Z4012,Z139,Z139⟩,(R (R Z1233 u87 87) u96 96),Z2114,(R (R Z3094 u59 59) u64 64)⟩,⟨⟨(R u65 Z441 65),Z4116,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u32 Z1400 32),(R Z2297 u61 61),Z3496⟩,⟨(R u79 Z660 79),(R (R u32 (R (R Z1630 u16 16) u31 31) 32) u64 64),Z2598,Z3762⟩,⟨(R u18 Z983 18),Z1881,Z2794,Z3908⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4047,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1267,(R u98 Z2160 98),Z3197⟩,⟨⟨Z522,Z4141,Z522,Z522⟩,Z1440,(R u48 Z2332 48),Z3577⟩,⟨(R u80 (R u79 Z755 79) 80),(R u98 Z1736 98),Z2653,Z3805⟩,⟨(R u23 Z1037 23),(R u40 (R u34 Z1918 34) 40),(R u119 Z2886 119),Z3929⟩⟩,⟨⟨⟨Z293,Z4079,Z293,Z293⟩,(R u18 Z1303 18),(R Z2218 u111 111),Z3318⟩,⟨⟨(R u79 Z556 79),Z4157,(R u79 Z556 79),(R u79 Z556 79)⟩,(R (R Z1496 u95 95) u125 125),(R Z2376 u112 112),Z3620⟩,⟨(R u82 (R u65 Z866 65) 82),Z1780,Z2699,Z3837⟩,⟨(R u18 Z1088 18),(R (R Z2006 u104 104) u111 111),(R (R Z2961 u123 123) u125 125),Z3950⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3996,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u32 (R u23 Z1187 23) 32),Z2086,Z3004⟩,⟨⟨Z353,Z4102,Z353,Z353⟩,Z1375,Z2258,Z3428⟩,⟨(R u79 Z645 79),Z1534,Z2538,Z3719⟩,⟨Z941,(R u98 Z1841 98),Z2756,Z3883⟩⟩,⟨⟨⟨Z184,Z4016,Z184,Z184⟩,Z1242,(R u34 Z2119 34),Z3113⟩,⟨⟨(R u65 Z449 65),Z4120,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1404,Z2307,Z3524⟩,⟨Z671,(R u34 (R u1 Z1666 1) 34),(R (R Z2619 u55 55) u59 59),Z3774⟩,⟨(R u82 Z999 82),Z1892,(R u127 (R u119 Z2834 119) 127),Z3914⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4052,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1277,Z2172,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨(R u79 Z539 79),Z4145,(R u79 Z539 79),(R u79 Z539 79)⟩,Z1452,(R u48 Z2342 48),Z3593⟩,⟨(R u80 (R u79 Z805 79) 80),(R u98 Z1742 98),Z2670,Z3810⟩,⟨Z1057,(R u98 Z1948 98),Z2912,Z3935⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4083,(R Z299 u66 66),(R Z299 u66 66)⟩,(R u82 Z1319 82),(R (R Z2222 u111 111) u123 123),Z3324⟩,⟨⟨Z565,Z4161,Z565,Z565⟩,Z1500,(R Z2381 u112 112),Z3637⟩,⟨(R u82 Z901 82),Z1791,(R (R Z2721 u55 55) u61 61),Z3848⟩,⟨(R u82 Z1107 82),(R u48 (R u40 Z2020 40) 48),Z2966,Z3955⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3960,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1121 82),(R u48 (R u40 Z2031 40) 48),Z2977⟩,⟨⟨(R u23 Z316 23),Z4091,(R u23 Z316 23),(R u23 Z316 23)⟩,(R u82 Z1331 82),(R u48 Z2230 48),Z3333⟩,⟨⟨(R u80 Z610 80),Z4166,(R u80 Z610 80),(R u80 Z610 80)⟩,Z1506,(R u63 Z2396 63),Z3661⟩,⟨(R u82 Z909 82),Z1799,(R u119 Z2729 119),Z3860⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4005,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u32 Z1199 32),Z2096,Z3071⟩,⟨⟨(R u1 Z417 1),Z4108,(R u1 Z417 1),(R u1 Z417 1)⟩,(R Z1391 u123 123),(R Z2271 u112 112),Z3456⟩,⟨Z652,(R Z1547 u96 96),(R u34 (R u18 Z2560 18) 34),Z3735⟩,⟨(R Z965 u87 87),Z1866,Z2776,Z3896⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4039,(R Z193 u66 66),(R Z193 u66 66)⟩,Z1254,(R u34 Z2134 34),(R Z3121 u123 123)⟩,⟨⟨(R Z510 u66 66),Z4126,(R Z510 u66 66),(R Z510 u66 66)⟩,(R u32 Z1413 32),(R (R Z2325 u111 111) u125 125),Z3543⟩,⟨Z707,(R u98 (R u65 Z1694 65) 98),Z2630,Z3792⟩,⟨(R u82 Z1010 82),Z1901,(R u127 (R u119 Z2849 119) 127),Z3920⟩⟩,⟨⟨⟨Z247,Z4058,Z247,Z247⟩,Z1286,(R Z2195 u59 59),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨(R u79 Z545 79),Z4150,(R u79 Z545 79),(R u79 Z545 79)⟩,(R (R Z1473 u31 31) u61 61),Z2361,Z3613⟩,⟨(R u18 (R u1 Z833 1) 18),Z1763,Z2682,Z3826⟩,⟨(R Z1072 u87 87),(R u40 Z1959 40),(R (R Z2935 u59 59) u61 61),Z3941⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3986,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u23 Z1141 23),Z2067,Z2991⟩,⟨⟨Z330,Z4095,Z330,Z330⟩,Z1344,(R u48 Z2240 48),Z3341⟩,⟨Z624,(R u32 Z1513 32),Z2488,Z3686⟩,⟨(R u82 (R Z916 u66 66) 82),(R u40 (R u34 Z1811 34) 40),(R u119 Z2738 119),Z3873⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4009,(R u65 Z128 65),(R u65 Z128 65)⟩,(R (R Z1229 u87 87) u96 96),Z2109,Z3091⟩,⟨⟨(R u1 Z424 1),Z4112,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u32 Z1395 32),Z2283,Z3491⟩,⟨(R u79 Z657 79),(R u32 Z1617 32),(R u98 (R u82 Z2586 82) 98),Z3758⟩,⟨(R u18 Z972 18),Z1874,Z2787,Z3905⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4044,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1262,(R u98 Z2154 98),Z3194⟩,⟨⟨Z516,Z4130,Z516,Z516⟩,Z1429,Z2329,Z3572⟩,⟨Z722,(R u98 Z1731 98),(R Z2644 u123 123),Z3800⟩,⟨Z1023,(R u34 Z1911 34),(R u40 Z2875 40),Z3926⟩⟩,⟨⟨⟨Z281,Z4062,Z281,Z281⟩,(R u18 Z1297 18),Z2205,(R Z3229 u128 128)⟩,⟨⟨(R u79 Z551 79),Z4154,(R u79 Z551 79),(R u79 Z551 79)⟩,Z1490,Z2365,Z3617⟩,⟨(R u82 (R u65 Z859 65) 82),Z1769,Z2693,Z3832⟩,⟨(R u18 Z1081 18),Z1997,Z2958,Z3947⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3993,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R (R (R u23 Z1155 23) u31 31) u55 55),Z2077,Z2997⟩,⟨⟨(R u79 Z341 79),Z4099,(R u79 Z341 79),(R u79 Z341 79)⟩,(R (R Z1367 u31 31) u59 59),Z2252,Z3385⟩,⟨Z637,Z1525,Z2513,Z3703⟩,⟨(R u23 Z934 23),(R u98 Z1829 98),(R Z2751 u125 125),Z3880⟩⟩,⟨⟨⟨Z172,Z4013,Z172,Z172⟩,Z1235,Z2115,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨(R u65 Z443 65),Z4117,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u32 Z1401 32),(R Z2299 u61 61),Z3498⟩,⟨Z663,(R (R u32 (R (R Z1631 u16 16) u31 31) 32) u64 64),Z2604,Z3763⟩,⟨(R u18 Z985 18),Z1882,Z2799,Z3911⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4048,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1268,(R u98 Z2161 98),(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z528,Z4142,Z528,Z528⟩,(R Z1441 u96 96),(R u48 Z2333 48),Z3579⟩,⟨(R u79 Z761 79),(R u98 Z1737 98),Z2654,Z3806⟩,⟨(R u23 Z1038 23),(R u98 Z1936 98),(R u119 Z2889 119),Z3930⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4080,(R Z294 u66 66),(R Z294 u66 66)⟩,(R u18 Z1305 18),(R (R Z2219 u111 111) u123 123),Z3319⟩,⟨⟨(R u79 Z557 79),Z4158,(R u79 Z557 79),(R u79 Z557 79)⟩,(R (R Z1497 u95 95) u125 125),(R Z2377 u112 112),Z3632⟩,⟨(R u18 Z890 18),Z1781,Z2700,Z3839⟩,⟨(R u18 Z1089 18),(R u48 (R u40 Z2013 40) 48),(R Z2962 u123 123),Z3951⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3997,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u32 (R u23 Z1190 23) 32),Z2088,Z3013⟩,⟨⟨Z356,Z4103,Z356,Z356⟩,Z1381,Z2259,Z3432⟩,⟨(R u79 Z646 79),Z1535,Z2539,Z3722⟩,⟨Z951,(R Z1850 u104 104),Z2757,Z3884⟩⟩,⟨⟨⟨Z185,Z4034,Z185,Z185⟩,Z1245,(R u34 Z2122 34),Z3117⟩,⟨⟨(R u65 Z450 65),Z4121,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u32 Z1406 32),Z2309,Z3536⟩,⟨(R Z694 u16 16),(R u34 (R u1 Z1668 1) 34),(R (R Z2620 u55 55) u59 59),Z3784⟩,⟨(R u82 Z1000 82),Z1893,(R u127 (R u119 Z2837 119) 127),Z3915⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4053,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1280,Z2174,Z3220⟩,⟨⟨Z541,Z4146,Z541,Z541⟩,Z1455,(R u48 Z2343 48),Z3594⟩,⟨(R u80 (R u79 Z808 79) 80),(R u98 (R Z1745 u66 66) 98),Z2671,Z3813⟩,⟨Z1058,(R u98 Z1949 98),Z2922,Z3936⟩⟩,⟨⟨⟨Z300,Z4084,Z300,Z300⟩,(R u82 Z1322 82),Z2223,Z3325⟩,⟨⟨(R Z588 u16 16),Z4162,(R Z588 u16 16),(R Z588 u16 16)⟩,(R u32 Z1501 32),(R u63 (R u48 Z2385 48) 63),Z3639⟩,⟨(R u82 Z902 82),Z1792,(R (R Z2722 u55 55) u61 61),Z3849⟩,⟨(R u82 Z1108 82),(R u48 (R u40 Z2025 40) 48),Z2968,Z3956⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3983,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1126,(R u40 Z2034 40),Z2978⟩,⟨⟨(R u23 Z319 23),Z4092,(R u23 Z319 23),(R u23 Z319 23)⟩,(R u82 Z1332 82),Z2233,Z3335⟩,⟨⟨Z611,Z4167,Z611,Z611⟩,Z1508,(R u63 Z2399 63),Z3665⟩,⟨(R u82 Z910 82),(R u40 (R u34 Z1800 34) 40),(R u119 Z2730 119),Z3861⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4006,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u32 Z1200 32),Z2102,Z3085⟩,⟨⟨(R u1 Z420 1),Z4109,(R u1 Z420 1),(R u1 Z420 1)⟩,(R (R Z1392 u95 95) u123 123),(R Z2275 u112 112),Z3458⟩,⟨Z653,(R Z1549 u96 96),(R u34 (R u18 Z2561 18) 34),Z3739⟩,⟨(R Z966 u87 87),Z1867,Z2778,Z3899⟩⟩,⟨⟨⟨Z194,Z4040,Z194,Z194⟩,Z1256,(R u98 Z2145 98),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨(R Z511 u66 66),Z4127,(R Z511 u66 66),(R Z511 u66 66)⟩,Z1423,(R (R Z2326 u111 111) u125 125),Z3553⟩,⟨(R u80 Z710 80),(R u98 (R u65 Z1695 65) 98),(R u119 Z2632 119),Z3793⟩,⟨(R u82 Z1011 82),Z1903,(R u119 (R Z2855 u87 87) 119),Z3921⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4059,(R Z270 u2 2),(R Z270 u2 2)⟩,Z1288,(R Z2196 u59 59),(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z546,Z4151,Z546,Z546⟩,Z1478,Z2362,Z3614⟩,⟨(R u18 (R u1 Z836 1) 18),Z1764,Z2683,Z3827⟩,⟨(R Z1075 u87 87),(R u40 Z1962 40),(R (R Z2938 u59 59) u61 61),Z3942⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3990,(R u65 Z30 65),(R u65 Z30 65)⟩,(R (R (R u23 Z1151 23) u31 31) u55 55),Z2070,Z2992⟩,⟨⟨(R u79 Z331 79),Z4096,(R u79 Z331 79),(R u79 Z331 79)⟩,(R (R Z1363 u31 31) u59 59),(R u48 Z2241 48),Z3375⟩,⟨Z625,(R u32 Z1514 32),Z2499,Z3688⟩,⟨Z917,(R u34 Z1813 34),(R u119 Z2739 119),Z3874⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4010,(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R Z1230 u87 87) u96 96),Z2111,(R (R Z3092 u59 59) u64 64)⟩,⟨⟨(R u1 Z426 1),Z4113,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1397,Z2285,Z3493⟩,⟨(R u79 Z658 79),(R (R u32 (R Z1628 u31 31) 32) u64 64),(R u98 (R u82 Z2587 82) 98),Z3759⟩,⟨(R u18 Z974 18),Z1875,Z2788,Z3906⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4045,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1264,(R u98 Z2157 98),Z3195⟩,⟨⟨Z520,Z4131,Z520,Z520⟩,Z1430,(R u48 Z2330 48),Z3574⟩,⟨(R u80 (R u79 Z751 79) 80),(R u98 Z1732 98),Z2647,Z3801⟩,⟨(R u23 Z1025 23),(R u40 (R u34 Z1916 34) 40),(R u40 Z2878 40),Z3927⟩⟩,⟨⟨⟨Z288,Z4063,Z288,Z288⟩,(R u18 Z1299 18),Z2211,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z554,Z4155,Z554,Z554⟩,(R Z1494 u95 95),Z2374,Z3618⟩,⟨(R u82 (R u65 Z862 65) 82),Z1777,Z2696,Z3833⟩,⟨(R u18 Z1083 18),(R u119 Z2000 119),(R (R Z2959 u123 123) u125 125),Z3948⟩⟩⟩,⟨⟨⟨⟨Z88,Z3994,Z88,Z88⟩,Z1182,Z2080,Z2998⟩,⟨⟨(R u79 Z344 79),Z4100,(R u79 Z344 79),(R u79 Z344 79)⟩,Z1369,Z2253,Z3388⟩,⟨Z638,Z1532,Z2525,Z3704⟩,⟨(R u23 Z935 23),(R u98 Z1839 98),Z2753,Z3881⟩⟩,⟨⟨⟨Z173,Z4014,Z173,Z173⟩,Z1236,Z2116,Z3111⟩,⟨⟨(R u65 Z446 65),Z4118,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1402,(R Z2300 u61 61),Z3506⟩,⟨Z664,Z1659,(R (R Z2615 u55 55) u59 59),Z3764⟩,⟨(R u82 Z997 82),Z1886,Z2802,Z3912⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4049,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1273,(R u98 Z2163 98),(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z532,Z4143,Z532,Z532⟩,(R Z1446 u96 96),Z2339,Z3589⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R u98 Z1739 98),Z2655,Z3808⟩,⟨(R u23 Z1039 23),(R u98 Z1937 98),(R u119 Z2892 119),Z3932⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4081,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u18 Z1306 18),(R Z2220 u123 123),Z3321⟩,⟨⟨Z558,Z4159,Z558,Z558⟩,(R Z1498 u125 125),(R Z2378 u112 112),Z3633⟩,⟨(R u18 Z894 18),Z1789,Z2706,Z3841⟩,⟨(R u18 Z1094 18),(R u48 (R u40 Z2016 40) 48),(R (R Z2964 u123 123) u125 125),Z3953⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3998,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u32 (R u23 Z1191 23) 32),Z2089,Z3015⟩,⟨⟨(R Z402 u104 104),Z4104,(R Z402 u104 104),(R Z402 u104 104)⟩,(R Z1388 u95 95),Z2265,Z3441⟩,⟨(R u79 Z647 79),Z1536,Z2541,Z3724⟩,⟨Z952,Z1852,Z2762,Z3885⟩⟩,⟨⟨⟨Z187,Z4036,Z187,Z187⟩,Z1247,(R u34 Z2125 34),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨(R u65 Z452 65),Z4122,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u32 Z1407 32),Z2311,Z3538⟩,⟨(R Z695 u16 16),(R u34 (R u1 Z1669 1) 34),(R u119 Z2621 119),Z3786⟩,⟨(R u82 Z1007 82),Z1894,(R u127 (R u119 Z2840 119) 127),Z3916⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4054,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1282,Z2185,Z3222⟩,⟨⟨Z542,Z4147,Z542,Z542⟩,(R (R Z1469 u31 31) u61 61),(R u48 Z2344 48),Z3595⟩,⟨(R u80 Z814 80),Z1746,Z2673,Z3816⟩,⟨Z1069,(R u98 Z1950 98),Z2932,Z3937⟩⟩,⟨⟨⟨(R u23 Z303 23),Z4088,(R u23 Z303 23),(R u23 Z303 23)⟩,(R u82 Z1323 82),(R u48 Z2224 48),Z3327⟩,⟨⟨(R u80 Z597 80),Z4163,(R u80 Z597 80),(R u80 Z597 80)⟩,(R u32 Z1502 32),(R u63 (R u48 Z2388 48) 63),Z3641⟩,⟨(R u82 Z903 82),Z1794,(R (R Z2724 u55 55) u61 61),Z3854⟩,⟨(R u82 Z1109 82),(R u48 (R u40 Z2026 40) 48),Z2969,Z3957⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
