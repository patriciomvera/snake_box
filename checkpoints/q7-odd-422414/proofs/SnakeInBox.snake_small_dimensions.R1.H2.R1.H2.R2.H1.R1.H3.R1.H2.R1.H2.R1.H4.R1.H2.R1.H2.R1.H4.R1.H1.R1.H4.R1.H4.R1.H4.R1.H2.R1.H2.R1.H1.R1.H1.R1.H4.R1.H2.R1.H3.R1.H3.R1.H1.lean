import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1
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
private def s2400002 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 15436374118) (lf 90119) (lf 90119)) (lf 1417379) (lf 598033) (lf 139104933028021)) (node (node (lf 1140973575) (lf 136354877866086) (lf 1140973575) (lf 1140973575)) (lf 166029477363750) (lf 66526426882133) (lf 3522847)) (node (lf 47832447000599) (lf 991257) (lf 778319) (lf 3244381)) (node (lf 10478164982626875818004) (lf 15638012041) (lf 1941613) (lf 117657408552976))) (node (node (node (lf 4764917767) (lf 126456051843126) (lf 4764917767) (lf 4764917767)) (lf 127005875314855) (lf 118211795902611) (lf 16712106200)) (node (lf 113810124955787) (lf 97318323159184) (lf 136903762026649) (lf 3522863)) (node (lf 100615582834823) (lf 581699) (lf 13060808272824643371042) (lf 3539303)) (node (lf 8117414157133615890572) (lf 129207314784459) (lf 139104396091597) (lf 117657945423896))) (node (node (node (lf 900812294115631238) (lf 119860592590926) (lf 900812294115631238) (lf 900812294115631238)) (lf 15637815465) (lf 7852466261) (lf 1139544861982818492)) (node (lf 792721505079378056) (lf 1089971177462849698) (lf 120960977617098) (lf 3506497)) (node (lf 119307280490633) (lf 56630687899719) (lf 15503769766) (lf 3539313)) (node (lf 18144022470681) (lf 893005) (lf 1990771) (lf 119857237147676))) (node (node (node (lf 13624369291) (lf 15369715802) (lf 13624369291) (lf 13624369291)) (lf 3288702989) (lf 47834326425623) (lf 3211535)) (node (lf 14161240211) (lf 3691405335) (lf 8389369885) (lf 3490127)) (node (lf 6107127827) (lf 963883583378350214) (lf 136904835670185) (lf 3441021)) (node (lf 88521357598865) (lf 113813078204559) (lf 66528306159701) (lf 128653464518686)))) (node (node (node (node (lf 1138823) (lf 16107462768) (lf 1138823) (lf 1138823)) (lf 1482925) (lf 50033618231379) (lf 9150688575524852891828)) (node (node (lf 43432789794827) (lf 136355146301546) (lf 43432789794827) (lf 43432789794827)) (lf 1450033) (lf 66526426882121) (lf 3260709)) (node (lf 30238650327047) (lf 21072592938) (lf 6376087583) (lf 3408225)) (node (lf 86322065875085) (lf 58829174317131) (lf 68726792478765) (lf 128652524994576))) (node (node (node (lf 10134610055) (lf 136351656640566) (lf 10134610055) (lf 10134610055)) (lf 1035920284480454790) (lf 133605361377491) (lf 68727329366109)) (node (lf 927828394254614662) (lf 1466419) (lf 1117012018828214424) (lf 3522871)) (node (lf 118209782145171) (lf 630857) (lf 1892455) (lf 3342697)) (node (lf 17044242358287) (lf 120410416439435) (lf 8855504637150434525356) (lf 128653061865496))) (node (node (node (lf 2885804043) (lf 131955220676686) (lf 2885804043) (lf 2885804043)) (lf 368683) (lf 14832804051) (lf 3187075)) (node (lf 3422740499) (lf 434227) (lf 120410617757850) (lf 3195205)) (node (lf 972861642219094152) (lf 56630687883271) (lf 66527500754985) (lf 3277173)) (node (lf 2214846489) (lf 15906480331) (lf 63228563054643) (lf 133051376877596))) (node (node (node (lf 86321394720907) (lf 133055537627226) (lf 86321394720907) (lf 86321394720907)) (lf 12684992683) (lf 12617996332616565440534) (lf 3277079)) (node (lf 99516071190675) (lf 100617327796375) (lf 139103053766861) (lf 3277139)) (node (lf 87421711769739) (lf 1646665) (lf 1925227) (lf 3408255)) (node (lf 88521290481808) (lf 13893157006) (lf 68727597867093) (lf 138549069316126)))) (node (node (node (node (lf 1335435) (lf 16644333688) (lf 1335435) (lf 1335435)) (lf 1368103) (lf 50033618214931) (lf 66528306077785)) (node (node (lf 5301723143) (lf 138554572243056) (lf 5301723143) (lf 5301723143)) (lf 925745) (lf 8120901705) (lf 3211559)) (node (lf 84022336846697872777953286) (lf 139100905971869) (lf 778329) (lf 3539297)) (node (lf 121506840682645) (lf 58829174300683) (lf 13429788191944845393964) (lf 138548129792016))) (node (node (node (lf 13355901063) (lf 14630469699) (lf 13355901063) (lf 13355901063)) (lf 7046766631) (lf 1089990970954121427) (lf 208915598770268)) (node (lf 97316511015053) (lf 7717969971) (lf 51133398212635) (lf 3473723)) (node (lf 6715326495144419672198) (lf 1745097) (lf 1612345848116297766) (lf 3178861)) (node (lf 10551960965571011592206) (lf 1053955576194228362) (lf 7584194609) (lf 138548666662936))) (node (node (node (lf 9597722763) (lf 119861129461846) (lf 9597722763) (lf 9597722763)) (lf 876587) (lf 16443449557) (lf 3293443)) (node (lf 5570453523) (lf 12685058227) (lf 8389369947) (lf 3342661)) (node (lf 2080612379) (lf 113812943986823) (lf 136905372803303) (lf 3375481)) (node (lf 2214830105) (lf 15906480269) (lf 1666395090623021106) (lf 10940039198))) (node (node (node (lf 112710479126669) (lf 15705350250) (lf 112710479126669) (lf 112710479126669)) (lf 11879686285) (lf 118211661586583) (lf 3375389)) (node (lf 117108525703317) (lf 450601) (lf 139103053652125) (lf 3408215)) (node (lf 120407194820755) (lf 729161) (lf 1630362445917274154) (lf 3539327)) (node (lf 417827) (lf 647241) (lf 13724936103172250435636) (lf 13825064995)))) (node (node (node (node (lf 1543626759) (lf 113261912113206) (lf 1543626759) (lf 1543626759)) (lf 6912663591) (lf 102158438002440724053245970) (lf 1693419988130267224)) (node (lf 113809185431691) (lf 3288670225) (lf 119311441764505) (lf 3408175)) (node (lf 118207768879251) (lf 1499295) (lf 1585318752055656480) (lf 3359079)) (node (lf 8117288054694580748428) (lf 99740291233316286277107722) (lf 132507057873069) (lf 10939990040))) (node (node (node (lf 92919001325703) (lf 16241279043) (lf 92919001325703) (lf 92919001325703)) (lf 11879653543) (lf 1744981) (lf 139104597410012)) (node (lf 6493974569610265067656) (lf 133602945179827) (lf 12765570287405265141786) (lf 3375425)) (node (lf 1253401) (lf 1876181) (lf 15571148998) (lf 3285391)) (node (lf 10671579279) (lf 630859) (lf 132506990739632) (lf 100066027552796))) (node (node (node (lf 10403045515) (lf 131955757547606) (lf 10403045515) (lf 10403045515)) (lf 128654404575394) (lf 16443416725) (lf 3482023)) (node (lf 10403111059) (lf 16443220149) (lf 8389369941) (lf 3244363)) (node (lf 50029859659795) (lf 127008023109831) (lf 136904835915945) (lf 3219847)) (node (lf 270361) (lf 5302214671) (lf 134156727763122) (lf 117658348077086))) (node (node (node (lf 1171471) (lf 16913309820) (lf 1171471) (lf 1171471)) (lf 15906218125) (lf 118761685827734) (lf 3408159)) (node (lf 17044108140563) (lf 434201) (lf 1135028616763637916) (lf 3391835)) (node (lf 981871590655615114) (lf 15638012103) (lf 15839617194) (lf 10939924496)) (node (lf 1466531) (lf 7583948817) (lf 139104664576213) (lf 14630469667))))) (node (node (node (node (node (lf 155655) (lf 15704342563) (lf 155655) (lf 155655)) (lf 1482915) (lf 925713) (lf 136905641074869)) (node (node (lf 2080514063) (lf 138553901154406) (lf 2080514063) (lf 2080514063)) (lf 166029477363726) (lf 5973401673) (lf 3178789)) (node (lf 30238650327059) (lf 11511308763640348606488) (lf 778271) (lf 3277149)) (node (lf 10478164982626875817996) (lf 1044953874296258696) (lf 68727060930667) (lf 119856431841296))) (node (node (node (lf 9597689991) (lf 128655075131446) (lf 9597689991) (lf 9597689991)) (lf 127004935774343) (lf 133605361361107) (lf 136905574121688)) (node (lf 113810124955783) (lf 131953275011240) (lf 136903761928345) (lf 3162419)) (node (lf 118207768879239) (lf 614467) (lf 1908965) (lf 3178857)) (node (lf 1302559) (lf 120410282221707) (lf 139104396091565) (lf 119856968712216))) (node (node (node (lf 900812294652502150) (lf 15369617486) (lf 900812294652502150) (lf 900812294652502150)) (lf 15637749897) (lf 5973385237) (lf 1139544861982818492)) (node (lf 792721505079361672) (lf 1089970077883973778) (lf 990912328639266970) (lf 3522881)) (node (lf 720660063086346376) (lf 56630687948871) (lf 1908841) (lf 3359091)) (node (lf 2214846493) (lf 630797) (lf 64329148555347) (lf 126454307012636))) (node (node (node (lf 13624500363) (lf 126458467762266) (lf 13624500363) (lf 13624500363)) (lf 7315267629) (lf 12617996333166656897094) (lf 3293455)) (node (lf 14161436819) (lf 3691307031) (lf 105181121517887267174711324) (lf 3178833)) (node (lf 6107127819) (lf 1035941177416278150) (lf 8855486620552901755048) (lf 3539325)) (node (lf 88521223381137) (lf 13893189830) (lf 66528306159669) (lf 131951999451166)))) (node (node (node (node (lf 1204359) (lf 16241279011) (lf 1204359) (lf 1204359)) (lf 1876141) (lf 63227757764691) (lf 9298262528114529304756)) (node (node (lf 5301723147) (lf 138554169589866) (lf 5301723147) (lf 5301723147)) (lf 401453) (lf 66526426882073) (lf 3309861)) (node (lf 47830836371463) (lf 21072592922) (lf 6376054863) (lf 3440993)) (node (lf 121506572230805) (lf 58829979623499) (lf 68727060930637) (lf 131951059927056))) (node (node (node (lf 11208351879) (lf 138550679928886) (lf 11208351879) (lf 11208351879)) (lf 1384489) (lf 120410953375891) (lf 1711436585663037532)) (node (lf 1187857) (lf 3691421747) (lf 1794139) (lf 3211577)) (node (lf 118208171532423) (lf 696393) (lf 57731273252903) (lf 3359083)) (node (lf 10551960966121102983190) (lf 129206509461643) (lf 9298226494919463764140) (lf 131951596797976))) (node (node (node (lf 5033287691) (lf 133054732320846) (lf 5033287691) (lf 5033287691)) (lf 7181017131) (lf 16443416787) (lf 3195139)) (node (lf 5570224147) (lf 7852171315) (lf 1810525) (lf 3227973)) (node (lf 972865490711134344) (lf 98531217785703672605851654) (lf 13282160193960348811304) (lf 3309941)) (node (lf 2214846481) (lf 13758980237) (lf 1666395641519816786) (lf 136349911810076))) (node (node (node (lf 95117487743115) (lf 136354072559706) (lf 95117487743115) (lf 95117487743115)) (lf 11611234445) (lf 119311441748167) (lf 3293463)) (node (lf 99516339626131) (lf 12282290327) (lf 121510733389981) (lf 3293523)) (node (lf 120407194837147) (lf 598087) (lf 59930565173323) (lf 3441023)) (node (lf 1335331) (lf 113813011087502) (lf 68727597867061) (lf 12214255651)))) (node (node (node (node (lf 1335443) (lf 16912449571) (lf 1335443) (lf 1335443)) (lf 3691323431) (lf 63227757748243) (lf 8121131113)) (node (node (lf 5301854223) (lf 136355683172466) (lf 5301854223) (lf 5301854223)) (lf 7583703057) (lf 5973286937) (lf 3309863)) (node (lf 84023517546404981246148614) (lf 139100905906333) (lf 761945) (lf 3162467)) (node (lf 103914654638221) (lf 58829979607051) (lf 13429788193594314162220) (lf 85772107743256))) (node (node (node (lf 13356032135) (lf 15435874371) (lf 13356032135) (lf 13356032135)) (lf 401449) (lf 981902380739747986) (lf 139104664527069)) (node (lf 88520417992841) (lf 7717937171) (lf 12765570287955625001034) (lf 3506491)) (node (lf 7895918115861830975622) (lf 1876169) (lf 1612345848116068390) (lf 3244397)) (node (lf 10805829787) (lf 1053962173263995018) (lf 7584161841) (lf 86871887822876))) (node (node (node (lf 10403029131) (lf 15369683030) (lf 10403029131) (lf 10403029131)) (lf 7181000715) (lf 14564368533) (lf 3326211)) (node (lf 10403094675) (lf 12148170901) (lf 6241869853) (lf 3162439)) (node (lf 50029859676187) (lf 127008023060679) (lf 132506789404873) (lf 3424633)) (node (lf 2214830105) (lf 1062970472097464460) (lf 134706483585203) (lf 100066161770526))) (node (node (node (lf 112711552868493) (lf 16108003440) (lf 112711552868493) (lf 112711552868493)) (lf 15906250925) (lf 118761685926086) (lf 3391773)) (node (lf 954862087250813074) (lf 450585) (lf 1135028616763703500) (lf 3424599)) (node (lf 120407194820747) (lf 860233) (lf 1630361895557480490) (lf 83572547584016)) (node (lf 811043) (lf 7583948873) (lf 139104933028083) (lf 13825761358)))) (node (node (node (node (lf 2617368583) (lf 117659958689846) (lf 2617368583) (lf 2617368583)) (lf 6912532487) (lf 102158438020455122562727954) (lf 136905641238745)) (node (lf 87420906365063) (lf 7583703081) (lf 136903762043081) (lf 3440943)) (node (lf 87421443301511) (lf 1491102) (lf 63229100089443) (lf 3408231)) (node (lf 8117414157133615939732) (lf 120410416455883) (lf 139104127639757) (lf 100065759117336))) (node (node (node (lf 110511187370119) (lf 16643981379) (lf 110511187370119) (lf 110511187370119)) (lf 11342766217) (lf 5973385299) (lf 139104597409980)) (node (lf 720655664502898824) (lf 133602810945683) (lf 121510733439131) (lf 3408193)) (node (lf 84122774184073) (lf 125358554317000) (lf 15571148966) (lf 3375473)) (node (lf 10671546511) (lf 6241755211) (lf 16175169712) (lf 10469531676))) (node (node (node (lf 11476787339) (lf 133055269191766) (lf 11476787339) (lf 11476787339)) (lf 1417261) (lf 9003002018649834406036) (lf 3514795)) (node (lf 12013723795) (lf 16443154581) (lf 6241820701) (lf 3293515)) (node (lf 2080595979) (lf 118211393151111) (lf 136905372803273) (lf 3375485)) (node (lf 270353) (lf 5302181903) (lf 16309174450) (lf 119857371365406))) (node (node (node (lf 17043571204107) (lf 128658296356966) (lf 17043571204107) (lf 17043571204107)) (lf 3288686631) (lf 118211594469526) (lf 3440927)) (node (lf 17044108140551) (lf 991285) (lf 1135028616360984732) (lf 3490139)) (node (lf 981870491076804746) (lf 13490512009) (lf 129758144315562) (lf 100065222246416)) (node (lf 434221) (lf 925773) (lf 139104664576181) (lf 14631067738))))) (node (node (node (node (node (lf 155659) (lf 15704809578) (lf 155659) (lf 155659)) (lf 1417385) (lf 12396716463577138528272) (lf 139104664330421)) (node (node (lf 5301739535) (lf 131957099724906) (lf 5301739535) (lf 5301739535)) (lf 166029477330958) (lf 8120901719) (lf 3195173)) (node (lf 47830836371475) (lf 3422904347) (lf 6376087639) (lf 3318163)) (node (lf 88521223397525) (lf 1663051) (lf 62129722712109) (lf 15369109520))) (node (node (node (lf 11208302727) (lf 131953610063926) (lf 11208302727) (lf 11208302727)) (lf 127005875298439) (lf 120410819158163) (lf 16712007896)) (node (lf 711647915559436422) (lf 131953275011216) (lf 1117012018962530504) (lf 3326259)) (node (lf 118209782161559) (lf 680003) (lf 1941733) (lf 3211625)) (node (lf 18144022454287) (lf 129206375243915) (lf 132507057627309) (lf 15369175064))) (node (node (node (lf 1138699) (lf 126457662455886) (lf 1138699) (lf 1138699)) (lf 1044931881915957384) (lf 7852499029) (lf 3129438)) (node (lf 1204243) (lf 1089971177395601554) (lf 120960977617050) (lf 3547567)) (node (lf 7969714099905612644488) (lf 47834057990151) (lf 66528037642343) (lf 3391859)) (node (lf 2214846493) (lf 7315628109) (lf 64329148555315) (lf 128653330300956))) (node (node (node (lf 7453250302387237781643) (lf 128657491050586) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 11068532859376786292748) (lf 12617996333166656897046) (lf 3162391)) (node (lf 7748434236364146507923) (lf 1396146124410372118) (lf 139103053766869) (lf 3244369)) (node (lf 85232590831888008332066826) (lf 1035945575462789254) (lf 9150634525732254580904) (lf 3359103)) (node (lf 88521290514584) (lf 113813011087502) (lf 68727329415253) (lf 133051511095326)))) (node (node (node (node (lf 1335431) (lf 16241680498) (lf 1335431) (lf 1335431)) (lf 1876149) (lf 63228026200147) (lf 9298276040562678857908)) (node (node (lf 2080497671) (lf 133057014022256) (lf 2080497671) (lf 2080497671)) (lf 401449) (lf 8120901717) (lf 3326245)) (node (lf 47832447049751) (lf 21072527386) (lf 6376054815) (lf 3490145)) (node (lf 121506572230797) (lf 58829979639883) (lf 68727060930605) (lf 133050571571216))) (node (node (node (lf 13355835527) (lf 13825065027) (lf 13355835527) (lf 13355835527)) (lf 3288670247) (lf 133605092909203) (lf 208915598835820)) (node (lf 3288473615) (lf 7717953587) (lf 51133398278219) (lf 3359035)) (node (lf 118209782210711) (lf 1459212463857270850) (lf 56631493189671) (lf 3391851)) (node (lf 10551960966121102983182) (lf 129207314768011) (lf 9298240007367613317292) (lf 133051108442136))) (node (node (node (lf 2885902347) (lf 136353267253326) (lf 2885902347) (lf 2885902347)) (lf 7181017131) (lf 14295916693) (lf 3227907)) (node (lf 3422773267) (lf 434197) (lf 6241869909) (lf 3260741)) (node (lf 972865490711117960) (lf 118211393167559) (lf 13282196222757367775272) (lf 3342709)) (node (lf 2214846481) (lf 15906611405) (lf 1666395641519816754) (lf 138548935098396))) (node (node (node (lf 112709673787531) (lf 138553095848026) (lf 112709673787531) (lf 112709673787531)) (lf 15906218155) (lf 119311441748119) (lf 3162395)) (node (lf 117108525670547) (lf 100617260679318) (lf 139103053766813) (lf 3342675)) (node (lf 120407060603027) (lf 5973286983) (lf 1630362445917470794) (lf 3473791)) (node (lf 319523) (lf 647245) (lf 13724918087124272185396) (lf 12215148598)))) (node (node (node (node (lf 89070240874630) (lf 16912769148) (lf 89070240874630) (lf 89070240874630)) (lf 6912548903) (lf 63228026183699) (lf 8121131097)) (node (node (lf 81605370651179753903570950) (lf 138554706460786) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 3288702993) (lf 8120901657) (lf 3457325)) (node (lf 87421443301523) (lf 103915929829532) (lf 761889) (lf 3309923)) (node (lf 121506572181645) (lf 99739700883462732043010058) (lf 139104396091627) (lf 86871619387416))) (node (node (node (lf 7305658333200028598407) (lf 15704342595) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 7046832169) (lf 1089988771796639890) (lf 139104664395965)) (node (lf 97316511015049) (lf 92487031301390908245950482) (lf 12765570287955625000986) (lf 3522875)) (node (lf 7896026202252887867526) (lf 1745101) (lf 1612345298024710182) (lf 3309933)) (node (lf 10805829783) (lf 1053962173398212746) (lf 1657386792527921200) (lf 10469269532))) (node (node (node (lf 11476770955) (lf 126458199326806) (lf 11476770955) (lf 11476770955)) (lf 129204227498123) (lf 16443482325) (lf 3350935)) (node (lf 12013707411) (lf 16443154611) (lf 68725718605909) (lf 3342663)) (node (lf 6107144219) (lf 118210990497927) (lf 132506789404841) (lf 3449251)) (node (lf 2214830097) (lf 1695823) (lf 16376553682) (lf 10603749406))) (node (node (node (lf 112711552966797) (lf 16242221170) (lf 112711552966797) (lf 112711552966797)) (lf 12684992653) (lf 972895731106496662) (lf 3490077)) (node (lf 954862087519248530) (lf 991287) (lf 995415378645057692) (lf 3490135)) (node (lf 711654513434574986) (lf 7047159881) (lf 130307900137643) (lf 85771570872336)) (node (lf 1368227) (lf 925775) (lf 136905641320661) (lf 14362001443)))) (node (node (node (node (lf 4764852231) (lf 119858981978166) (lf 4764852231) (lf 4764852231)) (lf 88859811120682653817520134) (lf 120410953392339) (lf 136905574121688)) (node (lf 113809185431687) (lf 132503030833297) (lf 119311441666201) (lf 3457327)) (node (lf 100615985504407) (lf 401441) (lf 13060772241828601151522) (lf 3424615)) (node (lf 8117414157133615939724) (lf 129206509478091) (lf 139104127639725) (lf 10201096216))) (node (node (node (lf 92919001391241) (lf 16912449603) (lf 92919001391241) (lf 92919001391241)) (lf 15637749927) (lf 6241820755) (lf 139104597278908)) (node (lf 792713258540826760) (lf 133602945163411) (lf 121510733373595) (lf 3440961)) (node (lf 119307817394327) (lf 1630279) (lf 127558852591782) (lf 3457393)) (node (lf 720663361889681550) (lf 7315497035) (lf 16175136944) (lf 113260167282716))) (node (node (node (lf 13624270987) (lf 136353804124246) (lf 13624270987) (lf 13624270987)) (lf 3288703019) (lf 1761367) (lf 3547567)) (node (lf 14161207443) (lf 1499191) (lf 8389369933) (lf 3342667)) (node (lf 50029859659787) (lf 127007486173319) (lf 136905372803241) (lf 3391869)) (node (lf 88521357631641) (lf 43435743043599) (lf 2007157) (lf 15369224222))) (node (node (node (lf 1140973579) (lf 131956831289446) (lf 1140973579) (lf 1140973579)) (lf 3288686607) (lf 1777753) (lf 3473695)) (node (lf 30238650343447) (lf 335897) (lf 778331) (lf 3178845)) (node (lf 981871590588432522) (lf 15638143177) (lf 129758144315562) (lf 9664225296)) (node (lf 1315079681447624738) (lf 630801) (lf 134706483601589) (lf 1876131))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 16107044899) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1482921) (lf 1728595) (lf 9298276040563618513076)) (node (node (lf 2080497675) (lf 133056611369066) (lf 2080497675) (lf 2080497675)) (lf 166029074677774) (lf 5973401625) (lf 3227941)) (node (lf 47832446984211) (lf 172626681348122) (lf 6376087631) (lf 3375457)) (node (lf 121506840682651) (lf 50033081294923) (lf 68726792478797) (lf 126453501706256))) (node (node (node (lf 13355786375) (lf 133053121708086) (lf 13355786375) (lf 13355786375)) (lf 819747502366670982) (lf 133604958691475) (lf 2072701)) (node (lf 927820697673220230) (lf 131953274978448) (lf 977398781112287384) (lf 3424567)) (node (lf 118208171532435) (lf 811075) (lf 2007269) (lf 3309929)) (node (lf 18144022421519) (lf 129207314800843) (lf 139104127393965) (lf 126454038577176))) (node (node (node (lf 1812062219) (lf 128656685744206) (lf 1812062219) (lf 1812062219)) (lf 1400875) (lf 14564368595) (lf 3162371)) (node (lf 1812127763) (lf 1482805) (lf 120960977551514) (lf 3178821)) (node (lf 972865490711134356) (lf 56630151012359) (lf 66527500755017) (lf 3424627)) (node (lf 2214846489) (lf 14832738507) (lf 64329148424243) (lf 131951865233436))) (node (node (node (lf 1155085) (lf 131956025983066) (lf 1155085) (lf 1155085)) (lf 11879686315) (lf 12617996333166656798742) (lf 3211543)) (node (lf 86321931657363) (lf 12282388631) (lf 121510733455517) (lf 3162451)) (node (lf 87421711769747) (lf 1035945575865442438) (lf 9150666052578913616040) (lf 3383707)) (node (lf 88521290514576) (lf 13893189774) (lf 68727329415221) (lf 136350046027806)))) (node (node (node (node (lf 1204363) (lf 16643981347) (lf 1204363) (lf 1204363)) (lf 1026919682631073954) (lf 63228026216531) (lf 2039929)) (node (node (lf 43432789794823) (lf 136355548954736) (lf 43432789794823) (lf 43432789794823)) (lf 401425) (lf 5973385241) (lf 3162407)) (node (lf 47832446984199) (lf 172626681348122) (lf 6375989279) (lf 3514795)) (node (lf 121508719730843) (lf 50033081278475) (lf 13429734148749316948012) (lf 136349106503696))) (node (node (node (lf 11208417415) (lf 14362001475) (lf 11208417415) (lf 11208417415)) (lf 335911) (lf 133605361344659) (lf 208915598835804)) (node (lf 79724190736521) (lf 3691405331) (lf 51133398278171) (lf 3391803)) (node (lf 118209782145159) (lf 1679561) (lf 1612345848116297798) (lf 3457387)) (node (lf 10551960966121102950414) (lf 981897982156300426) (lf 1974385) (lf 136349643374616))) (node (node (node (lf 5033385995) (lf 138552290541646) (lf 5033385995) (lf 5033385995)) (lf 352267) (lf 14832836821) (lf 3260675)) (node (lf 5570256915) (lf 958517) (lf 6241869901) (lf 3293509)) (node (lf 1269787) (lf 127007486189767) (lf 13282196226605859799080) (lf 3252619)) (node (lf 270367) (lf 14832738445) (lf 1666395641519685682) (lf 10603487262))) (node (node (node (lf 95118293082253) (lf 15436914790) (lf 95118293082253) (lf 95118293082253)) (lf 12685025453) (lf 119311441649815) (lf 3293467)) (node (lf 99516339658901) (lf 450613) (lf 139103053717661) (lf 3359063)) (node (lf 120407060603019) (lf 7047028807) (lf 1630362445917470762) (lf 3506559)) (node (lf 352291) (lf 7583948877) (lf 13724936101522781667380) (lf 1335363)))) (node (node (node (node (lf 1105927) (lf 12214362166) (lf 1105927) (lf 1105927)) (lf 3691307015) (lf 102157552558725185994768402) (lf 8121032793)) (node (node (lf 87420906365067) (lf 138555109113976) (lf 87420906365067) (lf 87420906365067)) (lf 7583703085) (lf 136903762043093) (lf 3359023)) (node (lf 100615582834835) (lf 138551150149804) (lf 729121) (lf 3342691)) (node (lf 6936696433977169445004) (lf 99740291179273090748661770) (lf 132507057873101) (lf 10200834072))) (node (node (node (lf 84122371432583) (lf 16107044931) (lf 84122371432583) (lf 84122371432583)) (lf 860201) (lf 1089990970819895442) (lf 139104127525053)) (node (lf 97316510998665) (lf 100617462112403) (lf 12765570287955624935450) (lf 3350935)) (node (lf 7896026205551422750854) (lf 1876173) (lf 128108608413863) (lf 3342701)) (node (lf 10805829775) (lf 1679437) (lf 16175169768) (lf 10940022812))) (node (node (node (lf 13624254603) (lf 128657222615126) (lf 13624254603) (lf 13624254603)) (lf 94569476931722) (lf 14832803989) (lf 3449251)) (node (lf 14161191059) (lf 12685058197) (lf 68725718605853) (lf 3162443)) (node (lf 2080595987) (lf 127007083520135) (lf 136904835915977) (lf 3187075)) (node (lf 270365) (lf 5302214727) (lf 16376553650) (lf 113260301500446))) (node (node (node (lf 918828892453707914) (lf 16644874360) (lf 918828892453707914) (lf 918828892453707914)) (lf 15906349229) (lf 118761685926038) (lf 3359007)) (node (lf 1237015) (lf 8120623129) (lf 1135028616763703452) (lf 3359067)) (node (lf 981871590655615122) (lf 14564270279) (lf 15839617226) (lf 86871082516496)) (node (lf 1400995) (lf 647185) (lf 136905641320629) (lf 14362632278)))) (node (node (node (node (lf 2617434119) (lf 15369420854) (lf 2617434119) (lf 2617434119)) (lf 100616656707719) (lf 133605092925651) (lf 16712106216)) (node (lf 113810124972175) (lf 132503030800529) (lf 136903762043033) (lf 3506479)) (node (lf 118208171548823) (lf 21475229728) (lf 13060808270625620115490) (lf 3457383)) (node (lf 8117414155484147122316) (lf 113813212455051) (lf 130307900154029) (lf 113259898847256))) (node (node (node (lf 110511187435657) (lf 117661569302606) (lf 110511187435657) (lf 110511187435657)) (lf 11879653513) (lf 7852433491) (lf 139104060407996)) (node (lf 792721505079378060) (lf 819754100241744018) (lf 120410684874907) (lf 3473729)) (node (lf 119307280507017) (lf 47834058006599) (lf 127558852591782) (lf 3482023)) (node (lf 1318945) (lf 761933) (lf 132506990739632) (lf 117658213859356))) (node (node (node (lf 11476885643) (lf 138552827412566) (lf 11476885643) (lf 11476885643)) (lf 7315234859) (lf 48934106587159) (lf 3383707)) (node (lf 12013756563) (lf 3691405351) (lf 6241755165) (lf 3457359)) (node (lf 6107160603) (lf 127008023044231) (lf 132506789159081) (lf 3416479)) (node (lf 88521357631633) (lf 12322848423038629232654) (lf 68727597867123) (lf 126454441230366))) (node (node (node (lf 17043571204103) (lf 133056342933606) (lf 17043571204103) (lf 17043571204103)) (lf 3288653839) (lf 5973401685) (lf 3490079)) (node (lf 47830836387863) (lf 991273) (lf 778327) (lf 3195229)) (node (lf 1286173) (lf 14564270217) (lf 15772237994) (lf 113259361976336)) (node (lf 1384611) (lf 925769) (lf 139104933028053) (lf 15435874339))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x213244cc42908e5 0x14ba44dc88f07ea 0x14c244ec321064e 0x1c6244fc1ed03e6) (w 0x1d9c33b47198ece 0x1a6a450c6b90cef 0xf9a34dc71d0eaa 0x1d9c35c48a380b6)) (q (w 0x223c24a87aa914b 0x22a60af81aa914f 0x21ac3f384fd039e 0x1b0e32e86c29157) (w 0x1af43a9c7550ea5 0x22b601483e88d7b 0x1a5a457c49d0675 0x151430c48b18ece))) (q (q (w 0x197c3b286449167 0x22de03c83e6916b 0x1c1c45cc7670ec9 0x1c643a848bb8c8a) (w 0x22f62a288b30a5e 0x1dda356c7670d59 0x1a2a45fc7e30806 0x23060fe86cf0e0a)) (q (w 0x196438f48c3865a 0x1d42462c5350e3f 0x22e645986451172 0x130234bc8a50d2d) (w 0x11c41f148c7874e 0x232e19e83e29193 0x159a466c35907c5 0x1741f448cf847a)))) (q (q (q (w 0x234e1cf833a91a3 0x131c46ac05907cd 0x23661ce83e691af 0xfa246dc65d0d01) (w 0x1d3c39948dd813a 0x164619685910d96 0x1cea46fc2190501 0xac1f448e19162)) (q (w 0x219c26987c691c7 0x239e3b7864491cb 0x1a04322865d0ee1 0x1a7439f867c8d03) (w 0x23ae19e83e891d3 0x23aa476c09f07d1 0x48c23c48eb80f2 0x13f427f885091df))) (q (q (w 0x23ce0af81ac91e3 0x140c3ed48f5839e 0x94414148f789fa 0x1a0c3ab86a291f3) (w 0x18ea351c1fd056a 0x1ae247dc26904da 0x16542db48fd8d5a 0x24062ca857c91ff)) (q (w 0x1762481c49f0c49 0x1d7c38449058be6 0x156c30e49078eba 0x242e3fb80149213) (w 0x1b04386c70f0e19 0x1b7e39f86de8d83 0x1a7c370c70f0dc1 0x195e32b86a68d3f))))) (q (q (q (q (w 0x1a9e3ae875f0d75 0x1bda486c5050fb5 0x2446383890f8ece 0x1aba489c65b0d65) (w 0x245633c86af8ebe 0x52489c9130df5 0x243c3ad47fb8ff6 0x246640a8014922f)) (q (w 0x131a3b5c76b0c89 0x22ba48dc4e90736 0x28442048af8932 0x196434e491d8ff6) (w 0x248635f8285123f 0x149429383150c75 0x52491c20b041a 0x13fc3fb883f0142))) (q (q (w 0x3c0bb49258a02 0x143441f417782f2 0x142c3ec41798fae 0x520bcc1790a1e) (w 0x249e19d87fd8ffa 0xc2a494c4fd10c1 0x149c31c492b8552 0x1d54379492d8a4a)) (q (w 0x1bba33dc67b0de7 0x1fb400a46ef8ece 0x1a7439f876c8fdb 0x24be142869d8c8a) (w 0x2172350c65d0d41 0x24ce40d893185ea 0x20a249ac4e90675 0x1d7249bc81b090a)))) (q (q (q (w 0x196c33f49398ebe 0x19fe24f86208cb7 0x7f435587590d09 0x214c3fb820e8d57) (w 0x24ee363832c8fef 0x205643c8815041d 0x19560fe86550d19 0xb3619682cd1181)) (q (w 0x1882346c0dd0989 0x149c2eb48c18be6 0x1b06360831e927b 0x175a49fc42b08ed) (w 0x248418f49418be6 0x1be63af86f89243 0x18724a1c35907d1 0x1b7c33e49458be6))) (q (q (w 0x21642a888548cfb 0x25262d085ba928f 0xfa41f1805d0149 0x243648687d89297) (w 0x2434286850910a1 0x25361d484c0921b 0x21fc4a7c40f10c5 0xc7c452876492a3)) (q (w 0x1aac18147658c8a 0x1aae3f980148607 0x1fce27f85030fb1 0x1f82452c5030fbd) (w 0x25563f289538a36 0xb4c07a49578a06 0x256e28187dc92b3 0x6624aec5030fa1)))))) (q (q (q (q (q (w 0x149c2ea495f89d6 0xa1447481ae92c3 0x13c4189819e92c7 0x259e210847692cb) (w 0x7d411449698932 0x8e411e85bc8453 0x1f7c0a887c292d7 0x1dbe387876e92db)) (q (w 0x187a4b7c681035d 0x16f24b8c5230a4e 0x196439e497386fa 0x25de2a9838292eb) (w 0x25e613482770af9 0x1d44395c7670e55 0x25f61ae83e892f7 0xc324bfc5430b79))) (q (q (w 0x23842da498184a2 0x1d1e3aa874691c3 0x16ea3a1c7670e85 0x16042dc47678b02) (w 0x26161ad83e89307 0x218a4c3c4030f05 0x1d6a4c4c81d0432 0x26362b6898b8e56)) (q (w 0x16aa4c7c6ad0ea1 0xc41f449918a4a 0x26563ab86469327 0x265e0fe80070d06) (w 0x1d124ccc5df0fcd 0xa242dd47458ebe 0x267612882869337 0x22224cfc37f0081)))) (q (q (q (w 0x26643f449a185ea 0xa0c34b831e9333 0x1a4d1c28f0d2f 0xf9a323c6490c8e) (w 0x177c2e746498752 0x1a663af8698934b 0x1eba4d3c44909f5 0xc324d4c2f305ea)) (q (w 0x140442548fd91fa 0x26b628088189357 0x21024d7c5011099 0x1ad24d8c4fd0a02) (w 0x1604318465d8cba 0x1e824d9c5770d6b 0x86429a49b585e6 0x26e6356875a936f))) (q (q (w 0x26ee02f80610afd 0x15fa4dec3a707cd 0x20fa4dfc05b00ba 0x23c41d389c189fe) (w 0x100c42449c38a02 0x271e2ca8578938b 0x1f5a32cc6590d7d 0xe9c35fc5010a06)) (q (w 0x177431c49c991ee 0x196632c873c9397 0x1e5239ec5950c71 0x100c3f149cd8a06) (w 0x274628187d2939f 0x24d24e9c2b10ba1 0x2756260893589ca 0x524e0c5011381))))) (q (q (q (q (w 0xd341f1495d92ba 0x2766228860893af 0x272e2e585811395 0x1cba4edc5030fc1) (w 0x2776358872f8e7e 0x277e31f82d90c71 0x15c24f0c2b10615 0x277418649e384a2)) (q (w 0x1d7c39649e58ae2 0xc344ee856e93cf 0x27a6225843493bb 0x1e024f5c51b0ae5) (w 0x197418449ed83c2 0x27c62a985b693df 0x247234cc6990e59 0x26c41ea80a309fa))) (q (q (w 0x24762c0856c8e5b 0x218a4f9c2890b79 0x13f443249f589fa 0x27e622a863e93ef) (w 0x1b9a4fdc2f5135d 0x27f636386e78eae 0x1b1c36bc7570dad 0x213a4ffc32d072a)) (q (w 0xe9c2644a018bbe 0xa44147878a9407 0x281e2c18630940b 0x11e24c5c98b0c61) (w 0x10a42644a09869a 0x1c763aa871c9417 0x14ca3aac8e10509 0xcea34dc2810d36)))) (q (q (q (w 0xddc23b48e1889e 0x1592507c363141b 0x28462db85bb0482 0x1312509c35b08f5) (w 0xcea50ac33b089e 0x16044cd4a1786ee 0x286e1e384c49433 0xa9250ec4490675)) (q (w 0x15b2152c2a7040a 0x150c31242a79396 0x26364c68630943f 0xfa2510c72f0ae1) (w 0xa41f24a238376 0x1e663cc8014944b 0x197e32f875b0c61 0xcb400389950d8d))) (q (q (w 0xaac15789968d8f 0x18d416c860c932b 0x7fe0ff8014944f 0x16fa514c5430c3d) (w 0x114431c4a2b8512 0x28be2808846945b 0x1462518c37706c1 0xcd427c46c18d82)) (q (w 0x10a423b44f789ee 0x23be45788ee89f3 0x1314519c4550ba9 0xe9c1f14a358846) (w 0x2836506847a946f 0x6aa50dca1b0991 0x146251cc50d01fe 0x1be43b448bb9176))))))) (q (q (q (q (q (q (w 0x28f632284b31477 0x1b1a51fc4fd09a2 0xc32520c387071e 0x1841d84a43922a) (w 0x1822522c4c50982 0x16aa523c2d50ba6 0xc142e845ab879a 0x197c37b4a498ae6)) (q (w 0x11bc22d465f8966 0x177430c446f88e2 0x160c2b646f78a86 0x9c1bd80429497) (w 0x293e2a885bc949b 0x294620884090d8d 0x16aa529c28912fd 0x29562de85b704e6))) (q (q (w 0x295e37d870f11cd 0xeba52cc1510355 0x10a52dc33b083a 0x8e06180bf0046) (w 0x12da52ec35908f5 0xac4a54a5f89a2 0x18446a4a6187d2 0x298e488851891ab)) (q (w 0xe5c32986b70db9 0x166c2bb46dd800e 0xf9a533c39d14cb 0x155429d4a698736) (w 0xcb2536c22114d7 0x1462537c6d107e2 0x1a405d4a71892a 0x8a253ac09714e7)))) (q (q (q (w 0x1dbc37a4a778472 0x1a04454476f8c8a 0x29ee384851894f3 0x22ea53ec7690c89) (w 0x134445d4a7f89c2 0x1d743af87689503 0x1da6315875d8c8a 0x18b2368c6d10659)) (q (w 0x88c5354a838eb6 0x18c2535c20f0b5a 0x2841f54a858d4e 0x2a2604c83e6950f) (w 0x191237ac70f0de9 0x19743b8476d8eda 0x2a36322830f1517 0x11da354c6c50d51))) (q (q (w 0x22ea362c4730062 0xb41f14a8f83b2 0xd6c5124a9187ce 0xd8c2394a259426) (w 0x2a441b24a938d8a 0x4340d54a9587c6 0x2a663b78462952f 0x119254dc5450a5d)) (q (w 0x189254ec70b0de6 0x88429d4a9f8ab2 0xae42eb4aa18ab2 0x1b2c1964aa38bee) (w 0x14ec01983608d97 0xd742a04aa58a72 0x14e44678540954f 0x2aa62a8861c919f))))) (q (q (q (q (w 0x15f2555c5f30c71 0x57c1874aad9146 0x2ac61ce8a94955f 0x1762559c5dd0c5d) (w 0x12da55ac5f70572 0x4942544ab782be 0xcb255cc47308f6 0xb5430646cf8d9e)) (q (w 0x153a55dc5d50bb6 0x8c629785350462 0x18824fec9fd0659 0x1c3c37d4abd8942) (w 0x2a2e54586448df7 0x116a55fc5430a5d 0x2a2c185445b81e2 0x2b0627286389517))) (q (q (w 0x15e42bb8063075d 0x2ab61d58aac9587 0x12d2562c3a71529 0x16e251dc6451476) (w 0x95a563c2890a86 0xd642394ac984d2 0x2b362a885b69597 0xb0a4acc0d512b1)) (q (w 0x7d411342c383f2 0x18262938608844f 0x95a305c5270c15 0x7dc12c425783ee) (w 0xb160fc82c484b3 0xb02303c5270c0d 0x7e415f42c183f2 0x1836293860c857f)))) (q (q (q (w 0x158a2d4c5250b51 0x148c2b345638a46 0x16b629285ac8acf 0x23da2b2c5230ac9) (w 0x149c4ec472d8e5a 0x291e2938a4693b3 0x2b22513c455144d 0xc8c1cc4ac983f2)) (q (w 0xe5e19183968733 0xad21cac3230729 0xc9420d42b583e2 0x105e19284168837) (w 0x87220cc3250831 0xc841a5421d83da 0x147e0f9851e8697 0x148228ec1f30a39))) (q (q (w 0x24943f9452183e6 0x25a608c8968924b 0x25da03ac07512c9 0x14244544965869e) (w 0x25de27e8a5e9153 0x1a8a47ac50311e9 0x203c18146a383e2 0x1b7619186dc8607)) (q (w 0x2a02520c3231481 0xc945284a5f89fa 0x29ae0068a6a94a3 0x1a328c651000d) (w 0x192c00346538ca6 0x193632680068c97 0x7f2003c64f000d 0x1a140fe464f8d06)))))) (q (q (q (q (q (w 0x1a1634381fc8d07 0x7f2343c68903f9 0x1a5413241fd8d16 0x1a26364832c84cb) (w 0x1912196c6cd0659 0x1d7c33946458ee2 0x99639f82648ce7 0x1c4a33ac70f0ce9)) (q (w 0x1d5c369468b8eae 0x19963ab86648d2b 0x1a3a336c7570cd9 0x1d6437f468f8eae) (w 0x192e3ac864a8d93 0x1a22341c7590d05 0x1d3c32646898eb2 0x1a163a786848c9b))) (q (q (w 0x1a365c74f0d95 0x1ce434340078e72 0xcb639c832c8d0f 0x19aa331c7050cc5) (w 0x1c14337466b8e0a 0x1b3638286da8cdf 0x1942369c7050dd5 0x1c1436746518e0a)) (q (w 0x1a9635b86a48d9f 0x52329c6b70ca5 0x80c00a41f583ea 0x7ae0f580148407) (w 0x520fbc1f70029 0x80400a41f983f2 0x1ade3f780148403 0x5236dc7d10029)))) (q (q (q (w 0x203400a46eb9002 0x1c1640480148dff 0x52387c7b70029 0x201400a47139022) (w 0x563bc80148e73 0x83a006c00d041d 0x4c10740118022 0x83e193851e8027)) (q (w 0x148228ec3270a39 0x112c523451f864e 0x1cfe2938a268a43 0x29aa3a7c50d152d) (w 0x89415f47578a4a 0x8142b285bc8eb3 0x28443afc99104e6 0x1de60aa830a8ee3))) (q (q (w 0x1ede008800d03f1 0x175a3e8c3c707cd 0x16ea3f7c43301c6 0x16845084801879a) (w 0x151c2a488c2900b 0x20261d184c68a93 0x2a52406c1510615 0x112451948118736)) (q (w 0x175c22585da944f 0xf7c33e81ac9467 0x29ae02e83b2948f 0x2642540c3e907c6) (w 0x2a5e2db85bd04e6 0x2b3e31e82770b51 0x6bc08581050ca5 0x2b4e1c283e695a3))))) (q (q (q (q (w 0x5543188917096d 0x17d4554491789ae 0x2a16542831e95ab 0x6aa56bc0dd0865) (w 0x194c37646818d02 0x2b6620385d88ddb 0x176a56dc2ff0d45 0x230a56ec2a9080e)) (q (w 0x154452a4adf849a 0x16041448a8495c3 0x15442db8a858b7a 0x155413782a095c7) (w 0x16842db85bb0c7e 0x2b9e1af847a95cb 0x18ba520c4151481 0xe3432f4ae98eba))) (q (q (w 0x1d9c3184aeb8b06 0x172c2b5862a95db 0x18ba2b5c9390966 0x9b42d64aef8b8e) (w 0x2bce2bb857f15e3 0x1cd257ac6cf0e4d 0x152a39ac58f0d9e 0x292a57bc6830e4a)) (q (w 0x177c28d88b312f6 0x16342c588c292f7 0x194c36a834a8b17 0x292e56786388b1b) (w 0x17fc31c4acf8bfe 0x2bee203847695f3 0x182257ec2d90c7d 0xb423d4aff85b2)))) (q (q (q (w 0x18e457f863e9603 0x2c0e1e3857695ff 0x1062582c1d70d81 0xe3451e441993fa) (w 0x28f611b854a93fb 0xcea583c11f08ed 0x18fc584c4ef09e2 0x16ec137863e9617)) (q (w 0x17e420f845a961b 0x2c3e32a873688b7 0x2bfc516c44f1459 0x11cc06e84369623) (w 0x2c561a98b1388f2 0x14e22c7c7330b1d 0x2c5e1a987338aa6 0x16da58cc33115fd))) (q (q (w 0x47c23c4b1b86f2 0x2c7e1a98478963b 0x2c861af82250a81 0x1752591c2cf0bdd) (w 0x88429f4b25883e 0x2c962fc8b24964f 0x11e2591cb230c31 0xd4c29f4b29824a)) (q (w 0x2cb62fd85d69657 0x2cbe2ca85a11489 0x118c23380cb0835 0x2cce0b584c69663) (w 0x5bc59ac3ad098d 0x2ce60b584c4966f 0x138a51eca3d0c31 0x1752380c6cb0e02)))))))) (q (q (q (q (q (q (q (w 0x34420b4b3b880e 0x15da20bc5cd0b96 0x2ea59ec5970742 0x78c05d4b3f8796) (w 0x2b9e0978ae69683 0x1ca25a1c55311fd 0x241c28c4b458caa 0x14fa5a3c62f120f)) (q (w 0xd4c2a98a0d05d6 0x2d26134825685d7 0x9125a5c16f1415 0xde429d4245807a) (w 0x2a7428c4b4d8a82 0x2d3e16c860c953b 0x2d462bb83c71585 0x23fa5a9c35f08f1))) (q (q (w 0x39c0724b5586fa 0x131c070843496af 0x2d6e1be8a9696b3 0x2d761d7800f0865) (w 0x118a5afc34308c5 0x18543174b61880e 0x17a417f858a96c7 0x2d96318862f0bd6)) (q (w 0x260a58ac3311629 0x154c54b49838a86 0x101c2e74b67865e 0x2dae1c284c696d3) (w 0x131a5b6c5a115fd 0x3c0708b6f8762 0x1d325b8ca45086a 0x139c19d4b738caa)))) (q (q (q (w 0xf345784b7589d6 0x2d4a578c5770afe 0x16545664b778256 0x2dee1aa847896f3) (w 0x89a314c6290ad9 0x168431c4b7d8066 0x101c1c282a696ff 0x14e2153c4c5098e)) (q (w 0x18825bec53b16fa 0x2e0e45d8b8188fa 0x2e16209810508d1 0xcea5c3c5970aed) (w 0x125c19d4b898ab6 0x17c12b4b8b8936 0x2e362bb857f0b3e 0x2d4a5c7c5570a71))) (q (q (w 0xddc5524b91825e 0x128419d4b938a72 0x15443124b958946 0x2e662ad8624972f) (w 0x18fa5accb590981 0xcea5cdc59d12f2 0x5b42624b9d8b36 0xf5c3148416973f)) (q (w 0x187a314c2310686 0xe845324ba18c02 0x1dac3a385ca94cb 0x2e962a185329747) (w 0x18fa5d3c2d90c15 0x2eae2ce8ba98626 0x52a5d6c55d0c49 0x99c1504baf807a))))) (q (q (q (q (w 0x158c103860a9763 0x10362068a409767 0x1dbc520c40f16bd 0x2d7e2fb86208edf) (w 0x2aaa5dac42f0bb5 0xa742df4bb7926a 0x2eee13b863c9773 0x13025dec0fd0355)) (q (w 0x2aaa5dfc3cd0792 0x2efc5c54bc189d2 0x2f065c58bc10852 0x2aaa5e1c5a30c75) (w 0x24d45e2c33b0b42 0x1fbc2ea4bc78846 0x2f261ce83e28fdf 0x12cc465c3851195))) (q (q (w 0x2f2e377890f08c6 0x14e25e6c5970675 0x204419d4bcf86b2 0xddc54a4bd18942) (w 0x111c4634bd387c6 0x2f5e1cd8b5897ab 0x128c250839d0675 0x2f6e1d583e297b3)) (q (w 0x11e25eec26d04ad 0x1882456c35b115a 0x2641f54bdf8bfe 0x24ec36b839697c3) (w 0x174416585f0872f 0xa742dd4be38b96 0x2f9e1d483e297cb 0xcea5f4c29b0ca9)))) (q (q (q (w 0xcd45eb4acf959e 0x24d457c833a97af 0x2fae027839695f3 0xd2a5f6cb75098d) (w 0x2fbe23284630042 0x2fc6198834d1625 0xeac5f9c8a30afd 0x2d5451684a497eb)) (q (w 0x113c5ea4bf78b2a 0x2fe61a783e297ab 0x2e1a5fdc3a71199 0x177c3174b87873a) (w 0x2ffe19884f497fb 0x6ba5f4c29717d1 0x103c5e54c01821a 0x300e16486a29797))) (q (q (w 0x14ba602c4270675 0xac1134c07867a 0x1b3c3a585ec9813 0x303603c83e89817) (w 0x1312607c3c711c1 0x1bec25b4c1181be 0x2dcc2f64c1391ce 0x30561d583e696e7)) (q (w 0x305e216812908ed 0x16da60cc5f50ba9 0x15444668c1b8792 0xcec2ad8a96983b) (w 0x30862168476983f 0x1752558c32f1561 0x28b419d4c238846 0xfa2612c59516aa)))))) (q (q (q (q (q (w 0x29ae1ac88cd14d6 0x309e19783350949 0x1292614c10d1151 0xd345404c2b86fa) (w 0xf243af4c2d865e 0x30be16882be8ebf 0x284260dcc1b152d 0x16542dd475f8ebe)) (q (w 0x30ce1e38a1c9863 0x175a61ac6cf0e95 0x150c54b4c378552 0x30ee1ca856c9873) (w 0x15ca61ec4250989 0x8945534c3f84a6 0x31062178b9e954f 0x2b2a621c447086d))) (q (q (w 0x31161ac847901ba 0x2972623c2390a7d 0x233a624c0e101b2 0x2db2625c53906fa) (w 0xd3c5c74b6d866a 0x15544b5853a971f 0x313e11c8226989b 0x187a628cc3517c5)) (q (w 0xd441f44c538ab2 0x315e207846498ab 0x6f258ec8af1639 0x103c2314c5982ce) (w 0x3176489830c98b7 0x317e214834d08e5 0xcbc1bb8b551501 0x318e300862098c3)))) (q (q (q (w 0x18ea632c3cd0c75 0x19741864c678bf6 0xcec1e685b698d3 0x16dc30d863898d7) (w 0x11443054c6d8b42 0x17ac2f4858a8c17 0x31c61fd86d098df 0x7d2639c1550969)) (q (w 0x206263ac02f01ba 0xd6c23c4c7787ee 0x31ee201877a98f3 0x206263ec4d10d81) (w 0x110c1664c7f87ea 0x60411982610786 0x59c3f641818306 0x9861fa88248307))) (q (q (w 0x31ea166c3f70ef5 0xf8426443c3813e 0x20a2221c42b08f6 0xf0c63f4c818602) (w 0x125408f879a8787 0xfaa641c829126e 0x3216509835b097e 0x60a643cc7f1049)) (q (w 0x31ec412418382d2 0x322606686a298f7 0x322e0ab815b0ca5 0x193a646c2cf0c5d) (w 0xc7a647c28b051a 0x57432848fd91fa 0xf042c94c9182b2 0x2c162698b049927))))) (q (q (q (q (w 0x3256145828d03f9 0x207c00980110fd9 0x313e0158c4e992f 0x175264bc00d192d) (w 0x10ca64cc451088e 0x12c36e4c9b888e 0x131c07084c0993b 0x3286188863c993f)) (q (w 0x2b5a651c38507bd 0x24442594ad7888e 0x30d459149118a32 0x325e40f8c96986b) (w 0x2ec05f823f1499 0x67406981a0994b 0x90c1c08022994f 0x9cc31f4ca98186))) (q (q (w 0xdf419d4cab84de 0x32be64c8b93195b 0x6b2658c1551301 0xcea659c1530a12) (w 0x32de48d8cb5869e 0x32e65c582f70fcd 0x1afc1cd88af139a 0x140c4ad87f311ee)) (q (w 0x1afc46687f29977 0x32fe05283e6997b 0x22f2660c0d912b9 0x1f9c28d89990a22) (w 0x22f626088f68a23 0x53c4c089b9140d 0x26e457889da9373 0x1fa445e84cb0992)))) (q (q (q (w 0x1f8c47b895b13aa 0x22f635f87f313ae 0xf924dcca890d7d 0x23da1f2c35b013a) (w 0x2b1c2974cc38992 0x247c38f89570506 0x9444c086b10bb6 0x276a563c8a50ad2)) (q (w 0xcec1e68ac7171a 0x37c23b84c1089e 0x1e4661814f01b2 0xf8c1f3833d069a) (w 0x23dc4ad842b117a 0x22f63f986bf119a 0xf9445e89b912b9 0x237245ec6bf0fe6))) (q (q (w 0x79465248dd86b6 0x18f4508827700ee 0x11dc5c584510ebe 0x10ac25e80d902da) (w 0xcec4b489c906b2 0x256c1cd83e9069a 0xea43f988dd12ba 0x1de35f88f7117a)) (q (w 0x1d7a4dcc9350989 0x113c22a8ac78c42 0x27241cd833b098a 0xd3403b89b906b2) (w 0x23744ae842b07d2 0x1fcc35f88bd0752 0xc6a03bc95b11ee 0x1dc1f0847b0252))))))) (q (q (q (q (q (q (w 0x1fcc46e895d0856 0x1afc47b88bd0752 0x33162ed87e480ef 0xe6c3f98cb908e5) (w 0x256c47b86bf117a 0x4a4097895c9973 0x32e44e84cc78fe6 0x11ec24e89cd198e)) (q (w 0x23dc45e83a908e6 0x32e63f986bf069a 0x2572664ccc713a1 0x32e42158ccb91ba) (w 0x1afc47b83a90fe6 0x32ec6644cb9917a 0xea43f9847308f6 0x15ca664c6bf11ee))) (q (q (w 0x14bc38d89e704a2 0x276c59289570a8a 0xd643ef471b8fe6 0x11dc24b87e70e36) (w 0xcf41ad895d01b2 0x24d420e84c51992 0x1fcc4ad8cb90676 0xea41cd89c9070a)) (q (w 0x1f8c35f88f7117a 0x14443f2471b80ee 0x37c23b85db1716 0x2632288c42b01b2) (w 0x28d44ab84c50996 0x257419d842b0a22 0xd641ad834d114a 0xe143f9895b067a)))) (q (q (q (w 0x1afc47b83a90736 0x1f8c38d87e90b06 0x22f44e489db00ee 0x1f9c4bd8cc4931b) (w 0x11ec23e8b8b01b6 0x2aea65cc42b08e6 0x25ec3f28429146a 0x25ee3f487e7092a)) (q (w 0x1fcc4ad8cb91995 0x23dc1d4839b070a 0x22f44e489db0d7e 0x1c6c3f480770fc6) (w 0x2e2c625471b931a 0x256c46e895d188a 0x2292622c6bf0fe6 0x1dc4c68c450e36))) (q (q (w 0x1afc45e839b0752 0x2d6c3af407791ee 0x1fcc2398b8b0e37 0x1f8c35f83e312b6) (w 0x14a403b87770806 0x22941cd83e2914b 0x32fa452c8f70d7e 0x1fcc452835b00ee)) (q (w 0x235466148bd8d7e 0x25ea45ec8bd0d7e 0x115456387e30c42 0x14a44ed84bd089e) (w 0xcec4b489cd070a 0x25744ad834d0736 0xd6c47b88bd0752 0x12f635f87f3114a))))) (q (q (q (q (w 0x11dc3f18b8b0ebd 0x12f426280d90a22 0xe6c19e852913b6 0xea44ae895b069a) (w 0x22941ad88f7117a 0x188225ec6bf0fe6 0x23e2288c6251766 0xa2429787210d42)) (q (w 0xf3452a85bb0a86 0x23541f384c700f2 0xd344ae833b073e 0x276c4ad833d06b6) (w 0x10a44ab841d0856 0x1afc3f988f7097a 0x257438d88ac8e43 0xf8c1cd83a9183e))) (q (q (w 0x1afc47b87f312b6 0x107421585290e42 0x12f63f988f7097a 0x273a38dc5dd0c45) (w 0x12f603b8777097a 0x1fcc1ad8bf512b9 0x1c862158a370d7e 0x229647b86bf0fe6)) (q (w 0x113c19d8bbf0aed 0x23544ae80d908ee 0x28942648a37069a 0x12f44e488a5118e) (w 0x23dc35f87f312b6 0x28dc1a689d4897b 0x1fcc4ad89c90e42 0x1afa390c8f70d7e)))) (q (q (q (w 0x24d446b48a587c6 0x22941ad834d12ba 0x10ac25e86bf12b6 0x1f9a452c8f70fe6) (w 0x22b424d88bd8602 0x25741a688ef139a 0x22941cd83a90676 0x1fcc4ad842b083a)) (q (w 0x11da452c8f70d7e 0x332465d835b1982 0x1fcc4a684c1098a 0x252a46bc8f70d7e) (w 0xd3450683e90052 0x9442c089dc92bb 0x331c4ab8477145a 0x53c19d89d1164a))) (q (q (w 0x26e41cd83a911ae 0x256c4ae89d5126a 0x23dc03b86bf0fe6 0x229425e872113b6) (w 0xcec58b8c4a80ef 0xd644ad839b1716 0x107435f80770fbe 0x11e225ec8f70fe6)) (q (w 0x2742390c47318ea 0x1f9c4e68cc705ee 0x12f45c588af14ba 0xd644ad85410e42) (w 0xe6c3f980770fbe 0x32f435f88f70752 0x1de28180770fbe 0x7e225ecc4308f1)))))) (q (q (q (q (q (w 0xb5415f46bf81b6 0x22962ed85d50fe7 0xd8a46bc5890c59 0x283c23d48f786ee) (w 0x176a4adc42b12af 0xb542ed495d8852 0x176a4bdc4290baa 0x25ee214897b057e)) (q (w 0x1fea4c6ca1b1429 0x89a4e4c12b024e 0x273629c8541047a 0xbcc435849f0f45) (w 0x6ec23c89cf85ea 0x274618c881d07d2 0x276e50883c907cd 0x273e18c89cf1039))) (q (q (w 0x1fec07a81690379 0x112c06b82db0e5a 0x1e8c08f8b07028e 0xc6440e82f30c42) (w 0x23c44e789d106b6 0xbd443580771362 0x1cb603b8319103a 0xc7a4e7c1d90f45)) (q (w 0x39c0a341d583aa 0x1cb627e872c93a3 0xd6c509844708f1 0x283e051897c93bb) (w 0x285623b8a0d1319 0x28962bf8bdd0aed 0x1a5a34cc6990ae1 0x6e403b4a5584a2)))) (q (q (q (w 0x2c745c589a88373 0x944517857f0742 0xa3c34b8077048e 0xb43bf847903b6) (w 0x210c03c872d0136 0xc644d684ff107e 0x28ba563c50100ee 0x76c4d182510afe)) (q (w 0x25c02e805b0efe 0x1e4396842b0d56 0x140403b84ff107e 0x210c3968a15158e) (w 0x6e427f8501107e 0x1e620dcc0770376 0x1502517c7a1024e 0x6ec03b4ac786b2))) (q (q (w 0x52c1a6804096b7 0xbd4389849f08f2 0x28c49281ff013e 0x2843f680770142) (w 0x2d6c03b81b90146 0x28c05087990632 0x215a492c0770372 0x268c12382510afe)) (q (w 0x31161bd81449767 0x2ece03c83e11765 0xf8c1d38a5510ad 0x76c5d98781051e) (w 0x24940b884430f02 0x27c03c84ff0e5a 0x24965ad80770372 0x110c52ac9b51035))))) (q (q (q (q (w 0x13fc39681710632 0x4e45ad80770372 0xbcc3f64443924a 0x28c050831916b7) (w 0x6e4492844300ee 0x51c20e80f48373 0x1e64389849f160e 0x1fb410182f305ea)) (q (w 0x11e4013814a8887 0xbd43cf89af093e 0x110c64289ad05e6 0x5cc0b583190a02) (w 0x1dc0dc872d037a 0xd445e8814a8887 0x26d41f4835d004e 0x242c42989c11266))) (q (q (w 0x206c39681bd02e6 0x110c03b831909fe 0x6e44c944438372 0x2704324890b1382) (w 0x110c0dc84ff0e5a 0x28bc3248b5a924b 0x192409684ff023e 0xbcc3cf49af8256)) (q (w 0x26b408f850116b7 0x4b439681b9135e 0x110e2218077124a 0x2952492c3530675) (w 0xc640de8127022a 0x1dc0dc844302e2 0x27320dcc4ff0e5a 0x8544cb444386b2)))) (q (q (q (w 0x6cc03b472d8436 0xf3427a49af8372 0x187a52ac63d0c76 0x15f25d9c2c305aa) (w 0x6d403b4bd18b02 0x19243cc4c858372 0x1e9450a842b130a 0xd3458e4cb98f46)) (q (w 0x32ee1f3839b0676 0x32ea65ec97110ed 0x32f44c38a15083a 0xbcc17a8cb903c2) (w 0x26bc0dc8077036a 0x19243f6498789fa 0x13f440e81270256 0x32e603b8319130e))) (q (q (w 0xf9c21583a90fd9 0x207465c8a15130a 0xc6427e8987103e 0x173a4c3c077135e) (w 0x1a841404cb98e8a 0x32f627e87829977 0x6e2660c4fd0f45 0x2f3c4374cc3836a)) (q (w 0x13f440e4cc58a46 0x332623583e8998f 0x3302665c4fd10cd 0xcec4ed849f05e6) (w 0x331c4a189871996 0x24a46648a0d0632 0x125c4d449db80ee 0xc6466389db0932))))))))) (q (q (q (q (q (q (q (q (w 0x78466049db80ee 0xc7c14782f3197a 0x32f603b81b9037e 0x187417a84fd10d5) (w 0x1ae438c85330a86 0x1c6610c844b197a 0x94414485430d35 0xf244fb85bb0b6e)) (q (w 0x1c6419d83e7073a 0x11dc23c833d069a 0x250c4fa821913b6 0x1dc18c8cc71252) (w 0x265a34dc9871996 0xe142b94719864e 0x6e40da869a9253 0x2824493469b80ee))) (q (q (w 0x1ff450a841d1992 0x14942db887293b7 0x276a4faca150a46 0x27d4215864914d2) (w 0x261c34d8c85130a 0x1404421469b935e 0xdf41bc8478930f 0x1dfc0f08b5a935f)) (q (w 0x127c3cf49db851e 0x17744fd82f30c42 0xc7a3a1c7430b9e 0x276c3a189f78d72) (w 0x26b40df85010562 0x10a44d584070632 0x6e40d98987142a 0x330c34d89b100ee)))) (q (q (q (w 0x18d45d3450180ee 0x1d0e2ee86208d37 0x11ec23b802d11ed 0x261e1b5853291ef) (w 0x26ae015802d0a81 0x11ec23b83531319 0x26c64d7833a935b 0xcea4edc3e11449)) (q (w 0xa3c18f49fb92e6 0x1dc0db85009413 0x13b426345018372 0x270c1f34a6982d6) (w 0x1a5c12888571387 0x14044e081b9037e 0x270c4e04b5b8522 0x27c5ad49c38a02))) (q (q (w 0x270403b84030f02 0x4d25adc4ff0a02 0x1c6209ac009001e 0x11c06682ab0b0a) (w 0x15c42b9801b0426 0x1cac140830d0612 0xc7c35c88b10d5a 0xf9c1c283191036)) (q (w 0x9443fa89c1037e 0x2d6c03c89c310ae 0x1dc0dc84ff0522 0x112421a4b5b8a02) (w 0x140427f8858974f 0x251c2dc4c8596b6 0x146c2c082891262 0x1ae42b98571063e))))) (q (q (q (q (w 0xc2435886ad0e5e 0x1ac642d82b1037e 0xc7c14789ed1369 0xc6440d81b9037e) (w 0x242a498c50100ee 0x28d4217833b18aa 0x1ab418482a90bb6 0x94435889310d72)) (q (w 0xe6c1d489c310ae 0x6dc42983e7070a 0x27040d983191036 0x14044788b5b190a) (w 0x26e203bc0770372 0xfa20d9c33b0846 0x1da0dbca9706f2 0x154429d407789fe))) (q (q (w 0x13fe15583088373 0x140608a811b0ff5 0xd92358cabf0c39 0xddc1b248f186f2) (w 0x26d62ad85b69263 0xafc1068cad0c3d 0x175407186211383 0x18ea4e1c5f30bae)) (q (w 0x270a4f6c59b185e 0x38c4f686211932 0x270e2f985d70baa 0x175c2ea80e31381) (w 0xf242bf49c19932 0x11ac1b049ed8af2 0x2afe0048bf5139a 0xafc5adc20904ad)))) (q (q (q (w 0x165c2b18abf01c6 0x27b415f8207065e 0xe9412b4abf81c6 0x82430f8abf0aee) (w 0x38c4e089ed057e 0x1dda4e0c5d70baa 0x1dfa55fc0850126 0x321655f87d70106)) (q (w 0x1192656c09312dd 0x1c40614cbd821a 0x330e1fa87d69983 0x331e42283f510f9) (w 0x332e3eb81510f79 0x33363f181510f8d 0x1f8a667c5990af1 0x27043104cd19986))) (q (q (w 0x21f41a183de9383 0xa442da4cd39092 0x335e19a87ee99ab 0x2bc42bb84c70b5a) (w 0x191266cc06300be 0x3437f49ef93de 0x209266dc8750022 0xfd44394cdd8b76)) (q (w 0x4436d4cdf9086 0x1f7400987dd001a 0x338e345851e99c3 0xd82672c3f90eed) (w 0x11242194ce7969a 0x27e64fc860899d3 0x12ec5ddcbbb0c71 0x27e43034ceb8a42)))))) (q (q (q (q (q (w 0x27161fb89c48c0f 0x27e626884d30f99 0x2104676c3f510cd 0x1f2c24a879299df) (w 0x21ac24a87a299e3 0x33d62ca85b899e7 0x33de32a8717041d 0x1e2a67cc42d12ad)) (q (w 0x286c1d84cfb87ea 0x108419d4cfd8992 0x34061fa879e99ff 0x27e43e084e110d9) (w 0x2806500884a93f3 0x2062681c5f30c75 0x146c4104d058686 0xe3c1c38a509a0f))) (q (q (w 0x16a61e685a89a13 0x2b62685c03d0181 0x33ec3bf4d0d8bba 0x160c3f049c5938a) (w 0x18ec2d4863c99f7 0x343e1368ce08b53 0x8c2688c16f098d 0x27436d4d138686)) (q (w 0x15142da4d158132 0xa7414f8ce09a2f 0x346e01f81449a33 0x16f42d1823919c1) (w 0x2bf439e4d1d8b6e 0x15442dc4afd8b2a 0x348603081749a3f 0x2a3a691c7470ba1)))) (q (q (q (w 0x165431d4d2580ee 0x2eb46318ce09a4f 0xbf41a088c29a53 0x1c7c2b7852f049a) (w 0x1db445d83bf13ce 0x25543d981d114fa 0x10e431e8c990622 0x2e5419d87d90f2a)) (q (w 0x18e42c085a11716 0x11f43ea87cf0fba 0x156c03b82c70a86 0x1f7c30d873d0fc2) (w 0x266c58241d18aa2 0x1f6c3d9833b0b42 0x74449a8b09089e 0x15742ad8ce100ee))) (q (q (w 0x746694847d0fba 0x94453e89e70add 0x16043ef807712aa 0x17cc2db8d1d0a76) (w 0x74447f87e10c3e 0x12da0e8c1d11742 0x24e4378499b871a 0x2c4c00583629a3b)) (q (w 0x1dc63e4d29886e 0x18845c58c9a98fb 0x34ae1e485d701c6 0xc32696c4e90c71) (w 0x22c43568283008e 0x9442b748b184a2 0x34c630d85d69a5f 0x1f8c2bb839d1985))))) (q (q (q (q (w 0x34c431085f50676 0x13443ed4d318fba 0xdf41bb85389a67 0xafc0078a249a6b) (w 0x17dc6708d378442 0x1b6a69cc5d50bb6 0x336607185d319b2 0x34e420380771531)) (q (w 0x15dc2cf87d908fa 0x1f7464c833b073a 0x175466c85d69a77 0x186c69d853a99b3) (w 0xe742bb859b19b2 0x1f7464c833b170e 0xd3c1ae8359067a 0x34ee54f8ce099b3))) (q (q (w 0x2fd436d4d3d8bee 0x34f42eb80e31a7f 0x301266cc35d19b2 0x9542bb86db073a) (w 0xd743ee8cd904da 0x109c36d4c05869e 0x15fc4f683ab0676 0xd3c1ae87dd180a)) (q (w 0x33662ac853a980b 0x167c69ccd3919c2 0x17dc19d839d0aee 0x1f7460285d50bea) (w 0x12245f5459f869e 0x118c25984b50902 0x18ac3ad86ef121e 0x24340cf87b309ae)))) (q (q (q (w 0x1f5421780e10fb6 0x183416c84070fb2 0x10bc06b87ef0bba 0x166c3f48abb1a7e) (w 0x15dc2c083cd07a2 0x1f7419a83b7073a 0x12063f383d50ad2 0xeac2bf824713dd)) (q (w 0x108c213890d0db6 0x14ea244ca330552 0x9b467085551a6e 0x2fae2bb857f15e6) (w 0x150c3bc898f0c31 0x9ac0cf8b7d0f66 0xaa412b8ac9040a 0x333c6268ce08ef3))) (q (q (w 0x1de61d584850ef2 0x9e413b819f0f65 0x1fa42c085ad122e 0x8142b38b7c922f) (w 0x245c2bc8257131f 0x1b6c15e80df0ef2 0x24345f583850756 0x17f422c85f90fb6)) (q (w 0x12242ea88c70bba 0x120419d8a271466 0xd3c3ec859f0fce 0xcf43ee835906ba) (w 0x1206031825686bb 0xebc31f83351575 0xde41b089ad16a2 0x1204102826916fa))))))) (q (q (q (q (q (q (w 0x38c15e80df01b6 0x15d41ae87dd0016 0x5e44f7448980c6 0xd7424486db06be) (w 0x12261548063048e 0x167e1b0800b0865 0x1de61af842d0db5 0x231e19d83a10b3d)) (q (w 0xd5c561842f0db5 0x28cc3bc88c7065e 0x15d403184890bb6 0x1b6a244c35d0fba) (w 0x15d65ae842f075a 0xa441ef869f0509 0x26fc02b80bd157e 0x304436d469f870a))) (q (q (w 0x338411c869f075e 0x16542ce86330fc6 0x17542ed8abb05aa 0x2d340bc82110aea) (w 0xcc41a9835706f6 0xd743eb833d0fba 0x1a7e24489ed0af2 0x37c06d89ad06c1)) (q (w 0x333c2b349ad8016 0xd7c3ab8aa5040a 0x17f42fc89ad0db6 0xd741d684230baa) (w 0x1a7c19d8a330af2 0x26b63ee848913da 0x1fa42ee88b51505 0xd8420f8b250baa)))) (q (q (q (w 0x1f6c1d785070012 0x160434f833b135a 0x1f74244857913da 0x2faa244c35d0fae) (w 0x107c59285d50bfa 0x1f8a34fc3351466 0xcec2cb89ad87ea 0x1f7400483610d3e)) (q (w 0x12242bb835d0fae 0x1a7c5ce8aba957f 0x12242bb87dd0ef2 0x167c2cd8aba8d3f) (w 0xbdc3ca459f8676 0xb4c3e98ac98292 0x15dc13687570572 0x28cc64c83350afe))) (q (q (w 0xfcc1f78c3496bb 0x122c23186ef0ea2 0x101c22681490f2a 0x16542fc87e30baa) (w 0x10e464c8b5d0c4e 0x150c01380310b3e 0x1a7c3ec8aa506c2 0x1f743ed8507157e)) (q (w 0x1f5c19e85c10faa 0x12242bb87e706ba 0x17f42fc875687df 0xfce19a84230baa) (w 0x159c12080bd19c9 0xcec59e83d10fc6 0xd844d5802707e6 0xd743eb87dd154a))))) (q (q (q (q (w 0x12242bf857704da 0x17c34f43f387de 0x15fc1f783f31416 0xa2405e43ef8912) (w 0xfce1438281190a 0x1ddc1fc85bd0fc5 0x1a741f943f9817a 0x15fc12389bf00aa)) (q (w 0xd740bc837b0912 0xfbc5a6821106a6 0x34ea0bcc489144a 0x15d42bb857f04da) (w 0xd74197837706ae 0xfbe0bc85f70bea 0x27b42bb85591a1d 0xfbc19d88c7154a))) (q (q (w 0x17d41ae87dd0ef2 0x34e21f7c1790bee 0xfce0bc857704da 0x2df401982bd0db5) (w 0x2b3466844898a76 0xcec4f683f30792 0x17dc2fa835d0fba 0x81424443f382f2)) (q (w 0xfcc1bb85571a76 0x5e42fb83ef0bb6 0x175c15c89c087df 0x289464c88c687e7) (w 0x1b6c1ab85d50c42 0x17542eb877901c6 0x5e41ae87dd07de 0x167447d857886af)))) (q (q (q (w 0x175c15c8aa119c2 0x17521f7c5f31386 0x15fc1d687dd1a56 0x5e41ab82550af2) (w 0x122e2ab86248913 0x12242fa833b06ee 0x2a84670825513da 0x5e41ab87dd0572)) (q (w 0x3c2fb82be8913 0x2704244817906ae 0xfe2244c1790912 0x15467082390476) (w 0x15d21fcc7d704da 0x15fc4f6833b06a6 0xd5c004835d0fba 0x15d62448a330bb6))) (q (q (w 0x15dc4df835d07f1 0x33842ac853b00c6 0x17dc1ab857504aa 0x5e60bc84890bae) (w 0xd5e2cb85530675 0xd5c2b3832f15e5 0x175c51985f70bf6 0x15dc4e68ce10572)) (q (w 0x1f74004806304aa 0x5e429c8541047a 0x1f9a1fccbdd06bb 0x15d63e9848985ea) (w 0x34c22cfc35d16b5 0x174c30685570aa2 0x14e42cf83f90896 0x1d6436d469f82f2)))))) (q (q (q (q (q (w 0x175a3acc0e30eaf 0x189c1ae87590d3e 0x1a7e0bc85410b3e 0x1d5c00582bd1399) (w 0x132c31f47578a82 0xe1447386fb0966 0x101c13483f90aee 0x1a7c3f4842d121a)) (q (w 0x1d5c2ed842f0fb6 0x8f42cf8ce106ba 0xfe60bc85390a82 0x1b6c11282f50fa5) (w 0x1fa42f987e707f2 0x1d5c2eb85db0d3e 0x5e42a0835d0b3e 0x27340178ac886bb))) (q (q (w 0xae416987d30a82 0x33841c085fb0bae 0x16743f385671896 0x8f43ee83ef0b2a) (w 0x15e40bc85390a82 0xa4c3aa43ef86ba 0xeac05e8777190a 0x14e42a18757137e)) (q (w 0x15fc0bc85410422 0x175c1ae85790b02 0x159c19883810c1a 0x5e429c8541047a) (w 0x9e413982090fc6 0x15e41f789ed0b5a 0x18448b429386ba 0x113403b87db0eae)))) (q (q (q (w 0x289c51985d50846 0xa4c2ab833b0bea 0x14e43ee85ad0412 0xe144f6857902f2) (w 0xa4e1f7835d0afe 0x273401780251591 0xae416987d30a82 0x1f9c6708c991466)) (q (w 0xa4c2a88ccf06ae 0x14e42a0823d0fba 0x5e61ae857902f2 0x190a149c06102f9) (w 0x1db21aecb090626 0x304a1f7c51b118a 0x121c3d743f982aa 0x38c161459f890a))) (q (q (w 0x2a4a2e9c2d50ba6 0x1eaa321c47306f2 0x4943ec469f87ea 0x36c17387f28eab) (w 0x326420f84770baa 0x5e43f242e79466 0x6de19781b68eaf 0x16f23acc3b307cd)) (q (w 0x7045de47798aba 0x11cc1bc86248383 0x73c0ed87768fe7 0x231e077814c918b) (w 0x194a486c34f146d 0xcea48bc6d1010e 0x2e5446346058c0a 0x45408d87ec957f))))) (q (q (q (q (w 0x1c418a863e9593 0xe040a64af387a2 0x2b5a5adc56506fa 0x115434d4ad788da) (w 0x16ae29285aa8d37 0x2b225aec09f1a29 0x17e45604ac9823a 0x2ade2848ab69583)) (q (w 0x32f23dbc0130f6d 0x141462b4b9d8a1a 0x116e24c845a977b 0x2902479c50911e5) (w 0x126c58a4a418a0e 0x2e162868b8497bb 0x239a5f5c50d1801 0x7cc38c45038a06))) (q (q (w 0xd5e29283568e33 0x2aea3f9c49b0fe5 0xc9420c4c0192c2 0xe5e19183968833) (w 0xd723b7c5070edd 0x83455f435d8416 0x20461978810957f 0x2b42396c1ed0e59)) (q (w 0x1cc579450d8a1a 0x116e277845a80e7 0x2fc2568c50518b5 0x13f45824af38936) (w 0x27f628389fc960b 0x2f2a039c3cf00e5 0x18342eb45058a0a 0xa45804bcb9466)))) (q (q (q (w 0x2400581749603 0x301626584c482eb 0x14c2608c5451049 0xfdc3c84c138a36) (w 0xd0c2994c57909e 0x32162928ac298b7 0x16e629185250b71 0x32f642783431105)) (q (w 0x159a672c36308f1 0x14ba687c53b169a 0x24d44044d158b86 0x12042bb48098366) (w 0x2d142a644818af2 0x2d160518c548a9b 0x187a695c34114a1 0x27b42d64d3185b2))) (q (q (w 0xc5431e4d378af2 0x4400987129a73 0x150269dc877001a 0x177c42f4ce799ce) (w 0xe342b94d3d90b6 0x35061d38a909a7f 0x11da6a1c5a30b75 0xe040214d458896)) (q (w 0x1d563aa87949a8f 0x181e2d186071785 0x22325e1c01303e9 0x20a26a4c8910bbe) (w 0x11542884d4b8bbe 0x353621485d48a23 0x4426a7c4290d89 0x18826a8c64b0cce)))))))) (q (q (q (q (q (q (q (w 0xffc6374d539566 0x35565f486d098df 0x11dc23d837711c1 0x356609287949aaf) (w 0x2ff2602c4071809 0x34343174d5b8eba 0x1bec3ad8d0d896a 0x173a6aec8e7116a)) (q (w 0x15542de4d5f980a 0x358e1a187d69ac3 0x5e63f281790fc1 0x182e30f860b0c49) (w 0x359602f80631415 0x359e22e812b145d 0x1e9400880130f31 0x1ce26b4c7a5001a))) (q (q (w 0x21c40098011001a 0x4c00681f69ad7 0x4400686aa9adb 0x1f026b7c8430026) (w 0x6b44798d7182a2 0x94434c88f89ae7 0x35d62a88b7c8d33 0x35de29185250b6d)) (q (w 0x27926bcc5f30c3d 0x2bd42a749e584a2 0x35ee28d886295eb 0x1b126b8c15f1ae1) (w 0x3f43d04a1d943a 0x9444114d7d821a 0x5540af87b29aff 0x1e6c07f881a9b03)))) (q (q (q (w 0x343754d7d9afa 0x360e43780110026 0x15c266dc01319b5 0x19126c2c581070a) (w 0x361e10c8cbb9976 0x362641482191101 0x22626c5c4291429 0xcea6c6c37906fa)) (q (w 0x131450d8d8d144e 0x143c5234d8f8852 0xd0c04983de948f 0x7060a881c09b23) (w 0xc7a6c9c6bf08ed 0xabc1724d958522 0x16b26ccc0c71b2f 0xb3c0fe4d9b87a2))) (q (q (w 0x165c5ca4d9d845e 0x1d326cfc625159a 0xb2c15a85ed0d4a 0x1a962ee8b80856b) (w 0x23e4411821910f5 0x3c15f4b81850a 0x2ec11f82a29b43 0x317425b4da3817e)) (q (w 0x9e413980be98bb 0x57c04181ac9b4b 0x36a6361831e9b4f 0x13643674dab8ec6) (w 0x137426c86d09b5b 0x30de2ee8c369b5f 0x33da6d6c4dd1b59 0x186267bc5df0bd6))))) (q (q (q (q (w 0x36ce2488db186e6 0x16d41ff82370a99 0xa0c00d821c8a9b 0xfd44ff4db58502) (w 0xffc26884dd09b2 0xc7c35d8939140e 0x36de034819693ff 0x2a226dcc0791379)) (q (w 0x2744be4dbb8752 0xf161e2859092fb 0x13844288c410f7d 0x31c22c8c4cb09a2) (w 0x1cbc2b74c7197d2 0x36fe1d38c9e9b7b 0x131c0b78a911215 0x370e11c8b7c9b83))) (q (q (w 0x22d43ad8b631175 0xfc432a8daf1b8b 0xea463a4dc785f6 0x372e0ad86469b93) (w 0x187a6e6c2890ec9 0x1a142c74dcf8aa2 0x21644a385bc8b1f 0x31a663486448d0b)) (q (w 0xe9c428815f12ed 0x16446e04dd1870a 0x370626888510996 0x15f26e9c39d0af9) (w 0x2b326eac5970742 0xfd442c4dd78b02 0x25f41d4890a9bb3 0x176c51984329bb7)))) (q (q (q (w 0x24e437c8d0c9bbb 0x377e2a985bc9a1b 0x1b0c6f0c0770c89 0x37961448de3863e) (w 0x1fda6f3c1090c8d 0x33d26f4c3110626 0x157c2de4deb8aaa 0x57c26388509bdb)) (q (w 0x134c6394def829e 0x17c621f85f09be3 0x37ce16882d50c79 0x16f25b4c5dd16d1) (w 0x177439e4df58ab6 0x37e622981a09bef 0x1a5a6fdc5f30c79 0x93c3234dfd8126))) (q (q (w 0xe9c5f98a249bff 0x1efc1d38b3297e7 0x132c26884e110a2 0x14cc1f8854e9667) (w 0x380e19e8ba49c03 0x15f2702c3e90b6e 0xa04123862117b2 0x27c70288590522)) (q (w 0x7640ed87a10f02 0x18bc2c085dd1706 0x1a844298b330c62 0x1c7445a875b0c8a) (w 0xdbc2a74bd98ed6 0x328a1b7c5310a6a 0x9f4323857f068e 0x27bc6cc8247049e)))))) (q (q (q (q (q (w 0xdbc28f82b113c2 0x323c32a868b0e52 0xa44146828b05de 0x239c37082190eca) (w 0x1c74322865d0d52 0x2a2a2a7c5690ed6 0x191435482af1b32 0x92404889969947)) (q (w 0xa1417882ef049e 0x328c32286a10502 0x20fc2a7831d0432 0x183c3fa882f17b2) (w 0x14ca2a7c8550432 0x2164323801d12fe 0xa241488c8f008e 0xa0427f830d050e))) (q (q (w 0x328c2a7885704a2 0x1dac350865d0e3a 0x20bc42a82190c8a 0xa44342454f8fea) (w 0x18824bfc7650512 0x18bc2ee88d9172a 0x1e84429809f1666 0x2cce0ed878103b2)) (q (w 0x214c42c89471b3d 0x2ccc41f83f50a52 0x7643d088b50eb6 0x217c2a7852912fe) (w 0x1a8416f8280928f 0x34ba4bfc9ef0c8a 0x1a2c68f820f0b02 0xa241488c8f10b2)))) (q (q (q (w 0x27bc27f82b112fe 0x279c4a3885704a2 0x1fd43228a7d0cba 0x24cc42f854f0a52) (w 0x153e18d881b00ee 0x16ec4b983cd0675 0x24a649483e6928f 0x193c4bfc1571b95)) (q (w 0x2f660818de69667 0x1c5c394851f06dd 0x85c10989948e53 0x27ba6ccc249049e) (w 0x372e1548d9f84a2 0x379e4e1894110ae 0xa442a18cf510b1 0x8414285330512))) (q (q (w 0x9240fe86510032 0xc241728857049e 0x379c42d82b11b3e 0x1aa438e82f105de) (w 0x1dac65186af0d42 0x1fd44178a7d0c8a 0x24cc40d821900ee 0x73c3ec4ca38a9e)) (q (w 0x38162d0833a99eb 0x379e2a780771bcd 0x14742e685f10ba1 0x193c32a868b0e9a) (w 0x92417882ef0be3 0x1abc3a28e078612 0x216c1588d9f14fa 0x189c40d87f51bce))))) (q (q (q (q (w 0x24cc30780770a9e 0x178c2e6454f9946 0x206e38a81fd0a3a 0x175a499c4bf0afd) (w 0x24d431e4ca3857e 0x23404386509bcf 0x382e12482809c13 0x1f62706c0e3057d)) (q (w 0x113c4a34e0f9afa 0x13440af8d0c928f 0x384618c854e9a1b 0x371a709c3190fb1) (w 0x1d7a6e3c7650516 0x36b41b48dc1158a 0x1d941488c9510b2 0x1efc3fa8853105e))) (q (q (w 0x3714268885109c2 0x385642f885d00ee 0xa3c3c08ddb1b81 0x134442884e10f7e) (w 0xbec70a87650b22 0x1f640e780771b8a 0x32522c8c85f10ba 0x371c41f4dc19b5a)) (q (w 0xbfc3fa882f0b22 0x21743ec81cf00ee 0x16462a7831910be 0x98c32a8db31b5d) (w 0x1d943a8875b0c5a 0x20bc0e78d5b116a 0x216c42e80770fea 0xbec2c88d3d1c26)))) (q (q (q (w 0x217c2a7885d05fe 0x57c4958d0c8b23 0x1ae435d86ad1a1b 0x1fdc2118ab49a7b) (w 0x165c2ae855b0676 0x214c2dd85bd0b32 0x17d464c86209b67 0x1d6c4878ab69b8f)) (q (w 0x160454a8631070a 0xa242de85bb0ab6 0x134469e8ae3063e 0x2e626edc1cf00ee) (w 0x3792562cac517a6 0xa0270ac7d9039e 0x385e351872d051a 0xcec611c5f51845))) (q (q (w 0x14a42de88110ab6 0x376c4288e150d0a 0x164442f88530b5e 0x9cc2be4ddb8fb2) (w 0x27fc2b84e1584ce 0x1cac12885831162 0x22c6148831f0d72 0x36e434b82470afd)) (q (w 0x21444588857074e 0x2164148831f1a7a 0x217c03b882f1bb6 0xad24ffc7d9039e) (w 0x12d4317843f01a2 0x1abc37c89390616 0x13440af88f30cf2 0x1f640e787649a7b))))))) (q (q (q (q (q (q (w 0xa246d94ddb80ee 0x24c69e88511bb6 0x1f640e789ff107e 0x217c2c8860f0b82) (w 0x34f62a782dd00ee 0x16ec2de85a51711 0x2a8c3fb8dc70b4b 0x153c2c888530ef2)) (q (w 0x9440e786970512 0x20fc0498d3d10ae 0x20fc6ec87d913fe 0x94418449ff93fe) (w 0x7ec16587351713 0x18bc1e084411816 0xdc435689390c62 0xc7c63e86b90d76))) (q (q (w 0x3346014d3d89a2 0x27fa6d9c30d0612 0x2e0a4ffc54f0632 0x1bc05f4ab39566) (w 0x2b166e88ac49707 0xe14645834707bd 0x24c0d68def14de 0x13644288ac5107e)) (q (w 0x2acc26584d109ba 0x1d6c46d86e10df6 0x14a445a864511ce 0x20bc42c8de50d0a) (w 0x164442f80770fea 0xa446f1483f8fb2 0x37ba41fc83f158b 0xc342b984cb070a)))) (q (q (q (w 0x1d6c32e89e71566 0x146c45a864514fa 0x1dc6f182890d0a 0x27fc42d859110be) (w 0x215c458885704a2 0x217c41787d9107e 0x73c70945919c22 0x16462a785910d0b)) (q (w 0x20fe42e83010f41 0xaf44b98bc70865 0x175c46085d51932 0x242a4ffc8530be6) (w 0x37342dd490b822e 0x16545e3c0771567 0xbb26e8c5911b8f 0xae45964dd98422))) (q (q (w 0x376e5628858965b 0x1ae46ca4dd19ba2 0x20c7094def916a 0x1d941458db29c23) (w 0x153c16e87f70456 0x1704322865d04a2 0x23e470887808457 0x168c2dd8289053a)) (q (w 0x384632286a10a9e 0x8ae2a78b2d0455 0xbfc587cb0f0b25 0x34bc2c08ab29c33) (w 0x3844115885b0a36 0x1dc53e89e710aa 0x8ac6ca88588457 0x215c03b88b50d72))))) (q (q (q (q (w 0x1efc0a88e128457 0x3bc0cd47bf8a9e 0x1efc6f48b0903c6 0x358418687f7029e) (w 0x2ace6ef825110a6 0x37a66f487bf0619 0x1bc58481e30339 0xc34559814f0f7e)) (q (w 0x37a46ef825110a6 0x191441f865d14da 0x378c144828f0f02 0x215c12880770a9e) (w 0x37bc42c422b8456 0x164403b8dd10456 0x95c1338d428457 0x16544e3857700c6))) (q (q (w 0x1efe4ff854e8f03 0x19541de87370b25 0x279c1568d2f0ae6 0x216c28d8a7d1b3e) (w 0x16bc31387f50f7e 0xa2c146828904a2 0x21543c088570eca 0x168c6b087f68e6f)) (q (w 0x2e843b282891a3e 0x376c03b87370aa2 0x16a2115c5910456 0x27c458545918c02) (w 0x155c25186248b53 0x29f44f385728947 0x1a1411547378a36 0x2f342dd422b8a9e)))) (q (q (q (w 0x1efe04988f28d0b 0x2ed23face091929 0xe344f147f7857a 0x214e5c78ace907f) (w 0x21563e485df0f99 0x21aa42bc2f50f71 0x18c24f1c89709a2 0xbbc64a86cf0782)) (q (w 0x325c2ae882493ff 0xc8419284689567 0x2f3602a819e9617 0x22126e8c4d10c5d) (w 0xd0c4db4ddb87ea 0x384614f87789bd3 0x347a709c2ef0c9d 0x1b1a70dc27704de))) (q (q (w 0x38761f883ed08fe 0x129a020c3810081 0x188430f844f06fa 0x2ba62688ae89c3f) (w 0x388644883f5109d 0x32064d48c810f35 0x11746be81010f29 0x389604981ae9c47)) (q (w 0x1fba6b6c0111ad9 0x166c6e94e278be6 0x1bec22f84b49ba7 0x38a614e8d4288bf) (w 0x245a497c219125d 0x105421d83b9011a 0x236c25a84b71966 0x191445d86f906e2)))))) (q (q (q (q (q (w 0x54e0a984d314fa 0x105614e829f0f6d 0x22ec473845f0d01 0x1bd4257846488bf) (w 0x12be47388bb0d02 0x1a5a48bc87519b5 0x16da659c28f010a 0xbd43bd4cdb8aba)) (q (w 0xc7c1478e2b8f1e 0x38be1fa888e9c5b 0x38c63c884d10f05 0x1fa222cc45912b1) (w 0x191c39849599a66 0x137c26d86d09a67 0x20c44fe88349c67 0x33c3234e35864a))) (q (q (w 0x22c1ec84b70966 0x57c22f4e378122 0x38ee1548a8a9c73 0x38f642081550f79) (w 0x23ca71fc36b1661 0x1d94634865b04fa 0x2072720c15f11ce 0x2e0a428c851021a)) (q (w 0xee425b4b83853a 0x133c53e86f91c87 0x391e2d08da29c8b 0x2ea724c06f0175) (w 0x1bc0ce4e4b8312 0x1a404c80ba9c9b 0x394613780be9c9f 0x394e07889730949)))) (q (q (q (w 0x3956004800b02f9 0x66272bca5f1055 0xc4c7264e5980e2 0xf4c65382929c9b) (w 0x139c07881989cb7 0x397e07781429cbb 0x398607783110335 0x398e0b7816d0d55)) (q (w 0x21ac44b84d11c71 0x399e12888889ccb 0x340a333c6670225 0x51a734c59d0626) (w 0xfc46d74e6b81de 0x39be1b98c0a9cdb 0x1a026b0c29f1ac1 0x2347048c91020a))) (q (q (w 0x37b614f8dec9923 0x1a3e647868f0439 0x18b2738c2c71929 0x9241414e73859e) (w 0x396e72d819c9ceb 0x2ea73bc2b11515 0x76c3ba4e798276 0x45c36d4e7b83ae)) (q (w 0x12dc20684b49cfb 0x316e10c8c5a881b 0x39fe22784570289 0x1942740c3430a69) (w 0x160c4244e838092 0x215c3e54e85908e 0x206417a884c90af 0x325c17a8d3a9d0f))))) (q (q (q (q (w 0x3a2e1fa87c69d13 0x1284746c0f1028d 0x3400987049d1f 0x75c3de4e918022) (w 0x3a560eb87649d27 0x3a5e3fc88311185 0x230e40388371185 0x1e3a539c03f14e5)) (q (w 0x13444324e99853a 0x9d40cc4e9b9116 0x9bc6a14e9d862e 0x2e5403680b89d3f) (w 0xa7405f4ea1827e 0x1942035c09700d6 0x2942751c16102c6 0x22c04883ed07e2))) (q (q (w 0x3a9620586c694a3 0x6a43298e450da1 0x3542753c087011a 0x354623384630196) (w 0x34ae2328d2b08cd 0x1d2c36885471645 0x22ec6488653099a 0x34ac0d3810514be)) (q (w 0x1d44242808d010e 0x69e3b586f3116a 0x133c45d81a51c85 0x121453e86f9034e) (w 0x69e1288aae834b 0xe4e0ae83930971 0x904557c2671ad9 0x34ae10c8c129923)))) (q (q (q (w 0x390e4238a4110f5 0x1e22754c1510359 0x343a755c7e11b4e 0x1edc6ee4ead844e) (w 0x1f2c658886a9d5f 0x5444c04cb19112 0xf4a758c7cb0fce 0x23e442340b7816e)) (q (w 0x3ad612888849d67 0x296275bc8f30fd1 0x3aac4324eb9838a 0x3aee3ad8a069d57) (w 0x1eaa75ec51b1a5d 0x7643ca4ebf83b2 0x1efc3ca4ec1839e 0x12ba761c79f0f46))) (q (q (w 0x3aba257c48701fe 0x343fd4eaf8026 0x3a42762c0130022 0x332c3404e9190e6) (w 0x1e7c24a884c9d8f 0x3b2e45383f51d93 0x3b12766c7bf10cd 0x125444b4ec590c2)) (q (w 0x13843e54ecf8f62 0x1ef4270884e9da3 0x3b566d387909da7 0x3b5e44884e10f8d) (w 0x1462768ced1112d 0x3a143184ecb9d96 0xe9c5124ed9909e 0x3b7646a87129db7)))))))))) (q (q (q (q (q (q (w 0x129a76fc7b71281 0x35e44608c990ac2 0x3b1e6568ec68ac3 0x120261ac4451869) (w 0x3adc4364ee18b2a 0x3b8e0af886c9d6f 0x16ea75cceb919e1 0x29ac4668ee58792)) (q (w 0x3ba604c83e89dcf 0x12a2775cc4b08f1 0x3ac44444eed866a 0x3bbe0b784c29d63) (w 0x3bae1ac8cc51dd5 0x21aa778c2511115 0x132c2688ed1166e 0xeac5f04ed1912e))) (q (q (w 0x2c546e488cc9de7 0x331462588cf1596 0x2b2e687852906b2 0x3316143804d0359) (w 0x33126e4c5291dd5 0x239c322865b0d42 0x148c29c4cc5810e 0x3bd61ac84789dd7)) (q (w 0x2f0e008800d1785 0x210258ccb191421 0x6ac0498ef782be 0xddc2544ef9835e) (w 0x182277dc47708f6 0x2ae2304c9d91a8a 0xffc61a49d9867a 0x22ec45c875107f6)))) (q (q (q (w 0x1e1255cc545116a 0xcc11447858806 0x35166cf887a986b 0x1f0277ecd9f1111) (w 0xa9a77fca591152 0x160c3b442a78a36 0x884120853a8ed3 0x3c0e0fb857e9e03)) (q (w 0xcd41d08af116b1 0x1eac24388589e0b 0x3c262ef88b89e0f 0x366a6a3c2431a8d) (w 0x47c6b3427984f2 0x363e2918d8e9acf 0x388a6cdc1ed1b39 0x13f46f84d9d85ba))) (q (q (w 0xe4e28483929be3 0x181a285c50b1b21 0x7cc67b46078412 0x36460f88d9899ef) (w 0x16924cac1f11329 0x143c65645a58416 0x32b62838e368a1f 0x54a686c4fd1a19)) (q (w 0x141c4cd415389fa 0x14262848da69337 0x16924a3c5b9128d 0x13f457445a5853a) (w 0x4f609e8ea089fb 0x1032574cb3d1e09 0x7140a9440d8a0e 0x112419a8b6e82a7))))) (q (q (q (q (w 0x20ba283ccfd086a 0x2dbe190883915a2 0x12f6580802d0979 0x18e2136c26d1ad9) (w 0x2db43024cfd8896 0x366610689350c7a 0x15aa6d3c5811d79 0x15222b5c6f90e8a)) (q (w 0x161c2c4840b055a 0x146c6978ba30b9a 0x1d1c3b6872f0bbe 0x358c3ef4e238ed6) (w 0x38de2e485729ac7 0x131426082bd1a41 0x2c2c4174ea18bb6 0x3c1613b8d369d7b))) (q (q (w 0x18c431684e110a9 0x217e242885e90ab 0x18b2785c4030f11 0x8f4565458b8b16) (w 0x2b2e5e78ac71b92 0x2bea6e4c4290981 0x3aa43f44afb88fa 0x289c6004ea98f9a)) (q (w 0x2602750c4291d42 0x26060af86790d5e 0x1f8c3f388b90fbd 0x3c3e1288a8c9e1b) (w 0x2162788c8f90fc1 0x1f6a789c88f090a 0x1efa78acd811ae2 0x7dc69b49819302)))) (q (q (q (w 0x3c5e03780c29a6f 0x4a42ec84511df5 0x3c662168c17057a 0x8a249fc129127d) (w 0x64c05e4f1b8476 0xa4414041938182 0x3c7e18c8ec09e3b 0x37bc790c3010f55)) (q (w 0x3c9626588ba9e47 0x3c8e18c8ec11e45 0x1f7c3f28f090fd1 0x3c9e64a87649e13) (w 0x3c22794c8bb1b5a 0x3c266f781cf0632 0x3cae0e783190fc5 0x352430c85471e52))) (q (q (w 0x201c41b889110fa 0x22d43a882fb1e12 0x3cb628b8dee9e13 0xc7c5fe82ad1b81) (w 0x22343f185cf039e 0x201c41b88911a92 0x11dc20383191e5a 0x1214248822b024a)) (q (w 0x1d6c3a28f0908fa 0x3c8c45a8a7d0d72 0x13444838dd09a93 0x22e46378d169e13) (w 0x1cec2a2889d113e 0x31be3b5871d116a 0x1fa2797c3190fbd 0x3cbc17f8c6f0632)))))) (q (q (w 0x31be1488def039e 0x2fb2797c0991829 0x3ad41d68f3182de 0x3ca46d9870506d2) (w 0x219c146828b1882 0x1d9417d84cb0f8e 0x170445d8a7f14be 0x19744398837100e)) (w 0x224416e8f2b0c8a 0x3cb4637cd4918de 0x1e5b 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14794586003383372562438),(6,1026919682631073927),(8,1026919682631073931),(9,1026919682631073939),(10,657604719695413264),(17,60452784991338113027678348),(32,1049431081818857606),(53,8892109854235140694155),(57,1139523417747366029),(58,9334975834338937225364),(59,95),(91,71334740848004539675189385),(154,963870386017198219),(158,5050884557557899726109563908374667),(169,4243161000805453258781),(186,86871888846983),(187,119857371906203),(188,1040418382992457758),(192,47189460052423139534505818849506730010),(193,6715331001493094449206),(201,6973661979718022447240),(210,20106885885985730075346963057097302031),(211,1414189112973738015),(217,76473524235186243397812378),(219,9298244509316563935374),(220,136905372786854),(224,10551960978765486727193),(232,9335174030106943537182),(234,175925081907217),(245,80273610948643),(250,91819019944070),(251,94018043199622),(252,98416089710726),(254,1819482839713120290),(255,92918531571846),(256,95117554827398),(257,99515601338502),(263,194621209362531),(270,10847144912192706764806),(275,100066833784966),(276,126455112851590),(277,1753174),(280,891425031574052344718489616454),(290,8560081976655523029137),(299,11544125578),(300,15704883371),(304,131953609793590),(306,15680218877804174196748),(310,1067478468093370536),(316,138554573168781),(329,981896329801457810),(338,16107577488),(339,7505387898412236316570225952514151),(346,36272091640008663909163026),(351,100067639189650),(352,133053122248883),(353,133052988022930),(354,133053122240658),(358,100065222451254),(371,16309215445),(373,8892371093253520957623),(385,74957828277907669257617432),(406,1805989635164799042),(421,12027736546106405347334),(427,8892398125847945208020),(430,9335151509361906786461),(439,891425031574052344718489354278),(457,12765628834200420605963),(458,12175256455500821782538),(459,32039633624114613744893962),(460,12175328519691929477130),(481,819742552953331766),(482,307042076882487431396084695084),(498,968387732895309959),(503,4243233078744483151910),(505,1121530463943221429),(508,423388948615217181),(518,7017998476881165118530817162952710),(522,8892357563211104788625),(523,916177787583101432530488442964),(524,34457559077345613054541842),(525,12470512453668838203410),(545,1040449725315596422),(556,134702188167317),(557,9335146994218279608473),(559,28413151371728745157353498),(567,73752592532275843088703636),(576,15839617196),(580,136350045495326),(581,136904701575369),(593,136904701452441),(599,3468397761254389964825),(606,73148055835457595490033799),(635,138553297944732),(636,1094495120471548054),(638,8389558363),(639,172627016982570),(640,8043496572600890507354),(641,3506207),(642,124829228345221518832894039),(643,599233709255209296722970951818),(644,1288079523354763281),(645,12322888959833657655327),(646,8296213655892576140887563882840074),(647,43432857034774),(648,5111783788315420822729688700616904),(654,194620672491619),(655,194621209395299),(656,136355885244595),(676,2454431560583041301546289728946210),(678,7464223873909382567507512227364898),(679,14362787926),(688,9335174031209273827480),(689,1080992019110232232),(690,1117020816129196200),(691,1117024664621220008),(693,8458074324795659913752771180585042),(698,136351656951838),(709,63140865388220204789723465664258441250),(710,2068998919981883390543564107759622),(711,277331515939561726010775109666),(712,76473745650166568704188588),(719,136349643120727),(722,1121528812594897041),(724,76473450484245344258850973),(725,1135037413930541228),(726,1135039063399170220),(732,16175112368),(745,16443400371),(760,503638508511097502809358106138729496510498),(770,9335156008563756302517),(771,9335169527061702738093),(772,9150688575523980214422),(773,1135044011537268916),(774,1135043461982617780),(788,152227352245898735853438927594917670208271500682146261843334258760),(801,8597218685024632193230),(802,3539038),(803,14351864145614343323654),(804,120410415939723),(805,14499438098204019736582),(806,14647012050793696149510),(807,1747425245675192354),(808,14942159955973048975366),(809,15089733908562725388294),(810,1842000837849972770),(811,3449143),(812,3023169),(813,3514655),(814,3547451),(815,37782916783066031587999818),(817,3318031),(818,3186967),(819,118477903405421912725274630),(821,3318039),(822,3186971),(823,3318043),(825,3416349),(826,3514653),(827,3383583),(829,2810143),(830,2744607),(831,136905573982361),(832,423355959239458838),(833,1769943243812044834),(834,8892389114798990229680),(835,1805972040831008802),(836,1769960838145835074),(837,3187043),(838,990912324880752787),(839,252556090431464455613664477190),(842,3187015),(843,26391097901070),(844,486447588594548750),(845,134706416558269),(846,2482270),(847,131951596527640),(848,3547439),(849,34456378341592113233592338),(850,16711065689),(851,3121473),(852,3547447),(853,927821796849270862),(854,3383611),(855,3416379),(856,108208048433055081740124230),(858,208923115102300),(859,80273610948675),(862,3088705),(863,98416425255046),(864,423388948413677600),(865,3547457),(866,118761685926023),(867,207996898847144967019859886086),(868,3219805),(869,1787975236655317058),(870,3318091),(871,1824004033674281026),(872,1837514832556392514),(873,3318099),(875,3187019),(877,711649014735487006),(878,262466865186225991416331452422),(879,3481935),(880,3514703),(883,3187027),(885,1035908187906162790),(886,12507189738243388162054),(887,3383639),(889,3449175),(890,3514711),(891,1693488165703065688),(892,3416411),(893,3514715),(895,1089951383434608754),(896,307037240588872625725987373084),(898,1080944184179867760),(902,3514721),(903,702641815480746012),(905,1116972981198831736),(908,29922832695026112912244742),(909,136904768684149),(910,3449191),(911,3481959),(912,972895730300936330),(916,8276109519629990815796426610901030),(917,3383659),(918,31132275059505803405967370),(919,3481963),(921,132506654941382),(922,277331515939597768003812868140),(923,4243233078744483184682),(924,1053922586415644778),(926,1139544862318485724),(927,136355885326525),(929,16711876725),(930,3416435),(931,3449203),(935,10551929453568162258970),(937,3449209),(938,6752219982737719935000),(939,1058472916629209118),(940,8634058125027981770890),(942,3121246),(943,623996742093032377857938645192),(946,6308626464),(947,16174678125),(948,4612208498113751269468),(949,3440734),(950,3473502),(951,4243215057748501389391),(952,623996742093032377857938653384),(956,136905372336297),(960,16980517099),(962,15369109617),(972,684627416971264024),(987,1026919683100868776),(991,1288079526508888095),(1000,121509928083598),(1014,819735405792378934),(1015,1099011914372661460),(1017,136903627784393),(1018,19949194705720122695368719),(1019,133605361115283),(1021,981864992377716826),(1022,125903880405126),(1024,132505983885488),(1026,76473708761179824573751496),(1028,76473524235186243129000075),(1030,172626681258013),(1032,1035948325181448397),(1034,1135006073687965820),(1037,67133518578307852735244202420654637090),(1055,1630362445917413455),(1064,8043744286519219970071),(1065,5132066196407620030196673905549516),(1066,114857251112359801331327084),(1067,136351656935452),(1071,1135024762164027481),(1100,1094495120471548102),(1101,136355549659256),(1102,196819561537603),(1103,196819561537571),(1104,2629919),(1105,113813010866315),(1106,133604757127314),(1107,1117024659184681049),(1108,1288079523354763286),(1109,10552654622726823018518),(1110,118761685901447),(1111,1026940026482163865),(1112,563012083009470496),(1113,13872496542763753201752),(1114,3383390),(1115,13893189647),(1116,4464634545523806421080),(1117,51683221241888),(1118,136350045290521),(1119,131951999713310),(1120,139104933011672),(1121,594245071879327059109264850984),(1122,10604380193),(1123,7969808679346547925128),(1124,968389932254576791),(1125,13892149319),(1126,127008023109834),(1127,9150666051479401988294),(1128,113813078196363),(1129,8412670174545636294795),(1130,13892804747),(1131,1711436585663029293),(1132,129206509478030),(1133,3547423),(1134,118211392708743),(1135,1360143716006101034),(1136,1026942225639637192),(1137,113812742398087),(1138,1080983767806247005),(1139,3506270),(1140,2482463),(1141,13892116495),(1142,113812742332561),(1143,8412683683694915035271),(1144,1049465171377447046),(1145,1288079523354763278),(1146,157236269932558),(1147,8486470663288824971407),(1148,166033436835854),(1149,139104596893867),(1150,26391097901082),(1151,139104396075240),(1152,1139543212648120490),(1153,136904768675993),(1154,1139547611231568050),(1155,1715923141249400864),(1156,1121530463808848073),(1157,64684283546847403920375894),(1158,1058472920723611849),(1159,3383643),(1160,28413151371729298268962848),(1161,2842939),(1162,2580767),(1163,1089970077414260850),(1164,1134987379708313724),(1165,1139531116141191322),(1166,1630433364417462346),(1167,3481903),(1168,26390829465614),(1169,16980418716),(1170,8523422700980582056135),(1171,7822338331537795268742),(1172,13356375032561088086058),(1173,21073649690),(1174,16980418780),(1175,463922442357047310),(1176,1035947225669755014),(1177,1058466323116671131),(1178,1139536064883155144),(1179,1117010367546597430),(1180,3416445),(1181,1747442840008982594),(1182,16309330098),(1183,986407080079843475),(1184,139104933011634),(1185,127008023109774),(1186,1139547611231748312),(1187,132505983983792),(1188,139104395829424),(1189,932353985121222790),(1190,990912328639307915),(1191,8486484121853924925523),(1192,8929260079443331440723),(1193,8633787858466026315806),(1194,8929278060856559296542),(1195,8486470663288824971398),(1196,1135026963468754974),(1197,69521315270132641979064454),(1198,133605361377458),(1199,66196252509633430609363084),(1200,16309330130),(1201,28411527819529241829228558),(1202,8892371093803075444872),(1203,972895731307430035),(1204,118211795427475),(1205,16174620839),(1206,1035914786183626779),(1207,423355959239426062),(1208,2040037),(1209,132505715417264),(1210,3481969),(1211,1558314196654440474),(1212,129206173802669),(1213,1094495120404168850),(1214,127007485730951),(1215,14351864145615215878150),(1216,481935193209569311),(1217,132502963200105),(1218,118211392684167),(1219,1612345848116092966),(1220,1035947773277192231),(1221,199569749934172),(1222,8412701705241055789210),(1223,9150666051477522792621),(1224,1135037413930401964),(1225,113809588076679),(1226,19949305395197262369472518),(1227,163423802844818827630396653574),(1228,9298275992726473170974),(1229,12765628834750780792858),(1230,166033436753934),(1231,977373487780929670),(1232,136355146186807),(1233,23091891806222),(1234,13651153631026661179442),(1235,1135028616293875868),(1236,16644243511),(1237,15503319175),(1238,131951999180830),(1239,128107534688406),(1240,8597209677275420262550),(1241,1711497064574066780),(1242,136905372827849),(1243,1612345298024710199),(1244,9335079442422691332250),(1245,15771852939),(1246,129207314800782),(1247,15771754635),(1248,1121530463943221430),(1249,1139547611231772854),(1250,16107815056),(1251,139104396075178),(1252,8043748777478558138458),(1253,111834973357709642949214290),(1254,127006882054278),(1255,119856968712225),(1256,7969714102104837243027),(1257,1666395090623021111),(1258,9335079442422691348680),(1259,118211393175753),(1260,74961333870937287085711431),(1261,1058459725241376906),(1262,968391031765778567),(1263,139104060407989),(1264,172631043530778),(1265,1135043460169924701),(1266,59380809154586),(1267,3416427),(1268,1103514963975757970),(1269,13355960682153647882282),(1270,15772262570),(1271,6308642858),(1272,132506990731465),(1273,16175136817),(1274,8080642293663725174896),(1275,27649245216),(1276,138553096110173),(1277,8892357583554284716208),(1278,481935743771099215),(1279,7707625162205849334604995238436898),(1280,9298248997517256466510),(1281,1058466323049865370),(1282,16107307057),(1283,1711436585461702748),(1284,21475098641),(1285,1094495120404332698),(1286,118211594494102),(1287,127007485845639),(1288,9150670557827942875336),(1289,968389382498336903),(1290,8412701704141543784598),(1291,1026940026280837319),(1292,16174129201),(1293,120410617782426),(1294,68916926151810173283926151),(1295,16711876713),(1296,1914089222441615402),(1297,113812742332567),(1298,15772237962),(1299,16309264597),(1300,16712106089),(1301,132506990739505),(1302,139104060383445),(1303,48060409819999336426815512),(1304,977398780709625990),(1305,16309199026),(1306,133605361361050),(1307,129207314800838),(1308,10551929440923711389721),(1309,423388948615282714),(1310,931039717331005828323848421448),(1311,68725584314442),(1312,103367400792108542938767439),(1313,19260588058),(1314,8634067138824709456076),(1315,23879015370781403396653070),(1316,916185041101089603360561643547),(1317,9335151511563212128460),(1318,109412682498185),(1319,136905372786864),(1320,3357699280217754058767),(1321,16174096433),(1322,9335151499467107565724),(1323,2842718),(1324,10551960966121103007766),(1325,564565645462391544464620978314),(1326,1040449725517127830),(1327,68725584363552),(1328,932353985725317264),(1329,1562800753918804000),(1330,139103993290957),(1331,139103993192653),(1332,1139531115805270173),(1333,8634116677871190270156),(1334,132506654793897),(1335,1837514832757751874),(1336,12987052815129656950809),(1337,60754426100887966954143883),(1338,5903674262249203130504),(1339,126455716831366),(1340,423388394899628054),(1341,1873549128207368224),(1342,3407966),(1343,563001636373659677),(1344,1053962173465329862),(1345,226507784880236),(1346,8892398124191428870176),(1347,932356186828955787),(1348,113813010653323),(1349,6308642842),(1350,51680402292762),(1351,51683221241881),(1352,13893189767),(1353,8486475169637500305608),(1354,1035945575932575944),(1355,1135039612953886924),(1356,423386749323591750),(1357,13208413754460270772294),(1358,28413151358217949630693398),(1359,136904701575337),(1360,136904701305001),(1361,136905506611381),(1362,1044962121505947848),(1363,127007486042247),(1364,1121530463808970968),(1365,1139547611231781084),(1366,129758144356491),(1367,1026919682966642856),(1368,1058472370632253645),(1369,75264229273503114548084790),(1370,1121529911972389045),(1371,1558296054712582175),(1372,2515318406800869481696019157106720),(1373,9298276039463167230162),(1374,136905573965977),(1375,75263159357832243644145800),(1376,1139544312226996437),(1377,1062978719307120844),(1378,925728),(1379,127008023109798),(1380,716156463526002742),(1381,9150675063626660503759),(1382,136905372827879),(1383,626472924366164552817562976456),(1384,12618090910408166268998),(1385,13892698187),(1386,9187573055923462799573),(1387,119861331779735),(1388,134156727500883),(1389,36574212144214308915871762),(1390,16308133939),(1391,2170425824489575880339273030107170),(1392,76171514199766513923948765),(1393,9187564043219535364128),(1394,9335137995815588044944),(1395,1040449725516931207),(1396,9298249013466752532685),(1397,309519165923775802721425834063),(1398,1711500361364119644),(1399,14020088509200773832755),(1400,1135039063265091786),(1401,9187568539678377894089),(1402,297139463225635075226660782120),(1403,277330306866150144393414508578),(1404,76473745632148873740386504),(1405,118207567044691),(1406,1139543212648267957),(1407,9335169527061367455956),(1408,118211594018951),(1409,129758144471245),(1410,50033685037085),(1411,972895731106177177),(1412,1139536064882999453),(1413,1540282755446235158),(1414,1139543212715376813),(1415,307042983687456028022492430370),(1416,9335169527061367455961),(1417,8929206035155875692742),(1418,8929264583050610270409),(1419,132506655056073),(1420,626472622208528155051216896220),(1421,132506990485703),(1422,8412683683694915084441),(1423,1040450275608436886),(1424,127008022913159),(1425,931043344219167655751412547668),(1426,139104530129109),(1427,1044962120432017577),(1428,972895730301067417),(1429,1044962121573015718),(1430,139104529866933),(1431,76473450488742895968469198),(1432,6937420966373282454330931436748870),(1433,163423802844818827631269208070),(1434,1058466873409224843),(1435,1058466873409249419),(1436,990912328638914717),(1437,16376553555),(1438,132506923524301),(1439,7564079388915934544008),(1440,5792966769611910512776),(1441,1139543212648358089),(1442,113812943659143),(1443,4612208487667384123424),(1444,12684976266),(1445,8966104026352293486731),(1446,15503794342),(1447,1135043461982617789),(1448,1062978719508545742),(1449,1040450275608019079),(1450,1139543212648243401),(1451,63475173277808086433841299),(1452,8929215044004330766538),(1453,74961998034765641493454996),(1454,932325396946477086),(1455,136905506881717),(1456,12618523257621661278278),(1457,1711436585998450777),(1458,940872213253372989263015591970),(1459,1135039612953878729),(1460,1666466566462398514),(1461,120960977158219),(1462,9335169527061703000269),(1463,12618662935181008764995),(1464,599233709292125307270466224332),(1465,297140974714950973643882299426),(1466,1026942225773822109),(1467,1040450275608092807),(1468,1139547611097555175),(1469,972895730502123655),(1470,127558852460712),(1471,1139544862318362829),(1472,11142887389289425272846),(1473,8892109854235006476430),(1474,12618090908207934595091),(1475,132506923425997),(1476,21073059890),(1477,1121521666105204940),(1478,129206375235739),(1479,136904701501641),(1480,1040450275608289415),(1481,1044962121707339982),(1482,1121521666105114777),(1483,136905372786904),(1484,136905372664009),(1485,1139539913106604205),(1486,12617969311018801094687),(1487,990912328638898323),(1488,139104932921525),(1489,522480785271013458),(1490,1612416766616059942),(1491,1089992620221554834),(1492,1139540462862180509),(1493,1139539913106366621),(1494,136905372663977),(1495,7969754636150751019153),(1496,97318256050320),(1497,1121529363692937362),(1498,133605361074323),(1499,76473745663678469782593736),(1500,1085497268139040913),(1501,139104597278893),(1502,12618090910408166268950),(1503,130306826453197),(1504,76473745663674071132086487),(1505,1026919682631073959),(1506,626472924476876542457211945160),(1507,16175169568),(1508,129206509478086),(1509,1135043461848137906),(1510,66497856824778177679360139),(1511,127558852731087),(1512,129206173646957),(1513,1035947225669820618),(1514,1058466323519676623),(1515,8929215044004330725581),(1516,117570471175457090184601610),(1517,129206509420683),(1518,9187568546825404866761),(1519,139104932790485),(1520,932356186828841099),(1521,921139219441970303187357958226),(1522,132506990256273),(1523,120410416398475),(1524,1842034373491564578),(1525,10551929453568162258958),(1526,8412701696994047139994),(1527,6937391252185562137352696987500616),(1528,8929206035155875651785),(1529,15772377295),(1530,15772278923),(1531,9335169526511544508630),(1532,127007486197961),(1533,1058472920723677391),(1534,1711436585998639196),(1535,995415378108162204),(1536,1135043461848400082),(1537,4206100871226155401234),(1538,120406858768467),(1539,1612398074985767010),(1540,100066833784975),(1541,297140974714950986839901093940),(1542,13893156879),(1543,1026942225639629000),(1544,8855256877040266960950),(1545,13208386729564038815782),(1546,129206508961931),(1547,1094493471136735379),(1548,136905506857170),(1549,1135039612953886923),(1550,9187564043225576104141),(1551,76171514199766513722491084),(1552,1094493471136465043),(1553,136905506906325),(1554,9335137998015148269772),(1555,136354006221005),(1556,10551947485560401297439),(1557,1117020815256895700),(1558,1053962174002225353),(1559,103916064104594),(1560,139104396075184),(1561,1026942225236975816),(1562,126457193234599),(1563,16308412467),(1564,1135039612953657449),(1565,7343049349592778218679346689310730),(1566,990912328840200339),(1567,1630361895557480459),(1568,1094495670428213395),(1569,1089990971155439762),(1570,65289410746611903719719060),(1571,1044962120431968425),(1572,1040449725315375251),(1573,9150666051479402127558),(1574,16175128745),(1575,100067437764751),(1576,61479310120983581590679018462536859714),(1577,136905574113449),(1578,113812943519879),(1579,138552290705532),(1580,5903674262249538740366),(1581,13208337187767973437495),(1582,3468402267055859253274),(1583,8966104026902922125513),(1584,9335137988668561154249),(1585,139104932790453),(1586,1139544860976062652),(1587,1139544312226742453),(1588,6308577306),(1589,8892375604000712196296),(1590,9335174030110165246157),(1591,623994323835335042613243527256),(1592,34155253781413117934575650),(1593,12765570287955625000989),(1594,116009685147786),(1595,113261911916561),(1596,972895730904776839),(1597,131953610326070),(1598,562999987106349088),(1599,113261912399926),(1600,16644489368),(1601,9150404803113427607606),(1602,1058471821144867020),(1603,131955221250102),(1604,34456378341592113233592347),(1605,15089733908563597942790),(1606,208915598639157),(1607,213308745850914),(1608,1049464069583937707),(1609,1639378441600868396),(1610,222104838873122),(1611,819754099772031030),(1612,16309231829),(1613,981904030141407378),(1614,262466865186225991416331493382),(1615,120960977551507),(1616,1139544860908757149),(1617,1099011911956463762),(1618,7342524800849396482188),(1619,8117414157133615882380),(1620,8596975459854200217740),(1621,139102986313901),(1622,963221926042033299858917703695),(1623,73450766964290802591318220),(1624,11585672299654677758072),(1625,43433528131601),(1626,8523422699330979070151),(1627,626467483757186866425871523994),(1628,1878064824006098994),(1629,51680268075046),(1630,9298194954321929101383),(1631,7637861860511566610566),(1632,7563957791726800871560),(1633,113260301787166),(1634,423359257841491979),(1635,131956832059494),(1636,977399330801049742),(1637,927828395126538267),(1638,1080950782457413659),(1639,132506923147434),(1640,131955221053470),(1641,6774919088359350094984720541106190),(1642,202317723697256),(1643,1099011914372661453),(1644,136904701190310),(1645,136905372827817),(1646,1062949579429642294),(1647,16108003534),(1648,810742502202261534),(1649,213862662881379),(1650,69521204589668203077222534),(1651,1040449175492542598),(1652,995415378779332754),(1653,76473708662090184122540187),(1654,131956025802831),(1655,131956026753114),(1656,1116978479696125980),(1657,1117012564556595289),(1658,117658348077089),(1659,37783396502000237560561704),(1660,73450730012249808406995078),(1661,8633787863964255625246),(1662,1139540462862508243),(1663,8412683687543608770707),(1664,113259899133976),(1665,1139547611231781052),(1666,7600878270131204579382),(1667,8486321992267675230262),(1668,225331384349031170059056463878),(1669,6494015110253986848910),(1670,15385998821355812511775),(1671,1117024664486740134),(1672,990912328102027403),(1673,7302553858654636807933867944697928),(1674,108203177911593697836425286),(1675,13577348635934797389872),(1676,8892141388778314014750),(1677,65289410570967669760229521),(1678,3121495),(1679,1121528814205984944),(1680,914317596245057682),(1681,1896078671618916402),(1682,6174736409),(1683,1139544862318485692),(1684,4908912642396202648349303235002568),(1685,13208386729564038815799),(1686,1139544861982810317),(1687,199018853261410),(1688,136904768463029),(1689,13466420430076284846086),(1690,15503925449),(1691,76171182131317498822344838),(1692,9335151500564471578780),(1693,1116991675178483832),(1694,309521281802295609596274147360),(1695,13355924648408021327914),(1696,129207314800775),(1697,139104395591853),(1698,1053968763487764530),(1699,128103306305670),(1700,76171255940843680117497950),(1701,9150404784419448447030),(1702,134156727836887),(1703,1094495120471548039),(1704,3813555389741971526666017119122403945823158278),(1705,1711504762094985308),(1706,279799839124937244004267204642),(1707,8412710711340798935190),(1708,7932924197298468274200),(1709,563016481593081948),(1710,73448811145480599606353946),(1711,111833718681875605451677746),(1712,132506654679185),(1713,8486430102296889712670),(1714,1094495120404078731),(1715,968361341193633816),(1716,810742502202212376),(1717,1053941280395296874),(1718,1026919682631098536),(1719,927840490828922958),(1720,119857236664347),(1721,86446239585475344420036622),(1722,1121528813870039208),(1723,1974501),(1724,139104933011688),(1725,8486484121854260568154),(1726,963870386016215063),(1727,128655074705451),(1728,86871888322587),(1729,1035926881885814886),(1730,1630433370859986986),(1731,463922442357047338),(1732,1117019163639873575),(1733,8966144560948835467414),(1734,1094502817254269129),(1735,1094502817254269082),(1736,297267815399120935),(1737,7969961829223145488518),(1738,21475762208),(1739,1396146123604934675),(1740,626472622208528145703354466485),(1741,222109200908327),(1742,711652309847171095),(1743,7181418546),(1744,100067639189643),(1745,8855211862487154671756),(1746,1067448230181216398),(1747,1630433364954407015),(1748,29058531360),(1749,25568870432),(1750,1824026574803501122),(1751,1837537373685612610),(1752,1693419988130136137),(1753,11585068718336885735464),(1754,91284746525816695933976616),(1755,56825417187140972093513867),(1756,129207314800655),(1757,120410415964299),(1758,1914089222441812010),(1759,1058466873409659027),(1760,37782363281650332230623266),(1761,1044962119358226599),(1762,563016480183779360),(1763,139104396075040),(1764,1094495670428688586),(1765,12013363294),(1766,11879039008),(1767,136905574195431),(1768,208915598835803),(1769,1139539912234213546),(1770,1085496717511073962),(1771,136905372786797),(1772,100617260548135),(1773,131957099675727),(1774,1094494570581213330),(1775,132506654941360),(1776,432),(1777,393248),(1778,1450016),(1779,9335151504965135564988),(1780,13208332681419566997559),(1781,9335137998015349260457),(1782,132504641413265),(1783,7584071712),(1784,190221619183645),(1785,139102986346675),(1786,136905372541104),(1787,1139543212648267893),(1788,66498926925102680015872140),(1789,1139547611231649980),(1790,355810761660170271),(1791,14351864150563219456006),(1792,7302553858654636807923421443063846),(1793,1612416773058781222),(1794,9335137999114659856584),(1795,61483163788713307506905517617576296482),(1796,14942159955973921456143),(1797,166029477388326),(1798,116010692018355),(1799,7896026205551489368087),(1800,136905372278929),(1801,1747426894942634018),(1802,129206173704365),(1803,411080042828685212498670384779971283533834),(1804,307045703881379257362772492322),(1805,1121528813870096557),(1806,220379624044257127031015292934),(1807,1121530462466654360),(1808,138554572914812),(1809,20771641890459904041835615415018471458),(1810,10551960991959693385750),(1811,9335174031209542631636),(1812,139104395567249),(1813,136351656837136),(1814,1441288232415395872),(1815,136355548954703),(1816,1135026962529230864),(1817,1837519780090232861),(1818,1053962165746786371),(1819,109412029908191688335450154),(1820,3468402267056731586591),(1821,12013256730),(1822,981897978934050843),(1823,6937420966373282454330931436748873),(1824,51683153674271),(1825,6937163509908092047330395982331991),(1826,51683154042906),(1827,626469296297154363205044256908),(1828,6383294111765278867592),(1829,48362825760364177378099336),(1830,76472675437228434505547921),(1831,7637672708777528352904),(1832,6973648470568407777420),(1833,614091105273031192835504939157),(1834,119857371897991),(1835,9297978718315480530976),(1836,66498483964537087903039633),(1837,4787193425973100968204719336169612),(1838,66196547657538609962229900),(1839,6678442016945168629896),(1840,76472675473257231524511897),(1841,8080601732130087682126),(1842,623996741243968665333524594719),(1843,136355146301483),(1844,9335174031210683146397),(1845,7969808679346547925142),(1846,1837537373685669954),(1847,297140974715045566830390820916),(1848,222113495916578),(1849,208915598770229),(1850,166029477388302),(1851,63228227280922),(1852,48362678168397189192204428),(1853,10470162465),(1854,55314186107630342338822174),(1855,8154420235271450837128),(1856,13208332681419566997542),(1857,122406174399872410482499590),(1858,8855491110951476633678),(1859,136353267761230),(1860,1116992775227015336),(1861,131951864963100),(1862,7969952794534623781014),(1863,9187437903399454187670),(1864,1080962878159519856),(1865,113260167282721),(1866,6308626461),(1867,539769061058762446553242501160),(1868,9150670525388523765776),(1869,1135035763588415581),(1870,623988277693590458920372224148),(1871,139104395698349),(1872,623996742166751791909008818332),(1873,14942272563556993163270),(1874,19109417214564702136893316372453474310),(1875,15620274857742383508448618827323949071),(1876,708177870627746995890423070734),(1877,708172432675177037099459919904),(1878,9150666051476314718342),(1879,73450656238788712510881960),(1880,11585672299650651226232),(1881,11142887376088306417678),(1882,131957099724843),(1883,86447494243330724112629774),(1884,708176661628122374074890706966),(1885,1855551773537558620),(1886,1540348726613663766),(1887,131951596797985),(1888,10604445729),(1889,86446239810690518213722136),(1890,981883686357368922),(1891,62265509583893915779719190),(1892,1117005967486820430),(1893,871584749913088801010831032352),(1894,86447051521447663296053279),(1895,1135043455740772441),(1896,9298276035059147276381),(1897,1135020366264770638),(1898,708177870111094030145604026399),(1899,1135039057962598493),(1900,114857251103395488465649742),(1901,129207314800778),(1902,9150517390904753438840),(1903,76473745663674068514472104),(1904,139104396075180),(1905,1135026961186545691),(1906,132504910127280),(1907,72846414748459278966317232),(1908,113812742217867),(1909,15504023750),(1910,1117012018358452376),(1911,8117553796212875042955),(1912,138554169589803),(1913,1058459725174284427),(1914,1040450275608486038),(1915,981897973699174427),(1916,86446239810655325788561430),(1917,9150553451042148909206),(1918,1117021358502166578),(1919,86446239585475344420036630),(1920,127005875380393),(1921,1058456972905496710),(1922,9298240007368082956458),(1923,1080981568514555993),(1924,4612208487667317014560),(1925,128652525052010),(1926,614090803520939400525949632542),(1927,58830180728858),(1928,11142887349698013937678),(1929,1117024663345430617),(1930,119857371906075),(1931,6494033124652764766344),(1932,9150679553479170785427),(1933,126455045496966),(1934,166033839439910),(1935,12282167329),(1936,131951596871792),(1937,1080964526084399198),(1938,121502343823392),(1939,1819505929994125344),(1940,309513422825057264943812067360),(1941,131953677172769),(1942,623994323835335042613243682910),(1943,129206508986507),(1944,8412701696994047139979)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2400002,get4 s2400002 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2400002 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x219c799c61509f9 0x11dc2148f2d1122 0x11f4242822b024a 0x31be7918d4918de) (w 0x21fa6a4c1e31b6d 0x1f7c3e1886302a6 0xcea0a9c7ff1066 0x242a791c34d1236)) (q (w 0x47473e490b824a 0x1f7c53c8862823b 0x101c2658a9c9cfb 0x393254ec4c9098e) (w 0x2ec6d1803f1612 0x1f7466180690132 0xc6476088c50f66 0x37bc0df81d7039e))) (q (q (w 0x78c0a14cc398de 0xc6436d4f2d81ce 0x66c18880129e6b 0xf401f8b091c9a) (w 0x45c7968f3781ce 0x3b0446287dd0f66 0x73c0df8f350632 0x31bc6618def03ae)) (q (w 0x121423b822a9987 0x2c243204f3988fa 0x2ec6d1826f007e 0x1cec68b8581017e) (w 0x3c6c05e4641916a 0x242c3cc4f3b94ee 0x17743204f3d81b2 0x5dc3ef87dd1e1a)))) (q (q (q (w 0xa4418c8ec1118a 0x31bc6f781cf037e 0x1906661805900a6 0x190418c816f0f65) (w 0x37bc28b81cf03ae 0x10fc1cb46419986 0x1f6a79fc4b7096a 0x3cfc36d87b302da)) (q (w 0x1bec634824f04a2 0x14541fa83fb07fe 0x190418c8f0d11ce 0x73c0eb814f0a2e) (w 0x8aa320ccc31bde 0x3ad41864cc388ca 0x3c360af86450cba 0x1424424878b1e5e))) (q (q (w 0x196c4338f3f9d9a 0x14b41ef4f4191ce 0x21242b98093050e 0xeb41d488851d6a) (w 0x9f4634452d870a 0x3d0e3e381ad1d2a 0x14b426384ed199a 0x279c18c87e31e82)) (q (w 0x29f432d86e10d42 0x21f463788e70c8a 0x3cfc3f1452d8c82 0x239c32d88670632) (w 0x5bc7a187e29e7f 0x239c32d8f3f02e6 0x14b6320852d029e 0x1864591836b1a29))))) (q (q (q (q (w 0x101c7538f390a8e 0x1b7455b84b9099a 0x3914786874b0ad2 0x3dc04680871c12) (w 0x3b3453c88f502be 0x201c43383190fc6 0x22d43a880c5106e 0x1c7447386fb0cb6)) (q (w 0x3ad439b46dd8ed6 0xcf44248a37110a 0x8ac44684630a16 0xe14203842b085e) (w 0x22ec26584c7098a 0x345647386f50dc2 0x3c4c485842b1e71 0x1f8c68a8485114e))) (q (q (w 0x1c1431386dd0632 0x5c40b388e48dbb 0x170c2318112914f 0x1864591852f0602) (w 0x1014195854706d6 0x1c3a586e30cd2 0x2340438e090c8e 0x1a040d680830126)) (q (w 0x1c741df88a70fc6 0x22ec3a8865b0dea 0x201c45a88e70ed6 0x3ce40a780c5106e) (w 0x1c1436e80d901c2 0x31bc31382dd0a5a 0x1904795864110fa 0x49475c87948227)))) (q (q (q (w 0x22a4679452d81ee 0x190607b81250f2a 0x1b7607b86810ea9 0x65a3aac41f0bb1) (w 0x73c3d94c6f83c6 0xc646db8d1583ae 0xb0c16882d3037e 0x3ae60e787d69b6f)) (q (w 0x1f7a766c4ed0989 0x73c79a4f0d839e 0x51c4cf81429e6b 0x3cfe0e786da933f) (w 0x2ea056c0ad0ec9 0x3d0e0f18f41807e 0x3a0a7a2c07b0809 0x223a741c1fd0032))) (q (q (w 0x35527a3c1131bde 0x2a2c1ff843b0592 0x5546f888bb1c8a 0x239c37d84d31d2a) (w 0x3d2627687ca9aab 0x1bec45d8afb0969 0x1a0407b8afb91ce 0x117e22f885c9e97)) (q (w 0x1f9a7a6cea711e5 0x44c7a381cf0632 0xcc42238ce48227 0x7cc2e84ce5886e) (w 0x1b443298f4783e2 0x2b4408581050682 0x228a7a7c40f177a 0x151c79448a380c6)))))) (q (q (q (q (q (w 0x1d4c2ef82fb0c32 0x2a1c3f44f518ed6 0x3d3c19e8cbd070a 0x3a6c4418ad10e6e) (w 0x1d1c0228ef1112a 0x239c37a8b6f0ed6 0x23ca543c4cf099a 0x3d563f28f53834a)) (q (w 0x3d3e5208f4f0fad 0x3d5e42287bf0fbd 0x2b4419e8a811e9e 0x21fc4058f549eb3) (w 0x2a1c18c8b6d1eb2 0x2dbc26584cd099e 0x8ac2428a5f1176 0x239c37a865b008a))) (q (q (w 0x2a1e089876b0e8e 0x146c2b984b118d1 0x3bc444a8e9b1106 0x22ec52f8a7d13ce) (w 0x1b740af87948963 0x117409681250602 0x160467e84369d37 0x25544578d2f08ee)) (q (w 0x24b400787e10f2a 0x146c128892899fb 0xd8a494c7a91d86 0x12e4198838507ce) (w 0x11dc23c8407086e 0x23cc03c8929115e 0xc641808cfd02be 0x3c74d8b6d125a)))) (q (q (q (w 0x279c47386fb0cb6 0x12c445d84cb14fa 0x57c18649298226 0x94418c87df1eab) (w 0x3d543f24f5990f6 0x24a4443831904a2 0x24a6322865d1eb2 0x6b2320c12d0c81)) (q (w 0x14cc13f872d02b2 0xa2c17d8617113a 0x196c0228cfd0eca 0x279c3b5871d11ce) (w 0x11f423c833d14fa 0x1f7c1598f4c84ff 0x1ffc419887f1cfa 0xcd43b8827f1a8a))) (q (q (w 0x112418c83310672 0x12443208f39086e 0x2a1c4948495091a 0x44c00788e70cb6) (w 0x24a65d58ee084ff 0x54a543c8950f92 0x2b447a78cbd1252 0x2dbc18c8bf5150e)) (q (w 0x132c26684d3099e 0x297c45d86f50e8e 0x121402288e70ed6 0x33944ab41538456) (w 0x3c5fa8e9b1253 0x54e089827f02a6 0x49453c83010f29 0x2b475b427f81ee))))) (q (q (q (q (w 0x239c52f865b0f22 0x7bc0f88a8c815b 0x1fa40d28eb6950f 0x20d47a987e099cb) (w 0x69c3f44cfd9006 0x367c67e4d459116 0x33f618c88e70cb6 0x33f443d81a70fbd)) (q (w 0x197418c8ddd0552 0x1704007822b0c8a 0xe2c3678f269cfb 0xcea1c5c2fb147e) (w 0x3cec1764805900a 0xaa403480791d37 0x35143e680ad1d6e 0x191432e88e70cb6))) (q (q (w 0x3c9e45d84d314be 0xa7c1768dcb1d55 0x16f42d18a770022 0x24b440289af0b6e) (w 0x9fc2658f27165a 0x239c32d81131176 0x57c3e7838a9e4f 0x134451f8afb0646)) (q (w 0x29e40648ea68717 0x20f46a287e91d6e 0x1974473865b1026 0x57c3f04d458c8a) (w 0x3cee268838b15f6 0x1f5c7a6cc2d1009 0x2bec4fe815f0fba 0x1e405d4f538a26)))) (q (q (q (w 0x1a401f81e311e6 0x1ea475587e1100a 0x35147a988710f8a 0x3ce42038df11e76) (w 0x125424684910c82 0x1bec18c82e71e4e 0x54c73e88e70cb6 0x13445b141538226)) (q (w 0x39f652f88b50eb6 0x20f4409831919c9 0x3cbc3df884e9e77 0x239c32d80ad0fd2) (w 0x3cbc4274f558632 0xc643f487bf1daa 0x39f40a988e70cb6 0x1cf437b88fe9cfb))) (q (q (w 0x1dac45d87530996 0x2c6c55683628def 0x1254115864108f2 0x1bdc32d847d090a) (w 0x44c73e859511ce 0x2c6c402415382a6 0x3d3c1c987d69cfb 0x390e2078a411c86)) (q (w 0x390c3f287bf1095 0x2b4447987e49c87 0x2a041f3833d00f2 0x1e544b488049dab) (w 0x390c7ab4f4f8fba 0x8ac5b78ed51c87 0x23cc7a78b5c9dab 0xf9c03c80a50602))))))) (q (q (q (q (q (q (w 0x29dc17640a5985a 0x108440289af0b7a 0x294494895701c6 0x2db41d98ed504fe) (w 0x13342678319125a 0x44c25885190996 0x1bd432d88b50e0e 0x1dac3a388e70df6)) (q (w 0x26642b540a582a6 0x2bec0af87e50fc2 0x15ae53e8d4509a2 0x2bec0af8f4f0db5) (w 0x1bfc6d3863894ef 0xcec210844b0e72 0x29dc265892d16da 0x5226d3ca7d13ce))) (q (q (w 0xdec21b8ec301ae 0x2fc623c833117e2 0x21bc3758b6d19fd 0x2fc453b8da70996) (w 0x3ce420383190ad6 0x1234248822b0c82 0x29423e8485092a 0x54c08988e70cb6)) (q (w 0x1b6c3df86aa814b 0x21be79d88828ad7 0x1ce453bcdcb1bb9 0x33140d2850c97e3) (w 0xd0c29587d70fe2 0x28f419088e70cb6 0x1a243688a810e4a 0xda430c8321067a)))) (q (q (q (w 0x20142ee8463065e 0x176c51985d7080e 0x21bc4968bf1057a 0x44c2d7822b0632) (w 0x133c265865b0b82 0x297c3838519099a 0x22d43a888e70dea 0x30020d2c153014a)) (q (w 0x15aa295c919085a 0x20146168a0d085a 0xb9c13f852b125a 0x297c26581a50632) (w 0x2940a981130a32 0x239c32d88b50e0e 0x30b44028814834b 0x7fc10084070716))) (q (q (w 0x1ff439c82030ad6 0x190460b8f3905ce 0x123424883190456 0x69423e8485092a) (w 0x54c08988e70cb6 0x1e473a41a5814a 0x1b443678c950caa 0x32f417d82ff07d2)) (q (w 0x20f4568833d06d6 0x133426788951026 0x22ec52f86f50d42 0xe2e24288e70c8a) (w 0x3b844e382690c0d 0x6641e588ae8a57 0x289405681e3028e 0xc043d880e70632))))) (q (q (q (q (w 0x27e448c88790252 0x8ac45d8a5f0996 0x177c784456b8716 0x12e40af87e88ffb) (w 0xc645128385147e 0x1bec3208f39080e 0xe2c11588e70cb6 0x14ac2b584950a56)) (q (w 0xe2e08981a502a6 0x239c52f865b10dd 0x170424286f7090a 0x7e44e38bca8ad7) (w 0x8aa437c1f70406 0xe2c0d281130ad6 0x12742cb8a108ad7 0x305c78c8961115e))) (q (q (w 0x21bc2b5842d10f3 0x54c08981a50716 0xcdc1e48a1082a7 0x69654083e3065e) (w 0xe2e37f87fd1231 0x14bc1f183431081 0x218c2db854311e2 0x1cdc2b783850b02)) (q (w 0x1c744f382510a36 0x1bdc3b58a7d10ca 0x1fe44188f5110da 0x15ae242886910c6) (w 0x54c3fec1130456 0x356c2488dc097e3 0x33167a8876505f6 0x218445d84cb1631)))) (q (q (q (w 0x279c128856f0b02 0x14ac432851b14fa 0x20c43fc8cc510da 0x2c6643488630226) (w 0x24a436b83d50729 0x123424886411276 0x1fec0228b19092a 0x15bc1de88e70cb6)) (q (w 0x146c53e89e70ae6 0x21b4295886504a2 0x1fe44318869198a 0x18e258cc1131062) (w 0x22ec26589df0c12 0x25a473e4cff8252 0x33fc23e8cf308f2 0x15bc2c08b190252))) (q (q (w 0x14ac43282510a36 0x29f44f38cc510da 0x21843fc88310226 0x2fc458cc86910c6) (w 0x1b4c71f4bf182a6 0x136417d8c951e52 0x1bd424288bb0eca 0xa2c6444cff91ce)) (q (w 0x367c18682fb05fe 0x1bdc43282510eca 0x191432e8cff10da 0x12142e087f91062) (w 0x15244c38e968def 0x8aa4c3c7f91062 0x261a37bc2dd0dee 0xa2c1468db304f6)))))) (q (q (q (q (q (w 0x1c743b282fb09b2 0xefc322865d0ed6 0x37342de49879176 0x4944028c89935e) (w 0x21b459283010f46 0x170443082dd130e 0x36b4317498790c6 0x1d9417d8c950c2a)) (q (w 0x369e24888b50eb6 0x2194144809311f1 0xd3447f85bd1082 0xc6440287db135e) (w 0x11e420f8da710da 0x11f424a86411e72 0x191432d86a1130e 0x21843fc883111ce))) (q (q (w 0x2fc44c3c1130dee 0x9a4770415382a6 0x3d4437f4bf1938e 0x372e37581eb0d6e) (w 0x1d7a6e6c5df168d 0x10d621a83310672 0x1eb43ce87971989 0x49418087b10f4e)) (q (w 0x2a5c29189b09c7f 0xe8c21a841d1c7e 0x10d60898153001e 0x26c64d281f11ea1) (w 0x26c477887371115 0xc7c17d8dc0952f 0x33fa6e0c7ff1106 0x370454b88951016)))) (q (q (q (w 0x8ac231832106d6 0x239c37a86b91176 0x2a5e45a876b0e8e 0x10ac6e5cdcb1231) (w 0x101c1c28435152e 0x22ec26584c5098e 0x212a21ac1530956 0xdac6e083431362)) (q (w 0xe9c2318cbd0642 0x132c26284c7080e 0x22ec35c86f50e8e 0x8ac45a88e70ed6) (w 0x10ac1d68dca9363 0x26c479284c5098e 0x301a21ac153086a 0x4945d184790c22))) (q (q (w 0x225444587b10a36 0x101c2658b631106 0x1d6c23e84c9098e 0x18463b5871d116a) (w 0x172c0f883271989 0x202c6d349a5934a 0xc9c6e049b19072 0x2d8c4d885cb134a)) (q (w 0x1d6c35c84910c2a 0x26963b58747116a 0x225477889eb1115 0x132c6ad49eb9106) (w 0x26c44d28407098a 0x279c308838513d6 0x1214115849514fa 0x4941d687988c23))))) (q (q (q (q (w 0x24fc24a8f390992 0x26c623e84850456 0x18563ad86150c55 0x18543d88f4318ad) (w 0x132c27d83e70676 0x26fc02a85250b02 0x28942bf8577098e 0x185645a8b3d092a)) (q (w 0x7ac35b8cc50dfd 0x1852315c6eb1232 0x26c420e862b075a 0x1214115893f0c22) (w 0x44c0a9843508fa 0x1eb415387a8886b 0x49466146118f4e 0x25ac114461581ee))) (q (q (w 0x38c6f982c28c57 0x184430a862b05da 0x132c26284070602 0x239c37a81531176) (w 0x29f44f3876b0e8e 0x185608984350a56 0x131479c84ed0a59 0x26c6242822b092a)) (q (w 0x16f44f5c289063d 0xcec09289af152f 0x18465b6892d0c22 0x16e42de89af1269) (w 0x1844276852d13d6 0x8ac18c89b1083a 0x279c30a8485092a 0x29f435c865b0e8e)))) (q (q (q (w 0x14ac45a88e70ed6 0x10d60a984350226 0x18461bb837b0291 0xc8411583431b81) (w 0x32f43f88cfe8c2b 0x7ac67f4b638642 0x18545b183a91232 0x1bd4231832106d6)) (q (w 0x22d447388bb0d72 0x10a411584850956 0x13142638407085e 0x7ae0a984350b82) (w 0x4b429684e71801 0x196c115842908ee 0x239c23e8485092a 0x132c0a984351176))) (q (q (w 0x157c4f941eb83d6 0x18e42d180110eca 0x202431582ed0a42 0x8ac23280f7125a) (w 0x101c21488e70dea 0xbb2296cb2d098a 0x14b42afc1f503f2 0x121437a846501ee)) (q (w 0x10bc214822b11ce 0x10d40f584c5080e 0x26c2296c11302a6 0x8ac2148477025a) (w 0x22ec32d847d090a 0x7ac29684cb11ce 0x24620a9c153086a 0x8aa0f5c7fb14be)))))))) (q (q (q (q (q (q (q (w 0x121424a8f390c82 0x21a47a8886c886b 0x12c6258883110c6 0xcc419c83350ee1) (w 0x12c421a80e1086e 0x44c54388e70cb6 0x1fea258c153029e 0x29fc3e2438b8716)) (q (w 0x14b663482511de2 0x14b23b8c14f02de 0x53c3b88dcb02da 0x26947788c689363) (w 0x53c36e8f39080e 0x26960b98485092a 0x24fc4d28f3d0abd 0x11f424284950456))) (q (q (w 0x12c60a984b11362 0x157e25889bb02a5 0xbb2351c25d0d45 0x269606c80df0c56) (w 0x157c1c589b18226 0xc640be438b82a6 0x125479e8f3901c2 0x54c2af838b090a)) (q (w 0x1fa47048ea88717 0x7f42c78855107a 0x2a2c12e82c905fe 0x196c1df8c690eca) (w 0x22d447388bb0eb6 0x5c40b68569150e 0x26ec0a78dcb018a 0x3ce40fb89328abf)))) (q (q (q (w 0x12541158f3d127e 0x26ec2af847d090a 0x44c2d784b10716 0x2354494438b82a6) (w 0xf9c13f89288963 0x54c0be80590526 0x3b5213fcb190632 0x9fc3fe84cd16da)) (q (w 0x1bec3a384cb077e 0x1dac45d865b0dea 0xa4c1c5811311ce 0x12c213fc1530632) (w 0x8ac24a814f0dba 0x9fc18c817d090a 0x3b54380427f82a6 0xda4192843d0766))) (q (q (w 0xcf41b28463065e 0x1bec37a865b0456 0xefc3b5874711ce 0x13345b78e428963) (w 0x1bec37a865b0456 0xefc3b5874711ce 0x5fc45d84b1034a 0xe2c313800f02ee)) (q (w 0x9fc06c80e11e72 0x15ac089831902a6 0x2c6213fc22b0226 0xe2c295827f014a) (w 0x94463440a58226 0x39c43b2427f8e72 0xdac2d183150d9e 0x118c31c863d0642))))) (q (q (q (q (w 0x2d6420389e90872 0x9fc030816f0982 0x132c0a78a870456 0x22ec1df88e70dea) (w 0xe2c052811302a6 0x12c60898153134a 0xbb22afc61106c9 0x7e40fa83010dba)) (q (w 0x11740a788d50632 0x322418086dc8ad7 0x107419d845d029e 0x2db418c856b148a) (w 0x22ec26589a5125a 0xe2c05284b102a6 0x322419d44b18226 0x12ec20e8b6d125a))) (q (q (w 0x8ac18c86dd08ee 0x12c423e8485092a 0x2940898153029e 0x44c1c5852b0716) (w 0x20f40b48ce4814b 0xe2e48c89f91106 0xaa467e8f0f10f5 0x1bdc0a785c11bba)) (q (w 0x3842ed44b18456 0x44c25884bb81be 0x3a6a258c0a502a6 0x2a3405686dd0552) (w 0x16477881690602 0x7ac52f852d00a6 0x3c9c0be40ad829e 0x261c0568b250632)))) (q (q (q (w 0x12c4052815308ba 0xdec5a08eaa815b 0x23544028f531d86 0x14c02c8d45125a) (w 0x134418c817702fa 0x107c57d84790996 0x236c21a8641080e 0x54c0a781130c8a)) (q (w 0x11f405289870962 0x2b4248848d092a 0x2b605281530976 0x33fa0f5c4d115f5) (w 0x1dc454389190d6e 0x12c624284ab029e 0xbb42908ceb1a71 0x1304203846501ee))) (q (q (w 0x18ac13f806102de 0x1dac45d86f30996 0x12c45968485029e 0x2942e080ad0456) (w 0x33c213fc11302a6 0x49414488bb1d2a 0x18cc6ab8d8d0b7e 0x3a8426584e9126a)) (q (w 0x7e4030816f0982 0x25746a6831912c2 0x12ec089827f0852 0x2b60a980a5015a) (w 0x191445d88db0715 0x16544c38a5f1026 0x21bc030805f0afa 0x17040a9822b090a)))))) (q (q (q (q (q (w 0x26c405280ad0226 0x297c7aa427f82a6 0xc643df87e88717 0x101c0f584b9072e) (w 0x236c37c84350c82 0x53c3228a7d1c8a 0x123424a80450ad2 0x16544c3838b0922)) (q (w 0x21bc030805f0afa 0x294056811304fe 0x38443c41eb82a6 0x44c0a9827f03d6) (w 0x2d820f5c0a5015a 0x3b4c26083f10c2a 0x22ec37986c30996 0x8ac242876b0c8a))) (q (q (w 0x26f4549427f982a 0x130427d8331089e 0x16542cb827f0852 0x16402f816f0afa) (w 0x44c0a9886f00c2 0x26940f580a5015a 0x1dca052c1530226 0x1f5a056c1db03b2)) (q (w 0xd920a9c7e11336 0x2640d280bb06f6 0x1f943b787d683d7 0x9fe0e787db0fbe) (w 0x231468a806903d6 0x2940898319037e 0x29479a822b090a 0xd941bb8c4483d7)))) (q (q (q (w 0x39c242827f034a 0x3b0468a8cf5022e 0x6fc08981eb0632 0x266427e41eb814a) (w 0x73c3ed87e50fd2 0x44c0f5852b04ff 0x28420f5c0a50632 0x15cc1c687d7185a)) (q (w 0x1f8469782510b02 0x279c3ed87dd12aa 0x9fc29581cf14fa 0x44c18c8f0d03d6) (w 0x33456d41eb814a 0x9446cf858918d2 0x86c1458e0a84ff 0xd0c1f88d510e6a))) (q (q (w 0x9fc3f08f2f0fae 0x18c42f585e90782 0x1d6c4ac87e909fa 0x1a843b586f3116a) (w 0x1f6c24280450c8a 0x1f8213fc7cf0faa 0x17ec56c438b94ee 0xd0c68c84630572)) (q (w 0x165479787d70b76 0x12140e7827f0716 0x17042d782dd0456 0x1bcc7608139118a) (w 0x255a13fcf0d0ed6 0x12d41c284071512 0x385a1c5c4d112ee 0x12561288d9f0b12))))) (q (q (q (q (w 0x101c25983850aed 0x12543f08f2f12ae 0x18c40b085eb0b02 0x25643f4838b09fa) (w 0x1a8445a875b0b82 0x11453e86f90c8a 0x27f21c5c7d50fb6 0x1f5c20384958a2a)) (q (w 0x1f6c3f08f4d12ae 0x26bc47f44b18fba 0xe2c22d84b1100a 0x9fc09281cf0fba) (w 0x3b0408982dd1e7e 0xc647868d15118a 0x58c25c4521814a 0x19a41f18007070a))) (q (q (w 0x1f6c3e781110fae 0xcf41a48343039e 0x121423184650642 0x394203842d0456) (w 0x31415e811701ce 0x29f437986f90a42 0x345478681390ed6 0x29416e83191d82)) (q (w 0x2404258452183d6 0x4940e7838b08b6 0x3cfc149805f04fe 0x2314760811305ba) (w 0x9fe0528f0d1a2a 0x34c1768f1b0285 0x3b0413f80df01b2 0x6fc0f585210632)))) (q (q (q (w 0x75c38740d3814a 0x22bc1d18bec83d7 0x2f9c3eb427f893a 0xa121c5c33d0686) (w 0x354400c821b063a 0x114242838b08ce 0x12c60e787cf0faa 0x9fc5d7822905d9)) (q (w 0x1a84258822b024a 0x1f743b586450de6 0xb7479f8db7039e 0x4e468a88c5037e) (w 0x34c18c8f0d1d82 0x96c240427f814a 0x13742c087350963 0x356c31687e109b2))) (q (q (w 0x1fa430c85471c46 0x1f3c3ea85af1332 0x121445a875b0ea2 0x14ac15387e08a43) (w 0x130a153c7e509da 0x22bc26589570736 0x8ac6ad842b127e 0x279c15387e90a42)) (q (w 0x1f943b58a7d0e8e 0x9fc08b81cf0fba 0x3c3468a8ec10226 0x9fe05280d30632) (w 0xa9e26284ed1801 0x12140e7838b1531 0xa9c20384290456 0x3b040df80691cba))))))) (q (q (q (q (q (q (w 0xa9e7868d15118a 0x10bc15e811716ad 0x3b0413f82a71e7e 0x29406983191a2a) (w 0x5bc0b68f3e84ff 0xc6468a827f054f 0x13ca052c0a501a6 0x73c3ee40d3944e)) (q (w 0xe2e2098ea484ff 0x1f9c0e78e4110d5 0x173a290c0a50632 0x1b4416782ad0816) (w 0xfc428683030772 0x20ec40780ff0a16 0x24c3b587470dc2 0x14b6473865b1c4a))) (q (q (w 0x3bf414382ad0e59 0x1914350883b1cce 0x225c76889b28ad7 0xa2c2b5852b075a) (w 0x24c0d6876502ae 0x28243c78dbb109a 0x22d432d86b90eb6 0x1f9c0e7811311ce)) (q (w 0x220438980450632 0x15ae29080a51126 0xe140d38add0971 0x213479783e71112) (w 0x14243df80790f1e 0x1bec32e815f11ea 0x73c47386450cb6 0x21ac2b583190fce)))) (q (q (q (w 0x3432284c0a50e26 0xeb42bf45bf8d5e 0xa2c6d982471cce 0x191432e87650466) (w 0x15ac28485c1039e 0x1c4c18c87e705ba 0x28ac1414509814a 0xf9c1f1807911e2)) (q (w 0x1cdc69783850b02 0x22044448e670a36 0x10ac4fa456b9126 0x16bc76d856b0252) (w 0x279c32286a1001e 0x256c115456b94fa 0x56c119828b0a5a 0x143c0d6876501ee))) (q (q (w 0x196c2b5884d0126 0x73c08982dd11ce 0x220428483190fce 0x148629080a51126) (w 0x3941b484271009 0x1f2c47a80e71d4e 0x133432d80f70f5e 0x29e473284af09a6)) (q (w 0x203c42e845f11ce 0x3140e788771076 0x183222fc86b02be 0x3c642ec880501d2) (w 0x305c0728a0d08a6 0x44c22f842d0252 0x142429082bd10ee 0x3a605283190fce))))) (q (q (q (q (w 0x3a2229c1291b15 0x142429082bd176a 0x117e5dd8d3881d3 0x95a284c2a91711) (w 0x14862dd857d1c2a 0x2c4ee84371425 0x12f600584bc8a5b 0xf8a2b5c5f90ea9)) (q (w 0x176a2e7c34d11a2 0x13022f5c2bd085a 0x5c461e46118746 0xcd41e48b588c2b) (w 0x1d7c2918c1a8c57 0x19061bc83628a47 0x305236eceeb1895 0x1c8456346f78142))) (q (q (w 0x1844522470f86b2 0x1d566ce8e0e8c23 0xe0c4b58025044d 0x18823afc5530a7e) (w 0x22b409845118a22 0xcd42118a448ecb 0x1dce05081bc8ee3 0x30823eec2f51049)) (q (w 0x80469b47fd824e 0x217600483b290ab 0x21de0fa81ff1a1d 0x2cd243cce3d0619) (w 0x249444c48d182e6 0x24962a88b929203 0x24ce2db82411761 0x1de249fcd77183d)))) (q (q (q (w 0x35d42a8853b0472 0x2556439833a8ef3 0x21b24adc5951585 0x25ae445884f1336) (w 0x25de016802908f1 0x261e43287bf108d 0x1f6c3eb89fd0fc1 0x1dc0af84b4934b)) (q (w 0x1e8c6798d249363 0x27a60ed877e9367 0x1e224f9c1db0f05 0x73c4d649f583b6) (w 0x28ae0e787da935b 0x3ae253bc1cf0fc1 0xa4434c4a87935a 0x1dc0aa8c5c9513))) (q (q (w 0x2b660ec87a89533 0x201c21f858916e5 0x281c6e886310466 0xe342598c7d191a) (w 0x1c2449c8707121e 0x3afa21fc0770a32 0x3ae463e4afb87ea 0x22ea58cc84f1082)) (q (w 0x2d064d68b3580ee 0x2d8603b8e3b1ab9 0x1dfc180828f1a79 0x20b40ee81df0f3e) (w 0x369404b820096c7 0x16ec1e68991143a 0xa24147877f143b 0x2d8c42187fd1bc6)))))) (q (q (q (q (q (w 0x17042d784f71082 0xcbc19884f296c7 0x35ba5b1cb6316df 0x287414f829d1cd6) (w 0x1e7c08f87fd1086 0x2d8c0df89e903b2 0x36aa5b1cb6f09ee 0x17742dd862f0512)) (q (w 0x11242798621079a 0xc640da8c8108ee 0x6d627b81dd0996 0x21943c182511965) (w 0x16044c5883e96e7 0xa2414785bb0f12 0x262e2658b731bc6 0xe345c48add0965))) (q (q (w 0x2b7603b890f0d5a 0x1ff45b785b91439 0x2d8c4c58de50b73 0x76c71541b5836a) (w 0x18bc2ee86211317 0x132c4fa8add0eb6 0x3a2408f8e6a943b 0x18bc2ee86211902)) (q (w 0xa745b9c8b50eb6 0x28742dc8bb5853e 0x2d8c27b84cb0632 0x287603b81b5037e) (w 0xc642dc80771769 0x6d40df8a1d13e6 0x2aa20dac4f70996 0x101c4fe45b98bee)))) (q (q (q (w 0x15f449985ba943b 0x112461984f3079a 0x2292499cd7716de 0xf345e34b638ffa) (w 0x11245ddc4f3176b 0x2dca603c31916c6 0x24cc2dd8e15053e 0x112427983cd078e)) (q (w 0x13dc265831916c6 0x1dc60381bf036a 0x101c58387b0836b 0xc6441589fd05e6) (w 0x213c43684cb1116 0xf345a841b5836a 0xc645b1844909e6 0x27ac2dd41b5836a))) (q (q (w 0x2d8e5138bba9267 0x37f25b9c0771b89 0xa1a5ddc28904a2 0x301e03b82190d3a) (w 0x10661f885870831 0xc6c0928a1d08ed 0x3ae426587e11d82 0x2d8c0e781b516c6)) (q (w 0x6d60da8b631456 0x34e5a883cd01a5 0x16ec2ae859919c1 0x34c0da45878b7a) (w 0x29f449c8d52836b 0xa747624b6380ee 0x10643184c15853e 0x13f449c81610bd2))))) (q (q (q (q (w 0x170453e89a516c2 0x3d2a20cc0770fc2 0x284260fc15f00ee 0x38544004c21879a) (w 0x15747624c2d878e 0x311618c8818987b 0x18ba575c07715d5 0x2d9261bc30b186e)) (q (w 0x22144448b6587e2 0x2c1c7904c4b9006 0x160c20387e3111e 0x38d43188c4b13fa) (w 0x2d8449c815f1db2 0x33bc265807714fa 0x26c44d24c57836a 0x315e0698c5698bb))) (q (q (w 0x132c53e893916c9 0x1dc42087f91062 0x1ce25b2c86b10ce 0x132c5b14c89812e) (w 0x16fc33c4b6398ae 0x32ce67d87e298af 0x6d60da8b631c41 0xa2458c83191d0d)) (q (w 0x3b6258cc47d128e 0x6d42658b190eba 0x208a3aec07701a6 0x23e458cc88905ea) (w 0x77408f81bd00f2 0x10643f34b638632 0x1a840a7815f16c6 0x1dc22e864516c2)))) (q (q (q (w 0x32f63ad8dd08833 0x34c27b84cb0831 0xa243ae8b6f0952 0x10660da844f128e) (w 0xa344478cf70ae5 0x160c2c4838d04a2 0x18bc3188c4b16c6 0x279c49c86a1029e)) (q (w 0x29f43228e3516c2 0x10645a080770a52 0x13dc23e84cb0eba 0x2dbc22784a901a6) (w 0xbd440e4419836a 0x1b0451583190ebb 0x11f426589470512 0x33b45a0c07710d6))) (q (q (w 0x10660da84191082 0x1e7c76c81d9120d 0x3aec75f490780ee 0x376c2e0843f15ba) (w 0x127c570890719da 0x132c06984190c1e 0x113c279833708fa 0x284476c4419836a)) (q (w 0x10fe03b8a7d1272 0x241e50889fd1bb5 0x175c04b809b03f1 0x18bc0a785dd037a) (w 0x6fc51589f3186e 0x29f445d86af1272 0x2b5c216843f120e 0x1dc23e8c01080e))))))))) (q (q (q (q (q (q (q (q (w 0x30842168854887f 0x6f447b80970136 0x2d8445d814f13d2 0x47c03b83370996) (w 0x16fc53d48f783ba 0x132c47b87d71d72 0x95c2be48f780ee 0x1e2c39a809704b6)) (q (w 0x17a431883f1037a 0x20dc49c814f03b6 0x29f45b088bb09fa 0x11f403b856907ea) (w 0x77408f8a111c5e 0x17a622784a90996 0xfd453e85bf0fc5 0x23dc2f480771422))) (q (q (w 0xf341db833708fa 0x12a622784a9078e 0x10fc2548a1116c9 0xcdc5b784f70996) (w 0x6d422784f3079a 0x197428443378832 0x14642ee87110bae 0x211c21fc1d9168e)) (q (w 0x27f2254c0770f3e 0x13f43d485dd1676 0x127c2548077151e 0x132c0da847d066e) (w 0x1e8c21f88648953 0x127c23e84cb0952 0x10fe03b81b5066e 0x3112254c289128d)))) (q (q (q (w 0x1e6a27bc79f05e6 0xc6414482471b0e 0x1dc3d389470afa 0x11f452f81d915f6) (w 0x10fc24f84f7093e 0xf341e38419066e 0x10660da844f09e6 0x251c21fc29110cd)) (q (w 0x1e8c0ec86c10512 0x127c23e84cb0832 0x106603b81b5066e 0x106427bcec11175) (w 0x11f42658337093e 0x20aa19bc077036a 0x225c18c841985ea 0x73c5318ab68a13))) (q (q (w 0x14243f445e980ee 0x213c445838d0bd2 0x11f426580d310da 0x1ec2069c337036a) (w 0x11f4265849f151e 0x1dc19b81b501a6 0x2134180879e81a7 0x27f463987c4836b)) (q (w 0x4b4452433780ee 0xcda284c7fd08ee 0xcde03b8a7d0df2 0x1f8423b80f71dfd) (w 0x360419b899b080e 0x239c32d8a7d0df2 0xd5447745e980ee 0x1acc37d8df091ef))))) (q (q (q (q (w 0x944583830d080e 0x38f43de8847036a 0x1dc45a41b59082 0xcdc74a87c0920f) (w 0xa246408b07080e 0x298e03b84cb1002 0x13d42248b071901 0x6d60da831914c6)) (q (w 0x1c344448a710f51 0x298e03b88e713fa 0x16f403c82891d65 0x77408f89af037a) (w 0x29ee547879e94e3 0x12d40a78a711d92 0x29f432286f90d42 0x132c42188411612))) (q (q (w 0x132c531464580ee 0x298c4fe8ad894c7 0x1e22531c4cb1366 0xfdc1aa81bd1912) (w 0x21c425a8b09029e 0x132c53e89fd0df2 0x1d744354a7180ee 0x11e418c8a71151f)) (q (w 0x191453181dd023e 0x34c0da8509080e 0x75c6aa41b58ffa 0x1fc442087bd1092) (w 0x3b2a322c077105a 0x2b5e03b88e70e1a 0x2b5c5838407066d 0x2b5e3228ced0c8a)))) (q (q (q (w 0x1be44cd81551d15 0x2b624cdc07714fa 0xcdc4cd8407160e 0x266c0eb87c09337) (w 0x6d4265864515ae 0x1dc6f788488c8b 0xd5404b86aa9337 0x1e7c08f8b1d037a)) (q (w 0x266c0df89e903b2 0x29f437c84b5029e 0x13c426588431612 0x29c423c435580ee) (w 0xd5453181dd023e 0x19140da87fd01a6 0x6d46778509080e 0x1f5c75c8f4a836b))) (q (q (w 0x17a225ac0771b02 0x132c25a85099a2a 0x13d471d856a896b 0x75c6b88bbb1292) (w 0x21043e088650fb6 0x6d40698077096a 0x3ae46aa8848896b 0x1dc41687f10f7a)) (q (w 0x132c25a8cef0a12 0x36c2ed44b5836a 0x15ae23b8509914a 0x15ac07b84351155) (w 0x22ec62e840708ee 0x29f447386f90cb6 0x10d603b81b50996 0x101c23b81250ad5)))))) (q (q (q (q (q (w 0x6d42658ec118ba 0x10d603b843514ae 0xbd40a581251039 0xfdc3c181e3007e) (w 0x21ac26588bb19e6 0x17a603b88611612 0x34c21a88411456 0x5120dac4b5036a)) (q (w 0x13d221ac0e70232 0x12d65a883cd164a 0x6d2322c32f17fd 0x328a52bc0d3096a) (w 0xc64584820d0a4e 0x47c01f814a94c7 0x3b2c4e281dd14e3 0x132c473870d1b8e))) (q (q (w 0x6d43fe8a6300ee 0x334256bc0d314ae 0x193a59dcdc7183e 0x17a44204b4785f6) (w 0x2b5c06984cb1676 0x2dea2f4c1b514ae 0x16545a84ad7825e 0x2d46278895a9677)) (q (w 0x2c2413f87fd14c5 0x2b40348ca494c7 0x1b145838a2f0376 0x6fc22e847708e6) (w 0x1f763ee888e96c3 0x2d84203835507ea 0x2d4418c87fd03b2 0x6d406985e914ae)))) (q (q (q (w 0x17a452b8b51150e 0x28aa0dac0d3036a 0x6d44e789f314e2 0x6fc0698a5714c6) (w 0x6d606988c10bd2 0xafa1aac65919a9 0x3a643db45e9918e 0x176c2ee85fb0c32)) (q (w 0x16dc2a185550baa 0x113c23e8947100a 0x3a4c19b83f7080e 0x11f445a88bb0ea2) (w 0x191426584f5079a 0x6d40698923089e 0x6d425a8b4100ee 0x34943cf433781a6))) (q (q (w 0x101c2848d56896b 0x22bc56c84b513fa 0x1dc265847d1176 0x258450e8870896b) (w 0xc6425a45099086 0x22bc27b84cb0a12 0x13c423e84cb0a12 0xcdc0da80d300ee)) (q (w 0x13de6428c24896b 0x12d443088af1365 0x132c19b84f109ee 0x1f1a19bc1b501a6) (w 0x3a4c1fa84b583ae 0x2c1227bc0771176 0x14263e288850522 0xcdc23e84cb09ed))))) (q (q (q (q (w 0xfd453d44f7836a 0x1dc23e88bb1d7e 0x191466f88ae8c8b 0x13c419b81b50996) (w 0x251a19bc0d309ee 0x2504168831504de 0x113c06985f314aa 0x21e218ac1b5066e)) (q (w 0x1c44383865d15ba 0x2bec74944f784a2 0x1422322c0770a32 0x11f418a864509ee) (w 0x132c0da8337093e 0x74c25486c0862b 0x1e8c265847d0f82 0x1dc0da8337093e))) (q (q (w 0x11f426586c1087e 0x127c3d187c103a6 0x1dc0da8337062a 0x74c4b88b0883a7) (w 0x6d419b849b01a6 0x13d41e68b0283a7 0xc560da81d3089e 0xc542788c851611)) (q (w 0x6d419b849b03a6 0xbcc41240d381a6 0x1a9c6ca41b58f56 0x1e1c10c877a83a7) (w 0xcde03b869c862b 0x15d221fcd7715c1 0x73c4d244a9839e 0xf7c1c68dda89ef)))) (q (q (q (w 0x74c503450980ee 0x11242278a9283a7 0x191617a889a8aeb 0x8644124659990e) (w 0x1dc3b5469d90fa 0x1f0617a888e8ed7 0x1f4a430c1cf0fcd 0x1dc51d4879839e)) (q (w 0x2a4c2ba8d28916b 0x280442648bb81a6 0x6ae03b81aa9247 0x118a0d7c077035d) (w 0x1dc28c446380ee 0x6b603b81ac8a33 0x12da0d8c0770361 0x1dc25944b780ee))) (q (q (w 0x119e03b84668967 0x1192234c07708d1 0x1dc25c446580ee 0xf7e03b83de8973) (w 0x258a4b0c07712dd 0x1dc32f496380ee 0x1b0603b86c08cbf 0x29f24b7c07714b1)) (q (w 0x1dc47349b380ee 0x1db603b876c91cf 0x2cc2500c0771519 0x1dc3404a1d80ee) (w 0x28ee03b8bee8d03 0x27ba52ac07719a5 0x1dc1fc49ef80ee 0x295e03b8c7287f3))))))) (q (q (q (q (q (q (w 0x2e8a1f7c07707dd 0x1dc45c4a5980ee 0x298e03b8d729173 0x2a2a538c0771ab5) (w 0x1dc0e04a7b80ee 0x29f603b8d9e8383 0x32ea39bc0770e6d 0x1dc71c4a8780ee)) (q (w 0x24be03b892e9517 0x31a2546c0771c89 0x1dc5854add80ee 0x2c0e03b8eca95c3) (w 0x3902585c0771d29 0x1dc2574b3180ee 0x2d0603b8e76895f 0x3aaa55cc0771571))) (q (q (w 0x1dc3b44b5180ee 0x2d8603b8ec68ed3 0x29fa5b1c0771df1 0x1dc75e4a7f80ee) (w 0x2dbe03b8dcc96cb 0x44a052c0770149 0x1dc53c411380ee 0x2dee03b8e2494f3)) (q (w 0x355254ec0771539 0x1dc4884ba380ee 0x1de03b80e89223 0x119a074c92d1789) (w 0x1d543e9492d8dea 0x135c54c47559afa 0x1a661c6869889af 0x12f254cc67b08d1)))) (q (q (q (w 0x1a40cc44bd8052 0x123c24986d09777 0x124e18c8826891f 0x754450c8a10359) (w 0x4a44b34bc582a2 0x2fbe0978c7892cf 0x174e31085d305d9 0x6b25ffc9af0ac5)) (q (w 0x33c3634c1f82a2 0x10ac52e4c21887a 0x30de61a85d294bb 0x31166d78e730ca9) (w 0x30de23c8c3708ed 0x91611085550489 0x293a625c5ff1551 0x2ffa62ecacd04e6))) (q (q (w 0x11dc31285d3047a 0xbbc0fe423d893e 0x85c124824f0ca2 0x1a8414282830426) (w 0x31a60578f2c97ff 0x512639c0e70332 0x321601f8c7992e6 0x321443a8b0918e5)) (q (w 0x132c5764c8581ce 0x1d6c642889518e6 0xa24148888d120e 0x6f403c8de117fe) (w 0x202c41c80c502ce 0x76c3c68319104e 0x7643d681d70f92 0x2bb60e787e5037e))))) (q (q (q (q (w 0x31ce04d80970dfd 0x50a0c6c18d0175 0x5a437f80371c96 0x1e345768c73037a) (w 0x1eb40eb87c903b6 0x6fc0e787e503b2 0x32161d68a6895db 0x224a644cf411611)) (q (w 0x2ec09f862105ea 0x39e40cc81970d36 0x31cc37f806902d2 0x209c57681150236) (w 0x1eb43e4878d0632 0x7640eb81db0fca 0x239a37fc1bf039e 0x24e44d94aed8cb6))) (q (q (w 0x6640a080c298e7 0x5a40cc4ca380e2 0x81c2b34cbb80d2 0x33161bf80429987) (w 0x124a669c2511401 0x124e24f87ad05e6 0x378a66fc093148d 0x2234672c2910dfe)) (q (w 0x292c43a8335184a 0x114422783350b5e 0x1b441b98b2299d7 0xa3417d86550e9a) (w 0x378c3a883bf0516 0x1bfc3138907166a 0x10e423e880b1072 0x12b413d85709647)))) (q (q (q (w 0xdcc2318a1d0a66 0x325437386cf06d6 0x293c17c887f191e 0x1cbc37a83bf0512) (w 0x239c59a8de30e3e 0x216c3d681d90eda 0x2c8c4498b8b0942 0x1cf444386390b02)) (q (w 0x20e443a8ceb111a 0x10e419a847d1016 0x28da250c44f08a2 0x9d406147ad86ee) (w 0x28de37c84b884eb 0x1bc637886f90965 0x2b42591c40f1169 0x103c25c4ceb8dea))) (q (q (w 0x9d6137827499db 0x164a678c1d10fcd 0xf1c1d74cf59a66 0xcec5668ab099ef) (w 0x21745e94cfb936a 0x21765408b8b1262 0x33d6129824d19e9 0x209267ec25f0619)) (q (w 0xac41724cff8632 0x349605381bc9a1b 0x2aa430ec6430c39 0x34de00783ae9a67) (w 0x2a92218cd290861 0x53c5234d298aa2 0x291e26089b9070a 0x35ba5d4c5a31751)))))) (q (q (q (q (q (w 0x2aa43008a9f18ba 0x16845c789269a73 0x2b340098011001a 0x149c3008d3918ba) (w 0x149e5548c4b153e 0x279c29788cb0ad9 0x146c3b589b30e3a 0x35ac6c18941122e)) (q (w 0x16042d185950f6e 0x18942ae85431aee 0xfa403c88f88c03 0x1a8438e852f067a) (w 0x146c2a18de10ed6 0x1ce43db8941122e 0x346b68d83138e 0x15746bb80130022))) (q (q (w 0x18042dd82890c4a 0xe7c5ef833a9197 0x2d4248bc0a107ce 0x1db432d891f11f2) (w 0x246c032807911ce 0xcec46288d5073e 0xa7414486210bfe 0x16ec13389c704e2)) (q (w 0x156c30088cb122e 0x232c1008d770c4a 0xc641e38cbe84e3 0x18ec31f85ff0676) (w 0x245e007855b1aee 0x18fc2ff87d10675 0x247c5c080790c76 0xa242ad8d770eda)))) (q (q (q (w 0x189414e8271122e 0x232c1338e9f138e 0x2a42138c6010b76 0x17fc19d87d1878e) (w 0x156c6bb863b0c7e 0x232c74f82710c4a 0x1e44b042718c02 0x149c63182708c03)) (q (w 0xa3410a8a8684e3 0x34bc2b983bd161e 0xab44d989e704a2 0x9a431f42158b9a) (w 0x232e2d189c7185a 0x1fc43b587470429 0x232c423884b0a36 0x189c312855b0676))) (q (q (w 0x96c42288430b5e 0x17745d68c631ade 0x149c31085f30bfe 0xd04297421584e2) (w 0x210e37a84688a4f 0x1b840d8846107bd 0x245e65c89b288c3 0x246e0f781f30ae5)) (q (w 0x12e40d883dd08d1 0x249e510876c87bb 0xe601c81210285 0x11f4510c4d10a31) (w 0x2d4601481449553 0x239a616c0e70331 0x11f459a4c4b8e1a 0x32fe397876c9973))))) (q (q (q (q (w 0x2a0e2c189071505 0x32d269ccb951181 0x32d61f383e90736 0x2bda2c8c2090b21) (w 0x313c1f44235846a 0x2e54312453d8a7a 0x34f638e876a95ef 0x12e2493c38d124d)) (q (w 0x31cc3184d45871a 0x35561e383e29aa3 0x32c21d804b0d8d 0x1bec5468a57156e) (w 0x239c32d81ad0032 0x2cd41b881510d02 0x6412689968d8f 0x1a040d6830d0092))) (q (q (w 0x26cc35788e70cb6 0x11fc24186d0932f 0x24b649688e694af 0xa645a34ab78686) (w 0x24ea14ac31f052a 0x14d214cc3fd0802 0x13121fec51f0436 0x1c12690c4c11a42)) (q (w 0x1bc26adc129025e 0x15ca378cad1081e 0x21443ed4cbf997e 0x219a428cad108ce) (w 0x18dc2d54d5d82be 0xac450045ab84ee 0x245648a880c9403 0x20d26b6cc250429)))) (q (q (q (w 0x35ce19183270ada 0x2f1a6becb310fc9 0x16f25e3c5710b02 0x2b144464d839bca) (w 0x11a421d841a9b0f 0x165c67d4d8d88ce 0xc6417a882699f7 0x18b422285ec9b3b)) (q (w 0x17b6483875b1aa2 0xbbc34387490ece 0x378c144828b051a 0xc6441386ff1016) (w 0x38123a4c8951b3a 0x1d9e43a8acd171e 0x1d9c2a884931725 0x367444987490942))) (q (q (w 0x30944658ee08927 0xa2463689fa8ecf 0x94459a8a870996 0x21fc10c8767110e) (w 0x21d423e84a10926 0x1d2418c88270dfe 0x29f2249cd9d1126 0xa340458091132a)) (q (w 0x9445438c070516 0x1e0410c8839110e 0x85418c882710fe 0x1d246ce88930926) (w 0x36744498493172e 0x18fc13485788927 0x1bfc2498d868943 0x1d261288adc8927)))))))) (q (q (q (q (q (q (w 0x1d9e37f84931af9 0x3b6a413caed11e5 0xa346d9487f9b76 0x23e44fdc28b1127) (w 0x378432e86a104a2 0xf9c1c28bc69afb 0x26cc4f38d7d00f2 0x21a443f888704a2)) (q (w 0x1bfc18d82dd0ece 0x1d9e672888d0926 0x20c43fc2dd1af9 0x6a41854bc78636) (w 0x1a044bf8e129afb 0x378432e89951afa 0x1f945e388869afb 0x2f1e3b3878d0926))) (q (q (w 0xf8c58d86b51129 0x131c5f684cb09da 0x53c0a883a70f92 0x21d447981ad10d2) (w 0x19dc24987e50dfe 0x20c35d89390d72 0x6b26c3c4930fca 0x1bfc5044d9d95da)) (q (w 0x1d9c3c68bc71b0e 0x35423b3cce5111a 0x16ec44a8581188a 0x202c41c83691862) (w 0x1b423c6c9070eb6 0x216c19f850d07da 0x13141c28a5b07be 0x2fb419a8439166e)))) (q (q (q (w 0x1f243c6868516ea 0x21a40a7815102b6 0x6b4144828b051a 0x236c6d486e10f7e) (w 0x20e40498de111ce 0x1f9437f88751016 0x1a16425888d0926 0x1bfe049887f0635)) (q (w 0x221a3c6cee5098d 0x1d9c42586850dfe 0x124e24987e519ca 0x1a32342c8a1063d) (w 0x3f453c468d81b2 0x1d9e01d81488dff 0x23da3e4c1e31a35 0x48448547e5865e))) (q (q (w 0x51c1bf88e09017 0x2cc0a348398286 0xa246f540b38292 0x61e0c3818c9097) (w 0x187c2ff8a170c49 0x216e04983de831b 0x21a60868a9917d5 0x21d626389a70991)) (q (w 0xa9613989b50549 0x1a9e18f86a71ba1 0x1bcc59a8c0508c9 0x32cc2da487f8ed6) (w 0x4ca443c7e30fd2 0x1192446cb8b172a 0x340244acab712a2 0x112c21b48a183b2))))) (q (q (q (q (w 0x23de148889091c3 0x242e62188e10c41 0x19f65bd867d10b5 0x213c42082910d4d) (w 0x307c3f446a79092 0x17dc6e749518f9a 0x7f47048960934f 0x3fc164823303e2)) (q (w 0x285e14580ff15c2 0x1daa54cc0df03ed 0x24544b74ae18de6 0x8a461a88e2922b) (w 0x19e4357830a91c7 0x37424b7cd7114c6 0xc2c2e3c9b10b8e 0x19e435786f91272))) (q (q (w 0x2f1e26888f302be 0x11ea61ac40708c5 0x31161ac842d0252 0x2f5a3b3cb950ecd) (w 0x13a45b64cb389d2 0xcc42ff8de699cb 0x361e24285189a37 0x367e198841d1371)) (q (w 0x79261ac3431869 0x369e05f80bd006e 0x9b26d5c09d18a9 0x3ba44a5426d8a4a) (w 0x36de7668d149297 0x175208ec1210239 0xa7c1224dc18be6 0x32ee0ef8cba848b)))) (q (q (q (w 0x18aa68dc3391a35 0x2534308462b879a 0xce619c8d9e8c23 0x2ba24a6cd771421) (w 0xcc42ba4a1194ca 0x2ba60e18bc48aeb 0x12ba4a5c0091295 0xc9461041c98392)) (q (w 0x30860f18ca2978b 0xe2a428c45d10a1 0x78c73c438b864a 0x32260f18c889947) (w 0x2e8a67ac1ef19e9 0x19dc4fb4ba383ae 0x183c05249f7835e 0xcce19987e4814b))) (q (q (w 0x8f23b3c1210ecd 0xa3c342423d824a 0x61407a40838106 0x18f41e68d0281eb) (w 0x8d61458234830b 0x1a165bb835f0db9 0x1b7622189ab1285 0x1e2a3f2c0ff0f45)) (q (w 0x315c47a4085810a 0x315e2d68ac296ef 0x165c2dd8c910b6d 0x14c0d04c9193da) (w 0x66a0bbc17d02ee 0x3bdc3eb4d9f9d3a 0x35160af8d449b8b 0x372e4488b7710cd)))))) (q (q (q (q (q (w 0x5f26d0cda104ad 0x67468a4dcd80b2 0x134c3634ddb837e 0x256e648895a8d8f) (w 0x2aaa6f3c0bd1389 0x1f8a6f5cdfb04ee 0x4647964def9b96 0x10d645784349bf7)) (q (w 0x213a6fec07107a5 0x24c4244e0589a2 0x4640724e0f8fc6 0x38562fd8ca09c27) (w 0x21020bbc1770335 0xd0c2314e059c0a 0x388e14787829c2f 0x2e9e2638ba70991))) (q (q (w 0x389651d86950e45 0x9b62bb826d0afd 0x293271ac3a91e61 0x293605f80bd03c6) (w 0x1bc271cc3191189 0xf9c1f48385067a 0x208408687de8de3 0x2d265a4857c9c77)) (q (w 0x1462635c44f18d5 0x4043d34afb95f6 0x38f670b84651042 0x2d2a71fc51708cd) (w 0x127c23b4b4b875a 0x336e2cb8cda9c83 0x176a1f9c5f707e5 0x1b141d684770d7e)))) (q (q (q (w 0x52a2fbcdc90852 0x1d9c090803b01ea 0xdc0f081448077 0x390e1f9826c81eb) (w 0x391607080df1209 0x118c5ce8d051c75 0x2e762318d6308ca 0x1462682ca051bc5)) (q (w 0x22f43ca4e3b9cda 0x4b60968d58917b 0x4420c0c3710301 0x8aa000c0050002) (w 0x1623e84851a9e 0x1ddc46282511345 0x1f842f5807916ba 0x15446358b969347))) (q (q (w 0x11dc29b85d29a9f 0x278229bc12508f2 0xf5c25949139226 0x118632d84608967) (w 0xf4a6acc6af13c1 0x57c40e4e6580ba 0x1e2c0e58da89cd7 0x70c3e341cb940a)) (q (w 0x1b7c3b641c38fc6 0x239c2308a369cdb 0x1186049838d1366 0x1c3a51bc1cf1661) (w 0x1c3e46683e900ba 0x1c1c18f81810a31 0x19e433b86730d72 0x39c650580d28ce7))))) (q (q (q (w 0x1e3a739c15515b9 0x2c67c4e7583b6 0x323c705864e99f3 0x301a705c2ef05e2) (w 0x365a73bc24f0116 0x8bc2984d97820e 0x1674250422f846e 0x14c61088a868943)) (q (w 0xcea67dc33519f5 0x126423b4df59bea 0x1c845a64e7d883e 0x364a390c3531a6a) (w 0x364e20f8a331932 0x29f4745c2df150d 0x3a2c4f74e9384a2 0x3a560eb87929d17))) (q (q (w 0x237a683cd071045 0x1eb419d4e9784a2 0x1b841ef47ad97aa 0x3a662de8a0497ab) (w 0x6e468f82391ae9 0x29ec6c88adc9a3f 0x17cc69c8e1e9b23 0x10612180409c3f)) (w 0x3a6e64c8d350675 0x3a7604d811b0379 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,10256632915856673923083),(2,1094495115034959961),(3,14794586003383372562438),(6,1026919682631073927),(8,1026919682631073931),(9,1026919682631073939),(10,657604719695413264),(17,60452784991338113027678348),(28,6752269527285920596103),(29,2776753150629150739168869548309217632859603079),(32,128102769434758),(53,8892109854235140694155),(57,1139523417747366029),(58,9334975834338937225364),(59,1117019163707261062),(65,17594266632209),(66,1080943082922958863),(82,126456119214201),(86,10201727009),(89,7969682573058819367055),(91,71334740848004539675189385),(105,1094496220117393614),(116,76473745663681218024734920),(122,65287861012938631364616327),(137,1117024664419754118),(142,824242854582894622),(150,968374535332282392),(154,963870386017198219),(158,5050884557557899726109563908374667),(169,856725236946700783730016108570),(186,86871888846983),(187,544759510679432752772762730642),(188,1040418382992457758),(192,5760432135305337587709905188659226),(193,6715331001493094449206),(194,9335174031760976093372),(195,8154168030943002083464),(198,9335174025162899685575),(201,6973661979718022447240),(210,74962293200719308108980422),(211,1414189112973738015),(213,1288047087694594070),(214,1288047087694594062),(215,1288047087694561294),(216,1288046537603203086),(217,76473524235186243397812378),(218,131953610391664),(219,9298244509316563935374),(220,136905372786854),(224,1288059732078338073),(225,1080950782457413665),(228,50033617788953),(229,1950190589711351839),(232,9335174030106943537182),(233,563012083009683488),(234,175925081907217),(245,702641815480746017),(250,91819019944070),(251,94018043199622),(252,98416089710726),(254,1819482839713120290),(255,92918531571846),(256,95117554827398),(257,99515601338502),(263,194621209362531),(266,1139547611097399374),(270,10847144912192706764806),(275,100066833784966),(276,126455112851590),(277,1753174),(279,196819494387753),(280,891425031574052344718489616454),(282,33853797224871843798065186),(286,9187559539076192723097),(290,8892371075658583056529),(299,11544125578),(300,15704883371),(304,131953609793590),(306,15680218877804174196748),(310,129206173728936),(312,9335174030109896728654),(314,851275448067432584),(316,138554573168781),(319,15369224225),(329,981896329801457810),(330,14316114619602106056721),(332,213310893473809),(338,1121506820013531280),(339,8080385559347973898273),(346,36272091640008663909163026),(351,100067639189650),(352,133053122248883),(353,133052988022930),(354,133053122240658),(358,100065222451254),(371,16309215445),(373,8892371093253520957623),(385,74957828277907669257617432),(394,1035927979517337616),(406,1805989635164799042),(409,118210990121095),(411,303),(412,1139531116678127770),(421,12027736546106405347334),(426,176479200444520),(427,8892398125847945208020),(430,9335151509361906786461),(439,891425031574052344718489354278),(453,284752506234715910803514540038),(457,12765628834200420605963),(458,12175256455500821782538),(459,32039633624114613744893962),(460,12175328519691929477130),(481,819742552953331766),(482,307042076882487431396084695084),(494,57496048109911269118111202800784588822),(495,1504245711217672206),(498,968387732895309959),(503,517972787932479526),(505,136905507037365),(508,50583642390557),(510,108211921663782136048041991),(518,7017998476881165118530817162952710),(522,8892357563211104788625),(523,916177787583101432530488442964),(524,138550679928953),(525,12470512453668838203410),(536,599232500292505204447992463560),(538,564565645203929936007949082760),(543,9298280541963685781725),(545,1040449725315596422),(553,73450656243292862095245459),(556,134702188167317),(557,9335146994218279608473),(559,1139544860908748956),(560,3948013107173992423450),(561,1540279456911474758),(562,1540279456911474710),(563,1540279456911376406),(564,1540278906820018198),(567,73752592532275843088703636),(576,15839617196),(580,136350045495326),(581,136904701575369),(583,1837517581335412761),(585,1982578),(586,481935193411280929),(592,139103993299117),(593,136904701452441),(596,136351656951841),(599,409875396994261017),(600,15839617069),(601,12765561280206010441799),(602,131951865233441),(603,1558296054712582170),(604,1558295504352788506),(605,16308723859),(606,1089990971020664967),(619,562999986166775837),(635,70730204155700334916419617),(636,1094495120471548054),(638,8389558363),(639,172627016982570),(640,8043496572600890507354),(641,3506207),(642,124829228345221518832894039),(643,599233709255209296722970951818),(644,100954161428869262558674958),(645,12322888959833657655327),(646,8296213655892576140887563882840074),(647,43432857034774),(648,623997044361407791259945992392),(652,193520221224992),(654,194620672491619),(655,194621209395299),(656,1085497268340605066),(657,76171477306278366437531848),(659,13208337187768711700553),(661,1139547061408899307),(662,8929206034605582499975),(664,11207573546),(667,75264229494199290384801945),(670,8560329695527897055409),(676,2454431560583041301546289728946210),(678,7464223873909382567507512227364898),(679,14362787926),(687,69521130730605173787492486),(688,9335174031209273827480),(689,1080992019110232232),(690,1117020816129196200),(691,1117024664621220008),(693,1094493471136956598),(698,1035949424760234190),(707,75264524660099074420359198),(709,63140865388220204789723465664258441250),(710,2068998919981883390543564107759622),(711,277331515939561726010775109666),(712,9335174029561348718773),(719,136349643120727),(722,1121528812594897041),(724,76473450484245344258850973),(725,130307833176253),(726,1135039063399170220),(732,9187573055923462799541),(735,1878134643665625119),(739,940939006552489657315124207647),(743,118211393167499),(745,9187451442237627744406),(756,534845109700731785034201186440),(757,133605092679827),(758,13724940606771676676148),(760,503638508511097502809358106138729496510498),(763,8966176086696251818199),(768,78617229123606),(770,9335156008563756302517),(771,9335169527061702738093),(772,9150688575523980214422),(773,1135044011537268916),(774,1135043461982617780),(776,1053963273782313099),(778,990912328840241299),(782,75264635318065312367788238),(788,152227352245898735853438927594917670208271500682146261843334258760),(789,1090001416650145997),(800,1049465170840576134),(801,8597218685024632193230),(802,136355549659191),(803,14351864145614343323654),(804,120410415939723),(805,14499438098204019736582),(806,14647012050793696149510),(807,1747425245675192354),(808,14942159955973048975366),(809,15089733908562725388294),(810,1842000837849972770),(811,3449143),(812,136355549659318),(813,3514655),(814,3547451),(815,4612172457770786373706),(817,3318031),(818,3186967),(819,118477903405421912725274630),(821,3318039),(822,3186971),(823,3318043),(825,86743822055515475094511642),(826,3514653),(827,3383583),(829,2810143),(830,2914918868503589281814),(831,136905573982361),(832,17594266632214),(833,1769943243812044834),(834,9150666051478529237127),(835,1805972040831008802),(836,1769960838145835074),(837,3187043),(838,120960977133715),(839,252556090431464455613664477190),(842,3187015),(843,26391097901070),(844,3984978655114472849422),(845,134706416558269),(846,1080990366620844071),(847,131951596527640),(848,3547439),(849,282266651374322594358569009170),(850,16711065689),(851,76171182054774994840961056),(852,3547447),(853,927821796849270862),(854,3383611),(855,3416379),(856,108208048433055081740124230),(858,208923115102300),(859,80273610948675),(862,3088705),(863,98416425255046),(864,50583440850976),(865,3547457),(866,118761685926023),(867,3357604677684390256669),(868,3219805),(869,1787975236655317058),(870,3318091),(871,1824004033674281026),(872,1837514832556392514),(873,3318099),(875,3187019),(877,711649014735487006),(878,127008023109814),(879,3481935),(880,3514703),(883,3187027),(885,1035908187906162790),(886,12507189738243388162054),(887,3383639),(888,62567150558338534093815895),(889,3449175),(890,3514711),(891,129206509101195),(892,3416411),(893,3514715),(895,409857804808216601),(896,307037240588872625725987373084),(898,1080944184179867760),(902,3514721),(903,1040450275608486086),(905,1116972981198831736),(908,29922832695026112912244742),(909,136904768684149),(910,3449191),(911,3481959),(912,127008023060618),(916,8276109519629990815796426610901030),(917,3383659),(918,31132275059505803405967370),(919,3481963),(921,132506654941382),(922,277331515939597768003812868140),(923,517972787932512298),(924,1053922586415644778),(926,1139544862318485724),(927,136355885326525),(929,16711876725),(930,3416435),(931,3449203),(932,876570),(935,10551929453568162258970),(937,3449209),(938,963870386419859479),(939,1058472916629209118),(940,8634058125027981770890),(942,119858982232154),(943,8892371093802672767158),(946,534855084371860353594118299794),(947,616563055863014316976903454855),(948,563013732679901276),(949,420),(950,424),(951,4243215057748501389391),(952,8966171583096624423118),(953,7637672709877644050571),(956,136905372786870),(960,16980517099),(962,15369109617),(966,8892321555856307388570),(972,684627416971264024),(982,8670996655769617293516),(987,1026919683100868776),(991,1288079526508888095),(992,136355548889143),(996,65289410557456870878118033),(1000,121509928083591),(1006,136355549462640),(1010,8043465012764586795031),(1014,819735405792378934),(1015,1099011914372661460),(1017,136903627784393),(1018,19949194705720122695368719),(1019,133605361115283),(1021,981864992377716826),(1022,1094493471136538771),(1024,132505983885488),(1026,76473708761179824573808840),(1028,76473524235186243129000075),(1029,824242854582894678),(1030,172626681258013),(1032,1035948325181448397),(1034,1135006073687965820),(1037,67133518578307852735244202420654637090),(1043,50029926801422),(1052,68916926097736737762754708),(1055,1630362445917413455),(1057,1932092074401251350),(1061,9335137998015349202993),(1064,846816880043695580120248672326),(1065,5132066196407620030196673905549516),(1066,9298240006262598221958),(1067,136351656935452),(1069,1504245711217672223),(1070,616564870211096047189250138316),(1071,1135024762164027481),(1072,136350046027809),(1076,26297162157928485549760526),(1079,74962367019223544285446278),(1082,9298145413631751454874),(1083,9150666051473898553478),(1084,100066161770529),(1087,8080367507011749019670),(1091,911200040096166688525549699102),(1094,616563056342643159948204327046),(1097,11585068718337221296170),(1098,846824135369770900105581944854),(1100,1094495120471548102),(1101,136355549659256),(1102,196819561537603),(1103,196819561537571),(1104,113259899133985),(1105,13892935819),(1106,133604757127314),(1107,8855153312943353757789),(1108,1288079523354763286),(1109,10552654622726823018518),(1110,118761685901447),(1111,1026940026482163865),(1112,563012083009470496),(1113,13872496542763753201752),(1114,50583642456090),(1115,13893189647),(1116,544999334170386520),(1117,69521389070625237620080840),(1118,136350046289950),(1119,131951999713310),(1120,139104933011672),(1121,594245071879327059109264850984),(1122,10604380193),(1123,7969808679346547925128),(1124,968389932254576791),(1125,1139543212648145069),(1126,127008023109834),(1127,9150666051479401988294),(1128,1058466873409265803),(1129,8412670174545636294795),(1130,13892804747),(1131,1711436585663029293),(1132,129206509478030),(1133,3547423),(1134,118211392708743),(1135,1360143716006101034),(1136,1103514964244193426),(1137,126457730105511),(1138,1080983767806247005),(1139,428),(1140,2482463),(1141,13892116495),(1142,113812742332561),(1143,8412683683694915035271),(1144,1049465171377447046),(1145,1288079523354763278),(1146,157236269932558),(1147,138554572242993),(1148,166033436835854),(1149,139104596893867),(1150,26391097901082),(1151,139104396075240),(1152,601708682971479263127449272524),(1153,136904768675993),(1154,1139547611231568050),(1155,413),(1156,1121530463808848073),(1157,1121529362753675410),(1158,1058472920723611849),(1159,3383643),(1160,3394610785512663367712),(1161,190772985389082),(1162,225197575635181590),(1163,63779392602162),(1164,1134987379708313724),(1165,199018785882147),(1166,1630433364417462346),(1167,3481903),(1168,26390829465614),(1169,9298276038911934242894),(1170,9187564043225710379214),(1171,486447589735653418),(1172,599232500292500697545736077446),(1173,21073649690),(1174,48384350666774),(1175,56628540211214),(1176,1035947225669755014),(1177,175938035613728),(1178,1139536064883155144),(1179,1117010367546597430),(1180,3416445),(1181,1747442840008982594),(1182,16309330098),(1183,9298280541963685626060),(1184,139104933011634),(1185,127008023109774),(1186,1139547611231748312),(1187,132505983983792),(1188,139104395829424),(1189,113812742324363),(1190,1117025214578606280),(1191,8486484121853924925523),(1192,86447493973113646958772238),(1193,8633787858466026315806),(1194,1080980472493310064),(1195,8486470663288824971398),(1196,1135026963468754974),(1197,76473450479740094693097652),(1198,133605361377458),(1199,66196252509633430609363084),(1200,17594266599438),(1201,1771058585456223633422),(1202,8892371093803075444872),(1203,972895731307700371),(1204,118211795427475),(1205,856730678146176996341057290266),(1206,1035914786183626779),(1207,8043483005169172733966),(1208,2040037),(1209,132505715417264),(1210,3481969),(1211,118761685377159),(1212,129206173802669),(1213,1094495120404168850),(1214,127007485730951),(1215,14351864145615215878150),(1216,481935193209569311),(1217,132502963200105),(1218,118211392684167),(1219,86446830160570457639878687),(1220,1035947773277192231),(1221,136351656837153),(1222,8412701705241055789210),(1223,9150666051477522792621),(1224,1135037413930401964),(1225,113809588076679),(1226,19949305395197262369472518),(1227,2170381251393425953214700204539922),(1228,9298275992726473170974),(1229,131955220398112),(1230,166033436753934),(1231,50780788071051228687237254),(1232,136355146186807),(1233,601709589186174566841585885214),(1234,70730204155700334916419614),(1235,1121529914053157045),(1236,16644243511),(1237,15503319175),(1238,131951999180833),(1239,128107534688406),(1240,1558296054712647711),(1241,416),(1242,136905372827849),(1243,1612345298024710199),(1244,9335079442422691332250),(1245,15771852939),(1246,129207314800782),(1247,15771754635),(1248,1121530463943221430),(1249,1139547611231772854),(1250,16107815056),(1251,139104396075178),(1252,8043748777478558138458),(1253,111834973357709642949214290),(1254,127006882054278),(1255,119856968712225),(1256,7969714102104837243027),(1257,1666395090623021111),(1258,9335079442422691348680),(1259,118211393175753),(1260,74961333870937287085711431),(1261,1058459725241376906),(1262,968391031765778567),(1263,139104060407989),(1264,172631043530778),(1265,1135043460169924701),(1266,59380809154586),(1267,3416427),(1268,113259361976353),(1269,21476286496),(1270,15772262570),(1271,409642),(1272,132506990731465),(1273,119856431841313),(1274,128652524994593),(1275,216190376380383246),(1276,138553096110173),(1277,1414192958781399082),(1278,481935743771099215),(1279,7707625162205849334604995238436898),(1280,63225609928730),(1281,1058466323049865370),(1282,16107307057),(1283,1711436585461702748),(1284,21475098641),(1285,1094495120404332698),(1286,118211594494102),(1287,127007485845639),(1288,1090000317138518221),(1289,968389382498336903),(1290,8412701704141543784598),(1291,846777282889565315709932871698),(1292,16174129201),(1293,120410617782426),(1294,846853145309220565352855535686),(1295,16711876713),(1296,1585335794418778144),(1297,113812742332567),(1298,15772237962),(1299,16309264597),(1300,16712106089),(1301,119857371365409),(1302,139104060383445),(1303,48060409819999336426815512),(1304,977398780709625990),(1305,16309199026),(1306,133605361361050),(1307,745503),(1308,10551929440923711389721),(1309,846849518089030855946956030024),(1310,931039717331005828323848421448),(1311,68725584314442),(1312,103367400792108542938767439),(1313,19260588058),(1314,8634067138824709456076),(1315,344403642784541989143871934271339628847118),(1316,916185041101089603360561643547),(1317,9335151511563212128460),(1318,60150553536432805996773516),(1319,136905372786864),(1320,3357699280217754058767),(1321,16174096433),(1322,827016490278240978391219650574),(1323,1837517582073692226),(1324,63779392733266),(1325,564565645462391544464620978314),(1326,8523382168583599734931),(1327,68725584363552),(1328,932353985725317264),(1329,10552519480644684996622),(1330,139103993290957),(1331,139103993192653),(1332,1139531115805270173),(1333,8634116677871190270156),(1334,132506654793897),(1335,1837514832757751874),(1336,68727597850716),(1337,60754426100887966954143883),(1338,5903674262249203130504),(1339,128653464518689),(1340,50029926801430),(1341,409626),(1342,876594),(1343,68725382578205),(1344,1053962173465329862),(1345,68727262290027),(1346,8892398124191428870176),(1347,3221569574),(1348,508966138702020622),(1349,414381199335882783),(1350,6107537434),(1351,136354073067610),(1352,13893189767),(1353,8486475169637500305608),(1354,1035945575932575944),(1355,175938035580960),(1356,806238351946498182),(1357,13208413754460270772294),(1358,66196141802109452939427862),(1359,136904701575337),(1360,136904701305001),(1361,136905506611381),(1362,1044962121505947848),(1363,127007486042247),(1364,1585386374235381792),(1365,1139547611231781084),(1366,129758144356491),(1367,1026919682966642856),(1368,1058472370632253645),(1369,75264229273503114548084790),(1370,1121529911972389045),(1371,463919145969901590),(1372,307045703955184262901943255072),(1373,9298276039463167230162),(1374,136905573965977),(1375,75263159357832243644145800),(1376,1139544312226996437),(1377,1062978719307120844),(1378,925728),(1379,127008023109798),(1380,716156463526002742),(1381,9150675063626660503759),(1382,136905372827879),(1383,626472924366164552817562976456),(1384,12618090910408166268998),(1385,13892698187),(1386,9187573055923462799573),(1387,972895730502393991),(1388,128653061865505),(1389,36574212144214308915871762),(1390,344090),(1391,2170425824489575880339273030107170),(1392,343),(1393,9187564043219535364128),(1394,9335137995815588044944),(1395,1040449725516931207),(1396,216189826490310670),(1397,37783101309053563839332431),(1398,287),(1399,14020088509200773832755),(1400,1135039063265091786),(1401,9187568539678377894089),(1402,297139463225635075226660782120),(1403,1121523865866567833),(1404,76473745632148873740386504),(1405,12987588775371151704143),(1406,1139543212648267957),(1407,9335169527061367455956),(1408,118211594018951),(1409,106394622792125097779626016),(1410,50033685037085),(1411,972895731106177177),(1412,1139536064882999453),(1413,393245),(1414,1139543212715376813),(1415,307042983687456028022492430370),(1416,9335169527061367455961),(1417,8929206035155875692742),(1418,8929264583050610270409),(1419,132506655056073),(1420,136355146809450),(1421,132506990485703),(1422,8412683683694915084441),(1423,1040450275608436886),(1424,127008022913159),(1425,517964540790104090),(1426,139104530129109),(1427,1044962120432017577),(1428,972895730301067417),(1429,1044962121573015718),(1430,139104529866933),(1431,76473450488742895968469198),(1432,6107168799),(1433,163423802844818827631269208070),(1434,6174736416),(1435,1058466873409249419),(1436,990912328638914717),(1437,9335137998014678515918),(1438,132506923524301),(1439,7564079388915934544008),(1440,7717969946),(1441,1139543212648358089),(1442,113812943659143),(1443,1747463178826350626),(1444,1062978718233239690),(1445,8966176086146227085451),(1446,15503794342),(1447,1135043461982617789),(1448,65287897906425678936473735),(1449,1040450275608019079),(1450,1139543212648243401),(1451,63475173277808086433841299),(1452,8929215044004330766538),(1453,74961998034765641493454996),(1454,932325396946477086),(1455,136905506881717),(1456,7600770212873514508310),(1457,10552519508132475691030),(1458,188030850195478),(1459,1135039612953878729),(1460,1666466566462398514),(1461,120960977158219),(1462,9335169527061703000269),(1463,4612231017210393067552),(1464,599233709292125307270466224332),(1465,68727597662240),(1466,1026942225773822109),(1467,1094443435034927118),(1468,1139547611097555175),(1469,1288072926284996630),(1470,127558852460712),(1471,1139544862318362829),(1472,11142887389289425272846),(1473,8892109854235006476430),(1474,12618090908207934595091),(1475,132506923425997),(1476,21073059890),(1477,1121521666105204940),(1478,129206375235739),(1479,136904701501641),(1480,1040450275608289415),(1481,1044962121707339982),(1482,1121521666105114777),(1483,136905372786904),(1484,136905372664009),(1485,1139539913106604205),(1486,846820507706706249576388157522),(1487,990912328638898323),(1488,139104932921525),(1489,508956790101393437),(1490,1612416766616059942),(1491,8929210537655118545042),(1492,1139543211641249949),(1493,1139539913106366621),(1494,136905372663977),(1495,7969754636150751019153),(1496,97318256050320),(1497,1121529363692937362),(1498,132505983885344),(1499,76473745663678469782593736),(1500,1085497268139040913),(1501,66496823744058005491163275),(1502,12618090910408166268950),(1503,130306826453197),(1504,76473745663674071132086487),(1505,1026919682631073959),(1506,230281935322067111757144473606),(1507,4612203982414462312462),(1508,129206509478086),(1509,1135043461848137906),(1510,66497856824778177679360139),(1511,127558852731087),(1512,129206173646957),(1513,1035947225669820618),(1514,1932087675817869326),(1515,8929215044004330725581),(1516,117570471175457090184601610),(1517,129206509420683),(1518,9187568546825404866761),(1519,139104932790485),(1520,932356186828841099),(1521,921139219441970303187357958226),(1522,132506990256273),(1523,120410416398475),(1524,1842034373491564578),(1525,10551929453568162258958),(1526,8412701696994047139994),(1527,972895730905047175),(1528,139104396075197),(1529,15772377295),(1530,15772278923),(1531,9335169526511544508630),(1532,127007486197961),(1533,1058472920723677391),(1534,1711436585998639196),(1535,130868655191225707889049614),(1536,1135043461848400082),(1537,4206100871226155401234),(1538,120406858768467),(1539,56628540162062),(1540,100066833784975),(1541,297140974714950986839901093940),(1542,13893156879),(1543,1026942225639629000),(1544,8855256877040266960950),(1545,13208386729564038815782),(1546,8892312527214696603738),(1547,1094493471136735379),(1548,136905506857170),(1549,1135039612953886923),(1550,9187564043225576104141),(1551,1288047087694618638),(1552,544759209075239204665674637457),(1553,136905506906325),(1554,9335137998015148269772),(1555,136354006221005),(1556,10551947485560401297439),(1557,1117020815256895700),(1558,66496823744058005826723980),(1559,103916064104594),(1560,139104396075184),(1561,1026942225236975816),(1562,12618523262569463603279),(1563,75264118746180301813514390),(1564,1135039612953657449),(1565,7343049349592778218679346689310730),(1566,75264524651112766155096154),(1567,1630361895557480459),(1568,1094495670428213395),(1569,1089990971155439762),(1570,8966158069548157690003),(1571,1044962120431968425),(1572,1040449725315375251),(1573,353),(1574,16175128745),(1575,100067437764751),(1576,61479310120983581590679018462536859714),(1577,136905574113449),(1578,113812943519879),(1579,76171182131342791616856236),(1580,5903674262249538740366),(1581,13208337187767973437495),(1582,136905372786861),(1583,8966104026902922125513),(1584,9335137988668561154249),(1585,139104932790453),(1586,1139544860976062652),(1587,1139544312226742453),(1588,47455983799181518172184717),(1589,8892375604000712237256),(1590,9335174030110165246157),(1591,56825306493165181198278796),(1592,34155253781413117934575650),(1593,381),(1594,116009685147786),(1595,113261911916561),(1596,596747853951963501626255376520),(1597,131953610326070),(1598,562999987106349088),(1599,113261912399926),(1600,16644489368),(1601,9150404803113427607606),(1602,9335110967616660021387),(1603,131955221250102),(1604,626466576804288482805405565068),(1605,15089733908563597942790),(1606,208915598639157),(1607,213308745850914),(1608,1085496718115053748),(1609,1639378441600868396),(1610,222104838873122),(1611,819754099772031030),(1612,16309231829),(1613,981904030141407378),(1614,262466865186225991416331493382),(1615,120960977551507),(1616,1139544860908757149),(1617,47455983803686217311174796),(1618,7342524800849396482188),(1619,8117414157133615882380),(1620,8596975459854200217740),(1621,139102986313901),(1622,963221926042033299858917703695),(1623,73450766964290802591318220),(1624,11585672299654677758072),(1625,9335142492817743012045),(1626,8523422703179605336206),(1627,626467483757186866425871523994),(1628,14563377184),(1629,8117283551094550700171),(1630,226507784880219),(1631,58830449360938),(1632,7563957791726800871560),(1633,1117024664621220021),(1634,977373488317800582),(1635,131956832059494),(1636,977399330801049742),(1637,927828395126538267),(1638,1080950782457413659),(1639,132506923147434),(1640,131955221053470),(1641,7181058074),(1642,202317723697256),(1643,1099011914372661453),(1644,136904701190310),(1645,1121528814138663081),(1646,1062949579429642294),(1647,2914918868503589281818),(1648,810742502202261534),(1649,213862662881379),(1650,9335169527061702992077),(1651,1040449175492542598),(1652,995415378779332754),(1653,15827824379233628250182),(1654,12765664862997775466522),(1655,131956026753114),(1656,9335137963375833579550),(1657,1117012564556595289),(1658,2515296122368783587791313867784198),(1659,995415378242396298),(1660,8966153565948462940307),(1661,75264524660125465249964237),(1662,172630640795674),(1663,131952066560054),(1664,113259899133976),(1665,1139547611231781052),(1666,16107307040),(1667,8634112154473641828406),(1668,225331384349031170059056463878),(1669,6494015110253986848910),(1670,1396179110094749718),(1671,1117024664486740134),(1672,990912328102027403),(1673,7302553858654636807933867944697928),(1674,10604478497),(1675,13577348635934797389872),(1676,8892141388778314014750),(1677,1139547609620979900),(1678,3121495),(1679,1121528814205984950),(1680,8117553796209922244754),(1681,1896078671618916402),(1682,510079659085119510680716787846),(1683,1139544862318485692),(1684,9187564043225508987080),(1685,13208386729564038815799),(1686,1139544861982810317),(1687,199018853261410),(1688,136904768463029),(1689,75264635367604908268863694),(1690,15503925449),(1691,981897982156300435),(1692,9335174031210213638297),(1693,1116991675178483832),(1694,359),(1695,13355924648408021327914),(1696,129207314800775),(1697,139104395591853),(1698,12765628834200420999199),(1699,128103306305670),(1700,56825306493165181198278795),(1701,9150404784419448447030),(1702,134156727836887),(1703,9187564043226448634056),(1704,8389492828),(1705,1711504762094985308),(1706,121509928083654),(1707,8412710711340798935190),(1708,229255892361242),(1709,8855405529915917942896),(1710,1080983764852793371),(1711,111833718681875605451677746),(1712,132506654679185),(1713,8486430102296889712670),(1714,1094495120404078731),(1715,968361341193633816),(1716,810742502202212376),(1717,1053941280395296874),(1718,76473745654670720771915854),(1719,927840490828922958),(1720,119857236664347),(1721,199027308986435),(1722,1121528813870039208),(1723,1974501),(1724,139104933011688),(1725,8486484121854260568154),(1726,10967246606704570763162065072765878278),(1727,128655074705451),(1728,86871888322587),(1729,16175136800),(1730,1630433370859986986),(1731,1585333595462623264),(1732,1117019163639873575),(1733,8966144560948835467414),(1734,846853145309220564801958363154),(1735,1094502817254269082),(1736,36287575023642),(1737,1094492921246335110),(1738,21475762208),(1739,1396163716931960851),(1740,626472622208528145703354466485),(1741,222109200908327),(1742,17594266632206),(1743,76170444013849974603464852),(1744,819754100241825963),(1745,8855211862487154671756),(1746,1067448230181216398),(1747,53198565936812241898799239),(1748,29058531360),(1749,113812943544455),(1750,1824026574803501122),(1751,1837537373685612610),(1752,1693419988130136137),(1753,11585068718336885735464),(1754,91284746525816695933976616),(1755,9335038905074752634913),(1756,129207314800655),(1757,120410415964299),(1758,1914089222441812010),(1759,1058466873409659027),(1760,139104933011666),(1761,1044962119358226599),(1762,981897979068268571),(1763,139104396075040),(1764,1094495670428688586),(1765,76171292834325225701367822),(1766,981871590588432527),(1767,136905574195431),(1768,208915598835803),(1769,1139539912234213546),(1770,1085496717511073962),(1771,136905372786797),(1772,100617260548135),(1773,8117414156033902870561),(1774,1094494570581213330),(1775,132506654941360),(1776,432),(1777,393248),(1778,1450016),(1779,8855364993670376947848),(1780,13208332681419566997559),(1781,1139547611231649965),(1782,132504641413265),(1783,76171292834325228789039118),(1784,190221619183645),(1785,139102986346675),(1786,9187564041576107311280),(1787,1139543212648267893),(1788,66498926925102680015872140),(1789,7932807100959110078600),(1790,8707854107422428995729),(1791,14351864150563219456006),(1792,7302553858654636807923421443063846),(1793,1612416773058781222),(1794,1135026966689980494),(1795,61483163788713307506905517617576296482),(1796,14942159955973921456143),(1797,1747562685366845474),(1798,116010692018355),(1799,1080977170870697999),(1800,136905372278929),(1801,64987511238522682488291475),(1802,1139544311152943261),(1803,12618036865563303231567),(1804,307045703881379257362772492322),(1805,1121528813870096557),(1806,220379624044257127031015292934),(1807,76473745663674071266279628),(1808,138554572914812),(1809,119856431841329),(1810,893896075285153764909821575240),(1811,9335174031209542631636),(1812,139104395567249),(1813,136351656837136),(1814,1441288232415395872),(1815,136355548954703),(1816,1135026962529230864),(1817,1837519780090232861),(1818,8412701699742826209419),(1819,109412029908191688335450154),(1820,12282101793),(1821,123323420671518404579442720),(1822,846820506821127387566534443087),(1823,1540278906014408726),(1824,1121514518809354390),(1825,1121529913650266280),(1826,1139547611231117459),(1827,626469296297154363205044256908),(1828,6383294111765278867592),(1829,48362825760364177378099336),(1830,76472675437228434505547921),(1831,7637672708777528352904),(1832,6973648470568407777420),(1833,614091105273031192835504939157),(1834,119857371897991),(1835,9297978718315480530976),(1836,66498483964537087903039633),(1837,4787193425973100968204719336169612),(1838,66196547657538609962229900),(1839,6678442016945168629896),(1840,76472675473257231524511897),(1841,8080601732130087682126),(1842,8707854107418469433483),(1843,136355146301483),(1844,9335174031210683146397),(1845,981884777949028379),(1846,335),(1847,297140974715045566830390820916),(1848,8966113033551817031834),(1849,6107250717),(1850,136349106503713),(1851,56630150881291),(1852,48362678168397189192204428),(1853,10470162465),(1854,1094492921246458006),(1855,8154420235271450837128),(1856,13208332681419566997542),(1857,1338767792904866543443046373146639),(1858,8855491110951476633678),(1859,136353267761230),(1860,1116992775227015336),(1861,3691380778),(1862,7969952794534623781014),(1863,9187437903399454187670),(1864,1080962878159519856),(1865,7181099056),(1866,85772107784216),(1867,1360145918250639408),(1868,127555161161777),(1869,1094501718346637516),(1870,5903674260600472608903),(1871,139104395698349),(1873,14942272563556993163270),(1878,9150666051476314718342),(1879,73450656238788712510881960),(1880,11585672299650651226232),(1882,131957099724843),(1883,86447494243330724112629774),(1884,113260301500449),(1887,131951596797985),(1888,10604445729),(1892,1117005967486820430),(1894,1139531116342124698),(1895,1135043455740772441),(1897,1135020366264770638),(1899,1135039057962598493),(1900,114857251103395488465649742),(1901,129207314800778),(1902,9150517390904753438840),(1903,76473745663674068514472104),(1904,139104396075180),(1905,1135026961186545691),(1907,72846414748459278966317232),(1908,113812742217867),(1910,1117012018358452376),(1911,8117553796212875042955),(1912,138554169589803),(1913,1058459725174284427),(1914,1040450275608486038),(1917,9150553451042148909206),(1920,127005875380393),(1921,1058456972905496710),(1922,9298240007368082956458),(1923,1080981568514555993),(1925,128652525052010),(1926,126454441230369),(1928,11142887349698013937678),(1929,1117024663345430617),(1930,119857371906075),(1931,6494033124652764766344),(1934,166033839439910),(1935,12282167329),(1937,626466576730762747728709083290),(1941,131953677172769),(1942,5792966772361025167496),(1943,129206508986507),(1945,68727597654105),(1947,5132014178744612506526785484234889),(1951,711649014735487009),(1952,7416311777693990502540),(1954,831929559200759143003972558859),(1955,203417369329699),(1956,9335169515515353694236)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2400002 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x103c750c15f0971 0x3a9e1478da89d4b 0x264a754c48508c5 0x116431049938052) (w 0x3aae0a5814903c6 0xb446f98c651729 0x612632cc6305aa 0xf2454841858be6)) (q (w 0x34e42f987d10c72 0x25c40058c650586 0x335e1cd8cd698cb 0x281404e8c211b4d) (w 0x9d418b4da78512 0x6fc4628ddb006e 0x186c2db8da71bc6 0xf241e58e5519ae))) (q (q (w 0x319418c8a910736 0x9d609082ed0572 0x341266bc39d1449 0x52c6ed845903c6) (w 0x81412183170292 0x23146f141498ac6 0x5242dd8289082a 0x11667538de08293)) (q (w 0xf241e58e550291 0x2a9c548832f0736 0xae413a86250c42 0xbb463289710632) (w 0x376c6f241498242 0x2a441e483cb0b76 0x39541978aa70ac6 0x81c16a82d10c3e)))) (q (q (q (w 0x2c0a482c317ae 0x52609082ed0632 0x100c3c18a370eed 0x3aac26280791bde) (w 0xe042ad803b07d2 0xb0c2fa833b06a2 0x189431085d305aa 0xc640058149172a)) (q (w 0x4841768c6512e2 0x1d9c0c8814a8077 0x48419d84fb0702 0x18943108455172a) (w 0x319401d87d1172a 0xee09082ed12e2 0xec10f822511c5 0xbe45998a388077))) (q (q (w 0x201c3f1828d0516 0x2b146f187ab106e 0xec11580170632 0x1e420a4c8e70cb6) (w 0x100c3c4877d1162 0x1fa47718a388323 0x15845d942758f62 0x298401482a105da)) (q (w 0x156c62a8dab054a 0x24fc19d8df506a2 0x204401d8d770016 0xa865538a91074e) (w 0x187c188855d0019 0x17fc74f84471a42 0x2c68d8271126a 0xa8419883d51aee))))) (q (q (q (q (w 0x1b0c4c88932854b 0x2c1618de10412 0xe9c408803b1e3e 0x308c1528aa71522) (w 0x238c150899305da 0xe9c1528c1b0aba 0xa8618c8aa71522 0x21b43f484af0f61)) (q (w 0x1f7c5988862854b 0xcd46b6885c85ab 0xf541388c61094e 0x25fc53d44af9aee) (w 0x256416782a90c9e 0x238c6a8862d05da 0x15742c0889d113e 0xa2c2de85bb0a86))) (q (q (w 0x1d6c38f8289051a 0xb54483876d1bc6 0xc644c984af054a 0x8ac01d8f1f0542) (w 0x268a150caa7002e 0xbb40cc82a912de 0x310c5518e5501e6 0xe6c5e483cb1e3e)) (q (w 0x1e4051802b03d2 0x2e2c24f849b1866 0x27744c288dd1522 0x2fbc097835b1426) (w 0x3ce0058d770542 0xf2455581911b95 0x1e45c58c331792 0x10a424d83e912e2)))) (q (q (q (w 0x284c1ad8319117e 0x5245488bef025e 0x1e144aa419181e6 0x644296839b0676) (w 0x126c09789dd1522 0x646079814917de 0x64446e80f30291 0xec24f8bee81e7)) (q (w 0xf9201dc0f31e3e 0x2741ad88ef167e 0x6fc18c827f006e 0x3c41a884a481e7) (w 0x87c01c8baf006a 0x9fc72f8e49001a 0xdc07983191a2a 0xec0df8e39013a))) (q (q (w 0x4bc50940f38242 0x3ce0798f1e8293 0xe7c03688a300c9 0x35420c8c09911aa) (w 0x2cd20f4cde30b62 0x90c2b3421f9e66 0xbfc2c542a18702 0x3c142bc42a585f6)) (q (w 0x30bc39f85d886b7 0x5a404b81bc8703 0x273423888a4873f 0x12965e181b887cb) (w 0x2612257cdc30a75 0x158656384431812 0xf8c3878d35181d 0x18822b1c0d306b2)))))) (q (q (q (q (q (w 0x162e19d85678bea 0xcc424b841f1525 0x187e0ef839e8ba7 0x1c1435b88b10e71) (w 0x186c2b546b79232 0xae46ee456b8baa 0x7cc69f88028e7f 0x1d342f6476783de)) (q (w 0x15bc4f78be90b8a 0x1db4397858309fe 0x17b65418de10cba 0x17b42e28e6f0b69) (w 0x25d427f856f13de 0x378432e876d0e5e 0x35441df8a83088a 0xdcc56f45ed8b06))) (q (q (w 0x16d417883bf0bda 0x2a0c222876d12ea 0x203c14885831aa2 0x13fa2f6c8891076) (w 0x378432e85ed1cce 0x6ac03f897e8bdb 0x10244fe407f835e 0xbe459944d589aa)) (q (w 0x1df617e86548e9b 0x123c59a84cd14dd 0x32c25c478587da 0x239c37d81590d02) (w 0x2ce07380b28fa3 0x8dc1ba861715e9 0x104408283dc846f 0x2fa41678a8286eb)))) (q (q (q (w 0x9061208c46859f 0xcbc1eec5a11299 0x6c60af81b08c2f 0x101c26383851491) (w 0x22760a78ecd09da 0x2532471c5df1505 0xd6438749338b02 0x25be3a58be292ab)) (q (w 0x26ca4b8c44b1495 0x2cf465749758df2 0x228645087aa9323 0x22824d1c517156d) (w 0x14fc17a87af0aa2 0x268c4eec7a70a7f 0x284e28a84b69347 0x28e626684cf1275))) (q (q (w 0xf7c1c683fd1a11 0x145449d868b195a 0x1bec38f83f107da 0x102420788e70eda) (w 0x239c37083fd8686 0x124a530c79d0f2e 0xfc428a88a5081a 0x26c18c81bd029e)) (q (w 0x6fc3cb800b0256 0x3443234a6f880e 0x86473b82e51c16 0xc644ab879b01ee) (w 0xf54203879d0f2e 0x378435486a10a52 0x29843d08a6f1d82 0x2b476088e70df6))))) (q (q (q (q (w 0x15f435a87b081a3 0x91c3d48afb1862 0xe141c684ad0512 0xd1c1ef8285050e) (w 0x1d6c06880910436 0x241c370870d0d42 0x34628b88e71bc2 0x3b0404b81bf1949)) (q (w 0x86e74a80ad00d2 0x2ec05f82411989 0x25c034821b08e6 0x3443d384070012) (w 0x3b040df80ad1d2a 0xe3451287a88437 0x239c37083df070a 0x59c0de80790483))) (q (q (w 0x11ec19e835f0f32 0x3b0474a821b1ace 0x3443d38407037e 0x4d609a861e8437) (w 0x9063cb8a510481 0xc747058dff150d 0xcf41a2853f0422 0xf543ce87970482)) (q (w 0x1a8406887a70822 0x4d43d0879b1bc2 0x2b47608e950436 0x93c0b18adc81a3) (w 0x191c51c84b28437 0x11942318021067e 0x86c37a86fb0a2e 0x12543d4421b91ce)))) (q (q (q (w 0xa2414887ab1862 0x1e743cb8de117fe 0x6160c284928483 0x28bc0de80790481) (w 0x1e5c3cc80c50436 0x86e76081bf0f3a 0xc401789a30f41 0x26c0de80f71ace)) (q (w 0xf5418c879b0436 0x26a2018cec1037e 0x2c2427784370fe6 0x1a409a819d01a6) (w 0x1e6c3d28031001e 0x12ac0df8ec10632 0x165434f403187aa 0x12e41c687a90c7e))) (q (q (w 0x239c45a86fb0996 0x1ea2018c031029e 0x16ec2c08595107e 0x1cbc1fa87ab053e) (w 0xc4c1888d690eda 0x3a5418c80d10062 0x163a018c0ad1d82 0x13fc148828b051a)) (q (w 0x16042be82471d16 0x19741c283870f52 0x378451f89fd1aa2 0xc43d884d10f2e) (w 0x3b0418c879b01a2 0x3465c5858a8063 0x86e1f480711949 0x90619d834d11d9))))))) (q (q (q (q (q (q (w 0x1a46b38c590f31 0x27c47688dd194a 0xcfe19e88ec850b 0x16b41a3c9c30925) (w 0x145c3d78da50de2 0x15e42c08d170a2a 0x3c7474b82470f52 0x27c0df85af0522)) (q (w 0x12563cd82191d82 0x1ec42c084d11aa1 0x95c1d989c70af2 0x86c2558b8307ce) (w 0x6f407b8e3e8967 0x25f419e879902ce 0x6fc760809f11da 0x12cc3d584950f4e))) (q (q (w 0x86c14287a1026a 0x1cec6f086a1013e 0x1e7c47386f5120e 0x3b0474a83190062) (w 0x32d2018c1bf015a 0x1e9c2768ecd12e2 0xa442c18e970f62 0x1e944de87a90b5e)) (q (w 0xcec5ba8614850b 0x23b44c983790f32 0x160414287ab0b6e 0x1db4350872f0ae2) (w 0x86c12883851bc2 0x26f40de87a907ce 0x1e8c0b587a5013e 0xc643cd81350062)))) (q (q (q (w 0x6fc0568ec11d2a 0xcf41a189dc8437 0x1e7c2038c7508d2 0x26d44d4428581ee) (w 0x132c5ba8d510b02 0xa1476684c50f62 0x5ac3d288e70dea 0xa1676083190f36)) (q (w 0x31424ac31d17fd 0x6f403c809b0f32 0x1e743cb8de1050a 0x3b0418c879b02d6) (w 0xc43d188a1037e 0x3a5418c87a1026a 0x4d610d80ad1d82 0x6f4215809b0f31))) (q (q (w 0x86e3d28d67142a 0x124c12382b113dd 0xa165a583ad00ca 0x2e43d58d470b79) (w 0x2474982890522 0x25c03482850f52 0x1e8c0b581350436 0x3a5418c879b0062)) (q (w 0x2e60df80ad1d82 0x13ac2738b8b1201 0x86e4ae8492826b 0x124a142ce9b0bed) (w 0x40441244b38b7e 0x100c18a453f8f56 0x38c26243158d3a 0x6dc29183e68b17))))) (q (q (q (q (w 0x148e2d585ba836f 0x124a2d5c5431825 0xde40d245bf8bb6 0x36040a945658aca) (w 0x265418441538fb6 0x101c2e485be8bb7 0x17de48284928b93 0x2aaa0d8c0930361)) (q (w 0x2e2c631469f81a6 0x1bc667c84928d6b 0x2bba3cbc1c31bc5 0x241c53d88b50eb6) (w 0x31742dc84a48f3b 0xf661ec84b68b73 0x21023d0c0931b39 0x523d2c7a11662))) (q (q (w 0x14546a848a183b6 0x22d6131858e8a2b 0x241620785df14b1 0x12e24aec15f0615) (w 0xdd21c7c15d071e 0x17f42ea437582b2 0x2dd477744b99576 0x21442445fd8752)) (q (w 0x10a62148492810b 0x124a161c5c10585 0xaec24942b98572 0x17ee2fd84928577) (w 0x124a2ebc5d70925 0x170421b45d98bb2 0x17ce2f98492886f 0x124a2fcc5f90925)))) (q (q (q (w 0x108c249441f883e 0x109e21384928847 0x124a217c42f0925 0x1704162442d885a) (w 0xb062e082c0858b 0x124a2fac5f50925 0x282c24942bd857a 0x268e51a849292e3)) (q (w 0x124a4e1cc010925 0x2ad424949dd9556 0x282e2e08afe93fb 0x124a517c5c11625) (w 0x2c942494a3595aa 0x116e22d849294a3 0x124a513ca270925 0x2b042494a339466))) (q (q (w 0x29be2e08b1494c3 0x2dc244cc8990925 0x2f042494a838b82 0x2ad62e08b589557) (w 0x124a3f7c7ef0925 0x2d7c2494abb982e 0x2b562e08bdc9583 0x2db256fc5c11621)) (q (w 0x32642494aef8b82 0x2bee62f849295eb 0x124a579c5c115e5 0x25ec2494aff9882) (w 0x27064e0849292f7 0x1a6a0d9c1b30925 0x2504249469b8b82 0x2c465e584929283)))))) (q (q (q (q (q (w 0x124a589cd4d0925 0x170430348099012 0x2c5668184928c0f 0x124a173c2e70925) (w 0x22942494b259af2 0x2cce6b28492914b 0x124a5accbb70925 0x362c2494b5f9b1e)) (q (w 0x2306460849296db 0x124a596cb2d0925 0x37742494aa39546 0x2b2e2e08aca96e3) (w 0x124a304c5c10c11 0x17046cc45d58baa 0x28462e08a109767 0x124a2f5c5eb0925))) (q (q (w 0x170429547f78fee 0x18ae2e0862a8a57 0x12f25dbc5c119c9 0x21bc24944bd8b82) (w 0x14b62e0852c90df 0x124a494c5c11251 0x12ec249445388a6 0x34e06984928977)) (q (w 0x124a3b8c7710925 0x39a42494bc19b92 0x240648084929797 0x14423fec7fd0925) (w 0x170449145118b82 0x141e2e085069247 0x10c25eeceaf0925 0x389c24944318b82)))) (q (q (q (w 0x2fa66e0849297c7 0x124a4a2c9450925 0x34e424940e981d2 0x2f5e2e08bd69803) (w 0x124a44ac5c11129 0x170430549a7934e 0x242e2e0890a8c17 0x310a604c5c11965)) (q (w 0x24f42494c178b82 0x23862e088e0927b 0x124a611cc450925 0x17045d34c199832) (w 0x2e9e6f584928b83 0x124a619ce450925 0x39c42494c419dbe 0x311670a84929887))) (q (q (w 0x124a1f9c3f30925 0x2d2c2494005800a 0x2dde5bb84929697 0x124a623ce430925) (w 0x387c24945638ac6 0x1cfe39f849298bf 0x124a632ce9b0925 0xf9424943818702)) (q (w 0x159e2b3849287cb 0x124a64ccd930925 0x39f424944f989f2 0x174e2e98492995b) (w 0x124a2b5c56b0925 0x34424949919322 0x4d609a849281a3 0x124a142c2850925))))) (q (q (q (q (w 0x1a7c2494c6798ce 0x16e62dc84928d3f 0xc7a249c4b90925 0xb84327830704ba) (w 0x197436182f105de 0x12e60f1895e860f 0x127c4afc5371205 0x146c69f4caf847a)) (q (w 0x2f3602f8bcc9967 0x18fc31e85a10c09 0x146c6de420d841a 0x211442386058eda) (w 0x249c6bd856e8c7b 0x21aa662c76d0e5e 0x249c40c4ce5890a 0x254c6974cf99046))) (q (q (w 0x2e22681c7df0fc2 0x34266f0865d055a 0x5f6653817d0339 0x31c2609c5451825) (w 0x169c1ae4c7187fe 0xc60ec803086bb 0x329e23e84cb1669 0x209268bc8af1901)) (q (w 0x136c40e8c71176e 0x2c2c59a82fb09a6 0x11f440b87eb1052 0x209268dc7b903ae) (w 0x2c2c17c8c7118da 0x136c26588170fd6 0x346c24f879b0f72 0x1ee423e81d7166a)))) (q (q (q (w 0x2e2c68b4d1b9056 0x75c53f4d35903e 0x346c69cc7b908fa 0xcbc7764d1b9a6a) (w 0x29142238a829a6b 0xdac2e184629a7f 0x19542a18e330c32 0x15b4144825d0b7a)) (q (w 0x27541c2831f0ae2 0x241c3a88331088e 0x1db439788e70dea 0x170e23e82fb05fe) (w 0x25cc2b6853d1a0d 0xcec615838506ee 0x1cbc69f85c3156a 0x208c6f0876d0d86))) (q (q (w 0x309c56f8bf70b02 0x207c40b87eb1052 0x20742658d1b0a9e 0x24721bbc7b909a6) (w 0xe145c789b51a0e 0x2f5c40f8ab50676 0x293c683453d9046 0xc7c1c2856d0512)) (q (w 0x111c51689d50b02 0x1ae4397853d0662 0x1eb441189070eda 0x14f668d881f17ae) (w 0x2b344108d071a25 0x34fc3b5862b0e3a 0x183c4128d1b0a9e 0x31b461245c39032)))))))) (q (q (q (q (q (q (q (w 0x1b3c39385c28c57 0x205c29e881907e2 0xddc31584db09be 0x1ee4269881d104a) (w 0x378a1bbc81f0996 0x341c1c2856d0b62 0x2b3c1988b8f156a 0x208c5eb85af103e)) (q (w 0x378a26fc76d0e5e 0x137c41482fb18e2 0xfd440c8bd70f5a 0x207c40b87eb06ee) (w 0x207426d84cb1a36 0x1ee40eb87b909a6 0xe842748ab486ef 0x75c59a44db866a))) (q (q (w 0xdde23e83770f72 0xdde1bb8d391055 0x33b226fcae11779 0x191c0ae81ad0096) (w 0x42c59a836b1472 0x1bec32d84df020a 0x50405d453d91ce 0x1f4c0e78ca68b87)) (q (w 0x20942d9831e8c57 0xc7a2d9c9070d72 0x227440e491d98e2 0x2b74184815f0b8a) (w 0x185c457489d849a 0x214403c822b1286 0xdac25588f51032 0x1c0c36884e307e2)))) (q (q (q (w 0x208c44e86870caa 0x20ac48e88250e7a 0xbfc2ee85e10bbe 0x1fac30c8c8105f6) (w 0xddc0bf881f102e 0x196c3a886b91052 0x1dac3a388e70dea 0x1db43978de10cba)) (q (w 0x241c23e8b35077e 0x16ca343c7d3039e 0x73c3438543152e 0x18ac3e989070d72) (w 0x1c0e1fa8cdc8d0f 0x1fb244ec1d90f35 0xe7e1cf87c901ce 0xfc1cf8a751591))) (q (q (w 0x1f221cfc81f1612 0xe7c74e811b0316 0x61a0c5c81f1612 0x2b220c3ce9d0136) (w 0xe7e0de80bb00d2 0x208c4b9828911f1 0x1e41e18825184a 0x1a840c38183073e)) (q (w 0xfc278818b1bc2 0x1dec43c881f1612 0x22740eb87b903b6 0x2b240a14187837e) (w 0x2ec1cf80690312 0x2b2479687ec8317 0x62e0c580970136 0x60c7268e61192d))))) (q (q (q (q (w 0x62e0c58037007a 0x61e0c381bf10f2 0x61c1e1c1d70f71 0x76c3bd4187913a) (w 0x21e20c3c18711eb 0x28b60df81431592 0x28b40c4839f10f1 0xf0c0df80bb00d2)) (q (w 0x25c04d87ec8313 0x1643158198873f 0x534516809700d2 0x18ae0c483c3037e) (w 0x18ac073839f10f1 0xc5a0c4c3c30312 0xe34544462b84de 0x16ec41188250b06))) (q (q (w 0x208a4bcc27712f2 0x101c412857715d6 0x20e40728947079a 0x25e464b82d1028e) (w 0x132c5ba8cf7103a 0x39c40c8c6f0332 0x25c04f8183022a 0x6fc40f8879073e)) (q (w 0xfc1e181871056 0x2d403c803d006e 0x325a1cfc189015e 0x30bc2ec82d91ca2) (w 0x2ff468e8bbc928f 0x1a6c31088291906 0x2dd440e8ce9128e 0x153c65d80690996)))) (q (q (q (w 0x4ec08f8ac9022a 0x60c0de80f7027e 0x20ac0df881f10f2 0xdc01f83c3030e) (w 0x61e1cf8189007a 0x6f409d8d491591 0xdc1e181bf0306 0x21e40c3839f0312)) (q (w 0xc220c3c89d11ea 0xfdc71541899cce 0xa7473d8de2873f 0x168c2dd84ed0512) (w 0x1f2a1e1c5a3161a 0xc4c303469b83ae 0x227603c892e90f3 0x16dc4d78b1b1445))) (q (q (w 0x158c14e894d118a 0x181c31f85bb01a6 0x2dc247ac5a30416 0x251e10482bf0c0e) (w 0x251a4bcce291cf5 0x23d616e83c311ea 0x59c03a88390335 0x82c7148e7b01ce)) (q (w 0x1d647a81bf1352 0x454100806b1315 0x6fc4d480750236 0x83c65f406b85ba) (w 0x168c5f288c480eb 0x2ee2035ce9f00d6 0x2c245d448f58ab6 0x251e2d1820b11ea)))))) (q (q (q (q (q (w 0x101c2078b070a9d 0x2e5431d85dd122e 0x2e41588ba909e2 0x2c5410582dd03b2) (w 0x251c4f988c50b46 0x1ac1e189791d3e 0xf0e74b888080d7 0x18ee3e5815510d5)) (q (w 0x350c144806b1bc5 0x207441387d280d7 0x11f407b84de92f3 0x37ec4638f2d0456) (w 0xc4401f81bf18ce 0x103c15d85d89447 0x165431984f7080e 0x13b451584cb1446))) (q (q (w 0x2c2401f84350456 0x3b040df88c504fe 0x2c42de44f789e2 0x3640cb83e70aca) (w 0x2afc630814b12ca 0x168c31b83b30026 0x39c276800f0b2a 0x2c246f684f1007e)) (q (w 0x16dc4da8b5a81b3 0x6fc6f680d913e2 0x39c462827f1612 0x3c5a06cc4f71d82) (w 0x37b400943b3853a 0x2c2401f80d90766 0x6fc462827f1d82 0x73400a40d99a2a)))) (q (q (q (w 0x1d2c2f78a3c839b 0xff434486cf0e4a 0x1d441f6840f0812 0x241c3708eb9134a) (w 0x346416388e718c2 0x1f3c3ea85af0c4e 0x11f446283690fb6 0x3b0424e822b16aa)) (q (w 0x33c427684cb12e6 0xcec760803f0766 0x345446284ef09e2 0x2a21fec1cf037e) (w 0x6540348b5d16a2 0x34620cac0c30182 0xfc1fe8195118e 0x3640df88c51d82))) (q (q (w 0x13bc27881cf0676 0x61a06cc27f1a2a 0xdfc23941958632 0x2e21bfc0bb194a) (w 0x85c17243fd83b2 0x13be0eb87c28813 0x2db21aac3551b29 0x25ec10d84bb01b6)) (q (w 0x18ba2b2c81f09ef 0x19ec0d645ef8eb6 0x194c3738089143a 0x42c368893b1916) (w 0x2d0c4154633820a 0x18cc21c84d90676 0x1fac6c383f1077e 0x12ac40f8187102e))))) (q (q (q (q (w 0x18de59e85650a9e 0x165453089f10675 0xcc4552467b967a 0x19ec30c89c30a86) (w 0x118c20385d50bba 0x1c1c38586ef0ea6 0x2e5c41489370c6e 0x15942a7881f1322)) (q (w 0xfb4319463787aa 0x205c3f5893707e2 0x15942a784ab030e 0x10e42118c190c67) (w 0x361c21e8e168d13 0x61c41489370c66 0x1c3437a85650a9e 0x207c57b463391ce))) (q (q (w 0x2cf419d86330ab6 0x68c3aa881f0d12 0xfd441286371042 0x2d5448446338aca) (w 0x18de2ca8b590be6 0x108c452800b1399 0x98459e85530676 0xcf41a188210a72)) (q (w 0x15942a7881f0c66 0x38d464f87ec84c3 0x13ac1978a91103e 0x1862319c39b06ee) (w 0x2e2c4148d4b1872 0x1d4c313847d103e 0x35fc39b46898ed6 0x20843448bd3070a)))) (q (q (q (w 0x207c31987ad1046 0x1bbe3938a3c8d13 0x1d4c30c83730d9e 0x2cd43b583bf09b2) (w 0x14a43bc88291a96 0x209423e8187102e 0x1a2641286890e17 0x1dec4be8b9f0fd9)) (q (w 0xcec22385fd0806 0x2cd42658377103e 0xe522fec18708fa 0x341c302856d04a6) (w 0x12ac2fe874b9042 0x207c3d688230b06 0x24ec36b89b313ce 0x2cd41df84d907fe))) (q (q (w 0x205c1ea847d030e 0x160c3a588228bfb 0x24fc49d88250dae 0x205c1988369171e) (w 0x160e41188190c4e 0x1eb42c185fd0d11 0x26cc4f383bf1032 0x207459a84d9103e)) (q (w 0x160e0c3847d14be 0x1ae40c389eb149d 0x2ce43aa45fd920e 0x208471e8ab7080e) (w 0x160c1fa88250bfa 0x132c1bb8a5f103a 0x1bcc23e8187166a 0x2e545c5854f0ed6))))))) (q (q (q (q (q (q (w 0x102c3804583903e 0x205c4108e3d1482 0xfd41f88825124a 0xddc0bf847d07aa) (w 0x2e2c2a78b95077e 0xcfc3e945fd903e 0x1eb440e81c915a2 0x100c3bd88530393)) (q (w 0x153c2658779104a 0x207c5ca879b1716 0x160c2fe88191056 0x11f459a876b0de6) (w 0x7242a7433f830e 0x207c5ca879b1716 0x1bcc2c185fd1032 0x61c23e8b350ed6))) (q (q (w 0x207c255885c8393 0x102c2228a588daf 0x1b3c207896e8e97 0x724683874b0e02) (w 0x205c1ff84030ef6 0x2cd41df837702fe 0x1dac3a3847d030e 0x207c5c5854f0c1e)) (q (w 0x149a0e4c33f0b06 0x1d2c380852786e6 0x209461286d71a0e 0x206419f88210392) (w 0x153c2c1882b0bfa 0x5fc40f88171716 0x61c59a83bf06ee 0x1dac38e86f308fa)))) (q (q (q (w 0xb2446b85488393 0x1c046a585cd0c32 0x2084683874b0a4e 0xddc0bf88170fd6) (w 0x11f40c38b35077e 0x1dac3a3871d0ea6 0x208c41489b31272 0x1c9c4718a3c867f)) (q (w 0x352c30c83730d9e 0xefc23e881709b2 0x103c51d45499052 0x2064535854f0b07) (w 0x153a2e6c4ab0a52 0x14a440c85830dba 0x16845668aee8bfb 0x1a542fe83f5104a))) (q (q (w 0x205c2688a391056 0x2cd43b586f30996 0x2eda2fec18708fa 0x1c2c41546d798da) (w 0x209459a84cb0dae 0x214e23e818707ea 0x205c6d68d4b0ddd 0x2c5c69f46ef9052)) (q (w 0x1bbc38084390676 0xf5429488530392 0x5fc40e881f102e 0x1dac3a984cb06ee) (w 0xfd44128b35077e 0x28f2463c47d030e 0x2426222843d1c4a 0x1c0449d86950b99))))) (q (q (q (q (w 0xefc36e854f1212 0x2cd43b587530de6 0x14a423e8627184a 0x5fc40f8187102e) (w 0x17362d7881906ee 0x2cd43b587530ddd 0x11f42d785cd1056 0x173641481870a52)) (q (w 0x20743d685491045 0x206440f852914be 0x1d4c23e8187166a 0x1862484c1c90ed6) (w 0x205c38084450b66 0xefc3b5875302fe 0x20a459a837707fe 0x16ce23e8187104a))) (q (q (w 0x16cc51c86950b05 0x1bcc59a88170a9e 0x11f40c383ff0ed6 0x7244848acb104a) (w 0x20722d9c8190a52 0x325c56883111766 0x1dec36e8d610a9e 0xda4200836b10f2)) (q (w 0x16cc379882b0b9a 0x20643b581c91212 0x231a2d9c37708fa 0x20aa2e6c5b307e2) (w 0x1d4c1f88c250dde 0x2cd43b581c90b9a 0x61c294847d0956 0x17362d785b3103e)))) (q (q (q (w 0x9341598161061d 0x1b3c33281fd0222 0x841b588231472 0x209426f8ad1184a) (w 0xbec457891d0a9e 0x1fac640830105fe 0x133c266881f102e 0x26cc357876b0de6)) (q (w 0x68c41489070d72 0x2cd40e48a5f1056 0xc3e40e818708fa 0x153a267c53d10a1) (w 0xc3c3e984cf1a2e 0x20743b581c90de6 0x61c40b87eb08fa 0x724343430f903e))) (q (q (w 0x16cc3d6833e899f 0xc3c255881f07aa 0x30d4262433f8392 0xfd441285cd1042) (w 0x22bc2a7833f1032 0x11f459a84cb103e 0x5ac3b586f3030e 0x320418784cf06ee)) (q (w 0x58453d41c98392 0x21c479430f8566 0x199418781110c8e 0x1334010836b1276) (w 0x1bcc59a84df15a2 0xc3e473865b0ed6 0xe1439b88531041 0x2ad440c88231afe)))))) (q (q (q (q (q (w 0xc3c40e8c0909b6 0x11f42a784a70272 0xcbc0c388170fd6 0x20ac27883b7066a) (w 0x2062187c1c906ee 0x12ac68388c70dba 0x111421e85cb14ca 0xedc0bf88170e02)) (q (w 0xc3c25581c906ee 0x61c23e8b351056 0x209219fc76b0e8e 0x13c419f83ff0dae) (w 0xcfe0e483771056 0x13c40f1818b0d0d 0x62e0e48d3506ee 0x1dec2018aef1049))) (q (q (w 0x7241bb84f10316 0x1d1c2568c508317 0x1dac65f8401099a 0x61c40b8d07166a) (w 0x1b7463b44019046 0x2092200cd7f0802 0x277c64b840319b6 0x1004278859b1756)) (q (w 0x1006307882b076e 0xc4464b829f0e05 0x20945d485a10c7e 0x7241bb84f107ea) (w 0x38441888c96888b 0x13c45d485a10c7e 0x17f46838cbe894f 0xe141ce88231afe)))) (q (q (q (w 0x35fc30244cf8392 0x20842c0859b1046 0xffc26788cd07a6 0x111440c84a7104a) (w 0x11f4200877b00e2 0xc3c19f881d0316 0x724415837709e2 0x105c28d85488317)) (q (w 0x18641b9832d0dd2 0x205c1db88290ea6 0x2cd426c876b0e8e 0x61c23e8a5f1a96) (w 0xc3e0e48c2708ba 0x208c28e8b3d1821 0x1c543748417061e 0x18641b98dad065a))) (q (q (w 0x207426c87530e8e 0x117452f8b350ed6 0x11f44148c271a96 0x7241db8187102e) (w 0x18cc63f430f8316 0x62c52f881d0392 0x341a19fc47d030e 0x20740e48b3d0e16)) (q (w 0x61c23e818b14be 0x2082200c33f104a 0x183c411870b0c52 0x1dac3a3871d061e) (w 0x1c9c20089b313ce 0xfc419686e91b5a 0x207419f86891032 0x11f459a84d914be))))) (q (q (q (q (w 0x7241db818b030e 0x165c1e9430f902e 0x1dec038830f0742 0x2094344881907ee) (w 0x2cd440e84cb067e 0xddc0c3847d14be 0x28020c5c18b0392 0xb4416041c982c6)) (q (w 0xcb63a3876a861f 0x37c219fc0370295 0xdde3e388251226 0x2e62200c1e11389) (w 0x281a20bcd29124a 0xa4446f444598e6 0x9fc18c881e894f 0x9fe53e8de30562))) (q (q (w 0x14942408a7d10e1 0x133e105893d0552 0x9fa26dc12f0a59 0x21c46bb88730522) (w 0x133c10585250902 0x231404c8f3e8417 0x1ddc0ed845884ff 0x11a419e8ee8899f)) (q (w 0x1f64203876b0de6 0x149608e80f7099e 0x37429289930265 0x11c477484ce8267) (w 0x4cc2368bef0db6 0x234c1f1413381ba 0x2582292c20b0b9e 0x152607b852d981a)))) (q (q (q (w 0x4ce09981cf0266 0x16ce02b80610331 0x2eea2e6c84311cd 0xcf42e645cf83c6) (w 0xc7a2fec22b080e 0x3dc2fe4629940a 0x4da099c13308e2 0x17f609980dd1326)) (q (w 0x1d92319c85f112d 0x17f423680dd0266 0x14b45ed86da8d0f 0x3dc3438123118a) (w 0x1a1e2fe847101ba 0x3dc091852d0db5 0x14b62fe847101ba 0x14b4344c8dd0261))) (q (q (w 0x1a1c2fe80dd0266 0x14b40918f3e8a5b 0x37434480dd0bfa 0x3bcc34385fd0266) (w 0x14b62fe84710d0e 0x1802343c8c90bf9 0x3dc4c983e9039a 0x1a1c1d4847101ba)) (q (w 0x1c742d541cd8bfa 0xfc3b582190706 0x4c439c87ed0dd6 0x11b406e81cd1b56) (w 0x10741cd833b08e2 0x1a1c1d48c75158e 0x17f421481330a5a 0xa462a41318416))))))))) (q (q (q (q (q (q (q (q (w 0xea419d81310db6 0x37420e86870736 0xfa2098c20b0bfa 0x1f9a0e6c5fd08e2) (w 0x34ac2a186130c46 0x101c470895314b2 0xe0e3b5871d0fc2 0x107c29288ad0db5)) (q (w 0x11b406e87df0706 0x4c429685fd08e2 0x11b438781330fa6 0x3452098c5fd08e2) (w 0x348a099c1bf0b66 0x1bac28d876b0562 0x11c42a443838e72 0x9fa098c5fd0262))) (q (q (w 0x4c406e81cd0052 0x4c64e683828053 0x175a0e6c3190051 0x153a098c7ed0262) (w 0x3dc19e847108d2 0x944603439b880e 0x239c37a839a88e3 0xa40e681bb07d2)) (q (w 0x18342f485d88053 0x65c22b813b01de 0x10dc06941bb833a 0xe6e2ae8902839b) (w 0x115e19a84eb0399 0xcea292c20b1921 0x82c457433b8416 0x152610589348a5b)))) (q (q (q (w 0x296a2d5c20b11dd 0x82c00945b38416 0x4610580108027 0x2be2006c20b0019) (w 0x82c5c545e98416 0x18061058ace8bfb 0x2aaa306c20b1849 0x82c5ba46138416)) (q (w 0x1a1e1058b948c47 0x2852344c20b119d 0x82c58e46d78416 0x1c0e1058b088dd3) (w 0x6ca385c20b0f6d 0x82c4c641b38416 0x1d9610589d48e1f 0x32da3dbc20b1371))) (q (q (w 0x82c607481f8416 0x202610588089087 0x2db2428c20b1aad 0x82c2d448538416) (w 0x4f6105813c8b53 0x201242fc20b17d9 0x82c22948058416 0x21c61058f2288a7)) (q (w 0x240220ac20b0829 0x82c52348738416 0x22b61058bdc90f3 0x2172457c20b1911) (w 0x82c600485d8416 0x23261058aae918f 0x32d241cc20b1071 0x82c6b648cf8416))))) (q (q (q (q (w 0x23be1058bc291a7 0x22320c6c20b0319 0x82c620488d8416 0x24261058df49203) (w 0x38d2489c20b18d5 0x82c67d491d8416 0x24d6105895a924b 0x317a2b1c20b0ac5)) (q (w 0x82c6a7493d8416 0x25961058c6492b7 0x1eb2252c20b0949 0x82c14247ad8416) (w 0x34610580d0850b 0x124a09ac20b0269 0x82c2dc44938416 0x90610582408b73))) (q (q (w 0x1ad24b7c20b1321 0x82c79b46b58416 0x10d6105843492e7 0x19ea27bc20b09ed) (w 0x82c31b467b8416 0x33c376841a8417 0xd0c55b85cd0876 0x25843408047011e)) (q (w 0x106e4868622819f 0x2d9221dc46b1261 0x32fa235c82f021a 0x18de193832304a2) (w 0x35ca376c5fd12a9 0x15a44d989e71bae 0x243417a883a921b 0x188c0b6819a921b)))) (q (q (q (w 0xc9419389d292f7 0x26465c38964931b 0x3a824c9ce6d10b5 0x26324d2c3250646) (w 0x1154142432d865a 0x2c5c59e8b130676 0xc8c1908992850b 0x20c426b87ba88ab)) (q (w 0x37c51389a3033e 0x20f419d82bf01aa 0x9a413585251622 0x1204123820900d6) (w 0xc8c2bc89f11a3e 0x37e486883505ba 0x16545888c4d0e15 0x134432f419f8b32))) (q (q (w 0x2df41ab84231062 0x2e5c0cf82070926 0x16542cb883d12ca 0xc9419180df0b02) (w 0x37e486883505ba 0x16543068c1d15bd 0xcb406f419f92aa 0x86469e853481bf)) (q (w 0x9a641983270642 0xfd441b40df81be 0x28fc418426b81be 0xc8c1a38bf3107a) (w 0x9ac41682dd064a 0xc8e31b8835065a 0xc8619283211d51 0x20bc13486850885)))))) (q (q (q (q (q (w 0x2b84191883b0642 0x9ac41680df05ba 0x11ac36e826881bf 0x20b406f87d515c2) (w 0x269206fc2dd04d6 0xc6440b426992ea 0x2fcc416426b81be 0x1f5431b8455106a)) (q (w 0x26444b7426b84d6 0x23246184321972e 0xc8e5368b2d138e 0x17f2192c5511649) (w 0xc9e2f988c116fe 0x354a196c47d1aa5 0x9a43ea43579552 0x20c406f88170632))) (q (q (w 0xe7419d40df84d6 0xae45be4269869e 0x88415f426b840e 0x88629d826b04da) (w 0x27341138a31153d 0x2240ae81ac84d7 0x245c35284de82bb 0xc9e069832688ab)) (q (w 0xa8a235c581124d 0x1312011c02304de 0x16ca249c41d0aea 0x1b5a26bc6c50666) (w 0x107419d45358856 0xcec20e87648b67 0x11ec1a686f08c6f 0x28c4c2465f885a)))) (q (q (q (w 0x13cc22488508147 0x1a162d9885089e7 0x1192362ca430355 0x2bd45f146dd978a) (w 0x1eee06f8c708e17 0x2c3a3eac12914b9 0x205e1318291051a 0x20b627c8a6512c9)) (q (w 0x20be19d8965163d 0x2444268841913c5 0x2ec42dd4831951e 0xe1441881bf167e) (w 0x27b434485970aee 0x20ce30d89c09063 0x20c42ca8bf10c7d 0x10a40e688330d12))) (q (q (w 0x8940128223080e 0x250c29c854108f6 0x1c8423e8af512ca 0x2c5a9835f1356) (w 0x134c67741cd8012 0x232c4c74223966a 0x7dc2f58481065e 0x15dc1ce83a50d3e)) (q (w 0x20b441789ed0b36 0x270a1cec1cd14a2 0x1a26007842d1932 0x1c8615f8cc30441) (w 0x1c8458882071d59 0x107c417832f0792 0x1c860e68689114a 0x2594417841f08ed))))) (q (q (q (q (w 0x20b42cb8720905b 0x3c041218de68e43 0x26fc58880110442 0xa1c4748a628443) (w 0x376c5e686a70126 0x8442ee8b4f05b6 0x81c15c8d0f0bae 0x1c8418c87570442)) (q (w 0x2fd402a8c430b2e 0x17c03182550aee 0xcd40e6868903ee 0x18e41689ed048e) (w 0x336411c823b1bcd 0x165c1f989bf0022 0xe9412a89430aee 0x20b44f689bf00aa))) (q (q (w 0x368202ac39d00c6 0x14ec15d8227040a 0x10b42f5856b0b7e 0x734031805503ee) (w 0x1561ce882d13da 0x2ccc4298a990435 0x73441689ed00aa 0x1ae46ca87dc80ab)) (q (w 0x22c3234063920e 0x2f62110c0df0122 0x89e06f87a1009a 0x316211ccbc90a59) (w 0x1df43c2424383be 0x742c6425581be 0x1734241804702b2 0x103c26f89610d02)))) (q (q (q (w 0xdb430c415981be 0x2bf21b6c5470a5e 0xedc19d439d9676 0x7cc74087fe874b) (w 0x2f6451c43b783da 0x2cd432d83f102ba 0x24d22a3c0df11ce 0x26bc595439d873a)) (q (w 0x34c0c884f48ad7 0xbc1af854089eb 0xbcc3d5402f839a 0xd7e1c28cde839b) (w 0x196c2c6c27d183d 0x1f8c473879715ba 0x53c2f5c1c30f8e 0x307a344c16d02e2))) (q (q (w 0xab412e82331d06 0x29ec56e87970cb6 0x1f8c40388e70d02 0x1a9e06f81c30f8e) (w 0x1b5a27cc49f09f1 0x224c18f47219ab6 0x223a3bec6c30cba 0x22423c2c7ab05ee)) (q (w 0x1e142fb89070bde 0x46406d85d90bba 0x1a2426284cb10a6 0x3c1c43f40db885e) (w 0x36c42c86890a7e 0x12bc06045ef904a 0x155c01f81e100f2 0xd9c4e2836107be))))))) (q (q (q (q (q (q (w 0x13241c2800b1092 0xd9e19e8689085e 0x6f4257c1e10c51 0x36c264836707c2) (w 0x1a242f78115104a 0x1ae43b686df085e 0xaa44f74367920e 0x18a65018eb50b7e)) (q (w 0x24ec11089cd14a9 0xd9c314884907da 0x2cd436f837108fe 0x201c062800b0eda) (w 0x131426584c9070a 0x1a2441280db10b2 0xa621b3c0df085e 0x53203fc0df00fe))) (q (q (w 0x1fc3c581e3007e 0x11fc666862301ce 0x239c59a86810cb6 0x1f8c34384cb100e) (w 0x17bc1b387e3021a 0x10bc34484c51436 0x1fe41280db10b2 0x17742f9862f1121)) (q (w 0x10bc34484c50996 0x188c3e480a681b7 0x6f475f84b50c52 0x36c2ec80d50d7e) (w 0x3c00589b31272 0x6fc344842f098a 0x36c3438ebe81b7 0x1fc21786891436)))) (q (q (q (w 0xa660e787e281b7 0x18ba03fc07f01b6 0xaf42ec85dd18e6 0x1f0206dc891085e) (w 0x2cd203fc82500fe 0x132c06d85f71e26 0xaf43448453098a 0x1fc795842f00fe)) (q (w 0x36e1ed892c80ff 0x1eac07f89611e0e 0x20e21b3c1cf10b2 0x3b340f18d9f09d6) (w 0x1abc0e5880d0f8e 0x1a243f189b31bc2 0x3c35f80d50552 0xc6415b80e30016))) (q (q (w 0x78c48a87c6856f 0x70c48a43db837e 0x50c01f897b0f8e 0x1afc06a82a907b6) (w 0x4343f1800b001e 0xfc38741c38fc6 0x70c0f081470286 0x3c35f80d50d12)) (q (w 0x1f1a0e1c0e30016 0x1f8c0ee8a0503aa 0x2144cf81bf17d6 0x1ae432d81c30f16) (w 0xb04103890711ce 0x35415b8825061e 0x1fc005800f0d7e 0x1afc36b408590b2))))) (q (q (q (q (w 0x1a24071800b001e 0x21f475a873681ab 0x3b6a0e1ca03110a 0x8444ce41d5801e) (w 0x132403c83e10a82 0x280c3b6891f110a 0x171431742b78d12 0x132c27288911712)) (q (w 0x32fc3ad86af119e 0xadc75a89071366 0x22142648385098a 0xade3448a0300fe) (w 0x70a160cccd0d4d 0xe1415b807f0d12 0x22120e1c6890992 0x75403f82b114fa))) (q (q (w 0xcdc47c41d5904a 0x2a1a19bc885056f 0x1db448f899d0fea 0x1f8c6ec83db81be) (w 0x37440380c50632 0x22146848eb501c6 0x3c76d81d500fe 0x188c26240dd8386)) (q (w 0x3fc0e3850e81c7 0x35442c80850f56 0x2163f180dd1092 0x3563f183671091) (w 0x56c0478e1d01b5 0x73c06f868112c2 0x3744248807018a 0x70e3f18859021a)))) (q (q (q (w 0x1f8c0e5803f1e59 0x1c425c41c7822e 0x10940e3833b0396 0x378416080e701ca) (w 0x3540e18825022e 0x1fc06e8689018a 0x1c820e1c0850fc6 0x70c2158689001e)) (q (w 0x223c3f980e2838f 0x1eac0e087c705ee 0x2094473865b0fc6 0x384c07382c081c7) (w 0x1a2406281c701c6 0x70c215808500fe 0x6f403c8494810b 0xb92071c0df037e))) (q (q (w 0x93c13d8651021e 0x1e45ff8c950612 0x26cc3578de1037a 0x37c177876b0cae) (w 0x70e40384010383 0x70c42c842b1c81 0x31416e82b10fba 0x21408a807f01ba)) (q (w 0x1fe0428cff0d12 0x1fc0da83190109 0x2c2c338818080ff 0x23940eb8519120e) (w 0x219c3e38155100e 0x2732042c07f01be 0xcdc497887d13b6 0x3c005809f140a)))))) (q (q (q (q (q (w 0x1f7206ec079104a 0x8da0dacce704d6 0x316c55b838708fe 0x1b84424887d14aa) (w 0x20943b6871f11ce 0x1e406e81b501be 0x2c04281dd037a 0x216408a807f10ce)) (q (w 0x27c0de40859896 0x6fc25740dd83c2 0x6d417081c0836b 0x201c06289070d72) (w 0x2144128859022a 0x5540c08222810b 0x219c40387c711ca 0x132c61041c181be))) (q (q (w 0x2cc23e852d166a 0x38c144807f0382 0x1e40538de117fe 0x1ae433881b5037a) (w 0x314007800b120e 0x2144128115100e 0x191c70540a781be 0x24bc48f807d0102)) (q (w 0x3bd443e869d0eda 0x209408a8807018a 0x127c3ee407d81be 0x1e2c502807d0103) (w 0x45404280a701ba 0x216453807d8632 0x29e1c28bd10c61 0xfe41238eb50eb6)))) (q (q (q (w 0x53c4338add120e 0x20423b40b380fe 0x1f418c80e110b2 0x103c1bb4081822a) (w 0xbd4448888f1866 0x53c03f88670166 0x20441281670f8e 0x1f6042831900fa)) (q (w 0x732040c12700a9 0x1f618c882500fa 0x378a042c2f904a9 0x209c059cadd04fa) (w 0x1f8c0e7807f10ce 0x5747a241b580fa 0x28e43658bd90dca 0x19320e0c0df099a))) (q (q (w 0x37c00341c381be 0x71e06f8650800f 0x14320e5c0df0ca5 0x37c38041d581be) (w 0x95606f86ca8447 0x24ea135c0df0d9d 0x37c36842c181be 0xd9e06f864685ef)) (q (w 0x302a1bbc0df0c95 0x37c645438781be 0xfe606f872c87c3 0x36b2200c0df0e69) (w 0x37c6d7445381be 0x12be06f88b0892b 0x2f6225ac0df1c11 0x37c4ca44e581be))))) (q (q (q (q (w 0x171606f897e8a1b 0x38ca1e2c0df0789 0x37c4ff45ef81be 0x191e06f8ea28c53) (w 0x2e8a325c0df1571 0x37c247464d81be 0x194606f8cf4891f 0x265a329c0df17fd)) (q (w 0x37c6be467181be 0x1a9e06f8a568d13 0x602363c0df0d8d 0x37c71d418181be) (w 0x19ce06f86728d97 0xa92367c0df1b21 0x37c11b42a581be 0x1b4606f874c846f))) (q (q (w 0x28e22edc0df0bb5 0x37c29e46e581be 0x33e06f80ce8a7b 0x1b1a06fc33d0cf9) (w 0x2426b41c5838a 0x19f60d18b6089af 0x3ac2363c0590c91 0x1bcc3578463090a)) (q (w 0x2474115876b1366 0x15fc40f843f069e 0x101c4b884c70632 0x108c1f1833d1146) (w 0x307a380c3a90992 0x11643ba470f95da 0x11643bb470f8e1e 0x1c3e68a870f0e43)))) (q (q (q (w 0xa3c48480a50f1d 0x9fc6f180090512 0x36ec1f387011022 0x25c418c800f0012) (w 0x1c061d484c90846 0x2314760827f14e5 0x240df8d15123a 0x99c12c472d801e)) (q (w 0x1a41bd8065017a 0xea404c8f2f17c2 0xc6439687011a0a 0x26403c870e80cb) (w 0x19618c80650c92 0x3ad477881d31e15 0x1e404c8a050d2e 0xf9c1d484c70996))) (q (q (w 0x202419d83cd155a 0x108c396870100ca 0xc641d484c70992 0x23542e040658d8e) (w 0x1941d4800f08ba 0x1ddc1478f1083a7 0x131c5da868484b3 0x96446281af01ee)) (q (w 0x239c6f0865b0d42 0x36ec03c80590142 0xea40e9822b13ae 0x275c48e40598c92) (w 0x2fd402c41d38752 0x99e18c8d1480b3 0x1e2a342cac50fc5 0x1a1456287c715d2)))))))) (q (q (q (q (q (q (w 0x1e404c80a1140a 0x2b7202cc26700b2 0x164324426782a2 0x3c0e985c080b3) (w 0x1640b780650752 0x111c226814680b3 0x24007827e80cb 0x34120e9c6490142)) (q (w 0x111e0e986490132 0x1a845c082891001 0xd3419d84471bc2 0x131c4668bf517ce) (w 0xea4324807900b2 0x111e1d484c9083a 0x52c3aa859f1539 0x23c4498837b128a))) (q (q (w 0x4dc2a781d3103e 0x192405080590012 0x1124223800f0b82 0xea426385490992) (w 0x43418a8962826f 0xc5663d8a0500f2 0x13b40f3813707c5 0x131c32480a10132)) (q (w 0x24dc59a41378752 0x204419e893f10d2 0x26403c831507c6 0x111c2a781d30c92) (w 0x131c22484cb080e 0x1641d484c9026e 0x24dc5668c7a83cf 0x21a419d83cd166a)))) (q (q (q (w 0x79c1f1833d069e 0x74c324809900f2 0x101c22380590a9e 0x132426384490996) (w 0x2c6c1b241e78752 0x1f9c1f18581087e 0x1d6c24288bf0c62 0x79c3f48907166a)) (q (w 0x28404c8009026e 0x1642a781d30c92 0xea426384cb088e 0x3c0a02cc6c717ea) (w 0x1312050c0591b7e 0xd9c16041378852 0x79e0e787e883a7 0x217a18ac2a901c9))) (q (q (w 0xefc5e243a982de 0x36c4b043e386d6 0x10fe12e8c0281b7 0x33342f544478466) (w 0xe461c88c3e8893 0x1d2406682fb07f1 0x134185444d94fa 0xdc382404d8612)) (q (w 0x78c0a3814b01ce 0x29ec17086808b3f 0x19261b3864e8bd7 0x1b1e6a083a70141) (w 0x90a380c34f0ebd 0x31e419d470f822a 0x1a9a396c11501ce 0x2f54473473587da))))) (q (q (q (q (w 0xac4412474d8686 0xfc427286e48eab 0x1344409865b02ba 0x378c33a81808ebf) (w 0x8323bac503166a 0x2122106c3110e06 0x1e161448291149e 0x10322aec55d1add)) (q (w 0x33ba206c1ad011e 0x70420645098a12 0x1b920e0c681035a 0xddc333440d86ce) (w 0x151c24682c08ccf 0x239c32d815d09ca 0x1e5e2cb833a8f17 0xfb41f883f50381))) (q (q (w 0x70647386fb0cb6 0x19222b3c4970acd 0x1f060f78249049e 0x2b74124824f0a19) (w 0x14366f0865d0616 0x1e7212fc25f0b1d 0x127c46047f382be 0x20261a9833a8feb)) (q (w 0x1e4240fc3a310bd 0x127c4bb482d83b6 0x20bc18c898a905f 0x305c23d482f8136) (w 0x397c15f483188f2 0x1e1e0ed87869067 0x61c41ac2f10a19 0x6f40a78319002e)))) (q (q (q (w 0xff40df812b105e 0x34541998622905f 0x3241bc82f1d82 0xfd414c829f1cbe) (w 0x12fc1e982730246 0x2ec04e8eb91602 0x14b403880c3106e 0x3b0401b81bf1a2a)) (q (w 0x26b225fc82f118a 0x3bc137800d053e 0x3ae425f84b9033a 0x1c405d80c3013a) (w 0x345441b81bf0a5a 0x20bc76088c5006e 0x231409180370296 0x12e641781bf1d82))) (q (q (w 0x231225fc82f1d81 0x6fc25f8123067e 0x29f453b433f905e 0xbb412b82a913da) (w 0xac004817d04de 0x1c40df80bb0186 0x29da0bec8c51a2a 0x22747868055056e)) (q (w 0x12f422b817d030e 0x48c25c800b1602 0x274061828900f2 0x1c40df80370176) (w 0xcfc4628d150a5a 0x48e4178ec1105e 0x5f6215816d0985 0x48c0be8d111e7d)))))) (q (q (q (q (q (w 0x154c595417d9a2a 0xa24627892f1e1a 0x6fc05d80c300f2 0x34540918f3f00d2) (w 0xb744628ec1007e 0x52a15bceb9135a 0x6fc15b8187024a 0x188c01f84eb0a5a)) (q (w 0x5f402c88c51d82 0xade68a81231e7e 0x39c311852d0f91 0x5f427582b70232) (w 0x5f64628d151d82 0x10ac0b68db703cd 0x3d0419d42b79a2a 0x1741d180f1067f))) (q (q (w 0x3cfc27680690266 0x48c0df82b703ce 0x5f44628d151d82 0x674077862a856f) (w 0xcfa22bc0690b9e 0x1a402e83a31cba 0x231468a8ec1037e 0x188c01f8434867f)) (q (w 0xb446cf443589d6 0x10ac70984350336 0x6fc19f8f3f01ce 0x231468a8ec10246) (w 0x5f415b82a70c4e 0x14d20bec1231a2a 0x4c2153c12702e2 0xcf438286e9167a)))) (q (q (q (w 0x4c618c83df07ea 0x217c5128b4d0705 0x1b842ee8131070a 0x101c0fa88e7122e) (w 0x6f436b86ab00f2 0x2e46b382b101ba 0x13dc0c382c5002a 0x48c18c81db03b2)) (q (w 0x560be81bf054e 0x1ba4098c37b0295 0x131c42f84eb093a 0x6fc08f81bd00ba) (w 0x61c17980b8856f 0x5f400a82b70632 0x6f404b81ea802b 0x541fe8e7b023e))) (q (q (w 0x5f40df82a70246 0x5cc0b581ea802b 0x48c0be82a7002a 0x127c0eb8856802b) (w 0x3841fe8319160e 0x38a0bdc01502f6 0x3146f081d70f6a 0x5ec18c818703d6)) (q (w 0x5ee1fe811f0246 0x25aa0bec14f1681 0x27e43ad86fb0c62 0x165c2d0890711ce) (w 0xf4c2c08da51b46 0xf9c05d803f0676 0x540be8cad09ea 0x1840a78319030e))))) (q (q (q (q (w 0x5ec04b81bd00a6 0x6fc1fe811f1cf6 0x18623e895480a7 0x27220bdc031139d) (w 0x3a320bec11f0062 0x5ec0be81bf0932 0x5ea0f5c053002a 0x540f5861f023e)) (q (w 0x236439c41eb80a6 0x53c56e824104a2 0x6fc30f81bd0486 0x90215bc09f0246) (w 0x5415b817d0322 0x2fc11f804282fb 0x47c1fe40438176 0x5ee00a817a847f))) (q (q (w 0x11aa120c1671859 0xed439c83d304a2 0x1fec0fb86ab13da 0x5409181bf0482) (w 0xade038861f02fa 0x15ec1588a7d0e71 0x38c6f041f783ee 0xb161588a7d1006)) (q (w 0x59c0738c6f1692 0x34c1e681f7018a 0x48c0bd82b719ee 0x8fc30f8319030e) (w 0x1c400a81eb02fa 0x2894162417b80a6 0x59c19d8a0d085a 0xebc18c8187018a)))) (q (w 0xcea0fbc61f002a 0x14b409842b7941a 0x1fec01886e90676 0x5409181bf03ee) (w 0x7ac11f861f02fa 0x98c17b00a6 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,10256632915856673923083),(2,986362543550120025),(3,1805962143481282566),(6,98967590600839),(8,98967590600843),(9,98967590600851),(10,14698602529),(17,594271672121589215981055647884),(20,14161666199),(23,1058472920454586482),(24,10201292833),(28,6752269527285920596103),(29,136903090692231),(32,128102769434758),(33,60452194623461913275760774),(38,21072592907),(41,118208171573281),(42,1058472920454709362),(44,14698537099),(48,127008023109721),(49,136355549462560),(50,959382729845317782),(53,139104395567159),(57,1139523417747366029),(58,13060808273374600577066),(59,1117019163707261062),(62,131952066846832),(63,131956093378672),(64,8671010164365583343730),(65,17594266632209),(66,3357663229977238437913),(80,8670960626971927199878),(81,118211392823431),(82,126456119214201),(83,14020583935398569017419),(86,10201727009),(89,2147696655),(91,71334740848004539675189385),(92,10200817688),(103,2312449737668424247267662166745110),(104,1121514518407086194),(105,995415378846400626),(106,8855401038961144168560),(108,1139543211708235809),(109,3247018813573319352342),(110,7637668203529170501777),(111,7342159966391041777686),(113,1072104134504741744457835356178),(116,76473745654662473360932978),(121,113811735502881),(122,65287861012938631364616327),(137,1117024664419754118),(142,824242854582894622),(145,14429511713),(150,968374535332282392),(152,118208171483169),(153,8117481710027910766625),(154,75264155662188648540119154),(155,990912328974418034),(158,616559730283776518244101374091),(164,968389382498607239),(169,856725237389638850569405431838),(172,2332729671694228797331117286088726),(174,10551947481160811274251),(186,86871888846983),(187,544759510679432752772762730642),(188,1040418382992457758),(192,703177750891688272809607536666),(193,6715331001493094449206),(194,1139547608681250930),(195,12214255649),(196,1414266638140637234),(197,119309226369078),(198,1139547610493321415),(200,113813211979915),(201,6973661979718022447240),(202,10670751777),(207,626470506330044367624853905523),(210,74962293200719308108980422),(211,1414189112973738015),(213,1288047087694594070),(214,1288047087694594062),(215,1288047087694561294),(216,1288079526508879894),(217,9335038901779036323954),(218,131951261253658),(219,76171477306278366437564558),(220,136905372786854),(221,188591442939127396983614972248115820115652382928502898),(224,284753715012866976359983079450),(225,1787947744971800582),(226,50030061019165),(227,1823976541990764550),(228,517963988618002443),(229,1841990940500246534),(230,131951596798007),(232,9335174030106943537182),(233,25390246441284282597064710),(234,1012721393541430119660534218762),(243,138549069316129),(244,68727060791328),(250,91819019944070),(252,98416089710726),(254,1819482839713120290),(255,92918531571846),(256,95117554827398),(257,99515601338502),(261,9335174030111171895410),(262,1139543210299138205),(263,194621209362531),(266,1139547611097399374),(269,120410953105522),(270,10847144912192706764806),(271,563016480049553440),(272,1751943688038268943),(273,37480131907821365445066780),(275,963141228878298764383592112151),(276,126455112851590),(277,1753174),(279,196819494387753),(280,891425031574052344718489616454),(282,33853797224871843798065186),(283,504460888599330892),(284,8670947113974021800089),(286,9187559539076192723097),(288,66496823753066854348906636),(289,5866771763054372855950),(290,8892371075658583056529),(298,218258695880776),(299,11544125578),(300,11142887349704456388622),(303,277331515939561726010708000802),(304,581898013867880926772034002967),(306,15680218877804174196748),(307,2818826269),(308,8671010162719537586375),(309,222656742391880),(310,129206173728936),(312,9335174030109896728654),(314,708177872841365307330000511008),(316,138554573168781),(319,7637663695530825400353),(322,8892389116448727556210),(329,981896329801457810),(330,14316114619602106056721),(332,131951999451169),(336,136355549880457),(338,940872213253386511607575150626),(339,120410952949907),(346,36272091640008663909163026),(347,968390482211733654),(348,100617462112370),(349,99517816004722),(350,100617327632498),(351,100067639189650),(352,213310893555784),(353,98968060182643),(358,100065222451254),(359,15089999664377422553122),(362,1035947771666677792),(371,14430150770),(373,8892371093253520957623),(379,224306009833544),(385,74957828277907669257617432),(387,130880534894401480124743703),(391,103916064104563),(394,7748326147773932134451),(400,75264524660127114853007474),(401,9335137998015349317746),(402,1139547611097522290),(403,76473745654661374050680946),(406,1711504755987808345),(409,118210990121095),(411,1080992560945954830),(412,1139531116678127770),(413,14228750536),(419,1139547610694467698),(421,12027736546106405347334),(426,62129655578656),(427,114860940492682695988174880),(429,1135039063264829610),(430,9335151492319476555933),(431,7489733916781694935066),(435,1751918947952836614),(438,113652235457531251960594505),(439,891425031574052344718489354278),(442,856757880895007686586643243027),(443,1769933346462318598),(447,532377692914555063382530179212),(448,74961555222847426265235570),(451,36272091640008665385730100),(453,284752506234715910803514540038),(455,12765556771658379026443),(456,1630361895557521419),(457,12765628834200420605963),(458,12175256455500821782538),(459,32039633624114613744893962),(460,12175328519691929477130),(461,1121528812796190873),(462,1139543212648251598),(463,136351656837199),(466,14228717645),(468,986399382491603083),(473,8892109854235006476424),(475,1612415116274950179),(481,91283050001858954801897520),(482,37480722275694266527842348),(492,12765561280205808680975),(493,32340684325247073569202194),(494,9335169526511208865992),(495,1504245711217672206),(496,1841990941372801030),(497,28110587785330631150485510),(498,69823399002434685054795890),(503,517972787932479526),(505,136904969724018),(508,3800263490556664102922),(510,1245217),(512,33853944816845430664527916),(516,1396146124410241031),(518,28110882937739409526702086),(522,1085466478256726161),(523,1121528813870301390),(524,138550679928953),(525,8671010167668145250461),(527,118211795902578),(529,120410819158130),(531,117112149532786),(532,120410953375858),(534,118211661160562),(535,120410684416114),(536,569518312498392242719450267763),(539,981901281160478835),(541,1035947225468428422),(543,34456378337087414027485202),(545,1040449725315596422),(546,68727060914268),(547,4206100871226490970130),(548,131951999811696),(550,4464594007625642074122),(553,222659493994568),(554,75259875432023019672190998),(555,5111711967238377697356405137350795),(556,262161),(557,9335020892325443477618),(559,1139544860908748956),(560,3948013107173992423450),(561,1540279456911474758),(562,1540279456911474710),(563,1540279456911376406),(564,1540278906820018198),(567,73752592532275843088703636),(568,58830784749582),(576,15839617196),(580,136350045495326),(581,136904701575369),(583,224306345377817),(585,8486488680436583743642),(586,224308761436232),(592,139103993299117),(593,136904701452441),(594,9187564043223227007144),(595,1360149216785522730),(596,136351656951841),(599,68727060914208),(600,15839617069),(601,1878069771741388831),(602,1823976542863245327),(603,1558296054712582170),(605,10403078258),(615,10604380190),(618,4612167953621134778447),(619,65289927286995357590036615),(621,8043748803868984664179),(623,517963990832963606),(626,14351814606019314769930),(631,126454307012641),(633,9298154428528460398742),(635,120410953138290),(636,9187464955233519714418),(638,8389558363),(639,172627016982570),(640,8043496572600890507354),(641,3506207),(642,124829228345221518832894039),(643,579422134970316159343226077299),(644,827016490425869025852934111246),(645,12322888959833657655327),(646,30239254331398),(647,43432857034774),(648,623997044287575774020696080499),(650,8389492769),(652,193520221224992),(654,194620672491619),(655,194621209395299),(656,1085497268340605066),(657,1085496167889346736),(658,132506923409588),(659,1612345298024849481),(661,1139547061341741171),(662,119311441690777),(664,11207573546),(667,75264229494199290384801945),(670,284753715345052505215930204191),(671,8855256894083166822423),(675,225331686432804012192944087063),(676,139103053766856),(678,7464223873909382567507512227364898),(679,14362787926),(686,75264524651106169085329486),(687,69521130730605173787492486),(688,1040449725315596456),(689,1040453024588947570),(690,986406528108871734),(691,136903627808882),(693,1040449724912812182),(698,1035949424760234190),(705,6937391256114866212516770131591240),(707,75264524660099074420359198),(709,990912326558498963),(710,10551758310185252413469),(711,277331515939561726010775109666),(712,9335174029561348718773),(719,594276506644208494287904653424),(722,1121528812594897041),(724,9335137998565105172637),(725,968386083359498375),(726,1135039063399170220),(729,986406530055766216),(732,9187564043225642893426),(735,14094319730),(736,8080637785666051260531),(737,65590129361329886120231052),(738,1751918948825391110),(739,940939006552489657315124207647),(740,97863179329587),(742,47834259308566),(743,66496713050082214595928203),(745,9187514494833447780466),(746,16376283250),(747,16376021106),(748,134154512908402),(749,94902706179777974298034182),(756,9335174027361318961352),(757,30238717501466),(758,9150638971600273023031),(759,224306613780509),(760,503638508511097502809358106138729496510498),(761,139104933027954),(762,136905641074802),(763,1139547609016713330),(764,139104664330354),(765,139104664068210),(766,136903762043084),(768,76473745650166570851860680),(770,517973337956999210),(771,9335169526508390031475),(772,9150688560678224183411),(773,1135044010865754227),(774,1139543212648243404),(776,1053963273782313099),(777,9335174018015335997554),(778,990912328840241299),(779,1139547061341700301),(782,75264635318065312367788238),(783,716158662482206859),(785,121510733349021),(788,940872212183331217602410586146),(789,138551150149809),(793,1135043459901522009),(795,9335038907826619105480),(797,1117012564825276443),(798,70730646877534465519370282),(800,1049465170840576134),(801,8597218685024632193230),(802,136355549659191),(803,1824007879146037254),(804,15717659148631343712256006),(805,37481165033591828967522336),(806,62128514154525),(807,1747425245675192354),(808,307042983687595652805013159942),(809,15975128092202537992206),(810,1842000837849972770),(811,3449143),(812,136355549659318),(813,3514655),(814,3547451),(815,8486470658337264525426),(817,3318031),(818,3186967),(819,212942008510136900825406062598),(821,3318039),(822,3186971),(823,3318043),(824,264934885918619034886045122578),(825,10588845448168846106650),(826,3514653),(827,3383583),(829,9335137998015349612658),(830,927827287293026326),(831,136905573982361),(832,17594266632214),(833,1769943243812044834),(834,131951998795806),(835,136903761952921),(836,1115641479014811705656825453035526),(837,3187043),(838,120960977133715),(839,252556090431464455613664477190),(842,3187015),(843,26391097901070),(844,3984978655114472849422),(845,136349911810081),(846,1080990366620844071),(847,76473745632143375913828466),(848,3547439),(849,282266651374322594358569009170),(850,16711065689),(851,224306345467980),(852,3547447),(853,927821796849270862),(854,3383611),(855,3416379),(856,108208048433055081740124230),(858,1139547609352470709),(859,76171182126799605006909472),(862,3088705),(863,98416425255046),(864,50583440850976),(865,3547457),(866,189168778616193046),(867,129207382008015),(868,3219805),(869,15054128499941211496480),(870,3318091),(871,3691307034),(872,13299659908426249258868742),(873,3318099),(877,711649014735487006),(878,465521732008362287325348680160725941960710),(879,3481935),(880,3514703),(882,213311497658440),(883,3187027),(884,968386083359547545),(885,1035908187906162790),(886,1121523315238363340),(887,511825889608668849076150633834767496839222),(888,8486470661086043594866),(889,3449175),(890,3514711),(891,129206509101195),(892,3416411),(893,3514715),(895,409857804808216601),(896,8892371093803075444918),(897,139103053611165),(898,1080944184179867760),(901,9335174017465580175474),(902,3514721),(903,5866771764703640297614),(905,1116972981198831736),(908,29922832695026112912244742),(909,136904768684149),(910,3449191),(911,3481959),(912,86871082532894),(916,8276109519629990815796426610901030),(917,3383659),(918,40047293748989299493529522600487837832),(919,3481963),(921,132506654941382),(922,224306345467983),(923,517972787932512298),(924,1053922586415644778),(926,1139544862318485724),(927,8043744287075083632754),(929,16711876725),(930,3416435),(931,3449203),(932,876570),(933,517967839459205205),(934,463918595677175822),(935,10551929453568162258970),(937,3449209),(938,1080963973845483571),(939,1058472916629209118),(940,8634058125027981770890),(942,119858982232154),(943,8701777669857249412808072690393111),(946,1139531116342493384),(947,1630431714076123171),(948,563013732679901276),(949,420),(950,424),(951,4243215057748501389391),(952,8634067138824910782578),(953,7637672709877644050571),(954,3394354049544154751002),(956,136905372786870),(958,15975393807879759020064),(960,16980517099),(962,1121523314633326641),(963,126453501706273),(965,20106419331138283333920285662514503703),(966,8892321555856307388570),(971,1085497818096500936),(972,684627416971264024),(974,563013181514670106),(976,43432857034778),(978,981897970612166682),(982,1058466323519627468),(987,1139531116342476954),(989,508952940871295010),(991,1288079526508888095),(992,234210822807764998),(996,65289410557456870878118033),(1000,409868250168680467),(1002,8523382168583600005267),(1006,136355549462640),(1010,8043465012764586795031),(1014,819735405792378934),(1015,1098998170208862322),(1017,563013181514670111),(1018,1139547609352052850),(1019,120408805367922),(1021,981864992377716826),(1022,972895727683526770),(1024,132505983885488),(1026,9335169526511208923336),(1028,1040449725651321031),(1029,824242854582894678),(1030,172626681258013),(1032,1035948325181448397),(1034,1135006073687965820),(1035,4575283464424284102690),(1037,67133518578307852735244202420654637090),(1039,8080597252170094690443),(1043,50029926801422),(1046,138548129792033),(1048,8043748798918967836787),(1049,450664279633971427570110054536),(1050,3691200518),(1055,1630362445917413455),(1057,121510599155912),(1061,9335137998015349202993),(1065,986406526230118514),(1066,9298240006262598221958),(1067,136351656935452),(1069,1504245711217672223),(1070,75264266383184937822576844),(1072,136350046027809),(1079,74962293205176722878677106),(1080,76472638732920062094139546),(1081,69823546729544850863652978),(1082,9298145413631751454874),(1083,9150666051473898553478),(1084,42041298039091981039655947453574930446),(1087,8080367507011749019670),(1091,911200040096166688525549699102),(1094,75263639076759851607670918),(1098,846820508149126327687409426454),(1100,986407080079966322),(1101,136355549659256),(1102,78621994049584),(1103,196819561537571),(1104,657604719695413281),(1106,115460935925874),(1108,1288079523354763286),(1109,10552654622726823018518),(1110,8043744285425212391538),(1111,76472712258655138790621324),(1113,13872496542763753201752),(1114,277331515939561726011110653986),(1115,13893189647),(1116,544999334170386520),(1117,69521389070625237620080840),(1118,136350046289950),(1120,139104932790386),(1121,594245071879327059109264850984),(1122,10604380193),(1123,1139547608613855346),(1126,127008023109834),(1128,1058466873409265803),(1129,9335174030111171772494),(1130,13892804747),(1131,1711436585663029293),(1132,129206509478030),(1133,3547423),(1134,118211392708743),(1135,1360143716006101034),(1136,1103501769634365555),(1137,563016481593237611),(1139,428),(1141,13892116495),(1142,113812742332561),(1143,98967590600871),(1144,1049465171377447046),(1145,1288079523354763278),(1146,9187564045973415370897),(1147,138554572242993),(1148,166033436835854),(1149,139104596893867),(1150,26391097901082),(1151,139104396075240),(1152,9335173996571838972018),(1153,136904768675993),(1154,4612231017210795745367),(1155,413),(1156,1121528812595151024),(1157,1121516168143847539),(1159,3383643),(1161,1085495068377948360),(1163,63779392602162),(1164,1134987379708313724),(1165,199018785882147),(1168,26390829465614),(1169,9298276019114752237646),(1170,9187564045424532250829),(1172,569518312461471699435135221875),(1173,21073649690),(1174,48384350666774),(1175,56628540211214),(1177,1117025214175707245),(1179,1117010367546597430),(1180,3416445),(1182,9335174019114646208626),(1183,9298280541963685626060),(1184,139104932479090),(1185,127008023109774),(1187,9335174030107010637969),(1188,139104395829424),(1189,113812742324363),(1190,1117025214578606280),(1191,8486484121853924925523),(1192,86447493973113646958772238),(1193,8633787858466026315806),(1194,127008090284239),(1195,8486470663288824971398),(1196,1135026963468754974),(1197,1121528813870358728),(1198,172629432877087),(1199,9187518998982964994201),(1200,17594266599438),(1202,127008157302898),(1203,972895731307700371),(1204,118211795427475),(1206,1035914786183626779),(1208,986406529451376754),(1209,626446022704158281875865084041),(1212,8043600158134588669966),(1214,127007485730951),(1216,481935193209569311),(1217,132502963200105),(1218,118211392684167),(1219,86446830160570457639878687),(1220,1035947773277192231),(1224,8892389116448593272946),(1228,9298275992726473170974),(1229,131955220398112),(1230,166033436753934),(1232,136355146186807),(1233,120410818691186),(1235,1121528813870030962),(1236,16644243511),(1239,128107534688406),(1240,1558296054712647711),(1241,416),(1242,136905372827849),(1243,1612345298024710199),(1245,15771852939),(1246,129207314800782),(1247,15771754635),(1248,1121530463405916274),(1249,1135043459768008818),(1250,16107815056),(1253,111834973357709642949214290),(1254,127006882054278),(1255,119856968712225),(1256,7969714102104837243027),(1259,118211393175753),(1260,74961333870937287085711431),(1262,1139547610761887858),(1263,139104060407989),(1264,172631043530778),(1265,1135043460169924701),(1266,59380809154586),(1267,3416427),(1268,113259361976353),(1270,15772262570),(1271,409642),(1272,132506990731465),(1273,119856431841313),(1274,128652524994593),(1275,216190376380383246),(1276,138553096110173),(1277,1414192958781399082),(1278,1121511768218574962),(1280,63225609928730),(1281,1058466323049865370),(1282,16107307057),(1283,1711436585461702748),(1284,21475098641),(1285,9335169523761758765171),(1286,118211594494102),(1287,127007485845639),(1288,1058466323318284403),(1289,1558295503815581722),(1291,846777282889565315709932871698),(1292,16174129201),(1293,120410617782426),(1294,846853145309220565352855535686),(1295,16711876713),(1296,1585335794418778144),(1298,15772237962),(1299,14832803954),(1300,16712106089),(1301,119857371365409),(1303,8043753311868605218931),(1305,14295646322),(1306,9187564043225643262066),(1307,745503),(1311,68725584314442),(1314,8634067138824709456076),(1316,916185041101089603360561643547),(1317,9335151511563212128460),(1318,60150553536432805996773516),(1319,136905372786864),(1320,139102651064434),(1321,16174096433),(1322,827016490278240978391219650574),(1324,63779392733266),(1327,68725584363552),(1329,10552519480644684996622),(1330,139103993290957),(1331,139103993192653),(1332,1139531115805270173),(1333,8634116677871190270156),(1334,132506654793897),(1335,8523377665534265466995),(1336,68727597850716),(1339,128653464518689),(1340,50029926801430),(1341,409626),(1342,876594),(1343,68725382578205),(1344,1053962173465329862),(1345,579422437386274564424498511987),(1346,8892398124191428870176),(1347,3221569574),(1349,414381199335882783),(1350,6107537434),(1352,13893189767),(1353,8486475169637500305608),(1354,1035945575932575944),(1357,13208413754460270772294),(1359,136904701575337),(1360,136904701305001),(1361,136901480063090),(1363,127007486042247),(1368,1058472370632253645),(1369,75264229273503114548084790),(1371,463919145969901590),(1373,972895729294139506),(1374,136905573965977),(1376,136903694655602),(1377,1062978719307120844),(1378,925728),(1379,127008023109798),(1380,716156463526002742),(1381,9150666051478529630323),(1382,136905372827879),(1384,12618090910408166268998),(1385,13892698187),(1386,9187519000082476769395),(1387,972895730502393991),(1388,128653061865505),(1389,36574212144214308915871762),(1390,344090),(1392,343),(1393,9187564043219535364128),(1394,9335137995815588044944),(1395,1040449725516931207),(1400,1135039063265091786),(1401,9187460451637516640371),(1402,14564368498),(1405,8080646800015688802418),(1407,990912325082046578),(1409,106394622792125097779626016),(1410,50033685037085),(1413,393245),(1415,307042983687456028022492430370),(1416,1135043457620263026),(1418,1139547610761625714),(1419,132506655056073),(1420,136355146809450),(1424,127008022913159),(1425,517964540790104090),(1426,139104932921458),(1427,1044962120432017577),(1428,972895730301067417),(1431,76473450488742895968469198),(1432,6107168799),(1434,6174736416),(1435,1058466873409249419),(1438,132506923524301),(1440,7717969946),(1442,113812943659143),(1443,1747463178826350626),(1444,1062978718233239690),(1445,8670956121169920614514),(1446,15503794342),(1450,1139543212648243401),(1451,63475173277808086433841299),(1455,1049459124130234482),(1457,10552519508132475691030),(1459,1135039612953878729),(1460,1666466566462398514),(1461,120960977158219),(1463,4612231017210393067552),(1464,981902378457514098),(1465,68727597662240),(1467,563012631691255822),(1468,1139547611097555175),(1469,1288072926284996630),(1470,127558852460712),(1471,1139544862318362829),(1472,11142887389289425272846),(1473,8892109854235006476430),(1474,12618090908207934595091),(1475,132506923425997),(1476,21073059890),(1478,129206375235739),(1479,136904701501641),(1480,1040450275608289415),(1481,1044962121707339982),(1483,136905372786904),(1484,136905372664009),(1485,1139539913106604205),(1486,846820507706706249576388157522),(1488,139104932921525),(1490,1612416766616059942),(1491,1139547609687761010),(1492,1139543211641249949),(1493,1139539913106366621),(1494,136905372663977),(1495,7969754636150751019153),(1499,9335169526510470668403),(1503,130306826453197),(1504,990912328974811250),(1507,4612203982414462312462),(1508,129206509478086),(1509,9335174026808475754610),(1511,127558852731087),(1512,129206173646957),(1513,1035947225669820618),(1519,139104932790485),(1524,139104932741234),(1525,10551929453568162258958),(1527,972895730905047175),(1529,15772377295),(1530,15772278923),(1532,127007486197961),(1533,1058472920723677391),(1534,1711436585998639196),(1537,4206100871226155401234),(1538,120406858768467),(1539,56628540162062),(1540,9335038907277064642675),(1545,108203325485551235583762470),(1546,8892312527214696603738),(1547,981904029939548275),(1548,136903493566578),(1549,1135039612953886923),(1551,1288047087694618638),(1552,544759209075239204665674637457),(1553,8523364149785433104498),(1555,136354006221005),(1556,10551947485560401297439),(1559,103916064104594),(1560,139104396075184),(1563,75264118746180301813514390),(1565,7343049349592778218679346689310730),(1566,75264524651112766155096154),(1570,1139531664151781490),(1571,1121525513388884082),(1572,1040449725315375251),(1575,100067437764751),(1577,136905574113449),(1578,113812943519879),(1579,76171182131342791616856236),(1582,136905372786861),(1584,9335137988668561154249),(1585,139104932790453),(1587,1139540460714762354),(1588,47455983799181518172184717),(1590,9335174030110165246157),(1591,56825306493165181198278796),(1593,381),(1598,562999987106349088),(1600,16644489368),(1601,9150404803113427607606),(1602,9335110967616660021387),(1603,131955221250102),(1606,208915598639157),(1607,213308745850914),(1609,1639378441600868396),(1610,222104838873122),(1611,819754099772031030),(1613,981904030141407378),(1614,262466865186225991416331493382),(1615,120960977551507),(1616,1139544860908757149),(1617,47455983803686217311174796),(1620,8596975459854200217740),(1621,139102986313901),(1622,968391028141899890),(1623,1121528263040491673),(1624,11585672299654677758072),(1625,109412029908202684592807978),(1628,14563377184),(1630,226507784880219),(1631,58830449360938),(1632,7563957791726800871560),(1634,69521277926230652866912298),(1635,131956832059494),(1636,977399330801049742),(1637,927828395126538267),(1638,1080950782457413659),(1639,132506923147434),(1640,131955221053470),(1641,7181058074),(1642,202317723697256),(1643,129206509478026),(1645,1121528814138663081),(1648,810742502202261534),(1649,213862662881379),(1650,1117012560395837527),(1651,1040449175492542598),(1653,15827824379233628250182),(1654,12765664862997775466522),(1655,131956026753114),(1657,1117012564556595289),(1659,995415378242396298),(1660,70729761325728686972256298),(1662,172630640795674),(1664,113259899133976),(1665,109416420787265219813277726),(1666,16107307040),(1667,8634112154473641828406),(1668,7718395957),(1669,6494015110253986848910),(1670,1396179110094749718),(1671,1117024664486740134),(1674,10604478497),(1676,8892141388778314014750),(1680,8117553796209922244754),(1682,510079659085119510680716787846),(1683,1139544862318485692),(1684,9187564043225508987080),(1686,1139544861982810317),(1687,199018853261410),(1688,136904768463029),(1689,75264635367604908268863694),(1691,981897982156300435),(1693,1116991675178483832),(1696,129207314800775),(1698,12765628834200420999199),(1699,128103306305670),(1704,8389492828),(1705,1711504762094985308),(1706,121509928083654),(1708,229255892361242),(1710,1080983764852793371),(1711,111833718681875605451677746),(1712,132506654679185),(1713,8486430102296889712670),(1715,968361341193633816),(1717,1053941280395296874),(1719,927840490828922958),(1720,119857236664347),(1722,1121528813870039208),(1727,128655074705451),(1729,16175136800),(1730,1630433370859986986),(1731,1585333595462623264),(1732,1117019163639873575),(1734,846853145309220564801958363154),(1738,21475762208),(1739,1396163716931960851),(1741,222109200908327),(1743,76170444013849974603464852),(1748,29058531360),(1749,113812943544455),(1752,1693419988130136137),(1753,11585068718336885735464),(1754,91284746525816695933976616),(1756,129207314800655),(1759,1058466873409659027),(1762,981897979068268571),(1763,139104396075040),(1766,981871590588432527),(1767,136905574195431),(1768,208915598835803),(1769,1139539912234213546),(1770,1085496717511073962),(1772,100617260548135),(1773,8117414156033902870561),(1775,132506654941360),(1776,432),(1777,393248),(1778,1450016),(1780,13208332681419566997559),(1782,132504641413265),(1785,139102986346675),(1787,1139543212648267893),(1788,66498926925102680015872140),(1789,7932807100959110078600),(1790,8707854107422428995729),(1792,7302553858654636807923421443063846),(1793,1612416773058781222),(1794,1135026966689980494),(1795,61483163788713307506905517617576296482),(1797,1747562685366845474),(1798,116010692018355),(1799,1080977170870697999),(1800,136905372278929),(1803,12618036865563303231567),(1804,307045703881379257362772492322),(1805,1121528813870096557),(1808,138554572914812),(1809,119856431841329),(1814,1441288232415395872),(1815,136355548954703),(1816,1135026962529230864),(1819,109412029908191688335450154),(1827,626469296297154363205044256908),(1829,48362825760364177378099336),(1831,7637672708777528352904),(1833,614091105273031192835504939157),(1835,9297978718315480530976),(1836,66498483964537087903039633),(1837,4787193425973100968204719336169612),(1839,6678442016945168629896),(1841,8080601732130087682126),(1842,8707854107418469433483),(1843,136355146301483),(1845,981884777949028379),(1849,6107250717),(1850,136349106503713),(1851,56630150881291),(1852,48362678168397189192204428),(1855,8154420235271450837128),(1858,8855491110951476633678),(1859,136353267761230),(1860,1116992775227015336),(1862,7969952794534623781014),(1863,9187437903399454187670),(1864,1080962878159519856),(1865,7181099056),(1867,1360145918250639408),(1868,127555161161777),(1870,5903674260600472608903),(1874,12765664862997775466527),(1875,29058400273),(1880,11585672299650651226232),(1882,131957099724843),(1883,86447494243330724112629774),(1884,113260301500449),(1888,10604445729),(1892,1117005967486820430),(1894,1139531116342124698),(1895,1135043455740772441),(1897,1135020366264770638),(1899,1135039057962598493),(1900,114857251103395488465649742),(1902,9150517390904753438840),(1904,139104396075180),(1905,1135026961186545691),(1907,72846414748459278966317232),(1912,138554169589803),(1917,9150553451042148909206),(1920,127005875380393),(1926,126454441230369),(1928,11142887349698013937678),(1929,1117024663345430617),(1930,119857371906075),(1934,166033839439910),(1942,5792966772361025167496),(1943,129206508986507),(1951,711649014735487009),(1952,7416311777693990502540),(1955,203417369329699),(1956,9335169515515353694236)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2400002 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e1a0bdc1690ee5 0x48c16e892f0886 0x2004020872c82fb 0x5f41448a050b7a) (w 0x59c0de896900f2 0x5ec18c81871142 0x2b408f8123037e 0x6fc0b38d248083)) (q (w 0x47c09188a10246 0x2b341cf417d815a 0x1c0c27983cd138a 0xc64494883106a6) (w 0x34c4f4817d001e 0x2b408f81230082 0x239c37085088083 0x39d20f5c831067a))) (q (q (w 0x16840f587f505ea 0x3c13b83170b36 0x1e418c818713d2 0x1440cc819d05ae) (w 0x104056811f037a 0x4c40be8169002a 0x1741e98053037e 0x2b408f81bd00a2)) (q (w 0x5f40b480150082 0x7ae02981bf0262 0x1e1c49782891d31 0xcec37489af06a6) (w 0x1440cc80f103d6 0xc640de818700f2 0x47c0df817d02d2 0x14c0988041015a)))) (q (q (q (w 0x19419d4051802a 0x6fc3748477069a 0x2812032c52d023e 0xf9a0bec2890b76) (w 0x23343c3817d113a 0x228412083cb07a2 0x5ec18c818700ca 0x2b408f804100a2)) (q (w 0x48c0df80530262 0x3c545a04041802a 0x14e2f6889680a3 0x19618983110021) (w 0x1762056c41f08e5 0x29418d41318bea 0x11da0bdc0410246 0x5ec430417d885a))) (q (q (w 0x177c316417b8082 0x7de32a82f683d7 0x227211fc3f51d71 0x4ec06180bb0512) (w 0x17743b442c580d2 0x2e0c0f386210532 0xf401f80110e06 0x2647978e4f14ee)) (q (w 0x231468a8ec1037e 0x4640be40998996 0x34c56080991e7e 0x5f6760849f0246) (w 0xb5e24f811913a1 0x64449f86030cfd 0xb5c79f8f2f0132 0x48c57987030a22))))) (q (q (q (q (w 0x3b0424f88c51a2a 0x189204cc17d037e 0x2642ba8a2f0c82 0x3b0424f812302fa) (w 0x242c32189028133 0x1f24218417d893e 0x464073896912ae 0x231468a812302fa)) (q (w 0x39620becec1093e 0x25a423b833b01c2 0x1ac216bc11901ce 0x11dc23c88e1067a) (w 0xb64032862a862f 0xc5c09d867f02ee 0xf428d876b0e3a 0x3cbc72780bf14ee))) (q (q (w 0xb5c79f827f00d2 0x3454091817d15e6 0x3b0424f8f0d118a 0x1040bd81bf0132) (w 0x2dc19d417d802a 0x684149827301e2 0xfc31584570022 0x1a472780bf007a)) (q (w 0x3b040df8f3f04fe 0xb5a05bc8c51a2a 0x2fa149c1190cbe 0x5dc2e7862b1b9a) (w 0xb140c3431780d2 0x115a162c1bf024a 0xcfe06180bb1b9a 0xb1423c836306f6)))) (q (q (q (w 0x3cfc05b8069062e 0x5f44608ac10526 0x345400a81230132 0x3b0424f8f0d118a) (w 0x2660bd8041037e 0x51a05bc069067d 0x5ee0738119037e 0x127c0beca7110c1)) (q (w 0xf1c46680d302f6 0x54381833b03ce 0x132c04c89690082 0xa4e24e87c882f7) (w 0x7ac0548e4703cd 0x160413b89b31272 0x284a162c123037e 0x61a18bc8e70df6))) (q (q (w 0xe1418b433f9682 0x218425d82c507a6 0x127c0a78c491456 0x1c416b81990342) (w 0x6fc149833b02f6 0x4640078041002a 0x2314073809912d2 0x5ee0208d150082)) (q (w 0x5f43128537067d 0x79c2658a2b02be 0x25540698a6f0e06 0x10468a8099002a) (w 0x21844ad8cd082fb 0x79c265817d14e2 0x25540698a6f0e06 0x10468a8099002a)))))) (q (q (q (q (q (w 0x2dc09d847682fb 0x6740788065086e 0x61c5a0814f0b9e 0x540df8a9f12be) (w 0x48c0bd8f3f00d2 0x2640be88c51a2a 0x3a3421b419d8082 0x540df812508ee)) (q (w 0xa4e020817b1a2a 0xa4c020819d0951 0x2b623780ac833b 0xf4c149c58113c9) (w 0xb640a380ad0676 0x9bc53b8011071a 0x2fc2bf803d007e 0x53c6e6805f0176))) (q (q (w 0x6fc0cc813302ee 0x255475c80151456 0x5ec79f80690132 0x1044628d150246) (w 0xcda02fc19d02fa 0x1942bf829f07ea 0xa2403c805d00b6 0x4ec06180bb016e)) (q (w 0x255475c8015037e 0x5ec79f80690132 0x17c0be88c50246 0x2fa056c0411a2a) (w 0x4431582771cca 0xd4c19d8baf00ca 0x2640df80ad08f2 0x48c0bd8f3f00d2)))) (q (q (q (w 0x3c4077817d118a 0x2b60208d1500be 0x4419d82731cb5 0x2ec05f803d007e) (w 0x3c40568ddb1b9a 0x1a40be805f01de 0x6fc68a88c51e7e 0x5ec02080150246)) (q (w 0x6846e685c28023 0x231468a81bf1bb6 0x79c53880d280bf 0x132c4218703119a) (w 0x5424e809900be 0x3cfc034849f10c2 0x231468a812302f6 0x79a02fc0410022))) (q (q (w 0x132c38180ad97fa 0x20fc53b40b79a2a 0x308422b85810b36 0x279c49c80b707a6) (w 0x345403481bf1366 0xa2434c40b7918a 0xf4c6108a770b02 0x3ae405b80d30afe)) (q (w 0x9fc02e805b1b9a 0xcec00a8a2b00f2 0x127c4308499093a 0x48c0bd8f3f00d2) (w 0x10400888c51a2a 0xf4c1c6829280b7 0x173c0998a77029e 0x1a451580d300aa))))) (q (q (q (q (w 0x17675c88c51a2a 0x30e2c08c7303d5 0x3454034813307a5 0x63c05b4133918a) (w 0x17406181331086 0x4fc0a0806503ce 0x250c05d8eb9007a 0x2184034805f00b6)) (q (w 0x23145158f3f0676 0x126424e849f1a2a 0x48c0df817b0022 0x3b0404c8041002a) (w 0xbcc6b340118082 0xf63208478802b 0x3a244818d75093e 0xbcc3cc83f50e0a))) (q (q (w 0x7fc10186ab0fda 0xc643f680150402 0x240c70184788083 0xbcc7448799093e) (w 0x1dac38e80150fda 0x80c0ff82010432 0x1fb402084430dd6 0x5c28640158632)) (q (w 0x4ac0de82f1029e 0x10600a809b03be 0x32341f88441070d 0x297c6e8879d043e) (w 0x26cc49c8a8d09a2 0x15f430684d680b7 0x2142ca89490f36 0x91c1248d7f0512)))) (q (q (q (w 0x2b1456e8de3104a 0x206402d882b0fd6 0xc64020881d0022 0x6f40b5814f130a) (w 0x5404d81df0256 0x1062cd89dc802b 0x1761d78cf71cb1 0xcec03883cd0331)) (q (w 0x17e2dd85bd135e 0xa2402f829100f9 0x1a8402e8a251702 0x255c21080d71bc2) (w 0x77c153800b0632 0x90c04f807902ce 0x2b1403e405d824e 0x37ec64040658022))) (q (q (w 0x2c42b5819912b6 0x19402f80b5189e 0x77c18c842101ae 0x174093824302ce) (w 0xb440cb4065802a 0xadc02f8071082a 0x169414f84a480bf 0x3ac0768efb149e)) (q (w 0xc3c2ea408581ce 0x17c22784510336 0xc640ef808501ca 0x17e093847702ce) (w 0xb4402a8a4b1b3d 0x113c228819b061e 0xc3c0694085866a 0xadc0388199032e))))))) (q (q (q (q (q (q (w 0x21623b80e5010a 0x39c64382f31a01 0x19402f807d010a 0x77c153831900ba) (w 0x49c121809f02ce 0xdfc0214015802a 0x2ec6a386248087 0xc6408f8c8080bb)) (q (w 0x10a02fc0150c3e 0x25c00481df08da 0x10e30f811f00d2 0x240ef805d00bd) (w 0x187c08f8069012e 0x1f8200ac0150086 0xac40ad88230632 0x10e127804d061a))) (q (q (w 0x17623c8cc908f5 0x5ac18c883316e1 0x1f140df80111d3a 0x46c4fa803703ae) (w 0x53c5a08ad914ee 0x27d418c88231d3a 0x17e53b81bf15b2 0x382c12482df0611)) (q (w 0xbbc32982210c9e 0x196350831d05e2 0x37844d986af02c2 0x26cc3578064810b) (w 0xc6441188471bc2 0x365a04cc80314ee 0x1aa404280990d9e 0x208c40188471bc2)))) (q (q (q (w 0x441158a770632 0xb4c637408590ca 0x222a04ccc2f057e 0x132c2ee86350c5e) (w 0xac422a89a08163 0x31bc05885d9081e 0x26cc49c8e790b9e 0x208c43280850052)) (q (w 0x26430f80f7012e 0x17c39c816900d2 0x6fc008822b0632 0x27d40eb87c514ee) (w 0x3d04311402995b2 0x25c73c85ce810b 0x1ce40b480690c3e 0x27d40eb87c500be))) (q (q (w 0x21453b81bf15b2 0x1ce403480970052 0x27d40eb87c500be 0xa653b81bf15b2) (w 0xf3c0578e7f0e59 0x39c08a8c6f0336 0x148c120405f82ce 0xa44442805f18d2)) (q (w 0x1e46f086530512 0xa406281150e1e 0x75c3e283191046 0x200c53b8ad913ea) (w 0xffc1cb4029837e 0x70c36c839880bf 0x29e41f6878a810b 0x1a9c1b584668133))))) (q (q (q (q (w 0x21fa058c4dd092a 0x49c23b40b5829e 0x1c9c2a540b78856 0xca41ca40bb84d6) (w 0x35e2898d528187 0x3963fc80cf10c5 0x37a417282a90b91 0x1dbc41040eb8432)) (q (w 0x2dea076c819103a 0x14f4675412391b6 0xefc36e41278a06 0x1bd41b5801d008e) (w 0x24b43408961166a 0x4ae26f87f911ce 0x36c59a87f107c5 0x1a044b08047003a))) (q (q (w 0x24b447386f508ca 0x4ee2118c188267 0xdac2c186950dc9 0x239c59a86f515a2) (w 0x1f5c3b787da827f 0xb020a0c7d90fbe 0x13641f88a1d0dce 0x1dac59a86f3077e)) (q (w 0x28d42278df8828f 0x1be03785a51c36 0x59e0998d631259 0x1bcc26f88951081) (w 0x3b6076876b0202 0x1d32080c39306cd 0xe2c04481ad009e 0x1bcc1df83f11c2e)))) (q (q (q (w 0x1dac59a810b11b6 0x3c4a0b4cab71bc2 0x71c349417787ea 0x33b464e81ac82f7) (w 0x239c37d865b151a 0x63e0868d0c82fb 0x21f20cbc07f0e09 0xedc1fa817702d2)) (q (w 0x49a0bbc76b0e3a 0x66e2428a211026 0x1a9c082810b0395 0x56609f8159151a) (w 0x239c0ac86fb0725 0x1c741db816882b3 0x57c0ac419d8ed6 0x1ffc431894f10f6))) (q (q (w 0x42c08041598fbe 0x103c54586e5020a 0x22ac3f38889101e 0x8ac241848519ca) (w 0x219440181268203 0x201c093886683d7 0x22e46cd8c12824f 0x1d2c293826b024e)) (q (w 0x1dac38e81eb0a36 0x218a0ffcb35077e 0x30a44154203827e 0x7b4143421f90da) (w 0x1214325426f83de 0x79c4ac844484e7 0x1fa44ac81e884ef 0x9fe197836083d3)))))) (q (q (q (q (q (w 0xa4e2fd83111a4d 0xaf408b816d16ad 0x98440c42a7885e 0x361c4264261821a) (w 0x33c42642c587ea 0x4cc242880f1102 0xb4e0a388188267 0x378416bc28b0ef9)) (q (w 0xc3e6f1825105b3 0xc5e28f81cb0e2d 0x16a2194c2fb191d 0x212c69d43378b2a) (w 0xcdc1888313063e 0x20a42898546866f 0x13443af882a867f 0x196c0d6868107b2))) (q (q (w 0x123417b436191ce 0xdee049882686c7 0x241452c8df703cd 0x29dc0e587170a3a) (w 0x35141c7810b0996 0x103c1ba81b11362 0xdec008822b10c2 0x68c4d986f90a52)) (q (w 0x9bc47386f50cb6 0x6c66f086a10126 0xddc34882f50439 0x216a1bac28d003e) (w 0x1b340e383990042 0xdfe14383051036 0xa341458375133a 0x2d8c18f815b02ae)))) (q (q (q (w 0x28ac43583ed0f42 0x1a84049826f0362 0x1d1432d86e10d86 0x68c4d988e71bc2) (w 0x225a0d8c3d50a52 0x1f441b3438396ee 0x57441182c1071a 0xfc404c88e70cb6)) (q (w 0xfb41ec833f099a 0x6b404786810ece 0x34da04cc8e70cb6 0x91c5b8857f13da) (w 0x29dc4ae8add0552 0x57c4d986af08c2 0x68c1bd80110456 0x1e8a0aec1b107aa))) (q (q (w 0x27ec6d4433f8602 0x1abc3ae82dd04a2 0xe7443289b31bc2 0x68c515886b07aa) (w 0x32520d8c1b102ba 0xfc417d838b88a6 0x6c44368de316e6 0x5743fc8a2b10d6)) (q (w 0x2784414415d8346 0xcfe19f886a8363 0x23321c7c749108d 0x25540cf8b551086) (w 0x186030822a833f 0x2c9a1c9c3670529 0x318438043958aaa 0x7d456343978e06))))) (q (q (q (q (w 0x252c1f48ae5013a 0x308c2b1899114d6 0x2a021ccc35912aa 0xa74456439f9aaa) (w 0x168457285bb13be 0xc6a1cac3951502 0x1cfc13643b58346 0x1cca1d5c00f0756)) (q (w 0xaf4519833b069e 0x25944aa83ab10de 0xf2e5368aa7170e 0x1a8414082891dcd) (w 0x2b1c1088de104a2 0x26720cfc19f10ca 0x15041f4821100f2 0x1b2440684e28503))) (q (q (w 0x87417686910552 0xbec17f83db0422 0x102c1e6c25105ba 0x42c140833d08c6) (w 0x4ac1df80f7020a 0x1bd437d8101166a 0x239c35088db0cba 0x8ac29588651bc2)) (q (w 0x1fe429481a3033e 0x574598884110d6 0x10f41e6419f8c4e 0x118c07b81050216) (w 0xefc1ca833d08ce 0x1bd46728b350996 0x21946f088e70cba 0x67c1cc83230456)))) (q (q (q (w 0x1fe429481a30c4e 0x574598884110d6 0xd6411c833e833f 0x1af430c423992aa) (w 0x16dc1448543063e 0x1862191c5df0b76 0x1b0c3a9831f14a6 0x160431687630ec2)) (q (w 0x3394191c5df0646 0x8e643582390456 0x12d42e2801f035d 0x236c64a8c8f07b6) (w 0x378c3a482b3055a 0x21941288a7d1bc2 0x8e643687f90472 0x378419fc2d71bc5))) (q (q (w 0xf2c1878864872b 0x210416e819f0472 0x5761da8b3102ba 0x5720cfc1a31d71) (w 0xaec6cf415d839e 0x39c1348a271466 0x21bc4e68a250976 0x266a11cc97d1e5e)) (q (w 0xaee677826986f6 0x5743ee430f82ba 0x153426683c48733 0xffc38887410a32) (w 0x8aa1e2c2911b52 0xf2e23e848512aa 0x37621e7cac510cd 0x1e8442443d181ee)))))))) (q (q (q (q (q (q (q (w 0x133413543d99aba 0x2fd438243e383fa 0x221220fc1b5154e 0x357420f84218e92) (w 0xe64187815d158a 0xdfa0aec1cf158a 0x1b840ad815706ea 0x1a84137896111ce)) (q (w 0x1e84145828d1bc2 0x123c365430f87da 0xdfe1f682f90caa 0xbe410e8c951241) (w 0xddc0e3869105fa 0xdfc181439981f6 0xab46af8c8c883f 0xa2c1cc83030bce))) (q (q (w 0x24c6f18897051a 0x55c3e583370a1e 0x1e840a7815102b6 0xb74294880f109a) (w 0x241c3ad8de10d86 0x2b7219bc9b30e8a 0x378c0a781ad04fa 0xcec39e844b098a)) (q (w 0x2edc2ca89f10a92 0x213a216cde111b6 0x13742c7430f861e 0x177c17d8a710c5a) (w 0xc7c146828b061e 0x378435086c304de 0x378a187c9070eb6 0x2343f885c50652)))) (q (q (q (w 0xc3e18783298126 0xc3c059c0b30359 0x236c3a28337085a 0x12ac2948de11366) (w 0xcde2d7856902ba 0x1e844d98745061d 0x10b63d0884c861f 0x10b417a87a11031)) (q (w 0x1cf422584c5029e 0x16544f885490676 0x89c7054431976e 0x37844f782e30d42) (w 0x89e41482b10a1e 0xc3a171c80f109a 0x10c417185690956 0x14a40ae85af066e))) (q (q (w 0x2962171c3371d0e 0x1c5c28e8c950bc6 0x1c1400b83e1038e 0x3b342768b37080e) (w 0x53c0ad8157199a 0x201c0d185690a52 0x5746f187a100fe 0xb8c71783f505c6)) (q (w 0xc3a19bc2e31336 0x10c62948e2f07ea 0x10c221acac5111d 0xb8c0ae85690956) (w 0xb8e171899b066e 0x1e3c43a80691499 0xa2414783ad137e 0x844112892110de))))) (q (q (q (q (w 0xcec2a98b4d0a72 0x29b43fb8b3d1346 0x53c3d043378cf6 0x2d1a19bc093066e) (w 0xa2c350826f0b8a 0x378c6f0810b051a 0x121404980db0f42 0xa1411583370863)) (q (w 0x1cd219bc2e302ba 0x36c340808f07c2 0x110e407843792c2 0x984221848501b5) (w 0x574142822b066e 0x294443940db85c6 0xcde218822a84c3 0x574532896504c2))) (q (q (w 0x10a417389c284c3 0x5747178261066e 0x287206dc0db05c6 0x3254373845306d6) (w 0xbec37a84d9191e 0x12142818de316e6 0x2134173c84f04c3 0xa1411584ab0fe2)) (q (w 0x2d7a142c15d0cf6 0xba435f853b1376 0xba602a802f0436 0xb8c06d82851335) (w 0xe9c2ca852081b7 0x132c5b7428580b2 0x188c36342e38d8e 0x36c5f9815c8887)))) (q (q (q (w 0x113e26586c681b7 0x268c21184bb1149 0x132c06c80ac88a3 0x36e0e780da815b) (w 0x110e1d38bf90885 0x29c222bc6230141 0x154c6c1446189ba 0x24c4a8446b8a92)) (q (w 0x19747588a71109e 0x68c4738de10cb6 0x36c0ae846b08db 0xfd4666446b8996) (w 0x1dd2237c1a30f42 0x11bc3f887bd1996 0x11ae265846b0346 0x213444480931339))) (q (q (w 0x378438386a11b0e 0x2d341158211120e 0x2ca2237c0db162e 0xd4e1a98b03093a) (w 0x8ac6c382c5111d 0x1964483870706a6 0x574235862308de 0x1922162c1cf0996)) (q (w 0x7d4146828b008a 0xbb46f18f47044a 0x1d1c07b81050216 0x1dac33e82c71be6) (w 0x1094225822b08be 0xd4e203815d083a 0xd4c5418b170675 0x36c0ae8bb7148a)))))) (q (q (q (q (q (w 0x2674137837486a7 0x1e84049815b02ae 0x1a842948ed3061e 0x1974758867d1bc2) (w 0xd4c6f0846d1bc6 0x36c0ae84ab0346 0x339a1a9c5af058a 0xcec477800d083a)) (q (w 0x2c5c541400d841a 0x2ea4522800d0662 0x207c2d9400d976e 0x199a198c16f098a) (w 0x1c1c1bf444b803e 0x26741cc844a88bf 0x56c0ab80930a1e 0x203c42688890f42))) (q (q (w 0x378435082dd0a52 0x5ec10e444b88ba 0x23e4137822d003e 0x143c4ce815b02ae) (w 0x14a418787a10126 0x5ee6f086a105ba 0xf6c00fc01f12c1 0x323c15983290b8a)) (q (w 0x378c17d89ef15ba 0x5ec3f8884704a2 0x16bc255844b02f7 0xb145368353001a) (w 0x1b2a116c0db02ba 0x6a40ea830f8d4e 0x1e8421b83ed02b6 0x1c1c407884d112e)))) (q (q (q (w 0x5ec473865b120e 0x16bc255822d0456 0xb141a98a6d001a 0x2032006c15d01b6) (w 0x5ee41487cb0562 0x20a4116c2b114f9 0xb1600680db1632 0x9bc0ad815706e9)) (q (w 0x24c287899d0f42 0xb146f18de10d42 0x342948e871632 0xdd44ce400d81b6) (w 0x56c0ab8291110a 0x1e842878de304de 0x378435085290126 0x3406d889b1336))) (q (q (w 0xb161318400801b 0x73c006435389b2 0xbdc24686ca801b 0xc0a17bc3ed07e2) (w 0x29f414582ad142e 0x239c37a8de30466 0x1c4c06287d50456 0x57402c82dd154e)) (q (w 0x15821bac0db1112 0xc22200cbcf0aaa 0x6c1788689049a 0x63c3a78beb02b6) (w 0x195c32e84010456 0x1dac6f082b10cb6 0x22241ba882911ce 0x25821bac0db101e))))) (q (q (q (q (w 0xdcc05d44018216 0x7d205dc61905fe 0x2a9c02c8ac70faa 0x12d420083668897) (w 0x378c64a8c8f0086 0x19744018739018a 0x10e17d8aa71bc2 0x13041e683851235)) (q (w 0x3dc08584070816 0xcf45c2892d08c6 0x14a431380430502 0x197435080590956) (w 0x279c47386f51bc2 0xb12021c4cb1366 0x136430c862d06e6 0x1d4444585df1bc6))) (q (q (w 0xb161df89070eb6 0xbec6f1868f07b5 0x27ba1e6c25105fe 0x24b408583cd03e2) (w 0xa04128833d170a 0x361c1df8043058a 0x1a842d78529090a 0x1bd448387071bc2)) (q (w 0x8ac1ba82dd11ce 0x57406d800d0896 0x255417a818a8087 0xe1440b8570858b) (w 0x25f43f68c9f1bc6 0xbec6bf8ea70ef6 0xefc6f080590c4e 0x241c3838d870996)))) (q (q (q (w 0x8ac17a88230fd6 0x36c43774401858a 0xbd4200882b0bbe 0x16bc2948d87090a) (w 0x8ac48387510e0e 0x26cc4f38043058a 0x3406d815d06ea 0xb1656281968087)) (q (w 0x10c0ae8059154e 0xd2c2344375801a 0x21fc36a84070906 0x6c0a783e11d9a) (w 0x4340c7874f17d6 0x223c414817b00a6 0x239c37a865b101e 0x378432e876b0cae))) (q (q (w 0x63e562882482f7 0x8ac1ba817b05ea 0x57429480431596 0x3600683d501b6) (w 0xcec53e84250629 0xa040cc834f00e2 0x37843ad86a1015a 0x29dc0df8117120e)) (q (w 0x3cfc0b68ec101ce 0x345402c88c512fa 0x360e7800c8087 0x53c1c28e3719a5) (w 0x101c12887b70eca 0x1dc44ec8878815b 0x10a417585490126 0x24c16c869682f7))))))) (q (q (q (q (q (q (w 0x218442682dd1cce 0xb6606d800d0346 0x1643fb8aa70e25 0xb66006815d05b2) (w 0xed218ac1510bd5 0x48c38842d985b2 0x1dc44e141238a32 0x3dc23e812286eb)) (q (w 0x139c2758a0d10e6 0x5ec1ba84cb0c46 0x4943c941238852 0x53c0a8830110a6) (w 0xb64006815d0f42 0x211c665874882f7 0x36c0d1817b0803 0x132c764851882f7))) (q (q (w 0x214c09b8707024a 0x5ec0918e63120e 0x5742148ae701b6 0x10c42004123801a) (w 0xcda0bdc0db0346 0x1dfa19bc2d90246 0xcdc6b784591ac2 0x5ec2768c451752)) (q (w 0x3416c81230456 0x1fc4173417b82ba 0x574255817b0862 0xb64091822b001a) (w 0x307c26586728247 0x1fc3e38ccd1a42 0x68c04983f5100e 0xb9e14888fc82f7)))) (q (q (q (w 0x211c665884904a2 0x86a0bdc1a302f6 0x2bfc308833783f2 0x2b9c0bd842909da) (w 0x10c44cd440b8852 0x574205822b084b 0x2dec76c440b81b6 0x1c4438488db1272)) (q (w 0x283407b81251606 0x5ec1ba84cb0c46 0x102c212822b0852 0xb64006815d01b6) (w 0x6ca091c1cf0246 0x6ce6ef8949029e 0x1ce2091c1230769 0x11643c4897d0fee))) (q (q (w 0x2d4340437580b2 0x9bc0d48cd2816b 0x14a41ba83cd03e2 0x4146f086a105ba) (w 0x36c24280b50216 0x48c0ae844b0456 0x221216cc00d05b2 0x3c744034375958a)) (q (w 0xa9c79f41ed83da 0x3b0468a80f3054f 0x16400681a305b2 0x361da815d0246) (w 0x323a091c30505c9 0xc7c137815d8b8a 0xca434042d9835a 0xca6473865b035e))))) (q (q (q (q (w 0xf366f08eb5067d 0x14e3ee82f500a5 0x219440181c50f89 0x261a205cd710e92) (w 0x24a2212c8e70cb6 0xbb2070c07701c2 0x238445d8ca10586 0x3840058ad70066)) (q (w 0x255a218c47908ee 0x331431e40e181c2 0x2834128894d0b02 0x10c4070800b182e) (w 0x196c2128b6301ee 0x3392070c39d11ce 0x196c0d181671152 0x3d1c206416791ce))) (q (q (w 0x2b44207808706d6 0x1d1c47386f5104e 0x2102206cb350ed6 0x10343fc886302d2) (w 0x1bec32d81a30202 0x59c082810b11ce 0x3841ce800d0456 0x39ac04c40e1801a)) (q (w 0x102c070881d1032 0x239c4d986fb13ce 0x11344ce40e1873a 0x378c3e287cb0516) (w 0x24c4b6815102b6 0x1a8400681a30f42 0x68c20041679bc2 0x1006295816782ce)))) (q (q (q (w 0xd9c4448d09191d 0x216c0048021014a 0x378c26383850762 0x1e840a7815b02ae) (w 0x3d1c47386e10a1e 0x18121d8c76b0e8e 0x2114128851b1396 0x1dac3a383b1108e)) (q (w 0x10042768a45080e 0x340708bb70a56 0xbfc18286708763 0x177431c85810c0a) (w 0x17442e582b3055a 0x59c2768a45080e 0x20a43f588231a0e 0x1dac3a383b11042))) (q (q (w 0x340708bb70a56 0x1bec0af809881c3 0x24c238409991ce 0xb7404c886310ca) (w 0x26cc4f382dd1d0e 0xb7442b4099801a 0x146c4404167862a 0x101c2e882f51342)) (q (w 0xc163b58747148a 0xac418284ed02cd 0x3842958099176e 0x275c31b4099801a) (w 0x15b43e8865081c3 0x29e44138019197e 0x2a3403c89e715a6 0x209c28d81679366)))))) (q (q (q (q (q (w 0x21ac440888902be 0x1d62182c5af001a 0xec60048c5507ba 0x2744798e231bc5) (w 0x239c32d83b100f2 0x189c0068305014a 0x25e21eec52b0132 0x39ac4118d0702ce)) (q (w 0x340d183dd103a 0x14ac04c85af0c4e 0x197415881a682cf 0xbd418241a79bc2) (w 0x59c29580990c4e 0x22247338cbe82cf 0x5447a484c6860b 0x30c11843dd829e))) (q (q (w 0xfac39186d9067a 0x1e402583670386 0x1a040d6810b020a 0xe14070822b07ba) (w 0x203c25583d50b5e 0x1dac38e88e70cb6 0x2204444851b060a 0x35aa025cbb7001a)) (q (w 0x8340f180f10072 0x118c3d484071a42 0xcf424283010b46 0x20141158549129a) (w 0x237404e8dab07d2 0x29400584590f12 0x239c37a81a31046 0x5c18086668187)))) (q (q (q (w 0x29220e1c45d014a 0x62c6838475080e 0x1e40d780f70386 0x55c19c887107d2) (w 0x239c32d814f02b6 0x70e48d876b0e8e 0x199a118c9850149 0xc1640683010566)) (q (w 0x13b431c89df0c11 0x94c2c083050f72 0x8c46838cbf0ada 0x6b407b801900f2) (w 0x196c22e81c30d02 0x246c6f0865d11ce 0xcac39b834a8387 0x101c271824d08c6))) (q (q (w 0x131437e864f0daa 0x53c0a885c507c2 0x41433884cb0956 0x2d417d82ff0216) (w 0x8ac2428d87077e 0xf54313891b0386 0x239c37a89070e0e 0x2943f641c38186)) (q (w 0x361c2658a91193e 0x70c1c280e10456 0x241c3838059176e 0x344d989e705ea) (w 0x26429581670096 0x2663d0899a8097 0x5f2070c04b0575 0x26140894167820a))))) (q (q (q (q (w 0x1241b3830682fb 0x5f44148a010206 0x6403c81670456 0x21ac455815f104e) (w 0x196c6f081a3101e 0x88a0b3c3d511ce 0x227c3dd8ea51616 0x151417d85e1070a)) (q (w 0x80c4598a9107fe 0x12146c383bf024e 0x1c1c05284db0456 0x239c37d89070ea2) (w 0x18c1ea876b0e3a 0x3272093c00d02ce 0x2c8c75281050776 0x49c07041678032))) (q (q (w 0x49e2b4804b0c4e 0xe9c1ee8db90359 0x5f6473865b1136 0x199a0bbc1770455) (w 0x56c0ab81c385f2 0x143c70787a105b2 0x68c16e80a5002e 0x239c32d89070d72)) (q (w 0x201c4248de10d42 0x21240bb865908ba 0x5f45628177801a 0x49c5f9804b024e) (w 0x219c2c281fe824f 0x146c2068d2f10d6 0x40409581eb020a 0x5c26d822b02b2)))) (q (q (q (w 0x239c37d865b0226 0x49c0d189b313ce 0x3841ea800d0096 0x22240d388288203) (w 0x23ac54d415990d6 0x68c4108d0712f2 0x5643ee876b0e3a 0x3409380e10202)) (q (w 0x4040ac82f50096 0xacc1fc40e1824e 0x342467e8e188203 0xe141de84c7029e) (w 0x146c2768cbf0ade 0x21f444284491d6a 0x378432e8627100e 0x10d456289b313ce))) (q (q (w 0x20820acc00d0346 0x49c0ac417d85ea 0x16a025c0e10096 0x21ac44b884d02be) (w 0x2b7417f825e80b7 0xbdc17d862d07c2 0x1fe443685df07da 0x1d6c38385af06f6)) (q (w 0x2ff442740e1920e 0x29400b80e11c0a 0x386483875b00b6 0x239c37d815f06c1) (w 0x38402d8e870eba 0x18b202dc04b001a 0x301448b40e1916a 0xc0c2f382ad191a))))))))) (q (q (q (q (q (q (q (q (w 0x1e84145814f06fe 0x225c4268de30466 0x241c3ad8707101e 0x33f432a412785ba) (w 0xbec31683e105fe 0x1ffc44185df05ee 0xb643a681c282b3 0x24c1c2815b02ae)) (q (w 0x204c51283290f42 0xb7435088e70cb6 0x29400b81590012 0x1c1c3ad8de10cba) (w 0x18b20acc9070d72 0xfb46f1862f06a6 0x15a41f881590bbe 0x566483875b0b5e))) (q (q (w 0x18b417f84dd1169 0x248c6f182fb0c5e 0x49c0ac87f1109e 0x241c3ad85af0ad2) (w 0x5664078226824f 0x18b43f582ff1169 0x177c17a83ed05f6 0x3a1c0ac8de30832)) (q (w 0x241c3ad85af024e 0x342b4805b0096 0x21ac4f187f280b7 0x1062093cbf3112e) (w 0x66c03c822b0462 0x1c1c0d1886d1d6e 0x566473865b120e 0x137413187f90b1d)))) (q (q (q (w 0x2dcc31684fd05fe 0x5642ef8de305f6 0x49c5f989070eb6 0x16bc025800d0ad2) (w 0x171c4ae405b80b6 0x1aec356890f1272 0x124415241278d72 0x213c5f981588337)) (q (w 0x56644b889107ea 0x18b20d3cb31079d 0x241c6f1875b0b62 0x177c0528d4102ee) (w 0x340ac81a7086a 0x66a0bbc04b00b6 0x1f7417a88b90fd6 0x2dcc0be875b09b2))) (q (q (w 0x10d40bb85df120e 0x16c025800d02b2 0x1cc4145859280b7 0x5663d085c51bc6) (w 0xe140ac8a91109d 0x3bc46978cbf077a 0x204c2d780a5002e 0x279c441888b0a36)) (q (w 0x16c44b84191366 0x15ba0acc00d0096 0x2c20bbc24d0b12 0x66e32a822b01fe) (w 0x55c15683f907b5 0x399c3a48a7d02b6 0x279c0bb8889101e 0x2204444851b1366))))) (q (q (q (q (w 0x70e006805b02b2 0x137417d82ff01c1 0x241c6f18b730eb6 0x7c432440e19006) (w 0x1d2453e815b02ae 0xbfc316826301c2 0x241c6f1875b05f6 0x7ae2d780a5002e)) (q (w 0x20843f5836d03ed 0xbec17f88d71a0e 0x1c7426e84d905ea 0x2dcc07087510eb6) (w 0x7ac2ef89070ed6 0x16bc0ac81c30bbe 0xd2070c00d00b6 0x1ec404e80370242))) (q (q (w 0x2941fa8301109e 0x84419e8419112e 0x100c6098a9b0f22 0x225c44588910a36) (w 0xd63b5871d1106 0x281c16783ff0929 0x1d6c4078889111e 0x16c44424159920e)) (q (w 0x230c28d836c8387 0x98c0e188e310fa 0x2dcc31684dd09b2 0x8cc0ac85df05f6) (w 0x1d6c38e80351bc6 0x384483876b0ea2 0xd602d804b001a 0x12e12682630add)))) (q (q (q (w 0x239c32d858d04cd 0x3865f780a480b7 0x11643c18c151861 0x1df20accd710526) (w 0x94404982d903f6 0x1a8416e80a5002e 0x7ae17a8e6a8387 0x241c35c8de10386)) (q (w 0x56443288e70cb6 0x2743c141c382be 0x21ac05283b108b2 0x68c0ac81c31b8a) (w 0x57c43582f51cd6 0x32b419983a482b3 0x33cc115880b0582 0x192c242848d0922))) (q (q (w 0x5c2e2815910ce 0x1fe477180a50012 0x21ac43182f51cd6 0x56601a800d02be) (w 0x11643c78ded1009 0x13b46228ba91a76 0x1f2c7668423086a 0x70e0a8814f112e)) (q (w 0x6a420384650455 0x132c16c84c5026e 0x5c002851905f6 0x1c1c35c814f014a) (w 0x239c37a865b120e 0x15920fbcde10d42 0xa5420241fb85ea 0x1b8c70b84630682)))))) (q (q (q (q (q (w 0x13143f585c5080e 0x132c1df810d0216 0x8ac2428d8710fe 0x53c0fb817d03f6) (w 0x1bd448387070d72 0xd400685af11ce 0x3401a81590386 0x11f457d87bc82fb)) (q (w 0x132c3e38b3507ea 0x10a409b8ecd0f6e 0x42c17d82d883ef 0x8ac242887f0352) (w 0x241c35c815103ee 0x378435088e70cb6 0xd40ac814f0386 0x6ea0fbc17d001a))) (q (q (w 0x24640f1838100ae 0x214c4b881190226 0x143c88429026e 0x100c23e86331d9e) (w 0x1f3444888830c96 0x5440e1817d03ee 0x53c01a800d02b2 0x214c09780a480af)) (q (w 0x192c23e80e08233 0x566139822a81c3 0x2fbc03b88d510dd 0x5f65c3860d1576) (w 0x6940ddc34d1009 0x5f6216817d14a2 0xcec69d80f10071 0x31145d481e306ca)))) (q (q (q (w 0x132c37287cb06d2 0x185c1f48a8b038a 0x21343c787af06ce 0x3fc0828079010e) (w 0x209c3d084590032 0x203c0be822b0d02 0xfa20bec43510d6 0x209c03c842d0376)) (q (w 0x1ebc18a87cb08b6 0x434115886b0dfe 0x225c0be88290d02 0xa6c14b8688834b) (w 0xcea0ddcde30112 0x3dc02e834d11b2 0x17473384a680bb 0x69444781bb109a))) (q (q (w 0x1f2c3d7822b08b6 0x1a84086810900f2 0x1a0441383150dfe 0x21ac0be88291bc2) (w 0x344078881112e 0xe3a02ec057006a 0x2532084c39d0f42 0x165447f83e906f2)) (q (w 0x2920d2c07902fb 0x6b403c81a50762 0xed408488e70cb6 0x1ec1c94109801a) (w 0x174084809880f7 0xaa453d409980ae 0xcec20385f90bb2 0xfa419e835108c6))))) (q (q (q (q (w 0x8c411584851562 0x69605288e70dea 0x196c0d680790461 0x334c1ba41bb91ce) (w 0x6940dd8b710552 0x6b403c80a50016 0x42404c88e70cb6 0x15c006803500ba)) (q (w 0x17408480628133 0x1e9204cc0570132 0xa7c40a41098462 0xdc5c180c11cbe) (w 0x361c03d8e3103c6 0x4241158275020a 0x68c05281c50f9a 0x209c00c80791026))) (q (q (w 0x241c38386b910da 0x1a0407b88e70cb6 0x220c07087a48213 0x15c02e81091122) (w 0x56404c800d006a 0x220c01a81091122 0x15c02e800d0132 0x1c401f833a81c3)) (q (w 0x32b40f180bf0182 0x1f3403d87b10f22 0x40c07e82890456 0x20ac6f1821f062a) (w 0x1ae432d80f701c2 0x239c34080790032 0x204c4368827120e 0x15c01a805d0132)))) (q (q (q (w 0x1524597894c80bb 0x378a03dc429141a 0x41425a82fb192a 0x1fc40d6807b0456) (w 0x1e8432d80f7109a 0xcda03dc8e70d02 0x1fdc02c84290292 0x3863a488888133)) (q (w 0xa1407087490185 0x383a03dc07b05ba 0x44c0028cc70c96 0x239c32d81ad1136) (w 0x1082002c1a300f6 0x6b40028db9158a 0x1603d88e70cb6 0x2464154803305d9))) (q (q (w 0xfa444587f719a6 0x24c4278059137a 0x196c07b81ad00f2 0x3400288e70d02) (w 0x1602e8057006a 0x20a408684f70455 0xfc421e81d280f7 0x68c7438b9d0112)) (q (w 0x19c441140c39b0e 0xbec17f80c3137a 0x1fac49b8d87077e 0x7ec115874f020a) (w 0x6403c86f50e0e 0x1ec473865b035a 0x1402b8681120e 0x16006803500ba))))))) (q (q (q (q (q (q (w 0xe0a02bc44f1b0d 0x1443586270126 0x17ac414405d806a 0x22a4259867880f7) (w 0xc7c06484468187 0x1abc35c895d061a 0x3860af86790cee 0x288423e8abb1db9)) (q (w 0x21ac25980770e12 0x3840d68079130a 0xb74435815f0186 0x1ec01a805d109a) (w 0x34002886b02be 0x8cc082843e80bb 0x378c3408add14f6 0xb7402e80778456))) (q (q (w 0xd4435815f00f6 0xbdc00b81ca80bb 0x1fe44838707014a 0x30e0af815b02ae) (w 0x6bc05280170ccd 0xb7422e823100f2 0x1fe4473865b0602 0x37140af815b02ae)) (q (w 0x300a061c1a30186 0x29ec146828b0192 0x30c16e8de30d02 0xd402e8005001a) (w 0x32402486668187 0x29ec56e83010fd6 0x1a040d6801905ea 0x30c473865b03d6)))) (q (q (q (w 0x982061c05d08ba 0x8ac02e815f0ff2 0x2cc00280350186 0x21202ec8e70cb6) (w 0x2161ef83b9009e 0x4643e584e71385 0x2ce0a78429026e 0xd0c0d4810b0109)) (q (w 0x239c370884d0266 0x1a9a061c881101e 0x7546a88b350782 0x26f426380790996) (w 0x12ac2b480c3074e 0x196c0ab815b029e 0xb5a061c80f11ce 0x8ac16e80c31cce))) (q (q (w 0x5440598de11bc6 0x121423240c38c4e 0xb62070c8e70dea 0x101c07081a90216) (w 0x8ac0a789a31386 0x239c32d89070d72 0x30c17d8de10d42 0x3431381510166)) (q (w 0x2ce002805d006a 0xb24119825d083d 0x1ae4383830b063e 0x1b1433c86770d5e) (w 0x2f02061c80f0356 0x5d4311833d06be 0x214c4ab8a0d08f6 0xb741ea80c301ee))))) (q (q (q (q (w 0x2132061c4290346 0x1a8a061c0c30132 0x8cc064c2fb0192 0x378c3408a7b15ba) (w 0x2cc03b82dd0186 0x1401a800d05ba 0x37c44c407780ba 0x26f40db80528167)) (q (w 0x2fac0678079109a 0x203c4408829021a 0x239c32d84ab0c4e 0x1403b84f70456) (w 0x3601a805d001a 0x101c24a836b08c5 0x132c0d484c503aa 0x1fac49b8d8710fe))) (q (q (w 0x53c0ad800d05ea 0x239c37a865b0e0e 0x1dc27b822b120e 0x1601a800500ba) (w 0x29ec56e80c90d01 0x8cc002807b0bd6 0x1601a80771bc6 0x1aea006c6730359)) (q (w 0x1a2c37240358966 0x8ac2428e1680a7 0x13b47668137080e 0x29dc05384b680bb) (w 0x73c0024077888a 0x25cc08b8142800b 0x3cc79f816d01ce 0x231468a8ec1037e)))) (q (q (q (w 0x3794527407b80b2 0x1292061c005014f 0x154462e8d611742 0x33e5d685b88193) (w 0x70206fc5ff0675 0x33bc6ae8849100e 0xfd46e28b4081c3 0xf12070c1a301c2)) (q (w 0xbf417c8655091e 0x1fc46b7879f04b6 0x14a430783f507f6 0x30c67785590c4e) (w 0x30c1ec80050ad2 0x211c12888fc81fb 0x68c1fa82911b8a 0x321c631895f01fa))) (q (q (w 0xf6400280c301c2 0x144c09f40e18186 0x239c32d8a8b0f7e 0x3f6115852919de) (w 0x1e82070c0c301c2 0x35ba081c3f51aba 0x1ef4381835d1942 0x40c3c285fd160a)) (q (w 0x11f42ac855719de 0x38406180050c36 0x4142068cee8207 0x40c115812b0216) (w 0x189406180e108fa 0x9241f140e1800a 0xbf417c88fd0d82 0xa443f88dc50f3e)))))) (q (q (q (q (q (w 0x68c1fa83fb07fe 0x30c23e8cef07b2 0x3f400280e1093e 0x24c5e340e18186) (w 0x365207ec3f51122 0x21244278e05024e 0x209207eccef01fa 0x3f2081cd5d1682)) (q (w 0x2212070c0c301c2 0x23042fe89810082 0x2fa2069c84901a6 0x6d406988c11936) (w 0x28a41aa40d382be 0x3f62f9869f0b02 0x2e9c3de8c451201 0x8ac54584cb09a6))) (q (q (w 0x33bc06983f501fa 0x2dda069c5f318a6 0x3f60d188911c1e 0xfd442780351b29) (w 0x3840698cef01fa 0x1e9201ac0050186 0xfb458740d382be 0x19745c48d2f055a)) (q (w 0x8bc6f1804b1bc2 0x21b41ce88650a36 0x1c7442087f90b5e 0xf2025c8630ed6) (w 0x199c481849f002e 0x55c07b837f0f46 0x1e84287828b02b6 0x21043fc82dd08ba)))) (q (q (q (w 0x241c6f182330e0e 0x35e23e80d6807b 0x1d6c01e822b033a 0x12c4208863120e) (w 0xd400289b313ce 0x13c45bf403d81a6 0x1e8c32d8a63118e 0x39407f88e70126)) (q (w 0x21042f983270456 0x165c2ad80d08097 0xfe2070c5bb0b7a 0xf4207ec15b02ae) (w 0x30544fb89210572 0xfdc3c180e10512 0xa2407041098126 0x4260848840821b))) (q (q (w 0x239c3d086e10109 0x3941a181050216 0x15a404981090456 0x21642087f910c6) (w 0x30da072c1290de1 0x494082c39b093e 0x1c443fc837f0f46 0x1a5c146828b0efa)) (q (w 0x210416e809304a2 0x214432804b10da 0x34c0028035007a 0x51c3ad80d6810b) (w 0x2141158343120e 0x210401e804b10da 0x1401a80d310c6 0xd46778269006b))))) (q (q (q (q (w 0x1042fe88c0806b 0x10638588c0807b 0x2e5a01ac0350769 0x17f2025c95b0936) (w 0x12c2638b970742 0x34e65582a2810b 0x1c1474883ad1735 0x35e03f8b9118c6)) (q (w 0x17f430d859b1a59 0xe8403983d28213 0x126c2fe85490b36 0xd45d089c50c4a) (w 0xfd406b4113800a 0x155c2ac81090a92 0x35e00280350226 0xcc403681e51951))) (q (q (w 0x152459080d30e0a 0x32bc4e283f500fe 0x155c2a486011542 0x35c01a80050346) (w 0x343e3406d8186 0x13b4084cccd01a7 0x44e40381a30996 0x18fc18981e50045)) (q (w 0x8e30080730b4e 0x3a42039c49b0c49 0x15244e283f50046 0x2a840368ba100e6) (w 0xd40d18caf01ae 0x131a011c0c3000a 0xeb44dd806d95e2 0xfd403f8b2110aa)))) (q (q (q (w 0x1ce01a80230186 0x68c26586230211 0x3b5c06940d7900e 0x34e40381a3199a) (w 0xe62084cb21032d 0xcc408440f981f2 0x142ab80d701a6 0xd406180230126)) (q (w 0x19dc22f40d387ea 0x3e4146828b16f6 0x4243d580450d2e 0xb744038eb51122) (w 0x240c1fa80930a52 0x14011807301a6 0x3412011c0c3006a 0xeb407b86870b3e))) (q (q (w 0x33342e084370742 0x68c03f880701aa 0x1411587a1029e 0x8c061803507ea) (w 0x13b41d18600808b 0x33342e085070946 0xfd40a7807f01aa 0xc3a039c7a10346)) (q (w 0x10dc1f6810b07c2 0xfd4069c8071122 0x1e84483870700e6 0x1401180450456) (w 0x30c4cd80c3006a 0x3445df8acc8047 0x5ea022c42905d6 0x141748429026a)))))))) (q (q (q (q (w 0x18441fa819680e7 0x10a4573804500e6 0xcea022c00505d2 0x21541128b4d0276) (w 0xeb44b288c1172e 0x1fdc551826d0742 0x2d9c69440739542 0x34603983250187)) (q (w 0xf3206ac16f103d 0x34403982dd07ea 0xd40118045000a 0x4dc5738e62808b) (w 0x132c76980c30852 0x1cc192884f15c6 0x34626586c08187 0x16045d0854306a9))) (q (q (w 0x3445d389dd1ade 0x2304629847d0522 0x13461d40d18be6 0x1c5436c82cb041e) (w 0x13642298255070e 0x3b6431683ff09ba 0x1aec356872b1272 0x213c7428d950d72)) (q (w 0x211c061884901a2 0x14a40118073008a 0xd425580050c1e 0x1165cc833a8047) (w 0x1ce59e84930bfa 0x1ffc3e1896d0019 0x126c5cc400d8346 0x34600285490187)))) (q (q (w 0x216c01086d10ccd 0xa2c13784c7070a 0x53c0ad8157051a 0x143c6f186e10d42) (w 0x3444738de10f42 0x34604982dd08ba 0x132c06bc6a71669 0x21ec10e899c81f3)) (q (w 0x3e426383850e9a 0xedc0ea83770d22 0x56c0ab810b051a 0x196c38e86a1029e) (w 0x1e842878de307da 0x8ac473876b1bc2 0xb74049878101a2 0x1a3))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,10256632915856673923083),(2,2031647),(3,1805962143481282566),(6,69518990471409916600115214),(8,1761313),(9,98967590600851),(10,118208171581585),(15,175657979733983239),(17,1040444775901429791),(20,15704342561),(23,1058472920454586482),(24,10201292833),(26,119860592115743),(28,6752269527285920596103),(29,136903090692231),(30,9335174026811630346354),(32,1139547609553879154),(33,40047740028862339638352271415559741473),(34,1121528812863652044),(37,1121528813870358743),(38,21072592907),(40,981871590655287351),(41,195169555800136),(42,1058472920454709362),(43,106394143082204136831901728),(44,14698537099),(45,26940182618141),(46,6937210548303231282570021730836559),(47,34156065492202155363885066),(48,127007485272150),(49,136355549462560),(50,130877804884376507174363154),(53,139104395567159),(54,9298240006267497693338),(55,616566985867926131068355354738),(57,616566986015756821276277719194),(58,13060808273374600577066),(59,63145347934453737979996568199287283738),(61,9335038903427162947617),(62,131952066846832),(63,131956093378672),(64,8671010164365583343730),(65,17594266632209),(66,75264524660127114853015706),(76,986406529787158642),(80,8670960626971927199878),(81,118211392823431),(82,126456119214201),(83,136905372786720),(86,109417121714023514619338835),(88,15054083463945273401366),(89,4442382558280656124883383011762198),(90,8080070268882895757334),(91,986407080079646867),(92,10200817688),(93,930967483828798393596557033548),(97,136905372655817),(100,1139547611097522321),(103,1121528813870317682),(104,626470506145522863342136590367),(105,7140032174804869460294843471487003),(106,986401031759044747),(107,1837519231341133856),(108,1139543211708235809),(109,136355214319647),(110,7637668203529170501777),(111,1139547611365736648),(112,9187564045424599105650),(113,1072104134504741744457835356178),(114,8486470661088258187378),(116,76473745654662473360932978),(117,886458763679773548575596142614),(118,569518312129322200471960215577),(121,113811735502881),(122,65287861012938631364616327),(124,1837590149841125408),(126,3800263490556664209435),(128,34760417577414994063319050),(129,8855419040162628108319),(130,75264524637600318206714006),(134,9187564045424598597681),(137,626470203582026527322254073870),(142,824242854582894622),(145,11437229047321477734422),(150,968374535332282392),(152,1121513419297931378),(157,136903896244338),(158,616559730283776518244101374091),(159,34760380859587575962779680),(160,569518312424578215683681878046),(163,309519467528014383525246058528),(169,856725237389638850569405431838),(174,1918682078741312790534),(179,470969905621178990970224874893613757292559),(180,284757342122511353501500833823),(186,86871888846983),(187,1630371791766306861),(188,1040418382992457758),(190,76473708761182573487054990),(192,703177750891688272809607536666),(193,6715331001493094449206),(194,1139547608681250930),(195,12214255649),(196,1414266638140637234),(197,119309226369078),(198,1139547610493321415),(199,131953609588768),(200,113813211979915),(201,6973661979718022447240),(202,10670751777),(203,1080984316354281584),(205,56828837564973454289419149433765093401),(207,113254932422687),(211,131956025327647),(213,1288047087694594070),(214,1288047087694594062),(215,1288047087694561294),(216,11585672271060798431258),(217,76473450461720745561964571),(220,136905372786854),(227,1823976541990764550),(228,517963988618002443),(229,1841990940500246534),(230,131951596798007),(232,9335174030106943537182),(234,1012721393541430119660534218762),(243,138549069316129),(244,9298140884737382940702),(246,166042362265635),(250,91819019944070),(252,98416089710726),(254,1819482839713120290),(256,95117554827398),(261,9335174030111171895410),(262,1139543210299138205),(263,194621209362531),(266,1139547611097399374),(269,120410953105522),(272,1751943688038268943),(276,126455112851590),(277,1753174),(278,7718395959),(279,196819494387753),(280,8486470661638013960313),(282,33853797224871843798065186),(283,504460888599330892),(284,2810231495170604398057571760087330314591019122),(286,9187559539076192723097),(287,113260301787169),(288,66496823753066854348906636),(289,5866771763054372855950),(290,8892371075658583056529),(299,11544125578),(300,11142887349704456388622),(306,15680218877804174196748),(309,222656742391880),(310,129206173728936),(311,20267163662),(312,9335174030109896728654),(315,76170370127768646083420190),(316,138554573168781),(319,963883583713894534),(320,1360214094952054891),(332,131951999451169),(336,136355549880457),(339,4442300837012457113568676594728993),(346,36272091640008663909163026),(347,968390482211733654),(350,100617327632498),(351,100067639189650),(353,98968060182643),(354,1080984316354281504),(358,100065222451254),(361,34231312599528915859304573726594875424),(362,1035947771666677792),(364,792372909593796095374883143686),(369,581898014790267693147250950176),(371,62125225803802),(391,123323420671517854823710752),(395,34458297014635613919461382),(400,75264524660127114853007474),(401,8891893660009596911648),(403,76473745654661374050680946),(406,1711504755987808345),(413,14228750536),(415,1950121314438430752),(419,1139547610694467698),(427,114860940492682695988174880),(429,1135039063264829610),(433,1837535174393954376),(435,1751918947952836614),(439,891425031574052344718489354278),(442,131957099675680),(443,1769933346462318598),(447,871547569503554414712920997913),(453,4612104892778642022434),(456,1630361895557521419),(458,62675787005984),(459,626470506182425377938855084189),(462,1139543212648251598),(463,1053963823470993606),(468,986399382491603083),(469,581897712817436535779753025650),(473,8892109854235006476424),(474,1490975),(475,1612415116274950179),(481,91283050001858954801897520),(485,127007485534297),(487,131956025802784),(493,32340684325247073569202194),(495,1504245711217672206),(496,1841990941372801030),(498,69823399002434685054795890),(503,517972787932479526),(505,136904969724018),(510,1245217),(516,1396146124410241031),(522,1085466478256726161),(523,1121528813870301390),(525,8671010167668145250461),(531,117112149532786),(532,120410953375858),(535,120410684416114),(541,1035947225468428422),(545,1058472920723611805),(548,131951999811696),(552,120410818920562),(553,222659493994568),(554,75259875432023019672190998),(555,71032472508619935760752774),(556,262161),(560,68727597850701),(561,1540279456911474758),(563,1540279456911376406),(576,15839617196),(580,136350045495326),(581,136904701575369),(592,139103993299117),(593,136904701452441),(594,9187564043223227007144),(599,68727060914208),(600,15839617069),(602,1823976542863245327),(615,10604380190),(618,4612167953621134778447),(623,517963990832963606),(626,14351814606019314769930),(631,126454307012641),(635,120410953138290),(636,9187464955233519714418),(638,8389558363),(639,172627016982570),(640,8043496572600890507354),(642,124829228345221518832894039),(643,579422134970316159343226077299),(645,12322888959833657655327),(646,30239254331398),(647,43432857034774),(650,8389492769),(652,193520221224992),(654,194620672491619),(655,194621209395299),(658,132506923409588),(661,1139547061341741171),(662,119311441690777),(664,11207573546),(671,8855256894083166822423),(676,139103053766856),(679,14362787926),(686,75264524651106169085329486),(687,69521130730605173787492486),(690,986406528108871734),(691,136903627808882),(707,75264524660099074420359198),(709,990912326558498963),(711,277331515939561726010775109666),(712,9335174029561348718773),(722,1121528812594897041),(725,968386083359498375),(726,1135039063399170220),(735,14094319730),(736,8080637785666051260531),(738,1751918948825391110),(742,47834259308566),(745,9187514494833447780466),(747,16376021106),(749,94902706179777974298034182),(756,9335174027361318961352),(759,224306613780509),(760,503638508511097502809358106138729496510498),(761,139104933027954),(762,136905641074802),(763,1139547609016713330),(764,139104664330354),(766,136903762043084),(768,76473745650166570851860680),(770,517973337956999210),(771,9335169526508390031475),(773,1135044010865754227),(777,9335174018015335997554),(778,990912328840241299),(782,75264635318065312367788238),(783,716158662482206859),(785,121510733349021),(788,940872212183331217602410586146),(797,1117012564825276443),(801,8597218685024632193230),(802,136355549659191),(803,1824007879146037254),(806,62128514154525),(807,1747425245675192354),(809,15975128092202537992206),(810,1842000837849972770),(813,3514655),(814,3547451),(817,3318031),(818,3186967),(821,3318039),(822,3186971),(823,3318043),(826,3514653),(827,3383583),(831,136905573982361),(833,1769943243812044834),(834,131951998795806),(835,136903761952921),(837,3187043),(838,120960977133715),(843,26391097901070),(845,136349911810081),(846,1080990366620844071),(848,3547439),(850,16711065689),(851,224306345467980),(852,3547447),(853,927821796849270862),(854,3383611),(855,3416379),(858,1139547609352470709),(859,76171182126799605006909472),(867,129207382008015),(872,13299659908426249258868742),(873,3318099),(877,711649014735487006),(879,3481935),(880,3514703),(882,213311497658440),(885,1035908187906162790),(886,1121523315238363340),(890,3514711),(891,129206509101195),(892,3416411),(893,3514715),(898,1080944184179867760),(902,3514721),(903,5866771764703640297614),(905,1116972981198831736),(908,29922832695026112912244742),(909,136904768684149),(910,3449191),(911,3481959),(912,86871082532894),(916,8276109519629990815796426610901030),(919,3481963),(923,517972787932512298),(924,1053922586415644778),(929,16711876725),(931,3449203),(932,876570),(934,463918595677175822),(938,1080963973845483571),(939,1058472916629209118),(949,420),(950,424),(952,8634067138824910782578),(956,136905372786870),(958,15975393807879759020064),(960,16980517099),(963,126453501706273),(966,8892321555856307388570),(971,1085497818096500936),(976,43432857034778),(982,1058466323519627468),(992,234210822807764998),(996,65289410557456870878118033),(1006,136355549462640),(1010,8043465012764586795031),(1014,819735405792378934),(1015,1098998170208862322),(1019,120408805367922),(1021,981864992377716826),(1022,972895727683526770),(1024,132505983885488),(1028,1040449725651321031),(1032,1035948325181448397),(1035,4575283464424284102690),(1043,50029926801422),(1046,138548129792033),(1050,3691200518),(1055,1630362445917413455),(1065,986406526230118514),(1066,9298240006262598221958),(1070,75264266383184937822576844),(1083,9150666051473898553478),(1091,911200040096166688525549699102),(1094,75263639076759851607670918),(1106,115460935925874),(1111,76472712258655138790621324),(1115,13893189647),(1118,136350046289950),(1120,139104932790386),(1122,10604380193),(1123,1139547608613855346),(1128,1058466873409265803),(1129,9335174030111171772494),(1132,129206509478030),(1133,3547423),(1134,118211392708743),(1135,1360143716006101034),(1139,428),(1142,113812742332561),(1144,1049465171377447046),(1145,1288079523354763278),(1146,9187564045973415370897),(1147,138554572242993),(1148,166033436835854),(1149,139104596893867),(1151,139104396075240),(1155,413),(1156,1121528812595151024),(1161,1085495068377948360),(1163,63779392602162),(1164,1134987379708313724),(1170,9187564045424532250829),(1173,21073649690),(1175,56628540211214),(1177,1117025214175707245),(1179,1117010367546597430),(1180,3416445),(1182,9335174019114646208626),(1183,9298280541963685626060),(1184,139104932479090),(1187,9335174030107010637969),(1188,139104395829424),(1193,8633787858466026315806),(1194,127008090284239),(1195,8486470663288824971398),(1196,1135026963468754974),(1197,1121528813870358728),(1200,17594266599438),(1202,127008157302898),(1203,972895731307700371),(1217,132502963200105),(1220,1035947773277192231),(1228,9298275992726473170974),(1229,131955220398112),(1230,166033436753934),(1235,1121528813870030962),(1236,16644243511),(1241,416),(1242,136905372827849),(1243,1612345298024710199),(1245,15771852939),(1246,129207314800782),(1248,1121530463405916274),(1249,1135043459768008818),(1254,127006882054278),(1255,119856968712225),(1263,139104060407989),(1265,1135043460169924701),(1267,3416427),(1271,409642),(1273,119856431841313),(1276,138553096110173),(1278,1121511768218574962),(1281,1058466323049865370),(1284,21475098641),(1285,9335169523761758765171),(1287,127007485845639),(1288,1058466323318284403),(1292,16174129201),(1293,120410617782426),(1295,16711876713),(1296,1585335794418778144),(1298,15772237962),(1301,119857371365409),(1307,745503),(1311,68725584314442),(1319,136905372786864),(1322,827016490278240978391219650574),(1327,68725584363552),(1331,139103993192653),(1332,1139531115805270173),(1339,128653464518689),(1340,50029926801430),(1341,409626),(1342,876594),(1343,68725382578205),(1345,579422437386274564424498511987),(1346,8892398124191428870176),(1347,3221569574),(1352,13893189767),(1353,8486475169637500305608),(1354,1035945575932575944),(1359,136904701575337),(1360,136904701305001),(1361,136901480063090),(1368,1058472370632253645),(1369,75264229273503114548084790),(1371,463919145969901590),(1374,136905573965977),(1377,1062978719307120844),(1378,925728),(1380,716156463526002742),(1384,12618090910408166268998),(1385,13892698187),(1386,9187519000082476769395),(1389,36574212144214308915871762),(1390,344090),(1392,343),(1400,1135039063265091786),(1401,9187460451637516640371),(1402,14564368498),(1413,393245),(1415,307042983687456028022492430370),(1416,1135043457620263026),(1418,1139547610761625714),(1419,132506655056073),(1420,136355146809450),(1425,517964540790104090),(1426,139104932921458),(1432,6107168799),(1434,6174736416),(1435,1058466873409249419),(1438,132506923524301),(1440,7717969946),(1442,113812943659143),(1444,1062978718233239690),(1445,8670956121169920614514),(1451,63475173277808086433841299),(1455,1049459124130234482),(1460,1666466566462398514),(1461,120960977158219),(1463,4612231017210393067552),(1464,981902378457514098),(1468,1139547611097555175),(1470,127558852460712),(1474,12618090908207934595091),(1475,132506923425997),(1476,21073059890),(1478,129206375235739),(1479,136904701501641),(1481,1044962121707339982),(1483,136905372786904),(1484,136905372664009),(1490,1612416766616059942),(1491,1139547609687761010),(1492,1139543211641249949),(1493,1139539913106366621),(1495,7969754636150751019153),(1499,9335169526510470668403),(1503,130306826453197),(1508,129206509478086),(1509,9335174026808475754610),(1512,129206173646957),(1513,1035947225669820618),(1519,139104932790485),(1524,139104932741234),(1529,15772377295),(1530,15772278923),(1533,1058472920723677391),(1534,1711436585998639196),(1539,56628540162062),(1540,9335038907277064642675),(1548,136903493566578),(1549,1135039612953886923),(1555,136354006221005),(1566,75264524651112766155096154),(1570,1139531664151781490),(1571,1121525513388884082),(1578,113812943519879),(1579,76171182131342791616856236),(1582,136905372786861),(1584,9335137988668561154249),(1585,139104932790453),(1587,1139540460714762354),(1590,9335174030110165246157),(1598,562999987106349088),(1600,16644489368),(1601,9150404803113427607606),(1602,9335110967616660021387),(1603,131955221250102),(1607,213308745850914),(1609,1639378441600868396),(1610,222104838873122),(1611,819754099772031030),(1615,120960977551507),(1617,47455983803686217311174796),(1624,11585672299654677758072),(1625,109412029908202684592807978),(1628,14563377184),(1630,226507784880219),(1631,58830449360938),(1632,7563957791726800871560),(1635,131956832059494),(1637,927828395126538267),(1639,132506923147434),(1642,202317723697256),(1643,129206509478026),(1645,1121528814138663081),(1648,810742502202261534),(1649,213862662881379),(1651,1040449175492542598),(1654,12765664862997775466522),(1660,70729761325728686972256298),(1665,109416420787265219813277726),(1666,16107307040),(1667,8634112154473641828406),(1668,7718395957),(1669,6494015110253986848910),(1671,1117024664486740134),(1674,10604478497),(1676,8892141388778314014750),(1687,199018853261410),(1688,136904768463029),(1689,75264635367604908268863694),(1693,1116991675178483832),(1696,129207314800775),(1704,8389492828),(1705,1711504762094985308),(1708,229255892361242),(1710,1080983764852793371),(1712,132506654679185),(1713,8486430102296889712670),(1727,128655074705451),(1730,1630433370859986986),(1731,1585333595462623264),(1732,1117019163639873575),(1734,846853145309220564801958363154),(1738,21475762208),(1739,1396163716931960851),(1753,11585068718336885735464),(1754,91284746525816695933976616),(1759,1058466873409659027),(1763,139104396075040),(1767,136905574195431),(1768,208915598835803),(1769,1139539912234213546),(1770,1085496717511073962),(1773,8117414156033902870561),(1775,132506654941360),(1776,432),(1777,393248),(1780,13208332681419566997559),(1785,139102986346675),(1790,8707854107422428995729),(1792,7302553858654636807923421443063846),(1795,61483163788713307506905517617576296482),(1797,1747562685366845474),(1798,116010692018355),(1800,136905372278929),(1803,12618036865563303231567),(1808,138554572914812),(1814,1441288232415395872),(1829,48362825760364177378099336),(1833,614091105273031192835504939157),(1835,9297978718315480530976),(1839,6678442016945168629896),(1843,136355146301483),(1849,6107250717),(1850,136349106503713),(1851,56630150881291),(1859,136353267761230),(1863,9187437903399454187670),(1864,1080962878159519856),(1865,7181099056),(1867,1360145918250639408),(1870,5903674260600472608903),(1874,12765664862997775466527),(1882,131957099724843),(1883,86447494243330724112629774),(1884,113260301500449),(1888,10604445729),(1904,139104396075180),(1905,1135026961186545691),(1912,138554169589803),(1920,127005875380393),(1926,126454441230369),(1928,11142887349698013937678),(1934,166033839439910),(1942,5792966772361025167496),(1943,129206508986507),(1951,711649014735487009)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2400002 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x42620e84971525 0x53c14488010f19 0x42419d87a11bc6 0xd401180050186) (w 0x49618788828233 0x1d32093c6a702d1 0x494265812996d6 0x56c0ea812b81ae)) (q (w 0x24c3d083ed029e 0x1c1c32d871d076e 0x8ac48388e70ed6 0x8c01a80d10232) (w 0x132c276800c81a3 0x1eac07d86d0801b 0x378c148828d0516 0x24c3d0850f04de))) (q (q (w 0x146f086a1047a 0x49a07dc02301a2 0x25840d6810b07c2 0x466473865b07da) (w 0x2240e583ed024d 0xd0c5c28119011e 0xedc66388e70dea 0x3ec115876b0e3a)) (q (w 0x3f2044c02301a2 0x211c53e899d055a 0x6b4145814f00e6 0x1a84473865b1bc6) (w 0x1ce00288451bc2 0x27bc56e82ad02b9 0x2360468de304fa 0x16f2039c7f100e6)))) (q (q (q (w 0x211c1238ccf0aba 0xb1c1568b890612 0x378c085828905b2 0x1a84473865b12c2) (w 0x2340028de10cba 0x1fc401a80730456 0x2244cd89070d72 0x44c26340738046)) (q (w 0x29540a780d3070a 0x241c38383f5035a 0x22647386e10cb6 0x286c097888d0c49) (w 0x236214885316be 0x10a42f986131a65 0x4bc44680b2811f 0x214c50d838501ee))) (q (q (w 0x2ce21481a30992 0x346214892b0b7d 0x53c0d686790d5e 0x2ce04980e50166) (w 0x1dc4074855b1649 0x26d2006c20b001a 0x132c311855b150a 0x3407c812881a7)) (q (w 0xf84095808907da 0x1c740a7810b076e 0x1e8428783ed0e0e 0x2cc11589070ed6) (w 0x1cc01180050126 0x394046400d806a 0xa2407088468113 0x1ae4186831f04a2))))) (q (q (q (q (w 0x23633c86770d5e 0x1c405e84150435 0x11ec15b8175004e 0x6b407b807912ae) (w 0x20c3bf808d0356 0x174c0d18089029e 0x1872041c42913fa 0x22621485f30c26)) (q (w 0x1aac2578b4b108d 0x53c6658853025e 0x226044884f01ca 0x365435c86ad01a1) (w 0x68c04188490112 0x7543944083800a 0x944127827d04f6 0x378c146828b0efa))) (q (q (w 0x1fc416e860f0b5e 0x1c74473865b1bc2 0x1cc041822b0ed6 0x8c0068845006a) (w 0x36006899b000a 0x341c1a18a1f0a5d 0x1dac38e88210316 0x3600683b48047)) (q (w 0xcea01ac5dd0cfd 0x1074404407397be 0x14b4041c47708f2 0x2362fa8abc8113) (w 0x2e5a059cc2712c9 0x2f65fd89250f5a 0xcea068c8f90051 0xc5a070c451167a)))) (q (q (q (w 0x156c3cb40e583e6 0x3e604685bd0b76 0x3ee04a83770cc1 0x11c06380198032) (w 0x2cd46c3806081fb 0x24da030c8e70e1a 0x42e59a847d019e 0x3c0b983ad0b81)) (q (w 0x10ac34684768227 0x43c07585cc8233 0x37a473b8d9701ca 0x1aa42b482190686) (w 0x3963b5871d1bc2 0xf5c1a1871500e9 0x12146c3814708a6 0x1d6473870d07e2))) (q (q (w 0x18c2075ca5f028d 0x14742e8412789c2 0x13841968a7e8253 0x2fa2095c9070eb6) (w 0x27e2097c9411c1a 0x1c3428c84cb0d8e 0x44115413391ce 0x30401388f0826b)) (q (w 0x4de2078454804f 0x28944e6827f075d 0x51e32381fc8287 0x18a0a4c0050911) (w 0x53c41a415185ba 0x1c3c38980171d3a 0x76437b809f0172 0x5440df8e750d36)))))) (q (q (q (q (q (w 0x55e322814905ea 0x71a0acc09f02f9 0x365c032415b821e 0x5a628f89b682bb) (w 0x21320b7c42f16ad 0x1c6406e80211c02 0x1340a780c701ee 0x147c1588b4105ca)) (q (w 0x1a2c341872506de 0xbc41778e0b0516 0x203c16e8de31c5a 0x1aa435089070d72) (w 0x1dac38e8de10cba 0x3ec00b871282eb 0x1e412786f70e1e 0x1944978a87109a))) (q (q (w 0x76c6cb87cb063a 0x5d409a8e7503ae 0x3784354865d1352 0xbd440788811b12) (w 0xb740a481570b5e 0x190a0bac0050ad2 0x5ee312862116d2 0x1ca0cec2dd0635)) (q (w 0x6a657981a58bfa 0x356400b816306cd 0x219c3828d971c16 0x2b14403807d0d3a) (w 0x299c0d4854f0dee 0x1a844d982dd17e6 0xd1c0ba8de10d52 0x6ae0ba82dd033a)))) (q (q (q (w 0xd9a0bdc49f02f5 0x153c6cb81ad821e 0x39dc17987ab02f6 0x21243aa82e51c16) (w 0x2b14403887d0d3a 0x378435486a105ba 0x6ac1a3876b0e8e 0xfa20bdc17505ba)) (q (w 0x16042da8543031a 0x237c03c82470af2 0x6ae5338291125e 0xac418482490be1) (w 0xbc417781ab0ffe 0x241c39d86270ad2 0x1d1c6f0865d0d42 0x6ae0ba860f0ed6))) (q (q (w 0x356418e80fd0ca5 0x68c0ed8d9705ca 0xa64403869d0eaa 0x1aa44d982dd0356) (w 0xf540bd81351bc2 0x76446380b881fb 0x440ba80fd1562 0x6b432740fd82f6)) (q (w 0xac46cb824905ca 0x1240f782f105de 0xa4410c892f11be 0x1ffc1588e068357) (w 0x5d430785690356 0x21220d5c1350c4e 0x6ac403869d02ba 0x197435486a105ba))))) (q (q (q (q (w 0x4d43b587471bc2 0x3ea07ec0fd02f6 0x1240d18d9703b6 0x237c75c87f10692) (w 0x8646f489b7125e 0x1c746f086a90d42 0xd1a024c1350ed6 0x3f60ba82dd01fa)) (q (w 0x14cc48b85430e35 0x11e423b833d080e 0x378435482e501ee 0x115a0aec76b0e3a) (w 0x2bc4050417b874e 0x1f8a0d5c3a71a82 0xb745f98ac50206 0x6b600686848207))) (q (q (w 0x127c0ae41038206 0x6d60a780dc82bb 0x34145a087ab01ee 0x2b1434e82f305ca) (w 0x378435482b105ba 0x49c2688164836f 0x19b42c780c71aa2 0x2d04145828d05de)) (q (w 0x382c17283ed1cee 0x21f434e88491bc6 0x6dc5628891100e 0x1a8435481030346) (w 0x241c6f082b10eb6 0x40e07e856905ba 0x3544123838517a1 0x25640dbc9ef147e)))) (q (q (q (w 0x28ac2078b4102be 0x57e15881e7026a 0x9e46a884cb1bb5 0x53c2bc835b0b02) (w 0x79c4f78b41048e 0x6ee08180fd0562 0x4d407b810701c5 0x1c5c209812881c7)) (q (w 0x41e32a864f06ce 0xbc41778219042e 0x9240a780e305ca 0x27bc5a0804d03de) (w 0x19743a381bb0562 0x4d46f0876b0d52 0xd9a081c5690206 0x4a66cb810f009a))) (q (q (w 0x3942a7811f09f1 0xbcc43e88490f56 0x40c16e8bf3158a 0x22420ddc175033a) (w 0xdc431441c1958a 0x13f452f84d10882 0x2b146f1880710ce 0x6ec483875b0382)) (q (w 0x48c03b41bb81fa 0x24bc123824f0032 0x25643e782911e3a 0x231405581cf0532) (w 0x28ac09a82191b2e 0x39475c8bf303ce 0x4d408180fd1e1a 0x1a84483875b0376))))))) (q (q (q (q (q (q (w 0x239c37d8de10d52 0x382c67180488033 0x86407287f1063a 0x2fcc6f086a10ad2) (w 0x331c08181bb026a 0x5c48c404997e6 0x365c127870f01f6 0x24bc04f80310f9a)) (q (w 0x19340ed821911be 0x224447b882d10da 0x1a8409a88131106 0xf540d18de10d52) (w 0x1a2c00e816880ef 0x7bc1278e0b01f6 0x365c18e88df125e 0x1aa435081350432))) (q (q (w 0x68c3b5871d1bc2 0x13f434387428157 0x1e1c431809f11b2 0x76c0ec80b90156) (w 0x1bdc03b83d50ad2 0x5d40dd810301fa 0x2aa024c0490032 0x1de09a856901ca)) (q (w 0x6402481db198e 0x234a00cc1bb0206 0x382a024c3d514ce 0x29e410c808709ca) (w 0x204c4418eb710da 0x179431440878fd2 0x256452f84fd06e2 0x5fc33684e502ca)))) (q (q (q (w 0x7bc172864f018e 0xbbc5a08051009a 0x27bc10c828b051a 0x2fcc04382d51bc6) (w 0x1a84483875b0562 0x378432e86a911b6 0x1460ba80190092 0x43c1b3824f0391)) (q (w 0x1ec40ae854f1b2e 0x8641728e0b05e6 0xb74409888310da 0xac46f086a90d42) (w 0x3ee0958164810f 0x1d6c268832d14bd 0x3ee07d80fd920e 0x193c172866d018e))) (q (q (w 0x2d0402681ef04f6 0x27bc145828d05de 0xac45f980871bc6 0x6402480510346) (w 0x5d46f0865d0d52 0x24242fa89c080a3 0x1445c38de30512 0x1460ba801905ba)) (q (w 0x188431286031879 0xd5a081c7a30d0e 0x1acc356870d0eb6 0x1a1c04680448247) (w 0x14040da8b40808b 0x6da0b4c9cf13e6 0x134409a840f0562 0x57c04386f702d2))))) (q (q (q (q (w 0x64028804917e6 0x1141fe416982ea 0x640288169170e 0x42419d405182ea) (w 0x17a2084c5fd1732 0x5a659e8595136a 0xc3a0bfc0fd0fb5 0xfb46cb810f0396)) (q (w 0x6ee1108e0a836f 0x220c10c874d1b2e 0xb920e1c84f1026 0x9ec64a8d9702b6) (w 0x378c17781ef049e 0x378435482b113de 0xb7459e81090a9e 0x42600c805102ea))) (q (q (w 0xb94063866f01f5 0x93c13d8b41192a 0x27bc6f182ef03de 0x378435482b1010e) (w 0x43c2a740878346 0x674084808682b7 0x21e00c878102ea 0x1f3c03282191b2d)) (q (w 0x19743548f0d1d72 0x1452084c1351bc2 0x27bc12385790b02 0x44c51283850386) (w 0x1aa435082b10212 0x73c09a80111bc2 0x21c00c80510f02 0x85c0a389888213)))) (q (q (q (w 0x38c17282f105de 0x7bc1248b41029e 0x4240af82b113de 0x21c6f086a905ba) (w 0x378a043c0190f02 0x5d40438019021a 0x3e607c879e8213 0xedc32a83ed0249)) (q (w 0xa2414580f901ca 0xbcc6f182f105de 0x1c7448387070032 0x21c0ba80510ed6) (w 0x371c16e81090a9e 0x2ac42240e58032 0xe842758dfc8157 0x143207cc0450b2e))) (q (q (w 0xbc4032800302c2 0x1e1c27780f910c6 0x2e40558077076e 0x19742b481d903b6) (w 0x4d43b5871d1bc2 0xb74043831b01ca 0xe028801902ea 0x36fa00cc1690739)) (q (w 0xc4467040518836 0x71c20985d080cb 0xb9434582170a3a 0x92407181fd0c9e) (w 0x29ec184804d029e 0xbbc354865d0e8e 0xac46f0876b05e2 0x54409a82f5101e)))))) (q (q (q (q (q (w 0x36c29485690912 0x375404440778006 0x21e00a811f0c76 0x31c043815b0f81) (w 0xbbc123827b05ca 0x27bc3c789a9051a 0x1f9c0d88a09063e 0x1ae4354865d05ea)) (q (w 0xb7415889071bc2 0x1de03b800301b6 0x41a043c10f0811 0xbbc02680898492) (w 0xbd440789ef05e2 0x1aa432e8747010e 0x4d42b48de10ed6 0x1dc00185290562))) (q (q (w 0x15404083e480ef 0x1e04031402f805e 0xafc588405585ba 0x154c2178b7d040e) (w 0x20622880e11386 0x1d6c241847f0c51 0x2ae4838a5f1bc6 0x21ac4f1880f112e)) (q (w 0x153c0a8808105ea 0x36c3ab8055005e 0x15616e800300ee 0xa8429d823b16f9) (w 0x21dc642843281c3 0x45408d80f1114a 0x76405c814b029a 0x1d5c05982f50d36)))) (q (q (q (w 0x15400881bf01b6 0xc03b878101c2 0xcd43f740b385ba 0x16042ee82391586) (w 0xc46a884fd0f96 0x225c43589e303ae 0x55c04082f51cea 0x6fc001807705ba)) (q (w 0xc605980550022 0x1bb202ac68718c5 0x122c039407794ce 0xc01885fd00e7) (w 0x1ce34380728167 0xe8431f88d11691 0x73206dc59b09d2 0x150c66a8e9100aa))) (q (q (w 0x241c39d82dd16fa 0x15645c98a9e81c3 0x12842c080e081c7 0x2df42ab85490bd2) (w 0xc416e8bf301c6 0x67406d80b30006 0x36e2cd81a48167 0x15dc56183c70941)) (q (w 0x2b5403b80db0902 0x15429f813680ef 0x150c66a8e9110ce 0x241c39d82dd16fa) (w 0x15640c6853880ab 0x1604158805481b7 0xc4240859b01b6 0x15616e854f0006))))) (q (q (q (q (w 0xf1c2ab80df11f5 0x12841368b7d0af2 0x15410482050b3a 0xc400182dd00ee) (w 0x32e463140558166 0x15203bc9df0996 0x156001803116f2 0x154059c5ad0901)) (q (w 0x4644dd81f481b7 0xcc02585fd010a 0x6e405e8539082e 0xc01880db0aa2) (w 0xe845c6806c8067 0xce02a8033167a 0xc41e780fd0381 0x7bc044404b80aa))) (q (q (w 0xbbc1788309009a 0x1aa432e8747010e 0xac409a8de10ed6 0x14a42b4804b009b) (w 0xce019804b8006 0xa042c687172d 0xce0198031014e 0x13629485690099)) (q (w 0x1fa019c0030066 0x1646a08201158a 0xc462e80330096 0x1f1a025c0330006) (w 0x341434280150256 0x12c7108ac5001a 0xb9203fc03100aa 0x1aa413d824f036e)))) (q (q (q (w 0x378c4f788070e0e 0x2b144cd89071bc2 0xac4710807f0a9e 0x3174025805505ba) (w 0x13401980030062 0x109c60c40338006 0xd1c0d581a68097 0x15a40bc82dd0062)) (q (w 0x5e400680030066 0x13600180330ad2 0x201c43384d10155 0xbc2a781c1158a) (w 0xc01883470356 0x156026803305ba 0xa341778655061d 0x2b146f188070516))) (q (q (w 0x1c1c4cd81c107da 0x154017854f120e 0xc40198347009a 0xcea017c2dd0006) (w 0x12e007804b19ae 0x10cc10483350165 0x12c4528b71057e 0x1361a381ab171e)) (q (w 0x1561d6817300d9 0x155c5be82050165 0x15451283a10676 0x315a02ac34708a2) (w 0x10cc15f83350412 0x50a036c8a516e2 0x3e036800b001e 0x13400780550635)))))))) (q (q (q (q (q (q (q (w 0xc41a3802f0022 0x3e01982dd0006 0xfcc2928965019d 0xc0188033001e) (w 0x3e00289988007 0x378432e82f50311 0xdd2017c2b10006 0xc61588a7d0006)) (q (w 0xce60485490c01 0xa2026c1ef03d9 0xc60188003045a 0x250409782d10b21) (w 0x156018800305ba 0x94478e82df1711 0xa46f086a10cba 0xb743ee800302a2))) (q (q (w 0x1fe24f895480db 0x189202ac05500d9 0x3742a186b7027a 0x1f8c424853300fa) (w 0x12d41108017003a 0xabc0a7804706ce 0xa243d58c9500f2 0x27bc56e8e0b1a0a)) (q (w 0x378c17984ff180e 0x2b1443e8eb50d3a 0x1a8432e871d009a 0x15416e8de10ed6) (w 0x3632026c00300da 0x1fc00e854f01fa 0x198c3698849012a 0x323c1ed8221008e)))) (q (q (q (w 0xb7c1708287192a 0x1a843d582ab055e 0xbcc4f787490dea 0x201c16e88e71bc2) (w 0x221475a8e93051e 0xc40268ac51122 0x76001806d00aa 0xc014831d1d25)) (q (w 0x23b200ec01d0063 0xe5a013c5bd004e 0x27c013404d89da 0x156110899c804f) (w 0x213473b80910bb5 0x220400a81df004e 0x1e3c146828b0512 0x9c743406d851e))) (q (q (w 0xabc27b822100fb 0x29f4705886b03c2 0x1b43e58e731352 0xa3c4ce822d0f1e) (w 0xb741e18d890512 0x399c4078889033a 0xbd46f0865d0d42 0x38b203fc01d0006)) (q (w 0x1346228d3b1ac2 0x152043c9070d72 0x29f464782af05be 0xbbc6f086a11bc6) (w 0xbc043884d00ab 0x203c444806b05ba 0x1fc00e800305ea 0x1d240d9886a810f))))) (q (q (q (q (w 0x2c2c7398289005e 0x399c03f80870f96 0x7400182f51112 0x29f415485d680ff) (w 0x3624036899c810f 0x197435082dd0786 0xc733801d1bc2 0x35846228d3a80db)) (q (w 0x17e4043404d809a 0x2266ef89490676 0x22bc2c0806704c9 0x31141888c670bb6) (w 0x1e400d808b0426 0xa7c47c8a871a76 0x13442680890512 0x76405c806d045a))) (q (q (w 0xbd47338e750d36 0x37843b686a10cba 0xc16e807f0052 0x6e0ce801d00d6) (w 0x37cc0c286b51279 0xa64a0812f05a2 0x136125828b11bd 0x21ea033c08f064d)) (q (w 0x4a42a7406b94fa 0x200c3d48e0b02ba 0xb7410c822d05ca 0x378432e86a90d42) (w 0xac403582f30562 0xa400d800300d7 0xb743bc801b05ba 0xba00dc01b003a)))) (q (q (q (w 0x306a035c00300d6 0xfa41f3833d174a 0x18b401a8a9480db 0xcbc2dd85810792) (w 0xbd444b4035808a 0x78403e407f8036 0x203c3d7828900aa 0xbd41798de31c5a)) (q (w 0x674035801d09ee 0xc48386b91632 0x2ac2a7407d85ba 0x32c44f1886b002a) (w 0x1fc17a8e2d101e 0x241c35c82dd00fa 0xc00d8de10cba 0x6ec427407d833a))) (q (q (w 0x13dc2a7806d1b2e 0x1c74354806b05ba 0x864409801d0ed6 0x301c03c8de10d42) (w 0xc00d8ef11106 0x8843988c9280db 0x153c4278d97107e 0x1f340ef8015004e)) (q (w 0x1e44036886d1ce6 0x1346038289051e 0x3bc44418e970432 0x16bc16e888b1026) (w 0x279c6f086a90d42 0x674001801b1366 0x204449f404d803a 0x6dc05880d680db)))))) (q (q (q (q (q (w 0x195410c83ed1cee 0x1c1c401887b108e 0x239c37a8de10d52 0xbbc6f1828d0516) (w 0x2c4317407f920e 0xb8432a85d70bba 0x1fc53e81f10552 0x13dc09d854f00da)) (q (w 0x7447386f505ba 0xa2c3ad806b00fa 0x1341778de3051a 0x6e001801b120e) (w 0x3ea01ac0350f51 0x323c4ce866d008e 0x29f40f882af05be 0x378435080350e92))) (q (q (w 0x378c14482f30eb6 0x219201ac90705de 0x3f4420404781fa 0x11c53e81f100aa) (w 0x1f4026801b006a 0x68c001806b003a 0x1b200dc031033a 0xe1465f40358276)) (q (w 0x1a2c04f820f07ce 0x38b402a8c8f1d0e 0xbd44078de309fe 0x6c2948251005e) (w 0x1ae458c8de10cba 0x52416e8003120e 0xb743bc40038062 0xe001801b003a)))) (q (q (q (w 0x1f9200dc1e90fc5 0xcea00ec1af11e6 0xbe06185fd12ce 0x292018c4270261) (w 0x61c031404d81e6 0x1434240558006 0x1f9a031c0550632 0x18c026c005009a)) (q (w 0x15602a831900aa 0x361c02b817d12b1 0x1c343f382310456 0x15400187d311ce) (w 0x2743904057800a 0x1f4c3f380a500ae 0x15c202bc0050006 0x18e54883851266))) (q (q (w 0x2944d989e718aa 0xc3e987e700aa 0x1402b87e104a2 0x1e404e825880d7) (w 0x1a84052805700d6 0xc3e987e71bc2 0x7746404057800a 0x1ae0018183037a)) (q (w 0x134c0aa81810a31 0x239c38686751616 0x297c0be882a80db 0x1b43dc806b1906) (w 0x26f440e87eb00aa 0x1e6a035c00300ae 0xc043a48e2d036a 0x241c35c80031052))))) (q (q (q (q (w 0x119c08f854e80fb 0xfa4180833d0f36 0x239c37a88291906 0x1ac411807d01ee) (w 0x38b2035c00300ae 0x241c35c806b013e 0xa24013406b80ae 0x1f600a81df1bc6)) (q (w 0x56403e89370265 0x241c35c8e2d11ba 0x35fc031882280fb 0x1ac4f38b4500fa) (w 0x15c02a80031366 0x61a02ac0570632 0x1360018055009a 0x13402bc0030329))) (q (q (w 0x1e043f1404d80aa 0x256202ac005158a 0xf2c3f48b6f05c6 0x1f9c026875700aa) (w 0xd641404055800a 0xd3c056846280c7 0x4fc14087db067a 0x239c37a852907aa)) (q (w 0x26cc4f38de10d42 0x8d46f1406b8fc2 0x177417d861906e6 0x1f3c294806b010e) (w 0x1f8448387510b5e 0x2c4000816480d7 0x33432a866b0cde 0x1d24145828d192a)))) (q (q (q (w 0x27bc5108a7f05f6 0x1ac3f48de30602 0x1c3435080630456 0x239c6f080610dea) (w 0x1a143f082510f9e 0x1341e5800300aa 0x1a000c0050fce 0x1e43348283049e)) (q (w 0xcf401083e90222 0x1443ed84df15a2 0xf2c79786db018a 0x345407988c50272) (w 0x4d43e787e71d82 0x1bd4148804d0eae 0x46f086a111ce 0x8600280030fa6))) (q (q (w 0x256400785051979 0xf2c3ed852b0fd2 0x4d43f38d150886 0x1f8c02687570002) (w 0x342a010c0050042 0x3b044628d0f1e02 0x3c7403c8211037e 0x378435082510fc6)) (q (w 0x1343f182911e22 0x843f08de10d42 0x1400187d30002 0x2b4419e828080a3) (w 0x2246228d1880ab 0x36403d87db00aa 0x1a8447386f5026a 0x231468a87e11bc2))))))) (q (q (q (q (q (q (w 0x10c02a87da80c7 0x1a8447386f5026a 0x1f4c01087e11bc2 0xf2c02880010006) (w 0x10e00287e7009a 0x16436d811d02dd 0xb2c2c48ada80d7 0x1f6c4ac84fd1aa2)) (q (w 0x53c066804300d6 0x1fa44f787490552 0x345407983cb00c6 0x9443f3804d1d82) (w 0x1f4c00080210fc2 0x602880050006 0x2010c003031d 0x14601080438632))) (q (q (w 0x297c031c7811055 0x1341e58bf3103a 0x10c02880031052 0x327c6c28a0a8087) (w 0x20ac02c87ed0c2a 0x4fc5078323103a 0x8ac41284cb13ce 0x255456280611366)) (q (w 0x429483d50316 0xc414804d0796 0x10bc0b884c480a3 0x2ea035c0590fda) (w 0x207426680870bba 0x1d441df8a0f00d6 0x2b1403089070996 0x20a41e580010a52)))) (q (q (q (w 0x208c02680510006 0xc6402180031afe 0xc00081950002 0x1a1475283ce8003) (w 0x26cc51286f9070a 0x299c0d4822b17ea 0x69a021cbf30002 0x2fcc021801b17e6)) (q (w 0x5ec01e80408037 0x2c9459a837d0996 0x2b1422488c108fa 0x418d801b0076) (w 0x15f412382e6807b 0x53c0b684fb177e 0xaf421780311406 0xe9c050819710aa))) (q (q (w 0xc6000803b00b2 0x6c01881a70d09 0xcea00dc03d0636 0x3a3c01f855f1792) (w 0x3cfc08b8f2d01ce 0x440df803b1e5e 0xc676088c51a2a 0x374c0c88bab04ad)) (q (w 0xf6000807309e2 0x17a021c1cf0035 0x2c8c2f283bd02c6 0x256427e8a3f1aa2) (w 0xf40f380430fc6 0x4d42b483d5081e 0xc44628d151d82 0x2fcc51580010636))))) (q (q (q (q (w 0xeac79f403d8036 0xf45508b8f0096 0xc6c01d803117e6 0x6e00d80110002) (w 0xc6c000803b0589 0x3574186403d80b2 0x26cc3578ac51d6a 0xf6342803d0036)) (q (w 0x10e15e842f0bed 0x16402181f90bad 0xf2021c5f30076 0x10c020404b839e) (w 0x3b0402c82a68083 0x3c345698736809b 0x3c4403c87e104a2 0x6c01e8de10d42))) (q (q (w 0x14602587e30522 0xcc28b80551455 0x2e3c29d8543110e 0x1bd4350821100a2) (w 0x239c6f08a870e76 0x4d40088001120e 0x9443f18291007a 0xce025801b0fc2)) (q (w 0x1f8c008804104ed 0xec68a804d0fc2 0xf4000831b0066 0x246200dc04b0036) (w 0x3cbc46c822b005e 0x1be43c8807902ce 0x29e44d98459104e 0xf544098ee310da)))) (q (q (q (w 0x2fcc2b4831b0076 0xce000801b0092 0xbc08185e70335 0x166419d86310c5a) (w 0x1fec2ad85810b2e 0x1e0c79785bd0b76 0xa3c145828d0ff2 0x2cc449c86f50512)) (q (w 0xec4d988e71bc6 0xcc000801b0636 0x3fc05a402f97e6 0x17f4343822b0f52) (w 0x11f459a84cb18da 0x3fc39b87a68067 0x8ac5e980b5070a 0x132c63685fd0d0e))) (q (q (w 0x6c138847d166a 0xcc12883d50002 0x400d8271005e 0x31b442e403387aa) (w 0x9c423e8b350996 0xbc1ea80010036 0x162c17640338066 0x8a4069816d0d1a)) (q (w 0x1e2402d8e110f8a 0x222c39c84591bc6 0x16400d831b0076 0x2864302403d8002) (w 0x94437580419bc6 0x13612880408097 0x1d2425a801f0b89 0x378c64a83db191e)))))) (q (q (q (q (q (w 0x31402687ff1a12 0xec01e82510096 0xbc000801b0636 0x222a00fc0590066) (w 0x10416a403d808e 0x7c00d803d04a2 0x7e0008033005e 0x6c00f80a70001)) (q (w 0x4024801a803f 0x10ec1cf80e8805f 0x31840178be915ea 0xec1ea82710086) (w 0xbe00d80010636 0x159c13e801d0455 0xa2c484877d008a 0x378432d8de30512))) (q (q (w 0x400d800311ce 0x7c00d8b8717e6 0xce04c8034803b 0x378401e8251067d) (w 0xbc00e80330006 0x418d801b003e 0x76000801b014e 0xa2460d88b70d2d)) (q (w 0x1fa200fc551149e 0x6c3c08bf302fe 0x6a01ac01d0002 0x1f8412887df0082) (w 0x5fa01ec01d006a 0xf401787e90066 0x400d831b006a 0x6c00080a7003a)))) (q (q (q (w 0xe144da8a94803b 0xbe30287370b02 0x6442d280131e7d 0xbc022808d1546) (w 0x3c340188a7704a2 0x384476080110076 0x34c40d04013918a 0x21425282db00e2)) (q (w 0x128c5cb8dcf1226 0x3844009855118ba 0xc6c7608d15118a 0x740df80010036) (w 0x4c18c80208027 0x7602480008037 0x16040ef81270f71 0xa3c3bd85bb004e))) (q (q (w 0x241c6f1875b0512 0x9e07e881c8043 0x20ac001800117e6 0xa200ec003003a) (w 0x41ea82150316 0x16401340298006 0x2dc013402f9056 0x48c6d940278316)) (q (w 0x31f426882330516 0x1ff42b2847d103a 0x28c01787ed004e 0x7c01040279056) (w 0x35fc014882b004e 0x6c0098003003a 0x65400983190002 0x6b4000c0030026))))) (q (q (q (q (w 0x40018c868027 0x8fa009c0130632 0x101c2df401b8002 0xd0c17680f70b9a) (w 0xa6400d8012803b 0x397c161401b8026 0x894090803705da 0xc0c381bf0016)) (q (w 0x4c02b801a803f 0xbec1c58bfc8027 0x16ac729401b9bc6 0x33840168baf0072) (w 0x346466083b30182 0x29401b81211cbe 0x143e987e70026 0x2e4c0a640218006))) (q (q (w 0x3bc2a98b17007e 0x43038ce1041a 0x4c00187d3048a 0xc4c0324027800a) (w 0xfc400d87e9004e 0x1f3c3f389070eb6 0x8412280010fae 0x4c00180050fa6)) (q (w 0x9440018394804f 0x14010802702f2 0x22f2010c005117a 0x133c002802103c6) (w 0xfb41b14021800a 0x19541f885ef166a 0x378c17d82ff0516 0x143eb87cf0fce)))) (q (q (q (w 0x1401087b30002 0x9e32a85ee8043 0x22c3a6804f15b9 0x4443348007049e) (w 0x2adc37a8e170196 0x5c09a800311ce 0x1f4c3f380a5090a 0x43eb87cf0006)) (q (w 0x143ef8021026a 0x1e0108ec10272 0x29dc128853119cd 0x12c200bc0110002) (w 0x1184316858f0b02 0x15a429581e7001e 0xbec17f801f002e 0x1f3c3f385af063a))) (q (q (w 0x231468a89070eb6 0x71a007c013000a 0x22c0488693019a 0x23e46da8a7d0e92) (w 0x5e4128831d05fe 0x1f3c3f38003001e 0x1f5c6f086a10a52 0x1c0108001000a)) (q (w 0x32002c0211d82 0xb2458740078002 0x8bc2b9838914fa 0x1f844a98d0304a2) (w 0x189c0e8878104b6 0x1f5c3e780130b5e 0x1c7c4d989e70fbe 0x412006c0010eda))))))))) (q (q (q (q (q (q (w 0xdfa007c795025a 0x19a00bcde30516 0x1c3400b87e9001a 0x1f5c3e788e705fa) (w 0xc3e9800f0002 0x3e0098005000e 0xcec59b811d1d1d 0x1a1c6a98b990996)) (q (w 0xe44080401f9422 0x342453e83ef0043 0x78c00f87e112a6 0xdfc09587950f66) (w 0x378c3ed828b051a 0x4c00687e901fa 0x1c1c00187d30f9e 0x26cc4f389070eb6))) (q (q (w 0x146b183f70eee 0x8ac3ef80010fae 0x54a006c007001e 0x132c47a85870a92) (w 0x2e9c2d18947053a 0x4c00081d10412 0x8dc299401f800a 0xa61f6827b08fe)) (q (w 0x1fa46f1839501d6 0xfdc3bb800d003e 0x1f5c00985af0006 0x1be41158d630fbe) (w 0x3c3b6871f1366 0x4a003c001000e 0x1e0028007014e 0x34bc14489830a5d)))) (q (q (q (w 0x4c53b80d10a36 0x1a1c5cc83a8801b 0x4c0028b3d144a 0x3c51b8a2a801f) (w 0x142c1a18385001a 0x1b847608d151e1a 0x1c7c4d989e711ce 0x4d46f086a10eda)) (q (w 0x4003819f0126 0x7e4a381d0801b 0x2e6408e8e8f0675 0x2cf40078687075a) (w 0xc0c38ec1037e 0x1400680071a2a 0x1a946e8400f8026 0x1d6c0088a2b0282))) (q (q (w 0x29f2008c001120e 0xfbc68481770042 0x440078a7712a6 0x3454462801f0fd2) (w 0x358c3ef87d70026 0x400689b313ce 0x360028007026a 0x34c407780710341)) (q (w 0x2e5c305895b0d0e 0x6fc7608d150946 0x340648551000e 0x3a2006c0050026) (w 0x336c623400f81b2 0xea401b80a88023 0xa245158cc1017e 0x4453b80d1071a))))) (q (q (q (q (w 0x1b7c049850b070a 0x3c346f0876d0d42 0xcbc0008eb9026a 0x3454760804500e2) (w 0x2314009800d037e 0x1292008c005000e 0x7e4d3806f048a 0x1142cb85a50901)) (q (w 0x23140068ec1011a 0x860038013000a 0x3464012802b0325 0x2a8c00e8ddb1e7e) (w 0x4d406a84eb0fee 0x1c41978003030e 0x3ae446280131a2a 0x135415a401d8002))) (q (q (w 0x33400e8a2b1ba2 0x1d2453e814f0552 0x241c3ad802114ee 0x79c00f8f0d0022) (w 0x114046832f001e 0x3468a8eb91d82 0x6fc09a8187118a 0xc002860f000e)) (q (w 0x205a002c0130002 0x29a43dc8b0b05f6 0x32cc1de8385103a 0x208c6bf8d2f0ae6) (w 0x6c415852b1a0e 0x1db43ad872f07e2 0x20644108829120e 0x400980030fd6)))) (q (q (q (w 0x18a003c0050632 0x241c3ad83f10036 0x20a43f580011032 0x20a006c0130006) (w 0x9ac64a400f823e 0xbec5418439063e 0x8ac6c383bf0996 0xfc400d882b176e)) (q (w 0x1d6c35c88e70e1a 0x1fac0008819120e 0x3400980031052 0x340078c80801b) (w 0xfc400d882b176e 0x20a40c589070eb6 0x400187eb1032 0xc6400380050026))) (q (q (w 0x31c0884007800a 0xf5c180866519da 0x2b4426f86e5068a 0x1bd411589371b0e) (w 0x1c1c1f888e70df6 0x20a40008819120e 0x54166400d8006 0x1b43dc800d001f)) (q (w 0xc3f58819103a 0x1c00281a30002 0xc0ca80050632 0x3c1154007800a) (w 0x3600180011032 0x1f2405786230481 0x2b240738243028a 0x188a007c1dd0fda)))))) (q (q (q (q (q (w 0x1a465181991732 0x4c00780970c3e 0x60c0ee818b000e 0x8a007c003000a) (w 0x207407e882b0032 0x341fb877b001e 0x1c002801300ae 0x3e00180011032)) (q (w 0x15cc1de88171bc5 0x341c4118d7f1a5e 0xbe400b882b0f02 0x1cbc007879b05fa) (w 0x15c483876d0e0e 0x206400980050fd6 0x1c5cb80030002 0x3e001818b0026))) (q (q (w 0xdc07a8e4b1d39 0x1408d81dd0136 0x440c818b059a 0x141a008c00f0006) (w 0x251c0768ee102d6 0x5c3bd882b0192 0x241c17e83f70e0e 0x1e6c006845d090e)) (q (w 0x3c004800b0022 0x400187eb1032 0x1c002801300ae 0x172a004c0050632) (w 0x1e046838823015a 0x4ac2ee855b1056 0x1b440e86210c4a 0x1cbc0c587eb0026)))) (q (q (q (w 0x1ee43b587470eda 0xc0c380070012 0x2e5a004c0050632 0xc6400980030316) (w 0x1e0048007000a 0x20640b58ae100b9 0x1c00280030002 0x12b411083de8013)) (q (w 0x361c23186e50822 0x5411589370686 0x1b7c37a83f1059a 0x241c3b688e70e0e) (w 0x440c87eb103a 0xb4a005c0031052 0x8ac49b882b0686 0x2c25585650012))) (q (q (w 0x440c8007000a 0x9a004c0031052 0x2cd4146828b05f6 0x24dc005c3f11616) (w 0x440c87eb0aca 0xc00487b91052 0x1b440e400d800e 0x34007c0030fd6)) (q (w 0x208400180090f72 0x2600283190006 0x2ea464b8d610599 0x206400984ed188a) (w 0x2400180070002 0x208c6bf8074801b 0x206400980811056 0x8ac25588290002))))) (q (q (q (q (w 0x1ee2008c0030aca 0x24dc008800d0016 0x1fac00480070aca 0xc41480011032) (w 0x42c029820e8017 0xe3400a8cbf07e2 0xe744118d7f059a 0x4c0048529000e)) (q (w 0x207400280011032 0x395a004c0030016 0x1ee400a8009126e 0x2c40e800f059a) (w 0xc0008819000a 0xc0ca80050632 0xa41694009800a 0xd0c6f183950e3e))) (q (q (w 0x82c410882b0eda 0x20640c385af0642 0x159411584ab0002 0x4c00380090006) (w 0x35fc0c383948017 0x2e00180070016 0x1dc5e58ab311fd 0x16bc07e882b0b2a)) (q (w 0x1c0098003030e 0x36001881d0012 0x250458a82d1025d 0x3f467c882b0b02) (w 0x40c380070012 0x20740068d7f0006 0x3a000c0030016 0x43dc800b030e)))) (w 0x283190006 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1.H1 := by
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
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
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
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
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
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
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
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
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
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
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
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
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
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
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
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
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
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
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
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
  intro h23 h28 h29 h30 h32 h40 h48 h50 h55 h59 h61 h95 h97 h112 h113
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u87 := (R u23 Z1129 23)
  have u92 := (R u28 Z1394 28)
  have u93 := (R u29 Z1447 29)
  have u31 := (R u95 Z1553 95)
  have u96 := (R u32 Z1606 32)
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u64 := (R u63 (R u48 (R u32 Z3274 32) 48) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2400002 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4006,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u82 Z902 82),(R u48 (R u40 Z2029 40) 48),Z3004⟩,⟨⟨(R u23 Z306 23),Z4156,(R u23 Z306 23),(R u23 Z306 23)⟩,(R (R (R u23 Z1151 23) u31 31) u55 55),Z2226,Z3467⟩,⟨Z522,(R u32 (R u28 Z1413 28) 32),(R u63 (R u48 Z2390 48) 63),Z3745⟩,⟨(R Z694 u30 30),(R u98 Z1841 98),Z2753,Z3907⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4044,(R u1 Z103 1),(R u1 Z103 1)⟩,Z952,Z2094,(R (R (R Z3120 u92 92) u123 123) u128 128)⟩,⟨Z341,(R (R Z1229 u87 87) u96 96),Z2265,Z3543⟩,⟨Z546,(R u34 (R u1 Z1663 1) 34),(R Z2513 u50 50),Z3792⟩,⟨Z723,Z1886,Z2793,Z3929⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4104,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z1009 82),(R u34 Z2131 34),(R Z3228 u125 125)⟩,⟨(R Z404 u104 104),(R Z1283 u93 93),(R (R Z2323 u111 111) u125 125),Z3618⟩,⟨Z606,Z1754,(R (R (R Z2646 u113 113) u119 119) u123 123),Z3832⟩,⟨Z778,(R u40 (R u34 Z1917 34) 40),Z2912,Z3951⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4126,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z1088 18),Z2185,Z3384⟩,⟨(R u65 Z450 65),(R u28 Z1344 28),(R u48 Z2345 48),Z3686⟩,⟨(R u29 Z637 29),(R Z1794 u97 97),Z2693,Z3876⟩,⟨Z808,Z1997,Z2968,Z3976⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4010,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z910 82),Z2065,Z3015⟩,⟨⟨Z315,Z4160,Z315,Z315⟩,Z1182,Z2231,Z3493⟩,⟨Z529,(R (R (R (R u29 Z1469 29) u30 30) u31 31) u61 61),(R u63 Z2398 63),Z3759⟩,⟨Z702,Z1855,Z2762,Z3913⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4048,(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z966 u87 87),Z2102,Z3194⟩,⟨(R Z352 u87 87),Z1235,(R Z2275 u112 112),Z3579⟩,⟨Z554,(R u34 Z1719 34),Z2594,Z3800⟩,⟨Z735,Z1893,Z2802,Z3935⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4110,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u29 (R u23 Z1025 23) 29),(R u98 Z2148 98),Z3318⟩,⟨(R u1 Z420 1),(R u28 (R u18 Z1290 18) 28),(R (R Z2328 u111 111) u125 125),Z3633⟩,⟨(R Z615 u92 92),Z1766,Z2656,Z3847⟩,⟨(R u48 Z784 48),(R u98 Z1937 98),Z2932,Z3958⟩⟩,⟨⟨⟨Z275,Z4130,Z275,Z275⟩,(R u82 Z1107 82),(R Z2196 u59 59),Z3427⟩,⟨Z488,Z1381,Z2363,Z3703⟩,⟨Z646,Z1799,Z2700,Z3882⟩,⟨(R (R Z828 u96 96) u112 112),(R (R (R Z2009 u104 104) u111 111) u119 119),Z2977,Z3980⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4014,(R u65 Z29 65),(R u65 Z29 65)⟩,Z917,Z2077,Z3085⟩,⟨⟨(R u23 Z319 23),Z4164,(R u23 Z319 23),(R u23 Z319 23)⟩,(R u32 (R u23 Z1191 23) 32),(R u48 Z2240 48),Z3500⟩,⟨Z533,Z1545,(R u48 (R u40 Z2440 40) 48),Z3764⟩,⟨Z710,Z1868,(R Z2778 u50 50),Z3917⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4083,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z974 18),(R Z2111 u97 97),(R (R (R Z3201 u30 30) u61 61) u64 64)⟩,⟨Z382,(R u29 Z1248 29),Z2285,Z3594⟩,⟨Z559,(R u98 Z1736 98),(R (R Z2616 u55 55) u59 59),Z3810⟩,⟨(R Z750 u31 31),(R Z1901 u97 97),(R u40 Z2875 40),Z3939⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4114,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u29 (R u23 Z1038 23) 29),(R u98 Z2157 98),Z3325⟩,⟨(R u1 Z426 1),(R u82 Z1319 82),(R u48 Z2332 48),Z3641⟩,⟨(R u29 Z621 29),Z1779,Z2678,Z3858⟩,⟨(R u32 Z789 32),(R u98 Z1950 98),(R (R Z2938 u59 59) u61 61),Z3962⟩⟩,⟨⟨⟨Z288,Z4144,Z288,Z288⟩,(R u82 Z1114 82),Z2211,Z3451⟩,⟨Z498,(R u32 (R u28 Z1399 28) 32),Z2375,Z3718⟩,⟨Z657,(R u40 (R u34 Z1810 34) 40),(R (R Z2724 u55 55) u61 61),Z3886⟩,⟨(R u18 (R u1 Z838 1) 18),(R u48 (R u40 Z2016 40) 48),(R Z2991 u50 50),Z3993⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4038,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u23 Z935 23),Z2088,(R (R Z3092 u59 59) u64 64)⟩,⟨Z330,(R u32 Z1199 32),Z2253,Z3538⟩,⟨Z542,(R u127 (R u95 Z1598 95) 127),(R (R u48 Z2458 48) u64 64),Z3784⟩,⟨Z719,Z1877,Z2783,Z3921⟩⟩,⟨⟨⟨Z175,Z4097,Z175,Z175⟩,(R u82 Z997 82),Z2117,(R (R Z3224 u125 125) u128 128)⟩,⟨Z400,Z1265,(R Z2302 u61 61),Z3614⟩,⟨Z565,(R u98 Z1742 98),(R (R (R Z2641 u113 113) u119 119) u123 123),Z3823⟩,⟨(R u95 Z764 95),(R u40 (R u34 Z1906 34) 40),(R (R Z2907 u119 119) u128 128),Z3944⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4120,(R u65 Z231 65),(R u65 Z231 65)⟩,(R (R Z1071 u87 87) u93 93),(R u98 Z2163 98),Z3335⟩,⟨(R u65 Z443 65),(R u82 Z1332 82),(R u48 Z2341 48),Z3665⟩,⟨Z631,Z1789,Z2682,Z3868⟩,⟨(R u48 (R u32 Z796 32) 48),(R u40 Z1962 40),(R (R Z2961 u123 123) u125 125),Z3970⟩⟩,⟨⟨⟨Z300,Z4152,Z300,Z300⟩,(R u82 Z1121 82),(R (R Z2221 u111 111) u123 123),Z3462⟩,⟨Z513,(R u32 (R u28 Z1406 28) 32),(R Z2379 u112 112),Z3735⟩,⟨(R Z668 u93 93),(R u98 Z1828 98),(R (R (R Z2748 u113 113) u119 119) u125 125),Z3899⟩,⟨(R u82 (R u65 Z864 65) 82),(R u40 Z2021 40),Z2997,Z3997⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4007,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u82 Z903 82),(R u48 (R u40 Z2031 40) 48),Z3007⟩,⟨⟨(R u23 Z308 23),Z4157,(R u23 Z308 23),(R u23 Z308 23)⟩,(R (R (R u23 Z1153 23) u31 31) u55 55),(R u48 Z2228 48),Z3488⟩,⟨Z524,(R u28 Z1418 28),(R u63 (R u48 Z2392 48) 63),Z3746⟩,⟨(R Z695 u30 30),(R Z1850 u104 104),Z2755,Z3908⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4045,(R u65 Z115 65),(R u65 Z115 65)⟩,Z953,Z2096,(R (R Z3121 u92 92) u123 123)⟩,⟨Z344,(R (R Z1230 u87 87) u96 96),Z2269,Z3553⟩,⟨Z547,(R u34 (R u1 Z1666 1) 34),(R u98 (R u82 Z2583 82) 98),Z3793⟩,⟨Z724,Z1887,Z2794,Z3930⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4107,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1012 82),(R u34 Z2132 34),(R Z3229 u128 128)⟩,⟨(R Z405 u104 104),(R Z1286 u93 93),(R Z2324 u111 111),Z3619⟩,⟨(R Z612 u92 92),Z1763,Z2647,Z3833⟩,⟨(R u32 Z780 32),(R u40 (R u34 Z1918 34) 40),Z2920,Z3955⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4127,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z1089 18),(R Z2191 u59 59),Z3388⟩,⟨(R u65 Z452 65),(R u28 Z1349 28),Z2354,Z3689⟩,⟨(R u29 Z638 29),(R Z1795 u97 97),Z2696,Z3879⟩,⟨Z814,(R (R (R Z2005 u104 104) u111 111) u119 119),Z2969,Z3977⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4011,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z912 82),Z2067,Z3016⟩,⟨⟨(R u23 Z316 23),Z4161,(R u23 Z316 23),(R u23 Z316 23)⟩,(R u32 (R u23 Z1184 23) 32),Z2233,Z3495⟩,⟨Z530,(R (R (R (R u29 Z1470 29) u30 30) u31 31) u61 61),(R u63 Z2399 63),Z3760⟩,⟨Z704,Z1860,Z2767,Z3914⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4049,(R u65 Z126 65),(R u65 Z126 65)⟩,Z970,Z2103,(R (R Z3198 u61 61) u64 64)⟩,⟨Z353,(R u29 Z1236 29),Z2276,Z3582⟩,⟨Z556,(R u34 Z1720 34),Z2604,Z3801⟩,⟨(R Z747 u31 31),Z1894,Z2804,Z3936⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4111,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u23 Z1027 23),(R u98 Z2151 98),Z3319⟩,⟨(R u1 Z421 1),(R u18 Z1297 18),Z2329,Z3635⟩,⟨(R Z616 u92 92),Z1769,(R Z2670 u50 50),Z3848⟩,⟨(R u32 Z785 32),(R u98 Z1938 98),(R (R Z2933 u59 59) u61 61),Z3959⟩⟩,⟨⟨⟨Z276,Z4131,Z276,Z276⟩,(R u82 Z1108 82),Z2198,Z3428⟩,⟨Z491,(R u95 Z1384 95),Z2364,Z3704⟩,⟨Z648,(R u40 (R u34 Z1800 34) 40),Z2706,Z3883⟩,⟨Z830,(R (R Z2010 u111 111) u119 119),Z2978,Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4015,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u23 Z922 23),Z2080,(R u28 Z3086 28)⟩,⟨⟨(R u23 Z320 23),Z4165,(R u23 Z320 23),(R u23 Z320 23)⟩,(R u23 Z1192 23),(R u48 Z2241 48),Z3505⟩,⟨Z536,Z1546,(R u48 (R u40 Z2446 40) 48),Z3765⟩,⟨Z711,Z1872,(R Z2779 u50 50),Z3918⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4091,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u28 (R u18 Z981 18) 28),(R Z2112 u97 97),Z3220⟩,⟨Z384,(R u29 Z1254 29),(R Z2297 u61 61),Z3595⟩,⟨Z560,(R u98 Z1737 98),(R (R Z2619 u55 55) u59 59),Z3813⟩,⟨(R u95 Z753 95),(R Z1903 u97 97),(R u40 Z2878 40),Z3940⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4117,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u29 Z1043 29),(R u98 Z2158 98),Z3327⟩,⟨(R u65 Z437 65),(R u82 Z1322 82),(R u48 Z2333 48),Z3642⟩,⟨Z622,Z1780,Z2679,Z3860⟩,⟨(R u48 Z790 48),(R Z1955 u104 104),Z2948,Z3964⟩⟩,⟨⟨⟨Z289,Z4146,Z289,Z289⟩,(R u82 Z1115 82),(R (R Z2217 u111 111) u123 123),Z3452⟩,⟨(R Z509 u66 66),(R u32 (R u28 Z1400 28) 32),(R Z2376 u112 112),Z3719⟩,⟨Z659,(R u40 (R u34 Z1811 34) 40),(R (R Z2726 u55 55) u61 61),Z3895⟩,⟨(R u18 (R u1 Z840 1) 18),(R u40 Z2017 40),Z2992,Z3994⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4039,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u23 Z936 23),Z2089,Z3111⟩,⟨Z331,(R u32 Z1200 32),Z2257,Z3539⟩,⟨Z543,(R (R u95 (R (R Z1600 u87 87) u93 93) 95) u96 96),Z2499,Z3786⟩,⟨Z720,Z1880,Z2787,Z3923⟩⟩,⟨⟨⟨Z176,Z4099,Z176,Z176⟩,(R u82 Z999 82),(R u34 Z2119 34),(R (R Z3225 u125 125) u128 128)⟩,⟨(R Z401 u104 104),Z1271,Z2309,Z3615⟩,⟨Z593,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R (R Z2642 u113 113) u119 119) u123 123),Z3826⟩,⟨(R u95 Z767 95),(R u34 Z1910 34),(R (R (R Z2909 u104 104) u119 119) u128 128),Z3947⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4121,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1076,Z2166,Z3337⟩,⟨(R u65 Z446 65),(R u82 Z1334 82),(R u48 Z2342 48),Z3668⟩,⟨(R u29 Z632 29),Z1790,Z2690,Z3873⟩,⟨(R u48 (R u32 Z797 32) 48),(R u40 Z1965 40),(R (R (R Z2964 u113 113) u123 123) u125 125),Z3971⟩⟩,⟨⟨⟨Z302,Z4153,Z302,Z302⟩,(R u23 Z1130 23),(R (R Z2222 u111 111) u123 123),Z3463⟩,⟨Z517,(R u32 (R u28 Z1407 28) 32),(R Z2381 u112 112),Z3739⟩,⟨(R Z669 u93 93),(R u98 Z1829 98),(R (R Z2749 u113 113) u119 119),Z3901⟩,⟨(R u18 Z894 18),(R u48 (R u40 Z2025 40) 48),Z2998,Z3998⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4008,(R u1 Z12 1),(R u1 Z12 1)⟩,(R u82 Z906 82),(R u40 Z2034 40),Z3010⟩,⟨⟨(R u23 Z310 23),Z4158,(R u23 Z310 23),(R u23 Z310 23)⟩,(R (R (R u23 Z1154 23) u31 31) u55 55),(R u48 Z2229 48),Z3489⟩,⟨Z525,(R u29 Z1464 29),(R u63 Z2394 63),Z3756⟩,⟨Z698,Z1852,Z2757,Z3911⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4046,(R u65 Z117 65),(R u65 Z117 65)⟩,Z963,Z2097,(R (R (R Z3122 u92 92) u123 123) u128 128)⟩,⟨(R Z347 u87 87),(R (R Z1232 u87 87) u96 96),(R Z2270 u112 112),Z3561⟩,⟨Z548,(R u34 (R u1 Z1668 1) 34),(R u98 (R u82 Z2586 82) 98),Z3794⟩,⟨Z726,Z1888,Z2795,Z3933⟩⟩,⟨⟨⟨Z194,Z4108,Z194,Z194⟩,(R Z1021 u92 92),(R u34 Z2134 34),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨Z406,(R Z1287 u93 93),(R (R Z2325 u111 111) u125 125),Z3620⟩,⟨Z613,Z1764,Z2652,Z3835⟩,⟨(R u48 Z781 48),(R u34 Z1922 34),Z2921,Z3956⟩⟩,⟨⟨⟨Z244,Z4128,Z244,Z244⟩,(R Z1100 u30 30),(R Z2193 u59 59),Z3422⟩,⟨Z455,(R (R Z1367 u31 31) u59 59),Z2361,Z3691⟩,⟨Z640,(R Z1796 u97 97),Z2697,Z3880⟩,⟨(R (R Z826 u96 96) u112 112),(R (R Z2006 u104 104) u111 111),Z2971,Z3978⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4012,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z914 82),Z2070,Z3017⟩,⟨⟨(R u23 Z317 23),Z4162,(R u23 Z317 23),(R u23 Z317 23)⟩,(R u32 (R u23 Z1187 23) 32),(R u48 Z2235 48),Z3496⟩,⟨Z531,(R (R (R (R u29 Z1471 29) u30 30) u31 31) u61 61),(R u63 Z2401 63),Z3762⟩,⟨Z706,Z1866,Z2768,Z3915⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4079,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z971 18),Z2106,(R (R (R Z3199 u30 30) u61 61) u64 64)⟩,⟨(R u40 Z363 40),(R u29 Z1242 29),Z2281,Z3589⟩,⟨Z557,(R (R u34 (R Z1729 u2 2) 34) u50 50),Z2610,Z3803⟩,⟨(R Z748 u31 31),Z1898,Z2805,Z3937⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4112,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u29 Z1032 29),(R u98 Z2152 98),Z3321⟩,⟨(R u1 Z423 1),(R u28 (R u18 Z1302 18) 28),(R u48 Z2330 48),Z3637⟩,⟨(R Z617 u92 92),Z1777,(R Z2671 u50 50),Z3849⟩,⟨(R u48 Z786 48),(R u98 Z1948 98),(R (R Z2934 u59 59) u61 61),Z3960⟩⟩,⟨⟨⟨Z277,Z4132,Z277,Z277⟩,(R u82 Z1109 82),Z2200,Z3441⟩,⟨Z492,(R (R Z1391 u92 92) u123 123),Z2365,Z3706⟩,⟨Z651,(R u34 Z1801 34),(R (R Z2721 u55 55) u61 61),Z3884⟩,⟨(R u18 (R u1 Z833 1) 18),(R u48 (R u40 Z2013 40) 48),(R Z2989 u50 50),Z3984⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4016,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u23 Z924 23),Z2083,(R u28 Z3087 28)⟩,⟨⟨Z322,Z4166,Z322,Z322⟩,(R u32 Z1196 32),(R u48 Z2242 48),Z3531⟩,⟨Z539,(R (R Z1547 u93 93) u96 96),(R u48 (R u40 Z2450 40) 48),Z3773⟩,⟨Z715,Z1874,Z2781,Z3919⟩⟩,⟨⟨⟨Z139,Z4093,Z139,Z139⟩,(R u18 Z983 18),(R Z2114 u97 97),Z3222⟩,⟨Z385,Z1259,(R Z2299 u61 61),Z3596⟩,⟨Z562,(R u98 Z1739 98),(R (R Z2620 u55 55) u59 59),Z3816⟩,⟨(R u95 Z756 95),(R Z1904 u97 97),(R (R Z2881 u55 55) u64 64),Z3941⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4118,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1059,(R u98 Z2160 98),Z3328⟩,⟨(R u65 Z440 65),(R u82 Z1323 82),Z2335,Z3651⟩,⟨(R u29 Z628 29),Z1781,Z2680,Z3861⟩,⟨(R u32 Z791 32),Z1958,(R (R (R Z2959 u113 113) u123 123) u125 125),Z3967⟩⟩,⟨⟨⟨Z293,Z4148,Z293,Z293⟩,(R u82 Z1119 82),(R Z2218 u111 111),Z3456⟩,⟨(R Z510 u66 66),(R u32 (R u28 Z1401 28) 32),(R Z2377 u112 112),Z3722⟩,⟨(R Z665 u93 93),(R u34 Z1813 34),Z2736,Z3896⟩,⟨(R u82 (R u65 Z859 65) 82),(R u48 (R u40 Z2019 40) 48),Z2994,Z3995⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4040,(R u1 Z101 1),(R u1 Z101 1)⟩,Z941,Z2091,(R (R Z3118 u123 123) u128 128)⟩,⟨Z333,Z1224,Z2258,Z3540⟩,⟨Z544,(R u32 (R u28 Z1623 28) 32),(R Z2511 u50 50),Z3787⟩,⟨Z721,Z1881,Z2788,Z3926⟩⟩,⟨⟨⟨Z184,Z4101,Z184,Z184⟩,(R u82 Z1000 82),(R u34 Z2122 34),(R (R Z3226 u125 125) u128 128)⟩,⟨(R Z402 u104 104),Z1277,Z2311,Z3616⟩,⟨Z598,Z1746,(R (R Z2643 u113 113) u119 119),Z3829⟩,⟨(R Z772 u111 111),(R u34 Z1911 34),(R (R (R Z2910 u104 104) u119 119) u128 128),Z3949⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4122,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u18 Z1077 18),Z2170,Z3339⟩,⟨(R u65 Z447 65),Z1341,(R u48 Z2343 48),Z3670⟩,⟨Z633,Z1791,Z2691,Z3874⟩,⟨Z804,Z1971,Z2965,Z3974⟩⟩,⟨⟨⟨(R u23 Z303 23),Z4154,(R u23 Z303 23),(R u23 Z303 23)⟩,(R u23 Z1132 23),Z2223,Z3464⟩,⟨Z518,(R u32 (R u28 Z1411 28) 32),(R u63 (R u48 Z2385 48) 63),Z3742⟩,⟨(R Z670 u93 93),(R u98 Z1839 98),(R (R Z2750 u119 119) u125 125),Z3904⟩,⟨(R (R u18 (R Z900 u2 2) 18) u50 50),(R u48 (R u40 Z2026 40) 48),Z3001,Z4004⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4009,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z907 82),Z2064,Z3013⟩,⟨⟨(R u23 Z314 23),Z4159,(R u23 Z314 23),(R u23 Z314 23)⟩,(R (R (R u23 Z1155 23) u31 31) u55 55),(R u48 Z2230 48),Z3491⟩,⟨Z528,(R (R (R u29 Z1468 29) u30 30) u31 31),(R u63 Z2396 63),Z3758⟩,⟨Z701,Z1854,Z2761,Z3912⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4047,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z964 u87 87),Z2100,Z3177⟩,⟨(R Z349 u87 87),(R (R Z1233 u87 87) u96 96),(R Z2271 u112 112),Z3575⟩,⟨Z551,(R u34 (R u1 Z1669 1) 34),(R u98 (R u82 Z2587 82) 98),Z3799⟩,⟨Z729,Z1892,Z2799,Z3934⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4109,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1023,(R u98 Z2145 98),Z3317⟩,⟨(R u1 Z417 1),Z1288,(R (R Z2326 u111 111) u125 125),Z3632⟩,⟨(R Z614 u92 92),Z1765,Z2655,Z3837⟩,⟨(R u32 Z783 32),(R u98 Z1936 98),Z2922,Z3957⟩⟩,⟨⟨⟨Z247,Z4129,Z247,Z247⟩,(R u82 Z1103 82),(R Z2195 u59 59),Z3424⟩,⟨Z486,(R u95 Z1379 95),Z2362,Z3697⟩,⟨Z645,(R Z1798 u97 97),Z2699,Z3881⟩,⟨(R (R Z827 u96 96) u112 112),(R (R (R Z2008 u104 104) u111 111) u119 119),Z2972,Z3979⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4013,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 (R Z916 u66 66) 82),Z2076,Z3071⟩,⟨⟨Z318,Z4163,Z318,Z318⟩,(R u32 (R u23 Z1190 23) 32),(R u48 Z2236 48),Z3498⟩,⟨Z532,(R (R (R u29 Z1473 29) u31 31) u61 61),(R u63 Z2402 63),Z3763⟩,⟨Z707,Z1867,(R Z2776 u50 50),Z3916⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4081,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u28 (R u18 Z972 18) 28),Z2109,(R (R (R Z3200 u30 30) u61 61) u64 64)⟩,⟨Z380,(R u29 Z1247 29),Z2283,Z3591⟩,⟨Z558,(R u98 Z1735 98),(R (R Z2615 u55 55) u59 59),Z3806⟩,⟨(R Z749 u31 31),(R Z1900 u97 97),Z2859,Z3938⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4113,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u29 (R u23 Z1037 23) 29),(R u98 Z2154 98),Z3323⟩,⟨(R u1 Z424 1),(R u28 (R u18 Z1303 18) 28),(R u48 Z2331 48),Z3639⟩,⟨Z618,Z1778,(R Z2673 u50 50),Z3854⟩,⟨(R u48 (R u32 Z787 32) 48),(R u98 Z1949 98),(R (R Z2935 u59 59) u61 61),Z3961⟩⟩,⟨⟨⟨Z287,Z4142,Z287,Z287⟩,(R u82 Z1113 82),Z2205,Z3447⟩,⟨Z497,(R u32 (R u28 Z1395 28) 32),Z2374,Z3716⟩,⟨Z653,(R u34 Z1802 34),(R (R Z2722 u55 55) u61 61),Z3885⟩,⟨(R u18 (R u1 Z836 1) 18),(R u40 Z2014 40),(R Z2990 u50 50),Z3991⟩⟩⟩,⟨⟨⟨⟨Z88,Z4036,Z88,Z88⟩,(R u23 Z934 23),Z2086,(R u28 Z3091 28)⟩,⟨⟨Z328,Z4167,Z328,Z328⟩,(R u32 Z1197 32),Z2252,Z3536⟩,⟨Z541,(R (R Z1548 u93 93) u96 96),(R u48 (R u40 Z2453 40) 48),Z3774⟩,⟨Z718,Z1875,Z2782,Z3920⟩⟩,⟨⟨⟨Z172,Z4095,Z172,Z172⟩,(R u28 (R u18 Z985 18) 28),(R Z2115 u97 97),Z3223⟩,⟨Z391,Z1264,(R Z2300 u61 61),Z3613⟩,⟨Z564,(R u98 Z1740 98),Z2630,Z3817⟩,⟨(R u95 Z758 95),Z1905,(R (R (R Z2906 u104 104) u119 119) u128 128),Z3942⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4119,(R u65 Z227 65),(R u65 Z227 65)⟩,(R (R Z1070 u87 87) u93 93),(R u98 Z2161 98),Z3333⟩,⟨(R u65 Z441 65),(R u82 Z1331 82),Z2339,Z3661⟩,⟨(R u29 Z630 29),Z1782,Z2681,Z3866⟩,⟨(R u48 (R u32 Z793 32) 48),(R u40 Z1959 40),(R (R (R Z2960 u113 113) u123 123) u125 125),Z3969⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4150,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u82 Z1120 82),(R (R Z2219 u111 111) u123 123),Z3460⟩,⟨Z512,(R u28 Z1404 28),(R Z2378 u112 112),Z3733⟩,⟨(R Z667 u93 93),(R u98 Z1827 98),(R (R (R Z2747 u113 113) u119 119) u125 125),Z3897⟩,⟨(R u82 (R u65 Z862 65) 82),(R u48 (R u40 Z2020 40) 48),Z2995,Z3996⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4043,(R u1 Z102 1),(R u1 Z102 1)⟩,Z951,Z2093,(R (R (R Z3119 u92 92) u123 123) u128 128)⟩,⟨Z335,Z1227,Z2259,Z3542⟩,⟨Z545,(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64),(R Z2512 u50 50),Z3789⟩,⟨Z722,Z1882,Z2789,Z3928⟩⟩,⟨⟨⟨Z185,Z4103,Z185,Z185⟩,(R u82 Z1008 82),(R u34 Z2125 34),(R (R Z3227 u125 125) u128 128)⟩,⟨(R Z403 u104 104),(R Z1282 u93 93),Z2320,Z3617⟩,⟨Z600,Z1751,(R (R Z2645 u119 119) u123 123),Z3830⟩,⟨Z777,(R u40 (R u34 Z1916 34) 40),(R (R Z2911 u104 104) u128 128),Z3950⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4123,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z1083 18),Z2174,Z3341⟩,⟨(R u65 Z449 65),(R u28 Z1343 28),(R u48 Z2344 48),Z3684⟩,⟨(R u29 Z634 29),Z1792,Z2692,Z3875⟩,⟨Z805,(R Z1984 u55 55),Z2966,Z3975⟩⟩,⟨⟨⟨Z305,Z4155,Z305,Z305⟩,(R u23 Z1135 23),(R u48 Z2224 48),Z3465⟩,⟨Z519,(R u32 (R u28 Z1412 28) 32),(R u63 (R u48 Z2388 48) 63),Z3743⟩,⟨Z671,(R u98 Z1840 98),(R (R (R Z2752 u113 113) u119 119) u125 125),Z3906⟩,⟨(R u82 Z901 82),(R u48 (R u40 Z2028 40) 48),Z3003,Z4005⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
