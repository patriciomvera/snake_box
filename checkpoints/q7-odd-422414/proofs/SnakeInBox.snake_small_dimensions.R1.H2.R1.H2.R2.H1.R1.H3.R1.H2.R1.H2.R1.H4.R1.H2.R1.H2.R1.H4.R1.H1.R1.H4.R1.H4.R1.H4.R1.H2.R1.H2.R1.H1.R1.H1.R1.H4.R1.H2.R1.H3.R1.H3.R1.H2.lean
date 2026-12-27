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
private def s2400002 : Store4 := (node (node (node (node (node (lf 90119) (lf 860201) (lf 118761685827734) (lf 3506491)) (node (lf 5301854223) (lf 958517) (lf 778271) (lf 3539313)) (node (lf 84023517546404981246148614) (lf 118211393151111) (lf 139104127639757) (lf 133051376877596)) (node (lf 121508719730837) (lf 647245) (lf 208915598835820) (lf 138553095848026))) (node (node (lf 10134610055) (lf 3288703019) (lf 136903762043033) (lf 3342663)) (node (lf 97316511015049) (lf 450601) (lf 1892455) (lf 3416479)) (node (lf 7896026202252887867526) (lf 15638012041) (lf 1990771) (lf 13825064995)) (node (lf 10805829775) (lf 102158438002440724053245970) (lf 3227907) (lf 10805829775))) (node (node (lf 1812062219) (lf 166029074677774) (lf 120410684874907) (lf 3490135)) (node (lf 5570453523) (lf 139100905906333) (lf 13282196226605859799080) (lf 117657408552976)) (node (lf 6107144219) (lf 129206509461643) (lf 68727329415221) (lf 133053121708086)) (node (lf 270361) (lf 1744981) (lf 3293467) (lf 270361))) (node (node (lf 112709673787531) (lf 7717953587) (lf 105181121517887267174711324) (lf 3457383)) (node (lf 99516339658901) (lf 1745101) (lf 15906726091) (lf 126454038577176)) (node (lf 711654513434574986) (lf 13758980237) (lf 1117027414004367540) (lf 131955220676686)) (node (lf 12081004712) (lf 14832803989) (lf 3162407) (lf 12081004712)))) (node (node (node (lf 1138823) (lf 11879653513) (lf 5973401673) (lf 3408193)) (node (lf 87420906365063) (lf 12685058197) (lf 6376054863) (lf 3539315)) (node (lf 87421443301511) (lf 1035945575462789254) (lf 132507057627309) (lf 100066161770526)) (node (lf 8117414157133615939724) (lf 925773) (lf 139104664395965) (lf 131957099724906))) (node (node (lf 13355901063) (lf 11879686315) (lf 977398781112287384) (lf 3342667)) (node (lf 720655664502898824) (lf 434201) (lf 196819494158374) (lf 3383707)) (node (lf 119307817394327) (lf 58829979639883) (lf 1666395641519685682) (lf 15704342563)) (node (lf 720663361889681550) (lf 118211795902611) (lf 3350935) (lf 720663361889681550))) (node (node (lf 5033385995) (lf 401425) (lf 120960977551514) (lf 3195229)) (node (lf 10403111059) (lf 138551150084252) (lf 136904835915977) (lf 131951059927056)) (node (lf 50029859659787) (lf 1053962173263995018) (lf 13724936101522781667380) (lf 14362001475)) (node (lf 88521357598865) (lf 7852466261) (lf 3359007) (lf 88521357598865))) (node (node (lf 1171471) (lf 92487031301390908245950482) (lf 121510733389981) (lf 3342697)) (node (lf 17044108140551) (lf 56630687899719) (lf 68727060930667) (lf 136349643374616)) (node (lf 981871590588432522) (lf 1062970472097464460) (lf 8121131113) (lf 119861129461846)) (node (lf 3691307015) (lf 48934106587159) (lf 3408175) (lf 3691307015)))) (node (node (node (lf 1105927) (lf 1400875) (lf 5973385241) (lf 3522881)) (node (lf 113810124955783) (lf 1499191) (lf 6241853473) (lf 3252619)) (node (lf 118209782161559) (lf 729161) (lf 1974385) (lf 119857371365406)) (node (lf 18144022421519) (lf 1728595) (lf 139104597278908) (lf 133057014022256))) (node (node (lf 92919001325703) (lf 12684992653) (lf 51133398278171) (lf 3211601)) (node (lf 792721505079361672) (lf 991257) (lf 15503777959) (lf 3506559)) (node (lf 7969714099905612644488) (lf 99740291233316286277107722) (lf 134706483585203) (lf 16912449571)) (node (lf 2214846493) (lf 133605361377491) (lf 3547567) (lf 2214846493))) (node (node (lf 10403045515) (lf 3288670225) (lf 6241869901) (lf 3375457)) (node (lf 14161240211) (lf 21475229728) (lf 132506789159081) (lf 85772107743256)) (node (lf 85232590831888008332066826) (lf 7315497035) (lf 136905641320629) (lf 16107044931)) (node (lf 319523) (lf 14564368595) (lf 3490079) (lf 319523))) (node (node (lf 2080514063) (lf 133602945163411) (lf 1135028616763703500) (lf 3539307)) (node (lf 30238650327059) (lf 56630687883271) (lf 68727060930637) (lf 100066027552796)) (node (lf 88521223397525) (lf 5302181903) (lf 136905641238745) (lf 133055269191766)) (node (lf 100616656707719) (lf 12617996333166656798742) (lf 3162419) (lf 100616656707719)))) (node (node (node (lf 2617434119) (lf 876587) (lf 136903762043093) (lf 3227973)) (node (lf 1187857) (lf 1396146124410372118) (lf 16309379303) (lf 3187075)) (node (lf 118209782210711) (lf 15638012103) (lf 132506990739632) (lf 133051511095326)) (node (lf 10551960966121102950414) (lf 63228026216531) (lf 3129438) (lf 138554706460786))) (node (node (lf 900812294115631238) (lf 3288686607) (lf 12765570287955624935450) (lf 3342675)) (node (lf 3422740499) (lf 21072592922) (lf 66527500755017) (lf 86871082516496)) (node (lf 972865490711117960) (lf 129207314784459) (lf 68727597867123) (lf 119858981978166)) (node (lf 270367) (lf 1089990970954121427) (lf 3162391) (lf 270367))) (node (node (lf 13624369291) (lf 97318323159184) (lf 6241820701) (lf 3514795)) (node (lf 86321931657363) (lf 630857) (lf 199018853261386) (lf 10201096216)) (node (lf 120407060603027) (lf 7315628109) (lf 139104933028021) (lf 117661569302606)) (node (lf 1315079681447624738) (lf 14832836821) (lf 3227941) (lf 1315079681447624738))) (node (node (lf 5301723147) (lf 1482805) (lf 1135028616360984732) (lf 3285391)) (node (lf 47830836371463) (lf 113812943986823) (lf 13429788193594314162220) (lf 119857237147676)) (node (lf 121506572230797) (lf 113813011087502) (lf 136905574121688) (lf 128657491050586)) (node (lf 126455112851590) (lf 119311441649815) (lf 3211577) (lf 126455112851590))))) (node (node (node (node (lf 155655) (lf 11879653543) (lf 118211594469526) (lf 3522875)) (node (lf 81605370651179753903570950) (lf 12685058227) (lf 6376087639) (lf 3359091)) (node (lf 87421443301523) (lf 127007486173319) (lf 139104127639725) (lf 136349911810076)) (node (lf 6936696433977169445004) (lf 647241) (lf 208915598835804) (lf 131956831289446))) (node (node (lf 11208351879) (lf 7315234859) (lf 136903762026649) (lf 3162443)) (node (lf 97317584773263) (lf 450585) (lf 196819561537606) (lf 3441021)) (node (lf 7896026205551422750854) (lf 1044953874296258696) (lf 64329148424243) (lf 14362001443)) (node (lf 10671579287) (lf 102158438020455122562727954) (lf 3260675) (lf 10671579287))) (node (node (lf 2885804043) (lf 1450033) (lf 120960977617098) (lf 3359067)) (node (lf 10403094675) (lf 103915929829532) (lf 136905372803303) (lf 119856431841296)) (node (lf 2080595987) (lf 129207314768011) (lf 68727597867093) (lf 136351656640566)) (node (lf 270353) (lf 5973385299) (lf 3375389) (lf 270353))) (node (node (lf 95118293082253) (lf 3691405331) (lf 139103053766869) (lf 3506535)) (node (lf 117108525703317) (lf 14228750536) (lf 15772246187) (lf 128653061865496)) (node (lf 981871590655615122) (lf 15906611405) (lf 1135041812513849524) (lf 133054732320846)) (node (lf 1368103) (lf 16443416725) (lf 3211559) (lf 1368103)))) (node (node (node (lf 1204359) (lf 15637815465) (lf 8120901719) (lf 3440961)) (node (lf 113809185431687) (lf 16443220149) (lf 6376054815) (lf 3277173)) (node (lf 118208171548823) (lf 1646665) (lf 139104127393965) (lf 10603749406)) (node (lf 8117414157133615890572) (lf 925769) (lf 139104127525053) (lf 133056611369066))) (node (node (lf 13356032135) (lf 12684992683) (lf 1117012018828214424) (lf 3457359)) (node (lf 792713258540826760) (lf 991285) (lf 15638257863) (lf 3408255)) (node (lf 119307280507017) (lf 50033081278475) (lf 203417369329714) (lf 16107044899)) (node (lf 1318945) (lf 133605361361107) (lf 3449251) (lf 1318945))) (node (node (lf 9597722763) (lf 925745) (lf 120410617757850) (lf 3244381)) (node (lf 12013723795) (lf 1499295) (lf 136904835915945) (lf 133050571571216)) (node (lf 6107160603) (lf 1053962173398212746) (lf 13724936103172250435636) (lf 14630469699)) (node (lf 88521223381137) (lf 5973385237) (lf 3408159) (lf 88521223381137))) (node (node (lf 17043571204107) (lf 100617462112403) (lf 139103053766813) (lf 3359083)) (node (lf 30238650343447) (lf 56630687948871) (lf 62129722712141) (lf 138548666662936)) (node (lf 1286173) (lf 1695823) (lf 8121131097) (lf 126458199326806)) (node (lf 6912663591) (lf 47834326425623) (lf 3440943) (lf 6912663591)))) (node (node (node (lf 1543626759) (lf 368683) (lf 8120901705) (lf 3547567)) (node (lf 711647915559436422) (lf 3691405351) (lf 761889) (lf 3375481)) (node (lf 118208171532435) (lf 860233) (lf 7584161841) (lf 126454441230366)) (node (lf 17044242358287) (lf 50033618231379) (lf 139104060407996) (lf 136355548954736))) (node (node (lf 110511187370119) (lf 15906349229) (lf 50033349713947) (lf 3244369)) (node (lf 1204243) (lf 11511308763640348606488) (lf 127558852591782) (lf 3539327)) (node (lf 972865490711134356) (lf 120410416455883) (lf 16309182643) (lf 12214362166)) (node (lf 2214846489) (lf 120410953375891) (lf 3383707) (lf 2214846489))) (node (node (lf 11476787339) (lf 7583703081) (lf 8389369947) (lf 3408225)) (node (lf 14161436819) (lf 581699) (lf 1080992019110232232) (lf 86871619387416)) (node (lf 87421711769747) (lf 761933) (lf 139104664576213) (lf 16241279043)) (node (lf 352291) (lf 14832804051) (lf 3522847) (lf 352291))) (node (node (lf 5301739535) (lf 100067639189650) (lf 995415378645057692) (lf 3244397)) (node (lf 47830836371475) (lf 98531217785703672605851654) (lf 68727060930605) (lf 10469531676)) (node (lf 121506840682651) (lf 12322848423038629232654) (lf 136905574121688) (lf 136353804124246)) (node (lf 127005875314855) (lf 12617996332616565440534) (lf 3277107) (lf 127005875314855)))) (node (node (node (lf 4764917767) (lf 11544125578) (lf 119311441764505) (lf 3293509)) (node (lf 79724190736521) (lf 12282290327) (lf 1917158) (lf 3219847)) (node (lf 118209782145159) (lf 13490512009) (lf 16175169712) (lf 136350046027806)) (node (lf 10551960965571011592206) (lf 50033618214931) (lf 3162371) (lf 138555109113976))) (node (node (lf 900812294652502150) (lf 166029477363750) (lf 12765570287405265141786) (lf 3359063)) (node (lf 5570224147) (lf 21072527386) (lf 66527500754985) (lf 100065222246416)) (node (lf 1269787) (lf 120410282221707) (lf 66528306159701) (lf 126456051843126)) (node (lf 2214830105) (lf 981902380739747986) (lf 3211543) (lf 2214830105))) (node (node (lf 13624500363) (lf 131953275011240) (lf 8389369933) (lf 3539297)) (node (lf 99516071190675) (lf 1459212463857270850) (lf 199018853261354) (lf 113259898847256)) (node (lf 120407060603019) (lf 7315496973) (lf 136905641074869) (lf 119860592590926)) (node (lf 1417385) (lf 16443449557) (lf 3260709) (lf 1417385))) (node (node (lf 2080497671) (lf 434227) (lf 778331) (lf 3375473)) (node (lf 47832447049751) (lf 127008023060679) (lf 139104396091627) (lf 126454307012636)) (node (lf 121508719730843) (lf 13893189774) (lf 16712007896) (lf 131956025983066)) (node (lf 7046766631) (lf 118211661586583) (lf 3359035) (lf 7046766631))))) (node (node (node (node (lf 155659) (lf 11342766217) (lf 1777753) (lf 3350935)) (node (lf 87420906365067) (lf 12148170901) (lf 6376087631) (lf 3391859)) (node (lf 100615582834835) (lf 127008023044231) (lf 139104396091597) (lf 138548935098396)) (node (lf 8117288054694580748428) (lf 925775) (lf 208915598770268) (lf 136354877866086))) (node (node (lf 13355835527) (lf 3288702989) (lf 136903761928345) (lf 3244363)) (node (lf 97316510998665) (lf 991287) (lf 196819561537574) (lf 3539325)) (node (lf 1253401) (lf 1663051) (lf 203417436708946) (lf 14630469667)) (node (lf 10671579279) (lf 120410953392339) (lf 3293443) (lf 10671579279))) (node (node (lf 5033287691) (lf 401453) (lf 990912328639266970) (lf 3391835)) (node (lf 12013707411) (lf 138551150149804) (lf 132506789404873) (lf 126453501706256)) (node (lf 50029859659795) (lf 981897982156300426) (lf 68727597867061) (lf 138550679928886)) (node (lf 88521357631641) (lf 6241820755) (lf 3391773) (lf 88521357631641))) (node (node (lf 112710479126669) (lf 7717969971) (lf 121510733455517) (lf 3211625)) (node (lf 954862087519248530) (lf 1630279) (lf 129758144315562) (lf 131951596797976)) (node (lf 981871590655615114) (lf 14832738445) (lf 1135043461982617780) (lf 136353267253326)) (node (lf 3691323431) (lf 9003002018649834406036) (lf 3309863) (lf 3691323431)))) (node (node (node (lf 1204363) (lf 15637749897) (lf 5973401625) (lf 3473729)) (node (lf 113810124972175) (lf 16443154581) (lf 6375989279) (lf 3309941)) (node (lf 100615582834823) (lf 598087) (lf 1080994218401956012) (lf 113260301500446)) (node (lf 1302559) (lf 925713) (lf 139104597410012) (lf 136355146301546))) (node (node (lf 7305658333200028598407) (lf 12685025453) (lf 1794139) (lf 3490127)) (node (lf 792721505079378060) (lf 335897) (lf 15638257831) (lf 3441023)) (node (lf 119307280490633) (lf 99739700883462732043010058) (lf 16443662547) (lf 16241279011)) (node (lf 18144022470681) (lf 120410819158163) (lf 3482023) (lf 18144022470681))) (node (node (lf 10403029131) (lf 3288702993) (lf 1810525) (lf 3277149)) (node (lf 14161207443) (lf 1491102) (lf 136905372803273) (lf 136349106503696)) (node (lf 6107127827) (lf 1679437) (lf 139104933028083) (lf 15435874371)) (node (lf 88521290514584) (lf 7852499029) (lf 3440927) (lf 88521290514584))) (node (node (lf 1140973579) (lf 133602945179827) (lf 139103053717661) (lf 3391851)) (node (lf 47830836387863) (lf 47834057990151) (lf 68726792478797) (lf 86871887822876)) (node (lf 10478164982626875818004) (lf 5302214727) (lf 8121032793) (lf 128657222615126)) (node (lf 6912532487) (lf 12617996333166656897094) (lf 3457327) (lf 6912532487)))) (node (node (node (lf 2617368583) (lf 7181017131) (lf 5973286937) (lf 3178821)) (node (lf 927820697673220230) (lf 3691405335) (lf 729121) (lf 3424633)) (node (lf 118209782145171) (lf 7047159881) (lf 1657386792527921200) (lf 128653464518686)) (node (lf 10551960966121102983190) (lf 63227757764691) (lf 1139544861982818492) (lf 138554572243056))) (node (node (lf 92919001391241) (lf 15906218125) (lf 12765570287955625001034) (lf 3162451)) (node (lf 1543675923) (lf 3422904347) (lf 1908841) (lf 83572547584016)) (node (lf 972861642219094152) (lf 129206509478091) (lf 134156727763122) (lf 113261912113206)) (node (lf 2214846489) (lf 133605092909203) (lf 3211535) (lf 2214846489))) (node (node (lf 13624270987) (lf 132503030833297) (lf 6241869853) (lf 3440993)) (node (lf 7748434236364146507923) (lf 614467) (lf 1117020816129196200) (lf 10200834072)) (node (lf 87421711769739) (lf 893005) (lf 139104664576181) (lf 16643981379)) (node (lf 417827) (lf 16443416787) (lf 3178789) (lf 417827))) (node (node (lf 2080497675) (lf 133053122248883) (lf 1135028616763703452) (lf 3309933)) (node (lf 47832446984211) (lf 118211393167559) (lf 13429734148749316948012) (lf 113260167282716)) (node (lf 86322065875085) (lf 113813078204559) (lf 16712106216) (lf 138552827412566)) (node (lf 127005875298439) (lf 119311441748167) (lf 3424567) (lf 127005875298439)))) (node (node (node (lf 11208302727) (lf 15704883371) (lf 136903762043081) (lf 3342661)) (node (lf 97316511015053) (lf 100617260679318) (lf 1982694) (lf 3375485)) (node (lf 6715326495144419672198) (lf 15638143177) (lf 16175136944) (lf 138549069316126)) (node (lf 10805829787) (lf 63227757748243) (lf 3187075) (lf 10805829787))) (node (node (lf 1138699) (lf 166029477363726) (lf 121510733439179) (lf 3408215)) (node (lf 3422773267) (lf 172626681348122) (lf 13282160193960348811304) (lf 9664225296)) (node (lf 2080612379) (lf 129207314800843) (lf 66528306159669) (lf 128655075131446)) (node (lf 2214830097) (lf 1089988771796639890) (lf 3277079) (lf 2214830097))) (node (node (lf 7453250302387237781643) (lf 1466419) (lf 6241755165) (lf 3359079)) (node (lf 99516339626131) (lf 1679561) (lf 1630362445917274154) (lf 117657945423896)) (node (lf 120407194820755) (lf 14832738507) (lf 139104664330421) (lf 126457662455886)) (node (lf 1482921) (lf 14564368533) (lf 3309861) (lf 1482921))) (node (node (lf 43432789794823) (lf 7852171315) (lf 778327) (lf 3457393)) (node (lf 47832446984199) (lf 118210990497927) (lf 132507057873101) (lf 128653330300956)) (node (lf 121506840682645) (lf 13893157006) (lf 2072701) (lf 133055537627226)) (node (lf 401449) (lf 118761685926086) (lf 3391803) (lf 401449))))) (node (node (node (node (lf 9518817198302440800262) (lf 15637749927) (lf 5973401685) (lf 3375425)) (node (lf 113809185431691) (lf 16443154611) (lf 6376087583) (lf 3424627)) (node (lf 118207768879251) (lf 1035941177416278150) (lf 139104396091565) (lf 10603487262)) (node (lf 8117414157133615939732) (lf 647185) (lf 139104664527069) (lf 138553901154406))) (node (node (lf 11208417415) (lf 7315267629) (lf 1117012018962530504) (lf 3293515)) (node (lf 6493974569610265067656) (lf 8120623129) (lf 1612345848116068390) (lf 3359103)) (node (lf 84122774184073) (lf 50033081294923) (lf 203417436708914) (lf 15435874339)) (node (lf 10671546511) (lf 133605092925651) (lf 3326211) (lf 10671546511))) (node (node (lf 2885902347) (lf 401449) (lf 120960977617050) (lf 3490139)) (node (lf 14161191059) (lf 138551150149788) (lf 132506789404841) (lf 128652524994576)) (node (lf 2080595979) (lf 1053955576194228362) (lf 13724918087124272185396) (lf 13825065027)) (node (lf 88521357631633) (lf 7852433491) (lf 3490077) (lf 88521357631633))) (node (node (lf 112711552868493) (lf 7717937171) (lf 139103053766861) (lf 3309929)) (node (lf 1237015) (lf 47834058006599) (lf 1941613) (lf 133051108442136)) (node (lf 981870491076804746) (lf 15906480269) (lf 2039929) (lf 138552290541646)) (node (lf 6912548903) (lf 1761367) (lf 3359023) (lf 6912548903)))) (node (node (node (lf 9799024774) (lf 1044931881915957384) (lf 8120901717) (lf 3506497)) (node (lf 113810124955787) (lf 1098981675319574676) (lf 761945) (lf 3342709)) (node (lf 118207768879239) (lf 7047028807) (lf 1135037413930401964) (lf 117658348077086)) (node (lf 18144022454287) (lf 12396716463577138528272) (lf 139104597409980) (lf 138554169589866))) (node (node (lf 84122371432583) (lf 15906250925) (lf 51133398278219) (lf 3178833)) (node (lf 792721505079378056) (lf 991273) (lf 128108608413863) (lf 3473791)) (node (lf 720660063086346376) (lf 99740291179273090748661770) (lf 16443662515) (lf 16643981347)) (node (lf 2214846493) (lf 133604958691475) (lf 3514795) (lf 2214846493))) (node (node (lf 13624254603) (lf 7583703085) (lf 6241869909) (lf 3318163)) (node (lf 12013756563) (lf 401441) (lf 136905372803241) (lf 138548129792016)) (node (lf 6107127819) (lf 630859) (lf 136905641320661) (lf 15704342595)) (node (lf 88521290514576) (lf 7852433429) (lf 3473695) (lf 88521290514576))) (node (node (lf 1140973575) (lf 133602810945683) (lf 139103053652125) (lf 3457387)) (node (lf 47832447000599) (lf 56630151012359) (lf 68726792478765) (lf 10469269532)) (node (lf 10478164982626875817996) (lf 5302214671) (lf 1693419988130267224) (lf 131955757547606)) (node (lf 88859811120682653817520134) (lf 12617996333166656897046) (lf 3522863) (lf 88859811120682653817520134)))) (node (node (node (lf 4764852231) (lf 352267) (lf 8120901657) (lf 3195205)) (node (lf 927828394254614662) (lf 3691307031) (lf 1585318752055656480) (lf 3449251)) (node (lf 118208171532423) (lf 14564270279) (lf 16175169768) (lf 131951999451166)) (node (lf 10551960966121102983182) (lf 63228026200147) (lf 1139544861982818492) (lf 136355683172466))) (node (node (lf 110511187435657) (lf 3288686631) (lf 12765570287955625000986) (lf 3293523)) (node (lf 1812127763) (lf 21072592938) (lf 66528037642343) (lf 85771570872336)) (node (lf 972865490711134344) (lf 113813212455051) (lf 2007157) (lf 117659958689846)) (node (lf 2214846481) (lf 133605361344659) (lf 3293455) (lf 2214846481))) (node (node (lf 11476885643) (lf 132503030800529) (lf 8389369941) (lf 3490145)) (node (lf 1220629) (lf 680003) (lf 1925227) (lf 100065759117336)) (node (lf 120407194837147) (lf 630797) (lf 139104933028053) (lf 16912449603)) (node (lf 434221) (lf 14295916693) (lf 3195173) (lf 434221))) (node (node (lf 43432789794827) (lf 133052988022930) (lf 1135028616763637916) (lf 3342701)) (node (lf 30238650327047) (lf 127007486189767) (lf 13429788191944845393964) (lf 117658213859356)) (node (lf 121506572230805) (lf 13893189830) (lf 16712106200) (lf 126458467762266)) (node (lf 100066833784966) (lf 119311441748119) (lf 3522871) (lf 100066833784966)))) (node (node (node (lf 13355786375) (lf 1417261) (lf 119311441666201) (lf 3162439)) (node (lf 88520417992841) (lf 450613) (lf 1982698) (lf 3391869)) (node (lf 7895918115861830975622) (lf 14564270217) (lf 132506990739632) (lf 12214255651)) (node (lf 10805829783) (lf 63228026183699) (lf 3195139) (lf 10805829783))) (node (node (lf 1006739467) (lf 166029477330958) (lf 121510733373595) (lf 3424599)) (node (lf 5570256915) (lf 139100905971869) (lf 13282196222757367775272) (lf 113259361976336)) (node (lf 1946378259) (lf 120410416439435) (lf 68727329415253) (lf 131953610063926)) (node (lf 270365) (lf 1089990970819895442) (lf 3293463) (lf 270365))) (node (node (lf 86321394720907) (lf 3691421747) (lf 8389369885) (lf 3424615)) (node (lf 117108525670547) (lf 1745097) (lf 199018785882154) (lf 119856968712216)) (node (lf 120407194820747) (lf 15906480331) (lf 1135043461982863540) (lf 128656685744206)) (node (lf 1482925) (lf 16443482325) (lf 3326245) (lf 1482925))) (node (node (lf 5301723143) (lf 434197) (lf 778319) (lf 3482023)) (node (lf 84022336846697872777953286) (lf 127008023109831) (lf 132507057873069) (lf 131951865233436)) (node (lf 121506572181645) (lf 113813011087502) (lf 1711436585663037532) (lf 136354072559706)) (node (lf 7046832169) (lf 118761685926038) (lf 3473723) (lf 7046832169))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1d923cec3b107f9 0x128a3cfc793070a 0x74425247a185a6 0x1976354865c8f47) (w 0x181c3d2c6a90b91 0x197c34b85ea8f4f 0x1ea6029837a8bd7 0x1b923d5c6a90c0d)) (q (w 0x6523d6c793082e 0x16c430847af8296 0x1a5634b86948c23 0x841be460b8c16) (w 0x1ece20f82e28f63 0x15ba3dac6a90bcd 0x1a9c2cc47b7896e 0x1a41bd47b98b66))) (q (q (w 0x1ef635486a68f77 0x17ea3dfc5990ca2 0xe3435c45fb8d52 0x193c2ee47c18e2e) (w 0xb6c3e1c1d90c36 0x19862d686608f8b 0x1edc2cc87bd0d25 0x179e3d585e68f6f)) (q (w 0xdda3dec33d0885 0xbfc1bb47c785ca 0x1f2e02a837c8f93 0xdea3e6c33705c5) (w 0xcd41bd47cf80a2 0x1f4e2d885d28fa3 0x19ca3eac08b06f9 0xb6c27b86190d22)))) (q (q (q (w 0x1f5e0f5823a89ef 0xdf23ecc7b50cf5 0x115437f47db8046 0x1ac42cc47dd8ef6) (w 0x16642d886b28fbf 0x19fc2e745d38ba6 0xb941be47e18bda 0x1f96046837c8fc7)) (q (w 0x1da23f3c10f0801 0x65a3f4c47b08fa 0x1fb60dc87eb8296 0x1fbe23d84810e21) (w 0x17c23f8c2190479 0x76413485d50d32 0x1fce3f081968be3 0x145a3fac5fb0c0d))) (q (q (w 0x13ec27247f789f6 0x1fee210857a8ff3 0x194a3fec54d0a69 0x15ca3ffc69f0d42) (w 0x16cc34e4801899a 0x195e32c86569007 0x19fc31548058c1e 0x18b632c862c8c57)) (q (w 0x17222d5c5ab0be9 0x1a8430445c99006 0x1aa432145f58d3e 0x1802403c6511007) (w 0x1a842fe48098b5e 0x191a405c5cb0bfb 0x1ab42cc48099012 0x119c19984488d5b))))) (q (q (q (q (w 0x1ece20d87b2901b 0x203e007808f0eb5 0x8fc408c5ad0bd9 0x340b148138c1a) (w 0x97415c416382ca 0x18fe34b863e82cb 0x20561f885cd8b9a 0x1aba31dc6a90c75)) (q (w 0x17b62cc85ed0cfe 0x16c42f74817847e 0x1cdc15287728bdf 0x206e23382e29033) (w 0x207639b840b0e85 0x1a7a40fc63b0ca1 0x16bc2e848218d42 0x174621085768b5f))) (q (q (w 0x7642fc869b0bad 0x208e30a82da8bf3 0x16a60ec85a90bbd 0x9fe16d827f0f85) (w 0x15da2efc0cd088d 0x201416847c38a9a 0x20961d983fe900b 0x1912409c81305a1)) (q (w 0xbfc1be46458d42 0x20a62a68572904f 0x1daa415c62b0b9d 0x146a416c76f0986) (w 0x154049482f8a0a 0x662418c37d06ee 0xcfc2214815902a 0xb443d586a69067)))) (q (q (q (w 0x17e415946a78b32 0x11f4240870e8567 0x1eae14280e48bf3 0x66241ac4690309) (w 0xffa41bc23f0fc2 0x147241cc41b0752 0x1bea41dc203040e 0x1ac241ec713027a)) (q (w 0x174c0cc46b18cb2 0x210618e851c907f 0xc8a421c5ad0cf9 0x8cc2724845898a) (w 0x1aa433548478456 0x2126181837c8cd7 0xaea425c4b50a39 0xe44225484d8432))) (q (q (w 0x1f663ec8514909f 0x1a0a343c6970d0d 0x1aa630386838d52 0xdf2428c4e70a35) (w 0xe3436148538602 0x215e335869c90ab 0x166a42cc02906f9 0x1c2ea885b8d32)) (q (w 0x14e438d485d83b2 0x1a16350868490bf 0x902430c2430a35 0xc7c01c48638432) (w 0x219e152878c90cb 0xb4242fc85f0e39 0x9242f3c23d0bce 0x16742cd800690d3)))))) (q (q (q (q (q (w 0x167619f837a8b37 0x1ba22f4c6a10bd1 0xaea435c2a3054a 0x11fc3b147f58fea) (w 0x21be23f873490db 0x1d6a438c47f0ec9 0x180a439c47b08fe 0x139c2c245b18b62)) (q (w 0x21d622f85828c07 0x12a243bc2a30db9 0xcf41bf487983d6 0x21f619e837a90f7) (w 0xcf443fc47d0eb1 0x1d82440c47f0fd2 0x16b43064883871a 0x11fc240870c8b5b))) (q (q (w 0x22163f7833d0c1b 0x16322d6c5ad0cf9 0x1204369467d89f6 0x22262408708910f) (w 0x206a445c2650a55 0x2236221881b88c6 0x8f243fc47f10fd 0x19fc33747d98fb2)) (q (w 0x163233fc5ff0cdf 0xae2447c5930516 0x86426e489184ca 0x137433f82ba9127) (w 0x2256350866c8cff 0xada44bc1c90d81 0x131428b48998b62 0x17a62f4866c9137)))) (q (q (q (w 0xdac048847b101d 0x11ec3bb466d90e6 0x227623d8778901f 0x21c244fc3df0b25) (w 0x1a6431a48a1854a 0x188a451c6150c6b 0xcb430a86238d32 0xcf422548a585b6)) (q (w 0x92c12486c8914f 0x22ae27485849153 0x112a42bc8570b09 0x1a5c32f48ad8762) (w 0x8ec2f584a68cbf 0x9c01584028bd7 0x22be1ec82e28d2f 0xc1c458c31707fd))) (q (q (w 0x146c10584d49167 0xc0420148b58a2e 0xb8c1ec8446916f 0x22ee27388609173) (w 0xb8a45ec35d088d 0x841bc48bf87a6 0x16cc34e85849183 0x1c42d86148b67)) (q (w 0x98c42e461585b6 0xa2c2b2485b84be 0x12d42ba48c38b12 0x231e121851e918b) (w 0x1d7a464c3db0b19 0x201424b48cb88fe 0x11d41708476900b 0x11de1d883fe88eb))))) (q (q (q (q (w 0xdda3f3c7b30fcd 0x22c420148cd867a 0x22f645e844a9163 0x233e24580ed0329) (w 0x125a258c4b10939 0x191435547bf8f7e 0x234e2cc843511a3 0x185246ac47b08a6)) (q (w 0xaea46bc3270656 0x1641a348d99016 0x143a46dc4470886 0xad429548dd86c6) (w 0x16cc32148df89be 0xfe41f245b3886a 0x14dc2b743f987f6 0xc6c01d4643896a))) (q (q (w 0x130c28e48e1803e 0xe6c1c9861491c7 0x239e121884a91cb 0x147428b822f11b9) (w 0x23ae09e819491d3 0x23b617183a50689 0x10e2477c2ff0805 0x1643e748f188a6)) (q (w 0x201e40384968f9f 0x181431448f3886e 0x23d6003832f0b4e 0x23de30e838305b5) (w 0x21447cc05f0151 0x1664358864091f7 0x23f62e987ae8d63 0x166247fc653092d)))) (q (q (q (w 0x117c3df49018d56 0x241622987be9207 0x166434f86a10d55 0xb6a2bfc57f0d3f) (w 0x1a742c0461d8c3a 0x241e2fa85848d57 0x1902484c08706f5 0x1abc2cc46418cb2)) (q (w 0x242e2d886b28d5f 0x17da486c599057a 0xa41ff45f78c26 0x7043df461387fa) (w 0xdec0128376921f 0x22dc18088c09223 0x184c18383fc9183 0xddc48883089227))) (q (q (w 0x245e07d8194922b 0xfba358c6b107d9 0x15ea32ac6550c7e 0x186416d49198996) (w 0x246e26185728c33 0x139248ec54d0b19 0xcd448a491f8f52 0x248e29b85829243)) (q (w 0xb6a492c14b0871 0x7ec260461b8c36 0x146a0fdc4a30952 0x228c16d49278452) (w 0x24a621185769147 0x24ae25184b50a2d 0x1662323c6590c8d 0x249c272490b9216))))))) (q (q (q (q (q (q (w 0x24b625a84a2924f 0xae21f2c0e307c9 0xd0448f490b9216 0x24be19e8914923f) (w 0x23462cc88d1086d 0x145a498c2ff07f9 0x3143d549338986 0x19b633687ee8f57)) (q (w 0xcc2461c3df1185 0xb54197433185aa 0xcb616a832c865f 0xe8a134c1d504d1) (w 0xb5c1d043a385ae 0x7be0e881ee8743 0x20e2179c2d305e5 0xbdc4224839820e))) (q (q (w 0x1ebe24387ae908b 0x1fb2478c47b11e1 0x7542f847ed8902 0xace39782b28be3) (w 0x235a47ac2d511e9 0x11ec48248d785aa 0x239616b88e4920b 0x1a479c47b11e5)) (q (w 0x169c00345a58b4a 0x167e2cf80068b4f 0x1a2d0c5a1000d 0x17540ec40078b46) (w 0x17562eb81d88b47 0x7622ebc5d903b1 0x17740ec45d98bb6 0xb6e30b82da83b3)))) (q (q (q (w 0x17122ccc6b30b31 0x19642e345c58d42 0x176e34c861e8b8f 0x17822dcc6990b71) (w 0x1a6c32445dd8d32 0x167e34d859e8bc3 0xb6a2eac69b0ba9 0x1a442d042db8d36)) (q (w 0x175e34885d68b43 0x1a30bc6910c31 0x19e42ec40078cf2 0x16de32785b68bb3) (w 0x17022dfc64f0b7d 0x193c31345c18c9e 0x187e32786368c33 0x186a2d2c64f0b49))) (q (q (w 0x18142d3461b8c9e 0x181624589168b4f 0x8bc0ed84d50a39 0xd8c28d41db8a1e) (w 0x18de28288b48c4f 0x12ee25c84bb0f89 0xae2324c33b0891 0xccc48a464f827a)) (q (w 0xdcc41581968cb3 0x1a4602a83488cf3 0x143a34cc37d06ee 0x1a6e28b851d045e) (w 0x14362c882330a19 0x66407c80f30b4d 0x1ace2a7891a8d43 0xeea483c90705a1))))) (q (q (q (q (w 0x174c0ca4917819a 0x18e62d386388ba7 0x97449ac3910a69 0x24e615785f0926f) (w 0x23a249dc2150f89 0x90c48348e98986 0x130c28b851d09ce 0x131c1168258920f)) (q (w 0x141428b851b0b26 0x24fe1828402927b 0x160a1cfc39f11ad 0xca42d949418d3e) (w 0x21442c245b389d2 0x251629185829287 0x19d24a3c61b0ccd 0x12f233ac4f50c36))) (q (q (w 0x1f122eac5d50cca 0xbca4a4c4f309e2 0x16324a5c5a70c42 0x25362ab850d8a1a) (w 0x253e192813b0891 0xffa4a8c5570b19 0xa2c2c949538722 0x255e145856092ab)) (q (w 0x164a4acc0250805 0x20124abc58d12ae 0x228c1d0495b837e 0x228e19488d28743) (w 0xffa469c2010979 0x11bc171495d8216 0x25862c9895f88da 0xf924b1c4ab0a2d)))) (q (q (q (w 0x19da1f2c553074e 0xf6446449658b52 0xefa4b3c9571193 0x25a620083fd019a) (w 0x19cc27a496b85f6 0x19ce18c851689eb 0x15224b6c10b0801 0x7cc259496f8502)) (q (w 0x25be4b7856e92e3 0x236a4b9c2fb0965 0xe8a4bac4fb0a0a 0x25de1f683f10176) (w 0x11224bcc1570891 0x25f60ad897b8686 0x15ba4bfc157088d 0x192c23048d391a6))) (q (q (w 0xd84054464b8c2e 0x24fe08d893e9303 0xff24c1c5a90cd1 0x1ffc24b498585f6) (w 0x86a4c3c5830fff 0x56c456422b8456 0x83e01a820e9313 0x100232ac655092d)) (q (w 0x19cc1fe498b860a 0x263e18e87f6931b 0x163a4c6c4fb131a 0x36406a49918a5a) (w 0x112406883bc9327 0x265e1c883ec932b 0x25224ccc56b0b05 0x160c2a28543055e)))))) (q (q (q (q (q (w 0xb7c4b5499b8b0a 0x26761c8852892d7 0x255a4cfc3250891 0xd1c22449a18a0a) (w 0xef400680d11347 0x16a434749a591b6 0x26a610882b6934f 0x26ae234846505c5)) (q (w 0x24ca4d6c1171315 0xbf420049af89f6 0x26ce282858c9363 0x26d617d841d0801) (w 0x1efc4dbc4050aed 0x26ee26682e29373 0x26f620e841905c5 0xb8a4c5c11b1315))) (q (q (w 0x15ea4dfc4250846 0x13342bd49c18986 0x26564ca84429387 0x271628188470b25) (w 0xa724e3c159088d 0x15642ba49c984ba 0x1ab434385249397 0x273e1c8895c939b)) (q (w 0x158a4e8c4b5094d 0xb042c949d38516 0x15ea4ebc50313ab 0xd409b49d9899e) (w 0x2776114825893b7 0x277e26981dd0ac5 0x15da1cbc397073d 0x206c48e439f8aa2)))) (q (q (q (w 0x147e12a851e93c3 0x6524f1c2330b21 0xd7c22149e581d6 0x119c48e49e786c6) (w 0xec44f389bc93d3 0x163a4f4c9bd13d2 0x141448e49eb8a0e 0xcd41bb49ed85c6)) (q (w 0x10d419287c693df 0x27c631d880307da 0x15d24f9c4fd05c5 0x196417149f58a6e) (w 0xc5c48a49f78846 0xf443de49f986ee 0x27f6199899493f7 0x1094211833505c5))) (q (q (w 0x188416c82f293ff 0x12405b85a711ea 0xfb421a84370036 0xd041bb42d987de) (w 0xc043d884008c43 0x28062ab85768f63 0xcba501c08706fd 0xdda311c8230c46)) (q (w 0x94c2d44a05867e 0x25364a682e2940f 0xb8a4fec2e113f9 0x11224a8c81b12a2) (w 0x6c1794a099356 0xb62179c3ef07da 0xbd44b442d98732 0x23242134a0b85be))))) (q (q (q (q (w 0x27ea506c4fb131e 0xbdc1bb49fb87b2 0x284619e87c8941f 0x11ca509c5390b05) (w 0x93c5034a1585be 0x285e07d8198940f 0x17c24f8c39913e1 0x1a342a34a1984f6)) (q (w 0x1a41be4a1b8c36 0x287e1ae88ae943b 0x10e23e3c33d0f8d 0x151a510c7df0c8e) (w 0xd041bd49a7934e 0xed408a83fe8683 0x28961af85169447 0x1a6a513c4c30f92))) (q (q (w 0xffa514c2e3099a 0xb744904a2b876a 0x263c46482e29243 0x1a441be48c989f6) (w 0x109a348c2ff0f92 0x1eba516c2dd05c2 0xbd434c4a2f81f6 0xd7c0ed4a3185ba)) (q (w 0x28ce141827283b7 0x22d2512ca250d35 0x13ec28d41db83b6 0x28de1ae88be946b) (w 0x194431d880305b1 0x186c34642d9892e 0x28e619684d88c77 0x12ca51dc3ad088d)))) (q (q (q (w 0xedc4e34a3d83ea 0x7d418184b2938f 0x29061e883be947f 0xbfc20080cd1261) (w 0x291610184b29487 0x291e06880c911dd 0xb324d0c2e11341 0x80c0fb4a49853a)) (q (w 0x292e26585748407 0xfba526c2f906f9 0x1ecc4b64a4f8732 0x29460a981a892db) (w 0xaea529c39907d9 0xbd41fe4a559012 0x263c34c4a578762 0x15da52cc2dd062e))) (q (q (w 0xd8c2c74a5b8ab2 0x297e2aa858e94bb 0x145a530c5b10575 0x1632531c2e306c6) (w 0x299628285170ae2 0x25222b1c3db0ac5 0x18724a4c5450a86 0x50421b4a678712)) (q (w 0x9c066800e94d3 0x29b6180840094d7 0x2012537c38d0d75 0xe1439a4a7188a6) (w 0x273e4e7843694e7 0x8941ab83cb04fd 0x8960b7816d03fa 0x1cfa13fc153001d)))))))) (q (q (q (q (q (q (q (w 0xe1c35d43cb870a 0x29de0468a6e94eb 0xecc20183750895 0x29ee158874294f3) (w 0x1b5a53bca7714e5 0x1d0c40e84170216 0xc04220837e94fb 0x29cc39f4a7f916e)) (q (w 0x9fe0aa827e9503 0x17c2537ca6f0e7d 0x51c2d34a83817a 0xa042c14a858286) (w 0x91412385a2950f 0x1fd63fa82d09513 0x2a2e0a281490b49 0x762546c45512b5))) (q (q (w 0x80a547c245048e 0x115447942038046 0x12c629084b091e7 0x2a4622480d10885) (w 0x2052549c2bf0b21 0xf4448b481581da 0x18ee31d896e922f 0x238254ac7cf001d)) (q (w 0x238605480ad0412 0x2a5e0c480c30315 0x22c54cc087001d 0x2a760648a949537) (w 0x203454fc2f705c5 0x18343e485f8901b 0x2a8e064800e9543 0xde6180808b06f1)))) (q (q (q (w 0x14dc2fd869d10e9 0x127410885350576 0xc043ea487589ca 0x2a9640d84468fab) (w 0x2a9e08a811b001d 0x128424d4aa98bf2 0x15ec4ef85769557 0x2ab61d8849c93bf)) (q (w 0x21d2557c7ef0bf2 0xffc1ec82e313ce 0x1f3c00780c9019e 0x233417a89ab0dda) (w 0x1ef4460844b0276 0x1c745558885155e 0x12843f7860d0bf2 0x233417a888c90eb))) (q (q (w 0x18342fc8885155a 0x175c312488d8fde 0x2aae158871a9183 0x128443a888d0935) (w 0x2aa4153888890eb 0x1ecc477871b110e 0x221424f4887937a 0xec4443879c910b)) (q (w 0x1fbc199833f110a 0x183443a871305fe 0x21d43898aa10bf2 0x290420045f98902) (w 0x1fbe065800e8c1b 0xc1a43ac4ef0b01 0x22cc2014885862e 0x22e2444c3b3110f))))) (q (q (q (q (w 0x44c007488d917a 0x1b7a45cc1171167 0x108436f4aa18546 0x2aa615282a30efe) (w 0x1ce41be81a70802 0xd7c1bd4aad8596 0x2aa439c4aaf916a 0x5540d44aa98596)) (q (w 0xa34336800f01ca 0x257409983d5018e 0xa8c2bb86df0216 0x2ab418082cb0e72) (w 0x17e443987e91552 0xb2c39c82a50efe 0x70436f466d8bf2 0x6f60de82d08fd3))) (q (q (w 0x19b2554c0d90265 0xf44200466d88f6 0x2122556c301116e 0x22c44464ab18122) (w 0x17a426e4ab387fe 0x2ad610c85e68bd3 0x12ca0d2c1a50bf1 0xd8c24e82e3063a)) (q (w 0x21aa55bc44909ca 0x2adc19c896d137a 0x17e410882191196 0x9242f383a50762) (w 0x1afc20184010386 0x19b40448023004a 0x21bc23e875900d2 0x11fc2fc81a50596)))) (q (q (q (w 0xbec55b84009573 0x13941b1849d05c6 0x70c43482191196 0x15402986bf0892) (w 0xe941d9800f010a 0x11f43ac80690cda 0x2ae423f85f9034a 0x21c43fd86da90d3)) (q (w 0x7dc10382a50546 0x21bc23f847d0eb2 0x81c1d88868840f 0x17e41658ab91566) (w 0x11f423f87590cda 0x6962fc81a7034a 0x17e2103c8b30db9 0x2440074869834e))) (q (q (w 0x22ce2fc81a5011e 0xb4430386830a55 0xedc3b882650492 0x1cdc1ba844b0722) (w 0xcf455a876c86eb 0xdd4360824906ee 0xb2c53c86c10386 0x11f433688b302ba)) (q (w 0x17e40d2808d00d2 0x21dc39b41a590d2 0x100400f813686eb 0xa9436d88710842) (w 0x3c53f886f0546 0x6a40af82cb08fe 0x21a62fc81a50cda 0x7c17c89f7026d)))))) (q (q (q (q (q (w 0x206443b837d0606 0x6a40af800f10fe 0xb2c23e87370cda 0xb9425448718bf2) (w 0x69443488709167 0x21fc0d2885890d3 0x19b443f859d001e 0x3a438c869034a)) (q (w 0x27de08b88cb8b3a 0x11fc53cc2a30db5 0x6944fb886f0216 0x17e443881190cda) (w 0xbec171486990d2 0x44c081837490e3 0x21a40ae82cb0352 0x11f433685f9034a))) (q (q (w 0x7b40f3885c834b 0x6940ce85f883cf 0x163c1b1847286eb 0x139c272466d8b22) (w 0x6940cf85f890d3 0xecc42988ca94ff 0x2ade36f88cb9566 0xccc17182f512d9)) (q (w 0x215455983a506f6 0x67c1518ab70392 0x11ec1ba81a50bf2 0x1ce408989f690ab) (w 0x17e4165885508f6 0x2ade19f800e93ef 0x215439c89f71195 0x17e41ba82cb08f6)))) (q (q (q (w 0x27de342852890ab 0x1b0a55cc5ef0475 0x11ec36f4abb88f6 0x2afe0cf81a4957b) (w 0xdf2560c47b0e71 0x11ec3bd43f587ea 0x10841518abc9587 0x215456182e3155e)) (q (w 0x22c41658ac1104e 0x21aa557c5f907ea 0x2b04557841b0832 0x2af2557c5f90596) (w 0x9241518abb0392 0x17e40d281ab05a2 0xa9423d877e9577 0x197425384b50ae6))) (q (q (w 0x7ac1ea8abb0c0e 0x90c25a85ea8cbb 0x227428d85170432 0xb8c1bd833506be) (w 0x100417282f50cba 0x203c0f58aaf07fe 0x17e41658ac1104e 0x137a2f5c8551586)) (q (w 0x67c2f5465d864a 0x232a2f5c5f9034a 0xdd61ba85eb14fe 0x17ae18e83190801) (w 0x92435f81c914f1 0x15dc21086da901f 0x14a429b88a10546 0x181c16846838d06))))) (q (q (q (q (w 0x994407868310ab 0xb2c43781ab08fe 0x2acc1d8886d0722 0x21cc2fc81a5033a) (w 0x6762fc8abf06ea 0x15da1bac58913a5 0x94442447f8a6e 0x129a341c40307fe)) (q (w 0x924168480f861a 0x17e40d0819c90db 0x22041bd419d834a 0x482437c19d10fe) (w 0x137a090c009001a 0xef2439c6070cd6 0x225c43b488187a6 0x6940d582d10492))) (q (q (w 0x6742fc82cb0e6e 0x21bc3b6821910e6 0x21fc0d0837b064a 0x6762fc81a5033a) (w 0x68617183ab1549 0x69634d831906f9 0xada0cec47d0339 0x24b42b9447d84be)) (q (w 0x1a6e18c83088bf3 0x145a437c3170611 0x92c3ec4873899a 0x1cc04086b88fb3) (w 0x1c3403886be90ef 0x20441f487790ee 0x221607d83ee90ff 0x1c3244bc0650161)))) (q (q (q (w 0xe143c1489d870a 0x4f437a48a18eba 0x4f437f48cb8e1a 0x227438b492d8e2e) (w 0x1e0c175837293a7 0x92c28a4a798ec2 0x226644c859894ff 0xb2557c51b0e7d)) (q (w 0xf4c1dd4abb8606 0x158644f85608777 0x157a44fc9e30b19 0xe1c441455f8ac2) (w 0x114c22a87048ac3 0x278e1c2877a9107 0x105c3684abd8eb6 0x105c36f4abf8e06))) (q (q (w 0x13ec28c4ac18efe 0x2b161da88869587 0xd1a563c3850d91 0x1b6a564c44b117a) (w 0x117c3c04acb870a 0x163a441c8830df2 0xbac39a4acd8a9a 0xcac19388e4959f)) (q (w 0x2b4629b89348657 0x15862b08ac70d7d 0x163a563c15b0891 0xbac0fd4ad38582) (w 0x2b56045800e83f7 0x78256bc4b70a29 0x2b6e12a8ad984ae 0x19f256ec0370261))))))) (q (q (q (q (q (q (w 0x14624aac4fb12aa 0x1640b045198986 0x2b86343852a95bf 0x163a571c19d121d) (w 0x296c0f04ae589f6 0x19f424d4ae793b2 0x2a32574c4c30ae2 0x1bb4171850510c2)) (q (w 0x206c4af83d90e22 0x1014266819d15d2 0x153424f486195ce 0x218643087f70aea) (w 0x18f2573c3290871 0x2c183463d9042 0x29c2574c3bf12d2 0x119c2c64a71833a))) (q (q (w 0x8f402082ba95d7 0x1ed610c87b50bf6 0x1c42576c21909b5 0x6743584aef88a6) (w 0x2bce1c2871695e3 0x1c6a57ac4c90af5 0x2be63848af7854a 0x100257dc05902d1)) (q (w 0x77c164429b8536 0xb042cb42c7858e 0x50451042c992be 0x102c20686e88b2f) (w 0x2bf620b86dc9443 0xa1c29880d304ed 0x288457e87728a63 0xff418c891295fb)))) (q (q (q (w 0x2c061c286e495ff 0x1c3a197c8c1065d 0x126438c48c18222 0x69616e81a49607) (w 0x1472582c34906f5 0x6b44f24b07899e 0xff418c857a835b 0x6e40e186b893cb)) (q (w 0x2c2e07081389613 0x35c12e8537051d 0x20840b682b90b06 0x233206bc5c50bfa) (w 0x1574171428f85ee 0x2c364df8b0a8abb 0x2c3e0818109001d 0xd9c03282c30b25))) (q (q (w 0xc7419081389623 0xfdc48b4b1389aa 0xdd61ef8374922f 0x2212492c4871249) (w 0x120c52748858916 0xf9620d83e4949f 0x285a3f5c4870fd5 0x12043ef4a178916)) (q (w 0x279620e89e4962b 0x188a1d0c2d70741 0xb7432c462385aa 0x79e0e881e68cb3) (w 0x1a8240ac48b1029 0x19c588448b8916 0xb6623d82d880cf 0x294a1f2c46d07c9))))) (q (q (q (q (w 0x107450546a18906 0x294e23d8a8c9417 0x19a451c4851145 0x120c4f8406786ca) (w 0x256601089588907 0x27c6004800b02c1 0x129a546c44d088d 0xbac3c34b1185d6)) (q (w 0xc1c2004b178ece 0x2c6e1c2875c9633 0x6860d0881b0c91 0x293225fc983097d) (w 0xba447246498122 0x2c7614585749307 0x2c7e3b885390ee9 0x2442590c32909bd))) (q (q (w 0x141c28d4b23867a 0x2c9e190803a964b 0x27aa460c8c10da5 0x1e422afc5070abe) (w 0x1d0a4f5c7950a72 0xf7c4ef4b298a72 0x2cae1d8861293bf 0x2cb62cf85bb01fd)) (q (w 0x2522597c9230aed 0x281c30e4b318716 0x100c18b88ae9667 0x4443694b3587fe) (w 0x2a361c88a8c966f 0x160a59cc69f1425 0x1a74568c43715a2 0x2cee3ef87b90c8e)))) (q (q (q (w 0x147259eca8d0a51 0xbac3864b3f898e 0x1c6424c87149683 0x15d42b1857a9687) (w 0x15c02d88ac8ac7 0xf9c08b8206968b 0x2d2609e86f8968f 0x1fc25a5c1970fd6)) (q (w 0x15d22f4c2190bd2 0x86433f4b4d8a9a 0x251e4a384c08cff 0x184a5a4c14b1691) (w 0x3ac36e4b4f917e 0x86439e4b5181f6 0x5040a586ec96a7 0x1b5c076873696ab))) (q (q (w 0x1f843f54b5196a2 0xc9426e47e1847a 0x2ae42cc4b5789ce 0x1e125acc1eb1573) (w 0x2aca5adc74303d6 0xc743ce4b5d8762 0xcfc57f431d8632 0x14d425580cb001e)) (q (w 0x287c1ef8b2b0f3a 0x2d74456831d05c6 0xc761d88447117a 0xdca33cc48d0cf1) (w 0x6b25afc2eb0102 0x92c16841ad827a 0x2d8e131829896c3 0xd940c34b65816e)))))) (q (q (q (q (q (w 0x13f44df4b678306 0x26da5b4c57b1266 0x82412d49b78a6e 0x2b212dc0ad0152) (w 0x65a11ac235045e 0xb425b5c14b00e2 0x2dbe3528b6d8c22 0x18725b8c4570c35)) (q (w 0x2dc25b9c45b08ae 0xc4c2b74b7188b6 0x80425f4b758826 0x7ba25fc5150716) (w 0x5611d823d002a 0x116c22b83851149 0x2084455838b08a6 0x60a452c2d10c12))) (q (q (w 0x1a443e4b7780be 0x2dee19f890896f3 0x13da5bec08b1091 0x271c37b435986b2) (w 0x1134229845f0ed2 0x281e5038a6689ef 0x2a42533c66f09b5 0x24440074b7f867a)) (q (w 0x1efa5c0c44902b6 0x2e0e3dc869d1332 0xaac1c185a916e6 0xaec4a784de970b) (w 0x166a4a7c5fb0cd6 0x90c3534b87828e 0x2e2e26185749713 0x147227ac5d709e9)))) (q (q (q (w 0x16622ebc76f105a 0x52c4784a6194c2 0x2e36192833d0ed2 0x1da422684f71701) (w 0xcd42724b8188a6 0x13925c8c4fd171f 0x24ca5c9c4fd0672 0x2df455b4b9589ce)) (q (w 0x20843228ad0972f 0x2e66262851c95a3 0x18445cdc19d0b31 0x2e7e1218b9d85a2) (w 0x18525d0c0f70b35 0xf3c05a80130622 0x125c2c18357007e 0x5bc0b68197032a))) (q (q (w 0x171c2d786570d3a 0x117c15c86010bf6 0x2b0a01fc481027a 0x134428e40b5898e) (w 0x52c224876882db 0x115453443578276 0x13461e3854a879f 0x152e14182870b21)) (q (w 0x14724cec5371339 0x14dc33e4ba3899a 0x2e9e1ee818a974b 0x179a5d4c54d0b21) (w 0x85c2cd4bab8102 0x1bdc19e8978975b 0x1134229845f0ed2 0x145c17289d092f3))))) (q (q (q (q (w 0x27fc27249d186fa 0x92c11d82110aee 0x1b0404689d10ede 0x26e40e081c30dba) (w 0x16142c184e70a6e 0x1a742cc85ef12f2 0x2746356865f0f72 0x1294254830f0981)) (q (w 0xa7c2d4830f8cd2 0x92c260c247048a 0x1ab432f81eb0d4e 0x98c5b2890a8cd3) (w 0x21724ffc5990bee 0xa7c10b821300fe 0x17bc11d823f0542 0xb3c0f589ff0b32))) (q (q (w 0x1d244e887590cd2 0x1dac0f585670e46 0x5c42584a68cd3 0x2a24020876f0b36) (w 0xaec12082430496 0x1db410c823b08fa 0x16c432f89ff0cd2 0x7ac2cc86ad0bde)) (q (w 0x19a639187490ed6 0x1a9c121824b0bad 0x1f444df85769097 0x2344bc85830a6e) (w 0x70c36081c10dba 0x1dbc4168b6892f3 0x25e43ac83850942 0x70436e87b90d3a)))) (q (q (q (w 0x1dd433484a11096 0x17bc149823a905b 0x2bb2425c8990b32 0x1dbc28c897989ce) (w 0x86442582430496 0x240444a882d0eda 0x67440c87750cd2 0xb8a334c2cd0e6e)) (q (w 0x20b628d884106c6 0x168c425c143170d 0x2d960788ba093a3 0x85c0f481e510b5) (w 0x86444c4b698426 0x15d425a84a4970f 0x1ab432f81eb0a9a 0x2b0c3b74ba18e6e))) (q (q (w 0x129c121824b096a 0x1694009801b047e 0x1db410b821303b2 0x9945c382b70532) (w 0xa8414f8ba10ee2 0x17f42f785f70cbe 0x24042cc86ad13fe 0x7ac0ce87230e92)) (q (w 0x27fe33488190e6e 0x90c12585190edd 0x86426d823b09ce 0x22542f784990eda) (w 0x136e3b589010b32 0xa4c5c384990ed9 0x6743b584db0e6e 0x149c268852a89b7))))))))) (q (q (q (q (q (q (q (q (w 0xa8414f85a90d1e 0x1a1415b821309a3 0x1dc413289010bfa 0x15f439b872309b6) (w 0x20642b3819d0cd2 0x14f429344db93fe 0x1d42d2466983b2 0x84c11d468f80f6)) (q (w 0x1dae5a8870e8e6f 0x2b4240cc3d91059 0x136a416c4530296 0xb2c38749ff8596) (w 0x2b461228b849587 0x24bc0ed4b858d4e 0x1dbc5b8830b1702 0x1d24353824b151e))) (q (q (w 0x1da422f86f70e46 0x1dcc0ce8b8308a6 0x2e5c5c04ba18eea 0x117c37b82490d82) (w 0x1a9c27b84530ed2 0x6745c182ab1742 0x1dd43b9870f0372 0x1b065b88a8e89ef)) (q (w 0x1d2427b8b850eb1 0x6e40ce82af0e46 0xb2c3ba87730e1e 0x2dd45b944f789b6) (w 0x1a742c082270b52 0x2ce43dc86a70d26 0x67439187490372 0x2c7c56187710ee6)))) (q (q (q (w 0x1dcc15782ab09ee 0x20b227bc77509b6 0x270a0b2c14b02ca 0x8ea416c92f13f2) (w 0x79e2f881e7048e 0x24be114822f09c9 0x13a43da88a509b9 0xb44303866b0432)) (q (w 0x14244dd47b58496 0xada284c51b0a3a 0x9f433a88a58432 0xd541e48a1b03ae) (w 0x17ec41085850b06 0x29c430386090622 0x28624ddc45305a2 0x2c7e15d82b7017a))) (q (q (w 0x2b2491c9231371 0x2e3441649b980c6 0x2a141778372905b 0x65c1ab88f7064a) (w 0x1da441687590102 0x1134229845b08ae 0x1f4c31686471246 0x1ee42cc87df0d3a)) (q (w 0x1dbc5cf85d70942 0x1dd40ce87230e92 0x2e722ebc70f09ee 0x175e2eb87598496) (w 0x137c226832506ad 0x16c444a89230576 0x1ee42cc89010d3a 0x86427b8775033a))))) (q (q (q (q (w 0x27fc38785d70eda 0x13de0dc8ac286af 0x3a1abc4db06ae 0x2e2428d45d7820a) (w 0x248e27d882d833a 0x82c3fb49ff86ae 0x2dd60f1829c9587 0x27fe4ff87590edd)) (q (w 0x1ee45c0c60716c1 0x25964b284f8970b 0x2bb426f835109f1 0xaec09f85f089f3) (w 0x19bc27c413f856e 0x1bdc33b813f0bfe 0x1c8c13c82bf0b52 0x8642be84db0522))) (q (q (w 0x141445f413f8a42 0x4fc29a858f0b22 0x2cfc0f0826d0aaa 0x2c945cc851109b6) (w 0x90c1238245093e 0x4fe24d876d173a 0x27fc09f8b850edd 0x258209fc357033a)) (q (w 0x10942bd43579136 0x225426f44258992 0x13dc09f44f99202 0x27cc28d413f89b6) (w 0x17fe04087ea89ef 0x224a33bc68f151d 0xa9437846f78652 0x186c1aa85848e47)))) (q (q (q (w 0x1cfa3b6c29f151e 0x160a449c1e1099e 0xe143c448bf88a6 0x27fe175887892c3) (w 0x168a583c257160d 0x8b428c4b89853e 0x101c30a45198466 0xe25c6c3830702)) (q (w 0x114c4a040398642 0x1e541c287669283 0x2e8658086da972f 0x29ee4358a7b0dad) (w 0xf9c5a880ef0da5 0x2ec60408198975f 0x10da5c7c501171d 0x205a1f4c64707d2))) (q (q (w 0xfa42e9481783d6 0xfba1f4c7bf0fbe 0x1efc2e986410862 0x1cc2f344318fbe) (w 0x133c28b4bb38492 0x1b3415286ba976b 0x2ee61688249176f 0x1b0a5ddc3850f25)) (q (w 0x1eaa5dec6cf08a6 0x2bbc38e43e387c6 0x117422c861c8f57 0x1d2c451874e95df) (w 0x2fc2cd4bbf85ae 0x1e41b78439086a 0x52c1f44bc180fe 0x2f1612e890a9787)))))) (q (q (q (q (q (w 0x2f1e3ad81410de9 0x1faa5e4c30d12ed 0x1a9c53085af0472 0xaea5e5c14b0fbe) (w 0x183c30082d10472 0x1da407d87388c1f 0x26e612a89b88ed3 0x19145e6c34f0871)) (q (w 0x96a5e7c4511202 0x18c0544bd18a0a 0x22c0fa8aba97a7 0x2a255dc02f021a) (w 0x18c0c44bd582ea 0x17c04380a897af 0x2f6e11680ac97b3 0x2f760718841084d))) (q (q (w 0x2f7e004800b02d1 0x2f5a5f0c0650309 0x2a5c57d4bd78582 0x38c0c24a9786d2) (w 0x3840974be388ca 0x38415f818697cb 0x56c0ac800e97cf 0x1e6c2298bc297d3)) (q (w 0x8643c64beb8efe 0x4062dd810097db 0x16ee28182c11599 0x2dca5f7c0e10265) (w 0x95c59f4bf18706 0x2a2c07985d2967f 0x5b2545c07b0d1e 0x17740f7416d84ae)))) (q (q (q (w 0xa042c045dd9512 0x2a5e54b818897e7 0x2a25fac2651215 0x70c35b4bf7824e) (w 0xe5c21b4bf9837e 0x7ac58843978872 0xf641f081309623 0x2ff617584a897f7)) (q (w 0x1d825ffc0430b49 0x1c0a600c75f09d2 0xa943b247238e46 0x1a744a14c038e6a) (w 0xe1437f4c058f72 0x30260718132980f 0x6fc37a4c0b8846 0x9941cc852a981b))) (q (q (w 0x30460df86a6981f 0x1f16392874b0f89 0x61247cc03711f1 0x2c92609c2c50462) (w 0x1840534b25845a 0x239260ac12b137e 0x1e403f83810706 0x169c5e7861c91cb)) (q (w 0x305e03a807b0326 0xfc41f680bb1659 0xfbc4c183f0965b 0x187425c896e9307) (w 0x2a2c2d3844f0d1a 0x64407989050f7e 0x102c03d80751306 0x1ab431f87b90d26))))) (q (q (q (q (w 0x1efc0c78bcc8323 0x2404322819108a2 0x7ac252418f8816 0x1c6c09e884c8323) (w 0x2941b4496f8e06 0x260e10c8788814b 0x23aa545c7eb0e39 0x1a744554bcd8362)) (q (w 0x306e0e086e49833 0x30760dc81c10da5 0x10c620680ed0861 0x1d9260fc2eb0f05) (w 0xe14610c6db082e 0x17fc3bd4c238f5a 0x1bac20b879a984b 0x1bd422f8766984f))) (q (q (w 0x30ae5b586ce9853 0x30b63ca845f0dfd 0x1612611cc23092d 0x18ea617c7671802) (w 0x2a2c3c0463b879a 0x30c60a587809517 0xdf255fcbcd157d 0xb842154c33810e)) (q (w 0x25be4b7878c986b 0x1c0a61bc33f0f91 0x1d54397879b007e 0x30ee10c878e9873) (w 0x1d6a61ec2ff0801 0x6540408c3f8296 0xc5c2154c418332 0x18ea621c3ff0806)))) (q (q (q (w 0x1edc34983890716 0x18ee25b87b90f7e 0x30e2015c02b03f1 0x1be261cc7030362) (w 0x15fa622c8eb0f5e 0x1fcc11e457f89d2 0x1b94206876e8fe7 0x311e29c87b6881b)) (q (w 0x2c9a624c15f16b9 0x42c5a34b27841a 0x2ebe1488bae968f 0x2f321e7c47b079d) (w 0x12245af44818902 0x157e0ef855e8913 0xfa5afc1d516d1 0x75442d403f8362))) (q (q (w 0x1236246887e90b7 0x59243fc4851781 0x1214573416588f6 0x121e2438b6a95cf) (w 0x2502284c2550a11 0x4a460a447b88f6 0xe5e24283968253 0xef41e982e11345)) (q (w 0xb8434c43bd9592 0x2564012860c890b 0x23ce0a088f28c1b 0x1dd24a0cb410e25) (w 0x18a419647758816 0x18a61c686c6865b 0x200c15c893714d1 0xec422149378bf6))))))) (q (q (q (q (q (q (w 0x26164c282e29347 0x21324a9c40512a5 0x21360a585cb0bfa 0x1c5c38d87b70e25) (w 0x2da63f887149683 0x2dae3c9840b0edd 0x2c2426c84d0bfd 0xf6c6214bc180c6)) (q (w 0x288c13881150a6a 0x4544124bcd876a 0x81610281f8904b 0x307211dc24b0475) (w 0xac43724c158596 0xb2c60e8b851897 0x1c64623871c989b 0x2a3c3534c478e26))) (q (q (w 0x311a627c7bf16e2 0x311e5c281b90596 0x31460dc82cb0e2d 0x27ac2b784b9189e) (w 0x1cac3a887950f06 0x1ee434982ab188e 0x314e24a8b84988f 0xb4450982610d81)) (q (w 0x1e4438b85290372 0x1cac3a8879513d6 0xffc1c882cb18a6 0x102c209813f0222) (w 0x1a743428c47080a 0x31343dc89010c0e 0x1edc5988ad68a53 0x19ec25b87a10f46)))) (q (q (q (w 0x1ede356865f0f72 0x1c724f5c2cb0e25 0x27ac15787b70596 0x1ede1258b850372) (w 0x28224f5c0870681 0x260c1a18b3182b6 0x313c58f800f0616 0x1dec1238245138e)) (q (w 0x1a9c155844d0dfe 0x14843df8903120a 0x16642d887510e56 0x1edc3ca829118a2) (w 0x311e62987b78a52 0x1dec629c56b08f5 0xffc1d88c470f2a 0x1014205813f0222))) (q (q (w 0x14a662685290f6e 0x19523dbc1cb16ed 0x112c2248391089a 0xdc4af8bd68cab) (w 0x17c04380a904b6 0x307458486ed113a 0x6ac0df81b90596 0x4ba44ec529170a)) (q (w 0x7825bbc0d90396 0x2f5c0c38c47857e 0x36401a803712be 0x2c24376810516ee) (w 0x6ac00782cb183a 0x22745c281bf0372 0xffc09f489d8a52 0x1652626c4050816))))) (q (q (q (q (w 0x96c116803712be 0x2b5c27380ad0152 0x2d0429b87b90cf6 0x307458481630e26) (w 0x6e40d5824b0596 0x1440268529170a 0x56c3764595913a 0x6e40df85950596)) (q (w 0x165644e8b85092a 0x10e421b83c70c45 0x1bb40ac87108cf7 0x85c10c867b001e) (w 0xe241c5864714c2 0x2d043ef8493070a 0x4ec24a85950596 0x22745c281b9037e))) (q (q (w 0x16c44c182ba8b2b 0x27ac33dc14b0b32 0x309424387610d92 0x1f7c2d7877b113b) (w 0x1e244c184de95af 0x29825a0c3250686 0x1bfc0cb8c110472 0x1124235892d18ab)) (q (w 0xb2c38b8ad71682 0x1f7c48085af112a 0x1c5a294c5950a52 0x16bc3bd82cb113a) (w 0x315438b489d8fbe 0x16bc44e815f02b6 0x1654294813b0fbe 0x12e418684a28a53)))) (q (q (q (w 0x24942278c170973 0x2f3c33d84d711ea 0x1fb40a5807b00ea 0xb2c38b8c2511fa) (w 0x2cc3a8872b0ef6 0x197c3ef86470b5e 0x260c27c467b8d5a 0xb943b088cd0f12)) (q (w 0xecc09f83ed0912 0x112422383250722 0x190431687bf089a 0xecc626489d8fbe) (w 0x22743d68b6b0bae 0x3c33d82cb0e2e 0x5740a987dc8cf7 0x18bc25c838e8f5b))) (q (q (w 0x20403d80750b36 0x1eb438b819700e2 0x1efc2d7865f06a6 0x1d4439587df0d5a) (w 0x344626813b0166 0x14a4007867b0192 0x165462885950f06 0x44455f86d28973)) (q (w 0x1ebc560452981ce 0x165607381110da6 0x19ee07385d31181 0x60a44ec3a70a69) (w 0x6e437648c18396 0x6e438648f5837e 0x2b5e2358446957f 0x4ba5a0c1b90e25)))))) (q (q (q (q (q (w 0x2a2432c13310ca 0x1ac1c74c25806e 0x7640098bfe98ab 0x12e45c2879297ff) (w 0xf0c13d8b3298af 0x1efc5e7890b0716 0x11546088141079e 0x10da599c7df0c8e)) (q (w 0x1f7c32387bf12a6 0x1dca4a9c5d301ce 0xb2c38d43e987d2 0x12e625c8c570372) (w 0xefc16f83d11631 0x315e0ea852a9633 0x165202dc05b0f51 0x2c6444345958232))) (q (q (w 0x1c740c78a8a8f53 0x2c6631b82e2831f 0x114c4cc4a319462 0x266648287b90d3a) (w 0x1d5c39882cb031d 0x30ac4f58766831f 0x16bc165871d0bfe 0x1d5e4cc849b0fbe)) (q (w 0x113433e86430fed 0x190e35687bf0d2a 0x1004339891f060d 0x102c20b813f0b2a) (w 0x1f7c32185af080a 0x126c25c875709f6 0x25e64bc858c8eaf 0x24142d7818f0f0d)))) (q (q (q (w 0x102c321840b0fbe 0x126c25c813f0a42 0x13f445a418f893a 0x288c5e687b3083e) (w 0x126c24e800f031e 0x22d20c7c7570972 0x1a641bb82dd06be 0x313c30f8bc88eaf)) (q (w 0x1a9c22b82ab151e 0x1f7c320840b0f7e 0xabc1228a829333 0x1a9c5c382bb0556) (w 0x1e0432187790432 0x1d2c2cc85b11332 0x2a0e20585210e4a 0x1d2c25d880f0f89))) (q (q (w 0x2a0c09f47c58e4a 0x8dc3e2480f8522 0x115c1228247163e 0x1ab432f86a70556) (w 0x1efc1a985990b62 0x190e321849a8f8b 0x148414887c50f02 0x2dc42c147c58eee)) (q (w 0x1a9c1558a8f0ad6 0x15ae20987b90d3a 0x1de412180810fe1 0xbd43fb851d0eb6) (w 0xb2c58c87110bd6 0x10041d3856b0f02 0x101420b8595189a 0x16642d785ef0f8a))))) (q (q (q (q (w 0x203c392874b0fbe 0x63e0c7849d0972 0x1b022b5c539130d 0x1c9c3c382d10556) (w 0x112c1a1800e8b2b 0x1014205813f104a 0x1f1641d81f88d83 0x111c626846b0a51)) (q (w 0x105e205813f082e 0x1474294c24305a1 0xc5c18d8134901f 0x4fc1758594904b) (w 0x1c844cc459585a6 0x165455b82d3162e 0x181c32083ed061a 0x10b43dc87df0f7e))) (q (q (w 0xedc1d8813f0816 0x148422384490722 0x126a4ccc18f093a 0x102c09f83b10d82) (w 0x11340c7849d0f7e 0x102c32146c19332 0x1b0422383b1027e 0x190e25c818f093a)) (q (w 0xec41ff8119082d 0x16bc202840b027e 0x190c22687df0f7e 0x105e0c7849d0d82) (w 0xa722f8c2210be1 0x190e06480cf0f8a 0x19ea360c8250611 0x16544cb467b8562)))) (q (q (q (w 0x113461484430706 0x16643df863f0c22 0xd0409f840b0d5a 0xf6443e89128b2b) (w 0xec4221847905be 0x139427d84fd0b2a 0x164028805702b6 0x126c25c8417001e)) (q (w 0x12e4321818f093a 0x70435a418f882e 0x2b9c38644178386 0x2f449c45958e2a) (w 0x8645c384ef14c2 0x7b412287368c87 0xbac1c18b2d0cea 0x190c38a89eb0e1a))) (q (q (w 0x16142a2854306aa 0x1a743d5871d08f6 0x17bc356863f0f72 0x1c44205803d0b32) (w 0x24d2321c7070e16 0x2b6c1f6826d0aaa 0x27ac386851b05d6 0x6e4321849b09f6)) (q (w 0x1444148813f0816 0x30740928b090a42 0x190e5a086ad0c7e 0xc941c88909110d) (w 0x1ad622988f1086e 0x8645c384ef03cd 0x7b417784a883cf 0xe441c1843511ae)))))))) (q (q (q (q (q (q (q (w 0x1c544f588870e1a 0x5342a2854303ce 0x1c7435a847b0b0a 0x1ee434e85210f56) (w 0x16642f786ad0cbe 0x1c4401e89010c8a 0x228a01ec7070e16 0x1c341c881e78926)) (q (w 0x1c4438a8a31110e 0x2c642f587f68d6b 0xf41f286b50f8b 0x3c32181110372) (w 0x2c2460e84b90522 0x63c1658b4111ea 0xc940a7843a904b 0x1c342de8377000e))) (q (q (w 0x6e4388870701fe 0xb4c17282f105d6 0x4fc20583ed07de 0x36406a8391076a) (w 0x20940598271020a 0x1ab4480863f0c8a 0x307447a8b41024a 0x12740c782910596)) (q (w 0xf943fc86b4904b 0x190c08881b9007a 0xa440078afb00ae 0x23d45848c1d0972) (w 0x4ba01ec18f1682 0x324061829d040a 0xb2c60e803d019e 0x63c0d5849d104a)))) (q (q (q (w 0xbac502870c807b 0xd0c24d40c385ca 0x1ac2321c44b040b 0x4fc20581b90186) (w 0x2d0432183910762 0x9c408289928187 0x1274061800f076e 0xf416588f5183a)) (q (w 0xb2c47a8be9031e 0x126a01ec18f007a 0x17fc366876513d6 0x6e43ef85af090e) (w 0x3c3bf82cb0e36 0x17f40b240c3807a 0x1b3412486a682cb 0x8dc5fe418f96f6))) (q (q (w 0x9145ae8b1f0ee6 0x2ec435380e703fa 0x197c2d8818f0eca 0x1f7c35685990b5e) (w 0x127406185210372 0xb2c38d87850522 0x2c62061c03d001e 0x305c06a830b075e)) (q (w 0x1ba438187ed01b2 0x115422785af01ce 0x1f7c47e8beb0862 0x1d54397877307d2) (w 0x1dfc0a580b30372 0x2c6406d8564831f 0x22c41ee8bcd0a6a 0xed408a8a2301aa))))) (q (q (q (q (w 0x127413884b9031e 0xf4165871b0186 0x1f7c316848881b7 0x2d720c7c7850ee6) (w 0x1d940c783dd822a 0x112c24d8325067a 0x1c6c24e80db076e 0x30e061803d0596)) (q (w 0x127206dc8cd093d 0x24420c7c87b0606 0x24bc10d43e98666 0x22da243c51b09ca) (w 0x12260058aad077e 0x2442306c00b0c19 0x14cc14e4643866a 0x1ac62a9889c8d4f))) (q (q (w 0x1ad617a87cb06ed 0x28ea3b9c33b0885 0xd7c4ca47cb82ba 0x45444447f985c2) (w 0x21ee18c8306904b 0x3a1a0c08f0681 0x1dcc46d48899486 0x236c1a184428ee7)) (q (w 0x1dae5d7876a913b 0xc8c41d801d03ed 0x1a4200ec4c50966 0x15da0fbc7c906ba) (w 0x1ec408e432393be 0xb841d588da823b 0x235e04781a89077 0x28aa478c2a50e7d)))) (q (q (q (w 0x241a449098226 0x126c558800e926b 0x265e5e382ba932b 0x1e724bdc15f12f5) (w 0x82c4ee499990e2 0x126448949dd8a2e 0x1d9c573878093bf 0x842004a058f1e)) (q (w 0x228c38a4a2b804a 0x10da518c7110e1a 0x2b8a51dc19d0296 0xc1a521c6df1582) (w 0x70c35f4a839456 0x2c5e0e186c2956f 0x2bca596c1c30d8d 0x6e43884af38372))) (q (q (w 0x2f260dc8714975f 0x17a25e6caf3157d 0x7043714beb8496 0xf1c27789a6982f) (w 0x22fc2c281fd0e56 0x10d45388a871156 0x208432888030652 0xf1e0ce84970ca6)) (q (w 0x29c24d3c3851835 0x30a63b3875b157e 0x2cea615c19d0f7d 0x26ea59dc19d178a) (w 0x1b6c35f82b10492 0x26ee3a381c5038e 0x8d4626c085001d 0x146c1b1850f169e)))))) (q (q (q (q (q (w 0x90c12486bf0a1f 0x1d6c4dd8909173a 0x26ee290851108ea 0x2d3e16e82df08e1) (w 0x2fbc0f049bb9376 0x2424287825704aa 0x2adc0e086db0216 0x2d3c23a89bb0356)) (q (w 0x160c1218b6e9377 0x15dc1b185370a36 0x29ec1ff83d308e2 0x71422682cb033e) (w 0x8645d9419f88ea 0x1bda5b7c7790d86 0x146c36384e710ae 0x2dbc5ce82430492))) (q (q (w 0x86426f4857889a 0x2ece3358b6f8652 0x143e4848b4f0a1d 0x67c4dd8857173e) (w 0x215e0e18bb6833f 0x1a742c185370aee 0x313e2268b2d1766 0x29ec0f0810b17dd)) (q (w 0x1a742c185370aee 0x95c12a8bef8f72 0xb2c627850f18b3 0x6ac4dd8475089a) (w 0x31624ddc19d033e 0x2c5c165850f033a 0x11340cf81ab1376 0xe44451419f88ea)))) (q (q (q (w 0x13944ee851a8a1f 0xf4c51b847106c6 0xd8c41649bb969e 0x2d3c4ef83d308e2) (w 0x95c5f749dd833e 0xd744dd851b125e 0x277c1e9847106c6 0x2d3c23a844d0596)) (q (w 0x6744ee81ab033e 0x8441218b58833f 0xe444ae86ea925f 0xb2c3a288a30546) (w 0x1d9c3c0844d0f1e 0x24bc3c349bb833e 0xd8c24c84e50a36 0x277c1e98a3708e2))) (q (q (w 0x2d3c4dd82cb0e8a 0x2cea0cfc19d033e 0x91c568492f8296 0x1c1c386871b173a) (w 0x2f2c4ddc19d0e16 0x126c0cf88e9033a 0x277e0ce8b8293bb 0x2b4612182191755)) (q (w 0x6740f585ed0481 0x1dfc483849a9707 0x277622689dd13be 0x2eae0ce844d1809) (w 0xe861c184ed0741 0xb34088850f07fd 0x2afc2268715183a 0x27740dc819f13ba))))) (q (q (q (q (w 0x13b60cf89dd175e 0xe041c18a871435 0x11ec48288210792 0x782287c19d1202) (w 0x147428d84cf09fe 0x26ec2b3850e93bb 0x1484226870b0e1a 0x143e0cf844d125e)) (q (w 0x1614497c4e71169 0x67422689011042 0x2eac1cf8ada9377 0x13b424c8b4f1376) (w 0x13b60cf850f1612 0x2cba1b7c36f1249 0x143e0ce89011042 0x1dfa4ddc25503c1))) (q (q (w 0x13b45d789df0a1e 0x1612276c19f089a 0x20840a685430742 0x24045188b3b08f6) (w 0xe860ce87150a42 0x29560a58a551475 0x2eae0a5819d12a5 0x2a2a5f7c3631169)) (q (w 0x24043e9864506de 0x67438e87810b32 0x1c743b3844d0372 0x1cd20cfc4ed033e) (w 0x6742d9436f8596 0x16ce1c1899a89db 0x266e39487890f1a 0x1c5c3c9895d1895)))) (q (q (q (w 0x266c45184e90722 0x52c6178bbf0b0a 0x6744808b3b1042 0x2a2e0cf8abd089a) (w 0x6a2602ca3b1461 0x42c0e284011506 0xcba541c7171896 0xe0c4a4432f8e42)) (q (w 0x2522625c7271293 0xcbc62584b70f46 0x244c1c8843505aa 0x13c42798545029e) (w 0x52c54182af033a 0x2cec2c285830276 0x197c48088210c8a 0x12643cf819d0d5a))) (q (q (w 0x67c2268475169e 0x16ca197ca8b09ae 0x1d2c22689011042 0x1dec0ce875b0e4a) (w 0xcbc0cf84b78efe 0xcbc226850e865f 0x13c60b285ca865f 0x67e0cf832f172d)) (q (w 0x90c61482cb1805 0x30ba197c4051032 0x67c226832f0d3e 0x1cf2197c19d0932) (w 0x1fc4279c78d054a 0x71408581a900d2 0xe8438d450f8596 0x17bc09d814b0a1e))))))) (q (q (q (q (q (q (w 0x6741f385991676 0x143e34e88be8743 0x126423a844d0741 0x90c1978b4f0856) (w 0xe860cf83d91032 0x22544108b6f1335 0xe840ce8901177e 0xcbe24c844d065e)) (q (w 0xb2c1d0c2a50e71 0x20641218805175e 0x6743bf8405089a 0xcbc3ad89e30a8b) (w 0x7043ff432f833e 0x16660ce86db185e 0xf1c5d98c191835 0x16644f189610a42))) (q (q (w 0xcbc2b3842111d2 0x67c202844d0932 0xf1e4518960865f 0x21404483b5001d) (w 0x4ec55b81a90d06 0x6742268b3b0f7e 0x23fa2ccc1c50216 0x16643868abf02ca)) (q (w 0x13922ccc19d089a 0x19d4042821f0436 0x16141c181a90d92 0x208409d81c30a86) (w 0x2cec3df847b0ea2 0x67426b83851202 0x42c45a8bbb080a 0xf64215844d038a)))) (q (q (q (w 0x24040b287168a87 0x150c0ce88b5070a 0xd8c1a684050b32 0x150e1ec842b06ba) (w 0x126c2a188b5096d 0x11c41b18b4f08ea 0x11d6197819f07b2 0x206225bc32f0935)) (q (w 0xa8c1b745438486 0x2d6436b436f8db6 0x139416582430422 0x269c0ce86e11032) (w 0x108420289050382 0x11d425b842106de 0x11c41b1835d065e 0x1dea197c19f07b2))) (q (q (w 0x90c40c836f8496 0xcbc36f81c1100a 0x11d42108405089a 0x1efa197c19d033e) (w 0x11d4210832f183a 0x6740cf8405089a 0x11d61528744865f 0x249225bc79b0596)) (q (w 0x16660ce81b9100e 0xca42cc84b70e39 0x12de3c087670f1e 0x12641c288b50f29) (w 0x1d9c202844d096e 0xf642388363169e 0x1baa25bc32f033e 0x10142268421121e))))) (q (q (q (q (w 0x674197819f096e 0x1d9415886da833f 0x228c53486fc865f 0x6744808645033a) (w 0x12cc14d801c896f 0x311200ec4c505f6 0xe4438a83ff01ce 0x19145aa84b715ce)) (q (w 0x6743ef85af1202 0x166617e87e68537 0xe443008647079d 0xcbc10c895d0576) (w 0x1d6c5e386f50ebe 0x19d60ce87b88b67 0xe4425b8c110df1 0x189c1218a7b12ba))) (q (q (w 0x29ea341c19d089a 0x1a0c23983d312ba 0x257a2d9c5b30596 0x67c2d9801d803a) (w 0x1a0e48786da8b67 0x16cc24d469f9842 0x1d840df8b328b67 0x1d1c390875b0dea)) (q (w 0x195c61147b9833a 0x12da3ffc19d0fbe 0x1ee43ff895d0722 0x301a3ffc7b913c6) (w 0x24043228ae70282 0x257460b4807833a 0x201e25b88070722 0x201c47fc1bf0df1)))) (q (q (q (w 0x1bd23dcc7b90ffe 0x1ee23ffc75b079e 0x1a7a3dcc5b3089a 0x11344af82fb12da) (w 0xf1a34fc19d08de 0x11b44c28391089a 0x290a1e3c69f08de 0xf1c4af82fb12da)) (q (w 0x1ee423785b3089a 0x2e143b043c7833e 0xbf462645b3833a 0x1b6c085896d0352) (w 0x16cc0d58ab70382 0x240432284370276 0x674237844d12be 0xf1e1e3849a8d3f))) (q (q (w 0x2d543868abf12a5 0x23d414d47b9833a 0x1ee622687b90537 0x20bc2398bc50d61) (w 0x1c440df8b4915a2 0x1ee43ad86f90ef2 0x1ac61e3819f033a 0x1bd455f8b330ec1)) (q (w 0xa6c0ce87470e42 0xf1c22686b1157a 0xa6c00e849a8537 0x44439c401d833e) (w 0x72c01b82a5026e 0x1efc56083870d86 0x6744af877f089a 0xe444c2849a8d63)))))) (q (q (q (q (q (w 0x6744808645180a 0x67c236846f089a 0x7455e829b078e 0x3640838130803b) (w 0x2f1c4e7832e8537 0x19ec57c432f833a 0xffc07388fd0e36 0x240432284370722)) (q (w 0xf1e0ce8b5507ce 0x29a41c28b190dfd 0xf4c4808645065e 0x67422689130722) (w 0x10de16e8a14865f 0x1b7c08587c513c5 0xcbc3ad877f0562 0x126421b891307a6))) (q (q (w 0x278a197c19f003a 0xcbc1e3875b1632 0x126421b891307a6 0xcbe00e819f089a) (w 0xf1e0858037026d 0x248c6118561038a 0x67422687df0cae 0x67c197801d12be)) (q (w 0x248c5d589d28cf7 0x1f1615585a28f73 0x11343dc86b10eb5 0x74197867b033e) (w 0x19ee08d89b0865f 0x244c5f783d308e5 0x1ffa358c499086e 0x1f7c3238a69180e)))) (q (q (q (w 0x244c1c888ff033a 0x11343588499086e 0x105a358c01d065e 0x78410482570272) (w 0x264415f81810582 0x13ec171898d146a 0x606236846f0356 0x69c20b805f11c1)) (q (w 0xff4309895d040e 0x1ee60d583e707fe 0xe143ffc8f10f25 0x7043dc83910d3e) (w 0x1ac40c082cb1212 0x2f3400e819f065e 0x7419786b10302 0xf1c5d7401d833e))) (q (q (w 0x257c00e87e9162e 0xcbc0d5819f0d62 0x29fa00ec19f0f86 0x2c2c13941818b5a) (w 0xf644b18b18865f 0x303425b83910806 0x11cc1b184050f7e 0x10dc215810b089a)) (q (w 0x67400e819f07b2 0x7420287bf11ea 0x2fba1e3c19d089a 0x1512215c4370932) (w 0xf64239842b078e 0x2b8c36d43c7803a 0x1ecc60b82191642 0x225422684050f7e))))) (q (q (q (q (w 0x67c237819d1202 0x290a215c3c7003a 0x11bc464842b0f66 0x740cf844d078e) (w 0x10ae0df86fe878f 0x6743df8c0d070a 0x1e241258a52886f 0x113421b44b78dfa)) (q (w 0x10de00e83c7080a 0x1efc60d83850d05 0x11343d9819d080a 0x10dc23783c7003a) (w 0x24cc24d43c7833e 0xf1c1ec847306c6 0x2ecc4cb4437803a 0x86432d86510b62))) (q (q (w 0x125c4d38c0c8a8b 0x151425b45ad833a 0x108420284370b5a 0x10de226801d078e) (w 0x201225bc141126d 0x101437c81bb0a86 0xf1c21086df089a 0x20141b7819d003a)) (q (w 0x6ec202844d06df 0x10dc21086df0df2 0x257c0ce801d078e 0x741e3841d033e) (w 0x6a40d58804886f 0x96410d808500ae 0xe4448b8a5510c2 0x78410882830a6a)))) (q (q (q (w 0x133c27288470486 0x153420287f7146a 0x67425b4057833a 0x92c0e08804896f) (w 0x194425b86d10dfe 0x153420280570b5a 0xdba02bc19d0842 0x1b7c37c81bb080a)) (q (w 0xd8c1ae80570842 0x15341ec866d08e6 0xf1c226819f086e 0x10744af819d003a) (w 0x760cf801d078e 0x15e37282a30e7d 0x1aea0cfc5f516c1 0x17b20ddc6c503d6))) (q (q (w 0x6e457c436f833a 0x10de0dc8a30878f 0x15ea25bc32912c1 0x12dc1b945438956) (w 0x67c45544b7833a 0xf4c1ec8912833f 0x16b6152879e8a8b 0x17b63c181eb0e7d)) (q (w 0x1e4a2fac19d0d59 0x6e438d466d854a 0x1a7e0dc87088d07 0x652356c19d11a1) (w 0x6740cc4195833a 0xfb60ce83ec8333 0x65a24bc19d092d 0x6740cd4197833a)))))))))) (q (q (q (q (q (w 0x10e60ce84388337 0xfc221ac19d0869 0x6741f943f1833a 0xfbe0ce83ee87e7) (w 0xdca21dc19d0875 0x67441f4373833a 0x1be60ce88368d63 0x23aa3dcc19d1009)) (q (w 0x67448047bf833a 0x1f7e0ce87de900b 0x2432357c19d0d5d 0x6744bb4807833a) (w 0x174e0ce85d2906f 0x29e2179c19d05e5 0x67444c483f833a 0x165e0ce85969133))) (q (q (w 0x2732468c19d14d1 0x6744ad48eb833a 0x24060ce8b4a91e3 0x242a486c19d1671) (w 0x6740d6490b833a 0x243e0ce8b86835b 0x2ae227cc19d09f1 0x6745e14917833a)) (q (w 0x205e0ce8816926f 0x29824a4c19d179d 0x6746114953833a 0x25860ce8c1092b7) (w 0x10c24bbc19d1795 0x6745fa4431833a 0x18ee0ce863a930b 0x15fa3f9c19d0fe5)))) (q (q (q (w 0x674620457f833a 0x240e0ce89029323 0xf22b5c19d0ad5 0x6744c3403d833a) (w 0x12e60ce84b8930f 0x2ec247ec19d11f9 0x67432a4997833a 0x266e0ce8b328cab)) (q (w 0xfc2061c19d0185 0x1dac384419d8c82 0xdf443b476b96a2 0xca42f4487780d2) (w 0x13fe27f89268bd3 0x1832493c5cd07e5 0x17c0c2460d8042 0x104420a861c9363))) (q (q (w 0x10563d381968823 0xa723d3c11b14d9 0x65a298c5770a62 0x2fc30a49cd827a) (w 0xac29849cf878a 0x2dcc5f985a893c7 0x10044f183fe942b 0x7cc263820e93c7)) (q (w 0x24cc11788e283e7 0x169414f81d8841f 0x7940f48213042e 0x7962f7823f047a) (w 0x614521c09b16ed 0x21040984a5581b2 0x2952534c03714c3 0x29a606c8a6912be))))) (q (q (q (w 0x1e6452a844d1285 0x1e4433a869d14d2 0x2e6c0f282430496 0x2cc0a981a900d2) (w 0xb2c3a0872d0ea6 0x6fc38081c30d96 0x1c640d581c10dce 0x22462649438372)) (q (w 0x5e60bc80a894ab 0x3c0178bd5025d 0x250c52a81a902aa 0x6fc38081c30d96) (w 0x6e438c81c10dce 0xa943cb49438356 0xdd4054812b0aee 0x5545fb81850306))) (q (w 0x42452a800f00be 0xb2c3a089430206 0x1c6437387010d96 0x6e40e081bf0386) (w 0x6e78356 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14794586003383372562438),(10,91284746525816695933976616),(14,1094496220117393614),(21,126457193234599),(28,1049431081818857606),(30,1117019163707097209),(31,4611983283492867006493),(43,131953610391664),(45,13892935819),(51,1139523417747366029),(82,71334740848004539675189385),(90,9335137998015349260457),(97,1117019163707261062),(107,1032498818955813392053042389018),(109,133055605498054),(128,118477903405421912725274630),(142,534855084371860353594118299794),(144,963870386017198219),(148,616559730283776518244101374091),(159,1753174),(177,119857371906203),(178,1878134643665625119),(182,132504641413265),(188,66799055198962212339302536),(192,176479200444520),(199,8929282597998270988423),(200,196819561537591),(202,1288047087694594070),(203,1288047087694594062),(204,1288047087694561294),(205,1288046537603203086),(206,1932092624492609558),(207,563012083009683488),(208,9335146996416430424203),(210,9298244509316563935374),(214,1288059732078338073),(221,1035927979517337616),(222,175925081907217),(236,1819482839713120290),(237,76171477306278366437531848),(242,130868655191225707889049614),(243,481935193411280929),(247,10847144912192706764806),(249,72846303851798961763590289),(251,8634116679520659103951),(253,891425031574052344717751476296),(257,100067437764751),(258,126458535698571),(259,48060409819999336426815512),(263,136905372786861),(274,47189460052423139534505818849506730010),(277,12684976266),(282,1067448230181216398),(285,166033839439910),(301,8855211862487154671756),(308,11289920813158069854226),(319,87421711769734),(327,1058472920723611849),(333,65289927079803932852248712),(345,74957828277907669257617432),(355,16912982172),(356,9335151509361906786461),(364,156547503123609431374476603121202731696160),(365,1769960838145835074),(377,846849518089030855946956030024),(391,123323642009942486707142694),(398,1094502817254269082),(401,623997044361407791259945992392),(405,225331384349031170059056463878),(406,15052948530999511834634),(407,534845109700731785034201186440),(408,12175328519691929477130),(416,129206509101195),(427,9335137998565105172637),(428,307042076882487431396084695084),(439,303),(441,1504245711217672206),(442,134706416558269),(444,968387732895309959),(459,7017998476881165118530817162952710),(463,136905506881717),(464,119858982232154),(465,12470512453668838203410),(477,995415378779332754),(478,599233709255209296722970951818),(483,136351656951841),(485,131953609793590),(487,190221619183645),(494,8966104026351018393747),(497,134702188167317),(498,9335146994218279608473),(500,120410416455815),(502,1540279456911474758),(503,1540279456911474710),(504,1540279456911376406),(505,1540278906820018198),(506,977399330801049742),(508,73752592532275843088703636),(518,1080981568514555993),(520,1837517581335412761),(522,1445673074652561422),(523,10201727009),(530,136904701452441),(533,131951865233441),(536,409875396994261017),(538,1558296054712647754),(539,70730204155700334916419617),(540,1558296054712582170),(541,1558295504352788506),(570,138550679928953),(571,1094495120471548054),(573,8389558363),(574,172627016982570),(575,16711876725),(576,157232243384342),(577,124829228345221518832894039),(578,1053962173868007622),(579,1085497268340605066),(580,8929206034605582499975),(581,8296213655892576140887563882840074),(582,43432857034774),(587,193520221224992),(600,13356032115),(603,100954161428869262558674958),(604,1117024664419754118),(605,2454431560583041301546289728946210),(607,7464223873909382567507512227364898),(608,886401340035455289215431262242),(616,916113110199325978817133379618),(621,14362787926),(630,37783101309053563839332431),(632,1292666692107460639),(633,136355146809450),(634,277331515939561726010775109666),(635,1085496717041270960),(636,7181254698),(639,132506923385005),(644,1121528812594897041),(646,9335151511563212128460),(647,226507784880219),(652,1121528813870096557),(655,1085497268139040913),(660,21476286496),(664,9187451442237627744406),(673,136904701575367),(674,8486497687635838484680),(677,139102986346675),(686,1139545409590984885),(687,9335169527061702738093),(688,16107815056),(689,1135044011537268916),(693,4612231017210393067552),(703,563013732679901276),(714,856725236946700783730016108570),(715,50583642390557),(716,968386083560824967),(717,14351864145614343323654),(718,120410415939723),(719,14499438098204019736582),(720,14647012050793696149510),(721,1747425245675192354),(722,14942159955973048975366),(723,15089733908562725388294),(724,1842000837849972770),(725,3449143),(726,136355549659191),(727,3514655),(728,3547451),(729,131955220398112),(731,3318031),(732,3186967),(733,9335174031210683146397),(735,3318039),(736,3318043),(738,3416349),(739,3514653),(740,3121439),(742,2810143),(744,136905573982361),(745,17594266632214),(746,277330306866150144393414508578),(747,824242854582894726),(748,1805972040831008802),(749,3187015),(750,252556090431464455613664477190),(751,990912324880752787),(752,3219805),(755,26391097901070),(756,3984978655114472849422),(757,128107534688406),(758,1080990366620844071),(759,3547439),(760,282266651374322594358569009170),(762,420),(763,3547447),(764,13208990287238169157702),(765,3383611),(766,3416379),(767,1288079526508888095),(769,208923115102300),(770,10551929453568162258970),(773,3088705),(774,1089990971020664967),(775,235297636040719),(776,3547457),(777,118761685926023),(778,207996898847144967019859886086),(779,1787975236655317058),(780,3318091),(781,1824004033674281026),(782,1837514832556392514),(783,3318099),(784,129206509420683),(785,32039633624114613744893962),(787,132505983885488),(788,128652525052010),(789,3481935),(790,3514703),(794,3187027),(795,9335169526511208865992),(796,12507189738243388162054),(797,307045703955184262901943255072),(798,3121495),(799,3449175),(800,3514711),(801,129206509478023),(802,3416411),(803,3514715),(804,113812943659143),(805,307037240588872625725987373084),(807,172626681258013),(810,66196141802109452939427862),(811,3514721),(812,1035948325181448397),(814,199025228603434),(815,3449191),(816,3481959),(820,1000367381845531622602755604514),(821,3383659),(822,136355548889143),(823,3481963),(825,132506990485703),(826,413),(827,19949194705720122695368719),(828,23879015370781403396653070),(829,972895730502393991),(830,1139544862318485724),(831,59380809154586),(833,136350046027809),(834,3416435),(835,3449203),(839,14942159955973921456143),(840,8634116677871190270156),(842,3449209),(843,118211594215559),(844,1053962173465329862),(845,1049465171377447046),(847,100066161770529),(848,12618090910408166268998),(851,1094490720210043030),(852,3039553),(853,226507784880236),(854,50583642456090),(855,424),(856,17594266599438),(857,9187573055923462799573),(858,118211393167499),(864,69521130730605173787492486),(883,16241279009),(891,1630362445917413455),(892,1771058585456223633422),(913,136351656935452),(923,166029477388326),(939,74962293200719308108980422),(940,925728),(948,8043744286519219970071),(949,963870386419859479),(950,7707625162205849334604995238436898),(953,8634067138824709456011),(954,1135024762164027481),(974,1094495120471548102),(975,136355549659256),(976,196819561537603),(977,196819561537571),(978,3383583),(979,972895730905047175),(980,599232500292500697545736077446),(981,1135026963468754974),(982,8855153312943353757789),(983,1288079523354763286),(984,118761685901447),(985,119311441690777),(986,563012083009470496),(987,56825306493165181198278795),(988,50583440850976),(989,13893189647),(990,1058466873409683663),(991,1288047087694618646),(992,131951999713310),(993,139104933011672),(994,1747463178826350626),(995,129207314800711),(996,127008023109834),(997,990912328840241299),(998,954876934080757899),(999,13892804747),(1000,129206509478030),(1001,3547423),(1002,118211392708743),(1003,1360143716006101034),(1004,508966138500431886),(1005,113812742398087),(1006,1080983767806247005),(1007,428),(1008,3357523617289144098830),(1009,13892698183),(1010,113812742332561),(1011,968386083359498375),(1012,119856968712225),(1013,1288079523354763278),(1014,157236269932558),(1015,98416425255046),(1016,166033436835854),(1017,1771076599854733148174),(1018,26391097901082),(1019,139104396075240),(1020,8929291605748087439565),(1021,136904768675993),(1022,1139547611231568050),(1023,136355549462640),(1024,1121530463808848073),(1025,3383643),(1026,416),(1027,3355787290),(1028,2842939),(1029,2580767),(1030,76473081472792229632860314),(1031,175938035580960),(1032,3481903),(1033,26390829465614),(1034,26599578080260235488075790),(1035,56628540211214),(1036,132505983983792),(1037,139103053766856),(1038,1117010367546597430),(1039,2892119),(1040,3416445),(1041,1747442840008982594),(1042,69521315270132644193656966),(1043,127008023109774),(1044,1139547611231748312),(1045,2744607),(1046,16175169568),(1047,139104395829424),(1048,932353985121222790),(1049,990912328639307915),(1050,66196252509633430609363084),(1051,846853145309220565352855535686),(1052,118211795427475),(1053,8966171583096624423118),(1054,1035914786183626779),(1055,827016490278240978391219650574),(1056,132505715417264),(1057,3481969),(1058,8892371093803075444872),(1059,129206173802669),(1060,127007485706375),(1061,14351864145615215878150),(1062,481935193209569311),(1063,120410080493651),(1064,16174678125),(1065,118211392684167),(1066,27649245216),(1067,136351656837153),(1068,113809588076679),(1069,19949305395197262369472518),(1070,163423802844818827630396653574),(1071,9298275992726473170974),(1072,9335174030106943537182),(1073,166033436753934),(1074,50780788071051228687237254),(1075,136355146186807),(1076,129206173646957),(1077,16644243511),(1078,21475098641),(1079,1035947225669755014),(1080,1040449725651321031),(1081,136905372827849),(1082,1711436585663029293),(1083,108862255529999),(1084,196819494158391),(1085,1049465170840576134),(1086,129207314800782),(1087,963221926042033299858917703695),(1088,1089992620221554834),(1089,138553096110173),(1090,12617969311018801094687),(1091,8486470663288824971398),(1092,8523368657784717525126),(1093,203417369329719),(1094,986407629500252314),(1095,139104060407989),(1096,172631043530778),(1097,75264229273503114548084790),(1098,3416427),(1099,7563957791726800871560),(1100,409642),(1101,132506990731465),(1102,8117553796213143863435),(1103,139104597278893),(1104,131956832059494),(1105,481935743771099215),(1106,21073059890),(1107,1058466323049865370),(1108,16107307057),(1109,1711436585461702748),(1110,1094495120404332698),(1111,121510599164104),(1112,118211594494102),(1113,196825936879654),(1114,1117025214578606280),(1115,968389382498336903),(1116,118208171532426),(1117,16174129201),(1118,120410617782426),(1119,208915598835803),(1120,56825306493165181198278796),(1121,136355885326525),(1122,16712106089),(1123,132506990739505),(1124,1139543212648243404),(1125,927828395126538267),(1126,129207314800838),(1127,10551929440923711389721),(1128,1558296054712647709),(1129,931039717331005828323848421448),(1130,68725584314442),(1131,7637672709877644050571),(1132,19260588058),(1133,8634067138824709456076),(1134,1135037413930541228),(1135,111838994275035350898917403),(1136,7342524800849396482188),(1137,136905372786864),(1138,3357699280217754058767),(1139,16174096433),(1140,9298280541963685781725),(1141,7785570386),(1142,64987548258139110620332170),(1143,1040449725517127830),(1144,50583440850973),(1145,409875950105526301),(1146,10604478497),(1147,1837514832757751874),(1148,60754426100887966954143883),(1149,5903674262249203130504),(1150,50029926801430),(1151,119857237147681),(1152,10552519480644684996622),(1153,68725382578205),(1154,68725584363552),(1155,9187564043219535364128),(1156,1094493471136538771),(1157,409626),(1158,68727597850716),(1159,876594),(1160,13893189767),(1161,8486475169637500305608),(1162,1035945575932575944),(1163,3221569574),(1164,136904701575337),(1165,1121530463808970968),(1166,1139547611231781084),(1167,129758144356491),(1168,1058472370632253645),(1169,139104396075040),(1170,1558296054712582175),(1171,1292580927314640918),(1172,136905573965977),(1173,1612421173588320326),(1174,1080950782457413659),(1175,1117025214175707245),(1176,1040450275608510671),(1177,136905372827879),(1178,1053962173263995015),(1179,414381199335882783),(1180,36574212144214308915871762),(1181,2170425824489575880339273030107170),(1182,9335137995815588044944),(1183,1040449725516931207),(1184,8486430102296889712670),(1186,14020088509200773832755),(1187,297139463225635075226660782120),(1188,6107537434),(1189,2068998919981883390543564107759622),(1190,76473745650166570851860680),(1191,1860107607080788010),(1192,9335174027361318961352),(1193,344090),(1194,1139543212648267957),(1195,9335169527061367455956),(1196,118211594018951),(1197,106394622792125097779626016),(1198,972895731106177177),(1199,139103053611165),(1200,393245),(1201,132506990731463),(1202,307042983687456028022492430370),(1203,9335169527061367455961),(1204,8929206035155875692742),(1205,8929264583050610270409),(1206,968386083359547545),(1207,11585672299650651226232),(1208,1044962120432017577),(1209,1044962121573015718),(1210,76473450488742895968469198),(1211,6107168799),(1212,1630442169705398379),(1213,1058466873409265803),(1214,1058466873409249419),(1215,990912328638914717),(1216,7564079388915934544008),(1217,131957099724843),(1218,7717969946),(1219,563013731270459424),(1220,8966104026352293486731),(1221,1040450275608289415),(1222,9335137998014275797193),(1223,1139543212648243401),(1224,10552519508132475691030),(1225,63475173277808086433841299),(1226,1053956122929676426),(1227,1288072926284996630),(1228,73450766923757856256327884),(1229,4169374024510615060509),(1230,1666466566462398514),(1231,120960977158219),(1232,9335169527061703000269),(1233,1094495670428688586),(1234,599233709292125307270466224332),(1235,131951596527649),(1236,21073584178),(1237,121510733349021),(1238,1040450275608092807),(1239,1139547611097555175),(1240,66496823744058005491163275),(1241,1139544862318362829),(1242,1121523315238314134),(1243,16711065689),(1244,8892109854235006476430),(1245,1085466478122434705),(1246,136903762043084),(1247,136903761952921),(1248,136905372786904),(1249,136905372664009),(1250,1139539913106604205),(1251,1094495670428213395),(1252,100616455241779),(1253,139104932921525),(1254,1288047087694618638),(1255,1886469614158373923633565035216902),(1256,163423802844818827631269208070),(1257,131955221053470),(1258,1139540462862180509),(1259,1139539913106366621),(1260,136905372663977),(1261,7969754636150751019153),(1262,1121528814138458288),(1263,68727597662240),(1264,9335174031210750632136),(1265,75264118746180301813514390),(1266,136903627784393),(1267,130306826453197),(1268,9335174031209609765079),(1269,129206508986507),(1270,76473745663681218024734920),(1271,129206509478086),(1272,86871888846983),(1273,1085497818096500936),(1274,16712007797),(1275,1878064824006098994),(1276,1035947225669820618),(1277,1058466323519676623),(1278,8929215044004330725581),(1279,1612345297286586423),(1280,139104932790485),(1281,932356186828841099),(1282,856730678146176996341057290266),(1283,34155253781413117934575650),(1284,986399382491603098),(1285,9187568539678377894089),(1286,9335169526511544508630),(1287,127007486197961),(1288,1058472920723677391),(1289,1711436585998639196),(1290,7707625167041884654456837970919458),(1291,10551929453568162258958),(1292,4206100871226155401234),(1293,297140974714950986839901093940),(1294,13893156879),(1295,121510599155912),(1296,136349643120727),(1297,1094493471136735379),(1298,1135039612953886923),(1299,9187564043225576104141),(1300,9298280541963685626060),(1301,118761685377159),(1302,136354006221005),(1303,10551947485560401297439),(1304,70730204155700334916419614),(1305,103916064104594),(1306,139104396075184),(1307,121510196502728),(1308,896368328807712180498529353738),(1309,1558296054712647711),(1310,1044962120432017543),(1311,1044962121035997319),(1312,1089990971155439762),(1313,47455983799181518172184717),(1314,1044962120431968425),(1315,1040449725315375251),(1316,97867676237974),(1317,136905574113449),(1318,113812943519879),(1319,12618090910408166268950),(1320,5903674262249538740366),(1321,50033685037085),(1322,87420973490319),(1323,8966104026902922125513),(1324,9335137988668561154249),(1325,139104932790453),(1326,1139544860976062652),(1327,1139544312226742453),(1328,596747853951963501626255376520),(1329,1085495068377907400),(1330,9335174030110165246157),(1331,233653469536298),(1333,116009685147786),(1335,131953610326070),(1336,562999987106349088),(1337,113261912399926),(1338,100065222451254),(1339,819742552953331766),(1341,16644489368),(1342,9150404803113427607606),(1344,131955221250102),(1346,15089733908563597942790),(1347,208915598639157),(1348,213308745850914),(1350,120406858768467),(1351,222104838873122),(1352,120960977551507),(1353,1139544860908757149),(1354,113809856544902),(1355,4787193425973100968204719336169612),(1356,932325396946477190),(1357,113809252556943),(1358,113809856585862),(1359,1040448076048335047),(1360,119856968712247),(1361,85222285721734),(1362,1139531116342476954),(1363,118209782145162),(1364,7969714102104837243027),(1365,136350045290521),(1366,968391031765778567),(1367,1062949579429642294),(1368,127007485845639),(1369,986406529988247702),(1370,58827093573646),(1371,113259361976353),(1373,8523328107792261324935),(1374,131956026753114),(1375,113260301500449),(1376,1117012564556595289),(1377,1139543212647915689),(1378,73450730012249808406995078),(1379,990912328102027403),(1380,8634062630277010899082),(1381,113259899133976),(1382,1139547611231781052),(1383,7600878270131204579382),(1385,1139544861982433437),(1386,932325396946477194),(1387,1139531116342124698),(1388,1085466478122467473),(1389,132503232192657),(1390,65289410570967669760229521),(1391,914317596245057682),(1392,231454915838002),(1394,1139544862318485692),(1396,4908912642396202648349303235002568),(1397,1139544861982810317),(1398,24294293611),(1399,1837519780090232861),(1400,48384350765126),(1401,131951999180833),(1402,136904701575369),(1403,136350045495326),(1405,981896329801457810),(1406,136353804386393),(1407,8597218685024632193230),(1408,131951596527640),(1409,1058472916629209118),(1410,8634058125027981770890),(1411,136905372278929),(1412,10604380193),(1413,7969808679346547925128),(1414,75263159357832243644145800),(1415,87421443301514),(1416,13208337187767973437495),(1417,74961998034765641493454996),(1418,3506207),(1420,9335169526511208923336),(1421,126457662546022),(1422,136904768463029),(1423,11585068718336885735464),(1424,1630361895087759402),(1425,129207314800775),(1426,139104395698349),(1427,128103306305670),(1428,9150404784419448447030),(1429,1094495120471548039),(1430,128652524994593),(1431,1711504762094985308),(1432,986399382491603083),(1434,995413729243398294),(1435,7932924197298468274200),(1438,111833718681875605451677746),(1439,132506654679185),(1440,126454441230369),(1441,1040418382992457758),(1442,1094495120404078731),(1443,968361341193633816),(1444,119857236664347),(1446,139104933011688),(1449,128655074705451),(1450,86871888322587),(1451,1630433370859986986),(1453,1117019163639873575),(1454,1094495120403939478),(1455,297267815399120935),(1456,21475762208),(1457,1396146123604934675),(1458,117570471175457090184601610),(1459,7564011834922329391252),(1460,11142887349698013937678),(1461,1117024663345430617),(1462,29058531360),(1464,1824026574803501122),(1465,1837537373685612610),(1466,100617260548135),(1467,5792966772361025167496),(1468,129207314800655),(1469,120410415964299),(1470,127007485730951),(1471,1058466873409659027),(1472,27649777696),(1473,56628540162062),(1476,1747426894942634018),(1477,136905574195431),(1478,220379624044257127031015292934),(1479,1139539912234213546),(1480,1085496716705767594),(1481,1085496717511073962),(1482,136905372786797),(1484,132506654941360),(1485,432),(1486,393248),(1487,1450016),(1488,131955221004312),(1489,136905372541104),(1490,1139543212648267893),(1491,66498926925102680015872140),(1492,1139547611231649980),(1494,14351864150563219456006),(1495,119857371365409),(1498,136905372827817),(1499,136351656837136),(1500,1441288232415395872),(1501,136355548954703),(1502,1135026962529230864),(1504,6494033124652764766344),(1508,128653464518689),(1512,626469296297154363205044256908),(1513,6383294111765278867592),(1515,76472675437228434505547921),(1516,7637672708777528352904),(1517,6973648470568407777420),(1518,614091105273031192835504939157),(1519,119857371897991),(1520,66498483964537087903039633),(1521,66196547657538609962229900),(1522,6678442016945168629896),(1523,76472675473257231524511897),(1524,120407060603014),(1525,508966138702020622),(1526,136355146301483),(1528,1837537373685669954),(1531,48362678168397189192204428),(1532,10470162465),(1533,8154420235271450837128),(1534,1612345297286586406),(1535,1338767792904866543443046373146639),(1536,8855491110951476633678),(1537,136353267761230),(1540,7969952794534623781014),(1541,9187437903399454187670),(1543,1666395090153300023),(1545,623988277693590458920372224148),(1546,12282167329),(1547,128653061865505),(1549,131951596797985),(1550,10604445729),(1551,8855473044873370263623),(1552,1117005967486820430),(1554,7416311777693990502540),(1555,1135043455740772441),(1557,6174736416),(1558,1135039057962598493),(1559,114857251103395488465649742),(1560,1135026961186545691),(1561,113812742217867),(1562,1117012018358452376),(1563,1040451924875927691),(1564,9298275991627162337311),(1565,138554169589803),(1566,1040450275608486038),(1567,981897973699174427),(1569,9150553451042148909206),(1571,1139514621117661341),(1572,8966104026349407748235),(1574,716152614832693382),(1576,131953677172769),(1577,68727597654105),(1578,831929559200759143003972558859),(1579,203417369329699)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2400002,get4 s2400002 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2400002 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10e24a1c5af0fbd 0x20844024a698656 0x61409680b094db 0x5540c24a7980ca) (w 0xc7c01d4a7f80be 0x2a2e10c88069507 0x2e7233cc0810cf1 0x233255cc24b0dce)) (q (w 0x8c40584ad1862e 0x2b8e322843a8463 0x10ea573c3990d59 0x8b41184af98732) (w 0x2c5e430871a8463 0x205617280691029 0x24821a2c35d0689 0x2cce43982e31266))) (q (q (w 0x27e22e6c5cd07dd 0x1a644de886f126a 0x88e11182ba926b 0x6a259cc2cb0e7d) (w 0x2bfc2b94b3b812a 0xee25a7c91b1697 0x141c4ea4ae995d2 0x246410781e093ab)) (q (w 0x78248dc91b0ab2 0x2d462bd84cf0a0e 0x2d662bd84cf03c1 0x2d645928acd0939) (w 0xd744884acd96a2 0x2b3652d8acc96a3 0x2d66171881b0f95 0x128a48dc91b1599)))) (q (q (q (w 0x6cc46744a385d2 0x2dbe32083f2959b 0x18b40cd83eb06e5 0xfae4fb88048337) (w 0xc6018810d025d 0x10144fbc453092d 0x4c60108130970b 0x1f7a5c3c0d90309)) (q (w 0x10146154b978cae 0x2ec625585729757 0x1aae27486750d55 0x2a7a5d9c9bf0f85) (w 0x2a7e1bd837d0666 0x155c4a689fb0aed 0x118e23182e105be 0x17d20ffc1ff0ba9))) (q (q (w 0x10ea252c4a50cbe 0x29b42c245d58652 0x2f0e0cc8708977f 0x2ec1e180450c29) (w 0x191c4a488d1124a 0x1f7c2d781970026 0x30ac188813d0ba6 0x4c10a885c8c2b)) (q (w 0x174c0cb82bb0086 0x20142fe87df0b5e 0x101c204861c90bb 0x6760ce87de91a3) (w 0x9443e2492585d6 0x287a126c2d1049a 0x9461bd837d062e 0x111a5e2c1ed0951))))) (q (q (q (q (w 0x1c4256fc44315be 0x1da635083f10ed2 0x23725e3c14b0ef5 0x201a46ec2330b16) (w 0x202c327480784ca 0x2f2e464891a9017 0x20b25e6c9770e31 0x1e42416c4dd09ce)) (q (w 0xf0c1d14bcf8eb2 0x2cca5eac3f107e6 0xa943a04b3389fa 0xf342a34bef8596) (w 0x19d434e8bbf0b02 0xa7c2ec868b10a2 0x2e741218245048e 0xb2c3a086e70e5a))) (q (q (w 0x127a2a3c79917de 0x1e5c2a384c30fee 0x1b9c5e7849d17de 0x1a2e10c89528a8f) (w 0x1d0637385471799 0x35a3cbc9430fd5 0x1c041638609027a 0x1e6422689ab05a2)) (q (w 0x1fdc0f08a910486 0x13fc59f800f0a3a 0x127404582f70956 0x1b9c43e88cd067a) (w 0x35e5bd85470e32 0x914163c247163d 0x17bc10c87f110a3 0x20b25e6cb9b0b62)))) (q (q (q (w 0x2f34034837b064a 0x1e2c10c8805112a 0xa443a0877d01ae 0x1e442a386e7059a) (w 0xa445e640d79572 0x20b616680710e83 0x2e225e6c1930571 0x216c5e685d31096)) (q (w 0x1e2a5c4cb9b0b62 0x1b2c2a38719105a 0x180c3cc482d81ae 0x113423583770ce6) (w 0xcf438084491412 0x65c3be813b027a 0x151c38c86e70fd6 0x182441086070f4a))) (q (q (w 0x2f362a3871900e2 0x21b25e7c943032d 0x1b2c4168bcd0dce 0x35e55c879101ae) (w 0x1e642738a15177d 0x1d4c1858a350a36 0x1b2e33a869d0e5a 0xb9c24583810c39)) (q (w 0xc9447683730ee2 0xb841e0897d088e 0x1b2c27b89ab1412 0x4ec09e81470e02) (w 0x90c12282470efa 0x2db431685ff032e 0x2045cd87df0fa6 0x1c64373872d0ea6)))))) (q (q (q (q (q (w 0x13de3b187910a8e 0x1e2c04087410599 0x2ae406b876309ee 0xb4206bc5470e32) (w 0x3242ef4415882a 0x151e07588fc89ef 0x2b722efc0330269 0x2b0c51a46cb8396)) (q (w 0x166616e85988dcf 0x22ba2ebc10d0bad 0x1c060978133063e 0x27e09a809f0265) (w 0x5e238cc2430169 0x2041b9417382e6 0x3ec4938a1682f3 0x30ac54683ee8e5b))) (q (q (w 0x47a3a0c5f50c7e 0x2b2a3a9c9bd137e 0xf541df47638382 0x1df612587948ee3) (w 0x1e2e52087710aed 0x1e664cb882b02f1 0x17d22a8c5511715 0x202c3df482b8c7e)) (q (w 0x7e401587da905b 0x28ec29188be8057 0x191441082b903f3 0x1fac0a585cb0bfa) (w 0xe441f6452388a6 0xed408a84028fb7 0x26fc2ef48af85fe 0x23f623389a08bbf)))) (q (q (q (w 0x1f6a493c40b092d 0x26f433d47db85d6 0xbc0e6467b85c6 0x29320e6c0ad0156) (w 0x30cc4184a158116 0x2a3656b88f49063 0x7ca412c00b1049 0x71c53f41f384ae)) (q (w 0x1fe61b187f894ff 0x22723b9c8330ee5 0xb7c2a248339066 0x20c600488308a8b) (w 0x273a0dac1b50861 0x72c53c489d85ae 0x1da61f38768939f 0x266a353c6a711dd))) (q (q (w 0x1e9442a499b837e 0x159c01e4a798332 0x177e08685de807b 0x105603882490829) (w 0x39255cc4cb0935 0x9140ff40e582e2 0x574182800e82e3 0xec46248b5d0806)) (q (w 0x2b0e07686de83ff 0x1fb2039c0730d91 0x1340c544f189e2 0x61a0b1c16902c6) (w 0x30fc3864add9826 0x17560a585d4979b 0x2fbe3ca84f10ef5 0x23d20b4c05102d1))))) (q (q (q (q (w 0x18525f9c1ab0312 0x8cc48e461588aa 0x2fbc38b4ba99752 0x30160838b7697eb) (w 0xda214dc7b30535 0x114c3b34c0780ca 0x1c5c0408760981b 0x304e08380d49823)) (q (w 0x61a60cc5551525 0x30343ad416382c6 0x308e17583ec981b 0x220622488810895) (w 0x2c22598c33f1661 0x307c3b04c298596 0x1cec07d8712983f 0x8ae11584e4987f))) (q (q (w 0x125a531c3d914c5 0x3bc37049a7934e 0x3be61183ef0e76 0xfb24c4c3431311) (w 0x10841ff481f903e 0x23c612188f09883 0x111a5dac4fd1769 0x184c1a183ff1546)) (q (w 0x4da551c9a30762 0x177c086803301ca 0x34406787fc8067 0x22145678c3e81cb) (w 0xfb44a083ef07da 0x2b3e4548b9c910b 0x1b4a5f8cbf1092d 0x46459b4aab9556)))) (q (q (q (w 0x8961888224966f 0x6002800101fd 0x10142058b2b027d 0x30fe457849a800b) (w 0x31162618a631381 0x10041ff84af0a61 0x202444844af8222 0x10d61b684349013)) (q (w 0xda20cdc5af0335 0x52c39c4c4b80aa 0x1b240db8b6c989f 0x6bc37f41b79152) (w 0x18ac35741af8e2e 0x1f7c0cd8ae298b3 0x66e0408329100a 0x2222571c1b912ed))) (q (q (w 0x1ec43e4837d00aa 0xb4411284969113 0x1e942e286070ca2 0x70c3664c5b8b96) (w 0x2b160058ac498bb 0x317e45e89bd169d 0xa8454487370b45 0x1e45c14737853e)) (q (w 0x3d45b14c61842e 0xce455a86c696c7 0x12643634ab58892 0x4ec55a4c638432) (w 0x318c3f087f30d86 0x2cca3f0c2cb0d72 0x2e8c1714ab585c2 0xe9c20d83fe9667))))))) (q (q (q (q (q (q (w 0x318e14989169747 0x2262632c219121e 0x6fc3684c6798c6 0x31ae10c87d698d3) (w 0x27ee4fd8ad105c5 0x962568c62d06e5 0x22a212cca350dce 0xec44ac46e78a3a)) (q (w 0x242c5af895298db 0xe6106803896bf 0x83604481090351 0x2db2637c14b0875) (w 0x1c438b4c718492 0x8442c40718d92 0x72c1f1857690b3 0x26fa09ac137026a))) (q (q (w 0xa1c141854b14ba 0xd7c48843e394b6 0x2ecc2a68b510b1a 0xf8e00583e304ee) (w 0x22a45fa838d0fc1 0x2aec5c588771612 0xb2c2ba849b0956 0xccc086829d07c6)) (q (w 0x273c0e6454b866a 0x73612188a90116 0x2fcc01782310589 0x7345ce81ab1612) (w 0x2f7c2a585710a2e 0x2444199835f06c2 0xa7413683e30596 0x31c45cd41cd821a)))) (q (q (q (w 0x73429785768463 0x127a0e6c10d053a 0x1ae20e6c1cd0c86 0x2fd41c686c315c6) (w 0xdf409a844700d2 0xbe419084cd0066 0xa1c13b854f05c6 0x26fc2bd85770a62)) (q (w 0xf8c165800b039a 0x4da019c10d053a 0x11e419085df02fa 0xf7c4df810d05c6) (w 0x2d444df857b0aee 0x43414e83e30066 0x7c40fa802a8067 0x2b3437240338066))) (q (q (w 0x233a09ac717178e 0x91c12282a913a2 0x1b943a8872b0e2e 0x441658759173a) (w 0x1f7c2d78033027e 0x7362618a3e82fb 0x1b1c35e87b50d9d 0x260c3fa4277871a)) (q (w 0x3074223813b04ee 0x118c2bb842307b2 0x22a417183ab0a9e 0x1324424808b07d2) (w 0x28fc1658499039a 0x122206dc30301b6 0x7d40048aa70d4e 0xcc2428428850f))))) (q (q (q (q (w 0xa1c51f84c90606 0xa72181c49901b6 0x21242bb80210a5e 0x1d620fac30303ea) (w 0xc0e1658033183a 0x4d41cc80ed0b99 0x1e443bd87170dca 0xb2c0198303081a)) (q (w 0x36c143813f03ea 0x30c446740db839a 0x126a09ac6eb0e3a 0x73606d8911067a) (w 0x1e0438e84310dd5 0x1c4c4bb877683eb 0xb845e58934850f 0xc0e48d8a590852))) (q (q (w 0x9742d1884b1215 0x160414e87ab0502 0x1e843d1802b177e 0x146c25a84cf09ce) (w 0x90c12382450a3a 0x1abc5ce869d0cc2 0xc0c0fa82870cea 0x30540e682cb10b2)) (q (w 0x36c008813f0066 0x26f44f7849a8057 0x36c01587a70602 0x247413b8bee8057) (w 0x26f451b89ef06be 0xec420e837d00d2 0x22dc18082cb0f82 0x5f448887a70236)))) (q (q (q (w 0xccc17140db8056 0x2ab448880db0912 0x5f43d3841d0236 0xac0be40db8056) (w 0x3052015c0db0faa 0xde2015c02b0066 0x22c18087e71302 0x109a019c1ab005e)) (q (w 0x276c01680e305f2 0x2f4c0f081f10062 0xcc16588f517ca 0x6ac614808b005e) (w 0x22da016c10d0056 0xb460a40338236 0x33406488a6805b 0x18402d805c81b7))) (q (q (w 0x16e04387cf066e 0x1cb2030cc531855 0x14d20bec2e500d2 0x6a20e6ca331186) (w 0x26620f8c155010a 0x22f462f89bd0a9e 0x68e1d881ff0346 0x7d600e849903ed)) (q (w 0xb8c0fbc54f0aed 0xcd427f821a83ff 0xe9c48942779722 0x7c2140c2df0832) (w 0x2ec41fe4287838e 0x12ac065840285bf 0x299c35743018a6a 0x24ea190c4e90607)))))) (q (q (q (q (q (w 0xa841a983210626 0xf3435788430a2a 0x92c2748bbf0d56 0xc863c687550e5e) (w 0x16c41908bed08f9 0xab42d443219736 0x30ac22788f6866f 0x27a1afc3810822)) (q (w 0x2c942af409f81b2 0x15b44a3425984b2 0x2912100c201062a 0xb7431b420b8416) (w 0x112419288de862b 0x4ec56b846b0722 0xf8e29c86aa86f3 0x2e021f4c2ff1111))) (q (q (w 0xf5428644238f4a 0x10a63228804884f 0x2492218c7630dc9 0x130c2184463892a) (w 0x121625982a50dd2 0x118e23184898dc2 0x208a259c4930871 0xcaa28ac44f08a2)) (q (w 0x208c43f8373178a 0x19841c183810926 0xe4c3ef86af0c8e 0x1f7c316853185d6) (w 0x22ca2a5c6d90daa 0xb2c36b840303d6 0x166a2afc391022e 0x318414c87370182)))) (q (q (q (w 0x221c36b80e703d6 0xe4436c86d50596 0x17dc2f784a106d6 0x1b742af8c1d1736) (w 0x307435786610a96 0x139430186ea8183 0x84437189a7146a 0xc94194842f0486)) (q (w 0xbbc1b9823f0482 0x1a74060807f03da 0x19d431686570bde 0x30624a87df1736) (w 0x307404281ab11c1 0x7b6634841700be 0x2a4056820b1505 0x21402f81ed07fa))) (q (q (w 0x30437083910012 0x30740d5841718d2 0xdcc219890a83db 0x82e13287df0c5a) (w 0xdcc19484990dc5 0x35c11fc7df0c5a 0x54c0d480690416 0x100c1728305001e)) (q (w 0xb2c36b81ed168e 0xe440d58c1d18d2 0xa1a0f6c0c10dc2 0x239411f41218242) (w 0x82e1cc80d70daa 0xb3c39b8bad122d 0xb94176848503c6 0xdac36c86d50416))))) (q (q (q (q (w 0x17bc06086e10736 0x7b436e86d71736 0x85c0a789528183 0x166c28a843483db) (w 0xfbc1f6801b05ce 0x7b43208647092a 0x79c37141ed8fbe 0x90c12586e5146a)) (q (w 0x1b6436a8b9b03ca 0x7b410381a900d2 0x1b6436a800f0166 0x1b720f3cc1d0356) (w 0x2d1c014802708c6 0x79c04481a901ce 0x6ac1b582cb0dae 0x27944354027983a))) (q (q (w 0x744af846d077e 0x3402f81210312 0x307416586d7004e 0x9e1b5842d0356) (w 0x1b8c2c984fb1601 0x191c226843b0652 0x9c09d87df0d5a 0x13ec37b86e2804f)) (q (w 0x1b9412b851b09ce 0x784357866f070a 0x30401382c1057e 0x105c60e8c690596) (w 0x7b40a686ac804f 0x91412384f48053 0x844633847d0496 0xc9c37184e709ca)))) (q (q (q (w 0x228c5df85b1064a 0x114c36a8b9b11aa 0x1b5c06080270dd6 0x7fa013cc1d0596) (w 0x19447040c1937a 0xbd43f241e786fa 0x294400741ed85c6 0x1f54470805f168e)) (q (w 0x2c120ffc08d0fca 0xb943f242078932 0x1b840f584a90417 0x10b460780d7040e) (w 0x1abc33086db011a 0x1b7409085f50d0e 0x23436b81e703fe 0x31a416580270db6))) (q (q (w 0x9e0d58417183a 0x11ac56b8427153d 0x13a463586eb0dc2 0x21f437185110496) (w 0xb8c4d587ca83ff 0x1f9442c8319001e 0x139c0ff86e50a2e 0x1abc2f7866f09ba)) (q (w 0x79c10c83251736 0x21f40d486e306f6 0x9c36f8157011a 0x31a416586d70242) (w 0x79e0d58417183a 0xfcc17282eb0911 0x39c36d839114d6 0x139c439886a83ff)))))))) (q (q (q (q (q (q (q (w 0x1bac22689ab177e 0x19040ff8ad7088e 0xb2c36b81570fbe 0xb3c0f241ff983a) (w 0x22400780b3040f 0x2e6c0ff81a900d2 0x1b5c0ab86d90daa 0x10c40d58c1d0596)) (q (w 0x1b7409080270dbe 0x105c60e8c690596 0x224007412183ce 0x2d1c55981a90766) (w 0x844132889883cf 0x26241a1805d01ae 0x1b94593851c83ff 0x3194121824b014e))) (q (q (w 0x17c0ff86e30012 0x55c09081e7010a 0xb2c36b80270dbe 0x6ac20b8c1d18d2) (w 0x4860b280d6814f 0x5962f6838d0375 0x6960d281db06f5 0x146a0ddcab91699)) (q (w 0xc643ab41db91ba 0x2d542ca41e789aa 0x1ff406b41ff8e22 0xb9e00e891c847f) (w 0x35a177c9bd14b5 0x6bc5ce4427958a 0x1ab434e89448863 0x2f3a219c6751216)))) (q (q (q (w 0x25dc3ad44358102 0x14e4475443b886a 0x52c15c44638732 0x1ce0398760890b) (w 0x35a1d8c3b101ad 0x9bc06b426d84da 0x12262aa80d684df 0x35a24ac53501ad)) (q (w 0x148424f44998932 0x135629780d6893f 0x35a297c53301ad 0x14841df452d8a5a) (w 0x14ce2a680d6877f 0x35a29ac55301ad 0xeac06b43a7874e 0xebe1d780d68757))) (q (q (w 0x35a1dcc5210771 0xed406b43b7876e 0x9d62908274876b 0x35a2a5c54f01ad) (w 0x22b406b427184e2 0x1276290849c8a9b 0x255a2a7c91d01ad 0x14844b445538a42)) (q (w 0x157e35980d68aab 0x25aa1f2c3e501ad 0x1e7406b456d8a42 0x173629089a48b2b) (w 0x35a2efc9e901ad 0xe7c06b46039446 0x190e2908966873f 0x35a353c5211341))))) (q (q (q (q (w 0x148450546ab94ae 0x1af64e380d68d67 0x35a1bac52106e9 0x68406b46d59656) (w 0x1b765a680d68343 0x35a3abcb4501ad 0xc7406b476393c2 0x1e465ae80d6863b)) (q (w 0x35a3cec7c301ad 0x14843fc47a19892 0x1f0e29088fc8f47 0x1ea2306c5210c19) (w 0x14840c747a98a42 0xf761ee80d6831f 0x35a00ec01d01ad 0x268c06b47e19076))) (q (q (w 0x16ee2dd80d68ff3 0x35a3fec99901ad 0x1484191483b9212 0xef629083bc8647) (w 0x35a421c52115d1 0x27b406b48299052 0x21fe5d980d690ef 0x35a451c52113f9)) (q (w 0x14842b145518aa2 0x1e2e290878a8ac7 0x1dc2456c5211481 0x22bc06b47718a42) (w 0x22062908880915f 0x35a461cba901ad 0x2a8c06b40e581ca 0x237660c80d6919f)))) (q (q (q (w 0x35a002c00501ad 0x30fc06b48df9312 0x13c627880d691cb 0x35a0fac1f501ad) (w 0x68c06b43018602 0x7360e680d68347 0x35a12cc52104b1 0x11dc06b41f783ee)) (q (w 0x14865d180d688ef 0x35a140c28101ad 0x30406b48f798da 0x6ee0dd80d68183) (w 0x35a47eca5f01ad 0x72c41a40d785ce 0x20d625787fa85cf 0x164c2c885050ab9))) (q (q (w 0x1646205877e8abb 0x2e6c2d882611149 0x244e1c58a069213 0x9a164c50b0591) (w 0x113461540278382 0xdf248ec4050a17 0x1cd435d82ff1536 0x29ea49ac385071a)) (q (w 0x1f0c39f493b8f66 0x115422c87391226 0x1d0c4b08c2b0556 0x6fc20287330e3e) (w 0x299439f49458de2 0x1c7c4b082a91226 0x1bc422c844d0e66 0x30ac4a284210dae)))))) (q (q (q (q (q (w 0x1d143788405037e 0x251e4de893a928b 0x1bc420281bf1205 0x25164a3894512af) (w 0x17324b3c2dd1869 0x127a46dc8db07a2 0x127a4b4c945141a 0x228e451896b93f6)) (q (w 0x7ec39d4981928a 0x17d43d1865f1266 0x1cfc4a284db11b6 0x23220fdc7350ace) (w 0x199c0fd48db94ca 0x260439a83830c36 0x236c22c845d0e66 0x115439c873f12d2))) (q (q (w 0x1cd20fdc44d0de2 0x25140fd83851146 0x1bc422a8739089a 0x1bc40df8c2a83f7) (w 0x1d120fdc40503f6 0x293a0fdc1fb12ae 0x11457c44599056 0x14542cd8149032e)) (q (w 0x3cc07c8c2b061a 0x1f7c32385af08b2 0x117609680a8808b 0x228e38481b91239) (w 0x181c39f851305a1 0x244c16845138cea 0x52c1bc873891b7 0x1eca1bcc21512a6)))) (q (q (q (w 0x1a409f8827062a 0x10b43f687350ed2 0x18742308383061a 0xde42ec85a90c9a) (w 0x236c39f867d0e7a 0x14dc29d85390e8a 0x15bc53d82ab055e 0x7ec0b587330e3e)) (q (w 0x16bc34986070e86 0x17d434387df0c82 0x30ac1a986af0cde 0x1c240dc8675080a) (w 0x12d4407851286f3 0x19d430381b906f2 0x2aba1bcc8a30e12 0x70436b453b870a))) (q (q (w 0x1b2c06c800e8bb3 0x23ec58741f183e2 0x7c64af803703e2 0x83408481770d95) (w 0x5ca084c95f03e2 0x2c3a0b9c20d0112 0x5de0d480a900be 0x1cf442082430fe1)) (q (w 0x1a453b873f1192 0x17bc0b9827f02ee 0xdc23781091736 0x70c35d869f12be) (w 0x6ac2ec81bf0de2 0x5d4587812e8213 0x5ce054817700be 0x2245878b77001d))))) (q (q (q (q (w 0x7820b9c173010a 0xd413f8bd717ce 0x1a7c0b9c173005e 0x1bc2084c1090356) (w 0x176408481f1837e 0x19360e186ba8213 0xf8438041098212 0x2c3c34f47ed85c2)) (q (w 0x1a7a407c1ab025e 0x17c407817502ee 0x5d60f881ab0152 0x17c02888a30309) (w 0x6ac09c880f010a 0x1a7a09cc17503e2 0x5d409c80d914aa 0x33c24a413983e2))) (q (q (w 0x5de11682c482eb 0xb8c007833b06d1 0x1ce407180d90466 0x113422981850312) (w 0x7c408487450356 0x36400e8184901f 0x1a7c0858a550f22 0x4243a281ab121a)) (q (w 0x228e3808a2d03e2 0x3640468133030a 0x203c34f8a550206 0x203e3a181f10356) (w 0x23408188a30265 0x614226869f14aa 0x6ac40781e101c2 0x1a7a407c74303e2)))) (q (q (q (w 0xdc0f8880f04fe 0x4e404d8035005e 0x13a41948bea901f 0x211c28d873d0e7e) (w 0x13b439e44e98466 0xe4439f84d30932 0x174406a88190772 0xa2c14181330fda)) (q (w 0x1ce427481e1163a 0x61422689ab068a 0x40c06c87351182 0x2954042808d04fe) (w 0x1d140d5880f0d3e 0xbc01b81f10212 0x26c0508069006a 0x2f6c0f044d38272))) (q (q (w 0x13a651984950516 0x29f4509863d149d 0x13a41ba85770e86 0x11344d587390776) (w 0x40c26d8a7f00be 0x4ac093810b161e 0x1a7c13f81a901ce 0x7c408487450356)) (q (w 0x4e401a802f006e 0x1edc587410989a6 0x6ac13f81a9024e 0x134c09c802f03e2) (w 0x426326869f0212 0x1762095c25d0929 0xce43fc41098212 0x7c61c38bb68273))))))) (q (q (q (q (q (q (w 0x205a1bac1bf0e05 0x133428f43bb80d2 0x134c4af89d489a7 0x5043bf44e98a0e) (w 0x39c22c44ed8e06 0x2c2c5bb813f080a 0xdc0d588fd180a 0x9bc24a451f857e)) (q (w 0x161c21b83910732 0x2ebc226851f09f6 0xdc14d813f08d6 0x30740d58b0912be) (w 0x27428e426f88de 0x3240c1837b03ce 0x2c3452c8137108a 0x141c2c5834903c2))) (q (q (w 0x364235800d09f6 0x257c0b6846f006e 0x145c4398b1283cf 0x6ac0b681e71136) (w 0x307406c8b0912be 0x9545e041e784de 0x9bc0b681e084df 0x30744af803703ce)) (q (w 0x79e47a81ab1612 0x1994346854911a5 0xe4c29882db0c36 0x28c434983810732) (w 0x296433a862d157e 0x15f456d82790fbe 0x1c44383870b0a22 0x263c2028b090616)))) (q (q (q (w 0x210460e841f027e 0x9bc58b846b089a 0x11bc1718c1d006e 0x6ac47a8b0908da) (w 0x4c404b42798372 0x2bc0bf805f1536 0x2c2c56d41318162 0x307401b82790262)) (q (w 0xb8c0f381ab1612 0x4c647a846d08de 0xff20bfc2cb0211 0x79e05488e1063e) (w 0xa6213cc1c1014d 0x6fc37d431f83d2 0x6060c08b608693 0x26f41c288b50e7d))) (q (q (w 0x1cd424d833909c2 0x100c45b82fd060a 0xbf636a87f90762 0x42408b85d30e11) (w 0x111c09d82fd01ce 0x145c1e542fd8762 0xccc39a83070956 0xc5c1ed82e313ce)) (q (w 0x33c2018477092a 0x16417e800f0192 0x33e1d887f9088e 0x261c15c85370255) (w 0x2062095c7450212 0x55c37882fd91e2 0xc5e0678405089a 0x39c59a84670255))))) (q (q (q (q (w 0x4ec18b8709032a 0x196c2d887d30762 0x11342028109092e 0x22f44a3412b819e) (w 0x4ae54083b10256 0x3c07381131785 0x1f4c21f833f0f22 0x101408484970cb6)) (q (w 0x1a409580cf089a 0x574384431791ee 0x4ec3e78197001e 0x1a447b83170a9a) (w 0x125c32d87d304a2 0x33c22684050212 0x2a74453412b8256 0x1b541d889310936))) (q (q (w 0xf2a128c12b08ee 0x20842c287450fee 0x13943df84e70b96 0x237c3ab87090de2) (w 0x10fc064800f02be 0x1b54067844d0212 0x2bfc39a847701ce 0xec409582510932)) (q (w 0xc5e34e85828193 0x3c08987990e11 0x3242a683250686 0x165417286d50212) (w 0x1cd4095847701ce 0x68c53e40c984a2 0x1efc1c287090e7e 0x160c4c386a50fa6)))) (q (q (q (w 0x11dc073844d0212 0x26ac37882510e6a 0x126c17d881b0e8a 0x68e067812b0b2a) (w 0xfc3848a7d1855 0x14dc24a857904ba 0x424399871f0346 0x12ac23b844d0762)) (q (w 0x206c3a289ab0de2 0x4ac2ca849b05f6 0x24aa01fc0c9019e 0x263c40040c989fa) (w 0x33e27d87630a66 0x24445988a91001d 0xccc0fd846905ba 0x68e5a984f88257))) (q (q (w 0x25aa128c66711a5 0x1ce439a83338256 0xe4e0848405120a 0x181c084852911c5) (w 0x25fc3b543cb8cea 0x1cec07789250722 0xe4c1c2873f0796 0x11340fd89050e72)) (q (w 0x18fc20281091856 0x26fc4de84db0bea 0xe4e464849e81df 0xf2e3a283850e7e) (w 0x3bc1c9c3930e89 0x1a841058708886f 0x127c4fd8739036a 0x10dc39f838d0d76)))))) (q (q (q (q (q (w 0x26fc36b89bd09b6 0x18fc07783cb0e6a 0x23aa077c4050bea 0x128a0dac395079a) (w 0x21d425d420b8626 0x2ca4293856f04f6 0x1cec0da820b0c96 0x7ec0b587330e3e)) (q (w 0x10140848c2b06a6 0x17d4343865f0d2a 0x1cf43a188051042 0x199c1f188d2836b) (w 0x2ca42b783130c36 0xd4c202873308ae 0xe6417943958e86 0x2dc4594825085e7))) (q (q (w 0x1cf2128c7430e66 0x241439c89fb072a 0x42461587350942 0x3bc2fa8695080a) (w 0xf34289856e872b 0x1a540b587330c96 0x7ec1c583530bea 0x42439f87431856)) (q (w 0x176c179416b880a 0x1ccc26d816b0a2a 0xe2c2fa863f1856 0x5ae39f84050212) (w 0x3a40a4859b0a29 0x27ec35881970e72 0x127c05980690e12 0x24d41be87e50dae)))) (q (q (q (w 0xe540b582ff0f66 0x16bc1c6838b0d76 0x101461587df01de 0x424399871f0942) (w 0xe541c9873f0e6a 0x2324128874482d7 0x3bc24f86950706 0x12842028c2b0bea)) (q (w 0x946288816b0212 0x854133814d0579 0x186c2dc81d901fe 0x6c186873d0a2a) (w 0x1cfc22c86a11192 0xaac3d988db09b6 0x1c7c53d82b1055e 0x18fc228844f0e66))) (q (q (w 0x181c40285fd0bea 0x1d140c687430cea 0x101461580ef120a 0x1da210ac7390212) (w 0x24ec26d4045808a 0x18fc10a8709008a 0x101439c85f501de 0x11608487330e3e)) (q (w 0x6d210ac0ef06f1 0x10b41b5816b13f6 0x111a0b5c0ef008a 0x1cfc128873b0fb6) (w 0x136c0b58735070a 0x1014615844d0f66 0x55c2fa863f0212 0x29ec022821503f6))))) (q (q (q (q (w 0x5cc1bc404581de 0x259c0fd846f0396 0x1a9c39f40ef808a 0x11bc07786bb071a) (w 0x1cfa077c04503f6 0x223c0f0838d176a 0x127c237850113ae 0x95c29d416b8e8a)) (q (w 0x14142c982bf03c2 0x11bc1c2873f13aa 0x1cf20b9c04503f6 0x11419283350346) (w 0x1cf45a983028347 0x68c1b484e70a02 0x1aec03281730e6a 0x7ec23780ef02d6))) (q (q (w 0x127a077c0450e8a 0x4ac539416b93de 0x3bc4828739008a 0xda2095c4050212) (w 0x19424f833909fa 0xccc39a83870d76 0x1ce4226812b0e7e 0x42420289051856)) (q (w 0x116077804503f6 0x17d2077c28304e9 0xbc09b412b8d0e 0x1cfc40483ce82e7) (w 0x7242b041a38dfe 0x7ee53688aa836b 0x2c2210ac24b0fad 0x70c11842519532)))) (q (q (q (w 0xb9461942bd8d72 0xe442fa863f07e6 0x175c07382bd0e1e 0xccc42c811e8667) (w 0x30cc15e411f819a 0xfdc3d3800f07f6 0xdda08fc0cd023e 0x1ac2199c6b50f9a)) (q (w 0x47c19ac0e7143a 0x61208fc11f0372 0x1f7a1bcc04f00b2 0x72c4d8439396de) (w 0xe441728392872b 0x22a416843cb827e 0xfec07383ca879b 0x2164091411f823e))) (q (q (w 0x1e6a1e5c11f019a 0x47c08e43cf8eea 0x4761e583f7019a 0x4740878621001d) (w 0x127c1e583fb019a 0xdf208ec3cb0762 0x1c6a1f1c3cb07f6 0x64425a85690af2)) (q (w 0x197c1c8877111d6 0x1ec400741918bea 0x1c4c0c883a70666 0xf2c1fd83f7019a) (w 0x222408f8709023a 0x4761e583fb07ee 0x47e0d5837911e9 0x6462fa826515c1))))))))) (q (q (q (q (q (q (q (q (w 0xf2c08e83fb0669 0xf8c0108250823b 0xb2c010c11d019a 0xfec1f984da823b) (w 0x19041c880e705ca 0x4740d3837d0fbe 0xcbc24a40218042 0xf8409380e10aca)) (q (w 0x1fea08ec1890306 0x18e41d141a7899e 0x24941c983c3017e 0x174c020807d05d6) (w 0x3f41f840bf8d62 0x1ab421c832b06da 0x191c32084930706 0xa3c4d5432b8fbe))) (q (q (w 0xb5410c84f8865f 0x26ac0ac81868667 0xde616b888a866b 0x31ba1d1cc5902f1) (w 0xde21e1c2d705aa 0xb4c1d1412b8256 0xe8e3a3837985aa 0x190a1e5c4990e9d)) (q (w 0xfa427d88c9144e 0xf8e169887887c3 0x197c1f184990e99 0xccc3a7812b0bea) (w 0xf0e21483c28257 0xb5e16b82d315e1 0x1d621f1c3330e9d 0x1ccc165870b0372)))) (q (q (q (w 0xccc1e543fb8256 0xfee1fd87508797 0x10a619f87cf0a99 0xb54169813b0cf1) (w 0x1e6221bc70b0372 0x6e421b879101ce 0x1d1c16a82d30e16 0x4643d042d38852)) (q (w 0x466095873305a6 0x1ecc3aa82b10db1 0x1fe44678339137a 0x1ccc49f849a85a7) (w 0xb5616983b10256 0xd1c20189e712c5 0x3c4728115104a 0x1ccc3fc82d305aa))) (q (q (w 0x4641d883fb0256 0x101417e86f285a7 0x1ccc30183dd02b2 0xb5622683fb0256) (w 0x1e4459a846902c1 0x4ac399800f0236 0xb5416981190762 0x4ac39982cb05a6)) (q (w 0x4ac16587328233 0x1d2420582d685a7 0xe7c0f042d58232 0x27e416bc4ff13b2) (w 0x1d3c3a3833d0796 0x1c2c08c833306f2 0xb543aa83fb05a6 0xb5626186dc8233))))) (q (q (q (q (w 0x14cc3ce89b31379 0xcce2028b2e85fb 0x1c2a1a3cb85165d 0x4ac39982cb0786) (w 0x127408c874b0257 0x4ec5078a088233 0x2de44e681970de6 0x1c2c0dc8b150b5e)) (q (w 0x1d2c19e811905a6 0x23b422341198256 0x4641d1412b8672 0x4661f182d30e16) (w 0x52603b8149032d 0xb4e1f589b708b1 0x23b217ec01d05f9 0x2aca1bcc6130b32))) (q (q (w 0xe9417143a38766 0x112454881608787 0x100c17a842682c3 0x24442943cb876a) (w 0xfae19e854c87c7 0xfee23883d31669 0xfba214c8d90329 0x91c4b24437913a)) (q (w 0x2af221fc2270496 0x1ffa236cc2b08aa 0x11c633a860716c2 0x46403f80790b35) (w 0x10d40238b648927 0x27bc3d944a38232 0x133e0e38a508977 0xcde08c833706bd)))) (q (q (q (w 0x1040a280171295 0x1ac42e983930812 0x51608c839908b2 0x1c9a1a6c34d05c5) (w 0x25ca1afc1d117fa 0x16c23943938bd6 0xa8c3724473803a 0x65c2e4858489ff)) (q (w 0x144e3ca8717035e 0x5bc543835b09e9 0x20842e2872b0a26 0x1bfc3ca81fd0b96) (w 0x65c3d2860705a2 0xb4428982270e2e 0x1c5c0cb87a50c0e 0x89e192867882df))) (q (q (w 0x254c2d782391399 0x1bfc38b87df0862 0x5640ae813b035e 0x7f45ff89cc86b7) (w 0x10c42d782610442 0x1f7c2e9890b12a6 0x6bc37f87170e56 0x108423b44318232)) (q (w 0x147e5538ab28a27 0x18442d882c705a1 0x1b941538792858f 0x19d418b87948a63) (w 0x125429b8531047e 0x11343c881070196 0x32e1db835b088e 0x13e21e6c1c90799)))))) (q (q (q (q (q (w 0x14c645387891306 0x208c2498499107d 0x14c43b08ac90702 0x30ac3158311080e) (w 0x1cac059800d0d5e 0x111c226844b064a 0xd6c39f80cb0ede 0x1e52065c119076e)) (q (w 0x113429b85330b06 0x14ee1db835b088e 0x14c44d586cb0129 0x1fbc0d48c1b0856) (w 0x208429d8495018a 0x111c006800b100a 0xd6c1db844b064a 0x26fc60d442b8356))) (q (q (w 0xedc1ad88bd0856 0x6e438b442b8196 0x32e065842b0a63 0x125429b8a6d0b05) (w 0x10ae3ca83b704e2 0x32e39f80cb0cd9 0x10ac11f8b6b1855 0xd6c1ee8447089a)) (q (w 0x31441db80cb04e2 0xdc40ce40cb8196 0x3b4358840d047f 0xdc60dc876f0dca) (w 0x72c56e84690e01 0x6dc32786ff15ae 0x1c5c4028b9b0bfa 0x1fbc062825d06b6)))) (q (q (q (w 0x9ac069800b001a 0x20b437f426b8596 0x20b2206c1ab0396 0xdc19a86ff035e) (w 0x31412e840d025e 0x1c5c005800d0fde 0x223219ac71701f6 0x724099812f006e)) (q (w 0x1fbc062835b066a 0x4be069800b001a 0x71445481bd0dfd 0x21940d58a170e2e) (w 0x16bc09786c900e6 0x77433a87df0c0e 0x9ac39f80ef04ea 0x2c00687ef018a))) (q (q (w 0x2aca039c76f0196 0x34c005800d0fde 0x16c44d440c586b6 0x14ac3d1868909ca) (w 0xe44065828f05c6 0x127a097c43d075a 0x6f6065835b114e 0x1e220eec92d0861)) (q (w 0x9ae0658265121e 0xcf445387c9025d 0x9941ad826b16fe 0x5f4466412f8196) (w 0x4bc24e417d90fa 0x4be06582cb0e7e 0xdbc3f8407180e2 0x24a13ac78904d7))))) (q (q (q (q (w 0x22a413a887d025e 0x1c6038800d0016 0x20444318677122d 0x2dd4097c1190d5e) (w 0x1cac05982cb0e2e 0x24244c180d3019a 0x1cfa066c0cb0f12 0x201434280cd1116)) (q (w 0x5ba066c0cb0722 0x28240d780d3925a 0x1274226880d05ee 0x2dfc4668069011a) (w 0x33426b833d10fa 0x32c1ad83ad00e2 0x26ac2234071837a 0x3b40d9848c819b))) (q (q (w 0x3143b780730dca 0x1ce38b80710ec2 0x31638b83710ec1 0x51c03e8b8d047d) (w 0x6e408c85d30d62 0x1c43b0872b0166 0x6be38b876f01f6 0x2dda0d9c80b0901)) (q (w 0x41438b81b7006e 0x6dc03282e6837b 0x3541d681bd05c6 0x4145cd81dd01b2) (w 0x2cc06281af0e7e 0x1c5c065807106b6 0x3428f41af80e6 0x6de0d783b306b6)))) (q (q (q (w 0xa9c3c989e50199 0x1c5c37281ad0dfe 0x33639f87df0b5e 0x33460980d903b9) (w 0x32c1ad80b3036e 0x1ce0d783b300e6 0x6ac0d48069040d 0x3f414c40cd8232)) (q (w 0xadc10b82370b4a 0x6a403481e5151e 0x16ac40285fd1736 0x6b608c829f0bea) (w 0x31020d7c72b036a 0x1ffc0d7876f0766 0x1c4059829104ca 0xd6c03981030196))) (q (q (w 0x1ca038c0731672 0x15e03880570596 0x1c637f81410345 0x2d9c4df4073838a) (w 0x36406a813301de 0x1cc0388c0b0772 0x1dbc1cc81030ffe 0x892038c0570ef6)) (q (w 0x125c33a89610b86 0x50439587dd037e 0x15c08c877b0dfe 0x205c24c878280e7) (w 0x1cfc04688a904ea 0x101c10040cb80d2 0x20fc5888925064e 0x1f7c31687610f06))))))) (q (q (q (q (q (q (w 0x46439f86af0cc2 0x1e244c18b20835f 0x1abc33781af0932 0x6a403480cb0ec2) (w 0x15c3bd8073038a 0x2e5c038876f0206 0x72404681a880e3 0x32e0d583cc80e7)) (q (w 0x181c06582950359 0x40c39580b30cea 0x1c6038873f0ede 0x1f740a0822508d9) (w 0x4643bd872b0dfe 0x30ac22689ce835b 0x6b404f84050f66 0x794066824300ae))) (q (q (w 0x6a403480951736 0x19d430385c30196 0x1cac059800d0016 0x464038873f0206) (w 0x1bc2cd8736812b 0x1abc40b881100da 0x2cc61e87830bda 0x46439f81030e56)) (q (w 0x1be21087fe80db 0x1cc36488a900da 0xb2c0818071012a 0x1612038c7ad00db) (w 0x1a7404ac32510d2 0x19d42cb82111306 0x15c09d877b12a6 0x1dbc03783fe813f)))) (q (q (q (w 0x40c03682cb01a2 0x3941cc81a280df 0x27c15287950f26 0x1bfc09d80570ef6) (w 0x1b4037873f02a6 0x1cfc27f80710596 0xaa419b406d8596 0x254c11c8b9c80df)) (q (w 0x18cc0a48c5480e3 0x113c28a861716ca 0x4642d0409f8232 0x1e08c80068197) (w 0x169a072c1190b49 0x46424541498232 0x6b608c86168347 0x208a0d7c1190c35))) (q (q (w 0x46430e41b58232 0x6f608c82da836f 0x167a0e4c1190b35 0x46450d41dd8232) (w 0xa3e08c82d8840f 0x2dc2153c1191509 0x4645b942d98232 0xc9e08c87b485b7)) (q (w 0x216a19ac1190d1d 0x46442543378232 0xd6608c835886b7 0x1db21b7c11915dd) (w 0x46431d43718232 0xee608c899a875b 0x7921e6c1190821 0x46442e41e58232))))) (q (q (q (q (w 0x104608c8b88881b 0x1852215c11911a1 0x46411244318232 0x10f608c8bf0844b) (w 0x2d7a236c11918b5 0x46410044818232 0xa608c80288403 0x2fa245c1190a29)) (q (w 0xb943cc40bf8232 0x6c60d884308233 0x1eca1bcc00906f1 0x1442ce416b82d6) (w 0xfb4205896e80a3 0x17d4402863f0bfa 0x23a417b8b31027e 0x11241658499101a))) (q (q (w 0xddc17283910a9a 0x10c619f844b0756 0x1ada27fc9431399 0x1ae227fc4ff0462) (w 0x23d427f85158462 0x2ccc01e86cc89ff 0x2e7400482430492 0xdec218865904a2)) (q (w 0xb2c006800916f6 0xcfc22583ab0a9a 0x307412888f88863 0x6ac47a8b311612) (w 0x87228fc00d0012 0xc6c02e80ab0452 0x21c4f58a0300be 0x147c2188acf067e)))) (q (q (q (w 0x1a427f405d8596 0xb2c02e859d010e 0x30ec0cf862880bb 0x21c45485e71306) (w 0xcfc224844d00d2 0xb8c1b1891f06f6 0x147c218805d0342 0xcfc224844b0756)) (q (w 0x220202ec0510596 0x9245b440ab8f9e 0x30dc055419f8d72 0x17419f800d093a) (w 0x2ae3ac871680bb 0x6861e883d70265 0x207420580fb0e35 0x1a6c1f683f30ae6))) (q (q (w 0x94210ec4db05ca 0x16740478009001a 0x15343e4849c8453 0x288432a43d1867e) (w 0xc6c41481370ed6 0x8a4406869b10de 0x174004812309b6 0x34440859d011e)) (q (w 0x206c22583d307a2 0x1be2091c33f0892 0x22a403480fb02ca 0x48c1bb416594de) (w 0x23c043846b039e 0x48e19f84490b3a 0x28a4396881d1855 0x5941bb865905ca)))))) (q (q (q (q (q (w 0x8a42ce808700d2 0x11341c883d109b6 0x112c091844907a6 0x29ba0b2c05d067e) (w 0xd8c615881d1266 0xb9417b872d05c6 0x21c034816506ee 0x17426d82290b3a)) (q (w 0xf4c226839107a2 0x59619f844b0892 0x139c47486730611 0x1f042c2871b06ee) (w 0x19d4615869d0816 0x2409181650e3a 0x8a42ce808f010e 0x11341e8805d09b6))) (q (q (w 0x872091c33f0892 0xb9425486630c82 0x1c2438981eb06ee 0x207440f892682cb) (w 0xb9434d85730e86 0x59426d837702fa 0x1264296836313f6 0x1134091805309ca)) (q (w 0x220422583910892 0x23c11483d1001a 0x2419f805d0b3a 0x2a44007805180a2) (w 0x1761d8844680a7 0x1c72047c1c90369 0xc1451e41238372 0x13f448f827682cb)))) (q (q (q (w 0xc341a9889c82fb 0x87611f86b0839f 0x7f4114c2211431 0xadc02382b8847f) (w 0x364017800e808f 0x9de0e58133026e 0xc1648582950ba5 0x18c40358077071d)) (q (w 0x114424581bd0392 0x7242d141bd889e 0x2c8c19e8052867f 0xf5e08184ce87a3) (w 0x40c06c8a6105c5 0x10c61c0842a87e7 0x11461758ad10fbd 0x1572254c2650e7d))) (q (q (w 0x1d8227fc2bf12be 0x147e121824b11c6 0xe5e0cb807d072d 0xe5a25bc4b71579) (w 0x27e2e98197013e 0x4021cbc1c90915 0xe1404f410183ba 0x191c2d783810706)) (q (w 0x10640fb409f8fbe 0x84c10b833e83ef 0x85c19b433f83a6 0x16c415c89530426) (w 0x10843ce43379736 0x14ee19d8a088833 0x5d209cc9ab0271 0x70c3674175876a))))) (q (q (q (q (w 0x15762108a2a8a93 0x2242ae82cb10ad 0x100445684028abb 0x15a60e186c48acb) (w 0x4242b9c2a1066d 0x6a409d82cb0022 0x9e40d581170aba 0x23d42cc89aa8abb)) (q (w 0x7822c3c55d183a 0x14c42c5c25717ca 0xda4117810f070a 0x22c55f89590882) (w 0x19405885870152 0xbc0d588f50f66 0x11062ae8b09183a 0x8b40f0825715e5))) (q (q (w 0x1104173818901c2 0x2a4058808b157e 0x161c0d587b300ca 0x3074584802f11ea) (w 0x43c01781370aba 0x15740d58c1d1612 0x11062ae8c1c85cf 0x110408781731611)) (q (w 0xa720b9c55d0356 0x6ac05480230a5e 0x8e58488f500ca 0x2d0424c826b1791) (w 0x183401181090776 0x1a408782e712b2 0xbc05480b10486 0x23d43d980650356)))) (q (q (q (w 0x30742ae81731612 0x56422240238aba 0x2b1c00741738766 0x5ce47a802302e6) (w 0x205c5a084c512e5 0x2c403482430406 0x3c02f81ab0152 0x307401b88f50046)) (q (w 0x2afc57982911612 0x424088813684d7 0x11a43d981ab04d6 0x2c2460e89ab006e) (w 0x8c007817300a2 0x1ecc365426b91ea 0x9ac08380d91356 0x23d460e817308d2))) (q (q (w 0x2a3409141739612 0x9ae47a83b302b2 0x38c173cc2505c5 0x17c08f80550676) (w 0x9ac091800f08d6 0x23d460e80230356 0x5da135c1731612 0x17c1ca818901c2)) (q (w 0xcec5f182e68883 0x30740d5805f00aa 0xa6a173cb0911ea 0xa6e23489ab006e) (w 0xa6c0c3828315b9 0x3c06c83b31826 0x307401181ab05ce 0x2fa42be8b0911ea)))))))) (q (q (q (q (q (q (w 0x8c47a817304d6 0x44c0ae83a282e7 0x9ac011800e84d7 0xc6c09b429b82e6) (w 0x2824234841f12da 0x42c0d480550892 0xa8c05341378356 0xa6c09b82cb0212)) (q (w 0x31340d4413782e6 0x4dc13c8bf90216 0x5cc0d5826b0046 0x4dc0af800e826f) (w 0x4de011817304d6 0x257421081bf0e45 0x59c06882790596 0x1bbc066415f826e))) (q (q (w 0x3c0598b9b037e 0x8c0af82cb0212 0x26120afc2790216 0x161450241678276) (w 0x1f7c441869d0c8e 0x96c27e85050cea 0xb8c1b484e7046a 0x11cc1bd80a9006e)) (q (w 0x42409b81670a42 0x13402c813b0596 0x2fe40af80850352 0x1360d582790216) (w 0x1fa202cc40507d1 0x106c604415f804e 0x4dc0af88b90356 0x42c0af4167809a)))) (q (q (q (w 0x13409b8167050e 0xa1c267800e82cf 0x7b20b9c08d0046 0x5ce0b988b900b6) (w 0x2a405682090075 0x7b608582788077 0x2e1a0afc13702bd 0x6ac007820982a6)) (q (w 0x8d603282870046 0x243c39480cd1735 0x364460822b04ca 0xd8c00780b302a6) (w 0x57c11a8345003a 0xa1c16581090046 0x4dc0b3817303da 0xed20afc04d00ca))) (q (q (w 0xb8c45883910322 0xb8a0b9c2cb0212 0x5cc00742359162 0x59c0f682870046) (w 0x235a0afc15f009a 0x5ac1da416782aa 0x15a447783e905fe 0xfca0b5c417102e)) (q (w 0x22a428e86270072 0x20e4034816b0486 0x42400781530352 0x8c0d581670596) (w 0x2cea01cc4170216 0x3c01181ab02a6 0x5ae20b810b0046 0xd8c2b0893303e1))))) (q (q (q (q (w 0x159417d895f07f6 0x5ac00682cb0f52 0x8c01c801d156e 0x12da01cc4170216) (w 0x159417287df0c5a 0x10641528c5c82e7 0xb14280850502e6 0x42455b800d0466)) (q (w 0x62414480690596 0x42c0d4804b030a 0x55409b8039082e 0x1340d5815f02d6) (w 0x6a4025805506d2 0x4dc01c84170216 0x6ac0af816b02aa 0x90c3734173809a))) (q (q (w 0x17ac17d8569102e 0x38c0b982e312da 0x424034804b030a 0x5ac0aa82cb0352) (w 0xe420b810b0356 0x12e09b804d02be 0xffc17a81a105c5 0x1ecc08581ab12da)) (q (w 0x90c28d88a882d7 0x5cc1dd837a82e7 0xd841b387c90ad2 0x4240b5800f0412) (w 0xe402581670596 0x1340af84170216 0xe609b80230356 0x311a025c3210f35)))) (q (q (q (w 0xe9c1fe404d8582 0x59e2a5849482bf 0xe4011803d0599 0x5ce1da83fe82d7) (w 0x5ae01c816b0d05 0x2afa0d0c5390b01 0x90c1dd41ed870a 0x17c09380b10152)) (q (w 0x14c429b857e83e3 0x257c4dc81230aee 0x2f2401a803703c2 0x6ac04389eb17b2) (w 0x113458488f5183a 0x3c0838172810f 0x8c00e839f010e 0x2aa20b9cc1d0842))) (q (q (w 0x174212dc421020e 0x21c02d8a290ab6 0xc8c12d800f13d6 0x23d401186b312be) (w 0x6ac60e84211612 0x21ec2bd408782e6 0x5cc04385450aaa 0x21e60e84210046)) (q (w 0x10843c58aff0ff5 0x221c365884282e7 0x5cc08380d91072 0x108458488f50046) (w 0x3445f04173983a 0x36441c83ff05c6 0xb942fc40d1820e 0x96e1ff84010ee2)))))) (q (q (q (q (q (w 0x58c145804d02ed 0x197c12d81270ba2 0x2f6405680350bea 0x344007825100be) (w 0x23d401181730d66 0x30742108b411612 0xe40b581ab010e 0x2941714173826e)) (q (w 0x62c57d822f01c6 0xdc0bb844103c2 0x17c5ec80ad006a 0x30740d5800f04a2) (w 0x342052cb0911ea 0x2b212dc1070796 0x58c1ca817702d2 0x7c4084428980be))) (q (q (w 0x11020f8c1ab0222 0xa6e05880a902d2 0x7c420083070636 0x3c052805f0512) (w 0x5cc3ce839f04b6 0x23d409b8023010e 0x30742108b411612 0x21e0b580390356)) (q (w 0x4ca052c05f0535 0x5ae06c81070356 0x10840b9c90d0d05 0xd743e4801d02d6) (w 0x4dc4af82e30246 0x113404388390072 0x7c620f86ca82d7 0x139c402889509b1)))) (q (q (q (w 0x2f241a5832906d2 0x2afc5d7800d0932 0x25c5e8812284b7 0x8cc40288210342) (w 0x25e01181ab09ce 0xa263ef86470965 0xa2214dc9850211 0x96c04b8369064a)) (q (w 0x4ec5238baf0d06 0x3440c2818b0842 0x7c4171816b00ca 0x3401c81370356) (w 0x3640438839020e 0xe447a80391612 0x15ec257829a801b 0x11345d7814b02e6))) (q (q (w 0x742b6895f0246 0x23d4043813707d2 0x31144e940978072 0x113404b890d0d06) (w 0x742b6895f0246 0x23d4043813707d2 0x49c1ff40978072 0x38c02683bf014a)) (q (w 0x261409d83950312 0x6ac48c88350212 0x34007805f026e 0x25c58488f50046) (w 0xefa068c039010e 0x6ac08883ff1812 0xe400688f5026e 0xe406883c682d7))))) (q (q (q (q (w 0xfe40af40d182d6 0x5ae273867e82bf 0x4cc0af82e306d2 0x2f240f083290516) (w 0x126401a8037045a 0x4ec0b480a9015a 0x6ac0c2811f02c6 0xfa455f8137175e)) (q (w 0x34007805f010e 0xe458488f50046 0x9d2099c0d1012e 0x13424c8257070a) (w 0x2a4052824300d2 0x4dc0d581270162 0x17c04383e9157e 0x2c24011800d001e))) (q (q (w 0x23d409980d1012e 0x312c05640a58072 0x1340f081770466 0x100417d82e313b6) (w 0x17c04381ab014a 0x2c24011800d001e 0x4cc07180e1012e 0x2a5a052c03911ea)) (q (w 0xdc0f082e3045e 0x5a405480ad006a 0x38407180a517e6 0x3c02f80970266) (w 0x8c0d588f51612 0x25e0068039026e 0x2fcc0c5816908b9 0x29658488f50356)))) (q (q (q (w 0x1f24091890d0039 0x2942268a1f12be 0x1a0c09b841f010e 0x34007805f0842) (w 0x25c58488f50046 0x284c09140a58072 0x2c647a844d12be 0x139c28086f71791)) (q (w 0x2c41b489cf0882 0x6ac40288951042 0x2c658488f500be 0x2f2427382430bd1) (w 0x7424c8369139e 0x1540b48abf0162 0x2ebc043806904a2 0x106c20f82e3026e))) (q (q (w 0x3c02f84210d06 0x2c2447a8023001a 0x5aa02ac039012e 0x2f2409d83690652) (w 0x7424c8395023e 0x2c2447a805f175e 0x29b40d040d1957e 0x47c1b4412789ce)) (w 0x47e58488f500be 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,10256632915856673923083),(2,986362543550120025),(3,1805962143481282566),(6,118207768846369),(10,91284746525816695933976616),(14,995415378846400626),(16,14161666199),(17,14429511713),(19,10201292833),(20,27808651550416139016486945),(21,136903090692231),(22,113811735502881),(24,6752269527285920596103),(25,968389382498607239),(28,14429708321),(29,60452194623461913275760774),(30,126456119214201),(31,986406528108871734),(34,119309226369078),(35,21072592907),(37,9298276034508116336695),(38,139100905865373),(40,14698537099),(41,990912328437940358),(42,118207768813601),(43,131956093378672),(44,127008023109721),(45,113813211979915),(46,990912328974418034),(48,563016480049553440),(51,1139523417747366029),(54,131952066846832),(55,3357663229977238437913),(56,2147696655),(57,7637668203529170501777),(67,15436800033),(71,25390246441284282597064710),(74,14020583935398569017419),(75,118761685458977),(79,284753715012866976359983079450),(82,118210117705761),(83,10200817688),(85,131951998795806),(88,19823902057664606594024433485671977111688430870561),(90,9335137998015349260457),(95,2312449737668424247267662166745110),(96,1121514518407086194),(97,1117019163707261062),(98,8855401038961144168560),(100,13208954253492609671238),(101,1787947744971800582),(102,1072104134504741744457835356178),(103,9335174030111171895410),(104,314457132859060437242267599340417531658273),(105,5111761479097403692756947240747022),(107,76473745632143375913828466),(109,1058466322848080019),(114,1823976541990764550),(119,103916064104563),(128,212942008510136900825406062598),(132,12214255649),(140,7342159966391041777686),(142,188591442939127396983614972248115820115652382928502898),(143,71334740847980348473172001),(144,1878069771741388831),(145,138549069316129),(147,130300517490803),(148,616559730283776518244101374091),(149,4766911016672049768654339180806282),(151,32340684325247073569202194),(152,1139543211708235809),(154,708177872841365307330000511008),(155,14698602529),(156,71032472544650382047158386),(159,1753174),(162,2332729671694228797331117286088726),(164,1841990940500246534),(176,8117553791811875733642),(178,1044962121572868231),(179,1121513419297931378),(182,132504641413265),(183,41875550036765931051064911796199702542),(184,33853797224871843798065186),(186,1098996516981465202),(188,1504245711217672223),(190,132506923425997),(191,10670751777),(192,62129655578656),(199,8670956116770867437683),(200,7718191159),(202,1288047087694594070),(203,1288047087694594062),(204,1288047087694561294),(205,3948013107173992423450),(206,48384350666774),(207,11142887349704456388622),(209,1012721393541430119660534218762),(210,76171477306278366437564558),(211,1121528812796190873),(214,218258695880776),(215,222656742391880),(216,50030061019165),(217,27489871306774),(218,213310893555784),(219,224306009833544),(221,1139547610627252338),(222,2271860159962013048732082250047494),(228,1751918947952836614),(230,74961555222847426265235570),(231,28110587785330631150485510),(236,1819482839713120290),(237,1085496167889346736),(238,1769933346462318598),(242,15975128092202537992206),(243,532377692914555063382530179212),(246,113260301787169),(247,10847144912192706764806),(249,8892371075658583056529),(250,1040453024588947570),(251,136903627808882),(252,940939006552489657315124207647),(253,68727060914268),(255,856725237389638850569405431838),(256,504460888599330892),(257,100067437764751),(258,126458535698571),(259,36272091640008665385730100),(260,66496823753066854348906636),(261,196819494297673),(262,5903674260600472608903),(263,136905372786861),(266,1360149216785522730),(270,3247018813573319352342),(273,172630640795674),(274,703177750891688272809607536666),(275,7489733916781694935066),(276,34456378337087414027485202),(277,1062978718233239690),(280,262161),(282,968390482211733654),(285,166033839439910),(287,4206100871226490970130),(294,14316114619602106056721),(300,9335169526511543910515),(308,11289920813158069854226),(309,120410952949907),(310,100617462112370),(311,8892109854235006476424),(312,100617327632498),(315,7969700589106730508426),(316,1245217),(319,87421711769734),(320,9187514494833447780466),(323,716158662482206859),(327,19109802627393729415829663466943430688),(339,1841990941372801030),(345,74957828277907669257617432),(350,10604380190),(355,15975393807879759020064),(356,9335151492319476555933),(361,75259875432023019672190998),(362,1139547611097522290),(363,9187564045424666427506),(364,222659493994568),(365,224308761436232),(367,9187577554024525390034),(375,1139547609352470709),(377,6937391256114866212516770131591240),(382,76473745654661374050680946),(384,73753072219680453824766066),(385,7248633898),(386,30238717501466),(391,123323642009942486707142694),(394,1139547061341700301),(395,226507784880220),(398,1049459124130234482),(399,1396146124410241031),(403,68727060914208),(405,225331686728060015308360130586),(406,15052948530999511834634),(407,8671010167668145250461),(408,12175328519691929477130),(409,1711504755987808345),(410,1823976542863245327),(411,30239254331398),(415,234210822807764998),(416,129206509101195),(419,114860940492682695988174880),(420,126454307012641),(422,14228717645),(427,9335137998565105172637),(428,37480722275694266527842348),(429,1751918948825391110),(431,1612415116274950179),(439,224306613780509),(440,940872212183331217602410586146),(441,1504245711217672206),(442,136349911810081),(444,65289927286995357590036615),(457,1040449724912812182),(458,66496713050082214595928203),(459,28110882937739409526702086),(464,119858982232154),(469,120410819158130),(470,37481165033591828967522336),(471,117112149532786),(472,120410953375858),(475,120410684416114),(476,62128514154525),(477,78621994049584),(478,579422134970316159343226077299),(481,986406530055766216),(486,224306345377817),(487,1135043459901522009),(488,129207382008015),(491,5866771764703640297614),(494,8080642278820318175346),(496,626470506330044367624853905523),(497,118211392823431),(498,9335020892325443477618),(500,127008090284239),(501,8670956121173276180594),(502,1540279456911474758),(503,1540279456911474710),(504,1540279456911376406),(505,40047293748989299493529522600487837832),(506,977399330801049742),(518,264934885918619034886045122578),(520,1115641479014811705656825453035526),(522,17594266632209),(529,19261169696),(530,136904701452441),(531,8486470661086043594866),(532,189168778616193046),(533,224306345467980),(536,224306345467983),(537,563013181514670106),(538,43432857034778),(539,465521732008362287325348680160725941960710),(540,1558296054712582170),(541,981897970612166682),(542,15054128499941211496480),(543,4575283464424284102690),(552,463918595677175822),(556,517963990832963606),(561,563016481593057367),(566,10588845448168846106650),(568,136355549462560),(570,138550679928953),(571,986407080079573106),(573,8389558363),(574,172627016982570),(575,16711876725),(576,3691307034),(577,124829228345221518832894039),(578,172629432877087),(579,1085497268340605066),(580,139104664068210),(581,213311497658440),(582,43432857034774),(585,1751943688038268943),(586,134154512908402),(587,193520221224992),(588,15772475506),(590,1884275),(591,1917043),(593,963141228878298764383592112151),(594,6980165670),(596,1080963973845483571),(600,13356032115),(604,1117024664419754118),(605,8670947113974021800089),(607,7464223873909382567507512227364898),(608,886401340035455289215431262242),(615,5866771763054372855950),(616,916113110199325978817133379618),(617,9187564045973415370897),(618,16443138162),(621,14362787926),(628,9335174030107010637969),(630,1117012564825276443),(632,563012631691255822),(633,136355146809450),(634,277331515939561726010775109666),(635,120960977133715),(636,7181254698),(639,1139543210299138205),(644,1121528812594897041),(645,14831779872),(646,9335151511563212128460),(647,226507784880219),(649,9187464955233519714418),(650,86871082532894),(652,1121528813870096557),(655,1121523314633326641),(656,968391028141899890),(657,4612203982414462312462),(660,21476286496),(662,16443400306),(664,131951999451169),(665,139104933027954),(666,139104664330354),(669,8080597252170094690443),(673,136904701575367),(675,409857804808216601),(676,138548129792033),(677,136905641074802),(678,986406529451376754),(679,1139547610761887858),(680,1121528813870030962),(681,9335169523761758765171),(687,9187564043225643262066),(688,16107815056),(689,1135044010865754227),(692,126453501706273),(693,4612231017210393067552),(694,8523377665534265466995),(697,3691200518),(709,4888498997243673505470507622998152),(712,1117012560395837527),(714,986407080079966322),(716,118210990121095),(721,1747425245675192354),(724,1842000837849972770),(726,136355549659191),(727,3514655),(728,3547451),(729,131955220398112),(731,3318031),(732,3186967),(733,9335174026808475754610),(735,3318039),(736,3318043),(739,3514653),(742,579422437386274564424498511987),(745,17594266632214),(746,12765628834200420999199),(747,100615582834826),(749,3187015),(750,252556090431464455613664477190),(751,9335174018015335997554),(752,3219805),(755,26391097901070),(757,128107534688406),(758,1080990366620844071),(759,3547439),(760,282266651374322594358569009170),(762,420),(763,3547447),(765,3383611),(766,3416379),(767,1288079526508888095),(769,972895729294139506),(770,10551929453568162258970),(773,3088705),(775,235297636040719),(776,3547457),(777,118761685926023),(780,3318091),(783,3318099),(785,32039633624114613744893962),(789,3481935),(790,3514703),(794,3187027),(795,9335169526511208865992),(799,3449175),(800,3514711),(802,3416411),(803,3514715),(804,113812943659143),(807,172626681258013),(811,3514721),(814,199025228603434),(815,3449191),(816,3481959),(820,1000367381845531622602755604514),(821,3383659),(826,413),(829,9187446939189165613191),(830,1139544862318485724),(833,136350046027809),(834,3416435),(835,3449203),(837,876570),(840,8634116677871190270156),(842,3449209),(843,118211594215559),(844,1053962173465329862),(845,1049465171377447046),(848,12618090910408166268998),(852,3039553),(853,8080646800015688802418),(855,424),(856,17594266599438),(862,990912325082046578),(864,69521130730605173787492486),(878,139104932921458),(908,9335137998015349202993),(913,136351656935452),(923,1747562685366845474),(928,8080367507011749019670),(937,75263639076759851607670918),(940,925728),(953,1053963273782313099),(958,138554572242993),(968,986406526230118514),(971,50029926801422),(974,139104932790386),(975,136355549659256),(978,3383583),(979,972895730905047175),(981,1135026963468754974),(983,1288079523354763286),(985,119311441690777),(988,50583440850976),(989,13893189647),(990,1058466873409683663),(993,9335169526510470668403),(994,1747463178826350626),(995,129207314800711),(996,127008023109834),(997,990912328840241299),(1000,129206509478030),(1001,3547423),(1002,118211392708743),(1003,1360143716006101034),(1004,508966138500431886),(1006,1080983767806247005),(1007,428),(1008,8634067138824910782578),(1009,13892698183),(1010,113812742332561),(1011,968386083359498375),(1013,1288079523354763278),(1014,995412626375909526),(1016,166033436835854),(1017,1771076599854733148174),(1018,26391097901082),(1019,139104396075240),(1020,990912328974811250),(1022,69823546729544850863652978),(1023,136355549462640),(1025,3383643),(1026,416),(1027,63225609928730),(1033,26390829465614),(1034,60149335690997480485543961),(1035,56628540211214),(1037,139103053766856),(1038,1117010367546597430),(1040,3416445),(1043,127008023109774),(1045,343),(1047,139104395829424),(1048,113812742324363),(1049,990912328639283339),(1050,9187518998982964994201),(1051,846853145309220565352855535686),(1053,972895727683526770),(1054,1035914786183626779),(1055,827016490278240978391219650574),(1059,129206173802669),(1060,127007485706375),(1062,481935193209569311),(1063,120410080493651),(1064,1414192958781399082),(1065,118211392684167),(1066,27649245216),(1071,9298275992726473170974),(1072,9335174030106943537182),(1073,166033436753934),(1075,136355146186807),(1077,16644243511),(1078,21475098641),(1080,1040449725651321031),(1081,136905372827849),(1083,76473745654662473360932978),(1084,196819494158391),(1086,129207314800782),(1087,1139547608613855346),(1088,8080637785666051260531),(1089,138553096110173),(1090,846820507706706249576388157522),(1091,8486470663288824971398),(1095,139104060407989),(1096,172631043530778),(1097,75264229273503114548084790),(1098,3416427),(1099,7563957791726800871560),(1100,409642),(1101,132506990731465),(1103,139104597278893),(1104,131956832059494),(1106,21073059890),(1107,1058466323049865370),(1111,8523364149785433104498),(1112,118211594494102),(1113,196825936879654),(1114,1117025214578606280),(1117,16174129201),(1118,120410617782426),(1119,208915598835803),(1120,56825306493165181198278796),(1121,1139547609687761010),(1122,16712106089),(1123,132506990739505),(1124,1139543212648243404),(1125,927828395126538267),(1126,129207314800838),(1130,68725584314442),(1134,1139531664151781490),(1135,8670956121169920614514),(1137,136905372786864),(1139,16174096433),(1140,9298280541963685781725),(1141,7785570386),(1143,1040449725517127830),(1145,409875950105526301),(1146,10604478497),(1151,119857237147681),(1152,10552519480644684996622),(1153,68725382578205),(1154,68725584363552),(1155,9187564043219535364128),(1157,409626),(1158,68727597850716),(1159,876594),(1160,13893189767),(1162,1035945575932575944),(1163,3221569574),(1165,139104932995288),(1168,1058472370632253645),(1169,139104396075040),(1170,463919145969901590),(1171,1585333595462623264),(1172,136905573965977),(1174,1080950782457413659),(1175,1117025214175707245),(1179,414381199335882783),(1180,36574212144214308915871762),(1182,9335137995815588044944),(1183,1040449725516931207),(1184,8486430102296889712670),(1188,6107537434),(1190,76473745650166570851860680),(1191,1860107607080788010),(1192,9335174027361318961352),(1193,344090),(1194,1139543212648267957),(1197,106394622792125097779626016),(1199,139103053611165),(1200,393245),(1208,1044962120432017577),(1210,76473450488742895968469198),(1211,6107168799),(1212,1630442169705398379),(1213,1058466873409265803),(1214,1058466873409249419),(1217,131957099724843),(1218,7717969946),(1219,563013731270459424),(1221,1040450275608289415),(1222,9335137998014275797193),(1223,1139543212648243401),(1224,10552519508132475691030),(1225,63475173277808086433841299),(1226,1053956122929676426),(1227,1288072926284996630),(1230,1666466566462398514),(1231,120960977158219),(1237,121510733349021),(1238,1040450275608092807),(1239,1139547611097555175),(1241,1139544862318362829),(1242,1121523315238314134),(1244,8892109854235006476430),(1245,1085466478122434705),(1246,136903762043084),(1247,136903761952921),(1248,136905372786904),(1249,136905372664009),(1250,1139539913106604205),(1252,100616455241779),(1253,139104932921525),(1254,1288047087694618638),(1258,1139543211641249949),(1259,1139539913106366621),(1261,7969754636150751019153),(1262,1121528814138458288),(1263,68727597662240),(1265,75264118746180301813514390),(1267,130306826453197),(1269,129206508986507),(1271,129206509478086),(1272,86871888846983),(1273,1085497818096500936),(1274,16712007797),(1275,1585335794418778144),(1276,1035947225669820618),(1277,1058466323519627468),(1279,1612345297286586423),(1280,139104932790485),(1284,986399382491603098),(1287,127007486197961),(1288,1058472920723677391),(1289,1711436585998639196),(1290,113812943544455),(1291,10551929453568162258958),(1292,4206100871226155401234),(1295,121510599155912),(1298,1135039612953886923),(1303,10551947485560401297439),(1305,103916064104594),(1306,139104396075184),(1308,896368328807712180498529353738),(1309,1558296054712647711),(1311,1044962121035997319),(1313,47455983799181518172184717),(1316,97867676237974),(1317,136905574113449),(1318,113812943519879),(1321,50033685037085),(1325,139104932790453),(1329,1085495068377948360),(1332,57490977024712531805799826911482036230),(1336,562999987106349088),(1338,100065222451254),(1340,216190376380383246),(1341,16644489368),(1342,9150404803113427607606),(1344,131955221250102),(1347,208915598639157),(1348,213308745850914),(1349,7181058074),(1351,222104838873122),(1352,120960977551507),(1353,1139544860908757149),(1354,113809856544902),(1357,113809252556943),(1360,119856968712247),(1362,1139531116342476954),(1363,118209782145162),(1365,136350046289950),(1368,127007485845639),(1370,9187564045424532250829),(1373,8523328107792261324935),(1374,131956026753114),(1375,113260301500449),(1376,1117012564556595289),(1377,8043465012764586795031),(1381,113259899133976),(1383,16107307040),(1385,1139544861982433437),(1386,932325396946477194),(1387,1139531116342124698),(1388,1085466478122467473),(1389,132503232192657),(1390,76170444013849974603464852),(1391,8117553796209922244754),(1394,1139544862318485692),(1395,517964540790104090),(1397,1139544861982810317),(1398,24294293611),(1402,136904701575369),(1403,136350045495326),(1404,12765664862997775466522),(1406,136353804386393),(1407,8597218685024632193230),(1409,1058472916629209118),(1410,8634058125027981770890),(1411,136905372278929),(1412,10604380193),(1418,3506207),(1420,9335169526511208923336),(1421,126457662546022),(1422,136904768463029),(1423,11585068718336885735464),(1425,129207314800775),(1427,128103306305670),(1430,128652524994593),(1431,1711504762094985308),(1433,1121528812595151024),(1435,968374535332282392),(1438,111833718681875605451677746),(1439,132506654679185),(1440,126454441230369),(1441,1040418382992457758),(1444,119857236664347),(1445,75264635318065312367788238),(1447,75264635367604908268863694),(1449,128655074705451),(1451,1630433370859986986),(1452,9335038901779036364947),(1453,1117019163639873575),(1456,21475762208),(1457,1396163716931960851),(1460,11142887349698013937678),(1462,29058531360),(1466,100617260548135),(1467,5792966772361025167496),(1468,129207314800655),(1470,127007485730951),(1471,1058466873409659027),(1473,56628540162062),(1477,136905574195431),(1479,1139539912234213546),(1481,1085496717511073962),(1482,136905372786797),(1484,132506654941360),(1485,432),(1486,393248),(1487,1450016),(1488,131955221004312),(1490,1139543212648267893),(1491,66498926925102680015872140),(1493,14563377184),(1495,119857371365409),(1500,1441288232415395872),(1501,136355548954703),(1502,1135026962529230864),(1503,8389492828),(1507,1080983764852793371),(1508,128653464518689),(1509,1139547611097555148),(1510,981897979068268571),(1514,846853145309220564801958363154),(1518,614091105273031192835504939157),(1522,6678442016945168629896),(1524,120407060603014),(1526,136355146301483),(1531,48362678168397189192204428),(1533,8154420235271450837128),(1536,8855491110951476633678),(1537,136353267761230),(1538,7932807100959110078600),(1539,8707854107422428995729),(1541,9187437903399454187670),(1542,1135026966689980494),(1543,1666395090153300023),(1544,1080977170870697999),(1547,128653061865505),(1550,10604445729),(1551,8855473096552094556231),(1552,1117005967486820430),(1553,12618036865563303231567),(1554,7416311777693990502540),(1555,1135043455740772441),(1557,6174736416),(1558,1135039057962598493),(1559,114857251103395488465649742),(1560,1135026961186545691),(1564,9298275991627162337311),(1569,9150553451042148909206),(1570,1121528813870358728),(1575,981884777949028379),(1579,203417369329699),(1582,136349106503713),(1584,56630150881291),(1585,30239992709162),(1586,7181099056)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2400002 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x47c50f817b0161 0x13409180d1024e 0x2a455f8035025a 0x17c0528055104e) (w 0x2ebc00782e30d06 0x107c21088f51612 0x6ac00680970836 0x21c01c81370046)) (q (w 0xcda006c039183a 0x6a4150813b0022 0x3c04481c7022e 0xe0c1e482068047) (w 0x22fc2198061150e 0x20844a48453120a 0x23241bc4035900a 0x13ec41786d709ca))) (q (q (w 0x84c5a9824300de 0x254c5ce873f0422 0xd43a2871f0eb2 0x8c39c800d0e6a) (w 0x55c09d88530596 0x2240e381170352 0x14042a74023801e 0x1941b18184806b)) (q (w 0x146c28e85eb05c6 0x23424e84268073 0x1b202ac113099e 0x29ea030c00d0eb2) (w 0xe4c0c28c45180a 0xe40508203013a 0xb2c1d480c700c2 0x44c2678153038e)))) (q (q (q (w 0x60a030c02300aa 0xe40328adb0506 0x142456c4039846a 0x37406f8c4311c6) (w 0xc0428e406f81b2 0x61c0c280ef013a 0x35401c83d907b6 0x133c16581c700de)) (q (w 0xe608983ff02a6 0xa0c24c850d15b9 0xf641ed818701de 0x3bc00e406f85c2) (w 0x8d403281850306 0x1be1ff80d500de 0x36454082a31595 0x18401c806d00de))) (q (q (w 0x71c13582cb00aa 0x44c267808d02a6 0x79c01d40238046 0x2a4593857a8073) (w 0xb2c0858a7a8077 0xe202ac023050e 0x21400481c707ee 0xe6143810b00be)) (q (w 0x240e3803b00a9 0xa1c085805f010a 0x1e22011c0230072 0xe6121824b0a3a) (w 0xee20083f50805 0x1de439e87290655 0x2f2409f82cb0ebe 0x29a40144055801a))))) (q (q (q (q (w 0x191c02a84090922 0x4fc394875f0fbe 0x244ca8779001a 0x8340ab813b0022) (w 0x2cb40df86fd0356 0xada014cc171792 0x168c39b82130526 0xa8414f81e50926)) (q (w 0x53402ac5ef059e 0x1865cd88050bfa 0x2e6c40285fd00a9 0x2f24165873d0ebe) (w 0x12045b1406f8e52 0x2e6c2fb806100de 0xb2c39e87290ebe 0x1de4006813f1792))) (q (q (w 0x9cc14288c080c3 0x160c3c7406f9466 0x21e22685370b12 0xe6413282d310cd) (w 0xe544608087092a 0x84402882117ee 0x21439e877900c2 0x17c037828701ce)) (q (w 0xb2c014800f02aa 0x2f240d5800d027e 0x305c59681bf0dfa 0x18661289aa8043) (w 0xa1c0428bf70729 0xa4007815500be 0x305c59681bf0dfa 0x840308bc90356)))) (q (q (q (w 0xa4007805f010a 0x305c59681bf0dfa 0xfca010cbc90356 0x61c1b2809b17f6) (w 0x54c06c81031182 0x290c0ed82088053 0x90c12587890052 0xf5c0348b9b03ca)) (q (w 0x1cf401080b30206 0x2cb40df86fd0596 0x6ac3948bc9182e 0xa61c586228043) (w 0x17e06586250661 0xb6c215830d07e1 0x4ec3a0406188b6 0xecc08983fe80df))) (q (q (w 0x6bc33384bc810b 0x2262478b2e810f 0x25e39280bf0eed 0x15ba04dc7d3132d) (w 0xd4c21b409d82e2 0x190418680170082 0x6742e986b11856 0x28622c87250fbe)) (q (w 0x8746158721039d 0x174c3588041002e 0x6743ef864107de 0xbcc2ed848a814b) (w 0x30ac32086a1061a 0x18d40da40a98fbe 0xd4c22b8383106e 0x2c62fa8c2b0c7e)))))) (q (q (q (q (q (w 0x14642af83d9174d 0x149a031c0630a12 0x15c00740c784ca 0x3cc07c81488197) (w 0x2a40a289490856 0x1e04517874481a3 0x74c0e8824081ab 0x37e20583ac81bb)) (q (w 0x3be24482bf15c9 0x9c408281591325 0x2fc3b24103876e 0x294205872f0f0a) (w 0x44e0588734814b 0x2e6c08bc245058d 0x49e5ce8219023f 0xd5a096c2ab1511))) (q (q (w 0x1c640f0413389f6 0x4cc15f82c105a2 0x275444781e0826f 0x54e20781b6828b) (w 0x48a0aac0810f2d 0x2f2423188eb174a 0xe6451d85d5089a 0x554006813f0d06)) (q (w 0x57e0c688050c8a 0x7742f182a503dd 0x5e20b1c2470032 0x186407283310036) (w 0x5a612082b50cd2 0x91c122816310c6 0x264416881470286 0x2ebc3bf8381086a)))) (q (q (q (w 0x17bc04080dd02be 0x1a142d7862d0c22 0x63440287df1736 0x1e6a0afc36b0942) (w 0x12645e4416b89e2 0x3409f814b0336 0x5ce0af818d02aa 0x2db20bbc2b10dbd)) (q (w 0xe84148821910a2 0x1de44028b9b0bfa 0x6345d7877f0932 0x2a3a0afc15f02e6) (w 0x22443a1417385b2 0x5de0bb877e82f7 0x1f220c1c68b0ebd 0xfa41f0898f143e))) (q (q (w 0x16602c813e830b 0x14941218b6d0d11 0x2d60a28537016a 0x7820c3c1c90499) (w 0x131c4b8418991ba 0xdf456a893c8337 0x126417f86911062 0x26ea0cec8af03ea)) (q (w 0x141449e851b111e 0xb320cdc19b0d32 0x4143f641a1831a 0x255436f82e30146) (w 0x3c15889ef06fa 0x226c2558adb16fa 0x1fdc51a825913d6 0x1182051c4fb0efe))))) (q (q (q (q (w 0x178c12e85e10c9e 0x4bc0f181ef053a 0x86414882ab055e 0x1d6c051849e839f) (w 0x73a0edc15f12ee 0x39c07980f9078a 0x66c17283f107da 0x1644615844d06a6)) (q (w 0x2e6c3ef85b10c82 0x67424c813f0ef2 0x12840c6857d03b6 0x25dc3ad877f0e4a) (w 0x12ec0bb419b82be 0x15ba0bbc3e905fe 0x90c25a82d10c16 0x67629c851b0a2e))) (q (q (w 0x1a5416888e70add 0x160435286a30c22 0x67629c819d09ce 0x1dfc0bb813f0b22) (w 0x73e226890c82ef 0xcd41ad80190331 0x1f4c5478a89025e 0x2e74345826704c2)) (q (w 0x1de410c890f1736 0x663c0872502ee 0x2e6c0bbc1171739 0x1264093877883b7) (w 0x1d6c148819b0032 0x660d0897702be 0x62093c4fb0289 0x5542d940198372)))) (q (q (q (w 0x55600c8abd028b 0x1d441380d1027d 0x113c1ac40d180d2 0x196c3408497097e) (w 0x57e1258b6d0716 0xdac25080d10f2d 0x4fa068c72b0296 0x66e202840b07d2)) (q (w 0x55400c875901a1 0x5563ac877a81a3 0x3460dc80d10032 0x1d820f1c0e716e9) (w 0x6ba0f2cbc7086a 0xaea0f3c1d9089e 0x2d8430385fb17da 0x7d6345878883e3))) (q (q (w 0x643ac8bc70932 0x5a200cc1b901a2 0x18b40a3814302c6 0x17bc06e86b10fbe) (w 0x10d412282471736 0xf3421e40d18702 0x58e1c082a90b52 0xaa40f78a8f1025)) (q (w 0x77407285e3055a 0x58c15940e981d2 0x98459e8a8682d3 0x91407482b30a82) (w 0x2045ce879b048e 0x50c3818137091a 0x10d409d813d028e 0xa44250872f0eca))))))) (q (q (q (q (q (q (w 0x19d434e8b9b0c22 0x254a074c8050d0a 0x2e7409d81970472 0xb8c33e83d5088e) (w 0x1f0c27d889b1036 0x1d9a09bcb9b0fa6 0x116c27a40d181a2 0x14e4155890d0b02)) (q (w 0xb44123824501a2 0x2e6c2f7861101ba 0x2e72068c6750d3a 0x1ec390835b025a) (w 0x65a03dc0d10102 0x4dc03d807180e2 0x20143e9868501d2 0x6421684a11736))) (q (q (w 0x1ea068c51109ae 0x1ee21a88050d0a 0x1cd2074c4350ec9 0x4ec07482a5086a) (w 0xb8c33e83d5088e 0x1f0c27d889b1036 0x17bc2518736825b 0x12345cd8899052e)) (q (w 0x1cbc3b2874304ca 0x25f40958a08826f 0x135c216807a8257 0x1444068812d026e) (w 0x34460184a10032 0x2a3c29e88ea81a3 0xe44007801101ca 0x24b456b846b12fa)))) (q (q (q (w 0x63409d81470286 0x2e7421a80570e56 0x2eec1c280d10032 0x4b606885b301a2) (w 0x12845dd838500f5 0x4de3ac879280f7 0x6426b842d00f5 0x3442d9812d01a2)) (q (w 0x3741ad87c480f7 0x3e412382450bde 0x87421a8b9d1736 0x1262068c40b0102) (w 0xa9c218407b80f6 0x1ac410e85d300fa 0x4b6068813e80fb 0x18d416c830d106d))) (q (q (w 0x190422b8a89151e 0x2c545ce89df0556 0x80e3b381ef8816 0x14419e84fb090d) (w 0xa7412e8c388413 0xbdc25880db1356 0x2aec1bb83d1001e 0x36e0288209067a)) (q (w 0x21f4440800b0125 0x63436684150276 0x1ba2049c051067a 0x21f41bb8afd102a) (w 0x4fc19e809301b6 0x11342b540939422 0xf4210ec3d101b7 0x142c0b0422d9356))))) (q (q (q (q (w 0x284409f840b045a 0xcf45078051031a 0x24e03d80190126 0x1d640288b230195) (w 0x24e00c807b0126 0x3ec0d9822d0e05 0x1d0c5088265027e 0x6419e8a0f0126)) (q (w 0x206c1e8416180f6 0x102c2b584748367 0x8ce22683d0845f 0x28440d9813f045e) (w 0x6419e8a0f0126 0x6e424c816100f6 0xcf4507822c80f7 0x58622d890c8127))) (q (q (w 0xf0a0d9c07b093d 0x8b60ad84470a76 0x7c2117c42b0879 0x103c21e41f1827a) (w 0x6de1c08383036e 0x15bc1578313010d 0x2e742ee812e810f 0x94610c82af0556)) (q (w 0x1cfa12bc7590195 0x47c2f342598eb2 0x1d941488bed0102 0x1ec0d9818d0d06) (w 0xec455388ee823f 0x231c5ce425b80a2 0x2bb41bb84e70956 0x13e44028325112a)))) (q (q (q (w 0x99e03d878d17da 0x51c153832d09bd 0x13ac5b687f30ce2 0x12d442480690fb2) (w 0x1af40078011147e 0x92c193879b08d6 0x1e4c0f8870317da 0x47c1b5805104ce)) (q (w 0x1cbc0d98019085a 0x1ec3c6818d0d06 0x7c609e8304823f 0x196a08fc11f0341) (w 0x3a04dc4970136 0x26a133c6bd0ee6 0x22c43fe80e7080a 0x11344d5846508d2))) (q (q (w 0x26e1d8893f04ce 0xac43c881110da1 0x6421a813b027a 0x1a2a135c11f0366) (w 0x9ac139c75f1196 0x125a135c07b031a 0x1944088844d1842 0x2fa433a879100ba)) (q (w 0x24fc03d826b0136 0x26e0d980190762 0x1ec0c680d104e5 0x47c04d812c84d7) (w 0x8c459f86be825b 0x23744ea812d03c2 0x26c09f826b08d6 0x4b600c81b3023e)))))) (q (q (q (q (q (w 0x4b406887210405 0x4fc0d98019085a 0x11b204dc11f0136 0x24b456f89cd089a) (w 0xe1439580570dfe 0x1fd2096c18d0102 0x1d8410c82038496 0x634096875f1196)) (q (w 0xec4235826684d7 0x9ce1d8893f04d6 0x4fc068c0d10b65 0x9ce03d801904e6) (w 0x1f4c4108997185d 0x4444ad865b0ca6 0x11344d588b101ce 0xec449f826b04ce))) (q (q (w 0x1ec13980d1027e 0x26c08f81b30032 0xe204dc1a10372 0x4145ce829d095a) (w 0x1b1c5be800f04e2 0xe602886e30462 0x2a2a037c06f0ba5 0x9440ea80dd0326)) (q (w 0xa4425082b10072 0x3e40798b9b0bde 0x4fc03d840b00de 0x47c04d801904b6) (w 0x1d643c440398366 0x74411d872a80df 0xb4081800e81a3 0x63401c8c1d11ea)))) (q (q (q (w 0x6404d80510366 0xad414c40198342 0x3741ad8a888073 0x5da04dc19705a2) (w 0x12a06ecb9b1306 0xe5a025c7ff054a 0xe6403a830d18ae 0x1f7c32087970d42)) (q (w 0x40e61585f50d0e 0x2c1208fc0190939 0x5de0048a4d0c6e 0x38e071803103c1) (w 0xe4456f84ff0396 0xac428383ed0dc6 0x206c45a82e50816 0x28541be8b19027e))) (q (q (w 0x8c436387d50116 0x63439e803d0016 0xf2005c7df0c82 0x10d42d941b390a6) (w 0x946152873a83a3 0x200c41081f90909 0x7e630386090bf6 0x111a12dc97702a9)) (q (w 0x14e44758391039e 0x1e9c01e41cf8276 0x1b0c56d8a3484cf 0x3be5a480ef0462) (w 0x20404d81d7058d 0xa4401e80110432 0xa9462741d78bde 0x181c5cd81d704d7))))) (q (q (q (q (w 0x1de43ef85af0cea 0x1b0a0ebc14b01de 0xf40bb82310116 0x3bc0eb8bcd0efe) (w 0x1dfc1528c4f031a 0x16641a640ef8296 0x4fc2eb81b50a42 0x102c20784131582)) (q (w 0xd6c077877b075a 0x30c401e80090022 0x1ddc1528c4f0e4a 0x47c00c814b0efe) (w 0x1b340b68b188013 0x23744ea81e10462 0x2b5c1d5813708d6 0x4f409d879b0e06))) (q (q (w 0xe441f7813e81df 0x26c223805d0326 0x1424b82ab089a 0x181c09d803d0022) (w 0x19042d786750ca2 0x5b65cd85ef0fbe 0xe3a0dac2a5007d 0x308c1f682e9049a)) (q (w 0x1c7c1ad83910c5e 0xd4c07d80f9088e 0x102c4938741089a 0x5b412881b5027e) (w 0x19d432886070276 0x6428887df0c82 0x47c00480ef023e 0x1aac37a416d8032)))) (q (q (q (w 0x1bfc6158385080a 0x17456b8aa5089a 0xaac04d41d78762 0x102c3a0819301f2) (w 0x181c09e81d7027e 0x17bc3ef85af0cea 0x2409d80ef1736 0x26e0b68019023e)) (q (w 0x72c0e6804f0239 0x153408384b9001e 0x1b3c1d8805d0f22 0x10141e78c27000a) (w 0x1e543c383ad071a 0x3bc0b6809b0e0a 0x47c00c8009027a 0x14b433e40098276))) (q (q (w 0xeb42028266809f 0x37e06f813e8137 0x13ec027898d1169 0x1e9c54a80c2809f) (w 0x3be0be88c90c06 0x126a08ec2f51631 0xb8a077c0e901de 0x27540e5830901c6)) (q (w 0x122c381830b11ba 0xdf449b81b1089a 0x1b3437481c9062a 0x3cc03480750eca) (w 0x10d4118801301da 0x3bc09f85d30f2e 0x1d609b877f0e5e 0x1a4074811d06f9)))))))) (q (q (q (q (q (q (q (w 0x7c438183e50f2e 0x4fc3bf85470dd2 0x1d43a185d301f6 0x93c20840e38f36) (w 0x3a65ce807704a6 0xec17a87d105c5 0x2fb410a403b81ce 0x1e4c07487650076)) (q (w 0x1ba409f83e501c6 0x3ec07b80690e06 0x1e5c0f885470bde 0x1d43a18b9b0ba6) (w 0x1cbc3c2879b0efe 0xee004811f0032 0x60a027c01d009d 0x82c0de4075886a))) (q (q (w 0x1d6c3908197126e 0x197c07c80f30eba 0x17d42e984350b5e 0x1d4027813f0fbe) (w 0xc6445a404f8a22 0x1d627d87f706fa 0x5dc01e40e380d2 0x16bc0cb806901c6)) (q (w 0x47c0d0804f0fbe 0x1ac0c3404f8032 0xec02781d080d7 0x97448540e38012) (w 0xb8c1c88535092a 0xdf417282f907da 0x6cc09f840b1242 0x126c01e87df0c82)))) (q (q (q (w 0x1f7c2d7819700d2 0x6408f803b01c6 0x13c23840e38012 0x13e00480e30076) (w 0x2ba071c1b30875 0x72c01789b90b16 0x3cc493806b177a 0x1c14071813f026a)) (q (w 0x1cc40c6803d0362 0x1e043cb801300d2 0x16bc33a86510c0e 0x38e2e980e70fbe) (w 0x1e543c3809b0875 0x47c004803b01c6 0x1e5406f804f0032 0x13c3c3811f01c6))) (q (q (w 0x26e004803b0032 0x2bc032803705c5 0x1b3c29081cb015a 0x4fc382806b0dd6) (w 0x7c407880eb0486 0x26c3a28b9d01aa 0x4c30385af01ce 0x19d43ef85d300d2)) (q (w 0x13c39887810f2e 0xee004811f0076 0x22c440d89751169 0x2a3c5ce404f8762) (w 0x4fc07983350556 0x1d943908197009e 0x174c21a85af01ce 0x1a2c3c6404f8fbe))))) (q (q (q (q (w 0x1ac345800a80d7 0x2e02782910412 0x1445083ad1821 0x16bc0cb879f0972) (w 0x160c6800b0fbe 0x145bc875903e9 0x2c3ef85af032e 0x1d9c43e849a800b)) (q (w 0x16bc0cb80690102 0x47c00c80050fbe 0x126a002c03b0012 0x1fe411a800b8672) (w 0x1ba423583e50762 0x3ec0758703027e 0x13e073874303e2 0x1dc1c183c5011d))) (q (q (w 0x249c0c68c03110a 0x21f4206873c80d7 0xd4c15582af00d6 0x3cc38f881d124e) (w 0x19440da813f0c0a 0x65c00980690c82 0x19d402787df0b5e 0xec00280090ba6)) (q (w 0x1eca027c019023e 0x11dc458849b0272 0x1c1409f86eb0762 0x1d140f880fb01d6) (w 0x142e980e7009e 0xec004811f0032 0x261198926800b 0x1dfc2be808102d5)))) (q (q (q (w 0x1d0a01dc11f000a 0x4842e5404f860a 0x2e411f406b8f5e 0x181c24282bb05a2) (w 0x52c2e587a50bfa 0x10143018a9480ef 0x484061865313ee 0x65c03488530efe)) (q (w 0x1dfc0a5806b00ee 0x47c01d87650522 0x143bf814b009e 0x3cc114403b8032) (w 0x174c4a9890b03fa 0xec035c13f173a 0x1dfc0a5804f0522 0x440a4403b823e))) (q (q (w 0x19d4328803d036e 0x52c0a381430e4a 0xf4008810080ef 0xf9c0d980690332) (w 0x1f7c2d782b10522 0x52c0a381430e4a 0x1de0c68077179a 0x91c12280b91431)) (q (w 0xa445ce85d31216 0xec002801900ee 0x10c0804077823e 0x254c158871f0172) (w 0x65c00982a51216 0x1f7c2d7826b0ba6 0x1de01d83e700ee 0xec0a5872503dd)))))) (q (q (q (q (q (w 0x1408f8077027e 0xee3ef85af00e2 0xdcc1a7804900bd 0x46c102800e80bf) (w 0x4ec1ee87910a9a 0x64c07c805e80e3 0x18b43b280a505d6 0x1de3c2872f0fbe)) (q (w 0x2efc61583550855 0x1124034844d0346 0x135c03b833d10fa 0x50c0a3813b085a) (w 0x1de39787df0b5e 0xa4403b8bed022d 0x1c45cd8b9d027e 0x226411081d880ef))) (q (q (w 0x1c07285f304d2 0x7f41af80a501f2 0xaac2fa865f173a 0x23c39081ee811f) (w 0x51c21680090522 0x126c33a86510286 0x640388077027e 0x1c6002803b023e)) (q (w 0x9ec0fe822102d1 0x181c32882b905a2 0x10a42e587a50bfa 0x1fe203bc72f032a) (w 0x27c44d582e5044e 0x1e4444388b10806 0xa441b5807701ce 0x261a03bc3b1031a)))) (q (q (q (w 0x5d422684050a6e 0x3c1f587bd08ee 0x144019849b154e 0xce1d880770eca) (w 0x1de15580b90be1 0x174c485895303fa 0x1ac1488033173a 0x47c00c829100e2)) (q (w 0x1652019c03b000a 0x41c007406b8232 0x4ec46f8791021e 0x7c4182849b0e46) (w 0x6940254071807e 0x2fc034876510fa 0x1e143a180fb142e 0x16bc216857d0e5e))) (q (q (w 0x29ec038813f0fbe 0xec00c80050066 0xc341f6404b823e 0x111c0d1839105b6) (w 0x249c3a0844d0326 0x12c152871f103a 0x16bc328813b028e 0x4fc33a87df0c82)) (q (w 0xec0198a7b00e2 0x1600c811f000a 0x242c4a980770ba5 0x7f4002804f060a) (w 0x1608f8033173a 0x182200cc46d032d 0x102c61140338242 0x2b5c02e8391027e))))) (q (q (q (q (w 0x25421c403b88d6 0x12025c1fb1792 0x2e7c47140058372 0x782038c005009f) (w 0x130c1078b3f1396 0x23e26a8a4880ef 0x2f1c3b0872b013d 0x2f344c24095957a)) (q (w 0x2560c68095070a 0xaa42d483cd02bd 0x78436d821f055a 0x159c1c283890e42) (w 0x2af4265857d0942 0x79400284d700e2 0x8643fa409b80e2 0xe141258bcd0ebe))) (q (q (w 0x296c41a809b031a 0x1403880951502 0x2a204ac07103ca 0x16bc49b85ff091e) (w 0x4fc2508abd0fbe 0x25603880950137 0x27e1c28bc70869 0x257c1648a9303c1)) (q (w 0x147c4de8a530dea 0x132c2648abd013e 0x1c40028571080a 0x40c55e409f812a) (w 0x4fc05080f901e6 0x1c404a8405013e 0xae204ac0050af6 0x84c0f3409f9392)))) (q (q (q (w 0xab415487f50f72 0x92c3908bcd0db6 0x6341c283890716 0x1c42028abd03ca) (w 0x26c00280950842 0x204291409580e2 0x2d8204dc3850f2a 0x1d843b38c0d03f2)) (q (w 0x1c404a8abd0136 0x213401a8788812b 0x1d8400e879d137a 0x78424c81ba8137) (w 0x11343ee88c311ba 0x26e04d813f126e 0x35c27388c50301 0x62437a40a18a66))) (q (q (w 0x24dc22684551186 0x26c1c280a1027e 0x26e2998a4b157a 0x6343ca8c1109e1) (w 0x1d9c0198b608143 0x26c55e80a1070a 0xce0028071012a 0x22204ac14b0875)) (q (w 0xcc24e4089880a 0x21fc23789b28137 0x20436f85af1202 0x4fc04b80ed0fbe) (w 0x2863ad853305fa 0x147427e84cd0181 0x9b40f140a58a36 0x90c56d8a791026))))))) (q (q (q (q (q (q (w 0x2041c386c3014a 0x2e612180a4815b 0x17a056c0ad0eb5 0x3e43ef84350c5a) (w 0x4fc04b82eb01e6 0x1ddc26b8081015a 0x109a02fc75b0e4a 0x10844f14097822a)) (q (w 0x1b7c08880ad834e 0xb1c32d872502c6 0x8642f38247048a 0x1e043ad82910102) (w 0x26c02f87790142 0x17e04a80050066 0x19d4058869d0111 0x1e0402f813f05d6))) (q (q (w 0x1ddc3ad809b0142 0xce0028033012a 0xce0198abd028a 0xd601a89bd0f39) (w 0x110a019c0330341 0xd0c4e2405f944a 0x262c52d800f03c2 0x1404575408980ae)) (q (w 0xda204ac9bd0ae2 0x206c280833900ce 0x15842bd841d137a 0x19e00280331396) (w 0x25440d83850111 0xcc03384c90996 0x6437f4067800a 0x634226846b125a)))) (q (q (q (w 0x19c24f40898e56 0x26ac069406780e2 0x30b40b74095889a 0x17f404f409b925a) (w 0x2a9c09d81970b96 0x25404d822d0256 0x20426484d7031a 0x2560028385095a)) (q (w 0x15e43d28537062d 0x10744da80e7132e 0x26c4be844d1356 0x15c3ca800f0102) (w 0x59426b818d070a 0x19c0388005012a 0x2b3a033c49f0066 0xd0c07389bf04ee))) (q (q (w 0x24b4440807d0672 0x63402b872b018a 0x1409f84350276 0x19c0388033070a) (w 0x11ac19d894c812b 0x24b444083bd084a 0xe1409d8057018a 0x8ba02bc435031a)) (q (w 0x1f41c080f9054e 0xe1403ec72b0f2a 0x10d433a865100ae 0x140338095027e) (w 0x1c42d980710066 0x17c2968b8a80af 0x126426182d511d2 0xa441c280dc80bf))))) (q (q (q (q (w 0x15c002805f0932 0x90c42a405f8066 0x86422688e3129e 0x1d7c16a8767120e) (w 0x11343dc40678932 0x272c25a818080e3 0x230c2a781e109ce 0x292c202824b00e2)) (q (w 0x28e2038c5330f3a 0x81c312827d008e 0xe2c22d8457035a 0x19ac4108c2f0b02) (w 0x2d8430386090bf6 0x1d8403887671802 0x126402f875f00ce 0x10b4002856700ae))) (q (q (w 0x270c17140578066 0x1bec41e801880bf 0x30aa00cc18d0e4e 0x1c622680678856) (w 0x114204ac22f0f0d 0x254226809b933e 0x15c24e406780ce 0x11342358018813f)) (q (w 0xc9404484488033 0x65c41f813b00fa 0x16bc33a8651070a 0x15ea03ec7df0c5a) (w 0xc7445e811b0ea6 0x2d3a044c3b10f22 0x2861d885330bbe 0x39c08d875300d5)))) (q (q (q (w 0x112c3c888bd064a 0x292035c3b1031a 0x5e205fc49b0a52 0x11a417287f9064a) (w 0x32c553867b0806 0x181c05f812d02b6 0x65c2e787a50c56 0xa041c2806b0276)) (q (w 0x1ae04083b1012e 0x1f8443b84cd0db9 0x26a00cc0cf0032 0x1f41c0801900e2) (w 0x3e41af82a700ce 0xe04328865f0276 0x19d42fa8435091a 0x14040806b027e))) (q (q (w 0x66019809f00ae 0x1d7a033c0970111 0xb4410c8243014a 0x1e942fe86070576) (w 0x2c3fc406b8b96 0x221c11a89f108d2 0x4ec035819501ce 0xec4140818d00ce)) (q (w 0x14cc2ef8b4a8017 0x208461740678762 0x66400785cb11be 0x174073811b089a) (w 0x63409d88cb0f22 0x174211819680bb 0x237c3af405d8ec2 0x1e4408d800f064e)))))) (q (q (q (q (q (w 0x1d9c04b813b1196 0x1a5c047406b80ce 0x39c12e8887092a 0x16bc2fd81950572) (w 0x1ac5b0860f0c0e 0x2c3b0806700ba 0x140c683b1012e 0x8dc0d1830e8017)) (q (w 0x91416382170472 0x159c2888b9d048e 0x16bc5cd87210522 0x4fc2fa865f0fbe) (w 0x1d74019809f0016 0x16cc00280570032 0xb8a005c1a10032 0x20cc00740199402))) (q (q (w 0xffc30983df09ee 0xb8a019c3a505be 0xce019857b0992 0xffc20083a510e1) (w 0x24a202ec7b300af 0x27ec4e0406b8a96 0x27ca038ca11156a 0x1ac28e851b099a)) (q (w 0x2a6c24e83b680fb 0x16d2040c8a710fa 0x4c044c08303ba 0x30ac49380588027) (w 0x27fa02cc7df0cae 0x13e2047c5f50cbe 0x25e20580b106da 0x161204dc9050161)))) (q (q (q (w 0xf44441409f88be 0x1f7c32b8497089a 0x2c660f8878814b 0x21e205fc00d027d) (w 0x7c34d40c38f8e 0x303c24c401f815e 0x34e19f82b6818b 0x11c206ac00515ed)) (q (w 0x4ec2b940d78522 0xf5c0078011041a 0x7041a0808d014e 0x35c0d58c5d06ea) (w 0x3762d680d5054a 0x20206fc08d00e9 0xedc4c9408182ae 0x1cbc2608b9c81c7))) (q (q (w 0x3a074c5f50cbe 0x3ae1eb80890022 0x1d9403482170682 0xb3c02a8817122e) (w 0x6fc0e18b630e06 0x21ac07480bf18ba 0x2d6c5cd85f70b62 0x1444152872f0f0a)) (q (w 0x1414880d501ba 0x15dc4ce8afe81bb 0x19c00e40e98af6 0xa44166401d806a) (w 0x3b64de801880cf 0x3c43c80910fc5 0xd043ac806d0f06 0x3be2fa865f00ce))))) (q (q (q (q (w 0x722074c42101d1 0x3a426d8b6301fa 0x1cdc63082a30dca 0x17b43b084a90532) (w 0xa443ac872b0f06 0x1a1c5cd85f70bde 0x2c43c140e98bea 0x7426d87590163)) (q (w 0x197c14880ef01d2 0x129200ec0dd0bea 0x21fc05340e983d6 0x37424e89210382) (w 0x222077c01d001a 0x10c0c68b630386 0x1f5c55f872105e2 0x7ac4ff8879102e))) (q (q (w 0x197c5cd85f70bde 0x2c6c021c0bf0bea 0x2fc07780b10496 0x762fa865f003a) (w 0x1ca058c00b0155 0x3d406640ef8276 0x14aa066c0bf01ce 0x168c0e480f1873a)) (q (w 0x3d645988cc81e7 0x197c3ac80c30f05 0x42c28940c38bea 0x1d84372808f09b6) (w 0x30c3ac82a30f06 0x374033849d0522 0x3de3ac87948187 0x114c1e4831106e1)))) (q (q (q (w 0x1cac3bd847b120a 0x1a7407b8759173a 0x30e00e80c30cea 0x85c00980390095) (w 0x92c11d88170422 0x6e429887ab0e0e 0x7ac5b18b090132 0x3d40918baf017e)) (q (w 0x2d040f5808f157e 0x1a7406180bf003a 0x2e6c2fb85ef0cea 0x17d432f87df0c8e) (w 0xb3c1dd837e8027 0x17d432f887905ca 0x15a404083488073 0x4c061833d0072))) (q (q (w 0xe416780428073 0xe601c88a10186 0x1c145b1821701d5 0x1f5c40b808d004e) (w 0x1e041dc81c303d6 0x1e1c3ca877d0a92 0x17dc2f780bf0e62 0x9e1b5818d1736)) (q (w 0x85c044801710f1 0xb3c3eb881703a6 0x17bc05f81eb16c6 0x17d432f8b9b0bee) (w 0x26fc23f4043831a 0x1ddc04687d108f6 0x70405380430ad2 0xd04013836b0386))))))))) (q (q (q (q (q (q (q (q (w 0x4c06e80c3003a 0x23c021401d8072 0x70c4508027817e 0x4e0618013003a) (w 0x1a7422983331209 0x270c060401d8cea 0x12d40744039937a 0x152c03585750dc2)) (q (w 0xa8c5ce82431666 0x374009849d02fa 0x195c34e83468097 0x17a040c6010bf6) (w 0x9e402fc9bf00d6 0x4c025849d02fa 0x74388404b81ba 0x22607e84da80d7))) (q (q (w 0x127400980b91739 0x1f436d409981ba 0x16a41c0809480fb 0x91403e808f06be) (w 0x2e74150829f0486 0x19d432880130546 0x37402585f50cbe 0xa4404c84db093a)) (q (w 0x1d7203ec0131246 0x11a460340438086 0x23e02f84fd0672 0x154001814d066d) (w 0xd2404787770542 0x10c013835f0ad2 0x16c40e081c3014e 0x2fc2fa865f1736)))) (q (q (q (w 0xa4424e82cd00fa 0xe025801301ba 0x392009c32f16fd 0x76414c81e901e2) (w 0x11c09d8213019a 0x16c4343890b056e 0x17d4150829f0bee 0xa9439782651736)) (q (w 0x1ec57b80d7017e 0x2e4c02e40278006 0x10e011810b09da 0x2dc0218089067d) (w 0xa7c10882370532 0x2264366886b048e 0x1c6c0bd886d05a2 0x181c2fb85b1054a))) (q (q (w 0xa4413286751736 0x9e013800300f6 0xc7a021c091031d 0x84c079404b81fa) (w 0xa8414f804700ab 0x12c152872f1132 0x17d42fb85b10d0e 0x9c13280bf1736)) (q (w 0x296a013c0030932 0x2bd400c405d937e 0x227c1e982de8033 0x26f42b682e30aae) (w 0x1f62378a9280f7 0x8aa00cc9bf0031 0x119c19c859312f6 0xa8c5d040898a02))))) (q (q (q (q (w 0x78402e8a5b13f6 0x23e01380670112 0x24613289f50a4d 0x9c26585f50d0e) (w 0x13244fa40958006 0x140c13289510a4e 0x17d404a8687011e 0x9c00180670112)) (q (w 0x11345d58a5a80cf 0xbbc280858d0113 0x15b4076408f8ab2 0x257c1614099937a) (w 0x149c29b858d0b1e 0x26416e850104ca 0x9c2fa8687011e 0x287c423408f8006))) (q (q (w 0x14dc16f858d0b1e 0x99429585270722 0x1a1c281807b05ba 0x9c00185f5011e) (w 0x78402e8aa080f7 0x1ec26d8095018a 0x1a1c14880670006 0x223a047c0270bea)) (q (w 0x132c04840898112 0x23c280808903c2 0x9c00185f50d0e 0x31439284d0811f) (w 0xc2fa868704ca 0x136c2be80270ace 0x1ec047821f0522 0xc01389af00ce)))) (q (q (q (w 0x17602e827880f7 0x2fc00180c511fd 0x156403e805c811f 0x17d434380c680bb) (w 0x7842818ad280fb 0x17403e85371496 0x17d43438067011e 0x26bc03d8003004e)) (q (w 0x213a02ec003004e 0x994403852b0276 0x84427185f50d0e 0xa7c15080d280cf) (w 0xe741328b9b0b62 0x1ee132804b0a56 0x1ea019c9bd0065 0x2e6c2fa85f70d0e))) (q (q (w 0xc013803309b6 0x19c27240338522 0x642033c0330672 0xcc03389e70722) (w 0x55400e80f68067 0x15202ec05d004e 0xa8415b804703a6 0x16c4343804b053e)) (q (w 0x2fc5cd85f50bee 0xcc02e804784ca 0x12e4df89c08067 0xa02ac453120d) (w 0x11c0198027009e 0x217a001c0030932 0xc0374027800a 0x342019c265121e)))))) (q (q (q (q (q (w 0x11c019405d83a6 0x8ec14988a48067 0x2e6c2f785b10432 0x1ffc00180d70042) (w 0x10841f440478522 0x2e7414f843e80cf 0x260c57684df06a2 0x225402e87590f12)) (q (w 0x15f45cd88050bde 0x10fc631406f8006 0xd4445281d504be 0x13e42d8889515da) (w 0x8410c8b9b100a 0x1be001857d00de 0x12d400781290af5 0x1d84253806d00e6))) (q (q (w 0x124c00880170e2e 0x4ec02081c9066a 0x1b94547806904c6 0x254c39b8acf0486) (w 0xa8c23e8b831132 0x1e0c4c185ed173a 0x16c432f805d0eb2 0xa445cd85f50bde)) (q (w 0x2f5202ec003008e 0x19c00b84db003a 0x16dc30f87610106 0x2a2409784930082) (w 0xa4c14a8241151e 0x17bc372825f04c6 0xa8c44c868b0c82 0x1cac14887df1736)))) (q (q (q (w 0x1e244c18c650492 0xcc02e87590f2a 0x5e001804700de 0xc01082cf18c9) (w 0x1f9200bc0170067 0x7e046851d003e 0x98c149849310c5 0x17bc5ce890f1512)) (q (w 0x25e2020c29f1736 0x20bc4af82e30a6a 0x28417e40479732 0x19e001849a80bb) (w 0x1b61bd832509f1 0x2ee40208c03011a 0x13cc10c82a50e5e 0xa4400186750c0e))) (q (q (w 0x2bb2019c03301aa 0x13c00b4041972a 0x102037c03300ce 0x1bc0108805112a) (w 0xcc0338003002e 0x6643f58ac28007 0x861d78166802f 0x11c2019c02d0079)) (q (w 0x2aa020c0030212 0x19e02082cb000a 0xce00280330e35 0x104165804100ce) (w 0x2403a87aa8083 0x1c6c0d9813f124e 0xc38487df0cae 0x1452004c0050082))))) (q (q (q (q (w 0x1c6c01e80090116 0x2600280030e12 0x2444192892f09b9 0x201444a8a4d00cf) (w 0x1c2438d8041007a 0x2438a82190006 0x22c0cf406f800a 0xf4004806f00d2)) (q (w 0x1c2438d8b9b0bde 0x29ea004c0050006 0x1be13f81a9038a 0x11540a08225092d) (w 0x1f7c32b85c712c2 0x241403a874480e7 0x1cc378806f14fa 0x21f439c871f0082))) (q (q (w 0x1b5a037c0030012 0xac43458bb901de 0x19d430380030e86 0xfc408584da80eb) (w 0xdf415882e50dae 0x1f7c320874314fa 0x1bc39e807501ce 0x2ee2037c0030012)) (q (w 0x19d4303806f011a 0x90c00f406f8012 0x1d601181c7173a 0x37c03a881d0149) (w 0x19d43038bb90faa 0x2d4c033873c80eb 0x1bc44a864900ea 0x240208003100a)))) (q (q (q (w 0x422004c0090596 0xce00180090066 0xcc020c00302fd 0x1eac2b540098012) (w 0x2c0c0c28a110e3a 0x1bb405a867c8067 0xe6414788f3089a 0xdac27d82090146)) (q (w 0x1c5c0cd8033027e 0x1c2426b8b030eb2 0x1c6c00184a10e0e 0x1eaa019c0050012) (w 0x66c38e856b043a 0x1c6c0048b030066 0x19743e44033800a 0x5c45ce40678432))) (q (q (w 0x14dc155856f0626 0x144438384a112f2 0x201444a86750d26 0x40a8406f8e2a) (w 0x16a42df85c100c2 0x9141238a8f017a 0x27dc48182ab0d16 0x1c745ce82b11132)) (q (w 0x1134033813f00de 0x1643208657112a 0x86438387df100a 0xc01980ab0e2a) (w 0x1438d80090336 0x8f410b80068003 0xdf407f80690b7a 0x116435082e50036))))))) (q (q (q (q (q (q (w 0x3c05980130e22 0x2c24092819b13d6 0x1c6c60e88f5005a 0x2458180bf0e0e) (w 0x17bc3ef86410496 0xc38480011736 0x4c4093401b800a 0x120c287403391ea)) (q (w 0xcc38e87ab004e 0x7cc049819b0e22 0x1c2460e88f51612 0x405f871b0006) (w 0x6c38b80091606 0x1a4036401b800a 0x1c5c1258b690432 0x18638a8b9b0bde))) (q (q (w 0x2b6a033c0050036 0x4c424f804711ba 0x23d438a8805112a 0x6c24f40479612) (w 0x3c2eb80e280d3 0x13bc49c406d80a2 0x1eac23d8bbf04fa 0x2f4034806d0e22)) (q (w 0x2264345825d0276 0x23d401680470e3a 0x86438d8009183a 0x1c24000801b0e2a) (w 0x603380050006 0x200dc00304b1 0x11e00d802d8596 0x82402980db0e89)))) (q (q (q (w 0x66c0008043067a 0x10e00187430012 0x2cfc29286a91771 0x1bc433e81270a6e) (w 0xe6422a8745089a 0x10c39c8905051e 0xdac02283e9027e 0x66c38f84d70942)) (q (w 0x126400187430012 0xb601680470012 0x1f2c5488b570aa5 0x1ce43a28051001e) (w 0x22540548ab1033a 0x201409f873f089a 0x1141f4875900b2 0x66c00084a106d6))) (q (q (w 0x10e00187430012 0x3c1db815d088d 0x14dc043404780a2 0x2414227874512f2) (w 0xd4c55880470e72 0x20142268693112a 0x12843ac80590cea 0xc3a1819b0002)) (q (w 0x2d4c39e80090086 0x4165802d0006 0x6001800102fe 0xd42a784e113f1) (w 0x1e742028c2b089a 0x80a004c001093a 0x11e44f384e50422 0x84453813b02b2))))) (q (q (q (q (w 0x32c0078271076e 0xac028833d00a6 0x96c05540218002 0x24166849d0042) (w 0x10142a188cc8013 0xcf4029844d1856 0x2400082cd0056 0xb8a004c0ab04b6)) (q (w 0x302c01b86c113de 0x3c0828b7701b2 0x340d5802b13d6 0x8660e8b0911ea) (w 0xac0288013001d 0x4166802111ea 0x16c4eb821a8027 0x400c846f171e))) (q (q (w 0xb60dc80088033 0x14fc1a8814f0051 0x11ec46a8bbf15ce 0x48c01687170f56) (w 0x135c1b583990032 0x2c2447a8c1d017e 0x2ebc00082cd0042 0x8424c80090026)) (q (w 0x260048001059a 0xb34000802b04ad 0x2f1c15d401380a2 0x20142fe87591306) (w 0x6e405580130012 0x4c00480608027 0x2e7445d83028013 0x127402780008027)))) (q (q (q (w 0x5f45e540198012 0x126c00080090053 0x27ec19e82d68057 0x4fa016c0090002) (w 0x17c0fb8239002e 0x90c1228b33058e 0x1f7c5cd85af173a 0xb400080090006)) (q (w 0x126c00c800902fa 0x5e0008009009e 0x90c51287bb0bcd 0x1aa00cc4c311c6) (w 0xac38e817d005a 0x5c0008009093a 0x86400980088057 0x13c00b802b0e2a))) (q (q (w 0x2452009c0090002 0x13e4273832510e6 0x845e482190606 0x2c740c5400d801a) (w 0x12c0f0828d00ca 0x10944e08b8b14c6 0x2c1c00684c3041e 0xb3460e88f51612)) (q (w 0x4c0d580010012 0x24165801a8013 0x4e0148000801b 0x139c0e3809f0de1) (w 0x92435d851b003e 0x19d45ce869d0486 0x1540388738802f 0x7439c401b8e8a)))))) (q (q (q (q (q (w 0x12740be8038803f 0x4c3a2801b002e 0x4e00180010012 0x1142998b8b0935) (w 0x6e00180011236 0x863a28051003d 0x7e0228085003d 0x7f41228081163d)) (q (w 0x101439c8a7108a6 0x3c00f883b007e 0x7e3a283e30042 0x1d1400f8019002d) (w 0xc0098b530036 0xb2c000800d0012 0xc004817f0012 0x2a02004c0b10003))) (q (q (w 0x2416580010006 0x2400081ec8013 0x2402080090a62 0xaac0b98a128013) (w 0x1f9c5ee400d973a 0x78401289db0062 0x2b6c44b826f015e 0xf4017810d17ca)) (q (w 0x14384871b0012 0x4cc24f40138006 0x3438e804d0012 0x1c6c33a869d0706) (w 0x7cc000870d0e0e 0xc00287090026 0xc0ed40178012 0x4c00b8b430432)))) (q (q (q (w 0x4e0028aab000a 0x1400981cb1555 0x54a009c005057a 0xe0c1b78c2b0702) (w 0xaac15782450b52 0x1c34383871b173a 0x4c3768001000a 0x16a41b74013800a)) (q (w 0x11440248952802f 0x16f4003821700f2 0x190461180bb01fe 0x2fc00187df124a) (w 0x1c6c01e840b0022 0x1c3438380030e12 0x1c4c00980bf0002 0x4c60e8125000a))) (q (q (w 0x13d40e78222800f 0x24340b085810f56 0x135c0198123004e 0x144415582af093e) (w 0x19d434e87070e36 0x2c240f98b9b0b62 0x2400180050e12 0x179405e80e48023)) (q (w 0x243c345807900fe 0xb3c15787f1002a 0xc0088b430432 0x17bc25087070e36) (w 0x4002870d1736 0x4c60e80070026 0x1e000800a800b 0x2e3698b370159))))) (q (q (q (q (w 0x465ce824502c5 0x4438e849d00b9 0x1c1c3ef82ad0cae 0x1c2400580010e1a) (w 0x2400280070006 0x277440d81fe8017 0x13a412a844d09a6 0x21840ef88c30a0e)) (q (w 0x4600280090002 0x8dc2038201094d 0x76c04d80138702 0x1274008871d173a) (w 0x144400183870d72 0x2504389870d0012 0x19844028645027e 0x4003800b0d5e))) (q (q (w 0x1c0278008800f 0x1940c54007800a 0x31144df8b1d01c2 0x23d421289c10ac6) (w 0x130c00381ab183a 0x14004849d00ee 0x18c0f981e08017 0x32402f40118aa2)) (q (w 0x2afc357866105d6 0x30740088b410002 0x2c47a80030212 0x240d580051612) (w 0x4424d8007017e 0x2c2400588f5183a 0x1400381ab0212 0x272002c0090006)))) (q (q (q (w 0x149c168881d04c2 0x16340078537135a 0x226c40d8b5912f6 0x1274250851109f6) (w 0x1a1c3498045000a 0x343a287c30bea 0x19d434e86070706 0x1d0c38f80010e6a)) (q (w 0x15a003c0090006 0x6bc547400b8216 0xaac2e683c105a2 0x4fc4938353089a) (w 0xe0c00687450f86 0x1a7430387df0cae 0x1c7c00087350cea 0x1c00480030e86))) (q (q (w 0x1c0058a7a800f 0xe0c00687450f86 0x1d0c02286750d3a 0x4001871f0e6a) (w 0xb2c24e80050012 0x2dc07f4007800a 0xdb415885b915f2 0x1a8422c848b05da)) (q (w 0x190409f881d124e 0x19441c187df0c8e 0x1d0c00087350cea 0x8c53a400b8006) (w 0x1ce403986f10016 0x4001871f0e6a 0xb2c0038005031a 0x14001817f000a)))))))) (q (q (q (q (w 0x1c4e0849c800f 0xb2c00180450012 0x20ac01d4007800a 0xc000873502ae) (w 0xdca005c007000a 0x122c1cd842f0926 0x2074175892707da 0xe0c53a8023027e)) (q (w 0x1f7c328862b0c82 0x1c7c39c86750d5e 0xc3a180010e6a 0x1d141758112801b) (w 0xfc005813f103a 0x1c002800d085a 0xc3a180010e6a 0x91415580168017))) (q (q (w 0xe0c4b08c2b048e 0x1c7c01f881d001b 0x1bc43a180010e6a 0x3e00380030016) (w 0xc38f80730e71 0x2c378800f0023 0xb2c001873b0006 0x2cfc53a400b800a)) (q (w 0x11ac46e89d503c2 0x1c00087350012 0x25a007c00b0006 0x12643a2873d16a6) (w 0x10b43a180010e6a 0x56001803f027e 0x54007800d0de1 0x2c003803f103a)))) (q (q (q (w 0x1d0c00087350e3e 0xca427c400d8006 0x126439e8b53001f 0x439a800b000e) (w 0xb2c001800d0e72 0x14001817f000a 0x198400981128017 0x1abc1758b9d03b6)) (q (w 0x1264067873b0e8a 0x439a81090a22 0xc01f813f085a 0x3600480070016) (w 0x345a9810903b5 0x1fda006c003000e 0x13ec04485bb1126 0x424288801d0e8a))) (q (w 0x2c00380090006 0x1cf2003c0030e72 0xc0008735001e 0x3439c800716a6) (w 0x42400840018006 0xc00086f1001a 0x50596 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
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
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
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
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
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
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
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
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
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
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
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
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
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
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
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
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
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
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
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
  have u49 := (R u113 Z2488 113)
  have u114 := (R u113 (R u98 (R u82 Z2577 82) 98) 113)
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
  have u81 := (R u113 (R u82 (R u65 Z866 65) 82) 113)
  have good : Claims4 f s2400002 := ⟨⟨⟨⟨⟨(R u1 Z8 1),(R u28 (R u18 Z985 18) 28),(R (R Z2221 u111 111) u123 123),Z3595⟩,⟨(R u23 Z320 23),(R u28 (R u18 Z1303 18) 28),(R u63 (R u48 Z2392 48) 63),Z3832⟩,⟨Z536,Z1790,Z2787,Z3958⟩,⟨Z716,(R u48 (R u40 Z2013 40) 48),(R (R (R Z3199 u30 30) u61 61) u64 64),Z4132⟩⟩,⟨⟨(R u65 Z125 65),(R u18 Z1077 18),Z2259,Z3651⟩,⟨Z385,(R u32 (R u28 Z1399 28) 32),Z2594,Z3875⟩,⟨Z562,(R u98 Z1841 98),Z2912,Z3993⟩,⟨(R u95 Z758 95),Z2088,Z3321,(R u95 Z758 95)⟩⟩,⟨⟨(R u1 Z205 1),(R (R (R u23 Z1155 23) u31 31) u55 55),Z2320,Z3722⟩,⟨(R u1 Z426 1),Z1546,(R Z2673 u50 50),Z3907⟩,⟨(R u29 Z628 29),Z1894,Z2972,Z4047⟩,⟨(R u48 (R u32 Z796 32) 48),Z2117,Z3447,(R u48 (R u32 Z796 32) 48)⟩⟩,⟨⟨Z277,(R u29 Z1242 29),Z2354,Z3789⟩,⟨Z497,(R u98 Z1739 98),(R u113 Z2732 113),Z3934⟩,⟨(R Z665 u93 93),(R u98 Z1938 98),(R Z3015 u114 114),Z4110⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z2161 98),Z3498,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R u82 Z1008 82),(R u48 Z2228 48),Z3615⟩,⟨Z331,(R u82 Z1331 82),(R u63 Z2399 63),Z3841⟩,⟨Z543,(R Z1796 u97 97),Z2795,Z3964⟩,⟨Z721,(R u48 (R u40 Z2025 40) 48),Z3222,Z4158⟩⟩,⟨⟨(R u65 Z129 65),(R u82 Z1103 82),(R Z2271 u112 112),Z3670⟩,⟨(R Z401 u104 104),(R u32 (R u28 Z1406 28) 32),(R (R (R Z2620 u49 49) u55 55) u59 59),Z3881⟩,⟨Z598,Z1866,(R (R Z2935 u59 59) u61 61),Z4007⟩,⟨(R Z772 u111 111),Z2094,Z3328,(R Z772 u111 111)⟩⟩,⟨⟨(R u1 Z212 1),(R u32 (R u23 Z1190 23) 32),(R (R Z2326 u111 111) u125 125),Z3743⟩,⟨(R u65 Z443 65),(R (R Z1550 u93 93) u96 96),Z2681,Z3914⟩,⟨Z633,(R Z1903 u97 97),(R Z2990 u50 50),Z4081⟩,⟨Z808,(R u34 Z2131 34),Z3460,Z808⟩⟩,⟨⟨Z300,Z1259,Z2364,Z3800⟩,⟨Z517,Z1754,Z2755,Z3938⟩,⟨(R Z670 u93 93),(R Z1955 u104 104),(R u28 Z3086 28),Z4114⟩,⟨(R u23 Z934 23),Z2174,Z3538,(R u23 Z934 23)⟩⟩⟩,⟨⟨⟨Z88,Z1023,(R u48 Z2236 48),Z3619⟩,⟨Z344,Z1341,(R u48 Z2448 48),Z3854⟩,⟨Z548,(R u40 (R u34 Z1810 34) 40),Z2859,Z3971⟩,⟨Z729,Z2064,(R (R Z3226 u125 125) u128 128),Z4162⟩⟩,⟨⟨Z175,(R u82 Z1119 82),Z2283,Z3690⟩,⟨(R Z405 u104 104),(R u32 (R u28 Z1413 28) 32),(R u113 Z2636 113),Z3885⟩,⟨Z613,Z1877,Z2948,Z4015⟩,⟨(R u48 Z781 48),Z2102,Z3339,(R u48 Z781 48)⟩⟩,⟨⟨(R u65 Z231 65),(R u32 Z1199 32),(R u48 Z2331 48),Z3758⟩,⟨(R u65 Z450 65),(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64),Z2692,Z3918⟩,⟨Z640,(R u34 Z1911 34),Z2995,Z4095⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z2145 98),Z3465,(R u18 (R u1 Z833 1) 18)⟩⟩,⟨⟨(R u23 Z308 23),Z1277,(R Z2376 u112 112),Z3809⟩,⟨Z524,Z1766,Z2767,Z3944⟩,⟨Z698,(R u40 Z1965 40),Z3111,Z4121⟩,⟨Z951,(R Z2195 u59 59),Z3553,Z951⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u29 (R u23 Z1038 23) 29),Z2252,Z3635⟩,⟨Z353,(R (R Z1367 u31 31) u59 59),(R u113 Z2525 113),Z3866⟩,⟨Z557,(R u98 Z1828 98),(R (R Z2907 u119 119) u128 128),Z3978⟩,⟨(R Z749 u31 31),Z2076,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z4166⟩⟩,⟨⟨(R Z190 u66 66),(R u23 Z1132 23),(R Z2300 u61 61),Z3706⟩,⟨(R u1 Z420 1),(R (R (R (R u29 Z1470 29) u30 30) u31 31) u61 61),Z2655,Z3897⟩,⟨(R Z617 u92 92),Z1886,Z2966,Z4040⟩,⟨(R u48 (R u32 Z787 32) 48),(R Z2111 u97 97),Z3422,(R u48 (R u32 Z787 32) 48)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1229 u87 87) u96 96),(R u48 Z2342 48),Z3763⟩,⟨Z486,(R u34 Z1719 34),(R (R (R Z2721 u49 49) u55 55) u61 61),Z3926⟩,⟨Z651,(R u34 Z1922 34),Z3004,Z4103⟩,⟨(R (R u18 (R Z900 u2 2) 18) u50 50),(R u98 Z2154 98),Z3491,(R (R u18 (R Z900 u2 2) 18) u50 50)⟩⟩,⟨⟨(R u23 Z316 23),Z1288,(R Z2381 u112 112),Z3823⟩,⟨Z530,Z1779,(R Z2779 u50 50),Z3951⟩,⟨Z706,(R (R Z2006 u104 104) u111 111),(R (R Z3121 u92 92) u123 123),Z4128⟩,⟨(R (R Z966 u81 81) u87 87),Z2205,Z3582,(R (R Z966 u81 81) u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u82 Z997 82),(R (R Z2222 u111 111) u123 123),Z3596⟩,⟨Z322,(R u82 Z1319 82),(R u63 Z2394 63),Z3833⟩,⟨Z539,Z1791,Z2788,Z3959⟩,⟨Z718,(R u48 (R u40 Z2016 40) 48),(R (R (R Z3200 u30 30) u61 61) u64 64),Z4154⟩⟩,⟨⟨(R u65 Z126 65),(R u18 Z1083 18),Z2265,Z3661⟩,⟨Z387,(R u32 (R u28 Z1400 28) 32),(R (R (R Z2615 u49 49) u55 55) u59 59),Z3876⟩,⟨Z564,(R Z1850 u104 104),Z2922,Z3995⟩,⟨(R u95 Z762 95),Z2089,Z3323,(R u95 Z762 95)⟩⟩,⟨⟨(R u1 Z206 1),Z1182,(R (R Z2323 u111 111) u125 125),Z3733⟩,⟨(R u65 Z437 65),(R (R Z1547 u93 93) u96 96),Z2678,Z3908⟩,⟨(R u29 Z630 29),Z1898,Z2977,Z4048⟩,⟨(R u48 (R u32 Z797 32) 48),(R u34 Z2119 34),Z3451,(R u48 (R u32 Z797 32) 48)⟩⟩,⟨⟨Z287,(R u29 Z1247 29),Z2361,Z3791⟩,⟨Z498,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u113 Z2745 113),Z3935⟩,⟨(R Z667 u93 93),(R u98 Z1948 98),(R Z3016 u114 114),Z4111⟩,⟨Z917,(R u98 Z2163 98),Z3500,Z917⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u82 Z1009 82),(R u48 Z2229 48),Z3616⟩,⟨Z333,(R u82 Z1332 82),(R u63 Z2401 63),Z3847⟩,⟨Z545,Z1799,Z2799,Z3967⟩,⟨Z723,(R u48 (R u40 Z2028 40) 48),Z3223,Z4159⟩⟩,⟨⟨(R u65 Z130 65),(R u82 Z1107 82),(R Z2275 u112 112),Z3684⟩,⟨(R Z402 u104 104),(R u32 (R u28 Z1407 28) 32),(R u113 Z2623 113),Z3882⟩,⟨Z600,Z1867,(R (R (R Z2938 u49 49) u59 59) u61 61),Z4009⟩,⟨Z777,Z2096,Z3333,Z777⟩⟩,⟨⟨(R u65 Z221 65),(R u32 (R u23 Z1191 23) 32),(R (R Z2328 u111 111) u125 125),Z3745⟩,⟨(R u65 Z446 65),(R u127 (R u95 Z1598 95) 127),Z2682,Z3915⟩,⟨(R u29 Z634 29),(R Z1904 u97 97),(R Z2991 u50 50),Z4083⟩,⟨Z814,(R u34 Z2132 34),Z3462,Z814⟩⟩,⟨⟨Z302,Z1264,Z2365,Z3801⟩,⟨Z518,Z1763,Z2756,Z3939⟩,⟨Z671,Z1958,(R u28 Z3087 28),Z4118⟩,⟨(R u23 Z935 23),Z2185,Z3539,(R u23 Z935 23)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u29 (R u23 Z1025 23) 29),(R u48 Z2240 48),Z3620⟩,⟨(R Z347 u87 87),(R u28 Z1343 28),(R u48 (R u40 Z2450 40) 48),Z3858⟩,⟨Z551,(R u40 (R u34 Z1811 34) 40),(R u40 Z2878 40),Z3975⟩,⟨Z735,Z2065,(R (R Z3227 u125 125) u128 128),Z4163⟩⟩,⟨⟨Z176,(R u82 Z1120 82),Z2294,Z3691⟩,⟨Z406,(R u28 Z1418 28),(R (R Z2645 u119 119) u123 123),Z3886⟩,⟨(R Z614 u92 92),Z1880,(R u113 Z2958 113),Z4036⟩,⟨(R u32 Z783 32),Z2103,Z3341,(R u32 Z783 32)⟩⟩,⟨⟨(R u65 Z232 65),(R u32 Z1200 32),(R u48 Z2332 48),Z3759⟩,⟨(R u65 Z452 65),(R u34 (R u1 Z1663 1) 34),(R Z2696 u114 114),Z3919⟩,⟨Z645,(R u40 (R u34 Z1916 34) 40),Z2997,Z4097⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z2148 98),Z3467,(R u18 (R u1 Z836 1) 18)⟩⟩,⟨⟨(R u23 Z310 23),(R (R Z1282 u81 81) u93 93),(R Z2377 u112 112),Z3813⟩,⟨Z525,Z1769,Z2768,Z3947⟩,⟨Z701,(R Z1984 u55 55),(R (R Z3118 u123 123) u128 128),Z4122⟩,⟨Z952,(R Z2196 u59 59),Z3559,Z952⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R (R Z1070 u81 81) u87 87) u93 93),Z2253,Z3639⟩,⟨Z380,(R u95 Z1384 95),(R (R u113 (R (R Z2537 u81 81) u97 97) 113) u114 114),Z3868⟩,⟨Z558,(R u98 Z1829 98),(R (R (R Z2909 u104 104) u119 119) u128 128),Z3979⟩,⟨(R Z750 u31 31),Z2077,Z3317,Z4167⟩⟩,⟨⟨(R Z191 u66 66),(R (R (R u23 Z1151 23) u31 31) u55 55),(R Z2302 u61 61),Z3716⟩,⟨(R u1 Z421 1),(R (R (R (R u29 Z1471 29) u30 30) u31 31) u61 61),Z2656,Z3901⟩,⟨Z618,Z1887,Z2968,Z4044⟩,⟨(R u48 Z790 48),(R Z2112 u97 97),Z3424,(R u48 Z790 48)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1230 u87 87) u96 96),(R u48 Z2343 48),Z3764⟩,⟨Z488,(R (R u34 (R Z1729 u2 2) 34) u50 50),(R (R (R Z2722 u49 49) u55 55) u61 61),Z3928⟩,⟨Z653,(R u34 Z1924 34),Z3007,Z4104⟩,⟨(R u82 Z906 82),(R u98 Z2157 98),Z3493,(R u82 Z906 82)⟩⟩,⟨⟨(R u23 Z317 23),(R u28 (R u18 Z1290 18) 28),(R u63 (R u48 Z2385 48) 63),Z3826⟩,⟨Z531,Z1780,Z2781,Z3955⟩,⟨Z707,(R (R (R Z2008 u104 104) u111 111) u119 119),(R (R (R Z3122 u92 92) u123 123) u128 128),Z4129⟩,⟨(R u18 Z974 18),Z2211,Z3589,(R u18 Z974 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u82 Z999 82),Z2223,Z3613⟩,⟨Z328,(R u82 Z1322 82),(R u63 Z2396 63),Z3835⟩,⟨Z541,Z1792,Z2793,Z3960⟩,⟨Z719,(R u48 (R u40 Z2019 40) 48),(R (R (R Z3201 u30 30) u61 61) u64 64),Z4156⟩⟩,⟨⟨(R u65 Z127 65),(R u18 Z1088 18),Z2269,Z3665⟩,⟨Z391,(R u32 (R u28 Z1401 28) 32),(R (R (R Z2616 u49 49) u55 55) u59 59),Z3879⟩,⟨Z565,Z1852,(R (R (R Z2933 u49 49) u59 59) u61 61),Z3997⟩,⟨(R u95 Z764 95),Z2091,Z3325,(R u95 Z764 95)⟩⟩,⟨⟨(R u1 Z207 1),(R u32 (R u23 Z1184 23) 32),(R Z2324 u111 111),Z3735⟩,⟨(R u65 Z440 65),(R (R Z1548 u93 93) u96 96),Z2679,Z3912⟩,⟨Z631,(R Z1900 u97 97),Z2978,Z4049⟩,⟨Z804,(R u34 Z2122 34),Z3452,Z804⟩⟩,⟨⟨Z288,(R u29 Z1248 29),Z2362,Z3794⟩,⟨(R Z510 u66 66),Z1746,(R (R Z2750 u119 119) u125 125),Z3936⟩,⟨(R Z668 u93 93),(R u98 Z1949 98),(R Z3017 u114 114),Z4112⟩,⟨(R u23 Z922 23),Z2166,Z3505,(R u23 Z922 23)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u82 Z1012 82),(R u48 Z2230 48),Z3617⟩,⟨Z335,(R u82 Z1334 82),(R u63 Z2402 63),Z3848⟩,⟨Z546,(R u40 (R u34 Z1800 34) 40),(R Z2802 u114 114),Z3969⟩,⟨Z724,(R u48 (R u40 Z2031 40) 48),(R (R Z3224 u125 125) u128 128),Z4160⟩⟩,⟨⟨Z139,(R u82 Z1113 82),Z2276,Z3686⟩,⟨(R Z403 u104 104),(R u32 (R u28 Z1411 28) 32),(R u113 Z2624 113),Z3883⟩,⟨Z606,Z1874,(R u113 Z2946 113),Z4011⟩,⟨Z778,Z2097,Z3335,Z778⟩⟩,⟨⟨(R u65 Z225 65),(R u32 Z1196 32),Z2329,Z3746⟩,⟨(R u65 Z447 65),(R (R u95 (R (R Z1600 u87 87) u93 93) 95) u96 96),Z2690,Z3916⟩,⟨(R u29 Z637 29),Z1905,Z2992,Z4091⟩,⟨(R (R Z826 u96 96) u112 112),(R u34 Z2134 34),Z3463,(R (R Z826 u96 96) u112 112)⟩⟩,⟨⟨(R u23 Z303 23),Z1265,Z2374,Z3803⟩,⟨Z519,Z1764,Z2761,Z3940⟩,⟨(R Z694 u30 30),(R u40 Z1959 40),(R u28 Z3091 28),Z4119⟩,⟨(R u23 Z936 23),(R Z2191 u59 59),Z3540,(R u23 Z936 23)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u29 Z1032 29),(R u48 Z2241 48),Z3632⟩,⟨(R Z349 u87 87),(R u28 Z1344 28),(R u48 (R u40 Z2453 40) 48),Z3860⟩,⟨Z554,(R u34 Z1813 34),(R (R Z2881 u55 55) u64 64),Z3976⟩,⟨(R Z747 u31 31),Z2067,(R Z3228 u125 125),Z4164⟩⟩,⟨⟨Z184,(R u82 Z1121 82),(R Z2297 u61 61),Z3697⟩,⟨(R u1 Z408 1),(R u29 Z1464 29),Z2647,Z3895⟩,⟨(R Z615 u92 92),Z1881,(R (R Z2961 u123 123) u125 125),Z4038⟩,⟨(R u48 Z784 48),Z2106,Z3384,(R u48 Z784 48)⟩⟩,⟨⟨(R u65 Z233 65),Z1224,(R u48 Z2333 48),Z3760⟩,⟨Z455,(R u34 (R u1 Z1666 1) 34),(R Z2697 u114 114),Z3920⟩,⟨Z646,(R u40 (R u34 Z1917 34) 40),Z2998,Z4099⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z2151 98),Z3488,(R u18 (R u1 Z838 1) 18)⟩⟩,⟨⟨(R u23 Z314 23),(R (R Z1283 u81 81) u93 93),(R Z2378 u112 112),Z3816⟩,⟨Z528,Z1777,(R Z2776 u50 50),Z3949⟩,⟨Z702,Z1997,(R (R (R Z3119 u92 92) u123 123) u128 128),Z4123⟩,⟨Z963,Z2198,Z3575,Z963⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z1071 u81 81) u87 87) u93 93),Z2257,Z3641⟩,⟨Z382,(R (R Z1391 u92 92) u123 123),(R (R u113 (R (R Z2538 u81 81) u97 97) 113) u114 114),Z3873⟩,⟨Z559,(R u98 Z1839 98),(R (R (R Z2910 u104 104) u119 119) u128 128),Z3980⟩,⟨(R u95 Z753 95),Z2080,Z3318,(R u95 Z753 95)⟩⟩,⟨⟨Z194,(R (R (R u23 Z1153 23) u31 31) u55 55),Z2307,Z3718⟩,⟨(R u1 Z423 1),(R (R (R u29 Z1473 29) u31 31) u61 61),(R Z2670 u50 50),Z3904⟩,⟨(R u29 Z621 29),Z1892,Z2969,Z4045⟩,⟨(R u32 Z791 32),(R Z2114 u97 97),Z3427,(R u32 Z791 32)⟩⟩,⟨⟨Z244,Z1235,(R u48 Z2344 48),Z3784⟩,⟨Z491,(R u98 Z1735 98),(R (R Z2724 u55 55) u61 61),Z3929⟩,⟨Z657,(R u98 Z1936 98),Z3010,Z4108⟩,⟨(R u82 Z907 82),(R u98 Z2158 98),Z3495,(R u82 Z907 82)⟩⟩,⟨⟨Z318,(R u18 Z1297 18),(R u63 (R u48 Z2388 48) 63),Z3829⟩,⟨Z532,Z1781,Z2782,Z3956⟩,⟨Z710,(R (R (R Z2009 u104 104) u111 111) u119 119),Z3177,Z4130⟩,⟨(R u28 (R u18 Z981 18) 28),(R (R Z2217 u111 111) u123 123),Z3591,(R u28 (R u18 Z981 18) 28)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u82 Z1000 82),(R u48 Z2224 48),Z3614⟩,⟨Z330,(R u82 Z1323 82),(R u63 Z2398 63),Z3837⟩,⟨Z542,(R Z1795 u97 97),Z2794,Z3961⟩,⟨Z720,(R u48 (R u40 Z2020 40) 48),Z3220,Z4157⟩⟩,⟨⟨(R u65 Z128 65),(R u18 Z1089 18),(R Z2270 u112 112),Z3668⟩,⟨Z400,(R u28 Z1404 28),(R (R Z2619 u55 55) u59 59),Z3880⟩,⟨Z593,Z1854,(R (R (R Z2934 u49 49) u59 59) u61 61),Z4005⟩,⟨(R u95 Z767 95),Z2093,Z3327,(R u95 Z767 95)⟩⟩,⟨⟨(R u1 Z211 1),(R u32 (R u23 Z1187 23) 32),(R (R Z2325 u111 111) u125 125),Z3739⟩,⟨(R u65 Z441 65),(R (R Z1549 u93 93) u96 96),Z2680,Z3913⟩,⟨(R u29 Z632 29),(R Z1901 u97 97),(R Z2989 u50 50),Z4079⟩,⟨Z805,(R u34 Z2125 34),Z3456,Z805⟩⟩,⟨⟨Z289,(R u29 Z1254 29),Z2363,Z3799⟩,⟨Z512,Z1751,Z2753,Z3937⟩,⟨(R Z669 u93 93),(R u98 Z1950 98),Z3071,Z4113⟩,⟨(R u23 Z924 23),Z2170,Z3536,(R u23 Z924 23)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R Z1021 u92 92),(R u48 Z2235 48),Z3618⟩,⟨Z341,(R Z1337 u92 92),(R u48 (R u40 Z2446 40) 48),Z3849⟩,⟨Z547,(R u34 Z1802 34),(R Z2804 u114 114),Z3970⟩,⟨Z726,(R u40 Z2034 40),(R (R Z3225 u125 125) u128 128),Z4161⟩⟩,⟨⟨Z172,(R u82 Z1115 82),Z2281,Z3689⟩,⟨(R Z404 u104 104),(R u32 (R u28 Z1412 28) 32),Z2630,Z3884⟩,⟨(R Z612 u92 92),Z1875,(R u113 Z2947 113),Z4013⟩,⟨(R u32 Z780 32),Z2100,Z3337,(R u32 Z780 32)⟩⟩,⟨⟨(R u65 Z227 65),(R u32 Z1197 32),(R u48 Z2330 48),Z3756⟩,⟨(R u65 Z449 65),(R u32 (R u28 Z1623 28) 32),Z2691,Z3917⟩,⟨(R u29 Z638 29),(R u40 (R u34 Z1906 34) 40),Z2994,Z4093⟩,⟨(R (R Z827 u96 96) u112 112),(R u34 Z2137 34),Z3464,(R (R Z827 u96 96) u112 112)⟩⟩,⟨⟨(R u23 Z306 23),Z1271,Z2375,Z3806⟩,⟨Z522,Z1765,Z2762,Z3941⟩,⟨(R Z695 u30 30),(R u40 Z1962 40),(R (R Z3092 u59 59) u64 64),Z4120⟩,⟨Z941,(R Z2193 u59 59),Z3543,Z941⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u29 (R u23 Z1037 23) 29),(R u48 Z2242 48),Z3633⟩,⟨(R Z352 u87 87),(R u28 Z1349 28),(R (R u48 Z2458 48) u64 64),Z3861⟩,⟨Z556,(R u98 Z1827 98),(R (R (R Z2906 u104 104) u119 119) u128 128),Z3977⟩,⟨(R Z748 u31 31),Z2070,(R Z3229 u128 128),Z4165⟩⟩,⟨⟨Z185,(R u23 Z1130 23),(R Z2299 u61 61),Z3704⟩,⟨(R u1 Z417 1),(R (R (R (R u29 Z1469 29) u30 30) u31 31) u61 61),Z2652,Z3896⟩,⟨(R Z616 u92 92),Z1882,Z2965,Z4039⟩,⟨(R u32 Z785 32),Z2109,Z3388,(R u32 Z785 32)⟩⟩,⟨⟨(R u65 Z237 65),Z1227,(R u48 Z2341 48),Z3762⟩,⟨Z459,(R u34 (R u1 Z1668 1) 34),Z2700,Z3923⟩,⟨Z648,(R u40 (R u34 Z1918 34) 40),Z3003,Z4101⟩,⟨(R u18 Z894 18),(R u98 Z2152 98),Z3489,(R u18 Z894 18)⟩⟩,⟨⟨Z315,(R (R Z1286 u81 81) u93 93),(R Z2379 u112 112),Z3817⟩,⟨Z529,Z1778,(R Z2778 u50 50),Z3950⟩,⟨Z704,(R (R (R Z2005 u104 104) u111 111) u119 119),(R (R (R Z3120 u92 92) u123 123) u128 128),Z4127⟩,⟨(R (R Z964 u81 81) u87 87),Z2200,Z3579,(R (R Z964 u81 81) u87 87)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1076,Z2258,Z3642⟩,⟨Z384,(R u32 (R u28 Z1395 28) 32),(R (R u113 (R (R Z2539 u81 81) u97 97) 113) u114 114),Z3874⟩,⟨Z560,(R u98 Z1840 98),(R (R Z2911 u104 104) u128 128),Z3983⟩,⟨(R u95 Z756 95),Z2083,Z3319,(R u95 Z756 95)⟩⟩,⟨⟨(R u1 Z195 1),(R (R (R u23 Z1154 23) u31 31) u55 55),Z2311,Z3719⟩,⟨(R u1 Z424 1),Z1545,(R Z2671 u50 50),Z3906⟩,⟨(R u29 Z624 29),Z1893,Z2971,Z4046⟩,⟨(R u48 (R u32 Z793 32) 48),(R Z2115 u97 97),Z3428,(R u48 (R u32 Z793 32) 48)⟩⟩,⟨⟨Z275,(R u29 Z1236 29),(R u48 Z2345 48),Z3787⟩,⟨Z492,(R u98 Z1736 98),(R (R (R Z2726 u49 49) u55 55) u61 61),Z3930⟩,⟨Z659,(R u98 Z1937 98),(R Z3013 u114 114),Z4109⟩,⟨(R u82 Z910 82),(R u98 Z2160 98),Z3496,(R u82 Z910 82)⟩⟩,⟨⟨(R u23 Z319 23),(R u28 (R u18 Z1302 18) 28),(R u63 (R u48 Z2390 48) 63),Z3830⟩,⟨Z533,Z1789,Z2783,Z3957⟩,⟨Z715,(R (R Z2010 u111 111) u119 119),(R (R Z3198 u61 61) u64 64),Z4131⟩,⟨(R u18 Z983 18),(R (R Z2219 u111 111) u123 123),Z3594,(R u18 Z983 18)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
