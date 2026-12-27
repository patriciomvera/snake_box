import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1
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
private def s2253970 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 119858445107246) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 7315234859) (lf 1744981) (lf 2072811)) (node (node (lf 43433863536647) (lf 133055269191766) (lf 43433863536647) (lf 43433863536647)) (lf 16443187381) (lf 51133398212635) (lf 3211569)) (node (lf 47832446984199) (lf 1540272) (lf 57731273252903) (lf 3342697)) (node (lf 1261710) (lf 99740291179273090748661770) (lf 9298240007367613317292) (lf 113259898847256))) (node (node (node (lf 4764917767) (lf 12214640694) (lf 4764917767) (lf 4764917767)) (lf 1360113478899417126) (lf 48934106587207) (lf 16980484285)) (node (node (lf 7600842263877932630150) (lf 16107044960) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 828762948696850582) (lf 53332555816989) (lf 3522875)) (node (lf 14429642887) (lf 1745097) (lf 62129454243913) (lf 3424627)) (node (lf 1859747) (lf 7315628109) (lf 1666395641519816754) (lf 10469531676))) (node (node (node (lf 109960827576454) (lf 1597541) (lf 109960827576454) (lf 109960827576454)) (lf 132503030849709) (lf 118211594469526) (lf 3416479)) (node (node (lf 3422740499) (lf 128658296356966) (lf 3422740499) (lf 3422740499)) (lf 16711622839) (lf 1135028616763703452) (lf 3490127)) (node (lf 972878684850667668) (lf 118211393167559) (lf 1925227) (lf 3441021)) (node (lf 56628540203047) (lf 13893189774) (lf 68727329415221) (lf 12214255651))) (node (node (node (lf 11476885643) (lf 13825212494) (lf 11476885643) (lf 11476885643)) (lf 133602945179827) (lf 103972048137830297449857048) (lf 3522841)) (node (lf 1220629) (lf 4094009373) (lf 106994141370980030466244642) (lf 3490139)) (node (lf 981870491076804746) (lf 7047028745) (lf 68726792478765) (lf 119856431841296)) (node (lf 7046766601) (lf 63228026200147) (lf 2039929) (lf 15435874339)))) (node (node (node (node (lf 1597575) (lf 126455514972206) (lf 1597575) (lf 1597575)) (lf 7315365933) (lf 7852499029) (lf 1925339)) (node (node (lf 113809185431691) (lf 14630559834) (lf 113809185431691) (lf 113809185431691)) (lf 1499191) (lf 12765570287955624935450) (lf 3408183)) (node (lf 100615582834835) (lf 614467) (lf 1612345298024710182) (lf 3506539)) (node (lf 53328528777241) (lf 129207314784459) (lf 13577380161132188991536) (lf 10201374744))) (node (node (node (lf 11208302727) (lf 131953610063926) (lf 11208302727) (lf 11208302727)) (lf 97318524477583) (lf 47834326425623) (lf 8658067569)) (node (node (lf 3288473615) (lf 15435874405) (lf 3288473615) (lf 3288473615)) (lf 100617260679318) (lf 68725987057741) (lf 3178821)) (node (lf 1253401) (lf 1876181) (lf 66528037642313) (lf 3309941)) (node (lf 10773348927599370633250) (lf 15906611405) (lf 16443662547) (lf 119857237147676))) (node (node (node (lf 2885804043) (lf 15704342595) (lf 2885804043) (lf 2885804043)) (lf 16174686381) (lf 53332287348809) (lf 3547567)) (node (node (lf 5570453523) (lf 138553901154406) (lf 5570453523) (lf 5570453523)) (lf 16711622809) (lf 6510338127) (lf 3342675)) (node (lf 1946378259) (lf 118211393151111) (lf 1630362445917470794) (lf 3441023)) (node (lf 88859811120682653817520134) (lf 6510207049) (lf 112434676543674628493180980) (lf 1597603))) (node (node (node (lf 9887797121271134814221) (lf 128656685744206) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 1482805) (lf 119311441666201) (lf 3227941)) (node (lf 117108525670547) (lf 12685058205) (lf 8929278099347788546210) (lf 3408225)) (node (lf 103914386186381) (lf 15638143177) (lf 110016382146554406048989228) (lf 128652524994576)) (node (lf 3154468875) (lf 63228026183699) (lf 13872528070710125199416) (lf 16107044899)))) (node (node (node (node (lf 1335443) (lf 136351119769646) (lf 1335443) (lf 1335443)) (lf 15906218155) (lf 14295916693) (lf 68727329235005)) (node (node (lf 13892722831) (lf 131956025983066) (lf 13892722831) (lf 13892722831)) (lf 30239992635415) (lf 14698569931) (lf 3522871)) (node (lf 14429659287) (lf 1663171) (lf 127008828350631) (lf 3309933)) (node (lf 1335331) (lf 8634004080183119200394) (lf 16175169712) (lf 131951596797976))) (node (node (node (lf 13355835527) (lf 13826023502) (lf 13355835527) (lf 13355835527)) (lf 96218677297294) (lf 12617996332616565440534) (lf 8657969249)) (node (node (lf 97316511015049) (lf 16107044965) (lf 97316511015049) (lf 97316511015049)) (lf 66524279136281) (lf 105181121517887267174711324) (lf 3293509)) (node (lf 84628054252200188107210772) (lf 56630151028807) (lf 108807751488355205353373736) (lf 3408249)) (node (lf 1876141) (lf 1695823) (lf 16309313715) (lf 126454307012636))) (node (node (node (lf 5033517067) (lf 16241279043) (lf 5033517067) (lf 5033517067)) (lf 1466419) (lf 66526426882073) (lf 3211535)) (node (node (lf 14161191059) (lf 138554169589866) (lf 14161191059) (lf 14161191059)) (lf 3422904347) (lf 6510321753) (lf 3473751)) (node (lf 6107127819) (lf 8486430125394151096454) (lf 15906726115) (lf 83572547584016)) (node (lf 819750800901554310) (lf 7584096333) (lf 136905641320629) (lf 14362632278))) (node (node (node (lf 112710479126669) (lf 138552290541646) (lf 112710479126669) (lf 112710479126669)) (lf 7852204085) (lf 1117012018962530504) (lf 3162407)) (node (lf 954862087250813074) (lf 16980091037) (lf 893029) (lf 3539297)) (node (lf 990895282651873428) (lf 1663051) (lf 132507057873101) (lf 138548129792016)) (node (lf 129204361732267) (lf 133605092925651) (lf 136905641238713) (lf 16643981347)))) (node (node (node (node (lf 1543626759) (lf 113261912113206) (lf 1543626759) (lf 1543626759)) (lf 12684992653) (lf 14832803989) (lf 14020102025498287898684)) (node (node (lf 113811198697611) (lf 827488) (lf 113811198697611) (lf 113811198697611)) (lf 1396146124410372118) (lf 1810525) (lf 3391803)) (node (lf 12282159251) (lf 1646787) (lf 127558852591782) (lf 3441009)) (node (lf 811043) (lf 6241755211) (lf 64329148555347) (lf 10469269532))) (node (node (node (lf 13745036271623) (lf 14631329882) (lf 13745036271623) (lf 13745036271623)) (lf 62125695688745) (lf 118211661586583) (lf 3260675)) (node (node (lf 96766755192968) (lf 16643981413) (lf 96766755192968) (lf 96766755192968)) (lf 11511308765289616048152) (lf 121510733389981) (lf 3162443)) (node (lf 101715094446217) (lf 56630151012359) (lf 136905372803273) (lf 3219847)) (node (lf 30239724216359) (lf 12322848423038629232654) (lf 2007157) (lf 136349911810076))) (node (node (node (lf 13624254603) (lf 16912449603) (lf 13624254603) (lf 13624254603)) (lf 7717969971) (lf 66526963769417) (lf 3162391)) (node (node (lf 12013756563) (lf 136355683172466) (lf 12013756563) (lf 12013756563)) (lf 172626681348122) (lf 1859683) (lf 3359067)) (node (lf 120407060603027) (lf 7047028807) (lf 1941613) (lf 100065222246416)) (node (lf 7046766631) (lf 7584096273) (lf 9298276040563618513076) (lf 1335392))) (node (node (node (lf 25839664226315) (lf 15369683030) (lf 25839664226315) (lf 25839664226315)) (lf 12148170901) (lf 1117012018828214424) (lf 3440943)) (node (lf 30238247673863) (lf 12685090993) (lf 1941733) (lf 3424615)) (node (lf 10403111055) (lf 50033081278475) (lf 139104396091565) (lf 95667712540696)) (node (lf 1053936882281627786) (lf 133605092909203) (lf 136905574121656) (lf 11677491246))))) (node (node (node (node (node (lf 1138823) (lf 11677728814) (lf 1138823) (lf 1138823)) (lf 4094042157) (lf 5973385299) (lf 2072795)) (node (node (lf 9961593089371192508422) (lf 136353804124246) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 12685058197) (lf 50033349713947) (lf 3162419)) (node (lf 10256632912558071889926) (lf 1507504) (lf 1612345848116297798) (lf 3359083)) (node (lf 1228942) (lf 120410416455883) (lf 1974385) (lf 117657945423896))) (node (node (node (lf 4765048839) (lf 15369420854) (lf 4765048839) (lf 4765048839)) (lf 1360113478899417102) (lf 48934106587159) (lf 1139544861982818492)) (node (node (lf 1187857) (lf 16241279072) (lf 1187857) (lf 1187857)) (lf 101167352135846) (lf 51133398229021) (lf 3277117)) (node (lf 14429905047) (lf 1876169) (lf 62129454243881) (lf 3473779)) (node (lf 368681) (lf 14832738507) (lf 1666395641519685682) (lf 13087506460))) (node (node (node (lf 109961364447366) (lf 1876163) (lf 109961364447366) (lf 109961364447366)) (lf 11879702673) (lf 1777753) (lf 3449251)) (node (node (lf 5570224147) (lf 131956831289446) (lf 5570224147) (lf 5570224147)) (lf 136901614297241) (lf 1135028616763637916) (lf 3162451)) (node (lf 972878684850667656) (lf 127007486189767) (lf 59930565173323) (lf 3359103)) (node (lf 56628003266567) (lf 13893157006) (lf 68727597867093) (lf 12215148598))) (node (node (node (lf 13624369291) (lf 13825253454) (lf 13624369291) (lf 13624369291)) (lf 133602945163411) (lf 136903762043093) (lf 3244321)) (node (lf 10182981059645553156114) (lf 8389107757) (lf 133606435250403) (lf 3244381)) (node (lf 1286173) (lf 14564270279) (lf 68727060930637) (lf 9664462864)) (node (lf 1400875) (lf 63228026216531) (lf 66528306077785) (lf 15436374118)))) (node (node (node (node (lf 1204363) (lf 128654538260526) (lf 1204363) (lf 1204363)) (lf 90673421238059478307651596) (lf 14564368595) (lf 138554707362010)) (node (node (lf 9731956871) (lf 15369715802) (lf 9731956871) (lf 9731956871)) (lf 31339772796967) (lf 12765570287405265141786) (lf 3424567)) (node (lf 118207768879251) (lf 680003) (lf 128108608643271) (lf 3539307)) (node (lf 53328528777233) (lf 129207314800843) (lf 132507057856689) (lf 15369175064))) (node (node (node (lf 13355786375) (lf 133053121708086) (lf 13355786375) (lf 13355786375)) (lf 96768768688294) (lf 12617996333166656897094) (lf 8658067553)) (node (node (lf 3288604689) (lf 15436914790) (lf 3288604689) (lf 3288604689)) (lf 1515577) (lf 68725987057693) (lf 3195205)) (node (lf 48930482233367) (lf 1026937276964864194) (lf 66528037642281) (lf 3342709)) (node (lf 1417379) (lf 14832738445) (lf 16443662515) (lf 10469769244))) (node (node (node (lf 5033287691) (lf 15705071722) (lf 5033287691) (lf 5033287691)) (lf 132503030833297) (lf 66526963769431) (lf 3383707)) (node (node (lf 10134659219) (lf 131957099724906) (lf 10134659219) (lf 10134659219)) (lf 1116994424628740248) (lf 6376087639) (lf 3359063)) (node (lf 1946378251) (lf 127007486173319) (lf 1630362445917470762) (lf 3473791)) (node (lf 100617059360903) (lf 7584096335) (lf 112434676557187076642734132) (lf 13825064995))) (node (node (node (lf 86321394720907) (lf 131955220676686) (lf 86321394720907) (lf 86321394720907)) (lf 3825639475) (lf 136903762043033) (lf 3260709)) (node (lf 99516339658901) (lf 16980091061) (lf 1876069) (lf 3440993)) (node (lf 121506572230797) (lf 14564270217) (lf 110016824868412175078228012) (lf 131951059927056)) (node (lf 7181033515) (lf 102157552558725185994768402) (lf 13872528070710125068344) (lf 16107462768)))) (node (node (node (node (lf 1597587) (lf 138550143057966) (lf 1597587) (lf 1597587)) (lf 12685025453) (lf 14832836821) (lf 14020102025498824900700)) (node (node (lf 113811198713999) (lf 133055537627226) (lf 113811198713999) (lf 113811198713999)) (lf 1396146674501828646) (lf 14698569883) (lf 3277113)) (node (lf 100615582834823) (lf 1728707) (lf 127558852821190) (lf 3342701)) (node (lf 319523) (lf 8634058123378647646346) (lf 16175136944) (lf 133051108442136))) (node (node (node (lf 11208417415) (lf 14362001475) (lf 11208417415) (lf 11208417415)) (lf 1450033) (lf 119311441748167) (lf 3162371)) (node (node (lf 792713258540826760) (lf 16108003440) (lf 792713258540826760) (lf 792713258540826760)) (lf 66524279119897) (lf 139103053766869) (lf 3342661)) (node (lf 84628054252200188107210760) (lf 56630687899719) (lf 136905372803303) (lf 3424633)) (node (lf 1876149) (lf 5302214727) (lf 16309182643) (lf 128653330300956))) (node (node (node (lf 80396297311661228071944203) (lf 16241942642) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 3691421747) (lf 66526963769429) (lf 3326223)) (node (node (lf 10403111059) (lf 133057014022256) (lf 10403111059) (lf 10403111059)) (lf 172627352502314) (lf 6510321697) (lf 3490135)) (node (lf 10537361555) (lf 8486466154191170060422) (lf 15772442795) (lf 85771570872336)) (node (lf 1035923583015338118) (lf 7584096329) (lf 139104933028053) (lf 14630469667))) (node (node (node (lf 774704907479523466) (lf 119861129461846) (lf 774704907479523466) (lf 774704907479523466)) (lf 7852236853) (lf 977398781112287384) (lf 3326247)) (node (lf 1237015) (lf 139100905971869) (lf 958565) (lf 3162467)) (node (lf 990895282651873420) (lf 50033081294923) (lf 132507057873069) (lf 85772107743256)) (node (lf 129204227498123) (lf 118211795902611) (lf 136905641107641) (lf 16644333688)))) (node (node (node (node (lf 2617368583) (lf 117659958689846) (lf 2617368583) (lf 2617368583)) (lf 15906349229) (lf 16443416725) (lf 16980549869)) (node (node (lf 11745222791) (lf 1876064) (lf 11745222791) (lf 11745222791)) (lf 101717107957911) (lf 53332555817045) (lf 3440955)) (node (lf 14429642899) (lf 1679555) (lf 127008761233574) (lf 3457393)) (node (lf 1368227) (lf 7315497035) (lf 64329148555315) (lf 10940022812))) (node (node (node (lf 84122371432583) (lf 786499) (lf 84122371432583) (lf 84122371432583)) (lf 62125695688721) (lf 118761685926086) (lf 3293443)) (node (node (lf 96766755176584) (lf 16644874360) (lf 96766755176584) (lf 96766755176584)) (lf 12416639157) (lf 139103053766813) (lf 3244363)) (node (lf 119309428007049) (lf 56630687883271) (lf 1080992019110461640) (lf 3375485)) (node (lf 56628003282983) (lf 113813078204559) (lf 68727597867123) (lf 138548935098396))) (node (node (node (lf 10403045515) (lf 16913031292) (lf 10403045515) (lf 10403045515)) (lf 7717937171) (lf 53332287234073) (lf 3277079)) (node (node (lf 14161240211) (lf 138554706460786) (lf 14161240211) (lf 14161240211)) (lf 1548349) (lf 63229100089443) (lf 3391835)) (node (lf 120407060603019) (lf 729161) (lf 68727060930667) (lf 13087408144)) (node (lf 3825606697) (lf 1728595) (lf 9150688575524852891828) (lf 1876003))) (node (node (node (lf 25839664226311) (lf 126458199326806) (lf 25839664226311) (lf 25839664226311)) (lf 16443154611) (lf 1794139) (lf 3457327)) (node (lf 47830433718279) (lf 12617973936) (lf 2007269) (lf 3457383)) (node (lf 10335993998) (lf 58829174300683) (lf 132507057627309) (lf 100065759117336)) (node (lf 1417261) (lf 8043744303020015894674) (lf 136905573990584) (lf 13087653934))))) (node (node (node (node (node (lf 1204359) (lf 11677769774) (lf 1204359) (lf 1204359)) (lf 7315267629) (lf 7852433491) (lf 1990891)) (node (node (lf 9731956875) (lf 138552827412566) (lf 9731956875) (lf 9731956875)) (lf 16443220149) (lf 12765570287955625001034) (lf 3326259)) (node (lf 10256777027746147745798) (lf 1597507) (lf 1612345848116297766) (lf 3391851)) (node (lf 10335993998) (lf 129206509478091) (lf 70926084186217) (lf 119856968712216))) (node (node (node (lf 9597689991) (lf 126456051843126) (lf 9597689991) (lf 9597689991)) (lf 1360113478899384334) (lf 48934106488855) (lf 25636634718)) (node (node (lf 1140973581) (lf 16643981408) (lf 1140973581) (lf 1140973581)) (lf 101167352135830) (lf 68725718605853) (lf 3350935)) (node (lf 118209782145159) (lf 1745101) (lf 66527500755017) (lf 3539315)) (node (lf 434217) (lf 15906480331) (lf 1666395090623021106) (lf 113260167282716))) (node (node (node (lf 1138699) (lf 15435874371) (lf 1138699) (lf 1138699)) (lf 16174686383) (lf 53332287348821) (lf 3482023)) (node (node (lf 3422773267) (lf 133056342933606) (lf 3422773267) (lf 3422773267)) (lf 12416622745) (lf 6510338139) (lf 3277139)) (node (lf 972878684850651272) (lf 127008023060679) (lf 59930565173291) (lf 3383707)) (node (lf 56628540137479) (lf 113813011087502) (lf 68727597867061) (lf 1597475))) (node (node (node (lf 13624500363) (lf 15369617486) (lf 13624500363) (lf 13624500363)) (lf 819754100241744018) (lf 119311441764505) (lf 3178789)) (node (lf 86321931657363) (lf 8389107741) (lf 8634112179769926238370) (lf 3318163)) (node (lf 86322065875085) (lf 15638012103) (lf 68727060930605) (lf 15369109520)) (node (lf 3154485291) (lf 50033618214931) (lf 66528306077753) (lf 15704342563)))) (node (node (node (node (lf 1335435) (lf 131953073193006) (lf 1335435) (lf 1335435)) (lf 11879686315) (lf 14832804051) (lf 2072701)) (node (node (lf 113809185431687) (lf 126458467762266) (lf 113809185431687) (lf 113809185431687)) (lf 31339772796951) (lf 121510733439131) (lf 3473719)) (node (lf 10268893319) (lf 811075) (lf 128108608643239) (lf 3178861)) (node (lf 53328528744465) (lf 120410416439435) (lf 16175169768) (lf 126454038577176))) (node (node (node (lf 10134610055) (lf 136351656640566) (lf 10134610055) (lf 10134610055)) (lf 96768768688270) (lf 12617996333166656897046) (lf 8658034801)) (node (node (lf 82208726765350394861289480) (lf 15704342629) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 66524279136309) (lf 68725718556701) (lf 3227973)) (node (lf 48932092846103) (lf 1630279) (lf 108807456308923179341512744) (lf 3252619)) (node (lf 1482915) (lf 15906480269) (lf 134706483716307) (lf 10469810204))) (node (node (node (lf 2885902347) (lf 16107044931) (lf 2885902347) (lf 2885902347)) (lf 16174686353) (lf 53332287348761) (lf 3490059)) (node (node (lf 10403094675) (lf 133056611369066) (lf 10403094675) (lf 10403094675)) (lf 4094058523) (lf 6376087631) (lf 3408215)) (node (lf 6107144219) (lf 127008023044231) (lf 1630362445917274154) (lf 3506559)) (node (lf 127005875364007) (lf 6510206993) (lf 139104933028083) (lf 13825761358))) (node (node (node (lf 95117487743115) (lf 133054732320846) (lf 95117487743115) (lf 95117487743115)) (lf 7852171315) (lf 136903762026649) (lf 3309861)) (node (lf 117108525703317) (lf 12684992669) (lf 827491) (lf 3490145)) (node (lf 846763051944411276) (lf 15638012041) (lf 110016824881924623227781164) (lf 133050571571216)) (node (lf 7181000715) (lf 102158438002440724053245970) (lf 13872528070709319761976) (lf 16241279011)))) (node (node (node (node (lf 873787397950750854) (lf 12214362166) (lf 873787397950750854) (lf 873787397950750854)) (lf 11879686285) (lf 16443449557) (lf 14020102025498824900668)) (node (node (lf 11745222795) (lf 136354072559706) (lf 11745222795) (lf 11745222795)) (lf 1396146674501828630) (lf 14698504347) (lf 3309881)) (node (lf 118207768879239) (lf 1859779) (lf 127558852821158) (lf 3285391)) (node (lf 352291) (lf 1679437) (lf 132506990739632) (lf 136349643374616))) (node (node (node (lf 13355901063) (lf 14362894422) (lf 13355901063) (lf 13355901063)) (lf 26941189365777) (lf 119311441748119) (lf 3187075)) (node (node (lf 79724123619464) (lf 16241279077) (lf 79724123619464) (lf 79724123619464)) (lf 66524279021593) (lf 121510733455517) (lf 3162439)) (node (lf 101715094462601) (lf 56630687948871) (lf 132506789404873) (lf 3449251)) (node (lf 125356406571170) (lf 5302214671) (lf 133605898215603) (lf 131951865233436))) (node (node (node (lf 9597722763) (lf 16643981379) (lf 9597722763) (lf 9597722763)) (lf 7717953587) (lf 53332287332377) (lf 3375377)) (node (node (lf 12013723795) (lf 136355548954736) (lf 12013723795) (lf 12013723795)) (lf 172627352502298) (lf 6510288929) (lf 3539287)) (node (lf 10537361547) (lf 1646665) (lf 15772246187) (lf 10939924496)) (node (lf 1035927981061849222) (lf 6510157841) (lf 139104933028021) (lf 14631067738))) (node (node (node (lf 918828891648401546) (lf 14362083414) (lf 918828891648401546) (lf 918828891648401546)) (lf 12416622771) (lf 1117012018962530456) (lf 3457325)) (node (lf 30238247673875) (lf 139100905906333) (lf 1876195) (lf 3309923)) (node (lf 8117414155484147122316) (lf 58829979623499) (lf 139104127639757) (lf 10200834072)) (node (lf 129204361715851) (lf 133605361377491) (lf 136904835801273) (lf 16912769148)))) (node (node (node (node (lf 4764852231) (lf 119858981978166) (lf 4764852231) (lf 4764852231)) (lf 1433647) (lf 9003002018649834406036) (lf 16980549821)) (node (node (lf 13892706439) (lf 15435874400) (lf 13892706439) (lf 13892706439)) (lf 101717107859607) (lf 53332555817037) (lf 3473723)) (node (lf 118209782145171) (lf 1745091) (lf 1908841) (lf 3482023)) (node (lf 1400995) (lf 761933) (lf 64329148424243) (lf 95667980976156))) (node (node (node (lf 110511187435657) (lf 1597536) (lf 110511187435657) (lf 110511187435657)) (lf 11216124826914660876304) (lf 118761685926038) (lf 3326211)) (node (node (lf 1204243) (lf 16912449637) (lf 1204243) (lf 1204243)) (lf 136901614297269) (lf 139103053717661) (lf 3342667)) (node (lf 828746454143238280) (lf 98530627489893313900199942) (lf 1117020816129425608) (lf 3391869)) (node (lf 56628540153895) (lf 13893189830) (lf 66528306159701) (lf 11677319203))) (node (node (node (lf 11476787339) (lf 117661569302606) (lf 11476787339) (lf 11476787339)) (lf 92487031301390908245950482) (lf 66526963769369) (lf 3293463)) (node (node (lf 14161436819) (lf 138555109113976) (lf 14161436819) (lf 14161436819)) (lf 4094074909) (lf 106993846205060452603936802) (lf 3440987)) (node (lf 14698111123) (lf 860233) (lf 62129722712109) (lf 113259361976336)) (node (lf 7046832169) (lf 50033618231379) (lf 9298262528114529304756) (lf 1335397))) (node (node (node (lf 43433863553039) (lf 128657222615126) (lf 43433863553039) (lf 43433863553039)) (lf 12685090997) (lf 51133398278219) (lf 3506479)) (node (lf 47832447000599) (lf 12617973936) (lf 1892455) (lf 3211625)) (node (lf 10335993998) (lf 58829979607051) (lf 8855504637150434525356) (lf 10201096216)) (node (lf 3288703019) (lf 8929206032956583854226) (lf 136904768684216) (lf 113261375242286))))) (node (node (node (node (node (lf 1335431) (lf 15369355310) (lf 1335431) (lf 1335431)) (lf 4094009357) (lf 7852466261) (lf 1990875)) (node (node (lf 96216999387275) (lf 14630518874) (lf 96216999387275) (lf 96216999387275)) (lf 16443154581) (lf 12765570287955625000986) (lf 3359031)) (node (lf 10268893331) (lf 581699) (lf 1612345848116068390) (lf 3457387)) (node (lf 18143888220177) (lf 113813212455051) (lf 7584194665) (lf 10201333784))) (node (node (node (lf 10134560903) (lf 128655075131446) (lf 10134560903) (lf 10134560903)) (lf 1360112928808026126) (lf 52232641470535) (lf 8658067577)) (node (node (lf 2214731791) (lf 16912449632) (lf 2214731791) (lf 2214731791)) (lf 101167352037526) (lf 68725987057749) (lf 3547567)) (node (lf 7896026202252887867526) (lf 1876173) (lf 66527500754985) (lf 3178869)) (node (lf 434221) (lf 13758980237) (lf 16443662563) (lf 117658213859356))) (node (node (node (lf 1812062219) (lf 15436636262) (lf 1812062219) (lf 1812062219)) (lf 11879686289) (lf 66526426882133) (lf 3514795)) (node (node (lf 5570256915) (lf 136354877866086) (lf 5570256915) (lf 5570256915)) (lf 16711622837) (lf 6510338135) (lf 3293523)) (node (lf 1269787) (lf 127008023109831) (lf 59930564976683) (lf 3408255)) (node (lf 88858040197222780681601030) (lf 6510207053) (lf 112434528969722038816768052) (lf 1335363))) (node (node (node (lf 9887797121271134789642) (lf 126457662455886) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 1089970077883973778) (lf 136903762043081) (lf 3195173)) (node (lf 99516339626131) (lf 11658900734476825231388) (lf 8929260084949279064226) (lf 3375457)) (node (lf 103914386186389) (lf 13490512009) (lf 68726792233005) (lf 126453501706256)) (node (lf 7181017131) (lf 63227757748243) (lf 13872528070710125199448) (lf 15704809578)))) (node (node (node (node (lf 1597579) (lf 133052584837166) (lf 1597579) (lf 1597579)) (lf 12684992683) (lf 16443416787) (lf 68727329366109)) (node (node (lf 11745239183) (lf 128657491050586) (lf 11745239183) (lf 11745239183)) (lf 31339772698647) (lf 121510733373595) (lf 3506487)) (node (lf 12282175639) (lf 1630403) (lf 128108608413863) (lf 3244397)) (node (lf 1297054836503805968) (lf 129206509461643) (lf 132506990739632) (lf 128653061865496))) (node (node (node (lf 11208351879) (lf 138550679928886) (lf 11208351879) (lf 11208351879)) (lf 96768768655502) (lf 12617996333166656798742) (lf 8658034785)) (node (node (lf 97316511015053) (lf 15705350250) (lf 97316511015053) (lf 97316511015053)) (lf 66524279136297) (lf 68725718491165) (lf 3260741)) (node (lf 84628054144109948558278664) (lf 47834058006599) (lf 108807751456828358694338600) (lf 3375481)) (node (lf 1482925) (lf 1062970472097464460) (lf 16309313747) (lf 15369207836))) (node (node (node (lf 5033385995) (lf 16107724912) (lf 5033385995) (lf 5033385995)) (lf 1080961229026328720) (lf 66526426882121) (lf 3326221)) (node (node (lf 12013707411) (lf 136355146301546) (lf 12013707411) (lf 12013707411)) (lf 4093992987) (lf 6376054863) (lf 3424599)) (node (lf 6107127827) (lf 7896134315035445444742) (lf 1630361895557480490) (lf 3539327)) (node (lf 127005875298439) (lf 7583948817) (lf 136905641320661) (lf 14362001443))) (node (node (node (lf 95118293082253) (lf 136353267253326) (lf 95118293082253) (lf 95118293082253)) (lf 4094107701) (lf 136903761928345) (lf 3326245)) (node (lf 117110136348821) (lf 16980091053) (lf 860261) (lf 3514795)) (node (lf 990878240020267148) (lf 1044953874296258696) (lf 139104396091627) (lf 136349106503696)) (node (lf 96218878664843) (lf 120410953392339) (lf 136905641238745) (lf 16241680498)))) (node (node (node (node (lf 2617319431) (lf 13087719478) (lf 2617319431) (lf 2617319431)) (lf 15906250925) (lf 14564368533) (lf 14020102025498824769596)) (node (node (lf 13892706443) (lf 138553095848026) (lf 13892706443) (lf 13892706443)) (lf 1396146674501730326) (lf 990912328639266970) (lf 3359035)) (node (lf 118209782161559) (lf 11953940565911115726914) (lf 1044962122311188646) (lf 3375473)) (node (lf 417827) (lf 630859) (lf 1990771) (lf 138548666662936))) (node (node (node (lf 13356032135) (lf 14630469699) (lf 13356032135) (lf 13356032135)) (lf 62125695688749) (lf 119311441649815) (lf 3195139)) (node (node (lf 96766755192972) (lf 16242221170) (lf 96766755192972) (lf 96766755192972)) (lf 11511025036863824265240) (lf 139103053766861) (lf 3211591)) (node (lf 119307280507017) (lf 47834057990151) (lf 136904835915977) (lf 3187075)) (node (lf 1368103) (lf 5302181903) (lf 1099011914909499570) (lf 133051376877596))) (node (node (node (lf 10403029131) (lf 16644595832) (lf 10403029131) (lf 10403029131)) (lf 3691405331) (lf 66526426865689) (lf 3277077)) (node (node (lf 14161207443) (lf 138554572243056) (lf 14161207443) (lf 14161207443)) (lf 172627352436762) (lf 106390194929471084095537184) (lf 3178841)) (node (lf 14698127515) (lf 598087) (lf 1062978719843958954) (lf 95667175669776)) (node (lf 3825541159) (lf 7583899665) (lf 136905641074869) (lf 786467))) (node (node (node (lf 1171471) (lf 14362124374) (lf 1171471) (lf 1171471)) (lf 12685058227) (lf 1117012018962432152) (lf 3408175)) (node (lf 47830433718291) (lf 1135011022027194524) (lf 1908965) (lf 3342691)) (node (lf 990895282651824268) (lf 58829979639883) (lf 139104396091597) (lf 10939990040)) (node (lf 783720904639398026) (lf 120410953375891) (lf 136905574121688) (lf 100067235512366)))) (node (node (node (node (lf 2617434119) (lf 12214599734) (lf 2617434119) (lf 2617434119)) (lf 25841409253391) (lf 1761367) (lf 16980484317)) (node (node (lf 13892968591) (lf 15704342624) (lf 13892968591) (lf 13892968591)) (lf 100617327796375) (lf 68725987057755) (lf 3506491)) (node (lf 12282159239) (lf 1679561) (lf 66528037642343) (lf 3391859)) (node (lf 1466531) (lf 893005) (lf 1666395641519816786) (lf 100066027552796))) (node (node (node (lf 83572548509830) (lf 1876035) (lf 83572548509830) (lf 83572548509830)) (lf 11879702701) (lf 118761685827734) (lf 3350935)) (node (node (lf 1812127763) (lf 16913309820) (lf 1812127763) (lf 1812127763)) (lf 12416639129) (lf 139103053652125) (lf 3457359)) (node (lf 972861642219094152) (lf 98531217785703672605851654) (lf 1117024664621449416) (lf 3416479)) (node (lf 30239724199943) (lf 113813011087502) (lf 66528306159669) (lf 11678277678))) (node (node (node (lf 13624270987) (lf 119860592590926) (lf 13624270987) (lf 13624270987)) (lf 100617462112403) (lf 66526426767385) (lf 3375385)) (node (lf 7748434236364146507923) (lf 8389107765) (lf 106994141352965631956762658) (lf 3473755)) (node (lf 14698111115) (lf 598025) (lf 68726792478797) (lf 117657408552976)) (node (lf 7046897705) (lf 63227757764691) (lf 9298276040562678857908) (lf 1876131))) (node (node (node (lf 43433863536651) (lf 131955757547606) (lf 43433863536651) (lf 43433863536651)) (lf 12416622741) (lf 51133398278171) (lf 3522863)) (node (lf 47832446984211) (lf 1540280) (lf 57731273482279) (lf 3309929)) (node (lf 1261718) (lf 99739700883462732043010058) (lf 9298226494919463764140) (lf 13087473688)) (node (lf 4094009387) (lf 8929206034056095482002) (lf 2072819) (lf 117659421818926))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x237e3b1823b1005 0x14122b5c4f10ad5 0x10ea470c1930332 0x19e2471c503065a) (w 0x239e37c88e58e6a 0x2292474c05d0781 0x1e32475c89d0a3e 0x11743c848ed88ba)) (q (w 0x2272477c8d51142 0x1cca476c8c711da 0x1cd438c48f18e6a 0xb41e147198e66) (w 0x23ce234832a8e67 0x179a47ac7350dd5 0x1d0c31248f78a3e 0x1d14397464b8c96))) (q (q (w 0x1d0e3a2874291f3 0x1a5a47dc6250dce 0xf643b346978e8a 0x1b9433648fd9186) (w 0x23fe18b81a90d62 0x1424480c6450df5 0x1d0e3a1872e9207 0x241e47b89058c4a)) (q (w 0xef2343c8f90d0d 0xaac15248f9865a 0x242e1a383bc9213 0xf02486c3d90ed1) (w 0x704110490f80b6 0x244e1ec876e9223 0x224248ac8d5114a 0x12843da491787b2)))) (q (q (q (w 0x1d3431249199122 0x247608681829237 0x247e26284c710e5 0x247c43a84cb110d) (w 0x24860f58222923f 0x97433287370d05 0x48c0c246838352 0xd94287853c9247)) (q (w 0x249e1c383bc924b 0x1852494c2810bbd 0x24ae31385c505be 0x24b611c852b0b11) (w 0x60a497c27504c9 0x4440bf49318222 0x60249ac7ff1267 0x1f4400a4937813e))) (q (q (w 0x27c40c4939906a 0x1bbc376493b8fee 0x1afe38e86be8ddb 0x1a2a360c6ef0d81) (w 0x1d1436c493d8c86 0x1a7a49fc6e70db3 0x1cfc34c469f8c8e 0x1a7e34f86e09283)) (q (w 0x1f5641c87d50029 0x5241cc6d90e75 0x524a1c7f510b6 0xbda4a2c7d9107a) (w 0xbfc18189478426 0x252e31f86b29293 0x23ca3a4c7490c49 0x27c42f48f388ca))))) (q (q (q (q (w 0x133c439494d9002 0x25c42f494f899a 0x191433d49518faa 0x251404b886092a7) (w 0x217404b801492ab 0x255426388350fa2 0x1324267887492af 0x200a4abc957099f)) (q (w 0xa5a4acc861013e 0x27c3ff495b8556 0x25764ac84c710ba 0x523efc7df0029) (w 0x222a4afc15d02be 0x1a3a4b0c89b098a 0x1cd436746478c8e 0x1b2e3a286ca92c7))) (q (q (w 0x259640b87c30029 0x19ec4b3c71d0e95 0x25a6112867b8c4a 0x25ae15f810f0279) (w 0x8b233fc6490cfd 0x8fc18041ef83de 0xcaa4b7c2ef12db 0x112c41644b7896e)) (q (w 0x1cf24b8c81f1036 0x11ac2fd49738e7e 0x25de04f818492eb 0x6d24bcc0970301) (w 0x1fd4409897b847e 0x27c116497d917e 0x21e43e881b492ff 0x260635483168fa3)))) (q (q (q (w 0x1fd645f87f50369 0x19ba4c1c2ef0601 0x60231fc1a90c7e 0x41c0bf466f812a) (w 0x261e2e685fa930b 0x26260cd819f0551 0x262e18783130881 0x1a224c6c24505f9)) (q (w 0xa6416a898f9282 0x264e0ae817e9323 0x1b6a4cac15d0029 0x265e36686db8e7e) (w 0x141a4ccc3470785 0x22924cdc6430df2 0x22924cec62b0c4e 0x20b24cfc62d0c62))) (q (q (w 0x260a4d0c81f0c5e 0x229c40181b512f6 0x1a2a3ecc7d91136 0x924180468b91ca) (w 0xa8a4c1c2ef11cb 0xd4a4d1c19b033e 0x9dc15149a5861e 0x25ee4d181cd12f6)) (q (w 0x146a4d1c3e31119 0x141a4d3c30f062a 0x1fec00a49a98a3e 0x262400a49ab8f7e) (w 0x1f3400a49899316 0x18bc46347cd9062 0xfcc21e49ad913a 0x66c0e949af88ca)))))) (q (q (q (q (q (w 0x9ec2d5826683a7 0x1d36377874c9363 0x267c450862f11a9 0x13dc27d85f8933f) (w 0x1916322871a9367 0x1c6e3ff844b1021 0x1eac45384a5110d 0xdbe29a836e936b)) (q (w 0xf0a381c7450e05 0x14742c947458696 0xb5a4dcc5ed136f 0xb2a4ddc2e503d6) (w 0x164c45049bd835e 0x1cd439049bf8a3a 0x16424e0c69b0e43 0x15642c749c38ab2))) (q (q (w 0x271e1a483c2938b 0x22444e4c3d90ec1 0xc3c18883bc9397 0x273e04e8014939b) (w 0x274640e81c11119 0xbda4e9c15302fd 0x1cbc2f649d584fa 0x27661ec887e93af)) (q (w 0x276e090811b0029 0x15fa4eec59110fd 0xd41e149df89f2 0x278e345822693c3) (w 0x109e2d284270a11 0x279643084cd110d 0x19944f3c7370c65 0x17aa4f4c1a90002)))) (q (q (q (w 0x2744aa49eb88ba 0x27be39f871e93db 0x16324f8c1eb044d 0x2c409e49f38ab2) (w 0x27de1b5804093eb 0x18ce31a86330001 0x164a31ac1570301 0xdc1e149f9848a)) (q (w 0x27f62dd85a293f7 0x7e24ffc15d1289 0x1cfc33b420d841a 0x204234cc6991403) (w 0x13244364a0383d6 0x132440c4a059146 0x13244534a07903e 0x132442f4a0990e2))) (q (q (w 0xb624f2c9e5098a 0x7041134a0b84b2 0x192632486a0941b 0x27aa350c5bb0c2d) (w 0x3cc0c249eb8562 0x284604e83c0941f 0x139a509c1c10a11 0x1cea273c1a109ea)) (q (w 0x2740c14a158d2e 0x28661c583c0942f 0x217250dc3cf1141 0xe2c50ec861098e) (w 0x21aa50fc4cf123e 0x147c4eb4a2187b2 0x288e4c7829293af 0x1d7a512c0770445))))) (q (q (q (q (w 0x9642d249d993b2 0x18402e8180944f 0x12ce25984b69453 0x12de41e84c91061) (w 0x5fa50ec4cf1439 0x10542ed4a2b81ae 0x28be500871e945b 0x8b2383c71d0e0d)) (q (w 0xb52518c20f0426 0x7ac2a64a3384b2 0x28de39f8704946b 0x13243e64a398d12) (w 0x19241694a3b928a 0x28fe29a858c947b 0x273a382ca010e09 0x205c3e18a07012e))) (q (q (w 0x255426289508f87 0x25464f283b1013a 0x234a4e7c1c10525 0x13144464a0187b2) (w 0x13244334a41913a 0x1cdc3614a43913a 0x109a522c6a90d87 0x1904321871f0df2)) (q (w 0x109e11386770cf2 0x1ae2320c51d0a05 0x215c4ca46438e6e 0x27c4d546b9912a) (w 0x27448e471f813a 0x26560db8296923b 0x60a523c55b0c31 0x4640bf4a498066)))) (q (q (q (w 0x1be639a86f89497 0x110239ac3470789 0xcaa526c033006e 0x27c1e04a4f8826) (w 0xcc01b843e94a3 0x29561b1843c94a7 0x163252bc15d0309 0x1a2c1104a598a7a)) (q (w 0x297612882a894b7 0x17dc2fe82810bb9 0x298606d817e94bf 0xaa4531c0d902fd) (w 0x299e22885ea94cb 0x263e169898f0529 0x1532534c1f50461 0xc3c1de4a6b8e0e))) (q (q (w 0x29be04f83c494db 0x29c606c81d30551 0x52539c11902fe 0xc0a3bbc77f0eee) (w 0x9f4180477f8466 0x6bc1278a758606 0x44f386a894ef 0x9dc17f46a9862e)) (q (w 0x27a24f3c92f04ca 0xbfa53cc25304ae 0x2140c04a7b8596 0x217c265885c94fb) (w 0x14742fc494f929e 0x1a6634c8a0a94ff 0x604505c0d30305 0xc0c10982fe9503))))))) (q (q (q (q (q (q (w 0x1e9a542c24f1507 0xa62543c873029a 0x139252dc1c114b6 0x132444f44e589ea) (w 0xd8c1a74a8990d2 0x130419284c29517 0x130e04b81828983 0x1102546c38b0779)) (q (w 0x97c1524a5594aa 0x18943a185ea951f 0x135a548c5bb0e87 0x1b6c3a34a9391f6) (w 0x2a5e3128485152b 0x2a66262862b093e 0x2a6e1b983790d51 0x16921d4c3a90afd))) (q (q (w 0x10722bfc54f05a2 0x179a54ec439086e 0x152254fc51d0b72 0xd9c0214aa18ab6) (w 0x14cc2c9402b8056 0xf941ee86a886cf 0x2a9611989b69547 0x164c2c682170751)) (q (w 0x182430283fc8753 0x2dc0128042954f 0xd1c2204aa98176 0x2ab624f84889557) (w 0x135a487c063121d 0x1af249fc487127e 0x41c0863d0d4a 0x2abe04881828d7b)))) (q (q (q (w 0x1b4a558c08502f5 0x135a323c2950c8e 0x2032367c6cf11ea 0x5543ce48f58796) (w 0xf2418b4ab38312 0x1d343694ab58d66 0x1d1c312474d8c4a 0x2ae62558a92956f)) (q (w 0x2aee39e873f156d 0x127c5494abd8c26 0x1cf439f8746957f 0x1ace35983168e7b) (w 0x1bea39fc0970781 0x140c37dc62512ce 0x2ca3a3c80d0a3e 0x1bbc3694967826a))) (q (q (w 0x189439e86188da7 0x2b06324874e8e7b 0x1a42561c62505b2 0xa543a786918d4e) (w 0x3f41588ac58c4a 0x1fec3df895e958f 0x10ec01a843c92bf 0x2b2e17282d49593)) (q (w 0xc0a566c0350789 0x1a4414c4acf8556 0x2b4e048875695a3 0xd4e1de8a1106a5) (w 0xa8c152803303a5 0x2b5e0b8879c95ab 0x172435886e50e51 0x147c2814ad9862e))))) (q (q (q (q (w 0x1ab6356831695b7 0xd3a56ec0910781 0x2b7e2898515006e 0x17da570c53f0a25) (w 0x1efc4ed4ae38a66 0x17fc40947bf8ff6 0x2b961c2835293b7 0x11e2573c5b90c2d)) (q (w 0x2ba621d8441022e 0x19ca358c6b1062d 0x18924a5c3171296 0x764298474b8e96) (w 0x1de2575c5030a12 0x110c22e843d0216 0x2916522831695db 0x1892370c6ef0dc1))) (q (q (w 0x241c4064ac19582 0x1d1e3a3880895df 0xf0a577caef1011 0xb52569c3d915a6) (w 0x2a542434af19582 0x14742f34a958c4a 0x2bd61a3843a95e7 0x5fa57bc5330b19)) (q (w 0x16c0c14af9828e 0xb042fd4afb82fe 0x139e18a84e695fb 0x99a272c1a109c9) (w 0x66c0e84267833e 0xfee18983fa83a3 0x17722edc4fb0bb5 0x68427445dd89f6)))) (q (q (q (w 0xd3e187834e89d3 0x7da1fec31307f9 0x6740fc41f7833a 0xffe18983fe83f3) (w 0x24920eac19b03a9 0xc3c1a8492589ee 0x176627d85d886a3 0x24a2132c19f04c9)) (q (w 0x13ec2ef492989f6 0xe4e18883928bbf 0xe422bec4f90af9 0x13dc29d43918622) (w 0x14fe27b853e95ff 0x14f22c0c4f90b01 0x67c497453d89ee 0x26c60cf89b0925f))) (q (q (w 0x28b238fc0970e3d 0x6741064a2d89f6 0x2a2e1878a8a841b 0x23da189c313154d) (w 0x13bc29648f78c5a 0x172627985c88a5b 0xdfa1c0c3090701 0x13bc297437f8612)) (q (w 0x14c627785308a5f 0x171a2e5c4f30b95 0x65c12e45c789e6 0x71e0c981c684bb) (w 0x15a22b6c4f10ad9 0xc2c1f5456989e2 0xfb618583ec87d7 0xcfa0e4c1930391)))))) (q (q (q (q (q (w 0xc1c19e433f860e 0x137e0cc84de867b 0x138226ec19909b9 0x42c4d744e18332) (w 0xdbe1a1836e935f 0x29a24f5c62f13d5 0x13145564aa7812a 0x24b6316892c955b)) (q (w 0x279a35cc7f30d71 0x65c34149e7833e 0x25ee17c897a8d07 0x2a6a35ec3090d79) (w 0x131455f4a9b8612 0x2a8e1858aa29603 0x249fc4c5127d 0x18f4000463b8c76))) (q (q (w 0x18de31b80008c7b 0x14a000c6390001 0x19940d440538c9a 0x193633381a88c73) (w 0x6a2332c6690351 0x19b40d446678cd6 0x82e33a820a8353 0xc5a334c6ab062d)) (q (w 0x1d3c31243178d5e 0x82e38e820a8c4b 0x1982029c6ef00a5 0x1cdc37946618d4e) (w 0x19b639b86b48cd7 0x19c232cc7370cb1 0x1ce431b46718e6e 0x193639c864c8c6f)))) (q (q (q (w 0x1992334c7390cd1 0x1cb435646658e5a 0x638a80008ceb 0xc5a333c7150ccd) (w 0x1b9432e43178e2a 0x1a9e37286c68cbb 0x1ac231dc6e50c75 0x1a9432746ab8dca)) (q (w 0x194e35286528c9f 0x1a12339c6a50ce5 0x1a9431e46858d4a 0x66e0cd80148c7b) (w 0x520d6c1ad0029 0x64400a41a18342 0x6760ce80148323 0x520cfc19f0029))) (q (q (w 0x1f1c00a41ab8356 0x1ab63ee80148d4b 0x52357c7e30029 0x1fac00a46b18fde) (w 0x1b1e3cd80148d6b 0x52372c7f30029 0x1d5400a46ef8fce 0x1e00381b4802b)) (q (w 0x6d2006c00d0369 0x1f240da40118022 0x137e18684de836b 0x138226ec30d09b9) (w 0x13b426f44e1861a 0x137627684dc89bf 0x1f7a270c4ed09c1 0xc5427246f39086))))) (q (q (q (q (w 0x13a627a84e88e2b 0x6420d0c3150341 0xc1435241918f8a 0x1a9642086ac860b) (w 0x25720dac8430369 0x211c35744cf899e 0x1abe42986b08d5b 0x1b1a358c84f0d69)) (q (w 0x215c37246b58f46 0x1b9642586ee8d8f 0x2c0200ac75b0029 0x14f42c946ef8c56) (w 0x2b2a38ec9df042e 0xa6c497472d829a 0x34003819e8e6f 0x1d3e36d8ab68e73))) (q (q (w 0x23fa3aac377152d 0xbfa3adc5250a4e 0x177c494879b850a 0x5fc01681268f8b) (w 0xb3c2a647c78302 0x1f7621a82a48f93 0x29623efc38306a5 0x51c0c047e38aee)) (q (w 0xe4a3f5c0770fcf 0xf0c1de87ef80be 0x164c10b89de8fe7 0x1c1c3a548418b1a) (w 0x202c4068aa11087 0x213e01a8182908f 0x214e19b832f0d51 0x5540c0805502dd)))) (q (q (q (w 0x2576176830090af 0x2a8254bc0d707f5 0xa0c0784acb89b2 0x5fc0b781730196) (w 0x2c0616d861882df 0x1ff2565c7071595 0x2c0e1b883771216 0x26aa364c63d0d91)) (q (w 0x34582c011000e 0xc041628249160f 0x582584c80705fe 0x51c2454b0b800a) (w 0x2a7e54f858c961b 0x202c406855b0e79 0x2c3e3a784888e7b 0x2c4613181190549))) (q (q (w 0x10b2589c55b1019 0x4944d54b1587b6 0x55c3ce4125823a 0x2c6616d8300962f) (w 0x25cc30b4b1b8466 0x2c7e1f48a9a963b 0x121a590c5590c25 0xaac17f48399072)) (q (w 0x201c1638b069647 0x2b3e1198ace964b 0xb940a688390c2d 0x2c7658e8ab69073) (w 0x17c00189a50785 0x1cb42ce8486964f 0x250436d859d8c2e 0xb943258ab70e76)))))))) (q (q (q (q (q (q (q (w 0x15cc2c84b29829a 0x2cb638f81809657 0x10b2597c2ab05f9 0xbc0cd4b3181fa) (w 0x2cd635586fe9667 0x2cde2b486ab0e21 0x26aa59cc6fd0a59 0x22c0c14b3b80be)) (q (w 0x2cfe08f8182967b 0x20e235ec39b0d79 0xba45824839894a 0xc0c17f8213160b) (w 0x9245824b41900e 0x2c16403830305fe 0x23fa5a1c0f30305 0xc0a2b1c5650ac6))) (q (q (w 0x3cc0bf4565950a 0xb6c17f4a85828e 0x2d1e0a38170968b 0x163a5a4c3db0879) (w 0x16e42fd4b4b8ae6 0x12940a6859c969b 0x2d3e39086dc8b3b 0xc025a8c2bf05fd)) (q (w 0xf8c41c4b538466 0x2d5e018844096ab 0x153c2a482010ad9 0x2d6e126859496b3) (w 0xbac583c807160d 0x2d7e1098b0696bb 0x12121f6ca4507d9 0x258c36d842b0766)))) (q (q (q (w 0x1452522c749156e 0x14b25b0c51d036e 0x1d0c2f3852d83be 0x1d2447884db0b32) (w 0x19d437e870f16b2 0xddc3aa83e10cd2 0x1de25accab7146e 0x1d5a5b1c43d0222)) (q (w 0x2d961e68591049a 0x202c1bb84db0a91 0x10f25b3c5590ade 0x12fc1954b698222) (w 0xf6c5b44b6b897a 0x16925b7c75516db 0x9342c84b7189b2 0x15fe2bf848a96e7))) (q (q (w 0x6040b980551355 0x1ffc3ce80e91592 0xf8c0a3814d083a 0xddc3aa848907b6) (w 0x2c1a5bacab70db6 0x122a077c41d01de 0x3bc1ed8411168e 0xcac5ba84a10f3a)) (q (w 0x188430f85770af2 0x23d41bb88070c36 0x202c3fd8ab70db6 0x2d942ff880f0c02) (w 0x2b5a077c80111ea 0x1d0a208c147029a 0x104424585991646 0x15dc2a4832b082e))))) (q (q (q (q (w 0x1fec2ac86210c3e 0x1b6c300880b100e 0x17fc4078ab7146e 0xf1c5ac44118886) (w 0x2a7c31145998792 0xbcc5834a9f8886 0x1e7454f8ad785ea 0x10442cc84990942)) (q (w 0x23d42c180ef0886 0x202c1bb874911e2 0x204c2ff8601101e 0x204440187f9100a) (w 0x184a077c8010ffa 0x35c1fe44118ab6 0x2c2254fc43f0876 0x2d6630b8b4785b6))) (q (q (w 0x15a25bac56f16c9 0x15a630986170412 0x1c3c5ba88130b76 0x1fe440283c70cea) (w 0x116455b8973101a 0x1c3e405881108a6 0x2dde1a285350a25 0x11743bc8b6f0e1d)) (q (w 0x20441e584430e36 0x2dd65ba88128e1f 0x179c309851d13e5 0x23c45ba85bb13e7) (w 0x2dd655b89730e92 0x9bc0ef85610351 0x1aac2f386130c2e 0x16641f085bb1522)))) (q (q (q (w 0xf1c5ba880b0eaa 0x23c44b9870f0792 0x1fe44028749156e 0xf2c40688110f7a) (w 0x1c3e12683008b33 0x6243ab879d05e2 0x13442cc4b75831a 0x20245bb80ee96f3)) (q (w 0x1fec2b78b6709d2 0x204c2cb847b0762 0x13a42894b6796ca 0x202407785350c02) (w 0xf8c2158335065a 0x1b4c51b8b670ffe 0xec43fd891b156e 0x127c409859708f6))) (q (q (w 0x2de41e5880d0b32 0x16661a2851281df 0x1de45b786051015 0x2d9e407844308ba) (w 0x1c6a5b7c605101d 0x2d9e40880ef16ce 0x14745bcc24d0b25 0x184c2bb881296f7)) (q (w 0x1fec20084050656 0x2da2200c559100e 0x204c5ba877908d2 0xfb420284010c26) (w 0x122406383c9078e 0x2a4c1ed86db12e6 0x202c1bb8755156e 0x1fe4402855916de)))))) (q (q (q (q (q (w 0x3bc5b74401883e 0x179c28e8b5a96eb 0xf341f68757080a 0x122406383c9078e) (w 0x1d2455b88f10db6 0x2dd440583770eaa 0x1fe4402841f0802 0x20345b380ef1022)) (q (w 0x641dc44018796 0x137a3aac337085e 0x1341dc854f066a 0x1bd43aa8633008e) (w 0xf241e386ab1302 0x1b6c51b86c10912 0x1d2455b891b12c6 0xf745b7880b06ee))) (q (q (w 0x10043ff8a4507ca 0x3bc3de87f9100a 0x9c42e4404d96ce 0x203a138c5e70bda) (w 0x3bc026849f13b6 0x3be14781c6809b 0x20020e3c2ab1689 0x14b42f544018c06)) (q (w 0xba4583452d8bce 0x19a437e852c8b93 0x19d437184b08dfb 0x19d617882fe8963) (w 0x16842cf80c907d5 0x1d5637a84dc8dc7 0xc0a4edc2e90019 0xf343ab8a45849a)))) (q (q (q (w 0xf2c4068a910556 0x20044088607101e 0x180c4094b5b809a 0x1344008b5b16cf) (w 0x2dbe1fb89aa96b7 0xe661d083990a91 0x1c021d0c4d116b5 0x15645b24b758c7e)) (q (w 0x16ec55b89730c26 0x1c442b44b65901e 0x11745b145698d56 0xe845b283f50886) (w 0x2d6c02688010e36 0x32436443a19022 0x7142cf85a10dc6 0x140c28480450bc6))) (q (q (w 0x45c19689ab0fee 0x2bb421e843b1592 0x112c22187bd0ff2 0x32622e877908a6) (w 0xe84409804d0801 0x7162dd8410809b 0x1452026c04d11e9 0x10fa1d0c51b06ca)) (q (w 0x42c4d54411869a 0x364152410b822a 0x1b263e48488822b 0x16323e4c3350855) (w 0x14d442048f59642 0x23c44f94535863e 0x13440149f392e6 0x271611989c4809b))))) (q (q (q (q (w 0x12d625c84b50655 0x1d5c3bc82c91489 0x1d5a576c18b0312 0x1de40428b21831a) (w 0x5fc49a81810f7e 0xb0417e49358ffe 0x183e307854896b7 0x8642ca85391551)) (q (w 0xc0459282c90436 0xf343ab824d0606 0x200c1e5880d009a 0x2d8e03b8180809b) (w 0x1454289803703a1 0xa9c13a826696cb 0x47c0e78b7d8552 0xaac22185fa96ff))) (q (q (w 0x2e0e08d89aa9703 0xcaa564cac9087a 0x118c1954b858a72 0x14dc289446388ce) (w 0x166629b8598970f 0x2b7e289836315bd 0x11be237846d0655 0x297a5c4c2c90605)) (q (w 0x10ea5c5c3210a72 0x183c3714b6f96de 0x183e57583350766 0x2e362ea82bd0bf1) (w 0x2e3e3a487210b3d 0x17ea5c8c51d0a0d 0xa142ee4b93857a 0x7b41f4863c972b)))) (q (q (q (w 0x127424d86b30afe 0x153c3de87f9100a 0x2c7e1f08b1e972f 0x1f225ccc6011025) (w 0x2e6e3a687c987c6 0x2c1a5c9c5d11725 0xb042fe4b9d8af6 0x127c39d88f4973f)) (q (w 0x2e86091843e91eb 0xef25d1c66b0c71 0xe1456e4ba5870a 0x2e9e40387fb08c6) (w 0x10ac47cc37111f1 0x1de25d4c3e31532 0x1ffc2358ba71642 0x1bbc48d86d31752))) (q (q (w 0x1343fe880f0886 0x1676172859c9643 0x51c5d3c0910301 0x10ac47c84849753) (w 0x200247cc6cb0db2 0x204c5908bab8c12 0x121a5d6c60b1643 0x1b4c370842d150a)) (q (w 0x2ec61f18baf9236 0x2c5c49a4bb38ffe 0x1de45498b178312 0x2ed6221841f08d6) (w 0x105c3ce88571681 0x1de423981890826 0x2d1439e4b419006 0x11b419587df0a66))))))) (q (q (q (q (q (q (w 0x1ff440387fb1682 0x2a4c1b485f5009a 0x2eb45da84431006 0x2c8640988031642) (w 0x17e25a0c1530e3d 0xd1c2894bad8b72 0x2443df8182976b 0x63449a87571566)) (q (w 0x11ac3bc86ef1567 0x1ff45d98443083e 0x2e9a5dbc443009a 0x6343ce875702ae) (w 0x2e5417f4bb98312 0x1de423682c90bf2 0x2a4c02687fd1772 0x203c4098bb71002))) (q (q (w 0x257c24b4b958886 0x16341d48841074a 0x2ede21583db100e 0x2c864018b211729) (w 0x2e561de836306a5 0x2a4c559c41f1565 0x1de402687fd1777 0x110c4018bbd88d6)) (q (w 0x1004221880f1766 0xb6c57344019642 0x2b261ed8ac895cf 0x136c2814b21890a) (w 0x242c5dfc32d1012 0x2efc21d4bc1877a 0x2a645dfc3db15ea 0x274a5e1cbc106e2)))) (q (q (q (w 0xf0438f8bc58236 0x2a625e3c04d0ffa 0x2f1c1b8838f1592 0x1ff4564cb290f3a) (w 0x2f0c594c80b009a 0x1be428e804d0ffa 0x17ea5e1c80f0e92 0x2c9458385d78bae)) (q (w 0x1ccc21f4bc98492 0x2f0c40947338692 0x20342ad8b289787 0x1cec30985590b1a) (w 0x17dc2dc880f0c96 0x1212594c8131786 0x2efe5e08371177e 0x1acc58381fb0c7d))) (q (q (w 0x163412a880d0a42 0x1ef43fc88050c36 0xf841ca85d50a3a 0x167c2d0832b03b2) (w 0x136c19683410a12 0x16e42e98809153e 0x2efc28e85f7176a 0x1fec300880b09d2)) (q (w 0x11ec02687fd100e 0x1be448d86e11652 0x186e40787490e42 0x2ca604680891355) (w 0x186e200861b1005 0xe064c086430701 0x1fe44028541072e 0x14cc0e94bc3809e))))) (q (q (q (q (w 0xb0c40685fd054e 0x4043ab87f707b2 0x3cc05f86330122 0xf04508832d0862) (w 0x1ff43de87f9077a 0x9b42e54bcb809a 0x26025e6c59f0b4a 0x2f0c40583751796)) (q (w 0x112402687f9100a 0x11343bc86d3088a 0x121c02783711762 0xf8c48d86e1090a) (w 0xb242fd4375901e 0x186c1ba87fe9787 0x1ff21bac4011006 0x2f0230dc04d151a))) (q (q (w 0xcac28e86f90706 0x13a42cc8bb50e92 0xd1c1f7861b1016 0x201c3fd87ff15ea) (w 0x166602687fd101e 0x2eaa30dc44d1661 0xb0c5b24a8d86ea 0x16e45e142c38bfa)) (q (w 0x14cc406855b0c26 0x1134161c7790586 0x2cc6405864b0e76 0x2cc45498bb90585) (w 0x192c39d804d0ffa 0x13a430188131016 0x200c3fd8599151a 0xb0e1ba88010802)))) (q (q (q (w 0xc9430988411625 0x201c2fb8a5f0b72 0x2dba2ccc8131016 0x2f04281838d065a) (w 0x164252fc73309b6 0x2e2c2ac832b1792 0xdc41c188470a92 0x1474281832d077a)) (q (w 0x201c3fd88130b32 0x1cec26d804d0ffa 0x28dc3a486f90c96 0x180c407880b156e) (w 0xb0c40088090c12 0xf0a161c40106ea 0xd1c48587331676 0x11040168b8286eb))) (q (q (w 0x1b9c36c848507b6 0x23cc3bc8ab309ae 0xf0c1b88385071e 0x201c3fd83471216) (w 0x1006221804d0ffa 0x10b42158021067d 0x211e2dd8b988b33 0x200c22184011765)) (q (w 0x35c21f4401901e 0xdd657a834706ea 0x2a363ff871b1761 0xb0c401840106ea) (w 0x2004407804d0ffa 0x110c4238aee8803 0x2b244094847901e 0x203c02687fd0c02)))))) (q (q (q (q (q (w 0x2c4e3df843e9593 0x10044238ac91519 0x203c16188111006 0x2bcc47a44019002) (w 0x211e3a4864b11e2 0x1bae37489f30dd5 0x15a6309839f0ad1 0x211c4b9845908a6)) (q (w 0x15043fc8805156e 0x180440985bb0b06 0xc841a08a9e91eb 0x203c47a881093e7) (w 0xb0c40184011002 0x1ccc4d544018c12 0x23c448485ec91eb 0xf6c06e84850dba))) (q (q (w 0x744192812515d2 0x17c01783931356 0xf0c581844306d2 0xb0c40883751216) (w 0xd1c28d851d1016 0x1fec20084e9176a 0x496400804d0ffa 0x7441f7811d1555)) (q (w 0xe34017832b1356 0x242c1e183690706 0xd1c40387fb06ea 0xd1c5da851b024a) (w 0x1ff43fd840109d2 0x2ec44004125809a 0x1cec0e28b6687df 0x716405880d0c96)))) (q (q (q (w 0xd7442083950df9 0x10ac2f383df0a3a 0x1cec3a086cb11e2 0x1de458482db0c2e) (w 0x16ec37584d71772 0x1fe440286031026 0xcb40e2858309fa 0xfbc02687fd077a)) (q (w 0xfba3a0c80f0ffe 0x2d643bc41c5838a 0x135c3988bb912e6 0x16ec28e86eb0bce) (w 0x1bae30188131082 0x1ff43a08383038a 0x203c3ff83ef009a 0x204440181250e36))) (q (q (w 0xcf2092c4010586 0x141433480230d6e 0x147c1e983d10b7a 0x2014406874715de) (w 0x1be4404804d0ff2 0xf6c22041c58e92 0xdc402f84850f7e 0x1e721f7c3bd0786)) (q (w 0x1d5c0c58b090b92 0x85c1b883c10122 0x14742ac85930a92 0xcb41a0850314b2) (w 0x1de4404880707de 0x1ff454981c51566 0x246c37084db009a 0x2adc51b87490df2))))) (q (q (q (q (w 0x71620f88111012 0x2efc2f18b6d0b3d 0x714221845d0ef2 0x136c02687fd1002) (w 0x1c8437c891b0dc2 0x203c40888090e92 0xe344798b12838b 0x201c3fd83bd0706)) (q (w 0x172620f8b170ef2 0x17241a4895f1269 0x107c02687fd1526 0x167c2f18a5e8b93) (w 0x172422180c907b6 0x1343fe81c508f6 0x1d2439086f909b6 0x32640788111012))) (q (q (w 0x15742c481fd0a95 0x141435581d70352 0xf442de85bf0bda 0x2034577851f07a6) (w 0x136c3de87f9100a 0x1be4325872f0e2e 0x202455b8a370e92 0xef41c186ea838b)) (q (w 0xe5c02886a883fb 0x16342ac85490a96 0xf9c00f851d0a4a 0x10ac217850307be) (w 0x7140fe832d0a12 0x1ffc38d8bb11002 0x1ef43fc88050192 0x1b4c26d804d0ffa)))) (q (q (q (w 0x28dc3a486f91236 0x202c4088809156e 0x19a435b40c9901e 0x100409280c883fb) (w 0x2d72064c2c31006 0x6f4282412585de 0x41c59642c38a4e 0x100630280c887cf)) (q (w 0x171a292c2c105fd 0x184c293c6ab0e52 0x2ebc16f873b07ba 0x1fe4402873d0c96) (w 0x2034405855b0b2e 0x2c1a2e4c6071002 0x17ec17f82130ba2 0x1de423582c90606))) (q (q (w 0x1ff42e487ff1566 0xf441e98811009a 0x204c20088fb09ae 0x17fc40680c91006) (w 0x2c0c36445c98192 0x1b6438189730c32 0x178e2ad86e70dd2 0x11a436f8acb15c1)) (q (w 0x1de41ba8b0307de 0xd1c2f184d71566 0x203402687fd100e 0x14ac31f43ef8bc2) (w 0xf4c15586b30bda 0xb8c39782ff07a2 0x192c1ee82db05be 0x20143ff8baf0e7a))))))))) (q (q (q (q (q (q (q (q (w 0x178e40687bd0ff2 0xb6c38b8b530b11 0x202428f873d0c96 0x202c2ad85e307de) (w 0x203430386051002 0x200c06485c91026 0x14621f7c0c90bfe 0x3cc58a45c98a3a)) (q (w 0x9cc20385268bc7 0x186430983d10dbf 0xe3c1e046eb87a6 0xfe408e843c8e07) (w 0x186436f86128e63 0x192c39d86ea8dbf 0x204c200880b0ab6 0x165c40187f9100a))) (q (q (w 0x17fc1f7880d0192 0x10e40c244018192 0x2ca40a38371077e 0xf6c1fc8487090a) (w 0x20341ec875716d2 0x11743bc891b0dc2 0x1ff422185e10e36 0x10043038801009a)) (q (w 0xfbe064880307de 0x1cfa200c3a50b19 0x2d1c2394387870e 0x17e42dc85cf0c2e) (w 0x135c37489730582 0x1de2375c5331006 0x265428c473d9776 0x10bc2fc832d0556)))) (q (q (q (w 0x1de423980fd0b9e 0x2b9c584473f8ffe 0x25cc39f82c90bf2 0x1ba43fb86910d96) (w 0x135c37586f10dce 0x2102374c5331006 0x2c12375c473064a 0xe941e08097164a)) (q (w 0xcac2c9858d042e 0x2bb43ce86eb08da 0x1fec30285350dd2 0x2ef402687fd100e) (w 0x14cc40180c91026 0x41c3bc446d87de 0x604374c18d0e3e 0x51c5d4875702fe))) (q (q (w 0x1b845ca83710912 0x200437384d71236 0x1ff43fd86070c96 0x102c23946eb809a) (w 0x11b45de86ea8de3 0x2ed2236c0c91006 0x14cc5718af50b5a 0x17ec14d85b68b5b)) (q (w 0x1cfe1f885cf087a 0x21023a0c38711e9 0x2c1a3a3c32b0a72 0x2c243ce82e905da) (w 0xfe421e47bf95da 0x2acc3df877891eb 0x1ff41f788031526 0xc7c57247bf809a))))) (q (q (q (q (w 0x21042e88b9c9213 0x24d62998ae30b1a 0x1e7438f810702dd 0x5be576817f0302) (w 0xe9c4008489028e 0xd4c3ef83710746 0x257e3fd831f064a 0xd4c59386070725)) (q (w 0x257c4cac7470642 0x24d4549891b0dc2 0x1ff430288070ff6 0x200c23687bf009a) (w 0x1d1a236c3ef0192 0x1cc439f89ab070e 0x16b43fd84e5100e 0x110c39988110c0a))) (q (q (w 0x238a39fc04d0ffa 0x1d0459083f90a86 0x14743038801070e 0xd6c36f85590b1a) (w 0x1cec2cb87f9100a 0x1be448d86e10c96 0x202c2d688090e92 0x1ff440884430c0a)) (q (w 0x24ba1c3c395009a 0x10f42fd85b701aa 0xe1c3a383f10b9e 0x139440988070e7e) (w 0x110c2d687fb0c0a 0xe1e02687fd1022 0x5bc00d80170159 0x5343ab863d00ce)))) (q (q (q (w 0x1ef43fc8ba902a2 0x8cc28381470c9e 0x16441f284210a3a 0x158424284890b1a) (w 0xdc41d183a5074e 0xd4c35986df1002 0xc7c19283950fbe 0x165c3fc88050ff6)) (q (w 0x1ffc22284491022 0x1b8437c89951012 0x246c3a486550e76 0x181440589350c96) (w 0xe1c40988070ff6 0x1343fe88110886 0x2044064880308da 0x5e06485ff07de))) (q (q (w 0x16bc4d5802f0a35 0x249c0858aab07f2 0x2c02033c3470786 0x15643258b090e76) (w 0xc9423c806714b2 0x1ff41f78807063e 0x32400b85e1009a 0x242c3f783c280cf)) (q (w 0x23cc39e40ad868e 0x200c40387fb00ce 0x204c221804d0ffa 0xc7c192847080cf) (w 0x60c5a0817e8217 0x1cb4217879d01e6 0x5be12886970d96 0x192439688570f39)))))) (q (q (q (q (q (w 0x35421789ab0daa 0x9441a5832d01e6 0x4f45228040870f 0x1cbc2f682ab070e) (w 0xd2c28585b702de 0x210428e87f3065a 0x1814409804d0ffa 0x6020b7c6071002)) (q (w 0x11b61e2838780c6 0x104c205841702dd 0x14d42388477082a 0x32440186050dd6) (w 0x42c3ff844307de 0x19e00b85e100ce 0x1b243ce8371178d 0x29642ac861905ca))) (q (q (w 0x28dc36d85e1100e 0xd043f9416f956e 0x192c39d816f063e 0x181c30288011016) (w 0x5be02687fd06ea 0x204a209c3a50e39 0x39c0b6416f82de 0x1e74583871f05d2)) (q (w 0x16440a3814d0492 0xdc41d283a70912 0x1e7220bc3c3077a 0x1d5c155818b160a) (w 0x23c428e824d0bda 0xe9436e858d0b22 0x1c6c1de8927082e 0x54c3ce44178bc2)))) (q (q (q (w 0xf040c5871f02fe 0x16345bc83a50eae 0x1d5c37483c089cb 0x16345bc84e5074a) (w 0xc0c13b8b5e89cb 0x9242c8454385fe 0x9d4583857b0b5b 0x139428585b70a86)) (q (w 0x178420b83250f8a 0x211a272c6071002 0x86c18045af8b72 0x1a5e12486558b22) (w 0x9d62a18275160e 0x16da2a1c90f0301 0x1fcc28585af04ea 0x1ff454984e51082))) (q (q (w 0x18142f0871b009a 0x9d630388011026 0x105e40084170fe5 0x51c1e08a2b0e3d) (w 0x1b6c242848706e2 0x105c196842b0d9a 0xf6c47c86e709ae 0x1ff4303880104ea)) (q (w 0x178438d87ff009a 0x100442042758c0a 0xd4c2098a588803 0x1ff440387fb04ea) (w 0x9d630285e1009a 0x18143f983651081 0x9d41a9c31f0c0e 0x324401806702de))))) (q (q (q (q (w 0x5c02687fd07de 0x10ba00bc0c90bfe 0x24142f64067865a 0x5be35587288193) (w 0x210213ac5331769 0xe0c28183ef8a3a 0x104e1e183c1065a 0x105e22083bb092d)) (q (w 0x1bf2272c0b10081 0x142e39785e706ba 0x1c7c08d83f7082d 0x203220bc1570302) (w 0x1b4c5db45af87b2 0xcb41a585331236 0x1fec27485330a26 0x55c5d387570b5e))) (q (q (w 0x12ac3ce84170ffe 0x182402687fd0932 0x204c00b849f1002 0xeec0c246c99006) (w 0x1b761ed80f3092e 0xbc38f8a4b03a1 0x13a40ab851b0786 0x10aa36fc6090ff6)) (q (w 0x1b7c196842f0dba 0x20442dd850b0d96 0x1fe440284fd0d92 0x2e9c3ab85af0b06) (w 0x1e7420b87ff02ae 0x1343fe84990956 0x129c254880f1002 0x200c4098017093e)))) (q (q (q (w 0x1b760f6854e8d93 0xcec1de863d06e2 0x3bc548433b865a 0x10bc575801f03b2) (w 0x2f419d85090a06 0x1aac38f86730dfe 0x1be41ea84130d66 0x2adc3a486d3146e)) (q (w 0x1b2440484db1236 0x202c3de87f9100a 0x2e9c3ab85af0b06 0x1e7420b87ff02ae) (w 0x1343fe84990956 0x12a440788010c12 0x204c00b849f094e 0xf9c0bf40ef9006))) (q (q (w 0x1ffc077844d0ef2 0x1343fe8499082e 0x1e7424f880102ae 0x200c00b88130956) (w 0x204c24f88010c0e 0xf0a077c803002e 0x2b4c3fe433b8122 0xff21f3c80d009a)) (q (w 0xb455584178816 0xdd41e1805f1356 0xf9a1bac3471216 0x1343fe87ff068e) (w 0x34457443e79006 0xbc192817503a2 0xf0c0568375074e 0x1fec274851b1216))))))) (q (q (q (q (q (q (w 0x9d45bb8ad7068e 0x1fec1f3860109d2 0x12843ce80ef0932 0x1ff440180171002) (w 0x2aaa056c7ff009a 0xdd4068c0db01a6 0x1343fe87ff015a 0x9d630080ee815b)) (q (w 0x161c28280230a05 0x2f3423e8549172e 0x202430684db038a 0x27bc51b891b0dc2) (w 0x1ca43a486f9156e 0x201440683d30d56 0x200c24e849b0ff2 0x9d440541c5802e))) (q (q (w 0x18f20e2c0ef038a 0x140c38983e90046 0x15b42bf81ed0a0a 0x153c2c682010a3a) (w 0x1fcc1b885770a92 0x18343de87f9077a 0x136c2c18801093a 0x54c06f43759016)) (q (w 0x3a42dc8251153a 0x1c7c2cf85a507e6 0xcac1b8847d0782 0x16342ac85770a92) (w 0xcb41a085030a3a 0x28dc4f786f906ea 0x246c55b87490dc2 0x714300880b09b6)))) (q (q (q (w 0x201c3fd80ad1012 0x12843ce87ff101e 0x126407788031002 0x2b602687fd002e) (w 0x2b400b84d11005 0x26043368598815b 0x201440683d30e9a 0xcea06fc04d0ff2)) (q (w 0x2e340e841c5865a 0x164c2c68217160e 0x14cc28985150696 0x1b64586817486eb) (w 0x16e42ed850b050e 0xdc41d38ad70c46 0x1fcc1de83250aee 0x13f440087f9100a))) (q (q (w 0x2b72143c8110b06 0xe9e5d4848b06e2 0x5d21f3cad70c45 0x25c0a9807501d2) (w 0xe409740e98e3e 0x384076877901f6 0x1140ba814f0c7a 0xe4c03180590916)) (q (w 0xcac07483c106e2 0xf9c2bc85770c42 0xe9c3ab83d50d66 0x198436d850b0b72) (w 0x10ac36a86cd0d96 0x201c143832d0686 0x12643de87f9100a 0x20442c184a10f3a))))) (q (q (q (q (w 0x126c27e80df06ea 0x9d42748017093a 0x203c40083e30ff6 0x1ff440180ef015a) (w 0xdf431e4039809a 0xccc06086b3172e 0x10b421585a50042 0x1b4c3708a3713de)) (q (w 0x202426d891b156e 0x201413a880b0072 0x126c24e87bd0ff2 0x2b41f18803002e) (w 0x200c2688801101e 0xe60778603002e 0x2f32026c343170d 0x17fc01c405982de))) (q (q (w 0x200c00b84d301de 0xe61f1842c802f 0x10aa056c15302f9 0x192c4eb40c187c6) (w 0x38634f82d681bf 0xbfa074c2510545 0x3b62c685f5024a 0x15e43108b2505fd)) (q (w 0x17ea076c0ed01df 0x17542fc41258baa 0x4be1248b25160e 0x20420bac64905ad) (w 0x18ac409862f01da 0x2c1a076c631101a 0x16441248b25024a 0x203440980ed01de)))) (q (q (q (w 0x18bc318862b1022 0x144a00bc803002e 0x18ec39440ed8a66 0x9d62f7858c81df) (w 0x182a143c28105fd 0x8cc17e43758aae 0xf9e1b4853e874f 0x17e41f4c4150bb9)) (q (w 0x142e14285f887e7 0xa8c153811904cd 0x17142e185628aff 0x19860a684868b5f) (w 0x2062339c219016d 0xf643ac469f879a 0x1b2e1e588188d93 0x20a2366c15312c9))) (q (q (w 0xf2c40f46df87b2 0xf343ac46e99052 0x1bf604886c88dd7 0x1fdc49d808f0dd5) (w 0x1bf637e86ca8e27 0x25c422e81110ef5 0x90c117471b905a 0x1cf617286188e3b)) (q (w 0x1cfe294852b0ac5 0x20a2366c1550d99 0x1d0640f86c98d92 0x25923a6c0c50d05) (w 0x1d5e4118011001a 0x1ef6017822903a1 0x24fa3dfc2450455 0x1c3ab47c58942)))))) (q (q (q (q (q (w 0x1fbe20583fa8eaf 0x8c23fcc1d50461 0xf0a106c22f041a 0x102c54b47fb813e) (w 0x11d41908476900b 0x5be0b7827088eb 0x2592138c8230ead 0xb1417f4477921e)) (q (w 0x2572403c2e90eaf 0xba417f4809848e 0xbb417482709017 0x2ec1b68aa8901b) (w 0x204e048881886db 0x11da423c14d1375 0xb14138447781a6 0x23e616d82d691c7))) (q (q (w 0xb944dd8a15148d 0x24d612c85a0924f 0x14f2120c2410b21 0x19fc111493b8bea) (w 0x1d8c1e7895892bf 0x264a4acc21d011e 0x25451d89938236 0x874267809f13ca)) (q (w 0x46c52b44cf8136 0x275e304820c932b 0x26540af8a3b149a 0x124c2678a1d13ca) (w 0xb945044a2b93ca 0x226c25a84b30f56 0x602259c9e5107a 0x2942515c4cf1456)))) (q (q (q (w 0x10fa526c945071a 0x4844a24a51882e 0x297e06a819e94af 0x832526ca4d1455) (w 0xd40198a6f143e 0x60250fc0030242 0x28ac50f8a4d01a6 0x12545374a4d899e)) (q (w 0x25144ebc9d7006e 0x29340c2815f02ba 0x582526ca2b099e 0x1841064a8d921e) (w 0x133c0c14a978462 0x2aa62b08614953b 0x18453783470ff1 0x2514559c18100c6))) (q (q (w 0x2a7450f81230236 0x133c5158a4d123e 0x4840af8a3a899f 0x27944ca81830302) (w 0xd8c1a84995943a 0x1d8a50fc441087a 0x7fc4f44a4d879e 0x27e629989f89593)) (q (w 0x27940af815d1475 0xe461c884969597 0x28aa569c1cd054d 0x66c1184ad7926e) (w 0xc445374add833a 0x275c56e4a6f861e 0x2b5c0af8a6f02ba 0x271a4ebca2b013e))))) (q (q (q (q (w 0x2acc3ea4ad7813e 0x2b5c54e81230236 0x28ac04f84c710e6 0x133e26784c513ae) (w 0x1f52236c09708d9 0x25424ebc1210236 0x275c0c1817f01a2 0x247c4f2834708da)) (q (w 0x2a760e8851a9457 0x5fc4a8809d14e1 0x279426781230306 0x2ace5158a71923e) (w 0x96426c85b71125 0x250437c82d50a12 0x4433b8679050a 0x8cc12482db044a))) (q (q (w 0x245c0e0830305fe 0x177a48bc7611002 0x16dc20a82810be6 0x96426c88930bfe) (w 0x24f437c82930a12 0x24ec2c945f38556 0x17cc33c82250466 0xd0448b83d91122)) (q (w 0x36c220843d065a 0x1d840bf814701b2 0x25c4a8809113ae 0x247c4f2896100ee) (w 0x133c40081c1110e 0x2acc40e8a2b1482 0x17ce47c83008683 0xd040c1854313ad)))) (q (q (q (w 0x25121a0c91f13ca 0x48408d89550a86 0x13144f283b1123e 0x237c4df45438682) (w 0x240411285070466 0x2006267880312a6 0xb5c47cc1eb113d 0xbfc45182db0c0a)) (q (w 0xa5c14c82ab04b2 0xcb4400868d0d3a 0x2440a380db0882 0x60c0bf807712a2) (w 0x70448f89e50a86 0x133c1a084c51006 0x228c302889e8a87 0xb5c12c81eb122f))) (q (q (w 0x24ee267880305aa 0x17fc14982591145 0xb9417f88a70556 0x1a3434e893b05b6) (w 0x1eac220832d1002 0x2440a3815301b6 0x60c0bf807712a2 0x27940e0854301e6)) (q (w 0xd042628803123e 0x3440bf4543899e 0x4840c148018236 0x20044a889451277) (w 0x247c4f2834708da 0x29c4400c341098a 0x247c2a1881e923f 0xd0426288011482)))))))) (q (q (q (q (q (q (q (w 0x150e0af89fe8683 0xec452589ed0301 0x150c04e8b3e9003 0x23e2400c3411002) (w 0x288c16a48f98c12 0xb4c2598496923f 0x2a744a08439068a 0x296c111889d0cee)) (q (w 0x48407984cf1006 0x12ce50e8123140e 0xc0c16d82ab131d 0x13a425982330602) (w 0x281412c860911f2 0x281c51d805f0c0e 0x3cc09181210236 0x200c41e834102fe))) (q (q (w 0x265403b8a1d099e 0x1a6634c82228967 0x5e401884930881 0x265425984939596) (w 0xd02259c341143a 0xefc25949518c12 0xd040c08543006a 0xd040c084950306)) (q (w 0x70426d842692c3 0x88c5678294884f 0x1a7434d8953127a 0x1eac4c7c2e505a6) (w 0xeec1a18497096a 0x964213889d153a 0x181c47c88a309d2 0x20f444d8603114e)))) (q (q (q (w 0x200440f84cf1006 0x3cc03b8951113e 0x5fc08d887501ae 0x25c4a283410a86) (w 0x109e2598961013a 0x704506868b0531 0x1e0c08d87768967 0x48c52589569003)) (q (w 0xd1c28d417982f2 0x25460af818091f3 0x264430182e51285 0x18d40a386b504b2) (w 0x2b3449c49618302 0x60c0af815d092a 0x263c3d349918302 0xeec1a18497096a))) (q (q (w 0x964259887b153a 0x5fc40d80f301ae 0x2744ab815d1496 0x13a40f5899100ee) (w 0x1ffc43e8881110a 0x133c50e8879106a 0x181c3048427098e 0x2a7241ac3410c06)) (q (w 0x12cc3568879868e 0x3cc0bc87c304b2 0x1abc0d08077099e 0x182437281eb0c0e) (w 0x264c04e80970e3e 0x2d4a4abc341106a 0x6b43e1869905ee 0x26240a381570356))))) (q (q (q (q (w 0x7ac4ab817f1316 0x25c04e86e50d5e 0x180c30386090e3e 0x1dc1a088351326) (w 0x20d424983408d33 0x263c3d244938d32 0x10e41a28497096a 0x9642598a43153a)) (q (w 0x5e43e687c300be 0x124c0bf80f3005a 0x281450484e903d6 0x219425b87fd1512) (w 0x132426780770d32 0x180c3038609084e 0x5e61a088351326 0x25841a2c1c10d59))) (q (q (w 0xf144b286af068e 0x3cc09181211356 0x6040c1815f092a 0x20d44c98179132a) (w 0x5e626783410c0e 0x27a21a0c1d316f9 0x249a213c1c30376 0x9642d144938956)) (q (w 0x12ce4d988ba892b 0x7f618381fd0679 0x88225bc9ef0b45 0x96414944c98cfe) (w 0x13dc5da88aa899f 0x13b44f4469989ea 0x1634459471f861a 0xda41b2843e8f87)))) (q (q (q (w 0x20d603e82248ffb 0x255e1a0802f16f9 0x258601780310a35 0x25561ec83cf12a9) (w 0x251400a83d90d61 0x47c08c8938931f 0xc00581269323 0x26464c88184932b)) (q (w 0x88416981b701d1 0x297a074c67f0c92 0x26ae15382a3023e 0x14524dfc1c11139) (w 0xb7c16949e58a66 0x4343ea49ed84a6 0x1dc0c149ff820e 0x281e04e8744940b))) (q (q (w 0x282608c8a630549 0x1852506c3651349 0xd8c4d24a1d8ab6 0x288e04b8386934b) (w 0x1682515c1550301 0x14e42c64a3b89b6 0x290e28d8afe9483 0x296e1ec83cb0eb9)) (q (w 0x89a538ca4d10c1 0x7044b4467b8cf6 0x26fe4df881e92d3 0x219252dca5b1499) (w 0x273c00b4a898796 0x1ba63748818939f 0x2ace44e83cb1185 0x12ac26b4acb90ce)))))) (q (q (q (q (q (w 0x28f651e8624959b 0x1aba56bc2430ed9 0x2b8645b800d000e 0x1ce2572c23f000d) (w 0x83c0fc4ae7847e 0x6741154ae98456 0x66c0da800d000e 0x2bb60da800d000e)) (q (w 0x2bbe086809b0305 0x1ac2579c15d1309 0x2cca580c7cd0796 0x2c0e116822b00b6) (w 0x2bb249fc3e3127d 0x10341fe4aed8022 0x44c154440d891a 0x8442c841138396))) (q (q (w 0x2c16087817e891b 0x9021a7c3a1069d 0xf3451042418af2 0x1ed41ec87529443) (w 0x127c25087ba9613 0x2c4e1fa8160961b 0x1de258ac1230305 0x22423cec79d0312)) (q (w 0x1dca58bc85f0796 0x1e12590c7b908ba 0x14f2592c89508ba 0x83c18047fd8ffa) (w 0x8fc593c22b047e 0x2cb62b7858e9653 0x8b4115809b03a9 0x18fc37b84de9663)))) (q (q (q (w 0x2cee1e5876a9667 0x262259fc3d91195 0xb1c0034b418246 0x2140458988968f) (w 0xf343b44b598246 0x1ea4255889696bb 0xf3442f4b5f961a 0x1dc42dd876c96cf)) (q (w 0x1b3e367803896db 0x1d425b7c4db1049 0xdcc5514b7787b2 0xf343c04b8386f2) (w 0x5c41d58074970f 0x293445043ab82da 0x1d7a5ccc861172f 0x22825cec85d079a))) (q (q (w 0x2cec3ae4bab879a 0x2e64510ca211677 0x26d65af89b4975f 0x8ba5d8c3cd10d1) (w 0x14ea5d9c02d0066 0x2ede2fc85fb06d2 0x1054190853b0bf9 0x162229dcbb70bba)) (q (w 0x14cc2c745dd8a3e 0x2eee1bb84889773 0x152a1f3c5f507cd 0x18bc46e45f583d6) (w 0x188a4cec99d114e 0xa8a17acb6b05ea 0x240c3a54bbd8582 0x534587490389b6))))) (q (q (q (q (w 0x2efe1148302961f 0x2f063bb84510d8d 0x26aa5e1c21b0b21 0x112c2594bc78336) (w 0x11443c34bc99136 0x11344524bcb8896 0x1e0a5e6cbcb0f2a 0x29925e7c87508ba)) (q (w 0x57c0cd4a658232 0x2f3c4414bd182ba 0x9ec1514bcd979a 0x2f564c4893897a7) (w 0x2f5e44f844d0f1d 0x2f663c9844d1145 0xbf25edc3cb0f21 0x8aa5eec23f05de))) (q (q (w 0x2f0c17b405d80ba 0x17602e822e97bf 0x1b925f0ca0d0785 0x22bc5a3800d0022) (w 0x9241384b47858e 0x9c412386c897c7 0x91c13846c997c6 0x41c086896497cb)) (q (w 0x13a618a84e897cf 0x1032402c4351009 0xafc471440d81b6 0x2f2e5e58bce91c7) (w 0x1ce25e7c10f17cd 0x189c35047398022 0x2f9e3148a468d43 0x2cf201cc4cb0071)))) (q (q (q (w 0x13343e44be9821a 0xc8e1918b8a8f93 0x26425c5c179002d 0x66438f49919246) (w 0xfb618583ec8e3f 0x149a5bfc00516fd 0xc241c0452789e6 0x2e6e2668b9a8703)) (q (w 0x124a493c629124d 0x26cc5db44938c62 0xbd60d882f4976f 0x2a42483c62d120d) (w 0xc7c3ef4a918c4e 0x158e27885628fbf 0x16ba39fc4ef0e7d 0x64c21345af89e2))) (q (q (w 0x1d6e277875a884f 0x186a39cc1b50e71 0x132c06044c7898e 0x119e23389f28183) (w 0xe4a097c245025d 0x2d5a031c063091e 0x54c1d5448f805a 0x39e00582e901ce)) (q (w 0x24fa1d5c077141d 0x1412265c4a1029a 0xc585461b89b6 0x86c5768b06927f) (w 0x27ce2c9859109ee 0xaec507c2eb05f9 0x21c41e687709617 0x1d4c1e687a496af))))))) (q (q (q (q (q (q (w 0x17410881f897d7 0xaec17e4bed8456 0x277e18f89de97df 0x13825f8c119151d) (w 0x15541164bf38dee 0x2fde1e6876697eb 0x2fe6133800503a5 0x2fee27b84f90b1d)) (q (w 0x10fa5fec2770549 0x2fb42c8435186a2 0x2ffe01682a697db 0xc0a4efc9df0a79) (w 0x54c5254c018582 0x30160e68bb69807 0x34603c1b50335 0x302e60282a69813))) (q (q (w 0x14fa606c0611605 0x21ba1d0c5150742 0x2fc4008453f879a 0x232428f88dc981f) (w 0x304e04781829823 0x17e25bacb750a5d 0x72c0cd4c158a66 0x47c56e4c179356)) (q (w 0x9ec1524c198232 0x147c46c4c1b8bf2 0x4456e4c1d918a 0x6d4572800d183f) (w 0x443564c21847e 0x2b9611f8ae5001a 0x1b1a611c8ab0576 0x3096003800d0022)))) (q (q (q (w 0xaec1608c279176 0xd3c28d4c29847e 0x25dc08c8114869f 0x29bc04f8c171832) (w 0x22042dd8884822b 0x30661bb854e982f 0x30ae2c683ad1081 0x1642616c2bb05fd)) (q (w 0x103c21e4c2f8af2 0x8bc49283c2881f 0x167e1f1859e9863 0x22fa1ebc3d70ac5) (w 0x158e45d88b70b76 0x1b1c4a185bb15c1 0x158c003800d0022 0x3400881a0917f))) (q (q (w 0x66a619c4f5000e 0x6d40068c358022 0x1ee42528894986f 0x30ee2dd882c9873) (w 0x17a2536ca6d1729 0xd8c5274b958a3e 0x293e21e84411316 0x2ffa61ec4510071)) (q (w 0x72c1184bff805e 0x277e4ef8592987f 0xa8a08ec11d0549 0x2aec3504c41839a) (w 0xfcc5cf4c438c4e 0x17e41f485fc87e7 0x311612c829487d3 0x311e48d86c10771))))) (q (q (q (q (w 0x200620f81211001 0x1dda618c09f1861 0x1c3c5800d0022 0x1c3724c498f16) (w 0x312e4578011001a 0x313600880070339 0x4400680070f99 0x70440c4c4f90ca)) (q (w 0x97c1514c5190ce 0x31561e0886898a7 0x88262bc53316c9 0x2482517c5a1145e) (w 0x14745d64c598cfe 0x240439085050b42 0x1a7434d84db0382 0x7ac62b82d30d5a))) (q (q (w 0x2eb612c8289043a 0x312c5d687bf160d 0x2b840ce82db0c02 0x1c0cd8c330bfe) (w 0x17842598011001a 0xbfc17582ef036a 0x1efc15182708f7f 0x1ce400880070336)) (q (w 0x6d42f084b3001a 0x1efe17f82eb05de 0x2eb627b84f90b19 0xa4a2e6c5cd0bf1) (w 0x28e60e085f51472 0x156415589f304b2 0x136c2c582c104e2 0x1c35785330d5a)))) (q (q (q (w 0x13e42ff800d0022 0xb1c2b785791896 0x162c18049f38f7e 0x8aa4f9c9f30b17) (w 0x6740cd8b07025e 0x440da800d000e 0x1efc16384f90af2 0x136c51c412f93e6)) (q (w 0x2d943568a3984b2 0x1abc4f9812f043a 0x440038c4b0bfe 0x15e41388c33001a) (w 0xaac27c85590ade 0x4be3df82c1058e 0x14c41cd84051669 0x16942d0835903ba))) (q (q (w 0x88428285090a9e 0x254c26d81eb1472 0x27bc34687071202 0x70412c82930d12) (w 0xe6c3008b468737 0x1ab4298c5ff15c2 0x17842c186a5060a 0xb1c16082710556)) (q (w 0x160c29843058f7e 0xb0413882ab0bc2 0x20fc45587bf058e 0xb1c182800709d6) (w 0x14c445543058f7e 0xc1400684eb107e 0x9c415585e10b06 0xc163df82c70582)))))) (q (q (q (q (q (w 0x22dc300839b1895 0x13ac41f88ab0bfe 0x17842c183050022 0xb0416382710556) (w 0xb0410e8c570f7e 0xc163df82c71866 0x914298cbfb15d9 0x1efc1638305160e)) (q (w 0x15be0ea805c860b 0x1a260db81e30455 0x10f23dfc1eb104d 0x16b418249f381e6) (w 0xe6c463412f825e 0x309415d8b65105a 0x236442a88cf1172 0xc1615584e90b06))) (q (q (w 0x28e42fa89a11085 0x2a4a2d6c4db02f2 0x2a4a583c62f08ba 0x5e444e88ed135a) (w 0x228c5838792966b 0x2c1c3c74c2582f2 0x2cd461285ad113e 0x16b43564b3582f2)) (q (w 0x440038c4b15c2 0x2d9459a82c5001a 0x5c18282ab09d2 0x2c1c4a24b3582f2) (w 0x31240068011000e 0xc1459a82bf0576 0x1f52583c179002e 0x2cd635a89450942)))) (q (q (q (w 0x30960068011000e 0x1edc3d985ad0f61 0x207262dc4a10b5b 0x223c449888d1472) (w 0x207c51c889c98bb 0x317462d889f1146 0x13a461282bb16ca 0x30960bc80170556)) (q (w 0x3400880071289 0x61c3c382c518b7 0x5262ec7630f56 0x1c62fc6b50316) (w 0x1d42630c00d0022 0x16b4631c18b0312 0x318416282bb16ca 0x13a46128b0718ba))) (q (q (w 0x16b60bc80170556 0x5dc0b8805700e9 0x17d4317884282e3 0x145435684db128a) (w 0x312c0da8ae10336 0x9fc0068011000e 0x5c18285ad02e2 0x13a4126824502f2)) (q (w 0x15dc2c9855909f2 0x1804097858d0af2 0x163a0b8c5ff0c06 0x52182c2f90c42) (w 0x226c62d45ad801a 0x4400386ac9087 0x30964558b07801a 0x704110868b099d))))) (q (q (q (q (w 0x207c44f889d03d6 0x187c2c6468b9146 0x16320b8c30502e2 0x5c60b882ff0c42) (w 0x2b82182c2eb05fd 0x94456a46218022 0x1326264862498b7 0x317641681c1118d)) (q (w 0x1aa2632c0c70b49 0x18a43a54c67873a 0x8840248ac898d3 0x10544944049844a) (w 0x31ae016817e9593 0x2fc636c2570531 0x12561f1849498df 0x1a442f484ff099d))) (q (q (w 0x31c632586250e5e 0x9742e386850e55 0x17040d4425d84da 0x13ec27b85f68b8f) (w 0x1a160e088c08bef 0x31ce1128921104e 0xc0263ac55b0be9 0x91c1804c778486)) (q (w 0x386070848898f3 0x17a263dc1b70741 0x129c3554905920a 0x6040aa893898fb) (w 0x12a425386b298ff 0x12a62548c7c9903 0x31f62dd85c51665 0x884111801b0391)))) (q (w 0xf44100856a8393 0xab431f456b8b12 0x179430a4c83855e 0x54c4c245e58b12) (w 0x18e433881c8990b 0xce3 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,125356406571143),(6,125356406571147),(8,125356406571155),(10,657604719695413264),(11,11677712430),(21,13355909257),(28,12618090910408166268950),(36,3367548648892260790728930442054176270729756678),(38,1121523315976560841),(41,129660024460957366941220875),(44,503638508511097500995821946896978467684418),(46,96768768655499),(49,1053963822531436699),(51,12618469214426132832278),(86,86321730314382),(96,12618090910408166268998),(100,4722911475605470642232),(104,1040449725315375251),(111,38690090848697360352739384),(112,28413151371721600210911258),(115,815246101091344528),(116,130873009199294453656182826),(118,1121528813870399686),(119,13761568335255637671942),(133,136354006221005),(137,824256600088977543),(138,932346290217803914),(142,968375087236792467),(146,1139547609419415733),(151,16980582641),(183,4192714342501109059612010883309064809450373186),(184,16980517096),(186,238048294289434),(188,95),(200,80273610948643),(205,873790146729820294),(206,873792345753075846),(207,873796743799586950),(208,124804368777350),(212,14905419600110310195234),(213,873793445264703622),(214,873797843311214726),(218,13087703212),(226,13892722759),(227,499769),(228,747804643539490373091471999016),(232,100067236438150),(233,126455515504774),(234,126456052375686),(247,792729753295634571),(251,95669055742090),(252,128654404575370),(254,247614002861602096447494873094),(261,128452353101016640017219596),(262,1053938531213361290),(288,139104395583661),(302,36272091640008663909163026),(306,100067639189650),(307,133052988022930),(312,100067639132214),(314,1121531013564825817),(323,16443211957),(353,13208413748962376736809),(378,76473561164692741804105885),(386,16980050101),(393,129206845071506),(395,14794739153262386675778),(401,9298280542513911234761),(413,13893157009),(414,12027664488512367419398),(415,12027736546106405347334),(416,73148498413213370851410054),(418,69518621698681120282239015),(423,8523413693231168536710),(424,69521204589668203077222534),(425,1135040712935071945),(435,136905372786864),(438,1049435480402305164),(439,8892371093803075444872),(442,76171255922827084934234282),(447,12175256455500821782538),(448,262473514573395310948597170186),(451,13624262795),(456,579422437386256546727319519370),(457,1053962173263995018),(460,1630361895557636173),(461,19940752691209069401735408180477222959),(464,1117024664487215270),(467,12617973809),(468,9298244509318241878237),(469,10334953487),(491,2535581007851665233704727221649425),(499,131957033476281),(500,9298280542513306992820),(501,12470404365078758055954),(502,282280555275775397087943393298),(503,1135039612953657449),(505,76171514204269010885206196),(509,981902380739747986),(510,1089990970819895442),(511,1089990970954113170),(512,1135039612953886923),(518,133055739748507),(519,1103500670391722134),(520,1040450275608019079),(521,7261726632733512537841696343122018),(523,1089990971155439762),(531,2089335797133173826439968242941962),(561,9187505488733838868674),(563,9187568539678377894089),(566,13893157003),(567,9187505488733100589209),(570,136354006220952),(571,7637771786870221488182),(582,132502963724459),(583,118211594018951),(585,37783101309056309665177626),(586,13651113095329869389879),(596,122408351372412926619615298),(600,2515266406971510306941989988876316),(601,15369437304),(602,8412710713539151020189),(603,1878064824006098994),(608,138553297944732),(609,13892763787),(611,12618009843415447429145),(612,4722789847626051567654),(613,316947410253449497213042688029),(615,1396179110161997862),(622,194620672491619),(623,194621209362531),(624,194621209395299),(626,900817241850847366),(627,16242229475),(628,16242262243),(645,1121523863249158325),(658,16711647415),(659,297140974714950986839901093940),(662,7627077366491404415415201427030088),(663,13282196222757367775272),(664,1085466478055383212),(666,1135039612953878729),(669,623997044361407791260415492276),(670,136355080093896),(671,1117005965339402257),(673,120406926213216),(689,1135043461781430389),(690,131953744789648),(692,517250467903347459517702984790224400875586),(693,61151870920151990288516444850930188331),(694,13429788193594314162220),(695,8486322025807343607942),(702,1080994218401956012),(703,1089972277175812262),(704,1135039063399170220),(709,132507057856700),(716,6937391252185562137352696987500616),(718,7708172398800220013494627191185437),(719,13651113095330339184727),(726,68915413320599808318160912),(727,2535600817311215543840439949131810),(739,1000293334991506301463919132706),(740,127006881923177),(741,13724936103172250435636),(742,1139547611231748280),(747,1121515068766748853),(748,1135043461982863540),(749,1117027414004367540),(750,111225898316026438285582384),(751,1135043461982617780),(753,12618523288958145331287),(754,63145794043468081231188187460934246448),(761,172635137064986),(762,1630362445917470767),(763,16711983320),(775,1247046469598402444111371694857565554346160134192789567782743683227720),(781,13208386729564038815782),(784,1089996466230231154),(786,28992077918),(793,14351864145614343323654),(794,14698127502),(795,14499438098204019736582),(796,14315123789751604543522),(797,14942159955973048975366),(798,15089733908562725388294),(799,15089887040847405711394),(800,1612416766616289350),(801,3187019),(802,3481969),(803,1544765462205054998),(804,3547451),(805,27717009502),(806,14499591230488700059682),(807,3350797),(809,3350799),(810,16174678189),(812,3186967),(814,3318039),(816,12765570287955625000989),(818,14647165183078376472610),(819,14794739135668052885538),(820,14499591248083033849922),(821,3187043),(822,3187015),(823,11745312907),(824,411078048925814595148352666896638757109794),(825,851277098207289486),(826,16980050077),(829,4722789847075960176654),(831,3547439),(833,282280554095039643588122443794),(834,8634112112688173015079),(835,3088695),(836,96768767647783),(837,599233709660893490676788232239),(840,3547447),(843,1974445),(844,125908511481958),(847,927841585306451985),(848,14020088512500852293692),(850,80273610948709),(851,3318099),(852,2028448957264014187361744988487686),(853,14942313105852063088706),(854,1035908187906162790),(855,1089951383434608754),(856,1080944184179867760),(857,15052993570294320398402),(858,702641815480746012),(860,9150283194377475915866),(862,269902967976462551764787347462),(863,3481935),(864,3514703),(865,3187027),(867,1116972981198831736),(868,819754100106993718),(869,927841586380546102),(870,819741454247182390),(871,21269980649851854681295169527417667606),(873,3514711),(876,3383643),(877,3416411),(878,1630361895557480459),(879,1080963972637048849),(880,3514715),(881,916177787583101432530488442964),(882,1053922586415644778),(884,131955221250102),(885,819734303528837174),(886,3514721),(887,563003285842886688),(888,977398781045178520),(889,125903880405126),(892,3449191),(893,24093130846),(894,819733754846912566),(897,129206508961931),(898,2973999),(899,3481963),(903,16174776465),(905,819733753772818478),(906,15705358563),(908,3088753),(909,9150404798711757217846),(910,96218408689806),(911,29922832695026112912244742),(912,3449203),(918,1414199008578387997),(920,1094493471136735379),(921,118761685901447),(922,1040449725315760270),(923,101716839293074),(924,125356406628524),(926,14020102025498287898653),(927,2535600816102142132265419658395682),(928,131953610326070),(929,4722911482202540408888),(930,127007485706375),(931,623997044324487280414646960322),(932,28186771550),(933,28455207006),(934,282280554095039643588122443803),(935,23287824478),(938,222108463186019),(939,12617949337),(941,2454431560583041301546289728946210),(955,684627416971264024),(959,1507377),(973,16443179189),(974,6420169582762187407393),(990,100067437764751),(991,1053942371987087403),(993,129757943210096),(994,316941969865886788396133883930),(995,963870386151424146),(996,103367400792108542938767439),(998,927821796849270862),(1000,117659825176662),(1002,981864992377716826),(1004,98964368785454),(1006,8006855317920656318642),(1007,8486488679886425268418),(1009,76473708761179824573751496),(1011,1163291),(1013,221199),(1015,981904030141407378),(1017,1053962173465329862),(1018,138550546104444),(1020,8486322025257252274310),(1021,13893157039),(1022,1117020816129319062),(1024,968357492902936600),(1026,119861331779735),(1027,12147990681),(1028,11611119761),(1029,12349513885),(1030,103916063924278),(1033,819734856371650614),(1050,11142189231282564939793),(1052,38690238436155800907563037),(1056,1135039612953886924),(1057,12081004640),(1059,11585118287072999104541),(1063,13355827335),(1065,16617114724944771795730637837180223498),(1067,120956816359563),(1084,69823804979453883109982342),(1119,9298276038910189863029),(1135,783705507583754289),(1136,196819561537571),(1137,101716369547318),(1138,16174776493),(1139,2941231),(1140,113813010866315),(1141,1117019159009239136),(1142,1117019161626460249),(1143,1117024659184681049),(1144,3449209),(1145,8412692696941886718105),(1146,1094493471136465043),(1147,13872496542763753201752),(1148,1040455773166624934),(1149,23690477662),(1150,1080990364070625377),(1151,2028448957264014187371642338213922),(1152,3481959),(1153,38689869460746878073749542),(1154,4722911482203211546680),(1155,4464634545523806421080),(1156,8671005660219421860034),(1157,127008023109834),(1158,1053921485226066017),(1159,13892804747),(1160,11142297321521979711530),(1161,1116971880479072353),(1162,136355549151352),(1163,7651278944),(1164,8855419025868775497821),(1165,28723642462),(1166,13892788359),(1167,2213861520664204460058),(1168,1360145914559586318),(1169,118209782169742),(1170,136355079839911),(1171,37783101309053560886108186),(1172,1135043461982617785),(1173,1711436585998581813),(1174,13577348635934796931113),(1175,101717040849042),(1176,14429659278),(1177,14429667481),(1178,1666395641519816759),(1179,13892968602),(1180,963850593868234838),(1181,14429569159),(1182,3449143),(1183,119857237680263),(1184,3416379),(1185,1134987379708313724),(1186,80273610948704),(1187,1135011022027235484),(1188,138550814605468),(1189,10884029409635961733186),(1190,981863339888590894),(1191,119861130412127),(1192,14698004619),(1193,3481903),(1194,657604169670991889),(1195,73148498413213370851410063),(1196,96216864923744),(1197,1396217593001721878),(1198,11812577437),(1199,1950085030084952078),(1200,127008760782983),(1201,3449175),(1202,819735405792378934),(1203,55919313100224310939861132),(1204,38689426680315922522431502),(1205,100615582810248),(1206,12617900205),(1207,16979976365),(1208,1117010367546597430),(1209,3416445),(1210,1121530462063755417),(1211,113811198787734),(1212,13892796555),(1213,8523422686684984516783),(1214,1135006074023149614),(1215,113811266068650),(1216,14315123807345938333762),(1217,16980517037),(1218,10336018579),(1219,1139547611231617208),(1220,7932924192900087103622),(1221,14430003350),(1222,132503769120943),(1223,1080944184582553734),(1224,824243403734728790),(1225,14698602643),(1226,963870386017198219),(1227,2842967),(1228,127008023109774),(1229,1896072624640409638),(1230,16913465473),(1231,16644964481),(1232,136351656714294),(1233,8486484121853924925523),(1234,1035947225669755014),(1235,15503745190),(1236,13208413754460270542886),(1237,873799495061913738),(1238,136354877939814),(1239,118211795427475),(1240,16443138194),(1241,16711983288),(1242,138553096110173),(1243,16174678121),(1244,113647919167122581708537912),(1245,11585118287070046167066),(1246,1116994424628682904),(1247,1035927976296177703),(1248,3039547),(1249,16174678125),(1250,132506721296433),(1251,118211392684167),(1252,981863891188064346),(1253,1080983767000817754),(1254,1695939),(1255,93698170950993854387904562),(1256,8486484158686758821927),(1257,10537320595),(1258,1135011022362738844),(1259,981902926401323098),(1260,1080981567977562198),(1261,1026924630433308811),(1262,1062967171615686742),(1263,623996742093045890855978008748),(1264,113809588076679),(1265,1400645325454360590),(1266,1121528813870399654),(1267,12215279762),(1268,2028404384168011861222355525255174),(1269,13872496542762679066649),(1270,1414199006162493482),(1271,3416435),(1272,1360145914492403726),(1273,118761685925911),(1274,55617118538808251510825103),(1275,119306676412550),(1276,136905372786863),(1277,113810661818503),(1278,13651153631026661179442),(1279,981868841540862042),(1280,1090003058870198289),(1281,1116988373153439787),(1282,1228815),(1283,15503843463),(1284,12349530259),(1285,10403078286),(1286,1049465171377447046),(1287,139100570427568),(1288,13893189767),(1289,13208332681418425950255),(1290,3121467),(1291,13892763783),(1292,129207314800782),(1293,131947838431249),(1294,114852675792886373922201660),(1295,8486470663288824971398),(1296,131955220938849),(1297,13893197963),(1298,1360165705768886314),(1299,1666395090623021111),(1300,1400971),(1301,10537255051),(1302,1117027414004408500),(1303,287236849347309189185243791398),(1304,103915594293390),(1305,1414193508939915290),(1306,1630362445917274159),(1307,3416427),(1308,34760602292582298771972143),(1309,13651113095330943262770),(1310,576512433376870442),(1311,132506990731465),(1312,136905372827849),(1313,8855486618351999434918),(1314,16174743697),(1315,114852675792884724251983932),(1316,11208343687),(1317,12282183827),(1318,79172421288015),(1319,8412710711340798935190),(1320,73148055835491134084399250),(1321,118761685573767),(1322,118211594494102),(1323,968356942811578464),(1324,9150670557827942875336),(1325,113259362263119),(1326,100616455241779),(1327,873796744135131270),(1328,14161199251),(1329,12013715603),(1330,12282282131),(1331,113643749955257344492765209),(1332,1058442130840731787),(1333,1914089222441615402),(1334,1035947225669820618),(1335,13893132463),(1336,113259362263136),(1337,1035928531287302278),(1338,1482928),(1339,131953543463056),(1340,2028404385074964498368057458114566),(1341,1116996073896181912),(1342,10335953035),(1343,136905573728361),(1344,1204366),(1345,1507501),(1346,221207),(1347,981902376980627483),(1348,125907906732129),(1349,977398780709625990),(1350,981898528690495634),(1351,828762948898046099),(1352,4612231017210527285304),(1353,4722803383716721393696),(1354,4722789871818260496410),(1355,1053938531213467790),(1356,563003285842837578),(1357,2028466290842674116885172300431366),(1358,8523413684433464967302),(1359,8929206035155875692742),(1360,13356005721448725102666),(1361,2028466291749516060052333485178886),(1362,16174096433),(1363,129204361674891),(1364,114852675792886373519163437),(1365,1040449725517127830),(1366,12765709902292852490266),(1367,13892763793),(1368,84672462856331),(1369,131956831207503),(1370,123314123386402266375880770),(1371,27918336094),(1372,38690238350587407785787421),(1373,25569525854),(1374,4722929496601989464156),(1375,38690238350587407987572768),(1376,21140340830),(1377,576512432705716250),(1378,4722789852024635015190),(1379,38690090763120168722120729),(1380,1135043461982658745),(1381,131956832059494),(1382,871548477895258300936769241117),(1383,466993),(1384,1950088878576943126),(1385,1040432681274695830),(1386,1035929081647349934),(1387,1089968428347703312),(1388,2515308503280075497729613917339700),(1389,13208413754460270772294),(1390,7158124910807975280774),(1391,70126220951343373106135234),(1392,1089970077414080626),(1393,1121530463808970968),(1394,8486529193589360418918),(1395,68915929865480813361356946),(1396,8633927503594411835530),(1397,7302553858654636807934968194465862),(1398,1026919682899566764),(1399,11745304711),(1400,576512433376870426),(1401,14698094739),(1402,1040450275608510671),(1403,136905372827879),(1404,1228827),(1405,1228939),(1406,136905573990583),(1407,131957033582792),(1408,8855364977177434046561),(1409,7158129430352400441490),(1410,12282183833),(1411,1035953270701785190),(1412,1080949682140356636),(1413,139100503318704),(1414,1134992874514653275),(1415,4722789871818260430877),(1416,133603012305043),(1417,73450176591885711155806346),(1418,14429905038),(1419,1080983771161567322),(1420,1441853),(1421,499761),(1422,4722929496601049923644),(1423,2332724719933924086383570313297926),(1424,9150287705671201398812),(1425,1540153),(1426,9150566928848098377817),(1427,96768768712870),(1428,11745468582),(1429,132506923172013),(1430,1139543212648366256),(1431,12617908281),(1432,1035927981665935530),(1433,282281160255261575416230772770),(1434,8043483057952845250653),(1435,2271899778577775247328590166507564),(1436,14462751814677760114728),(1437,1080977169931051024),(1438,10067517575),(1439,1080992560543703057),(1440,968374534997622918),(1441,1163287),(1442,1507389),(1443,1121524962492252266),(1444,118761685434451),(1445,1085496718383251629),(1446,136903694680181),(1447,3039579),(1448,12617965721),(1449,1540145),(1450,316950433269082898276803076125),(1451,1135020365459718241),(1452,968374534997680271),(1453,136901815623856),(1454,1053921484756230223),(1455,1135026963334570077),(1456,127008760471591),(1457,1261583),(1458,1044962122311057582),(1459,981897974974726161),(1460,118761685926041),(1461,9335079443521531822237),(1462,9298248963432396005392),(1463,8486321992267675230262),(1464,1666456664415027250),(1465,16175169681),(1466,2434149150677748454006948261855266),(1467,684626315781611544),(1468,16175136913),(1469,16174424169),(1470,1089971726278901906),(1471,133056410607751),(1472,136905572950073),(1473,2028466291749516073564784185065478),(1474,75264524651118265860980930),(1475,927825092631789585),(1476,16711549081),(1477,1425454),(1478,1139547610493149365),(1479,4722888963654916227154),(1480,1612416766616059942),(1481,1121529912375042229),(1482,113643749955257346237980728),(1483,131951059796047),(1484,131955220938848),(1485,38689869442725882091987023),(1486,963883579619418198),(1487,136904768684215),(1488,118761685827767),(1489,13097638680886774136866),(1490,129206509478086),(1491,13892796561),(1492,13892722715),(1493,131948912173073),(1494,1974501),(1495,16107815056),(1496,1053955569616691217),(1497,96768768532615),(1498,1044962122311327951),(1499,1121530463741853880),(1500,1121528814205984944),(1501,104576031423286146071388186),(1502,136901480038566),(1503,101166815174799),(1504,74959009283906837427200087),(1505,132503836164269),(1506,14429692051),(1507,7158165463545855164550),(1508,125906430140503),(1509,117657945710681),(1510,136353804386393),(1511,84122774093878),(1512,986394982230483078),(1513,1103483076057931942),(1514,6752183951195412414550),(1515,1053925882802675799),(1516,1089954680358510679),(1517,1080947479962837016),(1518,139100570378413),(1519,9298244484575740166300),(1520,8597218683924583137414),(1521,1085467577835462710),(1522,819754100107386934),(1523,14020088508102268911676),(1524,10268844167),(1525,927827294809759772),(1526,1085496164869333158),(1527,103366375415984),(1528,101167352160403),(1529,224308023345251),(1530,1058457524674879630),(1531,1035907085978312783),(1532,8929260058557778608295),(1533,16175112368),(1534,851281496925184150),(1535,101167351849095),(1536,16711606448),(1537,12282208403),(1538,75264635363083714307678375),(1539,6641602577490366251142),(1540,8412526040113690591366),(1541,75264635363083714307678358),(1542,7158129430351393734795),(1543,1026921882392559763),(1544,9298276032309361516649),(1545,11745280145),(1546,1121530463808970936),(1547,9298249001915302977622),(1548,13355924648408021327914),(1549,9187523484988258820246),(1550,9150675058121249792105),(1551,564559297458000805906732892294),(1552,1026919682966675598),(1553,8486335540454650929254),(1554,126455918198886),(1555,136351522848888),(1556,833266548257185912),(1557,1135039612953886861),(1558,12617965749),(1559,139104395591853),(1560,1117020814585495727),(1561,15235186860),(1562,68915929865476964399267974),(1563,1026919682631065734),(1564,9150566931049000927325),(1565,9150404784419448447030),(1566,103367622207080622914215958),(1567,824254950485901447),(1568,1040432681274720431),(1569,4612231017210527318076),(1570,1396179110161997846),(1571,4722789864670293966862),(1572,98967590469656),(1573,128654941454442),(1574,8412589094906856038538),(1575,113261778665550),(1576,8486430115490425069607),(1577,828762948898177171),(1578,1053953373009428558),(1579,9187564043226314096814),(1580,1950117465745121294),(1581,1035929081647317043),(1582,9150620988537844391975),(1583,47153494062834282639663137),(1584,68915413320605305875996705),(1585,684626314707345437),(1586,13651108582381641228307),(1587,2028471242602572963435951522136070),(1588,233104854622302),(1589,10335936647),(1590,1396146123604934675),(1591,1396146123604975635),(1592,2596448045820012860178166769451063),(1593,91282533493058971835424782),(1594,13356005721448725102639),(1595,12617900177),(1596,12617883793),(1597,1117024664487215143),(1598,2535600817310809674953263623241762),(1599,7895913608963064643670),(1600,123315045737123898500644930),(1601,123617129618052973334986786),(1602,10537345171)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2253970,get4 s2253970 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2253970 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24d64408c171269 0x1412046c08d0e89 0x23c0c046fb8df6 0x32260fa822c990f) (w 0xd3a645c7070a95 0x55453e4c8d92c2 0x32464ec8874991f 0x324e2ad8c8b18d1)) (q (w 0x1fea0bac1750c49 0x325611887f9006e 0x325e07981470309 0x24e2056c1070159) (w 0x326604d809515e6 0x326e0db8b43052d 0x151e30c85470911 0x1f4264ec2450601))) (q (q (w 0x90c4ec4c9f85da 0x327c18049d9848a 0x6dc1154ca1900e 0xc0453a8c9e9947) (w 0xc0c51889d4994b 0x21d2653c3011942 0x8fc3e849d993b2 0x21d2654cca1100e)) (q (w 0xba464f4cab87b2 0xa4c1078ca2993f 0xc0418182ab13aa 0x32ae655875e995b) (w 0x17ea657c64518d1 0x2f7a658c5d1058e 0x2f345494bdf94ea 0x32644a786249967)))) (q (q (q (w 0x329c656809f0d22 0x328444082590c1a 0x32665c488830c4e 0x1b6439d8be713b9) (w 0x21744a783770912 0x86c51884a5013e 0x327c3e887a7150e 0x181c302887310fa)) (q (w 0x2ee464846d985b6 0x28c44de8b31011e 0x329417b820f0436 0xc0c53a86d91932) (w 0x183440d89d90602 0x99406a8a628db3 0xa44fb426584ee 0x9f41418141027a))) (q (q (w 0x21765e687428053 0x1982166c2cd1589 0x10142e5494f8942 0x21760bc885c93bb) (w 0x2bc264cc1511585 0xbbc3e84ca184b2 0x22144ec8a75194f 0x1b664ec83010db2)) (q (w 0xbfa4ecc62d1729 0xbac6534b95858e 0x95c6378af0994f 0x17d2637c6250d22) (w 0xdb42ca4cad89be 0xabc0dc829286db 0x6fc0dc8a788b2b 0x186265ac1e503d2))))) (q (q (q (q (w 0xc0431c82db0ac2 0x127c0a8814f0c66 0x1f3c43b883310e6 0x181443e86070c56) (w 0x6e42f9823310ea 0x88c1138233037e 0x12c53c45f393da 0x21cc0df81b9155a)) (q (w 0x1e9c11986350442 0xb6c17282e30602 0x1dc3f582d905ae 0x1f3c43b88330be6) (w 0x25cc4a0891b0dc2 0x5e4312867f156e 0x21f22f9c8750c56 0x1b643ff81eb0c0a))) (q (q (w 0x1b643ff881b0be6 0x6fc08245f3910a 0xaac32c8221158a 0xc0417f86390466) (w 0x27b416982db05c6 0x189433f8ab71282 0x127c3048872996f 0x7ac167887d1886)) (q (w 0x1f3c43b80c7196e 0x5e431286910b2a 0x31e12c88750c56 0xaac3358c7109b9) (w 0xb6c16f82ff0c72 0x2b0c51981eb03ca 0x168c2ca89eb018e 0x27bc348872f126a)))) (q (q (q (w 0x2adc312864b1282 0x17cc4408c1704b2 0x206c3e788771106 0x18ac0bc86d90ffe) (w 0x1f42063c88510ea 0x32941248c9f172a 0x24d624f8616859f 0xa6251ec1eb1479)) (q (w 0x27a21d5c2250756 0x17041d581bf0372 0x254c4b986910c2e 0x21fc6348ab70c4a) (w 0x2b0416981e5059e 0x5440a78ca50466 0x20cc4398a87093e 0x96431587cf10ee))) (q (q (w 0x28f443e8609028e 0x21d4315888104b2 0x18ac0bc8af102f2 0xeae440825910ea) (w 0xb1c3e882471955 0xb3c18082ff10fe 0xeac16d82e50f4e 0x1ffc40d80c70be6)) (q (w 0x16ba063c8850db2 0x2fcc16142cf8472 0xb0e12b8a790c7a 0x60c18180f312b5) (w 0x5821d5c0770466 0x21fa2f9c1811502 0x27742d24617965a 0x1cac26e895b8b42)))))) (q (q (q (q (q (w 0x18e431f866b13bb 0x18ec0f48c989503 0x16942de80c307d6 0x1a9c55b89ef0b42) (w 0x54430188728d4f 0x2a1e03b8c9690e7 0xaac560cca705f9 0x89c1198a87052e)) (q (w 0x7045f9c2d70442 0x147428f861698e3 0x8411285070466 0x8cc59646178032) (w 0x147c00e887f044a 0x138428285090a3a 0x185c14b8c830dee 0x31c40f481e50586))) (q (q (w 0x1f3c43b883310fa 0x7ac5f9401d8382 0xab430b89e88587 0xa4c14c81e903ca) (w 0x21dc41982d30b2a 0x72284c1c10f9e 0xb0c43e850904b2 0x250433f86910df2)) (q (w 0x2adc312874918de 0x8cc560401d8382 0xa641558a87044a 0x1682161c259099e) (w 0x1bd40d484dd0b7e 0x185e15586748a13 0x52405f87a7158a 0xb0c0df85090c76)))) (q (q (q (w 0xb4c2ca81e903ca 0x220412c8a33147a 0x27bc33f86910bfe 0x7455b86251282) (w 0x206c3e788771066 0x5e406386d90ffe 0x7643a88830c5e 0x21f2161c2330449)) (q (w 0x220412c8a3d0c02 0x2cb62ff80c69583 0x1ffc0bc881b1582 0x4bc43f86310db2) (w 0x7643a80c7003a 0x2b0610181e50441 0x19fc5618a87044d 0x2c8c2674bf38c4a))) (q (q (w 0x18bc312869118df 0xcf2638c2db1106 0xf2c1e9870d0cda 0xcf631885070ad6) (w 0x12434980f50571 0x6419e85230cce 0xe9c13781c1044a 0xa641558bf303d6)) (q (w 0x1be438b8ac1099e 0x1d24325867f0d22 0x4bc43f86310c4a 0x220412c8c710bc2) (w 0x21dc41981c1165a 0x1b643ff881b0f9e 0x21d40bc80c70c1a 0x412024c01d05b6))))) (q (q (q (q (w 0x17fc44042b993d6 0x21d400e8c71067b 0x15ae063881b02f2 0xb9e351814905cd) (w 0x41431f827313d5 0x197435384dd0dee 0x2fc11182030a12 0x1f3c43b8833150e)) (q (w 0x189433f8ab713de 0x964561874911e2 0x71c16641058c5e 0x9645618541020a) (w 0x9cc15c41058c5e 0x18cc101865b0c72 0x2a1c05f89210002 0x1f3c43b8833188a))) (q (q (w 0x23c431286910cfe 0x21cc0e3862f0e92 0x18bc561810510fa 0x18fa000c88104b2) (w 0x13742d186f70b7e 0x27bc28486a70186 0x2c8c56240bf956e 0x794284863b017e)) (q (w 0x96400081eb03d2 0x6fc0dc85ff1102 0x18bc55b89ef0ad6 0x1f3c43b88331106) (w 0x31c36c87ff1036 0x7416d887502f2 0x96419e40018092 0x1bdc4ee40bf9036)))) (q (q (q (w 0xf6400c8082820b 0x18fc0ed82250796 0x7ac0f481050ca6 0xa4c14c826f17e6) (w 0x27bc3e788771582 0x1894348867f156e 0x2d4c11140198c62 0x19d43d34105950e)) (q (w 0x1f3c43b863f05c2 0x16241ae852e83b7 0x1c7a149c2030412 0x21cc149866705ce) (w 0x76c380872b12b6 0x41416682ab04de 0x206c3e788771586 0x21fc2f082db0c1a))) (q (q (w 0x189433f89ef025e 0x2adc05f864b0e2e 0x9bc0618c44820b 0x168c26e86f70c7a) (w 0x79454082730b42 0x6e408281eb03d2 0x2cb44408019037e 0x18944f78691017e)) (q (w 0x1f3c43b8833156e 0x740bc860d1036 0x1b643ff80490bc2 0x4097887f0c62) (w 0x19c2000c875018e 0x15ec5c2401983d6 0xb4a00ec5910b26 0x2ecc52f404983d6))))))) (q (q (q (q (q (q (w 0x73456982a300ba 0x31e26d8c92817f 0x14ea082cc5b1479 0x16920edcbb704f6) (w 0x7e4115429389b6 0xda457f42b980ba 0xb9e4c385cd059b 0x175457f83690bf5)) (q (w 0x106c2ed433d971a 0x2814490441b82ee 0x28dc2a7452f8cfe 0xa8a2b5c4db156e) (w 0x28d22bdc27704fa 0x4dc05a45cd86ee 0x9dc01482a0826f 0x327c63c87d08053))) (q (q (w 0xbfa150c0010576 0x2b52150c2a1193e 0x194e1608533048a 0xaec3e88ca718f1) (w 0x329c17f465b8002 0x112c29f465b8cb6 0x19761f189fc8a7f 0x199e46e849f1129)) (q (w 0x235a349c04f0701 0x14fc26b46a387b2 0x1a9e1f18a948a7f 0x232a36cc3cb11a5) (w 0x1c3643487018796 0x2ee23e7c3351425 0x1dba3ffc21b0426 0x14fe29f84d70896)))) (q (q (q (w 0x206e5f584ab16ad 0x14cc414453f8a7e 0xf343b64873904a 0x18a4450498790da) (w 0x135c24f8b6693bb 0x28d624f8b1c9427 0x2600481d1134d 0x74646b83cb10e1)) (q (w 0x2a060da800d1899 0x1882560c32d0181 0x127c3b04621916e 0x5343d24b1d8ee2) (w 0x13bc2f34b2d90be 0xc3c2894b6789e6 0xe5c2444315862a 0x2e1624e8ab70db6))) (q (q (w 0x2ea5dcc3b11441 0x442d641398272 0x1040a245ad800e 0x280e50188ce97e7) (w 0x3202349c3970d25 0x12843534c4d8792 0x1a9e44187b911b2 0x2c7e2448b1f090d)) (q (w 0x70419a89b70a0d 0x22c0bd4c5b8466 0x19042fe417b821a 0x21a42ad886a8c83) (w 0x1c00886b498e3 0x5545584c81801a 0x1c00886b09563 0xf8c2d24c97801a))))) (q (q (q (q (w 0x5543724c9984b2 0x234424f888e994b 0x53c0a8863a9957 0x2a8e1e38aa2996f) (w 0xb6265cc5d10bf1 0x163a65dc5a51382 0xaac5484cbd8436 0x33060e0861a997f)) (q (w 0x330e2a784830b49 0x233a5aecb5d10d1 0x331646888cb025e 0x309a663c44b0e85) (w 0x2252664c2ef05d6 0x233c46e87b9108e 0x29c1db875c9997 0x2d5c55c8bea999b))) (q (q (w 0x18c431588d6999f 0x334e0f588ca99a3 0x189266ac2eb0ead 0x93a66bc1eb01d2) (w 0x112c4894cd9835e 0x336e12482fc9227 0xbfc12382bb184d 0x1c3ea4cdd8602)) (q (w 0x325a66fc011001a 0x11744374c979166 0x23bc1e58ce18f02 0x33961e58c9699c7) (w 0x1d4266fc88b19bd 0x33841e6876f08ba 0x6343af4ce189ae 0x1d942d64ce78f06)))) (q (q (q (w 0x1dcc0c687528b5b 0x6246404c6398c6 0xbbc63c4ce99892 0x1e5c22e88dc99d7) (w 0x33be4da8a9299db 0x2d5a678c4ab0f71 0x1ed2679c4d7093e 0x33b267ac8d70956)) (q (w 0x325a67bcce1093e 0x237267cc247049a 0x33dc6794cf199e2 0x338e67184d699e7) (w 0x313a659c9b51965 0x1e9267bcc970796 0x1e5a67dc7810312 0x2c740c68785093e))) (q (q (w 0x33fe548862099fb 0x34063c881890f69 0x341667d8d038796 0x33a462481890f5d) (w 0x341e2bd857e99d3 0x34264388c710c31 0x5b40b9841901e1 0x1066259873881e3)) (q (w 0x342e3d9895d1895 0x23c455e85870bcd 0xba466f4d0d8e92 0xf6458e4d0f85da) (w 0x23c4204816e9a23 0x147c48383d3073a 0x287a0b7ca930e92 0xde1538441006e)))))) (q (q (q (q (q (w 0x2c7444b8b251425 0x2bf2509cce119e6 0x1f762d485b30fba 0x2c962fc850d0b6d) (w 0x144e21d85ef0a25 0x144c21b850f173d 0xa945de8b250b4e 0x10dc28d45138fba)) (q (w 0x143c220429f853e 0x17e414f82a70b4f 0x144c2d885ab15fa 0x32f417e429f8fba) (w 0x10542db45138492 0xbfc1748c088b63 0xdac21f47dd9506 0x11e2015c0430056))) (q (q (w 0x33fc6134043864a 0xbb44ed436b8fea 0x56e0ad849693b7 0xfce1608c1b07e5) (w 0x302643e81eb0991 0x73c5ea838d1215 0x74c4ab89c69837 0x2fbc1198c091836)) (q (w 0x6dc10e827704be 0x2cc02f855684bf 0x7cc2b9858f0a1a 0x9345fd800d00da) (w 0x66c59580108167 0xaec0e7802b0166 0x2ce1268bfb1316 0x21fc43d8c17120d)))) (q (q (q (w 0x234a0f9c883179a 0x21c22b9c8d71522 0x234243dc86d1522 0x31c46a49c783d6) (w 0x236446388cf1406 0x73c5ea40c791ba 0x27ec1a04c0996fa 0xbf21a0cb7d12ae)) (q (w 0x21ec43742c38586 0x15ce2b988d490f7 0x23da43dc87b0796 0x1dbc47e876b16da) (w 0x2df61a3843e93f7 0x30d260bc2ef19b5 0x306e00681b5000e 0x11e261ac51d0191))) (q (q (w 0x11e621e844106c6 0x103e516840f0bb5 0x325a14fc2c1053d 0x2ef22edc80705da) (w 0x1ce400380110336 0x201c176800d036a 0xd421b8a8a945b 0x336e10b824e9517)) (q (w 0x31ea679c3d90ec9 0x7ac64984c909b2 0x1ee462187b698f7 0x344e142852499ff) (w 0xbfa68accf11525 0x1422516c9b3145a 0x69c49582550ab6 0x14ac2548695056e))))) (q (q (q (q (w 0x1cec4f785e70a52 0x192c55b8d0d0e5e 0x1e4c3ca85bb1522 0x1dd43be87970f22) (w 0x42454741a78f12 0x14262998b9e8213 0x14ea3baccd71895 0x2fe42bf453b9366)) (q (w 0x16ec50e477d95aa 0x28761248b2a8f13 0x33e2547c3cb10d1 0x156c55e4b2b8796) (w 0x1b9c29f8b9c957b 0x1ebc640453f8c96 0x27ec1ec8cf4973b 0x27ee325872f1526))) (q (q (w 0x17844fd844b1921 0x2fe650886b093f7 0x32061ec8a110029 0xb6c17682330ee9) (w 0x1dd640582ff0606 0x173c2394c918c0a 0x142460a829f0a6a 0xca423c429f8c0a)) (q (w 0xa9413085b30e72 0x16cc2d347398246 0x1ce415282a70a26 0x318c65945a78246) (w 0xa7c2d386071922 0x9245e182fc853f 0xbb40828c4a8b4f 0x87440582ff05b6)))) (q (q (q (w 0x9245e18b5a820b 0x2b5413085e10832 0x26422d9c29f043a 0x26460018bff02c2) (w 0xdc15383f503a6 0x14fc588841f0246 0x32cc2898738806f 0xdc1a986070a7a)) (q (w 0x414631821d0b66 0x1b3a01bc605053e 0x345e48765031a 0x3cc0918bc7193e) (w 0x31240da87f5093e 0xbb468782a515c2 0x300c40582ff04ce 0x28fc2a880ec820b))) (q (q (w 0x1054091847306c6 0x14242998c1507e6 0xa7c3048cb2853f 0x102c06e831286a7) (w 0xc4e1a38aab087e 0xa9418988fb19c1 0x26d463183530246 0xa7c3048b7f020a)) (q (w 0x10dc2394105806e 0x3b429a83f3082a 0x13a42848533182a 0xc441c68bc681db) (w 0x25c1878bc6853f 0xa7e14f83c1077a 0x8cc1c18bfb0655 0x374112841d092e)))))))) (q (q (q (q (q (q (q (w 0x17640db8077019e 0x2fc44d58185054a 0x4c005815d0232 0x19fc1b78499053e) (w 0x11d4312853f1526 0x318c5bf803f179a 0x414076860b0eea 0x9dc1614013806e)) (q (w 0xfdc133403f8cfe 0x33e20f8aab04be 0x2c133803f0c49 0x61403b80cf0142) (w 0xa9c4c581b717a2 0x8740098123054a 0xdc082860b16fe 0x2bf42218cee8027))) (q (q (w 0x2fc440589b118c6 0xdc10e877d15aa 0x1df201fc6090026 0x2fc44c840cf9016) (w 0xa9c20f877d03a6 0x33c6318cb30246 0xdc10e8609007e 0x47c14f403f8026)) (q (w 0x182c66780dd8682 0x9ec5f88afd0886 0x8740678ad50efa 0x33b42558b2081db) (w 0x1b9c6318ccf19c2 0x37430541058c96 0x1df45f880ed020a 0xdc10e80cf18c6)))) (q (q (q (w 0x21fa009c013007e 0x1dc201bc791089a 0x2f5c43e403f8d46 0x3b60aa897881bb) (w 0x4e10e80130ac9 0xfe01f8ab91611 0x7da082cc63179a 0x8742b241f79452)) (q (w 0x5545ff8bc684bf 0x262c14fc17f0306 0x2f1a161cc030246 0xa7e588829f023e) (w 0xa7c187c80b0369 0x11ca14fca83191e 0x17e4592840b0a6e 0x602188c2611726))) (q (q (w 0xf2c67d8091151a 0x181c189ccb31a02 0x2b5415281230622 0xbdc130857b050a) (w 0xbfc1818247049a 0x4c14f8b11043a 0xd0604289508623 0xd4e5e381cf1355)) (q (w 0x2cf21b1c085070d 0x3414549436f823e 0x2f1c541830e870f 0xc3e601836f191e) (w 0x4a1f9c5bb120d 0xd8c1ba430f861e 0xc945e385810682 0x14dc2868473063a))))) (q (q (q (q (w 0x2b542fd85f90246 0x9dc2bd828517fa 0x91c12682f703ee 0x28241b785250606) (w 0x1b1c2558c4283ef 0xdd635789430d6a 0x2a4c0c48cff0f75 0xd044da8bcd034e)) (q (w 0x2b5409184fd06ea 0x93417b827717fa 0xbfc18182db048e 0x7dc504836f0512) (w 0x8740098311061e 0x1ad417283748027 0x2d6458a41a79286 0xc3e020814283ef))) (q (q (w 0x14945c48a2d128d 0xc6418e830f08e2 0x2ffc5e382611312 0x60c02d8b11054a) (w 0x502187c10f02fe 0x9e418c831d08e2 0x2ffc5e382c304ce 0x5fc0c1805b054a)) (q (w 0xb0e5168c03021e 0x9e418c804112d5 0xa945ff8bc704ce 0x5fc0c1805b1412) (w 0xa44a34267821e 0xc3c16182ff0606 0x181c0b04279821e 0x2bc2187cb11053e)))) (q (q (q (w 0x250c35a825105ca 0x16c0a38a09054a 0xc3c161817f0306 0x60c02d827917d2) (w 0x4e009810f02fe 0x250c3038abf0fa9 0x1b1c00a845d031a 0x4c16082bf0eee)) (q (w 0x2fec51042c39806 0x3c417c82ed001a 0x5540c0809700aa 0xc3e60182bf0576) (w 0x192416c81eb16b9 0x51c50b86050c4a 0xbc154825102fe 0xc3c161811f0306))) (q (q (w 0x14442d8402f8026 0x145a161c44108f2 0x32f4180430f8b6a 0x1405043118492) (w 0x60c02d816101a2 0x181c659812302fe 0xbc63182c1043a 0x262218cc013057e)) (q (w 0xc7602d80a101a2 0xdd663186071965 0x58220ec00514e5 0x5fc0c1843780b6) (w 0xafc1ba81230c0e 0xc6420e802f0582 0x123a017c21d0026 0x30d42c9431987ea)))))) (q (q (q (q (q (w 0xdd61268809184e 0x2f341ba8bc313a9 0xdd6126870f0556 0x4422089250621) (w 0x48c0fb83f914ca 0xaec1268bfb06ea 0xbc00982c1057e 0x202460383a086eb)) (q (w 0xaec6018c8f0342 0x292a1fac36f0582 0x26d41c3450982ba 0x6841d04513979a) (w 0x144a28bc119053a 0xdbc28b81830122 0xdd401783f50c0e 0x144e00982c1057e))) (q (q (w 0xafc289800b0625 0xdd401783f50c0e 0x2992189c0130582 0x98c1fc87310586) (w 0xafc189812303ee 0xb0e01780130582 0x1ab436380df0d61 0xfd63778cde8627)) (q (w 0x2dc12387f519d2 0x214647818100ae 0x7dc5e683750626 0xdbc30382c3083a) (w 0xaec155821d005e 0xbe00982c1057e 0x1abc3638a911285 0x1cbc4dc8cf08587)))) (q (q (q (w 0x22521bac64b1526 0x23743dc88d90b3a 0x145e17688e48a27 0x18841558bcd1521) (w 0x5fa29ac7f5184e 0x107c0918c0902aa 0xaec60185170a6a 0xdd229ac2c1057e)) (q (w 0xaec5e6836b0492 0xafc160802f18c6 0x60a1bac0130556 0x14fe091817f063a) (w 0x14fc009853506e9 0x160610e802f16fe 0x15407882ed06d5 0x300c16181550302))) (q (q (w 0x16c4631803e8b63 0x2dfc29f8bcd0b02 0xafc15d82ab043a 0xfe01780130582) (w 0x309c45f845d0e85 0xaec15585171892 0x4c160802f057e 0x255c0c1437586ea)) (q (w 0x28822c0c123083a 0x4142d8811f142e 0xfc2c08bcd06ea 0xafc15d82ab043a) (w 0xfe01780130582 0x46414e89a70355 0x32435386b8820b 0x182a1bacbcd028e))))) (q (q (q (q (w 0x7dc4c98a650166 0x214082817f06ea 0xc4410c851d016e 0xafc155853513aa) (w 0xdbc01780130582 0x41601f824d0e1e 0xdbc6018c8f0585 0x21420e82c286eb)) (q (w 0xdd44ea8219016e 0x9340828581179a 0xafc155821d0e1e 0xdbc01780130582) (w 0x7dc5e64105807e 0xb0e1b78c030b62 0x60c4da8091070d 0xb0c08c8a4b02ba))) (q (q (w 0xaac15d803f020a 0x4c16082bf179a 0x91c1b54375805e 0x2140c08057016e) (w 0xdbc5e68375034e 0xbc15d803f0586 0x4c15582bf0582 0x10f4221887a834f)) (q (w 0x5fc2c080db01a2 0x4140d3812303ee 0xaac160802f007e 0x18a009c21d0026) (w 0x444400402f8746 0x18e4558ae4807f 0x1f7a082c4c5129d 0xc6c48441a78636)))) (q (q (q (w 0x39e0d780e68587 0x2dd20d7c62d0bb9 0x13c459b431b89de 0xdd60cc8c7c86d7) (w 0x32d2014c27d0051 0x65c53c43a3832e 0x760d8801c8a6b 0x311a2d8c62b1469)) (q (w 0x26cc0ed45b3899a 0x104e50c841283b7 0x2eea2dac62b1269 0x13cc1ba45d9899a) (w 0x92e125801c86eb 0x2c7a262c4c50b61 0x33a456644cd899a 0x156c3b445b1973a))) (q (q (w 0x20ca2eec3d90b12 0xc1e18388510182 0xc021a9c00d06a5 0x2942057c0f1015e) (w 0x1d4a351c48f0062 0x24641ec87610942 0x84454046a79526 0x1b3e0a687c48d73)) (q (w 0x1f4431084cb1739 0xbbc175867519be 0x582265c01305fe 0x60c0a0805b019a) (w 0x110c5e6810f02fe 0x180c00986750996 0x14bc31244cb8026 0x132c6748c4b021e))))))) (q (q (q (q (q (q (w 0xc0c17582ef0466 0x132e009867505fe 0x85420dc41b0c45 0xbc4180824f19b6) (w 0x2a4c24c86030d4e 0x166c16c46a7843a 0x192451b85f5028e 0x189455b85870302)) (q (w 0x331c06481eb0122 0x309c3108c4b19ee 0x1a9c32d8ceb192e 0x32045fc4587979a) (w 0x55420d802f1442 0x93c66d821501e2 0x318c1788c030602 0x66c1d08312805f))) (q (q (w 0x6d46748c03191e 0x161c017836f19d6 0xaac15d82bf179a 0x4c10e84e90996) (w 0x2482017c0130c02 0x19fc20dc14716c6 0x312c0f5862502ea 0xc0c16d82eb0466)) (q (w 0x5c2265c2ff182e 0x309c06485878a3a 0xafc5e682bb0556 0x4c01786010996) (w 0xbe009802f1306 0xd4e0da8c0f06a5 0x132e1758cd917dd 0xbac17783530ef9)))) (q (q (q (w 0xbc16089b30a4a 0xc12017c013043a 0x17fc01743058576 0xca4008402f8026) (w 0x36c67582bf08f2 0x2dfc604831d1412 0x16c182841f0b02 0xc76091817f0306)) (q (w 0x16c5048bff1311 0xca6091817f0306 0xca416085ff0639 0x4e10e8013005e) (w 0x1852017c55b113d 0x25cc25685e70e7e 0x2adc62182b311e2 0x16ec1728a910e92))) (q (q (w 0x170c15a83d68567 0x179c2f685890b8a 0x179c55280e8856b 0x2a44312872f0556) (w 0x16ec44f81eb0c96 0x1da218ec013114e 0xd4e0f58cd30476 0x159213cc2bf04f1)) (q (w 0x229c2dd885d0556 0x4c10e88a51146 0xf5c15f826687af 0x292c042894484cf) (w 0x25121ebc36f0302 0x1eac6018479991e 0x150c44383e31072 0x1eaa1b7c36f07ae))))) (q (q (q (q (w 0x1824405888716aa 0xb6c109831d1086 0x229c2dd82ff0606 0x9e45e68cbf0026) (w 0x229c2dd836f04ce 0x4c45288751146 0x9e60a687ba84cf 0x30e41f1874f0cc1)) (q (w 0x11443a1431d912a 0x312445f8c270fa2 0xc4e5e0831286df 0xc763dc831d11b9) (w 0x30421ebc05f092d 0x310a353c0c91522 0x229445188a7136a 0x1dd6155836e8e73))) (q (q (w 0x20243e2c2e9184d 0x167430488868fbf 0x210a400c8a70f56 0x7ac44f880105d2) (w 0x1cec4a086db01d2 0x228c3258ab70c4a 0x84c11982db0026 0x99c29282c10606)) (q (w 0xa1432985f884cf 0x312a329c2c104ee 0x5340ba81eb0c02 0xbc45ce860319be) (w 0xc1417f82db05de 0x147c00c480184ce 0x227c2df89530a56 0x180442e874b0192)))) (q (q (q (w 0x22844218bcd03f6 0x22943eb88991146 0xaac15f83010466 0xc1414480131002) (w 0x654354401984ce 0x3ec0ba84a300a2 0xc1c330848b01ee 0x11441f18c3d029a)) (q (w 0x2adc36d874912c6 0x3dc3018cde81ef 0x1d0c27785290b7a 0x31245ce84510192) (w 0x33246538621192e 0x6416d82ef05e2 0xc1440082ab057e 0x4c421401984ce))) (q (q (w 0x99c00c83051306 0x3de60d857e8033 0xb044d9852505de 0x6613383050032) (w 0x32444f8c7b11d5 0x229c4508bcd0c0a 0x252a07dc233114a 0x15340e48397061a)) (q (w 0x7262ad81eb18ea 0x170c0e486051895 0x13bc295851f0a52 0x3243a189530e0e) (w 0x325c624845118d2 0xa243fa8c270fa2 0xafc15d82ab0032 0x14a42e181c884cf)))))) (q (q (q (q (q (w 0x2d9c608852b0a3e 0x192c39780c90e86 0x1d2c4a98ab7146e 0xe5e22880de860f) (w 0x2cca251c55b035d 0x31d4496892b09da 0x19c28c46a98ab6 0x258c22880c90a3a)) (q (w 0x14bc07988850e92 0x1c5c31286a90f2e 0x2adc51b864b0e76 0x13240c981b709fa) (w 0xafc07d406783d6 0x6418082ff0556 0x178c15440fb8026 0xa6c0c145e38b6e))) (q (q (w 0x6dc49080770bc6 0x13242dc896312a6 0x7ac3a187490e96 0x30cc3e88c4b08a2) (w 0x8cc1248c49184e 0xc0415582bb057e 0x6407d860505fe 0xa6e51e88ca81f7)) (q (w 0x12241b883b518a9 0x223c03b84a5029a 0x1ecc0db8607044a 0x7ac62582e90af6) (w 0x1b6c4a980e9138e 0xb6c55b874b0c4a 0x3ec10982f90466 0x178e00c86050032)))) (q (q (q (w 0x227c5e58067060d 0x332a033c289114a 0x106c16b48018c0e 0x165c00980669067) (w 0x6413381fb0556 0x19e2f18303057e 0x19c4658cd31065 0x254c55b894105b6)) (q (w 0x1a0a033c0fb0e96 0x31d449580c509da 0x156c51e81eb05ae 0x1aac257873c84cf) (w 0x3240d485290e7e 0x299c22885c50b86 0x21244568d0b0f1e 0x1cbc133887d0fca))) (q (q (w 0x28dc4a0864b0e76 0xbb44004267956e 0x9b43a644af984e 0x1e5c5338a3d05ae) (w 0x22f444288d1138e 0x8e411b84af04ce 0x29d416d85970512 0x192c39782bf0556)) (q (w 0x3ec1818ab71282 0x77434142398032 0x11442e280c50192 0x1e4453382d703f6) (w 0x22c4669829b192e 0x8e446a88d710fe 0x2adc397894100ce 0xb6c2cb82890c96))))) (q (q (q (q (w 0xc0c15f82ab14ea 0x19e00c80fb0bc6 0x7765e588eb0191 0x19e00c860500cd) (w 0x2c3c39e83e50d79 0x129403e807b0cc2 0x181c0db888f044a 0x1da4174857b0f66)) (q (w 0x7ac0f4887d1896 0x254c0748195138e 0x1d2c312873b0db6 0xb6c00c864b156e) (w 0x93418182130466 0x19c30280fb0606 0x211c3d5407b8032 0x227c42188870a2e))) (q (q (w 0x2adc4a08607114e 0x6403386050026 0xc4a033c07b0576 0x1f44003800d0022) (w 0x1ec40a6888c80f7 0x642ff806681f7 0x6bc38c88f68033 0x227c44e855b0b76)) (q (w 0x19e45388a31142 0x22720cac1cd0741 0x229c45188a107e6 0x99e25180628473) (w 0x9b606486a71839 0x22843c382b30f55 0x20ec3eb88a71146 0xc7214dcbcd13f6)))) (q (q (q (w 0xace44188d90c12 0xc4e0e689a7017d 0xe821f2c9df0b21 0xdba1f9c1cd09d2) (w 0xdbe11f82ab0576 0x2f3414d8c6300cd 0x318c4fd4067922a 0x19c15982398472)) (q (w 0x19e5e682430466 0x13d4619897b1859 0xa214dc23f032a 0xafc17f82f7021e) (w 0x90c11f829b00ce 0x233c6788a468053 0x1cec13688a511ba 0x8e2033c64b0ae6))) (q (q (w 0x2362087cbcd011e 0x28c4304810f063a 0x2f3416d81f300ce 0x19c0e6822a80cf) (w 0xbdc15582bf041e 0xa453a83010606 0x22fc48380628053 0xbfc1748c97184e)) (q (w 0x8fc0148bcd06de 0x112c48340678536 0x210c61388bf00c6 0x2d4465488070bb6) (w 0xa411f829b00ce 0xbb415f877480cf 0x19c53a83010606 0xa600c8b8b0052))))))))) (q (q (q (q (q (q (q (q (w 0x14c2033c26d0ae5 0x43e00b824514ea 0xa600c80290d2e 0x1c5c39788eb0569) (w 0x229c45087630f0e 0x2a4c325883b0fae 0x5c1218607136a 0x8cc00c8029179a)) (q (w 0x229c225888483e7 0x7ce0f983028473 0x37c0ee8ab90f61 0x7ce5e681f30556) (w 0x2f340f98d151149 0x18c28f85dc83e7 0x90c11f82e91086 0x9b618182ff0466))) (q (q (w 0x12a403d81fb0351 0x1f8442288ab1526 0x7742e2852b0a52 0xaec42e85ed01be) (w 0x1c5c5b3826d0556 0xace5e6864b0e5e 0x229437786071129 0x5c30281f30566)) (q (w 0x7ce5e680290032 0x2374453816f1191 0x165c0f98859117a 0x22420b7cbcd0052) (w 0x235c45086ef0c0e 0x5be5e6802902de 0x23c53a86730b61 0x7ce63182430602)))) (q (q (q (w 0xc0c45282ab03b9 0x23ac2ad85890466 0x7763258717113e 0x22ac611895d00f5) (w 0x9b415582bb01be 0x1ee5e6864b0e2e 0xf643b787df19b9 0x5c0ee81f300f6)) (q (w 0x2f3432586e70032 0x1dc414f87ba80f7 0x37c1ec81890556 0x237445388c90f2e) (w 0x2f34014860500f6 0x29d464b407b82de 0x34043b582431012 0x1ec3c888a1031a))) (q (q (w 0x1ee00c801702de 0x8fc17482671895 0x5be18182ff0466 0xc0c17f823f0f89) (w 0x7ce176896c83bb 0x734180805d15d1 0xc845f9405d8536 0x16dc30383fb0fde)) (q (w 0x98414181090226 0xc0c12182ff050a 0x19140b74109857e 0x325c61382f718d2) (w 0xbfc11f810912fa 0x1c5403d82bf0606 0x6400b860500ba 0x2f0c1f2407b8052))))) (q (q (q (q (w 0x2bb2084c245131a 0x424089c2bb0caa 0x6400b824517f6 0x426014807b0c0a) (w 0x5c12281cd17d9 0x1ec30280190212 0x1ee19480298052 0x227a084c8df1141)) (q (w 0x228c45088a70f12 0x141401181fc82df 0x23ac48241fd95b6 0x228445288a70b76) (w 0x128c64b42679146 0x8fc11980631896 0x17a428f8c2484db 0x9b214fcc97117e))) (q (q (w 0x8744be8c97195e 0xa42c0826d847e 0x31a159c07b0576 0xace03d82b31852) (w 0x16ec3c9845d04cd 0x192c39785e900ce 0x2b6c1968ba0856b 0xad446d88d109b6)) (q (w 0x1be415f80290a3e 0xaac03384430e92 0x19c47688ef00f6 0xad603d82bf0556) (w 0xe6420485c111fd 0xc76172873d0c2a 0x148418e895d0f71 0x22e442a87f10a46)))) (q (q (q (w 0x1cec0fd84db0ab6 0xc7663487070c96 0x78c18e8ca30a09 0x136c48087070a96) (w 0x31c6138c690ab6 0x237446a88c7119e 0xaec15982b511b2 0x181c44640c780f6)) (q (w 0x3a2159c73d094a 0x229a074c01703d6 0x192c38b81af005e 0x115c0d181c8856b) (w 0x1e3418386a908be 0x1f8445488c91182 0x1c5c39d8a37056a 0x18943258ab70cfe))) (q (q (w 0xa2413680170026 0xaec15580c70b2e 0x68e03d8233057e 0x26d426882ed1085) (w 0x181c18082db17ce 0x31c32580df0e76 0x68c03d82bb0556 0x37c22e889e8393)) (q (w 0xafc15581c90f1e 0x33b445341c980f6 0xaac0e480df04db 0x2c1a0e4c07b057e) (w 0xacc3d8830105da 0x23042ad864b0e76 0x31c0e488c91156 0x68e0d1807b0576)))))) (q (q (q (q (q (w 0x12940a6854702e9 0x235c17286071122 0x1b6c325873b1196 0x1dc58a41c9956e) (w 0x8cc11f80171242 0x7243da82ed0602 0x232c64b86250cfe 0xa403d82bb0346)) (q (w 0x181c61c41a3818e 0x3a20e4c7b90e7a 0xc0c0ee82db0466 0x1322074c62505fe) (w 0x5c5018c7509fe 0xc04119823f0b12 0x3a415d8c2705da 0x1914383873b0392))) (q (q (w 0x233c2ad8c690c96 0x68c46388dd11aa 0x4c13340c7818e 0x219a074c07b0556) (w 0xcb41dd83b91352 0xa742ab843f06e2 0x8ac10d8077036e 0x8fc0f88301045a)) (q (w 0x1afc48080e9002e 0x19c22184e718d2 0x31c325872f053e 0x1ec15582bb0052) (w 0xafc155806711de 0x9b4353406780f6 0xaac03388d711b6 0x31c302807b057e)))) (q (q (q (w 0x1cec304851280cf 0x192455b86db0c96 0x1ee03380c70c4a 0x1602067c1dd019d) (w 0x33c15d8c2703e6 0x1814033802900f6 0x2aec0b74067818e 0x1ee45387ab05ca)) (q (w 0x229c3d582e50e71 0x182a03dc07b0c12 0x5fc29f81f702ba 0x5d2063cb7f0246) (w 0x4c03d40cf9632 0x2c4c247407b802e 0x16da074c05b000a 0x98c22085111592))) (q (q (w 0x2f541fc8a650e62 0x5fc0c1805b01d2 0xca4074c41f0246 0x1ee033802900f6) (w 0xc04115820f13a9 0x1ec0e6829b0606 0x5545ea407b80ce 0x2dfc0918c0302fe)) (q (w 0x1ec0338029083e 0xf9c18782a882df 0x123c20881cf069a 0x5fc0aa818317aa) (w 0x107c09183291806 0x1ec033802902de 0x154c14d822a80f7 0x5be0e6819509d2))))) (q (q (q (q (w 0x14fa02ec4e300b9 0x4c452419596fe 0x1ee03d881100f6 0xe8402e806702de) (w 0x176033807b039a 0x202a033c4431691 0x1604014407b8576 0x30240598a6482df)) (q (w 0xafc02d80c7032a 0x48c194817f0306 0xafc18140b3883e 0xa4059816e818f) (w 0x181c21b40b380ba 0x48c0bf8183083a 0x33a0b7c0290166 0x5fc29781470466))) (q (q (w 0x312c31281eb0246 0x5bc28b807b019f 0xa40598605002e 0x30cc4b0407b80ba) (w 0x54c02d851717aa 0x5fc0c182bb01d2 0x1ec20f81230652 0x1ee02e80290166)) (q (w 0x91409187fd0b25 0xa6014805d00f6 0x2fc15d86b90b21 0xa40e6822b134e) (w 0x17403d824517f6 0x5c2c080188053 0x1bea02ec0290bfe 0x309c0db84db0a3e)))) (q (q (q (w 0x15fc3108c4b192e 0x2f74182830300c6 0xa4300805d0052 0x3092031c0290bfe) (w 0x1f4464b8c27072e 0xaec15f896f1892 0x17401480630556 0x309c225884280c7)) (q (w 0x112c450407b8fa2 0x7f2059c8d510fe 0x147c47b84db0b7a 0x17fc61286211896) (w 0x1be41e583d307a2 0x241c3a484f311e2 0x1f646128c27192e 0x874306830512de))) (q (q (w 0x1740318601083e 0x6dc4d440bf8052 0xafc21f82a7065a 0x17fc46940e9822e) (w 0xa9c19681b71206 0x23bc08b82bf087e 0x45e22188c31196 0x31243a486f901d1)) (q (w 0x1f646128c2708ba 0x110c08b830512de 0x180410e860d017e 0x18e014805d00c6) (w 0x9045fd8b0b15d9 0xa4031805d048a 0x65467580ce80bb 0x180400b8019060a))))))) (q (q (q (q (q (q (w 0xa42ff805d0052 0x5c2ff83f2802f 0x66014805d0c02 0x9145858c2f15d9) (w 0x640b884f7002e 0x21c64440178052 0x17604487028033 0x4f2031ca6f15b9)) (q (w 0x25da043c14113ee 0x110c4f940898232 0x16dc2ff8ac8817f 0x3a664786c6819f) (w 0xff4190840b06a1 0x65c0cc85a4822f 0x19603288e882df 0x287a0cac3e30525))) (q (q (w 0xe9452c4117822e 0x1fcc1de831f064e 0x72600286a28347 0x18a0eec15f12f1) (w 0x57c3374063813e 0x30840f7800c82bf 0x7f604b870283df 0xe42120c3cf0ec1)) (q (w 0x28ca131c00b01a6 0xaac62242679382 0x1a1c622426d81e6 0xa6e0908b3c8527) (w 0xe8214ec11b11e9 0x684503819b8336 0x14cc56f429f940e 0xace2ad854c8553)))) (q (q (q (w 0x275215acbad0e8d 0xaee1818301137a 0x192a15fc121142d 0x249c414430782f2) (w 0xc3e41788270f3e 0xc76316862711ad 0x176213cc279112d 0xb421f43278e9e)) (q (w 0x18a446a40318062 0x2d5c45343298c4e 0x1ac41e58944869b 0xdbe1e588d686a3) (w 0x2e520e8c1d1114d 0x5e43a7439185d2 0xb9407043978bb2 0x7ac1bb8179029a))) (q (q (w 0xe662e88ae281c3 0xf3e0bc81c10cf5 0xc9e4308327113d 0xf9e406870f0eb1) (w 0x210a193c179064d 0x1b921f9c5170722 0x323c3724411810a 0x114606a8736883b)) (q (w 0x228218ec31d11b9 0x300c0fb402f805e 0x117e2ad85cc88af 0x128e1c888091849) (w 0x13dc5b244af8ece 0x18bc43744d189ea 0x18bc61344e390c2 0x18bc44344e79086))))) (q (q (q (q (w 0xca418e4513912a 0x21ac3148612863b 0x7043ac432998e2 0x18ac43845218ece) (w 0xddc380452390c2 0x229a294c1790772 0x704414452f805e 0x277445345319186)) (q (w 0x5e43a4453f99a2 0x15ce53b8a7a8aaf 0x2e5a2c0c1791529 0x201415245b19442) (w 0xb5450a86a08b7b 0x10ae0bc842a85ab 0x122226bc17909ad 0x5e4243448982f2))) (q (q (w 0x12160bc8484890f 0x10c2217c179085d 0x5e4216443182f2 0x122e0bc848a885b) (w 0x2a4a1dcc1790771 0x5e454845db82f2 0x178e0bc8ac48bbb 0x1d0a2f4c179158d)) (q (w 0x5e4312461382f2 0x192e0bc8ab68c4b 0x1d2a32ac1791235 0x5e4561466f82f2) (w 0x16760bc859c8ce7 0x273a2ccc1790b31 0x5e4587467b82f2 0x19860bc86608d07)))) (q (q (q (w 0x310a343c179171d 0x5e457846a182f2 0x1a9e0bc8c928d47 0x28f22a3c1790a8d) (w 0x5e42b546bd82f2 0x13260bc84c88ad7 0x2e1235fc17912d1 0x5e40ba46fb82f2)) (q (w 0x1c660bc8ce282eb 0x4a398c1791941 0x5e406f401382f2 0x1cde0bc8abc81bf) (w 0x43a39cc1791425 0x5e4064410f82f2 0x1cfe0bc8ab88193 0x5a1c3c179070d))) (q (q (w 0x5e4014401782f2 0x5e60168c3e8053 0x18ac469812f11b5 0xe4431047438c62) (w 0x175e16385d68e8f 0x10b23a4c6d3085d 0x98420c46478c8e 0x16f62de85b68e97)) (q (w 0x2bb200ec2490039 0x27e462b474d858e 0x72601681c88e9f 0x50c2b280b11711) (w 0xb2423581111262 0x115422d86b28163 0x48408d86ae8287 0x17ea359ca2b0306)))))) (q (q (q (q (q (w 0x146a3bac2bd17a6 0xf64451478989d2 0x2bdc10b83668f8b 0xc6e0ef831a8fbf) (w 0x2fa40bf81530d5d 0x21435747f19562 0x5ac05a47fd8116 0x28ac04b898682d7)) (q (w 0x41c3574801991e 0x2344624811821a 0x21b431882b101be 0x31e43a348338796) (w 0x1c3c469883311b2 0x22045ec882b0f26 0xba431046b38d66 0x47c359874785da))) (q (q (w 0x6343b687fd0d5e 0x47e40088110f26 0x2e9c436870f0db1 0x1db408f80d30e8e) (w 0x20044088793031a 0x9344b38a44823f 0x124c0fe88cc8d67 0xbac46d83cb10da)) (q (w 0x91c40786210eae 0x1acc46980b70486 0x2140c0814700ae 0x62c3c9876d1022) (w 0x47e08f87b70312 0x5fa249c2c50c41 0x2744c34747823e 0x16c0a987f10d5e)))) (q (q (q (w 0xb3c1b547f18306 0x10141e4873d044a 0x1cec1b983770746 0x5d435184c50cfe) (w 0xc1c2c086831056 0x236400b82e50c4a 0x33ac5c488db133a 0x214445a81fb048e)) (q (w 0xb3e250880f0fda 0xb3c2498a450db1 0x1ff4436815d1126 0x62c3b68c130122) (w 0x60c03b87f10f6e 0xb3e08f8747028e 0x5fc0a987fd0305 0x6340c4876d0f6e))) (q (q (w 0x47e08f82cf0f26 0x228a167cb9f002d 0xc1c39d411f823e 0x303236cc61906e7) (w 0x7ac33947478016 0x18bc3a188d88fe3 0x1ff603b8b428e87 0x67a400c2190175)) (q (w 0xd2c3fd48118132 0x20ce1f185808ff7 0x2002146c28d0859 0x30ac0bb48018426) (w 0x99e13384949073 0x21160068007183d 0x29041958af70585 0x70412c8a2e8587))))) (q (q (q (q (w 0xc56299831490bb 0x21ee104820105ad 0x22fe28d832d0771 0x247a323c2590c8d) (w 0x53413348e984b2 0x23de023863291eb 0x15e417a85d30495 0xbd61f184868497)) (q (w 0x140a2bcc3e30861 0x18a443843338666 0x10c636984308a07 0x192a1b9c3730c29) (w 0x31c00044b7896e 0x220c3138028818f 0x93444283030582 0x31a014c0010cb6))) (q (q (w 0x6245c587830486 0xa843d380010026 0x21fc32d88850c52 0x19ba014c8750052) (w 0x2b463f40c794d6 0x339c3af818b0f4e 0x2056c02910ea 0x2b449c805b160a)) (q (w 0x1d7c0c587a7190a 0x2b6014887519ce 0x44b5816716a1 0x4340bf8183004a) (w 0x62c67387a7015a 0xa6014875f10ea 0x4fa056c49f09ad 0x2ec05c8165005a)))) (q (q (q (w 0x9f428540b98076 0xa861638cb8827f 0xdca2e9c7070cdd 0x2d921b9c55b0c52) (w 0x1284244465b89d2 0x1e0e0798c128ebf 0x184a3d3c2451661 0x1ef41e148838562)) (q (w 0x31e1bb80c6910b 0xd4e1128353044d 0x23ee3ac85910dbd 0x19523afc14d0ebd) (w 0x23fe19a87498e92 0x5fa481c6cd02fd 0x26c49d4905979e 0x191e1f186468137))) (q (q (w 0x1902483cb49090d 0x155c47f86f90886 0x3012320c33509b6 0x174c2a74909850a) (w 0x245656886248ba7 0x1dba48dc2590ce5 0x2f8248fc7510562 0x454001890f1246)) (q (w 0x2122491c09f057a 0x24ae184830d0a92 0x1322496c2cd0bf1 0x221a49ac8cd03d6) (w 0x181c2de49399392 0x252e2268750928f 0x228c43a8641113d 0x15e619a85788c83)))))))) (q (q (q (q (q (q (q (w 0x22824a7ca3b111d 0x1b405b4037806e 0x1e763ce880280db 0x228c443883310e9) (w 0x29a404c8a209007 0x21d620183808133 0x1eaa4a8c80914e1 0x227c453886101c2)) (q (w 0x148a070c9b5110e 0xc6a271c4e3025e 0x16f45c9431b86ba 0x16f615e82610ba2) (w 0x10ba4abc2430605 0x24da4aec44d01fa 0xf0a4b3c09f1416 0x27c49182cf134a))) (q (q (w 0x5c16081150006 0x90c3a38936822b 0x16ac0ed42cf94de 0x2b4c13d841917ba) (w 0xb042f082a51816 0x8fc18145ab802e 0x313a3a3c0170582 0x5c1608c051a26)) (q (w 0x15ec29247478e8e 0xb044d98ae71247 0x5c5de80d51062 0x5c16087470606) (w 0x83c4bf47478b56 0x181c38a85bd15da 0xbf418989b30c0a 0x14ea2dec0170582)))) (q (q (q (w 0x341c602861d050a 0xb0418982fd0b7a 0x48c08a45bd802e 0x5c16081cd0a76) (w 0xd4032819c822b 0x2042032c2310786 0x24b44d38065005a 0x15fc06a877504f6)) (q (w 0x5c1608115177a 0x19604f8064822b 0x2e341b48aff134e 0x2ef42bf80d50eea) (w 0x3082091c0170582 0x48c60282290baa 0x5c16089b3022a 0x8a42e88c20822b))) (q (q (w 0x4543a58bbd180a 0x16ac3a385bd047e 0x5c16089b30bc2 0x48e28783c2822b) (w 0x26cc61b82130a49 0xc0c01980170582 0x4fa0cec0170582 0x74c00b85250246)) (q (w 0x1592091c033033a 0x84c61b419d8582 0x2440ce427b8606 0x341a091c0170246) (w 0xc0c12385250e96 0x6765de82c10bc2 0xb040918565002e 0x84c20c4123802e))))) (q (q (q (q (w 0x149413b85e10606 0x5c16082a504ef 0xb0413b41238246 0x4c091886084ef) (w 0x149208ac1151716 0xb044d9830504f6 0x2ef415280330a7e 0x309a091c1150582)) (q (w 0xc146758c970c5a 0x91c5ad427b863a 0x9dc091450f85de 0x21aa091c11504f6) (w 0x267c08a42778a06 0x3014629806484f7 0xb0426585d51816 0x132e1608a8280cb))) (q (q (w 0x14942b289090af5 0x48c16084cb192e 0x48c2b2450384f6 0x290a2bdc27b0582) (w 0x17fc1b48a8b09d2 0x2e340928c0b180a 0xb045ee8c4f0baa 0x269c032857e86d3)) (q (w 0x1962ff82c1039a 0x17fc032833d01ed 0x15ec3008bdd06d2 0x9ec16089b30246) (w 0xb0454187f480cb 0x32c416682a081ef 0xb046898bb6859b 0x25ec29240f781ee)))) (q (q (q (w 0xb044d980f70626 0x140c31480650aca 0x454091827b0582 0x248c2d3841880cb) (w 0x3de2f082c1177a 0x189c3fa411580ca 0x4544ce4123984e 0x45407b8016822b)) (q (w 0x1ffc61b40f780ca 0x4561528ad50066 0x2d6c08a8bc30831 0x45616089b30bc2) (w 0x26cc08a82491835 0x194c18141158582 0x45616081150a4a 0x45413dc99d002d))) (q (q (w 0x1dba07bc06501ee 0x139a08ac7630c5e 0xda60978983060a 0x19407b812f002e) (w 0x9145fd811281ef 0x19407b82450606 0x3de22584d680cb 0x1b92089c4f90d71)) (q (w 0x2bcc5f485038682 0x2b631580ac8af7 0x98a1d4cbad0751 0x6d4422426381ae) (w 0x9de13b8d08836b 0x1cfa2bfc6290e6d 0x9844a345a78c56 0x37e31680de8b57)))))) (q (q (q (q (q (w 0xaa215ec2bd0679 0x17442d542a9862a 0xcf61628006862b 0x26622d5c15702fd) (w 0x2aa22dec87912c2 0x1c14113462785c6 0x5343d546298a9a 0x5c1b4899e8c5b)) (q (w 0x28c4180401784f6 0x86c1b6427b847e 0x15407843698432 0xdb6265801681e3) (w 0xa8a265ca4d00c9 0x178425984191836 0xc14151c0170582 0x5c1608a830a7e))) (q (q (w 0x98454587888833 0x1941d88125057a 0x5c16082a7177a 0x146c2a9820c824b) (w 0x300400b417982f2 0xa8c5ee877c84c3 0x5c16082e7057a 0xa8c3008124857b)) (q (w 0x20d2092cbdd039a 0x492173c76311be 0x49615e80170582 0xc14151850f14e1) (w 0x4945c580131142 0x106400b80650762 0x2b543a581da824b 0x49400b82c10bc2)))) (q (q (q (w 0xb044d542bd86da 0x2e2c009883d002e 0x28244a243058832 0x4c15e8305039e) (w 0x106400b82c11716 0x2ffc01a8178839f 0x310456989a714be 0x5e600b82c1039a)) (q (w 0x30844d8892d0ee9 0x5e42f084b31766 0x2ef415380d5039e 0xd4400b82c117fe) (w 0x1945de82a701aa 0x2efc06ac0170582 0xaf600b81cf0582 0xa8c11f8a3116b5))) (q (q (w 0x73c0bc8017059a 0x190444e42bd857a 0x90c4c7811d1772 0xa1415282fd01e6) (w 0x106415e853b03b6 0xb045db8065024a 0x3540e5801702f2 0x90c2d840d5839e)) (q (w 0x181429d828505fa 0x73c0bc8bb701aa 0x5c16080650762 0x2ee403240d5824a) (w 0x47603283b11732 0x47400b82c112ad 0x6760ce801682f3 0xc08e817903a6))))) (q (q (q (q (w 0x132c450417981aa 0x10645c58013033a 0x13a404c8b96833b 0x1d2c3ba8a8b0a36) (w 0xc4c11f824315ce 0xec45de82a7033a 0xb042f084b300ca 0x354005800f002e)) (q (w 0x18141f4400f82f2 0x344c09280170582 0x19600b82c10bf2 0x26d4443814d1005) (w 0x1eac18a81f70682 0x35400580030fba 0x47416085e10966 0x7345c584190026))) (q (q (w 0x5c007812502f2 0x14944a4828515fa 0xc3ee80650a1a 0x178425980d50016) (w 0x5e400780170582 0x166c12e4065824a 0x2f9c30a8149095a 0x25cc4dd804918ea)) (q (w 0x2661728941146e 0x26433b877f0441 0x194017889f03d6 0x12cc14487dd0f56) (w 0xc00b82c10bc2 0x22840db80d50016 0x7345c58013114e 0x49420c8179001e)))) (q (q (q (w 0xa8c3298524801f 0x5c130800f0492 0x4e5e1898c801f 0x2cc200bc81b0bb5) (w 0x14bc063406583e2 0x14fc4438861113e 0x31e20183ec8133 0x21c206ac4150bbd)) (q (w 0x10aa08ec85f093e 0xb1c5074125866a 0x3c00041798486 0x209407e878c833b) (w 0x60a0e5c125085a 0x135a012c10d004a 0x156436c410d989a 0x187c1d441cd8b22))) (q (q (w 0x7ac0ba41cf8b1a 0x3c1788a7a83a7 0xe44cb866083b7 0x1fc1e741f187c6) (w 0x3fc636407f83d2 0xfc4232843c83ef 0x9f410d884284bb 0xa8e5b7882684c3)) (q (w 0x2442152c09f1929 0xcc454d42bd83d6 0x32421282968583 0x141427086f71906) (w 0x1894348866f1202 0x1a8c1d18174859b 0x5fc5d38262860b 0x18d2131c1570c12))))))) (q (q (q (w 0x21da189c15718d6 0x13b444488b50b3e 0x19743b8431589e6 0x27821a8c7610ede) (w 0x18ac662436d805a 0xc2b743a98c5e 0x51c49943e983f2 0xfc0c6801487e3)) (q (w 0x279220ac11b0242 0x23e220ccc1b1866 0x1ab2215c347110a 0x46c5554465921e) (w 0xfe406c85b6895b 0x5fc0c1805b02c2 0x6841fc84ac8997 0x12b64cc809d012e))) (q (q (w 0x1b2279c09f1331 0xbb4008406d810a 0x754117450585d2 0x140078243011e) (w 0x83c3ff8b308a1b 0x267416d81cc8a1f 0x4c57682e9136a 0x11ec306898d17f6)) (w 0x143c1f48b308027 0x26342c980130a66 0x13801e 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14362787926),(3,125356406571143),(4,127006680727726),(6,125356406571147),(7,183),(8,125356406571155),(9,72846414536767004050694235),(10,657604719695413264),(11,623984045235574551670631890976),(12,1058442681200550027),(14,1121528812595069101),(18,10268778631),(20,14362001441),(21,968357492835819654),(23,1080992561818869856),(24,118761685377159),(27,1080981568514555993),(28,12618090910408166268950),(31,118207634554904),(33,1117012018358452376),(36,1414189110893363247),(38,1121523315976560841),(41,129660024460957366941220875),(44,503638508511097500995821946896978467684418),(46,129206508986507),(49,932341339932147846),(50,8671005642625155195053),(51,118207567044691),(54,96768634265739),(61,1117010367413059673),(63,4722830397065665044491),(67,6789090952341408055430),(68,932345739924947091),(70,127007485730951),(76,76171182126839191988600874),(77,14429839495),(86,12987070831177367224352),(87,465519862226156918735029543055),(88,1121528263040417945),(89,1117024663345430617),(92,65288488220254285113467015),(95,118211593576471),(96,12618090910408166268998),(99,282280555386464868729455443986),(100,576527279736946744),(103,74962366951659658565591218),(104,1040449725315375251),(106,1135043461982658740),(110,1053959970750283865),(111,544997684231733304),(112,76170960693846113010843695),(115,99516339609744),(116,9150292205975515480184),(118,13892821131),(119,13761568335255637671942),(120,465519862226156918735029526667),(123,106390195037559124419862560),(125,1035947771532460059),(130,1558298803491717149),(132,1080959577744998449),(133,136354006221005),(134,67797767510161627584789409332214644768),(135,16174645294),(137,15906275499),(138,136349106577424),(139,599232500292500697545736077446),(142,9298140911124588765262),(143,16241279009),(145,1135043457620213889),(146,12618036865563303231567),(151,16980582641),(155,8006576061755792933004),(156,6826088024929591238796),(159,136904768463029),(161,123314123386405014953541657),(173,8117553796212875042955),(175,14698274955),(181,8154168030943002083464),(183,203417369329699),(184,16980517096),(186,70372771053594),(188,1139547607070531729),(189,84672664182919),(200,80273610948643),(202,111829881547431942942285874),(205,614090803558139176332473483398),(206,1753174),(207,873796743799586950),(208,124804368777350),(209,74962293200719308108980422),(211,1035948325181448397),(212,14905419600110310195234),(213,873793445264703622),(214,873797843311214726),(215,13577348635934797389872),(218,1026919682832433294),(226,13892722759),(227,499769),(228,1089990971020664967),(229,846820506821127387566534443087),(231,132506856521949),(232,138554572914812),(233,576519580202426394),(234,126456052375686),(237,1139547057247461528),(238,14698537099),(247,1026919682832187531),(248,34760011924706101771345942),(249,11745468573),(251,1396163716931960851),(252,128654404575370),(254,15772278923),(261,128452353101016640017219596),(262,1053938531213361290),(284,1135024762164027481),(288,981863891188006991),(293,626472924402904899882799308945),(302,1094492921246458006),(303,131953744543791),(304,130304812982368),(305,8117553792911320178833),(306,12685066419),(307,35063091929836598136856602),(310,1396217599444803639),(312,100067639132214),(314,1121531013564825817),(315,940910601039015841510602686524),(316,1135026963334791195),(317,11745468558),(323,16443211957),(326,103366404595866018702090291),(329,1697920285195821078),(333,14429593735),(334,133605160050835),(335,74962256293707715812933770),(336,136905507012789),(337,8634112154473641828406),(338,1035941725963935914),(340,75264524642109967430238414),(345,13356005721448724906026),(346,76171514199766512648683714),(348,1053939081573400742),(349,9298276005924572463256),(350,11142315362309238030383),(351,14430101639),(352,17115838912021634537753400523654053894),(353,5050916749743495842771508758438082),(358,11693362448918108144847275701522611863064840290338),(359,113811198713995),(362,37783396492987538130485274),(371,747768377314694175176274599974),(378,12765664863547799822362),(386,316942875637788180050570698778),(387,3383424),(391,5111761502067953694277418929741850),(392,16175136941),(393,14698127495),(394,1666464917665529957),(395,14794739153262386675778),(396,1094495120403849351),(397,36271648864092855810228258),(398,138555110064257),(401,9298280542513911234761),(403,70729761082527710091894810),(404,940906974040069923420387377230),(409,13208337187768711700553),(413,13893157009),(414,1026922431410020487),(415,12027736546106405347334),(416,14698029195),(418,69518621698681120282239015),(422,138552290705532),(423,8523413693231168536710),(424,7505115550092362133623752429551632),(425,91282754871981364071415822),(433,13624287371),(435,136905372786864),(436,8892181920626211225745),(437,277331515939597768003812868140),(438,13892771975),(439,1135039055814991951),(441,563013732679901244),(442,37783396502000237560561704),(447,12175256455500821782538),(448,262473514573395310948597170186),(451,594273484292761453870071906392),(456,16711590045),(457,1053962173263995018),(459,4722848418613416288282),(460,9187573055923462799541),(461,19940752691209069401735408180477222959),(464,1117024664487215270),(465,30225580708309479234822183),(467,12617973809),(468,1053913238821748833),(469,1396146124343263247),(476,1504245711217672206),(487,4722830383870988599310),(491,8117553796209653702795),(498,76171477306278366437310636),(499,1085467576290951184),(501,12470404365078758055954),(502,282280555275775397087943393298),(503,1135039612953657449),(504,14429659163),(505,136905372180576),(506,65893098771551687354810400),(509,981902380739747986),(510,1089990970819895442),(511,1089990970954113170),(512,1135039612953886923),(518,133055739748507),(519,9150688575523980214422),(520,8633733831765856927850),(521,886441239347285044121161228386),(522,7932780074412939157537),(523,1089990971155439762),(524,9187564043226448298156),(525,1360145914559586331),(526,8633783371911648034922),(531,2089335797133173826439968242941962),(533,8523413693780991590577),(534,1540279456911474710),(535,1540279456911376406),(536,1932092074401251350),(539,981870491076804751),(552,12416606359),(555,118209782194321),(559,109412398870107955571318831),(561,9187505488733838868674),(562,8486434604251209580646),(563,9187568539678377894089),(566,13893157003),(567,9187505488733100589209),(570,136354006220952),(571,7637771786870221488182),(572,707145415577878624),(578,1558296054712647754),(579,1558296054712647706),(580,1558296054712582170),(581,1558295504352788506),(582,132502963724459),(583,118211594018951),(585,1089972826193207410),(586,13651113095329869389879),(593,1121522761589727334),(596,122408351372412926619615298),(598,1094501718279512271),(599,1121522761589374992),(600,2515266406971510306941989988876316),(601,15369437304),(602,8412710713539151020189),(603,576524531696025650),(608,138553297944732),(609,13892763787),(610,563013731606028348),(611,12618009843415447429145),(612,576487143736950822),(613,73753441132045579482005654),(614,57491443542417847953778846112267059206),(615,1396179110161997862),(616,127008962429102),(619,12987084341976316444704),(622,194620672491619),(623,194621209362531),(624,194621209395299),(625,132504976629838),(626,900817241850847366),(627,136351522848897),(628,16242262243),(633,127008023109807),(641,8634062595088545005674),(642,125357010428051),(644,14698340499),(645,1121523863249158325),(646,126455582449809),(649,136354072633434),(651,16174653597),(656,8486322008206566809616),(657,138552290582606),(659,297140974714950986839901093940),(660,827016490425324027076103684110),(662,7627077366491404415415201427030088),(663,1135039063197065312),(664,8855473083357954695207),(666,247607957162471252242194317318),(670,136355080093896),(671,16913399937),(673,120406926213216),(675,63145347830456800377835441619514777626),(683,3440768),(689,1135043461781430389),(690,131953744789648),(692,517250467903347459517702984790224400875586),(693,4722884455657577725994),(694,13429788193594314162220),(697,74962256100039186598527120),(700,103367400792108542871592982),(701,1053962719596781674),(702,1080994218401956012),(703,563013732679901276),(704,576511335945879578),(707,16980516969),(709,132507057856700),(714,11437526291494759424041),(716,846849518089030855946956030024),(718,940939013525417482116043333661),(723,563003285641101341),(725,14698127510),(726,98967590404112),(727,2535600817311215543840439949131810),(729,4722776353871411855374),(730,14020088509750865256508),(734,8523413693780991590574),(739,1000293334991506301463919132706),(740,127006881923177),(741,13724936103172250435636),(742,13355929156955451023407),(745,576519582752784426),(747,136903694917813),(748,12765628834750780792858),(749,576514084792107040),(750,563016481593032760),(753,576491542320398358),(754,63145794043468081231188187460934246448),(756,4722911466257004249113),(761,119857237573770),(762,1630362445917470767),(763,16711983320),(775,1247046469598402444111371694857565554346160134192789567782743683227720),(777,576527280542253112),(779,16979828793),(781,13208386729564038815782),(784,133052987965554),(786,3539072),(787,14020102025498824892461),(788,32644945066118975328665614),(790,85768350162971),(793,14351864145614343323654),(794,14698127502),(795,14499438098204019736582),(796,14315123789751604543522),(797,14942159955973048975366),(798,15089733908562725388294),(799,15089887040847405711394),(801,3187019),(802,3481969),(803,34759975017706603634155542),(804,3547451),(805,3408000),(806,14499591230488700059682),(807,3350797),(810,3506304),(812,3186967),(813,8929278101547080138926),(816,1558296054712647709),(818,14647165183078376472610),(819,9298276025712023183453),(820,14499591248083033849922),(821,3187043),(822,3187015),(823,3473536),(824,411078048925814595148352666896638757109794),(825,70372099964954),(826,16980050077),(829,11437765008663691845682),(831,3547439),(833,576511335945814045),(834,8634112112688173015079),(835,576524531696156754),(836,96768767647783),(837,599233709660893490676788232239),(840,3547447),(841,32040223946947669726396443),(843,1974445),(844,125908511481958),(847,927841585306451985),(848,563016481593065532),(849,70372771119130),(850,80273610948709),(851,563012083009732650),(852,4237642543515028428393852329292736486841876514),(853,14942313105852063088706),(854,1035908187906162790),(855,1089951383434608754),(856,1080944184179867760),(857,8892019777293851410572),(858,702641815480746012),(862,576519580202450991),(863,4722830383871055749134),(864,3514703),(865,3187027),(867,1116972981198831736),(868,819754100106993718),(869,927841586380546102),(870,819741454247182390),(871,38689205305894383349137437),(873,3514711),(877,3416411),(878,1630361895557480459),(879,1080963972637048849),(880,3514715),(881,916177787583101432530488442964),(882,1053922586415644778),(884,131955221250102),(885,819734303528837174),(886,3514721),(887,563003285842886688),(888,977398781045178520),(889,125903880405126),(892,3449191),(893,576514084724908058),(894,819733754846912566),(896,1080992560543703119),(897,129206508961931),(898,2973999),(899,3481963),(902,1080992567254663265),(903,16174776465),(905,819733753772818478),(906,15705358563),(908,7140022271288023457899419850735648),(909,9150404798711757217846),(910,96218408689806),(911,29922832695026112912244742),(912,3449203),(918,1414199008578387997),(920,576523978249003034),(921,118761685901447),(922,1040449725315760270),(924,58491143595840572172175143684769849376),(926,14020102025498287898653),(928,131953610326070),(929,133049564938337),(930,127007485706375),(932,576509136654090262),(934,9187505471139035340972),(935,1121528813870399670),(938,222108463186019),(939,12617949337),(941,2454431560583041301546289728946210),(943,1558298803491651613),(955,684627416971264024),(961,11745239063),(964,1089999768187879590),(973,16443179189),(974,783712107270357025),(979,1085493966248730794),(990,100067437764751),(991,1053942371987087403),(993,129757943210096),(994,133048558297105),(995,963870386151424146),(996,103367400792108542938767439),(998,927821796849270862),(999,108202661326189092844003375),(1000,117659825176662),(1002,981864992377716826),(1004,98964368785454),(1007,136905372786861),(1009,76473708761179824573751496),(1011,1163291),(1013,221199),(1015,981904030141407378),(1016,576519579531337754),(1017,1053962173465329862),(1018,138550546104444),(1020,8486322025257252274310),(1021,127007485976711),(1022,188431),(1023,1121528813870096557),(1024,103915459846280),(1026,119861331779735),(1027,12147990681),(1028,11611119761),(1029,12349513885),(1030,103916063924278),(1033,819734856371650614),(1049,4722884447410435317786),(1052,623994626214584622525451575444),(1056,1135039612953886924),(1057,12081004640),(1059,11585118287072999104541),(1063,13355827335),(1065,16617114724944771795730637837180223498),(1067,120956816359563),(1070,287236849531992806552810938410),(1081,9187527987483609186358),(1082,2150183032896596138257680794451978),(1084,69823804979453883109982342),(1085,172630640795674),(1089,4722911482202137485337),(1119,100953829351488370453856270),(1136,196819561537571),(1137,101716369547318),(1138,16174776493),(1139,2941231),(1140,4243021383720855978010),(1141,1117019159009239136),(1142,1117019161626460249),(1143,1117024659184681049),(1144,3449209),(1145,8412692696941886718105),(1146,35063091929836598136856605),(1147,117570471080877648846643206),(1148,1040455773166624934),(1149,8707682954689777508406),(1150,1080990364070625377),(1151,4722830402015615115286),(1152,3481959),(1153,819741453911638070),(1154,84672664125494),(1155,104580053358461655569883162),(1157,127008023109834),(1158,1053921485226066017),(1159,13892804747),(1160,11142297321521979711530),(1161,9150233641035196211287),(1162,576490992228941846),(1163,7651278944),(1164,8855419025868775497821),(1165,576523977913352218),(1166,13892788359),(1167,9150269686871960772624),(1168,1360145914559586318),(1170,136355079839911),(1171,37783101309053560886108186),(1172,1135043461982617785),(1173,199027308986435),(1175,101717040849042),(1176,14429659278),(1177,14429667481),(1178,73148645739434988827697190),(1179,13892968602),(1180,119856432029786),(1181,14429569159),(1182,3449143),(1183,119857237680263),(1184,3416379),(1185,1134987379708313724),(1186,80273610948704),(1188,138550814605468),(1189,5608458770086332391440),(1190,981863339888590894),(1191,916146359274931756155043266610),(1192,927836641531142240),(1193,3481903),(1194,657604169670991889),(1195,12349464721),(1196,96216864923744),(1197,921139219441970303187357696050),(1198,12618009843414642122777),(1199,1950085030084952078),(1201,3449175),(1202,819735405792378934),(1203,13892968595),(1207,16979976365),(1208,1117010367546597430),(1209,3416445),(1210,1121530462063755417),(1211,113811198787734),(1212,13892796555),(1216,14315123807345938333762),(1217,16980517037),(1218,10336018579),(1219,1089984369185931361),(1221,14430003350),(1225,14698602643),(1226,963870386017198219),(1228,127008023109774),(1229,1896072624640409638),(1230,16913465473),(1231,16644964481),(1232,136351656714294),(1233,8486484121853924925523),(1235,15503745190),(1236,13208413754460270542886),(1238,136354877939814),(1239,118211795427475),(1241,16711983288),(1242,138553096110173),(1243,16174678121),(1245,11585118287070046167066),(1246,1116994424628682904),(1247,1035927976296177703),(1249,16174678125),(1250,132506721296433),(1253,1080983767000817754),(1254,1695939),(1256,8486484158686758821927),(1257,10537320595),(1258,1135011022362738844),(1259,981902926401323098),(1260,13872496542763753201720),(1261,125357010428043),(1265,1400645325454360590),(1266,1121528813870399654),(1267,12215279762),(1268,2028404384168011861222355525255174),(1269,13872496542762679066649),(1270,1414199006162493482),(1271,3416435),(1272,1360145914492403726),(1274,55617118538808251510825103),(1276,136905372786863),(1278,13651153631026661179442),(1279,981868841540862042),(1280,1090003058870198289),(1282,1228815),(1283,15503843463),(1286,1049465171377447046),(1288,13893189767),(1291,13892763783),(1293,131947838431249),(1294,16175161517),(1295,8486470663288824971398),(1296,131955220938849),(1297,13893197963),(1298,1360165705768886314),(1299,1666395090623021111),(1301,10537255051),(1307,3416427),(1308,34760602292582298771972143),(1314,16174743697),(1316,11208343687),(1319,8412710711340798935190),(1321,118761685573767),(1322,118211594494102),(1323,968356942811578464),(1325,113259362263119),(1326,100616455241779),(1328,14161199251),(1329,12013715603),(1334,1035947225669820618),(1338,1482928),(1341,1116996073896181912),(1342,10335953035),(1343,136905573728361),(1344,125356406571179),(1345,1507501),(1346,221207),(1347,1812127759),(1348,125907906732129),(1351,1053955570086527073),(1355,1053938531213467790),(1356,563003285842837578),(1357,2028466290842674116885172300431366),(1358,8523413684433464967302),(1359,8929206035155875692742),(1360,13356005721448725102666),(1361,16617317566374386972359879544117739526),(1363,129204361674891),(1365,1040449725517127830),(1366,12765709902292852490266),(1367,13892763793),(1369,131956831207503),(1370,123314123386402266375880770),(1376,12618469225971206258775),(1381,131956832059494),(1383,466993),(1387,1089968428347703312),(1388,2515308503280075497729613917339700),(1389,13208413754460270772294),(1397,7302553858654636807934968194465862),(1398,1026919682899566764),(1399,11745304711),(1401,14698094739),(1402,1040450275608510671),(1403,136905372827879),(1404,1228827),(1405,1228939),(1407,131957033582792),(1408,8855364977177434046561),(1409,7158129430352400441490),(1412,1080949682140356636),(1414,1134992874514653275),(1419,1080983771161567322),(1421,499761),(1422,9298140877039728304144),(1424,9150287705671201398812),(1425,1540153),(1427,96768768712870),(1428,11745468582),(1429,810745249437327439),(1430,981897978934050843),(1431,12617908281),(1432,1035927981665935530),(1434,8043483057952845250653),(1436,14462751814677760114728),(1437,1080977169931051024),(1439,1080992560543703057),(1440,968374534997622918),(1441,1163287),(1442,1507389),(1443,1121524962492252266),(1445,1085496718383251629),(1446,136903694680181),(1447,3039579),(1449,1540145),(1455,1135026963334570077),(1456,127008760471591),(1458,1044962122311057582),(1459,1693423836756484184),(1460,118761685926041),(1461,9335079443521531822237),(1462,9298248963432396005392),(1464,1666456664415027250),(1465,16175169681),(1467,684626315781611544),(1468,16175136913),(1469,16174424169),(1470,1040450275608486038),(1472,136905572950073),(1473,2028466291749516073564784185065478),(1475,927825092631789585),(1476,16711549081),(1477,1425454),(1480,1612416766616059942),(1482,16711647413),(1485,38689869442725882091987023),(1486,98967590502428),(1489,13097638680886774136866),(1490,129206509478086),(1491,13892796561),(1492,13892722715),(1493,131948912173073),(1495,16107815056),(1496,1053955569616691217),(1497,96768768532615),(1498,1044962122311327951),(1499,1121530463741853880),(1506,14429692051),(1510,136353804386393),(1511,84122774093878),(1516,1089954680358510679),(1517,1080947479962837016),(1518,139100570378413),(1519,1135039609933529244),(1521,1085467577835462710),(1522,819754100107386934),(1523,14020088508102268911676),(1524,10268844167),(1525,927827294809759772),(1526,1085496164869333158),(1530,1058457524674879630),(1531,1035907085978312783),(1533,16175112368),(1537,12282208403),(1545,11745280145),(1546,1121530463808970936),(1548,13355924648408021327914),(1549,125356406571175),(1554,126455918198886),(1555,136351522848888),(1560,1117020814585495727),(1561,15235186860),(1565,9150404784419448447030),(1570,1396179110161997846),(1572,98967590469656),(1573,128654941454442),(1575,113261778665550),(1576,8486430115490425069607),(1579,9187564043226314096814),(1580,1950117465745121294),(1581,886437909709385194021698543663),(1582,9150620988537844391975),(1583,47153494062834282639663137),(1584,68915413320605305875996705),(1585,702645114417979425),(1586,13651108582381641228307),(1587,2028471242602572963435951522136070),(1591,1396219246295834662),(1593,91282533493058971835424782),(1594,13356005721448725102639),(1595,12617900177),(1596,12617883793),(1601,123617129618052973334986786),(1602,10537345171),(1603,11745312913),(1605,1914089222441812010),(1606,8523413693231168536719),(1607,10537279627),(1611,131953476337776),(1612,13651108582384393183287),(1613,1396207703235690551),(1614,16174776495),(1618,8633783376859517468778),(1621,9298212975316300472413),(1622,109420847483397865003073583),(1624,136905506881717),(1627,14942272563556993163270),(1629,4243192534800011706394),(1632,108203104088588605979025455),(1633,7505387856700126030734667175772187),(1634,1053910490579599466),(1636,139104865460344),(1637,777502516148493557004636192815),(1638,927820692840521743),(1641,1080992560945946667),(1642,16980025497),(1645,1080994214576504976),(1647,119858848432218),(1650,1080962878158938191),(1652,6641602571443454615585),(1653,16979959953),(1657,125903745982561),(1660,98967925956720),(1661,7600761203479598972961),(1662,76170370100764090078830625),(1664,8855139800492855271457),(1665,8855139800491848491041),(1672,9298140877040802078813)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2253970 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14cc3a6848d1661 0x4e0098bfb001e 0xa6c6478bc50d5d 0xfa613f816c839b) (w 0x32b2246c7431145 0x14d431d887b0dea 0x6040a3867304ae 0x6fc0dc807700f2)) (q (w 0x1fb426482bd0446 0x3c41588b510a2 0x1894324867f03d6 0x178a03cc66f0e0e) (w 0xe8c182850f838e 0x189433f8223044a 0xaac18282968a4b 0x8cc180830305b6))) (q (q (w 0xc1631286910a4a 0x149653a82cb0605 0xc1229dc75f0f6d 0xcb423f83c300ee) (w 0x112c07b8749085a 0x22d4428812f11b2 0x1b4c08f800f1056 0x19d2216c6550dda)) (q (w 0x12843db89830926 0x236407e80f70f26 0x3c415812f085a 0x10b632a86ed023e) (w 0x49c0e08a071189 0xbfc1558493052e 0x3cc069862105d6 0x24467581830302)))) (q (q (q (w 0x10b446987c50eda 0x20ac40786250d22 0x228c2468893001e 0x1882216c41f10da) (w 0x18641cf852704d2 0xbfc16d82130b6a 0x111446c8b890592 0x25cc2248bd90896)) (q (w 0x127c428864b0dde 0x10b446d839f9146 0x10b608f848d1126 0x7a40f5835b10e9) (w 0x176c37d85810d06 0x1edc46284a1079e 0x1abc0a38c8501a2 0x44403b809702fe))) (q (q (w 0x20ac45a8931123a 0x154e436811f001e 0x46c3db814d120d 0x7f439986af178a) (w 0x110c30088db093e 0x15be32a86e11102 0x15bc377860111b5 0x15be43688cd023e)) (q (w 0x1bec3f8825707d9 0x1b8445a814d020a 0x145c50043ed8caa 0x7341c8876d0c42) (w 0x115446c83ed0f6e 0x3c415845d08b6 0xfb644987931102 0x8cc488842b1189))))) (q (q (q (q (w 0x12843db82f10602 0xfb437785db11b6 0x15bc2a081eb09d2 0x3c41586250cfe) (w 0x22042a9886d023e 0x1234407842d1126 0xf2406343ed9146 0x22d425081050bb6)) (q (w 0x31e32a83c70dc2 0x7361d881cd130d 0x31c1da80c30609 0x5342508683020a) (w 0x214408f81cd0f6e 0x1b84007882b116a 0x2a8a063c8810caa 0xcdc1db830502a2))) (q (q (w 0x3f44ae84c70792 0x22d442887ed0f26 0x1954369800f1056 0x29120e6c8a3018e) (w 0x261c4698ceb0926 0x236c0e683b10796 0xfb4063811f073e 0x203c449848d1146)) (q (w 0xec57986ae818f 0x29d4310880106d2 0x234c1a0824d0e1e 0xec406383cb130e) (w 0x1824063411f9146 0x8ec2468078839b 0x1dc1e788c480f3 0x51c165818118ae)))) (q (q (q (w 0x29d418182db02ea 0x13a4007882b0602 0x8cc40788cd03d6 0x73445187430252) (w 0xcb44ae88808477 0x6dc462851b11f2 0x254c11d8935057a 0x1d0c2ab866f12c6)) (q (w 0x13a4007882b1146 0x47c43681cd119a 0x1e4469423b901e 0x203c0e688cd0476) (w 0x26ec30188da80f3 0x192c0a387b71282 0x24424681810c6a 0x31c40781cd119a))) (q (q (w 0x1e43b6811f10da 0x2bcc0ee86ae80f3 0x1e43c980c7123a 0x2ad203cc11f10da) (w 0xf1c0a185db0936 0x47e04a8a2a818f 0x50e46983d915ad 0x15340f18ad70459)) (q (w 0x1db404983c106e2 0xac414b41cd80f2 0x1e412281428477 0x8443a683028287) (w 0x22dc1b385911662 0x732108c00f00f2 0xf045fa88cd0ab6 0x234c1e5886d0126)))))) (q (q (q (q (q (w 0x1c1c03c876d0422 0x7360a187430cde 0x16445988a750225 0x7341ec88d306ce) (w 0x736007814300f2 0x180c404853b1125 0x5e41e083710c42 0xf64436876d0126)) (q (w 0x236c09788d30796 0x192c36d8079039a 0x86c31041798e86 0x16444c38a750e1e) (w 0x50c43683cb11a6 0x112c3c18748839b 0x26a446283471102 0xcb4492859311a6))) (q (q (w 0x24c11783c3036e 0x1d0c2ab86f900f2 0x7340bc88d90286 0x234c61885928423) (w 0x734108876d07b2 0x228c03c814302f2 0xb1c09f82fe80f3 0x3c607881808287)) (q (w 0x1e20bcc60500f1 0x8462dd81cd8c0e 0xdca165c2e50d41 0x11fc25b43738b76) (w 0x16ec12c86a10e62 0x126c24e8980873f 0x323c5e28776876b 0x4bc3c843b78536)))) (q (q (q (w 0xfb631786310f2a 0x2e1a215c6090f11 0x264c31a8777012e 0x1e1c1db87510626) (w 0xa6c4c98776812f 0x1e1c04b8c630682 0x18ac1f68796812f 0xb3c0e9877887db)) (q (w 0x1e5c17283970f02 0xe5e30285ff0f1e 0x1e412c850f0e61 0xe5e007877b072e) (w 0xe5a216c2431605 0x6040c1814701e6 0x12841f68777010a 0xe5e14d87870f0a))) (q (q (w 0xddc39881790f1d 0x1dec387868305b6 0x1e045ed814d001e 0xe5c08d81830122) (w 0x1e1c1f687730942 0x207a04bc0970f0a 0x1e1a1cbc8290c62 0x18c444343ed87da)) (q (w 0x11345bb447f9122 0x3c2b9448d806e 0x1e4407e88288927 0x14c41ec85208a1f) (w 0xea631883a88a77 0x227a2a9c5ff00f1 0x15be0f583a98752 0x1fd22b9c0d3024d))))) (q (q (q (q (w 0x23222c6c8430c56 0x22622cdc89d0c56 0x1d8a2cfc8bd0c56 0x33022d8c7710c56) (w 0x20ba2dac91111ce 0x177e007881f0c56 0x24ba30aca7f0b69 0xbfc007845114c6)) (q (w 0x1144007826488a3 0x26743ff858c84cb 0x16a437885fa88a3 0x244456784ce8b53) (w 0x1a7434d8953127a 0x187e0e0825905a6 0x24f411387fd052d 0x188634e869b12a6))) (q (q (w 0x3cc03b89e3052d 0xb5c0a3817f0302 0x70418182ab0c42 0x18862b785df05b6) (w 0x181c2d488050995 0x4fc65885b70a72 0x84c2c6828505d2 0x187c03c862105f2)) (q (w 0x177c4ce82650ade 0x132e27e871505b6 0x181c3f7880514c1 0xa1465885b712ea) (w 0x2a0c30f858d00f2 0x13f438a84cb0592 0x177c4ce82650ade 0x4fc228426585b6)))) (q (q (q (w 0x2674132859b0a66 0x315c15084e8827f 0x2672132c00f0a66 0x1632150c13f172a) (w 0x4fe150813f11ca 0xa863dd862b0f55 0x48e53a86970245 0xd9629e83650345)) (q (w 0xa1e143858b0c45 0x3324143898309cd 0xa1e09f8171025e 0xbfc4c182c509cd) (w 0xac43234451825e 0x26841f68bcd01fa 0x139a265c00f0002 0x11444c184e785d6))) (q (q (w 0xbbc2734451825e 0xd942de84ca89cf 0x5c4443807909d2 0x18bc22886030bfe) (w 0x138c10e800f050e 0x2712143c13f025e 0xac43458a3906ca 0x3c4d083a90c5e)) (q (w 0x165c22883ed09c6 0xd9609f812f135a 0x215445c8b230735 0xafc43c89ad06ca) (w 0x138c1d48583043a 0x4fc09789a109ce 0x180c2cb84e9001e 0x185c3dc4365827e))))))) (q (q (q (q (q (q (w 0x2f3426581f10c8e 0x26841f6800101fa 0x180c28941f1801e 0x12641b281f10a7b) (w 0x4fc228812f050e 0xa1e2ff813e83e3 0x7c614381f100f1 0x136c11387050a95)) (q (w 0x15bc4d685530382 0x4bc00789a10752 0x1b0445f4227827e 0x15343148709036e) (w 0x165c274853d06ee 0x4bc1d481f10ade 0x4fc2a98227027e 0xc041268114844f))) (q (q (w 0x24ec265428780fa 0x146c54e84510f7a 0xee41e6832d114a 0x3c301851306ee) (w 0x1e412681150752 0x45609785ff09d2 0x4544d685870b69 0x3c4d083a9043a)) (q (w 0x8cc111867d0d82 0xa1c2ff80790ade 0x4fc09784e703e2 0xa1c11385590b22) (w 0x7c409f812f09ce 0x52416e89e8822b 0x1ed431887aa827f 0x52c170871e8293)))) (q (q (q (w 0xaac13786750292 0xa6414a81b9037e 0x4541cb8679127a 0x250416982d9001e) (w 0x52e2b782230cee 0x7c664b86311085 0x89e29f830105de 0x217415585b90c29)) (q (w 0x152c18485850736 0x19dc2778a370a9e 0x178448884db0b6a 0x227431888c2850f) (w 0x120c301847e85bb 0x27bc16c854f0b4a 0x88433b8941146e 0x1e4119856f036e))) (q (q (w 0xb62170c1150bfe 0x250451b89ef1986 0x2184318886a86cb 0x32ec1f180010b7a) (w 0x188c5b58149029a 0x13442a58c190ab2 0x1f9c16c439b801e 0x1dc1cd870b0c92)) (q (w 0x11fc1b286770446 0x1e4119856f0c06 0x2d9429b82e1134e 0x87400785ff09d2) (w 0x4fc0a442e1822a 0x11c18484f10cea 0x152c0c981b90036 0x88416982d90a9e))))) (q (q (q (q (w 0x19fc32487070446 0x7c4392872303f6 0x16e42ea85f10b42 0x13a45b2825905c2) (w 0x87414382dd001e 0x15bc11985ff00f2 0x3cc0a5413f822a 0x53c0c0817f00ee)) (q (w 0x8cc0a3860308fe 0x4542ff807904b2 0xaac5a182948293 0x1e412c82ff00ee) (w 0x254c49e82230bfe 0x52416c869d0d36 0x8cc2b78259027e 0xea418085ff00f2))) (q (q (w 0x4fe08a800f072e 0x7c20a4c61d0bf1 0x4fc17582ef022a 0x14fa09fc115133e) (w 0x89208ac13f022a 0x1b4433f890118b6 0x45209fc1c10daa 0xc8c195414b8c02)) (q (w 0x8860978cb10bae 0xa1e1108a1d0b19 0x221a16ec2c703e1 0x1e6a170c8970c56) (w 0x18ac42d4323858e 0x118c1434365907a 0x13ec0978365022a 0x225c13c8266850f)))) (q (q (q (w 0x18ac47a888684cf 0xbb430482a104ce 0x92403c82fd05b6 0x884195858d0b9e) (w 0x177c08a85390be2 0x13ec2dc812f06ca 0x88600782870002 0x1632133c2491695)) (q (w 0x99c2fe8279858e 0x88609781150442 0x17bc13383230b19 0x88609781150442) (w 0x163409782790f35 0xc9400e4267825e 0x4bc1b2822104ce 0x7413c85f8803b))) (q (q (w 0x96414c4221825e 0x70401c86d50d22 0x7413c8c150b36 0x99e221812f0bbe) (w 0xb82143c6050229 0xa1c03c82670c12 0x1332133c12f022a 0xe4415089b5029a)) (q (w 0xb842cf83390662 0x96414c868f0dc2 0x138a143c5df0382 0x23841968287174a) (w 0xa6434689010a0e 0x166c0e0860904b2 0x163428e85df182a 0x7409782790442)))))) (q (q (q (q (q (w 0x42318179022a 0xd9408a800f04ce 0x99e11084f7025e 0x4942d8807d027d) (w 0xb0c1f18a450a46 0xd942ef800f0002 0x15c422184f70b36 0x181430482e100f2)) (q (w 0x9e460a8221064a 0x4960978115003a 0x141c47083e10581 0x1b6c37c86610912) (w 0x8cc11286770cf2 0x7042cf8a050b22 0xeba09fc14d0bbe 0x138c1c284c300e6))) (q (q (w 0x13044da8a45027e 0x3e407a83910542 0xb84092897507da 0x15c430280790c12) (w 0x30542cd85df022a 0x163428e801d04f2 0x99c0798221025e 0x407e83ec80e7)) (q (w 0x99c039846308de 0x4bc1b285df001e 0x9e42fd822109ee 0x45450e801d025e) (w 0x74300853e803b 0x52c4ce401d822a 0x32745c5401d803a 0x2e2a039c99f003a)))) (q (q (q (w 0x49600e811592de 0x4bc09282dd05fd 0x9140f8407380e6 0xbac177801d1716) (w 0x139c039412580e6 0x4fc0978226827f 0x1ce092807305d6 0x1cc18e82450245)) (q (w 0x14fa091c01d1716 0x1cc00e8b8b048a 0x4fe1168b8a824b 0x48a039c0730a7d) (w 0x4940398b3106ce 0x49600e8b8b001e 0xc0c180820f0e99 0x9145fd81250246))) (q (q (w 0x76039801d1716 0x1ce3ef83990831 0x56a091c18d0eed 0x602092c38d096a) (w 0x52e1808233144a 0x246c12c821f1229 0x1f4628415b803a 0x2e442fe41f18a42)) (q (w 0x886300865a843f 0x1e2113c5d100f1 0x165c27442678b6e 0xa1e2cb83fc84f3) (w 0x17aa150c01d09ad 0x742f642c1803a 0xb7600e85e68587 0x1e2170c59707fd))))) (q (q (q (q (w 0x7430c431d87f2 0xcc600e85888647 0x176a19cc5970c15 0x742f14365803a) (w 0xe5e00e85e8871b 0xc1a1ccc597153d 0x743094307803a 0xea600e852c8737)) (q (w 0x155a1f0c01d0c49 0x7432543ed803a 0xff600e865487f3 0x16721ffc01d0cdd) (w 0x745cd4451803a 0x119e2cb846688ff 0x1a0a206c5970819 0x7434344b5803a))) (q (q (w 0x132e2cb8b6c8987 0x1a8a266c5970ac5 0x742d944d1803a 0x138e00e854689af) (w 0x15aa273c01d0d79 0x7426444e9803a 0x13be00e8b668993 0x15a2278c01d0d7d)) (q (w 0x7437d44fb803a 0x5d600e81748a0f 0x1cc2289c01d0e31 0x165c2074523803a) (w 0x14b600e86ce881f 0x32229bc01d0e71 0x7439e40c9803a 0xe1e00e83868a73)))) (q (q (q (w 0x722067c0cf00f1 0x165c08b41c98b2e 0xf3e00e83ce822f 0x1e229ec01d0b01) (w 0x74419429d853a 0x151e65880788a7f 0x23fa2abc01d1235 0x742e94563803a)) (q (w 0x3de00e80f68ad3 0x105a2b5c01d0e91 0x7400b44178b2e 0x12de00e84b6802f) (w 0x1fc22b7c01d0c4d 0x744414581803a 0x43600e810c8b0b 0x74a03fc01d00fd))) (q (q (w 0x12b403c41d3803a 0xc9e00e8326895b 0x31a18ac5970629 0x97403c40c7803a) (w 0xc1600e830484bb 0xb3218cc31900f1 0x742f242cd803a 0x7600e839e8b0f)) (q (w 0x1e21cfc5970855 0x165c110407380e6 0x88649e83ec80f3 0x25920f1c1e30aad) (w 0x88414c442b9682 0xb9427182d68443 0x148a16bc14d094a 0x7d43fc44e385ca)))))))) (q (q (q (q (q (q (q (w 0xe3204ac003012a 0x136c64541f584b2 0x112c44a458987fe 0x10fc0ce458b910e) (w 0x12413984b68b1b 0x165e1f0864904aa 0x274215cc6010571 0x154c30082790742)) (q (w 0x337a2cdc1b70c06 0x166c5c58bdd19aa 0xa6415582b10f0a 0x1a4440e8259071a) (w 0x180c2a9889507c2 0x1676079800f0b37 0x10942d28a5d0b35 0xcb421f819d0842))) (q (q (w 0x136c06f8adb0886 0x223c13c83a1111a 0x27bc1ff89011122 0x18042a9889507f2) (w 0x1086155859d0c06 0x2072212c51f0c35 0x6dc267859f801e 0xf8434882ab0842)) (q (w 0x1602210c6030aa6 0x335460d45a995f2 0x1e142d48b8b17ba 0x207412c84cf0562) (w 0x223c44581b7001e 0x154c44a83e10d22 0x10842ce86030c02 0x16ce1d0888c8b63)))) (q (q (q (w 0x22444478279084a 0x180444a83ff1202 0x109630185530b62 0x110c211832d0b19) (w 0x136c06f8adb0b4a 0x109414785b30aa6 0xa9c40e859b04b2 0x27bc2ce84210b62)) (q (w 0x22541ff83f91202 0x2244447855304f2 0x16a2153c6030c02 0x2c9c15c442181e6) (w 0xae65c581b70466 0x6144a6808f0481 0x22445c580f3028e 0x3bc2e542418c06))) (q (q (w 0x169420282730186 0x148c2a281ed0b42 0xae419882410aae 0x7c28a851d0842) (w 0x18342678295036e 0x223c3e9883704f2 0x96415385e11122 0xffc32283e10d22)) (q (w 0x18042a983f913de 0x30c07742418c06 0xcc2077c5a512b6 0x1b0c1f542b98636) (w 0x101406187270202 0x16842d2895b01de 0x79c13782b90a8a 0x9642ab852303da))))) (q (q (q (q (w 0xfe44f783ff0c8a 0x9a45ee8cde81df 0x2be407742b98556 0x223c3e988370c1a) (w 0x154c07984fd0bc2 0x337a077c6030c02 0x180c5ee82fd05d6 0xaac07782fd8466)) (q (w 0x27c4543858081df 0x223c14780ef1716 0xf8433f82590c02 0x2482077c6030aa6) (w 0x12416d87eb074e 0xaac324867f0b02 0xaac17e431b87c2 0x15145a282d285fb))) (q (q (w 0x157431f872b12b6 0x2e2c15c82fd0662 0x75c28a851d0636 0xaac0778299036e) (w 0x1f4c13c860d0482 0x1784448888f1112 0x19243488259054e 0x27bc1ff864507c2)) (q (w 0x180c300855307f2 0x16e45db82a681df 0x964077888d129e 0x180c30083f913de) (w 0x11040ce41d78aa6 0x3cc1ed832d0852 0x2e2c60989388483 0x133c14a89d101e6)))) (q (q (q (w 0x1a4407781d70556 0x154c144825907c2 0x180c2cf86031122 0x2abc286811681df) (w 0x45e301809b0aa6 0x3cc08b896f0b59 0x154c12c838d0cf6 0x45e1f6893d0556)) (q (w 0x52617f8aff0291 0x2e2a0ebc29b08f1 0x5842c08061085a 0x60c0c0811b028e) (w 0x46c2d442a78c06 0x21404786b51716 0x1e8c3d98259054e 0xa6c04b81890f3e))) (q (q (w 0x3c300855318c6 0x27c6098bea854f 0x154c12c85811716 0x4f215cc17f028e) (w 0x25bc6308041058a 0x1d9412c85811716 0x9642c040418aa6 0x1046098b8b05fb)) (q (w 0x3340a382b90316 0x5fc02d860302c2 0x176440940418aa6 0xff40c586e10eb2) (w 0x10440e879f0942 0x58406d843d08d2 0x5fc0e4814700b6 0x180c2a989310222)))))) (q (q (q (q (q (w 0x672020c2a7001e 0x1e7c25080410a7e 0x106301881d0aa6 0x165c33f852b0ce1) (w 0xf8406480df0f7e 0x7ec0f988291716 0x154c40388e317c6 0xaac3e088210c02)) (q (w 0x147403c41fb8466 0x31dc06f80c9104a 0x6341f387591052 0x25c41f181fb0ef6) (w 0x180c40e8553033a 0xbfc18082ab105a 0xa6c4b2407985e2 0x1d640fdcbc5191e))) (q (q (w 0x201c36442a7831a 0xb1c03c42b98ef6 0x634153875917ca 0xbc417f83010572) (w 0x2f3c48140418082 0x14fa03ccc8f17d2 0x6242d342a7829a 0x10e18f80428573)) (q (w 0x128418dc6031039 0xae41b2882f074f 0x1e7c40f81890886 0xb2e25582ca87d7) (w 0x238c37e8a451051 0x62c3ac8ceb1262 0xb2c41783a70542 0x11ac41683070dce)))) (q (q (q (w 0x110c40f83eb0ef6 0xe9c3cf43eb8f3e 0x2bcc1a08964874f 0x1dec3ac8be90843) (w 0xd940c484238316 0x10961d3879f0886 0xe9c21282a71039 0x207c1f580010f3e)) (q (w 0xae421185a6874f 0x110c01c881d103e 0x20bc1fe86d30f3e 0xfae1f58001074e) (w 0x2e24557824d0dd1 0x169c3bd818b0eb2 0x1e7c221881f0572 0xe9c1f580f3105e))) (q (q (w 0x20bc165879e87d7 0x207c1f5882d074e 0xe44b183ec874f 0x238c021857c87d7) (w 0x18040b88301042e 0x3242dc851d0c46 0xbc417f82ab0736 0x9d431144238886)) (q (w 0x1096406830084eb 0x1e7c214c189103d 0x205c4118b6b085b 0x20641a1833a88f3) (w 0x117406f88250796 0x2f944148391105a 0xbc4180870f0556 0x6243ac879f0cea))))) (q (q (q (q (w 0x1dec40f8479031a 0xbfc1758be48687 0x11e667588e30606 0x1d64295c18b103d) (w 0x15761a184790a8b 0x19d447189830dbd 0x15743cf881f0686 0x5ec045816a8b1b)) (q (w 0x2d40358bce82d7 0x214482417b82fa 0xf40b586cd02f6 0x1d64411881716d6) (w 0xd0c2ae879f0b1a 0x11e4216877a807b 0x18041d6857c82d7 0xa0413f862302ee))) (q (q (w 0x19d4180870f17ca 0x5ac01e82f119d6 0x5cc0a3804082d7 0x238c3008215104e) (w 0xc0440f818d0ef6 0x1d6401e82f10cea 0x14ac3cf403d82d6 0xf60b58759007a)) (q (w 0x1ba2020c45102f1 0x86c09a8591155e 0xc0c18088e31002 0x534020830e826b) (w 0xf8439d86e10c92 0x90c3fb830707fa 0x207c2558135049a 0x2fa4210881d0f3e)))) (q (q (q (w 0x1dea020c03d105e 0x15143cf80410852 0x4ec05d40418f3e 0x2ea09dc303026b) (w 0x2f3c09e40bb97ca 0x5ac0b2817a82d7 0x59602080b500d6 0x5ce042808b12c9)) (q (w 0x5ae0b2808502d5 0x5940b580e502e5 0xb1405d41658082 0x59402088e300de) (w 0x5cc36689848177 0x59605d803b0082 0xec02086cd0301 0x259205dc1650176))) (q (q (w 0x321448e86cd12f2 0x1d6440f869f0082 0x109402040bb8176 0x1d645f2842482cb) (w 0x1dec40f8041031a 0x1d1423b416b8176 0x206441281810306 0x2f341e580df0dfa)) (q (w 0xaac1c8882d03f6 0x20a4020816b1016 0x1dec0c68759049a 0x10640f81650176) (w 0x227205dc4df0ad1 0xf8c25b40df857a 0x5ae316888682cb 0x193417185670645))))))) (q (q (q (q (q (q (w 0x8c19f86b70cd2 0x512011c1d906b2 0xe3201dc33d0076 0x9643c2853f150a) (w 0x29c49041458556 0x19d40a2803c82e7 0x185c0fa4145801e 0x514007803d01fa)) (q (w 0x51624c84bb0052 0x9641c680f3149d 0x12fc647829b0de6 0x12ec25e8bc5050e) (w 0x25120bdc6750556 0x24ec0c1817d882a 0x293c247817c83f7 0x2f1414384bf03f6))) (q (q (w 0xf40bd84bb097a 0x1d920bec145001e 0xa1e44d878b031a 0x28ac02a83e901e1) (w 0x5ec143817d02aa 0xbc40a28bc50cea 0x295a02ac00f007a 0xaac1c641458236)) (q (w 0xf40bdc2eb05fe 0x5f612c8ce9001e 0xe1a187c02901fa 0xc1416d812b0e1e) (w 0x1dc047879d09a2 0x5fc0c18259028e 0x1e843d6811b155e 0x3cc0be412b8312)))) (q (q (q (w 0x4ac35a80850306 0x33ac007803d0536 0xf424c830f0312 0x4ae02a8ceb001e) (w 0x3f412c817b1085 0x33ac007803d0052 0x264c4a2417b8256 0xc9a0bec29b0682)) (q (w 0x2abc0bf81470c02 0xc3e0be8887028a 0xf43ce815b0609 0x56e41d8899001e) (w 0x3cc0ad82430459 0x6040c1814700c2 0x4ac0bd830f010a 0x33a2095c0550932))) (q (q (w 0x2abc1c3417b85d6 0xe3416380f3179a 0xbfc38782ab1892 0x25c12c817b0f0e) (w 0x1264675812b0f0e 0x4ae02a800f007a 0x1d8c3c381870f55 0x15602a812b18c6)) (q (w 0xa430182a7110d 0x227a095c7ab0932 0xb143ec860105fa 0xbac421417b8c1a) (w 0x5ec17f82ef054f 0x4ac088817f028e 0x4ae007803d00aa 0x5ee2d6818b1739))))) (q (q (q (q (w 0x4ac17f82ef05d6 0x5fc0798c44861f 0x1da2193c3e10d22 0x9642c087b30316) (w 0x18045c58327028e 0xaac162817b12de 0x3c01e812b061e 0x2f942b2403d80aa)) (q (w 0x11c416488070606 0x1624412890b08e6 0x182441387bf0ab6 0x160c3fb8325063e) (w 0x4ae1c183a7105e 0xc3e62b890b0215 0x49424b815912c9 0x9e418781a70866))) (q (q (w 0xe0c1de8a110c12 0x208c40b831f0972 0xfbc16e41a7874e 0x205c231882d1876) (w 0x23c430684431046 0x1efc274430f87da 0x20941878a6d06e2 0x8740d38609104e)) (q (w 0x1aac37f83a8834f 0x129c47882dd06ba 0x30ec1b283ed073a 0x208427e8c57105a) (w 0x207c2218041102a 0x69c187c2791052 0x69e10e88290c12 0x1d64046826312c9)))) (q (q (q (w 0xcac205812507b2 0x12641d388171046 0x104221881f06ca 0x15240f6837e824b) (w 0x98e41282a30b12 0x209c2ad847b024a 0x190c1fc8a370c12 0xe7425383d31302)) (q (w 0xec4221804106ca 0x49640a8821103e 0x190c2ad8263104d 0x13415a89811052) (w 0x2054410832106aa 0x209c40c860d102e 0x27c209404d84f2 0x210429988730546))) (q (q (w 0x49441481a70fee 0xe7440c8609009a 0xfe451b83ed0df2 0x20741b284a70c1a) (w 0x104221881f0dde 0x2bac30482a2809b 0x1be44108825066a 0xf241e5800107da)) (q (w 0x9341b34125903e 0x208c23185e1024a 0x20a4377881d102e 0x1bfc1e687590796) (w 0x208402683c90d56 0xd941ce84a7102a 0x13640f84430082 0x72c3e483df0961)))))) (q (q (q (q (q (w 0xaa440a8821104a 0xf24414860104f2 0x58c22183b10796 0x11bc1ce881f074e) (w 0x208c40b84630002 0x4bc4174125905e 0x2b043f941cb809a 0x302131c60301de)) (q (w 0x98c304881d038a 0x72c41483d90eb2 0x205c41184630002 0x1340928819105e) (w 0x207c1b283ed12c6 0x130a026c0410886 0xcca092c3df0812 0x15bc3ad41c586ba))) (q (q (w 0x17742d082dd04d6 0x4940e284b11876 0x1f0441088250546 0xe741d38163102a) (w 0x207c221804106ca 0xfb439086f911e2 0x209c41683f912e6 0xdcc13782b6824b)) (q (w 0x1aac34a86ff0752 0x177416e835d03be 0x205441084a71876 0x20b41ce881f0886) (w 0x72e1f18598838b 0x16f4114809311f5 0x242c47c8999074a 0x13f440c81cb0002)))) (q (q (q (w 0x1d642bb8b7283bf 0x77c1e583cd1052 0x127c1da882f0cda 0x258c13c88151042) (w 0x110c40f836507da 0x180c41741df8082 0x71409484748453 0x14744138279176a)) (q (w 0x30ec40e82dd0c12 0xd9440c84fd0dde 0x23c440f84430082 0x98e026882d07da) (w 0x20bc135c423074d 0x207c41683650932 0x13413184430082 0xd9424c826a84c7))) (q (q (w 0x1bbc417804d105a 0x104221881d103e 0x98c304812484d7 0x134135847b0762) (w 0xf3403c8758824b 0x23cc00081251032 0xe9c40f8823102e 0x10d41eb842a824b)) (q (w 0x2f1431a817f0626 0x12640ab812508ea 0x1042218365009a 0x136135881f074e) (w 0x168c26882730b95 0x1964081825b029e 0xd5c35589810e52 0xf8c060849b0042))))) (q (q (q (q (w 0x1c844b1836507d6 0x1784094831b07da 0x110c000810b08e6 0x207c02088151042) (w 0x20bc1ca8325063e 0x1e41d34021809a 0x77a03cc04d0086 0xf5441487e30c02)) (q (w 0x208c03c875907b2 0x1e6026831f103e 0x126c390847d00b1 0xd941f6856907aa) (w 0x10440a88210546 0x16f434f4059904e 0x1fdc13c87bf00b2 0x178441783950c02))) (q (q (w 0x9d4179827080b3 0x20a4081c24b0aee 0xc7c40f88170796 0x49602683a7097e) (w 0x12fc18f88170205 0x77c15185688207 0xdc41c288270f7e 0x16220efc7f7009a)) (q (w 0x15642ba88270f7e 0x77c48583af104a 0x2064081882907a6 0x1643ac8071024a) (w 0x8a440e80790886 0x20bc1d384bf0042 0x8640f804d0fee 0x10c09484db0389)))) (q (q (q (w 0xd7418b86c50dc6 0x208441688f105ba 0xfb43908815072a 0x1bbc61d8365094e) (w 0x107c0208443103e 0x209a021c04d0216 0x1bbc40e80430c12 0x8440f80410886)) (q (w 0x13409586ca8087 0x84377881d0c1a 0x16640f84430082 0x2074304830f0545) (w 0x110c010881f0dde 0x209203cc0590082 0x1784413830f0c1e 0xfb439086f90086))) (q (q (w 0x1bfc03c83f9146e 0xf2418b86c50952 0x1fdc02c81a71032 0x129c41086ef103a) (w 0x207c020844306ca 0x205402683950042 0xe242b883ae8087 0xf343ac80710086)) (q (w 0x16441481a71032 0x1bbc1b2881d0932 0x207c1d380410886 0x8601087f7009a) (w 0x2f1421540438136 0x841d38043023e 0x2f3c36681848087 0x11cc08f8aef0e26))))))))) (q (q (q (q (q (q (q (q (w 0xc7c40f83a70086 0x8410e804d064a 0x29d41268d028043 0x210c4a888a08087) (w 0x16639083ec809b 0x964267868905a5 0x40e29687b480f3 0x131a085c94b0ec5)) (q (w 0x199c452412587c6 0x61621883fc8257 0x12da0d3c4a505e9 0xf8c291853f0c22) (w 0x25cc1fc41c584b2 0x156c2c441df97ce 0x92e34c8a888453 0x145417881b718dd))) (q (q (w 0x65408288ab0f5e 0x96434887210db6 0xfb41fc88af07c6 0x1804077855307c2) (w 0x13dc27a87d102e2 0x6cc00781b11046 0xf6408b82fe832b 0x3c12584fd1046)) (q (w 0x13dc0b888b30366 0x5343d74117832a 0x45c16d82f10a46 0x13dc0b880ef0aa6) (w 0x2e2a077c00f1046 0x16b41198c77057a 0x19fc41183d90602 0x127c0ef82db07c2)))) (q (q (q (w 0x22bc00781cd1116 0x6c407787f502f2 0x31dc67941178366 0xb6c08b88ab16ca) (w 0x127c27b84f503be 0x5e445781cd1116 0x6c407787f5001e 0xaf461241178366)) (q (w 0x8cc1228b8b16ca 0x19fc08b88b317f6 0x208c27b84f507c2 0x22bc0d9800f0362) (w 0x255c679411782f2 0x12a42e341718556 0x136c1e981e70b42 0x222c30488af0452))) (q (q (w 0x20fc3ed84eb093e 0x45c12c80ef0fea 0x30940de83ed0e42 0x13d427b81b70a2a) (w 0x3c41181b30362 0x6a4061863a832b 0x170417181ed0b4a 0x15fc0ef822909b6)) (q (w 0x96441f87db09d6 0xfb4390800f1046 0xa1c55788648187 0xb2422186ef0796) (w 0x222c07985f71366 0x65406188af0c12 0x6dc28a8c25037a 0x133c00f84f509ee))))) (q (q (q (q (w 0x1a444118171188a 0x1fd4007811707c2 0x7e0d981b101de 0x7c45d84cd13b1) (w 0x133c0db8515184a 0x208c27b84f502e2 0x45c183872f01de 0x3c0d883e10d22)) (q (w 0x9044fe401f8366 0xa6415584b31352 0x2d9461281c1099e 0x13dc27a801f1716) (w 0x45c12c80ef0fea 0x1be41f086911046 0x3c0d883ed0e42 0x13e427b87c30366))) (q (q (w 0xaac16d8078803f 0x148c0e38c4480f3 0x226a061c3e10d22 0x8e446e401f803e) (w 0xf6c079818481df 0x35c1b68126822f 0xe0c1fd4127801e 0x11b40a24171864a)) (q (w 0x2a644a141958872 0x48406b83db13ae 0xdc42a9819508da 0x124421a84390732) (w 0x288c1c94195824e 0x12440ca83250363 0x2a643008942832b 0xe2c1c7814513ae)))) (q (q (q (w 0xf6c0938121032a 0x5e2093c37101ae 0x44406b838b05c2 0x5c40d84195824e) (w 0x65406b81270222 0x9644fe40d78922 0x41968116824f 0x35c1de800f0872)) (q (w 0x5e438a82668003 0x45e00f89da81af 0x5c600f81f315d9 0x13241f081f112bd) (w 0x6c613f8838832b 0x420d9c01f0655 0x7c0064011803e 0x1e00f8006801b))) (q (q (w 0x2bb20dec01f08c5 0x7c52741c7803e 0x7b600f8a8083bf 0x6d20f7c01f03dd) (w 0x7c3a641b5803e 0x8a600f841883e3 0x1ca11cc01f0a09 0x7c01d4073803e)) (q (w 0xee0e781b0803f 0x221c27382590399 0x3c40f82d705ca 0x39c50381ac8363) (w 0xbf20d6c24d1456 0x6c445385530fce 0x1f443081ad0f56 0x19244df822300ee)))))) (q (q (q (q (q (w 0x1324370873b0cfe 0x7ac1fe830707c2 0x9245c587631086 0x20f41198245049a) (w 0x1f6007881f113e 0x74a0d6c0fd0475 0x71a0d8c2db028e 0x73e28b81c794ea)) (q (w 0x1f418082610b21 0x296a03ec07d0606 0x7e211dc861011e 0x2a5a0fcc22d04f6) (w 0x207c1f6893d1936 0x2564450422d801e 0x2282116c07d045a 0x8b449b807d0476))) (q (q (w 0xbfa116c22d0302 0x8b41558bdd054e 0x8cc16d85868477 0x906155830305fe) (w 0x14bc18387170e76 0x229411d88a71142 0x142a125c07d045a 0x8fc19888430a3a)) (q (w 0x92c18182ff0466 0x228429783070e2e 0x8b4155823b00fa 0xecc080842e845b) (w 0xf2429e84891706 0xff437086d309a6 0x92e13c874e8477 0xc245c581eb0ad1)))) (q (q (q (w 0x270c4954261861a 0x9142a083f9146e 0x7cc0e3426184c2 0x2bd40008b7c838f) (w 0x914403817083e7 0xc2c1868a2682e3 0x9840bc884884c7 0x16602c826284c3)) (q (w 0x1640bc426184c2 0x2a842a9885884c7 0x98c42483ff0e0e 0x2134186830900b2) (w 0x3c40a405984c2 0x16e45c0405980b2 0x98625b838d07d6 0x486090811b1285))) (q (q (w 0x3a65e2829b01d1 0x235a0f6c20f03d9 0x98e37783651a22 0x126c56c426b891a) (w 0x2c5a137c059093a 0x319a139c3650942 0x135c242848b008e 0xf8c22784471536)) (q (w 0x23dc36b404780b2 0x2a6c23083b90916 0xf34085427580b2 0x1644294017802e) (w 0x9ee4048c968217 0xb6c1ff89530295 0x57430488cb09ce 0x3c41482591716))))) (q (q (q (q (w 0x18240e68b8b19a6 0x8340db82208297 0x2c4bb809f01e6 0x9640a5815d0c12) (w 0x2244144221839a 0x2260ae814b0442 0xbfa110c2c5192d 0x3cc1c682ab0472)) (q (w 0x20a412c815d02fe 0x2282143c1cd0a12 0xbac43f886b002e 0xbfc181823f192e) (w 0x321c079838d0556 0x2240ae817f1326 0x1424414825915e6 0x1daa00bc287039a))) (q (q (w 0x1ed400b8187190e 0x2bcc3c8815d050e 0x246445040178296 0x2264c28153002e) (w 0x7140ba817919a5 0xb9400b81471122 0x2abc3b5414b9716 0xa1e45087b50316)) (q (w 0x1440f583d510e9 0xf3c29e850706ca 0x1dc04f8b8b096a 0x22c455789310ed6) (w 0x51c44888c30762 0x228404487b5002e 0x3440838153050e 0x3c414887f130a)))) (q (q (q (w 0x235c29f855280a3 0x224402889670296 0x54c3da8017028e 0x2240078829130a) (w 0x2cc164814080a3 0x8ec13940d18886 0x22c43f4841f01a2 0x22843da81471122)) (q (w 0x1b0429440d190d6 0x11040bc83fd065a 0x21ac00b80db1122 0x235c30088ca8297) (w 0x148c37082e50bb2 0x34443f814b07fa 0x41c448818300ee 0x1ed400b80cd028e))) (q (q (w 0x3c414898502a6 0x14443588a10112 0x246468082a080a3 0x228401b81028113) (w 0x5c448887f07c6 0x1443c8876b030e 0xf6c5b840cd8f6a 0x2282068caab10f2)) (q (w 0x4b4081cbc50112 0x34429884cf0532 0x1443c880051716 0x1a4418386e704b2) (w 0x20a41fc89ef07c2 0x78c3fc40d1802e 0x25dc04f84f3028e 0x3c002882901a2))))))) (q (q (q (q (q (q (w 0x110c028810281a3 0x34418386e7053a 0xb5c46540d1802e 0x3342a9817911ae) (w 0xf84324873b155e 0xc1c3da83fd0dc2 0x274c00b889101a2 0xdf433580ba819b)) (q (w 0x8d446586390a6a 0x6fc0dc822302f2 0xa5c12983a30382 0x22c43f48c45052a) (w 0xf84348867f1052 0x63413540bb80b2 0x2ec15586751142 0x259c0c08b8b00ee))) (q (q (w 0x22443c88ba70ed6 0x46408d887f002e 0x14406680f301a6 0x228401b80888177) (w 0x1dc1828b8a81a3 0x1ed40a685f312ce 0x3cc458800b0176 0x224406681191052)) (q (w 0x15b205dc059002e 0x1c4455681750412 0x1aac54d81510b9a 0xcdc08588cb19a6) (w 0xf1c0bc83dd065e 0xdc263895d0072 0x1e4445887e91142 0xff437086d310d6)))) (q (q (q (w 0x21fc28783ff0e0e 0x321c5c580590512 0x22440a980bb017a 0xe60288bc5002e) (w 0x21ac01c8bab0ed5 0x300c41440398176 0x19c08240398072 0x224445080d10112)) (q (w 0xdc13940678f6a 0x1b8403340379142 0x46c18383fd0dce 0x1ed44508d01006e) (w 0x14400b80bb0072 0xde0e081ac802f 0x18f201cc0590c75 0x164258405180b2))) (q (q (w 0x22602c831680cf 0x19a205dc0590d55 0x16431940cd80b2 0x42e02c86368207) (w 0x16ba08cc0590a4d 0x164213414b80b2 0x82602c836a83c7 0x14d211ac0590951)) (q (w 0x16427d427380b2 0xa2602c8cb6850f 0x31a086c0590219 0x16418240c780b2) (w 0xa9e02c83b4852b 0x2032011c0590045 0x3c4f34059801e 0xad60078a7a8553))))) (q (q (q (q (w 0x11da15bc00f07cd 0x3c15d42d386da 0x2e00580f08577 0x1eaa078c25b0b01) (w 0xb8629788a70a72 0xcc2179c20d1715 0xc1c264871709fe 0xc161bd86dc85eb)) (q (w 0xc26171887b0645 0xc2e3b3818d0f19 0x18e2091c1230029 0x93429241038206) (w 0x1e441e68751061b 0x2924031430f8796 0xbb417485ac862f 0x145428e80c88637))) (q (q (w 0x164c126831a863f 0xaee12682ba8637 0xec17f432198c6 0xee0bc831b056a) (w 0x1dbc48f845d0191 0x117415880c88637 0xec28e831b01d2 0x3c020818d0642)) (q (w 0x2c844da83868077 0x323c14d8b008637 0x1f52190cbc51442 0x323c14d8943093e) (w 0xc6a192cbc5163a 0x7340c4803b0642 0x1c3c2be403b8aa6 0x188c30083ad00ea)))) (q (q (q (w 0x9fc140885702ee 0x19d417881db137a 0x161202ac00f00aa 0x1d63b784cb08ba) (w 0x250c22e85bb0b09 0x1d414d8c8f01d2 0x3c0208bc500aa 0x40a02ac03b031a)) (q (w 0x148c2ab81ff03d2 0x5fc04781471716 0x3e407a81d90306 0x16fc62284cf01e6) (w 0xf841cd80c90d22 0x1e643d687b90562 0xec02a8c631642 0xee00780410312))) (q (q (w 0x1ec434881c1052d 0xd8c5c5873507c2 0x3cc08d86b5059e 0x24414d8aaf0562) (w 0x1040c48c630f72 0x35a02ac03b001e 0xe3443c85b904a2 0x117415881f50736)) (q (w 0x18c0d080f30002 0x3c14d8aaf01d2 0x285a03ac0ed178a 0x1d400ac015082a) (w 0x1040c68bc501da 0xee01d8055001e 0x1a9a02ac9571715 0x7ac2ad86ad05ea)))))) (q (q (q (q (q (w 0x3462587f510f2 0x8cc0078c3319f2 0x3a61218b8b048e 0x3a4113899901ad) (w 0x2752074c1790aa6 0xc0405b821902d2 0x30c2a980e90606 0x408d81470552)) (q (w 0xa6c557818101e6 0x3b400a40e98122 0x1040748c63178a 0x5601d818d001e) (w 0x9ca081c3911655 0x88c0df81b9040a 0x5441688323052e 0xa5439d867f0d22))) (q (q (w 0xc9418383e1071a 0xaac0fa81cd0faa 0xbc44a181030606 0x1dc5c580af05b6) (w 0x5fc0c08c8701e6 0x2f1464786a50722 0x1c3c19040af8536 0x1b940bc852305b6)) (q (w 0xa6c00780410bb2 0xff43708c8f178a 0xc940978ce48207 0x51c0ab87d50206) (w 0x20246478c4f015e 0x3c0208391178a 0xec14d8015031a 0x46c01588008207)))) (q (q (q (w 0x31e4123806d0d6a 0x33ec14d8043173a 0xae0818189002a 0x10e0c18a2b0829) (w 0xe4459d85170b59 0xec0158c63002a 0xf6c29e4015831a 0xee18787808057)) (q (w 0x48a036c09718c5 0x10c5c380ed013a 0x1b45e283b70ea2 0x2f140eb4015802a) (w 0x51450b89448087 0x286a036cbc501da 0x7240bc409780fa 0x5544a281fb012e))) (q (q (w 0x10c3b18bc502ae 0x40e00a806d10c2 0xac445283f30ac9 0x25c0bc81f50556) (w 0x1d8c3c3800f0082 0x51408f80f30086 0x1b4430810302fe 0x249c48b4097802a)) (q (w 0x1eac17284a50a46 0x154a081c16b110e 0x10408188a702b6 0x1c3c450816b001e) (w 0x1e1c3d581870ec6 0x2dc1218b8b002a 0x1e1c3d581870ec6 0x64116411f802a))))) (q (q (q (q (w 0x5f408f40198486 0x60c079818100ae 0x1eac0c38763010a 0x47e00a8787012e) (w 0x210c08182eb114d 0x2dc12682471142 0x15c00c8b8b023e 0x3c02080850302)) (q (w 0x1eac0c3876302fa 0x6600a8787012e 0x40e0bc855301c1 0x227c1728601114d) (w 0x2e2c08182fd0a46 0x5140c18aaf011e 0x1d8c0be816b0032 0x10404b87ab030e))) (q (q (w 0x5600a8787001e 0x311200cc4430bb9 0x6a204bc5dd017e 0x31641f040bf846a) (w 0x2c6c2914103913e 0x68443c86ad09e2 0x1dc48e8b8b001e 0x24cc0a3893100b6)) (q (w 0x47c00380a0823f 0x24cc498805b0022 0x103c66d8622823f 0xbbc4c180b10602) (w 0x77a058c111023e 0x2c4206803d097e 0x444499800f0082 0xf62a9801519aa)))) (q (q (q (w 0x19d40b889550441 0x2c666a896f0b5a 0x2c40b08c5f0a85 0xf44b78aef0022) (w 0x3354499893100b6 0x1804372403d802a 0x442a982590b02 0x304c14d8ceb1716)) (q (w 0x3c0208cd5007a 0x51c498805b0222 0x1b9201ec0151266 0xff437085d902f2) (w 0x73466f849f0163 0x443e68943128a 0xa6c499814700b6 0xa7208fc9310122))) (q (q (w 0x91c10c81ab0276 0x24cc02d811f18f2 0x444498829b1316 0x5164df82e6823f) (w 0x145d7851702c1 0x24cc02d811f0632 0x1c4988111142e 0xbfc0b38086800b)) (q (w 0x24a40158266810f 0x5ec24f80870592 0x67c4a281cd19be 0x16c00881a11286) (w 0x97449981471262 0x14088898b023e 0x282015c015007a 0x35c28884ad1652)))))))) (q (q (q (q (q (w 0x110423580d5019e 0xc7406c829d1292 0x1401581ab190a 0x24cc498805b023e) (w 0x54088898b007a 0x11a401284e48057 0xbfc1418141027a 0xb14088893114ea)) (q (w 0xae0158025802a 0xbdc043816713e9 0xbfc18182131262 0xeba067c9330222) (w 0x4ec05040d58776 0x8ac0db88e881af 0x83c10c80d501ae 0x16c16d82f90436))) (q (q (w 0x4415581471262 0x1040158025019e 0x6cc220843d001e 0x44452a898b135e) (w 0x321449980db0982 0x35e4c9803d002a 0x85411f80d50141 0x35c1808c79042e)) (q (w 0x295422081b30982 0x321400880db135e 0x24cc498805b1326 0x4444c5803d004a) (w 0x12ac4a240d5802a 0x1ad412c82e505aa 0x2d3c4fe40d7828e 0x6421e40d9890e)))) (q (q (q (w 0x251424f80d907b6 0x35c2d587d504b2 0x1b1c4a182ab028e 0xac01280cf0592) (w 0x3540078041007a 0x444499893100b6 0x6401840cf802a 0x138c3dc40198556)) (q (w 0x664a481470032 0x285c14d803d0699 0x35600a8111019e 0x6206bc1c91261) (w 0x24cc0ab89490592 0x33c06a80d71262 0x5401e802b004a 0x32200ac00f0082))) (q (q (w 0x105c2204019936e 0x56424b4025887e 0x110c0f9402b87ee 0x51c16d8522807b) (w 0x7342a98324819f 0xac422e81f506ca 0x2e9c3e680af0d8e 0x115c4b280a3002a)) (q (w 0x444079829b178a 0x2c2057cc8f007e 0x2f140ab87d5028e 0x1d2058c29b191e) (w 0xc9405887cd01d2 0x259405180c30aa6 0x3cc14d8bc508ae 0x55c0a38c8f007e))))) (q (q (q (q (w 0x81c034403f815e 0x7a41bc805302ea 0x3e407a864f00a2 0x14e1fe83c7018e) (w 0xb6c1788523023d 0xedc4038b2b0602 0x58c00a829500a6 0x1a9422b89650146)) (q (w 0xa6c5e28c8f0322 0x23c3e687d51716 0x2abc0a3815700ee 0x323c01f817f0306) (w 0x10c01fc29b178a 0xb344cd83ec8087 0x134c101832280a7 0x52c05d83310352))) (q (q (w 0xb741e985c307a2 0x1c5c39782af055a 0xfe418380c912e6 0x90c48640698896) (w 0x2be189850280eb 0x2c60bf81070839 0x2c40aa81530dc9 0xb420840b197d2)) (q (w 0xba41768c4a805b 0x1bc3ab8c4a818f 0xb409b40d5818e 0x7c65240d7955e) (w 0x35c547401f9506 0x3ac465816d003e 0x2a0c17d8c4b049a 0x1b9200fc0d5018e)))) (q (q (q (w 0x4d405b80b900b6 0x312c12380d502da 0x4e4063801f058a 0x7c1628c4b048e) (w 0x54c0b6401f81aa 0x31c06a801f01ca 0x2de5228700803f 0x5fc065823902d9)) (q (w 0xb40c040b982a6 0x9c0c1402d82fe 0x554372808b016a 0x21a2013c0b9005a) (w 0x291446583cb077e 0xff4369895d065a 0x54014800f104e 0x22c03880af0726))) (q (q (w 0x1e3c013806b0dca 0xf2c011406b803e 0x234465582530a02 0x1c3c2a980c91196) (w 0xe3414b8169119e 0x1ac155802d168e 0x2bc44783eb07ba 0x3f406e88ad0fca)) (q (w 0xf8434883f912e6 0xff436984c712ba 0x3c41380150052 0x9c037801f0f1e) (w 0x47 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14161666199),(2,9298127386035813933170),(3,12081004679),(4,127006680727726),(5,6936786505969716887691),(6,12081004683),(7,183),(8,12081004691),(9,616566985978876820285555712091),(10,1761313),(11,16107331696),(12,1085464275340427320),(14,4612231017210325729335),(15,8633783375759938502753),(16,119309226369078),(17,70727953382700218822959137),(18,8043748798918967836787),(19,1053928634199408746),(20,14362001441),(21,8117553798961654112403),(23,1080992561818869856),(24,118761685377159),(27,93696215596118192817561625),(28,1823976541990764550),(29,9150512902148935393304),(30,127008023109721),(31,118208037265505),(32,12214255649),(33,14429692049),(35,3858193635121068443402515334027711944998404102),(36,1414189110893363247),(38,1080977172347461728),(40,1841990940500246534),(41,164715609238867092016240209018022726516770),(42,12349218862),(44,12684861494),(46,129206508986507),(49,932341339932147846),(50,8671005642625155195053),(51,307039356319764441765379637276),(52,20771641885507237005834917158242762785),(54,118211392807008),(57,1121528813870317682),(58,8633873459844966334561),(60,777520043395941468959732031543),(61,1117010367413059673),(62,16175153248),(63,463914196019830795),(67,55616380678054151785152646),(68,1805998431794724936),(70,127007485730951),(74,1058472368484507787),(75,767587811867935584195201925175),(76,76171182126839191988600874),(77,14429839495),(86,12987070831177367224352),(88,1053928634736320618),(89,1117024663345430617),(91,8633904968549213675599),(93,1824012830304206920),(95,2535548817784198423388617124937762),(96,12618090910408166268998),(97,63225609797654),(99,128655545311338),(100,66527433523256),(102,1769969634775760968),(103,103914251640887),(104,106394327545145124940087408),(110,1053959970750283865),(111,91282385365116349462216751),(112,76170960693846113010843695),(115,99516339609744),(118,13892821131),(119,1135043459901522009),(120,517972784174022675),(123,12987052816778924843040),(125,1035947771532460059),(129,1053895092584439822),(130,1558298803491717149),(132,1080959577744998449),(133,1769933346462318598),(134,1010265462141132823407404638240),(135,16174645294),(137,15906275499),(138,16979959854),(139,12684861579),(140,36272091640008665385730100),(142,9298140911124588765262),(144,1135025313731919996),(145,45944568243219653464956961),(146,103367400765086945107173401),(147,13651153631026661179447),(149,1135043460169924701),(151,16980582641),(159,96768432914478),(161,16712007861),(162,6125857207733420650942277050032175),(164,9335174029561080381624),(175,14698274955),(178,522480784801194034),(181,119857237196827),(183,203417369329699),(184,132502896484505),(185,11142315332072131272721),(186,4026875930),(188,1925234),(189,6641602571442917744673),(194,47834259308566),(202,69520835506133846121111594),(205,614090803558139176332473483398),(206,1753174),(208,124804368777350),(209,74962293200719308108980422),(211,104576695600647841765367834),(212,14905419600110310195234),(213,873793445264703622),(214,11437526309087280939033),(215,13577348635934797389872),(216,103914251575343),(218,98967791960206),(222,1121515618656944322),(226,4612203982418153496602),(227,11812593821),(228,981902925864427635),(229,6937391256114866212516770131591240),(230,1794162),(231,132502963740829),(232,138554572914812),(233,58827899002906),(234,126456052375686),(237,1139547057247461528),(238,14698537099),(241,255045873156951779398740230154),(246,12685050027),(247,98967791714443),(248,1121498023853416620),(249,127008090284239),(250,63225677144086),(251,1396163716931960851),(252,1053939081573154954),(254,15772278923),(260,33853944816845430664527916),(261,128452353101016640017219596),(262,1053938531213361290),(264,120404912840821),(271,108208048306936699987476518),(276,1121528813870022828),(278,15704907872),(284,12684861587),(285,16617317566374689351388726445239181338),(288,114861530230044503286054969),(293,9187564044875917082739),(303,131953744543791),(304,616528899539132577154924429334),(305,623994323392437524115768410144),(306,9187564044875917074606),(307,1099002567986659442),(309,41875550185336266665605622342471049248),(310,1396217599444803639),(311,2515308503280075556285756197109812),(312,100067639132214),(313,30225174861921610354475014),(314,17377065107396725235215872413134773559489896203139951542550534),(315,940910601039015841510602686524),(316,15705333875),(317,1080962877152698480),(323,7707625169460437423101979533148232),(324,1824007879146037254),(326,103366404595866018702090291),(329,1697920285195821078),(330,3689596538561683963918),(334,118761685409906),(335,74962256293707715812933770),(336,1585320401323098144),(337,8634112154473641828406),(338,1035941725963935914),(339,14315123814493904920648),(340,1466514),(345,13356005721448724906026),(346,136352059785368),(347,132501687681040),(348,563003285641076761),(349,9298276038358823272593),(350,11142315362309238030383),(351,14430101639),(352,1693419988130136120),(353,1693419987324829752),(357,563016481593106461),(361,932345188826931254),(363,114860719424487788259270685),(368,114857251103395485110239324),(377,1053933581800390702),(382,517972784711065626),(386,1630361895557521419),(387,413),(388,14020939695027904684058),(389,8486186900221437157409),(390,1117025210954088593),(392,16175136941),(394,1666451723256750181),(395,7637740268269564182666),(399,8523413666837184577592),(400,1080982121894617185),(402,76170370384498013428752400),(404,940906974040069923420387377230),(408,1657386792527921200),(412,138554170359923),(413,13893157009),(418,69518621698681120282239015),(423,8523413693231168536710),(424,7505115550092362133623752429551632),(425,91282754871981364071415822),(434,53332488683552),(435,136905372786864),(436,8892181920626211225745),(438,13892771975),(439,1135039055814991951),(442,37783396502000237560561704),(447,12175256455500821782538),(448,262473514573395310948597170186),(454,30790016974870),(456,16711590045),(459,544983387359035417),(463,1040451923734741107),(464,1117024664487215270),(469,1396146124343263247),(487,463901001343385614),(496,432),(498,76171477306278366437310636),(502,420),(504,14429659163),(506,65893098771551687354810400),(508,416),(510,428),(511,424),(512,1135039612953886923),(525,1360145914559586331),(533,968354193495605302),(535,1540279456911376406),(539,981870491076804751),(552,114860719424487788796141597),(559,109412398870107955571318831),(562,8486434604251209580646),(563,9187460451637516640371),(575,4243215057748501389391),(580,1558296054712582170),(585,9150666027836277719184),(586,13651113095329869389879),(593,1121522761589727334),(598,1040456322922438770),(599,1121522761589374992),(602,50583642390557),(610,563013731606028348),(611,12618009843415447429145),(612,26391433527334),(615,1396179110161997862),(616,4026941466),(622,194620672491619),(623,194621209362531),(624,194621209395299),(627,58827899027503),(631,206716307021912),(632,463901001410535438),(633,127008023109807),(643,53332421484570),(646,126455582449809),(649,871584749913088801011032358944),(651,16174653597),(656,8486322008206566809616),(663,1135039063197065312),(664,8855473083357954695207),(667,7140032177226632345236223594078240),(668,1711436585126035485),(669,72544035498885960404688935),(670,50583642456090),(675,136903694655602),(681,2072690),(683,63225609928730),(689,463919145969901590),(690,131953744789648),(692,58830449360938),(693,48384350666774),(697,7896026203902222459014),(700,103367400792108542871592982),(701,1053962719596781674),(704,58827227914266),(708,517973337956999210),(709,1117012560395837527),(714,11437526291494759424041),(715,517972786523054127),(723,563003285641101341),(734,8523413693780991590574),(740,127006881923177),(742,13355929156955451023407),(748,12765628834750780792858),(750,563016481593032760),(762,1630362445917470767),(804,3547451),(806,14499591230488700059682),(818,14647165183078376472610),(822,3187015),(826,16980050077),(831,3547439),(834,8634112112688173015079),(840,3547447),(841,32040223946947669726396443),(850,80273610948709),(852,4237642543515028428393852329292736486841876514),(854,1035908187906162790),(856,1080944184179867760),(857,8892019777293851410572),(864,3514703),(867,1116972981198831736),(873,3514711),(877,3416411),(880,3514715),(882,1053922586415644778),(884,131955221250102),(885,819734303528837174),(886,3514721),(887,563003285842886688),(892,3449191),(896,1080992560543703119),(897,129206508961931),(902,1080992567254663265),(903,16174776465),(909,9150404798711757217846),(910,96218408689806),(912,3449203),(918,1414199008578387997),(928,131953610326070),(938,222108463186019),(943,1558298803491651613),(979,1085493966248730794),(991,1053942371987087403),(995,963870386151424146),(998,927821796849270862),(999,108202661326189092844003375),(1002,981864992377716826),(1013,221199),(1018,138550546104444),(1021,127007485976711),(1027,12147990681),(1028,11611119761),(1029,12349513885),(1059,11585118287072999104541),(1063,13355827335),(1084,69823804979453883109982342),(1085,172630640795674),(1141,1117019159009239136),(1142,1117019161626460249),(1143,1117024659184681049),(1150,1080990364070625377),(1155,104580053358461655569883162),(1159,13892804747),(1160,11142297321521979711530),(1161,9150233641035196211287),(1166,13892788359),(1168,1360145914559586318),(1176,14429659278),(1177,14429667481),(1179,13892968602),(1181,14429569159),(1183,119857237680263),(1184,3416379),(1185,1134987379708313724),(1186,80273610948704),(1198,12618009843414642122777),(1201,3449175),(1202,819735405792378934),(1203,13892968595),(1208,1117010367546597430),(1209,3416445),(1217,16980517037),(1226,963870386017198219),(1233,8486484121853924925523),(1242,138553096110173),(1246,1116994424628682904),(1247,1035927976296177703),(1253,1080983767000817754),(1254,1695939),(1256,8486484158686758821927),(1266,1121528813870399654),(1269,13872496542762679066649),(1270,1414199006162493482),(1271,3416435),(1272,1360145914492403726),(1276,136905372786863),(1278,13651153631026661179442),(1279,981868841540862042),(1283,15503843463),(1286,1049465171377447046),(1288,13893189767),(1291,13892763783),(1295,8486470663288824971398),(1296,131955220938849),(1307,3416427),(1314,16174743697),(1321,118761685573767),(1338,1482928),(1342,10335953035),(1346,221207),(1355,1053938531213467790),(1356,563003285842837578),(1357,2028466290842674116885172300431366),(1358,8523413684433464967302),(1363,129204361674891),(1366,12765709902292852490266),(1367,13892763793),(1369,131956831207503),(1381,131956832059494),(1399,11745304711),(1401,14698094739),(1403,136905372827879),(1404,1228827),(1405,1228939),(1408,8855364977177434046561),(1412,1080949682140356636),(1414,1134992874514653275),(1419,1080983771161567322),(1421,499761),(1422,9298140877039728304144),(1430,981897978934050843),(1431,12617908281),(1432,1035927981665935530),(1434,8043483057952845250653),(1436,14462751814677760114728),(1439,1080992560543703057),(1443,1121524962492252266),(1446,136903694680181),(1449,1540145),(1455,1135026963334570077),(1456,127008760471591),(1460,118761685926041),(1468,16175136913),(1469,16174424169),(1476,16711549081),(1477,1425454),(1489,13097638680886774136866),(1491,13892796561),(1492,13892722715),(1495,16107815056),(1496,1053955569616691217),(1497,96768768532615),(1506,14429692051),(1510,136353804386393),(1519,1135039609933529244),(1523,14020088508102268911676),(1524,10268844167),(1526,1085496164869333158),(1531,1035907085978312783),(1545,11745280145),(1548,13355924648408021327914),(1554,126455918198886),(1555,136351522848888),(1561,15235186860),(1570,1396179110161997846),(1573,128654941454442),(1576,8486430115490425069607),(1579,9187564043226314096814),(1582,9150620988537844391975),(1583,47153494062834282639663137),(1585,702645114417979425),(1586,13651108582381641228307),(1593,91282533493058971835424782),(1594,13356005721448725102639),(1595,12617900177),(1596,12617883793),(1601,123617129618052973334986786),(1602,10537345171),(1603,11745312913),(1606,8523413693231168536719),(1607,10537279627),(1612,13651108582384393183287),(1621,9298212975316300472413),(1634,1053910490579599466),(1637,777502516148493557004636192815),(1638,927820692840521743),(1642,16980025497),(1647,119858848432218),(1653,16979959953),(1662,76170370100764090078830625)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2253970 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x233c0db85c90191 0x3f41558b47052e 0x3c1f08691104e 0x21a42b188c1016e) (w 0x1bc0118153174e 0x1b4c4ae832d004e 0x1e3c06e80fd07fa 0x3c4138029003e)) (q (w 0x31c17f401f802a 0x9e2e280be8047 0xb146258517167d 0x1da40c6878f0046) (w 0x33ac625401f803e 0xf4c1c0402399aa 0x12d4262840507a2 0x22b446583cb0a7a))) (q (q (w 0x1142bd888f0942 0x1e3c01188d105ca 0x1ecc0c587690312 0x51c02b86b3003e) (w 0x1da404281810306 0x1ecc0c4878f0316 0x51c11d402d803e 0x41c557817f10d2)) (q (w 0x1f945f4802d0dca 0x3c4138029115a 0x1e3c2bd888f002a 0x1ecc0c587690312) (w 0x14e200fc4d5003e 0x23441e583090412 0x22b402280230702 0x15ec447814d0942)))) (q (q (q (w 0x2da4080887c8047 0x1dc5c58a9b052a 0x2abc0c18c1310d2 0x8c37280bd020e) (w 0x41428383db0806 0x1cec37089410ebe 0xd6c18383fd07f2 0x3c41388ad0fca)) (q (w 0x223c0a6844317d2 0xd9405887b30af6 0x223c05887b30942 0x312a011c01f0af6) (w 0x1b92016ccd51306 0xb46558af303ba 0xf6443488cb123a 0x1da400f8365079a))) (q (q (w 0xa1462540238046 0x1b92016c2ff0bf6 0xb2022c05b01b6 0xb245c482ff0426) (w 0x24cc0188044805b 0x112c43e893116d2 0x8c221802d119e 0xfdc08d843c8047)) (q (w 0x294c018820c805b 0x57c37240038006 0x110c06e8003005a 0x90c0e340038046) (w 0x169c1ec87b30ed2 0x180c46888cb003e 0x71c3d9402d8006 0x234401682450b4e))))) (q (q (q (q (w 0xe001801f0c06 0x1bbc66282b10031 0x1e3c0078827003e 0x914465888f0046) (w 0x31dc3b483d91196 0x234425087b305e2 0x223c00f86ef06ca 0x44c59840198006)) (q (w 0x4c1b385470b1e 0x9140978cc50672 0x233c447800f0b06 0x1e3c22e870d0027) (w 0xc00c84430046 0x3c52981d4805b 0xc403a822e8063 0x232c01681f3013e))) (q (q (w 0x110c06e845d0026 0xc011878f0032 0x16f413c84ac8007 0x522009c003001e) (w 0x154c23384cf0556 0x209c46081c1025e 0xc5c583e10d22 0x87a00cc00f0026)) (q (w 0xa5c21d82ab065a 0x2a62000c0f30002 0x10f41ed853d0d26 0x110c22a845b0002) (w 0x644688cab0dde 0xf841f686910df2 0x1e3c00f88ad111e 0x23040e083b10046)))) (q (q (q (w 0x209c0018b8b0026 0xd243724019801e 0x77421e843f07ee 0x1a4437c8000805b) (w 0x601683e107da 0x1264508802b0dc9 0xe0c15c83650f66 0x212c0008443037a)) (q (w 0x704011878f003e 0xc5c580131182 0x640ee800f104e 0x4e30188d08003) (w 0x2d4a000c0190002 0x1ecc63980198472 0x4bc20082b90a66 0x1b941ec88cb198a))) (q (q (w 0x17c03b809d0ed2 0xcb41de83c30676 0xf84369867f12ba 0x2e2c3c7882707fa) (w 0x3c43e85e10006 0x6011800101ba 0x1441e5810d1989 0xa6407c80f5025a)) (q (w 0x70403f8259099e 0x22b43f288c1039a 0x1e3c0078827003e 0x1b9c43485e10046) (w 0x41f08691060e 0x732015c0031716 0x1c040078c5704f2 0xc00088690056)))))) (q (q (q (q (q (w 0x45c0aa800a8057 0x33145a682868017 0xf2c1ad844308aa 0xe443d984a106ca) (w 0x1cec2f088ad058e 0x1e3c015888f060e 0x7c00088690046 0x9241b48c788057)) (q (w 0xf344658c4b0ed2 0x443480230796 0x1bbc46840018056 0x233c22e801f03b6) (w 0x1ecc011878f0002 0x1cbc10889ea8057 0x223c0ed88d1060e 0x233c00788270056))) (q (q (w 0x1ecc011878f0002 0xe3406281748057 0x184432b81e501c6 0x7840338089004e) (w 0xb0c1af839d0812 0x4c409982a113d6 0xac432f86e70e5e 0x1f9423d830708ba)) (q (w 0xc5c5801f115a 0x8c3c78001119e 0xac134800f104e 0xd840fa826e8007) (w 0x2b415089eb0586 0x197c373872f0266 0x22b4001888f060e 0x3c41382b1003e)))) (q (q (q (w 0x1e3c00088cf08ba 0xe01582690046 0x55437282bf1761 0x2f14021817f0ed2) (w 0xc07980fd10fa 0x1e3c00788270f66 0x12841b240038046 0x233c22e801f111e)) (q (w 0x8c3c780030002 0x9c2d38012804f 0x4467845d003e 0x6011878f0006) (w 0xd5c0e5866d054d 0xff41b286d30182 0x3c11f80648007 0x8e4fc8b8a8027))) (q (q (w 0x1bd405d82890a0d 0xfe44f78c9909ba 0xae003834e804f 0x21ba016c51f00d1) (w 0x1bda018c3cb01ee 0x22e2022c4e100a2 0xf40ce405189de 0x3340d28b38807b)) (q (w 0x126c24e83d504de 0x229c16082c30542 0x15e45e88dd01de 0xc607b803111a9) (w 0xa6202dc2db03a5 0x31d446e405f85a2 0x1aa2032c8cf11aa 0x1164143406785c6))))) (q (q (q (q (w 0x1cec24f86ef08a6 0x15842a54069860e 0x8142a5406b83ce 0xd6c143406f83ce) (w 0xb5c3d240718542 0x2b458b407590d2 0x2261168b8a810b 0x22e453802f0be9)) (q (w 0x166164805905fd 0x168444b85bb1129 0xac414989ea813b 0x22543c288970b76) (w 0x1b6c4a08074815f 0x3c125407592e6 0x248400f81028163 0x6000889e803f))) (q (q (w 0x7041198b2f052d 0x66402240b5857a 0x14c41e58c50808b 0x70402f83ce816f) (w 0x54016802880bf 0x95416f84e6805b 0x2ee28b8c248173 0x21c205fc2df0231)) (q (w 0x194203ac85f00ea 0x7e2041c0830216 0xaca060c0930486 0x1a0401c823d009e) (w 0x3164f6864d0352 0xd12063c1e90aad 0x19d4155829706da 0x6b43c240cb81e6)))) (q (q (q (w 0x33644a89d113fe 0x3cc5d480c302f1 0x9f40f740d5955e 0x15404980c118ee) (w 0x21ec5d140559716 0x15a42a684ed09be 0x6c04181b90096 0x2d411989210992)) (q (w 0x94c12b82db0602 0x7ac2c081d3032e 0x15455780f305fa 0x1924348867f0762) (w 0x28c1fc8a3707c2 0x6e06a80011752 0x1bb41b280f70079 0xc5c54b403d87fa))) (q (q (w 0x15649b809f12ce 0x20e03e810901bd 0xb6c0bf826d05fd 0x96417e8049028e) (w 0xf8432486910093 0x2e2c05ac0010127 0x7340ee860900aa 0x60c07980c28183)) (q (w 0x35649b809f028e 0x21a034c5bb00d1 0x3cc3c2817f142e 0xa643d489eb0556) (w 0x274416585bb099e 0x9640078895112e 0xbfc067817e810f 0x133c14c82ab01e6))))))) (q (q (q (q (q (q (w 0x160c03440cf84b2 0x3c0438c5d0a76 0x22a446483070e5e 0xf8434880cf0382) (w 0x145c1c88c24810f 0x274429d84510f62 0x33c0e088c9010e 0x1a441fe86e1001e)) (q (w 0xc1c39d83e10c92 0x2bda043c5411716 0x32143ea40d78aa2 0x3660768785123a) (w 0xf42dd8b5f13d6 0xc1c3978895112e 0x674077800281bb 0x48401240df917a))) (q (q (w 0x3b406f8347178a 0x13f41d88b5f093e 0x6742228026804b 0x110c1ad88b903e6) (w 0x3740128365007a 0x35c4f2402589fa 0x7cc135819c804f 0x272c16482630886)) (q (w 0x6fc01280270aca 0x21c06781b70326 0x3545c583e10d22 0x6c06086010a82) (w 0x32641448754804b 0x1b40ce8027838a 0x11440e081bf0f56 0x1f5c44388a7019e)))) (q (q (q (w 0x1b842a08601004a 0xf84324869107fa 0xfb439083070e76 0x9606080d51716) (w 0x2036c2c90ac9 0x3545c580250092 0x961f086490d22 0x6bc488820100a5)) (q (w 0x19fc450810911d6 0x2e2c183871707c2 0x229444e87d71132 0x98c48980b280a7) (w 0x3645af40879396 0x223444a80f7006e 0x321448e89428167 0x1bbc5af879701da))) (q (q (w 0x1bb422580f7006e 0xde1f0869107fa 0x15206ac02502f1 0x154a06bc937121e) (w 0x18402a40d9804a 0x124a030c937054a 0x604498814700b6 0x3c29d835300ee)) (q (w 0x2e2c00083e10cfe 0x24c44de83e480b7 0x27c411980770606 0x37600781c1057a) (w 0x23b414e84651265 0x232444680ad0886 0x1bb415f805b01ba 0x41f0867f07fa))))) (q (q (q (q (w 0x16e00780611716 0xaf41e780a90edd 0x7ac1f0867f006e 0x231c22580ac806f) (w 0x67405980371192 0x1a441fe86ed00b6 0x1845c5800107c2 0x20c0004037801e)) (q (w 0x151c05d405b9716 0xb5c47e84430f62 0x20e464888d015a 0x70415e83ab13e1) (w 0x2e2c02d80370106 0x1bb4370800f00c2 0x1924348867f07fa 0x4183873b07c2))) (q (q (w 0xafc2568878806f 0x39c3ea40a9801e 0x3b428b8a0719be 0xf644a803d16be) (w 0x332c0768c850d8d 0x2ce0ce8bcd0896 0x10bc58e828f00ad 0xd2c0598365015a)) (q (w 0x1b4c0db851b065a 0xf8432483fd0dda 0x2e2c27e83070e5e 0x21c01e858301ae) (w 0x6c418040bb833a 0x132403b82330302 0x7ac1f0867f13e2 0x2f3448e80b281bb)))) (q (q (q (w 0x15c14685808167 0x2b458e848108fa 0x13642b480b306ca 0x160c01e80dd0176) (w 0x7ac054819d010e 0x1bb436980d71716 0x1cbc1f0864907fa 0xdc27e8001060e)) (q (w 0x6c060802501aa 0x294105403d81b2 0x7ac354892105c6 0xbc5c588a10212) (w 0x8b403e8763114a 0xffc01e87d7114e 0x1cec38b83e10cfe 0x41fc8a37060e))) (q (q (w 0x35406c803709fa 0xf600d80c1004a 0x6744e5806d04d5 0x14cc188822880af) (w 0x35c054805704ca 0x13645b0833080af 0x2284045810901ba 0x8b403e802f1716)) (q (w 0xdc01e8057114e 0x9406a800101b2 0x28dc18387170182 0x18a00dc01b07f2) (w 0x2a2012c967012a 0x7f4031402f89e6 0x60a01bc9670ff6 0x27c01282451766)))))) (q (q (q (q (q (w 0x2e9c3a0403d801e 0x259202bc00f02ba 0x77400780571422 0xfe451b854d06e2) (w 0x77402a8b8b0f7e 0x20a4301882f0ab6 0x15e00786090002 0x12c0e98b1b18e5)) (q (w 0x157c35d837f009e 0x1624035854f0cca 0x1f0441082a30172 0xfe451b83e10cfe) (w 0x20bc0e6800f104a 0xec441281bb0c06 0x2e2c06e87bf08f6 0x3c30481dd00aa))) (q (q (w 0x15ac196839e8097 0x25940ae817f01e6 0x7cc0ce8971140e 0x12c0e680b10042) (w 0x2e2c06e8057036e 0x77430480550002 0x2e9a025c00f0036 0x3c3a08aaf05a6)) (q (w 0x165c24182d8809f 0x15e1f0864904aa 0x6a40f1828901e1 0x16602c877a80c7) (w 0x4144b8844d0f3e 0x7cc0ce83e30006 0x207c41083b10042 0xff437084fd001e)))) (q (q (q (w 0x145c1c882708007 0x1144034879f105a 0x18043708649105e 0xc1c1fe83e10e76) (w 0x15042c1881d1042 0x207c0bc8021801e 0x21ea036c00f009e 0x15c031806f0836)) (q (w 0x19fc3248a3706fa 0xfe42b481bb0386 0xa8c2c480dd07c2 0x3c41287c11042) (w 0xafc14e842a80af 0x25c4226805880c7 0x1e7c0768063033a 0x20bc37782d70886))) (q (q (w 0x1b84324873b0aa6 0x207c1fe83e1060e 0x1845c587bf00ae 0x3c40e806d0002) (w 0x207202bc01b0096 0x12c00780570006 0x1cc4b840038036 0x127c40f83650886)) (q (w 0xc2a9802f105e 0x12c40e804f00ae 0xe007801b103e 0x6e35681c1019d) (w 0x4c12281f10605 0x12e0e4893a805f 0x46c0bf80db143d 0xf84348804b0036))))) (q (q (q (q (w 0x2d7c1e683248037 0x23c38e404f823a 0x6e00d8b8a80af 0x1a4400789d1019d) (w 0x15c5d7405987c2 0x1a440678057836e 0x33a031c00307c2 0x3c1f08691016e)) (q (w 0x1b40318b8a80db 0x26c4a240638006 0x2e2a036c00f012a 0x10c5e2806d028a) (w 0x180445384510f56 0x19fc1fe86e1001e 0xc1c39d83e10c92 0x9d2037c861110e))) (q (q (w 0x3f407f804706b6 0xcd423f84070202 0x6741f184950af2 0x228444e886100de) (w 0x18c44c87d7110e 0x1b0436986e10e42 0x182400183fd07da 0xc0c03c8300808f)) (q (w 0xf843248691048a 0xfc0e080fa80c7 0x1bb429b80cf0186 0x2e2c1f0869107fa) (w 0x3ec1c8800a80df 0x1bc06780c30382 0x6c57d80f30222 0xf8434880631716)))) (q (q (q (w 0x1b45c5400b8c02 0x33c3d589bf178a 0x1b84348864908a2 0xc1c1fe83e10e76) (w 0x3c0058887114e 0x1a4464400b8c02 0x3c06781c118ba 0x1c8418a83e10d22)) (q (w 0x12ba00dc05907da 0x70462887b1079a 0xf8c00d80cf020a 0x1b843488b8b00b2) (w 0x3c1fe83e100c6 0x2c0ce85830a82 0x2a140c2401b8c02 0x229c1f18335038a))) (q (q (w 0x6c443889d10c2 0x11c300800b033a 0x2c32005c0030c12 0x14dc05785130086) (w 0x2c5a00dc0f30222 0x13c1b28443120e 0x1bb400d817f028e 0xc30083fd0dc2)) (q (w 0x2141b7401b8c12 0xc408e812b0896 0xc418386e68063 0x1824300801b033a) (w 0x2cb4483401b8006 0x2c0400b811b0796 0x110c5d78b170086 0xff4370804f06ca)))))))) (q (q (q (q (q (q (q (w 0x51c53e85648087 0x3cc1c680c30556 0x6dc0218afb154e 0xf8412c8691019e) (w 0x32340c140438096 0x326413084d901e6 0x33c0db8b1707c6 0xfb412c86910e42)) (q (w 0x6c021819d07c2 0xc00586090c02 0x1bdc64180968037 0xb8c1ed819d09ba) (w 0x744fe81650b42 0x1a4412c84fd0b76 0x761f6872107c2 0x7445283910099))) (q (q (w 0xf84324872d0f56 0x1f5c44388a704b2 0xc300801b1132 0x6e304800b0a82) (w 0x225c2dd845300e1 0x250a021c889112a 0x11e36386a500d2 0x46c0bf8147120d)) (q (w 0xd942218043008e 0xff437686e1009e 0x2912021c3070e76 0x4441c685370556) (w 0x12c0218afb01e6 0x160c12c83fd0dda 0x272021c6010a82 0x146a023c2591932)))) (q (q (q (w 0x1364646834f109e 0x6dc021819d008e 0xfb43488721019e 0x1824001860107c2) (w 0x8a2021c00b0036 0x12e29983110286 0x221c453801d1149 0x12c02188990fae)) (q (w 0x1504304801b0c02 0x15c5c5400b8016 0x1a440008049019e 0x2c00183e10c92) (w 0x7600787a68037 0x7453a81ed0601 0x9145f6401d848a 0x1240678b8b036e))) (q (q (w 0x41f086910c92 0x5e4005c01b0016 0x10e11981948037 0x732026c00b0aa5) (w 0xc8403a404f8016 0xfc4556405787f2 0x2244377837711de 0x67402b83cb11ae)) (q (w 0xff437086ed0062 0xf4405f40318002 0xca40ce8449088a 0x47402b86ef04ee) (w 0x1cec435887110be 0xb5c3da4057860e 0x1b841e58b1711ae 0x1cec1f0864907fa))))) (q (q (q (q (w 0xf2c13d4063860e 0x15c0318391175e 0x13c01885e10002 0x13400d800b0006) (w 0x7ac0e680988063 0x134018822d1716 0x6c000800b0006 0x1360e080dc8063)) (q (w 0x15e0078c5101b9 0x140b8800d0141 0xfc29b8931100e 0x10dc49840058a2e) (w 0xaec29b403f9266 0xd94221829d007e 0xff4376800516be 0x1ec1fa87f4800b))) (q (q (w 0x14da01fc517100e 0xff4376803f061a 0x1ee201fc07d001e 0x3bc225858b05ae) (w 0xd9437086490e76 0x6741fe83e1060e 0x4002803f16be 0x1ec2002c07d0aa6)) (q (w 0x232401fc8470946 0x3740e089d10106 0x1bb45c586490e76 0x741f083070dc2) (w 0x13c002804b07fa 0x4018807d0aa6 0x2c001800f0036 0x1400186e8800b)))) (q (q (q (w 0x1824010400b801e 0x2c0bc800f103e 0x3c374401b800a 0xbc438786ea8043) (w 0x20741bb875f0f3e 0x841fe86e10c06 0x6c0008819103e 0xc60078003000a)) (q (w 0xaac1e68a450eb1 0x55c0bf871b0bba 0x3c41682cb0f3e 0x96c6328580809f) (w 0xc1406e80b903c6 0x20941518b8b00d6 0x3c410804b003a 0xfe451b83ed0e42))) (q (q (w 0x2ab438d8af880c7 0x13c40e83770dde 0x3c1fe86e100c6 0x207c018882f0016) (w 0x1400d80011032 0x734005c00f0006 0xf3415b879e8063 0x1cec018881d05ae)) (q (w 0xf8418386e10c92 0x440c881f07fa 0x2c2a9882f0042 0x3c00280030036) (w 0x1e5c09288968007 0x1d4c16b8760800b 0xf3403a400b8ee2 0x24fc49b401b8016)))))) (q (q (q (q (q (w 0x1a140674021804a 0xf8432486910092 0x268c09388c88063 0x90c5c5404f918e) (w 0x1a60a381c480c7 0x1ae0e080cf02f1 0x66a00ec01d1715 0x9145c5406d8342)) (q (w 0x1c61188b8a80df 0x2e2a039c08f1715 0x8741274079813e 0x20e5538b8a80f7) (w 0x2e2a042c21d1539 0x31dc5c5408795de 0x25e6438b8a811f 0x2e2a04dc1b51715))) (q (q (w 0x14345c5409d926e 0x28610e8492813f 0x2e2a04ac0951715 0x4c5c540a5839e) (w 0x2610e80088027 0x14a02dc21d00b5 0x1545c54053843a 0x960128b8a80ab)) (q (w 0x2e2a017c02f1715 0xf45c5406180c2 0xde01b8b8a807b 0x2e2a054c15f1715) (w 0x5401440218042 0x2ac05382248053 0x1c42aa83c4815b 0x940c18033006a)))) (q (q (q (w 0x1222012c00f00f2 0x3340658371166a 0x1741e08147020e 0x3c0488ba7155e) (w 0x1ec1804033923a 0x321407682f10356 0xbbc0bd4035923a 0x317a038ccd50602)) (q (w 0x1dc3818183020e 0xd4038823309e2 0x1a444e6891d0066 0xa41fc86db07c2) (w 0x34c06581608067 0x18245d38aaf00ba 0x2841788c6280bb 0x150402e80530066))) (q (q (w 0x1a440e080cf0c12 0xc014802507c2 0xd40c587b08067 0x227402e830b0ece) (w 0xf8434889cd0066 0x13a019c003004a 0x5e401ac0cf0382 0x1a443908033009f)) (q (w 0x9401483e107da 0x26a012c0030c12 0x1cc047816105d2 0x2540098097013e) (w 0xb44384033801e 0x218c435886f0f96 0x20402f8294805b 0x1f3c27680450202))))) (q (q (q (q (w 0x7dc1f686f900fe 0x1161f086910382 0x112016c02d10c1 0x1c841f08691006a) (w 0xcc5d7403587da 0x18242a0802d006a 0x9400180290c02 0x1aa012c0251596)) (q (w 0x13a016c3e10d22 0xf841f686910e42 0x94304803d0052 0xca01ec6010006) (w 0x1d72016c609005a 0x19fc0e08035015a 0xb400e802907c2 0x942a080030c12))) (q (q (w 0x322016c03d0c02 0x93418182ab16f6 0x231c4338bf70896 0x9401e802d113a) (w 0x26a012c0030052 0x1e400980210722 0x32009c609001e 0x3c57d899519aa)) (q (w 0xf8c130400d802a 0xcc0098bae8043 0x4e3048025005e 0x232437a82890389) (w 0x32640e081bf09ba 0x1c841f1816f019e 0xf841f680590d22 0x18042a080030052)))) (q (q (q (w 0x4e0bc80130c12 0x7b40318073027d 0x96031808f14ea 0x740078061175e) (w 0x24c0e6401d8026 0xb60098001003a 0x7400980310aa5 0x4026801c805f)) (q (w 0x24c2a940338026 0x232403381d2806b 0xcc46187e1118e 0xc1c39d87170062) (w 0x400e83f9146e 0x2832018c02f0026 0xc45bc81a306da 0x545d38aaf028e))) (q (q (w 0xc601680130006 0xdd2019c0331565 0x13140dc8c190ac2 0x223406e81eb0b9a) (w 0xb6c02688c71192 0x15c019807d0e1e 0xb41fc8a370062 0xbc0098001003a)) (q (w 0x2ac0538c72805f 0x19fc017804d0ece 0x74001800f07c2 0x2232017c0130002) (w 0xb402688c9007e 0xbc01a83e10c92 0xb60098001003a 0xc2c0f580431711))))))) (q (q (q (q (q (q (w 0x1ab2018c00f009a 0x24743d88c8501da 0x134290830b0316 0xb402d803101ba) (w 0x3c01783e10cfe 0x4c000801d0006 0xec043834e8027 0xd44023818d09b2)) (q (w 0x5400786010c12 0xdc1f6872104b2 0xf8434880cf036e 0x4c01281790052) (w 0x69c453401d8006 0x1804443816b0f56 0x21c4a28af3190a 0x7445283970f0e))) (q (q (w 0x1b6c06781b70106 0xa41f083f90d22 0x760bc800304b2 0x740118037175d) (w 0x288200ec013004a 0x454087800d00aa 0x3234179400d804a 0x15413c80cf036e)) (q (w 0x1a4400a80a9039a 0x243c02a402387c2 0x42016c01d013a 0x94510402f81ce) (w 0xc6016801d0112 0xc403780a50035 0xf8432483070e76 0x3401183f90db6)))) (q (q (q (w 0x740008089004a 0x3601680030026 0xe40c781bf0159 0xb8c33281a90cc6) (w 0x139c2ca8151029e 0x27b4348867f0b02 0x6e0f583e10c92 0x31a00ec0ab02e5)) (q (w 0x3fc0bf8039028e 0x202c66f402381e6 0xe8428b81f50556 0xb2c3d4402582f2) (w 0x22544438897004a 0x1bd401180c30512 0x64c0df84d909ba 0x18040678047036e))) (q (q (w 0xf841f686910e42 0xc00684fd0052 0x4c0bc86090a82 0x5fc03487848047) (w 0x311400280f301fa 0x2c5a002c2ab0592 0x5fc5d380f30042 0x97c16d84d1028e)) (q (w 0xfb44b1800505fe 0x161f0869104b2 0x144438027114d 0x1c840678193037e) (w 0xa41f083ed0d22 0x12c2a0800d09fa 0x5e430086090006 0x2d4002c0130046))))) (q (q (q (q (w 0x8e2a98021801a 0x1b2012c0210399 0x2abc00480d3011a 0x1f52013c00f174e) (w 0x1f344a186b108be 0xb66478c8517d2 0x192018c0150f8d 0x146426c851d0192)) (q (w 0xbfc15a828104ce 0x74c2c082db0516 0x3c1548031028e 0x3740db83f9146e) (w 0xa5411b80c48063 0x60403b801f03a2 0xc405e8153002e 0x131c4ae83db065a))) (q (q (w 0x2f3401d805101fa 0x28c6478027005a 0x4c0108015001e 0x192433f83070e5e) (w 0x28dc1f6896307c2 0x64c0f5802507f2 0xa406e81b9037e 0xc00280010046)) (q (w 0x24740364021801a 0x1dc2016c0ed190a 0xa7c00b83d917ce 0xb40508cfd05b6) (w 0x4c00780ed0012 0x401183070e76 0x94001800d000a 0x260108baf0042)))) (q (q (q (w 0x90426c8bcd063d 0x22c45388a1005a 0x20f445280990a5e 0x1c5c00980150012) (w 0xfe451b83070e76 0x3740db81eb004a 0x3400280010046 0xa4421740098006)) (q (w 0x30cc042801b065a 0x24746138cdf0fea 0x258c0078129100e 0x58c06e819307da) (w 0xa4183872f00a2 0x2abc5038572802f 0x86007801b974e 0x84503802f0245))) (q (q (w 0x5405980ed002e 0x3400083e10c92 0x4c011807d004a 0xc0048517000a) (w 0x86619802a802f 0xec4908ccd12b9 0x29d44038233049a 0x1f428b80170042)) (q (w 0x4c00a800f0012 0xfb44b183e10cfe 0x401480dd036e 0x26001800d000a) (w 0x5e5d3890f004d 0x9e005818b1611 0xf2c2ec814d0f69 0x9c00b8075162e)))))) (q (q (q (q (w 0xc1c39d801305c2 0xf8432483f90db6 0x3400180050002 0x940118009136a) (w 0x1c3c1268bde802f 0x2400b801d0016 0x19fc32486db004a 0xc1c1f083f90e76)) (q (w 0x3400280010046 0xdf413940098006 0x1a942c08aad0612 0x440038147093e) (w 0x20245d38cdf0fea 0x97a003c0ed0722 0x281c091400b8592 0x2e076804b0016))) (q (q (w 0x60403b8019003d 0x1cec003800b02a6 0xf84324867f060e 0x8c01283f90db6) (w 0x3740dc81bf0026 0xc00480050002 0x2f44a24007801a 0x146c37a834b0072)) (q (w 0x153426c84df06fa 0x1c297808b110e 0x7ac0db8193037e 0x13f4076833901ba) (w 0x28dc009804b0002 0x34002800907f2 0x82003c023004a 0x1fac0e9400b9012)))) (q (q (q (w 0xbfc11982db1242 0xf8433f82c91712 0x6dc0058bae8023 0x541c8800701ba) (w 0x24009804b0002 0x1e001800d000a 0x26d4170801b18c5 0x3c02480110aa6)) (q (w 0x4c0258001002a 0x192434883070e76 0x34002800907c2 0x2e00380250006) (w 0x34403a83cb01c1 0x2c02480110aa6 0x1a443248025000e 0xc1c1f083f90dce))) (w 0x1400080090096 0x4c0018015001a 0x402080028003 0x1e))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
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
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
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
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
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
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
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
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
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
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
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
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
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
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  intro h29 h31 h40 h55 h59 h61 h79 h80 h84 h95 h96 h111 h112 h123 h125 h128
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u93 := (R u29 Z1447 29)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2253970 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4024,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z1083 18),Z2117,(R u127 (R u125 Z3152 125) 127)⟩,⟨⟨Z319,Z4121,Z319,Z319⟩,(R u82 Z1329 82),Z2285,Z3546⟩,⟨Z532,(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128),Z2604,Z3800⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),Z1875,Z2805,Z3928⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4042,(R u1 Z103 1),(R u1 Z103 1)⟩,(R (R Z1151 u31 31) u55 55),Z2172,(R u125 Z3212 125)⟩,⟨⟨Z349,(R Z4137 u112 112),Z349,Z349⟩,(R Z1388 u95 95),Z2333,Z3596⟩,⟨(R u79 Z556 79),(R u98 Z1736 98),Z2653,Z3837⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1922 34),(R (R Z2934 u59 59) u61 61),Z3947⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),Z4089,(R (R Z190 u66 66) u84 84),(R (R Z190 u66 66) u84 84)⟩,Z1212,(R (R Z2222 u111 111) u123 123),Z3331⟩,⟨⟨(R u1 Z420 1),Z4153,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u96 Z1427 96),(R Z2378 u112 112),Z3686⟩,⟨(R Z614 u80 80),Z1777,Z2700,Z3876⟩,⟨Z935,(R (R (R Z2008 u104 104) u111 111) u119 119),Z2972,Z3983⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4105 u112 112),(R u65 Z237 65),(R u65 Z237 65)⟩,Z1265,Z2249,Z3439⟩,⟨Z459,(R u29 Z1508 29),Z2513,Z3739⟩,⟨(R Z669 u93 93),(R u34 Z1815 34),Z2762,Z3908⟩,⟨(R u18 Z986 18),Z2070,Z3071,Z4005⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4028,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u18 Z1094 18),(R u34 Z2134 34),(R u127 (R u125 Z3164 125) 127)⟩,⟨⟨Z330,Z4125,Z330,Z330⟩,Z1341,(R Z2300 u61 61),Z3574⟩,⟨Z541,(R u34 (R u1 Z1666 1) 34),(R (R Z2620 u55 55) u59 59),Z3808⟩,⟨Z790,Z1886,(R Z2881 u55 55),Z3932⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4046,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1161,Z2185,(R u63 Z3266 63)⟩,⟨⟨(R u40 Z363 40),Z4141,(R u40 Z363 40),(R u40 Z363 40)⟩,(R (R Z1393 u95 95) u123 123),Z2343,Z3632⟩,⟨Z565,(R u98 Z1742 98),Z2664,Z3848⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1948 98),(R u125 Z2944 125),Z3951⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4093,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u96 Z1223 96),Z2228,Z3339⟩,⟨⟨(R u1 Z426 1),Z4157,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u96 Z1439 96),(R u63 Z2390 63),Z3706⟩,⟨(R u29 Z624 29),Z1790,(R (R Z2721 u55 55) u61 61),Z3883⟩,⟨Z941,(R u40 Z2016 40),Z2990,Z3992⟩⟩,⟨⟨⟨(R Z273 u2 2),Z4109,(R Z273 u2 2),(R Z273 u2 2)⟩,Z1288,Z2258,Z3491⟩,⟨Z492,(R u96 Z1538 96),Z2539,Z3759⟩,⟨Z705,(R u98 Z1839 98),Z2776,Z3913⟩,⟨(R u29 Z1037 29),Z2083,(R Z3093 u59 59),Z4009⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4032,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1109 82),(R u98 Z2152 98),Z3196⟩,⟨⟨(R u79 Z335 79),Z4129,(R u79 Z335 79),(R u79 Z335 79)⟩,Z1355,(R u125 Z2319 125),Z3579⟩,⟨(R u79 Z545 79),(R u98 (R u65 Z1692 65) 98),Z2636,Z3816⟩,⟨Z830,Z1901,(R (R (R Z2909 u104 104) u119 119) u128 128),Z3936⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4080,(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R Z1181 u95 95) u119 119),(R Z2196 u59 59),(R u63 Z3272 63)⟩,⟨⟨Z385,Z4145,Z385,Z385⟩,Z1404,Z2354,Z3639⟩,⟨Z588,Z1752,Z2673,Z3859⟩,⟨(R u82 Z912 82),Z1958,(R u125 Z2956 125),Z3955⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4097,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1235,Z2233,Z3384⟩,⟨⟨(R u65 Z441 65),Z4161,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u29 Z1464 29),(R u40 Z2446 40),Z3721⟩,⟨(R u29 Z638 29),Z1795,(R u125 Z2731 125),Z3895⟩,⟨(R Z964 u84 84),(R u40 Z2025 40),Z2995,Z3996⟩⟩,⟨⟨⟨Z288,Z4113,Z288,Z288⟩,(R u18 Z1303 18),(R Z2270 u112 112),Z3498⟩,⟨(R Z509 u66 66),(R u96 Z1542 96),(R u34 (R u18 Z2560 18) 34),Z3764⟩,⟨(R Z720 u80 80),Z1852,Z2782,Z3917⟩,⟨Z1053,Z2093,Z3112,Z4013⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4038,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1119 82),(R u98 Z2161 98),(R Z3201 u61 61)⟩,⟨⟨Z342,(R Z4133 u112 112),Z342,Z342⟩,(R (R Z1367 u31 31) u59 59),Z2329,Z3591⟩,⟨(R u79 Z550 79),(R u98 Z1730 98),(R (R Z2645 u119 119) u123 123),Z3828⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1910 34),Z2920,Z3941⟩⟩,⟨⟨⟨Z146,Z4084,Z146,Z146⟩,Z1189,Z2211,Z3323⟩,⟨⟨(R (R Z404 u80 80) u104 104),Z4149,(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,(R Z1420 u32 32),Z2364,Z3661⟩,⟨Z605,Z1765,Z2690,Z3868⟩,⟨Z922,(R Z1984 u55 55),Z2965,Z3959⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4101,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u29 Z1248 29),Z2240,Z3422⟩,⟨⟨(R u65 Z449 65),Z4165,(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R (R u29 Z1473 29) u31 31) u61 61),Z2488,Z3733⟩,⟨Z651,(R u34 Z1802 34),Z2753,Z3901⟩,⟨(R u18 Z974 18),(R u40 Z2031 40),Z3013,(R Z4000 u112 112)⟩⟩,⟨⟨⟨Z303,Z4117,Z303,Z303⟩,(R u82 Z1322 82),(R Z2275 u112 112),Z3539⟩,⟨Z520,(R u96 Z1643 96),(R u98 (R u82 Z2586 82) 98),Z3787⟩,⟨(R u79 Z761 79),Z1867,Z2794,Z3922⟩,⟨(R Z1074 u93 93),Z2106,(R (R Z3119 u123 123) u128 128),Z4020⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4025 u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z1087 18),(R u34 Z2119 34),(R u127 (R u125 Z3153 125) 127)⟩,⟨⟨(R Z322 u15 15),Z4122,(R Z322 u15 15),(R Z322 u15 15)⟩,(R u82 Z1331 82),Z2294,Z3553⟩,⟨(R Z533 u15 15),(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),(R (R Z2615 u55 55) u59 59),Z3801⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),Z1880,Z2859,Z3929⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4043,(R u1 Z104 1),(R u1 Z104 1)⟩,(R (R Z1153 u31 31) u55 55),Z2174,(R Z3229 u128 128)⟩,⟨⟨Z353,(R Z4138 u112 112),Z353,Z353⟩,(R (R Z1389 u95 95) u123 123),Z2338,Z3602⟩,⟨(R u79 Z557 79),(R u98 Z1737 98),Z2654,Z3839⟩,⟨(R u18 Z890 18),(R u98 Z1936 98),(R (R Z2935 u59 59) u61 61),Z3948⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u84 84),Z4090,(R (R Z191 u66 66) u84 84),(R (R Z191 u66 66) u84 84)⟩,(R u96 Z1216 96),Z2223,Z3333⟩,⟨⟨(R u1 Z421 1),Z4154,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1430,(R Z2379 u112 112),Z3697⟩,⟨(R Z616 u80 80),Z1778,Z2706,Z3880⟩,⟨Z936,(R (R (R Z2009 u104 104) u111 111) u119 119),Z2977,Z3984⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4106,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1277,Z2252,Z3471⟩,⟨(R Z484 u2 2),(R u29 Z1509 29),Z2525,Z3745⟩,⟨Z671,(R u98 Z1827 98),Z2767,(R Z3909 u112 112)⟩,⟨Z1023,Z2076,Z3085,Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4029,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1100,(R u98 Z2145 98),(R u125 (R Z3175 u93 93) 125)⟩,⟨⟨(R u79 Z331 79),Z4126,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1343,(R Z2302 u61 61),Z3575⟩,⟨Z542,(R u34 (R u1 Z1668 1) 34),Z2623,Z3809⟩,⟨Z792,Z1892,Z2898,Z3933⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4047,(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R Z1177 u95 95) u119 119),(R Z2191 u59 59),(R u63 Z3267 63)⟩,⟨⟨(R u40 Z373 40),Z4142,(R u40 Z373 40),(R u40 Z373 40)⟩,Z1394,Z2345,Z3633⟩,⟨Z572,(R u98 (R Z1745 u66 66) 98),Z2665,Z3849⟩,⟨(R u82 Z902 82),(R u98 Z1949 98),(R u125 Z2945 125),(R Z3952 u112 112)⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4094,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1224,Z2229,Z3341⟩,⟨⟨(R u65 Z434 65),Z4158,(R u65 Z434 65),(R u65 Z434 65)⟩,(R Z1444 u84 84),(R u63 Z2394 63),Z3716⟩,⟨(R u29 Z626 29),Z1791,(R (R Z2722 u55 55) u61 61),Z3884⟩,⟨Z960,(R u40 Z2019 40),Z2991,Z3993⟩⟩,⟨⟨⟨Z275,Z4110,Z275,Z275⟩,(R u18 Z1290 18),Z2259,Z3493⟩,⟨Z497,(R u96 Z1539 96),Z2541,Z3760⟩,⟨Z706,(R u98 Z1840 98),Z2778,Z3914⟩,⟨(R u29 Z1038 29),Z2086,(R Z3094 u59 59),Z4010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4033,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u82 Z1113 82),(R u98 Z2154 98),(R Z3198 u61 61)⟩,⟨⟨Z336,Z4130,Z336,Z336⟩,(R (R Z1363 u31 31) u59 59),(R u125 Z2321 125),Z3585⟩,⟨Z546,(R u98 (R u65 Z1694 65) 98),(R (R Z2641 u119 119) u123 123),Z3817⟩,⟨(R u18 (R u1 Z833 1) 18),Z1903,(R (R (R Z2910 u104 104) u119 119) u128 128),Z3937⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4081,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1182,Z2198,Z3317⟩,⟨⟨(R Z400 u80 80),Z4146,(R Z400 u80 80),(R Z400 u80 80)⟩,Z1410,Z2361,Z3641⟩,⟨Z590,Z1754,Z2678,Z3860⟩,⟨(R u82 Z914 82),(R u40 Z1959 40),(R u125 Z2957 125),Z3956⟩⟩,⟨⟨⟨Z218,Z4098,Z218,Z218⟩,(R u29 Z1236 29),Z2235,Z3390⟩,⟨⟨(R u65 Z443 65),Z4162,(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R (R u29 Z1469 29) u31 31) u61 61),(R u40 Z2450 40),Z3722⟩,⟨(R u79 Z645 79),Z1796,(R u125 Z2744 125),Z3896⟩,⟨(R Z966 u84 84),(R u40 Z2028 40),Z3003,Z3997⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4114,(R Z294 u66 66),(R Z294 u66 66)⟩,(R u18 Z1306 18),(R Z2271 u112 112),Z3506⟩,⟨Z512,Z1545,(R u34 (R u18 Z2561 18) 34),Z3765⟩,⟨(R Z721 u80 80),Z1854,Z2783,Z3918⟩,⟨Z1059,Z2094,Z3113,Z4014⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4039,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1120 82),(R u98 Z2163 98),(R u125 Z3208 125)⟩,⟨⟨(R u79 Z343 79),(R Z4134 u112 112),(R u79 Z343 79),(R u79 Z343 79)⟩,Z1370,Z2330,Z3593⟩,⟨(R u79 Z551 79),(R u98 Z1731 98),(R (R Z2646 u119 119) u123 123),Z3829⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1911 34),Z2921,Z3942⟩⟩,⟨⟨⟨Z172,(R Z4085 u112 112),Z172,Z172⟩,Z1192,(R (R Z2217 u111 111) u123 123),Z3325⟩,⟨⟨(R (R Z405 u80 80) u104 104),Z4150,(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,(R u96 Z1421 96),Z2365,Z3665⟩,⟨Z611,Z1766,(R Z2696 u84 84),Z3873⟩,⟨Z924,Z1997,Z2966,Z3960⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4102,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u29 Z1254 29),Z2241,Z3427⟩,⟨⟨(R u65 Z450 65),Z4166,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1500,Z2499,Z3735⟩,⟨Z653,(R u40 (R u34 Z1810 34) 40),Z2755,Z3905⟩,⟨(R u18 Z981 18),Z2064,Z3015,Z4002⟩⟩,⟨⟨⟨Z306,Z4118,Z306,Z306⟩,(R u82 Z1323 82),Z2276,Z3540⟩,⟨Z521,(R u96 (R (R Z1653 u80 80) u95 95) 96),(R u98 (R u82 Z2587 82) 98),Z3789⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),Z1868,Z2795,Z3923⟩,⟨Z1076,Z2112,(R (R Z3120 u123 123) u128 128),Z4021⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4026,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z1089 18),(R u34 Z2125 34),(R u127 (R u125 Z3161 125) 127)⟩,⟨⟨(R u79 Z328 79),Z4123,(R u79 Z328 79),(R u79 Z328 79)⟩,(R u82 Z1332 82),(R Z2297 u61 61),Z3561⟩,⟨(R Z534 u15 15),Z1659,(R (R Z2616 u55 55) u59 59),Z3803⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z1881,Z2870,Z3930⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4044,(R u65 Z115 65),(R u65 Z115 65)⟩,(R (R Z1154 u31 31) u55 55),Z2179,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨(R u40 Z357 40),(R Z4139 u112 112),(R u40 Z357 40),(R u40 Z357 40)⟩,(R (R Z1390 u95 95) u123 123),Z2339,Z3613⟩,⟨Z558,(R u98 Z1739 98),Z2655,Z3841⟩,⟨(R u18 Z891 18),(R u98 Z1937 98),(R (R Z2938 u59 59) u61 61),Z3949⟩⟩,⟨⟨⟨Z194,Z4091,Z194,Z194⟩,(R u96 Z1217 96),Z2224,Z3335⟩,⟨⟨(R u1 Z423 1),Z4155,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u96 Z1432 96),(R u63 Z2385 63),Z3703⟩,⟨(R Z617 u80 80),Z1780,Z2707,Z3881⟩,⟨Z937,(R (R Z2010 u111 111) u119 119),Z2978,Z3990⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4107,(R u65 Z239 65),(R u65 Z239 65)⟩,(R Z1282 u93 93),Z2253,Z3488⟩,⟨Z486,(R u29 Z1510 29),Z2537,Z3756⟩,⟨Z702,(R u98 Z1828 98),Z2768,Z3911⟩,⟨(R u29 Z1025 29),Z2077,Z3086,Z4007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4030,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1103 82),(R u98 Z2148 98),Z3177⟩,⟨⟨Z333,Z4127,Z333,Z333⟩,Z1344,Z2309,Z3577⟩,⟨(R u79 Z543 79),(R u34 (R u1 Z1669 1) 34),Z2624,Z3810⟩,⟨Z795,Z1893,(R (R (R Z2906 u104 104) u119 119) u128 128),Z3934⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4048,(R u65 Z125 65),(R u65 Z125 65)⟩,(R (R Z1179 u95 95) u119 119),(R Z2193 u59 59),(R u63 Z3269 63)⟩,⟨⟨Z374,Z4143,Z374,Z374⟩,Z1398,Z2348,Z3635⟩,⟨Z575,Z1746,Z2670,Z3854⟩,⟨(R u82 Z903 82),(R u98 Z1950 98),Z2946,Z3953⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4095,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u96 Z1228 96),Z2230,Z3368⟩,⟨⟨(R u65 Z437 65),Z4159,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u29 Z1453 29),(R u63 Z2396 63),Z3718⟩,⟨(R u29 Z628 29),Z1792,(R (R Z2724 u55 55) u61 61),Z3885⟩,⟨Z961,(R u40 Z2020 40),Z2992,Z3994⟩⟩,⟨⟨⟨Z276,Z4111,Z276,Z276⟩,(R u18 Z1297 18),Z2265,Z3495⟩,⟨Z498,(R u96 Z1540 96),(R u34 (R u18 Z2551 18) 34),Z3762⟩,⟨(R Z718 u80 80),(R u98 Z1841 98),Z2779,Z3915⟩,⟨(R u29 Z1043 29),Z2088,(R Z3096 u59 59),Z4011⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4036,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u82 Z1114 82),(R u98 Z2157 98),(R Z3199 u61 61)⟩,⟨⟨(R u79 Z340 79),Z4131,(R u79 Z340 79),(R u79 Z340 79)⟩,(R (R Z1364 u31 31) u59 59),(R u125 Z2322 125),Z3586⟩,⟨Z547,(R u98 (R u65 Z1695 65) 98),(R (R Z2642 u119 119) u123 123),Z3823⟩,⟨(R u18 (R u1 Z836 1) 18),Z1905,(R (R Z2911 u104 104) u128 128),Z3938⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4082,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1185,Z2200,Z3318⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4147,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,Z1414,Z2362,Z3642⟩,⟨Z599,Z1763,Z2679,Z3861⟩,⟨(R (R u82 (R Z916 u66 66) 82) u84 84),(R u40 Z1962 40),Z2958,Z3957⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4099,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u29 Z1242 29),Z2236,Z3392⟩,⟨⟨(R u65 Z446 65),Z4163,(R u65 Z446 65),(R u65 Z446 65)⟩,(R (R (R u29 Z1470 29) u31 31) u61 61),(R u40 Z2453 40),Z3724⟩,⟨(R u79 Z646 79),Z1799,(R u125 Z2746 125),Z3899⟩,⟨(R Z967 u84 84),(R u40 Z2029 40),Z3004,Z3998⟩⟩,⟨⟨⟨(R Z296 u66 66),(R Z4115 u112 112),(R Z296 u66 66),(R Z296 u66 66)⟩,(R u82 Z1316 82),(R Z2272 u112 112),Z3531⟩,⟨Z515,Z1546,(R u98 (R u82 Z2577 82) 98),Z3773⟩,⟨Z722,Z1860,Z2787,Z3920⟩,⟨Z1065,Z2102,Z3117,Z4016⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4040,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1129,Z2166,(R u125 Z3210 125)⟩,⟨⟨(R u79 Z344 79),(R Z4135 u112 112),(R u79 Z344 79),(R u79 Z344 79)⟩,Z1375,Z2331,Z3594⟩,⟨Z554,(R u98 Z1732 98),Z2647,Z3830⟩,⟨(R u82 (R u65 Z862 65) 82),(R u40 (R u34 Z1916 34) 40),Z2922,Z3943⟩⟩,⟨⟨⟨Z185,(R Z4086 u112 112),Z185,Z185⟩,(R Z1208 u32 32),(R (R Z2219 u111 111) u123 123),Z3327⟩,⟨⟨Z406,Z4151,Z406,Z406⟩,Z1424,Z2374,Z3670⟩,⟨(R Z612 u80 80),Z1768,(R Z2697 u84 84),Z3874⟩,⟨Z926,(R (R (R Z2005 u104 104) u111 111) u119 119),Z2968,Z3981⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4103,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1259,Z2242,Z3428⟩,⟨⟨(R u65 Z452 65),Z4167,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u29 Z1506 29),Z2511,Z3737⟩,⟨(R u79 Z657 79),(R u40 (R u34 Z1811 34) 40),Z2757,Z3906⟩,⟨(R u18 Z983 18),Z2065,Z3016,Z4003⟩⟩,⟨⟨⟨Z310,Z4119,Z310,Z310⟩,(R u82 Z1325 82),Z2281,Z3542⟩,⟨Z522,(R (R u96 (R Z1654 u95 95) 96) u128 128),Z2594,Z3794⟩,⟨(R (R (R u79 Z772 79) u80 80) u111 111),Z1872,Z2802,Z3926⟩,⟨(R u18 Z1077 18),Z2115,(R (R Z3122 u123 123) u128 128),Z4022⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4027,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z1093 18),(R u34 Z2131 34),(R u127 (R u125 Z3162 125) 127)⟩,⟨⟨Z329,(R Z4124 u112 112),Z329,Z329⟩,(R u82 Z1334 82),(R Z2299 u61 61),Z3572⟩,⟨(R u79 Z539 79),(R u34 (R u1 Z1663 1) 34),(R (R Z2619 u55 55) u59 59),Z3806⟩,⟨Z788,Z1882,(R u40 Z2871 40),(R Z3931 u112 112)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4045,(R u65 Z116 65),(R u65 Z116 65)⟩,(R (R Z1155 u31 31) u55 55),Z2181,(R u63 Z3265 63)⟩,⟨⟨(R u40 Z362 40),(R Z4140 u112 112),(R u40 Z362 40),(R u40 Z362 40)⟩,(R (R Z1392 u95 95) u123 123),Z2341,Z3620⟩,⟨Z562,(R u98 Z1740 98),Z2656,Z3842⟩,⟨(R u18 Z894 18),(R u98 Z1938 98),(R u125 Z2943 125),Z3950⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4092,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u96 Z1222 96),Z2226,Z3337⟩,⟨⟨(R u1 Z424 1),Z4156,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u96 Z1433 96),(R u63 Z2388 63),Z3704⟩,⟨Z618,Z1789,Z2710,Z3882⟩,⟨Z938,(R u40 Z2013 40),Z2989,Z3991⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4108,(R Z272 u2 2),(R Z272 u2 2)⟩,(R Z1286 u93 93),Z2257,Z3489⟩,⟨Z491,(R Z1526 u32 32),Z2538,Z3758⟩,⟨Z703,(R u98 Z1829 98),Z2773,Z3912⟩,⟨(R u29 Z1032 29),Z2080,(R Z3092 u59 59),Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4031,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u82 Z1107 82),(R u98 Z2151 98),Z3194⟩,⟨⟨(R u79 Z334 79),Z4128,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1349,Z2311,Z3578⟩,⟨(R u79 Z544 79),(R u98 (R u65 Z1689 65) 98),Z2630,Z3813⟩,⟨(R (R Z798 u15 15) u32 32),Z1894,(R (R Z2907 u119 119) u128 128),Z3935⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4049,(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R Z1180 u95 95) u119 119),(R Z2195 u59 59),(R u63 Z3270 63)⟩,⟨⟨Z382,Z4144,Z382,Z382⟩,Z1403,Z2349,Z3637⟩,⟨Z587,Z1751,Z2671,Z3858⟩,⟨(R u82 Z910 82),(R Z1955 u104 104),(R u125 Z2955 125),Z3954⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4096,(R u1 Z212 1),(R u1 Z212 1)⟩,(R Z1231 u84 84),Z2231,Z3380⟩,⟨⟨(R u65 Z440 65),Z4160,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u29 Z1455 29),(R u63 Z2399 63),Z3719⟩,⟨(R u29 Z637 29),Z1794,(R (R Z2726 u55 55) u61 61),Z3886⟩,⟨Z963,(R u40 Z2021 40),Z2994,Z3995⟩⟩,⟨⟨⟨Z287,Z4112,Z287,Z287⟩,(R u18 Z1299 18),Z2269,Z3496⟩,⟨Z504,(R u96 Z1541 96),(R u34 (R u18 Z2557 18) 34),Z3763⟩,⟨(R Z719 u80 80),(R Z1850 u104 104),Z2781,Z3916⟩,⟨Z1052,Z2091,Z3111,Z4012⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4037,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u82 Z1115 82),(R u98 Z2158 98),(R Z3200 u61 61)⟩,⟨⟨(R u79 Z341 79),Z4132,(R u79 Z341 79),(R u79 Z341 79)⟩,(R (R Z1366 u31 31) u59 59),(R Z2324 u111 111),Z3589⟩,⟨Z548,(R u34 (R Z1729 u2 2) 34),(R Z2644 u123 123),Z3826⟩,⟨(R u18 (R u1 Z838 1) 18),(R u40 (R u34 Z1906 34) 40),Z2912,Z3939⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4083,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1186,Z2205,Z3319⟩,⟨⟨(R (R Z403 u80 80) u104 104),Z4148,(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,(R Z1415 u32 32),Z2363,Z3644⟩,⟨Z600,Z1764,Z2681,Z3866⟩,⟨Z917,(R u40 Z1965 40),(R Z2962 u123 123),Z3958⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4100,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u29 Z1247 29),Z2239,Z3417⟩,⟨⟨(R u65 Z447 65),Z4164,(R u65 Z447 65),(R u65 Z447 65)⟩,(R (R (R u29 Z1471 29) u31 31) u61 61),Z2458,Z3725⟩,⟨(R u79 Z648 79),(R u40 (R u34 Z1800 34) 40),(R Z2749 u119 119),Z3900⟩,⟨(R u18 Z972 18),(R u40 Z2030 40),Z3007,(R Z3999 u112 112)⟩⟩,⟨⟨⟨Z300,Z4116,Z300,Z300⟩,(R u82 Z1319 82),(R Z2274 u112 112),Z3538⟩,⟨Z516,(R Z1551 u93 93),(R u98 (R u82 Z2583 82) 98),Z3774⟩,⟨(R Z723 u80 80),Z1866,Z2793,Z3921⟩,⟨(R Z1070 u93 93),Z2103,(R (R Z3118 u123 123) u128 128),Z4017⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R Z4041 u112 112),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1141,Z2170,(R u125 Z3211 125)⟩,⟨⟨(R u79 Z346 79),(R Z4136 u112 112),(R u79 Z346 79),(R u79 Z346 79)⟩,Z1381,Z2332,Z3595⟩,⟨(R u79 Z555 79),(R u98 Z1735 98),Z2652,Z3835⟩,⟨(R u82 (R u65 Z864 65) 82),(R u40 (R u34 Z1917 34) 40),(R (R Z2933 u59 59) u61 61),Z3944⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u84 84),Z4088,(R (R Z188 u66 66) u84 84),(R (R Z188 u66 66) u84 84)⟩,(R u96 Z1210 96),(R (R Z2221 u111 111) u123 123),Z3328⟩,⟨⟨(R u1 Z417 1),Z4152,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u96 Z1426 96),Z2375,Z3684⟩,⟨(R Z613 u80 80),Z1769,(R Z2699 u84 84),Z3875⟩,⟨Z934,(R (R Z2006 u104 104) u111 111),Z2969,Z3982⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4104,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1264,Z2243,Z3432⟩,⟨Z455,(R u29 Z1507 29),Z2512,Z3738⟩,⟨(R u79 Z659 79),(R u40 (R u34 Z1812 34) 40),Z2761,Z3907⟩,⟨(R u18 Z985 18),Z2067,Z3017,Z4004⟩⟩,⟨⟨⟨Z316,Z4120,Z316,Z316⟩,(R u82 Z1328 82),Z2283,Z3543⟩,⟨Z528,(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128),Z2598,Z3799⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),Z1874,Z2804,Z3927⟩,⟨(R u18 Z1081 18),Z2116,(R u127 (R u125 Z3151 125) 127),Z4023⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
