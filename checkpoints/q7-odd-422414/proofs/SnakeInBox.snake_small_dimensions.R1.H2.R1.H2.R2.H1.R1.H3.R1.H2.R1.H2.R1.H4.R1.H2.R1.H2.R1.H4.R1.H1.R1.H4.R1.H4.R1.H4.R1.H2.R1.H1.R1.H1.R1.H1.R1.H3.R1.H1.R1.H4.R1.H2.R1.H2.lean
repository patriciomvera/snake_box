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
private def s2261098 : Store4 := (node (node (node (node (node (lf 90119) (lf 7717953587) (lf 59930564976683) (lf 10201374744)) (node (lf 9731956875) (lf 16980091061) (lf 1693423836756607080) (lf 12214362166)) (node (lf 10330428900450345598996) (lf 1679437) (lf 3309861) (lf 15705350250)) (node (lf 819750800901554310) (lf 1794251) (lf 3359083) (lf 819750800901554310))) (node (node (lf 2617368583) (lf 12685090997) (lf 68727060930637) (lf 119857237147676)) (node (lf 26939175837705) (lf 1663171) (lf 1711438235534524524) (lf 14362894422)) (node (lf 10537361547) (lf 13893157006) (lf 3408183) (lf 136355146301546)) (node (lf 129204227498123) (lf 106994141352965631956762658) (lf 3309941) (lf 129204227498123))) (node (node (lf 40133852274697) (lf 100617260679318) (lf 132507057856689) (lf 13825761358)) (node (lf 12013723795) (lf 98531217785703672605851654) (lf 3195139) (lf 16912449603)) (node (lf 1261710) (lf 102158438002440724053245970) (lf 3293509) (lf 1261710)) (node (lf 15906250925) (lf 57731273482279) (lf 3383707) (lf 15906250925))) (node (node (lf 13624500363) (lf 1116994424628740248) (lf 1099011914909499570) (lf 16912449571)) (node (lf 47832446984211) (lf 1908937) (lf 3293461) (lf 128657222615126)) (node (lf 1417379) (lf 118211661586583) (lf 3440987) (lf 1417379)) (node (lf 1450033) (lf 66528037642343) (lf 15369109520) (lf 1450033)))) (node (node (node (lf 1138823) (lf 100617462112403) (lf 1630361895557480490) (lf 131951596797976)) (node (lf 13892722831) (lf 1135011022027194524) (lf 16712114361) (lf 119858981978166)) (node (lf 101715094462601) (lf 15906480331) (lf 3162411) (lf 16242221170)) (node (lf 7046766631) (lf 2072795) (lf 3285391) (lf 7046766631))) (node (node (lf 9597689991) (lf 1499191) (lf 132507057873101) (lf 128653330300956)) (node (lf 792713258540826760) (lf 1646787) (lf 16980549821) (lf 1597541)) (node (lf 981870491076804746) (lf 7583948873) (lf 3522871) (lf 138554572243056)) (node (lf 1053937981793255562) (lf 8929260084949279064226) (lf 3408249) (lf 1053937981793255562))) (node (node (lf 1138699) (lf 31339772715033) (lf 16175136944) (lf 14631067738)) (node (lf 15944596496403) (lf 118211393151111) (lf 3449251) (lf 13825253454)) (node (lf 158331889221648) (lf 1089990970752647314) (lf 3162443) (lf 158331889221648)) (node (lf 25841409253391) (lf 1612345848116068390) (lf 3506559) (lf 25841409253391))) (node (node (lf 9887797121270329483274) (lf 172627352502314) (lf 68727329415253) (lf 13087653934)) (node (lf 10268893319) (lf 50033081294923) (lf 3490073) (lf 138552827412566)) (node (lf 1876149) (lf 1761433) (lf 3318163) (lf 1876149)) (node (lf 62125695688745) (lf 66528037642281) (lf 133050571571216) (lf 62125695688745)))) (node (node (node (lf 1204363) (lf 1089970077883973778) (lf 15772442827) (lf 10469269532)) (node (lf 11745222791) (lf 1540272) (lf 2072811) (lf 128655075131446)) (node (lf 1269787) (lf 5302214671) (lf 3359023) (lf 16913309820)) (node (lf 3154485291) (lf 2072733) (lf 3482023) (lf 3154485291))) (node (node (lf 11208351879) (lf 1396146674501730326) (lf 9298226494919463764140) (lf 138548935098396)) (node (lf 96766755192968) (lf 1876173) (lf 16980484285) (lf 15704342595)) (node (lf 10478020867438799912972) (lf 7583899665) (lf 3440955) (lf 10478020867438799912972)) (node (lf 7315234859) (lf 860261) (lf 3187075) (lf 7315234859))) (node (node (lf 5033517067) (lf 11511025036863824265240) (lf 1666395641519816786) (lf 15436374118)) (node (lf 99516339626131) (lf 8486430125394151096454) (lf 3383707) (lf 131955220676686)) (node (lf 352291) (lf 52232641470487) (lf 3359063) (lf 352291)) (node (lf 1360112928808026126) (lf 128108608413863) (lf 10939924496) (lf 1360112928808026126))) (node (node (lf 918828892453707914) (lf 1548349) (lf 112434528969722038816768052) (lf 11677769774)) (node (lf 14429642899) (lf 99740291179273090748661770) (lf 3522845) (lf 128657491050586)) (node (lf 30239724199943) (lf 136353804779672) (lf 3309923) (lf 30239724199943)) (node (lf 11879702673) (lf 132506789404873) (lf 10200834072) (lf 11879702673)))) (node (node (node (lf 1597587) (lf 7852204085) (lf 68727060930667) (lf 10469531676)) (node (lf 7600842263877932630150) (lf 614467) (lf 1925339) (lf 138550679928886)) (node (lf 6107144219) (lf 113813078204559) (lf 3522863) (lf 136354877866086)) (node (lf 7181033515) (lf 6376054863) (lf 3424627) (lf 7181033515))) (node (node (lf 13356032135) (lf 828762948696850582) (lf 7584194665) (lf 12215148598)) (node (lf 5570453523) (lf 43435608825863) (lf 8658067569) (lf 16241279043)) (node (lf 10403111055) (lf 63228026216531) (lf 3350935) (lf 10403111055)) (node (lf 12684992683) (lf 1908965) (lf 3416479) (lf 12684992683))) (node (node (lf 11476787339) (lf 16711622839) (lf 16443662563) (lf 16107462768)) (node (lf 30238247673875) (lf 7047028807) (lf 3178765) (lf 119861129461846)) (node (lf 1400995) (lf 12617996332616565440534) (lf 3490135) (lf 1400995)) (node (lf 96768768688294) (lf 1044962122311188646) (lf 113259361976336) (lf 96768768688294))) (node (node (lf 43433863553039) (lf 8389107741) (lf 1135041812513980596) (lf 131953073193006)) (node (lf 14429905047) (lf 120410416439435) (lf 3326241) (lf 138553095848026)) (node (lf 100617059360903) (lf 1558297154224275482) (lf 3424615) (lf 100617059360903)) (node (lf 16174686353) (lf 1117020816129425608) (lf 13087473688) (lf 16174686353))))) (node (node (node (node (lf 286727) (lf 3691405331) (lf 1630362445917470794) (lf 15369175064)) (node (lf 96216999387275) (lf 12684992669) (lf 1693423836756607032) (lf 13087719478)) (node (lf 10330428896601853558792) (lf 630859) (lf 3326245) (lf 16107044965)) (node (lf 1035923583015338118) (lf 14698504347) (lf 3391851) (lf 1035923583015338118))) (node (node (lf 4764852231) (lf 16443187381) (lf 68727060930605) (lf 10469810204)) (node (lf 3288604689) (lf 1728707) (lf 14020102025498824900668) (lf 14630469699)) (node (lf 14698127515) (lf 113813011087502) (lf 3424567) (lf 138554169589866)) (node (lf 129204361715851) (lf 106994141370980030466244642) (lf 3342709) (lf 129204361715851))) (node (node (lf 9740205152083120300038) (lf 1515577) (lf 16175169768) (lf 14362001443)) (node (lf 14161207443) (lf 127007486189767) (lf 3293443) (lf 16913031292)) (node (lf 1228942) (lf 133605361377491) (lf 3342661) (lf 1228942)) (node (lf 12684992653) (lf 57731273252903) (lf 3408255) (lf 12684992653))) (node (node (lf 15944059559947) (lf 4094058523) (lf 2007157) (lf 16912769148)) (node (lf 47832446984199) (lf 1646729) (lf 3375385) (lf 131955757547606)) (node (lf 1482915) (lf 118211594469526) (lf 3473755) (lf 1482915)) (node (lf 26941189365777) (lf 66527500755017) (lf 126453501706256) (lf 26941189365777)))) (node (node (node (lf 1204359) (lf 133602945179827) (lf 15906726115) (lf 133051108442136)) (node (lf 11745222795) (lf 12685090993) (lf 16712016057) (lf 12214640694)) (node (lf 12416393367) (lf 1941709) (lf 3244331) (lf 16643981413)) (node (lf 7046832169) (lf 1794205) (lf 3375473) (lf 7046832169))) (node (node (lf 11208302727) (lf 31339772698647) (lf 132507057873069) (lf 131951865233436)) (node (lf 79724123619464) (lf 1679555) (lf 2072813) (lf 1876163)) (node (lf 1286173) (lf 5302198289) (lf 3211577) (lf 136355683172466)) (node (lf 1417261) (lf 8929278099347788546210) (lf 3424633) (lf 1417261))) (node (node (lf 2885787659) (lf 66524279136297) (lf 132506990739632) (lf 1335397)) (node (lf 29139004497941) (lf 127007486173319) (lf 3482023) (lf 15369617486)) (node (lf 158331889188880) (lf 7852433491) (lf 3342667) (lf 158331889188880)) (node (lf 1360113478899417126) (lf 1612345298024710182) (lf 3539327) (lf 1360113478899417126))) (node (node (lf 95117487743115) (lf 172627352502298) (lf 68727329415221) (lf 113261375242286)) (node (lf 12282175639) (lf 58829979639883) (lf 3522841) (lf 14630559834)) (node (lf 125356406571170) (lf 2040009) (lf 3514795) (lf 125356406571170)) (node (lf 62125695688721) (lf 108807456308923179341512744) (lf 136349106503696) (lf 62125695688721)))) (node (node (node (lf 1335435) (lf 1482805) (lf 15772442795) (lf 10940022812)) (node (lf 13892706439) (lf 1507504) (lf 2072795) (lf 131953610063926)) (node (lf 1946378259) (lf 5302181903) (lf 3408175) (lf 128658296356966)) (node (lf 58827026571307) (lf 138553096503452) (lf 3539313) (lf 58827026571307))) (node (node (lf 13355835527) (lf 1396146124410372118) (lf 9298240007367613317292) (lf 11677319203)) (node (lf 96766755176584) (lf 125358017413314) (lf 1056863) (lf 15705071722)) (node (lf 103914386186389) (lf 1728595) (lf 3473723) (lf 103914386186389)) (node (lf 7315365933) (lf 893029) (lf 3219847) (lf 7315365933))) (node (node (lf 9597722763) (lf 12416639157) (lf 1666395641519816754) (lf 15704342563)) (node (lf 98966248267922) (lf 8486466154191170060422) (lf 3424519) (lf 133054732320846)) (node (lf 417827) (lf 1540282755446358086) (lf 3408215) (lf 417827)) (node (lf 97318524510351) (lf 127008828350631) (lf 100065222246416) (lf 97318524510351))) (node (node (lf 1171471) (lf 8389107765) (lf 139104933028083) (lf 15369355310)) (node (lf 118209782145171) (lf 120410416455883) (lf 3178785) (lf 131956025983066)) (node (lf 56628540203047) (lf 1794139) (lf 3342691) (lf 56628540203047)) (node (lf 16174686383) (lf 136904835915977) (lf 10939990040) (lf 16174686383)))) (node (node (node (lf 873787397950750854) (lf 12416622771) (lf 62129722712109) (lf 13087506460)) (node (lf 1187857) (lf 680003) (lf 138554707362010) (lf 13825065027)) (node (lf 6107127827) (lf 13893189830) (lf 3162419) (lf 138553901154406)) (node (lf 7181000715) (lf 1859683) (lf 3506547) (lf 7181000715))) (node (node (lf 13745036271623) (lf 101167352135846) (lf 8657969261) (lf 1597475)) (node (lf 10134659219) (lf 56630687948871) (lf 8658034801) (lf 16241942642)) (node (lf 10335993998) (lf 50033618214931) (lf 3547567) (lf 10335993998)) (node (lf 15906218155) (lf 1941733) (lf 3441021) (lf 15906218155))) (node (node (lf 13624270987) (lf 12416622745) (lf 16443662515) (lf 16241279011)) (node (lf 30238247673863) (lf 1646791) (lf 3211535) (lf 14362124374)) (node (lf 1466531) (lf 14430134471) (lf 3539287) (lf 1466531)) (node (lf 96768768688270) (lf 127558852591782) (lf 117657408552976) (lf 96768768688270))) (node (node (lf 43433863536651) (lf 68723570810909) (lf 1135043461982748852) (lf 133052584837166)) (node (lf 118209782145159) (lf 129206509461643) (lf 3178789) (lf 15435874405)) (node (lf 127005875364007) (lf 1558297154224209946) (lf 3457383) (lf 127005875364007)) (node (lf 1080961229026328720) (lf 1117024664621449416) (lf 113259898847256) (lf 1080961229026328720))))) (node (node (node (node (lf 548871) (lf 7717969971) (lf 1630362445917470762) (lf 126454038577176)) (node (lf 9731956871) (lf 16980091053) (lf 1693423836756508728) (lf 113261912113206)) (node (lf 10330428900450345598984) (lf 7315497035) (lf 3162407) (lf 16108003440)) (node (lf 1035927981061849222) (lf 1794203) (lf 3457387) (lf 1035927981061849222))) (node (node (lf 4765048839) (lf 12685058197) (lf 110016382146554406048989228) (lf 15369207836)) (node (lf 97316511015053) (lf 1859779) (lf 1711438235534524476) (lf 14631329882)) (node (lf 14698111123) (lf 7583948877) (lf 3473719) (lf 133057014022256)) (node (lf 783720904639398026) (lf 133606435250403) (lf 3252619) (lf 783720904639398026))) (node (node (lf 109960827576454) (lf 31339772813337) (lf 132506990739632) (lf 14362632278)) (node (lf 12013756563) (lf 113812943986823) (lf 3326211) (lf 117661569302606)) (node (lf 10335993998) (lf 133605092909203) (lf 3211591) (lf 10335993998)) (node (lf 15906349229) (lf 1612345848116297798) (lf 3441023) (lf 15906349229))) (node (node (lf 24740957921293) (lf 4093992987) (lf 68727597867123) (lf 100067235512366)) (node (lf 10268893331) (lf 15638012041) (lf 3408153) (lf 133055269191766)) (node (lf 1482925) (lf 1761481) (lf 3490139) (lf 1482925)) (node (lf 62125695688749) (lf 66527500754985) (lf 128652524994576) (lf 62125695688749)))) (node (node (node (lf 1335431) (lf 133602945163411) (lf 15906726091) (lf 136349643374616)) (node (lf 13892706443) (lf 12617973936) (lf 136905574121656) (lf 15369420854)) (node (lf 12416393353) (lf 1679501) (lf 3326251) (lf 16644874360)) (node (lf 7046897705) (lf 2072781) (lf 3441009) (lf 7046897705))) (node (node (lf 13355786375) (lf 1396146674501828646) (lf 139104396091597) (lf 133051376877596)) (node (lf 792713258540826760) (lf 1679561) (lf 2072765) (lf 15435874371)) (node (lf 10478020867438799962132) (lf 7583948817) (lf 3359035) (lf 138554706460786)) (node (lf 4094009387) (lf 1876069) (lf 3449251) (lf 4094009387))) (node (node (lf 5033287691) (lf 66524279136281) (lf 1990771) (lf 1876131)) (node (lf 46731190542357) (lf 127008023044231) (lf 3514795) (lf 126457662455886)) (node (lf 1335331) (lf 5704933397) (lf 3490127) (lf 1335331)) (node (lf 1360113478899417102) (lf 128108608643271) (lf 83572547584016) (lf 1360113478899417102))) (node (node (lf 112709673787531) (lf 172627352436762) (lf 68727597867093) (lf 117659421818926)) (node (lf 14429659287) (lf 50033081278475) (lf 3391773) (lf 15369715802)) (node (lf 1368103) (lf 1646745) (lf 3162467) (lf 1368103)) (node (lf 11879702701) (lf 108807751488355205353373736) (lf 138548129792016) (lf 11879702701)))) (node (node (node (lf 1597579) (lf 7852171315) (lf 1062978719843958954) (lf 95667980976156)) (node (lf 113811198697607) (lf 1597507) (lf 1990891) (lf 133053121708086)) (node (lf 50029725442067) (lf 43435743043599) (lf 3440943) (lf 131956831289446)) (node (lf 7181017131) (lf 6376087639) (lf 3359091) (lf 7181017131))) (node (node (lf 11208417415) (lf 101717107957911) (lf 1974385) (lf 11678277678)) (node (lf 1204243) (lf 1630279) (lf 25636634718) (lf 16107044931)) (node (lf 12684861581) (lf 50033618231379) (lf 3506491) (lf 12684861581)) (node (lf 90673421238059478307651596) (lf 958565) (lf 3375485) (lf 90673421238059478307651596))) (node (node (lf 10403029131) (lf 136901614297269) (lf 1666395641519685682) (lf 15704809578)) (node (lf 98966516703378) (lf 1646665) (lf 3211529) (lf 136353267253326)) (node (lf 811043) (lf 1540282755446358038) (lf 3424599) (lf 811043)) (node (lf 97318524477583) (lf 127558852821190) (lf 9664225296) (lf 97318524477583))) (node (node (lf 25839664226315) (lf 4094009373) (lf 136905641320629) (lf 126455514972206)) (node (lf 12282159239) (lf 129206509478091) (lf 3244321) (lf 133055537627226)) (node (lf 88859811084653856798556166) (lf 50033349713947) (lf 3359079) (lf 88859811084653856798556166)) (node (lf 11879686289) (lf 136905372803273) (lf 95667712540696) (lf 11879686289)))) (node (node (node (lf 1105927) (lf 12685058227) (lf 68726792478797) (lf 113260167282716)) (node (lf 1140973581) (lf 811075) (lf 2072701) (lf 13826023502)) (node (lf 6107127819) (lf 113813011087502) (lf 3326259) (lf 131957099724906)) (node (lf 90068884478223274941366282) (lf 63229100089443) (lf 3178869) (lf 90068884478223274941366282))) (node (node (lf 40133852209159) (lf 101167352135830) (lf 70926084153393) (lf 1335363)) (node (lf 10403094675) (lf 47834057990151) (lf 3162371) (lf 16643981379)) (node (lf 10335993998) (lf 63227757748243) (lf 3178821) (lf 10335993998)) (node (lf 12685025453) (lf 2007269) (lf 3539325) (lf 12685025453))) (node (node (lf 11476885643) (lf 16711622837) (lf 16309182643) (lf 16241680498)) (node (lf 47830433718279) (lf 15638012103) (lf 3178773) (lf 15369683030)) (node (lf 1859747) (lf 14430134423) (lf 3359067) (lf 1859747)) (node (lf 96768768655502) (lf 127008761233574) (lf 119856431841296) (lf 96768768655502))) (node (node (lf 43433863536647) (lf 68723570745373) (lf 2039929) (lf 136351119769646)) (node (lf 7896026202252887867526) (lf 8043708269824413548682) (lf 3195173) (lf 15436914790)) (node (lf 127005338427527) (lf 12765570287405265141786) (lf 3211625) (lf 127005338427527)) (node (lf 1466419) (lf 1925227) (lf 117657945423896) (lf 1466419))))) (node (node (node (node (lf 9518817198302440800262) (lf 92487031301390908245950482) (lf 1630362445917274154) (lf 128653061865496)) (node (lf 11745239183) (lf 16980091037) (lf 16712114409) (lf 117659958689846)) (node (lf 10330428900450345582600) (lf 1679563) (lf 3326247) (lf 16241279077)) (node (lf 3825541159) (lf 1794253) (lf 3309933) (lf 3825541159))) (node (node (lf 79187223900077411688054791) (lf 16443220149) (lf 139104396091627) (lf 126454307012636)) (node (lf 97316511015049) (lf 11953940565911115726914) (lf 1711438235534458940) (lf 1876035)) (node (lf 14698111115) (lf 5302231057) (lf 3506487) (lf 136355548954736)) (node (lf 1053936882281627786) (lf 8634112179769926238370) (lf 3375481) (lf 1053936882281627786))) (node (node (lf 109961364447366) (lf 66524279136309) (lf 16175169712) (lf 14630469667)) (node (lf 14161240211) (lf 127008023109831) (lf 3350935) (lf 119860592590926)) (node (lf 18143888220177) (lf 981902380672499858) (lf 3293511) (lf 18143888220177)) (node (lf 1433647) (lf 1612345848116297766) (lf 3473791) (lf 1433647))) (node (node (lf 42333143965709) (lf 3422904347) (lf 66528306159701) (lf 11677491246)) (node (lf 100615582834835) (lf 1663051) (lf 3424537) (lf 136353804124246)) (node (lf 1876141) (lf 2040023) (lf 3539291) (lf 1876141)) (node (lf 26941189333009) (lf 66528037642313) (lf 131951059927056) (lf 26941189333009)))) (node (node (node (lf 1597575) (lf 819754100241744018) (lf 15906726059) (lf 138548666662936)) (node (lf 113811198697611) (lf 1540280) (lf 2072819) (lf 126456051843126)) (node (lf 828746454143238280) (lf 1695823) (lf 3457325) (lf 16912449637)) (node (lf 1400875) (lf 1679517) (lf 3457393) (lf 1400875))) (node (node (lf 10134610055) (lf 1396146674501828630) (lf 139104396091565) (lf 136349911810076)) (node (lf 96766755192972) (lf 1876169) (lf 16980549821) (lf 15436636262)) (node (lf 10478020867438799962124) (lf 7583932433) (lf 3391803) (lf 138555109113976)) (node (lf 3020251149) (lf 827491) (lf 3539321) (lf 3020251149))) (node (node (lf 5033385995) (lf 66524279021593) (lf 64329148424243) (lf 15435874339)) (node (lf 10182981059645553156114) (lf 7896134315035445444742) (lf 3547567) (lf 128656685744206)) (node (lf 319523) (lf 1761367) (lf 3162451) (lf 319523)) (node (lf 1360113478899384334) (lf 128108608643239) (lf 85771570872336) (lf 1360113478899384334))) (node (node (lf 918828891648401546) (lf 172626681348122) (lf 68727597867061) (lf 119858445107246)) (node (lf 12282159251) (lf 58829979607051) (lf 3490077) (lf 126458467762266)) (node (lf 30239724216359) (lf 2039961) (lf 3260771) (lf 30239724216359)) (node (lf 132503030849709) (lf 136905372803303) (lf 85772107743256) (lf 132503030849709)))) (node (node (node (lf 1335443) (lf 4094107701) (lf 1941613) (lf 100066027552796)) (node (lf 13892968591) (lf 581699) (lf 1990875) (lf 136351656640566)) (node (lf 50029725442059) (lf 12322848423038629232654) (lf 3457327) (lf 133056342933606)) (node (lf 3154468875) (lf 6376087631) (lf 3391859) (lf 3154468875))) (node (node (lf 13355901063) (lf 101717107859607) (lf 70926084186217) (lf 12214255651)) (node (lf 3422773267) (lf 47834058006599) (lf 8658067577) (lf 16107724912)) (node (lf 846763051944411276) (lf 63228026200147) (lf 3522875) (lf 846763051944411276)) (node (lf 11879686315) (lf 1876195) (lf 3391869) (lf 11879686315))) (node (node (lf 10403045515) (lf 12416639129) (lf 1666395090623021106) (lf 16107044899)) (node (lf 1237015) (lf 598087) (lf 3227913) (lf 138552290541646)) (node (lf 1368227) (lf 1540282755446259734) (lf 3473751) (lf 1368227)) (node (lf 96218744414351) (lf 127558852821158) (lf 13087408144) (lf 96218744414351))) (node (node (lf 25839664226311) (lf 8389107757) (lf 139104933028021) (lf 128654538260526)) (node (lf 14429642887) (lf 129207314800843) (lf 3293473) (lf 136354072559706)) (node (lf 88859811120682653817520134) (lf 1558297154224275530) (lf 3408231) (lf 88859811120682653817520134)) (node (lf 16174686381) (lf 1080992019110461640) (lf 100065759117336) (lf 16174686381)))) (node (node (node (lf 1543626759) (lf 16443154611) (lf 68726792478765) (lf 117658213859356)) (node (lf 2214731791) (lf 1630403) (lf 70926889558125) (lf 14362001475)) (node (lf 10537361555) (lf 13893189774) (lf 3359031) (lf 133056611369066)) (node (lf 129204361732267) (lf 106993846205060452603936802) (lf 3277173) (lf 129204361732267))) (node (node (lf 22541666230281) (lf 101167352037526) (lf 13577380161132188991536) (lf 1597603)) (node (lf 10403111059) (lf 98530627489893313900199942) (lf 3187075) (lf 16644595832)) (node (lf 1261718) (lf 63228026183699) (lf 3195205) (lf 1261718)) (node (lf 11879686285) (lf 1892455) (lf 3359103) (lf 11879686285))) (node (node (lf 13624369291) (lf 16711622809) (lf 133605898215603) (lf 16644333688)) (node (lf 47832447000599) (lf 13490512009) (lf 3227925) (lf 126458199326806)) (node (lf 10773348927599370633250) (lf 14430036119) (lf 3391835) (lf 10773348927599370633250)) (node (lf 96218677297294) (lf 1908841) (lf 9664503824) (lf 96218677297294))) (node (node (lf 9961593089371192508422) (lf 12685058205) (lf 66528306077753) (lf 138550143057966)) (node (lf 1253401) (lf 8634058123378647646346) (lf 3227941) (lf 15704342629)) (node (lf 127005875298439) (lf 14698569883) (lf 3309929) (lf 127005875298439)) (node (lf 3691421747) (lf 59930565173291) (lf 119856968712216) (lf 3691421747))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14522bac5c10ae9 0xc7a398c5790b5a 0x16b42d5473380b2 0x16ac2d6858c8e6b) (w 0x16ae1d283d48b1b 0x1202288c5c10a21 0x16fc25a473787c2 0x17042d3473989a2)) (q (w 0x1cf6039831e8e77 0x169a2dfc5c10b7d 0x170429645758aea 0x15042b485008a5b) (w 0x15ea39fc2a702be 0x16fc2d347418996 0x1cdc3a1c4b50b7f 0x1cee39d851e8e8b))) (q (q (w 0xc7a3a3c2c70635 0x5cc0e5474980ae 0x1d362e484b48e97 0x7323a7c0e90285) (w 0x16c428d47518332 0x57c10384fb0a37 0x1d5607c81448ea7 0x1d5e16e83d107f1)) (q (w 0x128a111c22308f5 0x1d6625b846f04e6 0x1d6e0f483e9087d 0x10fa3aec02b008d) (w 0x10641f084850b1a 0x86c107458d896e 0x1d8621384428ebf 0x50a26fc5a509bd)))) (q (q (q (w 0x3b409f476381da 0x1d9e04b81408ecb 0x1da635086450035 0x1dae33280970d09) (w 0x15323b6c36f0e19 0x1324291454d8ad6 0x15762e0855c8edf 0x14ba3b8c4cd0a69)) (q (w 0x1dc42b247738b72 0x1a94324801a8ee3 0x1dd62ae85b48c93 0x1dde37c83950dd1) (w 0x1de633186c30035 0xa4c3bdc1bd0511 0x131c2a1477d851e 0x17162e284b48eff))) (q (q (w 0xdb43c0c38d0565 0x1e160e082908f07 0x1e1e35286ed0f05 0x1e2633780970d8d) (w 0x1e2e1cb83990db1 0xe5436e86a10f05 0x192404686c68f1b 0x1e4626585168f1f)) (q (w 0x8c2288c5110b69 0xe5434447938486 0xe5437647958d0e 0x193400d47978dba) (w 0x1334293464d8566 0x15562d68554899b 0x15462d385c10aa1 0x6a3ccc48306ae))))) (q (q (q (q (w 0x171a31cc6830c72 0x12d428b879b8b22 0x43a3cec1cf0a2f 0x14623cfc25701d6) (w 0x1e860e78519899e 0x7b414847a38ab6 0x16da3d3c2850f4b 0x25c0a247a98b72)) (q (w 0x1eb604681408f57 0x19fc3d7c1ed02d5 0xe243c347b18cc6 0x1ec638887b08f0f) (w 0x5aa3d9c09703b5 0xa9a322c6dd0c8a 0x198c0b547b58a7a 0x131c28146638e22))) (q (q (w 0x22c0a044c782be 0x1ede072813e8a07 0x1ee60ab815b0481 0x1eee14f82a306c5) (w 0x14823dec1f30519 0x8cc13587bf8ee6 0x1f0e092813e8f83 0x154c3e2c5b90abd)) (q (w 0xc823e4c3790f8f 0x7cc39447cb858e 0xfbc36f47cd8cfe 0xc1c18f47cf8dc6) (w 0x7dc14847d1812e 0x18223eac2850fa7 0x8ea3ebc60f0972 0xb4a3ecc15702b6)))) (q (q (q (w 0xc1c15947db853e 0xc6c3efc2a10fbb 0x1ebc10e823a8fc3 0x3523d7c7d902f6) (w 0x4fc11280bd0266 0x95c14780eb0f3e 0x4ce0bd81de81ab 0x1c5c3cfc3390ddd)) (q (w 0xa7c15283dc8fb3 0x111c0dd81d88fc7 0xf841e447e583de 0x18d4334801a8fcf) (w 0x1eec3dc801a8c6b 0x1a74320801a8f73 0x60e0ab81828c83 0x12322e4c56b0b91))) (q (q (w 0x11223f4c3b9077a 0x132c2c747eb85c2 0x16062e085808b1f 0x9b22e0c2cb0641) (w 0x9823f6c2790332 0x16b42cc47ef82ca 0x1fc620b84468b33 0x1fce14f82a10635)) (q (w 0x1fd634481730ddd 0x165c3fbc5b90a41 0x1fee08f813e8ff3 0x12123fec2210511) (w 0x111c37147ff8b4e 0x200e20b84191003 0xc82402c3bb0861 0x1ea42d44807806e)))))) (q (q (q (q (q (w 0x202e2d884bc9013 0x20360af800709f6 0x165a407c4670905 0x1fe411748118b72) (w 0x169c24147f988a6 0x1656259859509a2 0x8bc409c73b0905 0x12cc2ca845506a2)) (q (w 0x16560cc81d086a3 0x11240ac4170885 0x12f4003481785c6 0x48c0a044bd897e) (w 0x15de3b98576897f 0x115240cc1f30891 0x1cec242481b88ca 0x6dc0d3473b8462))) (q (q (w 0x207e2dc8512903b 0x66433e452f8a5e 0x208e102826e9043 0x14da412c17303a1) (w 0x119425244cf899e 0x209e06b81448a6f 0xf2a414c093063d 0xedc1d4482b82e6)) (q (w 0x14b42da43a982ba 0x20be0498142905b 0x1ffa1a8c46506a1 0x1efc11647ff87c2) (w 0x20ce10284569063 0x20d602e80590281 0x9a22cbc81f0b2d 0x16442c248378f7e)))) (q (q (q (w 0x6e40de81da9073 0x20f6102826a9077 0x160a41fc199080d 0x210e29088418b72) (w 0x110a422c4cf04d1 0x207c2c1484787e2 0x8b22c1c409039a 0x16c42a7481f82e6)) (q (w 0x1522424c53d0a9f 0x119436b45498b62 0x24c04b86349097 0x1d3e049874e909b) (w 0x8c2427c2e30165 0x1064253485182da 0x215601a814290a7 0x15e242bc0ef027d))) (q (q (w 0xe1c15945798b5a 0x216e04b831e90b3 0x72c1e383ff087d 0x21761fc844287ff) (w 0xaca42fc3650565 0x1fdc2af486186d6 0x15d62ba83c68abf 0x4fa3fbc0c7027d)) (q (w 0x21961208863818a 0x217a3dfc7bf045d 0x15ec1ff4867870e 0x1324265858b0a2a) (w 0x147c291852509a2 0x12cc12683e10462 0x68c0ef43ff82e6 0x132e41c84068993))))) (q (q (q (q (w 0xc6a268c3c1087d 0x1444253451f853e 0x12cc0cc8419039a 0x148e0e287848a23) (w 0x1da23c2c0970645 0x902434c649072a 0x4fc062886b8306 0x17cc00d486d81de)) (q (w 0x78414945f38bf2 0x1b2c1cb86ec90df 0x208c10287be90e3 0xa4c11082908f7f) (w 0x21ce0b281fb1047 0x20443ac0470155 0x1c405853c90ef 0x10401d880b854e))) (q (q (w 0x40408280cd0192 0x8741474879828e 0x20323afc75f041e 0x11ea43dc1ff0406) (w 0x1bda257c4af044e 0x190243ec6d5072e 0xa3a43fc649072e 0x2040a0488184c2)) (q (w 0x1a241cb86849107 0x17ec1cb85fe910b 0x22261568370910f 0x1e2c36383950d89) (w 0x22361ef848c9117 0x504447c0bf0285 0x1b741cc86ca9123 0x19041cc87689127)))) (q (q (q (w 0xa4c0de828e912b 0x1a7244cc1fb112f 0xe1c15986a10732 0x1b3c1cc86e09137) (w 0x176c1cc85d8913b 0x19ac1cc866c913f 0x1b8c1cc86d09143 0x1bc41ff86f69147)) (q (w 0x19bc2ff86ef0de6 0x1b6408c861e87ff 0x1b7c1ca86ee914b 0x19b41ca866e914f) (w 0x17f41ca85fe9153 0x1b8c1ca86f29157 0xe9e1db83a6915b 0xc6a457c2db059d))) (q (q (w 0xf4c1d442f785ee 0x22ce104823c9163 0x16fe25a85bf0905 0x1f142e148b588ca) (w 0x22e625a8377116f 0x22ee01f824f0209 0x8141bc855f045d 0xbb4405455f8672)) (q (w 0xc2c21848bd85d2 0x22fe20c84028863 0xb601682df008d 0x202a16fc3ef0891) (w 0xaca460c33b066a 0x70421848c386da 0x158a462c4490886 0x10241bb85850b22))))))) (q (q (q (q (q (q (w 0xa4023456385d6 0xd8a2c2c0b3015e 0x17c3a448c7858e 0x131429c854a8e93) (w 0x50a464c00705e2 0x20409d48cb8112 0x133626685588277 0x17242ac48cd845e)) (q (w 0x170c25a45c9896a 0x23462db85b9119f 0x16e42e148d38942 0x150c15345c38b6e) (w 0x12d43cd857a8a87 0x15662b585588af7 0x170e25a85c3094d 0x9bc3cdc4cf0b95))) (q (q (w 0x20b425348d5896a 0x14a629d852891af 0x236625a822f0b96 0x185246dc0df049a) (w 0x9e42e148dd84f2 0x238613c826a91bf 0x129a471c2430525 0x8ca2dbc5b90b6e)) (q (w 0x20a416948e58a52 0xd40c142d38636 0x14f2473c23b047a 0x14f6153856d0b62) (w 0xc7a474c3e10789 0xe416748eb8112 0xf52476c3d507ae 0x123c33f48ef87f6)))) (q (q (q (w 0xb4a479c4b911e3 0x23de15988f585ea 0x141a2a0c541054d 0x12d2283c2a70efe) (w 0x212415345c78b8e 0x15962b585648eff 0x19e23cdc79b0969 0x9aa424c6750e8a)) (q (w 0x22dc1bc479b8f36 0xfbc22148b7896a 0x1fde06187f691f3 0x50a47dc111027d) (w 0xea247ec13f00ae 0xa7c45843a9854a 0xe9e0ae83a69163 0x602108c15b0421))) (q (q (w 0xa8c1a3418182ae 0x11e61de8478868f 0xb3a1d5c15d0755 0xa8c1a442cf853e) (w 0x6960ac81a48693 0xbf20d3c159034d 0x55c0c242fd8542 0x1d5e1dc8756830b)) (q (w 0x83a168c29f05a1 0xef4111420f82b6 0x11ee1de847a8447 0xbfa0d4c1590351) (w 0xee41fb42ff8542 0xfee1dc83fa91ff 0xfe2219c3bb0865 0x23442643f98772))))) (q (q (q (q (w 0x20760ac881c909b 0x672457c29f115d 0x12ec39b419d82a2 0xfae1d883ea8e6f) (w 0xfb2178c29905e1 0xed423843ed8762 0x81e0a9820688e3 0xd02212c3b30849)) (q (w 0x53c0bb43418536 0x5d60a7817482ef 0xafa160c2970581 0x5541d042bf852e) (w 0xe7e0aa839e8743 0x13221d1c1550745 0x12ec3ad44c98116 0x1d7e0ad875e8eb7))) (q (q (w 0x1eba3a9c1530ea5 0xa6446447af8516 0x22f614c88bc9193 0x1f82460c29b1181) (w 0x130c0034901855a 0x131626280068987 0x9a003c4c1000d 0x13ec0af402789a6)) (q (w 0x134e27e815e8983 0x57a27dc4ff02bd 0x143c0da415f8a02 0xa9e29f82a6836b) (w 0x13b225ac5cb0969 0x16b427344ed8b72 0x9e2d6802689cf 0x13a20dac5910369)))) (q (q (q (w 0x15ac27744e98ad6 0x13ae29d84ea89df 0x15b2278c53b09e1 0x16c428244fd8b62) (w 0x14062d8850889ff 0x134a003c5b3000d 0x16cc15344d38b66 0x135e2d284d6854f)) (q (w 0x15ba27dc5a509f5 0x15a427045058b12 0x13de2b484f689c3 0x130a284c5690a8d) (w 0x15a42a044c38ad2 0x13e629c84f88a1f 0x1472286c5390a19 0x14e4262451d8a72))) (q (q (w 0x55e0ab801a898b 0x6a0b1c1630035 0x53400d415d82ba 0x5660ac801a829b) (w 0x6a0adc15b0035 0x18f400d416182c2 0x14ee325801a8a73 0x6a29fc6510035)) (q (w 0x196400d45418cba 0x15a6309801a8a8f 0x6a2b5c65f0035 0x174400d456d8caa) (w 0x36006816a8037 0x5aa009c01302d5 0x18fc0b54017802e 0xe8614e83a082d7)))))) (q (q (q (q (q (w 0xe8a1cfc29d073d 0xebc1d043a3853a 0xe7e1d7839e8743 0xe9a1d1c3af0745) (w 0xedc1d5456f854a 0x12be1de84ae8757 0x5320aec2a502b9 0xa5429c414d8c76)) (q (w 0x14e6354853a852b 0x14fa0b5c6ab02d5 0x1aec2a0453b8d5e 0x150635b85468a7f) (w 0x15aa2a3c61b0ad1 0x1acc2b645698d7e 0x6e2eb801a8ad7 0x157a2b6c2b11201))) (q (q (w 0xfe4224455f872a 0x162642e88050382 0x164633486730565 0x56a2d2c11911c1) (w 0xd1a2d6c013001a 0xe3c30a45b18fee 0x16ce46787730b4a 0x21322dcc66f1152)) (q (w 0xd7c0a1813f018a 0x16cc1cb866b0fc2 0x19fc2dc81fd0ce6 0xe9c230848f03fa) (w 0x125433785910cd2 0x16e61c6867e8b67 0xe3c1bc81190c29 0xccc3a685650b97)))) (q (q (q (w 0x21341ad83208ba3 0xe5c454866b068a 0x19bc2c885b30ba2 0x17463e288ce8b67) (w 0xa22309c2eb1171 0x122c0fb828f043a 0xc2c1c788c5088e 0x12e425b86790cfa)) (q (w 0x19cc230848f0cfe 0x18fe25b88f08c7b 0x18fc33e83670b61 0x19a41d385b30c7a) (w 0x1cda1d3c4950b22 0xf9439f45b19012 0x89c14743e587c6 0xe9c247847b0446))) (q (q (w 0x18f646e84a48b67 0x22a439c85b5071e 0x16cc239867f06ce 0x16ce1d384630b22) (w 0x16e231fc265080d 0x16e62c8867d096e 0x11cc1c784890ef9 0x16cc2c885b908ea)) (q (w 0xe1c2c843a7874e 0x15441aa43a7874e 0xbcc16945518906 0x16ce216885c85e7) (w 0x1cc2dcc1110281 0x194602d82fe8c97 0x201232ac3210636 0x196622184490382))))) (q (q (q (q (w 0x464253877506f5 0xdc0a1465d84f2 0xaf415b880a8cbf 0x1dd614182908d57) (w 0x15ca061c0c3068d 0x1d1c33547f7898a 0x18d2404c2e705d6 0x18d60098017001a)) (q (w 0xa3c148825b03ee 0x5b41ed480b8ce6 0xadc46048b987be 0x19fc1c6859091bb) (w 0x23c6005812891c3 0x19dc33c84190b85 0x1184061810e8b87 0x114144821d044a))) (q (q (w 0x7dc0fc84af0516 0x2314223880b079a 0x222418d88290b86 0x19cc17588090cd6) (w 0x125433b8373074e 0x185413c83070616 0x123c33f8591071e 0x202e2e8837a9013)) (q (w 0xe3c30a81191012 0xfbc46248098b22 0x185413c85c31053 0x202433f8673071e) (w 0x16441d38495091e 0x202619983548c2b 0x164430a83870cdd 0x3c41a283628c2b)))) (q (q (q (w 0x19ac1638321109a 0x125c33788a9072e 0x19f230ac3a70c2a 0x19fc33c84b71052) (w 0x19cc334878111e6 0x185630a83a7092a 0x784479c2710521 0x240e19f88bc9203)) (q (w 0xa3a2a8c0df0aa1 0x97431a49058486 0x78447149078ce6 0x242e13c84a49213) (w 0x12942d2844f06f1 0x24362158446889f 0x55a487c8ed0ce9 0x9342a849118062))) (q (q (w 0x15fe287857e8aa3 0x1096212850f0b0d 0xfae269857d07d5 0x155a2bec7f7073d) (w 0xe741a984031072 0x155e19c82eb0576 0x50a2c3c0850285 0xc1446447f781ea)) (q (w 0x108c210873e9227 0x245e44c8292922b 0x246608880d7027d 0x113a48dc271051d) (w 0x13ac43c444f8232 0x247e12b8916923b 0x1292490c03306c5 0x1ea4491c2431236)))))))) (q (q (q (q (q (q (q (w 0x19ec23288cf116a 0x2386470867d0c2a 0xd0231ac6730c69 0x1cc09e477f8efe) (w 0xe6c22b413d8222 0x249e0fc8446924b 0xdf4494c91906a9 0x24ae20c84a086fb)) (q (w 0xa42496c2870521 0xe7c229492f83f2 0x24ce24a867a9263 0x24aa49ac2431235) (w 0xb741eb492b88ca 0xc4c1ab493787ba 0x24ee113847a9273 0x8f23b0c2e10ec1))) (q (q (w 0x98c252493d818a 0x1f143d4845506f2 0x98e2e288cf0b32 0x233c3d4838b0c79) (w 0x19f433f867b08ca 0x19bc19c82628c7b 0x19f433d84650c7a 0x125c131c66d0cfe)) (q (w 0x24fe24a82628c7b 0x250615682e10cb1 0x98e49f82630c2a 0xbac20c863f06f5) (w 0x19fc49f86770b86 0x21043e2863d0cde 0x98e1318679119e 0x23822e1c2bb06a5)))) (q (q (q (w 0xfc432c463d86ca 0x18f4131463f855a 0x1f14494837884c7 0xce42e288cf0aaa) (w 0x18f41b2866c8c7b 0x19a43c083890cde 0x123c33d82630ce6 0x142c0ce426384c6)) (q (w 0x964146450b89f6 0x238603981408c7b 0xf5c1ea80390301 0x8fc10d82109253) (w 0x3d40bf821b8482 0x250e2148442927f 0x25161ea82db11d9 0x12324a3c25f0525))) (q (q (w 0x11424a4c47704aa 0x21824a5c5c50b32 0x19a4339894d870e 0x240a4a7c2630cde) (w 0x2dc45e4903866e 0x240c228845708d2 0x2546248867e9207 0x14f22e1c3390b85)) (q (w 0x115c22a839f08d2 0xadc332823d03fa 0xd541a980d701be 0x17142ac85990b86) (w 0x199c338848b0e9a 0x19a433988610602 0x19b419c836f0bea 0x253c33d826306ce))))) (q (q (q (q (w 0x37415b890288d3 0xd541a9837706f2 0x17142ac85650b32 0x25141cd83390e9a) (w 0x19a418786330ce2 0xd9c336836f0bea 0x11a44a7867b04c6 0x17242e1446987fa)) (q (w 0x18ce2cc85c48a7b 0x14f433a846912a1 0x19ec4a783670cda 0x15941be446984c6) (w 0x19dc175874d0ab2 0xd9c336833908d2 0xdf6131867b129e 0x98c1be836b0c29))) (q (q (w 0xdf627e84c084c7 0x502227c279089d 0x118c24644698112 0x199e16383d48a7b) (w 0x19c618d82db05a5 0xbc2481c0f10ff5 0x15122a4c7b50a92 0x96414742a7854e)) (q (w 0x143c2d084708a8b 0x25161ef83da8b43 0xc7a404c0d71011 0xab447a494f85f6) (w 0x1d1c328832091eb 0x17c0a04651858e 0x111a4a9c32312a3 0x714148495583ee)))) (q (q (q (w 0x25660fb8957888e 0xd5a4adc7490281 0x1d0c242495d856a 0x2586053804492bf) (w 0x231a4b1c0890641 0x23ba4b2c0c7017e 0x166a4b3c3d505c2 0xb14190459b8ab2)) (q (w 0x25a619c8354858b 0x21224b5c33906a5 0xce42a8484988ca 0x1ce43ff455188ca) (w 0x19942a889328fff 0x19bc426811f10ae 0x230c2fa867d0cfe 0x1954430885f0cda))) (q (q (w 0x164416d83210716 0x19cc131866b071e 0x17244b545518cd2 0x19f442e88489267) (w 0x98c3358367058e 0x24cc33648498ce6 0x15b418582b51092 0x98c3358393055a)) (q (w 0x21262a8867f0cde 0xc6a499c77104d9 0x25be16d896d8702 0x98c33583870b22) (w 0x37c11845919092 0xab42a883929093 0x125c2c8867b0c2a 0x1e022a8c5910cf6)))))) (q (q (q (q (q (w 0x19a4339859186d6 0x25c624885508c2b 0x19a433987810aa1 0x25d616d865492e7) (w 0x19ac4b88973055a 0x7f411d426384c6 0xb6c3b0865492e3 0xe241314973855a)) (q (w 0x11dc24642638aa2 0x15460fb89070c6a 0x170c2a987c50b95 0x21841b3866d0672) (w 0x19ec33a86730cd2 0x19f41fa83ef074e 0x98c25c8679096e 0x243a1d3c66b0cde))) (q (q (w 0x19ec33b83ab0aae 0xd9c23a89430cda 0x18d4246836b10c2 0x112420b81f7120e) (w 0x19cc33483a70886 0x12e433c866b0cde 0x19fc13184b70cfa 0x37c08c855e874f)) (q (w 0x19f430a83a68aaf 0x170e33c82630976 0x19cc33482e10f01 0x19d625584428b97) (w 0xe9e2e183a70b96 0x8c22e1c4cf04d9 0x110a2e5c5670a52 0x157a33bc2b30616)))) (q (q (q (w 0x23e4338490781be 0x21841b383070616 0x12dc33e86730cd2 0xe9c13184b90cf2) (w 0x185630a890f8cfe 0x19e44b9c9730f01 0x19a430a867d0976 0x243c1d382630ce6)) (q (w 0x12dc4a6867c874f 0x19fa30ac6730cd2 0xe9c13186150712 0xe9e17083fa84c7) (w 0x123230ac4790919 0x3bc1084669844e 0x245233ec23b047e 0xde233fc46f08da))) (q (q (w 0x47c31c490f8232 0x25e60f881dc92ef 0x24524bdc279094d 0x25da4bec3e707d2) (w 0x2dc3a949778242 0x26061c782b292ff 0x1a3400b80130c71 0xc40ea81809307)) (q (w 0x261e0f981d8930b 0x40a4c1c00d1305 0x4441364103819e 0x262e0f781da9313) (w 0x1f224c6c18503bd 0x77a3e4c96b0672 0x21824b5c1dd103a 0x25c190498f9286))))) (q (q (q (q (w 0x260e34689829323 0x9fc4c9c25b051d 0x265e0fa8774932b 0x2aa4ccc27f051d) (w 0x9fc4c1499b805a 0xb942c2499d8506 0xc2c42e42e58166 0x268608c87ec933f)) (q (w 0x214a4d1c1f3088d 0x269613c87ed105a 0x1cea4d3c20508a5 0xf541ee83df02da) (w 0x7be0f784468e77 0x1f0a4d4c5190399 0x3040ad47c381e2 0x26b60c2896a9357))) (q (q (w 0x26b24d7c0bf0281 0x4a24d6c98d00ba 0x1744b549b18e92 0x107c25149b383be) (w 0xb4616d82d0936b 0xfbc40c49b786c6 0x26e60bd823e9033 0x26ee0ac815703bd)) (q (w 0x26f614f82a10f09 0x19224a9c08d12a5 0xf724dfc0f701e2 0xd7c46549c18302) (w 0x270e297826c9197 0x1fda4e2c0f70285 0x20c413547f78126 0x73429782689063)))) (q (q (q (w 0x734484822e8a5f 0x14cc29887910ede 0xb841ed49c784d2 0x272e16383dc9393) (w 0x27024e6c1270281 0x60c10d49cf858e 0x268413c88d693a3 0x81422a49d38966)) (q (w 0x275e3f4870c93ab 0xa9e14b82a7057d 0x72a15fc81108a9 0x81411644558a32) (w 0xee433386fc93b3 0xebc4064667876e 0xb8422149db853a 0xd8c01982d093bb))) (q (q (w 0x2744018821a85a3 0xc401983dc93bf 0x3d407787688067 0x2400880fc93c3) (w 0x9a40b6897093c7 0x25c628c84cf0396 0x8fc11d80f51355 0x279e1f783d693cb)) (q (w 0x27a60ff827304d1 0x27ae07280e90c91 0x50a4f6c38f1185 0x27c60e789ef80e6) (w 0xc8401b80bf10d1 0x27ce44581430282 0x226614988f91131 0x125408887ed0de1))))))) (q (q (q (q (q (q (w 0x14dc4f586f5027e 0x188444c86f71112 0xb6c3ed82b3071e 0x2240e386a50f2e) (w 0x105c44589f30126 0x12b437c8271094e 0x1bd24fac4b3051e 0x218424a86f70a6e)) (q (w 0x1ea44fa856d0caa 0x1cc0e785130ee6 0x12cc25686f913e6 0x9c4352888b0f2e) (w 0xe5414981e1051e 0x2f4022810e93eb 0x24c2e040bd827e 0xc8416187dc8b83))) (q (q (w 0x27ac05e47dd863e 0x170443487dd0112 0x222c4fa8173114e 0x2f61ca86a50f2e) (w 0x149c0cb84e910f1 0x1bd4102822f0a5e 0x9e428886f1092a 0x7ac35186470dd6)) (q (w 0x2f444c837093ef 0x2240e382b30616 0x27d40b988a70fba 0xe5444587970d4a) (w 0x1f7616189c8817b 0x5cc453816d017a 0x8f205ec88b13ea 0x2152431c0ef10c6)))) (q (q (q (w 0x279443186490126 0x1a9444580bd0d12 0x5c43440bd872a 0x21a244cc797001a) (w 0x2262453c0f501de 0xa441298447038a 0x3140e3886a9133 0xe543c5878f027e)) (q (w 0x222c45381430126 0x1bd423286f89393 0x27e624a849113eb 0xeac1ea82c30f01) (w 0x1bc43f68777091e 0x120c24283df13f2 0x1dcc39a82590dee 0x12cc0e785130a2a))) (q (q (w 0x1cc12186a50f2e 0x5b408f86210222 0x4fc06289c90482 0x24c1ca878b0f1e) (w 0x2f444588a70286 0x7ac44c88ac9393 0x177405e89c903c2 0x222c45381430112)) (q (w 0x81437a4899872a 0x266c18e49c9892a 0xc764308307061a 0x266e445808913e5) (w 0x272437a83510df1 0xd461ca84950922 0x37c31089f71159 0x22ac180838f1286))))) (q (q (q (q (w 0x1bdc1b788610916 0x1e5c24883510df2 0xd4612183950d4a 0xdbc45580df13ed) (w 0x27263ca8243072a 0x27ac09f81111349 0xe4c18089c91112 0xd4437884b30c42)) (q (w 0x266c2ee89f300e6 0x1be405e88990f2a 0xb0c1ff49c9872a 0x2184159865501ae) (w 0x47c1c7813f1186 0x1e5c21a81eb1392 0x1e2c3c781c70d4a 0x1cc1a8888b0126))) (q (q (w 0xe544cd85dd13e6 0xffe05e88990f2a 0x96c1858955002d 0x122c17083710566) (w 0x1e5c1ff88ad118a 0x24c3c5878f0d4a 0x27cc03983511116 0x1e541ca899b0bba)) (q (w 0x1e021ffc0bd1132 0xffc1c6878f92ea 0x17744f9807306a2 0x1a9444587971336) (w 0x22643ca80bd072a 0xb7616e87da817b 0x25421a8c2db0fb5 0x23418f888b011a)))) (q (q (q (w 0x50205ec88b017a 0x4cc3ed43ff8242 0x244a9805d13c6 0x1922099c1410286) (w 0x2fc1908749006e 0xe543c481430282 0x2f644580bd0f16 0x18e03180651019)) (q (w 0x110a032c39d08a5 0xf7447f43f587ea 0x1e2e28b81d08f13 0x98a3cac1730f39) (w 0x211425a47db903e 0x21160f885e8903f 0x1c24009800d0a7d 0x22b60f6800c9133))) (q (q (w 0x69a4a8c1ed0b59 0x7624cdc1d90372 0x5ac009800d02b2 0x5ac009800d02ae) (w 0x3a404881429393 0x27de09287b693e7 0x76c0ec80571221 0x272600b89c89223)) (q (w 0x50a1bfc37f0691 0x2440b149f98062 0x24dc16749fb8116 0x27fe21781ee93fb) (w 0x216a1a1c3430251 0x3e40a14a0185ea 0xb440bd80989407 0x281617083f885a3)))))) (q (q (q (q (q (w 0x76c0ec80910309 0x282606d8878940f 0x282e26385730741 0x217a506c3650f01) (w 0x9740064a0f871e 0x20404287b89423 0x212c3694a1381f2 0x17b423285e89097)) (q (w 0x285e1108260942b 0x1a3a50cc39d0d1d 0xaf446e4a1b8576 0x287603c85d291bb) (w 0x287e17682e91181 0x1be09b830d00dd 0x28862f2832d0e39 0xe4a511c32d0d8d))) (q (q (w 0x74c1484a25855a 0xbc01a81dc944f 0x105424a83a89453 0x123417083f69457) (w 0x10fa23cc47907ef 0xfbc2224a2d87c2 0x28c64208404945f 0xdea519c5190ab5)) (q (w 0x122c1d34a3585d6 0x28e60cc8404946f 0x16ae17082db0b55 0x28ee21483f10565) (w 0x28f6020803f0e7d 0x202a51fc2590475 0xce4487480b8232 0x290e0e284469483)))) (q (q (q (w 0x2192522c15713c9 0x49c0ab486581de 0x1ee43b44a47824a 0x7b4142828c9493) (w 0x77402c81d89497 0x25a42cd845680b3 0x97c147459b8672 0x4c00b856a949b)) (q (w 0x293e12e87011422 0x260a286c50d0a95 0x7d44c1454b83ee 0x2214433868694a3) (w 0x1a34341830f0732 0x3940748638910b 0xeae15283aa94a7 0x30a05ec34f0179))) (q (q (w 0x31c1bf40c386ba 0xdfe1dd843086bb 0x294a218c0f913c1 0x5c2d649e181d6) (w 0x14de25b85368b5b 0x25a2429c4b910a5 0x3a42c34969872a 0x276e0aa89da94a7)) (q (w 0x1dfa51dc3bb1475 0x2c49f477f8536 0x16861da85a0927f 0x26922a4c2990a91) (w 0x1fa41fb49a58972 0x1d1625d874487ef 0x22d243bc00910ed 0xe5c2b14a55896e))))) (q (q (q (q (w 0xbce15682f28ac7 0x25f248ac3b31229 0xecc33f497d8762 0xf961d883e48cff) (w 0x16b2168c03105a1 0x12ec49545ad82d6 0x184e1cb86129257 0x15423e4c3950f91)) (q (w 0xe0c17f455183e6 0xbc4904a5780be 0x34408f806e9243 0xf1a037c01104fe) (w 0x2447840d1873a 0x7144e4863491e3 0x296622484470772 0x296e12982810519))) (q (q (w 0x76402c81bb034d 0x297e129828c94bb 0xf22530c2ad1009 0x3bc45943c98576) (w 0x844005818294c7 0xee41dd84448423 0x297652e844694cb 0xfe2533c02f047d)) (q (w 0x9641494a6194c2 0x29ae08f885694d3 0x55a536c17b07ed 0x8fa537c01302d6) (w 0x174488423f94da 0x104e20983aa9223 0x24de1eb893707f5 0x1b54538c32d0bd5)))) (q (q (q (w 0x1904196801a94e7 0x134c295825094eb 0x134e531801684a3 0x14ae38d83e10e5d) (w 0x50a531c2a906e1 0x2840984a77810e 0x15443b40a1820e 0x4c610e88e6820f)) (q (w 0x55a162c0930589 0x26ea0bcc9e502f2 0x201a53cc0ef01ea 0x9e429b4095812a) (w 0x1c5c1f0872a94f7 0x1c4c1f0872094fb 0x2a0600b89ba94ff 0x7b40b588ad0026))) (q (q (w 0x4c00b853a9507 0x94c456c1ed115a 0x5c2b44a858dfa 0x2a1e386800d0026) (w 0x2a260f6825304b2 0x24f24fec9fd07b9 0x5e453c87ab01de 0x1eea0bcc9bd012e)) (q (w 0x24f600787690862 0x129453cc67f094d 0x1b9423286e89517 0x2a3e1758408951b) (w 0x111a548c253051d 0xce42284a93885e 0x2a56198891488a3 0x1c3438484650e21))))))))) (q (q (q (q (q (q (q (q (w 0x1de42328898952f 0x3400980170ad2 0xcb43694a99952e 0xcb436b4a9b8bd2) (w 0x4c00b815c953b 0x55a54fc3b7001a 0x5ac0098aa1802e 0x2a7654e85ec9547)) (q (w 0x2a9639484650e49 0x16f2511ca230bb9 0xe7447445bd89e2 0x147e28f8670954f) (w 0x4b406480cb00c5 0xb6c1594063825e 0x1cfa064c3630f76 0xc942a1412d88de))) (q (q (w 0x299a338c4c70a87 0x29842244a678062 0x2aa6079823c94c3 0x2aae25b88d10a6d) (w 0x2a7a556c205045d 0xc5a557c48d04ba 0x732558c74d0a9a 0x181c515818f1386)) (q (w 0x7ac13c81190a22 0x1cc04486090b9a 0x1d1c301831f10ba 0xe3c2f7885b0bea) (w 0xd9442f87df0616 0x180c2ff88871156 0x5cc3d045118bf2 0x7ac21f85f70b26)))) (q (q (q (w 0x17341f0841910ae 0x2242fa86090be6 0xe0c17c80730126 0x147c1908991118a) (w 0x12dc24e86030c0a 0xe642fd82f70c0e 0xc1c42f42f78bfa 0xbe62fc86030e8e)) (q (w 0xe1c15982c312d9 0x17e430182f91156 0xb8417b860c85f3 0xacc17c886105b6) (w 0x183c1c385f90c06 0x17e430188670712 0xbdc1b388aa85ef 0x183a17cc2f70a22))) (q (q (w 0xbdc45582f9141a 0x221a17bc5f90c06 0x17f42fc860310ce 0xbde17b85fb0732) (w 0x180c00980170be5 0x15aa17cc603001a 0x1c0400b8013001a 0x5c00681588a23)) (q (w 0x4c00686408b27 0x1a122f9c6cb002e 0x8ea2fac6cd02e6 0xc7c36742098412) (w 0x221e1f789288f43 0x165e22985970395 0xf1c22983df0a79 0xe740b987410b32))))) (q (q (q (q (w 0x9a429d85330a62 0x8a40e38199110e 0x261c31a453d840a 0x9c424885110a7a) (w 0x2a7c247889902b2 0x5c009800d02ae 0xa140b5847d13ae 0x260a29ec28f0502)) (q (w 0x340ab853d0476 0x275c00985ad002e 0xa04142816b08fa 0xeec221453d851e) (w 0x11cc24648ab8772 0x28e4421822c88e7 0x2964102884382e6 0x9644c184170486))) (q (q (w 0xfbc29d839d0882 0x4c00b800d0a7e 0x10bc28883bb091e 0x261e29e825d084e) (w 0x261e4c384410521 0x55c31a855103b1 0x5ac009800d02b2 0x9741dd842f002e)) (q (w 0x210a2a8c9870a7a 0x14ec421c205073a 0x261c2a881c71252 0x34288848f0a7e) (w 0x260c54f8013002e 0xeec20b8427085e 0x14f412c825d0486 0xc141a5857e8777)))) (q (q (q (w 0x114c16c818b07da 0xf1c1e5840908ae 0xe740cc88430396 0x149441c87410f22) (w 0x81411685211022 0x124452743ed82e6 0x10be247889907da 0x10d429c82950a76)) (q (w 0x9644c1824308fa 0x10ba14ac53d04ba 0x260c121847d086a 0x1bf429e825d04b2) (w 0xa5400683ad0d4e 0x1bf214ac53d04ba 0x4c1d686a7085e 0x90c23e8435052a))) (q (q (w 0x14f412e82591306 0x10be1458444852b 0x1c2424883ed0a21 0xeb435386fd091e) (w 0x11f421a8295002e 0x96412e89830486 0x9640e388870a7a 0xa5629e825d153e)) (q (w 0x7cc1d6ca651391 0x14f412e82950c6a 0x14e603c86d2852b 0xa5229ec1990d21) (w 0x6a14ac3bb12aa 0x3429d43bb8026 0x1bf42a8c013002e 0x18d6140828e8aff)))))) (q (q (q (q (q (w 0x12d2353c0171131 0x5cc38c445588aa 0x12e42e348438d2e 0x261e04881de9133) (w 0xed40c3821902bd 0x275619c89d48433 0x81c238851d0b45 0x5cc389451d842a)) (q (w 0x73c3a886910b47 0x296620c8a38949f 0x187c1c786a11185 0xa42559c3690dba) (w 0x7d41484ab583e2 0x24ce499837a956f 0x5da55cc16d126d 0x860e581cd0042))) (q (q (w 0x5de1258247098d 0x11fe21f847f0945 0x269a55dc11f0f6d 0xf1a4d3c6e5151a) (w 0x21c0a0457b8af6 0x2afe41c8404957b 0x220a560c03313f9 0x216c3624ac38242)) (q (w 0x106455f8898958b 0x170e2e184b4958f 0x77c4c680391321 0x22c4fb87688073) (w 0x10041bd4ac98122 0xa0c3224401894e 0x2b364ca82911597 0x2b2a567c16d03b1)))) (q (q (q (w 0x1ff2568c2911046 0xa4456682931076 0x2b2e13f8aca95a7 0x1ff411681b9159d) (w 0x2b3e14882930486 0x4444528ac90281 0x1b143ef885a95ab 0x1b8c36e832d06da)) (q (w 0x2b5e0f885db03e6 0x50444881330251 0x4ce512888b012e 0x2b6604b832d0d89) (w 0x163c44c4adb8dc6 0x2b7e01a896a95bb 0x50c0908ae181fa 0x2b8e03789fb0282))) (q (q (w 0x197417382eb1589 0x1064571861f0266 0x125c24a86d90dc2 0x7c424e86a115ae) (w 0x1b8c25c81ed0c8a 0x35c3e0465d83e6 0xacc162888a958b 0x12fc06b80fd11b2)) (q (w 0x9744fd88890286 0x1b744cc806f0486 0x2b5e32286870d42 0x1b9c571c5b50a6d) (w 0x9e4135836f0a5a 0x2b564ca861f15aa 0x1e6c0888ad90281 0x2b6630f82790972))))) (q (q (q (q (w 0x2b8256dcadb0bb5 0x2b6c0a1889113c6 0x2b5c56c81330932 0x1974372820515aa) (w 0x1b8c2ed86450972 0x1a1c0f981f103da 0x222c25a4133893a 0x2b3c04b85291592)) (q (w 0x1b94102849d15a6 0x251c37384b7159a 0x16d442988008cbb 0x222c175837b0aba) (w 0x71441d80970d8a 0x1b845658645114a 0x9c424b84950db2 0x126442986e08abb))) (q (q (w 0x28bc2d286e30db2 0x1fbc3b987a9140e 0xa2429081b9038a 0x8145688acf0c3e) (w 0x9c42ae86e50cba 0x4cc14882931046 0x1b62099c49d0d0e 0xac40b449d8716)) (q (w 0xae1108225021e 0x26c22aec2050f35 0x50c0a080bf0706 0xbac3624383863e) (w 0x15940a1837b012e 0x81446c874d01ae 0x123c24886e50dc2 0xe0a32ec4930db2)))) (q (q (q (w 0x229432e888b012e 0xa0448284930722 0x7b437186450976 0x4cc374868703e6) (w 0xa1432243838dce 0x1ba41c188230cbb 0xe0e1c182910266 0xa04400c25d051d)) (q (w 0x197240bc1ed0c8a 0x205c148865d8502 0x4ce09986e90706 0xe0e37187cf0891) (w 0x111c3f5830b0565 0x26c61d08a38902f 0xfbc4c74a39883e 0x112a564c6a10dba))) (q (q (w 0x20dc11642e585ca 0x2b3631f82b2906f 0xe0a10cc2191261 0x7340e881e102e6) (w 0x5c40b7887a9263 0x1b82567c191032e 0x1912569c199092a 0x2b440fb8acb1002)) (q (w 0x2b5e42986e315ab 0x7d443d80750bb5 0x734322817102de 0xa3c0f0825d0396) (w 0x9e413b861f15a2 0x1a7c46a826d04e2 0x233c3b986430db6 0x24a256cc4b50a32))))))) (q (q (q (q (q (q (w 0x1f3c51781f7155e 0x214c23184170dc6 0x2b6e36f84a5094e 0x28e240fc199103d) (w 0x5bc262887b0ae6 0x207c0e8817302e2 0x146424a86e10332 0x1a7c46784b51082)) (q (w 0x47422686430db6 0x125432a44c58236 0x39444482b305b6 0x1314445808d0ed2) (w 0x12dc35086dd0db2 0x4fc01780730dce 0x131624b81110282 0x35c0e789090461))) (q (q (w 0x28e60a0813f00e6 0x233c3b98ad304d9 0x1ba437384b7098a 0x2b4e34381330cda) (w 0x1e4a570c073039d 0x7840a1829301ae 0x20943c9c1cb00e6 0x1e4c0e8482582e6)) (q (w 0x66446b826c8f27 0x1d443ef873c91af 0x200c37181e10c7e 0x1b7444588d70832) (w 0x66413685330f22 0x125c401c6e90dc2 0x1e443b788250dbe 0x66413685330a62)))) (q (q (q (w 0x131456984950dc2 0x12dc099866d0d0e 0x1da2262c6e90dce 0x48c08f888b105e) (w 0x48e09f814300ae 0x1dbc2e3823101ae 0x102246bc5150f22 0x8bc1d0887b009a)) (q (w 0x50c26080d709fa 0x1cc0b9817102de 0x146429487510396 0x66446784b51082) (w 0x235e46b81ca809b 0x224409085c10ed1 0x2d425e4ad38282 0x24c2c1876905de))) (q (q (w 0xe845698073011a 0x125c27e86d91116 0x5c40b786df0982 0x66402688d702e6) (w 0x187c0f084950dc2 0x9dc13989050522 0x12dc262827104f2 0x190c36d869f0dce)) (q (w 0x19b422686e90d0e 0x1dcc4c4404d8266 0x1e4c03985210282 0x2292262c19903a2) (w 0x1ea4136849715ae 0x66426285130ee6 0x160e0b984950dc2 0x1b8c56a84971149))))) (q (q (q (q (w 0x1e443b9889904da 0x13c43d47938a26 0x79440f8839080e 0x24c425c88990832) (w 0x4440a08073039a 0x5c432186db0d3e 0x6643c984c502de 0x2aba027c4950dc2)) (q (w 0x1f3c0fb83d708b2 0x2b6425c86e30706 0x1e4c262816d009e 0x1b7c24a86e10332) (w 0xe3c430404f8b06 0x125c40188a50707 0x1b7c24a804f0966 0x1ba435086dd0b06))) (q (q (w 0x9e41c1861e809f 0x1a8436e804f08b3 0x16d456d404f8dd2 0x13c02645838a5a) (w 0x136099866d0d0e 0x14c43c8876f1049 0x28e2027c2690a66 0x12d43cd85290222)) (q (w 0x16e4562479382e6 0x205c37148038286 0x73c2ed81e103d6 0x222c40180730112) (w 0x1a8436e87930932 0x13c0cc86e102e6 0x20f448c8232809f 0x144c28a87730ede)))) (q (q (q (w 0x8140b9804f0f27 0x14da412c6870dca 0x44451c85210f52 0x50c0f08ae091af) (w 0x1f0412180d70526 0x1ba446b89319062 0x187a46bc6e5040a 0x44e089811b093a)) (q (w 0x15c4123839f0ff1 0x44c25e84c30982 0x35c4e381970322 0x4440a0813f00e6) (w 0x81432186db0d3e 0x12762968ae2848f 0x91e3728247107a 0x8140cc849d04d1))) (q (q (w 0x8143c988d6893b 0x5bc12348d78dca 0x209424e88d702e2 0x1ba425b86870dca) (w 0x2762123c6e7151a 0x204e0b9849d9026 0x2a3413889050939 0x127637486e5096e)) (q (w 0x66446c891911a9 0x81431989a7073e 0x18ce37484b70dca 0x6643a8864b0f7d) (w 0x1fe4292839f0f22 0x18cc09180d7045e 0x12740b784c70ae6 0xa4430f81e11026)))))) (q (q (q (q (q (w 0x9e413b8273120a 0x12dc546824704e2 0x1ba432186db0dce 0x91e34386e5040a) (w 0x229224ec2050f25 0x1b8c4988ad50932 0x1314370804f0972 0x8143748173093a)) (q (w 0x13412386870dca 0x20c2027c1330cda 0x2b4414988a50486 0x200c03981cf03c2) (w 0x127426286e10932 0x86446c449d840a 0x9a406b85710322 0x133c2cc813f0986))) (q (q (w 0x17140888113023a 0x190c34f879b096a 0x176a089c171040a 0x1cc044852f03d6) (w 0x50444881288433 0x1240cb8219098b 0xe7c22b833f0986 0x108c263815f0ae6)) (q (w 0x129c25286e308d6 0x14b42cc85b51592 0xe0c30f85a50a62 0x126436c81131116) (w 0x1b7436d869f0dc2 0x5c410286a10c86 0x13c36f849d02de 0x1ba402686e5048e)))) (q (q (q (w 0x44e099866d0d0e 0x44c0cc858304d1 0x1a1c37282050dd2 0x19b40268247009e) (w 0x263c1d541138266 0x12e437187cf07ae 0x1b7c24e816d0226 0x1ba435086dd009e)) (q (w 0x13412386870dca 0x91c22c81330cda 0x1a8436e86e9009a 0x1b82026c1330cda) (w 0x123c372404f8922 0x1b8a089c687040a 0x44c026421983ee 0x13e0cc804e8227))) (q (q (w 0x13c13489010395 0x149429087910ee6 0x13e3368687045a 0x1e0417082db07b5) (w 0x13c0b681730dbe 0x19b434386a10dba 0x9343c185fc809f 0x1b743738113009e)) (q (w 0x13409986870d42 0x1a8436e8590809f 0x9a2026c04f009a 0x28a44d5404f8332) (w 0x5ec4dc823b00b2 0x4ce1ce8ac68227 0x8b61fb821f08f1 0x23fa123c39d08ad))))) (q (q (q (q (w 0x1166239833f85c2 0x1d4219fc33f1291 0x8ea239c51913de 0x20fa24ec21d0442) (w 0x160452c452d85d6 0x6644e187508a5f 0x87401582388b03 0x2b2c55b86448057)) (q (w 0xa3a11cc04d04a6 0x239a11cc2391596 0x160e12c83ef03e6 0x94c322865d156d) (w 0x19741474633809a 0xce440d46338c66 0xa5c14d83588c87 0x192e19c88b6852f))) (q (q (w 0x28ba336c2bb1055 0x1f8a343c1c5037a 0x164a34fc00f0302 0x1a9a2c9c16b0026) (w 0x184c35846a78e12 0x1872351c29b0d46 0x120236fc6c70232 0xf523c9c3b50762)) (q (w 0xeea3dfc2a5053e 0x1c821ddc00d002e 0xa7c4e047cf9042 0x5cc1e447f9801e) (w 0x5400c853a8793 0x1b3c20c86d09007 0x3400b85469027 0x48409d48218026)))) (q (q (q (w 0x3400b85408277 0xce422b48258026 0x1ad439f482b840a 0xfaa418c6570e06) (w 0x47426143eb82de 0x11d4246483f8236 0x24060e2844491af 0x342482c1b70b25)) (q (w 0xdd422b493182e6 0xa5439043758812 0x1bda22bc7230e3a 0x1c84397862f1342) (w 0x269e0cc871c9313 0x7ea4d5c2811325 0xcb42f649c382ca 0x27be2da8852938f))) (q (q (w 0x5c009800d0c91 0x209638288249453 0x28a2517c2bb0e29 0x17841dd4a298dda) (w 0x28e61428ab68777 0x2a3636380790bb9 0x19f2557ca550d4d 0x34c09b4ac5893a)) (q (w 0x16b64eb85ac81a7 0x2b2631487750a21 0x225c147827f14dd 0x2b46171804694df) (w 0x2abe3318aaf150d 0xf3c054805b0829 0x1ac0d0842b088a 0x16e0fc8a650026)))))))) (q (q (q (q (q (q (q (w 0x16c0ab890d002d 0x1eec129817f15a2 0x1c9202dc1f914ca 0x259a035c72914aa) (w 0x1c8a054c2c70cce 0xefc05441a18332 0x1f3c09987268153 0x1cbc39587190e42)) (q (w 0x86c0bf8a488267 0x2b4e1dc83d4888b 0x2a82035c06b0e4d 0x2a86009816b001a) (w 0x22ba056c0550159 0x7ea56ac03706be 0xe6c55c41c18382 0x2ae60cc8ac708aa))) (q (q (w 0x22ca563c2270a89 0x1fa423c40e781ce 0x239c108867c88f3 0x1c7455280648423) (w 0x7dc48640658e4a 0x243620c88d29167 0xa32410c6251041 0x1b6256bc1f71486)) (q (w 0x1b9430f86e9089e 0x2b6e4cc821095b3 0x692570c1210f59 0x71c48b4ae3906a) (w 0x2b9e04089cc95cb 0x2796522817f13c9 0x280a522c0f50b0d 0x117c1ec4a139426)))) (q (q (q (w 0x7dc480829088bf 0x2644b287b89203 0x2c436496580ae 0x2bae02b812895d3) (w 0x1502576c12510ad 0x2bbe29d85690ffe 0x14fc2b48a550ef1 0x1cac22786f695e3)) (q (w 0x1f4a579c72f0c5e 0x25940a147d38506 0x2aba4b2c0f9027e 0x50402980d30506) (w 0x2bd65358af10242 0x2ba44efc9df0285 0x14e42f44af781f2 0x295e1838a568a73))) (q (q (w 0x22b249ec0151279 0xaac17948ad8dfa 0x23d615588f485e7 0x28b2037c16500dd) (w 0xecc2124a2d8976 0xae110802a8767 0x21ea212c153159d 0x96430a487b82a6)) (q (w 0x2ac61cb8ab08c2b 0x18a116c7e90459 0x6449e4063828e 0x28d61cb8a34927b) (w 0x205a1cac3950b35 0x212c39b459b94ca 0x1c5239bc6d10d9a 0x120a032c72700ca))))) (q (q (q (q (w 0x248240bc727154a 0x6ec2c94aa58692 0x4444708750959f 0xa044e18a5e91c3) (w 0x2be60f5875094bf 0x24b231ac2530c69 0xd74064492d83c2 0x218c53387b88193)) (q (w 0x3e409f814300ae 0x2bf613c8aaa95f7 0x11bc236824f1529 0x93e2408485087e) (w 0x6644d381eb0bc9 0x2bfe43189e4952b 0xdc2580c243122d 0x17244b44b03944a))) (q (q (w 0x9c455545c98df2 0x1d0e3a18816960b 0x2c0a40bc52b12bd 0x1fdc0b04b07923e) (w 0x48420a82a105fa 0x7040df81b701a6 0x198a0e0c29103f6 0x7041418a8714aa)) (q (w 0x222424d8b0714d6 0x90c0e383a9123e 0x205a0e0cae504a6 0x1d0c09987f7916a) (w 0x90c0e08499038e 0x29f44af41c195ca 0x90c0e0872b0e4a 0x8dc49b41c195ca)))) (q (q (q (w 0x49c5784743827e 0x245c121893f0e86 0x28923a1caed038e 0xeac3a1837115ea) (w 0x94c121893f123e 0x2c0a3a1c1c7122e 0xa440df825301a6 0x17242328798837f)) (q (w 0x192e32586f68f33 0x8dc1ed82b50f32 0x28940a183fb01ae 0x1264121812100ae) (w 0x90c49f8af10222 0x133c2da844e87f7 0x12d439c861f0aca 0x1b643b481210e9a))) (q (q (w 0x247c0df83fb0dd2 0x7ec3a18499127e 0x71c0e089170522 0x1cc0f0879c837f) (w 0x6fc432889102da 0xa0c51241bf8522 0x8dc49b8a9f06e2 0x192a1fdc253027e)) (q (w 0x35c2e4864b94aa 0x44409480570286 0x2aac37345c995ea 0x1e723ccc2710dd2) (w 0x1cc2f6872903d6 0x2194448816d0c96 0xfec08887990b92 0x90c49f891f037e)))))) (q (q (q (q (q (w 0x12640e3891704a6 0x29e20dfc1c10e86 0xfa42da83fb84f2 0x1ce42df862d07ce) (w 0x1cb43928af512be 0x6fc35c865b0e56 0x24fc48b824304a6 0x6fe0e3891f0382)) (q (w 0x3540a180a70525 0x2c0a053c0eb04ae 0x46431841c19332 0x60c24e82108b93) (w 0x6fc1478a45038e 0x5ac5618afe8c97 0x174448747438512 0x1e7637b87998672))) (q (q (w 0x29c32581c10e85 0xa3c14981bd037e 0x14ec4cc87428c97 0x119457e87450a8e) (w 0x14fc2b485410ef2 0x6f43258ae715da 0x6fc522828f0526 0x2a642df8a868c97)) (q (w 0x161240bcab70e87 0x1d0c4cb81c3144a 0x90c12988170516 0x205e0df80a70c96) (w 0x29145738aed15e1 0x6fc3258243102e 0xa40538044837f 0x3ac1b680d50286)))) (q (q (q (w 0x94c0fb8742814f 0x6fc14782910486 0x192e02b809881ab 0x6f43318b05150d) (w 0x1e7431748178526 0x3d453381428f3b 0x29c0e08816916b 0x704353481781aa)) (q (w 0x29c14981bd102e 0x1f4c58140d581aa 0x29c12182530e86 0x231206ac0d5037e) (w 0x5a41b882e10932 0xa4c0de838b0512 0xdc20e0c0a7051e 0x112e0e2844b05c2))) (q (q (w 0x94c3a181f70522 0x29c06a81c10486 0x90c3a140d5837e 0x70613f8a86837f) (w 0x29ba40bc3871185 0xa2433e800d002e 0x21840368876923f 0x2b6449c81ce80db)) (q (w 0x15543b987c50f22 0x171446785c70b6a 0x1b421849398e72 0x9641b787e90d42) (w 0x12643598a4680db 0x1c26d807f1272 0xcf403980230282 0xa5c1aa8357039e))))) (q (q (q (q (w 0x1e440a881970332 0x17142e384550aaa 0x9fc04d81e100da 0x8f406b817f02da) (w 0x89c246849d07e6 0x245c48f821d11ce 0xa4c2a287e9037a 0x8e06a81c704b2)) (q (w 0x8c29f81071105 0x12340bf83f310c6 0x874113849d11ce 0x71c1b78917123e) (w 0xa4c2a281bd0fd2 0x1232011c0d504b2 0x96410e82270b06 0x18541f7821080db))) (q (q (w 0x1514149802300da 0x8e0e380d504b2 0x1b1c3628a410c39 0x25a415d86ee80ff) (w 0x192c09f40d586ae 0x124428842118286 0x28a408c85c30332 0xa1414388210926)) (q (w 0x8c31a828f04e2 0x29041c8882087e7 0x136e514874d0aca 0x254a2c1c6a70c8a) (w 0x35403f461585b6 0x58430a878080ff 0x35c07a807f14c6 0x1f141c88ae913be)))) (q (q (q (w 0x59c2e28555119e 0x18d41c481c70b06 0x1fe1f982570046 0x3560b6823713e1) (w 0x1e0451a86150d89 0x1b6421888a50dc2 0x219410d807f0d42 0x1f141c880d5126e)) (q (w 0x59c2e38791119e 0xe242c184910756 0x8c31a829103c2 0xe243c7407f87e6) (w 0x35429c875081ab 0x1e4403f86bb0e3e 0x59c24881f50b8e 0x7841c488890b06))) (q (q (w 0x18d41f982570522 0x124c514407f8046 0x197435388210f32 0x18d403f8285050e) (w 0xe2426d407f8046 0x191431a87d50d4e 0x8c31a807f0faa 0x356550867c80ff)) (q (w 0x9643f48545050a 0x8e011863500fe 0x84181829d0a0d 0x10640cc8a59080e) (w 0x1fc24a851080ff 0xfa41f083e708da 0x16fc3c888390762 0x2a1c412889912be))))))) (q (q (q (q (q (q (w 0x90c01182290cc6 0x25d41b8416184a6 0xf9c197873e846f 0xc0e237846d07d2) (w 0xf841f3846d00fd 0x16fc3c9852b07d2 0x210439c85a712be 0x1fe2e38791119e)) (q (w 0x1c6420c84d114b1 0x66422a807f0e5e 0x233c42087390b16 0x1c843ff8712865f) (w 0x1064516432f865e 0x1d641d78a0a87e7 0x134620c8a590eb6 0x257c1ef895d07b5))) (q (q (w 0x35c37485c50aaa 0x162c25a84d108e6 0x233c42087390b6a 0x11540a7816d077e) (w 0x2ae439744db8332 0xc0c4af44db89b6 0x194c35886ff0906 0x136c39087230bca)) (q (w 0x1ce42d38229065e 0xf0c16c82c08607 0x6240af83570a12 0x11bc06b807900ee) (w 0x11cc3a8845512be 0x179c38e89a70906 0x1ca437186570e06 0x15543c883030e4e)))) (q (q (q (w 0x17142e384b50b4e 0x7d424a81898e72 0x78422681610356 0x8c148828f0486) (w 0x8de44482368583 0xb6623088090481 0x1cc16c82350285 0x15543c8816d0ea2)) (q (w 0x17142e3845508c6 0x191428881990b7e 0x7840fb8a87153e 0xa3c148824304a6) (w 0x8d601182c1092a 0x1e82160c81f0e39 0x4641bd82e70622 0x125c0e786f100e6))) (q (q (w 0x9fc24e862902da 0x1e444b881990a22 0x233c2e384b50f8a 0x6f414581e104e2) (w 0x2a2a16cc023046a 0x125416c430385aa 0x54c26842d98046 0xc0c2c243c3903e)) (q (w 0x194c358895f07d2 0x1ce42da858b0786 0x2622181c8cf1082 0xefc18143c3892e) (w 0x23841364303865e 0x136e39181a1065f 0x8a40c483030785 0x70c0d58243089a))))) (q (q (q (q (w 0x1e440b0828309b6 0x8c46787730b8e 0x9c416c829304ae 0x269c1974161846a) (w 0x1dcc13881610e3a 0x8d42e38791119e 0x2dc1d7875282c3 0x6641368a590eb2)) (q (w 0x25ea0c4c419103e 0x11bc236895f12fa 0x194c3588ac90906 0x1ce42da85a70312) (w 0x62646788410ee6 0xc0e54382830785 0x207c136821512fd 0x1c3c39181a10906))) (q (q (w 0x7a40f283030312 0x208c138844d0452 0x1dcc39c85a70486 0x8c11a8293119e) (w 0x257c0c587528313 0x9b40d5846f016e 0x269c16088250906 0x62439387290e06)) (q (w 0x233c2d3877302c2 0x9c422682290e72 0xb6414982431046 0x161205bc023046a) (w 0x6260e18161909e 0x2de0118495016d 0x202c4bd833b1225 0x73c03c8077121e)))) (q (q (q (w 0x18a424b816d0de2 0x14442f2827f093a 0x6840cc81970dc2 0x1f143c8897102a2) (w 0x233c2e384b50b6a 0x78413880230e72 0xa4c0fc8293037a 0x8c05b8495046a)) (q (w 0x112c40284468317 0x2dc01184951112 0x8d40c5828b04ae 0x4c00b8aee816f) (w 0x464377418b801a 0x123c05b41e98c4e 0x5ec49b40238046 0x8d61f988ac816f))) (q (q (w 0xb064af87f714f9 0x44a16cc4650c1d 0x111a181c17b0fc6 0xeac49b432f94c2) (w 0x94c3a143c382f6 0x2a42225c1ed0486 0x2dc1db8a9f0f5e 0x3ac01544db83da)) (q (w 0x2642283c2890057 0xcb439b837105b6 0x1ce43a28a150b4e 0x1c9429b87288a13) (w 0x7c439c85b50a12 0x136c225828f04e2 0x189a284c02304c6 0x142438d871715fa)))))) (q (q (q (q (q (w 0x1426011826309b6 0x22d42b489fb1399 0x1b9c35f879d15da 0x7b414485090e56) (w 0x8c131844b051e 0x2a1c54c87448a13 0x142413f88ad104a 0x136c0f6844b051e)) (q (w 0x141a225c02304c6 0x95c14781ed03e2 0x1ec455586a68a0f 0x98c0f6850704fe) (w 0x95c14782710046 0xac54345078896 0x112c12b828f0a0e 0x8c13181f103da))) (q (q (w 0xb06160806a8057 0x16d424c88530e41 0x1cbc393879d0e72 0xa0c160872b0dce) (w 0xa441388823037e 0x6fe01582930486 0x2dc0bd841303b1 0x8c131802b037e)) (q (w 0x7cc41183ac8057 0x25640dfc263016f 0x214a015c0230056 0x16a414887a904e2) (w 0xf842c6848503c2 0x112e3ba818a8827 0xd1a283c6fd150a 0x58c2308141024e)))) (q (q (q (w 0x22d4113820b13f6 0x7b4531828910c6 0x12542b78293051e 0x58e015802304c6) (w 0x193c35683fb0c4d 0x120c3ff83e907ce 0x169c0b18243090a 0x25ea1fdc7390b6a)) (q (w 0xfec390862f0832 0xac39c85b5092a 0x142612187fe87f7 0xfec397871b02c6) (w 0x9fc11a851087f7 0xa4c14781e103da 0x94c1218506846b 0x98c11a82430ffe))) (q (q (w 0x141e39c858b0046 0xa4c14781ed0381 0x94c544844a8383 0x112e38681c10486) (w 0xa4c147827f0f61 0x141c295895f0486 0x98c24a83fb0896 0x25ea1fdc02b0046)) (q (w 0x11b40d583e5083a 0x120c0c5848508de 0x18ac0b1824304a6 0x195c39c85b50b4e) (w 0x1c5439487050d6a 0x1c9c01584950e3a 0x9fc412416387f6 0xf96149828f03da))))) (q (q (q (q (w 0x62c20ec2830f49 0x58c1f2824304a6 0x8c13183fb0e0a 0x16602c899a82c7) (w 0x62e26d817b0522 0x39c2308497068d 0x95c14782270416 0x22642c7823481cf)) (q (w 0x1ec44128a870512 0xa4c14781ed01ce 0x62c2b7816304ae 0xac0118263092a) (w 0x1ef4521832e81cf 0x255c4e4416383e6 0x7cc532816304a6 0x39c24a802304c6))) (q (q (w 0x5ec52e41638056 0x8c0b1826303e6 0xae01580e7092a 0x9415340e795f6) (w 0x7ac2f14025878e 0xcb42f241638e2a 0x209211ac6cf0317 0x784456851107e6)) (q (w 0x1ec44128add03da 0x2bdc153c1ed038e 0xcbe07382530056 0x39c1978a890265) (w 0x39c12182c08267 0x25ec3ba862e865f 0x2a1c39c85b50832 0xcbc39787270e42)))) (q (q (w 0x4ce07382530266 0xf96131819912e1 0x98c3ff807f0e25 0x94c1218229054e) (w 0x39a03fc0e703c2 0xa0c2a842a78a12 0x16d44bd86270522 0x1bf438984190e72)) (q (w 0x39c12982a70e36 0x10042e1407f80fe 0x9e424b86f30232 0x1ce42da871d0e52) (w 0x153c8cf0f8a 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14499438098204019736582),(6,125356406571143),(9,125356406571147),(11,125356406571155),(13,657604719695413264),(16,747804643539490373091471999016),(17,9150548931494099533871),(18,487301631484064890391735115939970007236679),(19,127242025229758921382625287),(21,9298276023517228040286),(22,13355909257),(25,127008760782983),(28,8486434619096563007630),(38,14362787926),(39,1414189110893363247),(44,1053946228466114726),(45,40047760311270733552546346440299036817),(49,386577385510921004679042050606237191643142),(50,7505115550093248009750285254524978),(53,76171477310785256680046648),(54,9187564020133684224177),(55,99516339609744),(63,41875712499088505114491552090517545054),(74,113811198763143),(80,47193273073623267439449144022861512721),(83,1499289),(84,9150666051479267893455),(86,6493952051612128206984),(91,16174669996),(94,14630510679),(97,14631461015),(100,8929251070601654919318),(104,13208386729564038815782),(105,56826155056903920744022156),(106,8929251053557815607468),(115,9298276007024553623646),(129,46528578005513516892676245743397388296),(131,900805147826987147),(137,8523269561548874842287),(145,963856641987174486),(150,170161290407195015609613930756355599433762),(152,8486353555403318927534),(153,5111781311528574073260271868051550),(157,86321730297995),(158,10066550799),(166,80273610948643),(171,873790146729820294),(172,873792345753075846),(173,873796743799586950),(174,124804368777350),(175,14905419600110310195234),(176,96767224979596),(177,8855473062466562695215),(181,13087703212),(186,10847144907794660253702),(187,123617129618052973334986786),(188,932346290217803914),(192,100067236438150),(193,126455515504774),(194,126456052375686),(196,851277098207346833),(197,1053921485226065999),(206,10994736874783114616842),(208,1135035757279698987),(210,95669055742090),(211,128654404575370),(212,128654538793098),(218,128452353101016640017219596),(223,132502694641710),(224,1116993874402975864),(244,1035947771532460059),(247,132506990272685),(259,11289920813158069854226),(260,828762948898177171),(263,100067639189650),(264,927837190817448070),(268,963867638647095382),(269,1089971726278901906),(273,138555110105273),(278,76171514204273412018733235),(282,1053955572166959210),(283,9150639022733872717976),(284,117658281451606),(287,75264635363083714307678358),(291,13651108587333000773682),(295,4193041014238048305401689046630108994155520017),(296,247605237042488134778759692312),(305,11677712430),(330,16980582641),(331,1540282755446235158),(339,623995230898864315341172621341),(351,1878064824006098994),(352,5111781311528574055189794104524856),(354,13893181575),(359,963883583378350214),(360,4361238061868040971532107659731082),(361,8486466158039662133442),(364,9297843626821280489496),(366,1049465171377447046),(367,136905372786864),(370,8892393589807288295564),(376,12175328513094859710474),(377,1035948325181448397),(379,10201325592),(380,98967590469656),(382,981897982156300426),(383,1053962173263995018),(385,1040432681274704047),(398,75264044918660063376318606),(407,5111781311528574055220031144271966),(415,9335174029561080242357),(416,12470512451469814947858),(417,73450176591885711155806346),(419,119861130453138),(420,133055538421906),(424,126458200121478),(430,16242073755),(442,7505387856700126030734667175772187),(446,13097638680886774136866),(447,138554371817644),(449,136904500068509),(458,4243192539750297124886),(463,194620672491619),(464,194621209362531),(465,194621209395299),(467,16644964585),(468,16242229475),(469,16242262243),(470,1085466478055383212),(473,277331515939597768003812868140),(477,98967590404112),(481,74962330121231253187780783),(484,108202698242195238399959087),(498,1072111691361133607147717230640),(501,152463948567078497995445275019153089290274),(502,19940752691209069401735408180477222959),(506,136905372827849),(507,1121530463741853880),(508,136355080093896),(511,10537255051),(512,63145347830456800377844448818769518618),(521,38690238458684245478793272),(526,11745468573),(530,30225580708309479234822183),(535,1085497268139172025),(536,100615448510550),(537,1135039063399170220),(546,73148535306688323862478934),(551,7708172398800220013494627191185437),(552,13651113095330339184727),(554,4722789847626051567654),(555,1053910490579599466),(556,9335174031211019157688),(559,73450803871286449283686566),(564,13892796561),(568,13724918087124272185396),(569,1950141109204549679),(572,76171514204273412018733236),(573,138555110105268),(575,63145794043468081231188187460934246448),(590,103916131229862),(599,16645005501),(602,28992077918),(606,14351864145614343323654),(607,14698127502),(608,14315123789751604543522),(609,14942159955973048975366),(610,119857237573770),(611,15089887040847405711394),(612,129204361674891),(613,1914089222441615402),(614,2810167),(615,3547451),(616,4237642543515028428393852329292736486841876514),(617,1026921882392559763),(619,3252489),(621,9150666051476381900975),(623,3252501),(624,3318037),(627,3449113),(628,3514649),(629,3547417),(630,3416349),(631,3514653),(632,3547421),(635,3318049),(636,3350817),(637,14647165183078376472610),(638,3187043),(639,3186983),(640,3186987),(641,11745312907),(642,3285347),(645,2150183021712667094620374800023562),(646,2711851),(647,14942313105852063088706),(648,128654941454442),(651,20335034462),(652,3547439),(653,3186995),(654,36272091640008663909163026),(655,126458200187082),(657,1941677),(660,3547447),(662,13355929156955451023407),(663,15237573616967099367471),(668,8929151952371149299727),(669,1035908187906162790),(670,1053942371987087403),(671,1089951383434608754),(672,1080944184179867760),(673,123314603015258981706301506),(674,16711647415),(675,702641815480746012),(676,262473514573395310948597170186),(677,1085467577835462710),(678,3514703),(679,3187027),(682,3449175),(683,34759975013185961509232665),(684,3514711),(686,4722884448507866308634),(687,34759975013185961509208086),(689,3948044634570608992298),(690,3514715),(692,1116972981198831736),(693,1053922586415644778),(694,13893214406),(695,15705358563),(698,1697914241036337190),(699,2941243),(700,3449191),(701,4722834913862318014502),(702,262474119589653374185372729350),(703,126455918198886),(704,3947873474142919671822),(706,900816692699078796),(707,10067517575),(708,623996742093032377857938653384),(711,3481969),(712,139104932888770),(713,125356406571179),(714,1360145914492403726),(715,287236849347309189185243791398),(716,3449203),(717,16174825648),(720,297140974714950986839901093940),(721,8634112112688173015079),(722,1414199008578387997),(725,133606435250377),(726,828761299496566904),(728,1715937986267193447),(729,76473708761179824573751496),(731,1878071421747167292),(732,1163291),(734,3121437),(735,576527280542302264),(736,15503843463),(737,576512433376804890),(738,28186771550),(739,28455207006),(740,1134992876326576155),(741,1562779860714438678),(744,23287824478),(761,113261778665550),(762,8486430115490425069607),(777,576519582283087951),(793,139102583398486),(794,16980041909),(796,819735405792378934),(798,136901815623856),(799,1135039612953878729),(800,927821796849270862),(801,111830250545370408986271794),(802,117659825176662),(804,981864992377716826),(806,7527172408661398077574),(808,8634116677871190270156),(810,1053962173465329862),(812,1135039612953886924),(815,13355827335),(817,138550546104444),(819,125908511481958),(820,1121523863249158325),(822,108202661326189092844003375),(824,18777373889420107413318357340679110690),(826,16980517096),(827,1085495068847571138),(830,1089972277175812262),(831,2535600817311215543840439949131810),(835,1121528813870096557),(847,127006680727726),(849,1053962168162705475),(851,133052987965554),(853,16617114724944771795730637837180223498),(879,981897978934050843),(920,2941231),(921,113813010866315),(922,3449209),(923,931007080798546810405802418254),(924,27717009502),(925,571996609764141094017264181270),(926,13893189647),(928,3481959),(930,544999334170386526),(931,127008023109834),(932,13892804747),(933,11142297321521979711530),(934,28723642462),(935,13892788359),(936,1360145914559586318),(938,118209782169742),(939,136355079839911),(940,1711436585998581813),(942,109962371203209),(943,12215279762),(944,139104396075209),(945,14429659278),(946,14429667481),(947,13892968602),(948,963850593868234838),(949,819733752497750062),(950,15369183352),(951,3449143),(952,2842939),(953,3416379),(955,1135026967227105375),(956,1134987379708313724),(957,1135011022027235484),(958,138550814605468),(959,282280555275775397087943393298),(960,139103523373250),(961,139103523324057),(962,113813011087535),(963,16979796058),(964,8855486618351999434918),(965,4722789847075960176654),(966,1139528363737342043),(968,3481903),(969,206716776947813),(970,38689426680315922522431502),(971,125908712865887),(973,576512433376870426),(975,8486484121853924925523),(977,1544761063621574670),(979,16979976365),(980,3416445),(981,113811198787734),(982,13892796555),(983,8523422686684984516783),(985,113811266068650),(986,14315123807345938333762),(987,10336018579),(988,7932924192900087103622),(989,14430003350),(991,15571148995),(992,2213857014314992615446),(993,14698602643),(994,3416411),(995,2842967),(996,517963990765715482),(997,127008023109774),(998,1135004421198839854),(999,1117021362126258219),(1000,13893214383),(1001,16174653597),(1002,16980517037),(1003,1135039057694302232),(1004,8929260079443331440723),(1005,93698170950993854387904562),(1006,127007486189734),(1007,15302484168),(1008,125358218739910),(1009,15503745190),(1010,132502896615590),(1011,13208413754460270542886),(1012,16711983288),(1013,16174882992),(1014,11585118287070046167066),(1015,1116994424628682904),(1016,16174678125),(1017,1695939),(1018,8486484158686758821927),(1020,1040455771824242862),(1021,10537320595),(1022,1135011022362738844),(1023,4722911480553876996152),(1024,16711647413),(1025,126456924520550),(1027,113809588076679),(1029,576512435457441821),(1030,2028404384168011861222355525255174),(1031,13872528070710057934904),(1032,3416435),(1033,8855491110951476633678),(1034,16175136877),(1035,125359023997081),(1036,136905372786863),(1037,13651153631026661179442),(1038,128654740119690),(1039,4722848419710847303727),(1040,98967590502428),(1041,1482928),(1042,131953476337776),(1043,10335928343),(1044,9298280541963685781732),(1045,13651108582384393183287),(1046,3121467),(1047,13892763783),(1048,594245071879327059109264850984),(1049,1666395090623021111),(1050,1400971),(1051,2213861520664204492838),(1052,3481963),(1053,103915594293390),(1054,1414193508939915290),(1055,14942272563556993163270),(1056,3416427),(1057,9150620988537844391975),(1058,1089968428347703312),(1059,132506990731465),(1060,11437373169657520111641),(1061,9298248997517256466510),(1062,113809252540462),(1064,1396207697464320022),(1065,1711436585461702716),(1066,11208343687),(1067,12282183827),(1068,125359024046274),(1069,13893189807),(1070,9150670557827942875336),(1071,125358755643586),(1072,136904500150466),(1073,12349530259),(1074,12282282131),(1075,125359024169154),(1076,8043744266731232739423),(1077,8486326530506415587462),(1078,1035928531287302278),(1079,1507377),(1080,125908712800351),(1081,131953543463056),(1082,7379382256351304581254),(1083,900803498089742475),(1084,381132867843024945416319464148066944294922),(1085,247607957162471252242194317318),(1086,1117012568180719711),(1087,8043708237934213775455),(1088,1116996073896181912),(1089,10335953035),(1090,100061934116918),(1091,9187564043226314096814),(1092,136353804820632),(1093,119861130412127),(1094,136905573728361),(1095,10403078286),(1096,1204366),(1097,125908444364895),(1098,7896134285344537362527),(1099,1507501),(1100,233104854622302),(1101,8412701703591519912031),(1102,1053959974374162527),(1103,963883579619401744),(1104,963883581632667694),(1105,1080981572138434655),(1107,8043744287073070301279),(1108,981902378188660782),(1109,1974501),(1110,1035926882221416550),(1111,117661570228358),(1112,133056142303399),(1113,16175161517),(1115,576512435457507354),(1116,127006881423399),(1117,84629271669755058527059985),(1118,2028466290842674116885172300431366),(1119,13356005721448725102666),(1120,2028466291749516060052333485178886),(1121,125358017364121),(1122,1135039612953886948),(1123,1040449725517127830),(1124,262466865186225991416331452422),(1125,118211393151121),(1126,1544765462205054998),(1127,27918336094),(1128,25569525854),(1129,576529479565672542),(1130,576512432705716250),(1131,1121529913448792245),(1132,4722789852024635015190),(1133,38690090763120168722120729),(1134,2028466291749516073565333873770506),(1135,576529479028686877),(1137,1441849),(1138,1950088878576943126),(1139,1035929081647349934),(1140,13208413754460270772294),(1141,13893189777),(1142,70126220951341723301773506),(1143,74962256293719262832951494),(1144,119857237680263),(1145,1441853),(1146,1058472370632253645),(1147,71032878431571747085549762),(1148,136905372827879),(1149,1228827),(1150,1228939),(1151,131957033582792),(1152,16175136941),(1153,14429692051),(1154,125356406612139),(1155,34759975013185961509208089),(1156,466993),(1157,1711438235534524445),(1158,4722929496602325114974),(1159,1558297154224275485),(1160,7158129430351393734795),(1162,2535581007851665260734022372622370),(1163,131953744789648),(1164,221207),(1165,1507389),(1166,589385676398639285055904723896309089705994),(1168,118211594018951),(1169,1711438235534524473),(1170,1666456664415027250),(1171,16175169681),(1172,1044962122311057582),(1173,14020088512500852465771),(1174,16979828785),(1175,16174776465),(1176,108203104088588605979025455),(1177,3468397754109443522586),(1178,499769),(1179,1117024664487215270),(1181,138555110105277),(1182,13087727702),(1183,133056410607751),(1184,138554640253129),(1185,132506923630797),(1186,127006881923177),(1187,16711549081),(1188,1139547610493149365),(1189,4722888963654916227154),(1190,136904500273346),(1191,129206508961931),(1192,68915929865480813361356946),(1193,13893157003),(1194,16175169709),(1196,1974445),(1197,13892698251),(1199,576527279736995896),(1200,900817241850847366),(1201,13893157009),(1202,8523364136590689566854),(1203,9150666051479402201286),(1204,1540294300586926102),(1205,1053938531213361290),(1206,14698537158),(1207,14698537161),(1209,9335137994166186401986),(1211,819741454247182390),(1212,96218408689806),(1213,1711438235534458909),(1214,2535600816102142132265419658395682),(1216,125357748928669),(1217,100067639132214),(1218,100067437764751),(1219,96218677297287),(1220,777502516148493557004636192815),(1221,1085463729074946190),(1222,8486322025257252274310),(1223,9187564045425740382402),(1224,13893157039),(1225,12617949337),(1226,12147990681),(1227,11611119761),(1228,12349513885),(1230,103916063924278),(1231,9150670554529273585864),(1232,11585118287072999104541),(1233,16175169711),(1234,4612194984012307210266),(1235,1080992560945946667),(1236,1950085030084952078),(1237,16980025497),(1238,70730646769481062965952646),(1239,10134642830),(1240,109420847483397865003073583),(1241,1053938531213467790),(1242,114852675792886373519163437),(1243,8486470663288824971398),(1244,1040432681274695830),(1245,7158124910807975280774),(1246,13893132463),(1247,981902926401323098),(1248,8523413684433464967302),(1249,1080963428250927248),(1250,14429569159),(1251,1134986279256989775),(1252,1026919682899566764),(1253,1040455773166624934),(1254,14698004619),(1255,69823804979453883109982342),(1256,73148498413213370851410054),(1257,37782916841614476010971165),(1258,13651113095329869389879),(1259,15369437304),(1260,1396179110161997862),(1261,29922832695026112912244742),(1262,16175169737),(1264,84122774093878),(1265,963870386017198219),(1266,8523269561548874596490),(1267,1121528813870399654),(1268,1414199006162493482),(1269,981868841540862042),(1270,125357345972377),(1271,1855551773537558588),(1273,11745304711),(1274,9298249004114326233178),(1275,14698094739),(1276,11208409223),(1277,873797845257437327),(1278,8523413693231168536710),(1279,139104395583661),(1280,129206509478063),(1281,14429905038),(1282,16644907238),(1283,1035927981665935530),(1284,3122240453370060352856836095339397995703648263),(1285,282281160255261575416230772770),(1286,139103523496130),(1287,125358755561629),(1288,1121521663957368967),(1289,118209782104209),(1291,1116996623853338776),(1292,8486321992267675230262),(1293,8486321976872633163830),(1294,6715263404610951700495),(1295,2028466291749516073564784185065478),(1296,1080992563093913679),(1297,981897978129031258),(1298,138553096478876),(1299,103365838463119),(1300,119858848432218),(1301,1062978720112394410),(1302,13577348635934797389872),(1303,8855473044873370263623),(1304,1878060425422848042),(1305,2810159),(1306,1558304301049831450),(1307,16108036281),(1308,16979959953),(1309,8892398125847945208002),(1310,16617053857904990317674203731435069449),(1311,136901480038566),(1313,132503836164269),(1314,12282110087),(1315,986394982230483078),(1316,6752183951195412414550),(1317,139100570378413),(1318,16711647385),(1319,91282533493058971835424782),(1320,819754100107386934),(1321,10268844167),(1322,563016481593081912),(1323,15705137307),(1324,13356005721448725102639),(1325,139100503318704),(1327,9335133465825064108176),(1330,16175112368),(1332,16711606448),(1333,12282208403),(1334,75264635363083714307678375),(1336,1116971880479072335),(1337,1117005966950203505),(1338,7600716163088030679153),(1339,11745280145),(1341,1711436585998639133),(1342,9150675058121249792105),(1343,9150639029324163661929),(1344,564559297458000805906732892294),(1345,1026919682966675598),(1347,136351522848888),(1350,8043708236831480209423),(1351,13355924648408021327914),(1353,139104395591853),(1354,8855491076861515391019),(1355,1135043461781430389),(1357,1089984369185931377),(1358,1135020365459718257),(1359,15235186860),(1360,125356406571175),(1361,1026919682631065734),(1362,8929206034601488801927),(1363,108203325485551235583762502),(1364,968375087236792467),(1365,563016481593081916),(1366,1396179110161997846),(1367,76171477310752275357745208),(1368,4722776353871411855374),(1369,10268360732),(1370,12617900177),(1371,12617883793),(1373,10537345171),(1374,11745312913),(1375,1914089222441812010),(1376,8523413693231168536719),(1377,10537279627),(1378,1089975026022015142),(1379,136905640829109),(1381,117660429033558),(1382,76171219020334487710564546),(1383,130307430187179),(1384,10201669766),(1385,127008962789574),(1386,13826056343),(1387,16174743725),(1389,8929260060757070299293),(1391,8633864439453518479495),(1392,13892821131),(1393,11678351531),(1394,131953744543791),(1395,14698029195),(1396,126456119541907),(1397,981870491076804751),(1398,14698340499),(1399,5030631862443092946351995080130616),(1401,517286693199944774364586859838804388151390),(1403,1089997568090759342),(1404,11142342386105488384014),(1405,14429913271),(1407,1040438178900009098),(1408,131953073455161),(1409,9298276025718331900056)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2261098,get4 s2261098 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2261098 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x98c3a880731405 0xa0c14881e103da 0x12d428c82a70c56 0x94c03f871d104a) (w 0x1fe099802b01ce 0xf92099c97b0c5d 0xa4c0e0827103c2 0x1152153c4b5051e)) (q (w 0x98c3e78a590782 0xa440f081ed087e 0xa9c1298a870506 0x163c41c85b50266) (w 0x1c8420c88990e72 0x1fc38c872f0e4e 0x1fc24a832e80ff 0x16d424c8af28267))) (q (q (w 0x133c46787c50e72 0xa9e099807f096a 0x2bda0e0c1c115b5 0x7041298a87083a) (w 0x1254099802b054e 0x49424d407f80fe 0x3e409f89651426 0x23cc2e14133927e)) (q (w 0xac099807e8383 0x2adc0e18584854f 0x25945128aaf03ea 0x95c1298243127e) (w 0xac03f849901ce 0xd0c49040e7854e 0x1182153c0570016 0x8341b183d30446)))) (q (q (q (w 0xa9c524834510ca 0x3e409f814300ae 0x39c57d82a7869e 0x1ff2073c07f0056) (w 0xa4c14881d90372 0x1fc073817b09b6 0x4fc0908a4881cf 0xd3c49f80f914d6)) (q (w 0xcbe073807f0056 0xb3451b845f0481 0x50c524892102fe 0x2bec535813f0242) (w 0xcbc0bfc34f01f2 0x1fe073807f0056 0xa9a073c93f12c9 0x26620bfcafb02fe))) (q (q (w 0x2bdc015432f84a6 0x111402d88648687 0x95c02b813301ce 0x3e457d813f0286) (w 0x7e42cd405b869e 0x12641c38acc8783 0xac02d834287a7 0x125c575405b80fe)) (q (w 0x3e409f814315d2 0x7021a1c02b00b6 0x4fc239811103c2 0x144425a819901f2) (w 0xd0c3e9832f0383 0xac02d849504c6 0x2a7c019434380fe 0x47c02b87d31492))))) (q (q (q (q (w 0x4fc0a18253054e 0xce1a780f915f6 0x1fc015805b0686 0x7cc50284488057) (w 0x111a02dc07f0056 0x1f8c0898253159e 0x299402d817b03b2 0xae03f802b03e6)) (q (w 0x123c1318af70045 0xf842bd405b8056 0x2094543816d073a 0x22b433e86a70a22) (w 0xac52586350526 0x123c015849100b6 0x1ffc2bf407f8056 0x94c3d38825150e))) (q (q (w 0x16c015807f0486 0x44e3d3882480ff 0x27fc5328a5b1391 0xac03f805b03e6) (w 0x1fe11a871c80b7 0x18d40738a390381 0xac24882630046 0x8e015848f00b6)) (q (w 0x1244011848f0785 0x272202dc02b00b6 0x8c0f98a5b1526 0xac02d86750772) (w 0x16e4fd83fe8047 0x26ea073c20d1551 0x10c43dc41c1937a 0x123c1114235824a)))) (q (q (q (w 0x184399434388c2 0x91e19c824680c3 0xaca1a4c349136d 0xc2442e43c38b66) (w 0x195418d82ad0562 0x7be21581ee87cb 0x8d61a781270469 0x20ba1f9c3431551)) (q (w 0xfee4458009114e 0x2c24b89f90435 0xfee1fd821b81ea 0xc4490845d0481) (w 0x9061fd80fb0286 0x3ee1fd80fb0285 0x111637783970d99 0x3ec225c00b1549))) (q (q (w 0x3ee1fd821b0482 0x86e37983970da1 0x27d2120c3970bb9 0x1eb21fdc84b072e) (w 0x25c0e0445d824e 0x10c41cc86408383 0x49c281445f81f6 0x136e0b2847a88e7)) (q (w 0x229c283c08d12b5 0x21b409445099116 0x4fc091808d012e 0x3ec44585090286) (w 0xd7c18d4123817a 0x125c07c81228a13 0x11841b382228a57 0x88e106834501ce)))))) (q (q (q (q (q (w 0x292404687490ea9 0x123c24a856f0446 0x48c29580bd01f6 0x23f45244537892e) (w 0x2f409189b7068a 0x125c29b80fb0a56 0x16ec39a84808a57 0x1c3449583e10966)) (q (w 0x1c243808711152e 0x150229bc6fd0e0a 0x1b522a8c0150032 0x12822bdc6e70732) (w 0x14fc23284190b62 0x15042b4856b0a76 0x23457684b30ef2 0x3ec24c8381063e))) (q (q (w 0x4fa2c1c4930a56 0x161607c8235846a 0x3ec57689cd1129 0xcb439b458d8b06) (w 0x145439a857b1146 0x12640f5889d0ea2 0x1634039808b1142 0x22540938883113e)) (q (w 0x14ac07d88a315da 0x3ec2c285830926 0x213429785b48b07 0xe741c0831f12f6) (w 0x14ec29f85470832 0x12cc3bc85410ad6 0x3ec22e838b0932 0x14be57684930a56)))) (q (q (q (w 0x224c44a80151299 0x14bc2c180fb15da 0x21b2297c58306ce 0x160e07d8143012e) (w 0x141c21880fb0ed2 0x1ee2218c52f017a 0x10c407c80fb0b06 0x17c42d89d08a0f)) (q (w 0x141c008808d0eaa 0x14ac07d843101f2 0xd2406388568863 0x10c444580f9136e) (w 0xd2607d852b0a5e 0x16221e1c3650785 0xf0a218c6590772 0xb744b643c386ce))) (q (q (w 0xbcc24984990cb2 0x48e091834901f6 0x8d607c80fb0469 0x22ac1e142dd8246) (w 0x56c111849a85e7 0x216c18f886b011a 0x217421483090ade 0xb7407d836710be)) (q (w 0x3e41b282f31156 0xd24091834f127a 0x48c1c4888a8247 0x231417084308447) (w 0xb76449888b070e 0x4fc576801508bd 0xb741b5838510b2 0x222c1a482230932))))) (q (q (q (q (w 0x2252111c1231126 0x88a16ec0150032 0xe5c36b43c3846a 0x25ec30e445f8df2) (w 0x1e0425589dc8a0f 0xd944cf885e8a57 0xf0c43883670a5f 0xd3c0918349127a)) (q (w 0x2b4c4b341238446 0xb0c42b864c8447 0xc7c18d808d053e 0x48c07d8381070a) (w 0x274c4544349870e 0x2acc3bb80970832 0x8dc3c680eb0286 0xd2405e86d90dc2))) (q (q (w 0x160e046894e8787 0x2bfc53582571605 0xf0c248858310d2 0x2f409186a101f6) (w 0x96457f43c38692 0xdac3ef831f011a 0x2f435087970786 0xf521e1c1230692)) (q (w 0xfc4161831b0822 0x48c0538371046e 0xd2405e83c30dc6 0x23e418588608587) (w 0x1a841e186e30586 0x48c1a480bd0f2e 0xeac45782228587 0x222c09184970932)))) (q (q (q (w 0xacc1b580fb0586 0xb74449888b070e 0xf4a111c0fb0586 0x224c16e82230926) (w 0x48c07d82c31116 0x1d1c1b287de8447 0x88c09183bf0cce 0x8d611a82228587)) (q (w 0xb761cb832d0bb9 0xd2633583970cdd 0x141a120c2410bb1 0x6dc57143c39026) (w 0x4cc0b08415036f 0x21940bd88b105a2 0xc2c18683630f72 0xd7402b87df0f02))) (q (q (w 0x50c1b4836510be 0x3e443880fb027e 0xd3c1618235127a 0x5fa07dc1230446) (w 0x3ec1b383650f02 0xb0c11a893d10e2 0x4ce0918223069e 0x5fe30e83970c41)) (q (w 0x217c57d838f054d 0x14ac07d84951052 0x22ac111834f127a 0x2ab207dc1330246) (w 0x217a091c0d70486 0xaca099c2a105ea 0xd9c1b2870d0d7e 0x120c12682f68447))))))) (q (q (q (q (q (q (w 0x194211ac4b31186 0x21fa153c747060e 0xb0e00780150032 0x161a000c0011411) (w 0xc41ed42d181ee 0xb3607b82cd0286 0xd7607d88850d09 0x1acc36184131005)) (q (w 0x10c429b88590aa2 0x35c07b835f0e76 0x125c1c283ab027e 0xbdc12683890966) (w 0x12641c3822306d2 0x10641cb86f0870b 0x16a43d4890a8823 0x14ae25984850a0f))) (q (q (w 0x14de25986a30d35 0x53c29583b510f1 0x12410880d70462 0x16bc29484eb0012) (w 0x13ae12684b3090a 0x14ae00580f10421 0x4a443f80f7027d 0xf7c12084eb0a56)) (q (w 0x166c22181f303f2 0xc041ae836905ee 0x217c1c7817f0616 0x191a2a8c8710586) (w 0x1ea443c83c3072e 0x8c4293852109d2 0xec41ef83db02da 0x2142290c17f0966)))) (q (q (q (w 0x13ac2d781df0a52 0x161612684b3090a 0x14861f085210889 0x50c06b835f0b0a) (w 0xc04126805d00ae 0x5fc43882c310be 0x124120821b0a6e 0xd7c29084ea8b0b)) (q (w 0x161409f850301ae 0x217c180824d0092 0x14dc0bf88710586 0x1282275c2410436) (w 0x16a43d483c30822 0x104610d84b30906 0x5440a98279106d 0x129c2de806282a7))) (q (q (w 0x54c33f815f04fa 0xed412684b302ea 0x9f42db415388de 0x433f815f09ca) (w 0x143c27f81530006 0x12cc1f483e70f6a 0x11bc23683b5049a 0x1ea416e83c282a7)) (q (w 0x86c25984850b52 0x71c088815282eb 0x21fc078852b027e 0xf7c1f08445059a) (w 0xc0412084eb02ea 0x5fc43882c310be 0x934208821b0a6e 0x5d64d286f082a7))))) (q (q (q (q (w 0x5d41cb89a50d9d 0x4fc53b81110692 0x21dc168887f01e2 0x14dc2a8821b02a6) (w 0x117c43e836905ee 0xe3c0bf830d0f02 0xe1443882c310be 0x141c241415386ba)) (q (w 0x12cc0a9849507f6 0xda417b887d049a 0xe3c0bf878108be 0xe1443882c310be) (w 0x214c329415386ba 0x3b453b417592fa 0x86e449889a82ff 0x1b5a0a9c1531116))) (q (q (w 0x12bc14742418732 0x4a406284610686 0xd6c2b7813f011a 0x1f843a38509063e) (w 0x54c3f989810fbe 0x93420987108587 0x199c38088ab104a 0xb0c0b481670d1a)) (q (w 0x3ec259836905ee 0x1c3416142cd82a6 0x126c161c48f059a 0xd7c4d687aa859b) (w 0x3ec04b89910592 0x54c3f987808593 0x15d424242dd859a 0xbdc339824d02e6)))) (q (q (q (w 0xe741f083690592 0x194417986fd0e0a 0x1c3434687010e12 0xb0c16682dd0562) (w 0x54c3f980fb0966 0x50452b831e8587 0x5943f7877c8593 0x2604185841515c6)) (q (w 0x12443a3885b0752 0x1fcc07d813310be 0xb361b4849502a6 0xb7604488cb0641) (w 0x25c4c8835f0285 0x22ac13082dd122e 0x3ec1b482cd02d2 0x2162161c1530586))) (q (q (w 0xb0c0a9c1530fe6 0xb341c2868c859b 0x132161c2c301f6 0xb0c166c0bd01f6) (w 0x1df20a9c15305bb 0x16ec39a84830486 0x125c3848a971256 0x22ac24c87050e02)) (q (w 0xe2c38681690966 0xb0c1b887870e22 0x54e0a982dd06e6 0x1704161c157126d) (w 0x54a16ec5c102ba 0x3ec02682f386ca 0x90437440bd817a 0x1b941cc86d28483)))))) (q (q (q (q (q (w 0xaa411a835c85ef 0x2f211ac2af055a 0x126444e4349892e 0x105c22188a31256) (w 0x8d42d487a90942 0xb841a482f708ca 0x15ec05e81530966 0x2f41c482f30482)) (q (w 0x2f44b78152846b 0x32c51e40bd846a 0x185a0a9c101020a 0xb3211ac6910fda) (w 0x86a120c0bd06ce 0x86e05e836b06ce 0xe0404b892905a5 0x21641db83b90592))) (q (q (w 0x2f41b5836701f6 0x86c3f982410436 0x126412040bd8482 0x3f40a140bd817a) (w 0x1fbc3fe40fb9122 0xaca10dc2930522 0x20ba120c7050d6e 0xa742be42c981ee)) (q (w 0xb4e05e8738859b 0x1a4430b89a50d25 0x12dc39442f38d32 0x172437c42f78976) (w 0xd6e2e88a348693 0x1c9a1aec24d0c0d 0x8c1afc4b70972 0x12e43684385817a)))) (q (q (q (w 0x2f41af88d10786 0xe6613f8800872f 0x140c07880f70a8d 0xf0e0888119027e) (w 0x28d41fdc0bd0ba1 0x12dc13c85c28823 0x1b5430e86df0332 0x111605e86cf0dae)) (q (w 0x2f408c82791265 0x1286126895e88bf 0x2f431785ef0c2e 0x12ce175845e895f) (w 0x1bdc2ff84a10d11 0x12be05e84af0966 0x12dc37b84b30c5d 0x26a42b344af895e))) (q (q (w 0xd242f68a3500f2 0x12be0cc84af0df2 0x181c34884b70941 0x111425787230e42) (w 0x7cc1fc82630066 0x26041ef81e103f2 0xd9445588c50b36 0x1254247836706d2)) (q (w 0xe5c36b4033817a 0xfe61af83fa872f 0x237a1e1c3c31469 0xd7c37986210832) (w 0x132c44c43fb817a 0x98c31581990832 0xbac51a83c30232 0xf0e05e83f907f6))))) (q (q (q (q (w 0x1cbc1a482f706b5 0xd6e05e83c30df2 0x7fc2368175094d 0x1e6c4af85bf0b6a) (w 0x464348824d0e72 0x18a41af838504f2 0x1bc438e87210c0e 0xe5c1ad86b10e46)) (q (w 0x9c44f74175817a 0xe14130828f0e72 0x5a438087110972 0x5d41c789810482) (w 0x2f41b3836906ca 0x28d4132885282eb 0x20e42b285b5080e 0x12e444c874d0e72))) (q (q (w 0x5d2120c0bd0832 0xce24a848f0066 0x11c20bac2eb0481 0x93439d42418b3e) (w 0x9942188aee84cb 0x17e407c8639049a 0x35c1b38369096e 0xaac36187bb0446)) (q (w 0xaa414f80150032 0x125401982a5001e 0x1e2a019c0bd091e 0x2b8a132c0bd02e6) (w 0xbdc397435b8372 0x6e03c801a870b 0x22fa1cbc4190a59 0xee449443c385d6)))) (q (q (q (w 0x12ec36843f9876e 0x12ec38e43fb8daa 0x12ec37944318e42 0x12ec38a44458dee) (w 0x12ec53844a18e32 0xd7e1af8384895f 0xe162f181730ba5 0x982272c0bd0a2d)) (q (w 0x5cc34944eb86d2 0x2f42e245078e2a 0x145e43988808a13 0x18a290c0bd116d) (w 0x109c4d1452b89e2 0x1546061823c8a6f 0x16922bac84b0da9 0xd4a2bdca7b105a))) (q (q (w 0x2f41bd4353817a 0xde605e837886f7 0xd5a1bbc0bd06ed 0x2f41ac4357817a) (w 0xd5605e835486b3 0x295218bc0bd062d 0x2f446c457d817a 0x161e05e88da8b0b)) (q (w 0x12d22c4c0bd0b7d 0x2f446744b5817a 0x167e05e874c8b1b 0x23522d4c0bd0b8d) (w 0x2f422745af817a 0x98e05e8262889f 0x202a2d8c0bd0fb5 0x2f448745b7817a)))))))) (q (q (q (q (q (q (q (w 0x16f605e894a8b77 0x234a2dfc0bd0e89 0x2f455545c1817a 0x171e05e879a8b8b) (w 0x22622e4c0bd1265 0x2f420045d1817a 0x185605e881e8803 0x1e5222ac0bd08a9)) (q (w 0x2f42e14647817a 0xa5e05e82968b87 0xb022aec0bd0ab9 0x2f43ff42c1817a) (w 0x1ae05e806a8c97 0x6fa326c0bd1219 0x2f44af41bf817a 0x8e05e80228ca3))) (q (q (w 0xdea015c0bd0055 0x1c242c840bd8f8a 0x2b8c51546598d76 0x7cc0fb88f90936) (w 0x166c3ef88590616 0x1aec384886106d6 0xe64353465d8cb2 0x164439646678fa6)) (q (w 0x19be2ac83568cd7 0x16b2339c8cd06a9 0x1544230467f8416 0x5cc3d183568aa3) (w 0x4642e446a381be 0x1ab627780628b93 0x1fb42c0853503ce 0x9e431346e184f2)))) (q (q (q (w 0x30c00582108e67 0x1df410e8461068e 0x9fc0b540c3851e 0x7dc0f980c31302) (w 0x122c149828f03f2 0x1f7c28f856f090e 0x12544558829118a 0xdac1b3865d091e)) (q (w 0x121e06f86728187 0x30e32e84970185 0x1692245c25d1391 0x198a32ec567099e) (w 0x97439ac8250972 0x1ce640c88868e6f 0x50c07b80f10a7d 0xcb442240f787fe))) (q (q (w 0xa4c0de86a68e77 0x21da39fc2590a8a 0x20429f4743944a 0x39429f4745810a) (w 0x9fc353474d81d2 0x96c35347538506 0x50a3adc2930eab 0x1dd609f811f0e8a)) (q (w 0x1dde4cb89990d4d 0x296052828b026d 0x29409bc8230d4d 0x265c09c87450176) (w 0xcd408140a58eee 0xfa41f383550086 0x194427485590406 0x84c25d859f0b0a))))) (q (q (q (q (w 0x1cac49788810e4a 0x3d450886950ea6 0x1b9437a853f003a 0x29407b84bf1122) (w 0x1dd406b87770486 0x13d44cb84d709be 0x182c38481491586 0x1a9a052c09b0256)) (q (w 0x2ee4cc828f0506 0xdea07ac27f04c1 0x167c2908565143e 0x50429f8111003a) (w 0x26444fd805b0da6 0xa4444089c300de 0x1bd432d870701ea 0xb541c580230176))) (q (q (w 0xe4421a82f71302 0x1c2435d83830e56 0x260437282db014a 0x16e35d8709141e) (w 0xfaa05dc4250461 0x7340e784a7035a 0xb4c32885190b6a 0x1c1c29c8647096a)) (q (w 0x14fa07ac4b70cb6 0x105c07a82c512a6 0x7840f9867b0886 0x1a9c109806f1046) (w 0x12dc0118695049a 0x1cb416a82db05c2 0x1f4c39583911302 0x1c2402d87250cce)))) (q (q (q (w 0x16e30580a50d76 0x1f401e82b9004d 0x6741a080e302e2 0x1674280854f097a) (w 0x108c23885a105da 0x170c05c82150842 0x16944bd84a506f6 0x9e13c81190b76)) (q (w 0x2454253827d0ce1 0xfa41f3846f08da 0xb4c32885890b6a 0x1cac0118695049a) (w 0xf632d86b90e0e 0x2e425280270a39 0x159426785b5066a 0xb4c28485c70a42))) (q (q (w 0x5d408c859f096a 0x1ae412e828f04e2 0xdea013c47d0cb6 0xaf450f88c1022e) (w 0x15941ab8355056e 0x1a5406f859f0ab2 0xe1c37a80270e7e 0xd9c43086e50602)) (q (w 0x1c1c35d8709007a 0x16c305862d0cb6 0x4641bd40278da6 0xd5415e8a1f007b) (w 0x167c2ac856506ae 0x1b9437a869501be 0x28341c4802305aa 0x1aec38485910f02)))))) (q (q (q (q (q (w 0x18b4305865b0e0e 0x1b4c013872d00b6 0x12e4335872a804f 0x29635d87090976) (w 0x1c5c3e589e305b9 0x8c34a824d0c96 0x10d430586bb0e56 0x2244488143063a)) (q (w 0x1aec38480a5004e 0x16c31681470bd2 0x62435340278c16 0x1c940fc892f1046) (w 0x18b40a385e9004e 0x73a013c60b00b6 0x171c2e18519084a 0x1ae43838539096a))) (q (q (w 0x2343a6810e80b7 0x16c3a7831f008a 0xa3c13882250232 0x7cc3aa86a70cf6) (w 0x111c0f081f903ee 0x1cb425b80230d2a 0x1cac185862d0dea 0x260442c87df0f02)) (q (w 0x1aec384836f1186 0x4b2022c02706da 0x16241a583e907ce 0x1bd4290872d0ca2) (w 0x230c42c87810602 0x1c2409f811106da 0x196c35c87070d76 0x1cac25d82430356)))) (q (q (q (w 0x114392802704be 0x16e44b80270216 0x2e6441850303f5 0x52c12584f702bd) (w 0x644212809b0462 0x1ae4383867b03f6 0x16d207ac1ff0cb6 0x40e25380f785a6)) (q (w 0x8c4125850b0362 0x3d40e381df02da 0x133c136826b03fe 0x3fc32d87070a52) (w 0x124075869501ae 0x1cb402287250976 0x12d41fe80270e9a 0x2e4088805700ba))) (q (q (w 0x1d5414782710526 0x11439284bb00b6 0x40a05cc0270e9a 0x1cb405c871f0832) (w 0x16c3aa828f04e2 0x11439284bb004e 0x1aec384872b0f06 0x116013836f004e)) (q (w 0x894087802912c1 0x1140a1836d0d4e 0x16c3aa8293051e 0x444884027804e) (w 0x1160b8887a8053 0xaa02dc1990b5d 0x70c05940b986de 0x23e047815a81d7))))) (q (q (q (q (w 0x264207ac17b07b9 0xce429041038596 0x3ae0de80ea8217 0x36009800d1501) (w 0xfd415988f911e9 0x43e19c84868027 0x165a08bc5651469 0x1efa096c173040a)) (q (w 0x6c4136415b87de 0x81433941898366 0x6c615d86a2835b 0xe520d9c25513c9) (w 0x1aca10ac39b040a 0x1efc47642258922 0xb2e19c83788573 0x67216ec33906b1))) (q (q (w 0x1b5a0cec2f10a1a 0x14a425a42ed8972 0x3de07b84a285e3 0xafe19c82bf0b19) (w 0x96437384b70055 0x18cc0fc86e90526 0x2b9c3a1402b809a 0x218c3b4888300aa)) (q (w 0x8c05c8a4504b2 0x8e431986e90972 0xae01586e3009a 0x86205cc4cb0b51) (w 0x1b9c01186450976 0x51c05385fc8433 0xac2ed8acb0c3e 0x151412982188057)))) (q (q (q (w 0x1340158291051e 0x86611086688057 0x16a211cc25d11ad 0x12e407b431d9072) (w 0x35c53b40f78832 0xfae0f98a06872b 0x169a1fac24d0b11 0xbac05c447185a6)) (q (w 0x73c54a81d08173 0x132e1948542890f 0x167a26bc9050521 0x13de15d84df8cde) (w 0x1702280c0911389 0xb6c3ef450388ca 0xd5a285c31f0642 0xdec37185610aaa))) (q (q (w 0x21641af86f306ce 0x143638286b70f02 0xe242a980bd0889 0xdac371835f06ae) (w 0xc4c188850d06ca 0x35c088850b0da2 0x1cc38281430282 0xe441c1835e817b)) (q (w 0xd7a188c7050d6e 0x1adc1c4885906d6 0x28341af451d8e0a 0x150e38286b706ce) (w 0x1c5428f81b10da1 0xe9439241b18dc6 0x9e42c0855f0e3a 0x19e40d889290232))))))) (q (q (q (q (q (q (w 0x28dc12181e103da 0x6c6371869301be 0x1fb400084e70a61 0x172c51a44e78dc2) (w 0x216c0ec86d102da 0x125438e84e70cf2 0x179c08c855f0e4a 0x6c414881610372)) (q (w 0x90c12c869301be 0x195c35a8825112e 0x18ac2a186e30e06 0x1ca428e86f30622) (w 0xc041b786090b22 0x1adc430830d060e 0x24742b341b18e0a 0x1c742598a350336))) (q (q (w 0x1ad42af8725092a 0x37c08c87030cae 0x159c15e852a89cf 0x1ad41758a350a1a) (w 0x147437987030cae 0x18c15e83568a1b 0x159c2b084f10aaa 0xce424a872480c7)) (q (w 0x143438e806306f2 0x1b442f384e70492 0x195c35a885b03e2 0xc1c180836b0e06) (w 0x46438286b710c2 0x182406f851d0de6 0x854392406386de 0x160438e8495082a)))) (q (q (q (w 0x37c031867915c6 0x164439485430dc6 0xc2c183836f0c12 0x59438286b710c2) (w 0x464138882303c2 0x1bcc0d8825d051e 0x18e188862b0a3a 0x29b40ab8877122d)) (q (w 0x134c11d823d006a 0x89c10e80630d26 0x6c40b2825d051e 0xdbc430836b061a) (w 0x1c52031c7050d6e 0x1b442b183d5073a 0x1c7411b89a70756 0xe3446186790922))) (q (q (w 0x1adc3c082e105b6 0x123c39283390e0a 0x18d408986f30dc6 0x55e19c81ac8227) (w 0x93406f848f0e4a 0x230c30481130d26 0x18c393835f071a 0x150c371851d0de6)) (q (w 0x2f605e87050d6e 0x44e13d827d0981 0x10220d6c22714d9 0x13940e741b1863a) (w 0x714258837e842b 0x9f647284b484f7 0x17aa188c2050b5d 0x1ac218ec5cd049a))))) (q (q (q (q (w 0xdfe14c829d0806 0x1caa009c4290025 0x12e425b87250186 0x100e24b855087ab) (w 0xb72258c9a90969 0x1f641aa42dd8576 0x7cc53244d389ee 0x139e3f9869c89cb)) (q (w 0x95410584750aa1 0x13c60f8829284ab 0xd5a286c15b0d6d 0x223c3b3451d81be) (w 0xd44190452b812e 0x9640bc8009012e 0x116c11641798046 0x26e410f85ad1496))) (q (q (w 0x96423e823d047e 0x7b4149422d8046 0x17ca1a8c02304b2 0x8c12c8a6d158e) (w 0x12742a2435186a2 0x9643f4895108b7 0x8c51f80c10d3a 0x8c12c83510526)) (q (w 0x6e43d94351845a 0x125c2b782551392 0xa3418187e9092a 0x11e212ac02304b2) (w 0x2b1453684a9044e 0x964181828d04aa 0x3e40bc42558046 0x1840ac40f982f6)))) (q (q (q (w 0xde0ef8321006e 0x1f8c01b802f011d 0x19f4060821f07ee 0x8c12c80f9147e) (w 0xde04b803680c3 0x29b40ea84751505 0x7b4030867f147e 0x11f4116835104aa)) (q (w 0x18601182590fd2 0x23e14f82a10645 0x1512060c3d10641 0x9643f48aa3037a) (w 0x96414980350046 0x30410c40f98046 0x3e40c180230a8a 0x96448b40c1806a))) (q (q (w 0xa4c0de8aa281f3 0x30404480f882f3 0x19fc56240c18046 0x11f414981f50a8a) (w 0x8c0eaca3f04b2 0x8c12c80c1122e 0xa4c0de85ac8183 0x77e2a2821d08fa)) (q (w 0x3040118259047a 0x77e12c81de8183 0x3e6011806101f1 0xe1c36386df0215) (w 0x100c1b386d30d8a 0x89c10c8861079e 0x6f447385f3065e 0x151414981d503be)))))) (q (q (q (q (q (w 0x184060869d01f2 0x18601182590fd2 0x1b5c31a81790a89 0x9643f486d10972) (w 0x8641e887e08183 0x15140bc88e706d6 0x8f401a87e909e2 0xd40608a3f04b2)) (q (w 0x18412c8a3f047a 0x209425d8a868183 0xd7c31a8a3901f3 0x5e40ef80c082f3) (w 0xbb436840c180c2 0x124c506823683ab 0x1adc0efc7830922 0x77a10fc35f0e0a))) (q (q (w 0x87c25d870d0d7e 0x77e03083fb06be 0xda10fc7e90b21 0x11dc11f8a6d0412) (w 0x225a01bc25914be 0x6b424e420984b2 0x8244128545122e 0x6b60ef80c104b2)) (q (w 0x77c12c80c1122d 0x2b541d58788845b 0x8fc536848f05c2 0x292c2f984771292) (w 0xdc33e423f84b2 0x123c12c817b0fc6 0xdc19f80d4806f 0x1244525823f091e)))) (q (q (q (w 0x9643f480c1045a 0x225c331403783be 0x2b1c1fb422d84b2 0x1512116c22d04b2) (w 0x1fa411683030f5e 0x12e401b891704b2 0x3040ef8259035a 0x2b5c2d6403780c2)) (q (w 0x11f412c8a3f08b6 0xa3a060c03700c3 0x198a0d6c253093a 0x6b40efca87096e) (w 0x304273859b03ee 0x18401140c1806e 0x2a8a030c0370182 0x8f447380350d0e))) (q (q (w 0x30452185ac8183 0x9643f4847d0c7a 0x3040fb8aa08183 0xa4a060c2590fd2) (w 0x964060854500da 0xc2c1e884428183 0xcbc51283930fc2 0xc40c18aa307a6)) (q (w 0x8b60fb88ab0a16 0x10340c183d30ca9 0xc8418d80310612 0x8b422484470eae) (w 0x18406084e71156 0xf543964031806e 0x22ac1c4897280c3 0xdc01884e70183))))) (q (q (q (q (w 0x1f5431a85f28063 0x1b520c1c031006e 0x8fe011822d896e 0xa4c03681f70be5) (w 0x1b5c11f82590a8a 0xc601880370306 0xdc01881f30525 0x272454986d68307)) (q (w 0x60c1298259047e 0xdc01881f314ca 0xc6c1c083e48307 0x111c3ab817b0856) (w 0x272412c84490fca 0xa4c0f98a6504a6 0xdc01881f30306 0xd1407983628063))) (q (q (w 0x540144037858e 0x3ce45588c48053 0x267a0bdc8ab10b9 0x5ac0064183855a) (w 0x8fe25c864c801b 0x2105c20b0805 0xbdc16040018006 0x54e0a381528007)) (q (w 0xd7a127c4bb049d 0x12ec32542558e6e 0x60e1588182851b 0x82a160c4b70a05) (w 0x14000420b88ea 0xe23e80028003 0x1df2002c2771369 0x9ec170842f0262)))) (q (q (q (w 0x4c6011835f0c7e 0xa4412981f703bd 0x4c413dc35f051e 0x1c44159838b0263) (w 0xe2425b86c3070e 0x4c415942ed8046 0xe2c176870d0d7e 0x4c60118389070e)) (q (w 0x4c40f986bf0b35 0xbb6011838906be 0xbb425b86c30b35 0xe241af813103e6) (w 0x2f2098c4990046 0x12ec2f342ed895e 0x12dc37c42f78bd6 0x12dc2f543038dee))) (q (q (w 0x15409443098bda 0x77c14381411122 0x24bc05788230386 0x2be098817903f2) (w 0x1e418486350775 0x1cc0578031037e 0x6e44c582628643 0x1f54184827b00f2)) (q (w 0x1cc05780310642 0x98c3d380f884f7 0xbdc1af80790c6a 0x1cc01880af04f6) (w 0x7b441d829084f7 0x9ee13d802285ef 0x4d4186808100e1 0x24bc0118161015e))))))))) (q (q (q (q (q (q (q (q (w 0x1c60fc829304ae 0x1c40e181c505c9 0x7e4497829304ae 0xd2425b862e80e3) (w 0x2c0a057c3030232 0x77c12980a715f6 0x4d64ac81310046 0x1d4428987c51469)) (q (w 0x9c414881e1038b 0x144417581990b92 0x28a441084910232 0x9ec09881350c6a) (w 0x4d60188959037e 0x8c0e2892d03bd 0x28a40df827b0062 0x25640988135065e))) (q (q (w 0x12440ef80228263 0x94e4ac8135065e 0x264143805301a5 0x4fc011802f03be) (w 0x4440538a6b0282 0xc3c12985110262 0x6fc0e380710062 0x14e4ac8135065e)) (q (w 0x1c631784bb0c55 0x14c011817905d9 0x14e10480238062 0x275c31a845901a9) (w 0xefc011825908fa 0x1df411383f6814f 0xefc02980a70a8a 0x14e095802304b2)))) (q (q (q (w 0x1be45768ae70365 0x1cb428a855512d2 0x5b410580d7039e 0x8f413189c3079e) (w 0x7843d78219035a 0x1514149877d043a 0x8c12c847d13ae 0x12e438d86c30256)) (q (w 0x2a8411d405380a6 0x96423e89d70b5a 0x34e31a80a78046 0x8c12c889700a6) (w 0x8c1b386e880a7 0x964029889701a6 0x2aa029c4b90046 0x245c3ae80d5861a))) (q (q (w 0x8644308a6d05c2 0x1df41b781ad044e 0x151444b80d30d86 0x8c12c847d13ae) (w 0x4ac02980730972 0x18c03980d480a7 0x29b401a8ad1122e 0x874113823d10c2)) (q (w 0x34c3be836f035a 0x14c35b8545112e 0x96423e89d70256 0x12e431540538046) (w 0x29c19780638c62 0x8c12c889701a6 0xc4c26f405380a6 0x5040838afe81a7))))) (q (q (q (q (w 0x14c03980d30d42 0x35c170803106de 0x245c1b3821d047a 0x8640d683f714da) (w 0xa4c0de80a7044e 0x854011854504b2 0x5b41138a6d04c6 0x15140de80a7035a)) (q (w 0x8c12c829303c2 0x29a4011403180a6 0x34e0f6816a80a7 0x7dc053806d0a89) (w 0x8e01180530062 0xd4a018c19f140d 0x1f7c47540538576 0x13341ac406d944a))) (q (q (w 0x28bc36840a78466 0x41e011804c81ab 0xd5434780df0c09 0x12ac079405380a6) (w 0x122423041318886 0x15bc1f9820d01ce 0xde1068345006e 0x39e2dd87711079)) (q (w 0x17e209ac2050af5 0x5e635286830aae 0x1e020d6c2bb154d 0x6ce1c886250c36) (w 0x1b4a0dec1990b85 0x82636286c7057e 0x1bcc38e82470e29 0x1bba105c6e30e4a)))) (q (q (q (w 0x1bdc37886d9035a 0x9601283c4841b 0xce44b487c70b75 0x87606f84f6842b) (w 0x61e0c68187078d 0x1a4211dc0db13b5 0x25c01c423d9432 0x94e0cc874a8073)) (q (w 0x170a12bc2d711d1 0x275212cc5c7084a 0x114436d427b88ca 0xed41d786eb0e0e) (w 0x17ac32185ec850f 0xbc40342bf8bba 0xcdc24c862085af 0x131c2b9839f0b7a))) (q (q (w 0xb0410b842312fa 0x186430886230b8a 0x119411f86290976 0x12ec2418481031a) (w 0x12ec23884650b7e 0x1894506418d8c5e 0xdb40d942178c36 0x18a4175837685cb)) (q (w 0x154c248861d0f8a 0xce406f89690182 0x123c172862d0bde 0x188401186170c36) (w 0xb9410b861e85cb 0x164403842e58712 0xb9630d862505ca 0xbb65508a9f13cd)))))) (q (q (q (q (q (w 0xc6c15385ab0fbd 0x231a190c033058e 0x1e42f2432381e2 0xd14191432f8d9e) (w 0x1f2c049808d02ba 0xcde04b87ca8647 0xa0e13f8283002d 0x130408980cb0141)) (q (w 0x443c80d9097a 0x54c1a681008003 0x44e225853e8143 0x54e37a80610821) (w 0x105219fc5390961 0x1f7c33b83cd1476 0xd3624d87dd0fc2 0x1cc4c286470e2e))) (q (q (w 0x18435d87090a16 0x14fa1a8c69503c2 0xd4e1688ac31206 0x8fc08a834b0efd) (w 0xd4c31681530c26 0xdcc0308707069e 0xcd430941158e5a 0x50c06b84d2847f)) (q (w 0xefc15d831700e6 0x8fc28785710742 0xca454d81150dca 0xc3c17583c3064a) (w 0x15341b987070d72 0x16a441c859f0ab2 0x261a08ac72d00c2 0x21c54d423f82fa)))) (q (q (q (w 0x244045853e864b 0xd6601186948653 0x258c044802d0161 0x1aec060402d83f2) (w 0x14e40e240b180c2 0x4dc36981e103f2 0x18b408c80b10faa 0x2c637a80610722)) (q (w 0x19ec05884910e3d 0x196439540b180c2 0x18405887250976 0x6242b889b08163) (w 0x16bc101887b0986 0x1cc03a81410222 0x94c0e6817102de 0x1c1c35c865b08aa))) (q (q (w 0x14640cc80230d2a 0x16a441c84b5099e 0x5c403b81d0826f 0x18540de811d10f6) (w 0x79c0f1829104e2 0x1c1c35c813703c2 0x14640cc80230d2a 0x265c35341c5896a)) (q (w 0x9c40de81190c5a 0x7142f482911046 0xe064e5823686ef 0x2a3c03d818913b5) (w 0x9741c086d30172 0x80c138828f1326 0x84c2dc85af037a 0x5c40b7871700e6))))) (q (q (q (q (w 0x94c0e686a702da 0xddc0f081f508aa 0x8c34a81c50bd2 0x14641d581990dea) (w 0x20e41fe84b5099e 0x27b430541c58b52 0x1a5435d870901be 0x24d42c242538046)) (q (w 0x7340e7842504b2 0x8c21bbc4b50a32 0xa4c138824304b2 0xddc0f083818522) (w 0x44a1bbc4b50a52 0x50c372811f0242 0xddc06b8253027e 0x8c34a87070d72))) (q (q (w 0xffc16b853e8227 0x1cc29c88910286 0x9140af41138226 0x5c40b78585107e) (w 0x7340e7819104ce 0xa42090c4b50a32 0x182c09081e10506 0x196c570874d0a7e)) (q (w 0x1a5438487070d72 0xbc06b80730046 0x94e2dc8111027e 0x1c241a789ed13c5) (w 0x11411842678d76 0x78c14982430b0a 0x182c09081e103ce 0x26413386e501da)))) (q (q (q (w 0x1cc06b802f04a6 0x44408e85b9027e 0x196c25a85290226 0x8c34a87070d72) (w 0x19ec05885e90dea 0x1aec0608350808b 0x7c46441138046 0x1441828231039e)) (q (w 0x90c2e182590406 0x9e42d285b712f6 0x1ae432d872d0efa 0x71401186950e0e) (w 0x146437a862d0232 0x1ea425a84cf0a52 0x44c4e184910b1a 0x19ec0e2871f03c2))) (q (q (w 0x7e18780b1008a 0x1c9406089590511 0x50c03981cf03d6 0x90c12c823101ae) (w 0xa44411829304e2 0x1a5435d87070d72 0x1bd431681190046 0x44e25a85290a32)) (q (w 0x17a408981b7003d 0x7e022867b0162 0x35c09f88f10421 0x7c29c83770227) (w 0x1ae4022862d0232 0x1bd401186950e0e 0x203200fc67b0162 0x6440b8816f0426))))))) (q (q (q (q (q (q (w 0x7340e786a7032e 0x1ae432d81e103ea 0x11601186950e0e 0x153c25e80e30681) (w 0xd2c174806909b2 0x14842db812f094a 0x64435382850e5a 0x208c13885c3032e)) (q (w 0x1cc05a80450522 0x4fc0a180570252 0x1a5435c865b01ae 0x167c277809b0046) (w 0x16343d484b50a32 0x9c37a862d0232 0x12d4294838080d3 0x182c1b7872a8243))) (q (q (w 0x21ec11882490496 0x170c2e382590322 0x8c34a84b50a52 0x3f20dbc6b90e0e) (w 0x9e44c9872d141a 0x7d435381b704e2 0x22440a188f10242 0x1cc03e807b0282)) (q (w 0x1c1c35c806906ee 0x8c34a86bb0e12 0x1a637a862d0232 0x13520dbc0d70ee9) (w 0xfa419d8043000e 0x19441aa810507ce 0x1cac30582430dca 0x26544cc802706a6)))) (q (q (q (w 0x7e439286a70732 0xddc090807d00f6 0x1a5438386b90cb6 0x1564274809b0046) (w 0x1e2cf81b7132e 0x9e41182610525 0x1d140228abb0706 0x1c08d85b900e6)) (q (w 0x1c2425a851900d2 0x1e37a80230d76 0x1c36980890a15 0x2c433d8709003e) (w 0x1c2435d8816800f 0x11b44be8650803f 0x9e44bd84a508de 0x196c392838b0c5a))) (q (q (w 0x16343d4872d0d72 0x1cac126838900c2 0x7c30580230d2a 0x2ec19f4043800e) (w 0x7840fc80df0b0e 0xe2c42f821b0dca 0x14a438386b9070e 0x1aec1c48061096a)) (q (w 0x1a54395824d0e12 0x7c021860b0046 0x253433d8007061e 0x7e00386bb0e12) (w 0x4da021c499000d 0x166a022c1eb014a 0x18409b806983c2 0x10c249871f0d76))))) (q (q (q (q (w 0x1c92058c0070cf6 0x10c38f80b1008a 0x124c39640458cf6 0x44431687730fda) (w 0x2940a084bf0b1a 0xb4392871f0112 0x1b4c003867b0086 0x1142f480ff003e)) (q (w 0x27dc22e853e805b 0xb430580070e9e 0x166a003c01f0da6 0x22c1ff401f8d76) (w 0x10e4d7853e805b 0x2401a802f12d5 0x17429f4035800e 0x1160038abd024a))) (q (q (w 0x20c022884503b5 0x1b4c0038a9b065a 0x11408a86f4808b 0x11601a86d30e3e) (w 0x14fc05f8abd1535 0xd60038035008a 0x10fc51683e91415 0x63c0ca81db03c2)) (q (w 0xc7c1738407117e 0x20e42c787070cb6 0x16d420c87590ba2 0x116003872d05a6) (w 0x114041c097000d 0xd6395871f006a 0x10a022c24d0461 0x20c04a831f05f6)))) (q (q (q (w 0x1a01ac007006a 0x238c11840438e76 0x1a5402181dd02da 0x12d429480d70046) (w 0xd43698325000e 0x12ec1784035800e 0xf7c1eb8a7c8087 0x1cac25d83ab090a)) (q (w 0xb4c2d3849102da 0x35c01a80430462 0x1cac305824d0976 0x12c033819c8087) (w 0x4bc136837b035e 0x12e27687730f8a 0x1bc02183290285 0x10e0118695000e))) (q (q (w 0x1a033c083063d 0xb1c2b6408383e6 0x7c442f8a9b012b 0x1b9400386bb0e12) (w 0x2a6a041c0830e4a 0x8c01340a594ee 0x1b941b483670106 0x2c650080068107)) (q (w 0x12ec05880350149 0xd6003872b0922 0x22f4460811d06f5 0xaf415b83350676) (w 0x196c06f84df06aa 0x14242aa86f50e0e 0xd64030858d0f8a 0x280436940a58106)))))) (q (q (q (q (q (w 0x12441b7860b014a 0x12641808007006a 0x1aec3848860806b 0x2892052c725006a) (w 0x9fc58140438086 0xa4c14781ed0d4e 0x1c244618373000e 0x10c1b840b18d76)) (q (w 0x1c353882303e2 0xd3c05887ef06e6 0x1c2446180a50106 0x8c35d8725006a) (w 0xd424c86f4806b 0x7cc00f80358922 0x16401ac035000e 0x54a021c0070522))) (q (q (w 0x35c09f8111148e 0x1b4c25a85290462 0x6e43d387b300c2 0x10c0b6817d0d4e) (w 0xa4414988230486 0xd438f80070d76 0x142a01ac0230d2a 0x1c2419686d3012e)) (q (w 0xd40f98725108a 0x8743694035800e 0x1c0f9801e8087 0x2ad40338a9a803f) (w 0xb4c2da885304e2 0x1e043ef872d00c2 0x1c7c00386bb0e12 0x10a00fc01f0e4a)))) (q (q (q (w 0x217c16d86e51322 0x182c01a8717000e 0x1c2435d82ad1186 0x7cc3f54043803e) (w 0x1cac25d872500b3 0x1c35d87090b22 0x7e00f804300c2 0xa32021c059000d)) (q (w 0x230c3058059849a 0x10c39288610e56 0x1c5c35d8709055a 0xa3438b4043806a) (w 0x260410d4061806a 0x8a435d87090eb6 0x7cc00f81ef0086 0x14dc0034067800e))) (q (q (w 0x7c030872500ce 0x23dc54d406188fa 0xa4c0f9872506d2 0x90c126860b09e2) (w 0xd400386bb0e12 0x1860308043003e 0x19e12e8219051d 0x7cc0f688ff0d4e)) (q (w 0x1cac0218035000e 0x67c245404380c2 0xd43848293140e 0x7c1148043000e) (w 0x1e1ac80610e56 0x7e156842d02f5 0x183424882d90b7d 0x10e24a8006806b))))) (q (q (q (q (w 0xbd43a38605006a 0xd9c30185f910be 0x17e429740358bf6 0x10fa030c3670c06) (w 0xf8420c828d1212 0xb4c2c580610c12 0x181c247860f096e 0x1861b3860d0c0a)) (q (w 0x119c3a082570049 0x12ec1f085bf0b52 0x217c180834f0c02 0xd9c30686030bf2) (w 0x105c1604025800e 0x180c2d9817b0c1e 0x9430440838c1a 0x184003839d0106))) (q (q (w 0x217c1b383650c0a 0x25430386030bf2 0x180c2fc885f0bf6 0x60c01a8608804b) (w 0x17ec01282f50e8e 0x180c2fc885f06ce 0xd623684ca804b 0x119425b84710901)) (q (w 0x125400384910c1e 0x250c1ef83670c1a 0x18630185f910be 0xb4c2da84651245) (w 0x1834003857d0976 0x1254030860906ce 0x184248860e80c3 0x20e3c0860e80c3)))) (q (q (q (w 0xd9430185f90f01 0xf7c40a8608812b 0x29624080f70946 0x1194058c497000d) (w 0x169c1b3860d014a 0x18430382d30b6a 0x9e41c785ee814b 0x180c2fc885f014a)) (q (w 0x2ee249860e814b 0x12dc05d40a5814a 0x2961b3860d014a 0x1c05dc2790b89) (w 0x180c4c083210bde 0xd9c30683650bf2 0x25604a860f014a 0xca052c46501ed))) (q (q (w 0x45618780f7892e 0x1194041411b804a 0x180c2fc83650b7e 0x1c1b3860d0c12) (w 0x20e04a86050236 0x114c102820104a1 0x15e42cc8005030e 0x119416985090b6a)) (q (w 0x7c30784b70afa 0x18042f88007073a 0x20c08a860d0c0a 0x1843038025012a) (w 0xd9c30185f910be 0x7e07b8006800b 0x9625c82790b8d 0x145a030c9e30275)))))))) (q (q (q (q (q (q (w 0x37c34940838046 0x37c02640958c12 0x46413c83670f82 0x1c4c0b983830c52) (w 0xdbc37888870c0e 0x1134102894d0756 0x71c23e80c308ae 0x1c0435980230d22)) (q (w 0x37c0ab40f78e3a 0x1c043598a0d009a 0x4560118691049a 0x45608a83890de1) (w 0x45408dc48f000d 0x4543c18606822b 0x3dc3e784b70342 0x45638086b3038e))) (q (q (w 0x12e421885910e45 0x1acc3808115086a 0xbc04c41158332 0x8c09f814113c6) (w 0x84405f80fc805f 0x3f6011802f11e2 0x49636184b70d7d 0x1b5a097c16903bd)) (q (w 0x12e42f34137845a 0x12e4349413b8bda 0x1ada0a9c0230d32 0x1c3a0bec6c30972) (w 0x1a5a0c3c7030972 0x65601186930976 0x67630784b70c19 0x67e3a587311261)))) (q (q (q (w 0x12dc34b41a1911a 0x12e430741af8d32 0x5861b78160836f 0x27620d7c023035d) (w 0x1e443b7874b1212 0x81413485330a62 0x290c0ef41c582e6 0x9820eec9471046)) (q (w 0x290c4c141ef8046 0x8c0f780c3038a 0x7741108271022a 0x12dc38c41dd8526) (w 0x1abc2cd41ef8e36 0x30c22683ab110e 0x7760e381dd0046 0x806411895903bd))) (q (q (w 0xc7a0eec29103ba 0x117c03986cd05ce 0x7a431385810966 0x1c4c147827104fe) (w 0x7dc2bf825d0e36 0x7740f086af129a 0xeac44386fd022a 0x71c01180c3089a)) (q (w 0x1bf44a687f50433 0x11341d588870d5e 0x8760e380230186 0x160434282e70e79) (w 0x185c08c84b308be 0x1fd4147827104fe 0x152c34c894d04ba 0x5cc34686830d22))))) (q (q (q (q (w 0x4540ee81e1043a 0x30c22683ab110e 0x1a1210ec1c70046 0xb9c17582b50636) (w 0x253420483cb0d12 0x1a0c348868f047a 0x8b606180230d1a 0x19c331849f0259)) (q (w 0xe740cf840507be 0x72c28988410186 0x253410c86ee847b 0x3dc11e86af0dfa) (w 0x14544208579045a 0x221c10e81cb0a26 0x8c061844d0756 0x7840fb8435038e))) (q (q (w 0x1c8207bc11503ba 0x3ca0e5c723096e 0x28d210cc0f7140a 0x21644c08303015e) (w 0x73428987c5024a 0x4bc08a81e100f2 0x7740fc830903ee 0x86431f80f70396)) (q (w 0x96c48d8580843b 0xa9c44480af00e6 0xacc42c89810a16 0x86431f821d026e) (w 0x49409781df0396 0x7740f081f701ee 0x3442bb826881ef 0x110433a40d1840a)))) (q (q (q (w 0x1e020e5c0f70522 0x8c170817b0d3e 0x71c4558675052a 0x3dc25681cb01ee) (w 0x1c8c25c871c81ef 0x4ec19680bc8397 0x2f621d80bc83bb 0x6da0fbc4b90de5)) (q (w 0x54c011809501be 0x3ec42c88f0836f 0xdbc1b3836b0433 0x95439a87e90732) (w 0x8760a0802302fa 0x7d40e1c1c302c1 0x118c0d0422d956e 0x10dc1f6812d0486))) (q (q (w 0x210420484050532 0xe740cf85130762 0x9ba096c47d0e96 0x1dcc420881106ea) (w 0x21840bc804c833f 0xe241c8836705ca 0x90c0fd8167071a 0x123c003828f0046)) (q (w 0x5e652681c701ee 0x4b42bf83f90b21 0x7d4147825d02d6 0x784247800702f2) (w 0xa4408a81c70046 0x1c04359859082f3 0x1a0c2c8417982f2 0x8c0bc81a18d1a)))))) (q (q (q (w 0x68601181a082f3 0x5cc096843d01a1 0x1adc35986af01a3 0x1bf2096c0f7022a) (w 0x1644380870501a2 0x9c407b8115025a 0x1642068c1a102f2 0xeac06883f90ff2)) (q (w 0x46c0e38023089a 0x5a40b380f881a3 0xa440f0874a825b 0x7140cf82710a26) (w 0x11142508205073a 0x71c01184931252 0xeac2188195022a 0x3441d3811b089a))) (q (q (w 0xa0407c40d181ee 0x26c5724179850a 0x59c1c1419f81ee 0x5f41af819f04aa) (w 0x20cfc0f701a2 0x14d417784e909de 0xc0437989a108be 0x51c1b5886110b2)) (q (w 0x195c35a87290c12 0x54c08a81e703d6 0x18c0e5818702fa 0xd7c12f8243033e) (w 0x34412a81ab02ce 0x181ee 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8633909463348922408977),(1,9298249016216269037624),(2,14429650968),(3,1982578),(6,1026919682832433294),(9,616566986015747811327707029698),(11,125356406571155),(13,44131105699797614385815567),(15,14430093426),(16,747804643539490373091471999016),(17,183),(18,563012079183962138),(19,136351657099416),(20,96768768565387),(21,14362001441),(22,11745337483),(23,7896134300738774040720),(24,8671005642625155195053),(25,133605294268622),(26,1010196855453372310602627276866),(27,8966171580347039801491),(28,1035941725963935914),(30,190221619118109),(33,1925234),(34,11437526291493953937430),(37,69288159441035390369414048748434309137),(38,14362787926),(39,1414189110893363247),(41,103371643899063401735405647),(44,544997684231462937),(45,576519579531337754),(48,7896026205001734037643),(49,1135039057962737692),(50,7505115550093248009750285254524978),(51,16712007861),(52,16174825521),(53,9298276038914215903288),(54,9298185953725314728081),(55,99516339609744),(56,1117024659453255708),(63,1080992567254974570),(65,9150666027836277719184),(71,13893132430),(74,8855256894083166822423),(80,25577393803537102422210784353930290156846958428177),(82,4612231017211802509372),(83,26297162157928486757777430),(84,9150666051479267893455),(86,6493952051612128206984),(87,9298276025714439364635),(88,1794162),(91,16174669996),(92,4722852930459380867114),(93,68727597850653),(94,16107184237),(96,139104395845826),(97,16712081522),(100,8929251070601654919318),(104,139103925444655),(105,107214464753839),(106,8855473096552094556231),(115,34759974990670162395635738),(117,103915459846280),(121,138554640253160),(122,1040455772025577647),(123,132506855677999),(124,1117024661064220801),(125,963870386017124486),(126,65894353303298028929745040),(129,127007485976711),(131,1753174),(133,576523980329639962),(135,34759975013185961509404697),(137,8043708253328584605719),(138,128651517878315),(139,1932103070121582618),(141,2072690),(144,435793583144327607455123193878),(145,1396217599444803639),(146,138555109695617),(150,136355549847681),(151,1135043460908548225),(152,16175153384),(153,1058471271187734731),(154,4612231017210325688349),(155,1135043459364692046),(157,1135039057157431312),(158,10066550799),(166,80273610948643),(169,138554572283958),(171,4243161012351801942038),(172,873792345753075846),(173,136905372786883),(174,124804368777350),(175,14905419600110310195234),(176,136901010006156),(177,8855473062466562695215),(181,13087703212),(186,563012083009675343),(187,123617129618052973334986786),(188,1139547061274255489),(189,1117025214578606280),(190,138554572824705),(191,118209245290641),(192,100067236438150),(193,136355616964813),(194,126456052375686),(195,138554572284005),(196,172630640795674),(197,1053921485226065999),(198,9150287690829002579996),(202,136355549028406),(206,1135043455740813336),(207,1053928633124904977),(210,95669055742090),(211,128654404575370),(212,128654538793098),(214,886401642377635721902182555727),(215,138555109154870),(216,576519582752784426),(217,16980181020),(218,128452353101016640017219596),(219,9298239960631724400663),(222,576519580202426394),(223,16174645294),(224,932341339932147846),(225,1121500222876655761),(229,1135039063197229162),(234,1135039061318180942),(238,1135039057157431375),(239,1135043457620213889),(244,1035947771532460059),(247,1135043460975304806),(251,1080983765994414170),(256,1135043461713887361),(259,11289920813158069854226),(260,599228873367427325788653469746),(261,7505090788874315469965556129333298),(262,59487983428382150590640564383324520527),(263,100067639189650),(264,927837190817448070),(266,517963990765379606),(267,139102650597404),(268,4624919288422844136590592651231374),(269,9298276005924572463256),(270,9298280541409768489089),(271,139104932610232),(273,14430077048),(274,16980140138),(278,16711524497),(282,777497073546983741538617909274),(283,9150639022733872717976),(284,136905507012789),(285,2008094739883495912427413026521098),(287,127005338452103),(288,14757935755252007075892),(291,111829881547431942942285874),(295,511845826872498371281026473866656024305681),(298,1135039059909247105),(300,316942875637788180050570698778),(305,1425454),(306,4722830383870988599310),(317,111830250545370408986271799),(318,576490992228941846),(323,1666464917665529957),(326,66528037625912),(330,16980582641),(331,188022327369750),(348,8560329705974331457736),(351,7505115550092362133623752429551632),(353,614090803558139176332473483398),(354,13893181575),(356,14430101639),(357,1558308699096408090),(358,32040297801453765893636102),(359,963883583378350214),(360,14429593735),(361,3383424),(366,103367400792108542871592982),(367,136905372786864),(374,9187564043226448298156),(377,623994323982904503693423796250),(379,11745468558),(380,98967590469656),(382,981897982156300426),(383,1053962173263995018),(385,1135043460169998426),(388,1135043455203942416),(392,576523977913352218),(395,1504245711217672206),(398,9150269686871960772624),(401,1094501718279512271),(407,8634004047191259602959),(411,127008023109807),(417,9150679559528296947890),(419,119861130453138),(420,1135026963334791195),(422,41875590807105856515045751112655519910),(426,188022327492630),(427,188022327394326),(429,12685000875),(430,8633760840166997958711),(431,138555110064257),(443,316942875637765657652977909774),(444,190221619183642),(445,190221619118106),(446,13097638680886774136866),(447,199027308986435),(449,136904500068509),(450,8486322008206566809616),(458,11745239063),(459,109412398870107955571318831),(460,16711590045),(463,194620672491619),(464,194621209362531),(465,194621209395299),(467,16644964585),(468,16242229475),(469,16242262243),(470,1085466478055383212),(473,277331515939597768003812868140),(477,98967590404112),(480,16174825617),(484,108202698242195238399959087),(501,1085493966248730794),(506,576527280541982745),(508,127008962429102),(509,1117024662808698958),(511,10537255051),(512,7708172342585058639871938595741722),(521,38690238458684245478793272),(526,11745468573),(530,30225580708309479234822183),(536,1117024664687747178),(537,1135039063399170220),(546,1117024663614005338),(549,1089990971020664967),(551,940939013525417482116043333661),(554,576487143736950822),(558,14698537099),(564,13892796561),(569,14698274955),(573,138555110105268),(575,63145794043468081231188187460934246448),(579,91282754871981364071415822),(581,9187505471139035340972),(602,3539072),(606,14351864145614343323654),(608,14315123789751604543522),(609,14942159955973048975366),(610,119857237573770),(612,129204361674891),(615,3547451),(616,4237642543515028428393852329292736486841876514),(619,125356943507627),(621,138555110105261),(624,3318037),(626,16175112367),(627,1597518),(628,3514649),(629,1117010917504499892),(632,12349464721),(635,576517382991372310),(636,3350817),(637,14647165183078376472610),(638,3187043),(639,3186983),(640,14429839495),(642,3285347),(643,8855473083357954695207),(644,3440768),(645,15302516878),(646,136904701403248),(648,128654941454442),(652,3547439),(653,3186995),(654,1540278906014588953),(655,126458200187082),(657,1941677),(660,3547447),(661,13892968595),(662,13355929156955451023407),(663,9150670554529273667778),(669,1035908187906162790),(670,1053942371987087403),(672,1080944184179867760),(675,702641815480746012),(676,262473514573395310948597170186),(677,1085467577835462710),(678,3514703),(682,3449175),(684,3514711),(686,576523978249003034),(690,3514715),(692,1116972981198831736),(693,1053922586415644778),(694,13893214406),(695,15705358563),(698,9298276038911934242894),(700,3449191),(702,68727597850680),(703,126455918198886),(705,15772278923),(706,576491542320398358),(707,4722911466257004249113),(708,70376865300536),(710,3408000),(712,139104932888770),(713,125356406571179),(714,1360145914492403726),(716,3449203),(717,16174825648),(719,3506304),(721,8634112112688173015079),(722,1414199008578387997),(724,3473536),(728,11437765008663691845682),(731,70374851690525),(732,1163291),(733,190221619183645),(737,70372771053594),(738,68727597850684),(739,70372771119130),(761,113261778665550),(762,8486430115490425069607),(796,819735405792378934),(799,1135039612953878729),(800,927821796849270862),(802,117659825176662),(803,4722830383871055749134),(804,981864992377716826),(808,70376865202232),(810,1053962173465329862),(814,1562817796281614365),(815,13355827335),(817,138550546104444),(822,108202661326189092844003375),(823,235851083202582),(827,1085495068847571138),(853,16617114724944771795730637837180223498),(854,583941158325065313487799322916662754287622),(921,1035913684591624253),(922,1135039059573702785),(924,1121528813870399670),(928,3481959),(929,76170370118782889856434315),(931,127008023109834),(932,13892804747),(936,1360145914559586318),(943,12215279762),(944,139104396075209),(945,14429659278),(946,14429667481),(947,13892968602),(949,819733752497750062),(950,15369183352),(951,3449143),(953,3416379),(956,1134987379708313724),(957,1135011022027235484),(961,139103523324057),(962,113813011087535),(968,3481903),(969,206716776947813),(975,8486484121853924925523),(979,16979976365),(980,3416445),(981,113811198787734),(986,14315123807345938333762),(987,10336018579),(989,14430003350),(993,14698602643),(994,3416411),(996,517963990765715482),(998,1135004421198839854),(1000,13893214383),(1001,16174653597),(1002,16980517037),(1003,1135039057694302232),(1004,8929260079443331440723),(1007,15302484168),(1009,15503745190),(1011,13208413754460270542886),(1012,16711983288),(1016,16174678125),(1017,1695939),(1018,8486484158686758821927),(1021,10537320595),(1022,1135011022362738844),(1031,13872528070710057934904),(1032,3416435),(1035,125359023997081),(1037,13651153631026661179442),(1038,128654740119690),(1041,1482928),(1043,10335928343),(1045,13651108582384393183287),(1047,13892763783),(1048,594245071879327059109264850984),(1049,1666395090623021111),(1050,1400971),(1052,3481963),(1054,1414193508939915290),(1055,14942272563556993163270),(1056,3416427),(1057,9150620988537844391975),(1059,132506990731465),(1060,11437373169657520111641),(1065,1711436585461702716),(1066,11208343687),(1068,125359024046274),(1069,13893189807),(1071,125358755643586),(1072,136904500150466),(1075,125359024169154),(1079,1507377),(1082,7379382256351304581254),(1084,381132867843024945416319464148066944294922),(1085,247607957162471252242194317318),(1088,1116996073896181912),(1089,10335953035),(1092,136353804820632),(1096,1204366),(1109,1974501),(1113,16175161517),(1116,127006881423399),(1117,84629271669755058527059985),(1118,2028466290842674116885172300431366),(1119,13356005721448725102666),(1121,125358017364121),(1123,1040449725517127830),(1124,262466865186225991416331452422),(1134,2028466291749516073565333873770506),(1141,13893189777),(1143,74962256293719262832951494),(1144,119857237680263),(1145,1441853),(1146,1058472370632253645),(1149,1228827),(1150,1228939),(1151,131957033582792),(1152,16175136941),(1153,14429692051),(1155,34759975013185961509208089),(1156,466993),(1163,131953744789648),(1164,221207),(1170,1666456664415027250),(1171,16175169681),(1172,1044962122311057582),(1178,499769),(1179,1117024664487215270),(1181,138555110105277),(1182,13087727702),(1184,138554640253129),(1186,127006881923177),(1190,136904500273346),(1194,16175169709),(1196,1974445),(1204,1540294300586926102),(1211,819741454247182390),(1212,96218408689806),(1213,1711438235534458909),(1216,125357748928669),(1217,100067639132214),(1218,100067437764751),(1220,777502516148493557004636192815),(1222,8486322025257252274310),(1223,9187564045425740382402),(1224,13893157039),(1225,12617949337),(1226,12147990681),(1227,11611119761),(1228,12349513885),(1230,103916063924278),(1235,1080992560945946667),(1236,1950085030084952078),(1237,16980025497),(1241,1053938531213467790),(1243,8486470663288824971398),(1246,13893132463),(1247,981902926401323098),(1248,8523413684433464967302),(1249,1080963428250927248),(1250,14429569159),(1251,1134986279256989775),(1252,1026919682899566764),(1255,69823804979453883109982342),(1256,73148498413213370851410054),(1259,15369437304),(1260,1396179110161997862),(1261,29922832695026112912244742),(1264,84122774093878),(1265,963870386017198219),(1268,1414199006162493482),(1269,981868841540862042),(1270,125357345972377),(1273,11745304711),(1275,14698094739),(1277,873797845257437327),(1278,8523413693231168536710),(1282,16644907238),(1283,1035927981665935530),(1285,282281160255261575416230772770),(1286,139103523496130),(1287,125358755561629),(1291,1116996623853338776),(1293,8486321976872633163830),(1294,6715263404610951700495),(1296,1080992563093913679),(1297,981897978129031258),(1298,138553096478876),(1299,103365838463119),(1300,119858848432218),(1301,1062978720112394410),(1302,13577348635934797389872),(1304,1878060425422848042),(1305,2810159),(1306,1558304301049831450),(1308,16979959953),(1318,16711647385),(1319,91282533493058971835424782),(1320,819754100107386934),(1321,10268844167),(1324,13356005721448725102639),(1330,16175112368),(1333,12282208403),(1337,1117005966950203505),(1338,7600716163088030679153),(1339,11745280145),(1341,1711436585998639133),(1343,9150639029324163661929),(1347,136351522848888),(1350,8043708236831480209423),(1351,13355924648408021327914),(1358,1135020365459718257),(1359,15235186860),(1360,125356406571175),(1366,1396179110161997846),(1368,4722776353871411855374),(1370,12617900177),(1371,12617883793),(1374,11745312913),(1375,1914089222441812010),(1376,8523413693231168536719),(1377,10537279627),(1391,8633864439453518479495),(1392,13892821131),(1393,11678351531),(1394,131953744543791),(1395,14698029195),(1397,981870491076804751),(1398,14698340499),(1404,11142342386105488384014),(1408,131953073455161)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2261098 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cc1ab8a330399 0x3f418d850b056a 0x1f7c0268859036e 0x71c011836706d6) (w 0x3440be835f022a 0x67c04d800101ee 0x9540b3835f04be 0x3dc48b80f701a2)) (q (w 0x1cd2000c09b038e 0xd7a0cfc16902ce 0x68607b80d1091a 0x144c05e839b1461) (w 0x261404281cd13fa 0x68447f821d00e6 0xd9c1b587df11d6 0x67c0e581150046))) (q (q (w 0x4ec14981e106be 0x95414782270002 0x8b406880f70e6a 0x3dc1af80010276) (w 0xce4053400181a2 0xd9c02680df0576 0x1abc273820502e6 0x12544e086a5000e)) (q (w 0xa7c34185f90932 0x71c01182a5001e 0x19bc29340a78002 0x37c0b982bb0466) (w 0xde205ec023009a 0x260431381e90cba 0x1bf437787d906d6 0x16ec30e40d18e36)))) (q (q (q (w 0x149c19c85650706 0x2f411986c70d96 0x37c10280d102e6 0x125400384910932) (w 0x2f6011804d0002 0xe0c30b81190f91 0x1a14344868f0576 0x1c24c80bd0d1a)) (q (w 0x8c0268001092a 0xfe44c740bd814e 0x40e3802307de 0x23d4455886081a3) (w 0x29c0688001017a 0x7dc37c40bd86ce 0x9ac08c806281a3 0xa3c267838304e2))) (q (q (w 0x55c4b482430ab6 0x3440a98205033e 0x2f41b3804d036e 0x12642488495000e) (w 0x2f605380010046 0x17bc08c827901cd 0xa5430785f70706 0x180c4a685ff0672)) (q (w 0x30c0118005009a 0x1f5a061c0bd014e 0x2f430180c30b22 0x81402140a7814e) (w 0x29c0d780010466 0x49429740bd8ede 0xd3410840c386be 0x125424c844b15c6))))) (q (q (q (q (w 0x50c02689850186 0x145405e80d701be 0x59400081c70046 0xd7c0fc812502d2) (w 0x29c0d7819d1046 0x1e42858136817b 0xc2405e81cf00e6 0x5a441181e103f2)) (q (w 0x182205ec0a706be 0x124400040c38976 0x49205ec0bd01a3 0x21e2073c3fd044a) (w 0x1e4427481cd032e 0x44c55685250a4e 0x3f403c885f0602 0x18c4571834d026e))) (q (q (w 0x125442380071302 0x39c0e381e10932 0x12dc38786c10002 0xc240ce81af049a) (w 0x5940b48823014e 0x5cc0f7814f02da 0x3de49380a7035e 0x24a207ec4410b35)) (q (w 0x3f607e840b0046 0x407381c701ee 0x2f40d7817303de 0x3f207bc0d1014e) (w 0x7bc00080e7038e 0x29c05e81af02e6 0x1ab429a40fd81a2 0x18bc05785a504f2)))) (q (q (q (w 0x81424c83031302 0x6bc0b4800101ce 0x1c2c35e872f033a 0x5bc0a783f1014e) (w 0x7bc24a800702e2 0x249c18481af02e6 0x3f422180a70002 0x2f605e80d101ee)) (q (w 0x3de000849106bd 0x77a05ec0a7017a 0x2f4068835f1166 0x1832053c0a70002) (w 0xda402640bd8186 0x14d42b283790672 0x2bc24a8007107a 0x8c4c9899504e2))) (q (q (w 0x39c40b8303035e 0x77c05380d10002 0x2be07b895501a2 0x230c061c167025d) (w 0x39c06180af0852 0x34407b80a70002 0xfea000c0a706de 0x98c17382eb10b6)) (q (w 0x32402640a78002 0x2ab406b80df027e 0x29c1bd85670a52 0xe341c880710232) (w 0x654011828f0486 0x3e44d580bd025a 0x1c248843103da 0x7cc2498445091e)))))) (q (q (q (q (q (w 0x1c600082630522 0x29e1b389690099 0x4057c7a704c5 0x28a410a81b2817b) (w 0xdac026849301be 0xbe4061c98306ce 0xa3c247825d000e 0x1c40118a4d017a)) (q (w 0x34c10f817880e3 0x413181f30516 0x13205ec0710502 0x28a41b38243021e) (w 0x180c10284930fd2 0x123c4e480070eda 0xa1400082630046 0x11f405e80710502))) (q (q (w 0x98c1d681788193 0x1c414082850002 0x8c4c180bd0192 0x1c60388281050a) (w 0x1c41af81f30401 0xdbc05ec00104c6 0x7cc0f881dc8193 0x754038800104c6)) (q (w 0x413181f3012e 0x8640a040d180e2 0x26641b3836b01a2 0x5f40cf873504aa) (w 0x98c01181f303da 0x32405e80710002 0x34e0ed826281a3 0x12e433040e78002)))) (q (q (q (w 0x32c06680a11062 0xd54180803f0082 0x2f443081050202 0x1c40cf818702fa) (w 0x156414b84e9028e 0x54c0b682310a4e 0x98c043813b00c6 0x37c0ec80710002)) (q (w 0x10740738367009a 0xa4c12182550356 0x98c01187d702a6 0x32405e80710002) (w 0xb7c05e403f81a2 0x8c068803f140e 0x122a01fc00104c6 0x2f414982910372))) (q (q (w 0x98c0f98a65007e 0x6e412a40418002 0x1c402082910526 0x278c2624041807e) (w 0xdbc011827f0286 0x11cc40e4063817a 0x74c14780630932 0x7b412a803f0b26)) (q (w 0x7cc05e8367033e 0x1c400082630082 0x1a145288a1c8003 0xac41c9403f8046) (w 0x24ec147404180da 0x1b653f871c80c7 0x9f200dc01b0c81 0x418882050392))))) (q (q (q (q (w 0xe1403c85f480e3 0x21ec2dc805a8143 0x2f60cc845502de 0x1f42ef85d50bca) (w 0x1cc0f0807900f6 0x59401f81f50356 0x1cc05e407b8002 0x1dc36786c90d36)) (q (w 0x1ec00085d900ea 0xfc0fa81ab03c2 0x1c203ac49502ca 0x5040a1811101ae) (w 0x1d4003807180e6 0x1a01fc165007e 0xe94003407588c2 0x1f622683aa80f7))) (q (q (w 0x1a05ec0010909 0x425340c9868a 0x33600084a48197 0xea2068c44d0935) (w 0x440740e7889a 0x3e6000858481ef 0xb4a07ec0010b0d 0x42c4410f8002)) (q (w 0x45600084b48227 0x1632092c0010a11 0x42cf412d8002 0x4de00085a8825f) (w 0x274209dc001089d 0x42db4153889a 0x5e600085c682af 0x10020bec0011561)))) (q (q (q (w 0x422a41878002 0x6760008792832b 0x170a0cfc0010c8d 0x42ae41a18002) (w 0xe22680028357 0x25ea035c44d00d5 0x113403241af8002 0x6de000841280cb)) (q (w 0x1a0e2c0010ca1 0x113422541cb8686 0xce019800683ab 0x15d20eec00104c9) (w 0x408541df889a 0x79e00083108217 0x1a0f7c00109ed 0x40d841f78472))) (q (q (w 0x2e600080b88363 0x16a100c44d0415 0x41fa405b8002 0x422682088417) (w 0xde01b80068413 0x6f2090c0010241 0x412c41bd8002 0x1e19180068433)) (q (w 0xdda10ec44d050d 0x423f421f8002 0x8960c781e68003 0x9b208bc117025d) (w 0x61e08c8279030e 0x2404581a31319 0x89e10280f88347 0x8b609b839d157d))))))) (q (q (q (q (q (q (w 0x6ec2078835034d 0x8e6102805a8377 0x8f62be89350b89 0x142a125c6970d32) (w 0x46408541398272 0x2ec506869884a3 0x185c341868d0d2e 0x944344425386ce)) (q (w 0xe24129804d0c2e 0x1a34341894c84ab 0x4bc2ac89690d12 0x42a12bc253009a) (w 0x21841c3868911f6 0x1a0c346825701ae 0x1a5a129c253009a 0x95434c8253047a))) (q (q (w 0x1a0c34689ec847b 0x25a42aa812484a7 0xe441c1824a84af 0x8f611e86830d1a) (w 0x92e1c882550235 0x95634686831185 0x2ce149810d0165 0x264c13880350199)) (q (w 0x2cc0fc8a510d26 0xdbc08786970b6a 0x13e43428255061a 0x3fc40b814b0082) (w 0x1a0c34686810d16 0xd604d824b0d32 0x199408c804305e5 0x8f434481f903e2)))) (q (q (q (w 0x58430b824b070e 0x10411e80331112 0xd41258387061a 0xd41258392806b) (w 0x9e42e280b08167 0x2cc12586990d2e 0x1a3401a88610c2e 0x10c34840358d06)) (q (w 0x8f434281170167 0x44409386890272 0x1a340a1814113c2 0xd42e981470bee) (w 0x23741ab410d8c2e 0x84434280d706aa 0x24024808d0116 0x2ca024c6370d16))) (q (q (w 0x10c11a408b946a 0x4fc088808b0ed6 0x1594267804913c2 0x13409781150ab2) (w 0xe1c11e83690d12 0x1a0c34688c30602 0x51c2fb824b0d32 0x43430b80350ba6)) (q (w 0x1a3434189ed006b 0xd44ce88808093 0x1a0c34683830092 0x64c348408b806a) (w 0x1464010804309f6 0x71408a84ff07d2 0x1a4c27984f5051a 0x7c40fc81490cca))))) (q (q (q (q (w 0x4ac31b868b0136 0x1a5c0f0823d0426 0x22c4cc82430732 0x10c56f4021806a) (w 0xb44fd86390286 0x22c01a823d0d06 0xb8402181308167 0x1bc4c080b30106)) (q (w 0x1a3413f83990042 0x22c02480350d06 0x860458823047a 0x22f418b813d06f5) (w 0xcd419d80d701ba 0x1a2c02982bb03de 0x15642a685f70c6e 0xd6347812f0aca))) (q (q (w 0xd40ba863f0d25 0x18417f88eb0d0a 0x1a640218691009a 0xb541c586890722) (w 0xe0c1c7823d06e2 0x1a3434189ed141e 0x81c08e8178806b 0x33c26e851b097a)) (q (w 0x414080846f0076 0x8434086370226 0x201dc10f09c6 0x152c349824f0872) (w 0x90c149899903c2 0x4ac34086370076 0x43c2da85a70b16 0x138406781008077)))) (q (q (q (w 0x9dc147815f0486 0xcec01d827104e6 0x95c45d8355066a 0x4ac01086370d16) (w 0x4bc2ac810f09c6 0x4fc41789768077 0x17dc34b803b01ae 0xe4434c403b809a)) (q (w 0xee01a85d30076 0x283c01d838b0d11 0x10a01dc6830d1a 0x286c0264049847a) (w 0xe443498a0f0c7e 0x153418b832d1302 0x12434882eb025e 0x174c341868d0d12))) (q (q (w 0xe2c01d8685006a 0x12456f897680c3 0x19940a1814107fe 0x174c030807300f2) (w 0x94c01d8685006a 0xd6341868d0706 0x6c201dc38b0065 0x46437b40498742)) (q (w 0x1dc46440618c5e 0x22e04f875080ef 0x95a04fc2e30155 0x217c015810b1232) (w 0x37c10a40ab871a 0x9c406188808167 0x189408c820502f2 0x92c1c881690c06)))))) (q (q (q (q (q (w 0x3e2061ca390046 0x1eec06b8223049a 0x92c059802a819f 0x81406740b38046) (w 0x186c2fc80b3071a 0x92c1c880c30156 0x37c11340ab8046 0x1bdc01580c3849a)) (q (w 0x1a942ff859110be 0x8c12580ab0dda 0x17fa055c38d0712 0x33e2ee8621028e) (w 0x17842eb885f0165 0xe24067838d028e 0xe4410b40b38722 0x37c12b40b38166))) (q (q (w 0x8c12580b30056 0xe441c480ab019e 0x17bc128802a8167 0x2ac06780b3000a) (w 0xae2055c3890722 0x2ab2059c2af0772 0x166409240dd81be 0x41619685d68203)) (q (w 0x1d2086c4190459 0xef41db8169041e 0x47601183f88227 0x4c60d589351559) (w 0x1d9c0a1811101ae 0x14a408d868d012e 0x15fa09ec023022a 0x4740cc807103ba)))) (q (q (q (w 0x46c380813d04c6 0x1a340b381690922 0x24240cf413d8046 0x454294807113b2) (w 0x4742bf807182e6 0x1a340b48167038e 0x2124301414b8046 0x14a4098415f8486)) (q (w 0x4443468131822a 0x25c0a180d70ece 0x52e011814b04c6 0x44c1a383611321) (w 0x25c29580b10286 0x21ba089c14b0046 0xd9c3868a2d09d6 0x162c09e86630832))) (q (q (w 0x52c0218701021e 0x15fc01188ab0e0a 0x5a40b38113023a 0x21bc12181b682c3) (w 0x4f43318419145a 0x10c380810f0b16 0x15fc45587050296 0x5a40b38113023a)) (q (w 0x275c3b6815e827b 0x5cc0b08645027a 0x44c131811d0afe 0x59c0b481150a52) (w 0x1912089c0230d1a 0x984118836701be 0x1a340b381690486 0x67a08ec6030046))))) (q (q (q (q (w 0x275c43787e70626 0x1a34092857902e6 0x8c08986cb04c6 0xf241b486dc827b) (w 0x4f408e876d07c2 0x45409285290af2 0x1a340b981130d96 0x1c1208ec02304c6)) (q (w 0x1bf208ec11d1156 0xedc1dc811d1252 0x13ac278411d8046 0x1394382832d0776) (w 0x1b2c011816702d2 0x4f61b3811d0226 0x4f408983b70165 0xeec1ca83568167))) (q (q (w 0x4744558705065a 0x15fc15d81250aaa 0x5a40b386450166 0x2ce089813d0d96) (w 0x1d2089c2051035 0x283a08ec0430ade 0x2844d4413d8166 0xaca050c195022a)) (q (w 0x2cc3c1414b8166 0x586059885e82bf 0x230a0b3c0b311dd 0x2cc00b41698166) (w 0x5e60598590802f 0x27220c9c0b30fbd 0x2cc1c1419f8166 0x81e05989ec836f)))) (q (q (q (w 0x4ca10ac0b30b25 0x2cc42c41338166 0x36059800c842f 0x142a113c0b30915) (w 0x2cc26b422d8166 0x92e0598aa0846b 0x4a127c0b30ced 0x2cc17640138166)) (q (w 0x956059881684a7 0x283212bc0b31299 0x2cc43042598166 0x4e6059813884b7) (w 0x112059c0b310cd 0x4440de404581be 0x208c0cf425d84e2 0x7841388000833f))) (q (q (w 0x61218293051e 0x6c212fc07d0e71 0xa7414c82630332 0x21043f8837e8363) (w 0x6c40f983fd025a 0xa6c14e88328363 0x6c402186b084c3 0x40608082608363)) (q (w 0x40402141b18362 0x22fc08d86c084c3 0x98435881371072 0x1ad414e82990202) (w 0x8c34041018362 0x4cc3a341018202 0x6c60dc82148267 0x8c12b838b0435)))))))) (q (q (q (q (q (q (q (w 0xf8405e421583e6 0x99608086aa84c3 0x1b8c07e82570e4d 0x27dc30480190f86) (w 0x2c45768693040a 0x9ae00c815e84cf 0x159451a80430e39 0xda43718251025e)) (q (w 0x99c08886f30da2 0x9be3db811f0c56 0x42c0d08043134d 0x9e413381110de6) (w 0xda4371427384c6 0x14ac0af872904e6 0x47c315801904de 0x1564053411f8f6e))) (q (q (w 0x1c9c138883d0a6a 0x241c121824d051e 0x2492053c6930232 0x9be46389cf0666) (w 0x18ac2d281790e51 0x276412687271206 0x2c131826f0a0e 0x81408f86090032)) (q (w 0x204408a84cf0a52 0x99c3798693025a 0x444112898c84df 0x9bc3d58097066e) (w 0x2e011800b0d26 0x8ea01bc043006d 0x8cc1e58191032e 0x141c124824503ba)))) (q (q (q (w 0x51413185b100e6 0x2d40fe80c50f56 0xad438a811f0c12 0x454294869306c6) (w 0x231c01b81370e82 0x1c9a062c00b0192 0x474231820b06ce 0x1a4c08f8609018a)) (q (w 0x2c06488c7006e 0x1ca40c3871c8017 0x254053811b0086 0x159408a84cf0b6a) (w 0x1b8c087862b025e 0x8c13386f30016 0x2e3fd811f0c12 0x21ec17784fd0091))) (q (q (w 0x10c0f1871d0982 0x5cc0b8816f039a 0x8bc11881ff084a 0x1a4c3818657155a) (w 0x40408a85290a32 0x9340db8726806f 0x5041318073006e 0x6423485e70a56)) (q (w 0x1a4c13386f30c12 0x2c06b80bf01de 0x87c1314037823e 0x464262852b00e6) (w 0x1c0c00880370c56 0x2c077869301ae 0x2e08082670de6 0x11415a88b901a9))))) (q (q (q (q (w 0x1c9c126851d017a 0x2c3048019036e 0x454294810f0b4e 0x240c371812f0ab2) (w 0xe845474037823e 0x9943da819b09fa 0xcd4021871d064e 0xd5c1aa81ef056e)) (q (w 0x1b44381865712d2 0x4dc41c812f0ab2 0x1262f381010de6 0xde01b8a6b0d25) (w 0x934019838d00d5 0x641b381610e4e 0x99c005811f0c12 0x122035c0230d26))) (q (q (w 0x1cc10f8263010e 0x1ac3718095098a 0x47c38180b50022 0xdc31581190016) (w 0x8c34982670de6 0x5cc022400b8202 0xde08084c28023 0xeca024c1010979)) (q (w 0x40443d406b8202 0x29e080883e812b 0x86205ec1010241 0x40410f40bf8202) (w 0x326011875e818b 0x86a077c02301f5 0x9e40d040fb8046 0x40629e86170d32)))) (q (q (q (w 0x71c0f889c70f99 0xa402f885b0dae 0x9dc0c480ca8053 0x1b5412685fa80bf) (w 0x4760fc80268197 0x702013c1f3004d 0x106405c411f90aa 0x190403a847b0a1a)) (q (w 0x75c0b2808f041e 0xf740d3856b0c92 0x10c05887791382 0xa8c0ae818f0236) (w 0x8ca05cc159053e 0x494088876f104e 0x5b4102818f03ce 0x56414f83dd03ae))) (q (q (w 0x57411489c102ba 0x1a0a090c159053e 0x56409081458046 0x62602181a88243) (w 0x57409080b901ea 0xb7205cc159053e 0x3d649e815301ae 0xc3c1318ab70035)) (q (w 0x1cc0ee81448037 0x3d4341408f811e 0x6e4324801b03ba 0x19040d481a50932) (w 0x63c0978559011e 0x2e429d826302b2 0x111c35b401b8312 0x12642b5881d021a)))))) (q (q (q (q (q (w 0x124c3bc80b10376 0x56405c853b031e 0x74c47981a0811f 0x19242a384c50232) (w 0x23e0c7801b011e 0x9a40a08271144d 0x63c0f382050222 0x10740d380430173)) (q (w 0x18e408a84cf011e 0x147200dc01b0046 0x1a4a047c60901aa 0x6400d40d5840a) (w 0x4360fc80fa81eb 0x114c02483b50981 0x5441028191032e 0x6440cb89db0243))) (q (q (w 0x7340e7817102de 0x84c01985190b32 0x7d400b8115024a 0xd9c12c80fb03c2) (w 0x1cc0448019016a 0x15aa0a2c4c50252 0x1f0c05882390932 0x1220a9c1110042)) (q (w 0x4c40cb80db01b2 0x13cc475803b03ce 0x4f40a4814d0542 0x54c0a2812b1206) (w 0x1401180210222 0xca01dc2d10136 0x265c0b540498112 0x90c2a38999027a)))) (q (q (q (w 0x81409880f90232 0xb4406b89bf0092 0xd9c2b4404981e2 0x2c410280f9049a) (w 0x50406b80f10092 0x8c010803b027e 0x1d0a01dc2d1000a 0x2b9c441825900aa)) (q (w 0xee01d80151586 0x35c09881390065 0x44402b81270286 0x7a024c0230042) (w 0x7e0248141011a 0x46418e82570bb9 0x7c102813101f2 0x140118021028e))) (q (q (w 0x4fc06b80150076 0xd9c31740578092 0x8410280f9049a 0x5cc0b1409b8046) (w 0x4f404d40f9890e 0x540028057003e 0x7e024813f01ae 0x93c0c987471409)) (q (w 0x18aa024c36506ce 0x178a02bc5e7028e 0x1d1c2f5831d051a 0x26e0b0830706ce) (w 0x1d1c31780590c4d 0x51c0b0830706ce 0x8402480570136 0x26e01d80050046))))) (q (q (q (q (w 0x20c07d89c30ef5 0xcc0ea8098824f 0x71c04d80b3098a 0x186a00fc01f0076) (w 0x7c04cc5d7028e 0x1b0a00fc03b000a 0x18a01dc0ab0afa 0xec0e580750236)) (q (w 0xaac1b38223049a 0x8c01082a50546 0xee48180c9000a 0x18c200fc01f027a) (w 0x122031c5ed028e 0x17aa024c30f09ce 0x88a04dc62f028e 0xec04c40ab8556))) (q (q (w 0x7c404381da8077 0x5400c800f0036 0x98c002803b0133 0x4d40c6403b803e) (w 0x2cc02b8033019e 0x26c12c802700c6 0x8c010813d06ce 0xec0b087d1000a)) (q (w 0x18a2010c01f04c6 0x76a013c5e5028e 0x4f412c87fd0372 0x13c455a81f1010e) (w 0x7c131803b0042 0xa240e180fa803f 0x13c455a822103e2 0x6343154021827a)))) (q (q (q (w 0xda400f403b8c62 0x18e1ad8234803f 0x150204dc1bd0e45 0x9c40d540b38016) (w 0x27c43a40cf8222 0x5b44a281c4813f 0x26ac3ea85108257 0x8c0f68030826b)) (q (w 0x2a7c1258ac08063 0x204406a82008273 0x53c0e840d5825a 0x674385414582a2) (w 0x5262b68654828f 0x53631382070c09 0x54636781870c39 0x1bda0a9c35d0e41))) (q (q (w 0x56622986f908ca 0x59a0b5c207046d 0x59e15282a9053e 0x1ea43e2877302a1) (w 0x626011825e82a3 0x26540c6c41d0afd 0x1b5406582608323 0xdc2065c6d10d9a)) (q (w 0x12412b83891282 0x7cc07d419384aa 0x1b1c0a886d68337 0x81c011811c82a3) (w 0x4f40b5411d836e 0xc6428f419d836e 0x1260248149045a 0x38e07182cd1055))))))) (q (q (q (q (q (q (w 0x26ca0d2c19703cd 0x1d9c04b852b023e 0x4fc091828e823f 0x8e4027811104e2) (w 0x133c294804f840a 0x35c0984123822a 0x33c09f41a98286 0x8cc12180d7051e)) (q (w 0x293a067c20513b2 0x47a07cc07301f2 0xe63b3803900ba 0x50c06b8b010461) (w 0x176131848700e6 0x8c1648007139d 0x50412e8290800f 0x16540ca807303c2))) (q (q (w 0x6560cc81150a32 0x94a04ec09d0369 0x7020dac3ef1202 0x1a0dcc52b0346) (w 0x160c0e04007866e 0x67a081c52b0206 0x67e04b81f305ee 0x14ec0ddc173019d)) (q (w 0x7cc11382928383 0x7544e241c38062 0x4fc06389b68397 0x14a40e581c101e2) (w 0x59457140f1822a 0x21c4bc406380c6 0x3c6078826282cb 0x14a401187f5019d)))) (q (q (q (w 0x2b040a141d1822a 0x15cc0bb857c83a7 0x17142298277073e 0x166410283bf08ca) (w 0x20ac0ac4177824a 0x197c1ee4159840a 0x94a0eacac113fa 0x19e1f7890100ce)) (q (w 0xa420ebc02307d5 0x7cc0eb88230362 0x7764d585f283b7 0x18aa0f1c9ab0afd) (w 0x7be39481ed830e 0x98c0fcc1730329 0x1d94575876283fb 0x17fc12680dc8403))) (q (q (w 0x4ec2ff40dd8dee 0x61c2ee420b8bde 0x98a107c5ed0b9e 0x63c0cc821383ae) (w 0xfbc0fb81b4831f 0x1e9c0f141898312 0x13c2d180ce836b 0x78e08a84cf0a52)) (q (w 0x8c01c821984c6 0x9ac100421b8236 0x14440d68a868403 0x8640da87a703ba) (w 0xe44100810701aa 0x8c09285791356 0x1c4a0d6c3890436 0xf40d941b5946a))))) (q (q (q (q (w 0x1a9434e86b305d6 0xce4029403d8552 0x41c06a80cb041a 0xe240d6803d04b2) (w 0x169c09785650ab2 0x8c0928579021e 0xcbc24340538436 0x6b608a8519032a)) (q (w 0x6d20d9c51d0c0d 0x46a0dac6ef03d2 0x41a029c49100a6 0x2ac3598205048e) (w 0xe240bc86af0d4a 0x124409285990236 0x1732029c05308fa 0xaec047832d0a3a))) (q (q (w 0x2ae53d871a811f 0x14a42da81bb0e32 0xec1318115021e 0x8c164813d0372) (w 0x1f44162814a83bb 0x1c6a0a5c0230372 0x744038871904f6 0x166413181dd020e)) (q (w 0x8b2038c14b024a 0x1c402140898112 0x82038c0530932 0x4ec37b414b82fe) (w 0x164055417f8e5e 0x1409e803b02fe 0x68c28080b306d2 0x133c09785650046)))) (q (q (q (w 0x2ae08785b5022a 0x220c0408055013d 0x15647e80ed0012 0x5cc42185c50e35) (w 0x1540418271019e 0x98c07888fd01da 0x45429480230156 0xcb40ef820880ab)) (q (w 0x41c0b28205057e 0x1c6a04fc1250b32 0x2ae38c879f0226 0x27cc0c2809f0165) (w 0xbf4515409f8046 0x27c44480b90866 0x133c01180310346 0x6ec1314031822a))) (q (q (w 0x41c0558031013f 0x166408a852900aa 0x12640388043024a 0x148c219403180a6) (w 0xa84155801b082a 0xa9400780150032 0xc6029803100ab 0x181a038c11f0431)) (q (w 0x654390871d00b2 0x1c4058405982e6 0x1d24262407188ba 0x81c02080f90282) (w 0xe413181150a32 0x10409340ed8046 0x134404e875081e3 0x178c13884190332)))))) (q (q (q (q (q (w 0x1c64389871b02c6 0x16404187150c9e 0x2b8444482ff11d6 0x78c07680f1027a) (w 0x4dc038803904c6 0x16d42c581150a32 0x8c0968841021e 0x2760b981ac80e3)) (q (w 0x11cc0a5850114e9 0x78c102826300ca 0x4942cc80b10f86 0x7c4131406580e2) (w 0x3ec047805901db 0x19408380cb0716 0x43c2d3812f0ab2 0x1cca02cc25500e2))) (q (q (w 0x1c6c05880a50716 0x16438a87190e26 0x424056812880b3 0x21c10381f101ca) (w 0x19653b84f1157a 0x1c84391827b0de1 0x2941ce8158814b 0x414640a5820e)) (q (w 0x162c54e80018832 0x18aa056c10f0b6a 0x1ca42a08187005a 0x29ca005c00b0de6) (w 0x19403f800b015a 0x133c097856513e6 0x19608785b5022a 0x65403683c90d9d)))) (q (q (q (w 0x15e4032826302e6 0xda40838059024a 0x644131406580e2 0x1c6c0c383970c4e) (w 0x1c5437786cd0e26 0x133c097856500ca 0x210408785b5022a 0x19602c8071025a)) (q (w 0xec0bf824d0005 0x4bc2b28005027a 0x43c2da8115099e 0x41c05280aa8007) (w 0x16409285990006 0x1c4019400380ca 0x2ad2001c00300b2 0x23c01184f1142e))) (q (q (w 0x43c2d380710196 0x1564001810700ca 0xaec0d981fd025e 0x41c065812f0ab2) (w 0x169c03880650006 0x5d438d4003821e 0xc38a86ef0e26 0x1c402c80650196)) (q (w 0x1aca001c10f0b4e 0x1afc35786c30002 0x162c2da80030d6e 0x60298031021e) (w 0x37c08880790189 0xc6083802f04c6 0x1660db80870989 0x96c18583070829))))) (q (q (q (q (w 0x39c08a84cf0172 0x10c08a8529013e 0x4ec0db862680cb 0x454267812f0aca) (w 0x95c377810f0b6a 0x15402180650e36 0x14a428c805c80ab 0x1760118039022a)) (q (w 0x1c4c38d81870c4d 0x98c02e81730fea 0x8c0db80390082 0x454267812f0aca) (w 0x95c02a810f0b6a 0x29dc01089e28073 0x2f2010c02300b2 0x41c08c81f501be))) (q (q (w 0x181c31485110de2 0x65401981f70dfe 0x84131817303c6 0x6dc51288ff06de) (w 0x10601c825700aa 0x1c8c31485a50de1 0x17620c81ae80b3 0x1641238a9d0c42)) (q (w 0x81408380d5036e 0x454267802306ce 0x4942cc810f0b6a 0x15412b80390082) (w 0x50447880ee80cb 0x244196800a80db 0x544510820f00da 0xcc04e8263036e)))) (q (q (q (w 0x1594020836f00ca 0x16d408a84cf025e 0x95c02a812d021e 0xe640c640418072) (w 0x61c1cb862704c6 0x1bbc36687130e36 0x95c01c80410e2a 0x454267812f0aca)) (q (w 0x4b4420810f0b6a 0x41434e403980aa 0x98c4de80990083 0x1adc35786b303f2) (w 0x14c00080550072 0x109c3b0817a8003 0x1c84008860680a7 0x14a40fc81350023))) (q (q (w 0x1f5405b8263022a 0x1b341c881b480cb 0x41c097856500ca 0x14c12c83890182) (w 0x7f435940538002 0x1abc00d849103ae 0x14c00780150032 0x7cc2cd40538002)) (q (w 0x1c60c1816080cb 0x98c0b980cf0085 0x23e03281150a52 0x1c408380ab0085) (w 0x23c09285990932 0x122038c0530002 0x63c0a940498326 0x7240a180d70462))))))))) (q (q (q (q (q (q (q (w 0x7840508a4f00e6 0xe2c13180fb021a 0x14a428c8255042a 0x23e0118049022a) (w 0x17c174833500d5 0x4640ab85bb035e 0x65439186290de2 0xda408383c907c6)) (q (w 0x544131898902e6 0x4b421a820703b6 0x454267812f0aca 0x4942bc810f0b6a) (w 0x86204ec08f0092 0x124019813d0336 0x654008409f811e 0x4608a852902e6))) (q (q (w 0x41c00881db04c5 0xc2008c09d013e 0x1f4c09e85e3016e 0x53431380ff023a) (w 0x1c4c38d86ef030e 0x23c00886fb0d9a 0x43c2b284cf0b6a 0x1c4024812f022a)) (q (w 0x1aca008c0530002 0x14a40e081f90086 0x6c0eb811504c6 0x3c00a80190d5e) (w 0x4600080110037 0xb2a009c01304b5 0x4bc0e881110aca 0xd9c0838013005e)))) (q (q (q (w 0xf04021826306de 0x902009c06504ae 0x7fc28280cd066a 0x1641d182790b76) (w 0x19b439186290de2 0x5440da81f903c6 0x41c26785b50af2 0x494096856504c6)) (q (w 0x76c1b38115021e 0x6dc0248257025e 0x4e14a847d0026 0x600080110036) (w 0x5fc12880bb0df1 0x6aa008c2070076 0x20c06e8271014e 0x5c41cf85710022))) (q (q (w 0x16640678159029e 0x159429484cf0b6a 0x4bc08a810f024a 0x12440818263020e) (w 0xefc24c80890266 0xb0a008c04307fa 0xf9c45e401b82ba 0xad407b81c502fa)) (q (w 0xd8c38786f90dae 0x6c05980c7004a 0x4fc47e80730222 0x35c06d80d90286) (w 0xec0bf824d155a 0x814067814f027a 0x441b481cb000a 0x14a409785650922))))) (q (q (q (q (w 0x16d42d38115099e 0x960218499021e 0xc63bc80e903a5 0x74a004c00913f9) (w 0x29a01dc00913d6 0x5dc0858569003a 0x55410e80310076 0xefc1fe839f0ae2)) (q (w 0x14a4067816d0012 0x41c0ac839b022a 0x2602181250b32 0x75200ec0b900c5) (w 0x564067839b02da 0x14a42cc8025020e 0x12640088115024a 0x602008c4910086))) (q (q (w 0x2441314025838e 0xee0f982628063 0x98a029c08704c5 0x71c0fd4063812e) (w 0x1c63c2826280cb 0x2702041c4c904c5 0x26f41314087838e 0x2464f98262811f)) (q (w 0x84204bc1d904c5 0x1074131409d838e 0x28655a8262813f 0x98a006c00d04c5) (w 0xb413140a58ece 0xbe0e3802e805b 0x98a053c23f04c5 0x1f4413140298052)))) (q (q (q (w 0x26604c82628157 0x98a056c19f04c5 0x70c13140b7823e 0x2ee08182628173) (w 0x98a005c00b04c5 0x5407a40218042 0x7c01540bd801e 0x3b402980d28057)) (q (w 0x3b405088230362 0x6c037801680a7 0x14c04f81a7014e 0x4e4006401782ce) (w 0x214a006c399013e 0x22a00dc4d104ee 0x4440d2406f8146 0x35c070813f006e))) (q (q (w 0xfe01f87508117 0x27e1cd882b00f5 0x1ee1cd815900f5 0x9540a9857d0e41) (w 0x13c39186b304ae 0x45429484cf0143 0xe2424c80b1016e 0x82c30740a388ba)) (q (w 0x2b941218aad01be 0x4402681b706de 0x43c2da80230266 0x133c294812f0aca) (w 0x124405d8089022a 0x1fcc05180010086 0xdc19e83548177 0x65c1cf85710116)))))) (q (q (q (q (q (w 0x73c0e6817102b2 0x7841168073028a 0x19c2cd80ad009a 0x124405d84e70266) (w 0x4942ac85190b32 0xff4021812f022a 0x41df830f0046 0x2a411b40378146)) (q (w 0x28c0af81790182 0x401b811b00fa 0x23c02786b28117 0x45429484cf0116) (w 0x344047c0370236 0x121a054c0a3006e 0x2fc210819700ee 0x12c0d781a106f6))) (q (q (w 0x16413c81190406 0x43c2da812d0c52 0x133c28c812f0aca 0x1bfc39186f1022a) (w 0x12e38e85e50ca6 0x11602282b50255 0x81c30381530366 0xc3c390804b00ef)) (q (w 0x4bc2ac808f0112 0x1c02681150a52 0xdc01180a30152 0xa405b40bb8002) (w 0x9d404a4029814a 0x16c0b8816f012b 0xbbc0148195037a 0xd2437c863106f6)))) (q (q (q (w 0x4bc2b2808f0e1e 0xa610380370146 0x1bca052c0ab02d1 0x26240a7801b03da) (w 0x81c01480a5032a 0x16d42c5808f077e 0x133c0978565021e 0x2a40968841022a)) (q (w 0x2ec00080370146 0x2dc1ff806c8053 0xa411b406380c6 0x401b80a9000e) (w 0x8ac0e740298146 0xad403981c506ae 0x8b44c481e107be 0x166c055c0f30292))) (q (q (w 0x23c014819d015a 0x133c28c812f0ab2 0x2a4003804d022a 0x401b80230146) (w 0x1d440f580b28053 0x83c0398093011a 0xdbc025806300da 0x133c0148067036e)) (q (w 0x4542da85650a32 0x2a4003810f025e 0x22401b80a3061e 0x1e3f9808f0002) (w 0xa014c0c30c0d 0x2da001c0490072 0x14a422e80b10142 0xdc0458115099e))))) (q (q (q (q (w 0x14419885488093 0xdec13683350842 0x9e408c85bb035e 0x1bfc39186f10c52) (w 0x1794390871d00ee 0x156408785b5061e 0x133c294812f0aca 0xbbc04a404b822a)) (q (w 0x18c41bd805b0136 0x159438786f90692 0x1bc0524051825e 0x43c2da8207041e) (w 0x133c28c812f0aca 0x224024804b022a 0xac01b808b0006 0x7c0248237000e))) (q (q (w 0x2aa024c007006e 0x64c056859b02d6 0x4bc2ac801f0092 0xac08a84cf0a32) (w 0xae00380370116 0x1822013c0270c0d 0x83c3a881eb00ae 0x1b40318073004e)) (q (w 0x6dc12b806706de 0x22c00180890056 0x159408785b5003e 0x4542678519025e) (w 0x1aba001c007006e 0x1acc03881f9010e 0xa94007829f0542 0xe01180370006)))) (q (q (q (w 0x240b68ac11121 0xda402680cf00f6 0x45429480030046 0x10c24881250b32) (w 0x25a003c4990002 0x93403040098076 0x27406b8131155a 0xc09e80050396)) (q (w 0x44456081a8800b 0x14026802f00f6 0x74067816d0012 0x133c2cc8499000e) (w 0xf0408a81250a52 0x400880430922 0x152002c0030046 0x288a003c01302f2))) (q (q (w 0x20c4fe80b3013e 0x19c24c8053014e 0x9a2008c023009a 0x2d423582790242) (w 0x57422986f90c42 0x204560839b013e 0x12440db806d010a 0x10c102836f0932)) (q (w 0x7e011804d000e 0x3840cb80e30bfd 0x44455681e701be 0x7c572802f0486) (w 0x134008817102de 0x33c0b6814f06ce 0x133c2cc836f003a 0x19c08a81250a52))))))) (q (q (q (q (q (q (w 0x1c1df80430932 0xff40018023000a 0x12440bb86c2800b 0xff435f80010086) (w 0x1e00286a90c76 0x15405c81c10085 0x6400a800f0922 0x1c00281150a52)) (q (w 0x1f8c0b680ce800f 0x45429480070086 0x1cc0624005800a 0x46249803c800f) (w 0x1403e89370001 0x14a4067816d002b 0x2be42ee401f822a 0x46a013c6f3151a))) (q (q (w 0x4d4014402b803e 0x964026804f0e42 0xac3ea81bf0236 0x1408a84cf0a52) (w 0x6fc00a40298046 0x33c027816d015e 0x14a401486b30236 0x560028115099e)) (q (w 0x5a014c01f0161 0xc03f4017805a 0xb600280530057 0x244005c32d0015) (w 0x133c08785b5041e 0x14c0978565022a 0xdc201bc12d02a2 0xb401b803b8066)))) (q (q (q (w 0x540018017144a 0xa4000801f000a 0xae002802a802f 0xb3c1d3802507b5) (w 0xda40158a5306da 0x5c00080030046 0x134022851c804b 0x454294812f0ab2)) (q (w 0x54c015c0330c0e 0x7c0118721004a 0x1400080290006 0x296454786f2804b) (w 0xe9c1ec80510736 0x5c40cc8a53059e 0x544512836902de 0x940ca816d040e))) (q (q (w 0x4b44208001002e 0x1401480150006 0x83c19681ee805b 0x81c0a8802d004e) (w 0x159408785b50006 0x4542678519025e 0x940148015025a 0x1b42013c017000a)) (q (w 0x162c36a86d70036 0x4b4420810f0b6a 0xe840ff837c8037 0x14b454780fd0836) (w 0x1cbc39486f90c1e 0xc543a8402d8332 0x134428e840703ca 0x1bcc37b85ff0832))))) (q (q (q (q (w 0x107c50540378332 0x27a401b852d151e 0x1340a3801b005a 0x16d42d3858b027a) (w 0x14640978559021e 0x4b44208115099e 0x5bc0a780230332 0xcc036401b832a)) (q (w 0x3ec0f0875100e6 0x5c01280270036 0x1464001801f0052 0x5400083bf022a) (w 0x5431f8216802f 0x6e00280170002 0xcd4174832b00d5 0x16ec0d7805f06f6))) (q (q (w 0x1c8c31485e50232 0x5b4004401f8de2 0x14a400e80cf009e 0x6fa004c115099e) (w 0x1a40e6402592b2 0x83c012819900f2 0xf041b4804d003e 0xc12a820702a2)) (q (w 0x159408785b5025a 0x4542678519025e 0x5400b84350046 0x5dc015401f800a) (w 0x194c390872302a6 0x7c00d80030dfe 0x1401180150002 0x94004803a804b)))) (q (q (q (w 0x5c31f801f0036 0x5400080050006 0x1d426d81be802f 0x3240b38009010e) (w 0xa8c14f80190d66 0x5400b82a5001e 0x601180050002 0x29c4fe400982f2)) (q (w 0x5612b8000801f 0x13c00e816d001d 0x45429484cf019e 0x14001807d06ce) (w 0xfc032400f8002 0x133c0db8058802f 0x40048205022a 0x1a00cc015000a))) (q (q (w 0x6dc314806d0232 0x37c37886ff0042 0x14004836f0c0e 0x400c8033009a) (w 0x62c01180150006 0x1400186cf0e3a 0xa4c07587fc800f 0x14643a881e10522)) (q (w 0x1cc0428115008e 0x48c1b7803300da 0xc0db8053144a 0x1c00a80010012) (w 0x83c018800a8033 0xdbc006806d02a2 0x159408785b5025a 0x2e08a84cf025e)))))) (q (q (q (w 0x9c414881e1002d 0x66401781110342 0xcc08a85190016 0x1c00c836f001e) (w 0xc0048039002a 0x4a003c001000a 0x400280070312 0x15940018010800f)) (q (w 0x260028007025e 0x1a92005c0410d6d 0x26409183970162 0x1adc00486c30016) (w 0x210435980030d3a 0xe0028007025a 0x56c35781f90425 0x1c05e86b30006))) (q (q (w 0x8f2000c0050002 0x402180038046 0x4001811a800b 0x1c02e8698800f) (w 0x1a4401a86170d26 0x8c002810f0b6a 0x40405640078002 0x2c434481190236)) (q (w 0x185c00380050006 0x1e0118001006a 0x46400381170d09 0x1a4400180b10d12) (w 0x401a8617000a 0x46 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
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
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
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
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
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
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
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
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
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
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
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
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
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
  have u48 := (R u112 Z2435 112)
  have u110 := (R (R u112 (R (R (R Z2485 u80 80) u104 104) u111 111) 112) u128 128)
  have u108 := (R (R u112 (R (R (R Z2486 u80 80) u104 104) u111 111) 112) u128 128)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u106 := (R u110 (R u108 (R u98 Z2154 98) 108) 110)
  have u44 := (R u108 Z2223 108)
  have u46 := (R u110 Z2329 110)
  have good : Claims4 f s2261098 := ⟨⟨⟨⟨⟨(R u1 Z8 1),(R u29 Z1242 29),Z2710,Z3932⟩,⟨(R u79 Z328 79),(R u96 Z1539 96),(R (R Z3092 u44 44) u59 59),Z4036⟩,⟨(R Z588 u44 44),Z1905,Z3495,Z4144⟩,⟨(R Z964 u84 84),(R u125 (R u110 Z2310 110) 125),Z3801,(R Z964 u84 84)⟩⟩,⟨⟨(R u1 Z100 1),(R u82 Z1325 82),Z2767,Z3951⟩,⟨Z365,(R u98 (R u65 Z1692 65) 98),(R (R Z3198 u46 46) u61 61),Z4082⟩,⟨(R u79 Z646 79),(R (R (R Z2009 u104 104) u111 111) u119 119),Z3574,Z4160⟩,⟨Z1059,Z2512,Z3848,Z1059⟩⟩,⟨⟨Z159,(R (R Z1393 u95 95) u123 123),Z2898,Z3994⟩,⟨(R u65 Z446 65),Z1769,Z3319,Z4101⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),Z2088,Z3639,(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111)⟩,⟨(R u82 Z1115 82),Z2598,Z3881,(R u82 Z1115 82)⟩⟩,⟨⟨(R u65 Z239 65),(R Z1444 u84 84),(R Z2962 u123 123),Z4015⟩,⟨Z528,(R u108 (R u98 Z1839 98) 108),Z3418,Z4119⟩,⟨(R u82 Z902 82),Z2211,Z3737,(R u82 Z902 82)⟩,⟨Z1182,Z2652,Z3911,Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z1264,(R (R Z2726 u55 55) u61 61),Z3936⟩,⟨(R u79 Z335 79),(R Z1551 u93 93),(R u108 Z3113 108),Z4040⟩,⟨Z599,(R u98 Z1937 98),Z3517,Z4148⟩,⟨(R u18 Z974 18),(R u112 (R u110 Z2358 110) 112),Z3823,(R u18 Z974 18)⟩⟩,⟨⟨(R u65 Z115 65),Z1341,Z2782,Z3956⟩,⟨(R Z400 u80 80),(R u98 Z1730 98),(R u125 Z3210 125),Z4089⟩,⟨(R Z669 u93 93),(R u40 Z2017 40),Z3579,Z4164⟩,⟨(R Z1075 u93 93),Z2538,Z3859,(R Z1075 u93 93)⟩⟩,⟨⟨Z194,Z1402,(R (R (R Z2910 u104 104) u119 119) u128 128),Z3998⟩,⟨Z460,Z1790,Z3333,Z4106⟩,⟨(R (R (R Z801 u15 15) u32 32) u48 48),(R Z2115 u106 106),Z3661,(R (R (R Z801 u15 15) u32 32) u48 48)⟩,⟨Z1141,(R (R Z2619 u55 55) u59 59),Z3885,Z1141⟩⟩,⟨⟨(R Z270 u2 2),(R (R (R u29 Z1469 29) u31 31) u61 61),Z2971,Z4021⟩,⟨(R u79 Z543 79),Z1854,Z3437,Z4123⟩,⟨(R u82 Z914 82),(R u112 (R u108 Z2256 108) 112),Z3756,(R u82 Z914 82)⟩,⟨Z1189,Z2665,Z3915,Z1189⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z1286 u93 93),(R u125 Z2743 125),Z3941⟩,⟨(R u79 Z343 79),(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128),(R u127 (R u125 Z3152 125) 127),Z4045⟩,⟨Z618,(R u40 Z1962 40),Z3536,Z4152⟩,⟨(R u29 Z1025 29),(R u112 (R u110 Z2371 110) 112),Z3830,(R u29 Z1025 29)⟩⟩,⟨⟨(R u65 Z126 65),(R (R Z1366 u31 31) u59 59),Z2804,Z3960⟩,⟨(R (R Z404 u80 80) u104 104),(R u98 Z1740 98),(R u110 Z3223 110),Z4093⟩,⟨(R Z697 u46 46),(R u40 Z2030 40),Z3593,(R Z697 u46 46)⟩,⟨(R u18 Z1083 18),(R u34 (R u18 Z2557 18) 34),Z3866,(R u18 Z1083 18)⟩⟩,⟨⟨(R u1 Z213 1),(R Z1415 u32 32),(R (R Z2933 u59 59) u61 61),Z4006⟩,⟨Z491,Z1795,Z3341,Z4110⟩,⟨(R u18 (R u1 Z836 1) 18),Z2183,Z3716,(R u18 (R u1 Z836 1) 18)⟩,⟨(R (R Z1155 u31 31) u55 55),Z2630,Z3899,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨(R Z298 u66 66),Z1500,Z2989,Z4026⟩,⟨(R u79 Z551 79),Z1875,Z3458,Z4128⟩,⟨Z934,(R u108 (R Z2273 u106 106) 108),Z3773,Z934⟩,⟨(R u96 Z1216 96),Z2679,Z3920,(R u96 Z1216 96)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u18 Z1303 18),Z2755,Z3947⟩,⟨Z349,(R u34 (R u1 Z1666 1) 34),(R u127 (R u125 Z3164 125) 127),Z4049⟩,⟨(R u29 Z628 29),Z1997,Z3543,Z4156⟩,⟨(R u29 Z1038 29),(R u63 Z2399 63),Z3837,(R u29 Z1038 29)⟩⟩,⟨⟨(R u65 Z130 65),(R Z1388 u95 95),(R u40 Z2871 40),Z3984⟩,⟨(R u1 Z426 1),Z1753,(R u63 Z3266 63),Z4097⟩,⟨(R u79 Z761 79),Z2076,Z3613,(R u79 Z761 79)⟩,⟨(R u82 Z1107 82),(R u98 (R u82 Z2583 82) 98),Z3875,(R u82 Z1107 82)⟩⟩,⟨⟨(R u65 Z232 65),(R u96 Z1427 96),(R u125 Z2943 125),Z4010⟩,⟨Z515,(R u34 Z1802 34),Z3372,Z4114⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z2196 u59 59),Z3722,(R u82 (R u65 Z862 65) 82)⟩,⟨(R (R Z1177 u95 95) u119 119),(R Z2644 u123 123),Z3906,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z310,(R u29 Z1510 29),(R Z3016 u106 106),Z4030⟩,⟨(R u79 Z557 79),Z1893,Z3475,Z4132⟩,⟨Z960,(R (R Z2299 u46 46) u61 61),Z3787,Z960⟩,⟨(R u96 Z1228 96),(R Z2697 u84 84),Z3927,(R u96 Z1228 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u29 Z1247 29),(R (R Z2721 u55 55) u61 61),Z3933⟩,⟨Z329,(R u96 Z1540 96),(R (R Z3094 u44 44) u59 59),Z4037⟩,⟨(R Z589 u44 44),(R u40 (R u34 Z1906 34) 40),Z3496,Z4145⟩,⟨(R Z966 u84 84),(R u110 Z2311 110),Z3803,(R Z966 u84 84)⟩⟩,⟨⟨(R u1 Z101 1),(R u82 Z1329 82),Z2768,Z3953⟩,⟨(R u40 Z373 40),(R u98 (R u65 Z1694 65) 98),(R Z3199 u61 61),Z4083⟩,⟨(R u79 Z648 79),(R (R Z2010 u111 111) u119 119),Z3575,Z4161⟩,⟨Z1065,Z2513,Z3849,Z1065⟩⟩,⟨⟨(R Z164 u2 2),Z1394,(R (R (R Z2906 u104 104) u119 119) u128 128),Z3995⟩,⟨(R u65 Z447 65),Z1778,Z3325,Z4102⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),Z2102,Z3641,(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111)⟩,⟨(R u82 Z1119 82),Z2604,Z3882,(R u82 Z1119 82)⟩⟩,⟨⟨Z249,(R u29 Z1453 29),Z2965,Z4016⟩,⟨Z532,(R u108 (R u98 Z1840 98) 108),Z3432,Z4120⟩,⟨(R u82 Z903 82),(R (R Z2222 u111 111) u123 123),Z3738,(R u82 Z903 82)⟩,⟨Z1185,Z2655,Z3912,Z1185⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1265,(R u125 Z2731 125),Z3937⟩,⟨(R u79 Z340 79),(R u96 Z1643 96),(R u108 Z3117 108),Z4042⟩,⟨(R u108 Z601 108),(R u110 (R u98 Z1948 98) 110),Z3521,Z4149⟩,⟨(R u18 Z983 18),(R u112 (R u110 Z2359 110) 112),Z3826,(R u18 Z983 18)⟩⟩,⟨⟨(R u65 Z117 65),Z1349,Z2783,Z3957⟩,⟨(R (R Z401 u80 80) u104 104),(R u98 Z1731 98),(R u125 (R u110 Z3211 110) 125),Z4090⟩,⟨Z671,(R u40 Z2018 40),Z3582,Z4165⟩,⟨Z1076,Z2539,Z3860,Z1076⟩⟩,⟨⟨(R u1 Z200 1),Z1403,(R (R Z2911 u104 104) u128 128),Z4003⟩,⟨Z471,Z1791,Z3335,Z4107⟩,⟨(R (R (R Z802 u15 15) u32 32) u48 48),(R u34 Z2125 34),Z3670,(R (R (R Z802 u15 15) u32 32) u48 48)⟩,⟨(R (R Z1151 u31 31) u55 55),(R (R Z2620 u55 55) u59 59),Z3886,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨Z276,(R (R (R u29 Z1470 29) u31 31) u61 61),Z2972,Z4022⟩,⟨(R u79 Z544 79),Z1866,Z3439,Z4125⟩,⟨(R (R u82 (R Z916 u66 66) 82) u84 84),(R u112 (R u108 Z2266 108) 112),Z3763,(R (R u82 (R Z916 u66 66) 82) u84 84)⟩,⟨Z1192,Z2670,Z3916,Z1192⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1288,(R u125 Z2744 125),Z3942⟩,⟨(R u79 Z344 79),(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),(R u127 (R u125 Z3153 125) 127),Z4046⟩,⟨(R u29 Z624 29),(R u40 Z1965 40),Z3538,Z4153⟩,⟨Z1027,(R u110 (R Z2380 u106 106) 110),Z3832,Z1027⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1367 u31 31) u59 59),Z2805,Z3981⟩,⟨(R (R Z405 u80 80) u104 104),(R (R u98 (R Z1745 u66 66) 98) u106 106),(R u63 Z3235 63),Z4094⟩,⟨Z703,Z2064,Z3594,Z703⟩,⟨(R u18 Z1094 18),(R u34 (R u18 Z2560 18) 34),Z3868,(R u18 Z1094 18)⟩⟩,⟨⟨(R u65 Z221 65),(R u96 Z1421 96),(R (R Z2934 u59 59) u61 61),Z4007⟩,⟨(R (R Z509 u66 66) u106 106),Z1796,Z3343,Z4111⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z2191 u44 44) u59 59),Z3718,(R u18 (R u1 Z838 1) 18)⟩,⟨Z1158,Z2636,Z3901,Z1158⟩⟩,⟨⟨Z300,(R u29 Z1507 29),Z2992,Z4027⟩,⟨Z554,Z1880,Z3469,Z4129⟩,⟨Z935,Z2276,Z3774,Z935⟩,⟨(R u96 Z1217 96),Z2681,Z3921,(R u96 Z1217 96)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u82 Z1316 82),Z2757,Z3948⟩,⟨Z353,(R u34 (R u1 Z1668 1) 34),(R u125 (R Z3175 u93 93) 125),Z4079⟩,⟨(R u29 Z637 29),(R (R (R Z2005 u104 104) u111 111) u119 119),Z3553,Z4157⟩,⟨(R u29 Z1043 29),Z2488,Z3840,(R u29 Z1043 29)⟩⟩,⟨⟨Z146,(R (R Z1389 u95 95) u123 123),(R u40 Z2873 40),Z3990⟩,⟨(R u65 Z434 65),Z1763,(R u63 Z3269 63),Z4098⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),Z2077,Z3620,(R (R (R u79 Z771 79) u80 80) u95 95)⟩,⟨(R u82 Z1109 82),(R u98 (R u82 Z2586 82) 98),Z3876,(R u82 Z1109 82)⟩⟩,⟨⟨(R u65 Z233 65),(R u96 Z1432 96),(R u125 Z2945 125),Z4011⟩,⟨Z520,(R u108 (R u98 Z1827 98) 108),Z3384,Z4116⟩,⟨(R u82 (R u65 Z864 65) 82),(R u108 Z2198 108),Z3724,(R u82 (R u65 Z864 65) 82)⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R Z2645 u119 119) u123 123),Z3907,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨Z316,Z1519,(R Z3017 u106 106),Z4031⟩,⟨Z558,Z1894,Z3488,Z4141⟩,⟨Z961,(R (R Z2300 u46 46) u61 61),Z3789,Z961⟩,⟨(R Z1231 u84 84),(R Z2699 u84 84),Z3928,(R Z1231 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u29 Z1248 29),(R (R Z2722 u55 55) u61 61),Z3934⟩,⟨(R u79 Z331 79),(R u96 Z1541 96),(R (R Z3096 u44 44) u59 59),Z4038⟩,⟨(R Z590 u44 44),(R u34 Z1911 34),Z3498,Z4146⟩,⟨(R Z967 u84 84),(R u125 (R u110 Z2312 110) 125),Z3806,(R Z967 u84 84)⟩⟩,⟨⟨(R u1 Z104 1),(R u82 Z1331 82),Z2776,Z3954⟩,⟨Z382,(R u98 (R u65 Z1695 65) 98),(R (R Z3200 u46 46) u61 61),Z4084⟩,⟨(R u79 Z657 79),(R u40 Z2014 40),Z3577,Z4162⟩,⟨(R Z1070 u93 93),Z2525,Z3854,(R Z1070 u93 93)⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),Z1397,(R (R Z2907 u119 119) u128 128),Z3996⟩,⟨(R u65 Z449 65),Z1779,Z3327,Z4103⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z2106,Z3644,(R (R (R u79 Z776 79) u95 95) u111 111)⟩,⟨(R u82 Z1120 82),(R (R Z2615 u55 55) u59 59),Z3883,(R u82 Z1120 82)⟩⟩,⟨⟨Z261,(R u29 Z1455 29),Z2966,Z4017⟩,⟨(R u79 Z539 79),(R u98 Z1841 98),Z3433,Z4121⟩,⟨(R u82 Z910 82),(R u112 (R u108 Z2254 108) 112),Z3739,(R u82 Z910 82)⟩,⟨Z1186,Z2656,Z3913,Z1186⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1277,(R u125 Z2734 125),Z3938⟩,⟨(R u79 Z341 79),(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R Z3119 u123 123) u128 128),Z4043⟩,⟨(R u108 Z611 108),(R u110 (R u98 Z1949 98) 110),Z3525,Z4150⟩,⟨(R u18 Z985 18),(R u112 (R u110 Z2369 110) 112),Z3828,(R u18 Z985 18)⟩⟩,⟨⟨(R u65 Z118 65),(R (R Z1363 u31 31) u59 59),Z2793,Z3958⟩,⟨(R Z402 u104 104),(R u98 Z1735 98),(R u125 (R u110 Z3213 110) 125),Z4091⟩,⟨(R Z694 u46 46),(R u40 Z2021 40),Z3589,Z4166⟩,⟨(R u18 Z1081 18),Z2541,Z3861,(R u18 Z1081 18)⟩⟩,⟨⟨(R u1 Z207 1),Z1404,Z2912,Z4004⟩,⟨Z472,Z1792,Z3337,Z4108⟩,⟨Z830,(R u34 Z2126 34),Z3686,Z830⟩,⟨(R (R Z1153 u31 31) u55 55),Z2623,Z3895,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨Z277,(R (R (R u29 Z1471 29) u31 31) u61 61),Z2977,Z4023⟩,⟨(R u79 Z545 79),Z1867,Z3452,Z4126⟩,⟨Z917,(R u112 (R u108 Z2267 108) 112),Z3765,Z917⟩,⟨(R u96 Z1210 96),Z2673,Z3917,(R u96 Z1210 96)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u18 Z1297 18),(R Z2749 u119 119),Z3943⟩,⟨Z345,Z1659,(R u127 (R u125 Z3161 125) 127),Z4047⟩,⟨Z625,Z1971,Z3539,Z4154⟩,⟨(R u29 Z1032 29),(R u63 Z2394 63),Z3833,(R u29 Z1032 29)⟩⟩,⟨⟨(R u65 Z128 65),Z1370,Z2859,Z3982⟩,⟨Z406,Z1746,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4095⟩,⟨(R u110 Z717 110),Z2065,Z3595,(R u110 Z717 110)⟩,⟨Z1100,(R u34 (R u18 Z2561 18) 34),Z3873,Z1100⟩⟩,⟨⟨(R u65 Z225 65),Z1424,(R (R Z2935 u59 59) u61 61),Z4008⟩,⟨(R (R Z510 u66 66) u106 106),Z1799,Z3352,Z4112⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z2193 u44 44) u59 59),Z3719,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1161,(R (R Z2641 u119 119) u123 123),Z3904,Z1161⟩⟩,⟨⟨Z303,(R u29 Z1508 29),Z2995,Z4028⟩,⟨(R u79 Z555 79),Z1881,Z3471,Z4130⟩,⟨Z940,Z2294,Z3784,Z940⟩,⟨(R u96 Z1222 96),Z2690,Z3922,(R u96 Z1222 96)⟩⟩⟩,⟨⟨⟨Z88,(R u82 Z1319 82),Z2761,Z3949⟩,⟨(R u40 Z357 40),(R u34 (R u1 Z1669 1) 34),Z3177,Z4080⟩,⟨(R u29 Z638 29),(R (R Z2006 u104 104) u111 111),Z3561,Z4158⟩,⟨Z1046,Z2499,Z3842,Z1046⟩⟩,⟨⟨Z150,(R (R Z1390 u95 95) u123 123),Z2877,Z3991⟩,⟨(R u65 Z437 65),Z1764,Z3317,Z4099⟩,⟨(R (R (R u79 Z772 79) u80 80) u111 111),Z2080,Z3632,(R (R (R u79 Z772 79) u80 80) u111 111)⟩,⟨(R u82 Z1113 82),(R u98 (R u82 Z2587 82) 98),Z3879,(R u82 Z1113 82)⟩⟩,⟨⟨(R u65 Z237 65),(R u96 Z1433 96),(R u125 Z2957 125),Z4012⟩,⟨Z521,(R u98 Z1828 98),Z3412,Z4117⟩,⟨(R u82 (R u65 Z866 65) 82),(R u108 Z2200 108),Z3733,(R u82 (R u65 Z866 65) 82)⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R Z2646 u119 119) u123 123),Z3908,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨Z319,Z1520,Z3071,Z4032⟩,⟨Z562,Z1900,Z3489,Z4142⟩,⟨Z962,(R Z2302 u61 61),Z3794,Z962⟩,⟨Z1235,Z2700,Z3929,Z1235⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1259,(R (R Z2724 u55 55) u61 61),Z3935⟩,⟨(R u79 Z334 79),(R u96 Z1542 96),(R u108 Z3111 108),Z4039⟩,⟨(R Z591 u44 44),(R u110 (R u98 Z1936 98) 110),Z3506,Z4147⟩,⟨(R u18 Z972 18),(R u112 (R u110 Z2357 110) 112),Z3816,(R u18 Z972 18)⟩⟩,⟨⟨Z113,(R u82 Z1332 82),Z2781,Z3955⟩,⟨Z385,(R u34 (R Z1729 u2 2) 34),(R (R Z3201 u46 46) u61 61),Z4088⟩,⟨(R u79 Z659 79),(R u40 Z2015 40),Z3578,Z4163⟩,⟨(R Z1074 u93 93),Z2537,Z3858,(R Z1074 u93 93)⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),Z1398,(R (R (R Z2909 u104 104) u119 119) u128 128),Z3997⟩,⟨(R u65 Z450 65),Z1789,Z3328,Z4104⟩,⟨Z788,(R Z2112 u106 106),Z3649,Z788⟩,⟨Z1129,(R (R Z2616 u55 55) u59 59),Z3884,Z1129⟩⟩,⟨⟨Z262,(R u29 Z1464 29),Z2968,Z4020⟩,⟨Z541,Z1852,Z3434,Z4122⟩,⟨(R u82 Z912 82),(R u112 (R u108 Z2255 108) 112),Z3741,(R u82 Z912 82)⟩,⟨Z1188,Z2664,Z3914,Z1188⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z1282 u93 93),(R u125 Z2735 125),Z3939⟩,⟨Z342,(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128),(R u127 (R u125 Z3151 125) 127),Z4044⟩,⟨(R Z612 u80 80),Z1958,Z3531,Z4151⟩,⟨Z1023,(R u112 (R u110 Z2370 110) 112),Z3829,Z1023⟩⟩,⟨⟨(R u65 Z125 65),(R (R Z1364 u31 31) u59 59),Z2794,Z3959⟩,⟨(R (R Z403 u80 80) u104 104),(R u98 Z1737 98),(R u110 Z3222 110),Z4092⟩,⟨(R Z695 u46 46),(R u40 Z2027 40),Z3591,Z4167⟩,⟨(R u18 Z1082 18),(R u34 (R u18 Z2551 18) 34),Z3864,(R u18 Z1082 18)⟩⟩,⟨⟨(R u1 Z212 1),Z1414,Z2922,Z4005⟩,⟨(R Z484 u2 2),Z1794,Z3339,Z4109⟩,⟨(R u18 (R u1 Z833 1) 18),Z2170,Z3697,(R u18 (R u1 Z833 1) 18)⟩,⟨(R (R Z1154 u31 31) u55 55),Z2624,Z3896,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨(R Z296 u66 66),(R (R (R u29 Z1473 29) u31 31) u61 61),Z2978,Z4024⟩,⟨(R u79 Z550 79),Z1872,Z3456,Z4127⟩,⟨Z922,(R u112 (R u108 Z2268 108) 112),Z3771,Z922⟩,⟨Z1212,Z2678,Z3918,Z1212⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u18 Z1299 18),Z2753,Z3944⟩,⟨(R u79 Z346 79),(R u34 (R u1 Z1663 1) 34),(R u127 (R u125 Z3162 125) 127),Z4048⟩,⟨Z627,(R Z1984 u55 55),Z3540,Z4155⟩,⟨(R u29 Z1037 29),(R u63 Z2396 63),Z3835,(R u29 Z1037 29)⟩⟩,⟨⟨(R u65 Z129 65),Z1375,Z2870,Z3983⟩,⟨(R u1 Z423 1),Z1751,(R u63 Z3265 63),Z4096⟩,⟨(R Z718 u80 80),Z2070,Z3596,(R Z718 u80 80)⟩,⟨(R u82 Z1103 82),(R u98 (R u82 Z2577 82) 98),Z3874,(R u82 Z1103 82)⟩⟩,⟨⟨(R u65 Z231 65),(R u96 Z1426 96),(R (R Z2938 u59 59) u61 61),Z4009⟩,⟨Z512,(R u40 (R u34 Z1800 34) 40),Z3353,Z4113⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R Z2195 u44 44) u59 59),Z3721,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1167,(R (R Z2642 u119 119) u123 123),Z3905,Z1167⟩⟩,⟨⟨Z306,(R u29 Z1509 29),Z3004,Z4029⟩,⟨(R u79 Z556 79),Z1892,Z3473,Z4131⟩,⟨Z941,(R (R Z2297 u46 46) u61 61),Z3786,Z941⟩,⟨(R u96 Z1223 96),(R Z2696 u84 84),Z3923,(R u96 Z1223 96)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u82 Z1323 82),Z2762,Z3950⟩,⟨(R u40 Z362 40),(R u98 (R u65 Z1689 65) 98),Z3188,Z4081⟩,⟨(R u79 Z645 79),(R (R (R Z2008 u104 104) u111 111) u119 119),Z3572,Z4159⟩,⟨Z1053,Z2511,Z3847,Z1053⟩⟩,⟨⟨Z158,(R (R Z1392 u95 95) u123 123),(R Z2881 u55 55),Z3992⟩,⟨(R u65 Z443 65),Z1768,Z3318,Z4100⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),Z2083,Z3633,(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111)⟩,⟨(R u82 Z1114 82),Z2594,Z3880,(R u82 Z1114 82)⟩⟩,⟨⟨(R u65 Z238 65),(R u96 Z1439 96),Z2958,Z4014⟩,⟨Z522,(R u98 Z1829 98),Z3415,Z4118⟩,⟨(R u18 (R Z900 u2 2) 18),(R u108 Z2205 108),Z3735,(R u18 (R Z900 u2 2) 18)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2647,Z3910,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R Z322 u15 15),(R u96 Z1538 96),Z3086,Z4033⟩,⟨Z565,Z1903,Z3491,Z4143⟩,⟨Z963,(R u110 Z2309 110),Z3799,Z963⟩,⟨(R u29 Z1236 29),Z2707,Z3930,(R u29 Z1236 29)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
