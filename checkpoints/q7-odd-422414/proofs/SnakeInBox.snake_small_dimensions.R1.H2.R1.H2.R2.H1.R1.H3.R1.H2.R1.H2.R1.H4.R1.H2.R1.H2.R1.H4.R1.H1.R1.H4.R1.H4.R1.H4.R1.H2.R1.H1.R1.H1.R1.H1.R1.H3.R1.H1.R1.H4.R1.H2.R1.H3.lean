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
private def s390173 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 123709890977949) (lf 9518817198302440800262) (lf 9518817198302440800262)) (node (lf 14429642887) (lf 136905641238745) (lf 14429642887) (lf 14429642887)) (node (lf 1450033) (lf 12214992912) (lf 1450033) (lf 1450033)) (node (lf 127008023109831) (lf 131956428636256) (lf 127008023109831) (lf 127008023109831))) (node (node (lf 13745036271623) (lf 2007269) (lf 13745036271623) (lf 13745036271623)) (node (lf 14698111123) (lf 1711436585662906428) (lf 14698111123) (lf 14698111123)) (node (lf 16443187381) (lf 1425443) (lf 16443187381) (lf 16443187381)) (lf 15906611405)) (node (node (lf 13892722831) (lf 1117024664621449416) (lf 13892722831) (lf 13892722831)) (node (lf 1368227) (lf 3539287) (lf 1368227) (lf 1368227)) (node (lf 16711622837) (lf 1425509) (lf 16711622837) (lf 16711622837)) (lf 14832836821)) (node (node (lf 12013723795) (lf 16175136944) (lf 12013723795) (lf 12013723795)) (node (lf 129204361732267) (lf 3441009) (lf 129204361732267) (lf 129204361732267)) (node (lf 1630403) (lf 14362894422) (lf 1630403) (lf 1630403)) (lf 9150562459341049888920))) (node (node (node (lf 1335435) (lf 1843297) (lf 1335435) (lf 1335435)) (node (lf 84628054252200188107210772) (lf 136905573990584) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 11879686289) (lf 15369109520) (lf 11879686289) (lf 11879686289)) (node (lf 8486430125394151096454) (lf 16108003440) (lf 8486430125394151096454) (lf 8486430125394151096454))) (node (node (lf 1138699) (lf 127008828350631) (lf 1138699) (lf 1138699)) (node (lf 121508719730837) (lf 3449251) (lf 121508719730837) (lf 121508719730837)) (node (lf 101717107859607) (lf 13825761358) (lf 101717107859607) (lf 101717107859607)) (lf 113813011087502)) (node (node (lf 11745222791) (lf 1062978719843958954) (lf 11745222791) (lf 11745222791)) (node (lf 10773348927599370633250) (lf 3318163) (lf 10773348927599370633250) (lf 10773348927599370633250)) (node (lf 8389107741) (lf 16107552880) (lf 8389107741) (lf 8389107741)) (lf 1540279456911474710)) (node (node (lf 14161436819) (lf 16309182643) (lf 14161436819) (lf 14161436819)) (node (lf 12684992683) (lf 3424633) (lf 12684992683) (lf 12684992683)) (node (lf 11953940565911115726914) (lf 16107724912) (lf 11953940565911115726914) (lf 11953940565911115726914)) (lf 1558296054712647706))) (node (node (node (lf 873787397950750854) (lf 1843416) (lf 873787397950750854) (lf 873787397950750854)) (node (lf 972878684850667668) (lf 2072811) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 100617462112403) (lf 11678187544) (lf 100617462112403) (lf 100617462112403)) (lf 13490512009)) (node (node (lf 11476787339) (lf 1908841) (lf 11476787339) (lf 11476787339)) (node (lf 1261718) (lf 3326245) (lf 1261718) (lf 1261718)) (node (lf 101167352037526) (lf 16107462768) (lf 101167352037526) (lf 101167352037526)) (lf 7584096333)) (node (node (lf 97316511015053) (lf 68727060930605) (lf 97316511015053) (lf 97316511015053)) (node (lf 100617059360903) (lf 3473761) (lf 100617059360903) (lf 100617059360903)) (node (lf 16980091053) (lf 1597622) (lf 16980091053) (lf 16980091053)) (lf 118211594469526)) (node (node (lf 954862087519248530) (lf 68727597867093) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 12684992653) (lf 3391869) (lf 12684992653) (lf 12684992653)) (node (lf 1745097) (lf 131955220676686) (lf 1745097) (lf 1745097)) (lf 990912328639266970))) (node (node (node (lf 11208351879) (lf 827491) (lf 11208351879) (lf 11208351879)) (node (lf 6107144219) (lf 1925339) (lf 6107144219) (lf 6107144219)) (node (lf 12416622771) (lf 131951596797976) (lf 12416622771) (lf 12416622771)) (lf 58829979639883)) (node (node (lf 13624500363) (lf 136905372803303) (lf 13624500363) (lf 13624500363)) (node (lf 18143888220177) (lf 3342661) (lf 18143888220177) (lf 18143888220177)) (node (lf 12416639157) (lf 13825851470) (lf 12416639157) (lf 12416639157)) (lf 63228026216531)) (node (node (lf 96766755176584) (lf 62129722695729) (lf 96766755176584) (lf 96766755176584)) (node (lf 1035927981061849222) (lf 3162467) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1540280) (lf 1876150) (lf 1540280) (lf 1540280)) (lf 66526426882073)) (node (node (lf 14429659287) (lf 9298276040562678857908) (lf 14429659287) (lf 14429659287)) (node (lf 96768768688294) (lf 3506557) (lf 96768768688294) (lf 96768768688294)) (node (lf 1026937276964864194) (lf 131955757547606) (lf 1026937276964864194) (lf 1026937276964864194)) (lf 68725718605853)))) (node (node (node (node (lf 1138823) (lf 123709890863261) (lf 1138823) (lf 1138823)) (node (lf 14429905047) (lf 136905641107641) (lf 14429905047) (lf 14429905047)) (node (lf 11879702701) (lf 13087408144) (lf 11879702701) (lf 11879702701)) (node (lf 127007486173319) (lf 136354475212896) (lf 127007486173319) (lf 127007486173319))) (node (node (lf 40133852274697) (lf 1612345848116068390) (lf 40133852274697) (lf 40133852274697)) (node (lf 14698111115) (lf 1711436585126035516) (lf 14698111115) (lf 14698111115)) (node (lf 12685058197) (lf 1425571) (lf 12685058197) (lf 12685058197)) (lf 13893189830)) (node (node (lf 11745222795) (lf 1630362445917470762) (lf 11745222795) (lf 11745222795)) (node (lf 1400995) (lf 3359067) (lf 1400995) (lf 1400995)) (node (lf 1116994424628740248) (lf 1876142) (lf 1116994424628740248) (lf 1116994424628740248)) (lf 14564368533)) (node (node (lf 14161207443) (lf 1666395641519685682) (lf 14161207443) (lf 14161207443)) (node (lf 129204361715851) (lf 3457393) (lf 129204361715851) (lf 129204361715851)) (node (lf 1663171) (lf 15033983072) (lf 1663171) (lf 1663171)) (lf 9150593986187708924056))) (node (node (node (lf 1597579) (lf 1585320401323098144) (lf 1597579) (lf 1597579)) (node (lf 84628054252200188107210760) (lf 136904768684216) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 16174686381) (lf 126453501706256) (lf 16174686381) (lf 16174686381)) (node (lf 8486466154191170060422) (lf 131956831289446) (lf 8486466154191170060422) (lf 8486466154191170060422))) (node (node (lf 9597722763) (lf 127558852821190) (lf 9597722763) (lf 9597722763)) (node (lf 990878240020267148) (lf 3482023) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 828762948696850582) (lf 14362632278) (lf 828762948696850582) (lf 828762948696850582)) (lf 7584096335)) (node (node (lf 13892706439) (lf 68727060930667) (lf 13892706439) (lf 13892706439)) (node (lf 1482925) (lf 3375457) (lf 1482925) (lf 1482925)) (node (lf 12685058205) (lf 16241770610) (lf 12685058205) (lf 12685058205)) (lf 1540279456911376406)) (node (node (lf 15944596496403) (lf 1099011914909499570) (lf 15944596496403) (lf 15944596496403)) (node (lf 12685025453) (lf 3449251) (lf 12685025453) (lf 12685025453)) (node (lf 1646787) (lf 123159127523406) (lf 1646787) (lf 1646787)) (lf 1558296054712582170))) (node (node (node (lf 11208302727) (lf 106994141352965631956762658) (lf 11208302727) (lf 11208302727)) (node (lf 972878684850667656) (lf 2072795) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 133602945179827) (lf 12215058456) (lf 133602945179827) (lf 133602945179827)) (lf 15638143177)) (node (node (lf 13624270987) (lf 66528037642343) (lf 13624270987) (lf 13624270987)) (node (lf 1261710) (lf 3547567) (lf 1261710) (lf 1261710)) (node (lf 100617260679318) (lf 1491118) (lf 100617260679318) (lf 100617260679318)) (lf 7584096329)) (node (node (lf 97316511015049) (lf 9298226494919463764140) (lf 97316511015049) (lf 97316511015049)) (node (lf 127005875364007) (lf 3490145) (lf 127005875364007) (lf 127005875364007)) (node (lf 1135011022027194524) (lf 13825917006) (lf 1135011022027194524) (lf 1135011022027194524)) (lf 1777753)) (node (node (lf 1237015) (lf 68727597867061) (lf 1237015) (lf 1237015)) (node (lf 15906349229) (lf 3416479) (lf 15906349229) (lf 15906349229)) (node (lf 1876169) (lf 136353267253326) (lf 1876169) (lf 1876169)) (lf 1810525))) (node (node (node (lf 13355835527) (lf 1876195) (lf 13355835527) (lf 13355835527)) (node (lf 10537361555) (lf 138554707362010) (lf 10537361555) (lf 10537361555)) (node (lf 12685058227) (lf 136349643374616) (lf 12685058227) (lf 12685058227)) (lf 8634058123378647646346)) (node (node (lf 112711552868493) (lf 132506789404873) (lf 112711552868493) (lf 112711552868493)) (node (lf 53328528777241) (lf 3359063) (lf 53328528777241) (lf 53328528777241)) (node (lf 12416639129) (lf 14362722390) (lf 12416639129) (lf 12416639129)) (lf 8043744303020015894674)) (node (node (lf 10134659219) (lf 1657386792527921200) (lf 10134659219) (lf 10134659219)) (node (lf 3825606697) (lf 3359079) (lf 3825606697) (lf 3825606697)) (node (lf 1540272) (lf 16107618416) (lf 1540272) (lf 1540272)) (lf 66526963769369)) (node (node (lf 12282159251) (lf 66528306077753) (lf 12282159251) (lf 12282159251)) (node (lf 96768768688270) (lf 3383707) (lf 96768768688270) (lf 96768768688270)) (node (lf 1630279) (lf 136353804124246) (lf 1630279) (lf 1630279)) (lf 68725987057693)))) (node (node (node (node (lf 1204359) (lf 139103322218653) (lf 1204359) (lf 1204359)) (node (lf 118209782145159) (lf 136904835801273) (lf 118209782145159) (lf 118209782145159)) (node (lf 11879702673) (lf 113259361976336) (lf 11879702673) (lf 11879702673)) (node (lf 127008023044231) (lf 15436914790) (lf 127008023044231) (lf 127008023044231))) (node (node (lf 109960827576454) (lf 128108608643239) (lf 109960827576454) (lf 109960827576454)) (node (lf 981870491076804746) (lf 3162371) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 16443220149) (lf 1491107) (lf 16443220149) (lf 16443220149)) (lf 13893189774)) (node (node (lf 13892706443) (lf 15772442827) (lf 13892706443) (lf 13892706443)) (node (lf 1466531) (lf 3391835) (lf 1466531) (lf 1466531)) (node (lf 499763) (lf 15436464230) (lf 499763) (lf 499763)) (lf 14832803989)) (node (node (lf 12013756563) (lf 16443662515) (lf 12013756563) (lf 12013756563)) (node (lf 1053936882281627786) (lf 3359091) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1728707) (lf 1876163) (lf 1728707) (lf 1728707)) (lf 1794139))) (node (node (node (lf 1335443) (lf 15101296856) (lf 1335443) (lf 1335443)) (node (lf 119309428007063) (lf 1121530463204868280) (lf 119309428007063) (lf 119309428007063)) (node (lf 16174686353) (lf 131951059927056) (lf 16174686353) (lf 16174686353)) (node (lf 14564270279) (lf 136355548954736) (lf 14564270279) (lf 14564270279))) (node (node (lf 10403029131) (lf 127558852821158) (lf 10403029131) (lf 10403029131)) (node (lf 990895282651873420) (lf 3522841) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 101167352135846) (lf 15033720928) (lf 101167352135846) (lf 101167352135846)) (lf 6510206993)) (node (node (lf 13892968591) (lf 68726792478797) (lf 13892968591) (lf 13892968591)) (node (lf 125356406571170) (lf 3408225) (lf 125356406571170) (lf 125356406571170)) (node (lf 16980091061) (lf 16644423800) (lf 16980091061) (lf 16980091061)) (lf 119311441748119)) (node (node (lf 46731190542357) (lf 2007157) (lf 46731190542357) (lf 46731190542357)) (node (lf 11879686285) (lf 3187075) (lf 11879686285) (lf 11879686285)) (node (lf 1745091) (lf 15369617486) (lf 1745091) (lf 1745091)) (lf 14832853195))) (node (node (node (lf 13355786375) (lf 8634112179769926238370) (lf 13355786375) (lf 13355786375)) (node (lf 972878684850651272) (lf 1990891) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 133602945163411) (lf 117657945423896) (lf 133602945163411) (lf 133602945163411)) (lf 15638012041)) (node (node (lf 11476885643) (lf 66528037642313) (lf 11476885643) (lf 11476885643)) (node (lf 1228942) (lf 3178821) (lf 1228942) (lf 1228942)) (node (lf 1515577) (lf 1425475) (lf 1515577) (lf 1515577)) (lf 7584096273)) (node (node (lf 79724123619464) (lf 9298240007367613317292) (lf 79724123619464) (lf 79724123619464)) (node (lf 127005875298439) (lf 3514795) (lf 127005875298439) (lf 127005875298439)) (node (lf 12685090993) (lf 14362787926) (lf 12685090993) (lf 12685090993)) (lf 66526963769431)) (node (node (lf 10268893319) (lf 136905641320629) (lf 10268893319) (lf 10268893319)) (node (lf 97318524477583) (lf 3441021) (lf 97318524477583) (lf 97318524477583)) (node (lf 1745101) (lf 123159664394326) (lf 1745101) (lf 1745101)) (lf 68725987057755))) (node (node (node (lf 11208417415) (lf 1908965) (lf 11208417415) (lf 11208417415)) (node (lf 10537361547) (lf 2072701) (lf 10537361547) (lf 10537361547)) (node (lf 16443154611) (lf 11678220316) (lf 16443154611) (lf 16443154611)) (lf 7315497035)) (node (node (lf 9731956875) (lf 1080992019110461640) (lf 9731956875) (lf 9731956875)) (node (lf 53328528777233) (lf 3408215) (lf 53328528777233) (lf 53328528777233)) (node (lf 16711622839) (lf 14631157850) (lf 16711622839) (lf 16711622839)) (lf 14564368595)) (node (node (lf 10403094675) (lf 16175169768) (lf 10403094675) (lf 10403094675)) (node (lf 7181017131) (lf 3457383) (lf 7181017131) (lf 7181017131)) (node (lf 1507504) (lf 16644489336) (lf 1507504) (lf 1507504)) (lf 136904298930391)) (node (node (lf 14429642899) (lf 1693419988130136120) (lf 14429642899) (lf 14429642899)) (node (lf 96768768655502) (lf 10939924496) (lf 96768768655502) (lf 96768768655502)) (node (lf 56630687948871) (lf 131956025983066) (lf 56630687948871) (lf 56630687948871)) (lf 123709890977997)))) (node (node (node (node (lf 1335431) (lf 9298154428528259072156) (lf 1335431) (lf 1335431)) (node (lf 7896026202252887867526) (lf 136905574121656) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 16174686383) (lf 123154966773776) (lf 16174686383) (lf 16174686383)) (node (lf 7896134315035445444742) (lf 16107044965) (lf 7896134315035445444742) (lf 7896134315035445444742))) (node (node (lf 109961364447366) (lf 128108608413863) (lf 109961364447366) (lf 109961364447366)) (node (lf 103914386186389) (lf 3350935) (lf 103914386186389) (lf 103914386186389)) (node (lf 101717107957911) (lf 1597603) (lf 101717107957911) (lf 101717107957911)) (lf 13893157006)) (node (node (lf 113811198697611) (lf 15772246187) (lf 113811198697611) (lf 113811198697611)) (node (lf 1859747) (lf 3440987) (lf 1859747) (lf 1859747)) (node (lf 1548349) (lf 15704899690) (lf 1548349) (lf 1548349)) (lf 1540279456911474758)) (node (node (lf 14161240211) (lf 134706483585203) (lf 14161240211) (lf 14161240211)) (node (lf 11879686315) (lf 3375481) (lf 11879686315) (lf 11879686315)) (node (lf 1859779) (lf 16107044931) (lf 1859779) (lf 1859779)) (lf 1558296054712647754))) (node (node (node (lf 1597587) (lf 1843420) (lf 1597587) (lf 1597587)) (node (lf 828746454143238280) (lf 2072819) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1080961229026328720) (lf 136349106503696) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 15638012103) (lf 138554572243056) (lf 15638012103) (lf 15638012103))) (node (node (lf 10403045515) (lf 127008761233574) (lf 10403045515) (lf 10403045515)) (node (lf 10403111055) (lf 3309861) (lf 10403111055) (lf 10403111055)) (node (lf 101167352135830) (lf 16107044899) (lf 101167352135830) (lf 101167352135830)) (lf 7583948817)) (node (node (lf 7600842263877932630150) (lf 68727060930637) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1368103) (lf 3440993) (lf 1368103) (lf 1368103)) (node (lf 12684992669) (lf 16912859260) (lf 12684992669) (lf 12684992669)) (lf 118761685926038)) (node (node (lf 954862087250813074) (lf 68727597867123) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 15906250925) (lf 3375485) (lf 15906250925) (lf 15906250925)) (node (lf 1679561) (lf 126457662455886) (lf 1679561) (lf 1679561)) (lf 14832853147))) (node (node (node (lf 10134610055) (lf 8929278099347788546210) (lf 10134610055) (lf 10134610055)) (node (lf 1269787) (lf 1990875) (lf 1269787) (lf 1269787)) (node (lf 1089970077883973778) (lf 123155503644696) (lf 1089970077883973778) (lf 1089970077883973778)) (lf 1663051)) (node (node (lf 13624369291) (lf 66528037642281) (lf 13624369291) (lf 13624369291)) (node (lf 10335993998) (lf 3293509) (lf 10335993998) (lf 10335993998)) (node (lf 66524279021593) (lf 1597614) (lf 66524279021593) (lf 66524279021593)) (lf 1728595)) (node (node (lf 96766755192972) (lf 1974385) (lf 96766755192972) (lf 96766755192972)) (node (lf 1035923583015338118) (lf 3539297) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12617973936) (lf 15033876576) (lf 12617973936) (lf 12617973936)) (lf 53332287348761)) (node (node (lf 12282175639) (lf 9298262528114529304756) (lf 12282175639) (lf 12282175639)) (node (lf 792729753094504590) (lf 3473789) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 1876181) (lf 15369683030) (lf 1876181) (lf 1876181)) (lf 53332555816989))) (node (node (node (lf 13356032135) (lf 1941733) (lf 13356032135) (lf 13356032135)) (node (lf 14698127515) (lf 1711436585663037532) (lf 14698127515) (lf 14698127515)) (node (lf 12685090997) (lf 131951865233436) (lf 12685090997) (lf 12685090997)) (lf 14832738507)) (node (node (lf 11745239183) (lf 1117020816129425608) (lf 11745239183) (lf 11745239183)) (node (lf 811043) (lf 3473751) (lf 811043) (lf 811043)) (node (lf 12416622745) (lf 15033811040) (lf 12416622745) (lf 12416622745)) (lf 14295916693)) (node (node (lf 10403111059) (lf 16175169712) (lf 10403111059) (lf 10403111059)) (node (lf 96218878664843) (lf 3359083) (lf 96218878664843) (lf 96218878664843)) (node (lf 811075) (lf 13826023502) (lf 811075) (lf 811075)) (lf 8265118743802991411352)) (node (node (lf 12282159239) (lf 1693419987324829752) (lf 12282159239) (lf 12282159239)) (node (lf 96218677297294) (lf 11678122000) (lf 96218677297294) (lf 96218677297294)) (node (lf 127007486189767) (lf 126458870415456) (lf 127007486189767) (lf 127007486189767)) (lf 139103322218715)))))
set_option maxRecDepth 65536 in
private def p390173 : Prog := (q (q (q (q (q (q (q (q (w 0xe0a16dc2fb05b5 0xba21c8c37f0466 0xbac170439385d6 0xba413e42e185d2) (w 0xb6c17342eb8552 0xadc16482ae85b7 0xb72157c1690192 0x5ec0d142b78556)) (q (w 0xb760c081a28593 0x2da1cac02f0349 0x89c11f43978106 0x48413c423f831e) (w 0x9fc170825a8243 0xb32170c24b0466 0x421ccc2f105e6 0xd4a195c3610656))) (q (q (w 0xb4a1b0c333009a 0xbec16142d385aa 0xbba16ac2cb0587 0xd8c008439b8586) (w 0xbec15d432d865a 0xd4419280108577 0x4ec03b808e864b 0xd540ea835c811f)) (q (w 0xbcc178435186ae 0x2de02680b685e3 0x56a1b1c2b502d1 0xa9c158439d82a2) (w 0x10c05940c98192 0x3040628132854f 0x5840b281d08563 0xb1617982c4873f)))) (q (q (q (w 0xe860f482f3857a 0xe8e1a78107071d 0x72c11182b7057d 0x7140548070856f) (w 0x5840c540a98246 0x83402d80a8838b 0x1c202dc0950126 0x70c091805d014e)) (q (w 0x1dc047805b0162 0x3fa02dc13b02b2 0x62c01c808f81a6 0x11e02381a7034a) (w 0x2a60b08167045d 0x62e19183370021 0x70e1cf82b10021 0x8361af83290021))) (q (q (w 0xa1a06bc0c101ad 0xb8a158c21d0442 0x7541a642ab8556 0xbec16f42bf8676) (w 0xb8e17d82e485bf 0xba415082a905e9 0xb9610f82528553 0xb9a152c2ed0549)) (q (w 0xbac17a42e385c6 0xbae04f80b285d3 0xa82072c0e701c9 0x12c0d240e784de) (w 0xbee02580b485eb 0x62a0cac1950519 0x9fa025c04b009a 0x1ec058428d8462))))) (q (q (q (q (w 0xca60c081a88647 0x6921afc1fd02f1 0xb8c131439f809a 0xb8e03380b084c7) (w 0x4cc1d2c0650161 0x38e07180fe874f 0x56a1d4c04d0351 0x1521d5c15d023e)) (q (w 0xad202ac03d004e 0x840b48001054a 0x22c036806b0046 0x2ca000c0b90112) (w 0x7841084021807a 0x1ae0b781750047 0x1b6059805f0169 0x43c0ae80eb02b1))) (q (q (w 0x22e10d82148113 0x94a05cc111025d 0x64401341a18342 0x3bc0d04015802a) (w 0x742013c26104ba 0xdc1ca41818302 0x7a416a820a8323 0x8560d682fe8343)) (q (w 0x5a2129c2610691 0x4d40ae41698572 0x4bc00e80d6854b 0x90411542b5825a) (w 0xb560e982108573 0x8421cac1f3041d 0xb8a1d6c20f0382 0xbc05a406380c6)))) (q (q (q (w 0xebe09e833285c7 0x22a1d8c13d0511 0x31408b408b818e 0x5960b281ba822f) (w 0x85a0ddc22104ed 0x5840c340c7818e 0x36606080d8830f 0x62210bc21d047d)) (q (w 0x884090418982c2 0x88611082788243 0x8f20cdc1630335 0x874120423f843a) (w 0x87e10f82548483 0x392025c0450095 0x2fc10940e58186 0x38e02180e2817f))) (q (q (w 0xab2023c00b008d 0xbb416c42138566 0x306060801084ab 0x42061c0c30021) (w 0xcc400840c5818a 0x4617e801084ef 0x332003c0070199 0x3406640098012)) (q (w 0x33619380cc801b 0x2fe10c815f017d 0x332063c21b018d 0xda413b40cd86ca) (w 0x46181801082bf 0x5e2023c003008d 0xcdc1a18179875a 0x9de04183328433)))))) (q (q (q (q (q (w 0x16c098801301ad 0x622009c13b00ee 0x2d40e8804b0036 0x45400981e104ee) (w 0x22c13582110666 0x8640ba8295066e 0x62c00c81328027 0x2d4058802f0666)) (q (w 0x18c0b281cd04d2 0x86410881750026 0x2400380c48027 0x574089811501d6) (w 0x9ac1d7833302b2 0x5920e6c343066e 0x4c0ee81cd00c6 0xa5419b808b0422))) (q (q (w 0x562009c21902ea 0xa3c1108121024a 0x18e009821902ea 0x84414182b50665) (w 0x4e009806304ca 0x864031c1fd041d 0xcc0cd40138026 0xb92045c1a70346)) (q (w 0x3be12e826101de 0x264151839b03d5 0x2aa090c14903f2 0xae04e80b30056) (w 0xce2055c1b70301 0x7360cb819905ba 0x2400680070315 0x16c020802483fb)))) (q (q (q (w 0xce403581a505ea 0xa541a38199039a 0x1aa02dc19f0026 0x9a0ccc08300ee) (w 0xd241c98135051a 0x45412582c7025e 0xc74052812103d6 0xd0c0f9820300b6)) (q (w 0xd3c14a834703ca 0x8440e9834d051e 0x2c404b80b5005e 0x83c10c83330332) (w 0x45403d812e80b7 0xa1c112812c814b 0x54c13a811b04d6 0x2940b2820f0406))) (q (q (w 0x4f40ac815d01d6 0x5d4108833303ba 0x9e11c8026814b 0x79414780a500b5) (w 0xcf2009c2190026 0x4e10c801300c6 0x72202dc18503a1 0x62a031c1e905e6)) (q (w 0x9f2052c07f00f6 0x17c0c541218552 0x61603f80b482cb 0x666128824f055d) (w 0x7f2044c08902b9 0x7260a6819f8686 0xa7a0e6c0eb033d 0xa541a541e58496))))) (q (q (q (q (w 0xa4c19e41fd868e 0x8860a5819e8407 0xd2a02dc08500b5 0xe641054085852e) (w 0x9bc0f2424f8542 0x8bc0c7822c83cb 0x976032812e84a3 0x8ee0b7823b01dd)) (q (w 0x45a132c3990545 0x46609981310232 0x6ea13ac07f01aa 0x5d410c41bb824a) (w 0x6ac129427982e2 0xa0e09e828a84a7 0x71c0f381970591 0x7220f3c2bb0586))) (q (q (w 0x6e40f341c982a2 0xa2e0a7819e83cf 0xa360d480370165 0xae214fc1b50691) (w 0x71a154c22b0326 0x7240ac41c78372 0xd4124829a855b 0x87c13580a3006e)) (q (w 0xf40ba81bd0166 0x1ec03b818b03be 0x4bc11280d504ee 0x22408d8333025a) (w 0x564075823f033e 0xa04142819302ba 0x7ec132820a807b 0xf40c9824081ab)))) (q (q (q (w 0x5d60928286807b 0x4b4098807b022d 0x5d40e6815c837b 0x7ec05e824e83bf) (w 0xf40ef8158843f 0x3ac110403d875e 0xccc03b80b483bf 0x9261888041044b)) (q (w 0x82c0d580bb0672 0xa8417f82f905a6 0x77c18e81fb043e 0xa540a3834b04de) (w 0x592127c15d03a6 0x2cc05a81830322 0xce417f8041034e 0x8cc0d581b5068a))) (q (q (w 0xa8c17b82ab04b6 0x92c0ef831d03f6 0x574080824f068e 0xd3419f8159028e) (w 0x42417f41658692 0xcca0c1c1b5033e 0x60e0ad81830272 0x32405f80dd0485)) (q (w 0x9c41b1816904aa 0x8dc11a81b104e6 0xaac1c9825b04fa 0xb2c16882cf05be) (w 0x92c19083350682 0x23405a40bf85c2 0xce417f83110082 0x82c0d581b50176))))))) (q (q (q (q (q (q (w 0x47c145408d85a6 0x37613781208193 0x92c151808d05f1 0x3741a58295068e) (w 0x51c064831d03f6 0xd2409a81d30306 0xa8c12c827e811b 0xd3404681648243)) (q (w 0xf619f834f007a 0x23613982710331 0x9220b2c2250621 0x66419c82ff026e) (w 0x9fc0d581b3036a 0xc8419a834104b6 0x23411b827f01b6 0xd3413982710366))) (q (q (w 0xa84151826d0512 0xb3c15582f10726 0xcd41a082d1059a 0x2360ac81470642) (w 0xc7402080bb02c9 0xce417f819f0296 0x23410581ab036a 0x2360ac815d01d6)) (q (w 0xcc03781bf03e1 0x1dc00b818b0056 0x27c19980b10646 0xcf418e814b05d6) (w 0xae0f981f503f6 0x3ac1448125033d 0x222019c15902ba 0x1e404980b500a6)))) (q (q (q (w 0xd3415f81db0622 0x564015808d0066 0xcfc01e834902ba 0x2640f44033869e) (w 0xa5405f8346807b 0xe4c13e826f0696 0xe4c0904053859e 0xb34167805305e2)) (q (w 0x67c078805680a7 0x6ac17f83390082 0xd34029820b017a 0x47c064831d075e) (w 0x4d40c1814702aa 0x3b4028810e8083 0x56c04f82eb015a 0x7ec015833d063a))) (q (q (w 0xd2402081f303ea 0x10609d83328057 0xebc1a681db0622 0xd3c19f80330056) (w 0xce0d7835a8057 0xd5a028c1af0601 0x6bc1a94053835a 0x76c03c831280df)) (q (w 0x1e6104835d06a2 0xd6400680090649 0x6e41d04089800e 0x7041af408d838e) (w 0x2b602681a6813f 0xc92044c3590111 0x52c0ac40bb8322 0x9fc16d8222817f))))) (q (q (q (q (w 0x8ec01381e08193 0x1441ad40278382 0x2ee02f80ba80a3 0x31206dc13f0111) (w 0x6340c4406180c2 0x30c06080fe818b 0x5840b183a881db 0x116022828c8243)) (q (w 0x7440e7801b0189 0x3160da815e8037 0x4de03f807b0655 0x4c4096807f00c1) (w 0x556122819a80c3 0x58603d83a5025d 0x7120b1c2e903c9 0x40c0034165831e))) (q (q (w 0x1c06180f882d3 0x1c06080cd0012 0x222003c0cd0012 0x2d209fc13f0276) (w 0xd6a03ac0750092 0xc0407981af04be 0x3a407d803f06c2 0x4fc0ad80410276)) (q (w 0x4fe0dc81a08083 0x4ec06d81030665 0x4ee0d7820c81b7 0x1a020c0db0081) (w 0x6405a4007801a 0x60e02480c281b7 0xbec06bc04d01ad 0x6406b4189816a)))) (q (q (q (w 0x35e12881868033 0x61e19f82150671 0x2d202dc05b0035 0x34c027418f8106) (w 0x60400c404f8036 0x42412983388033 0x8240f18177001a 0x42401d805882ef)) (q (w 0x5dc19f819f0432 0x63409e8139042e 0x13c0208015039e 0x63c00c801b01a6) (w 0x19c0e880650266 0x20c17180830386 0xcfa00ac0830162 0x16a00cc2ff053e))) (q (q (w 0x46417d80b504d2 0x20c00a80050266 0x5600a808301b6 0x6e02480430649) (w 0x14a01dc0e902b5 0x2c403381cf03ba 0x3ec01f83610602 0x6c07d404f80fa)) (q (w 0x5040448103009e 0x224081803b002a 0x6e1d780150282 0xd6c06c832900dd) (w 0x41c08280ff0602 0xc9401a803701f6 0x2d4059807d0102 0xca01dc0150666)))))) (q (q (q (q (q (w 0xd8408f815b020e 0xccc01d803f0602 0x6c0208143002a 0x10c008401b802a) (w 0x2019c049007e 0x8441ab403b849a 0x5bc0b88206809f 0xc2202cc20f00a7)) (q (w 0x58a02dc36d035e 0x84410781d303e6 0x64c11e406584de 0x242033c2870512) (w 0x3ac044406f8082 0xa240ac815d024a 0xd5c0eb83550036 0x13a03ec1d30422))) (q (q (w 0xc4c03e835d03b6 0x3d40ae404f83a6 0x20c00a80b50262 0x57409480f6802b) (w 0x3d4059407d81be 0x534096805303de 0x4e40ac811b0296 0x40c1ce805880a7)) (q (w 0xc8c006809b0142 0x40c03e408182e6 0x1f60218009016a 0x2400680c100c1) (w 0x4940758169019a 0xac4144815902ba 0x76418b4091827a 0x75c1c1409b83aa)))) (q (q (q (w 0xdea04dc09b0636 0x76c18a40a1802a 0x26c050801506ea 0x13c0e982d50122) (w 0x26e03d83a68123 0x4741338069022d 0x1a034c1cf025e 0xc407c40a181e6)) (q (w 0xec404180688063 0x75c1a6833b075e 0xc4416a833f03b6 0x13e0e9804f0122) (w 0x5740758123033d 0xccc03b806f02b2 0x92034c04103a6 0x1bc04a8079032a))) (q (q (w 0xd5c0448123024a 0x1c203cc04103a6 0x9402e80a702e2 0x1bc04980b10246) (w 0x41403a807900ee 0x1a40ac815d0206 0x844027804103a6 0xc407e402583a6)) (q (w 0x13e0b281a68063 0x17606081210419 0x4da034c167018d 0x1413a406f8106) (w 0x19e1588066800b 0x21a02ac00300a9 0x57407e8041003a 0x2cc02f815d0036))))) (q (q (q (q (w 0x26409f401d816a 0x91c072405f804a 0x69407e80ff0072 0x414083805080e3) (w 0xd4c00ec01d00a3 0xcca038c33300e2 0x2ec059401d803a 0xd4c0d3801f016a)) (q (w 0x97a00ec071003a 0xd6c0ad83ab0142 0xfc0288301035e 0xccc1ac801d06c2) (w 0x3cc003819e803b 0xeac130825f043a 0x4e4003401f82b6 0x14603d80b8800f))) (q (q (w 0x4d409e827f0699 0x1d609c819e80e3 0x1e60ae815b029e 0x19a043c13d02b9) (w 0x454099406781a6 0x21c00e408980f6 0xcf40fb805e810f 0xc7419f834b0676)) (q (w 0x8b4128824080bf 0x1a408a81828123 0x24410d800701c2 0x21c00f81310266) (w 0xc407c801d0152 0x1ec061400781fa 0x3e40188007002e 0x1e00e80a901fa)))) (q (q (q (w 0x57c090813b0065 0x22400f80490186 0x7401880f901fa 0x49c1d28116802f) (w 0x832044c01d0272 0x1ec03781cb02fa 0xaec044813300e6 0x94119827f05ce)) (q (w 0xdba037c135003a 0x1be037830b035e 0x1bc1b981af061d 0x26c0af406f810e) (w 0xfc024804d00de 0xc4003801f003a 0x55a003c01701fa 0x1c09681bd0236))) (q (q (w 0xdfa003c01d002e 0x14400640178356 0xbc06280328063 0x8a037c0b1016a) (w 0xcb4060816b02da 0x1bc05880b5005e 0xc3c01f80b48047 0xbe1c68373035e)) (q (w 0x3c040806b02f1 0x15c078815a801f 0x6b4186803f807e 0xdc4006800f0702) (w 0x3c1b540578712 0x3c1ba406f86da 0x1be037817d06ee 0xdb4182803f0019)))))))) (q (q (q (q (q (q (w 0x32403781ab036a 0x9401180570466 0x4e409a80d1019e 0x34c0c4802f0036) (w 0x74003815d0252 0x5a017c01f010e 0x15c1c2836f001e 0x6240208023005e)) (q (w 0x57409c81290036 0x34c0688087003e 0x87a003c01d000e 0x3e012814904de) (w 0x1c14e801f0055 0x7cc06e8084802f 0x1ac10c8059041e 0x1e4020801b028e))) (q (q (w 0xa7400b815d02b6 0x1c1a6801d004a 0x54403a4017810e 0x5c1a7815d02b6) (w 0x1e1528007003a 0x4240e4807502b1 0x95c0da82ff0056 0x1c00e80178412)) (q (w 0x5140dc8262803f 0x9bc06e833d04fa 0x9414a834b0532 0x7cc19d834d026a) (w 0x7409e801b041e 0xd2c14b808a8047 0x8440328339031a 0x4d40118347035e)))) (q (q (q (w 0x6c0358219069a 0xae00e813d0082 0x5ec14880690455 0x264147834b011a) (w 0x8140ff831d067a 0x83c0f9802b069e 0x56417f801b0676 0x1c01280eb0212)) (q (w 0xae00f833f0462 0x4c14b822100b1 0x27a009c07502b2 0x1a4115829b031a) (w 0x4c002818b0016 0x5841a18211041e 0x1600e8075055a 0x6e409782770675))) (q (q (w 0xc740a9803d0236 0x884005c01d00ea 0xd3407382ef0586 0x6ec14c8287067a) (w 0x9e400282950696 0xab41a78159028e 0xe54002c01d00ea 0x8c400f833f0056)) (q (w 0x3bc14c82068027 0x9dc03b806b041e 0x46c0a58287025e 0x9e41568159024a) (w 0x67c00e80750462 0x1c00983490216 0x84c01d8346803f 0x3541a582d7052a))))) (q (q (q (q (w 0xa4188827b0416 0x7ec10f80bd001e 0xd3403980a500ee 0x52c143812f063a) (w 0xe8c0a381250236 0xc8401282ad02b2 0xbfc11883350682 0x67c00e8075021a)) (q (w 0x1c00983490216 0xe8a009c01f067e 0x7e0fd81f70406 0x95c01280bd0416) (w 0xae003810d05fe 0xcf40dc809900c5 0x9c14a82990696 0xcec107821103e6))) (q (q (w 0x4bc039827700ee 0xcfc15681590236 0x741a180250056 0x64c01680548057) (w 0x1dc002c0050042 0x83c09781f3014a 0x56419f811b0422 0xac1a4810f002e)) (q (w 0xb2c00e80070196 0x3ac15681528043 0x1c2015c00702b2 0xaa016c01d004a) (w 0x4c173802d0042 0x5c1a44013863a 0x7a00bc007003a 0x2ac0c3401f84ae)))) (q (q (q (w 0x17c04c81a10106 0x94149828f067a 0x7c08682ff017a 0x7418e833f002e) (w 0x12c0d44021800e 0x9ac0c3812d0452 0x6dc01580510226 0xbfc05e80250342)) (q (w 0x2640f58197021a 0x7c19e80130586 0x7418e833f002e 0x89c143402f800e) (w 0x20c0e8834d0262 0xbc1a5805f001e 0xcf404c81a1036e 0x9b400e801f017a))) (q (q (w 0x43417f8149043e 0x1c18e833f002e 0x8e4143401f804a 0xa5c1a5800f069a) (w 0x52410f826d003e 0x5c08682ff004a 0x3e003831d067e 0x95c00780210745)) (q (w 0x3e003833f002e 0xa641a5800b0679 0x4c1618027052a 0x84403b8277055a) (w 0x46c097820f03e6 0x32c1a1801d02b2 0x43a005c00f0056 0x83c0f9800b000a)))))) (q (q (q (q (q (w 0x4bc05280770422 0x32c00781590236 0x1600e80070056 0x68c15481ed02a9) (w 0x844107818d008a 0xcfc19c806b0432 0xbfc1a48017035e 0x1d400d81090216)) (q (w 0x1c0028041027a 0xcfa002c01d0686 0x7340ac400b802e 0x1400380bf001f) (w 0xd3c011808a8027 0xce4102820102fe 0xbfc10c81af041e 0x1d400d810900d6))) (q (q (w 0x2c0098041027a 0x14003801d0692 0x1d405f819e8027 0x7400280130216) (w 0x46c15a4005800e 0x67c002801382b2 0x74003810b00ea 0x3c09c8012802f)) (q (w 0x740038005001f 0xa540f3834a8027 0x8440c6808b004a 0x83c0d781f30672) (w 0xb403582e70432 0xcec11982ff0032 0x1d400d834d0212 0x740098041027a)))) (q (q (q (w 0xd240028345000e 0x2a009c33d002e 0xb840fe400b802e 0xc741a7814901ba) (w 0x83c0f9820103fe 0x3c09a813d069a 0x5c1a480130016 0x1c080801d004a)) (q (w 0x182002c005068a 0x2d401b807f00ba 0x344060400b8166 0x4a407f400f80c2) (w 0xe7c0c88039016e 0x1ec03f80ec8027 0x74018800a802f 0x48402683090206))) (q (q (w 0x140038105060a 0x6600b80b48017 0x4841cf800b0026 0x6ac0828305009a) (w 0x14003801d036a 0x13409080188017 0x1b403f80108027 0x3d404d4011816a)) (q (w 0x832008c0110066 0x12402680f50136 0x1b403f820c8033 0x6bc00c8013016a) (w 0x14003801d0022 0x460028007020a 0x56411f817503c1 0x4e0e0813900a6))))) (q (q (q (q (w 0x23c009805b00f9 0x1dc01b8035073e 0x84410780150166 0x10c12b801d016a) (w 0x1c0028011020a 0xadc14183908027 0x13c1bf80cf031a 0x3fc0398375008e)) (q (w 0xe405b8397011e 0x2b41cf819102f6 0x4c18381af06d6 0x440018043020a) (w 0x14003801d004a 0x4e4095400b8016 0x2400680ec8023 0x4e08180cd02d2))) (q (q (w 0x8ba00ac1390019 0x1ec12e401981ae 0x1340078017016e 0xe7c00c40178242) (w 0x4b41cb811300d2 0x3fc09c8039006a 0xc02180e30012 0x4e40b4400381a6)) (q (w 0x41c1c4815f001e 0x3c00a8060801f 0x41c08183890006 0x1c00e80d30152) (w 0x5a001c00b000a 0xe2402680130272 0x1c002800b020e 0x1340598191003a)))) (q (q (q (w 0xa9c002400f800a 0x3408880108027 0x3d40af807b001b 0x7400980b30092) (w 0x1408383890206 0x57a008c00b000e 0x12407a80af001a 0x3608383890206)) (q (w 0x340af807b0169 0x1400581070022 0x340c2801d000e 0x2c0038005003a) (w 0x10c05a400d8022 0x2009c005001a 0xa8c0f5827b033a 0xe3c1c681f90542))) (q (q (w 0x51c092814d00ce 0x84c16282f102b2 0x72c15b82c1057a 0x20c18c837902fa) (w 0x33c009807300ee 0x4e407f837d063e 0x2401a80a3013a 0x25c00680290086)) (q (w 0xe2c00783710022 0xcbc1b38389070e 0x4140838103061a 0x1c00e80250006) (w 0xb000a 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok390173 : (runProg 5 (evenMask 217) (s390173,get4 s390173 0) p390173).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1.H3 := by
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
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
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  intro h29 h31 h40 h55 h59 h61 h79 h80 h84 h95 h96 h111 h123 h125 h128
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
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
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u93 := (R u29 Z1447 29)
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u27 := (R u63 (R u31 (R u29 Z1566 29) 31) 63)
  have u23 := (R u63 (R u31 (R u29 Z1568 29) 31) 63)
  have good : Claims4 f s390173 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z2359,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,⟨(R u79 Z556 79),Z3111,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1182,(R Z3901 u27 27),Z1182,Z1182⟩,⟨Z1789,Z4137,Z1789,Z1789⟩⟩,⟨⟨Z146,(R u98 (R u82 Z2587 82) 98),Z146,Z146⟩,⟨(R u79 Z657 79),(R (R Z3200 u61 61) u64 64),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u82 Z1329 82),(R Z3981 u23 23),(R u82 Z1329 82),(R u82 Z1329 82)⟩,(R u98 Z1948 98)⟩,⟨⟨(R u79 Z335 79),(R Z2699 u84 84),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u82 (R u65 Z859 65) 82),Z3724,(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,⟨(R u96 Z1433 96),(R Z4026 u23 23),(R u96 Z1433 96),(R u96 Z1433 96)⟩,(R u98 Z2154 98)⟩,⟨⟨(R u65 Z446 65),(R (R (R Z2910 u104 104) u119 119) u128 128),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1053,Z3828,Z1053,Z1053⟩,⟨(R u98 (R u65 Z1689 65) 98),Z4082,(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,Z2273⟩⟩,⟨⟨⟨(R u65 Z29 65),Z2435,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z588,(R (R Z3120 u123 123) u128 128),Z588,Z588⟩,⟨(R u96 Z1222 96),Z3911,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z1795,Z4146,Z1795,Z1795⟩⟩,⟨⟨Z194,Z2636,Z194,Z194⟩,⟨Z716,Z3333,Z716,Z716⟩,⟨Z1375,Z3994,Z1375,Z1375⟩,(R (R Z2010 u111 111) u119 119)⟩,⟨⟨(R u79 Z343 79),(R Z2749 u119 119),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u18 (R Z900 u2 2) 18),Z3756,(R u18 (R Z900 u2 2) 18),(R u18 (R Z900 u2 2) 18)⟩,⟨(R u29 Z1510 29),(R Z4030 u23 23),(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R (R Z2193 u47 47) u59 59)⟩,⟨⟨(R u65 Z452 65),(R u125 Z2957 125),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u82 Z1107 82),Z3860,(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨(R u34 (R Z1729 u2 2) 34),Z4096,(R u34 (R Z1729 u2 2) 34),(R u34 (R Z1729 u2 2) 34)⟩,(R (R Z2299 u47 47) u61 61)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R (R (R (R Z2486 u80 80) u104 104) u111 111) u128 128),(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,⟨(R Z614 u80 80),(R u127 (R u125 Z3152 125) 127),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1264,(R Z3922 u23 23),Z1264,Z1264⟩,(R u98 Z1829 98)⟩,⟨⟨(R u65 Z232 65),Z2647,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),Z3496,(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111)⟩,⟨(R (R Z1392 u95 95) u123 123),Z4010,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,(R u40 Z2025 40)⟩,⟨⟨Z382,Z2768,Z382,Z382⟩,⟨Z960,Z3761,Z960,Z960⟩,⟨(R u96 Z1541 96),(R Z4037 u27 27),(R u96 Z1541 96),(R u96 Z1541 96)⟩,(R (R Z2222 u111 111) u123 123)⟩,⟨⟨(R Z510 u66 66),Z2977,(R Z510 u66 66),(R Z510 u66 66)⟩,⟨(R u82 Z1119 82),Z3874,(R u82 Z1119 82),(R u82 Z1119 82)⟩,⟨(R u98 Z1736 98),Z4110,(R u98 Z1736 98),(R u98 Z1736 98)⟩,(R Z2324 u111 111)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u34 (R u18 Z2551 18) 34),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u29 Z628 29),(R u127 (R u125 Z3164 125) 127),(R u29 Z628 29),(R u29 Z628 29)⟩,⟨(R u82 Z1316 82),Z3936,(R u82 Z1316 82),(R u82 Z1316 82)⟩,Z1866⟩,⟨⟨(R u65 Z239 65),Z2678,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z788,Z3641,Z788,Z788⟩,⟨(R u96 Z1421 96),(R Z4022 u23 23),(R u96 Z1421 96),(R u96 Z1421 96)⟩,Z2076⟩,⟨⟨(R (R Z405 u80 80) u104 104),Z2872,(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨(R Z967 u84 84),Z3765,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128),(R Z4043 u27 27),(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128),(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128)⟩,Z2233⟩,⟨⟨(R u79 Z545 79),Z3017,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R (R Z1177 u95 95) u119 119),Z3878,(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨(R u98 (R Z1745 u66 66) 98),Z4120,(R u98 (R Z1745 u66 66) 98),(R u98 (R Z1745 u66 66) 98)⟩,Z2339⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z2370,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u79 Z557 79),Z3113,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u96 Z1210 96),Z3905,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z1791,Z4139,Z1791,Z1791⟩⟩,⟨⟨Z159,(R (R Z2619 u55 55) u59 59),Z159,Z159⟩,⟨(R u79 Z659 79),(R (R Z3201 u61 61) u64 64),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u82 Z1331 82),(R Z3982 u23 23),(R u82 Z1331 82),(R u82 Z1331 82)⟩,(R (R (R Z2005 u104 104) u111 111) u119 119)⟩,⟨⟨(R u79 Z340 79),(R (R Z2722 u55 55) u61 61),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u82 (R u65 Z862 65) 82),Z3733,(R u82 (R u65 Z862 65) 82),(R u82 (R u65 Z862 65) 82)⟩,⟨(R Z1444 u84 84),(R Z4027 u23 23),(R Z1444 u84 84),(R Z1444 u84 84)⟩,(R u98 Z2158 98)⟩,⟨⟨(R u65 Z447 65),(R (R Z2935 u59 59) u61 61),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1065,Z3829,Z1065,Z1065⟩,⟨(R u98 (R u65 Z1692 65) 98),Z4086,(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,Z2275⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z2458 u47 47) u64 64),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z590,(R (R Z3122 u123 123) u128 128),Z590,Z590⟩,⟨(R u96 Z1223 96),Z3912,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z1796,Z4154,Z1796,Z1796⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z2641 u119 119) u123 123),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z719 u80 80),Z3335,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R Z1388 u95 95),Z3996,(R Z1388 u95 95),(R Z1388 u95 95)⟩,(R u40 Z2019 40)⟩,⟨⟨(R u79 Z344 79),Z2755,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u82 Z910 82),Z3758,(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R u96 Z1538 96),(R Z4031 u23 23),(R u96 Z1538 96),(R u96 Z1538 96)⟩,(R (R Z2195 u47 47) u59 59)⟩,⟨⟨Z460,(R Z2962 u123 123),Z460,Z460⟩,⟨(R u82 Z1113 82),Z3861,(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨(R u98 Z1730 98),Z4105,(R u98 Z1730 98),(R u98 Z1730 98)⟩,(R (R Z2300 u47 47) u61 61)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z2512,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z616 u80 80),(R u127 (R u125 Z3153 125) 127),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1265,(R Z3923 u27 27),Z1265,Z1265⟩,(R u98 Z1839 98)⟩,⟨⟨(R u65 Z233 65),Z2652,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),Z3620,(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111)⟩,⟨(R (R Z1393 u95 95) u123 123),(R (R Z4017 u23 23) u27 27),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,(R u40 Z2028 40)⟩,⟨⟨Z385,Z2804,Z385,Z385⟩,⟨Z961,Z3762,Z961,Z961⟩,⟨(R Z1551 u93 93),(R Z4038 u27 27),(R Z1551 u93 93),(R Z1551 u93 93)⟩,Z2223⟩,⟨⟨Z512,Z2978,Z512,Z512⟩,⟨(R u82 Z1120 82),Z3875,(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨(R u98 Z1737 98),Z4112,(R u98 Z1737 98),(R u98 Z1737 98)⟩,Z2329⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u98 (R u82 Z2577 82) 98),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u79 Z645 79),(R u125 (R Z3175 u93 93) 125),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u82 Z1319 82),Z3938,(R u82 Z1319 82),(R u82 Z1319 82)⟩,Z1903⟩,⟨⟨Z289,Z2679,Z289,Z289⟩,⟨Z790,Z3716,Z790,Z790⟩,⟨(R u96 Z1426 96),(R Z4023 u23 23),(R u96 Z1426 96),(R u96 Z1426 96)⟩,Z2112⟩,⟨⟨(R u65 Z434 65),(R (R Z2881 u55 55) u64 64),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u18 Z981 18),Z3784,(R u18 Z981 18),(R u18 Z981 18)⟩,⟨(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128),(R Z4046 u27 27),(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128),(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128)⟩,Z2242⟩,⟨⟨(R u79 Z550 79),Z3086,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R Z1179 u95 95) u119 119),Z3881,(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,⟨Z1746,Z4122,Z1746,Z1746⟩,Z2345⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2371,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z558,Z3117,Z558,Z558⟩,⟨(R u96 Z1216 96),Z3906,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z1792,Z4142,Z1792,Z1792⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),Z2624,(R (R Z190 u66 66) u84 84),(R (R Z190 u66 66) u84 84)⟩,⟨(R Z669 u93 93),Z3317,(R Z669 u93 93),(R Z669 u93 93)⟩,⟨(R u82 Z1332 82),(R Z3984 u27 27),(R u82 Z1332 82),(R u82 Z1332 82)⟩,(R (R (R Z2008 u104 104) u111 111) u119 119)⟩,⟨⟨(R u79 Z341 79),(R u125 Z2743 125),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u82 (R u65 Z864 65) 82),Z3735,(R u82 (R u65 Z864 65) 82),(R u82 (R u65 Z864 65) 82)⟩,⟨(R u31 (R u29 Z1448 29) 31),(R Z4028 u23 23),(R u31 (R u29 Z1448 29) 31),(R u31 (R u29 Z1448 29) 31)⟩,(R u98 Z2161 98)⟩,⟨⟨(R u65 Z449 65),(R u125 Z2945 125),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1074 u93 93),Z3833,(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R u98 (R u65 Z1694 65) 98),Z4090,(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,Z2276⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z2484 u80 80) u111 111) u128 128),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z601,(R Z3123 u128 128),Z601,Z601⟩,⟨(R u96 Z1228 96),Z3914,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u98 Z1827 98),Z4163,(R u98 Z1827 98),(R u98 Z1827 98)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z2642 u119 119) u123 123),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z721 u80 80),Z3439,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R (R Z1389 u95 95) u123 123),Z4000,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,(R u40 Z2020 40)⟩,⟨⟨(R u79 Z346 79),Z2761,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R (R u82 (R Z916 u66 66) 82) u84 84),Z3759,(R (R u82 (R Z916 u66 66) 82) u84 84),(R (R u82 (R Z916 u66 66) 82) u84 84)⟩,⟨(R u96 Z1539 96),(R Z4032 u23 23),(R u96 Z1539 96),(R u96 Z1539 96)⟩,Z2200⟩,⟨⟨Z472,Z2965,Z472,Z472⟩,⟨(R u82 Z1114 82),Z3866,(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨(R u98 Z1732 98),Z4107,(R u98 Z1732 98),(R u98 Z1732 98)⟩,(R u125 Z2310 125)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z2537,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z617 u80 80),(R u127 (R u125 Z3161 125) 127),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1277,Z3929,Z1277,Z1277⟩,(R u98 Z1841 98)⟩,⟨⟨(R u65 Z237 65),Z2664,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),Z3632,(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111)⟩,⟨Z1394,(R Z4020 u23 23),Z1394,Z1394⟩,(R u40 Z2031 40)⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z2805,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z963,Z3763,Z963,Z963⟩,⟨(R u96 Z1643 96),(R Z4039 u27 27),(R u96 Z1643 96),(R u96 Z1643 96)⟩,Z2229⟩,⟨⟨(R u79 Z543 79),Z2995,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1161,Z3876,Z1161,Z1161⟩,⟨(R u98 Z1739 98),Z4115,(R u98 Z1739 98),(R u98 Z1739 98)⟩,Z2332⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u98 (R u82 Z2583 82) 98),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u79 Z646 79),Z3177,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u82 Z1323 82),(R Z3943 u23 23),(R u82 Z1323 82),(R u82 Z1323 82)⟩,(R u34 Z1911 34)⟩,⟨⟨(R u79 Z328 79),(R Z2696 u84 84),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z792,Z3718,Z792,Z792⟩,⟨(R u96 Z1427 96),(R Z4024 u23 23),(R u96 Z1427 96),(R u96 Z1427 96)⟩,(R u98 Z2145 98)⟩,⟨⟨(R u65 Z437 65),(R (R (R Z2906 u104 104) u119 119) u128 128),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u29 Z1032 29),Z3789,(R u29 Z1032 29),(R u29 Z1032 29)⟩,⟨(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),(R Z4048 u27 27),(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128)⟩,Z2255⟩,⟨⟨(R u79 Z551 79),(R (R Z3094 u59 59) u64 64),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R Z1180 u95 95) u119 119),Z3899,(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,⟨Z1763,Z4129,Z1763,Z1763⟩,Z2357⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2380,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z562,(R (R Z3119 u123 123) u128 128),Z562,Z562⟩,⟨(R u96 Z1217 96),Z3909,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z1794,Z4145,Z1794,Z1794⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),Z2630,(R (R Z191 u66 66) u84 84),(R (R Z191 u66 66) u84 84)⟩,⟨Z703,Z3328,Z703,Z703⟩,⟨Z1370,Z3992,Z1370,Z1370⟩,(R (R (R Z2009 u104 104) u111 111) u119 119)⟩,⟨⟨Z342,(R u125 Z2746 125),Z342,Z342⟩,⟨(R u82 (R u65 Z866 65) 82),Z3737,(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,⟨Z1500,(R Z4029 u23 23),Z1500,Z1500⟩,(R (R Z2191 u47 47) u59 59)⟩,⟨⟨(R u65 Z450 65),Z2948,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u82 Z1103 82),Z3858,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R u98 (R u65 Z1695 65) 98),Z4095,(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,(R (R Z2297 u47 47) u61 61)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R (R Z2485 u80 80) u104 104) u111 111) u128 128),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z612 u80 80),(R u127 (R u125 Z3151 125) 127),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R Z1231 u84 84),Z3916,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u98 Z1828 98),Z4164,(R u98 Z1828 98),(R u98 Z1828 98)⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z2646 u119 119) u123 123),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u79 Z761 79),Z3495,(R u79 Z761 79),(R u79 Z761 79)⟩,⟨(R (R Z1390 u95 95) u123 123),Z4009,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,(R u40 Z2021 40)⟩,⟨⟨Z349,Z2767,Z349,Z349⟩,⟨Z917,Z3760,Z917,Z917⟩,⟨(R u96 Z1540 96),(R Z4033 u23 23),(R u96 Z1540 96),(R u96 Z1540 96)⟩,(R (R Z2219 u111 111) u123 123)⟩,⟨⟨(R Z509 u66 66),Z2966,(R Z509 u66 66),(R Z509 u66 66)⟩,⟨(R u82 Z1115 82),Z3873,(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R u98 Z1735 98),Z4108,(R u98 Z1735 98),(R u98 Z1735 98)⟩,(R u125 Z2312 125)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z2539,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z618,(R u127 (R u125 Z3162 125) 127),Z618,Z618⟩,⟨(R Z1286 u93 93),Z3931,(R Z1286 u93 93),(R Z1286 u93 93)⟩,Z1852⟩,⟨⟨(R u65 Z238 65),Z2665,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z3639,(R (R (R u79 Z776 79) u95 95) u111 111),(R (R (R u79 Z776 79) u95 95) u111 111)⟩,⟨Z1414,(R Z4021 u23 23),Z1414,Z1414⟩,Z2064⟩,⟨⟨(R (R Z403 u80 80) u104 104),Z2859,(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨(R Z966 u84 84),Z3764,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u96 (R (R Z1653 u80 80) u95 95) 96),(R Z4041 u27 27),(R u96 (R (R Z1653 u80 80) u95 95) 96),(R u96 (R (R Z1653 u80 80) u95 95) 96)⟩,Z2230⟩,⟨⟨(R u79 Z544 79),Z3016,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R Z1176 u95 95),Z3877,(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨(R u98 Z1742 98),Z4117,(R u98 Z1742 98),(R u98 Z1742 98)⟩,Z2333⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u98 (R u82 Z2586 82) 98),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u79 Z648 79),(R (R Z3198 u61 61) u64 64),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u82 Z1325 82),Z3957,(R u82 Z1325 82),(R u82 Z1325 82)⟩,(R u98 Z1936 98)⟩,⟨⟨(R u79 Z334 79),(R Z2697 u84 84),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u18 (R u1 Z840 1) 18),Z3721,(R u18 (R u1 Z840 1) 18),(R u18 (R u1 Z840 1) 18)⟩,⟨(R u96 Z1432 96),(R Z4025 u23 23),(R u96 Z1432 96),(R u96 Z1432 96)⟩,(R u98 Z2152 98)⟩,⟨⟨(R u65 Z443 65),(R (R (R Z2909 u104 104) u119 119) u128 128),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1052,Z3801,Z1052,Z1052⟩,⟨(R u34 (R u1 Z1669 1) 34),Z4080,(R u34 (R u1 Z1669 1) 34),(R u34 (R u1 Z1669 1) 34)⟩,Z2271⟩,⟨⟨(R u79 Z555 79),(R (R Z3096 u59 59) u64 64),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R Z1181 u95 95) u119 119),(R Z3900 u23 23),(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨Z1778,Z4135,Z1778,Z1778⟩,Z2358⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p390173 ok390173)
