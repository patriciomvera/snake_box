import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1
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
private def s2568064 : Store4 := (node (node (node (node (node (lf 90119) (lf 102816619585683) (lf 139103053766813) (lf 117657408552976)) (node (lf 792713258540826760) (lf 8389107757) (lf 13429788193594314162220) (lf 126457662455886)) (node (lf 1269911) (lf 981897982156300426) (lf 1056863) (lf 1269911)) (node (lf 129204361715851) (lf 48934106587159) (lf 3211591) (lf 129204361715851))) (node (node (lf 11208351879) (lf 9002857885867424759956) (lf 6510321753) (lf 128653061865496)) (node (lf 954862087519248530) (lf 175930450870320) (lf 16175169712) (lf 128657491050586)) (node (lf 1482921) (lf 13893189830) (lf 3482023) (lf 1482921)) (node (lf 11879686285) (lf 53332287348809) (lf 3318163) (lf 11879686285))) (node (node (lf 10403029131) (lf 3825639449) (lf 15638257891) (lf 100067235512366)) (node (lf 14429905047) (lf 113812943986823) (lf 133605898215603) (lf 133056611369066)) (node (lf 819750800968704134) (lf 63227757764691) (lf 3162411) (lf 819750800968704134)) (node (lf 96768768688270) (lf 12765570287955625000986) (lf 3506539) (lf 96768768688270))) (node (node (lf 9731956875) (lf 846779546229620890) (lf 1630362445917470762) (lf 131953610063926)) (node (lf 120407060603019) (lf 15638143177) (lf 1892535) (lf 120407060603019)) (node (lf 15637749897) (lf 5973385299) (lf 3391803) (lf 15637749897)) (node (lf 132503030849705) (lf 68725987057755) (lf 3391869) (lf 132503030849705)))) (node (node (node (lf 1204363) (lf 1089973376486105234) (lf 139103053717661) (lf 128652524994576)) (node (lf 12013707411) (lf 139100906021045) (lf 139104127639757) (lf 1687630)) (node (lf 1286297) (lf 630859) (lf 1056893) (lf 1286297)) (node (lf 1053937981860438154) (lf 12617996332616565440534) (lf 3490127) (lf 1053937981860438154))) (node (node (lf 13356032135) (lf 1396146674501828630) (lf 1859683) (lf 100066027552796)) (node (lf 47832447000599) (lf 1679561) (lf 64329148424243) (lf 138553095848026)) (node (lf 56628003282983) (lf 113813011087502) (lf 3162383) (lf 56628003282983)) (node (lf 26941189349415) (lf 123709622509781) (lf 3514795) (lf 26941189349415))) (node (node (lf 11476885643) (lf 101717040758936) (lf 1908841) (lf 123156980039726)) (node (lf 10330573028832560988180) (lf 127007486173319) (lf 68727329415221) (lf 1966192)) (node (lf 3288670247) (lf 50033618214931) (lf 3408175) (lf 3288670247)) (node (lf 3288719405) (lf 121510733439179) (lf 3285391) (lf 3288719405))) (node (node (lf 96216999387271) (lf 846779546229620890) (lf 129207851638955) (lf 113262180548666)) (node (lf 12550627467) (lf 50033081294923) (lf 68727329366109) (lf 12550627467)) (node (lf 32438747488267) (lf 5973385237) (lf 3375425) (lf 32438747488267)) (node (lf 797232803100295312) (lf 68725718605853) (lf 3383707) (lf 797232803100295312)))) (node (node (node (lf 2617368583) (lf 3825639445) (lf 9298167940976408625308) (lf 138548129792016)) (node (lf 12013756563) (lf 139100905971869) (lf 1080994218401956012) (lf 126458199326806)) (node (lf 1843353) (lf 630797) (lf 3187075) (lf 1843353)) (node (lf 4094009387) (lf 119311441649815) (lf 3490135) (lf 4094009387))) (node (node (lf 92918464454791) (lf 12282388647) (lf 15705358563) (lf 119857237147676)) (node (lf 118207768879251) (lf 1630279) (lf 1666395090623021106) (lf 133055940280416)) (node (lf 10847144907794660253702) (lf 5302198289) (lf 3490077) (lf 10847144907794660253702)) (node (lf 1360113478899384334) (lf 119311441666201) (lf 3457383) (lf 1360113478899384334))) (node (node (lf 86321394720907) (lf 32439015923739) (lf 132506789404841) (lf 138550143057966)) (node (lf 1269787) (lf 1035945575462789254) (lf 139104664576181) (lf 2064508)) (node (lf 7046832169) (lf 133605361361107) (lf 3277107) (lf 7046832169)) (node (lf 3288702993) (lf 120960977617098) (lf 3506547) (lf 3288702993))) (node (node (lf 13892706443) (lf 4094124077) (lf 129758144315562) (lf 126456320278586)) (node (lf 120409073868939) (lf 50033081278475) (lf 139104664527069) (lf 120409073868939)) (node (lf 10994736874783114616842) (lf 14295916693) (lf 3506497) (lf 10994736874783114616842)) (node (lf 63225878454323) (lf 53332555702301) (lf 3506559) (lf 63225878454323)))) (node (node (node (lf 9597689991) (lf 16443154611) (lf 6376087639) (lf 113259898847256)) (node (lf 1220629) (lf 4094107697) (lf 62129722695729) (lf 1753174)) (node (lf 123155772539024) (lf 1062970472097464460) (lf 3293443) (lf 123155772539024)) (node (lf 11879686315) (lf 14430036119) (lf 3440987) (lf 11879686315))) (node (node (lf 1138699) (lf 1515577) (lf 1612345848116297798) (lf 131951865233436)) (node (lf 12282159251) (lf 56630687883271) (lf 134706483716275) (lf 133056342933606)) (node (lf 100616656707719) (lf 7584096329) (lf 3260709) (lf 100616656707719)) (node (lf 97318524477583) (lf 977398781112287384) (lf 3342697) (lf 97318524477583))) (node (node (lf 43431850270731) (lf 1414162721943142426) (lf 131957033582760) (lf 119858981978166)) (node (lf 12550643867) (lf 729161) (lf 1990887) (lf 12550643867)) (node (lf 15637749927) (lf 981902380739747986) (lf 3473719) (lf 15637749927)) (node (lf 7583703057) (lf 120410617757850) (lf 3252619) (lf 7583703057))) (node (node (lf 113811198697607) (lf 68723570860077) (lf 62129722712109) (lf 138550948364346)) (node (lf 10478164998020038606860) (lf 129207314800843) (lf 139104597409980) (lf 10478164998020038606860)) (node (lf 102815948431499) (lf 16443482325) (lf 3227973) (lf 102815948431499)) (node (lf 11289920815357093109778) (lf 139103322218715) (lf 95667175669776) (lf 11289920815357093109778))))) (node (node (node (node (lf 141838208024582) (lf 133603213631667) (lf 139103322218709) (lf 119856431841296)) (node (lf 1204243) (lf 8389107741) (lf 139104396091627) (lf 128656685744206)) (node (lf 1269903) (lf 1053955576194228362) (lf 25636634718) (lf 1269903)) (node (lf 129205167022219) (lf 12617996333166656897094) (lf 3260743) (lf 129205167022219))) (node (node (lf 13355835527) (lf 1499191) (lf 12987084341976450695256) (lf 131951596797976)) (node (lf 1237015) (lf 175930450837552) (lf 16175136944) (lf 131956025983066)) (node (lf 1482925) (lf 113813011087502) (lf 3514795) (lf 1482925)) (node (lf 15906250925) (lf 53332287348761) (lf 3375457) (lf 15906250925))) (node (node (lf 10403045515) (lf 3825541145) (lf 15504007367) (lf 113261375242286)) (node (lf 7896026202252887867526) (lf 118210990497927) (lf 1099011914909499570) (lf 1917034)) (node (lf 1035923583082487942) (lf 63228026200147) (lf 3244331) (lf 1035923583082487942)) (node (lf 96768768655502) (lf 12765570287955624935450) (lf 3178861) (lf 96768768655502))) (node (node (lf 96216999387275) (lf 103366643826858) (lf 1630362445917274154) (lf 133053121708086)) (node (lf 120409073885339) (lf 14564270217) (lf 1761463) (lf 120409073885339)) (node (lf 1400875) (lf 7852433491) (lf 3473723) (lf 1400875)) (node (lf 132503030849681) (lf 53332555816989) (lf 3416479) (lf 132503030849681)))) (node (node (node (lf 9799024774) (lf 3825639475) (lf 139103053652125) (lf 131951059927056)) (node (lf 10403111059) (lf 103916399599773) (lf 139104127639725) (lf 138552290541646)) (node (lf 1286289) (lf 7315497035) (lf 1056881) (lf 1286289)) (node (lf 1053944578930204810) (lf 119311441748167) (lf 3408215) (lf 1053944578930204810))) (node (node (lf 7305658333200028598407) (lf 1396146674501730326) (lf 63229100089443) (lf 102265050841116)) (node (lf 47832446984199) (lf 1745097) (lf 1666395641519816786) (lf 126458870415456)) (node (lf 56628540153895) (lf 6510207053) (lf 3277079) (lf 56628540153895)) (node (lf 26941189349391) (lf 119311441764505) (lf 3162467) (lf 26941189349391))) (node (node (lf 13624369291) (lf 1531963) (lf 62129454243881) (lf 126455514972206)) (node (lf 10330573028832560988168) (lf 1035945575865450695) (lf 1675403390463148084) (lf 138554572243056)) (node (lf 3825541159) (lf 63227757748243) (lf 3440943) (lf 3825541159)) (node (lf 3288719401) (lf 121510733439131) (lf 3482023) (lf 3288719401))) (node (node (lf 11745239183) (lf 102816283967642) (lf 129758144512202) (lf 117660227125306)) (node (lf 14698111115) (lf 58829174317131) (lf 14020102025498824900668) (lf 14698111115)) (node (lf 58827831894059) (lf 14564368595) (lf 3408193) (lf 58827831894059)) (node (lf 1080961228892078224) (lf 68725987057749) (lf 3408255) (lf 1080961228892078224)))) (node (node (node (lf 4764852231) (lf 12416622771) (lf 6510338139) (lf 95667712540696)) (node (lf 14161240211) (lf 139100905906333) (lf 1135037413930401964) (lf 128657222615126)) (node (lf 1843345) (lf 14832738507) (lf 3195139) (lf 1843345)) (node (lf 7315234859) (lf 14430134471) (lf 3539287) (lf 7315234859))) (node (node (lf 110511187370119) (lf 12282388631) (lf 16242229475) (lf 123155772080156)) (node (lf 10268893319) (lf 56630687899719) (lf 16443662563) (lf 1835104)) (node (lf 100617059377319) (lf 7584096335) (lf 3522845) (lf 100617059377319)) (node (lf 1360112928808026126) (lf 123709622493337) (lf 3506535) (lf 1360112928808026126))) (node (node (lf 774704907479523466) (lf 1414163272303001642) (lf 128108608430249) (lf 102266795671606)) (node (lf 50031738724379) (lf 1646665) (lf 138554908754100) (lf 50031738724379)) (node (lf 7046897705) (lf 120410819158163) (lf 3359031) (lf 7046897705)) (node (lf 7583703085) (lf 990912328639266970) (lf 3277173) (lf 7583703085))) (node (node (lf 113811198697611) (lf 4094124061) (lf 129207784521898) (lf 128655343566906)) (node (lf 8043618171440365453450) (lf 120410416455883) (lf 139104664395965) (lf 8043618171440365453450)) (node (lf 102816082665643) (lf 14832836821) (lf 3522881) (lf 102816082665643)) (node (lf 63225475784723) (lf 68725987057693) (lf 3539327) (lf 63225475784723)))) (node (node (node (lf 11208302727) (lf 12685090997) (lf 6376087631) (lf 117657945423896)) (node (lf 15944596496403) (lf 175925887434800) (lf 7584194609) (lf 138552827412566)) (node (lf 368681) (lf 1695823) (lf 3350935) (lf 368681)) (node (lf 12684992683) (lf 972895731106496662) (lf 3473755) (lf 12684992683))) (node (node (lf 2885804043) (lf 3825655861) (lf 1612345848116297766) (lf 133051376877596)) (node (lf 14429642899) (lf 12027664488512367419398) (lf 134706483585203) (lf 1884262)) (node (lf 100617059360903) (lf 7584096273) (lf 3309861) (lf 100617059360903)) (node (lf 96218744414351) (lf 1794139) (lf 3359083) (lf 96218744414351))) (node (node (lf 43431850270727) (lf 103916399648923) (lf 128108541313192) (lf 123157516910646)) (node (lf 14698127515) (lf 14564270279) (lf 1990871) (lf 14698127515)) (node (lf 12416589993) (lf 1089988771796639890) (lf 3506487) (lf 12416589993)) (node (lf 97318524526737) (lf 1810525) (lf 3449251) (lf 97318524526737))) (node (node (lf 13892968591) (lf 68723570860061) (lf 68726792478797) (lf 117661569302606)) (node (lf 12684861595) (lf 120410416439435) (lf 139104597278908) (lf 12684861595)) (node (lf 129205167038635) (lf 9003002018649834406036) (lf 3293509) (lf 129205167038635)) (node (lf 102816619602099) (lf 123709890977949) (lf 100065222246416) (lf 102816619602099))))) (node (node (node (node (lf 1138823) (lf 133603213598867) (lf 139103322218701) (lf 123154966773776)) (node (lf 1812127763) (lf 95509714816837451367415836) (lf 132507057873101) (lf 131955220676686)) (node (lf 1237135) (lf 1053962173263995018) (lf 8658067569) (lf 1237135)) (node (lf 837765199746654346) (lf 12617996333166656897046) (lf 3408207) (lf 837765199746654346))) (node (node (lf 11208417415) (lf 31339772796967) (lf 15101305049) (lf 1245208)) (node (lf 30238247673875) (lf 1441222253529727024) (lf 1990771) (lf 133055537627226)) (node (lf 12081004712) (lf 13893189774) (lf 3547567) (lf 12081004712)) (node (lf 15906349229) (lf 53332287332377) (lf 3440993) (lf 15906349229))) (node (node (lf 11476787339) (lf 101717107974297) (lf 15504007335) (lf 117659421818926)) (node (lf 1253401) (lf 127008023109831) (lf 2007157) (lf 138554169589866)) (node (lf 1035927981128999046) (lf 63227623530515) (lf 3309867) (lf 1035927981128999046)) (node (lf 96218677297294) (lf 12765561280206010400794) (lf 3244397) (lf 96218677297294))) (node (node (lf 113809185431691) (lf 103366643826842) (lf 1630361895557480490) (lf 1490998)) (node (lf 12550627475) (lf 1044953874296258696) (lf 133056343752886) (lf 12550627475)) (node (lf 32438747504683) (lf 5704933397) (lf 3522875) (lf 32438747504683)) (node (lf 132503030833297) (lf 51133398294557) (lf 3539325) (lf 132503030833297)))) (node (node (node (lf 1105927) (lf 4094074931) (lf 8265136760400524181660) (lf 133050571571216)) (node (lf 12013723795) (lf 139100906021037) (lf 139104396091597) (lf 119861129461846)) (node (lf 1843357) (lf 761933) (lf 1056865) (lf 1843357)) (node (lf 1417261) (lf 14564384979) (lf 3424599) (lf 1417261))) (node (node (lf 13745036271623) (lf 1396146124410372118) (lf 194620672491619) (lf 113260167282716)) (node (lf 10256777027746147745798) (lf 1745101) (lf 1666395641519816754) (lf 128657893703776)) (node (lf 56628540203047) (lf 5302231057) (lf 3375385) (lf 56628540203047)) (node (lf 1360113478899417126) (lf 123709622509769) (lf 3359079) (lf 1360113478899417126))) (node (node (lf 13624500363) (lf 33539064487979) (lf 1621357445551554600) (lf 131953073193006)) (node (lf 10330573028832560971784) (lf 963883583378350214) (lf 1675407238955171892) (lf 1982578)) (node (lf 7046766631) (lf 63228026183699) (lf 3457327) (lf 7046766631)) (node (lf 3288719377) (lf 121510733373595) (lf 3391859) (lf 3288719377))) (node (node (lf 13892722831) (lf 1548349) (lf 129758144512170) (lf 119859250413626)) (node (lf 14698373275) (lf 58829040082955) (lf 14020102025498824769596) (lf 14698373275)) (node (lf 58827026554891) (lf 14832804051) (lf 3440961) (lf 58827026554891)) (node (lf 1466419) (lf 53332555767837) (lf 3441023) (lf 1466419)))) (node (node (node (lf 2617434119) (lf 12685058227) (lf 6510338135) (lf 100065759117336)) (node (lf 14161436819) (lf 851282596235411612) (lf 1135039063399170220) (lf 131955757547606)) (node (lf 15100780697) (lf 15906480331) (lf 3219847) (lf 15100780697)) (node (lf 3288702989) (lf 118211661586583) (lf 3359067) (lf 3288702989))) (node (node (lf 900812294115631238) (lf 12282290327) (lf 16242262243) (lf 126454307012636)) (node (lf 12282175639) (lf 56630687948871) (lf 16443662547) (lf 138553498501216)) (node (lf 96218610196615) (lf 6510206993) (lf 3178789) (lf 96218610196615)) (node (lf 97318524510375) (lf 123709622395033) (lf 3539303) (lf 97318524510375))) (node (node (lf 918828892453707914) (lf 1414163272303001626) (lf 132506789159081) (lf 113261912113206)) (node (lf 10537361555) (lf 598087) (lf 134706416484532) (lf 10537361555)) (node (lf 7046766601) (lf 120410953375891) (lf 3408183) (lf 7046766601)) (node (lf 3288670225) (lf 120960977617050) (lf 3309941) (lf 3288670225))) (node (node (lf 11745222791) (lf 8389107771) (lf 1941613) (lf 131953878499386)) (node (lf 1286173) (lf 129206509478091) (lf 139104127525053) (lf 1286173)) (node (lf 96218878664843) (lf 16443449557) (lf 3547567) (lf 96218878664843)) (node (lf 63225878470707) (lf 123709890978005) (lf 83572547584016) (lf 63225878470707)))) (node (node (node (lf 13355786375) (lf 16443187381) (lf 6376054863) (lf 119856968712216)) (node (lf 46731190542357) (lf 1441222253529727024) (lf 16175169768) (lf 123159932829786)) (node (lf 160532187676712) (lf 12322848423038629232654) (lf 3416479) (lf 160532187676712)) (node (lf 15906218155) (lf 1777753) (lf 3490139) (lf 15906218155))) (node (node (lf 5033287691) (lf 3825655849) (lf 1612345848116068390) (lf 1277980)) (node (lf 12282159239) (lf 118211393167559) (lf 16309313747) (lf 138553901154406)) (node (lf 127005875364007) (lf 1728595) (lf 3326245) (lf 127005875364007)) (node (lf 792729753094504590) (lf 50033349713947) (lf 3391851) (lf 792729753094504590))) (node (node (lf 43433863553039) (lf 103916399583387) (lf 1925227) (lf 126456051843126)) (node (lf 120407060603027) (lf 15638012103) (lf 1990839) (lf 120407060603027)) (node (lf 15637815465) (lf 1089990970819895442) (lf 3522871) (lf 15637815465)) (node (lf 132503030849709) (lf 53332555817045) (lf 3187075) (lf 132503030849709))) (node (node (lf 7600842263877932630150) (lf 4094074909) (lf 68726792478765) (lf 119860592590926)) (node (lf 14832345243) (lf 129206509461643) (lf 139104060407996) (lf 14832345243)) (node (lf 102816082649227) (lf 1761367) (lf 3342661) (lf 102816082649227)) (node (lf 102816485367955) (lf 139103053766869) (lf 102264245534736) (lf 102816485367955))))) (node (node (node (node (lf 1204359) (lf 1089971177462849682) (lf 139103322218653) (lf 126453501706256)) (node (lf 3422740499) (lf 103916399665309) (lf 132507057873069) (lf 133054732320846)) (node (lf 10335993998) (lf 1679437) (lf 8658067553) (lf 10335993998)) (node (lf 1053944579064430763) (lf 12617996333166656798742) (lf 3457359) (lf 1053944579064430763))) (node (node (lf 13355901063) (lf 1396146674501828646) (lf 15101296856) (lf 138548666662936)) (node (lf 30238247673863) (lf 178126521466952) (lf 64329148555315) (lf 1785946)) (node (lf 1368103) (lf 13893157006) (lf 3383707) (lf 1368103)) (node (lf 1433647) (lf 53332287234073) (lf 3490145) (lf 1433647))) (node (node (lf 13624270987) (lf 101717040857240) (lf 1044962122311188646) (lf 119858445107246)) (node (lf 31337759301653) (lf 118211393151111) (lf 68727329415253) (lf 133057014022256)) (node (lf 1384489) (lf 63228026216531) (lf 3359023) (lf 1384489)) (node (lf 1450033) (lf 12765570287405265141786) (lf 3342701) (lf 1450033))) (node (node (lf 9731956871) (lf 103366643761306) (lf 130307900137643) (lf 138550679928886)) (node (lf 14698111123) (lf 1663051) (lf 2072701) (lf 14698111123)) (node (lf 58827026571307) (lf 7852466261) (lf 3277117) (lf 58827026571307)) (node (lf 132503030800529) (lf 51133398229021) (lf 3359103) (lf 132503030800529)))) (node (node (node (lf 1543626759) (lf 4094107701) (lf 9298154428528259072156) (lf 1179664)) (node (lf 14161207443) (lf 139100906021021) (lf 139104396091565) (lf 123159664394326)) (node (lf 1253521) (lf 893005) (lf 3162371) (lf 1253521)) (node (lf 3288703019) (lf 14564384967) (lf 3473751) (lf 3288703019))) (node (node (lf 40133852274697) (lf 100617327796375) (lf 133606435250403) (lf 117658213859356)) (node (lf 10268893331) (lf 14228750536) (lf 1666395641519685682) (lf 131956428636256)) (node (lf 56628003266567) (lf 6510207049) (lf 3424537) (lf 56628003266567)) (node (lf 1360113478899417102) (lf 123709622509721) (lf 3424615) (lf 1360113478899417102))) (node (node (lf 7453250302387237781643) (lf 33539064422427) (lf 132506789404873) (lf 1425454)) (node (lf 7969822186296669536392) (lf 1035941177416278150) (lf 139104664576213) (lf 138554706460786)) (node (lf 3825606697) (lf 120410953392339) (lf 3522863) (lf 3825606697)) (node (lf 7583703087) (lf 120410684874907) (lf 3424627) (lf 7583703087))) (node (node (lf 11745222795) (lf 4094124085) (lf 1062978719843958954) (lf 123157785346106)) (node (lf 120409073868947) (lf 58829979639883) (lf 14020102025498287898684) (lf 120409073868947)) (node (lf 10994520702001000833034) (lf 16443416787) (lf 3473729) (lf 10994520702001000833034)) (node (lf 63225610018867) (lf 68725987057741) (lf 3473791) (lf 63225610018867)))) (node (node (node (lf 4764917767) (lf 12148170901) (lf 6510338127) (lf 102264782405656)) (node (lf 7748434236364146507923) (lf 1135011022027194524) (lf 1974385) (lf 133055269191766)) (node (lf 15100747921) (lf 15906611405) (lf 3285391) (lf 15100747921)) (node (lf 7315267629) (lf 14430134423) (lf 3391835) (lf 7315267629))) (node (node (lf 900812294652559497) (lf 828762948696850582) (lf 1892455) (lf 128653330300956)) (node (lf 14429659287) (lf 56630151012359) (lf 16443662515) (lf 131956831289446)) (node (lf 127005338443943) (lf 7583948817) (lf 3227941) (lf 127005338443943)) (node (lf 97318524510351) (lf 1008925627905638600) (lf 3178857) (lf 97318524510351))) (node (node (lf 1171471) (lf 1414163272302936090) (lf 131957033582792) (lf 117659958689846)) (node (lf 10537361547) (lf 7047028807) (lf 138554908508340) (lf 10537361547)) (node (lf 11879653543) (lf 133605361344659) (lf 3424567) (lf 11879653543)) (node (lf 7583703081) (lf 120960977551514) (lf 3342709) (lf 7583703081))) (node (node (lf 13892706439) (lf 33539064504349) (lf 68727060930667) (lf 1523770)) (node (lf 10478164998020038606868) (lf 129207314784459) (lf 139104597410012) (lf 10478164998020038606868)) (node (lf 129204361732267) (lf 14564368533) (lf 3178821) (lf 129204361732267)) (node (lf 63225610002451) (lf 123709890977997) (lf 85771570872336) (lf 63225610002451)))) (node (node (node (lf 10134610055) (lf 16443220149) (lf 1843297) (lf 126454038577176)) (node (lf 810733705035423890) (lf 175930450870328) (lf 132506990739632) (lf 126458467762266)) (node (lf 1417385) (lf 113813078204559) (lf 3449251) (lf 1417385)) (node (lf 12685025453) (lf 53332287348821) (lf 3539291) (lf 12685025453))) (node (node (lf 2885902347) (lf 3825655833) (lf 1612345298024710182) (lf 138548935098396)) (node (lf 14429642887) (lf 127007486189767) (lf 16309313715) (lf 131957099724906)) (node (lf 127005338427527) (lf 50033618231379) (lf 3162407) (lf 127005338427527)) (node (lf 96768768688294) (lf 12765570287955625001034) (lf 3457387) (lf 96768768688294))) (node (node (lf 9961593089371192508422) (lf 102816351084699) (lf 1630362445917470794) (lf 128655075131446)) (node (lf 102814874558603) (lf 13490512009) (lf 1892567) (lf 102814874558603)) (node (lf 15637881001) (lf 1089990970954113170) (lf 3359035) (lf 15637881001)) (node (lf 97318524493969) (lf 53332555817037) (lf 3375485) (lf 97318524493969))) (node (node (lf 11879456911) (lf 8389107765) (lf 13429734148749316948012) (lf 123159127523406)) (node (lf 14832607389) (lf 129207314768011) (lf 1139544861982818492) (lf 14832607389)) (node (lf 129205167055019) (lf 48934106587207) (lf 3162439) (lf 129205167055019)) (node (lf 133603213615283) (lf 139103053766861) (lf 113259361976336) (lf 133603213615283))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b4e0ec81cf0bf1 0x1acc36ac3330d11 0x16b236cc6c90daf 0x176c2a546db8bd2) (w 0x1b7e02283248dbb 0x15ca370c5e90ad1 0xec415745738a4a 0x1b8e2f485468763)) (q (w 0x140a2d2c5db0b49 0x179a372c5270bce 0x1b9e28185a30bd2 0x14ea374c5e90abd) (w 0x1bae08e857b0b42 0x14842d846ed854e 0x151a378c43f0ddf 0xbe41e846f38dc2))) (q (q (w 0x1bde02183248deb 0x71237cc2fb07ae 0x4b40d646fb82fe 0x1bfe19d860e8dfb) (w 0xa8a380c021064d 0xf8c31c4703839e 0x17c428146398d46 0x1c16139863c8be3)) (q (w 0x1a32383c2b1064d 0x1a72384c413082a 0x1c26384868f0832 0x2a385c16b035d) (w 0x304083470d840a 0x66c0ce84f88e1f 0x1c4e37485688e23 0x11aa38ac4830939)))) (q (q (q (w 0x16a42d347178906 0x161a2b8c5710b4f 0x16a42c445878b96 0x1c6628f85568b13) (w 0x1c6e2f085e30ad5 0x37606e80e10015 0x1582070c5e90b29 0x3842ef45958bc6)) (q (w 0x1c7e1aa800a8e3b 0xaba2f6c5ed0a05 0xec2390c4050806 0x1ec33e43ab8756) (w 0x1c433e43b18c8e 0x14842a646478016 0x15be2b781b10e47 0x1c9600580710cfd))) (q (q (w 0x105433d80710015 0x107434747278e4a 0x1c9e3938729882e 0x1922395c6e30bbd) (w 0xf62396c67f00f6 0x1ec322471f8e3e 0x1cbe39684150cf6 0x1cc607380eb0015)) (q (w 0x1cce35a84130d51 0x15a439ac5e90aa5 0x156a39cc22b0e6f 0x176c2c645238a46) (w 0x15342e585ee8e77 0x1cf60d8854d8a06 0x6c42a7c5250a9d 0xffc157473f8b26))))) (q (q (q (q (w 0x17862f185e08e83 0x7023a1c07b020d 0x145c2a8474580f6 0x14f20fcc53903f2) (w 0x1baa28dc11d0a36 0xf52108c2a70422 0x15c4150453d811e 0x15c607681068aa3)) (q (w 0x1bae33784150cd5 0x1d1e038806f0c85 0x3a43a4c0e50015 0x1d3603781068e97) (w 0x10bc236474f81d2 0x1d462b782a0885f 0x165a3a9c0e70015 0x1d562c585978bc6))) (q (q (w 0x12823abc721084d 0x14343594759891a 0x1b7636e85568eb7 0x1a7a3aec13d0389) (w 0x18fa3afc6b9068e 0x179a3b0c27504e6 0x179e28182a10dc2 0x9cc31a46e18506)) (q (w 0xa0c36247638ce2 0xb8425147658c6e 0x1ad41f4869c8ecf 0x17a42dd47698c66) (w 0x17a616483268b77 0x91e1248121048d 0xa8a124c1cd0545 0x15be28081cd0ade)))) (q (q (q (w 0x1054359476b825a 0x173e2ed85ce8edb 0x128a3b7c4750941 0x116c251477182be) (w 0x128424982a90ee7 0xc9a3b8c7710eeb 0xc4c1814777858e 0x1ec3bcc3d507b2)) (q (w 0x9923bdc1a70762 0x1db434c477d8402 0x1e060ad81e88eff 0x1b4096856f0c05) (w 0x105c209867d0762 0x1dc005478380ae 0x13b438d829e8f0b 0x1e1e20b86888e37))) (q (q (w 0xbcc18f83ab0735 0x2c61aa80b107b2 0xeae190839307b1 0x2a3c4c2c70651) (w 0xbec3c5c0bf0176 0x2a3c6c3d9020e 0x1e3e07380eb0eee 0x1e4634a84db0d8d)) (q (w 0x183630684db0c01 0x1ae626f84db0d71 0x1ae434884d90d2d 0x1e4e01383268d73) (w 0x1e56109821b04c9 0x1e3608383970f19 0x15a414f478f8f1e 0xa7c38982548f2f)))))) (q (q (q (q (q (w 0x6cc36e82268f33 0x180236ec1f502d6 0x6223cdc06d0ade 0x994135879d8336) (w 0x1c403b874b0f3f 0x9ac022879c8f43 0x106c34e479d84ca 0x1e8407687a38cfe)) (q (w 0x177428747a58f3a 0x47400185350f4f 0x1eae0b3816d0f53 0x1ac436e87a50cdd) (w 0x1e960f681a700ae 0x1eb608e84790899 0x131c25583650199 0x46c0aa844b0902))) (q (q (w 0xbb415383a50f5a 0x2b40b6846108ca 0x170c289852b0006 0x145c29a85770b6e) (w 0x16042c185110a2a 0xb5c00b82bb0afe 0x16bc115843b087e 0x14b42de85cd0aae)) (q (w 0x152c293851d0a3e 0x105420b85470a92 0x1b42fe40178856 0x19c30140ad8cd2) (w 0x2b413580ed0e96 0x58c2b784170826 0x7dc0f780170366 0x5e0f680570dba)))) (q (q (q (w 0x1a1c036856f0c19 0x1e9420b8415002e 0x1e84339401780ae 0x1b0420b81f50d06) (w 0x7b40d380170d5a 0x10543cd867a802f 0x1acc26d872900ae 0x9b414f4017802e)) (q (w 0x1dc3a58267019b 0x149c2b486890a02 0x1acc20b81630aa6 0x155c28f854b0366) (w 0x46e02b8017044e 0x1a0c036856f0c11 0x2b20aac41700ae 0x5540b5811b0ade))) (q (q (w 0x155c28f854b0366 0x105c02b8017044e 0x178c2e640178d66 0x46e1aa8778815b) (w 0x1d434e800b01ce 0xc6c20d872900de 0x1dea0aac72d0c92 0x1d400580e706aa)) (q (w 0x5b63a383b10c86 0x5b415dc07b0c9d 0x55420984170e5e 0xbb200bc01705db) (w 0x1e8200bc017025a 0x105c33d866b00f6 0x137c35d42ed882a 0x1054289c69906cb))))) (q (q (q (q (w 0x199200bc0170d66 0x1a6400b851589c6 0x15a41244017882a 0x5e00b86b28a2f) (w 0x2c228fc2010f41 0x1dc038800b01ce 0x1a9c34c86890c4a 0x5c296c23f0a57)) (q (w 0x1acc20a84170826 0x152e26d8698802f 0x137434b45578d9a 0x136c331456f8cae) (w 0xa822b7c56f09c6 0x9d42bfc1af0de6 0x8da2c0c501039a 0x5ac2c0458383da))) (q (q (w 0x180428f86eb0b6f 0x1dc03680710016 0x19ec397865700f6 0x5c28a86930d36) (w 0x15c3598417082a 0x14442878002802f 0x144617d83248a1f 0x173605e80b90015)) (q (w 0x183611681f50aad 0x41a324c029064d 0x1e5a29ec0e70a7a 0x198e11585530a4e) (w 0x1522339c1990315 0x14442e646c18bc6 0x1bce20a86988dbb 0x70a3bdc6490389)))) (q (q (q (w 0x1912339c1c50ce6 0x3323cbc6b9025a 0x23429382650ad2 0x9411580c30aa6) (w 0x3360518501024e 0x18923cdc7930015 0x1c4c12b47a1847e 0x140413a829f0f4b)) (q (w 0x1dfc00b878e8f5b 0x19dc0b5864e802f 0x1ac420b86868eff 0x196c20b86548f1f) (w 0x1e1e3c386b28f5f 0x1ec634584170d69 0xf623d9c0ed07a9 0x5c3c347b5809a))) (q (q (w 0x104c20b867c802f 0x104c35347a38f46 0x5c3dcc6b30f6f 0x1eee0fa8258802f) (w 0x15923dec12d0365 0x11d427745258a4a 0x10cc1f9827b08d6 0xb1c164869b0c5e)) (q (w 0x1e1c20a85010652 0x5c07380db0016 0x159620986a7094a 0x1edc3dfc2f90f0d) (w 0x177c00b80490aca 0x11aa2b2c55f0a4e 0x1a243dbc2f90866 0x13bc23a8513086e))))))) (q (q (q (q (q (q (w 0x105c28083f304f6 0x18ba3e0c4a5082a 0x186a3e1c62d0f1a 0x4243d047c5847e) (w 0x1a2c3c6869a8f8f 0x5c3e387c30f82 0x8a43538415082e 0x104c2b281070146)) (q (w 0x157c29385df03ea 0x157e2b0851d0aaa 0x15c1d887bd0d3d 0x105c209852c8acb) (w 0x1eb43d8452d882a 0xbe403b871e8f5b 0x5c29687ad0e3f 0x157c26f8565008a))) (q (q (w 0x58c2b0851d0a92 0x190a296c413082e 0x39c005807500ee 0x137c2b280450a5a) (w 0x158428e85490abe 0x14b6209841702c6 0x614340819d0f6d 0x14b40d381b3025a)) (q (w 0x104c00b84df0aca 0x92c2528163082e 0x15c2b0851d0a92 0x1a22296c55f008a) (w 0x159406886438e3e 0x11437984df0a5a 0x158428e85490abe 0x58c20b8413002e)))) (q (q (q (w 0x1c7c13a87b08a5b 0x2a2afc017008a 0x1c7e1cb85658f6a 0x157c08380bf0176) (w 0x157c13a87328abf 0x157c13a869a8abf 0x14b43dd825301a2 0x14b60b1841503ea)) (q (w 0x110e19084430865 0x3fc208831708d6 0xdb41ad809504ca 0xbe407683d907ae) (w 0x5c384867b0cd6 0x41a07fc415082e 0x5c00480bb0c86 0x129429680ff082e))) (q (q (w 0x41c02286428823 0x14b407f8417002e 0x2fc38f455f894a 0x14b407f84110abe) (w 0x1dc3c44411894a 0x39c334800b05f2 0x5c20880ed0092 0x129429680ff082e)) (q (w 0x14b603b87768823 0x104620984110d4d 0x157e38484e30cb1 0x614005807b0f11) (w 0xeac076804901ce 0x10cc17c846b033a 0x138c26f86550c87 0x1cce03d83248e3f))))) (q (q (q (q (w 0x3fc1258049030a 0x1384219846b033a 0x1c7c33d82f90cae 0x157c20a8417094a) (w 0x1e2600b84130822 0x2405c87430309 0xf641eb836d06b6 0x10cc235819d0f12)) (q (w 0x195c17c824b09c2 0x157c38f867b01fe 0x104c00b84a50822 0x1c9a07fc415082e) (w 0xf641ab832500ee 0xc92208c01705f2 0x1e26005871f80ee 0xbe4208804901ce))) (q (q (w 0x105c00b867b0d2e 0x1a1a208c41501fe 0x5c20884db0c86 0x3fc35c8437082e) (w 0x136c3524411882a 0x3fc20886438e12 0x10cc23940ff8826 0x10fa208c68705f2)) (q (w 0x7142d68645025a 0x177c15880290a4e 0x9ec03b84ef0652 0xf6c375862f0016) (w 0x3b407380db01d6 0x12f423a83d907a2 0xbe423984710852 0x104426d869b0cf6)))) (q (q (q (w 0x1ae42b784370c86 0x105c20980170a02 0x1a22208c0ff082a 0x137c219847305f2) (w 0x3fc20b80170de6 0x104c3538411094a 0x3fe2908558802f 0x1e2c39282fd0651)) (q (w 0xc6c1cc80bf0176 0x12402584728823 0x5e00b86b2897b 0xc922b7c2f90e3d) (w 0xbe41d545ad85f2 0x1a1e19b86ae8757 0x1a5e33f84150cf5 0x1a1235cc33b0bfd))) (q (q (w 0x120c23646f38676 0x1a1e24186868f17 0x1e623d6c7bf0f71 0x1e660fa850104e6) (w 0xa8a3d8c6690c5a 0x120c27b47b58ad2 0x1efe163800a8f6f 0xeac19480eb01ce)) (q (w 0x1a6434483bb0a56 0x8fc3d68417082a 0x145434c452b8d66 0x145629586b3082a) (w 0x10ca295c1030649 0x1ee23e0c4dd09c2 0x1e0c19245158a2a 0x1454209855f0d3e)))))) (q (q (q (q (q (w 0x1eb438484df0f46 0x19bc3cc86328f07 0x2c3a580d50f87 0x40c0248329058e) (w 0x11cc3d1851501a2 0x196c3d684df0866 0x1c2426d86b109c6 0x1dac30247c98f06)) (q (w 0x41c02b872d00da 0x104418d85150f92 0x1aac271865b0f46 0x10463c1870909be) (w 0x1cb63d6844308e5 0x612221c7ad0885 0x11ac24584f504ca 0xd5c04a872d0886))) (q (q (w 0xf641eb83ab0e4e 0x40c038807700f6 0xeae20887ad002e 0xc92221c3fd0e81) (w 0xf621d5c7ad0756 0x1c9e1c982c30e62 0x1ae633f86b90d09 0x1ae420b86870c09)) (q (w 0xb8c01581b50102 0x1540c2800b0736 0x3ac07680e70202 0x122c20083ab07b2) (w 0x11ac15787270906 0x11cc00b83ff07fa 0x104426d84df0866 0xe5c08346878f5a)))) (q (q (q (w 0x104434386b98796 0x145420b87c28d0f 0xeac3c784e30f5e 0x36c07680d109b6) (w 0x10443d6868707ae 0x34407680db0f62 0x1ebc3c7868707ae 0x14543d684e309b6)) (q (w 0x1a5a28ac3ab0822 0x48410346878e52 0x614172826508b2 0x2c15780750032) (w 0xe341aa834f09ea 0x122c24184890726 0x11ac1ec83d7008a 0x1454219810308e6))) (q (q (w 0x1a1c27184df09b6 0x10443d680170756 0x48c26a87108033 0xd3e1ba84d485cb) (w 0xeae14f87370451 0x37620080dd07a9 0x1e741338289040d 0x122607783d48823)) (q (w 0x158c28ac5cb0b7d 0x13f410f84f68b97 0x66c0cf81c08d2f 0x1d060ab81c08e5b) (w 0x7140ab80250289 0x1240e247838382 0x3fc2d8478f8ce6 0xffc39382ae81ff))))) (q (q (q (q (w 0xc943d183d107fa 0x13521c9c393002e 0x16c627e84f7043e 0xf341568727862a) (w 0x6400b87a30606 0x1c9a3d6c04b09b6 0x5c18282ad0626 0x1eb2393c4db0032)) (q (w 0x12c39380e70f7e 0xe4e1cc81070726 0x95a393c1f504a9 0x1eb22e5c4630b96) (w 0x157a3d6c393064e 0xc9c3d1455f8826 0x1e343c347af8726 0x16f23c6c7ad0f5e))) (q (q (w 0xe5c1ec45e38bc6 0xca43c347ad820e 0x1a1a194c3930f1a 0x95a1c9c329064a) (w 0x16fc290856304e6 0x1ebe1b7835a8f1b 0xbec3d8c08d0f35 0xafc19347bf820e)) (q (w 0xbec3d882648f87 0x1c241c980ed020e 0x1efa3d8c3290d0e 0x1a1c384839301da) (w 0x2bc00547bf8652 0x77c0e147c98166 0x1f243e28119019a 0xa3c09287bf0f3e)))) (q (q (q (w 0x195c3d8828d0512 0x5c07681070dba 0x1a1c1c982fb0032 0x336194876d0e12) (w 0x49c0fa86730f2d 0x1eba3cbc60d0452 0x14f41ea84fb096a 0x9b4139862f0802)) (q (w 0x154c2938569053e 0x5c28087c50f2e 0x28c06686eb0032 0xbec3e486dd0cae) (w 0x1db41c987090d0e 0xbec3cd45538652 0xca41c987090d0e 0x144c21585568f2f))) (q (q (w 0x16f43d7c4650f37 0x1e0a2aac5550a3a 0x58c0b586450f86 0x1e5c29e84430aaa) (w 0x6434982e7002e 0x1a1c36e80cd0dd6 0xca43b683930e12 0x183409685128aab)) (q (w 0x9433986450aaa 0x195c2a980e70016 0xe4c17d80a30dba 0x1db400c87090d0e) (w 0x154e19480cd0dd6 0x5ac32286490f1d 0x16fc3d745558d26 0x9b412b85630a42)))))))) (q (q (q (q (q (q (q (w 0xbec073800b0aaa 0x41c06887090d0e 0x1a4c06686eb0aa6 0xb9c00c83290eda) (w 0x1e3423145218726 0x155429084fd08ea 0x36c1e6800b0c5e 0x154c08380d101ce)) (q (w 0x1db434980cd0dd6 0x1a1c1c982e705f6 0x6400b83290e12 0xca62008118819b) (w 0x12721c9c52504a5 0x1b408c4521889e 0x155609384468aa7 0x1b400b832907ad))) (q (q (w 0x2c38480e7018a 0x334343807100ee 0x6bc36085bc8653 0xa3c08c456388ca) (w 0x58c0b5866b04ce 0x1a4c394872f002e 0x2c073806d0032 0x334343807100ee)) (q (w 0x1e6c34945bd8e12 0x7342b145bf8032 0xca417385bd0b7e 0x643498057018a) (w 0x1b430087290e5e 0x158a062c0cd0d0e 0x2541ec82e70f36 0x15a4150827305da)))) (q (q (q (w 0x14040d785470a4e 0x1a3c00c869300ae 0x1804394872f039a 0x39c084862f00da) (w 0x1a1c03880770016 0x31430d8709019a 0x1a442298446818b 0x151c0d88127025a)) (q (w 0x110c15085690a4e 0x9b40928435063e 0x1c341ec83d50cae 0x25428f8267051a) (w 0x5ac176866b03fa 0x39c0e680c502c6 0x1dc036800b0c02 0x1a3c34981a700e2))) (q (q (w 0x1ca4384872f0d0e 0x15c00c80170a02 0x2c42a940c5819a 0xca6038878485db) (w 0x104626d84e30821 0x104433484170cdd 0x5c005804300e2 0x9aa229c0cd0032)) (q (w 0x104c323452781da 0x1e8c18d80770e4a 0x105c03b86688a8f 0x114e066866f08a6) (w 0x151c22980ed0821 0x10460668019002e 0xf5418982ed0605 0x24066801907b2))))) (q (q (q (q (w 0xa3c3dc82ed818a 0x5c3ce8267012a 0x69c20880cd0032 0x19ba229c677018a) (w 0x39c072866d0826 0x5ac208845388a6 0x1b0c0b181a7018a 0x37417644118032)) (q (w 0x3141aa8017000e 0x1aac209869e85db 0x154e2af865a8a8f 0x190a176c2ed0f71) (w 0x15843dd86b10826 0x154c3de85490a3a 0xbb406880e70a8e 0x137c27180cd00ae))) (q (q (w 0x114c20880c509b6 0x10461bc84fc85db 0x66c388819d05ca 0x5c00482ed0312) (w 0x69c06284db0032 0x2c03b878685cb 0x1c43c342ed819a 0xb9617282ed019a)) (q (w 0xd5405880dd0231 0x1dc036800b01ce 0x105c0b683b10e8e 0x31417281550826) (w 0x1db40668019002e 0x660e681ae802f 0x109a058c7530d4d 0x73430540c587f2)))) (q (q (q (w 0x69c0e780cd8c9a 0x33636980cc81bb 0x109a0aac47709dd 0x94083416d86d6) (w 0xdac1b6842685cb 0xec62ed85ae85db 0xaba20bc3f7055d 0x39c083445386e6)) (q (w 0x151e1e484268a3b 0x116a2a4c12303d5 0x154e24e84a102ba 0xea42afc3ad055d) (w 0x158e1b682ae8ac3 0x8aa2d7c3f5082d 0xf6207fc43d01fe 0x1454231443d85fe))) (q (q (w 0x6bc39584ee8b7b 0x16fe280816b08ee 0xa9c00187a70aed 0x26c017802d0aef) (w 0xb606480cb013a 0xbe279821f09ad 0x26e344841b0d4d 0xf4204ec37509ed)) (q (w 0x10742ff40c986d6 0x107434240cb8c02 0x4b430f44d78d2a 0x15462a8842289e7) (w 0x18361ff82f707ad 0x13ea30dc2f90641 0x1cdc151464387f2 0x7e408e46458452)))))) (q (q (q (q (q (w 0x191e373842283f3 0xefc32bc5970bd5 0x137c219466b8a06 0xbc42bb466d89b6) (w 0x69427b42e985d2 0xf44025830285e3 0xa0c14f468787aa 0x12ec26a46b18a12)) (q (w 0xc5c24944bb8432 0x1b4e07682648d83 0x15da36ec47708bd 0xaba19fc349067e) (w 0x1b021a4c3b50766 0x1b06251849d0346 0x1b9e10c821f04c5 0x712375c3e10785))) (q (q (w 0x12c37b47098e82 0x12ac2d485d08def 0x148c2c844ab8b3a 0x169421145238452) (w 0xcbc153458d8b1a 0x55c0a145a58afa 0x17ae2f585028ba3 0x191a388c3f30c8d)) (q (w 0x15f4153472587c2 0x1ca603881068afb 0x17ca2c8c5a90b21 0x140c12c872b8a4a) (w 0x15762ba855c84b3 0x1cbe28182290be6 0x8b239bc27b04a9 0x1c7c16847418aba)))) (q (q (q (w 0x15e415347478642 0xbdc1fb83d08af3 0xa9e2bd82a685ef 0x11322bdc5ef0a05) (w 0x53621c843f029a 0x17be21c84490939 0xf622cec5a90b39 0x1cac281475381e2)) (q (w 0x1db61fe84f68e57 0x11b4235804d0601 0x1cae39582548f0b 0x1e1e267840309ed) (w 0x195e28186570781 0xba3c6c23f0545 0x104c375402f86f2 0x144603885108dd7))) (q (q (w 0x1c922a8c50d0aa1 0x142437047258826 0xe28c80028dc3 0x47228cc5350239) (w 0x14e408e45358a6e 0x47629d811c8a6f 0x14ba281c5f30a05 0x16a4298452f8bb6)) (q (w 0x14ce2ba85328a63 0x14a229cc5dd0b55 0x177429f45298bba 0x14fe2ee85408a77) (w 0x15e229ac5d90a69 0x172429b45418bb2 0xe2d080028a6f 0x12ea153c5a1054d))))) (q (q (q (q (w 0x141c39244bb86de 0x147e03d851e8aeb 0x124c0d1811f0ee5 0x1cda2d0c5530af3) (w 0x9cc14f45a981a6 0x17262cb85ea8b57 0x1e7a2ecc2ef0cd5 0x15a22edc0090126)) (q (w 0xbcc3a345dd8dca 0x19ae24685528be7 0xc9c19080470609 0x128c0d184928e4b) (w 0x6942484493893a 0xa0428d473789f6 0x13bc38e83c28ee7 0x1c7613d83e901a6))) (q (q (w 0xa8a3cbc0450311 0x1bdc38645dd8bba 0x1c079479d84ce 0x1e9e2f1845e8f47) (w 0x13f4228819f03d1 0x1ebe246849d0942 0xa7a174c34d05d1 0x1e9c2c247b18ae6)) (q (w 0xefc2ce85b28b0b 0x1e9e17782b50872 0xa962f285730549 0x142f2c2d1064d) (w 0x1eee18287b9808e 0x13b42d484a90781 0x16a60ce84948953 0xe123dec46b08e6)))) (q (q (q (w 0x8400547bf8152 0x117c28a858e8f87 0xbbc15a842b0706 0x1c42f247c5868e) (w 0x1bdc3c445e5800a 0x11f437643cf879e 0x1cdc27b447b88f6 0xb9c06883d68ddb)) (q (w 0x1e2617c87bc8e6f 0x12a61f480d30951 0xefa10fc21f09f9 0xc4c23544ab8956) (w 0x102420582ae8f7b 0x13f23e4c4fd0817 0x1f3625087cb833e 0x2723e7c51b0b8d))) (q (q (w 0x1f462d8809d86e6 0x154a23fc5c508fd 0xb7424e47d389be 0x1f5e28d85b88fab) (w 0x6223ecc2ff07ad 0x81a3edc26b051a 0x1f7e13387dd842a 0xb8438a47e184d6)) (q (w 0x15740f682288fc7 0x1f9e170849c8fcb 0x1fa60c180df04cd 0x1fae1eb809306b5) (w 0xe0a3f6c2750bcd 0x2542ed47ef856a 0xaa422784928bb7 0x1fce18183d68fe3))))))) (q (q (q (q (q (q (w 0x1a1c1ad80090126 0x1e1422784328feb 0x175a3fbc4830e2a 0xc5c2d447f98a36) (w 0x5c22d4c46b08e6 0xa820b8c5350a86 0x121424e4543838e 0x1fae3f583d08ff7)) (q (w 0xa823fec275053d 0xa3427e47ff84ea 0x24410348018916 0x5ba401c26304ce) (w 0x1c5229fc5190a7e 0x6640f448058892 0x20261ed8426900f 0x1fba174c34305d1))) (q (q (w 0xc541e847ef868e 0x123c27c480b862e 0x9ee13d84a8901b 0x1e242d482ad0fd5) (w 0x1bd41b587ea8953 0xc8416d87468f13 0x20461b586f4901f 0x612409c2f30fd5)) (q (w 0xe8c3df4815833a 0x12a617c84a88f7f 0xeda40bc6df08e5 0xede24187e3013a) (w 0xf3a408c3731021 0xbe437a83d70126 0x1bd6155840c879f 0x74e0e981d70a35)))) (q (q (q (w 0x132a0ebc4410e29 0x114a220c2a70baa 0xbf419244538626 0x206618a849c8bab) (w 0x120c3f1809d055d 0x15e618a85789037 0x154a40cc8190925 0x81413545798af2)) (q (w 0x207e24184a0903b 0xf522b1c3130ac5 0xb9c38f435386a6 0x208e03683269043) (w 0x16c6156848d0b61 0x502412c0e70651 0x19ac157414182ae 0x1ee41568304904f))) (q (q (w 0xab424847b9904e 0x20ae16083269053 0xe22416c3470709 0xf4a417c3bf0eaa) (w 0xc84192838b104a 0xf4e1fb88128717 0xaa416d87e30e49 0x204e292825687ef)) (q (w 0x842412c0d30781 0x53c0ca831106d2 0x6ba07cc0f901ee 0xcdc2fd419582c6) (w 0xcd432d42118caa 0xda60bf826a8623 0x18a2418c18304d5 0x72c28c48338216))))) (q (q (q (q (w 0x1e943ff48358392 0xc3c240483784ea 0x9bc120829e9073 0x20f607683d89077) (w 0x20fe133821504d5 0x50601081b90281 0x702420c17f04cd 0x5140e2484383ba)) (q (w 0x85427d48458e12 0x1e2617c8788908f 0xf4220bc373082d 0x6fa1e8c3d70126) (w 0xdac1ea48498316 0x1ec193484b86e6 0xc4618885fa909b 0x213e21884c309c9))) (q (q (w 0x1d561e387550705 0x11cc23683150601 0x1ec3bd884490a3 0x2156102826490a7) (w 0x215e13180e90311 0x98a42cc137037d 0xaba048c2670122 0xdbc26a485b857e)) (q (w 0x110c1ea485d896a 0x6860d0805290bf 0x1282430c47508c1 0x2ec28e486383ba) (w 0x140411f83aa8a3b 0x219610a82968757 0x1cca1d5c2730755 0x8fc322486785f6)))) (q (q (q (w 0x1ce639c82a28c8b 0x62a434c08d0015 0x19cc4228145023e 0x1cca0a2c8450092) (w 0x11f4275486b809a 0x21b619b860488fb 0x1912437c17d0fc1 0x1e8433146458a02)) (q (w 0x1ec3bb46638a02 0xb1402688448eef 0x1ce2162c327064a 0x9cc1504871847e) (w 0x21d609681b090e7 0x2056239881508d5 0x1ea243bc2b1087d 0xc8a094c12f0252))) (q (q (w 0x2b4257412f85ce 0x21ee2a781ac90f3 0x1e3243ec1f5044d 0x69424a478d839e) (w 0x21fe0e687fe892b 0x193435f85b70d95 0x41a365c6750c16 0xf5a440c0e7011e)) (q (w 0x13a06dc0db0802 0x1f6c132404f82c6 0x1b8c0ca826a8fb7 0x1e34322856903da) (w 0xf5a0cac1cf0a02 0x19163a9835b06da 0x1e3600280090185 0x217a441c36d06b5)))))) (q (q (q (q (q (w 0xc9a1a8c2af06a2 0x17a2249c49305ba 0x7d41d5488580ee 0x221e18983048757) (w 0x1a9a444c2dd05a1 0xb6c168488b8832 0x223e21584ac911b 0x2246236831508e5)) (q (w 0x17f633483370bf9 0x6ca165c2cb0055 0x4b439e454d8a9a 0xc4618886548cd3) (w 0x11b2319c2830c65 0x3f4207473d890e 0x12541334893884e 0x140a24ac89108da))) (q (q (w 0x15121c9c2750726 0x702001c16f0006 0x1f0a0b7c17d00de 0x10e0e081bf0086) (w 0x10a2a2c0e904cd 0xd723e1c2670122 0x5521e5c3cb06da 0xa9614183e9054a)) (q (w 0x225627c837909a9 0x394083489789fa 0x2541ec4899815e 0x22763e088509137) (w 0x200244fc21b04c5 0x2006146848b112a 0x19ca208c41109a9 0x1b2244ac1c502ee)))) (q (q (q (w 0x123c43148a1866e 0x5dc245846c90c7 0x228e03a810682ef 0x1cb60b9872d04cd) (w 0x134a109c213113d 0xcd437944118822 0xf841f1863e89a7 0x19be3a5866e8de7)) (q (w 0x1a8a44fc3330c59 0x19d2452c67d0666 0x120c24f45fd8bfa 0xb6053802c893f) (w 0x228a053c3330c15 0x3b41334675817e 0x22a60118106914f 0x22a2455c869020d))) (q (q (w 0xcd430448a9817e 0x19f419a8602915b 0x22c619a860e915f 0xfcc35448b38d12) (w 0x1b22379c6f30c62 0x163441648b58dfe 0xc5e18b84908b1b 0x214245bc28904c5)) (q (w 0x5fc239485182fe 0x22ee01286fa9173 0x213a45ec0750389 0x21b435748bf89b2) (w 0x29c2ff486d8cfe 0x103a053c86d09a6 0x1da2207c2a90556 0xc5c27d44d38de6))))) (q (q (q (q (w 0x940e1431789f2 0x87c3db4025803e 0x120c27c421f8906 0x21b617783c28ed3) (w 0x1772460c40f084d 0x15ea2eec50d047e 0x1aca378c42b0de2 0x230e34c86250746)) (q (w 0xb12462c045037d 0x23140e142c580e6 0x124e1548492918b 0xc92463c0bb020d) (w 0x9aa464c2a9060a 0x2e410081070376 0x99c0be88689197 0x2cc00548cd84ca))) (q (q (w 0x24e04983ca919f 0x1ffa1e5c4cf0ed9 0x14140aa476d8a12 0x141620c882c82ab) (w 0x20023f7c41b0fdd 0x143414f47ff8246 0xb1600282c49003 0x1c6a2f9c2a90be5)) (q (w 0x10643aa471b8a12 0x106620c882e8eab 0x191a152c50b0549 0x10743d3482d8a1a) (w 0x105620a87be8f4f 0x21fa3dfc509106d 0x24437482f8a12 0x176620d85d8906f)))) (q (q (q (w 0x1fb23fbc2a90fed 0x14241c947ed8a12 0xa960ec82a48727 0x179a3e2c41d0f89) (w 0x12fc219486f84e6 0xf341824445888a 0xf6c1ea44bf8096 0x2346215843a90ff)) (q (w 0x18423d1c0050f45 0x18b2469c68b066a 0x41a46ac5f7066a 0x13840a148d7846a) (w 0x232416848d98242 0xc9246ec84d11b7 0x12402148df809a 0x238619b860e8093))) (q (q (w 0x1340c248e38d12 0x20aa0c2c46d08d6 0xa5427d48e580ee 0x4ec05e823691cf) (w 0x23ae05c810691d3 0x19ca476c2ef08c9 0x1282477c13b0ade 0x22c13248f1891e)) (q (w 0x123c208880c8117 0x20360fd81248823 0x23ce31e83e90d4d 0x18ee31d83e90d49) (w 0x159a29fc1910a7d 0xdbc11045678a6e 0x6dc192422186e2 0x3bc44d826486df))))))))) (q (q (q (q (q (q (q (q (w 0x1d4e17f87529137 0x203247ac1e30381 0xa2e13582670516 0xa1e14381fb04c1) (w 0x15f247bc20304c5 0x24c27d41d383a6 0x20a426a40938976 0xa1a18bc317112e)) (q (w 0x80413140df81be 0x12ee19e887e850f 0x10a26ac4510945 0xa24132482981de) (w 0x1ce6280873890ff 0x242178c2f109f5 0x4b432a48f982e6 0x5ac2e546818d02))) (q (q (w 0x19fc177869c8b97 0x3fe09680fe91f7 0x1aea43dc87b0a05 0x109a47ec665025a) (w 0x73c15048ff880e 0x240e28586c89203 0x13ba47ac06b11e9 0x9fc3b949058a12)) (q (w 0xfbc1f5857c8ee7 0x241e17f847287d7 0x70200ac0150261 0x145423041318302) (w 0x242e17c83d09213 0x243603c813b0385 0x16ec12b873708c9 0x11a41ec42578dd2)))) (q (q (q (w 0x11fa234c3570986 0x204c281447f8a6a 0x16ee0ee81248a6b 0x1ec2d6473783c2) (w 0xf4e15683d29027 0x128a487c3370cf5 0x114424f4911889e 0x244e27a84a0893f)) (q (w 0x133248ac3e31049 0x14ec28c436386c6 0x14ee02b81c0899b 0x70248bc1f50e55) (w 0x1fb248cc16300d6 0x205c40a491b839e 0xb5c226481785f2 0x12c248ec43b087e))) (q (q (w 0x10b41b1c4ad06c6 0x146428d85390bae 0x14e60b281ac885b 0x128248fc4cf09f5) (w 0x68c238492183c6 0x5ac12949238332 0x249e21584b0924b 0x20e6126883908c1)) (q (w 0x1c52424c8c51091 0x1f3c24048c582ba 0x1f2629087c88f9f 0x10ac2f585e308c9) (w 0x24ae22a82ae9253 0x109a496c7f70e41 0x15d432c492f869e 0x9ac0cd82969263))))) (q (q (q (q (w 0x1dbc364493384ca 0x8f40ea82a2926b 0xa162b38284926f 0x18b22b3c3470cad) (w 0x1e40e249398506 0x145e37285169277 0x76e0b981db0381 0x199a49ec7a10cc9)) (q (w 0x4cc0e149319262 0x73c2f3493f83be 0xabc24684fc9283 0x734307440b8816) (w 0x2024a2c2a11287 0xfb42be408183ce 0x9f428d43ed87e2 0x165c18483c284fb))) (q (q (w 0x21fa1efc3df0bd6 0x1b0a1f8c125101a 0xcbc1f5477f8efe 0x79e0f384d487d7) (w 0x159a26ac50b1281 0x1a6431e86cd07c6 0xf0c17483c08acf 0x251e15a843e9283)) (q (w 0x23c2437c50d10dd 0xd042bb4949833e 0x252e0cc81248683 0x4b4468494d82ba) (w 0x22b64568682929f 0x254633b816b0d85 0x254e36883f30c79 0x8220c2c4830309)))) (q (q (q (w 0xa40a149558432 0x256617c881492af 0x256e307805d0d11 0x245225fc313097d) (w 0x23404549158826 0x1c0e28587028117 0x232a208c1230821 0x104c2c648cb81ca)) (q (w 0x163620d886c8827 0x191220dc41b1281 0xab43f9486d808e 0xdb63bc835b06da) (w 0x21b23f9c127046d 0xad4344486d8012 0x85446c82369283 0x18d4069869e91b3))) (q (q (w 0x238647086c892bb 0x17524afc2010015 0x238c364496180e6 0x25961f186a692c7) (w 0x8da098c0630261 0x232e10080b91196 0xfc246dc8db064d 0x104a4b3c267051a)) (q (w 0x5e41f8441387c6 0x9b42bf417992ce 0xfc6135826502c6 0x241a2bfc95f04c9) (w 0x80413549078302 0x1c1c3aa496782fe 0x13a4b4c32505ce 0x1b74230806505ce)))))) (q (q (q (q (q (w 0x11dc199842b0d12 0x1fa445a86c300a2 0x1b842f1826d0c7a 0x137436685eb09aa) (w 0x1b240e786bb0da2 0xd8c23c87f8809f 0x1b34361842b08c2 0x7b410181630306)) (q (w 0x1c0c1328267041e 0x15a42f180ad04da 0x51c37285eb09aa 0x1aec02784e702f2) (w 0x15fa027c6c90c9e 0x193c02784d504da 0x42c307404f8d92 0x19631e833b00a3))) (q (q (w 0x1b240e7867710de 0xbec36a41478c9e 0x13e027814682f3 0x104c0a3c4dd0d99) (w 0x1a6405180b51186 0x13c20f84e30e9e 0x1c240ed81248827 0x5f419d860f00c6)) (q (w 0x1b24209863d01be 0x1912031c04f02fa 0x80c00484e302f2 0x18c353817d04d6) (w 0x22c2031c04f0d92 0x41c06fc68900d6 0x2c0bcc0b90e86 0x74a031c04f00c6)))) (q (q (q (w 0x1cac19c83610416 0x245414f864707be 0x9cc1f1886f01a6 0x17c42ce86e50ad2) (w 0x19dc353806503a7 0x13a031c0630d92 0x1b2436a806310ce 0x76e037870e80c7)) (q (w 0x13c101c0b90e85 0x1b2436a80630016 0x18f2031c0e9009f 0x19dc35381d301ae) (w 0x1b24027806301d6 0x82e027874900c7 0x19dc0e980d50c79 0x18c00586c90d4e))) (q (q (w 0x2c073820b009e 0x1c1a027c04f00c6 0x13436f406380e2 0xce63ca88d88417) (w 0x2a1b0c347124d 0x73438543df92ce 0x1042209c6210bea 0x66e0c2878b0336)) (q (w 0xc8415483150aa5 0x4cc0df44618e4a 0x24322447783c2 0x11e6453857f009a) (w 0x17d613380450e1d 0x211a36ac2ab0af1 0xb7c06742198432 0x1f5419046df85b6))))) (q (q (q (q (w 0x1cae36d88768e07 0x14123a4c42b11d9 0x41c05180b51186 0x107c34c88b300e2) (w 0x1b342f6873b09c6 0x1e5626e800b0d4e 0x18f446183e31059 0x184085810f0e1e)) (q (w 0x2c353841f0f2a 0x1fa611c87f28f2b 0x9b40b1829f0366 0x24100857f04d6) (w 0x1b440cd877e8fe7 0x193c0e6882f035e 0x138c2b347f98cee 0x183c085863d01a6))) (q (q (w 0x153c3f986770ff2 0x10cc37285030ad2 0x41c02b86a7009e 0x137432787950172) (w 0x159c10180de8acf 0x37e3ca80b9020e 0x25022b3c5f508f1 0x1a64322838705f6)) (q (w 0x41c38788c30146 0x7343078061021e 0x9b42f885e70b22 0x159e327800b0ace) (w 0x256c31e82fb01b5 0x20bc3fc886f0da2 0x19dc327860f039a 0xae41a5850e81b7)))) (q (q (q (w 0x20ec1c38385106a 0x230c051869910de 0x41c387863d0c4a 0x36c030810b021e) (w 0x140c2b485910a9e 0x159c33b86e50be2 0x13c20f84330d9a 0x193c005803901be)) (q (w 0xd0206dc4dd0d76 0xe1415c82b30696 0x191c2c8830d070e 0xe435d86cd0be2) (w 0x2d446180a30d32 0x13740ed841f0e9a 0x1fca06dc00b01b6 0x1b9428185690a9e))) (q (q (w 0x193c05c810700ae 0xcbc1f6864681bf 0x146c271841f1186 0x21bc41d81c90396) (w 0x1b431e86250d12 0x1fe4307810b021e 0x1b9428185690a9e 0x13c21980df0cee)) (q (w 0x36c05c810700ae 0x36c0bc84dd0c9e 0x37e08680f281b7 0x5a079c113002d) (w 0x1e944394179884e 0xae620e86888567 0x56c0f5430d8d32 0x10ac12b856883d7))))))) (q (q (q (q (q (q (w 0x18f4366827310e6 0x1b441fc82578a02 0x19dc0b587bf002e 0x1d8c0b582b28683) (w 0x14041a086710c6a 0xace06686c30c9e 0xa5410a821b046d 0x1b5404e8643034a)) (q (w 0x109c01483b906ea 0x239438f84bf064e 0x3cc00289590566 0x3b4068810d0222) (w 0x1f0405e8077020e 0xc3400b84dd09c2 0x1dc08380ed11de 0x3ce00280bd061a))) (q (q (w 0xace09d80790ce5 0x1dfc32781cd04ad 0x183c33b86bb0d86 0x3ce27180f284af) (w 0x3cc1a0c88b0d31 0x1d8449240f389c6 0x1b4433b882f0e26 0x1d5c00b434b8c1e)) (q (w 0xf5c1fa835a87db 0x190a1fac01707b2 0x1f4409181a5069e 0x1e24248434f87f2) (w 0xf4c1fc87d1069e 0x39c1a943d3802e 0x13741e9842686a7 0xc3400b83f909c6)))) (q (q (q (w 0x147c12b441d89c6 0x14f4101810d0226 0x3cc00b800b01ce 0x1374219841d0952) (w 0xa0c2df42578df2 0x1b44327863d0cee 0x33428f86cb0d86 0x80c083811300ae)) (q (w 0x107425480b901ce 0xfec1ed84dd0866 0xfd2101c01704ae 0x80c00580eb05f6) (w 0x80e27184dd01e6 0x44c06582b9121d 0x138c10184d7002e 0x209a065c4e30682))) (q (q (w 0x8da101c3a9075a 0xee43b385d10f02 0xf54425835b012a 0xc9c4268103020a) (w 0x44c1a4888d069e 0x17cc07983f9084e 0x95e065801709ba 0xbe42bc82e11031)) (q (w 0x160432742b9901e 0x19dc30786d10efe 0x213402b800b0a3e 0x1b042d088890926) (w 0x144408985f301e6 0x5c12b82b9084e 0xce414b40cb8196 0x41440a817b08f2))))) (q (q (q (q (w 0x16b439984730206 0x1444065843305f2 0x5c26e80f3021a 0x5fc0f440cb84ae) (w 0x32e065834081e7 0x95e00b820307d9 0x32e18684e30195 0x32a119c23304d5)) (q (w 0x1c42ea40cb89c6 0x32e27080ca8573 0x15821a7c3550911 0xbd42b0435585e6) (w 0xa0c47e875087eb 0x1404368863d0c9e 0x16dc329441d8196 0x199c32f85fb0c82))) (q (q (w 0x107e00b81130196 0x19da108c2110cc1 0x1e84366863d0f32 0x32c06880ed0422) (w 0x84600b8113021a 0xb2020c04100a5 0x1f4c10840018002 0x136c1d786871016)) (q (w 0xb61c683d5002e 0xea401682f70abd 0x109404d8017071a 0x44449e402d802e) (w 0x16bc016817880a7 0x31400b402d802e 0xc34016809a82f3 0x44449e86b0805b)))) (q (q (q (w 0x1f4a108c0cb002e 0x1b242f084ef08ea 0xa0c10882a50ad6 0x18f4479860f0f42) (w 0x140408681110226 0x32c33286a7002e 0xc8a152c6c30da2 0x92402b85690e56)) (q (w 0x1ccc326812d0ed6 0xbde06586610a02 0x10ac17b83150fa1 0x1b1c35f860b0d6e) (w 0x51217bc0170226 0xe44005874301ca 0x1ec42682c5058e 0x112c3d541458196))) (q (q (w 0x89c21d80a503de 0x42158871035a 0x18f430786bb11fa 0x199436186cd0c4a) (w 0x1b8c39a86db0a5e 0xa8c2b4856d0c9e 0x24f417b8145019a 0x44c26f830704ae)) (q (w 0xe741d78561021a 0x5c280872107da 0xa9426d802d0196 0xb1c05f839a8003) (w 0x3943df8676814b 0xe6c18f810701a2 0x58c052800b0176 0x7642d4846d0ac6)))))) (q (q (q (q (q (w 0x13bc23a85530d92 0x844141856b0bc2 0xfb4368860f0c7a 0x109c1ed82b90a02) (w 0x10cc00b8113021a 0x426d802d09be 0xfd41c78320814b 0x40528017005a)) (q (w 0x5c2d784268003 0x105c1c540a58002 0x4016801706aa 0x2961a08001814a) (w 0x51600b84270b5e 0x1b0a12bc78d020d 0x7b43c7864f0696 0x136442782d10052))) (q (q (w 0xf540768103064e 0x2044089810d0196 0xdd41b5802d014a 0x400b81110772) (w 0x1ecc33b42a5828a 0x189431e80a90756 0xa9434c86650d9a 0x43408883b906d6)) (q (w 0x406580170b5e 0x213a152c0a5028a 0xc9c10a800b0592 0x123c0768103052a) (w 0xd4c376885f09f6 0x204404e836b06ea 0x43408883b9055a 0x5c15283f90df2)))) (q (q (q (w 0x514000802d0196 0xa340924001814a 0x1154132887f005b 0x19c2052c7150336) (w 0x192c1e283f112ba 0x17e20a2c5010d3e 0x66e06585fb10ea 0x66c332876b0c9d)) (q (w 0x15a437180e1028a 0x25405280cd0546 0x136c336833d06ba 0x40c49e840f0736) (w 0x137c1738057020a 0xc9c1ed810d0226 0x109c42687250642 0x32c28083ad057a))) (q (q (w 0x44404d82ab0552 0x222c34c8001002e 0x1bc03a800a8137 0x13bc095847a814b) (w 0x132436d85e10876 0x1c6c2b4856b098e 0x18f43cd82830422 0x199436886c30d9a)) (q (w 0x140422484db06ca 0x24f4086837d05a6 0xf6c06580170222 0x4142b2878281c3) (w 0x2ec05f83970202 0xb0c005412b8196 0x1ae4083839b01d6 0x51600b83ad0a3a))))) (q (q (q (q (w 0x40c037811b0149 0x1072052c12b028a 0x294066864f12b6 0x4340bc80e10d82) (w 0xeb421384df0226 0x296000809b002e 0xe5c080843d0015 0x2282070c0bb017e)) (q (w 0x11ac1e4839b0faa 0x15ac2f084ef08ea 0x183c31e82830422 0x19b407086890da2) (w 0x140421383db014a 0x41d6809b02f2 0x29600b8113021a 0xc32070c0eb0fb1))) (q (q (w 0x11a440e40a5814a 0x4142a3839a8237 0xeb404d8321064e 0x405282bd002e) (w 0x23604687428257 0xf241e6800b109e 0x213439982c105f6 0x29404d80010196)) (q (w 0x193c03d85ad0256 0x198c38d812d098a 0x18f435d80a90506 0x189434c86650da2) (w 0x4ac05283db07f2 0x5c088893d021a 0x51626c809b0196 0x40c1ea83570651)))) (q (q (q (w 0x51421382db064e 0x5c052809b0002 0xeac0ca8678828b 0x18fc36786510152) (w 0x43406586670d36 0xa0c0aa4179802e 0x1b240bc863d0d86 0x334151856b0bc2)) (q (w 0xc9c3f883cd00ae 0xafc30d884d0642 0x4ac05280010a02 0x32c49e8113021a) (w 0x189404d83f907b6 0x32c27280170222 0x185a0aac1450256 0x2a437186130826))) (q (q (w 0x107c15187390ad2 0x176c1e980cd0d32 0x2c0a083d50ece 0x44c2808447024e) (w 0x32c00b8111127a 0x1dc02b843505c2 0xb6c193810300e2 0xb6c30d884d09ca)) (q (w 0x40a28155084e 0x5c09580a50136 0x66407940018196 0x1284236849d02ba) (w 0x26e0be8844802f 0x1e12052c7dd04d5 0x437240cb8906 0x1a2c2c686a881e7)))))))) (q (q (q (q (q (q (q (w 0x17242c6412b8d8a 0x51646986b48283 0x15320aac0010fd9 0x1ab20bcc001025a) (w 0x506000867f0282 0x12720cac2ef0db9 0x78c0e1419b89e2 0xa5615486f48423)) (q (w 0x1c82152c4830aa5 0x432342c3875a 0xbde49e82a2858b 0x1b42186c0010bcd) (w 0x24e434543238a12 0x181c09685fa8653 0xd2e386879e8683 0x19d2134c16304d1))) (q (q (w 0x5f4005435581b2 0x71c13687c286cb 0x4b4330438b853e 0x42f6438d8d6e) (w 0xa8e1c582a2871f 0xe0a1c5c0010cad 0x421143838002 0xeae00083c28723)) (q (w 0xefa1d6c0010781 0x41c343af8002 0xe260008388870f 0xf1a1c2c0010709) (w 0x418e43bf8002 0xf0600086e0863b 0x1cba1e1c0010aa1 0x428143c58002)))) (q (q (q (w 0xf2600085ea878f 0x15ea1e9c0010be1 0x425543ed8002 0x966000825887e3) (w 0x1c7213dc00104f5 0x41c943f58002 0x103e00088248727 0x20b2209c0010de1)) (q (w 0x42ee44178002 0x107e000891a883b 0x21ea211c0011251 0x433444258002) (w 0x112e0008534887b 0x1352234c00110dd 0x448b446b8002 0x11ee000871088f3))) (q (q (w 0x13a244c0010a2d 0x40e9404f8002 0x600080da83a7 0xcb402c805b067d) (w 0x16615a82ef063a 0x12843a383150f75 0x1740e0864e80b7 0x148c1c240db80ae)) (q (w 0x4b439f8386867f 0x2a419f44918152 0x12a61778418867f 0xe961d283a70af9) (w 0x210a071c0e30515 0x3a4418428b80de 0x13bc07985de874f 0x131e07985688957))))) (q (q (q (q (w 0xc32024c0090091 0x5ac12c44c9838e 0x135609d86fa84b3 0x135e49d80730015) (w 0x1406077808f0ef1 0x1c24281c72d0249 0xb24426451782fa 0x148e08183268a3b)) (q (w 0x121e23684870929 0x209a24ac3470715 0xaa415687fb08a2 0x14d649587148a5f) (w 0x13ea2a3c347077d 0x784327421b8436 0x154621587a68a9b 0x8aa2afc1b7100d))) (q (q (w 0xc4c1804563847e 0xe09480028acb 0x14d440f855f08d9 0xaf419384610906) (w 0xfe420184050e42 0x1d6c4818203084e 0x80e191866d09be 0x252421984b309f1)) (q (w 0xc8c40381e90f16 0x127422a84a1109a 0x14841fc87d508c2 0x240c3ad84270e42) (w 0x130c36642bd8646 0x18922afc33d068e 0x26406380a3019e 0xa6c07b83890472)))) (q (q (q (w 0x16642b985330e76 0x9cc069840f0b3e 0x1a9c20383db0c7a 0x128c0e382df0562) (w 0x10141fc872505ba 0x1d6c19184270e42 0xa6a04cc6991206 0x954374856900a6)) (q (w 0x1b3413980d309ba 0xd1c2af81ed0c7a 0x1a9c20386990132 0x128c0e382bf0862) (w 0x10141fc872505ba 0x1d6c19184270e42 0x1d2c13340999206 0x13c410180990cee))) (q (q (w 0x120c39282c109ea 0x1c8420283f9057a 0x240c3ad8323084e 0x6240db88c88133) (w 0xb7425180990416 0xaf424784830e4a 0x109c1fc84050e42 0x266191875b1206)) (q (w 0x82c182836f0311 0x21ac0c540c78332 0x1e5c46f40f7830e 0x84c40141878312) (w 0x21742ed88e6857b 0xf540f481210016 0x1d9c472810300f6 0xb8424e848f064e)))))) (q (q (q (q (q (w 0xfe416d861b1206 0xbec08680990646 0x240c19083f70eb6 0xafe04c832305b6) (w 0xabc1b5852310bd 0xc8c15f809905e6 0x193c014867285bf 0x1ecc33b85cb0016)) (q (w 0x11d41b586c306a6 0xdd427d826d013a 0x193a04ec0d10646 0xc7c04e4353838a) (w 0xabc1b5885f05be 0xc8c15f80990886 0xbe417d82f305ce 0x1be41e8800a813b))) (q (q (w 0x2743ad83f90e3e 0xd1c19f409d8646 0x7b43668665127a 0x41404b84d909c2) (w 0xddc1d986250206 0x128204bc39d06d6 0x123418c81150342 0x40e39082af0772)) (q (w 0x2c08180970d31 0x274353809900e2 0xc9410187470e3e 0x240c3ad82bf0646) (w 0xbd440d8902812f 0x40e04b80990646 0x80c19189030f72 0x41604b809d057e)))) (q (q (q (w 0x34c0d0c10d0c79 0x13ec27080a485bf 0xb7c3aa40a58646 0x29434c8677068e) (w 0x13643664319894a 0xc9c1588319063f 0x2402680470096 0xdcc08183050d4e)) (q (w 0xe7410182ad06ea 0x25c173809d0132 0xc8a025c75b020a 0x49204ec9030f5e) (w 0x114404e81dd0d2e 0x114c18a84a1093a 0xc8c48183b90692 0x25c15f80990406))) (q (q (w 0x44c025875b020a 0x25e344804b8eb6 0x26626187c1117d 0x27631280a90cc9) (w 0x40e332893d0451 0x2741c385930aba 0x136426e86bb056a 0xdd41ce809903da)) (q (w 0x206c04b83b306d6 0xea434c8323055a 0x1c16641058eb6 0x128c0ab80a5088e) (w 0x49435d816308a2 0x123c14487c508c6 0x19dc3e884fb08ea 0x165c1df80d105be))))) (q (q (q (q (w 0xe742c7858b0a2a 0x25c17783750556 0x1b341a384350d86 0x1a9c1d48699020a) (w 0xab41b5881b0d0e 0x1d6c191804b06e6 0x1414270809c814b 0x2943f786bb0766)) (q (w 0xe741d48699012e 0x1a1c35381050d9a 0x12c1b9836b1036 0x25e156875b0646) (w 0xeba052c3f90fe9 0x11d42cb87d107b6 0x1fbc3e283470b16 0x1a6405286a705de))) (q (q (w 0xe7419185610d76 0x1b0c02586890eb6 0x80e20285b0820b 0x164c2ae822b0cc9) (w 0x49c49e809d0a0a 0x29422386a709c2 0x10d417082db0d32 0x41415785610692)) (q (w 0x12c19182031036 0x1d6c3668097073a 0xafe0898942820b 0x41404b84db0771) (w 0x12743ad811105c2 0xc6615a8490859b 0xc6419fc4d90d75 0x19940258689073a)))) (q (q (q (w 0x1d6c08285610d32 0x12c089895a8633 0x189415f831886d7 0x13743ad836b0692) (w 0x41419182cd091a 0x15cc14d43198c9e 0x24f41c185930537 0x136435d84dd056a)) (q (w 0x13ec04c826d067a 0x78409284d10432 0x1a6418c8767038e 0x12342b08349055e) (w 0x25c1ce82cd091e 0x41402586890646 0x67c09242cd8eb6 0x207c10f845109fa))) (q (q (w 0x1f8c41384830e2a 0x25e1918097059a 0x157a166c4d90209 0xe1c20c85930fca) (w 0x1374332893d013a 0x66c18cc6990d4e 0xb3421886bb056a 0x1a9c361869905de)) (q (w 0xb0c1da87e305c2 0x25c1ed872107f2 0x12c19181050d12 0x25e481875b073a) (w 0x4162ce88090b19 0x7bc01c80030455 0x40c005893d03ea 0x28c05d80bf016e))))))) (q (q (q (q (q (q (w 0x25c15882b70736 0x64c2f78665067a 0x16cc232845f08ea 0x1e6c08285c10ab6) (w 0x1aec06586c305de 0x137c336875b0406 0x25c025832309c6 0xd1c25283bb1206)) (q (w 0x120c00b4003869a 0xc34c41038646 0x58c3f04003868e 0x8ac2ac851508ca) (w 0x2c41b864f025a 0x199405180bb017e 0xc7423a8584820b 0x22a416780570faa))) (q (q (w 0x4141cd81070562 0x1aec08186c30856 0x138c26f866d127a 0x44c16f86770222) (w 0x25c025875b0d32 0xef406884a51206 0xe19e83470006 0x10a421c829b0b69)) (q (w 0x13e413682150abe 0x193c431812509a2 0x112422a81c701fe 0x1284332893d013a) (w 0x1aec15a84dd093a 0x1c8426d85210d32 0x25c08886cd084e 0x240c001875b0646)))) (q (q (q (w 0x22410c809e81ff 0x100c267837b0132 0x183c2c380588113 0xe0449e82290ab2) (w 0x10c418c84dd0cca 0x1b0c17783bb086e 0x1d6c04b842707b6 0xcf41be809903da)) (q (w 0x109c2788113067e 0xdf404482af05a6 0x1b3447f81110906 0x3fc24680970eb6) (w 0x240c19e80030646 0x16415a833e80b3 0x1b342a580030d9a 0x31435340038006))) (q (q (w 0x16604b83230eb6 0xbbc1f840038006 0x19dc0fa86648113 0x49434c828909c6) (w 0x252422484550aa2 0x12c423a84f9093a 0xc8c481842b08be 0x16642e7859b0a2a)) (q (w 0x26600182ef075e 0xe2411582b10aa9 0x1384332893d013a 0x1aec22784df0d32) (w 0x16642ae873b0132 0x10d417783af0b3e 0xf6c39087f70d86 0x240c08880030096))))) (q (q (q (q (w 0x1a9c252875b0646 0x26604b875b084e 0x1b0c21588090111 0x12c21b84330196) (w 0x12941018003012e 0x1a9c19189030eb6 0x1c82044c099098a 0x1aec21384f10a42)) (q (w 0x240c3ad80970112 0x162044c0990646 0xc7c02cc0890776 0xfe425486a68113) (w 0x1d6c001832307b6 0x1a6404e82b5084e 0x25c08884db09ba 0x1aec02c86cd0eb6))) (q (q (w 0x27204cc6c30112 0x16cc2c8838909ba 0x10a434c82b50872 0x101422480cb09b6) (w 0x264213871507f2 0x16436680890d76 0x240c08880030096 0xe3ad8323012e)) (q (w 0x1a2202cc3f91259 0x1ed2001c04b0006 0xd1c1d6404b81e6 0x25e37b87288113) (w 0xe2204cc3470711 0x73c025409f8b22 0x40e43c83c881ff 0xf1a082c0030619)))) (q (q (q (w 0x16f41f641938f62 0x8561f083908337 0x216a14dc51507d9 0xb0e192832705e6) (w 0x7e207fc50b01fd 0xc0794087810e 0xb3609f893a83f3 0x13e2167c26d0209)) (q (w 0x247216fc2890dce 0xbbc0cd4225844a 0xb8642b82648337 0xc661a382ef077d) (w 0xc8e32c86550cbe 0x1eea19fc79d04c5 0x15f21a4c7470626 0x1e0a1b5c39f0742))) (q (q (w 0xdbe0be883709b2 0xdce06982730895 0xc088893d0b55 0xdde139810486eb) (w 0xdd21bdc4a509c9 0x6fa1bac003098e 0xd5c3bc43a9888a 0xeb613a84aa86af)) (q (w 0x12a118c23104d5 0xc0c943af838e 0x18da1dac26d0767 0x11921dcc6c507d2) (w 0x60c3ef429b8536 0xbc1ea43bd874e 0xbe25b84b504ca 0x193a1dfc741078d)))))) (q (q (q (q (q (w 0xc1e443d183ba 0x6b60e781ac87e3 0x207a0f0c1e110b1 0x6163c581850332) (w 0x66617e818108e5 0x2407785db0ef1 0xce01980ce87ef 0x1bea201c8c5103d)) (q (w 0x101e0bf81c102ae 0x1512207c1c7093d 0x16ec0df44198306 0xe1221ac1fb08ee) (w 0xe3c39d82c50976 0x26615a80988873 0x10161fc84050609 0x1116352888f0d41))) (q (q (w 0xf4a223c1cd0781 0xd1c222444f8006 0xa0c2fb4445895e 0x114e0bf846c88a3) (w 0xe1e1d180a9070d 0x223416882ab1125 0x11b64b085cc88ab 0x50e0a189570e01)) (q (w 0x41a246c077020d 0x3b4248c075017a 0x12ae04581068953 0x1cf20a1c1390285) (w 0xffc2d844af82f6 0x12d628487fc87ff 0xa2a25dc50b1201 0x141c10a417582ea)))) (q (q (q (w 0xa2e0048500842b 0x23721abc00906ad 0x141c23d44c780f6 0x133e074851688f7) (w 0xa821dec0090779 0x14241d642a18006 0x1346078886c875b 0x121a267c06f099d)) (q (w 0x14340e9448782fe 0x130e01784c283a7 0x49226cc0b31145 0x13c614684e58512) (w 0xa9a13cc27908f9 0x1812153c3e707ca 0x11143af43e5839a 0x492081c103015a))) (q (q (w 0x253424e43e78432 0x111644884850942 0x32a23ec48f0f99 0xa0c33c4445888a) (w 0x46a242c7610c56 0xe0a08dc0ef040a 0x135c0e24205856a 0xf5c44183d88707)) (q (w 0x394014800a87b3 0x18ec36744d78df6 0x1974054861e8a03 0xc32102c205070a) (w 0xfac1c84385819a 0xfc0c7817087d7 0x3e20b8c25504a6 0x28c1e240f985b2))))) (q (q (w 0x141e001804a85b3 0x14d2284c0030bb1 0x1b22285c4830f0e 0xd8435b44bb8976) (w 0x1a5436386a30d7e 0xbc4091892e8a1b 0x99c25f852a85e3 0x225c178819d051a)) (q (w 0x145e3ff828d0246 0x14861468123112d 0x1a8a291c11311c5 0x148c34a86c7092a) (w 0x3441ed800309c6 0xa34290819d04ce 0x104428b82f107f2 0xcec4dd051a))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,8486326517309591519329),(1,129),(10,10847144907794660253719),(11,8892393622247847714960),(12,1360112928807854094),(18,96768768532615),(22,1139514622124392616),(23,1103515514066919578),(25,65289410679054060817121415),(32,774704908217745549),(33,792729753094414482),(36,96768768565387),(37,8590393392),(39,8855473083909187567713),(40,1286160),(41,15100985401),(44,76473487400253688637006030),(45,596757829582484924594896044208),(49,13892673607),(50,7584096284),(64,8892091831589153112200),(67,34456525915544702910005271),(68,12765664863547799822362),(69,103366643605651),(70,932343540901691539),(72,103366643761299),(73,9335142488417951441051),(75,13892763787),(76,103367400792108542871592982),(77,69520134529876093897367686),(78,100065759387671),(79,1932092074401251350),(82,5132048863433349210006662137102540),(83,131956429406352),(86,3416435),(88,85221413273690),(98,139103322202328),(99,8634058125027982057643),(100,990912329109119178),(101,76473450479738995181469900),(102,131953073455153),(109,792726998207307791),(110,131951059410991),(111,8302016720153049448586),(112,129207382007947),(113,8080516178031825715357),(121,3383424),(123,1053956124741828779),(124,703177750891737825051033182234),(127,7583760431),(129,69290918202838283242896288751320490034),(130,491568),(141,9003105611887026856083),(142,222104838832168),(148,31131758528153741401669642),(149,856730678146176996341057290266),(151,113812742193227),(152,1058442681200550027),(160,579423645832091459789945266202),(161,8486434619646251688071),(162,1135030265225281660),(163,1499250),(166,108816532138533191454097478),(170,8389091376),(182,123709823819987),(183,102816149790859),(184,6368939076971017257972522568499240),(186,132502896615563),(187,1139539913509036205),(188,4722830383870988599310),(194,9335137998015013798062),(195,1053956123936522411),(201,8590426168),(202,109412398870107956041179215),(204,1058470171138973835),(205,4722852930459380867114),(206,1139534413333717165),(208,1843228),(214,1360149213027319846),(233,508960090314203165),(235,1139543212648358115),(237,968374536943911051),(240,1085494515534741673),(243,132506654679185),(245,1080965627274166416),(252,413),(257,1139543762806776013),(258,846820506821127387566534443087),(261,13892935819),(264,1085463728604979342),(265,102816753819818),(266,1585335794821455960),(268,139102986346675),(269,1139544860908789941),(271,1139543212648267957),(272,7859263338288086687922),(274,7302553856236453104770742550421544),(280,842273747042099354),(281,842273747041992855),(291,12416630936),(292,1441222253261217809),(299,7896026203352466571403),(300,4722848400468722704410),(308,846779546229489707),(316,114852675792886373519155245),(317,7708172398800220013494626989596701),(318,1842005785652297757),(322,37478951172067865624117276),(323,846779546565165203),(325,8634062628076712550547),(330,1008927827197239452),(333,576519582752784426),(336,21475328048),(337,11806758476523108302904),(338,1139543212648349896),(339,1824008982483238941),(345,70729798237272470224715911),(348,15772278923),(349,13892706350),(350,8929070911222122463402),(351,15099895855),(353,1040451924674601102),(354,70375254491224),(357,4665484109443757495728421985124487),(358,1040445325121503367),(359,1548336),(364,680113916235669554),(367,1139540460647653546),(368,8633923006042299809964),(370,91819556847751),(372,34759974995184208725999622),(374,15101239507),(379,1441251946518282288),(390,8590426160),(392,1008919578443644982),(395,76473487395749536770457772),(396,104576326629737570555781146),(398,1504245711217672206),(399,1892466),(401,7018293144695921571928420030791706),(404,1135020366264647741),(412,467997858884264306003884032134),(415,8966049968312351539334),(416,8486322008206566809616),(420,70730646945145091893354696),(421,73450877460084016599351430),(423,990912328974688403),(424,9335146996416699236506),(425,93469629595694),(426,968376735967191175),(427,8966171582545995710611),(432,111829881547431942942285874),(433,112443752373284640605503538),(434,842269349062525062),(436,1058448728716075162),(437,1837521980254511180),(438,599233709255209296722970951818),(439,56523997470041351514079371),(441,576510784042254365),(442,123707272421405),(443,3959816221),(445,126458199982195),(449,932341341542989970),(450,1080959577745260604),(451,12618009843414642122777),(452,1540278906820018198),(453,576511335945879578),(454,8855473083357954695207),(455,3440768),(456,1585337444088905816),(457,68723436568618),(466,1837521980254421017),(467,129205167079563),(468,1022415533516382378),(469,1558296054712582170),(470,68726725247035),(471,11879317560),(472,3449191),(473,491576),(474,1548344),(475,9335137998014879834326),(476,9298212941231439978587),(478,8929282580404407320715),(479,576490992228941846),(480,8389001245),(481,436899747295887408),(482,576491542320398358),(483,3539072),(484,3408000),(485,1139544312226996437),(487,129207382008015),(488,132503030833198),(489,3506304),(492,8929210537655118545042),(495,71031291808897980798419078),(498,1008885487811043375),(499,1139531664017686696),(501,123323420685049545634807887),(502,3473536),(504,416),(506,38690238400125353480118301),(507,8634062628076712738963),(511,1139543762806726861),(513,139104396075177),(514,9335106467319728660618),(515,1058448728514699406),(517,9335137985368885264541),(519,9335137998015349202993),(520,1139543762806472877),(521,4722884455657577693222),(522,12618009843415447429145),(523,6510313560),(524,129205234262155),(525,856689267197407851383156326406),(526,53330005327897),(527,68727060521007),(529,4722884455657577725994),(530,576487143736950822),(534,7504798597241389314228625806295080),(535,1094504467595583658),(538,72844680538322124993282214),(540,66194370797589734380724246),(542,4722830383871055749134),(544,4317051569790144544820),(545,139103053766856),(546,76473450479738995181469876),(547,68722631090193),(549,576493741612023834),(551,428),(552,702640715096104976),(553,1062978719843836079),(554,5111736740548413319382673162199174),(560,8892384612299277197510),(564,53330273763357),(565,7583793199),(566,1058459724167897239),(571,1085468127255675049),(572,4722884429816101527578),(573,68725987016733),(574,139104395952301),(575,33853944816841031007174696),(578,138550948626493),(579,76170997623352613364146330),(580,70372502659089),(582,113809789468807),(584,100617059254407),(585,9298244509316563935374),(586,4722884447410435317786),(591,9335137998015349260457),(596,986391135013691527),(597,846779544618819726),(599,1085496717980688557),(602,175930249535544),(605,175937967063087),(606,129207784136843),(607,128657693171867),(609,73450582456313818746601626),(611,579425459663930110099156189318),(612,11879317564),(614,162181455118376),(615,102816418226315),(616,8929210537654111821963),(617,1135030266030686301),(618,8670811988390866698375),(619,71031734548770148404281482),(620,96217603448967),(626,1139514622124327080),(632,139100906021032),(633,8486186851289478258712),(640,9298249004116675018845),(641,6899893027718841974926),(642,12618090910408166268950),(643,458800),(644,481935743771099215),(645,76473524293741836055969961),(646,7505090788874315469965556129333298),(647,213856219643910),(648,14698537099),(649,835670),(650,3481963),(652,213308745809960),(653,224853617901608),(654,127007485976711),(655,8634008574435555172495),(658,3547451),(659,120409074057386),(660,3186959),(662,14430101639),(663,1139543212648145065),(664,3514653),(667,220455571390504),(668,11142099159290017587238),(669,96768768688143),(670,120960977100942),(671,18438258805648117498970122),(672,218258695880776),(673,175933739761724),(675,12765664862997775466522),(676,1080963428250878096),(678,132503030800430),(679,3547439),(681,132506990723272),(683,933974),(686,3547447),(688,123709622509772),(689,1396146123604959254),(690,995415378242396298),(695,129207314800775),(696,120409073827982),(697,3547457),(698,68725987041368),(699,3099395317538511470598),(700,9298244509318107455688),(703,6936818045460759527558),(705,828762947891413043),(707,3481935),(708,3514703),(710,12765628834750780792858),(712,3514711),(714,3416379),(715,3416411),(718,3514715),(722,1837521979918901324),(723,3514721),(724,9298240006267967611082),(725,1441222253462618141),(726,129207314800782),(728,1139543762806735053),(742,12282159242),(743,3449203),(748,4722848418613416312911),(753,3416427),(754,1035945575932559499),(756,127007485706375),(766,1080977172750008378),(774,1139539913039519898),(793,1008892086827352125),(796,8855419025868775497821),(804,113810661818503),(821,1139543212312600776),(822,1859799),(823,1008891537675518010),(826,118209245298823),(832,8486430115490425069607),(843,139104060407989),(856,175930249510941),(873,120409141239986),(875,15034073201),(876,16107962574),(879,7416487435122425118868),(885,12765709902292852490266),(887,3481959),(889,1135026963334570077),(891,13892804747),(893,1058448728514674830),(894,11142297321521979711530),(895,9664602209),(897,1085497266461556937),(898,10469482555),(899,13892698183),(900,96218677321870),(901,11142315338119512449038),(902,1094477525801844870),(906,139104396075240),(907,1139543212648317130),(908,3449143),(911,13893189767),(912,139103322218696),(913,3481903),(915,11585073225236054728730),(916,113809789468811),(918,842269349196808334),(920,14698111110),(921,13893189807),(923,132503232192687),(925,3449175),(929,113811198787734),(930,113811266068650),(932,109412029908202684592807978),(933,12550627462),(935,102816082477195),(937,1058466323049701515),(940,139104395829424),(942,1040432130981970062),(946,1135035759427665981),(948,1139544862318485692),(950,175930249535536),(951,16174678125),(952,76171219020333935068840108),(953,224858516987944),(954,76171219020333934464827560),(955,118211392954503),(956,8634062630277010899082),(957,932341341542793351),(958,846779546565034131),(959,128655344123947),(960,833263249520951440),(965,1139543212648317098),(966,963870386017198219),(968,131949046661206),(969,113809588076679),(973,7181459542),(975,8633918497494601515146),(976,10201014327),(977,981886983818403975),(980,1918659564040838266886),(981,32340684347767820887670790),(982,986406529451376782),(985,120960977617083),(987,1139544862318485724),(990,1062978719844114637),(991,562982392235900954),(992,1859767),(995,10536558647),(996,9335137998565105172637),(997,1139540462862213293),(998,1139543212715376813),(999,37480832969660159670714408),(1002,132506990485703),(1003,198465338834984),(1005,76473192009122789901680778),(1006,1089975025887764626),(1008,8929066404872709161106),(1009,1139543212648243401),(1011,132506990616777),(1012,824256598410469415),(1013,8929215044004330766538),(1024,175928370495544),(1025,8929070911221921120426),(1026,139104396075113),(1027,797232803033186448),(1030,842273747646120104),(1033,129207314800815),(1035,8670987648569691291822),(1038,1094477525197996179),(1039,139104396075184),(1040,13892640843),(1041,13893157009),(1044,8080516174183870578843),(1045,113812943519879),(1047,1441220604195102737),(1049,100065289355292),(1050,213308745850927),(1051,8929066404873044705419),(1052,60487216347533177735584826015986638892),(1053,1441222253462593561),(1054,120410617757883),(1055,102816485294234),(1056,1058449279075868826),(1058,8486322025257252274310),(1060,8633913992795529773222),(1062,13893157039),(1064,71032730812578761746538634),(1065,1035941725963935914),(1066,1094478076094660755),(1068,1040428282691272873),(1072,1630433364417462314),(1073,139104395583661),(1074,1135011021960085660),(1076,98416425255046),(1080,4722614207239979999254),(1086,11437499272096421175334),(1087,1139513522210095258),(1088,120410684416142),(1090,15503843463),(1091,1053963823470960778),(1094,1035947225669755014),(1097,76170628652458287556034715),(1098,6862977020473640075402),(1099,1139543762470928564),(1100,102814606057614),(1101,986399381686542483),(1102,8670951612624236003466),(1103,927827292729384988),(1104,16106774545),(1106,1080983771161567322),(1107,120409141239978),(1109,806229005225246854),(1110,1053955572166901857),(1111,981897978128900186),(1112,9664471119),(1113,13825605729),(1114,16107307105),(1115,1139513522210095274),(1116,1058470170803527855),(1117,8670811983991209574535),(1118,96218677297287),(1120,9298172442927036965020),(1121,123159664853081),(1123,118207835955342),(1124,8634058125027780444298),(1125,842274297670394003),(1126,6936818041062713122950),(1127,84122774159498),(1128,13208386729564038815782),(1129,1135020365459718241),(1130,927827294809759772),(1131,100616522383502),(1133,579425459663930110096941596806),(1136,16107307087),(1138,13893181575),(1140,828762948696924295),(1141,100615649910926),(1142,13355924648408021327914),(1144,139104395591853),(1145,119857237434461),(1146,132502896590993),(1147,1094478076094898346),(1148,846779546028318867),(1149,8265123242997524987979),(1150,126456051392551),(1154,1711436585126035516),(1155,1058470171944280203),(1156,1914089222441812010),(1157,1058466873409659027),(1158,932345739992227975),(1160,132506654941360),(1161,1139543211708489904),(1164,96768768483371),(1167,1139544311153205436),(1168,132506990272657),(1169,129206173704365),(1176,9298140897930449190966),(1177,9298001285247925452954),(1178,11812077677),(1179,1441222253194059793),(1181,932341341542989959),(1182,12215058489),(1183,824254950418817166),(1185,9664077871),(1186,1441231054186184751),(1187,13208332681419566997542),(1188,139104395698349),(1189,98967926169768),(1191,108203104088588605979025455),(1192,128655343083563),(1193,138548934877277),(1194,1103514962096447634),(1197,113259361722383),(1199,842273747645841542),(1200,129206509232267),(1201,16107815056),(1202,119853277749277),(1204,62567150450249943745183770)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568064,get4 s2568064 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568064 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22ba10dc21d0435 0x87616288d507c6 0x1462178c0510c79 0x8ec11e88350a72) (w 0xc24187845e8a2f 0x54c0a5843a8613 0x14663d088008297 0x1bf2204c409123d)) (q (w 0xc1e3452182d6 0x207c20181e88a47 0x14ce38683688a57 0x32a1dfc127077d) (w 0x15da065c4830f7a 0xd0c476803f056e 0xc7418482d5069a 0xbbc2ec842b0b1a))) (q (q (w 0x16741f685150b0e 0x1dbc06e403f87a6 0x2f424642d5838e 0xd0e03c84d48613) (w 0xc9226ac0ed0611 0xa0c31a45358af2 0x119c10945398d7a 0xc142578017024a)) (q (w 0x1415482c10642 0x137421984d508b6 0x57c22c84e102be 0x239422b401789c2) (w 0x116c0ae805a82bf 0x14270815f1192 0x8c230405b89aa 0x1354270815f00b6)))) (q (q (q (w 0x5640b0802a8047 0x1dc05e88e508b6 0x111c34d405b89c2 0x18c20acc6010c5e) (w 0x5762a386a90782 0x57435285010755 0xf4c2ce860f039a 0x1e2c23982e702b2)) (q (w 0xc2406880d904be 0x138421984d50006 0x8dc1a1864f09ba 0x16c014802702c3) (w 0x5c270815f0046 0xc06e804a802f 0x7aa02dc2390047 0x4ec49d81c302e6))) (q (q (w 0x16e02d864f00f2 0xc22081c1030791 0xc9c013823704be 0x16c03c813b1276) (w 0x1eac43084f882bf 0x364262834d02b2 0x83c25684b10612 0x11ac215814b04da)) (q (w 0x1a4434686930912 0x1bbc327800d0c02 0x2b428683ed0a2a 0x1384001815f0792) (w 0x1c7a0acc4dd09aa 0x11ac13684fb097e 0xd8430441eb8612 0x20840ae42c18c0e))))) (q (q (q (q (w 0x7ac18480d901a2 0x193c0ac8103098a 0x14341e9859d019a 0xc0af83c9015a) (w 0x1b3426e84d509c2 0x7c3c940cd89ba 0x8dc0108648803f 0x16c06681ed003e)) (q (w 0x3360a182368043 0x151a0a1c25b0611 0x11cc13382e701a2 0x97c35386cd0d32) (w 0x167421981430612 0x137400184e107a6 0x332010c02109aa 0x16c0af8021003e))) (q (q (w 0x55c0b0402189c2 0xc543c081e9060a 0x1c7c251849d0346 0x5c26a8005003e) (w 0x15e438f40178042 0xd0c03c882b09c2 0x31a02dc021002e 0x20ac270805b0cd6)) (q (w 0x135409d81c31276 0x8400b834300f2 0x861608602802f 0x1a9c1f1810b0c79) (w 0x135400182c5002e 0x5c08988c30d66 0x8da00bc017021e 0x16e4a5880d048a)))) (q (q (q (w 0x31e11b84dd0411 0x26a066c0050565 0x6fa04dc00500e6 0x50e09d817303ba) (w 0x55e0aa849b0759 0x2a0acc1210a91 0x182206bc0d701aa 0xad434c415f83b2)) (q (w 0x137436684e30826 0x6fc093813d0d76 0x1d1434486c30006 0x4f63bf8163038e) (w 0x24f419a81110d65 0x1a240df8127044e 0x157433281c70e8a 0x132448c4161878e))) (q (q (w 0x1dfc33b824f0c1e 0x4f40b041a38006 0x58c00181a3061a 0x19dc12782510efe) (w 0x58609f88bc827b 0xe9416283dd0b49 0x90c02541a38656 0x1f2c29541e98396)) (q (w 0x10420f5c483103e 0x1baa104c52b1292 0x14c407c424385ce 0xfcc1e9847b0326) (w 0x93e03a88ba848b 0xf5a128c2a90cd5 0xd14258425b87f2 0x1714287854103e6)))))) (q (q (q (q (q (w 0x126424087cf0b86 0xf4009819702a2 0x23440d9842505ae 0xfb437783c70a9e) (w 0xa6c18583c9015a 0x15cc2a1403d8856 0xeac23a859f0942 0x9d41f483f501a6)) (q (w 0x7ce26d86cc815b 0x12a14dc59707e1 0x64a159c003127a 0x652160c003127a) (w 0x2a433041958856 0xd1c35342c58c46 0x7401a430b8712 0x761cd80cf0dbe))) (q (q (w 0x10b201ac3f907a9 0x7c412a43438b9e 0x12cc36641f184ee 0xb3437b800a84ef) (w 0x1ec3bd874a859b 0x1ec26481c0868b 0x21021b0c00304da 0x4bc23243c7897a)) (q (w 0x10ac158814b0a7e 0xe41e386c30826 0x1bbc28a82870016 0x12c18683ed041e) (w 0x49c09d86bb0866 0x7040e2875d038e 0x23dc36681a70496 0x2a01cc00306c2)))) (q (q (q (w 0xe40398079050e 0x234130403986c2 0xefc1c1404b86c2 0x7b401c86650096) (w 0x12e001836104c2 0x39402181b9064d 0xb34422804b0052 0x39402180390372)) (q (w 0x12c07283830096 0xd1403d81070146 0x7840ef88e08073 0x20fc267404b90b2) (w 0xc340e381be80e7 0x6f203cc003026a 0x23603a819f05ca 0x1c3404680790249))) (q (q (w 0x20fc133826d00e6 0x12443ee407984d6 0x236133800700f2 0x4be04680910015) (w 0x1b2401f87370a75 0x173c256819509d2 0xbbc22f81ed071e 0xc1f685150856)) (q (w 0x15c44c893c8297 0x13dc1ed803f0326 0x117c23a814b0da2 0x7f4100868905de) (w 0x4bc136808d0016 0x12b426283ed0a2a 0x1e436686bb0856 0x7b401c838f0b9e))))) (q (q (q (q (w 0x1de4353414b8006 0x2c04a86c30296 0x1b420a5c039011a 0xd3c1ed84f509de) (w 0x15c18e82b50d32 0x11d40d28125080e 0x22e4428845305ce 0x3cc2c485df0296)) (q (w 0xe435d868907a6 0x2c0fe80790866 0xc097826d011a 0x99a039c26b00e6) (w 0x144a016c83f005a 0x1cc21b86a7068e 0x1a240f088a080f3 0x2360bf80730072))) (q (q (w 0x99c092819f0751 0x2340bf883f04d6 0x1ac083408d8c1e 0x20fc203850281e7) (w 0x1ac046412f82fe 0x20fc0168125090e 0x1ca046c12f02fe 0xe4344808d0096)) (q (w 0x1d43a5404b82fe 0x1df2025c04b011b 0x232c11c819304da 0x1bc03a800b011a) (w 0xcdc49a414b8006 0x1b4c0cac6a70336 0x1b0a0dcc0030d86 0x2543bc8003032a)))) (q (q (q (w 0x6560b186890372 0x4440dcc8b30d65 0x6541368193127a 0x12c03d808d036e) (w 0x183c03780750016 0x52e001814b00d6 0x64e3bc80950a4d 0xb4368810d11e5)) (q (w 0xcd436486b303c2 0x1a9c03c85d9066e 0x1cc40e86cd0326 0x1a2404686c30296) (w 0x1d4005804b00f6 0xc035860f00de 0x1e60cb847e805b 0x53c0fa823b02e1))) (q (q (w 0x52e00182d8811b 0x1b320c9c42f0d99 0x1c34366419583fe 0x6f625c86cc836f) (w 0xa720e0c4c10d99 0x129410341df8006 0x7f6252835c83c3 0xd6a0ffc0030721)) (q (w 0x12941af4207894a 0xa7600184ea850f 0x1b32166c00309d9 0xc14f42d9896e) (w 0xb962528432853f 0xe3a186c0030789 0xc1f6431d8006 0xd161e586cc866f))))))) (q (q (q (q (q (q (w 0x1faa13dc00304f5 0x12942d8434f894a 0xd76001883a86b7 0x1b321afc00310e1) (w 0x129441b435186a2 0xe0e001841286c3 0x10421c7c8550d99 0x129444b4391894a)) (q (w 0xc5e25283168753 0x108a049c4a50125 0xc21243bf8006 0x9260018248878b) (w 0x112a1e3c0030879 0xc49b43c98006 0xf4e00184788797 0x12221eac4a509a1))) (q (q (w 0xc02743dd8006 0xfa625283fe809f 0x5e2000c0030001 0xc17b41798006) (w 0xa8e00182a285ef 0x1b321c5c0030715 0x1294101434b8696 0xfb600184948407)) (q (w 0x2921b6c4a506d9 0x129415e40a5894a 0xfce2528802857b 0x16aa02cc4a500b1) (w 0xc4a243f58006 0xbe01786cc87ff 0x1b321abc3570d99 0xc0cd433f867e)))) (q (q (q (w 0xef625283bc8337 0x1f82208c0030871 0x130c3664413894a 0x9e600182788847) (w 0x8721ecc4a507b1 0x142c366421d8006 0xe160018384884b 0x9621b9c00306e5)) (q (w 0xc1f542598006 0x46e08d86cc87d7 0x1b321d7c003075d 0xc0f444098812) (w 0x506001814083d3 0x82201fc003007d 0xc0814209894a 0xc0d14103894a))) (q (q (w 0x10be29986cc8347 0x912219c4a512a9 0xc01e42458006 0xe00180ac807b) (w 0xc72056c2730765 0x259435944398e32 0x1b0c2c68688887b 0x113c2ce86a70eee)) (q (w 0x44421e444781a2 0x15a422382f70c7a 0x70c37d81c703f2 0x3b4271807506aa) (w 0x1e6c47644478cea 0x1454225c6a70d12 0x8840fe4453866e 0x1afc3ac85610736))))) (q (q (q (q (w 0x114c0af8765024a 0x58c0b981b504ba 0xdf415185070766 0x7b40f981f90ad2) (w 0x44c123893d044e 0x2fc1aa80070222 0x111c09a8029024e 0x138c332831d0e32)) (q (w 0x4d633a80ed0eee 0xe6c067837103f9 0x1acc087821d073a 0x112a067c239127a) (w 0x15a41be82a302c6 0x33c19b851503f2 0xa400d8777026a 0x3b400380bf06aa))) (q (q (w 0x7cc27184470cea 0x33e197841a8037 0x1a8431b868307c6 0x1ddc09a801b0d5a) (w 0x16740688355001a 0x19d407681f3089e 0x6c42688508037 0x1433684470052)) (q (w 0x99a00dc67501da 0x1d2a09ac38f06ca 0x6c005415f8036 0x2ec01681068037) (w 0xeca00dc15f0036 0x1bc1b741b5847e 0x57c00d81db0e9e 0x1bc0c088448037)))) (q (q (q (w 0x10e4115415f800a 0x76e08780a68303 0x7f619b842b1211 0x33a110c5d306c5) (w 0xd3a067c44f0b3a 0x1cec18e40c98192 0x4f412942478a0a 0xa841e5827c827b)) (q (w 0x15a431e860f06d6 0x19da129c1f9082e 0x67c31e8377114e 0x47c09181c71296) (w 0x1bbc19b427d8802 0x123c13e84a08547 0xe4213ec48f0f9a 0x794250432f9292))) (q (q (w 0xd561498390869f 0xdbe33b85210d75 0xf2c11d85210509 0xffc3078249039a) (w 0x148c2b9854f069e 0x218c32786c30d76 0x123c07a818d09ce 0xa141aa831e850b)) (q (w 0x1124151843a850b 0x10a435d88fd093a 0x252c327878b0326 0x88c142881f03ba) (w 0x123c1aa811f0246 0x64e21e863c823f 0x174c2dc822506c5 0x8ec11e85370a36)))))) (q (q (q (q (q (w 0x18f406986a683bb 0x7cc1298698844b 0xa160e3810484a7 0x4443d0435591e2) (w 0xdf61ee860e86e3 0x123c431864f069e 0x94c359434f86e2 0x71c18383db031a)) (q (w 0xde420684a103ca 0x13f413e834f09f2 0x123c1aa826d023e 0x72c0ef411f865e) (w 0x98c3d5826d047a 0x58c0f681ef03ee 0x8f41a687aa831b 0x63411384b10476))) (q (q (w 0x10fc0b582b70cee 0x15cc215812d11da 0x173c1d885230aba 0x63619b8515063a) (w 0x561148015044d 0x77e05482470d4d 0x10b20f2c0e906c1 0x6ec255425384e2)) (q (w 0x13940ddc0e50122 0x4dc09f81e50016 0x12c37d413789c2 0xc64353404b826e) (w 0x2c26c80d101da 0xfc415985971132 0x71c0f286890d86 0x4dc025802d0386)))) (q (q (q (w 0x1d2a025c4e10d32 0x15cc17b427d8a3a 0xd941c488990b26 0x1a9c15882c9068e) (w 0x9f408380a3109a 0x14f41fe82c2856f 0x12c4428365056e 0xb40e281c3038e)) (q (w 0x193c2708699026e 0x4de13682c08097 0x41c00588cd1132 0x1ec27081e504fa) (w 0x27c227407b910a 0x7960ec82f6813f 0xecc49e88990015 0x5be0e1816f027e))) (q (q (w 0x9f6136828504da 0x5be08281c702dd 0x10640dd81610015 0x2a142c17f0df6) (w 0xc4209fc13f0376 0x7b418e8719045a 0x9840518111021e 0x5f43a780e90f1a)) (q (w 0x233a09fc127027e 0x7b436941bb9132 0x91c332830d0d4e 0x1a640dd893d1186) (w 0x9920ddc1c502fa 0x199418681ed0202 0x4060dd8111127a 0x57419482ef0d4d))))) (q (q (q (q (w 0x34407680d90d86 0x5761f88597020e 0x1a640ae80a30201 0x4fc0e181c7050a) (w 0xb403d827d02de 0xa1c0a3404b8096 0x1ee04780c10a22 0xd64155831f0bc9)) (q (w 0x1ec2e640c1850e 0xcf4051809e80f7 0x23c00f80c2813f 0xd6203dc39700f6) (w 0x2a080c2ad05e6 0x1ec059808f05fa 0x4040608304827f 0x1ec09f808f016e))) (q (q (w 0x30417d800a8183 0x1ee03d808f0166 0xe5434c82b1013d 0x196a03dc07b0642) (w 0x23e31281df1262 0x9d425a808d0ed9 0xfe43f18426813f 0xf7c077800a8183)) (q (w 0x81a080c13b120e 0x19c083413f85da 0x7820b7c0bf02bb 0x72c3e741bb8432) (w 0x146a0cbc197039e 0xecc0f481c9041a 0x8fc20e81a3061a 0x105c1f188a48347)))) (q (q (q (w 0x7e42b484ba83bf 0x1c8c47e81b0840f 0x24f2106c1cf066e 0x17430786d9022e) (w 0x1b2434480ff041a 0x32e065821e841b 0x111210cc1830f15 0x203445b42618196)) (q (w 0x9d41d9427d824a 0xa1e3a1864e850b 0x922156c4e1009d 0x9a40d94249847e) (w 0x148c1d9854f04da 0x193c1c6818084d3 0x135c09741818cc2 0x12e00d804a856f))) (q (q (w 0xb0e08281d90c1d 0xb26288890b0015 0x1760e6805d035d 0x842151c2a311a1) (w 0x8e42c1406980d2 0x492108c29f04aa 0x31e0e180c702b6 0x31c0e1811302b1)) (q (w 0x1d437d8005112a 0xaa0adc0070276 0x41a015c2e305b6 0xaa4155802b1126) (w 0xb2a015c13b00ea 0x31c090802b006e 0x13840348005112a 0x1bec003815b09c6)))))))) (q (q (q (q (q (q (q (w 0x154a015c13b00ea 0xde192882b08ce 0x138401b81110055 0x1d409d81c502b6) (w 0x31c0e280370196 0x13841728005112a 0x1bec003815b028e 0x87a015c13b00ea)) (q (w 0x1f9c2a9403787f2 0x71421380c908ce 0x1d401584e309c2 0x3260ad81470276) (w 0x3241fd84850209 0x31c0ad802b006e 0x1437d8895000e 0x4ec03a81c3038e))) (q (q (w 0xf40fe402b817a 0xa0c1228104806f 0x3260938382807b 0x32e0b281690f51) (w 0x56e0e384a101b9 0x193a0b2c8f50c9d 0x4c1c141c583c6 0x5cc32740118022)) (q (w 0x50e0a1864e8027 0x193a0b9c72d0c9d 0x9d40da41e3880e 0x91628286a6843f) (w 0x232097c12f0c9d 0x1cec122408d8532 0x94e12982a0848b 0x2c0be80f100e5)))) (q (q (q (w 0x7e42b4809e84ab 0x5204fc3f10b2a 0x7b41134015899a 0xaae24187c88553) (w 0xa4c150840f0249 0xa46155826d0522 0x1c9a149c4090815 0xb2e33286d104ea)) (q (w 0x18a216dc34712d1 0xe941f540ad815a 0xcac120851b05c7 0xbce22183ce85db) (w 0xeb4166830f0881 0xbee0fc85df04ea 0x9e622082790a35 0x151a0a0c1410d39))) (q (q (w 0x1a6217ec69d11f6 0x8dc2718127128e 0x129c03c829c860f 0x20e41b1407982e2) (w 0x9c428d85c70bae 0xa7618e85cf04de 0xa740a881490545 0xa8e21583b30a0e)) (q (w 0x1092060c0c10549 0xb742a942a58a5e 0x193a16ec4830e2a 0x248432740cd819a) (w 0xc46486864e861f 0xbca18cc4930a69 0xbce17c84830e06 0x26635d80990d4d))))) (q (q (q (q (w 0x2407582ff07b1 0xc86399864e81d7 0x81620a82050c31 0x19dc368827b0d4d) (w 0x4ce099864e84f7 0x193a0bfc17f0c9d 0x1d4327413b8276 0x1f60d3807c80eb)) (q (w 0x193a0dfc1bf0c9d 0x69c0c441c38386 0x5f60be864e8313 0x193a037c06f0c9d) (w 0x69c3c0406b80d6 0xd36384864e865f 0x193a1a7c7770c9d 0x69c3ed4355909a))) (q (q (w 0xd86431864e86b3 0x193a1b1c8950c9d 0x214432740438086 0xe3e37d864e871b) (w 0x193a1cac8e90c9d 0x131c3274025804a 0xe6e47c864e872f 0x193a1d2c8290c9d)) (q (w 0x69c40b43ad927e 0xf3e23b864e8797 0x6121efc9610c9d 0x69c19c4185834e) (w 0x4c6098864e8673 0x193a1f5c74f0c9d 0x69c3cf43fb9196 0xd2e0d3834a87fb)))) (q (q (q (w 0x61a200c1a7100d 0x1243274187834e 0xda61b4864e8093 0xb820bac1750c9d) (w 0x5dc32742e1834e 0x6660cc864e82ef 0x193a1fbc1a707ed 0x10d432744078952)) (q (w 0x102e26c864e8813 0xe12206c46d0c9d 0xadc3274385834e 0x7ae0d381ea856f) (w 0x193a104c1a70411 0x10bc327440f90a6 0x26e04d864e882b 0x193a127c24f0c9d))) (q (q (w 0xb4327407380e6 0xe601c864e805b 0x193a079c0f30c9d 0x4d4327436586ca) (w 0x57e0af864e826b 0x193a0b0c1610c9d 0x12c327401b8036 0x106e424864e8097)) (q (w 0x602080c1010c9d 0x31c3274181834e 0x1a6034864e818f 0x193a015c02b0c9d) (w 0x204c32741a784aa 0x14a419d805e84ab 0x8b428b800f0076 0xfd40ec82f0801f)))))) (q (q (q (q (q (w 0xee0fc85690a0e 0x18f40e982550d4d 0x19dc01d87a10212 0x3a01dc6c90d66) (w 0xf142a7855d049a 0x3fc2918207078e 0x23f4364831b039e 0x19dc35986bb0076)) (q (w 0xd52007c6d90446 0xc3c458403b85ba 0x1acc01d86890906 0x201421d405f801e) (w 0x23f435d831d0762 0x17c0c284290446 0xb74193400f801e 0xa14368405f80da))) (q (q (w 0x117404f8556840f 0x93600786770da2 0x27c17d810912a5 0xe8436886b308ba) (w 0x18f2142c6b3073e 0xc3e23d82fb8212 0x81c3d0823b050a 0x1b4433b86b3049a)) (q (w 0x43c1ff4207801e 0x14640fc856904ea 0x9d410381f90ad2 0x3c33b86b30da2) (w 0x15a41fa81a0801f 0x19dc007837103f2 0x14e02984b4801f 0x7660ec81130c1d)))) (q (q (q (w 0xe35380030c79 0xbe42b785a90591 0x2ae0558698840f 0x9c413781490029) (w 0x15741d9850710fa 0x94a00ac1f50a46 0x5411e823b011a 0x15a429285cf013e)) (q (w 0x7d40fc8523063a 0x27e0548624811b 0x10dc22e808d0ced 0x9c41a1408d801e) (w 0x11ac18e823d0476 0x117436480ff083e 0x7d4046800f086e 0x72421641498cee))) (q (q (w 0xfd4234823d0476 0x117427382910c7a 0x173c0fc8569086e 0x32a126c1f5063a) (w 0x8b404284df0156 0xe4c0e5823b0352 0x1b44165876d096a 0x157429286b3049a)) (q (w 0x7d40fc85230ad2 0x23400782230cee 0x44c1ff40858292 0x1b44148863d04e6) (w 0x19dc0fc856900a6 0x2340078223010a 0x44c10440538292 0x14c18f800e810b))))) (q (q (q (q (w 0x14e0738286801f 0x148c292813d07a5 0x882046c1f5001e 0x2ae3d5853703ee) (w 0x2343d0827305f5 0x132a00ac437002a 0x79417840cb86ce 0x146209ec0f50212)) (q (w 0x9cc1618149821e 0x88c359813d0c7a 0x1b2433b81f90ad2 0xe841cf8278827b) (w 0x43409e41a986d6 0x1b2438282c283cb 0x4f433b81e50226 0x79613a86d0827b))) (q (q (w 0x1aec21581dd0545 0x125c04682710d86 0xfc42f183b109ce 0x3c33b831d0b9e) (w 0x5633b8015027a 0x3c11180f7081d 0x3de09e831f023e 0xad41c381090c49)) (q (w 0x164435986bb0d12 0x7cc34c831f089e 0x22c20eec01501ee 0x9cc2b48519021e) (w 0x1acc344863d03f2 0x5407b867703ba 0x18f41b883f4802b 0x7e42b48677021a)))) (q (q (q (w 0x7340284015802a 0x18f4139814880a3 0xdbc0e6860f00a2 0x5435986c30cee) (w 0x148c2a781f90ad2 0xf741784051801e 0x3d607a80150f8e 0x9b40e389110525)) (q (w 0xc7a07bc3b30a0e 0x3d431e8273011a 0xdba028c67700a2 0x1b0c291854f057e) (w 0x3d60078051002a 0x14404682730341 0x4543d041498cee 0x45c3d040f781ee))) (q (q (w 0x18f413983f507fe 0x15a407a814901ee 0x14400a867703f2 0x1f5c2264015827a) (w 0x19dc0f2808c80a3 0x72c043408d802a 0x141c113822b04fe 0x15740fc8569053e)) (q (w 0x5436840878a46 0x7cc0d48698802b 0x174c06582cd07de 0xc3c30781d10a6e) (w 0x146411d823d021e 0x9d40aa84b50d66 0x15a404686c3002a 0x19dc00781f90bbe))))))) (q (q (q (q (q (q (w 0x87c0888624801f 0x3e33b800f002a 0x31a00ac2b106a9 0x10cc09d83950436) (w 0x3f406a84fb0016 0x23614382bb01f6 0x1a74173829b0a8d 0x9543d1804f064a)) (q (w 0x5dc2718699011a 0x34415d82e50332 0x3c332840d050e 0x19641f08156811b) (w 0x194c330865b0cce 0x56406340cb801e 0x2c09d831106c6 0xa1c15d810b01aa))) (q (q (w 0x3d602786b2818f 0x103414380c70f46 0x23410383df0196 0x3c332408d85ca) (w 0x31c06680f4818f 0x51c332408d811a 0x31a046c08d001e 0x23604680cb89c2)) (q (w 0x14442e680530015 0xb9c2a386a680a7 0x16742718699064a 0x3440158053089e) (w 0xaec046840d050e 0x2360638147018e 0xc2a07bc4e3018d 0x1bdc14380a3002a)))) (q (q (q (w 0x14c07b8699072e 0x31c2278591019a 0x13840638147011a 0xee01d8015818e) (w 0x82c04b823506a5 0x14c1928251060a 0x31c00a803b019a 0xc368403b8576)) (q (w 0x2c19280d505ce 0xa1c37b82bb002a 0xec12a8677081a 0xb6c3544003818e) (w 0x4240b188c30f7e 0xc443d18353038e 0x1a6433b80030276 0xec12a80d10576))) (q (q (w 0x138c063840d050e 0x138c22a4003818e 0xac192835505ea 0x103414382550006) (w 0xc6401d82bb018e 0x51c15d80150076 0xe06384e1018e 0x1a9c35981d300c9)) (q (w 0xb941e586770d92 0x34447540158006 0xb9c353800b0a8e 0x138c34c82b9064a) (w 0x113c2ce82e50796 0x123201dc003018e 0x1400380bd01be 0xb941e580c70076))))) (q (q (q (q (w 0x4a200ac0150006 0x1aec00581690106 0x6bc10781910cee 0x37401183850362) (w 0x15c03b806d00e2 0xc291854f002a 0x68200ac0c7028e 0x19dc36481cf06ee)) (q (w 0x31c02780030d66 0x3fc3f481ac8047 0x2544361825903da 0x123406886770d92) (w 0x148c2a78023017a 0x5606380150006 0xb9c23184750aa5 0x3e40ff40238e3e))) (q (q (w 0x11a41fa83e301a6 0x113c2d3853104e6 0x35c31e81f90ad2 0x1acc01dc0010d4e) (w 0x13e06386770b5a 0x138c168888d1181 0x51c193810d010a 0x5400185ad009e)) (q (w 0x1f041e5404f818e 0x19dc06380030076 0x1ad43e0818480cb 0x1b42041c605105e) (w 0x51c042860f105e 0x13c03680650106 0xc0fc85690cee 0x1c2a027c0c7002a)))) (q (q (q (w 0x23ac02b806d1286 0xeec28880b10016 0x148c2a7803b0d86 0xb9c1df814680cb) (w 0x1ab4355816b064a 0xc2c05180968107 0x223421380c5080a 0x51c15884e30d32)) (q (w 0x20c18c8325064e 0x1942278591002a 0xc063804f0cee 0x254400c860e80cb) (w 0x19402b806d0033 0xc02785230a9e 0xa40f28210809f 0x34403b832705ba))) (q (q (w 0x13c05e848d0cee 0x14940fc8569002a 0x1b0a014c0c70a46 0x5447289510046) (w 0xa41f885e3009e 0xdd431440038006 0x560078653021a 0x1a24001c0cb0005)) (q (w 0x8e35986c90666 0x18f2014c0030bf9 0x4340ec804f86ee 0x8c08980290046) (w 0xa604c86888047 0x532011c0230d91 0xbb2032c42b0662 0x20e0aa84b50392)))))) (q (q (q (q (q (w 0x19da046c32b05c5 0x39c13084850792 0x2c085810701a2 0xb9400181310b9a) (w 0x31c09d816502c6 0x8c0e2806b0386 0x62c02488d6812f 0x12601181c306c2)) (q (w 0x3cc2e681750ee9 0x70c09d83ad0e62 0x59403581c50092 0xec33b40498046) (w 0x4ec04b80490d66 0x1ac0e281c3018e 0xc0dc403b8046 0x20a01dc03b0093))) (q (q (w 0x1a2431286d103d2 0x169c087806b8cee 0x6140fc8569089e 0x12400182e50046) (w 0xa82024c03b0d66 0x119414e82eb032e 0x10ac0fe81e906ba 0x1aec31286c312a2)) (q (w 0x125c27386770d12 0x14540fc85690046 0x1ac0878003066e 0x15a422785a7021e) (w 0x62035c00303f2 0x1acc035800312b6 0xec02485230a9e 0xee08980198196)))) (q (q (q (w 0x194c086893d0159 0x32420d400f801e 0x8c06083610d86 0xcb403c40498d76) (w 0x2c0f680b9060e 0x117401580eb02e2 0xc3448023092e 0x149433b81f90bbe)) (q (w 0xae19b86ef0a46 0x1b4401580650d85 0x1a6415a85b90092 0x90427186bb0a36) (w 0x71c0ea81d10472 0xddc1d984e10dde 0xc3448497066e 0x9cc312803b0c1e))) (q (q (w 0x444007810d0c7a 0x3e33b80190046 0x3c08681cd009d 0x6401d86770c1e) (w 0xae0868018801f 0x1b0c01f8331054d 0x53c13080db023a 0x9ec0b1818f038e)) (q (w 0x7c41b9837707ea 0x15a42ef85250b3a 0x148c22782250c7a 0xb9435d802b03f2) (w 0xc34486770046 0xec307800f0d4e 0x51c00c801509c2 0x3e1258003818e))))) (q (q (q (q (w 0xa00ac1fb0005 0xa240014019832a 0xae0bd80028047 0xa01dc1830005) (w 0x6dc001403f82fe 0x13e07880028093 0xa032c0ef0005 0x3a4001406b81da)) (q (w 0x20e12f800280f3 0xa04bc0d90005 0x98c001409981ca 0x2c61338002815b) (w 0xa060c2650005 0x9ac00140c5851e 0x4e0098002818f 0xa064c17d0005))) (q (q (w 0xa3400140cb8402 0x34e12e8002819b 0xa06ac74b0005 0x15c400140d78a3e) (w 0x246048800281b3 0xa06dc3590005 0x1df400140df914e 0x39e007866e81cb)) (q (w 0xa074c8990005 0xe3c00140ed871a 0x3c60b9800281df 0xa079c2130005) (w 0x1d4c00140f7901a 0x3ee44d800281f3 0xa07ec87f0005 0xe9400141158736)))) (q (q (q (w 0x4761ea8002822f 0xa094c3390005 0x15fc001413187d6 0x5261fd8002827b) (w 0xa0a6c9330005 0xd2c001414f87fa 0x55e15e800282ab 0xa0acc3f30005)) (q (w 0xda40014165874e 0x5ae3d9800282d3 0xa0b8c28b0005 0x38c00141738466) (w 0x5d616f800281c7 0xa0bbc2e10005 0xcfc001402f805e 0x5f60f1800282f7))) (q (q (w 0xa0bfc3f70005 0x8c4001408b8116 0x6161de80028307 0xa0c5c4190005) (w 0x13c4001418f907a 0x65620380028323 0xa0cbc4090005 0x104c00141998956)) (q (w 0x6a636980028343 0xa0d6c4230005 0x46c001419d833a 0x6de15b80028237) (w 0xa0dcc4150005 0x16c001409b8136 0x5e00b800280b7 0xa0a1c1430005))))))))) (q (q (q (q (q (q (q (q (w 0x1cc00141c5849e 0x74641f800280e7 0xa016c02d0005 0xd9400140398072) (w 0x4d609a800283a7 0xa00dc01b0005 0x404001404b8096 0x7564af80028203)) (q (w 0xa097c12f0005 0x9f400141d98432 0x78e134800283bb 0x21a001c1a70005) (w 0xd34092400f801e 0xd3c00b408781e2 0x153448983d681e3 0x8c1f481250606))) (q (q (w 0x402011c0c9007e 0x5a40a3819705ca 0x4ec11b4101807e 0xa5c079800b038a) (w 0xf4407b80ad0322 0x4040278065022e 0x13e01f83cf01c6 0x8c18180fb06d9)) (q (w 0x6fa011c3e90192 0xd8427180230306 0x4cc11b4023809e 0x32c0b887750ee2) (w 0x4c06484e306da 0x8e0398023009e 0x153407b82cf0181 0x51c01181c707a2)))) (q (q (q (w 0x19643a486548047 0x12f4076404f8cba 0x32e0ef889e80cb 0x3b403280050001) (w 0x236a071c03f0072 0xe4064802d09c6 0x33408a403981e2 0x6c1bd40cd824a)) (q (w 0xaec0db835481db 0x3de1f183ec81e7 0x57c0dc8075025d 0x4060e382b281f7) (w 0x6b402480250816 0x10c4288828700f6 0x96076806b01f6 0x6c461840b0005))) (q (q (w 0x1d4005400380d6 0x104405180d90262 0x9403583570006 0x1ac07d801b0d32) (w 0x3ca001c6b301da 0x159427f402582be 0x6f4092848b1246 0x1ee0c880ad0032)) (q (w 0xdfc377843f0d75 0x1b442ba838b066e 0x1ec26986b30d4e 0x1d4077817d024e) (w 0x9403284290016 0x34404b80990086 0x1a6401f815f01f6 0x9600180ed0036))))) (q (q (q (q (w 0xd24182831509f9 0xaec464801b0642 0x1b441218320807f 0x344227859d0d4e) (w 0x9c14380d3007e 0xd5400d82bb11b6 0xc012809b081e 0xed406040278d66)) (q (w 0x41c49e814b03da 0x128201fc0750816 0xccc23a86c90a9a 0x1b0c35386890336) (w 0x1240e980fd019a 0x9c00180ed007e 0x1cc0648163004a 0xf8c2c640438cca))) (q (q (w 0x1b0c344863d00cb 0x10c06880970d4e 0x9c001844f0b3a 0x74a012c6b3004a) (w 0x1cc28c8107015e 0xfc09a826d005a 0xfe0fc856901da 0x134c08788c3082d)) (q (w 0x199401f80971166 0x6c0138003004a 0x8c07a40038d66 0xc0ca806b00a6) (w 0xb9407180388047 0x230c1234025828e 0x39c14380a3016a 0x51c012869d0d1e)))) (q (q (q (w 0x41a012c01b01e2 0x4013c0bd00ea 0x19ec032862e8073 0x18b201fc6930d1a) (w 0x16a021c67d01ee 0xd4c0e181190a9a 0xccc364814300d2 0x113c2ce803f0086)) (q (w 0x1d409d814701de 0x1e404c800b017a 0x6c01c80d1012e 0xc01186b3004a) (w 0x187408786028007 0x7440434023866a 0xe600c80fc804b 0x1a62027c04f0cbd))) (q (q (w 0x9b414f4053813a 0x199411481ed0182 0x1574088893d00a6 0xc00d85230ae6) (w 0xe088800280a7 0x49c0e181c705ed 0x15cc34c809f0456 0x24f433285230aba)) (q (w 0x6c001800b00ea 0xe029809900f2 0x6e19481b50c31 0xfb42a382ef0771) (w 0x113c2ce801b0d4e 0x14e09d800a8037 0xe2c16982e90cf5 0xf6c39080890756)))))) (q (q (q (q (q (w 0x39202dc44f0b3a 0x74c0a48239076a 0x31c034c003004e 0x1bc117835280e7) (w 0x1a403981d50262 0x70a013c003004e 0xe5403a8239075e 0x264029808303a6)) (q (w 0x1a6001802700f2 0x1a406a807506a5 0x9c03c809900a6 0xb401240038006) (w 0x120c0ba8124804b 0x1a9c2698088804f 0x12e025831e805b 0x9601280030026))) (q (q (w 0xc00981610015 0x94025809900f2 0xe00184e10006 0x4e0f7823b044d) (w 0x5e40a8816700a1 0x1c8c0d74025878e 0x14602b804b866e 0x71c15787d5064e)) (q (w 0xf34189856506f2 0x34c27e84f9103e 0x120c0ec871702c6 0x14e17280030f16) (w 0x2aa01bc0370705 0x440d5850702a6 0xc741d8894f0b9e 0x4b4009803702ce)))) (q (q (q (w 0x92008c5230aba 0x4c00881b1039e 0xb5c291855d0a9e 0xe0c18e83b1129e) (w 0x3141554011825a 0x5dc00a83168027 0xbb43b9829e802b 0x9604681c90396)) (q (w 0xd41fc816d0149 0x1a60ea814e806f 0x52037c0030a22 0x8543684015833a) (w 0x95a039c6b30d4e 0x22aa030c10f00c2 0x14203ac00300fa 0x146058819902c6))) (q (q (w 0x6840f081230311 0x231c005407b829e 0x20e0c2800300fa 0x21e0018075029d) (w 0x1232044c15d014d 0x1f4074401f803e 0x1aca046c009021e 0x43c37f409b916a)) (q (w 0x1b240e782b30d66 0xab435740a58006 0x4f2053c0a50dae 0x2ae001846b04da) (w 0x9b4055820b0161 0x294053800308d6 0x123404440a78d92 0x22605280a7017a))))) (q (q (q (q (w 0x1acc06581db1185 0x1ac04b80a509c6 0x18e406740a78112 0x29c34286af0d46) (w 0x3404b806b01a2 0x22403c80990016 0x29c2718016814f 0x22403c80990016)) (q (w 0x1eb41ec4089814a 0x684005804d008a 0x1a7c0d1861e814b 0x1a042b18618814f) (w 0x8fc3a486208157 0x29c096822b0d4e 0x148c2ae804f0156 0x2352053c3f10bc6))) (q (q (w 0xb5448240ab8506 0x134c46a82830782 0x2a05ac1f90bbe 0x1ac431e40c1830a) (w 0x24f4459810b0da2 0x29a062c5230ae6 0x11408380a3016e 0xc0d0800b02c6)) (q (w 0x1acc26f80a50182 0x2c03088b2814b 0x17430240a7814a 0x29c0b180610cfe) (w 0x153c00181a10016 0x312052c0a50a46 0x9b404840a7903e 0x31447883b30312)))) (q (q (q (w 0x1f403f893d014e 0xeca048c08d0012 0x1a72053c6b50c66 0x207c0bf86ad031a) (w 0x19fc32d86ab014e 0x42c03f84df0122 0x2405d810700fa 0x6a203fc08d127a)) (q (w 0xa7c0b5826d012a 0x148c20b857307b6 0x22403f88c3127a 0x24600180a5011a) (w 0x23c20b80130325 0x1fc46186990122 0xc052808d0112 0x11f40f383e68027))) (q (q (w 0x23c0a7808707b6 0x24009817f082e 0x22403f88c30d32 0x4e00180a5011a) (w 0xf6c102833d02d5 0x1fc009837a811b 0x1acc00180a50112 0x1fe0e683408027)) (q (w 0x12c2a781b309be 0x5bc08380570a46 0x6840b18003017e 0x230c2084091800e) (w 0x1a640ae810f0146 0x25600980911166 0x137c025807f0365 0x2fc0b7810700ae))))))) (q (q (q (q (q (q (w 0x153c00381a102c6 0x75c130407f8a46 0x230c04740a58112 0x43c459408f8d32) (w 0xb92047c08f014f 0x1fc0478261014a 0x4c0448003012a 0x1c002800300f6)) (q (w 0x2009c6b30026 0x98203fc01309c2 0x574459408f8f82 0x1acc009807f017a) (w 0x1fe4a181048027 0x22e05781370115 0x183a04ac2cf00a1 0x25408381cd00da))) (q (q (w 0xc060808b0177 0x326009801f0026 0x1b44118399020d 0x33649e837c8197) (w 0x4c00180cb016e 0xd0415481e2816f 0x15740e682990bf6 0xffc13680510a46)) (q (w 0x1ca4083805700f6 0x148c2b980cb016e 0x324009800309be 0x2de43480da80a3) (w 0xc0368061020e 0x2de05b800280c3 0x2dc004820b0341 0x2c205bc0c90026)))) (q (q (q (w 0xffc13683910312 0xc03080b70e52 0x148c2b980890026 0x53a030c0c900a2) (w 0x2de001851110d2 0xd1c00580630711 0x2dc22785910d4e 0x28c34c80130192)) (q (w 0x230c039406380a2 0x4c05b8063015e 0x324028844f0b4e 0x734010405180c2) (w 0x1ca405d800a8043 0x146009800300a2 0x144002800700f5 0x2a028c0030192))) (q (q (w 0xf92030c0b90572 0x58c270804b0002 0x75402b806d018e 0xc0308729020e) (w 0xc9402681728003 0x14400985cd00e2 0x184394806880c3 0x4c02880030002)) (q (w 0x600980510612 0x43c03f80ab11a5 0x137c02986b3018a 0x22400080970006) (w 0x403580a48027 0x167404b80d1005a 0x1ac0098699089e 0xf4318402d8002))))) (q (q (q (q (w 0x134c1f6869d0d52 0x4c34c802d00a6 0x1ac04b80d10112 0x27c12240138002) (w 0xb634c831d1186 0xf6c1f688af0281 0xffc13681770376 0x15cc08f802d021e)) (q (w 0x167434c83230a46 0x29c359402d889e 0x1a64191802d0036 0x113c2ce84df0037) (w 0x26404b80d10006 0x4c044800100d6 0x462158010805b 0x18a432c80650cbd))) (q (q (w 0x89a01ec65b0caa 0x9b40bb81ed11fa 0x148c2ae893d0766 0x48410b801c80a3) (w 0x5dc0ac81570126 0xffc10e826d073a 0x15cc04b8051021e 0x62405f806b0a46)) (q (w 0x44355401d80f2 0x139c08f801d0d5a 0x113c2ce803d01aa 0x46068806b012e) (w 0x50405a810f0189 0x167400884d30256 0x3440358097089e 0xb4227859d0036)))) (q (q (q (w 0x34404480030026 0x40358099012e 0x1b4408780b48023 0x1acc20b84e31186) (w 0x224001808f09a6 0x44000806b012e 0x6e27180108027 0xfb402183a30045)) (q (w 0x16740a081ff007e 0x20200ec44f0b4e 0x108410e80670062 0x1ab417e868e8047) (w 0xd6c02a8022805b 0x1bcc23e818903ba 0x35400e83db005a 0x4c00d844f0b3a))) (q (q (w 0x34404480030022 0x4035809700f2 0x14b406a80008023 0x17a41bd40138022) (w 0x4400080d500ee 0x5c06a401b8026 0x400880130036 0x5fc08e836c8003)) (q (w 0x1ec02281a08023 0x408980828027 0x44c03e401b89c6 0x2016c881003b) (w 0x56c04a40318226 0xc403a80c708ce 0xc060802d031e 0xb600d80eb0002)))))) (q (q (q (q (q (w 0x173400ec01d020d 0xc00d80eb005a 0x22c083401b8002 0x3040c2803100fa) (w 0xb3c0c5402d8006 0xc04780dd0016 0x11c0b98106807f 0x62c43281a508e2)) (q (w 0xfc005803b02ca 0x1f4083403f8062 0xc401f80090172 0x434001801b005a) (w 0x334001401b8002 0x12a016c0010226 0x4a40a6808501ba 0x43405c816300ae))) (q (q (w 0x4f400580c711d6 0x44c01682b903aa 0x6e00080030036 0x13c12483410455) (w 0x15cc2ae85e309be 0x96c49e852307e2 0x41c0b1804d0146 0x2c08980130342)) (q (w 0x431280030036 0xecc2288610807f 0x11e49e804387ba 0x43401f80030062) (w 0x4c083403f8002 0xc00d803f0186 0x2401880868027 0xe12009c01b0026)))) (q (q (q (w 0x41200ac01504da 0x9b40f680218042 0x41c02280b1018e 0xdc34c80290146) (w 0x173c00a820309c2 0xc227831d0b22 0xf0200ac0010226 0x1b44014c63d1286)) (q (w 0x44c00a810d006f 0x6c00984e30016 0x7200ac0030002 0x4c00a80090172) (w 0xaca004c0010006 0x434021401381ba 0x28c383830a802b 0x1bc005872900e2))) (q (q (w 0x138c34c844f0b22 0x7600d8009005a 0xb400e80d711d5 0x244004c01b0012) (w 0x494080849e8037 0x120c02c837b0d2e 0x684015801b0026 0x40048113000e)) (q (w 0xc08680470006 0x2400f80010226 0x5608980148037 0x14001801b00f5) (w 0xd200dc009000e 0x58c44e401d827e 0x7404780dd0096 0x138c01b810700ae))))) (q (q (q (q (w 0x12340898007000a 0x2400d80bd021a 0x82003c0030002 0x7b427080b104da) (w 0x173c0ce80db0312 0x4434c8037063a 0x41c086800709c6 0x44c00d80bd091a)) (q (w 0x40018009000a 0x1c0888000800f 0x11c2004c0d5000f 0xc0434b83a901a6) (w 0x4c101848300b2 0x1c03580790006 0x258a008c0010062 0x1c0358011011e))) (q (q (w 0xc01880370062 0x6ea008c007012e 0x163408f817707b6 0x17fc30185fb04da) (w 0x4c1ee83b30c12 0x34449e844f0b3a 0xc008806b0132 0x1a9a009c0070062)) (q (w 0x40c26284fb00b6 0x8e4136823703da 0x183c0e683dd0542 0x148c2b984e30d32) (w 0x2f40ee813909c2 0x6740c48009001a 0x1e406880010026 0xc4001801100d6)))) (q (q (q (w 0x25c01b400d800e 0x1c0018031001a 0xdea000c0010222 0x221419382c7002e) (w 0x6000800900ee 0x94333400783e6 0x3a004c65b0c2a 0x51a006c5070392)) (q (w 0x418f40118002 0xc7c10680028027 0x4b400740178002 0x1aca007c61f0502) (w 0x1edc13683db0786 0x207c01781c70ed2 0x5c00388c30002 0x100c0c8401b80d6))) (q (q (w 0x413082770ed2 0x1acc04681fe803b 0x7e42d188c30d32 0x1c009844f0b22) (w 0x19540048506803f 0x15a449e801b003e 0x2600181f90b46 0x6e0fc85a300e5)) (q (w 0x5c00388c3003a 0x7c33240098012 0x7b404e830c803b 0x47c1d9826d02ee) (w 0x74332801b0006 0x1c34c88c30012 0x602004c017127a 0xc00bc0ff058a)))))))) (q (q (q (q (q (w 0x128408984008037 0x120c152811f004e 0x14e200ec0010006 0x1574115810d025a) (w 0xc05485230766 0x189c00782c0803f 0x1a6400d801d003e 0x4001831f000e)) (q (w 0x3e332893d0012 0x1a64000831f0035 0x13ca00dc93d000e 0x7b418682270152) (w 0x1574001811f02ee 0x9b4332801d8a46 0x3c00386990766 0x6c000831f127a))) (q (q (w 0x2449e8003002a 0x7341af40098022 0x1a6405488fd0c1e 0xc0f9805f0c4a) (w 0x2400081470026 0x3fc00b87908013 0x4c49e80030012 0x51c3328001028e)) (q (w 0x51c00d40098002 0x9b400e400f8002 0x3c0f986990766 0x240008147127a) (w 0x40a386650026 0x23f400686d08013 0x51c49e80010006 0x3600980090002)))) (q (q (q (w 0xecc2fd82831065 0x24006866707ba 0x40a38003127a 0x1c6447e822c8013) (w 0x2cc246400d863a 0xc035851102aa 0x22007c0090002 0x13d42374011821e)) (q (w 0xbfc070803b0382 0x560b2818b01f2 0x26a00bc1090011 0x2cc019401b8022) (w 0x2840cf832f0016 0xe41a884f90236 0x540178345103e 0x4001806b0c1a))) (q (q (w 0x2e24180170012 0x1edc00ac2950aa5 0xedc005826104ee 0x400b80070906) (w 0x51408480288017 0x6c004800b003b 0x2e00980030022 0xcdc391805d0c1d)) (q (w 0xe04284401f8006 0x22b410e86a70046 0x3409280410d66 0x6401e8049023e) (w 0x2b4068807903da 0x7c0b180df0162 0x165c2b983ff04da 0x1a6434483f10a46))))) (q (q (q (w 0x6c0008017000e 0x4c00580030022 0xc00e8008800f 0xa003c011000e) (w 0xbcc241801503d6 0x1c00980170022 0x221c27d400b8036 0x5ec16c80050e3e)) (q (w 0x199408f818702ee 0xffc13680030002 0x2c00785230ae6 0x6c00380110006) (w 0x18f414186d0800b 0x148c2b983ff002e 0x4440088003000a 0x81470012))) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1862 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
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
  intro h31 h32 h40 h55 h59 h60 h61 h79 h80 h95 h96 h111 h123 h124 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z4013 u60 60) u124 124)
  have u81 := (R (R Z4014 u60 60) u124 124)
  have u33 := (R (R Z4099 u60 60) u124 124)
  have u97 := (R (R Z4100 u60 60) u124 124)
  have u50 := (R (R Z4149 u60 60) u124 124)
  have u114 := (R (R Z4150 u60 60) u124 124)
  have good : Claims4 f s2568064 := ⟨⟨⟨⟨⟨(R u1 Z8 1),Z1273,Z2365,Z3907⟩,⟨(R Z402 u104 104),(R u32 Z1515 32),(R Z2779 u50 50),Z4108⟩,⟨(R u80 (R u79 Z751 79) 80),(R Z1900 u97 97),(R u63 Z3235 63),(R u80 (R u79 Z751 79) 80)⟩,⟨Z1065,Z2174,Z3644,Z1065⟩⟩,⟨⟨(R u65 Z126 65),Z1337,(R u40 Z2446 40),Z3935⟩,⟨(R Z510 u66 66),(R u32 (R (R Z1630 u16 16) u31 31) 32),(R (R (R Z2909 u104 104) u119 119) u128 128),Z4128⟩,⟨(R u82 Z907 82),(R (R (R Z2005 u104 104) u111 111) u119 119),Z3335,(R u82 Z907 82)⟩,⟨(R u82 Z1114 82),Z2228,Z3756,(R u82 Z1114 82)⟩⟩,⟨⟨(R u65 Z225 65),(R u32 Z1406 32),(R u123 Z2622 123),Z4017⟩,⟨(R u79 Z557 79),Z1779,Z2958,Z4159⟩,⟨(R Z964 u81 81),Z2067,Z3517,(R Z964 u81 81)⟩,⟨(R (R Z1179 u95 95) u119 119),(R Z2299 u61 61),Z3808,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R u79 Z328 79),(R Z1494 u95 95),(R (R Z2722 u55 55) u61 61),Z4046⟩,⟨Z653,(R u98 Z1839 98),(R u127 (R u123 Z3062 123) 127),Z653⟩,⟨(R u82 Z1012 82),(R u34 Z2119 34),Z3591,(R u82 Z1012 82)⟩,⟨Z1215,Z2332,Z3874,Z1215⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z1286 u81 81),Z2374,Z3913⟩,⟨(R u65 Z440 65),Z1533,Z2787,(R (R Z4112 u60 60) u124 124)⟩,⟨(R u80 (R u79 Z804 79) 80),(R u40 (R u34 Z1906 34) 40),(R u63 (R u32 Z3268 32) 63),(R u80 (R u79 Z804 79) 80)⟩,⟨(R Z1072 u81 81),(R Z2196 u59 59),Z3686,(R Z1072 u81 81)⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1364 u31 31) u59 59),Z2488,Z3944⟩,⟨Z522,(R u98 Z1735 98),Z2922,Z4132⟩,⟨Z924,(R (R Z2010 u111 111) u119 119),Z3382,Z924⟩,⟨Z1130,Z2250,Z3763,Z1130⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1445 u96 96) u124 124),Z2647,Z4025⟩,⟨(R Z588 u16 16),Z1791,Z2972,(R (R Z4163 u60 60) u124 124)⟩,⟨(R u18 Z971 18),Z2077,Z3538,(R u18 Z971 18)⟩,⟨(R u32 Z1184 32),Z2307,Z3823,(R u32 Z1184 32)⟩⟩,⟨⟨Z332,(R Z1498 u125 125),Z2745,Z4053⟩,⟨(R u79 Z658 79),Z1854,Z3194,(R u79 Z658 79)⟩,⟨Z1037,(R u34 Z2132 34),Z3614,Z1037⟩,⟨(R Z1229 u96 96),Z2339,Z3881,(R Z1229 u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u18 Z1302 18),Z2381,Z3917⟩,⟨(R u65 Z449 65),Z1545,(R Z2802 u114 114),Z4118⟩,⟨(R u80 (R u79 Z810 79) 80),(R u40 (R u34 Z1918 34) 40),Z3318,(R u80 (R u79 Z810 79) 80)⟩,⟨(R u18 Z1081 18),Z2205,Z3722,(R u18 Z1081 18)⟩⟩,⟨⟨Z173,(R u123 Z1382 123),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3951⟩,⟨Z542,Z1746,(R (R Z2938 u59 59) u61 61),Z4138⟩,⟨(R Z940 u17 17),(R u40 Z2018 40),Z3456,(R Z940 u17 17)⟩,⟨(R (R Z1154 u31 31) u55 55),Z2258,Z3789,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨Z275,Z1464,Z2680,Z4033⟩,⟨Z618,(R Z1796 u97 97),Z2998,(R (R Z4167 u60 60) u124 124)⟩,⟨(R u18 Z983 18),Z2096,Z3559,(R u18 Z983 18)⟩,⟨(R u32 Z1196 32),(R (R Z2323 u111 111) u125 125),Z3840,(R u32 Z1196 32)⟩⟩,⟨⟨(R u79 Z341 79),(R u32 Z1502 32),(R (R Z2750 u119 119) u125 125),Z4059⟩,⟨Z664,Z1867,Z3220,Z664⟩,⟨(R Z1046 u17 17),(R u98 Z2152 98),Z3618,(R Z1046 u17 17)⟩,⟨Z1242,Z2344,Z3885,Z1242⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u82 Z1323 82),(R u63 Z2394 63),Z3928⟩,⟨Z459,(R u32 Z1617 32),Z2872,(R (R Z4122 u60 60) u124 124)⟩,⟨(R (R u80 Z829 80) u96 96),(R Z1955 u104 104),Z3325,(R (R u80 Z829 80) u96 96)⟩,⟨(R u82 Z1103 82),(R u123 Z2216 123),Z3737,(R u82 Z1103 82)⟩⟩,⟨⟨Z194,Z1394,(R (R Z2615 u55 55) u59 59),Z3957⟩,⟨(R u79 Z550 79),Z1766,Z2947,Z4155⟩,⟨Z951,(R u40 Z2028 40),Z3493,Z951⟩,⟨Z1161,(R Z2273 u124 124),Z3800,Z1161⟩⟩,⟨⟨Z304,(R (R Z1473 u31 31) u61 61),(R (R Z2695 u114 114) u124 124),Z4040⟩,⟨(R u79 Z647 79),(R u40 (R u34 Z1810 34) 40),(R u127 (R u123 Z3055 123) 127),(R u79 Z647 79)⟩,⟨(R u82 Z1000 82),(R Z2112 u97 97),Z3577,(R u82 Z1000 82)⟩,⟨(R u32 Z1202 32),(R (R Z2328 u111 111) u125 125),Z3854,(R u32 Z1202 32)⟩⟩,⟨⟨Z345,Z1509,Z2757,Z4064⟩,⟨(R Z695 u16 16),Z1892,(R (R Z3225 u125 125) u128 128),(R Z695 u16 16)⟩,⟨Z1057,(R u98 Z2160 98),Z3635,Z1057⟩,⟨(R Z1260 u17 17),Z2358,Z3900,(R Z1260 u17 17)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1274,Z2367,Z3908⟩,⟨Z406,(R u32 Z1516 32),Z2781,Z4109⟩,⟨(R u80 (R u79 Z752 79) 80),(R Z1901 u97 97),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),(R u80 (R u79 Z752 79) 80)⟩,⟨Z1069,(R Z2191 u59 59),Z3647,Z1069⟩⟩,⟨⟨(R u65 Z127 65),Z1341,(R Z2458 u16 16),Z3936⟩,⟨Z512,(R u32 (R (R Z1631 u16 16) u31 31) 32),(R (R (R Z2910 u104 104) u119 119) u128 128),Z4129⟩,⟨(R u82 Z910 82),(R (R Z2006 u104 104) u111 111),Z3337,(R u82 Z910 82)⟩,⟨(R u82 Z1115 82),Z2230,Z3758,(R u82 Z1115 82)⟩⟩,⟨⟨(R u65 Z231 65),(R u32 Z1411 32),(R u123 Z2634 123),Z4022⟩,⟨Z562,Z1781,(R Z2963 u125 125),(R (R Z4160 u60 60) u124 124)⟩,⟨(R Z966 u81 81),Z2070,Z3521,(R Z966 u81 81)⟩,⟨(R (R Z1180 u95 95) u119 119),(R Z2300 u61 61),Z3810,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨Z329,(R (R Z1495 u95 95) u125 125),(R (R Z2724 u55 55) u61 61),Z4047⟩,⟨Z654,(R u98 Z1840 98),(R u127 (R u123 Z3063 123) 127),Z654⟩,⟨Z1023,(R u34 Z2125 34),Z3594,Z1023⟩,⟨Z1218,Z2333,Z3875,Z1218⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u18 Z1290 18),Z2375,Z3914⟩,⟨(R u65 Z443 65),Z1534,Z2788,Z4113⟩,⟨(R u80 (R u79 Z805 79) 80),(R u34 Z1911 34),(R u63 (R u32 Z3273 32) 63),(R u80 (R u79 Z805 79) 80)⟩,⟨(R Z1074 u81 81),Z2198,Z3718,(R Z1074 u81 81)⟩⟩,⟨⟨Z139,(R (R Z1366 u31 31) u59 59),Z2499,Z3945⟩,⟨Z532,(R u98 Z1736 98),(R (R Z2933 u59 59) u61 61),Z4135⟩,⟨Z926,(R u40 Z2013 40),Z3427,Z926⟩,⟨Z1132,Z2253,Z3765,Z1132⟩⟩,⟨⟨(R u65 Z238 65),Z1447,Z2654,Z4028⟩,⟨(R Z590 u16 16),(R Z1793 u97 97),(R (R Z2989 u50 50) u60 60),Z4164⟩,⟨(R u18 Z972 18),Z2080,Z3539,(R u18 Z972 18)⟩,⟨(R u32 Z1187 32),Z2309,Z3830,(R u32 Z1187 32)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z1499 u95 95) u125 125),(R (R Z2747 u119 119) u125 125),Z4054⟩,⟨(R u79 Z659 79),Z1855,(R Z3199 u61 61),(R u79 Z659 79)⟩,⟨Z1038,(R u98 Z2145 98),Z3615,Z1038⟩,⟨(R Z1234 u96 96),Z2341,Z3882,(R Z1234 u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u82 Z1316 82),(R u63 Z2385 63),Z3922⟩,⟨(R u65 Z450 65),Z1546,(R Z2804 u114 114),Z4119⟩,⟨(R u80 (R u79 Z812 79) 80),(R u98 Z1936 98),Z3319,(R u80 (R u79 Z812 79) 80)⟩,⟨(R u18 Z1083 18),(R u123 Z2210 123),Z3724,(R u18 Z1083 18)⟩⟩,⟨⟨Z176,(R u123 Z1383 123),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3952⟩,⟨(R u79 Z543 79),Z1754,(R u123 Z2940 123),(R (R Z4139 u60 60) u124 124)⟩,⟨Z948,(R u40 Z2019 40),Z3458,Z948⟩,⟨(R (R Z1155 u31 31) u55 55),Z2262,Z3791,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨(R Z294 u66 66),(R (R Z1469 u31 31) u61 61),Z2683,Z4034⟩,⟨Z628,Z1799,(R (R Z3013 u114 114) u124 124),Z628⟩,⟨(R u18 Z985 18),Z2097,Z3572,(R u18 Z985 18)⟩,⟨(R u32 Z1197 32),(R Z2324 u111 111),Z3847,(R u32 Z1197 32)⟩⟩,⟨⟨Z342,(R u32 Z1503 32),(R (R Z2752 u119 119) u125 125),Z4060⟩,⟨Z669,Z1880,Z3222,Z669⟩,⟨Z1051,(R u98 Z2154 98),Z3619,Z1051⟩,⟨Z1245,Z2345,Z3886,Z1245⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u82 Z1325 82),(R u63 Z2396 63),Z3929⟩,⟨Z460,(R u32 (R (R Z1627 u16 16) u31 31) 32),(R u40 Z2875 40),Z4123⟩,⟨(R u18 Z890 18),Z1958,Z3328,(R u18 Z890 18)⟩,⟨(R u82 Z1107 82),(R Z2218 u111 111),Z3738,(R u82 Z1107 82)⟩⟩,⟨⟨(R u1 Z206 1),(R u32 Z1395 32),(R (R Z2616 u55 55) u59 59),Z3958⟩,⟨(R u79 Z551 79),(R Z1768 u33 33),Z2948,(R (R Z4156 u60 60) u124 124)⟩,⟨Z960,(R u40 Z2031 40),Z3495,Z960⟩,⟨Z1167,Z2276,Z3801,Z1167⟩⟩,⟨⟨Z307,Z1479,(R (R Z2697 u114 114) u124 124),Z4041⟩,⟨(R u79 Z648 79),(R u98 Z1827 98),(R u127 (R u123 Z3056 123) 127),(R u79 Z648 79)⟩,⟨(R u82 Z1007 82),(R Z2114 u97 97),Z3578,(R u82 Z1007 82)⟩,⟨Z1211,Z2329,Z3861,Z1211⟩⟩,⟨⟨(R u79 Z346 79),Z1510,Z2761,Z4103⟩,⟨(R u80 Z700 80),Z1893,(R (R Z3226 u125 125) u128 128),(R u80 Z700 80)⟩,⟨Z1058,Z2166,Z3639,Z1058⟩,⟨Z1262,Z2359,Z3901,Z1262⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1280,Z2369,Z3909⟩,⟨(R u1 Z417 1),Z1525,Z2782,Z4110⟩,⟨(R u80 (R u79 Z755 79) 80),(R Z1903 u97 97),(R u63 Z3266 63),(R u80 (R u79 Z755 79) 80)⟩,⟨(R Z1070 u81 81),(R Z2193 u59 59),Z3682,(R Z1070 u81 81)⟩⟩,⟨⟨(R u65 Z128 65),Z1343,(R u80 Z2474 80),(R (R Z3938 u60 60) u124 124)⟩,⟨Z515,(R u32 (R Z1632 u16 16) 32),Z2912,Z4130⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R (R Z2008 u104 104) u111 111) u119 119),Z3339,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u82 Z1120 82),Z2236,Z3760,(R u82 Z1120 82)⟩⟩,⟨⟨(R u65 Z232 65),Z1423,(R u123 Z2635 123),Z4023⟩,⟨Z565,Z1789,Z2965,Z4161⟩,⟨(R Z967 u81 81),Z2074,Z3524,(R Z967 u81 81)⟩,⟨(R (R Z1181 u95 95) u119 119),(R Z2301 u61 61),Z3813,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z330,(R (R Z1496 u95 95) u125 125),(R (R Z2726 u55 55) u61 61),(R (R Z4048 u60 60) u124 124)⟩,⟨(R u79 Z656 79),(R Z1850 u104 104),(R (R u123 Z3068 123) u124 124),(R u79 Z656 79)⟩,⟨Z1025,(R u34 Z2126 34),Z3596,Z1025⟩,⟨Z1224,Z2336,Z3879,Z1224⟩⟩⟩,⟨⟨⟨Z88,(R u18 Z1293 18),Z2377,Z3915⟩,⟨(R u65 Z446 65),Z1535,Z2793,Z4114⟩,⟨(R u80 (R u79 Z807 79) 80),(R u40 (R u34 Z1916 34) 40),(R u63 (R u32 Z3274 32) 63),(R u80 (R u79 Z807 79) 80)⟩,⟨Z1076,(R u123 Z2199 123),Z3719,Z1076⟩⟩,⟨⟨Z146,(R (R Z1367 u31 31) u59 59),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3949⟩,⟨(R Z534 u15 15),(R u98 Z1739 98),(R (R Z2934 u59 59) u61 61),Z4136⟩,⟨Z935,(R u40 Z2015 40),Z3432,Z935⟩,⟨(R (R Z1151 u31 31) u55 55),Z2254,Z3784,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z239 65),Z1452,(R (R Z2673 u50 50) u60 60),Z4030⟩,⟨(R Z591 u16 16),(R Z1794 u97 97),(R (R Z2991 u50 50) u60 60),(R (R Z4165 u60 60) u124 124)⟩,⟨(R u18 Z974 18),Z2083,Z3540,(R u18 Z974 18)⟩,⟨(R u32 Z1190 32),Z2311,Z3835,(R u32 Z1190 32)⟩⟩,⟨⟨(R u79 Z335 79),Z1500,(R (R Z2748 u119 119) u125 125),Z4055⟩,⟨(R u79 Z660 79),Z1862,(R Z3200 u61 61),(R u79 Z660 79)⟩,⟨Z1039,(R u98 Z2148 98),Z3616,Z1039⟩,⟨Z1235,Z2342,Z3883,Z1235⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u82 Z1319 82),(R u63 Z2388 63),Z3923⟩,⟨(R u65 Z452 65),(R Z1547 u96 96),(R Z2805 u114 114),Z4120⟩,⟨(R u80 Z816 80),(R u98 Z1937 98),Z3320,(R u80 Z816 80)⟩,⟨(R u18 Z1088 18),Z2211,Z3733,(R u18 Z1088 18)⟩⟩,⟨⟨(R Z190 u66 66),(R u123 Z1387 123),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3955⟩,⟨(R u79 Z544 79),Z1763,(R u123 Z2941 123),Z4140⟩,⟨Z949,(R u40 Z2020 40),Z3488,Z949⟩,⟨Z1156,Z2267,Z3792,Z1156⟩⟩,⟨⟨(R Z298 u66 66),(R (R Z1470 u31 31) u61 61),Z2692,Z4038⟩,⟨(R u79 Z645 79),(R u40 (R u34 Z1800 34) 40),(R (R Z3015 u114 114) u124 124),(R u79 Z645 79)⟩,⟨(R u18 Z986 18),Z2103,Z3574,(R u18 Z986 18)⟩,⟨(R u32 Z1199 32),(R (R Z2325 u111 111) u125 125),Z3848,(R u32 Z1199 32)⟩⟩,⟨⟨(R u79 Z343 79),(R u32 Z1504 32),Z2753,Z4061⟩,⟨Z671,Z1881,Z3223,Z671⟩,⟨Z1052,(R u98 Z2157 98),Z3620,Z1052⟩,⟨Z1248,Z2356,Z3895,Z1248⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u82 Z1329 82),(R u63 Z2399 63),Z3930⟩,⟨Z472,(R u32 (R Z1628 u31 31) 32),(R (R (R Z2906 u104 104) u119 119) u128 128),Z4124⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R Z1984 u55 55),Z3331,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u82 Z1109 82),Z2223,Z3739,(R u82 Z1109 82)⟩⟩,⟨⟨(R u1 Z207 1),(R u32 Z1399 32),(R (R Z2619 u55 55) u59 59),(R (R Z3959 u60 60) u124 124)⟩,⟨(R u79 Z555 79),Z1777,(R u123 Z2952 123),Z4157⟩,⟨Z961,Z2064,Z3496,Z961⟩,⟨(R Z1176 u95 95),Z2294,Z3803,(R Z1176 u95 95)⟩⟩,⟨⟨Z310,Z1481,Z2700,Z4044⟩,⟨Z651,(R u98 Z1828 98),(R u127 (R u123 Z3057 123) 127),Z651⟩,⟨(R u82 Z1009 82),(R Z2115 u97 97),Z3579,(R u82 Z1009 82)⟩,⟨Z1212,Z2330,Z3866,Z1212⟩⟩,⟨⟨Z349,(R u32 Z1512 32),Z2762,Z4104⟩,⟨(R u80 Z701 80),Z1894,(R (R Z3227 u125 125) u128 128),(R u80 Z701 80)⟩,⟨Z1063,Z2170,Z3641,Z1063⟩,⟨Z1267,Z2361,Z3902,Z1267⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z1285 u81 81),Z2371,Z3912⟩,⟨(R u1 Z420 1),Z1532,Z2783,Z4111⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z1905,(R u63 Z3267 63),(R (R (R u79 Z776 79) u95 95) u111 111)⟩,⟨(R Z1071 u81 81),(R Z2195 u59 59),Z3684,(R Z1071 u81 81)⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1363 u31 31) u59 59),(R (R (R Z2482 u104 104) u111 111) u128 128),Z3939⟩,⟨Z520,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2921,(R (R Z4131 u60 60) u124 124)⟩,⟨Z917,(R (R (R Z2009 u104 104) u111 111) u119 119),Z3341,Z917⟩,⟨Z1129,Z2241,Z3762,Z1129⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1443 u96 96) u124 124),(R Z2643 u119 119),Z4024⟩,⟨Z568,Z1790,Z2971,Z4162⟩,⟨Z970,Z2076,Z3536,Z970⟩,⟨Z1182,(R Z2302 u61 61),Z3817,Z1182⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z1497 u95 95) u125 125),Z2736,Z4049⟩,⟨(R u79 Z657 79),Z1852,Z3177,(R u79 Z657 79)⟩,⟨Z1027,(R u34 Z2131 34),Z3602,Z1027⟩,⟨Z1227,Z2338,Z3880,Z1227⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u18 Z1299 18),Z2380,(R (R Z3916 u60 60) u124 124)⟩,⟨(R u65 Z447 65),Z1536,Z2794,Z4115⟩,⟨(R u80 (R u79 Z808 79) 80),(R u40 (R u34 Z1917 34) 40),Z3317,(R u80 (R u79 Z808 79) 80)⟩,⟨(R u18 Z1077 18),(R u123 Z2204 123),Z3721,(R u18 Z1077 18)⟩⟩,⟨⟨Z159,Z1381,Z2525,Z3950⟩,⟨(R u79 Z539 79),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2935 u59 59) u61 61),Z4137⟩,⟨Z936,(R u40 Z2016 40),Z3434,Z936⟩,⟨(R (R Z1153 u31 31) u55 55),Z2256,Z3787,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨Z244,Z1455,Z2679,(R (R Z4032 u60 60) u124 124)⟩,⟨Z615,(R Z1795 u97 97),Z2997,Z4166⟩,⟨(R u18 Z981 18),Z2091,Z3543,(R u18 Z981 18)⟩,⟨(R u32 Z1191 32),Z2320,Z3837,(R u32 Z1191 32)⟩⟩,⟨⟨(R u79 Z340 79),(R u32 Z1501 32),(R Z2749 u119 119),Z4056⟩,⟨Z663,Z1866,(R Z3201 u61 61),Z663⟩,⟨(R Z1044 u17 17),(R u98 Z2151 98),Z3617,(R Z1044 u17 17)⟩,⟨Z1239,Z2343,Z3884,Z1239⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u82 Z1322 82),(R u63 Z2390 63),Z3924⟩,⟨Z455,(R Z1552 u96 96),Z2859,Z4121⟩,⟨(R u80 Z821 80),(R u98 Z1948 98),Z3324,(R u80 Z821 80)⟩,⟨(R u18 Z1089 18),(R u123 Z2212 123),Z3735,(R u18 Z1089 18)⟩⟩,⟨⟨(R Z193 u66 66),(R Z1388 u95 95),Z2594,Z3956⟩,⟨(R u79 Z545 79),Z1765,(R u123 Z2942 123),Z4154⟩,⟨Z950,(R u40 Z2021 40),Z3491,Z950⟩,⟨Z1158,(R Z2270 u124 124),Z3793,Z1158⟩⟩,⟨⟨Z300,(R (R Z1471 u31 31) u61 61),(R (R Z2694 u114 114) u124 124),Z4039⟩,⟨(R u79 Z646 79),(R u34 Z1802 34),(R (R Z3017 u114 114) u124 124),(R u79 Z646 79)⟩,⟨(R u82 Z997 82),Z2109,Z3575,(R u82 Z997 82)⟩,⟨(R u32 Z1200 32),(R (R Z2326 u111 111) u125 125),Z3849,(R u32 Z1200 32)⟩⟩,⟨⟨(R u79 Z344 79),Z1506,Z2755,(R (R Z4063 u60 60) u124 124)⟩,⟨(R Z694 u16 16),Z1886,(R (R Z3224 u125 125) u128 128),(R Z694 u16 16)⟩,⟨Z1053,(R u98 Z2158 98),Z3632,Z1053⟩,⟨Z1251,Z2357,Z3896,Z1251⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u82 Z1332 82),Z2435,Z3934⟩,⟨(R Z506 u66 66),(R u32 (R (R Z1629 u16 16) u31 31) 32),(R (R Z2907 u119 119) u128 128),Z4127⟩,⟨(R u82 Z906 82),Z1997,Z3333,(R u82 Z906 82)⟩,⟨(R u82 Z1113 82),Z2224,Z3741,(R u82 Z1113 82)⟩⟩,⟨⟨(R u1 Z211 1),(R u32 Z1400 32),(R (R Z2620 u55 55) u59 59),Z3960⟩,⟨(R u79 Z556 79),Z1778,(R u123 Z2953 123),Z4158⟩,⟨Z962,Z2065,Z3498,Z962⟩,⟨(R (R Z1177 u95 95) u119 119),(R Z2297 u61 61),Z3806,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R Z322 u15 15),Z1490,(R (R Z2721 u55 55) u61 61),Z4045⟩,⟨Z652,(R u98 Z1829 98),(R u127 (R u123 Z3061 123) 127),Z652⟩,⟨(R u82 Z1011 82),(R Z2116 u97 97),Z3589,(R u82 Z1011 82)⟩,⟨Z1214,Z2331,Z3873,Z1214⟩⟩,⟨⟨(R u80 Z387 80),(R u32 Z1513 32),(R Z2776 u50 50),Z4105⟩,⟨(R u80 Z713 80),Z1898,(R Z3228 u125 125),(R u80 Z713 80)⟩,⟨Z1064,Z2172,Z3642,Z1064⟩,⟨Z1268,Z2363,Z3906,Z1268⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
