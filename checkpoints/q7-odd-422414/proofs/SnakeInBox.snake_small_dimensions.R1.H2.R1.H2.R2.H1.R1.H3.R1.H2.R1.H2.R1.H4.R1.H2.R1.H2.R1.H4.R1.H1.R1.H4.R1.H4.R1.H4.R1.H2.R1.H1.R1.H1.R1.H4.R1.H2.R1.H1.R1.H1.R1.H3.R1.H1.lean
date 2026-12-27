import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s2573409 : Store4 := (node (node (node (node (node (lf 155659) (lf 16443449557) (lf 105563585773596) (lf 155659)) (node (lf 1253401) (lf 14832738461) (lf 1253401) (lf 1253401)) (node (lf 1548429) (lf 1958119) (lf 1548429) (lf 1548429)) (node (lf 12953559227) (lf 3359031) (lf 12953559227) (lf 12953559227))) (node (node (lf 110511187435657) (lf 53332287348821) (lf 117660227125306) (lf 110511187435657)) (node (lf 8117414157133615939724) (lf 123709958062240) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 11879702673) (lf 13724936101522781667380) (lf 11879702673) (lf 11879702673)) (node (lf 106115288670369) (lf 3359063) (lf 106115288670369) (lf 106115288670369))) (node (node (lf 3154239499) (lf 136904298930389) (lf 138553498501216) (lf 3154239499)) (node (lf 123708011454621) (lf 136905372803303) (lf 123708011454621) (lf 123708011454621)) (node (lf 1499191) (lf 136905574121656) (lf 1499191) (lf 1499191)) (node (lf 126457260597382) (lf 3375473) (lf 126457260597382) (lf 126457260597382))) (node (node (lf 14161436819) (lf 122060556353738) (lf 14161436819) (lf 14161436819)) (node (lf 1400875) (lf 129757540335786) (lf 1400875) (lf 1400875)) (node (lf 66524816023577) (lf 1958111) (lf 66524816023577) (lf 66524816023577)) (node (lf 794697) (lf 102264245534736) (lf 794697) (lf 794697)))) (node (node (node (lf 1204363) (lf 1761367) (lf 1523770) (lf 1204363)) (node (lf 1269787) (lf 123709890863261) (lf 1269787) (lf 1269787)) (node (lf 1433647) (lf 132507124990184) (lf 1433647) (lf 1433647)) (node (lf 16980091067) (lf 3375425) (lf 16980091067) (lf 16980091067))) (node (node (lf 2885804043) (lf 53332287348761) (lf 133053390143546) (lf 2885804043)) (node (lf 53328528777241) (lf 16242229475) (lf 53328528777241) (lf 53328528777241)) (node (lf 16174686353) (lf 139104933028053) (lf 16174686353) (lf 16174686353)) (node (lf 106115221553312) (lf 3490145) (lf 106115221553312) (lf 106115221553312))) (node (node (lf 1187857) (lf 123709622395033) (lf 138554706460786) (lf 1187857)) (node (lf 123708011454609) (lf 136355549880520) (lf 123708011454609) (lf 123708011454609)) (node (lf 101717107957911) (lf 1024059) (lf 101717107957911) (lf 101717107957911)) (node (lf 14564270217) (lf 3252619) (lf 14564270217) (lf 14564270217))) (node (node (lf 116558702747794) (lf 122059885199514) (lf 116558702747794) (lf 116558702747794)) (node (lf 12550758539) (lf 200119438647372) (lf 12550758539) (lf 12550758539)) (node (lf 105565532897432) (lf 3514795) (lf 105565532897432) (lf 105565532897432)) (node (lf 7584096273) (lf 133050571571216) (lf 7584096273) (lf 7584096273)))) (node (node (node (lf 11208302727) (lf 1540278906820018198) (lf 1884262) (lf 11208302727)) (node (lf 10537361547) (lf 1827031) (lf 10537361547) (lf 10537361547)) (node (lf 1071953480082866318) (lf 1990771) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 139101174472861) (lf 3506497) (lf 139101174472861) (lf 139101174472861))) (node (node (lf 11476885643) (lf 123709622509781) (lf 131954281152576) (lf 11476885643)) (node (lf 35736342700049) (lf 131407277777063) (lf 35736342700049) (lf 35736342700049)) (node (lf 133603213631667) (lf 138555110105300) (lf 133603213631667) (lf 133603213631667)) (node (lf 1745101) (lf 3228003) (lf 1745101) (lf 1745101))) (node (node (lf 792721505079378060) (lf 14967087315) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 1368103) (lf 15906660555) (lf 1368103) (lf 1368103)) (node (lf 101167352037526) (lf 14020088509751603462204) (lf 101167352037526) (lf 101167352037526)) (node (lf 630797) (lf 3187075) (lf 630797) (lf 630797))) (node (node (lf 100615582834835) (lf 68725987057693) (lf 100615582834835) (lf 100615582834835)) (node (lf 12550791339) (lf 16980484301) (lf 12550791339) (lf 12550791339)) (node (lf 102816351084699) (lf 3391773) (lf 102816351084699) (lf 102816351084699)) (node (lf 16309215443) (lf 1245208) (lf 16309215443) (lf 16309215443)))) (node (node (node (lf 11208417415) (lf 999917878962176150) (lf 2064508) (lf 11208417415)) (node (lf 837755303000948874) (lf 123709890961569) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 35737416622097) (lf 134156727894194) (lf 35737416622097) (lf 35737416622097)) (node (lf 1441187618913452064) (lf 3227973) (lf 1441187618913452064) (lf 1441187618913452064))) (node (node (lf 10537279629) (lf 136904298930391) (lf 126458870415456) (lf 10537279629)) (node (lf 88521223381137) (lf 1071984270166769830) (lf 88521223381137) (lf 88521223381137)) (node (lf 133053122240658) (lf 1693419987324829752) (lf 133053122240658) (lf 133053122240658)) (node (lf 118210990497927) (lf 3457383) (lf 118210990497927) (lf 118210990497927))) (node (node (lf 12013723795) (lf 14832787611) (lf 12013723795) (lf 12013723795)) (node (lf 127005875364007) (lf 15235375275) (lf 127005875364007) (lf 127005875364007)) (node (lf 35737953558553) (lf 139104597410012) (lf 35737953558553) (lf 35737953558553)) (node (lf 15906611405) (lf 83572547584016) (lf 15906611405) (lf 15906611405))) (node (node (lf 118209782145171) (lf 15101304989) (lf 118209782145171) (lf 118209782145171)) (node (lf 1400973) (lf 16980517101) (lf 1400973) (lf 1400973)) (node (lf 102816283967642) (lf 3359023) (lf 102816283967642) (lf 102816283967642)) (node (lf 14564368595) (lf 123155503644696) (lf 14564368595) (lf 14564368595))))) (node (node (node (node (lf 141838208024582) (lf 14564368533) (lf 123155772080156) (lf 141838208024582)) (node (lf 6789122479188201341064) (lf 16980353181) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1941693) (lf 1958063) (lf 1941693) (lf 1941693)) (node (lf 106115557187741) (lf 3506487) (lf 106115557187741) (lf 106115557187741))) (node (node (lf 109961364447366) (lf 48934106603545) (lf 123157785346106) (lf 109961364447366)) (node (lf 1318945) (lf 1859683) (lf 1318945) (lf 1318945)) (node (lf 16174686383) (lf 139104933028083) (lf 16174686383) (lf 16174686383)) (node (lf 106115490054320) (lf 3490135) (lf 106115490054320) (lf 106115490054320))) (node (node (lf 96216999387275) (lf 123709622493337) (lf 131956831289446) (lf 96216999387275)) (node (lf 106113677861009) (lf 136904835915977) (lf 106113677861009) (lf 106113677861009)) (node (lf 1396146674501828646) (lf 136905573990584) (lf 1396146674501828646) (lf 1396146674501828646)) (node (lf 14564270279) (lf 3457393) (lf 14564270279) (lf 14564270279))) (node (node (lf 29139004497941) (lf 122060556353690) (lf 29139004497941) (lf 29139004497941)) (node (lf 163831125205002) (lf 130857051963562) (lf 163831125205002) (lf 163831125205002)) (node (lf 106115288719513) (lf 1949918) (lf 106115288719513) (lf 106115288719513)) (node (lf 925793) (lf 105562780467216) (lf 925793) (lf 925793)))) (node (node (node (lf 9799024774) (lf 48934106488855) (lf 1572928) (lf 9799024774)) (node (lf 102814874558611) (lf 139103322218653) (lf 102814874558611) (lf 102814874558611)) (node (lf 1360113478899417126) (lf 132507124990128) (lf 1360113478899417126) (lf 1360113478899417126)) (node (lf 139100906021021) (lf 3408193) (lf 139100906021021) (lf 139100906021021))) (node (node (lf 10403045515) (lf 48934106505241) (lf 136351925076026) (lf 10403045515)) (node (lf 35736342732817) (lf 1612345848116297798) (lf 35736342732817) (lf 35736342732817)) (node (lf 132504104607889) (lf 138555110105330) (lf 132504104607889) (lf 132504104607889)) (node (lf 178126521466952) (lf 3514795) (lf 178126521466952) (lf 178126521466952))) (node (node (lf 6493974569610265067656) (lf 136904298930329) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 1008894837687255184) (lf 16040960227) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 100617327796375) (lf 942139) (lf 100617327796375) (lf 100617327796375)) (node (lf 15638012041) (lf 3375481) (lf 15638012041) (lf 15638012041))) (node (node (lf 1237015) (lf 1810525) (lf 1237015) (lf 1237015)) (node (lf 1532075) (lf 16980517101) (lf 1532075) (lf 1532075)) (node (lf 1531963) (lf 3547567) (lf 1531963) (lf 1531963)) (node (lf 1728595) (lf 136349106503696) (lf 1728595) (lf 1728595)))) (node (node (node (lf 10134610055) (lf 119311441748119) (lf 1966192) (lf 10134610055)) (node (lf 12550643867) (lf 1843297) (lf 12550643867) (lf 12550643867)) (node (lf 1071953480082833550) (lf 134706483716275) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 16980091037) (lf 3522881) (lf 16980091037) (lf 16980091037))) (node (node (lf 13624369291) (lf 136903762043093) (lf 136352327729216) (lf 13624369291)) (node (lf 53328528744465) (lf 128108608413863) (lf 53328528744465) (lf 53328528744465)) (node (lf 133602945163411) (lf 1693419988130267224) (lf 133602945163411) (lf 133602945163411)) (node (lf 14228750536) (lf 3342691) (lf 14228750536) (lf 14228750536))) (node (node (lf 792721505079361672) (lf 14967087307) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 56628003282983) (lf 15906463915) (lf 56628003282983) (lf 56628003282983)) (node (lf 100617260679318) (lf 139104664527069) (lf 100617260679318) (lf 100617260679318)) (node (lf 14832738507) (lf 3391869) (lf 14832738507) (lf 14832738507))) (node (node (lf 118207768879251) (lf 15101305045) (lf 118207768879251) (lf 118207768879251)) (node (lf 12550758539) (lf 2072813) (lf 12550758539) (lf 12550758539)) (node (lf 103366643826858) (lf 3178789) (lf 103366643826858) (lf 103366643826858)) (node (lf 14430134419) (lf 100065759117336) (lf 14430134419) (lf 14430134419)))) (node (node (node (lf 13355901063) (lf 999917878962077846) (lf 105565330604086) (lf 13355901063)) (node (lf 85837127663781805736280084) (lf 123709958095064) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 62126769446959) (lf 134156727763122) (lf 62126769446959) (lf 62126769446959)) (node (lf 1441187618913386528) (lf 3260741) (lf 1441187618913386528) (lf 1441187618913386528))) (node (node (lf 112710479126669) (lf 123709622509721) (lf 131956428636256) (lf 112710479126669)) (node (lf 123705863938201) (lf 1071983720075411622) (lf 123705863938201) (lf 123705863938201)) (node (lf 133053390676114) (lf 136905641238745) (lf 133053390676114) (lf 133053390676114)) (node (lf 127007083520135) (lf 3539303) (lf 127007083520135) (lf 127007083520135))) (node (node (lf 14161207443) (lf 14832722075) (lf 14161207443) (lf 14161207443)) (node (lf 127005875298439) (lf 130857723248842) (lf 127005875298439) (lf 127005875298439)) (node (lf 66524816023607) (lf 139104597409980) (lf 66524816023607) (lf 66524816023607)) (node (lf 183623408467982) (lf 85771570872336) (lf 183623408467982) (lf 183623408467982))) (node (node (lf 118209782145159) (lf 16980353237) (lf 118209782145159) (lf 118209782145159)) (node (lf 1941675) (lf 1974511) (lf 1941675) (lf 1941675)) (node (lf 1548349) (lf 3440943) (lf 1548349) (lf 1548349)) (node (lf 14832804051) (lf 131951596797976) (lf 14832804051) (lf 14832804051))))) (node (node (node (node (lf 1138823) (lf 16443482325) (lf 1425454) (lf 1138823)) (node (lf 7969822186296669536392) (lf 139103322218709) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1941645) (lf 16040911023) (lf 1941645) (lf 1941645)) (node (lf 139101174472891) (lf 3522871) (lf 139101174472891) (lf 139101174472891))) (node (node (lf 1006739467) (lf 53332287348809) (lf 126456320278586) (lf 1006739467)) (node (lf 18143888220177) (lf 23757471843) (lf 18143888220177) (lf 18143888220177)) (node (lf 12953460881) (lf 136905641320661) (lf 12953460881) (lf 12953460881)) (node (lf 106115490054304) (lf 3318163) (lf 106115490054304) (lf 106115490054304))) (node (node (lf 96216999387271) (lf 136903762026649) (lf 133057014022256) (lf 96216999387271)) (node (lf 123705863905425) (lf 136905372803273) (lf 123705863905425) (lf 123705863905425)) (node (lf 1396146674501828630) (lf 136904768684216) (lf 1396146674501828630) (lf 1396146674501828630)) (node (lf 15638012103) (lf 3539313) (lf 15638012103) (lf 15638012103))) (node (node (lf 10182981059645284720658) (lf 122060556288154) (lf 10182981059645284720658) (lf 10182981059645284720658)) (node (lf 12550791339) (lf 1941613) (lf 12550791339) (lf 12550791339)) (node (lf 136902151184567) (lf 3326211) (lf 136902151184567) (lf 136902151184567)) (node (lf 794641) (lf 123154966773776) (lf 794641) (lf 794641)))) (node (node (node (lf 1105927) (lf 1540279456911474758) (lf 1753174) (lf 1105927)) (node (lf 10537361555) (lf 1843423) (lf 10537361555) (lf 10537361555)) (node (lf 1360113478899384334) (lf 132507124957360) (lf 1360113478899384334) (lf 1360113478899384334)) (node (lf 12953559197) (lf 3440961) (lf 12953559197) (lf 12953559197))) (node (node (lf 11476787339) (lf 66526426882073) (lf 138550948364346) (lf 11476787339)) (node (lf 53328528777233) (lf 1612345848116068390) (lf 53328528777233) (lf 53328528777233)) (node (lf 1466419) (lf 136355885498580) (lf 1466419) (lf 1466419)) (node (lf 1679561) (lf 3539297) (lf 1679561) (lf 1679561))) (node (node (lf 720655664502898824) (lf 136903761928345) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1008911880453062800) (lf 16040960203) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 101167352135846) (lf 2072701) (lf 101167352135846) (lf 101167352135846)) (node (lf 1679563) (lf 3424633) (lf 1679563) (lf 1679563))) (node (node (lf 47830433718291) (lf 53332555767837) (lf 47830433718291) (lf 47830433718291)) (node (lf 1400971) (lf 16175177933) (lf 1400971) (lf 1400971)) (node (lf 103916399648939) (lf 3244301) (lf 103916399648939) (lf 103916399648939)) (node (lf 14430150867) (lf 138548129792016) (lf 14430150867) (lf 14430150867)))) (node (node (node (lf 11208351879) (lf 122610110881943) (lf 1982578) (lf 11208351879)) (node (lf 12550627475) (lf 1585320401323098144) (lf 12550627475) (lf 12550627475)) (node (lf 1071952929991475342) (lf 134706483585203) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1581121) (lf 3547567) (lf 1581121) (lf 1581121))) (node (node (lf 13624500363) (lf 119311441764505) (lf 138551351017536) (lf 13624500363)) (node (lf 53330676293657) (lf 1071984270166999238) (lf 53330676293657) (lf 53330676293657)) (node (lf 133603213598867) (lf 1693419988130267192) (lf 133603213598867) (lf 133603213598867)) (node (lf 6912925767) (lf 3359079) (lf 6912925767) (lf 6912925767))) (node (node (lf 12013707411) (lf 14967087259) (lf 12013707411) (lf 12013707411)) (node (lf 56628540203047) (lf 16040878283) (lf 56628540203047) (lf 56628540203047)) (node (lf 1515577) (lf 139104664395965) (lf 1515577) (lf 1515577)) (node (lf 15906480331) (lf 3416479) (lf 15906480331) (lf 15906480331))) (node (node (lf 100615582834823) (lf 15101305037) (lf 100615582834823) (lf 100615582834823)) (node (lf 1450155) (lf 1941709) (lf 1450155) (lf 1450155)) (node (lf 103366643826842) (lf 3309861) (lf 103366643826842) (lf 103366643826842)) (node (lf 16309182611) (lf 102264782405656) (lf 16309182611) (lf 16309182611)))) (node (node (node (lf 13356032135) (lf 999917328870719638) (lf 123157516910646) (lf 13356032135)) (node (lf 85837127663781805736280076) (lf 1013431976714764448) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 62125695688721) (lf 133605831098546) (lf 62125695688721) (lf 62125695688721)) (node (lf 1441187618644951072) (lf 3293509) (lf 1441187618644951072) (lf 1441187618644951072))) (node (node (lf 1171471) (lf 136903762043081) (lf 133055940280416) (lf 1171471)) (node (lf 106113677893777) (lf 1908841) (lf 106113677893777) (lf 106113677893777)) (node (lf 3557187605) (lf 136905641238713) (lf 3557187605) (lf 3557187605)) (node (lf 127008023044231) (lf 3244397) (lf 127008023044231) (lf 127008023044231))) (node (node (lf 12013756563) (lf 14967005387) (lf 12013756563) (lf 12013756563)) (node (lf 100067236438150) (lf 130857723248810) (lf 100067236438150) (lf 100067236438150)) (node (lf 66524279136297) (lf 139104597278908) (lf 66524279136297) (lf 66524279136297)) (node (lf 794701) (lf 1179664) (lf 794701) (lf 794701))) (node (node (lf 819738705199775878) (lf 14832803997) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 1548465) (lf 16175194343) (lf 1548465) (lf 1548465)) (node (lf 35738222026781) (lf 3457327) (lf 35738222026781) (lf 35738222026781)) (node (lf 16443416787) (lf 136349643374616) (lf 16443416787) (lf 16443416787))))) (node (node (node (node (lf 1204359) (lf 16443416725) (lf 1490998) (lf 1204359)) (node (lf 7969822190145161576584) (lf 139103322218701) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1062952877965000844) (lf 1657386792527921200) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 12685107357) (lf 3350935) (lf 12685107357) (lf 12685107357))) (node (node (lf 5033271307) (lf 66526963769431) (lf 131953878499386) (lf 5033271307)) (node (lf 35736342732825) (lf 16309346531) (lf 35736342732825) (lf 35736342732825)) (node (lf 16174817457) (lf 139104664576213) (lf 16174817457) (lf 16174817457)) (node (lf 106115489988768) (lf 3440993) (lf 106115489988768) (lf 106115489988768))) (node (node (lf 95667109314694) (lf 136904298930377) (lf 138554572243056) (lf 95667109314694)) (node (lf 123708011454617) (lf 131957033582792) (lf 123708011454617) (lf 123708011454617)) (node (lf 1396146674501730326) (lf 1024115) (lf 1396146674501730326) (lf 1396146674501730326)) (node (lf 15638143177) (lf 3309941) (lf 15638143177) (lf 15638143177))) (node (node (lf 86321931657363) (lf 120960373571738) (lf 86321931657363) (lf 86321931657363)) (node (lf 1433771) (lf 68727060930637) (lf 1433771) (lf 1433771)) (node (lf 136901614297241) (lf 3482023) (lf 136901614297241) (lf 136901614297241)) (node (lf 925713) (lf 131951059927056) (lf 925713) (lf 925713)))) (node (node (node (lf 9597689991) (lf 1540279456911376406) (lf 1835104) (lf 9597689991)) (node (lf 102814874558603) (lf 15101321431) (lf 102814874558603) (lf 102814874558603)) (node (lf 1071953480082866342) (lf 132506990739632) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 16980123837) (lf 3473729) (lf 16980123837) (lf 16980123837))) (node (node (lf 13624270987) (lf 66526963769369) (lf 123158187999296) (lf 13624270987)) (node (lf 53330676293661) (lf 1612345298024710182) (lf 53330676293661) (lf 53330676293661)) (node (lf 102816619585683) (lf 138554908754132) (lf 102816619585683) (lf 102816619585683)) (node (lf 1745097) (lf 3162467) (lf 1745097) (lf 1745097))) (node (node (lf 792713258540826760) (lf 8265118743802991411352) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 19596214312) (lf 16040960171) (lf 19596214312) (lf 19596214312)) (node (lf 101167352135830) (lf 68727329366077) (lf 101167352135830) (lf 101167352135830)) (node (lf 1663115) (lf 3449251) (lf 1663115) (lf 1663115))) (node (node (lf 47832447000599) (lf 53332555702301) (lf 47832447000599) (lf 47832447000599)) (node (lf 102816082649227) (lf 1974509) (lf 102816082649227) (lf 102816082649227)) (node (lf 103916399648923) (lf 3277077) (lf 103916399648923) (lf 103916399648923)) (node (lf 16309199059) (lf 85772107743256) (lf 16309199059) (lf 16309199059)))) (node (node (node (lf 13355835527) (lf 999917878962176198) (lf 2031736) (lf 13355835527)) (node (lf 12550627467) (lf 123710025212065) (lf 12550627467) (lf 12550627467)) (node (lf 1450033) (lf 134156727894226) (lf 1450033) (lf 1450033)) (node (lf 1441187618913452080) (lf 3178821) (lf 1441187618913452080) (lf 1441187618913452080))) (node (node (lf 1207006482650996746) (lf 123709622509769) (lf 133055269191766) (lf 1207006482650996746)) (node (lf 53330676293649) (lf 1071984270166999206) (lf 53330676293649) (lf 53330676293649)) (node (lf 102266796662930) (lf 1693419988130136120) (lf 102266796662930) (lf 102266796662930)) (node (lf 127008023060679) (lf 3424615) (lf 127008023060679) (lf 127008023060679))) (node (node (lf 10403111059) (lf 14832787659) (lf 10403111059) (lf 10403111059)) (node (lf 100617059360903) (lf 16040681643) (lf 100617059360903) (lf 100617059360903)) (node (lf 66524279136309) (lf 139104127525053) (lf 66524279136309) (lf 66524279136309)) (node (lf 13758980237) (lf 3383707) (lf 13758980237) (lf 13758980237))) (node (node (lf 118207768879239) (lf 16980386013) (lf 118207768879239) (lf 118207768879239)) (node (lf 1548459) (lf 139104396091597) (lf 1548459) (lf 1548459)) (node (lf 103366643761306) (lf 3162411) (lf 103366643761306) (lf 103366643761306)) (node (lf 1089988771796639890) (lf 105563317338136) (lf 1089988771796639890) (lf 1089988771796639890)))) (node (node (node (lf 84122371432583) (lf 1777753) (lf 136351656640566) (lf 84122371432583)) (node (lf 6936696433977169445004) (lf 123709958095008) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12953460911) (lf 2007157) (lf 12953460911) (lf 12953460911)) (node (lf 106115557105825) (lf 3359055) (lf 106115557105825) (lf 106115557105825))) (node (node (lf 3154255887) (lf 119311441666201) (lf 136354475212896) (lf 3154255887)) (node (lf 123705863938193) (lf 66528037642343) (lf 123705863938193) (lf 123705863938193)) (node (lf 7852204085) (lf 136905574121688) (lf 7852204085) (lf 7852204085)) (node (lf 117661167575174) (lf 3285391) (lf 117661167575174) (lf 117661167575174))) (node (node (lf 14161240211) (lf 14966939803) (lf 14161240211) (lf 14161240211)) (node (lf 126455515504774) (lf 130857723052202) (lf 126455515504774) (lf 126455515504774)) (node (lf 66524279136281) (lf 139104060407996) (lf 66524279136281) (lf 66524279136281)) (node (lf 925773) (lf 100065222246416) (lf 925773) (lf 925773))) (node (node (lf 963853893275631750) (lf 16980353229) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1941681) (lf 16175194287) (lf 1941681) (lf 1941681)) (node (lf 68723839311901) (lf 3522863) (lf 68723839311901) (lf 68723839311901)) (node (lf 14832836821) (lf 1277980) (lf 14832836821) (lf 14832836821))))))
set_option maxRecDepth 65536 in
private def p2573409 : Prog := (q (q (q (q (q (q (q (q (q (w 0xed2225c1f1042d 0xdac1c943b587ae 0x11361e783cc8727 0x67419a844f871a) (w 0x114e15382b488a3 0xde222ac23f0365 0xf3c1d3437987ae 0x7a41ee43a7879a)) (q (w 0xe941ba43cd8826 0xdd60d580cf073a 0x5421dcc3670771 0xf0206bc07501ae) (w 0x46c0ce445786f2 0x1de03b821a88b3 0xd6a22dc1350015 0x10d222ec0f701f6))) (q (q (w 0xc2221ac42f04ee 0xa3414f445f85d6 0xea2231c0c708c3 0x11961c883a98756) (w 0x119e0d280fd0351 0xa1614382850365 0x118211ac23508a9 0xd9c1be428784ee)) (q (w 0xe021bec38f021a 0x11561c4838187ae 0xda41c14469828e 0x11ae13b829e86d3) (w 0xdfa1d0c3d70741 0x9fc0d9436b86d6 0xf4e1ea83d286ff 0x1074217815b087d)))) (q (q (q (w 0x11b61918342883b 0x5da237c28f06c5 0xc40b94471812e 0x11940cd403182ea) (w 0x11ce07882de88cb 0x66a23ac2a705b9 0xf5c1cf447786fa 0xf5e191833e873f)) (q (w 0x11e60c78127034d 0x102223dc0d90229 0xd1c1a484150262 0xafc156447d8832) (w 0x1c4097814e88ff 0xd9e1b383c28903 0xf0e07b810305bd 0xc1a241c2bd0619))) (q (q (w 0x56c1fe445788ae 0xbc17143fd82b2 0xbac16e4485805a 0x12261758358890f) (w 0xdfa245c1e90825 0x11540a2427b84f6 0x9640bb41458332 0x9ac18f835c84b3)) (q (w 0x11560fe81f686ff 0xa6a246c20506bd 0x724029448f84ee 0x10ce0af84328923) (w 0xeda249c1f104d1 0x115c08643b7879e 0x115e13a81b2879f 0x6ca24ac1ff0365))))) (q (q (q (q (w 0x864118c231046e 0x126612381b2892f 0xcda24dc27308ad 0x37c0a9449d845a) (w 0x54e0988152893f 0xd62250c13102f1 0x119414a44a38402 0x12960f8821888cb)) (q (w 0xa5203bc23500ed 0x70c10c42298452 0xc0423a44a7843a 0x9a40e9826288eb) (w 0x12ae098831c8953 0x662256c0c9053d 0xc5419644af82fe 0x92412181b2862b))) (q (q (w 0x90612084988487 0x14c028800f0045 0x12660e782e28047 0x12821b4c3690745) (w 0xf0c0b944b181e6 0xe8e1d583a28967 0x12ba1d5c0c50541 0xe121d6c3ad0726)) (q (w 0x6c10c4385872a 0x87c14d4395842e 0xe540e08216896b 0x12e611c829a896f) (w 0x5340a7801901bd 0xebc1e883968977 0xafc15543978356 0x12f61808362875f)))) (q (q (q (w 0x6fa1ccc3990355 0x12fe15a82b7003a 0xd62260c2c90569 0x9d413044c38646) (w 0xe740d544c5839a 0x131e1988316873b 0x9a2264c2fb06c5 0xeb414a44cb812e)) (q (w 0x13361428358875b 0xc22267c1cd0365 0x640a642c18582 0x15403444d1829e) (w 0x124e148849280ab 0xa25cc28f0971 0xdcc067400386ca 0x6ae1cd81aa819f))) (q (q (w 0xdda1b2c3d506e1 0xf241d8437187a2 0xdde1e4839886e7 0xe720d5c3bf0355) (w 0xe1c0014399874a 0xc560fe83148007 0x6621c3c0db026d 0x16c24f439b82fa)) (q (w 0x7f418e405b800e 0x6340d3439d8632 0xe00183b2874b 0xec614480bf053d) (w 0xece0ce844f0671 0xb8a1dfc2ef0615 0x5400543c981f6 0x15c019800a87a3)))))) (q (q (q (q (q (w 0x8641ca826104c6 0xb9e173837487ab 0xd621bac181034d 0x6d4155444f8652) (w 0x16e030805a893f 0x1192269c0170439 0x7fc25144d5815e 0x114e18084528947)) (q (w 0xc0416dc2a705b5 0xce409f832089af 0x6ec005413f8666 0x75c026432183ea) (w 0xcce17d845e83af 0xf5614881f107a9 0x992048c0910925 0xb6a22fc097039e))) (q (q (w 0xf2615382db8792 0x4a418544d98602 0x135226ec2eb09b7 0x71c19944d582fa) (w 0x3cc047817689bf 0x99402f81f6811f 0x9d40e684c509c3 0x13220d8c28d0362)) (q (w 0x3ac0bb44e3851a 0xa7a273c18109cb 0x8c414e44e9851e 0x13ae11b82a0853b) (w 0x6ca276c1310299 0x86a13ec28104fa 0x5940d142818372 0xad400e80dc89df)))) (q (q (q (w 0x8cc0d942b5856e 0x9140d94233847a 0x138413044f1849a 0xbcc0c4835e89c3) (w 0x13d618082a889e7 0x13de179819306bd 0xc72199c2bd0665 0x40c1ae44f983ea)) (q (w 0x7640ea826089f7 0x130e13f84c283b3 0x7c414881d90465 0x13f6098817483b3) (w 0x76611981d90985 0xd6a1cbc3970549 0x6040d144c385f2 0x140609884ba89ff))) (q (q (w 0x136a281c2f306b5 0x113c0d944db85de 0xe9c14a444f84f6 0x141e0b281a48a0b) (w 0x12c2284c125034d 0x7bc18b44b1812e 0x137c25181b28a17 0xbac18544a385d6)) (q (w 0xe661cc83c689bf 0xbdc1ac833b0611 0xcee100832e85ef 0xeb21e3c2a70981) (w 0x9c423243ad84e2 0x58420f44c182fe 0x14360498176883f 0x7e610081f9062d))))) (q (q (q (q (w 0x115a100c2a905c5 0xe6409f445783fe 0xe6609283a4827f 0xeca1d2c13502e9) (w 0x5ca1d9c11b057e 0xffa287c17700ba 0x122c2074511815a 0x48c185448b87ba)) (q (w 0x6cc0ff82628a27 0x11a6234819c8a2b 0xc7228bc0590015 0x70c0e04519826e) (w 0xf920e0c21d0432 0x7c418e451b83ce 0x14660f885188a3b 0x54228ac4a90a29))) (q (q (w 0x564234451f81b2 0x37606e82ba88d3 0xcba067c371019d 0x5c15d437186aa) (w 0x6dc28a4015802a 0x9920dbc21d0432 0x7ee26581f703f6 0xb8228ac2c50611)) (q (w 0xd641ad825702da 0x9661ab825884af 0xd5e171836104c9 0x1486166825d06c5) (w 0x9641ae816f06ad 0xd8c128835c84b3 0x148412c82cf02da 0xc5c030813704ae)))) (q (q (q (w 0xb8a128c3230632 0xf8212bc2dd03aa 0xfc1ee425983ce 0xb3e0e382c6807f) (w 0x103a1abc1e30861 0xd24220452183c6 0x9741e445238846 0x97618b84bd0602)) (q (w 0xf2617d82ef05b9 0x104a292c5210825 0x2bc1ff452783c6 0xf42295c40b0a53) (w 0x143c088810f0056 0xcb2015c0e502ee 0xf72072c35b040a 0xbfc28943d183ce))) (q (q (w 0xc641ce83308a1f 0xbfe17f810e8a27 0x5d2282c505066d 0x13ca0bcc17901ee) (w 0x3960c482f301ca 0xd62196c48d0659 0xbcc16e448d89f6 0xcae196832a89f7)) (q (w 0xa82196c259084d 0xc0415c452d8462 0x14be0f283ea8573 0x10ea298c32306b5) (w 0xe5403e45338a36 0x6408945358432 0x3ac20445378026 0xc0c01545398692))))))) (q (q (q (q (q (q (w 0xa82015c10301fe 0x324150453b8146 0x14360c5850c8a7b 0x262162c2c5061d) (w 0x7941ee40338066 0xc3e1a584148133 0x6de0df8291036d 0x16407382b5038a)) (q (w 0x1c030813300ba 0x4da29fc2a70602 0x7bc18b832708fa 0x2c0dd81cd0366) (w 0x3ac01a82a70a7e 0xe7419084ce864f 0xa9c01a8327063a 0x7d40e7800a806b))) (q (q (w 0x7d417984c683eb 0xd416e81af0376 0x6da190c2a70602 0x6de003805d00b2) (w 0x6f425f83c90591 0x73c0f781b70016 0x95c19081b3073a 0x13641538301006a)) (q (w 0x6de1a48418806b 0xb6a0dec0fb09ad 0xa9c18081bb03ea 0x133c0de825683eb) (w 0xa9c18081f50366 0x2a0fac035064a 0xadc15a801d0266 0x6fc25c8520803b)))) (q (q (q (w 0x6c0a88136837f 0xacc19e81bf000e 0x104c07580e7003a 0x6f40e981d50582) (w 0xc9418081b304ae 0x76153831d006a 0x6ec22d83490811 0xa9c0fa831d003a)) (q (w 0xa9c12e401d8832 0x117423a401d803a 0x12620ddc32305e6 0x6ec00e80ed0602) (w 0x2a00ec2a7006a 0x4cc06e4035870e 0xd615d8035000e 0x3ac07680e709f2))) (q (q (w 0x6ee00e82a70602 0x2c00a804f07a1 0x104c16481bb0396 0x14e420c83230616) (w 0x39c07580350632 0x3b407d80f501f2 0x7422982a70602 0xc0415384fb01cf)) (q (w 0x364015813681db 0xfc08e83ce8057 0xd4242804f07ba 0xaec0688453057a) (w 0x39c16e82e5003a 0xd62028301054e 0x38c0ab815d019d 0x42c08681430052))))) (q (q (q (q (w 0xc1c1e2836b070a 0x5402783dd023a 0x5ac098840701ba 0x4b40158405006a) (w 0x6bc0e583310632 0x34415e84170592 0xb9400e84530576 0x3b408280ff0826)) (q (w 0xc0415380e705ba 0x6cc192850a802b 0x7422980150586 0xa9c18080e704ae) (w 0x5615380e70792 0xa615380e70791 0xc040d78325078d 0x131c16181b28057))) (q (q (w 0x18418b82f30056 0x95c16e801d08a6 0x54153830101ce 0xbcc19840158052) (w 0xc641ce81b30586 0x39c16e8257002a 0xc04153801d08a6 0x760db8408802b)) (q (w 0xa6215822d07e9 0x11ea015c52f087d 0x71425b4035860a 0x63c0d1404f842e) (w 0xb40874061823e 0x53402c813a805b 0xc0c1b140cf82a2 0xb6016811281bb)))) (q (q (q (w 0x1052071c2430541 0x2dc20740e7802a 0x9e423040ed87ba 0x41614480e281f3) (w 0xdc2087c23708ad 0xa442254113840a 0x4de1818472823b 0x102a0abc2fd0581)) (q (w 0x2bc26040ed81da 0x6ee14684c482bb 0xf420dec01309a5 0x78c0dfc40f0192) (w 0x15e02b807c83ab 0xc2a03ec28d04c9 0xcac26141f585f6 0x3ec0b9421785f2))) (q (q (w 0x95e13b835e8487 0xfa212ec2890461 0x47c27f42b383ce 0x7f60fe832e823f) (w 0xe5215ac1e707d9 0x73c26542b783e2 0xb060c381768577 0xb82022c0450229)) (q (w 0x5ca164c2df09ea 0x640a741738262 0xd6a00cc13109da 0x70c24a42db8656) (w 0xd0a0e1c219043a 0x21210ec32903fe 0x92c03f42e580ea 0xc5e098832e8607)))))) (q (q (q (q (q (w 0x103a190c3470829 0x39a138c271051a 0xcec1a24325868e 0xc8c1a043278682) (w 0xcf617d8486865f 0xdae05680a907b1 0x7c425481c304c5 0x71c08e41c38522)) (q (w 0x3ac27d411d838a 0xdc60758172838b 0xe1622083470879 0xc1a1c3c1310635) (w 0x11c219ac335069e 0x92c1a1434f81e6 0xe5617884cc8497 0xe76210834b086d))) (q (q (w 0xd721e2c28d04c5 0x12d419c43c78646 0xfb61798530879f 0xa7c14482410541) (w 0x7d617581f487eb 0x13da153c2a704a1 0x14dc28b44378506 0x36428f814d005a)) (q (w 0x11b4167832e805b 0x10fe07b8216859f 0xa7a225c0fd03e9 0xb3427040c5818a) (w 0xc8c24643298652 0x115e0c7850888a7 0x116e04980f50581 0xf9c18580fb0581)))) (q (q (q (w 0x33422d809303c6 0x56c1d642c183ca 0x1064113840707fe 0x2e4051840b082e) (w 0x48408843e78582 0x120400580ef0086 0xefc222404381ae 0x2a06bc1790262)) (q (w 0x35c20a80970032 0x57408b811b068e 0x10c202848107fe 0x3ec0bb4043844e) (w 0x3ee185810301af 0x3cc0bb81cf0785 0x111c09480fa81e7 0x802021c04303c6))) (q (q (w 0x53c0a8817101b6 0x97c005801900ea 0x662408043012e 0xf9c20580b9082e) (w 0xeb41ff40438582 0x1064205822702aa 0xb0405c8043082e 0x1392021c40f0146)) (q (w 0x104a06dc093030e 0xd0c27881e305da 0x5c417182df0626 0x3ec07584b281f7) (w 0x3ee20c825f0642 0x4f40a2820b03b5 0x4012802700ca 0x6ac1b6836f006e))))) (q (q (q (q (w 0x26c04e81d106ee 0xe241c5839f06ca 0xeb425782250442 0x101c0bf80fb02aa) (w 0x12420c83ff04e2 0x2040518089019a 0x112000c0db0086 0x13c41a1402581e2)) (q (w 0xf0c16e81cd0626 0x14e40bc81770206 0x40218347082a 0x2c0128404804f) (w 0x3cc09a80d101aa 0xc9420a81430822 0x12bc06683890702 0x5e4096834707fe))) (q (q (w 0x36c051802702aa 0x13c2000c4070002 0x420c4025839a 0x9e09881788003) (w 0x81c005801f05c9 0x59c2408343062e 0x91417a81b2806f 0x5c401b82c9049a)) (q (w 0x1d400540458262 0x97c022814f0093 0x59c24080cd012e 0x5dc01283c2808b) (w 0x33407980eb006e 0x36c000804502f2 0x6207840b0086 0x103c00080c30131)))) (q (q (q (w 0x961a384188003 0xd040ff81c7049d 0x24c27240378686 0xff420f83f28087) (w 0xff421983f6808b 0x20603783f080cb 0xea419b837f0529 0x2761c68391089a)) (q (w 0x141206dc1890485 0xd6c1af831f04d6 0xd84179800081e3 0x3ee0c4853081e7) (w 0x40e1af825502e9 0x62427241118312 0x3ec09c80950243 0xd8400080f30222))) (q (q (w 0x35e0c480d681e7 0x3ee1f5815b07bd 0xc54088c2d304cd 0x24c1ae817506be) (w 0x4b628682830316 0x4d615e81290619 0x6641c6844d0672 0x4f6113836102b6)) (q (w 0x4f20a1c2eb0a4d 0x89c0ad80f102f6 0x50c2938417080e 0x334207840b0146) (w 0xd8400080f3025a 0xd7c22a811081e3 0x62c049835d078e 0x145a079c50d0506)))))))) (q (q (q (q (q (q (q (w 0x84042807501d2 0x1a40b384f10366 0x95413f820502ee 0x3cc1af835b0206) (w 0x62410481670902 0x120407980cd05e6 0x410480f102ce 0x35c16d402186c2)) (q (w 0x13ca034c1750262 0x840c4806904aa 0x61b0800101e2 0x600082910819) (w 0x45c08d84df0825 0x4204402186c2 0x2161b083be80d3 0xc8c0f484890825))) (q (q (w 0x3341ee84150506 0x33603481b70696 0x3340f184dd0825 0x103c1b08069036e) (w 0x104c199813e80d3 0x9b422681e303c2 0x10641a5838d04de 0x89c1a4819b08ca)) (q (w 0x2e41ff841702fa 0x1a420480a30132 0x1062034c001081a 0x46c209834903ea) (w 0x10142048069022e 0xa44205840f0002 0x1a609481f48003 0x3d4005801f0095)))) (q (q (q (w 0xe40bb83a501d2 0x3a40bb404b830e 0x80c02a40b98312 0x54400880870106) (w 0x109a008c07509a2 0x10a202ac4470692 0x2740ce4083868e 0x2760c48370810f)) (q (w 0xc601884d10015 0x41a066c36109b5 0x35e01c80eb05de 0x12a074c3170685) (w 0xa8c1e4404b8126 0xed408582af01c2 0x5fc0cd838906f2 0x104c02583ff015e))) (q (q (w 0x104406a81b503c6 0xfc1a38325082a 0x103420484070832 0x4d4156403d807a) (w 0xdec1ee8413076e 0x6d408681e503c6 0x1064192841101aa 0xf41b0840d080e)) (q (w 0x36a01ec001080a 0x2541e3835f0272 0x2bc043404b84aa 0x4b4113815b07fe) (w 0x12c0904087882e 0x12e203840d010e 0x21e05780b707b5 0x102206dc1e3084d))))) (q (q (q (q (w 0xc201ec03d0096 0xc60b3848108fa 0x89c0ae804307fd 0xc42068419082e) (w 0x441a7800a8063 0x460b3848101e6 0x10e03a80710015 0x441b8814305b5)) (q (w 0xf420480010062 0x120c15640018522 0x5420880d5036a 0x97c16f401186c2) (w 0xd8429c82ef02ee 0x101408d84130832 0x45c204841303ea 0x620280010236))) (q (q (w 0xe4c0c385290335 0xd1c20a80110776 0x46206841902f6 0x101400881290131) (w 0xf72008c4070a4e 0x104c08c8015819a 0x102400884050236 0x62420440118002)) (q (w 0x4614880110002 0x106423e83250975 0xffa018c01102ce 0x89c20c815d030e) (w 0x6201ec40d082e 0xffc05783ad02aa 0x105c113841906c2 0xf408c83dd030e)))) (q (q (q (w 0x42028031081a 0x102400081890022 0x460db80018522 0x78c29882eb0825) (w 0xffa00cc34b082a 0xd7c135828309aa 0x89c0f1841305d6 0x101400c84170042)) (q (w 0x60088001081a 0x104c00cc0fd09bd 0x44000836103c6 0x6205840f0522) (w 0x794185812907c5 0x78c21882f906c2 0x8628883dc8023 0xc61a583490891))) (q (q (w 0xc601880830859 0xf600081270109 0xbc023800f00a5 0x69c08083c300a2) (w 0x3e00083610186 0x3e007803d0915 0x11e1a482b5088d 0x400781250799)) (q (w 0xf40928533007a 0x1422000c001001e 0xdc1ae400f8302 0x12e05a83f0807b) (w 0x1461f880a907fd 0x6940d1812b0195 0x109c1a5844480e3 0x2160da84428107)))))) (q (q (q (q (q (w 0xc7c14a83a70939 0xbcc1af835b04d6 0x8bc0c78155081a 0xa441f88165082e) (w 0x2a60ea84128133 0xa4c0008071034a 0x4240008099031e 0x42400080510526)) (q (w 0x4600884370526 0xdac1f780b307b5 0x105429c817280e3 0x26600e8419068e) (w 0x26604c81810039 0x2be1ee80b307e1 0x4600880990815 0x98204cc18106e1))) (q (q (w 0xc6c16a8331040a 0xb5413040b38a26 0x2f605e83988187 0x32e22383470889) (w 0x3360c782cb06bd 0xbcc195818f0a05 0x1c09d40e1831e 0x37e06780df0976)) (q (w 0x65400884c90a4d 0x3c618784088023 0xada079c25b0591 0xc1401641038522) (w 0x35e09480d6805b 0x35a083c25b02ed 0x7c40de40d7830e 0x4361a584228217)))) (q (q (q (w 0x1042088c0250829 0xd2c2044121836a 0x2a626480a88257 0x4b61f4834b07c1) (w 0x98c13081330065 0x9d40714033863a 0x141a099c0c501c7 0x10f209ac1a901fa)) (q (w 0x394235810d821a 0x4e605481110022 0x44409c818f0a0d 0x3d40b941118152) (w 0x4ee1a482b48273 0x4e409280470659 0x132408880a9034e 0xa8209cc0fd008f))) (q (q (w 0x7ac15184c703f2 0xe841da820d075e 0xafc0da83390796 0x108c2158029084a) (w 0x124401140298842 0x4ec1a484410542 0x55400881010052 0x4e40d4818102c6)) (q (w 0x44425e80470152 0x1324023818100aa 0x10ec092851a8047 0x2a400881a708d6) (w 0x11e4011818f0046 0x2a011c0a90046 0x3742024029825e 0x8420740478046))))) (q (q (q (q (w 0xacc1a382b48043 0x441c280c90196 0xa72065c4670153 0x139c170825b039a) (w 0x6841c280f501fe 0x32c00880470552 0x32c05483748197 0x2a606e8099080a)) (q (w 0x32412c40cb8062 0x10140088423084e 0x2a406e84670692 0x4e606482b48223) (w 0x119c20280110882 0x446088844701ba 0x2cc0dd8149092d 0x12da059c42303e2))) (q (q (w 0x4f60f881bb0462 0x4441b183490165 0x3742028011008e 0x4f2054c0a90196) (w 0x111c220813909d6 0x37420280110152 0x11e25e80470196 0x11a054c1f104c1)) (q (w 0x26407280478992 0x2ce07080468133 0xce0f882770065 0x103c0608277019a) (w 0x26420280230022 0x30602380b306c6 0x7c413b80c30065 0xffc05283dc8067)))) (q (q (q (w 0xcc01140a587e2 0xa2c14f4023880a 0xd8c008840f0046 0x26420280b30182) (w 0x78c1fc4023808e 0x8e06e80228067 0xd7a023c04b0815 0xa0c131404b85a2)) (q (w 0x2ce21f833c8133 0xc72060c2ef0a1d 0xf6202ec05d00be 0xf8a02fc0b7016a) (w 0x21e0438401015a 0xe52056c0a3050d 0xcd40cb40b5835a 0xed41c983c10796))) (q (q (w 0x25c0fd40b78776 0x46c1be40098012 0x20420640c388b2 0x32e07b82c88103) (w 0x86a032c0650835 0x104a00bc0170026 0x2bc20740cd87a2 0xfe405883e4815f)) (q (w 0x2fc150405f80be 0x1de0dc807681c3 0xa02072c52b081d 0x29c1ff40f780f6) (w 0xa82053c40b07e2 0x2ac1ee41118476 0xdcc1de413987fe 0x45209fc2a505d2))))))) (q (q (q (q (q (q (w 0x4bc0a5800b0026 0x20604084068027 0xd4009802f026d 0x53406780f501fe) (w 0x364182851f005a 0xb614781108027 0x1e003805b0381 0xd7a017c105053d)) (q (w 0x6cc17880358196 0x9ec148826103da 0x3f4080805280b7 0x11602280648197) (w 0x10bc211839b0805 0x1c402f842e80cb 0x1c6000824e80bf 0xa14067c2490755))) (q (q (w 0xba06cc28d018a 0xaf4228402f8176 0x2ee1858309022e 0xc207ac1650269) (w 0x78c086410184ee 0x36e25180da820b 0xaaa045c08b013d 0xee40f081dd072e)) (q (w 0x8e4125807e813f 0x6bc0e380e88223 0x3a60988327058e 0x3a208ac12305fd) (w 0x52408a81310026 0x1c2009c14b01de 0x1fa038c2150606 0x712000c0010522)))) (q (q (q (w 0xae419380ef8552 0x6c0a58131038e 0x6e014814906c2 0xd1418b82c301dd) (w 0xd84098801b0686 0x103a00dc1af0292 0x9ec2794047808e 0x3a200dc01b08fa)) (q (w 0x6c0a483630602 0xd62077c01b0992 0x98c1328455059a 0x5dc16b8268822b) (w 0x87401b835503ee 0xd4c0794115822a 0xca41ae4037806e 0x5bc0b8803706be))) (q (q (w 0x4c41b180ef022a 0x1ec03a8149025e 0x123a01bc0290036 0x12f407481b10482) (w 0xdc00d807b0262 0x6c26480290292 0x8cc278807e8037 0x25c05c80128053)) (q (w 0x132a009c4050036 0xd3c00d40378426 0x1ee19d811080eb 0x74c03880370011) (w 0xd0401481ff038e 0x2600281130686 0x24002800108bd 0x6c009810900ea))))) (q (q (q (q (w 0x60a48131025e 0x1ec1a181fd0789 0x4240048001000a 0x4bc0a4801b0026) (w 0x2e403a816f0262 0x600d807502de 0x1620780c10a4d 0x262028011081d)) (q (w 0x1bc1074011800a 0x59407484ba8027 0xa60b2811e8037 0x542011c28d0045) (w 0x392000c14d0002 0x4e420540378132 0x1d614880a880e3 0x1da03dc0eb0791))) (q (q (w 0xa3c2964077835a 0x25e147813c80ff 0x40a003c079000d 0x89c28240798476) (w 0x8e01180108133 0x3e00784570039 0x4ea054c0f50045 0x32412c80a90192)) (q (w 0x12f202ac0550152 0xa400d40a9851a 0x6e05480550046 0x6c014c18f09dd) (w 0x18406f40558046 0x1860118165059e 0x1840c280ff04ad 0xd1202ac01b00aa)))) (q (q (q (w 0xa5c14c83630562 0x3d40c280ff06be 0x6c01181650002 0x14c4078400180aa) (w 0x6c011819f01fe 0xa401180f50002 0x24000c0230036 0x42000c001000a)) (q (w 0x412000c00109c6 0x6c408240058482 0x16a002c209000a 0x26119823d039a) (w 0xbec251827f05ed 0x1422240118062 0xc40048011073a 0xbc413f8034800b))) (q (q (w 0x432004c031039a 0xc4004824101b6 0xc2002c0050696 0x1a40414011886e) (w 0xc40f181e5025a 0xa6a00dc28d021a 0x41400d80050202 0x145422740058106)) (q (w 0x2400282fb05d6 0x261f680058062 0xe441d48295081d 0x19200dc247043e) (w 0x55400d819906ae 0x32c02f401b848e 0x63c00d80238146 0x93412381c90326)))))) (q (q (q (q (q (w 0x5ec13d84c904d6 0xcc1fd401b8012 0xc1c0ef813e8053 0x10140da811b0556) (w 0x8a421d843901ba 0xe441da83670752 0xc440cc8389071e 0x141eb82bd069a)) (q (w 0x10c40f184348063 0x8c01480310067 0x5ec1a684c904d6 0x64c0e582c302aa) (w 0x103413b8009031e 0x6c1eb827b023a 0xd340194023800a 0x110c042809e8053))) (q (q (w 0xc614a822103c6 0xea4018849f0871 0xe241c78391076a 0x9ac18880290332) (w 0x103413b83d7057a 0xa600282510546 0x100c21780ab07c9 0x28c0658031810e)) (q (w 0x47401181670052 0x5540bd84c904ee 0x64c1eb81cb0586 0x1413d801b031e) (w 0x71c23640098012 0x1413d8009065e 0x73c0484009803a 0xbcc1e185308037)))) (q (q (q (w 0x14004825306c2 0x114c00e4009803a 0x105a002c0050012 0x126a004c3f102c2) (w 0x8e14680c5019e 0x22a014c28d0265 0xec403f403380ce 0x15613b84f2806b)) (q (w 0x16e20b822d07e1 0x3e202fc2910215 0xa3c29d4061817e 0x2fc01a40658476) (w 0x19e1458460806b 0x31c14680e308c5 0x20e0af814680d3 0x53a009c22d0025))) (q (q (w 0x147420a408582ce 0x22e13b83c4810f 0x39403880a30051 0x2c41f84029814e) (w 0x7c420a407187ba 0x27e18c84148123 0x1052054c3230829 0x4c420a40ab83de)) (q (w 0x2e624984148163 0x1052060c3110551 0x54c20a40c58956 0x3260ec8414818f) (w 0x1052065c5010829 0x40c20a40cf8a32 0x37e188821681b7 0x1052071c5310829))))) (q (q (q (q (w 0xdc420a40e9870e 0x3c60e1841481df 0x1052079c3110591 0x11b420a40f5823a) (w 0x3fe153841481f3 0x2ca04bc0970829 0x17420a40b38622 0x1d603a841480bb)) (q (w 0x105204ec09d0829 0x13f420a41018942 0x9e01384148207 0x1052082c4530829) (w 0xc44008410b87aa 0x6e00d84148023 0x105203cc0790829 0x129420a410d8962))) (q (q (w 0x17e02f84148223 0xc2207dc0fb07c5 0x79407d40f581ea 0x107405d40998132) (w 0xbec0158099085e 0xd6c18f80f5081a 0x4a409380fd0062 0xbe40a082fb0616)) (q (w 0x9ec13b828304d6 0xac225835e8057 0xbf400c402b85f2 0x3f4162844e8033) (w 0xac08280e304fe 0x1ec002402b85f2 0xbe40ab802b0182 0xc406080b28063)))) (q (q (q (w 0xc406f80190056 0x14420740198056 0xc604580368057 0x21c02e805901e1) (w 0x69a02cc0cf006f 0x1bc041405d8306 0xd6147803480df 0x8c2038c0710815)) (q (w 0x1ee048810b0376 0x862037c0d500dd 0x24c080407380e6 0x21e14881108107) (w 0x2ba045c01f03ad 0x42028c051017a 0xa4c028409982d6 0x1d4025805880a3))) (q (q (w 0x26429181910506 0x108a025c00102d6 0x144051804b00ba 0x12b2025c125006a) (w 0x14f414882370936 0xae025802b0522 0x294051828900fd 0x25a025c02b015e)) (q (w 0xa7a028c025064a 0xa4401580af0096 0xae051802d0146 0x82007c0a3001d) (w 0xac05181a7031a 0x3c2458127001e 0xd4038400f8056 0xa406d823b0043))))))))) (q (q (q (q (q (q (w 0x22c11a402b801e 0x1d4015804701da 0x17c06d800f0146 0x9f411f80468057) (w 0xa406d802b04ba 0x1dc13e402b801e 0x3c148804701ca 0xb408782a0805b)) (q (w 0x13a2016c0a30522 0x4201ac02d0146 0x3c072802b0126 0x3f40504011806a) (w 0x8d401d80530022 0x7c072802d0146 0x3c01a804701da 0xe400b804c8023))) (q (q (w 0x394076801f0022 0x28c1488035008e 0x840534011801e 0x2340188418802f) (w 0x3c072829103e6 0x3c00b8046803f 0xa413c810a8043 0x86010823b001e)) (q (w 0xd2400f801b0015 0x4ac01480210812 0x2a00dc011001e 0xe40c38033011e) (w 0x11c00d80110146 0x4600780ed01ca 0x44007801700ca 0x79400a8526801f)))) (q (q (q (w 0x9a008c28d081e 0xc1524015812a 0x5e00880dc8007 0x19a00dc0110979) (w 0x5c202401f817e 0x860088362802f 0x6641c6844d079d 0x1322013c011057e)) (q (w 0x9dc03d402b8022 0x2442538096805b 0x13c19f40318022 0x4404880a90192) (w 0xd6008853c8067 0xd425682470935 0x7cc03940358022 0x132429240398022))) (q (q (w 0xda4009403b8022 0x44130401380de 0x12e0088534808f 0xfd2026c0110575) (w 0x4407b404f8022 0x1e008800680a7 0x382017c011005d 0x36406640118022)) (q (w 0xa4c0df828680b3 0x6400e803b0826 0x4240654019803a 0x1e084800680bb) (w 0x101a02fc00f0819 0xf4200cc0010032 0x9c0be83ff003e 0xffa013c2770826))))) (q (q (q (q (w 0x1640044065805e 0x102420581b7004e 0x149400c84170822 0x1494056801b000a) (w 0x3ac002c02b003a 0x7604980048033 0x12013c0b10009 0x624002405982da)) (q (w 0x1be062800480cf 0x12039c0c70009 0x13cc002405d80ba 0x136026800480eb) (w 0x1203bc0e90009 0x35c002407b81de 0x22e083800480ff 0x12046c1010009))) (q (q (w 0x154002408f8206 0x24e086800480ab 0x1204ac09d0009 0x5400240838106) (w 0x9cc05583c4800b 0x164198809e802b 0x7e00f807080b3 0xbcc03a808b01e5)) (q (w 0x96012801900ce 0xf2008c21f0021 0x19c01280a902d2 0xce01280ff0066) (w 0x3e201ec0250129 0xf4019406782d2 0xcc05a82408067 0x94054803d00ce)))) (q (q (q (w 0x7e00f80288067 0x94015802d0a49 0x105c00483b2805b 0x104c208840d00b6) (w 0x149400f802d0816 0x5c019802b0036 0xfc40ac84068013 0x12bc03083fe803f)) (q (w 0x4641c083dd0712 0x106400b8469028e 0x1ac0188080805b 0x101c20880d5005a) (w 0x5c004802507e2 0x7c00d803b0816 0x44107401f8816 0x6d40a383830746))) (q (q (w 0x13c022841101aa 0xa420380710102 0x7c051800f00be 0x3e00b801b0076) (w 0x144005823700a5 0x1e20c8017000e 0xd4404d806305cd 0xabc02380d304d6)) (q (w 0x1dc15182d5063e 0x88c11581eb00de 0xe8400b820f0422 0xf4c1b28389076a) (w 0x4601281b50716 0x30c15780410005 0x1ac036807301a2 0x5ec04483ff0022)))))) (q (q (q (q (w 0x6403d808d0106 0x84002800b001a 0x104c22c8389076a 0x6d404980170056) (w 0x24c003840d004a 0x6c20883f10832 0x55402e4003804a 0x6c00b840b0006)) (q (w 0x94007803b0012 0x1f416c80588007 0x7413c808f002a 0x13c00780830012) (w 0xec05180250052 0xb5401b40038006 0x36c02580570172 0x2440018001010e))) (q (q (w 0x11bc04b8237004a 0x1e01d801b004a 0x104c0f3803507b9 0x26001802b0076) (w 0x4842088013082d 0x103400d801707e2 0x42038009000e 0x1402440018006)) (q (w 0x401380850126 0x1340054003804a 0x1e02a803a800b 0x8ec04880390009) (w 0x16000802500f2 0xfc23b817f00c9 0xf7408c80d50002 0x15420c8023002e)))) (q (q (w 0x1044205803b0002 0x26203802501ce 0x3440aa80b708fd 0x1034039814f0242) (w 0x404980050086 0x5c08d8419004e 0xac2098417057e 0x102c00d8411004a)) (q (w 0xec00480070006 0xa403f85268007 0x16207800301da 0xa4002802f0001) (w 0x1a400040038006 0x30076 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2573409 : (runProg 5 (evenMask 217) (s2573409,get4 s2573409 0) p2573409).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h15 h39 h40 h59 h61 h79 h84 h86 h90 h95 h103 h109 h117 h123 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u86 (R u82 Z902 82) 86)
  have u114 := (R u86 (R u82 Z912 82) 86)
  have u22 := (R u86 Z1076 86)
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u53 := (R u117 Z2700 117)
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have good : Claims4 f s2573409 := ⟨⟨⟨⟨⟨(R u1 Z12 1),(R u98 Z2157 98),Z3946,(R u1 Z12 1)⟩,⟨Z565,(R u109 Z2364 109),Z565,Z565⟩,⟨(R u86 (R u82 Z1119 82) 86),(R u127 (R u117 Z2843 117) 127),(R u86 (R u82 Z1119 82) 86),(R u86 (R u82 Z1119 82) 86)⟩,⟨(R u86 Z1528 86),Z3572,(R u86 Z1528 86),(R u86 Z1528 86)⟩⟩,⟨⟨Z185,Z2224,Z4054,Z185⟩,⟨Z721,(R (R Z2486 u104 104) u128 128),Z721,Z721⟩,⟨(R u86 Z1211 86),(R Z2990 u50 50),(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨Z1649,Z3716,Z1649,Z1649⟩⟩,⟨⟨(R u39 Z316 39),Z2261,Z4140,(R u39 Z316 39)⟩,⟨Z819,Z2678,Z819,Z819⟩,⟨Z1341,(R (R Z3119 u123 123) u128 128),Z1341,Z1341⟩,⟨(R (R Z1795 u97 97) u103 103),Z3826,(R (R Z1795 u97 97) u103 103),(R (R Z1795 u97 97) u103 103)⟩⟩,⟨⟨(R u65 Z452 65),(R (R u109 Z2323 109) u125 125),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1023,(R (R u117 Z2751 117) u125 125),Z1023,Z1023⟩,⟨Z1413,(R u127 Z3260 127),Z1413,Z1413⟩,⟨(R u40 (R u39 Z2016 39) 40),Z3902,(R u40 (R u39 Z2016 39) 40),(R u40 (R u39 Z2016 39) 40)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z2170,(R (R Z3965 u15 15) u79 79),(R u65 Z28 65)⟩,⟨Z618,Z2370,Z618,Z618⟩,⟨Z1129,(R (R Z2906 u104 104) u128 128),Z1129,Z1129⟩,⟨(R u86 Z1535 86),Z3614,(R u86 Z1535 86),(R u86 Z1535 86)⟩⟩,⟨⟨(R u1 Z206 1),Z2230,Z4062,(R u1 Z206 1)⟩,⟨Z790,(R (R (R Z2538 u81 81) u97 97) u114 114),Z790,Z790⟩,⟨(R u86 Z1224 86),Z3003,(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨(R (R Z1657 u95 95) u128 128),Z3762,(R (R Z1657 u95 95) u128 128),(R (R Z1657 u95 95) u128 128)⟩⟩,⟨⟨Z353,Z2267,Z4166,Z353⟩,⟨Z823,(R (R Z2699 u84 84) u114 114),Z823,Z823⟩,⟨Z1370,(R u63 (R u61 Z3128 61) 63),Z1370,Z1370⟩,⟨(R u98 Z1840 98),Z3854,(R u98 Z1840 98),(R u98 Z1840 98)⟩⟩,⟨⟨(R (R Z510 u66 66) u90 90),(R (R u109 Z2328 109) u125 125),(R (R Z510 u66 66) u90 90),(R (R Z510 u66 66) u90 90)⟩,⟨(R u86 Z1057 86),(R (R (R Z2778 u22 22) u50 50) u53 53),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R (R Z1441 u84 84) u90 90),Z3337,(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R u40 Z2031 40),Z3915,(R u40 Z2031 40),(R u40 Z2031 40)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z2196 u47 47) u59 59),(R (R Z3975 u15 15) u79 79),(R u65 Z117 65)⟩,⟨(R u109 Z653 109),(R u127 (R u109 Z2420 109) 127),(R u109 Z653 109),(R u109 Z653 109)⟩,⟨(R Z1179 u95 95),Z2912,(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨Z1542,Z3618,Z1542,Z1542⟩⟩,⟨⟨(R u65 Z237 65),Z2250,Z4075,(R u65 Z237 65)⟩,⟨Z794,Z2627,Z794,Z794⟩,⟨Z1274,(R (R Z3017 u90 90) u114 114),Z1274,Z1274⟩,⟨(R u98 Z1739 98),Z3769,(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩,⟨⟨(R Z403 u104 104),(R u109 Z2303 109),(R Z403 u104 104),(R Z403 u104 104)⟩,⟨Z917,(R u117 Z2732 117),Z917,Z917⟩,⟨(R (R Z1392 u95 95) u123 123),(R Z3203 u64 64),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,⟨(R u40 (R u34 Z1918 34) 40),Z3866,(R u40 (R u34 Z1918 34) 40),(R u40 (R u34 Z1918 34) 40)⟩⟩,⟨⟨Z541,Z2345,Z541,Z541⟩,⟨(R u117 Z1064 117),(R u117 Z2787 117),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1490,Z3452,Z1490,Z1490⟩,⟨(R u109 Z2102 109),(R (R Z3919 u15 15) u79 79),(R u109 Z2102 109),(R u109 Z2102 109)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z2219 u123 123),(R (R Z3980 u15 15) u79 79),(R u65 Z128 65)⟩,⟨(R Z665 u79 79),Z2474,(R Z665 u79 79),(R Z665 u79 79)⟩,⟨Z1190,(R (R Z2960 u123 123) u125 125),Z1190,Z1190⟩,⟨(R (R Z1629 u31 31) u64 64),Z3635,(R (R Z1629 u31 31) u64 64),(R (R Z1629 u31 31) u64 64)⟩⟩,⟨⟨(R u86 Z287 86),Z2255,Z4135,(R u86 Z287 86)⟩,⟨Z814,(R Z2645 u123 123),Z814,Z814⟩,⟨(R (R Z1285 u81 81) u90 90),(R (R Z3096 u59 59) u64 64),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z1781,Z3789,Z1781,Z1781⟩⟩,⟨⟨(R u65 Z446 65),(R u109 Z2309 109),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z961,(R u117 Z2745 117),Z961,Z961⟩,⟨Z1400,(R (R Z3224 u125 125) u128 128),Z1400,Z1400⟩,⟨(R u98 Z1948 98),Z3895,(R u98 Z1948 98),(R u98 Z1948 98)⟩⟩,⟨⟨Z554,(R u109 Z2359 109),Z554,Z554⟩,⟨(R u86 (R u82 Z1108 82) 86),(R u86 Z2794 86),(R u86 (R u82 Z1108 82) 86),(R u86 (R u82 Z1108 82) 86)⟩,⟨(R (R Z1499 u95 95) u125 125),Z3536,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨(R u98 Z2145 98),Z3931,(R u98 Z2145 98),(R u98 Z2145 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u98 Z2158 98),Z3952,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨Z612,(R u109 Z2365 109),Z612,Z612⟩,⟨(R u86 (R u82 Z1120 82) 86),(R u127 (R u117 Z2847 117) 127),(R u86 (R u82 Z1120 82) 86),(R u86 (R u82 Z1120 82) 86)⟩,⟨Z1529,Z3578,Z1529,Z1529⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),Z2227,Z4056,(R (R Z191 u66 66) u84 84)⟩,⟨Z777,Z2488,Z777,Z777⟩,⟨(R u86 Z1212 86),Z2992,(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨(R (R Z1654 u95 95) u128 128),Z3722,(R (R Z1654 u95 95) u128 128),(R (R Z1654 u95 95) u128 128)⟩⟩,⟨⟨Z329,Z2262,Z4154,Z329⟩,⟨Z820,Z2681,Z820,Z820⟩,⟨(R (R Z1363 u31 31) u59 59),(R (R Z3120 u123 123) u128 128),(R (R Z1363 u31 31) u59 59),(R (R Z1363 u31 31) u59 59)⟩,⟨(R u98 Z1827 98),Z3829,(R u98 Z1827 98),(R u98 Z1827 98)⟩⟩,⟨⟨Z471,(R (R u109 Z2325 109) u125 125),Z471,Z471⟩,⟨(R (R (R Z1048 u17 17) u22 22) u53 53),(R (R u117 Z2752 117) u125 125),(R (R (R Z1048 u17 17) u22 22) u53 53),(R (R (R Z1048 u17 17) u22 22) u53 53)⟩,⟨Z1426,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z1426,Z1426⟩,⟨(R u40 (R u39 Z2019 39) 40),Z3903,(R u40 (R u39 Z2019 39) 40),(R u40 (R u39 Z2019 39) 40)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z2179,(R (R Z3966 u15 15) u79 79),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z650,Z2371,Z650,Z650⟩,⟨(R (R Z1151 u31 31) u55 55),(R (R Z2909 u104 104) u128 128),(R (R Z1151 u31 31) u55 55),(R (R Z1151 u31 31) u55 55)⟩,⟨Z1536,Z3615,Z1536,Z1536⟩⟩,⟨⟨(R u65 Z231 65),Z2232,Z4063,(R u65 Z231 65)⟩,⟨Z791,(R (R Z2615 u55 55) u59 59),Z791,Z791⟩,⟨Z1228,(R (R Z3013 u90 90) u114 114),Z1228,Z1228⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3763,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩⟩,⟨⟨Z400,Z2268,Z400,Z400⟩,⟨(R Z825 u79 79),(R u117 Z2727 117),(R Z825 u79 79),(R Z825 u79 79)⟩,⟨Z1381,(R u63 (R u61 Z3137 61) 63),Z1381,Z1381⟩,⟨(R u98 Z1841 98),Z3858,(R u98 Z1841 98),(R u98 Z1841 98)⟩⟩,⟨⟨Z512,Z2329,Z512,Z512⟩,⟨(R u117 (R u86 Z1058 86) 117),(R u117 Z2781 117),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨Z1447,Z3339,Z1447,Z1447⟩,⟨Z2064,Z3916,Z2064,Z2064⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z2200,(R (R Z3977 u15 15) u79 79),(R u65 Z125 65)⟩,⟨(R u109 Z654 109),Z2435,(R u109 Z654 109),(R u109 Z654 109)⟩,⟨(R Z1180 u95 95),Z2947,(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨(R u86 Z1546 86),Z3619,(R u86 Z1546 86),(R u86 Z1546 86)⟩⟩,⟨⟨(R u65 Z238 65),Z2252,Z4077,(R u65 Z238 65)⟩,⟨Z795,Z2630,Z795,Z795⟩,⟨Z1277,(R (R Z3092 u59 59) u64 64),Z1277,Z1277⟩,⟨(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3774,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114)⟩⟩,⟨⟨(R Z405 u104 104),(R u109 Z2304 109),(R Z405 u104 104),(R Z405 u104 104)⟩,⟨Z924,(R u117 Z2736 117),Z924,Z924⟩,⟨(R (R Z1393 u95 95) u123 123),Z3220,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨(R u98 Z1936 98),Z3874,(R u98 Z1936 98),(R u98 Z1936 98)⟩⟩,⟨⟨Z542,(R u109 Z2356 109),Z542,Z542⟩,⟨(R u117 Z1069 117),(R u117 (R u86 Z2788 86) 117),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R (R Z1495 u95 95) u125 125),Z3488,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,⟨(R u109 Z2103 109),Z3923,(R u109 Z2103 109),(R u109 Z2103 109)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z2221 u123 123),Z4035,(R u65 Z129 65)⟩,⟨Z694,(R (R Z2482 u104 104) u128 128),Z694,Z694⟩,⟨Z1191,(R (R Z2961 u123 123) u125 125),Z1191,Z1191⟩,⟨(R (R Z1630 u31 31) u64 64),Z3637,(R (R Z1630 u31 31) u64 64),(R (R Z1630 u31 31) u64 64)⟩⟩,⟨⟨Z288,Z2256,Z4137,Z288⟩,⟨Z816,(R Z2646 u123 123),Z816,Z816⟩,⟨(R (R Z1286 u81 81) u90 90),Z3111,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z1782,Z3792,Z1782,Z1782⟩⟩,⟨⟨(R u65 Z447 65),(R u109 Z2311 109),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z963,(R (R u117 Z2747 117) u125 125),Z963,Z963⟩,⟨Z1401,(R (R Z3225 u125 125) u128 128),Z1401,Z1401⟩,⟨(R (R (R u39 Z1984 39) u47 47) u55 55),Z3896,(R (R (R u39 Z1984 39) u47 47) u55 55),(R (R (R u39 Z1984 39) u47 47) u55 55)⟩⟩,⟨⟨Z558,(R u109 Z2361 109),Z558,Z558⟩,⟨(R u86 (R u82 Z1109 82) 86),(R u127 (R u117 Z2834 117) 127),(R u86 (R u82 Z1109 82) 86),(R u86 (R u82 Z1109 82) 86)⟩,⟨Z1500,Z3539,Z1500,Z1500⟩,⟨(R u98 Z2148 98),Z3936,(R u98 Z2148 98),(R u98 Z2148 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u98 Z2160 98),(R (R Z3963 u15 15) u79 79),(R u65 Z24 65)⟩,⟨Z615,Z2367,Z615,Z615⟩,⟨(R u86 (R u82 Z1121 82) 86),(R u127 Z2850 127),(R u86 (R u82 Z1121 82) 86),(R u86 (R u82 Z1121 82) 86)⟩,⟨Z1530,Z3579,Z1530,Z1530⟩⟩,⟨⟨(R u1 Z195 1),Z2228,Z4059,(R u1 Z195 1)⟩,⟨Z788,(R (R (R (R Z2513 u17 17) u33 33) u50 50) u53 53),Z788,Z788⟩,⟨(R u86 Z1222 86),Z2994,(R u86 Z1222 86),(R u86 Z1222 86)⟩,⟨(R (R Z1655 u95 95) u128 128),Z3756,(R (R Z1655 u95 95) u128 128),(R (R Z1655 u95 95) u128 128)⟩⟩,⟨⟨Z332,Z2265,Z4162,Z332⟩,⟨Z821,Z2690,Z821,Z821⟩,⟨(R (R Z1364 u31 31) u59 59),(R (R Z3122 u123 123) u128 128),(R (R Z1364 u31 31) u59 59),(R (R Z1364 u31 31) u59 59)⟩,⟨(R u98 Z1828 98),Z3832,(R u98 Z1828 98),(R u98 Z1828 98)⟩⟩,⟨⟨(R Z483 u2 2),(R (R u109 Z2326 109) u125 125),(R Z483 u2 2),(R Z483 u2 2)⟩,⟨(R u86 Z1051 86),Z2753,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z1427,Z3327,Z1427,Z1427⟩,⟨(R u40 (R u39 Z2020 39) 40),Z3909,(R u40 (R u39 Z2020 39) 40),(R u40 (R u39 Z2020 39) 40)⟩⟩⟩,⟨⟨⟨Z88,(R (R Z2191 u47 47) u59 59),(R (R Z3970 u15 15) u79 79),Z88⟩,⟨(R u109 Z651 109),(R u127 (R u109 Z2411 109) 127),(R u109 Z651 109),(R u109 Z651 109)⟩,⟨(R (R Z1154 u31 31) u55 55),(R (R Z2910 u104 104) u128 128),(R (R Z1154 u31 31) u55 55),(R (R Z1154 u31 31) u55 55)⟩,⟨(R u86 Z1540 86),Z3616,(R u86 Z1540 86),(R u86 Z1540 86)⟩⟩,⟨⟨(R u65 Z232 65),Z2233,Z4064,(R u65 Z232 65)⟩,⟨Z792,(R (R Z2619 u55 55) u59 59),Z792,Z792⟩,⟨Z1235,(R (R Z3015 u90 90) u114 114),Z1235,Z1235⟩,⟨(R u98 Z1735 98),Z3764,(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩,⟨⟨(R Z401 u104 104),Z2269,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R Z827 u79 79),(R u117 Z2729 117),(R Z827 u79 79),(R Z827 u79 79)⟩,⟨(R (R Z1389 u95 95) u123 123),Z3177,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,⟨(R u117 (R u109 Z1886 109) 117),Z3860,(R u117 (R u109 Z1886 109) 117),(R u117 (R u109 Z1886 109) 117)⟩⟩,⟨⟨Z516,Z2342,Z516,Z516⟩,⟨(R u117 (R u86 Z1059 86) 117),(R u117 Z2782 117),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨Z1478,Z3375,Z1478,Z1478⟩,⟨(R u109 Z2091 109),Z3917,(R u109 Z2091 109),(R u109 Z2091 109)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z2203,(R (R Z3978 u15 15) u79 79),(R u65 Z126 65)⟩,⟨(R u109 Z663 109),(R (R Z2458 u47 47) u64 64),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R Z1181 u95 95),Z2948,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z1606,Z3620,Z1606,Z1606⟩⟩,⟨⟨(R u65 Z239 65),Z2253,Z4078,(R u65 Z239 65)⟩,⟨Z796,(R Z2641 u123 123),Z796,Z796⟩,⟨Z1280,(R (R Z3093 u59 59) u64 64),Z1280,Z1280⟩,⟨(R u39 Z1763 39),Z3784,(R u39 Z1763 39),(R u39 Z1763 39)⟩⟩,⟨⟨(R u65 Z440 65),(R u109 Z2306 109),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z935,(R u117 Z2738 117),Z935,Z935⟩,⟨Z1394,Z3222,Z1394,Z1394⟩,⟨(R u98 Z1937 98),Z3875,(R u98 Z1937 98),(R u98 Z1937 98)⟩⟩,⟨⟨Z546,(R u109 Z2357 109),Z546,Z546⟩,⟨(R u86 (R u82 Z1103 82) 86),(R u117 (R u86 Z2789 86) 117),(R u86 (R u82 Z1103 82) 86),(R u86 (R u82 Z1103 82) 86)⟩,⟨(R (R Z1496 u95 95) u125 125),Z3495,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,⟨(R u109 Z2109 109),Z3924,(R u109 Z2109 109),(R u109 Z2109 109)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z2222 u123 123),Z4041,(R u65 Z130 65)⟩,⟨Z695,(R Z2483 u104 104),Z695,Z695⟩,⟨Z1192,(R (R Z2964 u123 123) u125 125),Z1192,Z1192⟩,⟨(R (R Z1631 u31 31) u64 64),Z3639,(R (R Z1631 u31 31) u64 64),(R (R Z1631 u31 31) u64 64)⟩⟩,⟨⟨Z300,Z2257,Z4138,Z300⟩,⟨Z817,Z2647,Z817,Z817⟩,⟨(R u18 Z1296 18),Z3112,(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨Z1792,Z3813,Z1792,Z1792⟩⟩,⟨⟨(R u65 Z449 65),(R u109 Z2313 109),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z964 u81 81) u84 84),(R (R u117 Z2748 117) u125 125),(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨Z1403,(R (R Z3226 u125 125) u128 128),Z1403,Z1403⟩,⟨(R u40 (R u39 Z2013 39) 40),(R (R Z3897 u15 15) u79 79),(R u40 (R u39 Z2013 39) 40),(R u40 (R u39 Z2013 39) 40)⟩⟩,⟨⟨(R Z559 u79 79),(R u109 Z2362 109),(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R u86 (R u82 Z1113 82) 86),(R u127 Z2837 127),(R u86 (R u82 Z1113 82) 86),(R u86 (R u82 Z1113 82) 86)⟩,⟨Z1503,Z3540,Z1503,Z1503⟩,⟨(R u98 Z2151 98),Z3938,(R u98 Z2151 98),(R u98 Z2151 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u98 Z2163 98),(R (R Z3964 u15 15) u79 79),(R u65 Z25 65)⟩,⟨Z616,Z2369,Z616,Z616⟩,⟨(R u86 Z1126 86),(R (R Z2881 u55 55) u64 64),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨(R u86 Z1534 86),Z3613,(R u86 Z1534 86),(R u86 Z1534 86)⟩⟩,⟨⟨(R u1 Z201 1),Z2229,Z4061,(R u1 Z201 1)⟩,⟨Z789,(R u117 Z2525 117),Z789,Z789⟩,⟨(R u86 Z1223 86),Z2997,(R u86 Z1223 86),(R u86 Z1223 86)⟩,⟨(R (R Z1656 u95 95) u128 128),Z3760,(R (R Z1656 u95 95) u128 128),(R (R Z1656 u95 95) u128 128)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z2266,Z4164,(R (R Z352 u79 79) u103 103)⟩,⟨Z822,(R (R Z2696 u84 84) u114 114),Z822,Z822⟩,⟨(R (R Z1366 u31 31) u59 59),(R u63 (R u61 Z3125 61) 63),(R (R Z1366 u31 31) u59 59),(R (R Z1366 u31 31) u59 59)⟩,⟨(R u98 Z1839 98),Z3848,(R u98 Z1839 98),(R u98 Z1839 98)⟩⟩,⟨⟨Z486,(R (R u109 Z2327 109) u125 125),Z486,Z486⟩,⟨(R u117 (R u86 Z1053 86) 117),Z2767,(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨Z1430,Z3335,Z1430,Z1430⟩,⟨(R u40 (R u39 Z2021 39) 40),Z3914,(R u40 (R u39 Z2021 39) 40),(R u40 (R u39 Z2021 39) 40)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z2195 u47 47) u59 59),(R (R Z3972 u15 15) u79 79),(R u65 Z115 65)⟩,⟨Z652,(R u127 Z2414 127),Z652,Z652⟩,⟨(R Z1177 u95 95),(R (R Z2911 u104 104) u128 128),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R u86 Z1541 86),Z3617,(R u86 Z1541 86),(R u86 Z1541 86)⟩⟩,⟨⟨(R u65 Z233 65),Z2242,Z4070,(R u65 Z233 65)⟩,⟨Z793,(R (R Z2620 u55 55) u59 59),Z793,Z793⟩,⟨Z1273,(R (R Z3016 u90 90) u114 114),Z1273,Z1273⟩,⟨(R u98 Z1736 98),Z3765,(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩,⟨⟨(R Z402 u104 104),Z2271,(R Z402 u104 104),(R Z402 u104 104)⟩,⟨(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u22 22) u50 50),(R u117 Z2730 117),(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u22 22) u50 50),(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u22 22) u50 50)⟩,⟨(R (R Z1390 u95 95) u123 123),Z3195,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,⟨(R u117 (R u109 Z1898 109) 117),Z3861,(R u117 (R u109 Z1898 109) 117),(R u117 (R u109 Z1898 109) 117)⟩⟩,⟨⟨Z522,Z2344,Z522,Z522⟩,⟨Z1063,(R u117 (R u86 Z2783 86) 117),Z1063,Z1063⟩,⟨Z1479,Z3417,Z1479,Z1479⟩,⟨(R u109 Z2096 109),Z3918,(R u109 Z2096 109),(R u109 Z2096 109)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z2217 u123 123),(R (R Z3979 u15 15) u79 79),(R u65 Z127 65)⟩,⟨(R u109 Z664 109),Z2465,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1182,(R (R Z2959 u123 123) u125 125),Z1182,Z1182⟩,⟨(R (R Z1628 u31 31) u64 64),Z3632,(R (R Z1628 u31 31) u64 64),(R (R Z1628 u31 31) u64 64)⟩⟩,⟨⟨(R (R Z270 u2 2) u22 22),Z2254,Z4121,(R (R Z270 u2 2) u22 22)⟩,⟨Z797,(R Z2642 u123 123),Z797,Z797⟩,⟨(R (R Z1282 u81 81) u90 90),(R (R Z3094 u59 59) u64 64),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z1780,Z3787,Z1780,Z1780⟩⟩,⟨⟨(R u65 Z443 65),(R u109 Z2307 109),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z960,(R u117 Z2742 117),Z960,Z960⟩,⟨Z1398,Z3223,Z1398,Z1398⟩,⟨(R u98 Z1938 98),Z3881,(R u98 Z1938 98),(R u98 Z1938 98)⟩⟩,⟨⟨Z547,(R u109 Z2358 109),Z547,Z547⟩,⟨(R u86 (R u82 Z1107 82) 86),Z2793,(R u86 (R u82 Z1107 82) 86),(R u86 (R u82 Z1107 82) 86)⟩,⟨(R (R Z1497 u95 95) u125 125),Z3517,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,⟨(R Z2114 u97 97),Z3925,(R Z2114 u97 97),(R Z2114 u97 97)⟩⟩⟩,⟨⟨⟨Z172,Z2223,Z4048,Z172⟩,⟨Z718,(R (R Z2485 u104 104) u128 128),Z718,Z718⟩,⟨(R u86 Z1210 86),Z2965,(R u86 Z1210 86),(R u86 Z1210 86)⟩,⟨Z1646,Z3680,Z1646,Z1646⟩⟩,⟨⟨(R u39 Z310 39),Z2258,Z4139,(R u39 Z310 39)⟩,⟨Z818,Z2652,Z818,Z818⟩,⟨(R u18 Z1303 18),(R (R Z3118 u123 123) u128 128),(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨(R (R Z1794 u97 97) u103 103),Z3823,(R (R Z1794 u97 97) u103 103),(R (R Z1794 u97 97) u103 103)⟩⟩,⟨⟨(R u65 Z450 65),(R u109 Z2317 109),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z966 u81 81) u84 84),(R (R u117 Z2750 117) u125 125),(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨Z1404,(R (R Z3227 u125 125) u128 128),Z1404,Z1404⟩,⟨(R u40 (R u39 Z2014 39) 40),Z3901,(R u40 (R u39 Z2014 39) 40),(R u40 (R u39 Z2014 39) 40)⟩⟩,⟨⟨(R Z560 u79 79),(R u109 Z2363 109),(R Z560 u79 79),(R Z560 u79 79)⟩,⟨(R u86 (R u82 Z1115 82) 86),(R u127 Z2841 127),(R u86 (R u82 Z1115 82) 86),(R u86 (R u82 Z1115 82) 86)⟩,⟨Z1516,Z3543,Z1516,Z1516⟩,⟨(R u98 Z2154 98),(R (R Z3940 u15 15) u79 79),(R u98 Z2154 98),(R u98 Z2154 98)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2573409 ok2573409)
