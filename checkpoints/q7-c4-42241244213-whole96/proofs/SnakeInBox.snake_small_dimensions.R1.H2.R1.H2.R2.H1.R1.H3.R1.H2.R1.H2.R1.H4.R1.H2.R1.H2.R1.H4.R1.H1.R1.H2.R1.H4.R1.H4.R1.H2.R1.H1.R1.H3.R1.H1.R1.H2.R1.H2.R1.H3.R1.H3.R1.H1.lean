import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (node (lf 1161964990027153418) (lf 131955220676686) (lf 1161964990027153418) (lf 1161964990027153418)) (lf 7852171315) (lf 118211661586583) (lf 3195173)) (node (lf 12282175639) (lf 11584825526706189451290) (lf 6376087631) (lf 3342675)) (node (lf 352291) (lf 7047028807) (lf 9150634525732254580904) (lf 3441021)) (node (lf 3288703019) (lf 44535523155985) (lf 8121131123) (lf 14630469667))) (node (node (node (lf 614411) (lf 128657491050586) (lf 614411) (lf 614411)) (lf 9002857885867424759956) (lf 53332287234073) (lf 3244337)) (node (lf 7969714099905612644488) (lf 4094124061) (lf 133606435250403) (lf 3408225)) (node (lf 56628540203047) (lf 50033081294923) (lf 129758144512202) (lf 113259361976336)) (node (lf 3288719403) (lf 1080978823225868432) (lf 66527500640313) (lf 15369355310))) (node (node (node (lf 1187857) (lf 16108003440) (lf 1187857) (lf 1187857)) (lf 101167352037526) (lf 12765570287955625001034) (lf 3506491)) (node (lf 33537319477261) (lf 581699) (lf 57731273252903) (lf 3228009)) (node (lf 2751782921) (lf 5436448843) (lf 130307900154029) (lf 113259898847256)) (node (lf 3288670225) (lf 133055269994707) (lf 7315628093) (lf 131953610063926))) (node (node (lf 5570224147) (lf 101717107974297) (lf 53332555816989) (lf 3211591)) (node (lf 2214830105) (lf 56630687899719) (lf 66527500755017) (lf 3506547)) (node (lf 58827026571307) (lf 1695823) (lf 1085497268139327664) (lf 113260167282716)) (node (lf 63225878470707) (lf 14295916693) (lf 3449251) (lf 14362001475)))) (node (node (node (node (lf 1368215) (lf 14362083414) (lf 1368215) (lf 1368215)) (lf 7852236853) (lf 118211594469526) (lf 3326245)) (node (lf 118209782161559) (lf 102816351084699) (lf 53332555735073) (lf 3473751)) (node (lf 10773348927599370633250) (lf 7047159881) (lf 59930565173291) (lf 3383707)) (node (lf 7315267629) (lf 62127843434513) (lf 8121131093) (lf 15704342563))) (node (node (node (lf 1155085) (lf 827488) (lf 1155085) (lf 1155085)) (lf 31339772698647) (lf 136903762043093) (lf 3359031)) (node (lf 7969822190145161560200) (lf 103916399665309) (lf 1876069) (lf 3514795)) (node (lf 11745435815) (lf 50033081278475) (lf 129207784521898) (lf 15369109520)) (node (lf 96768768688294) (lf 63228026200147) (lf 1693419987324829752) (lf 133052584837166))) (node (node (node (lf 97317584773257) (lf 16644874360) (lf 97317584773257) (lf 97317584773257)) (lf 3825655849) (lf 12765570287405265141786) (lf 3408193)) (node (lf 121506840682651) (lf 696393) (lf 1612345298024710182) (lf 3391851)) (node (lf 11879653543) (lf 5436448781) (lf 62129722695729) (lf 10201374744)) (node (lf 97318524526737) (lf 5973385299) (lf 208914457788476) (lf 113262180548666))) (node (node (lf 10182981059645284720658) (lf 136901614297241) (lf 53332555767837) (lf 3244363)) (node (lf 6509830173) (lf 12027736550504451858498) (lf 108807456308923179341512744) (lf 3252619)) (node (lf 58827026554891) (lf 5302214727) (lf 63228563054643) (lf 10469810204)) (node (lf 92487031301390908245950482) (lf 16443416725) (lf 3211529) (lf 15435874371)))) (node (node (node (node (lf 22541666230281) (lf 128657222615126) (lf 22541666230281) (lf 22541666230281)) (lf 12148170901) (lf 53332287348809) (lf 3162411)) (node (lf 14429905047) (lf 102816283967642) (lf 12986944728738600452128) (lf 3211609)) (node (lf 1482925) (lf 14564270279) (lf 1630362445917470762) (lf 3506559)) (node (lf 11611234445) (lf 53331750363153) (lf 136905641320629) (lf 100067235512366))) (node (node (node (lf 42333143965709) (lf 16107044960) (lf 42333143965709) (lf 42333143965709)) (lf 1396146674501730326) (lf 136903762043033) (lf 3506487)) (node (lf 10404368996933625331722) (lf 4094107681) (lf 958565) (lf 3342691)) (node (lf 15503532199) (lf 120410416455883) (lf 7315742797) (lf 133050571571216)) (node (lf 1450033) (lf 102157552558725185994768402) (lf 136905641107641) (lf 113261912113206))) (node (node (node (lf 936836693155217544) (lf 136354877866086) (lf 936836693155217544) (lf 936836693155217544)) (lf 66524279136281) (lf 120960977617050) (lf 3522881)) (node (lf 10805797015) (lf 1876169) (lf 127558852821190) (lf 3285391)) (node (lf 11879653513) (lf 14832738507) (lf 1657386792527921200) (lf 131951596797976)) (node (lf 132503030849681) (lf 6241853525) (lf 3162371) (lf 12483076154))) (node (node (lf 116560313385109) (lf 1116994424628740248) (lf 6241755165) (lf 3359055)) (node (lf 6509830161) (lf 14430052551) (lf 132506789404873) (lf 3449251)) (node (lf 102816082665643) (lf 114912858300615) (lf 1666395090623021106) (lf 131951865233436)) (node (lf 133603213615283) (lf 48934106488855) (lf 3277077) (lf 16643981379)))) (node (node (node (node (lf 13490135177) (lf 14630518874) (lf 13490135177) (lf 13490135177)) (lf 16443187381) (lf 66526426882073) (lf 3359023)) (node (lf 84628054252200188107210772) (lf 4094124061) (lf 63229100089443) (lf 3490139)) (node (lf 1368103) (lf 15638143177) (lf 130307900334283) (lf 95667175669776)) (node (lf 15906349229) (lf 114912858316945) (lf 2039929) (lf 117659421818926))) (node (node (node (lf 5301739531) (lf 15436914790) (lf 5301739531) (lf 5301739531)) (lf 100617327796375) (lf 1117012018962432152) (lf 3359035)) (node (lf 14698373275) (lf 175925887434784) (lf 2007269) (lf 3457383)) (node (lf 15503646887) (lf 119860593524939) (lf 7315497005) (lf 95667712540696)) (node (lf 7583703087) (lf 133605092925651) (lf 1121530463204868280) (lf 12214640694))) (node (node (node (lf 3422724115) (lf 133057014022256) (lf 3422724115) (lf 3422724115)) (lf 8120639529) (lf 1810525) (lf 3227973)) (node (lf 1310874) (lf 125358554317000) (lf 1908841) (lf 3506545)) (node (lf 15637749897) (lf 15906513101) (lf 16175177905) (lf 95667980976156)) (node (lf 1466419) (lf 7852433429) (lf 3285391) (lf 131953878499386))) (node (node (lf 47830433718291) (lf 33539064422427) (lf 6510338139) (lf 3244369)) (node (lf 10805780625) (lf 15503909063) (lf 136905372803273) (lf 3219847)) (node (lf 102266259734699) (lf 13960339654) (lf 134156727894194) (lf 12214255651)) (node (lf 133053390684339) (lf 12617996333166656897046) (lf 3490077) (lf 13825253454))))) (node (node (node (node (node (lf 1237129) (lf 133054732320846) (lf 1237129) (lf 1237129)) (lf 4094107701) (lf 118761685926086) (lf 3227941)) (node (lf 14429659287) (lf 1414162721943142426) (lf 6376054863) (lf 3359063)) (node (lf 417827) (lf 4899528713) (lf 9150666052578913616040) (lf 3506557)) (node (lf 4094009387) (lf 53331750412361) (lf 66528306159669) (lf 786467))) (node (node (node (lf 2885902347) (lf 131956025983066) (lf 2885902347) (lf 2885902347)) (lf 1499191) (lf 66526963769369) (lf 3162419)) (node (lf 7969822190145161576596) (lf 499765) (lf 128658297356515) (lf 3440993)) (node (lf 10846928735012546469922) (lf 58829174317131) (lf 129758144512170) (lf 117657408552976)) (node (lf 3154468903) (lf 1728595) (lf 1693419988130267224) (lf 126455514972206))) (node (node (node (lf 3288473613) (lf 16241279077) (lf 3288473613) (lf 3288473613)) (lf 100617260679318) (lf 104575551798932480008470554) (lf 3522875)) (node (lf 85837127663781805736280084) (lf 614467) (lf 1612345848116297798) (lf 3309929)) (node (lf 3825606697) (lf 6241755211) (lf 1080994217999302828) (lf 117657945423896)) (node (lf 7583703081) (lf 133055538430163) (lf 208914994790492) (lf 133053121708086))) (node (node (lf 3422773267) (lf 136901614297269) (lf 6241869901) (lf 3293511)) (node (lf 53328528777241) (lf 56630687948871) (lf 66527500754985) (lf 3277173)) (node (lf 58827831877675) (lf 44535523139655) (lf 1990771) (lf 117658213859356)) (node (lf 63225610002451) (lf 14832836821) (lf 3482023) (lf 14630469699)))) (node (node (node (node (lf 1630359) (lf 14362124374) (lf 1630359) (lf 1630359)) (lf 7852171285) (lf 1777753) (lf 3162407)) (node (lf 1499287) (lf 103366643826858) (lf 53332287299617) (lf 3490135)) (node (lf 1417385) (lf 7047028745) (lf 59930564976683) (lf 3408255)) (node (lf 7315365933) (lf 62128917192781) (lf 8121131061) (lf 16107044899))) (node (node (node (lf 15944059559947) (lf 1876064) (lf 15944059559947) (lf 15944059559947)) (lf 30239992635415) (lf 119311441764505) (lf 3408183)) (node (lf 1269787) (lf 103916399599773) (lf 827491) (lf 3539297)) (node (lf 127005338443943) (lf 58829174300683) (lf 1941613) (lf 126453501706256)) (node (lf 11812593834) (lf 63228026216531) (lf 16712114409) (lf 136351119769646))) (node (node (node (lf 114910844559497) (lf 128658296356966) (lf 114910844559497) (lf 114910844559497)) (lf 3825655833) (lf 121510733439179) (lf 3440961)) (node (lf 8117414157133615939732) (lf 11953940565911115726914) (lf 128108608643271) (lf 3457387)) (node (lf 12416524455) (lf 7315628109) (lf 62129722499121) (lf 15369175064)) (node (lf 132503030849709) (lf 6241820755) (lf 3129438) (lf 117660227125306))) (node (node (lf 10182981059645553156114) (lf 136901614280857) (lf 6510321741) (lf 3342667)) (node (lf 2214797329) (lf 118211393167559) (lf 108807751456828358694338600) (lf 3375481)) (node (lf 90067113590792198824411146) (lf 6375989323) (lf 1666395641519816786) (lf 15369207836)) (node (lf 92487031319405306755432466) (lf 9003002018649834406036) (lf 3211535) (lf 15704342595)))) (node (node (node (node (lf 40133852274697) (lf 131955757547606) (lf 40133852274697) (lf 40133852274697)) (lf 16443154611) (lf 66526963769431) (lf 3244331)) (node (lf 1253401) (lf 1548349) (lf 12986944728738332016672) (lf 3359067)) (node (lf 1876141) (lf 15638012103) (lf 1630362445917274154) (lf 3539327)) (node (lf 15906218155) (lf 62128917192721) (lf 134706483601589) (lf 102266258800686))) (node (node (node (lf 112161729937549) (lf 16241279072) (lf 112161729937549) (lf 112161729937549)) (lf 1396146124410372118) (lf 136903762026649) (lf 3522871)) (node (lf 12550643867) (lf 4094042145) (lf 1876195) (lf 3359079)) (node (lf 12282355879) (lf 129206509478091) (lf 7315742765) (lf 136349106503696)) (node (lf 3288719405) (lf 102158438002440724053245970) (lf 16712016089) (lf 117659958689846))) (node (node (node (lf 936845489248239752) (lf 131957099724906) (lf 936845489248239752) (lf 936845489248239752)) (lf 3825639449) (lf 120960977551514) (lf 3547567)) (node (lf 10738679958) (lf 1745101) (lf 127558852821158) (lf 3375473)) (node (lf 15637815465) (lf 15906480331) (lf 1657386792527724592) (lf 133051108442136)) (node (lf 132503030833297) (lf 7852466261) (lf 3187075) (lf 15369453626))) (node (node (lf 116560313417877) (lf 1116994424628641944) (lf 121510733455517) (lf 3440975)) (node (lf 10625756950164750401552) (lf 127008023109831) (lf 132506789404841) (lf 3473785)) (node (lf 129204361732267) (lf 114363102478534) (lf 134706483716275) (lf 133051376877596)) (node (lf 133603213631667) (lf 52232641470487) (lf 3522841) (lf 117661569302606)))) (node (node (node (node (lf 5033271307) (lf 14630559834) (lf 5033271307) (lf 5033271307)) (lf 12685058197) (lf 66526963769429) (lf 3440943)) (node (lf 84628054252200188107210760) (lf 499771) (lf 106993846205060452603936802) (lf 3539291)) (node (lf 30239724216359) (lf 15638012041) (lf 130307900334251) (lf 100065222246416)) (node (lf 15906218125) (lf 132505178595529) (lf 66528306077785) (lf 119858445107246))) (node (node (node (lf 5301985297) (lf 15704342629) (lf 5301985297) (lf 5301985297)) (lf 828762948696850582) (lf 1117012018828214424) (lf 3391803)) (node (lf 119859250954395) (lf 175925887369248) (lf 1892455) (lf 3506535)) (node (lf 1384489) (lf 128656686547147) (lf 110016382146554406048989228) (lf 100065759117336)) (node (lf 62125695688721) (lf 133605361361107) (lf 7852630109) (lf 15369420854))) (node (node (node (lf 5570207763) (lf 136355548954736) (lf 5570207763) (lf 5570207763)) (lf 8120639513) (lf 53332555817045) (lf 3260741)) (node (lf 1310870) (lf 1630279) (lf 66528037642343) (lf 3359091)) (node (lf 8560118009301034123400) (lf 14027432077) (lf 16175145169) (lf 100066027552796)) (node (lf 32439284441139) (lf 14564368595) (lf 3293443) (lf 133053390143546))) (node (node (lf 47832447000599) (lf 1414163272303001642) (lf 6510338135) (lf 3162451)) (node (lf 88521223381137) (lf 1646665) (lf 9150666052579048063176) (lf 3375485)) (node (lf 128654538801323) (lf 13893189830) (lf 134156727763122) (lf 12482723875)) (node (lf 1482805) (lf 12617996333166656798742) (lf 3522845) (lf 15369617486))))) (node (node (node (node (node (lf 1368201) (lf 136353267253326) (lf 1368201) (lf 1368201)) (lf 3825639445) (lf 118761685926038) (lf 3260709)) (node (lf 12282175639) (lf 103916399648939) (lf 53332555800657) (lf 3408215)) (node (lf 811043) (lf 5973352521) (lf 1925227) (lf 3539325)) (node (lf 4094042157) (lf 62128917192783) (lf 7852679253) (lf 1876003))) (node (node (node (lf 5033385995) (lf 133055537627226) (lf 5033385995) (lf 5033385995)) (lf 31339772796967) (lf 103972048106303450790821912) (lf 3277107)) (node (lf 7969822186296669536392) (lf 499757) (lf 133056343867619) (lf 3473761)) (node (lf 10847144907794660253730) (lf 50032947060747) (lf 129758144315562) (lf 119856431841296)) (node (lf 1360113478899417126) (lf 50033618231379) (lf 1693419988130267192) (lf 128654538260526))) (node (node (node (lf 5436088337) (lf 16242221170) (lf 5436088337) (lf 5436088337)) (lf 1515577) (lf 12765570287955625000986) (lf 3350935)) (node (lf 85837127663781805736280076) (lf 680003) (lf 1612345848116297766) (lf 3342697)) (node (lf 7046832169) (lf 6241787981) (lf 1974385) (lf 119856968712216)) (node (lf 7583703057) (lf 133055538446547) (lf 208914994790460) (lf 136351656640566))) (node (node (lf 5570256915) (lf 101717107875993) (lf 6241869853) (lf 3424585)) (node (lf 2214830097) (lf 12027664488512367419458) (lf 66528037642313) (lf 3309941)) (node (lf 32438747488267) (lf 5436465227) (lf 64329148555315) (lf 119857237147676)) (node (lf 63225878437907) (lf 16443449557) (lf 3547567) (lf 786499)))) (node (node (node (node (lf 1630375) (lf 15369683030) (lf 1630375) (lf 1630375)) (lf 12416622771) (lf 53332287348821) (lf 3260711)) (node (lf 1761431) (lf 103366643826842) (lf 12986944728738600517712) (lf 3539287)) (node (lf 1482921) (lf 99135754527527676485877768) (lf 58830516477995) (lf 3441023)) (node (lf 11879686315) (lf 53331750395921) (lf 112434528969722038816768052) (lf 16241279011))) (node (node (node (lf 42332338626571) (lf 15435874400) (lf 42332338626571) (lf 42332338626571)) (lf 1396146674501828646) (lf 136903762043081) (lf 3424567)) (node (lf 50031738724379) (lf 103915929829532) (lf 860261) (lf 3162467)) (node (lf 12282306727) (lf 99739700883462732043010058) (lf 7584194667) (lf 128652524994576)) (node (lf 11812593830) (lf 50033618214931) (lf 16712114361) (lf 102266795671606))) (node (node (node (lf 114910844690577) (lf 131956831289446) (lf 114910844690577) (lf 114910844690577)) (lf 8120639543) (lf 120410684874907) (lf 3473729)) (node (lf 8117414155484147122316) (lf 1679561) (lf 128108608413863) (lf 3244397)) (node (lf 15637749927) (lf 100344827939109294114947084) (lf 62129454063665) (lf 126454038577176)) (node (lf 97318524493969) (lf 7852433491) (lf 2040049) (lf 119859250413626))) (node (node (lf 99516339658901) (lf 136901614182553) (lf 53332555702301) (lf 3375437)) (node (lf 53328528744465) (lf 13893181639) (lf 108807751488355205353373736) (lf 3408249)) (node (lf 90068884478223274941366282) (lf 6375989319) (lf 1666395641519816754) (lf 126454307012636)) (node (lf 102816619602099) (lf 1761367) (lf 3522833) (lf 16107044931)))) (node (node (node (node (lf 1188989886728896521) (lf 133055269191766) (lf 1188989886728896521) (lf 1188989886728896521)) (lf 12685090997) (lf 53332287348761) (lf 3309867)) (node (lf 48932092911641) (lf 4094124085) (lf 12986944727638820388896) (lf 3391835)) (node (lf 1876149) (lf 14564335817) (lf 13355929156955920744490) (lf 83572547584016)) (node (lf 12685025453) (lf 101553901283135817486237712) (lf 1103514964915290292) (lf 11677491246))) (node (node (node (lf 112161730035853) (lf 16643981408) (lf 112161730035853) (lf 112161730035853)) (lf 101717107957927) (lf 136903761928345) (lf 3211577)) (node (lf 14698127515) (lf 3825606689) (lf 1908965) (lf 3408231)) (node (lf 127005875364007) (lf 129207314784459) (lf 7584194637) (lf 85772107743256)) (node (lf 3288719401) (lf 102158438020455122562727954) (lf 16712016057) (lf 119858981978166))) (node (node (node (lf 936845490254913672) (lf 133056611369066) (lf 936845490254913672) (lf 936845490254913672)) (lf 8120639541) (lf 990912328639266970) (lf 3178821)) (node (lf 10738679958) (lf 1876173) (lf 127558852591782) (lf 3457393)) (node (lf 12416524425) (lf 13758980237) (lf 1657386792259289136) (lf 136349643374616)) (node (lf 132503030800529) (lf 5973385237) (lf 3195139) (lf 126456320278586))) (node (node (lf 1237015) (lf 1116994424494424216) (lf 121510733389981) (lf 3457359)) (node (lf 10805813401) (lf 14430101703) (lf 136904835915977) (lf 3539321)) (node (lf 129205167038635) (lf 114363102478534) (lf 133605898215603) (lf 136349911810076)) (node (lf 102266796671155) (lf 52232641372183) (lf 3277083) (lf 119860592590926)))) (node (node (node (node (lf 221195) (lf 15369715802) (lf 221195) (lf 221195)) (lf 16443220149) (lf 53332287332377) (lf 3457327)) (node (lf 119307817394325) (lf 4094124085) (lf 106994141352965631956762658) (lf 3318163)) (node (lf 56628003282983) (lf 8560262142083443769480) (lf 130307900137643) (lf 102264245534736)) (node (lf 1433647) (lf 114912858284177) (lf 66528306077753) (lf 11677728814))) (node (node (node (lf 5301985291) (lf 15705350250) (lf 5301985291) (lf 5301985291)) (lf 101167352135846) (lf 1794139) (lf 3440955)) (node (lf 1286173) (lf 175925618933792) (lf 57731273482311) (lf 3539303)) (node (lf 3288670247) (lf 128657491853515) (lf 132507057873101) (lf 102264782405656)) (node (lf 3288702993) (lf 133605361377491) (lf 7852630077) (lf 126456051843126))) (node (node (node (lf 1812127763) (lf 136355683172466) (lf 1812127763) (lf 1812127763)) (lf 66524279021593) (lf 53332555817037) (lf 3293509)) (node (lf 1261718) (lf 47834058006599) (lf 62129454243913) (lf 3391859)) (node (lf 1400875) (lf 15906611405) (lf 16175145137) (lf 102265050841116)) (node (lf 63225878454323) (lf 14832804051) (lf 3326211) (lf 136351925076026))) (node (node (lf 47832446984211) (lf 1414163272303001626) (lf 6510338127) (lf 3277139)) (node (lf 88521156264080) (lf 5436416071) (lf 9150666052579048063144) (lf 3391869)) (node (lf 128655344107691) (lf 1712209) (lf 133605831098546) (lf 13825064995)) (node (lf 3825639475) (lf 12617996332616565440534) (lf 3244321) (lf 126457662455886))))) (node (node (node (node (node (lf 1630345) (lf 119861129461846) (lf 1630345) (lf 1630345)) (lf 7852204085) (lf 118761685827734) (lf 3309861)) (node (lf 14429659287) (lf 103916399583387) (lf 53332555800609) (lf 3424599)) (node (lf 434217) (lf 7047094345) (lf 59930565173323) (lf 3359103)) (node (lf 3288702989) (lf 53331750412305) (lf 7852679221) (lf 15435874339))) (node (node (node (lf 5033517067) (lf 136354072559706) (lf 5033517067) (lf 5033517067)) (lf 31339772796951) (lf 103972048137830297449857048) (lf 3309875)) (node (lf 7969822190145161576584) (lf 499741) (lf 133056612303075) (lf 3490145)) (node (lf 10847144912192706764834) (lf 58829979639883) (lf 1062978719843958954) (lf 9664462864)) (node (lf 97318524510375) (lf 63227757764691) (lf 1693419988130136120) (lf 131953073193006))) (node (node (node (lf 82209907429036952849055752) (lf 16643981413) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 3825655861) (lf 12765570287955624935450) (lf 3375425)) (node (lf 88521223397525) (lf 811075) (lf 1612345848116068390) (lf 3359083)) (node (lf 7046897705) (lf 7315529805) (lf 62129722695761) (lf 10201333784)) (node (lf 91882494582086001678942224) (lf 1744981) (lf 208914994659388) (lf 12482797626))) (node (node (lf 5570453523) (lf 136901614297257) (lf 6510321749) (lf 3162443)) (node (lf 53328528777233) (lf 12027736546106405347394) (lf 66528037642281) (lf 3342709)) (node (lf 58827831894059) (lf 5436465223) (lf 64329148424243) (lf 10469769244)) (node (lf 92484965266054652776169490) (lf 16443482325) (lf 3383707) (lf 1876035)))) (node (node (node (node (lf 108862792450184) (lf 126458199326806) (lf 108862792450184) (lf 108862792450184)) (lf 12685058227) (lf 66526426882133) (lf 3309863)) (node (lf 14429905047) (lf 103366643761306) (lf 12986944728738600517664) (lf 3178841)) (node (lf 1876137) (lf 14027399367) (lf 1630362445917470794) (lf 3473791)) (node (lf 12684992683) (lf 62128917192777) (lf 136905641320661) (lf 16643981347))) (node (node (node (lf 24740957921293) (lf 15704342624) (lf 24740957921293) (lf 24740957921293)) (lf 1396146674501828630) (lf 119311441666201) (lf 3473719)) (node (lf 10404224881745549475850) (lf 4094107697) (lf 893029) (lf 3309923)) (node (lf 127005875314855) (lf 99740291233316286277107722) (lf 62129722712109) (lf 131951059927056)) (node (lf 11745444006) (lf 63227757748243) (lf 136905641238745) (lf 12214362166))) (node (node (node (lf 792721505079361672) (lf 133056342933606) (lf 792721505079361672) (lf 792721505079361672)) (lf 66524279136297) (lf 120960977617098) (lf 3506497)) (node (lf 8117414157133615890572) (lf 1745097) (lf 127008828350631) (lf 3309933)) (node (lf 12416589993) (lf 14027432139) (lf 1657386792527921232) (lf 128653061865496)) (node (lf 132503030849705) (lf 5704933397) (lf 2031856) (lf 12483035194))) (node (node (lf 117108525703317) (lf 1116994424628740264) (lf 6510321693) (lf 3391821)) (node (lf 6509830169) (lf 127008023060679) (lf 136905372803303) (lf 3424633)) (node (lf 90068884532266470469812234) (lf 12322848423588720623686) (lf 1666395641519685682) (lf 128653330300956)) (node (lf 133602945179827) (lf 48934106587207) (lf 3178773) (lf 16241279043)))) (node (node (node (node (lf 10268844169) (lf 136353804124246) (lf 10268844169) (lf 10268844169)) (lf 12416622741) (lf 66526426882121) (lf 3326251)) (node (lf 84628054144109948558278664) (lf 4094124077) (lf 1859683) (lf 3440987)) (node (lf 125356406571176) (lf 15638077641) (lf 1630361895557480490) (lf 85771570872336)) (node (lf 15906250925) (lf 132505178595533) (lf 1117027413064843444) (lf 113261375242286))) (node (node (node (lf 3154255883) (lf 15435874405) (lf 3154255883) (lf 3154255883)) (lf 101717107957911) (lf 1117012018962530504) (lf 3326265)) (node (lf 120409073885339) (lf 175925887434800) (lf 1941733) (lf 3424615)) (node (lf 15503581351) (lf 129207314800843) (lf 7584194605) (lf 10200834072)) (node (lf 3288719377) (lf 120410953392339) (lf 16711884985) (lf 12214599734))) (node (node (node (lf 1543675923) (lf 136355146301546) (lf 1543675923) (lf 1543675923)) (lf 3825541145) (lf 120410617757850) (lf 3195205)) (node (lf 10738679958) (lf 1876181) (lf 127008761233574) (lf 3482023)) (node (lf 15637881001) (lf 14832771277) (lf 16175177937) (lf 10469269532)) (node (lf 1080961228892078224) (lf 7852499029) (lf 3260675) (lf 128655343566906))) (node (node (lf 30238247673875) (lf 1531963) (lf 121510666272924) (lf 3490127)) (node (lf 10805813393) (lf 15503843527) (lf 136904835915945) (lf 3187075)) (node (lf 129205167055019) (lf 13960339658) (lf 134156727894226) (lf 11677319203)) (node (lf 133053122248883) (lf 12617996333166656897094) (lf 3326235) (lf 13825212494)))) (node (node (node (node (lf 352267) (lf 126458467762266) (lf 352267) (lf 352267)) (lf 16443154581) (lf 66526963769417) (lf 3522863)) (node (lf 119309428072601) (lf 4094124077) (lf 106994141370980030466244642) (lf 3375457)) (node (lf 56628540153895) (lf 1663051) (lf 129207851638955) (lf 9664225296)) (node (lf 26941189349415) (lf 132505178595473) (lf 66528305946681) (lf 11677769774))) (node (node (node (lf 148439304372234) (lf 16107044965) (lf 148439304372234) (lf 148439304372234)) (lf 101167352135830) (lf 51133398278219) (lf 3473723)) (node (lf 33537319477275) (lf 1441184869865881632) (lf 57731273482279) (lf 3211625)) (node (lf 3825541159) (lf 1679437) (lf 132507057873069) (lf 10201096216)) (node (lf 7583703085) (lf 119861130461395) (lf 7852499005) (lf 128655075131446))) (node (node (lf 3422740499) (lf 94300641405253634983526424) (lf 6510321755) (lf 3342661)) (node (lf 1318945) (lf 56630151028807) (lf 62129454243881) (lf 3424627)) (node (lf 32438747504683) (lf 14832738445) (lf 16174948529) (lf 10469531676)) (node (lf 32439284424723) (lf 16443416787) (lf 3350935) (lf 13825065027))) (node (node (lf 1253527) (lf 1414163272302936090) (lf 6376087639) (lf 3293523)) (node (lf 319523) (lf 5973286983) (lf 8855486620552901755048) (lf 3416479)) (node (lf 1417261) (lf 53331750412365) (lf 2007157) (lf 14362001443)) (node (lf 4094074931) (lf 119311441748119) (lf 3178789) (lf 128656685744206))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c6242fc3bd0805 0xdba430c1c50372 0xb62431c38508fa 0xdf41bb4865862a) (w 0x1ace38486b290cf 0x1bc430d48698c8e 0x1d32435c6b70c37 0x1c24323486d8846)) (q (w 0x20c4211875090df 0xe641bb487190b6 0x19462f2865090e7 0x21b44164875857a) (w 0x1bc4377486d90a2 0xaf243cc64b10ef 0x1284268487b838a 0x10be21782d890fb))) (q (q (w 0x1a8a30cc7090c31 0x2206377887f8de2 0x168a441c5a70926 0x1c1c2e5488589b6) (w 0x1c2437548878bce 0x222e384869e9113 0x172c34f87090e0d 0x18e2447c493111b)) (q (w 0x224634f86398e12 0x42432e869d0c0d 0x1baa44ac2cb1127 0x22662d38897910e) (w 0x132444dc5e30d71 0x227e44b8884913b 0x113a444c8890c51 0x91411f48a1866e)))) (q (q (q (w 0x22960a685029147 0x2192453c2f506f5 0x22a61bc8865869e 0x1b4a455c34f06f1) (w 0x22be38388ad8e12 0x22c61cc839d05b1 0x4cc459c177035d 0x22de09081a4916b)) (q (w 0xde245cc1f3047d 0x7cc14548bb86fa 0x22fe0dc82bc917b 0x230641184610ee1) (w 0x1dc2461c7110b95 0xb6c1bc48c58532 0x36a464c3f7118f 0x21c20348cb80fe))) (q (q (w 0x11e423d8806919b 0x202423f8818919f 0x22a41bd48d1919e 0x13540ab823c9153) (w 0x3d43b148d3825e 0x108c403874308c2 0x37c24984910826 0x235e2d0855491ab)) (q (w 0x1a7c36982bd0926 0x4dc26a48d98c8e 0x188e37b862291b7 0x7a608481e90bfe) (w 0x8b246ec08f01b9 0xf942bb48df849a 0x1402470c3b9080a 0xada266c313099a))))) (q (q (q (q (w 0x8642cb48e38536 0x162c14e85c491cb 0x23a60e581aa91cf 0x191a475c20d03e9) (w 0xcdc3b748ed8c72 0x134a477c7650ec2 0x1bfc35048f1826a 0x20c06d48f38dfa)) (q (w 0x23de04180d691eb 0x35c04080830f65 0x23ee2f386fa91f3 0x193c47ec6a90d4d) (w 0x19d2480c49111ff 0x1aa433b49038dae 0x24162f0862c8cef 0x241e37e86ff0c91))) (q (q (w 0x1a7c484c7090d25 0x243637f863a9217 0x182416585df0cbd 0x24461798372921f) (w 0x10ba489c70d0b95 0x178c30e442f8856 0x11f424188088c3b 0x1e6423d879c922b)) (q (w 0x1ecc23f87b4922f 0x20ac23c881c9233 0x247638486289237 0x191a48fc8790b4d) (w 0x248e1188921923a 0x1a0a492c6f10d0d 0x24a637589278e12 0x205a30fc5e50c3d)))) (q (q (q (w 0x1f12495c7b3049a 0x24b63db87b30826 0x1bf2497c9270d3d 0x93441a49318dfe) (w 0x189249ac7b71267 0x176630281eb0bb2 0xb2a49bc80d022d 0x177c30449398caa)) (q (w 0x81444945df8212 0x12e42bc42058596 0xaea449c4b30c13 0x2e406e493b91fe) (w 0x1f3c23d87ca927b 0x250604780da927f 0x148a315c90d0c55 0x4d40d649438942))) (q (q (w 0x251e23d8490928b 0x1a7c4a4c7090ce1 0x253637f86949297 0xde24a7c2f306f1) (w 0x186c316495185d6 0xaec43787068c37 0x21be153862d8b96 0x20ba4a9c2a70eb1)) (q (w 0x84403949558932 0x12cc25c857692af 0x256e354871092b3 0xdec18a834f0741) (w 0x178c36a495d86f2 0x1e6420987aa92bf 0x1d9c232881892c3 0x12dc1ac854292c7)))))) (q (q (q (q (q (w 0xb3c16983a092cb 0x25a638486c692cf 0x3724b5c2f706f1 0x59c13f496d816a) (w 0x434138496f8542 0x6dc15e427184e6 0x25c61d1845684e7 0x1b7a4b9c1b10359)) (q (w 0x22b436346df8de2 0x25d638486da8d8f 0x35a4bbc2f506f1 0x25ee041897981ea) (w 0x25f6085811104dd 0xae24bfc2f5001d 0x207a483c5c7120e 0x1b6a4c0c7b50242))) (q (q (w 0x1bac2d446db91f6 0x171c2f0870091f7 0x85414645e18dde 0x5c40d54983841a) (w 0x261e05c80d8930b 0xae44c4c8ed04f9 0x1fdc24088189317 0x263e37b85d0931b)) (q (w 0x264608480010bfe 0xa324c9c4d90b49 0x1bfc36e49958526 0x2666444822c932f) (w 0x132436e86ff0d69 0xfce1f983f50ae2 0x211dc1d90475 0xde21fac5d30ba2)))) (q (q (q (w 0x16042b745d18016 0x1b7631582328ba7 0x16a24cdc61d0349 0x5f2444c2311112) (w 0x9343aa499d831a 0x23b413f499f8496 0x1eaa4d0c2b911db 0x1e424d1c7dd02ce)) (q (w 0x11f440149a5849a 0x11f43d849a79066 0x11f440249a98f6e 0x2e422849ab906a) (w 0x11e423e87f4935b 0x14b4418498d931a 0x26c61cd82d8935f 0x190a4d9c1e10505))) (q (q (w 0x92c3a145e58bca 0x26de19b8520936b 0x13224dcc07501b9 0x12cc25249bb8242) (w 0x26f62f1862e894b 0x1fca4dfc33706f5 0xcdc4e0c7f708f6 0xaf24e1c91511a2)) (q (w 0x136c2d449c5849a 0x22b64568670938f 0x6ba2f1c5e30c99 0x340d649c982ba) (w 0x273614c898a9397 0x25fa4e7c1770355 0x1b520a8c14902a2 0x23406d45e38bc6))))) (q (q (q (q (w 0x18ae315822c8dab 0x15c24e8c1e11399 0x24544e049d383c2 0x2756490822e9383) (w 0x1b5c36549d78572 0x26cc28b863f0d97 0x63c0ca81aa93b3 0x276e0a481aa832b)) (q (w 0x132411689bd0d71 0x26f60f0827c8d73 0x1c8a364c6ff0d91 0x96c0db874301f2) (w 0x277e2f2827a93bb 0x2786416847d0ff9 0x19ea4f1c24d1355 0x279632a867b8dee))) (q (q (w 0x1954333c6f70ccd 0x115a4f3c2cb065a 0x6dc39749e9866e 0x6740dc89eb8f4e) (w 0x27ae43089ea93db 0x3724f7c52d0b91 0xef422b49f18012 0x27d6296855293e7)) (q (w 0xdea4fbc6f10d6d 0x3420449f985e6 0xb624fec00913f7 0x3420349ff87c6) (w 0x280e08881d69403 0x10224ecc49913b1 0x42c13a4a0585ea 0x282620c85a6940f)))) (q (q (q (w 0x1722505c6cb0a25 0x19522f3c5e70df6 0x263e1658001131e 0x28360ed81df1321) (w 0x90a507c4970af1 0x7cc1484a1183e6 0x1e5c24187989427 0x1e6423f879a8907)) (q (w 0x285e090874c942b 0x20ba251c4b30945 0x1e7250cc7ff08fa 0x123a50dc79708fa) (w 0xe4c249493b9276 0x1b6635486d8943b 0x233250fc3bd0809 0xf9c2bb4a21885e))) (q (q (w 0xaea511c3bb08a2 0x10124c4c2991312 0xaf2512c4090622 0x422490c22f1242) (w 0xd7c02945d98bb2 0xd442284a2786ae 0x7cc2be4a2988ae 0x133e26784a49457)) (q (w 0x123a516c5811131 0x25343854a2f911a 0x28ce2e584411463 0x26a51ac47908be) (w 0x263a008c01104ba 0x135212ec3210652 0x113a51bc317061e 0xa9c15c4a398676))))))) (q (q (q (q (q (q (w 0x247e48f82b89477 0x1a4a51ec0b90519 0x168a2f3c4410bce 0x13442bb84d90afe) (w 0x2906296850e947f 0x290e1fd892f0925 0x29161d683a5131d 0x132426184df0245)) (q (w 0x123c15885a6948f 0xb641db83389493 0x293617984089497 0x6ba527c45f088d) (w 0x1c2c2e549db93b6 0x294e18f837694a3 0x2956222890b091d 0x1a9a52bc0f901b5))) (q (q (w 0x1fc52b46d98db2 0x137c0e1855094b3 0x197434e86070212 0xf4c10482a50596) (w 0x1b4c37d85c30b92 0x29760f9857894b7 0xa8c52fc2070571 0x298e04580dc94c3)) (q (w 0x25dc3cc4a658172 0xacc2e44a6788f6 0x29842e24a698922 0xe3c2a74a618546) (w 0x2cc06c4a6b89ba 0xaf2537c0f714db 0x191c0e18551028e 0x299c2474a718da6)))) (q (q (q (w 0x13ac165846714b6 0x1be434e86bf0cba 0xa9408486010c0e 0x1e5c15e82bb0406) (w 0xdf41c2838b071e 0x1ddc3ca85510aa6 0x15142e785990f3e 0x29c4369869f0c8e)) (q (w 0x4241e9890e94e7 0x1ddc3ca8a71091e 0xe3c1c5869f0f3e 0x29c606f8a6c921f) (w 0x299c37d890f0b85 0x243e1be83850f2e 0x3dc533c0b501b1 0x17243cd895314eb))) (q (q (w 0xa8c2e44a7788f2 0x218453b8491121e 0x243e37d869f14e6 0x140a539c08314ad) (w 0x164c2c781170a7e 0x29e607c80d294ef 0x252e249894b06dd 0x21fe343887f091d)) (q (w 0x134a53dc3850a9d 0xe0c2494a7d89e6 0x2a0622f8a2e94ff 0x130a069c07501a5) (w 0x1a2a541c6af093e 0x28ba4adc5cb12b6 0x9941204a8588de 0x1bfc3854a87825a))))) (q (q (q (q (w 0x2a2e2e58a898dfa 0x197c1654a8d8b86 0x2a3e22f848e8cbf 0x90429f812d022d) (w 0xfec12287a700ea 0x1bac34385a7110a 0x1c1c38687090de2 0x1e842bf85930b96)) (q (w 0x2a4e37d85c49523 0x45c2a1813114f9 0x2a5600684d294fb 0x42c53b8a9789a2) (w 0x12842bb859314fa 0x42c27f4a7785a6 0x29f62dc85cd0a86 0x4342dc85cd09fd))) (q (q (w 0x1ce2475c1f511d6 0x222c3144a998106 0x172a314c22f091e 0x2a6e36b888b8e1e) (w 0x2a0254ec29b0f25 0x2a862408a9f81de 0x2a8e03d80ef1485 0x154a552c0df01ad)) (q (w 0x1a7c36986fb14d2 0x1a2e354868a94d3 0x2a262e58a890b91 0x36c343807507f5) (w 0x2a0438680df0de2 0x1c4a553c4810b96 0xa0e2e582830bca 0x2aa635586511475)))) (q (q (q (w 0x18ca555c0df01b1 0x8bc38986338ca6 0x1ec1288aad8b96 0x2ac606f80da955f) (w 0x2ace201800b0809 0x2345028aa10f2d 0x2acc3ce842b0e72 0x28ba550cab30816)) (q (w 0x22342464ab581de 0xddc55cc37d156f 0x1e5c1718aa69577 0x172a553c45f1576) (w 0x2a9c3ce48af915e 0x1e6c5508799142a 0x3a44874aa78f46 0x1c1c05987090eb2))) (q (q (w 0x5fc0cc85cb051e 0x23ac2e687a70a86 0x117c169852b0f42 0x9a453e4abb8b1e) (w 0x15dc2bd851b1576 0x258420a858f0e72 0x2a843cc82d30f42 0x2854553879d0816)) (q (w 0x294253ec79b1542 0x117c5464aa18dfe 0x227c3d34aa78afe 0x2854553879c913f) (w 0x14642bb83e51566 0x29f6295879b14fa 0x1a9c35487030b91 0x254c074848f0e07)))))) (q (q (q (q (q (w 0x1e7423d87590a56 0x2af6150827c9577 0x16e413480b911d5 0x17342a1810b09fe) (w 0x258420a87390f42 0x2acc2bd87991576 0x11cc1f183e70f3a 0xb4c22b844f08b2)) (q (w 0x2e40fa48eb94fa 0xb8c3d589611522 0x164c3d1858f0f32 0xf9455984830f3a) (w 0x15dc2be8a230f2e 0x29f44758519066e 0x153c36c848c91d7 0x2a4600580dc94fb))) (q (q (w 0x1e4a55dc28902f1 0x29dc4754abf8516 0x29ac52d48eb8f42 0x1c2434f86d3091a) (w 0x1ddc3ca85cb0e0e 0xe143d187a70f3e 0x1e9c53bc3770f2e 0x3400582409583)) (q (w 0x117c23c8ac09587 0xd641a9833f0a56 0x1e8447582d90a7a 0x2b161c285529583) (w 0x8f4563c009047d 0x2b06560879c9593 0xd4c560844f0f35 0x1e8447582d906ba)))) (q (q (q (w 0x2b2e27b8a969583 0x15f410981170b2e 0x150456084a10aee 0x23ae3d088eb05b2) (w 0x29de3d3852b14ed 0x2afe149829b157d 0xcfc1ac845f14ed 0x2afc5444ac188f2)) (q (w 0x117c0c985290aea 0x14ac3d08ac10a86 0xdda55fc47911d6 0x2afc3ce4ac186b2) (w 0x2fc0658758957f 0x2fe06f82930156 0x1a5c54785c9088a 0x1c24378869f0df6))) (q (q (w 0xb8c1fb86830d0e 0x25842ab83770f2e 0xf841ee87990b9a 0x14f416c845f0772) (w 0xe8c29587a1157e 0x1e7423c87a311d6 0x2a3e1d18a348197 0x1e7406588eb063e)) (q (w 0x2afe05a87588197 0x114c23d8a7708de 0xd641a9833f06ba 0x14f43ce83bd0f32) (w 0x32c3cd83bb05b2 0x16a2065c7a111d6 0x1bdc32a4897912e 0x153a32ac2cb0d5a))))) (q (q (q (q (w 0x1a743724a77915e 0x2b3e26d84c2959b 0x90a568c14f0481 0x23d439c4ad38016) (w 0x45a56ac0df01de 0xf7c2c882d90a82 0x2b660bc852895af 0x15e256dc12f09a5)) (q (w 0x2b5a56ec59103de 0x23ac3d08acb9596 0x134256bc0cb0942 0xe1453e84d905f2) (w 0xd4c1ac89110f2e 0x14ac3d082d9077e 0x2b7e47580cb0942 0xb9c2c68acd0cc5))) (q (q (w 0xfdc1c2838f0412 0x1bec342848d0b86 0x1a5438486ff0d3e 0xc7c22085e70d26) (w 0x150c3cc81930a52 0x2b7c16983c70772 0x1e5421e847908be 0x14ac2b187a10f3e)) (q (w 0x128425d88eb0746 0xb9e2cc87a70196 0x15042948abb08a5 0xeec16c835306ba) (w 0x15e43cd86638942 0x32c2508ad705ce 0xb9e3ce87a111d6 0x29a232cc6590595)))) (q (q (q (w 0x24443cb8385110e 0xb641df835306b2 0x11e421e80cb0a56 0xd6647587a108be) (w 0x30406f80cf0eb1 0xb2c1c5834d0922 0x163437186d10cb6 0x1a7c37d85c30412)) (q (w 0x179c34987090cda 0x1044294831f0882 0x1e640c981990336 0xee41f083dd0a86) (w 0x117c1ac82d3078e 0x158c3cf879508f2 0x32c25083a30a56 0x23ac17385990f4e))) (q (q (w 0x15e2060c79d0f42 0x3043cd86631596 0x32c25088eb0f42 0x42c2818a968183) (w 0x66e26c8a96819f 0x135a173c2f709ad 0x18ea1acc4d1114a 0x18ee13f85e79542)) (q (w 0xbe421e83bf11d5 0x32c3d084a106b2 0x33c2a1466d8182 0x1e84250866d05a6) (w 0x2a52067c0c10196 0x15e42cb810d0a06 0x33c3cd83bb0cc6 0x23ac3d080c106b2)))))))) (q (q (q (q (q (q (q (w 0x2b62060c0cb0942 0x13cc08b81f10672 0x25aa067c4a1152e 0xf7c2bc80cf0aae) (w 0x14fc29e82d90776 0x128447587a10182 0xdf452940c18196 0x1c4423c85ca8197)) (q (w 0x117c24686a70d52 0x9ea067c38508f2 0xccc45346638536 0x1a4e07887188cdb) (w 0x102c3d380cf0f2d 0x1e8416c866d1566 0x1c4450d85ca819f 0x102c24686a70d52))) (q (q (w 0x1e5c50d8ab3070a 0x113c22c835706ee 0xb64067879b066a 0xdda067c7a70f42) (w 0x33c3ce466d8666 0x3c434f8946819f 0xe6438387190e12 0xccc1bb85cb06fa)) (q (w 0xff2388c79908f6 0xca4522825d00fa 0x12344318411081a 0x1b5c34f86870cea) (w 0x1c3438787090de2 0xe14171847b0e0e 0x1c443cb88a58b96 0xcfc3cf87770f2a)))) (q (q (q (w 0x1e8c3d387a105b2 0x117c3cc847b0f22 0x1c6400b805091d7 0x105406f80e70e72) (w 0x1c2434f848d128e 0xe142e5847b0e0e 0xd5c3ac83770f2e 0x113c22c847506be)) (q (w 0x11ec475879b066a 0x1e643d387a105b2 0x35c055844680a3 0x1443ce435f84ba) (w 0x22344a34051819e 0x183c24f8a4691d7 0xb2c32e869d0d5e 0x1adc2468411081a))) (q (q (w 0x1c3438486f10d3e 0x1e7c3bb87950e0e 0x183e1c282e308f6 0x176c26e869d1505) (w 0xca41d68001148a 0x19c4341886307ee 0x1a7c35487090d76 0xb8c23d848d0d4e)) (q (w 0x53427f44dd870a 0x1e5c30785ca948f 0xcfc28285630e22 0x11ec11187a30f4e) (w 0x172a388c45f0f32 0x1e5c307879908f6 0x113c22c835706ee 0x158c388879b066a))))) (q (q (q (q (w 0x1e8416c833f0a0a 0x1e8c3d380cf0f32 0x1463ce80510446 0x1ddc3ca88a50f21) (w 0x197416540cf8f3e 0x1c4619a844e8c1f 0x165a452c4970aed 0x29a62bb857d0426)) (q (w 0x2a0e199839706ed 0xb6254ac5cd00a1 0x2a0e02887a11506 0x28bc550c0df0da9) (w 0x2aee3ce8ab30816 0xeb41d2807506bd 0x12341fb83fb0706 0x1bc434f86950d0e))) (q (q (w 0x1c3406f87090dfe 0x172c51787070e16 0x11e43cf87770f2a 0x2aec3cc896105c6) (w 0x11e422f8a830f2e 0xd7e54a87a30f3a 0x13841d683a504b9 0x1a0c261836f07ee)) (q (w 0x1aa438486bb0ce2 0xb8c24686a70d3e 0x113c22c8aba9507 0xb641af879b066a) (w 0xcd44538a1b0f42 0xd7c3cd87a105b2 0x27964f282ca952b 0x15c1e78abb876a)))) (q (q (q (w 0x30c1fb83fb09c2 0x1aec2fd86830986 0x1a7c35486530e12 0x123c17186a70d56) (w 0xddc24189610f2e 0xa9c0748a950f32 0x11d41ab87590f3a 0x28a422780ab08b2)) (q (w 0xcfc2b1879f0f2a 0x1eac19a8521092e 0x1441af879b0b9a 0x1e8c06087a105b2) (w 0x15e2148ab280a3 0x1d621afc6a90d31 0x198c074879314e2 0x194c34f86430922))) (q (q (w 0x172c38387130e12 0x28541bb837d08be 0x33a241c79d087a 0x1e5c17188630642) (w 0x198c3c981f30906 0x764060852502ba 0x190c3ce845f0f4e 0x1b5c33a87130ca6)) (q (w 0x1e8c3cc85cb0e1e 0x33e21e8a150b9a 0xe2c261854714b5 0x28bc248841107de) (w 0x1adc38387090d3e 0x2aac2e5870d0de2 0xc7c52784410156 0x1c2c37f8695019e)))))) (q (q (q (q (q (w 0x17343d3845f0b96 0x1e7c3bb87950f3a 0x1e8c3cc843d142a 0x15ec2bb849700ae) (w 0x1e4a067c0510b1e 0x2ac241c2890506 0x764292845702ba 0x218c54d86748c87)) (q (w 0xc7c19b879705c6 0x11ec2c7857b0c86 0x1e743d380570f32 0x304067879b0b9a) (w 0x137202bc0510f46 0x1e8a067c45f0a6a 0x22ec24644dd913e 0x224424646638d3e))) (q (q (w 0xddc0ae837d04f6 0x3d446546838a4a 0x37234cc7390d2b 0x32604580db0192) (w 0x18a2353caa9091d 0x269434c807b01de 0x1e6423b80c90f22 0x2a02064c79d03b2)) (q (w 0x1ce223bc75901d2 0x11dc0378629953e 0x117c4b080c907d6 0x1eac02882d30f3a) (w 0x1be2bd843d00ae 0x36a064c3390a41 0x1bb42d143eb8102 0x1bf42b086ff09b2)))) (q (q (q (w 0x62c08b85c703aa 0x1a74367853b02fe 0xe1c16587190cba 0x2a0c1be838306fe) (w 0x32406784970f4e 0x1e7c3bb87950f2e 0x117c21e85050f42 0x293c05f85c6819f)) (q (w 0x1a8c34b8701091e 0x3d405d40bf88be 0x1ce404580a301ba 0x9144d2825b1456) (w 0x2fc37886ef0b4e 0x10f42b98521063e 0x32c24640a38afe 0x32e22f86a3017e))) (q (q (w 0x96c11f80810e71 0x1bbc2d38245134a 0x33c05180cb0de2 0xf9c3ce8961154e) (w 0x1bc2bf859307d2 0xf1c16980c10ac6 0x1e8c02b87ab00a2 0x2ac06e406f8f32)) (q (w 0x1c640788a808147 0x102c3ce843914b2 0x33e2f3827c8197 0x1be02b80cb00dd) (w 0x2acc205842f0c51 0x1e7402882d30f42 0xdfc55d406f80de 0x130c1b7806109c2))))) (q (q (q (q (w 0x1adc33a83fb07ee 0x1c3c37886d70d0e 0x32e2e582e30e1a 0x1e7c3ca8643063e) (w 0x10e63cd83c70ac6 0x254c14486830f25 0x1164239852508ae 0x10e43cb88a1066e)) (q (w 0x125c0ec879d12c2 0x14406085770af6 0x1e6c3d180570f56 0x32a21cc79900de) (w 0xf1c2b1879f0f2a 0xc7c02b87ab00a2 0x120a065c06f0f46 0x15f429181d902ba))) (q (q (w 0x1e744b080cb092e 0x114445080ab0f2e 0x30421c83e7089e 0x1bc3cd805700a2) (w 0x2a7415c40cb8f32 0x1c243ac8647016e 0x172c517870708de 0x114439c825b01de)) (q (w 0x2acc20583e3085e 0x15c3d582d30f42 0x1bc3cd80cb0f3a 0xcdc453405180a2) (w 0x11e4037c79b00af 0x14450d89170f3a 0x364055844480a3 0x172c51884448197)))) (q (q (q (w 0x10be171836e87c7 0x168a21cc2e310c5 0x1eac54b896109b2 0x18f414d828088ef) (w 0x2acc23b86ef0de2 0x288c05582890f26 0x15f40ec857f02ba 0xce42bb858f07ca)) (q (w 0x28fa241c79d05a6 0x2fc37886ef05ee 0x1eac2bb857f12c2 0xbcc20140bf88f2) (w 0x120c19b879b017e 0xf941f483e70b1e 0x148418f85771286 0x1e7402880c10942))) (q (q (w 0x1bac17c8476817f 0xb6c43186710e12 0x1e5c3d387a106b2 0xf9c2d58a9687cf) (w 0x29a21f3c5770afe 0xb6419983e70b9a 0xc7c3d0879d017e 0x30402884a10a42)) (q (w 0x2fe12d891e80a3 0x16521f3c24b0579 0x12d426644838972 0x15ce25c88e4899b) (w 0x13f22c7c4b90b2d 0x12d427d44fd896a 0x13fe25a84fe89f7 0x150a281c4b50a05))))))) (q (q (q (q (q (q (w 0x12d42804543896e 0x5b6080816c8a03 0xba2274c4ad09d1 0xb0c19742e98582) (w 0xcb6161832c865f 0x13aa0b7c10102dd 0x12b427644eb895a 0x1636258858c89db)) (q (w 0x79a0f5c10303d5 0x3fc09141e78206 0x14ee257853a8247 0xec21dac2c50769) (w 0xb141d943b1858a 0x5ae080816a8767 0x492093c0ff024d 0xb04172412581fe))) (q (q (w 0x1276082849c85cb 0x127a24dc1050935 0x214543449f820a 0x165623c8a4e8b27) (w 0x23520f4c10303d1 0x11ec5214597919e 0x976161825c8c53 0x2a02321c47d1295)) (q (w 0xb14522465d88f2 0x19d623c8a548ce3 0x2341c4151545 0x177400045db8bb6) (w 0x17562ea80008bbb 0x422000c5d70001 0x180408445d78bfe 0x180630181088bff)))) (q (q (q (w 0x422301c6050211 0x195c16541098c0e 0xb2e32d82ca8c0b 0xd32186c6650619) (w 0x1c4c2e5434d8cde 0xd3637f834c8b97 0x17e2186c6f10619 0x194c2f645f98d52)) (q (w 0x17ce32985f28bdb 0x1ab22fdc6530bf5 0x1bdc30546078dee 0x184637b86108c17) (w 0x17fa2eac6f90ba9 0x1be430245ff8df2 0x194e37486c08c0b 0x1962300c6e90c01))) (q (q (w 0x1b4430646578dd2 0x636880008c1b 0xb2a301c6d10c05 0x1a7433f42cb8da2) (w 0x176e34e85da8cb3 0x17da307c69d0c1d 0x191430b45f78c8a 0x18de32286368c2f)) (q (w 0x12722eec6450bb9 0xb1c24d449d858e 0x127e163849e8937 0x126a24ec4ab0939) (w 0x12ac24f449b8956 0x129e25984a6893f 0x183a266c14d0999 0xdca207c417081e))))) (q (q (q (q (w 0xc9c217464585b6 0x196e296854e885f 0xae2332c0ad1579 0x138c44a466f8532) (w 0x63c0bd467f89c2 0x1a5e148828d0d0f 0x154a34cc8870c8d 0x176c313469d915e)) (q (w 0x169c49483f88c4f 0x1ab619883768d53 0x15f235bc0ab01b1 0x222a35dc57907be) (w 0x1e943d38a410d96 0x1b4615285de8d83 0x36a36bc2f706f5 0xb744c746e98016))) (q (q (w 0x1bbe1d188a48ddb 0x902378c6990579 0x177435846f78272 0x1bf64a787968df3) (w 0x1bfe15e88790b51 0x34a380c3a30af5 0x58c44a47078156 0x1c2e0ec8a0e8e13)) (q (w 0x1e943d3852d1511 0x1c3e0ec88a28e1b 0xcb234ec52d0d39 0x1e4a196c511004e) (w 0xae43ac829b016e 0xe8c22847139476 0xbe420448798156 0x228e16d836e913f)))) (q (q (q (w 0xae2452ca8b0b8d 0x1ec35448a78ca2 0x22be34c82b88d53 0x171c33285670889) (w 0x22ee2b385c68ccb 0xe8c21f88a30805 0x233e0c985429147 0xfe246ac5210a52)) (q (w 0x1d406d48e580f6 0x944354492987f2 0xa9c2f085a68d53 0x1b0a2f0c58108ca) (w 0x183c36749438c1e 0x13a24a5c18b0a76 0x114a4a9c5ff0d7e 0x22c06d498f866e))) (q (q (w 0x285605c8452941f 0x2694518c085047d 0x221c3238713048a 0x14dc29a88948e27) (w 0xe8c18f844e934b 0x249433b83fd06de 0x2352521c9131186 0x2b433248d5866e)) (q (w 0x178c2aa466588ca 0x3a449d4a45857a 0x28ce1938a32949f 0xfdc22083630919) (w 0x230c492894d11fa 0x2ada52ac91314a2 0x51c2744a71870a 0x2a0e44c85a31503)))))) (q (q (q (q (q (w 0x1012543c3ab14a9 0x2ac06a4a898106 0x2a261d18a88952b 0xc7c2204a9b9466) (w 0x14425083a30a42 0x2a8e07782b8953f 0x2a32553c9310b85 0x50c2d24aa98b02)) (q (w 0x258255dc4e70aaa 0x29c42488acb9542 0xeac4944acd870a 0x24a62498aa10f32) (w 0x9542b781ff0571 0x6fc0e181090b06 0x121c451860f11b2 0x24a42058961083e))) (q (q (w 0xe14566845d08b6 0x23f43458677110e 0x1b7c2e586511186 0x1e543bb87ab1226) (w 0x218446c48a38f3e 0x108c3ac873901f6 0x37c248849308c2 0x221c46188fd1146)) (q (w 0x14ea451c7ab070a 0x23662e185c70316 0x12441c380f90e31 0x1b3429d492981be) (w 0x171c1bf894a8a77 0x2a842c084910b86 0x294449887950f3e 0x1eac20d841f12c2)))) (q (q (q (w 0xbbc27884d08d9b 0x1ce454d86cc959b 0x228c20589610846 0x1b363d588c311fa) (w 0x228e2c08a490b8d 0x23f443b89310d9a 0x1eac461891314a2 0xb3406446cd88be)) (q (w 0x2b5e55084909493 0x1e9c1c28ad9911a 0x2b32570c96115bf 0x1941d94acd8942) (w 0xece152810880cb 0x1aba571cacd0181 0x98411f4ae58cb2 0x1654032844095cf))) (q (q (w 0xba6174836e80cb 0x19424f83630985 0xb2c307867d0d5e 0x170c248859b06fe) (w 0x27dc4a6893111fa 0x1e8c4898a511186 0x1e543cf852b15c6 0x1ce454d87a50f52)) (q (w 0x107c209841b0846 0x6c415e4ae38816 0x130c26c85a10ac2 0x1e8c1be8ae986c6) (w 0x253447e8a9f0922 0x230c51a865113ee 0xe8c2e5891314a2 0xbe44664aeb80a2))))) (q (q (q (q (w 0x1abc24f8aea95db 0xee416c833f0c1e 0x1e543cf87a100a2 0x1ce454d87a50f52) (w 0x102c20f841b0846 0x2ba40324aeb95c6 0xdf41bf82cb0cfa 0x27dc4a688fd0922)) (q (w 0x244c52888c30ca2 0x3243d184970b96 0x2b8c57582cd159a 0x1e543cf8a9b0f4a) (w 0x102c3d4843d06c2 0x1ce420d8413083e 0x25845708ad50846 0x2a7a032c6cd0f56))) (q (q (w 0x292621e84a11492 0x19454dcad5145d 0x2b862508a68953f 0x9741fa801d088d) (w 0x23f4246837f1272 0xeb452888c3129a 0x14417d8a55074a 0x1ea43bb87950f3e)) (q (w 0xfd2571ca550746 0xdfc49c8ae9803a 0x111c2468aeb8706 0x2944461894d11fa) (w 0xe9457187a5064e 0x2a7c3cc8a55075a 0x1b343bb87950f3e 0x1284290406580ca)))) (q (q (q (w 0x19622f80648d9b 0x101a52acad50925 0x8a40914a9f8112 0xc3426385a90282) (w 0x1834165838309c2 0x21dc4fb87950f3e 0x80c30783b28247 0x168c2e2814709c2)) (q (w 0x19f41da8581145a 0x1e7c295846b0246 0x24c443b87770f2a 0xfec03083cb14a2) (w 0xb8c489892507ee 0xd141a1836e8283 0xdbc01085dc861b 0x9541d982ba8c1b))) (q (q (w 0xdf424485610362 0x1384307865f0c1a 0x28b42d1814709b2 0x48c33e83b50b02) (w 0xf2c0308141061a 0x21dc33b83f707f6 0x244c4618651124a 0x1e543cf82e30b96)) (q (w 0x1e6403287ab0eee 0x1841da412392c2 0x3520a0c3f707f6 0x183434043b3816a) (w 0xfdc1fd8061076a 0x1e941b4850e80c3 0x21dc1d18a3f0942 0x1ea452886c91226))))))))) (q (q (q (q (q (q (q (q (w 0x13c443e4a3f85b6 0xb740304ae38182 0x21dc5414aef8706 0x37c1d94a839226) (w 0x28fc1fc83b380ea 0xd9c2498a830b76 0x11bc24e81410eb2 0x24e435f86af0cf6)) (q (w 0x15143cf86050c1e 0x2bbc3cd88fd0f46 0x244c49288c30cee 0xd9e23587950eee) (w 0x28fe30286bf1505 0xb7424983b307f5 0x16043ac8a3f0706 0x1e7c1b3846f08d6))) (q (q (w 0x1943cd87ab0f2a 0x48c2a289610f32 0x230c47e8913124a 0x27940a0412388ce) (w 0x14417d82ca86cf 0xfdc0a083a30cfa 0xece3d487950f3e 0x1e8416c83bb00a1)) (q (w 0x168c54085a68cfb 0x2bc630286bf1503 0x14dc2a981850b89 0x126c2b681fd0212) (w 0x168c272860f0d5e 0x1b7c2c08a2d1576 0x2944498891310ee 0x168a55dc88b12be)))) (q (q (q (w 0x21f2579c54f0b76 0x2aec3d483b305b6 0x1ddc3ca879f0a0a 0x2bd63d18913124a) (w 0x5aa57bc2b51459 0xcac0c0810911ce 0x2bdc24e86c10a22 0x2bd43d2852d0aa6)) (q (w 0x24c436487770f3e 0x1e9c445895f14a2 0x183c30984db0d5e 0x136427384e50cae) (w 0x1e7c235846715e6 0x257c48988770f2a 0x230c47e84931116 0x258409187a7070a))) (q (q (w 0x48e03287ab0f32 0x15b42b580670761 0xef456680508657 0x14f419a85208763) (w 0x28fc1c18a5489cb 0x23f43ca879f0b02 0x139e25d85451186 0x10ec17c80870811)) (q (w 0x28e416682d31566 0x139c3d483bd0762 0x48c22c87ab06c2 0x119c23580650f36) (w 0x17140c482ba8763 0x122412a8109054a 0xcba21dc7770f3e 0x1264197c36f0042))))) (q (q (q (q (w 0x19ec21d832b097a 0x195c30789390cd2 0x16042d184e309c2 0x19443ca879f145a) (w 0x244c43b86df0b96 0x230c33b8a511262 0x114221dc46708d6 0x11641de84e7816a)) (q (w 0x28fa473c46f0eb2 0x1e7c1c183850876 0x1604233846b0f2a 0xec421d87a29473) (w 0x239c3d483ed0f56 0xec6032879b0246 0x2aec2968af70aa5 0x124c1d887a7110a))) (q (q (w 0x239c3d485811472 0x1e543cf846b08ce 0x1943cd87ab0eee 0x244c43b812307da) (w 0x222c4af88c311fa 0x10ee048889e8763 0x108c39c8aed0f45 0x1e8451048858816)) (q (w 0xb6c466489f866a 0x12144428499065e 0x1e543cf86570cd2 0x108c39c841f0836) (w 0x19dc195846b0816 0x19ec48988c30dbe 0x1e7c23585811272 0x106c20f83ed0f2a)))) (q (q (q (w 0xd2c1a1850e910b 0x19444281229473 0x2aca442c7ab0762 0x22143d44a3f877a) (w 0x48c1d8840b147e 0x228a091c0650f36 0x230c43b893111fa 0x1eac1d8c91314a2)) (q (w 0x177c36248858246 0x3a4533875894ab 0x11de23b87a29577 0x1b34566c3350cf9) (w 0x2b8e43e8ae309e2 0x11dc16d85890765 0x1e6c3d584a115c6 0x1e9c3d187a90f32))) (q (q (w 0x14cc10185de88ef 0x171c2d181470d8a 0x21dc44c8a830b86 0x2a0e52889311226) (w 0x9642d48145056d 0x143c2de85330212 0x19ec24e814106c6 0x162430789390d5e)) (q (w 0x11dc3d28a830b16 0x1eac3bb87950f3e 0x2214538879900ca 0x21dc49285cb0ca2) (w 0xe0c52886c91226 0x230c47e848d06fe 0xac42e344778246 0x2a0e52889311132)))))) (q (q (q (q (q (w 0xb8c541858906cd 0x1eac3ca879f08ee 0x28bc442879900ca 0xdfc1c18913124a) (w 0x48c46188fd091a 0xd9c0918a9a86cf 0x11de479848e86cf 0x23fc24748858b8e)) (q (w 0x2b84167805091e7 0x102c5594a9b8f42 0x236436d832a95c3 0x1abc367867b0936) (w 0x2332367c60f1272 0x1b3c19f82d905de 0x1e842828ae1076e 0x107c20587950f3e))) (q (q (w 0x1ce43cd841b0826 0x12ec2c085450846 0x1c4c1468a9c8d9f 0x2b841d1856f03b2) (w 0x1b7c2c084230e72 0xba424582931226 0x198433d832b0a0e 0x171c29886051272)) (q (w 0x1b7c49886770b86 0x1e944898a511186 0x1e543cf84bb0d9e 0x106c209841f0f36) (w 0x227a174c7a90b02 0x1e845708a4b05e2 0x148419a84230e72 0x16042e1852b06c2)))) (q (q (q (w 0x14c44f2832a8d9f 0x170c36787a50932 0x244c52886df1262 0x160417487a3094a) (w 0x1e6c3ca879f0f52 0xba620d8413083e 0x48c17483bd15c1 0xd9c032879b12c2)) (q (w 0x2b2c1b340658f56 0x48c46188fd0922 0x19603287a7070a 0x3040c982cd0a85) (w 0x48e25086cd0a52 0xba626b831309a5 0x101a1b3c299149d 0x83c0fb453185f2))) (q (q (w 0xaf2367c291051e 0xa6c2e246db8c8e 0x227e14d862c8e27 0xfda466c2e307ed) (w 0x21f43d148d98746 0x196032879c93cb 0x8f2527c33b08a5 0x2afc06a4a9d83e6)) (q (w 0x23f403a849108de 0x290e17188c31486 0x197a55fc5cd00c9 0x5142754acb88d6) (w 0x15ac2dd854f0aa6 0x290c228849b0746 0x3d405a86070d86 0x1ce43ac89390c1e))))) (q (q (q (q (w 0x1034208846f08d6 0x23f42498491082a 0x222c46186df12be 0x2afc3d383851226) (w 0x1942cc87950f3e 0x290e3d485050f3a 0x2aea06ac07f01a9 0x1e745218abb81be)) (q (w 0x1e9c1c288ea9487 0x11cc16c48eb957e 0xd74467447588ea 0x1ce2467c5210a52) (w 0x1e9c53884151196 0x116447580df157e 0x5b2475c79d1486 0x14c2309c6010c26))) (q (q (w 0x2342034a43811a 0xcd452582f115c3 0x1d6405a845108a6 0x1244249846f0816) (w 0x1e9c1c288c311fa 0x2a841b087a1157e 0x2b8e44684909497 0x2bb655f87a7070a)) (q (w 0x23ac3cc8a4b08b2 0x23ae3ce8abb0f3a 0x292e19786671271 0x10e420882e30686) (w 0x1e6a579c3d1070a 0x250c27548eb91d6 0xc24233846b1287 0x154c2488493028a)))) (q (q (q (w 0x230c4af88fd0a9e 0x22b42a94af59116 0x2bde2968af4915b 0x12ec2e687a7070a) (w 0x1942cc87950f3e 0x16ec2874af98f4a 0x2bf607b80d895f7 0xe8c18f8afb0ad5)) (q (w 0x1d6405a845108a6 0x2afc3d34afb88de 0x23f457d8491070a 0x294446186df0d92) (w 0x2be43d184991226 0x124255fc7a50f36 0x1c0e23782a10e06 0x23ac3ce8abf0f51))) (q (q (w 0x2be62e687a6957f 0x2d45554aff870a 0x153a581c7591603 0x17343d3852d0336) (w 0x2aec55f419b92be 0x7e255fc79d0f36 0x2c161218241041a 0x1e62583c08b0272)) (q (w 0x34264840705c6 0x1e4404582430232 0x222a584c1d903c2 0x2bfc03287a50336) (w 0x2c2455e419b80ca 0x2e405a87930eb2 0x12342058aab0156 0x243447e8aed15fe))))))) (q (q (q (q (q (q (w 0x244c52888c313ee 0x1940cd87a30932 0x129c55f84590f4a 0x1e6c3ce87a911d6) (w 0x21961ed88648337 0x10b6216842905b1 0x1484294854102f1 0x119c206848c8a83)) (q (w 0x10d421982d891d7 0x137c0df85de8867 0x29842a785530cbe 0x1ddc3ca879f14d6) (w 0x29861e0844e886b 0x250a55ec29b0571 0x154c1848943828a 0xa6c15d4abf8a9e))) (q (q (w 0x13e42a787a695db 0x152c2e444f989b2 0x175c308816a95ff 0x244c36f856a82d7) (w 0xd7c49480ca9613 0x1ce444388c30d3e 0x1ea41d58a87082a 0x32e3ce819b08be)) (q (w 0x1e64494c5cd15bd 0x66c22f80650196 0x29c457c40cb8f3a 0x2a1e14d893a8337) (w 0x66a466c3ab1199 0x233256fc06508be 0x128454b48cd92b6 0x7cc0ba828a92b7)))) (q (q (q (w 0x13d456681229617 0x2c360778a86959b 0x229a587c6d90921 0xb242754b118526) (w 0xd4c22742c98b1a 0x21437b4b1386ba 0x2c5607784928def 0x2c521abc35705b1)) (q (w 0x2c561348739082a 0x1e7258bc1f30519 0x66a56fc40b15be 0x102c3ce806511ce) (w 0x66e0658adf0f36 0x226c26184970a41 0x1e8c17183f70d12 0x19f41d183350d9a))) (q (q (w 0x3063cd80510182 0x15da32dc3850cb5 0x1e8c25182e311b2 0x1a2c32d87a709de) (w 0x1e9444388c30da6 0x136418c85af0182 0x2b7c205879d00ca 0x3060cd87990196)) (q (w 0x19dc345846700c1 0xe1417188c314e2 0x158c3bb879500c3 0x1e8c56f840b0f3a) (w 0x1e6406580c112b6 0x7c42bd40c18336 0x30457c45af8b22 0x2bbc4a140c180ca))))) (q (q (q (q (w 0x29c4475855308d6 0xe14296865b00c2 0x19dc44386d30d3e 0x2be4344c8c30d16) (w 0x66c3cc80c10f4a 0x1ddc3ca879f15be 0x19406585630b32 0x2922060c40b0f3a)) (q (w 0x196c2a787a50a56 0x1e9c369835f070a 0x136427788871186 0x117c065806506c2) (w 0x24a4032419b8f3a 0x23663cc879d08be 0x104420683210c1d 0x1abc1d183f70882))) (q (q (w 0x158c282849f0aee 0xeb45754929892e 0x28cc2178595074a 0xd7c33b845f064e) (w 0x16ac49449439186 0xb8c26189430f4a 0x1e8c345835f13ee 0x13640cd88c31226)) (q (w 0x32c3bb87950f3e 0x66e3ce845f00ca 0x2cc22281f50e01 0x1d6413580d90156) (w 0x105406f80e90e72 0xe145388491162a 0x32c2dc85cd0f4e 0x1a7c060879d00ca)))) (q (q (q (w 0x24a6461835f110e 0x269415984df0aa9 0xa8c24888eb0822 0x17343d3838514e2) (w 0x1e543cf8a490f46 0x32c03283610eee 0x230c1af86d30d3e 0x15fc2e1852b0b8e)) (q (w 0x221c37d819b1252 0x2be24a1c79d08be 0x170c4a187a50a5a 0x221c37d89290afe) (w 0x66c3ce845f00ca 0xb8c4f2419b91b2 0x2aec24848d985b6 0x66c3cd879d070a))) (q (q (w 0x19457c88870d3e 0x1e8c57980609253 0x151432d87a5159a 0x158c3bb87950f3e) (w 0x19dc44386d30f3a 0x24a451f87991186 0x32c0cd879b00ca 0x19457c84d90182)) (q (w 0x19a4208865680c3 0x141446c832f0766 0x196e2b187950f3e 0x1a2455f84870869) (w 0xe1432d87a50a5a 0x16643bb87950f3e 0x1bec36986470ac6 0x230c3458677110e)))))) (q (q (q (q (q (w 0x1e643ce846b08ce 0x1e6c0328929147e 0x18406080cb0336 0x127a030c06515f2) (w 0x2dc06c40658caa 0x37c07487590183 0x66e1df85768197 0x10d624f86070bad)) (q (w 0x298232dc2a10cc9 0x199646a88cf05a6 0x1112334c33706ed 0x1a2c1af83f90e0e) (w 0x38c581468981be 0x236617984d08e0f 0x28ba494c02713cd 0xeac344c8c30d12))) (q (q (w 0x27960c981789287 0xdea524c13d1129 0xbcc5704a71863e 0xe8c53884409577) (w 0xdc42904abf8806 0x124434f8909157e 0xdc61be80610f2e 0xdc4350852b154d)) (q (w 0x23921b8c37d0922 0x132c1bd48e5882a 0x2afe1be8976954f 0x2b54443869f0922) (w 0x1e74566c0610f2e 0x2bae5298a3495bf 0x2bbe1d580610f2e 0x2bce2bf82450b71)))) (q (q (q (w 0x111424880ab1555 0x2944443894d0d3e 0x2be41be8aee95f3 0x1e6c56f87990756) (w 0x1e9256fc7a90f3a 0x296c295852d136e 0x1a7c248838f0716 0x1e8c2528887145e)) (q (w 0x1e5c3bb87950f3e 0x2b8a52dc7a700c2 0x296c4a78aef86fa 0x1734030879715aa) (w 0x199619b866494b7 0xa943c980cb121d 0x1c3429688870536 0x1292065c7a70f4a))) (q (q (w 0x32c19b86650dae 0x1e5c2e68adf14b6 0x114a065c79d00c2 0x18437e479388ea) (w 0xdc62c083708dfb 0x102c2118a99080d 0xbcc37e837d156e 0x1eac3ce80610f2e)) (q (w 0xdf456b490f8196 0x2b5457786fc94b7 0x102c1b889768dfb 0x2b5437e84a5145e) (w 0x1e7403087970f36 0xdc606587ab0f52 0x136c2a78ad5161d 0xdf429587a30f4e))))) (q (q (q (q (w 0x129429086690aae 0x1e741b88337121e 0x1843cb80cb0f56 0x1bf6334879a86e3) (w 0x1843cb87a91286 0x228a487cab90f32 0x228e34f86eb0df6 0x1e741b88961121d)) (q (w 0x16042e343718196 0x156c18b8358921f 0x1e8417988d9129e 0x1844b587969287) (w 0x2206440848e9533 0x250c4b08ab91531 0x32c3ce80610f2e 0x28824a1c371094e))) (q (q (w 0x1ce43d083730662 0x2a242b547078e0e 0x102c21187390b02 0xec648986df0762) (w 0x221c1d889611145 0x1e944a187a30932 0x32c3d5879d06e2 0x70c2ef40cb8f52)) (q (w 0x47c2624371837e 0xcdc433411f89c6 0x1441d18aea8763 0x142451c37905d6) (w 0x1c1c1de82eb85d6 0x1e5c06588a30f36 0x12341be848f00c2 0xde2383c79d111a)))) (q (q (q (w 0xe8c028894385da 0xdf403087970d12 0x1c1c3cc86fd091a 0x1e74446848d06fa) (w 0x1bf603087970196 0x1bbe52086ef0881 0x177c36286e70591 0x153c2a98145030a)) (q (w 0x294c37742c98412 0x183c372858c8ddf 0xef4377879a8dcb 0x1b242e1857f0aee) (w 0x230c52886fb06be 0x1e5c4a784a3110e 0x1e9c3d2852d00c2 0x1b941e688c88e0f))) (q (q (w 0x1bec34585c30412 0x1e7c38688871186 0x14b403087970f2a 0x1c1c3cc87a70f4a) (w 0x12341be838b071e 0x158c3ce86fd111a 0x27fa37ec7a70196 0x221c331435186a2)) (q (w 0x1843cb82f30f3a 0x2a6c1d186888cc7 0x15fc37747078f32 0x1b2424685c306fa) (w 0x294434f86fb06be 0x1e9429688871186 0x1843cb87a70e0e 0x1c1e19b81228ddf)))))))) (q (q (q (q (q (q (q (w 0x199c24e832d0d81 0xe3c2c489390c0e 0x1b2424685c30716 0x221c528869f0df6) (w 0x1e6c38387a50a5a 0x1e7c25d86630dde 0x158c03087970f2a 0x32c37e85990f4e)) (q (w 0xac4386432d8f3a 0x12342d4837d1146 0x1974443869f0dd6 0x1e8c26d80610f2e) (w 0x15fc26e46638f4e 0xef402b84a30aee 0x1843cb86630f36 0xcb43ce80cb0dfa))) (q (q (w 0x17240c285508cc7 0x183c09f89a50212 0x125c1c5838f098a 0x27dc2bb848d0b52) (w 0x1a7c36986eb0df6 0xe8c1d2857f0b16 0x1a2426e88871226 0x136c3bb87950f3e)) (q (w 0xeca09fc7a70f46 0xdf41c5837305b6 0x162434f868b091a 0x1e9c26e88871186) (w 0x1843cb879b066e 0x50c2ef43b38ac6 0x197c2a885a9030a 0x1b4c375838b071e)))) (q (q (q (w 0x1c3453e858b0b12 0x1e9429684dd110e 0x198c3cc813f0766 0x1e7c19687a309b6) (w 0x32c3ce87770f2a 0x1b9209fc6fd0f4e 0x170c16482090716 0xcb652d894e8593)) (q (w 0x21f427a8a8f00a1 0x1c1c18f879b05ee 0x1bec16441238246 0x14b438688870da6) (w 0x1e543cf81230f4a 0x12ec3d385630eee 0xcb43cc840d0822 0x1843cb87ab111a))) (q (q (w 0x8241e986e48247 0x100a164c5c90b86 0x2aac24842eb85d6 0xe8c22280ab157e) (w 0x1e6c461835f05d6 0x1843cb879900ae 0x4fc20580cb0f3a 0xcdc51a879a85d7)) (q (w 0xb6c1f78373063e 0x151c357849f0986 0xdf41c582c90c1e 0x104428287950f3e) (w 0xe744a1432d881a 0x1441d18af886e7 0x1c64030879706e6 0xe6433e405181e2))))) (q (q (q (q (w 0x1e6c19b837306ee 0x1244078871900a2 0x244c37d89f7065a 0x1e8c3d38563110e) (w 0x223417580610f2e 0x1e74065813f0246 0x137c0c2860280a3 0x16342a785530dc6)) (q (w 0xb241e982090716 0x1b4c37d8a6b0b86 0x1e9429688870e1a 0x1e7c09187a300a2) (w 0x158c3ce87770f2a 0x14609f87a70196 0x25844a7837d15b1 0x32e03087970b32))) (q (q (w 0x144209888d05d5 0x131a091c79d027e 0x424330813d05ca 0x6142c5860f0c0a) (w 0x153c2a885c30716 0x1c3436986fb13ee 0x1e9429688871226 0x1ddc3ca879f0246)) (q (w 0x18420d8413083e 0x4fc06587a309b6 0x14602887a70f3a 0x26c2065c33310e5) (w 0x17343d54123872e 0x21d4355405180a2 0xb341698436827f 0xbae295856085cb)))) (q (q (q (w 0x1c62196c39b12a1 0x3bc078873914b2 0xcce2cc8961145e 0xcca1b9c39b1285) (w 0x146028879d159a 0x124a199c39f06f1 0x253c1be854f0db2 0x24a21cbc8d909b2)) (q (w 0x1b244af851114d6 0x1264528888b0d82 0x14b403087950f3e 0x124a1cdc7a50f4e) (w 0x117c03743b38826 0x1843cb879d00a2 0x14b41cb87a280df 0x1bc3d284a70736))) (q (q (w 0x11ac23380610f2e 0x1ea43ce805108be 0x2426b406f8f4e 0xe6c3d182f3080e) (w 0x1bc2058057094e 0x117c3cd846b08ce 0x1843cb879d00a2 0xc1c57840578f52)) (q (w 0x1a7c37584930b46 0x28742098af480df 0x14b4443869f0726 0x1e543cf87a70736) (w 0xcb416c43978f4a 0x11443d08057076e 0x1d6405a84530662 0x1843cb845908de)))))) (q (q (q (q (q (w 0x1e74028845f0f36 0x3dc06983f880af 0xe5c46187190d16 0xfe2196c79b016a) (w 0x160403789271372 0x1e7c25d85cd0f56 0x1e6419685450f2a 0xcdc22883a300ae)) (q (w 0x1e6c22c80b508a6 0x1d643d480610f2e 0x117c233846b08de 0x2bea037c79d00a2) (w 0x126452886c9132e 0x2d422983370f4a 0x1e6c22c846f0eb2 0x1e5c3ce805108be))) (q (q (w 0x2bdc3d3432d80c2 0x121420989610b9a 0x1e6419687a300de 0x114c19b87a500ae) (w 0x1e543cf87a9016a 0x1e6c237875908b2 0x1e5c3ce805108be 0x1e6c473805780c2)) (q (w 0x1be3ce805108be 0x1352196c13905cd 0xe6e09c839785ee 0xdf446483a309cd) (w 0x230c34f868b0926 0x1e5c0378799110e 0x1e6c237875900c2 0x14422c879d08be)))) (q (q (q (w 0xc741ce8860886f 0x14b436984f90aa6 0x1e9c1768019110e 0xeec3d285cd05b2) (w 0x114c22883370662 0x2d403087970f42 0x12144b084150e72 0x1bc3cc84370816)) (q (w 0x11bc3cd875900ae 0x14422c879d08be 0x15e1ed83c280a3 0x186268831906b1) (w 0xaf2037c68b0dc1 0x191c24985a90a9a 0x244c44388fd10ee 0xeac1fc431d9186))) (q (q (w 0x3bc52c8738873b 0x144349879d00a2 0xeac1fb40518f3a 0x137603a893c886f) (w 0x221221cc31f0871 0x140a073c46f01ce 0xca273c31902a6 0x2b422244f586aa)) (q (w 0x1986250835889f3 0x5dc0d681370945 0x37404687b28cc7 0x372333c7b708f6) (w 0x199c443467d811a 0xa9c55582bb0c8e 0x1a4e19b86d68d13 0xe1c360c46f0921))))) (q (q (q (q (w 0x193c47e87b11352 0xbd420346d98f6e 0x12543d9840b0dc3 0xe4c23786ef928e) (w 0x1b643db864f11fa 0x11ec49d46fd8e36 0xde417a87b3125a 0x173423786ef06fa)) (q (w 0x1c6c36c86fd0f82 0x193c47e80f90f6e 0x11ec24746d98576 0xde417a87b3125a) (w 0x1edc23786ef06fa 0x295c39d46ef8b9a 0x23f4237848f082a 0xbd43d9847b0c9e))) (q (q (w 0x5ba37ec7b706f2 0x1e42383c5d70c22 0x1c360d881b9035a 0x1c6c07b846f0eb5) (w 0x117c5434719870e 0xd241ea82048eef 0x3140618143030e 0x3bc465873a830f)) (q (w 0x14943df420581be 0x1a9a1a4c52b0a5a 0x11bc49d43d588de 0x5dc3df46a7854e) (w 0x1e6e12d87c48f2f 0x19443e08a3b0b9a 0x123c49d86ab0372 0x1cec3ad82a708de)))) (q (q (q (w 0x4223cfc0f901ee 0x1e860c582590406 0x1eb23d1c1770521 0x11143da80b915da) (w 0x45a3d2c0ab0746 0xa1c2bf81cf0442 0x6bc0d6828902e2 0x27f43d680e70b9e)) (q (w 0xa9c218809f013a 0xec3c880fd15da 0x24243d284050816 0x1244355869f0ca2) (w 0x37c3dd87b708de 0x2763ad804101b6 0xfd426482df1271 0x1642b280310056))) (q (q (w 0x171c2c280c50186 0x1eb43e182a10502 0x1acc49880b9077a 0x1a843da85fb0bca) (w 0x124c33a86ab0d3e 0x1ef420587b708de 0x3409b83a3080e 0x6b40ae811913fa)) (q (w 0x6c40db87910356 0x1de43d7875b013a 0x36c06f80ab0f72 0x1f14211865c8063) (w 0x2760e287c10b9a 0xa0622f890115d9 0x1ed43d6873b013a 0x2d405980f50f6e))))))) (q (q (q (q (w 0xc606d80df0062 0x1e4404ec0090359 0x14a2143c1b1036e 0x1a6447142df8942) (w 0x11bc533875a8f4b 0xa6c3da893b0f4f 0x11ec07784150eee 0x2343d980d10f6e)) (q (w 0x21ba3d5c07f0e76 0x2e43ad891901c2 0x2343d587ad0166 0x1ec23d5c07f0e76) (w 0xde43d8486186f6 0xc7c193886090e7 0xdec1cc833c90c3 0x124243ac3790733))) (q (q (w 0xc02a4205840a 0x117c4468204910b 0x3440d8888506fa 0x8163db84790f6e) (w 0x11ec20a80e3111d 0x23403f87b30e76 0x8143da8a670eb6 0x6c43db888506fa)) (q (w 0x81638d80d10f56 0x9fc3d5c15d0355 0x17343e081b90f22 0x179415c825b0f8a) (w 0x1cec06f80ab0ca2 0x1eb414c81b101f2 0x81406d80f70eb6 0x11bc2e448858e36)))) (q (q (w 0x1edc2e687c10a96 0x3dc3ad87ad0532 0x1c1438d820501b6 0x1bf43d84705910a) (w 0x96c24782b90e32 0xdf438287c50846 0x1edc07c873b0d82 0x1d6c3d6829901be)) (w 0x1c6c10280db01ee 0x1c1605c88850d56 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1805979736741134346),(8,693282995252667918627511648273),(24,4361168721810818976240066433040401),(40,11677712430),(43,133055538471123),(48,74962256293719262833090758),(50,282282369181081207639739269186),(55,3039575),(78,11812593815),(81,1228827),(95,4464634531777024884761),(96,120409073909917),(100,8707921672962785788108),(101,129206509478033),(103,423371354281492506),(105,10738679831),(106,10738679961),(115,35062427860561293230710801),(132,14905419600110310195234),(143,13208413748962376736809),(145,1085492868750647503),(146,1324114368627277863),(147,1324114369164148775),(159,194067560792096),(160,6937420966373282454330931436748870),(168,968387731217784982),(181,2028384577127457100133599765872650),(182,10994736874783114616842),(183,10994736881380184383498),(195,212523165492200682788326650029407069528578917757329434),(202,12685009069),(205,9003105606939157643476),(243,11289668611578937106450),(244,282280554095039643588122443794),(245,11289920815357093109778),(258,819740354466463760),(285,828762947891413043),(302,247615514018881117783834509330),(312,136351858475160),(313,1441182670238515217),(320,29319919523412165397970976),(321,423370803921633306),(323,819738148933607441),(356,63140763971218915807341201539184787522),(357,14794739153262386675778),(367,1094503917571096746),(370,136354006221005),(371,127008761307302),(372,127008761258150),(373,1085495067505197165),(390,12322848430735546228806),(398,36574175444404037701009440),(405,916177787583101432530488442964),(406,127008761307319),(407,6775141880085588885621298107613254),(409,132505044304017),(420,7453304354376912838710),(422,126034501605920164077453324),(424,1026942225639629000),(427,1026942225304133832),(428,74962256293719262832951494),(431,3514715),(435,29319919527920163071852573),(440,15089945614031377539106),(441,16174932169),(459,127558852665510),(460,8634058126127695184017),(461,127558852665527),(462,103367400751576146292432918),(472,129207314800721),(473,106389936675054051826204704),(474,12470512453668838203410),(490,3579091737046895820829),(497,423388948615282714),(499,1441182120549810201),(501,12282232985),(505,284757342491482268171831132183),(506,1751936541212688394),(519,122408203798455938494070850),(534,1121521666105204940),(535,826976288808761382545797021775),(537,1121521666105114777),(538,282282369181081190045405478946),(539,103367400751576146292432966),(540,100952795824878851417890895),(541,127008023134391),(570,1026942225773822109),(571,14056855885013754511392),(577,134706416484532),(589,194620672491619),(590,194621209362531),(591,194621209395299),(593,15705358563),(594,16242229475),(595,16242262243),(614,136355079839911),(615,133056142303399),(622,14698373143),(626,1085496717980950733),(627,1117024664621359281),(628,13282160193960348811304),(629,13282196222757367775272),(630,13282196226605859799080),(634,111611974123661),(636,104575551798932480008347677),(637,1117024664621465800),(638,1117024664621465768),(639,1080992019110232232),(640,1117020816129196200),(641,1117024664621220008),(664,127008090284182),(669,14610325769466728251436),(672,8670987640872774353070),(673,131957301805228),(697,136355885252793),(710,13724918087124272185396),(711,136355885252788),(713,12282306713),(714,1558298803491651610),(715,106393515870362343802937424),(727,1121529911972421813),(741,3539038),(744,13960339607),(745,1666398390298755122),(746,1769950939722170378),(747,14315123789751604543522),(748,2312442300355490579888528234397714),(749,1823994135250616330),(750,1842008533760098314),(751,15089887040847405711394),(752,4464630029828544200733),(753,3023169),(754,3547451),(755,2580574),(758,3547409),(761,3547417),(763,3350811),(764,3514653),(765,3547421),(767,14499591230488700059682),(768,14647165183078376472610),(769,14794739135668052885538),(770,14499591248083033849922),(771,3187043),(772,133606032556210),(773,3186983),(774,8296332500252484433236495423520786),(775,14942313105852063088706),(776,3186987),(777,2150183021712667094620374800023562),(779,3350827),(780,3383599),(781,2548015),(782,3481903),(783,3547439),(785,3186995),(787,1382641371768307722),(788,29319698144468883111936022),(789,1418664672638681126),(790,51681073430560),(793,3547447),(795,3350841),(796,3383611),(797,423371354281426970),(801,29319698112943136233275424),(802,114363102478407),(808,3547457),(809,3252585),(810,13097638698481107927106),(811,14647165200672710262850),(812,3318099),(813,940939013525358918276846411805),(814,53332421574688),(815,15052993570294320398402),(816,614091710584585833374241325254),(817,1022419931562893483),(818,73148867582310617599099087),(819,100065893670966),(820,129207314809039),(822,129206576603341),(823,1441184320109936669),(824,247615514129579597174357114890),(826,29319845736440270149648410),(827,3514703),(829,3187027),(830,1761434),(831,20106703344301110340738612848971055138),(833,29319919505397767626743833),(835,128655545450667),(836,819739798201040925),(837,3514711),(841,129208120205519),(842,1286297),(843,1053945129088696474),(844,2629726),(846,508965588073840688),(851,3579091737046358949917),(852,299616551824215101230518034457),(854,120410483581133),(857,3383655),(859,1310747),(860,31133455732197912253710374),(861,133605831123122),(864,12986944728737794752541),(867,3023211),(868,3416427),(869,3481963),(870,1094504467595583690),(871,1089973926376063130),(872,15089887045795744907298),(874,1761440),(875,15503843530),(876,3691797210804200803334263727718429),(877,226503153811488),(878,1418664122547224598),(879,3449203),(880,118761685901462),(882,2434178864865468816033824912195636),(884,1630368),(886,16617114724944771795730637837180223498),(887,871582633075311279051691524125),(888,51680804995104),(891,127005942538393),(892,1598814153882091530),(894,6511168528397155379800978089050141),(895,4464580488581228134432),(896,134156727500883),(897,32644576221327636767703069),(898,66195403936853400505163792),(899,2150183023526277184971203076702218),(900,145657470096019569166547312004427082432546),(901,134156726853683),(902,819746399230279729),(903,100615380738099),(904,1058466873409683661),(905,208914994790459),(908,55012065080957658506846262),(955,29319919523416563444482080),(969,8412701696994047139994),(971,6899902034918297649206),(973,1116992766971658265),(975,3691797208384393962374271596879904),(976,122105972384090723415695394),(977,1058448728716075162),(978,51681006387248),(979,8080493647384405581878),(981,11812593707),(1071,1094495120471548102),(1072,7305730367151143477302),(1073,12322934001327489499206),(1074,1026940026213769419),(1075,13893189713),(1076,2941249),(1077,2941231),(1078,1117019161626460249),(1079,51680267993117),(1080,1117024659184681049),(1081,936857586358665270),(1082,1053962173465280657),(1083,3449209),(1084,120960976576539),(1085,1441214006923886609),(1086,1094503917638443206),(1087,12654903335411828588576),(1088,13909281932424078098464),(1089,299616551934922587820161171488),(1091,3383390),(1092,36573843362457421347078166),(1093,3473502),(1094,2891870),(1095,436900846807679008),(1096,2892091),(1097,16309330098),(1098,2028448957264014187371642338213922),(1099,544992735825428536),(1100,544999332895195192),(1101,3481959),(1102,1914086473058533414),(1103,51681006321696),(1104,1058466873409683663),(1106,63777983397948),(1107,238048294404128),(1108,1026940026280861894),(1109,113813212455110),(1110,1508768004824498224),(1111,51681073496096),(1112,1026937277300465809),(1113,129205167055014),(1114,129205167120559),(1115,11142297321521979711530),(1116,1094477526137757846),(1117,14020043460559512240179),(1118,1094478076094898346),(1119,1441214006924009504),(1120,8855419025868775497821),(1121,3506270),(1122,1080949679992578107),(1123,13960339527),(1125,1310873),(1126,34760417766588171598618703),(1127,1080993118353596618),(1128,14631485535),(1129,1040440377856114857),(1130,8855495625552529318092),(1131,111225640025567413313937456),(1133,127558852591791),(1134,14429905050),(1135,1396182408629731366),(1136,1094498968695120022),(1137,175925820325936),(1138,103366736668787293322403865),(1140,132502896615594),(1141,12986944728738264948816),(1142,1445688469694529562),(1143,7490080713748104462364),(1144,1044962122311065775),(1145,11843246596168608317472),(1146,14429716633),(1147,118208238665881),(1148,720660613042978870),(1149,1855549573910167608),(1150,3514721),(1151,2892097),(1153,3481935),(1154,3449143),(1155,522468138336845856),(1156,3383643),(1157,2892123),(1158,3416379),(1159,1711434386572542012),(1160,1040449725382910154),(1161,3440734),(1162,14362075215),(1163,117659421892654),(1165,15369715807),(1166,3383607),(1167,4464634531777025081376),(1168,2066283061725987340310),(1169,1445686270402805782),(1170,3449175),(1171,3383639),(1173,1117010367546572857),(1174,1117010367546597430),(1175,2892119),(1176,3416445),(1177,136345884762167),(1178,136351656443961),(1179,963869287847886934),(1180,14315123807345938333762),(1181,29319919527920163138961440),(1182,14698373270),(1183,117660227199034),(1184,14429905056),(1186,127005875372207),(1188,3383631),(1189,2271899778577775247328590166507581),(1190,3416411),(1193,2271889873848535090615370251567138),(1194,1053905541636317280),(1195,116560246309013),(1196,16309330130),(1197,133606435258599),(1198,1080983221473689744),(1199,3481969),(1201,119857237196893),(1202,131957301846188),(1203,131955691233424),(1204,3383659),(1205,15503851727),(1206,14698127510),(1207,11585037195888474431514),(1208,120410080493651),(1209,11745411121),(1210,3383667),(1211,14430109903),(1212,86321998798998),(1213,118208037339289),(1214,136351858475181),(1215,968387730479431816),(1216,8486484158686758821927),(1217,102816753819802),(1218,102816149790893),(1219,14698373280),(1220,2176941007069522403354),(1221,2213875032012842336282),(1222,14631419999),(1223,1058466873409659034),(1224,247607957051759260403119570954),(1225,1693481561117065272),(1226,102816283836477),(1227,3416435),(1228,1697887849535651878),(1229,1914056233065988134),(1230,128655344148651),(1231,136349642858551),(1232,2213875032012305465370),(1233,9150422825756194070571),(1234,2292182186367447838471540521107490),(1235,133054732320863),(1236,113261912252470),(1237,136353267253343),(1238,120960977617083),(1239,131948711075936),(1241,11585073224686030372890),(1242,963853888912826423),(1243,1062978719844098255),(1244,1261591),(1245,13208332681418425950255),(1246,11585073225236054728730),(1247,129207314800838),(1248,14362984543),(1249,129206979223647),(1250,1441218404903419936),(1251,13872496541113814548536),(1252,11745411115),(1253,13356105903),(1254,2176968029766798254106),(1255,129205167063215),(1256,34758794281953104350126106),(1257,13651108582383788974135),(1258,1445686270402904086),(1259,2213861520664204410902),(1260,284758551601674732553099362330),(1261,11745444009),(1262,64683471745957233059831855),(1263,1950091627960090666),(1264,126457662455903),(1265,1117005963661353015),(1266,130304611565739),(1267,2028463814962558657141726528421898),(1268,1058466323049865370),(1269,131953073455153),(1270,131951059410991),(1271,1711429987989159996),(1272,1368218),(1273,1094495120404332698),(1274,1657386792460615728),(1275,3449191),(1276,127008023109834),(1277,118211594215574),(1278,14430126247),(1279,1026942225639637192),(1280,118761685573782),(1281,1080963428250878096),(1282,118211594543254),(1283,1116994424494465176),(1284,13872496542762007986201),(1285,1914089222441615402),(1286,2028404386284037923462673126932490),(1287,1499296),(1288,1094477526070509718),(1289,1094477526070542490),(1290,120960977551547),(1291,8486186851289478258712),(1292,128656685744223),(1293,113261375381550),(1294,106389641527148872540094481),(1295,1094495120471548054),(1296,1026938926232289433),(1297,1094498968963555482),(1298,118211594494102),(1299,995408229403074696),(1300,120410617782426),(1301,1094498968359362743),(1302,544998783139381304),(1303,436900847076180000),(1304,101167352135833),(1305,3948026620722459328591),(1306,53332421525578),(1307,127007620407462),(1308,1630361895557636173),(1309,175925618802717),(1310,120409141239986),(1311,133605361385687),(1312,1630365194696540234),(1313,15503917271),(1314,4169432579003828797472),(1315,8855486620552901755047),(1316,16617053857906804222948496783695994914),(1317,3724368744495445259213762556098501381221564482),(1318,1040449725517127830),(1319,8634067138824441004186),(1320,3407966),(1322,13318999609771288756258),(1323,10268885137),(1324,1253521),(1326,1099011914909311159),(1327,1441216206215749664),(1328,8929215044004330766538),(1329,1499290),(1330,14698373303),(1331,14698152093),(1332,9150679560628882538706),(1333,13577312604388663763017),(1334,12550668445),(1335,12550643857),(1336,13893156939),(1337,14429659281),(1338,14698127505),(1339,508966138500857936),(1340,84672664223889),(1341,13577312604388730871887),(1343,106389051217824415813804064),(1344,931039717331005828323848421448),(1345,4464634535077707710497),(1346,436900846807285789),(1349,3121246),(1350,63778922938460),(1352,1630362),(1353,226507180834876),(1354,10738647067),(1355,15571149026),(1358,1094477526137757862),(1359,972895730301067417),(1360,1761313),(1361,1441205211099496473),(1362,10335993889),(1363,1049465722005741770),(1364,544998784078954588),(1365,1261601),(1366,423369154989801494),(1367,4464535452035131523097),(1368,1228833),(1369,14497276114),(1370,436900847076179993),(1373,127008090284239),(1374,175925820325920),(1376,130306021105866),(1377,13356171447),(1378,13577312604388260962352),(1379,101167352135847),(1380,12349530290),(1381,123314123386407214513717314),(1383,13208413754460270772294),(1384,824256049930616982),(1385,109413689344166),(1389,1044962122311065769),(1390,1121529913046130869),(1392,14497276102),(1393,436900847076114464),(1394,2908499),(1395,824258249557745814),(1396,1751936541212762130),(1398,175925820260384),(1399,941305654743367712),(1401,1121523865060548665),(1406,10537353361),(1407,14020034453360123281457),(1408,14698127393),(1410,1089973376687325334),(1411,133056410632375),(1412,522480785271013458),(1413,8966176069101918019757),(1414,29319919527920163071852569),(1416,238056951447584),(1417,130306826453197),(1419,1094478076094898330)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x281417a844d06f5 0x26a423d87b3110b 0x1c1610287b70e0a 0xbd420383db1151) (w 0x273c3c848a3940a 0x21d41cf87c10372 0x1e4243ac1b106f2 0x21d400681ad0f3e)) (q (w 0x1eec45187b3082a 0x36c07c873b01be 0x1edc3da84790362 0x1f14211879e90eb) (w 0x1c343c887c10b9a 0x3e439d80df035a 0xa242be470d8362 0x1e443e181ab0cc6))) (q (q (w 0x19d43cf85e10746 0x17343e2842304b6 0x3e439d80df0156 0x11943db84790362) (w 0x3dc05d875b0f6a 0x1c1438d820501b6 0x1efc43084468bc3 0x6ac34f81771212)) (q (w 0x6e41c287910d82 0x1ec400685e10f82 0x37c05580bb10ea 0x3dc3ad84650362) (w 0x1c143da84790e1a 0x1c6c10280db0f6e 0x111448586c08bc3 0x1f043d883a3070a)))) (q (q (q (w 0x1ecc2e688a3080a 0x102c21184150f8a 0x3e439d80ab0f76 0x1d6c23280df0f6e) (w 0x1c6c10280db01ee 0x96c15382be8e0b 0x14b43cb834890c3 0xa9c3cf85c90f22)) (q (w 0x21843e285cd0f82 0x24244988447063e 0x1aac34f86a10ca2 0x119405d8705091e) (w 0x3e439d80ab087a 0x1edc2f080f70eb6 0x81406d80df0e36 0x108c2e687c48693))) (q (q (w 0x1c641c283670f82 0x1b041be86fd0f62 0xa6415d864f11fa 0xd243da80b90f5a) (w 0x3dc3ad80f90e76 0x37c38d87b70bc2 0x1eca1a4c20501b6 0x17864d4847b1146)) (q (w 0x1eec10287b70692 0xd263dd85e0840b 0xe1c3e086ef0f61 0x24b22f0c4910726) (w 0x1f043d885cd1146 0x1b063dd8393070e 0x1eec45180310f61 0x14d433846ef840a))))) (q (q (q (q (w 0x172422280c50036 0x242449882a70b2a 0x1aac34f86a10bf6 0x6e3dc87790bc2) (w 0xa043ad80b30f59 0x17343e081c50036 0x1bbc3d9892d0822 0xd2410280ab0d82)) (q (w 0x8040f4401b81a2 0x171c13e81bd0382 0xeb41d5829b161a 0x3d43d6873b0cea) (w 0x81405587b90166 0x1a8449886ab0bca 0x3441a4801b091e 0xfd42f780688403))) (q (q (w 0xeb41d280e70416 0x31401580c30cea 0xa9c24786ab0bf6 0x8043ad80fd0126) (w 0x2ac3bc87af0f66 0x3441a482050082 0xe1c018401b8036 0x1eec00d88a30f62)) (q (w 0x117c0688349040a 0x9fc44885e08037 0x1e440d5815d08de 0xa6436c81b1036e) (w 0x2d43d6875b01fa 0xd2400d87b50172 0x81402080ab01a2 0x1d6c1b387ac8037)))) (q (q (q (w 0x36c1438a670172 0xbc084402b840a 0x25c129825700d6 0x4c2f780470136) (w 0xca412e85db07ea 0xc7c1bd87b1070e 0x19d422383ad074a 0x17cc484802b0f6a)) (q (w 0x123c355869f0bda 0x2ac3dc87790f5e 0x2c102828700ea 0x2343d9841508f6) (w 0x6c06d807f0e76 0x1ed2015c45f0027 0x6c009802b0f4e 0x6e04688a28027))) (q (q (w 0x1cea009c0130f6d 0x37c06d80eb00fe 0x2872009c2050026 0x36406f847b111a) (w 0x1ecc03f873b082a 0xae00980dd011a 0xc9401685390699 0xb2c30183b508c6)) (q (w 0x17bc2f8867b07ea 0xf3c02d858100d6 0xfe42d383030416 0x21dc008809b0132) (w 0x1a8435185f3124e 0x124c31486ab0d3e 0x21ca008c41508f6 0x96c008837d070e)))))) (q (q (q (q (q (w 0xac3e085cd0f8a 0x1ebc02080fd017a 0x37c03a87b90ef2 0x2343d9800b01b2) (w 0x4c06e807f0e76 0x2438686888023 0x4438d80f70eb6 0x2343d9847b01b2)) (q (w 0x463db801301ba 0x7a2009c5e313e9 0xa8c15c402b80c6 0x6d42eb402d84aa) (w 0x23b4576402f8366 0xae2023c29b0063 0x42202dc29504a6 0xa42034c1b3036a))) (q (q (w 0x15aa04bc28f041e 0xf6c2bb40c38b02 0x5dc14740e787ca 0x81625080e68403) (w 0x6ba105c3db077d 0x26740d7420f801a 0x7440d64287835a 0xc0e49388fa8597)) (q (w 0x1102192c34f0679 0xce21a4c48f1216 0x14a419cc52306a6 0xd3e43484c4869b) (w 0x1bfa1b3c7bb022d 0x15e21d2c1b909b6 0x1d1a1d6c1f10b22 0xf3e12589350862)))) (q (q (q (w 0x15521f2c119035d 0x101a2c8c5170d8e 0x1b2c52045e18012 0x6c40ae80468bc7) (w 0x2ac4fe81ad035e 0x36c06f80b90f9e 0x17b64e0898d011a 0x6c40ae82990061)) (q (w 0x17be06f81ad035e 0x17ee06f81b11311 0x278c218824b0e8d 0x26cc31e8905045a) (w 0x7842fd81ab02ba 0x3409984071352 0xef44d385ef0232 0x1d9c04680db0bda))) (q (q (w 0x2ac05c80b50f9e 0x275a2f6c98d1382 0x1eac4d946298496 0x18a2344c1e10bf6) (w 0xa3c148829303b2 0x27042f6867c8d43 0x157c4d785128bdb 0x2c1bd8379063e)) (q (w 0x20bc1188119035a 0x1e8c48e896902ba 0xae40ec86470522 0x1d406f824b0c52) (w 0x2e406e807f0e8e 0x42314c5ed0f9e 0x2e406e86290116 0x6c46846298f9e))))) (q (q (q (q (w 0x18a62f6882b0c52 0x234360c82b1145 0x92c49046c78bda 0x6b400881b10db3) (w 0x7643a389f10116 0x374146807500fe 0xa4c36388d10172 0x18a606f87cf0c52)) (q (w 0x101a363c9230579 0x23446846ef80ae 0x1f3c06d80d90172 0xd5a314c6290dfb) (w 0xc3c22b845307ba 0xa1a1abc37b06ee 0x2c004837b1386 0x9dc2f686ff811a))) (q (q (w 0xfcc36e47058c52 0xfce0f084990d12 0x15f42bb821303e9 0x20241f988330dbb) (w 0x113441784a313fa 0x20b43db837b066e 0x46409b8133001a 0x2ac05a87670bde)) (q (w 0x17b438280dd01b6 0x8fa1f9c62904ee 0xc941bc470584d2 0x2194203432586f6) (w 0x1b042f6470d86f2 0x17121f9c3f311a2 0x248c15c46c18a66 0xfca38cc2990496)))) (q (q (q (w 0x17b431482770dfe 0x17b636a89c087e7 0x78441983bd0af9 0x84c2be462983b2) (w 0x15f23c8c3bd0aee 0x1e461de879103ea 0x278c218824b0e81 0x78431e8905045a)) (q (w 0x101c1de89a70d12 0x17bc08c800d13fa 0x2e43e480ab0bda 0x23406e80b50ec2) (w 0x11f44c6847b0fe6 0x4c576463d87e6 0x6c40d54013838a 0x4cc2f74689857a))) (q (q (w 0x2e405a87c90ec2 0x26341f9847d0156 0x237431e89a90bda 0x11f43f9863d1352) (w 0xa1a31ec3f308f6 0x4d412047978266 0x145c25f85548f3f 0x24744b4895f0462)) (q (w 0x28dc323864d101e 0x204c1d089b510f6 0x57440887230abe 0xcc41be81b1009a) (w 0x6b40d7831f066e 0x1fc333837b06f2 0x298c046800b0012 0x36406e80df00ea))))))) (q (q (q (q (q (q (w 0x199e31e83f308f6 0x7d42be89d91029 0x1ecc0ae817d0222 0x15f440a417d9022) (w 0x6ac2fd81d903c2 0xcdc22684a302fa 0x1ecc1bd880f063e 0x17bc099800d026e)) (q (w 0xfcc23d893f0ec6 0x1bfc06d80b50156 0x221431e86670172 0x18f433380b90dfe) (w 0x17be12586c682fb 0x5f440e801b100d 0xfcc23d84790c7a 0xfce36a88d082fb))) (q (q (w 0x17c0f086f9093d 0x8b4264816702ca 0x247435981a50462 0x48415e86470c32) (w 0x18f607087188bf7 0x199e14c80e50575 0x101a1e7c3cf0f6d 0x1ace17a8a0507b6)) (q (w 0x6dc418839f0e4d 0xc7c2c846c78372 0xdf41cf837b1062 0x25a453885168b23) (w 0x1c9c07582bd0c8e 0x135424b84d90b22 0x5f43ce86c709ae 0x1be44df882e8df3)))) (q (q (q (w 0x199a37cc3f305ee 0x1f3c3b3829911da 0x199e05580b9016a 0x3543a3824b0df1) (w 0x13642c887270cce 0xbdc26b84d5092e 0x4844168693105e 0x1e74363811907e6)) (q (w 0x59c37e40d582fa 0xfcc06a8693105e 0x283c3db8121105a 0x20b44b5817d0f3a) (w 0x1edc0be879d0242 0x18f43a340d5941e 0x20b22c8c07500fe 0x128412482db0bf6))) (q (q (w 0xcdc294810906f6 0x78441785db1066 0x57c0b281df03b6 0x69413e815d02ce) (w 0xaec32386190c72 0x1e743c188290fca 0x164406d45fb82fa 0x2e405a87cf0ece)) (q (w 0x35450787b707e6 0x5942ed40d581b2 0x179415b827f00d2 0x1af40ef81db0ca2) (w 0x164609084c90d72 0x125c314862b04f9 0xf3c4f081210b22 0x102420282db05f2))))) (q (q (q (q (w 0x1e743c188290fca 0xf3e4d489c102fa 0x148206ac0d50bd9 0x27822edc52913ca) (w 0x125c16d82f90b22 0x269c1de87910812 0x164614c89a913a2 0x24fc0b382991341)) (q (w 0x3642f6c0ab0172 0x2044071817d0f32 0x27041f9837b066e 0x26d2314c0d508f6) (w 0x1d8a315c0d508f6 0x1d0c315862914ce 0x11ec1f9807f0016 0x11ec04587b301aa))) (q (q (w 0x36c04680db01aa 0x76412289cc81ab 0x1e721f9c2430482 0x1492314c17d0372) (w 0x246c45145578aae 0x34444280d501a2 0x14ac29240d181aa 0x18442eb462b863e)) (q (w 0x199e05e80fc8c7b 0x6922b7c9970add 0x78411646b98c3e 0x346068867c8df3) (w 0xf9a350c0df0d41 0x1c3452643e78372 0x264237ec2f313f2 0x135237fc2c70956)))) (q (q (q (w 0x11f4415470d85e6 0x3d43b047198ff6 0xf9c15d82990e82 0xf3a3cec1b901be) (w 0x9f40f089a7077a 0xa6415d86470c72 0x1f3c05580d501be 0x263405a87670172)) (q (w 0xbe44f043cf8446 0x286c08c8121001e 0xf3a3d1c17d01a2 0xf3e06880dd0c52) (w 0x17343d3c9e30b21 0x88c1e7883110c3 0x5f450d80d501be 0x1e0c41487e50156))) (q (q (w 0x2d43b380b90f9e 0xf3e068898d01ba 0x96c39380f90e8d 0x1b2435a4865836e) (w 0xdb41b584c90a2e 0x27f41de89a70932 0xfca1b5c98d0232 0x176a1b6c0d501be)) (q (w 0x27f41de84a502fa 0x26343e7836d0272 0x28640b3836a87e7 0x27f44f0844d07e6) (w 0xf3c4d4836d0272 0x286c3e787f70ece 0x2d405c80ab02fa 0xdae068898d01ba)))))) (q (q (q (q (q (w 0x59c14c81b90061 0x286c06a80df1432 0xc623e880102fa 0xa41be80530e41) (w 0x31424a81b10086 0x18742fc88fd034a 0xa844b7863f0c82 0x176c50c816708de)) (q (w 0x11341de840b094a 0x4e400689fd0bc2 0x37c1b68119000a 0x2ac0be8a1b01aa) (w 0x11f43b080b90f92 0x263406e80b506d6 0x37c430402981a2 0x5f450d898d01aa))) (q (q (w 0x1df43ef87f91352 0x10e23e87610f92 0x26ac4f18999138d 0x18fc0dd899a80a7) (w 0x63451389b30e42 0x149c227815d02f2 0x14c2168b13066a 0x26344d384a503c2)) (q (w 0x1f2438c817d1436 0x14e06889e10816 0x132435e86510f39 0x1e8c0298791092e) (w 0xbe400389e10062 0x354204840505b6 0x20043b0817d1436 0xa43e489a90086)))) (q (q (q (w 0x2ac4c680b9016a 0x3441b5847d01ba 0xef425285da80a7 0x2d43b080430062) (w 0xa4029844d0156 0x2e41b5847d0f92 0x5f4068898d01ba 0x37c3d340318976)) (q (w 0x1fe40be8a1b01aa 0x2d43b0877d0fbe 0xdac23e87c90156 0xa44d4898d0172) (w 0x1642021c0d101ba 0x263406a80df0496 0x1d044d4817d1436 0x278429880430862))) (q (q (w 0x1f243b080290062 0x11f43fc87df0efa 0x2ac05c80b506d6 0x234068898d01ba) (w 0xc627f85b88053 0x2bb2021c1990a85 0x5f448b4053836e 0x2c26b40c58052)) (q (w 0x14ac1be855281a3 0x27044e183568333 0x234405c880d0377 0x1fc3a1436b8052) (w 0xa340ec836d8db2 0x37c53287b30d0e 0xf3e05c80dd00ea 0x2e406e807506d9))))) (q (q (q (q (w 0xdb404587b286db 0x37c1e7829103b2 0x3540be80b901ba 0xa4468847b06d6) (w 0xf3e1c989f486db 0x270c292819906ed 0x5740b388110333 0x193431c895f04fe)) (q (w 0x1d8c14c82bb0c8e 0x270406f80ab016a 0x6e41b6893f11a2 0xa406a80c508f6) (w 0xa40dd88d087e7 0x76c29786fe8377 0x145c08d801d00c6 0x69413f827b0a26))) (q (q (w 0x191c30c863912d2 0x298c3d9829b0576 0x270406f8357063e 0x20440b3877f11a2) (w 0x24fc40683f30376 0x31423d81b906da 0x199a1b6c02901aa 0x17d401f80b10082)) (q (w 0x175400080810bd6 0xa436b89c08003 0xfce2a285ce8163 0x14b441789c30161) (w 0x1b92058c36d0052 0x41c124811b0df2 0xc1c30786c309d6 0x154c2a883d7068a)))) (q (q (q (w 0x12ec05885c90b8a 0x247441487e5018a 0x257c32489310c8e 0x37c31482bb0c9a) (w 0x2c61b6829b01aa 0x20bc0dd80ab0bf5 0x23444e081a502ce 0x186441580c50052)) (q (w 0xdb431482bb0c8e 0x41e14d80d501be 0x41c09080b11059 0xfcc2cc836d018a) (w 0x372058c36d0f6e 0x7405580630002 0x10f448a827b04fe 0x1e0c3f2802911a2))) (q (q (w 0xaec32386390162 0x35406f836d0c52 0x66441740018536 0x257c000815d02ce) (w 0x35406f82bb0c9a 0x18a406280291382 0x902000c29b06da 0x8e406e40b18116)) (q (w 0x6940ae8291020f 0xf741e041998232 0x35406f82ba8473 0x2c40cc86190c8e) (w 0x449f88d10172 0x3141b686290052 0xa4c083828c8333 0x24fc05c80b10332)))))))) (q (q (q (q (q (q (q (w 0x41e01488d10002 0x234405c823701b9 0x6ec0bd41998052 0x6641468291031e) (w 0xdb4415817d020e 0x2344000893f0172 0x1a1c14841078052 0x1a843a341998172)) (q (w 0x5f40cc828500fe 0x6ec08387b701aa 0x37403a836d1056 0x2344000893f0172) (w 0x1b643a342378052 0x8dc14681d900fe 0x41c3db80dd00ea 0x18a4000893f0172))) (q (q (w 0x234406a80df06da 0x11ec41840018052 0x600080291026 0x17bc083c1211059) (w 0xde42ad86c709aa 0x35406f80090016 0xa44e08001018a 0x1edc06e874700ea)) (q (w 0x37403f808b08f6 0x270c2ab8376846f 0xa1601489c10002 0x59c2f68865008d) (w 0x2ac06280d501be 0x2d43b380b9127e 0x11a1b6c02911a2 0xa141bb815d0d8e)))) (q (q (q (w 0x24fc1b6882f1386 0x20d411b80ab0172 0x31406a80df08f6 0xa44e085cd11a2) (w 0x6dc39142378002 0xddc0ae839f008e 0x31406f89c3050a 0x2ac4e08001046e)) (q (w 0x234405c893f01aa 0x277402342858052 0xa1440881670bda 0x2e405a893f0ec6) (w 0x31406a80df0156 0x173411b881711a2 0x372142c0010052 0x175a1b6c39f0ba2))) (q (q (w 0x1ecc1fa811b03b6 0x144c53180630a66 0x25a418f81a504f6 0x191c1ab86190c72) (w 0x6dc0298047006e 0xa6c0b3836d0e46 0x1f843bf880d01be 0x66414640379016)) (q (w 0x191c48e822f03b2 0x1d43d9892b057a 0x6dc06f80dd14c6 0x1734062817d06d6) (w 0x4142836d0e46 0x8dc06a89c111a2 0x6ec40840478052 0x354023893f006e))))) (q (q (q (q (w 0x406288d11382 0xa140148237101a 0xa627784d28003 0x9ea01bc08101b9) (w 0x362023c1db053a 0xa2412140538176 0xd4c29440c5835e 0xec39740d58a46)) (q (w 0xe242aa417d9002 0x41e08387b68333 0x123a0ddc2a70ecd 0x14fc291423788de) (w 0x148c021828e850b 0x277c2e5404381aa 0x218a1b6c29b06d7 0x148c18f852b115a))) (q (q (w 0x45a24ac3850a52 0x2e414844ef8fa6 0x4cc04282428a4f 0x15e435d85728a5f) (w 0x155e44085a68a7f 0x9ba2b9c195051d 0x8d60a5820d046a 0x135a137c2f7001d)) (q (w 0x128426945918942 0x17d610a828a8bdb 0xefa2fdc2db09ad 0x5cc143462987ba) (w 0x5c42b9463f835e 0x17d610685f48ae7 0x19061c383931001 0x6b2032c4e100c9)))) (q (q (q (w 0x108c39a46678266 0x108c3a246878eea 0x83412146a1904e 0x10142d885768d6b) (w 0x177c358849c8b63 0x1b66193836e8d7b 0x1bbe4fe800d0ddd 0xcea062c1330189)) (q (w 0x90a19dc4571452 0x2cc33e47198266 0x1e8e22f86748f3b 0x1d923d3c0b9051d) (w 0x19f2430c45f08de 0x21fc1ce48658172 0x1541ad803490d3 0xc84338435b809e))) (q (q (w 0x4a40d648738652 0x21ee09b81ae90eb 0x36a1a6c1770699 0x24459487f8012) (w 0x1c062bf87009103 0x6b2442c86112c5 0x5cc142488d826e 0x22b61c284909123)) (q (w 0x6e4464c4db0aa1 0x23661a08a4891a3 0x111a473c0011569 0x2dc22848ed864e) (w 0x24062968a7691f7 0x21f23bbc0010eed 0x134a48ac3190622 0x46446f491789ee)))))) (q (q (q (q (q (w 0x246e29f823e9233 0x902354c4190d51 0x173402149218b6a 0x188e31185d69247) (w 0x24a6077824b0de1 0x227624c889d1115 0x24fe3e284190e75 0x1d1a4a1c3170a05)) (q (w 0x20d24a3c4130832 0x253e4a38755082a 0x254640484230e85 0x1fca4b0c94f102e) (w 0x1d3a4b1c741082a 0x20ca4b7c82f082a 0x6aa4c4c753082a 0x1bc2b8498d82e6))) (q (q (w 0x6b2037c3ab073a 0x22124c8c153029a 0x19724ccc45908a2 0x1ec24cdc45f1506) (w 0x2a24cec7c1070a 0x12d4523406d80da 0x251e4a389508153 0x1c621cec47f0739)) (q (w 0x120421747198122 0x23ae23d88ea885f 0x29a237fc1050dfd 0x11ec341495192b2) (w 0x1b9625886e48d07 0x1a9a466c4811199 0x12bc4d246a781d2 0xa0623c828092b3)))) (q (q (q (w 0x239233fc4ad0cfd 0x11fc21b48e588f6 0x22b623e88ac886f 0x18b24d2c4811465) (w 0x163c2bc49a78532 0x4cc582458f8d76 0x26ae22c84509353 0x1d824d7c33706ad)) (q (w 0x140a4d8c717070e 0x35a4d9c4d305d2 0x5e429149b58102 0x270e52a84ea9383) (w 0x1fda4e3c1330161 0x150a1c4c7270712 0x45a4e6c52301aa 0xe7440449d19092))) (q (q (w 0x20524ebc8331032 0xc9c28b49d98b02 0x23a60b888e893bb 0x13360d684cd06f1) (w 0x14fa4efc089047d 0xeac2b549e183e6 0x21242c0884493c7 0x45a4fcc11713cb)) (q (w 0x7b408b4a198966 0x28761ef84829437 0x1dd4519c465104d 0x9c0c1816a948f) (w 0xf841ef82209493 0x29362c087c48443 0xde249fc93f0f65 0xef42bb4a53801a))))) (q (q (q (q (w 0x296e05b845294ab 0x2a72534ca1b1591 0x8fa538c1f3158e 0x29de004812d1436) (w 0x2b2a53ec3710cbd 0xc444ff4a838bbe 0x148a188c4050812 0x8f24ffc9cd032e)) (q (w 0xe8c4d54a87826a 0x9040978a1a9357 0x2a2c487412f847e 0x111438085c69513) (w 0x221c1af86fb0e03 0x1ec4444a8f9186 0x8ba444c2510832 0x1d2c08b4a9983c2))) (q (q (w 0x2ade3fd81169537 0x2ae63fe81210f61 0x2062435c86b0989 0x28ba55fc7f7064e) (w 0x43e7873d0846 0x2b3641581169597 0x144a56ac839022d 0x1ae42e54ad7863e)) (q (w 0x1f1409088508d73 0x28a4188845095b3 0xc6442f4311877a 0xc5442f43198626) (w 0xd4451f430f861e 0xef422889f30632 0xc660bb89da862b 0x1c2a1a7c34f056d)))) (q (q (q (w 0x169446f84c50afe 0xd4643b890513ee 0x1c2e4f085ad14b9 0x217e147815d0349) (w 0x372514c1b90575 0xe7c2b04adf80fe 0x148c2ac89fe95d7 0x2bc653b824093ff)) (q (w 0x5b257ac1df0465 0x5b613d827d0046 0x1bc24ebc68b13ad 0x7cc2bd46f1849a) (w 0x92c4ea83e695ef 0x281e0888a0693ab 0x1fca57cc001110d 0x7ec37f4afb86ee))) (q (q (w 0x6d40d980210b1e 0x237c0d2805f03b2 0x1ecc49581210462 0x2b22010c599092e) (w 0xdb43e546ff8a7e 0x1bfc581c1d903e6 0x172c30f86330042 0x143424b85990002)) (q (w 0x2042010c499102a 0x125c29585070a42 0xe1457d4507863e 0x1864369855306fa) (w 0x16b411e8119034a 0x424b8b030af2 0x173440981b91012 0x204230cc507063e))))))) (q (q (q (q (q (q (w 0x125c0ae850d0a52 0x19b446a450d863e 0x48435c466d8fe6 0x428686190f66) (w 0x18662e688130372 0x204c1be83850cd9 0x204c0dc86b88cdb 0x1ecc09085cd0002)) (q (w 0x2c3631988de9607 0x2582587c1d90dea 0x2c3c2d34b1594b2 0x177c0fd858b0b1e) (w 0x28b440a849f0d62 0x1ecc4958121162a 0x205c24b877f1016 0x167c4574b0f8002))) (q (q (w 0x7cc37f48af8b7a 0x127c1a38aa88dff 0x175c08486070c1e 0x172c328802d0922) (w 0x107c20d88c311fa 0x2c6606f83ea9553 0x2c640168a831551 0x1f8420d841f12c2)) (q (w 0x202440b877f1016 0x2a0e00085cb0ca2 0x2ad458ccb190e85 0x2ad64048001145e) (w 0x181c2d18581093d 0x226258dc5d70cfe 0x119c58d82550b16 0x21dc5418ab508d6)))) (q (q (q (w 0x6dc3918b0f1226 0x202c3f081b50366 0x202400088170efe 0x133428e8aea9507) (w 0x13361cf81ab06ee 0x15fc4ec8a5d0f95 0x21dc15c85a50536 0x42e589130ca2)) (q (w 0x2ad613089c68a3b 0x7642bf857913b1 0x18cc43b88df0b4a 0x2bae00085cb1226) (w 0x45c5758ab50f65 0x4ec271813d04b2 0x4ee4488817101a 0x10d62c0858b0869))) (q (q (w 0xa6c448c9cf0f95 0x17240c48434956b 0x6242e24b0f8b8e 0xb415c81090b3e) (w 0x2c3c23584870c1e 0x172c52886511262 0x1f8409d841f0836 0x440b877f1016)) (q (w 0x2a0c3cc8ab51012 0x258424b88110362 0x19445514b1d9026 0x4ec2d487430dea) (w 0x202440b84e304b2 0x183a09dc1b1156a 0x96c5514b1f88ce 0x16a451680649643))))) (q (q (q (q (w 0x127c1c1865480cb 0x171426685810fe6 0x223c0de81890e46 0x19412a82b51636) (w 0x21dc587846b08ce 0x4ec52889131262 0x205c3bf880b0fc2 0x1e6455a88090002)) (q (w 0x125c40881b11506 0x1722032c813163a 0x1abc307846b0a72 0x106c2c08435093e) (w 0xcdc403413b883e 0x4ec24385c6899b 0x3c444f413b8576 0x7440bb87230f96))) (q (q (w 0x271c495453993fe 0x172c32882b7048a 0x125c29c8001156a 0x204c40480011022) (w 0x22f44ec453980ca 0xadc2d2815d0526 0x21dc3d987cb034a 0x2bac3d2861d0ca2)) (q (w 0x444585cb1226 0x125c08e84e304b2 0x14e43cc8065102e 0x3c458a8722823b) (w 0x424307846b1552 0x24c409d82a3054a 0x1f842e58a510ca2 0x194000877f1016)))) (q (q (q (w 0x202420f841b023a 0xa8c368413b902e 0x2c8458c892a8cab 0x202440b82b70576) (w 0x12fc05b885e8da3 0x10d44cd85a3100e 0xa4c14d82a50f96 0x4ec35387630da2)) (q (w 0x244c30e865110ee 0x1e6408e888b0b96 0x205c3bf880b0a72 0x19603288090002) (w 0x4760bb89ff0355 0x232a09dc29b0f96 0x3bc3a1843581be 0x1a9e04282408a73))) (q (q (w 0x1923d2c5bd0b49 0x164c534406587e6 0x217e406852302ea 0x5ba4cdc245138d) (w 0x29744ec416f803e 0x29b43b14a698afe 0x1f2c04088b89507 0x272e4e583789553)) (q (w 0x1eca587c15d0a25 0x57456b4b15845a 0x1b9a56bc1ab06ee 0x2b5c3f94b1986e2) (w 0x37c0748a829637 0x238c3e582bd1507 0x2aa414d86d0963b 0x914495825b0e86)))))) (q (q (q (q (q (w 0x1b464048817163a 0x2aa614d85390571 0x144c57188d915d5 0x107c45785bf0f66) (w 0x16a42d2851d0836 0x20243bf880b0fc2 0x244c43b888b0d96 0x194415c8185005a)) (q (w 0x158228ec0010b96 0x429585c115de 0x2366235867e915f 0x2bbe4478ae30836) (w 0x2bbc1be838715f5 0x71c4578513063e 0x136427186010c42 0x6140d5815d0a3a))) (q (q (w 0x67429c802d0572 0x1b2c3bf880b0fc2 0x172c32881b11116 0x147640988090002) (w 0x29a43d9812115d5 0x448988770b4a 0x2bbe54182b895d7 0xa2c45e81d91629)) (q (w 0x22bc010851302ba 0x12fc57782930566 0x14743cc8aeb09b2 0x202440b8aa90f96) (w 0x6c4319888b0d96 0x42e586510da2 0x126440a83f31026 0x9fa010c49700ca)))) (q (q (q (w 0x14240c4836d0056 0x59c1c881c68057 0x180408486210c1e 0x124c0ec836d0302) (w 0x16242cf846b0af2 0xac2e285c90afe 0x23f42e585e5092e 0x93452889311186)) (q (w 0xad412a82af04b2 0xac53887ca8057 0x1b4401082451256 0x440485cb0ca2) (w 0x1dfc40587e107e6 0x19424c8815102e 0xa3405c83be8043 0x1961be8b1a8057))) (q (q (w 0x19440e3c0010b95 0x5be0b781a48567 0x15542a984bf0a6e 0x188629c8aec8a3b) (w 0x95c12983a912b1 0x217c4038743146a 0x14ac283866d071e 0x1dfc3f085510aaa)) (q (w 0x205424b82451012 0x173440988870da6 0x13321d4c0210002 0x2ac3f984cd8b2a) (w 0x14342948923092a 0x12f425f81a502ba 0x4743cc88131012 0x125624b80210b9a))))) (q (q (q (q (w 0x14ac291815d1605 0xd7c24a85510752 0x1b4c2e588c30c3e 0x1e644098001110e) (w 0x125c01085cd023a 0x5745158b028753 0x14ac51a85230746 0x12543368551100e)) (q (w 0x1b4c30f835f0a3a 0x204c44385cb1186 0x185c08e87990c32 0xea42b1849f0d62) (w 0x173400086210f96 0x20241598b1d092e 0x2b8a1d4c8110042 0x125644386fb15fe))) (q (q (w 0xbfc1b681dd12b1 0x141c291886302ba 0x125c3bf87e10a56 0x444589031012) (w 0x141e01085cd1026 0x153c53584bd1495 0x205433287f30a0e 0x240c4af880b0fc2)) (q (w 0x19b440980011116 0x17344048811100e 0x5b225ec4970042 0x1ac430b837103fa) (w 0x223c25e8563093e 0x11ac23388070cda 0x172c2f2849508be 0x6fc000877f1016)))) (q (q (q (w 0xae408e87cb0386 0x4ec40485390566 0x204c1d481b90f32 0x125c40880210b9a) (w 0x2bb424489ee8753 0x27d437d86470536 0x73449b44bd8da6 0x1972283cad70392)) (q (w 0x117c4f782c90562 0xf1c44a450d8a5a 0xbb43d982d9048e 0x143440386ad14e2) (w 0x1e640d2816106f2 0x12f43e583ad0a0e 0x12fc26f87f30e46 0xdf41c583850726))) (q (q (w 0x27d42a88a6b048a 0x1bec30f86cb163a 0x172c44586470da6 0x203440587e1110e) (w 0x42cc84970efe 0x1734409852d1012 0xea424c88150042 0x119c10386e482c3)) (q (w 0x27bc2e282b908d6 0x119c32f42ed8a5a 0xf4c37243c788d6 0x2b8c5468a2f0716) (w 0xbb41518371078e 0x191c36986fb14d6 0x1632176c52d110e 0xbb225fc2071632))))))))) (q (q (q (q (q (q (q (q (w 0xea424c81610a72 0x16643bf880b0fc2 0x173440988090002 0x5744e640218042) (w 0x1d0a176c17f02c3 0x22c12143a9810a 0x143622f88068a0f 0x2c7a28ec41f14fd)) (q (w 0xacc310461988d6 0x15740d646659012 0x1f2a336c8f1026a 0x1bdc3a146ad8cca) (w 0x177c12482570f66 0x91415d82a3054a 0x2a0c3bf880b163a 0x202435682b30da3))) (q (q (w 0x8424d86b1101e 0x4740dc879890bf 0x107c274411d9026 0x179c0b64a2b8b4a) (w 0xdc429c82b903fa 0x202440981b9037e 0x1dfc40585cd0002 0x24aa2f3c29b0c2e)) (q (w 0x202429c82b9128a 0xa6c0d8880f0f32 0x1ac442f82b30bce 0x1d0a53fc0210936) (w 0x2024554cb2114b2 0x205c53f81b70e46 0x126c358829b0bce 0x29fe159885f0042)))) (q (q (q (w 0x6a415c81351255 0xbc3cc8177156a 0x202440b8a83005a 0x29fc3e5811d0b9a) (w 0x125c3bf880b0566 0x126c3038811101e 0x47642f81b10042 0x6a60108945101d)) (q (w 0x1af62c0858b0d79 0x2022173c13705cd 0x47442fcaf9097a 0x2404184888e94ff) (w 0x81c1b883c7071e 0x14e44f785c50572 0x2be400088090df6 0x14b43bf880b0fc2))) (q (q (w 0x4744098a7f15af 0x29fe3e5829b0566 0x2bb40788a590e45 0x6a449582b895d7) (w 0x181c01787990a72 0x202c2c0858b093a 0x6c440b80210efe 0x914543892a8353)) (q (w 0x168a543c5390572 0x78447c4aef860e 0x1d8c0db872301f6 0x7ec2ef48f988de) (w 0x205424e858f0d62 0x2a1c3cc81b511f2 0x17940ec827f0156 0x14240c485cb06da))))) (q (q (q (q (w 0x1dfc40585c50b8e 0x474010880f092e 0x1d0c57581a90002 0x173440488171642) (w 0xacc3e5829b14fe 0xaea47cc0011516 0x20244098a8315ae 0x4e42694a7f8b9a)) (q (w 0x107c5778492950f 0x1bac37d85c70c32 0x1e6403488870d3e 0x6c40d4892b128a) (w 0x2a0c15d802d0572 0x29fc40b80011012 0x203c3bf880b0fc2 0x23e4159811d0042))) (q (q (w 0xe3c0a389c28353 0x202c58e89f50aa2 0x1242545c52d0efe 0x201a032c8ad00ca) (w 0x19422c845f14b6 0x6ac0ae8513063e 0x2a2c0d881b90f32 0x2a0c296888b0d96)) (q (w 0x2024409869f0da6 0x16642e68af90002 0xa9c3b185cf00cb 0x23e40d482a3054a) (w 0x2a2e08e80210566 0x8440784970cd9 0x49e09381a48cdb 0xa3c54680b70a19)))) (q (q (q (w 0x187c093815d0a12 0x182c33687990b96 0x93412c8a690bae 0x44048b1d1256) (w 0x125c3bf880b1516 0xa9c3b18065102e 0x6a414982a3054a 0x8408e82b311f2)) (q (w 0x84446880e824f 0x22643628a2a8a13 0x221c35e85df0dd6 0x20242848799036a) (w 0xabc54585450002 0x19440b81270362 0xa8c15382a50ec6 0x202c15988f90352))) (q (q (w 0x8608e80210efe 0x19626989911365 0x4760d282ed02dd 0x18b2093c5b50161) (w 0x202429c80010276 0x25a44e485108277 0x4d426c85510da6 0xe144f341a991e2)) (q (w 0x9c22f846b08ce 0x14444f789f514d6 0x25a4498895f1482 0x2bb425e86490c9a) (w 0x5aa176c52d0536 0xa8c15284df004e 0xaec2a88a410a22 0x222c32386d30d96)))))) (q (q (q (q (q (w 0x203c176852d110e 0x4ec408852d0352 0x1f8400088090a72 0x674010877f1016) (w 0x5ae08c8506804f 0x144412482471491 0x1b2c58e82bb1482 0x202c443888b0c8e)) (q (w 0x217c29680210efe 0x202429c813b1022 0x9c3d9819d0002 0x4ee2b68814804f) (w 0x16f411e8a9d03b2 0x2c7415d8119048a 0x18744cb8647034a 0x844458a51110e))) (q (q (w 0x14e4000889f0f96 0x14ac291815d1012 0x107451741a98f32 0x18d430c860f04be) (w 0xa8c15285ff0212 0xaec183838b028e 0x191c2a88553163a 0x1f84445888712be)) (q (w 0x42cc877f1016 0x6a4176c8090a72 0x165440341a98446 0x248c18f80ab016e) (w 0x28c225ec8090a52 0x6a42e7450783b2 0x1f2a0d4c0270a8a 0x191c15d8a830c42)))) (q (q (q (w 0x14264048001110e 0x24dc2de83ad0275 0x2a5c26c84f70aa2 0x4841128175101e) (w 0x25344cb811d097a 0x842e58a510c3e 0x2be436980010f66 0x15143cc88110f96)) (q (w 0x2c7412485d70c22 0x1dfc4058af90c8e 0xa9415188090f66 0x142415387630536) (w 0x4ee05b898e823b 0x12f62d285bd0aa1 0x20440d4811d0b9d 0x173a013c0270a8a))) (q (q (w 0x9c296854505da 0xf4c517411d8446 0x42430c860f151a 0x91c152838b071e) (w 0x2c7453f89f50492 0x1f2c32386d31506 0x217c57c80011012 0x14b43bf880b0fc2)) (q (w 0x9c2a285cf0353 0xb62013c11d0f66 0x4ec3b1411d8776 0x116422f846f100e) (w 0xe1433487f28277 0x188c0f3450986fa 0x1fcc17f832e83cf 0x117c235813b078e))))) (q (q (q (q (w 0x202c3f084930922 0x1332286c66b1022 0xc7c28f828f0156 0x18461228a70899b) (w 0xf24584461d857a 0x197c1e38585145e 0x240c286838b071e 0x20244458a830da2)) (q (w 0x8440587e10002 0x191c01384a1102a 0x19943e58af90d3e 0x170424845859022) (w 0x191426146218aa6 0x226c4a68547099a 0x1f844458a510592 0xe2c1be80211016))) (q (q (w 0xe143f9813b071e 0xe143f9813b091e 0x2a0c15d82930c42 0x13362cc80011012) (w 0x24ac12d83a91171 0x133440b82b7048a 0x1a7c37d84a50ac6 0x1b4c40780270c8e)) (q (w 0xac425e43a995f2 0x205c26d86eb0752 0x1bec2528563099a 0x2be4323869f0da6) (w 0x24aa1d4c80f004e 0x13341d482bd0c3a 0x161440784a50ac6 0x191c01386650f96)))) (q (q (q (w 0x2be437d86d30d3e 0x6a417640279022 0x9e01383f30a5a 0x32c450811d1029) (w 0xcbc2dd87f30656 0x223c18482ff0a9e 0x19ac340850905f6 0x119c2f388070cbe)) (q (w 0x265c22c845f08d6 0x12544af89030ca2 0xa6c44585cb14a2 0x84406880b0fc2) (w 0x14e400081c50e46 0x224440880271012 0x9c0dc87990362 0x292208ec3f31022))) (q (q (w 0x290428882a30536 0x222c32386cb15ae 0x202c000852d15f2 0x70c0dc80210efe) (w 0x2b8a013c11d004e 0x1b2c288411d88c2 0xbb622f84908353 0x1482195c5dd078d)) (q (w 0xcbe19b88d51582 0x79a1d4c001113d 0x15b412c82a500ce 0x265c58e82bb005a) (w 0x221c52886f10c8e 0x843bf880b1612 0x184458e41e78002 0x221c37886470f66))))))) (q (q (q (q (q (q (w 0x2a0c2e688170002 0x9c40988090d5a 0x2a0c13b81e687e7 0x276440a88090d5a) (w 0x204c2e6881707e6 0xdf417541e7804e 0x16842ce888f0b8a 0x6b408c84c509b2)) (q (w 0xae44958945101e 0x222c32386fb1136 0x205c0008021110e 0xa6c0f381b10b9a) (w 0x204c40485390f96 0xacc55442eb804e 0xa6c2e688171012 0x1e640db87230f96))) (q (q (w 0x9c40981e705d6 0x914538892a85d7 0x444386470572 0x20241758a830b9a) (w 0x1521f9c0271026 0xde44b0800701f6 0x1734000813b145e 0xa9c3b188091506)) (q (w 0x1e640db872305d6 0x79c1f981b1156a 0x28ba02ac0271026 0xdfc30c860f0836) (w 0xdf402a87f30a3a 0x222c34f89030a1a 0x205c00087e1110e 0x20241758a830b9a)))) (q (q (q (w 0x1e640da85df00d2 0x79c0d88811156a 0xa8c3bf82a51016 0x156013881307e6) (w 0x1bac2de8993115d 0x8b209dc001110e 0x1e643d981d9033e 0x5740d588bd0516)) (q (w 0x18cc365813b0a22 0xabc02a85cb1116 0x401083f30526 0x79c0d885cd102e) (w 0x204c40482eb1506 0x23ec3b14055804e 0x117c23783a3100e 0x845848a8908b2))) (q (q (w 0x276440482eb0002 0x15440a85cd102e 0x422010c0271026 0x2a3430c85a5028a) (w 0x221c09d841f0dd6 0xa8c15282af1132 0x2a0c02a89d90042 0x1f840f381b105d6)) (q (w 0x2024000877f1016 0x9c40985cd102e 0x9e0458a108043 0x128402ac12b122d) (w 0xbae300853a83cf 0xfce29681a91115 0x6bc24ac00d0649 0x6660e28198897b))))) (q (q (q (q (w 0x13362be86bb077d 0x14262e4850b088d 0x142e498894d0e01 0xbb2286c12b0359) (w 0xe2c53e42ed8726 0x13e623084f88a73 0x299a29dc60b0bad 0xc04276454781ea)) (q (w 0x1312276c4c50992 0x59c1b54585893e 0x167632382b686d7 0x10922d0c15f0349) (w 0x1492212c6050d22 0x15c22ddc18d032e 0x55c56d45bd8932 0x294436485168b97))) (q (q (w 0x6e444f45e78932 0x182e2c087728c0b 0x7aa308c24d0eb5 0x117c413461d8c4e) (w 0x188e2df85a68c43 0x191c313c6eb0572 0x104c1c388048c6b 0x2612322c48f0922)) (q (w 0x63c156464d8392 0x1722156c28d0522 0x91c034860f068e 0x40c031861c8ccb) (w 0x18760e082bc80c7 0x117c2e3466b8492 0x1a0615387608cdb 0x1952348c2e31375)))) (q (q (q (w 0x135c3b646ad8492 0x1b4620987328d7b 0xeca322c645091e 0x191423787751362) (w 0x1c841c2872e8767 0xe1c39546418c82 0x1c0627b84d48c8b 0x117c391c3870fe9)) (q (w 0x22923bfc48f0926 0x1e6c39d479988be 0xe1c392479b933e 0x201e0dc862c8f67) (w 0x45a098c13105d1 0x1c6a0e9c1d303aa 0x6dc0eac733049a 0x2b12404c2bb0572))) (q (q (w 0x117c39248178372 0x2246153877090bf 0x227e45688ff117d 0x11b623684690cbd) (w 0x33a450c15d0509 0x12b42d148a583b2 0xd1c4a548af8962 0x111a2e1c5c30b8e)) (q (w 0x2944571894d0682 0x4e413748b988ba 0x2242137c017010a 0x148a47cc2b9117e) (w 0x19541e3491782ea 0x195c33c83949247 0x195e4d18856872b 0x1bc233cc3070dc9)))))) (q (q (q (q (q (w 0x784067492b8372 0x3a407887169297 0x93420985a8931f 0x268e1d58a349327) (w 0x29e24ecc2e30991 0x18443ba49e78156 0xd9c12689d08c23 0x7841d5857086cf)) (q (w 0x28c607489a69457 0x206c3c087e31129 0x20fc3f688949493 0x117c41048958f16) (w 0x6360c6811694d3 0x29e63ee816710ad 0x29fe3ec816710a5 0x270222ac31f08a9))) (q (q (w 0x3bc3a84a83896e 0x2a76171884c9517 0x2aa63a084231009 0x1f7255ac81d022d) (w 0x108c38a4ac18846 0x124455483870e66 0x2b0439e4aa9891e 0x2b1623787749583)) (q (w 0x1dc256bc46f0ec1 0x117c5544adb88de 0x2bee20a874c95d7 0x38e3a880e30ee1) (w 0x25424fdc9fb0481 0xe1444740e781ce 0x217c350877e95ff 0x2c12350caa915d6)))) (q (q (q (w 0x12d4268477f801a 0x2c2c25189e095d7 0x2c0e19b85da93c3 0x45a58ac52d1519) (w 0x233c5304b198ed6 0x26c258dc2d3066a 0x10544094b1d88de 0xe4c3b84b1f8ea2)) (q (w 0x10543e54b238e2e 0x10543b14b258e7a 0x4e40584b278e6a 0x1ccc01d88049653) (w 0xc5625a83149657 0x13e236cc4810db1 0x11f428e44f988f2 0xbb623c82ec88fb))) (q (q (w 0xbaa28ec4ad1385 0x40c50642eb895e 0x21a623c88689387 0x15da1d9c47b0765) (w 0x1204476447b8942 0x1be23f806e8903 0xf5223cc4790f31 0x139458d43d581d2)) (q (w 0xf741698a4e88ff 0x1bba1eec33b0782 0x45a377c08f0172 0xec40041938326) (w 0x23b6296882e8f33 0x2a22506c2db137d 0x293e41a8833110a 0xfec1ce82e3103d))))) (q (q (q (q (w 0x204420c874e9637 0x1f2c20987ce9023 0x2cb634387668f97 0x24dc4e884131599) (w 0x204c2098830965f 0x1f2c3ee4b3190b6 0x2cd62c1867e9667 0xe9259bc171022d)) (q (w 0x6e40d24b3984b6 0x2cee077873c834b 0x11de22f84770cd9 0x102c20984050041) (w 0xf240fe8a7c8cdb 0x28bc45c80cf071e 0x2b408e84f90572 0x191c14c84611462))) (q (q (w 0x476461835f110e 0x26d21e4c8c7086d 0x1a64139488781ea 0x167e2cf84788d33) (w 0x18722dec3ab0b79 0xe1c38e461d84b2 0x48e0918378918f 0x1c920f4c18103d1)) (q (w 0x3dc4a047238e46 0x29f61be85609283 0x2cf607880ef0e29 0x26fc2ed82f70949) (w 0x7cc4694b3f866e 0x6bc0a78b369683 0x2e446e4b43835a 0x2d1e153875c968b)))) (q (q (q (w 0x228a5a4c293056d 0xf0c5024b4b8122 0x44c54146b38d66 0xd4c5304a838966) (w 0x2bac030435385a6 0x29860dc855080c3 0x2aca575c1c50e39 0x3c43924b4d8772)) (q (w 0x2d46078872c969f 0x1c725a9c0ef0e9d 0x2d5659d80f114b2 0x2a3a575c0f715d5) (w 0x23d2452c001114a 0x2d4441748f581ea 0x1d1c075872696a3 0x96c55e4b3d967a))) (q (q (w 0xa8405688a496af 0x454259858e914b 0x277e13489de96b3 0x20c2571c00115c5) (w 0x3dc35b48ed91da 0x1fd41c2882296b7 0x2d7e1788a2096bb 0x1d825a9cb53105d)) (q (w 0x1d925b0c7f509f2 0x17841744b6381d2 0x2d96473874085d3 0x2a2a5b3c79b0579) (w 0x48438d4b69870a 0x7c459b4b6b8e56 0x2db6539871c966f 0x2cde1478b370519)))))))) (q (q (q (q (q (q (q (w 0x25ea5aacb550f9d 0xbe446d4b6f8166 0x4ae095870091b7 0x1c0617c813709ad) (w 0x1d0407788f307cd 0x43fb88010f62 0xd46126835091e7 0x1f02435c49710d5)) (q (w 0x1d2a5b8c84d0242 0x3a441848f791ee 0x41f14b738ee2 0x2dd60a58b4287c7) (w 0xfda2abc0010aad 0x424943f78002 0x123e000848e8927 0x1112223c001088d))) (q (q (w 0x422144458002 0x110600084408887 0x1232248c0010921 0x41fd448d8002) (w 0xff600083fc87f7 0x11221fcc00107f1 0x41b744498002 0x21be000886e86df)) (q (w 0x24ea517c001145d 0x4516493b8002 0x2ab60008aac945b 0x2262557c001155d) (w 0x448948998002 0x29460008a509227 0x222a461c0011185 0x4354488b8002)))) (q (q (q (w 0x1836000860c8d53 0x502141c0010505 0x432d41418002 0xc36000830c8cb7) (w 0x292a381c0010e05 0x40284a4b8002 0x223e000888e80a3 0x24021b6c00106d9)) (q (w 0x444e49018002 0x2c260008b08913b 0x24a2441c0011105 0x44d349298002) (w 0x2a360008a8c934f 0x33a544c0011511 0x454740cf8002 0x1bc600086f0951f))) (q (q (w 0x14221f9c00107e5 0x41b545098002 0x1a76000869c86d7 0x18b2302c0010c09) (w 0x4285462d8002 0x179e00085e68a17 0xf5235cc0010d71 0x445c43d58002)) (q (w 0x18ee000863a9173 0x28c2554c0011551 0x44954a318002 0x201e00088069257) (w 0x2c524a5c0011295 0x45274b158002 0x2c6e0008b1a949f 0x1a8211bc001046d))))) (q (q (q (q (w 0x444b46a18002 0x2a160008a84912f 0x11da34cc0010d31 0x457f44778002) (w 0xc76000831c95ff 0xd2208ec0010239 0xd7c46140018002 0xe0401c86708693)) (q (w 0x6ac0284039885e 0x10be34583fa8703 0x1425bbcac306f1 0xcc44884b79835a) (w 0x2dee2e688589223 0x1f6a588cb110d55 0x108432f4b7d939e 0x23fc2494b7f883a))) (q (q (w 0x6c44a2805091ff 0x154a5c0c2bb1452 0x1a7c36984910696 0x2443704b838716) (w 0xdfc22e84908dc3 0x10141098a1c970b 0x2172109c5b9047e 0x3dc06b4a1d8b9a)) (q (w 0x51c28e4b878166 0xc4c05482408a3b 0x10c413484070426 0x3c452c87308153) (w 0x1232109c0ef0ea6 0xc4e20988c311fa 0x16725c4c93114a1 0x84c419459d95f2)))) (q (q (q (w 0x23fe1c288fe8427 0x28a25c5c1670505 0x242c2234b8d854e 0xae409e8654971f) (w 0x117c2204b91857a 0x2e5609a84d69727 0x23453886ef0481 0x2e5e1d583e28ddf)) (q (w 0x11225ccc03b00a1 0x9ac08b4b9b8756 0x7843ec426d84da 0x2e7e12587b6973b) (w 0x2e863aa807b0f89 0x111236dcaf90db5 0xeac1fe44458756 0x1f3c33787669747))) (q (q (w 0x2e9e0758698974b 0x29125d4c6df1225 0x5dc3444bab8372 0x2eb64af888a8d13) (w 0x222c36d895f11ad 0x229623288a491af 0x29425d7c4650a15 0x229c0e3456f8ade)) (q (w 0x2ec63448050914f 0x282c4454bb384e6 0x2ed622f848e9417 0x2a4a5dbc6cb1115) (w 0x273a549c52d15f2 0xe4c2484bb9832e 0x2ef602f85d89777 0x124a2ecc1ff0bb1)))))) (q (q (q (q (q (w 0x7141e74bbf870a 0x254e0a28952879f 0x230a48cc1d91231 0xc9c5054bc18cee) (w 0x2f0e22f8ae29417 0x1efc1d583270891 0x17225e2c7b50f62 0x104432f4bc79712)) (q (w 0x10542494bc9881a 0x2f362378ae29797 0x230a4d3c0e5134d 0x2f3e171842f885e) (w 0x2a325e3c29b178d 0x19c41fb4bd18b02 0x2f5634588c297a7 0x2edc28b4bd787ee))) (q (q (w 0x2f6612687dc976f 0xa0a1a5c34b05d5 0x143c3f5428383c2 0x16325edc2c3058e) (w 0xa6c5e385c507ae 0x124a5eecaf90df6 0x64052492f925e 0x2f8633487c897bf)) (q (w 0x2de25f1c4911031 0x45a5f2c1b10372 0xe1434e41cb8396 0x25564aa882c97cf) (w 0xfe238ac4150e29 0x244c4928a2f1356 0x2fae0dc89f497d3 0xd25d1c2e31745)))) (q (q (q (w 0x2c7c418403586aa 0x224644882ba86ab 0x20c25f6c45f0fe9 0x27ba1c4c6410712) (w 0xa9c38b49ef9712 0x2fbe0bb85229713 0x258a434c8691045 0x14725f8c355070a)) (q (w 0x260c08b4bf3860e 0x4d431f4bf58296 0x2fe61be888e97ef 0x3725fdc07b07f5) (w 0x22ac1bd40c5818a 0x1d8415589e09157 0x90c1ea8a190272 0x1bfc042824504c2))) (q (q (w 0x2ff60f9859314e2 0x1fdc40287f30826 0x4b40134bff8b9a 0xe8c3d187f49803) (w 0x260c57b80ab016e 0x29c460082750432 0x3bc12d83d50ec2 0x1fcc2098bff0e82)) (q (w 0x1e8e2e688050fee 0x1fd45fe845f16c9 0x27f42f083bd0816 0x7cc0488243001a) (w 0x1e8e3d187f70b9a 0x45a076c0ed111d 0x7cc5ac82151802 0x1fce5388093140e))))) (q (q (q (q (w 0x124c20586e112c1 0x1ccc5d9864f11fa 0x147c1bb837d073e 0x1bfc04987f3117a) (w 0x2a3a049ca71048a 0xa4452388270156 0x5d415589bf0526 0x90c08b800d13c2)) (q (w 0x1d542c9808504c2 0x7cc5ac84a30126 0x25aa049c6ff14e2 0x4e417b84d50ab6) (w 0x1fce06f8a0e84c3 0x2c50840938126 0x2c4445e4a07801a 0xdf428f8a478926))) (q (q (w 0x2444b0837906f6 0x281c5388245010a 0x147c2098a469623 0x228c1bd837d0042) (w 0x1fcc588824314a6 0x9140f98b590126 0x1bfc13084a314e2 0x2d22049ca070b9a)) (q (w 0x147c57c88bd0c8e 0x294c028837b0d8e 0x128c53882450266 0x1a643934a47940e) (w 0x24c52380269623 0x17343d186ff04c2 0x986251870a8127 0x110c5f147a394e2)))) (q (q (q (w 0x191c327890911fa 0x2bdc06f88f90746 0x173c44285ad01b6 0x17d40558a190556) (w 0x91428f88bd0522 0x4cc028812d14e2 0x7cc12189bf063e 0x1e8c1be870b140e)) (q (w 0x90c09c8a5306f6 0x281c53881f30116 0x297443581a48523 0x8662fa821902ba) (w 0x1c2c1498497069d 0x136c10c8ab713c2 0x6e43fe8245100a 0x2c2c15587608433))) (q (q (w 0x2adc2f0896307aa 0x98c2db82690fee 0x29c41228a070432 0x14409681191002) (w 0xa4401381390266 0x9c09c82610126 0x226c445402794e2 0x86646084908127)) (q (w 0x63c5fa8a190c11 0x8540a581f31426 0x7cc11f8243162e 0x9a42198bde831f) (w 0x9860e7850c842b 0x124a148c413091d 0x99c05842ab8826 0x12dc0c94267825a))))))) (q (q (q (q (w 0xa160ba82848327 0x2d7a1a7c35d06a5 0x2ee45f74353859a 0x110e080861286bb) (w 0x2e42286c4ad12a5 0x3a408e45ad81fe 0x17d61578664823b 0x852168c2d106a5)) (q (w 0x16642e74215810a 0x2a604480a886a7 0x25e2304c431147d 0x2bf427a4613816a) (w 0x199603a83f889eb 0x1ca385c4130aad 0x6cc28640c7818e 0x1ff612885568f47))) (q (q (w 0x1d9a14fc29f0d81 0x14b438146c1815a 0x22943b34703870a 0x2c9a435c7cf1032) (w 0x28ba45ec88f179a 0x1d124a9c88f163a 0x124c248841508be 0x278659d87ce92f3)) (q (w 0x284e39e825b0fb9 0x291e38e82810e49 0x282a0a4c14915a1 0x20643fb882f11da) (w 0x2ade0e288d69417 0x216a568cbd90f59 0x216a57bc7c1049a 0x2e3c2484b1795fe)))) (q (q (q (w 0x2cee47e88c2963b 0x291a5a4c24d1579 0x2772320c7270c82 0x71431649dd82ce) (w 0x2d1e14d8b46948f 0x72a5acc67f0a19 0xb8c1fb41cb839e 0x2d7e07b8a0e839f)) (q (w 0x4241b882570579 0x1096212860f0cbe 0x8e6229823908ad 0x64e29081930a51) (w 0xefa22bc00d1165 0x2a744004b6592ce 0x123c5b4848c953b 0x1ef403d874c96d3))) (w 0x1c9a5c7c1cf07f2 0x3964c7876701ca 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,29319845736440270149992480),(8,1490998),(9,4169446089802912104465),(13,15302582479),(16,1753174),(19,133603213631566),(20,1121528813870399654),(21,7896161342679785365682),(22,175929981050912),(23,14315123789751940145186),(24,616567892894588971334980010152),(26,111611974221965),(27,12282183833),(28,454635022720153215127120197213664087130129),(33,8855495625550381531290),(35,1414162722278776874),(40,1425454),(41,119859250987164),(42,1121523315976298665),(43,133055538471123),(45,1441184319908610073),(48,9150666051479267909830),(49,34456821090472030252523530),(50,9150666051479267565734),(52,14905419600110645796898),(54,65288783476248604570755208),(55,34760233285634986286137366),(73,359),(75,102816485294234),(78,11812593815),(81,1228827),(84,75264561576132710384459929),(88,12349530278),(95,4464634531777024884761),(96,120409073909917),(97,1666398390298886226),(98,102816619552918),(99,954862087854842005),(100,8707921672962785788108),(101,129206509478033),(103,32989308665882),(104,127008760971415),(105,10738679831),(106,129207784546474),(113,8855139800492855271457),(114,10470162465),(115,1117026313419038930),(118,436897547735474193),(131,1035927976296177703),(132,14905419600110310195234),(142,279804675603064522010156875805),(143,13208413748962376736809),(145,1085492868750631110),(146,1324114368627277863),(147,136904835522726),(149,1121523314097250473),(151,69823878640316744065187990),(152,127008761258153),(157,596740296136219347712567869472),(159,194067560792096),(160,846853145309220565352855535686),(164,100617193595030),(168,968387731217784982),(176,1080993118353195051),(181,12282380327),(182,777516413555760094553181634604),(183,747805852612901954708832616486),(190,1080977169931173935),(195,212523165492200682788326650029407069528578917757329434),(198,1026919682966642856),(199,1094477526070411414),(201,1058470170803470504),(202,12685009069),(204,1657386792259280913),(205,9003105606939157643476),(210,1360149213027319846),(212,1914089222441812010),(221,10469769277),(227,432),(229,1085492866602901679),(231,12618036865563303231567),(233,1085492866602901649),(234,1116992772810154000),(243,9187573052624927580329),(244,2312442299146564760276648040136722),(245,11289920815357093109778),(256,1058449279075868826),(258,1094503917571219669),(261,119861331804371),(263,13356097706),(265,16241279009),(266,75264044905153114865344660),(268,871582331249567630537861496864),(272,7859263338288086687922),(282,136351858450599),(283,1585320401054203933),(284,1089991520709853338),(285,828762947891413043),(302,247615514018881117783834509330),(304,132506654728361),(307,16711606441),(310,1121521663957368985),(311,1040445325658235025),(312,136351858475160),(313,1441182670238515217),(320,3579078221850168655904),(321,517946396431958042),(322,1085496717980688557),(323,128655344132262),(328,12987052816778924843040),(335,1711431637256331309),(341,12987052816778589241376),(342,842272098311438490),(345,321),(356,63140763971218915807341201539184787522),(357,132502896558225),(360,14430052505),(367,1094503917571096746),(370,136354006221005),(371,127008761307311),(372,8523413694331284431046),(373,277331515939561726010775109666),(374,12987016787981838319633),(385,1544801199621603384),(390,1504253408134668358),(391,1094495120404390089),(392,8966144560948835467414),(393,544988887400505424),(394,1094502817254269082),(396,129205167055017),(398,4464621025927824343072),(402,128657491878086),(405,247617327739620402906624311306),(406,127008761307319),(407,1080993118353580239),(409,132505044304017),(412,8670987648019868508330),(413,1053962723422486682),(420,347),(421,277331515939638287204440408098),(422,8670987648019868377263),(423,1090001416650145997),(424,127248408177052279909048358),(425,1966201),(426,1080981568514555993),(427,1026941125456904346),(428,74962256293719262832951494),(429,6494028621053070286984),(430,1058470169796796589),(431,3514715),(435,9150404814659709632569),(437,481918149437308975),(438,3959832618),(439,1504246261309063238),(440,15089945614031377539106),(441,16174932169),(448,11812552750),(452,131955220938833),(458,2271877489007275099306782794203152),(459,127558852665510),(460,8634058126127695184017),(461,127558852665527),(462,12618090910408166268950),(466,36574175471422334782791712),(468,3959816224),(470,1121529913046163637),(472,129207314800721),(473,871584748658485019619367772192),(474,12470512453668838203410),(483,15052993577442286829634),(484,103370832354893808502767703),(487,1657386792460754961),(490,53332219985949),(494,8929278094399113904282),(497,50583642456090),(498,11745443879),(499,11806425144171730042905),(501,12282232985),(505,62129588420650),(506,1751936541212688394),(507,1540279456911474758),(508,1540279456911474710),(509,1540279456911376406),(510,1540278906820018198),(519,122408203798455938494070850),(530,239463390782703347343532781840636591166970466146730016),(534,1121521666105204940),(535,48384350666774),(537,1121521666105114777),(538,1253409),(539,12618090910408166268998),(540,100952795824878851417890895),(541,127008023134391),(544,1558296054712647754),(545,262473513392659557448776220682),(546,12765664863547799822362),(547,1558296054712582170),(548,1558295504352788506),(554,990912328638873675),(555,129205972459695),(566,123314123386407213708361757),(570,1026942225773822109),(571,4280081524298156048416),(572,63778184716348),(573,1099011915513651410),(574,12987052816778052313120),(575,8929282601847367581901),(576,12765628834750780792858),(577,134706416484532),(582,1585320401323098192),(583,1585320401323098144),(584,1585320401323032608),(585,1585320401054597152),(586,128657491878055),(589,194620672491619),(590,194621209362531),(591,194621209395299),(593,15705358563),(594,16242229475),(595,16242262243),(606,1053962173465092266),(607,2434178864865948503441732438204450),(614,1094498968896454834),(615,133056142303399),(622,14698373143),(626,1085496717980950733),(627,1117024664621359281),(628,13282160193960348811304),(629,13282196222757367775272),(630,891425031574052344718489354278),(631,837768498281513018),(634,914325292893552781),(636,12765583798204147130397),(637,1117024664621465800),(638,1117024664621465768),(639,1080992019110232232),(640,1117020816129196200),(641,1117024664621220008),(643,101167351930931),(644,940939005888303287318314573850),(645,126039482614136231619428378),(646,277330306866150144393750085666),(654,297137347494716231541116469282),(659,120409074057386),(663,100617260753049),(664,127008090284182),(668,18777373921608059924081185396179214370),(669,10884029392041627942946),(671,1117026313418776754),(672,8670987640872774353070),(673,131957301805228),(675,14698127513),(683,36574286124867380446691360),(695,63779392602162),(697,102816082665626),(706,108211921663782136115421222),(710,13724918087124272185396),(711,1117026313418735794),(712,1094503917571063974),(713,12282306713),(714,1558298803491651610),(715,106393515870362343802937424),(718,4026990640),(719,4464548965035318673465),(720,11142099159290017587238),(726,15090877859154511585312),(727,1121529911972421813),(728,75264598406562216347639958),(733,129206173704365),(734,111829881547431942942285874),(737,63140682836628136580608174587552268354),(741,1040455771153162409),(744,13960339607),(745,1666398390298755122),(746,1769950939722170378),(747,14315123789751604543522),(748,2312442301262406305528384630046738),(749,1058470170803519662),(750,1842008533760098314),(751,15089887040847405711394),(752,118761685827751),(753,1914091971220881482),(754,3547451),(755,517972787932512298),(758,1094503917638443174),(759,2029358041783033077782),(761,3547417),(762,4237277715955412646778460564567175162835099682),(763,3350811),(764,3514653),(765,127008760971335),(767,14499591230488700059682),(768,14647165183078376472610),(769,14794739135668052885538),(770,62126366777376),(771,3187043),(772,1121529912576630937),(773,1089956879851757596),(774,1012735900393213761054998544402),(775,14942313105852063088706),(776,1116992773615460380),(777,120407060586646),(779,3350827),(780,14942313113000029519938),(781,2548015),(782,1441218403963764753),(783,3547439),(784,1117012562409168989),(785,13872496530117691416632),(787,124531165881500667216330784),(788,121510666354899),(789,129204025663563),(790,4026925088),(793,3547447),(794,15200662103424779092000),(795,3350841),(796,3383611),(797,32989308600346),(798,11031603344631304355874),(799,102266326851750),(800,594277112915047836308685979664),(801,29319698112943136233275424),(802,8486150848334338334799),(806,102816082665617),(808,3547457),(809,3252585),(810,1842027227269890082),(811,9150639005139001606187),(812,3318099),(813,114860719424482289627127837),(814,53332421574688),(815,15052993570294320398402),(816,614091710584585833374241325254),(817,1022419931562893483),(818,1540314091594899538),(819,12282364079),(820,129207314809039),(821,1441182120080048145),(822,945838393240854617),(823,1441184320109936669),(824,247615514129579597174357114890),(826,29319845736440270149648410),(827,3514703),(828,2434178864865653283477311055216692),(829,3187027),(830,1761434),(831,2454431560583041301546289728946210),(832,113260167282749),(833,3579060207452397428761),(835,9150287705671201398812),(836,11806974655902626807840),(837,3514711),(840,108202661326189092844003375),(841,129208120205519),(842,1286297),(843,1053945129088696474),(844,30789479956497),(846,62129588273200),(848,871584749101432061770966245408),(851,101167352037529),(852,4464634531228745654297),(854,15089887045796080574498),(857,1089990971021189270),(858,833266548525547670),(859,1310747),(860,26391433527334),(861,133605831123122),(862,8338820125312871612444),(864,702614324535320603),(867,941366128016760879),(868,3416427),(869,3481963),(870,1094504467595583690),(871,1089973926376063130),(872,9150233632238566301712),(874,1761440),(875,15503843530),(876,12322906976431257542726),(877,3758489632),(878,1094498968359354550),(879,3449203),(880,118761685901495),(882,297140974714950986839901093940),(884,1630368),(886,16617114724944771795730637837180223498),(887,968376736571383963),(888,66524144861216),(891,127005942538393),(892,11437499272096421175334),(894,1040456872678252694),(895,1117026313418793143),(896,127008761372847),(897,34156102444237646553415709),(898,1121496924475826326),(899,2150183023526277184971203076702218),(900,145657470096019569166547312004427082432546),(901,36574286124867380379582496),(902,1044962121573064870),(903,100615380738099),(904,1058466873409683661),(905,208914994790459),(906,5608458770086332391440),(908,118209782366383),(913,8043708236831950323793),(955,3579078226248215167008),(959,1089980523714371734),(968,8966135553749580988598),(969,8412701696994047139994),(971,128655344197807),(972,1080977167783157777),(973,136351656902713),(974,14429937821),(975,1040432681274695830),(976,122105972384090723415695394),(977,277330306866150144393750110242),(978,13872496538914858180664),(979,120409141239978),(981,11812593707),(985,8043428987816060264527),(997,963872582959571002),(1017,1499169),(1022,299616551934913580619228512281),(1027,62126433886240),(1028,96723215973965194959642656),(1032,8634040080387332194393),(1035,13577312604388260962351),(1071,981863890114289680),(1072,119857237205085),(1073,12322934001327489499206),(1074,14698602683),(1075,13893189713),(1076,39881261723601134788936035002602487830),(1077,1094494568701984864),(1078,1117019161626460249),(1079,3221487645),(1080,1117024659184681049),(1081,247615514129579598823826194466),(1082,11812593833),(1083,3449209),(1084,120960976576539),(1085,15503581354),(1086,1094503917638443206),(1087,1368224),(1088,129205167054999),(1089,36574286124865180886564896),(1090,14631010397),(1091,100615851294873),(1092,4464580488031405129753),(1093,424),(1094,15503589551),(1095,53332220182560),(1096,11806997156854105505824),(1097,16309330098),(1098,594245071879327059109264850984),(1099,66527433523256),(1100,66528238829624),(1101,3481959),(1102,517972787932479526),(1103,34155733486838174024327200),(1104,1085496717980573739),(1105,125358755668118),(1106,133596770164765),(1107,4026990624),(1108,1026940026280861894),(1109,13893214406),(1110,12987016787981905813536),(1111,206716307021912),(1112,1026937277300465809),(1113,129205167055014),(1114,129205167120559),(1115,11142297321521979711530),(1116,436899196801646618),(1117,14020043460559512240179),(1118,7895909108658951815200),(1119,1441214006924009504),(1120,8855419025868775497821),(1121,428),(1122,1080949679992578107),(1123,6862837367098044964922),(1124,13577348635934797389872),(1125,1310873),(1126,4243215057748501389391),(1127,1080993118353596618),(1128,13577348635934797389871),(1129,1040440377856114857),(1130,8855495625552529318092),(1131,4464621021529240895520),(1132,20106703344300203978451324000880918562),(1133,127558852731055),(1134,14429905050),(1135,1396182408629731366),(1136,1094498968695120022),(1137,175925820325936),(1138,12618009843415447429145),(1139,53332488683545),(1140,132503701938349),(1141,1585320400987529296),(1142,131957099700320),(1143,7490080713748104462364),(1144,1044962122311065775),(1145,594273485251992125911155195951),(1146,14429692057),(1147,1031442522906509336),(1148,11806997156850347401248),(1149,990912328639144093),(1150,3514721),(1151,11843318655411645177888),(1152,62129588469840),(1153,3481935),(1154,3449143),(1155,522468138336845856),(1156,3383643),(1157,2892123),(1158,3416379),(1159,1711434386572542012),(1160,8523382168583667310797),(1161,420),(1162,1094503917571219657),(1163,1062978719843836077),(1164,1396214301983711287),(1165,9150679559526484951190),(1166,3383607),(1167,4464634531777025081376),(1168,1121524412602171542),(1169,247617327739620402908436430882),(1170,3449175),(1171,3383639),(1172,53330005327897),(1173,544997681010171936),(1174,1117010367546597430),(1175,1544788004408262688),(1176,3416445),(1177,136345884762167),(1178,136351656443961),(1179,963869287847886934),(1180,14315123807345938333762),(1181,3579082729847909646368),(1182,14698373270),(1183,9150548930945954291766),(1184,118209782194321),(1185,1117024664621293736),(1186,127005875372207),(1187,117657945710681),(1188,3383631),(1189,517946946456313882),(1190,3416411),(1191,136349643120727),(1192,1117026313418997970),(1193,7600761199081552543776),(1194,1053968764360220768),(1195,116560246309013),(1196,279807395206457740615961870370),(1197,133606435258599),(1198,1080983221473689744),(1199,3481969),(1200,136353804386393),(1201,7896134288640320413774),(1202,131957301846188),(1203,131955691233424),(1204,3383659),(1205,15503851727),(1206,14698127510),(1207,1053925882802675799),(1208,120410080493651),(1209,11745411121),(1210,3383667),(1211,14430109903),(1212,106393515591103980252037152),(1213,118208037339289),(1214,136351858475181),(1215,968387730479431816),(1216,8486484158686758821927),(1217,102816753819802),(1218,102816149790893),(1219,14698373280),(1220,1089954680358510679),(1221,2213875032012842336282),(1222,129204428857517),(1223,85771571437601),(1224,15637799081),(1225,13872496536165609562167),(1226,102816283836477),(1227,3416435),(1228,115459191160925),(1229,12282355769),(1230,8855364996965891448886),(1231,136349642858551),(1232,2213875032012305465370),(1233,517967289569173578),(1234,481935743771099215),(1235,32438814482449),(1236,1089973376687399062),(1237,120406858768467),(1238,120960977617083),(1239,1058471271456170138),(1240,7600761199081552486428),(1241,9150666051479267508390),(1242,100616052621465),(1243,1062978719844098255),(1244,1261591),(1245,13208332681418425950255),(1246,11585073225236054728730),(1247,129207314800838),(1248,8707921672960638042284),(1249,247607957310063223078939590666),(1250,1441218404903419936),(1251,12349530287),(1252,11745411115),(1253,114363102265519),(1254,1080993118353195178),(1255,129205167063215),(1256,1116991675178483832),(1257,13651108582383788974135),(1258,34154183771167204275593238),(1259,129666223359703027364331542),(1260,13208332681419566997542),(1261,11745444009),(1262,109411734719758510718410799),(1263,1121514516997619865),(1264,102264782405665),(1265,13651113095330339184727),(1266,136355684065397),(1267,84122707042331),(1268,1058466323049865370),(1269,131953073455153),(1270,131951059410991),(1271,62129588371516),(1272,1368218),(1273,1094495120404332698),(1274,1657386792460615728),(1275,3449191),(1276,9150675030637351862389),(1277,968389380955103382),(1278,14430126247),(1279,129207784317098),(1280,118761685573782),(1281,1080963428250878096),(1282,118211594543254),(1283,133604018970807),(1284,13872496542762007986201),(1285,8855491117553982111786),(1286,129207314800711),(1287,1499296),(1288,1094477526070509718),(1289,1116994972370288697),(1290,120960977551547),(1291,8486186851289478258712),(1292,124806650757288),(1293,8412557571359201657000),(1294,133057081180274),(1295,1094495120471548054),(1296,1026938926232289433),(1297,1094498968963555482),(1298,118211594494102),(1299,995408229403074696),(1300,1441214007192444960),(1301,111829881506892948957519927),(1302,66528171720760),(1303,53332488683552),(1304,53330273763357),(1305,1117012562409136157),(1306,53332421525578),(1307,127007620407462),(1308,1630361895557636173),(1309,175925618802717),(1310,120409141239986),(1311,133605361385687),(1312,1630365194696540234),(1313,15503917271),(1314,4169432579003828797472),(1315,62126433763345),(1316,539769061058762446553242501160),(1317,454634856505781752285016908601761049657410),(1318,1116992770998689846),(1319,9150675051526998458428),(1320,416),(1321,13960339623),(1322,1099011914909573335),(1323,10268885137),(1324,1253521),(1325,990912328102273181),(1326,1099011914909311159),(1327,1441216206215749664),(1328,1657386792527921199),(1329,1499290),(1330,14698373303),(1331,14698152093),(1332,1053962166686457949),(1333,13577312604388663763017),(1334,12550668445),(1335,12550643857),(1336,133603213639863),(1337,14429659281),(1338,14698127505),(1339,8412557571909225906343),(1340,9150639005135377129515),(1341,13577312604388730871887),(1342,1085497268139065425),(1343,8855491099955487432747),(1344,931039717331005828323848421448),(1345,129207985717422),(1346,53332219789341),(1347,127558852821175),(1348,66528171753532),(1349,1080947480969617441),(1350,7785513052),(1351,8965919311140156309530),(1352,1630362),(1353,63779258589244),(1354,10738647067),(1355,15571149026),(1356,11437499272096421175318),(1357,810742502202212376),(1358,8855473096552094556231),(1359,972895730301067417),(1360,1761313),(1361,1441205211099496473),(1362,10335993889),(1363,1049465722005741770),(1364,871584748658467005220858331168),(1365,1261601),(1366,30790016974870),(1367,544983387359035417),(1368,1228833),(1369,14497276114),(1370,981883686357368922),(1371,4464621021529240764433),(1372,8486430115490425069607),(1373,127008090284239),(1374,175925820325920),(1375,981897975645864011),(1376,9150422813660022513722),(1377,13356171447),(1378,1116978477548707933),(1379,101167352135847),(1380,12349530290),(1381,6862873409089941487648),(1382,98967590600800),(1383,13208413754460270772294),(1384,1116994974383554617),(1385,109413689344166),(1386,1035926881885814886),(1387,927827291655610446),(1388,9150620988537844391975),(1389,1080949679992873053),(1390,1121529913046130869),(1391,1261721),(1392,14497276102),(1393,53332488618016),(1394,2908499),(1395,824258249557745814),(1396,1751936541212762130),(1397,6862913961279206408241),(1398,175925820260384),(1399,13872496542762075299913),(1400,8412557571909225906326),(1401,1121523865060548665),(1402,11437247068317056942099),(1403,1117024661197946937),(1404,413),(1405,8486186877131357364311),(1406,10537353361),(1407,508960090113040416),(1408,14698127393),(1409,8670987648569691291822),(1410,1089973376687325334),(1411,133056410632375),(1412,63779392733266),(1413,8966176069101918019757),(1414,1950125162796302374),(1415,1630397080600928330),(1416,648571126657966112),(1417,130306826453197),(1418,63779258589276),(1419,74962255793747676921192480),(1420,810742502202245148),(1421,846820508149126327687409426454),(1422,29319845736435871566266394),(1423,8855401009271242760281),(1424,1441218407722090521),(1425,8855139796093801996316),(1426,7896044216647773003834),(1427,7895909108658951888924),(1428,15503655095),(1429,1117005966950203439),(1430,1116978479696125980),(1431,9150548929847785488473),(1432,1117024663345430617),(1433,1117010367815032890),(1434,20106946762928426961919654196513439778),(1435,73450656103665879947215002),(1436,36574175471422334178689049),(1437,353),(1438,10201727009),(1439,8929282597998271348910),(1440,8966158060200966676649),(1441,8412557572458780418214),(1442,120410953179319),(1443,12483526717),(1444,1441218405171912736),(1445,125358755668151),(1446,133605160050901),(1447,981863890114265121),(1448,128652524994593),(1449,128653061865505),(1450,12482723873),(1451,1441218405171724313),(1452,164715276911536210420766502787198669389858),(1453,10537279515),(1454,8855419053355559501905),(1455,12282208401),(1456,856720401243413320762238025787),(1457,981870487184031777),(1458,8855419057761257398416),(1459,11807033199947459985440),(1460,106394327247843223807918159),(1461,8486322008206566809616),(1462,968376184734171152),(1463,118210050629785),(1464,8855473083357954695207),(1465,131951865233441),(1466,8412557572458780418217),(1467,114363102331063),(1468,11812519982),(1469,136905438937200),(1470,8929282574356623278138),(1471,123314123386405014953541657),(1472,11806956639300933353504),(1473,15200626076826045120544),(1474,12986944727088460570656),(1475,102814874517649),(1476,85771571142672),(1477,481917599077490714),(1478,1441214006319906845),(1479,846820506821127387566534443087),(1481,1558298803491717194),(1482,1040455772025577647),(1483,517964540790104090),(1484,11677589521),(1485,12765664862997775466522),(1486,8855274888140710928435),(1487,100062001045529),(1488,9150404799263056519191),(1489,103367400792108542871592982),(1490,11806753962473153822752),(1491,30789479899153),(1492,371),(1493,4169432579003828789280),(1494,369),(1495,126039482614135679782985754),(1496,11806974655894640771104),(1498,1585320401255989280),(1499,58830449360938),(1501,12987016787981905428497),(1502,2312442300355490579888528234397719),(1503,12987016787981637378080),(1504,335),(1505,53332421509152),(1506,7018293144695921571928420030791706),(1507,7248511035),(1508,123314123386405015691821122),(1509,12986944724889504055321),(1510,53331682918429),(1511,463919145969901590),(1512,66528171884636),(1513,56826525286097205461726660409856114698),(1514,343),(1515,48384350765126),(1517,199027308986435),(1518,13724918085474601885748),(1520,8670956117323575574586),(1522,11140997169),(1523,508965588275159088),(1524,66194370657973198062354454),(1525,1657386792460615727),(1526,981897974974750798),(1527,1062978719843836079),(1528,72543445311166390802784337),(1529,297137347494756763937762803746),(1531,1040433780786323629),(1532,114905475383328),(1533,12617969311017995788313)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568065 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f62575caeb14cd 0x31c0534b91870a 0x85404282690032 0xd0c1618a4a8033) (w 0x27ac31640c786de 0x124c1c183c6842b 0x6042214343891e 0x60613e827b0046)) (q (w 0x292e122808f047d 0x71a0c3c305030d 0x1d45564bb38c66 0x1efc4e288569773) (w 0x2f661a48480938b 0x28605382170141 0x1d1210bc1670c75 0x16f44264bdf8496))) (q (q (w 0x204c42c882310a6 0x2fd60dc855297c7 0x2c5e4028b171069 0x2ff641a80f10e65) (w 0x223c4d884610e45 0x96c39a4723945e 0xbc2d085d697ff 0x2bd22d0c2470492)) (q (w 0xd1c2874af580fa 0x172c4d943418682 0xee421584048a1f 0xbbc48a82e88773) (w 0x267c55142e98942 0x894471442b8eaa 0x2be41b586b90c8e 0x1d1a2e5c29b02ce)))) (q (q (q (w 0x1d9a551c73501d2 0x300655180ef01c2 0x300e3eb84990fa9 0x392602c413111d) (w 0x1a9a603c0df14ce 0x245416c46a784d2 0x117c1894205840a 0x3b61c380ec922b)) (q (w 0x9a604cbad0aa9 0x7b413a4c0b86c2 0x90c120801702aa 0x2cc44474155801e) (w 0xfa42dc4c0d9062 0x21400b8269014a 0x20bc4aa8a40802f 0xa9c3b643e99062))) (q (q (w 0x1d420c806e981f 0x76442c882310b6 0x234c604812f0ea2 0x27b408581570b26) (w 0x13641be855b1286 0x25ac09c8127096a 0x129c45a80510042 0xbdc1cd832d092e)) (q (w 0x1be5328361004e 0x16d427e83730a01 0x13fa097c06f02ae 0x202a196c4fb04ce) (w 0x12ac40d884313c6 0x104c1fb43738962 0x2e6c437876489f7 0xc5c2ad832c89fb))))) (q (q (q (q (w 0x1bc0978ac306f2 0x7b424185b8825f 0x9c564895d12ce 0x173c561837906c2) (w 0x56c50d4317825e 0x2bc453b8003047a 0x20744d1882a8007 0x157c1428003108a)) (q (w 0xdec19e831f062e 0x299456188ab06f2 0xd84013806f094a 0x1c2a001c021025e) (w 0x21244f280f108be 0x1be394881d1056 0x2d0c19281ed15a5 0x1b42097c133116a))) (q (q (w 0x1c920adc65d0d32 0x1fcc588815b0d32 0x1734037812f00a2 0x1be1228361004e) (w 0x56e4f687f30db5 0x6b40b8810f03ad 0x4be09981af025e 0x1bc097815b00a1)) (q (w 0x29940108003048a 0xc7c0558b9a8007 0x275a037c529051e 0x1b6a097c8c3111e) (w 0xe94418415b93d6 0x2ce43a341ed906a 0x223c606882d106a 0xdf41cf87f312c2)))) (q (q (q (w 0x7b211ec0510006 0x7b641a874704b6 0x1e2c0c283d71669 0x1b6c2d388590fda) (w 0x96c2d48b391642 0x2be437581c70ca2 0xc5e4478a2f068a 0x1184196cb5f0ee9)) (q (w 0xc18b8827074b 0x1e8218bca65145e 0x234418e838f0c1e 0x1cfc3a8845b100e) (w 0xc5c3a287550e6e 0x7b44478a2f068a 0x265c1b98af90da6 0x25843f98a6514a2))) (q (q (w 0x1d3412d831c83db 0x7b4428884d105a 0x302c02887f312c2 0xd1422d839483db) (w 0x10dc4478a2f05c2 0x1a2c3f989610e8e 0x1d3439f87531186 0xd843a287430e92)) (q (w 0x151453280030082 0xc5e5ea83c885c3 0x116c0c282090cfd 0x1b6c44c889708ba) (w 0x213c4198a2f114e 0x96c18b878d0fde 0x6d42c18a48862f 0xf5c1838345030a)))))) (q (q (q (q (q (w 0x229c36d8899112e 0x209440c8a2f111e 0xe5418b8020872b 0x96c53287f312c2) (w 0xe9451742e185c2 0x25841708827106a 0xc11e81ed0fe6 0x7b66058a6500a2)) (q (w 0x7b411eca590005 0x25845a0812e83db 0xdf41cf89430fe6 0x1d4137839b14ca) (w 0x7b417b813902aa 0xe0f6896b0006 0x6c43f9899b0db5 0xc097c133035a))) (q (q (w 0x5740d886b88007 0x22c4219801682ab 0x13fa00bca531156 0x3ec4ab82cf0b9a) (w 0x20c207dc0a7014a 0x1b4c295897917ea 0x230c57c891711fa 0xdec3f9837d067a)) (q (w 0x842e68a531156 0x2c456184a514ee 0x8f40018a6514e2 0x5d403741ed80a2) (w 0x204c411829300df 0x22fc4538be310b2 0x230c1af84a503b2 0x29444cb81c70ca2)))) (q (q (q (w 0x29942e6805103e6 0x98c08b82450fe6 0x9be001826703da 0x177c362816b09d9) (w 0x2f8c42981ff0932 0x6d4445889b114e 0x2134528899706e6 0x1b6c0dc878b10b2)) (q (w 0x2164409882300de 0x1b6c1af82930372 0x9c25288c3114e 0x45c0bf826f0b9a) (w 0x29940f6824504c6 0xd8402882670b32 0xe6a037c0030fe6 0xc0378139024e))) (q (q (w 0x2b3420a8bb480df 0x8f43a5881d0fe6 0x44c40688c311fa 0x1bc08a800304ce) (w 0x2ad2037c12f14ca 0x10542e688d50eee 0x2a6c2778a1905aa 0x18fc0108117159a)) (q (w 0x6b40d8806f050e 0x271a093c7f30266 0x4cc0d68127029e 0x49c13189c6824f) (w 0xdaa093c1330d4e 0x76441e812f8536 0x1f4c0bc8ac90a46 0x5ae2598113096e))))) (q (q (q (q (w 0x9a404280fb002d 0x14006812d0272 0x255c00c8886802f 0x84400b89670742) (w 0x29452985cd1592 0x1bc028816b0866 0x14093800d1156 0x5e13480850d4e)) (q (w 0x663e786051061 0x6e43ec8b5f1189 0x1440ad88a70db6 0x223c1be8b7681f7) (w 0x5c3e78b25025b 0xa6c13e401780de 0x298c11f80ab03b2 0x5c0e385e50116))) (q (q (w 0x5c12280fa802f 0xdb200bc06f024e 0x16dc37040fb8342 0x49c2e68016824f) (w 0x5ae5a58016824f 0x12d42dc840b0259 0x17340b581270972 0x49c4158b4a824f)) (q (w 0x5e3f985cd002e 0x1332093c0911409 0x251c05f412d83e6 0x5ae5008240817f) (w 0x6c44c241ed8112 0x23e415e8b4700a2 0x2e5c3b142118572 0x2e43778765110a)))) (q (q (q (w 0x1dcc04580dd0156 0x8f60588ac703e6 0xea4571854b178d 0xb86099805084df) (w 0x18e43238ab11452 0x8fc12081d904fa 0x1d745a385cd0ee2 0x8f604580ab047a)) (q (w 0x37c07789b51545 0xde11e8036862f 0xc5c5178be910c1 0x1d9c59387630ece) (w 0x237406e8075006e 0x2ac31d4037847a 0x6ac0ae809d01ba 0x6c40dc823d80a2))) (q (q (w 0xea414d85cd0ee2 0xe5652c8aa2862f 0xc5c1cdc0ef01ca 0x6e436d43178ece) (w 0x14e21d2c0510743 0x229c233838f0546 0x3bc517888f1252 0x102c21887350496)) (q (w 0x1d9c3af87570ed2 0xdc3ad85cd0ee2 0xe144bb87608793 0xc221bc77106fa) (w 0xf84039810d043e 0x29449487348063 0xbc40038be50062 0x1dc4570800d0016))))))) (q (q (q (q (q (q (w 0x1d9c1e480370eb6 0xc61e48a430b9a 0x1d72178c17710f5 0x1d821e4c1371166) (w 0x1dc41be838512d6 0x136448088ee8907 0xf7c18f85b9146a 0x25ac458837b07bf)) (q (w 0x120c3b883a30ed6 0x13be3b085cd0ece 0x25aa27fc9bf077d 0x1a743b784ff12ce) (w 0x1d842778717038a 0x1d9c24187710062 0xf245cc44ef8b9a 0x1c5c0e2869d0ede))) (q (q (w 0x296439a44ff8ee2 0x1d6c36d824b0a03 0x17343b881b9006e 0xe5607783948a53) (w 0xf245f2869d0edd 0xe542948051026e 0x1d9c24184ef09fe 0xf2618b85cd0ee2)) (q (w 0x1402241cbd507f9 0x1dc41c282e30d06 0x1d9c01b875b0b9a 0xf12277c0310ec6) (w 0x2e44ff828b0aea 0x1dbc10089cf02ee 0xec34e829300a2 0x39438b81c5148e)))) (q (q (q (w 0x1d743b3838509de 0x17343b88031062e 0xde44df8b6489df 0x71434e876f0b9a) (w 0xc43b387171646 0x13bc3b085cd0ee2 0x22c227fc3c90eda 0xde41bd837d07be)) (q (w 0x1db4277876109fe 0x1dc43b3876b0792 0x2f221e4c3a30b9a 0x1a2c12483f70caa) (w 0x230c36d862d0716 0x14a402843df8d3a 0xe541ef876f1166 0x1d9c3af87570ed2))) (q (q (w 0xdc18b875d0eb6 0xb6c01887630746 0x1dc41e4800d17ca 0x86c01543958b9a) (w 0x2941f0807312ae 0xe5459186830e6a 0xf2416d800b000e 0xdc3ad87670b9a)) (q (w 0xc43b183170eba 0xdf433487608057 0xf7c2498bbf0ede 0xfdc5f289270d3e) (w 0x1d5c3b482db001a 0x1d6c2e687710ebe 0xe8c3b3839b006e 0xac105840b0ec6))))) (q (q (q (q (w 0x22a43b0421b8062 0x1dc43b3876b070a 0x13741fc43958b9a 0xe54249869f124e) (w 0x102c1ed820b0436 0xe8c01887630056 0x1d9c1cd83170eba 0x11644d688608057)) (q (w 0xc5c3ae8ae30063 0x82e01587670736 0x1d9c18b80310eb9 0x1ab45e4402b8056) (w 0x2f94517862d0db6 0x1d8c1bc802b001a 0xe141c584370ec2 0x1da41cd820b06fa))) (q (q (w 0x1dc43b3875f0eae 0xae01b875b0b9a 0xc60d881b90701 0x22b424888670ec1) (w 0x84401bc64f11fa 0x9142e687710ece 0x1934072420b8056 0x2dd458c420b8416)) (q (w 0x2dfa10dc02b0ed6 0x1b6c47388b906e2 0x2e439a839b0eca 0x7ec4c1826b0156) (w 0x1d5c3b4820b0436 0x17343b887670ebe 0x1b6a105c02b048a 0xac12287670736)))) (q (q (q (w 0x1dc410580510372 0xdc15c420b8b9a 0x9142e687710ece 0xe6c1058b470056) (w 0xe6c3b340378ece 0x9ae5a388a68417 0x82c0158245142a 0xdc22c876710c2)) (q (w 0x1d941a48594806f 0x22c117875a862f 0xab40ec80dd00ea 0x24242ca87650172) (w 0x9143b38647123a 0xab601b831f0056 0x23e4108821b00a1 0xac12285cd055a))) (q (q (w 0x260c05c83168423 0xc7c01587670422 0x15cc10d4037806e 0x82c01b80ab1306) (w 0x17343b883a50056 0xde105802b048a 0x229a108c0f901b1 0x2d1c015821b848a)) (q (w 0xae3b3839b006e 0x223a01bc10d1405 0x1c5a156c1b911ae 0x1a1c01d83eb01f2) (w 0x167c51743178056 0x2acc0104349914e 0x6b42ae84d2872b 0x4b430843a5826e)))))) (q (q (q (q (q (w 0x221423b870b168e 0x104c1f6839b0eca 0xf2601587750ece 0x237c17e85ad078d) (w 0xa341d181d907ee 0x104c3af87691332 0x2e401587750ece 0xa4c3288633124e)) (q (w 0x247c44186f50dd6 0x1d6c308870b0b4e 0x1d9c209839b0dfe 0xf261e4802b0eea) (w 0xdac1b688a10edd 0x7bc0288b1907b7 0x164c48d813303b2 0x2ffc30880850482))) (q (q (w 0x1d745a3891f048a 0x1d9c209839b0792 0x1421e4c02b0eea 0x90458c813307b6) (w 0x9145ff80850b26 0x1d745a3802b0eea 0xbf402e832a87b7 0xfe414884930046)) (q (w 0x23f413e827b07ee 0x191c3278639124e 0x7bc1ed432b8826 0x2d1c1958abd0c22) (w 0x1d7c3ab87690eba 0xac3ba87670736 0x15dc1d1857903b2 0x1af2195c3c90afe)))) (q (q (q (w 0x264c08c84c105b6 0x249c43b88df07ee 0x104c323864b123a 0xf6e01587750ece) (w 0x264c26083010a19 0x249c43b88df07ee 0x1aac34f86a30c66 0xaf415285bf091e)) (q (w 0x1d6c30883db0572 0x7641d1832b0dfe 0x15fc2c585790aee 0x1dd43ab84130792) (w 0x1d9c1cd85450056 0x17401283f48657 0x1d9444286750002 0x175c4708951077a))) (q (q (w 0x237c117813d00ea 0x1dd43af87570ed2 0xcac01087670736 0x18443ad82a50546) (w 0xf260158b470dfe 0x23f43758623091d 0x1dd41e48631123a 0x1bfc30887670736)) (q (w 0xd421e4c02b168e 0x19fc32f89130b5a 0x14c416c876d067e 0x106c04382d10772) (w 0x1dac2058b2d083e 0x1dd43af87570ed2 0x2aca168c7670056 0x4fc5da40e781ce))))) (q (q (q (q (w 0xe8c3b3839b0792 0x8407383bd0eca 0x2d1c37f86110656 0xacc16843b98056) (w 0xee4012806285a3 0x184416886750002 0x2d1c15286ff0eb6 0x158c3af829b0546)) (q (w 0x22141d187670736 0xac07383bd0eca 0x22141a4832b0042 0x39c1de87650736) (w 0x1dd43b3832b0042 0x24c26240638056 0x5fc2eb8607093e 0x7bc0288b1906d6))) (q (q (w 0x46409984db03b2 0x9043ae876d047e 0x29c437b80850b26 0x2ffc12a82590c22) (w 0x1dd43ab8769048a 0x18c3b885630056 0x34600480d08127 0x1c5c027819106b5)) (q (w 0x37c0d881c50062 0x1415982b9056e 0x13e03187710126 0x13c1598be5056d) (w 0x13e04980630ee2 0x13c01586ff168d 0x5fe1a889128127 0x2322032c13700c9)))) (q (q (q (w 0x22cc3b7852d175a 0x464015877517ca 0x1db426d891306a2 0x24c3ad8b4700ca) (w 0x18c3b8802b0eea 0x4840bf4093809e 0x13c5a386ff0eb6 0x1dc426d809300a2)) (q (w 0x13e015877500c6 0x5fe09c850f0481 0x55e26981571365 0x6460ab82350a7d) (w 0x1cc4ab821f0af1 0x1d8c4448735014a 0x1344167853109b2 0x14006835900c2))) (q (q (w 0x1d6c3ba876b0232 0x1db4068817f0322 0x160158063009e 0x66406f835b0e2d) (w 0x1bcc328895f117e 0x264c3b340618dea 0x54c3b0876300c2 0xbdc17c84d90216)) (q (w 0x135c26989b3000e 0x5fc3ad8611000a 0x144027876d01a2 0x1dc401587750126) (w 0x564281400580c6 0x2ac552404f8636 0x2d1c0ec80cf114e 0x284412182450eba)))))))) (q (q (q (q (q (q (q (w 0x90430840618482 0x225a031c02b048a 0x2662039c4d509b2 0x2d1c51780cf0156) (w 0x15d40f9866d0eba 0x14015877503b2 0xd0a049c7670736 0x23f40da8655062e)) (q (w 0x1da446186db114e 0x9ac013875f0eae 0x1d64049823f048a 0x1d9c1cd80610266) (w 0x14543b740618116 0xa2c18f851f02ba 0x17041498969089e 0x247c3758459110a))) (q (q (w 0x125c3ba85a70aae 0x1843088767000a 0x24e2bd857f0056 0x29620584130729) (w 0x29448f8093168d 0x1d9c3ba857b0afe 0x42e01580610c22 0xac030861104d5)) (q (w 0x1d94442867482a7 0xe8c05580b90ece 0x1d9444283e282b3 0x5642098021077a) (w 0x2ac08583a302a6 0x82c01587670eea 0x229c4ca826a8217 0x82c01580610c22)))) (q (q (q (w 0x2d1c4c5410b8216 0x28bc44280b90eba 0x18430880dd0156 0x15d433681d90416) (w 0x1dd43b380050216 0x18d451740058056 0x764117839b123a 0x18443ad87670eea)) (q (w 0x1403a802b00c2 0x249c32886268217 0x56404941538d1a 0x42c1498b47051a) (w 0xef41fc87628127 0x1403a888502a6 0x247c2bf857b0746 0x18430887750126))) (q (q (w 0x23f4247810b0056 0x1d9c04982b90c9e 0x18601580610c22 0x104c34380870041) (w 0x1d9c002820b00c2 0x2912002c02b0eea 0x2eac3ac81ad0362 0x1dd426d838500c6)) (q (w 0x1863b080870056 0x4ec2d288d917a1 0xa9415181b10dd6 0x18c45386db15f2) (w 0x1db403087710c16 0x101c298800d05ea 0x1a1c20d8021010e 0x1dcc3af87570826))))) (q (q (q (q (w 0x102c0158775000a 0x18e5f286da80c3 0x82030c0610ecd 0x82c03040939542) (w 0x42e04580c480c3 0x1c5c0db80df0db5 0x22c52c80db048a 0x1d82085c10b0eb2)) (q (w 0x1d8c001876d119a 0x1d9408586ef1652 0x1dcc0158a630172 0x22fa001c061000a) (w 0x28b43ba410b91fe 0x18400287730056 0xac3ba800317fe 0xc04589a88007))) (q (q (w 0x26c4447413b800a 0x1dbc4df876701ca 0x2ec5c58a591586 0x9145ff823f03b2) (w 0x22c030802b0eea 0x1d6453180ab0eba 0x9aa09dc0030276 0x22c001813b1562)) (q (w 0xc3088a2c8007 0xac3ba80050ee6 0xd744e6400380c2 0xae2148b4c800b) (w 0x18634f894906dd 0x20b209dc90b0881 0x314583415395f6 0x6320accb950016)))) (q (q (q (w 0x271c1218149041a 0x2f643fb4149834e 0x1b9c5ee417f905e 0xdb41b885650323) (w 0x1b2c29680470a22 0x2a4c0e385e51116 0xdc40c841998536 0x159433c85508323)) (q (w 0x11c288836d0332 0x179444586cb12be 0xa6c54983d7038e 0x6662968bc7068a) (w 0xd140cc83070e11 0x238c34e85510492 0x71c328888b12be 0x2f1c14d8a9307ae))) (q (q (w 0x37c31641998a5a 0x1eac0d881a781b2 0x195c3ee82790156 0x160bb80048417) (w 0x8da106c2f10949 0xe843d4421f8826 0x2d6211ac25b01de 0x8240c283d7060e)) (q (w 0x229c36d8899112e 0x2cec2478493068a 0x96c07787ef0f1a 0x8d63a982350846) (w 0x109211bc0b715f9 0x10843238b83054a 0x2be4129841d1312 0x6e41d08807145e)))))) (q (q (q (q (q (w 0x1ea442187ef0f1a 0x21745bd875301de 0x8d450e4243846a 0x205c00b880284f3) (w 0x1ea4445895f0b82 0x6e440389290f86 0x3bc3d4827910b2 0x90c11a885d0ea6)) (q (w 0x116c1c1865e846b 0x2e145bf8a2f111e 0x1b6a121c8c311fa 0x20ca12bc1b504ae) (w 0xc7c2ca4235846a 0xa2e52c823484f3 0x1f6c3b980f514d9 0x18b411a829b054e))) (q (q (w 0xa2c39881b70426 0x17e40c342358f52 0x230c5428bcd114e 0x92c36d418788de) (w 0x216416587308517 0x8d44018aff01da 0xacc5fc85d08567 0x23400488151312)) (q (w 0xace03f87530426 0x18b2167c5c10c59 0x92c45342d18526 0xace1598832862f) (w 0x1f0a18dc2510461 0x229c0d8824d128a 0x1f6c14d82350752 0xd161c28bcc8657)))) (q (q (q (w 0x1e7a1a4c41917f5 0x81c45343518102 0xd661b886551526 0x2b8c4478309078e) (w 0x27d448081450fde 0x84c42a8af90da6 0x1f6a1adc78d1086 0x6144e78109053a)) (q (w 0x1e340a285490b8a 0x154a1aec2351086 0x2be43698213059e 0x16fc52f86e4859f) (w 0x191c167835d0b36 0x223c1e88af90df6 0x1fbc30c846b06b6 0xb3e421821315c6))) (q (q (w 0x229c0fe816d16f9 0x29444868213033a 0x5b61b882350a0a 0x153c2aa85c10312) (w 0x18641e38615059e 0x1b4c42187ef0f1a 0xd6c1098ae315f2 0x130c446884e83fb)) (q (w 0xb3e11a86b1093e 0x624167861702d9 0xc242a785550b82 0x210c3c681fd05fe) (w 0x2be4369891313ee 0x14141098ae3111e 0x2af43ed416d86b6 0x62610982350d12))))) (q (q (q (q (w 0x229a0b6c16d16f5 0x1d4a0fec655049a 0x5b442e84230d2a 0x84c4478bcd0ee6) (w 0x1f0c12281ec82db 0x6c420586f10db6 0x1d4c209881502da 0x2174109888f0846)) (q (w 0x17042a98b7a83db 0x5b40d881ed0c5a 0x2be4369821315c6 0x2154106800482db) (w 0x21645c182c90a5a 0x1bec11a88430fde 0x2be43238aed0fb6 0x5b424283050426))) (q (q (w 0x1f0a0f6c5990b9a 0x104c378881502d6 0x91420581ed10ba 0x5ae10982b30db6) (w 0x8041478b0f10a9 0x170452d80b7063e 0x1974517882508b2 0x2bb43b987db02d6)) (q (w 0x2be43238235054e 0x18b4149888b0d96 0xde4401416b8426 0x28ba0f6c37d070a) (w 0x42430c860f0836 0x18740de8391071a 0x80657c8647005a 0x1dcc3ed8075170d)))) (q (q (q (w 0x93451d8abd0462 0x6b408c81330f86 0x8d40d88913120a 0x8043988af90c8e) (w 0x5b40b585cd10ba 0x1e343f788430426 0x1f6c1958190841b 0x62400287c3048e)) (q (w 0x144c4278855026a 0x464267815d098e 0xddc0d681ab063e 0x15340f6880305b6) (w 0x83442c83850a96 0x210c3c6816b0362 0x244c4fb8213046a 0x222c3658af90c8e))) (q (q (w 0x16419816d06fa 0x2a4a0b5c2a11511 0x2f0436c416d8b02 0x6ae45280048313) (w 0xdba0f6c5910009 0xff4208848b10e6 0x1a2c33b82e3179e 0x184246420d9186)) (q (w 0x36c03a820c80c3 0x37c3a387490e6e 0x8345508742841b 0x11741bf848c841b) (w 0x242c882868427 0x1ce406c80b301b6 0xfbc1098671007a 0x1d2439b82db05ba))))))) (q (q (q (q (q (q (w 0x84e1d5800501be 0xdbc244801d088d 0x122c5e9401d8652 0x8d61b7838306fe) (w 0x11ec295857f1519 0xc9c21f874f0d9a 0x84c00e8235063e 0x1a7c33b868b06be)) (q (w 0x1d2439b8af91186 0x1d341d187471546 0x1d0c1d58005041a 0x19943a1401d9542) (w 0x1a2c24386d501b6 0x2ac06f88c307c6 0x763a3801d1556 0x2ac005827906f5))) (q (q (w 0x230c1af8afd01b6 0x1d1c551801d0e82 0x9ea00ec0df167a 0x8360f086f9033e) (w 0x743a28b011545 0xa0c43c856e8427 0x81451f423583c2 0x1d4403d87c084f3)) (q (w 0xb3e05c82388567 0xeac3a28419104d 0x21a216ec3fb07fa 0xcae41882b31182) (w 0x9ea1adc57d0009 0x15a41ad435d9386 0x6a1adc3a3092e 0x6544e843959092)))) (q (q (q (w 0x6564ed8097051e 0x37c41a84611639 0x209c06d831f06fa 0x343ba837b06f2) (w 0x2cc05c81af0012 0x123a0cac1950156 0x1bec45d439b8cda 0xee657c80cf07c6)) (q (w 0x1f621e4c07b0425 0xf463eb87c917ce 0xeac1edc5811611 0x118c29a8a8c87bf) (w 0x784123818087c3 0xec55c41438286 0xef4002441d96d6 0x7e62b181f8877b))) (q (q (w 0x120f7c1ef0009 0x15e400241f183e2 0x10962bb80048843 0x12214c57b0009) (w 0x158c25344378942 0x7de2b181f6887f 0x121e1c5630785 0x158c1e043bb8776)) (q (w 0xf162b183c48783 0x120f9c1f30009 0x158c252444f93e6 0x1176511800488b7) (w 0x12231c9510009 0x21f400244779422 0x121e35d800488f7 0x2c1a245c6cd0009))))) (q (q (q (q (w 0x66c00244a18ac6 0x129633080048337 0x2c12253c7910009 0xeb400244c18ac6) (w 0x131e2d88004875b 0x12267c58f0009 0x28fc00244d192b6 0x136e52a800489ab)) (q (w 0x1226ec56313f1 0x16bc00244ef94ba 0x140636e800489ff 0x12281ca8f0009) (w 0x287c002450f9616 0xc5618a80048a27 0x12187c30f0009 0x2b7400243118622))) (q (q (w 0x133626680048a2b 0x12285c50b0009 0x79c00242df85be 0x14a62b18a4e83cf) (w 0x11fa29fc5630efd 0x158c1a7447f8ac6 0x152e2b186b2869f 0x122a6c563167d)) (q (w 0x158c1ee454f966e 0x2a62b180a887bb 0x122abc5ed0009 0x2ebc0024027804e) (w 0x63e0c780048abb 0x15a2b2c5630d9d 0x182400240578ac6 0x15d643580048ad3)))) (q (q (q (w 0x122bbc8930009 0x158c11c4579940e 0x15ee2b18be28473 0x12174c2e90009) (w 0x158c1b94205840a 0x15f62b189a886e7 0x120acc56302b1 0xac00240e781ce)) (q (w 0x4b609680048057 0xb3a002c2790009 0x196c2ba42798ac6 0x253448687cf017a) (w 0x1d9c40c8a511262 0x139e2d984e6859f 0x2d7420283a307c5 0x282c5178ae30816))) (q (q (w 0x31604680c48ac7 0x75c024897f0ac5 0x158a024c15d01be 0x5740b8804902a2) (w 0x2ac0d781ad1166 0x173404680db01be 0x19f405c879d110a 0x28bc1f188188093)) (q (w 0x102c1d180df02a3 0x12400685e113fa 0x2e4055879d110a 0x12604680db0cfa) (w 0x37c05583a302a1 0x27f404680db0816 0x342f0867d0172 0x19f405c879d110a)))))) (q (q (q (q (q (w 0xc3788a3282a3 0x215c24088048ac7 0x1bc41af8827072a 0x6c42b180ab1186) (w 0x1240a881ad1166 0x19f405c879d0022 0x31404680db01be 0x31655f83e88093)) (q (w 0x16e20a8c3bd0675 0x142413f43958816 0x2b605684650542 0x6a213fc79b0db5) (w 0x209a0d4c88b0932 0x71a150c8190826 0x13e43ba43e9961a 0x2fcc2a84465906a))) (q (q (w 0xe3c29c44818aa6 0x2b34077801c89f3 0x14261c28642803b 0x1f643e78aff0f91) (w 0x158e5ea839c8a73 0xc22bac29b114d 0xa6c1d4863b02ba 0x51e0a389228b07)) (q (w 0x9ea2c7c39f1395 0x29f41b7420b8416 0x1d7407487ce8b23 0x119623288268b27) (w 0x20622cac9351749 0x494116459b8d82 0x167e3618a80824b 0xe9e1d383d71611)))) (q (q (q (w 0x1ee430c8a4d0b3d 0x45a2cfc7c50f5e 0xf9411645a99322 0x26f414182b102ba) (w 0x29444868913120a 0x2c7c19543e583c2 0x2b8c5f88a2e8657 0x209c1288a2c8b5b)) (q (w 0x15ba2d7c07b0ac6 0x158c2c08a2d044e 0x1cec3a287550756 0x16d60bb843e8b63) (w 0x14e22dbc8b3087d 0x1fda2f6c7cf164a 0x1c5439345f992c6 0x182e0db89a68c13))) (q (q (w 0x1a6230ac25b0d31 0x1d1c3db87270496 0x27842f64623967a 0x22142d68a0a8bdb) (w 0xf241d082b28b5b 0x188441a4627955a 0x18d612682b88c43 0x16d643d85b505cd)) (q (w 0x1e6a2b7c3ab0add 0x6c42ce862d086a 0x190e1498639911a 0xb72217c5fb085d) (w 0x2ab40ec8a3d0bf6 0x24943cd842f127e 0x10fc03f80211226 0xc9c41342dd85e2))))) (q (q (q (q (w 0x271437884fd0d02 0x2e405980df178a 0x253406e80db0156 0x10be0e3865114a2) (w 0x84217807505b9 0x4dc0d681b105e2 0xb762da86430c72 0x37460080b90b59)) (q (w 0x75c0058a57170e 0x6b401484d702ba 0x10fc02a85b5035e 0xa616e82f1026e) (w 0xa409a85b702b1 0x124028402980a2 0x6a629681a885bb 0x142178c0751561))) (q (q (w 0x13f641e842f97de 0x16b625b84b3136d 0x2a5c56a812107d1 0x43c25a84b300a2) (w 0xfa63dd8113022a 0x1d403d86130e95 0xf543b58bb3045e 0x20ac2e68367165e)) (q (w 0x136c49b857703b2 0x1eec08781150226 0x16d625984b909de 0x28b451782b11511) (w 0xa2422880a508b2 0xe8c24c883d0a46 0x244c36f85d30ada 0x212441584b70966)))) (q (q (q (w 0x43c089811509ba 0x2a1c41c45b783b2 0x173425a84b30b6e 0xfec49b45b78b6a) (w 0x8fc3a580750112 0x43c516824504b6 0x244c4928113022a 0x2245a28b2e8113)) (q (w 0x2124089810f022a 0x102c2038b2e8113 0x91413a8a2d010a 0x45404482db1592) (w 0x16dc4248113021e 0x2cba044c5b50b9a 0x4540878a2d0092 0xd9c42485b50226))) (q (q (w 0x44c044810f022a 0xc7c2c887fa84eb 0x148c0c985ad02aa 0x101c16d889d107a) (w 0x102c597823100ea 0x28b409089051206 0x2a5c56a89131116 0x21241b3827500a2)) (q (w 0x1eec25b84b50966 0x44c08785b50112 0x1daa044c5cd022a 0xa9c0aac74b16de) (w 0x28b45448423165e 0x117c0898115021e 0x20742e688491056 0x23f41cd42758112))))))))) (q (q (q (q (q (q (q (q (w 0x2a2446180850562 0x96c3a583c308be 0xb5c2e6884906ce 0x20740898115021e) (w 0x21604482751056 0x1734424804907d1 0x15dc277819b03b2 0x12e42598089010a)) (q (w 0x27241b6408585ae 0x7d409980850fa6 0x21408a857703b2 0x76429787ba8113) (w 0x2a2422c836d046a 0x2c843a58479103a 0x20ac14d8af90c8e 0x7843cb87ba846b))) (q (q (w 0x148c41e84990ada 0x244c36f823502ba 0x12dc259808909ba 0x44c08780850fa6) (w 0x2262e68849022a 0x2edc40e83a308a9 0x126423c84591612 0x2ac21084dd1512)) (q (w 0xdac0b3821703b2 0x22402889c1107a 0x20ac25b84b90966 0x43c04287d30536) (w 0x173442481150226 0x21454b8838810b 0x15da042c4b3096a 0x1d2a044c11503ea)))) (q (q (q (w 0x2ac07787bb110e 0x85c316876b03c2 0x1444158a3106d6 0x934209831c846b) (w 0x3a4533876a84eb 0x15f21b3c82b01be 0x2442a5439b8122 0x1dac4bd801c8787)) (q (w 0xee408e826f0156 0x1f9c3c284a908be 0x44c3e9829b1056 0x2144208115021e) (w 0x37c07788f6803b 0x92c3dd411d9056 0x10c40fc823f0e96 0x91422885b907fe))) (q (q (w 0x4741378abd08b2 0x45441584b50972 0x21043e98af90c8e 0x160a08ec0850b9e) (w 0x7644ef874b01de 0x2ac4a580cf0f76 0xa6c41585cf023a 0x207404288410fa6)) (q (w 0x29ac1e3401d803a 0x1e14254852d06b2 0x21040e1882b0fce 0x10e43fd411d810a) (w 0x47441e88d50326 0x9bc576845f103a 0x1f4c41582d50966 0x21442088c30cee))))) (q (q (q (q (w 0xee208ec115021e 0x151c40e845f0d6e 0x3bc3a580df0536 0x24dc08e80e90ed6) (w 0x2be432386d3003a 0x43c4158ad50fa6 0xdb200ec1150226 0x1f4c042816182c2)) (q (w 0x1eec0f084b30226 0x12d42598a8311e2 0x124a0c9c01d0fa6 0xd9c27c8245072a) (w 0x4640f08199045a 0x12cc47884d30f76 0x1e1425a84a90972 0x230c47e801d0fce))) (q (q (w 0x161c233816d1092 0x20740e386331526 0x64c41e89ef08be 0x21442087d30536) (w 0x6e411a401d9056 0x64c41e801d00a2 0x1f4c14d80851082 0x2b54580811c803b)) (q (w 0x7641b5805111e2 0x136c0448577126e 0x191c369881d0ed6 0x27bc57c845f08de) (w 0x20ac25a84b90966 0x43c14d80851082 0x743e98113022a 0x15dc0ec81608113)))) (q (q (q (w 0x12cc00e8089107a 0x763e98113010a 0x20ac07780e902a9 0x12400e4089803a) (w 0x16e41a98848823b 0x12d425c8a2f0816 0x2241d082451056 0x214420811d00a2)) (q (w 0x15441c7814682ab 0x1e1425485c117ea 0x201c0dc882b0fce 0x2be436980890742) (w 0x214420811d00a2 0x2f24447408982aa 0x18b410384f906e2 0x1f9c3c284a9114e))) (q (q (w 0x119c04489371082 0x454089810f08d6 0x2a4c1b380851056 0x12dc2598bef107a) (w 0x207400e80851082 0x302044c82b08be 0x224028880701be 0x207400e80851082)) (q (w 0x20ac237876b08be 0xcc03880cc8113 0x4544c3823701ea 0x2dc16b82d50226) (w 0x20743b580890526 0x20ac22c845f08de 0x201c27e4033803a 0x1dac07482a713de)))))) (q (q (q (q (q (w 0x210441584b70966 0x226019801d010a 0x1ca4078839315c5 0x74019808914de) (w 0x7641580851082 0xfe2019cbd507f1 0x4ec24840858606 0x3061d087d88113)) (q (w 0x10fc51b83bb05b1 0x135c4df85d11156 0x248c571410f803a 0x1cbc418862d0cd6) (w 0x194434e87c1107e 0x217c2484113838e 0xc7c04441158e4e 0x2c2e8837b06fa))) (q (q (w 0xb6c241408988be 0x23405c83c4823b 0x13d401a413b81b2 0x7ac07e813a806b) (w 0x2f414c8041174a 0x18942f4806b002a 0x16430185ff0be2 0x614104830b07b2)) (q (w 0x26c04c822f028a 0x17cc3198b670c6a 0x1aa4042868d0ca2 0x1d44a7883507f2) (w 0x92c41487830746 0x18a200ac7b70e8e 0x18c41840418896 0x92c00480150b9a)))) (q (q (q (w 0x563a3808b0f6e 0x5600a808d0041 0x17441fc837d125d 0xe8c03a802112c2) (w 0x16604680150b9a 0x1a743df828b0e9d 0x1e2c089885280c7 0xbec4f680630fda)) (q (w 0xdf41dd82d91162 0x2bf445e4063803a 0xdf403183c112ce 0x1c416880cc80c7) (w 0xdc01a896701fa 0x6b42b981b1009a 0x18c028828701b2 0x24020801506f2))) (q (q (w 0xcf422680590016 0xefa01ac08b011a 0x1d12020c2d30662 0x1a7c49388e50112) (w 0xde41be89790022 0x2c0208035066e 0xe8c00a808d0042 0x11943ee40158116)) (q (w 0xdec03f8014806b 0x10042418020802b 0xe8c03a801505b6 0xf1421b833c802b) (w 0x234004810f09ae 0x10600588ab06f6 0x2394342894d0891 0x166416881f0e9a))))) (q (q (q (q (w 0x112411880950e89 0x1a2c1af890507f2 0x16409088c31226 0x14406f80d90156) (w 0x128c28f89bf035e 0x1661bd831f0746 0x84c0ec80951771 0x22c00a8011090e)) (q (w 0xe8c03a803300fe 0x2341df83c50042 0x18c22680d880c7 0xdec010804100b2) (w 0x24005808d00fe 0x5400880df00ea 0x107435c40158116 0x16c42d780108083))) (q (q (w 0x18e00e82d880b3 0x10b2035c01d022d 0x7423a4071803a 0x22600e8432810b) (w 0x228a04ac01d0949 0x745104099803a 0x6e00e801a8137 0xd5a05ec01d0df9)) (q (w 0x7453b40cd803a 0x44e00e8310821f 0x153a08bc01d0f25 0x740e9413b803a) (w 0x55600e826c828f 0x72a0b0c01d0319 0x744d7416d803a 0x63600e8204830b)))) (q (q (q (w 0x522091c01d0245 0x740024149803a 0x7600e85a8800b 0x12fa0c9c07b0635) (w 0x27bc453862d07ae 0x43c05841cb9526 0x30a058c11104c6 0x2eda061c2c5058e)) (q (w 0xb1c161805102ce 0x1eac5db410f8f8e 0x1fc20e9c2c70586 0xdbc02286f10b9a) (w 0xb0c16088c30cee 0x74c0d881d10e3e 0x1bc41788230808b 0x68c2e687f1049a))) (q (q (w 0x71c5db86330342 0x11402882c70586 0x13ec3f040458fbe 0x18cc46f81190e1a) (w 0xb0446181c70d16 0x5b444641a1858a 0x13643d282b682db 0x2f6c12681a1033e)) (q (w 0x1b243f887e511be 0x173432386eb0c66 0x2be40e38a51176e 0x11428282c70586) (w 0x2aec3f041a180a2 0x7c40b681a083a7 0x1c455d416d83b2 0x7ae51a87e48343))))))) (q (q (q (q (q (q (w 0x57429381f98fc6 0xb1416382c3176e 0x157c4b5416d82da 0x104c0e94205911a) (w 0x25d437585a70816 0x1f9412685810186 0x5b402285cd0fe2 0x141409b8286808b)) (q (w 0x274a022c045021e 0x12061c2c5058e 0x2002c43709ca 0x2464210400188be) (w 0x169c26c857f0aae 0x249c31986eb1326 0x93420983f70d1a 0xb042e687f10fca))) (q (q (w 0x1143f58437058a 0x140fc416d8fc2 0x1fac16282c302da 0xf6c3f84005808a) (w 0xb1416380050b9a 0xb1416383da800b 0x5b651a87e2808b 0xb1416180830a26)) (q (w 0x1f94211873f0816 0x2e4a0e9c5cd0fe2 0x1c7a0fcc2c50586 0x15840308147070e) (w 0x147c28c87df012e 0x113c4f4830f08c6 0x11640428473062a 0xb0c16088fb016e)))) (q (q (q (w 0x25ec39f4061877a 0xa6c45380ef016a 0x28d43f180610f8e 0xf543af82c50586) (w 0x1863f285cd03a6 0x28d43f183bd01cd 0xb1416180610946 0x2f5a030c7e50b9a)) (q (w 0x11403087e10826 0x17343f887e5049a 0x1600282c50582 0xb1416180a30891) (w 0xb1c16089ba808b 0x2162f1888a80c3 0x143f682c70586 0x1f7c05c81848147))) (q (q (w 0x1f940fc88630fc6 0x222c461890306be 0x143f682c30582 0x372051c0a30fd6) (w 0x60c38340b781a2 0x51e21b832e81cf 0x3520e9cbc110c5 0x218c3f240d582ba)) (q (w 0xb04445890303f3 0x143f682078586 0x1f1c5d480c28413 0x2c0c0b640c38146) (w 0x27dc03087e9086e 0x1e5416282c31226 0x1fac06182090fbe 0x13ea030c0a3021e))))) (q (q (q (q (w 0x1f92051c2c50582 0x22ac038406180c2 0x112087cabb05e6 0x230c241835f00ea) (w 0x1f843f182c50582 0x1d424140458036 0x1f8416282c101ba 0x37c337416d8036)) (q (w 0x1d426480db0452 0x71c24189f70ca2 0x2e43af87c71226 0xb04022816d016a) (w 0x1f843f482c5058e 0x81c3ef40458036 0x11600287ed008a 0x15c2042c0850fd5))) (q (q (w 0xb9c030416d9752 0x11602280c3086e 0xb0402281f90fbd 0x19dc00287ed0586) (w 0xb1c16180851186 0x10ea002c0050fda 0xb045eb4045877a 0xb040e94061858a)) (q (w 0x5c3f840858586 0x1f9448989250146 0x2143ef80050f5e 0x2163f687e10fca) (w 0x102c39f80ef0a11 0xb0c16084d50ad2 0x30e3f680850fca 0x1fc4567843b0fd1)))) (q (q (q (w 0x218c33989f70186 0x1ebc16382c30582 0xef43f687e5000a 0x49c3ef40c3810a) (w 0x1ebc04283bd0186 0x9141ea4085800a 0x2d42058ac30ebe 0x23c08985130812)) (q (w 0x1f9400287af077a 0x49e05c818e8187 0x184c4c7821f0ebd 0xa6c590873f14b2) (w 0x1a7c04581270f8e 0x28c34689270ca2 0x1ebc3f285cd0fe2 0x21406187e1000a))) (q (q (w 0x28e0408612810b 0x1f8c16282c303d5 0x15c2034085810a 0x30e26089fd001a) (w 0x23c04280b50166 0x1ebc46e80050f5e 0x283c3d74127800a 0x10541fb41d3800a)) (q (w 0x3d4461873f0d16 0x1f8416282c103a6 0x5b2093c7e5024e 0x76404282c5058e) (w 0x1cfc0408705010b 0x18420984150fe2 0x229a030c0050f5e 0x21411f8245054e)))))) (q (q (q (q (q (w 0x3a403087e1011e 0x143d781270ebe 0x99c03540058fca 0x2fb447940618162) (w 0x15cc04b806a810b 0x1822058c1770632 0x19744bc83550726 0x1f02093caf90d3e)) (q (w 0x2ab20b6c3a10c4e 0x2eea0e9c74700f6 0x177a09fc0f1027e 0x229c12b81b303fe) (w 0x92c4948243155a 0x133a0f5c00501de 0x38433741f9886e 0x3ae075827281c3))) (q (q (w 0x7fe49a88971069 0x209c3da824d112d 0xc7c55881ff0002 0x136404a853d0916) (w 0xe8c1de85b308f6 0x11ec0f684090272 0xbe4174840b031a 0x2d243ec40018a62)) (q (w 0x229a04ac7c110b6 0x2be43238a2915ee 0x1401e83f483ff 0x130c17f85a2840f) (w 0xe8c214420989c2 0x1104242836e843f 0x8d607a83b28453 0x8de0ec857f0841)))) (q (q (q (w 0x109c2248ae90d1d 0x1e1a121c00504ba 0x97607f810513b2 0x1822131c153101d) (w 0x99e45e8953070e 0x1bb2136cc051009 0xbe40f64273800a 0x28d2000c0010012)) (q (w 0x20c44118009864e 0x10241d1800110a6 0x200215bc2f9011a 0x2f604682b7017a) (w 0x2da215bc6c509d1 0xff2160c83106aa 0x123a115c89d0456 0x3aa071c8c101c6))) (q (q (w 0xd5407140eb8496 0x4840c940e39062 0xb16002840e8587 0x183a163c0050bb9) (w 0x1449c42d1800a 0xb5e002865e85ab 0x175216cc00507e9 0x1430642e9800a)) (q (w 0xb2600282c885e3 0x2562179c0050dc9 0x1433f42f9800a 0xbfe002861885f7) (w 0x270a181c005078d 0x14236430b800a 0xc4600285f4861f 0x2dfa18ac0050b85))))) (q (q (q (q (w 0x145e4431b800a 0xcc60028342864f 0x61a0ccc0050331 0x141004187800a) (w 0xcf600289228403 0x8c2002c00506b9 0x2dc41a1c1c70c66 0x1421a9c7c100a2)) (q (w 0x2dbc545435792e6 0x2f0a1aec83116e6 0x208c32e822906ca 0x19dc400835d1062) (w 0xbd443288c306be 0x101c20282db0746 0xbd632e88228453 0x102c1ae883110ca))) (q (q (w 0x220419242298452 0x2f43a8824b06a6 0x1d443280870016 0xd8401387c10452) (w 0x7ac0418750817b 0x208c3c5883f1062 0x1f04114807510ca 0x2f4400804900a2)) (q (w 0x1c6a024c229011e 0x1f043df87ad0026 0x20e23789068027 0x1efc3eb8b4910ad) (w 0x8a61be8ae2817b 0x229a1aec28700a1 0xc3419343658526 0xbc603e83f105e2)))) (q (q (q (w 0x9342d38567045d 0xd9e3338050845f 0xae413e82450475 0x9040a7806a8477) (w 0x4cc31f86b5035a 0x22c09988b30482 0x266048809886df 0xe5613d802304f9)) (q (w 0x23f41fc89ab091d 0xee6323864f124e 0xeca1dfc4370a01 0x61c31643c191fa) (w 0x2e743e04187854e 0x80c184851c878b 0x1a7c15d82bd177e 0x1ff439e43c78c8e))) (q (q (w 0x16921ebc7dd1582 0x62c1e343d98a1a 0x175a0c5c5550aa6 0x5942b682d90962) (w 0xf6e08081e102be 0x18ec0af81650615 0xc2e0e385e504fa 0x8c21f4c1070461)) (q (w 0x46411943f18c36 0xbbe177806287eb 0x142084c2ff0211 0x15c20443ff931a) (w 0x53c0b04057880e 0x252a0a7c1ad035e 0x28940314161968e 0xa6c0dc859c835b)))))))) (q (q (q (q (q (q (w 0xb2e16580508803 0x1c4a207c29b042d 0x744028441d8b02 0xd0e125834283a3) (w 0xe62211c0f70da9 0x9ea1ccc96b05ee 0x175c2d0815f044a 0x92412382b1040e)) (q (w 0x29645a844278c3e 0xbf4249442d96a6 0x11ac181832707f6 0x8c0128bb685fb) (w 0x9618c80508047 0x98a0b8c17100a1 0x4ac028431985c6 0x10ce14d83168257))) (q (q (w 0x8cc1adc1d906b5 0x1ef221cc1210d22 0x10ee3d887b5119a 0x142220c2970575) (w 0x2c4028406580ca 0x249411783f88163 0x2e02117c877120a 0x46411844498536)) (q (w 0x113e5fb80508897 0xb5222ac9c700a1 0x119c1c181410cf6 0x223c4928903061a) (w 0xb56489888b145e 0x24942b18b1b0fe9 0xc3621d891300f6 0x10ee0f083ab0f99)))) (q (q (q (w 0x208a0a1c2af0285 0x23343d9427584ea 0x265c1e2857a855f 0x50c55e446394a2) (w 0x243457c86470752 0x119e302846594a2 0x72a236cb330a71 0x20c441784738536)) (q (w 0xd4223ac7831052 0x1c0c3e0426984d2 0x1ec43d6875b0f7e 0x6660c8819886a3) (w 0x121e45682911009 0x1ac2092c53b0249 0xe02245c49f058e 0x22bc42344a58362))) (q (q (w 0x38612d80e08953 0xf6212dc24504d5 0xa6c4de426b854a 0x2d243d843d98f8a) (w 0x28b2259c7c9100a 0x2ed225ac7dd15a2 0x25aa25bc7cf1666 0x2aec59944b9873e)) (q (w 0x2aec01044bf8816 0x2b4418e87ce899f 0x134e25f831d8fba 0xf1e1c283c70aa9) (w 0x154225fc4bf0cb9 0x1f6226dc4ad095e 0x11ac24844d389a6 0xc6c198437f86fe))))) (q (q (q (q (w 0xdfc12985df0637 0x2d1c2378a8884a7 0x1bc43ee44dd8eba 0x107c151826a89c3) (w 0x2be425a88a70dd6 0x1f742c08ad10ef6 0x9ae3d687cf09c2 0x191c22086d3078d)) (q (w 0x110649a88a6878f 0xefa270c6051001 0x2ccc25a43bb8776 0xa44243885a877f) (w 0x13be1938330890f 0x13d625684af14f5 0x11f416b841b0661 0x2bbc2cf42d786fe))) (q (q (w 0x171c1a382f28663 0x1bec14d8ae3178e 0xa7c2ef434795f2 0x143444b429f85e6) (w 0x3fc0d2878a85e7 0x5fe0bf881889f3 0xc5209fc1c5027d 0x2f0c32e841b083e)) (q (w 0xc5657c86fb08be 0x58e0b185330a21 0x1c6412081ef029d 0x24602880910266) (w 0x142099c1ef15cd 0x102c26a414f8f2e 0xec415541ef977e 0xb1e16382d68557)))) (q (q (q (w 0xec625884af0b89 0x106e223862b0b91 0x1f3220fc1c30579 0x2e443e444d59786) (w 0x107e124841e89f7 0x2a4c55e84d915e5 0x135227ec29b1202 0x233c22944d589f6)) (q (w 0x7b4005892088a7 0x1192280c1390aae 0x62c31645099076 0x1e220c5caf90da6) (w 0xfce080810507e6 0x124e2498bb516b9 0x101420383b705dd 0x1ce08c807285df))) (q (q (w 0x18a0c6c2e50319 0xb9621b83bb09ca 0xede25684ab0989 0xb22107c20f06f5) (w 0xc7c2f343bb8716 0x416082848a8a23 0x7760ee829d06d5 0xfe01f82e90bd5)) (q (w 0xa763e784bf0f99 0xc52143c87f050d 0xbb45b842e98b02 0x12dc3e6431596d6) (w 0x1c7417687d88917 0xdf44b542ed8f9a 0xb8c27a80c6896f 0x10442068385115a)))))) (q (q (q (q (q (w 0x12fe4658750818f 0x124a28ccac10a71 0x124e24386210826 0x7be0f780c70041) (w 0x1a4401e8af50209 0x71c31985050242 0x36a01ec91313ee 0x2fb4148410581a2)) (q (w 0x2b43b8451d900a 0x2b8c45684fb16ba 0x230c47e835f10c2 0x2be437d81c70bca) (w 0x1abc24e8bb6815b 0xb5417f836305c6 0x11f460284130522 0x21b216ac8c311fa))) (q (q (w 0x2f321b1c40b1576 0x1f6438e875d0726 0x14be24d85708a47 0x99e4a982670bf1) (w 0x14c63ae8ac11509 0x1c743e48ac101d9 0x3b43b045338e7a 0x3b639a8717165a)) (q (w 0x14ee4728b8f0e81 0x1d743e483871799 0x11bc554453d8e3a 0xd8c4b040ed81da) (w 0xe601c873286c7 0x11be3ee865b104d 0xb1451682270739 0xf842b7849b0d5e)))) (q (q (q (w 0x1f743e6858107be 0x89e461868b0fb2 0x1420b9c17300a1 0x4dc028417782ee) (w 0x4a60948050826f 0x5ea0bcc19d02f1 0x6bc028417b833a 0x4d609a8050835f)) (q (w 0x1420e6c1cd00a1 0x276c02841c98392 0xe760ce8540858b 0x176a1efc66300a1) (w 0xd3402843e1833a 0x15064598050869b 0x14204ec09d00a1 0x6744e0454f90ea))) (q (q (w 0x79e0f380508aa3 0x15322a9c19d1605 0x4ec028454d833a 0x15602a80508277) (w 0x1422afc19d0d2d 0x223402845618e02 0x15be46d80508acf 0x142130c26100a1)) (q (w 0x67410a457390f6 0x115e22b8050842b 0x1420adc19d02b5 0x52402844bd897a) (w 0x5660ac80508293 0x1421d2c3a500a1 0x65402845779102 0xf961f28050832b))))) (q (q (q (q (w 0x14200ec01d00a1 0x23a402842e785ce 0x15f62c780508af7 0xd4a102c20500a1) (w 0x9a4028419d833a 0xd4e1b7805084d3 0x142143c28700a1 0xe6c028420f841e)) (q (w 0xdbe50689ba80a3 0x10da1cdc4150b5d 0x133a2c1c4971456 0x1ca267c40b082a) (w 0xf6c13d407385b6 0x15fc10f83f88b1f 0x2abc504807b03b2 0x2be437580211022))) (q (q (w 0x87e3a788c30d16 0x2de21fcc6b71295 0x4641ab4591801a 0x71c31986f90db6) (w 0xd5c34a899e86af 0x168e46582128b3f 0x12922d4c0df01de 0x2d40c245ad82ba)) (q (w 0x884052888e8b5f 0xde4091806b06fa 0x237c0ec800d0252 0xffc34a811904e2) (w 0x18cc1498b4716f2 0x1bc40e388a70362 0x29612685cf0446 0x2d1c33484230915)))) (q (q (q (w 0x2be4453839f0d3e 0x2942ba86990e3a 0x2cca052c24d0b9e 0x138c38e88970846) (w 0x2d1c16b81fd0382 0x1bc457c88a70d3e 0x1dec3e887d50f92 0x108c3954123849a)) (q (w 0x70612685748253 0x1f3a052c0a50246 0x29612680a50aea 0x1d4091ca950615) (w 0x71c31981210462 0x9340fec59d036a 0x196448a81408443 0x14340348301060e))) (w 0x162c0d982210f0e 0x167434584ad0b12 0x230c44b8a2d1132 0x9c614d824d0826)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,129208120172658),(1,1277980),(2,6368924221690545846916723656425482),(4,481938492550168655),(8,1490998),(9,594281947880438517480640921632),(10,14161666199),(11,16711803063),(12,1080966171593138208),(13,1761487),(14,128105185640494),(16,1753174),(17,58830448975883),(18,129205167005742),(19,102816619053134),(20,8523359635189950996526),(21,136903627808882),(22,175929981050912),(23,14315123789751940145186),(24,11409432625),(25,48384350765078),(26,104581233963612967367802962),(27,131953543487632),(28,30511612167709800151641673470340260763679257591842),(30,581866276650408881920485548079),(31,351299463840661514),(32,69520835506133846121111594),(33,8855495625550381531290),(34,1040451924875731058),(35,1414162722278776874),(36,1080982120619196528),(39,136355549880457),(40,968376186747904046),(41,119859250987164),(42,1121523315976249390),(43,981902929555538035),(44,74961444416261848979669079),(45,1441184319908610073),(48,136901748514988),(49,14228750536),(50,1117024664487215150),(52,14905419600110645796898),(53,12081004712),(54,65288783476248604570755208),(55,117661637238967),(56,136903762043084),(57,8522940745992001486887),(65,4280081507253578104861),(66,4868318108999924337143904681443375),(68,136903761952921),(72,118209781841966),(73,704545),(74,96723216235197071279128608),(75,102816485294234),(76,14430101687),(77,118211191816345),(78,11812397102),(80,7969808679346279465096),(81,120408805449881),(82,74962071821751829318262816),(84,75264487744112170787610739),(86,4868318109000071929116391029465120),(88,129205166882862),(91,15503999130),(94,96723216208175473514856480),(95,64683139704580399163506713),(96,8855274856800871374880),(97,8043748792324112695411),(98,7342826558471408607628545842045024),(99,4103816289599820338179000673535831432927764512),(100,8707921672962785788108),(101,129206509478033),(102,120410416431258),(103,32989308665882),(104,15503999127),(105,10738679831),(106,129207784546347),(112,1441218405171699737),(113,106394327545145124940087408),(114,10470162465),(115,2150183024433192946639856491315210),(117,1441182120482643985),(118,871584748658485024020568481824),(125,32438948864047),(130,15503999136),(131,1035927976296177703),(132,247617327739620395210714185762),(133,34155733468823775514845216),(135,136904701567183),(137,986406526230118514),(138,12987489691780497276944),(139,986399382491603098),(142,109407246106646),(143,13208413748962376736809),(145,396186150979176299720608178216),(146,421967084667289578646179748031015021772834),(147,4868318111416669135699943640195104),(148,1035946122332127248),(149,1121523314097201198),(150,8338910223695779127410),(151,58827831918639),(152,127008761258153),(153,824258247879999602),(154,127005875298350),(155,15503515694),(157,6936818037214422122542),(159,508960090381287441),(160,846853145309220565352855535686),(161,6368961373795883984928796530057262),(163,8855495628301308387442),(164,824256050064703534),(167,128655344197678),(168,8634062633025789968498),(169,1035911484024758359),(170,136901614207129),(171,9150666051479267647654),(172,1040455771018387502),(173,1080943079164600352),(176,6862891420187701469210),(177,1630361895557357613),(181,544998783004925981),(182,594266230589977039943995088928),(183,747805852612901954708832616486),(184,102815948431406),(185,129204227498030),(187,129205167022126),(188,102266125508655),(189,128654404575279),(190,1080977169931173935),(191,8634058124470977789978),(192,52174349017582079009859655311515041832),(194,129207314800794),(195,3689785682599610654746),(196,481935193277063238),(197,2434168957718266375670545084858400),(198,9150643533480527052914),(199,842273745968218226),(200,2434171436923296868801944423374882),(201,11437526309087280939033),(202,9150517408498549981230),(204,19940732411275648207664597181636444194),(205,9003029041347177382002),(206,72544035498868365467181078),(208,1121523315238363340),(210,1360149213027319846),(211,10335256624),(212,517976086736068650),(213,62678270173213),(214,968390482211733654),(215,11409866798),(221,10469769277),(224,66524413354016),(227,432),(228,97318390079534),(229,297140067983796383705364447264),(230,97318121644078),(231,12618036865563303231567),(232,132503030603822),(233,5608242591804445614130),(234,1116992772810154000),(238,517972784979550255),(243,9187537021624724111406),(244,2312442299146564760276648040136722),(245,2028481148238765635688335702958102),(246,1058472919313989746),(247,33618463044419340643590562003483323048448003530784),(248,102816485367922),(249,102816619585650),(251,100067639189619),(252,9150643533478043730034),(254,396171946100795827827872555055),(255,9150666024530091565088),(256,299611716231585561064742584337),(258,132506654990382),(259,1751943688910815250),(260,113652235457531251960594505),(261,6369290704535133238451958136061979),(262,6369444173129812637842476311650351),(263,113813010858030),(264,10336018577),(265,10200817688),(266,1080943079433035808),(267,481918149437284378),(268,871582331249567630537861496864),(269,12415631392),(271,579420621525262547955529220151),(272,396177386377844702636468002863),(275,337599989247470345283061521753244340535351),(276,114905475416096),(277,6936868843000473018281953585455155),(279,127243907144467899847467030),(282,7140022261010493788720833726439456),(283,124252666609715),(284,986405979695562867),(285,6491148554827686996450446789574682),(286,96761050259502),(289,31606311088121586793787633676173307886568757985298),(297,58488060295680909584238072413102014489),(299,25841274978329),(301,102266997800992),(302,1612415116274950179),(304,132506654679086),(305,1035945572240769113),(307,529900602249921688371410427936),(308,1121523313090437166),(309,614074481251293514973510582304),(310,74961001311562375147143200),(311,508960090381312032),(312,4665350386226594070107875560579119),(313,2028456387322359838346022978994186),(314,594277109778700493727029714976),(316,986405979695833203),(319,1116992773346951200),(320,3579078221850168655904),(321,517946396431958042),(322,1085496717980688557),(323,128655344009262),(325,30239791251481),(328,12987052816778924843040),(334,74961924193767593347596320),(335,37363872909213406456434423825222731411863135125538),(336,1117012560395837527),(341,871580820129416288927610495008),(342,4464621025927287398432),(343,4421921855087796122036992874258511),(345,8855256894083166822423),(347,15053047625036465766440),(352,106394327527096638616862799),(353,93696215596118192817561625),(354,11409891374),(355,7139707792201619565775051468980234),(356,7707612789455434058513330266013768),(357,132502292406318),(359,119859250954336),(360,1824012830304206920),(362,20106885895891063999733878431341166624),(363,123323420653510604347793440),(364,213857293451274),(366,14429937710),(367,1058472919582457970),(368,12282290222),(370,596758131850837812301245366386),(371,127008761307182),(372,299616250256924056167893393440),(373,277331515939561726010775109666),(374,871582331249702756118868475936),(375,8523382169133892862102),(376,454633859523945113938808465196839636058135),(377,20106845318688828603590038584048320546),(378,8855419001678512980000),(380,34156176172663297475412002),(381,299613227610234533879222730786),(382,8276094731444385803449840840212502),(383,1824012831176761416),(385,1837523630058872904),(390,569518312129322200471960215577),(391,15052993577442286829597),(392,517245814935963457858698758852144938737698),(393,544988887400505424),(394,58490900162348604317835842496829382688),(395,32989040082969),(396,69521130518900802700566599),(397,1010265461218782099026634604569),(398,74960263824619689279438880),(402,128657491878086),(403,15052993577442018517068),(405,326707298047872376391848894166147005079584),(406,1116993322633592860),(407,1080993118353580239),(408,34348054017426506419979866338128772192913794408502),(409,132505044304017),(412,8670987648019868508330),(413,1053962723422486682),(414,30226724577590380878692386),(416,1630361895557537869),(417,30239120105494),(418,508960089508675613),(419,2434171432087003222482622276337696),(420,12618117929805699014681),(421,277331515939638287204440408098),(422,8670987648019868377134),(423,1067473522573025395),(424,4868357723081329178405716147748896),(425,15772082222),(426,1080981568514555993),(427,4243016880121228673056),(428,1012669108237898796818969673760),(429,6644457523),(430,128655344058414),(431,3514715),(433,1117006517242740825),(434,12684034080),(435,12282363950),(437,481918149437308975),(438,3959832618),(439,886436100600840842330862182447),(440,15089945614031377539106),(441,1666451723256750181),(447,1585320400450592800),(448,11812552750),(452,131955220938833),(458,1414163272303001611),(459,127558852665510),(460,1053969321029132433),(461,74961444114490435496763417),(462,8670987640872774352943),(464,62126165450784),(466,132506655146030),(467,517967839459205205),(468,3959816224),(470,1121520564580032626),(472,25502195772),(473,871584748658485019619367772192),(474,12470512453668838203410),(475,196819494412326),(476,794823699591872109683300106262),(477,517249138452237740112278799983782725820488),(478,120410953375858),(479,9150548933146991026234),(480,1062227514708433581953832902688),(481,981902930159788147),(482,8855274924974552252467),(483,68457675951880885720917219554778955808),(484,684594975807381527),(487,1657386792460754961),(488,72544183180948030882267184),(490,53332219985949),(491,5030498141343689653481935330533408),(492,94909827244530060749135898),(493,61479127524810860449049741262502297618),(494,8634062632476034154611),(495,1022419931562860590),(496,1058470170803519535),(497,50583642456090),(498,4243016879570868772890),(499,11806425144171730042905),(500,767592344306610830799523930134),(501,12282232985),(504,1364621477110136854),(505,15704399907),(506,1396207697397170198),(507,1540279456911474758),(508,720639166324891703),(509,1540279456911376406),(510,1540278906820018198),(512,62126366851119),(519,58827831894042),(525,940939010611021051510731014170),(526,1711434386572673083),(527,1441214006856851488),(528,134155586650226),(529,14429692049),(530,134155586912370),(531,589421233734336549391709442841101262397458),(532,134154512908402),(533,96723215838844014482128951),(534,15704342561),(535,1062978719843835950),(537,32439284269081),(538,1253409),(539,129208120270962),(540,7261870192064704909931283600498710),(541,65893319875754501448589363),(543,15705333875),(544,1116992769588953120),(545,262473513392659557448776220682),(546,12765664863547799822362),(547,1558296054712582170),(548,11806956639300933345312),(549,1396207697464320022),(551,1040433780786307118),(553,8855495625552529277082),(554,12349530158),(555,129205972459566),(557,15436898419),(558,1017933926604423282),(561,4868357730336064831845895062315120),(562,34760528474056617219178528),(563,34760786755517787174002720),(566,74962256217145971854229536),(567,7708172398804647650946117236842525),(569,297140067983796383705297338400),(570,72544182793598880442703904),(571,842273746773524594),(572,63778184716348),(573,1058473471284658290),(574,12987052816778052313120),(575,8670987648570161209459),(576,61146921975065661993044060364001869858),(577,47834259308566),(579,871584749913088770774127009824),(581,106394622693050306305409056),(582,1585320401323098192),(583,1585320401323098144),(584,1585320401323032608),(585,871584749913142873893374713888),(586,128657491878055),(589,194620672491619),(590,194621209362531),(591,194621209395299),(592,127006076756083),(593,15705358563),(594,11408908334),(595,8338914727845095194738),(596,206724829847640),(601,96723216082074683948253216),(602,9150422830153904881722),(603,15503843409),(604,132506654990481),(606,1053962173465051182),(607,131952133668888),(608,837770147146154099),(611,75263971167721363864731762),(614,1017933376915914866),(615,1040445319886348313),(616,129208187412594),(617,614090803558053603543922196512),(618,72543592885137672176615456),(621,202317723639856),(622,6862891423489994793018),(624,8855364939788736389152),(626,1085496717980950733),(627,131957033476273),(628,13282160193960348811304),(629,13282196222757367775272),(630,891425031574052344718489354278),(631,1010265461218782103424882802720),(634,1657386792058101839),(636,1360219032015683619),(637,8855364999164914704442),(638,792356888744416792031225405472),(639,1121511768487010418),(640,1121525515335164018),(641,6567554351181762887706),(643,101167351930931),(644,70726403676006759702839328),(645,126037084249176273226006554),(646,277330306866150144393750085666),(647,8670816494190054449266),(648,914293953456300074),(649,986407080079573106),(650,1121520564311597170),(652,614090802635621805568867909664),(654,871584749101432031530571120672),(657,72542412068313883652603936),(659,120409074057386),(660,9150566931048329642044),(663,111838699127129623132520498),(664,74960263707547540048527392),(665,74961001712418480406143034),(668,8855364999164310536224),(669,56829162284100301369451494536578220087),(670,62266542601589535667601440),(671,896318592710262899),(672,129205166981166),(673,131957301805228),(675,14698127513),(677,981902930159517811),(678,8670956116773820063791),(679,11812544558),(680,8707921672960638025775),(681,8670987648569691291695),(683,1058473471284396146),(686,126037084249175721389563930),(687,1053945129088532527),(688,127008761372718),(689,517963990832963606),(690,842273197286178931),(691,15503589422),(692,1121516718168154226),(695,127558852730926),(697,15503540270),(698,3959881760),(699,129205166858286),(700,109413957820530),(701,132503701921838),(702,1085481321462112302),(705,916146661986501892092209881143),(706,108211921663782136115421222),(710,13724918087124272185396),(711,4126065275490658244014179815101666049476853778),(712,13356105774),(713,102265050841121),(714,96723215992000490632904736),(715,106393515870362343802937424),(717,981870487116668955),(718,4026990640),(719,74959193611692550062981152),(720,7870322672225898957079418149060642),(721,10737688600),(724,794657),(726,3288711211),(727,129207314800797),(733,129206173704365),(734,111829881547431942942285874),(741,481917599413043247),(744,13960339607),(747,14315123789751604543522),(748,2312442301262406305528384630046738),(751,15089887040847405711394),(752,118761685827751),(754,3547451),(755,517972787932512298),(758,8855401038963023216698),(759,2029358041783033077782),(763,3350811),(764,963883580156223566),(767,14499591230488700059682),(768,14647165183078376472610),(769,14794739135668052885538),(770,62126366777376),(771,3187043),(773,32438747373585),(776,1116992773615460380),(777,120407060586646),(778,544961395582771217),(779,3350827),(782,1441218403963764753),(783,3547439),(784,136354072559709),(785,819738704729604143),(790,4026925088),(793,3547447),(794,1441218405239021600),(795,3350841),(797,32989308600346),(798,11031603344631304355874),(800,594277112915047836308685979664),(802,8486150848334338334799),(808,3547457),(809,3252585),(810,1842027227269890082),(812,3318099),(814,53332421574688),(820,129207314809039),(822,945838393240854617),(823,1441184320109936669),(827,3514703),(830,1761434),(832,113260167282749),(837,3514711),(840,108202661326189092844003375),(841,129208120205519),(842,1286297),(844,30789479956497),(846,62129588273200),(848,871584749101432061770966245408),(859,1310747),(860,26391433527334),(867,941366128016760879),(868,3416427),(869,3481963),(875,15503843530),(877,3758489632),(879,3449203),(884,1630368),(887,968376736571383963),(888,66524144861216),(892,11437499272096421175334),(901,36574286124867380379582496),(903,100615380738099),(904,1058466873409683661),(913,65894057930196371574030368),(972,1080977167783157777),(973,136351656902713),(977,277330306866150144393750110242),(979,120409141239978),(997,963872582959571002),(1017,1499169),(1027,62126433886240),(1028,96723215973965194959642656),(1035,13577312604388260962351),(1071,981863890114289680),(1079,3221487645),(1080,1117024659184681049),(1089,36574286124865180886564896),(1090,14631010397),(1091,100615851294873),(1093,424),(1095,53332220182560),(1096,11806997156854105505824),(1098,594245071879327059109264850984),(1099,66527433523256),(1100,66528238829624),(1101,3481959),(1103,34155733486838174024327200),(1107,4026990624),(1110,12987016787981905813536),(1115,11142297321521979711530),(1118,7895909108658951815200),(1119,1441214006924009504),(1120,8855419025868775497821),(1121,428),(1122,1080949679992578107),(1123,6862837367098044964922),(1125,1310873),(1126,4243215057748501389391),(1134,14429905050),(1137,175925820325936),(1138,12618009843415447429145),(1141,1585320400987529296),(1142,131957099700320),(1146,14429692057),(1148,11806997156850347401248),(1150,3514721),(1153,3481935),(1154,3449143),(1156,3383643),(1159,1711434386572542012),(1160,8523382168583667310797),(1161,420),(1162,544988887333396560),(1166,3383607),(1170,3449175),(1172,53330005327897),(1173,544997681010171936),(1174,1117010367546597430),(1177,136345884762167),(1178,136351656443961),(1181,3579082729847909646368),(1182,14698373270),(1184,118209782194321),(1185,1117024664621293736),(1187,117657945710681),(1189,517946946456313882),(1191,136349643120727),(1194,1053968764360220768),(1199,3481969),(1200,136353804386393),(1201,7896134288640320413774),(1202,131957301846188),(1205,15503851727),(1206,14698127510),(1207,1053925882802675799),(1208,120410080493651),(1212,106393515591103980252037152),(1214,136351858475181),(1216,8486484158686758821927),(1225,13872496536165609562167),(1230,8855364996965891448886),(1231,136349642858551),(1232,2213875032012305465370),(1233,517967289569173578),(1234,481935743771099215),(1235,32438814482449),(1238,120960977617083),(1240,7600761199081552486428),(1244,1261591),(1245,13208332681418425950255),(1247,129207314800838),(1258,34154183771167204275593238),(1262,109411734719758510718410799),(1267,84122707042331),(1270,131951059410991),(1271,62129588371516),(1272,1368218),(1274,1657386792460615728),(1275,3449191),(1277,968389380955103382),(1285,8855491117553982111786),(1287,1499296),(1289,1116994972370288697),(1291,8486186851289478258712),(1299,995408229403074696),(1300,1441214007192444960),(1302,66528171720760),(1303,53332488683552),(1304,53330273763357),(1305,1117012562409136157),(1308,1630361895557636173),(1309,175925618802717),(1310,120409141239986),(1312,1630365194696540234),(1313,15503917271),(1317,118209782366265),(1318,1116992770998689846),(1320,416),(1323,10268885137),(1324,1253521),(1328,1657386792527921199),(1329,1499290),(1330,14698373303),(1331,14698152093),(1332,1053962166686457949),(1333,13577312604388663763017),(1334,12550668445),(1335,12550643857),(1337,14429659281),(1338,14698127505),(1340,9150639005135377129515),(1343,8855491099955487432747),(1346,53332219789341),(1348,66528171753532),(1352,1630362),(1355,15571149026),(1356,11437499272096421175318),(1358,8855473096552094556231),(1359,972895730301067417),(1360,1761313),(1362,10335993889),(1363,1049465722005741770),(1365,1261601),(1366,30790016974870),(1367,544983387359035417),(1371,4464621021529240764433),(1374,175925820325920),(1376,9150422813660022513722),(1378,1116978477548707933),(1381,6862873409089941487648),(1384,1116994974383554617),(1387,927827291655610446),(1388,9150620988537844391975),(1389,1080949679992873053),(1391,1261721),(1393,53332488618016),(1394,2908499),(1397,8080511660134721077297),(1398,175925820260384),(1402,11437373171306787553299),(1403,1117024661197946937),(1404,413),(1406,10537353361),(1407,508960090113040416),(1408,14698127393),(1412,63779392733266),(1417,130306826453197),(1418,63779258589276),(1419,9150666037728257966112),(1426,7896044216647773003834),(1428,15503655095),(1429,1117005966950203439),(1430,1116978479696125980),(1432,1117024663345430617),(1433,1117010367815032890),(1437,353),(1438,10201727009),(1443,12483526717),(1444,1441218405171912736),(1447,981863890114265121),(1450,12482723873),(1451,1441218405171724313),(1453,10537279515),(1454,8855419053355559501905),(1455,12282208401),(1456,856720401243413320762238025787),(1457,981870487184031777),(1462,968376184734171152),(1464,8855473083357954695207),(1468,11812519982),(1473,15200626076826045120544),(1474,12986944727088460570656),(1476,85771571142672),(1478,1441214006319906845),(1483,517964540790104090),(1487,100062001045529),(1488,9150404799263056519191),(1489,103367400792108542871592982),(1490,11806753962473153822752),(1491,30789479899153),(1496,11806974655894640771104),(1497,311),(1498,1585320401255989280),(1499,58830449360938),(1500,83016886444082),(1502,2312442300355490579888528234397719),(1503,12987016787981637378080),(1505,53332421509152),(1507,7248511035),(1509,12986944724889504055321),(1510,53331682918429),(1511,463919145969901590),(1513,56826525286097205461726660409856114698),(1519,981868287690743863),(1520,8670956117323575574586),(1522,11140997169),(1523,508965588275159088),(1524,66194370657973198062354454),(1525,1657386792460615727),(1526,981897974974750798),(1528,72543445311166390802784337),(1534,136349106503713),(1535,702645112874147868),(1536,10470228001),(1537,8634112156672665083962),(1538,544988887064903712),(1539,14698020897),(1540,62129386946608),(1543,126454307012669)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568065 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xed2185c5a90149 0x127c03e83cd15ca 0x1a441fd83f70b4e 0x247444d868b0dd6) (w 0x1fda1dac62f0c62 0x251c5e781d10afa 0x2a8421a83c9167a 0xa6c110882d0126)) (q (w 0xc2c3e78829105a 0x2962e780a501be 0x3d4110c0bb0cf9 0x8404685131196) (w 0x211c282840b08ca 0x20d42d48575133e 0x422185c0a50fba 0x223c51781bd0722))) (q (q (w 0x29cc399830b0752 0x15d44cf8249048e 0x1f74423878f0042 0x42605288350b52) (w 0x11941a386951589 0x104442388350a0a 0x209a185c835081a 0x2a1432e87750a8e)) (q (w 0x267c123830b068f 0x20d42d481090aea 0x3ea084c0a50fba 0x1afc276849f03c2) (w 0x16840d986070bfe 0x229c1d48249048e 0x187c14d88470f1e 0x3ee48989f7038e)))) (q (q (q (w 0x167403a81b50245 0x48e0e386330462 0x109c35c8165007d 0x3c457a8123056a) (w 0x179407d80df0126 0x42456c81c70c66 0x1e3c42388510536 0x151405287dd106a)) (q (w 0x29628282230b9e 0x1cf207dc2370459 0x8c403a807b14ae 0x7145bc871d0232) (w 0x71c31986db0362 0x48e0a183c68213 0x1f5445b801f01cd 0x12ac2b6401f8ef6))) (q (q (w 0x1adc1f240e78962 0x107c123801e846f 0x1f6406081b9100e 0x187c57c86470fa2) (w 0x108c38e401f838e 0x1b6c3ae8021038a 0x2be43238a3b0212 0x14e07c80528183)) (q (w 0xc2e34a832f0a46 0xd1446580f50eb9 0x92c39e830b0f92 0x116c3e787d90182) (w 0x1b7c07384648617 0x78428283919226 0x279a185c30b078f 0x8544a5875100ea))))) (q (q (q (q (w 0x2dc414d84330466 0x7c0f082230c0a 0xc2c0e386330a0a 0x8de06f82368617) (w 0x37c5aa829b07f1 0x14ba185c30b079b 0x175c16c86b1075e 0x7841c843e58bbe)) (q (w 0x2bd41ca82d88723 0x7bc57f42d98b42 0xbf61b882fc83df 0x2d1c31681b10b21) (w 0x1f221fbc5af137e 0x1f3c3ea87d903de 0x2be4369869f0a0a 0x7be21e88c30cee))) (q (q (w 0x13143958a590e99 0xdc42a486b1093e 0x27dc28281c50322 0x1bec14d83b11226) (w 0x2ac0c343f995f2 0x1d4407a8adf0006 0x8941fc8831097e 0x92412381810206)) (q (w 0x10cc1d48abd0762 0x14141fb81ef0536 0x1bec323830b0b32 0x2940e385e515f2) (w 0x1cf434a80528303 0x1f6406082ed0496 0x60457c869f0f9e 0xea40d8823c80a7)))) (q (q (q (w 0x1f3a029c0530536 0xdbc426418189aa 0x27dc2a984970c0a 0x1414029801f1226) (w 0xf42b4802083df 0x10cc42688010ea2 0x7c18581ef0c0a 0xf628280a500a6)) (q (w 0x117c1e983050621 0x208c23c8bc30cba 0xea455e878b107e 0x1bec32386050536) (w 0xbac5e341ef95f2 0x7c01e81ee847b 0x7e28280530032 0x37c4658a671801))) (q (q (w 0x8c408c8be4807b 0x84c1e4824b11c6 0x16a441882cf0d2a 0x7c0498b55007a) (w 0x71c3198af90c8e 0x14f200fc0a50b9a 0x1842029c61314ae 0xd5c2ca81431462)) (q (w 0x179436f83730b3e 0x2be40e389130c8e 0x209a052c2230a0a 0x1a4c052414384ea) (w 0x6c111801f09a6 0x11b455b8b6c814b 0x1f643ee831d0a32 0x2de20f7c7cf09f6)))))) (q (q (q (q (q (w 0x290c09b856f09ce 0xb3e0e286da84eb 0xc2e49a88310e4e 0xd5a13ac275003d) (w 0x30143c7885b0246 0x2be425d850504da 0x1b7c07381c70bca 0x2940f781e11226)) (q (w 0xc2c091c01f0446 0x9b605283890446 0x48c242824d162d 0x1a7c2ca848706ae) (w 0x88c0f78af90c8e 0x9341ec4123814a 0x179457e83570156 0x7bc01081c704da))) (q (q (w 0x840918223014a 0x3fc09240a584ea 0x1be414b8295027a 0x71c31988a70db6) (w 0x78448986df01ce 0x49603d87548247 0x29409ec23716a9 0xe1c5f087cc814b)) (q (w 0xf5c441845f06fa 0x108c38e86951582 0x88c56887dd0f9e 0x1f2457e88c683df) (w 0xdf43e68669016a 0x2ccc385888308be 0x1f743e781ef0042 0x1d720f7c22315a2)))) (q (q (q (w 0x16040f78b470106 0x88c3e787dd15a2 0x159a041c5050722 0x7be21a8b3d03a2) (w 0x9b60728a591801 0x29400f81ef0105 0x1f7449587d88107 0x181442d40a58106)) (q (w 0x2be4323809483df 0x7bc04182231256 0xa0a04ac083014a 0x1be455280ab0346) (w 0x71c556863300ea 0x299c11340a583c2 0x12ec282859d168e 0x25404980df003e))) (q (q (w 0x1f640dc87d1049a 0x83447141a38106 0xa6c32886330bca 0x93405281a2841b) (w 0xf920d1c0950106 0x9d61ca822782be 0x91c2f286df04f6 0x71c48982b10492)) (q (w 0x1e3c42381e1014a 0x25404981a30fba 0x20c00f84bb0a0a 0x12ec111826a812b) (w 0x7040d1c545003e 0x17424d83da84d7 0x67c2ef82330d62 0xdb40d981b5048e))))) (q (q (q (q (w 0x1e3c1ec8aed157a 0x179436f80e704d6 0x71c48986470c66 0x88c0d181e115f2) (w 0x20c00f84bb0a0a 0x2d408b405d812a 0x45e55083be812b 0x9d20cfc24d0149)) (q (w 0xa6c1b68249048e 0x39c0cf878f014a 0x71c48985e50dbe 0x45c0f080930a0a) (w 0x20c00f84bb0446 0x8340e3405d80ba 0x6cc14a82f28107 0x1bc4453878b1662))) (q (q (w 0x225a08bc24d0742 0x20c45988c05060e 0x93401083a1022e 0x67e19c82de822f) (w 0x10dc03284370749 0x1f6408587c880cb 0x640108413022e 0x45c14e41a3849a)) (q (w 0x10dc25d81a30aa6 0x7c02e80650002 0x45c0f787dc822f 0x45e00f805d00ca) (w 0x68e06e807517d1 0x7d40fc41ef816a 0xb942788a9683eb 0xa6c24541f9886e)))) (q (q (q (w 0x2be4126869f114e 0x17408b81f90002 0xc42135c223003e 0x229c37d8411081a) (w 0x2be432e8bc30752 0x211c41a82758536 0x209c31087dd0f1e 0x8408b81f904d6)) (q (w 0x7c02e80650002 0x18cc07d41178446 0x155a07dc1c71132 0x3ec44b811909b2) (w 0x13c54b40fb886e 0x52c035404f886e 0x1fc05380a112fa 0x1fc05340a18446))) (q (q (w 0x3bc10980a102ae 0x28602780df086e 0x2843e784011061 0x45c550818d049a) (w 0x28600f805d00ca 0x1674122806d03e9 0x3a414d82130eea 0x216c41a81b901de)) (q (w 0x37c02780a10fba 0x45c550818d00ca 0x13e02e8223003e 0x1b6049841301f5) (w 0x1804274858b0b49 0x6d407985fd0ca6 0x167437581b70366 0x105c14d8af90356))))))) (q (q (q (q (q (q (w 0x151425d80930832 0x3ec41487830f9e 0x194126806d1032 0x17402781f9022e) (w 0x66a036c223003e 0x15fc25c80c905a6 0xa6c5e384790a56 0x20d45fe88270c42)) (q (w 0x13c0fc806d0fba 0x7c02e84370446 0x2c22027c1171542 0x244c36f856d0876) (w 0xdfc1b8832680bb 0x14e43e484fb0316 0x1dec3e887d90f9e 0xe44036caf90d3e))) (q (q (w 0xcbc2cc84bb0a0a 0x173402a806b03f6 0xf40278021003e 0x17342a185510ac2) (w 0x158202ac01f009e 0x15419a847f073a 0x2ac4b84055803e 0x1b7c0f082830ae2)) (q (w 0x92c06040a19226 0x21c05087d90e7a 0x2a8424b815d0a3e 0x16e42658402810f) (w 0x15c4122857f0746 0x125c0f08a990ada 0x244c36f81c70c66 0x13ec018818a814f)))) (q (q (q (w 0x1dec3ec87cf0f92 0x166425d8087014e 0x1d40d08aa100aa 0x7c027807105de) (w 0x13ec0dc818a810f 0x3ce3bd87d90f92 0x1d40438019014e 0x2a840d0807105de)) (q (w 0x7c02785990976 0x1a4c00f408780aa 0x57428f80a0814f 0x91c08440a1892e) (w 0x7c25d87d900da 0xf41c8804f0b32 0x1492036c505014e 0x62a053c33702f2))) (q (q (w 0x13ec0dc8a59180e 0x1f643e785ed0f92 0x6d41ed40fb8ef6 0x191c2c38aed06da) (w 0x15c41d7856d15f2 0x42648986df03c2 0xac412382490b1d 0x1b7c0e385e5014a)) (q (w 0xebc08481e11226 0x29c07d81e10ae2 0x12ec48986df00da 0x13c02a84970b32) (w 0x21c036c021003e 0x21e02785cd0a86 0x7c04383350dad 0xd1404a875c814f))))) (q (q (q (q (w 0x2843ec87cf0f92 0x1494053806d1542 0x21c19a82cd00aa 0x146c2b9801e80db) (w 0x1f2204ac05500da 0x15c41e281e1102e 0x2be448986d30dbe 0x2a8448883a30032)) (q (w 0x14ac1a789651626 0x7c111809500da 0x17340438055092e 0x268c3e64055809e) (w 0x8dc1e3406d8f9e 0x15fc55385b8810f 0x125c044815500ba 0xc7c47285210e7a))) (q (q (w 0x1f3c3e6806d0756 0x154461868b010e 0x7c0d080210a86 0xf1c0c0405d809e) (w 0x22602e8055010f 0x3242c185a91031 0x244c36f8093003e 0x2245aa854300aa)) (q (w 0x1a545a3405d80ba 0x92c328873d0576 0xbb409f81c50d56 0x1f3c3e6871d08be) (w 0x32c1e380898fb2 0x39204ac05500ba 0x32c04a8b3d0d2a 0x2ac067409580ba)))) (q (q (q (w 0x2d8c14d8b4f15fa 0x3541b640a19032 0x244c36f80a10b06 0x21c5aa81e10126) (w 0x15400f805d012a 0x1f3425b8bc280bb 0x119c4114095803e 0x78448986df01ce)) (q (w 0x1d4452c82148143 0x1814219829b014f 0x47204ac019012a 0xc7c06b837b00ea) (w 0xeac5cb806d0156 0x37c3e787cd08be 0x40411340c98126 0x91c124827b072a))) (q (q (w 0x1b7c07380830562 0x24c0e389130bca 0x25406480cb83c2 0x25600f84bb0a0a) (w 0x57c0da82470479 0xea4106845f0f16 0x2843028b8506da 0x640c081e109c2)) (q (w 0x2be434f81c70a0a 0x46c27540a1812a 0xb4430b86c302de 0xc8429b8411064e) (w 0x205c475848d1812 0x13ec03681b908be 0x1f643e787cd0f92 0x2a8404983730196)))))) (q (q (q (q (q (w 0x1b4c30f86df0142 0x2be40e389130d3e 0x12ec282805d012a 0x1540278599003e) (w 0xe0202ac04f0b9a 0x1540b983370b76 0x2240e4838080bb 0xf1c02e805502e6)) (q (w 0x1542a6809480ab 0x1d7202ac04f0b9a 0x13ec1a2818b15d6 0x1dec3ec87cf0f92) (w 0x181421980a680bb 0x166402e829b078e 0x7c02780550976 0x174050808680bb))) (q (q (w 0x15602785cd00aa 0x4f402a403d807a 0x1742e6809480bb 0x15c2043c03d009e) (w 0x17dc24b80af03c6 0x111426c8327152e 0x12342aa83210652 0x6e4074845f0756)) (q (w 0x1f343e484fb00da 0x32c1b987d90f9e 0x1a7c369835f0dbe 0x17457c88c31226) (w 0x2a8400f84bb0a0a 0x21c01e80550126 0xb9a01ec04f0b9a 0xbe42404055886e)))) (q (q (q (w 0x9241c786d3081a 0x2be432e82a3054a 0x6e440383a11786 0x12ec3bd87d90f9a) (w 0x17600f804f0b32 0x1e2c411845f04e9 0x1bec14d86050762 0x8400c805d15f2)) (q (w 0x10dc19780550002 0xbf202ac03d003e 0x1a7c33b868b05e2 0x2bfc0c58ae3048e) (w 0x12ec0608af91186 0x1f3c3e8877b0b32 0x8202ec01f009e 0x1f2427d805d0002))) (q (q (w 0xf402a87d90f9e 0x6c42b3405d803e 0x7c02e806d8752 0x91c2ef84ee80bb) (w 0xec43c581b3036a 0xa6c30283a9157a 0x1bec07984e106fe 0x6457c86470d3e)) (q (w 0x15402e80010042 0x13c01e85990976 0x10dc0824055803e 0x15406f803d003e) (w 0xf4200fc04f0b9a 0x57418f820f0062 0x1f643e781a91482 0x1b243ea8c030fae))))) (q (q (q (q (w 0xe2201ec01f14a2 0x2d40b0404f8846 0x1d41fa40558156 0x18cc00f80dd06ba) (w 0xf40f08055038e 0xa0c0558a9080ab 0x7c25e815d064a 0x221202ec055007a)) (q (w 0x9bc42f894b16b6 0x2be436983cf0536 0xf400f80550a12 0x2b40278bc2810f) (w 0x21c23188011046 0x15402e85090446 0x1424062803d003e 0x1b2401e805500ba))) (q (q (w 0xf61e6801f14a2 0x252a027c24b0e99 0x2be432386350416 0x78400f81c70bca) (w 0xdf41ba87c880ab 0x2fac16d831f06d2 0x1f5c3ec89bb1482 0x2be436987d51806)) (q (w 0x2944364891313ee 0x214a02ec03d003e 0x17401e801f0c0a 0x2260f0812e810f) (w 0xa6c09082d90125 0x1e244258087041a 0x1740f080e70112 0x18cc2f286df007a)))) (q (q (q (w 0x7c0e389130c3e 0xa6434a8774807b 0x48c1268055133e 0x295c393405d8976) (w 0x1c7452c873c810f 0x1f3c06083cf0496 0x7c3eb8af90da6 0x16b41b640898fb2)) (q (w 0xf3404481e10752 0x28608084f8812b 0x29e29682a50901 0x22fc403892b048e) (w 0x1dec3eb87d90372 0x1b4c323803d0976 0x2b600f809515f2 0x784073846710a5))) (q (q (w 0x78409789130dbe 0x2b600f8095015a 0xf43e7896b07a1 0x1f5c0dc8beb06fa) (w 0x7c04a8af90da6 0x4bc216403d8fb2 0x78404a801f015a 0xf4c2c6403d807a)) (q (w 0xa943698480812b 0xe844038af9048e 0x28ba056c92b0372 0x92437d833d0592) (w 0x201c57c838f0716 0x24ac0dc869d0742 0xf43e780af8a5a 0x7c3eb87d10ef6)))))))) (q (q (q (q (q (q (q (w 0xd72044c0890fb2 0xa1a060c0750896 0x31604480df003e 0x8c4116805f007d) (w 0x2f9c24489ef0562 0x48435c816917d6 0x3140dc877b0faa 0x2be436980f10fb2)) (q (w 0x1f5c3e781c70c66 0x1a7202fc089003e 0x1f3c02f83d1096e 0x3140dc801f0fae) (w 0x30406d405f8fb2 0x12044c0df003e 0xfcc0df84730886 0xec41d481c70bca))) (q (q (w 0x92412386fb0536 0x30657c8647157a 0x1ac442582250b09 0xdc423983950a92) (w 0x17941f980c10322 0xea448989f7038e 0x91c37d829b0762 0x30657c8647157a)) (q (w 0xc141c683d31129 0x2a145e685c7037a 0x3e43b88adb0e5e 0xa6c37d82870d2a) (w 0x2af412482470752 0x10cc3a88af90c8e 0x17c2e785990182 0xa7a060c01f007a)))) (q (q (q (w 0x3161938411081a 0x11d402f806d0181 0x166400f805f007a 0x2ac108406d8b9e) (w 0x10cc31d82150ea2 0x17c3028a7f0536 0x21a036c01f00da 0x2ab40e981c500ea)) (q (w 0x66412381db11c6 0x1e0c414883111da 0x10b457c86470b52 0x17c2e785990126) (w 0xf6036801f007a 0x81a02fc0730691 0x18b41b5802f03be 0xac41b5406d848e))) (q (q (w 0x1372039c0a503c2 0x12d43e78ac10d2a 0x152043c2230fba 0x173402ac0870536) (w 0x2262043c3cd007a 0x1a545608acb0b7e 0x1f745688635168e 0x1f3c57c86470446)) (q (w 0x30601e85cd014b 0x8c415181b51779 0x191c15c86db045a 0x3260e3863315f2) (w 0x11ac25380c50041 0x25423c85c7104e 0x1ccc0de86030dc6 0x91c1248a59068e))))) (q (q (q (q (w 0x2af43c788350856 0xa6c1d88b490752 0x21c2518223017a 0x7c57c86fb0c8e) (w 0x21e01e85cd0182 0x29645fe40c196aa 0x18cc044824d133e 0x31604381c70113)) (q (w 0x2142065c0df03f9 0xad4065882d04e2 0x31414d83b10b96 0x1bec01e85450182) (w 0x10b404980df15f2 0xf42e68087003e 0x209c2a38ac4810f 0x2be437d84790b8e))) (q (q (w 0x1b8c0de86028183 0x30452c80950e66 0x10ac1238249068e 0xea455e88350f1e) (w 0x191c14d83b11692 0x29402e8af90df6 0xc7c5db405d810e 0x181c1cf849d06ee)) (q (w 0x2024036802f0966 0xa6c1d48abd008e 0x1540e088470f1e 0x21c25d80a502ce) (w 0x191c05e81c70bca 0x88c00f803d15f2 0x71c044805580ba 0x225c0a286b880bb)))) (q (q (q (w 0x64a036c24f0236 0x71c319825100be 0x50202fc8c30d16 0x1a428686590602) (w 0x195415b40898366 0x46c0698230812b 0x16fc1898307012a 0x10f405a80890b3a)) (q (w 0x230c34581c70c66 0x169c2c4858b1326 0x22657c86eb049a 0xd045e98273007d) (w 0x8c40b4849700fa 0x25408d806d152e 0x245418387a30b3a 0x162c2c480890f9a))) (q (q (w 0x264c25a85a709b2 0x1f3c2c987cb01e2 0x1514111877b0fa2 0x2be437580870976) (w 0x230c34581c70c66 0x37c01e8a510d92 0x10b402e80931542 0xfe1268055003e)) (q (w 0x1624e80230009 0xec408185df0d62 0x11c0d981b5042e 0x20c2e5829b06da) (w 0x12ec126803f02ce 0x179457c86fb010e 0x7c216805d038e 0x181c002402380aa)))))) (q (q (q (q (q (w 0xbc0d981b5042e 0x172c14d804700e6 0x1f74423878f14f2 0x21c25d842d0046) (w 0x15400f81c70bca 0x1601e85cd00ba 0x6ba00fc137072d 0x8e17083670292)) (q (w 0x9ba017c0050021 0xeea01ec85314d2 0x117c5e1865d14d6 0x1f543e787cd0a5a) (w 0x1b4c3e887d70fb2 0x4a01fcaf90df6 0x143e0871b0726 0x11e3f980108027))) (q (q (w 0xba02ac353005d 0x8a02ac055029e 0x2d7c05d40238116 0x1f0202ec08b01ba) (w 0x6cc1a5406d8c0a 0xb420e8a8904b2 0x1ce14d8abd15da 0x1e0c41a85050a8a)) (q (w 0x1f3c155848a8107 0x23f43ee80990042 0x1dd2043c02f1186 0x1d540db89a701ea) (w 0xe7c6028bcb0e66 0x22646188fd06fa 0xde4006829b0475 0x37404380ab0127)))) (q (q (q (w 0x179457c86470116 0xea2052c02f038e 0x15405280890d8e 0x21c04c802101b6) (w 0x21e2e7802f0116 0x122c05a81870005 0x1dec3e887cf0132 0x23f404580dd0156)) (q (w 0x24a052c02f1186 0x37405580db0112 0x173c04c80210116 0x71c2f28af90c8e) (w 0x226052802f00aa 0x294044840f105d 0x21c04580dd0156 0x14023802f00aa))) (q (q (w 0x22607a83ea810f 0x11a049c4a1005d 0x80c0534099800a 0x1403687ac814b) (w 0x1734043801700aa 0xd4202ac099010e 0x15400280130846 0x1b6028802e8027)) (q (w 0x258c5f680a315ad 0x1db434a8152810f 0x21c5e18bcd018e 0x1b4c34f888f15c6) (w 0x266461867715f2 0x9bc5f68a7515ad 0x1541c284fb0712 0x9a42248b24814f))))) (q (q (q (q (w 0x191c053888f0132 0x2f6010805515f2 0xbc2e7850500da 0x223c0438ae28183) (w 0x1b401780a700aa 0xc0c0e18358810f 0x13d4208809917ce 0xe1412e8aff115a)) (q (w 0x1a7c36989f7010e 0x840ac8af91226 0x154060843f00da 0x91422a406d805e) (w 0x2f3a060cabd010f 0x31603a808106aa 0x30657c86470181 0xbc03680cb8fb2))) (q (q (w 0x1edc06087ce80db 0x1b6002806d0183 0x3402b80b5168d 0x91412088dd011e) (w 0x23c03683a1100e 0x2d843e440d3805e 0x23f420288ad0746 0x191c327840b1212)) (q (w 0x22145a38a291276 0x1f2206ac1b900aa 0x1b406bc05509c2 0x137c31b825e81cf) (w 0x30245e5818b064e 0x80c5c1838515fe 0x1b4c26d83a1100e 0x39c074c1b915f2)))) (q (q (q (w 0x71c47e861f0142 0x842e785991186 0x34e036800501a6 0x18b423481b31129) (w 0xcfc46287710706 0x1c405a888f145e 0x16c20380570816 0x3446e864704ae)) (q (w 0x1b40548af90ea2 0x130402a88010fb2 0xbc2e780d3011e 0x33a006c02f0942) (w 0x231405581cf06b6 0x2d7c06e84c906aa 0x314260811914b2 0x213454e87990e5e))) (q (q (w 0x230c34588010fb2 0x154010891313ee 0xbc069800d0942 0x36036801900da) (w 0x15e0068091005d 0xbc2e785050179 0x14c39e406d80ae 0x2645e5840b09fa)) (q (w 0x29c323869f111e 0x173c02a802115f2 0x13f2029c057005e 0xf4323888f0816) (w 0x166457c80a7007e 0x14c036800d0b9e 0x102c27e8b24807b 0x29c323888f0132))))))) (q (q (q (q (q (q (w 0x173c02a802115f2 0xbc01e808100ae 0x113c28a806a807b 0x4d41ae843703ce) (w 0x3401785cf007a 0x2d1c22c893a807b 0x102c05a84a30e22 0x44c4fd84c7035a)) (q (w 0xac04783bd0a26 0x1f2414087f4807f 0xe24320803b00aa 0xfc029c0d51282) (w 0xbc04785cf0372 0x15e02a803d001a 0x23f430f80a101d1 0x35c00288c3038e))) (q (q (w 0x1b601085cf0b32 0x4a02bc03d00ae 0x4e00680570002 0x4c047804500a5) (w 0x15c02a803d0372 0x4e01e806d001a 0x1400980cb0f81 0x1c5138710807b)) (q (w 0x10240d681b113da 0x23c01e83bd007e 0xac00280130f82 0xa02003c5cf001a) (w 0x1f6402a838913da 0x2372015c03d0026 0x208c01589410176 0xae00980050f82)))) (q (q (q (w 0x1c4fd84a3098d 0x34047802b077a 0x173c00280130f82 0x18b403c81e8800f) (w 0x16c5e7863b019e 0xd5405588c504ae 0x296406e8b5f0ea2 0x3143ec883f001a)) (q (w 0x143e08801109a 0x1e6439781c70ca2 0x1540038021007a 0x1540be40078026) (w 0x2682015c013007a 0x2d7c12280ab118a 0x140453f8b2901ba 0x4c3e087d9001a))) (q (q (w 0x1c2e7803d000a 0x4c3e0808b0056 0x140604007800a 0x1c00c400d800e) (w 0x21c4534007801a 0x4e04780c2801b 0x1a00cc3eb1679 0x1a2003c005008e)) (q (w 0xb414d890f05fe 0x191c37d847d0752 0xae4618af911fa 0x94a01ec5df061d) (w 0xfe1d48abd0366 0xba022c37f0635 0x1c0e88b7905c2 0x6f417585c480a7))))) (q (q (q (q (w 0x11c42c0802d04b2 0x2e9439382bb02d6 0x1f3c3c188350ece 0x191c34f86fb0766) (w 0x1c2a2805515f2 0x1440104057968e 0x16e017869500ae 0x1d1c14d8581017d)) (q (w 0x99a036c7cf106a 0x844b0806d03de 0x16c017805500a2 0x2d5c3a3406d8a0a) (w 0x1a84038c7cf106a 0x1e602a86470d3e 0x16c036808795f2 0x301202dc0530a0a))) (q (q (w 0x215c3ff872d070e 0x214401c803480db 0x1044150878f100a 0x841b9806d0826) (w 0x222c481872300a2 0x244c36f88c306be 0x3f4507403580aa 0xecc34a896103de)) (q (w 0x8402a8af90d3e 0x130a01cc02f00a2 0x58c51c83a705f6 0xa6c01682e3121e) (w 0x20d44168955105e 0xe43e787830fee 0x191c01780510042 0x1b2c44d8af90df6)))) (q (q (q (w 0x14a2016c0551116 0x1e434a8b47006a 0xbc02d8af9005a 0xac3e2402d80a6) (w 0x1de43dc87b70f62 0xae02a80050f5a 0x5940f282c715ad 0x9f42548a2f0202)) (q (w 0x1134055866d0c76 0xf8406e8b470a62 0x230c47e808b16be 0x71c2f28af90dd6) (w 0xd652c805508b6 0x20143aa8257007d 0xe63ee88470f1e 0x230c47e8a59006a))) (q (q (w 0xd602a8af90c8e 0x1f3c3c180731069 0x1bec32380070a8a 0x14fc04d403f95f2) (w 0x20430980570042 0x1c01f803509ca 0xb4015850508b6 0x3b405a8a6280a3)) (q (w 0x23f401f803500a2 0xac02a85051186 0x3843a74035805a 0x2ac10b87d70ede) (w 0x2d7c06e8b470a62 0xe457c86470116 0x191c46188fd14b2 0xb4201cc05515f2)))))) (q (q (q (q (q (w 0x15ac10480690796 0x16041d4829b0b8e 0x59c28b832303ba 0x20d44168955105e) (w 0x1f3c41487830fee 0x226c57c86fb0dd6 0x244c36f888b0d96 0x182c3b7403f80aa)) (q (w 0x182c3b040518e5a 0x1c3c13d40538e42 0xec38b82990cde 0x191c028816700a6) (w 0x1540e385e515f2 0x14602a8b2a8077 0x15426e80a30a65 0x14c4b6803a80a7))) (q (q (w 0xfc01c80510116 0xd6016802b006a 0xe61488b5f1109 0x8401c846f0659) (w 0x71c2f28af90df6 0x230c47e835f0026 0x277441740398056 0x1fdc40c808312aa)) (q (w 0x1bec32380070f9e 0x15444586cb15f2 0x1d0430a87208077 0x14e1578644807f) (w 0x1c8c0298089007d 0xe40288413180a 0xd400980210076 0x24c02a802d0056)))) (q (q (q (w 0x1d32009c005008e 0xae3a087451746 0xb63fb8a850ec1 0x4e00385cd0025) (w 0x6d40d982550079 0xa6451888a7145e 0xe60478112806b 0x2d401c81a30041)) (q (w 0x2be432380710026 0x221c009803912c2 0x27ea01cc02f016a 0xbc04783bd04b6) (w 0x2ffa009c0390026 0x340174035806a 0x2b12006c039168e 0x28bc1c1825d006a))) (q (q (w 0x284c45e802d0952 0x1541d98a5912c2 0x2be4375869f0042 0x2d1c453888b1136) (w 0x38452c8746805b 0x20d43e787670e4e 0x3431681b7005a 0xe457c8647168e)) (q (w 0x23d403c400d8026 0x884006842315f2 0x1a5403c4013801a 0xbc57c800d00ba) (w 0xb402e83b2805b 0xbc57c869f001a 0x4e009802100aa 0x91406785070e8d))))) (q (q (q (q (w 0x2e942cd829901c2 0x20d43e7802d0ece 0xbc57c86470026 0x86c594400d801a) (w 0x3401c8013968e 0x25845f4402d805e 0x1740448086806b 0x34009802f005a)) (q (w 0x9b4580800d805e 0x17400c4013801a 0x14008801301be 0x1600385cd001a) (w 0x2c4002400784ee 0x4e0d8827e801b 0x1200cc5650009 0xaa4002402d83e2))) (q (q (w 0xe60ba8004805f 0x1201dc1770009 0xa24002403d8172 0x11e0598004807f) (w 0x12028c28f0009 0x7cc0024053851a 0x15e0b8800480ab 0x1202dc4770009)) (q (w 0x10c002405d87be 0x1a61d680048087 0x12036c7a70009 0x15040024071869a) (w 0x1e6003816e80e7 0x12041c4ff0009 0x4ec00240878a1e 0x24653680048113)))) (q (q (q (w 0x12049c55f0009 0x1bbc0024099935a 0x28e21780048137 0x12012c0250009) (w 0x9c00240a79762 0x2a65328004804f 0x12058c18f0009 0x28f400240b3850a)) (q (w 0x2e62bc8004816b 0x1205dc4570009 0x1bc00240bd825a 0x2fe2bb800480df) (w 0x1204bc0970009 0x65400240c184f2 0x31629380048187 0x12065c93d0009))) (q (q (w 0x29bc00240cf8af6 0x35616e800481a7 0x12014c0290009 0x124002406180c2) (w 0x12600385d8800b 0x1aa003c0070191 0x61c3b840c9858a 0x35e3c5883f1062)) (q (w 0x215a070c1cd0a9d 0x25c06440e78bce 0x7442be4097819e 0x33e24a8b788193) (w 0x3a64ce8bc30f69 0x3b60ae803b1415 0x1c2063c0c7177d 0x194405340f188b6))))))))) (q (q (q (q (q (q (q (q (w 0x29e41381c7049a 0x1954104830315c5 0x12642c0861d0402 0x208439286f10c6a) (w 0x209c3c0881b103e 0x2be437581c70ca2 0xa079c88b1136 0x47c32a40f9854e)) (q (w 0x208431a849905ae 0x209c3c0881b103e 0x71c32887b50fea 0x222c44d8af90d3e) (w 0x18602b806081f7 0x3f601e803b0031 0x1a8a073c0e710a1 0x39c2098291045e))) (q (q (w 0x11642e7809702ba 0x54008831f08a2 0x8406e80cd00ea 0xf7406a80fd007a) (w 0x25e06a80fd007a 0x1b418f815d0bcd 0x20bc22082930182 0x35407e8097105a)) (q (w 0x36a04bc03d1556 0xde405f81d7009a 0x65c2ac80bb004a 0xec05180f10702) (w 0x11845cb402588b6 0x2e5c079404d8286 0x8402680c9110a 0x11c00180ab0022)))) (q (q (q (w 0x94192800b01ba 0x20d2026c0d5012e 0x6c4008804d0de2 0x13604b8025019e) (w 0xeac00482e910ad 0x1474249854501f6 0xdcc57c869f0042 0x35401289130dbe)) (q (w 0x16f41d5822a8013 0x20bc051c7f705c6 0x243db882d1032 0x13448989250dbe) (w 0x35404b80250042 0x13637483248013 0x84008839b0b45 0x25c00480d501be))) (q (q (w 0x20b405188188183 0x244c49286df0182 0x10b406f8011009a 0x8404b80250012) (w 0x2b7c009400981aa 0x4e01e80dd013a 0x24941a48adf0e8d 0x1edc06a80211226)) (q (w 0x2aac0094025906a 0x2cec2cb4013807a 0x36c061801301aa 0xde41be803b017e) (w 0x1a6c223404d8176 0x22140dd82bf0ca2 0xc7c02688191266 0x2ac0088013041e))))) (q (q (q (q (w 0x341c081b1008e 0x1324428404d8076 0x222c20983ef1136 0x25e053865d07c6) (w 0x221404b89350db5 0x1c424b80730232 0x11c1c081b1009a 0x4401d800d0156)) (q (w 0xee00980d50042 0x374251803f0999 0x12f419280d50016 0x2600480130076) (w 0x2ee40ec836500a5 0xee56f80dd0f36 0x221452c8961145d 0x4401d80470766))) (q (q (w 0x4c57c869f0042 0x92009c0d50012 0x110417181bb008e 0x24009882d0fee) (w 0x3002004c0d50042 0x4e06f80911196 0x1742004c0230012 0x5422884590452)) (q (w 0x32012c03d01ba 0xc644b1403b807a 0x136010848317d2 0xcec06583a300ea) (w 0x354012803b15be 0x6c41454025807a 0x37456f809d0e8e 0xa4c0e5403b807a)))) (q (q (q (w 0x9401d87b680e3 0x340058324804b 0x1054186403b81ba 0x19745ae40738056) (w 0x2b7c2e6897917e2 0x2401d8af90d3e 0x25e01280d50042 0xde41be888515c5)) (q (w 0x14441bb409d8176 0x2e5c1be881f1042 0x57406a802115c6 0xfc44284cd097a) (w 0x35404e84a3097a 0x25c02380ab004a 0x1d403f8072813b 0xe2452c8bf080e7))) (q (q (w 0x17344428ae3145e 0x11c01280d50012 0x2e5a04bc09d012e 0x206406a8021110a) (w 0xec02380ab012e 0xfc018409d804a 0x2ac528850b0c5a 0x17344188885054e)) (q (w 0xec0238767013a 0x9404b88190012 0xc141d382428063 0x26941af807b00fa) (w 0x230c4aa84830312 0x3c41d588cd105e 0x20643c188290f6e 0xee41687f705c6)))))) (q (q (q (q (q (w 0x340288071105d 0x3b441887831052 0x354010803b0b9a 0x25c01880090b32) (w 0x6ec20d400d804a 0x2ac023888502fe 0x2be41af86fb001a 0xc42e680ed1186)) (q (w 0x2401280971032 0x129436d400d8026 0x3422a8061048a 0x2600687f30012) (w 0x3602b80e100d5 0x96149815d00a1 0x208c3928bdf059d 0xee130806a8063))) (q (q (w 0x54007804b006d 0x4dc17b8b7912d6 0x12e0dd8528801f 0x15ca028c01501b9) (w 0xa4030c00900ae 0x4aa014c00901aa 0x242e7806b1522 0x159c004407180ae)) (q (w 0x22414981a70362 0x15cc0148071021a 0xe2457140718012 0x74072801f01da) (w 0xf44428061001a 0x360388009008e 0x30041f18b5d1179 0xe8c0078a5901da)))) (q (q (q (w 0x1740068083006e 0x2ac06a803f099a 0x11c014803d110a 0x15cc00485cf00e2) (w 0x15c01d400d8012 0x242b9800d0012 0x24d452c83b2801f 0x23f414988a70f36)) (q (w 0x87421480511186 0x434044802f005a 0x173400780d50042 0x3e555800d0052) (w 0x39400ec3c11185 0x4dc10282cb02fe 0x2ac01e8047110a 0xa42e68065001e))) (q (q (w 0x3540048021001a 0xc5408340098046 0x18f403c400d9302 0xc2404a400f8306) (w 0x1bac31a85a50b4e 0x69200fc24d0c8e 0x201c45f8249001e 0x48435c400f8372)) (q (w 0xa621c83fc8047 0x24b460283310521 0x29343e280210f6e 0x201c36980a4805f) (w 0x1ffc01bcaf90742 0x94c32a82b88077 0x1a7c02281b3036a 0x298441f403f8c8e))))) (q (q (q (q (w 0x209a022c4ad095e 0x852028c835176a 0x15e0fb80530526 0x1cc07181070349) (w 0x640ae80dd14b2 0x23f434583ed0012 0x1760e3861f1186 0x1d40398b9f0055)) (q (w 0x82015c8c30d16 0x6e443740618cfa 0x8e4195883080cb 0x344001851f00ca) (w 0x37452c801901ee 0x1841f6800901b2 0x1c6088817a80c3 0x1ce049801903ee))) (q (q (w 0x186030843f016d 0x102c218888f0c45 0xc203cc0091486 0x147c11c8623024e) (w 0x6406e807f01a2 0x2400880790042 0x15a018c0610712 0x184018801900e2)) (q (w 0x31c08340318012 0x201c0d28681181e 0x187c46188fd0cee 0x15e57c86d3038e) (w 0x20044188adb0581 0x10f446188fd00ae 0x36401080f700ba 0x6452c867d02ba)))) (q (q (q (w 0x15e01880090a0a 0x3dc47c83dd0055 0x296433e80d90042 0x15c0e3865101ba) (w 0x102015c0310012 0xac4f6801902ba 0x6ea015c0090062 0x23f44038681115a)) (q (w 0xc644288c301ae 0x2ac01e8041808e 0x298c004802b00af 0x62015c00900ae) (w 0xdec26b843f0a3e 0x15e01582f713e2 0x92c3a88b8d0e69 0x8c027405d91f2))) (q (q (w 0x17407b89ed02b6 0x194400c815d0022 0x37403f80d9038e 0x152a00cc00900ae) (w 0xa9c3b24023811a 0x221406b8b97100e 0x2ac01580230042 0x2400c803d008e)) (q (w 0x23045cb88228033 0x5c00c40239062 0x6655580178056 0x5c00c804704d9) (w 0x208c0ec80b4802f 0x7fc1d0816d0526 0x844a7879b0ac6 0x37433e807500fe))))))) (q (q (q (q (q (q (w 0x28ca00cc0170012 0x24d43088491055a 0xae46188fd0742 0x23f401582191061) (w 0xe4c0ea402b9186 0xe8413f893514b2 0x29cc438404f8372 0x23040ad8021145e)) (q (w 0x13c4188af70046 0x2ac01e80470056 0x5e00b80090032 0xc4004401994c6) (w 0x6401e80470156 0x8c1e1806e8047 0x4c00b8019007a 0x26c200cc5cd002f))) (q (q (w 0x28ec5964023854e 0x1a842118885145e 0x194446188fd0f36 0x108c0dd402b838e) (w 0x14ec1d18098809f 0x28bc345805788b2 0x18602c80111186 0x98c20a84390e75)) (q (w 0x840268be90bf2 0x244c4fb81c70c66 0x296403a8034809b 0x49201ac02101ba) (w 0x1e6c4b08be9145a 0x1bac1d9802f01ea 0x3644618af911fa 0x182017c021006a)))) (q (q (q (w 0x7201ac02112c2 0x36401a8a5901ea 0x19f4010802f0976 0x7600c80170a8a) (w 0xbe010896100b1 0xbc52c823501b1 0x230c47e867d0042 0x1c9a00cc019003a)) (q (w 0x28b434c896114b2 0x19f42e68835126a 0x298c00c80170012 0x6dc54487328033) (w 0x3ac3a3401d8c5a 0x19444bc81150f6e 0xdf446181c711fa 0x2c2e880210666))) (q (q (w 0x37433e818500fe 0x1cc00b80190012 0xa2005ca630012 0x8c00e401985c6) (w 0x12c248802b14b2 0x173446188fd110a 0x2c01e80470012 0x61c3b2401d802e)) (q (w 0x22145cb88190f02 0x8448986df06e6 0x11c055801d0047 0xa00ec00b007a) (w 0x11c04d82451476 0x82014c1c70ca2 0xa44b08a590766 0x12c4618a2f11fa))))) (q (q (q (q (w 0x11c00b85cd110a 0x6c00e800b007a 0x11c0558022802f 0x4c00b800b007a) (w 0x1a645c488a68017 0x8c448e803e8027 0x643a640178bde 0x249448280090496)) (q (w 0x6cc003401993ee 0xa94003401d8db6 0xfc4944023862e 0x2c000402995f2) (w 0x37c0488c008003 0xf404681128057 0xd60558040805f 0x2a84004808d01ba))) (q (q (w 0x1aa017c00b005e 0xcd401c80630262 0x114c021806908ba 0x2201fc00b086e) (w 0x3bc1094041900e 0x2d414980410087 0x92c1f881a48083 0x1043a387b7020e)) (q (w 0x10600480c502ba 0x12e01e804d0011 0x12c3a389d50f6d 0x2402081d91556) (w 0x5a020c075007a 0x1e2c5b88aab0496 0x1f044188751107e 0xf400480750082)))) (q (q (q (w 0xee41f340178196 0x17e4400807b01de 0x5c3fb87410f62 0x84004803d007e) (w 0x13dc268403f805e 0x10dc034803900d6 0x22fa01cc437033e 0x71c35186510032)) (q (w 0xe1400480e912f2 0x41c1a140198086 0x2400c87470f6e 0x7ac41140199372) (w 0x20fc3c582b30083 0x643e088310ea2 0x17e404240198012 0x3004018404b8fee))) (q (q (w 0x12c00c80ab008e 0xbc010803f0072 0xc62e780090016 0x1efa01cc03d02a1) (w 0x1a94125895f13ea 0x6e420a8bcb0216 0x1cdc0c5403f870a 0xfe0dc8385007e)) (q (w 0x6e43c18037105d 0xfc3be803a8097 0xa201dc1b90096 0x20c43a8883f0f16) (w 0x62014c8010f82 0xec25d8017006a 0xc42cc802b0052 0x5e01780210012)))))) (q (q (q (q (q (w 0x1df43fb80af0ffd 0xa400880170ff2 0xc4004800b0056 0x6601e8be8802f) (w 0x20fc3c582b30082 0x20043e088310ea2 0x8401589610742 0x2400b879b005e)) (q (w 0xa60948c0e802f 0x1dc08183b70091 0xa40908231045a 0x2e9c12b83170366) (w 0x2c004824b1252 0x27dc0e386331542 0x92c011402f9226 0x20a43a387b7020e))) (q (q (w 0x8e00580090f06 0x1a018c5cd002d 0x1cdc3a682a50242 0xbc003c8a70e92) (w 0x4455080090002 0x401140358016 0x3e2000caa1006a 0x1a7c55086a10846)) (q (w 0x13c311403595f2 0x2c4538039006a 0xc43cd80011542 0x13c426840018012) (w 0xf422e84e500c6 0x134201ac00b086e 0x1334016806b09e6 0x2c21b80b3006a)))) (q (q (q (w 0xb0c17183b4805b 0x1d1c3fb8835105a 0x123a01ac00b0012 0x1e6c01a804300ae) (w 0x1a7c28289610042 0xb4461868b15f2 0x10f400b80310002 0x16fc14840358022)) (q (w 0x14445380231132 0xfa201ccaf90d3e 0xe410983c901de 0x18cc4b080210f36) (w 0xc4000802d038e 0x4401a8009002e 0x1d1c16a8740805b 0x2ab45d0807b043e))) (q (q (w 0x1b405a815d03b2 0x229c37582930952 0x2584010800b15f2 0xac018879b087a) (w 0xb60088001005a 0x1cdc3a0847d0129 0x12a402f88970e8e 0x1bac0da84bb00a2)) (q (w 0x229c36d80390d3e 0x44004854515f2 0x844b0802b005a 0x5c018879b0002) (w 0xe84159819c8003 0xb60548000802f 0x1d9c40c81bb0ab9 0x2214324889f0063))))) (q (q (q (q (w 0x2ac0238245057a 0x14058823f0372 0x9c02a8009011e 0x22b401840058016) (w 0x192432788fd01c6 0x11c122888511f2 0x24058823f0156 0x14005802700aa)) (q (w 0x40458001005a 0x142c40c40058056 0xa9c205864907aa 0x221400185e11476) (w 0x2c405580470172 0x1540478a4b00b6 0x2062016c0a90016 0xc15383d50a06))) (q (q (w 0x2ac0238245110a 0x258404580b1047e 0x1542e680a9005a 0x1fcc00080050016) (w 0x1cdc01b40018002 0xd540dc804b099e 0x1601084bb12de 0x155a016cbb30585)) (q (w 0x76408c84210b56 0x240dc89d50bde 0x20c2018c00b086e 0xc201ac35505ea) (w 0x1954193403180f6 0x201c32e85350492 0x1d1c3a280ad0742 0xd401887490e6e)))) (q (q (q (w 0x173425d8009028e 0xd2018c00b0042 0x1ec1d088310032 0xda00cc0090496) (w 0x1cdc3a8874f0372 0x12ec01880050032 0x43c01085cd0b32 0xd8401380110012)) (q (w 0x250a002c00b0002 0x11ec0f6855b029a 0x66005896b05ee 0x14c02383990025) (w 0xa4c00c8009016a 0x16fc5174013914e 0x1d243a38363003e 0x8b45d0807b01fe))) (q (q (w 0x6d400981d9155a 0x71c45386db0c66 0x6c01083a115f2 0x443cd84bb0012) (w 0x140058361004e 0xf40c240058002 0x91c00787508027 0x2bf40ad800d0496)) (q (w 0x17402280a1008e 0x191c34f86d30c3e 0x442828af9038e 0x240058361004e) (w 0x17340008013000a 0x92c50b8232801f 0x1efc58a87c08027 0x71c00b86330026)))))))) (q (q (q (q (w 0x109404c857f08b2 0x7640108075002a 0xf4049867d01ba 0x128c0048361004e) (w 0x14007800b0b9a 0x9435c400f8002 0x2bf400689ed042a 0xd84013805d008e)) (q (w 0x1a7c323800b0b9a 0x24000800f15f2 0xd840138011000a 0x72006c0010016) (w 0x24423878f15b2 0x1cdc00e400f8016 0xa401781210e92 0x1e6c45386990046))) (q (q (w 0xd840138005001a 0x4600080090016 0x1e1c01980670091 0x1ec20c8aaf106e) (w 0x1c0058009005a 0x6cc0da80110042 0x1e6c00788a70db6 0x41b08027001a)) (q (w 0x1600280090016 0x1c6c15380d30eb5 0x1e6c0028699114e 0xd840138009001a) (w 0x6015800b0002 0x2002c365010d 0x232c000400794b2 0x3d40328002801b)))) (q (q (w 0xe0008009001a 0x29644f686951121 0x240018af90c8e 0x3d407c40038002) (w 0x2be43238809001a 0x173400380010012 0xe00084350006 0x2a7c05e80050945)) (q (w 0x4e41f580e5013e 0x99403580b914b2 0x4cc01e8047048a 0x20402d80b1047e) (w 0x4005800300aa 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1861 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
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
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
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
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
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
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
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
  intro h7 h31 h32 h55 h59 h61 h62 h67 h69 h79 h95 h96 h112 h126 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u3 := (R u67 Z88 67)
  have u71 := (R u7 Z300 7)
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),Z4110,(R (R (R u1 Z18 1) u2 2) u3 3),(R (R (R u1 Z18 1) u2 2) u3 3)⟩,(R u18 Z1297 18),Z2211,Z3489⟩,⟨(R u79 Z544 79),(R Z1472 u61 61),(R u63 Z2396 63),Z3706⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1802 34),Z2697,Z3876⟩,⟨(R u18 Z1077 18),Z2015,(R u62 Z2966 62),Z3997⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4128,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,Z1337,Z2241,Z3547⟩,⟨Z613,(R u62 Z1510 62),Z2525,Z3759⟩,⟨Z935,Z1854,(R (R Z2747 u119 119) u125 125),Z3906⟩,⟨(R u7 Z1132 7),(R Z2063 u112 112),Z3091,Z4027⟩⟩,⟨⟨⟨Z353,Z4146,Z353,Z353⟩,(R (R Z1392 u95 95) u123 123),(R Z2297 u61 61),Z3595⟩,⟨Z685,(R u34 (R u1 Z1663 1) 34),Z2604,Z3795⟩,⟨(R u18 Z973 18),(R u34 Z1906 34),Z2789,Z3928⟩,⟨(R u32 Z1199 32),(R (R Z2114 u73 73) u97 97),(R u62 Z3197 62),Z4046⟩⟩,⟨⟨(R u1 Z421 1),Z1423,Z2333,Z3644⟩,⟨(R u32 Z789 32),Z1754,Z2655,Z3840⟩,⟨Z1027,Z1958,(R Z2908 u119 119),Z3949⟩,⟨Z1248,(R u98 Z2152 98),Z3333,Z4081⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),(R Z4115 u112 112),(R u67 (R u65 Z128 65) 67),(R u67 (R u65 Z128 65) 67)⟩,(R u18 Z1306 18),(R (R Z2222 u111 111) u123 123),Z3496⟩,⟨Z548,Z1490,Z2450,Z3721⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1813 34),Z2707,Z3881⟩,⟨(R u18 Z1089 18),Z2021,(R u62 Z2977 62),Z4007⟩⟩,⟨⟨⟨Z247,(R Z4133 u112 112),Z247,Z247⟩,Z1349,Z2252,Z3572⟩,⟨Z617,Z1532,Z2541,Z3763⟩,⟨(R u67 Z949 67),Z1867,(R (R Z2752 u119 119) u125 125),Z3911⟩,⟨(R (R Z1177 u95 95) u119 119),Z2070,(R (R Z3096 u59 59) u64 64),Z4031⟩⟩,⟨⟨⟨Z396,Z4150,Z396,Z396⟩,(R u32 Z1399 32),(R Z2302 u61 61),Z3615⟩,⟨Z701,(R u34 Z1720 34),(R (R Z2620 u55 55) u59 59),Z3803⟩,⟨(R u82 Z997 82),(R u34 Z1918 34),Z2872,Z3932⟩,⟨Z1211,(R u34 Z2119 34),(R (R u62 (R Z3201 u61 61) 62) u64 64),Z4053⟩⟩,⟨⟨(R Z483 u2 2),Z1430,Z2342,Z3665⟩,⟨(R u32 Z793 32),(R Z1770 u3 3),Z2670,Z3854⟩,⟨Z1039,(R u7 Z1971 7),Z2932,Z3953⟩,⟨Z1259,(R u98 Z2163 98),Z3352,Z4091⟩⟩⟩,⟨⟨⟨⟨Z158,Z4119,Z158,Z158⟩,(R u82 Z1322 82),Z2228,Z3517⟩,⟨(R u67 Z558 67),(R (R Z1499 u95 95) u125 125),(R Z2459 u64 64),Z3726⟩,⟨(R u82 Z910 82),(R u98 Z1827 98),(R (R Z2722 u55 55) u61 61),Z3885⟩,⟨(R u82 Z1108 82),Z2029,Z2995,Z4017⟩⟩,⟨⟨⟨Z262,(R Z4137 u112 112),Z262,Z262⟩,(R (R Z1366 u31 31) u59 59),Z2259,Z3578⟩,⟨(R Z640 u15 15),(R u32 Z1618 32),(R u34 (R u18 Z2561 18) 34),Z3774⟩,⟨(R u67 Z953 67),Z1880,(R u62 Z2761 62),Z3915⟩,⟨Z1182,Z2086,Z3113,Z4038⟩⟩,⟨⟨⟨(R Z401 u71 71),Z4156,(R Z401 u71 71),(R Z401 u71 71)⟩,Z1404,(R (R Z2325 u111 111) u125 125),Z3619⟩,⟨(R u79 Z751 79),(R u98 Z1737 98),(R (R Z2641 u119 119) u123 123),Z3823⟩,⟨(R u82 Z1008 82),(R u98 Z1936 98),(R (R Z2881 u55 55) u64 64),Z3936⟩,⟨Z1218,(R u34 Z2128 34),Z3317,Z4057⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),(R Z1443 u96 96),(R u62 Z2349 62),Z3680⟩,⟨(R u32 Z797 32),(R u67 Z1781 67),Z2679,Z3861⟩,⟨Z1051,Z1985,(R (R Z2938 u59 59) u61 61),Z3957⟩,⟨Z1268,Z2179,Z3417,Z4099⟩⟩⟩,⟨⟨⟨⟨(R u67 Z176 67),(R Z4124 u112 112),(R u67 Z176 67),(R u67 Z176 67)⟩,(R u82 Z1329 82),Z2233,Z3536⟩,⟨Z588,(R u32 Z1503 32),Z2499,Z3739⟩,⟨Z917,(R u98 Z1839 98),Z2732,Z3900⟩,⟨(R u82 Z1120 82),Z2041,Z3071,Z4023⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4142,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1381,(R Z2274 u112 112),Z3589⟩,⟨(R u79 Z660 79),(R (R u32 (R Z1629 u31 31) 32) u64 64),(R u98 (R u82 Z2587 82) 98),Z3789⟩,⟨(R u67 Z963 67),(R (R Z1900 u69 69) u97 97),(R u62 Z2773 62),Z3922⟩,⟨(R u32 Z1191 32),Z2093,(R Z3121 u123 123),Z4042⟩⟩,⟨⟨⟨(R u1 Z414 1),Z4162,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u32 Z1412 32),Z2329,Z3635⟩,⟨(R (R (R u79 (R Z774 u71 71) 79) u95 95) u111 111),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2647,Z3831⟩,⟨(R u82 Z1012 82),(R u98 Z1943 98),(R u128 Z2900 128),Z3943⟩,⟨Z1235,(R u34 Z2137 34),Z3324,Z4061⟩⟩,⟨⟨Z516,Z1455,(R u63 Z2385 63),Z3691⟩,⟨(R u79 Z808 79),(R u67 Z1792 67),Z2690,Z3868⟩,⟨(R (R Z1070 u69 69) u81 81),(R (R (R Z2009 u71 71) u111 111) u119 119),(R (R Z2960 u123 123) u125 125),Z3983⟩,⟨(R (R Z1286 u73 73) u81 81),(R Z2193 u59 59),Z3456,Z4106⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z4111,(R u67 (R u65 Z116 65) 67),(R u67 (R u65 Z116 65) 67)⟩,(R u18 Z1299 18),(R (R Z2217 u111 111) u123 123),Z3491⟩,⟨(R u79 Z545 79),(R (R Z1473 u31 31) u61 61),(R u63 Z2399 63),Z3716⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1803 34),Z2699,Z3878⟩,⟨(R u18 Z1081 18),Z2016,Z2969,(R Z3999 u112 112)⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4129,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1341,Z2242,Z3553⟩,⟨Z614,(R u62 (R u32 Z1513 32) 62),(R (R Z2537 u81 81) u97 97),Z3760⟩,⟨(R Z938 u3 3),Z1855,(R (R Z2748 u119 119) u125 125),Z3907⟩,⟨(R u7 Z1141 7),Z2064,(R (R Z3092 u59 59) u64 64),Z4028⟩⟩,⟨⟨⟨(R u7 Z356 7),Z4147,(R u7 Z356 7),(R u7 Z356 7)⟩,(R (R Z1393 u95 95) u123 123),Z2298,Z3596⟩,⟨Z694,(R u34 (R u1 Z1666 1) 34),(R (R Z2615 u55 55) u59 59),Z3799⟩,⟨(R u18 Z981 18),(R u34 Z1910 34),(R Z2805 u126 126),Z3929⟩,⟨(R u32 Z1200 32),(R (R Z2115 u73 73) u97 97),(R (R u62 (R Z3198 u61 61) 62) u64 64),Z4047⟩⟩,⟨⟨(R u1 Z423 1),Z1424,(R u62 Z2337 62),Z3649⟩,⟨Z790,Z1763,Z2656,Z3847⟩,⟨Z1032,Z1959,Z2912,Z3950⟩,⟨Z1251,(R u98 Z2154 98),Z3335,Z4083⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z4116,(R u67 (R u65 Z129 65) 67),(R u67 (R u65 Z129 65) 67)⟩,(R u18 Z1308 18),Z2223,Z3498⟩,⟨(R u79 (R u67 Z555 67) 79),(R (R Z1495 u95 95) u125 125),Z2453,Z3722⟩,⟨(R u82 Z906 82),(R u34 Z1815 34),Z2710,Z3882⟩,⟨(R u18 Z1094 18),Z2025,(R u62 Z2978 62),Z4009⟩⟩,⟨⟨⟨Z249,(R Z4134 u112 112),Z249,Z249⟩,Z1355,Z2253,Z3574⟩,⟨Z618,Z1534,(R u34 (R u18 Z2551 18) 34),Z3764⟩,⟨Z950,Z1868,Z2753,Z3912⟩,⟨(R (R (R Z1179 u71 71) u95 95) u119 119),Z2076,(R u128 Z3108 128),Z4032⟩⟩,⟨⟨⟨Z398,Z4153,Z398,Z398⟩,(R u32 Z1400 32),Z2307,Z3616⟩,⟨Z720,(R u34 (R Z1729 u2 2) 34),Z2623,Z3806⟩,⟨(R u82 Z998 82),(R u34 Z1922 34),Z2875,Z3933⟩,⟨Z1212,(R u34 Z2122 34),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z4054⟩⟩,⟨⟨(R Z484 u2 2),Z1436,(R u62 Z2343 62),Z3670⟩,⟨(R u32 Z794 32),Z1777,Z2671,Z3858⟩,⟨Z1044,(R u7 Z1973 7),(R (R Z2933 u59 59) u61 61),Z3954⟩,⟨Z1260,Z2166,Z3384,Z4093⟩⟩⟩,⟨⟨⟨⟨Z159,Z4120,Z159,Z159⟩,(R u82 Z1323 82),Z2229,Z3521⟩,⟨Z565,Z1500,(R Z2460 u64 64),Z3733⟩,⟨(R u82 Z912 82),(R u98 Z1828 98),(R (R Z2724 u55 55) u61 61),Z3886⟩,⟨(R u82 Z1109 82),Z2031,Z3001,Z4018⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R Z4138 u112 112),(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,(R (R Z1367 u31 31) u59 59),Z2265,Z3579⟩,⟨(R u79 Z647 79),(R u32 Z1620 32),(R u98 (R u82 Z2577 82) 98),Z3784⟩,⟨(R u67 Z960 67),Z1881,(R u62 Z2762 62),Z3916⟩,⟨(R u32 Z1184 32),Z2088,(R u128 Z3114 128),Z4039⟩⟩,⟨⟨⟨(R Z402 u71 71),Z4158,(R Z402 u71 71),(R Z402 u71 71)⟩,(R u32 Z1406 32),(R (R Z2326 u111 111) u125 125),Z3620⟩,⟨(R (R u79 (R Z771 u71 71) 79) u95 95),(R u98 Z1739 98),(R (R Z2642 u119 119) u123 123),Z3826⟩,⟨(R u82 Z1009 82),(R u98 Z1937 98),(R (R Z2883 u55 55) u64 64),Z3937⟩,⟨Z1224,(R u34 Z2131 34),Z3318,Z4058⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),(R Z1445 u96 96),Z2362,Z3683⟩,⟨(R Z799 u15 15),Z1789,Z2680,Z3862⟩,⟨Z1053,(R (R Z2005 u111 111) u119 119),Z2947,Z3958⟩,⟨Z1274,Z2183,Z3439,Z4103⟩⟩⟩,⟨⟨⟨⟨(R u1 Z201 1),Z4125,(R u1 Z201 1),(R u1 Z201 1)⟩,(R u82 Z1331 82),Z2235,Z3539⟩,⟨Z590,(R u62 (R u32 Z1504 32) 62),Z2511,Z3741⟩,⟨Z922,(R u98 Z1841 98),Z2733,Z3901⟩,⟨(R u82 Z1121 82),Z2043,Z3085,Z4024⟩⟩,⟨⟨⟨(R u7 Z310 7),Z4143,(R u7 Z310 7),(R u7 Z310 7)⟩,(R Z1388 u95 95),(R Z2275 u112 112),Z3591⟩,⟨(R (R Z669 u69 69) u73 73),(R (R u32 (R Z1630 u31 31) 32) u64 64),Z2594,Z3791⟩,⟨Z970,(R (R Z1901 u69 69) u97 97),Z2776,Z3923⟩,⟨Z1192,Z2096,(R u62 Z3194 62),Z4043⟩⟩,⟨⟨⟨(R u1 Z415 1),Z4163,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u32 Z1413 32),Z2330,Z3637⟩,⟨(R (R (R u79 (R Z775 u71 71) 79) u95 95) u111 111),Z1746,Z2652,Z3833⟩,⟨Z1021,(R u98 Z1944 98),(R u128 Z2902 128),Z3944⟩,⟨Z1236,(R u98 Z2145 98),Z3325,Z4062⟩⟩,⟨⟨Z522,(R (R Z1469 u31 31) u61 61),(R u63 Z2388 63),Z3697⟩,⟨Z814,Z1799,Z2694,Z3873⟩,⟨(R (R Z1072 u69 69) u81 81),(R (R (R Z2010 u71 71) u111 111) u119 119),(R (R Z2961 u123 123) u125 125),Z3985⟩,⟨Z1288,(R Z2195 u59 59),Z3458,Z4107⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z4112,(R u67 (R u65 Z117 65) 67),(R u67 (R u65 Z117 65) 67)⟩,(R u18 Z1302 18),(R (R Z2219 u111 111) u123 123),Z3493⟩,⟨(R u67 Z546 67),Z1478,Z2446,Z3718⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1810 34),Z2700,Z3879⟩,⟨(R u18 Z1087 18),Z2019,(R u62 Z2971 62),Z4002⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4130,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1343,Z2247,Z3559⟩,⟨Z615,(R u62 (R u32 Z1515 32) 62),(R (R Z2538 u81 81) u97 97),Z3761⟩,⟨(R Z940 u3 3),Z1861,(R (R Z2750 u119 119) u125 125),Z3908⟩,⟨(R (R Z1151 u31 31) u55 55),Z2065,(R (R Z3093 u59 59) u64 64),Z4029⟩⟩,⟨⟨⟨(R u7 Z362 7),Z4148,(R u7 Z362 7),(R u7 Z362 7)⟩,Z1394,(R Z2299 u61 61),Z3613⟩,⟨Z695,(R u34 (R u1 Z1668 1) 34),(R (R Z2616 u55 55) u59 59),Z3800⟩,⟨(R u18 Z983 18),(R u34 Z1916 34),Z2859,Z3930⟩,⟨(R u32 Z1202 32),(R (R Z2116 u73 73) u97 97),(R (R u62 (R Z3199 u61 61) 62) u64 64),Z4048⟩⟩,⟨⟨(R u1 Z424 1),Z1428,(R u62 Z2339 62),Z3654⟩,⟨(R u32 Z791 32),(R Z1768 u3 3),Z2664,Z3848⟩,⟨Z1037,(R u7 Z1962 7),Z2921,Z3951⟩,⟨Z1254,(R u98 Z2157 98),Z3339,(R Z4085 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z4117,(R u67 (R u65 Z130 65) 67),(R u67 (R u65 Z130 65) 67)⟩,(R u82 Z1316 82),Z2224,Z3503⟩,⟨(R u79 (R u67 Z556 67) 79),(R (R Z1496 u95 95) u125 125),(R Z2456 u64 64),Z3724⟩,⟨(R u82 Z907 82),Z1824,Z2719,Z3883⟩,⟨(R u82 Z1103 82),Z2026,Z2989,Z4011⟩⟩,⟨⟨⟨Z251,(R Z4135 u112 112),Z251,Z251⟩,(R (R Z1363 u31 31) u59 59),Z2257,Z3575⟩,⟨Z628,(R (R Z1552 u96 96) u126 126),(R u34 (R u18 Z2557 18) 34),Z3765⟩,⟨(R u67 Z951 67),Z1874,(R u62 Z2755 62),Z3913⟩,⟨(R (R (R Z1180 u71 71) u95 95) u119 119),Z2077,(R u128 Z3110 128),Z4034⟩⟩,⟨⟨⟨Z399,Z4154,Z399,Z399⟩,(R u32 Z1401 32),Z2320,Z3617⟩,⟨Z722,(R u98 Z1735 98),Z2630,Z3813⟩,⟨(R u82 Z1000 82),Z1929,Z2878,Z3934⟩,⟨Z1214,(R u34 Z2125 34),(R u128 (R u127 Z3295 127) 128),Z4055⟩⟩,⟨⟨Z497,Z1440,Z2344,Z3671⟩,⟨Z795,(R u67 Z1779 67),Z2673,Z3859⟩,⟨Z1046,(R u7 Z1976 7),(R (R Z2934 u59 59) u61 61),Z3955⟩,⟨Z1262,Z2170,Z3399,Z4095⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4121,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,(R u82 Z1325 82),Z2230,Z3524⟩,⟨Z584,(R u32 Z1501 32),(R Z2461 u64 64),Z3735⟩,⟨(R u82 Z914 82),(R u98 Z1836 98),(R Z2725 u61 61),Z3895⟩,⟨(R u82 Z1113 82),Z2034,(R Z3016 u126 126),Z4020⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),(R Z4139 u112 112),(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,Z1369,Z2269,Z3582⟩,⟨(R u79 Z648 79),(R u32 Z1623 32),(R u98 (R u82 Z2583 82) 98),Z3786⟩,⟨Z961,Z1886,(R u62 Z2767 62),Z3918⟩,⟨(R u32 Z1187 32),Z2089,(R u128 Z3115 128),Z4040⟩⟩,⟨⟨⟨(R Z404 u71 71),Z4159,(R Z404 u71 71),(R Z404 u71 71)⟩,(R u32 Z1407 32),(R Z2327 u125 125),Z3632⟩,⟨(R (R u79 (R Z772 u71 71) 79) u111 111),(R u98 Z1740 98),(R (R Z2645 u119 119) u123 123),Z3829⟩,⟨(R u82 Z1010 82),(R u98 Z1938 98),(R (R Z2884 u55 55) u64 64),Z3938⟩,⟨Z1227,(R u34 Z2132 34),Z3319,Z4059⟩⟩,⟨⟨Z512,(R Z1446 u96 96),Z2364,Z3684⟩,⟨(R u79 Z804 79),(R u67 Z1790 67),Z2681,Z3864⟩,⟨Z1058,(R (R Z2006 u71 71) u111 111),Z2958,Z3959⟩,⟨(R (R Z1282 u73 73) u81 81),Z2188,Z3446,Z4104⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4126,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u82 Z1332 82),Z2236,Z3540⟩,⟨Z604,(R u62 Z1507 62),Z2512,Z3756⟩,⟨Z924,Z1850,Z2736,Z3902⟩,⟨Z1129,Z2044,Z3086,(R Z4025 u112 112)⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4144,(R u7 Z316 7),(R u7 Z316 7)⟩,(R (R Z1389 u95 95) u123 123),Z2276,Z3593⟩,⟨Z671,(R (R u32 (R Z1631 u31 31) 32) u64 64),Z2597,Z3792⟩,⟨(R u18 Z971 18),(R (R Z1903 u69 69) u97 97),Z2782,Z3924⟩,⟨(R u32 Z1196 32),Z2102,(R u62 Z3195 62),Z4044⟩⟩,⟨⟨⟨(R u1 Z417 1),Z4165,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1414,Z2331,Z3639⟩,⟨(R (R (R u79 (R Z776 u71 71) 79) u95 95) u111 111),Z1751,Z2653,Z3835⟩,⟨Z1023,(R u98 Z1948 98),(R u128 Z2903 128),Z3945⟩,⟨Z1242,(R u98 Z2148 98),Z3327,Z4063⟩⟩,⟨⟨Z528,(R (R Z1470 u31 31) u61 61),(R u63 Z2390 63),Z3703⟩,⟨(R (R Z829 u96 96) u112 112),(R u34 Z1800 34),Z2695,Z3874⟩,⟨(R (R Z1074 u69 69) u81 81),Z2011,(R (R Z2964 u123 123) u125 125),Z3993⟩,⟨(R u18 Z1290 18),(R Z2196 u59 59),Z3471,Z4108⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),Z4114,(R u67 (R u65 Z118 65) 67),(R u67 (R u65 Z118 65) 67)⟩,(R u18 Z1303 18),(R (R Z2221 u111 111) u123 123),Z3495⟩,⟨(R u67 Z547 67),Z1481,Z2448,Z3719⟩,⟨(R u18 Z891 18),(R u34 Z1811 34),Z2706,Z3880⟩,⟨(R u18 Z1088 18),Z2020,(R u62 Z2972 62),Z4005⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4131,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1344,Z2249,Z3560⟩,⟨Z616,(R u62 (R u32 Z1516 32) 62),(R (R Z2539 u81 81) u97 97),Z3762⟩,⟨(R Z941 u3 3),Z1866,(R Z2751 u125 125),(R Z3909 u112 112)⟩,⟨Z1156,Z2067,(R (R Z3094 u59 59) u64 64),Z4030⟩⟩,⟨⟨⟨Z379,Z4149,Z379,Z379⟩,(R u32 Z1395 32),(R Z2300 u61 61),Z3614⟩,⟨Z698,(R u34 (R u1 Z1669 1) 34),(R (R Z2619 u55 55) u59 59),Z3801⟩,⟨(R u18 Z985 18),(R u34 Z1917 34),Z2871,(R Z3931 u112 112)⟩,⟨Z1205,Z2117,(R (R u62 (R Z3200 u61 61) 62) u64 64),Z4051⟩⟩,⟨⟨(R u1 Z426 1),Z1429,(R u62 Z2341 62),Z3661⟩,⟨Z792,(R Z1769 u3 3),Z2665,Z3849⟩,⟨Z1038,(R u7 Z1965 7),Z2922,(R Z3952 u112 112)⟩,⟨Z1256,(R u98 Z2160 98),Z3341,Z4088⟩⟩⟩,⟨⟨⟨⟨(R (R u67 Z139 67) u71 71),Z4118,(R (R u67 Z139 67) u71 71),(R (R u67 Z139 67) u71 71)⟩,(R u82 Z1319 82),Z2226,Z3505⟩,⟨(R u79 Z557 79),(R (R Z1497 u95 95) u125 125),(R Z2458 u64 64),Z3725⟩,⟨(R u82 Z909 82),(R u98 Z1826 98),(R (R Z2721 u55 55) u61 61),Z3884⟩,⟨(R u82 Z1107 82),Z2028,Z2994,Z4013⟩⟩,⟨⟨⟨Z261,(R Z4136 u112 112),Z261,Z261⟩,(R (R Z1364 u31 31) u59 59),Z2258,Z3577⟩,⟨(R Z639 u15 15),(R u32 Z1617 32),(R u34 (R u18 Z2560 18) 34),Z3773⟩,⟨Z952,Z1877,Z2757,Z3914⟩,⟨(R (R (R Z1181 u71 71) u95 95) u119 119),Z2080,Z3111,Z4036⟩⟩,⟨⟨⟨(R Z400 u71 71),Z4155,(R Z400 u71 71),(R Z400 u71 71)⟩,Z1403,(R (R Z2323 u111 111) u125 125),Z3618⟩,⟨Z723,(R u98 Z1736 98),Z2636,Z3816⟩,⟨(R u82 Z1007 82),(R u98 Z1932 98),(R (R Z2880 u55 55) u64 64),Z3935⟩,⟨Z1215,(R u34 Z2126 34),(R u128 (R (R (R Z3316 u96 96) u112 112) u126 126) 128),(R Z4056 u112 112)⟩⟩,⟨⟨Z498,(R Z1442 u96 96),(R u62 Z2345 62),Z3672⟩,⟨(R u32 Z796 32),Z1780,Z2678,Z3860⟩,⟨Z1048,(R Z1979 u55 55),(R (R Z2935 u59 59) u61 61),Z3956⟩,⟨Z1265,Z2172,Z3412,Z4097⟩⟩⟩,⟨⟨⟨⟨(R u67 Z172 67),Z4122,(R u67 Z172 67),(R u67 Z172 67)⟩,(R u82 Z1328 82),Z2231,Z3525⟩,⟨Z587,(R u32 Z1502 32),Z2488,Z3737⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R u98 Z1837 98),(R (R Z2726 u55 55) u61 61),Z3896⟩,⟨(R u82 Z1115 82),Z2040,(R Z3017 u126 126),Z4022⟩⟩,⟨⟨⟨(R u7 Z303 7),Z4141,(R u7 Z303 7),(R u7 Z303 7)⟩,Z1370,(R Z2270 u112 112),Z3587⟩,⟨Z654,(R (R u32 (R Z1628 u31 31) 32) u64 64),(R u98 (R u82 Z2586 82) 98),Z3787⟩,⟨(R u67 Z962 67),Z1892,(R u62 Z2768 62),Z3920⟩,⟨(R u32 Z1190 32),Z2091,(R u128 Z3116 128),(R Z4041 u112 112)⟩⟩,⟨⟨⟨(R u1 Z408 1),Z4160,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u32 Z1411 32),(R (R Z2328 u111 111) u125 125),Z3633⟩,⟨(R (R (R u79 Z773 79) u95 95) u111 111),(R u98 Z1742 98),(R (R Z2646 u119 119) u123 123),Z3830⟩,⟨(R u82 Z1011 82),(R u98 Z1942 98),(R u128 Z2899 128),Z3941⟩,⟨(R Z1234 u96 96),(R u34 Z2134 34),Z3323,Z4060⟩⟩,⟨⟨Z515,Z1447,(R (R Z2379 u112 112) u126 126),Z3686⟩,⟨(R u79 Z805 79),(R u67 Z1791 67),Z2682,Z3866⟩,⟨Z1064,(R (R (R Z2008 u71 71) u111 111) u119 119),(R (R Z2959 u123 123) u125 125),Z3981⟩,⟨(R (R Z1285 u73 73) u81 81),(R Z2191 u59 59),Z3449,(R Z4105 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4127,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R u82 Z1334 82),Z2240,Z3543⟩,⟨Z610,(R u62 Z1509 62),Z2513,Z3758⟩,⟨Z926,Z1852,Z2745,Z3904⟩,⟨Z1130,Z2047,Z3087,Z4026⟩⟩,⟨⟨⟨(R (R u7 (R Z322 u3 3) 7) u15 15),Z4145,(R (R u7 (R Z322 u3 3) 7) u15 15),(R (R u7 (R Z322 u3 3) 7) u15 15)⟩,(R (R Z1390 u95 95) u123 123),Z2281,Z3594⟩,⟨Z674,(R (R u32 Z1632 32) u64 64),Z2598,Z3794⟩,⟨(R u18 Z972 18),Z1905,Z2783,Z3926⟩,⟨(R u32 Z1197 32),(R (R Z2112 u73 73) u97 97),(R u62 Z3196 62),Z4045⟩⟩,⟨⟨(R u1 Z420 1),Z1418,(R u62 Z2332 62),Z3641⟩,⟨Z777,Z1752,Z2654,Z3837⟩,⟨Z1025,(R u98 Z1949 98),(R u128 Z2905 128),Z3947⟩,⟨Z1247,(R u98 Z2151 98),Z3328,Z4079⟩⟩,⟨⟨(R u79 (R u67 Z543 67) 79),(R (R Z1471 u31 31) u61 61),(R u63 Z2394 63),Z3704⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1801 34),Z2696,Z3875⟩,⟨Z1076,Z2013,Z2965,Z3995⟩,⟨(R u18 Z1293 18),Z2200,Z3488,Z4109⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
