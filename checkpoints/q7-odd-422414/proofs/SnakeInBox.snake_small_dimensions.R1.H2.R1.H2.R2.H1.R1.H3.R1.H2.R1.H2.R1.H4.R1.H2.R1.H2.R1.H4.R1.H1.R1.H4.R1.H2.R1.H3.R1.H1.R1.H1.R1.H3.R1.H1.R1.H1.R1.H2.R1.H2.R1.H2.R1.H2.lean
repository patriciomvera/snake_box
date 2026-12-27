import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2451884 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 16107552880) (lf 155655) (lf 155655)) (lf 63225610018867) (lf 1761367) (lf 3416479)) (node (node (lf 10182981059645553156114) (lf 15435874405) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 1414162721943142426) (lf 53332555817037) (lf 3342661)) (node (lf 121508719730837) (lf 15638077641) (lf 958565) (lf 3309933)) (node (lf 2751782921) (lf 53331750412305) (lf 1974385) (lf 117657945423896))) (node (node (node (lf 1269901) (lf 117660227125306) (lf 1269901) (lf 1269901)) (lf 1482805) (lf 119311441649815) (lf 3408159)) (node (lf 47832447049751) (lf 21475295280) (lf 121510733389981) (lf 3244369)) (node (lf 10551960965571011592206) (lf 129207314784459) (lf 127558852821158) (lf 3408249)) (node (lf 1342130966025822242) (lf 132505178595473) (lf 1990771) (lf 117658213859356))) (node (node (node (lf 1171471) (lf 16107044931) (lf 1171471) (lf 1171471)) (lf 31339772698647) (lf 6510288969) (lf 3309867)) (node (lf 119307280490633) (lf 1630279) (lf 6376054815) (lf 3473755)) (node (lf 88521223381137) (lf 15906480331) (lf 1049465172316979368) (lf 3383707)) (node (lf 15906218155) (lf 63227757748243) (lf 7852679253) (lf 14630469662))) (node (node (node (lf 114908697043081) (lf 128657222615126) (lf 114908697043081) (lf 114908697043081)) (lf 3825655833) (lf 52232909905995) (lf 3473723)) (node (lf 50029859659795) (lf 126457663258823) (lf 15101272225) (lf 3342691)) (node (lf 125356406571176) (lf 12322848423588720623630) (lf 129758144315562) (lf 119856431841296)) (node (lf 7583703085) (lf 7852433491) (lf 7852630109) (lf 1876003)))) (node (node (node (node (lf 1543626759) (lf 113261912113206) (lf 1543626759) (lf 1543626759)) (lf 63225610002451) (lf 52232775721031) (lf 3547567)) (node (node (lf 116560313417877) (lf 16107044965) (lf 116560313417877) (lf 116560313417877)) (lf 846779546229620890) (lf 6241869901) (lf 3424585)) (node (lf 8117414157133615939724) (lf 15638012041) (lf 2007269) (lf 3441009)) (node (lf 11879653543) (lf 53331750363153) (lf 1657386792527921232) (lf 15369175064))) (node (node (node (lf 1400975) (lf 15369453626) (lf 1400975) (lf 1400975)) (lf 12416622771) (lf 972895731106496662) (lf 3178789)) (node (lf 12215058583) (lf 581699) (lf 1008927827197329564) (lf 3293523)) (node (lf 53328528793629) (lf 14698537163) (lf 1908841) (lf 3506553)) (node (lf 12550774955) (lf 132506252353737) (lf 1666395090623021106) (lf 15369207836))) (node (node (node (lf 43432789794823) (lf 123159127523406) (lf 43432789794823) (lf 43432789794823)) (lf 1396146124410372118) (lf 123709622509781) (lf 3162419)) (node (lf 7969714099905612644488) (lf 56630687948871) (lf 53332555800609) (lf 3293533)) (node (lf 123156108116112) (lf 15906611405) (lf 59930565173291) (lf 3506559)) (node (lf 15906218125) (lf 102158438020455122562727954) (lf 958549) (lf 15435874334))) (node (node (node (lf 7674638256168252850316) (lf 14630559834) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 466997) (lf 12765570287955624935450) (lf 3375425)) (node (lf 12550643867) (lf 5973286983) (lf 63229100089443) (lf 3457383)) (node (lf 10846928731713944436742) (lf 114912858267791) (lf 7584194667) (lf 126453501706256)) (node (lf 11216124826914660876304) (lf 6241820693) (lf 25502253148) (lf 16241279011)))) (node (node (node (node (lf 4764917767) (lf 12214640694) (lf 4764917767) (lf 4764917767)) (lf 92487031319405306755432466) (lf 52232641470487) (lf 3178773)) (node (node (lf 30238650343447) (lf 128658296356966) (lf 30238650343447) (lf 30238650343447)) (lf 102816283967642) (lf 6510321693) (lf 3342667)) (node (lf 18144022454287) (lf 58829979623499) (lf 1612345848116297798) (lf 3539313)) (node (lf 12416589993) (lf 123709085573325) (lf 16175177961) (lf 133051108442136))) (node (node (node (lf 1663147) (lf 133053390143546) (lf 1663147) (lf 1663147)) (lf 12685090997) (lf 53332287348821) (lf 3326245)) (node (lf 31338296188951) (lf 598083) (lf 6510338139) (lf 3424599)) (node (lf 53328528793617) (lf 1679437) (lf 7047274569) (lf 3375485)) (node (lf 15772016811) (lf 8855378520966094717072) (lf 134156727894226) (lf 133051376877596))) (node (node (node (lf 113811198713999) (lf 128656685744206) (lf 113811198713999) (lf 113811198713999)) (lf 828762948696850582) (lf 119311441666201) (lf 3359031)) (node (lf 7969822190145161560200) (lf 98530627489893313900199942) (lf 12986944728738600517664) (lf 3408225)) (node (lf 811043) (lf 1695823) (lf 1630362445917470762) (lf 9663922192)) (node (lf 792729753094504590) (lf 133605361377491) (lf 7852597337) (lf 1425443))) (node (node (node (lf 1812111379) (lf 131956025983066) (lf 1812111379) (lf 1812111379)) (lf 101717107974297) (lf 120410684874907) (lf 3506497)) (node (lf 119859250954395) (lf 5436416009) (lf 133606435250403) (lf 3211625)) (node (lf 127005875314855) (lf 114363102445710) (lf 7584194605) (lf 85772107743256)) (node (lf 132503030849705) (lf 16443416787) (lf 3162371) (lf 13825851470)))) (node (node (node (node (lf 110511187435657) (lf 131953610063926) (lf 110511187435657) (lf 110511187435657)) (lf 133603213631667) (lf 12617996333166656798742) (lf 3522841)) (node (node (lf 47830836371475) (lf 133056611369066) (lf 47830836371475) (lf 47830836371475)) (lf 103916332548252) (lf 123709890978005) (lf 3457359)) (node (lf 17044242358287) (lf 12175328519691929477186) (lf 128108608643271) (lf 3473779)) (node (lf 15637749897) (lf 132505178595529) (lf 16175145137) (lf 100066027552796))) (node (node (node (lf 13758505101) (lf 15033172035) (lf 13758505101) (lf 13758505101)) (lf 16443220149) (lf 5973401673) (lf 3309863)) (node (lf 84122774184073) (lf 1745097) (lf 6376087639) (lf 3342681)) (node (lf 6509830173) (lf 5436448781) (lf 108807456308923179341512744) (lf 3473789)) (node (lf 7315234859) (lf 63227757764691) (lf 1099011914909499570) (lf 12482723870))) (node (node (node (lf 44533509398543) (lf 123159664394326) (lf 44533509398543) (lf 44533509398543)) (lf 100617260679318) (lf 52233044189259) (lf 3522871)) (node (lf 50029859676187) (lf 127007486189767) (lf 15101305049) (lf 3539297)) (node (lf 1876137) (lf 52232238784583) (lf 130307900137643) (lf 102264245534736)) (node (lf 96768768655502) (lf 133055538446547) (lf 206715971502168) (lf 13825064995))) (node (node (node (lf 5570224147) (lf 126458870415456) (lf 5570224147) (lf 5570224147)) (lf 1531963) (lf 120960977551514) (lf 3195205)) (node (lf 10478164982626875817996) (lf 14564270279) (lf 1876069) (lf 3457387)) (node (lf 126456052383911) (lf 62127843434573) (lf 1080994218402152652) (lf 100065759117336)) (node (lf 1080961229026328744) (lf 16443482325) (lf 3260675) (lf 1425509))))) (node (node (node (node (node (lf 1161964990027153414) (lf 16241770610) (lf 1161964990027153414) (lf 1161964990027153414)) (lf 63225878454323) (lf 52232775721043) (lf 3449251)) (node (node (lf 99516339658901) (lf 15436914790) (lf 99516339658901) (lf 99516339658901)) (lf 103916399648923) (lf 6510321755) (lf 3162439)) (node (lf 6936696433977169445004) (lf 14027399305) (lf 1876195) (lf 3285391)) (node (lf 3825606697) (lf 62127843434513) (lf 62129722695729) (lf 119856968712216))) (node (node (node (lf 1400973) (lf 119859250413626) (lf 1400973) (lf 1400973)) (lf 3825639475) (lf 118211661586583) (lf 3440927)) (node (lf 47832446984199) (lf 21475295264) (lf 123709890928797) (lf 3342673)) (node (lf 1318945) (lf 14698520779) (lf 1044962122311188646) (lf 3424633)) (node (lf 102816082665643) (lf 132506252353741) (lf 1666395641519816786) (lf 119857237147676))) (node (node (node (lf 17043571204103) (lf 16241279043) (lf 17043571204103) (lf 17043571204103)) (lf 1396146674501828646) (lf 6510288921) (lf 3326251)) (node (lf 119309428007061) (lf 47834058006599) (lf 6375989279) (lf 3490139)) (node (lf 123705863938201) (lf 14832771277) (lf 1080992018976014504) (lf 3408255)) (node (lf 12685025453) (lf 63228026183699) (lf 7852679221) (lf 15033171998))) (node (node (node (lf 114910844559497) (lf 131955757547606) (lf 114910844559497) (lf 114910844559497)) (lf 466999) (lf 50033349713947) (lf 3506491)) (node (lf 50031738740763) (lf 126458200129735) (lf 15101206689) (lf 3359079)) (node (lf 1368103) (lf 12322848423588720590862) (lf 1062978719843958954) (lf 123154966773776)) (node (lf 3288670225) (lf 6241853525) (lf 208914994790492) (lf 15435874339)))) (node (node (node (node (lf 2617368583) (lf 117659958689846) (lf 2617368583) (lf 2617368583)) (lf 63225878437907) (lf 52232775720983) (lf 3383707)) (node (node (lf 1237015) (lf 16108003440) (lf 1237015) (lf 1237015)) (lf 103366643826858) (lf 6241869853) (lf 3162443)) (node (lf 8117414155484147122316) (lf 8560262142083443769480) (lf 1892455) (lf 3457393)) (node (lf 12416524455) (lf 62128917192721) (lf 1657386792527921200) (lf 126454038577176))) (node (node (node (lf 1663119) (lf 126456320278586) (lf 1663119) (lf 1663119)) (lf 12685058227) (lf 118761685827734) (lf 3195173)) (node (lf 14362542231) (lf 614467) (lf 1008927827197264028) (lf 3342675)) (node (lf 2214846489) (lf 15772278987) (lf 7584161895) (lf 3539321)) (node (lf 15772000427) (lf 123709085524113) (lf 134706483716275) (lf 126454307012636))) (node (node (node (lf 1216014781417381894) (lf 13825253454) (lf 1216014781417381894) (lf 1216014781417381894)) (lf 101717107957911) (lf 119311441764505) (lf 3277107)) (node (lf 7969822190145161576596) (lf 47834057990151) (lf 53332555735073) (lf 3342685)) (node (lf 319523) (lf 14832738445) (lf 59930564976683) (lf 3539327)) (node (lf 97318524510375) (lf 120410953392339) (lf 958517) (lf 15704342558))) (node (node (node (lf 7674638256168252850312) (lf 15369715802) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 466985) (lf 12765570287405265141786) (lf 3408193)) (node (lf 14698127515) (lf 7047028807) (lf 106993846205060452603936802) (lf 3506535)) (node (lf 10847144904496058220550) (lf 114363102478534) (lf 7315742797) (lf 128652524994576)) (node (lf 97318524526737) (lf 7852433429) (lf 3129438) (lf 12215238710)))) (node (node (node (node (lf 4765048839) (lf 15369420854) (lf 4765048839) (lf 4765048839)) (lf 102816619602099) (lf 47834326425623) (lf 3211543)) (node (node (lf 47830836387863) (lf 131956831289446) (lf 47830836387863) (lf 47830836387863)) (lf 103916399665309) (lf 6241820701) (lf 3359055)) (node (lf 52229017165851) (lf 58829979639883) (lf 1612345848116297766) (lf 3359091)) (node (lf 11879653513) (lf 132505178595533) (lf 16175177937) (lf 10469228572))) (node (node (node (lf 909820593553129612) (lf 13825065027) (lf 909820593553129612) (lf 909820593553129612)) (lf 12416622741) (lf 5973401685) (lf 3162407)) (node (lf 48932092911641) (lf 630857) (lf 6510338135) (lf 3490135)) (node (lf 6509830175) (lf 5436448843) (lf 7047274537) (lf 3391869)) (node (lf 15772115115) (lf 8855446076609772716176) (lf 134156727894194) (lf 286750))) (node (node (node (lf 13892968591) (lf 131955220676686) (lf 13892968591) (lf 13892968591)) (lf 101167352135846) (lf 123709622493337) (lf 3408183)) (node (lf 1269787) (lf 98531217785703672605851654) (lf 12986944728738600452128) (lf 3440993)) (node (lf 10773348927599370633250) (lf 44535523139655) (lf 1630362445917274154) (lf 9663963152)) (node (lf 96768768688294) (lf 119861130461395) (lf 7852597305) (lf 12214255651))) (node (node (node (lf 3422724115) (lf 133055537627226) (lf 3422724115) (lf 3422724115)) (lf 101717107875993) (lf 120960977617098) (lf 3522881)) (node (lf 1286173) (lf 7047159881) (lf 128658297356515) (lf 3309929)) (node (lf 127005875364007) (lf 113813011087502) (lf 110016382146554406048989228) (lf 10200793112)) (node (lf 132503030849681) (lf 14295916693) (lf 3187075) (lf 14362722390)))) (node (node (node (node (lf 110512261243017) (lf 133053121708086) (lf 110512261243017) (lf 110512261243017)) (lf 102266796671155) (lf 12617996332616565440534) (lf 3244315)) (node (node (lf 47832446984211) (lf 133057014022256) (lf 47832446984211) (lf 47832446984211)) (lf 103916332482716) (lf 123709890977997) (lf 3490127)) (node (lf 10551960966121102983190) (lf 120410416455883) (lf 128108608413863) (lf 3539315)) (node (lf 1400875) (lf 114912858284177) (lf 132506789224625) (lf 102265050841116))) (node (node (node (lf 13758603405) (lf 1876035) (lf 13758603405) (lf 13758603405)) (lf 9002857885867424759956) (lf 5973401625) (lf 3326247)) (node (lf 101715094462613) (lf 1745101) (lf 6376087631) (lf 3359067)) (node (lf 2214797329) (lf 7315628109) (lf 132506789404873) (lf 3506557)) (node (lf 7315267629) (lf 63228026200147) (lf 133605831098546) (lf 548894))) (node (node (node (lf 82209907429036952849072136) (lf 14362124374) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 1515577) (lf 51133398278219) (lf 3359035)) (node (lf 50029725442067) (lf 127008023060679) (lf 15101305041) (lf 3162467)) (node (lf 1482925) (lf 44535523106831) (lf 129758144512202) (lf 9664225296)) (node (lf 96218677297294) (lf 1744981) (lf 206715971502136) (lf 14362001443))) (node (node (node (lf 3422773267) (lf 128657893703776) (lf 3422773267) (lf 3422773267)) (lf 172627285393450) (lf 120410617757850) (lf 3227973)) (node (lf 121508719730843) (lf 15638012103) (lf 827491) (lf 3506539)) (node (lf 126456052433063) (lf 53331750412361) (lf 1080994218402152620) (lf 102264782405656)) (node (lf 1080961228892078224) (lf 14832803989) (lf 3293443) (lf 1876142))))) (node (node (node (node (node (lf 1006706695) (lf 102266795671606) (lf 1006706695) (lf 1006706695)) (lf 32439284424723) (lf 48934106587207) (lf 3482023)) (node (node (lf 117108525703317) (lf 15704342629) (lf 117108525703317) (lf 117108525703317)) (lf 103916399583387) (lf 53332555816989) (lf 3211591)) (node (lf 8117288054694580748428) (lf 15638143177) (lf 1908965) (lf 3375473)) (node (lf 7046832169) (lf 53331750395921) (lf 62129722499121) (lf 123155503644696))) (node (node (node (lf 1663117) (lf 123157785346106) (lf 1663117) (lf 1663117)) (lf 7852171315) (lf 118761685926086) (lf 3490079)) (node (lf 84023517546404981246148614) (lf 21475229728) (lf 123709890863261) (lf 3162451)) (node (lf 18144022470673) (lf 15772262603) (lf 127558852591782) (lf 3449251)) (node (lf 11745468587) (lf 123709085556881) (lf 1666395641519816754) (lf 123155772080156))) (node (node (node (lf 43431850270727) (lf 117661569302606) (lf 43431850270727) (lf 43431850270727)) (lf 1396146674501828630) (lf 5973286937) (lf 3211569)) (node (lf 119309428007049) (lf 56630151028807) (lf 1843297) (lf 3539291)) (node (lf 123705863938193) (lf 15906513101) (lf 1925227) (lf 3441023)) (node (lf 15906250925) (lf 102157552558725185994768402) (lf 7852679253) (lf 827422))) (node (node (node (lf 6493974569610265067656) (lf 133055269191766) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 3825655849) (lf 12765570287955625001034) (lf 3522875)) (node (lf 50031738707987) (lf 1646665) (lf 1013430876934635680) (lf 3408231)) (node (lf 56628540153895) (lf 12322848423038629232654) (lf 129207784521898) (lf 9664503824)) (node (lf 7583703081) (lf 7852466261) (lf 25502318700) (lf 15704342563)))) (node (node (node (node (lf 4764852231) (lf 119858981978166) (lf 4764852231) (lf 4764852231)) (lf 92484965266054652776169490) (lf 48934106488855) (lf 3244303)) (node (node (lf 17044108140563) (lf 16241279077) (lf 17044108140563) (lf 17044108140563)) (lf 103366643826842) (lf 6510321749) (lf 3244363)) (node (lf 8117414157133615890572) (lf 1663051) (lf 57731273482311) (lf 3482023)) (node (lf 11342766217) (lf 101553310987325458780586000) (lf 1657386792527724592) (lf 128653061865496))) (node (node (node (lf 1400987) (lf 128655343566906) (lf 1400987) (lf 1400987)) (lf 12148170901) (lf 118211594469526) (lf 3227941)) (node (lf 14362787991) (lf 680003) (lf 995415378645057692) (lf 3359063)) (node (lf 53328528793625) (lf 15772377291) (lf 62129454243913) (lf 3187075)) (node (lf 12550791339) (lf 132505178546321) (lf 134706483585203) (lf 128653330300956))) (node (node (node (lf 11745239183) (lf 15369617486) (lf 11745239183) (lf 11745239183)) (lf 101717107859607) (lf 123709622509769) (lf 3309875)) (node (lf 7969822186296669536392) (lf 56630151012359) (lf 53332287299617) (lf 3318163)) (node (lf 352291) (lf 15906480269) (lf 58830516477995) (lf 83572547584016)) (node (lf 97318524477583) (lf 133605092925651) (lf 134706483601589) (lf 16107044894))) (node (node (node (lf 7674638256168252833928) (lf 126458467762266) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 466969) (lf 121510733439179) (lf 3440961)) (node (lf 120409073885339) (lf 5973352521) (lf 106994141352965631956762658) (lf 3539303)) (node (lf 100617059377319) (lf 936862535504150670) (lf 7315742765) (lf 131951059927056)) (node (lf 132503030849709) (lf 14564368595) (lf 1974497) (lf 12483674170)))) (node (node (node (node (lf 1122313) (lf 126456051843126) (lf 1122313) (lf 1122313)) (lf 133602945179827) (lf 12617996333166656897094) (lf 3375385)) (node (node (lf 47832447000599) (lf 133056342933606) (lf 47832447000599) (lf 47832447000599)) (lf 103916399599773) (lf 6241755165) (lf 3408207)) (node (lf 18144022421519) (lf 12175256455500821782594) (lf 1612345848116068390) (lf 3391859)) (node (lf 15637815465) (lf 114912858316945) (lf 16175177905) (lf 10469269532))) (node (node (node (lf 10537279629) (lf 14362001475) (lf 10537279629) (lf 10537279629)) (lf 16443187381) (lf 53332287348809) (lf 3211559)) (node (lf 84628054252200188107210772) (lf 11953940565911115726914) (lf 6510338127) (lf 3539287)) (node (lf 2214830105) (lf 6241755211) (lf 7584161865) (lf 3416479)) (node (lf 1417261) (lf 1728595) (lf 134156727763122) (lf 1425438))) (node (node (node (lf 1187857) (lf 133054732320846) (lf 1187857) (lf 1187857)) (lf 101167352135830) (lf 123709622395033) (lf 3424567)) (node (lf 17044376608787) (lf 98531217821732469624815622) (lf 12986944728738332016672) (lf 3490145)) (node (lf 1417385) (lf 52232238784587) (lf 1630361895557480490) (lf 11678122000)) (node (lf 792729753094504590) (lf 133055269994707) (lf 7852466233) (lf 12482723875))) (node (node (node (lf 1812127763) (lf 15033213024) (lf 1812127763) (lf 1812127763)) (lf 101717040857256) (lf 990912328639266970) (lf 3547567)) (node (lf 51129505521691) (lf 99135754527527676485877768) (lf 133056343867619) (lf 3359083)) (node (lf 100067236446375) (lf 1712209) (lf 132507057873101) (lf 10200834072)) (node (lf 132503030833297) (lf 14832836821) (lf 3195139) (lf 14631157850)))) (node (node (node (node (lf 109962438246537) (lf 12482797626) (lf 109962438246537) (lf 109962438246537)) (lf 133053122248883) (lf 119311441748167) (lf 3490077)) (node (lf 30238650327047) (lf 103915929829532) (lf 123709890977949) (lf 3539279)) (node (lf 10551960966121102983182) (lf 129206509478091) (lf 127008828350631) (lf 3252619)) (node (lf 58827831877675) (lf 132506252353743) (lf 16174948529) (lf 10469531676))) (node (node (node (lf 95118293082253) (lf 15435874371) (lf 95118293082253) (lf 95118293082253)) (lf 1499191) (lf 6510288981) (lf 3162411)) (node (lf 119307280507029) (lf 1876181) (lf 6376087583) (lf 3391835)) (node (lf 6509830169) (lf 14027432139) (lf 132506789404841) (lf 3539325)) (node (lf 11879686315) (lf 63228026216531) (lf 2007157) (lf 13825064990))) (node (node (node (lf 114908697059469) (lf 15369683030) (lf 114908697059469) (lf 114908697059469)) (lf 3825655861) (lf 51133398278171) (lf 3391803)) (node (lf 50031738724379) (lf 127008023109831) (lf 15101304993) (lf 3228003)) (node (lf 1876141) (lf 43435743043599) (lf 129758144512170) (lf 113259361976336)) (node (lf 1450033) (lf 5973385299) (lf 206715971371064) (lf 14630469667))) (node (node (node (lf 5570256915) (lf 131956428636256) (lf 5570256915) (lf 5570256915)) (lf 172627285393434) (lf 1810525) (lf 3260741)) (node (lf 121508719763613) (lf 13490512009) (lf 860261) (lf 3539307)) (node (lf 1384489) (lf 62127843434569) (lf 1067481769849749676) (lf 10201096216)) (node (lf 1466419) (lf 16443416725) (lf 3326211) (lf 15436464230))))) (node (node (node (node (node (lf 2617319431) (lf 12214362166) (lf 2617319431) (lf 2617319431)) (lf 63225878470707) (lf 48934106587159) (lf 3514795)) (node (node (lf 116560313385109) (lf 15705350250) (lf 116560313385109) (lf 116560313385109)) (lf 102816351084699) (lf 6241869909) (lf 3342663)) (node (lf 8117414157133615939732) (lf 14564270217) (lf 1941733) (lf 3408241)) (node (lf 7046897705) (lf 62128917192777) (lf 62129454063665) (lf 10201374744))) (node (node (node (lf 1269903) (lf 12483076154) (lf 1269903) (lf 1269903)) (lf 7852204085) (lf 118761685926038) (lf 3522847)) (node (lf 118209782161559) (lf 175925618933792) (lf 1008927827197329612) (lf 3277139)) (node (lf 2214846493) (lf 129207314800843) (lf 127008761233574) (lf 3473785)) (node (lf 129204361732267) (lf 132505178579089) (lf 1666395641519685682) (lf 10469810204))) (node (node (node (lf 43432789811215) (lf 119860592590926) (lf 43432789811215) (lf 43432789811215)) (lf 1396146674501730326) (lf 103971162662587912732344344) (lf 3244337)) (node (lf 6789122479188201341064) (lf 56630687899719) (lf 53332555800657) (lf 3244381)) (node (lf 123705863905425) (lf 14027432077) (lf 59930565173323) (lf 3473791)) (node (lf 15906349229) (lf 102158438002440724053245970) (lf 7852679221) (lf 1875998))) (node (node (node (lf 7674566190327676371080) (lf 123159932829786) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 3825655833) (lf 12765570287955625000986) (lf 3350935)) (node (lf 10404224882845128286226) (lf 5436416071) (lf 1859683) (lf 3424615)) (node (lf 56628540137479) (lf 114912858300615) (lf 1941613) (lf 15369109520)) (node (lf 7583703057) (lf 7852499029) (lf 25502318684) (lf 16107044899)))) (node (node (node (node (lf 2617434119) (lf 123157516910646) (lf 2617434119) (lf 2617434119)) (lf 92487031301390908245950482) (lf 52232641470535) (lf 3457297)) (node (node (lf 17044108140551) (lf 16242221170) (lf 17044108140551) (lf 17044108140551)) (lf 103366643761306) (lf 6510321741) (lf 3293515)) (node (lf 18144022454295) (lf 50033081294923) (lf 57731273252903) (lf 3506545)) (node (lf 15637749927) (lf 101553901350691461164236816) (lf 1657386792259289136) (lf 131951596797976))) (node (node (node (lf 1663131) (lf 131953878499386) (lf 1663131) (lf 1663131)) (lf 16443154611) (lf 1777753) (lf 3309861)) (node (lf 1253401) (lf 811075) (lf 1008927826794610844) (lf 3408215)) (node (lf 2214846481) (lf 1053962173398221003) (lf 62129454243881) (lf 3219847)) (node (lf 129205167055019) (lf 132506252353681) (lf 133605898215603) (lf 131951865233436))) (node (node (node (lf 13892722831) (lf 126457662455886) (lf 13892722831) (lf 13892722831)) (lf 100617327796375) (lf 123709622509721) (lf 3326259)) (node (lf 7969822190145161576584) (lf 56630687883271) (lf 12986944728738600517712) (lf 3375457)) (node (lf 417827) (lf 8707854109071898132620) (lf 1630362445917470794) (lf 85771570872336)) (node (lf 96218744414351) (lf 133605361361107) (lf 134705476960436) (lf 16241279006))) (node (node (node (lf 1543675923) (lf 128657491050586) (lf 1543675923) (lf 1543675923)) (lf 3825541145) (lf 121510733373595) (lf 3473729)) (node (lf 14698373275) (lf 7047094345) (lf 106994141370980030466244642) (lf 3178857)) (node (lf 127005338443943) (lf 114363102478478) (lf 7584194637) (lf 133050571571216)) (node (lf 97318524493969) (lf 14832804051) (lf 1966304) (lf 1425475)))) (node (node (node (node (lf 92919001391241) (lf 128655075131446) (lf 92919001391241) (lf 92919001391241)) (lf 133603213615283) (lf 12617996333166656897046) (lf 3490073)) (node (node (lf 30238650327059) (lf 131957099724906) (lf 30238650327059) (lf 30238650327059)) (lf 103916332548268) (lf 105180088500219139439820828) (lf 3440975)) (node (lf 52229017165847) (lf 12175328513094859710530) (lf 1612345298024710182) (lf 3424627)) (node (lf 15637881001) (lf 123709085573321) (lf 132507057660081) (lf 11678220316))) (node (node (node (lf 11611021453) (lf 14630469699) (lf 11611021453) (lf 11611021453)) (lf 12685058197) (lf 6510288983) (lf 3260711)) (node (lf 84628054252200188107210760) (lf 1679561) (lf 6510338079) (lf 3178841)) (node (lf 2214830097) (lf 6241787981) (lf 7584161833) (lf 3441021)) (node (lf 3288703019) (lf 50033618231379) (lf 1099011914909499570) (lf 12214255646))) (node (node (node (lf 44532435656719) (lf 119861129461846) (lf 44532435656719) (lf 44532435656719)) (lf 101167352037526) (lf 1794139) (lf 3506487)) (node (lf 32437673631771) (lf 118211393167559) (lf 123709890961617) (lf 3514795)) (node (lf 1482921) (lf 44535523139599) (lf 130307900334283) (lf 100065222246416)) (node (lf 96768768688270) (lf 133055538430163) (lf 7047159865) (lf 548899))) (node (node (node (lf 3422740499) (lf 15369764960) (lf 3422740499) (lf 3422740499)) (lf 101716906541208) (lf 120960977617050) (lf 3178821)) (node (lf 10478164982626875818004) (lf 14027399367) (lf 133056612303075) (lf 3391851)) (node (lf 126455515512999) (lf 53331750412365) (lf 132507057873069) (lf 11678187544)) (node (lf 132503030800529) (lf 16443449557) (lf 3227907) (lf 15033811040)))) (node (node (node (node (lf 109962438312073) (lf 113262180548666) (lf 109962438312073) (lf 109962438312073)) (lf 133053390684339) (lf 119311441748119) (lf 3359007)) (node (lf 47830836371463) (lf 3825606689) (lf 121510733455517) (lf 3211601)) (node (lf 10551960966121102950414) (lf 13893214411) (lf 127558852821190) (lf 3375481)) (node (lf 1342104577746755618) (lf 123709085573265) (lf 1085497268139327664) (lf 113260167282716))) (node (node (node (lf 112710479126669) (lf 15704342595) (lf 112710479126669) (lf 112710479126669)) (lf 31339772796951) (lf 5973385241) (lf 3244331)) (node (lf 119307280507017) (lf 125358554317000) (lf 6376054863) (lf 3440987)) (node (lf 6509830161) (lf 14832738507) (lf 8855486620552901755048) (lf 3359103)) (node (lf 12684992683) (lf 50033618214931) (lf 958579) (lf 14362001438))) (node (node (node (lf 97316511015049) (lf 126458199326806) (lf 97316511015049) (lf 97316511015049)) (lf 3825655861) (lf 51133398212635) (lf 3440955)) (node (lf 32437673615379) (lf 117661570236615) (lf 15101272273) (lf 3309923)) (node (lf 1876149) (lf 12322848423588720623686) (lf 1062978719843958954) (lf 117657408552976)) (node (lf 3288702993) (lf 6241820755) (lf 206715166064696) (lf 15033172003))) (node (node (node (lf 5570453523) (lf 133055940280416) (lf 5570453523) (lf 5570453523)) (lf 172627285327898) (lf 53332555817045) (lf 3293509)) (node (lf 121506572181645) (lf 14564335817) (lf 893029) (lf 3244397)) (node (lf 3288670247) (lf 62128917192783) (lf 1080994217999302828) (lf 113259898847256)) (node (lf 32439284441139) (lf 9003002018649834406036) (lf 3350935) (lf 15704899690))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d5244ec3d10849 0x12d41af489f83ce 0xabc28848a186fe 0x16b421348a38552) (w 0x54428945ad84aa 0xbfc15f48a58296 0xdcc17b836e914f 0x22ae44f858e9153)) (q (w 0x187a456c7410dc5 0x22be334861f8e82 0x19a2458c52b10f1 0x38c08d48b38e82) (w 0x22de014836e916b 0x14445cc39506dd 0x19ce30486729177 0x189415386070ce1))) (q (q (w 0x22fe3928722917b 0x1c9438448c18cda 0x38c41248c38e46 0x231e278851e918b) (w 0x1b4a464c451057d 0x1352391c7230e4a 0x1762465c133096e 0x38c41548cd8a56)) (q (w 0x187c36748cf90da 0x234e3a485ea91a3 0x235e31288d58c0e 0x1cfc2f548d9823e) (w 0x237638f88db8c16 0x1b3a46fc7410e3d 0x1d0439f48e18e82 0x17ac472c6cf11c7)))) (q (q (q (w 0x1c7a474c4d511cf 0x233428888eb915a 0x1d0432d48ed8a56 0x1d42477c6cf0cb7) (w 0x18ba478c7cd0716 0xad40a9867f0d9a 0x23d646e85dc91e7 0x23de2ee88c1054d)) (q (w 0x145c47cc6050dd1 0x23f60c5825491f7 0x2332471c8e30e3d 0x1c7c2ed48ff91ba) (w 0x237e46f86509203 0x952481c32708e5 0x63c2a1490584b6 0x24261e88472920f))) (q (q (w 0xdc4485c33d114d 0x243e3a08704921b 0xafa488c02b06e1 0x1f2a489c3950736) (w 0x22a417149158266 0x1824313491786e6 0x24660cd855c8c4f 0x95248dc1af03b5)) (q (w 0x864145491d8432 0x24861608372923f 0x1ee2491c2c10829 0x952492c7b5035e) (w 0x38c08e49278116 0x243648683729253 0x1494495c19704a5 0x14ac455492d82e2))))) (q (q (q (q (w 0x12c425b87c09157 0x219c25e87c2925f 0x4bc3b1492f925e 0x175c2c749318266) (w 0x24d61cf83709267 0x83c314872d0c91 0x98c121464982a6 0xbec28d8540926f)) (q (w 0x8d611a85ce9273 0x10aa49dc5cb0bc9 0x1b8a49ec2f705fe 0x25062c4893f921e) (w 0x14ac2ef88c30b15 0xe4c15f49438ad2 0x15824a2c2f705c2 0x15dc4a3c1d70056))) (q (q (w 0x47a4a4c1a703da 0x86a4a5c12d0122 0x196c334494d8452 0x4cc151827b129f) (w 0x242e1f6890a92a3 0x1b1c4a9c71d0cf5 0x1482363c497056a 0x22bc08f495582e6)) (q (w 0x1cd43684957854a 0x182c39849598e66 0x257636b86d492b7 0x1c3434c495f8ce2) (w 0x1a6e36b869a92c3 0x134a301c6030ca9 0x1cd4335465591a2 0x259615289638e66)))) (q (q (q (w 0x1aea4b3c4b90f81 0x25ae36789698e82 0x19724b6c6070cc5 0x25c6310896f8e6a) (w 0x208a4b6c96d0d85 0x1cc24b9c0e901d6 0x17fc340497592d2 0x25e61cb82be92ef)) (q (w 0x25e24bdc2dd06d5 0x1d142f549798936 0x232622588c892fb 0x21124bfc391057d) (w 0x1efa4c0c7bd0982 0x26044c1c4c3097e 0x26163a086509303 0x19a24c3c8c10bb9))) (q (q (w 0x7f413e4985930a 0x262e39286b09313 0x188a4c6c7410d59 0x1c343a3498f8c06) (w 0x264e0d281d69323 0x9624cac2631015 0x10dc405499782e6 0x1cd43994999901e)) (q (w 0x181e30386249337 0x203a312c8b30d59 0x21740b0499d84c6 0x268633b82b4933f) (w 0x17fe0a985ff0c61 0x1f0a318c05303b5 0x16ca4d1c4c10966 0x269e28189a58a12)))))) (q (q (q (q (q (w 0xa2a4d4c42306e5 0x26b614689ab805a 0x15724d7c1af0ac1 0x1d0434949b189e2) (w 0x26d639a86bc9367 0x13c42dd49b78d5e 0x26ee02983709373 0x8dc1fd81010111)) (q (w 0x1ed426087f2937b 0xdc4015836a937f 0x1f1c260885c9383 0x1fc426187b49387) (w 0x259e4b387be938b 0x259c26084bd10ad 0x271e194847292cf 0x76a4e4c1730a49))) (q (q (w 0x273601889cb82e6 0x14c1b8836f05c6 0x27461de886c939f 0x17ac15288b30e7d) (w 0x274e29585149167 0x1efa45ec8bd023d 0x27564d18859096e 0x275e43c84b70f91)) (q (w 0x1f3c4ecc4e90f95 0x2776274887a93b7 0x277e4ed84b710fe 0x21da044c22d0111) (w 0x16c2116c7c7096e 0x75a4f0c5030a12 0x279602989e3835a 0x20ac3e480d70f55)))) (q (q (q (w 0x1d2636b874893cf 0x13da4f4c6050e15 0x1fca4f5c02f0ac2 0x122c43349ed886e) (w 0xd142bf49ef8f4a 0xaec1d949f18a0e 0x1d0437a49f38572 0x1c5a4fbc71f13eb)) (q (w 0x27e632f87178e4a 0x27ee011802900c9 0x1c4a37ac90f0de9 0x27fe33489fd8e82) (w 0x28060aa815b04e9 0x179c4b1c9630545 0x28164fa87309407 0x27f43824a078a9e))) (q (q (w 0x1c5439a86529413 0x256e4ad87129417 0x15f2506c71f0bbd 0x8c41464a0f8a0e) (w 0x266c3904a118452 0x28562ed85e31427 0x285e151894f04f9 0x18a450cc72d0be1)) (q (w 0x177250dc1530006 0x110c2ee4a1d8b82 0x288639a8714943f 0x912511c9fd0e3d) (w 0x1c7c32985dd0816 0x1c4c38a860b0c02 0x91446f85dc8817 0x102c2d384110806))))) (q (q (q (q (w 0x10460b185168817 0x180638a87350dc9 0x942183c3070039 0x17c4001425183fa) (w 0x266c38345f18be6 0x1c4e2df85a68be7 0x1faa38ac3ef095d 0xe6415f48df84c6)) (q (w 0x18263048664944b 0x13d250fc267143d 0x196c39844f58a06 0x1592514c27d144f) (w 0x1592515c02d005e 0x102a516c0290056 0x14ac2ef440b8b7e 0x1a4e4878692945f))) (q (q (w 0x1ef2302c6050cdd 0x1f0a487c4b5096e 0x243e48788490986 0x1c2a518c92f064e) (w 0x163415386058c0a 0x28d610385a89467 0x28de3fb84b70f69 0x28e615189850489)) (q (w 0x54c352872d0c51 0x28f60298a369477 0x28fe43d84b70f95 0x198437cc70d0df1) (w 0x6fc0e181d69483 0x29160c481d69487 0x1bda523c20704f9 0x29042a846f78e6a)))) (q (q (q (w 0x182413d4a4184fe 0x1a9639686a49493 0x1cb43454a4b8cee 0xad418a86770d17) (w 0x25e624c8978949b 0x17a2527c89f1001 0x26343824a518ad2 0xb5c22482be94a7)) (q (w 0xb8252ac42d084e 0x295e216842705f2 0x296622682d70855 0x163252dc3d108f5) (w 0x1c943734a5d8ad2 0x23f647e817694bf 0xdba530c2dd06e5 0x126c15f4a63804e))) (q (q (w 0x299e24d847294cb 0x109c534c3f5057d 0xdaa535c343127a 0xbe42134a6d85ae) (w 0x29c619f847694df 0x10aa539c15b03f5 0x113415f490b9216 0x7f412c4a758892)) (q (w 0x29e60aa827694ef 0x299253dc3ef057d 0x1cd43574a7d8932 0x2a0621d85dc94ff) (w 0x17a2541c3670849 0x1be42a94a07940e 0x25fe1cb897e950b 0x5da543c39d06d5))))))) (q (q (q (q (q (q (w 0x23f412c4a898316 0x2a3639885e89517 0x286433b460b8c16 0x286a50cc2b50006) (w 0x173a547c1ff040a 0xea415f4a918472 0x2a5610c82589527 0x2a5e3f884bf0fe5)) (q (w 0x23ca54cc2190521 0x1fd254dc5cb0b92 0x13ca54ec7f30972 0x12d43fb44f38a06) (w 0xbe416f4a9f8fe2 0x12a415d84aa9543 0x12ae01783728953 0x109a551c6d70e1d))) (q (q (w 0xfe42d84aa587a2 0x2aa61e78477154f 0x25fc555c32706d5 0x13c43fe82c90fe2) (w 0x10b2556c2c10ff6 0x75c5274a6f94de 0x29c423d4aaf83ba 0x1304049811a94e3)) (q (w 0x2ace10c85ba9563 0x23d255ac7350c41 0x239c2684ab78b7e 0x2aee4da87429573) (w 0x120c55ec5eb08ca 0xc3c50c4abf8962 0x2b0e01784729583 0x263c08f4ac588ee)))) (q (q (q (w 0x261c1514ac7848a 0x15f61a4857c930f 0x1194305c60b0d75 0x108c21083fe8d77) (w 0x14a42de85d887ff 0x153a564c51f0b62 0xbf400f4acb8ad2 0x1af655a86bc959b)) (q (w 0xe3415a89530d41 0xefc1db8a18871b 0x115422982be8d43 0x2a4e1d18a9292a7) (w 0x2ad618980d908d1 0xa2a46ac8d50d85 0x1352567c22f0472 0x11c1c0811d11a2))) (q (q (w 0x2b4e06b811a95a3 0xdbc016834308f1 0x2b56194805303ae 0x11a256bc2dd0859) (w 0x29140ed4ad98906 0x298e0178a62948b 0x25ae233896b09a1 0x19a41cf889f054d)) (q (w 0x1cfc217874109ca 0x1a4256dc5eb156e 0xc18b85fd0cce 0x1ddc13685de95bb) (w 0x237646e85de95bf 0x2a8c36a4ae184da 0x22e618d88b89547 0x1ed2571c2190b65))))) (q (q (q (q (w 0x15dc2a14ae58266 0x16d2573c5cd02c2 0x2bae2de8ae983fa 0xca576c98f0489) (w 0x6cc54c4aef806a 0x5c429e852095e3 0x2bd61bd84d495e7 0x1aca57bc4831571)) (q (w 0x10643a4c5eb0e92 0x2bee46b88b495f3 0x2ae257ec7430bd5 0x2bec3f64aff8922) (w 0x1cd43a14b018f6a 0x2c0e2f587438e66 0x16f42418b058bc6 0x1a0634082b4960f))) (q (q (w 0x48c584c0cb0eed 0x134420c825b0162 0x1c8436886af0bba 0x120c2f187330e6a) (w 0x2c62de83f707fa 0x22c3998a7f0831 0x16f424180b10bc6 0x298c2c988008163)) (q (w 0x864273829111da 0x2c02357c1b31566 0x1b463da84bd025a 0x23b40d584e70ac9) (w 0x17b43fd88010afe 0x1ff435786d10fee 0x15942d582528d5f 0x5540d5817704ee)))) (q (q (q (w 0x110c3fb85ed0afe 0x22c05387770d5e 0xfdc21284270582 0xaec3fd85bd0b9a) (w 0x2b7446a846a84ef 0x1aac1e3896b0902 0x23400185fd0cce 0x1ddc368812d011e)) (q (w 0x1f443f784270896 0x12c420083db0a8a 0x2363f687b501c6 0x22c05386d10eed) (w 0x1ba2046c351011a 0x1444047c5eb1322 0x1b46400852b0d5f 0xb043da84bd0bda))) (q (q (w 0x1ff43fd8a75084a 0x25ae053877691ab 0x2342178443084e 0x139c10c88d50fee) (w 0x168413b85b10b6a 0x4cc57b408d8576 0x159c2588b0684ef 0x1c7c46f85da91ab)) (q (w 0x139c28886e30e82 0x15fc29581c10aca 0x23543fb85ed1002 0x16f41fb84250582) (w 0x23563fe82bb0ff6 0x14ac28888eb0bbd 0x1942475c7fd1002 0x4b412284d111c2)))))) (q (q (q (q (q (w 0x7f424187b50122 0x112c3bb82670962 0x23542da87eb085e 0x26463a385ea91c3) (w 0x1b443fe4a7f8e1a 0x1b3c1ba84d28da3 0x1944020874106de 0x237c0998245158e)) (q (w 0x1ed424186518fd6 0x12c447084270116 0x23446a85b503fa 0x17b436848e18fea) (w 0x2c063da84bd15bb 0x2c024a0c9410a21 0x1fdc53a84250582 0x23542d884e711c2))) (q (q (w 0x1fd415d87fb011a 0x1d5409888e8811b 0x27b41ba87b5009e 0x2356171836b06e6) (w 0x1624385ca7f0e15 0x2a1c400852b11c3 0xdac1ba88d50fee 0x159c0468a9d05c6)) (q (w 0x4f457b408d8ffa 0x1fdc3bb84bb11ab 0x10942178a750896 0x1aca580c2bb0ff6) (w 0x28457c4b078dae 0x17ac3a185e895f3 0x159c25d84830e87 0x2c3624587969617)))) (q (q (q (w 0x16c4587c4e715b9 0x159427386ae9623 0x20042bf852b0382 0x12ec2f682bb0ff6) (w 0x11f45464b138fe2 0xe0c3aa814709ca 0x1d04382858906ea 0x10bc29585110dc6)) (q (w 0x1fdc1648b128dc7 0xb8458087f31616 0x1ff43fa808d0fe2 0xa04304874a811b) (w 0x289c2f442818bd6 0x3bc3f68a2784fa 0xfe42da80d303fa 0x23423d847308fa))) (q (q (w 0xcac170408d8ace 0x1cd457e4b01884a 0x2c4e58185e49617 0x16c42de8567153a) (w 0xfdc580832d0aae 0x23604685570b62 0x155e46688c30b11 0x1b64461c6730545)) (q (w 0x2c5e33a8658962b 0x2c662f582450e96 0x176a58dc14709c9 0x2c7646f85eb11c6) (w 0x2a8e2c48aa3099d 0x15fc0b08af30435 0x2bce27881c10366 0x58c0b882490fd5))))) (q (q (q (q (w 0x15dc0b0853d0a42 0x194c34a88a11002 0x120c2f187330e6a 0x194e04585670ff6) (w 0x2b9c290824f02e9 0x17b42bf473389e2 0x194c3fb873302aa 0x1fc45798565061a)) (q (w 0x109421382c105ba 0x17342de87fb0576 0x16c42dd81fd07ee 0xb7a329c08d09e2) (w 0x1cce2b2851f0656 0x13c40aa81c115ce 0x1fdc4f680b08e6b 0x14f428f82c10bda))) (q (q (w 0x2a7439a857f02c2 0x159c3fa86530fe6 0x16c42e687fb0576 0x2aa2058c08d09e2) (w 0x16c41fc80b11586 0x1092046c08d09e2 0x10bc21240b185c2 0x1cd6171836a8ca7)) (q (w 0x17ac554c4bd0f69 0x1444374870d0e8e 0xa42b284e70a56 0xdbc16087fd1002) (w 0x8bc2e746e986d6 0x1fca573c7fb1587 0x144421782c9084e 0x1c9438f86e70bbe)))) (q (q (q (w 0x1cfc3a2808b0e82 0x1fac46f85eb1632 0x38c3da4af38a56 0x1d2c33a866504fa) (w 0x2bcc10c87ed0bd6 0x7f457385b109ce 0x1fc425d87fd1002 0xd042ba83450dd2)) (q (w 0x2b9e04687fb057e 0x2bce29585bd1639 0x55c579817704a5 0x2b9c2da82350b9e) (w 0xd0437487f10976 0x15d43fe8801068a 0x1ba63fd808d057e 0x1ba4573c4730fe9))) (q (q (w 0x23415f83490682 0x2b0c2dd46e98ff6 0x2bce2788ac38b62 0x2363fd808d0dd2) (w 0x134a374c5670e85 0x120c3744b1d95ca 0x1052374c7f70962 0xdfc164858914a6)) (q (w 0x2c7e050811a94a7 0x14ac52987350fe1 0x15d41a2880113da 0x1fcc15f84b30682) (w 0x1ba43fa83d1079e 0xed42b387fb0fee 0x1c2a374c7fd011a 0x227c3da858b097a)))))))) (q (q (q (q (q (q (q (w 0x1dda529c36f009e 0x2b86217844f15c2 0x9b4590c1470eed 0x162c2ef8b23913e) (w 0x10aa592c7050e3e 0x5145864b2785c2 0x1c142c5889f151a 0x13942f5873f0e82)) (q (w 0x294c3f884bb15c2 0x200429583d10fea 0x1cb433b4a538ffa 0x13bc546c2b50db6) (w 0x2334288837d0b92 0x1c1438f86eb0b12 0x1ab435987410dae 0x1ab6164852b082a))) (q (q (w 0xe0c36f84ef1281 0x51c33f87550d9a 0x10ec27282b50eee 0x1ab421784390866) (w 0x1cd43f88a970592 0xd241a28a530fe6 0x1f443f783310682 0x159c2a285a10ff2)) (q (w 0x14ac374808d076a 0x1cd2356c7fd1002 0xafc1e686b38656 0x294e3fd86ad011a) (w 0x2b8620a898d1649 0x1594245830d0d75 0x1b8c0a184e70f2e 0xb24570843b0eee)))) (q (q (q (w 0x15fc0e08a530fe2 0x1fcc400852b09ca 0xf3c3fa83cd153a 0x1fec15f83ed07de) (w 0xed43fe86e90d5a 0x2382371c567011a 0x159c400852b06ea 0xf3c1e68a9d0dc6)) (q (w 0x2343fd86ad057e 0x1ab637485ed0ffa 0x1d52371c52b0a21 0x64412b46e9828e) (w 0x2b86186856494a7 0x11e2586c1710a41 0x19ec15a4b29805a 0x2ca659485648cf7))) (q (q (w 0xf3c15f83410692 0x150c3994b2b8fea 0x147a399c1550382 0x241c2934b2d85be) (w 0x2c2c32e49078a3e 0x38c585c27f0cbb 0x66c0d987ed0f6a 0x1fc41a084bb0aca)) (q (w 0x1fec1e682dd057e 0xa32597c4f1011a 0xf4c0464b318472 0x13c44838b2f08ae) (w 0x15fa599c6ad0ff6 0x2cbc59982bb0e66 0x1ab43fd84f1120e 0x13c404687fb1656))))) (q (q (q (q (w 0x22dc2b247338d5a 0x2cbe2788b2b8656 0x85416f81750a4d 0x13c4596853d02c2) (w 0x2ccc2c98b2e9667 0xafc1e683f10b66 0x1fec39985770aea 0x23635684f1011a)) (q (w 0x133a2c9c13f0ea9 0xc7439a46ad91ce 0x2cbe15f897f0e67 0x1fd4533c32114cd) (w 0x2cd600585169667 0x11a229fc18f0a7d 0xa44864b3781c6 0x1b9c28882c1084a))) (q (q (w 0x1fec2f587450e4a 0xc742ad84e70ac2 0x12c404687fb057e 0x29c259cc7f70a56) (w 0x2ce43fa8b3b805a 0xafc046831d0ac2 0x19fc15a4b398ff6 0x144436682c50cff)) (q (w 0x16c40a984e70c5e 0x16f42e485cb0306 0x1c3c46685df0b1e 0x1b5436b87290dd6) (w 0x14ac55184cf0ae2 0xc8423946eb86fe 0x1bac23e84830fea 0x1fc454f80b1085e)))) (q (q (q (w 0x1f443f787f71672 0xafc19887fd0ff2 0x1dda387c8010ff6 0x12f42f54aa384da) (w 0x2cf645b85609673 0x177a59fc31d0722 0x99e1338b3911c6 0x23aa471c4e70b61)) (q (w 0x1fec56184e704da 0xad44bb863a91d7 0x144c2e4826f02d2 0x1c7c37388cd0bbe) (w 0x1cfc3a287410e4a 0x1fbc3da82671672 0x139c29587f90fa2 0xb1416687fb1586))) (q (q (w 0x2ccc3fe880111d6 0x2c4217844f0eee 0x2343878b3f0fe2 0x99e3fd82bf0662) (w 0xc7439a83750d59 0x27b424186eb0fe2 0xcc43fc87d10fde 0x9be3f984b90ffa)) (q (w 0x2cbc3f882c90d5d 0xafc25c826f0fee 0x139c3fe88010a56 0x99c3f987fb1586) (w 0x2a5c4f686ea84df 0x126c39a87f70fe2 0xc84239847d0686 0x1fbc133826f0fea)))))) (q (q (q (q (q (w 0xcc43fe87f90fa2 0x99e40087fb057e 0x9be13681350545 0xa8a31dc7230bb1) (w 0xe4c59e46ad91be 0xafc046831d0d5f 0x2ae2375c2670ff6 0x1c8e217870f95ca)) (q (w 0x1c3a475c7f70162 0x23ac4bbc9ed0962 0x1fdc25884830dd6 0x1582133c2670bda) (w 0xafc190808d1676 0x99e13387f50ff6 0xf24375ca4b0569 0x292e12287ea91d7))) (q (q (w 0x2c72361c6d70d85 0x17ac39f87410d9e 0x2cce077847a963b 0x2cee14382810fd9) (w 0x158423d819b01a6 0x29fc34c4b3d83fa 0x2cfe050824494ff 0x20025a0cb010ab5)) (q (w 0x1cec2f34b4391fe 0x4c426986d50dae 0x1ff236ac7550906 0x1124058473b9686) (w 0x2a7e54f8a971687 0x2b743fb848312ed 0x25de3f987fd0592 0x237c122840d0bbd)))) (q (q (q (w 0xcac2b04b458fd6 0x8643f6827b0336 0x1c7c32c8665168a 0x1cfc3a587410cea) (w 0x2b74400852b0bd6 0x19660fe87fd0bda 0x199613d88ef099d 0x158439a819b06ea)) (q (w 0x2c5658a84d091df 0x1fdc4f682770f69 0x25dc3f8865904ef 0x139c2da87f3011a) (w 0xc42ad49778b62 0x1b425a3c55d168b 0xb245a38b4989ce 0x178a5a5c7fd0fe2))) (q (q (w 0xad45a6c56f0912 0x1d0439687310cee 0x13bc21c873f0db6 0x1fbc32c873b0bd6) (w 0x15142d087f90fa2 0x94a32cc5ed1002 0x144c12d88df02c6 0x1c9438f86e70bb6)) (q (w 0x17ac39f87450e82 0x2d2c32c85bb09ce 0x2342f688010a56 0x99c2de87fd07b6) (w 0x9de3f9897704ee 0x2d0232cc65d04f9 0x2d242dd45ab8b56 0x10941608b110b56))))) (q (q (q (q (w 0x99c04685ed0892 0x29c32887b48cbb 0x110c33246518116 0xdbc1ba86510eee) (w 0x66c0d980290fda 0x2c42138b010ac2 0x7f432e87f7011a 0x23543bb46518b6a)) (q (w 0x1fec328842f1192 0x1fdc24182670576 0x1b52328c2770cba 0xa41b783750742) (w 0x199619587b50ac2 0x19de46f826d12d5 0xb0427386650da1 0x16ac05884250b76))) (q (q (w 0x1fdc32885bd07ee 0x9dc133808d0cba 0x16ae46082a284ef 0x240c3f882c91621) (w 0x23aa328c7fd0932 0xd7c03c853106ee 0x1a6420c84150a22 0x1c9438686b10dce)) (q (w 0x17ac16487450e8e 0x1fbc59e830d0cbb 0x1fd41ed85a10ff2 0xa1c47787ec8ccb) (w 0xc9c23e856108f6 0x27b433287f11206 0x139c0fe86510fee 0x99c04685b10b6a)))) (q (q (q (w 0x1fcc13b87f50ffa 0xe0c37484e4850f 0x29fc1af469986ea 0x10ec13689868d63) (w 0x1a6427287770246 0x17b440086b106ea 0x1972358c7fd0592 0xf6c2d087f90fde)) (q (w 0x9dc3fe830d04ce 0x7f40cd8b3a8cbb 0x197427385bb0aba 0x1fc435887f713da) (w 0x11dc481830d01a6 0xa1c2de83f908e6 0x9dc3fa8267011a 0x19943f842878fe6))) (q (q (w 0x194448184e70fee 0xfdc1fa85b10b6a 0x2343f98287085e 0x9dc3fa82670ffa) (w 0x194648180b0850f 0x11ca32ec4490932 0xa1c05883f5065a 0x199613382770fea)) (q (w 0x23433283271679 0x19962da82770fea 0x19941fb83f90ca1 0x99c13b87f5050e) (w 0x240c24c87f684ef 0xa1e3f98a9d0966 0x1974259caa90fe9 0x9dc51b8a9f050e))))))) (q (q (q (q (q (q (w 0x2394269426784ce 0x119a13bc4831672 0xd7a143c5eb1576 0x13c45a246518592) (w 0x234133865d9362 0x199616e842484cf 0x144a358c08d0cb9 0x11c08e46d582c6)) (q (w 0x2342d78b468dcf 0xb2456e46e984ce 0xe7c45547458ffa 0x244439a474786ea) (w 0x1d0416087050e8e 0x20042f5873f0da2 0x1fcc3a287f10bda 0x16cc2738a9d0ffa))) (q (q (w 0x1fec15f83f10dd2 0x141449c46e984ce 0x8d628482348e7f 0x150a2e7c5090b9d) (w 0x141c2bf45438a0a 0x15e628385788aff 0x15022bdc5070af5 0xfe454845418a0a)) (q (w 0x6860a681a08e83 0xb5229cc4fd0a71 0xaac18c42d58552 0xc5e15583168633) (w 0x84218ac2ab0629 0x53c1074211829e 0x8360a7820c841f 0x15ca0b4c14b02d1)))) (q (q (q (w 0xab41e4457389fe 0xf1615683c48793 0x67a1e3c2ad078d 0x52c0b5419f829a) (w 0xb4e15482d282d7 0x13b2168c2a905a1 0x54427544ed82a2 0x13be0a884ee89d7)) (q (w 0x22d23a2c4b71295 0x12c456c4747897a 0x19260a78648916b 0x2b4246ac2ab1581) (w 0x12c457b48e58986 0x1a8615686a091d7 0xa13bc4b704ed 0x17f400145fb8bf6))) (q (q (w 0x17d62fa80028bfb 0xa2fbc5f70005 0x18a40a940038bf2 0x18a631581528bf3) (w 0x54a315c62d02a5 0x19e415a41538c5e 0xad633e82b48c5b 0x17aa17ac68905e9)) (q (w 0x1c9417a45eb8e96 0x183e386860e85eb 0x187230bc6d70c2d 0x19d430c461d8dae) (w 0x18be39686da8c33 0x18ca33ac72d0d05 0x1cb431e46338e5a 0x17d639785f48c7b))))) (q (q (q (q (w 0x18b2314c72f0c51 0x1c7436e462d8e5e 0x17de38e85f68cf3 0x19ea315c71d0c55) (w 0x1c0c31b467b8e3a 0xe38180028c6f 0x1a3a15ac7030569 0x1b34354467d8d9a)) (q (w 0x1a2636686c88d07 0x19fa2fdc6cd0bf5 0x199c321467f8d9a 0x193e333864e8c87) (w 0x13b22fec6670bf9 0xabc27544ed855e 0x13be15784ee89d7 0x13aa276c4fb09d9))) (q (q (w 0x13ec27744eb89f6 0x13de28184f689df 0x1d02333c18f0e7d 0x130458f468f8a12) (w 0x1b2601689ea8d53 0x2be2366c13111c9 0xf3c37446d78982 0x1fec13382bf079a)) (q (w 0x1b762f085888db7 0x1ba621c84330cfd 0x262c36f8703882a 0x17b4368897d09de) (w 0x15142d087ef0ff2 0x99c36d8331076a 0x1fcc59787f10592 0xaec3fe87fb153a)))) (q (q (q (w 0xe94455470d8db6 0xc942ad471d86ea 0x36c46a47258b5e 0x129423284670f2e) (w 0x36e3e887f908fa 0x36c27281230545 0x19dc2ef85db07ca 0xb0416282cd0856)) (q (w 0x1c942d984e70da2 0x2bf44da852b076a 0x25f445f85eb0ce6 0x2aa44c889e90e3a) (w 0x2b7a06dc7fd1002 0xdaa396c42f089e 0xc74368872f8582 0x36c2d987f109ce))) (q (q (w 0x25f445f872d0e4a 0x26444f4871d0a56 0x36e55487fd1002 0x176c33b85ad11bd) (w 0x1cb406d85bd046a 0x2004295897d117e 0x23415d87fd0bda 0x1c3436d82671552)) (q (w 0x4641b240db8fea 0x262c4b0846b0836 0x2bf44be8991136a 0xc84587855a8b5b) (w 0x2cbc2ad8aad152e 0x36c1e883210fe6 0xaec133808d0ff6 0x194206dc6b10db6)))))) (q (q (q (q (q (w 0x15a42c446518626 0x36c3ff852b0d63 0x19443f846db9002 0x2532386c375073a) (w 0x2aa4589424b8496 0x16c440085bd0ad2 0x1ffc3fa84f30bda 0x1c3436d472581b6)) (q (w 0x1ffc4c8896113d2 0xafc1e687f301b6 0x1b6e1ba87fd0ff6 0x162c21d8b21113d) (w 0x236c27289e9164a 0x15a429586db1322 0x1fcc54e85ed1002 0x1c941f783cd07da))) (q (q (w 0x36c3ff87fd0fea 0x2b1236dc7fb057e 0xafc36d83cf0932 0x9b415146db8ff6) (w 0x1c9613682a68e1b 0x1cb6298853311e5 0x179a39fc8db0cd1 0x1d2e46d87418e62)) (q (w 0x1932472c70b0b19 0x58c12b48ef8bf6 0x145412d88df0cee 0x1a0417682e70bbe) (w 0x7840f285ff07a6 0x172c2e485890b16 0x2c4c382871f11f2 0x1fbc3fc88db1322)))) (q (q (q (w 0x15a4554852b0fa2 0x1fd42f688011586 0x1ffc3fe84f30ff6 0x1b6c19882bb01b6) (w 0x1c7454b870a9273 0x7940a9494b8722 0x172c2c586e903c2 0x236c5898705164a)) (q (w 0x25363e887ef0ff2 0x10524b5c31b0e69 0x253458384e5085e 0x1fc454b82c911a6) (w 0x14ac3f9894b12d6 0x20042b483b507a2 0x24e424d85ed1586 0x1fec36d82bb0662))) (q (q (w 0x36c3ff87fd09e6 0x24e61f78aa68db7 0x252e2d983f10b75 0x200456586f91321) (w 0x2b143fa49778ffe 0x1fc454b84bb079a 0xf3c1e68a9c93d7 0x17a45028aca94ff)) (q (w 0x24e43fa84e70626 0x2a462b4847d0932 0x139c2d885bd1625 0x1ffc2b48977152f) (w 0x2b143fa83131002 0x17b440087f11522 0x36c3ff87fb057e 0x2a9e2738976953f))))) (q (q (q (q (w 0xc4c55382df120d 0x1fec1e783cd0fea 0x1ffc36d85ed0fe2 0x1fec15f8a9f01b6) (w 0x2aee23e8742953f 0xe7c560c89f0b19 0x2642fe4ad186ea 0x1ed456cc11f013e)) (q (w 0x253402085350d02 0x1fe4186831106de 0x181c1ed87d10fde 0x236c3828ad111a6) (w 0x48c2f688010ad2 0x2a5c4bb830d15ce 0x236c3828ad109ca 0x15a455d86650fe6))) (q (q (w 0x2b762f687ff1002 0x10643da809f0d41 0xb0429a8311082a 0x11cc1b585df0fea) (w 0x25f4186871f1316 0x9b4273897711b6 0xfdc3f987770b62 0x10bc22484df08a6)) (q (w 0x1f443fc8abb15ba 0x17b440087ff0ad2 0x17942e982a295bb 0x15a45538311129a) (w 0x236c39886691002 0xa92188c1230ffe 0x1ddc0a3894d913e 0x241c16084150876)))) (q (q (q (w 0x2b4427281230622 0x25f433487051316 0xfb43fa87f311b6 0xed41e783ef079a) (w 0xafc36d8a9f15ba 0x36c3ff85690ff6 0x27aa188c5ed1002 0x27ae3ff87f11522)) (q (w 0xfd424c86651539 0x2a764e38a9c9523 0x2a4454e84490cc9 0x20041888a7f13d6) (w 0xafc36d80db0bda 0x25d423443118ff6 0x27ae24580dd0bd2 0x139c1af82c1120d))) (q (q (w 0x1fec46989770d36 0x2a4630282a494ff 0x238a54ec48b1569 0x139c48348e3876a) (w 0x27d41af854f0582 0x227c2c687051366 0x153a54fc375074a 0x1cc456189f509ce)) (q (w 0x11f435d85e9076a 0x2ad2568c2bb0ff6 0x182e3cb848b0c16 0x227c13683831465) (w 0x50c0a287770eaa 0x182c3da4a338246 0x2a7c56884e51466 0xc4c2f688010ad2))))))))) (q (q (q (q (q (q (q (q (w 0x1ffc18886db0ff6 0x122c3a1460b81b6 0x1cfc1534a338f2e 0x227c568c26d153f) (w 0x2b760a181450eee 0x2aec27281231466 0xe442f688010ad2 0x1ffc188860b0fe2)) (q (w 0x8dc043460b81b6 0x17cc2f24a338212 0x105422d85e88be7 0xc4c3f8836b0582) (w 0xed44914abb861a 0x248e2738ac3120e 0x266c5838abb1596 0x1fcc57e88d30dee))) (q (q (w 0x2aee40085690ff6 0xc34189897b0fe1 0x2a5c20e890695bf 0x15a43fd897709ce) (w 0x1ffc56f87ff1002 0xaec36d84df1576 0x1ffc305842f0622 0x774152460b81b6)) (q (w 0x2aee2fe86aa952f 0x182a56fc3b50b69 0x19a4152460b8bda 0x1d0e2b4874295cf) (w 0x241257cc7ff1002 0x15a4472490583fa 0xe8c400889f11cb 0x36c3ff8375074a)))) (q (q (q (w 0xc542a74b018622 0x1a4434084ed06fa 0x7842c485ff0dc2 0x9ac13484930ba6) (w 0xa8c2f485e5054a 0x1f443f787f90f2e 0x2a6c2f243158ad2 0xd4c2c681e503c2)) (q (w 0x1fc427382c30a9e 0x1054160836b120e 0x1fe43fd8473076a 0x20042b487d10fde) (w 0xc3449189769537 0x1bdc3f987fb1536 0x236c3828afd1336 0x248e3ff88d3160e))) (q (q (w 0x1ddc09181430629 0x248c217843b09ca 0x1bdc4cd86690e0a 0x16843f98afd11b6) (w 0xcc415d86db0a16 0xc4430587f50936 0x1ffc2f688011602 0x4ac3da431581b6)) (q (w 0x2a9a36dc26d0546 0xf442398ac3061a 0x36c3fd85ed062a 0x182c3fa849b0576) (w 0xed423b40db8622 0xf9c479431581a6 0x248e19184728c17 0x126c4df8a9b87a2))))) (q (q (q (q (w 0x36e18880db0966 0xc4646986070235 0x119c23483c311a9 0xb041af4aa78976) (w 0x2c3e23e874a9603 0x36c4018b118b7e 0xafc24c87f51552 0x25d42334aa98ff6)) (q (w 0x119c4db841692eb 0x2c7e1de843b0126 0x1aee2b483130d75 0x179a592c73f0545) (w 0xdc24bac0dd12ea 0xd7a597c02b05c6 0xa9a349c5890d26 0x9b404984170c4a))) (q (q (w 0x227c3bb87b50876 0x189609181450286 0x15fc0e08ae10d25 0x14ac1648b470ace) (w 0x1fc440087fd09ea 0x1b7c16087028d27 0x168c27384eb120e 0x2bf44698a21160e)) (q (w 0x36458f47038a16 0x2b860a387b50eee 0x236c38187311699 0x1fbc3fc87fb0d26) (w 0x16fc1de85451002 0x1a4e1ba80db1006 0x26341b982c10835 0xa9c45e86690082)))) (q (q (q (w 0x1c0e3f588df0142 0xc3427385670ab5 0x266c23285a30bc6 0x19a4335896913fa) (w 0x1ed409782a491bf 0x1cfc272839f0eaa 0x1394349839f113e 0x2532349c8011552)) (q (w 0x1e5c2458ae111be 0x16fc34981230c4a 0x200406d8803077a 0x122c4b285e68c4b) (w 0x46c3da46938b7e 0x116c580842491bf 0x159c2f24965876a 0x2c062738b4715c3))) (q (q (w 0x25942f34b1f8b46 0x1cc4510869b163e 0x1fc446d8afd11a6 0xdd406d88030b7e) (w 0x15fa4b2caa909ca 0x2cee2b28b398382 0xd9c27a8b3d8ab6 0x2c225a0c4250cca)) (q (w 0x2c2612d867704da 0x1cfc153812f0f69 0x227c5a083f31612 0x13944b2839f0eaa) (w 0x200455487fb057e 0x189606d86250fe6 0x51c339870d0eed 0x1a4c2f3889f0e7a)))))) (q (q (q (q (q (w 0x1a4e09185bf0916 0x48c3498add0f2d 0x200406d88030c4a 0x1a4e48387fc8c4b) (w 0x29fa386c08b0855 0x16fc58949658626 0x15a406d880314ff 0x189631287ff1002)) (q (w 0x2ada56ec1fd124d 0x241c5444b0984da 0x139c3f5825504b2 0x22c04a82c103fa) (w 0x105c20a85a70b46 0x177438f898d13fa 0x1ddc217826d0b7e 0x11243f983bd08a6))) (q (q (w 0x200c3fd82bf0c4a 0x19fc380462581b6 0x1bc429c47018ae6 0x17b43124b458c52) (w 0x23344fb8aca8c4b 0x1b6a4fbc5bf09d2 0xbc23b4b498e7e 0x15a42ad87fe9697)) (q (w 0x11c623885e50ace 0x1fec16082c90d25 0xc3423884788d27 0x168c273869306be) (w 0x1c5c34d8ac5076a 0x236c4be88d30e62 0xdd42df88010fe2 0x241c27487fc88e3)))) (q (q (q (w 0xd9c3ff84f712ee 0x11cc481830d0d27 0x24ca4bbc8030ff6 0x2d3646d8adb0e0a) (w 0x3bc5a7c21f04a5 0x34400e8157031a 0x1ed40978b4c96a3 0x1d541ba80db1006)) (q (w 0x2aa4272839f113e 0xc341938692969b 0x2b6a349c8030ff6 0x1c0c3bb8b5104b6) (w 0x2d343da8b09025e 0xed41f9869308f2 0xe7c3aa889f12ee 0x20043fd82bf08e2))) (q (q (w 0x2aa427280db1006 0x2b12238c6250fea 0x2c8c45946938796 0x200446d86690546) (w 0x15a458947038246 0x1c0c23849778ffe 0x1fec15f86930fe6 0x17b431287f51552)) (q (w 0x114c5a4877688e3 0x114e3fd82bf08e2 0x114c2598693137d 0x114e55487fb057e) (w 0x23ca238c48b12e9 0x241a312c5710ade 0xef43f9470389ee 0x17f434382d292eb))))) (q (q (q (q (w 0xc3406984789553 0x2c8e186847295b7 0xc9c59e4b4d876a 0x2d461da8426967b) (w 0x181615386050b1d 0x2d4e06c848b08cd 0x50c44f87250eed 0xf1a392c1450246)) (q (w 0xc4c55e46eb8dd6 0xb5600682d4957b 0x176429cc1870a71 0x139c2d44b5591ea) (w 0x134c08887b496af 0x1a6c4ae846906c2 0xc4c57e88d3136a 0x156c186846496b3))) (q (q (w 0x2d6e13384f1076a 0x26c25aec6730d39 0x1a1416a4b5f8336 0x131c316836106be) (w 0x4f415142d58882 0x2d864cd85e2898f 0x14dc2c781830bb5 0x2d962b485e296c7)) (q (w 0x10925b3c2690545 0x1bfc2b94b6987ae 0x2db62df85e696d7 0x147a5b7cafd1336) (w 0x16925b8c2db0a76 0x120c5b74b7389ce 0x20041bf8b1c96eb 0x38435383c6963b)))) (q (q (q (w 0xddc23482b50f6a 0x2af457e8b59136a 0x2d663f787f90626 0xf1a5bbc4f116e1) (w 0x2ddc0464b7980fa 0x22d45bc846496f7 0x13bc1a9851096f3 0x19fc35386df16f2)) (q (w 0x134c2e88377056a 0x26d44cd895d0bc6 0x25f457e88d314be 0x1fe42b38b7b0ffa) (w 0x2d643ff88030fde 0x2dee2208437087a 0x175c2cf81dd054d 0x2df61a985110a52))) (q (q (w 0x2d6c26987fd06ea 0x19cc52f89b512ba 0x25f457e88d3157e 0x13bc13383b50bd6) (w 0xafc198867f0dbe 0x1fe43fd8267079a 0x2d643ff88030fde 0x2dec2208437087a)) (q (w 0x1a9c5be8b7896b7 0x134c1ba8377056a 0x19cc52f89b512ba 0x17ac4be8afd11a6) (w 0x2ddc5a387fd09ce 0x2d643ff8b7b16b6 0x110440187ef0ff2 0x2c74572843d086e))))))) (q (q (q (q (q (q (w 0x2c763878b7513da 0x10aa5acc4f10ab5 0x2b9426a4b5b85b6 0xdfc469895d16f3) (w 0x120c58e4b7b9002 0x2df6053842a963b 0x604002824102d1 0xbd41b185150bbe)) (q (w 0x18dc15a837b0a62 0x22fc52f87ef0ff2 0x9062df85e48303 0x123c0c086a70792) (w 0x1a6c57e899b0ace 0x106403c83df11a6 0xb244be898b082a 0xcdc19a835e85eb))) (q (q (w 0xd8c00485fc8c6f 0x132c54b859e96ff 0x14c43408b7f06ea 0xf242df85d90a52) (w 0xbd431b81810d4e 0x105420c83df00f2 0x19cc4c588bf0d36 0xb242f5897d11a6)) (q (w 0x2c743e887ef0ff2 0xf220c0c9ed0fe6 0xbd620a841900f2 0x1aaa5c0c1150f69) (w 0x106403c83c916fe 0x2c8c2a74b7f882a 0xed456484f10ffe 0x2bf437b897d117e)))) (q (q (q (w 0x2b2616088030fea 0x2c8e1bd82c316fd 0x2d564be88bf16a9 0x105c2fe80990f69) (w 0xb2c5aa85e11592 0x1b7c35284ed05ea 0x19fc34089a10de2 0x160423e87f90c5a)) (q (w 0x234c34d8b230ffa 0x1fbc3e8897d1316 0x1bc45aa42f5891e 0x2e041b146f18c5a) (w 0xdec16184d50832 0xbd424785bf0de2 0x1fcc58e87ef0ff2 0x262c0c0858113da))) (q (q (w 0x234c4ae869b12fa 0xcb423c4181891a 0x1772564c0eb05eb 0x2dca29cc5d90a72) (w 0x15c42f24b2383fa 0x1694111815316ab 0x14d433f86df09d6 0x16fc55b8b630bb2)) (q (w 0x266c4be88bf0e2e 0x2dce4c889e915fa 0x2dea5c0c29f156d 0xf120c0c9ed0302) (w 0x2dee2d285a300fe 0x2e0e2ba83210ab5 0x2de25c2c0eb08f1 0x1fe42df86f106f6))))) (q (q (q (q (w 0x1604469895d0fde 0xf445624b798a16 0x11f45bc8803170f 0x123c58e87f50302) (w 0x6ec1524b79891a 0x132c13481530bca 0xd7a5c4c7d10ff2 0x14342748b8b8632)) (q (w 0x1a343528b8916f6 0x14c433d867f1342 0x2adc2df85d90a66 0x17ac33987ef0ff2) (w 0x266c4be88bf0e2e 0x123c469869b15fa 0x11f45c3467b891a 0xdfc33d86f08d1b))) (q (q (w 0x123c3f787f906f6 0x1ff2378c5bf091a 0x200c2008b790cf6 0x2c743fa81810d1a) (w 0x15a45c0858c8cf7 0x19ec40088cd16e6 0x200c2df86f109aa 0x1fe4247848d0d1a)) (q (w 0x2c743fa87d10fde 0x25f445f81810802 0x26444f488d312ba 0xb541868b848cf7) (w 0x10f420087ef0ff2 0x2b243ff42d588fa 0x1fd423e82d509d2 0x2dec2488797091e)))) (q (q (q (w 0x25f446987170d36 0x123c2df89a10d4a 0x110420087ef0ff2 0x22c46f42d5887a) (w 0xcec19a854e8d1b 0x2c7416a81808de3 0x6045c388030cf6 0x60658e87f508fa)) (q (w 0x12ba16ac02700cd 0x109233dca5b01d6 0x60438748df85b6 0x179c4ac84d096f3) (w 0x2bcc15c826692b3 0x3543cb4b818ff6 0x12415f85f1093e 0x34c1b2847714e2))) (q (q (w 0x109434682c10f6a 0x1f443f787fb084e 0x2dbc40140d5885e 0xadc15c867a8d1b) (w 0x19ee1e88267065a 0x134c08f835701a9 0x10bc3da84270116 0x178c2b589a115ca)) (q (w 0x10f422087ef0ff2 0x2bf44cd85eb0c4e 0xb6c469895d0d36 0x2c6206ac42f084a) (w 0x16f42ea85b503fa 0x13cc49c8ac29713 0x19ec3ff8b8901aa 0x109c04580a70fd6)))))) (q (q (q (q (q (w 0x1fec34683d1170e 0x27b42178181098a 0x110c3bb8b1d0fea 0x16fc5b240d596f2) (w 0x2c760758a5a8303 0x3325b2c0ef05e9 0xadc2bf40cd8112 0x2d642b2808d0382)) (q (w 0xbec2904b7989e2 0x8e42e74b898a4e 0x2e3e045842c971b 0xa44147822b0439) (w 0x2e4632a811a843b 0xa9a5c9c0e9051d 0xf545334b958cd2 0x17b43fb4b978576))) (q (q (w 0x266c58f4b9981aa 0x16fc4be8afd0e2e 0x2e6e3f987f5077a 0x2e7640085690bc9) (w 0x11dc2da80d31311 0x79413582a09313 0x2e862c185da973f 0x10525d1c09f11a9)) (q (w 0x17542f34ba58592 0x2ea62df8976974f 0x2e5c5cd4bab9006 0x2e6440084531756) (w 0x2e6e06a87f71006 0x1154551caa3156d 0x10141af4bab885e 0xee42398b73061a)))) (q (q (q (w 0x15bc27385a3076a 0x1ff42c6851f0ad2 0xc0417b88ab113e 0x1fbc3fc83750756) (w 0x1fcc06a87f70fa2 0x234c34d897d0e2e 0x2dce2df899113d2 0x48c0a3889f1165)) (q (w 0x2c2621d8b08975b 0x2eb45d58b7309c9 0x1fdc3f98b090eee 0x11f42f34b7381aa) (w 0x2bf44cd8b73175f 0x200c2df8b991002 0xeac5604b739736 0x1ffc34c84e50ad2))) (q (q (w 0xef43a58b1f08fa 0x1ddc5d68b730fea 0x16fc5cd8bab1612 0x1fcc06a87f71006) (w 0x2bf44cd897d0e2e 0x2e64400899113d2 0x9be13787968d33 0x1d543cb81371299)) (q (w 0x25341378b20929b 0x2b062b487fe929b 0x36c22a86db0eed 0x16344638ac08db7) (w 0xbdc455889f0ffa 0x36c1ba83ab0602 0x19cc36d84e49583 0x1b6e06a87f70bd6))))) (q (q (q (q (w 0x172c2e48b9f0c49 0x11f4584c5e90bce 0x19cc3e887ef0ff2 0x200457e899b0bd6) (w 0x1a6406d82e51732 0x253258fc0d50fee 0x2c7c36d894d8e4a 0x3543fb86991582)) (q (w 0x26444f485eb0ce6 0x2bca34ccb991002 0x1b6e3fd8b7908da 0x2c7e182830109c9) (w 0x2c861bc856f0b11 0x113c2ad834509c9 0x2d242d1877709ce 0x16fc1908a67076a))) (q (q (w 0x168a5a4c97d0e2e 0x1ff41da851f09ce 0xeac17b88ab084a 0x29d458f84e506ea) (w 0x27a44a68b4908a6 0x25f44c886730e2e 0x1fec2f688010bd6 0x16fc06a87f70d32)) (q (w 0x113c5514b1f9006 0x17b45ce4aa3885e 0x2c7c3ff8afd1336 0x200c2df80d50fee) (w 0x2c7e40185bf161e 0xeec231845b154d 0xd7c29a85a3008a 0xb042c784e706c6)))) (q (q (q (w 0x2da43aa889f0ab6 0xaec1d28345067a 0x1fd440187d10ff2 0xbdc5b4489f86ea) (w 0x25943ff4aa78572 0x114c38e889f0ffa 0x25342728375154e 0x1c5c4da869b13d2)) (q (w 0x234c4c88aa30ce6 0x20042f5897d15fa 0x3543fb86991732 0x2c7c3fa88030b7e) (w 0xae416d8b688e3b 0x16fc587871c8ffb 0x1c2c560471d9006 0x139439f894c8e17))) (q (q (w 0x17b4400870b113f 0x1a6438e80db089a 0x2c2234cc0d50fee 0x17ac57e86731336) (w 0x1f443f787f90e17 0x200423e82e50fa3 0x1c7434c80db0bda 0x26b206ac0d50fee)) (q (w 0xf5456246998432 0x1fe610c82528e3b 0xafa4b2c19b04f5 0x2ce2250c4a1093e) (w 0x2a9e2ad85650692 0x2b06315863f0341 0x1482587c8e709a5 0x8a410f4b1f82ea)))))))) (q (q (q (q (q (q (q (w 0x156a59cc25904ae 0xd0c4534b498aea 0xf5423948a787ea 0x2de631a816a96e7) (w 0x67e2fc863d033d 0x2e664be87170b45 0x33a5cdc1a104fd 0xaec2294b9d802e)) (q (w 0x2a442c74bab8572 0x2e961de8ba49523 0x107c12a4bad8e92 0x2ece54684ec9763) (w 0xa325dac343057d 0xdfc358428d8432 0x139c47c8510976f 0x2eee54684ee9773))) (q (q (w 0x17e25dec3d30b61 0x1cba5dfc4ef0c5e 0x10542328bc1861a 0x2dca5e1c98d12d2) (w 0x2f1659e8aa70576 0x1cd25e3c2dd0a3d 0x1fda5e4c36b05f2 0x18a432247238e46)) (q (w 0x1a2c18b464583d2 0xfc448143179342 0x24444bd468b87f2 0x2f125e5c2dd1223) (w 0x128423c4bc5864e 0x105400882d2979b 0xb5c5b442d3882e 0xc745a44bcf8572)))) (q (q (q (w 0x2f4653184789693 0x27b43874bd3864e 0x2f561da842c93db 0x17fa342c62d0d09) (w 0x47a5ebc1e103ca 0xef45e14bd98142 0x2f6e11186489787 0x2afc027830d06dd)) (q (w 0x270416b8267076a 0x2f7e16b826697bb 0x1fda5f0c32b06dd 0xcfc534470f8e1e) (w 0xf4433d890297c7 0x2f960278be08cf7 0x2f9e1ba838b0eaa 0x2f725efcbdf0849))) (q (q (w 0x134c2c987fb1226 0x1fd45ef83cd17ce 0x3543f887f30cf6 0x10bc400868d0fee) (w 0x1c3c21b88e70e1e 0x1d0c3ff45938fee 0x1ed22c9c8010b26 0xc7c1b780411252)) (q (w 0x1c3e18e836a8cf7 0x19ea473c3931449 0x1abc15f467b8726 0x2f7c1e687fb011a) (w 0x28961cc8a6c8d5f 0x99a399c2b70e65 0x99e3fd82bf079a 0x167a536c17f16f1))))) (q (q (q (q (w 0xf344734b798ace 0x2f763fd86651796 0x99e357831d04cd 0xe64357c2d71381) (w 0x292a133c2670733 0x22c053867703fa 0x1ab233bc4270b76 0xdbc01482910432)) (q (w 0x19ec531831f0fda 0xf341e882bf0fea 0x110c1ba87770cee 0x13cc3fd84d109a6) (w 0x189c339897d0c06 0x99c46d86cf0bd6 0x2b9406a87f117ba 0x27b406a87f10732))) (q (q (w 0x164c34687f70e46 0x164e19f8a7a84cf 0x28e233bc64b0419 0xca423c467b840e) (w 0x1e5c06a87f101d6 0x1fdc24187f50922 0x241a133c26708fa 0x1352346c51f060a)) (q (w 0x6240ba463b8c76 0x1c8e1a282be8d5b 0x13542ef8587054d 0x236c4ae88bf0cd2) (w 0x105a2c3c8d312fa 0x25d423547ed877a 0xdbc1b8830d05ba 0x117420a87f28fef)))) (q (q (q (w 0xdc43fb82c105ba 0x10523fbc6c3160e 0x6043ff4975877a 0x114c5e1831d0e62) (w 0xdbc16e82f90fe6 0x1fec5d5897f126a 0x13c21785ed1002 0x10bc2f685bf0e76)) (q (w 0x1fec5d5897f09ca 0x99c06a87f1028a 0xbe402789348fff 0x13943ff880301b6) (w 0x5143fd8bab12fe 0x1fd413380d50fe2 0x1cec3fb88d28fff 0xbe406d88030b7e))) (q (q (w 0x1fc45d5897f126a 0x99c2f687fb01aa 0x16fc4c347f7885e 0x1ffc02787f693db) (w 0x2eac4bf84e50fea 0x3543f881450ff6 0xbe422947f784ce 0x1fdc02789351172)) (q (w 0x1fec5d5897f09ca 0x99c06a87f1028a 0x1ffe3988b088fef 0x99c2f687d11001) (w 0x11f4252845305ca 0x99a3e8c2670fee 0xc7427b47f79546 0x22e615b890706d6)))))) (q (q (q (q (q (w 0x22e4160874912e9 0x9b447b47498b42 0x1d244a987770276 0x10bc39d87f70fe6) (w 0x3543f88bab12fe 0x99c2df85ed0ff6 0x1cec58884e48e77 0x3543f88bab12fe)) (q (w 0x17b452787550ff6 0x2b4239dc7f504ce 0x1d2622a87770276 0x2eac3fbc97f1381) (w 0x99c06a87f10ff6 0x139c1e98ac29173 0x22e416082d90da2 0x1cec40180db0d5e))) (q (q (w 0x3543f88bab12fe 0x99c3e885ed0ff6 0x1c9639f87248d5f 0x99c2f688010d5e) (w 0x17b45d488008d5f 0x1d24133473b84ce 0x1d2439284e48e93 0x2f4c39d880301b6)) (q (w 0x200452786af093a 0x25fc3e887550bda 0x3543f882671756 0x25b413f46af8ff6) (w 0x1fd4245874a8e4b 0x1cee2df86af0f2e 0x13d23a4c9771001 0xdac553845305b2)))) (q (q (q (w 0x1d245e983270936 0x16842f685bf0e76 0x1fc41338bab12fe 0x1b42229c7fb01aa) (w 0x1b6c59e84e7155a 0x1ddc39f826e8da3 0x200c06d86af08aa 0x227a137c26708a6)) (q (w 0x1fc45d5897f095a 0x36c15b87fb01aa 0x17b440084531006 0x1abe13786af04ce) (w 0x2f4a36dc2d71139 0x1fec5d5897f0da2 0x1b6c3f985ed056e 0x99c06d826f0d5e))) (q (q (w 0x3543f884531006 0x19cc4a684e488a7 0x114c57c85eb08fa 0x1fc45d5897f04de) (w 0x17b440087fb01aa 0x7f412940d584ce 0x834327868084cf 0x114e0488ac684df)) (q (w 0x193e0b184e70a25 0x1892357c19b0aa1 0x241a368c5cb0b92 0x56c2bf473b89e2) (w 0x16540eb47498b9e 0x6c42b047558ac2 0x1fc6227842a8fa3 0xa423fdc4911629))))) (q (q (q (q (w 0x13c42b2489f835e 0x14d429b86249173 0x25360ed87ea91ef 0xdba4b6c07b0c91) (w 0x9b458a497780a6 0xa4c0b04a398886 0x37c2fe4a4b852a 0xa8c11385e6949f)) (q (w 0x2a8e07085fa94f7 0x2ab625284a3057d 0xa4245dc31d1175 0x582563c28f0456) (w 0x16fc2d14ad19026 0x1ab60e686ac95cb 0xfde1fb83ed0b61 0xa3a57cc1f303ad))) (q (q (w 0x165c0eb4b11835e 0xfde27883f6962b 0xf4a5d4c05306e5 0x16740eb4bab87da) (w 0x29140bc81da9787 0x29961fa8a6497a7 0x14825eec1f303b1 0x26345064bdf82de)) (q (w 0x11ac4db8414941b 0x1a40c98acc936f 0x1440ec4acd80ce 0x2fa60c7817897cf) (w 0x2cee5ac84f11675 0x2b2a2e8c5d10bc5 0x5bc0e945e391c6 0x2fae0ee8a5c91c7)))) (q (q (q (w 0x2fb606c84bd0239 0x28dc5f7c16303b5 0x24bc194890e97e3 0xb74013837297e7) (w 0x28a25fac90f13aa 0x159c2da85e903fa 0x2d062b08b411453 0x28dc0b181dd03a9)) (q (w 0x22b44f4851714ba 0x24e4398873913be 0x2d0451f84f314a2 0xda4077802d0f72) (w 0x2fd421289d70582 0x11f41fa83f901a6 0x1f341ba847308f6 0x243c49782bf0796))) (q (q (w 0x243c194822d13aa 0xe541cd83a1125e 0x13c1b74369921e 0x243c1948369121e) (w 0x297c2894369925e 0x229c01384748737 0x2d06194836b06e6 0x1094497890f045a)) (q (w 0x28f41b74bf593aa 0x2fe623d892e97ef 0xecc2ce81d7146d 0x298c01680270686) (w 0x2fd416b836917f2 0x145a1d9c9d5121e 0xecc4e34bf197e2 0x24bc194892f121e))))))) (q (q (q (q (q (w 0x81c2d243b3921e 0x2826504858897f3 0x2fee2df852b0b46 0x6742e385c511e5) (w 0x27d44fe85510b46 0x171e30085a28b8b 0x251415f831f17ed 0xf2c285822d05ae)) (q (w 0x243c4ea892f0766 0x24bc194836a8c03 0x8b430088e7121e 0x24bc1d983cb121e) (w 0xe2c5fd460193aa 0x15a43e183690ea2 0x277c30087cd147e 0x275449783d10f9e))) (q (q (w 0x2caa1b4c3b3076a 0x8b416b82bf068a 0x28c4487855b13aa 0x27c451282be8717) (w 0x7041c58aab068a 0xf2c27a855b0aca 0x243c4ea822d07a2 0x10921d9ca31125e)) (q (w 0x18064818aab114e 0x15843dc8a2909e9 0x1a2c01680ef0aca 0x34c23e8343057e) (w 0x180416b8a3108f6 0x24bc487890313aa 0xecc23d8a63045a 0x24bc48783691462)))) (q (q (q (w 0x28f41b943698a16 0x1632300c90f0767 0x2fcc1d94a258ace 0xda43e489d505ba) (w 0x2d043324369921e 0x2754116892f05ba 0xd0c5314a29921e 0x28f618d8a7108e6)) (q (w 0x289a595c92f121e 0x3bc2b088250ace 0x16d406981fd005a 0x240c3458a5b08fa) (w 0x2cac15f892f1462 0x27544878bf505ae 0x1a2e1b484b7045a 0x1a2c2798939138d))) (q (q (w 0x24bc1168b2b057e 0x243c5fa82d71452 0xfd423b468b93aa 0x11d424f87a4944f) (w 0x75a595c0d301ae 0x1ce451b89e917d6 0x28ea5f5c5690bca 0x2dec0ce82030a66)) (q (w 0x27f413f827d0a22 0x1cf43988609115a 0x24bc22b89a3175e 0xda425b87df10ea) (w 0x75a299c5bf07b6 0x1bb43398a37152e 0xe843b1812517e2 0x1e941ba8beb10fa))))) (q (q (q (w 0x9c01680eb14c6 0x2cac2df853308ea 0x277c1948b33104a 0x28a44eb892f147e) (w 0x21fc4878bf50582 0x14ce1b484b70d16 0x28c42b2802d08f5 0x1a2c27a892f0a66)) (q (w 0x28f415f45339452 0x27545fa82d70a66 0x14ce487892f045a 0x171456a8669152d) (w 0x2504297852d146e 0x21d441c890f0ad2 0xf4443f83b50fbe 0x12dc4ea892f0a66))) (q (q (w 0x4944eb833106d2 0x3bc07588250f4a 0xe2c51f89df08f2 0xb0416e89d709ea) (w 0xe5443e87630c02 0xf4448783750726 0x275429983cb057e 0xda425b822d125e)) (w 0xeca092c90f17ee 0x243c092836985ae 0x24bc487832913aa 0x24b)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1805979736741134342),(68,116560246309013),(70,1094505017351143598),(71,2941022),(88,8486475169637500305608),(102,534854176828931903333271257224),(106,1425502),(109,133605763907758),(146,15034187871),(169,14905419600110310195234),(180,1324087979945549830),(181,1324114368224616454),(192,1711431087903563868),(207,30225285546889652440727586),(208,163834346438699),(262,11289668611578937106450),(263,11289920813158069854226),(264,11289920815357093109778),(270,1089973926376063130),(278,15369764959),(282,16443408569),(288,25502310508),(293,102266997989527),(296,828762947891413043),(307,101167352037427),(311,16617053857906804222975521130776256530),(315,436899197002973215),(320,423370803921633306),(323,423388948615282714),(326,1094478076094898330),(346,14794739153262386675778),(360,12027664488512367419398),(361,6937391252185562137352696987500616),(362,7674566195825435836552),(378,129207382007962),(387,119308287082633),(392,423355959239458838),(394,120960976576539),(395,262473514573395310948597170242),(396,1486246157188956235),(436,8265109732754774892639),(454,2028478670243140771177216585777168),(460,132505581248713),(461,1896072624640639014),(482,12470404365078758055954),(483,12470512451469814947858),(484,12470512453668838203410),(507,1094503917571219669),(511,73752592532275843088703636),(517,4243179026750311424050),(520,1612380482732572742),(553,232749654376493142173167067150),(568,4280068013498871275549),(592,1026942225773822109),(596,123160135155868),(597,113812742299790),(601,14631157855),(611,175928370462745),(629,194620672491619),(630,194621209362531),(631,194621209395299),(633,15705358563),(634,16242229475),(635,16242262243),(665,15034105951),(668,113652309221987349571502152),(671,8855486620552901755047),(672,128108541313192),(673,131957033337000),(683,35063018219430845698736208),(697,13429734148749316948012),(700,131957302051020),(701,131957302050988),(702,1067481769849888940),(703,131957301805228),(707,4169401061505166147616),(713,1026942225236975816),(725,25300500512),(726,232760233658150531925342208031),(739,1616856045618741330),(743,16443408564),(744,1711427239075872857),(753,109416789780668749611425866),(757,3539038),(760,1751936541212688390),(761,24764121196),(762,1769950939722170374),(763,1787965338231652358),(764,14315123789751604543522),(765,1823994135250616326),(766,1842008533760098310),(767,15089887040847405711394),(769,3449143),(770,4169432579003828797472),(771,3514655),(772,3547451),(773,19441987909594579362542394847122489378),(775,3481873),(779,3514649),(780,3547417),(782,3514653),(783,3383583),(786,2292182186367447838471540521107490),(787,3547423),(788,14499591230488700059682),(789,14647165183078376472610),(790,14499591248083033849922),(791,3187043),(792,113811198918822),(793,3186983),(795,12322848430735546228806),(797,35062686128492424460894240),(798,3186987),(801,3350827),(802,277328793864097631546246447120),(804,282280554095039643588122443794),(807,1612413472376422503),(808,826976288808761382545797021775),(809,118211594469465),(810,10588867999156358742048),(812,51681006338074),(813,3383611),(814,133606502392039),(818,1040450275608510671),(819,15637995687),(825,3547457),(826,3187015),(827,14757656497436332810258),(828,3252579),(829,4243016880121228558358),(830,3318091),(831,14942313105852063088706),(832,15052993570294320398402),(833,3318099),(834,12064621030353373036610),(836,3318109),(838,8855477612254001307846),(839,16443482301),(841,120960977658069),(844,133603280773303),(845,3514703),(848,247615514129579597174357114886),(850,3187027),(852,10551929453568162258970),(854,100067437764751),(855,1630397080600928354),(856,1657386792460812368),(857,8671005660219488985288),(861,34156102430733996644778063),(862,2842911),(865,3514715),(867,2028478672963555933725056765018140),(868,1090000867498418331),(870,3579064710499651502097),(872,289712125369023705218847932450),(874,1612380482799722594),(875,396364600662482975),(877,8966104026902922125513),(878,13577330621536019390544),(881,1612350795918622790),(883,86441664446133808216096785),(884,14942313108601580388418),(885,2312442308819152052944432278290450),(888,1630361895557636173),(890,3023211),(891,3416427),(892,3481963),(896,2271899778577775247328590166507564),(897,73148867577809767354663110),(901,34155844176316963435855906),(902,118761685827607),(903,1058460275534569670),(905,203417369329714),(906,1008927826727501980),(907,3449203),(910,1089992070801309908),(913,1067478470241165512),(914,190769227186202),(918,2129908054257763068531062230843426),(919,114363102478407),(921,8671005660219488985293),(922,8486466158589753508040),(925,73451099037217024275710150),(927,2629726),(928,27649802332),(929,62129588387932),(930,10551974489564368805902),(931,10551947470165694996502),(932,1103513866007642316),(933,7785398364),(938,8892389100502855794830),(1000,129758144315567),(1014,103367400751576146292432918),(1016,1013428126947156118),(1019,1026944424327372998),(1020,1094477526137757862),(1021,3579091737046895820829),(1022,8929264583050610270409),(1023,1020159310606137088054317826082),(1102,1094495120471548102),(1103,1058448728716075162),(1104,12322934001327489499206),(1105,196819561537603),(1106,196819561537571),(1107,125359158403281),(1108,113813011112078),(1109,13577587343757813801040),(1110,3383655),(1111,2629919),(1112,1035951067181686880),(1113,6308626464),(1114,1558298803491651610),(1115,114363102478507),(1116,1094503917571096746),(1117,1058459725644292241),(1118,28411823012470417455759374),(1119,3449209),(1120,3088705),(1121,29058596896),(1122,8264979067335235330075),(1123,1094503917638443206),(1124,1026940026482163865),(1125,1585320401054597151),(1126,1693417239149863000),(1127,8486484160886587252763),(1128,2892063),(1129,3506270),(1130,2028466290842674116885172300431366),(1131,2351198),(1132,423355959239426062),(1133,3383390),(1134,57180913598520),(1135,1040450275608510665),(1136,508966138500857936),(1137,1040428282691272873),(1138,508965588073840688),(1139,1085492868750647503),(1140,436900846807679008),(1141,53332421574688),(1142,4280153588489935061062),(1143,1382641371768307718),(1144,1080943081916342302),(1145,2028448957264014187371642338213922),(1146,63777983365176),(1147,279807395981347102397873684514),(1148,3481959),(1149,1914086473058533414),(1150,8486326530506415726742),(1151,522479686094930008),(1152,226507180802104),(1153,1058466873409683663),(1154,100615380738099),(1155,8855477612254001168582),(1156,1094495670428688586),(1157,68916704768359992030445718),(1158,8412692695292820635790),(1159,15034073183),(1160,1040449725382910150),(1161,1026937277300465809),(1162,128649974784033),(1163,1035945575932575886),(1164,129758144512043),(1165,1058448728514674830),(1166,1094477526137757846),(1167,1094478076094898346),(1168,113813010628679),(1169,120960977617101),(1170,129204092354590),(1171,101167352135703),(1172,86441664500191847218667534),(1173,1049439330438029478),(1174,1040440377856114857),(1175,15034171487),(1176,123154966257695),(1177,13577312593941759467568),(1178,1013423728900579470),(1179,170427993702438),(1180,133605831188693),(1181,25502253109),(1182,118211527385238),(1183,3023207),(1185,4169446102449242177584),(1186,8892366596800853450951),(1187,1062978716488294570),(1188,132506923163821),(1189,133605831123122),(1190,819748601811025974),(1191,2629947),(1192,3578934093467349237791),(1193,1026944424662892697),(1194,1044962122311065775),(1195,3468204076233776087054),(1196,4280081525947692154912),(1197,3121523),(1198,3514721),(1199,2892097),(1200,3481935),(1201,25568935968),(1202,172634801659954),(1203,14631485535),(1204,3383643),(1205,69521315265630145689002184),(1206,282280554095039643588122443803),(1207,3416379),(1208,2580767),(1209,86322065391674),(1210,103367400751576146292432966),(1211,114363102478511),(1212,8412728729038447321295),(1213,1040449725382910154),(1214,3440734),(1215,1026944424327389391),(1216,14362984543),(1217,14362075215),(1218,2629943),(1219,63777580449824),(1220,94909679945352030904270907),(1221,3449175),(1222,3383639),(1223,2547999),(1224,3473502),(1225,96768768712846),(1226,117659958689849),(1227,1040432131183337622),(1228,1008923976489705526),(1229,3416445),(1230,123157516910649),(1231,963869287847886934),(1232,14315123807345938333762),(1234,133606032556210),(1235,16309330098),(1236,7933050325029493072014),(1237,103366643826843),(1238,12617998514),(1239,1062978718233223343),(1240,1094504467595583658),(1241,3383631),(1242,3416411),(1243,232760233695066539720165605402),(1244,1094503917571162290),(1245,114363102445743),(1246,14832607381),(1247,14362722399),(1248,13960339654),(1249,15369683039),(1250,13825851487),(1251,120960977617103),(1252,1044962120432017583),(1253,1040432130981970062),(1254,1040443126635159694),(1255,7896143326083057901743),(1256,8486484121853924925523),(1257,1612350795918393382),(1258,15034138719),(1260,1053905541636317214),(1261,1089999759597133854),(1262,8634085096041432768608),(1264,16309330130),(1265,102816149790862),(1266,113812004274351),(1267,1035930179346415643),(1268,3481969),(1269,3984920108318981578781),(1270,63227824635936),(1271,1008926173768187997),(1272,131957301846188),(1273,1080987070167130256),(1274,3383659),(1275,4243260102541874757706),(1276,3039547),(1277,792727553399988360),(1278,3383667),(1279,3039553),(1280,12416630957),(1281,63777848885280),(1282,3121515),(1283,486447590205521994),(1284,1670897591410032720),(1285,3039543),(1286,188573224206392),(1287,130307833036972),(1288,102816753819802),(1289,3121529),(1290,522476937382953016),(1291,265743167696142362),(1292,247613398103517356855681761286),(1293,247607957051759260403119570950),(1294,1693416687716180024),(1295,1693417238075727897),(1296,3416435),(1297,3088755),(1298,1657454962584191024),(1299,986407629701660826),(1301,15772434587),(1302,15772434575),(1303,1693415589211209784),(1305,544757696257672149703024877708),(1306,13651108582383788974135),(1308,436900847075721241),(1312,3984978658961421320218),(1313,103915594293390),(1314,96218677321870),(1315,1414193508872806426),(1316,238048227246122),(1317,1026924631440031901),(1318,247615211787421711076870914114),(1319,123615100291544634567647238),(1320,208914793455708),(1321,824256049930616982),(1322,68917073721256414755258518),(1323,1035946125889749142),(1324,1013428127551529110),(1325,1094495120404332698),(1326,1657386792460615728),(1327,3449191),(1328,1040449725315760270),(1329,13960339611),(1330,8412728729038447386824),(1331,1058469622188753101),(1332,1026942225639637192),(1333,8412710711340798976150),(1334,1765467132310904838),(1335,118211594494102),(1336,120410617782426),(1337,1080963428250878096),(1338,1026944424662982860),(1339,100616455241779),(1340,101716906582168),(1341,1711543786435682336),(1342,1026944424931451080),(1343,7718404190),(1344,1693417237404647449),(1345,7969961829225159319755),(1346,1914089222441615402),(1347,1085491219147604166),(1348,126456253759655),(1349,1035928531555958934),(1350,13097638698481107927106),(1351,2028404386284037923462673126932486),(1352,508963937866612768),(1353,1085492869623087313),(1354,1094477526070509718),(1356,1094477526070542490),(1357,1094495670428688589),(1358,104576031423285595509874717),(1359,51680804995104),(1360,119311374598343),(1361,122407096840658888262115334),(1362,1094495120471548054),(1363,1080993118353596618),(1364,252563344724350999822212415494),(1365,1058466322915647686),(1366,1026944424931295389),(1367,1080957378722119729),(1368,10551929440923711389721),(1369,1094498968359362743),(1370,856686849419560108616812060701),(1371,63228227551288),(1372,436900847076180000),(1373,1526756559844163590),(1374,3948026620722459328591),(1375,53332421525578),(1376,32040223802813787805122594),(1377,1094500068944937170),(1378,14765744338),(1379,102816485294234),(1380,129207382007965),(1381,1630365194696540234),(1382,62871485144761566481203340),(1383,134702725243050),(1384,819754099772031030),(1385,86441664356061815668711446),(1387,1040449725517127830),(1388,8296213658008971232580548394475534),(1389,120960976511003),(1390,101167351095319),(1391,134156727500883),(1392,25503309940),(1393,1099011914909311159),(1394,203417369460818),(1395,27649245216),(1396,134156727762995),(1397,133604756594739),(1398,1292563883072307222),(1399,7453250304037310570638),(1400,1094503914618151066),(1401,8966176092744169717970),(1402,106389051217824415813804064),(1403,436900847009071136),(1404,1085463728873414798),(1405,3468397745861227175958),(1406,3407966),(1407,436900846807285789),(1408,208922980810851),(1409,3121246),(1410,63778922938460),(1411,3514711),(1412,940931148091872750460773875746),(1413,51681006272538),(1414,1044962122311065769),(1415,436900847076114464),(1416,1058449279075868826),(1417,7785513054),(1418,8892398111550401233038),(1419,3547447),(1420,423369154989801494),(1421,8302025743848535433361),(1422,1094495120404332701),(1423,8560329705972183711912),(1424,1657386792259280973),(1425,1666456668710273139),(1426,6308692000),(1427,8486475169637231820950),(1428,1058470172011749578),(1430,8560329705974331457736),(1431,8486466158589753516232),(1432,1103484725191131290),(1433,120410617757883),(1434,13208332681418425622535),(1435,104575551798932479471476767),(1436,1089973376687325334),(1437,8966198612941531087050),(1438,8855495625552529318092),(1439,11437373169657520209951),(1440,8412701705241055846598),(1441,69521536631065378811396296),(1442,2271889873848535090615370251567138),(1443,15839617250),(1444,1085496717980852429),(1445,120960977617099),(1446,120960976576587),(1447,8929061902373466046630),(1448,118761685434451),(1449,12765570287405264789533),(1450,208914994831405),(1451,1666456664415027250),(1452,1094504467595583690),(1453,1040450275608436886),(1454,2744641),(1455,1094504467595583531),(1456,229255959904348),(1457,13873608931871713525801),(1458,129207382007995),(1459,21475270688),(1460,8929206035155875692742),(1461,14610325769466728251436),(1462,25502310492),(1463,7718289500),(1464,1085494518957662409),(1465,8929215044004330766538),(1466,63228428927067),(1467,8966203116541158547657),(1468,1085495067505197165),(1469,916177787583101432530488442964),(1470,972895730301067417),(1471,31243321877580584061201579937868077580969868541986),(1472,1094503917571162286),(1473,1085496717980950733),(1474,120960977551517),(1475,133605428519127),(1476,127008761258150),(1477,6775141880085588885621298107613254),(1478,16443408573),(1479,118211594469399),(1480,240188780772685932243049463830),(1481,103366643761309),(1482,226503153811488),(1483,8929282601297611768013),(1484,522480785271013458),(1485,11585897409256630878234),(1486,65288783422205408773849233),(1487,21475762217),(1488,13872474023116080087089),(1489,136128068501605072126751667825461470355474),(1490,846785747288966696202599587919),(1491,208913384022073),(1492,113813011087535),(1493,119861331804371),(1494,34760417766588171598618703),(1496,8006855317920656318642),(1497,282281160255261593010564563010),(1498,1026942225304133832),(1499,13577312603838975057999),(1500,1914154643182379078),(1501,282282369181081207639739269186),(1502,9003105606939157643476),(1503,282282369181081190045405478946),(1504,114363101438023),(1505,1085482420906836110),(1506,73148867582310617599099087),(1507,1044962122311327951),(1508,8486479672687237652682),(1509,127008023118031),(1510,8412701696994047139994),(1511,8929206035155875651785),(1512,990912328505090250),(1513,1035927981598785678),(1514,118210788769875),(1515,15089945614031377539106),(1516,86441664482175249685929998),(1517,282280554205729115229634494482),(1518,1085463728604979342),(1519,1044962122311000233),(1520,129206576603278),(1521,1026942225639629000),(1522,129206576603281),(1523,932341891634348177),(1524,128108541165735),(1526,10551947455322220896270),(1527,96218677100583),(1531,1008920679633469535),(1532,13651113095330338922551)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2451884,get4 s2451884 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2451884 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4942368bf7121d 0xafa1c5c92f0a66 0x11b41c5834306d2 0x24bc29983cb024a) (w 0x49611689d5121e 0xbe45388a27057d 0xa72116c42d084e 0xe2e0e183698456)) (q (w 0x2ed21d9c1ad051d 0xbdc23d847907de 0x16c4117821a8a5b 0x242c1b8452f8b76) (w 0x17162b685e48a67 0x16ea300c3d10b75 0x1a2e1e885b1045e 0xf44345821b0b75))) (q (q (w 0x242e0d6821c8d17 0x11ea487c17304ad 0xc45e9492f8846 0x25061b8836f05ba) (w 0x147c293818f02e9 0x268e1a4857e82eb 0x149a4eac3050a49 0x14b41b749d785ba)) (q (w 0xb740ba452d86e6 0x62c10f825493bf 0x5de59c817702ae 0x169a513c4e90b45) (w 0x159c2b04a29840e 0x1a141684a31861a 0x28842d346858552 0x28ee1038242946f)))) (q (q (q (w 0x140c2828bc71105 0x29842998ad6947b 0x1074486453385ba 0x13ec50d4a3f87da) (w 0xb742924a97855e 0xc1417d842a95ab 0x2ebe0e3857e9657 0x10aa5dac5bf0bb5)) (q (w 0xfbc23c4beb885e 0x102a5f8cb3307aa 0x284c2f2440b840e 0x2fce1f783d49427) (w 0x29da5fac1ff04f5 0xbe41714a7782c6 0x2fee27485a497ef 0x2ff62ae83410ac9))) (q (q (w 0xd8a5ffc9c501a9 0xe0c2c74c018592 0x301605084169807 0xa3a2bbc5770ab9) (w 0x2ebe5fe855d175e 0x1902524ca490bd5 0x223c0b04c078bf6 0x302e01381d69813)) (q (w 0x5840d18c0d851e 0xfbc1eb4c0f8f8e 0x304e3e381609823 0x8d2509ca130bb5) (w 0x74a11ac5b31296 0x2e2416f4c1582f2 0x30662788526982f 0xa2a60dc4f10a41))))) (q (q (q (q (w 0x62c0e94c1d8462 0xfbc1e94c1f8322 0x68c521828e9843 0x30761148c1c9847) (w 0x1dc2612c5311775 0x110c3c14c278886 0x150659585409853 0x17fc595c6e109d9)) (q (w 0x30b6189835e9857 0x762617c31306c1 0xb041b24c318316 0x30d64fe85a69867) (w 0x30de24184910f45 0x226261cc5bf10a9 0x16fc3b74c3b8b7e 0x30fe1648808987b))) (q (q (w 0x296a620c4e91029 0xc3c3504c438056 0x2b7e2de8ade988b 0x311e15b82b90959) (w 0x1f2a4f7cc3713dd 0x2a42134c498ad2 0x6b402681d69897 0xe941d582be989b)) (q (w 0x7c40f68c12989f 0x5540ad8c0e98a3 0x15da607c1c7038a 0xdfc2694c53834e) (w 0x315e295858a98ab 0x1ed262cc04103ad 0x1bdc2a84c5198a2 0xc4c2344c5b95fa)))) (q (q (q (w 0xeb61d682be98bb 0x144262fc0ed08ed 0xb845b445c78b8e 0x23862b488e098c3) (w 0x231a631c4830f81 0x86a632c30505f2 0x5bc3da4c6782e2 0x6c43da4c698a42)) (q (w 0x13c41958c6b8aca 0x71c085879298db 0x159c2bf89eb0392 0x27ae2a18b1e8217) (w 0xb6c561832d07a5 0x31be27887c70572 0x1ee46078219163d 0x304c2bb85430216))) (q (q (w 0xafc4a589390aba 0x42e27887c717fa 0x5542bf853d18d1 0x16c42e683fd0216) (w 0x12ec01782df079a 0x31bc15f832d0f82 0xc34018855d17fa 0x31b43de84f10f8e)) (q (w 0x86a085c4f118d6 0x14ec15f43fd84ae 0xadc59d45cd8aea 0x8544a585cd0a86) (w 0x6ac5ac81751826 0x63c3e380310362 0x42c46384f10a4e 0x5cc607821a8357)))))) (q (q (q (q (q (w 0x173c2d987b502b6 0x149c0c785430572 0x15fc0ad810b118e 0x13c40d5855d17fa) (w 0x157408588c70b22 0xdba085c4f10356 0xa6a0d5c39f00a2 0x264214cc29902b6)) (q (w 0x150a14dc4e911f6 0x10ec3c245918602 0x110c3c048fb886e 0x110c3b94c0f90b2) (w 0xae415d83b098d3 0x23ee47d8c0e98d7 0x168c607c95b0bc9 0x109417d80b098db))) (q (q (w 0x31c601481d298df 0x251a4a0c0531281 0x31c40ec49478362 0x31ce08587ce98e3) (w 0x2f0e531802d1785 0x24c43a8813f0f85 0x31d604180d09263 0x15f2532c44d14c9)) (q (w 0x141429f457d8a0e 0x2cde25e8b368a7f 0x1fb2602c4c11809 0x140c36447ed8972) (w 0x2ad625d8ab48d93 0x2d4a328c4bb0ca1 0x130c3734b53897a 0x2a7625d8a9c8dcf)))) (q (q (q (w 0x2e92494c4bd1251 0x13045ec4ba58976 0x31de25b88d297b3 0x173254bc151152d) (w 0x278456145cd8a0e 0x1bae15686ea9587 0x2eb218bc2ab062d 0xadc4b54bad8976)) (q (w 0x189627f862492d7 0x23da4dbc4b9136d 0x13fc36848f789fa 0x1cb627e872c8da3) (w 0x16b256cc4c115b1 0x12e44ba45ad8986 0x315625a8c5492eb 0x28e255ec4bb1579))) (q (q (w 0x18340254c79827a 0x173c2d94c7b8bee 0xc9c0d54c7d9296 0x320623e847698ff) (w 0x144a641c2df118d 0x146c5f44c8589d2 0x5a60098168990f 0x76211dc2990475)) (q (w 0x13ba14cc04102c6 0x141c5a34c898dc2 0xb0418689b69917 0xb460549b786de) (w 0x14845c48542991b 0x32462d784f4991f 0x324e2ae8bfd0afd 0x224264ac52b1129))))) (q (q (q (q (w 0x305c2934c978a56 0x32661958916982f 0x2192512c9e91449 0xc4c2aa4c9b8b7e) (w 0x16de2de85b6993b 0x283a64fc1a703a5 0x199c1b84a0f8682 0x29c12a466783b2)) (q (w 0x328e10c82349943 0x29d2652c3bd0b45 0x16fc4474ca7894a 0x32ae2df8c089953) (w 0x582656c50302c1 0xe0c42a4caf8426 0x16fc44d4cb18ede 0x32d6017828e9967))) (q (q (w 0x16c265bc52b0bb5 0x3b423c4cb987a2 0x32f653182909977 0x2cca65fc5b50f9d) (w 0x268c2b04cc1865a 0xa4c10982889987 0x10b417c8a688513 0x9c5214a69884e)) (q (w 0x3a41444cc58522 0x3316662828a8513 0xa72663c0a70ee5 0x17b43e14cc98426) (w 0x333651085a49997 0x333e64981c50ab9 0x94a668c195191d 0xed46404cd382e6)))) (q (q (q (w 0x256e4ad8b6c9903 0x2b7e2338adf0bcd 0x234c46d86c30e62 0x335e16487bc99ab) (w 0x1f2a5bfc2c916fd 0x336e3e78cd98216 0x189447b84390bb1 0x1b8c1ac858899bb)) (q (w 0x1cc439c88ad13d2 0x337e2df852b0bca 0x1692670c2070489 0x307c6564c0f981e) (w 0x81c6074c1d983a 0x2cc65988ae2981f 0x296a671c5ed0249 0xdaa672c02d0062))) (q (q (w 0x1092673c42508da 0x21340b04ce988da 0x33b606b87a299d7 0x33b2677c3a7057d) (w 0x5e46384ced81c6 0x33ce0cd81d299e3 0x2443c04cf582c6 0x28e43bd4cf78142)) (q (w 0x1e4a51cc125104a 0x1ef267cc0dd01c6 0x1e6a67dc4bb097a 0x24c4054cfd81b2) (w 0x202267bccf70ef2 0x582617c817185e 0x220c0b04cff90ee 0x340e18685529a03))))))) (q (q (q (q (q (q (w 0x2272116c3d10459 0x2272182c2fb060a 0x31ba682c2f705fe 0x24e444e85190652) (w 0x296c18282bf17c6 0xc161e8847714e2 0x91a28cc97f14c5 0x32441484c6f8142)) (q (w 0x2ccc07781b30aca 0x341e1d0859e9923 0x333e2ae8595199d 0x1b842de8b550bfd) (w 0x2d5627384ef0b66 0x15fa684c1a104f5 0x15c42c5434d869a 0x28a61de8a289a17))) (q (q (w 0xd8416483131121 0x64c0fc4d0d86c6 0x2a7a0fcc06900ce 0x8642da4a9f84c6) (w 0x29e60ad8a789a1f 0x1a2688c38311c9 0x2182689c1c9038a 0x139c2b385470ab6)) (q (w 0x2c5c49b4547861a 0x345e09987be9a2b 0x346e2f68d1990b2 0x18bc2ec85bf09dd) (w 0x341a317c5f90e5a 0x75c1b786670ab2 0x2c92333c3a100a2 0x21643df813319c6)))) (q (q (q (w 0x34761358d078bda 0x2efe2df85cb177d 0x347e2f385e90376 0x1754690c1bb0bc9) (w 0x19fc5b382a302a6 0x266c68f848f0992 0x10f42f58afd0ce6 0x216c41a8d1d0882)) (q (w 0x17b442c8ce30fb6 0x123433f44c990c6 0x131e13684c69a47 0x30962ef8ab71849) (w 0x2114277837b1519 0x1d7c2f286670b7e 0x18bc47481df0376 0x12346128269053e))) (q (q (w 0x266c45f8d1f091e 0x20d468e8afd12fa 0x216467187db10b6 0x21840ee87f30bda) (w 0xa92264c8630992 0x17ac339862f9a2e 0x218c2f6885919c6 0xa92264c4c90ccf)) (q (w 0x11f43854a8d9a36 0xdd4176812309ca 0x27a4339858f054a 0x309621789910bd6) (w 0x1724176856f1775 0x176c2c7858b0b7e 0x19b433788bf13d2 0xbb43124bbb8542))))) (q (q (q (q (w 0x179c2f2858f07c6 0x19ac337899b13d2 0x1d7c1d2896a9a37 0x259c4c0812f167a) (w 0x346c1528d1d8f7e 0x2eec13585d504d2 0x1f6c42d8835184a 0x16042f7886109ce)) (q (w 0x177c46082a09777 0x162c2b88bbe9183 0x19bc45f89e9119a 0x342a612c52b0cda) (w 0x23fc4c88bbf13d2 0x30941528d1d0a56 0x216c5dd88c104d6 0x218428584e70fb6))) (q (q (w 0x13242c085ef0a56 0x236c68e82a29183 0x176c395871f0ce6 0x1f6c42d8bbf0bde) (w 0x26025ddc86109ce 0x2112612c967178a 0x18941cf82e906be 0xf8c2a3858509ca)) (q (w 0x2c4c4b0847d085e 0x30944c88b6f11fe 0x20d45df85ef028e 0x9b43c0886109ce) (w 0x2f5c37084ef0b42 0x79c3af8bbb04d2 0x160429581e103ca 0x132442d87db0a16)))) (q (q (q (w 0x71c60644c99182 0x6bc2ae8c93199e 0x16f45718c9a8a8f 0x2eee2a387f29183) (w 0x1efa685c1170f7d 0x346e13e81138226 0x16f42d98d1d83fa 0x260268fc2a50bca)) (q (w 0xfc463e8b310a32 0x20845598ae30432 0x266c15089951a3e 0x1c1c339860911b6) (w 0x21742c587110e0a 0x13921f8c5810bde 0x48c28cc47d085e 0x22fc15185e90bbe))) (q (q (w 0x2bf44be86731336 0x18244b24d258bd6 0x13c39e8d2783ae 0xde419b884514a2) (w 0x1cac0278d269a53 0xbb41be8a2f108a 0x54c0fe8d290cfe 0x16f42e585c90b66)) (q (w 0x284c3ed885b106a 0x349e2b4852b1042 0x349c69289e51301 0x34962b4852b06ea) (w 0x31c268dcd1b0545 0x202c49b8d2782c6 0x7f468d88211182 0x22fc2ed85bd0b66)))))) (q (q (q (q (q (w 0x1c243398b170c12 0x349447085890e22 0x2112692c5690a56 0x254c5d5837d12d6) (w 0x11f419b84e50cfe 0x16f42e485e90b62 0x20d457e8b131336 0x25ae1ba885d10b6)) (q (w 0x259c4c083290355 0x154a4b5c14712d6 0x27d418681d70336 0x1c14694c1ab00a2) (w 0x15a447085891302 0x1e040a9896b1a57 0x1d7c692826d04d2 0x7740f381e103ca))) (q (q (w 0x142c3ed885b07e2 0x16042f785690a56 0x219427387f312d7 0x340a692c4c909d2) (w 0x1440eb836f0336 0x349468388629a07 0x29244b6827e9a0f 0x7a22a4c5490376)) (q (w 0x54c323867f0712 0x7f452481b70c56 0x175424785b309aa 0x17942f485bd0b92) (w 0x17ac30484e70a92 0x2bf44cd88d312ba 0xa7c134826b04c6 0x15260168ace83d3)))) (q (q (q (w 0x2b8c10c8c7d1662 0x341c4ca81e91042 0x21642f58673151a 0x349443185ed19c6) (w 0x139c3ed885b106a 0x7a626484e910ca 0x1326247848d0d01 0x324a323c26b0bb5)) (q (w 0x342413d81b50336 0x6d40d88c9292db 0xa845cf82690bfe 0x218427387db10b6) (w 0x218c0f484eb0dc2 0x16846124a8d8bda 0x191a567c5ed09ce 0x16f41108b550a6e))) (q (q (w 0x2b3c43285b318fa 0x22fc4b681fd11b6 0x19ac336865b1336 0x1f6c42d8a8d0cd2) (w 0x1b84321886109ce 0x17b443181e909d6 0x1592323c7f31042 0x2eec3234a8d865a)) (q (w 0x191e2f6886109ce 0x348a567c44115e9 0x49439f4af5891e 0x191c42c862f0e7f) (w 0x66c0ad8c928c8f 0x16cc0fe827b0436 0x9a45d0893a96ab 0x7840f28bd7177e))))) (q (q (q (q (w 0x216c39f85ed10c6 0x7a427586e10fb6 0x22fc335899b0c8e 0x24ac405473f8cda) (w 0x25b45fa852103fa 0x1cac4cf860902de 0x15742ed819b034e 0x217c27385670b06)) (q (w 0x13ac370864310c2 0x88443187f303d2 0x25b40ff880a9257 0x1cf4294860912aa) (w 0x9a4495893b1426 0x2e7c0f08bd7177e 0x139c3ed885b10c6 0x1cfc321886110be))) (q (q (w 0x7a427586e10c8e 0x5cc63846438fe6 0x345c15189951257 0x1fcc32185ed10b2) (w 0x191c39f81dd10be 0x5cc4ca464383d2 0x1fcc0d781d30546 0x2eec2f688591a2e)) (q (w 0x139c39f86431042 0x7740f4886110be 0x16845a746438c8e 0x7a4495885e8c8f) (w 0xf9c2df8bb28e7f 0x17942c582ef066e 0x25b62b48a5d14a2 0x17945eb85bf1655)))) (q (q (q (w 0x15a44b68b2b9276 0x20d446d8ce310c6 0x266c0f487db10b6 0x19a433789e90cd6) (w 0x172c6154bb38c86 0x15a45954bbb8b7e 0x182468f88da9657 0x25b464d87110e0a)) (q (w 0x139c42d88350bca 0x2ecc321856903d2 0x14a44aa87f292db 0x1ce639c89e90b16) (w 0x139c150899512da 0x15a45d981e910be 0x2f5c370496d8c86 0x28ec49b84ed03fe))) (q (q (w 0x58c0b9880b132a 0x2cac39e8b1718e2 0x218c4b681dd0fe6 0x7a442f87db10b6) (w 0xa8a4b6c8210c86 0x1fcc68b873f132a 0x17b442c862f03ba 0x1792317cbb312da)) (q (w 0xa844ca88c10e72 0x18bc0f4885f09ce 0x18be32185691766 0x14840b18d0b048d) (w 0x26541518a130a52 0x2c5c46d892b1016 0x1fcc5dd873d0e62 0x7740f281e11656)))))))) (q (q (q (q (q (q (q (w 0x216c43185690c5e 0x7a442f84e70fb6 0x1fca317c6431766 0xa8c0ee89951256) (w 0x17b442c8d17054a 0x2ecc0f4885f0c5e 0x25540b98cd083d3 0xdd428c462f9256)) (q (w 0x190e29e8bde8a33 0x18cc39cc00f02d5 0x133a39fc937048a 0x6b466245d18ba2) (w 0x94c11a8c249183 0x9ec28981fd02c6 0x7a432d88ad11b6 0x17ca4b6c55d0336))) (q (q (w 0x159c1f8858b1936 0x18bc42f852b168e 0x11cc42b43f18b02 0xed4230830d08fa) (w 0x266c5138acb0302 0x1c1c58989f513fa 0x162c4328c9b0e0a 0xfc4430856912d6)) (q (w 0x18bc42f852b03d2 0x2d5464d43f18b02 0x2fd2230c8210b7a 0xf8c312855d0336) (w 0x177429a85370ace 0x11842ed85e50bce 0x19b432d899b117e 0x208415086690cd6)))) (q (q (q (w 0x16043ed88350a8e 0x14d452647079016 0x116419a85c906aa 0x29442f28a5d0b16) (w 0x236c4cd89e91596 0x19a4335866f13ea 0x15421aac5690542 0x218222cc569033e)) (q (w 0x216c41a870706aa 0xfc61f8899503d2 0x1792383c07d0dd5 0x2cae2c58a4d8ba6) (w 0x29362b48a4d06a9 0x246a1f8c3f10fe5 0x6c43184b5580a6 0x176c1ef88f69767))) (q (q (w 0x22fc5b68bbf8bca 0xa84335866d1336 0x7f4101825304b6 0x219464d85a30b4a) (w 0x1f6c41a84f102e6 0x2aac4b34bf583d2 0xb041ba8359108a 0x96c68e825286b3)) (q (w 0x163c38886730542 0x144c0b183591522 0x2fd442f852b0dc6 0x22b432d81e911b6) (w 0x2d544c04a9193fa 0x2d525fac17316ab 0x217c295851302c6 0x22b40f488db17ea))))) (q (q (q (q (w 0x1fcc4308a911042 0x219464d8bf89523 0x22fc5df85e696ab 0xa84335866d1336) (w 0x326c2d185a50402 0x7a43ed883510ca 0x2efe33982a08403 0xd642c78bf58e22)) (q (w 0x13c442f852b0dc6 0x22b40f488db0402 0x202c1f8899513fa 0x80643083f11522) (w 0x7a442d883506a9 0x272c029898086ab 0x66c1aa89950fe6 0x7a42b488db0aa2))) (q (q (w 0x8042a284f313ea 0x1041b8420187e2 0x2dcc193898086ab 0x121c1ef88571732) (w 0x11f443281e907b6 0x163c17685d89523 0x17fc54888f70d02 0x2db42f2833b0ae2)) (q (w 0x20d427888651936 0x1aca548c7db10b6 0x139423e8b0905ca 0x216c41a873312a6) (w 0x2332359c7db10ba 0x2c24368862507c6 0xdd4359884506fa 0x217c295858f0b16)))) (q (q (q (w 0x9b413487811522 0x1f6c42d8835173e 0x1cc438f870507e2 0x19a415082a50246) (w 0x19a41528d190402 0x144a1f8c8610402 0x29342c5408f811e 0x7a442d88350ad2)) (q (w 0xfc410087310e0a 0x27f42c189008403 0x202c4ca8b55181e 0xfc664d886503d2) (w 0x176c2b3896d0e3d 0xba437146b39426 0x23fc47c83df088e 0x30944c88b6f1732))) (q (q (w 0x9b41348bd70d72 0x18bc42f852b0d66 0x216c4328c9b07e2 0x8043f981e90fb6) (w 0x1cce2c085ef098a 0x182445f84610bb5 0x1cfa3c0c5eb12fa 0x172c2d985f903fa)) (q (w 0x22fc30185db0b7a 0x9fc2b38b5e8e7f 0xa8c23081130bca 0x1cfc336865f0e6e) (w 0x20843ed885b0f02 0x179242ec80b0a16 0x2bf4304899b08c2 0x180c49b49018bd6)))))) (q (q (q (q (q (w 0x11842d9865f03fa 0xa8a230c80b0b7a 0x2c5c12387bf022e 0x11842f2873d0ce6) (w 0x160c29081631202 0x202c4ca885d0a52 0x1fcc0f281e10c5e 0x208439985810402)) (q (w 0x1b8c0b48512822f 0x342433088f902d3 0x17e40fe863f0c66 0x16f42e585b30c56) (w 0x14ac0b4465f8a56 0x260445d8b3c82d3 0x5a447c899112ce 0x1acc13485f90c66))) (q (q (w 0x1f6c42d823d0cbe 0x1fcc0f281e103d2 0x160410081e70ebe 0x197e29588610e66) (w 0x9fa230cd2708c1 0x18240cd82a30226 0x159c395855d0ce6 0x1e042308a130bb6)) (q (w 0x217c295865f132a 0x7742c08733022e 0x208443082010fe6 0x18d42e58628822f) (w 0x23e445f81690bb6 0x1186295899112fa 0x346c324807b1735 0x5a437686730c12)))) (q (q (q (w 0x18ac2fc863f0c66 0x8040f081e508c2 0x18a642d87db03d2 0x44c0b18cf304fd) (w 0x182445682a30a26 0x176c395871f0ce6 0x216c23086290b96 0x7840ee81e90fb6)) (q (w 0x14ac10087f303ca 0x260463f896688c3 0x18cc0b488f91322 0x168423082690bf2) (w 0x8f4495885f09ea 0x7740f487db10b6 0x1d7c3f981e503c2 0x17bc430820103ce))) (q (q (w 0x5a608b88210b02 0x1a04230c3370b11 0xba45eb86d11612 0x176c2ef85cb0b92) (w 0x19cc4cd88bf0dc6 0x2bf44be89e911f2 0x14ac0f289910bd6 0xba436885888c53)) (q (w 0x27a43718a2f06b2 0x19b433788ad117e 0x7a43ed88350cd2 0x2f9c42243598a56) (w 0x1b8c28982c502c6 0x2e6a32fc52b03d2 0x1b4432f86ed0c12 0x172c315863f03ba))))) (q (q (q (q (w 0xd64151811303c2 0x7a431481e510c2 0x1d7c41a885b0fb6 0x18fe10087f303ce) (w 0x197c0b3898305a1 0x14ac0f486e30a26 0x162428c8a2e85a3 0x266c382871f0bd2)) (q (w 0x18fc16886e5115a 0x1a1c1ac82a30246 0x7940ee85cb17ae 0x17bc0f3875f0fe6) (w 0x18a4295880b0b02 0x21841f884f110be 0x20840b48995022e 0x216c3ed81e90402))) (q (q (w 0x2f5c3434359906a 0x22b468d82d103fe 0x1cac38f86730c12 0x14ac31483590bb6) (w 0x26541f884f110be 0x208408b81691016 0x7a43ed885b106a 0x79c3af87f303ba)) (q (w 0x179208bc8610402 0x25f44cd88bf1742 0x13c44ca8c9b15fa 0x23a0b4c7f302e6) (w 0x26040b4885f0a56 0x74c0eb816300a2 0x7a408b8547035e 0x1d7c3f981dd0b02)))) (q (q (q (w 0x23e430820103ce 0x28b408bc1b103ad 0x1cc4694884482d3 0x326c58985e519be) (w 0x15a42f7896b10ca 0x1fcc0ee858103d2 0x23c10081e70ebe 0x1fcc317885f05a3)) (q (w 0xcd430543598b02 0x17a449d85e50a6a 0x1be44cd873f1596 0x15a44c88afd12fa) (w 0x182e02889808a33 0x290437e81131185 0x182c0eb819b0aa2 0x20d42b483f10a32))) (q (q (w 0x7740f487db10b6 0x1d7c3f981e503c2 0x2654405820103ce 0x44e168808f06b2) (w 0x1be44cd893b08b1 0xb462b4899115fa 0x216c168860b13c5 0x7940f081e90fb6)) (q (w 0x1d7c0898821011e 0x8043f981dd03ce 0x14d41be8d2a8227 0xf9c0d58681108a) (w 0x1794186833517ae 0x266c565893b0bd2 0x20d44c88afd0df2 0x7740f487db10b6))))))) (q (q (q (q (q (q (w 0x8040f3875f0fe6 0x16042f7808f0ad2 0x147449a898085a3 0x17bc168860b03b2) (w 0x1d7c3f981dd0b02 0x44c279820103ce 0x264a047c08f0a8a 0x14c0eb4113809a)) (q (w 0x1892168c1b10403 0x199a19ac43d0882 0xcb46484359811e 0x5cc12d826687e3) (w 0x17941ba8b7884cf 0x14a42eb85d311d2 0x217c63881630a26 0x23e415189951256))) (q (q (w 0x236c4c886690e62 0xd640ee8ce303d2 0x218c2f688591a2e 0xdba047c7f3011e) (w 0x30720f4c04f0652 0x2daa1acca79035a 0x15a462d44598c56 0x12dc0998b248a33)) (q (w 0x18a60ee82a08c17 0x18ae4c0832712cd 0xf4a31fc1e71805 0x2c3a32fc5bb1296) (w 0x26d456f46618702 0x2742f846679336 0x7560cd81d48d0f 0x1bc00482ed1431)))) (q (q (q (w 0x134c2f3833907d6 0x3dc08e811b09a2 0x181c4ae873101f2 0x9f4331865b0c3a) (w 0x1be25b80d70922 0x17c207bc8d70dcd 0x15a42c540f981be 0x124607c85f88673)) (q (w 0x133a30ec0970d0d 0x170c2d2465b8882 0x170e36f815309d6 0x952331ccf70f7d) (w 0x13c460b4687846a 0x1b961898b368d67 0x1bf60de81c50ac1 0x2f6a1d6c3a70759))) (q (q (w 0x1cce13f827b00f6 0x1a239fc19b1395 0x13a42d44781807a 0x1fce0cb8b0c8fb7) (w 0x2166115823104a5 0x1ec242ec083052d 0x98c3cc48bb8b7e 0x846477821091af)) (q (w 0x23be149829515a1 0x2e4a480caa302a5 0xab420d496b835a 0x76406a496d8552) (w 0x260e0ee804102c6 0x1ee0a7807b0421 0x8460508aed0d51 0x17e24c9c0531489))))) (q (q (q (q (w 0x774459499584ba 0x290602388d893c7 0x75a3a5c4830e95 0x9b43bc4a4d83d6) (w 0x2543b94a7984c6 0x76204ac40119ee 0x119a548c1ef02da 0x234c18886c3080e)) (q (w 0x98c3ab4adf9572 0x2c36241876095db 0x2cde3d780d910e1 0x10a213bc38104ed) (w 0x2af441f44299866 0x2fb25aac2ad106e 0x38c56f4b5f8c4e 0x2dae0fe865895bf))) (q (q (w 0x17625a7c171169d 0x1daa5b9c50109fa 0x7f46504b938626 0x1edc1318b249737) (w 0x215c050880c9743 0x2f9e0708a1897b7 0x11a20fac1f50f01 0x2bf458789b50666)) (q (w 0x8bc0b047818902 0x2fb60718804845f 0x4125fcc03f0209 0xd3a42ec10910ba) (w 0x2140824c03805e 0x95a612c49f181f 0x9cc5ce4c33831a 0x29630980a4973b)))) (q (q (q (w 0x184e13882151941 0x158262dc03500cd 0x300c0844c918afe 0x331610386589807) (w 0x1f42fb861b01cd 0x4e409f874e81cf 0x196e1bd865a8c37 0x334613184370bbd)) (q (w 0x304a66fc2c90a2d 0x214a679c2950526 0x2022683c8510ad2 0x98c5684d0b84c6) (w 0x346604280d09a2f 0x346e21a837b11d1 0x21a43ee883711e5 0x222442088f29a3b))) (q (q (w 0x10403448f38fce 0x30ce61980ce9a3f 0xee450c4d2384e6 0x12162428ab49a4b) (w 0x1b120dec1bd02c1 0x1216242812916be 0x2ad64488cb7112d 0x2d7e4158cb7105d)) (q (w 0x33605380cd1941 0x1dca694c12915a5 0x582695c133027a 0xb244494d2d9116) (w 0x34c643581609a5f 0x1dea699c76702c1 0x341c2f44d358886 0x34e61bf88e89a6f)))))) (q (q (q (q (q (w 0x309a69dc33f0065 0x1dba694cd351a52 0x25ea69ec8550702 0x241c2c887fd0652) (w 0xb7451e8bc70d1a 0x55c5a745918a16 0x34fe282851e969f 0x10aa6a0c9f10ac1)) (q (w 0x14ac46e4d4385ba 0x351e2108aa09a8b 0x109c06583f30111 0x315a044c0a71942) (w 0x32cc5fd4d498ad2 0x30ea5fdc89b112e 0x1d1c3d14c3b8ad2 0x15a45824d4b95a6))) (q (q (w 0x353e52888709a9b 0x15ec2bc83451a25 0x33c619801c8af3 0x1a4181801e9867) (w 0x7241a6430380ca 0xc1628283048393 0x252089c1eb0225 0x12fc6004095847a)) (q (w 0x300625d8c2c869b 0x2b3a598c2131661 0x5340cf4acf896a 0x1c0627f8700833f) (w 0x11625ddc1511775 0x12dc5c8445989fe 0x12e625c8d0c896f 0x2a3a037c12900dd)))) (q (q (q (w 0x5546784a8f829e 0x3de26180f69723 0x2f0a616c4f10b61 0x12d432d4bc380a6) (w 0x12ee25d8c5c896b 0x1d2a32dc5011775 0x4e43fd44b18962 0x12fe25f8b7e8e97)) (q (w 0x20d23fdcbfb1125 0x2dfe154884312ea 0x5825ddc1810ed5 0xb0418541c18382) (w 0x2fee66b87c88617 0x1fb462ec2c910d9 0xe0c1a64cd78832 0x34364b6883499e3))) (q (q (w 0x20926a8c173191d 0x19da6a9c821086e 0x172434046778006 0x144c00986849aab) (w 0x1a16160870c8027 0xf445338a750161 0x355e31285e48e1b 0x2f1c4eb818f0b21)) (q (w 0x356606b827c8b23 0x2d4246fc8df057d 0x24e45614d5b885e 0x357e1e88ac51abb) (w 0x3586431843710f9 0xb042d48a770a2d 0x29de213842b076a 0x358e67c8ced0f81))))) (q (q (q (q (w 0x2f861958d4117c1 0x75a6a0c4e914ed 0x359e1b78d658062 0x310a6b4c16d18e1) (w 0x310e67281d71816 0x31f26b5c04d022d 0x2bc46b6c4f31662 0x23f454a4d6f8432)) (q (w 0x7144f848fd8432 0x14c0eb856106de 0x35026b8c1b10656 0x17541514d41814e) (w 0x35d60278c989ae7 0x1a26bbc0eb1799 0x5040268d79806a 0x35f626285ee9af7))) (q (q (w 0x23a6bfc0e90f25 0x36062178437084e 0x1dca6c1c1dd18e1 0x34a604580a71a52) (w 0x1dcc69a87471851 0x2a3269ac08b014e 0x7746054a8d8362 0x4e409987929b0b)) (q (w 0x361e09987bc8273 0x31a6c4c1330f91 0x12a183c0cb060e 0x1a043068d1b0712) (w 0x2404c85fd0bee 0x17de00c80668097 0x119a306c1330f99 0x234c3618ab91ab6)))) (q (q (q (w 0x356e19389169a37 0x362e188808b1a35 0x182c32c808b1209 0x318c55c49058622) (w 0x2c9a6c6c7bf086e 0x295c1eb82b907da 0x110c6638a7687db 0x2ae452f8717085e)) (q (w 0x29de3e789db12fa 0x29dc2ae859502d1 0x1f246be87b5035a 0x5a66c68c6309ea) (w 0x19a405384c70ee5 0xa440d688db11fa 0x5a66c681690432 0xa4414785771991))) (q (q (w 0x5442d445958366 0x1a042fe87b5829e 0x25d404f8099058e 0x23a47ec3bd0fda) (w 0x9ba53bc8eb086e 0x16942d1853100fe 0x2d9c24685bf0bb2 0x1c7c38b86f70de2)) (q (w 0x25f457e8ab90cd2 0x8f443788db09d2 0x21b4434883704f2 0x29fa137c857086e) (w 0x9bc0d9855d0ace 0x35bc27a8a7710e6 0x1ec46a087ac84df 0x110c06c87710f56))))))))) (q (q (q (q (q (q (q (q (w 0x30dc55c8d8b085e 0x16544be8a5f0e2e 0x9bc0b48d7d09ea 0x22de01888b68b2b) (w 0x58253bc04d15f1 0x75c0b68a7f83da 0x23643c4804103b6 0x29fa593c08b014e)) (q (w 0xaf417089e51326 0x109c21583d70572 0x23ac2178443164e 0xa2413781691afa) (w 0x5a62ca80d5035a 0x86414881ad01a9 0x12341e2416982d2 0x8343268b6f0d06))) (q (q (w 0x9e42d28b9900fe 0xa262df897d0e2e 0xf165168ccf03ad 0x2d9c14484e910de) (w 0x6b411e88db0cd2 0x100427a88730fea 0x35bc0b4886d04de 0x9be1de87da82d3)) (q (w 0x86414881af1ad9 0x2e9447e87bc8513 0xb3c17386a08b2b 0x1fb420c84170fd2) (w 0x26ea167c7ed112a 0x1f3c14d85950582 0x12c49446838f96 0x23f441887e90097)))) (q (q (q (w 0x1c5c4698b070c0e 0x2ae4240847f12fa 0x14c45b81da8fb7 0x1f3c341859502c6) (w 0x1c5c4698b070fb6 0x2ae4240847f12fa 0x12c415459586ea 0xb3c2ca87c90fc6)) (q (w 0x11fc2408b7f16e6 0x23a43038b07117e 0x10dc469897d1572 0x175c305404b811e) (w 0x297c28b851513b6 0x38c48242cf92fa 0x58c167882b0f92 0x34d42158b390582))) (q (q (w 0x181c475842f0886 0x3540b4804b11a6 0x23c21b8af68097 0xdbc58a855e859f) (w 0x145e0d8832b00a6 0x23ac2218b750f21 0xb3c28b83ed014e 0x35f427a80d50096)) (q (w 0x1ef455e87ca8097 0x145e68d80e3059f 0x2af41868977103d 0xdd421383b5157e) (w 0x2c3c2178d53014e 0x20b424188eb1472 0x10dc4754595898a 0x145c18689768baf))))) (q (q (q (q (w 0x34d46c083b5157e 0x234c587860706ea 0x23c47584830886 0x5a406a85950bae) (w 0x25dc2cb85608a2f 0xb460d8832b05a2 0x1d6440f84830cc1 0xb4616881b114ee)) (q (w 0xf122cac1f11ad1 0x120c6c543c58362 0x23c309877301c6 0xb4457b84370886) (w 0x16544a483c5195a 0x35f4025851701aa 0x6ec396404b82d2 0x22cc5b385d90bca))) (q (q (w 0x1c7c334848d0b7e 0x2ae419b88db0e62 0x5b40e942d191d2 0x9ac68e451783e2) (w 0x6ec21e8441091e 0x2d9c5b782a30bca 0x20dc2df88b305a2 0x236c39886690fba)) (q (w 0xb46025887310da 0x347428ac2e70a29 0x165e3ee88370e5a 0x165c0ef8d7b0ec1) (w 0x7741ba8c7102c6 0xa8c263826b0f06 0x27bc247848d16ce 0x23a4459866914be)))) (q (q (q (w 0x131446d897d1572 0x23c21b80d50b2f 0x25142cf45d790da 0x10ac2a08567079a) (w 0x175469a85e51b02 0x181c217844303ba 0x165c459860b0e62 0x16543e088db11a6)) (q (w 0x21b416885d701aa 0x35f40b4804b10d6 0x5a64f181d68097 0x2de2168c02b0062) (w 0x15062ec85e50a52 0x34f22cbc5bf12b1 0x11e423e8b0f16de 0x29dc0b480530056))) (q (q (w 0x12c6be80d5035a 0x11f46b985e682d3 0x236c398866908f2 0x1a0e196847a8baf) (w 0x13242ff8d211165 0xed45cc8151055e 0x17645b9847705de 0x1cc423e826904d6)) (q (w 0x2ae44748ab70e3e 0x2bd23edc5bf11b6 0x74c0a981630a2a 0xc342a9819b033a) (w 0x11e413585e10ba6 0xdd45b382a30a82 0x1cc452f86f708fa 0x23a40ee86690e3e)))))) (q (q (q (q (q (w 0x236c4be8afd1572 0x210c3f488991166 0x1f6c4188895111a 0x2ae423e82f48a2b) (w 0x12c0b480d50a2a 0xb442eb41699afa 0x5a602580d502d2 0x12c23c82d101a9)) (q (w 0x13cc24f8ac285a3 0xf4421386831a52 0x10dc2218607011e 0x35bc55c88d3085e) (w 0xb4423e804b02d2 0x5a6473836a8097 0x12c01689e31815 0x6dc324404b81aa))) (q (q (w 0xbd6135864485a3 0x127e0178027122d 0xbc013802d0ea9 0x1f2c25d87bc8a2b) (w 0x2f922a0c7c118c6 0x32743de45d78742 0x4cc3e087cb13b6 0x1d5649c84a68d07)) (q (w 0x2bf437b868310ba 0x1a427983a70742 0x35ac0cd81a5035a 0x48c53b8035009a) (w 0x7cc6c481391a56 0x35402584c51262 0x14457c46839afa 0x24c40f98c8c8fb7)))) (q (q (q (w 0x35402584c50d06 0x4cc3e346839afa 0x1a400c8cee8feb 0xd402689fb184a) (w 0x35f442ec1f314ee 0x24c469580d50246 0x1a0c3fa8139098a 0x1a0c09c80eb0096)) (q (w 0xf04692404b8096 0x7a61d081e88783 0xca40298a5b122d 0x23f61e7897e8d07) (w 0x24163e584c110c1 0x33ec3e084c3108d 0x100c20485c6928b 0x1f1c261884c8807))) (q (q (w 0x1f24261884e8813 0x26ee095877e9293 0x278e3e684c310a5 0x27be3b984c30efd) (w 0x27ee43684bd0f91 0x28e63e384bd10d5 0x1a0a4ffc9ff0e25 0xa42341c9bf093e)) (q (w 0x1a0c4c04af7835a 0x173c0ad8c908d07 0x11cc24c8ce50b6a 0x357c2798a67065a) (w 0x56e34183d1024a 0x56c12781db17fd 0xb5c52d802719ca 0xcb42398499057e))))) (q (q (q (q (w 0x299c53a8427113a 0x27840928d5f09e6 0x1f320adc68307a2 0x1fda58ac871097a) (w 0x1fde09283cd0846 0x251445b86310965 0x1e0c25e8772964f 0x163c6c188aa96eb)) (q (w 0xe7c2ed872713d2 0x2c9c295826d06ea 0x16ec2d8824f0b7a 0x25144fd81250fee) (w 0x29c5ba8a39162a 0x12ca3fbc15b12ce 0x2c9e4a288ab9ae2 0x2de6295826d0c09))) (q (q (w 0x56c3fb8b2709e5 0xdbc02984b28fef 0x28e41e682bf063e 0x259c3fb812514b2) (w 0x11242e74b2782b6 0x16ec2d88427042a 0x259c3fb8125164e 0xf3452a4b2782b6)) (q (w 0x2325bfc39112fe 0x22dc1b7856100a6 0x296459384f30656 0x259c3fb8a3916fe) (w 0x56c4a2812502b6 0x1f3c4fb87cc811b 0x13043e4415b8f92 0x13043e647f790be)))) (q (q (q (w 0x27f4513485f90c6 0x2334476871f081e 0x1f3c4ed85bf0806 0x2fc2201c4c10a56) (w 0x100c482440f81de 0x11e424c83d48807 0xca424f812508f6 0x23b64c0808d12ce)) (q (w 0x176416083b50ca5 0x27f445f86e3144e 0x13a43988737115a 0x2a0c23946538a56) (w 0x56c25e88729507 0x56e58a89fb13ee 0x1b8c68184e90edd 0x79c45689f50966))) (q (q (w 0x250c160871f03ba 0xc34136836b145e 0x10bc227815b16ea 0x2c542b4894513f6) (w 0x12f43e5415b824a 0x5740fd494390de 0x25dc0d58c0b12fe 0xb44d48177148a)) (q (w 0x11e41e580ef004e 0x23b40468125138e 0x194c0c041778652 0x223c4438ca903f7) (w 0xdaa4bbc8831116 0x49426d8a63125e 0x24be0bb832911da 0x24bc52c8977057d))))))) (q (q (q (q (q (q (w 0x5dc23e849b0932 0x5de476808d024a 0x49420f892314e9 0x24be26188549247) (w 0x27d456589db09d2 0x26a62b485890e0a 0x27de3e584c310a1 0x289a497c92f0f9d)) (q (w 0x1c1423989fd076a 0x16fc4d48589061a 0x24bc4fb85690a56 0x2ffc0ee8d269353) (w 0x19cc45682a70a26 0x1394395871f0246 0x26a413683750bb6 0x248c4f7852b0b7e))) (q (q (w 0x10244768125014e 0x23449784e913c6 0x248e0bb894913ee 0x16fc5138a231199) (w 0x16fc2e349a9885e 0x26a421582c10a56 0x23b44918a57076a 0x23449784e913c6)) (q (w 0x171e0bb894913ee 0x11f40fdc5bf03f5 0x278c4fb892f0b8e 0x23b404681771292) (w 0xcb427a8b2882ef 0xcb45538177011a 0x5de04684f502ee 0x56a2e3c44d179d)))) (q (q (q (w 0x234092844912fe 0x250c51c894511da 0x4ec61e415b82ee 0x14ac1368b790bb6) (w 0x741f980c89247 0x29c619827314aa 0x24fc62b49a996ea 0xb040b181dd13a6)) (q (w 0x22dc1b881db03ae 0x79c61e49ef80a6 0x14ac13689230bb6 0x162438488bf1352) (w 0xe7c1c8897f09c6 0x56c25989ef06ea 0x23b44a285c71472 0x27ec2958125011a))) (q (q (w 0x5dc4a18b150ad2 0x21cc25e87ce82b7 0x15940d884b28b8f 0x5dc4a2815b0656) (w 0x155a046c08d09ea 0x14ac4438ca90ad2 0x153c37a858882b7 0x155e5d484b282ef)) (q (w 0x1bd62b48a09144d 0x23609285ed0119 0x21ce19180ef08f1 0x26fa476c32917a1) (w 0x23b44b349238c5e 0x139c49149a99302 0x24141868569140e 0xafc16c8aab06d6))))) (q (q (q (q (w 0x26a423e849b0932 0x270c4b3812510be 0x4942f6808d1302 0x1a3669f868c9247) (w 0x26a64918bcb0119 0x1c0e1e8841d0e05 0x26fe40f84c30f71 0x27be27b862f1389)) (q (w 0x248c0468ac507a2 0x1c0c5624a099352 0x272c4e24703889a 0xcb423c8027005a) (w 0x282650489a9011a 0x1d024f7c9ef0119 0x2a9c27385a313fa 0x11b42df89ef0e83))) (q (q (w 0x2274212892f076a 0x126453a82bf05b6 0x1024504847d0936 0x26a4491808d024a) (w 0x4942f689a9128a 0x1d7426187509247 0xafc24c86929353 0xe8c4c08409128a)) (q (w 0x248c092839d0752 0x31b24f7c9ef0753 0x28ac2b084e70ace 0x11cc23c83b5005a) (w 0x25142df89ef065a 0x25144c08b87125e 0xc044e489c493df 0x126c24c82bf05b6)))) (q (q (q (w 0x2604204894513de 0x2716491808d024a 0x208641084c10f71 0x25fc53a83cb0cc9) (w 0x28f409289230722 0x155a4f7c08d0a16 0x164427b85578656 0x2344e283a905ba)) (q (w 0x29724f7c9c513de 0xdd448285690be6 0x27141cf875103ce 0x16fc1d4885f1246) (w 0x49404784c10f9e 0x1b2451287188be7 0x11e41da84e70b46 0x17cc3158903167a))) (q (q (w 0x1d443e781e70b7e 0xe7c1ba808f0982 0x49449189c50722 0x27bc1d4885f12ce) (w 0x19944bc8c108753 0x135c046850b147a 0x25e226bc923024a 0x49426b89671386)) (q (w 0xea61d489c51246 0x25fc53a83cd0cc9 0xe44046850b147a 0xea40928923138a) (w 0x25e41e789c6811b 0x2344b389c312fe 0x248c09289c50752 0xea63f98b4e811b)))))) (q (q (q (q (q (w 0x2343db84c31011 0x49420487028987 0x58c29144d79302 0x258c2f245f38a52) (w 0x16fc26b84e50246 0x15a4261812504c6 0x284a26bc9e313ee 0x15a426b89490a56)) (q (w 0x16fc2f689e313ee 0x130c0928263125e 0x1c7c1da8c3489af 0x10bc53a85dd14ce) (w 0xed4389462b824a 0x22c334842713fa 0x1394091867b0546 0x16fc09282070c56))) (q (q (w 0x2d944df462b84c6 0x260426b862b0e07 0x135e261892f0812 0x2972315c9f9148d) (w 0x98c38cc1e717ea 0x2a4c62789e31352 0x4944fb8ac50796 0xdd426184091302)) (q (w 0x27fc15047f389ae 0x79c3818263040e 0xed41e58c4f1352 0x4942f689e3158a) (w 0x130c49784091302 0x29d226bc7f309ae 0x98c20547038636 0x220c0ad888a8817)))) (q (q (q (w 0x1fce47684d682b7 0x2343db84c11015 0x248e26087ce9017 0x140c59e859102b5) (w 0x56e092842f14ea 0x5de2b484e902ed 0x221c441852b0de9 0x25fc445888f1952)) (q (w 0x25fa4b1c3b50796 0x240c59e83cb0a06 0x2a0a4d4c391073a 0x26a427b859112c6) (w 0xe441ce837502b6 0x56e09284d70fe6 0x248e64d85bf1245 0x241a1b3c367081d))) (q (q (w 0x4941ce89c3072e 0x56c3f984f706ce 0x2d3437a436789ae 0x100c295886502ee) (w 0x1fcc1ce885f06ea 0x241449184d7024a 0x102c3e7417782b6 0xd9c04788210982)) (q (w 0x56c40581770fee 0x79c5df871a82ef 0x98c3e787510b46 0xed4273808f0982) (w 0x248c0bb8903178a 0xe7442f880b073e 0x56c26b81250fe6 0x1d7c260875082b7))))) (q (q (q (q (w 0x1edc25e880c82ef 0x194c2f24367811a 0x2c542c8856913f6 0x16fc4a2896719c6) (w 0x13dc0ad89430b8e 0x102e18e8a748807 0x74a207c32b12f5 0x2b842ad44c183ba)) (q (w 0x102c46687211336 0x28e44b38125085e 0x16ac2ed440b928a 0x139409184d784c6) (w 0x27ec27a852b0816 0x4942f68b15081e 0x16fc1b3894512ce 0x102e0ad84030b8e))) (q (q (w 0x25144b382dd0aad 0x12f43a8455782b6 0x27a42c781e70ec2 0x14ac13185db0e4e) (w 0xe7c58a855713f6 0x100c2058375073a 0x171c4a281250b7e 0x2e1c0adc15b06ce)) (q (w 0x102e47689808807 0xdd41cf871902ed 0x17b442f82630816 0x100c4c0880b120a) (w 0x2543314177824a 0x240c47e840a812b 0x5dc20189811386 0x12ca0bbc15b024a)))) (q (q (q (w 0x259c4a2808d1282 0x16da201c177011b 0x98c12285db03fa 0x1c443848b17117e) (w 0x13cc2b4852b0b12 0xf34045866513f6 0x25fc5bf8b1514ea 0x100c1ba839d0722)) (q (w 0x28e44a281251286 0x56c0bb896706ce 0x100c1ce88aa82b7 0x4940bb894502b6) (w 0x5de13184c282b7 0x22fc12385f30bb5 0x22c39e8737162e 0xb6c4f1842b0302))) (q (q (w 0x56c23e81250bda 0x6062df89f70986 0x278c0c081fb1291 0x13dc4fb81770bda) (w 0xafc53a892f08fa 0x4940ad84990936 0x11b43a041778812 0x29d423e8425076a)) (q (w 0x4942df849b0812 0xcb4553418182b6 0x17b40c082db09ea 0x102449782bf02ee) (w 0x4940ad84990936 0x164420784f682ef 0xafc59e89768303 0x339c0c082d709ea)))))))) (q (q (q (q (q (q (q (w 0x126c23e85ed09b2 0x56c0bb81250932 0x91457585da82ef 0x1bb44568b170e3e) (w 0x98c29584e70a22 0x25242f68ac313c6 0xafc44e82c105b6 0x22c24c84c314ea)) (q (w 0x56c092849b14d2 0x6060bb83d113c2 0x278453a86db057d 0x126c0bb818107a2) (w 0x5de092815b0932 0x5dc09284db02b5 0x5dc131880a82ef 0x1c842b48b608303))) (q (q (w 0x14ac5e285db120a 0x260423e87f709ea 0x5dc42f815b1246 0x15a42948a1483f7) (w 0x2aac27b89050a3e 0x217c0c081fb05b2 0x25e423e892319c6 0x126c4e182bf1302)) (q (w 0x5dc092815b0932 0x2b0c2738a068303 0xb641b5830d08da 0xafc4c0897908fa) (w 0x60424c849b1386 0x5dc671885f0ad2 0x6020fdc15b024a 0x7ec1b3c1770d06)))) (q (q (q (w 0xd9a0fdc177120a 0x338c0fd83271676 0x4944c0815b0936 0x136c04681770302) (w 0x2a9a046c15b024a 0x49649c8ac30b26 0x20ba0adc3cf1589 0x5de3ac881f0c7e)) (q (w 0x6064168a51105d 0x222a0fdc1ad17a5 0xbdc21243678bda 0x10260d982908807) (w 0x2340ee81d701a9 0x103e6a7886e8817 0x2344cd89b508ce 0x12ce0468ba08937))) (q (q (w 0x12f609781270e9d 0x130e40980910f11 0x119a167c2cf0f81 0x1dca2abc08d01c6) (w 0x16ae04687c318f2 0x21ea2dbcd871091 0x2d4424d45c78266 0x4cc3e0449b8116)) (q (w 0x194e2e387ca8be7 0x198e3e081270f45 0x1d0a341c12b0ee1 0x23455c46db811a) (w 0x21c437287cc8ddb 0x2345b58cd48dcb 0xd2449c84ac8deb 0x322a384c65d09e2))))) (q (q (q (q (w 0xae425347118a06 0xed455e4719856e 0x182c4cd8ba68e43 0x1c9e0468afd1572) (w 0x1cde25a856b0dd5 0x1d523a0c5f310cd 0x1d5632e84f10692 0x2341c086550dcd)) (q (w 0x29c5a88abe8cab 0x1f2c2d584b30626 0x1bd22d5c7c30f7a 0x16ae2d587f381c6) (w 0x3942e487370bd1 0x1bd4258899b12ba 0x168457e88d3059e 0x1f0c04687cb0f8a))) (q (q (w 0x16ac2db84010e6f 0x16ae23e87f308fa 0x155e07187250aad 0x6ec28885d30541) (w 0x12d446a8701059a 0x297c07285c90bd2 0x2afc339899b12ba 0x234c4be86f50962)) (q (w 0x1ef43e485eb15fa 0x1f0c3e287bb0f66 0x139c0cd808d0aae 0xd2419f855b0ac2) (w 0xed41f784a70662 0x16ac2a287550162 0x17b438c858108fa 0xb362f9872681cb)))) (q (q (q (w 0x11f407288670f82 0x139c6ae40e58bda 0x1f3436d87ca8aaf 0x1c0607285ab88fa) (w 0x1aea392c9e111bd 0x1fcc38046bb811a 0xb94584470188fa 0x103a405caad0fef)) (q (w 0x11f4380840f9606 0x1bd2380c08d01ca 0x202c3cf40dd81ba 0x2bf406e86731336) (w 0x20cc425847d0bd6 0x214c046884d0fb2 0x1bd407187cc9017 0x1bd2410c0e508fa))) (q (q (w 0x189242fc47d19f2 0x20f43f18aad05ca 0x13bc37148659106 0x2c242ff82c50dc2) (w 0x219429588a51146 0x15c427f847d173e 0x159c2e585c90cba 0x168423e85e90bce)) (q (w 0x266c2f586730a8a 0x2344be8a5f15fa 0x208407287011016 0x12d4368480b90be) (w 0x1ef43e187bb0f66 0x38c3e68b9f01c6 0x19cc37a85e90bce 0x257457e899b0bd6)))))) (q (q (q (q (q (w 0x11f4405808d11a6 0x594123480b81ca 0xb145c5482184ca 0x19740a9886d0cfa) (w 0xdf42b385710b96 0x2c242f485e70566 0x19cc4cd869b173e 0x11f42f58afd11a6)) (q (w 0x1f7443488370a8a 0x1c04438808d108e 0x1ef2072c80b01ca 0x31243e642b38fe6) (w 0x19760468b0e858b 0x39233ec1270d05 0x38c39b468389b2 0xacc42346f58dea))) (q (q (w 0x219c2f98ab88567 0x10bc20082b30dea 0x6c406a42b3811a 0xcfc1a485610deb) (w 0x129c23e82b3011a 0x39634180e507ea 0xace423837f10e1 0x2b2a341c6e5112d)) (q (w 0x4bc3ae46e58626 0x49c3e147018f7a 0x17e239bc1390f4a 0x33e413e47f384d2) (w 0x278439088869017 0x29e41534721909a 0x219604680d490bf 0x1b92451c5ed0951)))) (q (q (q (w 0x27d456188ab89ce 0x1aec39883b5115b 0x207c416882f0302 0x23453c8b248303) (w 0x1dcc09a879291bf 0x2af43d641358cfa 0x26d423380d90f3e 0x19f604682cf15fa)) (q (w 0x23b646088590539 0x86406d89ad02e6 0x228c0c08c4711be 0x23f6254847d01ca) (w 0x35bc571854918f9 0x23f427988df0432 0x11f407288a30302 0x13742544549826a))) (q (q (w 0x2345818d3691fb 0x2bf424d83109207 0x1d0c3d6449b811a 0x12cc24d8b3701b2) (w 0x241623e849b811a 0x964215851d0d0d 0x113c4828219014e 0xed433e49058952)) (q (w 0x113c62389050162 0x228c07281810a92 0x1f320c0c47d0952 0x23409387cb0e86) (w 0x1bdc2de85e28a93 0xc4c57e8d4d157a 0x15243cf87ad0f5e 0x11f40c08549811a))))) (q (q (q (q (w 0x281452841819146 0x207c416882f0dca 0x343c2a4849a8bc7 0x24e422484e70bc6) (w 0x228c0c083ef07f2 0x60625480e508fa 0x7743ac8d1f0239 0x17ac45980f70c4e)) (q (w 0x1e6c40f87b901b2 0x49c3dc40f7811a 0xd0c1a580f70937 0x3de072879b095a) (w 0x3da1a5c3ef1685 0x604384834b11fa 0x36a07bcc470952 0xcfc07b80db935e))) (q (q (w 0x1c241a584ad0692 0x3de62384a90302 0x103a0c0c1dd1255 0x23407b847d1146) (w 0xd2419f80da8a93 0x1524384834b095a 0x311c07280f71046 0x2d4c3de40db8952)) (q (w 0x11407340f78f3e 0x25a41b084650976 0xe0426986cf1366 0x12ea022c08d0626) (w 0x1b0c1bb86eb01c2 0x2c3c55e843d0882 0x39e04688eb18ee 0x168423e84010f72)))) (q (q (q (w 0x20b42f68825104e 0x12a609987b88697 0x17b440f88250696 0x22c214434b81ca) (w 0x264452083b512c2 0x1d8c1898047157a 0x234424887b0f86 0x12b639387bc8853)) (q (w 0x1eec3d980450ea1 0x1d9407340458f96 0x12b402282770ed6 0x172c48084ba808b) (w 0x77c0f189b5013a 0x2bf4520842f11ea 0x203c4ce8429153e 0x212443d87c30ec6))) (q (q (w 0x11443a88390fbe 0x168423e808d0802 0x39406d85ed01e6 0x29c1ac8ca2808b) (w 0x8640b982590ff2 0x2c92022c34b008a 0x1c1a073c08d133a 0x1f141678541087a)) (q (w 0xddc1bd89b50e4e 0x16844758b0f15fa 0x9de046847d01ce 0x33fa1acc16f18e1) (w 0x11f41ac8cf30e4e 0x7cc4b582950526 0xd2c2f680450853 0x1fd467f404581b6))))))) (q (q (w 0xa4c14a835902c2 0x11449881f312d6 0x11606d85ed0696 0x219c23e86610ec1) (w 0x17cc214808d108e 0x17b4022882310ce 0x11643280db01ca 0x20b21a5c43d0dd5)) (q (w 0xd6623e881f157a 0x21ea214c4ad1091 0x100413b44ad957a 0x9de23e85ed0852) (w 0xd6413b80e90511 0x39456183b501b6 0x9de02284f31272 0x144c4a91049))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1805979736741134342),(9,487301631484064890391735115939970007236679),(34,601711705507443274529409523918),(37,126456118911070),(55,247617326743437667335059791901),(61,34456821090472030252523526),(68,65289927187904618030137497),(70,95),(71,1753174),(74,963870386016411671),(82,118477903405421912725274630),(88,8486475169637500305608),(102,534855084556336815274632355976),(106,1425502),(109,8966113035201688486044),(110,1094425293093298205),(114,8966113035201688485947),(115,123157516910624),(123,12766074726298262585422),(124,117570471193471488694116358),(133,133606435250206),(137,11745468561),(139,129204428857486),(146,73451099037215374874222792),(154,10470228001),(156,10469777441),(169,14905419600110310195234),(173,133605428519125),(180,8892357580805170086086),(181,1324114368224616454),(186,1040455772025569454),(187,111230030769545052141977658),(192,127005875363889),(207,3689610052110553276456),(208,163834346438699),(213,1013423729169260689),(222,1026919682966642856),(224,1067478468093370536),(228,16108069005),(234,792729752825872427),(244,132505849684113),(250,72845455256526777952116878),(252,594274089419844137426158207116),(253,1035930730847658126),(256,113811266068650),(262,11289668611578937106450),(263,11289920813158069854226),(264,26296202859679909463449626),(270,1089973926376063130),(278,8966144560948835467414),(279,1103507265045233832),(282,133605830893746),(285,73751338014049648795418772),(288,25502310508),(293,102266997989527),(296,828762947891413043),(307,1040432130981044275),(311,111829881547431942942285874),(315,40380189012104039272865790976959668256),(320,423370803921633306),(323,423388948615282714),(324,123157785034785),(326,1094478076094898330),(332,96768767614991),(333,4243233078744483151910),(345,8855419053355559501905),(346,14794739153262386675778),(354,131957099700254),(358,981838051255468063),(359,8634058124470709272606),(360,2312442299146564760276648040136722),(361,6937391252185562137352696987500616),(362,7674566195825435836552),(378,277328794048578585831271579664),(385,53198934889711963091353740),(386,1094502817254269082),(387,55616786528941771532173456),(389,8560262142083443261511),(392,423355959239458838),(394,120960976576539),(395,32040223946947669793529928),(396,1486246157188956235),(410,279807395686149647726075510818),(412,1657386792460812336),(421,2312442312143882537840047045541906),(422,12322888959833724805134),(426,114363102445583),(428,70730314836180170269409338),(435,15369773168),(436,103915862720668),(453,103915862761628),(454,2028478670243140771177216585777168),(460,132505581248713),(461,1896072624640639014),(468,8929264587446643253417),(470,1085492868750647441),(473,103366643802266),(480,2332724718724998253256492586385414),(482,15772434607),(483,12470512451469814947858),(484,12470512453668838203410),(502,8929260079450915717270),(504,129208053096635),(507,1094503917571219669),(510,6863017556719449718934),(511,73752592532275843088703636),(513,972895731106586825),(516,129205167079578),(517,11409670193),(519,8855491117546465886298),(520,1612380482732572742),(553,232749654376493142173167067150),(556,277331515939561726010775109666),(560,13577312604388730839117),(568,4280068013498871275549),(578,32342344752912628957028366),(584,16616688732437931716369072554770653190),(589,102258473967645),(591,126458200187035),(592,1026942225773822109),(597,113812742299790),(598,70730425021196976469459023),(600,7785422939),(601,12214075422),(602,1585320401323024457),(603,29319845686869884500394006),(604,827014676888993628745944915982),(605,12765628834750780792858),(606,85771570913311),(607,3813882065134531181969828853543102339344777250),(608,96218677297201),(609,1031424380426772503),(611,21475631129),(612,15052993577442286829634),(619,63778654183456),(629,194620672491619),(630,194621209362531),(631,194621209395299),(633,15705358563),(634,16242229475),(635,16242262243),(650,132506923163803),(651,1085468127255675049),(652,508965588342390826),(662,8412701699742960402574),(663,1094498968359354550),(665,8523422700980246069390),(668,113652309221987349571502152),(671,1080992019110232231),(673,131957033337000),(675,1080993118353318063),(683,133605495554147),(697,13429734148749316948012),(699,1085496717980573866),(700,8855504637145870639246),(701,131957302050988),(702,130307833176236),(703,131957301805228),(707,4169401061505166147616),(712,8929305122594753274063),(713,1026942225236975816),(714,132503433502889),(715,4243188037800273051680),(725,131957100617758),(726,27506272499040244306853919),(731,123159127375905),(737,67133518563449852033142546417290903586),(738,208914994782253),(739,1053965465220816927),(742,8892398125847945208020),(743,16443408564),(744,940940819313984747505468538960),(747,132506923425937),(757,3539038),(760,1751936541212688390),(762,1769950939722170374),(763,62871558931738411075223692),(764,14315123789751604543522),(765,1823994135250616326),(766,1842008533760098310),(767,15089887040847405711394),(768,1094498968963571890),(769,3449143),(770,4169432579003828797472),(771,3514655),(772,3547451),(773,6510018591),(774,131948912320545),(775,3481873),(777,1094492919233421465),(779,3514649),(780,3547417),(781,85771571437601),(782,14351864157160289329175),(783,3383583),(786,279807395206457740615961870370),(787,3547423),(788,21476286520),(789,1670898687632924698),(790,14499591248083033849922),(791,1080990919330029743),(792,113811198918822),(793,3186983),(795,12322848430735546228806),(797,35062686128492424460894240),(798,3186987),(799,1657386792259280913),(801,1085494518957334697),(802,277328793864097631546246447120),(803,6863017558368784269427),(804,282280554095039643588122443794),(807,1612413472376422503),(808,100949254004974105169363023),(809,128657893703713),(810,29319845682366284873023505),(812,51681006338074),(813,526977238139502632),(814,53332488618016),(815,1094498968896454834),(817,119857237147681),(818,1040450275608510671),(819,126039482614137331198418970),(825,3547457),(826,3187015),(827,163425616602537183590800834566),(828,3252579),(829,4243016880121228558358),(831,14942313105852063088706),(832,15052993570294320398402),(833,856727051368718100774339076155),(834,118761684787223),(835,1094498966547349654),(836,3318109),(837,8966135553749580988598),(838,1080990919330308294),(839,16443482301),(841,120960977658069),(844,133603280773303),(845,3514703),(848,247615514129579597174357114886),(850,3187027),(852,10551929453568162258970),(854,100067437764751),(855,1630397080600928354),(856,1657386792460812368),(857,8966176092743230144678),(861,4169446096402129764431),(862,2842911),(865,3514715),(867,2028478672963555933725056765018140),(868,133056746512539),(870,3579064710499651502097),(872,35365249678820507950317602),(874,1612380482799722594),(875,396364600662482975),(877,7584178268),(878,13577330621536019390544),(881,1612350795918622790),(882,13355951674954057736271),(883,10551893412126692425745),(884,14942313108601580388418),(886,53332488683552),(888,1630361895557636173),(890,15771983966),(891,3416427),(892,3481963),(894,129206173704365),(896,113259361976353),(897,68917073739274662092333259),(901,34155844176316963435855906),(902,4929207435027467398317500863725768),(903,1058460275534569670),(904,1925349),(905,203417369329714),(906,1008927826727501980),(907,3449203),(908,123160135155913),(910,1089992070801309908),(912,8966171588043553341531),(913,1067478470241165512),(914,73450766910246507417059532),(915,53332488224799),(918,259998541189180248672323338274),(919,114363102478407),(921,6368958896100904042723409526079528),(922,8486466158589753508040),(923,15033663521),(924,1324114368224616471),(925,73451099037217024275710150),(927,1040432130981740587),(928,123159932780577),(930,10551974489564368805902),(931,10551947470165694996502),(932,1103513866007642316),(933,436900846807482397),(938,8966176092743901356250),(960,3579091738697572548634),(986,203417369329699),(1000,129758144315567),(1005,1085481321395208337),(1014,12618090910408166268950),(1016,1013428126947156118),(1017,14315123792500383612962),(1018,15368724513),(1019,940931151338558258628199464994),(1020,1094477526137757862),(1021,111834567619477442948628530),(1022,8929264583050610270409),(1023,1020159310606137088054317826082),(1029,1414216051008692274),(1040,1396172513025007638),(1068,103916131229862),(1070,4888625281333112410565649596883089),(1071,1441251946517626912),(1074,174),(1081,120960977576123),(1102,1094495120471548102),(1103,1058448728716075162),(1104,12322934001327489499206),(1106,196819561537571),(1107,125359158403281),(1108,113813011112078),(1109,13356465088610716835919),(1110,1022611922515631001093226061903),(1111,2629919),(1112,1035951067181686880),(1113,6308626464),(1114,1558298803491651610),(1115,13960339627),(1116,1094503917571096746),(1117,133051376902172),(1118,28411823012470417455759374),(1119,3449209),(1120,102816284008621),(1121,29058596896),(1122,8264979067335235330075),(1123,1094503917638443206),(1124,1026940026482163865),(1125,1585320401054597151),(1126,1693417239149863000),(1127,8486484160886587252763),(1128,2892063),(1129,3506270),(1130,2028466290842674116885172300431366),(1131,100066027577372),(1132,423355959239426062),(1133,3383390),(1134,57180913598520),(1135,12215058464),(1136,508965588745044048),(1137,1040428282691272873),(1138,508965588073840688),(1139,1085492868750647503),(1140,436900846807679008),(1141,53332421574688),(1142,57128644883331395966255260),(1143,6973711533059362496566),(1144,1080943081916342302),(1145,594245071879327059109264850984),(1146,63777983365176),(1147,34156176267245487659581474),(1148,3481959),(1149,123159664853081),(1151,522479686094930008),(1153,1080992567254548558),(1155,8855477612254001168582),(1156,1094495670428688586),(1157,1089973926376104090),(1158,8412692695292820635790),(1159,1040432681274695830),(1160,1040449725382910150),(1161,1026937277300465809),(1162,128649974784033),(1163,1035945575932575886),(1164,129758144512043),(1165,1058448728514674830),(1166,1094477526137757846),(1167,1094478076094898346),(1168,113813010628679),(1170,129204092354590),(1171,101167352135703),(1172,10551947470165694996494),(1173,127005875372207),(1174,1040440377856114857),(1176,15033565217),(1177,13577312593941759467568),(1178,1013423728900579470),(1179,170427993702438),(1180,133605831188693),(1181,25502253109),(1182,118211527385238),(1183,3023207),(1184,968388282986971311),(1187,129758144102575),(1189,133605831123122),(1190,819748601811025974),(1191,2629947),(1192,3578934093467349237791),(1193,1026944424662892697),(1194,1044962122311065775),(1195,3468204076233776087054),(1196,4280081525947692154912),(1197,24898330716),(1198,3514721),(1199,2892097),(1200,3481935),(1202,172634801659954),(1204,3383643),(1205,103366643802269),(1206,1540282755446235158),(1207,3416379),(1208,2580767),(1209,86322065391674),(1210,12618090910408166268998),(1213,1040449725382910154),(1214,3440734),(1215,1026944424327389391),(1217,51680335159311),(1218,2629943),(1219,63777580449824),(1220,94909679945352030904270907),(1221,3449175),(1222,3383639),(1223,2547999),(1224,3473502),(1225,113811198918825),(1226,117269494108169190139822114),(1227,1040432131183337622),(1228,1008923976489705526),(1229,3416445),(1230,123157516910649),(1231,963869287847886934),(1232,14315123807345938333762),(1233,131957301944492),(1234,133606032556210),(1235,16309330098),(1237,103366643826843),(1238,12617998514),(1239,1062978718233223343),(1240,1094504467595583658),(1241,3383631),(1242,3416411),(1243,4219253764885110406635521900691482),(1244,1094503917571162290),(1245,927825091356794911),(1246,14832607381),(1248,13960339654),(1251,120960977617103),(1252,1044962120432017583),(1253,1040432130981970062),(1254,1040443126635159694),(1255,7896143326083057901743),(1256,8486484121853924925523),(1257,1612350795918393382),(1258,1040450824424702118),(1259,1040455773166624934),(1260,1053905541636317214),(1261,1089999759597133854),(1262,8634085096041432768608),(1263,8523413693780991590574),(1266,113812004274351),(1267,1035930179346415643),(1268,3481969),(1269,72544072590563283458965672),(1270,63227824635936),(1272,131957301846188),(1273,1080987070167130256),(1274,3383659),(1278,3383667),(1280,12416630957),(1281,63777848885280),(1285,3039543),(1286,188573224206392),(1287,130307833028780),(1288,102816753819802),(1291,265743167696142362),(1292,247613398103517356855681761286),(1293,247607957051759260403119570950),(1294,1693416687716180024),(1295,1693417238075727897),(1296,3416435),(1300,111829918476942290041921591),(1301,15772434587),(1302,15772434575),(1304,129204025663563),(1305,544757696257672149703024877708),(1306,13651108582383788974135),(1307,1878064824006098994),(1309,11437499272096421175334),(1310,125908511481958),(1311,8412692696942356586638),(1313,103915594293390),(1314,96218677321870),(1315,1414193508872806426),(1316,51681006338090),(1317,1026924631440031901),(1318,788225053955334286),(1319,123615100291544634567647238),(1320,208914793455708),(1321,824256049930616982),(1323,1035946125889749142),(1324,1013428127551529110),(1325,1094495120404332698),(1326,1657386792460615728),(1327,3449191),(1328,1040449725315760270),(1329,13960339611),(1330,8412728729038447386839),(1331,1058469622188753101),(1332,8412710711340798935190),(1333,8412710711340798976150),(1334,1765467132310904838),(1335,118211594494102),(1336,120410617782426),(1337,1080963428250878096),(1338,1026944424662982860),(1339,132502896590993),(1340,12215058489),(1341,1711543786435682336),(1342,1026944424931451080),(1343,8892357563210970554536),(1344,1693417237404647449),(1346,1914089222441615402),(1347,1085491219147604166),(1348,126456253759655),(1349,1035928531555958934),(1350,129207784661167),(1351,247607957310063223078939590662),(1352,824254950418817166),(1354,1094477526070509718),(1355,3652689537967054798854),(1356,1094477526070542490),(1357,1094495670428688589),(1358,12765628834200219279389),(1359,51680737886240),(1360,119311374598343),(1361,122407096840658888262115334),(1362,1094495120471548054),(1363,1080993118353596618),(1364,252563344724350999822212415494),(1366,1026944424931295389),(1367,1080957378722119729),(1368,10551929440923711389721),(1369,1094498968359362743),(1370,113647882534899287434543160),(1371,63228227551288),(1373,1526756559844163590),(1374,481935743771099215),(1375,53332421525578),(1376,32040223802813787805122594),(1377,133605831114962),(1378,14765744338),(1379,102816485294234),(1380,129207382007965),(1381,1630365194696540234),(1382,62871485144761566481203340),(1383,1585320400450560032),(1384,819754099772031030),(1385,86441664356061815668711446),(1386,1044962121573064870),(1387,1040449725517127830),(1388,1012721393541574235948188950542),(1389,120960976511003),(1390,101167351095319),(1391,240188780772735502077399400479),(1393,1099011914909311159),(1394,203417369460818),(1395,27649245216),(1396,134156727762995),(1398,100065222270992),(1399,7453250304037310570638),(1400,1094503914618151066),(1401,8966176092744169717970),(1402,14942313113000029519938),(1403,102816284008602),(1404,1085463728873414798),(1405,3468397745861227175958),(1406,3407966),(1407,436900846807285789),(1408,208922980810851),(1410,63778922938460),(1411,3514711),(1412,940931148091872750460773875746),(1413,51681006272538),(1414,981863890114289680),(1416,1058449279075868826),(1417,7785513054),(1419,3547447),(1420,423369154989801494),(1421,8302025743848535433361),(1422,1094495120404332701),(1423,8560329705972183711912),(1424,1657386792259280973),(1425,1666456668710273139),(1428,1058470172011749578),(1429,14021182882811786764336),(1430,8560329705974331457736),(1431,8486466158589753516232),(1432,8966135536155247419546),(1433,120410617757883),(1434,13208332681418425622535),(1436,1089973376687325334),(1437,8966198612941531087050),(1439,11437373169657520209951),(1440,8412701705241055846598),(1442,2271889873848535090615370251567138),(1443,15839617250),(1444,1085496717980852429),(1445,120960977617099),(1450,1053962165746786371),(1451,1666456664415027250),(1452,1094504467595583690),(1453,1040450275608436886),(1454,2744641),(1455,113647882516860699668856888),(1457,13873608931871713525801),(1459,21475270688),(1460,8929206035155875692742),(1462,25502310492),(1463,7718289500),(1464,1085494518957662409),(1465,25233760344),(1467,8966203116541158547657),(1469,916177787583101432530488442964),(1470,972895730301067417),(1472,1094503917571162286),(1473,1085496717980950733),(1474,120960977551517),(1476,127008761258150),(1478,16443408573),(1479,118211594469399),(1480,1035927981665935533),(1481,8633724794875492786192),(1482,226503153811488),(1483,8929282601297611768013),(1484,522480785271013458),(1485,968375087236587571),(1486,65288746528717261354746001),(1487,21475762217),(1489,136128068501605072126751667825461470355474),(1492,113813011087535),(1493,119861331804371),(1494,4243215057748501389391),(1495,8855495625550381531290),(1496,8006855317920656318642),(1497,129206509232294),(1498,206715904393272),(1499,13577312603838975057999),(1500,1914154643182379078),(1501,114856586588197843511246864),(1502,9003105606939157643476),(1504,114363101438023),(1505,132505044115611),(1507,1044962122311327951),(1508,8486479672687237652682),(1509,127008023118031),(1510,8412701696994047139994),(1513,1035927981598785678),(1514,118210788769875),(1515,15089945614031377539106),(1516,10551929453568162258958),(1517,8043744286519219970071),(1518,1085463728604979342),(1519,1044962122311000233),(1520,8855495615104014434446),(1521,1026942225639629000),(1522,129206576603281),(1523,16617195854582279560451134474103775238),(1524,128108541165735),(1525,118210788769881),(1526,6863008500583537827867),(1527,96218677100583),(1529,133055739773139),(1530,24763629616),(1531,126458401571015),(1532,66498483964537087903039633),(1533,1035941169831927838),(1534,129207784546474),(1536,12322906976431257542726),(1537,584374197137547170308611612812),(1538,12617969311018801094687),(1539,1346612574749343750),(1540,1089970077414260850),(1541,96768768688283),(1542,846779546095444138),(1543,66498779112442267255906444),(1545,98967590600734),(1546,8486322025807343861928),(1547,1040455773099507878),(1548,1094503917571063974),(1549,1094503917638443174),(1550,8375664084311025746090),(1551,101716571013289),(1552,121510666354899),(1553,842269349196808334),(1554,66196547657538609962229900),(1555,702645111263797276),(1556,981868288160776281),(1557,282281160255261575416230772770),(1558,1099011915513651410),(1559,6774904225824438227951665614864398),(1560,833262699832221838),(1561,534850550051491076043279876240),(1563,119857237205085),(1564,133054732345422),(1565,1089999760536772717),(1566,133050571595792),(1567,7600878270131204579382),(1568,8486321992267675230262),(1569,1094495120404119727),(1570,2028466291749516073564784185065478),(1571,121510666248348),(1573,972895731106365592),(1574,102816149790865),(1575,1026944424327389329),(1576,132503232192542),(1577,1085496717980590253),(1578,12987016787981905813536),(1579,1657386792527913008),(1580,96768768688143),(1581,7674566196924947480712),(1582,8486484108109022879815),(1583,990912328639144093),(1584,599232500292505206097327014088),(1585,119853277749278),(1586,1094503917571219657),(1587,8523233530552564129959),(1588,83569393999902),(1589,1080981022584717456),(1591,11437373169657520111647),(1592,11812593830),(1593,129208119345182),(1594,65288783476248604570755208),(1596,53332622934041),(1597,23576488605835282576695302),(1598,133605830852786),(1599,8670983144970063831185),(1600,120406858768467),(1601,73450914556265487358607560),(1602,13208386729564038815782),(1603,128106460790951),(1604,224308023345251),(1606,11812593819),(1607,1080990919329906854),(1609,1080993118353195178),(1610,1089997561312190569),(1611,1053968764226060393),(1612,1058472370632253582),(1614,13355924648408021327914),(1615,1058442681200779430),(1616,968375087236792473),(1617,1094498966815842487),(1618,13651113095330339184727),(1619,8412728729038313152669),(1620,16242221173),(1621,1089970077414260853),(1622,124806650757288),(1623,8412557571359201657000),(1624,8929151952371149840465),(1625,133057014046832),(1626,111613048217770),(1627,1693417239149862968),(1628,1099011914909573335),(1629,990912328102273181),(1630,936862534497353898),(1631,1098993769745629214),(1632,129207314825403),(1633,8855495622802609111210),(1634,517965638153986074),(1635,968374535332282392),(1637,16174022686),(1638,1878064824006230066),(1640,1693410641006223415),(1641,1040432681274720431),(1642,8965919312239735300122),(1643,6937153602757642903437406078885910),(1644,133606165790750),(1645,127001244287006),(1646,62476068841212464937440357968072998946),(1647,13208332681419566997542),(1648,11437499272096421175318),(1650,133605361377451),(1652,8154447287659701821638),(1653,927840490828922958),(1654,981870484633411611),(1656,100949475365900790123339790),(1657,851283145185796126),(1658,96768767647783),(1659,963870386016215063),(1660,85768014356507),(1662,6862891406993494630427),(1664,1035926881885814886),(1665,896331460222980056011221336171),(1666,1094495120404390089),(1667,1080992567254687822),(1668,11585897409256630927404),(1669,113261912113209),(1670,1540348726613663766),(1671,1099011913835569335),(1672,4169446097500835807249),(1673,8744693534779314937998),(1674,238047958810662),(1675,819754099772031033),(1676,65289853400915678606860424),(1681,7969817691493806317718),(1685,10201341985),(1686,1080962878159519856),(1687,8855473044873370263623),(1688,981883686357368922),(1689,810742502202146832),(1692,4169401061505166336032),(1693,8154384211972057055372),(1697,1040450275608486038),(1698,508963389050650680),(1699,119310837670039),(1700,1657386792460804144),(1701,708167594684214036332414230550),(1704,8855477611151603654824),(1705,1008923976758140986),(1706,15053070140284078719042),(1707,7707602885632002750736850020007970),(1708,1414162721943052317),(1709,8671005662968670707854),(1712,1080987070233444441),(1713,119857236893723),(1714,111612242813070),(1715,936862533759131790),(1716,100617126535337),(1717,129204428857489),(1720,131957167612079),(1721,175929712910368),(1722,1058472370632253585),(1723,1026941125121343645),(1724,7674638256169058181262),(1726,1966177),(1727,102814739316764),(1729,11745411121),(1730,96218677207089),(1732,126450683093025)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2451884 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16dc1678abd0b8d 0xed423e85ed04ee 0x11427989391586 0xb34433404590ca) (w 0x11423e87c10bda 0x12946538724808b 0x17445db42778946 0x27d44ae87050e62)) (q (w 0x2341bf85690df6 0xb342ab86e4859b 0x1aec1da8277104a 0x20a440f882d105e) (w 0x1c2c44b427788fa 0x2af441f87e5110a 0x140c55682e51206 0xb3604683b508fa))) (q (q (w 0x25aa214c47d1205 0x2ab45c4816f1496 0x221c35d888a8953 0xed416684290952) (w 0x128c23e84d90e4a 0x17bc04680d5094a 0x39406d804504ee 0x23423e840e84ef)) (q (w 0x9de0228277059b 0x2b0c1da896b06b1 0x36c13b84f31272 0x1b4444b440f81ca) (w 0x5f42f485e70fca 0x5844cd8abd05ca 0x2bf44818b55155a 0x11f414982950e42)))) (q (q (q (w 0x13cc49c8ac3076a 0x103c06a417d811a 0x2b0c1da835902fa 0x11413b84f31272) (w 0x5f604680db01ca 0x240c25681330e4d 0x2b0c1da847d059e 0x13cc49c817d008a)) (q (w 0x11602282cd04ee 0x86434c80fb15ed 0x98c30587b882fb 0x9de0728825100a) (w 0x9dc025c08d0095 0x1142f68755104a 0x1345f7427781ca 0x1c1452f81770a26))) (q (q (w 0x20ac29588db12fa 0x6c41e284e709e2 0x39413b882f008a 0x39604680d5011a) (w 0x16bc625801b01a1 0xa446568c1d02fa 0xa4c0808295175e 0xafc26e896b01f6)) (q (w 0x12942f6871114ea 0x1140d780db0946 0xd2419f89ae8037 0xfbc1fa80b081b7) (w 0x1d5406d84a701f7 0x394022801b0e32 0x343a00dc08d01aa 0x1bd2022c3ef07f2))))) (q (q (q (q (w 0x3962b080d5811a 0x4063c981370ea1 0x1eda09bc6790dfd 0xa1a0bbc80f0266) (w 0x12f4080417d811a 0x6c07d8c608203 0x2ab465387fc84ef 0x96c0fe8a16850f)) (q (w 0xb360b9890f04b2 0x47a08dc08d0235 0x23420a411f811a 0xd6604684d4859f) (w 0x4721fac08d09a1 0x234090411d811a 0x103e04684688243 0x119220ac08d08cd))) (q (q (w 0x2342694429811a 0x119e04684ce88cb 0x106a20cc08d0831 0x23420b441b811a) (w 0x11a6046846a882f 0xd8a1b0c08d06c1 0x2341af4363811a 0xd96046836486bf)) (q (w 0x2362235c08d12ad 0x23445e44a9811a 0x133e04688b2895b 0x2b4a268c08d156d) (w 0x23458c44d3811a 0x137604688da89ab 0x23d2238c08d08e1 0x2345894541811a)))) (q (q (q (w 0x155e04685ea8a93 0x2bf22e3c08d12f9 0x23446945d1811a 0x17ae04689908bc7) (w 0xc42140c08d0501 0x23431b4311811a 0x18de0468c788be7 0x23a2169c08d05a5)) (q (w 0x2345244661811a 0x19f604688e08cf3 0x2e6214dc08d0535 0x23431d46eb811a) (w 0x1bd604688fe8c77 0x2c1237dc08d185d 0x2345b746ff811a 0x196604686588e0f))) (q (q (w 0x2a7a384c08d19a9 0x234688470b811a 0x146604685188e23 0x199a38cc08d11c9) (w 0x23456f4667811a 0x1c96046874a8e43 0x1e023a1c08d1305 0x234585474b811a)) (q (w 0x1e06046896c8eab 0x3312229c08d08a5 0x2346a248a3811a 0x22f60468cd69167) (w 0x2372469c08d1a95 0x23457f48d9811a 0x23760468d0c91b7 0x25622cbc08d0b2d)))))) (q (q (q (q (q (w 0x23469c48e1811a 0x161e046858691cb 0x11a2046c08d15f5 0x1b0c2f148e981a6) (w 0x9de53e827691eb 0x106247ec1d710c9 0x2543db48ff960e 0xed420d409599ee)) (q (w 0x240e0ec88649203 0x3da482cbe903a5 0x3de4228847077a 0x12e618984b910c1) (w 0x248e08d874719f9 0x1592497c047023d 0x25ea4a1c1af196a 0x189c497431b8636))) (q (q (w 0x1a163428362928b 0x412468c8d108c9 0x12741434949806a 0x7744958864850f) (w 0x13da4acc2a512af 0x7ac0e98c17034e 0x259e487880292c7 0x25b61bb848108c9)) (q (w 0x28624bbc0d70239 0x28624bcc3df00fa 0x1f3a038c3e900e2 0x257423343e98266) (w 0x342233c4370bc6 0x178a4bec105114e 0x260e09089818c0e 0x155c26e86730ffd)))) (q (q (q (w 0x1dbc09787ce8fff 0x26a60278c5a9323 0x26fe55682e50ffd 0x223c3e781270f62) (w 0x21fc3f48843111a 0x226a4e1c47d07d2 0xfa443f89c30bda 0x271626e86689387)) (q (w 0xac03349e18542 0x4340e181f893c7 0x2fc060805f121e 0x49c3e7405f93c6) (w 0x13942f6805f0f62 0x98c40d825b0246 0x17e1f4887f1386 0x1b4418e837d10a9))) (q (q (w 0x1c142c7858b1876 0x1fa442186f509ba 0x254c21789e104d6 0x17b444d852b111e) (w 0x7e402f889483f3 0x13944a9834f13c2 0x21fc44789c30246 0x13944a9803907d2)) (q (w 0x21fc44781231386 0xe44a9405f87d2 0x278e1f4887f111e 0x98c44a89671035) (w 0x2fc06289e103f2 0x17c4f1834f00da 0x270c09184e512a6 0x17e1f4887f111e))))) (q (q (q (q (w 0x7e640d82630541 0x4124b3c99b0ba1 0x2f605e80bf05aa 0x6540c4852509e9) (w 0x3024036857b1926 0x2a8404180c1038e 0x13c01481050212 0x7e216ac1c9004e)) (q (w 0x155c115867304aa 0x3140608c09021a 0xb540338d13002e 0x1f3c09387b1017a) (w 0x1394227805f0392 0x21fc4e185ed0246 0x44c401405f87d2 0xd460740bd8afe))) (q (q (w 0x48c3e781270f62 0x159438c8898818b 0x31401786c9005a 0x313c1d28375017a) (w 0x270c2f6889b00be 0x17e1f4887f111e 0x15fc0e481c70219 0x3166468864817b)) (q (w 0x7e602f81c983ba 0x1b216acb1718dd 0x278e01f81050182 0x30c24f7c4e512a6) (w 0x3441188c0900ba 0x4140838061007a 0x27bc26f8c4f010a 0x7e43e781270f62)))) (q (q (q (w 0x223c02f81dd10ca 0x270c1f4887f0246 0x4ac3e7403d9322 0x291201ec03d0f22) (w 0x120c214405d835e 0x7e60b9852680bf 0x5f21f4c5bf1501 0xdd41af4527877a)) (q (w 0x223e1de84688f23 0x11a2315c62b1451 0x272c43246bd8d7a 0x27be0b988649323) (w 0x298c45b80530065 0x76c43249f78652 0x27ee029886493f3 0x9fa4ffc1f310c9))) (q (q (w 0x255443241b98372 0x1a764a2869c940b 0x24a2357c6f70d5d 0x2e524a2c0e30d7a) (w 0xef420a4a0789ba 0x28261de841a882b 0x234e46989231045 0x171a491c0411205)) (q (w 0xbdc28f4a138e2e 0x27a42f54a15965a 0x10ec0498416942f 0x281c4f489328127) (w 0x122c06e443b8bd6 0x24ce245866681bb 0x2ac2511c1a71499 0x104c1b24a258256))))))) (q (q (q (q (q (q (w 0xd82513c69b0242 0x28dc2e844b98972 0x121c5f38468945f 0xb2c16189b50912) (w 0xc4c2d685d1157a 0x140427d86ea8587 0x5340a88554946f 0x28dc15482c29473)) (q (w 0x1bdc51c83bd0b5a 0x106a161c3130ba2 0x16b6234812106ba 0x17aa461c8c30aad) (w 0x12945fc4a37950a 0x290624183f49473 0x1b2524c8af0235 0x17aa1d3c03f074e))) (q (q (w 0x15a42a44a4b8df2 0x29560c28b44949b 0xdc2540c69b0bc5 0xc4c51b46ad8d5a) (w 0x2a0e241865c946f 0x2a163e08bdb0241 0xef4549c31308d1 0x1ef43e087cb0f9e)) (q (w 0x33842ea8a28953f 0x1b1458b80a1180a 0xef435f87171316 0x1b164b385e88d7f) (w 0x9fc004819d1435 0x178c3038311023a 0x1a0250dc5d112de 0x1942218c431086a)))) (q (q (q (w 0xde434046519502 0x16fc238437986fa 0xb2447f85e288e3 0x2aae2df86fe91ff) (w 0x2ac653c80950959 0xa8c0ef81e30fe5 0xe244d047f3854a 0xbe45f14ab7870a)) (q (w 0xa8a55cc36f06e2 0x8c412a4ad3824e 0x5b44458caf1a5a 0x4740208a4295bf) (w 0x96c15186690c3e 0xa0c3e6812704aa 0x2b7c14a87af01a6 0x9540fe87fa8507))) (q (q (w 0x1c5c33982a304b6 0x1f323fdc5c70aae 0x1fec521c7af024e 0xa0c54c84f50aba) (w 0x2b7c0e381bf052a 0x1fee1d9828382e6 0x5f41608bd510c5 0x225c245829b0a4e)) (q (w 0x3a443889430f5e 0x34c449816301de 0x5cc27a889b0ff6 0xa6e0d18283123e) (w 0x222c14d8caf1355 0xa0e3fd828302da 0x70c696429b84ae 0xa0c11881d3183e))))) (q (q (q (q (w 0xeca14dc29b035a 0x6b414d81db004e 0x64463842838506 0x49c52482a48537) (w 0x34c3e68c0b03ba 0x22c14880e90f5e 0x4bc23547fb8506 0x1340ee876d0f9a)) (q (w 0x93c0ed81d30082 0x6b4141808b0ff6 0x1fee09384ce8507 0x139455680191351) (w 0x5840418a3912a6 0xca46234863873e 0x8ee148823a923f 0x8ec12789410159))) (q (q (w 0x23d4214423b8196 0x23c4e18663077a 0x9c411489410b6a 0x58401881db0476) (w 0x164c15f83f907f6 0xcfc55c891f14fa 0x1440d5830d08fa 0x178a2c9c863073e)) (q (w 0x247e1678863960e 0x13944a0c31f12a5 0x164e1cf81ab0b26 0x15524a1c48b0f59) (w 0x254c27245559496 0x10645ed87c09353 0xe7c53149ab92ea 0x6aa2c9c5931387)))) (q (q (q (w 0x96c50349419282 0xfe41fd823b1493 0x19c00c8aad057e 0x164c45b802503b6) (w 0xe7c272833f1386 0x7744a081610356 0x21940f7805103d6 0x21c4071882e8477)) (q (w 0x164e19d845887f7 0x16922bec1c70af9 0x66c33c49418b7e 0xa0610382809387) (w 0xf22525c1f111c5 0x2ae620c841b07ba 0x265256fc11904f9 0x2b7c18884d501f2))) (q (q (w 0x26562ab8609151e 0x2b7e19581b10ac9 0x682570c1bb0b25 0x24425646418c82) (w 0x4ac22944ad84c2 0x9c46984aeb84c2 0x7744814afb84e6 0x11e438a847a95fb)) (q (w 0xe6e1cd85c68e2b 0x84c28b8a7f03a5 0x213c13788448427 0x9be423885510a2) (w 0x34ac3c2812b0f85 0x27764ee88788a2f 0x262c3768c81082d 0xb142c54aff8b8e)))))) (q (q (q (q (q (w 0xb245044b038f9a 0xa0e1418800960b 0x1582400c1ad0425 0x318c3e14b0b864a) (w 0x24c40748948961f 0x21da589c1230e6e 0x33342e847f58fea 0x276e3e787c913b6)) (q (w 0x157201bc0370605 0x26044944303835e 0x1c862418720962b 0x58258cc38306c5) (w 0x2192508c18b1422 0xc345654b25835a 0x2cde4cb8864964f 0x20ba260c4c110c9))) (q (q (w 0x272c24f4b3d8bda 0x35a40b0449f805a 0xdcc19e83709687 0x2d360698104968b) (w 0x2d3e1888add0cb1 0x1a6228dc51b0a7d 0x1c94656879f052a 0x1fe229fc25b04e6)) (q (w 0x31f429f8b5193de 0x212442284370432 0x2d4c1388b5096a7 0x2d462f688490096) (w 0xb045a9c3b5059d 0x16f4496898d1a1e 0x131c4c38ceb0cd2 0x12c34c82950526)))) (q (q (q (w 0x1c943cf813d0432 0x10dc5a8877f04da 0x4f62f68849108a 0x120c42383d118bd) (w 0x1c943cf863708fa 0x2faa263c44304da 0x31f412c853f0a3a 0x1dfc3098ca1014e)) (q (w 0x212409e804b098e 0x32f209ec5ed0432 0x279443244c7916e 0x864263859d0a7f) (w 0x23e42f5413d827a 0x328c273839a8b3b 0x213c09e88530a56 0x8641268b3702c6))) (q (q (w 0xa946c288648c27 0x49c08d861f0cd2 0x34c074879f0f7a 0x18de04582190522) (w 0x18da422c9bb0f79 0x8643098255164a 0x33ac14d88648c27 0x26b41188637037e)) (q (w 0x8643098a950ff2 0x13cc53080aa8537 0xb8a309c7f91946 0x29c65685430a42) (w 0xdcc454861304e6 0x6fc0d980290062 0x9ce34c88590ff2 0x3362309c4bd0f99))))) (q (q (q (q (w 0x9c4fc46378e32 0x9ce10c82730522 0x19a40e4c1c90549 0x2abc31b82e28ff3) (w 0xe7c6508613097a 0x12f61ba8737026a 0x1f040e489330cd5 0x1fe430f811b1afe)) (q (w 0xb40698219097a 0xbc45480ef01d2 0xbc0138373004e 0x9340458219098e) (w 0x108c55941c984e6 0x9361b9891709e6 0x16cc598850902c1 0xdcc12681710a3a))) (q (q (w 0x2bc40df80290062 0x86413981c91532 0x32b44d241718d32 0x86454c81bf1422) (w 0x2a220dfc2310316 0x328c28e8cad1182 0x6fc017802706e6 0x96412a818b0462)) (q (w 0xa6c10c869902e2 0x6fc146413d827a 0x5c610c825504b2 0xfd20dfc2851815) (w 0x10dc1ac41c9886e 0x9661648b52849b 0xd8a0e0c5070381 0x51451c427386ea)))) (q (q (q (w 0x51e0a3823a850b 0xda11dc12b0959 0x2cbc39a403782aa 0x4c60988654851b) (w 0x2b0207dc2b901f5 0x13f452a429b829a 0x127e013849e895b 0x278a25ec2ad12f1)) (q (w 0x10044d544c78282 0xf0615683c08c27 0x18de075814110b9 0x1eda32ac0ef15ed) (w 0x257c0e447f984c6 0x23063e182a310bb 0x31ba48bc985126d 0x2c94148492d8e86))) (q (q (w 0x22a4391836e9267 0x1e4618687908e47 0x12e41b18c5d10ad 0x1f245fd89d28973) (w 0x1c4a454c7bf0f9a 0x25e63e0895f877a 0x33c217dc2fb0a35 0xcf4197451b9502)) (q (w 0x21fc4ee839a865f 0x84086439b90f2 0x9b43bd40f181e2 0x211c071881e930b) (w 0x38c54949a58f7a 0x69e0d38c149357 0x26aa4ddc18914a5 0x42439b49e3936a)))))))) (q (q (q (q (q (q (q (w 0x79c21d49e58246 0x284613188048877 0x1f2251cc2631031 0x98c1514a53996e) (w 0x1f340f3875094ab 0x2a260f384ce94c3 0x29fa078c0f1020d 0xb241674a7f83e2)) (q (w 0x11e45f9847a9527 0x2ace0b98bb2952b 0x7062ad81c10ac9 0x214a2b2c3291aed) (w 0x2843e44ac19a5e 0xcb458e4af1902a 0x2c76020836495ef 0x2bc2597c32d1211))) (q (q (w 0x105c1678c05187e 0x1b8a59bc2cf17f6 0x17e249fcc57127e 0x60c2f48a7b0376) (w 0xa6a53dc2a50546 0x2d4e13d8b51836e 0x32845aac26d0ee5 0x7bc6094b6184b6)) (q (w 0x2dae6268b6583d6 0xcec3634b6f8526 0x25ac5b7813496eb 0x2de658b855696df) (w 0x32fa5b7cb6f0269 0x122c35d8707076a 0x2e1e2f687cc96ff 0x17425b5c15716d5)))) (q (q (q (w 0x16cc14584e70d5e 0x16f42df87cf042e 0x1f2c16289670bca 0x174451089408d5f) (w 0x139c0fe82170f9e 0x1abc4928c930516 0x2d940f581f304f2 0x21643fc89e08d5f)) (q (w 0x1f020e5c1dd0396 0x1f2c5bf892581de 0x1ef43e681cb0522 0x8e411587c7028e) (w 0x1f020e5c1f316ca 0x1f3c085870907e2 0x2dfe44f80d30e0e 0x227c5bf848b1249))) (q (q (w 0x2d94357822b0396 0x2dbc3c98737189a 0x2dac679896a8397 0x298426746af8396) (w 0x14408085ed124b 0x25ae3e38aad10ca 0x17b423e86db0f99 0x11f438387cf19b2)) (q (w 0x72e0e5886496d7 0x2dbe23e87070f9d 0xdc25bfc30310c9 0x139c37182c112d6) (w 0x1f2453e801b024a 0x1f342f588f916d6 0x4965b785ed0f8e 0xa360928b6b0519))))) (q (q (q (q (w 0x1ee406d8045057d 0x1d42022c7c701ba 0x246c020851b009a 0x17a40dc8a8e81b7) (w 0x36c3dc8cf91016 0x274c0b1816502ce 0x2fec43280450f6e 0x4943df828d0f7a)) (q (w 0x1f0423e87c50f76 0x1f24556879314fa 0x182426e873116d6 0x1f342f588f90aae) (w 0x16ac5b785ed0f8e 0x163a022c4db0bda 0x23d425d40db8a56 0xa361898360824b))) (q (q (w 0x16ae16484e90dc5 0x2c6429480150615 0x183c4b0863f00b6 0x560f3838313d2) (w 0x16e06782330191 0x208c06c8cf90f35 0x181c513423399da 0x12e654084b88617)) (q (w 0x1d5a307c02b069d 0x4bc3b0480b825e 0x25ae5f6880c91eb 0x1f043e78bfb1411) (w 0x289e1658ab89413 0x21b25b5cbf50b19 0x215e43788570b56 0x6a009c0130a21)))) (q (q (q (w 0x112c2134b8b94b6 0x310440b4b95879a 0x2e8621b86609733 0xd925d2c2f100e1) (w 0x218c20d4ba78d36 0x2ede540834c975f 0x1db63b6812f0f99 0x1392405c80b0f6d)) (q (w 0x2ea25dfc455072e 0x2f3e16e8bc58656 0xafa514c5bf1451 0x119a1fbc3f718ca) (w 0x8dc0844bd18906 0x28ce01a8a3297ab 0x106a5f3c0e308d1 0x329442d49219242))) (q (q (w 0x140427d8869111a 0x216e21b82ce89f7 0x1f024afc95f0ec1 0x16fc52948f591ea) (w 0x22546a4889897d3 0xfec512878e912b 0x22bc3a34a258f9a 0x9c4c84beb8546)) (q (w 0x127e24f886497db 0x1f425f7cba910c9 0x14c0fd47d18656 0xd0c1a4859e83f7) (w 0x1f1c09387a88687 0x584089886497e3 0x2241388101173a 0x1cdc2278123014e)))))) (q (q (q (q (q (w 0xca044cbf1026a 0x298c18f8039116e 0x941b74033809e 0xe7c027814700d2) (w 0x40409a87370246 0x16744e9403997e2 0x94c3d581630592 0x584138821519a6)) (q (w 0x2fc402681131522 0x2240478101026a 0x17b43d780390f3e 0xb244e948b78e6e) (w 0x334c12987ab02c6 0x17945cf8cdc97e7 0x2fcc0fe87130772 0x2a440b0822104e2))) (q (q (w 0x1e743ca804d0226 0x266c47c8673117e 0x17ac2ab85c71442 0x22dc01e88bb0ba2) (w 0x22401c808f0f3e 0x1ebc080813517e2 0x1eb2110c7370bda 0xe43cf47958cfa)) (q (w 0x22de0ee84ce8073 0x1c643d64a9183ae 0x11f423c8c3697e7 0x2f8437e88fc97eb) (w 0xa9411088d68dfb 0x27454742218542 0x1e4c0b18937048e 0x1d3c6268c710f36)))) (q (q (q (w 0x79c0f281e110ca 0x19cc58b82a103ba 0x1e9c3cc88d70aae 0xd4c2a947938f3a) (w 0x274c0cd85690b12 0x1eac20587ad0a56 0x58c0b9804d1ad6 0x7740f38c710e9e)) (q (w 0x174437b84dd0e0a 0x19cc11085eb11f2 0x88643287930aae 0x21921a9c15714e5) (w 0x27ec3cf41fb83f6 0x80443247938442 0xb41ba871903ba 0x1e7c3d4852d06de))) (q (q (w 0x8843cf89fb0442 0x14b401686fc8f3b 0x1e7c2c087a90f26 0x1bf63ce87ad0442) (w 0x1474273893f0f55 0x2ecc56f840b0ace 0x8843cf81b10fa2 0x79c5f9479d8582)) (q (w 0x1e941cf874f0f3a 0xdbc1ba87a117a2 0x1e8c3c983730f2e 0x1bf6110879f0dfa) (w 0x1eac6b8852b0f29 0xdd43cb86fd05ba 0x16043c9836f06e6 0x133a37ec2210f3e))))) (q (q (q (q (w 0xc4015840b0072 0x2fb2110c2210dfa 0x1e9402586fd805a 0x1d3e11087af0bda) (w 0x1e4e018802b1321 0x11f461b874f08f2 0x1ebc2f687a50096 0x1e4c02547958442)) (q (w 0x8843d785ed0f4a 0x1e8421b86ec8f2f 0x1e943a7879714b6 0x1e5411087af0bda) (w 0x1bb42ea84b08e9f 0x1ebc2f687a51186 0x1d3c3d187950442 0x200447689ac8e9f))) (q (q (w 0x12c3d4886502e6 0x8843d785ed0f4a 0x12c5f68bf48f2b 0x8843d785ed0f4a) (w 0x1e5e3a787b10e0e 0x18240478b9b04f5 0x1cf421b8c2704b6 0x2fd42f385971406)) (q (w 0x1e6c3cb819b005a 0x1d3c3d888bb0f2a 0x8843d785ed0f4a 0x17b43d2804b0f26) (w 0x230a2cbc2210f5e 0x1cdc2cb874f91ae 0x88611087af0bda 0x323a2cbc5990a41)))) (q (q (q (w 0x150a3c9c521032e 0x2f620ccc3090332 0x189c58b82a7125a 0xe0c21d43098ce6) (w 0xa842c185e48f2b 0x9a41358d568f2f 0x1e8611185c28f3b 0x274a3d1c263167d)) (q (w 0x20840b288d9081a 0x155c58b852b04ca 0x20444038a1a82cb 0x88c0a68077047e) (w 0x1d5432c831103c6 0xa3a3d2c4cf1186 0x11dc2978cb90d1e 0x166c356468f87a2))) (q (q (w 0x1ab616e8bc713ae 0x2c23d3cb45057d 0x28f43d344038806 0x19941e687a785ba) (w 0x1eb610a865e8f57 0x1f923d7c5ed1049 0x1ec60a68151193a 0x200643d81251091)) (q (w 0x47c08d804301f1 0x161419a863a8087 0x67432d43358b06 0x18ee13188c28b0b) (w 0x325440189551036 0x151427b867d0a52 0x17241bc88549043 0x200c3b785491a06))))))) (q (q (q (q (q (q (w 0x1fa40ee81e717ae 0xdd42b4888d1086 0x121c1db8abc9087 0x3fe07f80d0876f) (w 0x384188807908d1 0x21fa03cc5e30d86 0x24bc3e748bb8bda 0x3134100876f10aa)) (q (w 0x181c45b8803035a 0x1dbe01e808b0bc6 0xd5c3e7c4a90f9d 0x2a4401e819b0aa6) (w 0xf44018cb1009a 0x15a42f586f90116 0x98c123485590aa 0x31c44aa81631036))) (q (q (w 0x1ac40ee8529192a 0x17ac4f4880314ba 0x2154476c89909ee 0x22642ab8b170116) (w 0x315c29b8c2a90ab 0x6740eb81dd0b16 0xc342a98acb0336 0x27a444687e906de)) (q (w 0x15a449d85eb0df2 0x75e40184dd0e62 0x23b23e7c0410f9d 0x21543e781d706ea) (w 0x2c5c045803d1132 0x75e3b788310aae 0x45a3b7c03d099d 0x1f3c401876f03ba)))) (q (q (q (w 0x45e045803d03ae 0x774131892b1035 0x75e40184cf1186 0x1dbe6ac897112ed) (w 0x6e40d08077180d 0x19220d0c27f04fa 0x2642d647cf83ca 0x8a44cb45ad877e)) (q (w 0x215601883728453 0x18ea0ebc03d03ad 0x12c40d88ed807a 0x243c025492d83ae) (w 0x24ee0b9804a926f 0x24fe0ec8c8706e1 0x149245dc92d1175 0x30720c4c1950312))) (q (q (w 0x1aac55c49718386 0x13743828338935b 0x17b4410889a8673 0x210c496887f007a) (w 0x18f40fe8d091043 0x78412d85f904aa 0x1fa426782a3173e 0x1be42ab8609111a)) (q (w 0xf45b381170bd6 0x22ec44d84dd0cd2 0x225208bc8ed1036 0x20c42a388991042) (w 0xf44018b67022e 0x1374382866909ea 0x22ec44d85eb0df2 0x174c461403d83ae))))) (q (q (q (q (w 0x334c4b8828a822f 0x29fa0ebc17303a6 0x18f6669892b042a 0x17aa3f4c5bf0de9) (w 0x1fa401e8ac31772 0xb0420e878b0a56 0x10bc18e870f12f6 0x1dfc224878914ea)) (q (w 0x29d418f877e863b 0x17b43c7470f8f12 0x112420e8ac29007 0x1dfc4bf870f06d6) (w 0xdae27984490f12 0x17ac47c872f0dc5 0x11243c4877f12fe 0xb9c26080da8e1f))) (q (q (w 0x144c371819b02c6 0x1c1447c80130aaa 0x13742f585c1061a 0x1e3c29586f50e1e) (w 0xdac01e84e90bda 0x10bc20087870f16 0x1e343c48a750662 0x1a342738aca8027)) (q (w 0x17ac37c85ed0f1e 0x25ec18682dd0f1a 0x1dfc224897f0026 0xc743c740138f12) (w 0x1dfc4bf80130bda 0xf2009c4490f12 0x107c68740db8fd2 0x2ec42da431d923a)))) (q (q (q (w 0x1dec071827d03fa 0x96c53c8773063a 0x1bd445986090b7a 0x36c38687830aae) (w 0xd443c4844d085e 0x36e401878b0026 0x15c447b867f0f41 0x1dd42f385e5090e)) (q (w 0x1cc42df87870efa 0x61c2e3871709ba 0x139c346431d8a6a 0x299c1da841d0b46) (w 0x1c5c2ec831d0f06 0x134426e85c70e3e 0xcc4217803d0b7e 0x142c2a2878914ea))) (q (q (w 0xdae2f6878f01b6 0xdac39d841d15e5 0x36c224844d0f12 0xf444c440db8bda) (w 0xb044b08c0086d7 0x16041c189070bd6 0x107437c88aa883b 0x2c74566441d8bd6)) (q (w 0x1b94273868d0582 0x17ac18989610df2 0xf2260c78f007e 0x2aac39883b5115a) (w 0x15a42458a510d76 0x130420e874c8b83 0x29d422685c10ee2 0x137c00984490f12)))))) (q (q (q (q (q (w 0x1e342f6878f09c2 0x16fc526441d81b6 0x29d454d803d0983 0x17b43c784d90f12) (w 0x10743c180db0f1a 0x1a045eb8c56883b 0xdf438282270b92 0x19f426e88d90dea)) (q (w 0x1e1c3be87750ad2 0x1e2453a8331085e 0x14ac06d80130f1a 0x17b43c7841d0f16) (w 0x36e0fe8cd28027 0x133a113ca811801 0x251a20ec1e7025e 0x1e34267886503ba))) (q (q (w 0x176c14f858e89c3 0x1e5c18e86c68b83 0xf6c2e0852b0a6a 0x49c2728375189e) (w 0x159c2b784e10246 0x1c7c398847d0bca 0x1c1c4f4874d0cd2 0x16fc2f5841d09ba)) (q (w 0x1e1c3be803d0982 0x1e3c00984c50f12 0x94a18ec7730bda 0x144c21281630b5e) (w 0x1e2c371852b0582 0x1b844d8855d09de 0x1dd439985ff0336 0x96c3c685a10f0e)))) (q (q (q (w 0x9a459585670ae2 0x27a414f8a7904c6 0x2192129c5eb11f2 0xa84270c1dd1ad6) (w 0x25bc18e878d04a6 0x19cc5cf85d11336 0x4bc3a6877b0aae 0x17b43c780130ee6)) (q (w 0xf34574865884a7 0x13943c18c4f01c6 0x29442de847d06d6 0x25bc4cd8253149a) (w 0xc742f6878f0ba2 0x4bc3a687890246 0x94e3bd80130ee6 0x35442b484f10f19))) (q (q (w 0x27a40ee81950b16 0x25640b9866f18e2 0x656294878f11be 0xdae18e82530bda) (w 0x1b9418689090f05 0x27d43c6877f1596 0x19a460d8ad509ce 0x237c4ac817312aa)) (q (w 0x1e3c18e825306d6 0x29f400d436b8bda 0x5cc4e48ad505b6 0x17b43c4819511be) (w 0x1ddc1b5831d04a6 0xe7c0288d66832b 0x133c20e81dd0e9a 0x17b43c782530ee6))))) (q (q (q (q (w 0x2f5c6aa436b90ca 0x2c845b3837d149a 0x1dd429584cf0d62 0x1e3c12987870efa) (w 0x19a40ca878b0bda 0x13741b5877f0e0a 0x78414d827e8a27 0x133c5b38b9f12de)) (q (w 0x1e3c12987870ba2 0x38c26e86690bda 0x144c3c68b2f0f06 0x94e3bd8773063a) (w 0x94c23e87f704ed 0x1374334873106d6 0x1e1c3be8775032a 0x17b43c780130f12))) (q (q (w 0x2944660878c832b 0x4d408d86211336 0xf44552849d0116 0x1dcc2f6878f0026) (w 0x312a129c47d032a 0xd4409e817d076a 0x4c12987830036 0x1c1a129c47d032a)) (q (w 0xc7601e827f88fa 0x4f4054425384a6 0x2ab400d835114b2 0x4f60ca8789093a) (w 0x219462582190ca9 0x1dc406c878307a2 0x4f400981950ee6 0x219209ec253063a)))) (q (q (q (w 0xc760ee8253989a 0x17b43c781950e32 0x144e27084ce86d7 0x19fe1b5878d0246) (w 0x163c47b82690f2d 0x19cc38287310b1a 0x1dd42df855709ba 0x26e4201458d8efa)) (q (w 0x163401e8219079a 0x27822c6c3db0f1e 0x313c270858d14f2 0x1e3433f84e5073e) (w 0x17b4009878906d6 0x162a1b5c13d032a 0x19bc2f289e9022e 0xc7408bc2a512ce))) (q (q (w 0x48c289878d0ad2 0x6541b5837509ca 0x4c09e85ed0f1e 0x4c20e874c8027) (w 0x4e2f6878f0ee6 0x4f60238685125d 0x1c1c451845d145d 0x9ea0cac5bf040e)) (q (w 0x2c5c3048a3b19ea 0x306401e427b840e 0x11fc24089a0863b 0x11762b386c486d7) (w 0x28ba23fc6010079 0xa061038281062a 0xc563ab80471011 0xf2117c509045d))))))))) (q (q (q (q (q (q (q (q (w 0xb2c54b44e18b76 0x1636215808e8a27 0x1baa2ddc12b1185 0x1be42a78abd0bc2) (w 0x882300c3130bd6 0x65c068466f824e 0x23620cbc1990a86 0x6661be858f053e)) (q (w 0x198c06e81cb0f71 0x1c1429a819881bb 0x1894595419989ba 0x72e150826904d6) (w 0x2f241da8bfb123d 0x19bc0858a670642 0x2fc44a984df085e 0x4d439b844f011e))) (q (q (w 0x1a045eb81ca86fb 0x236414f8b028cff 0x1c14398867f0a6a 0x13742e485cb0cd2) (w 0xcc41be87cb149a 0x4d45f8842f12a6 0x1f343d987bb0f8a 0x16221bec7370cde)) (q (w 0x139433f83750a6a 0x1cc4528847d092a 0x17242e586690e0a 0x1f2c1628a4d09ba) (w 0x1f343d987bb0f8a 0x66621c81988d0b 0x2cbc1cf808f0f7a 0x48c1728a7d09ca)))) (q (q (q (w 0xdd42e585c08d1b 0x125424984e50cfe 0x1cc43468b0908fa 0x137445f86690e0a) (w 0x1eec3e281230b8e 0x42c3e4852b0f66 0x2fc4091837d0d0a 0x1cdc33787cd0202)) (q (w 0x88433780dd0442 0x37639b85ed0202 0x2d92000c001144d 0x42e669892b042a) (w 0x21c21bec12f0ed1 0x124e3e688970586 0x116224aca170b1d 0x4ac3a646858376))) (q (q (w 0x4bc3b9468d8ea2 0x1bea09dc68d0276 0x1a360508bdb062a 0x1baa35dcc97112d) (w 0x1c3e1de870d8b7e 0x1bfa397c0e304f9 0x16b237fc4890ade 0x1b8c41545ad81c2)) (q (w 0x9745a9474d905e 0x327a12ec183040e 0x2344497477183da 0x13457747738702) (w 0x1e1e4d8803c8eef 0x87a1e8c3d10079 0x85401e421f8b42 0x85e10b803c842b))))) (q (q (q (q (w 0xf22d9c5b30079 0x16d401e45b18b62 0x16e62dc803c8b6b 0x13da278c4f10079) (w 0x16bc01e44f78b42 0xf5e2d083d68b5f 0xf21e6c3cd0079 0x16841ea43cf879e)) (q (w 0xf662d083d887ab 0x1b2210cc2190079 0x296c01e46c98b42 0x13d62d084f48f1b) (w 0xf23d0cac30079 0x16845b447e995e6 0x200e5bb803c8fef 0xf240dc8c70079))) (q (q (w 0x24e401e48219702 0x210e4a5803c9063 0x1ff243fcb590079 0x227401e47fd8b42) (w 0x1c762d0871c911b 0x2e5a44acbbd0079 0x1cec01e48998b42 0x1a2e345803c8e77)) (q (w 0xf244dc5a11671 0x1684485489d9676 0x8d611a803c9157 0xf2456c5a11879) (w 0x320c01e48bb98fa 0x234665c803c918f 0x32ca476c5a11951 0x168465548f78b42)))) (q (q (q (w 0x242e571803c920f 0xf2297c52f0079 0x1c2401e491d99ca 0x24b6598803c8e13) (w 0xf249ccaa50079 0x341401e4305860a 0x8b6116803c9297 0xf232fc65f0079)) (q (w 0x22e401e46678cce 0x1a1e343803c9173 0xf22c8c5a10b21 0x16841f64971985a) (w 0x2626621803c87db 0xf21d4c5a10751 0x56c01e401b8036 0x2426484803c82b7))) (q (q (w 0x30e234cc6990079 0x2a6401e49b18b42 0x258e2d089629393 0xf24dcc9b90079) (w 0x168454f49f59836 0x9be2d0826e942f 0x8720b8c1710079 0x16841cd421d8b42)) (q (w 0x276e2d089da8737 0x2a524d3c9a70079 0x2cbc01e4a278b42 0x296e5c5803c945f) (w 0xf2533c5a116dd 0x16845044a7395ee 0x1eb63d6803c9413 0x13ea1fbc3f70079)))))) (q (q (q (q (q (w 0x1eac01e44fb8b42 0x2a065ca803c8f57 0xa1a347c68f0079 0x18f401e42878b42) (w 0x18f6359803c8b43 0xf206ec0dd0079 0x248c235403d8216 0x22c00e818d0326)) (q (w 0x4bc04280cb01a2 0x3462458124803b 0x42e0f781eb02c1 0x1352092ca79140d) (w 0x10dc43346b3840e 0x2a3e2958c849247 0x1eda54ac0490241 0x167a094c8db0252))) (q (q (w 0x160c2b388190746 0x14a43fd85e503ba 0x10bc09443a392a6 0x29e426841298f32) (w 0x203c3db83a3085e 0x1cc42df85d90252 0x204c3cc84dd0e3e 0x15c429c4129885e)) (q (w 0x17942f886ef0bf2 0x104c17586eb0a1a 0x1cc440387d31022 0x137438f85d9030e) (w 0x10bc26882690b7e 0x20620c3c099013e 0x22642f68817149a 0x1c1a1d1c08f0c26)))) (q (q (q (w 0x1fb420b83b90d8e 0xcc41d182eb030e 0x20442278953011e 0x4a40798813100e) (w 0x178c58387b7098a 0x16fc26e871f0bb2 0x2dd42f24129885e 0x29e20c3c5bf16da)) (q (w 0x4a621784d10252 0x19a175c8630fd9 0x6ec2ff43318182 0x174c26784c90bca) (w 0x1f4c408826904d6 0x1bb426e8731100e 0xbbc2178129101e 0xe8c2df85d88747))) (q (q (w 0x137438f86690546 0x1b3c09988cb085e 0x4a4407842f09ba 0x49c3db43a38f6e) (w 0x3fc27244138f32 0x19c01f817712a6 0x3fe20981231026 0x5dc62784df1a31)) (q (w 0x104c091881301fe 0x143602687ea81ff 0x8c456840ff81fe 0x2804036810d0322) (w 0x48c4098c4f094a 0x30c0bb82bb0826 0x254c0bb40c381fe 0x30e40980c3094b))))) (q (q (q (q (w 0x204c061803f0949 0xd420940c38826 0x174e62784e4894b 0x43411880e9052d) (w 0x48c2518a01020a 0x70c14b46138826 0x129430981768ddf 0x5da05dc0ff0176)) (q (w 0x2ec2868067189e 0x2ee25281231026 0x313c13a819100d9 0x129407f881302ee) (w 0x2ec064808500b6 0x2ee20980c30246 0x1faa061c23104e9 0x3ac5d540c9991a))) (q (q (w 0x113c11c822b0b6a 0x70c2728ad10746 0x48c00b80c900c6 0x104c05d8019155a) (w 0x3042e940c99026 0x3fe00c8aad010a 0x2ab401f80611351 0x32408240618032)) (q (w 0x2ab407f8061021a 0x6420981231026 0x2ee40581770176 0x2ec3bc812b0f6d) (w 0x3260fe85b48177 0xa8a0bbc3b50b61 0x23bc588422b94f2 0x2ec115427580ba)))) (q (q (q (w 0x129605d88c28827 0x14360458d430129 0x79c37d8b5d10bd 0x204c40c873b0706) (w 0x205a2e9c8090176 0x15242b38569168e 0x17b440c84f50b7e 0x16a411286768c27)) (q (w 0x2a8c36f84eb0b46 0xd8403a801108c6 0x1b9c58c8b15051a 0x1f4c3ab8315125e) (w 0x181c40480bb100e 0x171c38b85e30d36 0x118c33b8712851b 0xd8c1b080750022))) (q (q (w 0x1f4c2548b15023a 0x181c40680bb100e 0x171c38b85e30d36 0x66c3aa88048023) (w 0x288c2bf8561135e 0xd8e1868313102e 0xd7c44782c10b19 0x104045811906c6)) (q (w 0x205c0f0871886c7 0x34c551827502a6 0xd8c0468311100a 0x4402080490fd6) (w 0xe942df8b6316ce 0x1f4c4088375051a 0x4a43db80bb100e 0x203440486130a16))))))) (q (q (q (q (q (q (w 0x137438f87050cd2 0x20642f186c30d36 0x9fc27240118bda 0xa3213ac129028a) (w 0xa3640487570706 0x2064146801104e9 0x142c3db880d0bda 0x1e5426840118c26)) (q (w 0x17b453c87571032 0x2ec2728143028a 0x4424e88090252 0x1b9c56d836084eb) (w 0x1edc05d8757062a 0x1a6c303849d1012 0xd8e53c84a4851b 0x1a4c5968ac909ed))) (q (q (w 0xeac1b18085032e 0xa340a283af189e 0x184c09488130bc6 0x9d41ba8011093a) (w 0x494524801c8023 0x1edc05d84e303ce 0xe7c3ab897f0252 0x441cb839d1032)) (q (w 0x9fc5df401d9026 0x104254850d0286 0x1edc05d82d906e2 0x4400e86130252) (w 0x1de453c83e8824b 0x49455684e50286 0x2f2c04784dd0e3e 0x4a44098011003a)))) (q (q (q (w 0x26cc09e40118c26 0x127400d401d8c3e 0x14401f8068824b 0x133c3ab81dd0fd6) (w 0x204c26f8953083a 0x4a60a187b70176 0xe7c272847d137d 0x10743ab41458286)) (q (w 0x1f4c4088129028a 0x20643db8813100e 0x4a605d88df0bda 0x102a0a2c1e10c91) (w 0x133c3aa81978336 0x38c494804104eb 0xa3640287b70176 0x23c1e880eb08ed))) (q (q (w 0x12421b1c011093a 0x9d4135826903c2 0x17b440c84a5099e 0x1f4c40880410092) (w 0x20143db80bb100e 0x17e2094c1291012 0x133c135826903c2 0x3e42f68819094a)) (q (w 0x4a408f811d013e 0x2044146880d06c6 0x1edc05d88070fa6 0x1cea094c981100a) (w 0x2c6434688150582 0x204c2c083830a36 0xc54404808f0eae 0xa362a38b1e84eb))))) (q (q (q (q (w 0xf441b080950d39 0xd8e65d8c5f061a 0x113440682c10ba5 0x741b188151632) (w 0x19a4092852b1366 0x29e442f8ab10c0a 0x79c09480110176 0xe0c3db804706a2)) (q (w 0x2b9a092c5ed1032 0x1edc05d844f003a 0x17b440c838303ce 0x13c450a401d824a) (w 0x2edc24a88150a52 0x44272808f06a2 0x50c1c187b7008e 0x743888817024a))) (q (q (w 0xd8e2f6881903ce 0x9d2190c3211975 0xc8425485e30d36 0x205c1b1845512a6) (w 0x2ec409801d0e22 0x79c02a81290022 0x20643db804706a2 0x17aa00ec1250bda)) (q (w 0x2ab426c84db002a 0x2ec4098047003a 0x562f688190f6e 0x45a00ec4f10a8d) (w 0x2ec00e88170ad2 0x20640f380110252 0xce440b41258bda 0x297c36a863084eb)))) (q (q (q (w 0x6bc2a384e70b8e 0x79c29582750fd6 0x4943f542759032 0x544048275102a) (w 0xa9200ac1290bda 0x6b420541258176 0x19a43f5804d024a 0x543ab812909ba)) (q (w 0x24fc507859e802b 0x49602883a106de 0x4a66378a3b0f71 0x30520d2c1a50401) (w 0x90a0d1c1550346 0x2752100c2450e72 0x3bc345427585f2 0xbe448e868e85f3))) (q (q (w 0xf445a5890885f3 0x9f42de80c88643 0x34c05d880511c2 0xfd436c860907a2) (w 0x2ec4098a65101e 0x326190847d085e 0x32453888c90825 0xfd436c867307a2)) (q (w 0x2ec4098a65101e 0x326190847d085e 0x19cc19f88c90455 0x299440783f50db2) (w 0x11f421780bb1026 0xf440648b330642 0x18844cd85e88193 0x1e642b084d30ace)))))) (q (q (q (q (q (w 0x29cc48e88050f6e 0x11f405d846f1982 0x32449c808b0642 0xcb43c6422b87a2) (w 0x134c3db422b8456 0x2ec2f3873d0c4e 0x1e6449c808b08fa 0xbe427982db0942)) (q (w 0xc8440980c9111a 0x7f403787b684fb 0x201413e85bd0b6a 0xf4440387d31022) (w 0x29f440784a10f32 0x223417c84f305b6 0x8ac19088130192 0x2474015894c80df))) (q (q (w 0x13cc28e806f1666 0x223417c83d10456 0x27c50c406f8192 0xcdc24680c98132) (w 0x20440e48acf06b2 0x23c05d88070fa6 0xae4463422b80de 0x16f42ec87a10a52)) (q (w 0x22fc16783b512e2 0x8ac36786d3131a 0x1bc04784f11332 0x322115c4c506a2) (w 0x20445d08acf06ee 0x23c05d88070fa6 0x3262f1895d00de 0x3240e483df1525)))) (q (q (q (w 0x1bc04780bb1332 0x178c4ae8b07098a 0x1f3a064c22b102a 0x1964252826903c2) (w 0x35c2f68819099e 0x32440780150f32 0x26440280bb1022 0x1622064c06f011e)) (q (w 0x35c4bb835b0342 0x203c31380150f32 0x23942ab89e912de 0x201c3e985eb0ba2) (w 0x151440c88050176 0x206c294840d013e 0x1bc04782c9102a 0x5d20d0c0c90582))) (q (q (w 0x210c4b8822f18a6 0x2e0c29d82bf079e 0xc7440d818f0342 0xb04164881509e2) (w 0x1bc04788130192 0x68637985388193 0x8ae17782c70a21 0x68213ec3bd05a5)) (q (w 0x201c4088af50b7e 0x19a4314827a8343 0x28a217cc4dd0aae 0x4dc2b9432192b6) (w 0xe041ac413789d6 0xcfe24584148673 0x10cc21c825f1aad 0x20ec3f086f5196e))))) (q (q (q (q (w 0x5942e8899b117e 0x29520b2c5c714be 0x13a4387425f90ba 0x141c1818363910e) (w 0x219428185091216 0x5744cf8d0110d6 0xd8a1b7c15902be 0x66c447830d0ac2)) (q (w 0x141c2e88755136a 0x267c41480e31a02 0xd8e0ac815f02ba 0xd8c0fe83d30b71) (w 0xdbc41480e30cb2 0x21ac15e85090a06 0x57c0ac815d1826 0xdbe0fe85b286c7))) (q (q (w 0x38c28485030cb2 0x1036260888687d3 0x66c2f6855d1116 0x20a407183e90eaa) (w 0x304c43585070a06 0xfa60af815902ba 0x140c1f4850716fd 0x177c13687888827)) (q (w 0xb043fb842f089e 0x104c44384e90dc6 0x22fc1b182bd0a56 0xfa448585c714be) (w 0x57468085030a12 0x28141b3815f02b2 0x345a1b1c5050a06 0xfa60ae815902be)))) (q (q (q (w 0x195c58387ed1129 0x113c4cf80a118de 0x564281815f085e 0x21ac15e815d0a12) (w 0x16cc1eb84268827 0x22c26181fd0826 0x155c58b82470486 0xfa415e85090a06)) (q (w 0x155a121c3631026 0x204c121899f05aa 0x57c0ac836307d2 0x23b42ed424382ba) (w 0xb042918d010a1e 0x140c0af83bd0836 0x58c282815d02b2 0x140c44a898b117e))) (q (q (w 0x28443582bd0a12 0x5640af815d133e 0xd8c40983e90b8e 0x1adc22342d58486) (w 0x221c358861d05da 0x86c26a83030122 0x23b41f289a703fa 0x22cc2958cb710ca)) (q (w 0x140c0af85211a02 0x141c282815d02b2 0x58c262883b0fc2 0x27a42e388bf0802) (w 0x260a176c8130bd6 0x222a1f2c2a10e86 0xd8c1f485ed05da 0x90e3e382d50486)))))))) (q (q (q (q (q (q (q (w 0x9b43c4821f1941 0x142446888c304b6 0x87e0af82430a06 0x219444583030819) (w 0x234410f85070bda 0x87e28182430a12 0x87e10f83e91185 0x317a15ec2bd07a9)) (q (w 0xaf456242d5893a 0xaf628185091216 0xc0c44386db06cd 0x140c15e847d10ca) (w 0x204c10f82430a0e 0x31fc42642bd8c76 0x2a3c4e988870592 0x222c0b181e71a66))) (q (q (w 0x96c52f85ed0c8e 0x340446185c7099e 0x90c282850312aa 0x87c4cf863b1026) (w 0xaf40ac815f02ba 0x172424b421f90ca 0x1b6c52686cb066e 0x221c6ac8bd70d62)) (q (w 0x157460982690a56 0x19e44b789e90336 0x340446185d10bd6 0x17b4432888b12aa) (w 0x87c4d381fd099e 0x18ec40982bd1052 0x141c28284f90a06 0x5740af81590fc2)))) (q (q (q (w 0x87e1218457098a 0x11e43d480250211 0x34c091847d01ea 0xa5c0fe86c50cb2) (w 0x140c48589a71052 0x221c2b4821f0a12 0x17b4445815f02ba 0x10cc66e40f58486)) (q (w 0x1bd42a4826b04d2 0x22fc41d87e10bb6 0x157215ec52b0b8e 0x3d441481fd1386) (w 0xaf4476890b134e 0x142428185ed1116 0x57c0ae899f0a0e 0x2cfc3e340f582b2))) (q (q (w 0x180c4d381fd057b 0x222a176c8130b8e 0xbb448385ed02ca 0x267c07a881307d2) (w 0x3d60ac815f02ba 0x14840b18c6f0f8d 0x220c4aa881307d2 0x1414281899f01ea)) (q (w 0x180c0ae815f02b2 0x45413940f58b8e 0xb0424e824709ca 0x147c6098bf102c6) (w 0x220c51e884d0a42 0x204c10f81230a0a 0x23441f484d1085e 0x56412185030a12))))) (q (q (q (q (w 0xd9a0b2c15f02ba 0x22fc1f48165196e 0x17ac4b085c70c06 0x140c28488d1120e) (w 0x564121815d02be 0xdd4272416581ea 0x1e24295844f0b82 0x17b4095849d1116)) (q (w 0x25546808c1317e2 0x3d4468890702ca 0x171c2f588bf13d2 0x56428285090a06) (w 0x87c091815d02be 0xaf207ac8650486 0x269c0fe8d1716f2 0x57c0ae88d1133e))) (q (q (w 0x1424485881302b2 0x7f432a41658a06 0x13a42e387170b4a 0x25541818d01110e) (w 0x1414281890710ca 0x5740ac81650a0e 0x1fd4151416582be 0x345c07a84dd0cd2)) (q (w 0x5740b2815902be 0x1d9c09f8a0682cb 0x3d443b81dd03e6 0xdd43fa8a82843f) (w 0x21ac282821f0b3e 0x141c07a887702ca 0x57c0ac823d1a2e 0x12c43b416582ba)))) (q (q (q (w 0x594409895501ea 0x59643285050a06 0x57c4d3804b0435 0x142c0b280f510ee) (w 0x90e0258812843f 0x1c1c23e850b0502 0x3d443b84b110d6 0x1694103824284e7)) (q (w 0x66c2ae888709d2 0x241c2e3871704e6 0x21dc2838503043e 0x5640b2882901ea) (w 0x87e285815f02ba 0xbe40af821b134d 0x21944aa88131a2e 0x1414281821f1106))) (q (q (w 0x5740ac81651052 0x10dc2c3415982be 0x3d42f7415d84c6 0x13c49840f582b2) (w 0x57e02587c282b3 0x2fba0b2ca0d082d 0x35945d4421b8652 0x13c489836c843f)) (q (w 0x1d1c07186bc8487 0x21940188a9084e7 0xac5f780a70276 0x14ac1cd428197de) (w 0x58c025887d10f2 0xe841e689f91322 0x13c1b8839f1226 0x2fbc018832b0502)))))) (q (q (q (q (q (w 0xbc082428181ea 0x9cc41242bd804a 0x93c32f42ed90ce 0xf644e581db09e6) (w 0xac018832b0502 0xbe60a182bc8503 0xa065f7828110c9 0xa02121c0f50485)) (q (w 0x5044a4421b8436 0xa061cf8b1a8283 0x22c04783b5175d 0x86e10d84230582) (w 0x1d242d94303815a 0x27ec195837286c7 0x26821b3c3030846 0x1f7443488230086))) (q (q (w 0x181c241848f106e 0x178c33083e3161a 0x108c5f7436d8cba 0x76a1cdc3290606) (w 0xc345f743d590aa 0x108c3e083b5157e 0xf663e1839b0606 0x277c3568053043d)) (q (w 0x21545e9421f89ee 0x87c0bd805307d3 0x10361198310843f 0x5ee45589df02f5) (w 0x5040bd87370819 0x27cc0278373005e 0x22c05489c1043e 0xd9c27b83d90436)))) (q (q (q (w 0x108c3fb83ef07e6 0x5ee1cd8303083e 0x87e09182bd0e6d 0x108c432805307a9) (w 0xa420bdc30302f6 0xc045e383678b5e 0x142c1b987ab0062 0xd9c4ef43739222)) (q (w 0xd9e1b980530052 0x7ec1b380270955 0xc0c211817b083e 0xd5425443678436) (w 0xfa443243558116 0xbb21b9c4a90082 0x1e9c18682e506da 0x142c1da80531752))) (q (q (w 0xf341ba891306e6 0xd9c1aa886501ea 0x5ec1ec839b0116 0xbb610d83030846) (w 0x5ec1e689131261 0xd5607a82ed0606 0xc7c01285f7057d 0x24c4121c04f0486)) (q (w 0x108c0bd83cd06aa 0xbb409180a90606 0x90a0bdc0f50436 0x2f4a121c0f51226) (w 0xe741e684f70b22 0x2ea41b8803112fe 0x5ec4328bc500a6 0x3d410d83030846))))) (q (q (q (q (w 0x86e2368c2082f7 0x3d4210844b1219 0xc0e1eb801a85db 0xee01d8d3b0211) (w 0x232215fc0f5057d 0x3d4535431f81ea 0xd9e07a897e86ab 0x24321b6c0f514e9)) (q (w 0x3d44a9437381ea 0xf5607a87e88737 0x229a0b0c0f502c1 0x3d425043d981ea) (w 0x103607a873a87d3 0x14ca209c0f51681 0x3d4296441581ea 0x108607a8a3e883f))) (q (q (w 0x239a236c0f5189d 0x3d45f1446f81ea 0x125607a8cae8923 0x8b2250c0f514d1) (w 0x3d45e6422d81ea 0x5a607a81688957 0x18da261c0f50e05 0x3d453e44df81ea)) (q (w 0x13e607a8ca689c7 0xeb2281c0f51559 0x3d44be43ad81ea 0x9de07a82768a0b) (w 0x6f20a3c0f5028d 0x3d448941bd81ea 0x142607a8b428a0f 0x1c8a109c0f50425)))) (q (q (q (w 0x3d42b2450d81ea 0x148607a8a7e8a1f 0xa1a1fbc0f507ed 0x3d42d0428781ea) (w 0x42e07a810a8a47 0x18207fc0f501fd 0x3d4532406181ea 0x14b6041810281eb)) (q (w 0x14ce2a884e70b65 0xf7403e8abb0791 0x12416488ff175e 0x2da03ec4a90622) (w 0xf7619b80b5174a 0x14e641a80a111b9 0x14ee15682af15c9 0x151e332817b1a85))) (q (q (w 0x1a6c0cd8c5906c9 0xaac15485e30aaa 0x15c3854555855e 0x178c34d836506be) (w 0x7cc3ad82ab0552 0x20cc432855503ba 0x14840d688e280af 0x6922aac21710ca)) (q (w 0x151c41a45658a42 0x5842b288648ae7 0x155602b82170aaa 0xa422b2cabf1071) (w 0x21940d680571786 0x10dc2b941ad8aaa 0x27f438f85dd085e 0x20e413185bf0a76))))))) (q (q (q (w 0x6b60d680570bda 0x17b441c81330545 0x1e0435a867304c6 0x20da2aac7bb0142) (w 0x4cc18d8041128a 0xc7c41c8393168a 0xb7415682ab089e 0x22fc2ef431b8a8e)) (q (w 0x7fc0ef8623095a 0x2bac11d87450eb6 0xac43eb804100a2 0x10bc432850b0b02) (w 0xc6c3be82610a8e 0x6b440e8555106a 0x1084209423b80ae 0x151c16e88390476))) (q (q (w 0xaac0488273106e 0xc6c3be812b055a 0x6b440e8555106a 0x130c543423b80ae) (w 0x24413988370476 0xaac18d877d0256 0xb740d6881d055a 0x15c2aa88350a8e)) (q (w 0x190c11740578f76 0x13c44b889b918a6 0x17c41b41ad87a2 0x25a44fe853b035a) (w 0xaac13182a30cd2 0x20e402b883f055a 0x578bda 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,846853145309220564802562342919),(1,1805979736741134342),(8,1013409982253522998),(9,123709487775768),(10,123707273224246),(13,995415378846400626),(14,8855495628299160641650),(25,114363102503057),(27,6494033124652429222030),(28,85767141728284),(29,61964384996721368115658894),(30,69822255308818908762226718),(33,7890565457472423925014783756255249),(34,123709890822174),(37,15436537953),(43,72846303995913593237725216),(45,7969808679346279465096),(46,1058448728514699406),(48,68007981018575742002372745),(55,986406528108871734),(56,2028471240184721324206693776793606),(60,409868250168680467),(61,34456821090472030252523526),(62,18943588250979731433760804757630607382),(68,118209782186017),(70,409860003831472150),(71,1753174),(73,1540278906819698713),(74,117659959230487),(82,118477903405421912725274630),(88,8486475169637500305608),(93,12214255649),(94,72544293924472767756083348),(97,103916265455784),(98,1441947),(100,4766908530817115286564888622915607),(102,534855084556336815274632355976),(104,481935193209544730),(106,1925291),(109,1040432681274695731),(110,10469916705),(114,15839617226),(115,123157516910624),(120,66498963705999737239085204),(122,1013431426891849943),(123,104580127140965141401460814),(124,117570471193471488694116358),(125,1035949424760234190),(127,68007981018575742270840969),(128,10470162465),(133,98967926202513),(137,11745468561),(139,62129655119904),(141,1288047087694594070),(142,1288047087694594062),(143,1288047087694561294),(144,1288046537603203086),(146,596757828733772546724802691217),(148,93698613726890970654892070),(152,3579082724898160984081),(154,10470228001),(155,33853944816855327812714540),(156,10469777441),(157,10201727009),(158,6775032974612055878588697816588305),(160,8117274542246364086417),(162,2312474499490306897213025306345490),(163,1013423727491358865),(169,14905419600110310195234),(172,123159195017249),(173,120960977641586),(174,508960090045734944),(175,126458871078942),(176,12081004712),(178,3837319131933054533654),(180,1085484072322023622),(181,1324114368224616454),(184,842273745968218226),(186,1040455772025569454),(187,134155586125907),(189,14161666199),(190,50583642456090),(192,127005875363889),(195,7707600405823358069161214672912412),(196,127006882013353),(202,63228025987127),(203,9529860139),(204,508954591950872609),(207,3689610052110553276456),(208,62477407485198973352655454410400923702),(209,8486344547104082747565),(210,113811266068653),(211,71032878224385271357874344),(213,1013423729169260689),(220,1414190210337841178),(222,98967926169768),(223,851283145722814619),(224,1058470170803470504),(228,1585320401323089952),(229,7708226869974783712655229126574114),(234,792729752825872427),(235,69823841746828046554751146),(244,132505849684113),(250,72845455256526777952116878),(252,1040455772025577647),(253,126457730261174),(256,93702598165047054264844328),(262,11289668611578937106450),(263,11289920813158069854226),(264,26296202859679909463449626),(265,72844680538322124993282214),(266,100617462112370),(267,102816485367922),(268,102816619585650),(269,121510397894859),(270,842273197286178931),(271,1008927276434358305),(272,1277980),(275,481935193277063238),(276,8523229028602338467990),(277,13208332681419567013961),(278,986406526230118514),(279,134702188298408),(281,981886983817388059),(282,124257230536818),(288,25502310508),(289,7822351841238105399441),(293,102266997989527),(294,1585320400987488288),(296,828762947891413043),(297,12550799505),(300,12618523262569463603279),(302,777461105199692869254003482673),(303,436899747228737568),(307,1040432130981044275),(311,7505070978810781986970028349177906),(314,127008157278374),(315,69521536658088626178605256),(317,130872714015390714592428087),(318,6937391256114866212516770131591240),(319,1810547),(320,8302025743848468324497),(321,131953946189936),(322,8301958157414907936913),(323,8523409193480435769459),(324,123157785034785),(326,594282251809214597388112937128),(332,96768767614991),(333,3911160132179417456680),(345,8855419053355559501905),(346,14794739153262386675778),(350,990903529190432916),(351,14228750536),(353,4243233072146943696927),(354,131957099700254),(358,69822218379288214656778266),(359,1540279456911474758),(360,2312442299146564760276648040136722),(361,846849518089030855946956030024),(362,1013430326775996573),(373,517963990832963606),(374,8006855315719552426126),(378,277328794048578585831271579664),(380,8302025736698287300756),(381,131957033328807),(385,8154442783510117376206),(386,1049459124130234482),(387,55616786528941771532173456),(388,15975272211790069760031),(389,1062178850905948235338357096462),(392,17594266632214),(394,7600878292668978028559),(395,32040223946947669793529928),(396,1486246157188956235),(398,1058472919313989746),(399,119311441690777),(400,4243165518152532975671),(407,1053962173599563979),(408,537328847096122236276697055372),(410,19276098121066740246406094949959614496),(412,12986944725439192760337),(415,12765664862997775097882),(417,1085495068377850032),(421,2312442312143882537840047045541906),(422,12322888959833724805134),(425,131953543487632),(426,995413729243439254),(428,1585320401054597152),(431,1504246261309063238),(432,1504246261309063182),(433,72544293951498766519779442),(434,1504245711217672206),(435,123709286916303),(436,103915862720668),(437,117269494288334069109948482),(438,123709622509772),(439,134155586125875),(441,977397681265098894),(444,123314603015258981840576578),(446,1035907085977788447),(453,103915862761628),(454,2028478670243140771177216585777168),(460,132505581248713),(461,123709622419609),(465,119309226369078),(467,72845344589573134576918664),(468,8523413677836462268531),(470,132505379938449),(473,103366643802266),(475,481935193746874447),(480,284756435391235138336973930502),(482,15772434607),(483,12470512451469814947858),(484,12470512453668838203410),(486,118211795902578),(487,120410819158130),(488,120410953375858),(490,1058472920253874290),(491,119860996235379),(492,14832836817),(494,25577393817150391245302906748612852972202871668742),(498,11806168430195803111446),(500,121510733349021),(502,8486484176836486152307),(504,129208053096635),(506,1585320401323098144),(507,1058472920589369458),(509,8855419042361449373723),(510,6863017556719449718934),(511,73752592532275843088703636),(513,8486475169637500330190),(516,129205167079578),(517,11409670193),(518,8855495628300033245298),(519,1558296054712582170),(520,1612380482732572742),(522,1040449725315334286),(523,1540279456911474710),(524,1540279456911376406),(525,1540278906820018198),(526,7583555601),(527,986402131404865678),(528,977399330801049742),(532,1558296054712647754),(536,123314123386405015691821122),(541,508955691529273361),(553,16926990841650492131713038),(556,277331515939561726010775109666),(558,1941596),(560,13577312604388730839117),(562,1585320401323032608),(563,53332488675408),(564,1558295504352788506),(565,216190376380383246),(566,123709286916241),(567,132505379938511),(568,517963990430081053),(575,1017933926738837618),(578,32342344752912628957028366),(584,121510599155912),(585,72544183234952194754797647),(586,842273747646120104),(589,102258473967645),(591,117661637206171),(592,995413729243398294),(594,12214272054),(596,17594266599438),(597,986399382491603098),(600,7785422939),(601,12214075422),(602,1585320401323024457),(603,29319845686869884500394006),(604,70730646931632084994351118),(605,12765628834750780792858),(606,247616118444883924500303011846),(607,3813882065134531181969828853543102339344777250),(608,7718445163),(611,4462667441652123926058495919726737),(612,15052993577442286829634),(615,393248),(616,7718240312),(617,10551803340134145040406),(618,30790016974870),(619,63778654183456),(622,413),(623,8892317028064202793105),(624,124258908258418),(625,123709890977992),(629,194620672491619),(630,194621209362531),(631,194621209395299),(632,129208120270962),(633,15705358563),(634,15436898419),(635,15705333875),(636,1013431426757615773),(637,1666451723256750181),(641,123709890822301),(642,4239479217460481894408915371786376),(643,116562259992721),(644,824257699667894444),(646,1067469673812541582),(647,120410416414877),(649,245138424829987260424484356114),(650,132506923163803),(651,15033630753),(652,62129588420650),(653,4169428079254035374094),(656,132503232192687),(657,8892371076209278574706),(659,517964540790104090),(662,56826191963904516446953612),(663,1017928976990388338),(665,109416789487935323655462954),(668,1540348724801626143),(671,13893066928),(672,7785349176),(673,131957033337000),(675,127008090284239),(676,950380),(683,432),(690,1008856349813588035),(699,1085496717980573866),(700,8855504637145870639246),(701,131957302050988),(702,130307833176253),(703,131957301805228),(706,35365028286381268981342248),(707,508960090112852000),(713,277331515939638287204440408098),(714,132503433502889),(715,1085494518957351078),(718,359),(725,108203104115611853010952271),(726,856757880895007686586643243027),(727,124808731189362),(728,134155586912370),(729,134155586650226),(730,134154512908402),(731,123159127375905),(733,3758350361),(736,113652604369893078814294049),(737,67133518563449852033142546417290903586),(738,208914994782253),(739,420),(742,8892398125847945208020),(743,16443408564),(744,416),(747,132506923425937),(753,428),(757,424),(760,1751936541212688390),(761,1504253408134668358),(762,1769950939722170374),(764,14315123789751604543522),(765,1823994135250616326),(766,1842008533760098310),(767,15089887040847405711394),(768,4243233075995502854223),(769,3449143),(771,3514655),(772,3547451),(773,6510018591),(774,131948912320545),(775,8707854109071897649292),(779,3514649),(780,3547417),(781,85771571437601),(782,14351864157160289329175),(783,3383583),(786,279807395206457740615961870370),(787,3547423),(789,35063091929836598069747738),(790,14499591248083033849922),(791,1080990919330029743),(792,113811198918822),(793,3186983),(797,450592),(798,8671010163818981802098),(799,1657386792259280913),(800,222108462710827),(802,277328793864097631546246447120),(804,282280554095039643588122443794),(807,1612413472376422503),(808,3948067152569081397327),(809,128657893703713),(812,3959832602),(813,526977238139502632),(814,53332488618016),(815,1017933376915914866),(816,53332220182560),(817,119857237147681),(819,15385386260885775540250),(823,10469253151),(825,3547457),(826,3187015),(827,163425616602537183590800834566),(828,3959832618),(829,4243016880121228558358),(830,62129588469840),(831,517290348698283448438140895709579291557922),(832,15052993570294320398402),(833,856727051368718100774339076155),(834,277331515939561726011110653986),(835,1017914133046280306),(836,3318109),(837,8338914727845095194738),(844,103366643867762),(845,3514703),(848,247615514129579597174357114886),(850,3187027),(852,10551929453568162258970),(855,842269347316768798),(857,517946396499173398),(861,1080992568865276009),(863,104878558012581432909029407),(865,3514715),(867,2028478672963555933725056765018140),(868,129757607059571),(870,3579064710499651502097),(872,35365249678820507950317602),(875,396364600662482975),(877,7584178268),(878,13577330621536019390544),(881,1612350795918622790),(882,13355951674954057736271),(884,14942313108601580388418),(885,63779392733266),(886,53332488683552),(887,103916332548273),(888,1630361895557636173),(890,63779258556504),(891,3416427),(892,3481963),(894,15503646875),(895,63779258458189),(896,113259361976353),(899,942172),(900,801703412009492506),(901,3691380768),(902,7718322258),(903,63228496011351),(904,508965587066945553),(905,203417369329714),(906,8265127745504016564378),(907,3449203),(908,62129588273200),(910,990912328907784307),(912,3579078225698459222047),(914,53332219985949),(915,53332488224799),(918,259998541189180248672323338274),(919,1414180314733232159),(921,6368958896100904042723409526079528),(922,8486466158589753508040),(923,15033663521),(927,1040432130981740587),(928,123159932780577),(929,3288653839),(930,10551974489564368805902),(931,10551947470165694996502),(933,436899196801646618),(934,108207716328594867174817850),(935,100066027372572),(938,3959767066),(950,131951059927073),(951,2176940998273362272270),(952,1085496714558021798),(953,29319845682366284872990737),(955,7453272829182474403985),(960,188022327369750),(963,1062978720179241074),(966,986406529451376754),(968,1504317188130594886),(969,1080990919330046118),(971,14020966711679276359736),(974,940869492875000335783306928162),(976,124259042738290),(977,1396163716932059167),(978,55010072661427373574668305),(979,69823399137573463825432678),(982,8338910223695510675570),(983,132503634182202),(984,1630431714076123171),(986,203417369329699),(1000,129758144356527),(1005,1085481321395208337),(1016,1013428126947156118),(1017,14316114608057233965073),(1019,8043753311868605218931),(1020,12214280222),(1022,8523377665534265466995),(1023,4169414571203462971426),(1024,70730425516595134570651674),(1025,8892389116448459006066),(1037,1058473471284658290),(1040,1058472920119361650),(1048,124259646742642),(1057,124259109585010),(1058,113259898847265),(1066,113812742430862),(1067,7261682063566961941832633420562511),(1068,103916131229862),(1069,1540284404713799750),(1073,343),(1074,174),(1081,120960977576123),(1087,1062978720179503218),(1095,12765664862997775466522),(1098,9003029041347177382002),(1101,837770147146154099),(1102,8855495628300301713522),(1103,1058448728716075162),(1104,12322934001327489499206),(1105,63225878470682),(1106,196819561537571),(1108,108207716328610267585101854),(1109,842273197621723251),(1110,79172689879056),(1111,2629919),(1112,1035951067181686880),(1113,62129319903288),(1114,1558298803491651610),(1115,1450016),(1116,1058472919582457970),(1117,124256894992498),(1118,846820508149126327687409426454),(1119,3449209),(1120,8264555724020111376414),(1121,458784),(1122,8264979067335235330075),(1123,71032952232058840738758770),(1126,1693417239149863000),(1127,8486484160886587252763),(1128,1099002568590942322),(1129,86446239720617418101612566),(1130,2028466290842674116885172300431366),(1131,100066027577372),(1132,6980042808),(1137,1040428282691272873),(1138,508960090113040416),(1140,1558330689328922698),(1141,53332421574688),(1144,1080943081916342302),(1145,594245071879327059109264850984),(1146,119856431841313),(1147,131949248012400),(1148,3481959),(1149,123159664853081),(1150,11812552846),(1151,463919145969901590),(1152,1540347076876484630),(1153,11812520078),(1154,8597218666330316988586),(1157,1099002566443196530),(1159,1040432681274695830),(1162,128649974784033),(1163,176475307655206),(1164,129758144512043),(1165,1058448728514674830),(1166,120410953048178),(1167,48384350765126),(1168,103370795438902506085302294),(1169,1008926169338945623),(1170,131951059271710),(1171,101167352135703),(1172,10551947470165694996494),(1173,127005875372207),(1174,8338770595064497520754),(1175,10551893412126692392977),(1176,15033565217),(1177,12550815898),(1178,1013423728900579470),(1179,828762948495392865),(1181,100617059360865),(1182,118211527385238),(1184,203417369460786),(1185,1053928081825964123),(1187,129758144102575),(1189,986406529921523826),(1191,2629947),(1192,3578934093467349237791),(1194,1044962122311065775),(1195,15503646769),(1196,175937364090912),(1198,3514721),(1199,111833681743350910123655184),(1200,3481935),(1201,571992983282041853086264336499),(1202,172634801659954),(1203,381),(1205,8043618185727237677083),(1206,12986944727088460570656),(1207,3416379),(1208,1099007517198532722),(1209,86322065391674),(1210,12618090910408166268998),(1211,10551803340134145040398),(1212,13651572462491592441886),(1213,1040449725382910154),(1217,17044175241230),(1218,102264782405689),(1219,63777580449824),(1220,986406527706718322),(1221,3449175),(1222,3383639),(1223,2547999),(1224,127005875323022),(1225,113811198918825),(1226,136123914096138964260731154650880610000902),(1227,1040432131183337622),(1228,1008923976489705526),(1229,3416445),(1230,123157516910649),(1232,14315123807345938333762),(1233,131957301944492),(1234,981897980947316763),(1237,104576031409769848825667615),(1238,1010262439420710375717817466898),(1240,113257550340174),(1242,3416411),(1243,4219253764885110406635521900691482),(1245,100617193595030),(1246,14832607381),(1250,321),(1251,120960977617103),(1252,842273747041992818),(1253,1040432130981970062),(1254,1040443126635159694),(1255,7896143326083057901743),(1256,8486484121853924925523),(1257,1612350795918393382),(1259,1040455773166624934),(1260,1053905541636317214),(1261,8634112118189757710366),(1262,8634112177563386011744),(1264,458800),(1265,126034464707929516676702239),(1266,8265132240304329556001),(1267,1035930179346415643),(1268,3481969),(1269,72544072590563283458965672),(1270,63227824635936),(1271,15503646887),(1272,131957301846188),(1274,1058473471284396146),(1275,986402681496395916),(1276,11409866894),(1277,1695887),(1278,3383667),(1279,16174686353),(1280,12416630957),(1281,63777848885280),(1282,127558852821175),(1283,3758489632),(1284,846820508149536170096906715158),(1285,3039543),(1288,102266795671609),(1289,371),(1291,856725237389638826925274415130),(1292,247613398103517356855681761286),(1293,145657469730894100293893100078064612884498),(1294,1693416687716180024),(1295,1693417238075727897),(1296,3416435),(1298,86447051521488350125883479),(1299,986405979695562867),(1301,15772434587),(1302,15772434575),(1303,1058466873409724530),(1304,129204025663563),(1305,544757696257672149703024877713),(1306,13651108582383788974135),(1307,486447589735653418),(1308,131953610063929),(1312,1585320401255989280),(1313,131951865233441),(1314,96218677321870),(1315,1414193508872806426),(1316,12415533088),(1317,1085494515534741673),(1318,7785554027),(1319,123615100291544634567647238),(1320,208914793455708),(1321,13872987435123136200734),(1322,21475287072),(1323,1035946125889749142),(1324,1013428127551529110),(1325,8154429267762761384050),(1326,1657386792460615728),(1327,3449191),(1328,131951059410974),(1329,13960339611),(1331,14832001054),(1334,1765467132310904838),(1335,118211594494102),(1339,132502896590993),(1340,12215058489),(1341,117279825469321911719968800),(1344,968391028141899890),(1345,53332421509152),(1346,86446239846732505211420686),(1348,7583563793),(1349,1035928531555958934),(1350,129207784661167),(1353,12618036865563303231567),(1354,10551893411576601034759),(1358,12765628834200219279389),(1360,119311374598343),(1361,122407096840658888262115334),(1363,1080993118353596618),(1364,252563344724350999822212415494),(1365,7718404188),(1367,1080957378722119729),(1369,1058472919918108847),(1370,113647882534899287434543160),(1371,117269494288329120636485649),(1374,481935743771099215),(1375,53332421525578),(1376,8855473096552094556231),(1378,14765744338),(1379,102816485294234),(1380,129207382007965),(1381,1630365194696540234),(1383,1585320400450560032),(1385,175925618794525),(1387,1040449725517127830),(1388,1012721393541574235948188950542),(1390,101167351095319),(1391,129207784562863),(1392,277331515939638287204775952418),(1398,100065222270992),(1400,1035927976699158551),(1402,14942313113000029519938),(1404,1085463728873414798),(1405,8043613682685285965914),(1406,11141234737),(1407,66194370657973198062354454),(1408,208922980810851),(1409,13577884630810639073310),(1410,103367400792108542871592982),(1411,3514711),(1413,129758144340138),(1415,123159932805150),(1417,1008927275360616481),(1418,409860003831472142),(1419,3547447),(1420,12322933991431280402446),(1422,1504280895925338182),(1423,8560329705972183711912),(1424,1657386792259280973),(1425,1666456668710273139),(1426,1532075),(1427,1630414673122517090),(1428,1058470172011749578),(1429,14021182882811786764336),(1433,120410617757883),(1434,13208332681418425622535),(1435,103371644007166285533864018),(1438,123707541291066),(1439,11437373169657520209951),(1443,15839617250),(1444,1085496717980852429),(1446,8117288054694178029595),(1447,6789226010294664552474),(1448,3911160132179753001000),(1449,777458384895053156020363075624),(1450,10201014302),(1451,1666456664415027250),(1453,1040450275608436886),(1455,113647882516860699668856888),(1456,968374537144442910),(1459,21475270688),(1461,508966136889933872),(1462,25502310492),(1464,1085494518957662409),(1465,25233760344),(1469,916177787583101432530488442964),(1470,972895730301067417),(1473,1085496717980950733),(1474,120960977551517),(1475,15100411934),(1476,127008761258150),(1478,16443408573),(1479,118211594469399),(1480,1035927981665935533),(1481,8633724794875492786192),(1484,8634112154473641828406),(1486,65288746528717261354746001),(1487,21475762217),(1488,53332153073696),(1489,136128068501605072126751667825461470355474),(1491,1932087675817869326),(1494,4243215057748501389391),(1495,47834259308566),(1498,206715904393272),(1501,114856586588197843511246864),(1503,8302025738900263403673),(1504,114363101438023),(1508,8486479672687237652682),(1509,127008023118031),(1511,1058472920455176367),(1512,53332421566544),(1514,66497598520821549844570252),(1515,15089945614031377539106),(1516,10551929453568162258958),(1517,8043744286519219970071),(1518,1085463728604979342),(1519,1044962122311000233),(1522,129206576603281),(1523,12765556771658043711519),(1524,13872987434573380386846),(1525,3357573164581626568726),(1531,126458401571015),(1534,129207784546474),(1536,12322906976431257542726),(1537,584374197137547170308611612812),(1538,12617969311018801094687),(1541,96768768688283),(1542,846779546095444138),(1546,8486322025807343861928),(1547,1040455773099507878),(1550,8375664084311025746090),(1551,101716571013289),(1552,121510666354899),(1553,842269349196808334),(1554,66196547657538609962229900),(1556,981868288160776281),(1561,534850550051491076043279876240),(1570,2028466291749516073564784185065478),(1571,121510666248348),(1573,972895731106365592),(1576,132503232192542),(1578,12987016787981905813536),(1579,1657386792527913008),(1581,7674566196924947480712),(1587,8523233530552564129959),(1588,83569393999902),(1589,1080981022584717456),(1591,11437373169657520111647),(1592,11812593830),(1593,129208119345182),(1594,65288783476248604570755208),(1597,23576488605835282576695302),(1602,13208386729564038815782),(1604,224308023345251),(1606,11812593819),(1607,1080990919329906854),(1612,1058472370632253582),(1616,968375087236792473),(1622,124806650757288),(1627,1693417239149862968),(1633,8855495622802609111210),(1635,968374535332282392),(1637,16174022686),(1640,1693410641006223415),(1641,1040432681274720431),(1645,127001244287006),(1646,62476068841212464937440357968072998946),(1647,13208332681419566997542),(1648,11437499272096421175318),(1652,8154447287659701821638),(1665,896331460222980056011221336171),(1667,1080992567254687822),(1669,113261912113209),(1674,238047958810662),(1681,7969817691493806317718),(1685,10201341985),(1699,119310837670039),(1704,8855477611151603654824),(1705,1008923976758140986),(1708,1414162721943052317),(1709,8671005662968670707854),(1712,1080987070233444441),(1713,119857236893723),(1717,129204428857489),(1720,131957167612079),(1721,175929712910368),(1722,1058472370632253585),(1724,7674638256169058181262),(1726,1966177),(1729,11745411121),(1732,126450683093025)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2451884 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e0435a867314a9 0x4cc02b88350142 0x28d202bc5ed1072 0x2f9a02fc2ad055e) (w 0x28ba0d6c2ad0556 0x2e0c46882bf07f2 0x1fba11dc4f11006 0x1c3202bc7bb00ae)) (q (w 0x1c9a130c2ad055e 0x2afc41b8a2f08fa 0xab415587bb0266 0x2b12139c5ed1072) (w 0x20dc1e887a11062 0xaac13984f3157e 0x9ce2f68839055a 0x9cc41a8437123d))) (q (q (w 0xaa42f6883904c2 0x12da02bc057055a 0x1eea139c3550116 0x284c02f41ad835a) (w 0xab4154885a80bf 0x178c36181ac8563 0xd56565883e8637 0x1b8a02fc05f1039)) (q (w 0xaa41fcc5c714be 0x15c420883d055e 0x12b6194841e8827 0x34c23480ef106d) (w 0x12de15682ab113e 0x20fc2f586f91595 0xabc15584b70987 0x178c36180571082)))) (q (q (q (w 0x284c2d444b78fde 0xab415784b703fa 0x14e43dd405f80be 0x2c1c0d688370d16) (w 0x207427885e30d86 0x1fbc209805f003a 0xaac261823d00ae 0x15e02b8841055e)) (q (w 0x76278801d0d15 0x130a02fc32d1651 0x17b4420862f09e2 0x201c15782ab0fde) (w 0xfe442041ad80ae 0x20f415782a90bda 0x262c15841ad835a 0x6b441c82b18b8e))) (q (q (w 0x1bdc1aa43f9906a 0x6b441c88a10d2a 0xabc42082a90556 0x247419688b886ab) (w 0x297c371883d06aa 0xaac15488a10d2e 0x21040d68839055e 0xdd4139435587f2)) (q (w 0x27dc3f7427388fa 0x3ac3dd873704e6 0x2b143c680d30042 0xf441aa88330652) (w 0xd560d6883907f2 0x34c53182730f75 0x271c287878d0c36 0x20e41cc81e90652))))) (q (q (q (q (w 0x7a61e88355035a 0x9ce3ad8af90fdd 0xd5406980270262 0x4c60d688390f76) (w 0x22c015877304e5 0x4cc098822d0f1a 0xd540d688390f76 0x4c60f48833123a)) (q (w 0xf44098847d1589 0x4c415888348263 0x1592098c1ad1072 0x20dc15682ab0bda) (w 0x23a40b841ad8262 0x2ebc2e8808b136a 0x201c15682ab0552 0x7a6098883700ae))) (q (q (w 0x2b2c41e84f1107d 0x1b0447c86f90dc6 0x5c434380d308d2 0xab415782ab0552) (w 0x201c10c81ad1082 0x5c6098883700ae 0x1df43dd826d0b75 0x7a441a8171014e)) (q (w 0x18ba02bc057100e 0xc6c40e417189e2 0x15e098883700ae 0x4c62a383d912f5) (w 0xb742a3844906e5 0x15e1308056835b 0x5d627883c502e9 0x15dc20682b907a9)))) (q (q (q (w 0x13c42d884e1045e 0x7a618e881b031e 0x1eb40b085770819 0x63c27882b9079a) (w 0x5d40f4831d1036 0x10ac127836284c3 0x7a413083d30b9a 0x13c43c38bfd07ee)) (q (w 0x7a60ba881b063a 0x17342a182b71139 0x21fc0e082151086 0x63c27881e90062) (w 0x5d60ba831d1036 0xafc16d83d307a9 0x63e0ba84f117fa 0x5542a1832b118d))) (q (q (w 0xf342f681e98afe 0xae45fe88b90f0e 0x2082130c4f1031e 0x15dc117853d17be) (w 0x13c42d8818f1086 0xa34297422f84c2 0x109c6478543049e 0x8bc2bf81e902aa)) (q (w 0x2ff41fb88b90f0e 0x13c40c788430572 0xc443f418f84c2 0x17b444e4031831e) (w 0xc42ac82bb03d3 0x85458f422f831e 0x702130c4f102ae 0x13c44fa826118ce)))))) (q (q (q (q (q (w 0x1e4c0ab83fc8383 0x13c40e082fb0a86 0x1a1c0ab89ea8383 0xf140d981c11176) (w 0x15d41ea82df0846 0x15640ba84f1057e 0x706117818f0062 0xc42ac82b703d1)) (q (w 0x73c43241e9831e 0x15640f481c10a1a 0xc6117818f0062 0x323c0abc1570b9d) (w 0x2d2416e8031112a 0x8bc0f482bf0382 0x281a018c4f102ea 0x13920bac1e7025e))) (q (q (w 0x3ec23b418f893a 0x11b427241c18796 0x2b1c0b041cf8796 0x6be0d7805d1846) (w 0x7a625383ef0941 0xa120d3c155034d 0xfdc5ad422f9466 0x295440c4261857e)) (q (w 0x9841e6842684e7 0x3545fe426187ee 0x1052130c4f104c2 0x34554428d8116) (w 0xc445d7843501c2 0x15c1de82eb0952 0x144417485d88553 0x17cc50c42ab8a62)))) (q (q (q (w 0x10e421988d50852 0x1f8a156c057077a 0x52e0a5815119be 0x1bb41bd861d06d5) (w 0x46a0a8c0570cc2 0x2f92157c245131e 0x60c39942b18a0e 0x19cc30482a50546)) (q (w 0x15c0218ab685d7 0x29544578bd88087 0x1ac030806885f7 0xaba030c39f028e) (w 0x1ae41783fb040e 0xc6e30f86cf1481 0x358440c81330d52 0xc6e18d811a863b))) (q (q (w 0xa1aac0570dd1 0x15c2fd400380ae 0xdce02b85fc86c7 0xad21ccc05715b1) (w 0x15c4d042b580ae 0xf6602b868087a7 0x17c21fbc0570c59 0x15c2fa43f980ae)) (q (w 0x103602b86c687fb 0x2a8a209c0570c49 0x15c368443580ae 0x129e02b8a4e8943) (w 0x337225bc0570e59 0x15c57a44c380ae 0x12fe02b84be89c3 0x1872264c0570991))))) (q (q (q (q (w 0x15c07c450d80ae 0x1ee02b807a81f3 0x1c2287c0570ffd 0x15c50d407180ae) (w 0x14c602b89948a23 0x10c21c6c0570719 0x15c1bc443180ae 0x14e602b8c7a86f3)) (q (w 0xcd229dc0570f39 0x15c33b433580ae 0xdae02b836a8a7b 0x72a2aac0570cfd) (w 0x15c0c341cb80ae 0x1f602b807c830f 0x219202bc05707b9 0x9b446143b38766))) (q (q (w 0x156651c88c287bb 0x21922b2c60d10f9 0x27ec20a45739236 0xc0e1818c208aef) (w 0x24c2256c9fb0959 0x22dc646458d8bda 0x51c034459190ca 0x1cdc0808135073e)) (q (w 0x9c01085910246 0x51e26087ca8043 0x35c3aa45a19486 0x8601084ac8b53) (w 0x3ac1948053083d 0x2bb2010c8650042 0x19cc26782a303ce 0x1fe446043298aae)))) (q (q (q (w 0x12b652a8816883f 0x11da2d8c35b0831 0xfe41e945b987a2 0x8261228a1d0412) (w 0x12f22cec59d1909 0x133a2ddc2e7066e 0x1445ee45cd8246 0x174e43285cf82e6)) (q (w 0x1efa2f8ca610541 0x10440ed45f59412 0x10460d883c509ce 0x233454985bd02ed) (w 0x196411f831082ef 0x17de02081da847f 0x8440458415011d 0xfec417820700d6))) (q (q (w 0x8460dc85e880d7 0xbc4002848100e1 0x2dc05a83f506b2 0xabc32b861712ba) (w 0x2440968453048a 0xd64002805680e3 0x2dc08d874507ea 0x4b430b860712ba)) (q (w 0xfe430840058122 0x1c03983eb0102 0x89409680b7016a 0xbbc104807a800f) (w 0xfd41ac800b0902 0x187c36c811b0e8a 0x89400386150c32 0x195c50f85df048e))))))) (q (q (q (q (q (q (w 0x24403880050e52 0x2192002c443025a 0x13c4297400784f6 0x1c60fe866680af) (w 0x1ecc3fc84d1097d 0x178c36b869b160e 0x1ce164843717a2 0x5c026803500c9)) (q (w 0x24c40f881391a56 0x149a040c123098a 0x1a7c1c7409188fa 0x2b406740b587ee) (w 0x31c22780ac816f 0x178a063c08318ea 0x243a08dc2c9174e 0x253c52a412d8452))) (q (q (w 0x12429e4139948e 0xf4a0f8c4a9011a 0xfe41b542098cea 0xd7c1b0800d05d2) (w 0x292114c0e108be 0x24a43a3804907fa 0x9162418aaa814b 0x14340a8843d07a5)) (q (w 0x9ee009878482a3 0xabe383848b0441 0x194178c04d10c9 0x5c18f803f06bf) (w 0xfae0e8886486c3 0xbb620a82ed0a8d 0x21921fac3230955 0xd7423443f783a6)))) (q (q (q (w 0xfc5ea828486bb 0x10f66c48878850b 0x6f2221cbe90f99 0x6f60ec81db0322) (w 0x1cda0f7c1ef10c9 0x1ddc4324453970a 0x21944b2877688bf 0xa2410385570c12)) (q (w 0x19a245c9310e6e 0x2ec053893d05e2 0x6401a81230916 0x296c498851707d2) (w 0x1cdc07584530042 0x122e085886488a7 0x50408480830ddd 0xbdc67484ab806a))) (q (q (w 0xafc00c806700ca 0xac1918c25063e 0x1cdc28b8123006a 0x1cdc22980eb1262) (w 0x29c5c888648647 0x24f437782970a3e 0xec4084830105ee 0xcf4012846d0106)) (q (w 0x2b1423c83cb05f2 0x16e427b844f09ca 0x2b2409185ed01d6 0x961918021093a) (w 0x41451983f31589 0x3ac012813b006a 0x961918123093a 0xcb423e81cf08e5))))) (q (q (q (q (w 0x88409385a10e0e 0x17b408080dd0246 0x940e7c135089e 0x10bc2a340258646) (w 0x1a40c9801e85f3 0x4ac3dc401f80ce 0xfcc08280d31146 0x48c05d8c4b079a)) (q (w 0x51c3e64301826a 0x2f436485630256 0x4d409183cd07e6 0x2c2017c02d005e) (w 0xbe016802f1322 0x8dc14b86ef006d 0x48c0178109020a 0xc041788135006a))) (q (q (w 0x4d400984a3006a 0xdb423683ab075e 0x2644170402f874a 0x31a01bc0a70856) (w 0x323414b80630462 0x128c04281410226 0xb401b886508da 0x2140788141004e)) (q (w 0xeac01281230946 0xbc1d2836d08da 0xde6b188a2805f 0x2ec01b849b0f35) (w 0x9401780dd0112 0x89c018876a805f 0x109c16082e107ae 0x31ac22783750fe2)))) (q (q (q (w 0x66c5574037927a 0x260c3aa89e10082 0x38c01b808b15da 0x9447a812f0eb2) (w 0xbc380813b0bda 0x27142f84063847a 0x17b403180898ff2 0x2982031c23d005e)) (q (w 0x30045b5869513c6 0x4bc3b540c78ad2 0x4bc3dc411399b6 0x96c08980c70eb2) (w 0xed41eb80311866 0x10ac21382c105c2 0x18c05d80a7127a 0x113c2f68c6b0eda))) (q (q (w 0xbc09d88f50e02 0xbe1ba80250246 0x26d44d58b0f0851 0x18e60083130d2a) (w 0x502063c2bb07ad 0x31c15f81e9010a 0x145c05389310e6e 0x18c32982610dfa)) (q (w 0x943a0828906ea 0xbdc17082c10b6e 0xed40178517014e 0x1d041ba822680c7) (w 0xbc16085b7004a 0x2d1c28e889a818f 0xd14063865304c2 0x29c0318427063e)))))) (q (q (q (q (q (w 0xbdc170802f0a2e 0x112c1d685ee80c7 0x2db2063c9310a2e 0x1824398872f161e) (w 0x16fc2d3871b13fa 0x109c13083b5040e 0x108c0ca8056828f 0x943a08289028e)) (q (w 0x31c17b82e10176 0x194a02bc02f00c6 0x1d041ba8057044e 0xb0401785b7004a) (w 0x5cc0858c7080af 0xbc0634063825a 0x51e1e68424818f 0xfbc0cacb4d1145))) (q (q (w 0x2140a38123084a 0x27840ee83ea83d3 0x89e0828027005a 0x20c05c848b06bd) (w 0xd428b8123044e 0x91c0b189310e6e 0x2c5c05d808b04c6 0x10ac28b8b7d0aae)) (q (w 0xbc06384250606 0xd40f4802500ae 0x2ec14489310e6e 0x145c02b80c716fa) (w 0xba44e9402f805e 0x74435c8163088e 0x2364112819b17ae 0x77414f86590eaa)))) (q (q (q (w 0x21942c785c100a2 0x1c1438f8a5f1162 0x21f407184dd0b8e 0x35f43ef88750f86) (w 0xc7c1ed8547087a 0x2bc1ca83a10a0e 0x145c49882890e82 0xbc1ba80250802)) (q (w 0x66c2b0876a80af 0x38c29587550cfa 0xdd409787590ed2 0x113c2a3876d11ea) (w 0xaf41c8839d017a 0x21409183970a06 0xe7c09d810106ce 0x31e0128057005e))) (q (q (w 0x1c6443287d10f95 0x1db41ba80c714c2 0x2141cb8503017a 0xe441ce812306ce) (w 0xbc1cf813b0202 0x5ec212402f80ae 0x140c02bca5905ae 0x40422780bd89ca)) (q (w 0x31e091813b1262 0x15c02285030cdd 0x746017812309ca 0x7a60cd87db10c9) (w 0x27840ee81591af1 0x56639b80c70246 0x89612d8ca11339 0x8944f0804f0815))))) (q (q (q (q (w 0x19643aa81fd0336 0x89e063813301c6 0x1f0c02587f902b1 0x1d04144802f044e) (w 0xafa0acc1d1004a 0x31c228844b0066 0x2f20acc159005e 0x145c09a803306da)) (q (w 0xbc09180c702b2 0x2f613684d08067 0x2ad423e86db0d05 0x10bc05984e516be) (w 0x1374361871f017a 0x17b409185bf0bc6 0x41414280868167 0xdb401f801f004e))) (q (q (w 0x6c2728449089a 0x211401280b3010f 0x4d4091802f0026 0x2ce01985170276) (w 0x7c0138a330209 0x94043403f807e 0x4d4091802f0066 0x2aaa043c5170276)) (q (w 0x13945a3847d0ace 0x21c27a80bd085e 0x48c28b80130166 0xbc462d4087805e) (w 0x2c645c983648167 0x2f40238bba817b 0x31e1e28864817b 0x1c043b68089017a)))) (q (q (q (w 0xfb405380b311ea 0xb0417e869b1336 0x311c3fb85e30ba2 0x17b423e827701f6) (w 0x94091844f09ca 0x13d40438033005e 0x159c27a8b468113 0x2ce26e87310482)) (q (w 0x12dc25882250bb5 0x16941dd81fd0406 0x13a42b5856d0c02 0x288437b86530f62) (w 0x90405985bf0ba2 0x10f426e871f0e62 0x943a080330b6e 0x22604380890512))) (q (q (w 0x17ba05ec5ff07b1 0x3ee192834f0aea 0x131c3fc81dd13c1 0x11a43e180d30096) (w 0x3ec32983131356 0xd42f186c3063e 0x9c25540fb9262 0xbf40acc06d00ce)) (q (w 0xed407d842b05c2 0x6c017812314ae 0x16dc01287410512 0x3740198087006a) (w 0x1b207dc9310112 0x20c0e8c0b90916 0xd5c2c44225806a 0x159c2ba887d1162)))))))) (q (q (q (q (q (q (q (w 0x2c3c1a784831306 0x5f41898653057e 0x1d041da83cd08d2 0x137438285e30d86) (w 0x89c05f80b0844f 0x34c01380670032 0x22c1128105057a 0x24c42db803501f6)) (q (w 0x6c06e802f0246 0xcc0438089004a 0x2c422784e48163 0xcc04380890036) (w 0xce01780250246 0x504377802700d1 0x562043c03501e2 0x137438f4089806a))) (q (q (w 0x10bc2cf85290bb2 0x21942df85ef03e6 0xa1c33780448163 0x48c272801b0ffa) (w 0xcc2a3802f004a 0x3ee53b8864808b 0x942a3827f0035 0x8c404341598066)) (q (w 0xf5c04280cb01e2 0x9409180a7084e 0x1144988737005e 0x2e4044408782b2) (w 0x48c04283d7084e 0x1144988737005e 0x2ec0ca802502b2 0xd41448123010e)))) (q (q (q (w 0x56402289310e6e 0x2261ff8146810f 0xafc1a789ff0af1 0x8e411880cb0112) (w 0x5c00c81c302c2 0xb403380691172 0x41410f80f1004e 0xcc012802f0246)) (q (w 0x1144988737006a 0x742043c08702b2 0x24c401a802f0246 0x11439b80870106) (w 0x1b40c880ce8113 0x183c034406d802e 0x1b40b086ef038e 0x22421582db057e))) (q (q (w 0xd4019802f0246 0x21404181591262 0x1b60228737010e 0x58415f81c51805) (w 0x19c03480170032 0x21403689e5004e 0xd40ac80870106 0x48c02287371262)) (q (w 0x9c198406d805e 0x1cdc09189e5021a 0x2c449840879262 0x114422582bf0692) (w 0x1244098801b089e 0x1144019802f010e 0x24c439b8035004a 0x24c2043c06d089e))))) (q (q (q (q (w 0x226036844f05e2 0x87c1a789ff0af5 0x1cdc01a801b04c2 0x259c12040b99262) (w 0x70c05c80b10ace 0x19c03480bf0182 0xd404380890f4e 0x114439b8931057e)) (q (w 0x48c036844f0896 0xcc285802f004a 0x113427c803e804b 0x4ec022836d0892) (w 0xbc0128517026a 0xac62d40258246 0x1e341f480191296 0x145c09180ed0b72))) (q (q (w 0xbe01289310e6e 0xac401a801b0211 0xce012812301d2 0xfe498845f0e6d) (w 0xfc015805d10c9 0xcc14a829302c2 0x3a40d98931005e 0x330a019c0250e6e)) (q (w 0x6c14a832b0bae 0xcc0428b130206 0xbc28b81230366 0x1cdc01a802501d2) (w 0x3a422f40339262 0xfe39b80251262 0x11604182930205 0x141202ecb250049)))) (q (q (q (w 0xcbc0c88507010a 0x19600b806700ca 0x21412182d7057d 0x424081803b0036) (w 0xac0328161052a 0xcc022805d007e 0x48c01780e9006a 0x24c439b8517004a)) (q (w 0x3a40d4828e805f 0xce39b8025052a 0x48c05389bb06c1 0xee28b87371262) (w 0x134201fc1f7074d 0x159c2178245133a 0x194c1fa8b0b0e82 0xec01f85650982))) (q (q (w 0xbc0918451063e 0xcc0b0801701d2 0x1cdc01289310a2e 0x3a410e802e802f) (w 0x2e72017c0250e6e 0xcc0b0802f014e 0x5c09185171262 0x145c39b80e9008a)) (q (w 0x945928123004a 0x5e39b8931006a 0x11b2017c7970bb5 0xce272810507e6) (w 0x127425180570605 0x11b2019c0330a06 0xee0a084e5010a 0x19c00d80290439)))))) (q (q (q (q (q (w 0x136c281801900ae 0xb5421380a70076 0x48c07480350066 0x6600b844f004a) (w 0x8c0b0899310c9 0x41c08282950526 0xe7c1b3813b010a 0x8e091850309ca)) (q (w 0x884140812714cd 0x8c06e81350202 0x8e00b802500ae 0xdb409a822f0275) (w 0x8c227844909b2 0x402011c0170246 0x8c0748a63073e 0x2192011c017004a))) (q (q (w 0x4bc3fc40299156 0x7f4499403395da 0x2ec019803b89aa 0x24f45be808b007f) (w 0x4ec227802505ee 0x79c01b4057802e 0xcc01d89e10116 0x1db4380813b0176)) (q (w 0x15c15f887311ea 0x136c01185ed18d6 0x348a01bc025002e 0xa540b08037014e) (w 0xafc1a380450212 0x48c26d8c6b00ae 0x9407485ed0046 0xde00b813b089e)))) (q (q (q (w 0xfb404580a7007d 0x63c272801b050e 0x48c09d844f006e 0x9407480170046) (w 0xde35788648047 0x8c00c80130256 0x198a00cc017004a 0x6406e81cf055e)) (q (w 0x10842164017802e 0x132c2f440198856 0x119a011c4a10b12 0x176401183870dba) (w 0x266c382871f04ca 0x10dc2e884dd11b2 0x961b186408047 0x120411481510621))) (q (q (w 0x178c220865d0d36 0x1f9442888e506fe 0xee44b8915110a 0x219201fc049094d) (w 0x7b443240459846 0x176071831a80af 0x178c2548b070b61 0x6bc43240658cc2)) (q (w 0x1a60b6886480cf 0x31141b98c890455 0x20e669886480db 0x198442587d90b75) (w 0x12a400680650dda 0x178c58384170622 0x2160b78864801b 0x2c1c424800d0831))))) (q (q (q (q (w 0x21e2006c5e311fe 0x36006884f00ca 0xdaa043c12d10c9 0x25d4173827d0cea) (w 0x178c3768661160e 0x1ef45d687c08113 0x2192058c7bf0f92 0x231443340b9982a)) (q (w 0x27c1fc87f2817f 0x1b643398627023e 0xe04366835901be 0x1f4c40883150eae) (w 0xea46a840c19012 0x40e6a988ea81e3 0x10c404c809f06e5 0x22604482a90e96))) (q (q (w 0x1d82082c1ed0345 0x1802083c7c1083a 0x27643e087cb077a 0x97415141098f7e) (w 0x25bc26e8669099e 0x244272410d8ba2 0x25d45d7842f021e 0xef42f18b070246)) (q (w 0x4c628184e48123 0x4e409ac0150f31 0x16fc315414188e2 0x203c4b58088828f) (w 0xef42e88a210f6a 0x1aa415480be8113 0x13ec3da80890142 0x178c2e886071442)))) (q (q (q (w 0x243a044c08f077a 0x14ac0114151837a 0x5260a483068047 0x23c40289990181) (w 0x28406488088183 0x3621b800c8193 0x13bc0bb83550dbd 0x5420accb2109ce)) (q (w 0x103a096c173025a 0x4b20a8c65d06ae 0xc4408e808b0082 0x133a0b7c5e30c0e) (w 0x29544b541778302 0x6462ab86730303 0x181c08e848302a1 0x295440741518bc6))) (q (q (w 0x6440d1c151032b 0x155c33985d1136a 0x10bc09e41a982ee 0x6a452a880c827b) (w 0x5de2ab867302ee 0x90438781b9026d 0x38c4d58469061e 0x23c3a08289077a)) (q (w 0x16042858177002e 0x17444cd89b512de 0x92c11a413790ca 0x2e2416f84f104c2) (w 0x13c40b9852303f2 0xc4c03c83f882ef 0x6a6408881707a6 0x6be09b84f10789))))))) (q (q (q (q (q (q (w 0x72425a834b1579 0x120c5208827105a 0x2fc07180e112da 0x6cc0b781a28367) (w 0x17444da8137035e 0x155c33985e312ba 0xd5c5e8413790ca 0x29b412341a3916a)) (q (w 0x1f7c4ce83fd13c2 0x2844c18a950346 0x155c58b80e30176 0x181c2e889b50b5a) (w 0x5c04785e3160e 0x74c0cd87548347 0x142c0f981a302e6 0xa2443280e30b1a))) (q (q (w 0x255c4064137826e 0x155c267867314aa 0x4de09b87410347 0xb320d7c81116a1) (w 0x8cc46981bd8116 0x4de2f68136838b 0x25bc5f582670e5d 0x24aa0e7c7470c42)) (q (w 0x6f40e741d183e6 0x98404741bd81c6 0x27b20e7c08b0142 0x7b63c18c2904da) (w 0x22c0d885f708d5 0x2bec495890f03ba 0x3cc0e241f782e6 0x10fc30f899b030e)))) (q (q (q (w 0x261c334866b088a 0x1e0c0f6826d0546 0x5cc3b885bf03ee 0x1d020e2c82310d2) (w 0x10414641ed8bda 0x87e0b7886483ef 0x89e09b8225934a 0x354a0dec1bd10c9)) (q (w 0x38c05f88eb179e 0x17b4113886502de 0x38c08180be845f 0x40e0b9816f13ae) (w 0x2192118c2f9011d 0x8bc27b82270206 0x295440441038bda 0x8be50884d0844f))) (q (q (w 0x7de04681f71629 0x8d62a3842f045e 0x89c11a85ed0111 0x142c08185570ce6) (w 0x26dc1b84103826e 0x8de0968864846b 0x207c0de8d0b1185 0x21544e54239826e)) (q (w 0xb74432805380a6 0xa9a122c2390487 0x91e0b986731b06 0x92e4128d531481) (w 0x96c12386d90bda 0x40c12288650a46 0xd042cf4245837a 0x774294846f02d2))))) (q (q (q (q (w 0xa9c2ef844b063e 0x1433988bf0ef6 0x290439286d90da6 0x1ebc3ea8827085e) (w 0x2faa002c8051422 0xf3453c8ad70116 0x2f2c1c9846f063e 0x151c16e80050a8e)) (q (w 0x1612282390206 0x23c412848304bd 0x40e12288050bda 0x2faa0b4c721101d) (w 0x5a411cc2630142 0x40c122808f0bda 0x16644954005800a 0x21940e284f712aa))) (q (q (w 0x14e16e80528207 0x1a9404c83c905a5 0x12341e980430cea 0x9340e483850712) (w 0x21a43ee88671246 0x187c029808f0bda 0xa8c35a86d90cd2 0x148c3b0825b048e)) (q (w 0x40c411850b0b9e 0x1409b8865108e 0x14e31d880c8087 0x16da002c0050086) (w 0x174c2c640438bda 0x40e09b80050086 0x23c14480bf028d 0x7b42f68133002e)))) (q (q (q (w 0x51e00281030176 0x1440f981f50249 0xe8409185d710ca 0x10c0a3810301ba) (w 0x16002858d026e 0x1a6c432822902dd 0xdfc47285e30cba 0x207c412882f0207)) (q (w 0x4de41188270faa 0x29c0a3c1731135 0x2e846148865011e 0x21c4433837f11ca) (w 0x1409b81bd108e 0x7161bf8a82826f 0x7b640f8825105e 0x38c2f186c302a1))) (q (q (w 0x54409c880882a3 0x1409b81ed01c6 0x54409c880e82a3 0x4dc00281ed01c6) (w 0x3c209bc13700a6 0x7c443285a509ce 0x54610f80e1047a 0x21940788b23132d)) (q (w 0x16fc5b381510116 0x155c2e886731442 0x6f400287d5103e 0x7b650888c282a3) (w 0x38c4518011055d 0x4de09b815103da 0x5462ab867312b1 0x23a09bc1370345)))))) (q (q (q (q (q (w 0x161c21784370a8e 0x7ce0208b1483e3 0x20644178a3900d6 0x1ae0a88137000a) (w 0x7dc50885871049 0x142c0448547085e 0x1ac0a8813706a2 0x98c11885868113)) (q (w 0x21c4433880d02ba 0x54409b80050112 0x106c18486b48113 0xb0404783bd0142) (w 0xe7c0288371035a 0x284443281750eb2 0x544044806b100a 0xef40a041f5826e))) (q (q (w 0x219402881ad011e 0x1ac0fa80e30652 0x1ae0448151026e 0x19ea0a0c17510e1) (w 0x1d8402881ad17b6 0x203413188650282 0x544044806b1046 0x2c02035c005026e)) (q (w 0x22626e870f0e62 0x214c43888f70926 0x1ac00b808f000a 0xd8c1658974826f) (w 0x16b427586df06aa 0x16fc161870f0dfe 0x178c3138b070d86 0x209c3ea881f0aae)))) (q (q (q (w 0x3c4273870e8283 0x23c00281f590ca 0x16920fbc06b002e 0x258c2738afb01b6) (w 0x16fc432817301e2 0x23d43c185d11442 0x5c095800503ee 0x38c45140db80d6)) (q (w 0x50600b808f0282 0x208c114c2630d65 0x36c05d80a10282 0x5c047850b026e) (w 0x7d404740db80d6 0x1444904137802e 0x195c432830d160e 0x28435f8ce108d2))) (q (q (w 0xef409b80bb133a 0xa243a08931017e 0x5c099808f000a 0x18209bc0db00d6) (w 0x1db43c78141809e 0x5043bd41f58246 0x282c4af42318eb2 0x5c047803319c2)) (q (w 0x4c2122c0bb040e 0x8d41b8842f05b2 0x2194122839f00a2 0x28401c823101c6) (w 0x48c1de81f70176 0x4ac093812f011e 0x36c1a8806b002e 0x5043c14039826e))))) (q (q (q (q (w 0x4dc01c866311ea 0x1ac091812b01b6 0x2c5402082ec8073 0xfec10f855880d7) (w 0xd8c32640db800a 0x5c44324131841e 0x1f540818824826f 0x40e11281bd104e)) (q (w 0x219405380630ec1 0x2e84614843b011e 0x219c159884711ca 0x71441240638206) (w 0x6a44d5803a8207 0x98421387b1076a 0xf8c5678ba1011e 0x23943a58c55085e))) (q (q (w 0x2c5402480e306fe 0x1374367808d0116 0x1bdc07385e30d86 0x36c03181030ba2) (w 0x14e201dc0050072 0x2340ba8009012e 0x342c40f87d9162a 0x36c031803b1012)) (q (w 0x140318053000a 0x13b4372403b81b6 0xc4c03c83730dc2 0x7b458a8049095a) (w 0x1bdc2ab86730f62 0x19cc0d182270ba2 0xec01881510aae 0xee01c850b01b6)))) (q (q (q (w 0x18e0028039026d 0x14420a82ed0151 0x13c456f803a812f 0x26642c340db8072) (w 0x36c4324103901e 0x68e0a881ec81b7 0x10bc02e808b0aed 0x23a02ec87d0a8e)) (q (w 0x1443e805d063a 0x68c07181510076 0x1ae0358a7880bb 0x219404b81750ec5) (w 0x151c217806b0b0e 0x23404c851080d7 0x9ac40887d3102e 0x236071826304d2))) (q (q (w 0x23c04682390205 0x54401d805d00d6 0x6b202ec1a301b6 0x234461406b83e6) (w 0x68c02e806b011e 0xee0a8803b01b6 0x14a02ec15d011d 0x219201dc1510076)) (q (w 0x153c27380538c5e 0x174418985690dee 0xa244178031105a 0xec01c8005103e) (w 0x10439f875480d7 0xc4c4d588650616 0x5c0478853112e 0x2362f186c301c6))))))))) (q (q (q (q (q (q (q (q (w 0x1d540cd804d1395 0x293204bc0e30226 0x1b945cf87550b0a 0x155c33980e30e02) (w 0x14b206dc5d10dee 0xb401a80ab10b2 0x7644e5812d0216 0x42e026810382e6)) (q (w 0x48c285809701b6 0x1ac09b808d002e 0x1401d803901ba 0x42c432406b90ca) (w 0x48c03588f5011b 0xec01c80dd002e 0x31bc0b1863c80d7 0xc44ce8557162e))) (q (q (w 0x5c04780bb0072 0x139c60b40318076 0x31bc18981631596 0x207c508882f105a) (w 0x155c58b808f0176 0x1400b85d10dee 0xec099806b0062 0x1d540ee81d4812f)) (q (w 0x38c2ab86730542 0x31bc0b188650082 0x25c071898304c6 0x2c5c04780bb0142) (w 0xec03580170aae 0x196c0cd8518812f 0x21940ee81e103a6 0x58c1508b9f149a)))) (q (q (q (w 0x21bc438826318de 0x155c3398b17012e 0x142c03580bb0062 0x4cc00b808f000a) (w 0x14408140318076 0x10e4219838c80d7 0x1ae0358864812f 0x36e00b81231262)) (q (w 0xc401d803901ba 0x4b603587588207 0x7f42da817b132d 0x293432c85bd10ca) (w 0x4bc47a876b01c6 0x40c0fa812d00d6 0x5c091800500c6 0x4ac097803901ba))) (q (q (w 0x14e2002c0310076 0x2c5c1028c6f0016 0x26744c1855709aa 0x4cc14480bf0fbe) (w 0x23c05d80a1025e 0x1440304063802e 0x31ba081c7590ef6 0x23d401980e307ca)) (q (w 0x19cc04780bb0142 0xce00b8557162e 0x18416c8035003d 0xcc1cf805106e2) (w 0x4bc06e81230206 0xd4400280630256 0x219401c803b0062 0x1040d889ca800b))))) (q (q (q (q (w 0x21940a3808b0952 0xddc2478464803f 0xce2758b7a8063 0x17942f38b670b25) (w 0x188430f899b0cd2 0xe6508860a806b 0x4f201dc01f104a 0x178c33086270d36)) (q (w 0x282c10040638aae 0x2b22081c6390b86 0x30421582db07d2 0x24bc4bb808b0f32) (w 0x1d5c0ef81e3006a 0x151400287d30746 0x16fc01d801f0b02 0x6dc2708102806b))) (q (q (w 0x13f40c282f3029a 0x135c4a889ed1406 0x16fc01a820704c6 0x151401d84cf0a16) (w 0x4e408c867a806b 0xec01a831504c6 0x4344044035803e 0x7c2a280351096)) (q (w 0x266c0c340358076 0x30633583e305e6 0x1dbc4f68a0309ae 0x11c2df820714aa) (w 0x21243b1880f133a 0x115c01d803510ea 0x7b201ac01f000a 0x1a9c019403b803e)))) (q (q (q (w 0x138415a84370dbe 0xc4567848d0342 0x266c45f895d16da 0x19ac336867113fa) (w 0xce2df88110cd2 0x60c32281bb0a91 0xcc5b382a50546 0x142c40887d30b7e)) (q (w 0x1322019c54508ae 0x27422084fd06e6 0x135c50180df029a 0x4e44a8867b13da) (w 0xcc10382630b7e 0x7c01a80550076 0x12f2019c0050b02 0x2743898441091e))) (q (q (w 0x19ec4fe89ed1406 0x26c433482070272 0x1f6411388091a16 0x7c01d80331096) (w 0x280c06b80c08067 0x4e452a89ed09ae 0x21d4407899d0b7e 0x115c00f803b0066)) (q (w 0x1f4c29d4033800a 0x17ba01ac2630baa 0x3c443240338066 0x2760bb886480ab) (w 0x30641280330072 0x5c400e8d530cc1 0x304417837f10ca 0x760198005104a)))))) (q (q (q (q (q (w 0x192060c0330139 0x304078c0c9086e 0xcc002823b011e 0x30401981368183) (w 0x79402485308183 0x40e26784a903c2 0x30434580f1011d 0x30601984f1000a)) (q (w 0xcc432817701cd 0x73c08140f18182 0x3c443e8137101e 0x7406087df10ea) (w 0x824169401d8066 0x7241da82ef066e 0x25744b885df049a 0x16f42e4898d117e))) (q (q (w 0x261c334866d0ce2 0x30621b850b0546 0x23c060809d1a15 0x27642580050476) (w 0x93c4fa8a2b0609 0x306278826108fe 0x74424809d026d 0x1a2c02e40f18066)) (q (w 0x27442980f11012 0xcc278801d1092 0x84002401d800a 0x17b400ec01d0067) (w 0x35c045831080bb 0x3d416d82210856 0x27600284e3093a 0x7840f282690535)))) (q (q (q (w 0x206426784a50eaa 0x88406b81391022 0x142a28ac901e3 0x17400e803b013a) (w 0x284114403b803e 0x23c0f680f10022 0x151400f805d0076 0x86c1ea4011803a)) (q (w 0x17c2788499154e 0x1400e80c100ba 0xc4200fc01109e2 0xee31d879901ae) (w 0xec02ec63b0029 0x1a2c04780c903da 0x14008801f09e2 0x460028021003a))) (q (q (w 0x24c400ec1d110c9 0xb94287401f8022 0x2b2439b847d07d2 0x1cdc002801f10fa) (w 0x4409988750fbe 0x267405086b2803f 0x23c00f803b8176 0x4409980170512)) (q (w 0x17e5468864803f 0x7e00f800509e2 0x2b2204ec2030985 0x440938221093a) (w 0x652008c01f000a 0x137433486cf0392 0xae45b8871c803f 0x326211889a8183))))) (q (q (q (q (w 0x7e449d80d308ee 0x2732078c4f702de 0x212423a830d163a 0x3c406982c10192) (w 0x21940b781f902e6 0x1a6c002827f09ee 0x7e2064c0110bc6 0x13dc064886505be)) (q (w 0x13dc00280c10022 0x18a060c27f0022 0x1f4c17a40638702 0xa8c5b385c51022) (w 0x18c064c5bf14aa 0x133c26e87310cd2 0x160411384ad032a 0x4406084dd0cd2))) (q (q (w 0x2e841c080c880c7 0x133c26e87310cd2 0x23c11384ad032a 0x30426e866900c6) (w 0x152031c0110b02 0x18c00880c189ee 0xf8c01a82a28193 0x19a45678c5511ca)) (q (w 0x156426e87310d9e 0xd4685860a806b 0x32426e8669032a 0xec047403580c6) (w 0x15201dc0170512 0x24c4099803b003a 0xcc00884f7006a 0xd606d87368067)))) (q (q (q (w 0x19a406b823f15a5 0x234498403b89ba 0x54409180170e6e 0x182a01cc03900c7) (w 0x1442064c06f04c6 0x13243e9826b094e 0x26404f82a316ce 0x2dcc032837b0142)) (q (w 0x19a438f8227095a 0x18c00f8ba109ba 0x324008808f086e 0x18c01980050072) (w 0x14ca00fc06301ce 0x6742e2856d0b7a 0x1604150817f0c8a 0x4cc43a87df025e))) (q (q (w 0x1bdc26e87310cd2 0x13540ff81fd0ba2 0x171c3018c6f0142 0x2ec00b808f0512) (w 0x18cc000816a8073 0x7945eb85f90d56 0x178c58389e103c2 0x31bc01c887d0003)) (q (w 0x171c26a860303fe 0x2843ef8875133a 0x194c2db81330176 0x7c00b808f0512) (w 0x1422b850b00c6 0x219200fc0330022 0x8400f40338a46 0xfc188401f800a))))))) (q (q (q (q (q (q (w 0x17b400f40398952 0xfe00884f700aa 0x125c0ce868902a5 0x146437883e70b96) (w 0x139c5cf8a4d0db6 0x44c3ac87530eca 0x115c085862f0eda 0x37407980170246)) (q (w 0x174437b84dd0cd2 0x17b4262812f10ca 0x1400f8151007e 0x18e0f6803f8022) (w 0x1f4c11180770a21 0xec6ac84d31022 0x133c46b818301ae 0x18242f186071186))) (q (q (w 0x18c02e803b8aae 0x4426e8669095a 0x2c9a02ec03f003e 0x34c370847909da) (w 0x305a01cc3110072 0x171c301812902c6 0x2ec13184f7011e 0x10bc1404063802e)) (q (w 0x1acc3ac877b045e 0x98c110849d00c6 0x28409781270256 0xfc05d8017011e) (w 0x14008801f00ba 0x11544b983f480c7 0x1dec236818f0736 0x19609184570eb2)))) (q (q (q (w 0x1c043b687650001 0x150a000c017011e 0xed429285b502ae 0x9d436b8c050582) (w 0x4236818f085e 0x31bc0b1806503fe 0x2c1c301814f03fa 0x56c2f185c709aa)) (q (w 0x4bc05084570a16 0x12742f682630256 0x23c05d806301ba 0x7c02e8123002e) (w 0x14010803f000a 0x1640088668003 0x17e200fcba1011d 0xfe07180f910d2))) (q (q (w 0x58c3a18a4904ad 0x297c00c82c113a6 0x179200cc0410b8e 0x9ac342405d8d0a) (w 0xa8c5b385e50fa6 0x133c2df8a550062 0x19a42c0804b044e 0x151426e87310d9e)) (q (w 0x9ac57040318002 0x133c5b385e70bca 0x18e3ef85bf0546 0x137433487310062) (w 0x1162018c5810a8a 0x9ac24781bb0fba 0x2d9c39385e50962 0x19a42df84cf0546))))) (q (q (q (q (w 0x902032c4dd0e62 0x194193855b0ace 0x1374398854509ea 0x19a439880630002) (w 0xc42c0854509ba 0x23a031cd7d0063 0x1e140fe80659942 0x9a41368b530986)) (q (w 0x18240f283e304b6 0x1c1c461880f0e3e 0x135c26e8557099e 0x16fc37a852b0a92) (w 0x1f7c43a887910fa 0x15140188063104a 0x15b42a840318002 0x9ac02e4063833a))) (q (q (w 0x230c398848f04d2 0x1f9426e84cf0e4e 0x1f4c15580bc80bb 0x17145cc88151022) (w 0x1234131826904d6 0x1c7c3988a5f091e 0x171c39388c300ba 0x160402585bf09ba)) (q (w 0xcd202ec0010062 0xaaa064c8970fca 0x130444988f309d2 0x123c24681bb0192) (w 0x16fc5b387270bca 0x297c26782a30306 0x171c334871f0e62 0xc4000805d09ba)))) (q (q (q (w 0x1bc41ef80bc80bb 0x2d9c15585c50306 0x297c37b88c30e0e 0x1bac334871f0e62) (w 0x13742e385d1099e 0x1f7c43a88790b7e 0xc402e89dd10f6 0x1762f680318002)) (q (w 0x6dc004820b0049 0x134c4bb8d59029a 0x18242f186070b52 0x58c12840258aae) (w 0xb041da89d30e26 0x23c0538b7d084e 0x15bc2b8815306aa 0x96c508898504d6))) (q (q (w 0x1c5c2ed854916ce 0x10bc334871f14be 0x1bd426e85c70a56 0x209c3ea882b105e) (w 0xd5404740bd8b7e 0x1e2c00988cd02a6 0x192009c78f0eea 0x2d4c2ec81fd06aa)) (q (w 0x224c3f1858302a6 0x1162064c1bb09fe 0x130c03240db8fce 0x2d4c45283e303fa) (w 0x32406d852b119a 0x1c7c0128221002a 0x155c30485c714be 0x9a4131825b0306)))))) (q (q (q (q (q (w 0x1c1c19d84ff1186 0x137439885e50376 0x23ca012c4cf0b7e 0x13a437582ab07be) (w 0x4c01285691126 0x179427f833b0376 0x297c0c1826904da 0x230c383871f0e62)) (q (w 0x16fc26e85c7099e 0x402e8031017a 0xed413f84768027 0x9606985bf0dd6) (w 0x1f2018c5ed10f1 0x2d3a02ec11b0232 0xd4429c406584b6 0x10441da835c817b))) (q (q (w 0x178c361804114ae 0x1aaa064c5c714be 0x76a06dc3c706e6 0x6c41e2804d0c9e) (w 0x14ac432863f0eb2 0x12c05f85ed07f6 0x13742e3870514be 0x11b4083404d9056)) (q (w 0x50c2f684e507f6 0x2fc0538a81089e 0x230c136804b0f06 0xd4400d804d01c6) (w 0x35ac3ac404d8466 0x281c0ba81dd10ca 0x3c600c80a7130a 0x17b407acd7110c9)))) (q (q (q (w 0x1344d2804b017e 0x2194064811c809b 0x178c18886070116 0x3261a8882b1046) (w 0x324032c0651185 0x3260008013009a 0x209408e80f11679 0x207c2f1804b0c0e)) (q (w 0x324032804d1056 0x1360098001009a 0x29543aa826b035d 0x15140f684cf0546) (w 0x64426e866916ce 0x14ac0ac404d809a 0xb242f683fb0e9a 0x209c41588230496))) (q (q (w 0x137438f87050d9e 0x171c52f85e3160e 0x4c45a940c9811e 0x21a403e826b013e) (w 0x37c26782a310da 0x15140a580c901c6 0x171c52f808f0026 0x19a45b385570c12)) (q (w 0x8f4000804d09ba 0x3c60208c988193 0x10d40a981e5099d 0x23c078811f013e) (w 0x19a45b385e30c0e 0x40e26e87d5104e 0xfec08181e1099d 0x1b3c411824b0bda))))) (q (q (q (q (w 0x504083410389ba 0x2fc2f6814307f6 0x9b43c1810b8096 0x269408180e30546) (w 0x137433482330192 0x2192064c001009a 0x171c52f82c90822 0x178c303811d0082)) (q (w 0x40c078881e8207 0x178c303811d1056 0x1340648065011e 0x59c03d40c98002) (w 0x28443548c6f167e 0x4c000882b100a 0x1d5404c82d080f7 0x25ac40883110cb2))) (q (q (w 0x133c1518a5504d6 0x180c5b380c900f6 0x178c2e386690c0e 0x4c026808f09ba) (w 0x7840f2819e809b 0xfec2b48c57146e 0x20ac41381b30bda 0x2d9c38286cf105a)) (q (w 0x32641184dd0cd2 0x21941ba8d030eb1 0x315c2c481dd03ce 0x17b41fd85690a56) (w 0x3244d2804b017e 0x1374382882d1056 0x11a424380da8193 0x1b0c18984bb00f2)))) (q (q (q (w 0x178c303811d0012 0x6441740798622 0x207c02588250bda 0xc4408e808b00f2) (w 0x174430386f70192 0x20ac411882d0bc6 0x4c02680010faa 0x3fc08340198802)) (q (w 0x50c06580cf07f6 0x1e6119844f0bda 0x1e405f893710c9 0x96c1368783014e) (w 0x6403280e31186 0xdcc1bc8b3c8033 0xedc08d804900f3 0x1f5441386510626))) (q (q (w 0xc340d540c981c2 0x79c0cf87590aa6 0x315c43281e103ca 0x26942f683fb0ad2) (w 0x208c41387050192 0x32626e866916ce 0x209c32883b700f1 0x79c05e40798faa)) (q (w 0x17b4417856918ae 0x26404f8079103e 0x92c0648311023a 0x1f544158823105a) (w 0x137438286cf011e 0xfea03cc5e30c0e 0x2fc01f85ed03c2 0x60c03e804b013e)))))))) (q (q (q (q (q (w 0x2d9c3ee886d099e 0x38c26e86690546 0xfc08589a4807f 0x8cc071826d0f06) (w 0x19426e86690546 0x23c2e886f700f2 0x13400980010032 0x203201fc1ed0033)) (q (w 0x1dc0048539014a 0x196408e823f029e 0x2bc0c087a50622 0x100401f82a314f2) (w 0x19a425685e30c0e 0x2600c804d09ba 0x5a201fcb6700f5 0x604354880d002a))) (q (q (w 0x24047803f0076 0x19a43038603095a 0x6426e85e30b8e 0x26144614009809a) (w 0x29ea00cc22d014e 0x27c23c83f908fa 0x17403e830d00ea 0x1374398866908ae)) (q (w 0x8440f403b81a6 0x34c00c808f0076 0x1f5441380130012 0xb8200cc0011056) (w 0xf44537842d0042 0x40c6ad881e8077 0xec04780411056 0x178c303811d0116)))) (q (q (q (w 0x340c40f403b8622 0x1641ba83790eb2 0x19f42e481dd17ae 0x15a4295854918ae) (w 0x12c41285ed105e 0x47401d882d10ca 0x181c37b8b670032 0x178c2e886690e0a)) (q (w 0x209c004801309ba 0x66000882b0faa 0x29c02583dd04f5 0x21e201dc0d3045a) (w 0x297c0a5807d001a 0x12c424400d8b8e 0x54c49b8874807f 0x83c33c81b710ca))) (q (q (w 0x27c00183630c96 0x8f40a5800d0116 0x171c52f84cf0306 0xfc461826904b6) (w 0x23c06f84570042 0x51444940038076 0x1f4440803116a6 0x155c30488c30306)) (q (w 0x362e38a5f0296 0xc628084ff0bc9 0x8f40068add16a5 0x96c2ab86090306) (w 0x127401c400d9186 0x115c03e89e71126 0xe62e38a5f0296 0x8542fc81b502c1))))) (q (q (q (q (w 0x95c12a80f902da 0x3401c808b013e 0x115c0a588650bda 0x297c267818301be) (w 0x96c2e886f70b8e 0xc426288c304d2 0xe6a006c4dd0e62 0x1d7423684e5098e)) (q (w 0x11dc42983cf083a 0x1dfc24e85ed0286 0x3401080398f3e 0x230c0ee826d0006) (w 0x35c01d808f099e 0x24009800101a6 0xc432440038032 0x1cc41348077036e))) (q (q (w 0xc4432c87550306 0x8f426784dd1186 0xe00980190006 0x2954037400d83da) (w 0xb3a00cc4dd0cd2 0xe641da84c905ce 0x2bfc23e811908ee 0x39c4cc81c91742)) (q (w 0x1d3c52a87d3002a 0x1b3c33480d301ae 0xc42f18b070c0e 0x6404784dd0e62) (w 0x4c0048003001a 0x9a403b82d08007 0x8fc32c87550622 0x60c39880310006)))) (w 0x3426784dd1186 0x38026 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,15503671327),(1,12482510879),(2,70730425570698803507068954),(3,15975673064592767385655),(8,129208119935007),(10,123707273224246),(11,1761313),(13,995415378846400626),(14,132506654793873),(15,117654254387232),(16,1794255),(17,34155954870289454655094817),(18,120404241563675),(20,102816552271987),(23,14021219025408796532792),(24,3113061),(25,1085494516138827890),(26,1040454673117929505),(27,102814068252702),(28,37388979739238453244992762903638802456),(30,69822255308818908762226718),(33,132504976212001),(34,102815948292238),(37,15436537953),(41,131956899332279),(42,8855477611151805046899),(43,16174686381),(45,7969808679346279465096),(47,15772434651),(48,68009715026031669142495374),(49,1630361895557357613),(51,129205166882958),(52,12282306727),(53,69823362221554121445712017),(54,267897818497450872452845131512372643123698294908403718),(56,15385098018414928486426),(57,450641307718793706416621871159),(64,1085463728805912609),(65,127005942538418),(66,15503532199),(67,127005875413142),(68,1058409691824742487),(70,8523359632990122778769),(71,1753174),(72,557135886064202096774431907871),(73,1540278906819698713),(74,117659959230487),(75,247617025360659108903355252752),(78,511803955987787242144331805778092742737954),(88,69521278372140892583297054),(89,15772467315),(90,277328795487568756363026300944),(91,65289890294415920855195784),(92,1035927981665894568),(93,12214255649),(95,8265123232001669980187),(96,8855491124699466227827),(97,103916265455784),(98,1441947),(99,1925346),(102,534855084556336815274632355976),(104,481935193209544730),(106,1925291),(110,10469916705),(114,15839617226),(115,123157516910624),(122,16108052687),(123,104580127140965141401460814),(125,16174629009),(128,10470162465),(130,8892366574258851537069),(132,70730204191705493173559326),(134,4243228573493239406624),(139,62129655119904),(141,463918595677175822),(142,1288047087694594062),(144,1288046537603203086),(146,596757828733772546724802691217),(148,93698613726890970654892070),(154,123707272380444),(157,10201727009),(160,8301967166263631487121),(164,554652754386361290527830343824),(165,1612415116274950179),(168,15503646752),(169,14905419600110310195234),(175,126458871078942),(176,12081004712),(178,3837319131933054533654),(181,1324114368224616454),(190,50583642456090),(195,940869190163984139301906087964),(196,127006882013353),(199,8302021240248908120221),(203,9529860139),(204,508954591950872609),(210,113811266068653),(211,8671005642625155195053),(220,1414190210337841178),(223,851283145722814619),(224,8486488680436583743642),(229,940945662838718714923733876770),(235,69823841746828046554751146),(244,132505043869739),(247,11879653521),(248,8523328069305595527200),(253,126457730261174),(262,11289668611578937106450),(264,14020939676883748233242),(265,72844680538322124993282214),(267,102816485367922),(268,102816619585650),(270,842273197286178931),(272,1277980),(277,13208332681419567013961),(280,557135586452495638440284717072),(281,981886983817388059),(283,127005875159182),(289,127008023109815),(297,12550799505),(300,12618523262569463603279),(311,7505070978810781986970028349177906),(313,1441283834368622624),(317,118207701319704),(321,131953946189936),(332,96768767614991),(333,3911160132179417456680),(341,13873563895874768879689),(342,3858483555697685082973386129193243811514564614),(346,1805998431794724936),(351,14228750536),(354,131957099700254),(373,1072090532096612891803812970528),(376,1187983),(381,391843406298734606),(392,17594266632214),(395,32040223946947669793529928),(396,1486246157188956235),(400,4243165518152532975671),(412,12986944725439192760337),(415,12765664862997775097882),(417,1085495068377850032),(422,12322888959833724805134),(425,131953543487632),(426,1824012830639841356),(436,103915862720668),(439,134155586125875),(441,224852409729030),(446,1035907085977788447),(453,103915862761628),(454,247617025176164644919093821456),(473,12617998490),(480,284756435391235138336973930502),(487,120410819158130),(489,1747451636638908488),(492,1837523629186318408),(502,8486484176836486152307),(504,129208053096635),(507,11812552870),(508,213857293451270),(510,216056316706822),(513,8486475169637500330190),(516,129205167079578),(517,11409670193),(518,247617025508246573941046968348),(519,1558296054712582170),(521,34156176172663297475412002),(523,1540279456911474710),(524,1540279456911376406),(525,1540278906820018198),(527,8264961050737434165278),(542,126458870415393),(545,13873032533791706906654),(558,1941596),(560,13577312604388730839117),(564,1558295504352788506),(566,123709286916241),(578,32342344752912628957028366),(586,842273747646120104),(591,117661637206171),(592,4317047079934143823906),(596,17594266599438),(600,7785422939),(601,12214075422),(604,70730646931632084994351118),(605,12765628834750780792858),(608,7718445163),(615,393248),(616,7718240312),(618,30790016974870),(622,413),(623,8892317028064202793105),(631,194621209395299),(633,15705358563),(634,15436898419),(635,15705333875),(637,1666451723256750181),(644,824257699667894444),(647,508961739648860194),(649,245138424829987260424484356114),(650,132506923163803),(651,15033630753),(653,4169428079254035374094),(656,132503232192687),(659,517964540790104090),(669,114852233016967814426599458),(671,13893066928),(672,7785349176),(676,950380),(682,63145794518833428764421496058298138658),(683,432),(697,129205166981262),(702,130307833176253),(703,131957301805228),(710,16174415905),(712,1269792),(714,132503433502889),(715,1085494518957351078),(718,517972787999858726),(725,108203104115611853010952271),(726,856757880895007686586643243027),(727,124808731189362),(729,134155586650226),(731,123159127375905),(736,113652604369893078814294049),(739,420),(742,1318960),(744,416),(753,428),(757,424),(760,1441283831818027038),(761,1504253408134668358),(762,846820508149572248923583791126),(769,3449143),(771,3514655),(772,3547451),(792,113811198918822),(797,450592),(799,1657386792259280913),(802,277328793864097631546246447120),(804,282280554095039643588122443794),(808,3948067152569081397327),(809,128657893703713),(812,3959832602),(813,526977238139502632),(815,1017933376915914866),(817,119857237147681),(825,3547457),(828,3959832618),(830,62129588469840),(844,103366643867762),(845,3514703),(848,247615514129579597174357114886),(861,1080992568865276009),(865,3514715),(875,396364600662482975),(877,7584178268),(885,63779392733266),(888,1630361895557636173),(890,63779258556504),(891,3416427),(899,942172),(900,801703412009492506),(901,3691380768),(903,63228496011351),(904,508965587066945553),(905,203417369329714),(906,8265127745504016564378),(907,3449203),(908,62129588273200),(919,1414180314733232159),(922,8486466158589753508040),(923,15033663521),(928,123159932780577),(938,3959767066),(950,131951059927073),(963,1062978720179241074),(968,1504317188130594886),(977,1396163716932059167),(1000,129758144356527),(1016,1013428126947156118),(1020,12214280222),(1057,124259109585010),(1067,7261682063566961941832633420562511),(1073,343),(1074,174),(1095,12765664862997775466522),(1101,837770147146154099),(1106,196819561537571),(1108,108207716328610267585101854),(1110,79172689879056),(1113,62129319903288),(1115,1450016),(1117,124256894992498),(1118,846820508149126327687409426454),(1121,458784),(1126,1693417239149863000),(1127,8486484160886587252763),(1132,6980042808),(1137,1040428282691272873),(1141,53332421574688),(1144,1080943081916342302),(1146,119856431841313),(1148,3481959),(1149,123159664853081),(1150,11812552846),(1151,463919145969901590),(1152,1540347076876484630),(1153,11812520078),(1154,8597218666330316988586),(1157,1099002566443196530),(1163,176475307655206),(1164,129758144512043),(1170,131951059271710),(1171,101167352135703),(1174,8338770595064497520754),(1176,15033565217),(1178,1013423728900579470),(1181,100617059360865),(1184,203417369460786),(1185,1053928081825964123),(1187,129758144102575),(1195,15503646769),(1198,3514721),(1199,111833681743350910123655184),(1200,3481935),(1212,13651572462491592441886),(1217,17044175241230),(1220,986406527706718322),(1229,3416445),(1233,131957301944492),(1234,981897980947316763),(1237,104576031409769848825667615),(1238,1010262439420710375717817466898),(1240,113257550340174),(1242,3416411),(1245,100617193595030),(1246,14832607381),(1252,842273747041992818),(1255,7896143326083057901743),(1256,8486484121853924925523),(1257,1612350795918393382),(1259,1040455773166624934),(1261,8634112118189757710366),(1262,8634112177563386011744),(1264,458800),(1267,1035930179346415643),(1268,3481969),(1271,15503646887),(1272,131957301846188),(1276,11409866894),(1277,1695887),(1278,3383667),(1279,16174686353),(1280,12416630957),(1281,63777848885280),(1282,127558852821175),(1291,856725237389638826925274415130),(1296,3416435),(1298,86447051521488350125883479),(1299,986405979695562867),(1301,15772434587),(1302,15772434575),(1304,129204025663563),(1314,96218677321870),(1317,1085494515534741673),(1318,7785554027),(1320,208914793455708),(1321,13872987435123136200734),(1322,21475287072),(1323,1035946125889749142),(1326,1657386792460615728),(1327,3449191),(1328,131951059410974),(1340,12215058489),(1346,86446239846732505211420686),(1348,7583563793),(1349,1035928531555958934),(1353,12618036865563303231567),(1354,10551893411576601034759),(1358,12765628834200219279389),(1360,119311374598343),(1365,7718404188),(1369,1058472919918108847),(1376,8855473096552094556231),(1379,102816485294234),(1380,129207382007965),(1400,1035927976699158551),(1406,11141234737),(1409,13577884630810639073310),(1410,103367400792108542871592982),(1411,3514711),(1415,123159932805150),(1419,3547447),(1424,1657386792259280973),(1426,1532075),(1429,14021182882811786764336),(1433,120410617757883),(1434,13208332681418425622535),(1435,103371644007166285533864018),(1450,10201014302),(1451,1666456664415027250),(1455,113647882516860699668856888),(1456,968374537144442910),(1459,21475270688),(1475,15100411934),(1476,127008761258150),(1478,16443408573),(1479,118211594469399),(1487,21475762217),(1488,53332153073696),(1489,136128068501605072126751667825461470355474),(1494,4243215057748501389391),(1495,47834259308566),(1498,206715904393272),(1503,8302025738900263403673),(1504,114363101438023),(1508,8486479672687237652682),(1515,15089945614031377539106),(1516,10551929453568162258958),(1517,8043744286519219970071),(1518,1085463728604979342),(1531,126458401571015),(1541,96768768688283),(1542,846779546095444138),(1550,8375664084311025746090),(1551,101716571013289),(1576,132503232192542),(1579,1657386792527913008),(1588,83569393999902),(1591,11437373169657520111647),(1592,11812593830),(1593,129208119345182),(1622,124806650757288),(1627,1693417239149862968),(1635,968374535332282392),(1637,16174022686),(1640,1693410641006223415),(1665,896331460222980056011221336171),(1667,1080992567254687822),(1674,238047958810662),(1699,119310837670039),(1721,175929712910368),(1722,1058472370632253585),(1726,1966177)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2451884 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x16b4582809f0559 0x1a6c3038bad0592 0x262f186c3160e 0x3649880171ae9) (w 0x16dc00689dd0e1d 0x1f7c000843d0012 0x5c047813310ea 0x3600187410006)) (q (w 0x10cc4678b05030d 0x43c4d288bd0872 0x1cc40998127011e 0x13ec2f18b0709ba) (w 0x4e00b85c70e2e 0x26ac44885bf0111 0x23c415886d13a2 0xc00b85e30d86))) (q (q (w 0x10cc29d40198002 0x1bd465b84390077 0x242f688710b7e 0x1c7c047814b0032) (w 0x13ec52f84dd0e62 0x3400b85c70e2e 0x272004c0010006 0x1c4c2438549173e)) (q (w 0xef429388530b7e 0x207c42387d90086 0x19a404780130012 0x171c38b84dd0e3e) (w 0x260008003002e 0x4ac09781230461 0x15bc04b40138466 0x16fc2f286f50b82)))) (q (q (q (w 0x662f688710a56 0x23c467801301c6 0x1c140068133025e 0x13ec26e87310e3e) (w 0x5c00085c70e2e 0x4e00483510006 0xe7c4478bc10121 0x5c047837d10da)) (q (w 0xe7c5e484e4807f 0x10e00b81230276 0x1db4456852b0b81 0x17b439a8375073e) (w 0x5c0918043177e 0x223c23e830d025e 0x1c1400b808f0a4e 0x178c36184dd0e3e))) (q (q (w 0xd44009803f0032 0x1b0c38b84fb0012 0x171c382871f0e62 0x5c04784dd0bc6) (w 0xc099812f0002 0x28c42f44009801a 0x10e4350400d881e 0x46c08a804911fe)) (q (w 0x4e00b808f08d2 0x2a4c5d784391745 0x1224243801308b6 0x1b0c3038b070b5a) (w 0x5c04782c90bc6 0x6400680048033 0x1f7c3a087550336 0x1b0c26e873110ea))))) (q (q (q (q (w 0x1609988490bc6 0x12ec18985f30025 0x4e00b808f0592 0x1b7c1fc84ef1669) (w 0xd54202812107a6 0x1d5201fc4070872 0x10f4002893103d2 0x1a8400589d28087)) (q (w 0x101c21c84050242 0x178414f8c568017 0x19f2024c8cd1166 0x12421c803f071a) (w 0x103c1ef83bf0912 0x4bc00b808f08d2 0x137438f87050266 0x297c2f186c30c0e))) (q (q (w 0x194a01fc52b0b8e 0xc5a006c6db001a 0x12421c838d0cfa 0xfc0068489090e) (w 0x21f429587550336 0x1b0c00283510086 0x178c382871f0e62 0x4bc00b808f09ba)) (q (w 0x421e87410012 0x2fc43a87df104a 0x23a002c0030266 0xba006c0170332) (w 0x162a017c2690b96 0x23642ec829f0bc2 0xbc2aa84390a6a 0x7f43848489090e)))) (q (q (q (w 0x1c7c39886090e5e 0x155c44986690e0a 0x21b42f688cf09ba 0x23c41588810fc6) (w 0xc0048001002e 0x118c20d403f800a 0x2692021c2c90236 0x44407180430462)) (q (w 0x4bc0478123021e 0x1400480dd0256 0x5c2f18b07007e 0x1b41a640438006) (w 0x4c47f8115013e 0x178c361869b0296 0x23c1df85c714be 0x1c4397404d802e))) (q (q (w 0x1f9c444801900b3 0x18242e88853105e 0xfc02185ed0aae 0x660018009000a) (w 0x23c590800b0099 0x181c26e8705002e 0x171c52f852b114a 0x178c361840f02fa)) (q (w 0x2c02c881e8017 0x10c2ab86090ba2 0x40018009007e 0xbc2aa400b8032) (w 0x122424380490872 0x1c14334808f0016 0x229426e87310e3e 0x297c01f80190a56)))))) (q (q (q (q (q (w 0xc400180170b8e 0x1db2005c4dd0e62 0x23c0918a250282 0x192200cc0dd002e) (w 0xbc16384390dae 0x2e7c397850f0422 0x19a40be83bf0462 0x182426e87310e3e)) (q (w 0x297c29588a50aae 0x17842e0404d8b8e 0x12421c838d0b12 0x48c0268489090e) (w 0x4cc095812f011e 0x5c26e871f0e0a 0x64018852b06a2 0x37402185ed0016))) (q (q (w 0x1cc401f80050012 0xc2f1860709ba 0x143c219840c8017 0x23c0068b2111fe) (w 0x14ac26e8705002e 0x640a089a48033 0x4cc0938123021e 0x4ac3c188690fba)) (q (w 0x10341f180488033 0x1c140068b210a1e 0x10e29584dd0e3e 0x484542808b1515) (w 0x211c030804100a2 0x6432c81fd0086 0x17b447a878310e2 0x2c41187dd10d2)))) (q (q (q (w 0x5c09185e30c0e 0x4cc09581270002 0x14001800901ba 0x842db4005807e) (w 0x10cc19980b48013 0x23fc1a6811b0872 0x1a6c00b808f0086 0x43c08880090bc6)) (q (w 0x115c21e87df10ea 0x2e09781270266 0x2a5420d84390781 0x194a00cc2c911fe) (w 0x46c186854b0abe 0xcec2b38019022a 0x13d42df87070bca 0x13743988017011e))) (q (q (w 0x10f42f18b070c0e 0xdcc4d6403f8336 0x181c54a841b00fe 0x15341154049960e) (w 0x1a443518319071e 0xd3408d833306e6 0x12408a809f0132 0x23c1648043007e)) (q (w 0x1a6c093812f002e 0x10f42e38a5f0bc6 0x196409988750fbe 0x209400580090eaa) (w 0xc00084570266 0x240423b4009800a 0x5c04780d3021e 0x942b885128017))))) (q (q (q (q (w 0x2e7c01785e50016 0x213c44980df093a 0x23c41585ed13ce 0x1cc438f8669000a) (w 0x5c2f18b0709ba 0x16fc00480010006 0x10bc1ba818e8017 0x23c09188ff069a)) (q (w 0x10cc0c34025802e 0x212c42986f50872 0x43c088800b004a 0x1cc422b8133011e) (w 0x5c2f1869b09ba 0x2409382210bda 0x2e2df80050006 0x1d542b389191121))) (q (q (w 0x20ac44985e50982 0x242f684dd0e62 0x2c2df800109ea 0x3401d86f4804b) (w 0x1cc438f882f16be 0x171c52f814b09ba 0x225a01dc017011e 0x4542ae811b0a96)) (q (w 0xcec2b3819b0032 0x1c1c2f287550086 0x23c0a5803b0062 0x137439884570266) (w 0x297c2f18b070c0e 0x49c2f680170b8e 0x13d400280030012 0x9400585bf0002)))) (q (q (q (w 0x10e421984128017 0x32dc37a854904d2 0x2c42987d9173e 0x19a404785bf004a) (w 0x17b400b84dd0e3e 0x63a005c0030012 0xf3c20b846d085e 0x34c0878477076a)) (q (w 0x127400b808f0246 0x29740dc829a8033 0xd6c20582a11656 0x1c1409080490082) (w 0x155c30485e30c0e 0x1c7c398802f173e 0x66c32c84dd0cd2 0x78415040258eaa))) (q (q (w 0x26412a864904b6 0x940458af10142 0xbc00c865903fa 0xdf44278893173e) (w 0x23c41588810fc6 0x1cc438f866908ae 0x5c2f18b0709ba 0x49c11085ed0002)) (q (w 0x24002800b0006 0x63c3c884728003 0x106420d842f076a 0x10bc12c4019893a) (w 0xdd4186818f08e6 0x6408a834d0236 0x5c04781230592 0x12742f18b070d36))))))) (q (q (q (q (q (q (w 0x315c5648d068033 0x3ac01c402590a6 0x400c802503ba 0x1374382812b0016) (w 0x49c110849d0bda 0x8400280030012 0x26244324001800a 0x7840cb82ea8007)) (q (w 0x5c011808e800b 0x12a414c82488013 0x28aa005c5c70c06 0x11cc23c83b516ae) (w 0x7344324019865a 0x960f588648047 0x2192018c9cf10c9 0x238c4324039948a))) (q (q (w 0xfe60688648077 0x2192024cc0b10c9 0x31c4432404d983e 0x1664a3886480a3) (w 0x219202ecd0310c9 0x14544324061983a 0x1b62ca886480cb 0x2192037c4df10c9)) (q (w 0x292c4324071920a 0x1de0df886480eb 0x219203cc50910c9 0x2acc432407b8426) (w 0x1fe318886480fb 0x2192044c52110c9 0x2f7443240918fa2 0x2660eb8864812f)))) (q (q (q (w 0x219201ec03d10c9 0x414432409d9276 0x2960928864813f 0x2192057c1a510c9) (w 0x20443240b5834e 0x2e00588648103 0x2205ec017011d 0x1cac2ee40098f66)) (q (w 0x244614007800e 0x280c19080bc8013 0x24205fc7c1161e 0x19ac4cd85e90ace) (w 0x25a048c7f90546 0x24c4040804f02f2 0x1f0c0108b0f0122 0x167a010c0010f9a))) (q (q (w 0x1cc1ba84cb08ba 0x2a4c294854107c2 0x2f40ee8cd1086e 0x230c4f0871f160e) (w 0x843de84dd0bc6 0x1f243fc80090f9a 0x26000823d0f86 0x8611e80010965)) (q (w 0xbc25084610aa9 0x1c7c0f2850f14a6 0x10e44f4899b0cd2 0x174426e89e10866) (w 0x1ecc29588b30bd6 0x2e1c039c7c90f8a 0x8405e823d0ff2 0x27e2004c0010012))))) (q (q (q (q (w 0x1f14086408182c6 0x2400885450f72 0x5ac1fe86348123 0x28c04d85370252) (w 0x155c26a88d9162e 0x16fc05f4097840e 0x288420387128137 0x2f42e884d5012e)) (q (w 0x81c3d9823d0ff2 0x4428587cd0f72 0x62048c0910012 0x19a450189fd08fa) (w 0x1fe42df809b14aa 0x1a00cc207047a 0x24c421b89ff0b7e 0x1fe43e18019017a))) (q (q (w 0x443dc85ed047a 0x31ca003c0910012 0x1e00380090022 0x16c500818b02c1) (w 0x43dc4009819e 0x6604082488023 0xd541ec853511b1 0x54c1f3865b0de2)) (q (w 0x142c0f08a4d17ae 0xa845cf802f14a2 0x1f2c3d987c500e6 0x8f400087f90f9a) (w 0x19a42e8899b0dee 0x8405e84dd0e3e 0x11f4287402f800e 0x19e4273836e80b7)))) (q (q (q (w 0x172c322819d00c6 0x61426885dd0b7a 0x160409f8cd1086e 0x174437b84dd0e3e) (w 0x1f141508ccb017a 0x443fc87cb0f66 0x13743348001047a 0x1e0108007005e)) (q (w 0x460008d7d0f85 0x4003815f0f6d 0x1c03e87b68043 0x1eda017c0210002) (w 0x1c01784f700aa 0xf2017c0210002 0x2e840f888f104b6 0x1f343e18243011e))) (q (q (w 0x4010802f0f6e 0x2bc03c402f800e 0x1c01a80ba807b 0x1eda010c02f0042) (w 0x172017c0070002 0x1bdc49281dd06ea 0x14ac26782c50cfa 0x1f2c3e487cd0ba2)) (q (w 0x2c0a01ac0f50002 0x1763e6852b14c2 0x2fdc172805b09c9 0xe7c027893505c6) (w 0x1f1426e870500ba 0x43e487cd0f66 0x3d401a8123002e 0x13c48140218042)))))) (q (q (q (q (q (w 0xb1408b81dd14c2 0xbc4f780010f9a 0x2ea01ac0f50042 0x84003803500fa) (w 0xb145308b2a80b7 0x1c14398806b0be2 0x13743e680dd0ce6 0x48c00080c10aae)) (q (w 0x1c01a80bb002e 0xba010c05b0042 0x401acccb0096 0x15c01e405b8042) (w 0xf6010806d02c2 0x18e017807d00b5 0x2e24028859b0061 0x18c27b8a0513ae))) (q (q (w 0xbc02d89ef0042 0x8dc13880aa8063 0x90c01989fb007a 0x16c01780210062) (w 0xc627a805e8043 0x1f2c2ce81631135 0x1f343e4852b0062 0x25e2019c02f0002)) (q (w 0x3c16482ad0416 0x17d404788a90162 0x1ecc01987c107da 0x174451089b50f8a) (w 0x2c1c2f588f912c2 0x1ee43e487bd0bc6 0x110a007c0010042 0x23c019ccc704da)))) (q (q (q (w 0x1ef401887cb0b56 0x1f2426e871f0f9a 0xbc2f588f90002 0x17d201ec00f0042) (w 0x3c045803d0066 0x13742f1871f160e 0x3e01780010042 0x16ac4d88d070a91)) (q (w 0x1f22017c5eb11f2 0x1426740338002 0x1f143dc800705e2 0x27a431f87510aae) (w 0x1ef43e685eb0a56 0xcc00780210002 0x1c0a887b6800b 0x72a002c0050002))) (q (q (w 0x266c334829f090e 0x34039850f13d2 0x10c2f585d109ba 0x1ecc05e80dd01e6) (w 0x1f2401087bd0f8a 0x2cc007c4c50002 0x3a019c0050022 0x1f2c2f588f90b56)) (q (w 0x1ef400280bd0066 0x4400087c90042 0x1c4ab80ba801f 0x168c1dc81ca8023) (w 0x15427380110b7e 0x1c05d87b3017a 0x1c1433487bd001a 0x171c38b84dd0e62))))) (q (q (q (q (w 0x4010800f18e6 0x23406e400d800a 0x1c05d81230182 0x3c0068005002e) (w 0x3438887ca800b 0x1ef40028a610ea2 0x43e680010042 0x360008035000b)) (q (w 0x1edc04e89ff00a1 0x1f0c00280070002 0x3e00280010bda 0x29c0438c5100a1) (w 0x1c3db89ef000a 0x17b43e18381003e 0x3c3a880210f7a 0x460068001000a))) (q (q (w 0x25746658c690671 0x445aa82a30ce2 0x1d4401087bd000a 0x12007c001001e) (w 0x14006858d003a 0x3c00380010f6e 0x2002c2790003 0x2c94000400787e2)) (q (w 0x1aec1318bb4801b 0x3e26e871f102e 0x2008c21d0001 0xa4c000401d842e) (w 0x860778000803f 0x2019c0ed0001 0xa2c000403581d2 0x10e1478000807b)))) (q (q (q (w 0x832028c2910001 0x8640004005800a 0x16e14a800080ab 0x202fc53f0001) (w 0xa400040639666 0xfe01f80008053 0x2035c5730001 0x12540004045808a)) (q (w 0x1ce485800080db 0x203cc92d0001 0x94c000406180c2 0x2061d9800080fb) (w 0x2043c6990001 0x1024000408d9392 0x25e14180008123 0x203bc0770001))) (q (q (w 0xdc000407b80f6 0x26e0fd8000806f 0x204cc0990001 0x27c00040a3958e) (w 0x60338000813f 0x1d5a01cc03902c1 0xe2033c8191512 0x135201cc0a3008a)) (q (w 0x10dc59b404584c6 0x22dc02440ab811e 0x1da008c00d0022 0x1de01e8051116e) (w 0x2ac17f80090f09 0x218c2cf80fd0126 0x15f415f84af083e 0xed41e7847d0686)))))))) (q (q (q (q (q (q (w 0x23c056806308f2 0x63404d80030056 0x12401f88fd00e2 0x74044816107ee) (w 0x34003801100ee 0x24c2003c5ef013e 0x2628b873700de 0x1a01fc9ff0149)) (q (w 0x232003c5ef0012 0xc601080d50062 0x2740fe89dd1281 0x1c5c006805107ee) (w 0x22ea031c0310b8e 0x18a037c05500f2 0xc4279806f116e 0x8400385ef0012))) (q (q (w 0x262608272800f 0xc6423885710e1 0x18e27a83bd1456 0x23ac25886731ae5) (w 0x1c31d880d0aae 0x3ec498406f81ce 0x1c62f780d500de 0x27c01f893100dd)) (q (w 0x4a01fc0710bde 0x1334088814b10ea 0x46c34d86c311f2 0xc4c2f185eb0dae) (w 0x16dc32880370592 0x194c21e87411262 0xfc03780bd0176 0x17ba009c00700e2)))) (q (q (q (w 0x354059808d00ca 0x15ac555403f8026 0x1432582b50912 0x169415583bb0786) (w 0x8f42df8b670dd6 0x137438f85570ce6 0x171c38b85eb11f2 0x21ec433887510f2)) (q (w 0x1c3c05e400593ba 0x12c43389dd000a 0x160098007007e 0x1cc4218b8d010d) (w 0xfc279800500aa 0x16c0b040058026 0x55405c4007803e 0x11e424e829d0716))) (q (q (w 0x14405180390056 0x4e002800d0102 0x3a00fcb8d0b65 0x2cc26e86690012) (w 0x4d2004c0050bda 0x4745ec8bdb01b2 0x178c303808f0952 0xb84259800b171e)) (q (w 0x26c02c857f056e 0x7f405a8369002a 0x16bc00080410086 0x340288013018e) (w 0x1392005c009000a 0x2a422781430806 0x12ca00dc01b14ae 0x5400d808f05f6))))) (q (q (q (q (w 0x2c011838b00fe 0x402080c70b5e 0x10c0288013000a 0x2022004c009001a) (w 0x5440b8799153a 0x26c0028a55101a 0x178c36184dd0cd2 0x17b400980090966)) (q (w 0x6341fb4009800a 0x354024400b8326 0x262c880088037 0x2ea00fc01f0079) (w 0x1f32011c1fd008a 0x1ef401b87510a36 0x17b401180a115e2 0x4048809b0082))) (q (q (w 0x2405d80bd000a 0xf601a80dc8047 0x8e01180b30012 0x8840808127006d) (w 0xd6c427403f8066 0x3c57e802f0e32 0x2b040208c6f02c6 0x2845d7898304c6)) (q (w 0x17b401f8a1700c6 0x2c5c47c802901a6 0x178c2ab85eb0d86 0x2ec05e8017000a) (w 0x3e011809b0012 0xbe3e4803700b9 0xbc32f81fd0f45 0x155c26e8b170e0a)))) (q (q (q (w 0x5c00285ed0026 0x13cc00480bb017a 0x62009c00f0046 0x10432f81fd005a) (w 0x1c1401780a11306 0xcc2ab84dd162e 0x4c06980dd0bda 0x2ec01184f3001e)) (q (w 0x140048017017a 0x1f2408487bc8013 0x223c1898942801f 0x13d451640138a4e) (w 0x3540048001011a 0x37445b801a8003 0x451584f5006a 0x6600680508003))) (q (q (w 0x6e00689fb0071 0x1a417e80070199 0x113c3f8825705c2 0x96c136827b014e) (w 0x70400680431186 0x2400284c5002e 0x289c0158038800f 0x6c003800d011a)) (q (w 0x257c3af40078012 0x11c1c184b88047 0x9ec05383ec805b 0x23400b88c304da) (w 0x7bc012806c8067 0xb4011807d004b 0x3c02881fd04de 0x2342e387170066)))))) (q (q (q (q (q (w 0x142628007001a 0x2404b80010036 0x1644003c0050bda 0x249200dc007007e) (w 0x23f4020804f023a 0x178c30384cf03ba 0x8e006800701a6 0x1c0118017093d)) (q (w 0x2d8400740238012 0x3c4938310801f 0x155c33982a304b6 0x6c011800701a6) (w 0x1a007c0090002 0xbc0938221006a 0x426e8705001e 0x6e2df89da801f))) (q (q (w 0x3dc00980d110c1 0xd411083ed0062 0x34c188808b0042 0x17ac47c85e30d86) (w 0x7f400d8023000e 0x1c4a009c001001e 0x5c05e803f00c6 0x3c0fe80230026)) (q (w 0x17ac2e388f90e2e 0x210c00f4007800e 0x13cc004800700aa 0x142f6800d0002) (w 0x155c68a80668003 0x1f40b1801903fa 0x3402181c307ee 0xda43858014800b)))) (q (q (q (w 0x58401d81dd0bde 0x10c00c801d000a 0x16000800d0052 0x62409d8aa1016d) (w 0x134005807f03de 0x16c0b080850076 0x14091801701ba 0x34014801d0086)) (q (w 0x592002c0010032 0x14a453c809511f6 0xed44de83430292 0x11e438a808f015a) (w 0xe061800308f6 0x203a003c91714a9 0x205c404880d090a 0xac00184b3000e))) (q (q (w 0x8840b180fb00be 0x16c1fb878701ba 0x2240fe8041038e 0x28c028803902c2) (w 0x17b400680750086 0xe00080050052 0x843314005818a 0x34c01a8221067e)) (q (w 0xc2f186c3017a 0x22dc00240078022 0xe0038003007a 0x27c44d185cd09c9) (w 0x351c01580e50bde 0x70c65689bb0312 0x941a981dd0086 0x35404c807f07ee))))) (q (q (w 0x27bc02984f700d6 0x1ac01380010006 0xc02989ef09ee 0x3404c40058002) (w 0xc029800500aa 0x1842cb40058002 0xfdc03d80570106 0xc00289ef001a)) (w 0x2 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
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
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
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
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1963 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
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
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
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
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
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
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  intro h23 h30 h31 h32 h55 h59 h60 h61 h62 h67 h69 h73 h79 h95 h96 h97 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u5 := (R u69 Z194 69)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u124 := (R u60 Z3071 60)
  have u126 := (R u62 Z3177 62)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2451884 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4030 u23 23),(R u1 Z9 1),(R u1 Z9 1)⟩,Z1239,Z2170,Z3331⟩,⟨⟨(R Z484 u2 2),Z4141,(R Z484 u2 2),(R Z484 u2 2)⟩,(R (R Z1473 u31 31) u61 61),Z2331,Z3641⟩,⟨Z716,(R u98 Z1837 98),(R u34 (R u18 Z2561 18) 34),Z3816⟩,⟨(R u18 Z973 18),Z2020,Z2859,Z3929⟩⟩,⟨⟨⟨(R u69 (R u65 Z225 65) 69),Z4054,(R u69 (R u65 Z225 65) 69),(R u69 (R u65 Z225 65) 69)⟩,Z1288,Z2205,Z3462⟩,⟨Z531,(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64),Z2364,Z3691⟩,⟨(R Z750 u31 31),Z1886,(R (R Z2642 u119 119) u123 123),Z3859⟩,⟨(R (R Z1046 u5 5) u23 23),Z2047,Z2912,Z3950⟩⟩,⟨⟨⟨Z300,Z4095,Z300,Z300⟩,Z1349,(R u60 Z2240 60),Z3524⟩,⟨Z606,Z1746,(R u63 Z2401 63),Z3738⟩,⟨Z814,(R u98 Z1937 98),(R Z2697 u124 124),Z3881⟩,⟨(R u82 Z1109 82),Z2080,(R u60 Z2968 60),(R Z3971 u79 79)⟩⟩,⟨⟨⟨Z392,Z4119,Z392,Z392⟩,(R u32 Z1400 32),Z2287,Z3594⟩,⟨Z631,(R (R Z1795 u67 67) u97 97),(R u128 Z2480 128),Z3774⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R Z1982 u55 55),(R (R Z2750 u119 119) u125 125),Z3908⟩,⟨(R u32 Z1197 32),(R u34 Z2125 34),(R u62 Z3194 62),Z4002⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4038,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1251,Z2175,Z3339⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z4145,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,(R Z1494 u95 95),(R u62 Z2337 62),Z3654⟩,⟨Z721,(R u98 Z1841 98),(R u98 (R u82 Z2587 82) 98),Z3828⟩,⟨(R u82 Z997 82),Z2029,(R (R Z2880 u55 55) u64 64),Z3933⟩⟩,⟨⟨⟨(R u69 (R u65 Z232 65) 69),Z4058,(R u69 (R u65 Z232 65) 69),(R u69 (R u65 Z232 65) 69)⟩,(R u82 Z1316 82),(R Z2220 u123 123),Z3488⟩,⟨(R (R (R Z559 u67 67) u73 73) u79 79),(R u34 (R u1 Z1663 1) 34),(R Z2378 u126 126),Z3704⟩,⟨Z781,(R u69 Z1893 69),Z2647,Z3863⟩,⟨(R u69 Z1057 69),Z2054,(R (R Z2938 u59 59) u61 61),Z3954⟩⟩,⟨⟨⟨Z318,Z4105,Z318,Z318⟩,(R (R Z1367 u31 31) u59 59),Z2250,Z3553⟩,⟨Z613,Z1763,Z2448,Z3747⟩,⟨(R (R Z827 u79 79) u96 96),(R u98 Z1948 98),Z2707,Z3885⟩,⟨(R u82 Z1121 82),Z2089,(R u62 (R u60 Z2977 60) 62),(R Z3975 u79 79)⟩⟩,⟨⟨⟨Z403,Z4125,Z403,Z403⟩,(R u60 (R u32 Z1407 32) 60),(R Z2300 u61 61),Z3614⟩,⟨(R u69 Z652 69),(R u34 Z1801 34),Z2499,Z3789⟩,⟨(R Z938 u23 23),Z1991,(R u62 Z2755 62),Z3912⟩,⟨(R Z1205 u23 23),(R u34 Z2135 34),(R (R u62 (R (R Z3201 u30 30) u61 61) 62) u64 64),Z4011⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4042,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1260,Z2183,Z3412⟩,⟨⟨Z518,Z4153,Z518,Z518⟩,(R (R Z1499 u95 95) u125 125),(R u62 Z2345 62),Z3670⟩,⟨Z726,Z1860,(R (R Z2615 u55 55) u59 59),Z3832⟩,⟨(R u82 Z1007 82),Z2039,(R u128 Z2896 128),Z3937⟩⟩,⟨⟨⟨(R u69 (R u65 Z239 65) 69),Z4062,(R u69 (R u65 Z239 65) 69),(R u69 (R u65 Z239 65) 69)⟩,(R u82 Z1325 82),Z2224,Z3496⟩,⟨Z571,(R u34 Z1714 34),(R u63 Z2385 63),Z3719⟩,⟨Z786,Z1905,(R u60 Z2655 60),Z3873⟩,⟨(R u69 Z1065 69),Z2060,(R (R Z2959 u123 123) u125 125),Z3958⟩⟩,⟨⟨⟨Z336,Z4109,Z336,Z336⟩,(R Z1388 u95 95),Z2258,Z3572⟩,⟨Z617,Z1768,(R Z2458 u64 64),Z3759⟩,⟨(R u18 (R u1 Z840 1) 18),Z1958,(R (R Z2722 u55 55) u61 61),(R Z3897 u79 79)⟩,⟨(R Z1176 u95 95),Z2102,(R u60 Z3085 60),(R Z3981 u23 23)⟩⟩,⟨⟨⟨(R u1 Z411 1),Z4129,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1423,Z2320,Z3618⟩,⟨(R (R Z667 u73 73) u79 79),(R u34 Z1812 34),Z2525,Z3794⟩,⟨Z952,(R (R Z2009 u111 111) u119 119),(R u62 Z2768 62),Z3918⟩,⟨Z1215,(R u98 Z2151 98),Z3317,(R Z4022 u23 23)⟩⟩⟩,⟨⟨⟨⟨Z185,Z4046,Z185,Z185⟩,Z1274,(R Z2195 u59 59),Z3439⟩,⟨⟨Z525,Z4159,Z525,Z525⟩,(R (R Z1549 u96 96) u126 126),Z2356,Z3684⟩,⟨Z735,(R Z1877 u5 5),Z2623,Z3839⟩,⟨(R u82 Z1012 82),Z2043,(R u128 Z2903 128),Z3944⟩⟩,⟨⟨⟨(R u69 Z277 69),Z4085,(R u69 Z277 69),(R u69 Z277 69)⟩,(R u82 Z1332 82),(R u60 Z2231 60),Z3505⟩,⟨Z593,(R u98 Z1736 98),(R u63 Z2394 63),Z3732⟩,⟨(R u32 Z793 32),(R u34 Z1918 34),Z2670,Z3877⟩,⟨(R u18 Z1083 18),Z2067,(R Z2963 u125 125),(R Z3965 u79 79)⟩⟩,⟨⟨⟨Z363,Z4115,Z363,Z363⟩,(R (R Z1393 u95 95) u123 123),Z2278,Z3579⟩,⟨Z622,Z1778,(R u128 Z2473 128),Z3764⟩,⟨(R u82 Z909 82),Z1963,Z2736,Z3902⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R Z2116 u73 73) u97 97),(R (R u60 (R Z3092 u59 59) 60) u64 64),Z3993⟩⟩,⟨⟨⟨(R u1 Z421 1),Z4135,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1447,(R (R Z2326 u111 111) u125 125),Z3633⟩,⟨(R Z695 u30 30),(R u98 Z1827 98),Z2541,Z3806⟩,⟨(R (R Z967 u67 67) u81 81),Z2014,(R Z2800 u126 126),Z3923⟩,⟨(R Z1230 u96 96),(R u98 Z2160 98),Z3323,(R Z4026 u23 23)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),(R Z4031 u23 23),(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,Z1242,Z2171,Z3333⟩,⟨⟨Z497,Z4142,Z497,Z497⟩,Z1479,(R u62 Z2332 62),Z3642⟩,⟨Z718,(R u98 Z1838 98),(R u98 (R u82 Z2577 82) 98),Z3823⟩,⟨(R u18 Z981 18),Z2021,Z2872,Z3930⟩⟩,⟨⟨⟨(R u69 (R u65 Z226 65) 69),Z4055,(R u69 (R u65 Z226 65) 69),(R u69 (R u65 Z226 65) 69)⟩,(R u18 Z1290 18),Z2211,Z3463⟩,⟨Z532,(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64),Z2368,Z3696⟩,⟨Z777,(R u69 Z1887 69),(R Z2644 u123 123),Z3860⟩,⟨Z1051,Z2051,(R (R Z2933 u59 59) u61 61),Z3951⟩⟩,⟨⟨⟨Z305,Z4097,Z305,Z305⟩,(R (R Z1363 u31 31) u59 59),(R u60 Z2242 60),Z3525⟩,⟨Z607,Z1751,(R u63 Z2402 63),Z3739⟩,⟨Z816,(R u98 Z1942 98),(R Z2699 u124 124),Z3882⟩,⟨(R u82 Z1113 82),Z2083,(R u60 Z2969 60),(R Z3972 u79 79)⟩⟩,⟨⟨⟨Z398,Z4120,Z398,Z398⟩,(R u60 (R u32 Z1401 32) 60),Z2294,Z3595⟩,⟨Z634,(R (R Z1796 u67 67) u97 97),(R u128 Z2481 128),Z3784⟩,⟨Z917,(R Z1983 u55 55),(R Z2751 u125 125),Z3909⟩,⟨(R u32 Z1199 32),(R u34 Z2128 34),(R (R u62 (R Z3198 u61 61) 62) u64 64),Z4005⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4039,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1254,Z2177,Z3341⟩,⟨⟨Z512,Z4146,Z512,Z512⟩,(R (R Z1495 u95 95) u125 125),(R u62 Z2339 62),Z3661⟩,⟨Z722,Z1850,Z2594,Z3829⟩,⟨(R u82 Z998 82),Z2031,(R (R Z2881 u55 55) u64 64),Z3934⟩⟩,⟨⟨⟨(R u69 (R u65 Z233 65) 69),Z4059,(R u69 (R u65 Z233 65) 69),(R u69 (R u65 Z233 65) 69)⟩,(R u82 Z1319 82),(R (R Z2221 u111 111) u123 123),Z3489⟩,⟨(R (R (R Z560 u67 67) u73 73) u79 79),(R u34 (R u1 Z1666 1) 34),(R Z2379 u126 126),Z3706⟩,⟨(R u32 Z783 32),(R u69 Z1894 69),(R u60 Z2652 60),Z3864⟩,⟨(R u69 Z1059 69),Z2055,Z2947,Z3955⟩⟩,⟨⟨⟨(R (R Z323 u5 5) u23 23),Z4106,(R (R Z323 u5 5) u23 23),(R (R Z323 u5 5) u23 23)⟩,Z1370,Z2253,Z3559⟩,⟨Z614,Z1764,Z2450,Z3749⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1949 98),Z2710,Z3886⟩,⟨Z1156,Z2091,(R u62 (R u60 Z2978 60) 62),(R Z3976 u79 79)⟩⟩,⟨⟨⟨Z404,Z4126,Z404,Z404⟩,(R u60 (R u32 Z1412 32) 60),(R Z2302 u61 61),Z3615⟩,⟨(R u69 Z653 69),(R u34 Z1802 34),Z2511,Z3791⟩,⟨(R Z940 u23 23),(R (R Z2005 u111 111) u119 119),(R u62 Z2761 62),Z3913⟩,⟨Z1211,(R u34 Z2137 34),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),(R Z4017 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4043,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1262,Z2185,Z3424⟩,⟨⟨Z519,Z4154,Z519,Z519⟩,Z1532,(R u62 Z2348 62),Z3680⟩,⟨Z728,Z1866,(R (R Z2616 u55 55) u59 59),Z3833⟩,⟨(R u82 Z1008 82),Z2040,(R u128 Z2899 128),(R Z3940 u79 79)⟩⟩,⟨⟨⟨(R u69 Z244 69),Z4079,(R u69 Z244 69),(R u69 Z244 69)⟩,(R u82 Z1328 82),(R u60 Z2226 60),Z3498⟩,⟨Z584,(R u34 Z1719 34),(R u63 Z2388 63),Z3722⟩,⟨(R u32 Z787 32),(R u34 Z1906 34),(R u60 Z2656 60),Z3874⟩,⟨(R u69 Z1069 69),Z2063,(R (R Z2960 u123 123) u125 125),(R Z3961 u79 79)⟩⟩,⟨⟨⟨(R u69 Z342 69),Z4110,(R u69 Z342 69),(R u69 Z342 69)⟩,(R (R Z1389 u95 95) u123 123),Z2262,Z3574⟩,⟨Z618,Z1769,(R Z2459 u64 64),Z3760⟩,⟨(R u18 (R Z900 u2 2) 18),Z1959,(R (R Z2724 u55 55) u61 61),Z3898⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R Z2112 u73 73) u97 97),(R u60 Z3086 60),Z3983⟩⟩,⟨⟨⟨(R u1 Z414 1),Z4130,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1428,(R (R Z2323 u111 111) u125 125),Z3619⟩,⟨Z671,(R u34 Z1813 34),(R (R Z2537 u81 81) u97 97),Z3799⟩,⟨Z961,(R (R Z2010 u111 111) u119 119),Z2776,(R Z3919 u79 79)⟩,⟨Z1218,(R u98 Z2152 98),Z3318,(R Z4023 u23 23)⟩⟩⟩,⟨⟨⟨⟨Z187,Z4047,Z187,Z187⟩,(R (R Z1282 u73 73) u81 81),(R Z2196 u59 59),Z3445⟩,⟨⟨Z528,Z4162,Z528,Z528⟩,(R (R Z1550 u96 96) u126 126),Z2357,Z3686⟩,⟨(R Z747 u31 31),Z1880,Z2630,Z3841⟩,⟨Z1023,Z2044,Z2904,Z3945⟩⟩,⟨⟨⟨(R u69 Z282 69),Z4088,(R u69 Z282 69),(R u69 Z282 69)⟩,Z1337,(R u60 Z2233 60),Z3506⟩,⟨Z594,(R u98 Z1739 98),(R u63 Z2396 63),Z3733⟩,⟨(R u32 Z794 32),(R u34 Z1922 34),Z2679,Z3878⟩,⟨(R u18 Z1089 18),Z2070,(R (R Z2964 u123 123) u125 125),(R Z3967 u79 79)⟩⟩,⟨⟨⟨Z378,Z4116,Z378,Z378⟩,Z1394,Z2281,Z3589⟩,⟨Z625,Z1780,(R u128 Z2475 128),Z3765⟩,⟨(R u82 Z910 82),Z1965,(R (R Z2747 u119 119) u125 125),Z3904⟩,⟨(R (R Z1181 u95 95) u119 119),Z2117,(R (R u60 (R Z3093 u59 59) 60) u64 64),Z3995⟩⟩,⟨⟨⟨(R u1 Z423 1),Z4136,(R u1 Z423 1),(R u1 Z423 1)⟩,(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R Z2328 u111 111) u125 125),Z3635⟩,⟨Z707,(R u98 Z1828 98),(R u34 (R u18 Z2551 18) 34),Z3808⟩,⟨(R (R Z969 u67 67) u81 81),Z2016,(R Z2801 u126 126),Z3924⟩,⟨(R Z1234 u96 96),(R u98 Z2161 98),Z3325,(R Z4027 u23 23)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z89 1),Z4034,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1247,Z2172,Z3335⟩,⟨⟨Z498,Z4143,Z498,Z498⟩,Z1481,Z2333,Z3644⟩,⟨Z719,(R u98 Z1839 98),(R u98 (R u82 Z2583 82) 98),Z3826⟩,⟨(R u18 Z983 18),Z2026,Z2875,Z3931⟩⟩,⟨⟨⟨(R u69 (R u65 Z227 65) 69),Z4056,(R u69 (R u65 Z227 65) 69),(R u69 (R u65 Z227 65) 69)⟩,(R u18 Z1297 18),(R (R Z2217 u111 111) u123 123),Z3465⟩,⟨Z536,(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64),Z2370,Z3697⟩,⟨Z779,(R u69 Z1888 69),(R (R Z2645 u119 119) u123 123),Z3861⟩,⟨(R u69 Z1052 69),Z2052,(R (R Z2934 u59 59) u61 61),Z3952⟩⟩,⟨⟨⟨Z307,Z4103,Z307,Z307⟩,(R (R Z1364 u31 31) u59 59),(R u60 Z2243 60),Z3546⟩,⟨Z611,Z1752,Z2435,Z3741⟩,⟨Z818,(R u98 Z1943 98),Z2700,Z3883⟩,⟨(R u82 Z1115 82),Z2086,(R u62 Z2971 62),(R Z3973 u79 79)⟩⟩,⟨⟨⟨Z400,Z4121,Z400,Z400⟩,(R u60 Z1403 60),(R Z2297 u61 61),Z3596⟩,⟨Z637,Z1799,(R Z2483 u111 111),Z3786⟩,⟨Z926,(R Z1984 u55 55),(R (R Z2752 u119 119) u125 125),Z3910⟩,⟨(R u32 Z1200 32),(R u34 Z2131 34),(R (R u62 (R (R Z3199 u30 30) u61 61) 62) u64 64),Z4007⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4040,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1256,Z2179,Z3385⟩,⟨⟨Z513,Z4147,Z513,Z513⟩,(R (R Z1496 u95 95) u125 125),(R u62 Z2341 62),Z3665⟩,⟨Z723,Z1852,Z2597,Z3830⟩,⟨(R u82 Z999 82),Z2033,(R (R Z2883 u55 55) u64 64),Z3935⟩⟩,⟨⟨⟨(R u69 (R u65 Z237 65) 69),Z4060,(R u69 (R u65 Z237 65) 69),(R u69 (R u65 Z237 65) 69)⟩,(R u82 Z1322 82),(R (R Z2222 u111 111) u123 123),Z3491⟩,⟨(R (R (R Z564 u67 67) u73 73) u79 79),(R u34 (R u1 Z1668 1) 34),(R Z2380 u126 126),Z3716⟩,⟨Z784,(R u69 Z1898 69),Z2653,Z3866⟩,⟨(R u69 Z1063 69),Z2056,Z2948,Z3956⟩⟩,⟨⟨⟨(R u69 Z329 69),Z4107,(R u69 Z329 69),(R u69 Z329 69)⟩,Z1375,Z2254,Z3560⟩,⟨Z615,Z1765,Z2453,Z3756⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1950 98),Z2719,Z3895⟩,⟨Z1161,Z2093,Z3001,(R Z3977 u79 79)⟩⟩,⟨⟨⟨Z405,Z4127,Z405,Z405⟩,(R u60 (R u32 Z1413 32) 60),Z2307,Z3616⟩,⟨Z654,(R u34 Z1810 34),Z2512,Z3792⟩,⟨Z948,(R Z2006 u111 111),(R u62 Z2762 62),Z3914⟩,⟨Z1212,(R u98 Z2145 98),(R u128 (R u127 Z3298 127) 128),(R Z4018 u23 23)⟩⟩⟩,⟨⟨⟨⟨Z141,Z4044,Z141,Z141⟩,Z1265,(R Z2191 u59 59),Z3432⟩,⟨⟨Z522,Z4155,Z522,Z522⟩,Z1534,(R u62 Z2349 62),Z3682⟩,⟨Z729,(R Z1874 u5 5),(R (R Z2619 u55 55) u59 59),Z3835⟩,⟨(R u82 Z1009 82),Z2041,(R u128 Z2900 128),Z3941⟩⟩,⟨⟨⟨(R u69 Z275 69),Z4081,(R u69 Z275 69),(R u69 Z275 69)⟩,(R u82 Z1329 82),Z2228,Z3500⟩,⟨Z588,(R u34 (R Z1729 u2 2) 34),(R u63 Z2390 63),Z3724⟩,⟨(R u32 Z789 32),(R u34 Z1910 34),(R u60 Z2664 60),Z3875⟩,⟨Z1076,Z2064,(R (R Z2961 u123 123) u125 125),(R (R Z3963 u23 23) u79 79)⟩⟩,⟨⟨⟨Z353,Z4111,Z353,Z353⟩,(R (R Z1390 u95 95) u123 123),Z2267,Z3575⟩,⟨Z619,Z1770,(R Z2460 u64 64),Z3762⟩,⟨(R u82 Z906 82),Z1960,(R (R Z2726 u55 55) u61 61),(R Z3900 u23 23)⟩,⟨(R Z1178 u119 119),(R (R Z2114 u73 73) u97 97),(R u60 Z3087 60),Z3985⟩⟩,⟨⟨⟨(R u1 Z417 1),Z4133,(R u1 Z417 1),(R u1 Z417 1)⟩,(R (R Z1442 u96 96) u124 124),(R Z2324 u111 111),Z3620⟩,⟨Z675,Z1824,(R (R Z2538 u81 81) u97 97),Z3801⟩,⟨(R (R Z964 u67 67) u81 81),Z2011,Z2782,Z3920⟩,⟨Z1224,(R u98 Z2154 98),Z3319,(R Z4024 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4051,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,(R (R Z1285 u73 73) u81 81),Z2198,Z3456⟩,⟨Z529,(R (R Z1552 u96 96) u126 126),Z2359,Z3688⟩,⟨(R Z748 u31 31),Z1881,Z2636,Z3854⟩,⟨Z1032,Z2045,(R u128 Z2905 128),Z3947⟩⟩,⟨⟨⟨Z287,Z4091,Z287,Z287⟩,Z1341,(R u60 Z2235 60),Z3517⟩,⟨Z595,(R u98 Z1742 98),(R u63 Z2398 63),Z3735⟩,⟨(R u32 Z796 32),(R u98 Z1932 98),Z2680,Z3879⟩,⟨(R u82 Z1103 82),Z2076,Z2965,(R Z3969 u79 79)⟩⟩,⟨⟨⟨Z383,Z4117,Z383,Z383⟩,(R u32 Z1395 32),Z2283,Z3591⟩,⟨Z628,Z1789,(R u128 Z2477 128),Z3769⟩,⟨(R u82 Z912 82),Z1971,(R (R Z2748 u119 119) u125 125),Z3906⟩,⟨Z1182,(R u34 Z2119 34),(R (R u60 (R Z3094 u59 59) 60) u64 64),Z3997⟩⟩,⟨⟨⟨(R u1 Z424 1),Z4137,(R u1 Z424 1),(R u1 Z424 1)⟩,(R (R (R Z1470 u30 30) u31 31) u61 61),Z2329,Z3637⟩,⟨Z713,(R u98 Z1829 98),(R u34 (R u18 Z2557 18) 34),Z3809⟩,⟨Z970,Z2017,(R Z2804 u126 126),Z3926⟩,⟨Z1235,(R u98 Z2163 98),Z3327,(R Z4028 u23 23)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z91 1),Z4036,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1248,Z2174,Z3337⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z4144,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,Z1490,(R u62 Z2335 62),Z3651⟩,⟨Z720,(R u98 Z1840 98),(R u98 (R u82 Z2586 82) 98),Z3827⟩,⟨(R u18 Z985 18),Z2028,Z2878,Z3932⟩⟩,⟨⟨⟨(R u69 (R u65 Z231 65) 69),Z4057,(R u69 (R u65 Z231 65) 69),(R u69 (R u65 Z231 65) 69)⟩,(R u18 Z1303 18),(R (R Z2219 u111 111) u123 123),Z3467⟩,⟨Z548,(R (R u32 (R Z1631 u31 31) 32) u64 64),(R Z2376 u126 126),Z3703⟩,⟨(R u32 Z780 32),Z1892,(R (R Z2646 u119 119) u123 123),Z3862⟩,⟨Z1053,Z2053,(R (R Z2935 u59 59) u61 61),Z3953⟩⟩,⟨⟨⟨Z309,Z4104,Z309,Z309⟩,(R (R Z1366 u31 31) u59 59),Z2245,Z3547⟩,⟨Z612,Z1754,Z2446,Z3745⟩,⟨Z821,(R u98 Z1944 98),Z2706,Z3884⟩,⟨(R u82 Z1120 82),Z2088,(R u62 Z2972 62),(R Z3974 u79 79)⟩⟩,⟨⟨⟨Z401,Z4124,Z401,Z401⟩,(R u60 Z1404 60),(R Z2299 u61 61),Z3613⟩,⟨(R Z639 u5 5),(R u34 Z1800 34),Z2488,Z3787⟩,⟨Z937,Z1985,Z2753,Z3911⟩,⟨(R u32 Z1202 32),(R u34 Z2134 34),(R (R u62 (R (R Z3200 u30 30) u61 61) 62) u64 64),Z4009⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4041,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1259,Z2181,Z3395⟩,⟨⟨Z517,Z4148,Z517,Z517⟩,(R (R Z1497 u95 95) u125 125),(R u62 Z2343 62),Z3668⟩,⟨Z725,Z1854,Z2604,Z3831⟩,⟨(R u82 Z1000 82),Z2037,(R (R Z2884 u55 55) u64 64),Z3936⟩⟩,⟨⟨⟨(R u69 (R u65 Z238 65) 69),Z4061,(R u69 (R u65 Z238 65) 69),(R u69 (R u65 Z238 65) 69)⟩,(R u82 Z1323 82),Z2223,Z3495⟩,⟨Z565,(R u34 (R u1 Z1669 1) 34),(R Z2381 u126 126),Z3718⟩,⟨(R u32 Z785 32),(R Z1899 u97 97),Z2654,Z3868⟩,⟨Z1064,Z2057,Z2958,Z3957⟩⟩,⟨⟨⟨(R u69 Z330 69),Z4108,(R u69 Z330 69),(R u69 Z330 69)⟩,Z1381,Z2256,Z3561⟩,⟨Z616,Z1766,(R Z2456 u64 64),Z3758⟩,⟨(R u18 (R u1 Z838 1) 18),Z1955,(R (R Z2721 u55 55) u61 61),Z3896⟩,⟨Z1167,Z2096,(R (R Z3017 u124 124) u126 126),(R Z3978 u79 79)⟩⟩,⟨⟨⟨(R u1 Z408 1),Z4128,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u60 Z1414 60),Z2311,Z3617⟩,⟨(R u69 Z664 69),(R u34 Z1811 34),Z2513,Z3793⟩,⟨Z950,(R (R Z2008 u111 111) u119 119),(R u62 Z2767 62),Z3915⟩,⟨Z1214,(R u98 Z2148 98),(R u128 (R (R (R Z3316 u96 96) u124 124) u126 126) 128),(R Z4020 u23 23)⟩⟩⟩,⟨⟨⟨⟨Z184,Z4045,Z184,Z184⟩,Z1268,(R Z2193 u59 59),Z3437⟩,⟨⟨Z524,Z4158,Z524,Z524⟩,(R (R Z1548 u96 96) u126 126),Z2351,Z3683⟩,⟨Z731,(R Z1875 u5 5),(R (R Z2620 u55 55) u59 59),Z3837⟩,⟨(R u82 Z1011 82),Z2042,Z2901,(R Z3943 u23 23)⟩⟩,⟨⟨⟨(R u69 Z276 69),Z4083,(R u69 Z276 69),(R u69 Z276 69)⟩,(R u82 Z1331 82),(R u60 Z2229 60),Z3503⟩,⟨Z590,(R u98 Z1735 98),(R u63 Z2392 63),Z3725⟩,⟨(R u32 Z791 32),(R u34 Z1916 34),(R u60 Z2665 60),Z3876⟩,⟨(R u18 Z1077 18),Z2065,(R Z2962 u123 123),(R Z3964 u79 79)⟩⟩,⟨⟨⟨Z362,Z4114,Z362,Z362⟩,(R (R Z1392 u95 95) u123 123),Z2276,Z3578⟩,⟨Z621,Z1777,Z2472,Z3763⟩,⟨(R u82 Z907 82),Z1962,Z2732,Z3901⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R Z2115 u73 73) u97 97),(R u60 Z3091 60),Z3989⟩⟩,⟨⟨⟨(R u1 Z420 1),Z4134,(R u1 Z420 1),(R u1 Z420 1)⟩,(R (R Z1446 u96 96) u124 124),(R (R Z2325 u111 111) u125 125),Z3632⟩,⟨(R Z694 u30 30),(R u98 Z1826 98),(R (R Z2539 u81 81) u97 97),Z3803⟩,⟨(R (R Z966 u67 67) u81 81),Z2013,Z2783,(R Z3922 u23 23)⟩,⟨Z1227,(R u98 Z2157 98),Z3321,(R Z4025 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4053,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,(R (R Z1286 u73 73) u81 81),Z2200,Z3460⟩,⟨Z530,(R u32 Z1623 32),Z2362,Z3690⟩,⟨(R Z749 u31 31),(R u69 Z1882 69),(R (R Z2641 u119 119) u123 123),Z3858⟩,⟨(R (R Z1044 u5 5) u23 23),Z2046,(R Z2908 u119 119),Z3949⟩⟩,⟨⟨⟨Z288,Z4093,Z288,Z288⟩,Z1344,(R u60 Z2239 60),Z3521⟩,⟨Z600,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u63 Z2399 63),Z3737⟩,⟨(R u32 Z797 32),(R u98 Z1936 98),Z2696,Z3880⟩,⟨(R u82 Z1107 82),Z2077,(R u62 (R u60 Z2966 60) 62),(R Z3970 u79 79)⟩⟩,⟨⟨⟨Z385,Z4118,Z385,Z385⟩,(R u60 Z1398 60),Z2285,Z3593⟩,⟨Z630,(R (R Z1794 u67 67) u97 97),(R u128 Z2478 128),Z3773⟩,⟨(R u82 Z914 82),(R Z1979 u55 55),(R Z2749 u119 119),Z3907⟩,⟨(R u32 Z1196 32),(R u34 Z2122 34),(R (R u60 (R Z3096 u59 59) 60) u64 64),Z3999⟩⟩,⟨⟨⟨(R u1 Z426 1),Z4138,(R u1 Z426 1),(R u1 Z426 1)⟩,(R (R (R Z1471 u30 30) u31 31) u61 61),Z2330,Z3639⟩,⟨Z715,(R u98 Z1836 98),(R u34 (R u18 Z2560 18) 34),Z3813⟩,⟨(R u18 Z971 18),Z2019,(R Z2805 u126 126),Z3928⟩,⟨Z1236,Z2166,Z3328,(R Z4029 u23 23)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
