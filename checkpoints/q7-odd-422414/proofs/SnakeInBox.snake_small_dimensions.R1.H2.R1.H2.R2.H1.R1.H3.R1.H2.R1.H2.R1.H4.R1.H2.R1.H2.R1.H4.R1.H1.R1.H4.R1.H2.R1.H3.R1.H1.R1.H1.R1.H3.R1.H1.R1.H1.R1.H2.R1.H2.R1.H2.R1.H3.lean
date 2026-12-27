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
private def s2440909 : Store4 := (node (node (node (node (node (lf 155655) (lf 828762948696850582) (lf 123709890977997) (lf 3506535)) (node (lf 5570256915) (lf 14027399367) (lf 1044962122311188646) (lf 10200793112)) (node (lf 2214846489) (lf 62127843434513) (lf 134156727894226) (lf 1335397)) (node (lf 1400875) (lf 52232775720983) (lf 3277107) (lf 15369683030))) (node (node (lf 109962438312073) (lf 101716906541208) (lf 6376087631) (lf 3506545)) (node (lf 47832447049751) (lf 129206509478091) (lf 1925227) (lf 1277982)) (node (lf 352291) (lf 132505178595473) (lf 206715166064696) (lf 1425509)) (node (lf 11879686285) (lf 1777753) (lf 3178821) (lf 131956428636256))) (node (node (lf 86321394720907) (lf 11953940565911115726914) (lf 15101272273) (lf 3219847)) (node (lf 7969822190145161576584) (lf 7315628109) (lf 7315742797) (lf 286750)) (node (lf 1876149) (lf 63228026183699) (lf 3350935) (lf 131953610063926)) (node (lf 132503030849709) (lf 123709622493337) (lf 3244369) (lf 132503030849709))) (node (node (lf 113811198697611) (lf 118211393167559) (lf 958565) (lf 9663922192)) (node (lf 720662262378037388) (lf 12322848423038629232654) (lf 16175177905) (lf 1425443)) (node (lf 3288670247) (lf 7852466261) (lf 3440927) (lf 1876035)) (node (lf 12416622771) (lf 120410684874907) (lf 3490139) (lf 12416622771)))) (node (node (node (lf 1006706695) (lf 100617260679318) (lf 123709890928797) (lf 3391851)) (node (lf 117108525703317) (lf 14564335817) (lf 7584161895) (lf 100065759117336)) (node (lf 6509830175) (lf 53331750363153) (lf 133605831098546) (lf 15704342563)) (node (lf 129204361732267) (lf 12617996333166656897094) (lf 3408183) (lf 133055269191766))) (node (node (lf 5033385995) (lf 12550815898) (lf 6375989279) (lf 3424627)) (node (lf 14362787991) (lf 129207314800843) (lf 1630362445917274154) (lf 12215091254)) (node (lf 1400995) (lf 132506252353737) (lf 893021) (lf 16107552880)) (node (lf 97318524477583) (lf 5973401673) (lf 3293509) (lf 16108003440))) (node (node (lf 918828892453707914) (lf 1876181) (lf 1859683) (lf 3441021)) (node (lf 50029859659787) (lf 13758980237) (lf 132507057873069) (lf 1523742)) (node (lf 56628540137479) (lf 120410953392339) (lf 3514795) (lf 14631256154)) (node (lf 1080961229026328744) (lf 51133398278219) (lf 3342675) (lf 1080961229026328744))) (node (node (lf 114908697043081) (lf 117661570236615) (lf 2007269) (lf 12483428368)) (node (lf 990878240020267148) (lf 114363102478534) (lf 132506789224625) (lf 1523747)) (node (lf 7046832169) (lf 14832804051) (lf 3195173) (lf 117661569302606)) (node (lf 16443187381) (lf 120960977551514) (lf 3408225) (lf 16443187381)))) (node (node (node (lf 4764852231) (lf 3825655849) (lf 1008927827197264028) (lf 3539307)) (node (lf 17044108140563) (lf 8560262142083443769480) (lf 7047274537) (lf 117657945423896)) (node (lf 88521223381137) (lf 123709085573325) (lf 958549) (lf 16241680498)) (node (lf 129205167055019) (lf 119311441748167) (lf 3350935) (lf 126458467762266))) (node (node (lf 13624254603) (lf 466977) (lf 53332287299617) (lf 3375481)) (node (lf 48932092911641) (lf 981897982156300426) (lf 129207851638955) (lf 14362574934)) (node (lf 1384611) (lf 8855378520966094717072) (lf 1966304) (lf 113261912113206)) (node (lf 96768768655502) (lf 6510288969) (lf 3342663) (lf 133057014022256))) (node (node (lf 43431850270727) (lf 56630151028807) (lf 106994141370980030466244642) (lf 3383707)) (node (lf 120407060603019) (lf 15906611405) (lf 1974385) (lf 14630469662)) (node (lf 127005338443943) (lf 119861130461395) (lf 3178773) (lf 15436562534)) (node (lf 1378131176212152338) (lf 50033349713947) (lf 3490135) (lf 1378131176212152338))) (node (node (lf 7674638256168252850312) (lf 5436416071) (lf 1612345848116297766) (lf 119856431841296)) (node (lf 18144022421519) (lf 113813011087502) (lf 64329148424243) (lf 13825761358)) (node (lf 11342766217) (lf 16443449557) (lf 3326245) (lf 15369617486)) (node (lf 31339772698647) (lf 53332555817037) (lf 3539297) (lf 31339772698647)))) (node (node (node (lf 92919001391241) (lf 3825541145) (lf 6510338135) (lf 3408241)) (node (lf 30238650327059) (lf 58829979639883) (lf 132506789404873) (lf 15369175064)) (node (lf 123156108116112) (lf 132505178595529) (lf 7047159865) (lf 13825851470)) (node (lf 8633859947400709554314) (lf 118761685926086) (lf 3473729) (lf 15033213024))) (node (node (lf 11476885643) (lf 581699) (lf 12986944728738332016672) (lf 3473785)) (node (lf 119307280490633) (lf 5436448843) (lf 129758144315562) (lf 15436316774)) (node (lf 1482921) (lf 63227757764691) (lf 3260675) (lf 12214640694)) (node (lf 7583703081) (lf 119311441764505) (lf 3440975) (lf 7583703081))) (node (node (lf 9961593089371192508422) (lf 56630151012359) (lf 1089999767986790562) (lf 3506559)) (node (lf 119859250954395) (lf 43435743043599) (lf 1657386792527921200) (lf 15435874334)) (node (lf 1035923583082487970) (lf 1744981) (lf 3522841) (lf 13825065027)) (node (lf 133603213615283) (lf 12765570287405265141786) (lf 3359067) (lf 133603213615283))) (node (node (lf 1812127763) (lf 7047094345) (lf 128108608413863) (lf 128652524994576)) (node (lf 10551960966121102983182) (lf 53331750412361) (lf 1666395090623021106) (lf 14631067738)) (node (lf 15637815465) (lf 1761367) (lf 3162411) (lf 133054732320846)) (node (lf 1396146124410372118) (lf 6510321749) (lf 3359079) (lf 1396146124410372118))))) (node (node (node (node (lf 9518817198302440800262) (lf 101167352135846) (lf 123709890977949) (lf 3539303)) (node (lf 5570453523) (lf 14564270279) (lf 127558852591782) (lf 10200834072)) (node (lf 53328528793625) (lf 62128917192781) (lf 134156727894194) (lf 1876131)) (node (lf 163830118498314) (lf 48934106488855) (lf 3309875) (lf 126458199326806))) (node (node (lf 1138699) (lf 102816351084699) (lf 6376087583) (lf 3539313)) (node (lf 118209782161559) (lf 113813212455051) (lf 59930565173323) (lf 1277987)) (node (lf 417827) (lf 132506252353741) (lf 7852630109) (lf 1876142)) (node (lf 15906250925) (lf 5973401685) (lf 3195205) (lf 133055940280416))) (node (node (lf 112709673787531) (lf 1679561) (lf 15101272225) (lf 3375485)) (node (lf 7969822190145161560200) (lf 14027432139) (lf 7584194637) (lf 1335326)) (node (lf 1026919682631073954) (lf 102157552558725185994768402) (lf 3416479) (lf 1523779)) (node (lf 97318524493969) (lf 123709622395033) (lf 3260753) (lf 97318524493969))) (node (node (lf 95667176464522) (lf 127007486189767) (lf 1876195) (lf 10939924496)) (node (lf 8117288054694580748428) (lf 114912858300615) (lf 132507057660081) (lf 1425571)) (node (lf 2751782921) (lf 6241820693) (lf 3490079) (lf 15435874371)) (node (lf 12148170901) (lf 120960977617098) (lf 3244381) (lf 12148170901)))) (node (node (node (lf 2617319431) (lf 1515577) (lf 123709890863261) (lf 3441003)) (node (lf 116560313385109) (lf 15638077641) (lf 62129454243913) (lf 12483493912)) (node (lf 2214797329) (lf 62128917192721) (lf 2007157) (lf 15704809578)) (node (lf 129205167038635) (lf 12617996333166656897046) (lf 3424567) (lf 123159932829786))) (node (node (lf 5033517067) (lf 12550750362) (lf 1843297) (lf 3473779)) (node (lf 1253401) (lf 120410416439435) (lf 1630361895557480490) (lf 1523868)) (node (lf 1466531) (lf 123709085524113) (lf 208914994790492) (lf 16241770610)) (node (lf 96218744414351) (lf 5973401625) (lf 3342661) (lf 16241279077))) (node (node (lf 1171471) (lf 125358554317000) (lf 63229100089443) (lf 3473789)) (node (lf 1270031589404983306) (lf 14832771277) (lf 130307900154029) (lf 548894)) (node (lf 10846928731713944436742) (lf 133605092925651) (lf 3547567) (lf 15033909344)) (node (lf 1080961228892078224) (lf 51133398278171) (lf 3359063) (lf 1080961228892078224))) (node (node (lf 6493974569610265067656) (lf 126457663258823) (lf 1892455) (lf 9664225296)) (node (lf 990879889489035404) (lf 936862535504150670) (lf 16174948529) (lf 1523875)) (node (lf 7046897705) (lf 16443416787) (lf 3227941) (lf 119860592590926)) (node (lf 1098979476296319124) (lf 120410617757850) (lf 3440993) (lf 1098979476296319124)))) (node (node (node (lf 2617434119) (lf 3825655833) (lf 995415378645057692) (lf 3309933)) (node (lf 30238650343447) (lf 1663051) (lf 7584161865) (lf 119856968712216)) (node (lf 123705863938201) (lf 132505178595533) (lf 134706483601589) (lf 12215238710)) (node (lf 129204361715851) (lf 119311441748119) (lf 3375425) (lf 128657491050586))) (node (node (lf 10403045515) (lf 401441) (lf 12986944728738600517712) (lf 3408249)) (node (lf 84628054252200188107210772) (lf 1053955576194228362) (lf 129758144512202) (lf 14631010394)) (node (lf 1417379) (lf 8855446076609772716176) (lf 3162371) (lf 117659958689846)) (node (lf 96218677297294) (lf 6510288921) (lf 3424585) (lf 96218677297294))) (node (node (lf 43432789811215) (lf 56630687899719) (lf 133606435250403) (lf 3408255)) (node (lf 120409073885339) (lf 1695823) (lf 62129722695729) (lf 15033171998)) (node (lf 127005875314855) (lf 133055269994707) (lf 3277077) (lf 15704997994)) (node (lf 1378164161560985618) (lf 12765570287955625001034) (lf 3539287) (lf 1378164161560985618))) (node (node (lf 7674638256168252833928) (lf 5973286983) (lf 1612345848116068390) (lf 123154966773776)) (node (lf 52229017165847) (lf 1712209) (lf 1666395641519816786) (lf 14362001443)) (node (lf 15637749927) (lf 16443482325) (lf 3162407) (lf 126457662455886)) (node (lf 1396146674501828646) (lf 6510321755) (lf 3162467) (lf 1396146674501828646)))) (node (node (node (lf 110511187435657) (lf 101717107974297) (lf 6510338127) (lf 3441009)) (node (lf 47830836371475) (lf 50033081278475) (lf 132506789404841) (lf 126454038577176)) (node (lf 123156108083344) (lf 114912858284177) (lf 206715971502168) (lf 14362722390)) (node (lf 8633913990596238000266) (lf 118761685926038) (lf 3506497) (lf 15369764960))) (node (node (lf 13624369291) (lf 614467) (lf 123709890961617) (lf 3506553)) (node (lf 119309428007061) (lf 6241755211) (lf 129207784521898) (lf 15704752234)) (node (lf 1876137) (lf 63228026200147) (lf 3285391) (lf 15369420854)) (node (lf 7583703057) (lf 123709622509769) (lf 3457359) (lf 7583703057))) (node (node (lf 96216999387275) (lf 98530627489893313900199942) (lf 827491) (lf 3539327)) (node (lf 119859250946186) (lf 12322848423588720623686) (lf 1657386792527724592) (lf 15704342558)) (node (lf 1035927981128999074) (lf 5973385299) (lf 3244315) (lf 14362001475)) (node (lf 133603213631667) (lf 121510733439179) (lf 3391835) (lf 133603213631667))) (node (node (lf 3422740499) (lf 5436416009) (lf 127008828350631) (lf 131951059927056)) (node (lf 10551960966121102950414) (lf 62127843434569) (lf 134706483716275) (lf 15033172003)) (node (lf 12416524425) (lf 52232775721043) (lf 3211569) (lf 119861129461846)) (node (lf 101717107957911) (lf 6510321741) (lf 3408231) (lf 101717107957911))))) (node (node (node (node (lf 1335435) (lf 101167352135830) (lf 121510733455517) (lf 3211625)) (node (lf 151738241949714) (lf 15638012103) (lf 127008761233574) (lf 10939990040)) (node (lf 2214846481) (lf 53331750395921) (lf 134156727763122) (lf 15435874339)) (node (lf 102816082665643) (lf 52232641470487) (lf 3326259) (lf 128657222615126))) (node (node (lf 1812062219) (lf 102816283967642) (lf 6376054863) (lf 3359091)) (node (lf 12215058583) (lf 129207314784459) (lf 1630362445917470794) (lf 1335452)) (node (lf 811043) (lf 123709085556881) (lf 958573) (lf 15436464230)) (node (lf 15906218125) (lf 53332287348809) (lf 3227973) (lf 15436914790))) (node (node (lf 112710479126669) (lf 1745097) (lf 15101206689) (lf 3391869)) (node (lf 1269787) (lf 14832738507) (lf 13429734148749317144652) (lf 1425438)) (node (lf 1368103) (lf 102158438002440724053245970) (lf 3449251) (lf 13825949774)) (node (lf 132503030849705) (lf 1794139) (lf 3162451) (lf 132503030849705))) (node (node (lf 44532435656719) (lf 127008023060679) (lf 1908965) (lf 11678122000)) (node (lf 990879889489084564) (lf 114912858267791) (lf 16175145169) (lf 12214255651)) (node (lf 3825606697) (lf 7852433429) (lf 3522847) (lf 15704342595)) (node (lf 16443154611) (lf 990912328639266970) (lf 3318163) (lf 16443154611)))) (node (node (node (lf 1543626759) (lf 3825655833) (lf 1008927827197329612) (lf 3457387)) (node (lf 116560313417877) (lf 15638143177) (lf 62129454243881) (lf 10201096216)) (node (lf 6509830169) (lf 101553310987325458780586000) (lf 958579) (lf 16107462768)) (node (lf 129204227498123) (lf 12617996333166656798742) (lf 3506487) (lf 14630559834))) (node (node (lf 10403029131) (lf 102816283967642) (lf 53332555800657) (lf 3506547)) (node (lf 31338296188951) (lf 129206509461643) (lf 130307900334283) (lf 1278019)) (node (lf 1859747) (lf 132505178546321) (lf 3129438) (lf 12483739702)) (node (lf 96768768688294) (lf 6510288981) (lf 3211591) (lf 16242221170))) (node (node (lf 17043571204107) (lf 1630279) (lf 106993846205060452603936802) (lf 3539325)) (node (lf 1270064574753816586) (lf 15906513101) (lf 1067481769849749676) (lf 13825064990)) (node (lf 10847144904496058220550) (lf 133605361361107) (lf 3383707) (lf 1523813)) (node (lf 1466419) (lf 51133398212635) (lf 3408215) (lf 1466419))) (node (node (lf 7674566190327676371080) (lf 126458200129735) (lf 57731273252903) (lf 113259361976336)) (node (lf 18144022454295) (lf 114363102478478) (lf 1085497268139327664) (lf 1335363)) (node (lf 11879653543) (lf 14295916693) (lf 3260709) (lf 123159127523406)) (node (lf 1499191) (lf 1810525) (lf 3490145) (lf 1499191)))) (node (node (node (lf 4764917767) (lf 466985) (lf 1008927826794610844) (lf 3285391)) (node (lf 47830836387863) (lf 50033081294923) (lf 7584161833) (lf 123155503644696)) (node (lf 123705863938193) (lf 114912858316945) (lf 134705476960436) (lf 1523886)) (node (lf 129205167022219) (lf 119311441649815) (lf 3408193) (lf 131956025983066))) (node (node (lf 11476787339) (lf 3825606689) (lf 12986944728738600517664) (lf 3424633)) (node (lf 84628054252200188107210760) (lf 1053962173263995018) (lf 129758144512170) (lf 15033663584)) (node (lf 1482915) (lf 1728595) (lf 3187075) (lf 119858981978166)) (node (lf 1450033) (lf 103971162662587912732344344) (lf 3359055) (lf 1450033))) (node (node (lf 43432789794827) (lf 56630687948871) (lf 1053968771944571042) (lf 3441023)) (node (lf 120409073868939) (lf 44535523139655) (lf 62129454063665) (lf 827422)) (node (lf 127005875364007) (lf 133055538430163) (lf 3375385) (lf 16107651184)) (node (lf 102816619602099) (lf 12765570287955625000986) (lf 3178841) (lf 102816619602099))) (node (node (lf 1812111379) (lf 7047028807) (lf 1612345298024710182) (lf 9664503824)) (node (lf 17044242358287) (lf 53331750412365) (lf 1666395641519816754) (lf 14362632278)) (node (lf 12416589993) (lf 14832803989) (lf 3260711) (lf 128656685744206)) (node (lf 1396146674501828630) (lf 6241869909) (lf 3309923) (lf 1396146674501828630)))) (node (node (node (lf 110512261243017) (lf 101717107875993) (lf 6510338079) (lf 3457393)) (node (lf 30238650327047) (lf 58829979607051) (lf 8855486620552901755048) (lf 128653061865496)) (node (lf 1335331) (lf 132506252353743) (lf 206715971502136) (lf 14631157850)) (node (lf 11879686315) (lf 118761685827734) (lf 3522881) (lf 126458870415456))) (node (node (lf 13624500363) (lf 680003) (lf 15101305049) (lf 3539321)) (node (lf 7969714099905612644488) (lf 6241787981) (lf 1941613) (lf 16107405424)) (node (lf 1482925) (lf 63228026216531) (lf 3293443) (lf 126456051843126)) (node (lf 1369155862660448272) (lf 123709622509721) (lf 3490127) (lf 1369155862660448272))) (node (node (lf 113809185431691) (lf 98531217785703672605851654) (lf 860261) (lf 83572547584016)) (node (lf 121506572230797) (lf 12322848423588720623630) (lf 1657386792259289136) (lf 16107044894)) (node (lf 1035927981531652258) (lf 6241820755) (lf 3359007) (lf 14630469699)) (node (lf 837769598330101922) (lf 121510733439131) (lf 3440987) (lf 837769598330101922))) (node (node (lf 5570224147) (lf 7047028745) (lf 127558852821190) (lf 133050571571216)) (node (lf 10551960965571011592206) (lf 62128917192783) (lf 134706483585203) (lf 15033720928)) (node (lf 15637881001) (lf 48934106587207) (lf 3244337) (lf 123159664394326)) (node (lf 101717107859607) (lf 12839366271999406669900) (lf 3424615) (lf 101717107859607))))) (node (node (node (node (lf 1327242) (lf 101167352037526) (lf 121510733389981) (lf 3359083)) (node (lf 99516339658901) (lf 13490512009) (lf 1908841) (lf 11678187544)) (node (lf 53328528793617) (lf 62128917192777) (lf 1099011914909499570) (lf 15436374118)) (node (lf 96218878664843) (lf 47834326425623) (lf 3359031) (lf 131955757547606))) (node (node (lf 5033287691) (lf 12550815914) (lf 6376054815) (lf 3391859)) (node (lf 14362542231) (lf 120410282221707) (lf 1630362445917470762) (lf 1425564)) (node (lf 1368227) (lf 132505178579089) (lf 958557) (lf 15704899690)) (node (lf 97318524510351) (lf 6510288983) (lf 3260741) (lf 15705350250))) (node (node (lf 918828891648401546) (lf 1745101) (lf 1013430876934635680) (lf 3416479)) (node (lf 50029859659795) (lf 15906480331) (lf 132507057873101) (lf 12214255646)) (node (lf 56628540153895) (lf 102158438020455122562727954) (lf 3482023) (lf 14362820694)) (node (lf 132503030849681) (lf 52233044189259) (lf 3277139) (lf 132503030849681))) (node (node (lf 44533509398543) (lf 127008023109831) (lf 1941733) (lf 100065222246416)) (node (lf 990879889489084556) (lf 113813078204559) (lf 16175145137) (lf 12215148598)) (node (lf 3288670217) (lf 14564368595) (lf 3178789) (lf 16107044931)) (node (lf 12416622741) (lf 120960977617050) (lf 3375457) (lf 12416622741)))) (node (node (node (lf 2617368583) (lf 466999) (lf 1008927827197329564) (lf 3506539)) (node (lf 1237015) (lf 15638012041) (lf 7047274569) (lf 113259898847256)) (node (lf 6509830161) (lf 101553901283135817486237712) (lf 7852679253) (lf 16241279011)) (node (lf 102816082649227) (lf 12617996332616565440534) (lf 3522871) (lf 15369715802))) (node (node (lf 11476770955) (lf 466993) (lf 53332555800609) (lf 3252619)) (node (lf 48930482233367) (lf 129207314768011) (lf 130307900137643) (lf 13825704014)) (node (lf 160535408869410) (lf 132506252353681) (lf 1974497) (lf 12214362166)) (node (lf 96768768688270) (lf 5973385241) (lf 3293511) (lf 133056611369066))) (node (node (lf 17043571204103) (lf 47834058006599) (lf 106994141352965631956762658) (lf 3359103)) (node (lf 102814874558603) (lf 14027432077) (lf 1080994217999302828) (lf 14362001438)) (node (lf 100617059377319) (lf 133605361377491) (lf 3244303) (lf 1876154)) (node (lf 63225610002451) (lf 52232909905995) (lf 3424599) (lf 63225610002451))) (node (node (lf 7674638256168252850316) (lf 1646665) (lf 1612345848116297798) (lf 117657408552976)) (node (lf 18144022454287) (lf 114363102445710) (lf 1990771) (lf 13825064995)) (node (lf 12416524455) (lf 14832836821) (lf 3309861) (lf 13825253454)) (node (lf 31339772796967) (lf 53332555817045) (lf 3514795) (lf 31339772796967)))) (node (node (node (lf 4765048839) (lf 466969) (lf 6510338139) (lf 3375473)) (node (lf 47832447000599) (lf 58829979623499) (lf 108807456308923179341512744) (lf 10201374744)) (node (lf 123705863905425) (lf 123709085573321) (lf 7852597337) (lf 1425475)) (node (lf 6862972516324592599178) (lf 118211661586583) (lf 3440961) (lf 133055537627226))) (node (node (lf 13624270987) (lf 175925618933792) (lf 12986944728738600452128) (lf 3449251)) (node (lf 101715094462613) (lf 1679437) (lf 1062978719843958954) (lf 1876124)) (node (lf 1417385) (lf 50033618231379) (lf 3227907) (lf 123157516910646)) (node (lf 3288670225) (lf 123709622509781) (lf 3408207) (lf 3288670225))) (node (node (lf 43432789794823) (lf 47834057990151) (lf 1089997568963535010) (lf 3473791)) (node (lf 102265051635850) (lf 52232238784587) (lf 1657386792527921232) (lf 1875998)) (node (lf 819750800968704162) (lf 133055538446547) (lf 3490073) (lf 16241868914)) (node (lf 133602945179827) (lf 12765570287955624935450) (lf 3342681) (lf 133602945179827))) (node (node (lf 3422724115) (lf 5973352521) (lf 128108608643271) (lf 15369109520)) (node (lf 10551960966121102983190) (lf 62127843434573) (lf 1666395641519685682) (lf 14630469667)) (node (lf 11879653513) (lf 16443416725) (lf 3326247) (lf 131955220676686)) (node (lf 1396146674501730326) (lf 6241869901) (lf 3342691) (lf 1396146674501730326)))) (node (node (node (lf 109962438246537) (lf 101717040857256) (lf 6376087639) (lf 3482023)) (node (lf 47830836371463) (lf 120410416455883) (lf 1080992018976014504) (lf 131951596797976)) (node (lf 319523) (lf 123709085573265) (lf 206715971371064) (lf 15033811040)) (node (lf 15906218155) (lf 118211594469526) (lf 3547567) (lf 128657893703776))) (node (node (lf 7453250302387237781643) (lf 811075) (lf 15101305041) (lf 3187075)) (node (lf 7969822190145161576596) (lf 7315529805) (lf 7584194667) (lf 16241623154)) (node (lf 1876141) (lf 50033618214931) (lf 3326211) (lf 128655075131446)) (node (lf 97318524526737) (lf 119311441666201) (lf 3539279) (lf 97318524526737))) (node (node (lf 113811198713999) (lf 98531217821732469624815622) (lf 893029) (lf 10470162448)) (node (lf 121506572181645) (lf 12322848423588720590862) (lf 16175177937) (lf 16241279006)) (node (lf 1384489) (lf 6241853525) (lf 3408159) (lf 15033172035)) (node (lf 1089973376486105250) (lf 121510733373595) (lf 3473755) (lf 1089973376486105250))) (node (node (lf 3422773267) (lf 99135754527527676485877768) (lf 127558852821158) (lf 10470227992)) (node (lf 1318945) (lf 53331750412305) (lf 133605898215603) (lf 1876003)) (node (lf 15637749897) (lf 48934106587159) (lf 3162419) (lf 14362124374)) (node (lf 100617327796375) (lf 123709890978005) (lf 3457383) (lf 100617327796375))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19923d9c34f0731 0x106c16d47b58376 0x13f41cd47b785fa 0x49423844fd840a) (w 0xa2412547b9823e 0xbc414082ec8f77 0x1efe15680068f7b 0x17e23e0c7b509b9)) (q (w 0x19442ae47c38ca2 0x1f1632885928abb 0x1a3e3c03500c5 0xbb23e4c2ed006a) (w 0x1f3602f87cb862a 0x166a2cec54b0b39 0x166e2b182370a92 0x18d23e7c0c50451))) (q (q (w 0x1f4e2cb87d18c6e 0x18d631a86370c35 0x11f23eac1bb046d 0xefc12547d788a6) (w 0x42420e84388fb3 0x1f76244851a8fb7 0x14b23efc55d0bcd 0x1f8e2a487e18cb2)) (q (w 0x1f9e07d87e58ac6 0x1fa62a6864f0a59 0x194431847eb8c62 0x1fbe32885e68fdb) (w 0x179c3f8c6510c9d 0x10e43fac52d0fe7 0x1fe63e186308fef 0x1fee24487dd08de)))) (q (q (q (w 0x1ff636e830b0cc1 0x4bc2d485e50add 0x1fac28f47ff8482 0x147c3e982369003) (w 0x200e2a385fe8fa7 0x1f723f8c7f10c61 0x1fb42c348058fd6 0x201e15483e28fdb)) (q (w 0xf8a404c173093d 0xdc003480b869e 0x203e16187ba901b 0x194430b481185de) (w 0x205612182b49027 0x92a406c80d05dd 0x1a40bc3150636 0x1ef413648198076))) (q (q (w 0x152c2b2481b85e2 0x15960c881b28a97 0x89a40ec1db0409 0x9341c4481f83b6) (w 0x204640882f09043 0xaac178803307d1 0x1f0624487c09047 0x209620b841d0da1)) (q (w 0x20943c584230da5 0x4240828672904b 0x1d2c1d387f6904f 0x146426e48298e8e) (w 0x185c11b84391057 0x1a416c5930bce 0xc7c177482f8256 0x15fe31f857e9063))))) (q (q (q (q (w 0xba2419c20f03e5 0x7a428a48358546 0xa04144839c83d3 0x20e640985f8906f) (w 0x18d426c483b89ae 0x20f625f84890a42 0xa0413583130495 0x40c04980fa907f)) (q (w 0x210e0f081dc9083 0x1692407c367101d 0x9042f185a58c5e 0x55423f43fd87fa) (w 0x211637a80068bc7 0x17b2423c54d0c85 0x187c2dd48498bde 0x16f62f785bc9097))) (q (q (w 0x10da2a2c5450b15 0x107c368458b8fbe 0x213e0688006909b 0x179c2ecc6510bb1) (w 0x1bac427874890a3 0x1be637c800690a7 0x214e42980d3019e 0x1a42ac6fd000d)) (q (w 0x15042d548578dd6 0x216e18b824a90b3 0x216a42ec26705d1 0x1954296485b8802) (w 0x1f661dc87d890bf 0x218621084250ef5 0x1da2431c3110495 0x1b3a432c6cd084e)))) (q (q (q (w 0x21964328429084a 0x161a381c703000d 0x18dc2e748678ca2 0x21ae32885ca90d3) (w 0x1a2b0c5450ac1 0x187c32b46e78dce 0x21be0c381ae90db 0x822438c20f0e65)) (q (w 0x191c322487382aa 0x15262a4856290eb 0x1cda2b1c7c50b95 0x14ec2c047c5841e) (w 0x50a29dc56d03a6 0x9022b6c7810dea 0x15042b846f58b42 0x1840d94541825e))) (q (q (w 0x109c20c86d28ae3 0x118c234850290ef 0x21ee1cb82f090f3 0x21f61148039044d) (w 0x21fe3a584190e8d 0x2206093812b0411 0x1a441c1910971 0x114c25a48858072)) (q (w 0x222632885b4910f 0x191c2ed488b8bce 0x1b14213871a911b 0xba401b8062911f) (w 0x109c3c0489185de 0x10a436248938dae 0x213436748958e32 0x109c211877a909b)))))) (q (q (q (q (q (w 0xaac1f1484d909a 0x22660aa8482912f 0x11ca44dc1550365 0x166c07d489d8912) (w 0x227e37180068b37 0x1a440c881000d 0x107436746f18de2 0x1b6a43bc8770efa)) (q (w 0x1e7a450c6df0896 0x10743d188a38896 0x78c04648a59142 0x1b5c20e879a811b) (w 0x1bf420e86c2914f 0x118c23485008dfb 0x22ae0c781ae9153 0x49c0ac48ad80c2))) (q (q (w 0x19662f78658915f 0x1162458c5470c39 0x1c6a459c03b0972 0xb3426748b5874e) (w 0x91c19948b788ce 0x194430348b9848a 0x18a245dc6310c0f 0xb0c15a46298c6e)) (q (w 0xbc01a806a917b 0x1ae3288624805f 0x1ac30b48bf8b26 0x189c32385889183) (w 0x211e42386249187 0x14ca266c4670999 0xc2b388c58c7e 0x121c28e48c7825e)))) (q (q (q (w 0x232e287851e9193 0x189a466c3b30a3d 0x1ac31848cf8c8e 0x13d446181f491a3) (w 0x147c1c081f49187 0x15342a186310b12 0x147a1c0c6250c4e 0xe141bd81f50fda)) (q (w 0x11d21bdc38109ee 0x191c2fd4381828a 0x73410043858c4e 0x14d429980028403) (w 0x14d628684f68a67 0x1c4a0cdc19d0335 0xc641254543841e 0x189e10988cc8bf7))) (q (q (w 0x115e096846308ad 0x1fb601c803b0975 0x233601a80370975 0x16d2469c4890a41) (w 0x151c2cc45b59026 0x106c20e86cc8a8f 0x1db421486d29027 0x209415488139026)) (q (w 0x151e2a3861c91ab 0x1a46bc4db046e 0x107436246fd8dfa 0x236e03088d98e3e) (w 0x23763cf841d0db5 0x6ba306c61f0c19 0x191c30448df82da 0x171631f85c48c13))))) (q (q (q (q (w 0xffc42d48e18b42 0x4a411686ea90b7 0x1ed439446eb800e 0x23963da84d891c7) (w 0x92a473c86b0c2d 0xe7c1cd8261076e 0xe6c141826a91d3 0x9841ce48eb873e)) (q (w 0xd3c1f548ed8776 0x23c625f84da91df 0xbc2479c6370bf9 0x10041f448f584ce) (w 0x23e601982ec91ef 0xf8a47dc4010495 0xdbc12548fd8802 0xb2c41b839b11ff))) (q (q (w 0x240e13082e89203 0xe6a482c03d000d 0xb141f349078506 0x242e09e81ca9213) (w 0x92a407c80f0739 0x822486c3b70776 0x4dc110490f839a 0x153431284f29223)) (q (w 0x18961b4824a8a9b 0x1732489c3ff11f5 0xeac28f49158c8e 0x24661718398922f) (w 0x218a48dc60d0951 0xc741744863862e 0x247e0b788ae923b 0x1682342c685000d)))) (q (q (q (w 0x23161208003118a 0x1da2098c131000d 0x2186430876b083e 0x248638c84250e35) (w 0x1c72491c1db0459 0x1152492c71b083e 0x106c38f445588c6 0x91c20849278e32)) (q (w 0xec178440f881e 0x24a62f786208823 0x1402495c34f0735 0xd341f3892d86e6) (w 0x24c615482e8925f 0x1c9412a871910c6 0x24ce126872308a6 0x4ba483c907073d))) (q (q (w 0x24241f5453b8a76 0x109c04a80f69213 0x24de0ed8508926b 0x10d249cc50d1001) (w 0x2234329493b8fea 0x24fe29683d3127b 0x23124a0c41707e6 0x120a4a1c2950536)) (q (w 0xaca4a2c28b0502 0xace1f383e30076 0x251e0fa856101f5 0x824a4c4bf0949) (w 0x16942e0494b850e 0x23122d2c30d0482 0x92a4a6c33f066e 0x17824a7c3c30782))))))) (q (q (q (q (q (q (w 0x8c428f47e38fc6 0x7941134951886a 0x2556133839e92a7 0x6ca4abc3f307ad) (w 0xec47c48df91be 0xf54428843491f3 0x2fc0bd801e90a3 0xc7c2228089017a)) (q (w 0x1ef435388630882 0x1f8c1ec829305da 0x3dc0258687011e 0x1c7c3f280f9126a) (w 0x5ee062833d0e46 0x164c18f87b5046d 0x193c1d08651088e 0x14823f1c52d1272))) (q (q (w 0x14823f2c687042e 0x24d610b87eb8fd6 0x1f2a494c9290bd9 0x6e426c47cb853e) (w 0x15bc097848d12b3 0x123612085a90bca 0x185c321852b06c2 0x25760ed850292b7)) (q (w 0x122e245830709ad 0x25624afc1090d89 0x132424f4959892a 0x14124b0c5130286) (w 0x248a4b1c50b039a 0x126c23f4965832a 0xbe421c496782a6 0x25ae1d9843492d3)))) (q (q (q (w 0x1a9a4b6c3f31275 0x19642e8496f81d2 0x25c61c686598a5a 0x194a4b9c6530a59) (w 0x14ac29686450c8e 0x25de28583f312eb 0x1a1a2d5c5ab0481 0x2b407f8979817e)) (q (w 0x147c21a838d0416 0x191c31985e90b9a 0xddc1f9852b0c8a 0x10d2056c50b06e2) (w 0x24541c6463387e6 0x2b4295808f0c8a 0x1ca2056c50b07e6 0x8b43fd88f909be))) (q (q (w 0x65449b81db0892 0x80a48ac7250e2a 0x56411084bb09f6 0x14bc2678137031a) (w 0x1a1c48a83b30e3e 0xe6c12680a3000e 0x142c28983710732 0x63612387230dc6)) (q (w 0x11bc296886d0bfd 0x2456394848910db 0x1c524bdc0a30d0d 0x634282897d83b6) (w 0x25fe084896c831b 0x25de25e841712ed 0x18c44c0c5430a39 0x112423785f90ca2))))) (q (q (q (q (w 0x133c244819f0976 0x25dc38f852f0e52 0x142c1b88399049a 0x25de39282470e46) (w 0x122423787f90a41 0x161a3fcc7250e52 0x40c0fa84350fde 0x7341f986c50126)) (q (w 0xee43438213082e 0x25dc28287130742 0x260e32b852c8fdf 0x245439249858c3e) (w 0x179c1798436922b 0x161c025865105da 0x150c08481f5128e 0x23c36283f30e26))) (q (q (w 0x73420b87ef0736 0x1c740c689770a0a 0x1fbe29789148b0f 0x11ba4c3c6c50846) (w 0x9344c3483b9076 0x161c38f890d0732 0x6344bb85010892 0x63638e82470e46)) (q (w 0x17433281070fed 0x22d417986c5113e 0x161e13682e905e2 0x135c30ec9850c39) (w 0x2474394848912ef 0xba417985870e3e 0x12f40c6892504da 0x4344b6418d8e4a)))) (q (q (q (w 0x1c7c34384210b0f 0xe641d0890d0772 0x174248ec2470e46 0x2844b849878bde) (w 0x108438986c512e3 0x2b4282897d04aa 0x262625e842104aa 0x26224c5c195105d)) (q (w 0x1fba4c4c71b116a 0x263e280898d8892 0x67c25d844910d9 0x1c8c39484cf0912) (w 0x1c64210852f048e 0x1c6c4c4871f04aa 0x63438c826b123a 0x1a9a0c6c7250e3a))) (q (q (w 0xfac427c6e3109e 0x1efc135418d831a 0x1efc38c491d8732 0x264637187be9313) (w 0xac4018803b12dd 0xdcc1bb82471322 0x1a1bbc4ad0a02 0x1b8c1bb896f855e)) (q (w 0x18d426b418d831a 0x167c2c743778fba 0x14b40fa865b1327 0x265e08b8446932b) (w 0x150c29687f10a39 0x135c49484329333 0x267611387149337 0x133c0a1896703b9)))))) (q (q (q (q (q (w 0x267e229819f1316 0x5140a981f90e25 0x13240a1849b08fe 0x16242db87b70e52) (w 0xfcc29586450c8e 0x23c25e87230dc6 0x11fc0ff815683f3 0x133a2c4c45312c2)) (q (w 0x1c7c2c481370a5e 0x267c25d829303f2 0xe6c12682670e32 0x1b8c39182470732) (w 0x7341b885130a16 0x63422985010a12 0x11f43df826883f3 0x67c4b085898976))) (q (q (w 0x2b2322c453026e 0x934297871f116a 0x133c0a1849b08fa 0x7e438d89250c8a) (w 0x1c8c12384bd0e3a 0x114c28085130dc6 0x20641f140ad831a 0x14041b980ad125e)) (q (w 0x2b6371818d08a6 0x1a0c6c26b0731 0x10cc185866500ba 0x14b432786510bce) (w 0x122c4ad41f98dc6 0x193c32886170917 0x1b8438b852d03f2 0xbb439287290e42)))) (q (q (q (w 0x185c245843283f3 0x14b432786510bce 0x1ca439086e10e2e 0xe841cc448b8e4a) (w 0x1c6417e848a8a27 0x9b417441f983f2 0xd44c581968917 0x1efe21186c48c8b)) (q (w 0x17fc30f86570a5a 0x12ec224848908de 0x1c9439486e30c8a 0x18c410189808bff) (w 0x11bc0ac85f90ca2 0x7a428a84890272 0x1414284850b0892 0xba4176824d0bfe))) (q (q (w 0x1c9439487230dc6 0x17e60f2851482b3 0xe6c38d45ff8e46 0x148423783a104aa) (w 0x194431b86310bfa 0x26543278655011e 0x122438985430a5a 0x17fc280844912fa)) (q (w 0x10843928729039a 0xb3426581590e32 0x1c8c12582c7098e 0x142c4cc45ff815a) (w 0x22bc10148198912 0x7a428a81391032 0x1c6421085ff0a0a 0x132c16682c702b2))))) (q (q (q (q (w 0x92c26387250e52 0x1c720acc723015a 0xb1c0ac84cb87c6 0x1c8c056824b05a2) (w 0x14042fc850882b3 0x5642ffc4530bf3 0x7e2056c723015a 0x10da0acc729097a)) (q (w 0xfcc0ac41f992be 0x56620b82b7059a 0x67c25d84ff1339 0x2b43918159099e) (w 0x239c1c441598e3e 0x206617e825509ae 0x3fc06280e50d4d 0x179c2ee863307aa))) (q (q (w 0x172c2e786510c6e 0x122c38c82550712 0xda438d88b509be 0x92c1f9834b06da) (w 0xcd43918159098e 0x1c7c20b8725015a 0xe2412a898882b3 0x176c32385cd116a)) (q (w 0xd2c38d83f307a6 0x56414982c70496 0xcd439186e3082e 0x56638f8725015a) (w 0x1c622e6c0a101ed 0x22d424488190916 0xb1c26382cd0e52 0xd3438d824b0832)))) (q (q (q (w 0x1c7c0ac871d069e 0x2b419a84bd0e46 0x84c3f541598e4a 0x108c30e45dd8e26) (w 0x1743da86c509b2 0x18ce37182ed000e 0xe841de89350d0d 0x239e08b86869033)) (q (w 0x136429087b5042e 0xe7249ac6170c62 0x454353496184d6 0x185c26c87b51303) (w 0x111c296864f0ca2 0x18cc38c84211032 0x1ca4244834f0e3a 0x18fc2d046338e4a))) (q (q (w 0x144422882410be6 0x135c3ee846f05f6 0x17bc30b86310c02 0xe242e585d10ca2) (w 0x20ea2e5c2550912 0x179418085f508a2 0x1a1c08b85a90cca 0xe8c1d584470482)) (q (w 0x9542e583a10752 0x1c6c24587191242 0xb1c16882cd0c66 0x1c843708717056e) (w 0xcd425e84a109de 0x1ca42448159015a 0x76c2ee45cb8e4a 0x3a434380db0756)))))))) (q (q (q (q (q (q (q (w 0x12b428186a70226 0x1ca4244848b055a 0x249438d836b06da 0xd3422387250696) (w 0xd9c1b484cf034a 0x172c0ac80ad0496 0x21ac49a44ad8e46 0x44c35345d18712)) (q (w 0xeac319c6870bbb 0x1c6412a85d11033 0x1ca42448447095a 0xd341a589250e36) (w 0x1c8c125836706d2 0xcd439281590b96 0x25da256c4bd015a 0x12f4394848905e6))) (q (q (w 0xd341a58925095a 0x2b439185cb0496 0x5660ac852f0e4a 0x1992256c48908dd) (w 0xa4c25d45cb822e 0x20ee0a9847e8ba3 0xb4425d888507d1 0x1c741a6824b058e)) (q (w 0x67c24f85889313 0x9a423e4589826e 0x12124ccc4871317 0x1c52404c47d1012) (w 0xb1c25d899f832a 0x1b8c1a5824b000e 0x268622980ad0e46 0x26841e283510159)))) (q (q (q (w 0x162426749a382b2 0x268437189a3048e 0x26240ac872308a6 0x114c05687230dc6) (w 0x1914176458982b2 0x114c00382ad0976 0x9a40ab84848c8b 0x262c24d814303ae)) (q (w 0x137c322498988a6 0x140c4c484c90dc6 0x131c125834b06d6 0x1c8c37185890992) (w 0x2b60ac8453015a 0x10ca0acc10f0cc9 0x23e400345898fea 0xa8424546458dc6))) (q (q (w 0x23f24c4c24b10c6 0x268638e88fd854a 0x1f1a24ec1730939 0xe6440882e9062a) (w 0x18dc2fe846f049a 0x12e4391852d0caa 0x92c15084b30892 0x122420b80ad0e46)) (q (w 0x221448449a38e3e 0xa8425c89a30e3a 0x1c8c12580ad0dc6 0x16a62d48240910b) (w 0x15bc23785e504a2 0x594280812f0892 0x148426e850b0a22 0x18ec30086210fba))))) (q (q (q (q (w 0x122421985ed0bde 0xa941f145ed85fa 0x17b41f683f30e3a 0x1c64493818d0742) (w 0x1b8438b871f110a 0x92c15b87250e42 0x1a1a300c7290e46 0x108c2964621842e)) (q (w 0x1f263e484b8910b 0x268e37182a10622 0x84c44287f10a41 0x269622485008fe3) (w 0x17e422482170ff1 0x21642bb47f98e46 0x144410c814b0482 0x17f43ee852108e2))) (q (q (w 0x195432886370c62 0x1b143f888850c9e 0x122439086e10e2e 0x96439185f90892) (w 0x1c9439487f904a2 0xe841de86871342 0x18044d18719031a 0x1c8c12582b7015a)) (q (w 0x96617985888433 0x17b438c82a10916 0x1b8438b88b507e6 0x107c39282b70e42) (w 0x95443645778e36 0x15dc38f89890e32 0x1ca4244824b083e 0x1c8c2fc84490e4a)))) (q (q (q (w 0x17b22bbc2190e36 0x1c7c38c8921116a 0xfb416584010916 0x15dc38e82a507c6) (w 0x1c8437087170432 0x1c8c12582b70e4a 0xc4c3e442198e52 0x92c05686e30542)) (q (w 0x24ea2bbc2190e46 0x18061d085ed92be 0x17b23e4c71f031a 0x15dc3e488b5082e) (w 0x14bc38f841707e6 0xe444f42198432 0xa9405684b91212 0x86438e87230496))) (q (q (w 0x15de47082408433 0x7d438947c9868e 0x17862f785e08fe3 0x193c32885e703f1) (w 0x3541f547f98a5a 0x21b6111871490b3 0x16ea470c4b907d6 0x2840fa4985930a)) (q (w 0x268e48e84b29343 0x269e39288050e51 0x24844d4c3b70319 0xe0c2904927924e) (w 0x25f4389854303ea 0x19442cf86310b1e 0x1224296864f0cb6 0x1c9429787ef0e52)))))) (q (q (q (q (q (w 0x25fc3624383839a 0xe0c2c7c71f116a 0x140422485050e36 0x12cc01e82b092fb) (w 0x112448a497f896a 0x130c1fb852a9357 0x190c2d08241135b 0x193c2f986510c7e)) (q (w 0x269c29684510752 0x1c8437087170706 0x14bc39484a109de 0x150c0a282028707) (w 0x17f428e84710416 0x195432886370c62 0x1424224852d0c9e 0x14bc39484890706))) (q (q (w 0x864285872506b2 0x163e38d897d0b1e 0x142227dc4fb1345 0x9344c784fb1356) (w 0x1b8c29783b70732 0x12e227dc219015a 0x1b8c48e8007133e 0x161c34345a1815a)) (q (w 0x1c8c2d083a10fb2 0x13ec38f8219048e 0x85c4bd44fb8b1e 0x9544c745878a86) (w 0x1c941ff88070e32 0x123c17a87c88b1f 0xe2423782db00fa 0x173c2fe85bb071a)))) (q (q (q (w 0x195432b86370c3e 0xa4c2d0c52d04aa 0x13bc390871711c2 0x1a9a2ddc71d06b2) (w 0x1c6440385cf880a 0x163c38f88b50b76 0x2b428085050892 0x13ec38e87250432)) (q (w 0x172c22345fd8e36 0xb6a2e5c2f30602 0x2604332461f930a 0x187c1798301088e) (w 0x1c9412a852f0e52 0x1c8438b85a08c3f 0xa4c10c835909de 0x12d22d0c4fb0e4a))) (q (q (w 0x1684224850910da 0x1c6430f871f116a 0xf8c1f388070526 0x86405685fd06e6) (w 0x168638d84fb0e3a 0x112438f85bb0e31 0x1404282858f100e 0x16841d0837106de)) (q (w 0x86439280ad0e36 0x6322c7c4fb0e3a 0xedc1ff85a1900e 0xdbc4b783e28b77) (w 0x1c742c786e3031a 0x23822fec21909f6 0x1c7405685fd0552 0x16822fec50509f6))))) (q (q (q (q (w 0x163c2fe837106e6 0x13ee10c84fb0e3a 0x106440383ff0e3d 0x1c7220cc71b124a) (w 0x10642dd858f8f7e 0x86427d88d9124e 0x22143f984368433 0x24f41ea441987e6)) (q (w 0x95416d44fb8a5a 0x12cc37189048b43 0x8642ddc88708a6 0x99c1cc4219815a) (w 0x16ee05685ba8bfb 0x239230fc05301f1 0x1a9c29180e5022a 0xf4c1ec80c50706))) (q (q (w 0x194432386170bb6 0x1224296864f0ca6 0x12cc149852f0e52 0x1c9419a80ad09fe) (w 0xda41b683590e3a 0xe0e10c87230496 0x176e39282550fdd 0x191e179831f0f81)) (q (w 0x185c323880d0915 0x193c48a8651049a 0x1c6429787290a5a 0x1c9438d86e30bb6) (w 0xe0c2818449124a 0x864391824b06d6 0x11521c1c9250e36 0x4ac0ef4455825a)))) (q (q (q (w 0x55e093815683bf 0x11620aec12702b9 0x4a40cb4459825a 0x6660948198832f) (w 0x7720adc12702b5 0x11a40f441dd8256 0x1456234851483d3 0x133a24fc465093d)) (q (w 0x4ac42144cf88ce 0x66e094819a8257 0x97a24bc45d092d 0x48c0e9425f8472) (w 0x74609181d083a7 0x13120a5c11f0295 0x8f41a344c588be 0xd0e11e8342868f))) (q (q (w 0x60a1a2c23d0689 0x47c0a641838242 0x97611c825c829b 0x113a12dc23904b5) (w 0x494226444f824a 0x11460928450889b 0x255a2edc41d1081 0x4b44594647882e)) (q (w 0x194611d89428c9f 0x2532329c41712d9 0x105c4284655847a 0x106620e8418882f) (w 0xa29ec53d0005 0x14dc001453f8a7e 0xe29c80028a6f 0x4ba29cc567025d))))))) (q (q (q (q (q (q (w 0x15ac09745678ad2 0x4be2b7812e8ad3 0x9022b5c5a30481 0x16cc13f42418b4e) (w 0x14b632d852c84ff 0x155a13fc63704fd 0x167c2ac45578bde 0x15be31f85f28ab3)) (q (w 0x15e22b9c63f0ae5 0x19042b345798c7e 0x15ae320856a8acf 0x15a229bc62f0a6d) (w 0x18542ba45698c5e 0x167e30a85c28aeb 0x902001c6150005 0x17942d742418c2a))) (q (q (w 0x14f62f2853c8b47 0x16122d3c5e50b51 0x164429f45858b22 0x49e09380068a7f) (w 0x1a09ac135000d 0x474003412d825a 0x4a60948006823b 0x1a099c133000d)) (q (w 0x1c0400345918dda 0x16be36180068b53 0x1a2d9c707000d 0x1c3400345c38e22) (w 0x17be35280068bcb 0x1a2f9c70b000d 0x140a140078cc6 0x50e11f844e800b)))) (q (q (q (w 0x1142226c23f0899 0x116c0a1444f847e 0x113622d844c8287 0x1162227c45b089d) (w 0x109c2e6445188c6 0x173601c864e88b3 0x20a230ac42712e1 0xd341c1462f90fe)) (q (w 0x1c8c10c824b0696 0xea41d185a68707 0x17d431fc3890c6f 0x245442f844f10d2) (w 0x13bc38b87210a5e 0xe0c15b83350942 0x262438c82550432 0x1c9439189250e36))) (q (q (w 0x227a320c383048e 0x1f02327c2ed006a 0x22a32bc2f3064a 0x1a9c08980e903c6) (w 0xb141ec8447018a 0x13fc25982930592 0x22e3df8247066a 0x256a0f1c40b0d4d)) (q (w 0x148428e85250a4e 0x934128839d0b0e 0x22c2818449122a 0xadc37087170e42) (w 0x25cc44687e90912 0x22c432b885f0fa2 0x1c9439487bf1306 0xe841de87e484a3))))) (q (q (q (q (w 0x196e12682e88593 0x1c6422482a1122a 0xb2404582510a06 0x195c244885f0fa2) (w 0x223439489831162 0x22e3df872512e6 0x14742c384fd0a85 0xb24045850b03d2)) (q (w 0x1ca4244885f0fa2 0x2b412387250a5e 0x19041c182190f7e 0x3d4170408b8e3a) (w 0x21a442583d9071e 0x25cc42f8983111a 0xa944c684b284a3 0x262425989331242))) (q (q (w 0x22c1a782a50e36 0x91c10c80ad0e46 0x1682045c5bb0706 0x12fc26b42c98532) (w 0x22c39384890707 0xb2438c44fd8e52 0x4aa2d0c2f3063a 0x8bc28e412b83f6)) (q (w 0x22c431884d90b77 0x1efc320c9830fd2 0x1ca42858489097e 0x1c9422a852f0a02) (w 0x198e04587270e3a 0x212c45885a109f9 0x1c6c04587271306 0x1c94391824b0696)))) (q (q (q (w 0x239c3da44fd85e6 0x22c449a84d90756 0x13f44c187e9088e 0x14bc39484bf0912) (w 0xd2c1b3871b124a 0x1c9438e866306d2 0x1c8c125808b0e4e 0xacc155882e89fb)) (q (w 0xd341ff850907c6 0x1154391824b09fa 0x1441744fd8116 0x198e13b87fe8b43) (w 0x1ffa352c217046d 0x164a361c48f0922 0x1f3c1ea46e38fd2 0x136a376c973111a))) (q (q (w 0x14f42c147018c3a 0x161c0a282068e0f 0x1484239820b0a86 0xd442d5827704e2) (w 0x135c26c81b90a82 0x185c31888030a22 0x1c843f489830c82 0x1efc24486e10e2e)) (q (w 0x14bc39485f9097e 0x1c9422a87230e3a 0xadc123808b0e4e 0x248430e470b89fa) (w 0x4ba386c3110cae 0x136431b87118372 0x1c843f48617126a 0x122a3dfc6e10e2e)))))) (q (q (q (q (q (w 0xe841c447c9853e 0x1f843df8987088e 0x1f2438c892104aa 0xd3c244871b0e1a) (w 0x17e439484bf066a 0xadc38584010a5e 0x115439184fd048e 0x13f604587270e4a)) (q (w 0x1422385c3691259 0xad2386c50306d6 0x1f3e17782e9006e 0x1ca44a4860d1305) (w 0xacc38e47e58e4e 0x1c6449084210696 0xd341a589248fdf 0x203620486a68fe7))) (q (q (w 0x262c28584870c81 0x12fc3f284490a02 0x1f92414c7290e4e 0x7fc23f48418a5e) (w 0x26543208713090e 0x140428581cd011e 0x161c42084490e1a 0x1c7414c88290736)) (q (w 0x1c6440684bf0566 0x1c8c125852f0e52 0x2106045872709fa 0x2022421c4490fc9) (w 0x1c7414c884304d2 0x1c64391834d0696 0x22c39384fd0a5e 0xedc14c882890a3)))) (q (q (q (w 0x214415988410e3a 0x22c3938719101a 0x14bc391824b09fa 0x21063da84da9053) (w 0x14fa428c2f3063e 0x1b1407d809f0136 0x1efc02584930b56 0xa4c14b829d05da)) (q (w 0xd6437087170e42 0x185c42887e10a92 0x14bc39484bf0fd2 0x12542a047bf81fe) (w 0x14042fb850b0c82 0x1b8439084490286 0x1efc265486d89de 0x111c43687e50526))) (q (q (w 0x1c6c3f4861710a2 0x12fc406846b0bfa 0x132e29787270e52 0xe34362809f0ca9) (w 0x124c01582970712 0x1484253871d049a 0x21a430683e305d2 0x217c4c182930c62)) (q (w 0x85c22487e50fd2 0xdc438d86870a02 0xe841db84410782 0x1b84390880d0996) (w 0x14bc3948727097e 0x129c0c0899c852f 0x12fc265c44909fe 0x1c9c4c1860d0e52))))) (q (q (q (q (w 0x93440c83888f7f 0x214422387bf1012 0x1fa442f861710d2 0xda41a583670e36) (w 0x13f44148297066a 0x1c9c25f87230496 0xa5e29787290116 0x24923dfc80d0fdd)) (q (w 0x1fbe1b783ff0bfa 0x20664928897113d 0x1fbc40c83b70bf9 0x22c14b87f30f7e) (w 0xa5e391824b09fa 0x112416d824d1011 0x1c8c3f087e50b7a 0x1fbe24987fe8f7f))) (q (q (w 0xcd44d247f3892a 0x93422488089033 0x222430382db094a 0xc943da84db0c2e) (w 0xc0446b482985e6 0x1a1c33287b5042e 0x1a9c07f8113022a 0x12fc41481e3088e)) (q (w 0x1c8c14c852f0e52 0x22c393829709fa 0x21fe37182369053 0x1a1c3da8885842e) (w 0x3fc3538113022a 0x78c46bc4471167 0x1c64188852f0e52 0x26620f1c2971052)))) (q (q (q (w 0xcc09348298892 0x8ac47c882e91c3 0x129c38a85050302 0x17e429584490a16) (w 0x9341c483350792 0xa4c14c871905d2 0xcd441048e58e46 0x239e22485f91012)) (q (w 0x21d44c388e51292 0x1c6c4b987e10c12 0x239639484bf0e46 0xa4c14c885d0e31) (w 0x21b41c88808920b 0x11ac39187e50892 0x24143938729097e 0x13f422088e50e4e))) (q (q (w 0x78c1d08297048e 0x17220f1c08b0e4e 0x14bc0f1486d8a7e 0x1c0625f870083c7) (w 0xc9419187290f6a 0xa5c045872705e6 0x934265880891cb 0x1c8c1f183350712)) (q (w 0x1f92265c729097e 0x1c8c265829311ce 0x261c4b986090e36 0x111a265c7270fc2) (w 0x132c1d083ab0c66 0x100412384fd0e36 0x239414b81e30e3a 0x1c52265c08b0a5e))))))))) (q (q (q (q (q (q (q (q (w 0xa4c42144fd81a6 0x132c1a783e30bf2 0x91c04587230a5e 0xa5c0f1871d0802) (w 0x78e16183e28117 0x132e1f182a7113d 0x163c200888f069e 0x3da045c2970116)) (q (w 0x194214bc7e10a92 0x10841ea83d70682 0x239612682da8c67 0x2036391880d0495) (w 0xf4c27984a30a55 0x16d416d48e790ea 0x73427b45b589ae 0x24164b986ed119e))) (q (q (w 0x2541c58563046d 0x1a1c36283ab042e 0x3fc08a81130f6a 0x67c2e885b48ac7) (w 0x9544bf84bd099e 0x1ca439284570912 0x93431f45b58e32 0x112422688090bea)) (q (w 0x1f84467898709e6 0x26b22e8c46b12e6 0x16d43f485d10c86 0xf1438b87210e46) (w 0x143419e84a10e52 0x16d6179808b0e56 0x21ac178824d071d 0x8dc2cd85930096)))) (q (q (q (w 0x18fe38985430142 0x1a1c48ec08901c9 0x4140bd8237042e 0xc7c332842b0d8a) (w 0x1ed435386e3088e 0x92c22385b5063e 0x1cac394880d0e46 0x158c353417b8116)) (q (w 0x1cac19e817b0b6b 0x1b120bdc7290116 0x23941cc492181ee 0x2672472c3350792) (w 0x11244bf84cf033e 0xf1427b84f3039a 0x130c3f9851c924b 0x23941cd852b0b0e))) (q (q (w 0x233c2de8925066a 0x25cc3f086310c86 0x1c5c39087190fd2 0x1c8c12583590dc2) (w 0x22c395850d0e52 0x1fce406844705e6 0x12ec472c19f099d 0x115c496c4b3124f)) (q (w 0x24ce1cc85fd05c6 0x82c2c3821712f1 0x8dc08286c4926b 0x24cc1b689350dc6) (w 0x1fcc18f86650f6a 0x2034391824b088e 0x22c0bd871b0e52 0x1c920bdc7291166))))) (q (q (q (q (w 0x23c1ce47f39012 0x24d64c587249267 0x1c643dfc2990f7d 0x185c24488510e4a) (w 0x111c17987e90c82 0x22c395850d101a 0x5ec3938729097e 0x24e20bdc7291166)) (q (w 0x202448f4851842e 0x112438982050412 0x23c04b824d039a 0xe2c1c484f709e6) (w 0x147c318886b00d6 0x1a1c1d082170a1a 0xedc38d833d0782 0x1cac391824b02f6))) (q (q (w 0x20a428d417b8116 0x169c30943c189e6 0x181424b4829898a 0x14bc0bd48b38ace) (w 0x247e01b889e82f7 0x252249ec2a907d1 0x143422587dd1176 0x150c09382029177)) (q (w 0xdf40e689390416 0x202422484f309ea 0xb6c12682550e4a 0xf8c1f382930076) (w 0x217c314850d0e46 0x1fca2a1c7e10b7a 0x1fce391824d04aa 0xa4c4a1c84f07d1)))) (q (q (q (w 0x13cc22487f305b6 0x18a42de8543066a 0x143438c885f0fc2 0x112c392454385e6) (w 0x1c9c22887e51012 0x201c14987f385c6 0x2536395872307c6 0x1fa43f186171055)) (q (w 0x25b60ef820292af 0x227c09c817101aa 0x255a4b7c0c3003e 0x22c39586c5020a) (w 0xc7c3da866505e6 0x1fca4abc80d088e 0x1cac39182930552 0x25bc10587e28fe7))) (q (q (w 0x2144082863f0d0e 0x1fcc1f489570d8a 0x1ed44a6833506da 0x92c2a1831f0cca) (w 0x22c39587290e46 0x5ec38e880d088e 0xf9c01d889e8a87 0x1f8e1a4863f87c6)) (q (w 0x150c31f83350b69 0x92c39487e30e36 0x5ec38e880d0e46 0xd9c31f45438a5e) (w 0x92c0bd871d0a86 0x227a0bdc80d0e46 0x1f8c44745438556 0x1c8c125817b0b1e)))))) (q (q (q (q (q (w 0x130c3ff417b901a 0x1f8e22888088b6b 0x9723f9c33d0e35 0xfa212ec53f0b62) (w 0x255e149880d818a 0xe6a496c2a91259 0x151c26e496f866a 0x1a943434547846e)) (q (w 0x45407f81130f6a 0x25c60e682288d4b 0x1f441e04979818a 0xf064d3885f0c52) (w 0x24fa4bdc5770689 0x4412f493f8532 0x25f617e858884bf 0x200428d816b092d))) (q (q (w 0x10dc07786c4892f 0x16f442483d705ba 0xa644b987e1111a 0x261619a83d29303) (w 0xcd4259829307a5 0x97a4c4c21908a6 0x15ac16e82db0b5a 0x14aa216c3b1085a)) (q (w 0x59428e498d90ea 0x14aa4c7c49509ba 0xbf40fc4999897e 0x1f6e3ed86c4933b) (w 0x10bc2d387111059 0xfc41f787db0762 0x21243f482fd133a 0x1c8438b86e10fc2)))) (q (q (q (w 0x1c461aa8398885f 0x20a2262c4c50a55 0x143421b852b05ea 0x21d438b872112be) (w 0x1f6e1d683b112e6 0x2676132849908f9 0x32417080570a7d 0x1c5c1cc86c5049a)) (q (w 0x260417a85ab0dc2 0x24fc1eb83350682 0xec41d687db0532 0x1c5c39083a1116a) (w 0x21242f085bd085e 0x14344a8442f8fc2 0x217c42487d1085e 0x112427a442f8fc2))) (q (q (w 0x10be1f9842e8fb7 0x254639482fd0ff1 0x1b1406385c70689 0x223417a83d70482) (w 0xa6449f89731302 0x26724c0c7170e42 0x2041a2499f88a6 0x26964cf80ac9347)) (q (w 0x191e32389a307a5 0x97e16e825f05b5 0x191c22782d508dd 0x9042d385c70bea) (w 0x14ac21b851705ea 0x23cc44688751092 0x1c9442f89730fc2 0x1c5c39084bd134a))))) (q (q (q (q (w 0xeb44c087270e56 0x8da4d1c3b1074e 0x121c28c84ed036a 0xbcc16ac2d508de) (w 0x21244c484370e4a 0x25042ce88f3111a 0x14b442f89730fc2 0x17d42278219066a)) (q (w 0xd2c12582b70b4e 0x1c5c39087230432 0xeb44c087270e56 0x26264d183b1074e) (w 0x9042e382d50c8d 0x212421b82f305ea 0x1f842ce88f3111a 0x1124296885f12e6))) (q (q (w 0x90c4cf897f0e4a 0x260439389a31312 0xf1416987170e42 0xeb41d383b10e56) (w 0x10bc45a895112be 0x114c25942d58bda 0x191e132839c885f 0x21244a8c95f0871)) (q (w 0x260639482fd0fc2 0xe7216ac3f305a9 0x7c40a549898146 0x11cc29081630012) (w 0xbe4247827f05be 0x1c5c39085750482 0x1ffa0a5c7d111e6 0x24e428d816b091e)))) (q (q (q (w 0x52c2e383470a1a 0x1b8438b872107f6 0xd743f085bd0fa2 0x21a41c4838d00fa) (w 0xb6a0a5c25510be 0x14fa0b1c2bd0576 0xb7c16d8027001a 0x1c6c16a814a804f)) (q (w 0x3c4362414b916a 0xd1c01385c883e3 0x93c1c4838d00fa 0x1f4424b402785f2) (w 0x1344293827f90be 0x9c390856b0c0a 0x217c43487e10b7a 0x9e1fd87170dc2))) (q (q (w 0x9fe2b5860504fd 0x10e41c681f105bd 0x143413f82f9049e 0x1c5c390802707f6) (w 0x134445a871b05aa 0x16f442f88690296 0x9e1fc87e11092 0x3440a5c2af07d1)) (q (w 0x11ce0e687da83e3 0x14344c787ef0a35 0x260c458885f0fa2 0x15d6157889e892f) (w 0x9e45a80271301 0x13d427980830685 0xd3c4cf82188687 0x131c15284b28b8f))))))) (q (q (q (q (q (q (w 0x1f6e27e83e88c0b 0x143413f82f912a1 0x1f8442487170e42 0xaca3f7c46b09a2) (w 0x1cac1a785c70996 0x9c1f682d30fde 0xfe41fd82d50e3a 0x1b84390812e8997)) (q (w 0x146c248848f0b4e 0x1f4438b87210a1a 0x171e1fc83fb10be 0xfb431fc34f0c7d) (w 0xbf42e3827e8fdf 0xfec38b872105f2 0x1c9213fc50d07f2 0x1fbc39584cb0b8e))) (q (q (w 0x132e16a871d004e 0x9fc26584970e51 0xfec1fc87ef0e56 0x1c7437087170e42) (w 0x1f6a13fc02705aa 0x1c5c390842d0526 0x10b61f683ad06f2 0x112c39385750fb5)) (q (w 0xfec38e83ed085a 0x18a42de83430d4e 0x1bd42e2885f0fc2 0x1c5c39083fb0a1a) (w 0x10b61d683b106f2 0x1292265c08f1241 0x9a160c2c10576 0x1cac13f82d5085a)))) (q (q (q (w 0x1c741f680270c7e 0x34420a402785aa 0x9941cc427f91de 0x10b601385ec882b) (w 0x1c8c2ff82450431 0xfac06886a68b8f 0xd0a3edc89f055e 0x171422684c5108e)) (q (w 0x169c37a85f50c26 0xcb40838664898b 0x212414884370d8a 0x28c0ab862d003a) (w 0x11241ce848309e6 0x92c4ce82650932 0xd2426282b705ea 0x1c8c25087db066a))) (q (q (w 0xec41d087170e42 0x1a1c38e83ad074e 0x11ac28684d10766 0x24242e7824a803b) (w 0xe6c26580c507ce 0x1c52148c3a10e46 0x13dc0e6884f0452 0x152c2868291066a)) (q (w 0x10c442f86290a5a 0x17141a184a304be 0x13042b586f50b5a 0x18a443a85bd0a56) (w 0x267442f89730fc2 0x11ac00e872708a2 0xec438e87170e42 0x1cac28683ad074e))))) (q (q (q (q (w 0x12f42ba84b2803b 0xd0a196c50d0a56 0x1c9c22584c10aee 0x18a443a852b065a) (w 0x1c9422b885f12e6 0x1c84395850d003a 0xe9c1d8871d0e2e 0x91413f401d875a)) (q (w 0xd3c10c82af0486 0x152c4af829084ff 0xe841cc82650a5a 0x115438585f88523) (w 0x18fc44f827f0522 0x10ac391801d069e 0xb5438e88b5004e 0x9c3fc401d885a))) (q (q (w 0x7600e872905fa 0x23ba013c50d1331 0x3540a5429181a2 0x67c12184ce8297) (w 0x114c21784bb015a 0x1214142847e85ab 0x10b609b8156865b 0x114c21782c512fd)) (q (w 0x128e2c580f68863 0x8b2262c1cd03e9 0x33c11544cb905e 0x8da2bbc1950aeb) (w 0xd4c47e45c58b26 0x14bc38f45cf848e 0x195c2234613803a 0xf042e883a10e4a)))) (q (q (q (w 0x1ca42b189831162 0x1c8c0bd82b70c26 0x1c7c16987170e42 0xcf4250850d003a) (w 0x24921e0c71b0e3a 0x90c297885f0c52 0xcf428682d30782 0x7438f871b0e3a)) (q (w 0x95448a43c18d4e 0xcd42fc45638e4a 0x171c14989848ba3 0x11242e842d585aa) (w 0x18b604f86508ba3 0x24d231fc2550711 0x12fc32084870912 0x1cac286872708a2))) (q (q (w 0x24141f683c08fb7 0x1f6c2e7871d067a 0x1c5438d82d302f6 0x1cac28686130e52) (w 0x24e21e0c01d0e3e 0xe841e185cf8c42 0xa4c1be82da8c43 0xcd419c83e3092e)) (q (w 0x11f4261844909e6 0x1f043da872509b6 0xbcc195828b0502 0x1c7c37087170e42) (w 0x217c314871b003a 0x260c45887e10b7a 0xeac42844978a1a 0x188424b84468fb7)))))) (q (q (q (q (q (w 0x1c6c3ed86870bba 0x1a9a24bc01d0e3e 0x1ca424b87ef8806 0x7438f872b0c26) (w 0xcac42044978782 0x1c9c2e58447097e 0xcf4482892507da 0x1a1c2ee84970e3a)) (q (w 0xf0412186210fb6 0x1c7c169872b0a1a 0x18a438a871b003a 0x1ca44c188b110be) (w 0x15bc0a143c18c26 0x1c9c14c85390fca 0x122424a872505aa 0xf0c34382170a42))) (q (q (w 0x1f4437087210742 0x1ca44b9888d10be 0x7438f808b09de 0x172e25f8726892f) (w 0x1c943eb884308f9 0x14841f484890526 0xa343438217109e 0x1ca41d083c30506)) (q (w 0x1f5c2e545dd8116 0x1f043da872509b6 0xbcc195828b0502 0x149c40045cb8116) (w 0x1a1c38e8217092e 0x111c1d083c30bba 0x1c7c045885f0fa2 0x17444a44497803a)))) (q (q (q (w 0x25cc3048299127e 0x25fc0c584ce8ba3 0x158c15884490976 0x174439382d50aee) (w 0xfb435384030e3a 0x223438d82d30e46 0x1c54309872912e6 0xf0404582450486)) (q (w 0x1a9a0c5c01d0e3e 0x62c24b82d58d4a 0x7438f83c10b96 0x260c458852d0b3a) (w 0x24120c5c6130e52 0x111a1e0c50d067a 0x135a24bc28d0516 0x250a2b1c2f70986))) (q (q (w 0x112427945dd854a 0xe64392833508fa 0xbcc19582810f82 0x5ec4868497088e) (w 0x18a445882d50bba 0x14b442f89830b3a 0x62c391852f0e52 0x1cac286801d0e3e)) (q (w 0xe841de85ce892f 0xfa4149825e8b9f 0x1c5409780d30b46 0x122424a849305e6) (w 0xb5432084470d4e 0x173c2978729097e 0x14b43f0859d0b7a 0x1b8439084970e4e))))) (q (q (q (q (w 0x7438f818b06f2 0x1c7c3f7872b0a1a 0xf243194497803a 0x13cc028833b07a2) (w 0x112416f82db0926 0x1ed4259824d09ba 0xb3416187110cca 0x1b843908247064a)) (q (w 0x168e179871d0e56 0x177612282810e21 0x168c39287bf0e4d 0xbcc2ee817b0cae) (w 0x16f445882d5088e 0x173c2ce8629111a 0x217c4b987e11306 0x62c30987290a5a))) (q (q (w 0x1cac286801d0e3e 0x1c4216ac4970e3a 0x25fa2d1c24504ca 0x102c0bd85a308ae) (w 0x14ac39386a7097a 0x25cc2e78875004e 0xb541f686130e52 0xb4c395850d092e)) (q (w 0xb5600e871f0316 0x1ca446b861d0b95 0xb5404583bb0a5e 0x125e00e871f0316) (w 0x17e412682651355 0x914391834f0f66 0x172e04583bb0a5e 0x1c9c38a8577113d)))) (q (q (q (w 0x104c1f687230ba2 0x172c38e8243048a 0x125c045852f0e52 0x7438f818b05aa) (w 0x62e0ed887c803b 0x13ca16ac08f12dd 0xd4c1594497889a 0x17460ed82028b97)) (q (w 0x177620384050495 0x12cc25d82d111c9 0x18763fa84368c27 0x77a310c15708fd) (w 0x18ce104820703c2 0x12ca32bc20b046d 0xb2c3dd47b5898e 0x15e40c147bb86de))) (q (q (w 0x18a427941838a72 0x14c2cd457990be 0x1f6e00c80c08f7f 0x1f96122824702f5) (w 0x18fe32c833d0c7d 0x92a3f7c929086d 0xfb440648018596 0x21060ed8228901b)) (q (w 0x11ba421c2fd0705 0x1402423c4491006 0xa4c32d484f86a2 0x17641c483d310a3) (w 0x3b4362486b90d6 0x261c2f0838b07aa 0x2396133847c91af 0x241617482830915)))))))) (q (q (q (q (q (q (q (w 0x24ea490c367100d 0x235e19e87e111ae 0x65a300c6010e3d 0x5843ff4197833e) (w 0x6f42b3857a924b 0x15ee02e889e8acf 0xa4c17887c7096d 0x12de1cc833507a6)) (q (w 0x176425b82e30965 0x7438c84370bce 0x12f44c644b785e6 0xbcc21b84b70bd2) (w 0x17a648f82ee896f 0x1fe248fc26710ba 0xbcc30e47f985e6 0x24d62ee83e89253))) (q (q (w 0x250e12282610e21 0x12ec4a8c03505d9 0x143425b4981855a 0x179c224854c896f) (w 0x25342198809066a 0x217417982890f76 0x1c8c1d089a704ce 0x1cac286801d0e32)) (q (w 0x15361b789208513 0x248600e891f0e31 0x99c388857b1171 0x25341d08588929b) (w 0x2484179801d0e32 0x264447a494d8e3e 0x253600e8719129a 0x1c644c2c981113d)))) (q (q (q (w 0x7e24c6c457003a 0x1f84424898d05e6 0x24820fcc71f129a 0x1ed2490c95f1252) (w 0xc8425b47b58542 0x115c49d83a1130a 0x1c740fc895f1242 0x1cac38f801d0e32)) (q (w 0x251421684ce83f3 0x28c16583330972 0x1a1c411805d006a 0x16241ce83b3113e) (w 0x23d4133871f0512 0x7e4154885d05e6 0x17f2144c01d0e32 0xc6412583490a9a))) (q (q (w 0x1c8c42e82890626 0x7438c81f90552 0x135c4af87ee8513 0x12f439287290912) (w 0x12cc4c284df05e6 0x7e4154828908ae 0x7e600e87190e3e 0xa26154864507d1)) (q (w 0x98c14485dd0d4d 0x235c38e82a905d2 0x7438c872b0e46 0x266a12cc2590e36) (w 0xbcc26f87290912 0xaa425984bd130a 0x1c9422b88d70e3a 0x7e438d88b504b2))))) (q (q (q (q (w 0x1cac38f801d0e32 0x1394145880883f3 0x1c8c13388e5123e 0x10b645a85ec84b3) (w 0x1c7c00e871904b2 0xba212cc1f908a2 0x15ac2d644b78bd2 0x1c5443e889e89bf)) (q (w 0x18a428684f5039a 0x964392844b10be 0x7e639581f90e4e 0x11c212cc1b90a81) (w 0x1472272c491028e 0x28407d41ef83de 0x15ae19e886a8a9b 0x15ec2c4c29305d9))) (q (q (w 0x98410c83351282 0x98410c45ad896e 0x19164c882ec8bd3 0x23fa2f6c5ed0e3d) (w 0x9fc44f47ef858a 0xbb213fc34f100e 0x15ec3224823855a 0x1916179830b0cca)) (q (w 0x16b22f4c5e90731 0x10dc0ac8723102e 0x1c742f4834b0c8a 0x7438c871b04fe) (w 0xe8439481f90e3e 0x1fe448f41598bda 0x9fe00e8719116a 0x17b41d387f502b1)))) (q (q (q (w 0xc0c4ad41598e3e 0x12fc3f4861709ae 0x1c5c39081590e4e 0x1c9424483b10dc2) (w 0x1ca438f85ed04fe 0x9fe1c882e882b3 0x17ea2d6c2a105d1 0xc4c32745ed8626)) (q (w 0x1c8c056824b0972 0x240a189c5e90696 0xd2c10c45e98632 0x17b210cc7230496) (w 0x1c8c2fe891f0696 0xc4c15082188bf7 0xc6413084b68433 0x7343f842198432))) (q (q (w 0x142404780a30b0e 0x1f1c11543138736 0xa8c38a82ed00ba 0xd2c125889f11f2) (w 0xecc17986870626 0x11543918435086e 0x1fa42f3885f0a8a 0x7438c85fb0432)) (q (w 0x1ecc3e7431392be 0xc4c121831904c2 0x10b400e87190432 0x5640fc871f0c02) (w 0x7e6162862482b3 0x74210cc3c10e29 0x150c1f443138b02 0x1a9c00e871909fa)))))) (q (q (q (q (q (w 0xfb438f83f30e3a 0xa34404415982b2 0x5b40ab431988fa 0xf06166824a82db) (w 0x10e429084d5046d 0x1fa442487d10b26 0xe2a216c7e110be 0x1fcc1ec44fd867a)) (q (w 0xbb4177829304ce 0xf2c1c4871a8a87 0xbbc2a1824d04ce 0xe221e5c5e1130e) (w 0x9c3934543867a 0x5ec2b582a10c86 0xbb413382830e36 0x1c8c3f288631062))) (q (q (w 0x15ec1d0852f0e52 0xe84297850d134e 0x1c8c3f28863088e 0x56400e8719022a) (w 0xa0c2bd88308ad7 0x111c2b5872b0116 0x45439187e510c6 0x1c740ac801d0e32)) (q (w 0x269c1e587e08ad7 0xa0c045872b0a1a 0x1c643f288631062 0x5642978723003a) (w 0x1c742b5857b0742 0x1c8c3f28863088e 0x56400e8719022a 0x1f2c141817a8797)))) (q (q (q (w 0x111c1e5857b1062 0x45439187e510c6 0xf2e0ac801d0e32 0xf4c0af83370b69) (w 0x185c2f081c909b2 0x1fa43f081b50342 0x1c6c038806d0912 0x98414382930e4a)) (q (w 0x1c8441882ed04c6 0x1f9443186e10e2e 0x1ca4391801d0e32 0x57e13781590a5e) (w 0x57a0d0c82f0451 0x45400e87190af6 0x1c74205817b07da 0x57e0ac83cb0806))) (q (q (w 0x562137c2611121 0xa8422843cb8b9e 0x15ae121880905d2 0x15ac12686590a85) (w 0x85c3e9456b89de 0x15ac4a786870216 0xe844d383cb0e36 0x7438c87e510c6)) (q (w 0x564286852f0e46 0x250c10c871a8ad7 0x111c1f6840b02f6 0x1f9443184ef0ad6) (w 0x1994391801d0e32 0x1c740ac852f11c6 0x1a1c085888482f7 0x218c25b42198786))))) (q (q (q (q (w 0x7438c87230fca 0xd442fc44b782b2 0x93413189150892 0x1cac045826f096e) (w 0x1c643f2886302f6 0x57c2978723003a 0x1b8c352417b82b2 0x14bc394817b04df)) (q (w 0x208438d417b82b2 0xf2c23e83a106ba 0x1c9422382bd07fa 0x124c35284db004e) (w 0x190c4c384870912 0x1f8432085930c2e 0x13bc28684510fd2 0x218c21587170e42))) (q (q (w 0x1c8c00e87190fca 0x14bc3948727097e 0x8640ac43cb82b2 0x86413784468433) (w 0xa241e5872b0116 0x238c0bd83c50806 0x57c332852f0e52 0x1c640ac87e510c6)) (q (w 0x1eca00ec723003a 0x74353415984c2 0x7442c285aa803b 0x5ee049894682bf) (w 0x8660a2844908e1 0x133a137c4531011 0x6ba144c515027a 0x12e21e5c4b909c2)))) (q (q (q (w 0x64411643fd8326 0x15ae22984ba896f 0x161e24984950b69 0x14f22e7c06105d9) (w 0x92a2fdc0c70192 0x1f32300c40b0812 0x1437346258542 0x143427946458e76)) (q (w 0x5b60d4816c8c9f 0x6a61b883670a01 0x6a232cc1c7035d 0x18417841a988a6) (w 0x1a9627581ae8ccb 0x1b8646f815b0365 0x6ca38ac36f11f5 0x11fa0cdc1b10336))) (q (q (w 0x5dc4a5471982a2 0x249a38fc06d00de 0x14aa390c42f08a6 0x20644a447238a2e) (w 0x5460a881ac8e4b 0x6ca393c8db0df9 0xaac37e4729828a 0x1f2e41288130f8f)) (q (w 0xf8c3e6c5dd0d41 0x21dc412824b0692 0x209440987c7114e 0xc5640983150636) (w 0xc54409805d05d9 0x209440987c70dfa 0xc6e4798470862b 0xbc43dd803307c9))))))) (q (q (q (w 0x229c37e82ab05d2 0x21dc1cc88251026 0x1f9646d82ec8fa7 0x23623f8c3eb1049) (w 0xb2c19984eb035e 0x1fc447c80390066 0x204c3e98261062a 0x1bf444b86fd10ee)) (q (w 0x20943e388251026 0x230426b43339026 0x143424484f309d7 0x1fc639382ec8fa7) (w 0x1f921c2c38509e5 0x1bf441f824b0546 0xd2423588a704c2 0x204c43b88250666))) (q (q (w 0x20943e382e88fcb 0x229c3f285ed1026 0x209419983491026 0xc2c3e947e590ee) (w 0x12fc36983150cc2 0x22943f286dd11ba 0x21dc412834f0dbe 0x260218ac333066a)) (q (w 0x98437e824b059a 0x204c2598877114e 0x17a4125433391aa 0xccc49882cd116e) (w 0x115c25984bb033e 0x21dc453834f0692 0xb3646a88251026 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(2,1026919682631073931),(3,9664806928),(14,1425502),(19,1711431087903563868),(23,6494024117452704669832),(53,3383667),(69,133605763907758),(70,116560246309013),(86,1094505017351143598),(142,1130531),(147,1368202),(148,1400970),(149,102266997989527),(150,1859722),(151,222108060024866),(152,1384586),(153,1417354),(154,1482890),(161,194621209362531),(165,1058466873409495179),(166,1324114368224616454),(168,1040428282691272873),(171,100067236446375),(172,8966104026902922125513),(173,126456052383911),(174,126456052433063),(175,247613398103517356857024208914),(177,12322848430735546228806),(182,100067437764751),(189,232749654376493142173167067150),(193,450383604921679882),(197,133603213631627),(198,8486475169637500305608),(203,1067455377946534026),(204,1053937981860438154),(205,8633913992245169733770),(208,12550619274),(212,1094503917571219669),(232,168228903346194),(233,168232929878034),(238,102266796671155),(239,133053390684339),(241,990912328639324365),(244,16443408569),(247,13872474018164653842471),(248,1058466873409249419),(252,1026942225236975816),(256,828762947891413043),(268,1612413472376422503),(288,14794739153262386675778),(296,232760233658150531925342208031),(300,1842034376712790050),(301,12027664488512367419398),(302,2068998919981883390543564107759622),(303,6775131975356348764950071230414920),(311,73451099037217024275710150),(319,8006855317922267128010),(324,1103513866007642316),(328,8966104026352293486731),(331,423355959239458838),(345,8634067138824709456076),(352,1630361895557636173),(356,826976288808761382545797021775),(358,1058472371303374943),(362,118761684885527),(393,219905949851666),(394,1053965465019998238),(396,8855477612254001307846),(397,1896072624640639014),(406,127008761258150),(417,916177787583101432530488442964),(418,12470512451469814947858),(419,12470512453668838203410),(443,35063018219430845698736208),(445,35063091947850996377903154),(448,1612380482732572742),(449,1657386792460812368),(450,1616856045618741330),(480,1067478470241165512),(485,8892389100502855794830),(510,1062978718233125003),(519,123160135155868),(520,932353984919879819),(522,1040450275608510665),(523,29319845736440270149648410),(524,436899197002973215),(534,4169401061505166147616),(535,1094504467595583690),(536,73450951463264434129682638),(550,194620672491619),(551,194621209395299),(552,16242262243),(554,15705358563),(555,16242229475),(556,10551929453568162258970),(569,1666456668710273139),(581,8486466158589753508040),(582,61146779985817524807557405788634365986),(587,111838699131638170830815314),(590,8855486620552901755047),(591,131957033337000),(593,240188780772685932243049463830),(598,1612350795918622790),(603,1058448728716075162),(610,1396214294534086678),(613,102815746965642),(614,130307833036972),(615,131957301805228),(623,12064621030353373036610),(626,1612345298024587305),(629,1670897591410032720),(637,423388948615282714),(638,103367400751576146292432918),(649,118211594469465),(650,16443408564),(662,3539038),(665,14351864145614343323654),(666,203417369329714),(667,14647012050793696149510),(668,213311967002658),(669,4206308036808745959442),(670,14942159955973048975366),(671,15089733908562725388294),(672,224856839094306),(673,103367400751576146292432966),(674,3449143),(675,4169432579003828797472),(676,3514655),(677,3547423),(678,86441664482175249685929998),(683,3514649),(684,3547417),(686,3383583),(688,2547999),(689,1657386792259280973),(690,1058448728514674830),(691,4132521059414396125200),(692,218259769327650),(693,1094503917571096746),(694,963869287847886934),(695,3187043),(696,932341341542989963),(697,3186983),(698,102815746990219),(699,129205166907531),(700,522480785271013458),(701,113811131605135),(703,3186995),(706,3350835),(707,34156176267254284960677922),(708,114363101986891),(709,10588867999156358742048),(711,14631157855),(712,1130563),(717,28411823012470417455759374),(718,3547457),(719,3285329),(720,1026919683100868776),(721,8929264583050610270409),(722,2028478670243140771177216585777168),(723,14942313105852063088706),(724,1130597),(725,15052993570294320398402),(726,1058460275534569670),(727,1130526),(729,15436169318),(730,279807395796807597469670375458),(733,206715971502129),(734,3514703),(737,16241475698),(738,226503153811488),(739,1094503917571162286),(741,599233709292125307270466224332),(742,8929287106547042967691),(743,936862535503962251),(744,1094477526137757862),(748,3383643),(749,10551974489564368805902),(750,1026942225773822109),(752,3514715),(753,1044962122311065775),(754,16107257968),(756,1085485721589465289),(758,1085492868750647503),(759,1278090),(761,15704604778),(764,1094500068944937170),(765,122407096840658888262115334),(766,1040450275608510671),(767,8966176092744169717970),(768,1026944424931295389),(770,1085496717980950733),(771,3383659),(772,3416427),(774,3481963),(777,1080993118353596618),(778,396364600662482975),(782,436900847076114464),(783,86441664446133808216096785),(784,8560329705972183711912),(786,1058459725644292241),(787,1693417238075727897),(788,3449203),(790,136128068501605072126751667825461470355474),(791,1008923976758067232),(793,1089973376687325334),(794,3088753),(795,14942313108601580388418),(799,34760417766588171598618703),(800,522479686430556254),(802,819754099772031030),(803,1040450275608436886),(807,203417369460818),(808,2028466290842674116885172300431366),(809,53332421574688),(810,2028466291749516060052333485178886),(811,175934275977248),(812,1085463728873414798),(813,114363102478407),(817,247614909555980318217855107106),(818,932356186829086859),(834,10201677848),(850,1085482420906836110),(865,31738103244569347329900578),(880,1035927981598785678),(881,2629726),(883,12214943798),(885,11946639498),(886,6899883975984265519186),(888,13825556558),(890,14315123807345938333762),(892,14630862938),(894,15033516127),(896,508965588073840688),(897,1876106),(899,11326598117525976858630),(901,133605831188693),(902,133605831123122),(904,8929206035155875692742),(906,8412728729038447386824),(908,1044962122311000233),(911,62871485144761566481203340),(912,8966198612941531087050),(913,1711427239075872857),(914,109416789780668749611425866),(915,123159195017311),(916,96218677100583),(985,1094495120471548102),(986,1085496717980852429),(987,12322934001327489499206),(988,196819561537571),(989,125359158403281),(990,113813011112078),(991,232756605736840407239085965329),(992,13577587343757813801040),(993,3383655),(994,123157516910649),(995,1008926726947430495),(996,69521315265630145689002184),(997,15034048607),(998,1026942225773821982),(999,8634058125577939419334),(1000,3449209),(1002,1441214006923886609),(1003,1094503917638443206),(1004,1026940026482163865),(1005,65288783422205408773849233),(1006,1693417239149863000),(1007,2892063),(1008,3506270),(1009,73148867577809767354663110),(1011,423355959239426062),(1012,3383390),(1013,57180913598520),(1014,129207784136843),(1015,1026942225639629000),(1016,1008920679633469535),(1019,436900846807679008),(1021,4280153588489935061062),(1022,1080943081916342302),(1023,30226244885683271100596258),(1024,1026942225304133832),(1025,3481959),(1026,522479686094930008),(1027,1058466873409683663),(1028,8855477612254001168582),(1029,1094495670428688586),(1030,120410079993883),(1031,68916704768359992030445718),(1032,8412692695292820635790),(1033,15034073183),(1034,1053962173196869770),(1035,1026937277300465809),(1037,1035945575932575886),(1038,1094477526137757846),(1039,133603213631658),(1041,1058460275534053515),(1042,15034171487),(1043,123154966257695),(1044,277331515939669829996165791810),(1045,13577312593941759467568),(1046,124523528821368309623947296),(1047,1466506),(1048,1013423728900579470),(1049,170427993702438),(1050,936862535705477259),(1051,118211527385238),(1052,3023207),(1053,1044962122311065769),(1054,4169446102449242177584),(1056,133603213631642),(1057,13577312603838975057999),(1058,14362427478),(1059,1914154643182379078),(1060,3514721),(1061,3481935),(1062,14631485535),(1063,9003105606939157643476),(1064,114363101438023),(1065,10537361498),(1066,15033516128),(1067,1523850),(1068,986403780672577675),(1069,8412728729038447321295),(1070,1040449725382910154),(1071,3440734),(1072,119861130412127),(1073,1026944424327389391),(1074,14362984543),(1075,3383607),(1076,3449175),(1078,12507189738243388162054),(1079,792729753295634571),(1080,117659958689849),(1081,1040432131183337622),(1082,3416445),(1083,15034138719),(1084,16309330098),(1085,7933050325029493072014),(1086,12550815883),(1087,51680804995104),(1088,12282151050),(1089,1062978718233223343),(1091,1094504467595583658),(1092,3383631),(1093,2892111),(1094,3416411),(1095,14362722399),(1097,15369683039),(1098,13825851487),(1099,990912328639307915),(1100,1044962120432017583),(1101,1040432130981970062),(1102,1612350795918393382),(1103,1425546),(1104,1089999759597133854),(1105,8634085096041432768608),(1107,15369764959),(1108,16309330130),(1109,842269899086741643),(1110,932347939015483531),(1111,126455515512999),(1112,3481969),(1113,33853797224887238302957602),(1115,131957301846188),(1116,1080987070167130256),(1117,4243260102541874757706),(1118,1053962173599539338),(1119,3039553),(1121,35063091961344752762634262),(1122,2028448957264014187361744988487686),(1123,30225580640746137029001222),(1124,206723823337528),(1125,1693416687716180024),(1126,129207784038539),(1127,3416435),(1128,3088755),(1129,1693415589211209784),(1135,96218677321870),(1136,11208450191),(1138,1044962122311327951),(1139,69293514628531661270652851772896010322),(1140,68917073721256414755258518),(1141,1035946125889749142),(1142,1013428127551529110),(1143,1094495120404332698),(1144,1657386792460615728),(1145,3449191),(1146,1040449725315760270),(1147,1013430326440575130),(1148,114363102093451),(1150,1058469622188753101),(1151,1026942225639637192),(1152,8412710711340798976150),(1154,8486479672687237652682),(1155,118211594494102),(1156,120410617782426),(1157,1080963428250878096),(1158,1026944424662982860),(1159,100616455241779),(1160,101716906582168),(1161,1026944424931451080),(1163,1693417237404647449),(1164,7969961829225159319755),(1165,1914089222441615402),(1166,8117526747124300202137),(1169,1094477526070542490),(1170,247613398103517356856688566306),(1172,941305654743367712),(1173,1094495120471548054),(1174,8855495625552529318092),(1175,1094498968963555482),(1176,1058466322915647686),(1177,118761685827607),(1178,8412701696994047139994),(1179,1094498968359362743),(1180,63228227551288),(1181,436900847076180000),(1182,1058466873409659034),(1183,3948026620722459328591),(1184,53332421525578),(1185,8929206035155875651785),(1188,1630365194696540234),(1191,1026944424662892697),(1192,936862535503929483),(1193,134702725243050),(1194,1040449725517127830),(1195,120960976511003),(1196,202317723697193),(1198,1099011914909311159),(1200,8486475169637231820950),(1201,133604756594739),(1202,8966176068551893532811),(1203,1085494518957400233),(1204,106389051217824415813804064),(1205,12986944728738600058905),(1206,8929061902373466046630),(1207,118761685434451),(1208,12550619187),(1209,3407966),(1210,63778922938460),(1211,508966138500857936),(1212,12549775387),(1213,2312442308819152052944432278290450),(1214,4169401061505434845263),(1215,8707921672962785788108),(1216,1058470171206344843),(1217,3473502),(1219,3514711),(1220,972895730301067417),(1221,8560329705974331457736),(1223,13873608931871713525801),(1225,3547447),(1226,423369154989801494),(1227,8302025743848535433361),(1228,1711431637659377756),(1230,1085494518957662409),(1231,8966203116541158547657),(1232,11437373169657520209951),(1236,69521536631065378811396296)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2440909,get4 s2440909 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2440909 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x201c49887bb0731 0xccc13087cc8667 0x2094409880710ee 0x11ac18a82cd114e) (w 0xc5639382f0859b 0xc52199c4bd09b5 0x1b6443b82670f96 0xf9a166c813059a)) (q (w 0x21643a5472786de 0x204c41286fd0556 0x1d2a3ddc2cd083a 0x209437e83e901aa) (w 0xc52166c2cd083a 0x1f1c166431584c2 0x204a166c8251026 0x1eec16683db0fe2))) (q (q (w 0xc5412546fd904a 0xb341ed86fd0596 0x204c41287bb0692 0x92a165c8a710ee) (w 0xe6c14189090e4e 0x63c41742cd873e 0x200218ac22b0452 0xa041f583e906d2)) (q (w 0x14040f281dc8dfb 0x22f417747278a12 0x1f1e40782ee8f77 0x14223e5c34f0a11) (w 0x1f361a7850103ca 0xd3c3e681dd0a11 0x1f4e0c7822a8f9b 0xfaa3f2c155040d)))) (q (q (q (w 0x8a43a347f1872e 0x4a409381b28fe7 0x99c01e86e08feb 0x55a3fcc2ef05da) (w 0x55e23e848502e6 0x65e25d81970965 0x1212400c28d0905 0x1bf4176480f84ce)) (q (w 0x99412546fd85e2 0x206613381569027 0x4e40b781df0409 0x13ca0efc633115e) (w 0x137c12d48218896 0x233c27b425b8472 0x119447287a489bf 0x1f1c4aa482588c6))) (q (q (w 0x20423e3c26711ea 0xfa241fc3670722 0x21ae42c835306d2 0x200243bc82f0405) (w 0x514487480184c6 0x224622584f4910b 0x229625a82c70975 0xb7a453c8950039)) (q (w 0xc0426e48af84aa 0x22f6050838a916b 0x12d2460c2a511ed 0x142e144c98992) (w 0x49c0d648d58f5a 0x23661d3841691af 0x236e0d788e10359 0x8aa46ec18f0251))))) (q (q (q (q (w 0xda41aa48e191b6 0x1b5c00285ae91c7 0x140c38681e891eb 0x23de0ad81ac83d3) (w 0x121247dc32d04d1 0x114c23f490388a6 0x5d40b781ac921f 0x236619e88d882df)) (q (w 0x89a48ac36906a1 0xecc33f491f83c2 0x15042fb81429243 0x251614c82da924f) (w 0x19f24a3c3f30d65 0xa5432a494b8a1a 0x91420942958536 0x2941cd494d8486))) (q (q (w 0xc94195824a92ab 0x59415e866292b7 0x59626c852b09ae 0x198e25a803d0965) (w 0x6ba4afc48909b1 0xec06b49858096 0x249615c8924931b 0x26464b98609094d)) (q (w 0xf9a4cdc29907ad 0xe1423749a381a6 0x26961358710870b 0x1b424bbc4bf12ed) (w 0xa0c3eb49a787e6 0x54c0ee49ab851a 0x26be24f8620935b 0x92a4d8c20703b9)))) (q (q (q (w 0x14e24d9c4c70932 0x17c17649b58afe 0xeac34449b7863e 0x26e6145849e8757) (w 0xcc24ddc12710ed 0x632198c245048e 0x6b24dec399050a 0x1843fc49bf806a)) (q (w 0x26fe4df81b08ff3 0x1a9647c80390d49 0x209c330810f0da5 0x1c561dd8714904f) (w 0x15ea24ec4650939 0x109c45e457b80be 0x13f620f84fc917b 0xb222e6c4630b99))) (q (q (w 0x10a430f42c98842 0x1536213854c8c3f 0x26ca4e0c41d0fc1 0x22a42fc49b388ce) (w 0x25ee11e897a8bf3 0x1f2231fc4210c7d 0x117c2da47c98486 0x161e22e85868b6b)) (q (w 0x942361c45d0d85 0x107c2a142518852 0x150e20d897c883f 0x16249fc421127d) (w 0x140a02cc5370a9e 0xf9a2a7c70d0a2a 0x9a43eb497d87da 0x197c17f86ae9387)))))) (q (q (q (q (q (w 0x271e2fb844e938b 0x236a46cc3f311b1 0xcb424f49c98072 0x1842d749cb88fe) (w 0x12d445284ce939b 0x23ee47d8484939f 0xcca4e8c2ad1035 0x14343c443339162)) (q (w 0x275614c84aa93a7 0x2382283c50b0a0d 0x23642e149d78322 0x2766051820491b3) (w 0x13ca4edc1db03d1 0x102c48649dd867a 0x278628687ac93bf 0x4b246ac50d11a9))) (q (q (w 0x16824f1c463000a 0x1409349e583aa 0xeae1d5873293cf 0x14024f4c4890a39) (w 0xabc42c49eb869e 0x27b60ea822490b3 0x16aa055c0ab0441 0xa0c47f422184b2)) (q (w 0x1a8247fc39b073e 0x73411349ef81a6 0x27b606789ec93e3 0x12d24f9c0a30d01) (w 0x272a4fac9cf0346 0x554101417982f2 0x25f619a897c93ef 0x5be48f816f13c5)))) (q (q (q (w 0x54c23f817d10ed 0x27e629782ca923f 0x27ee3f085bd05c1 0x27f601c803d11dd) (w 0x27fe1cc83db05d1 0x1a42500c3270495 0x24ea348c0a10126 0xb2c3a5868b0766)) (q (w 0x281600288549407 0x3ac072802d008d 0x108421186cc808f 0x1a2404a8732940f) (w 0x1e6c50240958d22 0x1e9400285b2940b 0x282e14984a89413 0x1eca166c34f0599))) (q (q (w 0x26f2146c285051a 0x141423b882f0556 0x1fbc1b9870b0f66 0x2424477828d0496) (w 0x23e2146c34f07ce 0x2840fb447790c6 0x12d427089f49213 0x21fe107887e937b)) (q (w 0x21da4fac1db0a09 0x4f44884877937e 0x6940d1806e9223 0x28361f680e6834b) (w 0x1b3a507c9931065 0x25743a34a118212 0x1f4428e850b13a6 0x274a509c9f910be))))) (q (q (q (q (w 0x14740e6850b0a06 0x217c4c987d11066 0x1d1a50ac9f90a5a 0xfe42d34a1793ae) (w 0x6444de88e09433 0x112450ec7471437 0x274a50fc71b0f0a 0x1b3a510c50b12ba)) (q (w 0x1ccc0e681f501e6 0x1d1c2858a210a06 0x2192511c51d046e 0x49c1b5822908ee) (w 0x174449b895d03b6 0x288c10588710e8e 0x16744c987e90fa2 0x136431186170c36))) (q (q (w 0xdae26885310f02 0x11de1f683a1088d 0x148415c82770b4d 0x18343e885110952) (w 0x12fc4c1885f0c82 0x63c41785029447 0x26dc3b44a2591c2 0x181c254829305ae)) (q (w 0x2894285851d0c62 0x238409781811446 0x1bcc3bf875b0e8e 0x20ba16bc4bf0912) (w 0x20cc0a28a23937e 0x7343a38a210e66 0x1f4428e850b0a06 0x135c311861b1326)))) (q (q (q (w 0x8bc25f848905ae 0x6d40dd81b90cde 0x14c425f848906d6 0x112438d82d789a2) (w 0x288650f844b0f12 0x6bc17681811415 0x284411b4a0b80be 0x211406a8350944b)) (q (w 0x76c49b82290e1a 0x2894513c8710e8e 0x2852514c52f0efa 0x1ccc254861d124a) (w 0xeb41d885250a4e 0x1d6c290851d1426 0x14bc3be86f30efe 0x217c3e889830c1a))) (q (q (w 0x24a4276452793f2 0x14a64fc84bd0a52 0x18741d683fb0d85 0x90c24549258fee) (w 0xbfc2768769099a 0x12a4149892505e6 0x15a42be81bd0a52 0x61429384870922)) (q (w 0x1d6c50888e10302 0x128423586f30efe 0x1d1c0da89830c1a 0x1e1c297877d13f2) (w 0x14b42ce8a290e36 0x1e24510878713f2 0x289c2248a1f0896 0x287c22587890892))))))) (q (q (q (q (q (q (w 0xfec1fc85aa830b 0x122e1d88968837b 0x2112266c3fb1431 0x1e143a386b10aee) (w 0x15f64fc86e28a4f 0x25b23b4c15510ed 0x26fc422487789de 0xb2c3f4492582aa)) (q (w 0x249e28689269253 0xd74429897109ed 0x143415e85ab07ea 0x15042fb8143004e) (w 0x23c426c8493092a 0x124c2d5435d897e 0x147c28e82bb06be 0x604013850d0952))) (q (q (w 0x1c6c2fb88e10286 0xd740da822f04b2 0x1ac42be8787097e 0x21d43e888b10e8e) (w 0x165c2cc860700d6 0x1dfc3ad85930b2a 0xaee29381850de6 0x5544e589bf123d)) (q (w 0x249c24a836a89ef 0x1124379877f13a6 0xdae29384bf030a 0x175c0fb80af0769) (w 0x178c2a081450e66 0x121c249849508fe 0x8c428f851d06be 0x1e0c22486f30efe)))) (q (q (q (w 0x5540bc40af830a 0x2ba0bcc4f70bc6 0xd74295861b0fa2 0x12fc379877f0eb6) (w 0x1e1c1b585310856 0x1e0c0bc8871046e 0x149c3a386b10892 0x1ac43382bb030a)) (q (w 0x92c1318860815f 0x111c204840b0806 0xbcc24383a108fa 0x1f4447884d90a3e) (w 0x2bc32586491162 0xdac25f85310fd2 0x21c411b80ff0f0e 0x1e04224878302f2))) (q (q (w 0xaec0c285270d62 0x14ac1798476815f 0x18c432188f10a3e 0x8dc07f80af0c2e) (w 0x11241b5817910e2 0x61415d85310f06 0x1c6c2938787097e 0x178c2738924815f)) (q (w 0x1c6c0c287830892 0x14bc3be8a2510e2 0x2112057c2bb015e 0x1c6c4708185831e) (w 0x2be3a380af036a 0x10ca009c0130299 0x1ec0e942bb8e46 0xae015818286bb))))) (q (q (q (q (w 0xa4c1f683e30ef5 0x25240138335079e 0x181c03588751042 0x274c30b86190c82) (w 0x12fc16b84d90f12 0x12240578a1d0f0a 0xb5e26881790f06 0x60411580d31099)) (q (w 0xdae30387e9094e 0x12fc4a4802b094d 0x73443e88448057 0xac308899303e6) (w 0x12543c1847f028a 0x185c26c84870912 0x12fc3a386b106d6 0x1bcc3bf8a1d0f0a))) (q (q (w 0xb5c4388733015e 0xf3e040897a85af 0x219420180d31279 0x149426c4477909a) (w 0xdac35844e78a3a 0xb5e16b871a86d7 0x1ac227bc1930ae1 0x11dc358457d81a6)) (q (w 0x1e143a389290fd2 0x16564da81d088ef 0x4b22bec57d0fe5 0x1d1a2cbc1db10fa) (w 0x11dc25f80af06d6 0x11de02582ee86d7 0x21c22c4c04b0b11 0x208a2cbc2370b2e)))) (q (q (q (w 0x21344c8459980ba 0x76c40f857d0302 0x1dea2ebc747015e 0x8ac18680d30532) (w 0x129c4a481810572 0x15f2186c4bf015e 0x25cc42680f3098a 0xc3430886091326)) (q (w 0x1ac43a38231020a 0x21c411b40f38d9e 0x17042eb873301e6 0x136424a84930ad2) (w 0x14c425f88f10856 0x164c26886f30efe 0x1284228836b0c2e 0x285a079c52705ae))) (q (q (w 0x1e14079871b036a 0xc360c981ae85af 0x17c432436b919a 0x260c306802a898b) (w 0x13140c281ae8057 0x2bc379877f0056 0x19bc38d81b9036a 0x1d1c16b80f30376)) (q (w 0x21c40aa85d08057 0x16c45540f38416 0xb5e02d886e830b 0x6ba262c60d094d) (w 0x15a60c984d980c2 0xac3c389f90a59 0x1df450885970b3a 0x1d1c01587870a5e)))))) (q (q (q (q (q (w 0x26f41b588448afb 0x15f63a381910afa 0x15962b280371089 0x164c43389f11065) (w 0x5543998871144a 0x644297877d028a 0x165e01587870e8e 0x6b427085650971)) (q (w 0xac3c384570b2e 0x28742be87470322 0x85404185948acb 0x164c4678a2509ea) (w 0x1c6a2bec97310fe 0x1b8c51445658aca 0x1e1c2b289f908aa 0x1b8c51245658056))) (q (q (w 0x14bc3be89f901e6 0x15943a3802b0f0e 0x15f42bc40f38e36 0x2bc379877f0fd2) (w 0x14bc3be8a1113f2 0x1e1c07989d30f12 0xaac09340f38056 0x149446485288acb)) (q (w 0x14a64fc87e90c62 0x129c0c088e10e35 0x149c4c1860d0a52 0x6d44fc80af045e) (w 0x1df43a38a1101e6 0xae01587870a5e 0x2be02e82ab05d9 0x3ce488818f02dd)))) (q (q (q (w 0x5be43282a91099 0xd42293c1bb1169 0x18722bec5090e1a 0x12c0d8459785fe) (w 0x175e18887c88b83 0x14ca308c1451065 0xc0c1104619813a 0xc0e22784e48443)) (q (w 0x10ca04cc0990c31 0x25436746198762 0x8160f482048c97 0x12e2337c45311f5) (w 0x20ea371c19d0346 0x16ec4af46f382fa 0x162425445bb8912 0x1c6e28686be8b13))) (q (q (w 0x4ba383c70703a5 0x63c2ba47238bf6 0x14dc2ad80cc8aeb 0x5140d8801c819b) (w 0x1c1a3bec1b50096 0x8da383c12300fe 0x18446f4781836e 0x15402b80cc8f93)) (q (w 0x207e02987e68fe7 0x10e41f982ff0ed5 0x6fc0d7483b886a 0x83c10b868890c3) (w 0x25404b868090cf 0x53c0d8409786f2 0x14094486f8386 0x22ae45487ac90e3))))) (q (q (q (q (w 0x19c245ac20f0ccd 0xbfc20c48c987e6 0x54e0a9896c8833 0x2446230845d0a35) (w 0x1cd248fc2990cf1 0x2312492c77b0142 0xafc4144929818e 0x60411348298a56)) (q (w 0x25a62a081bc927b 0x38a0f2c1e50b41 0x224071496d808a 0x5c41034405880a) (w 0x1f6e10e87da82e3 0x12e24c8c04100d9 0x156c06549b5899e 0x197a065c0810a6e))) (q (q (w 0xbe430c4537821e 0x83c1d385208ab7 0x27c612a84748c33 0x30a322c20f0c89) (w 0x1d743ff4a118112 0x1ba37bc78d0dee 0x5c40604a138096 0x32414e83d882e3)) (q (w 0x28560ce8870853b 0x285e3a889e90ea9 0x436084810d0d01 0x28662b5819f085d) (w 0x217250ec3b30d15 0x20244dc85a30aca 0x99c41288e50632 0x54a2b2c9cb08d6)))) (q (q (q (w 0x119423e41538272 0x26e645b84b888fb 0x1faa50fc2670739 0xdb40464a218912) (w 0x28c4ec839b017e 0x276625f8974811b 0x26ea512c1290975 0x27143fb4a278556)) (q (w 0x3040b8801e938b 0xa36232828c82e3 0x25a16bc1bf05ad 0x1094457409783da) (w 0x22be2108944884b 0x8a214ec4230539 0x106c245494583aa 0x60e09081828917))) (q (q (w 0x128a493c125124d 0x10844fd441d883a 0x1a9603086a48947 0x266a20dc41b0ab5) (w 0x118449344218842 0x249e17f82dc8ab7 0x21c24cdc0270cf1 0x233c473419f833e)) (q (w 0x26341f14871911a 0x18d43ee48e787ce 0x5544e5463592be 0x1d1c1d3874a931b) (w 0xe001831293f7 0x96a189c1650a39 0x24ca00bc471002e 0x248435a425b849a)))))))) (q (q (q (q (q (q (q (w 0x69e0d382ec9243 0x15920b2c5b502c9 0x1596472880f02e6 0x25ba20ac4150495) (w 0x1c2c2fc45b58742 0x239e1a788e71267 0x25be2b683a71409 0x93427c888508e9)) (q (w 0x11d61cd839d066a 0x221615689b91045 0xbba4dcc44b08e9 0xf40d74a058af6) (w 0xc3602d830c9453 0x153a4e7c129139d 0x25944a2c455128a 0x68c45b496583b6))) (q (q (w 0x1840d784b905da 0xe120d1c193055a 0x1434225824d066a 0x28c44048b78912) (w 0x26e605189b89457 0x28b609689db1375 0x24d2517c50d0ead 0x10ac2984a3181a2)) (q (w 0x28d605188449467 0x6d44df4a378d0a 0x28ee0518a1c9473 0x2aa515ca2b0d09) (w 0x28ac4dd8131026a 0x28f608486a08157 0x1b3251fc1090b5d 0x42436c4a418212)))) (q (q (q (w 0x291600d806c9487 0x178449d85b507a9 0xaa440d43d58fc2 0xa5c04783d48b6b) (w 0xe9c4d3893a948f 0xd9c4b04a498d9e 0x25864758355048a 0xe841d989f308e9)) (q (w 0x217c49d88f30c52 0xdaa23ac6df1142 0x63c23a84b509c2 0x115c36c8a330d8a) (w 0x210452489a706d7 0x1b160ca822a88eb 0x48e091812509f1 0x13d41a082bf02bd))) (q (q (w 0x25cc4e9887112ea 0x1dfc3ad885f0c52 0xe9c01543418f12 0x27ce35988718ca6) (w 0x13cc247808302bd 0xfe4286851b09ea 0x18c431486090582 0x112c42f89731276)) (q (w 0x1d740f687930fd2 0x1dec1d387910f1a 0x21c43cb89f30aee 0x26e435d415f92ca) (w 0xecc33f86b90d7e 0x18a44a3893b0742 0x57c362885f11e6 0x1b1601e895087f3))))) (q (q (q (q (w 0x123bdc05b0cb1 0x6bc0a789518382 0x1f9c34c804b0366 0x25424dcc08f0146) (w 0x92413588ad0f92 0xe6c1ce8355048a 0x194c1d083b31372 0x27b40af84751466)) (q (w 0x57e1fc801d031e 0x76c116818f0039 0x734112415f82be 0x143442f862909ea) (w 0x23344de81ae87f3 0xfe4225879308eb 0x115c3cb871d031e 0x57e4b2815f0f22))) (q (q (w 0xfcc22583410c39 0xfe60af889e8683 0x1e12265c1910995 0xec43c187890682) (w 0x7b432983a7075a 0x2ac1fc815f0996 0x6444a2434182be 0x227c1fcc1db045a)) (q (w 0x1be21a0c15f0682 0x1e020afc34102be 0x24fc36d4341842a 0x173c3a244cb8d9a) (w 0xcd44a0893f0526 0x27ec05182f30736 0x194c501861d0742 0x74215875307e6)))) (q (q (q (w 0x138c25c478182be 0x64c15685690b9e 0x1d141f9859689c7 0x138c0c9877b0cd2) (w 0x11d60c9847489c7 0x28cc3c084e30039 0x20bc2a744e382be 0x21c22b4c12d026a)) (q (w 0x6b2271c4e30156 0x1d220a7c1c5029e 0x720afc15f09c6 0x20843a944e3862a) (w 0xcd451787510eae 0x1e0642f862907d6 0x15e4092823f12d1 0x24441f38279066a))) (q (q (w 0x18c41f682150a36 0x1fa449d87f71272 0x57c27187570a1a 0x19a402989268f07) (w 0xaac32c86c90e8a 0x1e161498037007a 0x1e1422b84750f01 0xac05587e10b7a)) (q (w 0x138c00e8783074e 0x28b2271ca3302be 0x20bc102478192ca 0xe2c0478785025a) (w 0xac3f085bd130e 0xe9c00e8a330f02 0xfa419a834f0056 0x1e0e0af84e307ce)))))) (q (q (q (q (q (w 0xac1a78a3b0735 0x1e0449d83a1074e 0x1e0c1f6815f09c6 0x138e2f682e882bf) (w 0xdaa3c0c81b1389 0x10d442487811382 0xe4067877b128e 0x740af803b0066)) (q (w 0x236442247819466 0x2ac3c1c0c50df2 0x1ac23c0c15f0f02 0x28c4904785874e) (w 0x10ac06787850736 0x1e163c083a102be 0x1e143c18a370735 0xecc1d383a102be))) (q (q (w 0x291c35947838f02 0x33c4a3836b128e 0xecc3c183571456 0xdae0af80c50f02) (w 0x1e061b586530e91 0xac3528a3b12c1 0x740af8781074e 0x215a3c0c36b1466)) (q (w 0x17ba1b5c78106d6 0x23e23c0c0d301aa 0x1dec3fb89c505e6 0x215c01c80d1003a) (w 0x2323c2c7810f07 0x236c08c81b50cae 0x164c50e801d0ef6 0xe9c01583a10fd2)))) (q (q (q (w 0x215c06880390856 0x28cc1b587810f0a 0xaa4512411982be 0xec019881a86d7) (w 0xe44a9854e8caf 0x257438683510156 0x4640af81db126e 0x21c43a4478188aa)) (q (w 0x23e441d47858f02 0x24ec2f382f31192 0xf523c4c7e90fee 0x1e2451d874907e6) (w 0x31405580390ef6 0x28cc00e878502be 0x35451643d58f02 0xac1d387828f03))) (q (q (w 0xf5408c815f0f02 0x34447347839466 0xf543c087830156 0xf5608c815f08aa) (w 0xec01980390795 0x4641ea801d0ad2 0x1b3208cca3302be 0x1b444d386db0842)) (q (w 0xf2e190859882bf 0x1b321eac0d1147d 0x1b4436d88a113aa 0x1c2c20645998212) (w 0x18242cc80e7081b 0x1154193832112e6 0x16c186818100de 0x28f407f877b0082))))) (q (q (q (q (w 0x10ac41381c71486 0x28cc00e8119147e 0x71c4e48a3e864f 0x4642158327104e) (w 0x1b5a193ca33003a 0x6c50045998212 0x16c017840500de 0x28fc0e3877b0082)) (q (w 0x43400e80ff1466 0x166451e842b104e 0x28f41ea8119064e 0x2ba017c119064e) (w 0x23bc40d40af8642 0x218a08cc2ab00c2 0x10a43b54327869a 0xd4a1eaca070da2))) (q (q (w 0x10a43b8436786ce 0x10a43b944058dae 0x10a43bb47738db2 0x10a434747778dba) (w 0x108c36c477b8d02 0x108c3c747818f22 0x195c08c47838dae 0x223c01584270b5e)) (q (w 0x17944cc85f28233 0x1e260c7822c8f0b 0x17e208cc11910c9 0x7ec51383e307fe) (w 0x7ee1a785090596 0x23a44178401112d 0x142445482cb03f6 0x10a437841fb869e)))) (q (q (q (w 0x34449746f18b5e 0xd3c49b85f911ce 0x26d20fdc1fb0de2 0x27f42828515027a) (w 0x4b415783e307fe 0xb2c0fd845511fa 0x229a09ec119069e 0x27f409e81ff0366)) (q (w 0x92c13088ef0066 0x4b415783e307fe 0x23f4486839b0f66 0x22a416581fb08aa) (w 0x1be208cc119069e 0x1b7209ec5af0846 0xba20fdc7950846 0xdc177479190c6))) (q (q (w 0x260441a87ce8f93 0xb2c1a5839710c6 0x1b142b8858e906b 0x108c340457187aa) (w 0x28e43e0483b8d26 0x147431c88b109ba 0x122410b82f3063e 0x14040ff850b0ae2)) (q (w 0x1e0416588350a12 0x1e0c0fd813d07aa 0x46442680a31076 0x1e461cb87908ae3) (w 0x1f061ea81a30b1d 0x151e24482170a8d 0x4f42b887c108a9 0x1842c745718232))))))) (q (q (q (q (q (q (w 0xd2c12582a305da 0xb2c4768783027a 0x1f0608c884d0ae2 0xe6c0eb83b70a29) (w 0xb2c3e085090a02 0x1f0608c884d0ae2 0xc44431834b11d1 0x12e403080ac906b)) (q (w 0x115415686c505da 0x20d4476813d0f82 0x46442685710f06 0x2b608c83d50596) (w 0x1b6436f88bb0db9 0x211421385ae8233 0x1e1c21386dc8973 0x185c32183128ae3))) (q (q (w 0xebc30586070fa2 0x12fc24488bb1292 0x35443543138896 0xfa41ff83528c17) (w 0xaac32b82cb07d6 0x219425c80ad109a 0xf8c1a4879086a7 0xcd428946578596)) (q (w 0x12b4410851b049a 0x19243e1806b0fa2 0x144e244844b0c86 0x195c34282930625) (w 0x16a408e87030146 0xfb4440850d0b22 0x179428685130f0a 0x24641f146578be6)))) (q (q (q (w 0x16cc32b86f08db3 0x195e1a980ad0b86 0x22ec08c84230f2d 0x19f208cc1fb0f02) (w 0x163c2568a0b0896 0x6d40dd87c30c0e 0x234c41e824d0c62 0x20ec149821705d2)) (q (w 0x1e041d083bd0232 0xb2c0fd84bf07aa 0x1e4c21186da8e07 0x195e32b813c8f0b) (w 0x115c1b5c36b0de1 0x195e09e8657015a 0x236c431813f0395 0x77c46f85cf136e))) (q (q (w 0x354019803910f6 0xb2c44b83e90692 0x195c1558353015a 0x77e28980268397) (w 0x1ea43d687a713c2 0x1fc417445138f4a 0xd4c165843f11f2 0x173e0e586570556)) (q (w 0x173c47685130495 0x72c1f6840107fe 0x72e1a980ad0596 0x24342e7c2a707c5) (w 0x1de23c3c2cb0726 0x228422587918852 0x135c30b86071292 0x10a43ba47c1897e))))) (q (q (q (q (w 0x1e4436f47758db6 0x1ac19a88208f23 0x135c149861707c6 0x12fc244850d0f82) (w 0x26fa3e0c7910eea 0x11c445381b5028a 0x3fc2ce87c3046e 0x1474223863d0c62)) (q (w 0x14343e0821705e6 0x28c3c3877b0912 0x101432b83530596 0x2b43c8844b0eee) (w 0x1e1e0e587730eea 0x143441088d10fb9 0x14341c247c18742 0x1f041ce824d0912))) (q (q (w 0xd4c3c388eb066a 0x2b43c8844b0eee 0xe160e587730eea 0xfb40efc50d03bd) (w 0x1ddc3ba8791070a 0xd4c05681cb0ee6 0xfa401c84ba8397 0x2b41578457070b)) (q (w 0xabc30986570396 0x195c05684570396 0x1e1e1dd89428397 0xb2c1db88630e05) (w 0x1e0c1ea8353015a 0x252a381c1cb0f0a 0x85c2a3851d0216 0xdb405e45478912)))) (q (q (q (w 0x5c410e88e9003e 0x257a0b8c83b0146 0x5140da889d1072 0xbbc0d981af049a) (w 0x252a10ec0610d8a 0x85c2a3851d0376 0x186c3e881710912 0xc44431844509ae)) (q (w 0x163c10e82f3063e 0x1e1c3c186570e06 0xb2c056835307aa 0x7ec25f87810912) (w 0x1b7a0b8c1cb0f0a 0x163a10ec7970846 0x5c415684bb0326 0x115c32b81cb07aa))) (q (q (w 0x21443fd40ad815a 0x278422588bb02e3 0xdda0e5c7ad0f4e 0x12243d389e1097e) (w 0xdde332858e86a7 0x13ae25f84eb1041 0x2b6165852f0159 0x151e15380d507d1)) (q (w 0x195e15588f907d1 0x219442687038972 0xac21386a08f0f 0xb2c3c387c18806) (w 0x11f418c4787909a 0x49c096880e8633 0x1fc6177803708fb 0x2b43fdc85d04ce)))))) (q (q (q (q (q (w 0x151c378483d8f0e 0x1f8e1c887e28a8f 0x21163a284290d91 0x22522e7c5cf0565) (w 0xd3c428c45102f2 0x1e1c05686f10b9e 0x226c44a486b907a 0xabc1f480330072)) (q (w 0x21ac41e80ad0de2 0x214642880ac90d7 0xebc35186ad0b0d 0x190c28f851d0a56) (w 0x1124279806b0c62 0x143410b88510c26 0x1e4419a83db0ef6 0xe743d983990146))) (q (q (w 0x100c486824b04ca 0x21ac1f6840107fe 0x2b416584050eee 0x20f41ea883d0f0e) (w 0xf8a1d7c2cb0a5e 0x1ab615986a3855e 0xffc1a4877b8de2 0x219420283d50496)) (q (w 0xb2c18e83290646 0xca64288323875e 0x1bc4194814b1089 0xec378432987aa) (w 0x1e1e1a783e707c6 0xca61ea88650652 0x99414588991129 0xca420083ff0496)))) (q (q (q (w 0xb2c432840507aa 0x218a194c3af015a 0x109c364483d8692 0xd242fe47478e8e) (w 0xebc1888863121a 0x2b423588250596 0xdde156837690a3 0xc8c133856508a2)) (q (w 0x2144056832908fa 0x182c36448518652 0x114440482e30972 0x224c4268317015a) (w 0x109c19183af0652 0x18aa171c2cb0056 0x4b427985cd0666 0x24b41f483350892))) (q (q (w 0x1434171816f100e 0x109c33086df0376 0xc4418f82f30056 0x213416583af0652) (w 0x5be42883230ae2 0x20942fe885b11c5 0xb2c21d80ad08d6 0x224c42d42e3875e)) (q (w 0xebc16582e3109a 0x17f20b7c16f0652 0x2094431890d0696 0xca418880ad08d6) (w 0x2b60b782cb075e 0x216c1a688970971 0x2b4426889310c6 0xebc165832902de))))) (q (q (q (q (w 0x54e3798152815b 0x2b436384290e61 0x121c0a2848082df 0xc8e2a382b285c7) (w 0x49c06a831502ad 0x151c1258265065a 0x2b442283230692 0xc8a194c865080a)) (q (w 0x1ac4228821066a 0x1dcc244851d0c62 0x1ddc3ba84510652 0x83c3c8850d0a5e) (w 0x1bc2191c16f0596 0x52e19188450296 0x1dea0f1c1e30565 0x2432191c2cb11fa))) (q (q (w 0xd4c3d44329853e 0x72c3d443338f4a 0xb2c1d083290f4a 0xf8a0e5c4510aca) (w 0x52c4fc81cb04fe 0x24c41c888068397 0x17ca0e5c14b0396 0x16cc2f285c3116e)) (q (w 0x9fe32b83e305d2 0xc4a1a9c0ad12a9 0x16a42f986850a1a 0x17942e1811d0b22) (w 0x11f4165852f0b66 0x35c1f3411d8296 0x20bc094822681af 0x1baa06bc0d70627)))) (q (q (q (w 0x44c06b83e1105e 0x111c13f8293023a 0x52c32b847d0a5e 0x115c1b582cb0396) (w 0x4760a5865708fa 0x2b436384270e65 0x9fe21386de8397 0x47608e87030295)) (q (w 0xcca1b5c9ef0451 0x2434231892d0aca 0x13aa199c2cb0742 0x27843d387a50912) (w 0xd2443187a90f5a 0x118c43143af866a 0xc74403892d0692 0xebc36c44298622))) (q (q (w 0xccc21484510aca 0x474188831d05e6 0x9fa08ec2cb0296 0x1d1a0a5c9d30a1a) (w 0x1b7c1bd81cd06d6 0x52c0158427041e 0x1cd208ec11d0396 0x52e05686c70846)) (q (w 0x14341ea81710231 0x8743c0844b03f6 0x9cc1e386f68233 0x11bc27289490582) (w 0x147431887c30c0e 0x4640ef835f041e 0x15943c084890896 0xf5442689f903f6))))))))) (q (q (q (q (q (q (q (q (w 0x1e1410e850d0296 0x224208cc451023a 0x1ac3e8847103de 0x135c30b861b0f86) (w 0x12fc3c084890896 0xbcc18e81fb0aca 0xb2c3c284510232 0x14340a583d5109a)) (q (w 0x243208cc11d043a 0xab423e41718542 0x1f5433441cb90ba 0x9fe0da81ac83df) (w 0x64431a823303dd 0x189425984bb097a 0x84c2ce890d0b1e 0x5c43ee883b0c7a))) (q (q (w 0x213416583a1077a 0x5c61ea814b0f06 0x275c3a484230d91 0x167411b81b50b1e) (w 0x3fc107851d0c7a 0x115c2448171088e 0x14bc0fd81cb0f02 0x52c1ea884d0596)) (q (w 0x47408c821d0a1a 0x213448682ca82e3 0xddc09e41ef8f06 0x4741ea884d04ce) (w 0x19c421186608427 0x18e445884dd0376 0x1e04244820f0a3a 0xc7418f81fb0426)))) (q (q (q (w 0x143408c817105e6 0x52c10e83d50596 0x4763c38119823a 0x111c1a9811301ad) (w 0x22a4165811d0652 0xd3c1f383e30076 0xca436c40d78232 0x22a41f180d703c6)) (q (w 0x35e08c82cb069e 0x1a8208ec70310c9 0x218c1a687471346 0x224c0158427023a) (w 0x46416580d710ca 0x25e04b864a81af 0x4641a788070645 0xc9c08e417181ae))) (q (q (w 0x5c44328893100e 0x35e08c82cb01ae 0x4f208ec1270905 0xf54056858f0ff2) (w 0x5c606b813d909a 0x7d428e81cd0a0d 0x186c4c987d1041e 0x12fc24484d70c46)) (q (w 0x23c2fe878108aa 0x20d40fd890d0696 0xbcc18e831110c6 0xf54165878502e2) (w 0x35c426814b0f06 0x68c094414b8232 0x17f4172858f0dc2 0x218c0f7834b0732))))) (q (q (q (q (w 0x52c0b8831d0622 0x35c42683d50f06 0x2b605682cb0232 0x147206bc20f02dd) (w 0x264c3e881f705c6 0x9c047864d0c92 0x14bc1328777073a 0x5bc05683ed0596)) (q (w 0x1dca08cc50d0eea 0x14bc3bb811903be 0xfb4228877501ae 0x1004125890d0f22) (w 0x101416580ad07fe 0x73411488448233 0x23c30984491186 0xe641ce83db07ba))) (q (q (w 0x1004202890d02de 0x52e05682cb0a1a 0x20bc42284b7114d 0x115c30983df055e) (w 0x35c297814b04ca 0x10143c8824b0232 0xb2c05683ff0802 0x15940e5845081af)) (q (w 0x92c49685128233 0x27fc08c826108ae 0x10041f6852f087a 0x2b406b82cb07fe) (w 0x7d44b1851c81af 0x180c3e189930c62 0x83c244844908de 0x1dcc29785f90eee)))) (q (q (q (w 0x92c3d9824d04ca 0x23c1ff816f121a 0x2b4165840111fe 0x46606b834f1152) (w 0x22a448681590495 0x100406b8119069e 0x35e16580ad07fe 0x35c165843f0159)) (q (w 0x2b43e082ca81af 0xb2c21f813d01ae 0xd3415940ad815a 0x4cc4e740d7848e) (w 0x204c3d94119825a 0x1d142938754827b 0x63c370414b8cd2 0x5be29787a882b3))) (q (q (w 0x2b40da81af0039 0x72e082865e82e3 0x77e39d80930d31 0x1efa0f1c4cb0da1) (w 0x19a40dd8093041a 0x3fc08981150d16 0x29043b641ef815a 0x836084879e83f7)) (q (w 0x19fa109c1090da1 0x2b449d421d8202 0xb4438584128583 0x1e2a165c43108a6) (w 0xb4420642e38426 0x187a172c43108a6 0xc8e05682ff0b16 0x1052193c4491265)))))) (q (q (q (q (q (w 0x145c4bb43339152 0x2b417e854313b2 0x8440a381f686a7 0xd7e056861c8423) (w 0x25221b5c1930251 0x41433643778532 0x25ac34e437b8d9a 0x1f8449f88490f3e)) (q (w 0x28f435a43af815a 0xf56056801c878f 0xdda1eec52f081d 0x87435043df8892) (w 0x76c43e8a2c843b 0x18242858724880b 0xa644b989d9127e 0x2b435786bb0d7a))) (q (q (w 0x3e21eec3dd07da 0xda44d4440d9426 0x1aac441808a882b 0x105420982d1058a) (w 0x253420783dd0596 0x15d40d0408b8d66 0x9402880ca8343 0x176416e83d30842)) (q (w 0xbfc21b85e71112 0x1082028c0ad0532 0x178417a897b018e 0x187449f83ad0762) (w 0x32e05686531382 0x13bc1f683790d92 0x1d4c297874b0e9a 0xb4608486c88597)))) (q (q (q (w 0x14bc3a2874b0596 0xec418287fe8597 0x194c30e81b7075a 0x1bbc398866d10fe) (w 0xf76056876f0eb2 0x1b2c36080510cc1 0x19d406540518db6 0xf7402884190cf2)) (q (w 0x274391842080a3 0x25cc40f81b7111a 0x1b4c339873710fe 0x1d7c37d876d0f3e) (w 0x2b41bc80510f32 0x14bc27783ed00a3 0x276c0798a2c8197 0x55410485d10146))) (q (q (w 0xb2c06580f383b6 0x6de06281a08197 0x1e7c4b9888d0842 0xf3a0edc0ad0eda) (w 0x1b540f1815f075a 0x31406e840c82bf 0x15240af81a1015a 0xbcc17a82f9111a)) (q (w 0x194c30e89730fc2 0x2b41f681db09de 0x33c09488da81bb 0x32c0afc1c70342) (w 0x209a065c08b0596 0x14bc16580cb02be 0x165c33840cb8116 0x2b43b5878b07da))))) (q (q (q (q (w 0x1d243c5821302be 0xf54045852f0196 0x57e1d6897a8197 0xfb43a2893f0ea5) (w 0x1b340db8a468343 0x3720dbc0ad0eda 0x1441d78111038e 0x6840db84ef06f2)) (q (w 0x17e419a852f0116 0xfb406584550e16 0xfe406780aa80a3 0xcd404581a100a2) (w 0x32c22a870b0bf2 0x2ae168874a80a3 0x7ec0f1893f0419 0xcd41f6852f00a2))) (q (q (w 0x32c22a870b0bf2 0x15d437c405187aa 0x144065c7490e3a 0x25642ad40518116) (w 0x183432183770a56 0xf4c2ef85d91162 0x37605684bf0532 0x102420589df0665)) (q (w 0x190c15d8842836f 0x183c30388490c2e 0x76e05682fd097e 0x1d2c0ed832706ed) (w 0x1d5406e8335036e 0xfb43a787450ea6 0x2b437641db88d6 0xcd41f684ff03c7)))) (q (q (q (w 0xcb42a2861083f7 0x78c300885f039a 0x2b41f687710e62 0xcb42ba812683c7) (w 0x3743d4420d8c02 0x7ec0f1820d0f4e 0x3cc21e8333066a 0x102c204846b07da)) (q (w 0x76c29880ad003a 0xc4a06ec08b00a2 0x24f425340f38aea 0x112427f89730c12) (w 0x1e543c984bf041a 0x1c74056878f036e 0x6dc1a9878a836f 0x1e543c9874907da))) (q (q (w 0x14404580dd0ed6 0xcd407981a080a3 0x14422a870b0bf2 0x32c056801d0116) (w 0xc0c2a040518116 0xeb437a85ab0ade 0x42430e893b05ea 0x2124479841b0d92)) (q (w 0xfb439687e110be 0x1d1437484a109de 0x1d443a587430e9a 0x32e056805105ca) (w 0x32c017c0ad005d 0x14429782e50e96 0x11c402d87288197 0x217c30b88f30296))))))) (q (q (q (q (q (q (w 0x114c3a884890fd2 0x4640c984750892 0x2b4065875500a2 0x32e224819680a3) (w 0x14605680510039 0x22a06ec1b511c1 0xdbc0c6408b81e6 0x22c02840f386d2)) (q (w 0x166a00ec0ad003a 0x14605680530376 0x1b1a045c0dd046d 0x13ea06ec7370212) (w 0x72c350414b815a 0x7407989a4832f 0x18044ef85a28343 0x3de05680f6836f))) (q (q (w 0xe2207dc0ad01f5 0x2b421c41cb815a 0x78e056843483b7 0x3f207cc0ad01f1) (w 0x2b41eb40fd815a 0x83605683d283f7 0x10ca109c0ad086d 0x2b41c642bb815a)) (q (w 0xb46056838e8597 0xf62172c0ad0715 0x2b44164303815a 0xb7605682dc864f) (w 0xb6a16fc0ad05bd 0x2b417042db815a 0xcce05687e685c3 0x24e21b7c0ad0b35)))) (q (q (q (w 0x2b44ca4389815a 0xe3605687e88717 0x14b21c7c0ad0c81 0x2b442f43af815a) (w 0xf4e0568972879f 0x260a1ebc0ad0fc1 0x2b412f43d9815a 0xa5e056829684bf)) (q (w 0x1fda0b1c0ad02c5 0x2b44bb43dd815a 0x1036056857887f3 0x25d2207c0ad1009) (w 0x2b443f4413815a 0x10660568700882b 0x5ea211c0ad0ef9 0x2b4510417b815a))) (q (q (w 0x10a60568926884f 0x10b2218c0ad0fd5 0x31418140ad815a 0x10ce2f083d6885b) (w 0xf520d0c9130341 0x261c16541af835e 0x25404b86c6886b 0x25e02980fa812b)) (q (w 0x84a12dc25b05bd 0x10407144378fbe 0x6de20181b68873 0x84a21dc05d05dd) (w 0x231225cc2f507e2 0x84a1b1c36300ea 0x1d407b44cb9116 0x1b7a03ac0910166))))) (q (q (q (q (w 0x212415d40918212 0x1b7a15dc3a707ae 0x2642275c67d020a 0x3fc2e184fb80ba) (w 0x1afc300801b087e 0x2443d187ad09d6 0x1ebc2bb85c289d7 0x15042fb814306ee)) (q (w 0x8c427384950912 0x18c430687570466 0x1de41c683d90c2e 0x1afc201879709d6) (w 0x2443d1870f0f56 0x8c429787b08463 0x2422048c0910f46 0x1eec17842319326))) (q (q (w 0x1256446820c8467 0x245a242c1550909 0xcf40a544e78a1a 0x141e17982da89d7) (w 0xac2289c33d0605 0x152c07c42b1858a 0x143fa452b8b7e 0xad40d381988a5b)) (q (w 0xf520ccc19d0d8a 0x18401f419d9136 0x69e15588f90d8a 0xf522a1c1b307a9) (w 0x178c1ea454780c2 0x14ae29582dc8ab7 0xb422b8c38d0b89 0x1fd444f4579867a)))) (q (q (q (w 0x163e31483ce8b17 0x22a2cbc3ed0425 0x22c4415459b8322 0x21822d1c3d90ae2) (w 0x137c1e941898312 0xc0c14e892889bf 0x93c44683f707ea 0x9441e9893f04ae)) (q (w 0x116c206424f8532 0x49425545a988c2 0x8e412745b38242 0x16cc19e82510b52) (w 0x93e14c83d30c12 0xc0c07e82d905a1 0x16a615483ea84a3 0x25b22d9c91b07b1))) (q (q (w 0xfcc0f145bf8816 0x173630683d88b8b 0x7cc0fb807b0a75 0x15c41d781b91326) (w 0x17460b488b280f7 0xbba2ecc5bd07ad 0xa642d9416d82da 0x177e1f9835e8b67)) (q (w 0x16aa164c5d90591 0xf5a17bc2fb05ee 0x231a21ac255086a 0x8dc03a81670012) (w 0x104a03ac0fb016a 0xa0c3f741678a1a 0x20ba141c2ed05de 0x17960ff81b30066)))))) (q (q (q (q (q (w 0x180400d84fb0fe9 0x21c2df894f088e 0x13ee18f805f0a5a 0x6c155804900d9) (w 0x2a2024c2c5129a 0x2fc0f581ff0ff2 0xcf4219820c817f 0x141401580910d66)) (q (w 0x2fc10d81e10ff2 0x14b409a803d0366 0x7e4125837306ea 0xb1414180491226) (w 0x17c4db829307da 0xf5a048c4fb063e 0x7e60e581eb930e 0x253c15181350a59))) (q (q (w 0x26dc04884470507 0x12aa048c31f00be 0x253c22344ab8b9a 0xb2c49286d089f7) (w 0x23e409a45bf883e 0x17c048852d063e 0x17c14189b68123 0x173610585708507)) (q (w 0x92c1b98375017e 0xc40d9806d0036 0xb1404882b50332 0x14b44db831f088e) (w 0x17c0df81b50506 0x208c09a40918386 0xc7c02f852d0122 0x244a048c1c3037e)))) (q (q (q (w 0x253c22384030092 0x6fc048831f053e 0x722024c9b700be 0xf52048c1330262) (w 0x64c25d40498092 0xa4c40640bf855a 0x66618d83ce8267 0x6b40e0c1c10b41)) (q (w 0x1b4a0a7c1d5029e 0x43608686950202 0xb920e4c8a30f39 0xf3c43482c112fa) (w 0xa0e12a857883ab 0x1e6a0a7c18f029d 0x64425a429f8b32 0xc6e18082de858b))) (q (q (w 0x1d5213fc27f07a9 0xb0c17743758a5e 0x11e424e42c385e2 0x127619a81ca88f3) (w 0x78a296c18f07a9 0x95424e4579874e 0xc7c1a482b28b33 0x119c0cf42b392b6)) (q (w 0x173e44b85ce833f 0x1222f9c8970d59 0x41c1914049822e 0x3ce12280f2822f) (w 0x1792191c45d0ba1 0xde42df42238446 0x146082805088bb 0x1e222dfc24d05a1))))) (q (q (q (q (w 0x83c36345d181aa 0x180e21189088bcb 0x8b22e0c1b50b81 0xf0417646078a5a) (w 0xa4c28343c18f7a 0x8340628a0c8a0f 0xa1423c460b8606 0x1e8c0e48198850b)) (q (w 0x133c4bf41998f3a 0x36401680ea8393 0x85c34540d981b6 0x183e01980da88f3) (w 0x184608382ff06bd 0x1cb22d1c1bb0b45 0xdc428a461b841e 0x1b740dd866086e3))) (q (q (w 0x36606c80e48c3b 0x72a072c1c50381 0x67c25d41c184aa 0xac4259419f8966) (w 0x28c20e2c4470cc6 0xabc14846238556 0x189602582e08523 0xabc417812d0a11)) (q (w 0x12b2315c80b069e 0x6f231ac95f1072 0x6f60f181db05f2 0x17a231cc2170d01) (w 0x17a613085ed0f92 0xeba31ec5750b5d 0x18f435046419326 0x19264e683d48c7b)))) (q (q (q (w 0x1372325c2c507a9 0xa6416e464d8912 0x3040f380bc8caf 0x79e01b82b08183) (w 0x19c2158c1050ccd 0x103c35c466d820a 0x25e426f46718d7a 0x2172275c33d09d6)) (q (w 0x5c23746738fe2 0xae415f84a4802f 0xd2c1dc839a8573 0x1d4c2258750857f) (w 0x19e61d383dc8ceb 0xb8233ec27b06c5 0x7ac16846958b7a 0x19ec08286dc8d5b))) (q (q (w 0xac615886c68cf7 0x1b061e18317088d 0x99c366c2ad0cc9 0x26ac125447d88fa) (w 0xfcc15d41a98352 0x1b5602080e68577 0x100c223836707cd 0x1eac4ee877e86cf)) (q (w 0x116e230845b0f1a 0x1b4236cc3a70395 0x19941ea466d8cda 0xff615683fc8dbf) (w 0xf520acc06102b1 0x1f6c440800505ae 0x28c046821b032e 0x8741e383bd01fe)))))))) (q (q (q (q (q (q (q (w 0x1b1401f408d8d6e 0x17447c82a30086 0x1bc01882ec807f 0xc7c2f7805d0092) (w 0x65c10e83c701fe 0x95444e40438d6e 0x27dc10186b9028a 0x1b144f286aa8d8b)) (q (w 0xb5c43780050436 0xf6440185ef00b6 0x234021802b0d5e 0x1af40cb821d0d6e) (w 0x1aea046c3c70a5e 0x10c357421b87f2 0xb5e20c86ba8087 0x6be44286e3035d))) (q (q (w 0xcca362c2fd06bd 0x4e448546e38096 0xebc0a28a0e8dd7 0x8ac0e680330366) (w 0x1aa4355818f10fa 0xdfc35846ed8d4e 0x137c14b867112c2 0x1afc38d808d1136)) (q (w 0x3540198223039a 0x21f40c586a1018a 0x1bb4355818f062a 0x23616984d10d4e) (w 0x1aba0c5c15907a9 0xf52111c08d0a8e 0xbcc20c81b509b2 0x1adc37e82ed0072)))) (q (q (q (w 0x1abc2a3808d0d5e 0xe40d74547811a 0x134435b82230dfa 0x151c35d808d0d5e) (w 0x112431a86b8835f 0x2fc0b884bd08f6 0x1abc0c983fd09ee 0xb5a05fc24d011a)) (q (w 0xc7c32f80bf0376 0xbcc35882bb0d6a 0x88c17886a705da 0x23435781af0d66) (w 0x68c244821a817f 0x1a9c05f82670d72 0x88c17682f105e6 0x23604686af09a2))) (q (q (w 0xf401d822b0d55 0x53c43e408d811a 0xbc35b83d502aa 0x23435e852f0d6a) (w 0x2362f786ed0d56 0x2fe23f817d1395 0x53e147817f093d 0x264c11b86030a99)) (q (w 0x22f20b8c59d0a96 0xc042d1417f8ba6 0x85428c8164835f 0x203c274816c82cb) (w 0x92a0b6c26711ca 0xd2c13388250586 0x75c2be421b8bfa 0xa3e297874a8447))))) (q (q (q (q (w 0x48409289d50e11 0xfd419b893e8243 0xccc30685888577 0x37c06142c387b2) (w 0xa5c03e830281bf 0x1f61eb85e1018e 0xa4c1f684cb05b9 0xf8a16bc3eb07ce)) (q (w 0x157414985e70b2e 0xb5c06280f90a56 0xcfc04d825085af 0xcde0f0887284a3) (w 0xfae178803d0465 0x1cac3ab85750b85 0x1f9401743fd8d7e 0x132e13c832288f7))) (q (q (w 0x10c413b83ad0ffd 0x169c1d682c089d3 0xc24182812f099a 0xc161c685930682) (w 0x1f8a184c155005d 0xeec06989a31182 0x1da40eb80e48683 0x60411544f793ee)) (q (w 0x103a253c4bf094e 0x211c1ec45198a1a 0x122428c83fd0bf2 0x217412683910d36) (w 0x24341d082a10b5a 0x14ae34783b70d32 0x243434782a30d09 0x14bc34f45478d32)))) (q (q (q (w 0xedc1c885f88a9b 0x1a3c431854705d2 0x151e22a83b70d32 0xf64401865b0959) (w 0xedc34c868f10c6 0x9c413f864c8aeb 0x11c42568181028a 0x185c40180170956)) (q (w 0xe341ec850f0526 0x1a7c244840f0aea 0x151c1fe844b0a5e 0xe841bc86970d36) (w 0x1a7434c890d056e 0xc642248948802f 0xf64306852f0d3e 0x217414982670d3a))) (q (q (w 0x1a3c1db8863002e 0x14ac34f40178d32 0x1a3c43180170a5e 0xff200bc3b70d32) (w 0xe4c4fa42718a32 0x82c433868b103a 0x9c420784270a16 0x9c62a6869b0742)) (q (w 0x14e419d856f092d 0x1ffa13fc50d0b0e 0x1a0c13f816707ea 0xf3c31486970d1a) (w 0xc6213fc49302d6 0xcd41c884f30892 0x146c13f869311fa 0xe341e786310c52)))))) (q (q (q (q (q (w 0xe841fe850d0712 0x128434c890d056e 0x14bc34f827108d6 0x9bc1c885fe84ff) (w 0xedc1dd869904fe 0x22ba138c52f04e2 0x20241ec824d1096 0xf7a13fc4d10602)) (q (w 0x9fe1ec827f0c1a 0xc6412686250e3d 0x212c30683770892 0x1a7c02283d90532) (w 0xc6413f865c8633 0x1a6448683bb0cfe 0x1a7c2218441002e 0x9fe138869d0a5e))) (q (q (w 0x1a2c4d1834f0681 0x14bc21e8699121a 0x9fe046827f0d26 0xbec30b85110919) (w 0x12fc1fc838d081e 0xe8434b868d0d06 0x1a7434c890d056e 0x1a6c2448271002e)) (q (w 0x5e297869f04fe 0x22ba138c2450bd1 0x8d426e427f8bb2 0x100c35542fb8a3a) (w 0x23b420280a48633 0x1a642018601003a 0xdda19dc67f0d16 0x286c34343418896)))) (q (q (q (w 0xf4c30483410d3a 0x250c34d84570d1e 0x1a4c19d83fd036e 0x1a6433f84030c02) (w 0x1a2c297869f002e 0x93408e869a8677 0xfe413f84870912 0x10640da83d5030a)) (q (w 0xc9434782b30d26 0xcec3458699063e 0x476297869f0942 0x111c0c2c1150cfd) (w 0x5c19d811d04ff 0x136c2c384dc823b 0x1a34341838d0c2e 0x235a1a0c3590d3e))) (q (q (w 0x6d41ea8191061a 0x614223895b0682 0x5c34c811d0d3a 0x47619d868b0a5e) (w 0xcec08e82f304fd 0x15dc3424017802e 0x12240bc869a823b 0x1144286838f07aa)) (q (w 0x6ec20a868907fa 0x1a7c34e84bf020a 0x1054344811d080a 0x19fc34f81bb020a) (w 0x1a0434580170cba 0x96c04b40178a5e 0x240c1fe411d80a6 0xfbc1f886f4830b))))) (q (q (q (q (w 0x9fe3e583fc84b7 0xcee33380530e61 0x5a0f2c46903c9 0x14241fe43418126) (w 0xe461ce802a86ef 0x30a1a0c3410d21 0x53e0a7849f02fa 0x5f633081010cb9)) (q (w 0x5f408581050d01 0x5f6286840c8217 0x130c20943df867a 0xa6c18143ef87ee) (w 0x31c12844138192 0x1d54256875084a3 0xbfc21b80968887 0x123644383fc886f))) (q (q (w 0xff21a7c34f07f9 0x7641fe41d783ae 0x125e28183fc83b3 0xff226dc50107f9) (w 0x114c1fe44dd8a0a 0x1146277845088a7 0xd52279c4ff07f9 0xd2c1fe435589de)) (q (w 0xd361a683fc8697 0xff21abc4ef06ad 0x13bc22b44ff91de 0x14062fc83fc88af) (w 0x1c42281c5ff07f9 0x267c1fe450589de 0x143e3eb83fc8a13 0xff228cc5c707f9)))) (q (q (q (w 0x1c341fe452b8e16 0x10be21783fc8a8f 0xff22a6c4ef0b95 0x9bc1fe4575909e) (w 0x15de3e683fc84df 0xff22c3c4ef0c65 0x7a41fe45898e42 0x153e2a783fc83d3)) (q (w 0xff22cbc9c307f9 0x13bc4f045a393d6 0x16b627788d48b4f 0xff22e1c95d07f9) (w 0x27f41fe45c78e4e 0x176649583fc8b97 0xff2146c28d07f9 0x15f41fe42cd859a))) (q (q (w 0x15ae2b583fc8afb 0xff2102c20507f9 0x13bc2b245e99432 0x15a62b483fc8acb) (w 0x25822fcc83507f9 0x13bc0a945ff89de 0x7600e83fc82a7 0xff206bc0d707f9)) (q (w 0x10141fe46039016 0x4f609e83fc880b 0xff2319c92307f9 0x21041fe4635921e) (w 0x66627781988c9b 0xff232dc87907f9 0xa441fe462b8c56 0x88e11183fc8523))))))) (q (q (q (q (q (w 0x116a0d4c1a907f9 0x13bc1b3445b89de 0x86e10d83fc86cf 0x6da15fc2bf07f9) (w 0x13dc1fe41b789de 0xff633783fc89df 0x30c00f8137008d 0x6fc002401f8112)) (q (w 0x219c2b840058386 0xf6422584c4808f 0x36e06d80e68187 0x14d20dfc3070441) (w 0x1b9439c83870b2a 0x146c0b583cf0c52 0xe24286838d0c62 0x1cb20e1c09b0742))) (q (q (w 0x11740e583351346 0xce43ff41cb8056 0x72c13a81c305ca 0x253c0158601056e) (w 0x1b9439c83bd0786 0x1b1c354873b0e5e 0x146c0b583d7130e 0xe24286838d0c62)) (q (w 0xe841c488670742 0x70e0f584fc82d7 0x37e4a780df088d 0x1cec036804501ba) (w 0x28420e5c6a901fe 0x72c06e895b0882 0x72e35480ff0e76 0x7ae373805b0e25)))) (q (q (q (w 0x102c07541cb8396 0x2ec06e86a901fe 0x253c06e40bb8396 0x2ee39d80bb0443) (w 0x1cec05d80450441 0x10437340bb8d52 0x256c22342218d52 0x3fc20480ea84eb)) (q (w 0x2dc11080dd0d52 0x256c06e40b78396 0x1cec05b81eb00da 0x1ca05bc22101fe) (w 0x3744ad821f02ea 0x30411081cb0e76 0x3fc05b80bd0112 0x9d2039c6a90176))) (q (q (w 0x6c30080890172 0x11403484fa816f 0x3ac034c01b0c02 0x3fc39d8601016e) (w 0x374039801b0d52 0x5d406f40738562 0x640368071008a 0x1a2408086c68033)) (q (w 0xcd426d407380e6 0x23c50f8094816f 0x198c09484b4812b 0xe3c25e84bf0e7e) (w 0x1d0422b850d0912 0x13e205cc52f0e7a 0x17ec2fa844d0006 0x1e4064801507a2))))) (q (q (q (q (w 0x187c18d865705ba 0x1b94333833b012e 0x152439880730e5e 0xf3c31483d70b7a) (w 0xf440018534812f 0xb7403c80c9002a 0x1b9419980f905be 0x152439a80730e5e)) (q (w 0xf3c31483d70b7a 0x133c441872c802b 0xa4c14c873f0312 0x144c12683908177) (w 0x23c07a80bb05b6 0x1c8c14b40bb8096 0x5402b87130176 0x25c192850d131e))) (q (q (w 0x1cbc372873905e6 0x11ac0b586c700e6 0x185c39a87310172 0x17842de838d0c62) (w 0x56297874107ae 0xac05dc4eb0e59 0x111c1f681b70a1a 0x2e40b5873b022a)) (q (w 0xc0404b40bd8e6a 0x2f204bc7310cce 0x14bc3a08097002a 0x2e423586c70e6a) (w 0x1d040d78388802b 0x45429788670cce 0x5ac03984470226 0x25e00a84030e62)))) (q (q (q (w 0xcec30f895705b9 0x1cc436380730cce 0x2f62de85490806 0x1cb41d583491345) (w 0x1b9a060c8670712 0x1b9a06ec3490be6 0x3744c5845103e2 0xc940608089029e)) (q (w 0x454197895b0656 0x5ac39d83d7017a 0xbcc00a84030172 0x173400f4015812e) (w 0x1cc22281bb008e 0x199c188886302d6 0x180418e8741063e 0x7e39d8015062e))) (q (q (w 0xfb420180bb0e69 0xccc04a81130d82 0x1cc13182ef0096 0x5ac3fd802b0d8e) (w 0x5400f850d0172 0x1a2443384e6808f 0x11c30084470226 0x1fec015838d0c62)) (w 0x5ac39d8015003e 0x158172 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,19949268501703615915835398),(2,8412526042863006523531),(3,9664806928),(9,1324114368224616471),(10,1013409982253522998),(11,123709487775768),(12,4624946525520637617903571123183758),(14,995415378846400626),(19,1711431087903563868),(21,1753174),(23,15436537953),(31,936862535705043083),(33,10469621793),(36,8412728721339046895761),(40,4169319975817327067153),(44,193138594659002634868287946758),(52,564568665895151981096003018889),(53,3383667),(57,12214255649),(58,29233222134314316329596796922178171858345584148490),(61,282284484801071862511349022752),(62,409868250168680467),(69,11806758476523107713056),(70,156),(72,131953275027594),(76,117570471175457090184601610),(85,15033909281),(86,508960090112852000),(87,1085487920612253835),(91,134155586125907),(95,1080990919330046118),(97,517973337956999210),(101,8670879544034477555811),(102,27203266064684118037315590),(107,8634067138824910782578),(108,8117549279416289566868),(109,66498963696978244131717258),(114,8892357563211104788655),(121,1035949424760234190),(123,1288047087694594070),(124,1288047087694594062),(125,1288047087694561294),(126,1288046537603203086),(133,10201727009),(134,15033630753),(139,3579082724898160984081),(140,16108052618),(142,6775032974612055878588697816588305),(144,1630431714076123171),(145,203417369329699),(147,1368202),(148,1400970),(149,102266997989527),(150,1859722),(151,222108060024866),(152,1384586),(153,120402764980251),(154,1482890),(158,571997215002210520882378014834),(161,194621209362531),(165,50583642456090),(166,1324114368224616454),(168,1040428282691272873),(169,8523413677836462268531),(171,1040455772025569454),(172,8486434621845811880075),(173,126456052383911),(174,126456052433063),(175,2312442312143882537840047045541906),(177,1504253408134668358),(178,517290344560671889293384632693874143731746),(179,7718404188),(182,72846304045475188767637681),(183,15369773168),(184,15975272211790069760031),(188,1080990919330029743),(189,16926990841650492131713038),(190,7718322258),(191,15938383244286520385567),(193,54978467397642),(194,1058472919313989746),(197,1035941726299537547),(198,8486475169637500305608),(203,10470162465),(204,70730646958599258543751206),(205,8633913992245169733770),(206,127005875323022),(207,1058470170803470504),(208,569521335145023207765188395208),(209,1080993117078151307),(210,8744693534779314937998),(211,8080610766818475344011),(212,8671010171516301705330),(219,69823878811473873017741427),(222,1010265461218782103974638534688),(223,279804675603033005059572375586),(224,12618036865563303231567),(225,517963990832963606),(226,4787230566592869173743951543910560),(228,72544220164525770350887084),(232,168228903346194),(233,168232929878034),(234,66194370657973198062354454),(235,100617462112370),(236,102816485367922),(237,1585320401054597152),(238,102266796671155),(239,1031424380426772503),(241,1585320401323098144),(242,134702188298408),(243,995415378242396303),(244,124257230536818),(247,557129238669591922964911546399),(248,1058466873409249419),(252,48384350765126),(253,1558296054712582170),(256,828762947891413043),(258,1017914133046280306),(262,1558296054712647754),(264,1396172513025007638),(265,1585320401323032608),(268,1612413472376422503),(269,571993588077137183757495582822),(270,10470228001),(273,8338910223695510675570),(280,15975272211790069809183),(281,8634058125027579117706),(288,14794739153262386675778),(295,4243233072146943696927),(296,856757880895007686586643243027),(300,1842034376712790050),(301,117269494288334069109948482),(302,2068998919981883390543564107759622),(303,827042477460455760500823244872),(311,72544220187049265643176050),(312,8892357582454437519499),(319,1017933926738837618),(321,103367400792108542871592982),(322,131957033328807),(324,1103513866007642316),(326,1049459124130234482),(327,16174760032),(328,8670956121169920614514),(330,2028466291749516073564784185065478),(331,17594266632214),(334,12765628834200420605963),(335,15369764897),(345,4746648415922599919730864003055761),(348,1630361895557537869),(349,481935193746874447),(351,968391028141899890),(352,53332488683552),(353,515045622238861879591110434838),(354,1062978719843836079),(356,3948067152569081397327),(357,1540279456911376406),(358,8412701704137785655410),(360,1540278906820018198),(362,118761684885527),(363,542281209391555010140188172302),(365,1504246261309063238),(368,1504245711217672206),(369,123159932780577),(379,123314603015258981840576578),(381,113652604369893078814294049),(385,1558295504352788506),(386,30226724523543885003358225),(388,100617059360865),(390,1058442681200550027),(393,1532042),(394,12550791322),(396,123709890977978),(397,12322933991431280402446),(401,4132543606551738720290),(403,15200626076826246447136),(404,68917073739274662092333259),(406,127008761258150),(408,1080981022584717456),(409,17594266599438),(411,8523229028602338467990),(416,1013393482733314071),(417,916177787583101432530488442964),(418,12470512451469814947858),(419,12470512453668838203410),(421,118211795902578),(422,120410819158130),(423,120410953375858),(425,508965588275265615),(426,119860996235379),(427,119861130453107),(430,168232929878039),(431,53332488618016),(433,16617236399593237087901235419493253126),(435,557139214263188324893569794163),(437,15772016811),(439,2066251526631850164238),(440,16443449524),(442,15101018224),(443,124258908258418),(445,113259361976353),(448,1612380482732572742),(449,1657386792460812368),(450,8670987649120252543115),(452,7718240312),(453,30790016974870),(454,413),(455,63779258597480),(471,432),(480,8744783628215493673102),(483,15033663521),(485,1085496716705276043),(487,420),(489,416),(490,174),(491,428),(492,424),(494,53332220182560),(495,63228496011351),(501,8634058125027579355278),(503,63779258458189),(508,62129588469840),(510,8671010163818981802098),(514,12550856818),(518,63779392733266),(519,63779258556504),(520,932353984919879819),(521,12765556771658379026443),(522,3691380768),(523,29319845736440270149648410),(524,62129588273200),(525,1585320401323024457),(526,29319845686869884500394006),(527,12618090910408166268998),(528,12765628834750780792858),(529,3288653839),(530,12322888959833724805134),(531,62129319903288),(532,12322861933837510909966),(534,1558330689328922698),(535,1062978720179503218),(536,6980042808),(537,347),(538,463919145969901590),(539,29319845682366284872990737),(540,66496823744058005491163275),(541,936862535235281035),(545,13208949747142928121926),(550,194620672491619),(551,194621209395299),(552,15705333875),(553,129208120270962),(554,15705358563),(555,15436898419),(556,10551929453568162258970),(557,1666451723256750181),(569,1666456668710273139),(570,129207784300683),(571,114363102445583),(572,12483493945),(573,828762948495392865),(574,1058472920455176367),(578,1040455772025577647),(581,1585320400450560032),(582,1062978720179241074),(586,1878051628255952970),(587,134155586650226),(590,1540347076943732806),(591,131957033337000),(593,409871001766641678),(595,13356284967166013169762),(597,58830449360938),(598,1612350795918622790),(603,1058448728716075162),(604,12986944727088460570656),(612,1085496717980573866),(613,4132543606552342700066),(614,14942313113000029519938),(615,131957301805228),(620,932341891634380939),(621,134155586912370),(622,134154512908402),(623,63779392602162),(625,8892357580805170086086),(626,1612345298024587305),(628,2109618216107070640650051714875426),(631,72846304054465343981478002),(633,124808731189362),(638,12618090910408166268950),(639,986406529451376754),(640,124259042738290),(641,8671010171515966210162),(642,8043753311868605218931),(643,1504317188130594886),(644,8892389116448459006066),(647,1058473471284658290),(650,16443408564),(652,1058472920119361650),(659,1657386792259280913),(660,8892123336992314818592),(661,124259646742642),(662,12550758539),(665,14351864145614343323654),(666,203417369329714),(667,85771571437601),(668,213311967002658),(669,4206308036808745959442),(670,14942159955973048975366),(671,15089733908562725388294),(672,224856839094306),(673,11409866894),(674,3449143),(675,124259109585010),(676,3514655),(677,3547423),(678,579422437386274564424498511987),(679,124256894992498),(683,3514649),(684,3547417),(685,127558852821175),(686,3383583),(688,2547999),(689,1657386792259280973),(690,8855477611153751400563),(691,4132521059414396125200),(692,1130610),(693,1058472919582457970),(694,963869287847886934),(695,3187043),(696,3758489632),(697,3186983),(698,9003029041347177382002),(699,8338914727845095194738),(700,1585320401323089952),(701,13892722831),(702,1017933376915914866),(703,3186995),(706,3350835),(707,837770147146154099),(708,8855495628300301713522),(709,1163402),(711,371),(712,1130563),(715,71032952232058840738758770),(716,12618523262569463603279),(717,11806974655902626807840),(718,3547457),(719,3285329),(720,1026919683100868776),(721,1099002568590942322),(722,2028478670243140771177216585777168),(723,15368888435),(724,1058466323049865370),(725,15052993570294320398402),(726,810742502201925747),(727,1130526),(729,486447589735653418),(730,8671005662968670707854),(733,13873608931871713755239),(734,3514703),(735,1540340479806816278),(736,96218407903247),(737,1099002566443196530),(738,1585320401255989280),(739,1017928976990388338),(741,986406527370879090),(742,12415533088),(743,1053963273782313099),(744,986391134678147211),(747,8486515704233438339277),(748,986407080079573106),(749,10551974489564368805902),(750,1026942225773822109),(751,53332421509152),(752,3514715),(753,1044962122311065775),(754,12214280222),(756,1058472919582482546),(758,1085492868750647503),(759,1278090),(761,990912328639283339),(764,68917073721255864999002226),(765,122407096840658888262115334),(766,1040450275608510671),(767,8486484176836486152307),(768,1026944424931295389),(769,990912328974811250),(770,1085496717980950733),(771,102816283836555),(772,3416427),(773,104577987061911124087291978),(774,3481963),(775,119859250946191),(776,436899746691670033),(777,1080993118353596618),(778,396364600662482975),(780,1693410641006223415),(781,12483739705),(782,131951059410974),(784,8560329705972183711912),(785,8412701699742826209419),(786,1504280895925338182),(787,1693417238075727897),(788,3449203),(789,1058466873409724530),(790,136128068501605072126751667825461470355474),(791,1008923976758067232),(793,842273747041992818),(794,1058473471284396146),(795,14942313108601580388418),(796,10201014302),(798,12550791198),(799,4243215057748501389391),(800,311),(802,819754099772031033),(803,1040450275608436886),(804,13892706334),(805,129758144512187),(806,102816619380850),(807,203417369460818),(808,2028466290842674116885172300431366),(809,53332421574688),(810,2028466291749516060052333485178886),(812,1085463728873414798),(813,15369388146),(818,932356186829086859),(822,119856431841313),(825,1040449725382910150),(826,1053968769125081187),(828,53332153073696),(829,131951059927073),(830,136128400686889749762659555718424179056646),(842,1932087675817869326),(849,1058466873409683595),(850,1085481321395085451),(854,47834259308566),(865,3874280172425214181410),(866,508960090381475872),(870,1058459725174530187),(874,8117288054694580723851),(876,1540284404713799750),(879,113813011087499),(880,1035927981598785678),(881,78617229123606),(883,12214943798),(885,131953543487632),(890,14315123807345938333762),(892,14630862938),(894,8412701699742960402574),(899,4206154914420542750726),(906,8412728729038447386839),(908,1044962122311000233),(948,1040432681274704047),(986,1085496717980852429),(987,12322934001327489499206),(988,196819561537571),(994,123157516910649),(995,8523422700980246069390),(999,8634058125577939419334),(1000,3449209),(1001,102816082509963),(1004,1026940026482163865),(1006,1693417239149863000),(1010,1040432681274695830),(1014,129207784136843),(1017,222853085791429195569276534799),(1018,11745214602),(1021,127008023118031),(1022,1080943081916342302),(1024,1040450824827379878),(1027,1058466873409683663),(1031,1040455773166624934),(1032,8412692695292820635790),(1034,1053962173196869770),(1035,1026937277300465809),(1036,8523413693780991590574),(1037,1035945575932575886),(1043,15033565217),(1044,63140682836628136580608174587552268354),(1047,1466506),(1048,1013423728900579470),(1049,170427993702438),(1051,118211527385238),(1054,68917073739273562312286415),(1055,8412692696942356586638),(1060,3514721),(1065,10537361498),(1066,15033516128),(1067,1523850),(1068,1058466323049701515),(1073,1026944424327389391),(1076,3449175),(1078,12507189738243388162054),(1081,1040432131183337622),(1082,3416445),(1083,6863017558368784269427),(1088,12282151050),(1094,3416411),(1099,990912328639307915),(1101,1040432130981970062),(1102,1612350795918393382),(1106,129207784546474),(1109,15369650290),(1112,3481969),(1114,100065222270992),(1116,1080987070167130256),(1118,12617969311018801094687),(1119,3039553),(1122,2028448957264014187361744988487686),(1125,1693416687716180024),(1127,3416435),(1134,12550791339),(1138,1044962122311327951),(1141,1035946125889749142),(1142,1013428127551529110),(1144,1657386792460615728),(1145,3449191),(1146,98967590600734),(1147,8486322025807343861928),(1148,114363102093451),(1149,1040455773099507878),(1152,8412710711340798976150),(1154,8486479672687237652682),(1155,118211594494102),(1156,11437373169657520111647),(1158,1026944424662982860),(1162,121510666354899),(1166,8117526747124300202137),(1167,8633724794875492786192),(1178,8412701696994047139994),(1183,481935743771099215),(1184,53332421525578),(1188,1630365194696540234),(1190,121510666248348),(1191,1026944424662892697),(1194,972895731106365592),(1197,1026944424327389329),(1199,1657386792527913008),(1203,1085494518957400233),(1204,30226724577590381214236706),(1207,8265105214309727010905),(1208,12550619187),(1216,1058470171206344843),(1218,96768768688143),(1219,3514711),(1220,972895730301067417),(1222,8855477611151603654824),(1225,3547447),(1227,8302025743848535433361),(1229,114856586588197843511246864),(1230,1085494518957662409),(1232,11437373169657520209951),(1233,990912328639144093),(1238,8523233530552564129959),(1239,72544072590563283458965672),(1240,6863017556719449718934),(1241,8892398125847945208020),(1243,1013423729169260689),(1245,12349530250),(1246,129207784317098),(1247,96768768655499),(1248,28723388447),(1251,224308023345251),(1253,1080990919329906854),(1254,113811198697502),(1256,8671005660219421343883),(1259,129205167063215),(1263,8412728729038313152669),(1265,124806650757288),(1267,1026919682631073959),(1268,1693417239149862968),(1272,13208332681419566997542),(1277,123159665131609),(1281,1008908581313675296),(1282,114363102445713),(1284,1035926881885814886),(1285,896331460222980056011221336171),(1290,1026919682966642856),(1291,13873032533796472127544),(1293,129207784399023),(1294,102264782725209),(1295,1040450275608486038),(1297,98418103279782),(1298,129207784521866),(1300,914327493124669579),(1305,1966177),(1306,824242854582894678),(1311,9261817889),(1314,62871558931738411075223692)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2440909 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x286a00fca1b0c41 0x2424364404788a6 0x25e0c384d8812b 0x4e0fa801303e5) (w 0x2e642a8107000d 0x2ee13c825308dd 0xf7a05ec4910a39 0x119c16287a70896)) (q (w 0xf5423184690b86 0x4fc2b68a090f1e 0x3063a7813b0282 0x118c3a784670c95) (w 0x148410b869881bb 0x93428283a1077a 0x3743d3844b095a 0x1f4406082490912))) (q (q (w 0x1d3c2e183cf11e6 0x4fc504846308d2 0x156c0b781410276 0x1912060c46508c6) (w 0x37609f813b0282 0x16344c384fd0ae9 0xef42b680a11212 0x4ec23181410742)) (q (w 0x1e3c124813f08d2 0x125c1aa839a81bf 0x23c0ef81cd01be 0xebc4c981f703e6) (w 0x374124846908c6 0xeba06fc0c10e76 0x1cec06f856d0462 0x50409d80c101ba)))) (q (q (q (w 0x169c28e40df827e 0x9342408a0908da 0x118c0a0833d05a2 0x514232813f0276) (w 0x118c2ba88690fa2 0x2843c7824908d2 0x4ec0a0813f0ada 0x30439d80dd079e)) (q (w 0x17541da40eb81be 0xa741c1809904ee 0xe2c16280930f4e 0x22ac0e6833503ba) (w 0xf542d383610cb6 0x2824213848913d2 0x4ec231814108fe 0x1bfc2338465027e))) (q (q (w 0xde40a2842b0ec2 0xf4c44683cf0fa2 0x1ea439d83d91162 0x30406e878f0a5e) (w 0x30636b80eb01be 0x8a419a81cd09bd 0x1adc20180d31346 0x50409d874f0b5a)) (q (w 0x30423485a3027e 0x25c41c540df88c6 0x1adc06988f50142 0x3040f680dd0e9e) (w 0x50409f80df0ada 0x34c25340dd8276 0x14bc30486b70f52 0x28243d3844b07a6))))) (q (q (q (q (w 0x119c23285e3058a 0x118c23485c30182 0x4ec0a080dd0e76 0x3063a783d5027e) (w 0x191432089a10dad 0x168c2b6865b039a 0x1cec09d8141027e 0x34e23184690b86)) (q (w 0x1e6c10583090405 0x28d434c40dd8182 0x25bc1d383b30736 0x174406e83890742) (w 0x18a419a84f5039a 0x1e9c22583cf081a 0xf542f182c51412 0x119c23284630b5a))) (q (q (w 0x4ec06980c10f36 0x30a06ec141027e 0x6040da83230a52 0x147414f808b0ae2) (w 0xe243e885930762 0x1e6c37f83cf071a 0x1e9c06984d10182 0x16b42338463058a)) (q (w 0x4ec0a0864501a6 0x22e1ea813f01ba 0x71c33b810f0ae1 0x30e060879b036a) (w 0x13b4179829f0bbd 0x22c3c784650186 0x191423380c10f36 0x4fc0a0813b03da)))) (q (q (q (w 0x304017879a8117 0x118c045873b0bc6 0x22e3a783d508ca 0x30e10783a70159) (w 0x22e04580c10a61 0x1062060ca3f10a9 0xbcc18e86dd0c3a 0xb4412686db05de)) (q (w 0x1b3c4e883cf10d2 0x934418808f066a 0x16bc1e7886905a2 0x34e04783350d9e) (w 0x34a06ec02f0da5 0x16fa069c0dd0c92 0xf41e782f110d2 0x16bc1ea89cd1136))) (q (q (w 0x23c19a86cf01a6 0x37620286c881a7 0x141406fc2ab0dbd 0xe4c2d7839701ba) (w 0x26043e740dd81a6 0x15c2075c7fb08ae 0xc7c085861d0c72 0xd241a5852f01d6)) (q (w 0x28c1cb80dd048e 0x1b6a06ec0d30b5e 0x3ae17882ad0832 0x1b7407582f30875) (w 0x1ff4075410780ba 0xe5c36e81070c92 0x34c2d780dd0da6 0xec07186a081d7)))))) (q (q (q (q (q (w 0x192408d82f10062 0x28c06e85af072e 0x376069836906da 0xe5c06e83210875) (w 0x199206ec0d30b5e 0x187402e83d51452 0xe5c06e80eb036a 0x1b2206ec0d30b5e)) (q (w 0xf401d83550c66 0x1b7c2d780dd0556 0x34e06983970b5e 0x37602e881705d5) (w 0xdba071c57b05e1 0x26ec0d6820b036a 0x4a4031810b01d7 0x23c02586df024e))) (q (q (w 0xbc406980e30146 0x46c1b6886281c7 0x1aac1f6860b01d2 0x10cc0458335041a) (w 0xbbc01882250e92 0xf401d81b303fe 0x28c1ea87f50556 0x18a074c0e30526)) (q (w 0xdc093812901d6 0x23c08580e90096 0x18e07180a301a6 0x3a6031857b0b15) (w 0x18c02e81fd0a85 0x38c074803d01d2 0x1e74244819881d3 0x6740a2802f0f42)))) (q (q (q (w 0x205c190834b0a86 0x18c02e82ef063e 0x22c071803d055a 0x1fd2031c0e91376) (w 0x34c04783d50dc6 0xd5c1f0836681c7 0x1c18f854f05d2 0x20bc09a85ef10aa)) (q (w 0x3fc0848105025a 0x34e03180d301c6 0x6cc22a81ff0af9 0xab403183571136) (w 0xf540698037007a 0x372031c0d30dbe 0x37c03140dd8116 0x44421c406381a6))) (q (q (w 0x37e18f899681a7 0x23c01583350d59 0x18e0318397049a 0x205c50240a98152) (w 0x22c054834b072e 0x3a6144849681c7 0xa4c2af83f30929 0x1be405c84bb01f6)) (q (w 0x184094812d10aa 0xcd404783d5139a 0x462071c04b01c6 0xbc417782ad0bda) (w 0x2a41a5839701c6 0xfcc3a440e38116 0x4c447b40eb86be 0x56446e8457137a))))) (q (q (q (q (w 0x215a083c3d508fa 0x41e08383d50d9a 0x41a087c6cd07a9 0x2a41cb80e300c6) (w 0x4a409684ba81c7 0xe5c07182a9021e 0x28fc07d40e38152 0x23c02585af10aa)) (q (w 0xf5c2a482f1020f 0xe5c36f80a9072e 0x4a40d9410f8152 0xf5c2a4810707aa) (w 0x41e08782ab024e 0xbc2087c3eb0365 0xcd44a082930c92 0x41c05483970da2))) (q (q (w 0xfac26c41118da6 0x114440c816d00c2 0x1841f586e0822b 0x456093811502ba) (w 0x1aac3e9881902b9 0x174178803b01a6 0x2943e781151172 0x38c2288063024e)) (q (w 0x14141b4836d048e 0x41c0548393072e 0xf54030810e8077 0x2a401d8107072e) (w 0xbc2087c85701c6 0x44404783330096 0xe5c2828247056a 0x38c08380a90726)))) (q (q (q (w 0x203c087818b0182 0x2a403184510076 0x13cc116403b81c6 0xf414588e5021f) (w 0x19cc23582f10436 0xd40878818822b 0x1042087c11500c2 0xe4c0c5810f0066)) (q (w 0x18c05483970076 0x23c23b8332821f 0xbcc075874a822b 0x444083810f022a) (w 0x209a075c0a9072e 0x2a401d834b102e 0x92a087c08b01d6 0x3741518031148a))) (q (q (w 0xd2c087882700ba 0x29405483970076 0x22c03180eb01fe 0xccc02582328077) (w 0x41c1cb808f0172 0x2a401d811101c6 0xf5402f8232814b 0x38c083803b014a)) (q (w 0xcca01dc0a9072e 0x17c4e68007020a 0xbba052c08f0096 0xe5c0528233107a) (w 0xf54045803b0152 0x2e62978118814b 0x1b82052c03b014a 0xc741a584510aca))))))) (q (q (q (q (q (q (w 0x1994177803d10c6 0x2941ea86cd00c2 0x18c05483970076 0xf6c48a403b8116) (w 0xe541dc881080c7 0x22c12540a58116 0x37604587d88153 0x218a071c08b1201)) (q (w 0x22c48640eb8116 0x43e0458810820f 0x140a088c08b129d 0x22c2ee41158116) (w 0x4c6045826e8237 0x1bf209dc08b0f8d 0x22c2d0413f8116 0x53e045883e8283))) (q (q (w 0x17b20acc08b12b5 0x22c166415d8116 0x5b6045893482d7 0x17e20b7c08b09c5) (w 0x22c19441878116 0x4f6045813c8313 0x18020c5c08b13bd 0x22c0d041998116)) (q (w 0x12604580488343 0xaca0d7c08b1429 0x22c4f341cb8116 0x77e04583c083bb) (w 0x3920f5c08b0c45 0x22c0d440e58116 0x6de04581b68353 0x9c20f9c08b09dd)))) (q (q (q (w 0x22c00241fd8116 0x1a60458068800b 0x1c5200cc08b0031 0x7840f4408b8116) (w 0x21e04380e083c3 0xd6c040886d068d 0x15c12a84350d5a 0x2061998297004a)) (q (w 0xaf4059867d0169 0x8f411f864e81c3 0x17f401d8a1e8407 0x6044c282e08437) (w 0x8e41eb84ab0b7a 0x10520c0c23f0476 0x16f417082db00ca 0x19ac11d823907ae))) (q (q (w 0xf540c081b5038e 0x23740a840658eb2 0x5460ec83d501ca 0x25e07280970b21) (w 0xf52072c21b0eb5 0x7640a88141012e 0x1a942c8409780ca 0x16420a0c065045a)) (q (w 0x25c1ea8141031e 0xe841d380e4812f 0x80c03586310a3e 0x14bc3af820f0a1a) (w 0x1963a1809700ca 0x1d0a035c59b0e85 0x25e032876513ae 0x83c10188bf00d5))))) (q (q (q (q (w 0x1d940c884e1091a 0x71c335810500ca 0x18aa032c743012e 0x18142d180a906e6) (w 0x1c5a035c4530a12 0x5f2032c6cb00ca 0x1aaa04bc23d047e 0xd3c2c8829110b2)) (q (w 0x8f411d89410eba 0x17ca072c52f0ebe 0x140441782470a56 0x25043ae834f04fe) (w 0x8f411d80e508aa 0x7e2072c52f0ebe 0x25c072875b074e 0x8f411c852f0ebe))) (q (q (w 0x23c20e406580ca 0x8e436c40e381c6 0x25243b240e5847a 0xf3c47984ac8283) (w 0x1d8c11f823902a3 0x1d720bec0650ece 0x3142c8830301aa 0x60611e823b096e)) (q (w 0x1d941ec860d1291 0x8fc11d8181031f 0xf5c2f080650ece 0x163c27c41818e2e) (w 0x8f411f8181039a 0x11c3a141818e86 0x63c38b817d0302 0x1943b3823f0476)))) (q (q (q (w 0x114c023857680cb 0x5f61578384808f 0x1d9c0bc8453031d 0x8fc11d87170a5e) (w 0x1d9a0c0c0650e5e 0x8fc11c852f02a2 0x3920a8c1810ec6 0x1d7c072c3cf10d2)) (q (w 0x5020c0c75b02a2 0x1d7c3db85b70c12 0x1d9c11c823b02a2 0xabc2b54141847e) (w 0x1d8c0a085910b96 0x1edc2dc88f3095a 0x1d7c11f823b0472 0x5060c0876702a2))) (q (q (w 0x38e1f682f301c5 0x42407188f90b21 0x201c2d480c50d96 0x6041a781510ebe) (w 0x1c5a0c7c1410eb2 0x1b2c1e380e3034e 0x13fc062802d01a2 0x63c2c882ab0b9e)) (q (w 0x6041a781410eb2 0x1b2a016c1510ebe 0x14dc06288f901c6 0xaac44b81eb09fe) (w 0x5443af81fd015e 0x1c5a057c34f005a 0x45c071c66b0cb2 0x1b2c01680c50066)))))) (q (q (q (q (q (w 0x38a019c1510ebe 0x13fc0478037086e 0x1b2c084803302d6 0x172c01681510ebe) (w 0x173a016c0af0eb2 0xd3c01683ed0d46 0x3943ad402d8b22 0xb60a8875f005a)) (q (w 0xf4c446842d0c99 0x194397823d0476 0x5e2016c02d0eba 0xb43a1403388a6) (w 0x99c366812c805b 0x3ea01bc155101e 0x16742a582370b82 0x86c1db810e80cb))) (q (q (w 0x25c01640af84ce 0x61423a8126805b 0x45204bc45302ae 0x7942648131048a) (w 0x5cc22984db06ee 0x4c2071c1850a1e 0xd2c11181dd0992 0x143c0b98453048a)) (q (w 0x39604b80e3030a 0x26cc1ce81ff01d1 0x6a407180e506a2 0x614229848d114a) (w 0x1622071c0970a1e 0x151c4d9849f0486 0xf4217819f03ae 0x143c0b9845301c6)))) (q (q (q (w 0x61204bc097030a 0x45204bc097024e 0x2294054826506a2 0x165a071c09708a6) (w 0x272c24f8127055a 0x39622984cf026e 0x15ac246834b0a5e 0x114c0718245114a)) (q (w 0x126c38c851881d3 0x38c2a384c903ca 0x43e074845309b6 0x127c0ff801f0b8d) (w 0x39409b839b1396 0x15ac246810f099e 0x151c12288a50352 0x7e074845301c6))) (q (q (w 0x114c41781350a9d 0x38e00f842f007a 0x91c072c52f0b11 0x3a600f80e3095e) (w 0x114c09c81d70c41 0x43c4d6819e821f 0x26c2087c4530c6a 0xa1424f80bf0272)) (q (w 0x26ba05fc453021e 0x2fc2a782050272 0xe5c0948475032a 0x2a4263811504d2) (w 0x38c257809708a6 0x39205fc0e9003e 0x7c07184af0486 0x77c0d583d481cb))))) (q (q (q (q (w 0x38c25780e5017e 0x145200fc0e9003e 0x7c2ba89cb0272 0x2a405f87b504ce) (w 0x114c04b80e901ca 0x15406480f8803f 0x6ec0828570812f 0x38e2018446817f)) (q (w 0x13fa072c3490151 0x185401540e98552 0x191a087c24d04ce 0xe6a08bc0a90352) (w 0x45e0d481170696 0x2294094819307a9 0x97208bc453022e 0xe9401280c70022))) (q (q (w 0x70c19982970d5a 0x146a008c02d067a 0x4c6247846f04e6 0xc0c01281631189) (w 0xe8c32884a3041a 0x4d6016833d0752 0x47c09289f10e09 0x25c04c825a823f)) (q (w 0xf74160854905f2 0x3da092c02d07ae 0x66a09bc1f50ac2 0x506242815505ce) (w 0x124038806900dd 0x179c2e24049863e 0x18da034c4590aba 0xb429e4151805a)))) (q (q (q (w 0x5ce016853e82af 0x1bd20c0c02d0481 0xb42d54185805a 0x6460168532831f) (w 0x1b0a0cac02d0bf5 0xb426641a7805a 0x26601680988357 0x20a2066c02d0199)) (q (w 0xb438341c3805a 0x77601687f283b3 0x1d20efc02d06c5 0xb42d24075805a) (w 0x7ae01682f683cb 0x6fa02cc02d00b1 0xb40de41bf805a 0x5960168164837b))) (q (q (w 0x13a2001c02d0005 0xb418241f9805a 0x80e016896883fb 0x382040c02d0101) (w 0xd740fb402d805a 0x81646e83d481c3 0x232106c31507a9 0x18409f421f8332)) (q (w 0x1aac06882ab027f 0x4fc1ea422187aa 0x356155822101aa 0x4fe06a812d144a) (w 0x10c42b882f90645 0xf9a110c1090cf2 0x6440c24225869e 0x8a60fa88cb039e)))))))) (q (q (q (q (q (q (q (w 0x8b62b882150a71 0x11d422483810365 0x2da05cc0b90326 0x2de3ee81c10a16) (w 0x9ec00483f103bd 0x2d405981e303b6 0x942c685571092 0x40c0bd81f5026e)) (q (w 0x32401641378126 0x176c0f181db0012 0x152442480b501ee 0x2604981030aae) (w 0x3241f884f1082d 0x15fc0c8818103a6 0xd9404285510aa6 0x2cc13e800b00ee))) (q (q (w 0x762005c103016a 0x3c1f882790452 0x176c0f181db0192 0x15642ae85f101ee) (w 0x14840fb800b0aaa 0x2431d858d0c4e 0xecc0818093026e 0x2e154813e8013)) (q (w 0x67a016c4530b8d 0x1a541eb407793c6 0xcdc3f2408584aa 0x2d6191851c8167) (w 0x25c19980570005 0x612001c3d70a92 0x25c04c8125075a 0xf5207bc3d70a92)))) (q (q (q (w 0x29410d410380b6 0xa9c0b640a58276 0x4b4417854e824b 0x4ee16c8302826f) (w 0x6ba09fc04501cd 0x5b60d881b302ea 0xc9419781190395 0x1c00b83bd088e)) (q (w 0x3fc2d781050202 0xc407341758806 0x100c07f80d107d2 0x42a018c0ab02ea) (w 0xc435541758daa 0x5ee1d0821a8063 0x1b403781770041 0x1be1b680d88043))) (q (q (w 0x87401880ff12aa 0x87407f806e82ef 0x6740c6406f8062 0x3fc073803900de) (w 0x5dc081821d0082 0x564195821d0812 0x362037c325020e 0xc407f84090112)) (q (w 0x215c046806f02b2 0x16bc082800680df 0x1bc08286688207 0x362037c0ab0d92) (w 0x22407f83170332 0xc7c085819701d6 0x1be01880ab00de 0x23b4130803b0731))))) (q (q (q (q (w 0x36622381990077 0x42c4138197077a 0xec10f417781fe 0x2ac03780ff088e) (w 0x2a401f80c08303 0x1bc0bb83bf0772 0x36a0c0c181077a 0xfe2058045007e)) (q (w 0x87401f810701b1 0x3fc0bb8181021a 0xe2201fc06f0062 0x2c450b40db842e) (w 0x14341c6863101b6 0x183c09f40b18a5e 0x41c010c0450042 0x2c400e84470776))) (q (q (w 0x3fc03780170062 0xfc086810b043a 0x7240f381a4808b 0x2c622381c50c26) (w 0x56c020819b0121 0x6600c806d00e2 0x641ea805b10ad 0x247c17040198162)) (q (w 0x14c4cd40718636 0x11d41ea407180e2 0x19ec364810300e2 0x28c00c866d06f6) (w 0xa1c2de88750bfe 0x14141eb83d3049a 0x6840798243129a 0xef4223852f07da)))) (q (q (q (w 0xfc037803101fe 0x660558457008a 0x7405583bd088d 0x3fc01f80450032) (w 0x23200cc06f0062 0x3fc223801d036e 0x6410d806f0062 0x2aa01fc0ab0033)) (q (w 0x8201fc03f077a 0x6408383bb0316 0xfc086821d0216 0x6607f803100de) (w 0x641e380cf0456 0x8606080190a5a 0x562018c3130031 0xfe06984470112))) (q (q (w 0x6c03680350455 0x10401f843f0332 0xc400c80ff019e 0x42a00dc021077a) (w 0x111c18f80eb123a 0xec04680ff0332 0x5d410e40358042 0x3fc01a83bd087a)) (q (w 0x65a01ac0310042 0xd406788f9063e 0xd601880210032 0xee45a81050bc9) (w 0xec1c581cd0c0d 0x2624047803b80e6 0xc400c8281106e 0xfe010810b077a)))))) (q (q (q (q (q (w 0xfc05482cf01cd 0xd407f843f0662 0xc400c80cf0a5e 0x28c01d403f8042) (w 0x740db85ff011e 0xef401f80e3088e 0x8401a80ff0216 0x760188019019e)) (q (w 0x5c080863d07a9 0x8400c801d0036 0x53c1cf4017811a 0xb540a54019873a) (w 0x3140ea401b852e 0x5cc4e380ba803b 0x16c0964021852a 0xd60a9898c8063))) (q (q (w 0x1d2401dc9fb0ca5 0x284008874a807f 0xf4c46781230e5a 0x1f92022c02b067a) (w 0x28414b406d82da 0x1c6050872c80df 0x113c05b81510be9 0x1b2044c5630892)) (q (w 0x12c036c1550166 0x152414b80f9011e 0x28c2c3409187ae 0x55401f83f31406) (w 0x3da01fc7490e96 0x12e43a6872d0916 0x2d2058c3d71092 0x186c28685710916)))) (q (q (q (w 0xf5c424874b0dd2 0x1344235838d0c62 0xe8408e403f807e 0xf54055803e8167) (w 0x45c09581e8807f 0x1214196826908a6 0x2de229815503e6 0x215a058c0b10e95)) (q (w 0x2ee01f845308ea 0x15e420d815f127d 0xfcc2e2874d0ea6 0x3063a580c70972) (w 0x30414b80910161 0x182401f80bb0242 0xf541eb884907a6 0xfe29787490156))) (q (q (w 0x5544df81290359 0x2441ea40bb838e 0x36e01f874481a7 0x1d2c329803713f5) (w 0xde29780db07aa 0x554407803b0e95 0x39e0bd802a8077 0x114406d803b07a9)) (q (w 0xe2201bc52f006e 0x86c1d0803b8c36 0x3ac297804481d7 0xfc23580370e8a) (w 0x13402781d8806f 0xfe19982970716 0x1da026c127101d 0x114c15682230bd2))))) (q (q (q (q (w 0x1ed40d4821b0ad2 0x226a027c45312ce 0xf5442b806107d6 0xdc06d804f04ce) (w 0x6d45118872809f 0x16740328237011e 0x27ec2e2406182aa 0x17c429780658e96)) (q (w 0xf540f9820b00c2 0x13b2027c037009e 0x121c0ae816f058e 0x14841dc80dd036a) (w 0x16743e8868b046e 0x17142f885eb0012 0xa3c374874d0742 0x86c133872d0c36))) (q (q (w 0x14ea004c04f01b6 0x8dc4d0861902d2 0x31c2ce89930fa2 0x19403485f10bd6) (w 0x1d34015874b13f6 0x1cb430d852f0dd2 0x1d24004804f006e 0x2429780aa8013)) (q (w 0xde1e585688013 0x177a027c1550b0d 0x1d2c3aa806985fa 0x1de3a480090e8a) (w 0xf5427a84490069 0x34c06381ed0006 0xd423988728007 0x1434001808f07aa)))) (q (q (q (w 0x1ba43a283d3119e 0xf3414b40038012 0x54404c825f02ce 0x16c424984d509a6) (w 0xfbc28e812f0a72 0x25c01d850d0a82 0x15242de81b90c62 0x1d541eb8415071a)) (q (w 0x1ba43a2872d0c36 0x11ac00480030e9a 0xc2c19340038e92 0x287403a40db8376) (w 0xac052868b08f2 0x11ac19980110096 0x155c374874d05a6 0xebc2ce83d70a92))) (q (q (w 0xf5402f806c8023 0x19a40648011011e 0x46069838d01b6 0x1d61d0821b13f5) (w 0x463aa80110e95 0x5543b486eb10ed 0x19a405f83d50416 0x12c444d40a58eaa)) (q (w 0x26dc01a805f08a2 0x1d2400880a507aa 0x1d52008c0030012 0x2b43a540a58012) (w 0x86c1d080db8c36 0xc169846b008a 0x36a022c0a50022 0x39c05640db80ea))))))) (q (q (q (q (q (q (w 0x1e2c39a80c3041e 0xc00480450f2a 0x5c42e940458022 0xac19e80a105a2) (w 0x17c17780af049a 0xf5405f8669063e 0x114052872d0c36 0xe3a480030022)) (q (w 0x5440ab8257083d 0x944209844d0bea 0x143412783df07de 0xf5c2a589870bc2) (w 0x1d343748745075e 0x1d2400b802b067a 0x46001846b014a 0x122022c0ab0005))) (q (q (w 0x30e334868b0af6 0x40408280ff0086 0x11400882d30006 0x46034874a8007) (w 0x17dc2b782590459 0x1d4c14c89490286 0x7c23581210e9a 0x2941e986090e8a)) (q (w 0x10e3a4800300ee 0x10c3a580750ca5 0x23c17982c2808b 0x1f940c184bf11e2) (w 0x3241058215045e 0x1d4c3a6809100c2 0xf541d7838d0c2e 0x10c0228755003e)))) (q (q (q (w 0x1163a480090006 0x2682030c0db0ea9 0x2bc03e802b0a76 0x19a44db805f0526) (w 0x2fc1ea89930372 0x1d5406d83af082a 0x1d34374872d0c36 0x11402180030012)) (q (w 0x5e41ea40438e92 0x12fc30484a50892 0x7c3a983d30532 0x243a280ab0eaa) (w 0x29a022c0430006 0x1401c8041010e 0x6c40cd889b00da 0xc40bc400582aa))) (q (q (w 0xc61ea8005800a 0x114171866d003e 0x23400b80ff0012 0xff201cc0430006) (w 0xebc4c98909028a 0x1cc001801f0f8a 0xe02180170056 0x5144a4844911f5)) (q (w 0x1d543a989090532 0xac03987450c36 0xf4c30483af1326 0xe40018009002e) (w 0xe3a480430212 0x19a4345805f0091 0x404082808d01fe 0xf5402180030156))))) (q (q (q (q (w 0x184409984288007 0x1d2c33480d300a6 0x261eb85bd0e8a 0xccc025836b1135) (w 0x7e1ea804f011e 0xe617a83fb0425 0xf742a585bd0165 0x2d2020c3af07ae)) (q (w 0xe3401d86310762 0x1054286861b0dd2 0x1344235872d0e96 0x116298801f0087) (w 0xf5201ac03507a9 0x186c110404f816e 0x1ac01589fb009e 0x114001846b09a2))) (q (q (w 0xf72027c74b0dd2 0xf54019804713f6 0x1d2c027875505fa 0xa32019c0450006) (w 0x7fc41786350fda 0x116229811704fe 0xa019c0330e89 0x14bc019c0330016)) (q (w 0xd0c1ac8158808f 0x17dc2e48447089a 0x1aac12c866903de 0x2fc28683a10c52) (w 0xc6401d83cf0ae2 0x1d143aa872d0c36 0xcc1e2874d0dd2 0x128400f80470006)))) (q (q (q (w 0x462027c37908d6 0x73c0ee405383e2 0xa5c199838b00d3 0x1d14396861b0142) (w 0x13c01583c50dd2 0x45200fc003003e 0x114c1ff861300c6 0x13c0be8118809f)) (q (w 0xc0198045008e 0xb2022c01f08a6 0xe840bf402d869a 0x1aac0f7844702e2) (w 0x186c028866902b2 0x13c3a287550e5a 0xb42978115066a 0x114c2bb802b00e2))) (q (q (w 0xcc001801f008a 0x2e05580030016 0x234297840300a5 0x1d52005c00b0006) (w 0x7e3a2874b0d8a 0xb622884990ab5 0x267401689fb0075 0x1d4a016c00b08a2)) (q (w 0xe343218755004e 0xc355811b005a 0x1532013c3ed0016 0x392016c245133a) (w 0xce06883e7024a 0x66a022c3970b0d 0xf9a01ec89b007a 0x121418480c5008a)))))) (q (q (q (q (q (w 0xf2023c4510122 0x1db41f282930c4a 0x11c062824d008a 0xf54048848502aa) (w 0x16f4001802708a2 0x1212022c00b07ae 0x114402283d504d2 0x90c01640458016)) (q (w 0x2c2288003008a 0xbfc0204027804e 0x9e0138042805b 0x9c00584510069) (w 0x10540dc82028083 0x1d54396801f0916 0x1d3437487450e96 0x9c020838d0bce))) (q (q (w 0xeb40de401f8156 0x9e01c848b031e 0xf92020c0d50099 0x50412680c5093a) (w 0x261c06a84850122 0x15e41f683d507ae 0xac1c685e7074e 0x2c228801f0082)) (q (w 0xc06a88550006 0x132c2184041803e 0x1cb430d83dd082a 0x11ac374874b00ea) (w 0x10e00f84d10082 0x7c021804100c1 0x2ec1ea401f8156 0x10e06a812c8083)))) (q (q (q (w 0x2600180410011 0x55444d85cb0335 0xd3c16b804b07aa 0x1d5417e862f0e8a) (w 0x2c3a2874b0012 0xc2004c003003e 0x5c1e388270082 0x26005800901fe)) (q (w 0x5842c280e11065 0x21242a28567004e 0x10544e083cf005a 0x1d14374874d09a2) (w 0x27ec110402d8e5a 0x1d1430d802d0056 0x7c004846b0dd2 0x80a016c74b09a2))) (q (q (w 0xd4c05681610762 0x186c3aa807b082a 0x1ba43a287530e5a 0xb4004801f0e9a) (w 0x26055874b0016 0x4da00ec01d052d 0x3540f9804303c2 0x7c004800307aa)) (q (w 0x4b42bb402d8a62 0x354373403181aa 0x1060018009005a 0x10405083a70039) (w 0xb400480310056 0x763a58003003e 0x35400e810910a9 0x14bc004c0030012))))) (q (q (q (q (w 0x2c2288035003b 0x1004045813c803f 0x23c199402d87fe 0xf4279804b10e6) (w 0x5e406283e907ce 0xc641ea81550122 0x7c004800b0a5e 0x14334401f8006)) (q (w 0xf54046801701fe 0x2400f852f020a 0x1a43a240058016 0xe2c19982970dd2) (w 0xcc0ac8006803f 0x111c1cd82650692 0xac08983bd073a 0x2fc04780a10682))) (q (q (w 0x100c00a820f003e 0xf1400e87550d56 0x1e00280090006 0x4c0a6800103a5) (w 0x6e429c85730afe 0x1cb430d841500f6 0x1c235874d0dd2 0x743aa83cf0a8a)) (q (w 0x6243014001800a 0x4e002872c800f 0xac30d8171075d 0x4c22880010aca) (w 0x560058005003a 0x1e10d802d000d 0x3c012807f00b1 0xccc14b803f0716)))) (q (q (q (w 0x1d34374875500f6 0xac10780a105a6 0x542978013000e 0x600080090006) (w 0x151404a814511f5 0x83c228802b079e 0x37a003c01700e6 0x19a4345803b0742)) (q (w 0x4040468403000e 0x240008005020a 0x492003c0030016 0x4441e1885710a6) (w 0x19a4345815901c6 0x41406b80ff078a 0x1c04684030202 0x2c00180090002))) (q (q (w 0x111c18f81028017 0x2407f808d0806 0xc00580d50002 0x137409c83708007) (w 0x22f42418335093e 0x24240a28801021e 0xe2c4c38545039a 0xe8405083d7079e)) (q (w 0x14bc107800b0006 0x5c0158073000e 0x600480050002 0x51421185cd040d) (w 0x23cc00c824d113a 0x135a001c04b079e 0x1f402c400583d6 0x8cc17880230526))))))))) (q (q (q (q (q (q (q (w 0x1502003c04b05a6 0x9c017861b017a 0x1ba43a887450a1a 0xe3431885e70e9a) (w 0x70a004c74b0002 0x177c32983ad0762 0x2e1c6864307e6 0x14740b384910405)) (q (w 0xec30d84bd0762 0x1d24154802f0966 0x1ba43a8850d0016 0x18c425084570e9a) (w 0x13443a58001071a 0x35442b40098012 0xec40b2851c8027 0x185c3188643075a))) (q (q (w 0x1224286838d081e 0x1d3437487550ea2 0x1d2c0048a32802b 0x13040fe830e8013) (w 0x6ac013816706be 0x16042c185850b3e 0x69c15c835e803b 0xec28e8203075a)) (q (w 0x7440f6820f09ca 0x4c427a8083003a 0x18c447986290c12 0xf3c1e984d11092) (w 0x14341eb840d071a 0x1d4c3a88675002a 0x24000874d0dd2 0x802004c52f0e96)))) (q (q (q (w 0xcd444e8535028a 0x28c4c4839b049a 0x130c09781510056 0x82c30d8479042a) (w 0x23cc314851d071e 0xf3c24483a10c62 0x1d443aa840f071a 0x24286874d0dd2)) (q (w 0x51c41940098002 0x21407a8080802b 0x11ec184816c803b 0x7c0eb8208803f) (w 0x8c40a401f8612 0x1c02c881b04da 0x4ea003c04b05a6 0x12c47580b9066a))) (q (q (w 0xf3c47983d70bc2 0xd140b985c88047 0x113c2118470804b 0x6540c885f5045a) (w 0x23cc06380c900ae 0x8640d94027879e 0x22040c9847500b6 0x19a401380fb011e)) (q (w 0x1d5424483d50a4e 0x23cc017874b0a5e 0xf5c1e786170a92 0x1ba43a88749071a) (w 0x19a2013c4a10e9a 0x2fc0da83d5061a 0x28c23c88570ae2 0x68c08c402d8006))))) (q (q (q (q (w 0xbc3a5852f07aa 0x1d2a013c0270e8a 0x3e40258023003e 0xa5c2a4808f07aa) (w 0xb4c3a8874907ae 0x7e0008009004e 0x1d2c07c802d06e9 0x1d141eb802f0a92)) (q (w 0x400f80270ea2 0x145c0fc401f8012 0x177c00580390422 0x1d2c05880110ca6) (w 0x83c1e785450bce 0x1cb43a486e90e9a 0x1494002400b871a 0x285c24482590a22))) (q (q (w 0x1284005852f0eaa 0x83c20a86310c2e 0x1cb43a886e90e9a 0xdc3aa4005871a) (w 0xeb40fe81bf0cd2 0x1d343a586530bbe 0x652005c7490dd2 0x6e403d812f0292)) (q (w 0x1d14005852f0eaa 0x1ba43a88749000a 0x1cb420a820f0e9a 0x400f80048017) (w 0x61c2ef874a800b 0x2a415082ed05e6 0x1cb4049868b057e 0x23c00c82610e92)))) (q (q (q (w 0x3e402580050e8a 0xf5c2a4800b052e 0x160048001003e 0x1d5422184890111) (w 0x1d2403282550a5e 0x185c2f3874d0ea2 0xf5c4c3838d0c62 0x128401583cf11e6)) (q (w 0x2e00080050012 0x4602589d10231 0x64409781b90459 0x4407d809f032a) (w 0x1d341eb85490056 0x1d5406380c90dd2 0x179c3a480650a5e 0x140058745071a))) (q (q (w 0x2e41ea400b8002 0x12c1e788f304aa 0x661eb854901f2 0x643a2852f0021) (w 0x179c3a8874900ca 0xf5c2a480f9071a 0x4002800b0056 0x3240a481d8800b)) (q (w 0x186c22c89091342 0x43a887490e5a 0x6e40c1400b8012 0x1d5425f895f0b66) (w 0x1d443a680c10a5e 0xe3430b85e70ea6 0x19a2008c7490192 0x6ec1ea82f31416)))))) (q (q (q (q (q (w 0x12244af84d7036a 0x1d2c2978755097e 0x1d440088745005e 0x461c686170ea6) (w 0x1f418183f50049 0x178402a82990842 0xf5c2a480f9001a 0xc3aa400d852e)) (q (w 0x1d14017874b0a5e 0xa5c07c808f001a 0xf4c2a486090022 0x1d443a4875307ae) (w 0x2400280010dd2 0x7ac1ba400386f2 0x21402b801182e6 0x1d3416482990576))) (q (q (w 0x7e06380c90dd2 0x19a42548293136d 0xf540dc81bb0306 0x14bc3aa84bf12be) (w 0x185c064801f0e8a 0x7e1c687490e9a 0xb2404b82bb0021 0x1a008c6e90e9a)) (q (w 0x1d5425f895f0376 0x27c00887450a5e 0x7c14b80f90136 0x1d443a4875300ca) (w 0x185c2f3802b0dd2 0x18241eb8549071a 0x14000800307a6 0x84429d81f48007)))) (q (q (q (w 0x76400a8538800f 0x31c003809d0132 0xe8400d40078192 0x362008c3f30ca6) (w 0x1d2c1de8113030e 0x24c3a2868b0022 0x1c14b800d011e 0x1d24396861b0d56)) (q (w 0x15143a686e90ea2 0x140008753079e 0x1600483790006 0x1514002800b0055) (w 0xc1eb83cf0a92 0xbc18c874a8007 0x27c0664005844a 0x74040802900f2))) (q (q (w 0x4c3a24007878a 0x314002802b000e 0x1d4437480090006 0x4c13540058002) (w 0x1e1a78907073e 0x1d2c00c85b50e89 0xac0258751005e 0x152407c808f000e)) (q (w 0x1d12003c29707ae 0xbcc0f586691416 0x14440da825900ce 0x12241c7895f07f2) (w 0x1d2c2978755097e 0x1c3a983d5005e 0x1524304800501f2 0xe341eb83d30c2e))))) (q (q (q (q (w 0x1ba43a680030012 0x772002c0010ea2 0x1ba41c5833300fe 0x3a43a2808f0e5a) (w 0x42bb816b08aa 0x186c0048003078a 0x14ea003c0c5000a 0xe2c2a2807f0422)) (q (w 0x1c01580a1079e 0x1d44374874d0012 0x1430d872d0002 0x1aaa005c297000f) (w 0x3741528603080e 0x23c04985d90d16 0x42bb84550016 0x1439680030012))) (q (q (w 0xc037802a8007 0xe002872d000e 0x944141809f0269 0x16f42a4863f04aa) (w 0x161eb85e1130e 0x1e00181090e95 0x592004c0010ea1 0x103c4f483a90746)) (q (w 0x1429787950a1a 0x185c015811f0012 0x23cc1c686430c62 0x5c1e7862908b6) (w 0x1d140008003000e 0x41407f80c2800b 0xc00386ab0202 0x241406f4005800a)))) (q (q (q (w 0x2e334868b063e 0x15421a83a90ca9 0xc0c04280f100ae 0x18b2006c0170056) (w 0xf240e086ad0752 0x9441fb83f5001a 0xf5c2f08549130e 0x4600b802b04aa)) (q (w 0x108414c81630019 0x3600b802b04aa 0x934256805f0195 0x2272009c2e905da) (w 0xdf407e8655001e 0x257a007c37f0752 0x1f742138523046a 0x2141e882d0802b))) (q (q (w 0x30c3a2401984aa 0x3fc07680ef0032 0x23408081050056 0xf5c4c38009000e) (w 0x109200cc003002e 0xa6c078809f0042 0x16f408f800d086a 0xf3c47983d70bc2)) (q (w 0x3600b802b067e 0x3200dc375000d 0xac2b1829b001e 0x15241c68617002e) (w 0xf3c47984890f72 0xf5c2f081fb0296 0x1400480190e8a 0x3600d80010006))))))) (q (q (q (q (w 0x6400680110e89 0x2400d84890f72 0x3600183cf11e6 0x3e230845f0b75) (w 0x18c430b801b001a 0x1152006c009071a 0x102402e85010026 0x1a2c005831f0092)) (q (w 0x7ec19a82930cd2 0x23cc1eb85e10296 0x148c17d400b879e 0x541d481e509ae) (w 0x3fc00583f707ea 0x42408081050056 0x5c1c686310c2e 0x1d54007848905a6))) (q (q (w 0x23400c852f001a 0x185c0048007000a 0x4001838d0c62 0x141c1f140058e92) (w 0xb441d0833501c6 0x1662005c4030596 0xa4c07183e30742 0x3c4212808505e6)) (q (w 0xac07f82550016 0xf5c4c385bd002e 0x23400487450806 0x260028003000e) (w 0xc7c07181110d15 0x23400485d70cd2 0x400b80ff000e 0x140018101020a)))) (q (w 0xe10280018d92 0x2002c0cf0001 0x8340004007844e 0xe00180068003) (w 0x441780050119 0x6 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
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
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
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
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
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
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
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
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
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
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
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
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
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
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  intro h23 h30 h31 h32 h55 h59 h60 h61 h62 h67 h73 h79 h95 h96 h97 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u94 := (R u30 Z1500 30)
  have u29 := (R u62 (R u32 (R u30 Z1504 30) 32) 62)
  have u26 := (R u62 (R u32 (R u30 Z1513 30) 32) 62)
  have u22 := (R u62 (R u32 (R u30 Z1515 30) 32) 62)
  have u14 := (R u62 (R u32 (R u30 Z1516 30) 32) 62)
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
  have good : Claims4 f s2440909 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z1388 u95 95),Z2357,Z3791⟩,⟨(R u1 Z424 1),(R u98 Z1826 98),(R Z2644 u123 123),(R Z3919 u79 79)⟩,⟨(R u32 Z783 32),Z2021,(R (R Z2959 u123 123) u125 125),Z4003⟩,⟨Z1023,Z2177,Z3559,Z4117⟩⟩,⟨⟨(R (R Z191 u66 66) u67 67),(R (R Z1446 u96 96) u124 124),(R u63 Z2396 63),Z3831⟩,⟨Z531,Z1881,Z2700,(R (R Z3940 u14 14) u79 79)⟩,⟨(R u18 (R u1 Z836 1) 18),Z2047,(R (R u60 (R Z3096 u59 59) 60) u64 64),(R Z4026 u23 23)⟩,⟨(R u82 Z1114 82),Z2223,Z3632,Z4137⟩⟩,⟨⟨Z275,(R u34 (R Z1729 u2 2) 34),(R u128 Z2478 128),Z3868⟩,⟨Z616,(R u34 Z1922 34),(R u62 Z2761 62),(R Z3961 u79 79)⟩,⟨(R u82 Z914 82),Z2083,Z3328,Z4046⟩,⟨Z1212,Z2262,Z3691,Z1212⟩⟩,⟨⟨Z342,Z1777,(R u34 (R u18 Z2561 18) 34),(R Z3897 u79 79)⟩,⟨(R Z718 u94 94),(R Z1984 u55 55),(R u128 Z2900 128),(R Z3981 u23 23)⟩,⟨(R u18 Z971 18),(R u34 Z2131 34),Z3463,Z4088⟩,⟨(R u82 Z1316 82),Z2320,Z3739,(R u82 Z1316 82)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z1393 u95 95) u123 123),Z2368,Z3803⟩,⟨Z498,(R u98 Z1836 98),(R u60 Z2652 60),Z3923⟩,⟨(R u32 Z787 32),Z2029,(R (R Z2964 u123 123) u125 125),Z4007⟩,⟨Z1053,(R Z2191 u59 59),Z3574,Z4121⟩⟩,⟨⟨(R u1 Z212 1),(R (R (R Z1496 u94 94) u95 95) u125 125),(R u63 Z2402 63),Z3837⟩,⟨(R (R (R Z564 u67 67) u73 73) u79 79),Z1892,(R (R Z2724 u55 55) u61 61),(R Z3944 u14 14)⟩,⟨(R u82 (R u65 Z862 65) 82),Z2054,(R u62 (R u30 Z3197 30) 62),(R Z4030 u23 23)⟩,⟨Z1161,(R u60 Z2231 60),Z3639,Z4146⟩⟩,⟨⟨(R Z298 u66 66),(R u98 Z1742 98),Z2488,Z3876⟩,⟨Z633,(R u98 Z1938 98),Z2783,(R (R Z3965 u29 29) u79 79)⟩,⟨Z937,Z2091,Z3337,(R Z4055 u29 29)⟩,⟨(R Z1230 u96 96),Z2281,Z3706,(R Z1230 u96 96)⟩⟩,⟨⟨Z392,(R (R Z1794 u67 67) u97 97),(R u98 (R u82 Z2587 82) 98),(R Z3902 u29 29)⟩,⟨(R Z722 u94 94),(R (R Z2005 u111 111) u119 119),Z2904,(R Z3985 u29 29)⟩,⟨(R u18 Z983 18),(R u98 Z2148 98),Z3489,Z4103⟩,⟨(R u82 Z1329 82),(R (R Z2326 u111 111) u125 125),Z3759,(R u82 Z1329 82)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u60 Z1403 60),(R Z2379 u126 126),Z3809⟩,⟨Z513,Z1850,(R u60 Z2656 60),Z3929⟩,⟨Z814,Z2039,(R u62 (R u60 Z2977 60) 62),Z4012⟩,⟨Z1064,Z2198,Z3613,Z4127⟩⟩,⟨⟨(R u65 Z227 65),(R u32 (R u30 Z1618 30) 32),Z2453,Z3858⟩,⟨Z584,(R Z1900 u97 97),Z2745,(R Z3950 u14 14)⟩,⟨(R u82 Z901 82),Z2060,(R u128 (R (R (R Z3316 u96 96) u124 124) u126 126) 128),Z4038⟩,⟨(R (R Z1180 u95 95) u119 119),(R u60 Z2240 60),Z3651,Z4162⟩⟩,⟨⟨Z307,Z1752,Z2513,Z3881⟩,⟨Z653,(R u98 Z1948 98),Z2859,(R Z3971 u79 79)⟩,⟨Z950,(R (R Z2112 u73 73) u97 97),Z3412,(R Z4059 u29 29)⟩,⟨(R (R Z1256 u26 26) u29 29),Z2294,Z3722,(R (R Z1256 u26 26) u29 29)⟩⟩,⟨⟨Z404,(R u34 Z1800 34),(R (R Z2616 u55 55) u59 59),Z3908⟩,⟨Z729,(R (R Z2010 u111 111) u119 119),Z2922,Z3994⟩,⟨(R u82 Z999 82),(R u98 Z2157 98),Z3496,Z4107⟩,⟨Z1349,Z2331,Z3764,Z1349⟩⟩⟩,⟨⟨⟨Z184,(R u60 Z1414 60),(R u63 Z2388 63),Z3827⟩,⟨Z524,Z1866,Z2679,Z3933⟩,⟨(R (R Z827 u79 79) u96 96),Z2043,(R u60 Z3091 60),(R Z4022 u23 23)⟩,⟨Z1072,(R (R Z2217 u111 111) u123 123),Z3617,Z4133⟩⟩,⟨⟨(R u65 Z237 65),(R u34 (R u1 Z1663 1) 34),(R Z2460 u64 64),Z3862⟩,⟨Z606,(R u34 Z1906 34),(R (R Z2750 u119 119) u125 125),(R Z3955 u14 14)⟩,⟨(R u82 Z907 82),Z2067,Z3323,Z4042⟩,⟨(R u32 Z1200 32),Z2253,Z3683,(R u32 Z1200 32)⟩⟩,⟨⟨(R Z323 u23 23),Z1765,(R Z2539 u97 97),Z3885⟩,⟨(R (R Z667 u73 73) u79 79),Z1971,(R (R Z2881 u55 55) u64 64),(R Z3975 u79 79)⟩,⟨(R Z966 u67 67),Z2117,Z3439,Z4079⟩,⟨Z1268,(R Z2302 u61 61),Z3733,Z1268⟩⟩,⟨⟨(R u1 Z417 1),(R u34 Z1811 34),Z2630,Z3913⟩,⟨(R Z748 u31 31),Z2016,(R (R Z2938 u59 59) u61 61),Z3998⟩,⟨(R u82 Z1009 82),Z2170,Z3517,Z4111⟩,⟨(R (R Z1367 u31 31) u59 59),(R u62 Z2341 62),Z3784,(R (R Z1367 u31 31) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z1389 u95 95) u123 123),Z2359,Z3792⟩,⟨(R u1 Z426 1),(R u98 Z1827 98),(R (R Z2645 u119 119) u123 123),Z3920⟩,⟨Z784,Z2025,(R (R Z2960 u123 123) u125 125),Z4004⟩,⟨(R (R (R Z1044 u22 22) u23 23) u29 29),Z2179,Z3560,Z4118⟩⟩,⟨⟨Z194,Z1490,(R u63 Z2398 63),Z3832⟩,⟨Z548,Z1882,Z2706,(R Z3941 u14 14)⟩,⟨(R u18 (R u1 Z838 1) 18),Z2051,(R u62 Z3194 62),(R Z4027 u23 23)⟩,⟨(R u82 Z1115 82),(R u60 Z2226 60),Z3633,Z4138⟩⟩,⟨⟨Z277,(R u98 Z1735 98),(R u128 Z2480 128),Z3873⟩,⟨Z617,(R u98 Z1932 98),(R u62 Z2767 62),(R Z3962 u79 79)⟩,⟨(R u82 (R Z916 u66 66) 82),Z2086,Z3331,(R Z4051 u29 29)⟩,⟨Z1214,Z2267,Z3692,Z1214⟩⟩,⟨⟨(R (R Z347 u67 67) u79 79),Z1778,(R u98 (R u82 Z2577 82) 98),Z3899⟩,⟨Z719,Z1985,Z2901,(R Z3982 u23 23)⟩,⟨(R u18 Z973 18),(R u34 Z2135 34),Z3465,Z4091⟩,⟨(R u82 Z1322 82),(R (R Z2323 u111 111) u125 125),Z3745,(R u82 Z1322 82)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1394,Z2370,Z3805⟩,⟨(R (R Z509 u66 66) u73 73),(R u98 Z1837 98),Z2653,(R Z3924 u29 29)⟩,⟨(R u32 Z794 32),Z2031,Z2965,Z4008⟩,⟨Z1058,(R Z2193 u59 59),Z3575,Z4124⟩⟩,⟨⟨(R u1 Z213 1),(R (R (R Z1497 u94 94) u95 95) u125 125),Z2435,Z3839⟩,⟨Z565,Z1893,(R (R Z2726 u55 55) u61 61),(R (R Z3945 u14 14) u29 29)⟩,⟨(R u82 (R u65 Z864 65) 82),Z2055,(R (R u62 (R Z3198 u61 61) 62) u64 64),(R Z4031 u23 23)⟩,⟨Z1167,(R u60 Z2233 60),Z3641,Z4147⟩⟩,⟨⟨Z300,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2499,Z3877⟩,⟨(R (R Z639 u14 14) u29 29),(R u98 Z1942 98),Z2789,(R Z3967 u79 79)⟩,⟨(R Z938 u23 23),Z2093,Z3339,(R Z4056 u29 29)⟩,⟨(R Z1234 u96 96),Z2283,Z3716,(R Z1234 u96 96)⟩⟩,⟨⟨Z400,(R (R Z1795 u67 67) u97 97),Z2594,Z3904⟩,⟨(R Z723 u94 94),(R Z2006 u111 111),(R u128 Z2905 128),(R Z3986 u29 29)⟩,⟨(R u18 Z985 18),(R u98 Z2151 98),Z3491,Z4104⟩,⟨(R Z1337 u94 94),(R (R Z2328 u111 111) u125 125),Z3760,(R Z1337 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u60 Z1404 60),(R Z2380 u126 126),Z3816⟩,⟨Z518,Z1852,(R u60 Z2664 60),Z3930⟩,⟨Z816,Z2040,Z3001,(R Z4017 u23 23)⟩,⟨Z1065,Z2200,Z3614,Z4128⟩⟩,⟨⟨(R u65 Z231 65),(R u32 (R u30 Z1620 30) 32),(R Z2456 u64 64),Z3859⟩,⟨Z588,(R Z1901 u97 97),(R (R Z2747 u119 119) u125 125),(R Z3951 u14 14)⟩,⟨(R u82 Z902 82),Z2063,Z3317,Z4039⟩,⟨(R (R Z1181 u95 95) u119 119),(R u60 Z2242 60),Z3654,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z309,Z1754,Z2525,Z3882⟩,⟨Z654,Z1958,Z2872,(R Z3972 u79 79)⟩,⟨Z952,(R (R Z2114 u73 73) u97 97),Z3417,(R Z4060 u29 29)⟩,⟨(R (R Z1260 u26 26) u29 29),(R Z2297 u61 61),Z3724,(R (R Z1260 u26 26) u29 29)⟩⟩,⟨⟨Z405,(R u34 Z1801 34),(R (R Z2619 u55 55) u59 59),Z3909⟩,⟨Z731,Z2011,(R (R Z2933 u59 59) u61 61),Z3995⟩,⟨(R u82 Z1000 82),(R u98 Z2160 98),Z3498,Z4108⟩,⟨(R (R Z1363 u31 31) u59 59),(R u62 Z2332 62),Z3765,(R (R Z1363 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨Z185,Z1423,(R u63 Z2390 63),Z3828⟩,⟨Z525,Z1867,Z2680,Z3934⟩,⟨(R (R Z828 u79 79) u96 96),Z2044,(R (R u60 (R Z3092 u59 59) 60) u64 64),(R Z4023 u23 23)⟩,⟨Z1074,(R (R Z2219 u111 111) u123 123),Z3618,Z4134⟩⟩,⟨⟨(R u65 Z238 65),(R u34 (R u1 Z1666 1) 34),Z2472,Z3863⟩,⟨Z607,(R u34 Z1910 34),(R (R Z2752 u119 119) u125 125),(R Z3956 u14 14)⟩,⟨(R u82 Z909 82),Z2070,Z3324,Z4043⟩,⟨(R u32 Z1202 32),Z2254,Z3684,(R u32 Z1202 32)⟩⟩,⟨⟨Z329,Z1768,(R u34 (R u18 Z2551 18) 34),Z3886⟩,⟨(R (R Z670 u73 73) u79 79),(R Z1979 u55 55),(R (R Z2883 u55 55) u64 64),(R Z3976 u79 79)⟩,⟨(R Z967 u67 67),(R u34 Z2119 34),Z3445,Z4081⟩,⟨Z1274,Z2307,Z3735,Z1274⟩⟩,⟨⟨(R u1 Z420 1),(R u34 Z1812 34),Z2636,Z3914⟩,⟨(R Z749 u31 31),Z2017,Z2947,Z3999⟩,⟨(R u82 Z1010 82),Z2171,Z3546,Z4114⟩,⟨Z1370,(R u62 Z2343 62),Z3786,Z1370⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z1390 u95 95) u123 123),Z2362,Z3794⟩,⟨(R (R (R Z484 u2 2) u14 14) u26 26),(R u98 Z1828 98),(R (R Z2646 u119 119) u123 123),Z3921⟩,⟨(R u32 Z785 32),Z2026,(R (R Z2961 u123 123) u125 125),Z4005⟩,⟨Z1051,Z2183,Z3561,Z4119⟩⟩,⟨⟨(R u1 Z205 1),(R (R Z1494 u94 94) u95 95),(R u63 Z2399 63),Z3833⟩,⟨(R (R (R Z559 u67 67) u73 73) u79 79),Z1886,(R (R Z2721 u55 55) u61 61),(R Z3942 u14 14)⟩,⟨(R u18 (R u1 Z840 1) 18),Z2052,(R u62 (R u30 Z3195 30) 62),(R Z4028 u23 23)⟩,⟨(R u82 Z1121 82),Z2228,Z3635,Z4142⟩⟩,⟨⟨Z288,(R u98 Z1736 98),(R u128 Z2481 128),Z3874⟩,⟨Z618,(R u98 Z1936 98),(R Z2776 u22 22),(R (R Z3963 u23 23) u79 79)⟩,⟨Z917,Z2088,Z3333,(R Z4053 u29 29)⟩,⟨Z1215,Z2276,Z3697,Z1215⟩⟩,⟨⟨Z362,Z1780,(R u98 (R u82 Z2583 82) 98),(R Z3900 u23 23)⟩,⟨(R Z720 u94 94),Z1991,(R u128 Z2902 128),Z3983⟩,⟨(R u18 Z981 18),(R u34 Z2137 34),Z3467,Z4093⟩,⟨(R u82 Z1323 82),(R Z2324 u111 111),Z3756,(R u82 Z1323 82)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u32 Z1400 32),(R Z2376 u126 126),Z3806⟩,⟨(R (R Z510 u66 66) u73 73),(R u98 Z1839 98),Z2654,Z3926⟩,⟨(R u32 Z796 32),Z2033,(R u62 (R u60 Z2966 60) 62),Z4010⟩,⟨Z1059,(R Z2195 u59 59),Z3578,Z4125⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z1499 u95 95) u125 125),Z2446,Z3840⟩,⟨Z571,Z1894,Z2732,(R Z3947 u14 14)⟩,⟨(R u82 (R u65 Z866 65) 82),Z2056,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),(R Z4034 u29 29)⟩,⟨(R (R Z1177 u95 95) u119 119),(R u60 Z2235 60),Z3644,Z4148⟩⟩,⟨⟨Z302,Z1746,Z2511,Z3879⟩,⟨(R (R Z643 u14 14) u29 29),(R u98 Z1943 98),(R Z2804 u126 126),(R Z3969 u79 79)⟩,⟨(R Z940 u23 23),Z2096,Z3341,(R Z4057 u29 29)⟩,⟨Z1235,Z2285,Z3718,Z1235⟩⟩,⟨⟨Z401,(R (R Z1796 u67 67) u97 97),Z2604,Z3906⟩,⟨Z725,(R (R Z2008 u111 111) u119 119),(R Z2908 u119 119),Z3991⟩,⟨(R u82 Z997 82),(R u98 Z2152 98),Z3493,Z4105⟩,⟨Z1341,Z2329,Z3762,Z1341⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u60 (R u32 Z1412 32) 60),(R Z2381 u126 126),Z3823⟩,⟨Z519,Z1854,(R u60 Z2665 60),Z3931⟩,⟨Z818,Z2041,(R (R Z3017 u124 124) u126 126),(R (R Z4018 u23 23) u29 29)⟩,⟨Z1069,Z2205,Z3615,Z4129⟩⟩,⟨⟨(R u65 Z232 65),(R u32 Z1623 32),(R Z2458 u64 64),Z3860⟩,⟨Z590,(R Z1903 u97 97),(R (R Z2748 u119 119) u125 125),(R Z3952 u14 14)⟩,⟨(R u82 Z903 82),Z2064,Z3318,Z4040⟩,⟨Z1182,Z2245,Z3680,Z1182⟩⟩,⟨⟨Z315,Z1763,(R Z2537 u97 97),Z3883⟩,⟨Z664,Z1959,Z2878,(R Z3973 u79 79)⟩,⟨Z961,(R (R Z2115 u73 73) u97 97),Z3432,(R Z4061 u29 29)⟩,⟨Z1262,(R Z2299 u61 61),Z3725,Z1262⟩⟩,⟨⟨(R u1 Z411 1),(R u34 Z1802 34),(R (R Z2620 u55 55) u59 59),Z3910⟩,⟨Z735,Z2013,(R (R Z2934 u59 59) u61 61),Z3996⟩,⟨(R u82 Z1007 82),(R u98 Z2161 98),Z3503,Z4109⟩,⟨(R (R Z1364 u31 31) u59 59),(R u62 Z2335 62),Z3773,(R (R Z1364 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨Z187,Z1428,(R u63 Z2392 63),Z3829⟩,⟨Z529,Z1872,Z2696,Z3935⟩,⟨Z830,Z2045,(R (R u60 (R Z3093 u59 59) 60) u64 64),(R Z4024 u23 23)⟩,⟨(R u82 Z1103 82),(R (R Z2221 u111 111) u123 123),Z3619,Z4135⟩⟩,⟨⟨(R u65 Z239 65),(R u34 (R u1 Z1668 1) 34),(R u128 Z2473 128),Z3864⟩,⟨Z613,(R u34 Z1916 34),Z2753,(R Z3957 u14 14)⟩,⟨(R u82 Z910 82),Z2076,Z3325,Z4044⟩,⟨(R (R Z1205 u22 22) u23 23),Z2256,Z3686,(R (R Z1205 u22 22) u23 23)⟩⟩,⟨⟨Z330,Z1769,(R u34 (R u18 Z2557 18) 34),Z3895⟩,⟨Z706,(R Z1982 u55 55),(R (R Z2884 u55 55) u64 64),(R Z3977 u79 79)⟩,⟨(R Z969 u67 67),(R u34 Z2122 34),Z3460,Z4083⟩,⟨(R Z1282 u73 73),Z2309,Z3737,(R Z1282 u73 73)⟩⟩,⟨⟨(R u1 Z421 1),(R u34 Z1815 34),(R (R Z2641 u119 119) u123 123),Z3915⟩,⟨(R Z750 u31 31),Z2019,Z2948,Z4000⟩,⟨(R u82 Z1011 82),Z2172,Z3547,Z4115⟩,⟨Z1375,(R Z2351 u14 14),Z3787,Z1375⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u97 97),(R (R Z1392 u95 95) u123 123),Z2364,Z3801⟩,⟨Z497,(R u98 Z1829 98),Z2647,(R Z3922 u23 23)⟩,⟨Z786,Z2028,(R Z2962 u123 123),Z4006⟩,⟨Z1052,Z2185,Z3572,Z4120⟩⟩,⟨⟨(R u1 Z207 1),(R (R (R Z1495 u94 94) u95 95) u125 125),(R u63 Z2401 63),Z3835⟩,⟨(R (R (R Z560 u67 67) u73 73) u79 79),Z1887,(R (R Z2722 u55 55) u61 61),(R (R Z3943 u14 14) u23 23)⟩,⟨(R u82 (R u65 Z859 65) 82),Z2053,(R u62 (R u30 Z3196 30) 62),(R Z4029 u23 23)⟩,⟨Z1158,(R u60 Z2229 60),Z3637,Z4144⟩⟩,⟨⟨(R Z296 u66 66),(R u98 Z1739 98),(R Z2483 u111 111),Z3875⟩,⟨Z631,(R u98 Z1937 98),Z2782,(R Z3964 u79 79)⟩,⟨Z926,Z2089,Z3335,(R Z4054 u29 29)⟩,⟨Z1218,Z2278,Z3703,Z1218⟩⟩,⟨⟨Z363,Z1789,(R u98 (R u82 Z2586 82) 98),Z3901⟩,⟨(R Z721 u94 94),Z1997,(R u128 Z2903 128),Z3984⟩,⟨(R u18 Z982 18),(R u98 Z2145 98),Z3488,Z4095⟩,⟨(R u82 Z1328 82),(R (R Z2325 u111 111) u125 125),Z3758,(R u82 Z1328 82)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u60 (R u32 Z1401 32) 60),(R Z2378 u126 126),Z3808⟩,⟨Z512,(R u98 Z1841 98),(R u60 Z2655 60),Z3928⟩,⟨(R u32 Z797 32),Z2034,(R u60 Z2968 60),Z4011⟩,⟨Z1063,(R Z2196 u59 59),Z3579,Z4126⟩⟩,⟨⟨(R u65 Z226 65),(R u32 (R u30 Z1617 30) 32),Z2448,Z3854⟩,⟨Z572,Z1898,Z2736,(R Z3949 u14 14)⟩,⟨(R (R (R u18 (R Z900 u2 2) 18) u22 22) u26 26),Z2057,(R u128 (R u127 Z3298 127) 128),Z4036⟩,⟨(R (R Z1179 u95 95) u119 119),(R u60 Z2239 60),Z3649,Z4159⟩⟩,⟨⟨Z305,Z1751,Z2512,Z3880⟩,⟨Z652,(R u98 Z1944 98),(R Z2805 u126 126),(R Z3970 u79 79)⟩,⟨Z948,Z2102,Z3385,(R Z4058 u29 29)⟩,⟨Z1251,Z2287,Z3719,Z1251⟩⟩,⟨⟨Z403,Z1799,(R (R Z2615 u55 55) u59 59),Z3907⟩,⟨Z726,(R (R Z2009 u111 111) u119 119),Z2912,Z3993⟩,⟨(R u82 Z998 82),(R u98 Z2154 98),Z3495,Z4106⟩,⟨Z1343,Z2330,Z3763,Z1343⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u60 (R u32 Z1413 32) 60),(R u63 Z2385 63),Z3826⟩,⟨Z522,Z1860,Z2670,Z3932⟩,⟨Z821,Z2042,(R u60 Z3085 60),(R Z4020 u23 23)⟩,⟨Z1070,Z2211,Z3616,Z4130⟩⟩,⟨⟨(R u65 Z233 65),(R (R u32 (R Z1631 u31 31) 32) u64 64),(R Z2459 u64 64),Z3861⟩,⟨Z594,Z1905,(R Z2749 u119 119),(R Z3954 u14 14)⟩,⟨(R u82 Z906 82),Z2065,Z3321,Z4041⟩,⟨(R u32 Z1199 32),Z2250,Z3682,(R u32 Z1199 32)⟩⟩,⟨⟨Z318,Z1764,(R Z2538 u97 97),Z3884⟩,⟨(R (R Z665 u73 73) u79 79),Z1960,(R (R Z2880 u55 55) u64 64),(R Z3974 u79 79)⟩,⟨(R Z964 u67 67),(R (R Z2116 u73 73) u97 97),Z3437,(R Z4062 u29 29)⟩,⟨Z1265,(R Z2300 u61 61),Z3732,Z1265⟩⟩,⟨⟨(R u1 Z414 1),(R u34 Z1810 34),Z2623,Z3911⟩,⟨(R Z747 u31 31),Z2014,(R (R Z2935 u59 59) u61 61),Z3997⟩,⟨(R u82 Z1008 82),(R u98 Z2163 98),Z3506,Z4110⟩,⟨(R (R Z1366 u31 31) u59 59),(R u62 Z2337 62),Z3774,(R (R Z1366 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R (R Z1442 u96 96) u124 124),(R u63 Z2394 63),Z3830⟩,⟨Z530,Z1880,(R Z2699 u124 124),Z3936⟩,⟨(R u18 (R u1 Z833 1) 18),Z2046,(R (R u60 (R Z3094 u59 59) 60) u64 64),(R Z4025 u23 23)⟩,⟨(R u82 Z1109 82),(R (R Z2222 u111 111) u123 123),Z3620,Z4136⟩⟩,⟨⟨Z244,(R u34 (R u1 Z1669 1) 34),(R u128 Z2475 128),Z3866⟩,⟨Z614,(R u34 Z1917 34),(R u62 Z2755 62),(R Z3958 u14 14)⟩,⟨(R u82 Z912 82),Z2077,Z3327,Z4045⟩,⟨Z1211,Z2258,Z3688,Z1211⟩⟩,⟨⟨Z336,Z1770,(R u34 (R u18 Z2560 18) 34),(R Z3896 u14 14)⟩,⟨Z715,(R Z1983 u55 55),(R u128 Z2899 128),(R Z3978 u79 79)⟩,⟨Z970,(R u34 Z2128 34),Z3462,Z4085⟩,⟨(R Z1286 u73 73),Z2311,Z3738,(R Z1286 u73 73)⟩⟩,⟨⟨(R u1 Z423 1),Z1824,(R (R Z2642 u119 119) u123 123),(R Z3918 u14 14)⟩,⟨Z777,Z2020,Z2958,Z4002⟩,⟨(R u82 Z1012 82),Z2174,Z3553,Z4116⟩,⟨Z1381,Z2356,Z3789,Z1381⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
