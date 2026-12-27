import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s2539082 : Store4 := (node (node (node (node (node (lf 1161964990027087878) (lf 12685090997) (lf 9298167940976811344028) (lf 3383707)) (node (lf 14429905047) (lf 3825606689) (lf 59930564976683) (lf 14630469667)) (node (lf 123705863954577) (lf 5436448843) (lf 1139544861982818492) (lf 15704342629)) (node (lf 4094009387) (lf 14832836821) (lf 3195205) (lf 4094009387))) (node (node (lf 1171471) (lf 101167352135846) (lf 53332555800609) (lf 9664503824)) (node (lf 120409073885339) (lf 47834058006599) (lf 139104127639757) (lf 12214640694)) (node (lf 1368103) (lf 12322848423588720623686) (lf 3514795) (lf 1368103)) (node (lf 25841409253391) (lf 118761685926038) (lf 3359063) (lf 25841409253391))) (node (node (lf 113811198828687) (lf 33539064487963) (lf 128658297356515) (lf 827416)) (node (lf 18144022454287) (lf 1646665) (lf 134706483716307) (lf 117661569302606)) (node (lf 126456052383911) (lf 5436465169) (lf 3309861) (lf 126456052383911)) (node (lf 401455) (lf 1794139) (lf 3514795) (lf 401455))) (node (node (lf 1728663) (lf 4094124085) (lf 128108608643239) (lf 100066161770526)) (node (lf 53328528793629) (lf 58829174317131) (lf 9298276040562678857908) (lf 16913186902)) (node (lf 58827831877675) (lf 14430150867) (lf 3506487) (lf 58827831877675)) (node (lf 12282405043) (lf 53332555816989) (lf 3285391) (lf 12282405043)))) (node (node (node (lf 2617434119) (lf 9002857885867424759956) (lf 6510338139) (lf 3506559)) (node (lf 32437673631771) (lf 175925618933792) (lf 1630361895557480490) (lf 2031651)) (node (lf 352291) (lf 5436448781) (lf 2040033) (lf 2064485)) (node (lf 7315365933) (lf 9003002018649834406036) (lf 3162439) (lf 7315365933))) (node (node (lf 25840603750411) (lf 1515577) (lf 12986944728738600517664) (lf 16912613392)) (node (lf 14698373275) (lf 47834057990151) (lf 1067481769849749676) (lf 16912924726)) (node (lf 30239724199943) (lf 114912858300615) (lf 3244303) (lf 30239724199943)) (node (lf 1360112928808026126) (lf 53332287348821) (lf 3539287) (lf 1360112928808026126))) (node (node (lf 1187857) (lf 1414163272303001626) (lf 860261) (lf 2064408)) (node (lf 10551960966121102950414) (lf 7047094345) (lf 134156727763122) (lf 15369617486)) (node (lf 7046897705) (lf 114912858316945) (lf 3162411) (lf 7046897705)) (node (lf 401425) (lf 12765570287955625001034) (lf 3342691) (lf 401425))) (node (node (lf 945853788618670228) (lf 11658617006051033448476) (lf 127558852821158) (lf 119857371365406)) (node (lf 2214846481) (lf 99739700883462732043010058) (lf 16712016057) (lf 126458467762266)) (node (lf 58827831861259) (lf 133605361377491) (lf 3359035) (lf 58827831861259)) (node (lf 12550856883) (lf 123709890978005) (lf 3539313) (lf 12550856883)))) (node (node (node (lf 1812062219) (lf 31339772698647) (lf 6376087639) (lf 86871082516496)) (node (lf 50029859659787) (lf 811075) (lf 129758144512170) (lf 123156980039726)) (node (lf 10773348927599370633250) (lf 15906480331) (lf 3195139) (lf 16913317990)) (node (lf 12685025453) (lf 48934106488855) (lf 3244363) (lf 12685025453))) (node (node (lf 43432789794823) (lf 3825639449) (lf 15101272225) (lf 11677319192)) (node (lf 85837127663781805736280076) (lf 98531217785703672605851654) (lf 202317388120112) (lf 123157785346106)) (node (lf 88859811084653856798556166) (lf 114363102478478) (lf 3440927) (lf 88859811084653856798556166)) (node (lf 96768768688294) (lf 53332287234073) (lf 3490139) (lf 96768768688294))) (node (node (lf 114910844690577) (lf 103916399583387) (lf 1908965) (lf 113260167282716)) (node (lf 87421577519247) (lf 15638012103) (lf 136905641320661) (lf 16644685902)) (node (lf 12416589993) (lf 123709085524113) (lf 3440943) (lf 12416589993)) (node (lf 1466419) (lf 120960977617098) (lf 3342697) (lf 1466419))) (node (node (lf 47830836387863) (lf 139100906021037) (lf 7047274569) (lf 126454441230366)) (node (lf 53328528777241) (lf 129206509478091) (lf 16980549869) (lf 15369764960)) (node (lf 102816082665643) (lf 5973385299) (lf 3277117) (lf 102816082665643)) (node (lf 1482805) (lf 139103053766861) (lf 3309941) (lf 1482805)))) (node (node (node (lf 5033385995) (lf 1396146674501730326) (lf 6376054815) (lf 113259361976336)) (node (lf 102815008792731) (lf 1876169) (lf 1941613) (lf 113261912113206)) (node (lf 1482925) (lf 15906611405) (lf 3350935) (lf 16913416306)) (node (lf 1433647) (lf 12617996333166656798742) (lf 3490127) (lf 1433647))) (node (node (lf 81605370723237347941498886) (lf 136901614297257) (lf 106993846205060452603936802) (lf 13825064984)) (node (lf 8117288054694580748428) (lf 127008023109831) (lf 63228563054643) (lf 16644522042)) (node (lf 127005875314855) (lf 53331750412365) (lf 3178789) (lf 127005875314855)) (node (lf 1450033) (lf 123709622509769) (lf 3318163) (lf 1450033))) (node (node (lf 1237141) (lf 103366643826842) (lf 1612345848116297798) (lf 16644276252)) (node (lf 87421510402190) (lf 14027399305) (lf 134706483601589) (lf 14362124374)) (node (lf 8560118009301034123400) (lf 63228026216531) (lf 3162419) (lf 8560118009301034123400)) (node (lf 11289668611578937106466) (lf 120410617757850) (lf 3539307) (lf 11289668611578937106466))) (node (node (lf 47832447049751) (lf 1135011022027194524) (lf 136904835915945) (lf 16912728094)) (node (lf 6509830169) (lf 128656686547147) (lf 16980484285) (lf 16644833376)) (node (lf 102266259734699) (lf 5973385237) (lf 3506497) (lf 102266259734699)) (node (lf 3825639445) (lf 123709890863261) (lf 3187075) (lf 3825639445))))) (node (node (node (node (lf 1543626759) (lf 16443187381) (lf 9298167940976811278492) (lf 3408255)) (node (lf 118209782210711) (lf 175925887434800) (lf 1630362445917470794) (lf 15033172003)) (node (lf 123156108132508) (lf 6241755211) (lf 3129438) (lf 16241279077)) (node (lf 7315234859) (lf 16443449557) (lf 3227973) (lf 7315234859))) (node (node (lf 25840603766799) (lf 101167352135830) (lf 53332555735073) (lf 15369109520)) (node (lf 12550660251) (lf 56630151028807) (lf 139104127639725) (lf 126456051843126)) (node (lf 30239724216359) (lf 12322848423588720623630) (lf 3547567) (lf 30239724216359)) (node (lf 1360113478899417126) (lf 118761685827734) (lf 3408215) (lf 1360113478899417126))) (node (node (lf 95668115996815) (lf 33539064422427) (lf 133056343867619) (lf 15435874328)) (node (lf 17044242358287) (lf 5436416071) (lf 134706483716275) (lf 119860592590926)) (node (lf 3288670247) (lf 6510223437) (lf 3326245) (lf 3288670247)) (node (lf 401453) (lf 51133398278219) (lf 3539297) (lf 401453))) (node (node (lf 1466523) (lf 4094124077) (lf 128108608413863) (lf 102265185058846)) (node (lf 18144022437905) (lf 58829979639883) (lf 16712114393) (lf 123159932829786)) (node (lf 32438747488267) (lf 133605361361107) (lf 3522871) (lf 32438747488267)) (node (lf 12550840499) (lf 53332555767837) (lf 3375473) (lf 12550840499)))) (node (node (node (lf 4764917767) (lf 1499191) (lf 6510338135) (lf 3539327)) (node (lf 50029859676187) (lf 581699) (lf 130307900137643) (lf 2064419)) (node (lf 417827) (lf 7315628109) (lf 16913465568) (lf 2064613)) (node (lf 11879686315) (lf 1761367) (lf 3211591) (lf 11879686315))) (node (node (lf 43432789794827) (lf 3825655861) (lf 12986944728738600452128) (lf 10469212184)) (node (lf 1286173) (lf 56630151012359) (lf 1135037413527748780) (lf 113262180548666)) (node (lf 56628540203047) (lf 114912858300559) (lf 3490077) (lf 56628540203047)) (node (lf 97318524510375) (lf 53332287348809) (lf 3211609) (lf 97318524510375))) (node (node (lf 114908697059469) (lf 1414163272302936090) (lf 893029) (lf 86871887822876)) (node (lf 10551960965571011592206) (lf 7047159881) (lf 133605831098546) (lf 126457662455886)) (node (lf 11879653543) (lf 114912858284177) (lf 3244331) (lf 11879653543)) (node (lf 97318524526737) (lf 12765570287955625000986) (lf 3424615) (lf 97318524526737))) (node (node (lf 116560313417877) (lf 103916399665309) (lf 127558852591782) (lf 123155906297886)) (node (lf 53328528793617) (lf 99740291179273090748661770) (lf 16711884985) (lf 16644784218)) (node (lf 90067113590792198824411146) (lf 14698602707) (lf 3391803) (lf 90067113590792198824411146)) (node (lf 133603213631667) (lf 123709890977949) (lf 3391859) (lf 133603213631667)))) (node (node (node (lf 2885804043) (lf 30239992635415) (lf 6376087631) (lf 95667175669776)) (node (lf 50031738740763) (lf 11953940565911115726914) (lf 1062978719843958954) (lf 16644423726)) (node (lf 1417385) (lf 13758980237) (lf 3227907) (lf 16644915306)) (node (lf 15906250925) (lf 47834326425623) (lf 3342667) (lf 15906250925))) (node (node (lf 43433863536647) (lf 3825541145) (lf 1013430876934635680) (lf 12214255640)) (node (lf 121508719730843) (lf 118211393167559) (lf 202317387923504) (lf 12483076154)) (node (lf 88859811120682653817520134) (lf 114363102445710) (lf 3473695) (lf 88859811120682653817520134)) (node (lf 96768768688270) (lf 12691760790363645214744) (lf 3539291) (lf 96768768688270))) (node (node (lf 6493974569610265067656) (lf 102816351084699) (lf 1941733) (lf 119857237147676)) (node (lf 87971601793174) (lf 13490512009) (lf 136905641320629) (lf 16913121358)) (node (lf 15637815465) (lf 1008921229187940496) (lf 3457327) (lf 15637815465)) (node (lf 32439284441139) (lf 990912328639266970) (lf 3391851) (lf 32439284441139))) (node (node (lf 47832447000599) (lf 139100906021021) (lf 7047274537) (lf 128653464518686)) (node (lf 2214830097) (lf 129207314784459) (lf 16980549853) (lf 126458870415456)) (node (lf 129204361732267) (lf 6241820755) (lf 3350935) (lf 129204361732267)) (node (lf 3825639475) (lf 121510733389981) (lf 3342709) (lf 3825639475)))) (node (node (node (lf 112710479126669) (lf 1396146124410372118) (lf 6375989279) (lf 117657408552976)) (node (lf 120407194837147) (lf 1745101) (lf 7315742797) (lf 117659958689846)) (node (lf 1876141) (lf 15906480269) (lf 3416479) (lf 2064632)) (node (lf 26941189349415) (lf 12617996332616565440534) (lf 3539279) (lf 26941189349415))) (node (node (lf 96217938927759) (lf 136351858458792) (lf 106994141352965631956762658) (lf 14362001432)) (node (lf 8117414157133615939732) (lf 117661570236615) (lf 1666395641519816786) (lf 16912957498)) (node (lf 127005875364007) (lf 53331750412361) (lf 3195173) (lf 127005875364007)) (node (lf 3288719405) (lf 136903762043081) (lf 3375457) (lf 3288719405))) (node (node (lf 1466517) (lf 103366643761306) (lf 1612345848116297766) (lf 16912711708)) (node (lf 1318945) (lf 15638143177) (lf 136905641074869) (lf 126458199326806)) (node (lf 1400875) (lf 12470512451469814947906) (lf 3309875) (lf 1400875)) (node (lf 11289920813158069854242) (lf 1810525) (lf 3178861) (lf 11289920813158069854242))) (node (node (lf 47832446984199) (lf 4094107697) (lf 1049465172316979368) (lf 12214255651)) (node (lf 6509830161) (lf 128657491853515) (lf 16980353213) (lf 16913268832)) (node (lf 128654538801323) (lf 14564368595) (lf 3522881) (lf 128654538801323)) (node (lf 12416622771) (lf 139103322218653) (lf 3219847) (lf 12416622771))))) (node (node (node (node (lf 2617368583) (lf 12685058197) (lf 9298167940976408625308) (lf 3441023)) (node (lf 117659959279767) (lf 175925887434784) (lf 1630362445917470762) (lf 15435874339)) (node (lf 123156108116112) (lf 7315497035) (lf 2072825) (lf 2031717)) (node (lf 4094042157) (lf 14564368533) (lf 3293509) (lf 4094042157))) (node (node (lf 43432789811215) (lf 101167352037526) (lf 53332287299617) (lf 128652524994576)) (node (lf 14698143899) (lf 56630687899719) (lf 130307900154029) (lf 128655075131446)) (node (lf 56628003282983) (lf 12322848423588720590862) (lf 3383707) (lf 56628003282983)) (node (lf 1360113478899417102) (lf 118211594469526) (lf 3424599) (lf 1360113478899417102))) (node (node (lf 113260302041231) (lf 11584825526706189451290) (lf 133056612303075) (lf 15704342552)) (node (lf 10551960966121102983190) (lf 5973286983) (lf 134156727894226) (lf 123159127523406)) (node (lf 3825541159) (lf 6510223433) (lf 3162407) (lf 3825541159)) (node (lf 3288670225) (lf 51133398278171) (lf 3162467) (lf 3288670225))) (node (node (lf 1728667) (lf 4094124061) (lf 127008828350631) (lf 113260301500446)) (node (lf 2214846489) (lf 50033081278475) (lf 16712114361) (lf 14630559834)) (node (lf 58827831894059) (lf 14698586323) (lf 3211577) (lf 58827831894059)) (node (lf 133603213615283) (lf 53332555702301) (lf 3457393) (lf 133603213615283)))) (node (node (node (lf 4765048839) (lf 31339772796967) (lf 6510338127) (lf 9663873040)) (node (lf 50031738724379) (lf 614467) (lf 129207851638955) (lf 117659421818926)) (node (lf 811043) (lf 14027432139) (lf 3162371) (lf 128658296356966)) (node (lf 12684992683) (lf 48934106587207) (lf 3342663) (lf 12684992683))) (node (node (lf 43433863536651) (lf 3825655849) (lf 12986944728738332016672) (lf 10603446296)) (node (lf 51131384602653) (lf 56630687883271) (lf 7315726385) (lf 117660227125306)) (node (lf 56628003266567) (lf 113813078204559) (lf 3359007) (lf 56628003266567)) (node (lf 96218744414351) (lf 53332287348761) (lf 3359067) (lf 96218744414351))) (node (node (lf 88520417992841) (lf 1414162721943142426) (lf 958565) (lf 100066027552796)) (node (lf 88521357615247) (lf 14027399367) (lf 2007157) (lf 128656685744206)) (node (lf 12416524455) (lf 123709085573265) (lf 3309867) (lf 12416524455)) (node (lf 97318524493969) (lf 12765570287955624935450) (lf 3457383) (lf 97318524493969))) (node (node (lf 1237015) (lf 139100906021045) (lf 127008761233574) (lf 10604027934)) (node (lf 6509830175) (lf 99740291233316286277107722) (lf 136904835801273) (lf 16913219674)) (node (lf 90068884478223274941366282) (lf 16309215443) (lf 3473723) (lf 90068884478223274941366282)) (node (lf 16308953267) (lf 139103053766869) (lf 3424627) (lf 16308953267)))) (node (node (node (lf 5033287691) (lf 1396146674501828646) (lf 6376087583) (lf 100065222246416)) (node (lf 50031738707979) (lf 1679561) (lf 129758144315562) (lf 16912859182)) (node (lf 1482921) (lf 14832771277) (lf 3293443) (lf 16913350762)) (node (lf 12684992653) (lf 12617996333166656897094) (lf 3359055) (lf 12684992653))) (node (node (lf 43433863667727) (lf 11511025036863824265240) (lf 1859683) (lf 12482723864)) (node (lf 103914654638229) (lf 127007486189767) (lf 202317119488048) (lf 126456320278586)) (node (lf 100617059377319) (lf 113813011087502) (lf 3490079) (lf 100617059377319)) (node (lf 96768768655502) (lf 123709622509781) (lf 3244381) (lf 96768768655502))) (node (node (lf 7674638247921714299016) (lf 846779546229620890) (lf 2007269) (lf 123155772080156)) (node (lf 87971601793166) (lf 14564335817) (lf 139104664576213) (lf 119861129461846)) (node (lf 12416524425) (lf 1728595) (lf 3506479) (lf 12416524425)) (node (lf 63225610018867) (lf 120960977617050) (lf 3441003) (lf 63225610018867))) (node (node (lf 30238650327047) (lf 1135011022429913244) (lf 13282128667113555558440) (lf 133051511095326)) (node (lf 6509830173) (lf 129207314800843) (lf 16980549821) (lf 128657893703776)) (node (lf 129205167038635) (lf 7852433491) (lf 3375425) (lf 129205167038635)) (node (lf 7852171315) (lf 139103053766813) (lf 3252619) (lf 7852171315)))) (node (node (node (lf 112161729937549) (lf 101717107859607) (lf 1843297) (lf 119856431841296)) (node (lf 12550643867) (lf 125358554317000) (lf 7315742765) (lf 119858981978166)) (node (lf 1876149) (lf 1695823) (lf 3449251) (lf 1876149)) (node (lf 26941189349391) (lf 118211661586583) (lf 3162451) (lf 26941189349391))) (node (node (lf 113810124972175) (lf 1531963) (lf 106994141370980030466244642) (lf 14630469656)) (node (lf 8117414155484147122316) (lf 126457663258823) (lf 1666395641519816754) (lf 2031683)) (node (lf 100067236446375) (lf 6510223439) (lf 3227941) (lf 100067236446375)) (node (lf 3288719401) (lf 1008925627905638600) (lf 3440993) (lf 3288719401))) (node (node (lf 1269911) (lf 102816283967642) (lf 1612345298024710182) (lf 10603487262)) (node (lf 18144022470681) (lf 1663051) (lf 9150688575524852891828) (lf 128657222615126)) (node (lf 32438747504683) (lf 120410953392339) (lf 3359031) (lf 32438747504683)) (node (lf 11289920815357093109794) (lf 53332555817045) (lf 3244397) (lf 11289920815357093109794))) (node (node (lf 12282224791) (lf 4094107681) (lf 1117020815994978472) (lf 12482723875)) (node (lf 88521357631633) (lf 128657491869899) (lf 139104664395965) (lf 15435874405)) (node (lf 128655344107691) (lf 14832804051) (lf 3547567) (lf 128655344107691)) (node (lf 12685058227) (lf 9298167940976811344076) (lf 3416479) (lf 12685058227))))) (node (node (node (node (lf 4764852231) (lf 16443220149) (lf 53332690034767) (lf 3473791)) (node (lf 1269787) (lf 175925887369248) (lf 1630362445917274154) (lf 15704342563)) (node (lf 319523) (lf 6241787981) (lf 2072801) (lf 2031845)) (node (lf 3288702989) (lf 16443482325) (lf 3342661) (lf 3288702989))) (node (node (lf 43433863553039) (lf 100617260679318) (lf 12986944728738600517712) (lf 16644177936)) (node (lf 120409073901723) (lf 56630687948871) (lf 1135037413930598604) (lf 16644489270)) (node (lf 56628540153895) (lf 12322848423038629232654) (lf 3162383) (lf 56628540153895)) (node (lf 1360113478899384334) (lf 1777753) (lf 3490135) (lf 1360113478899384334))) (node (node (lf 113261375783055) (lf 1414163272303001642) (lf 827491) (lf 2031640)) (node (lf 10551960966121102983182) (lf 5973352521) (lf 134156727894194) (lf 13825253454)) (node (lf 3825606697) (lf 6510223377) (lf 3309863) (lf 3825606697)) (node (lf 401449) (lf 51133398212635) (lf 3309923) (lf 401449))) (node (node (lf 1728691) (lf 4094009373) (lf 127558852821190) (lf 117658348077086)) (node (lf 53328528793625) (lf 58829174300683) (lf 16712016089) (lf 15369715802)) (node (lf 58827026554891) (lf 16309199059) (lf 3326265) (lf 58827026554891)) (node (lf 16308936883) (lf 12839352759550854397980) (lf 3482023) (lf 16308936883)))) (node (node (node (lf 13423149193) (lf 31339772796951) (lf 6510338079) (lf 85771570872336)) (node (lf 32437673615371) (lf 680003) (lf 129758144512202) (lf 119858445107246)) (node (lf 368681) (lf 14832738507) (lf 3187075) (lf 16644882534)) (node (lf 15906218155) (lf 48934106587159) (lf 3162443) (lf 15906218155))) (node (node (lf 25840603750407) (lf 3825655833) (lf 15101305049) (lf 286744)) (node (lf 85837127663781805736280084) (lf 98530627489893313900199942) (lf 202317388120144) (lf 119859250413626)) (node (lf 56628540137479) (lf 114363102478534) (lf 3408159) (lf 56628540137479)) (node (lf 792729753094504590) (lf 53332287332377) (lf 3391835) (lf 792729753094504590))) (node (node (lf 114909770817679) (lf 103916399648939) (lf 1876195) (lf 102265050841116)) (node (lf 88521357582479) (lf 14564270279) (lf 1675403389523623988) (lf 133054732320846)) (node (lf 15637749927) (lf 123709085556881) (lf 3359023) (lf 15637749927)) (node (lf 97318323159184) (lf 12765570287405265141786) (lf 3309929) (lf 97318323159184))) (node (node (lf 30238650343447) (lf 103916399599773) (lf 1908841) (lf 15369224222)) (node (lf 2214830105) (lf 120410416455883) (lf 1121530463204868280) (lf 15033213024)) (node (lf 90068884532266470469812234) (lf 16309248211) (lf 3522875) (lf 90068884532266470469812234)) (node (lf 16308986035) (lf 121510733455517) (lf 3178869) (lf 16308986035)))) (node (node (node (lf 2885902347) (lf 1396146674501828630) (lf 6376054863) (lf 102264245534736)) (node (lf 10671595675) (lf 1745097) (lf 129207784521898) (lf 102266795671606)) (node (lf 1876137) (lf 15906513101) (lf 3326211) (lf 16644980850)) (node (lf 15906349229) (lf 12617996333166656897046) (lf 3457359) (lf 15906349229))) (node (node (lf 81605370651179753903570950) (lf 136901614297269) (lf 63229100089443) (lf 548888)) (node (lf 121508719763613) (lf 127008023060679) (lf 1990771) (lf 128655343566906)) (node (lf 127005338443943) (lf 1712209) (lf 3522847) (lf 127005338443943)) (node (lf 96218677297294) (lf 136903762043093) (lf 3342685) (lf 96218677297294))) (node (node (lf 7674638256168252850316) (lf 103366643826858) (lf 1892455) (lf 128653330300956)) (node (lf 87971601760398) (lf 15638077641) (lf 139104664576181) (lf 123159664394326)) (node (lf 15637881001) (lf 50033618231379) (lf 3522863) (lf 15637881001)) (node (lf 63225878470707) (lf 120960977551514) (lf 3457387) (lf 63225878470707))) (node (node (lf 47830836371463) (lf 1135011022429847708) (lf 136904835915977) (lf 16644292638)) (node (lf 2214797329) (lf 119860593524939) (lf 16980484317) (lf 133055940280416)) (node (lf 129205167055019) (lf 6241853525) (lf 3473729) (lf 129205167055019)) (node (lf 4094107701) (lf 123709890928797) (lf 3449251) (lf 4094107701)))) (node (node (node (lf 112161730035853) (lf 828762948696850582) (lf 53332555800657) (lf 123154966773776)) (node (lf 14698127515) (lf 1630279) (lf 13429720636300764741676) (lf 123157516910646)) (node (lf 125356406571176) (lf 44535523106831) (lf 3482023) (lf 125356406571176)) (node (lf 26941189316623) (lf 118761685926086) (lf 3342675) (lf 26941189316623))) (node (node (lf 113811198713999) (lf 33539064487979) (lf 133606435250403) (lf 15033171992)) (node (lf 1302559) (lf 126458200129735) (lf 1666395090623021106) (lf 2064451)) (node (lf 126455515512999) (lf 53331750412305) (lf 3260709) (lf 126455515512999)) (node (lf 3288719377) (lf 1117015867454554312) (lf 3490145) (lf 3288719377))) (node (node (lf 1466519) (lf 1548349) (lf 128108608643271) (lf 95668115193886)) (node (lf 2214846493) (lf 50033081294923) (lf 9298262528114529304756) (lf 16644751446)) (node (lf 58827026571307) (lf 133605092925651) (lf 3424567) (lf 58827026571307)) (node (lf 102816619602099) (lf 53332555817037) (lf 3309933) (lf 102816619602099))) (node (node (lf 14429708439) (lf 4094042145) (lf 1925227) (lf 13825064995)) (node (lf 123705863954589) (lf 1679437) (lf 139104127525053) (lf 15436914790)) (node (lf 3288703019) (lf 16443416787) (lf 3178821) (lf 3288703019)) (node (lf 16443154611) (lf 8265136760400524181660) (lf 3359103) (lf 16443154611))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x184a38ec44b093d 0xc82309c1c90382 0x1bac3688407067a 0x103419044078df2) (w 0xb5414e471f867a 0xcd419982f10e43 0xcd416683308e47 0x1c9e0e486268e4b)) (q (w 0x15d4394c6010a59 0x1542396c0c50e57 0x18042ba45518bee 0x1cc604980c48e5f) (w 0x19dc35c840901da 0x17412c47338dd6 0x1cde1a483308e6b 0x148c2bd4739807e))) (q (q (w 0xa2429085788af7 0x21c12c473b8a6a 0x14b406287330e7b 0x72414485750a4a) (w 0x189c20480ed045e 0x1bac35386770c8e 0x1cfe04986b08a5b 0x1be23a0c43f08cd)) (q (w 0x1d1628387438a0a 0x1be23a3c6130349 0x18042a747498a0e 0x3b4207842c8e97) (w 0xe9402f84ca8e9b 0x1ca42dd474f86da 0x1d4e30485028ea3 0x3243aac5350a42)))) (q (q (q (w 0x1d66076840f0eaf 0x149629285ff0a05 0x1fc3acc7590ced 0xe94391806d0042) (w 0x1d143a784c1073e 0x1c8e26a850508aa 0x8419883490a59 0xe84036807f0eb2)) (q (w 0x17fa296c3d1077e 0x1d1628185bb0c02 0x18042b4474f885a 0x141c282852c8ad3) (w 0xa7417884f309ea 0x1732296c4550566 0x1d6622e85cd8a3e 0x4fa3adc14d0445))) (q (q (w 0x88c0a6811f02e6 0x14b4040875d844e 0xbc427884950572 0x1be422a82b3053a) (w 0xbc424784c10986 0x115439182b3053a 0x135427885070a0a 0x7b409e452d89ae)) (q (w 0x119c0a7811f02e6 0x153a391c2b508da 0x1d7e144854f8e5e 0x1b7a3b0c2f507a1) (w 0x88a296c5050a5a 0x53c23e47638452 0x1d9e18687208ecb 0x14b43b4c5050e25))))) (q (q (q (q (w 0xd241a5829c8a5b 0xcd439282be8ed7 0x14de29185368edb 0x14f43b7c5f50bb9) (w 0x160a3b8c111093e 0x127e149849f0ede 0x12cc1d483df0312 0x178c143842d0856)) (q (w 0x149420585750b76 0x3ec0e483470d7a 0x6da3b7c7050816 0x4ac0d1477382ee) (w 0xf44260848e8eeb 0x130627984f105ea 0x95a3bbc74b0bc5 0x704144477983d6))) (q (q (w 0x4f411d82228ef7 0x53c030811f02e6 0x1c8c233846d0996 0x123c178829d056a) (w 0x13542828455087e 0x1c3a391c4f109ae 0x1dfe391877d8a0a 0x1f412c87550e65)) (q (w 0x7b43ae806d00ba 0x19dc03c87328ebb 0xf43a386928f03 0x19623a3c0210082) (w 0x21c04b824b04ca 0x14d43c0874701b2 0x147c290856b0aa6 0x180c30386090a36)))) (q (q (q (w 0x1414205823d0a06 0x154c2f385328f07 0x1e1e11786468f0b 0x11543ae87898d4e) (w 0x130426b84f50a0a 0xcd23c5c40b0e46 0xeb43a38399053e 0x21424685a50aa6)) (q (w 0x132c28e851f0c8e 0x17c03086050c0e 0xe2c3c1850300da 0x1414353840b02b6) (w 0x3e43af81a2810b 0x1a4c32381c10256 0x1a9c04286b902ee 0x102c0ad85050eba))) (q (q (w 0x1d1e038863c810b 0x1d7606b805d01a9 0x13d422a878b0109 0x1dfc39184c109ae) (w 0x21628385050df2 0x189a391c5050d71 0x1040d9876f0396 0x89c0a6811f027e)) (q (w 0xd2c313475f8446 0x8414f83330ede 0x70409581a708ba 0x52c0a0476f8582) (w 0x1043bfc1b3036e 0x1a9c3b786930f07 0x1f43af476f8e1e 0x147c2e585530ede)))))) (q (q (q (q (q (w 0x140c30286070a3a 0x102c16084550dd6 0x10d428385050df2 0x88a3afc4f10922) (w 0x484113476f80da 0x1b41c986a708ba 0x14d41e787330f02 0x147429085af0b96)) (q (w 0x180c30286090a36 0x1bac33b80930a06 0x141437c840b0e1e 0xa743af86b90a0e) (w 0x130c16e82f104ae 0x124424a8435087e 0x13d42828455010a 0x13c429684d709aa))) (q (q (w 0x1b52042c7690982 0xf52260c4090816 0x104437144c3814a 0x31a260c4c10dae) (w 0x55c110451b8126 0x19a2296c13908d6 0x19aa304c409081e 0x1d7e30486e3082a)) (q (w 0x187a3b4c1650349 0x15623c0c0ed01d2 0x4440ed85390bf2 0x1e2e04180d88ab3) (w 0x1cf23c6c20309c1 0x1bc064473d84be 0x15a42ba478f81ce 0x1d9e1bd87668f23)))) (q (q (q (w 0x3223c9c13b08d1 0x9623cac2870e56 0x10406a479784e6 0x16fe2e085be8f33) (w 0x179c2cb479b8af2 0x16662e085988b2f 0x14742af479d8aaa 0x16b630085ac8a3b)) (q (w 0x14bc3cfc5fd0ad5 0xa4c28c85868f43 0xae419747a38a86 0x181630285028f4b) (w 0x1a3e34780410d85 0x69c3d3c51f0aa5 0x105c36b47a98aee 0x10434847ab881a))) (q (q (w 0x10434647ad8d8a 0x1a363d6840b0d82 0x1ebe37d84090dd9 0x15d42aec6010ab9) (w 0x1ece29085608f63 0x14c42d2c5f70b49 0x168630085a08f6b 0x86a298c51d0a61)) (q (w 0x181a3d9c5350f66 0x154e28185530bce 0x148c2ab47b7834e 0x1ee609d82268aaf) (w 0x14d21f8c3f10539 0x17ec29d45218a42 0x6ca29ac1110aca 0x15fc149453b8082))))) (q (q (q (q (w 0x1eee385811e8acb 0x146608885190a85 0x7e614981f90b0e 0x150e20c840b0cd5) (w 0x16ea3dec455098d 0x1e6c14347bf8e96 0x1f0e1b583a08f83 0x3623e2c1770929)) (q (w 0x10fc24847c78082 0x1f2e05280d28f93 0x16ec2cac6010b29 0x1f3e2fe85ae8f9b) (w 0x10fc26545a38b46 0x1f4e15983328fa3 0x11aa2a8c5510abd 0x4ec0db455f8276))) (q (q (w 0x1f5e132865a8fab 0x140c143872f0bfd 0x1f6639d80c88e5f 0x14d638285350469) (w 0x150c36b840f0ccd 0x1bcc20786708a87 0x19d421b86728daf 0x1bdc21b86f48fb7)) (q (w 0x1bc23edc7db081e 0x1b8a337c66f081e 0x13123eec6550116 0x3223efc44f08aa) (w 0x124a3f0c1a70f0a 0x124e1788173094a 0x17923f1c1e90445 0x65c24a47e58a3e)))) (q (q (q (w 0x1ea414447e7831a 0xd541ec47a9837e 0x17b62fb85ec8fd3 0xbe23f5c30d05f5) (w 0x1fb61ea83d9061e 0x18723f7c1e904b1 0x1a3c01e812b0f52 0x8420684090d86)) (q (w 0x7ec10082588d1f 0x1fc612e86ac8f53 0x1fce36284130dc5 0x14e43fac5f90a19) (w 0x59c3fbc1110002 0x17f42f5415f82be 0x6942a7828682cf 0x143c28680008bd7))) (q (q (w 0x143e0c5817c8a1b 0x1a4a3c8c7910495 0x1b0a3fcc6b902ca 0x1fce3f98409081a) (w 0x15ba3fdc1d70499 0x4ac22e45238a46 0x110e22784428adf 0x1ff6362840b0d81)) (q (w 0x1ffe3d584c105ea 0x199228fc51f0aed 0x19aa400c40d081e 0x200640086c50836) (w 0x6ca401c75f05ea 0x147c2f2480582ee 0x18b4207863e8a3f 0x1a7c20786608bcb))))))) (q (q (q (q (q (q (w 0x2026117863e900f 0xf441f6c3ed07e1 0x1ff63d587fc87e3 0x202e054836b07b1) (w 0x1372406c06101a5 0x1ec410b480f8706 0x197a408c2850f63 0xf5232fc691081e)) (q (w 0x103c33948138152 0x179c2eb48158dea 0x1fec244856d0baf 0x15b637b86b102ca) (w 0x179e0c681910365 0x92240bc14b0365 0x17f42e9481983ae 0x206e21b84888ba7))) (q (q (w 0x69240ec523048d 0x102435847778eee 0x207e05280a30d5e 0x208637984090dd1) (w 0x163a2cec5f90b39 0x1cc31f458f8bf2 0x209605286ea9047 0x562413c2f507b1)) (q (w 0xaf2414c2d305a2 0x20ae1d283a1059e 0x172a416c36907b1 0x10c406945cb8bee) (w 0x1d6e3ad813e8bef 0xa72417c2b90669 0x10419848318702 0x20d618783d49067)))) (q (q (q (w 0xf5241bc0a501b1 0x4640e7483980ba 0x1d9e3b383a29077 0xee61da83b90539) (w 0x8ea41ec1d1044d 0xdf414e483f8226 0x1dde3bb84b29083 0x89a421c0410669)) (q (w 0x2116031875b8eb6 0x212603e884781a6 0xa4c00087f50afd 0x74e0e987f68aff) (w 0x1fd627e820709c1 0x972425c1eb044d 0x1e8c088484d83d6 0x110622784408f47))) (q (q (w 0x10a2427c2cf0575 0xa6c20147c18f82 0xd1c21644018802 0x21461b483a08807) (w 0xf54429c3870989 0xbd4197485586c6 0x20d641a83d890af 0x216620c80710189)) (q (w 0x110a42dc1eb0995 0x17f4297485d88ca 0x217e3a284288a5f 0xf24430c7cf0c05) (w 0xb942bf48638a06 0xbe41e8486585be 0x219e053825885f3 0x5560aa82d3001d))))) (q (q (q (q (w 0x15fa169c52f0b5d 0x22c1e6452f86ae 0x22406245af85c6 0x1d0e3a186fa90d3) (w 0x1322435c2b90749 0x205c0db486d810a 0x21be2838278902f 0xbac28b85730b25)) (q (w 0x128424742eb8002 0x164e0f584c68943 0x362438c07d01b1 0x1a4a439c0a500fe) (w 0x26c06a48758a0a 0x21e619e84ae90ef 0x18042dd833d0859 0x1cc22ffc5030bfe))) (q (q (w 0x180c28146018eaa 0x161e2c382928c07 0xe8243dc0810741 0x181c281487d80be) (w 0x21fe06d80d28c0f 0x182a2d3c5c10b4d 0x2206281824d0a46 0x182c2b1c57d0ac5)) (q (w 0x217a2bec503042e 0xaf41cf488381f2 0x221e15f832e910b 0x180a444c0810445) (w 0x4fc11045fd8bfa 0x222e0308222827f 0x131a446c0790189 0x160c149488f80ce)))) (q (q (q (w 0x224615d84668b07 0x1d96233876508d9 0x92c2b5c5fd0ad5 0x224e3a284268bfb) (w 0xf32126c0930499 0x161414948958126 0x132c0ff84e08b0b 0x17042d84897898a)) (q (w 0x226603c82168b63 0x92244dc2f7091d 0x21841e5456b8ad6 0x227604688618a06) (w 0x1c7a44fc2a70641 0xae41cf48a1854e 0x229614f83249147 0x1372453c22f0511))) (q (q (w 0x115426f44dd88aa 0x1e3622a878c89bf 0x12a2270c45509c1 0x114423d44a988a6) (w 0x11f6228847c88f7 0x129a255c4530955 0x115440744a788a6 0x1fd61c387f4901f)) (q (w 0xbb20b6c10902d9 0xa3417442ed851a 0x5be084816e85d3 0x133a23ac44908e9) (w 0x42c0ee44cf889a 0x76e08581da83bb 0xd6a0ecc10b03b1 0x4240b5435b851e)))))) (q (q (q (q (q (w 0x4ce083813282d7 0xac2098c1070261 0xa2c15742b18516 0x10ee086843a855f) (w 0x10f221cc10d0871 0x103c3c7443d821a 0x1a3634685428f1f 0x1562398c4150e61)) (q (w 0x1a2429a45598216 0xbae14682ea8a6b 0x57a304c68f0c11 0xa34432415f8212) (w 0xa3e147852e8d1f 0x228ac5150001 0x144400045178a2e 0x628980008a23))) (q (q (w 0x442289c5390221 0x14fc088452f8a7a 0x4462a081108a73 0x140a149c5810525) (w 0x170429545038c16 0x14f62fc85c48a57 0x149a29fc5f90b11 0x17e42a245278bf2)) (q (w 0x15162fc85488a83 0xa4a288c5fb0a21 0x17d400042938bf6 0x14be2fa852e8003) (w 0x14e22a4c5f50b05 0x16e428a45398bc2 0x16062dc85848a2b 0x145a2b3c5730acd)))) (q (q (q (w 0xa4421d45178ae6 0x10e614884388877 0x10ea148c2910879 0x111c21c443b888e) (w 0xa4622382908873 0x1fd221ec44f0889 0x1eac346444588aa 0x15ce20c888c88ab)) (q (w 0xf3c1cd80c3064d 0x181c3e785a50b2e 0x227a2c1c6030c0a 0x994142458585c6) (w 0x16e617188628b13 0x5ea2e0c0610eb5 0x171612e8259031a 0x14942ba45e180ca))) (q (q (w 0x147e28f84b28beb 0x214a2fcc5150ab5 0xdfc26545fb86fa 0x1dc28b460b898e) (w 0xa842bf468d8192 0x17d4144457f8552 0x147e28f82868f57 0x88a3aac7550189)) (q (w 0x1d8a3fac1ed00fa 0xd541ea476383a2 0x218e1cb808710a7 0xa12432c36d0749) (w 0x17d4142488d8af6 0x227e03e80d28beb 0x125c454c18f0955 0x22b603983969157))))) (q (q (q (q (w 0xe823b7c1d10edd 0x163415848399072 0xd541d048af8a2e 0x170603385c09163) (w 0x224a459c29f0749 0xa6c1df4893867a 0x22de07c8284916b 0xf2414f8355073d)) (q (w 0x1841cf48b98e3e 0xadc23348bb8746 0x22fe21f8896917b 0xaa41cc8003064d) (w 0x230e21f848e9183 0x135626a835f0989 0xc82462c4d7098d 0x145a183c3070606))) (q (q (w 0xc9419080150006 0x76610781d8918f 0x15262a485b507cd 0xc94190801505d9) (w 0x16d604f83d485db 0x232618583030905 0x174241cc3691071 0x1e6c21445d18a32)) (q (w 0x11a2466c2851197 0x962467c46d05a2 0x81c27048d189f6 0x230c187889a91a7) (w 0xa5445a48d5887e 0x235e0f7825c916b 0x236626b81e5098d 0xf5a46dc5750511)))) (q (q (q (w 0x18c11148dd80ca 0x178603385e091bf 0x882470c06d1161 0xfbc14e48e383d6) (w 0xc6445443f387e6 0x5b2454c48f092e 0x10aa2a5c52f0a96 0x239619e87458e8a)) (q (w 0xbb6176858f0ac9 0x10aa2c7c8750d29 0x4f42344695867a 0xe8c01088a490eb) (w 0xedc14e48a581b2 0x11dc23348e78776 0x22f623b88bc91d3 0x23ae23382cf1121))) (q (q (w 0x1c861c083150e41 0x128246ec8dd07a1 0x7c02a44a185e6 0x95c031825a80ab) (w 0x18142f684ba91db 0x23c60f4822691df 0x81c26f48f38102 0x13b4230822491eb)) (q (w 0x23de1b784ca89db 0x22e62ca85ad1171 0x23e618c831107a1 0xef614a829b0779) (w 0x96247dc3150539 0x79426448fd83d6 0x223c26248ff89a6 0x4fe0f5813e911f)))))))) (q (q (q (q (q (q (q (w 0x240601e80fd01a9 0x119a481c8a911b9 0xf406a49058572 0x24261bd8760920f) (w 0x5e2485c2f10539 0xae445d490d831e 0x12fc0fa84ce921f 0xeb445649118976)) (q (w 0x244e02f8258915b 0xac248ac2f51205 0x245e1cb83950016 0x242248cc2b31175) (w 0xa4c2c549098702 0xffe14b83fe9237 0x24760e181c70a31 0x20c248fc0790191))) (q (q (w 0xdb443d4831861e 0x248626884c490f7 0x248e1b780a907b1 0xcba39bc2f10e6d) (w 0xdb41d0492585e2 0x21061878840924f 0x24a61d2832d07a5 0x1222495c36507a9)) (q (w 0xdbc2da492d82d2 0x24c603088a2925f 0x24ce032805d10d5 0x1d9623382db0ec9) (w 0xa7249ac2b511d1 0xd641cb4937862e 0x24ee1ac83949273 0xe6a49ec1ef04b1)))) (q (q (q (w 0xf2a2d1c3c90b46 0x464255493f811a 0x7e24a0c4f109c2 0x51c0c3830906f2) (w 0x1a9a057c0b1015e 0x141435340b18a12 0x1cba0fcc6a9030f 0x1414354430984ca)) (q (w 0xe9419683d886f3 0x5dc12e494386d6 0x251e21f8496928b 0x2526125815b0365) (w 0x6924a5c3470855 0x23c28b494d8a9e 0x6ec0de8512929f 0xfe41fb829c8377))) (q (q (w 0x984118828487ef 0x254617887388463 0x254e12d81fd04b9 0x13124aac0a104b5) (w 0x18ca1bdc38306f6 0x5dc12d495780e2 0x256e21f837a92b3 0x2172175c01505d5)) (q (w 0x143c0db495d896e 0x4dc234450f836a 0x258607f80d492bf 0xbda4b1c0410665) (w 0x125c4b2c4910622 0x230c21f88aa92cf 0x25a60f788f69157 0x25ae0f284d3098d))))) (q (q (q (q (w 0x724b6c1370361 0x7605c80bb032a 0x2ee0458415018d 0x1be20cac121036d) (w 0x97c143496f91ce 0x25ce02e83d892e3 0xf521e9c05d07a5 0xe041ea497587da)) (q (w 0x150a4bcc29d12ef 0xf4c3af497b8102 0x25f619783d38e42 0xd4a4b9c9730741) (w 0xdac3af4353862a 0x1c841cf497f8a86 0x16424c0c76110ae 0x1741d045918a5e))) (q (q (w 0x261628286769307 0xedc37c49878cf2 0x261c20788a31313 0x25ba4c5c8010a86) (w 0x24cc416898d85de 0x1d7c4c3840f1146 0x263e40085430cde 0xa7417783d30f49)) (q (w 0x263c21e846705b6 0x21ac45189811316 0x20042a1866f0572 0x25f41d243d38ebe) (w 0x19bc4008543073e 0xe7c3af8801131a 0x261c207866f0a86 0xbbc1f886fa9147)))) (q (q (q (w 0x261c207866f07e3 0x150c40088a30566 0x260c416497d8ebe 0xa743af88031212) (w 0x200445182b312fa 0x182a4c0c66f0a86 0x11041bdc37b10fa 0x19bc4be829d1302)) (q (w 0x200445182b307a6 0x25dc1d0497d8a86 0x197a4bbc05f00c6 0x1ac4044856d0efe) (w 0x103c36b87db102a 0x15b612e8807130e 0x6d412c81b912e1 0x1ac404487fa92e3))) (q (q (w 0x484095865f12e2 0x15ec29185cb08ba 0x56c24485d90baa 0x201c16e832d0ada) (w 0x1744bd80dd07b2 0xe041f783a10caa 0x261c20786f7053e 0x1b5c4be87db102a)) (q (w 0x228c4bb85e507a6 0xf4e2a1875f1002 0xf5402e896f0741 0x103c3af866f07a6) (w 0xf4e2a1829b130e 0xf4c401890912e5 0xf4e40085430ebe 0xacc1e983f10539)))))) (q (q (q (q (q (w 0x103c33785431146 0x25fc400875f130e 0xfbe41a897887a7 0xfc61d283a1059e) (w 0x1fcc03f836b014a 0xf4c0cc804108aa 0x21cc3fe45438de2 0x1e44143456d8fe6)) (q (w 0x6e40ad82650bab 0x176606d81b5036e 0x15b61e985430ad9 0x9e22f2c22f1021) (w 0x197e0c881fd83fa 0x1841ea84fb0df5 0x36c2f281d104b2 0x29c06c863f00da))) (q (q (w 0x13ee1e985430d62 0x36427d807d03f1 0xf4c3588543014e 0x179603f83d289f7) (w 0x19be2f2881f01b1 0xf4c2a184fb0982 0xf4c2a1866e89f7 0x1b5e48980d88cdf)) (q (w 0x97c33784c1014e 0x1ac42a183d309f6 0xf4c40f80d489f7 0x23ea27dc54309f6) (w 0xb341ec83d706fa 0x19be4ba86fa859b 0x17403086f1052e 0x504089817c8def)))) (q (q (q (w 0x1bea3afc50f0efe 0x10f41ea84c909e6 0x1bdc14e82d708ce 0x18402f86f10666) (w 0x1ffc3af82ef00ba 0x13ec11e807d00fe 0x1bde1e985430ada 0x1d7c37b82b50cdd)) (q (w 0x18403f86f10ffe 0x13ec11e805d00fa 0xf642a183d30ada 0xf4c41b805d00c2) (w 0x13ac37c466f8a86 0x18c03282230742 0x13ec11e89330ebe 0x19bc26083d301b2))) (q (q (w 0xcca27dc5430ada 0x1f6e42186f78fd6 0x4123b3c7670665 0x35c4c4829d12a2) (w 0xacc1d0809709f6 0x3643788065074a 0x13042b6854307a6 0x19bc260807f0cde)) (q (w 0x21cc1e944fb87a6 0xf4c03f87ca8a87 0x20aa2b6c7fd0fe6 0xda4265466f86d6) (w 0x1fee0c087f68fd7 0x102c20685430d81 0xf522a1c7f309f6 0x1b243f9810507e6))))) (q (q (q (q (w 0xe941d082cf081a 0xec06680cf06d6 0x103436083d30a86 0x15b43f984fb0816) (w 0x1fcc05283d28a87 0x200609d82248fff 0x1b7a401c04110e1 0x204637088078a0a)) (q (w 0x10443984fb0816 0x209240ac3d30a86 0x1dfc439c22309d6 0x1941d0893300c6) (w 0x102440a840b0daa 0x150c02080d909f6 0x46402a48a387a6 0xefc11d81050536))) (q (q (w 0x88c09a84eb02aa 0x556473882480ab 0x6ac02a875f05e2 0x21c06b85d91146) (w 0x24cc03180a30d5e 0xacc19480970ca6 0x1b9c03283a1074a 0xf4c2a1804101b2)) (q (w 0x102c20488150daa 0xc5c0aa405589f6 0x5563738443091e 0x21b41c184e309c1) (w 0x11fc08a81550992 0x28c020875f0282 0x18c42182b91066 0xe842ec887300ca)))) (q (q (q (w 0x25c03180650ca6 0x28c357808701ae 0x15436a804101b2 0x102440a840b07a6) (w 0x1b5403f854309f6 0x13ec2058409102a 0x24cc069405587a6 0x13043f983d300fe)) (q (w 0x11b40a7813c82ab 0x8bc31e431788ce 0x13ee07c863c877f 0x13ec304807f01ad) (w 0x1b8c26083d3077e 0x211a27dc1551042 0x130402a83d30106 0x13ec34e454382aa))) (q (q (w 0x59437a44fb8a86 0x4ac113869e8a87 0x15d43a581a70242 0x6fc0798265050e) (w 0x25c031861f0caa 0x34c010803d103e 0x554410807f01ae 0x1a4426087f307a6)) (q (w 0x55602a84fb0812 0xf4a260c8090d3d 0x5541e980a5113e 0xbd42a186b089f7) (w 0x6940ad83d904ba 0x3dc14485750e96 0x17c030863f045e 0x13ec34f815501a6))))))) (q (q (q (q (q (q (w 0xf430f81bf0042 0x35402a869107a6 0x5541e980a507a6 0x13ee03f80d280ab) (w 0xf4c02a87fd0ffe 0x125c486848e80ab 0x176603f863a8a87 0x18261e980d1113d)) (q (w 0x1fc2348c2b908d9 0x1d2c0d2815b02ca 0xbd414486dd0aea 0x115430d83d9037e) (w 0x3e4117807f00c2 0xf401080550816 0x7e40aa80d100be 0x17641e9856d0c12))) (q (q (w 0x1561e980550816 0x1541e987cb02a9 0xcd4166833080ab 0x15405280d481a3) (w 0xc5a02ac15507a6 0x7040d141558572 0x4b409287f6859b 0x1ebc28286ea824b)) (q (w 0xf4c05287430812 0x15162a2851288ab 0xa2e145891b055d 0x8522b6c5570345) (w 0x179406c45d983ae 0x1bfa22ac45507a6 0x17962278451120a 0x21aa304c1c1114d)))) (q (q (q (w 0x186e15c882f0ece 0x1be22a7c54f0345 0x11aa373c6eb0812 0x103437846ff8572) (w 0xb441d1475f8d92 0x141436942d185b6 0x13f627e88f48ecf 0x1541e980cf0cdd)) (q (w 0x12aa3e5c7f308aa 0xadc1f747f1832e 0xdac1f7c3a50742 0x1ff615b83a28fef) (w 0x1fcc066875f0fed 0xf4c22a80cf0f96 0x97c2f5475f80aa 0x250c37345eb82b6))) (q (q (w 0x15406780cd0a0a 0x1b9e1e984550ebe 0x15406780cd1285 0x1ebc1e984550ebe) (w 0x18406c40558dce 0xfd41eb40cd814a 0x15440340cf8136 0xf4c02a86e087a7)) (q (w 0x97c3f740558816 0x15602a874287a7 0x89422ac05f0441 0x1d7e09586f28dcf) (w 0x1523d7c0610991 0x48441e47cb8a0e 0x124418884968fe7 0x201e15383248fff))))) (q (q (q (q (w 0x12d230cc33d0c31 0xd43ab48098682 0x1d7e3af869e902b 0xc8a40fc06f0fb1) (w 0x1fc412d4821867a 0x140a3f8c7ff0922 0x14542a6481d903a 0x29c12e416b82d6)) (q (w 0x20be0b888ec904b 0x20f6263860b0f19 0x11b2423c8cf0575 0x80412b4873887e) (w 0x229e03284c89147 0x23ee0a8814d0361 0x23b2482c29f08d9 0x128c248490d84e2))) (q (q (w 0x96a48dc1730947 0x228a4b7c1710bce 0xf8432d48a383f6 0x25ce05186b092e3) (w 0x11e415813b008d 0xc824bbc5090d71 0x25c27d497985c6 0x25f61b6882a92f7)) (q (w 0x41227dc0a309f5 0x29c12d497f90de 0x260e4b886ec9303 0xa3a4c4c4370d45) (w 0x259a4c5c2e505be 0x5dc24b496782ee 0xa642288890931b 0x20343f64299889e)))) (q (q (q (w 0x263e4c186fa9123 0xa72453c8a71279 0x25521a7c34f06a2 0x7cc0ec435184e6) (w 0x1d4c2cc832283b3 0x18b24aac41305c6 0x264e3308991845e 0x265620e80551105)) (q (w 0xf324cbc0f90c59 0x3c4316499985c6 0xb3c3a040f18c96 0x11e423442db85b6) (w 0x267623e88749337 0x69a4cfc11302e6 0xbd419849a18f3a 0x9d408c82769347))) (q (q (w 0x3e411787aa84eb 0x10dc3ac860684ef 0x168e1ac85a28eb3 0x1be23d5c2d708f9) (w 0x269636f8647075a 0x1b024d3c2e30e29 0x19124d4c639075a 0x132a4d5c6f5075a)) (q (w 0x1cc31649ad8882 0x54c0a781b4935f 0xa5417d87249363 0x1f8e03e87e285f7) (w 0x263a4d9c0a301b1 0x19aa4dac3db07aa 0x1e063c0861101f6 0x1a6a4dbc0350d31)))))) (q (q (q (q (q (w 0xe1c27e469b92ae 0x225620a889489fb 0x16ba49cc4111271 0x104c2c245af8826) (w 0x146e20a851a8b0b 0x1d4a48fc419123d 0x1f7c44b4957881e 0x5ae084816a8fbf)) (q (w 0x2302448c0a51121 0x41c0924897882e 0x106620c868c824b 0x22b22c1c41b0b05) (w 0x104449d468d8816 0xeee1dd8918915b 0x1a52410c40d1041 0x7bc4534695881a))) (q (q (w 0x10362068892914f 0x1f6a2dcc4130b71 0x10442d147db8082 0x224e0c784a88b47) (w 0x600085290071 0x14a630584e1098d 0x1d02460c3db07a9 0x10dc22d49198576)) (q (w 0x26e617a80d09277 0x6d224dc49b0f45 0x226a4ddc0210242 0x25c44f445388a6) (w 0x1f40f68226937b 0x270617d82be937f 0x233c23e47db8fb6 0x5e424848cf88d2)))) (q (q (q (w 0x17462e884749387 0x271630f83410d89 0x12aa4e3c1e10441 0x47a4e4c4910ffe) (w 0x211c23649cb8e0e 0x237e03e88de908f 0x12224e6c07d0f8e 0xdfc1d049cf85c6)) (q (w 0x20f60f5883c93a3 0xee225dc3590975 0x113c08f43b987f2 0x77e0ef811e93a7) (w 0x15c21bfc37f09bd 0x2841eb45398a72 0x96c13781de8ae3 0x17412e41df84ba))) (q (q (w 0x247648e858693ab 0x275e4e481930921 0x8824ecc2dd07b1 0xd5446042218276) (w 0x27760eb821693b7 0x228e45188fb13a5 0x47a47dc26d04b1 0x4ac34c49df8d92)) (q (w 0xb8c37149e18d96 0x1bc31d49e38d8a 0x1b41d049e580f2 0x198c03886ac93cf) (w 0x279434d49e98c6a 0x4ac03786428d37 0x1efe3df81a493cb 0x1e760d2879d0645))))) (q (q (q (q (w 0x1c3a2b6c56d0a05 0xfc24f5c6a70256 0x1e410c43f186d2 0x68c00987fa93db) (w 0x1e43d949ef834e 0x27c638e84b08f67 0x164a251c1750945 0x1de22c9c83d09ca)) (q (w 0x139426449f382ea 0xe0e1c1878c93eb 0x18fa3c6c1c1050d 0x39414249f781ca) (w 0x1ebc11149f9845e 0x17c3d749fb83da 0x1f8601a87e08f5f 0xc8c15382e30e19))) (q (q (w 0x7ac26449fd864a 0x8bc3d8860893ff 0x21f6033887c8f63 0x31a41fc119107d) (w 0x34a500c0930046 0x65c4764a039226 0x65e0bb84911392 0x68c0d3801302dd)) (q (w 0x6940028132940b 0x78c12c41338346 0x240984a07813a 0x11a44d888ce9413) (w 0x199e34d86669417 0x13a609d84e90dcd 0x55c22ac4551001 0x55e3c9813b119e)))) (q (q (q (w 0x1e4e04c80ff1405 0x4ce28985410265 0x127a506c03b01a9 0xf843a2449f8616) (w 0x12162eb8484941f 0x284609d807d11e1 0x1432509c36f0991 0x4dc4cd4a15811e)) (q (w 0x17d250bc43f1337 0x6d250cc40f01da 0x4840d74a1b8042 0x287603a850c835f) (w 0x24fa50fc3431239 0xdd4267493f87c2 0x15062a08512899f 0xd4e39283530661))) (q (q (w 0x2072510ca150a25 0x133c25f481d82ca 0x17cc21c84cf897a 0x288e28985190a7a) (w 0x289601780290a29 0x11d2513c15d0345 0x62425984b10592 0x1e140d24475830a)) (q (w 0xa4c2d583b28f0b 0x62c0c984948527 0xece0b282468327 0x11522d5c06d0e61) (w 0x10dc25f44558276 0x180c2e984889453 0x7b447b4a2b886e 0x28b609a86e691ef))))))))) (q (q (q (q (q (q (q (q (w 0x9e20eec5f903b9 0x17e612c825d031a 0x67c517c1b50b1d 0x28c60dc80210242) (w 0xa220eec10b03b9 0x9a20e2c22d038a 0x129424a42698a72 0x14e6153856e894b)) (q (w 0x1862519c22b0a25 0x11e42354619868e 0x28de0e581b2946b 0x26dc3304a3982e2) (w 0xe2c34d89ae936f 0x28ee1178648935f 0x6d251ec0350191 0x1cba51fc1cd026a))) (q (q (w 0xe3c1e54a418382 0x242c2474a438b62 0x1ede09587b69217 0x217c3a98a430ea9) (w 0x169c1e283969487 0xf163a9885f0eaa 0x291634a879b0ef5 0xf8e1f283e30b0d)) (q (w 0xf96019802d0a19 0x201a523c0931485 0x8924d0c12b1342 0x69c14481210452) (w 0x1b5403c869c9493 0x2ee29080ba9497 0x1d143e783010799 0x1a5a180c3df0c06)))) (q (q (q (w 0xf7c3d14a4d8126 0x293e3fc87128f47 0x1172528c1d70ad5 0xcec3a74a53854e) (w 0xd6425f4a558756 0x3d41844a5783ae 0x296e04a851494b3 0x16ba126c1650499)) (q (w 0x62c08f45af87c2 0x2976095893a8317 0x297e35c81650e25 0x298635d851b0cf1) (w 0x298e35580350cc5 0x1dda532c0e110d1 0x265a3bbc15b0932 0x1c41e2499781da))) (q (q (w 0x1c432343c5875a 0x39c070862a94cf 0xeb437040e181e2 0xcf436840f18c92) (w 0xeb43214a698856 0x29b604c825a94d7 0x18143aa85a510c5 0xbd42a1486380e2)) (q (w 0x217c1ed886294df 0x17fa431c3ad01ce 0x29843764a71934a 0x29ce23283a494c3) (w 0x29d635d80930dd9 0xae42f287650745 0x1aec0b2871494ef 0x17943b2893094f3))))) (q (q (q (q (w 0x29da498c4570572 0x11442334a7788ae 0x29f615c83a294f7 0x137640789d109b9) (w 0x1b72407c33d0c71 0xeb435649ab9356 0xb6400746ad8c6a 0x281a007c05300ae)) (q (w 0x82c4d7405384d6 0xb6620b880680af 0x24fa20bc41312f1 0x103c53244098812) (w 0x1cd602f8734881f 0x17423f0c41b0fc1 0x112c24f45d18892 0x104620889fc893f))) (q (q (w 0x74a087c10f08e9 0x106c40a41d38216 0x102e205894a8837 0x266223ac43f0989) (w 0x105450044138826 0xcfe19f82d8882b 0x187630e83e10c1d 0xb62374c2a70dd1)) (q (w 0x37432a48078682 0x20561a3862881bb 0x922498c93114ed 0x155c3b4493f8112) (w 0x22c61d388b09297 0x11724bcc3e10dd5 0xd5414f84bf0fe6 0x22223f9c3a10746)))) (q (q (q (w 0x3ac201499983d2 0x26be0b8811e81d7 0x191a4e8c9a50e9d 0x2043e1486390c6) (w 0x280607c863493fb 0x89a44fc0fd113d 0xec0824a0780ce 0x153e2a7828694cb)) (q (w 0xd1401c85270ac9 0x5dc0f4825c8073 0x29fe076866494ef 0x1fba540c3f507a9) (w 0x148c4a44a8384e6 0x1a4c1e98a409293 0x11cc23887a287a7 0x100c25a874506ee))) (q (q (w 0x14942f185bb068e 0x11cc3fc89f08f47 0x4942ef81110346 0x146c1808029144a) (w 0x189c44f86770126 0x1c1435e86890f46 0x1d4c29085250bc6 0x98413185030aae)) (q (w 0x1ae452c86591482 0x28aa2efc6930382 0x1b4417a8713149e 0xdac38b86df1142) (w 0x23741ea892f05ba 0x1c6c2ef86eb07ea 0x1d4c52c85990cb2 0xf4c35c86930382)))))) (q (q (q (q (q (w 0x23ec38d43d38e1e 0xfc51c8a3f1396 0x1a541a386d10c4e 0x14942dd83e10e8a) (w 0x1964541850a8bbf 0x177e0f4841d0bbe 0x266433b88630dbd 0x97c14282290fc6)) (q (w 0x15d42ef86eb0fde 0x24722efc3d30a4a 0x15ac1a2837103e6 0x1024142885f0602) (w 0xf8452c808d141e 0x16c4292857504ca 0xd1c01c408d8ea6 0x1a4e1fa86588073))) (q (q (w 0x200c33b83c50c8d 0x1e8e37586df07a6 0xf0c34780030735 0xb6445086950752) (w 0xcf42ff8a55054e 0x1a2437587a30da2 0x14942dd86df0e0a 0x1c3c3a985a70b32)) (q (w 0x1d6447b87168f47 0x1c4c287829f0242 0xfc4d183330882 0x1d1420583370c4e) (w 0x102e38785250b76 0xccc14f88530729 0xd1c20f8627007e 0x102c4e883db066e)))) (q (q (q (w 0x169c36f83d3083a 0x102e3d185df0ea6 0x10742058a710da1 0x217c45883ca8817) (w 0x11623d1c7530b62 0x98425c851908e6 0x17f4440835b04c6 0x54009859d079e)) (q (w 0xe42c385650516 0x172c3a985b1068a 0x10dc17540398c0a 0x1c5c1aa87f3079e) (w 0x1d3c1d3887b0742 0xc3d183dd0072 0x16c40b385cb0a36 0x181430083010a42))) (q (q (w 0x1af434487530c06 0x24c040838b0e0a 0xacc4ba871a8073 0xe4375836b074a) (w 0x1c1c18e88030cee 0x1a3a145c0810332 0xc9420382c10062 0x229414f82bd0cee)) (q (w 0xe9c1bb86eb1176 0xcf42ff869506d6 0x166414586d11056 0x20429287530b76) (w 0xf4c2ef86b90816 0x1c3c3828689083a 0x1d5403687a28517 0xd141d5874e8567))))) (q (q (q (q (w 0x1e8c041867687a7 0x1b43b142b38566 0x19dc3aa8a190ad6 0x101e35c865904ca) (w 0xacc205ca430dbd 0x19dc32c86eb07c2 0x21c051809d0152 0x9840ed42b38516)) (q (w 0xf3c2fe888106b2 0x156c28b80150026 0x1dc1ee85810b0e 0x19dc399840b0a36) (w 0x14842d88659012e 0x1d4c046830107a6 0x1c1435e86890dbe 0x76e37586b9010e))) (q (q (w 0x196413283e11199 0xf4e46f80970452 0x102e145805d1089 0x19dc20581990071) (w 0x20ac1d3831d07a6 0x82c37581db0742 0xa2c032805d0e1e 0x101a01cc2b30d72)) (q (w 0xacc01c80a5013e 0x19da01cc28b010e 0x3d40768659137a 0x12fa01cc03901b6) (w 0x28a2085c10b021a 0x299406c41db86b2 0x19c445428b81a6 0x18c03284ca8567)))) (q (q (q (w 0x3ec07c860c87a7 0x102e21b89ce880f 0x14b22c0c5fb07f9 0x39431c452d83d6) (w 0x6dc0a889ae8b3b 0xc4446e45df836a 0x19be040866e8ec7 0x1d923d1c1c1034d)) (q (w 0x204432476594f6 0x1fe60e084b08fe7 0x199a401c2b71175 0x2104454405780ae) (w 0x280a333c5fb0fbe 0x3cc3064841814e 0x1f2e3e5871a908b 0x183e07780f70c1d))) (q (q (w 0x1c6a429c07f124d 0x211431548638a0e 0x15428487ca908b 0x183e307884480ab) (w 0x1bb23e5c0550a49 0x211638a86d30826 0x16e2432c06f0c91 0x29fc362488b86aa)) (q (w 0x22a607686f4914b 0x19ca458c0ed0cd1 0x21c20948a99152 0x18f407786529177) (w 0x2336072862a8ca7 0x192248ec0f90c89 0x15442f492781f2 0x27e4037872c90bf))))))) (q (q (q (q (q (q (w 0x113c229472d80aa 0xa5414b83fc88a7 0x18fc07b861e92eb 0x222c4424407880e) (w 0x154c0d4488b8da6 0x1b8a2a9c0550256 0xc642c049d19162 0x27da2c0c8d5087e)) (q (w 0x72431249f181da 0x290e072860c9453 0x295608e844f0a51 0x22e2532c0550e89) (w 0x142438d48b980aa 0xf6c493874494e3 0x29c437d833d00aa 0x37c46649278da6))) (q (q (w 0x29ee19e86c2919b 0x1c4a53fc507124d 0x114443a4a838b72 0x18e2542c44f022e) (w 0x247437a48839106 0x1b0c2048650950f 0x1a5445c85ba8813 0x22e602a8a688ca3)) (q (w 0x38432a80df0cd5 0x278c44a866a9513 0x1f3c2df8a690dea 0xf6c02a86030ea6) (w 0x265c4fb866a912b 0x214c53f889513c7 0x1b8c45888e4912b 0x29fc42988950d86)))) (q (q (q (w 0x235244ac05507b6 0x29fc37c48b189ee 0xfee1fd86f891ab 0xffa472c5070dc5) (w 0x16fc53443ff852a 0x235402a83db0ea6 0x29a619e866493ef 0x141c02a889d0ca9)) (q (w 0x22761ed888506aa 0x22c444e850707fd 0x249c1fd8895124e 0xa0a1fdc92711ca) (w 0x214c4cb43ff8382 0x1d121fdc9f707f6 0xfea44ac05514d2 0xc5a1fdc9270a0a))) (q (q (w 0x220a44ec43f056e 0xf6c02a83a7081a 0xa221fdc8d507f6 0x14141fd48838f12) (w 0x1e242fa43fb924e 0x3bc32545f580aa 0x2212325c8cd0c5a 0x222c38a48b186da)) (q (w 0x100653884009117 0x96c12c81e5135d 0x2336040822683cb 0x1ac246ac1ef0b89) (w 0x200c1fb48e59402 0x24f21fbc707085e 0xfdc285442f813a 0x269c32843f78802))))) (q (q (q (q (w 0x14241ed86fb132e 0x1322328c6d310a6 0xdb432884e303de 0x4dc51a46518d76) (w 0xfdc1fd86508e0f 0x3e4465860887ef 0x15436286990c72 0x15419e83248ca3)) (q (w 0x70401a881e9007 0x1a7c260866b0c7e 0x19ac31f80e500aa 0xfde1fb86ec8983) (w 0xd541ed8a830da5 0xfdc22085fb0fbe 0x1bea2fdc5090dda 0x25d444583a7081a))) (q (q (w 0xf6c1fb85fb0da6 0xfec35c43f78dda 0xe602a8038881b 0x23b22fdc09911ad) (w 0x235a40fc28504be 0x5dc200842f0166 0xc3c3e240b387ee 0xe04442488b8632)) (q (w 0x2cc206488586fa 0x2a1444e86668167 0xd43d14667887e 0x163c368867713d6) (w 0x2cc33386070f4e 0xee4429805507ee 0xfe41fb84530802 0xee443d40b38802)))) (q (q (q (w 0x100405981eb14aa 0x27fa059c50b081a 0x19221bec37d070e 0x142405943878c12) (w 0x16ec47286948773 0xf6c35586b10a4a 0xfe602a83b907f6 0x35406c80b70e69)) (q (w 0x7040d2440d8132 0x17ec0ad840d0042 0x15428185570b1e 0x1a5401a87be881b) (w 0x13040e08997112a 0x22c41d38651081a 0x12540ad858f07b6 0xc6420083f91116))) (q (q (w 0x160444283fd061e 0xc3e1dc897507ee 0x21ec27584e313f5 0x2ce059830f0773) (w 0x1c8c059430f8a0e 0x3d43a243f787f6 0x15432c86f9067a 0xc3e18786d107b6)) (q (w 0xfe637c80ed0ced 0x2cc1fdc273085d 0x2182187c30f07ee 0x141418743f780aa) (w 0x15406240b38166 0x32602a80c8818b 0x10b2187c0550729 0x154214439580aa)))))) (q (q (q (q (q (w 0x31e02a80c687fb 0xf32065c0550195 0x1541e543cd80aa 0xf2602a83c88797) (w 0x109a200c0550855 0x1541cc440d80aa 0xe6e02a839a8733 0xf3a1cbc055072d)) (q (w 0x15419143cf80aa 0xc9602a83248647 0xc9a190c0550641 0x1543ca432780aa) (w 0x10a602a8756884f 0x1f02215c0550fb1 0x154201442d80aa 0x114e02a88688807))) (q (q (w 0x140a260c0550af9 0x15430244eb80aa 0x149602a86028a07 0x181a2bec0550ea5) (w 0x154463458180aa 0x180e02a88808bf7 0xc1a302c0550ea9 0x154176430780aa)) (q (w 0x181e02a891685db 0x1d62328c0550e9d 0x154477466780aa 0x9de02a82768e8b) (w 0x1e72184c0550611 0x1542b5474f80aa 0x1d4e02a881c8ad7 0x283a397c0550e5d)))) (q (q (q (w 0x154515475580aa 0x15b602a856c8eaf 0x1eda3acc055148d 0x1544d0479580aa) (w 0xc0602a83008f3b 0x29622fec0550bf9 0x1541e247b780aa 0x1efe02a8a40878b)) (q (w 0x17fa3e0c05514a1 0x15430045ff80aa 0x1f6602a8a3c8c03 0x232075c05501d5) (w 0x2ec2be405580aa 0x2ee0d9858e811b 0x198240ec5a70731 0x47a02bc69b00ae))) (q (q (w 0xe6a34dc88f09a6 0x104436e47b58f6a 0x94064441185c6 0x2186473890e8dbb) (w 0x10021a4c7a50692 0x72421347518ea2 0xec42c34025804a 0xa7c19243af875e)) (q (w 0x1e6e3cd83948763 0x8a422ac4550b1d 0x10f2434c78d050a 0x72c0d8884702e6) (w 0x7860f0888890f7 0x178c200830b0965 0x10021a1c3430b76 0xdfa440c33907be))))) (q (q (q (q (w 0x141411183a103fe 0xb46168847a83ff 0x3221bfc089018d 0x16ec1ca447b8f0a) (w 0x5140d147858e52 0x240a287fa8347 0x31c0d381a5002e 0x7dc29b85570192)) (q (w 0x1fee3e684008013 0x174238ec1650e39 0x141438c45d18292 0x4ce0d181328e33) (w 0x15ec1448009050d 0x15ec2ab8a488013 0x7fe0ff84ee910b 0x44411582610505))) (q (q (w 0x4a40ae81630a2a 0x155c0d381a50246 0x14dc27548898af6 0x22562bd84ea9117) (w 0x1e6a44ec177102d 0x6e4397479b867a 0x231e0b286029163 0xe543e6c7cd0649)) (q (w 0xb3c42b48cb867a 0x7a44ea42d585aa 0x245e3e783ce91df 0x1fb237bc6f70669) (w 0x1dfa493c0a900c2 0xd641fb497582ee 0x26be1ac83ce9343 0x27562cd8537018d)))) (q (q (q (w 0x27de0c481830495 0x236a4eac9d50645 0xd641e548db8f96 0x28ae1ac839a941f) (w 0x28d635885890ca9 0x1a7c31f87dd0e59 0x1f761ed84008e5b 0x12d451ec7cb0bc5)) (q (w 0x291e0bb881e9483 0x28da524c1c90965 0x169c2be4a3782e6 0x295603c860494a3) (w 0x16640658393064d 0x29660e088da8197 0x13aa208c4110645 0x1cac062488d911a))) (q (q (w 0x1cee39d80c68e57 0x160247fc06511fd 0xd44a64a698bae 0x6c24a6c1c10ef6) (w 0xd1c2004a7f8282 0x2a1619e83949507 0x47a545c5990af9 0xf3a546c26f04d6)) (q (w 0x2a461ac8a8f85c6 0x2a4e34e86990d4a 0x19a43398a910ce9 0xeac2c346758cca) (w 0x2a2c2c24a918752 0x2a561d683948b0b 0xa9c40ec81d0af9 0x2a66147830e952f)))))))) (q (q (q (q (q (q (q (w 0xcc419982cf1061 0xa44096845c859f 0x20c606f8588825b 0x216a395c72b0509) (w 0x238c09d80610882 0x97c2134a9b82ee 0x29a65348488953b 0x22b41cc8a4b0cd1)) (q (w 0x37e06f8658953f 0x1e4651a82650f21 0xf3a550c1d70c05 0x28840634aa386aa) (w 0x1d4115822d04c6 0x10a446d872f0a6e 0x9842894a2189d6 0x2a960618a1d0492))) (q (q (w 0x18142608a151465 0x13ac29181d3154a 0x8b4015803103a7 0xa1c1448a2104c6) (w 0xe8a510c7cb0aea 0x17843f643b18762 0x1bc30045e18152 0x2a9617a87249467)) (q (w 0x2a9e117806f0855 0x259a536c27314d9 0x73401f896d0886 0x1ec2554c89d02ee) (w 0x1ed448f47b180e6 0x208436947b580f2 0x3a40124aab8df6 0x2ab612f872e804b)))) (q (q (q (w 0x1b3436581db0d81 0x190a360c6c30d9e 0x1b3e33886f301ce 0xe5a557c3ad0c19) (w 0x140c2d2885f13b6 0x28ae1538a2a9563 0x203a00fc313003d 0x18644e2431381f2)) (q (w 0x203e0bb84908c33 0x19e24e2c33d1351 0x2ace35d865b06fe 0x174228dc88b0a35) (w 0x1ea408f42c98592 0x4ec4234ab5829a 0xeb40398398956f 0x1e6402e80d68733))) (q (q (w 0x10a433c4ab98082 0xcd418683329577 0x18143b7856a861b 0x1fce15c87f28edf) (w 0x1ebc4fd8ab5044d 0x23f4426818d03d6 0xa0a4fdc9ff00ca 0x13944fd4283912a)) (q (w 0x1cd2364c6c90da2 0x199244ac8ef031a 0x7042a7807d0b3a 0x23bc0ad8a9b0b1e) (w 0x1b24111812104be 0x1b24111873503d6 0x8e4368459d83d6 0x804477818d13be))))) (q (q (q (q (w 0x167442588e30e6a 0x1b2612f888c8b3b 0x63455a89d30f79 0x8040a681eb109a) (w 0x131c27a8592831b 0x31c33c420183d6 0x1ef614285750e52 0x27ec10184e50475)) (q (w 0x89c111814d089e 0xf4c47e414d83d6 0x7ac111814d0402 0x806030885a829b) (w 0x1dac025837d0171 0x27c4064404b809e 0xa5c27085090cf2 0x1554290804b110e))) (q (q (w 0x1db401080430352 0x4e42c7817b091a 0x1b44718a9b0242 0x56c02c807d0102) (w 0x17e444a89d311de 0x81c02e81eb09ea 0x1cd4100844f13f6 0xd34021404b829a)) (q (w 0x10fc246876d110e 0x36c55d404f82f6 0x177c01f8021003a 0x142c14b829b009e) (w 0x874272844509c2 0x81c27a85f90096 0x17403e8059112a 0x113c04089fb11de)))) (q (q (q (w 0x53403687350402 0x23f200ec1eb0b3a 0x7ac1118227031a 0x224c48684a88097) (w 0x5361178644809f 0x1fac1b48a730881 0x8060778648831b 0x1d8a101c097113d)) (q (w 0x394553421d8632 0xc66084854a8477 0x1f6a027c04f094d 0x39c1e2434d8082) (w 0xdf61c58a9e81cf 0x1521e2c1830e39 0x5dc3f8405581ea 0x9c413689d2888b))) (q (q (w 0x129e0dc8a1a889f 0x12a639289370661 0x104419286e90da9 0x139607886508823) (w 0x16ea2a5ca8b100d 0x3c41ca45558f96 0x37431f459d8716 0x8bc44640dd81c2)) (q (w 0xf2c16980c681c3 0xf2e255889a85a7 0x177e31e806f0d39 0x1b56324806f0d51) (w 0x25b22aac5551171 0x2a3a374c95f02a6 0x28cc358471d8126 0x19ac371869f0c7e)))))) (q (q (q (q (q (w 0xdb40f784ca8e4b 0x1f6e51986388ec7 0x1bb23f8c88b018d 0x1bc3024807934e) (w 0x1b4c4038aaa910f 0x22560f981dc9127 0x1b0c34c87db0d55 0x72430846658cca)) (q (w 0x1e163c280c68fb7 0x18e244fc1c90e5d 0x1f5c35d493784ee 0x277e0f78a12934f) (w 0x190a187c2a7061d 0x1e433849f180e6 0xa3417646a38d46 0x1cba146c3210606))) (q (q (w 0x5fc18c42ed8c26 0xc661248247002e 0x1de2057c2c7015d 0x141c4f1417b82f6) (w 0x1de62848676858f 0x1fcc4d649fb93c6 0x1cba3f9c1ed06da 0x126c38947db8fb6)) (q (w 0x11cc23886890d7a 0x126e25a84b30892 0x1a72065c5210195 0x1e435349ad949a) (w 0x15f4065891693ff 0x32e01a82e30a4a 0x1be248bc3411491 0xf8a509c6d10bfe)))) (q (q (q (w 0xf8e200874d0756 0x2ca200c0ef0c8d 0x3ec31340b3905a 0x3f4313482d8df2) (w 0x289c2894a1b8cb2 0x6ee115822d0376 0x154e0b1802d0aa5 0x116e0a4814508b5)) (q (w 0x289e0f6805d0f71 0xdea526c43f07a5 0x1e1c45b437b86be 0x3d431f48b78c8e) (w 0x3bc32a462b8c56 0x1ad2539c62b01f2 0x1a92547c6b7086e 0x5943ba49899312))) (q (q (w 0x242416a829c953f 0x24262a6816e85ab 0x2512553ca510735 0x1ddc24b4aab83de) (w 0x139c3b24777891e 0xb6c14e476588ce 0xfcc2da42db92b6 0x25c406495b86ca)) (q (w 0xd6404983ce901b 0x6242c882e8879f 0x272a174c44b060a 0x12ec36c43058a0a) (w 0x113422386e50e06 0x16464d786ec8977 0x19da309c61311b5 0x150a36cc64701ca))))) (q (q (q (q (w 0x141437d470385e2 0x19e453a8858956b 0x18402548598c92 0x209a42dc85b00ca) (w 0x163a55dc06100ba 0x141432d482f905e 0x25140fe8958957b 0x241e483840683fb)) (q (w 0x2afe0dc81c10175 0x2232560c1c911b5 0x45441d4ac38452 0xa7c01087b49077) (w 0xf5427987de8f6b 0xf4c1b78855098a 0x13ce55e8658898b 0x11d23cdc79b0ef5))) (q (q (w 0xc3414e47df89c6 0x2b160378646957b 0x2b1e1b6807f10d5 0x2af2564c1c90c51) (w 0x1bca2f2c2b90bca 0x3fc4de4a6b94d6 0x2b2e0808a0c957b 0x2012566c0210649)) (q (w 0x273c3434acf8042 0x191a343c109021a 0x1c5a568c72f01ee 0xcec2c347178e32) (w 0xebc42f865107ba 0x1c662be85bf1102 0x6f60de823311b5 0xb741ed87fb0645)))) (q (q (q (w 0xf42119c3d907aa 0x1ca416e85bb0fba 0x8cc04380c713aa 0x181412082168467) (w 0x1f76275856300de 0x14dc0dc8acf018d 0xc823fdc4eb0e5e 0xe4419243c38786)) (q (w 0x2b3e2ff833d13ab 0x1d520fdc1fb0f71 0x145c1d740f581ea 0x2b4e09d88f0875f) (w 0x52e0a9814b08d5 0x65c0bb885d0361 0x21760c888a288d7 0x181444682410981))) (q (q (w 0x2b5e020884695ab 0x6c4110885d04ad 0x7043b4485d8276 0x24ec256856c95b3) (w 0x105a56dc5810b9a 0x142432344179516 0x21ce439871695bb 0xeac212898b0641)) (q (w 0x16641538a970736 0xc9254bc57d0b4e 0xf2434780330552 0xeac21283a90842) (w 0xf741ef8564864b 0x1a3e192830e8843 0xe3c16c8033152d 0x169c2d8868f084a))))))) (q (q (q (q (q (q (w 0x1032019c57d0b32 0x4b44c542d98786 0x14f41f2832705c6 0xb6419d83390aca) (w 0x15f42c085bf0b9a 0x4b6153835706b2 0x18ac1abc0971419 0x36c203863f132e)) (q (w 0x15f42cc812c871f 0x18dc317838f0c62 0x18ea096c63f0c82 0x18ac09683c392f6) (w 0x4b631f80db132e 0xe3c31880330785 0x18ac320862f025a 0xce06d863f132e))) (q (q (w 0x18fc4cb897b0c55 0x9fc2fe412d81b6 0xb40b180951112 0xf7c19c840c805b) (w 0x23540f787d0812b 0x6640168a010132 0x265c32086370c5e 0xb41ab8630805b)) (q (w 0xaa41c68095051e 0x36c320862f0542 0xd6438b8355132e 0x108c00883cc805b) (w 0x2561728321064e 0xce421288971531 0x1922147c3210676 0x1914461847509e2)))) (q (q (q (w 0x25414782dd05c6 0x16642d385b1005a 0x13ac3e5857d0b76 0x18ac320862f0c66) (w 0x190c1aa84070c7e 0x18ec1ac87170066 0xc941cb402d825a 0x15f42cc85a70b62)) (q (w 0x25ec069863b00da 0x283431886410c5e 0x265c04b899701b6 0x265c31589bd005a) (w 0xb606d84070c7e 0xb431c80971201 0x101c31f89970c56 0x18f404d8900805b))) (q (q (w 0x18fc4cb862b005a 0x66c1234033880e 0x280204ac1d70bb2 0x166c0ad888904ba) (w 0xc4c0e088210e9e 0x17c03083d905ba 0x18bc43b80d30042 0x18c431986410c6e)) (q (w 0xb431e809b141a 0x265c31580db137a 0xcc31c84070c7e 0x4b63f587168067) (w 0x1baa0cdc8230d3d 0xff2147c39b06b2 0x2b72150c4030c3a 0x132c38b42a980de))))) (q (q (q (q (w 0xd5421a84b905cb 0xc962f68a228627 0x1c4c33380651165 0x192c46d435782ee) (w 0x6e44cc809d0452 0x23cc09083570366 0x28c18e801d0e2e 0x1fea1abc9330e1e)) (q (w 0xe3e33b88ed04be 0x1bdc17d8357057d 0x148406380210efe 0x174043838f0afa) (w 0x115c05186770152 0x274051867701be 0xbee52a86a6857f 0x1c3c49987b90dbe))) (q (q (w 0x27433b80df057e 0x21c02e80630146 0x1040648676857f 0x10a433b43578042) (w 0x6ca1c7c0210082 0x96c12f838f1162 0x2ab4476438f857e 0x19dc0d880e90372)) (q (w 0x205c01f86270082 0x38e07186468787 0x86c2b0852106ae 0x19dc12e81d1158a) (w 0x48401f86270082 0x4d43538817057e 0x1e436f41358786 0x29fc06f886b071e)))) (q (q (q (w 0x1f1c0c8826f0cee 0x17c03389cb0d4e 0x23b412e895303d2 0x1baa09ac135057e) (w 0x17d215fc71312aa 0x1c6c13986590802 0x974476825f03d2 0x96c13889ca86af)) (q (w 0xec06c427192a6 0xd5e0bb8356871f 0x15f429080df018d 0x19dc0438021013a) (w 0xafa06fc3570146 0x96403387ed0682 0x72456843578da2 0x28c010835704be))) (q (q (w 0xec31380df0082 0x8a410f86a686af 0x148436c8285123e 0x15f412f81ad0aea) (w 0x1b7c12c825d0f96 0x1fb4493836b00ce 0xd5c33b80210152 0x38c33b421f81be)) (q (w 0x235c38b40e38c4e 0xf361ab86d88787 0x15942dc837110bd 0x2c048850d0842) (w 0x165c2908327018e 0x15f4214833b0672 0x1af401082bf0b02 0xd5c33b86890e0a)))))) (q (q (q (q (q (w 0x1c4c10f86eb05c6 0x2e1e686d101be 0x1be210fc97d0e2d 0x234a005c00b10c6) (w 0x182c49e82bf89ea 0xdc60f783d3098e 0x1b7c4798ac50d4d 0x6b41ab867714ce)) (q (w 0x10a21e6c00b026a 0xfc1e6867701c6 0xf3601083570016 0x18421f2c0350fe1) (w 0x3a431644039486 0x274a07bc40301ee 0x136423a440384d6 0x8ac18c440d917e))) (q (q (w 0x1c5a18cc14703ae 0xda438b44238f92 0x79e0f3871686d3 0x1c5a212c4d30e2d) (w 0x132438b44b989ae 0x10fe21f8716898f 0x1c5a264c4b709bd 0x12dc21e41ef83de)) (q (w 0x2160428716887b 0x1c5a1afc35f0e2d 0xd9c38b436386c6 0xdbe1b7871686cf) (w 0x1c5a1b6c36d0e2d 0x134438b41eb83d6 0x7b60f687168997 0x1c5a221c4b70885)))) (q (q (q (w 0x212c38b44d190aa 0x135e436871689a7 0x1c5a26cc8bf0e2d 0x1d0438b44d589aa) (w 0x13c63fa871689bf 0x1c5a29ec60b0e2d 0x223c38b45659186 0x4fe09f87168b73)) (q (w 0x1c5a305c9230e2d 0x22ac38b4611925e 0x18ae4b587168c3b 0x1c5a318c4b711e9) (w 0x12dc27e463792d2 0x18ee49e871689fb 0x1c5a320c8a70e2d 0x14a438b468f907a))) (q (q (w 0x1d0648c87168a53 0x1c5a3a7c8e30e2d 0x27cc38b47c9918a 0x1fc642887168fd7) (w 0x1c5a1f8c3f10e2d 0x164c38b47f591b2 0x1ebe3d787168b27 0x1c5a3fdc9470e2d)) (q (w 0x12dc26e4823942e 0x11d623a871689bb 0x1c5a41ec8f70e2d 0x10bc38b43d387a6) (w 0x7960f28716885f 0x1c5a425c8530e2d 0x213438b485191aa 0x7fe25b81fe909b))))) (q (q (q (q (w 0x1c5a429c9f50e2d 0x12dc43d469b8d36 0x21b647f871690ab 0x1c5a43dc4b71551) (w 0x2a6c38b47d18fa2 0x225e47e8716911f 0x1c5a33ac4b70ce9 0x12dc360401d803a)) (q (w 0x12e02587168d83 0x1c5a0c6c18d0e2d 0x14b438b48a79242 0xfee1fd87168a5b) (w 0x1c5a41cc8390e2d 0x5ec38b40b38166 0x1fce3f9871682f7 0x1c5a3b1c7630e2d))) (q (q (w 0x293438b48ab93be 0xb6e16d87169167 0x12ea45fcac70e2d 0x2aac38b44bb896e) (w 0xdee1bd87169187 0x1c5a462ca270e2d 0x216c38b43b98772 0x1316262871690b7)) (q (w 0x1c5a3efc7df0e2d 0x12dc23548d5937e 0xdc61b8871688d7 0xa1a206c40d0e2d) (w 0x144c131824502fe 0x15ec116822b041e 0x152c40842458a46 0x89415986f3008e)))) (q (q (q (w 0x104010861f1002 0x11e03e81990f5a 0x1f406b80db11b5 0x1f406c88df0452) (w 0x8a43c88654844b 0x237c4b9809702b6 0x6cc06d80870146 0x8940dc80d701b2)) (q (w 0x2b0430f422580fa 0xec02384070452 0x25e437c4047844a 0x1f2c2ba8882844b) (w 0x152e1b487ec896f 0x37c1d2850508d5 0x28c06c82870372 0x13ec06d87cb0aea))) (q (q (w 0x19c476825f00fe 0x223206fc0a304ba 0x23b412f80df029a 0x1bd206fc4fb01b6) (w 0xe84218829f1006 0x16643668021074a 0x36427d87c70afa 0x37c0bb80a300fe)) (q (w 0x81405a897e829b 0x28a4397443180d2 0x534033825904be 0x13ec06d80df02ee) (w 0x28c03f80d90076 0xdb40b8843081bf 0x37c1e181ef0c76 0x1fc06c803b09f6)))))))))) (q (q (q (q (q (q (w 0x81403540df8146 0xe840348385016a 0x1ae23f889280d3 0x18c432883a709dd) (w 0x141428486190df6 0x97c44682290016 0xdb41b0806704b2 0x1a60348258816b)) (q (w 0x41432886f11519 0x23b41d380db0c32 0x10f4234895f035a 0xe842fb806903de) (w 0x36c3e380b51056 0x37c23f803b09f6 0x1a6051807f01b2 0x14242be859900d5))) (q (q (w 0x1f1c1b5800b0a0a 0x28c03f80d90042 0xe8427383568017 0x1a400580a301b2) (w 0x952005c07f01be 0x23c411481ad0d92 0x36c0fc899903d2 0x2c03f84fb01b2)) (q (w 0x2943fb400b8146 0x1ae1b587ec80d3 0x170a05ac0ef09e5 0x10b41fe81b91292) (w 0x3be117863481bf 0x12120a6c5050f11 0x292a102c581086e 0x1ad212ac06d0f72)))) (q (q (q (w 0x12c21abc6b70cce 0x1a5a164c4b30592 0xd8635b86b514ba 0x217a1a2c345143d) (w 0x3e4016438587b6 0x1ac42ff86aa805b 0x11ae0eb88c68863 0x26ba242ca511271)) (q (w 0xec0da44fb802a 0x15a2fbc137039a 0x15c232ac06d14fa 0x10fc0cb457185e6) (w 0x100620086588d9b 0x1c3a019c0f90065 0x852378c6b9153e 0x25238bc2171412))) (q (q (w 0x36c4bd409584fe 0xf4c02f83f08f23 0xd6430347ad825a 0x1fde4d8811e8c0f) (w 0x9f40ad81950429 0x140c28e88191542 0x6560eb85250f3e 0x1e7e53289c510bd)) (q (w 0x288a40cc7730879 0x1ab421848d784c6 0x26a436244318d62 0x187e557861e91b3) (w 0x10c2471c0271109 0x1e7c37d443191ca 0xd64346479f931e 0x23ce56b8a0a91e3))))) (q (q (q (q (w 0x2514536805f0515 0x28c479843d02ee 0xa2e2c785050a0e 0x9c6051850504e1) (w 0x6b436b826d1395 0x4dc28280a304e2 0x1b5a138c58f0516 0xa2e05188ed035a)) (q (w 0x236c2d183bf0d51 0x1cbc12f8867131e 0x2404028883305ba 0x36c0dc81cf0202) (w 0x2ae40f180d900da 0x1fdc0a9829f0146 0x6d4234846d08a2 0x219a028c43d0082))) (q (q (w 0x15d4147828504be 0x8642b0855d0b4e 0x78c03680db0f12 0x28c4e580d901aa) (w 0x2072080c0410d4e 0x1ea410384ef074e 0x72431143bf8bf2 0x1cbc1df80fd151a)) (q (w 0x4dc14580db04be 0x364036805f0146 0xa7c02080a31572 0x48414f810108c6) (w 0x1d0a028c051026e 0x204c1f480db09ca 0xa7437b8ab9019a 0xc3422882d7066e)))) (q (q (q (w 0x10f4028846712c6 0x28c4a940518082 0x22744eb89d30203 0x1040288177100a) (w 0x211a028ca111022 0xefe0bb82d7887a 0x142c14b84c909dd 0x52c07f884f0576)) (q (w 0x17c4e980d302a6 0x228c4a2895303fa 0x144423843d0146 0x1441df82710362) (w 0x40408f414b84e2 0x4dc0d682990203 0x52e13880510296 0x94406a80db0be9))) (q (q (w 0xa0a0a9c25f0366 0x97c0a981b90f12 0xa0e145877282a7 0x7444338905051d) (w 0x16943c486a70982 0xa0c21e88110a06 0x1b4c17186ea851f 0x21c05387130b22)) (q (w 0xefe29287cf01b2 0x20441df806d051d 0x1440a9828b0506 0x211a0a9c2710296) (w 0x1e7a141c43d00a2 0x36c145850904d6 0x28c03080d50fda 0x266c08f82831366)))))) (q (q (q (q (q (w 0x9ae0288299087a 0x9ac0bb889d0201 0x9c402881530532 0x206455b41018296) (w 0x1440a581010276 0x21fa028c58f04e2 0x45c182410180da 0x292208bc11b023a)) (q (w 0x45c385411b868e 0x4763c48a58822f 0x1bda0a5c0210669 0x234c263426b8042) (w 0xa0e17988dc84e3 0xfb2145c1170539 0x45c26c428f822e 0x47e08b811e8533))) (q (q (w 0x1c8214ec11711cd 0x45c1f94305822e 0xefe08b861a866b 0xfba068c11701a1) (w 0x45c1a743ed822e 0x77e08b81de869f 0x242a1f7c11707e1 0x45c0f243f1822e)) (q (w 0xd2608b834883cb 0x2a321f9c1170d35 0x45c1674451822e 0x62e08b818a859f) (w 0x12a226cc1170ed5 0x45c4dc44a9822e 0xb6e08b82da8ac3 0xb522c8c11712b5)))) (q (q (q (w 0x45c20642d5822e 0x168e08b8860881b 0x1eb2034c11700d1 0x45c3fb45f9822e) (w 0x186e1b787ec822f 0x1af2311c21111b5 0x65a34dc6bf0a0a 0x1ba408f46bd8a0a)) (q (w 0x1b340bb87f50946 0xdbc41344a3887e 0x10fc2fc46bf9166 0x1c2e21f883c8d9b) (w 0x2832390c8a30d1d 0x99449f476b81fa 0x243c18287a48f3f 0x13b604084ec860b))) (q (q (w 0x14dc14484a70191 0x2a453b44a78af6 0x12440d683328f5b 0x18742dc82f71282) (w 0x11f43d58295052e 0x137c0a785090a0e 0x53e21f831710e6 0x14a223ec2950c39)) (q (w 0x5e40f681190a0e 0x53c09d843f10b6 0x14f226fc50910e6 0x25042dc452983da) (w 0x142426f84230ffe 0x53e21f814f0a52 0x1fec14582b505ed 0x137e0a7843f0ffe))))) (q (q (w 0x275c0d981131339 0x7b417b832d0956 0x53c3ff87fb0846 0x10fc26f853d052e) (w 0xa2a0d9c5070a12 0xaea26fc2b505e2 0x14a6284829906da 0x10fc26f889b052a)) (w 0x137e2b28507029e 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,193138595101796550231355113478),(4,8782530966338077492384473463119886),(5,118210050777247),(7,6494010606653822582924),(14,102816619053134),(15,111611974221965),(18,355817357991657489),(22,123151812616225),(25,15033180193),(28,136354878382177),(35,1008906933590286432),(37,842273745968218226),(39,130307833036987),(40,69823362131476081516896302),(41,12550840477),(42,30226724568579882954801181),(43,117659959279639),(52,1040451924875534486),(53,1053962723758031002),(66,1139545409791606890),(70,409845160357371918),(74,6369444173129775730842979851952161),(87,25942769225122153660669548427196984680334556897306),(88,15100985398),(89,8154429267762761384050),(90,10469253145),(93,96768432914478),(98,1288047087694594070),(99,1288047087694594062),(100,1288047087694561294),(101,32342123373969347006685210),(102,120410684514446),(103,1139531115805270173),(104,986402131404865678),(110,1008893188418838559),(111,3549773284930045095102916887576602),(112,32989040082969),(113,136350046224417),(115,436899197472727065),(117,1585320401054195729),(119,102258474164279),(120,138552827191385),(122,53332421509149),(123,10604380193),(128,87421509443607),(133,203417369329699),(135,1657522581810946093),(136,14905419600110310195234),(139,1049437680969285774),(141,202317388062737),(142,136351656042528),(143,12081004712),(146,255045873673483133110347685898),(150,1017933926738837618),(152,10847144907794660253702),(153,411078048925822023393198867443441444667426),(154,1117006519592149162),(159,69520134538887693346340978),(165,113813011087375),(166,16980033593),(167,8671010169867101323378),(169,41210753635845696407498759588218298414),(170,8523413693780991590574),(171,1117019716348993711),(175,264949393987766175309473579014),(179,3416435),(181,19949416053143706691256326),(182,10994736874783114616842),(183,10994736881380184383498),(189,70729097265501268822294642),(195,16980033590),(197,98967926169768),(198,70730241089731879131857010),(201,129206173704365),(202,52895744001403356337938458),(203,1135036313881764015),(205,1008906378532282391),(209,11142090152090762821673),(215,792729753094307879),(217,8671010169867101094002),(221,7870322672225898957079418149060642),(222,25841274978329),(226,1441182120080048145),(233,1115127104275570395223909618900013957127421958),(236,1378133375638200343),(237,111829881547431942942285874),(238,34456821090472030252384262),(239,6899906535768945041562),(240,118209849516213),(242,6936818041063652671602),(243,12148170866),(245,102816619585650),(246,12282388594),(247,12550824050),(252,1490998),(253,8523229028602338467990),(254,76170997447705630625464474),(255,616564265231618840321659682931),(256,16911704093),(257,100615985537169),(258,517973337956999210),(270,15906595021),(271,1035946125620854898),(272,1040432681274720431),(274,1117015867520688157),(280,1441184319908610073),(281,542281209391555010140188172302),(285,247724369865023502),(290,71952335094390630085134960507564015639),(294,94904624852840169098043423),(298,571994192503022884788084400151),(308,247606446115881701997610811420),(309,1053962173465280527),(312,76171477175660780352585842),(314,138551150198940),(315,53330005327897),(321,129207382008013),(325,14228750536),(326,55497419007054343473973257905663180870),(327,139103053766856),(328,194621209395299),(329,247614909629780805311978291224),(332,76171477279255118197964914),(334,136903762043084),(336,106393515609144217955926048),(340,123698749366295),(343,12027664488512367419398),(344,12027736546106405347334),(345,14161477815),(351,136355885252797),(355,16979836961),(356,911156513674562002119505051682),(358,166029410254886),(359,995414828620832910),(360,1049465171444301974),(361,27808651527870649867649038),(362,1058466323519627468),(363,8634116675671562698867),(364,7140235153751439452691640003190854),(365,1058472920589369458),(370,124258908258418),(372,2211005499581924213504224828604426),(373,32039412254177977467789318),(374,95667175784480),(380,8634067138824709456076),(381,9150404763523022577690),(384,436899196801646618),(386,1040453024387555530),(387,1504253408134668358),(388,32438814507037),(390,113813212414094),(391,12618036865563303231567),(393,97863179329587),(395,1040455772025569454),(396,52174531574135881641439197620817240110),(400,1504246261309063238),(401,1504246261309063182),(402,69952956017759737380145421216997769250),(403,1504245711217672206),(410,121510733349021),(415,100949106403997718168084494),(417,1855536377958367264),(418,247617327407619541977706930210),(420,9187518998432672465041),(422,70730646931632093517963423),(423,123709286916241),(424,1139531114798727325),(425,8265136754352538648718),(427,70730646787462470421659686),(429,1522279351986061395),(431,118211795902578),(432,7261682063565781206096727329161263),(433,120410819158130),(435,14295916658),(436,120410953375858),(438,14430134386),(439,14698569842),(440,136354609979506),(444,16711598134),(445,124259244089458),(446,846816880043695580120248672326),(447,10551803340134145040398),(449,1135043461982658745),(450,121502545149984),(451,1441290422915031072),(455,788217356300238993),(458,1585320401054597152),(459,1540279456911474710),(460,12618009843414642122777),(461,1540278906820018198),(471,2028481147634192094949027329687558),(472,100953275899617767240359950),(473,11585037196439035723823),(476,136903627563122),(477,136903627759817),(478,123159866687693),(479,1040449725315334286),(481,102815746965618),(482,13429720619805338624043),(484,1558296054712647754),(485,76170997623369657875005612),(486,136351992635535),(487,104576326557677776622018591),(489,15167873138),(497,67797767440828522424378892325744795677),(498,355810211233259546),(502,8523382168583801094294),(503,986406526230118514),(504,8707921672962383143112),(505,1121520563573293170),(507,50583642456090),(508,136354475524129),(509,139100771557490),(510,1585320401323098144),(511,175925887434799),(512,16644276257),(513,8375673092609590755485),(515,15033565217),(516,856720401243413320762238025787),(517,109412029908202684592807978),(518,76171477279255118063509618),(519,10551974491763392094230),(520,827014676889565655717609332750),(521,12765628834750780792858),(522,86441553675605619815735313),(523,481935193277063238),(524,8296213655892576140887563882840074),(525,355810211233259542),(528,117269494288334069109948482),(529,1062978720179241074),(530,136905640812658),(531,2213825479221526577166),(532,17594266599438),(533,2066251526631850164238),(534,3579082729847909646368),(535,103366643654770),(536,1008923978101112890),(540,194620672491619),(541,194621209362531),(542,15705333875),(543,129208120270962),(544,15705358563),(545,15436898419),(546,9298217483319410811034),(551,1139535512979595432),(552,103916399558813),(553,10551803340134145040406),(554,127005942538286),(557,1612345298024603689),(565,4243233054552609906714),(570,1099007517198532722),(573,14508844018487257410486286),(574,9298217486069196726386),(578,517963990832963606),(585,8670987641972487217325),(589,7464540823129261119710281981100076),(591,32947139713123221101887532),(592,1139539913509396685),(593,1058472918575865970),(594,1058458625931321514),(595,130872677081337733121826838),(596,1067469673812541582),(597,138554371571884),(603,136351656050720),(604,139104664068210),(605,1666451723256750181),(608,30790016974870),(609,120960977617055),(610,136354610241650),(611,134154512908402),(612,1135041810500321395),(613,136905641074802),(615,13726043985930529177650),(616,1017933926604423282),(617,842273746773524594),(618,1139534964968824946),(619,9334998371030180708458),(620,116562259992721),(622,9150688560678224183411),(623,71335294367432988409102450),(624,1135043461982617780),(626,1135024760351752224),(628,1121524415823536303),(629,432),(630,75264229494205337833234615),(632,101167351980146),(633,1277980),(637,104576326557677773400432651),(638,134705007009907),(641,420),(646,1751936541212622854),(647,1053944579131490446),(648,1769950939722104838),(649,14315123789751604543522),(650,1823994135250550790),(651,1842008533760032774),(652,15089887040847405711394),(653,409860003831472142),(654,3449143),(655,486432744248049696),(656,3514655),(657,3547451),(658,416),(659,3186959),(660,5111749121762453148018298173579378),(661,3514653),(662,8523287577596651708530),(663,14647165183078376472610),(664,2547999),(666,74955503988154381854113816),(667,3547423),(668,108202661326189092844003375),(669,932341891634380959),(670,124259109585010),(671,3187015),(672,10884029392041627942946),(673,1058470170803519662),(674,11031603344631304355874),(676,247616118703174372530829410332),(677,8634062633025789968498),(679,2213825487468602114080),(680,2548015),(681,3800385095994014294027),(682,1117005963795857440),(683,3547439),(684,34458075451054643992690728),(686,3383607),(687,1044962120432017583),(688,1058466322848104590),(689,3547447),(690,1062978720179503218),(691,3350841),(692,3383611),(693,32989308665882),(694,26391433527334),(695,13208332681418425950255),(696,8670960626971792859293),(697,10551929453568162258970),(701,3547457),(702,428),(703,2028456387322359838346025126608906),(704,424),(705,27506272499040244306853919),(706,3948067152569081397327),(707,15052993570294320398402),(708,1441184320109936669),(711,1425454),(712,120410819068061),(713,9298176929482153582706),(714,3383631),(715,3481935),(716,3514703),(718,12987642788329774776352),(720,3383639),(721,1121523315238363340),(722,3449175),(723,3514711),(725,10552217703737335218207),(726,3383643),(727,104576031436796394391986205),(728,3514715),(730,120960977617053),(732,16376414322),(735,3514721),(736,126457998663854),(738,1053945129088696474),(741,3449191),(742,3481959),(744,31738066224965565326655522),(745,3416427),(746,2213875027614258954266),(747,3481963),(748,11437499272096421175334),(751,981884780364947479),(752,1053962723153895598),(754,69823399137573463825432678),(755,103915594293390),(757,6973639401789924311054),(758,3449203),(762,136351656149024),(763,1040427732532715665),(764,124259512541298),(765,1012735900393213761054998544407),(766,32989308600346),(767,53332220174368),(768,409860003831472150),(769,32438948806682),(770,17594266632214),(771,6937391256114866212516770131591240),(772,1441182120482701337),(773,120410080764018),(775,10470162465),(776,120960977182834),(777,95667175751712),(780,123159127916625),(781,1053962723153625202),(782,9298217486069330952306),(783,1008885487341592592),(785,247724370401951767),(789,1121520564580032626),(792,1135041810500395123),(795,124259512311922),(797,103366643630194),(800,134153036587122),(805,10604478497),(808,53332220182560),(809,119857237147681),(810,8523368653384993456151),(815,1135011021960126620),(818,65894058065325255209631776),(819,517972787932479526),(823,1035948325248549047),(826,7018293144695921463842028973703194),(835,1630431714076123171),(838,12618009843415447429145),(839,76171477238698530483658866),(840,1040455773166624934),(841,1139547059999432732),(842,1585320401323024416),(845,67),(849,8486322015906839584791),(854,963872581348958266),(862,1121525514999652527),(863,1058472920723611762),(864,7505070978810781986970028349177906),(868,12684034080),(870,1058472920723677298),(871,1035951070201561121),(874,138550679166999),(875,846779544954421390),(876,16644292641),(878,10551893412126692392977),(883,12349530278),(884,1040455770481967273),(888,747790745615525795312550936623),(891,1053962173465280654),(895,1044962121573064870),(897,8670987641972487307438),(899,1121523314097250473),(901,1058472920723415154),(907,767611684168065468537604784168),(908,1010189298781438891347935494169),(910,104576031409769848825667615),(911,1504255607157899334),(912,5111781294903814681997194361651314),(913,16980066362),(914,67707889516604968001077280),(915,16644177969),(916,3383583),(917,2213861508018545573910),(918,554663030772336817597560651807),(919,4026925088),(920,10551947470165694996502),(921,86447346669393529881239574),(922,12617998487),(923,1058459725644046478),(924,932357836364963985),(925,2066251526631850197006),(926,102816283074587),(927,8264979067335235330075),(928,71032952232058840738758770),(929,1835104),(930,63779392733266),(931,981834202628743191),(932,16980574304),(933,3383599),(934,1585320401054597151),(935,842274297670320242),(936,1292586425543950368),(937,481918149437308975),(938,436899197002973213),(939,517972787932512298),(940,29319845736439718850330655),(941,1035928531555958934),(942,10738720910),(943,8486511180284925698087),(944,1058466873409683663),(945,124259243876466),(946,127008761389254),(947,16711794766),(948,11142315338119512449038),(949,788217356501598353),(950,1035945575932575886),(951,55617339480852335115362330),(952,269902968788123804504984715298),(953,1058448728514674830),(954,11142297321521979711530),(955,71032730740451889146880014),(956,15100788766),(957,175925618925600),(958,16980426854),(959,1035927981598785678),(960,123155906691105),(961,8486434619096563007647),(962,29319698112917294823981070),(963,16643465271),(964,16644489273),(965,968374535870169230),(966,175925887361056),(967,10551974489564368805902),(968,118208171581473),(969,1013413282802032797),(970,463901001410535438),(971,1139513522008596634),(972,932341340871843994),(973,3579064710501329395744),(974,255041945181199821217651351566),(975,1414162721943052317),(976,2580767),(977,166029410222094),(978,1040449725382910154),(979,3481903),(980,102816753819802),(982,1058466321506164911),(983,16375799922),(984,3209981194295912431641),(985,10588822941716789379103),(986,60149335686491133622616095),(987,53330273763357),(988,1040432131183337622),(989,138550546104488),(990,76168156077095696340303886),(991,4026916896),(992,517946946456313882),(993,120411020517526),(994,1062978718233223343),(995,932341340804694166),(996,1139534962686836850),(997,413),(998,1589814654229069838),(999,3416411),(1000,1058472920119394418),(1001,968388282987126926),(1002,1040432130981970062),(1003,138548934582331),(1004,10551893420373096783894),(1005,711647909988532254),(1006,18438295717155610491609113),(1007,9187537021627946123378),(1008,23878056036510077672480790),(1009,102816686727327),(1010,3481969),(1011,129206173802669),(1012,120410080493651),(1013,8670816494190054449266),(1014,1053962723422486682),(1015,103366643867802),(1016,986407080079573106),(1017,1053960524197716082),(1020,202317388120111),(1021,1058472919582457970),(1022,1040450275608436886),(1024,1040432681274695830),(1025,1504255607157866510),(1026,1058448728581857422),(1027,1135035763588194379),(1028,1657381842778980369),(1029,120410953302203),(1030,116009215451293),(1031,1062978719843836079),(1032,1753174),(1034,138548129570897),(1035,96218677321870),(1037,13355960682153647882282),(1038,48384350666774),(1039,1441254696504721440),(1040,1504255607157899278),(1041,9187537021625127215218),(1042,986391134678106271),(1043,1058466323049865370),(1044,7416487435123968778406),(1045,1035946125889749142),(1046,136354475409441),(1047,103366643785774),(1048,1441184320109928477),(1050,120410617782426),(1051,120407194779790),(1052,990912329042026610),(1053,12148154512),(1054,124259512279154),(1055,16644513965),(1056,986391685037818015),(1057,932356186829086879),(1058,104581381609640746623402010),(1060,1035928531287408799),(1061,118761685508210),(1062,842273747041992818),(1064,1053945128820097138),(1065,1121511768352768114),(1066,571992983282041853086264336499),(1067,1058466322915647686),(1068,86447494243346119557570592),(1069,124257364795506),(1070,69823841746828046554751146),(1071,53332488683552),(1073,2031841),(1074,138542156341271),(1075,986391685037965471),(1076,1441278886632980512),(1077,1040449725517127830),(1078,1121499123700424818),(1079,1013413832088191132),(1080,100615985512590),(1082,8560329705972183711912),(1083,986376289995956366),(1084,1657384043480358991),(1085,71032435525044950306791539),(1086,14497276083),(1087,87421510402081),(1088,12986944727088460570656),(1089,1441288232414609440),(1090,130872972157180921396854798),(1091,247715573772009497),(1092,8782530966338483356790589680271374),(1093,287),(1094,4026990624),(1095,56524071293057989585592434),(1096,1053962723153674399),(1097,100954604150800158440407054),(1098,34456821090474779031453702),(1099,846779546565034098),(1100,11437373169657520209951),(1101,8707921672962785788108),(1102,1058448728514699406),(1103,4026794001),(1104,12322888965331752706122),(1105,8375664084311025746090),(1106,1008919576832491553),(1107,1121520566325100658),(1108,1053965468711075873),(1109,134155116961906),(1110,12618090910408166268998),(1111,252563344724350999822212349958),(1112,11878760480),(1113,129208119681138),(1114,136354476007629),(1115,1441288226710454327),(1116,12987624833855320195104),(1117,12765845015779298992207),(1118,1121523315976626377),(1119,1040449725315407986),(1120,120410617364573),(1121,1058448728514576498),(1122,1040432130981847154),(1123,481917599077490714),(1124,1630361895557636173),(1125,3579064710502268796942),(1126,118209782366374),(1127,1117019716348870822),(1128,1139532214310420634),(1129,1135043461982617789),(1130,100616455315570),(1131,503637012845616322071954952623687146471458),(1132,1008923978100318286),(1133,3758489632),(1134,14765744330),(1135,101167351980187),(1136,118761684885527),(1137,1072111387911765720222245584913),(1138,123157785034785),(1140,1121523315976511686),(1141,8560329705974532849870),(1142,12617998506),(1143,102816619511959),(1144,103367400765086945107173401),(1145,74961924229800237919944863),(1148,130306826453197),(1149,1139513522210095258),(1153,1135036313882026186),(1155,8265073678116346609697),(1156,14905446625006609326090),(1158,139100771688618),(1159,127008090284239),(1160,13726043985930529439826),(1161,103366643630231),(1162,1135036313882026191),(1163,202317387915281),(1165,1139539913509036205),(1166,128649974784033),(1167,10551929453568162258958),(1170,1058460275534569670),(1171,1053962723153895575),(1172,544759813907237043329574289551),(1173,120960977641626),(1174,13355924648406880313355),(1176,1117019716349255887),(1177,127008023109787),(1178,1121523315976560841),(1179,927794854787211312),(1181,13208386729564038815782),(1185,8080642292014457733263),(1186,1058448728716075162),(1189,15975362285431414972430),(1190,2914837791066583990303),(1191,123615100291544634567647238),(1192,1058459725644292241),(1193,102816485294234),(1195,28723388447),(1196,1058449279075868826),(1198,124807925784691),(1199,1044962122311000233),(1200,1013397337870123150),(1202,8670987648019868508330),(1203,8670987648019868377263),(1206,1040428282691272873),(1207,842269349196808334),(1208,1134992874514653275),(1210,8671005645374336917646),(1211,15101018170),(1213,118208238706845),(1216,986391685037899935),(1217,1135026963334570077),(1218,16979836958),(1219,1294366),(1220,8634112154473641828406),(1222,1058470170803527855),(1223,1135030266030686301),(1224,86865244250142),(1225,100066161795102),(1226,53332488683545),(1229,1121523315976298665),(1231,614089292400864661346956189867),(1232,517964540790104090),(1233,1058466322915647630),(1234,136354475982937),(1235,138550948626493),(1236,963883576465236046),(1237,1053965472469172313),(1238,8043618185727237677083),(1239,12765664862997775466522),(1242,9298167934925336166493),(1243,7600878300365559554063),(1245,96768767614991),(1246,100616052662429),(1248,70730646931632093518160014),(1249,8707921672960638042284),(1250,963883576465236049),(1251,101167352160422),(1252,1135036313881641130),(1254,932346290217803935),(1255,13355924648408021327914),(1256,1008926173902356513),(1258,100948589850123809736286222),(1259,1135036313881682090),(1260,120410617364555),(1261,120406858768467),(1262,11437499272096421175318),(1264,8486430115490425069607),(1265,15033679905),(1266,8485749997727039873047),(1267,118761685925911),(1268,963872585442344983),(1269,1117019163639275559),(1270,11437373169657520111647),(1271,411077715929231053555777641852316439298054),(1272,1035883995227152407),(1275,1414190210337841178),(1276,1441184869798633497),(1277,10603470878),(1278,120411020517559),(1279,1116992768984735767),(1281,846779545021571226),(1282,747805852612901954708832616486),(1283,116010759012502),(1285,9150625516330419536014),(1286,788217906391629969),(1287,12765664863547799822362),(1289,1117015866715340832),(1290,117570471193471488694116358),(1292,53330340937759),(1293,1116981228944457744),(1294,117570471175457090184601610),(1296,2028436574840827119644608366379039),(1297,61479127544630898690383651207710572578),(1298,14942159963120948469775),(1301,103367400792108542871592982),(1302,101167352111273),(1303,96768164479022),(1304,3288653839),(1305,3357573164031870754841),(1306,96722330548270654896406560),(1307,1058442131310518414),(1308,842269349196734606),(1309,16911900727),(1310,369),(1311,824254950418817166),(1312,6979977264),(1314,3579082724899838877728),(1315,11806974655902626807840),(1317,8043744286519219970071),(1319,1117021362932006955),(1320,343),(1321,13208332681419566997542),(1323,111829881506892948957519927),(1324,3758481440),(1325,122407096840672632358789126),(1326,108203104088588605979025455),(1327,1117021362930966571),(1328,86447494243346119557120014),(1329,7600896314764337471503),(1330,53332488618016),(1331,136345280569367),(1332,58830449360938),(1333,1035951066443358295),(1335,8670987648569691291822),(1336,2064609),(1337,15033663521),(1338,1135026965347295259),(1339,1058448729051619482),(1340,1135035761440448555),(1341,981897974974726225),(1344,1139531116342124698),(1345,1585320401322639377),(1346,1585320401054588960),(1347,128657893703713),(1348,123155906789409),(1349,335),(1351,8634112156672665083962),(1352,123314123386405015691821122),(1353,7018293144695921571928420030791706),(1354,12986944724889504055321),(1358,6973085450238590894094),(1359,91277847448039477437923375),(1360,517946396431958042),(1361,1558361475654434842),(1362,1058466322848489614),(1363,47834259308566),(1366,12683968544),(1368,66194370657973198062354454),(1369,86447494099215538184257550),(1370,16711942240),(1372,113811198836895),(1373,129207314800791),(1374,123707340349597),(1375,11409670193),(1377,12415631392),(1380,16912613425),(1381,1013406134097363089),(1382,1504280895992488006),(1383,100948884998028436179181582),(1385,1040434330542137494),(1386,2176968032515577339926),(1388,1360145915297783822),(1389,34760639186070445586989094),(1390,1843224)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2539082,get4 s2539082 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2539082 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5e408f811712bd 0x14240f681e7133e 0x14f444d832d03de 0x159426f82970536) (w 0x45e0d9814f087e 0x122c283829b0c39 0x53a26fc1b3022e 0x53e26f85070a52)) (q (w 0x45c245850708f9 0x1424270447d8366 0x1c0c42d813d022a 0x16e41458507035a) (w 0x11f40a784a9087e 0x137c0d981170916 0x45423c84e0827b 0x53c1f988ce829f))) (q (q (w 0x137c09e85b908d2 0x6cc2838117031e 0x2440634117887e 0x100c0f2413d8056) (w 0x18fc443866a829f 0x72407488da831f 0x6ce1a7843281d3 0x22744b78953023d)) (q (w 0x4444a434f82ee 0x15cc48f821b13da 0x100e34d85370ac6 0x1f2c2dd88150729) (w 0x16741a3861e8867 0x10ce3e585bb0866 0x10fc3f884a105b5 0xa2c16d87fc88fb)))) (q (q (q (w 0x12861b683a08917 0x11f408b8505116a 0x11f621f84d50916 0x217c32883e114f5) (w 0xdb41bd82988917 0xd7c1d04299887e 0x12841b687de86bf 0x2214cc47d0532)) (q (w 0x69c08386230d42 0x1e9c275841b006a 0xefa1bdc69b0b02 0x67c201447d80da) (w 0x10a427588db005e 0x1c457419f80f2 0x181455383ab0022 0x1a6c1ac84850852))) (q (q (w 0x103425c84748807 0x4345298684881b 0x29ac36d4475820e 0x4f450e8420890b) (w 0x194442f85210676 0x105a19dc69b0afa 0x1a6c20f8421058a 0x128634d857e883f)) (q (w 0x15cc0108087069d 0x14c406244b9923e 0x5d447644d5842e 0x21ec02244df84de) (w 0x6643ad44e1913a 0x1d8418a89a28a53 0x1fc410f844105aa 0x194031805d025a))))) (q (q (q (q (w 0x207418f8650825b 0x199c109839a85ab 0x15843da8856862b 0xa9c1838a648a63) (w 0x151c54881310672 0xc416a85150a2e 0x106c3028429011e 0x4c634d857d0b32)) (q (w 0xf5414183650515 0x1e843cf4283866a 0xa0404a42d5881e 0xa0609d88d4812b) (w 0xe0a207c07f0531 0x131c23f83b909ae 0x212c27881ed0fe6 0x1b420d438386da))) (q (q (w 0x57e34d815e89af 0x145a278c69b0a29 0x1a6c20c45158d36 0x145e34d85488833) (w 0x143229ec69b0b0d 0x1a6c288450d8d36 0x151e34d85fa8a23 0x5aa2a4c69b129d)) (q (w 0x1a6c092416b8d36 0x159634d89ee824b 0x28722bfc69b1449 0x1a6c50a45878d36) (w 0x127e34d849e8bf7 0x296a0eec69b03b9 0x1a6c02a461d8d36 0x2634d800880ab)))) (q (q (q (w 0x74a350c69b1111 0x1a6c51041d38d36 0xa4e34d82928db7 0x23adc69b1521) (w 0x1a6c1a240018d36 0x2be34d80ae868b 0x1c621f1c69b07c5 0x1a6c21047198d36)) (q (w 0xebe34d83ae8843 0x1a6e27585630431 0x22323b0c09d1099 0x2fc06e473d8e7a) (w 0xb620e802c81bb 0x1cb220ec91b0889 0x2c0a940dd81ba 0x111612181a482a7))) (q (q (w 0x15ec2ab80c7050e 0x1cb62be84eb0a42 0x1cba0a0c1130281 0x1e421447a18e4e) (w 0x247c19b87508f57 0x15c30245318a62 0xeac1d485168ea3 0x165c532874d060e)) (q (w 0x1d363e585bb0b02 0x19223daca8b1125 0x60c0b547df81ca 0x60e17189cf0906) (w 0x6923f8c50f0b1d 0xf920dfc1bf004e 0x7426b804b010e 0x1fd62c784d78d76)))))) (q (q (q (q (q (w 0x8a40bdc6c902f5 0x1fde03e87b88d93 0x7ac3fb883f0d91 0x13aa364c68f0882) (w 0x4ec3dc806d094e 0x20fc0bd844103d6 0x1a3c11486c90cf2 0x843de417b8d76)) (q (w 0x1c8412f80870bce 0x163c0bb8257128a 0x1aec0f580bf09ae 0x12a0bdc17b0452) (w 0x19e403e84d78146 0x21320bdc6bb02f6 0xd42c7468f8146 0x31c0108805003a))) (q (q (w 0x15d4394868f0cf2 0x97c0c88087050a 0x6460ba87eb109a 0x88a347c23d0fe9) (w 0x23ba364c1eb0e6a 0x1a3c0f58223111e 0x1bb44038aa28e43 0x1ee4370818d1056)) (q (w 0x1b403885ad09a6 0x21c142872b0aea 0x64412b884d04be 0x8e43dd864902e2) (w 0x1c84114817b046e 0x1a3c0f5823d063a 0x135c33c4071803a 0x1c433c807d00e2)))) (q (q (q (w 0x19e403e804a80e3 0x196a0bdc0710fbe 0x19e40bd80990402 0x1d6a038c0710fbe) (w 0x5ee1c88547060e 0x63603e8383043d 0x9220c8c2e71259 0x18120f5c247002e)) (q (w 0x2042100c56b041e 0x276c1fe420f877e 0x15e42d085bf072e 0x143428942498aea) (w 0xb9e0768662850b 0x91a183c0ed0cf1 0x147429189dd04fa 0xff60eb850309d6))) (q (q (w 0x812269c33d0465 0x504287420595b6 0x1fc034414182fa 0x7dc16585d080d3) (w 0x16ec1438289150a 0x1bc26a417d8aea 0x7ee0fd880089af 0x2ba2d0c06d1539)) (q (w 0x299450c872f0a56 0x2be045895710be 0x28c4108873d018d 0x14ae2be85210c46) (w 0xce4191830314c9 0x5f219cc57d0b32 0x174625a84b30312 0xc9e01882ab064d))))) (q (q (q (q (w 0x1c162850d0841 0x4f41e383210646 0x1b861f2858e8d1f 0x209a390c00909d5) (w 0x131a395c36b013e 0x144a39ac1e7084a 0x58c25e850d089a 0x1cf608481d702ba)) (q (w 0x21d22a8c5510431 0x14442c547bb887e 0x162e090821a8a23 0xf6c4c7835d0711) (w 0x1ef615b828a8713 0x1bd4358894b09d5 0xb9e17386b08fd7 0x6d40db81510315))) (q (q (w 0xc1e18386fa836b 0xcc23fac9a70f81 0x1e4453947f789b2 0x36c4bd80b48f23) (w 0x131a05ac79115ba 0xfc2c747918996 0x1ff605a86d8807f 0x1ff43ffc50913c5)) (q (w 0x142436c40b5816a 0x1a6a402c9e30ffb 0x3f44bd469b845e 0x204e1178218900f) (w 0x163a390c1c10e41 0x23841fb48159572 0xc42a443f78c0a 0x85e2b182169033)))) (q (q (q (w 0x207600280070ccd 0x20ce00b801914d1 0x68a41fc1d70435 0xe442a341a3828e) (w 0x5c60b8858e8723 0x163a423c2a70909 0x22742c7484f92de 0x1c1e383858e90c3)) (q (w 0x14e410d81d10625 0x98c09943138256 0x21d6131828690e7 0x163a25cc4b90b1d) (w 0x9bc0f2434f869e 0x128c2c7414f829e 0x21ee523858e8947 0xb0c303853f0841))) (q (q (w 0x217c32885a7115a 0x26342c742c38afa 0x14fe39f86e28843 0xc044d782eb018d) (w 0x181e2be85b10a42 0x20fa18cc27b0631 0x1dc28a473f80f2 0xb0c20183010eb6)) (q (w 0x1b2e2ff86ca8587 0x1b4438982e31141 0x41c0d4483f8dd6 0x14dc06448878212) (w 0xb0c27d851a9113 0x16c434f8697135a 0x14940b3810b0afa 0x100c29f44fb86b2))))))) (q (q (q (q (q (q (w 0x42c27d80790ae6 0x149429081670976 0x13ee40883590afa 0xa1a447c5731525) (w 0x6d440048958372 0x226e14a82ba9003 0x1c3c389833d0b09 0xb622c2c6d10dd6)) (q (w 0x1c3c19e830f054e 0x1c4a16cc6d10dd6 0x1e40fc430f94d2 0x15062a08716913b) (w 0xe462cc83910eb5 0xa4614885150b91 0x7ee09d81fb1001 0x1814063806d0042))) (q (q (w 0x107a38bc57d0a42 0x1c4c19d88018b0e 0x148409e87050d4e 0xaa426a433b8afa) (w 0x1e414c881089ab 0x8423e48af80da 0xa1a23ec6010a36 0x24c38b42878af6)) (q (w 0x7ea370c0930dc2 0x1b8436848b58102 0xf9438b858e8dc3 0x1ae437086ea919f) (w 0x71c2c385128dc3 0x180413182610026 0x15ac30186db0a36 0x1c1434486a703ae)))) (q (q (q (w 0x1ae4301c6d10126 0x2c246ac6eb0dc2 0xb0c40848e18552 0x1b40108029077e) (w 0x146c30087170b1e 0xb0e049831d08ae 0x8439485ab03f5 0x24c144873b0aea)) (q (w 0x1a2416186f8877f 0x1bac35c88d50e0a 0x11f435c45ab90c6 0x235418e845709f6) (w 0x135223ec6eb0b56 0x1a9c04981d70f12 0x1bac2d5847d0d72 0x135605f86d888fb))) (q (q (w 0x9f4260447d88fa 0x12d227dc1d70f82 0x163a0bec33d02fa 0x10fc0ab45ab83f6) (w 0x1a9c457833a91ab 0x16ec30086950d12 0x1b8435c86f90f96 0xcee37586d108fa)) (q (w 0x2c2352c2a90d49 0x167c1ad88e780f2 0x1c7420983730a2a 0x146c30080310d4a) (w 0x4f434386b90126 0x15f42d884eb0a6e 0x1bac33285250ba6 0x2fc19d81170dc2))))) (q (q (q (q (w 0x7ec527433b88fa 0x7ee125802100da 0x143418085db0789 0x1a2437c82c90266) (w 0x29640fb81c10e0a 0x13ac2ab87bf04c6 0xbc01487cb0bc6 0x24c46a858f0a36)) (q (w 0x92e10584570d72 0x68c13182610ab1 0x293c434877b049a 0x15ec2ab85230b1e) (w 0x1c1438984eb0e2e 0x92c35c80930416 0x112c25841a388fa 0x218c0d1424b8892))) (q (q (w 0x4ce0b281328347 0x83a0d1c1a30dd5 0x1804010806d00f2 0x68c19d86a70a36) (w 0x1fea0d1c6eb0d72 0x4ec287420f92ca 0x89e0f68226849b 0x143a0d1c4d50345)) (q (w 0x13c42a6433b8042 0x5f2209c16d06b7 0x98c3e5817d8bc6 0x27da23ec68908ae) (w 0xc2c24f85170112 0x1a5454282cb06ee 0x15a43f285bf096a 0x147c2ba85770af2)))) (q (q (q (w 0x11fc1e0847d10d2 0x2372165c33d0e0a 0x123432c847d87ea 0x4ec38b81b10112) (w 0x6e40e0858f02ae 0xb2e35c81a30596 0xc6451182611119 0x70c0e3852302ce)) (q (w 0x1b6c27585250382 0x1c1434486a703ae 0x1ae423f84570596 0xb2e37c850b0da2) (w 0x2416e859b1041 0x1a2419e81c10eee 0x23542c780350e0a 0x74a258c2cb087e))) (q (q (w 0x70c0e3802b0062 0x5f2287c6db0852 0x1a9a28fc57510ea 0x227438286890a1e) (w 0x68c25885f91022 0x12c635c82cb087e 0x163c2acc0350e41 0x167e377868311aa)) (q (w 0x167c34f88af0a1d 0x1ae425886830dde 0x209a165c6d10596 0x4ec3dc8a0700c6) (w 0x3422cfcabb0963 0x1edc0108659013e 0xbd42c781c10e42 0x167c35c86890e0a)))))) (q (q (q (q (q (w 0x167e16581a30df2 0xf6401083550a61 0x196419a809f154a 0xc14408807905aa) (w 0x1be40eb88dd07b6 0x167c17a86b90d4e 0xb2c35f81a30596 0x1342165c8630346)) (q (w 0xcba182c43f1166 0x2372197c2b50696 0x13541654335866a 0x16ec45c86f88597) (w 0x281a1a5c3db0f96 0x75c3cf439d873a 0x167e35c86a70cb2 0x15a41bf81fb08a5))) (q (q (w 0x99443485750e52 0x6920fdc6b90112 0xd40e0851f0e96 0x1b4435c86f9149e) (w 0x115c0ab858f0d12 0x20421bfc2cb087a 0xe9c03680790f86 0x1ae43538a130a1e)) (q (w 0x114e38286890da2 0x15a6224844b10f1 0x278c0d1837f08a5 0x293c439437f817e) (w 0x163c38286890d72 0x29640e087bf03ee 0x115c10581570b1e 0xb2c21e84eb0aae)))) (q (q (q (w 0xeac158839a88a7 0x2a04558858d06aa 0x247c00280870a92 0x1c6c03c873f0ae6) (w 0x1a2437c86a70b3e 0x14742be85a70a42 0x1ae427585230a06 0x115c498881108a6)) (q (w 0xc74165843d0346 0x1605f89e306fe 0x196438d83f50c21 0x140d181fb0563) (w 0x7ee16580bf07f2 0x22413282011061 0x1a9c100c7cb0aea 0xfe435c81fb0562))) (q (q (w 0x160d18005017e 0x17520d1c24d0b1d 0x1d406441fb8382 0xdfe08382cc849b) (w 0x114e21488190c09 0x1c1434485590da1 0x1628380048ab3 0x1c6a2c6c0350da5)) (q (w 0x1a4c1eb4005800a 0x163a2eac0870112 0xe435341af835e 0x180e30186ea8bb7) (w 0x1534122877b02d9 0x4c13184f10a1a 0xe43538aa10f82 0x1ccc049851b0006))))) (q (q (q (q (w 0x2fc38286890dd6 0x14843e5857509d6 0xbaa0b6c0050afa 0xc4d083cf0606) (w 0x11fc0b686f8848b 0xac063416d8d72 0x98428985870bf6 0x70c0e38075111a)) (q (w 0x1a9c36d850f0632 0x1c1436885590072 0x15f429086b90d12 0x176a175c4eb0a46) (w 0x125c2ea815b1542 0x1ae437c82eb05ea 0x140b6847f0886 0xbae002803882db))) (q (q (w 0xc0e17586030d71 0x5a400081c503a5 0x1d42358aa102c2 0x1ccc35380930a36) (w 0x1c1434486eb0e26 0x14843e58575017e 0xc7417586b90afa 0x58637c816d0606)) (q (w 0x1c3437e86850265 0x12fc1aa85b48267 0x167c21b81d707ea 0x17b438787130d4e) (w 0x1ae427585230a06 0x584002816d05d6 0x13c20b0c71b0df2 0x31c5348003002a)))) (q (q (q (w 0x133c120823f0c0a 0x98c28c81110be6 0x17b42be852104c2 0x218c0b041698a06) (w 0xcf4347869482c3 0x1ae404986ea82db 0x1ae404482b0838b 0xa2a0e2c161038a)) (q (w 0x1d22158c4d90fa6 0x70c0e942eb8072 0xc0e36d802b038e 0xbac3538a330c8d) (w 0x1ae4002871b0dd6 0xfd6114876e85d7 0x125e51b8a3f023d 0x136601089c104d5))) (q (q (w 0x20aa2a6c8591021 0xe437c455986d2 0x1b409683ee8b3f 0x148406380210c0a) (w 0x299c302412d8afa 0x584002812d1022 0x20e2096c2eb038a 0x2a1434a83a707b6)) (q (w 0x7161fa888c82c3 0x1582175c4411079 0x15cc48f80870042 0x1c3c51586ea87eb) (w 0x4b626a812c8b6b 0x221c00444d58a0a 0xc418140098aae 0x16dc19c83e68bab)))))))) (q (q (q (q (q (q (q (w 0xf9e51e85688673 0xa222dbc33d0da5 0x29d44674289838e 0xcf435545db8da6) (w 0x4b428285da8c07 0xa2611682888bb7 0x1802126c0310499 0x1aec354861190ca)) (q (w 0x1a0428746658a0a 0x1a742ef86af0dca 0x176c09686650d86 0x78611b81e08bb7) (w 0x1aea040c081043d 0xb0415e46658a0a 0xc1d783a30526 0x4f41d383dd00da))) (q (q (w 0x2994300851b0602 0x15f419e85210ca2 0xe2c28287090d16 0xaf63b386650126) (w 0x107c155813d0a19 0x194420b8a650a42 0x1aac30186b70afa 0xb06359867d0d6a)) (q (w 0xaf609685db0579 0x128428a875b1159 0xf7400a8003048a 0xf3c300851b0602) (w 0x11fc33280930eb2 0x42c2be85b10b4e 0xebe1ac85030bda 0x1d6c36582a51159)))) (q (q (q (w 0x5400185150a7a 0x180428d830107ba 0xb040498759079e 0x17b425d810b075e) (w 0x15f428185a70b62 0x4b415e881106b2 0x141437642a58bb6 0xa9615282bd825a)) (q (w 0x17fa160c6650259 0xcf42be86010722 0x1d641ef87090d16 0x39c31c43918a0a) (w 0xb0404088110722 0xaf415285db025a 0x20455a812c8103 0x1c2434583028103))) (q (q (w 0x180428d80030d52 0x39e33285050da6 0x1b452583030761 0x143c03a83a70b32) (w 0x1b0c34e86510afa 0x39c34086e514f6 0x1c94040812d0cca 0x134a040c0bf0102)) (q (w 0x22d42c740e786d6 0x2fc073802114c6 0x1942152c0810d56 0xa9630182a50d5a) (w 0x12d438480090bd1 0x163a15ec0350382 0xcf415e82c189d2 0x8ca1c8c12d08de))))) (q (q (q (q (w 0x157c45a839d0042 0xd407342338276 0xe4419e82330b1e 0x288a073c08109aa) (w 0x904345817d038e 0x21a42b4826104c6 0xa9422b847f09aa 0x17b43e585e30aea)) (q (w 0x121a0bec8cf0a06 0x145c38a82e10616 0x15a41d483ab0486 0x14142ff88690d2a) (w 0x178c2dd85750782 0x204446780890f96 0x39c29285d302fa 0x1d9c1528081025a))) (q (q (w 0xd40d14089825a 0x1b341b484d30042 0x13a415d855e81cf 0x112400484ea82fb) (w 0xd419e81c1057a 0x13540be81a38b1e 0x20404480e7025a 0xcf43e6869481cf)) (q (w 0x5f609d83db0676 0xa7c0be836f05f1 0x68c23b82950abe 0x4b438584d501ce) (w 0x4b43b380810112 0x39e11c8a2c8113 0x5f604080890cdd 0x15f42cc8acf0851)))) (q (q (q (w 0x71e53586ca8347 0xcf42b483e30e99 0xa9c3e585e30b76 0x68c018802b0a2a) (w 0x140c2e58475038e 0x2041e0817d1022 0x135436940318112 0x151c3ad40318062)) (q (w 0xc601887428113 0x5f622c847302d1 0x17cc0988447099d 0x226422981450456) (w 0x14740eb80790e7e 0x1cba098c5030bda 0x5163e585e30ba2 0x9341818549018d))) (q (q (w 0xce20d1c57d0a42 0x1a5418181a306ee 0x1f2c2dd83e70bfe 0x15f4290824d0402) (w 0x41c09841a38d16 0x140c28e86bb0e7e 0xf040d186ba8263 0x20d1c6d30d52)) (q (w 0x13540d141c7913e 0x1ef20d1c0310102 0x8ce1d083a306ba 0x1d6a11cc3370ca1) (w 0xedc2f242418686 0x2222121c457121e 0xe5404985c30bbe 0x24743f540938f0a)))))) (q (q (q (q (q (w 0x30422242a58ed2 0x4c0c084128183 0xc3e08aa10212 0x4360868290857b) (w 0x147421489bb0435 0xf6c29842918a06 0x144415742e186aa 0x772157c07900ea)) (q (w 0xab40af41dd83e6 0xd5c23981d5040a 0x1acc09583610436 0x147435b86970d6a) (w 0x8620f9c5030b96 0x4ac017821b03ba 0x13c448441dd8022 0x31c00c8820855b))) (q (q (w 0x77406440198056 0xae29b8563018a 0xe120eec2a90c09 0x15a414642a9874e) (w 0xea419e8695054e 0x26942ff428d8756 0x584146881085f3 0x11fc3aa82250607)) (q (w 0xcf43e585e30b32 0x8962be85bf0d2a 0x43403d8313154d 0x11fc15385390aa6) (w 0x140c2e584eb0ac6 0xc2e4d28a12821b 0x15f42df89830d29 0x1041a988dc8673)))) (q (q (q (w 0xeec121433b85ea 0x192447886ec8487 0xd544ec8a6886a7 0xd5e28185ed097e) (w 0x163a0b9c1730b1d 0x664021417782ee 0x6c60d8858e8087 0x163a0bcc19902f1)) (q (w 0x4ec2c741b7836e 0xee01d858e8277 0x163a0d6c1ad0b1d 0x4dc2c740418082) (w 0x7360e6858e826f 0x163a0e5c1cb0b1d 0x124c2c741ab8356 0xda6421858e86bb))) (q (q (w 0x163a1c2c5e70b1d 0x205c2c743918e72 0x4fe0cc813e872b 0x163a1cec7c50b1d) (w 0x1dfc2c743a392a2 0xeae0cc85428753 0x55218bc199062d 0x25b42c741558332)) (q (w 0xec64b3858e875f 0x163a1efc7730b1d 0x27342c743e38f8e 0x104e3ea858e87cf) (w 0x163a1a6c34d0b1d 0x55c2c744459146 0x114e0cc89c282af 0x163a22cc8230b1d))))) (q (q (q (q (w 0x6642e044759472 0x124e0cc8848890f 0x163a250c19914dd 0x7942c744b594ee) (w 0x134e4cd858e83cb 0x214226ac1990b89 0x28342c744e98332 0x14464ac858e8a1f)) (q (w 0x163a28bc9450b1d 0x14ec2c7441d883a 0x14e642a858e8a63 0x163a29dc7990b1d) (w 0x203c2c7453d8f72 0x151e48d858e8a87 0x163a2a4c1990bc1 0x66417642218442))) (q (q (w 0x154e374858e85db 0x163a2afc1990c25 0x230c2c745c18f06 0x1746462858e8b8b) (w 0x1c0a0cbc1970b1d 0x7f42c745db8332 0x1786565858e83fb 0x163a2f2cad30b1d)) (q (w 0xf342c745e790ba 0x4d609a858e879b 0x163a1c7c38f0b1d 0x9542c745e991e6) (w 0x6560ca858e84ab 0x163a2f9ca0b0b1d 0x17dc2c740df81be 0x11e023858e8bef)))) (q (q (q (w 0x163a005c00b0b1d 0x1af42c7415382a6 0x129e253858e8c03 0x163a301c7ad0b1d) (w 0x25d42c7414f829e 0x1386270858e8c27 0x163a140c2810b1d 0x6d42c7466f8ed6)) (q (w 0x5060a0858e836b 0x163a0ccc1990f75 0xa442c7433b8676 0x125e24b858e8523) (w 0x163a073c0e70b1d 0xefc2c744b18962 0x163e05a8810877f 0x1aac15383990c69))) (q (q (w 0x18d21ccc6b50d62 0x1ac435783590d1a 0xc5c44d82f68c6b 0x283c40842f78756) (w 0x1a0639e8246862f 0x2372343c12d0ced 0x110c17a848f09ee 0x1a3e0dc8a2e89ef)) (q (w 0x158c2ec88db0242 0x1043c3869389d6 0xdc24c811a8d2f 0x4c0ad85270922) (w 0x1dd410d81bb0006 0x7043bd812b0f2a 0x15d40eb831d0d2e 0x158c2ab87cb0bc6))))))) (q (q (q (q (q (q (w 0x1bac387802d09d6 0x1ae437c86890e0a 0x110c343812d09ee 0x72401d86268923) (w 0x127a27bc8db0d26 0x2904259826308e2 0x13dc259c3190e5e 0x4745098a6506ee)) (q (w 0x1c3c382847f0416 0x178c37c86d1067a 0x1a5e27585230f96 0xb642da82df0111) (w 0xa9c16e80cf0dd6 0x1a5c2c784011142 0x15f42dd85990b4e 0x1b4438787cb067a))) (q (q (w 0x1ae437c86890e0a 0x2052044c6870922 0x236c2c481c91436 0xcc3c387cb0aea) (w 0xb6637c86b90d0e 0xc1e2811b006d 0x14bc10d85270bba 0x98c11f81630376)) (q (w 0x178c1a185570ac6 0x1e542b6822d0456 0x29643e584eb0f7e 0x1a2418e812d0382) (w 0xb644f580330e0a 0x82c35c86f90e1e 0xb6613284f28377 0x196431388071349)))) (q (q (q (w 0x11c40c4849e85bf 0x72440489170f42 0x8941bb82df0092 0x1f2c5098a650bc6) (w 0x1be4368833d08fe 0x1a1c04481bb0e1e 0x472024c6f90066 0x6e429840898416)) (q (w 0x124285418982b6 0x263c1d380de8093 0x25c052884b0fae 0x10403f83e3010e) (w 0x1c6c283804881bf 0x6ee15e80c68093 0x12f2112c5050091 0xab216fc44d088e))) (q (q (w 0x4c00181090302 0x1e543ba85d90432 0x48c51142ad8256 0x75c13185d904c2) (w 0xffc15686b50d0a 0xab41ff43c58382 0xc28642ad8382 0x144c09587950436)) (q (w 0x91c084815d1446 0x9f4116822b03d6 0x75c16f81c1078a 0x111e11286ba878b) (w 0x1d428985fb0375 0x236c56a818504c2 0xb7c27585371432 0x28ec0eb85030bda))))) (q (q (q (q (w 0x19e434586fb0512 0x89423f87cb0aea 0xbd419a4185888e 0x10451d86928377) (w 0x111c0c28225066b 0x72401d8628889b 0xddc25988db0d26 0x1b4c19e85ff0d2a)) (q (w 0xb7c22686fb0e22 0x16ec2f185230bda 0x11fc3e584eb0a06 0x61422381d7044a) (w 0xa401781d2830b 0x98c33c868b14c2 0x1f2c2ba878d0512 0xe1a0e9c4eb0a6e))) (q (q (w 0x894226c7cb0aea 0xd541e84185830a 0x65604381948923 0x1bea24fc50f080d) (w 0x61411284b38066 0x1f2c2ba83c4830b 0x13ac29185630aae 0x6121e2c5030bda)) (q (w 0x18120c2c0490a12 0x19e45308a75057a 0x204215ec4eb0a6e 0x80432d872b07ea) (w 0x80627585370cf2 0x89433c86110dd9 0x80622382250402 0x1c4436983030bfd)))) (q (q (q (w 0x178c2dd847f0df6 0xf042be85990f96 0xc0c04086788607 0x2060c282250402) (w 0x209c1eb802105c1 0x202100c2f50ac2 0x1582040c0490a12 0x8941818041014a)) (q (w 0x10ca170c081030a 0x2044279881501fa 0x1bec37680df00aa 0x894223868b0e12) (w 0x3f61708081030a 0x19244038ac904ed 0x17fc4c780f10607 0x16ec37d86d30d2a))) (q (q (w 0xb8407e83f58f96 0x52a040c081044a 0x7042b78795053e 0x3f628185cb0e22) (w 0x1424112844d0101 0x52e4f180818092 0x101c539803b10ed 0xb437642e181b6)) (q (w 0x52c170802d8df6 0x3f20a5c081044a 0x89425082f5086a 0x169c1cc40fd8296) (w 0x2042c780fd0afa 0x1c4408686d28733 0x61411280fd0732 0x3f60a580810b1e)))))) (q (q (q (q (q (w 0x3f404082250059 0x802024c0490a12 0x129a040c573010e 0x135a07ec22f00de) (w 0x1cc10b410d845e 0xd4c32485a9045e 0x52e35d81d70df6 0x176413181270a31)) (q (w 0x1c6411780e10462 0x13ac2b187cb0aea 0x75c28185ed05be 0x1922093c6ed0c92) (w 0x1f744fc418584ee 0x15d433c8649045e 0x269c07042178f96 0x124165867681c3))) (q (q (w 0x82c3c484f6844b 0xf521a9c6b9044a 0x3fc1f5809b101a 0x50c083854081ff) (w 0x236c2ec826304c2 0xb7c2758563111a 0x50e0eb85030bda 0x20b401d81950a1d)) (q (w 0xd4c11288e501b6 0xe6604b8100832b 0x86c553800d0c39 0x10e42e3839909f6) (w 0x1a24375835914ae 0x163c22b847f01fe 0x140c2f684eb0ac6 0xd4c024840103ae)))) (q (q (q (w 0x3635c8195044a 0x8b411582630649 0x1c1452c87bf0a06 0x12422b847f0d12) (w 0x3fe35c81d7001a 0x2a8413f81a10d41 0x41c43f80870ad6 0x17b403685d905be)) (q (w 0x13ac28184c10ac6 0x4a4278419583ae 0x57408081110436 0x15ac12381eb010e) (w 0x8b411585630a46 0x75c0ca84eb04fa 0x3fc35c86890e0a 0x3402482cb0cee))) (q (q (w 0x1ec094821a801b 0x5760ae828481ff 0x261a0d0c1950cf1 0x124165800d081e) (w 0x103403387c8844b 0x151c2f48137023e 0xb2c4c38225087e 0x2964112c00d0092)) (q (w 0x98c3b882c884ff 0x1efc2f183430597 0x70438286890f96 0x1be413f822d0456) (w 0x89422b847f0d72 0x45a112c5070092 0x9fe21f850b098a 0x8961128049001a))))) (q (q (q (q (w 0x141c11280330df1 0x36024800d04fe 0x75c29f810d0c7d 0x1414006410d8d62) (w 0x16ec34a8a34844b 0x8243e582290aea 0x1644369838904ea 0x8cc26d805f00b2)) (q (w 0x2d445e829d0516 0x4c43554209922a 0x9d611286630d62 0x50c345822d1445) (w 0x75c16f824704c6 0x12422b847f04ea 0x17b42758523044a 0x23a414142758a06))) (q (q (w 0x19bc30c8321053e 0x1b4c1238087134e 0x9d435d81d71542 0x47c0f8815b122a) (w 0x89402489c909a6 0x166427585231022 0x278a0f8c00d0afa 0x123c16e81f105c2)) (q (w 0x114c269811f0412 0x12400682250956 0x7c4179890283e3 0x21c3f441f1844a) (w 0x17b40eb8aa1097e 0x68c33142098a06 0x117c1cf42758d62 0x8a4266835509de)))) (q (q (q (w 0x75c4ee84bd097e 0x17b42758563086a 0x1a413a427f8a06 0x168c05a81f104fe) (w 0x3414e823300da 0x7040a240698092 0x198c17380808467 0xe3c19d40818d62)) (q (w 0x82455d8081014a 0x14dc17a849502b6 0x4c437d427589d6 0x4c611286d30cf2) (w 0x10d40ad848d0411 0x89418381308413 0x1aea098c43504ea 0x1a5437d4283844a))) (q (q (w 0xd5426183db05cf 0xa0c0eb86d3097e 0x89413a813105c2 0x17b43e585bb086a) (w 0x5e424a41318a06 0x68c33c427585ea 0xb8611283070df6 0x1b4c38f838d1509)) (q (w 0x16643e585bb0df6 0x17b40eb84bf0afa 0x8b434043218a06 0x148c0ca827d0456) (w 0x75c28185ed09d6 0x10c40eb80ff0642 0xb840bc849505ba 0x13ac2b1813104ea))))))))) (q (q (q (q (q (q (q (q (w 0x20440f88435044a 0x5e605283e28263 0x89425580690261 0x89410486ba80d3) (w 0x1a417981f1092a 0xaf2034c069043a 0xcd4098c22508fe 0x20541834195844a)) (q (w 0x18d4112819501b6 0x2044034857d0b4e 0x65600680490b46 0xd5414e89e704fd) (w 0x17b40eb8435097e 0xd6437641f18a06 0x10d425f81f11022 0x140c2f682250092))) (q (q (w 0x8941e5800d03ae 0x65411280690d76 0x8419b8092832b 0x90c3d2810d074e) (w 0x34024820b121e 0x1a409886ba8127 0xef4277410d844a 0x73c41d81510992)) (q (w 0x123c22f8465145e 0x12a412183690746 0x434178829b0082 0x1240ca8225001a) (w 0x4360ca83a3080e 0xc64345851f0df5 0x50c29185ed05be 0x1f2c27585030da6)))) (q (q (q (w 0x11fc35d813183ae 0x546112804908ae 0x5420cac225060d 0x1a4112810d005a) (w 0x1a60778a58805b 0x1efc144822b11ad 0x75c16f868b14b2 0x1f2c28185750bda)) (q (w 0x124034845708fe 0x4240ae4069844a 0x8ac116824703d6 0x3fc16f81a104fa) (w 0x140c2b185230bda 0x1aec0eb858f09d6 0x1a60348195017e 0x1a401640ef844a))) (q (q (w 0x222c040402d844a 0x27c16a865a80d3 0x1bec33c820100f2 0x14c4408806903ae) (w 0xbd425281930b46 0x5cc112800d0092 0x24c33c402d805a 0x168c49280410656)) (q (w 0x3402482b90486 0x1a6141802d044a 0xb4034814b1021 0x4c2016c0ef044a) (w 0x1a2c369833d0466 0xb422b86bb08fe 0x89437d8049044a 0x1a624c82c8805b))))) (q (q (q (q (w 0x142401682250965 0xd9c453402d801a 0xfcc1ae828a8103 0x10fc49a84590102) (w 0x24c38481d28127 0x10fc28289150506 0x3be024802d001a 0x1b12086c1a30d61)) (q (w 0x10a434186ef0baa 0x3bc08688af0346 0x3be024802d130e 0xa241a182610595) (w 0x1c240e087bf14b2 0x1f2c2f185750d16 0x11fc04986fb0506 0x124006850508ae))) (q (q (w 0x3c4542410d805a 0x1b342dd86fb0da6 0x14141fa87cb0a0a 0x3bc0168049001a) (w 0x3be0068509021a 0x20604085db0515 0x24a086c4ab08a5 0x4c621f89350102)) (q (w 0x127a0a5c9e301dd 0xb4024814b1166 0x3428480ef01b6 0x664089810c8297) (w 0xeac179828b08ee 0x43621f8505060a 0x52c086843f05ed 0x3407780b50262)))) (q (q (q (w 0x36016820b0092 0x1a1c3328505042d 0x1262828686805b 0x1aea016c9e30059) (w 0xb643e040ef8e46 0x2772086c0870136 0x21c1f1806d029a 0x82c2e0815b1542)) (q (w 0xf52098c4eb0ac6 0x17b425f8355021a 0x10dc1a581d70a06 0x3bc09887130e1e) (w 0x436282800d005a 0x4bc0e182610509 0x176446d888d020e 0x75c16f84eb0ac6))) (q (q (w 0x15d414485030bda 0xa8c20b412f8f96 0x4bc11786eb0526 0x1b44542833d0322) (w 0xdd416f87cb0b76 0x140c2f684bd097e 0x14942e988c903ae 0x15542c2870f086e)) (q (w 0x43428287130df2 0x3bc016800d0262 0x21c04d87f4821b 0x1fc4036858a8137) (w 0x4be006804107c6 0x1f2c2dd88c10d29 0x17b421b84bf06aa 0x1c4436981d70a06)))))) (q (q (q (q (q (w 0x13ac2b1812f0e2a 0x4340eb802d0136 0x43437d80ef001a 0x1040a085c08137) (w 0xb4097c00d0416 0x1c4409386d28263 0x43404d81310d16 0x26e08686fb01de)) (q (w 0x13ea086c0db1121 0x35c06a806d010e 0x1864208412781b6 0x1b0409380210076) (w 0x140c2f6857d0b32 0x205408681d7016a 0xb404d80db11ca 0x26e283802d801a))) (q (q (w 0xb604d8a710059 0x1e8c166881d02bd 0x296409584730456 0x1acc35a83610d6e) (w 0x172c27585570416 0x26e016800d0a06 0x15d4304800d0c89 0x1762086c02d0f96)) (q (w 0x1d4c0958a9f04f6 0x4343be813183ae 0x13ac2b185570136 0x7d43a2409b805a) (w 0xb341c9815f097e 0x4ac2b7847300f6 0x2a3c1b086b703e6 0x155c10586b30d6a)))) (q (q (q (w 0x140c2f685cb09d6 0xb203dc02d001a 0x26c2c7807b078a 0x21c08086a2821b) (w 0x594235813107fa 0x26c2c7807b021a 0x13ac2b185570416 0x26e35d807b805a)) (q (w 0x26c38a81310e21 0x155c2b1802d00f6 0x50a016c00d09d6 0x1c8c28284570f0e) (w 0x141c472407b805a 0x1600286768137 0x101a086c02d0a0a 0x49c28381318076))) (q (q (w 0x1ee03d809b021a 0x28ec0a1410d8d76 0x43403d802d08ae 0xb20a0c9e3021b) (w 0x160a08509000a 0xb64728131024d 0xb4284807b0e35 0xdfa002c10d000a)) (q (w 0x1414044402d8212 0x1f2c2ba8387000a 0x22604d807b800a 0x98413181230509) (w 0x11ac3a98011059a 0x155c54382a502ca 0x3fc28185ed05be 0x34275856303ae))))) (q (q (q (q (w 0x22428381c10b1e 0x142758557005a 0x239403d408980f6 0x3438a409b92ee) (w 0x40433c40ff8112 0x1d4c1fe80870182 0x1ec07f816508d6 0x75c27585570112)) (q (w 0x26c04a80050136 0x13ac2b1852300f6 0x12041914005800a 0x6fc48b80270682) (w 0xa4c0e4827680f7 0x105c40382a30c4e 0xcf444083dd0cb2 0x1bac368855500aa))) (q (q (w 0x1c3c34486f91426 0x20442fc812f0e0a 0x19dc38987cb0b76 0x14077812d0882) (w 0x7244414055801a 0x22da044c0ab1436 0x22404ac65904ca 0x15d410588150df2)) (q (w 0x3bc09686770f96 0xb742488aa68137 0xa9c45083db02f6 0x1b4441f8555067a) (w 0x1c3c34486f91426 0x166402a809b0e0a 0x1bc202ac00d0afa 0x155c389809b8382)))) (q (q (q (w 0x15602a800d09d6 0x100437c88770b09 0x341fc8131102a 0x2ae02a858f01b6) (w 0x2ac27585570135 0x1560068055150e 0x25440387271105 0x1be43e585750416)) (q (w 0x22404b80d48137 0x26c04a830b0082 0x82c3e585750df2 0xba2044c68701de) (w 0x231c18788330c3a 0x1724094820d0876 0x147c16682c90222 0x297c11582630a32))) (q (q (w 0x1c4c14487050df2 0xb40e08a590f7e 0x13ac2ba85e30aae 0x1400680890f96) (w 0x22602a845701de 0x36c4f181310eb9 0x273c37540958112 0xb7400a80cf006e)) (q (w 0x1724293843b0912 0x98413185190a26 0xeca01bc6890e0a 0x4a401b83ff041a) (w 0xb3407d87690246 0xfe420086f90382 0x148c2e9809502ca 0x13ac29285750aae))))))) (q (q (q (q (q (q (w 0x115c09680ef0f96 0x224543800500aa 0x85a01bc505001a 0x15601b80ef017e) (w 0x19e4077800501bd 0xd12044c03700aa 0x8c43468a9506e6 0x61432480f1132a)) (q (w 0x15d407780891022 0x15f42d387cb0b76 0x22601b87090d16 0x142fc83030671) (w 0x15433c800d0882 0x3c401b80890da6 0xdc04486d30bfe 0x192440380e0800b))) (q (q (w 0x147c0e4862901e2 0x19e404486d30bfe 0x3bc34587cb00aa 0x1bec0028457006e) (w 0xdc0c24005806e 0x8ea002c0050382 0x192433c830d0042 0x3645f85a30572)) (q (w 0x1601b80050df5 0x1600280370965 0x14284871b0a0e 0x18940798656800b) (w 0x198401c866a806f 0x223202ac12d000a 0x8a4358809705b2 0x1f41f183e70072)))) (q (q (q (w 0x156002805503f2 0xf8a044c0050d51 0x140fc4095812e 0x26c03e85aa8137) (w 0x15602a86870082 0x154044c5050111 0x5cc4eb80ba8157 0x2ee28281e1023e)) (q (w 0x2fe010851b0dd9 0x1bb205dc4430175 0x20443b682dd079e 0x1f3c33280bf0176) (w 0x245407385250cf2 0x2ac02a85050886 0x8dc24b81048177 0x1f406b809507ce))) (q (q (w 0x2ec02080ab0183 0x5a439740bb80aa 0x33e2418473095a 0x1bea06fc50500a9) (w 0xa7417783310472 0x2ac02a89fd074e 0x10dc38a40e181be 0x71414f817c81df)) (q (w 0x1c245308a7504d6 0x140c2e584eb0a6e 0x1c4438a80ef0d16 0x2ac06f86bb01c2) (w 0xaa449440e18176 0x21c05f836b13fa 0x10a406386fb00da 0x13ac29b80e10042))))) (q (q (q (q (w 0x38605580df0d76 0x1c4449d8437019d 0x1a2c09087150e12 0x174c28185cb0fe2) (w 0x1aec3b682dd0a4a 0x33e07080bb01be 0x18a40e4824101d5 0x1a2c20c85bb0e12)) (q (w 0x14dc063808f0f96 0x8401f86fb09d6 0x1aec0708811019e 0x23e06f867901be) (w 0x269c39781890bf9 0x20c3c58095010e 0x1f40bc40958082 0x1aec04a834c819f))) (q (q (w 0x23c06780bb0a0a 0x152047c0ab00aa 0x14dc42c40958cca 0x20443b682f509d6) (w 0x15404785050772 0x23c3f980bb8156 0x136453040e18156 0x20f407084eb0a6e)) (q (w 0x2ac28280bb0882 0x88a05dc055011e 0x7b455d836f10a6 0x2fc04a40e185d6) (w 0x2ac28280e10cf2 0x25605d8055011e 0xd3205dc0410181 0x26c06780bb0706)))) (q (q (q (w 0x23e02a808f012a 0x28bc0c5823708a9 0x25609d80e70826 0x1b44f48a0710d5) (w 0x198c30b81c90856 0x1a4427686fe8177 0x12c205fc13b121e 0xefc3a340c19576)) (q (w 0x5cc0d881b90856 0x19e4010813b023e 0x2ec05f88110182 0xfc22a8229046e) (w 0x4ec07380950042 0x37c02a808f0156 0x10f416084688177 0x2ac09d80bb017f))) (q (q (w 0x26a05dc055011e 0x23c05d8041012a 0x129c27540bb80aa 0x88429e822900da) (w 0x2ec282867903da 0x23c05580550276 0x30402087f08183 0x2ec055813b0126)) (q (w 0x35a02ac055011e 0x278c098808f80fa 0x1402a81f901b6 0x154284886300ab) (w 0x24e4e086f680ab 0x1a9a055c3670f21 0x18c29440bb800a 0x21c2031c0830f16)))))) (q (q (q (q (q (w 0xb7437589af010e 0x128403188110eda 0x1a1c2be85b10886 0x492031c0550176) (w 0x1ae4382870f02c6 0x69c0d281f70302 0xf40e0855f05da 0x13ac2ab80630042)) (q (w 0x14a2031c0550d0e 0x1a1c03e80c183da 0x18e03180bb00aa 0x18c06d84930d0d) (w 0x2582031c0550176 0xc2432c8097812e 0x15437c86b90382 0x33e04d80390d0e))) (q (q (w 0x840e08a5f0349 0x13ac2ab8063019e 0x8456c40cf80aa 0x23e06d808e81af) (w 0x23c01e89bd006d 0x23c33b403781b6 0x23e04d80cf025a 0x185c07989bd0c9d)) (q (w 0xdc047803d01ae 0x19dc275855701b6 0x4b4031809b019e 0x984439403780aa) (w 0x13ac3df8a590aae 0x2142dc403d8382 0xdc23f843f0a16 0x288c0de864680c7)))) (q (q (q (w 0x98413185ed047e 0x1a243df8503007a 0x15400286b90e0a 0xdc031847f08ae) (w 0x1a2452f803c80c7 0x15400286b90e0a 0x218c031803708ae 0x1a1c4de8400806f)) (q (w 0x1401b81f901b6 0x18e0028379006f 0xda042c505006d 0x121c1d0408f8cca) (w 0x91439b8811053a 0x8c302862900da 0x1a2c53a86ed0042 0x15f43e7852114c2))) (q (q (w 0xdc031831d0a4a 0x15422184a108fe 0x8e04780850cf2 0x23e424a815b03f5) (w 0x21c04f89a7080a 0x7b41b780ab104e 0xdc02a82f511ba 0xa741af82b0813f)) (q (w 0x18a403687370a9a 0x1bb420a87310042 0x19e42be852114c2 0x8c04f8055006e) (w 0x8e042808f00c6 0xa3c552832f0085 0x10a04fc2f511ba 0x168c12182f10692))))) (q (q (q (q (w 0xbc06186068087 0x1ac435787210806 0xc7433e86b30cc6 0xf3c31e40ab80aa) (w 0x12540de82dd0c5a 0x56c11f84991446 0x12ec016803d0592 0x1f3c0b385e30aae)) (q (w 0x1f2c275826104c6 0x1efc52c81c10a4a 0x27c22b847f000a 0x15401b80431022) (w 0x27c02188110156 0x115c23f803700aa 0x6ec559409f8046 0xcc442b8021056a))) (q (q (w 0x29942be83370a42 0xbd446e83db0df6 0x2042061c09f0046 0xdc02a80ab0086) (w 0x30c011845708fe 0x1c2416186ec8087 0x8c03186fb0d16 0x19e402180c3013e)) (q (w 0x24d40404043813e 0x1540118043087e 0x278c01b8509006e 0x15b2011c0370a12) (w 0xa43848a79024a 0x1aec39682630266 0x1efc52c855703ee 0x1540e0800509d6)))) (q (q (q (w 0x10e01180850cf2 0x92c01e850514f1 0x178c22b80050382 0x13ac2ab802d0f96) (w 0x10c047803700aa 0xdc28489e30046 0xf61b687348047 0x8a401088df10e1)) (q (w 0x13ac0e08a59110a 0x18c02a804380fa 0x26f453940558046 0x7e4284806381b6) (w 0x8c02a807d800a 0x68c34f4023806e 0xde01180050cc2 0x12401180310cf1))) (q (q (w 0x232c3684031806e 0xe841d283a7053e 0x4ec2d58a070042 0xde01180390106) (w 0xbe4024c0230da1 0xde01880bb006e 0x269c0e482030c51 0x7fc114888d11b6)) (q (w 0xb440418651074e 0x20c01b850501ce 0x1b4a02ac09b0062 0xe941d3829f1196) (w 0x25450380210742 0x141401180550276 0x26c0188083006e 0xdc28280230b6e)))))))) (q (q (q (q (q (q (q (w 0x1f2c2dd859c80ab 0x20401185b68103 0x141402a80819022 0x11c34f4055806e) (w 0x11e018800500aa 0x221401088df0f15 0x20c52c84eb0452 0x11c0e080310136)) (q (w 0xd5420486aa80ab 0x16b42df83a10d2a 0x10b42ba8579074e 0x8c4c789a70f1a) (w 0x98c29a40858382 0x5240fb86b9075a 0x29643df85ff1482 0x20440028049067a))) (q (q (w 0x23e02381c100aa 0xcf40e086890289 0x8c3b340498092 0x11cc2b38234812b) (w 0x290454a81450eb6 0x7dc1a1833d0bfe 0x178c1258a590f7e 0x25404fc1c10f96)) (q (w 0x13ac2df8557005a 0x154408808f0afa 0x11e3a18047000a 0xc4023818d0135) (w 0xc4023809b0502 0x23e01c809a80ab 0x15401b85050101 0x141bc811c806f)))) (q (q (q (w 0xe601b803900ab 0x20601180830ab1 0x18a427588e30da5 0x141404180850406) (w 0x15401c80810046 0xdc0e08031008e 0x155c016809e8073 0x142be84eb0b7e)) (q (w 0x2044047809500ab 0xfba01cc0370072 0x12401b4081814a 0x202024c03908ae) (w 0x22402440818106 0x22142cd88928113 0x2141018629004e 0x20414c80950a0a))) (q (q (w 0x1240e080890106 0xe401180370062 0x2540244023808e 0xdc011881100aa) (w 0x2ad2013c6f90047 0x218c011c0270046 0x278c011c0230a12 0xc62038022804f)) (q (w 0x29ca01bcabd0c1d 0x8c0fc86870406 0xc401cc863000a 0x140fc8687006e) (w 0x9a002c0390046 0x1403e80050a12 0xcfc32140058046 0x2ac2011c6390c1a))))) (q (q (q (q (w 0x8f40024027934a 0x15d43c4887a8063 0xd4454480050f96 0x140bb8443032e) (w 0x140bb8134806f 0x58414686de8073 0x1be401c86d10bfe 0x11fc1e083511512)) (q (w 0x1f2c2f185bb02ee 0x1c3c00285810b2e 0x182a01bc50b006e 0xda01cc00505ea) (w 0xe201bc0050c06 0x1417a84210886 0xdc22186008073 0x17140024037800a))) (q (q (w 0x1401b80a9008f 0x12612f85f4806f 0xf5a02ac1b9096d 0xd5c16e81d111a2) (w 0x1c3a03ec00514d2 0x56c054807d086e 0x1f601b8713000a 0x1c3a040c1350009)) (q (w 0x8ac39782670936 0xddc1e686a7157e 0x1b442ff8695067a 0x204279881f0df2) (w 0x15d403e83511512 0xdc3e585e30b76 0x34203ec50b000a 0x15cc48f80870042)))) (q (q (q (w 0x20443ab82dd0d52 0x24442c385ee8107 0xf4404383550c0a 0xddc53482dd07ae) (w 0x1a5400c843707b6 0x1a2c36987110bfe 0x14dc3e585bb0d52 0x17b42c0859709d6)) (q (w 0x19c3f640858a06 0x1f2044c00504ba 0x20c388408f8a0a 0x1c42041c4eb0a6e) (w 0x202c16e8a69086e 0x56c041800502b6 0x23c01b87150cf2 0x12041c08f060e))) (q (q (w 0x9b4002409583c6 0x27e0ba80048137 0x12052c1770009 0x2a400240ab83de) (w 0x28605080048153 0x12053c0a70009 0x26400240bb84a6 0x28e05180048133)) (q (w 0x1204ec09d0009 0x96c00240c384ae 0x35e12c8004819f 0x1206fc2730009) (w 0xc40b740e184ba 0x3c60b8800481df 0x12079c1e90009 0x9bc00240fb849e)))))) (q (q (q (q (q (w 0x406128800481ff 0x12082c13f0009 0xf0c0024109873a 0x48e4768004821b) (w 0x5aa092c62b0009 0x18dc00241278062 0x4b64c080048253 0x12097ca030009)) (q (w 0x190400241318762 0x4d601881d88267 0x1209fc3df0009 0x1ea40024141909e) (w 0x52e48980048287 0x120a6c1df0009 0xc450241518e9e 0x58647d800482bb))) (q (q (w 0x120b1c82f0009 0x111400241658b26 0x14e029800482cf 0x120b4c03104d1) (w 0x1fbc002416b88ea 0x5c625a800482df 0x120b9c7e30009 0x1e4c0024175885e)) (q (w 0x5e60f2800482ef 0x120bdc4d50009 0x2134002417d89d2 0x6262888004830b) (w 0x120c5c5170009 0x249c002418d883a 0x64e43680048323 0x120cac8410009)))) (q (q (q (w 0x150c002419988a2 0x68e44b80048343 0x120ddc8610009 0x21ec00241bd8a92) (w 0x13e0278004837f 0x1200ec01d0009 0x1b5c00241c5889e 0x12e0258004839f)) (q (w 0x120e9c8670009 0x14b400241d7921a 0x77e3b1800483b3 0x120f1c8ab0009) (w 0x7f40024197832e 0x7a642d800483cb 0x120f5c5e50009 0x179c00241ef86e2))) (q (q (w 0x7ce4a9800483e3 0x120fac3cd0009 0xfec00241fb904a 0x7fe31d800483fb) (w 0x12005c00b0009 0x144002415382a6 0x8062b8800480a3 0x12101c6010009)) (q (w 0x53c00242098946 0x82e3b08004829f 0x12106c6130009 0xc40cf4217869e) (w 0x87625c8004833f 0x12110c4df0009 0x1c4002422389c2 0x60e018818280e3))))) (q (q (q (q (w 0x12112c6c90009 0x14ac00242318f2e 0xae018802a800b 0xdc018c5050e29) (w 0x21433c423380fa 0x56c119808f0df6 0x11f418340838106 0x2a24367875705ba)) (q (w 0xdc0ad8083150e 0x23e1ca811e8107 0x71a119c89f0c29 0x60439741c78cfe) (w 0x4e009812702fe 0x10a2093c18f0d3d 0x1b44a1423580ae 0x840638429010e))) (q (q (w 0x8e627585370752 0x23e0f98141011d 0x15cc48f80870042 0x14dc11c88110d52) (w 0x1f4041850509d6 0x50603e85050cf2 0x49c38a80130109 0x14dc06380030a0a)) (q (w 0x224043860509d6 0x20c28281410cf2 0x1414183803700fa 0x1104094401380fa) (w 0x6ba009c013006e 0x1e448f821b0042 0x31201bc5630a6e 0x167c009407d80ae)))) (q (q (q (w 0xd1c007861e8107 0x1394408801f10be 0x6ac0d683d9136a 0x271c15986fb0206) (w 0x8dc0b0805303c2 0x3c407980a9023e 0x3e009808301ce 0x3cc00780a901c1)) (q (w 0x35a007c9e30026 0x15cc33c40138092 0x12603c8290803f 0x1aa2041c25f1161) (w 0x7e2758537003e 0x682042caad01ad 0x40e221818909f2 0xc6c1c880bd0541))) (q (q (w 0xf6c280804f0622 0x1be43e585bb10be 0x16c43e84dd074e 0x4c07d809500be) (w 0x61a009c00f0206 0x24c33b8021123e 0x13ac29b80131022 0x24a009c00f0206)) (q (w 0x2d43c0804f807e 0x3c081801300b7 0x16bc37540138102 0x1be433b86590da2) (w 0x1c4c2be85b101be 0x1a9c0248676817b 0x52c033882b1022 0x4c405e80d703a2))))))) (q (q (w 0x15400780130886 0x1b3c20589d08093 0x56c0248a87114a 0x4c09885810bae) (w 0x33a024c00f0886 0x4c0988049017a 0x4e2858443001e 0x2ba024c25f019d)) (w 0x97c06f865907c2 0x1bac0ff86890e0a 0x558cee 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,23575750736071234615853062),(2,6567288609662730231831),(4,130869909538296972857040910),(5,14429708334),(6,623997043955466818996085907504),(7,1035951074295660590),(9,614087780985137544553326075950),(12,100955857912324294663462923),(14,12281856078),(15,9297978755149052772378),(17,827013467077968994856989818894),(18,355817357991657489),(19,5030592245039798639474242897575958),(21,1072090532207275337998464704534),(22,20267261987),(24,16712024170),(25,15033180193),(27,8782719164657559062241960068907039),(28,1058472370967797806),(29,87420906364974),(30,136903627546738),(31,113809185431598),(32,113810124955694),(33,100615984635936),(35,129202951962670),(36,11409768509),(37,100615649935474),(39,70730646931632093517717550),(40,8523359626942741372974),(41,1482909),(42,626472621322710595656324227104),(43,117659959279639),(45,579425459885309053381038686241),(49,123157584535585),(52,911195501532244573910389325858),(53,1053962723758031002),(56,16912932978),(61,111233499189733038693408785),(62,86446092128651529427345434),(64,136353334771758),(65,12685025312),(66,97866870030368),(68,1053962723153756314),(70,409845160357371918),(71,93468824289326),(73,8634112174271495790734),(74,1482931),(75,123705729720462),(76,10671595675),(77,16980091061),(78,1286299),(79,15772000427),(80,14698127515),(81,1302683),(82,15771983918),(83,14698143899),(84,1794203),(85,1466482),(88,15100985398),(89,8154429267762761384050),(90,1761313),(93,12013887643),(95,75264266387669292573155374),(96,1035928529676419119),(97,12617924778),(98,1288047087694594070),(99,1288047087694594062),(100,1288047087694561294),(101,32342123373969347006685210),(102,120410684514446),(103,12617859226),(104,986402131404865678),(107,12617924762),(110,67707889498576271679389727),(112,11946770586),(113,136350046224417),(115,136901479964718),(116,3758350353),(117,1585320401054195729),(119,1342130966025822218),(120,11611234350),(121,1499315),(122,53332421509149),(123,10604380193),(126,130872344540039350153633817),(127,12684992669),(128,12684976283),(130,8486331036854419079215),(132,129758144315438),(133,203417369329699),(134,11409768562),(135,1657522581810946093),(136,14905419600110310195234),(139,1058472921126355058),(141,202317388062737),(142,136351656042528),(143,12081004712),(145,1540266),(146,136904365744242),(148,15168397426),(150,120409141100703),(151,103364831731866),(152,1058470171877425198),(153,16376103026),(154,168229104672791),(155,127004935774254),(157,127005875298350),(158,10551947481160811274251),(159,129203757498414),(161,12416622746),(162,30831187428854747728461856),(165,12617728151),(166,824252201572737178),(167,8375578500523533156398),(168,101167352037490),(169,74961924031618763497300014),(170,8523413693780991590447),(171,1117019716348993582),(174,91284894117780385517895718),(175,32342455257719094366240774),(176,139100369076378),(177,12617883694),(178,1135031363327942770),(179,1022418831782789166),(180,30225396227354094496661532),(181,95117487751214),(182,3925385819705525377156455075451391926396510235),(183,12617965722),(184,129204898447406),(185,12349530271),(186,12617752690),(187,123707675893917),(188,846769099258085422),(189,128654807089199),(190,128653196148783),(193,896300930824261719804348547078),(194,100616723710066),(195,16980033590),(196,129205233991726),(197,129204562903086),(198,1058470168857100334),(199,8264852966543253045274),(200,128657558978711),(201,136901345632370),(202,120409141018783),(203,138554237534254),(204,12684951709),(205,1008906378532282391),(207,34457595844717575797997599),(208,129758144512046),(209,103366375194738),(214,94019452526638),(216,96768433111086),(217,8302025743848803926161),(218,833264898251276334),(219,93469629595694),(221,129203958825006),(222,128657558978607),(223,1441281077133295648),(226,139103456174248),(227,510054872452875630548543946758),(229,97318390079534),(230,97318121644078),(231,103364764582030),(233,120409141166239),(235,16979959978),(236,1040440377856041074),(237,111829881547431942942285874),(238,1013340154875863066),(239,15168364658),(240,136903627563189),(241,16376356978),(242,9298217453630516314158),(243,12148170866),(244,15168102514),(245,127005875159086),(246,12282388594),(247,16644849778),(248,8523418179786486661166),(249,12148097178),(250,16644169774),(252,1490998),(253,120408470012063),(254,16979828850),(255,12617728114),(256,1058466873409642653),(257,136904970092590),(258,4243233078741328805926),(260,129208119345198),(261,100616723734642),(262,1058472368484237358),(263,71032915316054894205812850),(267,129202952192046),(270,86446866464004036719018015),(271,1035946125620854898),(272,15772000413),(273,71032435610610043953504302),(274,103366442541170),(275,100616455241842),(280,139100167577754),(281,819734301045604384),(282,7896026205543435853838),(292,794823699591872109683300106262),(293,24696889392),(294,10551893424771143294983),(298,571994192503022838055887429655),(312,76171477175660780352585842),(320,1040432129907769390),(322,30225064149929771279663110),(323,238048294338592),(324,175925551767584),(325,14228750536),(329,30226429398166602210934808),(334,136903762043084),(342,6491138687271034080913202864381999),(343,193140409412957761349448032266),(345,14161477815),(351,136355885252797),(355,16979836961),(358,166029410254886),(359,995414828620832910),(361,27808651527870649867649038),(363,8634116675671562698867),(365,1058472920589369458),(370,124258908258418),(371,12987642858149098676256),(381,9150404763523022577690),(384,436899196801646618),(387,138553498779681),(390,113813212414094),(393,7261870192064704909931283600498710),(394,6936868843000473018281953585455155),(395,12766110732555360362522),(401,1504246261309063182),(403,12322888955435275247623),(422,70730646931632093517832238),(429,164379270135814),(433,120410819158130),(435,14295916658),(438,14430134386),(439,14698569842),(445,6714970653592272502815),(446,846816880043695580120248672326),(450,103915459821614),(455,716157013214765102),(459,1540279456911474710),(461,1540278906820018198),(468,1035927981263011886),(471,1040428282355720238),(477,136903627759817),(484,1558296054712647754),(485,76170997623369657875005612),(489,15167873138),(497,932332544376094766),(498,355810211233259546),(502,8523382168583801094294),(504,8707921672962383143112),(507,65289926773522866186215450),(508,136354475524129),(511,175925887434799),(515,15033565217),(519,1058472920454783090),(521,1040432130646196270),(523,481935193277063238),(525,355810211233259542),(527,960673812940915499691307376719),(529,1062978720179241074),(530,136905640812658),(531,2213825479221526577166),(532,17594266599438),(533,2066251526631850164238),(537,9298167898637492477984),(542,15705333875),(543,129208120270962),(544,15705358563),(545,15436898419),(557,1612345298024603689),(573,14508844018487257410486286),(578,1035951073959657561),(581,8043708210992822616093),(585,1035928530347876399),(591,8264862008383767953441),(596,1067469673812541582),(597,138554371571884),(605,1666451723256750181),(609,120960977617055),(611,134154512908402),(613,136905641074802),(615,13726043985930529177650),(616,1017933926604423282),(617,1121523315976249390),(620,8634112174271495790607),(629,432),(633,1277980),(638,134705007009907),(641,420),(646,213857293385734),(650,224852409663494),(654,3449143),(656,3514655),(658,416),(667,3547423),(668,571992983282032842037309366318),(669,932333094467485742),(674,11031603344631304355874),(677,8634062633025789968498),(679,2213825487468602114080),(680,1364621477110136854),(681,1040455770146414638),(683,3547439),(686,3383607),(689,3547447),(690,50180385232885341968731617219062284294),(692,202316918300751),(697,10551929453568162258970),(701,3547457),(702,428),(703,1823983689890258959),(704,424),(705,27506272499040244306853919),(706,74962034928281279789801559),(710,1135020358949396495),(711,704545),(714,3383631),(716,3514703),(718,12987642788329774776352),(719,136354878718135),(720,6973549329796370259982),(722,3449175),(723,3514711),(728,3514715),(735,3514721),(741,3449191),(742,3481959),(744,1040432129639333934),(747,3481963),(751,981884780364947479),(752,1013397337668722734),(757,6973639401789924311054),(758,3449203),(761,9150625516329815359534),(763,1040424433326628910),(767,53332220174368),(770,17594266632214),(772,1441182120482701337),(775,10470162465),(780,123159127916625),(781,1053962723153625202),(785,247724370401951767),(792,1135041810500395123),(805,10604478497),(809,119857237147681),(810,8523368653384993456151),(815,1135011021960126620),(819,517972787932479526),(823,716158662750642222),(826,7018293144695921463842028973703194),(838,12618009843415447429145),(839,91268994965550),(842,1585320401323024416),(845,30239120105494),(871,1035951070201561121),(874,138550679166999),(876,16644292641),(878,10551893412126692392977),(883,12349530278),(891,1053962173465280654),(899,1121523314097201198),(919,4026925088),(922,136903292002418),(925,2066251526631850197006),(928,71032952232058840738758770),(929,1835104),(933,3383599),(936,7896026205543435853850),(941,15052993577442018517068),(943,8486511180284925698087),(946,127008761389254),(954,11142297321521979711530),(956,15100788766),(957,175925618925600),(964,16644489273),(966,175925887361056),(967,10551974489564368805902),(973,3579064710501329395744),(974,255041945181199821217651351566),(976,136349106012192),(977,166029410222094),(979,3481903),(981,391843406298734606),(983,16375799922),(984,3209981194295912431641),(985,10588822941716789379103),(986,9298212978622352441358),(991,4026916896),(997,413),(999,3416411),(1000,1058472920119394418),(1004,10551893420373096783894),(1005,711647909988532254),(1007,16911704095),(1008,23878056036510077672480790),(1010,3481969),(1011,129206173802669),(1014,1053962723422486682),(1019,954876934013198478),(1020,202317388120111),(1022,15100788769),(1023,16711401505),(1024,1193225997186932651774779505996663598293901322),(1025,1504255607157866510),(1026,1294369),(1027,118208171581585),(1032,1753174),(1033,1396146123604959254),(1037,13355960682153647882282),(1038,517972787932028935),(1044,7416487435123968778406),(1050,120410617782426),(1051,120407194779790),(1053,12148154512),(1058,104581381609640746623402010),(1059,69521499733005453788569671),(1065,1121511768352768114),(1071,53332488683552),(1073,2031841),(1077,1040449725517127830),(1079,1013413832088191132),(1088,12986944727088460570656),(1093,287),(1094,4026990624),(1095,470998320466051795553780915749505871372314),(1096,1053962723153674399),(1098,175933739204640),(1106,1008919576832491553),(1108,1053965468711075873),(1117,12765845015779298992207),(1126,118209782366374),(1129,1135043461982617789),(1132,1008923978100318286),(1133,3758489632),(1136,123707272192023),(1139,1013409977555214359),(1141,8560329705974532849870),(1155,8265073678116346609697),(1159,127008090284239),(1167,10551929453568162258958),(1173,120960977641626),(1176,1117019716349255887),(1177,127008023109787),(1178,1121523315976560841),(1179,927794854787211312),(1190,2914837791066583990303),(1198,124807925784691),(1208,1134992874514653275),(1217,1135026963334570077),(1218,16979836958),(1219,1294366),(1220,8634112154473641828406),(1223,1135030266030686301),(1224,86865244250142),(1225,100066161795102),(1232,517964540790104090),(1236,963883576465236046),(1237,1053965472469172313),(1239,12765664862997775466522),(1242,9298167934925336166493),(1243,7600878300365559554063),(1250,963883576465236049),(1252,1135036313881641130),(1256,1008926173902356513),(1258,100948589850123809736286222),(1264,8486430115490425069607),(1265,15033679905),(1266,8485749997727039873047),(1269,1117019163639275559),(1270,11437373169657520111647),(1272,1035883995227152407),(1277,10603470878),(1279,1116992768984735767),(1289,1117015866715340832),(1303,96768164479022),(1309,16911900727),(1314,3579082724899838877728),(1317,8043744286519219970071),(1320,343),(1324,3758481440),(1326,108203104088588605979025455),(1330,53332488618016),(1332,58830449360938),(1337,15033663521),(1341,981897974974726225),(1345,1585320401322639377),(1346,1585320401054588960),(1347,128657893703713),(1348,123155906789409),(1363,47834259308566),(1366,12683968544),(1368,66194370657973198062354454),(1370,16711942240),(1377,12415631392),(1380,16912613425),(1382,1504280895992488006),(1390,1843224)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2539082 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x1be2057c1fd1511 0x4c057800f00aa 0x15a436340138a16 0x1414f866680ab) (w 0x1a9c38986050dee 0x3c33b81f50e1e 0x29400980bb010e 0x77c4ff8810800b)) (q (w 0x110404386770c0a 0xfe400280a50026 0x2ac06140058102 0x37e0fa820c817b) (w 0x181434a80191001 0x1a9c50986d10dd6 0x166402a86890cee 0x1c4c29b85bb0bc6))) (q (q (w 0x1427587cb0afa 0x3c009808701be 0x21c0c7400587f2 0x278c00280130d3e) (w 0x10a403c8232800b 0x16c44d78a4a8027 0x37e408857d0c0a 0x13ac29b84d9123d)) (q (w 0xc043ad80ea81f7 0x1dc33d80010a2a 0x15cc06380151496 0x14dc40880df018a) (w 0x12ec3e585bb09d6 0x1200ac5030bda 0x1e3c32440778a0a 0x2a0a06fc4eb0a6e)))) (q (q (q (w 0x20745348001078e 0x16ec3458715086e 0x841d4815b0f96 0x110c0cb831d01be) (w 0x1c4435486ed0122 0x436a80c48003 0x1aa2000c4eb0a6e 0x19e2048c81101f6)) (q (w 0x603b800f0002 0x14dc06380210751 0x21c33c80a509d6 0x403b80a5021a) (w 0x11040ef8090818b 0x3c00080c50cf2 0xb1422e400180ee 0xf7430282930422))) (q (q (w 0x17fc34a888102da 0x1a2c37687110da6 0x16642dd84eb0a6e 0x1542c085cd0afa) (w 0x6fc11787cb0bc6 0x65c21a84eb0af6 0x1dc00086a90716 0x222c10e4091801e)) (q (w 0x1dc35480911022 0x1a54286841e8123 0x1b4c2ff813d049a 0x13ac29b868b0e2a) (w 0x1f2c2f180550b76 0x19e404886a90dda 0x278c00780770002 0x455a80048003))))) (q (q (q (q (w 0x1622181308003 0x1c4438a84370305 0x14dc09e85810bae 0x167c000405589d6) (w 0x110c101803080ef 0x5ac0f0811e8063 0x5a2048c0e7007e 0x3d424e845b03ee)) (q (w 0xd1c08d80e90e5e 0x178c34586290392 0x10dc2c085cd0f96 0x112c08d8620818b) (w 0x178c2828091018a 0x13c06240918f96 0x140c2f680910976 0x110c10185050dda))) (q (q (w 0x19e428287110062 0x8dc37340318a0a 0x39c07881ad023e 0x80c02d8030809f) (w 0x3c00080770886 0xc603b85050df6 0xcf420b82ab00a9 0x1c4438a86ed0da6)) (q (w 0xc400785050cf2 0x15603b84430406 0xb8c21b83270305 0xd64171858280b7) (w 0x274445289fb054e 0x2462c78a870d9e 0x16642eb813d00b5 0x1b142be85810a42)))) (q (q (q (w 0x19ac37986e30dea 0x80c018809100aa 0x3e03b800f0886 0x1dc007850500e1) (w 0x2dc0f240018002 0x17c27c84c301a6 0x62c0d0818900ce 0x332007c0a7031a)) (q (w 0x9a018c7ed03ea 0x20441f1806d014e 0xc4000800b014e 0x4221800f014e) (w 0x14ec44840278df2 0x29c007802701b6 0x832007c0010886 0x2682002c0050082))) (q (q (w 0x141a6402787c2 0xc6000800b001e 0x2c00285851021 0x76c1ac831480ab) (w 0x1b8c37a86c5054e 0x17b402a869f0de6 0x204401885030b4a 0x4005800f000a)) (q (w 0x40518046800b 0x140f7400f800a 0x127a002c00f0882 0x167c002400f81b6) (w 0x26ac40d8484800b 0x20442c08ab10bae 0xea402f815b05ca 0x1b401c84410016)))))) (q (q (q (q (q (w 0x18402080d105ba 0xc600080a707c6 0x6841ea84ff1391 0x6242218067031a) (w 0x29c05280470316 0x1a3401140398002 0x3341c7802103f2 0x20443f6819106aa)) (q (w 0x15f42d38599014e 0xc401c80010016 0x2ac442389a88047 0x12018c811154e) (w 0x8e0118039956a 0x2c02082170125 0x217c3378970808f 0x16744e2861914f6))) (q (q (w 0x11c3e585bb0a0a 0x40058811000a 0xe400080a30046 0x40518001001e) (w 0x22341148172800b 0x8c12f816e8047 0x405180050002 0x6000800500c6)) (q (w 0x294035400590c6 0xfa41b183d48047 0x11e00986768073 0x1484064808d0bbd) (w 0x79c0b040558afa 0x8401f804680b7 0x18603e8676808f 0x192a035c8e70c09)))) (q (q (q (w 0x27432540778142 0x2360ad80ce80fb 0x600085090009 0x148406380030c09) (w 0x840db40038afa 0x162be8521018e 0x4dc048c895145d 0x47c0b0871a8127)) (q (w 0x13ac2bd80470126 0x4498881101e2 0x35c12f818b087a 0x17ca049c86307f2) (w 0x2de08f813703ea 0x13ac023857b0121 0x131c1b688110123 0x142c0e284f5026e))) (q (q (w 0x3160f780d704be 0x406280af0a15 0xe41b78270815f 0xdb41da8270818b) (w 0x119437b40c9921e 0x97c0c580470122 0x141c064881103de 0x734071404781ae)) (q (w 0xfc0714091945e 0x192c0a781370122 0x2bc28380c5008e 0x404980d703de) (w 0x1cbc010868e808f 0x6412682848123 0x8ac0e187050d12 0x1cbc37c86d1028e))))) (q (q (q (q (w 0x97c33b86a7111a 0x11c2be85990a42 0x192a00cc86301ae 0x38400c871b0462) (w 0x404a80b68033 0x64052843d01e2 0xeba00cc0190156 0x7d40474047839a)) (q (w 0x1bda00cc0190127 0x2be0528a2f08c6 0x2de40882fb0ced 0x29421e80011262) (w 0x62062c019010e 0x141c50940c98152 0x19e40ee86fa819b 0xe9c0fc848b019a))) (q (q (w 0x27403284f30742 0x31400c808700ba 0x223c33a40df8192 0x16c406480df1022) (w 0x21c062857d0a42 0x6403e80a50032 0x1934013869e818b 0x2044302807904aa)) (q (w 0x37e03c86a8804f 0x640438933016d 0xe9c06640e38002 0x6402e80650742) (w 0x6404380b701c6 0x13ac07e86a8816f 0x11942858add0cf2 0xf4c02e8065074a)))) (q (q (q (w 0x2dc06280010032 0x14840438060816f 0x18600c80b70afa 0x192c00c810102e9) (w 0x204030c0c500c2 0x73402281ba8103 0x71409140b7875e 0x20405b80c90262)) (q (w 0xe9205bc00100c2 0x2574062c05d00ca 0x19dc0438005019b 0x6403080810262) (w 0x1ac28540058192 0x21c33b80051022 0x48a002c0b70032 0x10f42a9811f0136))) (q (q (w 0x1403081d70002 0x1f400c40058e36 0x3143a84005800a 0x6c41e984650cee) (w 0x21c000800500c2 0x2ab4061406b8032 0x7340e5811f03ce 0x14030806b0372)) (q (w 0x47c1c28122800b 0x1ac41d81b7026e 0x40718005008a 0x1600c807d00c2) (w 0x10f405280f303e1 0x66000800502ae 0xaec14b82bf0f5d 0x68c0a1811f03b2))))))) (q (q (q (q (q (q (w 0x7418e8151044e 0x4ec0f688cd01e2 0x640f681f10ba2 0x16000800502ae) (w 0x1aa43c788030c71 0x15f437d85210b32 0x29943a140198cf2 0xcdc1458365136a)) (q (w 0x6b40578333061a 0x14240b0846708da 0x134c08f809500a6 0x4002893501e2) (w 0x24aa030c0a5087a 0xbbc277828b059e 0x28bc06884630652 0x1954214406b8002))) (q (q (w 0xfc23487db09ce 0x50c0358021035a 0x25406b820704be 0x24d407884d3023e) (w 0xdf2035c001000a 0x1f640883a714a2 0x8401f80550fb5 0x1ac03e84ef015e)) (q (w 0x50c030829f0572 0x81c12f805309e6 0x134c08f809501ae 0x400280a5087a) (w 0x247c0fc405581e2 0x112c3ad86fa80c3 0x71c18f84ae80d7 0x1c008851500d6)))) (q (q (q (w 0x37c55383970c0a 0x15f42d3852100c2 0xbfc33c87cb0bc6 0x423784770516) (w 0x23ac2774007800a 0x140c2f6810b000e 0x8c1aa83651022 0x50c28481610fda)) (q (w 0x25406b820704be 0x1421e84d3023e 0x29402a80f10002 0xe9c04583f6800f) (w 0x1bec532848b14f6 0x22c53d40118cf2 0x44013802394ca 0x1c4c786790df6))) (q (q (w 0x142402984f300aa 0x134c08f809502c2 0x400280a5087a 0x254042400781e2) (w 0x6e407884d3023e 0x29421e8005000e 0x14c54440078002 0x10f4269811f0a12)) (q (w 0x140788001014a 0x14e0548007800e 0x42013c0270cf1 0x13cc4c780271266) (w 0x21c2828053013a 0x400385090176 0x1428489e3000a 0xfc00987da800f))))) (q (q (q (q (w 0x2b0c27740118042 0x14e420284610702 0x65c023811f0332 0x204400887ed008a) (w 0xf5441a83ed09fa 0x142402f806704be 0x7cc07080cf011e 0x1c00080050a0a)) (q (w 0x47c07f80ce8023 0x16a2013c2b90e0e 0x13bc1d3837d050e 0x424255829b0c62) (w 0xebc14f832d0372 0x6640b3870708f2 0x85c0c4822104be 0x1aa2022c5050406))) (q (q (w 0x33a01bc4eb006e 0x10f42a980478332 0x9c408804500a7 0x440038001000a) (w 0x1163d9821c804f 0x1a741ac808b05a5 0x484022c679008a 0x263c43581b11022)) (q (w 0x19c02f80210cbe 0x62428484f303a2 0x14282818b042e 0x9c00880070002) (w 0x243c15c876480ab 0xda030c43d0002 0x33c33c81d10cbe 0x184408850501c2)))) (q (q (q (w 0x9c02a8007000a 0x47a013c00703e6 0x402982210446 0xde0138011000e) (w 0x25741d280451021 0x197c4c781b10242 0x17c28484f30042 0x85c0c481d100ce)) (q (w 0x1428281970316 0xde01b8011000e 0x47c1c280210f69 0x33c022c0050a0a) (w 0x1c000843d0aa6 0x460088027006e 0x7cc00885090009 0x15cc0584007800e))) (q (q (w 0x5437140118cf2 0x20444c789a10cd2 0x20442be85210022 0xc7404e80a91266) (w 0x21c00080050a0a 0x33409f4011800e 0x15f429080c70042 0xc5c5254015810e)) (q (w 0x149430280150f9e 0x263c0cb80870cf2 0x211200ac5050a12 0x2b742be85b1131e) (w 0x19e4043860500de 0x2a404e80150d52 0x1428280070022 0x1c3ff8004800f)))))) (q (q (q (q (q (w 0xfc0e68a2e800f 0x97c04880128023 0x44009c8110cf2 0x1c1c09b85050572) (w 0x2e2008c001000a 0x6c0ac8a2f009a 0x943144015839a 0x16400a86790da6)) (q (w 0x132c1d0828b00da 0xadc263885309c6 0x1c1c28280b306da 0x40028479026e) (w 0x28bc0108018802b 0x73400940198a12 0x54078811f0032 0x9e4008861b05fa))) (q (q (w 0x14140ff80ab04be 0xa7c09b80070412 0x14078811f0e0e 0x1b7431440118002) (w 0x1aa429080790da6 0x432009c6790afa 0x19e2008c0070022 0x21c28282b90ea2)) (q (w 0x5600080050e0e 0xaec00981cd1051 0x214c27183a11022 0x141402e80650266) (w 0x1438380bb0202 0x1c00a8001026e 0x4e00880f1023e 0x2ac061809d04f1)))) (q (q (q (w 0x19e200ac0050a0a 0x14141c28021046a 0x58c00080051266 0x4c0088007002a) (w 0x6613c80bc802b 0x44c05480450245 0x1424282809d0032 0x440008209000a)) (q (w 0xc1c00380150026 0x4600285090a0a 0x1bb41e482870b65 0x119416e8a2f0372) (w 0x82401f86f70fee 0xd9c0bc825f06aa 0x142439a836f131e 0x440928115029e))) (q (q (w 0x40028505000e 0x19e421980dc8027 0x8c00f40159022 0x5433c80130df6) (w 0xf41b78811131e 0x97c39a85090a0a 0x4540a784f302f2 0x1c0028011024a)) (q (w 0x1c00280110326 0x1e002850913c6 0x62c0c4814d0cbd 0x141407381b1017e) (w 0x8dc0da804f030a 0x4002813b0dce 0x1740f54005800e 0x160008007000a))))) (q (q (q (q (w 0x7f428581f5012d 0x400280f102a6 0x21bc20387a0800f 0x17dc0ff825f000e) (w 0x40788153023e 0xe140674007800a 0x1c04940118082 0x36c3d780d2800f)) (q (w 0x97c10385e10f42 0x54c02d81790a16 0x400381150232 0x28c0024007800a) (w 0x1405180068027 0x166419186c4800f 0x18644da857d14ca 0x19c16e80210076))) (q (q (w 0x8843f382170a12 0x4428281230316 0x56005805101e2 0x1bea00cc03b02d5) (w 0x11c30c898f14ca 0x4400a85090112 0x4c00c80070a0a 0x2c028811301e2)) (q (w 0x183a008c001000a 0x6400880cf01fe 0x402880f10026 0x52a008c0050016) (w 0x1041f18a2f0106 0x560008137000a 0x6e43698acd145d 0x97c2be872f0b32)))) (q (q (q (w 0x7fc20380150c32 0x1c1c2fb8137053e 0x1c2848505023e 0x3c400280010022) (w 0xec3d780d8802b 0x1cba00ccac9000a 0x5e412f8019001e 0x141400a8115084a)) (q (w 0x1400880070a12 0x140518011021a 0x5c402082d6800f 0x14407880130826) (w 0x1c09d80050016 0x1400382810002 0x163df80018002 0xb32003c11d0001))) (q (q (w 0x56c2c087a713d6 0x1243df400b8002 0x2e36c800b0002 0x15140ae400f8a0a) (w 0x1dd438840118302 0x2342c087a70382 0x4e35487bf04be 0x560ea822b0429)) (q (w 0x3e000800f0025 0x1d7a009c15b01c1 0x4a00cc0010a12 0x6410d82cd03a2) (w 0x7e42c7807901da 0x140c28e85810f4e 0x264415640138002 0x7e423f80130ce2)))))))) (q (q (q (q (q (q (q (w 0x16043d387cb0aea 0x4e00085030a3a 0xbc0af85091151 0x5416681a7045a) (w 0x3b4125801913da 0x7e42c780010382 0x16043d387cb0bc6 0x4c33c85030a3a)) (q (w 0x2e005800f0a0a 0x3e01687050ac9 0x1dec11680110599 0x692008c1c10f7e) (w 0x3ba009c5810f4e 0xe6a00bc01706b6 0x12a41f840198626 0xe8414e83b705e2))) (q (q (w 0x1b438d83bb00ca 0x204406380210c0a 0x21c2be85210ae6 0x70414485648037) (w 0x1b1c33f80150f1a 0xc388812b0036 0x2c043844307ca 0x16043d387cb0aea)) (q (w 0x19e400085030a3a 0x8442b2401b8d52 0x1e340e082890456 0x7e34286fd0ef6) (w 0x540e08289001d 0x7c09585050f7e 0x1e9c3e585750006 0x1814281851d0b02)))) (q (q (q (w 0x2c04380010036 0x3e00a80108007 0x140c2ba87a70a3a 0x197423f87cb0b02) (w 0xc338812b0cda 0x61c00d40038002 0x11c415740038006 0x460958a5d0cce)) (q (w 0xb40088701001d 0x1bc01486430256 0x21c30283e5018e 0x14dc2ab87cb0aea) (w 0x140c2e584eb0ac6 0x5240af400f8002 0x297440e819d11b6 0x5410285030b96))) (q (q (w 0x1e8c27585630256 0x19cc09584eb0aae 0x2c00786710cda 0x133a007c0030002) (w 0x1dec3df813503ee 0x140c2f687cb0aea 0x15fc2f8855b1312 0x2c04380c70c0a)) (q (w 0xc00084eb0a6e 0xe00786610cf6 0x2e2e7810f0221 0x69a007c1550001) (w 0x141400340118c46 0x155c0e08010802b 0x4600084eb0852 0x2a00dc7ab1021))))) (q (q (q (q (w 0x178c016824b0afe 0x1f2c116822b0aae 0x70452c87bf09d6 0x5400886788017) (w 0x6a40bf80168023 0x542c64017834e 0x19e2008c0010022 0x46008801f802a)) (q (w 0xd5425f8213002d 0x2044007886b086a 0x1e403a80c7005a 0x14842ab85ed00da) (w 0x15f427585030852 0x6a00bc47f0002 0x3e00b843d001e 0x3c22b800b0001))) (q (q (w 0x5433c80030022 0x30a001c0150d52 0x484166815b01e6 0x1efc114825f0dce) (w 0x4275855714b2 0x112c3fc40038006 0x3cc0bd400b8892 0x1ffc001400f8002)) (q (w 0x4a001c0030db2 0x3840ad80118382 0x56c0108012802f 0x1efc12f80cf039e) (w 0x4e00180010382 0x15f42df82e70da5 0x8e04c801b931e 0x29ca012c0430001)))) (q (q (q (w 0x56c09640278132 0x155c3c681a504be 0x204c31c40298af6 0xc4c319403793c2) (w 0x2ac446c8485075a 0x13ac2b188110062 0x62018c5030b96 0x36c4834019854e)) (q (w 0x5c0004027804e 0x34c06a805f0042 0x28c001801301b6 0x10fc0ef40038006) (w 0x564f180148027 0x15744db8035006d 0x1dec0e085750856 0x562838014802f))) (q (q (w 0xde001843f03dd 0x1cec0ad80870309 0x7433b8035129a 0xee00081c10006) (w 0x30411280350b41 0x70401d82290cee 0x278c001801d0002 0x1b4043804a8077)) (q (w 0x7400087d9018e 0x7400080350006 0x141c01d403d8006 0x562828015006e) (w 0x10aa01dc88b0079 0xfe02b81c10b1a 0x7dc3f280690845 0x14cc083815b0302)))))) (q (q (q (q (q (w 0x1f643f0847b084e 0x70422b8003006a 0x8bc34c40418002 0xfc02080438c72) (w 0x15c4c380150002 0xfe4f180030026 0x261c368841b0001 0x134416d81b28083)) (q (w 0x3dc05083eb0402 0x45c21f80db0c96 0xfc28480410006 0x4e001801300ae) (w 0x278c01fca590001 0x40e0837a8083 0x278c02089930086 0xae01584ea8083))) (q (q (w 0x411780190c85 0x662e585a50a3a 0x10400088e1002d 0x4e00a86790026) (w 0x10400985090f11 0xaca009c0410ffa 0x7b421f87d102ca 0x56c2a740178006)) (q (w 0x97c13c81c10416 0x89408a81130242 0xfc114810502a2 0x5c000800313c6) (w 0x1de200ac0150026 0xee00980150076 0x400e80350021 0x19dc001820b02b6)))) (q (q (q (w 0x5401d864b0a12 0x8bc52c40118026 0x5631686610027 0x2b7400080130161) (w 0x141c3ef40358082 0xfa01ac041006a 0x1ff400f403b845e 0x261200fc041006a)) (q (w 0x278c2be8521007a 0x148401e8679003e 0xd64f1801f0afa 0xc00e83e50001) (w 0x1914065863c807b 0xf42c780e500ee 0x21c001801d0002 0x3e008801f001e))) (q (q (w 0x3c33b85090069 0x46001840e801f 0x4539809902f9 0x842f5401f8006) (w 0x406c80d701c2 0x3c008821e806b 0x46007807f0006 0xf6001843f0251)) (q (w 0x74c12f80330009 0x15441664005801e 0x18fc34f875f045e 0x40fd815b000a) (w 0xc40004005801e 0x17c0024031814e 0x2754542400580da 0x166c408833d0062))))) (q (q (q (q (w 0x36c0e080290b86 0x1ec434f40298002 0xd40e880290c7e 0x8440880010382) (w 0x29c06980db106e 0x1822002c00f000a 0x236403980f90492 0x1436286390d32)) (q (w 0x204400080a7007a 0x1d02014c00f0022 0xf2c08f829508f2 0x83c21f8125013e) (w 0x643bd4031887e 0x167427585bd0af6 0xcc19e80010d52 0x1a7c3af869a8033))) (q (q (w 0x6600080190c7e 0xcf4354879d13e1 0x1b406c80210336 0x3c00081c10032) (w 0x264539801a8033 0xa401886d30032 0xc00888110a0a 0xcc0034011801e)) (q (w 0x18a2008c0110df2 0x16543f2880700f6 0x15dc38a89830e96 0x2d43bd8a450aea) (w 0x86053854a8037 0x18fa00dca3b0035 0x6c49b40298026 0x14140fc80210052)))) (q (q (q (w 0x400780b50382 0x1aa200dc0030022 0x861d6879b045e 0xcf4010862f0289) (w 0x8637d86d30382 0x115c00280230031 0x3c00f85050042 0x6c40880010022)) (q (w 0x2962002c5050da6 0x440028789003e 0x1424002c00f0002 0x6646981e28023) (w 0x6200dc011000d 0x29c28381950072 0x86200cc0db0006 0x1cc275856313d6))) (q (q (w 0x1e2432380010b1e 0xc00d8019022e 0x7e40088005001e 0x7e28380048033) (w 0x8600080190379 0x1b4c38a88bb025d 0x194c27980ad04be 0x16c41ff825f02ee)) (q (w 0x7c3e5857d0aea 0x14007801b01b6 0x1e2401080010032 0xdc2cf40058022) (w 0x5ea008c0050a0a 0x71200cc0010146 0x8a40a882250272 0x440f4844114b2))))))) (q (q (q (q (w 0x4600180050002 0x14008800300e1 0x46002800f00c6 0x6600181ed0031) (w 0x3a008c5070021 0x124a00dc005004a 0x4400c8001002e 0x3c002801b01b6)) (q (w 0xc7400e8006800b 0xb1c2828003000a 0x178c0058008801f 0x32004c7cb09d6) (w 0xc7400e86a90006 0x1400081c10006 0x8bc0cf400d801e 0x1aa432480010006))) (q (q (w 0x40068811002a 0xc002831d003a 0xac321400d801e 0x1aa400180010026) (w 0x279411685648023 0x2c01686a903ee 0x242f18557005e 0x1f2c2758a590f7e)) (q (w 0x1418e801d0022 0x5400081c10006 0x1418e801d0002 0x1c006800f0006) (w 0xc002831d003a 0xec3244009900a 0xc7400e81f90a0a 0x740038003000a)))) (q (q (w 0x1e0018005063a 0x240038509004d 0x28c097400b800a 0x1e004800701b6) (w 0x15d4003825f07fd 0x7400587890f96 0xc0008005063a 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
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
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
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
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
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
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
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
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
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
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h31 h32 h55 h56 h59 h60 h61 h62 h67 h69 h73 h76 h95 h96 h97 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u9 := (R u73 Z406 73)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2539082 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u9 9),(R u82 Z1325 82),Z2378,Z3881⟩,⟨(R u73 Z554 73),(R u32 Z1623 32),Z2710,Z3997⟩,⟨Z812,(R u34 Z1906 34),(R Z3228 u125 125),Z4143⟩,⟨(R u18 Z1081 18),(R u98 Z2154 98),Z3633,(R u18 Z1081 18)⟩⟩,⟨⟨Z300,(R (R Z1389 u95 95) u123 123),Z2448,Z3910⟩,⟨Z654,Z1751,Z2787,Z4042⟩,⟨Z917,(R Z1979 u55 55),Z3337,Z917⟩,⟨Z1141,(R (R Z2219 u111 111) u123 123),Z3716,Z1141⟩⟩,⟨⟨Z346,Z1453,(R (R Z2537 u81 81) u97 97),(R Z3932 u76 76)⟩,⟨Z726,Z1799,Z2946,Z4103⟩,⟨(R (R Z967 u67 67) u81 81),(R u56 Z2021 56),Z3495,(R (R Z967 u67 67) u81 81)⟩,⟨(R u56 (R u32 Z1191 32) 56),Z2276,Z3763,(R u56 (R u32 Z1191 32) 56)⟩⟩,⟨⟨(R u73 (R u65 Z447 65) 73),(R u32 Z1501 32),Z2624,Z3964⟩,⟨Z781,Z1855,Z3017,(R Z4123 u62 62)⟩,⟨Z1032,(R u73 Z2094 73),Z3578,Z1032⟩,⟨(R u73 Z1264 73),Z2333,Z3823,(R u73 Z1264 73)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1337,(R u63 Z2385 63),Z3885⟩,⟨Z621,(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R Z2726 u55 55) u61 61),(R Z4013 u60 60)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1918 34),(R u128 (R u127 Z3296 127) 128),(R Z4151 u62 62)⟩,⟨(R u18 Z1094 18),Z2166,Z3642,(R u18 Z1094 18)⟩⟩,⟨⟨Z314,Z1394,(R Z2458 u64 64),(R Z3917 u62 62)⟩,⟨(R u73 Z663 73),Z1764,(R Z2802 u120 120),(R Z4049 u62 62)⟩,⟨Z934,Z1985,Z3385,Z934⟩,⟨(R (R Z1155 u31 31) u55 55),Z2224,Z3724,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨Z353,(R (R Z1470 u31 31) u61 61),(R u34 (R u18 Z2557 18) 34),(R (R Z3939 u62 62) u76 76)⟩,⟨(R Z749 u31 31),(R u34 Z1811 34),(R (R Z2961 u123 123) u125 125),Z4107⟩,⟨(R u18 Z985 18),Z2041,Z3517,(R u18 Z985 18)⟩,⟨(R u56 (R u32 Z1202 32) 56),(R Z2297 u61 61),Z3774,(R u56 (R u32 Z1202 32) 56)⟩⟩,⟨⟨(R u73 Z455 73),(R Z1525 u62 62),(R (R Z2642 u119 119) u123 123),Z3971⟩,⟨(R u32 Z785 32),Z1874,(R u128 Z3115 128),Z4127⟩,⟨Z1043,Z2102,Z3589,Z1043⟩,⟨(R u73 Z1273 73),Z2356,Z3832,(R u73 Z1273 73)⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z1349,(R u63 Z2394 63),Z3897⟩,⟨Z633,(R u34 (R u1 Z1669 1) 34),(R (R Z2748 u119 119) u125 125),Z4025⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1937 98),Z3319,(R Z4157 u62 62)⟩,⟨(R u82 Z1113 82),Z2179,Z3665,(R u82 Z1113 82)⟩⟩,⟨⟨Z318,(R u32 Z1406 32),(R u128 Z2480 128),(R Z3922 u76 76)⟩,⟨Z695,Z1769,(R (R u56 (R Z2881 u55 55) 56) u64 64),Z4056⟩,⟨Z940,(R (R Z2008 u111 111) u119 119),Z3463,Z940⟩,⟨(R (R Z1177 u95 95) u119 119),Z2241,Z3739,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z399,Z1481,(R u98 (R u82 Z2583 82) 98),Z3949⟩,⟨Z761,(R u98 Z1828 98),Z2994,(R Z4112 u60 60)⟩,⟨(R u82 Z1007 82),Z2055,Z3539,(R u82 Z1007 82)⟩,⟨Z1235,(R (R Z2323 u111 111) u125 125),Z3800,Z1235⟩⟩,⟨⟨Z519,Z1535,(R u56 Z2653 56),Z3975⟩,⟨Z790,Z1881,(R u128 Z3214 128),Z4134⟩,⟨Z1051,(R u34 Z2119 34),Z3602,Z1051⟩,⟨Z1288,Z2363,Z3848,Z1288⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),(R (R Z1366 u31 31) u59 59),(R u63 Z2401 63),Z3906⟩,⟨Z647,(R u98 Z1737 98),Z2753,Z4038⟩,⟨(R u82 Z910 82),(R u98 Z1948 98),Z3328,(R Z4166 u62 62)⟩,⟨Z1129,(R Z2195 u59 59),Z3686,Z1129⟩⟩,⟨⟨Z323,Z1429,Z2511,(R Z3928 u76 76)⟩,⟨Z719,Z1789,Z2932,(R Z4063 u60 60)⟩,⟨Z952,Z2013,Z3488,Z952⟩,⟨Z1182,Z2254,Z3756,Z1182⟩⟩,⟨⟨(R u73 (R u65 Z434 65) 73),(R (R Z1496 u95 95) u125 125),(R (R Z2615 u55 55) u59 59),(R Z3959 u60 60)⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 Z1838 98),Z3001,Z4116⟩,⟨Z1021,Z2076,Z3553,Z1021⟩,⟨(R Z1256 u9 9),(R (R Z2328 u111 111) u125 125),Z3809,(R Z1256 u9 9)⟩⟩,⟨⟨Z531,(R Z1552 u96 96),Z2682,(R Z3980 u62 62)⟩,⟨(R u32 Z796 32),(R (R Z1901 u69 69) u97 97),(R u128 Z3218 128),(R Z4139 u60 60)⟩,⟨(R (R Z1070 u69 69) u81 81),(R u34 Z2132 34),Z3618,(R (R Z1070 u69 69) u81 81)⟩,⟨(R u18 Z1302 18),Z2370,Z3866,(R u18 Z1302 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R u82 Z1329 82),Z2379,Z3882⟩,⟨Z557,(R (R u32 (R Z1628 u31 31) 32) u64 64),(R (R Z2721 u55 55) u61 61),Z3999⟩,⟨(R (R Z826 u76 76) u96 96),(R u34 Z1910 34),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z4147⟩,⟨(R u18 Z1083 18),(R u98 Z2157 98),Z3635,(R u18 Z1083 18)⟩⟩,⟨⟨Z308,(R (R Z1390 u95 95) u123 123),Z2450,Z3911⟩,⟨(R u73 Z656 73),Z1752,Z2788,Z4044⟩,⟨Z922,(R Z1982 u55 55),Z3339,Z922⟩,⟨(R (R Z1151 u31 31) u55 55),(R (R Z2221 u111 111) u123 123),Z3718,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z1455,(R (R Z2538 u81 81) u97 97),(R Z3934 u76 76)⟩,⟨Z735,(R u34 Z1800 34),Z2947,Z4104⟩,⟨(R u18 Z971 18),(R u56 Z2025 56),Z3496,(R u18 Z971 18)⟩,⟨(R u56 (R u32 Z1197 32) 56),Z2281,Z3764,(R u56 (R u32 Z1197 32) 56)⟩⟩,⟨⟨(R u73 (R u65 Z449 65) 73),(R u32 Z1502 32),Z2630,Z3965⟩,⟨Z782,Z1866,(R u128 Z3109 128),Z4124⟩,⟨Z1037,Z2096,Z3579,Z1037⟩,⟨(R u73 Z1267 73),Z2342,Z3826,(R u73 Z1267 73)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1341,(R u63 Z2388 63),Z3886⟩,⟨Z622,(R u34 (R u1 Z1663 1) 34),Z2736,(R Z4015 u62 62)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1922 34),(R u128 (R (R Z3316 u96 96) u120 120) 128),(R Z4152 u62 62)⟩,⟨(R u82 Z1103 82),Z2170,Z3644,(R u82 Z1103 82)⟩⟩,⟨⟨Z315,(R u32 Z1395 32),(R Z2459 u64 64),(R Z3918 u76 76)⟩,⟨Z671,Z1765,(R Z2805 u120 120),Z4053⟩,⟨Z935,Z1988,Z3456,Z935⟩,⟨Z1156,Z2228,Z3726,Z1156⟩⟩,⟨⟨Z383,(R (R Z1471 u31 31) u61 61),(R u34 (R u18 Z2560 18) 34),Z3940⟩,⟨(R Z750 u31 31),(R u34 Z1813 34),(R (R Z2964 u123 123) u125 125),Z4108⟩,⟨(R u82 Z997 82),Z2044,Z3521,(R u82 Z997 82)⟩,⟨Z1211,(R Z2299 u61 61),Z3787,Z1211⟩⟩,⟨⟨(R (R Z511 u66 66) u76 76),Z1532,(R (R Z2645 u119 119) u123 123),Z3972⟩,⟨Z786,Z1875,(R u128 Z3116 128),(R Z4131 u60 60)⟩,⟨Z1044,(R u73 Z2103 73),Z3591,Z1044⟩,⟨Z1274,Z2359,Z3835,Z1274⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z1355,(R u63 Z2396 63),Z3900⟩,⟨Z634,(R u34 (R Z1729 u2 2) 34),(R Z2749 u119 119),(R Z4032 u60 60)⟩,⟨(R u82 Z906 82),(R u98 Z1938 98),Z3321,(R Z4160 u60 60)⟩,⟨(R u82 Z1115 82),Z2185,Z3670,(R u82 Z1115 82)⟩⟩,⟨⟨Z319,(R u32 Z1411 32),(R Z2483 u111 111),(R Z3923 u76 76)⟩,⟨Z707,Z1777,(R (R u56 (R Z2883 u55 55) 56) u64 64),Z4057⟩,⟨Z941,(R (R Z2009 u111 111) u119 119),Z3464,Z941⟩,⟨(R (R Z1179 u95 95) u119 119),(R Z2247 u60 60),Z3741,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨Z400,Z1490,(R u98 (R u82 Z2586 82) 98),Z3951⟩,⟨(R (R Z773 u95 95) u111 111),(R u98 Z1829 98),Z2995,(R Z4113 u62 62)⟩,⟨(R u82 Z1009 82),(R Z2063 u120 120),Z3540,(R u82 Z1009 82)⟩,⟨Z1236,(R Z2324 u111 111),Z3803,Z1236⟩⟩,⟨⟨Z522,Z1536,(R u56 Z2654 56),Z3976⟩,⟨(R u32 Z791 32),Z1886,(R u128 Z3215 128),Z4135⟩,⟨Z1053,(R u34 Z2122 34),Z3613,Z1053⟩,⟨(R u18 Z1290 18),Z2364,Z3849,(R u18 Z1290 18)⟩⟩⟩,⟨⟨⟨Z288,(R (R Z1367 u31 31) u59 59),(R u63 Z2402 63),Z3907⟩,⟨Z648,(R u98 Z1739 98),(R u56 Z2756 56),Z4039⟩,⟨(R u82 Z912 82),(R u98 Z1950 98),Z3331,(R (R Z4167 u60 60) u62 62)⟩,⟨Z1130,(R Z2196 u59 59),Z3688,Z1130⟩⟩,⟨⟨Z334,(R (R Z1446 u76 76) u96 96),Z2512,(R Z3929 u76 76)⟩,⟨Z720,(R (R Z1794 u67 67) u97 97),(R (R Z2933 u59 59) u61 61),(R Z4064 u62 62)⟩,⟨Z961,Z2016,Z3489,Z961⟩,⟨(R u32 Z1184 32),Z2257,Z3758,(R u32 Z1184 32)⟩⟩,⟨⟨(R u73 (R u65 Z440 65) 73),(R (R Z1497 u95 95) u125 125),(R (R Z2616 u55 55) u59 59),(R Z3960 u62 62)⟩,⟨Z777,(R u98 Z1839 98),Z3007,Z4118⟩,⟨Z1023,(R Z2088 u9 9),Z3560,Z1023⟩,⟨(R Z1259 u9 9),Z2329,Z3810,(R Z1259 u9 9)⟩⟩,⟨⟨Z532,(R u32 Z1617 32),(R Z2696 u120 120),Z3983⟩,⟨(R u32 Z797 32),(R (R Z1903 u69 69) u97 97),(R u128 Z3219 128),(R Z4140 u62 62)⟩,⟨(R (R Z1072 u69 69) u81 81),(R u98 Z2145 98),Z3619,(R (R Z1072 u69 69) u81 81)⟩,⟨(R u82 Z1316 82),Z2371,Z3868,(R u82 Z1316 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R u82 Z1331 82),Z2381,Z3883⟩,⟨(R (R Z563 u67 67) u76 76),(R (R u32 (R Z1629 u31 31) 32) u64 64),(R (R Z2722 u55 55) u61 61),Z4005⟩,⟨(R (R Z829 u76 76) u96 96),(R u34 Z1911 34),(R u128 (R u127 Z3291 127) 128),(R Z4149 u60 60)⟩,⟨(R u18 Z1087 18),(R u98 Z2158 98),Z3639,(R u18 Z1087 18)⟩⟩,⟨⟨Z309,(R (R Z1392 u95 95) u123 123),Z2453,Z3913⟩,⟨(R u73 Z657 73),Z1754,Z2789,Z4045⟩,⟨Z924,(R Z1983 u55 55),Z3341,Z924⟩,⟨(R (R Z1153 u31 31) u55 55),(R (R Z2222 u111 111) u123 123),Z3719,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),(R Z1468 u31 31),(R (R Z2539 u81 81) u97 97),(R Z3935 u76 76)⟩,⟨(R Z747 u31 31),(R u34 Z1801 34),(R (R Z2959 u123 123) u125 125),Z4105⟩,⟨(R u18 Z972 18),(R u56 Z2028 56),Z3498,(R u18 Z972 18)⟩,⟨(R u32 Z1199 32),Z2283,Z3765,(R u32 Z1199 32)⟩⟩,⟨⟨(R u73 (R u65 Z450 65) 73),(R u32 Z1503 32),Z2636,Z3969⟩,⟨(R u32 Z783 32),Z1867,(R u128 Z3110 128),Z4125⟩,⟨Z1038,(R u73 Z2097 73),Z3582,Z1038⟩,⟨Z1268,Z2344,Z3829,Z1268⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1343,(R u63 Z2390 63),(R Z3895 u76 76)⟩,⟨Z628,(R u34 (R u1 Z1666 1) 34),Z2745,Z4023⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1932 98),Z3317,Z4153⟩,⟨(R u82 Z1107 82),Z2172,Z3651,(R u82 Z1107 82)⟩⟩,⟨⟨Z316,(R u32 Z1399 32),(R Z2460 u64 64),(R Z3919 u76 76)⟩,⟨Z687,Z1766,(R u56 Z2872 56),Z4054⟩,⟨Z936,Z1997,Z3460,Z936⟩,⟨Z1167,Z2230,Z3733,Z1167⟩⟩,⟨⟨Z384,(R (R Z1473 u31 31) u61 61),(R u34 (R u18 Z2561 18) 34),Z3944⟩,⟨Z752,(R u98 Z1826 98),Z2965,Z4109⟩,⟨(R u82 Z998 82),Z2046,Z3524,(R u82 Z998 82)⟩,⟨Z1214,(R Z2300 u61 61),Z3789,Z1214⟩⟩,⟨⟨Z512,Z1533,(R (R Z2646 u119 119) u123 123),Z3973⟩,⟨(R u32 Z787 32),Z1877,Z3117,(R Z4132 u62 62)⟩,⟨Z1046,(R u73 Z2106 73),Z3594,Z1046⟩,⟨(R u73 Z1277 73),Z2361,Z3837,(R u73 Z1277 73)⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R Z1363 u31 31) u59 59),(R u63 Z2398 63),Z3901⟩,⟨Z638,(R u98 Z1735 98),(R (R Z2750 u119 119) u125 125),(R Z4033 u62 62)⟩,⟨(R u82 Z907 82),(R u98 Z1942 98),Z3325,(R Z4161 u62 62)⟩,⟨(R u82 Z1119 82),(R Z2191 u59 59),Z3680,(R u82 Z1119 82)⟩⟩,⟨⟨Z320,(R Z1418 u60 60),Z2488,(R Z3924 u76 76)⟩,⟨Z709,Z1778,(R (R u56 (R Z2884 u55 55) 56) u64 64),Z4059⟩,⟨Z948,(R (R Z2010 u111 111) u119 119),Z3465,Z948⟩,⟨(R (R Z1180 u95 95) u119 119),Z2250,Z3745,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨Z402,(R Z1494 u95 95),(R u98 (R u82 Z2587 82) 98),Z3952⟩,⟨(R (R Z774 u95 95) u111 111),(R u98 Z1836 98),Z2997,Z4114⟩,⟨(R u82 Z1010 82),Z2064,Z3542,(R u82 Z1010 82)⟩,⟨Z1239,(R (R Z2325 u111 111) u125 125),Z3805,Z1239⟩⟩,⟨⟨Z529,(R Z1549 u96 96),(R Z2671 u60 60),Z3978⟩,⟨(R u32 Z793 32),Z1892,(R u128 Z3216 128),Z4136⟩,⟨Z1058,(R u34 Z2125 34),Z3614,Z1058⟩,⟨(R u18 Z1297 18),Z2365,Z3854,(R u18 Z1297 18)⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z1375,Z2435,Z3908⟩,⟨(R u73 Z650 73),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u56 Z2757 56),Z4040⟩,⟨(R u82 Z914 82),Z1958,Z3333,(R u82 Z914 82)⟩,⟨Z1132,Z2211,Z3697,Z1132⟩⟩,⟨⟨Z335,Z1447,Z2513,(R Z3930 u76 76)⟩,⟨Z722,(R (R Z1795 u67 67) u97 97),(R (R Z2934 u59 59) u61 61),(R Z4099 u60 60)⟩,⟨(R (R Z964 u67 67) u81 81),(R u56 Z2019 56),Z3491,(R (R Z964 u67 67) u81 81)⟩,⟨(R u32 Z1187 32),(R Z2271 u76 76),Z3760,(R u32 Z1187 32)⟩⟩,⟨⟨(R u73 (R u65 Z443 65) 73),(R (R Z1499 u95 95) u125 125),(R (R Z2620 u55 55) u59 59),Z3961⟩,⟨Z778,Z1852,Z3015,Z4119⟩,⟨Z1025,Z2091,Z3572,Z1025⟩,⟨(R Z1260 u9 9),Z2330,Z3813,(R Z1260 u9 9)⟩⟩,⟨⟨(R u73 Z550 73),(R u32 Z1618 32),(R Z2699 u120 120),Z3985⟩,⟨Z805,(R (R Z1904 u69 69) u97 97),Z3222,Z4141⟩,⟨(R (R Z1074 u69 69) u81 81),(R u98 Z2148 98),Z3620,(R (R Z1074 u69 69) u81 81)⟩,⟨(R u82 Z1319 82),Z2376,Z3875,(R u82 Z1319 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R u82 Z1332 82),Z2384,Z3884⟩,⟨Z618,(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R Z2724 u55 55) u61 61),Z4007⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1916 34),(R u128 (R u127 Z3293 127) 128),(R Z4150 u60 60)⟩,⟨(R u18 Z1088 18),(R u98 Z2160 98),Z3641,(R u18 Z1088 18)⟩⟩,⟨⟨Z310,(R (R Z1393 u95 95) u123 123),(R Z2456 u64 64),(R Z3916 u60 60)⟩,⟨Z660,Z1763,(R Z2800 u120 120),(R Z4048 u60 60)⟩,⟨Z926,(R Z1984 u55 55),Z3382,Z926⟩,⟨(R (R Z1154 u31 31) u55 55),Z2223,Z3722,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),(R (R Z1469 u31 31) u61 61),(R u34 (R u18 Z2551 18) 34),(R (R Z3938 u60 60) u76 76)⟩,⟨(R Z748 u31 31),(R u34 Z1810 34),(R (R Z2960 u123 123) u125 125),Z4106⟩,⟨(R u18 Z981 18),(R u56 Z2031 56),Z3505,(R u18 Z981 18)⟩,⟨(R u56 (R u32 Z1200 32) 56),Z2285,Z3773,(R u56 (R u32 Z1200 32) 56)⟩⟩,⟨⟨(R u73 (R u65 Z452 65) 73),(R u32 Z1514 32),(R (R Z2641 u119 119) u123 123),Z3970⟩,⟨Z784,Z1868,(R u128 Z3114 128),Z4126⟩,⟨Z1039,(R u73 Z2100 73),Z3587,Z1039⟩,⟨(R u73 Z1271 73),(R Z2354 u62 62),Z3830,(R u73 Z1271 73)⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u67 67) u76 76),Z1344,(R u63 Z2392 63),Z3896⟩,⟨Z632,(R u34 (R u1 Z1668 1) 34),(R (R Z2747 u119 119) u125 125),Z4024⟩,⟨(R u18 Z890 18),(R u98 Z1936 98),Z3318,(R Z4156 u60 60)⟩,⟨(R u82 Z1109 82),Z2174,Z3661,(R u82 Z1109 82)⟩⟩,⟨⟨Z317,(R u32 Z1400 32),(R u128 Z2473 128),(R Z3920 u76 76)⟩,⟨Z694,Z1768,(R (R u56 (R Z2880 u55 55) 56) u64 64),Z4055⟩,⟨Z937,(R (R Z2005 u111 111) u119 119),Z3462,Z937⟩,⟨(R Z1176 u95 95),Z2236,Z3735,(R Z1176 u95 95)⟩⟩,⟨⟨Z388,Z1478,(R u98 (R u82 Z2577 82) 98),Z3945⟩,⟨Z755,(R u98 Z1827 98),(R (R Z2991 u60 60) u62 62),Z4111⟩,⟨(R u82 Z1000 82),Z2052,Z3536,(R u82 Z1000 82)⟩,⟨(R (R Z1234 u96 96) u120 120),(R Z2302 u61 61),Z3799,(R (R Z1234 u96 96) u120 120)⟩⟩,⟨⟨Z518,Z1534,Z2647,Z3974⟩,⟨(R u32 Z789 32),Z1880,(R Z3121 u123 123),Z4133⟩,⟨Z1048,(R u73 Z2109 73),Z3596,Z1048⟩,⟨(R u73 Z1280 73),Z2362,Z3842,(R u73 Z1280 73)⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R Z1364 u31 31) u59 59),(R u63 Z2399 63),Z3902⟩,⟨(R u73 Z645 73),(R u98 Z1736 98),(R (R Z2752 u119 119) u125 125),Z4034⟩,⟨(R u82 Z909 82),(R u98 Z1943 98),Z3327,(R Z4165 u60 60)⟩,⟨(R u82 Z1120 82),(R Z2193 u59 59),Z3684,(R u82 Z1120 82)⟩⟩,⟨⟨Z322,Z1424,Z2499,(R Z3926 u76 76)⟩,⟨Z713,Z1780,Z2912,Z4060⟩,⟨Z950,Z2011,Z3467,Z950⟩,⟨(R (R Z1181 u95 95) u119 119),Z2252,Z3749,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z403,(R (R Z1495 u95 95) u125 125),Z2594,Z3956⟩,⟨(R (R Z775 u95 95) u111 111),(R u98 Z1837 98),Z2998,Z4115⟩,⟨(R u82 Z1011 82),Z2065,Z3543,(R u82 Z1011 82)⟩,⟨Z1248,(R (R Z2326 u111 111) u125 125),Z3806,Z1248⟩⟩,⟨⟨Z530,(R Z1550 u96 96),Z2681,(R Z3979 u60 60)⟩,⟨(R u32 Z794 32),(R (R Z1900 u69 69) u97 97),(R u128 Z3217 128),Z4138⟩,⟨Z1064,(R u34 Z2128 34),Z3617,Z1064⟩,⟨(R u18 Z1299 18),Z2368,Z3861,(R u18 Z1299 18)⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),(R Z1388 u95 95),Z2446,Z3909⟩,⟨(R u73 Z651 73),Z1746,(R Z2778 u62 62),Z4041⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),Z1965,Z3335,(R u82 (R (R Z916 u66 66) u81 81) 82)⟩,⟨Z1135,(R (R Z2217 u111 111) u123 123),Z3706,Z1135⟩⟩,⟨⟨Z336,Z1452,Z2525,(R Z3931 u76 76)⟩,⟨Z724,(R (R Z1796 u67 67) u97 97),(R (R Z2938 u59 59) u61 61),(R Z4101 u62 62)⟩,⟨(R (R Z966 u67 67) u81 81),Z2020,Z3493,(R (R Z966 u67 67) u81 81)⟩,⟨(R u32 Z1190 32),(R Z2275 u76 76),Z3762,(R u32 Z1190 32)⟩⟩,⟨⟨(R u73 (R u65 Z446 65) 73),Z1500,Z2623,Z3963⟩,⟨(R u32 Z780 32),Z1854,Z3016,(R Z4122 u60 60)⟩,⟨Z1027,Z2093,Z3575,Z1027⟩,⟨Z1262,Z2331,Z3816,Z1262⟩⟩,⟨⟨(R u73 Z551 73),(R u32 Z1620 32),Z2700,Z3993⟩,⟨Z807,Z1905,Z3223,Z4142⟩,⟨(R u18 Z1077 18),(R u98 Z2151 98),Z3632,(R u18 Z1077 18)⟩,⟨(R u82 Z1323 82),Z2377,Z3880,(R u82 Z1323 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
