import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s2577184 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 16980123829) (lf 16980549869) (lf 131954281152576)) (node (lf 963853893275631750) (lf 1695823) (lf 3522881) (lf 138553901154406)) (node (lf 127005875298439) (lf 1859683) (lf 3416479) (lf 127005875298439)) (node (lf 7852171315) (lf 1974447) (lf 15435874339) (lf 7852171315))) (node (node (lf 11208417415) (lf 680003) (lf 3285391) (lf 16107724912)) (node (lf 6107127827) (lf 120410953375891) (lf 3490135) (lf 6107127827)) (node (lf 58827831861259) (lf 1612345848116297798) (lf 102264782405656) (lf 58827831861259)) (node (lf 1396146674501730326) (lf 1666395641519816786) (lf 117659421818926) (lf 1396146674501730326))) (node (node (lf 3422724115) (lf 1630279) (lf 3473695) (lf 119861129461846)) (node (lf 19193905174) (lf 12617996333166656798742) (lf 3539303) (lf 19193905174)) (node (lf 166029410254886) (lf 136905372803303) (lf 1335324) (lf 166029410254886)) (node (lf 66524279136281) (lf 68727329415221) (lf 119858981978166) (lf 66524279136281))) (node (node (lf 1237015) (lf 50033081294923) (lf 3408183) (lf 138553095848026)) (node (lf 1482921) (lf 14698569931) (lf 3391859) (lf 1482921)) (node (lf 63225878470707) (lf 1630361895557480490) (lf 16912449564) (lf 63225878470707)) (node (lf 136901614182553) (lf 13872528070710125199416) (lf 15369453626) (lf 136901614182553)))) (node (node (node (lf 1597575) (lf 1581121) (lf 1056863) (lf 13825065027)) (node (lf 48932092846103) (lf 647245) (lf 3293509) (lf 138554169589866)) (node (lf 11879653543) (lf 8634112179769926238370) (lf 3359103) (lf 11879653543)) (node (lf 16443154611) (lf 1892559) (lf 16107462768) (lf 16443154611))) (node (node (lf 2885902347) (lf 1728707) (lf 3416479) (lf 16644595832)) (node (lf 120409073868947) (lf 8929188018558074372242) (lf 3440987) (lf 120409073868947)) (node (lf 129204227498123) (lf 15638257891) (lf 113259898847256) (lf 129204227498123)) (node (lf 100617327796375) (lf 134706483716307) (lf 126455514972206) (lf 100617327796375))) (node (node (lf 3422773267) (lf 12027664488512300269574) (lf 3260709) (lf 128657222615126)) (node (lf 319523) (lf 14430126230) (lf 3342697) (lf 319523)) (node (lf 792729753094504590) (lf 136905372803241) (lf 12885426204) (lf 792729753094504590)) (node (lf 66524279021593) (lf 139104933028083) (lf 128655075131446) (lf 66524279021593))) (node (node (lf 3691175955) (lf 99739700883462732043010058) (lf 3522871) (lf 16107044965)) (node (lf 1876149) (lf 1794261) (lf 3539315) (lf 1876149)) (node (lf 102816619602099) (lf 1941613) (lf 12482723875) (lf 102816619602099)) (node (lf 172627285393434) (lf 16712106216) (lf 133053390143546) (lf 172627285393434)))) (node (node (node (lf 1335443) (lf 21475885121) (lf 8658067521) (lf 14630469699)) (node (lf 1269787) (lf 50033618231379) (lf 3342667) (lf 136355683172466)) (node (lf 15637881001) (lf 860261) (lf 3473791) (lf 15637881001)) (node (lf 2007221) (lf 1974385) (lf 16912449571) (lf 2007221))) (node (node (lf 11476787339) (lf 1679555) (lf 3547567) (lf 119860592590926)) (node (lf 981886983751221386) (lf 1745107) (lf 3318163) (lf 981886983751221386)) (node (lf 8633859947400709554314) (lf 15504007367) (lf 15369175064) (lf 8633859947400709554314)) (node (lf 100617260679318) (lf 134156727894226) (lf 136351119769646) (lf 100617260679318))) (node (node (lf 14161207443) (lf 118210990497927) (lf 3359023) (lf 138552827412566)) (node (lf 1368227) (lf 66526426882073) (lf 3244397) (lf 1368227)) (node (lf 132504104607919) (lf 8855486620552901755048) (lf 14630469660) (lf 132504104607919)) (node (lf 106115288719513) (lf 9298262528114529304756) (lf 138550679928886) (lf 106115288719513))) (node (node (lf 100615582834835) (lf 129207314768011) (lf 3506491) (lf 16643981413)) (node (lf 56628003282983) (lf 2072781) (lf 3408249) (lf 56628003282983)) (node (lf 133603213631667) (lf 68727060930605) (lf 1597603) (lf 133603213631667)) (node (lf 12550824091) (lf 16712007864) (lf 13087801408) (lf 12550824091)))) (node (node (node (lf 4765048839) (lf 1581233) (lf 3162371) (lf 15436636262)) (node (lf 6107144219) (lf 102157552558725185994768402) (lf 3539279) (lf 6107144219)) (node (lf 58827026571307) (lf 1908965) (lf 10200834072) (lf 58827026571307)) (node (lf 31339772698647) (lf 1657395039200706664) (lf 105564793733166) (lf 31339772698647))) (node (node (lf 13624500363) (lf 1876169) (lf 3522845) (lf 131955220676686)) (node (lf 19193348118) (lf 48934106587159) (lf 3408231) (lf 19193348118)) (node (lf 1417387) (lf 66528037642343) (lf 133051108442136) (lf 1417387)) (node (lf 35737953558569) (lf 2007157) (lf 12214362166) (lf 35737953558569))) (node (node (lf 7748434236364146507923) (lf 8486430125394151096454) (lf 3506479) (lf 128657491050586)) (node (lf 10773348927599370633250) (lf 12765570287405265141786) (lf 3441009) (lf 10773348927599370633250)) (node (lf 32439284441139) (lf 58830516477995) (lf 15704342556) (lf 32439284441139)) (node (lf 136902151184565) (lf 66528305946681) (lf 113262180548666) (lf 136902151184565))) (node (node (lf 118209782161559) (lf 7315497035) (lf 3408193) (lf 128658296356966)) (node (lf 100617059377319) (lf 778331) (lf 3187075) (lf 100617059377319)) (node (lf 8929061901273753084066) (lf 9298240007367613317292) (lf 14362632278) (lf 8929061901273753084066)) (node (lf 12953542829) (lf 1711438235534524524) (lf 12885729344) (lf 12953542829))))) (node (node (node (node (lf 1138823) (lf 16980123821) (lf 16980549869) (lf 133053792796736)) (node (lf 1253401) (lf 5302214727) (lf 3547567) (lf 131957099724906)) (node (lf 8486285992611741450374) (lf 63229100089443) (lf 3441021) (lf 8486285992611741450374)) (node (lf 12416622771) (lf 1925351) (lf 15436374118) (lf 12416622771))) (node (node (lf 13355901063) (lf 811075) (lf 3293443) (lf 16241279043)) (node (lf 3959644171) (lf 133605092909203) (lf 3539287) (lf 3959644171)) (node (lf 90067113590792198824411146) (lf 1612345848116297766) (lf 105563317338136) (lf 90067113590792198824411146)) (node (lf 1396146124410372118) (lf 1666395641519816754) (lf 119858445107246) (lf 1396146124410372118))) (node (node (lf 1812127763) (lf 56630687948871) (lf 3490079) (lf 14362124374)) (node (lf 157236471218198) (lf 12617996332616565440534) (lf 3178857) (lf 157236471218198)) (node (lf 20267261994) (lf 136904835915977) (lf 11677319196) (lf 20267261994)) (node (lf 35737953542169) (lf 68727597867093) (lf 12214640694) (lf 35737953542169))) (node (node (lf 1677910023) (lf 58829979639883) (lf 3424567) (lf 15436914790)) (node (lf 1876137) (lf 14698569883) (lf 3424627) (lf 1876137)) (node (lf 63225610002451) (lf 15772442827) (lf 11678277678) (lf 63225610002451)) (node (lf 7084382990303170461848) (lf 13872528070710125068344) (lf 126456320278586) (lf 7084382990303170461848)))) (node (node (node (lf 1204363) (lf 21475369016) (lf 25636634718) (lf 13826023502)) (node (lf 10330573028832560988180) (lf 925775) (lf 3342661) (lf 133057014022256)) (node (lf 12416524455) (lf 8929260084949279064226) (lf 3383707) (lf 12416524455)) (node (lf 1515701) (lf 1892527) (lf 16241680498) (lf 1515701))) (node (node (lf 5033385995) (lf 1859779) (lf 3449251) (lf 16912449603)) (node (lf 120409073868939) (lf 8929206032956583854226) (lf 3473755) (lf 120409073868939)) (node (lf 102816082649227) (lf 128108608643271) (lf 117657945423896) (lf 102816082649227)) (node (lf 101167352135846) (lf 134706483716275) (lf 128654538260526) (lf 101167352135846))) (node (node (lf 12013707411) (lf 118211393167559) (lf 3326245) (lf 131955757547606)) (node (lf 352291) (lf 14430027926) (lf 3391851) (lf 352291)) (node (lf 106114751783085) (lf 132506789159081) (lf 1597468) (lf 106114751783085)) (node (lf 106115288719541) (lf 136905641320629) (lf 131953610063926) (lf 106115288719541))) (node (node (lf 5838659603) (lf 129207314784459) (lf 3359035) (lf 16108003440)) (node (lf 1026919682631073954) (lf 1794253) (lf 3277173) (lf 1026919682631073954)) (node (lf 100617462112403) (lf 68727060930667) (lf 12483584058) (lf 100617462112403)) (node (lf 172627285327898) (lf 136905574121656) (lf 136351925076026) (lf 172627285327898)))) (node (node (node (lf 1597587) (lf 175930450911288) (lf 8658034801) (lf 14631329882)) (node (lf 1946378259) (lf 63228026216531) (lf 3408207) (lf 138554706460786)) (node (lf 1044936280432255142) (lf 893029) (lf 3506559) (lf 1044936280432255142)) (node (lf 1499191) (lf 70926084186217) (lf 16912769148) (lf 1499191))) (node (node (lf 13624270987) (lf 1745091) (lf 3383707) (lf 15369617486)) (node (lf 156132597514260) (lf 16443416787) (lf 3514795) (lf 156132597514260)) (node (lf 8633913990596238000266) (lf 15504007335) (lf 126454038577176) (lf 8633913990596238000266)) (node (lf 1515577) (lf 134156727894194) (lf 138550143057966) (lf 1515577))) (node (node (lf 12013756563) (lf 127008023109831) (lf 3408175) (lf 14630559834)) (node (lf 1400995) (lf 66526426865689) (lf 3342701) (lf 1400995)) (node (lf 132504104607917) (lf 1925227) (lf 827420) (lf 132504104607917)) (node (lf 136902151184567) (lf 9298276040562678857908) (lf 105565599039546) (lf 136902151184567))) (node (node (lf 118207768879251) (lf 8634004080183119200394) (lf 3522875) (lf 16644874360)) (node (lf 30239724199943) (lf 138553096569036) (lf 3424633) (lf 30239724199943)) (node (lf 133602945163411) (lf 110016824881924623227781164) (lf 13825064995) (lf 133602945163411)) (node (lf 12550758555) (lf 136905574121656) (lf 113262583201856) (lf 12550758555)))) (node (node (node (lf 10134610055) (lf 12953526449) (lf 3187075) (lf 15704342595)) (node (lf 50029725442067) (lf 120410953392339) (lf 3162451) (lf 50029725442067)) (node (lf 32438747488267) (lf 1941733) (lf 10939990040) (lf 32438747488267)) (node (lf 30239992635415) (lf 132506990739632) (lf 11677491246) (lf 30239992635415))) (node (node (lf 113811198697611) (lf 1745101) (lf 3359007) (lf 133054732320846)) (node (lf 157236471218198) (lf 47834326425623) (lf 3424615) (lf 157236471218198)) (node (lf 1450157) (lf 66527500754985) (lf 136349643374616) (lf 1450157)) (node (lf 35737953558553) (lf 68727597867123) (lf 13087719478) (lf 35737953558553))) (node (node (lf 15944596496403) (lf 15638012103) (lf 3522863) (lf 131956025983066)) (node (lf 1417379) (lf 1558297154224275482) (lf 3457393) (lf 1417379)) (node (lf 63225610018867) (lf 1630362445917470794) (lf 16107044892) (lf 63225610018867)) (node (lf 136901614280857) (lf 70926621024345) (lf 117660227125306) (lf 136901614280857))) (node (node (lf 118209782145171) (lf 893005) (lf 3440961) (lf 131956831289446)) (node (lf 100616656707719) (lf 6376054863) (lf 3219847) (lf 100616656707719)) (node (lf 8929043885775664726162) (lf 1974507) (lf 14630469667) (lf 8929043885775664726162)) (node (lf 16980123835) (lf 208915800236148) (lf 15369502784) (lf 16980123835))))) (node (node (node (node (lf 1204359) (lf 138550948823212) (lf 2072821) (lf 136352327729216)) (node (lf 48929945346069) (lf 1504253957890457670) (lf 3178821) (lf 133056611369066)) (node (lf 1384489) (lf 106994141370980030466244642) (lf 3473789) (lf 1384489)) (node (lf 1482931) (lf 1925327) (lf 15704809578) (lf 1482931))) (node (node (lf 13356032135) (lf 1630403) (lf 3326211) (lf 16241942642)) (node (lf 6107127819) (lf 133605361344659) (lf 3359067) (lf 6107127819)) (node (lf 102816082665643) (lf 1612345848116068390) (lf 10201096216) (lf 102816082665643)) (node (lf 101717107957927) (lf 1666395641519685682) (lf 11677769774) (lf 101717107957927))) (node (node (lf 3422740499) (lf 47834057990151) (lf 3522847) (lf 15369683030)) (node (lf 1581209) (lf 118211661586583) (lf 3228009) (lf 1581209)) (node (lf 20267261990) (lf 136904835915945) (lf 12214255644) (lf 20267261990)) (node (lf 66524816023593) (lf 68727597867061) (lf 15369420854) (lf 66524816023593))) (node (node (lf 3691192343) (lf 50033081278475) (lf 3473719) (lf 15704342629)) (node (lf 1482925) (lf 120410684874907) (lf 3473779) (lf 1482925)) (node (lf 92484965266054652776169490) (lf 15772442795) (lf 12214255651) (lf 92484965266054652776169490)) (node (lf 1531963) (lf 13872528070709319761976) (lf 128655343566906) (lf 1531963)))) (node (node (node (lf 1335435) (lf 175930450911288) (lf 8658067577) (lf 14362001475)) (node (lf 12416393367) (lf 925773) (lf 3211591) (lf 136355548954736)) (node (lf 15637749927) (lf 8929278099347788546210) (lf 3408255) (lf 15637749927)) (node (lf 16443187381) (lf 1695919) (lf 16643981347) (lf 16443187381))) (node (node (lf 5033517067) (lf 1459221260487196738) (lf 3482023) (lf 16913031292)) (node (lf 102264984453258) (lf 5973385299) (lf 3490139) (lf 102264984453258)) (node (lf 129205167055019) (lf 15638257863) (lf 119856968712216) (lf 129205167055019)) (node (lf 101167352135830) (lf 134706483585203) (lf 131953073193006) (lf 101167352135830))) (node (node (lf 10403111059) (lf 127007486189767) (lf 3244331) (lf 133055269191766)) (node (lf 417827) (lf 118211594469526) (lf 3457387) (lf 417827)) (node (lf 132503030849709) (lf 136904835670185) (lf 13825064988) (lf 132503030849709)) (node (lf 136901614297269) (lf 139104933028053) (lf 133053121708086) (lf 136901614297269))) (node (node (lf 3691175943) (lf 129207314800843) (lf 3391803) (lf 16241279077)) (node (lf 1368103) (lf 2072795) (lf 3252619) (lf 1368103)) (node (lf 133603213615283) (lf 68726792478797) (lf 12885426211) (lf 133603213615283)) (node (lf 1414162721943142426) (lf 16712106168) (lf 138550948364346) (lf 1414162721943142426)))) (node (node (node (lf 873787397950750854) (lf 12953526449) (lf 8658034753) (lf 1876163)) (node (lf 1946378251) (lf 50033618214931) (lf 3457359) (lf 138555109113976)) (node (lf 1400875) (lf 958565) (lf 3539327) (lf 1400875)) (node (lf 31339772796967) (lf 7584194665) (lf 100067235512366) (lf 31339772796967))) (node (node (lf 11476885643) (lf 1679561) (lf 3424537) (lf 126457662455886)) (node (lf 156132597514260) (lf 2007253) (lf 3309923) (lf 156132597514260)) (node (lf 1417261) (lf 1044962122311188646) (lf 128653061865496) (lf 1417261)) (node (lf 35737953558581) (lf 134156727763122) (lf 102266795671606) (lf 35737953558581))) (node (node (lf 14161240211) (lf 118211393151111) (lf 3440943) (lf 15369715802)) (node (lf 1466531) (lf 1794139) (lf 3285391) (lf 1466531)) (node (lf 132504104607913) (lf 59930565173291) (lf 1875996) (lf 132504104607913)) (node (lf 136901614297257) (lf 2039929) (lf 12482797626) (lf 136901614297257))) (node (node (lf 100615582834823) (lf 8634058123378647646346) (lf 3350935) (lf 16912449637)) (node (lf 56628540203047) (lf 6376087639) (lf 3449251) (lf 56628540203047)) (node (lf 133603213598867) (lf 139104396091565) (lf 13825761358) (lf 133603213598867)) (node (lf 102816283967642) (lf 2072701) (lf 117660629778496) (lf 102816283967642)))) (node (node (node (lf 11208351879) (lf 581699) (lf 3227907) (lf 15705071722)) (node (lf 50031738724379) (lf 133605361361107) (lf 3359063) (lf 50031738724379)) (node (lf 58827831894059) (lf 2007269) (lf 95667712540696) (lf 58827831894059)) (node (lf 1396146674501828646) (lf 1990771) (lf 13087653934) (lf 1396146674501828646))) (node (node (lf 95667109314694) (lf 1876181) (lf 3408159) (lf 136353267253326)) (node (lf 157236471218198) (lf 12617996333166656897094) (lf 3457383) (lf 157236471218198)) (node (lf 1941677) (lf 13282160193960349040680) (lf 138548666662936) (lf 1941677)) (node (lf 66524816023607) (lf 66528306159701) (lf 113261912113206) (lf 66524816023607))) (node (node (lf 46731190542357) (lf 15570903238) (lf 3277107) (lf 133055537627226)) (node (lf 1482915) (lf 1558297154224209946) (lf 3482023) (lf 1482915)) (node (lf 63225878454323) (lf 1630362445917470762) (lf 16241279004) (lf 63225878454323)) (node (lf 136902151184553) (lf 70926621024313) (lf 119859250413626) (lf 136902151184553))) (node (node (lf 118209782145159) (lf 1679563) (lf 3473729) (lf 133056342933606)) (node (lf 127005875314855) (lf 778327) (lf 3375485) (lf 127005875314855)) (node (lf 8929061900174174208146) (lf 1974503) (lf 14631067738) (lf 8929061900174174208146)) (node (lf 16980074677) (lf 208915800236140) (lf 126456722931776) (lf 16980074677))))) (node (node (node (node (lf 1335431) (lf 138551351476396) (lf 2072813) (lf 138551351017536)) (node (lf 3825410071) (lf 113813011087502) (lf 3195205) (lf 136355146301546)) (node (lf 7046766631) (lf 133606435250403) (lf 3539325) (lf 7046766631)) (node (lf 12148170901) (lf 1925295) (lf 16107044899) (lf 12148170901))) (node (node (lf 204807) (lf 1663171) (lf 3350935) (lf 16643981379)) (node (lf 6107389979) (lf 8043744303020015894674) (lf 3391835) (lf 6107389979)) (node (lf 129205167038635) (lf 1612345298024710182) (lf 13087473688) (lf 129205167038635)) (node (lf 101717107957911) (lf 1666395090623021106) (lf 15369355310) (lf 101717107957911))) (node (node (lf 5570224147) (lf 56630151012359) (lf 3178789) (lf 126458199326806)) (node (lf 1573016) (lf 14430126278) (lf 3309929) (lf 1573016)) (node (lf 166029410254886) (lf 136905372803273) (lf 12482723868) (lf 166029410254886)) (node (lf 66524816023577) (lf 112434676557187076642734132) (lf 126456051843126) (lf 66524816023577))) (node (node (lf 5838675991) (lf 58829979607051) (lf 3506487) (lf 15705350250)) (node (lf 1876141) (lf 120410617757850) (lf 3506547) (lf 1876141)) (node (lf 92487031319405306755432466) (lf 1062978719843958954) (lf 12215148598) (lf 92487031319405306755432466)) (node (lf 172627285393450) (lf 136905641238713) (lf 131953878499386) (lf 172627285393450)))) (node (node (node (lf 1597579) (lf 175930450911288) (lf 8658067569) (lf 14362894422)) (node (lf 101165338640532) (lf 1728595) (lf 3342663) (lf 138554572243056)) (node (lf 12416589993) (lf 827491) (lf 3441023) (lf 12416589993)) (node (lf 1482901) (lf 1080992568866095278) (lf 16644333688) (lf 1482901))) (node (node (lf 10403045515) (lf 1646787) (lf 3514795) (lf 117661569302606)) (node (lf 119857170497674) (lf 7852433491) (lf 3539291) (lf 119857170497674)) (node (lf 129205167022219) (lf 15638257831) (lf 10201374744) (lf 129205167022219)) (node (lf 101167352037526) (lf 133605898215603) (lf 133052584837166) (lf 101167352037526))) (node (node (lf 12013723795) (lf 127008023060679) (lf 3309867) (lf 136353804124246)) (node (lf 811043) (lf 48934106603545) (lf 3539307) (lf 811043)) (node (lf 106114751783081) (lf 9150666052579048063144) (lf 14362001436) (lf 106114751783081)) (node (lf 106115288719529) (lf 139104933028021) (lf 136351656640566) (lf 106115288719529))) (node (node (lf 5838921751) (lf 120410416439435) (lf 3440955) (lf 16242221170)) (node (lf 30239724216359) (lf 2072789) (lf 3375481) (lf 30239724216359)) (node (lf 102816619585683) (lf 68727060930637) (lf 12886237248) (lf 102816619585683)) (node (lf 12550824107) (lf 136905574121656) (lf 12885450816) (lf 12550824107)))) (node (node (node (lf 1105927) (lf 1581241) (lf 8657969217) (lf 15435874371)) (node (lf 3959660571) (lf 63227757748243) (lf 3490127) (lf 3959660571)) (node (lf 32438747504683) (lf 1876195) (lf 10200776728) (lf 32438747504683)) (node (lf 31339772796951) (lf 8657969257) (lf 102266258800686) (lf 31339772796951))) (node (node (lf 13624369291) (lf 1745097) (lf 3391773) (lf 128656685744206)) (node (lf 19059154970) (lf 1761367) (lf 3359079) (lf 19059154970)) (node (lf 7315234859) (lf 1908841) (lf 131951596797976) (lf 7315234859)) (node (lf 31339772813337) (lf 133605831098546) (lf 105565330604086) (lf 31339772813337))) (node (node (lf 14161436819) (lf 127008023044231) (lf 3457327) (lf 126458467762266)) (node (lf 1859747) (lf 1558297154224275530) (lf 3375473) (lf 1859747)) (node (lf 1466419) (lf 59930564976683) (lf 15435874332) (lf 1466419)) (node (lf 136901614297241) (lf 66528306077785) (lf 13087752250) (lf 136901614297241))) (node (node (lf 118207768879239) (lf 630859) (lf 3375425) (lf 16913309820)) (node (lf 56628003266567) (lf 6376087631) (lf 3539321) (lf 56628003266567)) (node (lf 6863008549520194945170) (lf 9298226494919463764140) (lf 14362001443) (lf 6863008549520194945170)) (node (lf 12953542837) (lf 1711438235534524524) (lf 119859653066816) (lf 12953542837)))) (node (node (node (lf 13355835527) (lf 614467) (lf 3260675) (lf 16107044931)) (node (lf 3959644179) (lf 133605361377491) (lf 3424599) (lf 3959644179)) (node (lf 58827026554891) (lf 1892455) (lf 100065759117336) (lf 58827026554891)) (node (lf 1396146674501828630) (lf 63228563054643) (lf 113261375242286) (lf 1396146674501828630))) (node (node (lf 1204243) (lf 1026937276964864194) (lf 3440927) (lf 138552290541646)) (node (lf 19193905178) (lf 12617996333166656897046) (lf 3506535) (lf 19193905178)) (node (lf 1433647) (lf 13282196226605860028456) (lf 286748) (lf 1433647)) (node (lf 31339772715033) (lf 66528306159669) (lf 117659958689846) (lf 31339772715033))) (node (node (lf 116560313360530) (lf 1663051) (lf 3359031) (lf 136354072559706)) (node (lf 1417385) (lf 12765570287405265141786) (lf 3359091) (lf 1417385)) (node (lf 32439284424723) (lf 1630362445917274154) (lf 16643981340) (lf 32439284424723)) (node (lf 136902151184537) (lf 13872528070710125199448) (lf 12483076154) (lf 136902151184537))) (node (node (lf 819738705199775878) (lf 1941709) (lf 3506497) (lf 136354877866086)) (node (lf 100617059360903) (lf 778319) (lf 3391869) (lf 100617059360903)) (node (lf 3825639475) (lf 1974479) (lf 1876131) (lf 3825639475)) (node (lf 16980074669) (lf 208915598835820) (lf 128655746220096) (lf 16980074669))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc8234bc29f058d 0xc8a34cc21d0446 0x12da34dc0c9019e 0x142c21d44b78a16) (w 0x115234ec4770877 0x142c23b469f89ea 0x1a8e34e82108d43 0xf2352c0a70179)) (q (w 0x10c4240403d8062 0x12ec27a843e8903 0x84c217847e8d4f 0x13d4279447f8886) (w 0x1362355c47b0d53 0x114226cc4f309ea 0xce41ef44f38a16 0x10cc284840a8d5b))) (q (q (w 0x1ac628585088d5f 0x12f2235c50b08d5 0x1ad619386b3885a 0x13ba35bc10b0359) (w 0x1ae620586b18d62 0x1a8422846bb8d5a 0x1afe21884448d7b 0x135a360c0f50281)) (q (w 0x11440a146c389e6 0x144c20546c58866 0x102c21885148d8f 0x13742204445888a) (w 0x3d40a246c988ae 0x1b3603081ac8d97 0x2fa03bc0770595 0x4740a146cf814e)))) (q (q (q (w 0x3540ba80148da3 0x1b560de819c8da7 0x5da36bc18d07a5 0x11ac23b46d98306) (w 0x1b7610781e70db7 0x181a36fc4550289 0xed2370c5f705da 0x1a7406046e38792)) (q (w 0x15e400a46e58422 0x10cc27e46e78c1e 0x1bae26e84948dd3 0x118a24bc4b3092d) (w 0x140423c46ed8856 0x1bc610886ef89fe 0x11c2379c50b0949 0x140423646f5885e))) (q (q (w 0x12b237cc43d0def 0x15f400a46f58dea 0x1bcc27e457d8c26 0x164c31680148df7) (w 0x17c42b780148dfb 0x175c2b580148adf 0x8b4213848a8ad7 0x143c20546ff8896)) (q (w 0xbc4177823e8a1f 0x1c0e21684568e03 0x512382c47d028a 0x1662228c43308a2) (w 0x1942383c5f3071a 0xbf4317470985fa 0x3c00980ac8e17 0x1c3e17e85f48e1b))))) (q (q (q (q (w 0x52385c2ff0e15 0x142c22f457f8afe 0x1aae35583e28e23 0x110c0d0842f08cd) (w 0x127e27a849e88cf 0x1c561608713887e 0x10fa24ec50b0939 0x159c00a47178dda)) (q (w 0x137428845678b76 0x51438cc40b08ae 0x116e218845a8e37 0x6f4327471d828a) (w 0x13fa38fc5f50b7e 0x10bc22147218a02 0x2ee38a80ba8e47 0x110c0a2842f08b1))) (q (q (w 0x59c210845c885f 0x15e407541678892 0x164c07544218c8a 0x109c22545798cee) (w 0xf241f6442781b2 0x164e18e83b28897 0xb32392c2a10591 0x1182393c2250452)) (q (w 0xf241d944618dee 0x1cae38282108e53 0x2e2396c501094d 0x1034302472f8e2e) (w 0xd1c38047318822 0x181239ac3f10e67 0x110239bc413082e 0xd0432347398dd6)))) (q (q (q (w 0x1a7c231473b8c96 0x14f420785368d3f 0x1cfe17e85a08e7b 0x3023a0c2fd0c89) (w 0x115e22b842d0882 0x167a38ac7150181 0xbe4320474385fe 0xbf4307474585fa)) (q (w 0x84435085088e8f 0xbe432f45098816 0x1d2619c83248d43 0x193a3a5c2ff0c79) (w 0x11fc060474d85fa 0x158c2ce80148e9f 0x182c2ba80148ac7 0x17e0c3805e8aeb))) (q (q (w 0x61e18b831d0761 0x40a22bc4570289 0x25c2ab475181a2 0x12cc28947538bc6) (w 0x111406044438886 0xc6418e83ea8a27 0x1d5e21684da8eab 0x84a3acc11d03d5)) (q (w 0x1b0c1cc47058e0a 0x138e27a84e28d87 0x83a285c50b09bd 0x137a377c3fb0dde) (w 0x1ba61fd84df8dd2 0x13c23adc4ef07c9 0x13c61f083f70e42 0x67236dc6db03d1)))))) (q (q (q (q (q (w 0x51a3aec1470d3e 0x4743ae469f8d3e 0x4e4098475d82c2 0x13e420c475f83ea) (w 0x36400084470ec3 0x1d9608c811f0ec7 0x2e2270c50109c1 0x6f42ff47678e46)) (q (w 0x1af410847698d0e 0x23b5c4090286 0xe9220cc41b0832 0x1404229441b8776) (w 0x1bc41fd476d88da 0x1dbe07082048de3 0x4742d8477181be 0x10c423947738bd6))) (q (q (w 0x11ce1dd83fa8863 0xc2a3bac0f5064d 0x13f2185c0d7062e 0x10b4232477788d6) (w 0x1dee0de82128ef3 0x11f23adc3390eb5 0x136e10984db085a 0x67a230c4610339)) (q (w 0x1cbe0e080650e5e 0x12f23bec4dd0999 0x5840f447798ef2 0xd7e08e835e8eff) (w 0xb9a265c5010995 0x126a3c0c2270452 0x114c0a1449b89f2 0xeec31f44298852)))) (q (q (q (w 0x1d7e069875e89f3 0xdac1fe478383ea 0x1e1e17f85f28f0b 0x17da3c4c24b0595) (w 0x94165478b85f2 0x1e3e14586008f1b 0x12ea3c8c29f05cd 0x1b0c0a244bb89ea)) (q (w 0x1ade35b87508d87 0xb223c9c2eb047d 0x94143479580f6 0x1e242f94797803a) (w 0xc8c1aa83988f33 0x10a423643558282 0x11b6158823e8853 0xfa41f8818d07a1))) (q (q (w 0x1c3c17f87988f37 0x17c417482eb047e 0x1e4a3ccc5f70bf6 0xbe43cc479d85d2) (w 0xc8c25d86de8f33 0x9742db833701ea 0x17fc18180c700f2 0x180c38383850bfa)) (q (w 0x92c163829f0712 0xba411f87990502 0x1e662f885fb05d6 0x1e7e2fe83030bfd) (w 0xfa23c3c7990f0d 0x1e661fb83370772 0x102426b84fd0732 0x115425e83548f43))))) (q (q (q (q (w 0x10cc215842d09ae 0x68422f846308ca 0x3d420481c10672 0x10ae0c181e286ab) (w 0xd42216c7870f15 0x117e1f483ed0222 0x50a216c42d0e1d 0x1adc0d844638e06)) (q (w 0x149c28d8014897b 0x10cc27e83fc8a37 0x43b084848867 0x16c0138485845a) (w 0x5da013c08b00ba 0xe1c184408b830a 0x57c3b1470f8716 0x6441e9415982b2))) (q (q (w 0xc743cd4761880a 0xc041d9478787d2 0x1e8e145865a8f17 0x7d23d2c1710361) (w 0x40c0d547a782e2 0x362081c0e10396 0x10a40f546ff8dfe 0x153a3d5c11d0f53)) (q (w 0x68a3d6c641013a 0xbd42d1469f8d3e 0xc5c18447af8b42 0x1ec614f82c88613) (w 0x167c3d9c28b0b59 0x1ede1c2837b0f6b 0xa743dcc2b50761 0x1b6e36d8210853b)))) (q (q (q (w 0x1eee1f4811107d9 0xb9a0b3c16701b1 0x7c405647bd84fa 0x19c05e47bf80a6) (w 0x5c41db47c185fa 0x1f16280843c8f87 0x7a43e3c6f9017d 0x102c35883e28f93)) (q (w 0x1432358c3bb07c7 0x1f2e20582d70e5a 0x1f3613082650909 0x7aa3e7c3070761) (w 0x1c5c06047d18df2 0x104410747d3833e 0x1054355820e8fab 0xdde13f83768d57))) (q (q (w 0x10ce16b84330949 0x129a252c36b06b5 0xa4424247c58f8a 0x26416e4295852a) (w 0x1374255448584c6 0xd8416b84cd899a 0x25c05e47d784c6 0x102c22180be8fb3)) (q (w 0xe8425984e68887 0x5c41d944e7895a 0xee40ab83b48fb7 0x1c5e38b819e8fbb) (w 0x1f7e15f87130181 0x1e9a3f0c4450179 0x122c11647e3825e 0x1f96286840a8917))))))) (q (q (q (q (q (q (w 0x1f9e1fc84ff0a02 0x1432222c4450d49 0x128227fc4ff0a02 0x13fc1fe44a18966) (w 0x10c428a44ff8816 0x137424a82848fd3 0x1f5226ec511092b 0x120c23447eb8902)) (q (w 0xb1c01182c888d3 0x137626e840a8fdb 0x1fbe3f68259058d 0x6b43f8c0210ea1) (w 0xa2c2cf47f38356 0x1446288840a8feb 0x6ac0d680e10fe1 0x1fde03780bc8fe3))) (q (q (w 0x6ba3fcc3390641 0x73c0d547fb821e 0x1ffe037819e8ffb 0x7b2400c34107d1) (w 0x4341a84803814e 0x201e05382dc900b 0xf4a244c4890459 0x20261d883b70312)) (q (w 0xc841938107067d 0x12b625984ac820f 0x102a259c0ab05cd 0x16b23f4c1e90fd2) (w 0xb1a405c5a90ff2 0x3b4191480d84a6 0x204604c82da901f 0x102c2868501094e)))) (q (q (q (w 0x2fa409c5430a1b 0x129e2538501087a 0xc2a40ac1d307d9 0x12c02f430b8456) (w 0x17e06b83088097 0xa9a0bec0d502f9 0xc741e842a78452 0xc3606b830c8613)) (q (w 0xaaa0bdc0d502f5 0x34c09942ab8452 0x4c606981308267 0x962154c2290551) (w 0x3540bc4259844a 0x5de06a817682f3 0xf4a1e8c31d0dad 0x89c13a43d3863a))) (q (q (w 0x9ce113827284eb 0xd421a7c319069d 0xc6c1bc43518632 0x1b5e06a86d886f3) (w 0x1d8236cc0d70e1d 0x104c356470f856a 0xcf6188833c8d5b 0xcfa134c21f04d1)) (q (w 0xc541e3433f8622 0x5960668164862b 0xa621b9c31306e5 0x32c09142998442) (w 0x92610e82488247 0x1a92067c0cf0609 0x354045430585f2 0x37606e81028117))))) (q (q (q (q (w 0x1f32081c0cb0ec9 0x88414a43c7843e 0x1a963aa8734852b 0x239ac4110a11) (w 0x109400044238846 0x107620e8000884b 0x362000c41f0001 0x112406c441f888e)) (q (w 0x8b6243822c81b3 0x10da205c5150815 0x13d421a44378a02 0x10e62418438886b) (w 0x1312116c4fb0459 0x13b420e444789da 0x626a8000883b 0x108a06cc4d501b1))) (q (q (w 0x12c424444238962 0x109623a84248893 0x52068c0d10029 0x34c00a40d781ae) (w 0x35606a801481a7 0x5206dc0db0029 0x162c00a44758b06 0x121e2c480148907)) (q (w 0x52244c5410029 0x161400a44b18b1e 0x1e00380ea802b 0x3aa006c00d01d5) (w 0x15c407540118022 0xc3c11180ce81d7 0xc3e30a857e819f 0xc32262c22b00bd)))) (q (q (q (w 0xc5c36c430d862e 0x13b618e870e89ab 0x3aa06bc22b01ad 0x186423a40eb8c2a) (w 0x120e312848288eb 0x1222243c621090d 0x18a425844898a96 0x5630e80148963)) (q (w 0x7a227ac2fd0fed 0x2740f444fb8dee 0x167402f83b08a03 0x8fc15a85158f6e) (w 0xe622a0c59d0b4e 0xac42a045718eae 0x15062ce85a7047e 0x3522bfc0570765))) (q (q (w 0xa9a2c1c00d000e 0x168a2bfc3b10afe 0xbe4409458585f2 0x145628a85a3051e) (w 0x1f2a2c4c72d0fc9 0x1c042d9458b84c6 0x163e2d3859d081a 0x165430ac0650fa5)) (q (w 0x166406281d30a3a 0x55c38085b30822 0x6cc20485a70b3a 0xecc2c785b107da) (w 0x14543db859d00be 0x163e19d86fe8a2b 0x1b6600280510979 0x1c3e00580550f05)))))) (q (q (q (q (q (w 0x14523b0c6af08ed 0x13f41fd476589da 0xbe42d987cb8d5e 0xee43b283c90b46) (w 0x1c8c36747658a2a 0x1f223e6c2f90d8e 0x55c0fd8597014e 0x10542d98599076e)) (q (w 0x167402f85b1081a 0x1f023fbc4090f6e 0x147404c84850f8a 0xdfc2cf8543018a) (w 0x16ac1bf87ef0b42 0x16b42cc87b70b3a 0xf242d9840f0822 0xb7a3fbc4090fee))) (q (q (w 0x165c0538263094e 0x16b41bf81fb0b3e 0x105420985b30b32 0x165e20485b1081a) (w 0xb5c2a18099094d 0x168c1bf859f04c6 0x103c2d6828f0b56 0xa3c2cb83c90b66)) (q (w 0x14543b284090fee 0x14562d187b70b56 0x14522cbc0670181 0x10f228ac54105d6) (w 0x26427a44fb89f6 0x1d9615887b88a83 0x1ee61d982b3076d 0x12aa3e9c06f0fa5)))) (q (q (q (w 0x1ce405f4495892a 0x20342cf47f7850a 0x1212409c2f70f5e 0xdf43da45898b12) (w 0x121228ac5150712 0x205e04c84a7894e 0x84a40cc0670a25 0x1c2b147618ec2)) (q (w 0xed22b1c00d0022 0x55c3c5481b851e 0x13fe1b584fe8f17 0x6aa40ec5ab0b5a) (w 0x1d7c3d3481f8212 0xeec3e5475f82e2 0x16cc28a85af1043 0x16742d3823f05de))) (q (q (w 0x8fc17485a305f2 0xb6a411c59d0b4e 0x208c2d848258df6 0x204e40985a29047) (w 0x117a286c2930a19 0x16742d3823f056a 0x98c21948279046 0xe242d5859f06d6)) (q (w 0x10ce2d982930706 0x10cc2d0832d058d 0xac4177882707d2 0x8fc17485a3056a) (w 0x14542d7859d0b4e 0x117a219c5ad1046 0xac417484331026 0x16742d3823f056a))))) (q (q (q (q (w 0x12b425f44339046 0x98c121832105ae 0x204e1bf87ee897f 0x14542d7850d0b42) (w 0x150c17485a30562 0x8fc15a84331002 0x1436411859d0b4e 0x169c0ec81dd0ac5)) (q (w 0x1f043e282da904f 0x20a6062851d0132 0x200428688130f5d 0xad415888230866) (w 0x16742d3823f05d2 0x143641283fa8867 0x150c3d7c0990885 0x208e03082ca9027))) (q (q (w 0x1f7a366c1570d99 0x2ea3efc2d100ce 0x25c05f48258486 0xdc41b786fe9057) (w 0xdc614782c886df 0x168a36cc0570db1 0x139c16b46ff9026 0x204e12082cc89cf)) (q (w 0x134a2b1c5a70ac5 0xdac1fb44d3884e 0x90414782c6905b 0xb1c02882aa905f) (w 0x65c0b248318596 0x111e22384d0832f 0x302268c24f058d 0xeec416483380c2)))) (q (q (q (w 0x12e025808e906b 0x1fc2047c06f0181 0xf4a3f8c3d307a2 0x95c16548378322) (w 0x7d40c2817a84af 0x20ee128823e9073 0x16cc2d884730b5d 0xfea41ec7e50e42)) (q (w 0x3142cc87d507b2 0xa3c15e82d10a3a 0x16a402f82431012 0x120424f872106fa) (w 0xdec205850f0fca 0x16cc2d885a70b3a 0x20f428a82370b42 0x1c3e02b870e907f))) (q (q (w 0x83241fc83f0f65 0xf141e1836f038a 0x20c20e2c3fd07f6 0xdc2420c237049e) (w 0xdc6289858b00c2 0xc04120824f1015 0x169c14f8809058e 0x12ec1bd82370b62)) (q (w 0x18402f80c1087e 0x202416382c9049e 0x8d411b82f3053e 0x167441f883d0a2a) (w 0xdec3d9480b8b4e 0x20fe0b881aa907b 0x202c37fc2ed0dfd 0x6bc0c1817c9017)))))))) (q (q (q (q (q (q (q (w 0x90c14248438362 0x95e03e8256908b 0x1e6a423c2b50f35 0xfb2424c237068e) (w 0x77c1f8484b8612 0x213e0308512909b 0x214622484c7020d 0x1eca429c3830615)) (q (w 0x168c17584331092 0xe8242ac5a71016 0x215242bc50f09c6 0x6c242ac5a305da) (w 0x644184485982de 0x21760ea83f090b7 0x8ec219485f868a 0x384184423b846e))) (q (q (w 0xd043d9443386a2 0x8ec40585a70f36 0x90c41885a090c3 0xcdc3c348638482) (w 0x143c25d88630642 0xb5443085a90606 0x215441e85ab0b5e 0x1eca430c23b1016)) (q (w 0x111c1b947b386fa 0x9ec1ca8137020e 0x132c190835b06c2 0x218c28787e50976) (w 0xfd43d985a90606 0x16ac131823b10c2 0x202c1ea85a5107a 0x8ee2d7885505aa)))) (q (q (q (w 0x2f21cac2a5076d 0x184166444780ca 0xda410d839a8b4b 0x13f43ea83f70b32) (w 0xee40d986af08ee 0x16b41a383e907e2 0x202c11d85150516 0x1edc1c747b38b66)) (q (w 0xfa41a183470502 0x8ec28a87b30792 0xf3422f423b9016 0xd043a843cd846e) (w 0x92c41847b38692 0x8b424647b7846e 0x12361518794845b 0x11b23cac17503e9))) (q (q (w 0x11740b2446d84fa 0x1f561a1825c82cb 0xb1a405c293057d 0x1d6a41ec24b0546) (w 0x1bd40f5475b8d5e 0xa7c12582c68deb 0xe141bf881c90ab 0x8ee11d859f0b66)) (q (w 0x204235cc6b907c9 0x207612582c7051e 0xfb211dc6ff0475 0xf3c1f546ff879e) (w 0x54c0aa88270ac6 0x209e149882882a7 0xdec2d588170a85 0x20a611d840f0b5a))))) (q (q (q (q (w 0x2186164808d018d 0x139c14782930b42 0x16bc1cd830302a6 0x98c1dc83c90802) (w 0xd1c2d485ab07d2 0x16b41be837b0d4a 0x16742d387010fea 0x168c2cf88290b66)) (q (w 0xdec40b85aa82a7 0x54c2d884130b5a 0x8ec2cf85a30a86 0x16ae21881ea82a7) (w 0x16b240bc8270a85 0x54c207882786fe 0x209a414c23b0b66 0x209a431c599082e))) (q (q (w 0x1682413c5b10826 0x168c2d787b7102e 0x169c414870102a6 0x1f1440e48178b3a) (w 0x17c032857f017a 0xfa40e983430b2a 0x205c1e483ed070a 0x168c062851d0132)) (q (w 0x169c38082ef02a6 0x218c41485430b3a 0x8ec413823b02a6 0x1c841ff405f82a6) (w 0x1941b480c1087a 0x74c10d85950736 0x14741f483f10772 0x16c42cc8347018a)))) (q (q (q (w 0x103c20684110b5a 0xba417585b3047e 0x8ec2d3859d05da 0x7741f8405f80be) (w 0x86e04e82da82a7 0x8ee010805101a1 0x172a1ffc2550595 0xa2c2de45438516)) (q (w 0x166609681f48b2b 0x108a2cec6bd0285 0x7d2050c0a1014a 0x342b345a7830a) (w 0x1af600385c50022 0x1af238ac0670e29 0x1b4c1ca46bd8b8a 0x1af240bc5bb0ace))) (q (q (w 0x50a40ec1f903ee 0xbe405f482788b6 0x1d9c23848298132 0x1d643bb87848ecf) (w 0x218e07681448eef 0x117a423c84707d1 0xb2a219c79b0866 0xc9a11dc2c70476)) (q (w 0x15c23bcc1a10ef2 0x4743b548658812 0x219e43285048ed7 0x5da434c04f01a9) (w 0x21ae1db83b10312 0xeda436c29f076d 0x21be14f83b10312 0xa7c4378177076d)))))) (q (q (q (q (q (w 0x21c6095883890df 0x5ea230c46103d1 0x79a439c1f503ee 0x21d60a1876d8eda) (w 0x6b243bc24f047d 0x1d44070810b02fa 0x3c43b148439086 0xc0c1d0476381ee)) (q (w 0x21ee3aa867290f3 0x8b610e822d0491 0xb2a43ec4e10749 0xdec262487f84b6) (w 0x85c0f1488186fa 0x220e1f687bb0316 0xd9a442c40510b5 0xde2135c26b04fe))) (q (q (w 0x1db40a34379827a 0x16b43b586828edb 0xf241d8476b8bce 0xaa615882a8910f) (w 0x3b40a048898966 0xbbc2bf488b8356 0xc0c32c488d8792 0x26c02d80b4911f)) (q (w 0x224618183a28137 0x160a449c3c90fb5 0x1b5c0c1831903fe 0x15c1f687bb07d2) (w 0xf241d983b10452 0x1b5e14585d88307 0x50244ac74300bd 0x3d438d41418e32)))) (q (q (q (w 0x176404b854c8e33 0x179c04b855a8e37 0x226620b868e912f 0x226e31c88450cf5) (w 0x113e0918423089d 0x19bc00680070905 0x34003856a913b 0xa2c2f3456b8bc2)) (q (w 0x15ae008856a913f 0xb8c450c2b10555 0x34008856e9147 0xf42452c5fb000e) (w 0x1a32453c3b30f72 0x22ae31e88a98516 0x22b6087810b0291 0xeca457c28b090d))) (q (q (w 0x1b5c2f348b189aa 0xb9c3de82729167 0xb5c120849484e7 0x22d607f81b0892b) (w 0x22de0ec81dd000d 0x1a1227cc4f90c75 0xdf426248b98776 0x22f618185c69177)) (q (w 0x99613282610529 0x206a14ac28b0a51 0xa2c2ad481b8772 0x196c1458630917f) (w 0x230e14586329183 0x231611a823705e5 0x231e16487ed00fd 0xc2411b880507e1))))) (q (q (q (q (w 0xce41cc48c987da 0x5fc02281969197 0x1004087839a82ff 0x65e1a487bb07e2) (w 0xb72466c437016d 0x1412c48cf84c6 0x832468c2ab1062 0x474362459d8b3a)) (q (w 0x234e08e835c8d8b 0x6760ce857108c9 0x14422b8c1d30355 0x148235ac3030d6a) (w 0xfc246ac5eb05a2 0x96c3f748d783a6 0x12e419148d9858e 0x6ac027817c8973))) (q (q (w 0x96c1f848db835e 0x8ac18648dd858e 0x135611584d4861b 0x228a442c2b51109) (w 0xc6c1bb48a380aa 0x201618c880486ef 0x842236c22908d9 0xbe440348df8822)) (q (w 0x160e0088582900f 0x1e12239c40d08e5 0xbd44054785881e 0x202e03e88b485eb) (w 0x2042242c2f70909 0xbfc05f481185f2 0x238617c86ce916b 0x23a11cc2391091)))) (q (q (q (w 0x104c465408f85fa 0x20260c388089093 0x1dda11ec23d0799 0x32c22743cd881e) (w 0x1aee20986ba889f 0x1f5a358c40d0d61 0xbf43ef477785ee 0x1bbe20886ee8faf)) (q (w 0x1d8a1b7c31306dd 0xc442c740c98192 0x163e17e87148623 0x12fa38ac2fb1049) (w 0xbfc26e44bf85f6 0x160e075858289bb 0x21c23b1c4131069 0xbdc2c547df8016))) (q (q (w 0x15ae2f0856a8b17 0xf4e3dc83d30765 0x2b600180050159 0x1d42412c3030645) (w 0xb2a438c17d000a 0x6c0d748cb84b2 0x2396145863c91c7 0x239e34083390d29)) (q (w 0x1a42474c3330765 0x1a1a475c67d0672 0x12c2476c6790672 0x19cc003800d0022) (w 0x19341dd865091df 0x23ce131836091e3 0xfea47ac04d00fd 0x6b237dc8110df6))))))) (q (q (q (q (q (q (w 0x5c445348f780f2 0x1336266836091f3 0x23ee1e980fd0989 0x19cc33783bb0ced) (w 0x1bf41dd889c91fb 0x1c00680110962 0xa2c31d48ff91fa 0xa2c31f49018d16)) (q (w 0x3400880d69207 0x160a482c317000e 0x44068490782d2 0xc22484c0eb001a) (w 0x137c1d342b38566 0x1a2a184c7850606 0x173a485c68f0776 0xad4219490d8776))) (q (q (w 0x244602a83b6921f 0x1fb2489c29f0761 0x24c2124915853e 0x9c42594095812a) (w 0x214e4298366884b 0x5c441f80210359 0x3ec48381ac922f 0x7447149198042)) (q (w 0x246e02681f491c7 0x6b225fc293097d 0x3f4483491d80f6 0x11ca48fc1ad035e) (w 0x1034410492189be 0xb6c40d83fa9043 0x1abc25684fd1037 0xd2446b49238d8e)))) (q (q (q (w 0x7741a283f0924b 0xce443383f8924f 0x219e1b5840f0776 0x24a60e681d51209) (w 0x21e2495c2fd0a55 0x1e8440a850b0772 0x1fc06388670a76 0xb841b582870036)) (q (w 0xb1c29b828f00a2 0x14e429a837f0f12 0x24ac1258697070a 0xbac176823f0a7a) (w 0x14cc293853105d2 0xbe4296492b8712 0x14a2495c92b125b 0x24ae495892f85fe))) (q (q (w 0x14c400680110a35 0x5228dc531000e 0x199c008800d000e 0x4400380d29263) (w 0x73c48283d29267 0x1c2ba493583a6 0x24de3198011001a 0x24e631a80f50b79)) (q (w 0x1b4249dc45b0da1 0x25c2a8493d8e06 0x250605f88e1127f 0x24c407a811d0ed9) (w 0xdf41bd856308ea 0x7ec2b581610702 0x24142c18729113a 0x21ec008800d000e))))) (q (q (q (q (w 0x1db6100820307aa 0x3443b681ab0d79 0x342c18011000e 0x80c07583d510f6) (w 0x25c2ac476d8402 0x1bdc0f381e9023a 0xe6a4a1c941087a 0xd241f589458806)) (q (w 0xfaa3b6c76d02aa 0x29c49f43eb8792 0xe6c18c8732927f 0x764101821501d6) (w 0xfa210ac76d03ba 0x1ccc10a84018802 0x85418d837501d6 0x8563b681dd03b2))) (q (q (w 0x14aa18dc0f50eb9 0x17221bac06f00ca 0x151a3aec5b5023a 0x19c2ed476d8132) (w 0x19c2df49478a42 0x23824a4c3750a3e 0x11d24a5c1430d92 0x198c0068011000e)) (q (w 0x2276008889c929b 0x253e03280f508ad 0x19fa4a8c42f1051 0x252a4a9c5cf01ea) (w 0x96c34b494b823a 0x35413788d892ab 0x1a5c1da832b009e 0x8fc15a8765122a)))) (q (q (q (w 0x1e043d8879112aa 0x1fda195c29f0f7a 0xbfc22147f785fe 0x256604b844692af) (w 0x1e2a26dc4db1091 0xf8436a83230772 0x1b5635486ed0976 0x2042231c4630881)) (q (w 0xc641f4478b8f8a 0x3d433c495b863a 0x25760a286d10b92 0x257e20b84150d19) (w 0x20224b0c1bd0ec1 0x258e11582290466 0xed237dc4110df5 0x13c164496582e2))) (q (q (w 0x13541b2813092cf 0x1bd637a82dc92d3 0x25ae25786bf11c1 0x10624b6c77d06b9) (w 0x25c2a740a38146 0x25c639a85f492df 0x1c2a2d5c5ab0815 0xe043254973871a)) (q (w 0xedc3dc82a692eb 0xff41ab82dc854f 0xa3c1dc850c86af 0x1c84396881a87fb) (w 0x1afc4b780be8a1b 0x103c4ba481b8816 0x206e4b985db1036 0x2e24b9c0c51291)))))) (q (q (q (q (q (w 0x1be406149779292 0xa2c317497983d6 0xf2c0ec83ec92f7 0x25fe04b86da92fb) (w 0x1f2220cc06d0831 0x25823e4c54f012e 0xe243174981882a 0x26163e284849307)) (q (w 0x10ec45a838d0c5d 0x192c20b821108ee 0x17d42a780970702 0x25c22149878bb6) (w 0x262e04880b89313 0xc52466c8cd0879 0x5844bf42af855e 0xc562fa85bf0c9a))) (q (q (w 0x25fe23887231169 0x1c7a4c6c2ed0e89 0x1fa24c7c1b30896 0x2334223499182c2) (w 0x31429585bf131a 0xbb43d6854f130e 0x1eb640d86510bb6 0x1dfa40dc6bf1169)) (q (w 0x80c21048cd8dee 0x25c64b88650930f 0x51407a83890c8d 0x1c2c46f847709e6) (w 0x1eb42d085bf12e2 0xc8a4b8c5f50ca2 0x27c051433f867e 0x1eb43d485a0813f)))) (q (q (q (w 0x110a051c5db12de 0x1062221c96f081a 0xe14385441980d2 0x47432484431327) (w 0x19442d0864f0146 0x1ea2051c5db0f5a 0x33c191444392de 0x108c19b80cf896a)) (q (w 0x1b40cd8647109a 0x12ec06183831292 0x1834363850f0e46 0x19241ce85bf0aee) (w 0x3cc0778158896b 0x5140acc1170236 0x16fc2bb86430c1a 0x103c1bd864a8f53))) (q (q (w 0x1cea4cac96f0fd2 0x21342118337019e 0x1c8c061894900da 0x115422c840f0976) (w 0x57c0ac87a9096a 0x15dc321860d132a 0x46c4b7839d0b7e 0x28c221811d0c92)) (q (w 0x16842ed865112e2 0x47432489930f5a 0x176c3d685a10886 0x25bc21481ec8147) (w 0x33e32685bf02c2 0x16fc32681610f91 0x33c08e86491326 0x1eb42d085db0146))))) (q (q (q (q (w 0xe8c15783a68147 0x57e1008986819f 0x1c12157c3830c91 0x10a607a8423882a) (w 0x193c2fa871f0845 0x1672211c7ad0b42 0x190c306842302b2 0x17d438f84150aee)) (q (w 0x16fc3d685a10c9e 0xabc32344238bb6 0x47436e42af8852 0x1c7c20a8423055e) (w 0x1eb42d0864f0bea 0x191a157c5db0b7e 0x25bc0f544238706 0x10a60a384530dee))) (q (q (w 0x26342df87190845 0x47421444438c92 0x25bc3b381ea8853 0x110c08e84290336) (w 0x25bc4bc44438b7e 0x192408e84290336 0x1024209864b06f6 0x10a632785bf0886)) (q (w 0x110e0e080c50a55 0x1eb42d084290bb5 0x25cc0cf44298146 0x16fc0f3846f0dda) (w 0x108c07a846088df 0x11bc08e864912de 0x176c2df84430b7e 0xabc32787ad0b42)))) (q (q (q (w 0x1c2c3f242af8852 0x191c0f583890dee 0x183438280f502b2 0x25bc2df85770c86) (w 0x10a639983e88847 0x192c1e4860f0c8a 0x108e2118443882e 0x11ac23b84430419)) (q (w 0x25bc4c7842303d2 0xc542a744238bea 0x10243e3877e862b 0x108c326896f062a) (w 0x1eb42d085bf0bb6 0x57a18ac2af0146 0xabc051844b03ba 0x1c8c4bb40a3862a))) (q (q (w 0x16fc3bf8471018a 0xc54051864d12de 0x229c0d640a38bb6 0x844362847682bf) (w 0xfb40c488c8855f 0x108e36681e8862b 0xdca221c303074d 0x132c1b0437389a6)) (q (w 0x6aa230c3030fca 0xaba235c1850316 0x5cc1ca42af8822 0x11be45d888c872b) (w 0x11ba1afc26306bd 0x1204108446f86f6 0x1684157864888e3 0x19442fa838106f6))))))))) (q (q (q (q (q (q (q (q (w 0x12d61c6897a855f 0x1924269c38512f5 0x13cc25a85a10da2 0xabc32588df08ee) (w 0xabe2fa85db0ca2 0x17d432784150a11 0x167620b850889e7 0x133a322c3810c96)) (q (w 0x193418183611276 0x19242378263023a 0xdf41bd862f0c8e 0x176c32082af06fe) (w 0x134c4a5864888df 0x19142d0846f0c96 0x19042fa85db09e6 0x1c2a237c2af05da))) (q (q (w 0x263423744d386fe 0xeec2b042af855e 0x213c0d7446f8aba 0x7d409c820689e7) (w 0x30436481468c8b 0x1b2614789648d8b 0x23a36ec50d0879 0x1c5c27a471f88c6)) (q (w 0x90c3ba44f580de 0x1cce1a683f08e2f 0x218a39dc6bf1051 0x18428881af0e06) (w 0x22141f647758a26 0x3ac00689328f53 0x122e04a848a8f5b 0x1f1e008800d015d)))) (q (q (q (w 0x23a3e4c7231051 0x19bc44e47138e26 0x218e06881aa909b 0x17ca446c007001a) (w 0xbc057489d8f1e 0x156c04c865a9177 0x24ce4c2882891bf 0x1ebe2ee87af0a8d)) (q (w 0x1fa249dc77500bd 0x6cc0d7494b82ae 0x25c60a2821301da 0x25de320806f0b81) (w 0x2ba4bcc9070fe5 0x15d24bdc003000a 0x19ea4c3c0ab0152 0x3d408983450692))) (q (q (w 0x14058411381da 0x160c44640b18006 0x218e06a8862911b 0x15323b9c7730d0d) (w 0x1b343f4498f9052 0x118c05f49938fc2 0x120422d8970932b 0x3c009847492e3)) (q (w 0x18dc1b58638932f 0x16f40de863c9333 0x1c00884889337 0x90c2ab499d801a) (w 0x1c0088486933f 0x47440149a1801a 0x47426688069007 0x29413382de899b))))) (q (q (q (q (w 0x201e07a882484cf 0x12ba412c06f0d3d 0x44153473b8e76 0x1b3c2f249a38b06) (w 0x80c10089048d9f 0x269e04b8994934b 0x1d624d4c1910765 0x1b4431b49ab812e)) (q (w 0x47434149ad8bb2 0x23842f649af8bce 0x3ac008888c9363 0x1e402588f6911b) (w 0x2336466843c8097 0x23de31f828b0d1d 0x19624b7c96f0bb5 0x25c4c946cf8d9e))) (q (q (w 0x26ce0e987749327 0x4400680070af9 0x26d604b87e0801b 0x2fa4d0c66b1341) (w 0x195400649b792de 0x1bfe0e686fe801b 0x1f624dcc5970a79 0x21405a49bb80ce)) (q (w 0x26e64dc8650810b 0x15824dec0990a99 0x266431f49bf9052 0x270e23588da9383) (w 0x194432788f107f5 0x271643d858287f7 0x1d7a4e3c5830e51 0x1343ca87c306ca)))) (q (q (q (w 0x3f4040800b0db2 0x5c441f8917035a 0x1e5600d87a481fb 0x229e45383310d2d) (w 0x198215ac2b507a1 0x23ec3fe43d19362 0x72c49a47fd81c2 0x23e419984c491f7)) (q (w 0x5c40d687a503a6 0x1a3c358868a926b 0x11bc35685569363 0x17b408e86889393) (w 0x1d540fc89789397 0x26c4346497983a6 0xd4411b884a9363 0x74c3f9816911ae))) (q (q (w 0x94e12982ca9097 0x27362c180070979 0x1fcc40a818902f9 0xa3c42782c8939f) (w 0x151c04c85dc93a3 0x17b44c4856093a7 0x27561a088d69313 0x275e21e86f70eb1)) (q (w 0x27663aa88c911b5 0x21c63f9887111b5 0x1a2c341890b1121 0x22e61b588b893b7) (w 0x1a0433e88350cf1 0xc142a848358cf6 0x25043d749dd8fb2 0x26723d7c6c70e46)))))) (q (q (q (q (q (w 0x9bc43145558aaa 0x1e1432d4863844e 0x15641af854c933b 0xc64195435f8aa2) (w 0x99e17c82668633 0x84a195c2fb1089 0xbf43e94845882e 0x33606681588fa7)) (q (w 0xdca0acc2fb0b2d 0x105c26d42fb8626 0xdce17f85128627 0xc5226dc7551191) (w 0x105c0e243158eaa 0xbde17b88ce838b 0xe3a3bdc4150ef5 0x13e435648c9850e))) (q (q (w 0x19ea27cc6390c6a 0x9ca467c68d13b6 0x7c16549db8552 0xf0c0e4836e803f) (w 0xf7c1f28399078a 0x55c41981ac8393 0x138c20586bf0746 0x14f21b7c1b30a1e)) (q (w 0x14da1e1c3bb1032 0x206428b43c58b2e 0xf9640c853487bf 0xf141f2882d1371) (w 0x102c27e86bf0786 0x206429945978d5e 0xf1435d83831067 0x165c20583c30d7e)))) (q (q (q (w 0x165e40c8538878b 0x21c35843c5878a 0x14ac328864d0a26 0x20643274087878a) (w 0x21e04383c58a76 0x25c0ab81f511a9 0x2fc1d281150122 0x1afc27182b90286)) (q (w 0x102c28785130e06 0x14e429e83bb0a22 0x2fa15cc2d10a2e 0x1afc031828d0916) (w 0x192c169840b0a26 0x15dc321860d0a9e 0xf1404382b90a56 0xc0c1be8832810f))) (q (q (w 0xf8c1b7837b07ca 0x21e2cb80870786 0xb4429c88210a79 0x13f41fd4087810e) (w 0x3141e280870d5e 0x23ec07e87f2810f 0xae610b81ac81fb 0x304030894702e2)) (q (w 0xf7c39180bf012e 0xdbe04380c50d8e 0xe0c0b881f901f9 0xf0e168853c81fb) (w 0x1844db80fd1269 0x4fc36385130e46 0x21e062808706de 0x144a07ec6af09ad))))) (q (q (q (q (w 0x2fc1ef8097128e 0xdbe3638723136e 0x3141b781fb010d 0xdbe14a8536810f) (w 0x86a043c9b3010d 0x275c05f43c58f8a 0x20540c889d887bf 0xf9611483b087c7)) (q (w 0x3f61b580fd1091 0x239a245c7571091 0x18ea295c6b90d62 0x23ba2bbc28b070a) (w 0x21322cbc1f903ee 0x195a321c1f903ee 0x1c8c4a048198486 0xe2436b48338d8e))) (q (q (w 0x23561b58848909b 0x26ce32482d10a69 0x26de2ab809d0cad 0x2024dcc14f00bd) (w 0x7bc027814911c6 0x17c07c81ab035e 0x37c07080c5040a 0x238e0e780871372)) (q (w 0x1ab24dcc38b00bd 0xdac168884909b2 0x40b244d98776 0x1ae429588ea82cb) (w 0x191c16885328a57 0x179c26c85e28d73 0x14842ed85ed0bd2 0x25c3e044d98bca)))) (q (q (q (w 0xdac478853d11d7 0x1a22478c8490d76 0x212435d88f11172 0x194235dc9c9106a) (w 0x1ae4424836b0786 0x1f021e1c6bb1366 0xf0c3258537112e 0x135c27784fd0e46)) (q (w 0xf0e26c86af0d8e 0x13662af80671369 0xb0412183850bb1 0xeec35684ef093a) (w 0x179c2f1894705a2 0x14842ed85ed0bd2 0xe1427c46b98bd6 0x13e635784ef0516))) (q (q (w 0x19c38a83850c71 0x19ec3258537112e 0x11cc29e44f989f2 0xb441fd44738a72) (w 0x13e435784fd08e6 0x193c26c853a87f7 0x25321fdc6b907f6 0xfe428186a90d5a)) (q (w 0x268428d836b05a2 0x24c421088ff0af2 0x156a239c1f703f2 0xf0a26cc5371376) (w 0x26d42f543c388e6 0x157c29d80670b2e 0x158a1e1c3c30c9e 0xfec0fb81f9070e))))))) (q (q (q (q (q (q (w 0x238c06289b90786 0xe0402f43c3810e 0xf0c239c08707f7 0x13e63a980be8787) (w 0xf4a28dc52b1361 0x17c26a852b83ee 0x26ec2ab456382e2 0x1ab632385e30a66)) (q (w 0x136632584d90bcd 0x14ec2f589bb0abd 0x72429046b98c9e 0x13bc26b81c88d77) (w 0x20ac28b41c98d5e 0x13bc26b86bb0392 0x1a6436387230d5e 0x143c25d83390d36))) (q (q (w 0x14f44dd85ec8393 0x26ca34dc6510ac2 0x1a6c35c81c90f0a 0x13f439186ad09b2) (w 0x17c1c386af0d8e 0x3141e180870ac6 0x11cc043805f0716 0x72640781aa810f)) (q (w 0xce41eb882d0cf1 0xe6445c83e08787 0x13f427784d70786 0x6411643c38d5e) (w 0xa2c14687f90646 0x14f4473830305a6 0x1a4c33a86890d02 0x8b628784bb0786)))) (q (q (q (w 0x19ec18189d110ad 0x8b4345890b0d06 0x8b60d982b70a36 0x3dc04a849104d1) (w 0x20a4252828d023e 0x1c8c0a18145017e 0x1b1c14584cb0e06 0xc0c2af87e50a22)) (q (w 0x1a54346867f0d0e 0x8b4348858d0c4e 0x8b602f80870eea 0x27341f083390cc5) (w 0x7e44d088ef11fe 0x13bc39180c100c2 0x72c0e786af0d8e 0xe143da87750366))) (q (q (w 0x1314295422d845a 0x143425c426982e2 0x16c42d985a90672 0x2ac22b85a30b5a) (w 0xf4c3f183010122 0x37406880ed00c2 0x245c41f891d035a 0x258c13481f911f6)) (q (w 0x376043822d02e2 0x24c44d088ff1059 0x13f40fb84f301f2 0x13ca116c1f90d5e) (w 0x239c181832301da 0x1a4c34786890d02 0x374116850f0976 0xf8419c894c845b))))) (q (q (q (q (w 0x7e4134c9a111fe 0x8b40d981cb039e 0x208a146c6af09de 0x18c20e43238482) (w 0x113405f80c10086 0x12941ae802d0246 0x23bc181836b026a 0x1a3433f853b0d0e)) (q (w 0x1a442c686270d2a 0x8b40e581cf051a 0x102c3f286bf0996 0xb606e813f03ca) (w 0x131401681710a55 0xb606280dd070e 0x6b2031c48f0491 0xc0c34440dd909e))) (q (q (w 0x15c40983248247 0x236c0be80ed0352 0xce406e817d830a 0x1a2a06ec50f0976) (w 0x13f441a80dd1042 0x5f40e440dd8d5e 0x239c181850f0976 0x1a4c34786890d02)) (q (w 0x1a3427f868682fb 0xb40be80dd0393 0x1e1434240dd810e 0x13bc1f084fd0776) (w 0x1843ec417d8d5e 0x1fe4120846f0596 0x1a4c34485ed0606 0x21c19c83e102fa)))) (q (q (q (w 0x1abc277840b0d7e 0x6cc016850f0976 0x13f441a417d81ba 0xdb43f3422d8d5e) (w 0xf84169815d0622 0x1a0c29b88cf0bce 0x161c30f868f1216 0x4d4116817d0d16)) (q (w 0x146c27784e104d2 0x6cc01686af0fca 0x3740e781d10396 0x5760e4869481bb) (w 0x264c2b040dd81ba 0x264c2ac417d8bda 0x135c0be88d50bca 0x19e20bec02d0d5e))) (q (q (w 0x5f40e4c68109fe 0x225c21187d882fb 0x102c21886bf0ab6 0x5f6016817d0bce) (w 0x1564053808513b9 0xf841dc89130cb2 0x1d6c35f843909de 0x179429a840b0d5e)) (q (w 0xb4262808701fa 0x5f40e881b301ba 0x244c1e840858672 0x1afc27783e10772) (w 0xce4042840b0d5e 0x37401684c5010e 0x2160e4817d0366 0x16aa07ec2b51225)))))) (q (q (q (q (q (w 0x3f432d809d06ae 0x1abc27e86830d1e 0x179c2ad87e50e5a 0x1314043817d010a) (w 0x2160ae80dd005a 0x18e406ec8971169 0x3f620586bf070a 0x57604283871275)) (q (w 0x13e20bec3bb0aed 0x1afc0be83e10672 0x21435784ef0816 0x3f40ae802d0366) (w 0xb44c4802d010a 0x57603087b081fb 0x102c35f85131282 0x3f404383850dae))) (q (q (w 0x37207ec02d010a 0x3f431c840b0d7e 0xb60168085070a 0xb404283851155) (w 0xe243ba87f4805b 0xae2042c217005a 0xb2414783a502ae 0x1f9428984e100c2)) (q (w 0x21c042868b1216 0x2412042c02d0716 0x1ff40fb83d303f2 0x196207ec38302e2) (w 0x250c3ac81570a1a 0x250421e86f7012e 0x15641b5835e82fb 0x250421e84cb02fa)))) (q (q (q (w 0x1a0c44b83de82fb 0x272c4d341c98bce 0xb320e5c5ed0ac2 0xad40d383b10662) (w 0xe240be829f114e 0x17c49d884d0706 0x21c016808501fa 0x3f402f83830392)) (q (w 0x17c0e5802d010a 0xb404280fd0706 0x15d2042c02d0716 0x134411f4087915e) (w 0xb41c488aa81fb 0x85c49d402d810a 0x5f60308372810b 0x15742f489ab0d09))) (q (q (w 0x177441485468393 0x7463b288088397 0xe04042422d853e 0x2160fd802d805a) (w 0x200a124c81f0fe5 0x1e24380426982ae 0xad63688678851b 0x21401682ed0f5d)) (q (w 0xae60b7891c810b 0xf4a166c07b0e49 0x5c426a88b10322 0x1adc3d242d392c6) (w 0x9bc1c7435f82e2 0x9ac1bc436d84e2 0xc2c1b6812f10a6 0xdb6424867c84d7))))) (q (q (q (q (w 0x1f6a1bcc6b710b1 0xe3e3f184c5080a 0x1f1c07c88ad107d 0x7f40ff80ab005e) (w 0xe960b8812b03ea 0xf0e096816f03e9 0x232a1e8c2430c75 0x1f821ebc2ab046e)) (q (w 0xde21efc373137a 0xa4c221437982de 0xb041e8867c883b 0xf5c16442c185ea) (w 0xad615a85e285eb 0x5ce0b986d9076d 0x24421e8c3811085 0xc0c479405380a6))) (q (q (w 0x206c25743d78be6 0xe24385442385ee 0x1e5a12bc2570873 0x13141db81b105ca) (w 0x1b6a221c257070a 0xbf4157444d8812 0x6c011828688e7 0x5c43e1844305ca)) (q (w 0x2b43858385098a 0x1e64432444384ae 0x84423c847d0e42 0x192c324840906d6) (w 0x7c40d5447985fa 0x10b40e981f709b6 0x110c4c6870908f2 0x2b4385838506fe)))) (q (q (q (w 0xb8c16440ad84ae 0x1d14056c0ad00fa 0x2c43d288a283e3 0x1f416482cb004a) (w 0x1922056c0ad03e2 0xf3432540b185fa 0x7c617e896f0bb6 0xf8a12bc2ed0e12)) (q (w 0x11e421643cd83a6 0x95c05843e3879a 0xe3439f838506fe 0xf8c38444438e16) (w 0xd34425842c87c7 0xba4423823f08f2 0x1d7c175898d0e12 0xe241c6838506fe))) (q (q (w 0xc22187410e16 0x1e4a056c0ad0012 0xb2c4ad829b04a2 0x24056807d0592) (w 0x18c2221c745015b 0x954247c2f905fe 0x2b4221807d0596 0x25c3d580b0815b)) (q (w 0x1cfc17e85db0a9e 0x1c2c1c6870b070a 0x1f0c171875e84ab 0x1c2212ac2550006) (w 0x1934325898d10ce 0x1d3412a82fd0c8e 0x1c2c1bf80b1015a 0x23e448b40ad898a)))))))) (q (q (q (q (q (q (q (w 0xe241c680ac84ab 0x2b638583850e16 0x2b41ffc07d07fd 0x124617f86328887) (w 0x1fb4165829b1075 0xbfc31a429b8012 0x1244175829a8973 0x2b6056807d0886)) (q (w 0xa1a14dc2ff0c71 0x2b43a2444385ca 0x135e17c865689a3 0x134226cc2f90cc1) (w 0x2b6056848f07fe 0x123a268c2f90ca9 0xdfc24744f3870a 0x20fc062847289f3))) (q (q (w 0xf4a239c0ad0102 0x38408683f105da 0x23423987510352 0xe3405681730102) (w 0x20b400a4173898a 0x6a620484870dfa 0x2b439f835f04ad 0x1c2c0b980b1071a)) (q (w 0x8fa0b9c70b070a 0x2024386847391ba 0x1e4417682eb05d2 0x61c05681a710c6) (w 0xa7c3e183b7072a 0x15d228dc29f0592 0x11cc116452b85fe 0x3c17682eb05d2)))) (q (q (q (w 0x146c16481a70a56 0x61c0568395076e 0xbfc31f422d853e 0x6cc377842c872b) (w 0x1fc2239c8dd11ae 0xed41dc8473070e 0x8fc125839512aa 0xbac176869705d2)) (q (w 0x61c116822b098a 0x1e42239c173053e 0x1fe426086bf1316 0xeac0d383ef0e96) (w 0x184120830108e6 0x92c14d84b912aa 0x35c13882e9047e 0xb2434b80ad091a))) (q (q (w 0x8b411584c505d6 0x5ce0b9829f030e 0x13b21d5c2f90af9 0x231440243ef8e52) (w 0x31c239c8d70ae2 0xecc3dc83ef0fe2 0x13140b9874500f2 0x123617c865a87df)) (q (w 0x177428dc93f0f55 0x158e17c86590b46 0x5c4247838d070a 0x123c1c2838d07de) (w 0x24fc22643ef82e6 0x158a226c2f90bba 0x11322bbc38d126a 0xe341af84bd02ae))))) (q (q (q (q (w 0x1c042bb842d015a 0xfbc393878909a2 0x123c1c281730e8a 0x7e4098417382e6) (w 0xbf4373413183ea 0x21a409881f087df 0xfbc02682ed0e12 0x1d1c05680b10e8a)) (q (w 0x7c6385838d0e7e 0xc4a226c2fd0c8d 0xbf4325431386d6 0x10b40e383128aef) (w 0x15dc226874d03e2 0xbb438480711256 0x2b4058874507de 0x11e4098842c80e3))) (q (q (w 0x1d1c434807107c6 0x134176870902e6 0xe343a280ad07de 0xde412b404d8e16) (w 0x2c43a280ad0e7e 0xfbc026870b071a 0x1363858385015a 0x202038c00b1111)) (q (w 0xabc1c68843018a 0x9bc038800b015a 0x5cc3a2804d0e16 0x1c615482e6809b) (w 0xa32026c2fd0099 0x13441d5801300f6 0x13405682ed091e 0x1fe441788788263)))) (q (q (q (w 0xc0c27e84b70a16 0x1bf41dd81a903e3 0x6a60568015090e 0x35403c8571018d) (w 0x96c11787890476 0x12c417488470866 0x11d4187852b0352 0x1340b980ad0906)) (q (w 0x35602682cd0262 0x158a098c2f90cb1 0x2b4247838d06f2 0x2b41d5804d00f6) (w 0xe1429540d581aa 0x35402680ad059a 0x97206ac0d509e6 0x25403141a9869e))) (q (q (w 0x1b7c05c87f90032 0x139427186bf0d66 0x16cc18183a709d2 0x164431585610d26) (w 0x106c1b640198d02 0x13f4282850b0eae 0x6600c836b0f0a 0x19fc34a83090d21)) (q (w 0x248420d40198032 0x18e34286870d12 0x242c34786e9119d 0x55c03180190d1a) (w 0x38406f820503ea 0x228c01d80310352 0x92c1638287051e 0xadc0b98409047e)))))) (q (q (q (q (q (w 0x18414080d5001e 0x7c43b14019809a 0x19dc47e86730063 0x198c335866f0cce) (w 0x1340b9801900c7 0x31c42583cc8033 0x92c1a682870076 0x644ad823f0f36)) (q (w 0x9bc176800f02e6 0x1e417482eb01aa 0x7c41fb4019809a 0x19bc20488fd0ce6) (w 0x199c4ad867706d6 0x8fc01dc6630cd6 0xbac17480190f12 0x354007804d02e6))) (q (q (w 0xbfc31d401985da 0x7c617f8636812b 0x21e2018c3bb0061 0x8ee20483f709be) (w 0x8ec1dc8815018d 0x236443f828f00f2 0xbac11f836b108e 0x124417480d5001e)) (q (w 0x5cc04a80310e96 0xa6c176839503e2 0x6600c804d0972 0x10241fb848b0a09) (w 0xb143b781a884af 0x214c094803505ce 0xa6c25c825706d2 0xba400782eb047e)))) (q (q (q (w 0x2c13588430922 0xeec0568271070e 0xe540b980950e96 0x35400c838505da) (w 0x74c4e74035809a 0xd4423834d018e 0xe1c135884300f2 0xbb417582e9047e)) (q (w 0x2b400c83850922 0x2c007804d02e6 0x3c380401981aa 0x123c3db84d101aa) (w 0xd60b9804d0032 0x1362094c2f90cb9 0x13435080350062 0x5cc094848d09ae))) (q (q (w 0x243a01ac0190262 0x3c01a845f0e02 0x123c3db84d101aa 0xe140b98019009a) (w 0xb1a00cc019091e 0xeaa01ac229044a 0x62026c00f0026 0x5ce38580d586fe)) (q (w 0x176438d87670eb1 0xb341e8806105fe 0x7c41c08743015a 0x64440822d06f6) (w 0x6a606a8173091e 0x7d40ab86e91121 0x248443c42258812 0x89401c82e7051e))))) (q (q (q (q (w 0x1d2c1dd81a90156 0xba41ca823f0472 0x8b404a82ed05d6 0x641bd888103e2) (w 0x14ac00784b90922 0x3540b9848f059a 0xe61c48019815a 0x1eac2ec40ad8e16)) (q (w 0x3560f882ff0e36 0x7d408a82171115 0x71c42240d581aa 0x106c0ab80d5085a) (w 0x13f4240845b0a16 0x228c49787630a0e 0xb1c03c8095051e 0x8fc12782cb0d2e))) (q (q (w 0x12440568019006a 0xba417581f10536 0x35601c82ed072a 0x5ce00780130a55) (w 0xe2c1c180d50e85 0xe43a580390032 0xd0c34b884681ab 0xbac174823f049e)) (q (w 0x3544ad803505da 0xe424780ad0032 0xe41be80188073 0x6417f85bc8033) (w 0x2b600481728073 0x35619b80ed0669 0x24bc0b9c0c50859 0x6a601c81c1037a)))) (q (q (q (w 0x16fa112c42f0171 0x1702116c01905fa 0x24b212bc01905f2 0x95c0e081bd02e6) (w 0x136004804c82e7 0xd0c1b5823b0971 0xfc414d828f0772 0x1d2c11c88dd07da)) (q (w 0x6cc1ca80950352 0x68406a83e084d7 0x141c28184690d52 0xa6c165876300c2) (w 0xe4204837d049e 0x3561ca83bb03e2 0x1de41c080f50e85 0xb2416380610482))) (q (q (w 0x1d0a137c4b90072 0x13a422d83810d96 0xa6c137828f10f2 0xe541dd80390062) (w 0x7c425c830305da 0xba411f82ed01aa 0x35617580ad0922 0xee41f6808d1105)) (q (w 0xdac25c828f0476 0xa6c1a188d910fe 0x3543a582390f36 0xc341ca80950032) (w 0xba411f81f104d6 0xbb417580ad0922 0x7c642d83ec81ab 0xba417681a90e96))))))) (q (q (q (q (q (q (w 0xc8c3a4423b8366 0xe1c3a180f50342 0x13dc2778469096e 0xdec14d833907c2) (w 0xe420483830972 0xe541dd823b01aa 0xe204ac09505da 0xda43d0426b8d82)) (q (w 0x1c0c135811506ce 0x3d40d084650e22 0xb8403083870e86 0x236443f84b90616) (w 0x8e43cd829b0686 0xe5401c80950e96 0xbac056823f05da 0x8ec06a849105d2))) (q (q (w 0x171c01885c8812b 0x6f42e585d10b9a 0x6c03f80c5085a 0xb1c15082e1050e) (w 0x18c11f824b0f12 0xdfc01a8389070a 0xba417582ed0032 0x1caa031c3d5012a)) (q (w 0x6420485b112a6 0x1fc062842d03e2 0xe241c682870036 0x1e2416382a105c2) (w 0x21ec01a823f0496 0xba404a82ed0032 0x6cc03180d585d6 0x25c45c85ec80c7)))) (q (q (q (w 0x1dac05c846f0732 0x1aa43ab81f507c2 0x11ec23e817b0876 0xd3c10980e108ee) (w 0x35412e83d5066e 0x314046803d085a 0xe34143801b00fe 0x18415082e105c6)) (q (w 0x8fc1258789058e 0xd41c483850076 0xbb400c840906fe 0x25403182e905d6) (w 0xf604688c68077 0x21b4404804f11ba 0x8fc17682c90032 0xa7c0c382e905d6))) (q (q (w 0xec056888100c7 0x67c3ee83e0812b 0x130425b846909de 0x10240d483390ff2) (w 0x135444a40b98072 0x23740d9877901ea 0x25414d80b90e96 0xb2403080630602)) (q (w 0x93c25c82410072 0xbac056823f0d2e 0xec14f818705d2 0x61c42a823e8073) (w 0xec01c8035053e 0x134c01cc2e905d6 0x18e01c84388077 0xe3439f80f50d85))))) (q (q (q (q (w 0xdac031844d0672 0x1c2411684090162 0x15dc3a6870b05da 0x1c2c1c280390076) (w 0x9343ea403b8072 0x3d422887a080c7 0x15dc1b5838d0e7e 0x1c2411680b106fe)) (q (w 0xec031844d05da 0x1d0417482eb047e 0xe1401c870b0e8e 0x13e401cc0390e16) (w 0xe2401884d68077 0x1a84098803b091a 0x1edc38084d90252 0x13440268745091e))) (q (q (w 0xe427940318072 0x92c38040318062 0x25620484f080c7 0xee41d981570339) (w 0xc42048173012a 0x95c07a86a10672 0xc601c848d06d6 0x10b406283551255)) (q (w 0x6843888477108a 0x1c043c4806102e6 0x161407a803109b2 0xe241c684d7098a) (w 0x1344247803b091a 0x1d14350804d04ae 0x123c1c280390262 0x243c22f40318072)))) (q (q (q (w 0xe436582568077 0xee41fb850708b6 0x117c26b858506d6 0xdfc1c4838d091a) (w 0xc424784090262 0x1344026870109b2 0xe424783850072 0x23422588c4809b)) (q (w 0xa1c1c28274812b 0x25403f80030036 0x92c3db883d0f12 0x123c00c804d046a) (w 0x6601c87450062 0x19ea018c5950b95 0xd443b40398516 0x10ac1d9404d8d2e))) (q (q (w 0x8fa056c3ed0f76 0x1a3a058c66b0c42 0x196205cc413081a 0x103c34640d5933a) (w 0x642894129881a 0x6405382da8263 0x67618287c502e7 0x1bd20d4c0190d8d)) (q (w 0x7c61318019013a 0x8b600c840f09fd 0x8ee00c894b1245 0x92e20581bd0fd5) (w 0x250c47081570db9 0xa3c4b582da849b 0x2314053837d0fde 0x146c32c42578032)))))) (q (q (q (q (q (w 0xdec1c0889504ae 0x9ae00c873484af 0xbda137c2630de9 0x25ac0b942718f8a) (w 0x2172143c28f04eb 0x61c07e428d8692 0x8ee04e823a81fb 0x1f9424087210389)) (q (w 0xa8c0bb41c58816 0x95c09487cc8537 0xb3612383c68553 0x15ec32986110389) (w 0x197c32d81290032 0x2564062852c838b 0x2142e080190aa2 0x17dc00c840b0d7e))) (q (q (w 0xaa412b8129038a 0x156c4d781f0838b 0x117a0f8c1e50d06 0x231405387ef07fa) (w 0x117a154c01912b6 0x104430042e192b6 0x6435742e3881e 0xe2c126805e85f3)) (q (w 0x9361c18019014e 0xc0421882690765 0x98c17b84cd095e 0x76414d4269814e) (w 0x20541f683b10766 0xbf6032854485ef 0x95c0e2824d0551 0x17c1c181f0838b)))) (q (q (q (w 0x71420786390716 0xf120f8c01904ae 0x156c3f780dd051e 0x95c31c81e5118a) (w 0x71420781f10032 0x71412b88c0838b 0x1a520e2c25711ee 0x2140bb40b98172)) (q (w 0x93613184a483e3 0x1f8212bc0191065 0x105431e42a9927e 0x27413742ff8be6) (w 0x10542af86870ee6 0x17da137c01903ca 0x1802184c65f082a 0x17fa185c73712be))) (q (q (w 0x9be13788e104e2 0x9ba03bc25100ed 0xc2418580a70702 0xeda128c25705fe) (w 0x9be164886b009e 0x9c600c84670179 0xa3c16480610889 0x29c3f2872d05b6)) (q (w 0xdec185430d8032 0x1e8a186c251061a 0xc34318830f86f6 0x69c056425184a2) (w 0x21fc26280950766 0x256c22587010686 0x944056c3c907d2 0x11fc3ec430d838a))))) (q (q (q (q (w 0x17dc2a8865b082e 0xd1c43f8061033a 0xf241f4895b0e02 0xa3c00c844b0366) (w 0xfa4186838311b2 0x6760e282510792 0x196c31c82690d05 0x1b3c08e81ec84a3)) (q (w 0xb6c25786bf0862 0xc3600c81e5014e 0x24fc4a086f903d9 0xa3c1868659023a) (w 0x13141d983b102ae 0x641c0805f06fa 0xecc15181f083db 0xc5c0c386730826))) (q (q (w 0xbbc38080b101d2 0x5da0f8c01905e2 0x1ce16483b500e6 0x6740f681e503e1) (w 0x4743bb41f1838a 0x18f42098638861b 0x1a1c20986828627 0x197c209865a8647)) (q (w 0x22c414d83b0866b 0x1fa14dc38b098a 0xed4039834f809e 0xaa2039c2c90fda) (w 0x9a432f42a98032 0xaa420983130646 0x131412782cb00c2 0x1cc15181770766)))) (q (q (q (w 0x79414d805f04a2 0x1312039c0190402 0x8d41d880fd81fa 0x10c40f44177846e) (w 0x5ce0538173095e 0x22c4180830d00bd 0x5ca11ac0190766 0xa3c19a823502ae)) (q (w 0x214189832302ee 0x7140f681f100e6 0x1b12039c019033a 0x13b4039417380ca) (w 0x3f607e826e80e7 0x5de33f84130cf5 0xc8407a83970b95 0x30c21f84bb064e))) (q (w 0x9bc03082410602 0x640f282c9058e 0xcd40538177050e 0xe1c02f838304ae) (w 0x7b600c807306f6 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(6,981883686357368922),(8,1026919682631073939),(10,1053922586415644778),(12,95),(15,118207567487111),(19,381132868086438622484051445136945460723722),(22,9298276011972355948638),(24,131955221250102),(26,1761475),(28,131956831207503),(29,76171514204273412019093704),(30,7933045809333895618706),(37,968390480466731161),(38,73450766964291902170104012),(41,133605830647955),(47,11677712430),(49,9335079440223466741954),(56,8929210537655118545042),(57,614091710363148334498491940923),(59,118210990121095),(66,1116998822741934174),(67,1080977170065604742),(69,102266796662930),(71,19193847863),(74,9187573043277065298071),(77,1279072323898646547),(79,14351864159359312551942),(80,14942272563556993163270),(81,117660227911766),(86,626472924476845011761926521024),(88,1080980472493310064),(92,1135043461646393468),(93,3468384250458057949206),(100,2089335797133173826439968242941962),(102,247607957310063223079140941863),(103,921139219441970303187357696050),(104,873790146729820294),(105,873792345753075846),(106,14020606488587319353434),(107,124804368777350),(108,14794739135668052885538),(109,873793445264703622),(110,1288161447306461263),(117,107214464712872),(126,4929204954613326640629490797461686),(129,2170465435547780508135207559380998),(131,891425031574052344718624047174),(137,616549756645836733700930658343),(145,9298212923639857995875),(148,136355549028477),(152,1048598),(153,1053944578930204810),(160,576512432504389670),(169,136904768495785),(172,157236001890329),(174,133605361377303),(175,76171477315281164491440278),(178,1338782651207984607975840436797446),(179,2312442300355490579888528234397714),(185,3468235609678243217433),(187,1117024664419311718),(188,1089973376620331187),(189,1089971177462849682),(190,10134487119),(191,1378133375638200343),(193,1139547611231699126),(195,16309330130),(203,139104932995241),(206,73450287290392042330914875),(212,3506304),(226,76171292735244390941343803),(228,11585645278054765707311),(229,157244794028090),(232,1135043461848514770),(246,614091709772839008392296448059),(266,139104932995265),(269,12765570287405265018909),(274,25841073602582),(278,8389533803),(284,1135044011537342665),(285,8965694149300729634845),(286,1139547611030405333),(292,8486331036855090684078),(293,4722929499349828771895),(294,109412398870107956041179215),(297,127008023109782),(298,76171477315281164759916679),(300,1035941177416278150),(306,247615514129579598823825883142),(307,1558304301049856011),(309,1024065),(312,252231818252861462),(313,8634062630277010899082),(314,6107578427),(323,14160715835),(326,136905372393641),(330,113259899133976),(332,12470404365078758055954),(334,133605831172309),(339,8966135553199758000274),(341,1089990970819895442),(343,117660630597718),(345,1135041812513841332),(346,11142887389289694150703),(348,968376736571383955),(352,6937183316948720518830955654995990),(358,2089335804690140934784350649860114),(361,9298276039460415529135),(368,1121530463741853896),(369,131954281291901),(378,599232500292500697545736077446),(379,75264635376617605081604282),(380,3383424),(381,307042983687456028022492430370),(382,100057437380631),(383,1117005970171502670),(386,157236270161942),(388,1117012567241269338),(389,136355549544577),(390,32342381646402428865044527),(391,129207246733391),(392,2454431560583041301546289728946210),(393,1117024662808698958),(394,623997044361407791257462661287),(396,1094502817254269082),(397,34760565381055563587575855),(401,1117024664687747178),(405,1504258906229694538),(410,1117024663614005338),(414,1621357445551800360),(415,891425031574052344718489354278),(423,819753548673900678),(424,1080992019110232232),(427,7708172342585058639873589943558170),(431,73450729886136376067539078),(439,131955221004312),(440,7932676471277591683151),(441,8590581782),(442,117657945169943),(443,138554371817644),(444,69520134534379144305860742),(455,76473524244175849056845963),(466,76473524235168649802277003),(481,8670811988390866796691),(489,9298276039463032750258),(491,7342742365850772844723108072390698),(495,927811898291478550),(498,134156727894211),(501,1139547611231748280),(509,16174006318),(511,118211393020039),(512,139104932962536),(517,28992077918),(524,14351864157160289263626),(526,111829881547431942942285874),(527,14315123789751604543522),(528,963869287847886934),(529,58829979639834),(530,1058466323049701515),(531,15089887040847405711394),(532,9335174031760842064066),(536,3547451),(538,3449113),(539,3416349),(541,3383583),(545,8080624277618901082254),(547,1288081174165667865),(548,1824012830304206914),(549,139104933011640),(551,163425616307353245215308726278),(555,51680200933398),(557,3547439),(560,38689869460746878073782314),(561,19260629034),(565,12282405030),(566,125358487199944),(568,29059186753),(569,623997044287575772369884995762),(570,1035908187906162790),(576,3547457),(578,1558304301049831453),(579,1080944184179867760),(580,80273610948636),(586,7342227529734657007690),(587,3514703),(589,3187027),(590,3383639),(591,3449175),(592,3514711),(594,13356005721448725102666),(595,3948026620171897774106),(598,3514715),(601,986403780672577675),(602,117659489149014),(605,3449191),(606,8486326530506415587462),(607,284758551638698846532605239375),(610,15705358563),(613,3416427),(618,1859759),(621,623997044361407791257462669479),(622,70374046384198),(624,3416435),(625,3449203),(627,35063091961365645899743306),(630,2031861),(634,391843957598208026),(637,157783878418458),(640,1414180314733232157),(644,8590704705),(646,1032515441575166157706922516506),(647,28186771550),(648,28455207006),(649,8590704662),(650,133604085973038),(672,1288079527045947421),(673,131953609793590),(682,98967590600732),(691,819735405792378934),(693,837768498281513018),(695,864771402066083904),(696,1121502422369714342),(698,927821796849270862),(700,1135006073687965820),(703,9003105606939157643476),(705,1026919683100868776),(708,4722848419712927916061),(709,576519582283087951),(711,48384350666777),(713,133606032556210),(714,113261912399926),(715,1116998823010697336),(716,1058448728716075162),(718,7584071745),(722,118211594469399),(723,102816485294234),(778,423369154989801497),(801,1089977225246474354),(802,9298023807094487400602),(843,133605361377478),(844,196819561537603),(846,2629919),(847,2029367053930761338902),(849,19261292609),(850,1139547611097219256),(851,2941215),(853,544999332492353592),(855,27717009502),(856,4612231017210527285304),(857,3481959),(858,38689869460746878073749542),(862,819754099772031030),(863,3547423),(866,423364206314962966),(868,1099011912292032595),(869,166033168457775),(870,101167351095319),(872,166033436925999),(873,8965991420966902775942),(874,69955552220664109067963232467118645286),(880,105561438502976),(881,1139547611231568050),(882,70375052943382),(885,3481935),(886,3449143),(888,70377133736001),(889,3383643),(890,3468397754109376413722),(891,3416379),(892,2580767),(893,4612208486017445404701),(895,139104932520117),(896,139103523373250),(897,3481903),(898,576496490189807654),(899,105558351282222),(902,13087752347),(903,1053958323832209555),(905,23019053111),(907,108202661326189092844003375),(908,576517383460937775),(910,29058523174),(911,47832447180842),(912,3416445),(913,3514655),(916,1139547611231699122),(917,70373106638886),(918,3416411),(919,544965794837250073),(920,136352327803005),(921,136902688047273),(924,2744607),(925,23287521309),(926,1135039057694302232),(935,576512433712463894),(936,1035923583082487942),(938,16711983288),(942,8633913996085943459883),(943,73450877460088965743984778),(944,70375052943416),(946,16309305557),(948,9150639008432972570679),(950,102260688764955),(952,16912957609),(953,9150639005139001606187),(955,3948044634570608992298),(957,175929981149239),(958,3481963),(959,1414193508872806426),(960,14698438810),(961,8633918497494601515146),(963,1135044011537268948),(964,118211393167510),(965,157786026164253),(966,118208708395143),(967,131954280882240),(968,1094495120404332698),(970,8965959893569615552647),(974,125359024046274),(975,8634112159971199967296),(977,131956025802831),(978,1094477526070509718),(979,1094477526070542490),(980,16712089784),(982,1026919682631098536),(984,133605361377430),(985,9187564044322335940742),(987,1089990971021189321),(988,133605831123122),(989,16712106153),(990,120410617782426),(991,12013756554),(993,1094498968359362743),(994,2842911),(996,28790448157),(997,70377133736030),(999,1099011915513651410),(1000,157783878352922),(1001,47832514355250),(1003,66526292623385),(1005,1099011914909311159),(1007,8929066404873044705419),(1008,70375052623894),(1010,27918336094),(1011,576529479565672542),(1012,576512433309761562),(1014,14430126215),(1015,8486470663288825381058),(1016,623996742240588306150480822446),(1017,8486331036855090659496),(1019,43435675926554),(1020,13208413754460270772294),(1021,824256049930616982),(1023,1396163716999209010),(1024,136905574195431),(1025,11585037213481465954351),(1027,108203104088588605979025455),(1028,9298276039463033012434),(1029,968374537145409671),(1030,127008023134415),(1032,190221619183645),(1034,136905573802167),(1035,601707171482019217629267410998),(1036,8486484108109022879815),(1038,869297544634892342),(1040,68727597850718),(1042,3209981194295912513574),(1043,29058523178),(1044,19193880605),(1047,14429085767),(1048,1089990971021230278),(1051,138555110105300),(1052,8929066404872709161106),(1055,1094477526137757862),(1056,1089998118048161993),(1058,175929444278328),(1059,1135044011537268964),(1064,59485386977857125842466711586334097474),(1066,1094495120404373705),(1067,4722888963654916227154),(1070,136904768413865),(1071,136904701305001),(1072,118211594420409),(1078,1094498968963571890),(1079,73450582456316567458594962),(1080,599232499111769452597506064552),(1081,73147133372170714242826386),(1082,32438948847658),(1085,15369437304),(1086,1878064824006098994),(1087,128107534688406),(1088,1974499),(1089,136905573712024),(1090,2007282),(1091,1139547611231699154),(1094,8412544060560386654376),(1095,8634058074443668545626),(1097,9335174031210079281335),(1099,131953878499355),(1100,1135039056150757441),(1101,827016490278240978391689519178),(1102,131955221332032),(1103,131953878229050),(1104,133055538421906),(1106,864790096045736000),(1108,136355548954703),(1111,1080944184179867727),(1112,1099011912761753775),(1113,131955221282874),(1114,19193782298),(1115,9187505475537685807239),(1117,119857170497679),(1118,8486321992267675230262),(1119,16106774556),(1120,131956026753114),(1121,15369617521),(1122,16913219785),(1123,968389380820631698),(1124,72544183289043224811126926),(1126,1292596318933803034),(1127,7505115550093248009750285254524978),(1128,599232500292500700848365093064),(1129,13355929156955920621615),(1131,136904768495799),(1132,8597218684474540802242),(1133,8929061902373466046630),(1134,1121514518809747640),(1135,131956025983003),(1136,19193880635),(1138,136353267253361),(1139,9298276032309361516649),(1140,1099011915244781735),(1141,1288077326143430681),(1142,9150639029324163661929),(1143,1116991675178483832),(1145,13355924648408021327914),(1146,819740354534367366),(1147,138554572914812),(1152,133057014775922),(1153,138552290541681),(1154,124806650757288),(1155,8412557571359201657000),(1156,8412526040113757872262),(1158,9150404784419448447030),(1162,133605361377415),(1163,1094477526137757831),(1164,68915671629080378624761991),(1165,842270998262898835),(1166,968375087236792467),(1167,69823878640316744065187990),(1170,1121528811319910569),(1171,136904701386921),(1172,1121521114201645228),(1176,1053941280395296874),(1177,58829979639837),(1179,927840490828922958),(1180,8486430115490425069607),(1182,233653402034223),(1183,14630215707),(1184,157244793274427),(1185,8634058062895843262511),(1186,1139545412074274992),(1187,963872585039691799),(1188,117659959230487),(1190,1035926881885814886),(1191,463922442357039129),(1192,50030933491741),(1193,9150620988537844391975),(1194,1094502817254269129),(1195,8590581786),(1196,10551960980966120595481),(1197,2040037),(1198,11142887389289425362991),(1200,576527279065669687),(1202,1099011913835569335),(1203,118211594313875),(1204,124806113878154),(1206,1914089222441812010),(1208,15975704609036243050543),(1209,117660697673751),(1210,117659489140822),(1211,981902378725490711),(1212,75264118642582117221253288),(1213,14631002247),(1214,136905506693301),(1215,21139939354),(1216,66526762246199),(1217,127007955009614),(1218,1292591923034972189),(1219,8080601748622762098766),(1223,157243987943502),(1224,4722884448507799199770),(1226,51680200966170),(1227,126456924520550),(1228,8855491110951476633678),(1229,9150512902143969075257),(1231,1035875748353204252),(1232,1080962878159519856),(1233,601707776203323071159241900200),(1234,139103456207016),(1236,133605830860978),(1238,11142887376095554420783),(1239,8855491099955487432747),(1241,8634040080387332194393),(1243,1035947767908229147),(1247,157247075221595),(1248,9298240005716868702286),(1249,1089973376754573478),(1250,6789212565475876470904),(1251,626472924476817994559859818664),(1253,9298212957725321977899),(1257,119859250151451),(1258,1121528813870129335),(1261,599233709255209296722970951818)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577184,get4 s2577184 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577184 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9e1ee83db004d 0xa2c05bc0b70ab5 0x29c061843d086e 0x6418982c900c2) (w 0x2141bd8335050e 0x640ce807303da 0x1eec4d282f680e7 0x7940ce80730792)) (q (w 0x10141794073838a 0x8a41d882310466 0x1422039c0730456 0xbf428b40c38032) (w 0x1a5420a8606833b 0x5c43f841c58e62 0x24cc2a341ed8fb6 0x15220f8c5d90bca))) (q (q (w 0x642f985ff0b12 0x1a244c289be8463 0x94631f82358ac2 0x95e2a6858b0ab1) (w 0x8c20f6c2d303d9 0x174a134c1c50186 0x9be03980190a12 0x9ba143c2b10fdd)) (q (w 0x1e341af426f838a 0xebc0fa429b8f4a 0x2440a1811506ce 0x102c396845b05b6) (w 0x9f414781c50fca 0xe1c28a801904fe 0x9bc3f788c505e6 0x23141348383050e)))) (q (q (q (w 0x7b412585c084d3 0x23141be84c5050e 0x1cc2ee8661038a 0x6413485f70cbe) (w 0x640e287e483db 0x19840f680d50e42 0x9a4318830f04d2 0x1cb4408825683db)) (q (w 0x2042125c0190fca 0x10342af82578e76 0x202414782510496 0x23141be8881050e) (w 0xb1c19881d084d3 0x4a405c41d18562 0x169400c83de8173 0x92c14788090662))) (q (q (w 0x92a094c1d10172 0xa1c40481d1851e 0x9a405c8129098a 0x13f406a4129918a) (w 0x197c206837d0d5e 0x145206ac0190cc2 0x35432b88c50d96 0xe04205845b0b82)) (q (w 0x197c20681ed005a 0x1e8c00c81290cc2 0x67206ac1290c62 0x1afc06285131052) (w 0xb400c80b90816 0x7b41bd80190172 0x3541bd88c101aa 0x3560e887ee805b))))) (q (q (q (q (w 0x6406a85090bed 0x152206ac8c506fa 0xa3c128841104ae 0x198420885f68253) (w 0x1fbc06a812903a3 0x72a06ac8c506fa 0x4a62ee85470f16 0x7b646b834912f1)) (q (w 0x156212bc8110a99 0xb5c12b82631022 0x67406042698032 0x9a425786bf1052) (w 0x253c296426f8032 0x7b413786570b82 0xe0406285150252 0xdf43f7828f01aa))) (q (q (w 0x6401688c500e6 0x1cb4390835681ab 0x263c04c8995087a 0x7b600c854d0c6e) (w 0x6434188df094d 0x9f645f828b04df 0x9f431c840f03d9 0xe2c28a88c104a2)) (q (w 0x18e420783f683db 0x9bc2ad427d9332 0x13f413e824b081e 0x92e47b82690de6) (w 0x196c1b5840f0fcd 0xa3c12586610cb2 0x7b417087ef0772 0x6401688c501aa)))) (q (q (q (w 0x7b604c899481ab 0x1912125c37b01a9 0x1bc2057c12f015e 0x174c2f6826985c6) (w 0x1f2a057c073015e 0x44c0b9426f8032 0x44e00c85370b96 0x15820b9c40f04dd)) (q (w 0x44c0b9866103da 0x34c3d688b70432 0x11cc094812f024e 0x45428a80af018a) (w 0xeb41d48367070e 0x92c17083b90796 0xa8c23682f304fe 0xe0c3f78287051e))) (q (q (w 0x2314016895b01aa 0x231a016c01900e6 0x26042de40af92ce 0x125206ac0190c7a) (w 0x6416482cb051e 0x35606a85f28227 0x181a093c4ed0fb5 0x34a094c2e31132)) (q (w 0x644c0412f8256 0x7b60de86d482e7 0x8660f6847b1089 0x227a125c0190ec1) (w 0x72a13ec5d906f6 0x98c16b84af0d7e 0x177407e85e5051e 0x3f600c82ef05e2)))))) (q (q (q (q (q (w 0xb407e807304f9 0x258207ec0730bb2 0x8c42fb41cb8032 0x157c49986868463) (w 0x72c154c65f04ff 0x17fa0e5c0d50462 0x9fa118c5491266 0x72c1848231082a)) (q (w 0x10541b841cb81aa 0x17042e785c90b6e 0x35600c80d50396 0x8620e5c0190e9d) (w 0x18d419c85bd1272 0x17cc31e899b0c72 0x1b2c33d42198616 0x7b619c81ec84ff))) (q (q (w 0x20a4220870304fd 0x9fe00c805f0ab6 0x7b2158c8290aad 0x11ec21d82b101ea) (w 0xac60de884508ee 0xac42af895312a1 0x6402f830b04fe 0x21140f6847a84ff)) (q (w 0x195c32d81bd01ea 0x17c185827f0cbe 0x3541c1837b070e 0x17c10c878f0032) (w 0x3541c1837b070e 0x3541bd80310032 0x3540fd80fc81ab 0x24144e340d5805a)))) (q (q (q (w 0x21fc04a888281fb 0xc5c1e4870107d2 0x25601680d50306 0x1cc06ac1f10bb9) (w 0x93c194825c8307 0x49c18b84c50e02 0x60e0c18095005a 0x2f20f6c07304fa)) (q (w 0x86600c85f30d46 0xb32127c0190dc9 0x26c16c87f900ba 0x10dc39684bb016a) (w 0x148c060843d087e 0x18142a486010bfa 0x93c2fc856d0bee 0x1e44b2828f0432))) (q (q (w 0xa6c202809100c2 0xe1c18083650f4e 0xdec18581270706 0x2540f68183005a) (w 0x7ec0f6405d8032 0x1d3a02ec02d00ba 0x21fc2f38061082e 0x112c1f481b3068e)) (q (w 0x174c2f083c90e02 0xb402e80730032 0x7fc494844a80e7 0x205403940799126) (w 0x25402e83c900f2 0x2342016c035005a 0x17601687ef050e 0x6c4405807b01a5))))) (q (q (q (q (w 0x1e600c80bc80e7 0xaf203dc0190181 0x6405f40958032 0x2d600c82dc8137) (w 0xb5a05ec01905b5 0x6416140bf8032 0x49e00c82be8183 0xa120c1c01905bd)) (q (w 0x6422b41ed8032 0x9f600c86b084bb 0x143a13fc0190815 0x643f242858032) (w 0xac600c85108537 0x1f8215ec01909cd 0x6402f42bf8032 0xb0e00c889a80bf))) (q (q (w 0x1ad210dc0190435 0x6442b42cd8032 0xb5e00c844685a7 0x208216cc0191281) (w 0x643f442db8032 0xb7e00c86f485bb 0x250a171c01912b1 0x6428642f38032)) (q (w 0xbf600c846085ef 0x1c620a0c0190281 0x6430a430f8032 0xcc600c859c862f) (w 0x265219ac0191321 0x6436243398032 0xd5e00c83fa86ab 0xb02042c0190109)))) (q (q (q (w 0x6405d42c18032 0x2ee3e481a88033 0xd96121826303d9 0x621b4c0f504b9) (w 0x1e7402e401980ce 0x54e1a4815286db 0x17a40e4809712fd 0x54c32141c98aba)) (q (w 0xdec1bf863b0392 0xfa20e4c3810b5e 0x1a4c3808347110a 0x18940e486030822) (w 0x8ac1f241c98cde 0x194420885f48457 0xdc635f807a8693 0x10442db43958946))) (q (q (w 0x104429e43978ba2 0x10442fe43998a46 0x1be404d43a98d02 0x19dc20885fa8757) (w 0x18b420885f0875f 0x15fc1e589a2878b 0x18fc20885f2878f 0xe5c0eb8398879b)) (q (w 0x3021ccc06f00ce 0x10441184395872a 0xdfc1bd83cd04a2 0x1044344425183a2) (w 0xf6e0eb80c687a3 0xb241a487d3072e 0xe5e0d98157075a 0xd241cc82430729))))))) (q (q (q (q (q (q (w 0xe5c1db886d051e 0xdfc44083a9079a 0xddc1cd439786fa 0xfa21ccc0df021e) (w 0x3021cbc3f1072e 0xa3c1a483dd8486 0x69c24f83b710da 0x23403d81e3087e)) (q (w 0xf2c1f8839700c2 0xf341d4839907d2 0xdfc1bd888106fa 0x9443ce834707e2) (w 0x78e0e483c5075e 0xf24115895b0851 0x191c3e985c684a3 0xd1c10b83f0872f))) (q (q (w 0xe660e4825103c6 0x1e0407581f90e19 0x25f40a9895b0f3a 0x9d408e86588797) (w 0xedc37b828f03d6 0x24fc16c8157087a 0xf1c0fc80d505e6 0x1d9402f83cb005a)) (q (w 0xdfc1bd88810702 0x78c4ad81530732 0x56206ac1c904a2 0x90c18183210d4e) (w 0x182c30e8527132e 0xcdc00480350c1e 0x256c42382390f3a 0x3141be837b06fe)))) (q (q (q (w 0x72606a839d042a 0x21c213ac93904b9 0x275440a87f30312 0x5841cb42d983a6) (w 0x95a179c5c70bc6 0xe5e31786310526 0x176c28086f91051 0xb621ccc6410a9e)) (q (w 0x1dc406a839d0702 0x1dfc2e082d9842a 0x14b4475843d0dee 0x31406a893f0aa2) (w 0xc143b643c78392 0x20442ab430580f2 0xa4c15b83970486 0x1cb424f80c106fe))) (q (q (w 0xdf4182843d087e 0xc1606a81c90526 0xf1e0e483c70bb9 0x55c25784310a01) (w 0x74c28b81ad1022 0x1844a4894700ce 0xadc1e38293060a 0xe62182c0d5018a)) (q (w 0x28c0e981ad02ae 0x1721ccc3050392 0xfc41a0805d86fe 0xd0610a8239006a) (w 0xacc400803500b9 0xb2411c834103b2 0xe740e482150732 0x144450434181aa))))) (q (q (q (q (w 0xd0406a839d0392 0x8e41be82588683 0xe7410a87ed058e 0xb64051425981aa) (w 0xdfc1a0830504b2 0x7241be805c84b3 0x3541ce8239006a 0x7dc008405d842a)) (q (w 0x6b42b889190102 0x7e44928755120e 0xda4323401183a6 0xa4c3c540818b7e) (w 0x108400685550a82 0x7240a981f7103a 0x31406a805d0022 0x15e2008c25903f2))) (q (q (w 0x76402ec9a1081e 0x7ec31f41c983ba 0xe340ecc40f0516 0xb3c25d885084b3) (w 0x1ec2c7843f0512 0x19ec31c83030486 0x19a434185370c96 0xe1c48082590c3e)) (q (w 0x441ea838d0716 0xb9a12cc0c51292 0xedc32d84b30f7e 0xb0c147836504be) (w 0x110424f86eb0182 0x18e4121807b087e 0x2524341864b0cf6 0x13541c5838703b2)))) (q (q (q (w 0x9641c680c50022 0x6e00d801e83b3 0x26a00fc06100f5 0x5ac48e42598d3a) (w 0xa2643f835082d7 0x1ea161c0970135 0x1afc13f42cf88c6 0xc1606681a085b3)) (q (w 0xa6a1a0c0cd0289 0x19c03d43518e42 0xe660b7891a86cb 0xf0c054805104e5) (w 0x5bc06843c38152 0xf1e0d781ad01fe 0x81a1e5c3bb0c0d 0xee4364438f871e))) (q (q (w 0xf8e0a1805e87bf 0x3021f2c0990a91 0xc0c34343ef8e26 0xabc0fe842087ef) (w 0xff63e2818287f7 0x17fa204c37f0251 0xebc42343d187a2 0x71409481e3073a)) (q (w 0x1e7425f81d08817 0xf44181840b066e 0xdf41bd82390752 0xf141a48409079a) (w 0x4a40f1839d075e 0xdf41b641d1838a 0x76c063434986fe 0x74411c834883b7)))))) (q (q (q (q (q (w 0xf141d781e3073a 0x20c2094c129038a 0xc2c1768385015a 0x256c0318129006a) (w 0xd4094837f0616 0x4a41c4823c80c7 0x18e031837f0616 0x174a056c37f0615)) (q (w 0x7162f585b502e6 0x74634584170c05 0x1b820f0c1e1018d 0x196a0f1c5f50526) (w 0x78c20b864b0526 0x1eb21a4c12907ea 0x112c3d443a98316 0x22921d7c129015a))) (q (q (w 0x2b21e2c9a1082e 0xf120f0c3af03c2 0xebc05681e103b6 0xf6c1d741e186fe) (w 0x1b8c0e843c5815a 0x55c05e828f03c6 0x26421e84f50e5a 0x15241e285b70a82)) (q (w 0x18c1fa85f50bee 0x6cc1bf8129015a 0x120410541e3875e 0x179a1e2c4af0417) (w 0xd241e2821b03fe 0xbbc031857f03a2 0x105c094855b0cb6 0xfa41a18385098a)))) (q (q (q (w 0x7841d781b3015a 0xbc40f184170162 0x10141bf812905de 0xbb409440638252) (w 0x17fa031c063015b 0x1522058c687082a 0x196a0f0c55b082e 0x192a0f1c5f7082e)) (q (w 0x19ea10dc5f5082e 0x1312178c5fd082e 0x105c31c43298652 0x41a1a1c0630be6) (w 0xec426382f10602 0x112412283c90f9e 0xa44132826103a2 0x2d4341828f0692))) (q (q (w 0x1cb425d8485017a 0x237c45a843d087e 0x161c18583d50436 0x1e3c20b86690c3e) (w 0x4a40f082ed03c6 0xfc41478860820f 0xb4177883104b6 0x19ac083870100c6)) (q (w 0x105c176830b0c42 0x2f2083c1290f1e 0x78c46f81070e76 0x1e3c20b82ed03c2) (w 0xd430740bd8252 0x200446c83e8820f 0x7861bd861c83a3 0xfd4370837b0461))))) (q (q (q (q (w 0x2c20f1c129017a 0xc241bd80990846 0x78c20a855f05da 0xe6a058c129017a) (w 0x24404d41e38802 0x1ec39c81ec8437 0x2c2122c2630463 0x65e09480bd032e)) (q (w 0x7c418182930619 0x44c0ff82f3055e 0xfc404681d70366 0xdf40a680c700be) (w 0x354031834703c6 0xd4c05e81290162 0x24cc244411384c6 0x1c04004800f0026))) (q (q (w 0x44e089812901ce 0x1c0c0ff895d0bc9 0x17c22080c703ae 0x15641c088290d4a) (w 0x784058837b06fa 0x44e09480bd0226 0xdec498818b0d49 0x29c2eb414d83c2)) (q (w 0x3ac12181fd0fee 0x3ae1be81070c32 0x7b4249872d017d 0x78614982630486) (w 0x7c605383fd11c1 0x9864a681fd0bc5 0xa3c14981d107f5 0x253413083cf03e2)))) (q (q (q (w 0x53413180eb06fa 0x65c089806301aa 0x3ae09480bd0162 0x7c4157882f0fed) (w 0x78413181e5014e 0x65c089814d01d6 0x4a405880bd01aa 0x15540fe854681d7)) (q (w 0x53407584230132 0x2c40cb81290226 0x76c1f940eb817a 0x2c41e78701068e) (w 0x2b407586130caa 0x1772089c129017a 0x75c2e081ff0636 0x1a9402f80c70366))) (q (q (w 0x3541bd86590702 0x44c006837d0cae 0x2f40588613032e 0x3605680eb0252) (w 0x2b600683810685 0xc6c49b81ff0bb1 0xfa40d9810f079e 0x16f4056805f0d4a)) (q (w 0x18dc380834703c6 0x182c17f80d506f6 0x18d409483430c66 0xfc2056c063001a) (w 0x1c041a380ad07b6 0x18c17f86330c16 0xdf4094800d0686 0x4c4006c00d0686)))))))) (q (q (q (q (q (q (q (w 0x2b614980c080c7 0x2c6319860b0851 0x9e417d80f10281 0x132c08e88d306c2) (w 0xe042cf40bd8536 0xc0c0ff85d9017a 0x92c0e1837b0c6e 0x18d42b9839107ea)) (q (w 0x2c41e4863b026a 0x1bfc49b800d0be6 0x2f61be837f051a 0x3ae1d184e30509) (w 0xc0c1c087f302ae 0x14a40eb837b0c6e 0xee41468635017a 0xdf405883c90c76))) (q (q (w 0x30a058c37f001a 0x3c62f980bd801a 0x44e1688067024d 0x18fa093c7230135) (w 0xd441fc4129881e 0x65e00681a8829b 0x70e13f80ed0e39 0x244093c1270351)) (q (w 0x76e43e829a83a3 0xb5a0f0c2930b15 0x3410941e38132 0xb9a109c20903e3) (w 0x1a8c03c426184da 0x9b63be82b084cb 0x5361b5840f0299 0x17d213cc28b1305)))) (q (q (q (w 0x3d4062800d0e56 0xc7c2d080811292 0x9e432340818b7e 0x15c0bd40818102) (w 0x20625a808082f7 0x25d213cc195067d 0xc3c32342918102 0x192c2df85a106fa)) (q (w 0x193a148c2910102 0xabe006840d0022 0x3415781fb0ca1 0x20432580a30522) (w 0x28e38e827e8103 0x5b60b688811351 0xce2148c2630305 0x25c09342af812e))) (q (q (w 0xbce10480bc85e3 0xbb432d88df0169 0xbee17688de816b 0x1bdc0fd81eb0bcd) (w 0x2e417d809b087a 0x7ec44b42fb801a 0x10f439680b485ff 0xc9205ac2ff0136)) (q (w 0x6ac03080ed004e 0x3d41384309835a 0xc242e581c100ca 0xe1433d86390506) (w 0x161c30f89af0706 0x9a138c2770cd2 0xc2419085cb00ca 0x19ec341828306b2))))) (q (q (q (q (w 0xe341c583870c72 0x7a40ab82710b5a 0x187c10b81fb0bce 0x9dc00686690b0e) (w 0x10f437b855b016a 0x26c21f84bb086a 0x31429b868d05fe 0x9e17d800d0172)) (q (w 0x4842d683870645 0x9c0fd85e70236 0x9e00680b905f6 0x26c21e8437016d) (w 0x7dc39989a0816b 0x18843ce81f9042e 0x225c46f80270cd6 0x268205ac00d016a))) (q (q (w 0x2de07c81fd03fe 0x241c4d0818b0359 0x1a3a08dc0f90cd6 0x46c0fc860104d6) (w 0x74c05c40b7816e 0x30c300411b801a 0x2dc0d74121801a 0x7c60f88600816f)) (q (w 0x11dc0f881d30109 0x46a0f8c1b305f2 0x46e0f8800d03f6 0x7ec05c40b7816e) (w 0x3412541f1810a 0x9ae03080628497 0x7c409040b7816e 0xa0e030813084e3)))) (q (q (q (w 0xbee1f681911341 0x221217fc00d0535 0x9c41f6811b107e 0x7e417d43098236) (w 0x9c418480f9016e 0x9b41b040b78236 0x4f420383768237 0x9c649e82b084db)) (q (w 0x103434580d50d21 0x1c3c13940d5881e 0xfba054c00b0152 0x105c12742fb80de) (w 0xd340fd803a8613 0x1d540b8892510be 0x160a185c8d7034e 0x1d540b4830b03f2))) (q (q (w 0x3aa0d3c26b034e 0x90c05640eb8606 0x1c0417687b6815b 0xc2e48f831484d7) (w 0x6ba186c00d12e1 0x160c0ea828d0616 0xa360d3816902e2 0xc2e2f682c30ac1)) (q (w 0xf540e9887b1119 0xc7e12e805e8637 0xea2192c06104b9 0x3e448343438216) (w 0xd260d781ad03f2 0x18e431f814d0c6d 0x27141018387071a 0xfb407c83b90312)))))) (q (q (q (q (q (w 0x74c1ea81af035a 0x17a0c4c283010a 0x153a051c0ed0146 0x6ba1a6c51706ca) (w 0x2140e982830146 0x43442e40a38312 0xa0e0e781af0313 0x18407680f9063d)) (q (w 0x112c46d42838506 0x1dc40e780e10506 0x4a609486388507 0xe3402f87730671) (w 0x17ac2af8097070a 0x225c19c431f8826 0xc8c02f811d06a3 0xc7c2f38385071a))) (q (q (w 0x28c141831f8626 0xc8e4d783508507 0x28a1a8c05f070a 0xc8c02f431f863e) (w 0xd461c683508647 0x112c43843538c72 0xd660e982010712 0x8041ac8203126d)) (q (w 0x24da18fc31f0506 0xc7c1c682030402 0xe144e542838506 0x17c2b080970672) (w 0xa0c09485ed071a 0x28e0518353081e 0xa0e477840d0af1 0x28a18fc2c30699)))) (q (q (q (w 0x354349434d86fe 0x1ec18f894681ab 0x110438189ac863f 0x28c1bd854d0586) (w 0xd361a685d900be 0xd4e042840d0c79 0xd6615f86cd05b9 0x28e05183810699)) (q (w 0x3fc1a6c1f71211 0xd240d381ab01f2 0xd260e9875503f2 0xd24042838d0625) (w 0x7c405143498146 0xd860d381ae83e3 0x235a1b2c1d30ae2 0x7ec0e98315065e))) (q (q (w 0xcbe05181f106ca 0xcbc192c3250359 0x3b40e9834900be 0xcbe05181f106ca) (w 0x3b419781710649 0x17c0f881d306ca 0xd320f8c0a30692 0xd940fc8919124a)) (q (w 0x7c405181d30eaa 0xc941bf8352864b 0xdfc31f432583e2 0x28c0fd81f1064a) (w 0xe6c1f383d28147 0x1fcc09e81ff0276 0x7c60b883b301be 0x754088894507a5))))) (q (q (q (q (w 0xdda087c3b3021e 0x924086839b0806 0x7c449b810f107e 0xe041be816d06f6) (w 0xdfc0b888810766 0x9401187a4821f 0x7600e87948047 0x1aaa012c1390731)) (q (w 0x24142c9411185a2 0x5c43d381390686 0x10f20b6c18b0216 0x17dc303809b05ee) (w 0x7c60068259041e 0x34c06b82290f85 0x944b487c28493 0x96005839900a2))) (q (q (w 0x5c40d6816d0361 0x1354199835e82db 0x940d8816d00a6 0x17ca012c171000a) (w 0x17c26283850e0a 0x28c00684d50666 0x6c40d681b301da 0xd9c464425982e2)) (q (w 0xb2c15382e5064b 0x5b401281f3027a 0x40400e80230f86 0xecc0c6831d000e) (w 0x5c40d881ad0216 0x1f0c22182a68203 0x18fc37d854c85cb 0xe240ff86310be6)))) (q (q (q (w 0x3441af89090156 0x9408780a30202 0x8a40d8810b02da 0xc741dc87c3051e) (w 0x6b412c83b3031a 0x1bec31f40d182e2 0x261c2a681ff0c62 0x3fc1c687071212)) (q (w 0xc740c680d1027e 0x1f0c1d9828f0772 0x6b40b6810b04b2 0x3460b880a30362) (w 0x83c4c381b3122d 0x10ec17b84770c62 0x17cc31f8079087a 0x5c43228091001a))) (q (q (w 0x3fe05180e503fe 0x8c00e844312f5 0x7c2080c4c50f86 0x8a408080db0156) (w 0x13143f987c30366 0x3fc1c683850712 0x24406f8061004a 0x3940ff81710c8a)) (q (w 0x23a43a840db8146 0x644235822b1162 0x93c2b740ff81c2 0x9403080a3001a) (w 0x63612785f28203 0x2ac15384c5070a 0x94051800d0202 0x4060b880d100c2))))))) (q (q (q (q (q (q (w 0x3426283850431 0x100c1d2832483e3 0x1f0c1d982c5063a 0xdc017820703e2) (w 0x43c06d80610146 0x7cc048817101fe 0x15ba017c0d10202 0x34048802f04ca)) (q (w 0x34403080250146 0x1e9c1c78248805f 0x36c01280a3005e 0xbe0b880ff01a2) (w 0x3401783890319 0xbe06880610146 0x127435583df0225 0x83431e847705a2))) (q (q (w 0x24dc294862f03aa 0x6cc051800d0be6 0x1314172875e806f 0x5c401b83850712) (w 0x740118003004a 0x44431e401d922e 0x14a431783b903aa 0xe344588707126e)) (q (w 0x6cc0c5801d027e 0x2448b807500fa 0x5c405180db005e 0x10742fb401d81a2) (w 0x17fc2fe85f50c06 0x17f407586028047 0x6aa017c00d0bfe 0x3ec0ea803786c2)))) (q (q (q (w 0x46008800c80eb 0x32068c4170421 0x141bc40db8392 0x3ee01a87ee81d7) (w 0x236207fc95b108d 0x8dc1434101806a 0x44e0ec800c8223 0xea0c5c00b0785)) (q (w 0xd41b6403b92b6 0x6361048268806b 0x726104800d0421 0x44206dc0db0171) (w 0x90c17d41118466 0x7c61a284c483b3 0x7ce0ff81fd1209 0xe6a106c06f07b9))) (q (q (w 0x25c3e8420f8696 0x272c15742118586 0x10342b0805f0bda 0x83a10cc08505da) (w 0x7e42bc822b82aa 0x8fc10c81f704da 0xba420686770c5a 0x21417680b905d6)) (q (w 0x165c136822a8433 0xbac1748673047e 0xbb405c82190c52 0x1dcc108422b810a) (w 0x8642af822b0bd6 0x21417680b90702 0x21417680b906f6 0x8ae14580268433))))) (q (q (q (q (w 0x104c2af80970bd5 0x8ac0514233912e 0x197c2068660847f 0xaa420682348493) (w 0x92405c80a306f6 0xad211ac219010a 0x62124c4410e06 0x90c13185351366)) (q (w 0x200c32440198656 0x55c12480190bb6 0xdf41db87c300be 0x26405188810702) (w 0x1104375843d0dee 0xdf416040199052 0x193429c82d100ce 0x28c140828f0032))) (q (q (w 0x66414843f093e 0x98c32487d70a69 0x10f439680190306 0x6605180991052) (w 0xb442c7837d133d 0x19e051854f0a2e 0xb442c7837d1031 0x19c00c86410a5a)) (q (w 0x9c06282190146 0xdec11540198826 0x6600c80678146 0x28c140802d0cb9) (w 0x86401642498432 0x93e00c80a30502 0x93c34289330ab9 0x19c00c82490146)))) (q (q (q (w 0xe6c08689c28033 0x7ec0aa81cf080e 0x19e00c839d046a 0x8040fd821710e1) (w 0x19c1be82350702 0x104c0138019073a 0x24cc1bd86868033 0x642af865f047e)) (q (w 0x28a00cc2190146 0x6404240278516 0x157c209855a8033 0x179c20985ea80cf) (w 0x3e607c805e810b 0x2d20e7c31b0031 0x103c2ad4219804e 0x225c1ac42358ac2))) (q (q (w 0x640e980270bce 0x7dc0e740278432 0x9c01b818903f2 0x892013c01903a6) (w 0x5f40514189812e 0x5f601380190022 0x17c0be81c3035d 0x6400881d302a2)) (q (w 0x1c8c18f4151804e 0x9c00880c50352 0x7e4146417d8032 0x8540e983d510f6) (w 0x5f20d7c019004e 0xa041cd8347006a 0x74c05183d510f6 0x6140d78205027a)))))) (q (q (q (q (q (w 0x640138151042a 0x62051c02706fa 0xe043d9413d91ae 0x6ac0108027027a) (w 0x640e980a3035a 0x8639181968033 0x9e29680650b81 0xd52051c0a70521)) (q (w 0xeda09ec0f500ca 0x1fea0a8c2a302ea 0x2642a241098212 0x6be032813082fb) (w 0xfb20e1c97104fd 0x82412541cf83ae 0x75e49f89d283a7 0x16f2104c3c90f75))) (q (q (w 0x6a40378723116a 0x82407e4215857e 0x25dc0be809a81fb 0x5f6040807b00de) (w 0x8d2104c0190619 0x1e4401642198022 0x9dc13d835a844b 0x179418185e2847f)) (q (w 0x92e45e85c88493 0x972127c00d061d 0x99607a825980ca 0x16da134c6d30b31) (w 0x29c0c1424f849e 0x3413885d2814f 0xa0438380190bfe 0x1b82138c3850032)))) (q (q (q (w 0xaec16680c90782 0x342f785f90262 0x47c16a8019052e 0xe9c01782fd0232) (w 0x1e0c038815704be 0x13840cb87230436 0x17f4181800d0536 0x17c00e86030712)) (q (w 0x17fc14085f504e2 0x1e210dc019070a 0x99c0b2804900d6 0x17dc14982d30302) (w 0x17f4181821b0046 0x1c8c25684e10712 0x7430181970536 0x17bc00681930502))) (q (q (w 0x7942b780170ada 0xe142ff85f504e2 0x2f200bc38d0032 0x1400180170032) (w 0x6400681c28007 0x1ec03089708093 0x340d4827f0e46 0xffc001406b8032)) (q (w 0x154028816c8007 0x1460b887c3054e 0x22a0b2c2db0abd 0xe044544197809e) (w 0x19416741c38c7a 0x3d41c1867c8437 0xb5c21f86ed0346 0x99e00c85cd00ca))))) (q (q (q (q (w 0x14e400c81af0b99 0x7ec06a41af818a 0x1940c440d5835e 0x1a120c4c0190b9a) (w 0x50c36880cd04ce 0x173433686230312 0x110438180970032 0xaba0c4c55d0586)) (q (w 0xb0c22087030682 0x3140c48538835f 0x35606a85e90b5e 0x2f606a80bd0c05) (w 0xe3405e40d58702 0x53205ec0d51202 0xdfc01640d58776 0x14f4206826e8313))) (q (q (w 0xd3c1da42678a76 0x62414f87b1122a 0x99c1dc83bb017a 0x30a133c53b0a7a) (w 0x64291853b081a 0x892061c53d04ce 0x97c03f888100a6 0x31c24c81ed0032)) (q (w 0x90448a852906e2 0xb43d880610d2e 0x30c29880350472 0x62201ac37d06fe) (w 0x912029c03505da 0x14a4120852d00c2 0x1edc1bd85351062 0x14c417680530e02)))) (q (q (q (w 0xc4203fc0350a4e 0x8fc09b8181077a 0xc841ad83a70a76 0x1acc3be84e307d2) (w 0x1ddc25584a90772 0xb2414780bf057a 0x14d4181826300fe 0x90412d852906f6)) (q (w 0x149428c88310f6e 0x14b43808533017a 0xd4293853105da 0x1fe01a82ef00a6) (w 0x1c0205fc2ed0069 0xd429385311082 0xd602980bf00fe 0x14b2029c30f0a65))) (q (q (w 0xcc429b407f82ba 0x93205fc523006a 0xe2402940c38606 0x147c209828b0a52) (w 0x14ec01a85370032 0xe3414a40c7817e 0xd429b80c700be 0x5760fd80be818f)) (q (w 0xec4ab83890a51 0x31c29688c50132 0xd429b853d081e 0x21fa04cc15d0a2e) (w 0x1afc04c879d003e 0x149c29880ff04fe 0x57429e840f018e 0x237204cc0350a6e))))))))) (q (q (q (q (q (q (q (q (w 0x14c43ce829f042e 0x26405f80c70a4e 0xe24029851c818f 0x264063802d071a) (w 0x103c05f80190a3e 0xd429b815d0a7a 0x26601a836e80a7 0x14f2063c40f05b9)) (q (w 0x2f40b080c704d6 0x6428f80350a6e 0x149c28b80970132 0x14c29080bf0a62) (w 0x25f410180fc8133 0x8ec03f82be818f 0x31c29e840f012e 0x14dc29885170132))) (q (q (w 0x14c29080bf006a 0x14ec20982f080ff 0x14c290851700fe 0xb7a01ac0350a6e) (w 0x2f203fc11d04c6 0xc14397409990da 0x1e205fc0970382 0x32c20f809f09f6)) (q (w 0x33407980ef022e 0x1d7408e861b0cca 0x3400c805f03ca 0x27e008868280f3) (w 0x19421f86ed017d 0x642e4855905c6 0x2fe30d8665001a 0x1dcc05f80c50a69)))) (q (q (q (w 0x4fc00685e5013e 0x2fe0fd800c813f 0x1a2420680110d0d 0x27e341809f017e) (w 0x97418b81b700f1 0x14d42ac8065035e 0x642e4813f018a 0x7ec2f2861b0cca)) (q (w 0x3404f840f0d12 0x27e0fb800c80f3 0x3361c4828b0251 0x40a07ec1f900b9) (w 0x3bc079816302b6 0x172a08bc1a1033e 0x3400c85d1081e 0x18b4207862082bb))) (q (q (w 0x24e04980b282c7 0x16e0db810300b6 0x2ce4a4806500a5 0x103c06683690d01) (w 0x2fc0ae80b3016a 0x2fe00680c50032 0x642e584130b9d 0x16c18b40cd801a)) (q (w 0x10dc12e80f301de 0x16e032807b087a 0x65408b80c70179 0x97421f86ed00b6) (w 0x151c4e5806500f6 0x214062840f0a42 0x177c2f085d5135e 0x3400c80bf0eba))))) (q (q (q (q (w 0x178a02dc079023a 0x1bb40d080f506fa 0x1dcc0e0807b087e 0x3406280110a42) (w 0x16c03c811d027e 0x254c2068680817f 0x3d40fd801106fa 0x2fc02d80190342)) (q (w 0x1ec21f86ed001a 0x59c0208092818f 0xe741be89530346 0x10f421b811d0032) (w 0x16c03d843f0dda 0x157c03c81190196 0xc0c19f4041801a 0x3400c89530cfe))) (q (q (w 0xe4402080bd06fa 0x70403d843f0976 0x6dc21384c900b6 0x31c0df80790232) (w 0x10602d80110196 0x3420681fb0ce9 0x24c00886708127 0x10605f805b0082)) (q (w 0x14ea049c01100b5 0x34062853d081a 0x14e0628052818f 0x10404981fb018d) (w 0x1742020c00d017e 0x442e7840d03f6 0x16d4049c00d0032 0x14a05fc00d0032)))) (q (q (q (w 0x104037808100ca 0x1e408e805b017e 0x1482079c00d0032 0x10403280f3018a) (w 0x47402d80bf001a 0x10342e7404180f2 0x19401a405b8ba2 0x1ffc0cf808100f3)) (q (w 0x640a184550dda 0xc5c02d40bf801a 0x3ce0068019018e 0x3cc00880bf02b9) (w 0x252205fc00d018a 0x19ea079c065006a 0x20208bc681081e 0x57400680190e3e))) (q (q (w 0xeb419683e88233 0x65a0b3c2c90596 0x249c02e816703f2 0x2e40c2800d0032) (w 0x249c07e41198232 0x3400c811902f2 0x20205cc0b9030a 0x1a7a07ec2c9104a)) (q (w 0x3400c80c50166 0x15c07e411982ba 0x3d408c808b009e 0x640ae80b9022e) (w 0x2e60ab8041001a 0x3f61f581f1110d 0x21411983ab03cd 0x55c020821701fa)))))) (q (q (q (q (q (w 0x22c02b818502f2 0x160c006801903f6 0x22c0bc8057030e 0x6405c81fb0406) (w 0x4405cc185001a 0x131427683b081fb 0x22c0bc805706fa 0x3400c828303f2)) (q (w 0x22e07e80b9030a 0x46606f81850409 0x1940e0895306a9 0x6405f80c70126) (w 0x6402d4093801a 0x24c08c405b801a 0x22c1be81570082 0xce2045c0fd0172))) (q (q (w 0x7ec17681d70082 0x16a045c00d0116 0x10400880c7027a 0x1a04206867e80b7) (w 0x16e02d801106fa 0x16f2049c3b70179 0x31429480190436 0x2e6020837f001a)) (q (w 0x7ec2eb809d00fd 0x3430e86130a96 0x15aa03fc0b900b6 0x80c10085550422) (w 0x3402d804103f6 0x1fc10787008173 0x55407182ed04da 0x16e006805b0172)))) (q (q (q (w 0x179a03fc22b0625 0x8d418582c3081e 0x1a2420786828173 0x16c14580b4817f) (w 0x2cc39180b8816b 0x640a3835508b2 0x16c0ae8041001a 0xe2405a81288167)) (q (w 0x16c0ae80f5022e 0x2e6207865a816b 0xa3c180839f0125 0x31405a80b2818f) (w 0xca41f540b3801a 0x58443a40b58e52 0x25c2a240fd817a 0x640f581e702c2))) (q (q (w 0x22cc08cc0bd001a 0x2d40a184530dee 0x16c045804103ba 0xe2400680b303f6) (w 0x1af439480fc816b 0x6405a856b134a 0x80c0fd808b0082 0x2d600680b30402)) (q (w 0x201a07ec0410285 0x9242f1835d0726 0x4642f385e50b6a 0x115437b84cb0976) (w 0x1ca405e80fd08a6 0x10400c80b5098a 0x2cc0fd805b0116 0x104108408b801a))))) (q (q (q (q (w 0x2cc0fd808500ce 0x10602d808b001a 0x3a407180e700b9 0x179c20785ec80b7) (w 0x8a411780fa80cf 0x22e05c8660810b 0x1bdc04b81af03d1 0x23c0fd843d0a42)) (q (w 0xd428b873d0102 0x6428f85250a5e 0x102059c011001a 0x99408b40b58706) (w 0x6420288828173 0x2d405c80fd801a 0x1652059c0110166 0x3400c8041070a))) (q (q (w 0x3400c80b30b96 0xdec02040118022 0xb44aa879c8167 0xdec12c80cc816b) (w 0x104c29b40b98082 0x10405c853b06f6 0xe0c0bb40b98022 0x10405c80cd01ea)) (q (w 0x32008c0110166 0x2332008c011018a 0xe0403f4041812e 0x4402f807f871a) (w 0x2e600883568167 0x17a03cc07906e9 0xe1c02f40cd871a 0x4f602082e28233)))) (q (q (q (w 0x1fc00680c501f9 0x1ea03fc01100be 0xecc05e40fd80f2 0x51e10b800c8287) (w 0x764045886d0101 0x55c1db828f0146 0x25c46681e9017a 0x45c05982190032)) (q (w 0x1bdc1c380bf09aa 0x4a403d843d0e5a 0x1e4008805f071a 0x2e400680c502ba) (w 0x22ec0fa408b80fe 0xeb4151814910da 0xfc4080810d0566 0x7e404f805d1106))) (q (q (w 0x135404580670226 0x3140598019071a 0x17c0a3807f0172 0x17c1c5800d0022) (w 0xe2c02f408b8022 0x1744be80b2812f 0x53c05c807f0296 0x4402f800d0116)) (q (w 0x19c02082c28147 0x52c02e815d03ee 0x1fc05180bd046a 0x17c006808b029e) (w 0x2f2020c0b90022 0x27c4be8067027a 0x1fc0ae80b3001a 0xfc405a87a880bb))))))) (q (q (q (q (q (q (w 0x1741028113071a 0x6406282190e7a 0x2cc006801100be 0x4e406d805b02c6) (w 0x3605c807f0082 0x340e8401185b2 0x16e1c681c28083 0x19402ec00d0261)) (q (w 0x1fe006812680cf 0x1802045c06f00b9 0x27e30385ff01aa 0x1a0a051c00d0175) (w 0xa7c05e40b391da 0x2e61d880bc816b 0x2f205dc3070179 0xe7415540bf8da6))) (q (q (w 0x4061e480bc81b7 0x2f2086c00d07c1 0x5c405e4113854a 0x49e0ba80bc822f) (w 0x1e1a094c00d0395 0xa7405e4131873a 0x51e40480bc827b 0x20c20a5c7a50179)) (q (w 0x3426e414f873a 0x57600682f882ab 0xa120b1c00d04fd 0x3414d4167801a) (w 0x5d600681a882e3 0x2f20bbc00d0561 0x1ee405e41798eca 0x61600682be8303)))) (q (q (q (w 0x1eda0c3c8550179 0x21bc05e4189873a 0x65e1ce8872832b 0x2f20cfc39d0fbd) (w 0xe7407f41a1902e 0x6a61ce888481ff 0xb4a0d7c39d09b5 0x245405e41b7801a)) (q (w 0x70641f80bc837f 0x2f20e1c00d05b9 0x1ec405e41cb8632 0x75e1ce831483a3) (w 0x5020afc15f0179 0x341874141801a 0x776006837283b3 0x233a0f4c00d0669))) (q (q (w 0x112c05e41eb873a 0x7de1ce82f483e3 0x2f2100c2550179 0x13405e402d805a) (w 0xee1ce803a809b 0x2f2102c00d08e1 0xe744ed420f8f4e 0x85e12880bc8423)) (q (w 0x78210cc39d0565 0x3408d41e1801a 0x86e00682f08237 0x2f200ec01d0179) (w 0xe74011410f821e 0xbe1ce802e8047 0x20e20b6c16d0179 0x9405e422b873a))))) (q (q (q (q (w 0x76e00681da804b 0x852038c39d00e1 0x89405e400d801a 0x5460a880bc842b) (w 0x5ea112c2690179 0x14405e417b873a 0x17f41eb85f680a3 0x8be1dd810c817b)) (q (w 0x8ce0bb830312d9 0x5da11ac6350c6e 0x31403c42398efa 0x17fc40385b68477) (w 0x2440c2423f8bfa 0x9364a4805c848b 0x2e2052c0a50135 0xbcc2db40b9851e))) (q (q (w 0x956359817684a3 0x33a12cc82702c5 0x109c27584c904f2 0x33e0da81b901b2) (w 0xe442ef856903a6 0x138c25d813507ea 0x92206cc1ff02ce 0xdec1ea80d903fe)) (q (w 0x3640ff85d281b3 0x7fc0e240d98406 0x3640ff85e2836b 0x3661018193036a) (w 0x33a0c9c9b703d1 0x32c329837b111e 0x1dfc0f381bd013a 0x4d41fa83910426)))) (q (q (q (w 0x58c218848102c2 0x64c0b384e30976 0x7a2065c2ed01b2 0x80c06585f7013a) (w 0x156204ec0d905da 0xdec0de80cf0606 0x14fc2a4855303a6 0x12ec2718193013a)) (q (w 0xfd41c880d902ce 0xdf41768203026a 0x17dc0518548813b 0x32e10182ed02e6) (w 0x85c06582f30c09 0x74204ec203013a 0x32e0ca8099009e 0xbb40a3803d07e1))) (q (q (w 0x49c05a81cb027a 0x109426280cb0132 0x1ef40df804d0ace 0x26409380b503a2) (w 0x68201ec5c50196 0x2ae06580ab037e 0xf605581790079 0x1312055c0610309)) (q (w 0xf405a880d070a 0x16f444085428197 0x151201ec03d0196 0xa2c33540cb8586) (w 0x3663bd85d0819f 0x8ca093c09f0c09 0xbcc452413d86d6 0x58607380e901c6)))))) (q (q (q (q (q (w 0x17120bcc1b303a5 0x7644a6418583b2 0x39c07180e90712 0x3340b080190b8a) (w 0x39e0c2805e81c7 0x3a633580e31185 0x39e0b0801901cd 0x39c331837d019d)) (q (w 0x3a41c080e30c66 0x38e030805c819f 0x1a073c10105c1 0x33c2c14007819e) (w 0x406067890681d3 0x1eb20b0c0cf1231 0x33c0264185819e 0x64e067879c809b))) (q (q (w 0xda067c0cf06d9 0x39607281cd02c2 0x46a0b0c19903a5 0x88c10f805f023a) (w 0x38c129411d8baa 0x87c10e8154832b 0x29a0dac6090343 0x17ba053c221043e)) (q (w 0x95419341b983a6 0x6f607a821d0446 0xdf430b83810b36 0x185c1c481b4838b) (w 0x18220dec59b037a 0xe340de41cb8516 0x5d425680a6837b 0x187c0de81ca814f)))) (q (q (q (w 0xe340e541bd838a 0x18aa0e2c3810c3e 0x88c10f84a505da 0x55430441cb8c36) (w 0x79e10e821f070a 0x16e408e81a1021d 0x79c30d81c5037a 0x187c11c81ca821f)) (q (w 0x175208ec1e7021e 0xa0401640a7814e 0x16e400e81a1823a 0x82c26741c5837a) (w 0x24a40ff862b094a 0x131419981c10366 0x87c30d81c500a2 0x47400c85ef0446))) (q (q (w 0x6f42dc810f0c3e 0x640bc85ee8383 0x81a0e2c1bd0b72 0x1fcc07080df03e2) (w 0xe1c1c18117038a 0x6f42dc80190382 0x185c05d861a81bf 0x1acc3be87f9094a)) (q (w 0x57c04881830956 0x88c10f821d02da 0x45c087861f0442 0x37c31381bd0b72) (w 0x2ee08e86110c56 0x17bc05d80610611 0x187c0de85b90032 0x87411840bb821e))))) (q (q (q (q (w 0x16e206fc061043e 0x37e06f81bd003a 0x4740d081f300a1 0x45c0d6810b0176) (w 0x6f42dc80df0296 0x29c0de85b9003a 0xe52053c11d0c22 0x17ba05dc221043a)) (q (w 0x6f42dc80190412 0x7b424c823100c2 0x6e206fc21f043a 0x3860de85b90032) (w 0x22431381cf0a49 0xee404a80e107b2 0x2ec0ba81b70942 0x29c1108223043a))) (q (q (w 0x1832044c1bd0b72 0x37c3048089032a 0xfa431340898b36 0xcdc1bf861f0ff2) (w 0x59c1dc84bb0d32 0x884111821d036e 0x2260448617014e 0x22430480df0b35)) (q (w 0x612044c1b5071a 0x18a04ac0e500ea 0x1a031c5b700de 0x5cc346400780ea) (w 0x39400340758b96 0x18e41208230800f 0x2ee04785ca814f 0x55c2f388970385)))) (q (q (q (w 0x38602b896681bf 0x3960bb870307c5 0x192c0b7808b0b95 0x1c3a06fc0e101be) (w 0x3861a8838d070a 0x10407082610645 0x37c3c1410b871a 0x9841c6810b0016)) (q (w 0x1912005c04101c2 0x1bc2e5801905da 0x1640c782c90c96 0x2c31c81dd00c2) (w 0x6405d40598082 0x164150864b0242 0x16606f81750e46 0x18e40ba872301b9))) (q (q (w 0x172005c0590016 0x224081405980f2 0x6044800080f3 0x113a050c0890141) (w 0x22406440bb8112 0x22604484188193 0x156a029c08300a5 0x172c029853703c6)) (q (w 0x7440ba87230cb6 0x29a029c01901c6 0x97c0c982c7030e 0x91405a862105ce) (w 0x20e01681d100c2 0x39c1dc818d0d1d 0x1e2400e807505c2 0x18040418281032a)))))))) (q (q (q (q (q (q (q (w 0x2c2029c0e300a6 0x644b940758032 0x29e00c81968107 0x1522042c085019d) (w 0x17fa058c5d30436 0xb54370822d070a 0xbcc1bf80190c02 0x38c3c48192819f)) (q (w 0x1be037825081bb 0x33c040805d0106 0x2ea067c00f01ba 0x98c479835b026e) (w 0x77403080488177 0x37608a82588093 0x21a05cc3b90171 0x24a043c38906fa))) (q (q (w 0x34c06b822903de 0x37e08a80e481af 0x18b413182ed0c25 0x121c181813d0236) (w 0xe341c080150aea 0x45406b80df070e 0x56043847501a6 0x541c381390265)) (q (w 0x55200ac11501ca 0x4c00a40878486 0x16f200ac0731016 0x91c0f6407380ce) (w 0x35e0b2856081a7 0x17a02ac05501b5 0xac08d40db8292 0x49402f40298052)))) (q (q (q (w 0x68c0ab80c68057 0x171a063c0f50e2e 0x1c8c0be40df811e 0x3404040e182ea) (w 0xba4175804c801b 0x2c617980b0809b 0x82a071c1cd02d5 0x8ec02e40e58366)) (q (w 0x40e00c85b501cf 0x5d439180e70195 0x17a065c1030032 0x4ac02f4103825a) (w 0x43e26a805e8217 0x17a08dc13f0979 0x202c02f411d833e 0x3ae09f80ea8243))) (q (q (w 0x17a00ac01500bd 0x62c02f4125878e 0x2de05b805e8257 0x17a054c13f0151) (w 0x16c02f412d844a 0x17e097805e80b7 0xea058c0cb0161 0x30c2ff403b8312)) (q (w 0x181c30085f30bee 0xf2c01740c38bfa 0xbcc09340cb8c0a 0x4ce0f280b0825f) (w 0x4de33f813d0d29 0x1a240598769045d 0x57427785c90d0e 0x4de09b868c8167))))) (q (q (q (q (w 0x27e06a80d9013d 0x9ca06cc1fb0161 0x169c0fa811d02f6 0x5a405841398162) (w 0x40e08180b0827f 0x2c205fc0bf0161 0x45c058414983ea 0xae01580b0822f)) (q (w 0x2c2085c10b0161 0x5bc058414b83f2 0x57e0f780b082ab 0x2c20b2c1ff0161) (w 0x47405840a7814e 0x5a6099817e823b 0x2c2080c1010161 0x7f4058416b884a))) (q (q (w 0x5ce15c80b082df 0x2c2075c0eb0161 0x83c058417d8402 0x49609280b082ff) (w 0x2c2095c12b0161 0x2a405840b7816e 0x7600e80b08153 0x2c201bc0370161)) (q (w 0x5b40584183834e 0x61e11580b082db 0x2c20a8c1510161 0x144058412d825a) (w 0x6262d380b080a3 0x2c202fc05f0161 0x1c0584095812a 0x9601280b0800f)))) (q (q (q (w 0x2ea029c0530161 0x92c1d340b18266 0x1160348045008e 0x17c05f81130125) (w 0x75407c8036808f 0x174448683a080d3 0xfdc33f40938496 0xeec09186808177)) (q (w 0x1dec2e540bb8176 0x4f42e8409f813e 0x1bc02e40bf8b8e 0xb2411e805480df) (w 0x44e4e0823480ab 0x17a091c3e50135 0x2c204ac02b012a 0x294131830301a6))) (q (q (w 0x17c1508272814b 0x46409c40b18206 0x4ce08e80b101a7 0x138c176808b0125) (w 0x40c1398167051e 0x3340998081023a 0x49a069c0cd01a6 0x11dc0598137013e)) (q (w 0x31407e409f82ba 0xbb40498357013e 0x59c147872309c6 0x454081827302ea) (w 0x3340698005030e 0x5ac0964093823a 0xbb43f68147098a 0x11a04fc2e9016a)))))) (q (q (q (q (q (w 0x23c01840478216 0xd5c04081750e46 0x24e04980cd013e 0x9a059c0bd0bfd) (w 0x5d4391807b0146 0x198409e8658804f 0x67205ec65b0cae 0x5d4391807b004e)) (q (w 0x34e0498027818a 0x11dc0e481230bed 0x24c0ba872302ba 0x28c2a2409381a6) (w 0x20dc0a140a38b82 0x12142de40d382be 0x40e2e085c90a8a 0x2fe2e480bf0b95))) (q (q (w 0x17242e880d50b95 0x10404940d58b9e 0xd5c07380be8127 0x39e08c811501b2) (w 0x46407380cd0271 0x1640814027804e 0x20a02cc175095a 0x3ea041c06103a2)) (q (w 0x172073c0b511ba 0x33406280590106 0x9e02080270232 0x37a02cc0770161) (w 0x44c02c8081041a 0x1c8c1768193017e 0x9cc14781750942 0x46409c8115023a)))) (q (q (q (w 0xbb405f872301fa 0x4640ba8139022a 0x1660208357019a 0x45403bc2f30165) (w 0x9c08c82ff0996 0x8a041c0cd00b2 0x15c164802385e6 0x61c0a48157009e)) (q (w 0x46417f84e10106 0x53a02bc059004e 0x21411b80ff04b6 0x2b40f086788107) (w 0x152042c0bd0226 0x33400680910156 0x15c04880590126 0xee01d80e080ab))) (q (q (w 0x15401d80830019 0x16404980570122 0x234057400d86ae 0x2d40e8809901ce) (w 0x204013806e8077 0x34066810f0076 0xb407040278126 0x360068027019a)) (q (w 0x522013c1a503ad 0x2ec0ed403b8202 0x4841478157074e 0x42c05882ed04e6) (w 0x3404f816709c6 0x71c025803480ab 0xbb406581d30366 0x15402d814902ae))))) (q (q (q (q (w 0x3400c809f0222 0x3400c812e8097 0x464262804705da 0x14108817c808f) (w 0x3408582ed008e 0x464066804b098a 0x5fc176812e800b 0x3408c8019000a)) (q (w 0x5dc3be8076800b 0x61407c801500a2 0x131400c815f02de 0x1408c80cd001a) (w 0x56085802b022a 0x3403e81790249 0x17c0bc8172808f 0x5dc3be80b3008e))) (q (q (w 0x1408c80cd0032 0x11e006810b022a 0x11c08b818101a5 0x5408c84c5001a) (w 0x12e07281aa808f 0x11c028828b0225 0x3342628115002a 0x1400680b70232)) (q (w 0x42400d80da802b 0x8c07c801f03ee 0x5240ab81550202 0x1afc002801902ca) (w 0x5fc0b384e302c6 0x464066800d002a 0x1df417980c28037 0x6c00c817f02ee)))) (q (q (q (w 0x4640668005002a 0x2943234005801a 0x1df404280bd0c92 0x4ac39184970942) (w 0x44c0ba817700c2 0x73437f80e3035a 0x614080803f004a 0x46408a802b012a)) (q (w 0x4c200ac00d00d2 0x36a00dc1110512 0x1c41088033004e 0x4040b2813b0036) (w 0x1a40a481550306 0x59401d401b82fe 0xfb40c881ae803f 0x58c0e9804b0366))) (q (q (w 0x75c01b402382fe 0x1df4061802302f2 0x5fc00d801f02ee 0x640028069002a) (w 0xd5c08c80cd001a 0x1512002c0970082 0x17242de85c11266 0x5606e8004801b)) (q (w 0x2c47282db1205 0xe5c41487a28017 0x5d439184ad0016 0x5ec02782c901ae) (w 0x3640c38149070a 0x76433f400b802a 0x1a2447388068037 0x7ac00d82db0d02))))))) (q (q (q (q (w 0x3640a4815701aa 0x138c0bb86b3002a 0x2e002800b02ce 0x52407481a90f75) (w 0x2e00a800b0296 0x2c00ac24f0bf9 0xdec005c2f3000a 0x56c1df802e8037)) (q (w 0x174022806d00f2 0x8fc07a833b0282 0x18142db85f90bfe 0x138c0bb86b30bfa) (w 0x36400d82f302ce 0x224261401f800a 0x41402e811f067e 0x3d404e88a50282))) (q (q (w 0x16dc2b685ff0f3e 0x5dc35983910bfa 0x7c1ea837b05e6 0x7e005800501b2) (w 0xa62011c1d90009 0x130c263849b0142 0x4340ed82ad067a 0x3bc0cc819b04fa)) (q (w 0x1b41dd815d09de 0x23c04d8045028a 0x1c0c0ba872300ba 0x16040b384e302ee) (w 0x14011867f0d02 0xb6c2e740258722 0x2c00d80250ba2 0xbcc11f4025803e)))) (q (q (q (w 0xfa41f6833703be 0x20429982c90432 0x174047806100ca 0x5dc35981750e46) (w 0x7c00d8023000a 0x52c2db401b804a 0xf041d181690426 0x11dc2e181350192)) (q (w 0x11740b384e302ba 0x62b280f70002 0x1af40a982050b6d 0x11401481450002) (w 0x58c2e8805d0136 0x5dc38181750e46 0x92c2e3816709c6 0x9400d837b0b92))) (w 0x60058005003e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8486376072301742604403),(1,13893034119),(2,1589294),(3,136901479989383),(6,1053962173398040630),(8,287),(10,1035933479625818159),(11,7896138809285666750528),(12,1581239),(14,12281856078),(16,2351296),(20,58830448975883),(22,119861197521010),(23,70730646814484620961644594),(24,131955221250102),(26,14429650968),(27,136901547188390),(28,131956831207503),(30,986406528108871734),(32,155),(36,100610616074287),(38,127008291610738),(41,131955824672880),(46,22),(49,105565330792512),(51,450585),(53,12281454639),(57,113261912113177),(58,1139547611097129038),(61,2342934),(63,26),(64,14362787926),(67,56630687948874),(69,712759),(71,19193847863),(77,2342938),(81,14631223350),(83,869288196906827891),(84,1053962723153567791),(90,120410953375858),(92,124252666609747),(96,1540278906820018198),(99,7261870192064704909931283600498710),(100,255045873156951779398740230154),(103,14698537099),(104,21475762241),(108,2072769),(110,1400879),(116,98968060395688),(117,1035928529676689455),(120,13825998926),(121,100065759125527),(131,1597526),(141,8486326530504804843567),(148,4362534934),(159,12282405043),(166,68727262290027),(168,124259243548786),(172,157236001890329),(176,35737819209751),(177,432),(178,2072749),(182,100615649935474),(184,416),(186,428),(196,12148097178),(202,15503909071),(223,120410952753266),(232,120410952876146),(238,647190),(258,3547201),(266,968387183139569778),(285,12952461335),(294,14362787992),(299,1558358726875430990),(314,8486430115490425069590),(365,8389599347),(377,65),(498,105559223697435),(557,3547439),(576,3547457),(591,3449175),(598,3514715),(605,3449191),(610,15705358563),(695,864771402066083904),(886,3449143),(913,3514655),(918,3416411),(967,131954280882240),(975,8634112159971199967296),(1032,190221619183645),(1102,131955221332032),(1111,1080944184179867727),(1123,968389380820631698),(1146,819740354534367366),(1188,117659959230487)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577184 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (w 0x1400080dd0311 0x31c06040018082 0x6e0b081448017 0x29a00fc3830001) (w 0x1e3a011c0a901ba 0x116c02e801b0476 0x18c200dc00502c6 0xb24011828f04ae)) (q (w 0x24400d82f30be6 0x23c04d80610102 0x5d4256872300ba 0x41be801f000a) (w 0xc200dc0010712 0x7e00d800106fa 0x3442db80c50499 0x6542e581630902))) (q (q (w 0xdf400d8001003e 0x6444e40018002 0xdf400dc2f30002 0x3b40ea8036803f) (w 0x46c0a2813f01d2 0x58c0ee845b00c2 0x140b28007800e 0x7c00d800100ea)) (q (w 0xf040ab802e8047 0x51407680c90362 0x116c03080290086 0x4d40b181dd00fe) (w 0x17f43cf8607000e 0x12400c85f90bfe 0x8c078800506f6 0x6c0008019003e)))) (q (q (q (w 0x6e1f285f6800f 0x64303807f05da 0x400c860505b6 0x6a003c2f3000e) (w 0x184075856f019e 0xc00c805d0136 0x141c481750e46 0x1403580070002)) (q (w 0x90c00540018002 0x184048816c8007 0x1e000807b0136 0x6ec2de400b8022) (w 0xf405140118a52 0x77404585bc8037 0x8e07981dc803f 0x6a012c5b70be6))) (q (q (w 0x4a200dc0010046 0x6c2de801101e6 0xf40064011804a 0x252400f8080801b) (w 0x132005c00b0022 0x19c2db40118002 0x2c140801d0a46 0x364005c2f30002)) (q (w 0x8541b181508037 0x7440df88c711ea 0x405a800b0032 0x7403380a2803b) (w 0x760058019006a 0x1200fc37b0071 0x12ec00f80038006 0x56421f86ed093e))))) (q (q (q (q (w 0x8e00c8274803f 0x1bb424f84bb0005 0x23c00f843f0a66 0x252404080050046) (w 0x2c1c18019003a 0x2c00c837b0062 0x64079805c8007 0x344a4401d8016)) (q (w 0xc000801d03ba 0x14a2001c00b0032 0x2c00c800300e6 0x532006c3890007) (w 0x170402988110172 0x93400c803d06fe 0x15141c284c50b92 0x742e881710e5a))) (q (q (w 0x4001800d0036 0x202001c00b0032 0x84003400b80c6 0x58c102800a800f) (w 0x401680110017 0x1400a800b032a 0xa000c00705e6 0x24000c001018a)) (q (w 0x1611480008007 0x2003c00f0001 0x89c00040098026 0x24457860a8017) (w 0xe00380010006 0x2006c04105cd 0x14006400f820e 0xdf400140058016)))) (q (w 0x184c13180870c32 0xdec30e800f000a 0xe000860b0006 0x23c17980170b75) (w 0x3c0ba8723056e 0x400180070012 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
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
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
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
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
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
  intro h6 h7 h8 h15 h16 h24 h31 h55 h59 h61 h79 h94 h95 h108 h111 h112 h123 h125 h128 h136
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := negOk (f:=f) (i:=136) (fun eq => h136 ((endpointIff z 7 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u4 := (R (R (R (R u8 (R (R Z374 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u40 := (R (R (R (R u8 (R (R Z377 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u18 := Z883
  have u82 := Z884
  have u30 := (R u94 Z1500 94)
  have u34 := Z1712
  have u98 := Z1713
  have u36 := (R u40 (R u34 (R u4 Z1812 4) 34) 40)
  have u104 := (R u40 Z2011 40)
  have u110 := (R (R u112 (R (R (R Z2482 u104 104) u108 108) u111 111) 112) u128 128)
  have u80 := (R (R u112 (R (R (R Z2486 u104 104) u108 108) u111 111) 112) u128 128)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u68 := (R u4 Z141 4)
  have u78 := (R u110 (R u94 (R u80 Z713 80) 94) 110)
  have u46 := (R u110 Z2329 110)
  have good : Claims4 f s2577184 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u94 Z1539 94),(R u110 Z3220 110),Z4075⟩,⟨(R Z560 u79 79),Z1958,Z3619,Z4157⟩,⟨Z963,Z2488,Z3875,Z963⟩,⟨(R u18 Z1297 18),(R u127 (R u119 Z2841 119) 127),Z4005,(R u18 Z1297 18)⟩⟩,⟨⟨(R u65 Z128 65),(R u34 (R u1 Z1668 1) 34),Z3324,Z4096⟩,⟨(R u15 Z631 15),Z2103,Z3722,(R u15 Z631 15)⟩,⟨Z1043,(R (R Z2615 u55 55) u59 59),Z3924,Z1043⟩,⟨(R (R Z1366 u31 31) u59 59),(R (R Z2933 u59 59) u61 61),Z4023,(R (R Z1366 u31 31) u59 59)⟩⟩,⟨⟨(R u1 Z414 1),Z1746,Z3464,Z4114⟩,⟨(R (R (R u15 (R Z749 u7 7) 15) u16 16) u31 31),(R Z2195 u59 59),Z3792,(R (R (R u15 (R Z749 u7 7) 15) u16 16) u31 31)⟩,⟨(R (R (R Z1151 u24 24) u31 31) u55 55),Z2678,(R Z3942 u78 78),(R (R (R Z1151 u24 24) u31 31) u55 55)⟩,⟨Z1404,Z2972,Z4040,Z1404⟩⟩,⟨⟨Z512,Z1854,Z3574,Z4132⟩,⟨(R u82 Z907 82),(R u110 Z2307 110),Z3835,(R u82 Z907 82)⟩,⟨Z1248,(R (R Z2726 u55 55) u61 61),(R Z3960 u78 78),Z1248⟩,⟨Z1440,(R Z3093 u59 59),Z4058,Z1440⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1606,(R u63 Z3235 63),Z4079⟩,⟨Z575,(R u40 (R u8 Z2015 8) 40),Z3639,Z4161⟩,⟨(R u82 Z997 82),Z2537,Z3880,(R u82 Z997 82)⟩,⟨(R u82 Z1323 82),(R u127 (R u119 Z2849 119) 127),Z4010,(R u82 Z1323 82)⟩⟩,⟨⟨(R u1 Z211 1),(R u98 (R u65 Z1694 65) 98),Z3331,Z4100⟩,⟨Z663,Z2114,Z3737,Z663⟩,⟨Z1059,(R u119 Z2621 119),Z3928,Z1059⟩,⟨Z1381,Z2946,Z4028,Z1381⟩⟩,⟨⟨(R u1 Z423 1),(R Z1768 u36 36),Z3493,Z4119⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R (R Z2219 u108 108) u111 111) u123 123),Z3800,(R u18 (R u1 Z833 1) 18)⟩,⟨(R Z1176 u95 95),Z2691,(R Z3946 u78 78),(R Z1176 u95 95)⟩,⟨Z1414,Z2992,Z4045,Z1414⟩⟩,⟨⟨(R u15 Z524 15),Z1874,Z3579,Z4145⟩,⟨(R u82 Z914 82),(R u112 (R u110 Z2356 110) 112),Z3841,(R u82 Z914 82)⟩,⟨Z1262,Z2753,Z3985,Z1262⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z3118 u108 108) u123 123) u128 128),Z4062,(R (R (R Z1470 u30 30) u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R (R Z1630 u16 16) u24 24) u30 30) u31 31),(R u63 Z3268 63),Z4083⟩,⟨Z618,Z2065,Z3670,Z4165⟩,⟨(R u82 Z1011 82),(R u34 (R u18 Z2557 18) 34),Z3884,(R u82 Z1011 82)⟩,⟨(R u94 (R u82 Z1332 82) 94),Z2859,Z4015,(R u94 (R u82 Z1332 82) 94)⟩⟩,⟨⟨(R u65 Z232 65),(R u98 Z1731 98),Z3339,Z4104⟩,⟨(R Z670 u79 79),(R u110 (R u98 Z2148 98) 110),Z3756,(R Z670 u79 79)⟩,⟨Z1072,(R u119 Z2632 119),Z3933,Z1072⟩,⟨(R (R Z1393 u95 95) u123 123),(R (R Z2959 u123 123) u125 125),Z4032,(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z447 65),Z1781,Z3536,Z4123⟩,⟨(R u82 (R u65 Z859 65) 82),Z2233,Z3813,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1217,Z2696,(R Z3951 u78 78),Z1217⟩,⟨Z1426,Z3016,Z4049,Z1426⟩⟩,⟨⟨Z541,Z1898,Z3595,Z4149⟩,⟨Z924,(R u112 (R u110 Z2369 110) 112),Z3859,Z924⟩,⟨Z1274,Z2768,Z3992,Z1274⟩,⟨(R u94 Z1479 94),(R (R (R Z3122 u108 108) u123 123) u128 128),Z4066,(R u94 Z1479 94)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u94 (R u80 Z1646 80) 94),Z3317,Z4092⟩,⟨(R u15 Z622 15),Z2086,Z3688,(R u15 Z622 15)⟩,⟨Z1027,(R u98 (R u82 Z2583 82) 98),Z3920,Z1027⟩,⟨Z1349,(R (R Z2881 u24 24) u55 55),Z4019,Z1349⟩⟩,⟨⟨(R u65 Z239 65),(R u98 Z1737 98),Z3458,Z4110⟩,⟨(R (R (R u15 (R Z745 u7 7) 15) u16 16) u31 31),Z2174,Z3786,(R (R (R u15 (R Z745 u7 7) 15) u16 16) u31 31)⟩,⟨(R u94 (R u82 Z1107 82) 94),Z2652,Z3937,(R u94 (R u82 Z1107 82) 94)⟩,⟨Z1399,Z2965,Z4036,Z1399⟩⟩,⟨⟨Z455,Z1795,Z3542,Z4128⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z2298 u46 46),Z3828,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1236,Z2719,(R Z3956 u78 78),Z1236⟩,⟨Z1433,Z3087,Z4053,Z1433⟩⟩,⟨⟨Z548,(R u34 Z1911 34),Z3615,Z4153⟩,⟨Z948,(R u63 (R u15 Z2398 15) 63),Z3866,Z948⟩,⟨Z1283,Z2805,Z3996,Z1283⟩,⟨(R u94 Z1528 94),(R (R Z3199 u30 30) u61 61),Z4071,(R u94 Z1528 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u94 Z1541 94),(R u94 Z3221 94),Z4076⟩,⟨Z565,(R u40 Z1959 40),Z3620,Z4158⟩,⟨Z966,Z2499,Z3876,Z966⟩,⟨(R u82 Z1316 82),(R u127 (R u119 Z2843 119) 127),Z4006,(R u82 Z1316 82)⟩⟩,⟨⟨(R u65 Z129 65),(R u34 (R u1 Z1669 1) 34),Z3325,Z4097⟩,⟨(R u15 Z632 15),Z2106,Z3724,(R u15 Z632 15)⟩,⟨Z1044,(R (R Z2616 u55 55) u59 59),Z3925,Z1044⟩,⟨(R (R Z1367 u31 31) u59 59),(R (R Z2934 u59 59) u61 61),Z4024,(R (R Z1367 u31 31) u59 59)⟩⟩,⟨⟨(R u1 Z417 1),Z1763,Z3465,Z4116⟩,⟨(R (R u15 (R Z750 u7 7) 15) u31 31),(R Z2196 u59 59),Z3793,(R (R u15 (R Z750 u7 7) 15) u31 31)⟩,⟨(R (R (R (R Z1153 u7 7) u24 24) u31 31) u55 55),Z2681,(R Z3943 u78 78),(R (R (R (R Z1153 u7 7) u24 24) u31 31) u55 55)⟩,⟨Z1406,Z2977,Z4042,Z1406⟩⟩,⟨⟨(R u15 Z517 15),Z1866,Z3575,Z4142⟩,⟨(R u82 Z909 82),(R u110 Z2309 110),Z3837,(R u82 Z909 82)⟩,⟨Z1251,(R u119 Z2738 119),Z3982,Z1251⟩,⟨Z1441,(R Z3094 u59 59),Z4059,Z1441⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R (R Z1627 u16 16) u24 24) u30 30) u31 31),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4080⟩,⟨(R Z588 u16 16),(R u40 (R u8 Z2021 8) 40),Z3641,Z4162⟩,⟨(R u82 Z998 82),Z2538,Z3881,(R u82 Z998 82)⟩,⟨(R u94 (R u82 Z1325 82) 94),(R u127 (R u119 Z2850 119) 127),Z4012,(R u94 (R u82 Z1325 82) 94)⟩⟩,⟨⟨(R u1 Z212 1),(R u98 (R u65 Z1695 65) 98),Z3333,Z4101⟩,⟨Z664,Z2115,Z3738,Z664⟩,⟨Z1063,Z2623,Z3929,Z1063⟩,⟨(R (R Z1389 u95 95) u123 123),Z2947,Z4029,(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z440 65),Z1777,Z3496,Z4120⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R (R Z2221 u108 108) u111 111) u123 123),Z3803,(R u18 (R u1 Z836 1) 18)⟩,⟨Z1210,Z2692,(R Z3948 u78 78),Z1210⟩,⟨Z1421,Z2995,Z4046,Z1421⟩⟩,⟨⟨(R u15 Z525 15),Z1886,Z3589,Z4146⟩,⟨(R u82 (R Z916 u66 66) 82),(R u112 (R u110 Z2357 110) 112),Z3847,(R u82 (R Z916 u66 66) 82)⟩,⟨Z1264,Z2755,Z3986,Z1264⟩,⟨(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R Z3119 u123 123) u128 128),Z4063,(R (R (R Z1471 u30 30) u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z1631 u16 16) u24 24) u31 31),(R u63 Z3269 63),Z4084⟩,⟨(R u15 Z619 15),Z2076,Z3682,Z4166⟩,⟨(R Z1021 u68 68),(R u34 (R u18 Z2560 18) 34),Z3885,(R Z1021 u68 68)⟩,⟨Z1341,Z2870,Z4016,Z1341⟩⟩,⟨⟨(R u65 Z233 65),(R u98 Z1732 98),Z3341,Z4107⟩,⟨(R (R (R Z692 u6 6) u16 16) u30 30),(R u98 Z2151 98),Z3763,(R (R (R Z692 u6 6) u16 16) u30 30)⟩,⟨Z1074,(R u119 Z2633 119),Z3934,Z1074⟩,⟨Z1394,(R (R Z2960 u123 123) u125 125),Z4033,Z1394⟩⟩,⟨⟨(R u65 Z449 65),Z1789,Z3538,Z4125⟩,⟨(R u82 (R u65 Z862 65) 82),Z2239,Z3817,(R u82 (R u65 Z862 65) 82)⟩,⟨Z1223,Z2700,(R Z3953 u78 78),Z1223⟩,⟨Z1427,Z3017,Z4050,Z1427⟩⟩,⟨⟨Z542,Z1901,Z3596,Z4150⟩,⟨Z934,(R u110 (R Z2380 u78 78) 110),Z3860,Z934⟩,⟨Z1277,Z2779,Z3993,Z1277⟩,⟨(R u94 Z1481 94),(R (R Z3123 u108 108) u128 128),Z4067,(R u94 Z1481 94)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u80 Z1649 80),Z3318,Z4093⟩,⟨Z625,Z2091,Z3697,Z625⟩,⟨Z1037,(R u98 (R u82 Z2586 82) 98),Z3921,Z1037⟩,⟨Z1355,(R (R Z2911 u104 104) u128 128),Z4020,Z1355⟩⟩,⟨⟨Z342,(R u98 Z1739 98),Z3460,Z4111⟩,⟨(R (R u15 (R Z746 u7 7) 15) u16 16),Z2185,Z3787,(R (R u15 (R Z746 u7 7) 15) u16 16)⟩,⟨(R u94 (R u82 Z1113 82) 94),Z2656,Z3938,(R u94 (R u82 Z1113 82) 94)⟩,⟨Z1400,Z2966,Z4037,Z1400⟩⟩,⟨⟨Z460,(R u98 Z1828 98),Z3543,Z4129⟩,⟨(R u82 Z902 82),(R (R Z2299 u46 46) u61 61),Z3829,(R u82 Z902 82)⟩,⟨Z1239,(R (R Z2721 u55 55) u61 61),(R Z3957 u78 78),Z1239⟩,⟨Z1436,Z3088,Z4054,Z1436⟩⟩,⟨⟨Z554,(R u40 (R u34 Z1917 34) 40),Z3616,Z4154⟩,⟨Z951,(R u63 Z2399 63),Z3868,Z951⟩,⟨Z1285,(R u127 (R u119 Z2834 119) 127),Z3997,Z1285⟩,⟨(R u94 Z1530 94),(R (R (R Z3200 u30 30) u46 46) u61 61),Z4072,(R u94 Z1530 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u94 (R Z1551 u78 78) 94),(R u110 (R u94 Z3222 94) 110),Z4077⟩,⟨Z569,(R (R Z1984 u7 7) u55 55),Z3632,Z4159⟩,⟨Z970,Z2513,Z3877,Z970⟩,⟨(R u94 (R u82 Z1319 82) 94),(R u127 (R u119 Z2846 119) 127),Z4008,(R u94 (R u82 Z1319 82) 94)⟩⟩,⟨⟨(R u65 Z130 65),(R u98 (R u65 Z1689 65) 98),Z3327,Z4098⟩,⟨(R u15 Z633 15),Z2109,Z3733,(R u15 Z633 15)⟩,⟨Z1051,(R (R Z2619 u55 55) u59 59),Z3926,Z1051⟩,⟨Z1369,(R (R Z2935 u59 59) u61 61),Z4026,Z1369⟩⟩,⟨⟨(R u1 Z420 1),Z1764,Z3467,Z4117⟩,⟨(R u112 (R u80 Z822 80) 112),Z2211,Z3795,(R u112 (R u80 Z822 80) 112)⟩,⟨(R (R (R (R Z1154 u7 7) u24 24) u31 31) u55 55),Z2682,(R Z3944 u78 78),(R (R (R (R Z1154 u7 7) u24 24) u31 31) u55 55)⟩,⟨Z1412,Z2978,Z4043,Z1412⟩⟩,⟨⟨(R u15 Z518 15),Z1867,Z3577,Z4143⟩,⟨(R u82 Z910 82),Z2320,Z3839,(R u82 Z910 82)⟩,⟨Z1256,(R u119 Z2739 119),Z3983,Z1256⟩,⟨Z1447,(R Z3096 u59 59),Z4060,Z1447⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z1628 u24 24) u30 30) u31 31),(R u63 Z3265 63),Z4081⟩,⟨(R u80 Z597 80),(R u40 (R u8 Z2027 8) 40),Z3644,Z4163⟩,⟨(R u82 Z1000 82),Z2539,Z3882,(R u82 Z1000 82)⟩,⟨(R u82 Z1329 82),(R u127 (R u119 Z2852 119) 127),Z4013,(R u82 Z1329 82)⟩⟩,⟨⟨(R u1 Z213 1),(R (R u34 (R Z1729 u2 2) 34) u36 36),Z3335,Z4102⟩,⟨(R (R Z665 u78 78) u79 79),(R u34 Z2119 34),Z3739,(R (R Z665 u78 78) u79 79)⟩,⟨Z1064,(R u119 Z2626 119),Z3930,Z1064⟩,⟨(R (R Z1390 u95 95) u123 123),Z2948,Z4030,(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z443 65),Z1778,Z3521,Z4121⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z2222 u111 111) u123 123),Z3806,(R u18 (R u1 Z838 1) 18)⟩,⟨Z1212,Z2693,(R Z3949 u78 78),Z1212⟩,⟨Z1424,Z3003,Z4047,Z1424⟩⟩,⟨⟨(R u15 Z529 15),Z1892,Z3591,Z4147⟩,⟨Z917,(R u112 (R u110 Z2358 110) 112),Z3854,Z917⟩,⟨Z1268,Z2761,Z3987,Z1268⟩,⟨(R (R Z1473 u31 31) u61 61),(R (R (R Z3120 u108 108) u123 123) u128 128),Z4064,(R (R Z1473 u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u94 Z1643 94),(R u63 Z3271 63),Z4090⟩,⟨(R u15 Z620 15),Z2077,Z3684,Z4167⟩,⟨Z1023,(R u34 (R u18 Z2561 18) 34),Z3886,Z1023⟩,⟨Z1343,(R u40 Z2871 40),Z4017,Z1343⟩⟩,⟨⟨(R u65 Z237 65),(R u98 Z1735 98),Z3434,Z4108⟩,⟨(R (R (R Z694 u16 16) u30 30) u46 46),(R u110 (R u98 Z2160 98) 110),Z3773,(R (R (R Z694 u16 16) u30 30) u46 46)⟩,⟨Z1076,(R Z2644 u123 123),Z3935,Z1076⟩,⟨Z1395,(R (R Z2961 u123 123) u125 125),Z4034,Z1395⟩⟩,⟨⟨(R u65 Z450 65),Z1790,Z3539,Z4126⟩,⟨(R u82 (R u65 Z864 65) 82),Z2276,Z3823,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1226,Z2707,(R Z3954 u78 78),Z1226⟩,⟨Z1429,Z3071,Z4051,Z1429⟩⟩,⟨⟨Z546,Z1903,Z3613,Z4151⟩,⟨Z935,(R u63 Z2394 63),Z3861,Z935⟩,⟨Z1280,Z2794,Z3994,Z1280⟩,⟨(R (R Z1499 u95 95) u125 125),Z3177,Z4068,(R (R Z1499 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u34 (R u1 Z1663 1) 34),Z3321,Z4094⟩,⟨Z628,Z2096,Z3716,Z628⟩,⟨Z1038,(R u98 (R u82 Z2587 82) 98),Z3922,Z1038⟩,⟨(R (R Z1363 u31 31) u59 59),Z2912,Z4021,(R (R Z1363 u31 31) u59 59)⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),(R u98 Z1742 98),Z3462,Z4112⟩,⟨(R (R (R u15 Z747 15) u16 16) u31 31),(R Z2191 u59 59),Z3789,(R (R (R u15 Z747 15) u16 16) u31 31)⟩,⟨(R u94 (R u82 Z1120 82) 94),(R Z2670 u36 36),Z3939,(R u94 (R u82 Z1120 82) 94)⟩,⟨Z1401,Z2968,Z4038,Z1401⟩⟩,⟨⟨Z472,(R (R (R Z1850 u68 68) u104 104) u108 108),Z3559,Z4130⟩,⟨(R u82 Z903 82),(R (R Z2300 u46 46) u61 61),Z3830,(R u82 Z903 82)⟩,⟨Z1242,(R (R Z2722 u55 55) u61 61),(R Z3958 u78 78),Z1242⟩,⟨Z1438,Z3089,Z4055,Z1438⟩⟩,⟨⟨Z558,(R u110 (R u98 Z1936 98) 110),Z3617,Z4155⟩,⟨Z952,(R u63 (R u15 Z2401 15) 63),Z3873,Z952⟩,⟨Z1286,(R u127 (R u119 Z2837 119) 127),Z3998,Z1286⟩,⟨(R u94 Z1533 94),(R (R (R Z3201 u30 30) u46 46) u61 61),Z4073,(R u94 Z1533 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u94 (R Z1552 u78 78) 94),(R u110 (R u94 Z3223 94) 110),Z4078⟩,⟨(R u4 Z573 4),(R (R Z2006 u104 104) u111 111),Z3633,Z4160⟩,⟨(R u18 Z974 18),Z2525,Z3879,(R u18 Z974 18)⟩,⟨(R u82 Z1322 82),(R u127 (R u119 Z2847 119) 127),Z4009,(R u82 Z1322 82)⟩⟩,⟨⟨(R u8 (R u4 Z146 4) 8),(R u98 (R u65 Z1692 65) 98),Z3328,Z4099⟩,⟨(R u15 Z634 15),Z2112,Z3735,(R u15 Z634 15)⟩,⟨Z1058,(R (R Z2620 u55 55) u59 59),Z3927,Z1058⟩,⟨Z1370,(R (R Z2938 u59 59) u61 61),Z4027,Z1370⟩⟩,⟨⟨(R u1 Z421 1),Z1765,Z3488,Z4118⟩,⟨(R u80 (R (R (R Z824 u72 72) u78 78) u79 79) 80),(R (R (R Z2217 u108 108) u111 111) u123 123),Z3799,(R u80 (R (R (R Z824 u72 72) u78 78) u79 79) 80)⟩,⟨(R (R (R Z1155 u7 7) u31 31) u55 55),Z2690,(R Z3945 u78 78),(R (R (R Z1155 u7 7) u31 31) u55 55)⟩,⟨Z1413,Z2991,Z4044,Z1413⟩⟩,⟨⟨(R u15 Z519 15),Z1872,Z3578,Z4144⟩,⟨(R u82 Z912 82),(R (R Z2328 u111 111) u125 125),Z3840,(R u82 Z912 82)⟩,⟨Z1260,(R Z2751 u125 125),Z3984,Z1260⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),Z3112,Z4061,(R (R (R Z1469 u30 30) u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z1629 u16 16) u30 30) u31 31),(R u63 Z3266 63),Z4082⟩,⟨(R (R Z615 u68 68) u108 108),Z2064,Z3651,Z4164⟩,⟨(R u82 Z1007 82),(R u34 (R u18 Z2551 18) 34),Z3883,(R u82 Z1007 82)⟩,⟨(R u94 (R u82 Z1331 82) 94),(R u119 Z2855 119),Z4014,(R u94 (R u82 Z1331 82) 94)⟩⟩,⟨⟨(R u65 Z231 65),(R u98 Z1730 98),Z3337,Z4103⟩,⟨(R (R Z666 u78 78) u79 79),(R u34 Z2125 34),Z3741,(R (R Z666 u78 78) u79 79)⟩,⟨Z1069,(R u119 Z2627 119),Z3932,Z1069⟩,⟨(R (R Z1392 u95 95) u123 123),Z2958,Z4031,(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z446 65),Z1780,Z3524,Z4122⟩,⟨(R u18 (R u1 Z840 1) 18),Z2227,Z3809,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1213,Z2695,(R Z3950 u78 78),Z1213⟩,⟨Z1425,Z3004,Z4048,Z1425⟩⟩,⟨⟨(R u15 Z531 15),Z1893,Z3593,Z4148⟩,⟨Z922,(R u112 (R u110 Z2367 110) 112),Z3858,Z922⟩,⟨Z1273,Z2767,Z3988,Z1273⟩,⟨(R u94 Z1478 94),(R (R Z3121 u108 108) u123 123),Z4065,(R u94 Z1478 94)⟩⟩⟩,⟨⟨⟨Z88,(R u94 (R u80 Z1644 80) 94),(R u63 Z3273 63),Z4091⟩,⟨(R u15 Z621 15),Z2080,Z3686,(R u15 Z621 15)⟩,⟨Z1025,(R u98 (R u82 Z2577 82) 98),(R Z3918 u78 78),Z1025⟩,⟨Z1344,(R u40 Z2876 40),Z4018,Z1344⟩⟩,⟨⟨(R u65 Z238 65),(R u98 Z1736 98),Z3452,Z4109⟩,⟨(R (R (R (R Z695 u6 6) u16 16) u30 30) u46 46),Z2170,Z3784,(R (R (R (R Z695 u6 6) u16 16) u30 30) u46 46)⟩,⟨(R u18 Z1083 18),Z2647,Z3936,(R u18 Z1083 18)⟩,⟨Z1397,(R (R Z2964 u123 123) u125 125),Z4035,Z1397⟩⟩,⟨⟨(R u65 Z452 65),Z1792,Z3540,Z4127⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R Z2297 u46 46) u61 61),Z3826,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1235,Z2710,(R Z3955 u78 78),Z1235⟩,⟨Z1430,Z3085,Z4052,Z1430⟩⟩,⟨⟨Z547,(R u40 (R u34 Z1906 34) 40),Z3614,Z4152⟩,⟨Z936,(R u63 Z2396 63),Z3864,Z936⟩,⟨Z1282,Z2804,Z3995,Z1282⟩,⟨(R u94 Z1527 94),(R (R Z3198 u46 46) u61 61),Z4069,(R u94 Z1527 94)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u34 (R u1 Z1666 1) 34),Z3323,Z4095⟩,⟨(R u15 Z630 15),Z2102,Z3719,(R u15 Z630 15)⟩,⟨Z1039,Z2594,Z3923,Z1039⟩,⟨(R (R Z1364 u31 31) u59 59),Z2932,Z4022,(R (R Z1364 u31 31) u59 59)⟩⟩,⟨⟨Z406,(R u98 (R Z1745 u66 66) 98),Z3463,Z4113⟩,⟨(R (R (R u15 (R Z748 u7 7) 15) u16 16) u31 31),(R Z2193 u59 59),Z3791,(R (R (R u15 (R Z748 u7 7) 15) u16 16) u31 31)⟩,⟨Z1129,(R Z2673 u36 36),(R Z3941 u78 78),Z1129⟩,⟨Z1402,Z2969,Z4039,Z1402⟩⟩,⟨⟨(R (R Z510 u66 66) u78 78),Z1852,Z3572,Z4131⟩,⟨(R u82 Z906 82),(R Z2302 u61 61),Z3833,(R u82 Z906 82)⟩,⟨Z1247,(R (R Z2724 u55 55) u61 61),(R Z3959 u78 78),Z1247⟩,⟨Z1439,(R Z3092 u59 59),Z4057,Z1439⟩⟩,⟨⟨(R Z559 u79 79),(R u110 (R u98 Z1948 98) 110),Z3618,Z4156⟩,⟨Z960,(R u63 (R u15 Z2402 15) 63),Z3874,Z960⟩,⟨(R u18 Z1290 18),(R u127 (R u119 Z2840 119) 127),Z4004,(R u18 Z1290 18)⟩,⟨(R u94 Z1535 94),(R (R (R Z3202 u30 30) u46 46) u61 61),Z4074,(R u94 Z1535 94)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
