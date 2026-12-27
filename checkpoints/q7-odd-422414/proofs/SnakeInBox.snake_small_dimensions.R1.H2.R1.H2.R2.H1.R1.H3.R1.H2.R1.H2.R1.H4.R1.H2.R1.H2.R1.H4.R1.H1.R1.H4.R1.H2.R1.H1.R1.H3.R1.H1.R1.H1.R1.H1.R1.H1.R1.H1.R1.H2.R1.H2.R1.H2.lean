import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2577759 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 15637749927) (lf 999913480378728646) (lf 141303956185273)) (node (lf 112710479126669) (lf 7852171315) (lf 8120901717) (lf 3178841)) (node (lf 1677910035) (lf 103916399583387) (lf 9445746397716005126304) (lf 10469998620)) (node (lf 2214813719) (lf 7047094345) (lf 1062978719843958954) (lf 15033983072))) (node (node (lf 4764852231) (lf 129205167055019) (lf 123709085573321) (lf 2097374)) (node (lf 783705509597364358) (lf 16443154581) (lf 136904298930329) (lf 10470162460)) (node (lf 100065759912082) (lf 11658900734477227950108) (lf 958565) (lf 15436374118)) (node (lf 6509830169) (lf 7181279307) (lf 64329148555347) (lf 15369617486))) (node (node (lf 92919001325703) (lf 11745444006) (lf 116562394103954) (lf 3277077)) (node (lf 1204243) (lf 101167352037526) (lf 8389369941) (lf 1179772)) (node (lf 7969822190145161576584) (lf 1728707) (lf 127558852821190) (lf 1876142)) (node (lf 1859747) (lf 5167996941) (lf 2007157) (lf 15705350250))) (node (node (lf 10403029131) (lf 102816619602099) (lf 14564368533) (lf 3309875)) (node (lf 14161240211) (lf 136901614297241) (lf 53332555800609) (lf 10201563160)) (node (lf 102265051635858) (lf 6912860231) (lf 1049465172316979368) (lf 136351656640566)) (node (lf 1324087979878400006) (lf 8707854109071898132620) (lf 1103514964915290292) (lf 16644014200)))) (node (node (node (lf 1597575) (lf 1044936279962468488) (lf 999912930287337614) (lf 1121530463204868280)) (node (lf 918828892453707914) (lf 4094074901) (lf 6510288921) (lf 3162467)) (node (lf 1677910023) (lf 103366643826842) (lf 63229100089443) (lf 12215148598)) (node (lf 2147696662) (lf 15638012103) (lf 7315742797) (lf 15435874371))) (node (node (lf 9597689991) (lf 8633859947400709554314) (lf 123709085524113) (lf 3187075)) (node (lf 927837190347636870) (lf 31339772796951) (lf 6241804315) (lf 12214992950)) (node (lf 48930482233367) (lf 103915929829532) (lf 2007269) (lf 16241680498)) (node (lf 123705863905425) (lf 7181262859) (lf 63779392733234) (lf 136353267253326))) (node (node (lf 110512261243017) (lf 96218677297294) (lf 6241820755) (lf 3260709)) (node (lf 5570224147) (lf 31339772813337) (lf 68725987057749) (lf 11678187544)) (node (lf 237595) (lf 1679555) (lf 127558852591782) (lf 16644423800)) (node (lf 1384611) (lf 7315628109) (lf 68727329415253) (lf 16644874360))) (node (node (lf 11476787339) (lf 133603213615283) (lf 9003002018649834406036) (lf 3350935)) (node (lf 10182981059645553156114) (lf 1116994424628740264) (lf 53332488618016) (lf 100066027552796)) (node (lf 3394471143134332141588) (lf 98531217785703672605851654) (lf 59380809351242) (lf 113262180548666)) (node (lf 127005338443943) (lf 44535523106831) (lf 66528306077753) (lf 127005338443943)))) (node (node (node (lf 1335443) (lf 1342130965958639626) (lf 53331750412361) (lf 68727329366077)) (node (lf 1216014781350232070) (lf 12685058227) (lf 66526963769429) (lf 3285391)) (node (lf 3691175955) (lf 1548349) (lf 133606435250403) (lf 1597603)) (node (lf 1318945) (lf 14027399305) (lf 130307833233612) (lf 16241279043))) (node (node (lf 10134610055) (lf 11611234445) (lf 696403) (lf 3285391)) (node (lf 114908697059465) (lf 30790016876566) (lf 6174687258) (lf 13825605710)) (node (lf 119307280507029) (lf 466977) (lf 57181517660230) (lf 1335420)) (node (lf 1335331) (lf 129206509461643) (lf 134706483716275) (lf 126458870415456))) (node (node (lf 1006739467) (lf 63225878454323) (lf 7852499029) (lf 3211559)) (node (lf 10134659219) (lf 3825639449) (lf 123709890928797) (lf 113259898847256)) (node (lf 3959644171) (lf 1876169) (lf 7047274569) (lf 13087719478)) (node (lf 1482921) (lf 15906480331) (lf 112434528969722038816768052) (lf 133056342933606))) (node (node (lf 13624500363) (lf 133602945163411) (lf 5570617367) (lf 3342661)) (node (lf 99516339626131) (lf 33539064422427) (lf 123710025212065) (lf 113260167282716)) (node (lf 121506572181645) (lf 927851487757353094) (lf 130307900334283) (lf 126456320278586)) (node (lf 127005875364007) (lf 43985767284750) (lf 66528238960696) (lf 127005875364007)))) (node (node (node (lf 1006706695) (lf 102815948431499) (lf 6510223433) (lf 68727262249020)) (node (lf 113809185431687) (lf 12416622741) (lf 123709622493337) (lf 3252619)) (node (lf 3691175943) (lf 68723570860085) (lf 1876069) (lf 15033720928)) (node (lf 270361) (lf 8560262142083443769480) (lf 893009) (lf 1015875))) (node (node (lf 13355901063) (lf 15906218125) (lf 679955) (lf 3244301)) (node (lf 936828446616682632) (lf 101717107859607) (lf 6510321749) (lf 15436218470)) (node (lf 6789122479188201341064) (lf 680003) (lf 128108608643271) (lf 1597614)) (node (lf 811043) (lf 1053955576127045770) (lf 134156727894194) (lf 15033401440))) (node (node (lf 2885902347) (lf 63225878437907) (lf 16443416787) (lf 3309867)) (node (lf 10403111059) (lf 101717107974297) (lf 15101321423) (lf 126454038577176)) (node (lf 3959644171) (lf 1026937276964864194) (lf 136904835915945) (lf 15369420854)) (node (lf 1876149) (lf 14027432077) (lf 136905641320629) (lf 136355146301546))) (node (node (lf 86321394720907) (lf 8929061900174174208146) (lf 5906153494) (lf 3162443)) (node (lf 954862087250813074) (lf 32989308600346) (lf 141302345441489) (lf 126454307012636)) (node (lf 8117414157133615939732) (lf 5436416071) (lf 129758144512202) (lf 12483264570)) (node (lf 8486285992611741450374) (lf 114912858267791) (lf 141303956283577) (lf 8486285992611741450374))))) (node (node (node (node (lf 1138823) (lf 12416524425) (lf 936862535504150670) (lf 1153058410180968664)) (node (lf 112711552868493) (lf 4094107701) (lf 5973385241) (lf 3342681)) (node (lf 1677910035) (lf 102816351084699) (lf 9445746397715736690848) (lf 1425443)) (node (lf 2214813711) (lf 7047159881) (lf 129207784521898) (lf 1876035))) (node (node (lf 2617434119) (lf 129204361715851) (lf 114912858284177) (lf 17249018081)) (node (lf 927820697673220230) (lf 9002857885867424759956) (lf 136903761928345) (lf 1179683)) (node (lf 100065759912070) (lf 103916399665309) (lf 1876195) (lf 15704342563)) (node (lf 88521223381137) (lf 7181295691) (lf 64329148424243) (lf 126457662455886))) (node (node (lf 92919001391241) (lf 96218677297294) (lf 133055068520594) (lf 3178789)) (node (lf 1812111379) (lf 100617260679318) (lf 6241820701) (lf 85772107743256)) (node (lf 7969822190145161560200) (lf 1859779) (lf 127558852821158) (lf 15436464230)) (node (lf 434211) (lf 6241787981) (lf 68727597867123) (lf 16241279077))) (node (node (lf 11476770955) (lf 100617462112403) (lf 16443482325) (lf 3326259)) (node (lf 14161436819) (lf 136901614280857) (lf 53332287299617) (lf 10469269532)) (node (lf 102265051635850) (lf 5302181895) (lf 9150634525732254580904) (lf 12214829110)) (node (lf 1324114368157466630) (lf 1695823) (lf 1117027413064843444) (lf 1324114368157466630)))) (node (node (node (lf 1204363) (lf 1400875) (lf 1712209) (lf 1153058409375531192)) (node (lf 1171471) (lf 7852236853) (lf 8120901705) (lf 3260771)) (node (lf 3691192343) (lf 103366643761306) (lf 106993846205060452603936802) (lf 12482723875)) (node (lf 2147696654) (lf 13490512009) (lf 68726792478797) (lf 15436636262))) (node (node (lf 10134560903) (lf 8633913990596238000266) (lf 941365585509941392) (lf 3195139)) (node (lf 79724190736521) (lf 30239992635415) (lf 6241738779) (lf 12483428410)) (node (lf 3246879176145877778452) (lf 499769) (lf 1892455) (lf 16643981347)) (node (lf 88521156264080) (lf 99740291179273090748661770) (lf 63779392602162) (lf 13825441870))) (node (node (lf 900812294115631238) (lf 1466419) (lf 6241853525) (lf 3309861)) (node (lf 3422773267) (lf 3825655833) (lf 68725987057741) (lf 100065759117336)) (node (lf 3959660571) (lf 1745091) (lf 127008761233574) (lf 1425532)) (node (lf 1417379) (lf 3984911095072614334476) (lf 68727329415221) (lf 1015909))) (node (node (lf 13624270987) (lf 133602810945683) (lf 5973368903) (lf 3178821)) (node (lf 86321931657363) (lf 1116994424494424216) (lf 53332220182560) (lf 102265050841116)) (node (lf 3394471143134332141580) (lf 127007486189767) (lf 59380809351210) (lf 123157785346106)) (node (lf 100616656707719) (lf 43435743043599) (lf 66528305946681) (lf 100616656707719)))) (node (node (node (lf 1597587) (lf 102816082665643) (lf 5436465225) (lf 68727329235005)) (node (lf 96216999387275) (lf 12148170901) (lf 66526963769417) (lf 3277173)) (node (lf 3691175943) (lf 4094124085) (lf 8634112179769926238370) (lf 13825064995)) (node (lf 2214830105) (lf 15638143177) (lf 130307430383788) (lf 16241942642))) (node (node (lf 11208351879) (lf 15906218155) (lf 7718215763) (lf 3293443)) (node (lf 114908697043081) (lf 30239925518358) (lf 6174621722) (lf 15033565280)) (node (lf 101715094446217) (lf 4026990624) (lf 57181517660198) (lf 12215238710)) (node (lf 319523) (lf 1053955576194228418) (lf 134706483585203) (lf 128657893703776))) (node (node (lf 1812062219) (lf 32439284424723) (lf 7852433429) (lf 3309863)) (node (lf 10403094675) (lf 8120639541) (lf 123709890863261) (lf 123155503644696)) (node (lf 221195) (lf 1745101) (lf 66527500755017) (lf 113261912113206)) (node (lf 1876137) (lf 13758980237) (lf 112434676543674628493180980) (lf 136354877866086))) (node (node (lf 7453250302387237781643) (lf 133603213598867) (lf 5906251846) (lf 3162439)) (node (lf 99516339658901) (lf 32439015923739) (lf 123710025179345) (lf 123155772080156)) (node (lf 121508719730829) (lf 1035937878814244998) (lf 130307900334251) (lf 128655343566906)) (node (lf 127005338427527) (lf 43435675926542) (lf 66528238829624) (lf 127005338427527)))) (node (node (node (lf 4764803079) (lf 129205167038635) (lf 12396644407632502292552) (lf 68727262117948)) (node (lf 113811198713999) (lf 16443187381) (lf 136903762026649) (lf 3187075)) (node (lf 100615582834835) (lf 68723570860061) (lf 827491) (lf 1876003)) (node (lf 6509830169) (lf 1663051) (lf 860241) (lf 1597564))) (node (node (lf 13356032135) (lf 1062952877763674252) (lf 7718199315) (lf 3162383)) (node (lf 936836693155233932) (lf 100617327796375) (lf 6510321741) (lf 15704653930)) (node (lf 7969714099905612644488) (lf 811075) (lf 128108608643239) (lf 13825851470)) (node (lf 1368227) (lf 1679437) (lf 134156727763122) (lf 15435874405))) (node (node (lf 5033385995) (lf 92484965266054652776169490) (lf 14295916693) (lf 3326251)) (node (lf 12013723795) (lf 136901614297269) (lf 15034212558) (lf 128653061865496)) (node (lf 102814874558611) (lf 1630279) (lf 128108608430249) (lf 126456051843126)) (node (lf 1026919682631073954) (lf 15906611405) (lf 134706483601589) (lf 15704490090))) (node (node (lf 95117487743115) (lf 1482805) (lf 5503500310) (lf 3342667)) (node (lf 954862087519248530) (lf 32438948806682) (lf 9445746397716005191888) (lf 128653330300956)) (node (lf 8117414157133615939724) (lf 5973286983) (lf 129758144512170) (lf 13825065027)) (node (lf 8486322021408760414342) (lf 113813078204559) (lf 136905641238745) (lf 8486322021408760414342))))) (node (node (node (node (lf 1204359) (lf 15637881001) (lf 999913480378728590) (lf 1153058410180968632)) (node (lf 112711552966797) (lf 3825639445) (lf 6510288969) (lf 3178845)) (node (lf 3691192343) (lf 846779546229620890) (lf 9445746396616225063072) (lf 1425571)) (node (lf 2214780943) (lf 14027399367) (lf 1941613) (lf 1597541))) (node (node (lf 4764917767) (lf 129205167022219) (lf 123709085573265) (lf 17249009888)) (node (lf 927837190414786698) (lf 1499191) (lf 1008925627771322520) (lf 1335440)) (node (lf 100065692762246) (lf 103916399599773) (lf 1908965) (lf 15704809578)) (node (lf 123705863938201) (lf 5302214667) (lf 63228563054643) (lf 128656685744206))) (node (node (lf 110511187435657) (lf 11745443982) (lf 1744981) (lf 3195173)) (node (lf 1812127763) (lf 1515577) (lf 8389369933) (lf 10200834072)) (node (lf 1269787) (lf 11953940565911115726914) (lf 1044962122311188646) (lf 15704899690)) (node (lf 827445) (lf 7315529805) (lf 66528306159701) (lf 16242221170))) (node (node (lf 13624254603) (lf 133602945179827) (lf 14832803989) (lf 3211577)) (node (lf 7748434236364146507923) (lf 136901614182553) (lf 53332488683600) (lf 10940022812)) (node (lf 102264984453258) (lf 56630151012359) (lf 1117020815994978472) (lf 12482797626)) (node (lf 100617059377319) (lf 44535523139655) (lf 2039929) (lf 100617059377319)))) (node (node (node (lf 1335435) (lf 58827831861259) (lf 53331750412365) (lf 9445854496202495295672)) (node (lf 5301723147) (lf 7852171285) (lf 5973286937) (lf 3309923)) (node (lf 3691175955) (lf 846779546229620890) (lf 106994141352965631956762658) (lf 12483584058)) (node (lf 2147663886) (lf 14564335817) (lf 8389501005) (lf 15704342595))) (node (node (lf 11208302727) (lf 8633913991695749628042) (lf 1008921229187940496) (lf 3227907)) (node (lf 114908697059469) (lf 30790016974886) (lf 5570650139) (lf 1179715)) (node (lf 3246879176145877778440) (lf 4094107681) (lf 57731273482311) (lf 16644333688)) (node (lf 123156108116112) (lf 129206509478091) (lf 63228495937586) (lf 15033213024))) (node (node (lf 900812294652502150) (lf 32439284441139) (lf 7852466261) (lf 3326245)) (node (lf 5570256915) (lf 8120639543) (lf 68725987057693) (lf 102264782405656)) (node (lf 3959644179) (lf 1679561) (lf 1908841) (lf 102266795671606)) (node (lf 1482915) (lf 14027432139) (lf 68727597867093) (lf 1876092))) (node (node (lf 11476885643) (lf 102816619585683) (lf 5973368855) (lf 3227973)) (node (lf 99516071190675) (lf 1531963) (lf 123710025212121) (lf 10469531676)) (node (lf 103914386186389) (lf 127007486173319) (lf 59380809154602) (lf 12483076154)) (node (lf 127005875314855) (lf 43985767317574) (lf 66527500640313) (lf 127005875314855)))) (node (node (node (lf 873787397950750854) (lf 96218878664843) (lf 6510223439) (lf 68726792364093)) (node (lf 113809185431691) (lf 16443154611) (lf 103972048137830297449857048) (lf 3309941)) (node (lf 188423) (lf 4094124061) (lf 8929260084949279064226) (lf 13825761358)) (node (lf 270365) (lf 14564270217) (lf 7315726417) (lf 16643981379))) (node (node (lf 13355835527) (lf 12684992653) (lf 7718215763) (lf 3326211)) (node (lf 720655664502898824) (lf 101717107957927) (lf 5503533082) (lf 1179749)) (node (lf 119307280490633) (lf 581699) (lf 57181517430822) (lf 12483674170)) (node (lf 352291) (lf 927853687049044106) (lf 133605898215603) (lf 133055940280416))) (node (node (lf 2885804043) (lf 63225878470707) (lf 14564368595) (lf 3162411)) (node (lf 12013707411) (lf 8120639513) (lf 123160135106764) (lf 10201374744)) (node (lf 483355) (lf 1876173) (lf 8121032777) (lf 123157516910646)) (node (lf 1482925) (lf 14832771277) (lf 112434676557187076642734132) (lf 15436054630))) (node (node (lf 147336437276682) (lf 6863008549520194945170) (lf 48384015122454) (lf 3211591)) (node (lf 117108525703317) (lf 32989308665898) (lf 123710025179297) (lf 10469810204)) (node (lf 6936696433977169445004) (lf 1035941177349128326) (lf 130307900137643) (lf 133053390143546)) (node (lf 127005875298439) (lf 114912858300615) (lf 66527433523256) (lf 127005875298439)))) (node (node (node (lf 1543626759) (lf 129204227498123) (lf 123709085573325) (lf 68726725247036)) (node (lf 113811198697611) (lf 12685058197) (lf 136904298930377) (lf 3219847)) (node (lf 100615582834823) (lf 8389107765) (lf 860261) (lf 1335397)) (node (lf 794657) (lf 5302231115) (lf 7248609360) (lf 123159127523406))) (node (node (lf 7305658333200028598407) (lf 96218744414351) (lf 133604958691475) (lf 3244303)) (node (lf 936836693155233928) (lf 101167352135846) (lf 8389402717) (lf 16241524850)) (node (lf 7969822190145161576596) (lf 1630403) (lf 128108608413863) (lf 15033811040)) (node (lf 1400995) (lf 5436448843) (lf 1099011914909499570) (lf 15436914790))) (node (node (lf 5033517067) (lf 92487031301390908245950482) (lf 14832836821) (lf 3162419)) (node (lf 14161207443) (lf 101717107875993) (lf 1843297) (lf 133051108442136)) (node (lf 102814874558603) (lf 5302198343) (lf 136904835670185) (lf 128655075131446)) (node (lf 1368103) (lf 14832738445) (lf 136905641074869) (lf 136355683172466))) (node (node (lf 95118293049483) (lf 3825639475) (lf 1777753) (lf 3178833)) (node (lf 954862087519273109) (lf 103916399648939) (lf 8302034753247350751392) (lf 133051376877596)) (node (lf 8117414155484147122316) (lf 7047028807) (lf 1062978719843958954) (lf 13826023502)) (node (lf 12416524455) (lf 122609439694991) (lf 136905641238713) (lf 12416524455))))) (node (node (node (node (lf 1335431) (lf 15637749897) (lf 999913480378695822) (lf 1153058410180837560)) (node (lf 918828891648401546) (lf 7852204085) (lf 8120967257) (lf 3318163)) (node (lf 204823) (lf 103366643826858) (lf 1859683) (lf 12214255651)) (node (lf 1812127759) (lf 14564270279) (lf 8389501035) (lf 1876163))) (node (node (lf 4765048839) (lf 6862972516324592599178) (lf 123709085556881) (lf 3162371)) (node (lf 927837190414786694) (lf 31339772796967) (lf 6241804363) (lf 1425552)) (node (lf 1253401) (lf 103916332548268) (lf 1941733) (lf 16241279011)) (node (lf 123705863938193) (lf 58829174300683) (lf 63779392733266) (lf 133054732320846))) (node (node (lf 110512261177481) (lf 11745411214) (lf 5973385299) (lf 3227941)) (node (lf 3422740499) (lf 3825655861) (lf 8389369885) (lf 10939990040)) (node (lf 3959660571) (lf 1646787) (lf 1044962122311188646) (lf 16241770610)) (node (lf 160535408967714) (lf 5436448781) (lf 66528306159669) (lf 16643981413))) (node (node (lf 10403045515) (lf 102816485367955) (lf 16443416725) (lf 3277117)) (node (lf 10182981059645284720658) (lf 833265998702641304) (lf 53332488683552) (lf 11678220316)) (node (lf 1286173) (lf 6912794631) (lf 1925227) (lf 13087752250)) (node (lf 96218610196615) (lf 44535523139599) (lf 66528306077785) (lf 96218610196615)))) (node (node (node (lf 1597579) (lf 1342104577679573002) (lf 5436465229) (lf 68727329366109)) (node (lf 5301723143) (lf 12416622771) (lf 8120901657) (lf 3342691)) (node (lf 188435) (lf 102816283967642) (lf 106994141370980030466244642) (lf 1597475)) (node (lf 1745010702) (lf 15638077641) (lf 130307900154029) (lf 15705071722))) (node (node (lf 13355786375) (lf 12684992683) (lf 1728595) (lf 3260675)) (node (lf 88520417992841) (lf 30790016974870) (lf 6174687306) (lf 1597584)) (node (lf 101715094462613) (lf 499745) (lf 57731273252903) (lf 1015843)) (node (lf 123156108083344) (lf 129206375243915) (lf 134706483716307) (lf 15369764960))) (node (node (lf 1138699) (lf 63225610018867) (lf 5973385237) (lf 3162407)) (node (lf 5570453523) (lf 66524279136281) (lf 105181121531399715324264476) (lf 13087473688)) (node (lf 221203) (lf 1745097) (lf 8121032807) (lf 12214362166)) (node (lf 1417385) (lf 14832738507) (lf 68727597867061) (lf 128658296356966))) (node (node (lf 13624369291) (lf 133603213631667) (lf 5973270551) (lf 3293509)) (node (lf 117108257235091) (lf 33539064487963) (lf 123710025212113) (lf 13087506460)) (node (lf 121506572230797) (lf 1035941177416278210) (lf 58830449360938) (lf 15369453626)) (node (lf 100617059360903) (lf 43985767317518) (lf 66528238960728) (lf 100617059360903)))) (node (node (node (lf 1105927) (lf 129204361732267) (lf 6510223437) (lf 68727262249052)) (node (lf 96216999387271) (lf 12685090997) (lf 136904298930389) (lf 3342709)) (node (lf 450583) (lf 8389107771) (lf 8929278099347788546210) (lf 15033172003)) (node (lf 6509830173) (lf 15638012041) (lf 893033) (lf 16644595832))) (node (node (lf 11208417415) (lf 15906349229) (lf 942163) (lf 3350935)) (node (lf 7674566190327676371080) (lf 101717107957911) (lf 1810525) (lf 1876112)) (node (lf 119309428007049) (lf 614467) (lf 56631426072614) (lf 1425475)) (node (lf 417827) (lf 1053954476615417994) (lf 134156727894226) (lf 136354475212896))) (node (node (lf 5033287691) (lf 63225610002451) (lf 14832804051) (lf 3244331)) (node (lf 14161191059) (lf 11511308765289750364184) (lf 121510263619740) (lf 15369175064)) (node (lf 3959644179) (lf 1876181) (lf 136904835915977) (lf 12214640694)) (node (lf 1876141) (lf 15906513101) (lf 136905641320661) (lf 133056611369066))) (node (node (lf 147339658502154) (lf 8929043885775664726162) (lf 5906251798) (lf 3342663)) (node (lf 117110136316053) (lf 32989308665882) (lf 123710025113761) (lf 15369207836)) (node (lf 8117288054694580748428) (lf 1646665) (lf 129207851638955) (lf 136351925076026)) (node (lf 6715398561535624495238) (lf 114912858300559) (lf 141303956283609) (lf 6715398561535624495238)))) (node (node (node (lf 2617368583) (lf 102816082649227) (lf 114912858316945) (lf 2105567)) (node (lf 113811198697607) (lf 16443220149) (lf 123709622395033) (lf 10201727000)) (node (lf 83573018345606) (lf 8389107741) (lf 893029) (lf 15435874339)) (node (lf 2214830105) (lf 58829174317131) (lf 1990771) (lf 13825253454))) (node (node (lf 84122371432583) (lf 96218677297294) (lf 133055135768770) (lf 3227925)) (node (lf 936836693155217544) (lf 101167352135830) (lf 6510321693) (lf 16644178040)) (node (lf 7969822186296669536392) (lf 1663171) (lf 127008828350631) (lf 1425509)) (node (lf 1466531) (lf 6241755211) (lf 133605831098546) (lf 15704342629))) (node (node (lf 9597722763) (lf 92487031319405306755432466) (lf 16443449557) (lf 3277107)) (node (lf 12013756563) (lf 136901614297257) (lf 53332555800657) (lf 136349643374616)) (node (lf 85772310036618) (lf 6912811079) (lf 1117020816129425576) (lf 133053121708086)) (node (lf 56628540137479) (lf 15906480269) (lf 1117027414004498612) (lf 16241361010))) (node (node (lf 95118293082253) (lf 4094074931) (lf 6510288981) (lf 3244369)) (node (lf 1237015) (lf 103916399648923) (lf 9445746397716005191840) (lf 136349911810076)) (node (lf 8117414157133615890572) (lf 5973352521) (lf 129758144315562) (lf 15033172035)) (node (lf 11342766217) (lf 122609439662223) (lf 136905641107641) (lf 11342766217))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14ca3f1c41507d9 0x10123f2c1b30372 0x187c3f3c409070a 0x1fae20f86a68fd3) (w 0x1fb63d8854f0f6d 0x6743f7c1550311 0x36418447f18eee 0x26c20f84048fe7)) (q (w 0x1fde0a283088feb 0x15023fcc1550ed5 0x26435347fb8a22 0x13aa3ffc09f0ffb) (w 0x153c2f74801833a 0x20160aa87709007 0x201e16181fd057d 0x15e2404c2710029))) (q (q (w 0x1592405c33f0686 0x674273480d8402 0xc40358014901f 0x107c21183589023) (w 0x204e13882be8847 0x14fc16148158236 0x206613885bf102f 0xb0240dc2210491)) (q (w 0xc1a40ec11d03de 0x1704401481f84de 0x208e08b87ee9043 0xd6c2394825833a) (w 0x20a608d82be904f 0xb0a415c0ff057d 0x62a416c53703ba 0x20c60ce882f82aa)))) (q (q (q (w 0x76c034805f0475 0x674359405f801a 0x20d60f985489067 0x20de0df82730029) (w 0x20e630f8425080d 0x190c32ec69b0cb9 0xab241dc1c704ba 0x14f42b1483d859a)) (q (w 0xa6c2f145638712 0x173c18c8618907f 0x914035857e8633 0x1fde18887f69083) (w 0x210e0cd81050319 0x18fa422c28f04e9 0x19b231fc6390d32 0x7c42a1466d8d32))) (q (q (w 0x212616e8138908f 0x52179c2f30565 0x52425c7310f36 0x5238cc7190f02) (w 0x19c2386c7670e1a 0x213632683450c6e 0x582427c1f10481 0xd620b0c1630016)) (q (w 0x92c17b4163883a 0x214e06c812490a3 0x1c263a887090029 0xb0a42ac2150489) (w 0x121c3b0485783e2 0x8040ed48598eaa 0x1d5416687b690b7 0x199434e864490bb))))) (q (q (q (q (w 0x18c432f4665838e 0xd12318c64904be 0x1cc40ed485f8cd6 0x18dc32647318f9a) (w 0xa143388637838e 0x176442d4285868a 0x6ec303860b0a52 0x216e29485b88c9b)) (q (w 0x2186184806d060d 0x15fa431c2210481 0x14442bd48658442 0x21a626c862090cf) (w 0x16fa435c1f1048d 0xcf41b9486d8a22 0x21c60f8854890df 0x1c02439c1f10491))) (q (q (w 0x1d2a43ac317062a 0x152a43bc6e7063e 0x14d243cc33d0686 0x199416b487b8a9e) (w 0x1ce400a42d78f8e 0x1c5400a46658e0a 0x14243d947158efa 0x21fe0a486f290fb)) (q (w 0x220629185290b6d 0x274441c21f0489 0x85c2c7857c910b 0x6ec0fc457d875a) (w 0x1494294860483f3 0x46c13682be910f 0x1bc2bf85169113 0x121c3a4488b801e)))) (q (q (q (w 0x1bcc26387b8911b 0x8bc11b857e911f 0x149c1eb85929123 0xd3c1a9842c9127) (w 0x18c03480b4912b 0x73c0ea82e8912f 0x226e2c3861c9133 0xc2244ec54f0b39)) (q (w 0x91244fc28f052e 0x1a6c31348a18426 0x71c00086431147 0x229e0ee8536914b) (w 0x12a230c46101f5 0xb343ec4395872a 0x18a431380009153 0x18a61c2886e8c4f))) (q (q (w 0x16aa455c5c10c31 0x18a420248ad8b86 0x161c30c46298812 0xcca458c317115f) (w 0xb3436f48b38622 0xb3439948b58596 0x22e62c38616916f 0x186a45dc5870ad1)) (q (w 0xb343d448bd8b86 0x23062838578917f 0x14560e085230a29 0x230e036806f0b05) (w 0x160a462c31f0c35 0x17d2463c06900d6 0x82c12448c98a9e 0x233611082449197)))))) (q (q (q (q (q (w 0x912467c2cd0f2d 0x95417b48d1845e 0x19e634d867891a7 0xd6246ac5c30f55) (w 0x12741ac48d788ba 0x236e0e782ea91b3 0x180c305829b0bc1 0x237e24785f291bb)) (q (w 0x180c30382050ac1 0x238e0fb854291c3 0x7e20b1c42102c5 0x239e15f88e583fa) (w 0x1b1c00a48e98586 0x228c33546c78d9e 0x2292451c3450002 0x178a475c24d04a6))) (q (q (w 0x72400a48ed853e 0x180c29488dc8393 0x23c628385b891df 0x13fa479c26f0585) (w 0xc3a1eac50307aa 0x21340e348f584de 0x14041c684fe91ef 0x144e291851291f3)) (q (w 0x23ee0e9804706b1 0x16da47ec38706e1 0x81430348ff88c6 0x18c40e349018c06) (w 0x240e08381888c63 0x1452482c26f0b7d 0x98c15f49078a7e 0x242e2e185f29213)))) (q (q (q (w 0x228a486c4bd095d 0x1522487c39d074a 0x16da488c38f070a 0xc7c19949138a22) (w 0xd14336867e922b 0x10c4451466d8836 0x11e4239810f0cff 0x19fe21c867e922f)) (q (w 0x194c48cc1e10a6d 0x45400086330d0e 0x11ec08783a506c2 0xfc400f85510cfe) (w 0xe941b085370a62 0x12641ac491b873a 0x125c46c491d893e 0xe8c0a484b291b3))) (q (q (w 0x5410a81da923f 0xc1a490c1f303d2 0x622491c295053e 0xa40264925828e) (w 0x1012493c0bf0176 0x19ea494c06f00ce 0x41d586350cd2 0x24ae16a85f48cf7)) (q (w 0x23da325c64b038d 0x185c30e844d0516 0x24be13785b8925b 0xc74498c2870665) (w 0x1672499c31d0c32 0x213249ac5510832 0x1cdc27381c7089a 0x106420b873f0e06))))) (q (q (q (q (w 0x1872426c74b0c2e 0x1d2c274884d063a 0x7dc0e78592909b 0xad430585e2926f) (w 0x16dc2df8295126e 0xd3c1c484410a86 0x15ec30f837111fa 0x175c2b249378a22)) (q (w 0xad430385649273 0x24e42db85b908aa 0x24ee100861f06b2 0x178a49ec7390881) (w 0x24fe2db85bf052a 0x24ec1a78557127a 0x15042a5820103ee 0x144439c87410e0a))) (q (q (w 0x160c1d883af126e 0x144439c87410e0a 0x176c13a49378016 0x24dc2db85bf044a) (w 0x24ee00587050a22 0x2c4059821d00e5 0x119407b850503b6 0x126402181a9027a)) (q (w 0xa6c14785ba80e7 0x123c23c40f785d2 0x1d0c08283611283 0x250e39986c91276) (w 0xc2a4a2c1a90d4d 0x3dc03949478622 0x1c14353861f0086 0x6540c440738e82)))) (q (q (q (w 0x4ec07a86e70292 0x45c24c8073128a 0x179400584db024a 0x1ce39d89430e66) (w 0x238207bc54f0a61 0x42c36449438c3e 0xd844a4c4790936 0x1d042eb894308fa)) (q (w 0x1d224a5c7430e66 0x24ec39d894b00e6 0x100c20584ea80e7 0x1cf40cd894b812a) (w 0x126c36486a709b2 0x1d042eb894308fa 0x13644a5873c929b 0x22340ce86a71297))) (q (q (w 0x253626c873d129a 0x24ec39c807306e6 0x1b240cd84ea80e7 0x175c4a1847d0936) (w 0x6740c4494f8e82 0x45c26c873d12a3 0x254e03981450e66 0x25224aac4150b39)) (q (w 0x1d042eb894308fa 0x137426d49498e66 0xfb41e184b292af 0x10e44acc67f121e) (w 0x11e423d808f0916 0x1d2408b895b831e 0x1c0c39b83611292 0x1ccc02784450e7e))))))) (q (q (q (q (q (q (w 0x254c39d8073028a 0x23d2039c93b0e86 0x8742c9493b844a 0x8761a98741126e) (w 0x13aa4a4c41109d5 0x236426d4953882a 0xd4c3a085d71286 0x87439c8373129a)) (q (w 0x243c2a9853092bb 0x18cc343868d0a1e 0x194c287891892bf 0x431986870d1a) (w 0x5540c48115021e 0x167c39f87030e6e 0xd8439a804f0ace 0x257c1f949618e76))) (q (q (w 0x45408781850002 0x25840aa895b06c2 0x1cec1b0895d0e92 0x1cdc49d8735129a) (w 0x159c2cf873f0e06 0xdcc152804f088a 0x1cc10e87430e72 0x1b240cd890280e7)) (q (w 0x1d042eb89430936 0x252c216493b828a 0x22340ce84d906a6 0x1364201873d1276) (w 0x66c4a9493b80ce 0x236424d873d0d92 0x1d042eb894308fa 0x252e10e83530e72)))) (q (q (q (w 0x78431986870ca5 0x3dc3a4494d8002 0x1cec1b0894b12b7 0x1b42c185071276) (w 0x1d0c39c837300e6 0x66c3644073843a 0x24ee0be86e6843b 0x185c30c84c70622)) (q (w 0x119c231874b1297 0x1bc2b885b70b82 0x1ce2c2807300ca 0x100c4aec08b0319) (w 0x1cf40cd894f0816 0x42c39c835311b2 0x14444a1849b0d92 0x253e3a085d70b6e))) (q (q (w 0x1cec4afc36108f1 0x126c364810b129e 0x250c3a1837308fa 0x1d042eb85b70a22) (w 0x15cc187494f8e72 0x1cf24b0c8370b7e 0x25624b1c4d9104a 0x11ec046808f0916)) (q (w 0x45c0aa818f08f2 0x1cd44b1873b06c2 0x1cfc381873712c2 0x1ce400a80c1088a) (w 0x25663a187490e0a 0x1cf44b0c4bd0c2d 0x25962c2896389b2 0x19fa4b3c4cd09cd))))) (q (q (q (q (w 0x23c2458617098a 0x63c23c847b011a 0x259439d8361022e 0x37c2dd85c10e96) (w 0x1cdc3a18959028a 0x542c2873f0e06 0x1d24382873900e6 0x8cc113494f929e)) (q (w 0x25662df8583106e 0x3fc08d89410d91 0x1ce400a827101ca 0x36447449418e0a) (w 0x136439d83611282 0x1d243a589610e7a 0x16ec2e085d708ce 0x1d0c4a7873304e2))) (q (q (w 0x542c289590a22 0x2506382873900e6 0x17043a589630769 0x16142b885b7129f) (w 0x1cc1a989410e72 0x250625e874a80e7 0x1b240cd895989ce 0x11f446c849b0e7a)) (q (w 0x1ce43a085d71286 0xb14199494386a6 0x17044b0874a92c7 0x7ac16e82c092c3) (w 0x25a625e84e692cb 0x2566446819d12b1 0x13a24b5c4d90e7a 0x22440ed496d882a)))) (q (q (q (w 0x16ec0f583070bb6 0x241413788f30ae6 0x19c633883448ae7 0x16dc4b7c50701ed) (w 0x24ea410c82112e3 0x224411c86190636 0x119c23181db0e96 0x1d0438285c10bb6)) (q (w 0x1cd40b289710b0a 0x1b2408e89650ae6 0x1d043828821091e 0x2222b9c0050006) (w 0x2dc282823909a2 0x22c35381a9007e 0x243c1f683f30816 0x122c24784390d92))) (q (q (w 0x45c23c847b08fa 0x255c39e85730e66 0x1d244b5873b06c2 0x1cfc38187371286) (w 0xc30f844506a6 0x15ce3a18073002e 0x16dc1a98739129d 0xc2c285730ae2)) (q (w 0xec2a1457380e6 0x73c49c85410bb7 0xd4c28885b70b26 0x1d0403985731277) (w 0x15ce0ce896880e7 0x6324a1c0f70e85 0x1ccc0458117033a 0x188c24b88e0929f)))))) (q (q (q (q (q (w 0x5404a842c92af 0x255c39e894f04e2 0x1d0438285d70b76 0xdcc200840906a6) (w 0x1392216c0730e72 0x1d0a4a7c74b097a 0x25ae2c2840b113a 0x1d224b8c0950d4d)) (q (w 0x1ce41b9840112d6 0x160a216c42d00e6 0x1094353496b8466 0x67425e884c92e7) (w 0x1cf2426c5850e96 0x1d042eb884d12ae 0x25d6047818e92af 0x11e24bbc3170c39))) (q (q (w 0x89441b4979822e 0x1cec1b0897892f7 0x25fe3a1873312fb 0x14c24c0c3170c31) (w 0x8cc2c189838a0e 0xd4c3a085930a9e 0x255c3a4898586c2 0x10b63a1842d0e76)) (q (w 0x255e13a800b044d 0x5f437384c70c2d 0x164c06f82370472 0x1d0438283b1002a) (w 0x261e3a585850e72 0xed4032806f1295 0xd4c2c28739130e 0x118c23385c10b7e)))) (q (q (q (w 0x10b42b885b70e96 0x261e4018742885b 0xaba4c4c8b70be9 0x16724c5c10b059e) (w 0x17044c3498d8816 0x1cea4c7c5d70e92 0x6842734985930a 0x264e24d86c91323)) (q (w 0x264c4cac6250c41 0xb8430449938e7a 0x73c4c885610d92 0x264c4ca87410b26) (w 0x263c39e84bd06a6 0x1ff4204499380e6 0x188c3a4894306b6 0x250c1b0873a8ffb))) (q (q (w 0x188431187fd0e92 0x263c2db85071326 0x1ff63a18073085a 0x263e20280350801) (w 0x263c4c9c40b09c9 0x25f639984bd12fa 0x25fc4cbc973131d 0x10b43fe897d0e7a)) (q (w 0x26123fec74300e6 0x25f62eb8749132e 0xd844ad862311c1 0x16dc28389970e76) (w 0x1cc216874112fa 0x213439e847d0e86 0x17c2039c74b0ffa 0x260439a442d916e))))) (q (q (q (q (w 0x1d2c2a7842d04de 0x16fc2e085d70e92 0x161403985710b6e 0xc6c17b40738e86) (w 0x213618387348ffb 0xdc40fb83b11011 0x24e42c185410a86 0x164c28881cf0466)) (q (w 0x1d0449d83530e72 0x14442db85bf0e0a 0x24d4496407380e6 0x1cfc381873709ca) (w 0x202639d84150e86 0x24e6200898f06e5 0x202625e87391012 0x185a49dc7391271))) (q (q (w 0x25fe2dd897d8b82 0xeec404c5851011 0xd643a583d707a2 0x26063a0873900e6) (w 0x26163a5897d0b6d 0x1d04470847d101d 0x22342a78988901f 0x1d0c30f880f0e92)) (q (w 0x1d2c25e89850b62 0xdce1b98402901f 0x9bc39a84bd12ed 0x26043a58585101e) (w 0x1d2c2c284bd12fe 0x1b240838478901f 0x11f4250836112ff 0xa542f1862309f6)))) (q (q (q (w 0x188c31049818e82 0x26261b08530930b 0x55417b49978a9e 0x26144cb87489333) (w 0x1d0c4c085b70a0e 0x203c39e893b0e76 0xd641e883db07ae 0x24ee03987410e72)) (q (w 0x10b62a785c10859 0xafc4c0c03703f1 0x744216899b857a 0x26143a4883f0bc6) (w 0x1cc3a1893b0b76 0x10b6407873d0e82 0x185c0c484a908f5 0x25e423e85050322))) (q (q (w 0x55417d493b822e 0x9bc4cfc735133b 0x1704105893b0e66 0x268612585b70b06) (w 0x25fe23e84a112fd 0x16c44ad874111c2 0x256e3a189a10a0e 0x76c16f88a70579)) (q (w 0x7444c049a18bb2 0x20fc2f182bd057e 0x141c49d87331342 0x256c2dd85bf0b82) (w 0x187c26c873b06c2 0x1c14407873d085a 0xf5c1ed83d10b0a 0xd643a1874b0b1e)))))))) (q (q (q (q (q (q (q (w 0x10b63a0873900e6 0xec0f6897b12ad 0x178c2ac85410a86 0x16fc2c1829503b6) (w 0x163c21685110b6e 0x1c14039835907a2 0xbd2039c7390e82 0x674274442d862e)) (q (w 0xc4418b884c901f 0xf5c404874a909b 0x213430e48098776 0x12f411985830b6a) (w 0x1d04404874b0b26 0x202639e80730b0a 0x1cc217890d0e95 0x202639e88090736))) (q (q (w 0x23824abc1170311 0x188c1ac88d908b2 0x26064c2880892b7 0x268639982cf0be9) (w 0xb544d1c1a90d91 0x11ca4d2c5f50d4e 0x251436449a786c2 0x11f424784fd1353)) (q (w 0xf5c49c873b134e 0x10bc39c83d107b6 0x26043a4880900e6 0x9bc4d049ab8e86) (w 0x5f43648165091e 0x16e426386e7034a 0xec41cd8571095e 0x116c21e854f1272)))) (q (q (q (w 0x1d0c4c0874908b2 0x8dc3a584fd085e 0x115422b85930472 0x2024039873906b2) (w 0x12ba2b8c7411356 0x160c26389a18736 0x3dc0d285070dce 0xd84239848f0d92)) (q (w 0x164c11985710e76 0x115422b84fd0e96 0x26ac3a0873906b2 0x1d0c40489810e92) (w 0x153c4c68073085e 0x1d0c4c087490b0a 0x65c0bb86e68ae3 0x170447048098322))) (q (q (w 0x139c30b847d111a 0x12f407080d71012 0x161439c87410882 0xd4c2b8861f00e6) (w 0x20263a583df07b6 0x174c33786870d29 0x17d420b8287068a 0x153c49a859d0bde)) (q (w 0x23843a4888d0ae6 0xd64222845508b2 0x1d0439f87371012 0x1cc2c2859f0e72) (w 0x15ce2b8861f0e86 0x23842dc896f0e91 0x252c23985c108fa 0x1d2c07080e301ae))))) (q (q (q (q (w 0xd4c1ed83df0882 0x10bc2c287390e82 0x1cec1b0861f00e6 0x15c42b9873d09b2) (w 0x251428248098e86 0x1b242ce861f0816 0x1d242a78473091e 0xd644ad845508ae)) (q (w 0x161439c87411012 0x1cec1b08073085e 0x15c42b9873d09b2 0x61c25a45718e86) (w 0x454087890f07e6 0x37415f457388f6 0x152c01c82c29013 0x150c0fe860a9297))) (q (q (w 0x163c0ed496f8ab2 0x260622c85d906b2 0x163c00582270b05 0x26361ac844107a2) (w 0x16e24d5c1ed0a85 0x25824d6c5d904ca 0x38c49e49618b0a 0x15c428889610b72)) (q (w 0x26842c1493d80e6 0x24f41a985930466 0x1cc2178741097a 0x24f63a585710a22) (w 0x24f44b0c9850e79 0x15042ac8980935f 0x1407183710b72 0xc49b49818a22)))) (q (q (q (w 0x164c1198583076a 0x13644c0844106a6 0x15c4288893d0e7a 0x1c143a0873900e6) (w 0xec41b84937935e 0x15042a1803b002a 0x73c11985650b06 0x150c01d8370927b)) (q (w 0x26be2a689818a82 0x16724d8c36d0a95 0x20342a549b38a9a 0xa7c184480d8a82) (w 0x38c2dc85e3136b 0x1c14220898d01c2 0x1d0428880730e72 0x164a4c6c9370ae2))) (q (q (w 0x26341a9843d127a 0x144403987390e0a 0x1ce49b85710e82 0x24522b8c48f1351) (w 0xb841604937858a 0x263625e880e927b 0x1ce41d687eb1271 0x243c088847a8fd7)) (q (w 0x143c29b81df0cfe 0xd1433786870d1a 0x1f8c242847f074a 0x44620a836109ca) (w 0x1c0c39b87eb0e76 0xd641dd85670e7e 0x1ccc3a187410e72 0xeb449c49a9897a)))))) (q (q (q (q (q (w 0x186a4dbc35902c6 0x238426985c110ee 0x25824dcc47d09f6 0x25863a5859f1352) (w 0x24644d4c01f0a6d 0x1a1c34686530a1e 0x121423f83450cde 0x1c0c39b84e507e2)) (q (w 0x246620a83610e7e 0x15824ddc41509c9 0x246439d49bd8402 0xeec2b3859f0fd6) (w 0xd6425e82a50e86 0x1fae4b087410e72 0x245c48781530965 0x11e421c8431022a))) (q (q (w 0x102c20989b908e6 0x1d0439f87030e6e 0x1d0c1b086230776 0x1cd4105899c922f) (w 0x16fc48285810496 0xfb41cd891b0a0e 0x1cfc3818737122e 0x1cc3a18361054a)) (q (w 0x245e2e0861a8b03 0x140448cc1a70d4d 0x109c35349b98816 0x11cc23e84fb137f) (w 0x1b9c4dc83ed094e 0x188c2c084b7098e 0x16ea2c0c74306c2 0x5da4dcc5d904ca)))) (q (q (q (w 0x16041ac49c181f2 0x1cf44db873b12c2 0x1d2c3a087390fd6 0x16544be88e08b03) (w 0x1fae4bc853108fa 0x138c0a9867f08ed 0x100c045818d031e 0x10643f5835b06ce)) (q (w 0x1cdc08b898d0816 0x1d0c3a0873f0e06 0xb842524961897a 0x185c2e088e10c0a) (w 0x6324bec54d0b2a 0xb0c07f811b043a 0x26404a801504e2 0xd6c0ee84030116))) (q (q (w 0x1a9c4be85310a66 0x1d0c382898d0816 0x1cf44b08733097a 0x1d0439c83590776) (w 0x13641d685790a0e 0x1cc3a0873906b2 0x444399421d8c3e 0x44639f87030e6e)) (q (w 0x243c2bc83831305 0xfc41f6808f0736 0x12dc2ca893a92c3 0x1a3428787eb0a62) (w 0x104c1a2866f0d0e 0x10e421889610816 0x11f447085c108f6 0xd842b3811712f2))))) (q (q (q (q (w 0x24ee0aa84b28fd7 0x15e4482839b0e6a 0x165448d83ec92c3 0x185c4b085070a62) (w 0xd8439f87030e6e 0x246428249618e66 0x246a4c1c40b12fb 0x260c1f6839b1182)) (q (w 0x258425b84c70dce 0x1fac4bf88e10b82 0x87439d836109b6 0x167c39f87030e6e) (w 0x1d0439c83590776 0x160430f874300e6 0x19bc1a2421d8e96 0xeb44c989388b03))) (q (q (w 0x223425e89bb0e76 0x262439d47eb8e72 0xd643f5873d136e 0x1d0c3a4854f0e72) (w 0x1d0410e893f0a0e 0xb540cf83328fd7 0x1fae3f5874a833f 0x14c2460c8b70665)) (q (w 0x19bc343868d0a1e 0x20842458481068a 0x1cf426c873b06c2 0x1cfc381873712b2) (w 0x153c1dd85670b3e 0x8743f587430e92 0x8763a0873906b2 0x24e4205898d0e95)))) (q (q (q (w 0x442337c73d0e72 0x1cec1b087e3073a 0x10b439a826f0cde 0x159c2cf857f0416) (w 0x1cf425e824b00e6 0x24b2088c74b0e86 0x11ac20b85310b2a 0x67427384e9090a)) (q (w 0x12f4088839b095e 0x1c0c39b873d0e96 0x2382088c7430e7e 0x1d04088862311b2) (w 0x16dc28383530e72 0x44610e85d70b76 0x1d04470847d1321 0x1d04470849b0d92))) (q (q (w 0x87425e861f0bae 0x15344c4466f8222 0x236426c86030e76 0x1ce43a0866f0e7a) (w 0x175c2db850706a6 0x1d0c088861f043a 0x45c15741118e96 0x1fae1b089428cdf)) (q (w 0x17d2410c0f508d1 0x1ccc45b82af08de 0x256618b89989237 0x153c48d826f0e6a) (w 0x246e12587431286 0x1d242dd85b70a0e 0xed24b0c74b0222 0x15ec2bc897f80e2))))))) (q (q (q (q (q (q (w 0x16342628616931b 0x1a6c33583451323 0x261c287848b0d12 0x1cfc38187371236) (w 0xaf21a2c5670b3e 0x14cc16288b703ba 0xd142df85070be2 0x4443a484450a9e)) (q (w 0x8743a585c10e86 0x250c3a4411192c2 0xd1625e84e8843b 0x238a335c36107d9) (w 0x89c13881cf0aca 0x25fc1b68837002a 0x16dc1a985d7101a 0x89a471c0710b7e))) (q (q (w 0x238a48dc2fd045e 0x238e39c87410e0a 0x15640ed821b133d 0xd641d6893f1302) (w 0x82c39c874111c6 0x15e42db82950496 0x44443385110b7e 0x1f8a088c70500e6)) (q (w 0xdc15e47e386b6 0x24640bc48e3857e 0x12d426381450dce 0xe6c48d874b095e) (w 0x16d42bd857900e2 0x116c21780730e0a 0x1d0439c835908ae 0x188c10e491b8222)))) (q (q (q (w 0x25863a183610c42 0x23024bfc97309f5 0x644408884d0586 0x24e427e84070aee) (w 0xd6c29981dd12e6 0x256c3a4854f1286 0x1d0c38289610e76 0x1ce41ac845708aa)) (q (w 0x14c2382c5070e82 0xd842b984730706 0x1d2c38284d90e76 0x116448d85b90a0e) (w 0x1cdc1ac8445087a 0x1ce43a0873f0e06 0x15ce3a18111085e 0x241a28ac3430a29))) (q (q (w 0x7042894705867a 0x9e60df82788a27 0x11020fbc1bb03ed 0x14a42f044418682) (w 0x145e0e085168bc3 0xdba1bac33d06e9 0xcf41b8436f867a 0x9de0df827686e3)) (q (w 0x8aa113c1bd044d 0x6f4114422b837a 0xed619f83b48453 0x110a21fc341087d) (w 0x6ec0fd44438682 0x158e292856283f7 0x9d22efc5290bbd 0x14a441f4275837e))))) (q (q (q (q (w 0x178e29485e29023 0xeda116c1bd0459 0xcfc1d943b7867e 0xee619f83b88767) (w 0x15822afc5250abd 0x14942b245618a4a 0x164e29385928acb 0x21122c8c5270b21)) (q (w 0xcf447e483f837e 0x230623188ec908b 0x174a108c1b50421 0xcdc1d545d38a42) (w 0x175629085d48757 0x97a2e8c5210ba1 0x6dc12e425f836e 0x96e0db825a84bb))) (q (q (w 0x83a0f0c1b303c1 0x6cc0f1420f836a 0xda619a836883c7 0x142a286c1b90a19) (w 0x6e4287450b8372 0x23b608e89648a1f 0xb5a41dc1b71075 0x6f449042d78e56)) (q (w 0x19ee19b867a91fb 0x243a445c1c11115 0xce433f4907866e 0x18ce31980008cff) (w 0x231ac6350001 0x18b4000462b8c56 0x631780008c5b 0x71a317c643038d)))) (q (q (q (w 0x191c0e346438c8a 0x71e32481c68c8b 0x19ca323c69b0d11 0x1a6c31d46498d36) (w 0x193e34d864e8c77 0x18aa32ac69b0ca9 0x1a74321462b8d3a 0x18b634c862c8c87)) (q (w 0x1a2a322c6990c89 0x1a4400046738d22 0x71e34881c68003 0x1602319c6870c65) (w 0x19a432d45818d0e 0x198e33486628cb7 0x5231ac6690c69 0x73400a41bb8376))) (q (q (w 0x7060e08014839b 0x520d8c1b10029 0x6fc00a41bd837a 0x72e0e58014837f) (w 0x52334c71d0029 0x1ca400a46878e42 0x1a2e37280148d13 0x52348c72d0029)) (q (w 0x1a9400a46998e4a 0x1e00381da802b 0x76a006c00d03b5 0x1c440ed40118022) (w 0x143619d850c83b7 0x143a285c33b0a15 0x146c286450f8676 0x142e28d850a8a1b)))))) (q (q (q (q (q (w 0x144a287c51b0a1d 0x148c28b469b8686 0x158e10085628a2f 0x70234ec5291181) (w 0x1c3c0d841c18686 0x19a63c286688363 0x1a1a0edc78703b5 0x1e4c34446878f16)) (q (w 0x1a2e377868a8d13 0x1a62348c7970d21 0x1abc00a46998f1e 0x1a96036888a802b) (w 0x11f42a686030439 0x16e428384730a62 0x8763a18111085e 0x1b9624584810b01))) (q (q (w 0x143c346871188e6 0x188431187491286 0x159c2cf87370e7e 0x4442b983bb085e) (w 0x1ce44db873b06c2 0x15cc1a987430e82 0x1c8649b86068e3b 0xfca392c35b0801)) (q (w 0x1ca625a847b030e 0x8742d785790736 0x38c30f842f00e6 0x4442b983530882) (w 0x1c7426c873b06c2 0x2614406421d8e86 0x10f41da81bd06da 0x11022b9c07106b2)))) (q (q (q (w 0xec0dd471d81c6 0x89c184854301c2 0x7440ea829f0aca 0x203438e85b90bc6) (w 0x15cc1a986210c46 0x1c408887410e72 0x1cc288857910ce 0x17f44084573843a)) (q (w 0x152c10081f7057e 0x37407183710b72 0xed41a98441000a 0x1c42b984d91302) (w 0x87428888670af2 0x87639c80730222 0x1d2a2b9c3a30cd5 0x153c335c59d0b0e))) (q (q (w 0x256c3a4821d0e8a 0x1cb63a187390e82 0x1ff23c3c5730e75 0x144c2db47fd8296) (w 0x17c2445c21d0e72 0x243e30c88c18656 0x1d242e0854f0b0e 0x188431185b70e96)) (q (w 0x1d1439c87430a26 0x102c396491b843a 0x13f42b889a48e5b 0x188c3a4854f0e5a) (w 0x246c22b84550c42 0x1ce43a083590e86 0x3400381be8e5b 0x24860aa89029237))))) (q (q (q (q (w 0x24de0c881a50d92 0xcca4a1c9190dcd 0x1c742dc495b862a 0x87439c85130e3b) (w 0x222e445872d06a6 0x258637382d51229 0x1e1e205841d0f0d 0x1b9c26989370a02)) (q (w 0x1d0449f47fd8ffa 0xdfc47b493786a6 0x264e18d861a92cb 0x1cb439c8513126d) (w 0x11f44c34937843a 0x1d1425b88b89333 0x874445874b0b82 0x267c3c384fa933f))) (q (q (w 0x87439687450e86 0xb241af88f68f0f 0x11dc15784790862 0x1cd413787330216) (w 0x11f425086c90ffa 0x1cfc2df824b0f0e 0x1ce428987030e6e 0x1d1439683bb0e86)) (q (w 0x1ff649b874b043a 0x23a600280dd11d1 0x8a249bc22f0651 0x267e1878309045e) (w 0x12c24dbc00b01c2 0x15b24ddc61b0fee 0x26643a449c385e2 0x266644585c10f0e)))) (q (q (q (w 0x11dc08588e90e65 0x266425084410d92 0x10bc2d9878708fa 0x222c39683530ffa) (w 0x1ff631986608f0f 0x153c48785c10e39 0x1d2c3a4893f0b0e 0x144c3a087870c46)) (q (w 0x8743a287430e72 0x11da396c72d06a6 0x1b943254787820e 0x243c4d285cf1117) (w 0x23a638187370e7e 0x23fa4ccc14912ad 0x11642df48ff88ae 0x258436449a58b72))) (q (q (w 0x1a9c0c881a9034e 0x102c282874b0e92 0x16dc2b9845f0bae 0xe8c47f8729085e) (w 0x247c373496186c2 0x1cec25b84d3138b 0x24f436449c789b2 0x3fc08381dd0e92)) (q (w 0x11e429a85ef0e66 0x19fc1bf838112f2 0xfcc2e0808d011e 0x1ca421785b70ae6) (w 0x1d044b083590776 0x1ce428987030e7e 0x1cec1b083a30c3e 0x1d14396874309b2))))))))) (q (q (q (q (q (q (q (q (w 0x55c107472d843a 0x258645d8744927b 0x217c32c893d0c4d 0xd8c1ae83c90b02) (w 0x15bc25784b500aa 0x1cfc1f783ed0ad2 0x24f61d187030e6e 0x243a4e4c9610e95)) (q (w 0x16dc4c085c10a9a 0x1d2439c89c90a0e 0xe8c3a2874b0b0e 0x1cb4310873b0c46) (w 0x25824e5c21d0e8a 0xd6c39449cd8a0e 0xe8c4e6880d139f 0x1d2c3118741085e))) (q (q (w 0x8743a2872d0e76 0x18724e5c6211396 0x12dc26889d190ee 0x43c31a49d38e96) (w 0x19c44eac18d022a 0x1014474808b0aaa 0x1cfc1cd83a10752 0x1d2422287030e6e)) (q (w 0x1d2c2c389730c46 0x18dc34749d78322 0x1c0c39f850d1266 0x275c4e449338b3e) (w 0x25cc27e81911266 0x1d2c2c389d30a56 0x45433f49338e8a 0x1741d0847308f2)))) (q (q (q (w 0x17d42b5835b0aaa 0x141c4e4839b0802 0x117c36485b705aa 0x24cc23e84f90932) (w 0x188c3a487030e7e 0x24ce3a2874b0b0e 0x213430c85e90665 0x15ac1d0820b11d2)) (q (w 0x161c28385b5139a 0x11ca474c1910e8a 0x23a4406835b0ae2 0x115c22a897309fa) (w 0x1cb44e58933085e 0x1d2439c874106b2 0x188410e874b0c46 0x23a6263861c8ae3))) (q (q (w 0x141c1f6835b1019 0x228a499c74112c2 0x27124e4c36306ba 0x180a4e2c4b709a2) (w 0x161c49985d71366 0x131c48f49b38e8a 0x260c4e6c6e71397 0xd6439689c51366)) (q (w 0xe8c30f87390e82 0x1d142b884d90e76 0x12ca4d9c74b043a 0x55417b874b0c2a) (w 0x1ccc2b4826f0e6a 0x1d24283824b1316 0x117c2db85bb0d92 0x26cc22a849911b2))))) (q (q (q (q (w 0x15c426c873b0746 0x1d143a0873906b2 0x134c4e84571843a 0x24644e649b3896e) (w 0x161c4df89b309fa 0x271610e87450ae2 0x2464373887711d1 0x10742c389b309fa)) (q (w 0x1d142b889c50e76 0x260c37348e9843a 0x26be28389ae9367 0x1a9c21381a70a09) (w 0x15c44e389cb0dce 0x23a426c873b0c3e 0x1402474c21d0e8a 0x27162698427034e))) (q (q (w 0x82c1858929106d 0x17042b587350b76 0x185c2838311062e 0x10bc253893f0c3a) (w 0x10044c7835b08e6 0x1ce41cd83a30e76 0x10bc413498f8e82 0x22ec283893f101a)) (q (w 0x13e42c38741131e 0xd4c39686210c46 0x1d14474847d0ae2 0x10bc4e74827843a) (w 0x2584283893f101a 0x263e3a283a30e82 0x23404784130cfd 0x1a340a78632938f)))) (q (q (q (w 0x1434046808f1206 0x1c0c39b8961031a 0x273608387450746 0x27324e7c0810175) (w 0x263c25086c90332 0x167c41384d90e76 0x15c41a9872d0a56 0x199210ec8e9043a)) (q (w 0x15c60068011000e 0x1522396c42f0b75 0xd7433f482783ba 0x11dc23c808f011a) (w 0x52448148e9831a 0x23c612588f0931f 0x1d1210ec21d0e95 0x14ec15e49cd9136))) (q (q (w 0x12c24e9c60513a3 0xe8c25749d7886e 0x276e0a484b093b3 0x1b9c25b89dd886e) (w 0x1ce43a0835909a2 0x186a4efc21d0e8e 0x92c2d545a38b46 0x1cd44ddc9bb13c3)) (q (w 0x170c21b84b102aa 0x16724f1c21d0e8e 0x153c4c689e58b0a 0x279e39c87430a2a) (w 0x2034346835b0e21 0x14ac2d385070a16 0x136420589e70e23 0x1b9c48c84ff0a0a)))))) (q (q (q (q (q (w 0x170c4f184c7098a 0x1cdc39f87410e96 0x10dc2b3874913be 0x1b224f1c21d0e8e) (w 0x64421581a9131e 0x27a648c86e712e6 0xfac483848b08e5 0x6240c5810f022a)) (q (w 0x1b9c0a489eb896a 0x264438849ed9232 0x1cdc39f874113ce 0x1d2c2e184370ace) (w 0x102c3a4821d0e8e 0x279e2c285788e23 0x277c27e89730e21 0x2772388c9e30c3e))) (q (q (w 0x246437389e3898e 0x8743a3874b0e22 0x8cc42686188e23 0x141c4c685850b26) (w 0x1ce42d585a70496 0x8cc2c9484d8e96 0x23124f8c58313df 0x23164a185c3098e)) (q (w 0x14241ad880d0e85 0x10dc1d1893d0e52 0x141426c840b0e76 0x1d041ac844509fe) (w 0x145c3a2874713be 0x250e3888739043a 0x250c4ef89e909f5 0x24640a486e693d3)))) (q (q (q (w 0x1cec21b89ec93e7 0x250c0c889e909b2 0xd6422287030e7e 0x1d1c3a487390e82) (w 0x26043a14943843a 0x1cec1d1893293d3 0x243c2a789730e86 0x187c4ef84fd0816)) (q (w 0x1d2410e87470b86 0x1d144a1874b0b0e 0x1d243a588c50e22 0x6ea388c21d0e8e) (w 0x92c41548c58066 0x24ce16a890a9057 0x250e364847d0f0d 0x1d041ac84370932))) (q (q (w 0x1c4410e87470e72 0x25ce1ae89068e23 0x17042d349ed86c6 0x169c4d785ee93eb) (w 0x27de08e813a935f 0x23da4c9c4c71325 0xd7423d49f98b1a 0x12c419986710302)) (q (w 0x163430786110c6e 0x180c162854d0b3a 0x21342e085cb0c0e 0x1cec38187370e7e) (w 0x102c2228611886e 0x8743a384d90a0a 0x188c24b89df09fe 0x1ce43a083590e22))))) (q (q (q (q (w 0x161c2ce49fb8e96 0x15042a6866a93fb 0x1ca4284835b0e86 0x1d1428b83a3127a) (w 0x102c39d843713f6 0x1d1c27f850509b2 0x188c4ef8445043a 0x1d041ac8711092e)) (q (w 0x1c84373466b8e72 0x184442689830b82 0x10dc3a581910c46 0x1c4424b89df088a) (w 0x19ac39c874106b2 0x12d2308c21d0e8e 0x1d141d1843713e6 0x8743a3866b0c22))) (q (q (w 0x19dc1b446118e76 0x188c4bf466b8c6a 0x125c4ef861109b2 0x1ce43a083590e22) (w 0x134c4ed86e68c23 0x1d1c21b8611096e 0x131c2584677843a 0x26fc28247118292)) (q (w 0x12c233bc6110cee 0x1b9c0a489eb0986 0x1c0c39f84371232 0x8743a387490e76) (w 0xc22261c6770322 0x3e233bc1450496 0x1c860bf817b01a6 0x261a49ec9330d91)))) (q (q (q (w 0x10dc4bfc739135e 0x8743a385c308fa 0x130e261874b0e92 0x228a2b8c7410ae1) (w 0x10544074987811e 0x26be21784ae901f 0x144421789a10af1 0x22344a749a18222)) (q (w 0xa54184488d882a 0x276e28385a8929f 0x14444d0834d1319 0x144449f49a18e72) (w 0x11e400e83f293bf 0x14442bc49eb86c6 0x17d414385d293e7 0x7b416049fb8bde))) (q (q (w 0xf0c1df83ec93ff 0x15c00e86349403 0x276a501c3f107da 0x1a3428549db8496) (w 0xf241df8568940b 0x277c1a78110940f 0x170c45c41118e82 0x8cc1a685929413)) (q (w 0x14444f9858300e6 0x152c1c485429417 0x283e0e781f6941b 0x2632508c29f0bc5) (w 0x284e28889f3079e 0xc3c185829104ed 0x285e0ae830a942b 0x10a43534a19844a))))))) (q (q (q (q (q (q (w 0x11f44df84fc9437 0xf8c308891912fe 0x1d242e1888d0e7a 0xd34426497f886e) (w 0x1d2c2e183e312fe 0x11ea426c749086e 0x9644838361022a 0x169c2d584b50a16)) (q (w 0x131426085810d1a 0x130c1bb81550962 0x1cdc39f884d0c3e 0x1b9c2b383e30e06) (w 0x10dc3a585c31326 0x25fe3a4888d0e7a 0x16ac25882ef0c35 0x170c21b897f096e))) (q (q (w 0x25fe3a4874b0e8e 0x1d243a385c31161 0x1cd43a5897f0e8a 0x25fe2cb85f09163) (w 0x27e23f5c7eb0e85 0x186c4c9c5cf0b9a 0x10bc49f49bf8c3a 0x4441cd89ae943b)) (q (w 0xe7437249af9416 0x24fc2178473095e 0xd84283850f0d1a 0x159c4d787430fd6) (w 0x1d2439b873f0e82 0x22c410e834f0b3e 0x12ca50fc88d0e7a 0x27341d185871386)))) (q (q (q (w 0x1cd43a58a1f0e8a 0xed400584409387 0x143c3f58a0b0222 0x167c3a483e30ace) (w 0x1604346834f069a 0x131439b873f0982 0x8741bb874b1386 0x446446873d1162)) (q (w 0x1d142c383190c95 0x1cd43a487030222 0x1cdc39f84c10b02 0xddc3a589c3098a) (w 0x223439e88b1043a 0xc662838a1c8223 0x53c458c115120d 0x270e258847b095e))) (q (q (w 0x27a24dbc0e3136d 0x161c487854d0a9e 0x170c39c87450a2e 0x213437349cd8e8e) (w 0x10dc4dd84b7098e 0x170c08883e3139a 0x21363a4874b0e8e 0x24f623e849f1279)) (q (w 0x13f2499c48f1265 0x10dc4dd84b71436 0x24f449986c9128a 0x1d243a385c3109a) (w 0x4443a5888d0e7a 0x1b9c43b819e909b 0x24ce35389a3033f 0x18bc4b086470a19))))) (q (q (q (q (w 0x1d0c4d787450746 0x17d42f9854f0b9e 0x11f424f86c905aa 0x1d2c3a487030e7e) (w 0x223439e821d0b3e 0x268e3fd8742928b 0x23da4e6ca1b0439 0x17cc26284c10b9e)) (q (w 0x127c36482d5128a 0x1cdc39f84fd08fa 0xddc3a587490e06 0x27a6446873d043a) (w 0xe8c4ec83191175 0x282e10d85928633 0xed42838583131a 0x1d144d78a190fd6))) (q (q (w 0xc4443b83198632 0x1d0439c84b7137e 0xf8c38187370e7e 0xd34088874b0e92) (w 0x213410e8377069e 0x24ca3f5c88d0e7a 0x1fac4f489199232 0x1cf43a4884d139a)) (q (w 0x286c28247eb911a 0x23a2426c74b127a 0x1b2426281070332 0x141423e849f128a) (w 0x1cfc4268747139a 0x130c3a587490e06 0x1cf43f583e30c3e 0x10dc4dd484d911a)))) (q (q (q (w 0xc643a349338b86 0x135c4df83111266 0x1d0439c884d096e 0x1d2438187370e7e) (w 0xd3c1a681110e96 0x1fac30f84c306ee 0x24641f1888d0e7a 0x446446873d0e92)) (q (w 0xc662c18a0b0af1 0x130e207858d0b39 0xaf23f5c91909f9 0x34407d484d84de) (w 0x1a5a446c1410286 0xf6c4f749198c6e 0x84249ec5790b06 0x7da322c6450cae))) (q (q (w 0x195e2a185410076 0xb0c160828f04f1 0xb1423e8606928b 0x26ee2ab8540935f) (w 0x27a62a083871301 0x27be251849b06b1 0x23724c3c08d130d 0x155c46e4a0b88c6)) (q (w 0x11f420a88009437 0x287e18b8332943b 0x83c2e582510b51 0x1c0c39f865b0c6e) (w 0x13242e486168cb7 0x24d42b5865b0ce2 0x25842c383a7073e 0x1d1428487370e7e)))))) (q (q (q (q (q (w 0x196e32881e2873f 0xc1c18580df04ed 0xd3c1c788dc9443 0xc7c2cc861c9447) (w 0x18bc32a820e944b 0x1d2c25e880e944f 0x9b4161480f8e7a 0x28ae16d86069453)) (q (w 0x28b619182610611 0x502517c2df0c15 0xd4c3084a318086 0x31c5014a33869e) (w 0x1a3c2c0835d08f6 0xe944a64a358d1a 0xfb406380230556 0x142c1b0847b0a6a))) (q (q (w 0x183c2d385ab146a 0x131c37389830b3a 0x1cdc39f84b70982 0xaae26184370e06) (w 0x16744c18a250dcd 0x444311858507b6 0x104c1f289c2929b 0x10dc25787030e7e)) (q (w 0x11ec00e83f09307 0x18bc4fc862706ba 0x172c06589830b3a 0x141c2d385ad0b92) (w 0x1c0c39b873f0af2 0x12bc1cd84b100b6 0x286c308894d086e 0x1d0446e854d0556)))) (q (q (q (w 0x444311874b1466 0x172e3a38567101e 0x16742e48413120d 0x31401189e70c2e) (w 0x14541b0847b0a6a 0x12bc1cd85cb0e86 0x23742a682ab0962 0x159c381873f0e82)) (q (w 0x203c51981110c46 0x8e3a384370e96 0xaae2b081d10bc1 0x27f22e5c39b0969) (w 0x25362a68745082a 0xe7c3a187e30a81 0x145c3a3874b129a 0x8c3a283a30e72))) (q (q (w 0x131c4d9439f8e7a 0x168430b47e3896e 0x25842ce87e313b2 0xe7c31183a30e8e) (w 0x8c3a285870222 0x188c3a088dd0a9a 0x1d2c1cf8a330222 0xe7e13686648047)) (q (w 0x21122d0ca1d0045 0x168439e47e38072 0x253621b89a68b43 0x168421b84a11285) (w 0x8e3a380230222 0xc1a2d0c5d91455 0x195a4a1c26f0436 0x4140c4496192de))))) (q (q (q (q (w 0x26ce17086069307 0x16ea4e1c26f0611 0x268a4f3c5d904d2 0x18da4d1c35b06c2) (w 0x1fc05a4a1b863a 0x15c443b80450346 0x16da2b8c2e50d4e 0x14c4283871d8e3a)) (q (w 0x1d0c2a68a3306c2 0x8c407821d0aae 0x26343a24a1d8222 0x14c42c285870a0e) (w 0xf8c39c83610c2e 0x1d0c2a6874b069a 0x8c407821d0aae 0x263650e85c10222))) (q (q (w 0x18ca50ec26f1335 0x19fc346847b0206 0x15c400f850f0d92 0x1cdc39f85350a62) (w 0x165c04583770e06 0x268c1f683f1074a 0x161c3a289a10e86 0x185c30d85850b1a)) (q (w 0x17043a5859f07c6 0x263430586030bb2 0x203c311821d093a 0x185a081c1110046) (w 0x180c2e0874b0b32 0x188c10e849d131a 0x40c0888023101e 0x1b9c4e6897c8207)))) (q (q (q (w 0x40c25b874b098e 0x203c311821d093a 0x1c92011c1110046 0xe1c49c41038736) (w 0x8cc11341118802 0x26404a86648ae3 0x217c33c83aa8ccb 0x16b414085d48757)) (q (w 0xb844b045d58b4e 0x36c18446798c16 0x105c2cc892c901f 0x24b64b484e90832) (w 0x1c0c39b873f033a 0x26d24b0c74b0e7a 0x941b4497d852a 0x10124c6c47708e6))) (q (q (w 0x45c0c649a180d2 0x27362cd85f49347 0x1742512c27d1075 0x235a515c5810d2a) (w 0x106447b48d7879e 0x24642e84a35882e 0xa2c2268a2a946f 0x28e61d884049457)) (q (w 0x185a51dc5d70b6d 0x78a515c61d1456 0x46615782ad0232 0x1c7251ec3ad0801) (w 0x9cc1874a3f8bf6 0x197e32f825a9483 0x1cf64b089410e79 0x25062ac82e50c15)))))))) (q (q (q (q (q (q (q (w 0xd624b0c36b1375 0x273427549bb87ae 0x160434a89fa939b 0x291621b84769487) (w 0xe6c523c4370969 0x12a42394a49880a 0x29262038a4906b6 0x1cf2525c43708e5)) (q (w 0x21a6011873b10d2 0x18441d68a090e89 0x136441c8405070e 0x1ce43a08a3302c6) (w 0x5e23a2c6230e92 0x1cd40ad830901aa 0x186c504c311062e 0x1d242e187450cca))) (q (q (w 0x28cc0b184fd0c46 0x13640d387390e82 0x293639e80230e76 0xb543328a090665) (w 0x127c1c386c91072 0x1d2c5268747043a 0x13f443486230e92 0x1ce43a08a3302c6)) (q (w 0x8c39d84d9034e 0x29243a34a4d8e7a 0x136441c8387043a 0x8c39d8a3302c6) (w 0x11f439e87390e82 0x20406f81769493 0x46c48e80eb057e 0xb1416a88b70d92)))) (q (q (q (w 0x22de0d387410e72 0x29243328a090666 0x188c3a4874b149a 0x28cc0b184fd10d2) (w 0x13640d387390e82 0x282639e80230e76 0xe1c10e87450e8d 0x8c39d88391492)) (q (w 0x242c3a347458e7a 0x664364849f043a 0x1d243a28665116e 0x58c27e847d0c46) (w 0x69c39c87411466 0x1cf4011873b09b2 0x1d16434874b1412 0x58c41c838b0179))) (q (q (w 0x1d04011873b1466 0x1cd245bc73d0e72 0x1cfc4df83171266 0x24ce1bb87030e6e) (w 0x56c504c8370611 0x1ce418883170e6a 0x2544998747137e 0x1cfc45b86650132)) (q (w 0x8c39d87030e6e 0x12dc3118749034e 0x134c308837710d2 0x18463a5873d0e8a) (w 0x1a9a332c35b08f5 0x131c30d46118c22 0x170c30888770dce 0x1cf443486230e92))))) (q (q (q (q (w 0x67c36447038e96 0x1d1c10e8611093e 0x21a431187490e06 0x135c3f5419f8e7a) (w 0x1cec519816309b2 0xd3439c87410046 0x1d243818747043a 0x184439e88690c46)) (q (w 0x117c2f04023833e 0x52c258419f8c0a 0x1846288880c843b 0x1b262f181d50b25) (w 0x1c0e01b80dd0375 0x88412381f30a25 0x1cd610f830a8a27 0xa1239cc4150ea5))) (q (q (w 0x5ac0b483c7089e 0xf1e16a8760850b 0x160a227c221061d 0xc7c3b1473d8a22) (w 0x1d062aa89f88e7f 0x1d16169831d0665 0xc7419982870c35 0x53c0a986328e97)) (q (w 0x134c26883588fd7 0xcca43bc4fb10d3 0x1fd2168c31305a2 0xa4418747f5875a) (w 0x3438448b78616 0x24ce00387590022 0x28ce22f84550b6d 0xc2a524c097048d)))) (q (q (q (w 0x10943544a4d8442 0x29462888a32949f 0x1102529c09d0811 0x15c33d4a5588aa) (w 0x295e0f485428cf7 0x91a52cc3cd076d 0xf441da4a5b806e 0x24ca52ec5830af6)) (q (w 0x109428049338eb2 0x2986139830894bf 0x298e078815b02f1 0x29960bd80d302fd) (w 0x27c2533c20103f5 0x16e24f8c9f30a22 0x902534c2690bb2 0x37c1834a6b83d2))) (q (q (w 0x8d40434a6d8616 0x62a537c17702f2 0x7741214a718292 0x282e505860294e7) (w 0xaae46e82ab11c1 0x1ee246ec9f50c05 0xa441944a759176 0x29e606d81be94ef)) (q (w 0x16fc2db829504e9 0x296652c840694f7 0x285253ec1ef047d 0x88c1224a7f843e) (w 0x2a0e0f782469503 0x922542c1f10581 0x7da543c1bd0376 0x2a262a0854b0402)))))) (q (q (q (q (q (w 0x15c62c185710af1 0x16aa545c5610c09 0x16142bf4a8d84aa 0x9541564a8f8736) (w 0x2a4e11b85929523 0x2a5601980350a95 0x152a54bc5c30be1 0x3742dd4a998072)) (q (w 0x15ec1e885829537 0x2a7620a86b087a3 0x11da1b7c36f0079 0xc7c3794a9f822e) (w 0x2a8e519871c9543 0x2a54552c1f3048d 0x2a541228072954f 0x160c185806f037e))) (q (q (w 0x86c470857b046e 0x20fc480828f1236 0xd042dc80e30c0e 0x16dc55186030a4a) (w 0xc1b88a8880e7 0x1bc1da483f876a 0x1cc1a7871c9547 0x2aa620a83ee80e7)) (q (w 0x2a8e1e88aa30b05 0xf442bd8a930615 0x83c31986589527 0x340038688841f) (w 0x6ec1204aab8f8a 0x76c0068007037a 0x90403388c4955b 0x2abe53688c5848a)))) (q (q (q (w 0xc2a556c0111559 0x2ac61098aaf955e 0x2ace0f7811d0585 0x204255ac54f0be1) (w 0xc2255bc5b9134a 0xdc255cc30f045e 0x14442a54abb941a 0x2afe2888542957b)) (q (w 0x902560c297060d 0xd6c2a54ac383fa 0x2b1e22b8440958b 0x2b2610988d10615) (w 0x1c02560c28f1581 0xb0a565c4bd097e 0x12fc3754acd851e 0x1a3c2864acf8ed6))) (q (q (w 0xe8c1f64ad18c6e 0x227c13b830895a7 0x2b5e46a87a695ab 0x2b6636085c30d79) (w 0x2b6e27f83d509ad 0x1d6a56ec3610ea5 0xf640444adf8a12 0x4e2570c0b5017a)) (q (w 0x19fa230c14108c2 0x91a571c3a5073a 0xf740434ae583fa 0x2ba61108a5c95cf) (w 0x1cb2575c2210b05 0xd3c26b472d8b82 0x2b2c4474aed869a 0x23e657688f8911f))))) (q (q (q (q (w 0x8fa577c1e71491 0xd62578c1e7012e 0x296a579c4270852 0x2bd653c8a5b8062) (w 0x26f257bc2c1057a 0x2be630286070726 0x117c1a789bd0c15 0x259257dcaf90bc2)) (q (w 0x185c2ce82830786 0x1b418449658c32 0x2bf614a829f1246 0x2bfe12380690455) (w 0x2c060fe81cf1586 0xfba581c0450275 0xe8c2594b058746 0x2c261c98564960f))) (q (q (w 0xe1e1c983870ff5 0x195a585c5590a85 0x73c10b8b0d8aca 0x2c460f48246961f) (w 0x2c4e1b880050881 0x18ba58ac2c104e9 0x1bc0b24b178cba 0x109404d84049633)) (q (w 0x142429b4b1b89b2 0x1ddc24786cc963b 0x1d8424786ca963f 0x2c8e1c785649643) (w 0x2c96243848f0da5 0x2c9436f84890f6d 0xd3c1a9842a964f 0x2cae1d187da9653)))) (q (q (q (w 0x1b6a596c2950579 0x1ed2597c7b30912 0x902598c6dd0912 0x36c13c4b3380d2) (w 0x210259ac2c1057a 0x2ccc12348418446 0x2cde10082469667 0x2ce61a683b70fcd)) (q (w 0xc2259dc1931305 0x182c5934b3d84ce 0x7a45564b3f88fa 0x29e25a0c5230d36) (w 0x2d0e184830b043e 0x248a5a2c38b0095 0x1940444b478442 0xae015804a8113))) (q (q (w 0x145a5a4c0f30285 0xd0438145178686 0x26f629289bc8e07 0x298a46bc33f11ad) (w 0x4448d4a638646 0x1a9629186a49237 0x24fa4c7c193131d 0xcdc1d548819102)) (q (w 0x83e0da820e8757 0x27e249fc88715f1 0x14743a049f98a3e 0x264e28f89928e83) (w 0x2960528003014d 0x29e09080050245 0x15e42bd80710769 0x48e0ed891a8243))))))) (q (q (q (q (q (w 0x144a48dc00b14fd 0x18f404845138012 0x178c2dc463d8c5a 0x7bc4a24a7f934a) (w 0x14442ed837095f3 0x2cdc55645db8ff6 0x2d3628485329697 0x14f601d853d14cd)) (q (w 0x143a5a7c3610a69 0xf341da4b518d1e 0xd54293812096a7 0x7e25abc52316ab) (w 0x1f520fcc279000a 0x24fa5acc7ab06c2 0x10125adc2c103e2 0x1b446245cb8b96))) (q (q (w 0x150c506856496bb 0x1f542a787e096bf 0x2d8e47f871c96c3 0x15ec2bc8071044d) (w 0x2d9e32881e096cb 0x15025b4c46701f1 0xa5415f4b6b8a2e 0xf442c94b6d8c0a)) (q (w 0x153c3ee4b6f8af6 0x153c3ec4b718fa2 0x445434b738f9e 0x34008869096eb) (w 0x152a5bbc7c9000e 0xec43144abb9576 0x29143da4b798006 0x2df61d1856e96f7)))) (q (q (q (w 0x2ada5bfc09b0171 0x7b434d4b8184de 0x2e0e137884d14fe 0x1f325c2c4370b4d) (w 0x2e1e3e487c50b86 0x1c00680110381 0x9840914b898a46 0x2e3600881ba9717)) (q (w 0x228a5c7c1db001a 0x71c3334b918b12 0x116c22c82a2838f 0x199e2e1876088b3) (w 0x29b4185806f02bd 0x2e560838a449727 0x446088833d0801 0x16142c388650eb9))) (q (q (w 0x2e661108aae972f 0xd0c19f83490631 0x2e7618f889a9737 0x2e2a48bc9170c0d) (w 0x2e7e187830b064a 0xafa5d0c1ef1491 0x2e8e137884d006e 0xc1a5d2c2130481)) (q (w 0x123c5224ba78622 0xcc01882c09753 0xe3c1c6860a9757 0x9bc13085e0975b) (w 0xc3c03388d0975f 0x3641874bb1860e 0x2ed606c82be9767 0x2d9a5dbc8c71035))))) (q (q (q (q (w 0x2eac1234b678c86 0x7c415e4bb983de 0xb040f68b8a9777 0x1cb430d4bbd857e) (w 0x122c2f7472d8962 0xac25dfc9f90e82 0xaba5e0c2cf0216 0x2b0c5c44bc384aa)) (q (w 0xb7c5c44bc59582 0x26d44974bc785b6 0x3400886c6936b 0x2f2636b80070dae) (w 0x1a625e5c9b70b75 0x1f04008800d000e 0xb740f282c0979b 0x2f461098a6c979f))) (q (q (w 0x2f4e00880070379 0x4400680070e29 0x98c15e4bd58f42 0x2f5e1d1879c84c7) (w 0x3400880070e31 0x5e4030808697b3 0x5243754bdb82fe 0x2f7e08386cc97bb)) (q (w 0x2f8608b81070d95 0x1a1a5ecc7af17b1 0x1ef40068011000e 0x2aae0088aaa8f7b) (w 0xac25f1c39b0ad9 0x51c59d4be5822e 0x14cc2e088f097cf 0x24ba478c5f1107a)))) (q (q (q (w 0xcca5f4cb810bf2 0x2fb61658beb8332 0xbd417b80590421 0x9c454d82be97df) (w 0x2a6e53c8a9a97e3 0x192a5f9c3df0b25 0x6ea5fac521050e 0xdc14f8afd0fe6)) (q (w 0xa5414d82bd057e 0x5d404084d48fe7 0x10dc54644d582f2 0x17443318696951b) (w 0x12a331c28104ba 0x180a57ec3910162 0x1f3a5fbc5290a4a 0xfc41f783610746))) (q (w 0x2fee005827497f3 0x22025fec1990db1 0x2ffe1a183410696 0x300617182e517a9) (w 0xfc2601c26f0b75 0x75446d4c0586c2 0x301e0f3824691b7 0x604c4c90b01))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,80274013634694),(17,174),(21,900812294585450633),(47,71335035919336430130815115),(57,77380440032896890051510454),(68,918845935957803149),(82,113261375783055),(83,12215058583),(123,66527366496326),(129,999913480377688135),(136,8486502192334641946826),(140,1324114369298489394),(144,1062978719843991756),(145,1026919683100868776),(176,12483526811),(177,8412728724089973891266),(207,77380440023883642274513076),(216,80273610948643),(221,873790146729820294),(222,873792345753075846),(223,873796743799586950),(224,124804368777350),(227,174279304314914),(228,873791246241448070),(229,873793445264703622),(230,873797843311214726),(237,107214464712872),(240,161631833481222),(241,161635054706694),(251,819750800968704134),(252,599232499111751435999570624679),(253,1035927981128999046),(263,2435231450148756340742),(264,163834346430474),(270,50583038287901),(275,837765199746654346),(276,1053937981860438154),(277,1053944578930204810),(278,1053944579064422538),(301,11289668611578937106450),(302,11289920813158069854226),(303,11289920815357093109778),(305,828762948898177171),(314,837769598330101906),(315,1089971177462849682),(316,1089973376486105234),(322,1115162498626862568999740453831559923582083098),(341,633900564675645796363018076360),(360,32439150051353),(363,9150125523854927757336),(377,2176963522319282823190),(396,1058470170937868475),(418,68725986951200),(436,12027736546106405347334),(439,569514685130430389350961315975),(440,113263121064070),(441,569515289851756770775348134022),(442,126457663250566),(451,1094503917571219657),(458,977373487780929670),(463,6899906540717149864070),(469,262473514573395310948597170186),(473,128656686547147),(474,113263389532298),(475,128656552321162),(476,128656686538890),(483,1116992766971658265),(488,129207784546474),(490,9445746397715736666272),(529,8412670175645416308881),(534,68723436568618),(543,16242082003),(544,14228807826),(545,16242073746),(551,1058448728716075162),(556,7859263338288086687922),(560,455616342022563348727372857480),(609,68726456705101),(618,554661217604986372478236524689),(645,194620672491619),(646,194621209362531),(647,194621209395299),(649,8375664078813198925959),(650,16242229475),(651,16242262243),(670,128106460790951),(687,136355080093864),(688,128108541313192),(689,136355079839911),(690,136355079848104),(696,8670987639222433071242),(697,58830784954447),(702,8670987641972487217325),(704,14942313105852063088706),(712,15906717900),(713,15906472108),(720,9445854495651665469621),(721,4612203982967640916019),(741,8191291231258517585946),(744,13724918087124272185396),(745,13724936101522781667380),(746,112434676557185976996888658),(749,8966176093294126809288),(751,136355885498548),(752,134706416484532),(753,136355885252788),(776,74962366992199753001402566),(787,14351864145614343323654),(788,8486502186836680622214),(789,14499438098204019736582),(790,14647012050793696149510),(791,213311967100962),(792,34458075469069042502090770),(793,14942159955973048975366),(794,15089733908562725388294),(795,224856839192610),(797,3186959),(798,23576488605835282509545478),(799,2269453),(801,216060746170402),(802,3911160132179350274058),(803,3187043),(804,3187015),(805,222108060123170),(806,77380440028378443594170535),(807,3186983),(810,3186987),(811,8560329705972183711912),(813,215511124467718),(814,3186995),(815,14757656497436332810258),(817,36272091640008663909163026),(818,13355335702),(819,9150404784419448447030),(820,80273610948709),(821,2068998919981883390543564107759622),(822,247617025176164644919093821506),(823,3758546994),(824,15052993570294320398402),(825,3285347),(827,103366642786331),(828,633900564306715417388942475417),(829,262466865186225991416331493382),(831,30226207992195121533763590),(835,1035908187906162790),(836,1089951383434608754),(837,702641815480746012),(840,1116972981198831736),(844,1053922586415644778),(845,15705358563),(846,136355885326525),(850,1090000867430719627),(867,684627416971264024),(868,1117027413668823244),(882,14942407690241203339330),(897,116009685147786),(898,133056142303399),(900,819735405792378934),(902,837749804301860922),(904,8389279773),(906,927821796849270862),(908,1008886590141939808),(910,134156727894228),(912,544757697290793403921059741836),(914,999913480378728519),(916,45085278945350),(918,8965919329282165276698),(920,98967590600828),(922,846779546028163211),(924,927841585306673206),(926,1094503917571096746),(927,100059652210717),(928,309521583849251543470790049826),(930,68727597342752),(933,68725651185696),(963,5906251801),(990,1035926881885814886),(1009,119310837670039),(1010,6980165667),(1011,999912930287362190),(1012,1157538917245329550),(1013,1823994135250690054),(1014,1117019166458323040),(1015,3959685142),(1016,1116994970223124502),(1017,1103488573884522677),(1018,8670969627573977735313),(1019,102816283074587),(1020,123157785346075),(1021,1094503917638443206),(1022,11326598117525976858630),(1023,13892706439),(1024,6510280784),(1025,66528238952536),(1026,126456320278555),(1027,100617260703894),(1028,950360688727310483),(1029,15839617219),(1030,9150625517433353994438),(1031,846779544618852499),(1032,136355885252793),(1033,1094475876802936979),(1034,1094475876802961555),(1035,8523418188582915293334),(1036,73450766883216111613165715),(1037,1058448728514674830),(1038,828762948495417479),(1039,1094478076094898346),(1040,73752592536779443454320793),(1041,3959873568),(1042,6510043191),(1043,127558852591655),(1044,828762948696744083),(1045,101167351095319),(1046,6752310054181652938822),(1047,3959685134),(1048,6510043150),(1049,15033565217),(1050,1044962120431952007),(1051,8965991420966902775942),(1052,9482639877615610110094),(1053,4206308038458818846738),(1054,66524144877606),(1055,571996610059631317857938620590),(1056,129758144094347),(1057,53330005139470),(1058,119310837670022),(1059,1044962122311065775),(1060,55314591967526261657600136),(1061,80273610948732),(1062,1094477526137757862),(1063,127005875364010),(1064,98410317701146),(1065,100065961238662),(1066,96218878427275),(1067,1040432131183337622),(1068,1117015865104736310),(1069,133606032556210),(1070,1117015865104793657),(1071,14315123807345938333762),(1072,103366643826827),(1073,129205167055014),(1074,1062978718233223343),(1075,1094504467595583658),(1076,8412728729037172129949),(1077,127005875363982),(1078,1094503917571162290),(1079,126457260597382),(1080,1044962120432017583),(1081,1040432130981970062),(1082,10469482555),(1083,5192861427203010442519350592684189),(1084,15503745190),(1085,66527366266918),(1086,8634085096041432768608),(1087,123155772080155),(1088,1117026313418997970),(1089,102816082411659),(1090,113812004266123),(1091,140754200338616),(1092,842274297670213779),(1093,36573695793019427152625698),(1094,534854176828936409132123234440),(1095,15033663581),(1096,129206173802669),(1097,15906513068),(1098,123159598211216),(1099,770203506942501000),(1100,136351858475181),(1101,68726658138172),(1102,66527702081616),(1103,102816753819802),(1104,102816082665614),(1105,2028448957264014187361744988487686),(1106,30225580694789332557447174),(1107,91816133935174),(1108,1117021357562339383),(1109,134698563895356),(1110,563016481592983602),(1111,68727262240828),(1112,247613398214211335395356106770),(1113,12684034080),(1114,136349642858551),(1115,102816485294234),(1116,68727262240860),(1117,68726658187338),(1118,563016481593065532),(1119,1117005962520502327),(1120,66528238960701),(1121,129207784136843),(1122,873794546387083410),(1123,129207784038539),(1124,66527366414392),(1125,96218408665131),(1126,129205167054990),(1127,136352528539703),(1128,103915594293390),(1129,517946946456313882),(1130,927808051544481870),(1131,1026942225639629000),(1132,9187505493132019597506),(1133,136351858401432),(1134,77380439978838843061977170),(1135,66528238567449),(1136,77380440032889742756085960),(1137,101167352135815),(1138,1035929630799093894),(1139,69519986937908557633470598),(1140,30226392473148856534827030),(1141,247607957310063223078268256262),(1142,100616656593031),(1143,9445854495102983667924),(1144,73446708122085549928800294),(1145,1094477526070509718),(1146,1094477526070542490),(1147,30226244885683271100694562),(1148,9445746397714729664668),(1149,7822338328240803946633),(1150,571997214079711165617330774162),(1151,133605831188693),(1152,1153058410180837545),(1153,2147696665),(1154,1094498968359362743),(1155,247613398214211335395356065798),(1156,828762948898046099),(1157,563016481593032760),(1158,68725986967626),(1159,563016481660305512),(1160,127007620407462),(1161,1099011915513651410),(1162,68723235094557),(1163,77380439906763657509044284),(1164,205065629892642),(1165,8929066404873044705419),(1166,8412728726838417309849),(1167,58830046748701),(1168,3959685145),(1169,134702725243050),(1170,32437740740630),(1171,62871522074282909435568268),(1172,999913480378343563),(1173,66527433523225),(1174,37782621648671649439170592),(1175,1099011914909311159),(1176,64325457190944),(1177,819754099772031030),(1178,59380540907593),(1179,103915929821340),(1180,69521425919072440090689730),(1181,6174621755),(1182,129207784677578),(1183,9445854496202360815783),(1184,9445854489054595588249),(1185,8966176069101918019757),(1186,8929061901822569136274),(1187,102815746965565),(1188,436897547668758560),(1189,8523413676186859257991),(1190,63228831531087),(1191,1103485275349622938),(1192,6509772822),(1193,53332220174368),(1194,59380608016463),(1195,3691249690),(1196,8389091378),(1197,32439351377949),(1198,9596829718),(1199,56630755057686),(1200,1121523315976560841),(1201,12415631392),(1202,20771540461079818354592964227447070754),(1203,563003285641101341),(1204,68725987016736),(1205,1067482319471329453),(1206,53332488609824),(1207,9445854489055267061929),(1208,113811131588747),(1209,247613398214211334845600251910),(1210,43432454307847),(1211,68726725247035),(1212,5906153527),(1213,73450914385104509913620614),(1214,134702725243034),(1215,66528239001656),(1216,8560329705973794537666),(1217,30238717460505),(1218,16711950558),(1219,2028448958170856153064497570005007),(1220,57181517660239),(1221,66524144877593),(1222,12027736551604634632264),(1223,237593),(1224,8389558349),(1225,37783396502004084039499810),(1226,16644833502),(1227,66527366496335),(1228,3691249693),(1229,8486331036855090659496),(1230,3959832618),(1231,8633918497494601515146),(1232,8191291231262544846987),(1233,3691249678),(1234,133605831123122),(1235,56630755082319),(1236,463924642386665479),(1237,1044962122311065769),(1238,1121529913046130869),(1239,1153058410179797049),(1240,1040455772629418119),(1241,9445854496201421283481),(1242,73450582312183786861117594),(1243,1053958323832209555),(1244,1121529911972389045),(1245,8744783628215627874498),(1246,128108541313191),(1247,309521583517151596751792603170),(1248,4462655053787590042416666524139660),(1249,1094478076094898330),(1250,9445746397714998075537),(1251,30226208014716970780082191),(1252,2028448958170856148560897942634506),(1253,68726658031645),(1254,544988887131815968),(1255,7674768860558251925646),(1256,8597223194669492920498),(1257,633900564749437275705580118194),(1258,15089733908563664945162),(1259,7718273050),(1260,58830046773327),(1261,124806583189619),(1262,7718273053),(1263,74962366992199753001500882),(1264,98414076256338),(1265,8389550109),(1266,15905652816),(1267,1121529911972421813),(1268,8560329705974532784322),(1269,48383813828615),(1270,30226244899195719585644562),(1271,9187505488733100589209),(1272,1094503917571113162),(1273,1094504467595583690),(1274,134697892724818),(1275,65288746488181016082055303),(1276,37782953631507185939152930),(1277,112434676561689027271131220),(1278,68726658236496),(1279,1040432681274646678),(1280,51132592922694),(1281,1012659133566734209357168435218),(1282,222108463186019),(1283,58830449516621),(1284,73449401725068866288173190),(1285,77380440023883643013013720),(1286,127008761258150),(1287,819750801304248454),(1288,136355885252797),(1289,73450951463264434129584322),(1290,8929066404872709161106),(1291,846779545692643467),(1292,1058449279075721355),(1293,1842040973782655010),(1294,73450729886136926427529384),(1295,68723436617760),(1296,8929070911221921120426),(1297,77380440023881443184353481),(1298,4206308040108220506130),(1299,3689610052110486093834),(1300,842273746773524627),(1301,20771621605574722358532351492748804162),(1302,842273747780214938),(1303,9445854489604351516841),(1304,65288783422205408773849233),(1305,133605831155925),(1306,30226724537062932370325538),(1307,36272091640017462015459362),(1308,8670969628123867496587),(1309,1121529913046376658),(1310,8670969628123868012742),(1311,9187573051525080752340),(1312,1094477525197996179),(1313,20605488388510002600252167781001789506),(1314,7718240278),(1315,7718125594),(1316,96218408689799),(1317,7718240326),(1318,1058449279075868826),(1319,1013424829016490038),(1320,1094503917571219669),(1321,8191286724913870004363),(1322,14564352146),(1323,1044962122311000233),(1324,70730351734181270345859210),(1325,11745288327),(1326,1058470171071824010),(1327,77379554490089513927573649),(1328,1094478076094660755),(1329,8117409665079062012051),(1330,8117414157133615882380),(1331,1049465169229701254),(1332,1121529913046163637),(1333,127005338452137),(1334,103366643761299),(1335,544755278406032920444406988938),(1336,2147721230),(1337,96218677100583),(1338,1008865146980532298),(1339,103915862720668),(1340,873796744135131270),(1341,8966135548799832473746),(1342,824254950485901447),(1343,1117026313418735794),(1344,129204361478283),(1345,100617059156103),(1346,1040432681274695830),(1347,7158124910807975280774),(1348,8523413684433464967302),(1349,77380440032889740876775592),(1350,63779392413751),(1351,129204025663563),(1352,517946396499173414),(1353,1058470169796755610),(1354,127008760782983),(1355,563016481593163832),(1356,1040455769877831815),(1357,73753440987893553203069062),(1358,113259362132049),(1359,5906251831),(1360,1008892086827352125),(1361,1058470171071824027),(1362,127005338222727),(1363,127008761045127),(1364,53331616153614),(1365,8929251051358054056050),(1366,1026919682832433320),(1367,873801694353678506),(1368,873801694353678509),(1369,824256600088977543),(1370,66528238952504),(1371,1117026313418776754),(1372,102816283992218),(1373,1040455772562309254),(1374,1094503917571063974),(1375,1094503917638443174),(1376,102816753819818),(1377,101716571013289),(1378,127008760971335),(1379,14832787602),(1380,842269349196808334),(1381,10469777501),(1382,833266548525547670),(1383,1008908581582118970),(1384,4206317070949995151394),(1385,58829241442374),(1386,73146948904731627220058258),(1387,1089984367642452046),(1388,133050571628661),(1389,77379554490087315239862428),(1390,927841585709244470),(1391,8486321992267675230262),(1392,51989713904173907562283144),(1393,30226208005707572233650182),(1394,101716571005070),(1395,995390085313699978),(1396,8670987641421523443850),(1397,1058470170803527855),(1398,14832705692),(1399,96218610016391),(1400,788223404620783751),(1401,8412728724089973784721),(1402,873796745745850506),(1403,7158165463547801550986),(1404,73146875099735434166681735),(1405,633900564675645796360870330535),(1406,941344690694856838),(1407,8633913992245572624550),(1408,1053944579802652841),(1409,65289410570967669760229521),(1410,58829241442318),(1411,58830046748698),(1412,136355079987368),(1413,1121523315976249510),(1414,74961924229792541808378024),(1415,614089292400864661346956189867),(1416,127005338443918),(1417,954879133305340103),(1418,56221839824645732097507474),(1419,168781746176034),(1420,111612913737874),(1421,1013423729169260689),(1422,517972787932479526),(1423,1116994972370542650),(1424,1116992773347287094),(1425,136355079921832),(1426,123155503849561),(1427,136354475475033),(1428,117112015798416),(1429,128651182596171),(1430,1103483076057931942),(1431,1053965468308422745),(1432,1089994265327452249),(1433,11745411211),(1434,8929061902373466046630),(1435,128104850071694),(1436,8634076139426289926282),(1437,30238516133913),(1438,846779546430816403),(1439,9445777924010491969625),(1440,8634098642579275219111),(1441,58639839069350577686372486),(1442,896308694488260742),(1443,1103511113872875695),(1444,65288783476248604570755208),(1445,8597209658031483486350),(1446,517972787999858726),(1447,57181517504550),(1448,224308023345251),(1449,114912791191690),(1450,129207986045134),(1451,15772459214),(1452,126457662636103),(1453,77380440032864450968412310),(1454,873794545380376715),(1455,1117019716348870822),(1456,136354877898857),(1457,134156727894237),(1458,8707921672960638042284),(1459,3689592037711708176390),(1460,1103480874954039442),(1461,1089999768255258822),(1462,77380439978821255440015510),(1463,129207784276138),(1464,1117025763930816617),(1465,1117021365884239977),(1466,4624869764775942602002249773301894),(1467,1116991675178483832),(1468,8671005664617467854987),(1469,1089994261569142806),(1470,58830449401898),(1471,7674777876003038527624),(1472,9150679559526753444023),(1473,614091710363008705866069606569),(1474,7785570402),(1475,136355684065397),(1476,124806650757288),(1477,8412557571359201657000),(1478,564559297457987292910505246854),(1479,8412526040113757872262),(1480,18112901908010467452966098627188572166),(1481,914334090999971996),(1482,7718240281),(1483,61057653792573688533327926),(1484,1058452577677959343),(1485,15772180667),(1486,68726658138141),(1487,68915671624569631903293594),(1488,100617059180679),(1489,1094477526137757831),(1490,102816082665638),(1491,102816283967549),(1492,66528171204630),(1493,101167351849095),(1494,1153058407831904440),(1495,1103498469489172659),(1496,6899884020519922909323),(1497,842270998262898835),(1498,828762948696760467),(1499,8670987630975357599883),(1500,101167352111239),(1501,1040432681274720431),(1502,69823878640316744065187990),(1503,309521584107523974901233254434),(1504,66524144779289),(1505,517946396499173398),(1506,8375664084311025746090),(1507,1121521114201645228),(1508,810742502202212376),(1509,73753441168057331587858579),(1510,1053941280395296874),(1511,824254950418882710),(1512,846779546028318867),(1513,68915929865476964667949194),(1514,927840490828922958),(1515,1008919573410086987),(1516,1008905284121591904),(1517,544755279439118145865691332752),(1518,102265050841115),(1519,102264782405655),(1520,12215058455),(1521,111607678853162),(1522,3758546982),(1523,32439284244505),(1524,9482720952853525373111),(1525,4026990617),(1526,4026982425),(1527,1342130967099695154),(1528,1099011912090706067),(1529,15906209933),(1530,222109201014818),(1531,140754200338648),(1532,1053968762011246606),(1533,837769598330101899),(1534,126454038577185),(1535,16644989123),(1536,9187406391946964574286),(1537,1099011913835569335),(1538,56630218186766),(1539,96218609991815),(1540,1002769214442806694868157005890)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577759,get4 s2577759 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577759 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x914202820b17c5 0x19c25f1c61f0136 0x28da605c4cb0992 0x124c4a44c0d850e) (w 0x132e2658c089293 0x30260fa811d0581 0x2b42607c59f1669 0x26c2608c5c30b9e)) (q (w 0x56c59e49b183e6 0x150c59b8b5e967b 0x3056465856a9827 0x29e25d8c21f1761) (w 0x2ccc54282bd006a 0x152c5af8205166e 0x24ea60bc84703e2 0x1e40ba4c198736))) (q (q (w 0x2c5e58b825a9837 0x186260ec2d313f1 0x231c540497f92fe 0x220e0498882983f) (w 0x912610c09310a9 0x30961118c23813a 0x27e2613ca951575 0x91a614c4910926)) (q (w 0x5443134c2b813e 0x30be24e8560985b 0x181a618c6050c0e 0x7a45854c338942) (w 0x15aa61ac5111617 0x6741994c378b0e 0x30ee0ea822a9873 0x140a61ec5970c31)))) (q (q (q (w 0x141261fc4d9084a 0x2bca620c47d096e 0x310e28184ff09a2 0x1102622c9c5123a) (w 0x91a623c5bf134a 0x2bfc5354c498116 0xacc0458a729897 0x313e5798502989b)) (q (w 0x31460d484a10279 0x2472629c1130c4d 0xffc2a5441d883a 0x3ac0924c55848e) (w 0x299a62bc1410286 0x193c3174a678066 0x140424c8af28c9f 0x5346164c5989fe))) (q (q (w 0x314a62dc62f185b 0x23642814c53821a 0x1344269816318bb 0x140c26988d898bf) (w 0x171c2d44c618a02 0x171e346864b0a16 0x318e25e81550e59 0xafa632caa71575)) (q (w 0x144455d4c67956e 0x5544288c6298d3 0xbd40658a2498c7 0x2ccc57a4c6b85f2) (w 0x2bd60f88a85057a 0x31b649f829515f5 0x16b257bcb3315ed 0x9c3194c6f8a12))))) (q (q (q (q (w 0x26ae10289aa98e3 0x14d2639c045027d 0x11342e94c7583ba 0x182a63bc5f10bea) (w 0x31e617085570946 0xaf263dc5090add 0x17ba63ec291052e 0x230263fc53106f6)) (q (w 0x85c1204c818a9e 0x32160f28b349907 0x2362643c8d909fd 0x6a462c4c89884e) (w 0x1bf42e1870098b3 0x323616683329917 0x97a647c2cd0dd1 0x12f43f0425f8ffa))) (q (q (w 0xc8c19289328ffb 0x285e10f8a169923 0xb0a649c35b0a91 0x44003800d0376) (w 0xc3a64acb8b03b6 0xc2a49bc309126e 0x2aea64bc2370466 0x43204c9983e2)) (q (w 0xcd419c847a8c83 0x327612380229937 0x32860458c9f83ba 0x97e0db80cb04bd) (w 0x2a92651c2450045 0x45c3544aa5813e 0x71e0e38320994b 0x15fa190c4bd0c35)))) (q (q (q (w 0x11405c4ca78b1e 0x32a618f86f08173 0xc3a655c2c70c5d 0x29de110830b14ee) (w 0x16d40394cad9592 0x27c12445b38b66 0x32be0a481888b6b 0x182a658c5590a91)) (q (w 0xe4c252419f833e 0x22d41e386ca894b 0x32ce0f28246878f 0x2f4e0ed800d17a5) (w 0x12c265ac61f17ed 0xec42bf4cb788da 0xb7416c8c949973 0x32e61128cb89977))) (q (q (w 0x32de2738cb70311 0x11da65dccbb057d 0x32f627381890952 0x15ea555c7c51555) (w 0x1aa265fcb8917a6 0xaf2660c6bf059a 0x1c0068cc38376 0x331e25e86c0998b)) (q (w 0x253a664c06702bd 0x2e2c65d494f8646 0x32de0aa8cb69977 0x17ba665c1ed1669) (w 0x1aea666c5210a3a 0x53c4514ccf8746 0xd0c19e854099a3 0x33564a7860699a7)))))) (q (q (q (q (q (w 0x12ec27483bd0965 0x2e8c0e08c4699af 0x8641854cd984de 0xc002815e8433) (w 0x325c10d857a99b7 0x866192821899bb 0x28661848a19106d 0x48a66fca1b1815)) (q (w 0x140b24ce1852a 0x25a43b14ce38006 0x339e0aa874c99cb 0x50a674c08102ed) (w 0x299458c4ceb8096 0x3d40bb4b1987c2 0x33160918cc499db 0xb02661c1bf1985))) (q (q (w 0xb745de4cef83fe 0xb745184bbd9976 0x27fe16e89fe9463 0x33c60ae815b0e31) (w 0x33ce15f811b188d 0x33d610281fd0a85 0x2aea58ccb1902f5 0xf7405b4cf7800a)) (q (w 0x1a6c0fa81c099f3 0xb8c2ec860699f7 0x1174232813a99fb 0x34061b0853699ff) (w 0x1e92681c0550c65 0x323c37f4d058b0e 0x22fe45f8752991f 0x341e49982cd16ed)))) (q (q (q (w 0x1a2a684c0f50285 0x342e00680070022 0x4f2686c3610ee1 0x16b2687c49b01ea) (w 0x2ea688c255086e 0x12f43ed4d138116 0xc9c11a81769a2b 0x15ec1178b649a2f)) (q (w 0x5660ac863296cb 0x562677ccef0281 0xd34308415782ae 0x34660ee8ac482b3) (w 0x12c268dc4331145 0x347621b8a450302 0x347e0a983a90969 0x34860918011188d))) (q (q (w 0x348e3b88ab50eed 0x311a692c0370275 0xa7c2dc4d278246 0x20bc3bc4d298522) (w 0x76c0088cc49a57 0x29745aa8bd2998b 0x16c41874b559712 0x46c0dd4d2d96de)) (q (w 0x34be15f82bd11c6 0x32f624481071979 0x349e0088b891a4d 0x27ca698c1550eed) (w 0x1b82699c73d0466 0x34143d54d358912 0x1eac682861c9a6f 0x5ec23280f89a73))))) (q (q (q (q (w 0x11445214d3b82ea 0x34fe01888f29a7b 0x19026a0c1550ef1 0x1be2320c70b0eca) (w 0x35166458d439006 0x15fa665c1d11995 0x1c5c64d479126 0x9e25c6c00d03b6)) (q (w 0x153c3d14279852a 0x105c20c8d3c9a93 0x153c27584e71006 0x242608d89089a7b) (w 0x7e64cd81f91669 0x342a4cdc15b0d8d 0x12243664d0b8dee 0x353624486c29a97))) (q (q (w 0x33be0a08cef0095 0x2d405d83910099 0x2bf60148afc809b 0x2fd25f9c23917e5) (w 0xc8c59e4bf58366 0x8660ae8218967b 0x2db2619c6231865 0x9844da4b6d85b6)) (q (w 0x2a6e0028a9a936b 0x289a511c3511445 0x6e46084a27836a 0x2f2e1398bca9823) (w 0x3112630c62318c1 0x136462f4c458346 0x23ae0db88ea98bf 0x2e0a57dc88715f5)))) (q (q (q (w 0x221c6364b8383a2 0x290e6668a4298db 0x288a54dc0131535 0x1484608438d871a) (w 0x30463118c5e9447 0x2f4a62fc197195d 0x161c3d94caf8466 0x353e1a085b6999b)) (q (w 0x35462fa890b16c1 0x64e34f81930d41 0x2aea6a9c23716dd 0x1c00680110376) (w 0x355e5c48d5583b6 0x1c726acc48f0db5 0x218a6adc52906ae 0x9b40df4d5d83ca))) (q (q (w 0x35860f88b5e9abf 0x2aba6b1c4870ed5 0x197a5cdc2211736 0x35445b840018002) (w 0x123c36c465f8bea 0x7c443c8af49aa3 0x359e04e8b789acb 0x1ee26b4c0dd023d)) (q (w 0x24c11f4d6b890e 0x35b6255856c847f 0x32126b7c2170489 0x27e44b24c8583a2) (w 0x35ce0a382f69ae3 0x2f6257fcaff0481 0x14c26bacb77090e 0x358c3bb4d7788de))))))) (q (q (q (q (q (q (w 0x2a060498a809ac7 0x1325b7c1bd16dd 0x23ca6bcc2450462 0x2652473c26f11ce) (w 0x2e046614d7b89ba 0x2de26becbff0382 0x9b40de4d7f812a 0x28e26c0c30b0612)) (q (w 0x68c09c4a39812a 0x246463b4d8381d6 0x31de169862e9233 0xe5609e83950271) (w 0x340a05bc045016d 0x13aa681c64b003a 0x9126c2c419090a 0x9726c3c06d00ce))) (q (q (w 0xd843d3425d8626 0x6dc0dc85ac9b13 0x268603889a09b17 0x1f426c6c43718dd) (w 0x362652284791b12 0x36026c7c20d05f1 0x38c40447358e6a 0x1bc03386289013)) (q (w 0x37c07085be9b03 0xfde1fb83b49b23 0x30aa21dc43b1a35 0x2e045d14d1b83de) (w 0x36560cc86d09b27 0x58a4b8c09d12e1 0x10020b1c4250d6e 0x332a35bc33d067e)))) (q (q (q (w 0x88401149ab9356 0x82c5d386189997 0x365e24786d0974f 0x2dbe0e081cb16dd) (w 0x7640e982e7110d 0x366e2c3856c9b33 0x16f26cec5870ee5 0x10222dec45708c6)) (q (w 0x4c53d4d9f876e 0x3ea6d0c3430682 0x3ee09d81410532 0x368e3ed8b070f55) (w 0x1a821d9c3cf0765 0x22743d14da5832a 0x12c244ecd050f52 0x69c3554da782aa))) (q (q (w 0x36ae0ce879c9b53 0x1b4a6d6c19d0f65 0x6643614daf8332 0x2c1c178889a9b63) (w 0x1cb2178c5870ada 0xb1448b4db390a2 0xbc61d182f0922f 0x36d618d814b1b65)) (q (w 0x36c2470cbf711c1 0xe8c45d4db1832a 0x10a40d485029b6f 0x6740ca86f29b73) (w 0x36f62838db69b77 0x1eaa6dfc3c70665 0x344c0c54ca99952 0x37060ca87009a27))))) (q (q (q (q (w 0x1e8c3a982cf1191 0x2cea6e1c7a90da2 0x1b7c37f87610292 0x371e38886f09b8b) (w 0x372613482130245 0x91a504ca171411 0x37241844dcb8052 0x28245778dc98616)) (q (w 0x5140b78d129b9b 0x29260f98a489a27 0x5740ad81bd1189 0x267e41b899e9b9f) (w 0x374603c807f0451 0x270c036815b0379 0x6743b54dd3903e 0x375e0ad81c09bab))) (q (q (w 0x15aa6ecc19d19e1 0x376e3d587a51a0a 0x8ea6eec3251711 0x7a46584ddf8426) (w 0x56c0de83069963 0x285c5048de1906e 0x375e0ae8dd69413 0x1ee26f1c41507e1)) (q (w 0x56c38a4ccd999a 0x5746f04de582ba 0x379e10c800c9bc3 0x19c26f4c21f0379) (w 0x15c26f5c6370986 0xc445574ded8a0e 0xb344784def8666 0x37c623188e091e3)))) (q (q (q (w 0x1d526f9c19d0f6d 0x6746d74df5833a 0x37de55780229b5f 0x37e64e1806d103d) (w 0xafa56bcad70f51 0x325664a8b8b1582 0x32540f28ac30581 0x29f60188a7c992b)) (q (w 0x353a6fdc1450969 0x17646904d4f8686 0xd8423d4d218e3a 0x37fe01981fa9bfb) (w 0x380659980a3048d 0x299c1224e0383f6 0x1eac21b8dc694cf 0x6243f78bdc9b8f))) (q (q (w 0xd8438886f89c0b 0x381e21b8dc716b2 0x2e4e1108b930b05 0x1af2121c2430045) (w 0x287c3ba4e09834e 0x383614d82e69c17 0xb14707caf50045 0x1d7c3c98af49c23)) (q (w 0x3846708833295eb 0x2cb616d8b2d0c0d 0x90455d82170a2d 0x10a435e4e139492) (w 0xc8c1928aaa9c2b 0x103425d84e89c2f 0xc9403f8dde881b 0x1f7c18f86fc9bbf)))))) (q (q (q (q (q (w 0x386e0a3818a9c33 0x3876001800b023d 0x33622480cd1145 0x40409580c30311) (w 0x4061028aaa8187 0x2fa70fc48709c9 0x5140c74e2182e6 0x2bf657e813a9c47)) (q (w 0xac432580cf18e1 0x17cc140847708f2 0xf5c2bf40cf855e 0x389618b89be98e3) (w 0xddc3ee832f137d 0x1bf462288690c46 0x1f0c3c987c5032a 0x6743da87270f22))) (q (q (w 0x389e35e87df096e 0x4ec06c80310d11 0xc5c17c4e298162 0x15241028b229c57) (w 0xdc01c81210a2a 0x50c09d80d90d12 0x11a414b85de9c5b 0x5fc06c80e1027a)) (q (w 0x38b401f80b30d12 0x8dc0bf45df81ea 0x2d72716c59317e6 0x29246e74b5d8016) (w 0x27f417c8b710eea 0x177c12287d70416 0x1bf407a8e2d1c52 0x109c5798425032a)))) (q (q (q (w 0x188c0c8840b09f2 0x2d740a2832f0fbe 0x6743da8c590046 0x177e3c987c51c4e) (w 0x1d7c714c1dd17c9 0x21142b28a850a92 0x2fc04d8043026e 0x65437e80810176)) (q (w 0x1f44524868901b2 0x11f448e849f1192 0x6445ae85df09fa 0x8c19886230fba) (w 0x1e4c3e28e2718b2 0x2fa2efc19d0f6a 0x204717c177026a 0x38ce27e891d1c63))) (q (q (w 0xa5c55580ad15c9 0x5e4059807f0286 0x13e457980f502ee 0x177c0ca86fd1c66) (w 0x1e4c3e28c590046 0x389c0ce87b50322 0x82c17c45df8d7a 0x177c0cc86dc9c4f)) (q (w 0x38ce16c8aaa8bbf 0x38d60d4891d0a09 0x91a1fbc3cd07ed 0x7c428a4e3787fe) (w 0x16d404e81be9c73 0x2ece1368bb29c77 0x2ec271eca7d023d 0x102271fcb33056a))))) (q (q (q (q (w 0xaec1204a5994b2 0x9b40dd4e41843e 0x390e16082bf03de 0x39162dd85f90c41) (w 0x152a723c2df057d 0x3f40724e4983e2 0x170c46f40fd887e 0x392e16c82be91bf)) (q (w 0x13645748a171725 0x28666f08a189727 0x11ea4a5c1f51295 0x327268cc2b31a32) (w 0x8d405f4de18116 0x393e1e783b49c9b 0x2dd6006800716e9 0xa5c480822f17a5))) (q (q (w 0xb8c5e94e518c0e 0x211c0114e5385ca 0x395e40d80229cab 0x1bfa72cc00b0769) (w 0x334c4c04e5b8292 0x397e21b847a9cbb 0x39863aa8bed0da5 0x398e2bc83cd0241)) (q (w 0x1e9c21b8ad70b4d 0x399e0f28af69ccb 0x35242f84e6985be 0x35263d48e650bb6) (w 0x23242ce848b13f1 0x176c2e787a30a9e 0x398c2838e651a92 0xd3c389877b0816)))) (q (q (q (w 0x189a6a4c7a9088a 0x19fc42f847b021e 0x22ec00b805d0742 0xd6c1b885550ad6) (w 0x26042a489fd0a0e 0x352444e87a51a0a 0x1df420587ab1126 0xd3c389877b0f3e)) (q (w 0x7f40e787a9088a 0x227626c82c5040a 0x352610480b11939 0x1b44735cd090de1) (w 0x39aa736c199032a 0x2f040c486d10292 0x1cec0f28753022e 0x2f060ff8e6d03ba))) (q (q (w 0x3522735c1e90045 0x2ca427984f71782 0x2f0644e84d90f52 0x1d4a6a4c1e50045) (w 0x91c57b808b1346 0x8041038e6d0e76 0x13cc27b889d1782 0x150244ec4d90efa)) (q (w 0x206a4c0c981070a 0x14fc1c28371006a 0x141c2888e64870b 0x9041058dda9783) (w 0x1d4c1668be49ccb 0x2f0473281dd03e2 0x136401185070f52 0x2bcc55386a69783)))))))) (q (q (q (q (q (q (q (w 0x1594406889d06e2 0x1df45e08981071e 0x1eaa5e0c4d90f42 0x153c20587a513fa) (w 0x13643d48bc10f46 0x39944f28e629ccb 0x2f043d1854f0816 0x1ac24f2c4d90f52)) (q (w 0x85c5e94e6589b2 0x1cec4fc824104f6 0x16741af81dd0f56 0x111444e85310a66) (w 0x141c34d8e6515e6 0x2f043d1854f13ca 0x1c4c3bd877d0816 0x227626c87a90f42))) (q (q (w 0x14c2495c48f1255 0x170c28789e586be 0x1eac34789fd1326 0x17d440182870c6e) (w 0x1e7c30f850508fa 0x167426c87130ef6 0x15c0484bc18a9e 0xd9c3f5818b0966)) (q (w 0x192c0ee863b10f6 0x22fc1698af70c5e 0x1e7c3be82c50662 0x1cec3d487130ef6) (w 0x122c4c987aa8123 0x1dec04885f10bea 0x13643d4854f0e26 0x1b440d48bc1096e)))) (q (q (q (w 0x1ea42a7859d1256 0x22fc5f2409189b2 0x18ee0ee81f10ea6 0x222a5e0c11b1779) (w 0xabc06785f10502 0x2f043a988bf022e 0x16241d4892b0da2 0x1e942b5856f0b2e)) (q (w 0x87c1098221037a 0x1dec3cf877d0416 0x141c3d487a10e26 0x1cec524863b1576) (w 0xcbc41740cf89b2 0x33c3b4815505f2 0x91c04582410416 0x33e26c873b0c76))) (q (q (w 0x7740f88be50ea5 0x33e06787a28c77 0x1412048c4d90122 0x2fc022813710d2) (w 0x2274048492b80fe 0x1cec6898dcc8123 0xc4456b832f1952 0x1df42cc861d0c2e)) (q (w 0x32a63d584b70f42 0x32a2689c8111805 0x13c4048889d09b2 0x1bc46da87aa9953) (w 0xef4336837710d2 0x12c425987a70862 0x32a43b4815513ae 0x1e7c3be84dd096e))))) (q (q (q (q (w 0x24426c87a10ef6 0x77443d80ce9953 0x1d4c23c80ff0582 0x1ea42fa8979058a) (w 0xdfc1c0837909b2 0x1d4c125898a819f 0x141422f8c030b76 0x24ec3788769034e)) (q (w 0x1e9c217861f131e 0x2f924c5c4d9086e 0x1d4c6e182cf104e 0x209e3d486d1091e) (w 0x209c6018a2d0bc5 0x1da40d385050726 0x24ec378835b028a 0x187c4c784790966))) (q (q (w 0x1b4408387a9091e 0x1b444c5835909b2 0xeec1de83c31c6a 0x10c43d380cf0cda) (w 0x187c26e842f086e 0x1e843bd879f0efa 0x1e1a067c4d90f52 0x11442584393891e)) (q (w 0x189c4c681531006 0x19b420d867d0c92 0x11cc087811506f2 0x14141dd847d08ee) (w 0xe4c36881a91c6a 0x13740488ca9019e 0x1dec3cf877d0c3e 0x13643d487a10e26)))) (q (q (q (w 0x131c6da4091913a 0x136404886b0819f 0x34a40f4800c8123 0x2e4c0358bb711a2) (w 0x1364288873d14ba 0x644620441b8442 0x5540c48a451b4e 0x2cdc2a1467d886e)) (q (w 0x28a3c3cb5f184e 0x384c70e824914fa 0x2eec5e382e1042e 0x1d4a413c5170586) (w 0x16b4125882704aa 0x31943d384370a0e 0x209e26c87690122 0x227608b82550565))) (q (q (w 0x209c0ee81f10ea6 0x209e26c87a70ed2 0x262e2c1820b05f5 0xe6c4c58c6f0f49) (w 0x1da421b8155096a 0x26f4305498b89b2 0x29f630f84f3175a 0x2e4e08381990311)) (q (w 0x31061708bb78da2 0xafc53e80ff0cf9 0x1d4c4c5824b1882 0x24430f81dd113a) (w 0x13643d1876902aa 0x2cb461786048cfb 0xaf46428b35052a 0x187c618498b8c3e)))))) (q (q (q (q (q (w 0x1364546876894fb 0x2cd623e8a44951b 0x187c54685c10c0e 0x262c3a981170122) (w 0x209c28a867d0122 0x2f0a33ec4d90f4e 0x31043a98827822e 0x554048867d058a)) (q (w 0x8c26c87a70ed2 0x262e263872c8cfb 0x240c3a982e10da1 0x32845f24a8d92ae) (w 0x45c618c18f185f 0x66436882e10ea6 0x1da40aa8091151a 0x2e4a637c2c509b2))) (q (q (w 0x32a626c876902aa 0x82c6dac2410045 0x19343d5831705f2 0x187c65486d10942) (w 0x19f43b481550122 0x1b42654c4d918de 0x6440d28dc39206 0x36cc37884b70a0a)) (q (w 0x2eb43d58317019e 0x187c53e85610bf6 0x19f43b481550122 0x32a40e784d918de) (w 0x2fb4707875294fb 0x219c6824ca98efa 0xbe430c820b0b0a 0x5542e087ab062e)))) (q (q (q (w 0x29f426c867d0ed2 0x32a418b87aa8cfb 0x29f433e8c330da2 0x136463787690122) (w 0x182c2508bb68cfb 0x1da40aa8c6f0cfa 0x19f604884d90c3e 0x654579892b0de1)) (q (w 0x30042eb81910d62 0x12843058603151a 0x1df430f8b930da2 0x24aa53ec4d90f42) (w 0x30042eb86b115e6 0x12840d2860b0c06 0x13643d0877d0c3e 0x39a45648bd2951b))) (q (q (w 0x22c39d88f5145a 0x6645f6818d0ea6 0x1bc454686d1020e 0x1df453e81450292) (w 0x1cea53ec4d90f42 0xabc12583070426 0xb846008753022e 0x187c250860b058a)) (q (w 0xb2c3374a8d89b2 0xc243a9824b176f 0x1b445c981451386 0x24453e8311151a) (w 0x18f253ec4d90cfa 0x6340a9814f06ce 0x41c0cc8b9308f6 0x291408386d0951b))))) (q (q (q (q (w 0x1e92637c47d0942 0x6942848e2d0242 0x169c1a984670da2 0x17845468a0b1b8e) (w 0x182c30185c10536 0x1e9c28a843718de 0x1dec30f87a314fa 0x24426c87a10e26)) (q (w 0x150428388dc94fb 0x1d4c08b86650c3e 0x1e9c21b84a105c2 0x19942a048dd89b2) (w 0x199428385a68ccb 0x180a332c7a70b82 0x1b44083866518de 0x187c3d3843711ba))) (q (q (w 0x199653e809109b2 0x300c4388bcb14a9 0x2a7c23a875306b6 0xabc3a9447588fa) (w 0x10bc2dd8c030496 0x1b442ed810708ea 0x1364250849d0bfe 0x2441628a7d0cfa)) (q (w 0x1fdc5c944758cca 0x376a3fbc1990666 0xb143fb48dd974e 0x187c23a86030b62) (w 0x2a3633e80910cca 0x22ec1ad84a708f5 0x2f9445c81dd0a92 0x1b441708753022e)))) (q (q (q (w 0x141c28887a5151a 0x180c2e082c514fa 0x24433284750f56 0x19e2546c4d90c3e) (w 0xb1426c861f0c76 0x2a342a184750122 0xa94173463b94fa 0x176453e8a8d19ea)) (q (w 0x24430f84750c06 0x26da31dc63b0cca 0x241462380e119ba 0x18ec3a9826f108e) (w 0x17645468cf517aa 0x187c33284750c06 0x29f433e809109b2 0x47c06c899e88eb))) (q (q (w 0x2e8c5dd82bf1c3a 0x2a7a31dc5db0b62 0x1d4c45c88bb094e 0x176c31d87ab0f4a) (w 0x17042838c6f0f4e 0x11f4250849d13d2 0x29f423a860b0c0a 0x24426c877d0c3e)) (q (w 0x2edc36844758cfa 0x1d4c2dd824b0942 0x11d42fd867d1806 0x11da31dc4d90122) (w 0x11f431d8665885e 0x24425086d1020e 0x341446e463b89b2 0x22c71146798f56))))))) (q (q (q (q (q (q (w 0x45c39d881b089e 0x14cc0ee884d0ea6 0x16c433c85110f46 0x187c31d86070b82) (w 0x11d4283854d0122 0x28fa31dc4d90cfa 0x2a8c5494679892e 0x18ec33e84d91996)) (q (w 0x12dc0c8850491bb 0x27f445c81890816 0x311c1378753022e 0x136430f81451b22) (w 0xc2c1888618936f 0x12ac0c88188947f 0x102c25b856d0a0a 0x29f608b89fd1172))) (q (q (w 0x1d4c48288090881 0x26dc51f820b14fa 0x1eac46e87a51a0a 0x19e430385c10bae) (w 0x24426c861f0c76 0x18ee23a854d0cfa 0x6440d281451b85 0x92c18885050612)) (q (w 0x22e42d58619096e 0x371c63786070b82 0x1eac68289fd0816 0x153433e80910c3e) (w 0x18ec3d3843708ea 0xf4233cc4d90f4a 0x332c2bd48dd9996 0x19e24dbc67d0cf2)))) (q (q (q (w 0x337246ec67d11ba 0xc642c983b51186 0x19f433c89b711ba 0x218c39d48dd89b2) (w 0x14ec33c84d90cfa 0x237423a863b0a2a 0x19e60ca86f08c77 0x237618883250666)) (q (w 0xc1c4dbc2130045 0x1fdc3688c0111ba 0x18ec162867d0122 0xb14157824b09b2) (w 0x13643a981170c76 0x22c564873a91bb 0x664620818d028a 0x2f5417086d1020e))) (q (q (w 0x18ec10288dd05b6 0x1364048867d08ea 0x9bc5da8cd88123 0x63c23883f288eb) (w 0x1cee6c88c468c77 0x291a46ecbd10045 0xad43054a3f8746 0x29f630f8557141a)) (q (w 0x3342546c4370b55 0x131426084b51a3e 0x1ca44ec836306ba 0xa442dd4a938746) (w 0x146c2d34aa3853e 0x6e42b74ba78a42 0xcd45494bb5836a 0x2ed421b8729174e))))) (q (q (q (q (w 0xfac23d4a938746 0x182a5d3c4b5031e 0x2f23f1c2c10fc6 0x2f2e04b8bb7807e) (w 0x38d45a4816f113d 0x15b2600c081123a 0x134c6744c418416 0x32a652d802298df)) (q (w 0x2122668caf3017d 0x192a020c041023a 0x732424c6330e96 0x182a66cc9e701c2) (w 0xac266ec6031c1a 0x5140c44ce99942 0x36ce070844099eb 0x9a4694873b0611))) (q (q (w 0x34a611b8b9a8e77 0x370e1228dff0481 0x36e26e6c0e304ed 0x31c3184db9893e) (w 0xab4158831d1bff 0x9fc6ff4e0d8666 0x37fe19982ad0562 0x37ba711c27f0c61)) (q (w 0x7cc2da4def8442 0x39961d1856c9c5b 0xc242df8d910881 0xc1c110869a9cdb) (w 0x39c61cd83ee9cdf 0x39ce19283231559 0x1d7273ac3a30969 0x1d7c73bc753147e)))) (q (q (q (w 0x111c02b88a29cf3 0x335c10e893b0192 0x51c0c4818b003a 0x87627484e706fe) (w 0x6240c58d0305f1 0x11fc24286709a07 0x104c20786709cf7 0x39fe26684e89cfb)) (q (w 0x4ac00c82891149 0x30e0c6812d0186 0x297230bc5c30c2d 0x6544ad48a58a22) (w 0x30e06183329d03 0x7c4381869b1209 0x3a0e10f8221109a 0x3a163ed84c70df5))) (q (q (w 0x1dda743c1950df5 0x65437f4e89859a 0x1d7c2ef89a29d17 0x3a3e12a82fa9d1b) (w 0x25dc30c84510ba1 0x7dc2a44e91862e 0x3a56189862e9d27 0x3a5e0c38c5305ee)) (q (w 0x6241578c2d1955 0x160a655c8eb1d2e 0x203a74bc3b10446 0x4143f7480f81b2) (w 0x3a6e22d817c9d33 0x8a581c1a31605 0x10543b448c5918a 0x3a7e04588cc9d3b)))))) (q (q (q (q (q (w 0x24c535851515d1 0x3a8646682210136 0x4f2664c0df1991 0x4ea057c13f015e) (w 0x1ac1fb413f88ce 0x1ee455487aa87ef 0x3a9615d8b329d47 0x6643c08c330d8d)) (q (w 0xadc07f818d033a 0x2ebc045826d037e 0x2ebe13681bf0696 0x2ebc15d8247073d) (w 0xade01182b71772 0x1e8a1cfc8931cc5 0x1ec25d7c7a51b1a 0x122434f487d90fa))) (q (q (w 0x27140d38c869773 0x397a4e2c62310d2 0xf4c0444c8786c2 0x31c61e68c708113) (w 0x1ee2753c95f0d71 0x3a9415b4ea99a6a 0x6743d742b78046 0x2a7654e86b29d4b)) (q (w 0x1ee001807b0099 0x2ccc71f81f115f5 0x221c15a8b329c7f 0x9bc10f8e3f192a) (w 0x98601182b704c2 0x392a64ac2210af5 0x99472542918522 0x188c5fb8c4e9c7f)))) (q (q (q (w 0x3aae25e8cb6989f 0x8a756c74b0c5d 0x227c5e94eaf83e2 0x3a0c0114eb183fa) (w 0x3ad642b80229d67 0x69c33e842518c1 0x1284305467d87c6 0x319275bc2e10c46)) (q (w 0x35940114c6583e2 0xde41be859c9d73 0x1b44398d8086fb 0x2ab40f28afe9b03) (w 0xcf419f84089d77 0x10241e684069d7b 0x3b060a281769d7f 0xbda761c34d076d))) (q (q (w 0x101a415c1891056 0xadc1604ec58136 0x2fc475882c29d8f 0x23d4117826f1536) (w 0x2fc660180e11386 0x3b2601d803911e5 0x8a765c003076d 0x3b3e1618ecd83de)) (q (w 0xb0c0f58ddd19b5 0x38f40114ddd84de 0xc3c5608ddd023a 0x141378577103e) (w 0x3afc2048ecb1746 0x2b065d18be91d92 0x17d269fc0331a7d 0x153430087a9091e))))) (q (q (q (q (w 0xb145f4869b0a92 0x23cc08e8e570da2 0x3b3469f8ba31d92 0x14ca300cd3f1582) (w 0x1ea42a78be90a0e 0x2fc40e54ac18f46 0xb6c2fc8b8f1762 0x180413788e51582)) (q (w 0x7f40ee87a10efa 0x2b0613782b91d6a 0x37765d9822f101d 0x9bc5d988c5061d) (w 0xafc7598e3d8efa 0x1c52560c26f1582 0x2faa38ac861101e 0x1b4413787150622))) (q (q (w 0x38f41178bd505ba 0x21341628715052e 0x18041378ac111e6 0x17e45e3892e8e2b) (w 0x15942a1886e90c3 0x218470e82dd1712 0x1a403884090fd2 0x37e463e884d045e)) (q (w 0xc3c03382428fd3 0x8a3f4c26f0fd2 0x2e3a430c00f16ba 0x14fc2dc89b50a52) (w 0x1c4204862903da 0x218447a822f00d2 0x1a66fc826f0fd2 0x3ac43f4cb8910b5)))) (q (q (q (w 0x7f413788f5045e 0x2ec4472485b852e 0x10245f4853f1712 0xa5c42d806f00ce) (w 0x1a416182bf03fa 0x367a034c26f1bf2 0x2344473886d0a7e 0x7f414d8b890b5e)) (q (w 0x17e440883530586 0xafc29181c117e2 0x2bf427e45af84de 0x117c2d783330322) (w 0x1a7406986251022 0xbac162831110b6 0x7045f8829b0bf2 0xafc0fe852300d2))) (q (q (w 0x2e2446e826f0586 0x148c0e08bf10536 0xb0c15f81fd00d2 0x9bc15f8be904de) (w 0x7041a089048b5f 0x207c407886d837a 0x2fa4381884c91cb 0x3acc5d94703920a)) (q (w 0x1a42d787030382 0x24e421280a091cf 0x8a428885770c52 0x6440c640a18686) (w 0x91c04d808b14de 0x18941a783530142 0xae42fc869d0bc6 0x377414f893711ce))))))))) (q (q (q (q (q (q (q (q (w 0x2fc45d980d901a2 0x239438185230382 0x1c5403485af01fe 0x270a034c26f0c02) (w 0x9bc15f82c310b6 0x1a603486208143 0x8a15cc21f0045 0x3b1c15e45af9a36)) (q (w 0x7ae0f582df0c03 0x32ba381cab10045 0x1fa45e947158a4e 0x216e0058a9a8fd3) (w 0x31ba472c2d91211 0x148c6ad48e7834e 0x26d66948c949213 0x24e203dc1cf00f5))) (q (q (w 0x334c4f446b78d6e 0x27a65fb8a0a9273 0x2dd24c0ccd31301 0x6d43224a0b83b6) (w 0x2a6e0338d808c8b 0x3320cdc19b1979 0x68c71840cd8672 0x10ee19c843a9583)) (q (w 0xaaa2dec5bd1cd9 0x73c6bc42ab97ee 0x24ae0eb892a95fb 0x35ea5aec1a31801) (w 0x2fdc7284b758bca 0x2a6e0018a9a971f 0x197a495c1a31255 0x27c603465f8bca)))) (q (q (q (w 0x2ece08b8dfc9763 0x190e321865b0559 0x101232dc2b9061d 0x8a3f3c7e71376) (w 0x2fa604589bb9ade 0x1c091811f0585 0x325f5c011171a 0x22b25aacb5516ae)) (q (w 0x22b437f4bf1886e 0x14ca600c4370292 0x301e3d887b510fa 0x25a20d7c1af14dd) (w 0x231c4664c6f8912 0x32be463824498fb 0x29fa63ecc7d15d1 0x85c4da88a517f6))) (q (q (w 0x26d62888b551ac2 0x36c265ec5930241 0xc2a694c19102f2 0xaba6adca5d1186) (w 0x35046d14d79859a 0x584030817e9b03 0x345c0bc406182ca 0x1b3416a87769a2f)) (q (w 0x368e0aa87689b3f 0x152a6eec1551ce9 0x213c0114dfd9d5e 0x38c61028b5e9c3b) (w 0x1daa452c2171149 0x38f63aa86d31d32 0x2d54728c2171b85 0xf7c1e985789cdb))))) (q (q (q (q (w 0x2fee5fd822687bf 0x297273ac8c302c9 0x3ace10b8caf995e 0x3afe0c880611a51) (w 0x3644763c06702c9 0x1400580a29d97 0x345c769c0f91da3 0x3b5e0a486e89dab)) (q (w 0x22c01182130491 0x1ecc6668e649db3 0x2cac7514edb8f3a 0x60c1f74ea38f56) (w 0x3b7e13e825e9dbb 0x872744ce890e99 0x55417c421d897e 0x3b8e01b8c9c9dc3))) (q (q (w 0x178a772ce6d0045 0xe8c2b4445f88be 0x3ba61668a1e9dcf 0x8a775c7eb0c95) (w 0x3bbe0458eed90d6 0x1eaa230c1ad08c1 0x3a7c0114ef1897a 0x2d046254ef3831a)) (q (w 0x372a5a0c1cf0d36 0xc7c3bc4c4b805a 0x5e243ac8750dd6 0x38ec124406180c2) (w 0x38ee30f85049b97 0x3bd62bc87150b05 0x14542d6824b10ad 0x330a77bc59f0a0e)))) (q (q (q (w 0x3be616c88e5103a 0x328a77dc1170eb5 0x188c3054efd8116 0x11746f84eff91b2) (w 0x37c602980c288bb 0x3bd2780cac30045 0x1ca781c51112de 0x31d2782c5d9135a)) (q (w 0x3c1477a4c758a9a 0x3c2655980229e0f 0x11cc54f8add1df5 0x164322447388ee) (w 0xa1202cc2f705ea 0x10a44e2428586fe 0x36e446b42f598c2 0x136458d8c3f18b2))) (q (q (w 0x228404480ba91af 0x2262128b1b0136 0x30ca4e2c8650045 0x141c49e4add85c2) (w 0x3c2e1f685310736 0x1bda786cdef0045 0x142407b4f0f832a 0xa6409d4f1186c2)) (q (w 0x33241834f138282 0x1ac7274cc98616 0x242648487c49e2b 0xaba5eec15517b9) (w 0x256c3614f178496 0x36c40c4810717be 0x3c6e42080229e33 0x3c6278ec3750731)))))) (q (q (q (q (q (w 0xb144154f1997ba 0x3c7e0ca86f89057 0x3bf2790c1950ddd 0x32940c44f238e2a) (w 0x234047867e994b 0x3c9e28585a69e4b 0x492794cd490579 0x21c40114f2b9952)) (q (w 0x3cbe59b80229e5b 0x10dc5d94f318116 0x3cce1b086b89767 0x63279acf310319) (w 0xd464e4f379bc2 0x3cee08b8d789e73 0x16fc3848f3d8496 0x3c0098797120a))) (q (q (w 0x3cfe1a180090682 0x1522764cec906e1 0x3d060f6884d040a 0x63408b8ed70315) (w 0x350e6a186fe9daf 0x6546474f43832a 0x3d1e08b87609e8b 0x356e18385b11ab5)) (q (w 0x10dc4eb86770b55 0x8d4118881e9e93 0x23441488a0a9e97 0x52c18a82f88523) (w 0x3d365e78cba8297 0x160a7a7c2d50d85 0x3d461108343067e 0x15a27a9c37b0ce1)))) (q (q (q (w 0x215a1dec3bd078a 0x1dc27aac27101b2 0x1d727abc7730a12 0x121c2754adf95be) (w 0x3d6e41b844e9eb3 0x22e27aec0ff0141 0x108427e4f5f8b82 0x10dc6d34421893e)) (q (w 0x29441c383589ec3 0x294625e8e1e870f 0x12d2692c03f1a49 0x3d8e21b8e1f82aa) (w 0x15b463d85870fa9 0x3d9e22a813a9ecb 0x29d63d9887d14e9 0x1b727b4cb930db5))) (q (q (w 0x2e143e14f6b9726 0x1b027b6c5210a36 0x1aea5f8c6bf17e2 0x13ac5bd4f6f9b1a) (w 0xb0c1028b8a96f7 0x27327b8c5250582 0x2e5436f4f7385aa 0x3dde0cc86de9eeb)) (q (w 0x2be27bccc2b0045 0x35044814af9800a 0x116c7b34f7b8dc2 0x38406e80a09ecf) (w 0x3df61378905188e 0x8a7bfc8730045 0x3a5c0114f8194a6 0x3e1661280229f07))))) (q (q (q (q (w 0x64424f8aed09f9 0x8a7c3cdb11b76 0x369441c8f898136 0x3e2e6dd81910a06) (w 0x275a7c6c24b1159 0x3e347c7c0e5028a 0x119440c85df086e 0x3a2c25b8dc108ae)) (q (w 0x36ec28184fd0c46 0x3e1c7c5886f0322 0x4cc7c74819800a 0x10fc21b8f8d057e) (w 0x12dc6d88dc10bbe 0x9c440b871c8267 0x178c1ee80bf0266 0x3e2c437881906b2))) (q (q (w 0x13f431188e51d16 0x147c381910a06 0x36c46dd8da50026 0x4dc15f41339e1e) (w 0x4cc48e83dd017e 0x46c212819104e2 0x36c46dd8da50026 0x22240b048199e1e)) (q (w 0x4d409b8f8d01ca 0x10fc74580bf086e 0x247424c84a107ba 0x46c21281910266) (w 0x3c3c6dd80131b82 0x20642ef8da51b62 0x206652585de887f 0x2064138881718cd)))) (q (q (q (w 0x1408d835b10de 0x2dac0fc48179b62 0x4dc2b288151112 0xf4c04d80bf0086) (w 0x205c2008839147a 0x24742508c5911ca 0x4cc7c3843f08fa 0x36c40c880130236)) (q (w 0x36946dd84251e1e 0x7e60ca868a8267 0x10fe2128099176d 0x25405d80650809) (w 0x1094099843f03f2 0x36946d88dbb0322 0x2ec0318ca28267 0x247240bcda50322))) (q (q (w 0xf762818c5907ba 0x2f74375885101c9 0x115c232816110ea 0x24741ac8a6d09fa) (w 0x342c04182350462 0x7e408d819511ca 0x2f40218045102e 0x3c3c6dd81910176)) (q (w 0x1bea072cda51b62 0x3dc1d18507127a 0x21c437c836107e6 0x28c427e85651e2a) (w 0x36946d88dbb0322 0x3d0a0b0c6f10116 0x2fc09b88151916 0x159400888710106))))))) (q (q (q (q (q (q (w 0x23947878da50322 0x11f46dd86231b62 0xdc40b0891d179e 0x36ec3118f871d16) (w 0x2a46d8811b1e1e 0x58609980e50016 0x2a147a188131915 0x128405f8e8b026e)) (q (w 0x58428183dd08fa 0x36947878dbb0322 0x2c0548db10236 0x3960ca80e50266) (w 0x23941328ab303f1 0x301420580e4826f 0x1be434d8b8d17d2 0x205442b82c305ba))) (q (q (w 0x29fc55981c10236 0x1bc43118f0f0dde 0x36c409b8dbb0266 0x9c45d081f881cb) (w 0x21ea072cda501ca 0xaf437c81dd06c2 0xb6413281379776 0x24c6108cb3001a)) (q (w 0x36946d88f0f01ca 0x4cc37886231d16 0x2efc30c40e59b76 0x22b443a843302c3) (w 0xb6409b824b1716 0x3084659800d04f6 0x8d637686e30126 0x2ad42458c1d12c9)))) (q (q (q (w 0x305c37c8d450a9e 0x22b42d484330a0e 0x1bb437186f50dde 0x215c37c43dd9916) (w 0x1a2c162811b156a 0xf741258ab3026e 0x3942ef8c8b046a 0x3c3c6e081330de2)) (q (w 0x188c7458da51b62 0x36f437d40e59b76 0x153437c8abf0a86 0x37aa09bc5f1156a) (w 0x10bc54f848b0bce 0x17042e785cd0b76 0x1bd415881dd026e 0x92c08b86ed0dc6))) (q (q (w 0x39401141378cde 0x370430f81370dd2 0xcc46dd86231d16 0x8d676e84b281cb) (w 0x1be42a783611e15 0x8d41d186fb1226 0x1bea11ac4b71d16 0x180c489854d13fa)) (q (w 0x118c22b823511c2 0x140c56d86f10816 0x64461f8c591b72 0x36c478786ef1b82) (w 0x16ea11acdbb1b4a 0xf7623184571e2e 0x64422bc8d70045 0x179e37886ef0dee))))) (q (q (q (q (w 0x3d8437580890045 0x12dc0c885df0de2 0x2266dd80911b4a 0x26c1fd8b091d25) (w 0xf4c05f80bb0086 0x205e58d80229027 0x247446486f91026 0x1bbc21f842508fa)) (q (w 0x205a21fc6f70de2 0x2bb41ee8359079e 0x3a2c7a2843f09fa 0x369421281910c46) (w 0x45c3778db10dee 0x36ec04881330dd2 0x36940c884570de2 0x36ec3778db10dee))) (q (q (w 0x3d1421f43dd8de2 0x179c27e86231d16 0x24409983dd0112 0x36946d88dbb084a) (w 0x21d2044c6f10322 0xf7619983110e06 0x390c5c58c210d41 0x1bdc15b802303ca)) (q (w 0x196c15bc6010dde 0x10fc0a28950887f 0xafc07f86230de6 0x3534273443f856e) (w 0x22244478dbb08af 0xafc01b843f0d16 0x188c3798601056e 0x13a42cc8976856f)))) (q (q (q (w 0x1c0431186f3087f 0x36ec15b85e78dd6 0x8a15bc623111e 0x318c37e465b8126) (w 0x188c3798bdd11a6 0xc5c17682b70dd2 0x2b2c37947038e02 0x1bcc27488138c46)) (q (w 0x226a40cc6231b76 0x29b2489c7010622 0x1bec2c389131882 0x2b24202839b14ee) (w 0x1a84380861f0136 0x137c1ad89789227 0x8c04d8913080e 0x1a8415b86e90c3e))) (q (q (w 0x1bcc20a86f10816 0x1c0c37588190c46 0x10141cd84b2856f 0x105435086f10136) (w 0x187c01183450816 0x223c38086230de6 0x188c6dd82b7028a 0x1c0e01d8c9c856f)) (q (w 0x11ea489ca490045 0x1c0c203493d822e 0x105435086f10132 0xadc34588190816) (w 0x26631186f30c3e 0x25dc37589471135 0x1bec44787010b0e 0x1a8451c89291342)))))) (q (q (q (q (q (w 0x264311861f0816 0xade3118dba8133 0x13a204cc0991031 0x1ac65147039b76) (w 0x204c381406b80e2 0x1bcc04c86f1082a 0x260c36140998c46 0xb6c17181450dd2)) (q (w 0x342a381c099113e 0x1bbc1ee481987ba 0x188c6dd8099058a 0x91c082895c87bb) (w 0xb940fe86e90d86 0x1c0c1ee8d0b05be 0x8c04c86231b76 0x204c3118dbb0bce))) (q (q (w 0xf7656480228133 0x20f4158811311d5 0x220c59986eb03ba 0x1ba464780230d42) (w 0x26437f86ed0dea 0xf942b645e7809e 0x21ec10585870b3a 0x1be465186fb0a9e)) (q (w 0x7740f880931502 0x26437f8b330d42 0xf9601185e70e02 0x1bc22f3c8850045) (w 0x1a82381c3e512e2 0x1bfc52886f3084a 0x187c202840b0132 0xf9437887010e06)))) (q (q (q (w 0x2024647406b80d6 0x2221f2c099058a 0x1bac50f80e581ca 0x36443808a110612) (w 0x38c2dc8099087a 0x3944ab40e387ca 0x1bac13881550dd2 0x38e07185bf04e6)) (q (w 0x1a82072c0371531 0x1a2c54183e5812e 0x23c2381c06b01c6 0x1bfc2a78c9d03ba) (w 0x26438183e50dd2 0x1c0e03580e30d16 0x1be4409c1f31825 0x38c34583e50e06))) (q (q (w 0x204a071c09900d6 0x38c42a143e5952a 0x38e07180228e07 0x204e1cb82070ac9) (w 0x26416282c1191d 0x251e61789a291e3 0x1bc24a8c4871191 0x23ac10749658136)) (q (w 0x30441e82b10226 0x7c434586e9191e 0x36d40ee86e703e6 0x26437f86ed0dea) (w 0x22ec02e820b00d6 0x159c34d85870ad6 0x2592475c0e30a0e 0x18dc37386a11cfa))))) (q (q (q (q (w 0x1b8c37a859d193a 0x26437f854f0dda 0x11341bd85cf13f2 0x1bb437188c9156a) (w 0x1a2a4b2c0990dfe 0x23c440a8a31823a 0x25941628f4f191e 0x153c07b853303ba)) (q (w 0x23ac37d85110df2 0x141c03580990dfe 0x121c37f40e381c6 0x38c38048eb8132) (w 0x23c643a833281c7 0x26464789470dd1 0x21d44fc861892cb 0x1bfc64586ed0dc6))) (q (q (w 0x28e607187010132 0x22240fe82c51031 0x46c3a28a391452 0x1c04377896511ca) (w 0x123c36184810916 0x2b8240cc0990dfe 0x6a401f80971142 0x123c36186a10dce)) (q (w 0x23ac37980990dfe 0x206603588190d16 0x1bfc47882d31471 0x122c24088190132) (w 0x35c240cc0990dfe 0x30f22f6c2d30bda 0x12042f685f1065e 0x1bd43808c8b0916)))) (q (q (q (w 0x1bfc07186ed0dc6 0x1c0240cc8190132 0x1bfc07186fd1216 0x390a475c8190132) (w 0x1ac37788891462 0x259608e8af89113 0x46c5428c8b1a85 0x323c44489650d16)) (q (w 0x1bfc47582c51e9e 0x2064071806b0132 0x165430b406b8dce 0xa0c31b409989ca) (w 0x9f42e340e38c32 0x132c07185870e82 0x200c2f785551816 0x170c37686e30dea))) (q (q (w 0x124c2f640e38992 0x1bb437186f501c6 0x1bfa071c4c90b86 0x1bfc07184871216) (w 0x9fc2e340e38de6 0x170c2f88ab50e82 0x185c2c685810bda 0x1bb437186f5117a)) (q (w 0x124c264c5c31172 0x38c37986ff0922 0x132c04c85ee8997 0x1bfc2e186f301c6) (w 0x142c21985a68133 0xa0c3a086370d1e 0x1b8c37a88bd0c2e 0x17bc2e188b90dda)))))))) (q (q (q (q (q (q (q (w 0x1bfc2e188030be6 0xa0e2aa88c081c7 0x1322265c1a90d41 0x38c45e82830902) (w 0x19c2071c6ff0b86 0x286c2608283898a 0x1bd430a890f0aaa 0x381a264c6ed0dc6)) (q (w 0xd34394835b101a 0x141c2bc81210736 0x136404884370b4e 0x13043a044e58dee) (w 0x11f448585ef05a6 0x1bec2c284e509fe 0x1b8c26488af0c32 0x132c25b806b0dda))) (q (q (w 0x1bfc2e1809901c6 0x242c24786c28133 0x26637f80991e9e 0x15ea071c47d153d) (w 0x107427f44c99aa6 0x2344011441d8a02 0x1a342e48f268997 0xe941d18633120e)) (q (w 0x15e61328c4689cb 0x6d40dc8b7d0e45 0x18dc34b8e908b2b 0xbdc0c082ae8b8f) (w 0xc5c163824d143e 0x171c0aa88d28c2b 0x1f1c3958615062e 0x18563bb87d90b0e)))) (q (q (q (w 0x97617d825d05f1 0x185e2cc8c2909d5 0x7741668a1f1c19 0x1d1c42385430ebe) (w 0x1c9c4fe854d16e2 0x1f742b385170f86 0x173473e87a68d17 0x1d1c35e890f17c6)) (q (w 0x1e44393859b0c6e 0x1a8620585870f86 0x1e4c3e282f50d79 0x1d0677e8b048dcf) (w 0x16043f584c1160d 0xd8c1b0850d0d1a 0x20663e187910e4e 0xfcc2188439130d))) (q (q (w 0x103c20988190e52 0x39946db820b0e82 0x1e4439380910746 0x20663ef85870f86) (w 0x2226260843113b1 0x2e6a168c2d118b5 0x29c2460c2210992 0x65446688eb8116)) (q (w 0x50a4c3cdd70dfa 0x32425a4a2982e2 0xeda064c14f0312 0x68c71743b780f2) (w 0x39fc14283329463 0x97a266c4cd12ce 0x273200cc01905de 0xa2400c4967890e))))) (q (q (q (q (w 0x4ac09682af00a6 0x177c3c88e8d12ae 0x254a00cc75f022e 0x123c00c4289890e) (w 0x1c9c19589188033 0x28e618989198f86 0x153c51c8b990ee9 0x28e618887470f26)) (q (w 0x285251ec2ef055d 0x87c005844f1c82 0x220c35e4a518e8e 0x52437e4a778e8e) (w 0x2a6652d8746952b 0x2b2e01b80311035 0x1a2453c80d9089d 0x2be63a38acb0f26))) (q (q (w 0x261c4614a5194a2 0x1d1c5658af914a2 0x3fc2ef8cf4930f 0xaec11f86bc94a3) (w 0x1d1c10f891b061e 0xb2c199423f94a2 0x1e4c53c830e9237 0x294611f868901b2)) (q (w 0x1f7c2c38d6d1135 0x3fc2ef81890622 0x294410589870fae 0x8fc34480d91686) (w 0x8fe54c87470f26 0x1dd407f85df0fdd 0xb3457a4987847e 0xc5c3a38333058a)))) (q (q (q (w 0x3ac2528c7750fbe 0x1f1412282470426 0x190a54cc1450e8e 0x22c0c681130cee) (w 0x14ac3e187271532 0x4042a14643858a 0xab40ee8ad517a2 0x514321827b04fe)) (q (w 0x1d7c199831112ae 0x40616287470a2e 0xc6c3a38e270489 0x1dd43ef86fd028e) (w 0xc6c0458e1a8637 0xc6e3ba86fd0322 0x62a151c2e30545 0x382418d46439d3e))) (q (q (w 0x2a6607982a28637 0x2b2e0e7820115fd 0xafa56ac1271ed5 0x255c3af4af585c2) (w 0x2be60c480ff15ea 0x2be43ee8b711231 0xc4c1258ad50dba 0x246671582f905f6)) (q (w 0x212240cc8190fad 0x6340a78153011e 0x1f0c3c887270312 0x212626c87a70fbe) (w 0x20645268ea11c2d 0x1d1c0a281550eea 0x2b5635e81950dfa 0x250465f85dd08d1)))))) (q (q (q (q (q (w 0x2bcc3e8889301ea 0x1f7428785050a62 0x11f4245868f10d2 0x35bc31a83770706) (w 0x23c3eb867f08f2 0x15c1ce83eb0116 0x63c583842f0872 0x1af456a84b10966)) (q (w 0x6640ca86dd0dfa 0x1f143e187910e4e 0x1e9c30f87470f26 0x2126424819109b2) (w 0x11ec1bf84a707d9 0x1314338835d08f2 0x23431a88490982 0x1e443938185011e))) (q (q (w 0x13643d387df0f86 0x392c18b88509093 0x1f147a68aab0eea 0x21463a38bcf0fbe) (w 0x2a041208e3914b9 0x1b743af8851042e 0x63c07f8107022e 0x212626c87471092)) (q (w 0x2be621c810f174d 0x1af457c88491031 0x212656a84d90f4e 0x1dd43a382211031) (w 0x7943af481982aa 0x2aac77e82411346 0x206418583250646 0x5240aa86fd0eea)))) (q (q (q (w 0x20664248747028a 0x3bf43ba820b1c55 0x1b743af88511142 0x240c4ab80ff0116) (w 0x212440c81890316 0x246240cc7470fbe 0x22c3af824703e2 0x1dd43a3818b12ae)) (q (w 0x1b747a6875e9093 0x62407f8107022e 0x1f1410588490426 0x3bf40c548498e8e) (w 0x139a424c84910a3 0x2ac23e8177096e 0x51407f8d83015e 0x20643da819d1092))) (q (q (w 0x24c34480eb0346 0x2572057c747012e 0x246640c87b5033a 0x212456ac1550ee9) (w 0x2dae40c87b5033a 0xc8c73981e915f5 0x92c3ee8b6b0612 0x1f1415882b3059a)) (q (w 0x1d1c12381dd028a 0x187c0ce88491232 0x2b525b5c8190f6a 0x1d7c6598aab145a) (w 0x5143a3891916d6 0x20643da819d1092 0xa4c60d8ef89233 0x32cc14882bf1556))))) (q (q (q (q (w 0x68c3a387930f8a 0x2dac08b875e96d7 0x51448c80ff015e 0x20643da819d1092) (w 0x1d7c5e78e32815f 0x2bc3a380ff022e 0x227c56a49198d7a 0x25741234b6b828a)) (q (w 0x2dac55581fd1733 0x21243a380af1232 0x1af440c87b5033a 0x1ed40ce8849152a) (w 0x12f43da40af9032 0x2cc427349199032 0x1ed40ce87df1232 0x1dd2057c0af1032))) (q (q (w 0x5240aa86fd1ce6 0x67442487470f8a 0x2bc0e788190f6a 0x2bc5588ad49233) (w 0x21243c989190e8e 0x2be40c87b5033a 0x206612283fd0b05 0x18d2424c28f10ad)) (q (w 0x2c14046808f0192 0x24665698f530746 0x2a56204807114b1 0x21bc31480711671) (w 0x13a425e87de95ab 0x22ba598c0af0bbe 0x24c631b8a1b1262 0x1d1c3c98def1c15)))) (q (q (q (w 0xb3459cc0af0bbe 0x1e9c76286bc96d7 0x102c0578747082a 0x1dd452885c69743) (w 0x2ce4460875f058e 0x15b43e887d703e2 0x774382820b0a6a 0x101412382450736)) (q (w 0x1e9c35e835b0136 0x10542cc859b1742 0x1d1c3e187270fbe 0x2cc420580af0bbe) (w 0x2ccc0f881248b33 0x39ca382caa50016 0x177c52847a794d6 0x3a62528c7dd015e))) (q (q (w 0x3842598c0af0bbe 0x1e4c598875f062e 0x1b743ef80af0bbe 0x1ed43ba8a510942) (w 0xc6c1ea4b318b32 0x2bc5988a510c46 0x1ed2598c5990f6a 0x181a18dc5990636)) (q (w 0xe341ac846312c6 0xc5c18d84ff0a06 0x188c3ba80af0bbe 0x1ed43c987c511b2) (w 0x294459887df0b32 0x294605786208637 0x29443118b6b0fb9 0x1f7c2cc87b50ebe))))))) (q (q (q (q (q (w 0x1d1c18d8221109e 0x2bc2ef891a8637 0x17044574b318ebe 0xb1416687dd1866) (w 0x1d7c59886dd143e 0x16643da80af0bbe 0x2cc618b831b0fae 0xc5c59889631ac9)) (q (w 0x1f7c3a380af0bbe 0x62451e833292c7 0x2cc61668ce8947b 0x2bc3af8e8d022e) (w 0x211c5d28f709743 0x3b4628484783e2 0x37fc34482cb0dba 0x84c0ee81f31556))) (q (q (w 0x9141238b0b0d7a 0x2e8404587dd14ee 0x211c3af81011d1a 0x1c9c4b18775047e) (w 0x1ed405785df0f86 0xc6c28b87470b32 0x1f144348e188203 0xc6e2cc87b50f26)) (q (w 0xccc22282cd146d 0xc6c1ac874b0c36 0x1c9c27f83d5096e 0x177c3c987c50f86) (w 0xc6e2cc87b5015e 0x2bc2ef86230d15 0x1af2344c5990f6a 0x1f144fe8b711912)))) (q (q (q (w 0x4042cc87b50f26 0x1f5c344831b0816 0x19da18dc7df0816 0x2fb415787750622) (w 0x41459d82cb17ce 0x69c0d486fd0dba 0x19de35e85990f6a 0x2e743ef431b8636)) (q (w 0x21dc25b88478dfa 0x2bc3c987c509f6 0xc6c3eb85990f6a 0x12dc434884690ef) (w 0x16643da87930f8a 0xb2c6f848478fae 0x1b740828b3b031a 0x382435e86fd0352))) (q (q (w 0x21dc23e88470a02 0x177c3e187910e4e 0xc6c2cc87b5015e 0x2ad42e786a0820b) (w 0x1f7c3ee868b059a 0x177c082831b8c46 0x1f442cc87b5015e 0xc6a082c7d70202)) (q (w 0x16643da80af0bbe 0xc6e3eb81010fa2 0x69c37380190fb9 0xccc3ef89150dfa) (w 0x177c6dc86dd0596 0xa942cc87b5015e 0x6635e831b020a 0x4162cc8e150f69))))) (q (q (q (q (w 0xcca18dc62318b9 0xb34280cb6b1472 0x40400c87d10bbe 0x41433b831b0fba) (w 0x2bc2cc87b5069a 0x1402082c7c50f26 0x4043e880af0bbe 0x1af218dc2cd0032)) (q (w 0x14062cc87b50352 0x140427f84650279 0x8fc11083d106b2 0x145405787930f8a) (w 0x4143a380190202 0xc6c3ee84a10c46 0x90211fc5990f6a 0x52c306820b14ce))) (q (q (w 0x21a41ac86fd08c6 0x1e4c3e284ff07aa 0x188c08080af0e8e 0x1dd428085990f6a) (w 0xb2c36e84a1047e 0xa942cc87b5058a 0x41618d87dd020a 0x640828b390fbd)) (q (w 0x41635086888033 0xafc32a824b17de 0xc5c50f82c50c5e 0x1d144c387c30e4e) (w 0x16643da86230fba 0x1d7c05785df0fbe 0x4143eb40198032 0x1d1400c87751182)))) (q (q (q (w 0x177c3a386230fba 0x14542cc87b5015e 0x6652881010fbe 0x8ac0e5811b11b5) (w 0x4062e188ae815f 0x287a082c3310be1 0x36da11fc317122e 0x7c4300431b8a12)) (q (w 0x166655e80188a03 0x177e25c84bb10bd 0x1b4a20fc41f139d 0x14a4670460d833a) (w 0x19de2df80188cab 0x169621785070b4a 0x1582344ccd30f15 0x284c00c468b8a22))) (q (q (w 0x1af604d86be8d43 0x220c35f46dd848a 0x1bf658287d88dcf 0x1d8408b8c4d0319) (w 0x1c9e47a830f0496 0xc9435f8af116ed 0xc2c45b87271d16 0x1e5c18786e7106e)) (q (w 0x646c687d28dcf 0x1c9e3ec824b0dce 0x22c3a3c36107e5 0x1c9c575839b119a) (w 0x145436e87d30f52 0x373c30f0dce 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1338782651207984607975840436797446),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,80274013634694),(12,1982578),(17,174),(21,900812294585450633),(32,6752269527285920596103),(38,50780788066544879878111366),(44,3911160136578470674482),(47,71335035919336430130815115),(48,66497856892333821558685842),(52,1094496767792570446),(53,17248256028),(57,77380440032896890051510454),(61,6383294109016499798155),(68,85767141728284),(72,15101321294),(76,1116978477884399644),(80,1094477526070411414),(82,113261375783055),(83,12215058583),(87,41210814433556603670356409465697288326),(91,62871558931738411075223692),(92,7674750842310646415500),(97,2028458857761423481440725421441034),(100,4966318099),(102,2028471242300489109506482273075206),(103,133599051866141),(113,14563295287),(114,127008760848519),(123,66527366496326),(125,534854175943384603354314457224),(126,4908868065068590870026559968952467),(128,563016481593188412),(129,999913480377688135),(130,66528238960673),(136,8486502192334641946826),(140,1324114369298489394),(144,1062978719843991756),(145,1026919683100868776),(153,999912929011925025),(155,601686011811890781555555491868),(159,74054676404190571306074248),(165,3959767069),(171,14942159969718018203654),(172,74962366992199753001443526),(176,309521584107411375014541688866),(177,1013426478418354370),(201,85772108693537),(205,794649),(207,9445854495102983405748),(215,4543804506496269513908288044007562),(216,80273610948643),(221,873790146729820294),(222,873792345753075846),(223,873796743799586950),(224,124804368777350),(227,37480390031619712922959900),(228,873791246241448070),(229,873793445264703622),(230,873797843311214726),(237,107214464712872),(240,161631833481222),(241,161635054706694),(245,1121499123834757255),(251,819750800968704134),(252,702641815480746017),(253,1035927981128999046),(263,2435231450148756340742),(264,163834346430474),(268,102815948316811),(270,30226724455986042302103581),(275,837765199746654346),(276,1053937981860438154),(277,1053944578930204810),(278,1053944579064422538),(282,77380218572873965024583708),(287,77380439906731219701162016),(289,11409866894),(301,11289668611578937106450),(302,92487031323910005290385426),(303,282270278373146871828672757766),(304,9445854464863125266571),(305,828762948898177171),(314,837769598330101906),(315,1089971177462849682),(316,1103514962096447634),(321,123315045737121698873409602),(322,136128234695661932878741025743838665482266),(324,66526963687456),(328,564557786411406749864236859534),(337,75264635128894884081246356),(341,77380440023882542696005832),(347,141303955554337),(348,12550758539),(360,247607957309968637040263372806),(363,9150125523854927757336),(376,563008783468060731),(377,2176963522319282823190),(378,616563056637872149712663191697),(396,1058470170937868475),(397,563013182521401423),(400,68727262158908),(418,68725986951200),(436,12027736546106405347334),(439,569514685130430389350961315975),(440,113263121064070),(441,569515289851756770775348134022),(442,126457663250566),(446,7248355399),(450,581901642305974649086738391215),(451,73450914551760238665105602),(454,1153058410046562505),(457,8120844313),(458,455612715245090992391564951686),(463,1058470171273445548),(469,262473514573395310948597170186),(473,128657693196491),(474,113263389532298),(475,8633995072431021236365),(476,128656686538890),(478,58830449418317),(483,136351656902713),(488,129207784546474),(490,9445746397715736666272),(494,102815948292238),(495,129207784546445),(498,1117019716348928135),(507,14027415695),(518,53331616178208),(525,601709892008019879543866613935),(526,5192861427203010460533198943420569),(527,7637875372410832822414),(528,68010268698597349083316377),(529,8412670175645416308881),(534,68723436568618),(541,284756435243629658348332335110),(543,563003285909757984),(544,14228807826),(545,16242073746),(551,1058448728716075162),(555,5756068751473228644380),(556,7859263338288086687922),(558,9445854488505175679176),(559,136355885293748),(560,4543715367559849150847873566507144),(569,1035941176207409234),(570,8965959894120512315530),(594,1049461873043996824),(609,68726456705101),(612,129207784415402),(613,12684992654),(614,2535548817783202245155544870658074),(618,554661217604986372478236524689),(626,1393953121746632968303263586001536476629843974),(640,9187518983037966016687),(645,194620672491619),(646,194621209362531),(647,194621209395299),(649,8375664078813198925959),(650,16242229475),(651,16242262243),(670,128106460790951),(687,136355080093864),(688,128108541313192),(689,136355079839911),(690,136355079848104),(696,8670987639222433071242),(697,58830784954447),(700,1094498966547374226),(702,8670987641972487217325),(704,14942313105852063088706),(712,15906717900),(713,15906472108),(714,15704121379),(716,1058472919313989746),(720,9445854495651665469621),(721,4612203982967640916019),(722,97863179329587),(727,13893034119),(729,77380440028388890766655667),(730,932341341542989959),(734,8966135554847280685234),(739,309521281802277600145097261090),(741,8191291231258517585946),(744,13724918087124272185396),(745,13724936101522781667380),(746,112434676557185976996888658),(749,8966176093294126809288),(751,14315123814493904764994),(752,134706416484532),(753,136355885252788),(755,13893066891),(758,20771641892933667909840659516098027554),(768,1121499123901980838),(774,123155503128600),(776,74962366992199753001402566),(778,9150639005135713271863),(779,309521583849215504777226764320),(787,14351864145614343323654),(788,8486502186836680622214),(789,14499438098204019736582),(790,14647012050793696149510),(791,213311967100962),(792,34458075469069042502090770),(793,14942159955973048975366),(794,15089733908562725388294),(795,224856839192610),(797,373842204747317262),(798,23576488605835282509545478),(799,2269453),(800,10220333918252827754502),(801,1058448728513576986),(802,477436539572674570),(803,3187043),(804,3187015),(805,222108060123170),(806,77380440028378443594170535),(807,162184676409378),(810,134702188298408),(811,8560329705972183711912),(813,9731956875),(814,3186995),(815,1089997561781747768),(817,36272091640008663909163026),(818,14160691222),(819,9150404784419448447030),(820,80273610948709),(821,2068998919981883390543564107759622),(822,247617025176164644919093821506),(823,3758546994),(824,15052993570294320398402),(825,3285347),(827,124258908258418),(828,113260167282721),(829,262466865186225991416331493382),(830,616563056637804595719997464721),(831,30226207992195121533763590),(835,1035908187906162790),(836,15570853990),(837,8966176093843614138536),(840,1116972981198831736),(844,1053922586415644778),(845,15705358563),(846,136355885326525),(848,71335294367430788580393074),(850,1090000867430719627),(859,8486502187386772472008),(862,1117006518786580600),(867,684627416971264024),(868,1117027413668823244),(878,1117006518786801784),(882,14942407690241203339330),(883,74961887160650264221007992),(894,9150638968848809320462),(897,1117019716349010086),(898,1040445325121347723),(900,819735405792378934),(902,837749804301860922),(904,8389279773),(906,130304208887976),(908,1008886590141939808),(910,134156727894228),(912,544757697290793403921059741836),(914,999913480378728519),(916,45085278945350),(918,8965919329282165276698),(920,98967590600828),(922,58639839069354977142194310),(924,927841585306673206),(925,133605830910133),(926,1094503917571096746),(927,100059652210717),(928,93465669664847),(930,68727597342752),(931,56630151036942),(933,68725651185696),(963,9150625516332499984550),(979,69823878649325592050483357),(990,1035926881885814886),(1009,633900564306602812552703828134),(1010,6980165667),(1011,586852495584297529826197651598),(1012,8965928365623847772328),(1013,1823994135250690054),(1014,1117019166458323040),(1015,3959685142),(1016,1116994970223124502),(1017,1103488573884522677),(1018,8670969627573977735313),(1019,102816283033625),(1020,123157785346075),(1021,1094503917638443206),(1022,136347495702621),(1023,13892706439),(1024,6510280784),(1025,66528238952536),(1026,126456320278555),(1027,100617260703894),(1028,116010826260627),(1029,15839617219),(1030,9150625517433353994438),(1031,103366643605651),(1032,136355885252793),(1033,16644907145),(1034,1094475876802961555),(1035,123708951314577),(1036,8670987650768714457258),(1037,1058448728514674830),(1038,828762948495417479),(1039,1094478076094898346),(1040,73752592536779443454320793),(1041,3959873568),(1042,6510043191),(1043,63225878478903),(1044,828762948696744083),(1045,6751778579394756608026),(1046,6752310054181652938822),(1047,3959685134),(1048,6510043150),(1049,15033565217),(1050,1044962120431952007),(1051,8965991420966902775942),(1052,9482639877615610110094),(1053,4206308038458818846738),(1054,66524144877606),(1055,571996610059631317857938620590),(1056,129758144094347),(1057,53330005139470),(1058,119310837670022),(1060,8523229028602338467990),(1061,80273610948732),(1062,1094477526137757862),(1063,127005875364010),(1064,11408769050),(1065,100065961238662),(1066,96218878427275),(1067,1040432131183337622),(1068,1117015865104736310),(1069,134156727279763),(1070,1117015865104793657),(1071,14315123807345938333762),(1072,1269899),(1073,129205167055014),(1074,1062978718233223343),(1075,1094504467595583658),(1076,8412728729037172129949),(1077,127005875363982),(1078,73449143448125039587704966),(1079,126457260597382),(1080,1044962120432017583),(1081,1040432130981970062),(1082,12483526717),(1084,15503745190),(1085,66527366266918),(1086,8634112177563386011744),(1087,123155772080155),(1088,1117026313418997970),(1089,102816082436235),(1090,113812004266123),(1091,140754200338616),(1092,68726658080847),(1093,36573695793019427152625698),(1094,534854176828936409132123234440),(1095,15033663581),(1096,129206173802669),(1097,15906513068),(1098,123159598211216),(1099,770203506942501000),(1100,136351858475181),(1101,68726658138172),(1102,63225878470694),(1103,102816753819802),(1104,102816082665614),(1105,2028448957264014187361744988487686),(1106,73450914551748141218373770),(1107,91816133935174),(1108,1117021357562339383),(1109,134698563895356),(1110,563016481592983602),(1111,68727262240828),(1112,247613398214211335395356106770),(1113,12684034080),(1114,136349642858551),(1115,102816485294234),(1116,68727262240860),(1117,68726658187338),(1118,563016481593065532),(1119,1117005969499996217),(1120,129207784399023),(1121,129207784136843),(1122,106664037671058),(1123,129207784038539),(1124,66527366414392),(1125,96218408665131),(1126,129205167054990),(1127,136352528539703),(1128,103915594293390),(1129,517946946456313882),(1130,927808051544481870),(1131,5192861427202456941099802877436049),(1132,9187505493132019597506),(1134,103366643785875),(1135,563016481592770585),(1136,9445854496202361077960),(1137,101167352135815),(1138,100617461899411),(1139,8301958157414907936913),(1140,30226392473148856534827030),(1141,9596829725),(1142,100616656593031),(1143,9445854495102983667924),(1144,102265050824736),(1145,1094477526070509718),(1146,1094477526070542490),(1147,30226244885683271100694562),(1148,9445746397714729664668),(1149,7822338328240803946633),(1150,571997214079711165617330774162),(1151,133605831188693),(1152,1153058410180837545),(1153,2147696665),(1154,1094498968359362743),(1155,247613398214211335395356065798),(1156,1876082),(1157,563016481593032760),(1158,68725986967626),(1159,563016481660305512),(1160,127007620407462),(1161,15503335559),(1164,17780452904962332353975288251052998688),(1165,32989040082969),(1166,8412728726838417309849),(1167,58830046748701),(1168,3959685145),(1169,134702725243050),(1170,32437740740630),(1171,62871522074282909435568268),(1172,999913480378343563),(1173,5192853994423806839576566682558609),(1174,37782621648671649439170592),(1175,1099011914909311159),(1176,15089999661078417784864),(1177,819754099772031030),(1178,59380540907593),(1179,842272098311438490),(1180,1044962122311344334),(1181,6174621755),(1182,5503500343),(1183,9445854496202360815783),(1184,9445854489054595588249),(1185,8966176069101918019757),(1186,8929061901822569136274),(1187,3758546976),(1188,544988886527975456),(1189,1040455771018903687),(1190,63228831531087),(1191,1103484725190959258),(1192,66527366488120),(1193,53332220174368),(1194,59380608016463),(1195,3691249690),(1196,8389091378),(1197,32439351377949),(1198,9596829718),(1199,56630755057686),(1200,1121523315976560841),(1202,8929061901823173140615),(1203,66526963499040),(1204,68725987016736),(1205,1067482319471329453),(1206,53332488609824),(1207,9445854489055267061929),(1208,13892706443),(1209,247613398214211334845600251910),(1210,43432454307847),(1211,68726725247035),(1212,5906153527),(1213,73450914385104509913620614),(1214,134702725243034),(1215,563016481659912248),(1216,1044962122311278798),(1217,30238717460505),(1218,16711950558),(1220,57181517660239),(1221,8965919329280017539098),(1222,12027736551604634632264),(1223,237593),(1224,8389558349),(1225,37783396502004084039499810),(1226,16644833502),(1227,66527366496335),(1228,3691249693),(1229,56523075042764573104979992),(1230,3959832618),(1231,601709588411321238805166506118),(1232,999913480378474635),(1233,3691249678),(1234,133605831123122),(1235,56630755082319),(1236,463924642386665479),(1237,8929264587446643253417),(1238,1121529913046130869),(1239,1153058410179797049),(1240,1040455772629491847),(1241,9445854496201421283481),(1242,614091710400100364491519549608),(1243,12550774955),(1244,1121529911972389045),(1245,15772000398),(1246,128108541313191),(1247,309521583517151596751792603170),(1248,4462655053787590042416666524139660),(1249,1094478076094898330),(1250,129758144315579),(1251,30226208014716970780082191),(1252,2028448958170856148560897942634506),(1253,68726658031645),(1254,544988887131815968),(1255,7674768860558251925646),(1256,8597223194669492920498),(1257,633900564749437275705580118194),(1258,15089733908563664945162),(1259,7718273050),(1260,58830046773327),(1261,124806583189619),(1262,7718273053),(1263,74962366992199753001500882),(1264,98414076256338),(1265,8389550109),(1266,57181517660233),(1267,1121529911972421813),(1268,9445854495102983708888),(1269,48383813828615),(1270,30226244899195719585644562),(1271,9187505488733100589209),(1272,1094503917571113162),(1273,1094504467595583690),(1274,134697892724818),(1275,65288746488181016082055303),(1276,37782953631507185939152930),(1277,112434676561689027271131220),(1278,68726658236496),(1279,1040432130579177622),(1280,51132592922694),(1281,1012659133566734209357168435218),(1282,222108463186019),(1283,58830449516621),(1284,73449401725068867697614982),(1285,8412526041763293757582),(1286,127008761258150),(1287,819750801304248454),(1288,136355885252797),(1290,8929066404872709161106),(1291,846779546028187787),(1292,73450914385105060206190726),(1293,1842040973782655010),(1294,73450729886136926427529384),(1295,68723436617760),(1296,8929070911221921120426),(1297,563016481727365219),(1298,4206308040108220506130),(1299,450391852064268298),(1300,547234786147519752868272906376),(1301,20771621605574722358532351492748804162),(1302,842273747780214938),(1303,9445854489604351516841),(1304,544759209185834099065677291660),(1305,133605831155925),(1306,30226724537062932370325538),(1309,1121529913046376658),(1310,265743168031686678),(1311,63229099892762),(1312,1094477525197996179),(1313,2515318406800537372743199611224130),(1314,7718240278),(1315,7718125594),(1316,127005338247303),(1317,7718240326),(1318,1058449279075868826),(1319,1013424829016490038),(1321,8191286724913870004363),(1322,14564352146),(1323,1044962122311000233),(1324,8634076139426088599690),(1325,11745288327),(1326,1058470171071824010),(1327,77379554490089513927573649),(1328,1094478076094660755),(1329,8117409665079062012051),(1330,8117414157133615882380),(1332,1121529913046163637),(1333,127005338452137),(1334,103366643761299),(1335,544755278406032920444406988938),(1336,2147721230),(1337,96218677100583),(1338,8634112177563385987146),(1340,873796744135131270),(1341,8966135548799832473746),(1342,616563963369134864528970277043),(1343,1117026313418735794),(1344,129204361502859),(1345,100617059156103),(1346,1040432681274695830),(1347,7158124910807975280774),(1348,8523413684433464967302),(1349,77380440032889740876775592),(1350,7785570354),(1351,129204025663563),(1352,517946396499173414),(1353,68727195131983),(1354,8634076139426088837262),(1355,563016481593163832),(1356,75264635128894884081279129),(1357,8191286714466965872779),(1358,123159127916625),(1359,5906251831),(1360,1008892086827352125),(1361,133604757184693),(1362,127007485976711),(1363,127008761045127),(1364,53331616153614),(1366,1026919682832433320),(1367,873801694353678506),(1368,873801694353678509),(1369,824256600088977543),(1370,66528238952504),(1371,1117026313418776754),(1372,102816283992218),(1373,1040455772562309254),(1375,1094503917638443174),(1376,544759209186050273497125691537),(1377,101716571013289),(1378,127008760971335),(1379,14832787602),(1380,842269349196808334),(1381,1053970418393014441),(1382,833266548525547670),(1383,1008908581582118970),(1384,4206317070949995151394),(1385,58829241442374),(1386,579425459811472533093126094982),(1387,1117025762320228430),(1388,133050571628661),(1389,77379554490087315239862428),(1390,1121530462734835865),(1391,8634112154473641828406),(1392,51989713904173907562283144),(1393,30226208005707572233650182),(1394,101716571005070),(1395,995390085313699978),(1396,8670987641421523443850),(1397,1058470170803527855),(1398,14832705692),(1399,96218610016391),(1400,788223404620783751),(1401,8412728724089973784721),(1402,1121496924475826326),(1403,873799495061987494),(1404,5301813267),(1405,77380440023882540548260007),(1406,52896887902249042893193350),(1407,1053944579131539622),(1408,1053944579802652841),(1409,65289410557456870878118033),(1410,58829241442318),(1411,58830046748698),(1412,136355079987368),(1413,1121523315976298665),(1414,74961924229792541808378024),(1415,614089292400864661346956189867),(1416,127005338443918),(1417,954879133305340103),(1418,56221839824645732097507474),(1419,30225285555901250278801426),(1420,4787193422950786419182440184782988),(1421,1013423729169260689),(1422,517972787932479526),(1423,1116994972370542650),(1424,1116992773347287094),(1425,136355079921832),(1426,123155503849561),(1427,136354475475033),(1428,117112015798416),(1429,128651182596171),(1430,9445854480806043885734),(1431,1053965468308422745),(1432,66524144648207),(1433,11745411211),(1434,14563565590),(1435,128104850071694),(1438,102816485187731),(1439,9445777924010491969625),(1440,8634098645878145671337),(1441,58639839069350577686372486),(1442,896308694488260742),(1443,1103511113872875695),(1444,65288783476248604570755208),(1445,8597209658031483486350),(1446,517972787999858726),(1447,57181517504550),(1448,224308023345251),(1449,114912791191690),(1450,1058459174210732200),(1451,15772459214),(1452,126457662636103),(1453,77380440032864450968412310),(1454,2854805760319308261020828212631757165530554504),(1455,1117019716348870822),(1456,136354877898857),(1457,134156727894237),(1458,8707921672960839467182),(1459,3689592037711708176390),(1460,1103480874954039442),(1462,9445854489602136907926),(1463,1058452574858985606),(1465,1117021365884239977),(1466,14899159137),(1467,1116991675178483832),(1468,8671005664617467854987),(1469,8929232986375834566678),(1470,58830449401898),(1471,7674777876003038527624),(1472,9150679559526753444023),(1473,74962366987671961165291689),(1474,7785570402),(1475,136355684065397),(1476,124806650757288),(1477,8412557571359201657000),(1478,1026919682631073959),(1479,9445854496201421332651),(1480,18112901908010467452966098627188572166),(1481,213017),(1482,7718240281),(1483,61057653792573688533327926),(1484,96218407763990),(1485,129205234262191),(1487,68915671624569631903293594),(1489,1094477526137757831),(1490,102816082665638),(1492,66528171204630),(1493,101167351849095),(1494,1153058407831904440),(1495,8634112167667781189682),(1496,113811198910599),(1497,63228831457335),(1498,7181254691),(1500,83572548182105),(1501,1040432681274720431),(1502,69823878640316193571020950),(1503,309521584107523974901233254434),(1504,69823878640316193571020947),(1505,517946396499173398),(1506,8375664084311025746090),(1507,1121521114201645228),(1508,810742502202212376),(1509,7674633752569162375303),(1510,1053941280395296874),(1511,824254950418882710),(1512,846779546028318867),(1513,1026919682631098536),(1514,927840490828922958),(1515,1008919573410086987),(1516,1008905284121591904),(1517,544755279439118145865691332752),(1518,12483526683),(1519,102264782405655),(1520,12215058455),(1522,3758546982),(1524,15772000271),(1525,8412539555310954938520),(1526,4026982425),(1528,136349106462770),(1529,1941645),(1530,222109201014823),(1531,140754200338648),(1532,1053968762011246606),(1533,56221766037669437796352171),(1534,126454038577185),(1535,16644989123),(1536,9150287690829002063899),(1537,1099011913835569335),(1538,56630218186766),(1539,73148646198862627717513254),(1540,1040432681274515591),(1541,123315045737123898500644930),(1542,36272091640017462015500322),(1543,6863017558368784269427),(1544,616563056637867653262143127709),(1545,9150625516330419536014),(1546,6457108101409060773986),(1547,9150625516331694743727),(1548,13623853115),(1551,129207784300683),(1552,96218878451851),(1553,113811198918795),(1554,129206509232267),(1555,1040455772562309263),(1557,113811198886023),(1558,14351864159359312551942),(1559,3758546959),(1560,30790016778262),(1561,1121530462734844057),(1562,9187573052624927580329),(1563,68726658187306),(1564,6510051384),(1565,1053944579534184586),(1567,9445746394416597434513),(1569,5192861427203010442511651326632081),(1570,633894217187867473561049571473),(1571,133605830836370),(1572,11745411087),(1573,11745173639),(1575,616562149832799962598647005329),(1577,14351864157160289263626),(1578,8523413698179038044326),(1579,534845714274322056791045767302),(1580,633894217187867487857183760529),(1581,30225580726324426627571718),(1583,6509797398),(1584,616563056637872157411526312093),(1586,1040455772562448559),(1587,9150679559526484951190),(1588,8966176092742692946054),(1589,34458075478080090450346026),(1590,77380440023882540548251815),(1591,68725986557977),(1592,129206643695786),(1593,65289410679054060817121425),(1594,128104312660038),(1595,1747463182584586274),(1596,9445854489053589069977),(1597,517972787932512298),(1598,1058470171071963311),(1599,4464634540576004128841),(1600,66528238952509),(1601,129204361732262),(1602,8929061902373466005673),(1603,63228831457302),(1606,66524480462880),(1607,1116992773615460380),(1608,6973711533059362496566),(1609,127558852329543),(1610,1062978719843836079),(1611,130304678666394),(1612,8523413688831578595462),(1613,548886),(1614,1360014),(1615,1163303),(1616,319503),(1617,1392782),(1618,100065222066202),(1619,1058458625931321514),(1620,1237127),(1621,2028404386284037846894880713949190),(1622,8670811983991545217166),(1623,1058470171071865002),(1624,1121523314097250473),(1625,100617059377294),(1626,136904567415000),(1627,53332488445984),(1628,1062978718568767627),(1629,68915671624570731414888598),(1630,1058470171072102572),(1632,136351656837177),(1633,7158165463545855164550),(1634,8412544060560386654376),(1635,9664471133),(1636,846779545692635279),(1637,15772115115),(1638,128657893728352),(1639,128652524773451),(1640,564568667813780001796299784328),(1641,15571148995),(1642,633900563716221425554539389082),(1643,53331481591834),(1644,616567588965839938867956891782),(1645,10470252679),(1646,77380439978838847558844568),(1647,309515236545922659105995464738),(1649,12483518599),(1650,819708464401399840),(1651,102266795638811),(1652,30790016745487),(1653,4381495706021261492624337325392006),(1654,66498779112442267255906444),(1655,4381495706021814894946548746158214),(1656,8264983604474263158880),(1657,8966135534505979953305),(1658,10402136086),(1659,1040455772562309267),(1660,66800826302568819349110920),(1661,8634098644228005576842),(1662,9445854495651665453209),(1663,8154420235271450837128),(1664,56631426146342),(1665,2028404386586416956817021629317138),(1666,1053955570891857998),(1667,9150404814659709632569),(1668,65289853400915678606860424),(1670,1035930174178779194),(1671,75263491412736369298186390),(1672,63228495749175),(1673,74962366888605413948203191),(1674,128649974784093),(1675,66497783078335928956305556),(1676,8523413620653266714646),(1677,113811735830663),(1678,63228093333537),(1679,7181320203),(1680,75264598415575463050444968),(1681,9150620990736599302200),(1682,65288156192370657376477319),(1683,1094500065857601704),(1684,8117414153834745462817),(1685,102262903144462),(1686,74055672627464588106219674),(1687,7158165463548002771082),(1688,136351925075995),(1689,1094503917571096749),(1690,83571206004825),(1691,128656685768782),(1692,1053955568677011516),(1693,465519862336850895076083253388),(1694,2515318406800500533305395351404576),(1695,1094477526070321287),(1696,12483264539),(1699,1058460824954568874),(1700,12282306727),(1701,837753100084912186),(1703,16376553667),(1704,1035911485299933273),(1706,69823878815969223959216296),(1707,8523422696030631985320),(1708,1053925883809448025),(1709,74055672627475034540564650),(1710,1058448729051619497),(1711,7158178974346951868550),(1712,9150625516330956480680),(1713,1117015865373171770),(1714,127005942538415),(1715,8671005664617468125323),(1716,116008678514822),(1717,123153624801369),(1719,129204361732238),(1721,32989308665885),(1722,9150593965844059193433),(1723,468430992672759831),(1724,66524144877590),(1725,16644816993),(1726,74962366776000577105117318),(1727,8671005664617467879563),(1728,1053955574985621596),(1730,6510157856),(1731,11745321099),(1732,1089997567486001174),(1733,7718191139),(1734,63229100089394),(1735,481918149437112331),(1736,133605830647955),(1737,9150679559526753427591),(1738,113259898847265),(1739,927825094242934862),(1740,1153058409173926040),(1741,68726657990698),(1742,1053944575775580218),(1743,1116994972370288697),(1744,133603750527158),(1745,113262180548635),(1746,10470162465),(1747,6174687291),(1748,1013412181545558074),(1749,123159127375905),(1750,128657893703713),(1751,15033630753),(1752,10470228001),(1753,14228807835),(1754,1392806),(1755,68726658187343),(1757,15033663521),(1758,124802959237199),(1759,1116992773347049504),(1760,10469998625),(1761,1035927981598785704),(1762,1116992773616238712),(1763,113260167585870),(1764,73450656103665879947215002),(1765,62569069307998211073687698),(1766,1089987120515678387),(1767,7158178969947429101702),(1768,8633859946850014077069),(1769,73449401725068868234485894),(1770,123157785034785),(1771,1022419930287661190),(1772,8264983604474263158817),(1773,1053955569079664682),(1774,58829375660091),(1775,8707705472140105195665),(1776,1359887),(1777,53331616120846),(1778,7600900817820719300686),(1779,8412557569709195894923),(1780,7158178969948368552070),(1782,8670879544034477555811),(1785,136354475212833),(1786,123157516566561),(1787,106665245892778),(1788,1094478076094898315),(1789,10402545738),(1790,127008761233591),(1791,282280554242631612774928891936),(1792,927837741647003782),(1793,69520835506150896605200518),(1794,102265050628118),(1799,127006613635255),(1801,73148535410284860999516305),(1805,32437740740622),(1806,15503646890),(1807,5503533115),(1808,66800826230511226116513928),(1809,34458075482583139919085586),(1810,309521583517151596751792594978),(1812,11207639095),(1813,68723436503066),(1814,1040445325121503367),(1818,5192861427202936619512059309269137),(1819,1004416529713193126),(1821,8302039256846978121888),(1822,8264979114618329497632),(1823,1094475326912929942),(1825,58639802162356030840946826),(1826,9187573045476692795570),(1827,1121496924475957398),(1828,1040455772025577647),(1829,824258249557745814),(1830,7674696810111240904840),(1831,121509860958346),(1832,8671005642625088069800),(1833,9187505471138766872729),(1834,127558852821175),(1835,129205166981262),(1836,113263389532307),(1837,136349911810075),(1838,1044962122311254216),(1839,7718092822),(1840,1008906382290452540),(1841,1062978719844016334),(1842,59380809195562),(1843,873799495061987497),(1844,1121502972125503657),(1845,15503532199),(1846,71032878332474961285210280),(1847,8486524694388450672815),(1848,111605799575566),(1849,8412566580757211185309),(1850,1058470169729523858),(1851,8634004068082584567834),(1852,8929278087250139594778),(1853,15052993577442018426946),(1854,15052993570294656000066),(1856,3959881757),(1857,73449143452635238231269527),(1858,128653330301021),(1859,128653330300961),(1860,1116994974383554617),(1861,136349911810081),(1863,517946396431958042),(1866,1747451635095265314),(1867,1058470171138973835),(1868,32439284269081),(1869,66498779342142890883367052),(1870,927843784329928762),(1871,129205167054863),(1872,8929282580403937681553),(1873,1053965471932448782),(1874,15369764897),(1875,1035907085038641174),(1876,123155503874137),(1877,68725986779168),(1878,14315236406133789048864),(1879,15503646887),(1881,1058470171071865005),(1882,127005875388566),(1883,1121523865665069209),(1884,15503655095),(1885,70730573000523566361731244),(1886,122059683815566),(1887,66497856892329422908178465),(1888,8117288054694178029595),(1889,128656485195914),(1891,102264984453263),(1892,8966045471310599381175),(1893,1094498966748487823),(1894,12282290311),(1895,100617260548231),(1896,113259563843727),(1897,64080669308865220405493903),(1898,299483711610951094572825422134163706871951),(1899,100066027372558),(1900,102815948390415),(1901,1053965471932219434),(1903,282270278373169389826809610246),(1904,4027015210),(1905,10134601863),(1906,8671005655819697422504),(1907,59380809351247),(1908,563016477834666016),(1909,3689646080906901020678),(1910,15503646862),(1911,15503646735),(1912,113256207982670),(1913,129205165883414),(1914,1058470170803470504),(1915,8375646064413279936594),(1916,7158160958848662446218),(1917,126456051843095),(1918,1392655),(1919,75264192587205291147804856),(1920,12416532649),(1921,633900564712561804157841391796),(1922,9445854495652940890293),(1923,77380440028388891773452456),(1924,100617260572807),(1926,1058452577609777184),(1927,15369207841),(1928,544998784011919439),(1929,7969808679346279465096),(1932,102265051611192),(1933,15839617163),(1934,574473699432974590558946263174),(1935,126454307012641),(1936,13087506465),(1937,130304208863247),(1938,30226208005708121989464079),(1940,101167352135849),(1941,12215050386),(1942,127558852591799),(1943,15637749902),(1944,15637749775),(1945,126453501517895),(1946,128104446296086),(1947,11140333590),(1948,13356023943),(1949,8120623154),(1950,12013477943),(1951,136355750895803),(1952,8966158060200966676649),(1954,1116992773615460385),(1955,136351656640535),(1956,846779542068420700),(1957,1094477526070567053),(1958,68915671624572380950765718),(1960,129205704024239),(1962,8966158051953823932563),(1963,8634112156672665083962),(1964,66526963695648),(1965,601709890642776143012215996550),(1966,1094477526070411287),(1967,134698563887196),(1968,7718273083),(1969,7718125627),(1970,1035891143395065898),(1971,7859263322892843270280),(1972,128653061865498),(1974,1982565),(1975,1053921485360259122),(1977,544988887131619353),(1978,1116976278525599832),(1979,136349643374625),(1980,13892894855),(1981,102264782946336),(1982,133605830910135),(1983,127005875323022),(1984,999912930287337611),(1985,129207784562827),(1986,15772278923),(1988,13892722831)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577759 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x190e74581450c85 0x7c43b08e8b1345 0x1b9c5bb83250482 0x22c11088b70616) (w 0x8843738a6b119a 0x1a440ad86428e4f 0x1c9c03386bf012e 0x25c04986908c87)) (q (w 0x1dd652080188ebf 0x82c37387a7155d 0x56c3f085871cca 0x1f643cb87c91d16) (w 0x1afc3af86430f52 0xfcc23889d88f23 0x1f823c9c7a90746 0x1e4c1e1885f0982))) (q (q (w 0xde401281530c4e 0x1bf40c683f30316 0xe8c39587c70f2a 0x1e4406087a90fb2) (w 0x190c04586bf0ebe 0x26945088a608c87 0x1bf61398d910b72 0x298a321c6bd0c85)) (q (w 0xc8c078817515ce 0x6446d281d502b6 0xbdc2d184b08d7b 0x12dc7af8b628b47) (w 0x82c3a0840b0a0a 0x161c6db8e650a0e 0x15344c486f88e83 0x1cc30185070a22)))) (q (q (q (w 0x1d7e250862315ba 0xf6c1e789c510e9 0x141425b84d70c36 0x1d7c2e085d715e6) (w 0x1bc46e087410df6 0x30fc78781950dde 0x36943118db10942 0x8d21e7c1911b76)) (q (w 0x22645704235832a 0x33fc0a1811d0062 0xf3c62c8adb08ca 0x36ec78781911e42) (w 0x11966d88da5007e 0x33fc377c0310179 0xc467c475f807e 0x13bc3af80fb09ae))) (q (q (w 0x4dc374475f807e 0xf3c74581951e8a 0x4de6dd80911b82 0x1a6c5f48c051e3d) (w 0x3c4c7b38d270b6e 0x64409b811d11da 0x36c46d2803f1e1e 0x1bea3c8cdbb0122)) (q (w 0x2440c881950e82 0x4fa3c9cdbb1b82 0x27c409b8791023a 0x2bcc2138b530f26) (w 0x11943af85050816 0x3c8461f81f9007e 0x3c3c0c88db11b4a 0x2a04011413f9b76))))) (q (q (q (q (w 0x50a232cda50f26 0x1d7e4098565040a 0x1be2232c4650469 0x319c2838511132e) (w 0x1e4c09b82710236 0x119409f8195046a 0x30fc1e78e8b0cf2 0x6446d28db11b76)) (q (w 0x4fe19885f4826f 0x4fa11ac5550916 0x173c2f9413f8aaa 0x130433883310c6e) (w 0x1bd409f832f137e 0xeec0ca86e30dda 0x3a2c790891d1b82 0x36c4787813708fa))) (q (q (w 0x1aa09bc3cf1b76 0x32ea09bc137032a 0x2cdc30543cf9142 0x18fc03b446585ca) (w 0x1d2c218805101ce 0x131c388816b02d2 0x43c4c78a71063e 0x8ea028c1490312)) (q (w 0x1de412e80830416 0x19846938f230522 0x1b043198cb3079e 0x1eac71f808d0046) (w 0x1cbc3cc87630dc2 0x7407f810f00a2 0x29c44c781890116 0x13642cf81491332)))) (q (q (q (w 0x23c203bc3bb06aa 0xf3c43a86eb1056 0x22c36180231966 0x62c48180ff0dd2) (w 0x3b5a041c18912ae 0x19c2073c18d1eba 0x18d40b4c91906fe 0x39c0c3808f11d2)) (q (w 0x20c0a28bdd02a6 0x1bec1d188890192 0x1bb437a86f10e02 0x136409b80770dc6) (w 0x12ca03bc3bb06aa 0x131c0a48051073a 0x38d212ec6fb0fb6 0x1b843608ad30816))) (q (q (w 0x62448184b708e2 0x247c3e6879b096a 0x187c4e583a30292 0x5a60b488e88523) (w 0x189c0b484c51d59 0x39c0c3808f0c6a 0x5145ee814f02a6 0x1bdc38080831112)) (q (w 0xa4437186ed0dea 0x1de09b807704ba 0x52402883a10965 0x1eac37887a5098e) (w 0x1de26c813700ee 0x1440b583c10965 0x1462638149063e 0x20e15f80ff0311)))))) (q (q (q (q (q (w 0x227c50e40e784de 0x9bc110893703a2 0x4dc028416991ea 0x5a46478f0c82d7) (w 0x1dc09b814517ba 0x35bc693425d97fe 0x1b0c0118bcf1c7e 0x240c07f808b0dd2)) (q (w 0x9740c4818b12ae 0x1dc5ab813702d6 0x32cc32a425d89b2 0x2b7457a80231ade) (w 0x41c0c586c30116 0x4dc028818901fe 0x8a028c25d00ee 0x5145ee808b195a))) (q (q (w 0x1ba408b8189031a 0x5ae03b813702d6 0x1c0412ec9990ec5 0x2f720b5c13702d6) (w 0x5ac03b814502d2 0x884459881e82d3 0xb140b58077026e 0x5a409b80e70046)) (q (w 0x20ac19940e782d6 0x39c43a87790523 0x5a40b5813700a2 0x39e777818a80a3) (w 0x14447be8bdd026e 0x8a0b4c07700a2 0x1444553416b98ca 0x1c741a7880c86ab)))) (q (q (q (w 0x14445ab89b5052a 0xf06634853d03d2 0xf040398eb30ca9 0x31a40f485110c3e) (w 0xa5438a8cae80e7 0xd341a781210e3a 0x7a428880730bb6 0xd3465e407398d2)) (q (w 0xf3e28884d90bb6 0x14445ab81591979 0x34841e7853d02b3 0x2694623800b114a) (w 0xd5463481e900e6 0x144426c8b570046 0x14603b805102d2 0x63a039c1a10c19))) (q (q (w 0x90404581dd05e6 0x136a0b4c20b048a 0xe7a0d0c0230136 0x2bcc1a18f07039e) (w 0x187c78188e10bae 0xbce2148cb509b2 0x194579806f19d9 0xd56213833f076a)) (q (w 0x86407a84cb00c1 0x33f44808d2700ee 0x13cc277861f0bae 0x282a1e7c00b09ee) (w 0x394c0218c330bba 0x8c1228215112e 0x13cc65a8af309ee 0x1774619453d801e))))) (q (q (q (q (w 0x196c29e455585c6 0x18fe26c8b288a7b 0x3b9a33ccbe50d51 0x19bc3ae8763172e) (w 0x16ec283824b04ea 0x1bb622080910e3a 0x152a378c5b113a1 0x110437885bf0576)) (q (w 0x30241b88cef0236 0xe3c27b84f309b2 0x1bde73480228b7f 0x18fc2f085bf0ac2) (w 0x10ac1a482e115ba 0x16fe26c8eb7071e 0xa5415088e319d5 0xb841c785bf03a2))) (q (q (w 0x13cc27b8eb715ba 0x5040758f2a8b7f 0x158402882070286 0x182c5d684f70556) (w 0x18fc2df861f09e6 0x50462580228e2b 0x1e4627984f71952 0x1443c8804b18ad)) (q (w 0x25045d685bf09ee 0x1e4630f84f30e2a 0xa8409e802b0285 0x1c544a087910bc2) (w 0x13cc30f8c33175a 0x145a38ac63f09ee 0x8c55381f31906 0xb941718cb5000e)))) (q (q (q (w 0x19e23c8c4f30e2a 0x1e9e599879383ba 0x1e9c0518793048d 0x16fc3c8802309b2) (w 0x91a3c8c715058a 0x14ec01186ed1da2 0x10ac38e83cd0a22 0xb1426c838f0bfa)) (q (w 0xdc43c985488ddb 0x24423d3c4d9069a 0x334c3d383590f26 0x1e9e79c85488f27) (w 0x1e9c3dac1f30045 0x32d43c886ed0f26 0xb142df863f09e6 0x29ea376c71505c6))) (q (q (w 0x370c00282130882 0x136434d80231c06 0x32d469384d91dca 0xe34155479189e6) (w 0xb8c17286ed0f22 0x187c31f85bf0e2a 0x34940fd45bf89e6 0x91c0458bf88ddb)) (q (w 0x2fe238ac4d91cda 0x102c04583f71dea 0x1bb438a80228f23 0x24427b840b05ca) (w 0xaac47084670aaa 0x16fc30f84f30852 0x50c02185608aab 0x1552376c61f0c16))))))) (q (q (q (q (q (q (w 0x238423386ed05c2 0x13dc279861f0556 0x62155c5bf0852 0x17f44c08507170a) (w 0x155615584d90b82 0x3b842ce8d9d0ef1 0x1bb6122820b10ea 0x345c05880231ade)) (q (w 0x3740088ab90276 0x15342218dcd01c2 0x102c2aa860308d2 0x16fc65a84f709de) (w 0x187c27982ab1282 0x1a622aac2e105c6 0xcfc3cd8ef51526 0xd0c004800f0026))) (q (q (w 0x2ab455381ca8e2b 0x3bc28b853d0046 0xb8c38a83590aaa 0x6430f82ab1282) (w 0x109c2798cb50122 0x20fa077c5bf0852 0x10a477a8b531502 0x8a3c9c4d9084e)) (q (w 0x2d543c9853b1c26 0x1554233860301de 0xb84171871506b2 0x109c2148cb509b2) (w 0x250400c85bf0122 0x3be30f84f30556 0x250426c89bb16a9 0x50c058861f0556)))) (q (q (q (w 0x13cc61985e108ce 0x155627b85bf01de 0x2a2455c81770dd9 0x2e340dd8d2f01b2) (w 0x145c29e8abb14f2 0xfc05983710aaa 0x119c09e81430162 0x102c26c85e10696)) (q (w 0x10a465a84f709de 0x30cc15589410b7e 0x13cc077860b0a9a 0x2a4c3c742ab8c3e) (w 0x224c579880b0f36 0x30cc15581d50bba 0x13cc65a801901de 0x1e3a077c5bf0122))) (q (q (w 0x1e6c17982ab8e82 0x30cc2eb8af3067e 0x16fc0488cb509ee 0x13cc30f80ef19fa) (w 0x2bcc155879a8a7b 0x24427b84f30c3e 0x3b1c1e781648557 0x5dc0bf843d064a)) (q (w 0xaac2eb80f508d2 0x1441aa807f05e6 0x33f429e82e51a4e 0x136430f85bf01de) (w 0x13cc65a84f709de 0x187c48082e701df 0x2e3c70e42ab89e6 0x5921aac4f30c3e))))) (q (q (q (q (w 0x29940bd8ec700f6 0x3bc27b84ef06aa 0x13cc30f842911c2 0x5fa1aac05100fe) (w 0xd541928c0308b6 0x349c155805100fe 0x13bc30f85d71202 0xaae2798cb509ee)) (q (w 0x1e3c2fe85730d11 0x102c1558af31a9e 0xaae04884f3196a 0xc2eb89010099) (w 0x2d4c1fb806506b2 0x109c15582f3067e 0x13dc26c861f0852 0x13607784f3196a))) (q (q (w 0x1a2c38e42ab8c7e 0x180c480838f0556 0x5ea155c4f30c3e 0x1f65a9806f00fa) (w 0x1c8411882390afd 0x13bc26c805100fa 0x3c6c5a9407d89ee 0x136403e8891046e)) (q (w 0x8de192805080fb 0x8e626c821b1ab6 0x1f62eb80ef00f9 0x2f6c043800b01f1) (w 0x395a043c72107b2 0xbce0fe84d91da2 0x2d4c53783011a8d 0xd5627b84ef09b2)))) (q (q (q (w 0xf3e112815d1a59 0xf3c17980f906a9 0x13bc0778087064e 0x1f469384f700a2) (w 0x32d415585d7009a 0xf5c4e242f389e6 0xc9c1e78b5305e6 0x175c03e8051010e)) (q (w 0x13dc27784d90556 0x5da03ec04d01de 0x8a418082471da6 0x13bc27b808709b2) (w 0x13643d3836e8557 0x7240ad899e85e7 0xaac56180a505e6 0x14410181fd09b2))) (q (q (w 0xd241a680a7040a 0x5744e040a587b2 0x13bc1ec80a50016 0x2fe2052c05109ee) (w 0x10ac48882ab9bc2 0x28bc2eb8091014a 0x349c10281fd1202 0x32d420584d90c3e)) (q (w 0x1f402680ef09e6 0x3d2c5948720814b 0x13bc26c805105ce 0x73c02680ef09ee) (w 0x1aea052c0a5046e 0x3bbc58242f38ae6 0x1aec17980910d72 0x102c0e782e70122)))))) (q (q (q (q (q (w 0x1f603e804d01de 0x14419385d7010d 0x29403e8d271202 0x13dc277861f009a) (w 0x13607784f3196a 0x5aa03ec4d91aad 0x85c01140a589b2 0x29428b8ca702d7)) (q (w 0xb9c21583cd00fa 0x23bc2f0820511c2 0x3bc2798cb509b2 0x296026861f071a) (w 0x292179cbeb05cd 0x1c82052c4d91652 0x2a4c5e64349864a 0xd5626c8b550e62))) (q (q (w 0x1ee5a983f700f5 0xb9c0488e1d0f21 0x145c265822f039e 0x8c5418afc86df) (w 0x84c78c43cf89ee 0x252c470453d8046 0x3b1c18184670396 0x29940bd817f0696)) (q (w 0x17c11d853d0e42 0x13dc27783cf015a 0xb9c16284f3196a 0x109c2c88517039e) (w 0x187c1c680a506de 0x213a02fc0ef009a 0x1454011823b842e 0xb9c02f807b1dea)))) (q (q (q (w 0x3bc27b84d9039e 0xdc202fc0a5009a 0x136428a85491226 0x32f44b782aa80f7) (w 0xbcc10281fd00f6 0x294213809100be 0x136430f804d071a 0x3bc2798cb50816)) (q (w 0x17e549875c809b 0x2aec0ee82b10ec6 0x6428b8023154e 0x1ee26c809117c2) (w 0x2cc070803d0381 0x14ec29c8079015a 0x16e42dd817f02f2 0xf627b84ef00a2))) (q (q (w 0x5e469483091c09 0x2bcc234844301c2 0x238401e807b1016 0x32d427b84ef1126) (w 0xa6414781d5058a 0xb6c5f080a7052e 0xa6c301838f01de 0xf6279861f009a)) (q (w 0xe7c011853b1731 0x5fc0c9805100f6 0x136421588e107b2 0x75416284f709de) (w 0xb6c5f082970532 0xa6c301838f01de 0xf4279861f009a 0xc9c07c8060807b))))) (q (q (q (q (w 0x180475789bc809b 0x13cc01e860b175a 0xac464840a58c3e 0x7741008db10662) (w 0x288477e8241031a 0x39e2053cbe11246 0x1ec0a2833112ae 0x2ab432a829f0612)) (q (w 0x1ee26c8201137a 0x91c0458c2717f1 0x84c03d40f989b2 0x8c73180f9014e) (w 0x102c26c859d0b0a 0x2eb430380ef196a 0x13cc01e860b0a9a 0x1ee05280910c3e))) (q (q (w 0x2d541fb88911441 0x13645a3881b0442 0x14542ac853b0046 0x182c052807b0a2e) (w 0x187c279803d0c0e 0x1c8c168877280f7 0x27f4123853b1cc6 0x3dec2b0808b011e)) (q (w 0x2e4c64d8f35031a 0x3bc26c81070332 0x2442ce8585175a 0x13cc01e860b0a9a) (w 0x1912052c40b0c3e 0xbdc523805d04a2 0xc5c4fe815505f2 0x6405286cd0dc2)))) (q (q (q (w 0x182c2a68f6d0046 0x102c30f84f3007a 0x10aa03dc0ef00f6 0x3b52052c08500fe) (w 0x368429d8ecb15e6 0x8c4278241048a 0x2943908349045e 0x13bc26c85611a4e)) (q (w 0x182c0778cb509ee 0x181c2eb85d9175a 0x14430f84f3007a 0x3cc41f840a780f6) (w 0x1564048840b1e66 0x13cc01e860b014e 0x27f434c40ef8c3e 0x3c009879b1016))) (q (q (w 0x32d42058af30012 0x1ec2eb860b0a9a 0x187c279803d0c0e 0x3bc05381cf1126) (w 0x15fc7bf869a807b 0x5942dd806d04ea 0x29940bd84411d8e 0x13bc1ac83cd07b2)) (q (w 0x148c0288bff09ee 0x1ee01e85e30e3a 0x16ec13a82bb0411 0x2f6c0a080eb0882) (w 0x1ec1a6838f0092 0x144193808709e6 0x224c5c484ef09ee 0x12601e85e30e3a)))))))) (q (q (q (q (q (q (q (w 0x2f940aa8ca1031d 0x45c66086ab00f7 0x1aaa053c03d0d52 0xb7405340ef943e) (w 0x1c740438b890092 0x13dc27785e3064e 0x1aaa024c051007a 0x21e15f80ff0fde)) (q (w 0x330407740a784ca 0x2f6a077cca51a82 0xa6414b817f07b2 0x29e05380ee81f3) (w 0x3cc1c8802b0279 0x1a7a015c1d11692 0x29c01580ef8332 0x13cc277804901f2))) (q (q (w 0xae028803d09ee 0x1aec28889970d71 0x141c35f86c10e82 0x7542f1871d0122) (w 0x13dc279861f0056 0x13040b0402b807a 0x5542d589d704a2 0x1aac35685c3062e)) (q (w 0x10dc35f86a30d82 0x1e82024c03d0032 0x7640e981d706aa 0xae0158048814f) (w 0xaa024c4d9014d 0x19e2015c4d91652 0x29e35482cd1942 0x2a4c07cc7410031)))) (q (q (q (w 0x58627b84f30c3e 0x29e01e80a70d7d 0x53c483848108ed 0x63c1ae8363095a) (w 0x102c05383f107de 0x1ac435a803d0d7e 0x1aa408b86a309b2 0x6413787f6814f)) (q (w 0x41c16a8ba902cb 0x72c1c889f68327 0x5e40bf815b014a 0x278478440a5864a) (w 0x136405280eb0396 0x29c27b84f309de 0x1afa052c02b0432 0xf400c80a50b86))) (q (q (w 0x2943888098814b 0xf40ea81cf0e2a 0x2960488019086e 0x1a9418782bb1221) (w 0x7041128c710856 0x14545e08bbd023a 0x29444986bb073e 0x29c01584d91526)) (q (w 0x1b0400c80490122 0x28442208c02814b 0x86605089c30236 0x57423a84411a25) (w 0x144594821902b6 0x29c015803d09b2 0x64c34f40a5814a 0xf4053802b0d7e))))) (q (q (q (q (w 0x1fac57c402b814a 0x3994287868d0c66 0x2340478efd0416 0xe7a052c33b0372) (w 0x2fe41cd8e6312d6 0x24420584d907de 0x29604880a50327 0x187c2b987410fa9)) (q (w 0x24427b84f30816 0x398c2c280a48433 0x260410c8b73014b 0x167c01e84d90a9a) (w 0x167c26c80a48533 0xd846508534814b 0x8640528bf90f9e 0x29614c80910816))) (q (q (w 0x159410087870045 0xf426c80a51302 0x39c2052c02b0852 0x73c1198ef51dfa) (w 0x1364731839f03aa 0x1f6a10cc0910816 0x5546ee82f9062e 0x22841228f570416)) (q (w 0x26043c884370046 0x13640ea81cf1646 0x29400c8219007a 0x2d3c3e742998122) (w 0xe8c7b242ab96e6 0xb4465082aa85a3 0x6410c803d0326 0x1e1c6e842ab8122)))) (q (q (q (w 0xd405a889715c2 0x2034409856306e2 0x136410582ab1302 0xac214803d09ee) (w 0xaae10c80190092 0x20341ad8efd07e1 0x244214803d0816 0x3bf40c942d18056)) (q (w 0x12414c82ab05a2 0x169a024c0a50032 0x64e21b80a58b86 0x1dcc7be8f3b0eb9) (w 0x644d2824b12b2 0x1e3c3e08af30326 0xac01e87d90fb6 0x82c77e42998092))) (q (q (w 0x2442058b0516fa 0x12610c82990092 0x2b8c33f808d07dd 0x12d210cc36306ba) (w 0x2be214cc153074a 0x52403a42ab829e 0x13142c684b30796 0x18d431686710c72)) (q (w 0xaac48383ef011a 0x64288871f0f76 0xd8419a85070326 0x12ba03ac36306ba) (w 0xa6448386350506 0x144400c84370556 0x1d43e3872b0fa6 0xcd41b0835d06c6)))))) (q (q (q (q (q (w 0xa0e0aa8e2a80eb 0x1dc2168c03d0eee 0x144414182f381ee 0x141c16881930032) (w 0x224c2bf820b10ca 0xfc404580231ade 0x111403a83ed0736 0x124291834315e6)) (q (w 0x102c01e802b0122 0x46c5998b6e80eb 0xd0c77b896503e2 0x8c02485110032) (w 0x141c3bc8d110ec6 0x1242888019086e 0xb464f683ee8507 0x45c54f85eb0561))) (q (q (w 0x213c2a4876303ba 0x3a841c282211646 0x169c1c986e10506 0x141c2888019086e) (w 0xf403a80230fc2 0xa0e015804909b2 0x2d843ea8b590a61 0x141c03a82830693)) (q (w 0x1d626c803d0092 0x8dc141c3231711 0x2c8c2a481f51ba6 0x136476480511e82) (w 0xd0c0158429007a 0xdbe024869b0a2e 0x25e400b848b120d 0xe161ad837107da)))) (q (q (q (w 0x17c42fa848b1325 0xe142a4854d0b3a 0xaac1668be503ba 0x1f6439187bf0f1a) (w 0x111421481610eba 0x244291834315e6 0x1364205803d0056 0x58602480750d36)) (q (w 0x8c4388ab306e1 0x92c7b480f50ebe 0x1dcc18b815505ee 0x5841b780510e82) (w 0x10a427b84f30c3e 0x244291834315e6 0x145c26c803d0056 0xf602480750d36))) (q (q (w 0xaac2b4808d1721 0x2b4c1ae8363160a 0x1cbc3cc87db1656 0x141c03a803d0f96) (w 0x148c1a18af3088a 0x102c01580910092 0x95416380588057 0x1264338018807b)) (q (w 0x6203ac5111e09 0x9a400c416184ca 0x9a6135801884cb 0x62135c5d90031) (w 0x16dc00c436f8b72 0xe362dd8018870b 0x17821c7c5110031 0x20dc00c43918b3e))))) (q (q (q (q (w 0xe7e2cf85168727 0x9da1e5c5b10031 0x10f400c42778b3e 0xf3e2cf8442879b) (w 0x62137c26f0031 0x9cc00c43f78bae 0x9c6138801884e7 0x1452214c64d0031)) (q (w 0x167c477442b8b3e 0x110e4828018887b 0x62222c8810031 0x23cc00c446992f6) (w 0x13be4dc801888eb 0x62279c9df0031 0x23fc00c44f78ff6 0x14564d280188a23))) (q (q (w 0x6228bc9f30031 0x168400c45398e3a 0x155630880188a7b 0x25122b1ca330031) (w 0x27c400c45a18b3e 0x16de53480188b63 0x2bea2dcc59f13d1 0x298400c45bb8b3e)) (q (w 0x175e55b80188b7f 0x622ecc59f15b1 0x29fc00c45e19702 0x176e2ed80188c23) (w 0x62316c59f170d 0x24bc00c46399746 0x191640f80188c7f 0x62326c84d0031)))) (q (q (q (w 0x2ffc00c46799706 0x1a7e60180188d17 0x62351c9e70031 0x1cb400c46a594f6) (w 0x1ad64a180188d5b 0x62376c85b0031 0x311c00c4715935a 0x1c862cf8c6c8e3b)) (q (w 0x62396c73d0031 0x205400c473d98ce 0x1e1e61a80188e83 0x623c6ccf30031) (w 0x167c32f47919a66 0x1e4e2cf8c848cbf 0x623d0c59f1b11 0x35f400c47a79b26))) (q (q (w 0x1f162cf89aa8f87 0x623e8cd910031 0x37e400c47d79412 0x1f7e6e980188fbb) (w 0x623fdcdc90031 0x33c00c48159b42 0x16ce2d98018819f 0x6240fc59f15ad)) (q (w 0x349c00c482b91ea 0x20fe50c8018906f 0x62423ce450031 0x353c00c484d9a42) (w 0x3f62cf80fc90b7 0x62433ccd90031 0x106c00c473b8e76 0x21c62cf8ea08837))))))) (q (q (q (q (q (q (w 0x6243bce830031 0x16f400c4881957e 0x224e4e180188b7b 0x6244bcaa30031) (w 0x2d8c00c406980d2 0x67e2cf819e91b7 0x62470c98b0031 0x21b400c47e98fd2)) (q (w 0x286050801890db 0x301a471c59f1429 0x34fc00c48ef8b3e 0x23ce51d801891e3) (w 0x6247acf410031 0x3c1400c48a5914a 0x241679f801891ff 0x62488cec90031))) (q (q (w 0xe1c00c45798af2 0x24562cf8f6c870f 0x6248bc59f12c9 0x3d5400c49199eb6) (w 0x9e62cf8278923f 0x2dea491cf7d0031 0x31a400c459f8b3e 0x1bf637e8018925f)) (q (w 0x6249bccfd0031 0x4dc00c49439c7e 0x1de03b8018826f 0x621e0c3c10031) (w 0x14400c415982b2 0x1bc6378801880a3 0x6211bc2370031 0x1d400c42398472)))) (q (q (q (w 0x13fc05385048033 0x29e71d84fc80eb 0x2df227ec4a318e5 0x11f430449458a12) (w 0x258e284856a9297 0x1d4a4b2c7a30f4a 0x2d324b5c75d1cca 0x12e451a497b8a9e)) (q (w 0xccc27584e70626 0x1dac4a987689303 0xe342e085f2930f 0x262e2508be09313) (w 0x189c6168d8f0a15 0x2c5c18b862f0c8e 0x11c445685a70a5a 0x17bc3a787070eae))) (q (q (w 0x11f448582d30b86 0x292c522810f022a 0x2f84522452d88fa 0x11f429687610942) (w 0x15c523452d8ec6 0x189c0a9818b0c8f 0x13ac27383790bbe 0x263e522810f022a)) (q (w 0x17bc16985c51469 0x1d3c38387570bea 0x1d5423e88010ec2 0x11f4400859b0a5a) (w 0x1b2a400c52d0eaa 0xac62c49938332 0x654374499f9c6a 0x247451480a6934b))))) (q (q (q (q (w 0x26b60c880bc9357 0x37d448e8d0915e5 0x6443a8875907b2 0x13e468443d9934a) (w 0x2d24dacc4515e6 0xf660c889ad07b2 0x6444d289b51be9 0x1c224d6c7590ea2)) (q (w 0x239c48e49b58062 0x1c2406c8df511cf 0x50c4d287510eb2 0xf640c881390062) (w 0x26e400581249373 0xf640c881390062 0x26b403c80be9373 0x1cca4d6c191134a))) (q (q (w 0x3ac4d68709012e 0xf664d283d91372 0x26b607080df0719 0x6443a8875919a1) (w 0x37d24dccdf506a6 0x1d644dc89bb923a 0x2044dd49b98ea2 0x26943a887591372)) (q (w 0x26ee57980a69373 0x1bba4e0c0f502e2 0x3d843a646ef8322 0x1bbc384880f0dda) (w 0x204405384b702e6 0x270409d807915e6 0x6443ac8751134a 0x24cc0fe8c9c8ddf)))) (q (q (q (w 0x3644108179053e 0x64409d89a501ba 0x203c7718708901f 0x1bbc26880a7015a) (w 0x37d417a89c10276 0x1d443ac807900fe 0x26e41ec89a50322 0x5744da80b4815b)) (q (w 0x5fc06c8297064e 0xbd4268889902ee 0x26940c887510eb2 0xf6409780ad1bea) (w 0x1d646688df4816b 0x2d40c8812f8ea2 0x2b409740b5815a 0x64405a813b01ea))) (q (q (w 0x1c22056c9a51372 0x19c05aca11135a 0x2004518849902fe 0xbd443480a7026a) (w 0x1d6405880ab1bea 0x1144d281910ea2 0xba2055c0ad007e 0x361c39940b1852e)) (q (w 0x13e409e80d90e12 0x5b405881910176 0xbd40558043007e 0x1d4462280ad0322) (w 0x26ea055c759134a 0x11443480f5026a 0x2cc48e80a68163 0x2ce02288690102)))))) (q (q (q (q (q (w 0x2cc0bf80ab02ed 0x1d443ac88690162 0x2b402289a50322 0x37d2055c6a91bea) (w 0x2f2056c0ab09b2 0x38943a6412f8086 0x1d8409d83771686 0x12dc0b7886902e6)) (q (w 0x267c05482e51382 0x20403c89ab123a 0x1d3c3838757017e 0x10c3b180ad0c3e) (w 0x37d4055802b025e 0x1d643a88191134a 0x24744e0813a8153 0x2bbc39941358102))) (q (q (w 0x24da054c6a90152 0x14b444b413b8942 0x239c040817f1b66 0x1d64276891d0932) (w 0x37d405581910ea2 0x5be4d280f30d52 0xc5c0aa85a30719 0xc4384874d01ba)) (q (w 0xa3c14d807916ba 0x2c0c5a480bf017a 0x29c25b8869008a 0x1d443ac80f302de) (w 0x187c4d287630322 0x1aa40558df50056 0x126425080b480f3 0x29c0bf80670a5a)))) (q (q (q (w 0xfc058886902ee 0x1fc05f80bb008a 0x2a435480791266 0x1d640558df50056) (w 0x1e64d281910ea2 0x264a054c24b0719 0x10bc1c2407980f2 0x54c1e380c28157)) (q (w 0x49c083848f1206 0x1e43a787070eae 0x2f2c3eb40b18ec2 0xccc50f83110e9a) (w 0x50a05ac0790ea2 0x3244075804311ce 0x2f2c6e787d70e12 0x69c3a887591106))) (q (q (w 0x20ec4ac416f8056 0x2d4162816f0e9a 0xac03c87570e8a 0x2c436582ab0ec2) (w 0x69c26c87530ec6 0x24ac49940b58e66 0x1f5a0b7c7511282 0x1e1c05f8b0102e6)) (q (w 0x29240b78cdd008e 0xac0d380a710d2 0x9ac30587590ea2 0x3c720b7c0b50c06) (w 0x1d74736804715de 0x180c135816f01f2 0x21a426c87530ec6 0x1d643a881a7014e))))) (q (q (q (q (w 0x1d32023c02b016a 0x25c0b9882f0fae 0xe5c05e80bf0116 0x29c4348079008e) (w 0x1d643a8802b034e 0x29244228cb0808f 0x2044af875b124e 0x128424e88d917c2)) (q (w 0x1d443ac804708fa 0x13643a9802b034e 0xc62023c733016a 0x2d62dc85570856) (w 0x199c45e83111e91 0xe6c3a680b50ec2 0x21a426984af1b4e 0x10dc053875d096e))) (q (q (w 0x1d4c023852d1526 0x1d6426c802b0ec6 0x310a023c1a70ea2 0x2c436540b5834e) (w 0x11c0d382f5188a 0x2932023c7590ea2 0x287c3b140b19922 0x1aa20b7c74d00f2)) (q (w 0xa5e3118177808e 0x1d14487858d1115 0x1d84333854f1006 0x1d3c3838757052e) (w 0xba63b1875b00f2 0x9425680011159 0xfc41f780c502a6 0x1c1c0c6882f0316)))) (q (q (q (w 0x1d32012c0790e9e 0x15fc432820b1c56 0xe8c3ae8d6f0b26 0x61c52387630736) (w 0x3bac0c440c58116 0x940478733018a 0x109c3b187610e8a 0x102c35481a705ea)) (q (w 0x1d643a787070eae 0x963a980790ea2 0xc5c062cf490e99 0x12dc33388bd0622) (w 0xbd405387630ec2 0x14b43a88759034e 0x1aa4023861f004a 0x312023ca4f004b))) (q (q (w 0x12dc45e8e250622 0x6345f081a50842 0xddc1b584070116 0x1e43a787070eae) (w 0x199c3b082e909b2 0x11c0bb86230ec6 0xf1c46f4025804a 0x21a405381a50d96)) (q (w 0x188c3b18761004a 0x1d443ac804702ee 0x26c4e740258a5a 0x13e448e86a90e66) (w 0x11e0d287510eb2 0x12dc43483771c49 0x1aa40d28425014e 0x1d3c3838757008e))))))))) (q (q (q (q (q (q (q (q (w 0x1d843a687510eb2 0x36fc14b81770ec6 0x1d8c3a6831700f2 0x82c6514047852e) (w 0xc5c174c2f9018b 0xc641698c5a8633 0x1d5c045808f02de 0x1d843a6874f0e0e)) (q (w 0x11e0238753052e 0x4546168c7702dd 0x1d5c023818d0316 0x1d3403c874f0e0e) (w 0x11e3b182970ec2 0x23020b7c8c10cad 0x2c446484297871e 0x141c60a4319808e))) (q (q (w 0xe5e04b83e503e6 0x17a43a98e7d0b39 0x22bc04d89310b9a 0x1f5c18883190666) (w 0xa5c3ae8587072e 0x1d443a787070eae 0x188c3b0876300f2 0x11c0bb875b0d52)) (q (w 0x2f218cc733004a 0x1bf42058de9005a 0x23343ae869b13fa 0x1d8c3a88ca3193a) (w 0x1bf4227869a805b 0x62c3848393028a 0xb40458093012e 0xc64295854f0e66)))) (q (q (q (w 0x188c3b080790ea2 0x69c012804702ee 0x854611402d8d52 0x1c64418870c82ef) (w 0x6743c042158116 0xe5e06b86768633 0x169a054c5c10151 0x27921ecc43308a2)) (q (w 0x10dc4c643818702 0x82c53982ac884f 0x9544698e8f065a 0xd442928e5c855b) (w 0x1d4c4a9875486a3 0x8ec1cf443380f2 0x12664b984ae8477 0x9046138217073d))) (q (q (w 0x13e60f88aad048e 0x14b61a385650d11 0xd422d1c221073d 0x2ee435943518a46) (w 0x13e61a884f88b73 0x91c110839f184d 0x1ff43db45cd8482 0xb6c5e38d548bd3)) (q (w 0x26c21a8c35105be 0x3aa22d1ce2d0b46 0x10f2344cb2f1172 0x16aa21ec34f0aae) (w 0x10dc46989d70c26 0x161c4b1461384aa 0x1cce18b87cc8ddf 0x1ccc3b78a450c7d))))) (q (q (q (q (w 0xb140cc81070666 0x2fdc44386d708fa 0x14a42918add0c46 0x1cc428481928daf) (w 0x74c0ec8c950f82 0x14a431f852703ae 0x1b5c3e480230a46 0x74c0ec81d70f7a)) (q (w 0x14240c987cc9003 0x291c1cd857f0f82 0x1ef429382f90416 0x75c3b781550e66) (w 0x200448481d303b2 0x148c72a86d70f92 0x188c44345278a4a 0x74c0ec82c51a0e))) (q (q (w 0x12845fb46d783ae 0x2f92399c6231b32 0x1dbe29387590dae 0x1ef4297862d0be1) (w 0x10dc23d835b0a8e 0x75c0e9852303b2 0x14e40ee87c90a4a 0x45c1ab85290a46)) (q (w 0x149c3ac87330dae 0x153c08243578ede 0x149616689668a47 0x1cc2293ca3509d1) (w 0x75c1ab87af097a 0x24b20e9c1d303b2 0x1ebc3c1871b0a32 0x3a943e681d306ae)))) (q (q (q (w 0x4c08f41d386ae 0x67438c41d78012 0xd5e419809503b3 0x146606e85af023d) (w 0x2a1a294ca870045 0x146408e802312ba 0x146606e834101fe 0x136441c8a550169)) (q (w 0x36bc6d880ef0062 0x74c06e8341023e 0xbd41e78610816b 0x7e438c801509b2) (w 0x4740e08a79039a 0x14640c8819d016a 0x2d60e980dd0682 0x1c145e9869b0af1))) (q (q (w 0x32cc61181771502 0x22540e98023013a 0x136406e83cf0882 0x1a6c38e41f9816a) (w 0x7e420142bb8576 0x7e605a8023013a 0x1c443982bb0491 0x8c04e81f90762)) (q (w 0x7e606e83cf016a 0x8c05a80711845 0x2d605a81f91f02 0x3fc1ad842f08f5) (w 0x29a05ac0b503f3 0x3de215dc4250352 0x2d406e8125006e 0x2d66b587e0806f)))))) (q (q (q (q (q (w 0xaf21e7c09b0029 0x74c1ac4519858a 0x14be0e988fc86b3 0x24722a3c1d31019) (w 0x74c279462d83a6 0x460e9801089e7 0x1a006c1d30019 0x74c4f7400783a6)) (q (w 0x15560e985548daf 0x2ab2091c1d30245 0x74c5c5470583a6 0x1cce0e98b9e8e37) (w 0x31623acc1d31821 0x74c630476f83a6 0x1ebe0e98c448f07 0x33123e0c1d317a5))) (q (q (w 0x74c3fd47c983a6 0x1fee0e98de68f9b 0x394a400c1d310d1 0x74c505480d83a6) (w 0x20460e98836901f 0x39ca410c1d31099 0x74c20d483183a6 0x108e0e984228837)) (q (w 0x3aea33ec1d30cf9 0x74c5c6483783a6 0x1f9e0e987e69073 0x3bfa426c1d31e99) (w 0x74c17a486583a6 0x21a60e988d685eb 0x10721c3c1d3070d 0x74c03e441d83a6)))) (q (q (q (w 0x221e0e989aa80fb 0x4d2059c1d30165 0x74c5a5413583a6 0x222e42e866e83a7) (w 0x226c19984511819 0xb441f84899915e 0x2e4c177866e85a3 0x2e6a1f8c2cb17da)) (q (w 0xcdc70f48d79062 0xcec05248d98672 0xcd449e40a58672 0x2f142f048df8672) (w 0x23f62b1853891cf 0x282484cdd70651 0xcd423d80ff1bf6 0x237c3a78339066e))) (q (q (w 0x247446c8764923b 0xce419d85ac8ecb 0xc546b948d98eca 0x7741238736923b) (w 0xcd40c6808b0a6e 0x1e243bf819d0676 0x92c416492d81fe 0xcd43c4892d11b2)) (q (w 0x1e2646f874f0676 0xce419d824b0b59 0x3fc5cc433b8eca 0xcec496c85711b3) (w 0x1d3c0f8877f033a 0xcee3c4873711be 0x1dea39bc1f11891 0xcd431084d90e52))))) (q (q (q (q (w 0xcd619d8339066e 0x1e6219bc7c51ac1 0xcd43118795014a 0x1662052c33b0eca) (w 0x8f420343358f6a 0x14e41da86c90af6 0x2c8c1a6834f0b62 0x187c3118c1f0aca)) (q (w 0x2a242cc84f70402 0x188419cc335071e 0x1c742d983c08677 0x5621e0c38f0d4a) (w 0x2c4528b550032 0xcec26c841b0782 0x8041c78a890672 0x56619a859909ee))) (q (q (w 0x9c43e8839702f9 0x15d40de83df16ca 0x297419f83b51c9e 0x3a6a19cc9230ae2) (w 0x2da219dc441158e 0x5ee0bd817d034a 0x144440085570bc5 0x132419d838502f6)) (q (w 0x15e477a806500e2 0xce4007800b1186 0x8041c784d900a2 0x5640f8833509ee) (w 0xd3c27940658b32 0x155219cc9850aaa 0x1104032834f130a 0xce600580650672)))) (q (q (q (w 0x184219dc34d0b61 0x6ec113827103aa 0xe3c2b283471246 0x7c419a84f70402) (w 0x261419c859902b2 0x9c40dd439780ca 0x14e21a5c34b0a2a 0xe5c02483d10d92)) (q (w 0x19419c834b130a 0xe3c2cc833502b2 0xad443284f280cb 0xe3c1e88359141a) (w 0x188c4b7816e82b3 0x11040ac86a509e6 0xe241da800b0e3a 0xe1c396835906d6))) (q (q (w 0x19419e838f07a2 0x5be0be805082b3 0x18fc5f98e750c42 0x13241e685b308b6) (w 0x12431188f307ee 0xe3c0ac85110a2a 0x6ec1d885da82fb 0x73c5af85650076)) (q (w 0x12419e838f0b26 0xd3c03283d10e5a 0xcd60be838f02b2 0x164c12281cf1619) (w 0x2c13883b507f6 0xf443968049066a 0x56428a834f00ca 0x398a024c17d071e))))))) (q (q (q (q (q (q (w 0xeb41ac415982c6 0xc9a0bec33d06d6 0x176a14fc29f045e 0x2c4c1c284f30bf6) (w 0x2c5219ac065071e 0x1401d80390bfa 0xdc42ed82390cee 0x13ec40885391626)) (q (w 0xe3c31188ff12de 0x13ca11cc33500ca 0xd3411cc2391626 0x5640be81210d42) (w 0x145c032833d071e 0x1f040e98a5682b3 0x9c41348b0f17f6 0x13ec2348b6f0c46))) (q (q (w 0x13641fd836d07ea 0x158c28a85110242 0x1c40ac834f06a6 0x19419e838f0a2e) (w 0xd4c2d840718092 0x56602480710aea 0xd641ed83d70471 0x5640388065067a)) (q (w 0x1c42ba833a82fb 0x8f401141d38092 0x5f426c87e70473 0x15d4032833d03a6) (w 0x1960ac804900e2 0x5f60e885590bc5 0x150c0be882116bd 0x8cc0ac80650a72)))) (q (q (q (w 0x1261c7804900e2 0x283a032c9850889 0x1c611682291246 0x26142f186fd1875) (w 0x14e402480650882 0x3c0b189a080cb 0x25ba0acc4d900ca 0x5f654481f7108a)) (q (w 0x13c44008c791a75 0x248c14f805102f6 0x14bc311862102fa 0x1c742208295088a) (w 0x3c005806d00c6 0x18e0ac85390006 0x1b649181f10459 0xf840bdc80100a1))) (q (q (w 0x195c2ab81d386b2 0x73c11982310012 0x1b4015822900e2 0x7a43e642298092) (w 0x1a9418182fd0452 0xee438e8441088a 0x18c036806502b2 0x2ae43f4406d8092)) (q (w 0x8a63e8873b04e6 0x135a0e9c02b03a5 0x5be0b784f102ea 0x3540b7417581ae) (w 0x74c1a681750cee 0x8ac119823111a2 0x1c40f4823d0452 0x1b400280130fa2))))) (q (q (q (q (w 0x56403183b900ca 0x155c66e40638092 0x196009827106b2 0x1a643868155160d) (w 0x912036c6a503ea 0x13640758b031da2 0x134c009835909da 0x7dc1ac855719ba)) (q (w 0x1400980db04e2 0x11144b7809100da 0x12dc30f80490cee 0x1c618584d309da) (w 0x150409e8557078d 0x11ec5f2835b058a 0x3abc4008047022e 0x774031877500a2))) (q (q (w 0x36cc00280d71576 0xd04217844101ba 0x13b427884d90a22 0x234458180a281af) (w 0x134c400807100ca 0x2aec0be805100c6 0x1f4406a80db04e2 0x136400280130016)) (q (w 0x236c33b829500fa 0x144406b844512de 0x74a032c4ed0c3e 0x18c1188879141a) (w 0x1f411b830b192e 0x2aec4008cda80c7 0xec1c94071941a 0x2bb42ab87fb0a82)))) (q (q (q (w 0xa5426c807102f6 0x13b430f896f11b6 0x1c4583878e80e3 0x12dc3528063028a) (w 0x19dc14a84d90766 0x13b430f896f11b6 0x144406b84450122 0x21e2031c0650092)) (q (w 0x144400800f00da 0x194031892314fa 0x35c33b84450122 0x144425b84ed0092) (w 0x2340a9818a80c7 0x29142e089ae80cb 0x1f32036c5ab055e 0xb7c0cf40718506))) (q (q (w 0x260c36940d78ab2 0x5be0f5800682b3 0x18e40b788e70045 0x56c6eb871c82df) (w 0xc8c192816f04de 0x22c294416f8c8a 0x139c3f7876a82eb 0x5f60e78e5082f7)) (q (w 0xacc5f280531dbd 0x67e05289571346 0x182c282855d1001 0xb9430f80510942) (w 0x7ae0cc86ce83a7 0x2f840fbc95f17f9 0x211465881eb1cd2 0x13640778d9515de)))))) (q (q (q (q (q (w 0x8a6011847d1b5e 0x1e1c58587d71681 0xe6405f837502e6 0x200457788fb0aba) (w 0x141407781eb09a6 0x64401584d900a2 0x187c48083f703a2 0x5ce01182291b5e)) (q (w 0x296c0d083570145 0x8a60118b33048e 0x2400780bf0029 0xac28281d302e2) (w 0x22340a080d10452 0x182c1fb82070286 0x74430f89010852 0x5cc1728191039e))) (q (q (w 0x2f418c842281a3 0x136c41980430136 0x12840a1c0230322 0x3460b980d10936) (w 0x1e043dc87d71541 0x331c27341718622 0x7a471b8cb082e7 0xaf41378836840f)) (q (w 0x8a60e781d103ca 0x1d8a115c9a30ea1 0xc444d187550642 0xdbc3e885bf0b82) (w 0x8ae11583930392 0x11f4118c1730d65 0x8aa119c61f0c16 0x2b2c5998c2b0116)))) (q (q (q (w 0x1a6c1198201166e 0x8a406884db040e 0x1b5c1e98b7e8453 0x126c04d842306e6) (w 0x25a43cd422b8946 0x182c23e822b0f02 0x10c577809b166e 0x8c10382e50c3e)) (q (w 0x8c17280d10452 0x8ac118420789b6 0x7940f3881508fa 0x91c466860b03fe) (w 0xb94068861f166e 0x8c103878709b6 0x2e6c484891883cf 0x73c0e88f5115d6))) (q (q (w 0x1d343b38e6883ff 0x3440ff89a3105e 0x27404f808b040e 0x8c26d81e707fa) (w 0x32f407c878e83cf 0x74c26983430f36 0x24402881a50a0a 0x79c01584d90942)) (q (w 0x2f820e9c1cf0c3e 0x3cd40f3c0ff0582 0x187c0e784290c16 0xd845cc874283ff) (w 0x92c33b842f08f6 0x7f45f0802d055e 0x14404882c505be 0x264410c42078d36))))) (q (q (q (q (w 0x11e43dd87d507d2 0x8664af818d08ee 0x201c13889230099 0x73c0e880ff17c2) (w 0x170410c804d80a2 0x158c27a84ed0a72 0x165410381ff08fa 0x2440e980d10d36)) (q (w 0x86608388e8840f 0x1b82114c6db0f7e 0xe8c45d87cb0432 0x152210cc5950452) (w 0x187c16f81ed0fc6 0x141c10c41ed8ab2 0x219423e89390776 0x1564669809103fe))) (q (q (w 0x7f479b41ff89b2 0x7b45f081ff0433 0x13640e980d1040e 0x91c05e86a683db) (w 0x80c1cc8375006a 0x20042ae860b03fa 0x141426985931016 0x136401581cf0c3e)) (q (w 0x22c4668770806b 0x2440c687ef12be 0xd601a847d0046 0x13b424b83cb0099) (w 0x79c10084290c0a 0x3fc5f08e4705be 0x74c0e7861f006a 0x3440f6804900a2)))) (q (q (q (w 0xb7c21481e6806b 0x1360e7861f17c2 0x13479a82190c15 0x74c30f803509ea) (w 0x115c43f403581a2 0x5ca026c1890292 0x33943aa41738b72 0x1b4c08582ae83db)) (q (w 0x80e23e81ec83ff 0x81e068847d12d1 0x38f410cc24b0fed 0x1b4c165810b055e) (w 0x8ae65880228453 0xd410182070451 0x1b82101c0d103a6 0x80c103c7b90336))) (q (q (w 0xb02101c03503a6 0xb7c138811f1a92 0xd426d85af03a6 0x80c16f8f290406) (w 0x1e04637879a8407 0x74c06886f70d9e 0x1cbc4c04229806a 0x34d416580a50f96)) (q (w 0x1ee437087630ef2 0x8ce1658a1e8463 0xa0e36987550ed6 0xc8214fc23112d2) (w 0xa7c1418d4b062e 0x187c48085c10462 0x74c01a82068463 0x286c4c88e7a840f)))))))) (q (q (q (q (q (q (w 0x1b5436284e70642 0x187c48085c118de 0x74c10180a5097a 0x7fa103c20701a2) (w 0x1b4c3aa82cb0432 0x80c1148231040e 0x34606881d3006a 0xb343dc80b51399)) (q (w 0x2d6243896903da 0x2d20e9c643048d 0x141c62a40b581a2 0x29ac1058edb0ad6) (w 0x7fe3d98ccd03d2 0x12fc052832f0a4d 0xf441ac41c7838e 0x23341fe8c7c8407))) (q (q (w 0xe3c67d420795d6 0x224c491847502b6 0x19aa10cc11d0fba 0x1214029814f0042) (w 0x29140c6818908f6 0x31fa118c0a5086e 0x280445142838aa6 0xfcc25784b500a6)) (q (w 0x10dc2458481120e 0x340438f429f814a 0x2042172c1b30372 0xc863ef8323064a) (w 0x105c45c85211455 0x2cbc592837f0b0e 0x137403984e709d2 0x1ab2039c0a5097a)))) (q (q (q (w 0x1ad455c8311028a 0x12f411f8d4b04de 0x11f429e80d11022 0xcbe30f84dd164e) (w 0x10440328c530bbd 0xcd605284eb09ce 0x137c2ef837b15a5 0x2a4c3ea4339814a)) (q (w 0x1f3c1a6c7a30677 0x28bc100860086af 0x32cc3e0420185be 0x22c0118efd1142) (w 0xdce05289c886d7 0xe262158aeb0045 0x268a131c263181d 0x111c25743979d3e))) (q (q (w 0x11e41f484ea875b 0x4d605981348763 0x20021d9c61f0879 0x102c16843b5893e) (w 0x2f405980ba85a3 0xed420e40b3884a 0x13fc2688162817b 0x25e205ec0bd0a06)) (q (w 0x1314282837308fa 0x2f20b1c4b70982 0x2c0c40040bd834a 0x136452f43b58a0a) (w 0xf4e1cf854a8783 0x68c03f8423016d 0x29437240b78136 0xf5e05286328347))))) (q (q (q (q (w 0x27521edc0a50c69 0x2942c043df814a 0xfd6052885e87d3 0x189a1fdc0a50ce1) (w 0x294315441b814a 0x10a60528a02883b 0x26fa21ec0a51455 0x2944fc4447814a)) (q (w 0x116e05287ea88af 0x290a107c0a5041d 0x2945df4469814a 0x13260528c0a8937) (w 0x30b226bc0a518a5 0x29412f44f3814a 0x55e052815684bf 0x389227ac0a51a79))) (q (q (w 0x29468144f7814a 0x14160528caa89f7 0x19b2061c0a50185 0x29473d4511814a) (w 0x149e0528e7c8a2f 0x18f210ec0a50439 0x29451a4529814a 0xa1605282848a5f)) (q (w 0x13922a0c0a50bd9 0x29430b44e5814a 0x605280008a87 0x337a266c0a50999) (w 0x2942ef4553814a 0x157605288f68aab 0x20aa052c0a5131d 0x2a4157416f82de)))) (q (q (q (w 0x188c09d40a98be6 0x108626c84208277 0x2d02130c61f04c1 0x65c10e456383a2) (w 0x8760838ef2832f 0x36c2005c00b0d79 0x6446dd8da510d2 0x15ee66083328aeb)) (q (w 0x160601182e11ac9 0x166639787cb0a09 0x1ee22d5c1f11731 0x2a1401145b1833a) (w 0x83e1078b7c8b67 0xb6c2dcc80914a9 0x8a2dfc53d09de 0x5bc13782bf10ee))) (q (q (w 0x1a6c10c87de8bb7 0x1844398821b045e 0x176c17082d905ba 0x66409b86e102de) (w 0x8a10cc26f0f36 0x7c4496421b919a 0x1784011869b04de 0x22cc183422f8ef2)) (q (w 0x9bc01182210bb7 0x8be11782c50ef2 0x3fc43b8cf51055 0x177e011826f057e) (w 0xb7c39882130bb5 0x177c162822f05b6 0x864011826f05da 0xde41e180cc8433)))))) (q (q (q (q (w 0x8be1d8818c819b 0x34ea1d8c0091255 0x177e03f81a71c9a 0x178636089590d55) (w 0x1784015861f0761 0xb0c147824b05d6 0x16840e780511756 0xec600280310066)) (q (w 0xec417085df0bc1 0x92c0148ce30056 0x1445d582c3051e 0x1401880330b42) (w 0xec657780228053 0xa3c01488110bc2 0x2eac16185a10496 0xa600280330062))) (q (q (w 0xa60148a830045 0x2562019c9590dc1 0x131425745df8496 0x173401145e186e6) (w 0x17360fa802909b2 0xa40fa8a5b08e9 0x2e920fac0230b9a 0x1736014802303de)) (q (w 0x3fc161824b1edd 0xb0a2f6c1ef190e 0x3fc04b8cb30e36 0x7bc0488c870bda) (w 0x1a6c49183570046 0xa42e681f509b2 0x206c21588f08b9b 0x8c0f785cd15d2)))) (q (q (q (w 0xc26c802903ea 0x1aac21686c08053 0x23b41758ac30416 0x92c0f78c83000e) (w 0x26145d582c302c2 0x25c01881ef0052 0xc40f785a0800f 0x7bc4318005000e)) (q (w 0x8c003c1ef048e 0x7be283882c8063 0x307c28388a70491 0x7bc39e41f58446) (w 0x1a2c0fa8b6f04e2 0x269c2e080aa83df 0xaa40c440ab9006 0x106c317424985ee))) (q (q (w 0x10b612586ac85d7 0x6f22d0c2211511 0x227438645cd902a 0x6f419e854b03ba) (w 0x37f43a845ed8382 0x6f419e81c10bda 0x8b43c882268bdb 0x7042f685cd1c92)) (w 0x89e0de833f067a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,143617366974359995321851920390),(3,1058469619772547207),(5,842272645986779169),(6,98967590600843),(8,98967590600851),(10,80274013634694),(12,9445854491254625575026),(17,174),(18,1013409982253522998),(20,123710024900743),(21,15101321425),(22,123707273224246),(24,129207717257351),(25,83566843543576),(26,1121520017240039538),(27,14161666199),(30,34760528474057167243518007),(32,6752269527285920596103),(35,1013412182954844214),(36,129208120254578),(38,8264843990132806909974),(40,123710024679538),(44,3911160136578470674482),(47,8633895950355446489142),(48,66497856892333821558685842),(49,8523413699279623790706),(50,5301862411),(52,999901933895303246),(53,17248256028),(54,77380439451844015353643030),(56,562081301574764766021884788850),(57,1053925884077949025),(58,77379554481080113971855504),(59,1053966022829375602),(60,12214255649),(61,32439351566358),(62,8523409194577598709928),(65,828762948695752730),(67,6863017558368649871392),(68,85767141728284),(72,15101321294),(76,1116978477884399644),(80,842273745968218226),(82,34760307099632877814693920),(83,1013430876934635680),(84,63473070155292609173970966),(85,8338473319550704877647),(86,932345188691918881),(87,41210814433556603670356409465697288326),(88,581888342461598778251086610486),(89,557135586747643543626013876366),(90,554664541929669896426704609312),(91,4300383403906098837871393928061073),(92,7674750842310646415500),(94,77379554490082366229553305),(97,247614606291296053058332704778),(98,1163307),(100,4966318099),(102,2028471242300673572443619741220870),(103,68727127629853),(104,136904164319346),(107,77380439974317105855406195),(113,14563295287),(114,127008760848519),(115,127005874192410),(119,10201727009),(123,66527366496326),(124,633893310161182108149462425679),(125,534854175943384603354314457224),(126,4300316548191251917415692178186355),(128,563016481593188412),(129,999913480377688135),(130,66528238960673),(136,8486502192334641946826),(140,1324114369298489394),(144,1062978719843991756),(145,98968060395688),(151,7674606730971398152334),(153,999912929011925025),(154,557131656484337686070839877773),(155,10469916705),(157,1121520014421336178),(159,66526359658529),(161,8265145764298357940257),(165,3959767069),(171,1823990286959992838),(172,8264825944945488822298),(176,100617462112370),(177,2854801674105321992193322337098140765189718026),(178,842273743283093529),(180,788162374074195990),(181,15772000427),(183,842273747042017394),(184,67706745768906410875945021),(185,1008889889079173152),(186,873778601320824847),(187,113811198943371),(189,8264979065136010756118),(190,1058472368484507821),(201,68727597850722),(203,450413293010698269),(205,794649),(207,34456525929048354161082374),(208,123160268775567),(209,1824024376250146892),(215,4543804506496269513908288044007562),(216,80273610948643),(221,873790146729820294),(222,873792345753075846),(223,873796743799586950),(224,124804368777350),(227,307039356467311360111699984418),(228,873791246241448070),(229,873793445264703622),(230,873797843311214726),(233,1116995523670491256),(235,13087473815),(236,1008886590141939745),(237,107214464712872),(240,161631833481222),(241,161635054706694),(243,101166211072023),(245,13087473697),(246,1008906377995141152),(247,41210834688728200620287774047098167366),(250,8670757922652933644358),(251,8486186869433567551510),(252,14161600663),(253,1035927981128999046),(255,70730683852146784356081760),(256,9445854480806312337577),(257,8670987644720930898090),(259,1058470172212813999),(263,32342381592346035103023110),(264,163834346430474),(266,8264979094826516562054),(268,102816619135090),(269,15772115086),(270,129205165883417),(275,8523233525602546958470),(276,1121518915044057202),(277,136904701427881),(279,436897547668422678),(280,34760380886603672611717142),(281,562982392705581081),(282,8120770593),(283,8302039239802601447538),(284,11476983951),(285,8523418179786285359219),(287,77380439906731219701162016),(289,11409866894),(292,2213875032562933694490),(301,11289668611578937106450),(302,100063879888925),(303,34456525915544701768908806),(304,9187482954240879911051),(305,6863017558367844589683),(306,102816485367922),(308,99517816004722),(309,136905640812658),(311,102816619585650),(312,100617327632498),(313,102816350888050),(314,837769598330101906),(315,819754100241612915),(316,1103484175300837491),(321,544999333499256905),(322,16617216149372794319487489291206238234),(324,66526963687456),(328,824191721117319194),(331,1058472918575865970),(332,5503574027),(335,2454456318477317125394549623111686),(337,75264635128894884081246356),(341,647187),(342,52895744001403356337938458),(347,141303955554337),(348,12550758539),(349,8302025743848468324497),(360,63170063802024917978988558),(363,9150125523854927757336),(370,15435685923),(372,78069352587290),(373,3689583020615439302662),(376,563008783468060731),(377,8486340009964115378234),(378,75263934305749616066535569),(396,15033983009),(397,563013182521401423),(400,58639802157844183668277362),(407,4766918433429628449810533602500640),(410,247617327555184481319606550551),(411,74961924229784845294100595),(412,117269752556264099083395151),(413,1035891143395295311),(418,68725986951200),(420,1117019165250519138),(421,68312167945452498931728498),(422,1035941171711271014),(424,9187518993483393589420),(426,68010305411922267739152463),(427,1053968770467258470),(428,116561924391106),(436,12027736546106405347334),(437,102816619593743),(439,134155586650226),(440,113263121064070),(441,247613398214215838445227622410),(442,126457663250566),(446,7248355399),(448,56631426162761),(450,134155586912370),(451,8671010165468115255410),(452,1058472369826783347),(454,134154512908402),(455,129208120270962),(456,134704402956403),(457,7158178972145177116786),(458,455612715245090992391564951686),(459,1058448728513765408),(463,15705333875),(469,262473514573395310948597170186),(470,50583508262986),(472,11342585991),(473,9187519002831322947699),(474,348486532645937953429330463913031580680337),(475,8633995072431021236365),(476,128656686538890),(478,58830449418317),(480,9445746396615620690065),(483,136351656902713),(485,134705409581170),(486,117112149532786),(487,7637740256724490731654),(488,129207784546474),(489,1053969319686619251),(490,9445746397715736666272),(491,1823976541990764550),(492,63228496027733),(493,1841990940500246534),(494,102815948292238),(495,1841990941439803402),(498,1117019716348928135),(500,1824012830304206920),(504,3959873561),(506,1747451636638908488),(507,136905641074802),(509,1837523629186318408),(518,53331616178208),(525,1751918947952836614),(526,1769933346462318598),(527,7637875372410832822414),(528,8302025738900263403673),(529,954878033860771985),(531,12027795106096774496328),(532,123615616890470482393096210),(533,15436898419),(534,4612199479366469967898),(537,1008919578443186230),(541,284756435243629658348332335110),(542,2535598340524258100406781188079688),(543,563003285909757984),(544,14228807826),(545,1017928977057505394),(546,1117016966630621298),(547,37783396425433544525316130),(551,1058448728716075162),(555,4612176956971091918882),(556,7859263338288086687922),(557,222653386547206),(558,9445854488505175679176),(559,136355885293748),(560,4543715367559849150847873566507144),(562,77380439906758712660009102),(564,307045703955143722258691358792),(569,1035941176207409234),(570,842273746773524594),(588,2028468766722863386124013109657606),(589,37783396497500485217320994),(594,1049461873043996824),(609,68726456705101),(612,15053106169082507141192),(613,12684992654),(614,309515236545774019425289347098),(618,554661217604986372478236524689),(619,1751930493898776586),(626,170160293181962032263581980713076035567622),(631,1121511768218574962),(633,1751932692922064902),(634,307045703955139225257006268448),(635,37783396425433544525307938),(636,69823066965560902775275635),(637,247606143921320280989641162770),(638,75263048690874751508447377),(640,9187518983037966016687),(642,247605841542210358848725794822),(645,194620672491619),(646,194621209362531),(647,194621209395299),(648,30226687643574785756725320),(649,8375664078813198925959),(650,124259109585010),(651,1837523630058840140),(652,100617260679225),(657,66528238952481),(658,66526963490848),(659,1837523629186359375),(660,2877845207782632013830),(662,136352529449062),(663,3689785710090689871906),(668,134155586928754),(670,9445854480806043885682),(672,2535600817008504383525471132262434),(673,37783396465968688608329760),(675,1117019716349132998),(681,37782621648672199597858850),(682,1747451637511462984),(686,3689727158896883564578),(687,136355080093864),(688,128108541313192),(689,1053967119858131113),(690,136355079848104),(696,8670987639222433071242),(697,58830784954447),(698,9445665317526529343521),(700,1017914133247574130),(701,1116992772810178592),(702,8670987641972487217325),(704,136904701304985),(712,15906717900),(713,15906472108),(714,15704121379),(716,37478877371569774841118726),(719,8264659307362907324438),(720,581901642269031610896916766854),(721,8523328109992760893555),(722,97863179329587),(725,1040432130980839446),(727,13893034119),(728,15033401377),(729,127005942538390),(730,932341341542989959),(731,1121520564580032626),(732,119311173091511),(733,77380439969814055983833203),(734,8338923720201010036850),(735,1153058406086910066),(739,309521281802277600145097261090),(741,8191291231258517585946),(744,13724918087124272185396),(745,13724936101522781667380),(746,112434676557185976996888658),(747,1117016964818419826),(748,79172958330995),(749,842270998262120480),(751,12013510715),(752,20771215883098388175329235176622538762),(753,136355885252788),(755,13893066891),(756,136354475212893),(768,1121499123901980838),(774,123155503128600),(776,1117016964482875506),(777,563013179299782682),(778,9150639005135713271863),(788,8486502186836680622214),(790,1013429226861772953),(791,213311967100962),(792,34458075469069042502090770),(795,224856839192610),(797,373842204747317262),(800,10220333918252827754502),(801,1116995523670302840),(802,846779546565165170),(803,63223663550475),(804,3187015),(805,222108060123170),(806,842274297670320242),(807,162184676409378),(810,134702188298408),(813,9731956875),(814,3186995),(815,1035894442466934840),(817,36272091640008663909163026),(818,14160691222),(819,9150404784419448447030),(820,80273610948709),(823,3758546994),(825,3285347),(827,124258908258418),(828,74962034734607802572284018),(829,262466865186225991416331493382),(830,75263934238195623400808593),(831,30226207992195121533763590),(835,1035908187906162790),(836,8634085116383270240345),(837,16644595826),(840,1116972981198831736),(844,1053922586415644778),(845,15705358563),(846,136355885326525),(847,1098993770350174322),(849,1121511768487010418),(854,6567603902872358977562),(859,8486502187386772472008),(867,684627416971264024),(875,1121515617918664857),(878,1117006518786801784),(883,74961887160650264221007992),(886,134150553231474),(887,563013182521401386),(888,74055303674590706443673714),(894,1117016964952383602),(897,1117019716349010086),(898,98967791960232),(900,819735405792378934),(902,837749804301860922),(904,8389279773),(906,1121520564311597170),(908,1008886590141939808),(909,842273747646120104),(910,124256760512626),(912,77380439969814055916724339),(914,999913480378728519),(915,9150643509288452178040),(916,45085278945350),(918,1058472919582457970),(920,98967590600828),(921,6899906535768945041562),(922,58639839069354977142194310),(923,127005875363855),(924,927841585306673206),(925,124257364779122),(927,100059652210717),(928,828762947018973298),(930,68727597342752),(931,56630151036942),(933,68725651185696),(940,75263934301253165546471581),(943,74961997971732838896312468),(951,77379554490089513055101073),(954,842266599142613106),(961,75263934305757314929655965),(963,9187537021625127215218),(966,8338757084265414074482),(969,6863017558368448749683),(976,1035941171711115286),(979,9150602976892342558834),(983,77379554490075216920912017),(986,15503515783),(990,1035926881885814886),(992,98967590625448),(993,74960300722629581623836786),(996,828762948831117480),(998,6936818041063652671602),(1000,124255217016946),(1003,58639839069350577887559794),(1007,58639839069354975934070898),(1010,6980165667),(1014,1117019166458323040),(1015,3959685142),(1016,1116994970223124502),(1017,1103488573884522677),(1018,8670969627573977735313),(1019,102816283033625),(1020,123157785346075),(1021,842272097640358027),(1022,136347495702621),(1023,13892706439),(1024,1013431425616593053),(1025,66528238952536),(1026,126456320278555),(1029,15839617219),(1030,1121498023584948377),(1031,810744151738220686),(1032,98967590600818),(1033,16644907145),(1034,107214867447922),(1035,123708951314577),(1036,8670987650768714457258),(1037,1058448728514674830),(1038,828762948495417479),(1039,1117005965138223182),(1040,9187496478782919082098),(1041,3959873568),(1042,6510043191),(1043,63225878478903),(1044,828762948696744083),(1045,842273747041992818),(1047,3959685134),(1048,851283145655648413),(1049,15033565217),(1050,1044962120431952007),(1051,8633913996644156039340),(1052,98967590600871),(1053,4206308038458818846738),(1054,66524144877606),(1055,71031550085839608140054642),(1056,129758144094347),(1057,53330005139470),(1058,119310837670022),(1059,9187478463285770469490),(1060,8523229028602338467990),(1061,80273610948732),(1062,6899906538517992513686),(1063,127005875364010),(1064,11408769050),(1065,100065961238662),(1066,96218878427275),(1067,1040432131183337622),(1068,1117015865104736310),(1069,16376160370),(1070,1117015865104793657),(1072,1269899),(1074,9187523507529656582328),(1075,616552779366268206736076750962),(1077,127005875363982),(1078,56524034345510701504708722),(1079,126457260597382),(1080,8670811983992417558643),(1081,1040432130981970062),(1082,12483526717),(1084,15503745190),(1085,66527366266918),(1086,8634112177563386011744),(1087,123155772080155),(1088,1058473471284396146),(1089,102816082436235),(1090,113812004266123),(1091,37388756627786494192676697659893981320),(1092,68726658080847),(1093,9150593966938469621810),(1094,534854176828936409132123234440),(1095,15033663581),(1096,129206173802669),(1097,846779546565034098),(1098,123159598211216),(1099,115461405974642),(1100,309521281802273096545536852000),(1101,68726658138172),(1102,63225878470694),(1103,102816753819802),(1104,102816082665614),(1108,1117021357562339383),(1109,134698563895356),(1110,563016481592983602),(1111,68727262240828),(1112,247613398214211335395356106770),(1113,12684034080),(1114,136349642858551),(1115,102816485294234),(1116,68727262240860),(1117,68726658187338),(1118,563016481593065532),(1119,1117005969499996217),(1120,129207784399023),(1121,129207784136843),(1122,106664037671058),(1123,129207784038539),(1124,66527366414392),(1125,96218408665131),(1126,129205167054990),(1127,136352528539703),(1128,103915594293390),(1129,517946946456313882),(1130,927808051544481870),(1131,1058448728514691229),(1132,96218408738848),(1133,134155587002482),(1134,103366643785875),(1136,6567603902870211239962),(1137,6899902032168378056819),(1138,100617461899411),(1141,9596829725),(1142,100616656593031),(1143,70730646958599258543751206),(1144,842273745229897842),(1145,1121520566325100658),(1146,8523287577596651708530),(1148,9445746397714729664668),(1150,134155586969714),(1152,1153058410180837545),(1153,2147696665),(1154,136352529604722),(1155,247613398214211335395356065798),(1157,563016481593032760),(1158,68725986967626),(1159,563016481660305512),(1160,7600959387707767185522),(1161,15503335559),(1162,942181),(1163,6863013050369298194547),(1164,581890458266250536891381235826),(1165,32989040082969),(1166,3959832605),(1167,8523220017003292156018),(1168,3959685145),(1169,124257364795506),(1170,32437740740630),(1171,62871522074282909435568268),(1172,999913480378343563),(1173,5192853994423806839576566682558609),(1175,8671010159418250674290),(1176,15089999661078417784864),(1178,59380540907593),(1179,9445854480805909438578),(1181,6174621755),(1182,5503500343),(1183,9445854496202360815783),(1184,9445854489054595588249),(1185,824258247879999602),(1186,517972787932553258),(1187,3758546976),(1188,544988886527975456),(1189,1121530463204606041),(1190,63228831531087),(1191,1103484725190959258),(1192,66527366488120),(1193,53332220174368),(1194,59380608016463),(1195,3691249690),(1196,8389091378),(1197,32439351377949),(1199,56630755057686),(1200,1121523315976560841),(1201,517973337956999210),(1202,70730646877534465519370282),(1204,68725987016736),(1205,8634004068082114805802),(1206,53332488609824),(1208,13892706443),(1209,247613398214211334845600251910),(1210,43432454307847),(1211,68726725247035),(1212,5906153527),(1213,544998784011919398),(1214,134702725243034),(1215,563016481659912248),(1218,16711950558),(1219,8265069188805604884512),(1220,7748434218219788238904),(1221,1121520016837492759),(1224,8389558349),(1226,16644833502),(1227,66527366496335),(1228,3691249693),(1229,56523075042764573104979992),(1230,3959832618),(1233,3691249678),(1235,56630755082319),(1236,463924642386665479),(1240,1040455772629491847),(1241,9445854496201421283481),(1243,12550774955),(1246,128108541313191),(1251,30226208014716970780082191),(1253,68726658031645),(1254,544988887131815968),(1257,633900564749437275705580118194),(1259,7718273050),(1260,58830046773327),(1261,124806583189619),(1262,7718273053),(1265,8389550109),(1269,48383813828615),(1274,134697892724818),(1277,112434676561689027271131220),(1278,68726658236496),(1279,1040432130579177622),(1280,51132592922694),(1282,222108463186019),(1283,58830449516621),(1286,127008761258150),(1288,136355885252797),(1291,846779546028187787),(1293,1842040973782655010),(1295,68723436617760),(1297,563016481727365219),(1298,4206308040108220506130),(1299,450391852064268298),(1302,842273747780214938),(1303,9445854489604351516841),(1310,265743168031686678),(1311,63229099892762),(1314,7718240278),(1315,7718125594),(1316,127005338247303),(1317,7718240326),(1321,8191286724913870004363),(1322,14564352146),(1323,1044962122311000233),(1324,8634076139426088599690),(1333,127005338452137),(1334,103366643761299),(1336,2147721230),(1337,96218677100583),(1338,8634112177563385987146),(1344,129204361502859),(1345,100617059156103),(1346,1040432681274695830),(1348,8523413684433464967302),(1349,77380440032889740876775592),(1350,7785570354),(1351,129204025663563),(1352,517946396499173414),(1353,68727195131983),(1354,8634076139426088837262),(1355,563016481593163832),(1356,75264635128894884081279129),(1357,8191286714466965872779),(1358,123159127916625),(1359,5906251831),(1362,127007485976711),(1363,127008761045127),(1364,53331616153614),(1368,873801694353678509),(1369,824256600088977543),(1370,66528238952504),(1372,102816283992218),(1373,1040455772562309254),(1376,544759209186050273497125691537),(1378,127008760971335),(1380,842269349196808334),(1382,833266548525547670),(1383,1008908581582118970),(1384,4206317070949995151394),(1385,58829241442374),(1386,579425459811472533093126094982),(1390,1121530462734835865),(1391,8634112154473641828406),(1393,30226208005707572233650182),(1394,101716571005070),(1396,8670987641421523443850),(1397,1058470170803527855),(1399,96218610016391),(1400,788223404620783751),(1402,1121496924475826326),(1403,873799495061987494),(1406,52896887902249042893193350),(1407,1053944579131539622),(1409,65289410557456870878118033),(1410,58829241442318),(1411,58830046748698),(1412,136355079987368),(1413,1121523315976298665),(1416,127005338443918),(1420,4787193422950786419182440184782988),(1421,1013423729169260689),(1422,517972787932479526),(1423,1116994972370542650),(1424,1116992773347287094),(1425,136355079921832),(1427,136354475475033),(1428,117112015798416),(1429,128651182596171),(1430,9445854480806043885734),(1432,66524144648207),(1433,11745411211),(1434,14563565590),(1438,102816485187731),(1439,9445777924010491969625),(1442,896308694488260742),(1443,1103511113872875695),(1444,65288783476248604570755208),(1448,224308023345251),(1450,1058459174210732200),(1452,126457662636103),(1453,77380440032864450968412310),(1456,136354877898857),(1459,3689592037711708176390),(1462,9445854489602136907926),(1463,1058452574858985606),(1465,1117021365884239977),(1466,14899159137),(1468,8671005664617467854987),(1474,7785570402),(1476,124806650757288),(1481,213017),(1482,7718240281),(1483,61057653792573688533327926),(1484,96218407763990),(1490,102816082665638),(1492,66528171204630),(1494,1153058407831904440),(1495,8634112167667781189682),(1496,113811198910599),(1497,63228831457335),(1498,7181254691),(1501,1040432681274720431),(1505,517946396499173398),(1508,810742502202212376),(1510,1053941280395296874),(1511,824254950418882710),(1512,846779546028318867),(1514,927840490828922958),(1515,1008919573410086987),(1516,1008905284121591904),(1518,12483526683),(1519,102264782405655),(1520,12215058455),(1522,3758546982),(1524,15772000271),(1528,136349106462770),(1530,222109201014823),(1532,1053968762011246606),(1536,9150287690829002063899),(1538,56630218186766),(1543,6863017558368784269427),(1545,9150625516330419536014),(1547,9150625516331694743727),(1548,13623853115),(1551,129207784300683),(1552,96218878451851),(1554,129206509232267),(1555,1040455772562309263),(1559,3758546959),(1560,30790016778262),(1561,1121530462734844057),(1563,68726658187306),(1564,6510051384),(1575,616562149832799962598647005329),(1578,8523413698179038044326),(1583,6509797398),(1589,34458075478080090450346026),(1594,128104312660038),(1596,9445854489053589069977),(1597,517972787932512298),(1600,66528238952509),(1603,63228831457302),(1606,66524480462880),(1607,1116992773615460380),(1609,127558852329543),(1611,130304678666394),(1612,8523413688831578595462),(1614,1360014),(1615,1163303),(1616,319503),(1617,1392782),(1618,100065222066202),(1623,1058470171071865002),(1624,1121523314097250473),(1625,100617059377294),(1627,53332488445984),(1628,1062978718568767627),(1630,1058470171072102572),(1632,136351656837177),(1633,7158165463545855164550),(1635,9664471133),(1636,846779545692635279),(1637,15772115115),(1638,128657893728352),(1639,128652524773451),(1641,15571148995),(1642,633900563716221425554539389082),(1643,53331481591834),(1645,10470252679),(1649,12483518599),(1651,102266795638811),(1652,30790016745487),(1656,8264983604474263158880),(1659,1040455772562309267),(1666,1053955570891857998),(1670,1035930174178779194),(1671,75263491412736369298186390),(1672,63228495749175),(1674,128649974784093),(1675,66497783078335928956305556),(1676,8523413620653266714646),(1677,113811735830663),(1678,63228093333537),(1679,7181320203),(1681,9150620990736599302200),(1685,102262903144462),(1687,7158165463548002771082),(1688,136351925075995),(1690,83571206004825),(1691,128656685768782),(1692,1053955568677011516),(1696,12483264539),(1700,12282306727),(1701,837753100084912186),(1704,1035911485299933273),(1708,1053925883809448025),(1710,1058448729051619497),(1711,7158178974346951868550),(1712,9150625516330956480680),(1713,1117015865373171770),(1714,127005942538415),(1715,8671005664617468125323),(1716,116008678514822),(1719,129204361732238),(1722,9150593965844059193433),(1723,468430992672759831),(1724,66524144877590),(1725,16644816993),(1727,8671005664617467879563),(1728,1053955574985621596),(1730,6510157856),(1733,7718191139),(1734,63229100089394),(1738,113259898847265),(1739,927825094242934862),(1741,68726657990698),(1743,1116994972370288697),(1745,113262180548635),(1746,10470162465),(1747,6174687291),(1748,1013412181545558074),(1749,123159127375905),(1750,128657893703713),(1751,15033630753),(1752,10470228001),(1753,14228807835),(1754,1392806),(1755,68726658187343),(1757,15033663521),(1758,124802959237199),(1760,10469998625),(1761,1035927981598785704),(1762,1116992773616238712),(1763,113260167585870),(1765,62569069307998211073687698),(1767,7158178969947429101702),(1770,123157785034785),(1771,1022419930287661190),(1772,8264983604474263158817),(1773,1053955569079664682),(1774,58829375660091),(1775,8707705472140105195665),(1777,53331616120846),(1778,7600900817820719300686),(1780,7158178969948368552070),(1782,8670879544034477555811),(1785,136354475212833),(1787,106665245892778),(1790,127008761233591),(1791,282280554242631612774928891936),(1792,927837741647003782),(1794,102265050628118),(1799,127006613635255),(1805,32437740740622),(1806,15503646890),(1808,66800826230511226116513928),(1809,34458075482583139919085586),(1812,11207639095),(1814,1040445325121503367),(1825,58639802162356030840946826),(1828,1040455772025577647),(1829,824258249557745814),(1836,113263389532307),(1837,136349911810075),(1839,7718092822),(1840,1008906382290452540),(1842,59380809195562),(1843,873799495061987497),(1845,15503532199),(1846,71032878332474961285210280),(1847,8486524694388450672815),(1851,8634004068082584567834),(1856,3959881757),(1858,128653330301021),(1859,128653330300961),(1860,1116994974383554617),(1863,517946396431958042),(1866,1747451635095265314),(1867,1058470171138973835),(1868,32439284269081),(1870,927843784329928762),(1873,1053965471932448782),(1875,1035907085038641174),(1877,68725986779168),(1879,15503646887),(1881,1058470171071865005),(1882,127005875388566),(1883,1121523865665069209),(1884,15503655095),(1886,122059683815566),(1887,66497856892329422908178465),(1888,8117288054694178029595),(1889,128656485195914),(1894,12282290311),(1895,100617260548231),(1899,100066027372558),(1900,102815948390415),(1901,1053965471932219434),(1908,563016477834666016),(1910,15503646862),(1911,15503646735),(1912,113256207982670),(1914,1058470170803470504),(1915,8375646064413279936594),(1916,7158160958848662446218),(1917,126456051843095),(1918,1392655),(1920,12416532649),(1928,544998784011919439),(1938,30226208005708121989464079),(1942,127558852591799),(1943,15637749902),(1946,128104446296086),(1949,8120623154),(1950,12013477943),(1955,136351656640535),(1956,846779542068420700),(1960,129205704024239),(1963,8634112156672665083962),(1964,66526963695648),(1967,134698563887196),(1969,7718125627),(1971,7859263322892843270280),(1972,128653061865498),(1977,544988887131619353),(1978,1116976278525599832),(1979,136349643374625),(1980,13892894855),(1981,102264782946336),(1985,129207784562827),(1986,15772278923),(1988,13892722831)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577759 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7040de833d1bf9 0x173625b89d6845b 0x399420584030ef9 0xcfc19e858713fa) (w 0x152c2a6823d0d32 0x82c2d08a8919a6 0x89c0de833d0382 0x3992113c84b045a)) (q (w 0x344482423d8b0e 0x1c320edc21303b6 0x92c14a81db133a 0x7041058677070a) (w 0x76e01181bd0682 0x6f40ed83cf1d79 0xe160de877d0046 0x8c3be809b0d5d))) (q (q (w 0x54c1ed43cf837a 0x12ec28b8115021e 0x13a4275818d0316 0x136420587190632) (w 0x6c41e784090806 0x1df419f833d0cd2 0x13844eb43cf837a 0x13860c28183148a)) (q (w 0x26f410b880d0c15 0x175428482470f1e 0x12143cb83e90d2a 0x3d6425c84bb08fa) (w 0x1384274834509d6 0x1c6421b819b0d9e 0x100c30f84d90816 0xe141e7808b0812)))) (q (q (q (w 0xcf41a386690efa 0x89c34381bd067e 0xc5c3cd43858046 0x1c340aa83cf85f2) (w 0x25143c782210973 0xe1401181bd0416 0x11ea270c2270d0e 0x257c1e2837f0cfe)) (q (w 0x1a64732857306c2 0x61c0aa87671ea2 0x6f433481b10416 0x23c11386870046) (w 0x19da0d8c385011a 0x21b438682fb0496 0x6c40c481170ea2 0x6f41a081c10416))) (q (q (w 0x4940a041b189c2 0x10c0fe88cf0942 0x91c0ee81fb0562 0xc640c8870903d6) (w 0x5061e7870c8087 0x21b47a889450d31 0xe1410580430282 0x6f401182270d0e)) (q (w 0x6c40c281830d5e 0x1332021c08b037a 0xe8c3a34141863e 0x8c0218f510d32) (w 0x89c3438385037a 0x10e10581bd0972 0x30e20d8c8491509 0x6f627384e9050a))))) (q (q (q (q (w 0xb020fdc1451571 0x23c00041fd959a 0x89e032818d0fde 0xa1628e851f12a9) (w 0x5140aa8a2d0eed 0x35e30f80d6870b 0xd96047836507e5 0x841bd841b0aa9)) (q (w 0x53c25583ed07de 0x328415943c580ca 0x12441fa43cf84aa 0xcd603284d7066a) (w 0xe3207ac0f506b1 0xe32134c26904d6 0x8a147c29b051e 0x131c04c43ef954a))) (q (q (w 0x1c0225cc5e5117a 0x6fc30840998132 0xc5c36044c78382 0x13860ce87b0899b) (w 0x232228ecf2f1645 0x65437545a18662 0x17b630a87e08bab 0x17ee469832d1785)) (q (w 0xfca2fec1950131 0x113c0114617999e 0x9de13b830c8c4f 0x131a090c5850241) (w 0x3d9c220430d839a 0x53c0c444c78322 0x7c0108b1c8c57 0xb6c3f986068c67)))) (q (q (q (w 0x352c12581fa8c6b 0x137c65b8a8d13ae 0x1b4a26fc6d309c6 0x11bc21444e389d2) (w 0x2b9459f4639821e 0x63479a80230116 0x34d4369463d8c3e 0x9861308d5e8c7f)) (q (w 0x2f2455c81450961 0x187c303890105b6 0x1b3c26d85af04c2 0x1fec4cd8ab88caf) (w 0x26f430046699792 0x19a406b8a2f05be 0x1b0c3f98391069e 0x352c13086570e22))) (q (q (w 0x11f430f85af1b4e 0x1b4c25e86cf164e 0x35e26d84370c7e 0x181c480889f05cd) (w 0xb9e593847d0c3e 0x170427184df1791 0x352c0a282e7129e 0x6240a486c30fde)) (q (w 0x2f8431f86d3097a 0x21c40d744df81ae 0x1a242c98cb90046 0x119c1a985c109b6) (w 0xb9c4a7839108c6 0x6240a281490d86 0x12f45f087ef1a96 0x73c06b86d30c7e)))))) (q (q (q (q (q (w 0x1ca06bc60d09be 0x227c66a4073865e 0xf7440841af8c3e 0x6340a2808b035e) (w 0x1cc5f08189009a 0x12f423e8eab1a96 0x35c068863f0da6 0x18d2026c60d164e)) (q (w 0x1f3401140738c3e 0x6be244804c81af 0x2e4a173c9210099 0x9840fdcbd903f6) (w 0x1dac26d85af00e6 0x134593847d05ce 0x632197c1af0f02 0x1fda1a9c10706d6))) (q (q (w 0xe463aa836b8596 0x42c3b583cf0319 0xabc125839088cf 0x119c3aa82cb0216) (w 0x6bc026832f0eaa 0xcbc083863c865f 0x1daa197cdaf009a 0x7ea173c1af05ce)) (q (w 0x11f430f853d04de 0xcbc06881af009a 0xdaa0fdc2e7164e 0xf721b5c75504ca) (w 0x268c1c8c1450116 0xdac5ec815982b2 0x34417381fb0eaa 0x6bc197804d164e)))) (q (q (q (w 0x6241c8818c809b 0x1366d7804c835f 0x5540fdc3170521 0xcbe7bd8b1f05cf) (w 0x2c841e38be11785 0x3002197cb1f065e 0x1cac1c2814f044e 0x240c08387e10f52)) (q (w 0xa9413d84d9091e 0x454000436b809a 0x194000ca8d044e 0x1b8436885c30556) (w 0xa941b586c50dbe 0xbb4026827b09b2 0xf1c674432f865e 0x2c845f0818d17c2))) (q (q (w 0x7ec5f0432f865e 0x3dec1b5c7ef02aa 0x1d140004385963e 0x1b442e182ab00ca) (w 0xd4c36286df0dc2 0xbb419784d9054a 0x12ba000c04d070a 0xfac0d3832f82c6)) (q (w 0x1cac6e286bf0556 0x28121c8c7e10f52 0x116c0c98c871526 0x123c36286e10da2) (w 0x14c23580210722 0x2f840c681891cbe 0x187c48a80011642 0x602684d90056))))) (q (q (q (q (w 0x8c0f882e505d5 0x6346d18053011e 0x1cc06089151206 0xafc07f81d7023e) (w 0xb6c59686070caa 0x187c0e881d504f6 0xa400084d908fa 0x2fa45aa411f809a)) (q (w 0x1fbc54987731966 0x1364011818d0116 0x136448181071b46 0x75e08f804d1ef6) (w 0x2ae21c8c1af06a9 0xe445ea877d04c2 0x13644818107028a 0x47c0eb82010052))) (q (q (w 0x134000847d0c3e 0x1cc1308668823f 0x1b0c17386cd0402 0x1b3c37084370e22) (w 0x11f430f8029023e 0x1782039c001009a 0xaac23d870b120e 0x240c02984371d32)) (q (w 0x368c023818d011e 0x245426c89031c0a 0x12340268be11ef6 0x181a023c0730906) (w 0x47e30f889f12fa 0x1eac5ac822b0721 0x1f3a0ebc35b09b2 0x2a4c011821d1962)))) (q (q (q (w 0x11ec1ad8391190e 0x11ec0eb8091086e 0x240c0a2811f086e 0x2f84000847d008e) (w 0x1b6a000c04d00e6 0x1b340458023119a 0x1b2c411818d1526 0x2f8400086e10da2)) (q (w 0x602684d900e6 0x10dc15583630931 0x4a43d4872b1cbe 0x2c7a023c48f0906) (w 0x369c2e183111e92 0x1b7c37088bd086e 0x29c25b84d9008e 0x245423e802b0322))) (q (q (w 0x2023c001009a 0xecc1c440738332 0x1b3436d839b1002 0x369c54984af0d86) (w 0x1b8436884370e22 0x136402380730d9e 0x40c880a7096e 0x623e804d0056)) (q (w 0x1446eb8a2d06a5 0x3992023c0291246 0x1f6410583f50b16 0x23c1cb8efd0836) (w 0x18ac0c681530046 0xe140238b210312 0x1f1c3d4872b020e 0x123c24684830fc2))))))) (q (q (q (q (q (q (w 0x11e000804d09b2 0x187c3bc80f90ee5 0x11f427887ef00e7 0x1fbc6d48e0481f3) (w 0x11f402480f9014e 0x149c1f640f98056 0x23c1b0890707b6 0x1c2c3b6877102a6)) (q (w 0x1fbc0c4862b031a 0x1234083809101f2 0x3e602680010906 0x1444088dd71571) (w 0xa429e826f1246 0x47a094c0350c3e 0x6bc0c48811028a 0x75e01a8107035f))) (q (q (w 0x3e210ec24b0b49 0x13423e804703ae 0x17ac2a040478002 0x1443ef83110666) (w 0x1b1436a80010052 0x120424586e10d9e 0x13402386df070a 0x67c0ee8b9881f3)) (q (w 0x2f844d1808f0046 0xe1417680f91642 0x136402386d10002 0xdac36640f9809a) (w 0x6ba023c0470dc2 0xd4023812917c2 0x4026847d01f2 0x1efc4ba8ae2808f)))) (q (q (q (w 0x36dc0aa893b1b4e 0x18c6c0850700e6 0x29c25b84d90092 0x66402340f98056) (w 0x75e10e847a835f 0x369c571846d12e9 0x1a7a1a9c1551276 0x375c34e80a11ad2)) (q (w 0xa449180510fbe 0xd4c58f86cf0002 0x136436886df0916 0x12dc0d786d50d8a) (w 0x1340158191014e 0x35621b5c04708fa 0x402480631b7a 0x11f40158191014e))) (q (q (w 0x11c26c86d10dc2 0x178a1c2c04d035e 0x1a6c1c68023168e 0x134415784450496) (w 0x2c7c0008051078e 0x1b54362848b06a6 0xac0c880a7096e 0x11ec2178b2108fa)) (q (w 0x1b441c28d5106c2 0x2f8402386df09b2 0xdae02681af06d6 0xd4c36183771001) (w 0x29c25b8001019e 0x11f401580470322 0x1b8436786c50daa 0x1340d784d90da2))))) (q (q (q (q (w 0x18c6de86da819f 0x11c0c880a70092 0x1b44370847d0056 0x1340d7800109b2) (w 0x204411b8ab0808f 0x11ec21786a30046 0x2f8402386d906c2 0xd406786cd0252)) (q (w 0x6bc36786d106d6 0x11f402684d90002 0x17d42cd859e8003 0x47ba82d5020e) (w 0x13602980c2808f 0x8a023cdaf008d 0x41c3f840c38e4e 0xdc2e0869e819f))) (q (q (w 0x1ff405083110c36 0x16bc6eb87df0fc2 0x317c37f80cf1246 0x3dcc3cb84db020e) (w 0x592067c0470002 0xf94011412985aa 0x12c40848156835f 0x174c218845108ee)) (q (w 0x1daa084c28b062e 0x192c34b81090252 0x17cc199828b0c6e 0x1eb438b80470002) (w 0x36bc06787b705aa 0x42604d88cc819f 0x2a2094c3970045 0xb3c08581578cca)))) (q (q (q (w 0x40cd87b70eaa 0x55a023c0cf008e 0xc943e640cf8002 0x3dd2038c0710517) (w 0xd4e08380011752 0x1ea43e9810712bd 0x1d4c4af875a86d7 0x3434048438589b2)) (q (w 0x47bd8479143e 0x22cc41f438985aa 0xb5402880290712 0x12400083850092) (w 0x1a2c024836b020e 0x402384d906a6 0xb3c08580ce870b 0xe141a9804906d6))) (q (q (w 0x33e02384d90002 0x33a085c1f71b29 0x2a4c3d440cf8332 0x383a0fbc7d90fc2) (w 0x1dda167c7610d16 0xb3c1628a1f02ca 0x1dda0b2c7e10ec2 0xabc119824b0fee)) (q (w 0xd4c7bb8165116a 0x41c26c836b0fc2 0x19020b2c001008e 0x114c21780e90d3e) (w 0x11e423b801b051a 0x14c2e0812d0256 0x6342f987ef0c56 0x6e03b81670312)))))) (q (q (q (q (q (w 0xb5400d81570059 0xd4c03b800102ca 0x59200dc0cf008e 0xd6c796407785aa) (w 0x33e2fa854d08f2 0x1dc067815700f1 0xd4c26c801b0216 0x6e000804702ca)) (q (w 0x287c18887df17bd 0x6a023cbe10666 0x25a4370401b820e 0x33e00d80778002) (w 0x3a636286d50c5d 0x106c0278ecd0d8d 0x79c15f827101d2 0x1b7c36282c505a6))) (q (q (w 0x4540878be101fe 0x183406740e98036 0x122085c01b0da6 0x4ae4af86d9148a) (w 0x1b642d982c50be5 0x1b7c000894d0b86 0x11a096c01b0dc2 0x11e00d86cf01d2)) (q (w 0x2b8c1ed8b510701 0x1d1c60283a501d3 0x1b644d38047030a 0xa4096804900a2) (w 0x3fc5f0810f022a 0x136437086d10256 0x1b1436a80010216 0x8a023c01b0ace)))) (q (q (q (w 0x294525410b852e 0x4ae0008968814b 0x1b6c26c8a930da1 0x4aa096c01b008e) (w 0x1b8409686d30c1a 0x1434107412b8036 0x194064895f0fde 0x282096c3a313d6)) (q (w 0xa417386cd1b9e 0x8c09680ff17c2 0x1944f583db0d1e 0x14436883a30192) (w 0x406786d309b2 0x4ac36d86cf0d8a 0x286023801b0dc2 0x1a7c1c685df0d99))) (q (q (w 0x17cc19688ae819f 0x1b6c05086e10002 0x4b6023801b0dbe 0x92c36583c7055d) (w 0x11dc217838d019e 0x6c370812b0002 0x12d2067c12d0b82 0x33c0c081850c76)) (q (w 0x183426c8d950746 0x6c02386db0142 0x1e7c38980cc8037 0x8411784e709d6) (w 0x11dc0c4818d00a6 0x45ca404788f2 0x33630f85be8143 0x16e427740cf8036))))) (q (q (q (q (w 0x187c03e83510a7a 0x274a095c4d90452 0x1f24135871502c2 0x142096c61f06a2) (w 0x12a40bd4165805a 0x2ae20bdc18908ee 0x6240a2817b04de 0x8a400080cf1022)) (q (w 0x69c57e40cf8036 0x22c77780231d4e 0x40c4818d1b46 0x334408802909b2) (w 0xc82146c01b0452 0xa414689230686 0x6c11480cf00a2 0x257c023879c819f))) (q (q (w 0x1e8c11787b08453 0x41c06742298452 0x129430240cf8142 0x51408f889f08aa) (w 0x187c0bd86a31206 0x6c13581070002 0xb2c12f82ae845f 0x244029808f07e2)) (q (w 0x5940838189031a 0x28413d822f051b 0x5643aa422f819e 0x20440bd80cf0336) (w 0x28408380d1045e 0x1320acc0010036 0x6340e281c30592 0x41c000828d0312)))) (q (q (q (w 0x284067815902ca 0x2e640ee82b0809b 0x2bac1fe88cc8143 0x41e0108528819f) (w 0xde421386490aa9 0x56627384eb1496 0x3fc0f38c7516d9 0xb6c000861f12be)) (q (w 0x13b475f417b8036 0x9a41c686070526 0x10bc351828f112e 0x4b41358be108ee) (w 0x344000861f00fa 0x1f66d784d90036 0x1fc053849d124d 0x1360cc804c825b))) (q (q (w 0x15540cdcd1f0835 0x62c02d87468387 0x10444d3843b011a 0x139c27581151402) (w 0x1b4a0e2c36112be 0x1de026860d00ee 0x1b34011826110ad 0x3fc5f0802905ce)) (q (w 0x1b84367801b148a 0x1364368894d0db2 0x79e02680770002 0x12d452584c112e5) (w 0x43c08a81811a3a 0x421b8a4503ce 0x1b4437086c50daa 0x79e026807709b2)))))))) (q (q (q (q (q (q (q (w 0xf6c347850d1b6d 0x4064806513d6 0xe8c29586e10d8a 0x1b440f380490db6) (w 0x8be026807709b2 0x1f40968dbd00c5 0x1b6c117819101de 0x1b44370802b0092)) (q (w 0x79c01a805109b2 0x1f600d8077009a 0x92c09684b70d59 0xc5c019819101de) (w 0x2f24366815505ce 0x2f84014817b0642 0x1f436c836112be 0x40f38051006a))) (q (q (w 0x1b8401586cf0036 0x13403b84d90da2 0x6e2d580228003 0x3bdc12383ff1c91) (w 0x7c421b801b01fe 0x6dc68c401b8046 0x233433a839f083a 0x358c1bd802106d2)) (q (w 0x11ec315808b00a6 0x45c4d189571046 0x14ac011801b10b2 0x6e26d843707c6) (w 0xce4d1885d185d 0x3fc4ff81b109f1 0xd600080230b56 0x11c026c1170865)))) (q (q (q (w 0xcc3aa4077806a 0x6c01a80770067 0xffc11d8e48806b 0x6c442b82470246) (w 0x401181f113fe 0x24540ac803280ef 0xf8c52280ff00ee 0x6e00d852b006a)) (q (w 0xd600d85810001 0x78c03bc3d70ca5 0x47c564880e80fb 0xacc0db8230823f) (w 0x624673824703ba 0x47c3fc818d0116 0x6240c681450116 0x250401a852b0046))) (q (q (w 0x400d861f08fa 0x62a096c4db07c6 0x5ee66b8a470cf6 0x61c67380b11dad) (w 0x43c2b3817b028a 0x2c608b8707022a 0x145c2aa83a1095d 0x1d7468f83db0836)) (q (w 0x1c1c3aa84850162 0x11b408b810f022a 0x136c1f18915025a 0x8c30f847d1282) (w 0x2c601a801b0002 0x1dac1dd86d7023d 0xd741e78cb10876 0x1e743aa835b06c6))))) (q (q (q (q (w 0x14c38b87ad0f02 0x11e423b81450116 0x8c0c4818d008e 0x2c401a801b0002) (w 0x6e0588035009a 0x291408b81590ea9 0x2c400d83e3122a 0xf200dc52b006a)) (q (w 0x325c6ef40358656 0x11e04d886a807b 0x7741ad881b07a5 0x2f945e1847b1ac6) (w 0x2b442e8117153e 0x8c04d819d008e 0x136c21b88330002 0x1fe417d404d8036))) (q (q (w 0x1804105824b1baa 0x7c44398bbb033a 0x2c6000802305c2 0x375408f85a31bb1) (w 0x1b423e82551282 0x2c40568117153e 0x26c6dd861f009a 0x10dc41980010046)) (q (w 0x3be200dc01b09b6 0x7c443c80011666 0x1d3408b8a44809b 0xff446840ad9ac6) (w 0xb8428040b19122 0x1ea42928752825b 0x95408b806c830f 0x1b621b861f0ec6)))) (q (q (q (w 0x10dc03684bd1b4d 0xcfc021858280db 0x78e00481b18026 0x79e00082dd0f25) (w 0x203a117c2171031 0x33c0f38ef507fa 0x3a5c0f180011df2 0x98641188588477)) (q (w 0x43c08a870702f5 0x9840aa8a45022e 0x8ec1f18567015a 0x6c21584db045e) (w 0x54c29440ad8046 0x624315818d06ce 0x1c2c3a6811708f6 0x1b2130c4370ee2))) (q (q (w 0x10ac26d822f0476 0xf8c13080230036 0x10ac26d822f0476 0x1b605680230036) (w 0x1b43b588230ea9 0x10ac26d822f0476 0x136c06780230036 0x1b600d842b0046)) (q (w 0x1f64725824b1b19 0x8c0f384871aea 0x45420d40ad8002 0x31d459640cf821e) (w 0x4170861f0c16 0x11ac4fa89b284d3 0xa36000861f08fa 0x145c087811507b5)))))) (q (q (q (q (q (w 0xa4e0ac823119ae 0x121c05680ff0fe1 0x203c0088214815b 0x32da006c023001a) (w 0x14247ab82159a2a 0x9a623e8269051a 0x1b72146cd1f0525 0x8a10fc691043e)) (q (w 0x22c08f42b191b2 0x47e0c4818d028a 0xafe38f8efb0461 0x106c63d83a107e9) (w 0x347c10586330c56 0x1cac08b89a3086e 0x245442c86dd0fb2 0x1c1c0e1875c8593))) (q (q (w 0x2fd20e1ca9f021e 0x254440183d907d2 0xb3e284897b0832 0xa321a8c3470ac1) (w 0x10dc3e7877102aa 0x9a4056428d8e3e 0x341f18915051a 0x8c68d81e70036)) (q (w 0x3452056c4db00da 0x7745ad85e912f6 0x3fc72581fd052a 0xb640568a4509ce) (w 0x79c68d861f001a 0x245414680010046 0x6c03684db07c6 0x43c08a819a801b)))) (q (q (q (w 0x1cac21b8cb70aaa 0x121c6b187f10fb2 0x11bc3f740ad890a 0x77429985351eae) (w 0xb843058c0f0a9a 0x430f847d015a 0x136c1f18915051a 0x340ea801b00da)) (q (w 0xb3c39180a4801b 0x245427384eb0786 0x17041258a8c815b 0x66e1708b5b15ea) (w 0x139c07f80ad0ffa 0x187c146800d148a 0x24541f180010046 0x3600d806d09b6))) (q (q (w 0x121c10f8201023d 0x3fc08d8a4508fa 0x8c68d861f109a 0x16ec30041fd8002) (w 0x187c24386dd05c2 0x80610981d50002 0x564056819b0db9 0x84c1008a4501fe)) (q (w 0xf8c48a800d03fa 0x4011861f09b6 0x303a006c06d0036 0xb8415e8605052a) (w 0x14c43db81dd0a9a 0x187c1b08f11163a 0xb8430040ad8002 0x3c4458e87b703ba))))) (q (q (q (q (w 0xac4161419b86c2 0x1fb4170893e83fb 0x17040fe81dd11de 0x10dc6c685a70496) (w 0x343d987b110fa 0x1b400d80010c3e 0x1d744128772801b 0x347c38380ce83fb)) (q (w 0x344465b87ef0aaa 0x142448a843704c2 0x136c1f181fd057e 0x361400d806d001a) (w 0x21f4688876a819f 0x1b400d80cf0eaa 0x22c23240cf801a 0x187c08b89a3023e))) (q (q (w 0x35dc08f41fd8002 0x187c30189010a9a 0x17045c2420188fa 0xb240fe8adf0402) (w 0x11fc242847d0046 0xf8c15f80cf090e 0x6c00684db00da 0xd9c23881c28403)) (q (w 0x29142738a4b06be 0xf8c48a82bf0402 0x34036801b09b6 0xcc07181fc80db) (w 0x33c0368755086e 0x8ea006c023001a 0x10ac01184db045e 0x674006406d8036)))) (q (q (q (w 0x66c05687b2819f 0x2b63d980010f3a 0x77449f897b1be5 0x1ec4006861f057a) (w 0x33c03687b30036 0x37cc0ee897a81c7 0x8c07182e1048e 0x6c3d8800d0002)) (q (w 0x1704067806d0f66 0x10dc6c685a70496 0x8c41980ad0136 0x21f43d987b1001a) (w 0x1b600d80cf00da 0x1e46ea87f90559 0x136c04d80cf00da 0x2b600688330046))) (q (q (w 0xfd41d08a07095d 0x169c12b841b089a 0x1ecc43e8d8d1a3e 0xd7c1b380ad0212) (w 0x136c522843708f6 0x1e40118833022e 0x1eb438b800d00da 0x3600d80cf0f62)) (q (w 0x2aec77b80ff0b55 0x10dc26c802903e2 0xd5200dc023001a 0x88c0f381e31df2) (w 0x465788c11d66 0x8c036c09109b2 0x2b6006801b0856 0x33e59584370e51))))))) (q (q (q (q (q (q (w 0x33c54982e70ee5 0x2b426c835706c2 0x3fc64340e3801a 0x24400d80e28213) (w 0x373c01e40e3801a 0x1c443c786bb0df6 0x24401484370636 0xf4084884c807b)) (q (w 0xd5c1b080cf0002 0x2b400d809109b2 0x6e01180e3001a 0x1de201ec035143d) (w 0x33e3b180ad9046 0x1d8c08b8b311345 0x4265d9876281c7 0x66e3b18397019d))) (q (q (w 0x70e01689e30dd1 0x11ec0b183eb095d 0x69438584370556 0xe5c0468bdd007a) (w 0x70c08b89a312ae 0x430f85670336 0x24401189150056 0x47a0b1c00d0036)) (q (w 0x45c0fb84a11616 0x43b180cf01c6 0x3400d802309b2 0xcba071c163073e) (w 0x11ec37d83eb034a 0x26642ca8a930556 0xac000861f086e 0x268c0468117122a)))) (q (q (q (w 0x34048816300be 0x38c19d405f8036 0x58c02f87db0212 0x6e00680910036) (w 0x11f40c085cd014d 0x10dc0c88a4b08f6 0x291c1df84ce80bf 0x1f840aa8da70b8a)) (q (w 0x17041408add04b6 0x198428585ad0b4e 0x106c1eb86850d1a 0xa6402f836106c6) (w 0x1cbc21b82ab02ce 0xa9426e87ab1b82 0x106c340849481c7 0x3fc0db85c9148a))) (q (q (w 0x3bdc0c985ad0b4e 0x4093806d0a0e 0xd74011843709ba 0xaac02f829906c6) (w 0x38c048802b086e 0xac26c801b0ace 0x29a036c00d0002 0x291c25b8181166a)) (q (w 0x1eac5958437095e 0x37f43e740e38322 0xd6c0488a9306c2 0x1b4071839f00be) (w 0x3401584d90036 0x169c226897280db 0x1a3425b850b095e 0xd8c23e83d7014e))))) (q (q (q (q (w 0x17c52282ab0532 0x1eac3978109086e 0x42603c81170322 0xdec643836309c9) (w 0x24421b8d8b148a 0x12dc4eb84af029e 0x17c522847d014e 0x45c08fc191086e)) (q (w 0x1b42b3810900f2 0xac26c801b122a 0x245408f4109801a 0x42401584d901c6) (w 0x6c0368079022e 0xa464c400d801a 0xb4374401b89b2 0xa4c323882e80db))) (q (q (w 0x362c3aa874d19ce 0x8c43fc40e3886e 0x362c071811712ae 0x39da071c437122a) (w 0x65c374410992ae 0x1d5c38387550e9a 0x47e5ee8189022e 0x23f4302853b15fd)) (q (w 0xb8c49b826b0032 0x58e18a82908033 0x207434d8c250381 0x59e16c88e50af2) (w 0x65e00082dd1ccd 0x6f20cdc1630de5 0x1c2c56786eb10ea 0x6f65ee876b0eda)))) (q (q (q (w 0x66c0b18eab0e01 0x2a2a0b1cbdd037a 0xb8c49b826b0946 0x47e0b1811e8337) (w 0x3ad20b1c2dd1ac9 0x2740e582710236 0x344088d1b048e 0x8c0f88879009a)) (q (w 0x8c0b181bd8002 0x340b341638002 0x13d20b3c0010046 0x1db43bb8d6312d2) (w 0x70e006876b0ee2 0x85c138869b0c21 0x22c0bb824503b6 0x3fc5e78811105e))) (q (q (w 0x3400080230fde 0x70c417808b1506 0x136c0b181670046 0x70e24384f482cf) (w 0xfdc2b080b70d55 0x25a423e86070c16 0x187c3b587670ef2 0x204400082e10046)) (q (w 0x2de00680cd01a2 0x2bd413881770395 0x3aac3cd87ef01fe 0x20442d780010046) (w 0x59c05b80cd01a2 0x3426d811f02c6 0x76e0fd87b8819b 0x59c05b8155019a)))))) (q (q (q (q (q (w 0x2de26d811f02c6 0xc5c21f88991a29 0x358c08b8156819b 0x343a687771d12) (w 0x58e7558762823f 0x59e3f78033022e 0x7a462a411f823e 0x341c7822f1022)) (q (w 0x47e05b811e83c7 0xb1c0ee86310565 0x63404580a1048e 0x1db400680230c56) (w 0x79e3a681170e16 0x3430f81d50031 0x58a00cc0010046 0xc5c44c42019046))) (q (q (w 0x1eb43dc87b3043f 0x78c10082238e2e 0x79c2f280230032 0x3426d80b7023e) (w 0x430f819a8033 0x88a0cdc00d01a2 0x804011800d02fa 0x79c00c819b1022)) (q (w 0x2dc08f85e501a2 0x2a0434d4019801a 0x447285791df2 0xd2c21140b7801a) (w 0x5dc12380bb0d36 0x2dc408807f1ade 0x8c2d78cb3037a 0x3409b819109b6)))) (q (q (q (w 0x2de41981a10632 0x16c418b816905f1 0x45c6ea81550046 0x6600c80b700f2) (w 0x213c08d809d10d9 0x7c42d78475048e 0x1bfa04ec00d0002 0x139c42c84871332)) (q (w 0x6b41ca40b7911e 0x8c0d08246823f 0x27409b80b682d3 0x8c00c800d09b6) (w 0x15947618402816f 0x27c0f985491646 0x14b450b87d706da 0xa5c29581d10646))) (q (q (w 0x38b43eb419b801a 0x14b44088213064a 0x66e0cd852b001a 0x5a441980b503a5) (w 0x27405b819b03d2 0x64011800d09b6 0x744038873a816b 0x26c08f40b7801a)) (q (w 0x14076853b048e 0xb8c01b8a550c0a 0x1a8c39d893704d6 0x136c06880190c3e) (w 0x401180b5001a 0xb141e585da81db 0x4dc30f860b0c06 0x139a0b4c213001a))))) (q (q (q (q (w 0x2e9429d816908fa 0x340688811026e 0x2d401180ed111e 0x3d9c47941698032) (w 0x34000812501f6 0x343e8877481f7 0x11842ff88fc837b 0x4940d6804b01f6)) (q (w 0x3444088213037a 0x640008023001a 0x12c0d088a08097 0x84c716816912c2) (w 0x4b426d80ed1022 0x34400080190046 0x24da025c00d016a 0x187c3518b3d14aa))) (q (q (w 0x3d7a076c00d0002 0x212c34c885b097a 0x136c14b8e2d0fae 0xc945e882130ff6) (w 0x12c07688110046 0x3405a80d10032 0x384442815e8097 0x1a6c5a3844f071a)) (q (w 0x2d6006873b04ca 0x248c32280b10d35 0x84c6e18213001a 0x3407dc8110163) (w 0x357434d4125816a 0x3322096c00d1246 0x1a6c11088cd0652 0x5a609281cf016a)))) (q (q (q (w 0x68600689050391 0x8c26d8bb10391 0x74e1398610837b 0x22140b48905037a) (w 0x3426d80b5024a 0x2d602580190046 0x64011812509b5 0x3405a80d1024b)) (q (w 0xc8c73740b58096 0x5a6006873b04ca 0x6402580b501f6 0x3ee00684db0046) (w 0x27c0decdd71231 0x27e1a1869b119a 0x22140688bb10341 0x3400c84db01f6))) (q (q (w 0x221404f81d30046 0x3426d80fb01a2 0x6402580b502d2 0xa2c408404b8046) (w 0x266437940b5801a 0x15d400c809d0eaa 0x187c01184db0f02 0x3b40cd409d8096)) (q (w 0x274011801909b6 0x33c41098e2c81f7 0x8c07d80b517b2 0x27426d804b0032) (w 0x27414b81fe813b 0x3402580190046 0x3440968032813b 0x8c30f8575024a))))))))) (q (q (q (q (q (q (q (q (w 0x3426d87810032 0x2f6207dc04b013a 0x640b484db0162 0x14540a140b18046) (w 0x45c15780330496 0x21744428755013e 0x3ec05880d1025a 0x8c00684db013a)) (q (w 0x6602580190002 0x72c057827110ad 0x2ccc57b884f1492 0x7c443c8d611712) (w 0x9c46974033801a 0x20740068a810396 0x2154407404b8002 0x46204ec0931966))) (q (q (w 0x18e428b409f8c9e 0xa426c8e00815f 0xca058c1f10032 0x6c02680b10ac6) (w 0xce00680190092 0x45c05087ef1d11 0x13600c800d02ca 0x97a050c0230066)) (q (w 0x234047827f05de 0x186c4d189570cde 0x180c16285c11b02 0x31e42ab816510ca) (w 0x134c048834306b2 0x29c25b806309a2 0x187c02480a10942 0x1440d284d90056)))) (q (q (q (w 0x28600c8001001a 0x2c636082e70d55 0x143c05581a30d19 0x3dc07dc4c30a0e) (w 0x1dc43bc83610a9e 0x244006876d0eee 0xf6c34741258032 0xaac07b801d0a1e)) (q (w 0x1f5469587ef00ca 0x13640068b590fc2 0x4b600c809105ca 0x12c77c81e51071) (w 0x287c1628a8115ee 0x2c4092812d0002 0x159c006868b0142 0xf6c29340b18046))) (q (q (w 0x2ac00e844b025b 0x1fbc0328ad30556 0x1f543ed8d2b1b02 0x1de43f0872f0f96) (w 0x1a6c00687ab16b2 0x6fa055c01909b2 0x2760b08271013a 0x1ca421786ab0cee)) (q (w 0x1dc43b983610746 0x1a6c014800d0ed2 0x2720a1c01909b2 0x27600c8029001a) (w 0x3400085d70f19 0x28417381428337 0x1a2c05580230287 0x2ae00680a10162))))) (q (q (q (q (w 0x136055804d0045 0xd0c1e5804b010d 0x4ec40884d91d66 0x6456e800d01a2) (w 0x21e026800105c2 0x21c6c083510285 0x34405084d90046 0xac25080a7096e)) (q (w 0x3adc0068051034a 0x21e00c804d0002 0x8fc355807f0171 0x6340c4808b1a82) (w 0x34409d88110c3e 0x29c40a8801096e 0x694015804d0942 0x59408b80510002))) (q (q (w 0x13600c800d010e 0xd0c5dd82dd0641 0x4014892304de 0x204203fc019001a) (w 0x51456480b71622 0x45c0c681890116 0x144026807f02ca 0x19e203fc00d0032)) (q (w 0x2ae4190812b05ba 0x248c13783431bae 0x6402480010052 0x1fc0114087801a) (w 0xc8416e8d2e80ff 0x5bc1a1869b044a 0x4014892304de 0xaba050c019001a)))) (q (q (q (w 0x4bc308824b1982 0x5141cb80b50d36 0xac0c681890116 0x59408b8001034a) (w 0x13402881690142 0x2ae006801900fe 0x405584a103f9 0x6402880a102ca)) (q (w 0x8c03f804d001a 0x1fe04380a0809b 0x2b7475b82e10de1 0x34000801b0066) (w 0x2041ca401b8032 0x1840bf8ce301b2 0x10bc44b828f02f2 0x29c23e862d08ee))) (q (q (w 0x64400c802b001a 0x407981d1009a 0x185428f84468067 0x1654039831712ee) (w 0x36040268191001a 0x20041bb801909b2 0x12402884b709da 0x640068165102a)) (q (w 0x35406f8d168103 0x11dc217838d04ea 0x29c019847d08be 0x205402881910056) (w 0x21e0268019001a 0x45c04380810121 0x20600c800d02ca 0x2441bb859501f1)))))) (q (q (q (q (q (w 0x20425080a71002 0x40b28815022e 0x14402681910056 0x20600680190092) (w 0x44a180ff0065 0x1efc5714033801a 0x20400d80228143 0x3be42c988408037)) (q (w 0xd22040c00103aa 0x15fa055c01909b2 0x3440882171832 0x3434581968163) (w 0x2c42c28976816b 0x14e428380ab016a 0x134c09280810bc6 0x1a2c02884b709a2))) (q (q (w 0x159c00c801b001a 0x28c495804a8103 0xf8458c83af11a2 0x136430f858f010a) (w 0xac053862d0052 0x400c804d0322 0x46c09880608053 0xa44088327179e)) (q (w 0x404080a70066 0x14402681910056 0xa600c800d0d16 0xce35c89970d7d) (w 0x236a014c0290045 0x6400684d10bc6 0x29c22f88fc80c3 0x66c0b0808180c2)))) (q (q (q (w 0x64400c802b001a 0xa434d4085809a 0x6c0068051010a 0x7e414740298032) (w 0x1141da8b490732 0x32f42af85070066 0x187c0e881d501e6 0x64426c802b0002)) (q (w 0x134c276801b009a 0x34028868b1002 0x81444340858032 0x2bbc1ba80bf0732) (w 0xcc0be80451022 0x404280610a0e 0x1340c884d90056 0x134c27680290036))) (q (q (w 0x34028868b1002 0xb3405440858032 0x11cc4af842f0fa6 0x8c04280a708fa) (w 0x6c0c884d90056 0x340148165022e 0x30c2042c04d0032 0x45c26c8da3117e)) (q (w 0x64006802902ca 0x1c7406e813c8147 0xa54150829b088a 0x236c03084ed09a2) (w 0x28c042869b010e 0x40148165022e 0x34028804d0322 0x1ae2014c01b0032))))) (q (q (q (q (w 0x12c15e81dd0a66 0x3acc1a185070796 0x8c00c84d9001a 0x3409d80d11022) (w 0x3adc2a682e115ba 0x1aaa025c0010032 0x27435d86c105e2 0x12dc0688561068e)) (q (w 0x64401584a1014e 0x1a6c3c68eb7009a 0xb8400c801b0096 0x8c00680290002) (w 0x39b2025c0190122 0xa409d80d109b2 0x12c00680230002 0x1ca025c01b0032))) (q (q (w 0x236c2e0861b062e 0x1364025869b1b02 0xa425080a7096e 0x1340c8802b0002) (w 0x24400c801b001a 0x2c1c050401b8032 0xa64ba84b10966 0x185c0f4855b1925)) (q (w 0xa40a2818300e2 0x59402481170b2a 0x34028801b00fe 0xa61bb804d0032) (w 0x20446d9828f1691 0x644006800100e2 0x38843eb404b809a 0x377c022804b15de)))) (q (q (q (w 0x134c40085910052 0x12dc276806309a2 0x1340c8802b0002 0x64024801b00a2) (w 0x20d46eb4029801a 0x151c00680711612 0x1160008019093e 0x55c2348db71151)) (q (w 0x12408b84310d7e 0xd7431683bb153e 0x424f85470a0e 0x1140f485490a9a) (w 0x29c23e897906b6 0x644015868b0052 0x14400d807f02ca 0x2b040068019009a))) (q (q (w 0x117c120838d0606 0x10bc02281d103d2 0x18b44bc8a9f06b6 0x401480a708fa) (w 0x59434581910056 0x34028801b00fe 0x19fa022c04d0032 0x114011404b82a6)) (q (w 0xcc022c0190122 0x2bbc04981bc8067 0xcc0be8811119a 0x1a2c03f82070a0e) (w 0x3400c805102d2 0x202019c0450036 0xac0b480330d36 0x64028804d0322))))))) (q (q (q (q (q (q (w 0x8c022801b001a 0x8a019c0190122 0x29c03183430052 0x64401580010942) (w 0x3400c8033009a 0x34446b80228053 0xcc00680510036 0x2cac1f940458032)) (q (w 0x3b64196861b16b2 0x92c15782b303ba 0x1a6c46d85bd0b82 0x45c26c8029008a) (w 0x29c25b807f02ca 0x64401580010942 0x3444088237009a 0x6c028803301da))) (q (q (w 0x64048800d0032 0x3651188ae8003 0xcd200cc7370315 0x1db43bb874d1292) (w 0x396200dc76b081a 0x82c38e872d07a2 0xa64ac82f90496 0x1eaa015cd630149)) (q (w 0x1da43d487531dd2 0x3a2448587788067 0x42e540458eee 0x2ccc13881be809b) (w 0x7c45cc80ff10ae 0x1dac6b1896880a3 0x18e755875480c3 0x13a401183c50031)))) (q (q (q (w 0x1da43b5841512a6 0x62039c76d0e16 0x1cc00cc02302aa 0xd1412781c680e7) (w 0x105400d8333055e 0x1d34744876b0922 0x1c2c4c387690eee 0x135c317407f8eda)) (q (w 0x20bc3f7831300aa 0x1d8412a82f705f6 0x2060aa87c70e56 0x1cc03f81870512) (w 0x2144ab8754810b 0x1fe039807f02aa 0x8c2d48507066d 0x39c0a782a5044e))) (q (q (w 0xcdc4ed8856810b 0x1d1404280ff0046 0x1da43bb87790b86 0x192a042c0190e16) (w 0xc744c880878346 0xccc3bc80450b86 0x1db438587771d12 0xc5c2cc8762808b)) (q (w 0x9425c87628123 0x234047809111a6 0x1140aa8081105e 0x1d4a012c07f010a) (w 0x1140aa802512ae 0x11c0114025810a 0x21ca023c6ab008b 0xcdc04d839f0aee))))) (q (q (q (q (w 0x1fe35580231636 0x20600c80470049 0x1ddc74489cd0ed5 0xf8c29580e2810b) (w 0x27604080250123 0x1d82042cd630109 0x10dc49e40a19046 0x26c203835b0147)) (q (w 0x1d3401186ab084a 0x40128081013a 0x2a60aa8ca4814b 0x8c04d84370099) (w 0x2940aa80a9084a 0x9604e8081004a 0x82c30c83d10241 0x2060c982f90a0e))) (q (q (w 0xf6407f837308f5 0x8c19b85071dee 0x29608b85fa813b 0x68c1eb83631495) (w 0xaac14c850b0d1a 0x170c54981931322 0x1c2c3b487770ef2 0x272054c4370eda)) (q (w 0x362c3d482ab0532 0x15c20d409d886e 0x11ec0c786850042 0x16b407f84cf04b2) (w 0x141c77b819307b2 0x12d41df8d8b066e 0x8c0aa89d7086e 0x24541df809d0157)))) (q (q (q (w 0x6540ce89d7096a 0x940548155086e 0x5542fd409d8a56 0x27403c81170152) (w 0x2aa04ec0250a56 0x20ca054c195033a 0x217441340ab808a 0x375405580b180f2)) (q (w 0x2d604e8025033a 0x1afc212872500bd 0x10dc25a839b0152 0x27405a807f02aa) (w 0x2ca03fc001004a 0x1aac36680a99f12 0x33045e140b78ece 0x26c02640b980f2))) (q (q (w 0x55401180b9084a 0x1e408b8089016e 0x6540c8843700fe 0x2741f180250332) (w 0x24c0e04025816a 0x1fe1c78c16809b 0x39a04ec0190eed 0x9fc0e340b59b46)) (q (w 0x6c19982af0922 0x1ddc385876d12a6 0x1dac20a83450e9a 0x3d647a3401b9d12) (w 0x3a5205cc7ef082a 0x21743aa833309ae 0x23405c87170f5a 0x1cc00d882f0fde)))))) (q (q (q (q (q (w 0x1d4c41187688037 0x2b4200dc0730036 0xe8c3bc88bb0e8a 0x16540aa876d0ee6) (w 0x2d4024852b01ce 0x1ce012801b013a 0xabc08c811300ed 0x32341d180c91c46)) (q (w 0x1ddc3a68e890ee6 0x1de2ca80650eda 0x1d8a04ec1170eb9 0x1a3c2868db7022e) (w 0x2741d180c907b6 0x1dc41787ef011e 0x1cc01980650b2a 0x94295801b0092))) (q (q (w 0x7c443c807e8037 0x346c02840338046 0x9400d80230ece 0x388c33740198032) (w 0x1aac58d839b0192 0x3a2404283330046 0x943b6870b0e9a 0x59a00dc0190036)) (q (w 0x13ea028c01b0032 0x1ba43f78315021e 0xb4c3ab8707005a 0x1ba2039c155059a) (w 0x1cc411802d12b6 0x6400d80510142 0x141c60b80228033 0x6e1d185870ad2)))) (q (q (q (w 0x375402487730ef2 0x6401287670ed2 0x1f6400d87e080a3 0x13200dc7970f52) (w 0x215c55988730236 0x305c17c824b0416 0x1b6c3ed831712b2 0x21e40aa81990d76)) (q (w 0x346db404d83e2 0x3635886c1062e 0x70407f82710585 0x309c0498097031e) (w 0x134006886b0116 0xcc00d852b03e2 0x64012805102aa 0x14497400d8046))) (q (q (w 0x92c5f2871d03ba 0x1241c7885d055e 0x6403c8117004a 0x141c67b871c8037) (w 0x92c0ee87791176 0x1dcc1578be50746 0x1e408b87691d12 0x640ce800d0036)) (q (w 0x327c5f2404d804a 0x11ac56940519152 0x10bc22485271312 0x36040468ddd07b6) (w 0xbe2039c7ab0f96 0x55403983171196 0x77400f80230116 0x2f940db824b04a6))))) (q (q (q (q (w 0x1442f682cd055e 0x1340aa818f0116 0x6c03c8117004a 0x3600c819d001a) (w 0x220450680f50ebd 0xca00dc387071e 0xdc42b4033804a 0x1704011824b071a)) (q (w 0x1b0418b88af05ee 0x11c02286bb02aa 0xce00680250066 0x8c3fa8e290035) (w 0x36bc18c883310ba 0x9409b81910092 0xcc03c800d033a 0x19da00dc0010032))) (q (q (w 0xea4217856f0a0e 0x7c2948d1f041a 0xabc125825317ca 0x1c5c42e8dad031e) (w 0x45c0ce8dd50ff2 0x26c059403780f2 0x1163b386ab0d9a 0x1e408b8cc100f5)) (q (w 0x107c1db80ba808f 0x11c2128b1b0136 0x66409b8191008a 0xf8c019801b006e) (w 0x8c0128019001a 0x8441eb8658801b 0x6e00089948033 0x966468313013d)))) (q (q (q (w 0x634046808f0a09 0x126a01bc1170067 0x2c46ea404584a2 0x7c41318cc2808f) (w 0xc541248e808093 0x4310404d828e 0x1ce089818c80a3 0x323403bc1010ec5)) (q (w 0x9f406384fa80f7 0x247449287570e0e 0xccc6478147009a 0x32c294407f90ea) (w 0xf04077408580a6 0x24e0008191017a 0x8a04ece6512c9 0x1db401540a194e6))) (q (q (w 0x35ea015c76b0e16 0xd8414f40b18002 0x23c0878437134e 0x1ec43ce882f0fde) (w 0x2c438b87ad0f6e 0x43c0bd40b1801a 0x2e602a8018816b 0x554417801d0169)) (q (w 0x2d61f1872b0fe2 0xb4c2e287e50a5d 0x5644e688030a9e 0xf8c48a8f59090e) (w 0xefc33d40b5816a 0x744eb8f63021e 0x1fe438b882f0fde 0x159c05883e3016a)))))))) (q (q (q (q (w 0x324294402b8056 0x2964204804f0736 0x2c6000808b07c6 0x1d6c12a82cd0049) (w 0x17c2012c7bb0e3e 0x200c24884930a82 0x1de43b8854f0b86 0x2d63b6870b0eee)) (q (w 0x2ee0008b750fc1 0x161c05fc9350991 0x1f4c3ec889b1262 0x150a063c7c70e56) (w 0x1d1430c81010e46 0x2ec18b80c70b86 0x2d6015800d016a 0xa0c50384490ab9))) (q (q (w 0xc5c2d388bd0e8a 0x1edc3d887b90b86 0x1ecc3b587170f5a 0x3401580b510fa) (w 0x7412c80188057 0x386c48e81b500aa 0x1b8200cc14b124a 0x20040bf40b5891e)) (q (w 0x46c07581351606 0x2ee0d3800716de 0x77c65084f30315 0x2d405d87631522) (w 0x8c360862f183e 0xc4c195865f08fa 0x1de4215831110ea 0x1e6c39787cb0faa)))) (q (q (q (w 0x2a044148b6e816b 0x1b8436080070496 0xb543b1802300b2 0xccc64682c505a6) (w 0x1f840158567016a 0x1e6c3e58779001a 0xef42c4859c816b 0x11341bd83fa8177)) (q (w 0xcac32f8ab50c6e 0x1cbc3e587790626 0x1f543ed850901ee 0x32341698b66818f) (w 0x9c05d80c70666 0x1f6c284897b01ee 0x1f2c3978b61016a 0x9e3f0800d0faa))) (q (w 0x3b0205ac9210eed 0x1d2c09a82f7096e 0xb5c08d80eb04a2 0x2a0434880b50dbe) (w 0x2643b081a7000e 0x1f1c2b38019007a 0xccc35f80230f2e 0xcc777062e))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,223),(3,1058469619772547207),(5,842272645986779169),(6,16644890810),(8,98967590600851),(10,80274013634694),(12,614089292179323547241499484192),(13,2031840),(17,174),(18,69519949787682791498407968),(19,1116994970491707424),(20,4766938253468201825112153764880410),(21,1117015865373384736),(22,123707273224246),(24,129207717257351),(25,30226060341671992343396374),(26,4243228573493239423031),(27,3689704631551756877856),(30,37783175091530654948974624),(32,6752269527285920596103),(33,94018043199622),(34,2535600817009057875919674093756450),(35,74961665795221624678252577),(36,4685716995400618433632805984452723),(37,30226207992195121533902854),(38,32439284269085),(40,256),(44,3911160136578470674482),(47,1013424273085743137),(48,9150593969139439058976),(49,8264961068877497155616),(50,5301862411),(52,999901933895303246),(53,17248256028),(54,123707272380444),(56,68613440133636077340803186),(57,30238717362183),(58,77379554481080113971855504),(59,6715159841614288355382),(60,12214255649),(61,6715159841614288355360),(62,3763311450115121692678),(63,9150422830156656107552),(64,4766876325937724623804644633042970),(65,828762948695752730),(66,2877921777773195681798),(67,4464562474733816676386),(68,85767141728284),(72,69823731156437246380236832),(73,77379554481075166974812193),(76,136349911769116),(78,70730646877534465519607850),(79,30831298001219605057912866),(80,11409670183),(81,7718092855),(82,517946396431884314),(83,1013430876934635680),(84,68009715179155706009034897),(85,1040454673117929505),(86,102262903332896),(87,247617327592082486263611146263),(88,70729798291233742539317254),(89,557135586747643543626013876366),(91,68009715143126908989292568),(92,3910903417103307628550),(94,77379554490082366229553305),(95,123315045773155994524459101),(97,1117021912754765944),(98,1163307),(100,4966318099),(102,4746393368536293120773355611635744),(103,102266796212256),(107,846779545558401138),(114,127008760848519),(116,1271286773155658889189731627197092486910656518),(119,10201727009),(123,66527366496326),(125,2535600816404262902211482709942351),(126,4300316548191251917415692178186355),(129,999913480377688135),(130,66528238960673),(131,2878011849765139111946),(132,8634004068082584387610),(133,129208119943282),(136,8486502192334641946826),(143,4543715363933071692003986176606342),(145,98968060395688),(148,129205166071840),(150,247613398288016305196909019142),(153,999912929011925025),(155,10469916705),(159,66526359658529),(160,37782621648639761320222746),(177,819708462455242784),(181,15772000427),(183,842273747042017394),(184,67706745768906410875945021),(185,1008889889079173152),(186,873778601320824847),(187,113811198943371),(201,68727597850722),(207,34456525929048354161082374),(209,1824024376250146892),(215,136354945843335),(216,1058470170333364358),(221,873790146729820294),(223,873796743799586950),(224,124804368777350),(225,37481165033586331208130592),(226,284757342565278252217626017824),(228,873791246241448070),(229,873793445264703622),(230,873797843311214726),(235,54430523613206),(236,1008886590141939745),(237,8264965556534205743130),(240,161631833481222),(245,13087473697),(246,1008906377995141152),(247,41210834688728200620287774047098167366),(250,8670757922652933644358),(251,1117021364273741939),(253,824227455245221914),(257,8670987644720930898090),(263,32342381592346035103023110),(266,1053900593431011360),(268,102816619135090),(269,15772115086),(270,6644457523),(271,309521281802273096545469743136),(273,70730425129295462489612320),(276,8486511193478528237590),(277,136904701427881),(278,8523220014803664846982),(281,562982392705581081),(282,8120770593),(284,11476983951),(286,68726658031658),(287,77380439906731219701162016),(289,11409866894),(292,2213875032562933694490),(301,11289668611578937106450),(302,100063879888925),(303,34456525915544701768908806),(305,6863017558367844589683),(306,102816485367922),(309,136905640812658),(311,102816619585650),(312,100617327632498),(313,102816350888050),(315,465521978768795551508016021619),(316,1103484175300837491),(322,6778789967),(335,2454456318477317125394549623111686),(337,75264635128894884081246356),(341,647187),(347,141303955554337),(348,12550758539),(349,8302025743848468324497),(351,69519949760654046573215776),(360,63170063802024917978988558),(370,15435685923),(371,100613703032864),(372,78069352587290),(373,3689583020615439302662),(377,8486340009964115378234),(378,75263934305749616066535569),(390,9150458839161258426482),(396,15033983009),(397,563013182521401423),(412,117269752556264099083395151),(413,1035891143395295311),(418,68725986951200),(422,1035941171711271014),(428,116561924391106),(434,56630151036935),(439,134155586650226),(440,113263121064070),(441,247613398214215838445227622410),(446,7248355399),(455,129208120270962),(457,7158178972145177116786),(458,455612715245090992391564951686),(463,15705333875),(469,262473514573395310948597170186),(470,50583508262986),(472,11342585991),(476,128656686538890),(482,2028481148843597592984707351707675),(485,134705409581170),(486,117112149532786),(490,9445746397715736666272),(491,1823976541990764550),(492,63228496027733),(493,1841990940500246534),(495,1841990941439803402),(503,15503843463),(506,1747451636638908488),(509,1837523629186318408),(518,53331616178208),(525,1751918947952836614),(526,1769933346462318598),(528,8302025738900263403673),(532,123615616890470482393096210),(533,15436898419),(534,4612199479366469967898),(542,2535598340524258100406781188079688),(543,563003285909757984),(544,14228807826),(545,1017928977057505394),(546,1117016966630621298),(547,37783396425433544525316130),(555,4612176956971091918882),(556,7859263338288086687922),(557,222653386547206),(558,9445854488505175679176),(570,842273746773524594),(589,37783396497500485217320994),(604,702630269467648060),(609,68726456705101),(611,7785215132321589559329),(613,12684992654),(614,9664176187),(618,554661217604986372478236524689),(624,126458870415393),(626,170160293181962032263581980713076035567622),(633,1751932692922064902),(635,37783396425433544525307938),(638,75263048690874751508447377),(642,247605841542210358848725794822),(646,194621209362531),(647,194621209395299),(648,30226687643574785756725320),(649,8375664078813198925959),(650,124259109585010),(651,1837523630058840140),(652,100617260679225),(654,136355079921806),(657,66528238952481),(658,66526963490848),(660,2877845207782632013830),(663,3689785710090689871906),(668,134155586928754),(681,37782621648672199597858850),(686,3689727158896883564578),(696,8670987639222433071242),(697,58830784954447),(698,9445665317526529343521),(701,1116992772810178592),(702,8670987641972487217325),(704,136904701304985),(714,15704121379),(720,66527366414369),(727,13893034119),(728,15033401377),(730,932341341542989959),(731,1121520564580032626),(739,309521281802277600145097261090),(744,13724918087124272185396),(746,102265050841121),(748,79172958330995),(755,13893066891),(766,136349911769121),(768,1121499123901980838),(776,1117016964482875506),(777,563013179299782682),(787,129205167079578),(788,8486502186836680622214),(791,213311967100962),(792,34458075469069042502090770),(793,517972787932028935),(801,1116995523670302840),(802,846779546565165170),(805,222108060123170),(806,842274297670320242),(813,9731956875),(814,3186995),(817,36272091640008663909163026),(819,9150404784419448447030),(823,3758546994),(825,3285347),(830,75263934238195623400808593),(831,30226207992195121533763590),(837,16644595826),(844,1053922586415644778),(845,15705358563),(849,1121511768487010418),(854,6567603902872358977562),(859,8486502187386772472008),(878,1117006518786801784),(883,74961887160650264221007992),(886,134150553231474),(887,563013182521401386),(894,1117016964952383602),(897,1117019716349010086),(898,98967791960232),(902,837749804301860922),(906,1121520564311597170),(909,842273747646120104),(910,124256760512626),(912,77380439969814055916724339),(916,45085278945350),(920,98967590600828),(921,6899906535768945041562),(922,58639839069354977142194310),(924,927841585306673206),(927,100059652210717),(928,828762947018973298),(930,68727597342752),(931,56630151036942),(933,68725651185696),(940,75263934301253165546471581),(951,77379554490089513055101073),(954,842266599142613106),(961,75263934305757314929655965),(963,9187537021625127215218),(969,6863017558368448749683),(976,1035941171711115286),(979,9150602976892342558834),(983,77379554490075216920912017),(986,15503515783),(990,1035926881885814886),(992,98967590625448),(993,74960300722629581623836786),(1000,124255217016946),(1003,58639839069350577887559794),(1010,6980165667),(1015,3959685142),(1020,123157785346075),(1023,13892706439),(1025,66528238952536),(1026,126456320278555),(1029,15839617219),(1030,1121498023584948377),(1031,810744151738220686),(1033,16644907145),(1034,107214867447922),(1035,123708951314577),(1039,1117005965138223182),(1040,9187496478782919082098),(1041,3959873568),(1045,842273747041992818),(1047,3959685134),(1048,851283145655648413),(1049,15033565217),(1051,8633913996644156039340),(1053,4206308038458818846738),(1054,66524144877606),(1057,53330005139470),(1058,119310837670022),(1059,9187478463285770469490),(1064,11408769050),(1065,100065961238662),(1068,1117015865104736310),(1072,1269899),(1075,616552779366268206736076750962),(1079,126457260597382),(1082,12483526717),(1084,15503745190),(1085,66527366266918),(1086,8634112177563386011744),(1087,123155772080155),(1089,102816082436235),(1092,68726658080847),(1093,9150593966938469621810),(1094,534854176828936409132123234440),(1095,15033663581),(1097,846779546565034098),(1098,123159598211216),(1100,309521281802273096545536852000),(1101,68726658138172),(1102,63225878470694),(1103,102816753819802),(1104,102816082665614),(1108,1117021357562339383),(1109,134698563895356),(1110,563016481592983602),(1111,68727262240828),(1112,247613398214211335395356106770),(1115,102816485294234),(1116,68727262240860),(1117,68726658187338),(1118,563016481593065532),(1119,1117005969499996217),(1120,129207784399023),(1121,129207784136843),(1122,106664037671058),(1123,129207784038539),(1130,927808051544481870),(1134,103366643785875),(1136,6567603902870211239962),(1137,6899902032168378056819),(1138,100617461899411),(1141,9596829725),(1142,100616656593031),(1144,842273745229897842),(1145,1121520566325100658),(1146,8523287577596651708530),(1148,9445746397714729664668),(1158,68725986967626),(1159,563016481660305512),(1160,7600959387707767185522),(1161,15503335559),(1162,942181),(1163,6863013050369298194547),(1165,32989040082969),(1167,8523220017003292156018),(1169,124257364795506),(1172,999913480378343563),(1176,15089999661078417784864),(1178,59380540907593),(1186,517972787932553258),(1187,3758546976),(1189,1121530463204606041),(1190,63228831531087),(1193,53332220174368),(1195,3691249690),(1196,8389091378),(1199,56630755057686),(1200,1121523315976560841),(1201,517973337956999210),(1202,70730646877534465519370282),(1204,68725987016736),(1205,8634004068082114805802),(1206,53332488609824),(1208,13892706443),(1210,43432454307847),(1212,5906153527),(1215,563016481659912248),(1218,16711950558),(1221,1121520016837492759),(1228,3691249693),(1233,3691249678),(1235,56630755082319),(1236,463924642386665479),(1240,1040455772629491847),(1243,12550774955),(1251,30226208014716970780082191),(1253,68726658031645),(1259,7718273050),(1260,58830046773327),(1262,7718273053),(1277,112434676561689027271131220),(1278,68726658236496),(1280,51132592922694),(1283,58830449516621),(1288,136355885252797),(1293,1842040973782655010),(1295,68723436617760),(1298,4206308040108220506130),(1299,450391852064268298),(1310,265743168031686678),(1311,63229099892762),(1314,7718240278),(1315,7718125594),(1317,7718240326),(1321,8191286724913870004363),(1323,1044962122311000233),(1324,8634076139426088599690),(1333,127005338452137),(1334,103366643761299),(1336,2147721230),(1338,8634112177563385987146),(1351,129204025663563),(1352,517946396499173414),(1353,68727195131983),(1354,8634076139426088837262),(1355,563016481593163832),(1356,75264635128894884081279129),(1357,8191286714466965872779),(1358,123159127916625),(1363,127008761045127),(1364,53331616153614),(1373,1040455772562309254),(1378,127008760971335),(1385,58829241442374),(1386,579425459811472533093126094982),(1390,1121530462734835865),(1391,8634112154473641828406),(1396,8670987641421523443850),(1400,788223404620783751),(1402,1121496924475826326),(1410,58829241442318),(1411,58830046748698),(1413,1121523315976298665),(1421,1013423729169260689),(1422,517972787932479526),(1428,117112015798416),(1429,128651182596171),(1438,102816485187731),(1442,896308694488260742),(1452,126457662636103),(1463,1058452574858985606),(1465,1117021365884239977),(1468,8671005664617467854987),(1483,61057653792573688533327926),(1494,1153058407831904440),(1495,8634112167667781189682),(1498,7181254691),(1510,1053941280395296874),(1514,927840490828922958),(1515,1008919573410086987),(1518,12483526683),(1520,12215058455),(1522,3758546982),(1528,136349106462770),(1532,1053968762011246606),(1538,56630218186766),(1545,9150625516330419536014),(1552,96218878451851),(1561,1121530462734844057),(1563,68726658187306),(1564,6510051384),(1575,616562149832799962598647005329),(1589,34458075478080090450346026),(1597,517972787932512298),(1600,66528238952509),(1603,63228831457302),(1606,66524480462880),(1607,1116992773615460380),(1614,1360014),(1616,319503),(1617,1392782),(1625,100617059377294),(1627,53332488445984),(1632,136351656837177),(1635,9664471133),(1637,15772115115),(1638,128657893728352),(1645,10470252679),(1651,102266795638811),(1656,8264983604474263158880),(1666,1053955570891857998),(1671,75263491412736369298186390),(1672,63228495749175),(1674,128649974784093),(1677,113811735830663),(1679,7181320203),(1681,9150620990736599302200),(1685,102262903144462),(1688,136351925075995),(1691,128656685768782),(1692,1053955568677011516),(1696,12483264539),(1700,12282306727),(1701,837753100084912186),(1704,1035911485299933273),(1711,7158178974346951868550),(1715,8671005664617468125323),(1719,129204361732238),(1724,66524144877590),(1727,8671005664617467879563),(1734,63229100089394),(1739,927825094242934862),(1741,68726657990698),(1743,1116994972370288697),(1745,113262180548635),(1746,10470162465),(1748,1013412181545558074),(1749,123159127375905),(1750,128657893703713),(1751,15033630753),(1752,10470228001),(1754,1392806),(1757,15033663521),(1760,10469998625),(1763,113260167585870),(1765,62569069307998211073687698),(1770,123157785034785),(1771,1022419930287661190),(1773,1053955569079664682),(1774,58829375660091),(1777,53331616120846),(1778,7600900817820719300686),(1780,7158178969948368552070),(1782,8670879544034477555811),(1785,136354475212833),(1787,106665245892778),(1790,127008761233591),(1791,282280554242631612774928891936),(1794,102265050628118),(1806,15503646890),(1814,1040445325121503367),(1825,58639802162356030840946826),(1837,136349911810075),(1839,7718092822),(1840,1008906382290452540),(1845,15503532199),(1858,128653330301021),(1859,128653330300961),(1860,1116994974383554617),(1863,517946396431958042),(1868,32439284269081),(1870,927843784329928762),(1873,1053965471932448782),(1877,68725986779168),(1879,15503646887),(1882,127005875388566),(1883,1121523865665069209),(1884,15503655095),(1886,122059683815566),(1889,128656485195914),(1894,12282290311),(1895,100617260548231),(1901,1053965471932219434),(1908,563016477834666016),(1910,15503646862),(1912,113256207982670),(1918,1392655),(1920,12416532649),(1928,544998784011919439),(1938,30226208005708121989464079),(1949,8120623154),(1950,12013477943),(1963,8634112156672665083962),(1969,7718125627),(1972,128653061865498),(1979,136349643374625),(1980,13892894855),(1981,102264782946336),(1985,129207784562827),(1986,15772278923),(1988,13892722831)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577759 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfec2a8837d0a61 0x22bc4988a070b92 0x1f642c385091136 0x1f4c3bb83170032) (w 0x21a00cc7c70e56 0x153c48787450b1a 0x1db438587711006 0x68c2f740878b86)) (q (w 0x147c38f85970c96 0x1f94225849a816b 0xb4c05a854f1006 0x186445e83c90666) (w 0x21c00c85c3062e 0x9c006802b0032 0x10541e2896c8033 0xd840f0887a804f))) (q (q (w 0x21bc0278ec28057 0x346c05885290c52 0x8c000808b07c6 0x1074328802a809f) (w 0x1f5439787ab011a 0x21d4174402b854a 0x1b040d4802b0166 0x3dec08781c30f72)) (q (w 0x22c3cd87cb0032 0x6243bc882f003a 0x35043f0800d0faa 0x924199402b819e) (w 0x43c51240878ec2 0xa940c482f70666 0x1ddc18b8155010e 0x21e01580190f8e)))) (q (q (q (w 0x3ea04bc0970045 0x1dc41b082f30a9e 0x642b381550eda 0x2c60158087001a) (w 0x2d616287411b3d 0x328c2e0857706dd 0x2dbc13880b51a46 0x2de434580070c52)) (q (w 0x2d604580230002 0x63408a845b0c95 0x1c2c3b68745016a 0x2c46d1815500c2) (w 0xac00c800d010e 0x8c00381ee8163 0x22c0c480ff06c2 0x2d43b440078316))) (q (q (w 0x62c3b88061000e 0x3400c80b103f6 0x77c12f40078056 0x255c5f2866f02a6) (w 0x343b8874d1d12 0x43c41d40b18032 0x339c3ab818905ee 0x1c05883171dd2)) (q (w 0xac00c80870e8a 0x1d1c047812c800f 0x1db42b983a31112 0x660a781530e16) (w 0x1aac2b6839b1635 0x368c2c38023144e 0x1d143b681530032 0x222409640198eee))))) (q (q (q (q (w 0x1c2c3b6857300ca 0x21c0278768810f 0x6240c5810f022a 0x1dc43b980610032) (w 0xac00682e70e16 0x1d140584007800e 0xb403140198eee 0x6403f815512ae)) (q (w 0x1862003c02b000e 0xa7a00cc5210a3e 0xd841558c87022a 0x26c2b8402b929a) (w 0x16bc4198d7f0c52 0x4540c740618002 0x133c342841b0c66 0x347c0c983d904b2))) (q (q (w 0x1843d9887d1b1a 0xe6c1df802b1b56 0x65402389d7148e 0x1dac00684e10856) (w 0x6743d687171be6 0x6743fc8007086e 0x321c3e94047800e 0x368c643880480c3)) (q (w 0x61416840638302 0xaac4a6805f0896 0x1ea41b089d7190e 0x1fe48a872b0fa6) (w 0x1f3c18b85c30101 0x1dc421b8ddd0faa 0x1c023806300fe 0x2454172802b001a)))) (q (q (q (w 0x1c023806300fe 0x1144874081801a 0x1eac45684c10a9e 0x1c4c21b89d711aa) (w 0x1fc04087690f46 0x34003804700c6 0x6640c880b6808b 0x1c023815517ba)) (q (w 0x108435b4063808a 0x291c21284b70736 0x6447bb86bf13ae 0x40c02f40818002) (w 0x435c8425148e 0x109408882ba810f 0x2c600086ab0d9a 0x3bc2128111014d))) (q (q (w 0x148a053c0010322 0x108435b84250bb2 0xe6c0008191014e 0x21c4eb8a47096e) (w 0x3402280630102 0x1872022c047000e 0x19fa023c4b3151e 0x23c046895f0916)) (q (w 0x18e25a8747030a 0x269c23d848b1161 0x13142608063094e 0x27ea040c3610556) (w 0x12cc218839d0346 0x19cc349868d0962 0x68c25389a6810f 0x1a340438a0100c6)))))) (q (q (q (q (q (w 0x2804031408786c2 0x18e1b08b070746 0x130c22381a3027d 0x1a3404383170102) (w 0x153c07b80630a1e 0x1eb438b879d06c2 0x143c4d440a7833a 0xfd434680550836)) (q (w 0x122c0d1846b031e 0x26c6f640b588da 0x1004202835b01ee 0x7c43d40bb8002) (w 0x122c235818f0cfe 0x16c400340c788da 0x2d428889fc8197 0x10e426285a10916))) (q (q (w 0x67425a84b30892 0x11c6d640b58a9e 0x27f41d540479136 0x13042d0848b0a22) (w 0x2d402e8047098a 0x32c18b82f90416 0x11405383e30a9e 0x37cc3b5800d09c2)) (q (w 0x6743fc87ad0e2e 0x173c4bf4047800e 0x8d42ae40a785a6 0x1ab426284c1014e) (w 0x1f5418b89590496 0x1f4c3dd871f100a 0x1c022800d0ee2 0x1d1c4e383ec816b)))) (q (q (q (w 0x1862065c361096a 0x15fc08b85850cc6 0xe8c25387d908f6 0xaac1b080cb0736) (w 0x1304262872b0f8e 0x2cc04d87488197 0x82c35680cb0f52 0xc5c4ac82f90496)) (q (w 0x3ddc35f8d310fc2 0x4dc0c887970eee 0x1c05a8047008a 0x1d1c256847a8137) (w 0x2dc6d140cb86c2 0x6040c181550196 0x11409b81990322 0x2de00380b5008e))) (q (q (w 0x61408a80e91809 0xb94031895f074a 0x21c28740cb8872 0x3dc3e587e500c6) (w 0x18e2a787ab16b2 0x21e18b842d12b1 0x130c1d280c70195 0x12cc258854f0fca)) (q (w 0x31c0438768818f 0x2d404d80b700c6 0x21e0068007008a 0x122c18b80a70ab9) (w 0x130404085a10ed2 0x2dc0318087098a 0x26c2a787e5008a 0x2060068007016a))))) (q (q (q (q (w 0x21e2908c810031 0x26c05b80630102 0x340038045016a 0x1b843cd80a880c7) (w 0x4dc0cc81910d82 0x18c0038045008e 0x111405d869a8103 0x109405984d1012a)) (q (w 0x1d9c35586cd0162 0x122c4bc883a812b 0x256427b80a706be 0x10e41cd8095062e) (w 0x1f9425884b3085e 0x183c08240958a9e 0x168424585110b3a 0x64404a84c50982))) (q (q (w 0x153c1f1819d0332 0x2dc0318081010e 0x11c02281370136 0x1e0068007016a) (w 0x1d52022ccc709d1 0x1c5c3d6879d006e 0xd143bc40378ed6 0x18e0478072808f)) (q (w 0x254a039ce9d008d 0x1cbc20a87ef015e 0x32dc25d8eab0f96 0x1ce0398eab0f56) (w 0x203a040cc21106d 0x1daa043cd6f1966 0x1cc04ac7f903b6 0x104c207867e8137)))) (q (q (q (w 0x26c03980368153 0x1ce28b81c4806f 0x1f6a04dc2df0f25 0x1cba057c7bf007a) (w 0x6d40dc8723186e 0xacc0d9807c8163 0x1ea203ec255029a 0x105c21e40b59b2e)) (q (w 0x4340da80b8816f 0x254a05cc01d1d1e 0x1c2c3b68769004e 0x62c02d8aa8804f) (w 0x3c0d840bb811a 0x321c3b440c78012 0x208c3b340cb8ee2 0x366000850281a3))) (q (q (w 0x13fa06fc001080d 0x420440e38002 0x3a6000840481cf 0xf52076c0011251) (w 0x447c40f58002 0x3e6000862881ef 0x1e0a07dc0010edd 0x43d741018002)) (q (w 0x4160008a528207 0x211a086c0011acd 0x452c41118002 0x1a600080688233) (w 0x2a6a090c001189d 0x475e41258002 0x4b600089848257 0x4ca097c00105e9))))))) (q (q (q (q (q (q (w 0x456a41318002 0x4d60008a948267 0x8a000c0010179 0x144c01140bd8afa) (w 0x4f653580228277 0x8a09fcaf10045 0x1c14011414395d2 0x52e5cb8022828f)) (q (w 0x8a0a6c7870045 0x16d401141579106 0x586659802282b3 0x8a0b2c8a10045) (w 0x1cd40114105820a 0x436086802282cf 0x8a0b4c7d70045 0x390c01141799616))) (q (q (w 0x5f6407802282f7 0x8a0bfc8310045 0x295c01141839c5a 0x4960928022830f) (w 0x8a0c9cdcb0045 0x245c0114197954e 0x66e48f80228333 0x8a0d0c8c10045)) (q (w 0x190c01141a38dce 0x6e636e80228363 0x8a0decde90045 0x26c401141c39826) (w 0x5de0bb8022838b 0x8a038c0710045 0x15d4011417182e2 0x74e0fa8022838f)))) (q (q (q (w 0x8a043c0870045 0x124011409b8136 0x8e04080228093 0x348a040c343018d) (w 0x62a063c7790b86 0x77c04241d58172 0x1dc44ab89a30cde 0x41c23d40858366)) (q (w 0x45c029814f086e 0xf8c38589571346 0x1db40428dfe83b7 0x146c2d440858e16) (w 0x45c06541e18a42 0x76e0ed80368197 0x44c31784f303a9 0x78461c8a3d0626))) (q (q (w 0x1cbc3dc803504aa 0x9542b381e1007a 0x554309403583b6 0xd46ea85b10227) (w 0x69e0d3812e806b 0x45c702867d0d55 0x7560038767006a 0x246c36681a90d55)) (q (w 0x32a0f1cda910ea 0x2e40c440cb83aa 0x78401e8d2b1a82 0xf6065856704aa) (w 0x1d9c2ea812f0d55 0x350405240b98322 0x188c3ac8092814b 0x44c05240938322))))) (q (q (q (q (w 0xf400380350172 0x115c1cd83ac807b 0x105c3a580e9087a 0x25a425e840b0832) (w 0x17943558f89068a 0x1de43b6870b007a 0x9c4ab40cb800e 0x14d2013c76b0196)) (q (w 0x171c29485970042 0x6341248053100a 0x287c16383170032 0x6dc15382a904a6) (w 0x287c00c82c700b2 0x159c1f180ad062e 0x1c013803d0bca 0x4b40034027806e))) (q (q (w 0x75c29b4027804e 0x15429481df0042 0x25640c782f904a6 0xc5c38b81170ff2) (w 0x13846ea85b1033a 0x125201ec02707c6 0xf6c29886830aa2 0x25d410e8431011a)) (q (w 0xaac4bc847b031e 0x67408b87f912b2 0x36ac093836105ca 0x13846ea85b11b5e) (w 0xf400380270bca 0x1b82013c007025a 0x6cc04f403d9d32 0x7841998a910626)))) (q (q (q (w 0x34013405584aa 0x16605082b2801b 0x328a04fc53f1939 0x4b401a40a19f12) (w 0x24c0e34035801a 0x205c00a40938c46 0x240078013067e 0xf3447940938126)) (q (w 0x208405e83588197 0x7147c18b6f0196 0x20541c78961029a 0xd4152800d017b) (w 0x340968037004e 0xc5c3fc80288197 0x2f41c785b1033a 0xa94013800d006a))) (q (q (w 0x3409680cb1baa 0x82c05086aa801b 0x289a013c7790dde 0x7c2824029858e) (w 0x268c4ab889d02a2 0x3a201ac25503c2 0x22ec7c4840b0736 0x1dac3bc86ab008e)) (q (w 0x11e0068f570ee6 0x11c00680b10069 0x14246884035806e 0xd46d684e11baa) (w 0x943e94035801a 0x11e18e8a26804b 0x17402380290665 0x1dcc3bc86ef1176)))))) (q (q (q (q (q (w 0x343b687711eae 0x1b6400086f88053 0x94165804d0c46 0x3634152878b00aa) (w 0x3401a8255015e 0xb9401940258052 0x9540f08baf022e 0x960068029004a)) (q (w 0x2e43bb8e89018d 0xa60128035054a 0x1aea019c093000d 0x6443c78e87025e) (w 0x1c0528a9300ab 0xd40198255175e 0x9600680250052 0x255c0a8801f00f9))) (q (q (w 0x7e44e81171346 0x461988751155 0x1d9c16282cb0d9a 0x2f72000c6230ef2) (w 0x255c0f186ab025e 0xa63b3800703b6 0x94014852b003d 0x375405c8006803f)) (q (w 0x954198866e804b 0x1b0200fc01f004a 0x6443cd8dc1025e 0x139c22685d08053) (w 0xe0c4fe40339172 0xcc2a9841909d6 0x226418e8a1b0d2e 0x1c2c3b580070bca)))) (q (q (q (w 0x404240338eda 0xcc003858707c6 0x7c00687730ef2 0x41d187688003) (w 0x255c0298a270ada 0x226418e85871346 0x1db438580070bca 0x1de40068773003e)) (q (w 0x255c02d80468003 0x14ac28688bb0ad6 0x286c34785870002 0x7c00385e51132) (w 0x34385876d0ee6 0x117407140018ef2 0x601280008067 0x642f280b10199))) (q (q (w 0x1c006801f062e 0x7c1118001015a 0x1c2f2800d0002 0xc5c25e889a804b) (w 0x19ba01acdad0b62 0x1ee42e382c7049a 0xd438b87ad199a 0x3400385e5004a)) (q (w 0x33a012c001003e 0x40c03a84b7047e 0xd62508623034a 0x1bec37a86e3043d) (w 0x34402680350e02 0x94000801f054a 0xd600680070bca 0x6436d86c5043d))))) (q (q (q (q (w 0xd401e83170466 0x7c00080070bca 0x262c1574035801a 0x12dc143824d01c6) (w 0x6430e88af0b8e 0xa402a83170b0e 0x1c2f286230162 0x94000801f054a)) (q (w 0x600680350322 0x43a681630ea9 0x21c4728d4a801b 0x1aac38689691f12) (w 0x20ba00fc5af0ef2 0xe6c7b140258116 0x7c012803581f2 0x2540068f850b5e))) (q (q (w 0x9c3b8403d801a 0x16bc01a40278ee6 0xd601e800d004e 0xc5c21f8019017d) (w 0x1ae435d86c10b0e 0x62c0a880b107be 0xd40458f890d66 0x1daa013c03d004e)) (q (w 0x1d0200fcf85003e 0x82c635403585c2 0xc5c00c8a1f1946 0x7c01a80011ef6) (w 0x16bc0138f8516de 0xf6095800d000e 0xd144b48935016d 0x1de43b58587097a)))) (q (q (q (w 0x1363b687730ee2 0x624064801d009d 0x62027cd411a56 0x2ed4027821f062e) (w 0xe6c0268223042a 0x16bc2f2803d01f2 0xf60038027001a 0xf40068025003d)) (q (w 0x25c47c48014803f 0x7c012804c809f 0x1c01385e5007a 0xcca012c091003f) (w 0x1aac02482c5099a 0x21e47768f8912e2 0x7c01285af1d5e 0x7c776800c804b))) (q (q (w 0x3ad407f818c804f 0x9c045804f04e2 0x7c00680250b5e 0x3e244728086801b) (w 0x16bc4198daf03b2 0x40068079021a 0xe6c0628c7a803f 0x20cc2708f8901f2)) (q (w 0x4cc08c40258b5e 0x5f40bb80279946 0x3e240b080250e2a 0x36b4003869b1066) (w 0x3403c85af003e 0x2ac03c401f8002 0x4b4006801f0002 0x7e01b800d800e)))))))) (q (q (q (q (q (q (q (w 0x207c3d58d05121d 0x1e82012c54f1e22 0x35445224037816a 0x397c01b836100c2) (w 0x1c096801e806f 0xf632d81d2803f 0x80a024c4e106c2 0x4468784fd02d6)) (q (w 0x76408d80eb11ca 0x36ec6d581910092 0x26c215800d05c2 0x403c80070332) (w 0x257a024c01f1b5e 0x153407f82791296 0x14c416082bd04c6 0x36b458e850903ba))) (q (q (w 0xd846d782e10092 0x1c00684e11b56 0x126000801f00f2 0x13608e8ecd0581) (w 0x13401a803d03b1 0x8a01acdaf05c2 0xb8402681d90e2a 0xd8401a869b1b5e)) (q (w 0x1e400684e11b56 0x1243a0801f0002 0x7c03c8daf05c2 0x482011c0070002) (w 0x128456e80fb08c6 0xd6311812f1b62 0x1e400381910046 0xd62011c001003e)))) (q (q (q (w 0xb845948bad01ea 0x3bc31181010942 0x64400688331b4a 0x400f8079000e) (w 0xf42c08022807b 0x400f80791b5e 0x64401e8035000e 0x400f8079000e)) (q (w 0x1e3c2c2880a8047 0x102c25b8b070b3a 0x188c06c80e30a9a 0x1c0aa84a11d6e) (w 0x1e40c8831903d6 0x1df43b38001003e 0x2c72000c023001a 0x1e3ea87db16b2))) (q (q (w 0x1f82006c2ed0001 0x2a5a00fc7d30dde 0x1f643ed8b731152 0x33344b140238eba) (w 0x268c35440358f62 0xd601a87b2807b 0x2024c2670001 0xc8c000404d84ca)) (q (w 0x14e6658000809f 0x202dc3930001 0xbfc000405d8606 0x1d60ae800080c3) (w 0x203ec15b0001 0xc2c0004085860e 0x2461848000810f 0x204ac30f0001))))) (q (q (q (q (w 0x3412d409b860a 0x2ae1378000814b 0x2056c9b70001 0x9cc00040af8572) (w 0x2d613680008163 0x205bc2fd0001 0xc0400040b9864a 0x2fe2f38000817b)) (q (w 0x2062c89f0001 0x11d400040c78886 0x33609d80008197 0x2067c7750001) (w 0x16dc00040d194da 0x38e6fb800081b3 0x2075c1430001 0x1ccc00040f58e36))) (q (q (w 0x3ee0a5800081f3 0x2080c6450001 0x1a8c00041038c9a 0x44e46e8000821b) (w 0x208dcb3d0001 0x594000411d82ae 0x49e67880008243 0x2095c7a70001)) (q (w 0x59c000412f8f86 0x4ee6f280008267 0x20a1c1690001 0x35c000414b9bae) (w 0x536415800081af 0x20a8c17b0001 0x219c00041558c4e 0x56e0bf800082af)))) (q (q (q (w 0x20aec8930001 0x1a400041618436 0x58e300800080d3 0x18c20b2c8e30001) (w 0x23c40004167801a 0x5ae47a800082d3 0x20bbc9110001 0x248c000417b8342)) (q (w 0x30e061800082fb 0x20bfc6fd0001 0x22dc00041998346 0x68e0d880008343) (w 0x2005c00b0001 0x42c00041a5837a 0x6c66af80008217 0x2038c0710001))) (q (q (w 0x340cf416f82de 0x5c60b88000833f 0x2094c1290001 0x3410741b38432) (w 0x613b8000837b 0x632006c00d008d 0x514428404797c2 0x1f646cd87e0838f)) (q (w 0x7563ff8ca283a7 0x1d5c3b181410dd1 0x22c0c541418e0e 0x35240b141d78486) (w 0x3b340eb41d985be 0x1d8c33385a683af 0x255c0a041db95be 0x77e01d81188283)))))) (q (q (q (q (q (w 0x1f520f0c7ff1ef2 0x36d20f1c587128a 0xc4404341e583ba 0x14940f6407b80f6) (w 0x7540df41e7890e 0x1e7a0dfc0cf012a 0xd143b141d5850a 0xe8c3ec41e98e72)) (q (w 0x3b6a0f5c1d30f52 0x5ea0f7c20b00a6 0x22c0b041f18856 0x1ffc0ef41f38316) (w 0x214068805b0326 0x77e0a281f281a3 0x9a075c8c301d5 0x7ce4d1808b03c2))) (q (q (w 0x43c08a87070a51 0x6244ab818b00ae 0x16541e24057948e 0x43e20a895312da) (w 0x19741fa41f583aa 0x11fc14080a50742 0x363445d85a7090a 0x1d7456f876303da)) (q (w 0xafc21b81f3029e 0x2fc1f1891500ae 0x6fa02bc42b02f6 0x15c05f805303be) (w 0x9c1d886c0814b 0x2fc3b189a30116 0x105c2c3843c83db 0x12140f987570eba)))) (q (q (q (w 0x7b41a28969097a 0x179405687c1017e 0x1c720f6c69b01b2 0x6fc06887d100c2) (w 0x29434d81ed01a3 0x15e00d80bf00ae 0x18c052c0c90379 0x1eac59585090176)) (q (w 0x10ac0bd87d50fb6 0x7b669b89648177 0xf9c08341f3882a 0x53c0a984af08f6) (w 0x42421b81171346 0xd1425e81f3036a 0x10ac0bd81e90176 0x15c09481e88177))) (q (q (w 0x32420d8338820f 0x254c032806312da 0x1cbc3ed87ab1656 0x34dc21e414f83aa) (w 0x7d41a284bd082e 0x8a424281d5029e 0x17940f48957022e 0x6c02b80bb020e)) (q (w 0x2ee7c4816080af 0x1d5202bc19d00ad 0x62a083c0570252 0x34045889b0956) (w 0x29d410583a91946 0x1ee43d987ad006a 0x192c22d8956806b 0x22640b8831d002e))))) (q (q (q (q (w 0x6c2f287b9006a 0x41c3d987170f5a 0x20ca01ac0570eaa 0x14da05dc0350176) (w 0xd840bd850703ca 0x1ec402980bb0f3a 0x10dc08640bb80ae 0x11ec0ac84c70f82)) (q (w 0xbc01c80050762 0x464013835b0076 0xbe05f8f890242 0x1ca41bf840f1e49) (w 0xd842b9895f0e8e 0x20cc017879d17ae 0x45c05d87b31b5e 0x1ec43d68717006a))) (q (q (w 0xbe00d80570eaa 0x1f6c59585090149 0x73201ac0650faa 0x14ba01cc07500fa) (w 0x3a41cd890d086a 0x13a43a58f890816 0x1efc68a87db0d76 0xee215817b0e46)) (q (w 0x1bbc44d83a90019 0x142436084bd1176 0x9c0578ca2801b 0x26a02bc5af1f12) (w 0x2961058311028a 0x5ec48a80570019 0x14ba006c03b0856 0xd1445c874b0b92)))) (q (q (q (w 0x1c7c3dd87d5097a 0x20ca006c03b001a 0xb6c0b1403b80ae 0x76405682390f82) (w 0x5ec01d800c8177 0x15a006c02f0856 0x34359842b02f6 0xaac214400d805e)) (q (w 0x10341b08c8700e6 0x1c8c3e787a5082a 0x2944eb403b83aa 0x3bc40f6824b1a72) (w 0x8420d4073975e 0x2c1419c80c90b2a 0xe8c569806512da 0x754039841512a6))) (q (q (w 0x10ac0bd800d0076 0x14241b281bc8043 0xe8c394403b8746 0x13846d58361086e) (w 0x19401d40739b5a 0x1ecc5eb879d0192 0x3403980210f62 0x5f2006c42b02f6)) (q (w 0xc4447040218d36 0x5bc0d9806b028a 0x14c02881550202 0xbc00680210156) (w 0x8625f89d6801b 0x76a017ca1106dd 0x9c21b808b1346 0x397a01dc1f1015e))))))) (q (q (q (q (q (q (w 0x78401d407397c2 0x27201dc0af03e2 0x2760f6802303c6 0xee0f8803b0416) (w 0x6640f8807b0045 0x3ec4b5403b8076 0x296045803c80f7 0x3263548f3b0d7d)) (q (w 0xf60458f890079 0x78402980af004e 0x22fa074c053015e 0x45c5f2819f00c6) (w 0x1d8a07dc9a31942 0x82c01d80fb00f6 0x2bc02980e90772 0x268c0a4806c80f7))) (q (q (w 0x3a6045806d8316 0x6fa07dc00d02c2 0x272c3a94107817e 0xb43ae86e90ec6) (w 0x34090cc8d0233 0x3ec0438311020e 0xee01d807b0332 0x1d7203dc3a705d5)) (q (w 0xea03bc76100ee 0x336c01340fb83be 0x62c4ab808b005a 0xec00680bf028a) (w 0x255c08c402d81f6 0x51401680fb020f 0x212016c00d0076 0x35e403c402f805e)))) (q (q (q (w 0x30c0aa81170496 0x231201dc02d00f2 0x3ee09b80c380fa 0xb402981f10076) (w 0x1ae437786c08077 0x11ec1ad81351f12 0x1e40118117086e 0xb401d81198416)) (q (w 0x53e79e80948253 0xb403c81290372 0x5603e80148253 0x328c3ff8f891b4a) (w 0x2fc01d81290232 0x7841864119805a 0x2fc01d869b02fe 0xec04e81198232))) (q (q (w 0x8c012834c813b 0x82c0a781988047 0x960168079013a 0x940a2802300fd) (w 0xec08c802d001a 0x6941d887c08047 0xb340cc4025815a 0x1343378cc1004a)) (q (w 0x1e40bf871d0496 0x8c01d869b005a 0x92c02e8058813b 0x45c0c7808b0e3a) (w 0x2740a2813700fa 0x1e401d869b0046 0x8e006812d005a 0x7b4643833b0f9d))))) (q (q (q (q (w 0xee096800c805b 0x2f345ea831b0e61 0xe8c74240598f7a 0x1a204ec9d7148e) (w 0x46601183e303e2 0x5340d8842b118d 0x34018816102aa 0x2382094c0530046)) (q (w 0x40418881b30156 0x10ac0a5805100d6 0x8c006803101d6 0x4a40a2811900a6) (w 0x35240d882bc8063 0xccc1628147017e 0x16bc188804f0172 0x3ae01185af0266))) (q (q (w 0x26405f88eb004d 0xf8c03480310b5e 0x9a075c0eb0046 0x8c2d780af0176) (w 0x3f424b80328203 0x6ac0dd82db01ee 0x3fc57a82c302a2 0x16bc013808b031a)) (q (w 0x56c1f180690c46 0x3402b81010136 0x8c07581d90062 0xad43904033817e) (w 0x40401980b50326 0xc400680eb0c46 0xce01183e300d2 0x3e2415e82dd01dd)))) (q (q (q (w 0x2dc3e080271a92 0x6c202bc5af015e 0x15c04a8ca312e2 0x4c4099804f0172) (w 0x8c2d780310066 0x15e28c83328067 0x192c538808f07ad 0x1640ad827b0132)) (q (w 0x2b403280571a92 0xc4410581ed0b2a 0x2cac01584e480af 0x2fe425a807f0826) (w 0x10dc0c28181022a 0x24540f68595005a 0x245410580570057 0x244155869b02fa))) (q (q (w 0x5f410581ed001a 0xda016c69b0046 0xccc162815101fe 0xde011869b02fa) (w 0x192c22d823d1ed1 0x165401a8037063a 0x1a6c011817d122a 0xaac01540378062)) (q (w 0xcc016402b83da 0x23b401b402d8062 0xb407a81b1002e 0x2bc0be81ed0056) (w 0x1a6c006820b015a 0x5e01180310066 0x352407c84b9000d 0x21c188814d03ba)))))) (q (q (q (q (q (w 0x25c32d81b0800f 0x92c5f880070486 0x5c0a68199012a 0xec01180310066) (w 0x62c00e8188800f 0x7600f87d8802f 0x3e2403e8da50315 0x16bc01381a50116)) (q (w 0x1c0a280310046 0xc7c25c401f815e 0x3b3c0d2402d8132 0x3fc01a802d00fa) (w 0x7b40158189002e 0x514006801d003e 0x8c003805d0416 0x1f4409740178062))) (q (q (w 0x1a6c01180170256 0x5e00380af0062 0x7600b81c7000d 0x9c0988f890029) (w 0x1c2d7801d024a 0x20a00ac0310046 0x21200ec333058a 0x1c0a2801d0622)) (q (w 0x3ba00ec023002e 0x1640e4813f0082 0x8c0b6804f0172 0x1d403e81910062) (w 0x65404c8085000e 0x5600b8015003a 0x1c2d781250361 0x371a00ec023002a)))) (q (q (q (w 0x6c403a801f813a 0x1c00b814503ae 0x8c0188015003a 0x1fc4568b2a804f) (w 0x9c5d78437148e 0x3400a824b003a 0x1e0188007028a 0x1c0558515005d)) (q (w 0x5c018869b0046 0x39ac64e40078076 0x323c4cc8858801b 0xd6c006815b1496) (w 0xc4401e8333026a 0x292c0518858801b 0x5540068090802b 0x541ad8134801b))) (q (q (w 0x1c00688331f12 0x2cc72d400d82aa 0x323408b81890352 0xd6c03980770af6) (w 0x5e188803d026a 0x97200ec99900ed 0x7604c801d063e 0x340aa80170121)) (q (w 0x8e0ca8088802f 0x152c1ad83f900bd 0x46c3e08e6b0386 0x8c1cf80ad000e) (w 0x3400b815507c6 0x37c28e8544801b 0x5e3da836d0ffe 0x1c1cf800d034a))))) (q (q (q (q (w 0xf464e400d82aa 0x9c29f8134804f 0x5fc0aa802b807a 0x15ac2c386c0805b) (w 0x39ac64e8f890d76 0x141c016813700e2 0x341f781a502fe 0x361058155000e)) (q (w 0x323402780250d7d 0x2441888077003a 0x2a4c35d401d82aa 0x13c01286b10d82) (w 0x24400e81950132 0x1ea00ec155001a 0x1f1c39581d300c6 0x323445f88a9058e))) (q (q (w 0x82c18880770666 0x740608155001a 0x1aec11e86b0805b 0xb4048402f8d82) (w 0x2f940ee8aba805b 0x82c00381eb059a 0xb403c8155073e 0x76006801d000a)) (q (w 0x554105812103d5 0x3400d80910622 0x1f6c05381668037 0x2caa016c1b70f7e) (w 0xb42b7856b0b0e 0xbc012866f0182 0x82c64e81a3059a 0x141c0aa80790622)))) (q (q (q (w 0x13c3e08e6b0c22 0x1c0568091026e 0x13c30885071bb6 0x74048801b026e) (w 0x2540aa820b001a 0x1c0e281a4801b 0x1d5200dc053073e 0x79c0d1401d9116)) (q (w 0x7400a835b026a 0x3a40e1401580a6 0x39ac00a8053073e 0x6c05680490f82) (w 0x56003800d0496 0xe7c00381af0349 0x39ac55d401d80a6 0x7400280490f82))) (q (q (w 0x14c1cf80ad000e 0x3ba00ac00d002a 0x1c0c4098f890272 0x1f0473581870386) (w 0x6c06a804901b6 0x14c1cf80ad000e 0xb340f5401b8322 0x6c029820b0cde)) (q (w 0x34125801500f2 0x2c401280c8802b 0x341258015009a 0x1440368624802b) (w 0x1da00dc1610116 0x328c18881a3191a 0x6e00d8015010e 0x59400880b90bf9))))))))) (q (q (q (q (q (q (w 0x6c00a80870342 0x6e00a8007027a 0x34125883d0d51 0x328c08e81dd0346) (w 0x1c6da87b50376 0x3600d8015019e 0x2644ab873f00ed 0x1c00b81a500fa)) (q (w 0x340a28053073e 0x14c00681450212 0x69403e85fc802b 0x14c1cf8007002e) (w 0x2f940ee81c2802f 0x45c0c7808b059a 0x5403c801703ee 0xe7c0068145000e))) (q (q (w 0x843aa401580a6 0x5e0c481170dd2 0x6943e880530055 0x1c00a800d07de) (w 0x51408386248037 0x6c0288053001a 0x50c066871c8037 0x63c04580bd00fa)) (q (w 0x1e40a2805d022e 0x5400d8137001a 0x1f403a8b6e802b 0x7600288c48037) (w 0x8600a81c70019 0x17f2015c19d024d 0x8400a800d0186 0x4ec51f8698805b)))) (q (q (q (w 0xbe0a2807d00ea 0xb400680fb0041 0x1c0c75c400d802a 0x14c6da40159d5e) (w 0x3400a8eaf073e 0x28443764015800e 0x5a40bb822d069e 0x3143e08c9d02d6)) (q (w 0xf8c08180cb02ba 0x2bc75780ad00d2 0x8b40b48c9c8043 0x387405780210336) (w 0x1c0068eaf002a 0x210c6f186d0801b 0x5a00ac1ef03d2 0x188c08d806b0292))) (q (q (w 0x5e43e081a500a2 0x1c0068053073e 0x65c0034021815a 0xa8a016c053073e) (w 0x3c402784d50bba 0x24c6dd8daf1066 0xc60c88049001a 0x1540148a930045)) (q (w 0x2c0ce81ef034e 0xb40d280210062 0x14c1cf81790f82 0x2e0568007001a) (w 0x86029839f032d 0x1f040108039002d 0x2b4029839f02f2 0x2c0288623028a))))) (q (q (q (q (w 0x4e200bc00d000e 0x203401f80f301ca 0x36ec6d788330072 0x14431180170322) (w 0xe7c0bc87c10016 0x340038053015a 0x132c4b881ca8017 0x4405c8086802f)) (q (w 0x840ad80008043 0x60058007027a 0x188c035888f13b9 0x6000800d00a2) (w 0x196c54e84e90d65 0x223c19481cb0996 0x64087887e8043 0x132c0458ea30316))) (q (q (w 0xc4469c80210022 0x6840004011911e 0x2b141f940198016 0x6ec34c81750746) (w 0x1c03e80750276 0x2c0e380188043 0xa63da8db48047 0x3405080931065)) (q (w 0x14400d82b6805b 0x3400580290046 0xbc00f401b800e 0x40a2801b005a) (w 0x1c00580290046 0xe40968dba8003 0xa401180010032 0x6003800d0016)))) (q (q (q (w 0x2e0038e6b004d 0x3274406808b0029 0x1f0409680ad0412 0x2c1b8838b015a) (w 0x8ac1ad85591cd6 0x1c00680ad0f82 0x2a740228eda8017 0x8ac005836d0762)) (q (w 0x4b410580ad0f82 0x1c000810b001a 0xf2c42286088017 0x5e411585591e02) (w 0x16c4b8808702b6 0x560038ca3012a 0x5419481cf0021 0x34096805b12e2))) (q (q (w 0x328c04380950216 0xa400080070016 0x62200cc0070016 0x52c068401b97c2) (w 0x19c02d80850652 0x7e00381831946 0x11a011c0b90285 0x3840698111023e)) (q (w 0x18426580170116 0x401181cf025a 0x6a00bc00d10a6 0x14e42fb85f9111a) (w 0x41444a853f168a 0x72c0c9806f01da 0x6b400b8113010a 0x28400f81cf0046)))))) (q (q (q (q (q (w 0x3409680510306 0x51400380010216 0x8200bc00b0032 0x39ac121401b8296) (w 0x21402d812300ce 0x38a00fc0070652 0x6c00f81cf0022 0x1c085800d025a)) (q (w 0x400b800b0032 0x2e00c800b003a 0x1f042b5850702f1 0x1c00a80230416) (w 0x25c01282428023 0x1600380050f6a 0x161c002802b0021 0x4dc4198dad0b62))) (q (q (w 0x42c006812d0016 0x4d2002c0070002 0x6840858f89013e 0x34000800501b2) (w 0x5cc730400b800e 0x502008c1ad072a 0x4400581ef0292 0x43409681c101ba)) (q (w 0xc440d080af018a 0x1c403580d7053a 0x3400280d903a2 0x292005c00100a2) (w 0x68400580cd1226 0x3400280d9000e 0x21840ab400b8002 0x7a416289468023)))) (q (q (q (w 0x82c2208edb08b2 0x134096804f010a 0x2c00883ef01c2 0x34002810d0216) (w 0xc0af8001000e 0x43400580e10022 0xe000800d000a 0x4dc6d7804f1531)) (q (w 0x14026826b0006 0x60068001025a 0x3abc64e80bb1b69 0x6003800d0002) (w 0x2400040038686 0x1e1a08000800b 0x2004c33d0001 0x4c000400b801e))) (q (q (w 0x3e19f8000801b 0x2008c70f0001 0x3402140138f0a 0x11da002c00b000a) (w 0xdcc02589d90896 0x54c209840f06c6 0xe8c0c78b0507e6 0x4c00882ab022e)) (q (w 0x1e3c3a88efd0017 0x43be80811bfa 0x160018009000a 0xd842b980a908f5) (w 0x2c046808f022e 0x4400980810f1e 0xc6c3cd400b8002 0x1e3c0058751018e))))) (q (w 0x143c5877d0102 0xe00380030002 0x16007800901ce 0xe0028f890005) (w 0x186af0001 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z898 := (m.upC 17 0 [25, 49] (by decide))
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
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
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
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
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
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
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
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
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
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h24 h31 h32 h43 h45 h55 h56 h59 h61 h79 h95 h107 h109 h119 h123 h125 h126
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u88 := (R u24 Z1182 24)
  have u23 := (R u56 (R u32 (R u24 Z1191 24) 32) 56)
  have u22 := (R u56 (R u32 (R u24 Z1197 24) 32) 56)
  have u20 := (R u56 (R u32 (R u24 Z1200 24) 32) 56)
  have u8 := (R u56 (R u32 (R u24 Z1202 24) 32) 56)
  have u96 := (R u32 Z1606 32)
  have u34 := Z1712
  have u98 := Z1713
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u56 (R u32 Z3273 32) 56) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u191 := (R (R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63) u64 64)
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u214 := (R u191 Z3885 191)
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u143 := (R Z3465 u213 213)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u166 := (R Z3671 u206 206)
  have u167 := (R Z3684 u211 211)
  have u171 := (R Z3719 u209 209)
  have u173 := (R Z3735 u207 207)
  have u176 := (R Z3758 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2577759 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u82 Z1000 82),(R Z2005 u119 119),Z3115⟩,⟨Z288,(R u18 Z1297 18),(R u43 Z2226 43),Z3725⟩,⟨(R u15 Z513 15),Z1481,Z2485,(R Z3960 u126 126)⟩,⟨(R u15 Z725 15),(R u34 Z1811 34),(R Z2751 u125 125),Z4086⟩⟩,⟨⟨(R u1 Z101 1),Z1064,Z2042,(R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127)⟩,⟨(R Z347 u79 79),(R u82 Z1334 82),Z2268,(R Z3896 u8 8)⟩,⟨(R (R Z561 u79 79) u107 107),(R Z1525 u22 22),(R u34 (R u18 Z2561 18) 34),Z4006⟩,⟨(R u32 Z796 32),(R u45 Z1860 45),Z2920,Z4107⟩⟩,⟨⟨Z175,(R (R (R Z1177 u88 88) u95 95) u119 119),(R (R Z2112 u107 107) u109 109),Z3417⟩,⟨Z406,(R (R Z1392 u95 95) u123 123),(R u45 Z2335 45),(R (R Z3917 u8 8) u126 126)⟩,⟨Z616,(R u98 (R u65 Z1694 65) 98),(R (R Z2641 u119 119) u123 123),(R Z4027 u23 23)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1912 34),Z2965,Z4144⟩⟩,⟨⟨(R u65 Z225 65),Z1262,(R u98 Z2158 98),Z3560⟩,⟨(R u65 Z450 65),Z1430,Z2448,(R Z3939 u126 126)⟩,⟨(R (R Z667 u79 79) u109 109),(R u43 Z1763 43),(R Z2696 u120 120),Z4048⟩,⟨(R (R Z938 u20 20) u23 23),Z1955,(R Z3016 u126 126),(R Z4167 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z1021 u88 88),(R Z2010 u119 119),(R Z3121 u123 123)⟩,⟨(R Z298 u66 66),(R u18 Z1305 18),(R u43 Z2230 43),Z3765⟩,⟨(R u43 Z521 43),(R (R Z1496 u95 95) u125 125),Z2499,Z3984⟩,⟨(R (R (R (R u15 Z747 15) u31 31) u47 47) u143 143),(R u98 Z1828 98),(R u56 Z2756 56),Z4091⟩⟩,⟨⟨(R u65 Z115 65),Z1072,Z2055,Z3318⟩,⟨(R Z352 u79 79),Z1344,(R u45 Z2283 45),(R Z3901 u8 8)⟩,⟨Z572,(R (R Z1552 u96 96) u126 126),(R u98 (R u82 Z2587 82) 98),Z4012⟩,⟨Z821,(R u45 Z1872 45),(R (R (R Z2934 u59 59) u61 61) u185 185),Z4112⟩⟩,⟨⟨Z187,(R (R Z1181 u95 95) u119 119),(R u34 Z2122 34),Z3493⟩,⟨(R u1 Z421 1),Z1397,Z2341,(R Z3922 u23 23)⟩,⟨(R u45 (R u15 Z622 15) 45),(R u98 Z1731 98),(R (R Z2645 u119 119) u123 123),(R Z4032 u23 23)⟩,⟨(R u82 Z901 82),(R u34 Z1922 34),Z2971,Z4150⟩⟩,⟨⟨(R u65 Z232 65),Z1268,Z2166,Z3613⟩,⟨(R Z484 u2 2),(R Z1442 u96 96),(R (R (R Z2459 u47 47) u64 64) u176 176),Z3944⟩,⟨(R Z694 u142 142),Z1769,(R (R (R Z2721 u55 55) u61 61) u181 181),Z4053⟩,⟨Z950,Z1965,Z3086,Z950⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1046 u22 22) u23 23),Z2016,Z3195⟩,⟨(R (R Z323 u8 8) u23 23),(R u82 Z1319 82),Z2235,Z3823⟩,⟨(R u43 Z528 43),Z1500,Z2525,Z3992⟩,⟨Z777,(R u98 Z1838 98),(R (R Z2800 u120 120) u126 126),Z4097⟩⟩,⟨⟨(R u65 Z125 65),(R u82 Z1108 82),(R u45 (R u43 Z2065 43) 45),Z3324⟩,⟨Z386,(R (R (R Z1366 u31 31) u59 59) u155 155),(R (R (R (R u45 Z2299 45) u47 47) u61 61) u173 173),(R Z3906 u8 8)⟩,⟨Z595,(R u32 (R u24 Z1623 24) 32),(R (R (R Z2615 u55 55) u59 59) u179 179),(R Z4016 u126 126)⟩,⟨Z830,Z1894,Z2947,Z4135⟩⟩,⟨⟨(R u1 Z195 1),Z1242,(R u34 Z2134 34),Z3500⟩,⟨(R u65 Z434 65),(R u32 Z1406 32),Z2368,Z3928⟩,⟨(R u15 Z632 15),(R u98 Z1737 98),(R u56 Z2653 56),Z4037⟩,⟨(R u82 Z907 82),(R u98 Z1937 98),Z2989,Z4155⟩⟩,⟨⟨(R u65 Z239 65),Z1277,(R u43 Z2185 43),Z3641⟩,⟨Z491,Z1455,Z2465,Z3949⟩,⟨Z715,(R Z1794 u107 107),Z2732,Z4059⟩,⟨Z961,(R (R (R Z1983 u47 47) u55 55) u167 167),(R (R (R Z3093 u59 59) u64 64) u188 188),Z961⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1057,(R u56 Z2028 56),(R (R (R Z3199 u61 61) u64 64) u190 190)⟩,⟨Z333,(R u82 Z1328 82),Z2262,Z3854⟩,⟨(R u43 Z532 43),Z1507,Z2541,Z4000⟩,⟨(R u32 (R u15 Z783 15) 32),Z1850,(R u56 (R u24 Z2875 24) 56),(R Z4101 u126 126)⟩⟩,⟨⟨(R u65 Z129 65),(R u82 Z1121 82),(R u45 (R u43 Z2077 43) 45),Z3375⟩,⟨(R Z402 u88 88),Z1375,(R u45 Z2330 45),(R Z3912 u8 8)⟩,⟨Z612,(R u34 (R u1 Z1668 1) 34),Z2623,(R Z4021 u23 23)⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z1904 u109 109),(R (R Z2960 u123 123) u125 125),(R Z4140 u126 126)⟩⟩,⟨⟨(R u1 Z211 1),Z1254,(R u98 Z2151 98),Z3524⟩,⟨(R u65 Z443 65),Z1423,(R u127 Z2416 127),Z3934⟩,⟨(R u45 Z638 45),(R u98 (R Z1745 u66 66) 98),Z2682,Z4043⟩,⟨(R u82 Z914 82),(R u98 Z1944 98),Z2995,Z4160⟩⟩,⟨⟨Z275,Z1286,(R (R (R (R u43 Z2195 43) u47 47) u59 59) u171 171),Z3661⟩,⟨(R Z509 u66 66),(R (R (R Z1471 u31 31) u61 61) u157 157),Z2478,Z3955⟩,⟨Z720,(R u34 Z1800 34),(R (R Z2747 u119 119) u125 125),(R Z4064 u126 126)⟩,⟨Z966,Z1991,Z3110,Z966⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1010 82),(R Z2007 u119 119),(R Z3118 u123 123)⟩,⟨Z289,(R u18 Z1299 18),(R u43 Z2227 43),Z3732⟩,⟨(R u43 Z516 43),Z1490,Z2486,(R Z3981 u23 23)⟩,⟨(R u15 Z726 15),(R u34 Z1813 34),(R (R Z2752 u119 119) u125 125),Z4088⟩⟩,⟨⟨(R u1 Z102 1),Z1065,Z2044,(R u127 Z3296 127)⟩,⟨(R Z348 u79 79),Z1337,Z2269,(R Z3898 u8 8)⟩,⟨(R (R Z563 u79 79) u107 107),Z1532,(R u98 (R u82 Z2577 82) 98),Z4007⟩,⟨Z814,(R u45 Z1866 45),Z2922,Z4108⟩⟩,⟨⟨Z184,(R (R Z1178 u88 88) u119 119),(R (R Z2116 u107 107) u109 109),Z3488⟩,⟨(R u1 Z411 1),(R (R Z1393 u95 95) u123 123),(R u45 Z2336 45),Z3918⟩,⟨Z617,(R u98 (R u65 Z1695 65) 98),(R (R Z2642 u119 119) u123 123),(R Z4028 u23 23)⟩,⟨(R u18 Z887 18),(R u34 Z1916 34),Z2966,Z4147⟩⟩,⟨⟨(R u65 Z226 65),Z1264,(R u98 Z2160 98),Z3561⟩,⟨(R u65 Z452 65),Z1436,Z2453,Z3941⟩,⟨(R (R Z668 u79 79) u109 109),(R u43 Z1764 43),Z2697,(R Z4049 u126 126)⟩,⟨(R (R Z940 u20 20) u23 23),Z1958,(R Z3017 u126 126),(R (R Z940 u20 20) u23 23)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1023,Z2011,(R Z3122 u123 123)⟩,⟨Z300,(R u18 Z1306 18),(R u43 Z2231 43),Z3771⟩,⟨(R u43 Z522 43),(R (R Z1497 u95 95) u125 125),Z2511,Z3985⟩,⟨(R (R (R (R u15 Z748 15) u31 31) u47 47) u143 143),(R u98 Z1829 98),Z2761,Z4092⟩⟩,⟨⟨(R u65 Z116 65),Z1074,(R Z2060 u120 120),Z3319⟩,⟨Z380,Z1355,(R u45 Z2285 45),(R Z3902 u8 8)⟩,⟨(R Z588 u140 140),(R u32 (R u24 Z1617 24) 32),Z2594,Z4013⟩,⟨(R (R Z824 u79 79) u96 96),Z1875,(R (R (R Z2935 u59 59) u61 61) u185 185),(R Z4113 u126 126)⟩⟩,⟨⟨(R Z190 u66 66),Z1235,(R u34 Z2128 34),Z3495⟩,⟨(R u1 Z423 1),(R u32 Z1400 32),Z2343,Z3923⟩,⟨(R u45 Z628 45),(R u98 Z1732 98),(R (R Z2646 u119 119) u123 123),(R (R Z4033 u23 23) u126 126)⟩,⟨(R u82 Z902 82),(R Z1929 u166 166),Z2972,(R Z4151 u126 126)⟩⟩,⟨⟨(R u65 Z233 65),Z1271,(R u43 Z2172 43),Z3632⟩,⟨Z486,(R Z1446 u96 96),(R (R (R Z2460 u47 47) u64 64) u176 176),Z3945⟩,⟨(R Z695 u142 142),Z1778,(R (R (R Z2722 u55 55) u61 61) u181 181),Z4056⟩,⟨Z951,Z1971,Z3087,Z951⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1051,(R u56 Z2017 56),Z3196⟩,⟨Z329,(R u82 Z1322 82),Z2240,Z3847⟩,⟨(R u15 Z529 15),(R u32 Z1501 32),Z2537,Z3993⟩,⟨(R u15 Z778 15),(R u98 Z1839 98),(R (R Z2805 u120 120) u126 126),Z4098⟩⟩,⟨⟨(R u65 Z126 65),(R u82 Z1109 82),(R u43 Z2067 43),Z3325⟩,⟨Z392,(R (R (R Z1367 u31 31) u59 59) u155 155),(R (R (R (R u45 Z2300 45) u47 47) u61 61) u173 173),(R Z3909 u8 8)⟩,⟨Z605,(R (R (R u32 (R Z1629 u31 31) 32) u64 64) u160 160),(R (R (R Z2616 u55 55) u59 59) u179 179),(R Z4017 u23 23)⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z1899 u109 109),Z2948,Z4136⟩⟩,⟨⟨(R u1 Z205 1),Z1247,(R u34 Z2137 34),Z3505⟩,⟨(R u65 Z437 65),(R u32 Z1407 32),Z2370,Z3931⟩,⟨(R u45 (R u15 Z633 15) 45),(R u98 Z1739 98),Z2655,Z4038⟩,⟨(R u82 Z909 82),(R u98 Z1938 98),Z2990,Z4156⟩⟩,⟨⟨Z244,Z1280,(R (R (R (R u43 Z2191 43) u47 47) u59 59) u171 171),Z3642⟩,⟨Z497,Z1464,Z2466,Z3952⟩,⟨Z717,(R Z1796 u107 107),Z2733,Z4060⟩,⟨Z962,(R (R (R Z1984 u47 47) u55 55) u167 167),(R (R (R Z3094 u59 59) u64 64) u188 188),Z962⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z1058,(R Z2033 u8 8),(R (R (R Z3200 u61 61) u64 64) u190 190)⟩,⟨Z336,(R u82 Z1329 82),Z2265,Z3866⟩,⟨Z541,Z1510,(R u34 (R u18 Z2551 18) 34),Z4002⟩,⟨(R u15 Z784 15),Z1852,(R u56 (R u24 Z2878 24) 56),(R Z4102 u126 126)⟩⟩,⟨⟨(R u65 Z130 65),(R Z1126 u88 88),(R u43 Z2080 43),Z3382⟩,⟨(R Z403 u88 88),Z1381,(R u45 Z2331 45),(R Z3913 u8 8)⟩,⟨Z613,(R u34 (R u1 Z1669 1) 34),Z2624,(R Z4022 u23 23)⟩,⟨(R u82 (R u65 Z859 65) 82),Z1905,(R (R Z2961 u123 123) u125 125),Z4141⟩⟩,⟨⟨(R u1 Z212 1),Z1256,(R u98 Z2152 98),Z3525⟩,⟨(R u65 Z446 65),Z1424,(R (R (R Z2430 u79 79) u107 107) u109 109),Z3935⟩,⟨Z650,Z1746,Z2683,Z4044⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1948 98),Z3001,(R Z4161 u126 126)⟩⟩,⟨⟨Z276,Z1288,(R (R (R (R u43 Z2196 43) u47 47) u59 59) u171 171),Z3670⟩,⟨(R Z510 u66 66),(R (R (R Z1473 u31 31) u61 61) u157 157),Z2482,Z3956⟩,⟨Z721,(R u34 Z1801 34),(R (R Z2748 u119 119) u125 125),Z4079⟩,⟨Z967,Z1997,Z3111,Z967⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u82 Z1011 82),(R Z2008 u119 119),(R Z3119 u123 123)⟩,⟨Z293,(R u18 Z1302 18),(R u43 Z2228 43),Z3742⟩,⟨(R u15 Z518 15),(R Z1494 u95 95),Z2487,(R Z3982 u23 23)⟩,⟨(R u15 Z729 15),(R u98 Z1826 98),Z2753,Z4089⟩⟩,⟨⟨(R u1 Z103 1),Z1069,Z2046,(R (R (R Z3316 u96 96) u120 120) u126 126)⟩,⟨(R Z350 u79 79),Z1341,(R Z2271 u107 107),(R Z3899 u8 8)⟩,⟨(R (R Z564 u79 79) u107 107),Z1534,(R u98 (R u82 Z2583 82) 98),Z4008⟩,⟨Z816,(R u45 Z1867 45),Z2932,Z4109⟩⟩,⟨⟨Z185,(R (R (R Z1179 u88 88) u95 95) u119 119),Z2117,Z3489⟩,⟨(R u1 Z417 1),Z1394,(R u45 Z2337 45),Z3920⟩,⟨Z618,(R u34 (R Z1729 u2 2) 34),(R Z2643 u119 119),(R Z4029 u23 23)⟩,⟨(R u18 Z898 18),(R u34 Z1917 34),Z2968,Z4148⟩⟩,⟨⟨(R u65 Z227 65),Z1265,(R u98 Z2161 98),Z3582⟩,⟨Z455,Z1440,(R (R (R Z2456 u47 47) u64 64) u176 176),Z3942⟩,⟨(R (R Z670 u79 79) u109 109),Z1765,(R Z2699 u120 120),Z4051⟩,⟨Z948,Z1959,Z3071,Z948⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1043,Z2013,Z3123⟩,⟨(R u15 Z315 15),(R u18 Z1308 18),(R u43 Z2232 43),Z3773⟩,⟨(R u15 Z524 15),(R Z1498 u125 125),Z2512,Z3986⟩,⟨(R (R (R (R u15 Z749 15) u31 31) u47 47) u143 143),(R u98 Z1836 98),(R u56 Z2767 56),Z4093⟩⟩,⟨⟨(R u65 Z117 65),Z1075,(R Z2063 u120 120),Z3321⟩,⟨Z383,(R (R (R Z1363 u31 31) u59 59) u155 155),(R u45 Z2294 45),(R Z3904 u8 8)⟩,⟨(R Z590 u140 140),(R u32 Z1618 32),Z2597,Z4014⟩,⟨(R (R Z827 u79 79) u96 96),Z1881,(R (R (R Z2938 u59 59) u61 61) u185 185),Z4133⟩⟩,⟨⟨(R Z191 u66 66),Z1236,(R u34 Z2131 34),Z3496⟩,⟨(R u1 Z424 1),(R u32 Z1401 32),Z2345,Z3924⟩,⟨(R u15 Z630 15),(R u98 Z1735 98),Z2647,Z4034⟩,⟨(R u82 Z903 82),(R u98 Z1932 98),Z2977,(R Z4152 u126 126)⟩⟩,⟨⟨(R u65 Z237 65),Z1273,(R u43 Z2174 43),Z3635⟩,⟨Z488,Z1447,Z2462,Z3947⟩,⟨Z703,Z1791,(R (R (R Z2724 u55 55) u61 61) u181 181),Z4057⟩,⟨Z952,(R (R (R Z1979 u47 47) u55 55) u167 167),Z3091,Z952⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1052,(R u56 Z2019 56),Z3197⟩,⟨Z330,(R u82 Z1323 82),Z2249,Z3848⟩,⟨(R u43 (R u15 Z530 15) 43),(R u32 Z1503 32),Z2538,Z3994⟩,⟨(R u32 (R u15 Z780 15) 32),(R u98 Z1840 98),(R u56 Z2871 56),Z4099⟩⟩,⟨⟨(R u65 Z127 65),(R u82 Z1119 82),(R u45 Z2070 45),Z3327⟩,⟨(R Z400 u88 88),Z1369,(R (R (R (R u45 Z2302 45) u47 47) u61 61) u173 173),(R Z3910 u8 8)⟩,⟨Z606,(R u34 (R u1 Z1663 1) 34),(R (R (R Z2619 u55 55) u59 59) u179 179),(R Z4018 u23 23)⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z1900 u109 109),Z2958,Z4138⟩⟩,⟨⟨(R u1 Z206 1),Z1248,(R u98 Z2145 98),Z3517⟩,⟨(R u65 Z440 65),(R u32 Z1413 32),(R (R Z2376 u109 109) u126 126),Z3932⟩,⟨(R u45 (R u15 Z634 15) 45),(R u98 Z1740 98),(R u56 Z2664 56),Z4041⟩,⟨(R u82 Z910 82),(R u98 Z1942 98),Z2991,(R Z4157 u126 126)⟩⟩,⟨⟨(R (R (R Z268 u2 2) u8 8) u22 22),Z1282,(R (R (R u43 Z2192 43) u47 47) u171 171),Z3644⟩,⟨Z498,(R (R (R Z1469 u31 31) u61 61) u157 157),Z2468,Z3953⟩,⟨Z718,(R Z1798 u107 107),Z2736,Z4062⟩,⟨Z963,Z1985,(R (R (R Z3096 u59 59) u64 64) u188 188),Z963⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1059,Z2039,(R (R (R Z3201 u61 61) u64 64) u190 190)⟩,⟨Z342,(R u82 Z1331 82),Z2266,Z3868⟩,⟨Z546,(R u32 Z1513 32),(R u34 (R u18 Z2557 18) 34),Z4003⟩,⟨(R u32 (R u15 Z787 15) 32),(R u45 Z1854 45),(R (R (R u56 (R Z2880 u55 55) 56) u64 64) u184 184),Z4105⟩⟩,⟨⟨Z139,Z1167,Z2100,Z3385⟩,⟨(R Z404 u88 88),(R (R Z1389 u95 95) u123 123),(R u45 Z2332 45),(R Z3915 u8 8)⟩,⟨Z614,(R u98 (R u65 Z1689 65) 98),Z2630,(R Z4025 u23 23)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1906 34),(R Z2962 u123 123),Z4142⟩⟩,⟨⟨(R u1 Z213 1),Z1259,(R u98 Z2154 98),Z3553⟩,⟨(R u65 Z447 65),Z1428,Z2435,Z3937⟩,⟨Z652,(R u43 Z1751 43),Z2693,Z4045⟩,⟨Z917,(R u98 Z1949 98),Z3007,Z4165⟩⟩,⟨⟨Z281,(R u18 Z1290 18),Z2223,Z3689⟩,⟨(R Z511 u66 66),Z1478,Z2483,Z3958⟩,⟨Z722,(R u34 Z1802 34),(R Z2749 u119 119),Z4080⟩,⟨(R u82 Z998 82),Z1999,Z3112,(R u82 Z998 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u82 Z1012 82),(R Z2009 u119 119),(R Z3120 u123 123)⟩,⟨(R Z296 u66 66),(R u18 Z1303 18),(R u43 Z2229 43),Z3756⟩,⟨(R u43 (R u15 Z519 15) 43),(R (R Z1495 u95 95) u125 125),Z2488,Z3983⟩,⟨(R u15 Z735 15),(R u98 Z1827 98),(R u56 Z2755 56),Z4090⟩⟩,⟨⟨(R u1 Z104 1),Z1070,Z2052,Z3317⟩,⟨(R Z351 u79 79),Z1343,(R u45 Z2281 45),(R (R Z3900 u8 8) u23 23)⟩,⟨Z565,(R (R Z1548 u96 96) u126 126),(R u98 (R u82 Z2586 82) 98),Z4011⟩,⟨Z818,Z1868,(R (R (R Z2933 u59 59) u61 61) u185 185),Z4111⟩⟩,⟨⟨Z186,(R (R (R Z1180 u88 88) u95 95) u119 119),(R u34 Z2119 34),Z3491⟩,⟨(R u1 Z420 1),(R u32 Z1395 32),(R u45 Z2339 45),Z3921⟩,⟨(R u15 Z621 15),(R u98 Z1730 98),(R Z2644 u123 123),(R Z4031 u23 23)⟩,⟨(R (R (R u18 (R Z900 u2 2) 18) u20 20) u22 22),(R u34 Z1918 34),Z2969,Z4149⟩⟩,⟨⟨(R u65 Z231 65),Z1267,(R u98 Z2163 98),Z3602⟩,⟨(R Z483 u2 2),(R Z1441 u96 96),(R (R (R Z2458 u47 47) u64 64) u176 176),(R Z3943 u23 23)⟩,⟨Z671,(R u43 Z1766 43),Z2700,Z4052⟩,⟨Z949,Z1962,Z3085,Z949⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z1044 u22 22) u23 23),(R u56 Z2014 56),Z3194⟩,⟨(R u15 Z318 15),(R u82 Z1316 82),(R u43 Z2233 43),Z3774⟩,⟨(R u43 (R u15 Z525 15) 43),(R (R Z1499 u95 95) u125 125),Z2513,Z3990⟩,⟨(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143),(R u98 Z1837 98),Z2789,Z4094⟩⟩,⟨⟨(R u65 Z118 65),(R u82 Z1107 82),Z2064,Z3323⟩,⟨Z384,(R (R (R Z1364 u31 31) u59 59) u155 155),(R (R (R (R u45 Z2297 45) u47 47) u61 61) u173 173),(R Z3905 u8 8)⟩,⟨Z594,(R u32 (R u24 Z1620 24) 32),Z2604,(R Z4015 u126 126)⟩,⟨(R (R Z828 u79 79) u96 96),Z1888,Z2946,Z4134⟩⟩,⟨⟨Z194,Z1239,(R u34 Z2132 34),Z3498⟩,⟨(R u1 Z426 1),Z1404,Z2355,Z3927⟩,⟨(R u45 (R u15 Z631 15) 45),(R u98 Z1736 98),(R u56 Z2652 56),Z4036⟩,⟨(R u82 Z906 82),(R u98 Z1936 98),Z2978,Z4153⟩⟩,⟨⟨(R u65 Z238 65),Z1274,(R u43 Z2179 43),Z3639⟩,⟨Z489,Z1453,Z2463,Z3948⟩,⟨Z706,(R Z1793 u107 107),(R (R (R Z2726 u55 55) u61 61) u181 181),Z4058⟩,⟨Z960,(R (R (R Z1982 u47 47) u55 55) u167 167),(R (R (R Z3092 u59 59) u64 64) u188 188),Z960⟩⟩⟩,⟨⟨⟨Z88,Z1053,(R u56 Z2025 56),(R (R (R Z3198 u61 61) u64 64) u190 190)⟩,⟨Z332,(R u82 Z1325 82),Z2261,Z3849⟩,⟨(R u43 (R u15 Z531 15) 43),(R u32 Z1504 32),Z2539,Z3999⟩,⟨(R u15 Z781 15),(R u98 Z1841 98),(R u56 (R u24 Z2872 24) 56),Z4100⟩⟩,⟨⟨(R u65 Z128 65),(R u82 Z1120 82),(R u45 (R u43 Z2076 43) 45),Z3328⟩,⟨Z401,Z1370,Z2329,(R Z3911 u8 8)⟩,⟨Z611,(R u34 (R u1 Z1666 1) 34),(R (R (R Z2620 u55 55) u59 59) u179 179),(R Z4020 u23 23)⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z1903 u109 109),(R (R Z2959 u123 123) u125 125),Z4139⟩⟩,⟨⟨(R u1 Z207 1),Z1251,(R u98 Z2148 98),Z3521⟩,⟨(R u65 Z441 65),(R Z1418 u20 20),(R (R Z2380 u109 109) u126 126),Z3933⟩,⟨(R u45 Z637 45),(R u98 Z1742 98),Z2681,Z4042⟩,⟨(R u82 Z912 82),(R u98 Z1943 98),Z2994,Z4159⟩⟩,⟨⟨(R (R (R Z270 u2 2) u8 8) u22 22),Z1285,(R (R (R (R u43 Z2193 43) u47 47) u59 59) u171 171),Z3651⟩,⟨Z501,(R (R (R Z1470 u31 31) u61 61) u157 157),Z2470,Z3954⟩,⟨Z719,Z1799,Z2745,Z4063⟩,⟨Z964,Z1988,Z3109,Z964⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1063,Z2041,(R u127 Z3251 127)⟩,⟨Z345,(R u82 Z1332 82),Z2267,(R Z3895 u8 8)⟩,⟨(R (R Z560 u79 79) u107 107),(R u32 Z1516 32),(R u34 (R u18 Z2560 18) 34),Z4005⟩,⟨(R u32 Z789 32),Z1855,Z2912,Z4106⟩⟩,⟨⟨Z172,(R (R Z1176 u88 88) u95 95),(R (R Z2111 u107 107) u109 109),Z3415⟩,⟨(R Z405 u88 88),(R (R Z1390 u95 95) u123 123),(R u45 Z2333 45),(R Z3916 u8 8)⟩,⟨Z615,(R u98 (R u65 Z1692 65) 98),Z2636,(R Z4026 u23 23)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1910 34),(R (R Z2964 u123 123) u125 125),Z4143⟩⟩,⟨⟨(R u65 Z221 65),Z1260,(R u98 Z2157 98),Z3559⟩,⟨(R u65 Z449 65),Z1429,Z2446,Z3938⟩,⟨(R (R Z666 u79 79) u109 109),(R u43 Z1754 43),(R Z2695 u120 120),Z4047⟩,⟨Z937,(R u98 Z1950 98),(R Z3013 u126 126),(R Z4166 u126 126)⟩⟩,⟨⟨Z287,(R u18 Z1293 18),(R u43 Z2224 43),Z3691⟩,⟨Z512,Z1479,Z2484,Z3959⟩,⟨Z723,(R u34 Z1810 34),(R (R Z2750 u119 119) u125 125),Z4085⟩,⟨(R u82 Z999 82),Z2002,Z3113,(R u82 Z999 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
