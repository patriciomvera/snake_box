import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2452350 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 12148170901) (lf 1117012018828214424) (lf 3309867)) (node (lf 10805715081) (lf 68723839311925) (lf 123709555343520) (lf 3342701)) (node (lf 120409073868939) (lf 58829979639883) (lf 1135039063399416012) (lf 105563585773596)) (node (lf 58827831861259) (lf 123709085556881) (lf 13872528070710125199448) (lf 126458870415456))) (node (node (lf 11208351879) (lf 1515577) (lf 53332555817037) (lf 3473729)) (node (lf 7748434236364146507923) (lf 106115557073053) (lf 15504007335) (lf 3277173)) (node (lf 8117414157133615890572) (lf 1053962173263995018) (lf 64329148555315) (lf 1884262)) (node (lf 12684992683) (lf 133605361344659) (lf 139104664527037) (lf 138554572243056))) (node (node (lf 2885787659) (lf 106115288719513) (lf 139103053766861) (lf 3424599)) (node (lf 100615582834835) (lf 106115490054304) (lf 1080992019110232232) (lf 3359103)) (node (lf 123705863938193) (lf 12322848423588720623630) (lf 68727597867123) (lf 119859250413626)) (node (lf 1384593) (lf 16443416725) (lf 8658034785) (lf 1384593))) (node (node (lf 42333143965709) (lf 103916399648939) (lf 6376087631) (lf 3539297)) (node (lf 7969822190145161576596) (lf 1646665) (lf 1941613) (lf 136349106503696)) (node (lf 56628540137479) (lf 62127843434513) (lf 139104664330421) (lf 138551351017536)) (node (lf 63225610002451) (lf 6510288969) (lf 3383707) (lf 63225610002451)))) (node (node (node (lf 9799024774) (lf 16443187381) (lf 12765570287955624935450) (lf 3408183)) (node (lf 5570256915) (lf 68723570745373) (lf 194620672491619) (lf 3441009)) (node (lf 1286173) (lf 12175256455500821782538) (lf 1974385) (lf 126454307012636)) (node (lf 15772000427) (lf 132505178546321) (lf 16712114409) (lf 136354475212896))) (node (node (lf 13356032135) (lf 66524816023607) (lf 68725718605853) (lf 3178821)) (node (lf 117108257235091) (lf 139100905906333) (lf 1908841) (lf 3375481)) (node (lf 53328528777241) (lf 7315529805) (lf 1666395641519685682) (lf 2031736)) (node (lf 12684992653) (lf 1744981) (lf 139104597409980) (lf 12684992653))) (node (node (lf 2885902347) (lf 136902151184565) (lf 123709890928797) (lf 3211609)) (node (lf 100065759912070) (lf 1745101) (lf 59930564976683) (lf 3473791)) (node (lf 123708011454617) (lf 114912858300559) (lf 68727597867093) (lf 131953878499386)) (node (lf 1974417) (lf 5973368855) (lf 8657838145) (lf 1974417))) (node (node (lf 1171471) (lf 846779546229620890) (lf 53332555735073) (lf 3424615)) (node (lf 1269787) (lf 7047094345) (lf 68727060930637) (lf 100065759117336)) (node (lf 12282290311) (lf 62127843385361) (lf 1135041812513849524) (lf 128656685744206)) (node (lf 133603213615283) (lf 8120901657) (lf 3244315) (lf 133603213615283)))) (node (node (node (lf 4764852231) (lf 1499191) (lf 120410684874907) (lf 3391803)) (node (lf 12013707411) (lf 139101174472891) (lf 1892455) (lf 3539313)) (node (lf 121506840682651) (lf 129206509478091) (lf 1657395039200673872) (lf 136349911810076)) (node (lf 15771984011) (lf 8855446076609772716176) (lf 2072701) (lf 133056342933606))) (node (node (lf 92919001325703) (lf 66524816023605) (lf 68725987057693) (lf 3342661)) (node (lf 810733705035423890) (lf 1581121) (lf 66528037642281) (lf 3539321)) (node (lf 35736342700049) (lf 15906480331) (lf 134706483716275) (lf 119858981978166)) (node (lf 1400975) (lf 14564368595) (lf 1139544861982818492) (lf 1400975))) (node (node (lf 10403045515) (lf 136902151184537) (lf 139103053717661) (lf 3490139)) (node (lf 48932092911641) (lf 6912860231) (lf 1630361895557480490) (lf 1179664)) (node (lf 1008911880453030032) (lf 114363102478478) (lf 13724936103172250435636) (lf 113262583201856)) (node (lf 16174817449) (lf 6376022087) (lf 3293443) (lf 16174817449))) (node (node (lf 113809185431687) (lf 102816283967642) (lf 106390194929471083827036192) (lf 3342697)) (node (lf 50031738724379) (lf 15638012103) (lf 13429788193594314162220) (lf 126454038577176)) (node (lf 3825541159) (lf 114912858316945) (lf 2039991) (lf 138552290541646)) (node (lf 133603213598867) (lf 136904298930389) (lf 3195173) (lf 133603213598867)))) (node (node (node (lf 10134560903) (lf 1396146674501730326) (lf 990912328639266970) (lf 3350935)) (node (lf 14161207443) (lf 139100906021037) (lf 1612345848116297766) (lf 3473779)) (node (lf 8117288054694580748428) (lf 129206509461643) (lf 16175145169) (lf 1572928)) (node (lf 3020251149) (lf 6107586579) (lf 14020102025498824900668) (lf 136355146301546))) (node (node (lf 110512261243017) (lf 66524279021593) (lf 139103322218715) (lf 3457359)) (node (lf 3691192343) (lf 1441222253865304096) (lf 132506789404841) (lf 3391869)) (node (lf 88521223381137) (lf 15906611405) (lf 16309182643) (lf 131953610063926)) (node (lf 1581229) (lf 14832836821) (lf 8658067569) (lf 1581229))) (node (node (lf 13624369291) (lf 1414163272303001642) (lf 6510338139) (lf 3408225)) (node (lf 101715631349911) (lf 127007083520135) (lf 129758144512170) (lf 123154966773776)) (node (lf 1482925) (lf 62127843434573) (lf 134706483601589) (lf 128655746220096)) (node (lf 32439284441139) (lf 1540282755513368598) (lf 3449251) (lf 32439284441139))) (node (node (lf 927820697673220230) (lf 35738222026781) (lf 123709622460577) (lf 3457387)) (node (lf 102814874558603) (lf 15638143177) (lf 139104127639757) (lf 136349643374616)) (node (lf 1384585) (lf 132506252353743) (lf 136355684073654) (lf 131956025983066)) (node (lf 7852171315) (lf 123709622395033) (lf 3326245) (lf 7852171315))))) (node (node (node (node (lf 1138823) (lf 16443154611) (lf 1794139) (lf 3326251)) (node (lf 14027071633) (lf 68723839311917) (lf 1013430876934635680) (lf 3285391)) (node (lf 837755303000948874) (lf 50033081278475) (lf 1080994218401956012) (lf 113260167282716)) (node (lf 1342104577746755594) (lf 132505178579089) (lf 13872528070710125199416) (lf 128657893703776))) (node (node (lf 13355835527) (lf 35737953558581) (lf 68725987057755) (lf 3506497)) (node (lf 46731190542357) (lf 139101174472877) (lf 127008828350631) (lf 3309941)) (node (lf 1318945) (lf 6241755211) (lf 64329148424243) (lf 1917034)) (node (lf 15906218155) (lf 119860996235410) (lf 139104664395965) (lf 136355683172466))) (node (node (lf 1812062219) (lf 101717107875993) (lf 121510733389981) (lf 3473751)) (node (lf 100615582834823) (lf 178126521466952) (lf 1117020816129196200) (lf 3383707)) (node (lf 123708011454621) (lf 12322848423588720590862) (lf 66528306159701) (lf 123157785346106)) (node (lf 1974441) (lf 9003002018649834406036) (lf 8658034753) (lf 1974441))) (node (node (lf 86321394720907) (lf 103916399648923) (lf 778319) (lf 3309923)) (node (lf 7969822186296669536392) (lf 5436416071) (lf 68727060930667) (lf 138548129792016)) (node (lf 1324114368224616454) (lf 62128917192781) (lf 1135043461982863572) (lf 119860592590926)) (node (lf 11289668611578937106450) (lf 8120967257) (lf 3522835) (lf 11289668611578937106450)))) (node (node (node (lf 1105927) (lf 12685058197) (lf 12765570287405265141786) (lf 3424567)) (node (lf 82814444134824463330082835) (lf 106115557187765) (lf 15705358563) (lf 3457393)) (node (lf 85837127537679366701088780) (lf 12175328513094859710474) (lf 13577380161132188991568) (lf 128653330300956)) (node (lf 129205167038635) (lf 132506252353681) (lf 16712016089) (lf 138553498501216))) (node (node (lf 7305658333200028598407) (lf 31339772715033) (lf 68725987057749) (lf 3195205)) (node (lf 99516339658901) (lf 7084401006900703232156) (lf 66528037642343) (lf 3408249)) (node (lf 35736342732817) (lf 7315628109) (lf 1666395090623021106) (lf 2064508)) (node (lf 15906349229) (lf 7852433491) (lf 139104597278908) (lf 15906349229))) (node (node (lf 5033517067) (lf 136901614280857) (lf 139103322218701) (lf 3359067)) (node (lf 100065692762246) (lf 14228750536) (lf 1630362445917470794) (lf 3506559)) (node (lf 123708011454609) (lf 113813078204559) (lf 68727597867061) (lf 133053390143546)) (node (lf 12953428113) (lf 6376071239) (lf 3162371) (lf 12953428113))) (node (node (lf 43431850270727) (lf 103366643826858) (lf 106390194929471084095537232) (lf 3457383)) (node (lf 32437539397651) (lf 7047159881) (lf 68727060930605) (lf 102264782405656)) (node (lf 15503646887) (lf 62128917192721) (lf 1135043461982617780) (lf 131955220676686)) (node (lf 133602810945683) (lf 66526963769369) (lf 3391773) (lf 133602810945683)))) (node (node (node (lf 2617434119) (lf 31339772796967) (lf 120960977617098) (lf 3440955)) (node (lf 14161191059) (lf 103916399665309) (lf 57731273482311) (lf 3359091)) (node (lf 103914386186389) (lf 129207314784459) (lf 132507057856721) (lf 138548935098396)) (node (lf 129205167022219) (lf 1728595) (lf 68727329366109) (lf 136354877866086))) (node (node (lf 110511187370119) (lf 66524279119897) (lf 68725718556701) (lf 3162443)) (node (lf 954862087519248530) (lf 35738222010401) (lf 13282196226605859799080) (lf 3187075)) (node (lf 53328528744465) (lf 13758980237) (lf 134706483585203) (lf 123157516910646)) (node (lf 1368207) (lf 14832804051) (lf 1056863) (lf 1368207))) (node (node (lf 11476787339) (lf 136901614182553) (lf 139103053652125) (lf 3539291)) (node (lf 84628054252200188107210772) (lf 6912794631) (lf 130307900334283) (lf 105562780467216)) (node (lf 368681) (lf 114363102445710) (lf 139104933028083) (lf 119859653066816)) (node (lf 16174817425) (lf 6376022039) (lf 3326211) (lf 16174817425))) (node (node (lf 13892722831) (lf 1548349) (lf 123709890961617) (lf 3359083)) (node (lf 10404224881745549475850) (lf 14564335817) (lf 139104396091627) (lf 128653061865496)) (node (lf 7046766631) (lf 123709085573321) (lf 1990887) (lf 123159932829786)) (node (lf 1089971177462849682) (lf 123709622493337) (lf 3227941) (lf 1089971177462849682)))) (node (node (node (lf 11208302727) (lf 1396146124410372118) (lf 120410617757850) (lf 3375425)) (node (lf 12013756563) (lf 139100906021021) (lf 1612345848116068390) (lf 3506547)) (node (lf 8117414157133615939732) (lf 129207314768011) (lf 132506990739664) (lf 1687630)) (node (lf 7315234859) (lf 7718199315) (lf 14020102025498824769596) (lf 138554169589866))) (node (node (lf 900812294115631238) (lf 106115288719541) (lf 123709890977949) (lf 3490127)) (node (lf 3691175955) (lf 1441222253865271328) (lf 136905372803273) (lf 3416479)) (node (lf 106113677893785) (lf 15906480269) (lf 133605898215603) (lf 136351656640566)) (node (lf 1417361) (lf 16443449557) (lf 8658067553) (lf 1417361))) (node (node (lf 13624500363) (lf 1414163272303001626) (lf 794719) (lf 3440993)) (node (lf 119309428072601) (lf 127007486173319) (lf 1062978719843958954) (lf 126453501706256)) (node (lf 12081004712) (lf 62127843434569) (lf 139104933028053) (lf 131954281152576)) (node (lf 63225610018867) (lf 1540282755110715414) (lf 3482023) (lf 63225610018867))) (node (node (lf 10805715087) (lf 68723839311931) (lf 123709823844560) (lf 3539307)) (node (lf 120407060603019) (lf 14564270217) (lf 139104127639725) (lf 138548666662936)) (node (lf 1908905) (lf 123709085573265) (lf 2039929) (lf 133055537627226)) (node (lf 7852204085) (lf 136904298930329) (lf 3211559) (lf 7852204085))))) (node (node (node (node (lf 1204359) (lf 12685090997) (lf 12765570287955625001034) (lf 3326259)) (node (lf 7674566190327676371080) (lf 68723839311901) (lf 1859683) (lf 3375473)) (node (lf 981870491076804746) (lf 58829174300683) (lf 1135037413930401964) (lf 119857237147676)) (node (lf 1342130966025822218) (lf 132506252353737) (lf 13872528070710125068344) (lf 131956428636256))) (node (node (lf 11208417415) (lf 35737953558569) (lf 53332555816989) (lf 3522881)) (node (lf 86321931657363) (lf 139101174472861) (lf 15503777959) (lf 3342709)) (node (lf 18143888220177) (lf 7315497035) (lf 1666395641519816786) (lf 1966192)) (node (lf 1548461) (lf 133055135768722) (lf 139104127525053) (lf 138554706460786))) (node (node (lf 2885804043) (lf 136901614297241) (lf 139103053766813) (lf 3490135)) (node (lf 83573018345606) (lf 1679561) (lf 1117024664621220008) (lf 3408255)) (node (lf 106113677861009) (lf 12322848423038629232654) (lf 66528306159669) (lf 126456320278586)) (node (lf 1581201) (lf 6376071251) (lf 8657969249) (lf 1581201))) (node (node (lf 95118293082253) (lf 103916399583387) (lf 1843297) (lf 3359079)) (node (lf 7969822190145161576584) (lf 5973286983) (lf 62129722712141) (lf 85772107743256)) (node (lf 12282306727) (lf 62127843418129) (lf 1135043461982863540) (lf 123159127523406)) (node (lf 102816619602099) (lf 6510288921) (lf 3162391) (lf 102816619602099)))) (node (node (node (lf 1543626759) (lf 16443220149) (lf 121510733439179) (lf 3522871)) (node (lf 10134659219) (lf 106115557187757) (lf 16242229475) (lf 3482023)) (node (lf 85837127663781805736280076) (lf 12175328519691929477130) (lf 1657395039200706664) (lf 131951865233436)) (node (lf 12550758539) (lf 8265082710607389065360) (lf 136905641238745) (lf 128658296356966))) (node (node (lf 22541666230281) (lf 66524279136297) (lf 68725987057741) (lf 3227973)) (node (lf 117108525703317) (lf 9298010295745849426076) (lf 62129454243913) (lf 3424633)) (node (lf 53328528777233) (lf 14027432139) (lf 16443662547) (lf 105565330604086)) (node (lf 15906218125) (lf 6241853525) (lf 139104060407996) (lf 15906218125))) (node (node (lf 10403029131) (lf 106115288604825) (lf 123709890863261) (lf 3391835)) (node (lf 1253401) (lf 1630279) (lf 1630362445917470762) (lf 3539327)) (node (lf 864779649611399312) (lf 114363102478534) (lf 13724918087124272185396) (lf 136351925076026)) (node (lf 16174817453) (lf 6376071191) (lf 3195139) (lf 16174817453))) (node (node (lf 9731956875) (lf 103366643826842) (lf 106390194929471084095537184) (lf 3539303)) (node (lf 32437539397643) (lf 14027399367) (lf 13429734148749316948012) (lf 105563317338136)) (node (lf 15503515783) (lf 123709085573325) (lf 2040051) (lf 133054732320846)) (node (lf 102816619585683) (lf 66526426767385) (lf 3522845) (lf 102816619585683)))) (node (node (node (lf 4764917767) (lf 1396146674501828646) (lf 120960977617050) (lf 3506491)) (node (lf 10403111059) (lf 139100906021045) (lf 57731273252903) (lf 3391859)) (node (lf 121508719730837) (lf 129207314800843) (lf 16175177961) (lf 1490998)) (node (lf 1053944578930204810) (lf 7718215763) (lf 68727329366077) (lf 138553901154406))) (node (node (lf 92919001391241) (lf 66524816023593) (lf 123709890978005) (lf 3342667)) (node (lf 1237015) (lf 1441222253865304120) (lf 136905372803303) (lf 3219847)) (node (lf 53330676293657) (lf 14832771277) (lf 16309313747) (lf 126456051843126)) (node (lf 11476983951) (lf 16443416787) (lf 25636634718) (lf 11476983951))) (node (node (lf 13624270987) (lf 1531963) (lf 8265136760400524181660) (lf 3318163)) (node (lf 84628054252200188107210760) (lf 127007486189767) (lf 130307900137643) (lf 113259361976336)) (node (lf 160532187676712) (lf 113813011087502) (lf 139104664576213) (lf 123158187999296)) (node (lf 1080969475229286544) (lf 1540282755513466950) (lf 3350935) (lf 1080969475229286544))) (node (node (lf 13892706443) (lf 35738222026805) (lf 123709890961569) (lf 3391851)) (node (lf 102814874558611) (lf 15638077641) (lf 132507057873101) (lf 131951596797976)) (node (lf 1384615) (lf 132505178595529) (lf 1990839) (lf 126458467762266)) (node (lf 1089973376486105234) (lf 136903762026649) (lf 3260709) (lf 1089973376486105234)))) (node (node (node (lf 13355786375) (lf 12416639155) (lf 1810525) (lf 3408193)) (node (lf 14161240211) (lf 106115557138589) (lf 1612345298024710182) (lf 3539315)) (node (lf 8117414157133615939724) (lf 981897982156300426) (lf 1990771) (lf 1785946)) (node (lf 7315365933) (lf 133605361361107) (lf 14020102025498287898684) (lf 133057014022256))) (node (node (lf 900812294652559497) (lf 101717107974297) (lf 139103053766869) (lf 3359063)) (node (lf 3691175943) (lf 12953559201) (lf 136905372803241) (lf 3441021)) (node (lf 123705863938201) (lf 1695823) (lf 1099011914909499570) (lf 138550679928886)) (node (lf 1974445) (lf 16443482325) (lf 8658067521) (lf 1974445))) (node (node (lf 15944059559947) (lf 1414163272302936090) (lf 6510338127) (lf 3490145)) (node (lf 6789122479188201341064) (lf 126457663258823) (lf 129758144315562) (lf 131951059927056)) (node (lf 1368103) (lf 62128917192783) (lf 139104933028021) (lf 133053792796736)) (node (lf 32439284424723) (lf 1777753) (lf 3514795) (lf 32439284424723))) (node (node (lf 9731940489) (lf 68723570860085) (lf 123709823844512) (lf 3244397)) (node (lf 120409073885339) (lf 15638012041) (lf 139104396091597) (lf 1277980)) (node (lf 1400875) (lf 132505178595473) (lf 66528306077753) (lf 136354072559706)) (node (lf 12416622771) (lf 136903761928345) (lf 3309863) (lf 12416622771))))) (node (node (node (node (lf 1204363) (lf 12416622741) (lf 12765570287955625000986) (lf 3359031)) (node (lf 1204243) (lf 68723570810909) (lf 63229100089443) (lf 3408241)) (node (lf 981886983751221386) (lf 58829979607051) (lf 1135039063399170220) (lf 123155772080156)) (node (lf 12550774955) (lf 123709085524113) (lf 13872528070709319761976) (lf 133055940280416))) (node (node (lf 13355901063) (lf 35737953558553) (lf 68725718605909) (lf 3547567)) (node (lf 99516071190675) (lf 139100905971869) (lf 1044962122311188646) (lf 3252619)) (node (lf 35736342732825) (lf 6241787981) (lf 1666395641519816754) (lf 1982578)) (node (lf 1941677) (lf 133055538421906) (lf 139104597410012) (lf 138555109113976))) (node (node (lf 5033287691) (lf 106115288703129) (lf 139103322218709) (lf 3539287)) (node (lf 100065759912082) (lf 1745097) (lf 1925227) (lf 3441023)) (node (lf 123705863905425) (lf 114912858300615) (lf 68727329415221) (lf 128655343566906)) (node (lf 1974465) (lf 5973368903) (lf 8657969217) (lf 1974465))) (node (node (lf 918828891648401546) (lf 102816351084699) (lf 53332555800657) (lf 3408231)) (node (lf 7969822190145161560200) (lf 7047028807) (lf 62129722712109) (lf 1245208)) (node (lf 100616656707719) (lf 62128917192777) (lf 1117027414004367540) (lf 126457662455886)) (node (lf 102816485367955) (lf 8120901705) (lf 3522841) (lf 102816485367955)))) (node (node (node (lf 2617368583) (lf 9002857885867424759956) (lf 121510733373595) (lf 3359035)) (node (lf 10403094675) (lf 106115557187741) (lf 16242262243) (lf 3506545)) (node (lf 103914654638235) (lf 120410416455883) (lf 1657395039200706640) (lf 133051376877596)) (node (lf 15772115115) (lf 8855378520966094717072) (lf 1121530463204868280) (lf 131956831289446))) (node (node (lf 84122371432583) (lf 66524279136281) (lf 53332555702301) (lf 3293509)) (node (lf 117110136348821) (lf 9298023808193998979228) (lf 66528037642313) (lf 3449251)) (node (lf 53330676293661) (lf 14832738507) (lf 16443662515) (lf 113261912113206)) (node (lf 1400999) (lf 7852499029) (lf 1139544861982818492) (lf 1400999))) (node (node (lf 13624254603) (lf 136902151184553) (lf 139103322218653) (lf 3440987)) (node (lf 48932092846101) (lf 6912811079) (lf 1630362445917274154) (lf 85771570872336)) (node (lf 1008894837687255184) (lf 936862535504150670) (lf 13724936101522781667380) (lf 138550948364346)) (node (lf 12953395345) (lf 5973270551) (lf 3227907) (lf 12953395345))) (node (node (lf 9731956871) (lf 103366643761306) (lf 106390194929471084095471648) (lf 3211625)) (node (lf 50029725442059) (lf 14564270279) (lf 13429788191944845393964) (lf 123155503644696)) (node (lf 1035927981128999046) (lf 132505178595533) (lf 2040039) (lf 136353267253326)) (node (lf 133603213631667) (lf 103972048137830297449857048) (lf 3178789) (lf 133603213631667)))) (node (node (node (lf 9597689991) (lf 1396146674501828630) (lf 120960977551514) (lf 3522875)) (node (lf 12013723795) (lf 103916399599773) (lf 1612345848116297798) (lf 3424627)) (node (lf 6936696433977169445004) (lf 120410416439435) (lf 16175177937) (lf 1523770)) (node (lf 4094009387) (lf 7718264915) (lf 14020102025498824900700) (lf 133056611369066))) (node (node (lf 110511187435657) (lf 66524816023577) (lf 123709890977997) (lf 3359055)) (node (lf 1677910035) (lf 11806492703664571351072) (lf 132506789404873) (lf 3375485)) (node (lf 53330676293649) (lf 15906513101) (lf 16309313715) (lf 128655075131446)) (node (lf 11409866894) (lf 14295916693) (lf 8658067577) (lf 11409866894))) (node (node (lf 11476885643) (lf 33539064487979) (lf 9298154428528259072156) (lf 3375457)) (node (lf 101715094462613) (lf 113812943986823) (lf 129758144512202) (lf 119856431841296)) (node (lf 1482921) (lf 1712209) (lf 139104664576181) (lf 126456722931776)) (node (lf 1466419) (lf 1540282755513466902) (lf 3416479) (lf 1466419))) (node (node (lf 13892706439) (lf 35738222026797) (lf 123709890896033) (lf 3441003)) (node (lf 120407060603027) (lf 14027399305) (lf 132507057873069) (lf 133051108442136)) (node (lf 1515689) (lf 114912858284177) (lf 1892535) (lf 128657491050586)) (node (lf 1482805) (lf 136904298930377) (lf 3309861) (lf 1482805)))) (node (node (node (lf 10134610055) (lf 828762948696850582) (lf 53332555817045) (lf 3440961)) (node (lf 14161436819) (lf 139101174472885) (lf 15638257863) (lf 3195253)) (node (lf 8117414155484147122316) (lf 1053955576194228362) (lf 64329148555347) (lf 1835104)) (node (lf 1417387) (lf 120410819158163) (lf 139104664527069) (lf 136355548954736))) (node (node (lf 1138699) (lf 106115288719529) (lf 121510733455517) (lf 3408215)) (node (lf 10256632912558071889926) (lf 12953526433) (lf 132506789159081) (lf 3539325)) (node (lf 106113677893777) (lf 12322848423588720623686) (lf 2007157) (lf 105565599039546)) (node (lf 1581225) (lf 14832803989) (lf 8658034801) (lf 1581225))) (node (node (lf 24740957921293) (lf 1414162721943142426) (lf 778331) (lf 3514795)) (node (lf 7969714099905612644488) (lf 126457260597382) (lf 129207784521898) (lf 133050571571216)) (node (lf 56628540153895) (lf 53331750412305) (lf 136905641074869) (lf 136352327729216)) (node (lf 63225878470707) (lf 6510288981) (lf 3547567) (lf 63225878470707))) (node (node (lf 14026940557) (lf 68723570860061) (lf 123709823778976) (lf 3309933)) (node (lf 120409073868947) (lf 1663051) (lf 139104396091565) (lf 102265050841116)) (node (lf 58827831877675) (lf 132506252353741) (lf 66527500640313) (lf 138553095848026)) (node (lf 12685058227) (lf 1117015867454554312) (lf 3162411) (lf 12685058227))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1ea61ae845d067d 0xd423d5c2f30595 0x19923d6c35505da 0x12ac3c446658d86) (w 0x1b0c30d47af8f02 0x1ece1b883508f63 0x1ab2312c5df0c49 0x1ede30f87b58d5e)) (q (w 0x1a223dcc2bb0b06 0x196a3ddc6ad0d5e 0x11c4356865b8d5e 0x1ef625585808d5b) (w 0x1efe2f086c10b69 0x1b023e0c6c30d51 0x16d432b87c38d86 0x1aa23e3c4710f8b))) (q (q (w 0x12ac3de84970cca 0x183e361860e8f93 0x1b6e3c7836b0db5 0x1f2e392836b0da1) (w 0x55431786550bed 0x176c33547cd8586 0x1aa23e7c49d0cd7 0x1f462da87c38f86)) (q (w 0x1f0430347d38f7a 0x1f5618a84128f83 0xd4c3ebc32d0f55 0x1f6e36186848fb3) (w 0x1f761b883770595 0x17cc33ec6a70cf9 0x18b22f9c15509de 0x18b616184ef0cfa)))) (q (q (q (w 0x9ba33ec18f036d 0x109438647df82fa 0x1b2c2da47e18ef2 0x16d42ef86cc8d97) (w 0x1f9613c870c8fc7 0xd523f3c18f0e2d 0xf8c3e347d98fb2 0x223f4c7430e9a)) (q (w 0x8a410a47eb83e2 0x1fbe13d82b48fdb 0x1fc62c387bb0a19 0x1fce2db84e30956) (w 0x6860d081a30b51 0x1d823fac60f0c35 0x1fde3a987550872 0x1f5a3fcc4f30a35))) (q (q (w 0x105423e847f0762 0x91c0ad47fb882e 0x1ffe1bc84808ffb 0x1ada400c29b04d9) (w 0x90c06e48038bc2 0x201e32f865c900b 0x202623786238c46 0x120231cc68d0c71)) (q (w 0x172438c480b870a 0x197c31d480d8e3e 0x17662ec860a8c77 0x182e35c86bb0c39) (w 0x22407c45f0e39 0x192a408c0f701f6 0x205632b88138d86 0x18422eec5dd0c29))))) (q (q (q (q (w 0x177432846118d76 0x1cfc2e487428bbb 0x1dcc2e487528c2b 0x20464088740902f) (w 0x206607a80f90011 0x204c35b48119022 0x20761b982ca9037 0x11f4240844b088e)) (q (w 0x208621b881c903f 0x11fa363c6c70b69 0xfcc165844b06da 0x1832411c81f07f2) (w 0x111c16547e38fc6 0x69c2d648258896 0x9343fe48278546 0x20ae1b682ca9053))) (q (q (w 0x181a416c4630e35 0x1edc2c246078d86 0x20c6303861a905f 0xb0c32486b50c55) (w 0x192635786408c57 0xb2a31ec6c30c79 0xf8c39448338882 0x1cea41bc71f106b)) (q (w 0x195a41cc73307c6 0x1aec35c483b8c7a 0x1d541148788907b 0x6e40ad47338e66) (w 0xb0a420c1bf107f 0x17542fc48438c52 0x116c38f45d582aa 0x211622d87428bf3)))) (q (q (q (w 0x1372423c18d0011 0x1b0c31b4849831e 0x21361c288249097 0x18fc427c6bb0c99) (w 0x214e2db872a90a3 0x2136395884d0e49 0x215638c85c30e51 0x215e2df85c70ebd)) (q (w 0x21662df85c50f11 0x1d7a42dc3970e39 0x1e2242ec7550b82 0x217642e85c90b86) (w 0x2ca42fc07506a5 0x45610583bf022a 0x11fc1a6832f0595 0x23408a43bf86da))) (q (q (w 0x218618b8412822b 0x1c4a431c16b036d 0x1b02432c27b04f2 0x1b062da82b90f62) (w 0x12ac24d47b1850a 0x21a6243872290cf 0x121c3c1486b8e4e 0x1e142e0879e90db)) (q (w 0x794135485990b2 0x176c345486f8516 0x1e2c214877290e3 0x1b0c33948738e0e) (w 0x161a43bc6a910eb 0xd4a43cc50b0f76 0xd1c28d487b85b6 0x1a5e357869690fb)))))) (q (q (q (q (q (w 0xcb419046138c26 0x19ca43fc35306aa 0x1b0c34946738fb6 0x19ce33984cc8d87) (w 0x105420d832f063d 0x166c30582b69103 0x132c43a86b69107 0x221e35d8608910b)) (q (w 0x166c401c8030d25 0x16cc0ef827f0a4e 0x138c25588789113 0x81413648798b66) (w 0x20f4355488b83fa 0x172e35985ca911b 0x223e0aa80010bde 0x1ca2448c3eb0b09))) (q (q (w 0x1aec34a48938a82 0x16141e68216912b 0x17842eb86a90c12 0xf362d986930d2a) (w 0xf1410b87c10b09 0x16cc1e6852907a6 0x1a5435d8666879b 0x175e17d803a87a7)) (q (w 0xb7a34ac8930e55 0x20f434347c185da 0x225e01383529127 0xd4244cc5410a51) (w 0x6523e0c3550f82 0x21f4253489b833e 0x226e44d81b690fb 0x227611382290df1)))) (q (q (q (w 0xb2a44fc7f504b9 0x177c30b48a186ea 0x185e2a0859a8bbf 0x1ada448c22f1121) (w 0x16426f48a38c1e 0xc541aa48a580ae 0x14c02a84de914f 0x77c2a083cc9153)) (q (w 0x22b611482ba9157 0x1362457c4ab0b0d 0x1f6c31b48b189e6 0x176e2ed86208c6f) (w 0x1a2a3edc53f0b4d 0x9cc2d545db8bb6 0x13cc2d348b38a7e 0x22de1148718916b))) (q (q (w 0x22e62b7856d0919 0x22ee2ba85770919 0x104c419c43d1065 0x22fe1dd8566917b) (w 0x1f6e29284e10fb5 0x230620e853f0b55 0x19e2461c0ff0829 0x8342d346798d1a)) (q (w 0x6942d648c58b5a 0x15c0db48c7834e 0x232e0ef825a9193 0xe9233ac6bb0ce9) (w 0xdd41a948cd876a 0x234628b8502919f 0x16b2469c5df04b1 0x1acc31948d5877a))))) (q (q (q (q (w 0x235e2a087708c67 0x1204410c4351041 0xde423d48d988fa 0x23762d982ba91b7) (w 0x161a46fc2910b55 0x16cc45748e187d2 0x238e271859c915f 0x143a472c22f0ebd)) (q (w 0x1abc33448e789c6 0x1abe21b82ca8cd3 0xb2a474c27f0e01 0x10dc20948eb8772) (w 0x23be0ac81d491db 0x146c478c17b0985 0x23d61fb82ca91e7 0x193247bc2ef0595))) (q (q (w 0x1a4c292464d910e 0x1aba349c4870bc2 0xfa42c24887886a 0x1d5c243875891f3) (w 0x1f6e3ed84ca91f7 0x167247ec191036d 0x133a442c5b3110a 0xdcc41548ff8cf2)) (q (w 0x240e1bc834c9203 0x17862f086b70b39 0x18a2482c6850a1d 0x172e16180010b96) (w 0x7760ec81dd111d 0x15ae2d1820d0ad5 0x11f2314c3850595 0xb242008481066a)))) (q (q (q (w 0x7bc1384907858a 0x242e146826e9213 0x243623f82f308f9 0x104a487c3bb0b4d) (w 0xdac23849118762 0x1a3e32f868e9227 0x16aa48ac3150699 0x20c415d49178872)) (q (w 0x98c0814831842e 0x128c24649198136 0x52c1c0847e8947 0x16d43e185849237) (w 0x11b248ec5410f87 0x213c362491f8f8a 0x248e2da84051243 0x249622c85bb0846))) (q (q (w 0xb6016823901a9 0x77c203864d042d 0x16418f40d5872e 0xada326c4150826) (w 0xada493c5bd050a 0x1412417c5c3105e 0x178432549298672 0x14fc2c045e1880a)) (q (w 0x138c265464b8952 0x24b609d82c09257 0x1a34364c6c90b69 0xfe41f982ca8d1b) (w 0x24c611b82ba925f 0x18a247ac3f111e9 0x69c494462986fe 0xcdc26d49338a36))))))) (q (q (q (q (q (q (w 0x136e17987d70596 0x24d6101820d04d5 0x12ac1f586ad0b0d 0x5d60ba81b687d7) (w 0x1ab602c805106a1 0x24de203881508d9 0x85a32ec68f0cb9 0x196c236468f8fc6)) (q (w 0xa9416046418c82 0x1b1636285b48cb7 0x247a35cc6b90d76 0x1ae42cb47e38862) (w 0x24ee211891e9273 0x1672318c6310585 0x524411460b8c16 0x1a2e346868a927b))) (q (q (w 0x197c322468d8a16 0x24fe0a384808c8b 0x97c4a0c5df0d99 0x189c30649438b6a) (w 0x2e4117868e8c1b 0x251e09a891e928b 0x25261a880230699 0x25224a5c27f04b5)) (q (w 0x524160494d86f2 0xd344a482de929f 0x254e1ee847a92a3 0x255619c833708f5) (w 0x251a4abc4ab092d 0x154c2d3495987ca 0x2576188895092b7 0x23b24afc2cb1202)))) (q (q (q (w 0x18bc16148ed8626 0x12740b984b28587 0x197c328462f892e 0x197e080841a8ca3) (w 0xc724a0c9410b69 0x258626c84d700b6 0x169a4a0c94104b5 0xbfc26b4963888e)) (q (w 0x259e3e2846e92cb 0x24862da8921080d 0x25a623f83b90901 0x169a4b5c28f04d9) (w 0xb4419f496d904a 0x1ea616887a892df 0x15aa25ac4b50a35 0x16fc3de456b877a))) (q (q (w 0x22462e088908f7b 0x244a3e4c5bf0f91 0x116449d49138b8a 0x24de22c89369277) (w 0x1ec21dfc2c5077d 0x17041f547b18b7a 0x17462e8800087d7 0x22e9c5d30001)) (q (w 0x173c00045cd8b9a 0x22e2f1808a8003 0x5522e7c5ef02a9 0x17d40aa45e38be2) (w 0x5562fb81548bdf 0x17aa2dac6cd0b69 0x189c2f345eb8d76 0x17b631385ec8bcf))))) (q (q (q (q (w 0x1792045c6270115 0x1acc2ff45e58d66 0x17d635a869e8be3 0x178a2e6c6b50b99) (w 0x1a9c00045e38d6a 0x17be34185ee8003 0xb0a2e8c6550ba1 0x186430142c38caa)) (q (w 0x17fe30c86048bef 0x23422e9c6190ba5 0x16f43f74603866e 0x18662dd893a8c0b) (w 0x1fa206ac45f01a9 0xc044b74627908a 0x1a0e0d385048cab 0x3c44a5469f91e6))) (q (q (w 0x1ace13c82b68d4f 0x248a35ac84f0d89 0x13f447946bb8602 0x1fa63df861a8d9b) (w 0x143a345c68b0a1d 0xc3c4a847ef8bb6 0x23463068216908b 0xd4c1a680550641)) (q (w 0x24ee341851a9247 0x16ac4a5c1ab0a05 0x17524b8c96312df 0x50423f49738506) (w 0x25de226838112eb 0xae24bcc7e90575 0x1edc2c3497b8c36 0x25f628d84a90576)))) (q (q (q (w 0x16b24bfc17f0f99 0x138c34549818522 0x260e35c859a8d17 0xada4c2c81b080d) (w 0x26142cd47e98fd2 0xd4a4c2c27f01e2 0x261e02a800305be 0x148c20349898642)) (q (w 0x135a4c5c59b0d4e 0xed42d5498d89c2 0x264614d85aa931f 0x137c4c9c1a30a0d) (w 0x2e41eb499589ae 0x26662798960932f 0x13b627682c30cfd 0xf5426586790c85))) (q (q (w 0xe5c18082d1090e 0x1ef443b892a8cff 0x38a43bc541090e 0x10a44c2499b8076) (w 0x13ac27487cc930b 0x161c2be851089d3 0x1aa42c086850d52 0x25be4b785a689d7)) (q (w 0x156c2d3499d8ab6 0x265618a8994933f 0x262a4d0c27b0d81 0x14424c5c42901e2) (w 0x16b24d1c2bb0bb6 0x8342b349a5841a 0x26a6254851a934f 0x269e2d389a70b59)))))) (q (q (q (q (q (w 0xb2a4d5c32f09ad 0x1a02229c45108a6 0xee448749ad8baa 0xada4d7c9a7121f) (w 0x138c2cb49b1826a 0xbc4176851a9367 0x161c0fd854e936b 0xc8c19f454f8b02)) (q (w 0x342e949b7864e 0x361a1833f008e 0x135a4dcc331063d 0x56a4ddc4f50626) (w 0x11c18649bd853a 0x1442023c343067e 0xc8c265430d8956 0x167c28d49bf8656))) (q (q (w 0x26ce2a089b29383 0x270e080831b082d 0x9b24e2c29104dd 0x125a4e3c5ab0a66) (w 0x3f413649a99352 0x9bc0ff81f29393 0xbe43fc49cb84e2 0x75c10b49cd85e6)) (q (w 0xbe428d49cf8c1a 0x274e07c826e93a3 0x2741d241938326 0xc4c47689d5882e) (w 0x11fa4ebc2c9086e 0xbe449d49d98c52 0x277616883d493b7 0x152427482350569)))) (q (q (q (w 0x277e2ce859b0a96 0xb04072811501cd 0xb1425b893a822b 0x278e4e6880a93c3) (w 0xcc44eac9d50825 0x279e27e89a693cb 0x2744f4c31f082d 0x27ae32683a5000e)) (q (w 0x1fe44b084b70919 0x23405949ed89e6 0xada046c0e501ce 0x11ba059c7c31166) (w 0x10fc16549ef8862 0xce44c9443f8886 0x210a221c4d709be 0x452023c0470c66))) (q (q (w 0x13f42d3463384a2 0xe4c17f87da9327 0x104a3edc415082e 0xfd416549f18726) (w 0xcd43d549f387fa 0x9ec15b47ab8772 0x27de07b841493eb 0x16aa4fcc27b0571)) (q (w 0x7ca4fdc55d052a 0x27f6135826f0136 0x173e2e785f10305 0x27fe36386970a49) (w 0x15a24c6c2ff1319 0xd4072420d841a 0x27722b4c25301cb 0x1b2c32289dd872e))))) (q (q (q (q (w 0x280e0d585aa9403 0x104a502c4e10b51 0xb2a503c3390662 0x13f44ad4a09866a) (w 0x256e1ce88330596 0x27524c5c27f1315 0x110e4ca84430592 0x282e3ea83b113a9)) (q (w 0x2542506c17b0981 0x1f52507c34d05de 0xc3c4ea4a118762 0x14ac0fc85509427) (w 0x156c16541f98a4a 0x285e27d85a8942b 0x28661de83b50fa9 0xb2a4cbc3e5132d))) (q (q (w 0xb24509499d933a 0x20cc4cf82ca9437 0x110e18a8442933f 0x269a50ec65d0a1d) (w 0xd4250fc2cb09f2 0xee4508405380a6 0x2886148826a9423 0xb02446c88d0b01)) (q (w 0x1a8c2a64a23827e 0x944496454d8586 0x23ae19788ea944b 0x289e1d080ff0835) (w 0x85c10a80bd02c5 0x1ece18887b29453 0x2282515c3310a35 0x12ec49d48a186de)))) (q (q (q (w 0x2572516c2cb06ea 0x243c165495d858a 0x1a0a517c4f3139a 0x28ac49d46838662) (w 0x1a0e34188f29457 0x161a518c1f104e1 0xb0c35147d18fa2 0x28d61f184709467)) (q (w 0x134251bc2db06a9 0xe844fb41818302 0x279e16489e693ef 0x252a51cc3370595) (w 0x252e2d585a7066e 0xd4a51dc2c90a05 0xe5c1eb4a3d85ae 0x29061cb83d4947f))) (q (q (w 0x9b2417c541105d 0x21441ed4a438fd6 0xb344814a45880a 0x177412e4a4785fe) (w 0x23d421b89d49493 0x287e4128a1e9497 0x248a526c2ef1245 0x293e16282ef139a)) (q (w 0x78e0f185ff0c61 0x120423f83f71049 0x294628985a68bff 0x352529c5df04b9) (w 0x16342d34a558172 0x193252bc4fd0a36 0xe9252cc2cb0762 0xdb447a4a5b813e)))))))) (q (q (q (q (q (q (q (w 0x1a8e2e886a294bb 0x16a252fc43911b5 0x28744894a61834e 0x5ec2624a1d86d6) (w 0x152c2a484e894c7 0xcce19980668a93 0x9ba2a5c0f1080d 0x8dc39d4a65831a)) (q (w 0x29a60c7827094cf 0x2026211880913f1 0x13a2535c27f0b39 0x239a536c4af0962) (w 0x227c4fc45db8bb6 0x1124165489f84f6 0x7fc1384a6f889a 0x9e44bd4a7184de))) (q (q (w 0x3f4137497b8f7e 0x29d60c7826e94e7 0xd5253bc5171091 0xec41d14a7980ea) (w 0x5d40b781b694f7 0x29f601481b682df 0x282a251c51d0945 0xee43574a7f862a)) (q (w 0x105c04e84128d5f 0xee41d884149503 0x122c29e85789507 0x11b440a8404950b) (w 0x2a1e0f4826a902b 0x137c26c83310639 0x153e519854e9513 0x3f414d89c70829)))) (q (q (q (w 0xdec23f49c7888a 0x2a2e12382c09467 0x7c41364a8d853a 0xd4c19788f6951f) (w 0xa7416048f786a2 0x9bc04d826a9523 0x2a5619c88f29527 0x46408d81a900cd)) (q (w 0x6a616a82ca8233 0x2a5e29683b50acd 0x1bf254cc15d036d 0x19ac4d44a9b825a) (w 0x2a7641984149353 0x2a7e33a88950fb5 0x1a0a550c2850df9 0x77c2934aa393b6))) (q (q (w 0x2a9e1ba834c954b 0x7ca1e9c3d30a49 0x24ac3c54aa98406 0x2ab60ff82ae9557) (w 0x2822418c2271061 0x282620d84170766 0x20c2557c18d1395 0x176c4fc48318b66)) (q (w 0x2ac60b4889a8bb7 0x2822559c2cd0939 0xbb61aa835105da 0x149255ac7bd0f11) (w 0x77c2944525890e 0x2ae627084dc956f 0x85255dc8950a51 0x168c1064abd83be))))) (q (q (q (q (w 0x168e44a852a841b 0x105a55cc17d1571 0x197e32f83a50766 0x233a55fc3b30749) (w 0xbc41a948cf85ae 0x2a72560c3751276 0x263e163843d131e 0x9f60ec827d04b1)) (q (w 0x2b0e24084491201 0x2092562ca5d0bfd 0x297423f4ac785aa 0x2b2e2fc847d1593) (w 0xb7a470c5b311c1 0x138c2cc4acd85e2 0x2b460ff81f4959f 0x223a569c2ef05bd))) (q (q (w 0x146a02ec05d00be 0xcc426f405f8976 0xd842884ad589b2 0x2b6630c875295af) (w 0x136256dc43108d9 0x69c26c44f789ee 0x115a56fc18b15bb 0x2b8623d84810222)) (q (w 0x234e13d88d30b69 0x2b8e270841d1301 0x16b42d483bd0acd 0x2b9e0c3815a95cb) (w 0x26161cb85411309 0x9aa574c09f0835 0x22ec10e84d90356 0xb443ab421d8316)))) (q (q (q (w 0x2bb645d8a8895d7 0x27f2577c20504d5 0xecc1d14af18532 0x235646a856695e7) (w 0x226a501ca030b4d 0x136257ac1b70312 0x9ba0c4c18909f6 0x2bba57bc187034a)) (q (w 0x23542b24aef83fa 0xd7c1b5876a8acb 0x108c212871291ab 0x4cc1b583ea95f3) (w 0x2bee180833e87d7 0x2bf6124824f02b5 0x2be438284310efd 0x235e46b876c95f3))) (q (q (w 0x1b7a3cbc5410f2d 0x28fa57fc6e30a82 0xa2c16046418c82 0x2c0e19c85029603) (w 0x2c162d585a9031e 0x9aa583c20915de 0x79c1344b09852a 0x6e40df815b0516)) (q (w 0x63c5444b0b8362 0x2c360c784de9513 0x129a587c5731509 0x56a588c573091e) (w 0xb1c22b4b1382ee 0x2be44394b15858a 0x2c5e58a890c90e7 0x14f40c785730915)))))) (q (q (q (q (q (w 0x2c66547809d1526 0x16aa58dc4e30e45 0x824581c5a91606 0xa2c58382c0963b) (w 0x2c7e3f3826a960f 0x1b6037806d0011 0x107421487fb0e39 0xe041c382ca9643)) (q (w 0x70c0de815a8703 0x209441984549647 0x11561de8453066a 0x11ba592c5b90a19) (w 0x12ac2864b2786ba 0x2cae14d8a729653 0x2786163862913c1 0x269627989a51169))) (q (q (w 0x11562d484550b59 0x16a2596c0590205 0x1f1a597c55d052a 0x1b9c2e4813507ca) (w 0x1c7c124824b0e32 0x1eac426858f0bf2 0x144e28483570a26 0x1c6437385c912b1)) (q (w 0x11942fc82490496 0x17e42e4894692b3 0x19fc38d494788ca 0x53c222871d149e) (w 0x251c38c82c103a6 0xee44f982cb0dce 0x1c844ac858f07ba 0x15742b6856f0e4e)))) (q (q (q (w 0x256623285f9083a 0x92c40581c90299 0xfdc227858f0492 0x14544ac871f104a) (w 0x138427987230a26 0x27ec14a8b2f0672 0x163a598c5910aba 0x18a423d4b3382ee)) (q (w 0x2cc65988b22966b 0x216a59bc1571645 0x225438f852b122e 0x21ac304851312b2) (w 0x13cc27e82170e46 0x1b9c05c81df09c2 0x1c5439385a90b56 0x15b411082050496))) (q (q (w 0x1c5c2c8858f0ae2 0x144e2ae856f0e42 0x21ac42dc4f30b51 0x1a5c12d852b04e6) (w 0x152c329864f0bbe 0x1c7437e839701e2 0x1c9c20e883308a6 0x1b141c985a29673)) (q (w 0x1c6416585c90786 0x21ac105829f09fa 0x2ce445a85ab0b4e 0x11ea2d1c72708b6) (w 0x168c38f882514a2 0x15b438a872703be 0x1c8428984bb0ae2 0x2cdc0ad855d0ade))))) (q (q (q (q (w 0x162c289cb310e2e 0x29462d2851a8b47 0x13f447a89590e3d 0x29443fc872309c2) (w 0x2c8c3d5851b0f56 0x169a2d1c5a30a26 0x89c34749598aba 0x1c5439380b903be)) (q (w 0x1c642b8856d0b92 0x1c7c2fc85ab053e 0x13f44f988f50dce 0x168c591855d12b2) (w 0x144e59887170a26 0xb2a2d1c3010811 0x14fc4c143898712 0x294607e84149307))) (q (q (w 0x1a321e9c3d3092d 0x1312346c5b909c6 0x108c38e4b3185f2 0xc640c884de966f) (w 0x2cee0d2815a9673 0x143259ec1490e31 0xc541a84b3f8d0a 0x2d0e54080089683)) (q (w 0xdec5a2c07306a1 0x121c3e786c8968f 0x131617a84c48f9f 0x2d261f183e90ddd) (w 0x2d2437c83e50f11 0xb1c164838e9697 0x15c41f1875e969b 0xee17b803a969f)))) (q (q (q (w 0x1b4437e836b13dd 0x27be09181450276 0x2d46162892f1015 0x7440e6c1cd02b5) (w 0x2d562b9872696a7 0x1eb2560c2c51581 0x253a5abc2c50642 0x6d41384b5984a2)) (q (w 0x17de2fb863496b7 0x4de36881370e3d 0x56a5aec18f1269 0x10ec3fd41cf839e) (w 0x2d7e05580e68ff7 0x180a5b0c5610595 0xef41064603834e 0x13e0278332841b))) (q (q (w 0x2a32199c1370e31 0x16f44fc4a8d8276 0x239e2dc88e693f3 0x185a5b1c37500bd) (w 0x16e447146178b6e 0x28fe22f8a3e91c7 0x277232ac4610ca9 0xbcc52749dd88c2)) (q (w 0x2c9e2e28b26949f 0xefa4d8c5c91361 0x118450043bf8592 0x176e2e385da9403) (w 0x2c1a47bc3b911ed 0x16fc3e94b0782b2 0x24762db891c8fa7 0x220a422c2c51089))))))) (q (q (q (q (q (q (w 0x116440448838b7a 0x28762e28a1c9013 0x292a522c45f1489 0x17144f74a4b87e2) (w 0x189e42c862693df 0x25f2275c5bf09d5 0x170c498497d8b86 0x31c00280c89263)) (q (w 0x32622d8996818f 0x2c9a22fc45f1481 0x7c458c445d88ba 0x265e2df89b283e3) (w 0x23da44fc5bd113d 0x1c55749b38f56 0x1aee23086ba9483 0x20224f6c2c513d9))) (q (q (w 0x16f44d048098b92 0x234e2de88d29343 0xc3233fc4630cfd 0x68c2814aaf8b7e) (w 0x128429b848c9633 0x1642078320964f 0xc002810296cb 0x2da6142888296cf)) (q (w 0xbb25b5c4870931 0x13943e64b6d862a 0xd7c37144e589ce 0xd7c38147cd8ee2) (w 0x68c0ca4b6f8d9e 0x56a0cac4d500b6 0x8fe11f81a38476 0x2dc63b882d10f29)))) (q (q (q (w 0x7c10f857515a1 0x52c3684ad1800a 0xd741b08b738e3e 0x1e5425587a696eb) (w 0x1b5e21286d696ef 0xb241d9838f08f5 0xd843b24b79858e 0x2ac40044b7b8db2)) (q (w 0x2ac61a88317062a 0x1dc5bec0750011 0x225e03b889696ff 0x1eb25c0c27f0c2d) (w 0x110c3be4b83862a 0x136456a8506970b 0x1e342558798970f 0x2e2e0df815a9713))) (q (q (w 0x1f025c6c23b1081 0x13425c7c0030632 0x2540824b918602 0x2e5607a826c9727) (w 0x56a5cbc05100f1 0x26025ccc28d0516 0x4fc37e4b9b8872 0x2e7e21c85ac973b)) (q (w 0x56a5d0c18f09b1 0x10a43be4ba383ca 0x65c2e74ba58e22 0x2e9e254858e8b9f) (w 0x4125d4c6950e4d 0x2eae549826f00b2 0x160a5d6c479141d 0x2ba41364baf8956))))) (q (q (q (q (w 0x1dc51b4ae981fe 0x2ec60b6848c946f 0x105a5d9c02906a5 0xa2c0e74bb581fa) (w 0x4b436882c1051a 0x4b609787190246 0x73e2ba85711751 0x224e471889311cd)) (q (w 0x9c413782971745 0x2ee603781b6976f 0x2232ec65d11cd 0x2eee00f809500a2) (w 0x28fa5dec1591639 0xa640ad4bbf87d2 0x2f0e200847a9783 0x2c0c5728a3b0acd))) (q (q (w 0x2f162078baa9477 0x2f1e51d81a715c9 0x106a56ecadd170d 0x1ae430b4bc985fe) (w 0x12ac24c46b98b6e 0x9343734bcb90d6 0xa3c37e8129025a 0x4b6146828b02b6)) (q (w 0x247a5e6c2d10e35 0x7440ad4bcf87c6 0x163a0e8c28d0516 0x16ec48f49839306) (w 0xf740bd898297a3 0x93e2dd824f17a2 0x4b41278bcf0e51 0xa34145815b04e6)))) (q (q (q (w 0x1c7c21885bb0bf2 0xa3c37e82910e56 0x83423a858e825b 0x93e0ef8216841b) (w 0x9b223acaef1625 0x61c5494983852a 0x2f462438774979f 0x19a5e9c2910b51)) (q (w 0x2f56090811b009a 0x1bf25ebc5c10f8d 0xa7c1604bd981e2 0x2f762dc86c897b7) (w 0x96412d80490309 0x2f8619d850697bf 0x2ada2b1c3bb0ac5 0x16f43054ab7872e))) (q (q (w 0x170c3cf460b8c0a 0x8a44bc4be38b8e 0x92c129815a97cb 0x2f9e1dd840084a7) (w 0x1a2a5f4c2d10685 0x10225f5c5b906c2 0x5b42534a499492 0x26c611b89b097db)) (q (w 0x18c2140c28112e5 0x137a215c42d0856 0x79c136442d8636 0x2fbe031811692e7) (w 0x16562c185950a19 0x18b25f8c3a11185 0x1cc416462d8656 0x2fd633c84cc97e7)))))) (q (q (q (q (q (w 0x2a025fbc42308dd 0x1dc44d4bf9862a 0x2ff618a894897f7 0x16d25ffc3151299) (w 0xc4426e4a5394a6 0x1372601c4f51803 0x203a602c4f50626 0x1202603c82d062a)) (q (w 0xdc1654c0986f6 0x167426484089817 0x81e1038bd48993 0x23625eac36d1089) (w 0x284a606c149125e 0x2fda509c2c9086e 0x24ba5fbc5b906d6 0x170c5f24c0f86da))) (q (q (w 0x37400d85d697cb 0x175e102820b01c2 0x11ea608c337125d 0xeac2a84c139202) (w 0x30560ae82148aa3 0x305e0ff82030b55 0x30662fc8439101d 0x306e4ec83f108f9)) (q (w 0x11f423f83f30701 0x154e2a985aa983b 0x2eba123c247129d 0x12c44474c1f8b7e) (w 0x308e21289669843 0x126424e82e70965 0x12ce47a880a85cf 0x2404612c8f50901)))) (q (q (q (w 0x23d2613c449089a 0x113623f8481089a 0x2282614c61b0569 0x15442954c2b8ab6) (w 0x15542d545518a4e 0xe2e1c58974985b 0x26ba4bac14b1465 0x10e423f847d1822)) (q (w 0x30be412847c9823 0x30c60cf81a709b9 0x16a21c4c3830711 0x14aa619c209040a) (w 0x26b42784c35890e 0xc9619284f0935b 0x121c362867509a1 0x30de497847a89e3))) (q (q (w 0x209261cc8f508f9 0x51c60e4c3b870e 0x55c2eb821e983b 0x150438945d783fe) (w 0x2b643b047138e1e 0x14a61cb852895b3 0x1dba4e9c18d13a5 0x11b423783e306be)) (q (w 0x30fe11282ba987b 0x63c1378aad04e1 0x31060c78bb8955b 0x1b82621c077036d) (w 0x30f661e846d07c6 0x31163888b6f1469 0x10c43d387cd1469 0x1b7251acc3d188a))))) (q (q (q (q (w 0x1b5646a86d506ba 0x11b41b583e30f3d 0x18ac1f748d588de 0x227453386e887df) (w 0x227447286ec8c57 0x227605c86e68dd3 0x56a472c4f91801 0x26e2533c299052a)) (q (w 0x1caa4dcc05b09aa 0xa143d04b37966e 0x1440824c018e1a 0x311614286b8987b) (w 0x1ca438a82290fd1 0x311e032811c8fd3 0x312600180050209 0x311a625c5030b59))) (q (q (w 0x2ac06e42a98552 0x39612180e4988f 0x1532626c0ab01c1 0x7b45ca454d85d2) (w 0x313e07a8008972b 0x38406e82fb08a5 0x25060ef894098a3 0x22400085e901e5)) (q (w 0x22606080088003 0x133a079c3971249 0x7a413645e98fbe 0xa5c149815a8fbf) (w 0x1cbc114876e924b 0x314e153815a8e5f 0x31560ef83970a55 0x315e2e4812f12f5)))) (q (q (q (w 0x31663cd84230eed 0x172a20cc3930831 0x13f425a4395872a 0x316e0cf815a8b97) (w 0x27743c64c5d82f6 0xa7c5454c5f8ed2 0x2a6e54d86d09517 0x1b9a630c7af15ad)) (q (w 0xdac3e34135826a 0x1b9c09486fc98c7 0x31962328b4a8253 0x1dc2633c4310e21) (w 0x1f32634c7030862 0x31ae238846d0846 0x31b63d084310e19 0x1e9a637c3e50df5))) (q (q (w 0x4cc3734c6798ce 0xa9451141338da2 0x31c61d7854e9447 0x296a639c8a9171d) (w 0x1114528826d131e 0xd743e3498f81fa 0x1db41af86de94b7 0x1e8448e879c8dbf)) (q (w 0x11c41ae8c688edb 0x10c45bb479d88da 0x1ed43e185870e26 0x1ef43844b778d8e) (w 0x2ddc3b64c698e26 0x1b825bbc46d18ce 0x1dbc3e3835f0396 0x1b7457f87bc8397))))))))) (q (q (q (q (q (q (q (q (w 0x2c0a36dc6e10db6 0xa8c50b46dd94c2 0x298625587d0942f 0x285a63ac20303e9) (w 0x159615184fb0aca 0x1aa41b1836718e1 0x1efc5eb891f0fa6 0x1a543e94a178956)) (q (w 0x2a34150815a98e3 0x31de3228a3e8543 0x2b3a3cbc4e30f2d 0x1e543c8878d0a82) (w 0xdac473478f8f1e 0x1f6e24387da959f 0x195c3ce8c6d123d 0x138c49c479d8f7e))) (q (q (w 0x31e621889969273 0x31ee3df86571469 0x1f1c36d836b18d9 0xf8c3df86a9123e) (w 0x25240044c6d8af6 0x2dba63fc35718fb 0x247c3e387cd0862 0x1b3c1b5870c8f9b)) (q (w 0xd5c1a986d48d9f 0x1b8c63187a08e1b 0x1e861f286e48dc7 0x2d925b7c5410fa5) (w 0x6b45f04b65865e 0x118e2318be8835b 0x2bea5dec2051779 0x5642b24afb88c2)))) (q (q (q (w 0x2b460108ad08acb 0x2fda594c5bf1651 0x111c4b84be188b2 0x2de61d88b7892e3) (w 0x23522ebc2050bad 0x116432048d588b6 0x190614d898e88b3 0x28d24c7cbc504dd)) (q (w 0x2dfc558445b88b6 0x277e2e389de946b 0x25c2230c4610b45 0x9ec30545a38aaa) (w 0x1a2e2dc868a8c17 0x1ef24b8c86f02b5 0x235e3b5876711ae 0x27a236dc36b0db5))) (q (q (w 0x22041d283b30592 0x27a659487788767 0x1f84367836b0dad 0x2d82367c91f0f8e) (w 0x1b5e41985ab13ce 0x2f6a3f0c15d043d 0x138c3c14ab18476 0x16045368598978b)) (q (w 0x8cc3da883d0866 0x247436386c50d72 0x962119c54104fe 0x2f3439044338336) (w 0x2f361f486fa94db 0x159c23d8a191699 0x159e21c8917117e 0x2f6e07481d704d1))))) (q (q (q (q (w 0x2fa624089690801 0x152a5fbc907071e 0x2e943a683970d6a 0x31dc36546b58efa) (w 0x1c4435a87a6974b 0x318e1c98a508d6b 0x31de23f87d713a9 0x1202147c28f14e5)) (q (w 0xfcc4ec4a73925e 0xb443ba4c8188fa 0x16aa641c3d9147e 0x2fa2642c47d117e) (w 0x2ca2526c481149a 0xd842314c8789c6 0x29364838a4c9913 0x1f42645c35717d1))) (q (q (w 0x2e1a646cb490f5e 0xfa43794c8f8356 0x324e21c847e9923 0x1eee59487bb0f79) (w 0x197264ac1ed0011 0x1e6437088d506d6 0x19763c487a70f3e 0x235627185410f75)) (q (w 0x1e1c3c287830f02 0x1b6c3924c978f16 0x325c3df87c70d52 0x325e0e281231696) (w 0x1e0c3c08685190d 0x31b43df878b0f0a 0x7140918c97125a 0x287409d8b4a990f)))) (q (q (q (w 0x1b8432e84e318ce 0x1e243d3879f0f32 0x321e09181c5190e 0x1f1c3b686a90db5) (w 0x2d2c11081230f7e 0x1efc32b8b768edb 0x884091876d027e 0x1e1a3b6c2411696)) (q (w 0x1db45bbc78b123a 0x1db61208b4b0442 0x1aa4633813f0db5 0x1e7c3df891f0f8e) (w 0x9045a5876d0f12 0x1db62bb8123190e 0x1de24b8c18f12e1 0x1f1c35484230db6))) (q (q (w 0x48c3df891f0dc6 0x2dbc3c044239696 0x108c3c587870f0a 0xf8c3a146db9696) (w 0x1d0c4c287068dc7 0x31b43c587870ee6 0x1b6e09186db125a 0x31ec3e3813b1691)) (q (w 0x1d923b9c1230daa 0x1dcc3c286d918c2 0x1b6c22187bf0d0a 0x24b463346db891a) (w 0xdac3e389671696 0x1b6c3c4879f0dc2 0x48c0dc81c512e2 0x108c22187728db7)))))) (q (q (q (q (q (w 0x21cc48f4423891a 0x110c3ce46e19696 0x2ddc211813f0dc2 0x2d2c110848d0246) (w 0x1db40df86db0482 0x72c30c8b848847 0x108c3c487a702b6 0x1b6c11d82411696)) (q (w 0x1db40df8123091a 0x19cc59441cb8aee 0x1bdc37d848709c6 0x1bd211dc3e90de2) (w 0x31c4392442387d2 0x2102339c7210e4e 0x108c11d817d10de 0x1bc211dc6731922))) (q (q (w 0x1504393467387d2 0x52411d46db8e56 0x235211dc7290396 0x1d2c3a4874507d2) (w 0x1b863a386eb0e9e 0x1d1659484e30e55 0x1d1e3ca827f0f1d 0x1f4c3a287970f35)) (q (w 0x1d1663487471652 0x19cc59484e31799 0x1adc39287451922 0x1b843df86850d52) (w 0x5240a1823b0e52 0x6e44b8423b8396 0x1c8436d87d28dc3 0x2e0437d47458e4a)))) (q (q (q (w 0x10741f486e50dee 0x1adc288835708f6 0xf7425587bf0d0a 0x1c5c3a286730846) (w 0x6fc11d86e10e52 0x15dc0e581490286 0xa340c78b868397 0x1174221876e8477)) (q (w 0x1e7c3d18c670d6a 0x1f4a146c7bf0cae 0xfa437344239752 0x1e3c39284230ce7) (w 0x1ca413987bf0d6e 0x1e4411986f08d6b 0x1aa463484230f2a 0x1c9438b86730f7e))) (q (q (w 0x123435a823b0e52 0x71c15e81ca8467 0x166421887128397 0x68c160423b8b3a) (w 0x6fc5cc81b9037e 0x31b438f41a38396 0x1ad654d871e8847 0x108c3c48c670cb9)) (q (w 0x1ad4211465d8d6a 0x108c14687888847 0x15dc24686b50cba 0x26f4160428d838a) (w 0x6e40df828d171a 0xb02146c1cb0346 0x72c2bb8b8d0466 0x108e14e88408467))))) (q (q (q (q (w 0x72c5c682c10466 0x283c1fc88ea8467 0xd5c46b847f0902 0x1a1435484eb15ae) (w 0x12ac3e987bf15fe 0x197603a8b8e89d7 0x39a275c4eb0e49 0x1c8201dc4810076)) (q (w 0x30c01d83dd09d6 0x6fc156820b0bae 0x90416081b9038a 0x15dc0df828d0542) (w 0x8cc12082c10346 0x15d40e387290396 0x1d0c3f186fe8077 0xda416141a38e9e))) (q (q (w 0x82e1f1878a8397 0x8ce3928bcb0e41 0x5560aa83650395 0x13740e5c1b106a1) (w 0xa362748b248483 0x1df2150c4291701 0x2daa156c77513d2 0x1e1c3c087830f5e)) (q (w 0x49436843658f0a 0x2ca2092c6e70dfa 0x9621b4c2bd140a 0x13a613984dd82fa) (w 0x1b2c40389130da1 0x556273815489d7 0x2ca411c85110a86 0x323436c87af0fa6)))) (q (q (q (w 0x1e043c487830dde 0x1b2443884eb0f0e 0x56c0fb87251696 0x71409181b9037e) (w 0x10744228c4a8473 0x11b436783570daa 0x175e36588070f8e 0x14442a1817102a9)) (q (w 0x1ebc3e98a611652 0x1e243c086c910e2 0x1e0c1b286d90f0a 0x7dc14f85d70f0e) (w 0x6fc363866902b6 0x4ec41b803b0372 0x5560918239028a 0x1ef429f82bd0db9))) (q (q (w 0x1c8439286c70f6a 0x5540a487290ce6 0x7140a741558076 0x8e629f836882e3) (w 0x13ac3c087890fa6 0x1b244388b4b0246 0xec0b88a230e4a 0xec0aa8565047e)) (q (w 0x31cc5408c7e82e3 0x1b3c36a841d062a 0x1c7c24687c7123e 0x5c40a281550276) (w 0xf8c3c241558246 0x20dc0aa41718f3e 0x1c8411c87bc82ab 0x1b243da88710e52))))))) (q (q (q (q (q (q (w 0x8e601d87250d8e 0x8e411fc6730e51 0x1d320aac1550292 0x15d40aa42398dc6) (w 0x554558884082ab 0x2f6438e403b8076 0x15dc0e3803a82ab 0x113c1528c848077)) (q (w 0xda61ae846286cb 0x1d1209ac1350e31 0xf62231c57507c6 0x2e5400444eb816a) (w 0x1c722a1c29b13a6 0x9b22b2c727174a 0x4e406e45d7992a 0x314c08d4139814a))) (q (q (w 0x2ca2154c4530552 0x18c42ea86c1033a 0x1f4c11a8231075e 0x19ce3df868514c2) (w 0x19ca216c1910859 0x2f5c48f836306ce 0x147c1ea467387c6 0x1cc1a982cd12ae)) (q (w 0x244c1ab87510da6 0x1f4c50b8bd714b6 0x1b2c32287bf0cae 0x19cc1f186c70cd2) (w 0x118c2c8803b0e42 0x63c0f682708a3f 0x1b3e0b2815a8ce7 0x1b6638c812f0df9)))) (q (q (q (w 0x2fbc36c45438a86 0x7d40ff82010246 0x15961f185648dbb 0xb441198c730e35) (w 0x123410f815d0936 0x1b8622284148937 0x2d41eb85650726 0x119419986dd0936)) (q (w 0x2aba36ec3e30db2 0xb3c1d5854f06c6 0x12ac05a84eb07ae 0x1b72167c51d07c6) (w 0x19a436586450aea 0x298411084ab0d8e 0x24390854307c6 0xd401b82a88757))) (q (q (w 0xf8c53082210272 0x1b642328333014a 0xec09181350182 0x118c01d83ab0e42) (w 0x3e436c42a98a3e 0x2d416785648757 0x1efc35486850b22 0xf8c3e986cb0c8a)) (q (w 0x8046288120859f 0x48c24d81f503fe 0x15d436c8135000e 0xf8c5308221059e) (w 0x1c8436386690956 0x1341d586d901f6 0x8cc27d8c52809b 0xffc229890f0b56))))) (q (q (q (q (w 0xd401b857502ba 0x14fc09c821f01c2 0x19a453087d30442 0xccc09a81230d8e) (w 0xf8c39086d908ca 0x2404d8095011e 0x118c01d82a9009a 0xd639487250a3e)) (q (w 0x14a026c3150f81 0x21cc622405380b6 0x78a070c77f0e0a 0x27fc29582e30a8a) (w 0x121c1cb83d5010e 0x31643d287950012 0x2f5c30c841f0842 0x1a5c3658645123e))) (q (q (w 0xe5c61a41e38d8e 0xb3e33980088553 0x1c6a0f1c3e303c5 0xb3442f43ab93ba) (w 0x1c8c39387cf0756 0x1d402981b688c7 0x1c9c23183ab02ba 0x1c841ab86cb0c8a)) (q (w 0x31aa231c3e317ae 0x126e1f1865d0f8a 0x126a275c6190e55 0x118c0c888b10392) (w 0x1c8a0c8c035091a 0xb2a231c71b0d76 0x15d40c8449b8d9a 0x22d432587f88323)))) (q (q (q (w 0x2f5c3da841d06ae 0x1c9a28fc6c7123e 0x150e49182cd08be 0x23ca2a7c3e309d5) (w 0x248c1a682c50662 0x1d5c49880be8acb 0x210c2f285650756 0x117c166801505c6)) (q (w 0x21c1ab8211147e 0x107c21080090e4e 0x247c3e3861b0c8a 0xf8c01a87bf0d96) (w 0x56a05fc03b0322 0xb8e4d281918386 0xf8c05f851f0a9d 0xdbc24d40bf806a))) (q (q (w 0x15d405f454f8592 0x186c05940bf8e3a 0x29942eb40b38f7e 0x1c0420e8c628bcb) (w 0x121c3f1891f13fe 0xec3ae87570eb2 0xb3c18d865e8c97 0x150405f864b0ce6)) (q (w 0x1d845a7803b0eba 0x2dc41ea464b8076 0x9cc360864a8cbb 0xa540c8464b8bca) (w 0xd432581bd0bca 0x27fc24983d48c97 0x160420e84150726 0x1efc3548541123e)))))) (q (q (q (q (q (w 0x1d843ab86cb0c8a 0x1b02339c75d169e 0x1604174842b0502 0x1f1c48e86a9046a) (w 0xa062a087bf123e 0x10ae14089a10e95 0x5fc15b82351359 0x1344265854504ae)) (q (w 0xe4c17f89ff0a56 0x10741938415082e 0x121c30d86970cea 0x1b1c362891f0f8e) (w 0x1e943a7879b0f7e 0x10ae284842b0f2a 0x2641cf8c0b0271 0xc6c18a80090dbe))) (q (q (w 0x105420b86f70442 0x107438789b1056e 0x247c3e387e30c36 0xa043a5827b0f7e) (w 0x19cc215848d1376 0xe4c18a865c8273 0x191420e8415082e 0x10ac09c86cb123e)) (q (w 0xd405f864b0ce6 0x47a09cc3e30076 0x1f6c3914281854e 0x19d420e87210e4e) (w 0x1b1428f891f0d2e 0xd409c83e30d8e 0x2bac3a840bf817e 0x2fe2ba80be8273)))) (q (q (q (w 0x1f3218dc8a10699 0x14407c81c90f82 0x10ae01a80bf00b2 0x1d4c3bd881101c1) (w 0x10ac12a846503c6 0xf8c05f803b0422 0x1dfc4d0874081c3 0x38401d84eb0ea6)) (q (w 0x40400440e187c6 0x10c438041e381fe 0xd5c356442b8ec2 0x3ec0e487c70f9a) (w 0x10ac43286c089d7 0x3dc23281a3123e 0x78c27581a38012 0xd401d80e107c6))) (q (q (w 0x8ec3bf40e1817e 0xbfc27082730812 0x63c26f84d91526 0x195c32c8813107a) (w 0x2407a8af908da 0xf8c24688a501d2 0x2211dc0bf01c2 0x229411d84eb81fe)) (q (w 0x8ee070848d017e 0x147e1f18b37123d 0xf8c24688a50345 0xec070823b0a3e) (w 0x109437e40e1817e 0x3e40d1c91f0e3a 0x68a11dc0bf0012 0xf8c05f823b01ea))))) (q (q (q (q (w 0x1d9a0d1c0bf03c6 0x317c1d5840b0602 0x16c20f1c727072e 0xb142a1423b854e) (w 0x19140f1856505be 0x1f1c1ab86cb0ca2 0x2fc1f180e90e3a 0x30cc10f41e3806a)) (q (w 0x2540e181af02b6 0x22940de80090136 0x2fc0f184f31162 0x78e01a80e1091a) (w 0xf5413986c10271 0x19341da83930b56 0xd5c4f38a3513d6 0x1b2c3e3841d0c8a))) (q (q (w 0x3840f18035123e 0x1bf21d5c1a30076 0x3dc38c871718ae 0xec0f180bf0756) (w 0x1443e043ab8346 0xf8c1d5405980b2 0x16b407b82aa8757 0x6f42078009134a)) (q (w 0xeac27988a509ae 0x123407081a303c6 0x15d405f80350076 0x3861a4831c817f) (w 0x68e39184610e35 0xcca0f1c4871721 0xec23283ab8392 0x1f8205fc035017e)))) (q (q (q (w 0xe6c1ca451f8442 0xc5c03a87c0872b 0x150e1ce89008737 0x7522d8c30f11e9) (w 0x81410f464b82ee 0x236408789168cbb 0x2d9c2218a111432 0x2d045b6894d1202)) (q (w 0x5a403b889b062a 0xc2fc88bb0aea 0xf2c1e94673905a 0xf2e3dd83c5878a) (w 0xa5454b82c71539 0x16b42d389a704ca 0x21ac1e543d39832 0x1c9c0e784e30956))) (q (q (w 0x15dc2ba87250e42 0x1ca458c83d30e56 0x2f542ba87230ae2 0x5a462185f90aee) (w 0x1b5a1e5c82d0ce6 0x70c34f815b052a 0x61c1e58379119e 0x2f540b480771886)) (q (w 0x15c42fc85750aee 0x245a1e5c673105a 0xc5426f899504ca 0x282450c88bb0dbb) (w 0x25241b9836d1202 0x19cc1e58315129a 0x2fea1e5c5f9105a 0x5dc573467382d2)))))))) (q (q (q (q (q (q (q (w 0x24044a446df836e 0xf2c40746e38bf2 0x1aa42ca82b48797 0x19b433286250d0a) (w 0x1c9c43b87248dcb 0x1ca41f486f78e42 0x10e4373872b0ae2 0x30420d841505fe)) (q (w 0x15d42fc80950132 0x1c8c1e58009101e 0x1aa41e886928e0b 0xf461e287bd0f92) (w 0x12ac393886b0d2a 0x147c11946938e52 0x1aac333809f11c2 0x15d43938a9f082a))) (q (q (w 0x147e0dc85028467 0x269c2b082a31715 0x15c428f85a70b5a 0x203c2fc882d1426) (w 0x1aca28fc5751832 0x1ac437e8625024e 0x8dc11988e101ee 0x158436742338b66)) (q (w 0x2a41e1889b118e 0x11ec4808349073e 0x1c5c11986e7125e 0x1c8c2fc882d1426) (w 0x1c942b887290956 0x21ac4078c191502 0x147c38c85750e42 0x2a61e580090e0a)))) (q (q (q (w 0x7b41388b1907a5 0x17e44168a1301fe 0x15d40548571101e 0xf42054c3cb0012) (w 0x12ac393886b039e 0x1c8c2b887290152 0x2a639287210aea 0xc542218c191501)) (q (w 0x12341e580090152 0x2a6416880f0aea 0x2184119c8cd12dd 0x17e44168a131832) (w 0x197a1e8c007101e 0x1c8a1e9c0070202 0x10d41d2451f8d26 0x197e2fc841b082e))) (q (q (w 0x203c003831700b2 0x20b41e580a90aea 0x165c40185248153 0x22fc48b45258b66) (w 0x10e44d781590356 0x199c53f85028ccf 0x17e45098439135e 0x1aae16489e48d27)) (q (w 0xc5c35685750cbd 0x17e41bc83cb0012 0x2e2a32fc80f0152 0xa040ad46cf853e) (w 0x3dc37081c30126 0x2fcc03381c7029a 0x15d43338ad306a6 0x236c23f88f5125e))))) (q (q (q (q (w 0xde442283cb0872 0x1c40780a90bf2 0x301c55142818cbe 0xde442288f5175a) (w 0x276a370c80f0bf2 0x11fc50786af180e 0x17e41bc88450ffe 0x71c05446af901e)) (q (w 0x166c1e2888c8e0b 0x73c393886b04f6 0x1ca439585b30e2e 0x56a1e2c7190ae2) (w 0x9c40508187014e 0x53406083c503da 0x2a9c206840f0e0a 0x12a456684bf17e6))) (q (q (w 0x1c841e5893b1582 0xb2c21d841d0cbe 0x1abc37088db086a 0x15d41bc88450502) (w 0x28605485f9101e 0x134053c1b109bd 0xf2c45d80a1180e 0xbe4515404d901e)) (q (w 0x28650783150d06 0x105a026c04d1059 0x132054c3170d5a 0x2cf4373404d8aee) (w 0x22ac060c22f0452 0xa0602687150bf2 0x21ea1e2c04d0e29 0x2437083cb80ee)))) (q (q (q (w 0x1b8628f87208cbf 0x2432f87250796 0x17e423f8a1311ea 0x1c9a1e5c82d10c2) (w 0xf2a140c7170502 0x1cac23f82811186 0x20b450988f50e52 0x2d6c1a943cb8bf2)) (q (w 0xbe404e809f094e 0x28437b409d85de 0x275420082ff013a 0xa041e583b1074a) (w 0x1ca449783dd08fe 0x17e44168a1311ea 0x276391848f0e56 0xf2e4168c071415))) (q (q (w 0x1b5c153829516cd 0x129c25b84b902b6 0x15e443d82db0042 0x1a4c333848f009a) (w 0x284c47a83cb013a 0x8620a882d0bf2 0x16ac30882731195 0xf3410b853f0c12)) (q (w 0x1c9c37381df045e 0x244618717113a 0xf1420a80e90042 0x2740548729125e) (w 0x17e450988f50796 0x129c2bc4021905a 0xbe417783530366 0x123c01083b10802)))))) (q (q (q (q (q (w 0x13449788f50796 0x11ec2fc882d1426 0x180c4c040218bf2 0x8bc455409d829a) (w 0xf1438b87270dce 0x88416086e88367 0x1ed42cc858504e6 0x16cc3438689107a)) (q (w 0x18262548bec8797 0x1c9427185b30a16 0x1ca41e283cb0cbf 0x1b841ee872509c6) (w 0xd1c0d988c30012 0x11e41d888610826 0x1c941b68357125e 0x17e4010890106f2))) (q (q (w 0x1ca436d872b105a 0xf0a0d9c723091e 0x9ac0f989350402 0x133c2cc817d04e6) (w 0x1a143438875107a 0xbfc1a380090cbe 0x16cc43084131186 0x123c4808357009a)) (q (w 0xde4392872309c6 0xf2e41685f90042 0xb6c1a383d30011 0xf4e18b83d288f3) (w 0x28dc17f84110bd1 0x21d441e859904e6 0x2432f86850d0e 0x16cc1e5839f08f2)))) (q (q (q (w 0x138c247890106ae 0x841bc87250e46 0xf2e41683d30bf2 0x841bc851f0e49) (w 0x11f228fc82d0bf2 0x1c840d983cb0502 0x1b6c39585f90a3e 0x1dc45341b38e52)) (q (w 0xa044e184790012 0x844808a1108fa 0x20b46038a810bf2 0x1ca40d98443091a) (w 0x20b42fc802106f2 0xf2e2b781b38e56 0x24ac43a868511cd 0x104c17f8727090e))) (q (q (w 0x1cac1bc872506ae 0x1c8c2fc882d0042 0x2e9a23cc3cb0e42 0x21c410b850b0442) (w 0x1a7434c889d0c1a 0x77c38c852b0292 0xf142d987170bb6 0x147e27181230bf2)) (q (w 0x18d444989bf0611 0x78413585d304e6 0x14ac0be804b03ae 0x21d4361892b099a) (w 0x2c27188e70d0a 0x121c28f83d30012 0xe4c1cf88cd0e4e 0x1c8c1e5872108f2))))) (q (q (q (q (w 0xf141ab833d0806 0x1cac48083790e4a 0x20b4565802114ba 0x12320f0c5f90366) (w 0x6cc0f084430ade 0x20b42fc802106f2 0x227441886e68367 0x17e40a1813d0e32)) (q (w 0x24f438c41e18246 0xf3411782290dce 0x40c04783c30a7e 0x1c5c39381df03c2) (w 0x207c3948901078a 0x6cc01083790d26 0x78620a882d0bf2 0x1c6411486091345))) (q (q (w 0x230c04e8009127a 0x104c1a381e10c82 0x1c941e283570b66 0x207c091872906f6) (w 0x6cc1e8848f0d26 0x20b42fc802106f2 0x1344b783b50af2 0x841bc890106da)) (q (w 0x27641685f90366 0x77c46586130a55 0x40c4528727090a 0x78607483c50e2e) (w 0x1c6411487ef11b9 0x9cc08781e10522 0xe4c2d385ab09c2 0x1f5450c8a81082e)))) (q (q (q (w 0x207c091809d180e 0xd5c2d987290d26 0x24041bc8725078a 0x17e40d9882d0042) (w 0x78445c86dc813b 0x105c1c98273021e 0x301c3ea85ab1502 0x274565899d0ab6)) (q (w 0xdcc1b689010366 0x17e4416802106f2 0x3042fc4021901e 0x2a0463e409d878a) (w 0x1c92060c82d0152 0x1c84050809d0fe6 0x842fc857308fe 0x1cac3948723105a))) (q (q (w 0x8bc37340a187ba 0x15cc39088790367 0xde41b68725125e 0x17e41ee80a106ae) (w 0x1c8c1e2882d0042 0x2c2050c72b0e52 0xf0c542808f0402 0x1c6429f81430292)) (q (w 0x18943da88dd0b06 0x12ac28586910d12 0xe7420a85730e42 0xd5c4808123013a) (w 0x1342d9847b08fa 0x1c9427187290042 0x17e441680a111b6 0x22050c7230e56))))))) (q (q (q (q (q (q (w 0x71c03b814d13ee 0x126c17787d900f6 0x2f5449780a908fe 0x11ec010882d0ae6) (w 0x2462058c5f90142 0x2a0c2d58a85021e 0x7862b9839d0aaa 0x28c27285b30fe1)) (q (w 0xb410b80d303b2 0x1c5c44e86fd0dce 0x50c03b800917e2 0x17e436888dd0e32) (w 0x48c1e2882d0042 0x1ac430685e70c4a 0x1c94255809d115e 0xb8417787d900e6))) (q (q (w 0x24bc0f082cb0162 0x15cc054872117aa 0x13423d847f07ba 0x20b42fc80a10042) (w 0x2402016c7290e46 0x28e1bc836d0b46 0x17e4050882d005a 0xb6010856d0042)) (q (w 0x301c3ea85430181 0x842fc802d105a 0x10ec37e4021901e 0x1202016c0210bf2) (w 0x20b40108821013a 0x6cc2c2409d8bf2 0x17e42d983dd125e 0x129c0eb8c148143)))) (q (q (q (w 0x160c14084a904e2 0x5f4050809d11b2 0x183443a87b5099e 0x165c35f86b70d7a) (w 0xbfc207872509c6 0xd34247872313c2 0x15e436d82d5122a 0x107402685b30e52)) (q (w 0x208421c872b078a 0x10d421b82cb105a 0x2d02026c5f90042 0x28b4050c315014e) (w 0x22e421a88210872 0x20b40108437009a 0x2acc1a640b18bf2 0x24ac29382ff0426))) (q (q (w 0x1adc33288750d86 0x138c24385b30b2e 0x24ac43a8b3e8183 0x12a4178834d05fe) (w 0x884060853f0b1e 0x30627184870b66 0xbfc4a484eb0835 0xe4c1e988751256)) (q (w 0x165c29287170d6e 0xf1420e85b31112 0x1c9c243802d1042 0x1c8c271856f0e42) (w 0x13445c882d0886 0x10e439580b10e4a 0x22069c0210bf2 0x1c5c13983d315d2))))) (q (q (q (q (w 0x10742d98a6b11c6 0x110c39184e3005a 0x1c9402688b9105a 0x17e421c872b0162) (w 0xafc38c41b38042 0x48c35f8625124e 0x110c39180c111b2 0x1c8405887251172)) (q (w 0x208401687270ade 0x20b41e284390e56 0xb2c178858f083a 0x8421b88f5086a) (w 0x134069853f0bf2 0x75c44e88d081a7 0x24ac13681490cf6 0xa1417f840f0e32))) (q (q (w 0x238c0d9871704e6 0x16cc16b80d314d6 0x304271848711b2 0x1c9445c84430e46) (w 0x23d42b787210162 0xb2c016804d0e4e 0x1cac4108435086e 0x20b41e285f90872)) (q (w 0x85a069c021083a 0x5240d9c1d7113a 0x183438b871904da 0x19ec139827f050a) (w 0xbfc207892b110a 0x138c06080d3069a 0x1c942218723090e 0x15bc46c87210162)))) (q (q (q (w 0x13439388f51172 0x10e439583c5083a 0x10dc165882d1042 0xb42fc8021086a) (w 0x27449786e6809b 0x842fc8437045e 0xe6c004409d878a 0x10dc165882d05ae)) (q (w 0x2c62fc8021086a 0x2c45358a270e2d 0x10e4395841d0b66 0x13401680210bf2) (w 0x14f403b87ea8183 0x165c535853f0e2e 0x30340d9853c81a7 0x249c2c187190a7e))) (q (q (w 0x1af4312860d0f6a 0x20b421b85b30d7e 0x17e421c872b078a 0x274026802d0042) (w 0x7a40e641b38e52 0xa1438b871904da 0x10e4395827304fe 0x13401680210bf2)) (q (w 0x240f5815a839b 0x14fc29e8077037a 0xc5c0d981cd0b36 0x12fc481840d081e) (w 0x2b0409184a905e2 0x10742d986af1266 0x20b441084390e56 0x8421a84370596)))))) (q (q (q (q (q (w 0x1342b9848b0bf2 0x103c5478716839b 0x238c0608a6b04e6 0x23641d081230366) (w 0x10742d982ef0162 0x10d421b82cb105a 0x1c84255848b005a 0x138c394804d0ae6)) (q (w 0x1cac39181cd0e4a 0x2c601085f90872 0x34a060c3dd0fe5 0x30446c81230366) (w 0xd341a9840d062e 0x1c9425584e30162 0x16cc391848b039a 0x208421c872b083a))) (q (q (w 0xb42fc882d0042 0x15cc3908729013a 0x182c38c40b1809a 0x2451381c70e2e) (w 0x29c29a841b0d5a 0x1cac20e89b509c2 0x2d04394809d0872 0x10dc16589150dc6)) (q (w 0x1340588315086a 0x17e441680211042 0x303447086e6814f 0x189435489270e32) (w 0x121424b866d0cca 0x29c39289950956 0x283c16688d90246 0x1c840588315122a)))) (q (q (q (w 0x10dc394809d0ae6 0x8441084390e56 0x13401685f9105a 0x842b6804c8043) (w 0xb65d584de8043 0x238a010c021101d 0x6340b7404d850a 0x29e2b689fc813b)) (q (w 0x163a058c32d063d 0x1ba439640c18442 0x1dc4230877e81a7 0x843f441b38f36) (w 0x786231871c839b 0x247a099c1330e3d 0x844d041eb8042 0xc2619a8a948503))) (q (q (w 0x118219ac3870901 0x1efa1cdc8e31036 0x2c6c39243c38042 0xf2e0a1844c878b) (w 0x1e121e6c02112cd 0x2a3442043d1978a 0x118e180892a87a7 0x1dba23cc387127d)) (q (w 0x1d4a25fc7510b86 0x1d6a272c77d0b86 0x1c7a275c85717c6 0xd74392451f8db2) (w 0x17243ad45258e36 0x16fc39245358b8a 0x52c19a45438e52 0x15564ab8720866b))))) (q (q (q (q (w 0x96a2cbc1c50265 0x1f943ad459b97b2 0x1b9c09386fc8b67 0x176e550872a824f) (w 0x2b9a093c1270e31 0x274c52145e783d2 0x10c03580008bd3 0x204c1a0840508c2)) (q (w 0xd7c23786571096 0x9b2000c0210602 0x17a2021c26f0bce 0x1c92035c9d3189e) (w 0x118e395872308c6 0x21221e8c3d10f15 0x1b422f3c339065e 0x24822f4c6fd0256))) (q (q (w 0x115447945f98042 0x12f428d460989e6 0xa8445186a68c17 0xf5601083d48543) (w 0x11b2238c02108e1 0x84204446d8042 0x101e01084068813 0x11ba202c0210809)) (q (w 0x84235446f8042 0xf6601083d888d7 0xf5a1edc02107b5 0x8420543d78042) (w 0xd0601083408817 0xcfa1a1c0210685 0x841a2433f8042 0x184e01087b0868b)))) (q (q (q (w 0x244a2f0c0210bc1 0x8448e46358042 0x1996010868e8cbf 0x1f0a333c0211289) (w 0x842da466d8042 0x19ee01086c68b6b 0x1b2a343c0210d89 0x8436446898042)) (q (w 0x36010800c8d1f 0x262a348c0211285 0x844db46938042 0x11e01080468d33) (w 0x1f1a34ec0211439 0x8446946a78042 0x152e010854a8d5b 0x1f3a346c0210d19))) (q (q (w 0x844ff46af8042 0xfae01083ea8d63 0x1f4a35ec02112f5 0x844f746c58042) (w 0x1ae601086b88d8f 0x2f92364c0211491 0x845f546cb8042 0x1b6e0108bd68db3)) (q (w 0x1322370c02117b9 0x8434544c98042 0x1b0601086c08d17 0x13c2371c0211845) (w 0x8452944f18042 0x1bde01089408dd3 0x2982382c021142d 0x8449c470f8042)))))))))) (q (q (q (q (q (w 0x1d060108c828e27 0x1f423a1c02115b5 0x843f147458042 0xee010803a8e8f) (w 0xd205fc021017d 0x8452d40358042 0x1db601089788e97 0x2052059c0210165)) (q (w 0x12d44a840218042 0x1dee102815a8ee7 0x1c523bfc64507b1 0x16c4507478b913a) (w 0x16f438c45b186f2 0x15b4393478f8e56 0x1b2607886c88f23 0x1c923cbc88708f5))) (q (q (w 0xb23cec72b0b72 0x188c23847a5831e 0xdfc2e547b18576 0x11bc195850e8b97) (w 0xd8e1b186570d0a 0x4823ddc41d11c5 0x24c08f47bf88a6 0x1f1607e8bb68f87)) (q (w 0x31600180070189 0xf8c344880708d5 0x1fc090446b8b82 0x48641e868680ff) (w 0x16d23e3c3c31851 0xf0c48247c98c4a 0x63c0ba47cd89c2 0x38619680e08f9f)))) (q (q (q (w 0x1f4617982ef1229 0x1d4a3e9c1690cf9 0x5a462147d5947e 0x1f866218b7c8fb7) (w 0x1d823ddc2730f75 0x63c0b747e38a82 0x1fa620089548fcb 0x17e23f7c54111f1)) (q (w 0xe5c20547f1872e 0x200e10285aa8fe7 0x203e38c85c70e49 0x56a408c5130e51) (w 0xcbc18e4815918a 0x1ec125814c863b 0x1e142e3875480f7 0x2f042d445358a6a))) (q (q (w 0x1e8a40dc78f165e 0xe5c29e875d0b86 0xc840e547a38726 0x112c40e805380a6) (w 0x56a0e5c78f088e 0x156c2c781771866 0x67c28c85171142 0x13f41978772903b)) (q (w 0x14d440e8053058a 0x264a0e5c78f0396 0x14d427e851b0b12 0x1dce3c7847b00a6) (w 0x163a40ec81d0f1d 0xdb40bd8177142a 0x207429a81d506e6 0x1e3c0cf81cb0ee6))))) (q (q (w 0x12f440d41cb90aa 0x1dce074840686db 0x20763c085c90ead 0x752416cac71245) (w 0x1b2430a483182ae 0x94c2c784bd1036 0x193c32480c90dda 0x1d7417f8397080a)) (q (w 0x22e42b6872d09ae 0x9cc38087550ae2 0x16a420e8453104a 0x13cc0be81a1116a) (w 0xc98f1e 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,21269818390574420968074422795507040273),(6,123624987840968476690931730),(16,316941969902793790644325793824),(22,71032730812568866141847708),(26,74962256289190918019350625),(29,136352395354240),(33,1094478076094775450),(35,6774587278111916776881606179225670),(38,114852565058373786924490781),(39,111611974123661),(41,8634058125577939419307),(44,1035941724151701638),(46,15717511525130361974661126),(47,1121528814205796553),(53,1094478076094685318),(54,9799082127),(61,75262716654000418264940687),(63,66498631664592116614594705),(68,824242854582894726),(69,130869245464505973024653331),(70,534854176828936409132123234440),(78,8486344547101800751238),(80,1058470171944550607),(81,9335147004664445804751),(83,9187325328253854843050),(84,990912328505090187),(88,1053957225595887754),(89,626464155521392690510996897824),(95,74961887142613322904313953),(96,1121530463204868153),(98,10201784459),(99,12215058583),(100,338961783795768761131535197622474449313856),(105,9150449851754151936057),(106,284754017687061764280986845206),(112,981899631356141706),(114,65288746528717261354746001),(121,563013181850214474),(138,66801121396443998319747208),(140,544755278406032920444406988938),(144,3121280),(146,85772108693537),(147,105563586494497),(148,85772108308513),(150,123158255870139),(153,123155504037921),(154,105563317608481),(155,123154966519841),(156,1035941176878358592),(170,119857236893723),(183,1035927981263011974),(184,1117024664016519257),(186,11409891470),(192,13355924648406880313355),(196,139103993348269),(200,16174710956),(201,1058449279075721355),(202,130305752514731),(209,12766200854575686836250),(212,1040448076048335047),(214,138554573168781),(217,856730678146176996341057290266),(229,579421832812652756472796676225),(230,9150404786065225777184),(231,16912932981),(232,132504104706235),(238,17833685210871661313736710),(240,8634058124473125273682),(241,109412029908202684592807978),(245,576514084792107040),(248,1099011912359174291),(252,921139219441970303187357958226),(259,4462635249165735560861499163648144),(261,1135030259722166361),(262,616567288136508743590943850657),(270,1058448729185902765),(281,626470808745980222817856749714),(284,1117015865373171770),(285,9335151509363249029277),(287,16644243545),(288,1062978718636040394),(291,1013416031648391321),(295,11437499272096421175318),(318,11585118260682304167978),(320,68723839295520),(326,911161652015335420691390824488),(327,986394433816969373),(336,37783396492986988307562525),(340,13651108587333000847410),(342,111230326070596813047300186),(353,222656742391880),(359,8670811988389457379462),(369,1139543212648267948),(371,891425031574052344718489354278),(374,986402131404865678),(388,9150670554528803823816),(390,13577380165530571038800),(397,1085484072322023622),(398,995415378242396298),(402,13429788193594314154028),(409,123158188392481),(410,1013428676904624273),(415,1504246261309063238),(416,1504246261309063182),(417,1504246261309030414),(418,1504245711217672206),(433,15200693639617891115040),(434,626472622208456073814322970781),(436,12322934004627232382990),(438,616567892931509490425475326081),(448,123709286916241),(452,132505379938449),(453,1085491220019650705),(458,4243124977508542398470),(461,309519165923766794971609792538),(469,132506185105441),(473,73148646149313139567640714),(479,1013423729370775712),(481,3383424),(482,131957099831405),(485,1121520016233603229),(486,576514084792041504),(488,9298240005718076661856),(489,12953297049),(490,188022394601542),(491,188022394601494),(492,188022394503190),(493,188021991850006),(501,36574175471427282584936465),(503,36271316764167578900299800),(514,1558296054712647754),(515,1558296054712647706),(516,1558296054712582170),(517,1558295504352788506),(524,990912328102002771),(529,12953559197),(533,9298023790046486437952),(534,129207784661131),(537,11585046203638290464813),(543,121510733349021),(545,76171255940846431783051471),(550,1121520016233332893),(553,139103053611165),(554,1139540462124204220),(556,316947410253454002462004609046),(557,7140032177226189398194074076061728),(558,12987016787981905813536),(559,1540294300586934342),(560,12765628834750780792858),(561,109417084915129649931706447),(565,66526963794000),(566,12987084341976316444704),(567,12987084341976316379168),(568,12987084341976047943712),(570,102816753746090),(572,1013428676904296593),(589,76473708761179823500034248),(593,124807925784691),(601,9187564039926302974112),(602,1121528814205984976),(607,1117005970171502670),(610,1117024664621293736),(612,63145347830456800377835441619514777626),(621,8670987647470515396778),(622,1414224295265525810),(626,1117012567241269338),(628,1414234198319259698),(629,136355549544577),(630,33853944816845430664527916),(632,4722884455657577725994),(635,1085496717980573866),(649,139104932995244),(655,123158188490785),(658,131955220553809),(660,1666395641519759410),(666,131956429291649),(673,16644964481),(676,37783396502006285545832488),(677,12765561280206010277917),(678,297140974715045566830726447156),(679,76473708761179823164465352),(680,921139219441970303187357696050),(681,1139547611231649980),(682,13208904651218371756102),(689,1135043461982863577),(690,614091105900292572028834799814),(691,42041866003515193329132112970132127888),(692,75263602025646816876478609),(693,136355885326525),(714,7627097173532180577970737516093496),(715,123158255566881),(717,11585257889863274291250),(721,76473524289237686672859340),(728,75264524637605818181296335),(729,8855301932278463569979),(730,3539072),(741,9335174030110903509197),(742,216055242899462),(743,2250764014361141116938),(744,222652312666118),(745,224851335921670),(746,224853617901608),(747,6936818045460759527558),(748,3449143),(749,138548934615101),(750,2842939),(751,3547451),(752,316950432973831408656149200956),(753,216057524879400),(754,846779546565034118),(755,129207449002171),(756,85771571175457),(757,3416349),(758,3547421),(759,220455571390504),(760,3186987),(761,37480722275684918531293224),(762,3219829),(763,2711851),(764,576511335945879578),(767,1139547610023592096),(769,15906717905),(770,1441220604597854264),(771,3383607),(772,76473708761182573486997692),(773,1121528814205796521),(774,3547447),(775,3383611),(776,3416379),(777,68723839074333),(778,1008911882130563130),(779,14020088512500852293692),(780,563003285842886688),(785,2892097),(786,3547457),(787,74962256262170965898117152),(788,132506252378321),(789,1116992773347090489),(790,37480722275694266527842348),(791,891425031574052344718489616454),(792,224306009833544),(793,75263786704774878870053000),(794,12987016787981636993041),(795,3023183),(796,3481935),(797,3514703),(798,3383639),(800,1139543761330069661),(802,3514711),(804,3449175),(805,1080969476101734544),(806,8634067138824709456076),(808,3514715),(810,12322906983029065515087),(813,1139516820946157725),(814,6973693518111768363158),(815,563016481593032760),(818,576491542320398358),(819,576527276448301081),(820,3449191),(821,3481959),(822,576527280542253112),(825,8634008573885799284871),(826,3416427),(828,3481963),(829,3440768),(830,129205166981262),(831,34760602292582301121052751),(833,623996742093032377856596467912),(835,3408000),(836,3506304),(837,68727060914256),(838,563012083009781840),(839,3473536),(840,576493191252230170),(841,7708172398800220013494626989596701),(842,138555109056627),(843,3449203),(844,1504253408134668358),(846,4169450602750334468113),(847,623996742093032377856596476104),(849,205060126621702),(851,576514084523606048),(853,1090001416717295821),(854,562985691509047338),(855,4722884455657577693222),(856,576524531696156754),(857,96718788228419618752167965),(858,123155772473377),(860,563016481593065532),(861,4722848418613416312911),(862,576496490391011357),(864,70373106745376),(865,3383667),(866,544999334170386520),(867,106392593294463480296775777),(868,27808651491857247890653213),(869,66524816007200),(870,76473708761179823231574216),(871,139101174472876),(874,1080977169931051089),(875,626472622208528145703354466485),(876,563012083009576977),(877,544988887132012576),(878,40546322231644941599426053730656018587),(879,842274847224807566),(880,28455182449),(881,4722803382066648186909),(882,888879638445361721622848348216),(884,576493741612023834),(891,4722884429816101527578),(898,2596455474971368998528150712025120),(902,8855328947281171587153),(903,4722911480553876947000),(905,4722929496602325114972),(919,9150512902143969075257),(921,9150593972441799458873),(928,103371644061172647422713878),(929,106390195055573522660458525),(930,576527279736946744),(931,4722929486155286315037),(933,4722875442959758254112),(950,70373106712608),(953,1558330689396105298),(957,103916265373864),(959,235851150311446),(965,12215058455),(967,16913006721),(968,2039922),(971,1013430327178821832),(974,16913399937),(976,702645111263797276),(977,614092012299338219039987818579),(978,8670987648018660417692),(980,12322934004627232383050),(981,14832836817),(982,113813011112078),(983,9150621011627119288416),(984,38689205292379185279860768),(985,1058459725644046478),(986,3449209),(987,3088705),(988,38690090862208707044245536),(989,14020520895449146466411),(990,13872496542763753201752),(991,76471937635019480533991564),(992,1035941727305842822),(993,66498705451566761984024716),(994,8080516178031825715357),(995,70373106745400),(996,2629760),(997,131951059804241),(998,130300718751824),(999,129205167005838),(1000,1058466323519627465),(1001,1058448729051349127),(1002,103371201222221288081719318),(1003,119311240405195),(1004,977397681265098894),(1005,113811735789703),(1006,116562259992721),(1007,1094478076094881946),(1008,932338592495321231),(1009,9298023770806375309376),(1010,8671005645374336647302),(1011,15771983930),(1012,74962145586224425309110424),(1013,1094477525801844870),(1014,11437526296992653131814),(1015,113643749973274493660364825),(1016,576523980396781594),(1017,1558308699096301594),(1018,2629947),(1019,8154325639884241059904),(1020,1139543212648366288),(1021,1013430323420307610),(1022,869296444452176025),(1023,1085491219751624864),(1024,1139513522008596634),(1025,1139544860908789941),(1026,55314591967526261657600136),(1027,3514721),(1028,37782510941179012280967200),(1029,1085491219751575712),(1030,15033958529),(1031,16107700353),(1032,139104395559032),(1033,3383643),(1034,1139540462862172328),(1035,1008926176184377434),(1036,102814874558598),(1037,75264635345073714113085569),(1038,1035951072483483750),(1039,1139534415280070816),(1040,1013431426891784399),(1041,1139534414675706009),(1042,139103322218696),(1043,139102986444973),(1044,106115288629401),(1045,1013426478418354376),(1046,5132029055486026288220689879654604),(1047,309521584070535900715876286496),(1048,1080969475833299088),(1049,139103053766856),(1050,16643792985),(1052,1117015865104736310),(1053,2892119),(1054,3416445),(1055,12953485480),(1056,1581236),(1057,213310893555784),(1058,1035948324778795213),(1059,102815814008966),(1060,129758144315579),(1061,3383631),(1062,1013431426219999344),(1063,3416411),(1064,2842967),(1065,16912490617),(1066,16644571265),(1068,136355549806721),(1069,1139544862318485692),(1070,136354475802753),(1073,127005875323022),(1074,1134992872366907451),(1075,13208413754460270542886),(1076,128650578813027),(1077,133056611278947),(1078,8634085096041432768608),(1080,3481969),(1081,1135030266030686301),(1085,1040445877024571527),(1086,596758434119240261596547211430),(1087,8634058125027579117706),(1088,8634062630277010899082),(1089,37783211921949166198521888),(1091,123709890977992),(1093,102816753819802),(1095,1918659564040838266886),(1096,13872496542762679066649),(1097,4612194984015327526972),(1098,3416435),(1099,114363102060679),(1100,13651153631026661179442),(1101,1053944578527314058),(1103,4611978784841578840090),(1104,132505379938511),(1106,129207784136843),(1107,1058466322848465038),(1108,129207784038539),(1110,11806492734451232464928),(1112,1139543212648317098),(1113,139102985822269),(1114,1139544862318485724),(1115,105561236906039),(1116,2040035),(1117,1859767),(1118,1139531116342493384),(1120,139100838338653),(1121,990912328639144083),(1122,139104060407989),(1124,91269868142731),(1125,11585073225236054728730),(1126,134706416476306),(1127,1085481323139809415),(1132,1013430327178813600),(1133,1085491220020134095),(1135,1139544860908855483),(1137,14020088508102268911676),(1138,1139539912234213546),(1139,1657393389933256784),(1140,7084252354570109820987),(1141,121510599155912),(1142,1058469622188753101),(1143,1080969475833266320),(1144,136355080093896),(1145,9150670557827942711496),(1146,136904298930380),(1147,995414828620832910),(1149,8634112159971199967296),(1150,129203757498507),(1151,1914089222441615402),(1152,123709286916303),(1155,1117016416404635800),(1156,1094477526070542490),(1157,869297544030929050),(1158,123709823721632),(1159,139104060383445),(1160,990912329109119178),(1163,1139544861244612796),(1164,851278746333962378),(1165,1013430876196315281),(1169,8634058125577939419334),(1170,103916399558813),(1171,11806479192865420607517),(1172,1135037413930541228),(1173,13356005721448725102666),(1175,123709622419609),(1177,9298244509318241820880),(1178,134702725243050),(1179,316941969902793790644325449754),(1181,9298244509318241714380),(1182,1139534414675976345),(1187,436899747295928345),(1188,114363102478471),(1189,9335151511563212128465),(1190,1085491219147604103),(1191,1013416031648415897),(1192,1035942277397692616),(1193,123709823778905),(1194,130307229155533),(1195,13208413754460270772294),(1196,1139547610761887925),(1197,76473745663681217957617864),(1198,1058472370229600461),(1199,8671005666267071373512),(1200,8707921672962785788108),(1201,1139544861982859477),(1202,129758144512075),(1204,123709354016928),(1205,869297544366366874),(1206,1139544861982859464),(1207,9335151511563212128460),(1209,846779546430816403),(1210,1013430876330533009),(1211,123708816728209),(1214,596758433233301074223644999712),(1215,264944558653512676857186967592),(1216,1139540462862344379),(1217,1139513522210095258),(1219,8486439136441965019275),(1220,579425459663903088503338655944),(1222,129207783759947),(1223,8154375214670621786268),(1224,1139544860908806301),(1227,114852565094406983399596124),(1228,76473450479738995181469900),(1229,4381495706021261461097490666356870),(1230,76473745650166570851860680),(1231,9335174027361318961352),(1234,1139543212648267957),(1235,9335169527061367455956),(1236,128457260727661745998151750),(1237,1062978719844114637),(1239,9335169527061367455961),(1241,121510599188622),(1242,132506990485703),(1244,130305953980587),(1247,1630361895557636173),(1248,9335156015712461103312),(1250,1139516821147566234),(1251,1139544311085883549),(1252,986391685037965469),(1253,8929066404872709161106),(1254,1139543212648243401),(1255,1950157048700657686),(1256,1085497267132694729),(1257,103366643654795),(1258,1089992070801293514),(1259,1090000317541212365),(1260,1085491220020101280),(1262,12618090917005437370447),(1263,7708107968796173888456230609363004),(1265,9335137998014946812064),(1267,9335169527061703000269),(1269,73148646153823889913397452),(1270,626470808782878213465190285513),(1272,120960977551443),(1273,136903761952921),(1274,96718788498638895130804256),(1276,1441220604597854240),(1277,1139547609687875765),(1278,8929070911221921120426),(1280,4722884453457749278799),(1281,139104597278893),(1283,130306826453197),(1286,131957033582792),(1287,1035947225267167434),(1288,1058466323519676623),(1289,1089994819580321997),(1292,1103511116020621519),(1293,1089992070801252557),(1295,76473708765686172778922184),(1296,1139516821147631786),(1298,1121502422705086617),(1299,1094495119531794579),(1300,93702598165047054264844328),(1301,9298244509318241714379),(1302,76171514199766512648708300),(1303,1139543212648243404),(1304,1094477525197996179),(1305,1013430876330262673),(1307,127007486197895),(1308,130306356682952),(1309,626472622208523650349258932396),(1310,936862535436583047),(1311,1540294300586934294),(1312,1089973926375932043),(1314,3394610782213591580694),(1315,1085491219146563655),(1317,9187568543526937108682),(1318,614088989948012804407853056152),(1319,9335137988668561154249),(1320,990912328639144093),(1322,284754017687061764280986845209),(1323,76473745654662473696542925),(1324,70730278001255868154872008),(1326,1121520016837714127),(1327,9335137992516986142927),(1329,136355549880520),(1331,139100906021032),(1332,129205167079578),(1333,114852675792881974466011165),(1334,15436726343),(1335,123709890822301),(1336,102816485294234),(1337,1013424279059169433),(1338,129205234262170),(1339,1085496716839960763),(1340,113813011087499),(1341,119861331779730),(1342,109412816633991),(1344,120960977551507),(1345,120411087610010),(1347,1094478076094881962),(1348,8670987648019868377226),(1349,1139516820744831129),(1350,106115020071065),(1352,869295895300276381),(1353,103366643761299),(1356,11409670183),(1357,85771571437601),(1358,1139531116342476954),(1362,13651113095330338922551),(1363,1085481323207401670),(1364,1103514961828012178),(1365,896344759033901351275193958474),(1366,76170997470230225832083610),(1367,1657391190909968464),(1370,931005871208085898440947269720),(1371,13651113095329869160503),(1372,129206173147179),(1373,1878064824006098994),(1374,11437499272096421175334),(1375,133055739748498),(1376,9298244509316563935374),(1377,8302030247448095752349),(1378,9335174021313870815392),(1380,9187491979584358441120),(1382,128108541304966),(1383,13577366650333239713809),(1384,6973707030560253272199),(1386,129207784546474),(1387,13577380161131920351249),(1388,76170370280882236046180384),(1390,1135039063265132714),(1391,129207784399021),(1392,623989789920938291659305222299),(1393,1139516821147066461),(1394,9335169527061367193780),(1398,8670951612624236003466),(1399,102816753819818),(1400,76473487157030168680571050),(1401,121510666330258),(1402,837764649587949706),(1403,12550774938),(1405,12322906976431257542726),(1406,136902151184556),(1408,869297544769216672),(1409,9335151511563211866284),(1410,76473561182700542774050987),(1411,9335133471323024957600),(1412,1139513522210095274),(1413,869297542755672207),(1414,129207784521915),(1415,74962403921718345498804402),(1416,1053969871657287846),(1417,12416614572),(1418,1135028616763613340),(1419,9298172442926029996188),(1420,1080994218401956011),(1422,76473413581726355199271084),(1423,1058449279075893306),(1424,8301755493780462215197),(1425,1974452),(1427,15235178663),(1428,1657391190910009447),(1429,1139531114798727325),(1430,914332989407846546),(1431,1139547610761617589),(1432,1117024664621359272),(1433,1121530463204868265),(1434,1085491220020134100),(1435,138553095626845),(1436,129207784562827),(1437,12685050024),(1440,1058466322915647630),(1441,990912328101871750),(1442,114363102478481),(1443,123708951314577),(1445,136354475475033),(1446,1080981022584717456),(1448,1085491218744606873),(1449,16174817460),(1450,1892466),(1451,8634058125027780444298),(1452,1121520015226929305),(1454,134705946517685),(1455,65288783476248604570755208),(1456,1139545409590984885),(1457,1121528814205788361),(1458,128657693171867),(1459,102265051635847),(1460,37783211921949165929889821),(1462,1058466322848104590),(1465,106113677393936),(1466,869283246352506959),(1468,8855450582408893153424),(1469,8265069165717538734161),(1471,13892731023),(1473,1058466322848489614),(1475,9298240006267967209642),(1476,9150639029324163661929),(1477,12953485484),(1479,1058472370161959051),(1481,981870491076845706),(1483,927826745054322822),(1484,106115557187752),(1485,9335115474518849102011),(1486,106113677795356),(1487,1139540463198101692),(1488,129758144512187),(1489,842273747646120104),(1493,8043694750228364476572),(1494,8486515703133456908449),(1495,113643749955257346237980728),(1496,133056142041223),(1497,936862533154881671),(1498,990912328102273181),(1500,93469629620359),(1501,10403111055),(1502,1139542662825058485),(1503,12618117945200270843926),(1505,74961702841848658344345752),(1507,76473708765688922161774772),(1508,120410617364555),(1511,103366643785875),(1512,8486484121854260568154),(1513,1139544861982597307),(1514,1035951624051876045),(1516,85768014356507),(1517,846779545691775003),(1519,94911671576630870917136428),(1520,106390084321065885076029457),(1523,1117027412326547608),(1524,9150598484838728335512),(1530,1914089222441812010),(1531,614090803336688178754885976208),(1532,1058466873409659027),(1533,8634008573884658434183),(1534,1058466322915647623),(1535,8892389113150192607367),(1536,9298239962829606625341),(1537,1085496716705767594),(1538,1085496717511073962),(1540,1013428677307007121),(1542,8302021235300837630105),(1543,1013429227197423769),(1544,76473708765680674817704089),(1545,1013430876934668495),(1547,139102986346675),(1549,1121528813467697312),(1550,123709823328401),(1551,13872496542763753201720),(1552,299615645535516606649866469382),(1554,1121520016233693344),(1555,9187491980133442781341),(1557,9335174032310597722319),(1558,1139544311153205436),(1559,1139534415280013472),(1560,15772237997),(1561,139104060121269),(1563,1013430876397731993),(1564,1121520017038999712),(1565,1139534415615631505),(1566,981870491076804751),(1567,11806492703664235683872),(1568,1058448727910523015),(1569,113810863341703),(1571,55617266144289887205113992),(1572,119857237680263),(1574,65288783476248604570755222),(1578,13651108582384392953911),(1581,12080996520),(1582,15637840043),(1586,136349643186265),(1587,9298275991627162722397),(1591,1134990677303369817),(1594,1103514962096447634),(1595,73148314112430563477061792),(1596,940872213253382008009491488797),(1600,1085491220019675289),(1604,12322934004626023915534),(1605,9150598480437997404241),(1607,76171182140359338062487722),(1609,1139534415481405600),(1610,842273747645841542)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2452350,get4 s2452350 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2452350 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x228416584b512b9 0x1d4c064855b0343 0x3263c784f316c6 0x18520d0cb630341) (w 0x135c17f86c91742 0x9cc38388171172 0x16a420e8453104a 0x5f40d0855b116a)) (q (w 0x215406485c916c6 0x72c3c7880f09e6 0x30cc59d84548193 0x180c28c858f02ee) (w 0x17243ac41a18f1e 0x2bbc4fe41cb8f06 0xb2c2ad81a084a7 0x1e3c42a837506de))) (q (q (w 0x68445c88b08343 0x68606488550f1e 0x15c40b7807b1645 0x13cc491856f05ae) (w 0x113c225882516c6 0x32440688db0ffe 0x1ee3c788550342 0x14542c7855d0321)) (q (w 0x2cea1bac78f09fe 0xcbc3c785ad118a 0x12f44c388b10642 0x12d428d8951091a) (w 0x1ec2b6837516c6 0x32442a878f0342 0x20c4155407b901e 0x16ac20b86dd021e)))) (q (q (q (w 0x267c2ad831509f6 0x2f541b982cb133a 0x14d421c847b08fa 0x1ec45c856f0f1e) (w 0x12f459940c990aa 0xaae125858e8343 0xdd63c385c90eb9 0x1ec0648a5f1019)) (q (w 0xfdc29a407b8f1e 0x53423f40c989d6 0xfe43c7843905e6 0x170c3ac44b580f6) (w 0x1f0c20a44bd8f32 0xa9c00480f781ee 0x12d40e1807702b6 0xbbc16387d90872))) (q (q (w 0x146c27f804f062e 0x3243c782f305f2 0xc6c527880d00f6 0x1e3c16382ef0192) (w 0xfc4406404f80f6 0x1ec027830f0596 0xc6e087814c8193 0x21741bc847f125e)) (q (w 0x20cc1dd85ab0192 0xc3c16583b1153a 0x3263c7804f00f6 0x32427588f50a69) (w 0x154a064c07b061e 0x24044ea847f0636 0xfec21c83f1082e 0x1e3c03d84eb0a6a))))) (q (q (q (q (w 0x256c1d2431b8192 0x20cc45e8a810762 0x3243c7804f00f6 0x2a45a144b58636) (w 0x21741bc8439129a 0x1e3c064831b096a 0x25442e582ca8153 0x1a8a064c37907e2)) (q (w 0x3244064015802a 0x1e3c03d804f10aa 0xfc429a40c9901e 0xc4451782cb09d6) (w 0x324027807b0f1e 0x5342c6823a8637 0x6f40e1851b02b6 0x261c52b83208477))) (q (q (w 0xc6c2a78988896b 0x1e3c42e84eb06f2 0x153e06480a9009e 0x8ea2a9c2a70299) (w 0x17fc02788eb07f6 0x1ec47a83310f1e 0x171c39280c90a9e 0x1ec1f8882b0e32)) (q (w 0x5211dc54f009e 0x28fc22f81f9016e 0x561cb86490d2e 0x19dc26584e1121d) (w 0x15b41ba8487002a 0xfd419086ef007e 0x16443eb836f0752 0x170c17f83dd0f1e)))) (q (q (q (w 0x2a440b85350a9e 0x1e0c03d80c9103a 0x8ec38c85c90636 0x14d4475831b096a) (w 0x1ec3c7854f0476 0x5606480a9009e 0xfe00a856f10b9 0x1ec054c3f110a9)) (q (w 0x6f440a40b7807e 0x23ac198851b0972 0x13ac2008379125e 0x324027807b0f1e) (w 0x15bc05b803f002a 0x5640781c9002a 0x118201fc2f11245 0x17243b2404f8ca2))) (q (q (w 0x190a03dc0150ea2 0x19fc4ee84e11352 0x14d41ee848705a2 0x15b41ba40b780f6) (w 0x217440b80b70193 0x20cc52b8a58816f 0x8ee0e1853483f3 0x5cc337817f0bc5)) (q (w 0x125c24e862f099a 0xf64321866b0cf2 0x8ec0ad81f70f16 0x14d4284857b0ae2) (w 0xff40e58375090e 0x217403d881d05a2 0x138427f83dd05c2 0x2dc2b681f900be)))))) (q (q (q (q (q (w 0x217400a878f0396 0x1fe205bc81d0a6a 0x21743c780b70b16 0x163440d40b78a6a) (w 0x1e3c27987f90c16 0xdb20b9c53510ba 0x14d442e851b0b1a 0x205c33f80c88477)) (q (w 0x32603d885d07ba 0x17d413581d70aa1 0x18bc266866f02fa 0x18fc3358679112a) (w 0x7dc3c583d90c86 0x14242bd83dd0b22 0xb8403d82d10a6a 0xdd4243878f0ae2))) (q (q (w 0x6440e5885d0ada 0x542b689eb0b4a 0x13f44f984ff09c2 0xb1c42e878f0a6a) (w 0x8ec27080c903f2 0x2dc30a81730396 0x217400a878f103a 0x2de42e856f0a6a)) (q (w 0x138433f856f1039 0x205c0e5807b07ba 0x1eac1c18a2f0c9a 0xec42b68375002a) (w 0x217429a80b70712 0x2dc1c4890f0f1e 0x56a03dc5350f1e 0x1e3c0de81c312b2)))) (q (q (q (w 0xe3419b853510ba 0x2dc3d582f300f6 0x23d425e407b802a 0x23d43c940b780f6) (w 0x32603d87570b86 0x215403d837f11e9 0x14f445d8b0e82e7 0x1bb405c872c8397)) (q (w 0x1be405c873a83f3 0x1ea0fcc1f90b86 0x66c12e40a98152 0x18ac069423b833a) (w 0xb8621c89ea81a7 0x213c4d7841d0809 0x19fc1cb863f09c2 0xb84272830113ba))) (q (q (w 0x1ec1ee878f0192 0x32625e8015097e 0x1cb2179c44b13cd 0x86418dc73b0b86) (w 0x7e451f86470c1a 0x13942bb815d01a6 0xbe417782e1094e 0x324165892f091e)) (q (w 0x543c782f3145e 0x1ec39380a907ba 0xb8603d88f50193 0x1e3c170844b14ad) (w 0x32603d80c902e6 0x2a43c784910935 0x5cc064851d0f22 0x170c3ab40a985f2))))) (q (q (q (q (w 0x12e459d42e18f26 0x14743c880a905c2 0x1e3c06485ad118a 0x16aa054c1730a36) (w 0x70c0ad85570aa6 0x13fc27e892f0392 0x11fc064878f0152 0x322054c07b02e6)) (q (w 0x273c3d1436d8ae6 0x7e41ec8a450c8e 0x13942ba831b01a6 0x122c17082d11382) (w 0x139405b830106da 0x112c1fc89cd05f2 0x2a420e88250872 0x32428e8791097e))) (q (q (w 0xf7400a878f02e6 0x30ba00ac80f00f6 0x156c4b1407b9016 0x209423b89ec8153) (w 0x13fc02f40b78872 0x1e3c23b8811104a 0x17e42a857b101e 0x204416584ff0151)) (q (w 0x11ec1c2837f0af6 0x215400a878f00be 0x213423e405f901e 0x1e3c2c8805f0902) (w 0x20344078509002a 0x17e1cb8406802b 0x14542d481a50a25 0x13fc28940a98b12)))) (q (q (q (w 0xf6a054c0a90a36 0x1f2415b40c9872e 0xccc1ab83cc82e7 0x1c7c00a837906fa) (w 0x144a0fcc0a906f2 0x7e420e8c2b1406 0xcb44b040a98152 0x2a438d41f989ae)) (q (w 0x14441e186848153 0xc6e397875085c3 0x61618585f70309 0x1662185c60d0b69) (w 0x2aec343436d8242 0x31040f48bb086eb 0xe2600a86c08707 0xaee15880150575))) (q (q (w 0x32021c6c8ff0d1d 0x20121facb5114de 0x46a018c0310186 0x1a3a1fec273083a) (w 0x16e41b644018cf2 0x1e2c332436d89c6 0x1264335868e88c3 0xd4c18781a88933)) (q (w 0x7ca0d4c7dd06a2 0xdac237449d813e 0x11e61fc847888df 0x212225acc1d104a) (w 0x1022189c4f90626 0x5b462144b9884a 0x11bc571850e897b 0x157458144bf86d6))))))) (q (q (q (q (q (q (w 0x24d42d444e582b2 0x63c45844eb852a 0xfd609e83f489f3 0xb9a27fc3c30d51) (w 0x18ec34442138426 0x146c25487b885cf 0xe36180838c8a6b 0x102a2a7c8530e51)) (q (w 0x1c8c39383970602 0x1672205c71b0e3a 0xb1401f45538242 0x156e443847c807f) (w 0x16264a8832f1311 0x1d5a2c6c32f0699 0x134c4a845c792ae 0x172e45c848b11e6))) (q (q (w 0x17d61ef83e10c61 0x18c22fbc2e70ca9 0x316a1acc35b06b2 0x28fa305c2c102ee) (w 0x18561f284711076 0xf32315c17b0989 0x12e2317c5bb0862 0x9e41c444b981e2)) (q (w 0x1a22095c2b10256 0x18c616883898efe 0xde01b807d0f7d 0x221a03ec27b0aa5) (w 0x13cc4244553870a 0x104c59684148c7f 0x193e32887f28c87 0x1a1a32acbbd1475)))) (q (q (q (w 0x23dc604466f802a 0xdec23f837b00e6 0x100620084d08cef 0x1c6222fc45f0e39) (w 0x1902268c0150eda 0x15ac20a4641938e 0x15b4297852d04da 0x6ac2d289288ad7)) (q (w 0x149c44a866e8cff 0x1a460ef86908d47 0x1a2216cc2d9094d 0xcc07146c98b72) (w 0x1b760bd87f88067 0x113c377c13d08fd 0x21e04385d28df3 0x30f22e9c8b909b1))) (q (q (w 0x7f430547018136 0x15407047078582 0xfcc1fc8a1e81c3 0x1fe041807e8e5b) (w 0x1c7a397c1e51645 0x1b423bfc7250b8a 0x1c7a3c7c72515ae 0x21b43c04135826a)) (q (w 0x25dc0a08c388f47 0xf1428647b994de 0x3223dfc7250e56 0x2b1440f40c985a2) (w 0x1d6c60082b88f87 0x1f5e59b871e8f93 0x1b5636a8b7b0f09 0x1c9c390886b0d45))))) (q (q (q (q (w 0xa8e15186ce8d47 0x14a2367c1c51535 0xd841a145298a82 0x201605c83d88fb3) (w 0x28f44af480b87ca 0x218c02c480d9202 0x15c401d405780ae 0x305c088898e8077)) (q (w 0x1661488a21138a 0x1eb41a8860308a9 0x26041988b1888ab 0x80c136845516ca) (w 0x6e40c78b031082 0xcb41a943318522 0x15c42a1445586aa 0x293c412403b8076))) (q (q (w 0xde440f8c9308fe 0x203e5f385aa8c07 0xea40ac07306a5 0xe4c1ea403b838e) (w 0x206e345872a902f 0x1d5c3ae82a90ea5 0x110450d47538eb2 0x20760ac8af08ebb)) (q (w 0x11b2415cb190a06 0xf8c238446d87c6 0x20de0b4802a9063 0xeee23e83bb18ed) (w 0x1c62424c29b1391 0x30c044484d8bd2 0x214e0e380148113 0x168a0c5c18b09ed)))) (q (q (q (w 0x16ec3a144f78592 0x110622089e68b47 0x11ba3a1c5bd13e9 0xbd401f446f8b8a) (w 0x2fe2e080be807f 0x1fba355c3390d55 0x17141b145b78b6e 0x1fbe0a3867686c7)) (q (w 0x2542053c571014d 0xb141844855930e 0x2a60e380a88613 0x15a396c3fb0e59) (w 0x20ac280405780a2 0x1c4e2dc87128a03 0x1f222ddc5bb0e8d 0x17243b64747802a))) (q (q (w 0xd960a183648b93 0x14d22cac5bf0b29 0x170c05945358b86 0xac400a82b88167) (w 0x2fe2bd80be8573 0x1f22dfc5bf0e1d 0xc02b407d8b7a 0x16f62e2874a80af)) (q (w 0x14f22e1c1ab0a09 0x22dc38a456b8ad6 0xadc311846c8b8b 0x182a387c7190e3e) (w 0xd423a5ca8d0276 0x19323e4c7ad1472 0x27641bf83b1145e 0x71c2a1482b9926)))))) (q (q (q (q (q (w 0x1f363e685ac90af 0x1c943908a6d10cd 0xfa42df485d8e52 0x1c74294872890bf) (w 0x31bc31787a08a53 0xb9c64448618d4e 0x1e1c3d1849890c7 0x22a43e744998f02)) (q (w 0x21be60b815a90db 0x2582436c86d1511 0x317428d45078a0e 0x21d656a84f503f2) (w 0x1bae37582370e99 0x1aa3a6c22f0cd9 0x1c03c406b8536 0x1f5c1e64079800a))) (q (q (w 0x21e6360871890ef 0x476091811d0a3d 0x1e7a442c5c50e51 0x222639c875b0452) (w 0x22363908baf0e51 0x2232374cbd90dd1 0x21d44cc44ff89fe 0x1b4411783ea90eb)) (q (w 0x1c5439486e70e4a 0x1d0a1f5c71f0e42 0x21dc38f489d8452 0x3a41398a7490ef) (w 0x1bfc142874e9147 0x1f840db46ff90ca 0x105c55f841a8e9f 0x4cc54686b48fc3)))) (q (q (q (w 0xe601c808c90cb 0x2363ad835d0ea1 0x11a455c1bf0665 0xf52191c33f0646) (w 0x8dc39443d594da 0x9e42cd48af8dce 0x13f42d648b78dfa 0x56a45fc4530596)) (q (w 0x23460dd88c78382 0x1f1a469c0fd0ff5 0x118246ac719002a 0x75c230c715044e) (w 0x1c373826d0bae 0x49c07a8719002a 0x18c2003c005038a 0x23422ebc78b07d2))) (q (q (w 0x235e0e281270526 0x1ee246ec15711a1 0x1a3dcc44d070e 0x80408b400791ae) (w 0x3e40c6806304d2 0x75c0f2846080c7 0x71438c80150dce 0x113c462446191a2)) (q (w 0x231627083c50e56 0x143c16c856f1915 0x143443584a90e42 0x1a3c33a8871099a) (w 0x2386391848f0d0e 0x1ca4390888510bd 0x23843dc85730aea 0x9ac0be81af118a))))) (q (q (q (q (w 0x1c031800908c2 0x23443928015026a 0x1b9c09181c9038a 0xc2c10a400791ae) (w 0x310438a815d044e 0x5438c81d703ca 0x234407a826b0012 0x1f9c53a8193038a)) (q (w 0x235c3738255000e 0x1c0e28126800f 0x18e09088e2800f 0x18a10ac3870ab5) (w 0x221c23f430b8852 0xfcc10a446188f2 0x1c7410ac4610702 0x1c9400a87230616))) (q (q (w 0x71438c872b050a 0xfce2b786948617 0x123434388950a4e 0x12140eb81e90e4e) (w 0xc2c3f38b8704d6 0x12d40e2801504aa 0xc2e46881bb0392 0x9941398b2100c5)) (q (w 0x18e14a872b002a 0x1c722adc41d1839 0x224c1cd835708c2 0x18c13880e90ab6) (w 0x1fbc38d8725038a 0x1cac39181ff04e6 0x18e0e488d1052a 0x5445d88850f8d)))) (q (q (q (w 0x1f9c5c388b90e32 0xc2c139829500c6 0x147c0e481bb11a2 0x1c0e282550dfa) (w 0xe0c56e40638246 0x724468826b0012 0x9543f381931526 0x238c234871e8327)) (q (w 0x221415983fb0d16 0x2d7c06e80b5042e 0x19ec017883d0bb2 0x7f438a80090d0e) (w 0x48c0eb81e503ce 0xc2e0558719002a 0x21ac17f8a370e41 0x19d438d84cd099e))) (q (q (w 0xe0e3918687071a 0xa0c2ca83991841 0x1f5c2e288d50bf2 0x15b45a387290aea) (w 0x1c6c26782ff060e 0xe3433a88710d52 0x54343868f0786 0x7dc39181c50e32)) (q (w 0x64c39583c50e4a 0x1c7403188dd124a 0x1c7400483830016 0x5f407480fd01ea) (w 0xf14185826b04da 0x1cac0e280150e4a 0x24944e981930e46 0x724003806311ba)))))))) (q (q (q (q (q (q (q (w 0x2214336400b91a2 0x37429f83dd0186 0x1ca400a820f01ce 0x64e2728159163a) (w 0x221406e80b50cc9 0x7940fe82838e2a 0x3d4004819303ae 0x139405589d3002a)) (q (w 0x7941414193924a 0x64c4c1888b03ae 0x2ac492801509ca 0x3740128c408327) (w 0x1f9c5498aef0012 0x72401b819304aa 0x2ac49289d3038a 0x2374031800b11a2))) (q (q (w 0x1b9a005c123000e 0x16c43cb40378bae 0x1c5c140871880c7 0x64e3c8854e8157) (w 0x1c94026883d0cdd 0x1bf4412872b083a 0x1ae2026c71914de 0xec0fec719050a)) (q (w 0xc2e0e387188507 0x107439183f30e25 0x1cac39285730e4e 0x2f6406a4383904a) (w 0x152c2ee88ca81ab 0xa821cdc27f17b2 0x1dcc53442a183be 0xfce30b86b71026)))) (q (q (q (w 0x1c5c1f98273163d 0x228c30b43f3872e 0x1b0c32886b7080e 0xfcc0eb85290d36) (w 0x1ca41508717072e 0x221c38e841d0ade 0x1c9c38a8a6f0dfa 0x209439585770ae6)) (q (w 0x1ae439343838706 0x15cc2b78729083a 0xc2a1f9c8250e56 0x1cac1c183f3050a) (w 0xc2e53786fd104a 0x1bf438c812716d1 0x71c27f87248707 0x1074373822f0706))) (q (q (w 0x1ca4185872b14de 0x1c9c41286950a9e 0x8844a743838e2a 0x9cc14285830e32) (w 0x12ac1e186b90d52 0x91c5a943f38e4e 0x1c940fe81d183a2 0xa8438b838307e6)) (q (w 0x221c38e841d0e2a 0x1c8453786fd0e56 0x1a542a787290616 0x1ca41418727104a) (w 0x1bf4412872b083a 0x1c6a0fec72714de 0x1eac4758a01141e 0x1c84443871d07ba))))) (q (q (q (q (w 0x7f2141c7270616 0xf741ea42a18ae2 0xe5c4b284048707 0x238c2ce872309c2) (w 0xf0c35b86c90ca2 0x1e921f9c7250b72 0x107424683f304e6 0x1b2432886930e2e)) (q (w 0x1c741e186b70e4e 0x16e42da85df110e 0xc2c412872b0e4a 0xaa2230ca6f0dfa) (w 0x13340be87f117b6 0x118439183c510d6 0x1a4c38b83f304e6 0x1adc2ef8675112a))) (q (q (w 0xf0c2da86870ca2 0x107439285b90d92 0x209439588870e3a 0x12343938a6f0dfa) (w 0x7821f9c30b0e42 0xe5c1ed8405148e 0x1c5c0e8871d0f16 0x177c42786450d26)) (q (w 0x16d434386890d6e 0x221c38e841d0786 0x29bc37e88250e56 0x7461f982a10e4e) (w 0x6840ad828b0f49 0x2c3419782cb077a 0x123453788870316 0x74414181fd0616)))) (q (q (q (w 0xe5c1cd418b87e6 0x1c7420e818b0e2e 0x1bf4412872b110e 0xa8438a872714de) (w 0x10120c5c3f310a6 0x1adc427859d131a 0xe5c1e1868703c2 0x221c38e841d0ffe)) (q (w 0xa0c185848d0e4e 0x1c6414283f3002a 0x1cac53786fd0316 0x48c30941a1904a) (w 0x1cac0c587190342 0x62e53786fd104a 0x2ae453541a18ada 0x29dc38b827f0dd2))) (q (q (w 0x17dc19f872305fe 0xb2a0e8c6fd06ae 0x7440fec30912d2 0x1adc347863914da) (w 0x64c0d0871b0786 0xc2c390818b0a3a 0x221c38e88250e56 0x7f20e8c41d14de)) (q (w 0x68418581d106f2 0xb426a8b0c83a3 0x167438b82730b96 0x1cac443841d14d6) (w 0x14740c98a6f0dfa 0xce434f84e10316 0x209418581a111e6 0x14740c9812108ee)))))) (q (q (q (q (q (w 0xb60e8818b104a 0x15d438c8149006d 0x1074270859d050a 0x1c8453786fd0e56) (w 0x1adc38d81d10e52 0x20940c9802d0786 0xc2c0d0818b0a3a 0xc2c0e8847711e6)) (q (w 0x2ecc3a7402d8342 0x29a451887eb16fe 0x1ca2090c7170fce 0x4820c9c8670ada) (w 0xbfc20480e917b2 0x1c7420e895110aa 0x1b243288a6f110e 0x209439587250616))) (q (q (w 0x1b2090c18b005a 0x1b441ac8303010e 0xea44318343068a 0x179c33e82cb00d2) (w 0x102402581dc80db 0x1ba42cd8a6b0476 0x1b438b827f17b2 0x64c0ae815f02c2)) (q (w 0x1c6c53685750e2a 0x221c38e841d0242 0x194431d8a6f0dfa 0x1adc18587210d92) (w 0x19ac2da85df0786 0x1cac39285b90d1e 0x12e0c5802d104a 0x5841cc80ef111d)))) (q (q (q (w 0x21740f081a302be 0xa2438a856d0b12 0x134471803b050e 0x1c7420e804b0e46) (w 0x194453786fd110e 0x1adc18587210d92 0x16e4347866b0786 0xb4412872b0e4a)) (q (w 0xc34394404b8316 0x16e41e186850e42 0x12c1ab856d0e4a 0x1cac185818b005a) (w 0x543b6404b904a 0xa7c123404d8562 0x24bc01c882480db 0x111c2278157049a))) (q (q (w 0x22b43cc40398896 0xf6a043c7590e6e 0x3be1cb854b10a2 0xd02090c19f1039) (w 0x121c4ab415f8602 0x1c04135416185a2 0x1b4420418b84de 0x1a24328840a80db)) (q (w 0x1df416889568327 0x22cc55b419f8eea 0x68644a86111196 0x272a0e8cafd0581) (w 0x1dda0eec0051892 0x21e20cfc19f17a2 0x29b42aa41fd802a 0x2b9211dc7250e52))))) (q (q (q (q (w 0x69c14c81590ae2 0x1314240424d8aea 0x82440142839662 0x28fc428854a850f) (w 0x9245804289872e 0xfdc2b7895e8493 0x1144616429f87e2 0xc0e1f186a68543)) (q (w 0xc2e50887d10595 0x221a186c63b0689 0x26ac4cc432f88f2 0xa2c3ef433989e6) (w 0xd0e1458a868683 0x4d21acc03b0e31 0x5044b443998076 0x1dc3e9439b86f6))) (q (q (w 0x3f42f4876c87e7 0x5411086df1116 0x8dc3d844478076 0x1bc43c9878108a3) (w 0x1bcc228878288c3 0x2d2c23084f10f32 0xd5c1bc82ff026e 0x30c013889706aa)) (q (w 0x55c0f281d5043e 0x61c0be803b002a 0xfcc2bb80771886 0x87a228c1690ae2) (w 0x1f841aa8267004e 0x5a462180770aea 0x13c4271879488c3 0x9845e38723099e)))) (q (q (q (w 0x5f401d8015043e 0x1c82234c5770ae2 0xd5c2888b8909e2 0x1a1433c8469112e) (w 0x70c39283c30d1e 0xec00a845102b6 0x15dc621818702fa 0x5a42b8857507e6)) (q (w 0x111c23082ff0e4e 0xd642ba807702d2 0x20cc50c85aa888f 0x137c22187c904ca) (w 0x1f84246837d09ae 0xc542bb8b411706 0x22f2221c0710aea 0x8ce41985750466))) (q (q (w 0x1e7c3c281710db5 0xdf41b8896e88a3 0x1a9c55a878088c3 0x20da234c3c30d52) (w 0x11de5a580c3005e 0x294428f845108d2 0x1c4230853f119a 0x15d42bb837b06ae)) (q (w 0x20cc4ce803b002a 0xddc221837d06e2 0x11441a3823288a3 0xdc41bb837d0886) (w 0x38c1228c668467 0x2184061802f07c6 0xf342098bb5076e 0x1a24403847107ba))))))) (q (q (q (q (q (q (w 0x11da122c03b002a 0x1a2440384710ae2 0x9141a3803b002a 0xd5c1bd87dd00e2) (w 0x13340be87da848b 0xf443c387830f46 0xec406f43478aee 0x30c0178a51015a)) (q (w 0x91409183990a3e 0x1a3c33c83470fba 0xdf41bd803b002a 0x147c1e642458aea) (w 0xd1c122841d087e 0xdec34786790466 0x541ab837d06ee 0x8ce2ba84430076))) (q (q (w 0x1e143c187a31555 0xd1e0058446848b 0x1422381e511a1 0x9c1108029043e) (w 0x111c038823306a6 0xd1c3b64233800a 0xd64119803b002a 0x2d5c4784233800a)) (q (w 0x8cc00185770ae2 0x14a4395434780ee 0xd1e1f9834686e3 0x22321bbc03b0665) (w 0x61c32543d18d2a 0x10fe01d81691886 0x2f1c01d81cf0d45 0x55c10f81d704c2)))) (q (q (q (w 0x61c43f81d5004e 0x5a462183f30ae2 0x15d4001803b00ee 0x73e21f85770466) (w 0x1c8438e82a90e45 0x1e4c41887808553 0xde43018a2a887f 0x110e0918377129a)) (q (w 0x1db41108ba3043d 0xd64223c03b002a 0x5a40e18c43030e 0x8cc001887f004e) (w 0x73c1f9844300ee 0xe6422341cf868e 0x9c0e081bb06b2 0x3104119800310fe))) (q (q (w 0xd1e0e7807102d2 0x14c2c482c91785 0xc5ab834706f6 0x5a462085771886) (w 0x14e11981cf00e2 0x316c5d1823d043d 0x7040dd80530186 0x15c40e781691886)) (q (w 0x5437f86c080a7 0x73e1f286e68377 0x311a119c64507ad 0xee403f4347847a) (w 0x2143ee80ad01be 0x7d2032c065034a 0xb5c1ff407f8aea 0xc4072802b015a))))) (q (q (q (q (w 0xd1c032815b02ce 0xddc038802f0a3e 0x30c2b8803b0246 0x19645085648063) (w 0x19ca038c07f043d 0xc41cc407f8006 0xc03a809c8063 0x147c3f7884c810b)) (q (w 0x37e01d809d824e 0xa32072c15711dd 0x59e11882350afe 0x2e1a0facc8f09b1) (w 0x11f2146c18f15be 0x1c9216bc47f181e 0x2b5a1bbc72b0d1a 0x153428643998c6e))) (q (q (w 0x9f426686ad0a42 0x177c370867910e2 0x9ec1b683af0b6a 0x9f6271807d064e) (w 0xc9c13e82e912fd 0x1814345850d044a 0x16d431286e110e2 0x1f413d836d075e)) (q (w 0xf8c2d1427d89c6 0x11f448d88f485d3 0xebe07e896a864f 0xee65a888871901) (w 0x306c21b84b3110d 0xffe2228bb487e7 0x2c344fe8059160d 0x17ca02cc03b031e)))) (q (q (q (w 0x7c33e43298652 0x8bc10c4443804a 0x10403081848433 0x43412e84090332) (w 0x1062f58611109e 0x2012030c35d0c5d 0x52416b410d87d2 0x66647b8480830b)) (q (w 0x10260c3824d1039 0x1b8a223c41d0165 0x16c43f412f825e 0x5ac05f405b86aa) (w 0xb54553416b82d2 0x11460b68c4085ab 0x162230c14914e5 0xd4c05b40598522))) (q (q (w 0x27340d882f1166a 0x2de16388b10ff2 0x13cc05b857111e5 0xfa405940b7891a) (w 0xb1436640b3846e 0xe661cc87d887d3 0x5f420b87bb04dd 0x138c49584cd05fe)) (q (w 0x11de13f86b888d3 0x2bea259c54106d9 0x113c23e42e785ce 0x13fe091812709cb) (w 0x107e20f84211085 0x10863428657097d 0x12fe28182c50fd1 0x56c1a185571609)))))) (q (q (q (q (q (w 0xa440e381bf0372 0x14459388fc8a43 0xa440c7826b14ea 0x1c9434e871e8a53) (w 0x53c07183dd0da2 0x19f400b81dd0872 0x14a4004844302da 0x2a4c1008059091a)) (q (w 0x29d40c7811104d6 0x2f4c46f8b0309c2 0x71429082910076 0x56c58382bf0246) (w 0x1c7a02cc1c7037e 0x1c7a088c7290db6 0x77620e8123079a 0x77408887cd02e1))) (q (q (w 0x48c0e286d510b2 0x71c148855d160e 0x7760df815b00b2 0x12fc5cd85430325) (w 0x2c1c29081dd0292 0x15742b08b5d038e 0x164101826d01d2 0xcc414881bf02b6)) (q (w 0x56c02c89350362 0x148409081c7037e 0x170423840598076 0x64e21c882c8243) (w 0x77604d852f1551 0x80e22486290899 0x10e4301882b00f5 0xa4621c841480f7)))) (q (q (q (w 0x19215fc37906a1 0x19626182c705e2 0xbc638e8bd90345 0x52c2ff8c3b064d) (w 0x12fe128858e8663 0x520d0c41d0341 0x71c3bf44c390ae 0x2bf42614521802a)) (q (w 0x2e2c00a4529802a 0x42c045805c8a5f 0x3bc2f680cf05a6 0x1c8411586530512) (w 0x101c3738b730dfa 0x540ef815501aa 0x1c7438b83970246 0x130c2b687270582))) (q (q (w 0x1643c58715002a 0x11945ac81430ade 0x5401d84c30582 0x157429085ab083a) (w 0x14a4261852f03ee 0x157448b877e80bb 0x17400a84c3038e 0x6e400a81bf02b6)) (q (w 0x1e7400a82a3002a 0x164c358401590a6 0x1a3c33c84cb0d76 0x56a02ec0150602) (w 0x63c53887cf15ee 0x33e51887268117 0x1d843ac84b30eb5 0x3be44284d081ab))))) (q (q (q (q (w 0x852085c44b0325 0x64e093884d0246 0xd6c28841f78a3e 0x1a1435b89df095e) (w 0x156c14283c30c36 0x1c6c39484b50e56 0x302437e87190e4a 0x147c093884d0246)) (q (w 0x307210ac0150ada 0xfe4426822b8096 0x856093851f042a 0x852169cb510455) (w 0x4ca10ac84d0392 0x22ac41f4007800e 0x181438b413390ca 0x186c180c7190e56))) (q (q (w 0x1a221adc0150786 0x5417044af802a 0x1b4409886e685c3 0x130e2e3875a8263) (w 0x1c9a290c5750e4d 0x156439341e983d2 0x14be2ab87268a53 0x1c9a29ec53d0e4d)) (q (w 0x147424745438fd6 0x14c62988726891f 0x1c9a29dc53b0e4d 0x5415a45378a6e) (w 0x7ce28e81f2856b 0x1612238c01508e1 0x542c3454b802a 0x153e00a85808a9b)))) (q (q (q (w 0xe921cec39d0e4d 0x14741d343a58a3a 0xe861d08726874f 0x1c9a29cc5390e4d) (w 0x5428745338a66 0x142e00a850a8a1f 0x14322aac0150b39 0x542cc450d802a)) (q (w 0x156628e85788aaf 0x1c9a296c52d0e4d 0x5415b41ef83de 0x144600a8510856f) (w 0x12322adc51d1199 0x542f0448d8a3a 0x7ae00a81ea8ac3 0x199a2b6c0150cc9))) (q (q (w 0x5449b4573802a 0x13de27b87268aeb 0xf0a2bcc51d134d 0x5433643c3802a) (w 0x160600a85b48aff 0x1a1a2c1c0150cf5 0x543474585802a 0x165628e89ea8b0f)) (q (w 0x1c9a2ccc51d13a9 0x14744eb459b944e 0x168e00a8a008b3b 0x292a2dac51d135d) (w 0x5435345b98a3a 0x171e28e8a408b83 0x1ac22e5c0150d5d 0x7c439345d7802a))))))))) (q (q (q (q (q (q (q (q (w 0x177600a86bc83e3 0x8321e6c0150799 0x147451d420d8a3a 0x179e28e8c108bc3) (w 0x1b02264c0150991 0x147450945eb802a 0x17ce00a86e28bdb 0x732278c01509e1)) (q (w 0x5461f41cd802a 0x116600a84588bf3 0x27f222dc01508b5 0x5437b45ff8a3a) (w 0x18de00a87048c2f 0x1b5a2b3c51d0acd 0x543a2464b8a3a 0x199600a8a6a8ca7))) (q (q (w 0x1aaa01ac0150069 0x147422046678a3a 0x8600a80208883 0x1c9a1b2c51d06c9) (w 0x540f040438086 0x600a800083c3 0x1fc2179c51d05e5 0x2424393466d802a)) (q (w 0xece28e83b28ce7 0x1c9a129c51d04a5 0x147455441cb8396 0x1a1e00a86908cf7) (w 0x1852344c0150d65 0x543184615802a 0x100600a84008c63 0x102a1c6c0150719)))) (q (q (q (w 0x542fb440b8a3a 0x11b600a846c8bef 0xe22280c51d0a01 0x14743a94389802a) (w 0x158e28e85628d1b 0x1e3a347c0150e1d 0x543df4691802a 0x1a6e28e875c8d27)) (q (w 0xeea34ec51d1395 0x147424c43bb8a3a 0x14743964499802a 0x1a8e28e86a28d3f) (w 0x1c9a1bac01506e9 0x147440e456b8ad6 0x1aae28e87e08d4f 0x5ca035c06b0e4d))) (q (q (w 0x5401b4173802a 0x1abe00a888c806f 0x21da358c0150e99 0x5437446b3802a) (w 0x21e00a80868d77 0x1c9a150c2a10e4d 0xd0c39343418682 0x10fe00a843e8687)) (q (w 0xf4213ec01504f9 0x147463a43d1802a 0x127628e849c8d7b 0x1b92051c0a30e4d) (w 0x147420446c1802a 0x4be00a812e8813 0xe6205bc51d016d 0x541814399802a))))) (q (q (q (q (w 0xb9e00a82e68607 0x195200ac0150841 0x85439344218a3a 0xcbe1978c1c842b) (w 0x1ada28ec5b30e91 0x13c25745b38786 0x213c2c2404f8852 0x9fc264825c8cab)) (q (w 0xf3212ec0f10852 0x93a264c75106be 0x2d82361c61b0c0e 0x13f62d685ab09fa) (w 0x16ae2c3848717e9 0x1332364c7670ed2 0x161c33c838d17a2 0x2be057811e8d9b))) (q (q (w 0x1c9438f87cb0a1d 0x1b6e078866c8daf 0x1662371c43108ed 0x1e2c31846e59222) (w 0x1ba613985ea8c63 0x1e2a379c3c30cad 0xfec3c546f78292 0x1c1632485828e03)) (q (w 0xf0c30d470f947e 0x9ec0b942b5856a 0x1c9e561847c8e27 0x187630e883d0aad) (w 0x50c1e58a5d0e4d 0x1be419b85ac8797 0x73438c46f98536 0x194a396c273039b)))) (q (q (q (w 0x71c28f47458952 0x1d3655e87168e93 0x1a8433882130aa1 0x88c11285ef0baa) (w 0x19c643283328427 0x1d4e414802f01cd 0xeac2cb8a8d16a5 0xf8c2df47498e92)) (q (w 0x4ce0e281328ebb 0x1db62278135089e 0x3441444773824e 0x1c5c07880b914aa) (w 0x1b9c38e86fd00b2 0x1c543b6841d0872 0x1c7a068c7730076 0x3463b680d10252))) (q (q (w 0x452078c1b91099 0x48c01c82f70ffa 0x11cc078884d01a2 0x213441284610d6a) (w 0xe606886b50896 0xe406884790095 0x3c40e2851e81e3 0x1a5c2c140398072)) (q (w 0x456212857481e3 0x22094c83b0241 0x8a415b428988a2 0x11861cb83748897) (w 0x1d8206ac0d50ebd 0x17a2bac6ff11d2 0x16cc471405f8852 0x1d8617f833e8b67)))))) (q (q (q (q (q (w 0x16aa3b6c62308d9 0xd5c285477589c6 0x1e1621d8a508eff 0x2dfa03fc07f017d) (w 0x15c411f47878132 0x206c392478f8112 0x24041bc83a709ee 0x29e41a9831706ae)) (q (w 0x19241ed82cd0e46 0x2d41c98b8f0b06 0x1ca2044c0890132 0x30c38f80bf0ae2) (w 0x1e5c3c380888f2f 0x1c1638283d68113 0x2d404480c50f1e 0xf8c38240898726))) (q (q (w 0x15dc04440c58e52 0x1e1e25485108113 0x51e1bd81470905 0x225c48085590739) (w 0x120e04480990196 0xd3c206830f186d 0xdcc1bc8a628f1f 0x94241887b1622)) (q (w 0x32c00f8027114e 0x2832241c0890132 0xed406c858f0ade 0x2084480837908fa) (w 0x120c1fd878f06e6 0x32c00f8027018e 0x226a06cc0890132 0x120e2c782ab0dbe)))) (q (q (q (w 0x9400180c70a32 0x31c4f980cb003e 0xb1c1c888a70ab6 0x115406c8897074a) (w 0x2640658027003e 0x283424146df8112 0xb1c36f837d0006 0x229c01283a50ab6)) (q (w 0x115406389f3112e 0x2640658027003e 0x1e9a241c7910112 0xccc077420b8416) (w 0x1d54181875e8dbf 0x120c04486de8f1f 0x1bfc39f46df81b2 0x4a41eb45758aea))) (q (q (w 0x4a63cc878307c6 0x82c0e3868b02e1 0x1bfc02c8bfa8dff 0x4a438280250006) (w 0x3644538393016a 0x7c013889706ae 0x120c04480990196 0x1a2c10546ff8dbe)) (q (w 0x12bc32283d702e2 0x35c450865b0e46 0x48c35a8119015a 0xe4c05a86df0dfe) (w 0x115406c8003018e 0x1034208889706ae 0x7c01388a706aa 0x120c04480990196))))) (q (q (q (q (w 0x35e0dc8752815b 0x46c14d83e30489 0x8e406b851f0e52 0x48c0738221049e) (w 0x1a7431340d79072 0x121c0be852b03be 0x35c094843f09e2 0x1a5c33a83d71072)) (q (w 0x161432b86450c1a 0xf0c25785810b06 0x1f741d883b7073a 0x2d424180ad06fa) (w 0x229c00c80c70726 0xbfc44b835701b2 0x9c1aa840d0822 0x22404c80cb003e))) (q (q (w 0x2b61be862a8033 0x15bc05685190721 0x46435a40ad85ea 0x640568b1081af) (w 0x229c012889708aa 0x264065801f004e 0x1c7a00cc0d90112 0x1b44392837706d6)) (q (w 0x12b41f740ad8e46 0xf5c202832b0956 0x1914328850f0a22 0x1c741e184af0d0a) (w 0x11941c987210e4a 0xbfc5aa889706ae 0x32c013801f06aa 0x2641d383a30752)))) (q (q (q (w 0x22406380cd0032 0xe4444b40cd816a 0xb1c04480cb019a 0x26400c83a30592) (w 0x6543c888f2819b 0x9c5aa801f069e 0x35e09180d681b3 0x9c001832106a9)) (q (w 0xd5c40440e7803e 0x310c0e380d90e32 0x110c083871701ae 0x22d438f871d0e56) (w 0xc06688db01ce 0x29ec04480cb004a 0xb2416383a715e6 0x641d183b5076e))) (q (q (w 0x1e4406240258132 0xe9c1c980b50e3e 0x9453d8af3028e 0x22404c80c70032) (w 0x9605c82188033 0x194c24a8b550e41 0x8bc012810d177e 0x183410886e70f16)) (q (w 0x9625786450b02 0x2260c283f90095 0x1852062c2b90e31 0x1ca2063c6e70f16) (w 0x33618180cb8f22 0x1c7a06bc71f0f96 0x18d401280d9927a 0x8fa073c03b0e2a))))))) (q (q (q (q (q (q (w 0x15ec07383e301b2 0x1f2c51280c681b3 0x1ca41e5871f01ae 0x1c7436882a501b2) (w 0x1c9401d83c30cae 0xf74044802481af 0x50c1e587270e52 0x35c3958be10e3e)) (q (w 0xf0c32b871d0da2 0x226392803b0e2a 0x962bd823f0049 0x74206bca8d1715) (w 0x3660a781b9025a 0x1acc39180fd14e9 0x1c943e5872b0d16 0x1c7c06c81c700b2))) (q (q (w 0x1e0e2812d000e 0x16406cc62f0e55 0x71c0e281230f96 0xf4c37e812d0582) (w 0x1c7c38b800704a2 0x75c0788526800f 0xd0c13584850d2a 0x1a2c39187e7051a)) (q (w 0x1c5c14587250e56 0x19c41e1801481cf 0x1f2c0ad86d101ce 0x6fc0e281b90e4a) (w 0x1c38f8717038e 0x39e0058136802b 0x102a078c00b0bd1 0x8a415d41078caa)))) (q (q (q (w 0x46e4da88f2821b 0x4a621c85390829 0x2ee209bc43d1339 0xe942d38b79032a) (w 0x10e414884170ab6 0xfd41c74147800a 0x12d441186f908fe 0x11ea0a7c44f121a)) (q (w 0xa4c4b941718b3e 0x131c47d840083a3 0x8e632e826a8433 0x40e20b8a810205) (w 0x1c52122cc1703e5 0x34401d86951122 0xf0c0f587190d52 0x1ca43738c65128e))) (q (q (w 0x4c438c4251883a 0x22aa1a7c1c1054b 0x29b41ec436b8382 0xe46254869086fb) (w 0x26921d1c3e315b1 0xf8c09043398672 0xe9e18187288243 0xb9a1d4c3e508e1)) (q (w 0xb96233841f05ca 0x3da173c33910e9 0x2c2207bc445054e 0x1a221d8c15b1746) (w 0xfe453743b58d86 0xb5e09e872705ae 0x1bda1dbc2cd077d 0x80c60d43bf8076))))) (q (q (q (q (w 0xf662b8880e8407 0x29e425288c905d9 0xc5c00180750f82 0x22143478728862f) (w 0x1c7c06c86fc87df 0xc5c5fc800881b3 0x3434c85f4881b 0x8ca006c0bb079e)) (q (w 0x1ac42b684af0a46 0x85a05cc22f0172 0x85e114854b0a46 0xd6a114c23f0b7d) (w 0xd6e11082338076 0xdc21e7c57503f9 0xdc60eb85830d2e 0x186c39587430e2d))) (q (q (w 0x75c35644118786 0x104411086eb043e 0xc0d88aec8823 0x24345fb441f80ee) (w 0x159c0ad810f0486 0x62421c8b67050e 0x1dc037835b028e 0x107c0b4848d0ae2)) (q (w 0x1c5a087c5210aee 0x2de41d2414784be 0x105407481468487 0x10ec42681ba828f) (w 0x245c5c3817d028e 0x1c40eb86bd02b2 0xec0878ad1043e 0x16042ef841f091a)))) (q (q (q (w 0x7c0b482430aee 0x1403780770a42 0x1caa087c03b0e32 0x1ca445780b30b6e) (w 0x10ec1fa82a50dce 0xd12059c3c30d52 0x1aac17f871b14da 0x12bc31d80b316ce)) (q (w 0x43c20f8719000a 0x1dc29085770ae2 0x2ce01d806900de 0x70c397823902b5) (w 0x56a087c169037a 0x43c0728177043a 0x63c037803b003e 0x98c20a41478166))) (q (q (w 0xa3412184390ace 0x15dc10f8571091a 0x148408780e5028e 0x1dc20f80b3031e) (w 0x1401d801f00de 0x2c4c038401f82d2 0x82448b823280e3 0x2bd40388221040a)) (q (w 0x2ce0b480050006 0x1bac11b86ad0df5 0x245c11987290e32 0x75c35e81ff065e) (w 0x2cc10f85710a42 0x1c407281b702fa 0x1433e800315ea 0x2ce0b4801f0076)))))) (q (q (q (q (q (w 0xac040802f120d 0x20628382c505ba 0xd641cd81270375 0x394040880d0fde) (w 0x140018af500e2 0x22ec2b885770076 0x2cc0b4801f0cfa 0x1c6c11f85a28103)) (q (w 0xf0c34282ad0e42 0x209427081950f5a 0x20425a886f0b52 0x15c429086bd03fe) (w 0x3940ab81b7043e 0x140018af500e2 0x19f405985770076 0x1342040c169003e))) (q (q (w 0x8cc110828701a2 0x204110823d0a42 0xc57a80710076 0x140b4801f0cfa) (w 0xde428b81f88103 0xbec177802a8167 0x1caa068c48117d2 0x5f401d87190822)) (q (w 0x2cc0688123036e 0x14842b88577091a 0x5a400f80810cfa 0x233c26a88f2821f) (w 0x21341e74147857e 0x72401d810f07ea 0x7c0b480810cfa 0x6dc05981470672)))) (q (q (q (w 0x12340018af500e2 0x20429085710aee 0x5a400f867d000a 0x43e21c89a48167) (w 0x1b9426a89d111e5 0x1f8c3af414788f6 0xe4c0eb85eb06ea 0x21342ba8643043e)) (q (w 0xac01e83f5047a 0xec0a3838505ba 0x15dc0e48157036e 0x2cc0878bff0ae2) (w 0x140018af500e2 0x14840b4801f0cfa 0x804019403d8102 0x5a411e892f043e))) (q (q (w 0xcc0a680d08067 0xf42a988870876 0x14842b880b30b3a 0xec03880810392) (w 0xc33e8af5000a 0x1caa019c169003e 0x15c4375403d8502 0x30c1ac804d007a)) (q (w 0x5a400f867d0066 0xec457830080e3 0x1ee41ac83c30c36 0x1c409182a5024e) (w 0x19f401980c30076 0xf62038c169003e 0x704486815b054e 0xa943b9812709fe))))) (q (q (q (q (w 0x132040c03b0246 0x3461ac80b3915e 0x342087c27303f9 0x15c40018af50102) (w 0x19f401980c300e2 0x60200fc169003e 0x12412d4033860a 0x2ff4206404984b2)) (q (w 0x93c159825880e3 0x160c2c085d90bbe 0x1074336408183be 0xb4418684ae81a3) (w 0x232c3fa844a828f 0xa9c22984fc82b3 0x65611786528303 0x6ee2df81d30e49))) (q (q (w 0x14320e9c1550c2d 0x164c28541f98a92 0x153c0fc836708d6 0x194c34286a9045a) (w 0x7aa0fcc3e30786 0x442e541ff87c6 0x2ac395400f801e 0x2ae13d82b48023)) (q (w 0x28fc3be42058e32 0x87622381ea8413 0x20ba116c35712f9 0x85c1eb423384f6) (w 0x85e3da85d90c92 0x1c7211cc0d30ad9 0x8f6390871b0b46 0x93e39086310e35)))) (q (q (q (w 0x96e38787410ec5 0x822125c24b1899 0x19243ea8649042e 0x74607a81d08413) (w 0x85e38c86cb0e51 0x97e38c88850b91 0x143a143c03d0e31 0xa9e17f84d709c2)) (q (w 0xab639488850eb9 0x1cac391839700b9 0x18da02ec8690e3a 0x12ac0fc42b387c6) (w 0xad63e583cc83f3 0xb7621282c5838e 0xe9a177c52501b1 0x1bcc22d42fb8daa))) (q (q (w 0xc362c68922860b 0x12a44fc87b70a9d 0x27e219cc5410a36 0x13842ab86bf0c4a) (w 0xce62a0827b0672 0x28ca1a2c2ff1689 0x5fc12c4359889e 0xeec4a58c9282ff)) (q (w 0x2c21adc43900f6 0x11f43fd86e501f6 0x324a07dc43b08fe 0xc3c49740a38146) (w 0xd9e18b8103029a 0xa920d4c0730351 0xe1609182d71466 0x2aba1cdc6cd0d91)))))))) (q (q (q (q (q (q (q (w 0x3a45b643a58d0a 0x13341928400874f 0x1a04352855104ae 0x1a5c13a82770baa) (w 0x24bc07142758b06 0x14440ce8328864b 0x12ac11882351652 0x8dc37a86f1033b)) (q (w 0x1a7c09e84e48463 0x147211bc709046b 0x8c411b8235033a 0x13843bf4231898e) (w 0x14fc1ee85a708f6 0x1ed44388c1f0a9a 0x12ac15b861f0c42 0x8de30e82b6846b))) (q (q (w 0xce2050c3790141 0xd5c3c742b792a6 0xe044868be88653 0xce622784b50282) (w 0x484467835711e5 0xd5c03843bb817e 0x1c62368121083a 0xde45608683057d)) (q (w 0xe4c29f81ca879f 0xe961e183a48397 0x113c23f83570a21 0x64a1ecc4ab0246) (w 0x130a206c1230ff6 0xa043cd441191f6 0x25bc50385a6883f 0x149c295853f0726)))) (q (q (q (w 0x11f419a8886887b 0xfe4443414b8296 0xee60a483b8866b 0x10fe2ce830b11b1) (w 0x111e46c88871591 0x662229c4450071 0xdee039897506f6 0x52c19383f7110d)) (q (w 0x11fc486838e88ab 0xd5453e816e88cf 0x23645ea830a88d7 0x241c4d9820688db) (w 0xb5c3938a91053a 0x27c41ea42078246 0x11fc23383dd065a 0xbe4499429d88fa))) (q (q (w 0xfcc03d847f17d2 0xbe61bc83b911b2 0xc340cc834b141d 0x6661bc87ff08fe) (w 0xb121a5c1c70f95 0xc5420b82c5883a 0x1c42b787288907 0x1a1c0be84df091a)) (q (w 0xc5438b84af100e 0x32e03880ca892b 0x1ca2252c4af100e 0x125406544a980e2) (w 0x12bc403848301d2 0xe4c16284148197 0xb162c186970a56 0x56c2b98a8b0dcd))))) (q (q (q (q (w 0x1c842b781bf0e52 0x77c0dc82c510d2 0x1c92162c0e90e2e 0x106c17f892b038e) (w 0x14ac1c985850cea 0x160c34b8721090e 0xf4c37344838e56 0x1a5437188910dfa)) (q (w 0x15bc256c72b0e52 0x1c7c1e186a90906 0xb1438b81df0e46 0xc0a162c0e90e3e) (w 0xd2e3c887290696 0x71438f80cb058a 0x12b45458c648197 0x1f2c57e815b0b82))) (q (q (w 0xb040e381b9037e 0xf0c354861704e6 0x1c5c38f80cb0696 0xb7437e40cb838a) (w 0x71c04442c58e3a 0x714065871f058a 0x1c945f0872a8113 0x1c52065c71d0da2)) (q (w 0x18b2044c03b0112 0xb84287819b05d6 0x2bf4160827304b2 0x164441383a50e52) (w 0xeb420e85810bbe 0x73a0cdc5bd079a 0x1a140cd80d907a6 0x77c1e185250b7a)))) (q (q (q (w 0x1c7c38d87210e4a 0xc8a06cc4c70e2e 0xf7c1ae845d05a2 0x22406c419b87c2) (w 0x149418140d9838e 0x15bc04482c58e52 0x71c38f80d905a3 0x14943eb83cc81b3)) (q (w 0x77c2a0846085bb 0xf84007839485c3 0xcc4df852b06d2 0x77c2de845d10d2) (w 0x1c5c38d87210e4a 0x1a5c25788070c76 0x3e2c286750b06 0x1c7c06c80890e46))) (q (q (w 0xce0e3871f05a2 0xcc04485250199 0xec38a81c70e3e 0x105c07484948067) (w 0x1cc3684089862a 0x1074419846f1706 0x1c7c25788070112 0x1b1c0e781ea819b)) (q (w 0x12bc0448807083a 0xcc066872b0e4a 0x31a044c7250e3e 0xec09d813f0f96) (w 0x1bf421286da819b 0x1c7c0198717019a 0x482044c0890e3a 0x12bc40381450f96)))))) (q (q (q (q (q (w 0x3662b986e6819b 0x1c5c0ef8729019a 0x149c4348720819b 0xc3c4b7853f0ade) (w 0x1b44237841d0206 0x201c39281450276 0xc5c2c18697095e 0xd5c40a87ca83d7)) (q (w 0x1b9c40583a9059a 0x191438b81df03d6 0x1c7c06684af100e 0xd12066c0330112) (w 0x1bf42f984b906ae 0x12bc3288717027e 0x4ec06341eb8e3a 0x7ac3e585f30dfa))) (q (q (w 0x1c7c01d80cd0e3a 0x10c433240c78066 0x1bf409f86d6819b 0x31c39583c5019a) (w 0x1c7c1e186850d6e 0x22604480330e2e 0x14aa063c4e30199 0x11c33183c70912)) (q (w 0x10bc0cd83e10586 0x18ec09d86fd0be6 0x160c34b84af100e 0x16f429283cd075a) (w 0x73c263871b0e4a 0x1c942de871703be 0x22438f80330e36 0x3c2b782c4808f)))) (q (q (q (w 0x22438f80470e46 0x1bf42f9871c801f 0x51409d87cb094a 0xfac11781ba808f) (w 0x1ca463286e70e42 0xcc023803b16aa 0xb140078791001e 0x442023c00f0f22)) (q (w 0x1c7a044cc650a4a 0x16441594047808e 0x1c843948725001e 0x2b40638b9c819b) (w 0x12ac35b80cd0e56 0x1c9439487210786 0x11c39180330e2e 0xcc0078b548067))) (q (q (w 0x71c38f800f0f22 0xe4c5e48400801f 0xce2c186970a56 0x207c37383dd0329) (w 0x77c2b94047927a 0x1c6c0368036815b 0xec39084ab008e 0x1b9c1178228808f)) (q (w 0x1c8439480470292 0xd6c05140478e4a 0xcc43e1829c80db 0xc5c08140a38872) (w 0x1d8408140c7862a 0x2dd445c842d14da 0x28c0a180c70e36 0x12bc322863b0872))))) (q (q (q (q (w 0xa8c16040a38e4a 0x19b2063c1b915fa 0x5543c880cd8342 0x1c7406381430207) (w 0x28e38b85850146 0x1e4443481df0879 0x40a063c7170872 0x1c7438b85850796)) (q (w 0x160c34b8721018e 0xd842fb41038146 0x31c38e81030e36 0x1c8439183310da2) (w 0x28c2c186970e4a 0x1b9c117885e8147 0x31e390846d0292 0xec01b832f0d21))) (q (q (w 0x1c9439087290956 0x21c439480c70e36 0x31e392872b0dc2 0x6140258149162d) (w 0x40e38e802505ae 0x5f437e827f0d75 0x12140dc8add01ae 0x40c38d80370476)) (q (w 0x1b8433580c70e3a 0x1c94390872b0e52 0x2a92063c03b0e2e 0x1c5c39088690d2a) (w 0x1ca41e28b2881af 0x40e39287210e56 0x612088c3c30d0a 0xfe401b413b866a)))) (q (q (q (w 0x2dd423f84810096 0x1c6c255837706ae 0x1c9439087290e46 0x13a45c3413f8076) (w 0x2bf445c81df0582 0x177c38b81b90f22 0x13745c341458b02 0x6e43c888b903be)) (q (w 0x5140a186fd04fe 0x1c5c39585810bbe 0x10744868446828b 0x1bf412e86650e3a) (w 0x1b6436841858796 0xbc20cac71b0e4a 0x1ee41938455083a 0xf143918185032a))) (q (q (w 0xbfc20c41858e56 0x185c495852b01d2 0x160c34b886903be 0x1e4439185850cea) (w 0x9fc332871d083a 0x6140a186fd04ba 0x1c843958723078a 0x12bc32887170e4a)) (q (w 0xf0c35b85810bbe 0xfdc2234145828a 0xbe40cc418591b2 0x24ec11f87448333) (w 0x8bc12e871d108a 0x5240a186e70dfa 0x1ca438b83790332 0x1c8c39584af0ca2))))))) (q (q (q (q (w 0xf0c35b85810bbe 0xec1dc80368287 0x1bf41fa80368333 0x1c6c0cc871d04ba) (w 0x19442ef86b70286 0x1c8c25785810786 0x1c5c390872b0e52 0x2c5c02541438076)) (q (w 0x6661018c1b07e6 0x18c23d84bb1265 0x362031c3790b62 0x1c5c0ef87290bce) (w 0x1a7c27281548343 0x1c742c28025019a 0x2d5439487170342 0x10ec23b86fc819b))) (q (q (w 0x1b9c1978467083a 0xdd41c988ed0ae6 0x1c5c5aa81df087e 0x684170871c8343) (w 0x1c5c066872b0d2a 0x2d52066cb550e52 0x5243738717015a 0x33639480cd015b)) (q (w 0x1b9c117865f16a9 0x236439583dd0276 0xd6c5aa406d80da 0x1ac40eb81ca8277) (w 0xf742b980b907ae 0xcbc0a5878b0dce 0x4ec39586d90da2 0x1ca4392806d0e36)))) (q (q (w 0xec25786450e46 0x2e649e802480db 0x97437e82d70049 0xd9205cc0b90e56) (w 0x15cc0aa86e7151a 0x194439481df0816 0x1c7405c8b55095e 0x177c1e186b700da)) (w 0x1c8c25786510b02 0x5cc7170e52 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2170458015767001613509831021527057),(3,136904231624762),(5,12550545441),(6,826973266125254940452681342999),(7,1008912431885770784),(8,138551351525408),(10,15033966650),(12,14161666199),(15,129207717257351),(16,29319845736440270149992480),(18,83571004629047),(22,132506252452040),(24,1008920128266493985),(25,66194370739048437453832234),(26,9150666050926625734753),(27,819738703186157647),(28,1139532212229529633),(29,1581239),(30,138542827659296),(31,1053970420540760265),(32,567608602161276519391595796357003050434577),(33,846779545558401138),(35,76473708756676224744955959),(36,1414163272303001611),(37,15101305032),(38,4362534944),(39,4612167953620597448730),(41,113812004331655),(43,113811735666827),(44,16980123835),(45,8634058125027579355278),(46,9298212975316904501327),(47,12765709912188456771610),(48,4612194978516896579613),(49,623997044324487281515031126223),(50,614091105900306089425457766568),(53,1139513520599122034),(54,5030631863655155104319056066641975),(56,106394143082204136831983648),(60,113259563843727),(61,1139543211977171104),(62,563009333223759931),(63,70730646882077102843043937),(64,34759015656392788417978390),(66,1035941726299537547),(67,96723216208178772049739808),(68,74962256262181965846552608),(69,129205166882958),(70,8855365002463449587776),(78,113812339654689),(80,8892389113700351172815),(81,626472924366146536767973965879),(83,1121499673859096746),(84,139104932995150),(85,68723839295544),(86,69823767986874997606916151),(87,66498779238556251163148428),(88,1053957225595887754),(89,136349642924064),(91,5132046387855686588608804010860659),(92,42041865998561619635687203043311616055),(95,1035928528602734689),(96,1121530463204868153),(98,175934745837600),(99,5111781310923926677995073568194615),(100,12618090917005437296662),(101,106394770366084283988975648),(102,614090803705735663965871489079),(103,842266599142613106),(104,121503753134106),(105,1116998272919207993),(106,623996742056138868812214173756),(107,916151800548456154392421097527),(108,83571004334130),(111,113811735674913),(112,119860794843279),(114,131954281717904),(115,123157852200993),(119,136352328237088),(120,102814806712353),(121,563013181850214474),(123,9335038889131766866060),(125,70730462468690554849042547),(129,13577938681711877243110),(131,1053962173397491738),(133,76473192207307015183794383),(134,1441218405574565920),(135,12886450208),(136,1135043461647253734),(138,29319808829438021958082586),(140,544755278406032920444406988938),(141,9150670557827942711495),(142,67707963330606158870315041),(144,1585333595798110240),(146,85772108693537),(147,105563586494497),(148,9335065931621728469106),(149,35738087563281),(150,123158255870139),(151,436899197003243549),(152,83572547919905),(153,15033966625),(154,123158188458017),(155,626472924366164547869290889416),(156,1035941176878358592),(159,623996742056138889710318239937),(161,5111781311226121239410583442767927),(162,623997044287575776218175717431),(163,56630151036942),(165,1013430327178698897),(167,9335065914028267380889),(170,119857236893723),(172,299616248522722925113529073690),(175,12322906976431257542670),(176,108203325485551235583762511),(179,7464236255727811469451055304548409),(181,100616522113121),(183,1035927981263011974),(184,9335156013512968044752),(185,35738154893344),(186,11409891470),(191,11585037196439035723821),(192,1139543210299138205),(194,1121520016971915424),(196,139103993348269),(197,8043627195683057139855),(200,16174710956),(201,1013430325567782945),(202,1080977169931280491),(204,1135044011470102688),(205,58492806419150407278871016666615636000),(206,7464233779847732975262144062267449),(207,7261716727097430491967127309467727),(209,12766200854575686836250),(212,1040451924674601105),(214,138554573168781),(217,856730678146176996341057290266),(230,1116998272918454304),(232,102816485187731),(233,8043483040905179914295),(238,134702389682331),(240,1053962173397303378),(241,109412029908202684592807978),(244,102816485367922),(247,102816619585650),(248,1098981675721973874),(249,819754100241612915),(250,9298240006267967348906),(251,120409409421345),(252,4612231016111619711031),(254,12885393440),(255,66526963793952),(257,1121528813467205789),(258,105561505357880),(259,41210631924058727299303306806240067617),(260,1042420474522751468967538647062),(261,1135043460572610649),(262,616564265563687257995042103411),(265,4126125166683064173642484422395012804478689324),(266,105563586183201),(267,136352327196704),(268,69520318695538267999698986),(270,76469022639588679740751904),(276,9150269674231335542840),(277,123708481151121),(278,596758430023418982762189094944),(280,2256022775155826905965436377086181014495278956017447542812),(281,309521584070535900715809177632),(282,42041399453588977567467017059187490848),(283,37783211994006760236449824),(284,74960485185570012056141846),(285,13208985781440458899554),(286,1035947774888009816),(287,16644243545),(288,1062978718636040394),(289,72543851162083700652507251),(290,9335043393282626437235),(291,1013416031648391321),(292,1121502422638174368),(293,75263602079690012673384598),(294,139100771770541),(295,1035941176207933528),(296,1117014213824241761),(297,6936818046562150465651),(301,103371644061222677013790742),(302,940939013525403961419945697309),(303,1116998272918757408),(314,492749472769627473792103522737424108576808),(318,309521281765379589156597325876),(320,68723839295520),(321,9150666052578712027296),(323,138551350485024),(324,8671010148971548123274),(326,1135039063265132731),(327,986394433816969373),(328,1139534415481421978),(335,1121525514932789455),(336,1139527816330846322),(338,105563317993505),(339,13577862108415059951691),(340,13651644583316340760626),(341,9187577554574280925337),(342,9150449851751535009889),(346,1080943081916432416),(347,40047557459937898337490874703765004320),(348,175926223011872),(349,175926222979104),(351,1085491219147604110),(359,8670811988389457379462),(361,1085491215993086097),(362,1085494517682487497),(363,123708950945945),(364,8560329705973458714759),(366,76171182081803195714904096),(368,4612231017210325721143),(369,1139543212648267948),(370,117269752542751101043810383),(371,9335137998015014060238),(372,12987070844371908952093),(374,986402131404865678),(375,76171182081796595289694240),(377,9335169526510873321587),(381,74962256262181965309681696),(384,1441290432110084152),(385,66526963695648),(386,76171477148609492753850400),(388,1117025214175879373),(389,1058466323519627468),(390,8634071641874446803142),(393,1139539913039519931),(395,14698537099),(397,9150512907648506642489),(398,995415378242396298),(402,68009604453651418717520008),(404,9150593981788319121440),(409,123158188392481),(412,9335169517713907490961),(415,1504246261309063238),(416,869297544567668850),(417,869297544567799922),(418,114363102011467),(419,55315034689386229911437448),(423,105564458909729),(428,9335065925023383658641),(433,1855545175393804320),(435,37389000053846891363440335913808527504),(437,15033770017),(438,563013732679901244),(440,1135043460170408051),(445,1013423728565158033),(446,1540357530223050774),(448,123709286916241),(449,1540357530962214994),(450,8302025738899659399201),(452,5906153494),(453,1085491220019650705),(454,486447589735653418),(456,1657456619905220687),(460,4169432578455012253710),(461,579425459663894030720105799722),(462,120410819158130),(464,120410684416114),(465,76170370280895430789693472),(467,1058466322848006171),(469,132506185105441),(471,986394433817034909),(472,9334894775044209459368),(473,70730241049186286936604787),(474,284745856257174233466464870422),(475,1013423729370464327),(476,1085491219952836761),(477,479158783581195780647959141068336834289696),(479,123708011454487),(481,413),(482,131957099831405),(485,1121520016166494365),(486,53332488618016),(487,623996742093032377857737351310),(488,113648325319807451179917368),(489,12953297049),(490,1540357530223050834),(492,911200341773872472459888615457),(493,188021991850006),(500,9335169526511208890573),(503,74961665822243220898676768),(505,1121528813467689120),(506,132506251927705),(510,5903665253400881897533),(511,1139531115805499549),(512,58830449360938),(514,1558296054712647754),(515,1558296054712647706),(516,139100771688563),(517,12766200861180407210010),(518,1013430325567766561),(520,7261696920056801808792437280784448),(527,9298212913740897542176),(528,626472622134709627167687671923),(529,12953559197),(533,9298023790046486437952),(537,11585046203638290464813),(542,7505118023555179703296150748282930),(544,9335169526510470668403),(545,129205166858375),(549,11806461178467179749408),(550,1121520016233332893),(552,1058472918575620231),(553,1139532216457388065),(554,9187491979032991629457),(556,34760196396652087828807702),(557,871585959134056323021737304096),(558,12987016787981905813536),(559,1540350927046377542),(560,63779392675890),(561,109417084915129649931706447),(563,72543851202616101191286928),(564,7708211984171665776226566818062434),(565,8486434630092149047438),(568,1585320401054597152),(570,102816753746090),(572,123708548259985),(582,15436898419),(583,15705333875),(588,70730646958599258543751206),(589,76473708761179823500034248),(590,950359589014364275),(593,124807925784691),(596,106394622769614250159382560),(599,428),(601,4612231017211802509372),(606,127007485935751),(607,9187577554574281023641),(609,886437612163876186140134916160),(610,1117024664621293736),(612,62266763696777452650233873),(616,12885360672),(621,8670987647470515396778),(626,1139534415279685789),(629,1139540460647653546),(630,33853944816845430664527916),(632,517972787932512298),(635,9335133493865563725938),(636,1139543212648317115),(638,9335137989766931775669),(640,72544293987523164351414387),(646,202317723697256),(647,202317723697232),(649,139104932995244),(655,123158188490785),(656,1499250),(658,131955220553809),(660,134704470073458),(662,16443400306),(663,139104664068210),(664,134705409581170),(665,134704335839346),(666,596758433233301089616807788576),(667,15235178610),(668,14161436786),(669,124808731189362),(670,1099002567986659442),(673,842271545871089778),(678,1693419987324829752),(680,921139219441970303187357696050),(682,1711436585126035516),(684,136354878374003),(685,134704335569011),(688,37782916774058281973399612),(689,1135043461982658675),(690,614091105900292572028834799814),(692,75263602025646816876478609),(693,68312389427989571186147442),(694,30790016974870),(698,1135012671697158205),(700,9335169523761758765171),(703,66528238829624),(704,432),(705,420),(706,416),(707,424),(708,70730646945145091490701512),(714,70730278001253119375802483),(715,123158255566881),(716,990912328773484659),(717,986399381619105906),(718,1058469622188712051),(725,517973337956999210),(729,563012083009683516),(730,9335169523761758806131),(732,9187491979034602586227),(733,563003285641101341),(734,508960090113040416),(735,544997684231733304),(736,53332220182560),(737,1135037413930401981),(738,105565331071033),(739,842273196212314227),(742,216055242899462),(743,2250764014361141116938),(744,222652312666118),(745,136905037275306),(746,224853617901608),(747,63779392733266),(749,138548934615101),(750,35738087587869),(751,3547451),(752,626472622134709627167352127603),(753,216057524879400),(754,846779546565034118),(757,4362567712),(758,1013430326574817395),(759,220455571390504),(760,3186987),(762,224306882355276),(763,481941791085035599),(764,1441187618577784864),(767,6936818044912748806259),(769,1139543211977072800),(770,1441220604597854264),(771,3383607),(772,76473708761182573486997692),(773,869298094256513184),(774,3547447),(775,3383611),(776,3416379),(777,68723839074333),(779,517946946456313882),(780,563003285842886688),(785,2892097),(786,3547457),(788,132506252378321),(789,136355549880529),(793,75263786704774878870053000),(796,3481935),(797,3514703),(798,3383639),(799,1139543212648120507),(800,139102919286941),(802,3514711),(805,626472622171535567917967384691),(806,8634067138824709456076),(807,1932107468168052762),(808,3514715),(809,66527433523256),(819,130306826412147),(820,3449191),(821,3481959),(822,63228093358106),(823,3408064),(825,842273747041992818),(826,3416427),(827,123708950970513),(828,3481963),(829,1103481976277581939),(830,129205166981262),(831,130307833176253),(836,11806208973589243494429),(837,68727060914256),(838,916146359718113023418067058738),(840,1657456613932204111),(841,1657463217445486696),(842,138555109056627),(843,3449203),(845,1139531116141191283),(846,6899902032168378056819),(849,8634112159971267207218),(851,9334894774494520754291),(853,986399379404505203),(854,562985691509047338),(855,13873068562588793446456),(856,544999332492271641),(857,1135030266030063648),(860,563016481593065532),(864,108505704541429080116437048),(866,544999334170386520),(869,66524816007200),(871,106113341857825),(874,1080987069696835665),(875,1657456619301240940),(878,1139543212648169641),(882,990912329109028979),(884,12684107808),(887,1013430876397346969),(896,1121520016837492759),(899,869298094189404320),(902,8855328947281171587153),(905,562985691509096480),(915,1013428677307007133),(918,1116998273389215776),(919,132503702003891),(921,9150593972441799458873),(931,96723363809152957745594400),(932,16175071265),(933,869298093652418713),(934,11437819058456290058278),(935,113810863341714),(942,544997684231807032),(950,1445722007349723168),(954,4612203994514123972650),(957,103916265373864),(962,1013430326775996573),(963,202325776801872),(965,12215058455),(968,2039922),(976,702645111263797276),(977,8634112177563386011744),(978,8670987648018660417692),(980,12322934004627232383050),(982,113813011112078),(983,9150621011627119288416),(985,1058459725644046478),(988,1121520013012082833),(990,13872496542763753201752),(992,1035941727305842822),(994,8080516178031825715357),(997,131951059804241),(999,129205167005838),(1010,8671005645374336647302),(1014,11437526296992653131814),(1015,123708950913169),(1017,1558308699096301594),(1019,8154325639884241059904),(1023,1085491219751624864),(1024,1139513522008596634),(1030,71032878418059848691335303),(1032,139104395559032),(1035,188030649040966),(1036,102814874558598),(1037,138546049278032),(1039,1139534415280070816),(1040,1013431426891784399),(1041,1139534414675706009),(1042,139103322218696),(1049,139103053766856),(1050,16643792985),(1054,3416445),(1055,12953485480),(1056,1581236),(1058,1035948324778795213),(1059,102815814008966),(1060,1139531114798792861),(1061,3383631),(1062,105563586428961),(1063,3416411),(1069,1139544862318485692),(1076,128650578813027),(1078,8670987648019868377257),(1079,1139531664017686696),(1081,1135030266030686301),(1085,1040445877024571527),(1086,596758434119240261596547211430),(1087,8634058125027579117706),(1088,8634062630277010899082),(1089,37783211921949166198521888),(1090,136352328237113),(1091,123709890977992),(1092,9150666030035837517881),(1093,102816753819802),(1098,3416435),(1100,13651153631026661179442),(1102,96718677800160054364004384),(1103,4611978784841578840090),(1104,132505379938511),(1106,129207784136843),(1107,1058466322848465038),(1108,129207784038539),(1111,136349642924089),(1112,1139543212648317098),(1115,11585257889863609835570),(1116,2040035),(1118,1139531116342493384),(1119,9335137985368885264541),(1120,139100838338653),(1121,990912328639144083),(1123,12081004689),(1127,1085481323139809415),(1128,1474705),(1129,1013430325232271517),(1133,1085491220020134095),(1137,14020088508102268911676),(1138,1139539912234213546),(1139,1657393389933256784),(1146,136904298930380),(1149,8634112159971199967296),(1152,123709286916303),(1157,869297544030929050),(1158,123709823721632),(1159,139104060383445),(1163,1139544861244612796),(1164,851278746333962378),(1165,1013430876196315281),(1170,103916399558813),(1171,11806479192865420607517),(1173,13356005721448725102666),(1175,123709622419609),(1177,9298244509318241820880),(1178,134702725243050),(1181,9298244509318241714380),(1188,114363102478471),(1194,130307229155533),(1198,1058472370229600461),(1204,123709354016928),(1206,1139544861982859464),(1211,123708816728209),(1217,1139513522210095258),(1223,8154375214670621786268),(1224,1139544860908806301),(1227,114852565094406983399596124),(1229,4381495706021261461097490666356870),(1230,76473745650166570851860680),(1234,1139543212648267957),(1242,132506990485703),(1244,130305953980587),(1250,1139516821147566234),(1265,9335137998014946812064),(1273,136903761952921),(1277,1139547609687875765),(1283,130306826453197),(1296,1139516821147631786),(1300,93702598165047054264844328),(1301,9298244509318241714379),(1302,76171514199766512648708300),(1303,1139543212648243404),(1310,936862535436583047),(1318,614088989948012804407853056152),(1327,9335137992516986142927),(1331,139100906021032),(1332,129205167079578),(1334,15436726343),(1335,123709890822301),(1336,102816485294234),(1338,129205234262170),(1345,120411087610010),(1348,8670987648019868377226),(1352,869295895300276381),(1353,103366643761299),(1356,11409670183),(1357,85771571437601),(1366,76170997470230225832083610),(1382,128108541304966),(1383,13577366650333239713809),(1386,129207784546474),(1392,623989789920938291659305222299),(1399,102816753819818),(1403,12550774938),(1409,9335151511563211866284),(1413,869297542755672207),(1414,129207784521915),(1416,1053969871657287846),(1418,1135028616763613340),(1420,1080994218401956011),(1425,1974452),(1428,1657391190910009447),(1429,1139531114798727325),(1431,1139547610761617589),(1433,1121530463204868265),(1434,1085491220020134100),(1435,138553095626845),(1436,129207784562827),(1440,1058466322915647630),(1443,123708951314577),(1446,1080981022584717456),(1450,1892466),(1451,8634058125027780444298),(1454,134705946517685),(1466,869283246352506959),(1468,8855450582408893153424),(1471,13892731023),(1473,1058466322848489614),(1477,12953485484),(1481,981870491076845706),(1483,927826745054322822),(1484,106115557187752),(1487,1139540463198101692),(1488,129758144512187),(1489,842273747646120104),(1493,8043694750228364476572),(1494,8486515703133456908449),(1501,10403111055),(1511,103366643785875),(1514,1035951624051876045),(1516,85768014356507),(1519,94911671576630870917136428),(1537,1085496716705767594),(1538,1085496717511073962),(1542,8302021235300837630105),(1545,1013430876934668495),(1549,1121528813467697312),(1550,123709823328401),(1554,1121520016233693344),(1555,9187491980133442781341),(1560,15772237997),(1568,1058448727910523015),(1569,113810863341703),(1572,119857237680263),(1578,13651108582384392953911),(1581,12080996520),(1591,1134990677303369817),(1596,940872213253382008009491488797),(1610,842273747645841542)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2452350 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x97437e83d30049 0x1b438e80b90e56 0x194439187290e2e 0x1adc2c085df095e) (w 0x1b639480ad0786 0x3a056c1f90e55 0x3e01d87150266 0x11a05cc1c7018d)) (q (w 0x3a023c00f038e 0x11c0e380c7819a 0x2e605c800e819b 0xb8438e83b901b1) (w 0x2e45aa80c703be 0x3c39480cd0e56 0x15bc05140b98e2e 0x2e400781c70147))) (q (q (w 0x15bc0e38144818f 0x2e600780c70172 0x3c05c81430221 0x1b40074047808e) (w 0x11e0e380b9008e 0x1b602380a3001d 0x3c036856f0289 0xec38a81c7008e)) (q (w 0x22143ae8724801f 0x1c7c39487210422 0xeac0864047801e 0x1ca4036c3c30c36) (w 0x28e023800f0e32 0x205a055c0ab0e55 0x195c45e82cd0c7a 0xc540388b83114e)))) (q (q (q (w 0x8b4090407187c6 0x3c10b40b987c6 0x11f401c8214818f 0x126a066c12309ca) (w 0x278c517890f06fe 0xf742df872509e6 0x2ac0918721019a 0x31c10888850e32)) (q (w 0x28e00787170146 0x46a055c17d1531 0xc2c22b40d989c2 0x1ffc23f89690612) (w 0x28c394411186f2 0x46e00787188147 0x1cc2498b4108bd 0x11c436b850d06ae))) (q (q (w 0x1a042fa855109de 0x9dc2f785d50d42 0x1c8439283630bd6 0x88c38b81df0e3e) (w 0x15ec263804d044a 0x19bc44a811b0b22 0xf0c3428657001e 0x1e4405184af0c8a)) (q (w 0x3406441338146 0x14942de845d0336 0x1c7c39087250e36 0x18ec1e18657098e) (w 0x1e4409984af0c8a 0x15a40ad400d8146 0x2ac10d40c98496 0x27cc06480b50102))))) (q (q (q (q (w 0x183409180730f66 0x2060c481df0b02 0x1c6c29282a70f51 0x46c246871f0102) (w 0x147c38b81350666 0x12bc31d83c30d0a 0x3c00687210e4a 0x3605187910146)) (q (w 0x113c09e83fb08f9 0x17ac13c86fd0dce 0x46c38b84d1044e 0x20600680a3001e) (w 0x23d41528977024d 0x204055c0cd07f6 0x3600680a3001e 0x34040c03d0235))) (q (q (w 0x107408e40c98e2e 0x7d427081ad00fa 0x185c0be80e909b2 0x1cac38c827b0d5a) (w 0x34007871703be 0xe1203ec0c9091a 0x4ce091811d984e 0x1f4007811d0139)) (q (w 0x47606481230146 0x10d409dc3811099 0x23d4612847d0876 0x4f6091800f0b3a) (w 0xc0429f82f50181 0x136c230847d0096 0x1ee4226871d169a 0x5f41e1861b001e)))) (q (q (q (w 0x1cac13d86ad03a6 0x1c5c0ef811d027a 0x28c03e848d001a 0x1e4406481230236) (w 0xcf4054400d8146 0x28c006803d0097 0x2a608d871700fb 0x13d41b783110481)) (q (w 0x13b430784328183 0xbfc27085608193 0x116208ec4df09b2 0x4f61ee89f30f16) (w 0x3400783ab0151 0x1c5c03e87188153 0x3041bc8c250246 0x3c051800d0152))) (q (q (w 0x9cc2ae885a80fb 0x5f412c81c318b6 0x16042ef82871162 0x3c38b81df091a) (w 0xeac054c00d0146 0x1b4a060c00d001e 0x1e420a1c42b0992 0x1e42060c0a30182)) (q (w 0x74a054c0a30152 0xfcc17387170aea 0x2a4091807d091a 0x3c051800d0182) (w 0x30405481230406 0x28c3c8800d0146 0x1f612f871e801b 0x17342f182770091)))))) (q (q (q (q (q (w 0x15143a681630bf6 0x183405e80bb0962 0x15b4329857f0c22 0x77c007866f0b02) (w 0x1c7c051c3e30093 0x84439485c50922 0x3438c87170e4a 0x33439540a9801e)) (q (w 0x22541ee83c91132 0x1714337856d0092 0x77c00787190422 0x1c9405480498e2e) (w 0x31c00684910e52 0x43431180b88153 0xf8c119872b09e6 0x1c6410887290b8a))) (q (q (w 0xb8a05cc3ab0e3e 0x32205dc1bd089e 0x186c1d683ed0656 0x9ec11982371106) (w 0x2ec3958695113a 0x142426383f50dce 0x2f7a05dc1df0e52 0x17f43008a2902a6)) (q (w 0x183c3f680130ba2 0x186c07680eb0c0e 0x9e434483b502b2 0x124426380bb0dfa) (w 0x4c2009c1df0e52 0xb4c42640bb8392 0x4c09180bb07ea 0x171438b87190172)))) (q (q (q (w 0x3c00682110e52 0x2d5400640138152 0x15bc00640138026 0x4cc04e400d8026) (w 0x2a616381368027 0x10f422285dd0df9 0xf42c1869710d2 0x46c38b81df0e42)) (q (w 0x1c5c0ef82a9001a 0xf600685830d2e 0x151c38c827d0e49 0x1a5c24385270a82) (w 0x10f205cc1df0b06 0x1c7405c872b08a6 0x1c5c24381df18aa 0x3c01e87230e42))) (q (q (w 0xf600685830d2e 0x2e6395827b0189 0x35a05dc14106b1 0x267205ec5830d2e) (w 0x2212060c69b1066 0x15bc0268211001e 0x1c92064c03d0236 0x1ca4442871f0146)) (q (w 0xf42488211001e 0x1ca2051c7170236 0x28a024c7250092 0x122051c03d0ade) (w 0x124400780a30156 0x122075c0c9007a 0x28c064803d0922 0xfc41c082a4807b))))) (q (q (q (q (w 0x107423e847f07f6 0x1c94395827b11c6 0x28c08d803d0e46 0x48c075800f0e2e) (w 0x341e186b70192 0x1c82024c791007b 0x28e392871f055a 0x12401e8b55008d)) (q (w 0x32602480c6808f 0x25b2075c7130e55 0x11fc233853f066e 0xce42bf8385121a) (w 0x221439483dd089e 0x32409180cd042a 0x844006803d09ee 0xf60078049008e))) (q (q (w 0x84444282050e55 0x15b2024c00f0e2e 0x7ec0ec847d0e02 0x15541b6827d083a) (w 0x1cac391827b09c6 0x1242bd87250e32 0x844007866f107a 0x32409180470e2e)) (q (w 0x1b401ec00d007a 0x11e08d800f0e52 0x942ef83f5116d 0x48c03d871d0b02) (w 0xf408d8729018e 0x11e023871703be 0x221439483e30439 0x46c00782110e3e)))) (q (q (q (w 0x12601e800f0756 0x85438e83f50049 0x31c091807b0e52 0xf400780470092) (w 0x11e0bf8212804b 0x1262bd81bd1021 0x11a012c025007a 0x16042ef848704ea)) (q (w 0x77c2c286750cd2 0x11e11285830d2e 0x1b600680250179 0x3ac14080470f29) (w 0x15ec2848719083e 0xf4012806d0e2e 0xeaa023c00f001a 0x11c036c03d001e))) (q (q (w 0x3401280d680f7 0x1a5c03d803d0332 0x11c09180250b06 0x1c5c0128080801b) (w 0x22844228a2c808f 0x1cac442860480f7 0x941e1861b0422 0x9638b800f0236)) (q (w 0x92036c06d008d 0x3400782150406 0xf403680470246 0xf61fa884c801b) (w 0x36012856f0019 0x1a143ae819d0bd5 0x1ca438c871f0786 0x164400787250e42))))))) (q (q (q (q (q (q (w 0x3c0084025898e 0x1fc38f4011804a 0x9600687150e52 0x148438a40118022) (w 0x15dc38a4047801a 0x46008806d801a 0x4203fc00d0e29 0x2a2008c07f0ae2)) (q (w 0xd438f40818592 0x4400687150062 0x1b400687150ae2 0x22bc11f854c8023) (w 0x1c743f98bd905ae 0x7c3e082ff062a 0x12ac38b87190022 0x194439087250e52))) (q (q (w 0x3c1e186a9095e 0x4ac11840a980fe 0x2e406284d10502 0x1a1405480730da2) (w 0x1c5c2c083c30c4a 0x4400787290e32 0x1fc290807f0ae2 0x109c1f381668153)) (q (w 0x1a5439583d10f7a 0x1fcc2028bd907b2 0xbfc18a871d072e 0x1aa434287190e52) (w 0x194400787210786 0xb5c09840b9895e 0x1c9405c8b47109a 0x3c38b80130e32)))) (q (q (q (w 0x1c5429080110152 0xb5c37e40a9801a 0x7f42688279115e 0x4400787190e2e) (w 0xb7a05cc07f0ae2 0x1a4a05ec87f16ae 0x1c94255884d07b2 0xf0c3428677018f)) (q (w 0x48c00987290e42 0x4400780a90172 0x554020401180da 0x9cc20e86590dfa) (w 0x26941dd81810e3a 0xcf427980710c12 0x2c8c03b88cf098e 0x1ca405f81c90da2))) (q (q (w 0x227c1d3871c8083 0x5f4020872b0c32 0x5ac03b81b707c6 0x1ca403f8011017e) (w 0x10600787170e32 0x1c61bc80b70c05 0x22bc05083f51629 0xadc20e802d1106)) (q (w 0x1c4395869504f6 0x1c5c020871f06f2 0x4400787290e32 0x1fa020c48d00fe) (w 0x10602080718ae2 0xd4c17f80d90995 0xd9a050c379057e 0x3c52f843901ee))))) (q (q (q (q (w 0x15f435140a98c06 0xae415d85ab04ae 0xb3428d849709c2 0x56c054856500ca) (w 0x6f41f480670386 0x186c1bc87190e52 0x160c33487170786 0x2845bf807500e6)) (q (w 0x1c8424385850cea 0x4402080250e46 0x107415b4065801e 0x194395827b0d72) (w 0x9438c871706f2 0x104008800f0e52 0x1fc290807f0ae2 0x1c7a020c07f0aee))) (q (q (w 0xc60188065817e 0x1ffc4ae892f0261 0x1c6401883790392 0xb2018c1230e52) (w 0x1ffc23f813107f2 0x9438c83790392 0x1c5409180110062 0x15dc007800d0082)) (q (w 0x1c542b8800d0e2a 0x2ec0934011801a 0x960918823054a 0x132016ca2b06a1) (w 0x131c14085eb033a 0x1a1439287190e52 0x3c38b87210786 0xc40b087228063)))) (q (q (q (w 0x1c9439087290e36 0x1c400885870cd6 0x22bc1144031808e 0x11e411540418e52) (w 0x1b401840418082 0xbc1a388d08063 0x48c00687150186 0x4d428f8333006a)) (q (w 0xc400687150e3e 0x10438c402f801e 0xbe017800f0e42 0xf0c01786850d21) (w 0x1c8425580110e36 0x15c4392806d0e52 0x724006c00d0e2a 0x1ca4181871e805f))) (q (q (w 0x341fa871f06be 0xbc36880110e36 0x4600787190166 0x3c38c85dd0e2d) (w 0xcca008c0110dfa 0x3c00681c9007a 0x724152402f8022 0x44017800d001e)) (q (w 0x191412d400d80e2 0x16ec3b8400f895e 0x32008c7650e06 0x2ca43b3402f84aa) (w 0x2e84270876b0ede 0x340c784df062a 0x1f9403481468063 0x63c24684df05fe)))))) (q (q (q (q (q (w 0x2ca43af4041801a 0x91451040478eb6 0x1434e840f008e 0x63c26f828d0082) (w 0x12340188ba109c2 0xf0c3428721001a 0x10620782448063 0x344e28a210136)) (q (w 0x16602c800c808f 0x63c0dc83431715 0xc438c806d801a 0x1a409c83988063) (w 0x310433e87510da6 0x12ac01a816b1886 0x1c943af87550eae 0x340c780310076))) (q (q (w 0x1ccc1ae850e8063 0x1a1415d88890636 0x147c15883c30c36 0x137c2708b2b062a) (w 0x63c2468ba1051a 0x1a600680310562 0x12a418d819b0b79 0x147c15d88890e66)) (q (w 0x63c26384031656 0xf0c32b861b0562 0x1c600685870c72 0x9cc07e851f0bd5) (w 0xac40c7826b04e2 0x4343c94075801a 0x2cac038851f0e6a 0x186c01882b1031e)))) (q (q (q (w 0xa32038c00d0786 0xc403a80710a6e 0x22034c00d00d2 0xc54235859b00ee) (w 0x1c6006818f010a 0x2e8c28781c10da9 0x1c941e180750d0a 0x6242708315001a)) (q (w 0x12345d0828d09be 0x340348031031e 0x1c2018c0690a42 0xc54586848d0a42) (w 0x10434e4069801a 0x16944614041801a 0x340208a93013e 0xcfc46386d48083))) (q (q (w 0x186c425871b14da 0x9ac13982950572 0x11c28f87190082 0x137c0c48b2b05fe) (w 0x63c2468ba1051a 0xc43c8800d00d2 0x2c0a018c0310ae2 0xca41a640478cf6)) (q (w 0x86426182ff059a 0x19ac3ac875f11f6 0x1dd43d340718b0e 0x1dd439540758f26) (w 0x26e0058a9a80ff 0x32050c28f0019 0x1274440409b8136 0x3453882710b8e))))) (q (q (q (q (w 0xbc00385588153 0x1cc20e82b48167 0x13c417f87ad0b32 0x2040be87230e42) (w 0x2cc320851f0182 0x1c7c00685590062 0x1c9403f8720816f 0xc405cc72300ff)) (q (w 0x3205bc0b702fa 0x79c00640bf83ca 0x3260f4800c8183 0x32066c28b0019) (w 0xa4c00640d7852a 0x3ae0c7800c81b3 0x32076c5430019 0x3fc00640f78202))) (q (q (w 0x3f607e800c81ff 0x32080c2670019 0x3e4006411b84c6 0x3d607a800c81f3) (w 0x32095c26b0019 0x9b4006413184de 0x4de14d800c8267 0x320a0c2710019)) (q (w 0xbc0c1414584d2 0x54e0f7800c828f 0x320aac1870019 0x7b40064159831a) (w 0x59e130800c82c7 0x320b5c2990019 0x994006417f852e 0x60e445800c8303)))) (q (q (q (w 0x320c3c9350019 0x33c006418993f6 0x636549800c819f 0x320c7c5c70019) (w 0x242c0064199938a 0x676544800c8337 0x320d0c1f10019 0x2bdc00641ad8cfa)) (q (w 0x72e597800c8377 0x320e7cb2b0019 0x2c2c00641d395de 0x77e5d1800c83b3) (w 0x173a0f2cbab0019 0x2e6400641e7805e 0x4b6096800c83d3 0x320f5c9830019))) (q (q (w 0x11d400641ed979e 0x7c640c800c83df 0x320fdc9250019 0x17940064203931e) (w 0x846167800c840b 0x2021c0430019 0x19cc0064001805e 0x85e129800c8427)) (q (w 0x3210ec5ff0019 0x29d400642238f4a 0x8a6534800c844b 0x32115c7c50019) (w 0x2e84006422d89d6 0x8c627c800c845f 0x32119c63f0019 0x29c00642378f9e)))))))) (q (q (q (q (q (q (q (w 0x906189800c814f 0x32122c5010019 0x299c006424b9092 0x956397800c84a7) (w 0x3212bc69d0019 0x1a9c00642598ad6 0x2e005800c84b7 0x32126c24d0019)) (q (w 0x234c006425d90da 0x62e0c5800c84bf 0x32130c9910019 0xd0c00642638682) (w 0x99e5ae800c84cb 0x32042c0850019 0xebc0064269851a 0x9b6556800c84d7))) (q (q (w 0x32029c0530019 0x1024006426f8886 0x9d6228800c84e3 0x3213bc4690019) (w 0x29c400642498492 0x1ae035800c84f3 0x3213dc8470019 0x1e14006427d8512)) (q (w 0x1e017800684ff 0x3200ac02f0029 0x3c4006402f81ce 0x3c664a800c81cf) (w 0x320a7c14f0019 0x1f9400641d183a2 0xa1e1ff800c8503 0x32045c08b0019)))) (q (q (q (w 0x200400642898762 0xa2e0188722801b 0xbfc2d68181082d 0x16ac20e840109c2) (w 0x1c6c390845d090e 0x2dc0be83c30cae 0x1fc392871f0516 0x1caa03fc17d0516)) (q (w 0x13c43ba82ff050e 0x1c94391851f0e42 0x2cc018817d00fe 0x2de0ba815a80ff) (w 0x72c143c10f0439 0x2320e5c69b048a 0x139c0cb850f0bd6 0xa1a046c3c30d0a))) (q (q (w 0x1c7c22e841d0312 0x147c0e587250e36 0x6261e18657039e 0x9e40cbc1bb016d) (w 0x1cc17f846a8377 0x2b3c24386d11256 0x1c8438f872b0e46 0x19e41e186850e4a)) (q (w 0x2cc03f81890b0e 0x1da20e5c0310ab2 0x73e3cd870b00c2 0x2a407e82ef0e3d) (w 0x2cc03f81890396 0x9da0e5c0310ab2 0x1c8439580fd090e 0x72c39287230a3e))))) (q (q (q (q (w 0x1564059807f0312 0xf0c2c386b70cf2 0x16403e407f8062 0x62613188408167) (w 0xe8412c41cb81fa 0x1bf2076c27b01da 0x72c394872b05d2 0xf0c32b807d0e3e)) (q (w 0x1fc3c880b300fe 0x9de13288408397 0x1c92008c5bd0021 0x2b63948721015a) (w 0x554131c2631715 0xa1c07e86ce850f 0x42404d428b8e3e 0x1fc14581ca851b))) (q (q (w 0xa3e00583328517 0x1c22145c1cb0516 0x1c94395871103f2 0x1c7c02c80a1051a) (w 0x72c38a828b051e 0x87a03fc07f0f22 0x5cc20d82210032 0x10040ae827305fe)) (q (w 0x1ebc3d184990266 0xd407880ff0f06 0x1484038805304f6 0x5640be87250076) (w 0x1c60ac83b28033 0x87a050c035000a 0x30c04441cb8842 0x28408081810396)))) (q (q (q (w 0x22601a816902aa 0x73c1058c7900e9 0x28407e86fd0022 0x1c941e186b70112) (w 0x6438f852102fa 0x502008c07f0062 0x14c078800901fe 0x1bc17d4019862e)) (q (w 0xd601a8169036e 0x1e043b281610f05 0x161c33580350f12 0x4400c85210e4a) (w 0x1fc2b8803100fe 0x9cc25985208023 0x1c9412581330e56 0xec394851f01fa))) (q (q (w 0x1c6c0be8018806b 0x54c24381610066 0x1c94394803503ae 0x19ac28f80fd0e46) (w 0xec00887210b0e 0x1fc2b8803100fe 0x6641a83d48023 0x50a018c0d70321)) (q (w 0x6201ac1c90bd6 0x1c6203ac4af0c8a 0x221415d407f8c26 0x233c42282ca8113) (w 0x1d4050c0771142 0xe841ce871f0012 0x56400882590726 0x1d6075848b0ab2)))))) (q (q (q (q (q (w 0x56c1ce85290a79 0x642050c1c30142 0x72422d41438a5e 0x641c9853d0286) (w 0x19141e1865701fa 0x3fc00480a1095e 0x122c2ac815900ea 0x1c7c0758011037a)) (q (w 0x1e0c3d180328033 0x15640e180428067 0x4400c810102ce 0xd601a87548033) (w 0x9e459140438bd6 0x31631280c480eb 0x4ac13981c703f9 0x50c0648b228287))) (q (q (w 0x6600880190ab2 0x620a1c7490021 0x1d200cc0110e92 0x1e2c1be415381d6) (w 0x191c2c783dd13e6 0xabc062818703a6 0x93a0b0c0eb04e6 0x19ec2c783dd13e6)) (q (w 0x71c0b082170256 0x14540a980fd01fe 0x30142e981430462 0x22e40de80eb00d2) (w 0x50e00c80110f22 0x9cc2f582190eb1 0x1e8430986ec82c3 0x45c1c48c6f07ca)))) (q (q (q (w 0xcc071878b02a2 0x58409981d70402 0xb345668027003a 0xbfc2c7851906a6) (w 0x316c17681830abe 0x19c0e381c30362 0x12c03d82c91506 0x50c0de807502fa)) (q (w 0x640e483170f22 0x1fc37e401d8022 0x71c02480278e56 0x64008801d01fa) (w 0x740038332803b 0x7600880190392 0xd2019c1eb0321 0x70c62d85eb03a2))) (q (q (w 0x4cc1398033038e 0x1d444083b3013e 0x443c881bd031e 0x760a1801d0032) (w 0x3f40038513004d 0x6400881bd003a 0x7400383aa803b 0x8a200cc0110032)) (q (w 0x5a410f401d84aa 0xabc0e9800904de 0x6f40ef812b04a6 0x8ac00e80f701fe) (w 0x7601d80eb0386 0xce02980650e51 0x10a01ac0190ae2 0x316c139803101b2))))) (q (q (q (q (w 0x70c0ef81410266 0xd41d5803b037a 0xc600c80110076 0x1c7a01ac0530011) (w 0x88410f80c304a2 0xb1c38c8595009a 0x6bc62d827b0c96 0xec07e851f0302)) (q (w 0xc407b80ff006a 0x70c0de81df003a 0x6400885710882 0x640e181bd0512) (w 0x9cc095401d8022 0x74182871e8087 0xec07e851f0392 0xc407b80ff006a))) (q (q (w 0x148400c80110ae2 0x3042f040118032 0x76014887e8033 0x65a014c05901dd) (w 0x33c13c800900ee 0x13629b82688063 0x1c5405180590159 0x1ee452819c80cb)) (q (w 0x1fe0c680470255 0x28e3b1819f0ef1 0x1c7a056c2651715 0x1f2c097406580ca) (w 0x1cc38c871d0dfa 0x3ac098808b026e 0x1c7432784ae8187 0x137c17f80c301d2)))) (q (q (q (w 0x30e02c848d01d6 0xaa40eb810f0265 0x160c34b805901c7 0x98437e41178186) (w 0x175c20e84250a7e 0x1c7443483970cda 0x30c390811701d2 0x63c0ce40c38f22)) (q (w 0x1e4445c811780f6 0x1140468146825f 0x19e40f185f102be 0x161c3c882e50c76) (w 0x1c742e083cd095e 0x1c6c39085250e46 0x30c09780590e4a 0x132a022c01100ca))) (q (q (w 0x32c4348357068a 0x1cac3598723078a 0x19e41e186570e42 0x4424682690b0e) (w 0x9bc0f8408d808a 0x2343c840c39726 0x4402282dd00ca 0xbc0038718808b)) (q (w 0x9a2003c065008a 0xbe3c88059091a 0x1b72003c0070e3d 0x8b40ad80b701c2) (w 0x11607584f30466 0x221438c876d0575 0x1143948b37038e 0x1960088007037a))))))) (q (q (q (q (q (q (w 0x29c37382670555 0x474010827307ca 0x2cdc3958397027a 0x137c28a82ff0e3a) (w 0x1943c888b90ba6 0x6f402280eb1806 0x1d2438f8011000e 0x123408b4021800e)) (q (w 0x1960e380ee808b 0x1143c8808d800e 0x71c1d580110042 0x233c45f4021800e) (w 0x4dc03582a100ee 0x6f428980b280d7 0x71c00340a7800e 0x1ca436583a28167))) (q (q (w 0x1c5400880a70166 0x32e17f80f28167 0x1bf413980f50289 0x184c2f581b10182) (w 0x56c4a483510012 0x1acc1ab81c30196 0x21438c871d0e56 0x6f405381c70022)) (q (w 0x1c7c0598791000e 0x29c0e38332814f 0x782053c0070392 0x1e4438e8b37072e) (w 0x44046871f0092 0x1d2401080a7000e 0x860198007800e 0x22019c3e30479)))) (q (q (q (w 0xcc394404981ea 0x148438f80210022 0x1e0038571000e 0x460ad816b03d9) (w 0x13ec618831d0b5d 0x4ac064853102b6 0x28f4165402184a6 0xe7420a40339202)) (q (w 0x1dc019408d886a 0xc424580ed17aa 0x1c046831700d2 0x9a429d827e8067) (w 0x21040d28b2304da 0x8a411282790252 0x3b2053c00701d6 0x14e40a040b382b2))) (q (q (w 0x29c24580b30197 0x1540dd40e18ab2 0x24070841b00ab 0x29c24580b3019e) (w 0x19141ea40cf8ab2 0xcb423d84af07ba 0xe4c21c8417063e 0x2c423d40e19102)) (q (w 0x16cc3fb40b1882e 0x186c04385eb0e8e 0xf6a043c41d0786 0xac2f580b50272) (w 0x24ec4da81af05fa 0x221c043867f0c52 0xf74058843b086e 0x9cc257864507aa))))) (q (q (q (q (w 0x23420184650266 0xc07088810726 0x6240038033014e 0x220429c8559019e) (w 0xcc05380cf0006 0x220406581b10ab2 0xcc05380cf0006 0x59c2f040038ab2)) (q (w 0x210406682468057 0x1c6c0f1871c810f 0x310a046c7210e46 0x1564131401d803a) (w 0xe3205ac0ef02aa 0x1cac38d871d078a 0x22a401840cb8e46 0x5ac0ad853704ba))) (q (q (w 0x22c098814104f2 0x2d40a08003009a 0x21401840038ab2 0x1360cc80ee8063) (w 0xc026813f0399 0xc40988273000e 0x9e45918559016a 0x2ec0ea4003816a)) (q (w 0x13614081751892 0x76042801d02dd 0x4140ee844f04c1 0xaba05ac18d0256) (w 0x9dc38c40bb81ca 0x1c542c08625021a 0x3ac067c7290ab2 0x3b662480bc81c3)))) (q (q (q (w 0x1c9439485c50d5d 0x16458180f38a7e 0xf0c354818102aa 0xc1e186850206) (w 0x28413d410381c2 0x286080815501fe 0xb7c0d081711369 0x5346248105125e)) (q (w 0x164301806b07d2 0xf3a035c00706f2 0x1594035810d8362 0x40c0e483790142) (w 0x156400180070302 0x33c070848b010a 0x4ac0ee891680d7 0x1cac25586c08143))) (q (q (w 0x1ca411d85c50e32 0x33e24287250e42 0x532081c2350e31 0x145c23d847f125e) (w 0x3f426f822f081e 0x3ac0e481c7180a 0x5c00d81ac822f 0x6e02c813e802f)) (q (w 0xf0c35480f3122d 0x1cac49386fc81e7 0x47639485c50e32 0x1604312801b01e6) (w 0x1ac07080070302 0x9da079c00301fa 0x1932094c0f30ab2 0x245c2d68533140e)))))) (q (q (q (q (q (w 0x10e407b80fd1232 0x1c942e28102825f 0x4ac13987210e52 0x5ca081c439025e) (w 0x1c6439586fd050a 0x40c097c7290b8a 0x38407e80f30252 0x1c001855900d6)) (q (w 0xee4044871881e7 0x1c84394871b006e 0x3cc03585810c4a 0x1bbc37e4089800e) (w 0xd5c014872b009e 0x68c2fb8037083a 0x1ca4391871b0e3a 0x22425786510e42))) (q (q (w 0xc074806b01c2 0x9dc10a4003800e 0xc2ac80a701fa 0x22a40ce403781d6) (w 0x22c11480310a6e 0x13e2ac803701d6 0xe12012c0590049 0x7c403b880d0892)) (q (w 0xc003806d042a 0xd3a035c04f0ab2 0x3ac0918021029e 0x3741a74021842a) (w 0x44c0bf81ef02b6 0x1ea044c12301b2 0x4ac0648b23019e 0x9bc00b80210112)))) (q (q (q (w 0x1b410a81f101f2 0x1564027806b00f6 0xc00380eb006e 0xb5c2398a4c8043) (w 0xde09183850e4e 0xc40198287042a 0x156400380030042 0x3f460681248063)) (q (w 0x81c076403397aa 0xcc0c0860b0362 0x2b4003812306f6 0x3f401b40338372) (w 0x15640188033042a 0x840018007010a 0x3ec09d84808063 0xf415240338246))) (q (q (w 0x4e4208403d8392 0x1ae07e8192809f 0x6e00381c70035 0x1c84394800b018d) (w 0x29e0aa88c680db 0xf41e1868500d9 0xc400180070036 0x21c09240038042)) (q (w 0x8607e801b838a 0xc018c1c7005d 0x5541248b8a810f 0x1640e380b8815b) (w 0x21c064c17d018f 0x4c415e8184819f 0xc00380cf0152 0x76400440cf810e))))) (q (q (q (q (w 0x76042801d00ee 0x1c6a042c19b02b5 0x7402ec72100ba 0x21a4231401d8332) (w 0x366390871b0e3a 0x21c06780c90039 0x31a00ec0030f22 0xba043c17d01d6)) (q (w 0xbe0018007022e 0x2dfc0eb8a990435 0x1e2c15e812b0e2a 0x1c00181850292) (w 0x160430680ff010e 0x6543954087803a 0x16400384550e46 0x123401780870006))) (q (q (w 0x2dd434540c7803a 0x1c8c38d872b0e4a 0xbc02c8087018e 0xbe0e3801d091a) (w 0x1c74395805f0df9 0x16407480070796 0xc00e84af0ca2 0x161c33c80d9005e)) (q (w 0xc017803100b2 0x760018791038e 0x137c117804104d1 0x304a017c0eb0452) (w 0x9a018c0810872 0x23d4018801d05ae 0xc246802f17aa 0x89c15d4041800e)))) (q (q (q (w 0x10438a87190dce 0x1062c08625003a 0xe0c05884390171 0x2204054839302fa) (w 0xbc25786450082 0xbe0c7848d000e 0xc034804b00c5 0x12ec4434041800e)) (q (w 0x4cc0c18b35041a 0x27c0ad86450706 0x70c2578393073e 0x1040a988810766) (w 0x63c01781bd07e6 0x2e2017c0070006 0x176c38c404182fa 0x23d401880c50097))) (q (q (w 0xc0348bd50b02 0xbc07e801d000e 0xbd459981d48063 0x11f42d08083071e) (w 0x23d40d380a108f6 0x2b541178269081e 0x255202fc0eb09be 0x18e12289b90b72)) (q (w 0x6040318b9f0171 0xbc018805f02fa 0x1c001801d091a 0x9c4087807e80c7) (w 0x1234017803100be 0x18c0038003003a 0xbc07e801d004e 0x6f440880268063))))))))) (q (q (q (q (q (q (q (w 0x15ec01780fd0062 0x11ea017c01d0006 0x894018c3490b4a 0xc405a405f8116) (w 0x23d427d805f009a 0x8bc02282690632 0xc07584df15aa 0x38a018c48d000e)) (q (w 0x74018866f112a 0x23042eb404d805e 0x21a41cb8407021e 0x19bc42787210e3a) (w 0x3a4017801d0062 0x79c0fe405f809a 0x1fcc2fc81db060e 0x1c8c38e87190552))) (q (q (w 0x225442780b90e2a 0x3a42c086250cde 0x74018804d00be 0x144c001401d805e) (w 0x24ca018c01d037a 0x28aa01fc589007e 0x306c46d8bad0b16 0xc40178379007e)) (q (w 0xfe00e80070006 0xef42c7877b0405 0x2b8428a88db0892 0x2b54117829f02a6) (w 0x70c01f80eb09be 0x1234003800306f2 0xc400e81bd005e 0x74022805c803b)))) (q (q (q (w 0xc3c8802f0062 0xcc3198124803b 0x10d413482f7070e 0x11f44108453110e) (w 0x48c12f83f30902 0x49c48d8124805f 0xfdc1fd88f5110e 0xbe091825f005e)) (q (w 0x4941de84c1097d 0xdec4808373037e 0x120400983cb06f2 0xc00e812308fa) (w 0x2b40424031800e 0x1c8a019c249037e 0xfe05587251036 0x6cc3bc88e70eed))) (q (q (w 0x16401980e90cda 0x10742408357007e 0x12bc328812308fa 0xf2019c3c30d0a) (w 0xc40228033038e 0xc00e848d005e 0xedc1c44031800e 0xfec47a878b001e)) (q (w 0x1234018802f07ba 0x7409180070006 0x87a001c0030f22 0x2e4c0ad816502ee) (w 0x3ac095813701ae 0x74c58a899a801f 0x4140ad847b011e 0xb5c49787ef1726))))) (q (q (q (q (w 0x534088401d86f2 0x70c00e81c903f6 0x4ac0d5800f04d2 0x2b5459c80f10422) (w 0x14842468571045e 0x1c00f803b00d2 0x22a2007c0eb0006 0x8a410980f1091a)) (q (w 0xc003801f0116 0x3dc004401d81d6 0x1c00f802f81fe 0x148200fc01d0006) (w 0xc00f807b091a 0x15e2007c01d001e 0x2e421c8291073e 0x1c5ea8b1902fa))) (q (q (w 0xc5c078814104f6 0x3c001852100a6 0x7f200ec0030ae2 0x81400fc2730076) (w 0x352018c00300a6 0x15c400140338bd6 0x4c01b80de807f 0xec003801d0062)) (q (w 0x42009c003001e 0x9ec08680d70386 0xc5c10280f10282 0x46003800300a6) (w 0x14c0ac81b10179 0x77c0a0401d8006 0x4400e81c3037a 0x3c009803f0006)))) (q (q (q (w 0x169c2da852c8023 0x10e420b80b11372 0x4e0ac8881000e 0xec10282730065) (w 0x122c05980130006 0x48c12f81928027 0xc01d80070026 0x1482009c00f0022)) (q (w 0x56400980050766 0x1600780110006 0x58c35580550765 0x4400282130282) (w 0x232002c003001e 0x1484009c5870cf2 0x1400780110006 0x1b4003403182fa))) (q (q (w 0x17ac001800f0076 0x50413981d70d1a 0x1a14002803b0262 0x84c2c186970786) (w 0x15c400780030062 0x60c10f40058006 0x58c0d781c302b6 0x148444083b30132)) (q (w 0x2340ac81550006 0x14842c3867902fa 0x3c0088003000a 0x1c6437481308023) (w 0x1401d803d0022 0x1482002c003000e 0xc5cf85030cce 0x140c08155001e)))))) (q (q (q (q (q (w 0x6d40e54011800e 0x14c13d8095017a 0x5640aa800f0006 0x4400281810202) (w 0x1e341ee86c48063 0x140c1cd89550f32 0x3442d6403f89c2 0x19ac01880a3007e)) (q (w 0x1c940be80e90b0e 0x5540078b030a7e 0x4400380050302 0x1d7a008c0030a42) (w 0x3c0204031809e 0x4600185210022 0x9ec2ad80530c99 0x1c07f8439122e))) (q (q (w 0x140c0800f0006 0xfc00e8012807f 0x14840be800f05e6 0x4e00180070022) (w 0xec01e80fd004d 0x440038013000a 0x7402e40118006 0x3c29080130022)) (q (w 0x17ac01840118006 0x4401d812b04e6 0x3c00185870cd6 0x2fc08d85e08027) (w 0x5dc5dd821e803b 0x35c0ad8165016e 0x44002801d0256 0x1484001824d001e)))) (q (q (q (w 0x1ac009401d8006 0x1c07f80f7006a 0x4e00180050076 0x7401d80430065) (w 0x9e0088003001e 0x9c02b804901bd 0x174001800500a6 0x16007801d0026)) (q (w 0x140eb86950d45 0x7400780030076 0x4aa002c0030a42 0xec002803d003e) (w 0x95400380030022 0xc2b88003000a 0x1c7c135809a8007 0x1e259872a800b))) (q (q (w 0x3e03e812d0265 0x1bf4211874b0b2d 0x3c147871f051a 0x1ca40038722801f) (w 0x1c94114813304e6 0x46077800780b2 0x4cc009c0cd1715 0x97c04e401d82aa)) (q (w 0x6a408c401f8246 0x10ec13f839f0126 0x9cc06a80e70006 0x48c11481330bda) (w 0xdc04e4027804a 0x4400e80270063 0x3e1148159001e 0x1dc1a9862b094d))))) (q (q (q (q (w 0x9ec00ec16d05b6 0x8a4001848f001e 0x32a007c00316aa 0x3c1d9817d00b2) (w 0x3bc013c22902b2 0x34053884c8067 0x9c01980cb03d6 0x3c0ac817d0766)) (q (w 0xff44cb40278452 0x3439587250966 0x4d428f8729014a 0xce09182290e46) (w 0xe40938c1d1099 0x1034065400d801a 0xcc006822902fa 0x1adc01380070022))) (q (q (w 0xc5aa800f0786 0x1c343c340078282 0xb6c03b81c51622 0x3ac001827b02da) (w 0x6fc0ad80c10e4a 0xf0c342800702aa 0x1314588400d8e3e 0x9ec16d887b001f)) (q (w 0x6c40df88410182 0x1c1c1df821b02ba 0x75c2c0860d001a 0x3ac001800702ce) (w 0x21ec0ab800e801b 0x7cc0b682db00ee 0x3e075800304f6 0xe4c1cb84150e61)))) (q (q (q (w 0x1cf44cb8899083a 0x1a5c39d87390e6e 0xf0c2c1800d0d6e 0x3ac02c800703ae) (w 0x461d980ca801b 0x164013c15902fa 0x32a019c0eb001a 0xcc01ac09f1102)) (q (w 0x564075817d001a 0xc5aa8059000e 0x304075802a801b 0xae0aa8007001e) (w 0x1c5416b878b0471 0x1f42c08625023a 0x1c0eb800d0056 0x59c0aa80468057))) (q (q (w 0x59c0aa801901d6 0xac008801981d6 0x1c0be80eb02b2 0x5f40158019006a) (w 0x46075800702b2 0xc200cc019000d 0x374152401f803e 0x56c00f836a8057)) (q (w 0x3ac0aa800f0182 0xd40758026801f 0x5f40088019001e 0x34003815901d6) (w 0x20fa006c00316aa 0x3e00681bf04f2 0x82438c861f0895 0x1e2c40f83dd0e2a))))))) (q (q (q (q (q (q (w 0x4603e8325029a 0x213200cc00f01dd 0x6ec0ad807302fe 0x64007813104f2) (w 0x2c03c401f801a 0x3400f81bb04ae 0x25c015400d8032 0x5e40f981c10122)) (q (w 0x48c006815702ee 0x2d54003800f0032 0x360e380078006 0x1dc253851906a5) (w 0xd4a007c16d05b6 0x170c43e8519093e 0x6c40d782ed061e 0x3ac24780eb0006))) (q (q (w 0x21cc1f74019800e 0x5540e1815b03a2 0x127c016401f84e6 0x7c1bc81b100b6) (w 0x9ec00681330032 0x70c0ad81eb001e 0x1c075848f0006 0x3c13d80c102aa)) (q (w 0x1c00181c302b6 0x66075848f02aa 0x4ca00fc0eb00e1 0x2ba013c00d0e5a) (w 0x14d41bf862900ce 0xe2c39585410e32 0xae1fa8a6f01a6 0x1c7a016c4b705b1)))) (q (q (q (w 0xb4412872903fe 0x30420e827b02da 0xc0e1815b10de 0x3ac2478155000e) (w 0x43684031804e 0x1c8c38e8b370e36 0xcec28240018e3e 0x4537802b023e)) (q (w 0x59c00681590212 0x5b401681c90402 0x30400f827b0e52 0x1c24781c302b6) (w 0xc401381550006 0xc409780eb0032 0xf41d54001801a 0x1c000800d838e))) (q (q (w 0x403a80068003 0x1bf421488828003 0x221438e872b0d2a 0x45aa40078e32) (w 0x10a433640018006 0x6637e871d0e56 0x3d407f801f8052 0x123c001801d04f6)) (q (w 0x9e00080e901d6 0x104c2cc814b16f1 0x1c7c20e82ff0dca 0x138c0308997099e) (w 0x1bf407780590e56 0x1ca439287230e36 0xf0c35b817d01fa 0x401385870cf2))))) (q (q (q (q (w 0x12bc328840b01d6 0x3ac00080e9004e 0x164012851e804f 0x9ec07f80f50032) (w 0x123c0748003003a 0x84002401981d6 0x102c07e81f70202 0x9c00c84af0ca2)) (q (w 0x16075800101d2 0x56c325812f038e 0x9ec0b6802d0386 0x55400180fd01fe) (w 0x3ac24780010302 0xb5427e4019800a 0xbcc1bc83210216 0xe5c1f18114803b))) (q (q (w 0x1ca438e86fd0e3e 0x6040ac80e9003a 0x640aa81c302b6 0x123c007827b01ea) (w 0x4001800501d6 0xc3424f8932803b 0x53406d820e8043 0x8446d847f0ac6)) (q (w 0x12c1f7402186f2 0x740e3802110e6 0x56c13d80f5011e 0xc0e481c3001e) (w 0x4080818102aa 0x6400280eb091e 0x40748106801f 0x34007801901d6)))) (q (q (q (w 0x160018b55000a 0x7943a784a306a9 0x3e111818d0316 0x245c9808f0021) (w 0x144039817702f2 0x239406b80b702b6 0x9cc394805904b6 0x12f401781f1001e)) (q (w 0x4600280010006 0x4e0d280130175 0x7d425081b700e6 0xbc0f8800f0022) (w 0x140008003097a 0x460178000801f 0x6636a81210e3d 0x169c2bc83c10649))) (q (q (w 0x104c23384d3029a 0x198400c84390486 0x8742538273018a 0x754072817702f6) (w 0x3f402c825b0482 0x9bc13a800101fe 0x6dc0118729002e 0x44001800502da)) (q (w 0x1ac43734019801e 0xc9438a8695047e 0x80407280150b3a 0x4c10e812b042e) (w 0x9bc00b87290032 0xc07e801104ea 0x8da008c0050002 0x6b2009c1c1172e)))))) (q (q (q (q (w 0x94c00ac18b0942 0x4c0f8801100f6 0xc0008005001e 0x9cc0f480068033) (w 0x3c00981f10022 0x7c400a80190002 0x4403d80050006 0x872003c001001e)) (q (w 0x3e02c813701ca 0x4aa009c42301dd 0x3124007801306e2 0xc008800704ea) (w 0x22003c0050002 0xe4438d400f897a 0x6dc011806f1622 0xf0c342800902da))) (q (q (w 0xc07f80f7001e 0x2600380050002 0x7c07a80f9001d 0x1400080e90006) (w 0x1c00481070012 0x1e032800101d2 0x6e40f781e90581 0x872004c123037e)) (q (w 0x30c00b80e50112 0x3d407c81f104fa 0x3e004800301fa 0x3c005c00b1099) (w 0x1c00280010012 0x21040e98a908013 0x26c00d871e801f 0x1c0918005001e)))) (q (q (w 0x2e0f8800a801f 0x2c44199817b0505 0x5b40db802300de 0xc004800f0016) (w 0x1c09180050002 0xc5aa8007001a 0xc2b780030aee 0x0)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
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
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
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
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h23 h31 h43 h55 h59 h61 h79 h88 h95 h97 h107 h119 h123 h125 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u24 := (R u88 Z1182 88)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u87 := (R (R (R Z3963 u15 15) u23 23) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u114 := (R (R Z3974 u15 15) u79 79)
  have good : Claims4 f s2452350 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u82 Z1322 82),(R Z2273 u107 107),Z3524⟩,⟨(R u88 Z396 88),Z1513,(R (R Z2486 u111 111) u128 128),Z3817⟩,⟨Z664,Z1866,(R Z2800 u114 114),Z3946⟩,⟨Z1043,Z2052,(R Z3092 u59 59),Z4135⟩⟩,⟨⟨(R u65 Z126 65),Z1394,Z2331,Z3617⟩,⟨Z455,Z1540,(R u123 Z2635 123),Z3847⟩,⟨Z723,(R Z1903 u97 97),Z2921,(R (R Z3975 u15 15) u79 79)⟩,⟨(R u82 Z1107 82),Z2109,Z3221,Z4164⟩⟩,⟨⟨(R u1 Z200 1),Z1426,Z2363,Z3719⟩,⟨Z541,(R (R Z1655 u95 95) u128 128),(R Z2696 u114 114),Z3880⟩,⟨Z818,(R Z1982 u55 55),Z2966,Z4055⟩,⟨(R u88 (R u87 Z1214 87) 88),(R u98 Z2163 98),(R u63 Z3270 63),(R u88 (R u87 Z1214 87) 88)⟩⟩,⟨⟨Z262,Z1478,(R u63 Z2396 63),Z3764⟩,⟨Z614,Z1799,Z2753,Z3916⟩,⟨Z937,Z2021,Z3010,Z4078⟩,⟨Z1251,(R u43 Z2228 43),Z3341,Z1251⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u82 Z1329 82),(R Z2300 u61 61),Z3574⟩,⟨(R u1 Z424 1),Z1520,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3828⟩,⟨Z671,(R Z1874 u33 33),Z2859,Z3955⟩,⟨(R u87 Z1053 87),Z2056,(R u123 Z3099 123),Z4139⟩⟩,⟨⟨(R u65 Z130 65),Z1401,Z2339,Z3632⟩,⟨Z489,Z1546,Z2647,Z3858⟩,⟨Z790,(R u34 Z1917 34),(R (R Z2935 u59 59) u61 61),(R (R Z3979 u15 15) u79 79)⟩,⟨(R u82 Z1119 82),Z2117,(R (R Z3225 u125 125) u128 128),(R u82 Z1119 82)⟩⟩,⟨⟨(R u1 Z211 1),Z1433,Z2368,Z3726⟩,⟨(R (R Z563 u79 79) u107 107),(R u98 Z1739 98),Z2710,Z3884⟩,⟨Z822,Z1988,Z2977,Z4061⟩,⟨(R u88 (R u87 Z1218 87) 88),(R u43 Z2174 43),(R u63 Z3274 63),(R u88 (R u87 Z1218 87) 88)⟩⟩,⟨⟨Z300,(R Z1494 u95 95),Z2450,Z3787⟩,⟨Z618,(R u34 Z1811 34),Z2767,Z3923⟩,⟨(R u87 Z960 87),Z2030,(R Z3016 u114 114),Z4109⟩,⟨Z1268,(R u43 Z2233 43),Z3445,Z1268⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1341,Z2320,Z3591⟩,⟨(R u65 Z440 65),Z1530,Z2594,Z3832⟩,⟨Z701,Z1881,(R (R Z2884 u24 24) u55 55),Z3959⟩,⟨(R u87 Z1065 87),Z2063,Z3177,Z4155⟩⟩,⟨⟨Z175,Z1407,Z2345,Z3641⟩,⟨(R Z506 u66 66),Z1606,Z2665,Z3864⟩,⟨Z794,(R u98 Z1937 98),Z2947,Z4040⟩,⟨(R u88 (R u87 Z1158 87) 88),(R u98 Z2145 98),(R Z3229 u128 128),(R u88 (R u87 Z1158 87) 88)⟩⟩,⟨⟨(R u65 Z231 65),Z1439,Z2374,Z3739⟩,⟨Z584,(R u43 Z1763 43),(R (R Z2726 u55 55) u61 61),(R (R Z3897 u15 15) u79 79)⟩,⟨(R Z828 u79 79),(R (R Z2008 u111 111) u119 119),(R Z2991 u50 50),Z4067⟩,⟨(R u88 Z1226 88),(R u43 Z2181 43),Z3325,(R u88 Z1226 88)⟩⟩,⟨⟨Z333,(R (R Z1499 u95 95) u125 125),Z2460,Z3800⟩,⟨Z628,(R u98 Z1828 98),(R Z2779 u50 50),Z3934⟩,⟨(R u18 Z972 18),Z2041,(R u127 (R u123 Z3051 123) 127),Z4113⟩,⟨Z1280,Z2261,Z3489,Z1280⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z1366 u31 31) u59 59),(R Z2327 u125 125),Z3613⟩,⟨(R u65 Z447 65),Z1535,(R (R Z2616 u55 55) u59 59),Z3839⟩,⟨Z719,Z1894,(R u88 Z2904 88),(R (R Z3966 u15 15) u79 79)⟩,⟨(R u18 Z1082 18),(R u43 Z2077 43),(R Z3199 u61 61),Z4160⟩⟩,⟨⟨Z187,Z1414,Z2358,Z3684⟩,⟨(R u43 Z522 43),(R (R Z1630 u24 24) u31 31),Z2680,Z3874⟩,⟨Z814,(R u98 Z1948 98),(R u123 Z2954 123),Z4046⟩,⟨(R u88 (R u87 Z1210 87) 88),(R u98 Z2154 98),(R u63 Z3266 63),(R u88 (R u87 Z1210 87) 88)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1469 u31 31) u61 61),(R u63 Z2385 63),Z3759⟩,⟨Z597,Z1782,(R (R Z2748 u119 119) u125 125),Z3909⟩,⟨(R u82 Z910 82),Z2014,Z3001,Z4074⟩,⟨Z1236,(R (R u43 Z2195 43) u59 59),Z3333,Z1236⟩⟩,⟨⟨(R Z348 u79 79),Z1503,Z2479,Z3806⟩,⟨Z652,(R u98 Z1839 98),Z2787,Z3938⟩,⟨(R u88 (R u82 Z1008 82) 88),Z2045,(R u123 (R Z3068 u107 107) 123),Z4129⟩,⟨(R u18 Z1297 18),Z2267,Z3496,(R u18 Z1297 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1323 82),Z2276,Z3525⟩,⟨(R u88 Z399 88),Z1515,(R Z2487 u128 128),Z3823⟩,⟨(R Z665 u79 79),Z1867,(R Z2802 u114 114),Z3949⟩,⟨(R (R Z1044 u17 17) u23 23),Z2053,(R Z3093 u59 59),Z4136⟩⟩,⟨⟨(R u65 Z127 65),Z1395,Z2332,Z3618⟩,⟨Z472,Z1541,Z2636,Z3848⟩,⟨Z777,(R u34 Z1910 34),Z2922,(R (R Z3976 u15 15) u79 79)⟩,⟨(R u82 Z1109 82),(R (R Z2112 u97 97) u107 107),Z3222,Z4165⟩⟩,⟨⟨(R u1 Z205 1),Z1428,Z2364,Z3721⟩,⟨Z546,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R Z2697 u114 114),Z3881⟩,⟨Z819,(R Z1983 u55 55),Z2968,Z4056⟩,⟨(R u88 (R u87 Z1215 87) 88),Z2166,(R u63 Z3271 63),(R u88 (R u87 Z1215 87) 88)⟩⟩,⟨⟨Z275,Z1479,(R u63 (R u43 Z2399 43) 63),Z3773⟩,⟨Z615,(R u34 Z1800 34),Z2755,Z3917⟩,⟨(R (R Z940 u17 17) u23 23),Z2025,(R Z3012 u114 114),Z4104⟩,⟨(R Z1256 u17 17),(R u43 Z2229 43),Z3410,(R Z1256 u17 17)⟩⟩⟩,⟨⟨⟨Z88,(R u82 Z1331 82),(R Z2302 u61 61),Z3575⟩,⟨Z429,Z1527,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3829⟩,⟨Z693,(R Z1875 u33 33),(R Z2880 u55 55),Z3956⟩,⟨Z1058,Z2057,(R u123 Z3105 123),Z4140⟩⟩,⟨⟨Z139,Z1402,Z2341,Z3633⟩,⟨Z497,Z1547,Z2652,Z3859⟩,⟨Z791,(R u34 Z1922 34),(R (R Z2938 u59 59) u61 61),(R (R Z3980 u15 15) u79 79)⟩,⟨(R u82 Z1120 82),(R u34 Z2125 34),(R (R Z3226 u125 125) u128 128),(R u82 Z1120 82)⟩⟩,⟨⟨(R u1 Z213 1),Z1436,Z2369,Z3733⟩,⟨(R (R Z564 u79 79) u107 107),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2721 u55 55) u61 61),Z3885⟩,⟨Z823,Z1997,Z2978,Z4062⟩,⟨(R u88 Z1222 88),(R u43 Z2175 43),Z3317,(R u88 Z1222 88)⟩⟩,⟨⟨Z307,(R (R Z1495 u95 95) u125 125),Z2456,Z3789⟩,⟨Z624,(R u34 Z1813 34),Z2768,Z3924⟩,⟨(R u87 Z961 87),Z2031,(R Z3017 u114 114),Z4110⟩,⟨Z1271,Z2242,Z3452,Z1271⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1343,(R (R Z2323 u111 111) u125 125),Z3593⟩,⟨(R u65 Z441 65),Z1532,Z2597,Z3833⟩,⟨Z703,Z1886,Z2897,Z3960⟩,⟨Z1069,Z2064,Z3194,Z4156⟩⟩,⟨⟨Z176,Z1410,Z2348,Z3661⟩,⟨(R Z510 u66 66),Z1618,(R Z2673 u50 50),Z3866⟩,⟨Z795,(R u98 Z1938 98),Z2948,Z4041⟩,⟨(R u88 (R u87 Z1161 87) 88),(R u98 Z2148 98),(R u63 Z3235 63),(R u88 (R u87 Z1161 87) 88)⟩⟩,⟨⟨(R u65 Z232 65),Z1440,Z2375,Z3741⟩,⟨Z588,(R u43 Z1766 43),Z2732,Z3903⟩,⟨(R u18 Z890 18),(R (R Z2009 u111 111) u119 119),Z2992,Z4069⟩,⟨(R u88 Z1228 88),(R u43 Z2183 43),Z3327,(R u88 Z1228 88)⟩⟩,⟨⟨(R u87 Z336 87),Z1500,Z2472,Z3801⟩,⟨(R Z639 u15 15),(R u98 Z1836 98),Z2781,Z3935⟩,⟨(R u18 Z974 18),Z2042,(R u127 (R u123 Z3055 123) 127),Z4124⟩,⟨(R Z1285 u81 81),Z2262,Z3491,(R Z1285 u81 81)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z1367 u31 31) u59 59),(R (R Z2328 u111 111) u125 125),Z3614⟩,⟨(R u65 Z449 65),Z1536,(R (R Z2619 u55 55) u59 59),Z3840⟩,⟨Z720,Z1898,(R (R Z2906 u119 119) u128 128),(R (R Z3969 u15 15) u79 79)⟩,⟨(R u18 Z1083 18),(R u43 Z2080 43),(R Z3200 u61 61),Z4161⟩⟩,⟨⟨(R Z190 u66 66),Z1421,Z2359,Z3686⟩,⟨(R u43 Z528 43),(R (R Z1631 u24 24) u31 31),Z2690,Z3875⟩,⟨Z815,(R u98 Z1950 98),Z2958,Z4048⟩,⟨(R u88 (R u87 Z1211 87) 88),(R u98 Z2157 98),(R u63 Z3267 63),(R u88 (R u87 Z1211 87) 88)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1470 u31 31) u61 61),(R u63 (R u43 Z2388 43) 63),Z3760⟩,⟨Z610,Z1791,(R Z2749 u119 119),Z3912⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2017,Z3003,Z4075⟩,⟨Z1239,(R (R u43 Z2196 43) u59 59),Z3335,Z1239⟩⟩,⟨⟨(R u88 Z387 88),Z1504,(R (R Z2482 u111 111) u128 128),Z3809⟩,⟨Z653,(R u98 Z1840 98),Z2788,Z3939⟩,⟨(R u88 (R u82 Z1009 82) 88),Z2046,Z3071,Z4130⟩,⟨(R u18 Z1303 18),Z2268,Z3500,(R u18 Z1303 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u82 Z1325 82),(R Z2297 u61 61),Z3561⟩,⟨Z401,Z1516,Z2488,Z3826⟩,⟨(R Z666 u79 79),Z1868,(R Z2804 u114 114),Z3951⟩,⟨(R (R Z1046 u17 17) u23 23),Z2054,(R Z3094 u59 59),Z4137⟩⟩,⟨⟨(R u65 Z128 65),Z1399,Z2333,Z3619⟩,⟨Z486,Z1542,(R u123 Z2640 123),Z3849⟩,⟨Z788,(R u34 Z1911 34),(R (R Z2933 u59 59) u61 61),(R (R Z3977 u15 15) u79 79)⟩,⟨(R u88 (R u82 Z1113 82) 88),(R (R Z2114 u97 97) u107 107),Z3223,Z4166⟩⟩,⟨⟨(R u1 Z206 1),Z1430,Z2365,Z3722⟩,⟨(R (R Z560 u79 79) u107 107),(R u98 Z1735 98),(R Z2699 u114 114),Z3882⟩,⟨Z820,(R Z1984 u55 55),Z2969,Z4059⟩,⟨(R u88 (R u87 Z1216 87) 88),(R u43 Z2171 43),(R u63 Z3272 63),(R u88 (R u87 Z1216 87) 88)⟩⟩,⟨⟨Z287,Z1481,Z2435,Z3784⟩,⟨Z616,(R u34 Z1801 34),Z2756,Z3918⟩,⟨(R u87 Z948 87),Z2027,(R Z3013 u114 114),Z4105⟩,⟨Z1262,(R u43 Z2230 43),Z3422,Z1262⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u82 Z1332 82),Z2307,Z3579⟩,⟨(R u65 Z434 65),Z1528,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3830⟩,⟨Z695,(R Z1877 u33 33),(R (R Z2881 u24 24) u55 55),Z3957⟩,⟨(R u87 Z1063 87),Z2059,Z3111,Z4153⟩⟩,⟨⟨Z158,Z1403,Z2343,Z3635⟩,⟨Z498,Z1551,Z2653,Z3860⟩,⟨Z792,(R u98 Z1932 98),(R u123 Z2941 123),Z4035⟩,⟨(R u82 Z1121 82),(R u34 Z2128 34),(R (R Z3227 u125 125) u128 128),(R u82 Z1121 82)⟩⟩,⟨⟨(R u65 Z225 65),Z1437,Z2370,Z3735⟩,⟨Z565,Z1746,(R (R Z2722 u55 55) u61 61),Z3886⟩,⟨(R Z824 u79 79),(R (R Z2005 u111 111) u119 119),(R Z2989 u50 50),Z4063⟩,⟨(R u88 Z1223 88),(R u43 Z2177 43),Z3319,(R u88 Z1223 88)⟩⟩,⟨⟨(R u87 Z329 87),(R (R Z1496 u95 95) u125 125),Z2458,Z3792⟩,⟨Z626,(R u98 Z1826 98),(R Z2776 u50 50),Z3925⟩,⟨(R u87 Z962 87),Z2039,(R u127 (R u123 Z3045 123) 127),Z4111⟩,⟨Z1273,Z2243,Z3458,Z1273⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z1363 u31 31) u59 59),(R (R Z2325 u111 111) u125 125),Z3595⟩,⟨(R u65 Z443 65),Z1533,Z2604,Z3835⟩,⟨Z716,Z1892,(R u88 Z2898 88),(R (R Z3964 u15 15) u79 79)⟩,⟨(R Z1074 u81 81),(R u43 Z2067 43),Z3195,Z4157⟩⟩,⟨⟨Z184,Z1412,Z2356,Z3670⟩,⟨Z512,(R (R Z1628 u24 24) u31 31),Z2678,Z3868⟩,⟨Z796,(R u98 Z1942 98),(R u123 Z2952 123),Z4044⟩,⟨(R u87 Z1167 87),(R u98 Z2151 98),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),(R u87 Z1167 87)⟩⟩,⟨⟨(R u65 Z233 65),Z1447,Z2377,Z3756⟩,⟨Z590,Z1778,Z2736,Z3906⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R Z2010 u111 111) u119 119),Z2997,Z4070⟩,⟨(R u88 Z1234 88),(R (R u43 Z2191 43) u59 59),Z3328,(R u88 Z1234 88)⟩⟩,⟨⟨(R u87 Z342 87),Z1501,Z2474,Z3803⟩,⟨Z650,(R u98 Z1837 98),Z2782,Z3936⟩,⟨(R u88 (R u82 Z997 82) 88),Z2043,(R u127 (R u123 Z3057 123) 127),Z4127⟩,⟨(R Z1286 u81 81),Z2265,Z3493,(R Z1286 u81 81)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u123 Z1371 123),Z2329,Z3615⟩,⟨(R u65 Z450 65),Z1538,(R (R Z2620 u55 55) u59 59),Z3841⟩,⟨Z721,(R Z1900 u97 97),Z2912,(R (R Z3971 u15 15) u79 79)⟩,⟨(R u18 Z1094 18),Z2096,(R Z3201 u61 61),Z4162⟩⟩,⟨⟨(R Z193 u66 66),Z1423,Z2361,Z3716⟩,⟨(R u43 Z532 43),(R u88 Z1646 88),Z2691,Z3876⟩,⟨Z816,Z1958,(R Z2963 u125 125),Z4049⟩,⟨(R u88 (R u87 Z1212 87) 88),(R u98 Z2160 98),(R u63 Z3268 63),(R u88 (R u87 Z1212 87) 88)⟩⟩,⟨⟨Z249,(R (R Z1471 u31 31) u61 61),(R u63 Z2390 63),Z3762⟩,⟨Z612,(R (R Z1793 u97 97) u107 107),(R (R Z2750 u119 119) u125 125),Z3914⟩,⟨Z917,Z2019,Z3004,Z4076⟩,⟨Z1247,Z2223,Z3337,Z1247⟩⟩,⟨⟨(R u88 Z391 88),Z1507,(R (R Z2484 u111 111) u128 128),Z3813⟩,⟨Z654,(R u98 Z1841 98),Z2793,(R (R Z3940 u15 15) u79 79)⟩,⟨Z1023,Z2047,Z3086,Z4131⟩,⟨(R u82 Z1316 82),Z2269,Z3505,(R u82 Z1316 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u82 Z1328 82),(R Z2299 u61 61),Z3572⟩,⟨Z406,Z1519,Z2499,Z3827⟩,⟨(R Z670 u79 79),Z1872,(R Z2805 u114 114),Z3952⟩,⟨(R u87 Z1051 87),Z2055,(R Z3096 u59 59),Z4138⟩⟩,⟨⟨(R u65 Z129 65),Z1400,Z2335,Z3620⟩,⟨Z488,Z1545,(R Z2643 u119 119),Z3854⟩,⟨Z789,(R u34 Z1916 34),(R (R Z2934 u59 59) u61 61),(R (R Z3978 u15 15) u79 79)⟩,⟨(R u88 (R u82 Z1115 82) 88),(R (R Z2116 u97 97) u107 107),(R (R Z3224 u125 125) u128 128),Z4167⟩⟩,⟨⟨(R u1 Z207 1),Z1432,Z2367,Z3724⟩,⟨(R (R Z561 u79 79) u107 107),(R u98 Z1736 98),Z2700,Z3883⟩,⟨Z821,Z1985,Z2972,Z4060⟩,⟨(R u88 (R u87 Z1217 87) 88),(R u43 Z2172 43),(R u63 Z3273 63),(R u88 (R u87 Z1217 87) 88)⟩⟩,⟨⟨(R Z296 u66 66),Z1490,Z2446,Z3786⟩,⟨Z617,(R u34 Z1802 34),Z2757,(R (R Z3919 u15 15) u79 79)⟩,⟨Z951,Z2028,(R Z3015 u114 114),Z4108⟩,⟨Z1267,(R u43 Z2231 43),Z3439,Z1267⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1337,Z2311,Z3589⟩,⟨(R u65 Z437 65),Z1529,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3831⟩,⟨Z700,Z1880,(R (R Z2883 u24 24) u55 55),Z3958⟩,⟨(R u87 Z1064 87),Z2060,(R Z3123 u128 128),Z4154⟩⟩,⟨⟨Z172,Z1404,Z2344,Z3639⟩,⟨Z504,Z1552,Z2664,Z3861⟩,⟨Z793,(R u98 Z1936 98),(R u123 Z2942 123),Z4038⟩,⟨(R u88 (R u87 Z1156 87) 88),(R u34 Z2134 34),(R Z3228 u125 125),(R u88 (R u87 Z1156 87) 88)⟩⟩,⟨⟨(R u65 Z227 65),Z1438,Z2371,Z3737⟩,⟨Z581,(R u43 Z1754 43),(R (R Z2724 u55 55) u61 61),Z3896⟩,⟨(R Z825 u79 79),(R Z2007 u119 119),(R Z2990 u50 50),Z4064⟩,⟨(R u88 Z1225 88),(R u43 Z2179 43),Z3321,(R u88 Z1225 88)⟩⟩,⟨⟨(R u87 Z332 87),(R (R Z1497 u95 95) u125 125),Z2459,Z3794⟩,⟨Z627,(R u98 Z1827 98),(R Z2778 u50 50),Z3931⟩,⟨(R Z967 u81 81),Z2040,(R u127 (R u123 Z3049 123) 127),Z4112⟩,⟨Z1274,Z2249,Z3488,Z1274⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z1364 u31 31) u59 59),(R (R Z2326 u111 111) u125 125),Z3596⟩,⟨(R u65 Z446 65),Z1534,(R (R Z2615 u55 55) u59 59),Z3837⟩,⟨Z718,Z1893,(R u88 Z2901 88),(R (R Z3965 u15 15) u79 79)⟩,⟨(R u18 Z1081 18),(R u43 Z2076 43),(R Z3198 u61 61),Z4159⟩⟩,⟨⟨Z185,Z1413,Z2357,Z3680⟩,⟨(R u43 Z516 43),(R Z1629 u31 31),Z2679,Z3873⟩,⟨Z797,(R u98 Z1943 98),(R u123 Z2953 123),Z4045⟩,⟨(R (R (R u87 Z1181 87) u95 95) u119 119),(R u98 Z2152 98),(R u63 Z3265 63),(R (R (R u87 Z1181 87) u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z237 65),Z1452,Z2380,Z3758⟩,⟨Z594,Z1779,(R (R Z2747 u119 119) u125 125),Z3908⟩,⟨(R u82 Z907 82),Z2011,Z2998,Z4073⟩,⟨Z1235,(R (R u43 Z2193 43) u59 59),Z3331,Z1235⟩⟩,⟨⟨(R u87 Z345 87),Z1502,Z2476,Z3805⟩,⟨Z651,(R u98 Z1838 98),Z2783,Z3937⟩,⟨(R u88 (R u82 Z1007 82) 88),Z2044,(R u127 (R u123 Z3062 123) 127),Z4128⟩,⟨Z1288,Z2266,Z3495,Z1288⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z1388 u95 95),Z2330,Z3616⟩,⟨(R u65 Z452 65),Z1539,(R u123 Z2628 123),Z3843⟩,⟨Z722,(R Z1901 u97 97),Z2920,(R (R Z3972 u15 15) u79 79)⟩,⟨(R u88 (R u82 Z1103 82) 88),Z2097,Z3220,Z4163⟩⟩,⟨⟨Z194,Z1425,Z2362,Z3718⟩,⟨(R Z533 u15 15),(R u88 Z1649 88),Z2692,Z3879⟩,⟨Z817,(R Z1979 u55 55),Z2965,Z4050⟩,⟨(R u88 (R u87 Z1213 87) 88),(R u98 Z2161 98),(R u63 Z3269 63),(R u88 (R u87 Z1213 87) 88)⟩⟩,⟨⟨Z261,(R (R Z1473 u31 31) u61 61),(R u63 (R u43 Z2394 43) 63),Z3763⟩,⟨Z613,(R (R Z1796 u97 97) u107 107),(R (R Z2752 u119 119) u125 125),Z3915⟩,⟨Z926,Z2020,Z3007,Z4077⟩,⟨Z1248,(R u43 Z2224 43),Z3339,Z1248⟩⟩,⟨⟨(R u88 Z395 88),Z1510,(R (R Z2485 u111 111) u128 128),Z3816⟩,⟨Z663,Z1852,Z2794,Z3945⟩,⟨Z1032,Z2051,Z3091,Z4132⟩,⟨(R u82 Z1319 82),(R Z2270 u107 107),Z3517,(R u82 Z1319 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
