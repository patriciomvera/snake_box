import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s2387273 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 85771570872336) (lf 90119) (lf 90119)) (lf 100616656707719) (lf 56630687883271) (lf 1630362445917274154)) (node (node (lf 385035) (lf 14362632278) (lf 385035) (lf 385035)) (lf 97318524510375) (lf 15906480269) (lf 136905573990584)) (node (node (lf 5838921751) (lf 15435874371) (lf 5838921751) (lf 5838921751)) (lf 12685058227) (lf 16443449557) (lf 3506479)) (node (lf 8117414157133615890572) (lf 3422904347) (lf 121510263619740) (lf 3473755))) (node (node (node (lf 581639) (lf 9664610320) (lf 581639) (lf 581639)) (lf 7046832169) (lf 1646665) (lf 62129722499121)) (node (node (lf 936845490254913676) (lf 100067235512366) (lf 936845490254913676) (lf 936845490254913676)) (lf 62126769446953) (lf 7583965263) (lf 1056881)) (node (node (lf 84628054252200188107210772) (lf 131955220676686) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 1396146124410372118) (lf 118211661586583) (lf 3359035)) (node (lf 532513) (lf 12953559213) (lf 125359560868002) (lf 3342691))) (node (node (node (lf 110511187435657) (lf 10201415704) (lf 110511187435657) (lf 110511187435657)) (lf 3154468875) (lf 15638012041) (lf 64329148555347)) (node (node (lf 10403111059) (lf 13087719478) (lf 10403111059) (lf 10403111059)) (lf 132504104607913) (lf 941365585509941392) (lf 3227913)) (node (node (lf 7969822190145161576596) (lf 933978) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 66524279136281) (lf 5973385241) (lf 3178821)) (node (lf 352291) (lf 106115490054320) (lf 1612345298024710182) (lf 3178861))) (node (node (node (lf 13624500363) (lf 126454307012636) (lf 13624500363) (lf 13624500363)) (lf 11879686315) (lf 1679437) (lf 1117027413064843444)) (node (node (lf 117110136348821) (lf 12885729344) (lf 117110136348821) (lf 117110136348821)) (lf 7717937171) (lf 963886882651390098) (lf 3522847)) (node (node (lf 10470252690) (lf 16107044970) (lf 10470252690) (lf 10470252690)) (lf 136901614297257) (lf 51133398278171) (lf 3244369)) (node (lf 1876141) (lf 1646787) (lf 108807751488355205353373736) (lf 3342709)))) (node (node (node (node (lf 1335431) (lf 100065222246416) (lf 1335431) (lf 1335431)) (lf 127005338427527) (lf 118211393167559) (lf 62129722712109)) (node (node (lf 647215) (lf 1335397) (lf 647215) (lf 647215)) (lf 11812593834) (lf 5436465227) (lf 2007277)) (node (node (lf 118207768879251) (lf 16107044931) (lf 118207768879251) (lf 118207768879251)) (lf 12416622741) (lf 1761367) (lf 3309875)) (node (lf 221207) (lf 172627352436762) (lf 6241787937) (lf 3244381))) (node (node (node (lf 11208302727) (lf 10939990040) (lf 11208302727) (lf 11208302727)) (lf 11342766217) (lf 5973352521) (lf 13577380161132188794928)) (node (node (lf 1812111379) (lf 113261375242286) (lf 1812111379) (lf 1812111379)) (lf 97318524526737) (lf 7583965257) (lf 3187075)) (node (node (lf 119307280507029) (lf 14362124374) (lf 119307280507029) (lf 119307280507029)) (lf 101167352135830) (lf 972895731106496662) (lf 3506491)) (node (lf 4362346525) (lf 1581121) (lf 893029) (lf 3506535))) (node (node (node (lf 106507) (lf 10469269532) (lf 106507) (lf 106507)) (lf 96218878664843) (lf 58829979623499) (lf 1666395641519816754)) (node (node (lf 14161240211) (lf 12214640694) (lf 14161240211) (lf 14161240211)) (lf 8855301943827497320616) (lf 63227757764691) (lf 3277077)) (node (node (lf 1269787) (lf 868453) (lf 1269787) (lf 1269787)) (lf 66524816023593) (lf 103972048106303450790821912) (lf 3293509)) (node (lf 1400995) (lf 1597507) (lf 1044962122311188646) (lf 3285391))) (node (node (node (lf 95118293049483) (lf 136349911810076) (lf 95118293049483) (lf 95118293049483)) (lf 11879686285) (lf 6241787981) (lf 66528305946681)) (node (node (lf 1237015) (lf 131954281152576) (lf 1237015) (lf 1237015)) (lf 100067571941522) (lf 6241820755) (lf 3260709)) (node (node (lf 51129237069845) (lf 136355548954736) (lf 51129237069845) (lf 51129237069845)) (lf 136901614280857) (lf 1558296054712647706) (lf 3342675)) (node (lf 30239724216359) (lf 1745097) (lf 136904835915977) (lf 3449251)))) (node (node (node (node (lf 1597579) (lf 113259361976336) (lf 1597579) (lf 1597579)) (lf 8486322021408760414342) (lf 118210990497927) (lf 16175177901)) (node (node (lf 97316510998665) (lf 868387) (lf 97316510998665) (lf 97316510998665)) (lf 35737416622125) (lf 114363102478534) (lf 1941693)) (node (node (lf 118209782145171) (lf 16643981379) (lf 118209782145171) (lf 118209782145171)) (lf 9002857885867424759956) (lf 47834326425623) (lf 3424567)) (node (lf 2214830097) (lf 4362575917) (lf 1585337443753328672) (lf 3375457))) (node (node (node (lf 13356032135) (lf 10201096216) (lf 13356032135) (lf 13356032135)) (lf 15637815465) (lf 14027399367) (lf 132507057660081)) (node (node (lf 5570224147) (lf 15369355310) (lf 5570224147) (lf 5570224147)) (lf 132503030849705) (lf 132505178595533) (lf 3293443)) (node (node (lf 119307280507017) (lf 131955757547606) (lf 119307280507017) (lf 119307280507017)) (lf 1515577) (lf 5973401685) (lf 3309885)) (node (lf 88521223381137) (lf 11806492703664571351088) (lf 1941733) (lf 3260777))) (node (node (node (lf 2885902347) (lf 105563585773596) (lf 2885902347) (lf 2885902347)) (lf 1417261) (lf 58829979607051) (lf 66528306159701)) (node (node (lf 46732801122323) (lf 131953610063926) (lf 46732801122323) (lf 46732801122323)) (lf 3691421747) (lf 50033618214931) (lf 3375385)) (node (node (lf 6107144219) (lf 933989) (lf 6107144219) (lf 6107144219)) (lf 94300641436780481642561560) (lf 119311441666201) (lf 3342663)) (node (lf 10773348927599370633250) (lf 811075) (lf 66528037642343) (lf 3506545))) (node (node (node (lf 112711552966797) (lf 12215148598) (lf 112711552966797) (lf 112711552966797)) (lf 15906218125) (lf 14027432139) (lf 13872528070710125068344)) (node (node (lf 3691192343) (lf 13826023502) (lf 3691192343) (lf 3691192343)) (lf 7852171315) (lf 5973385237) (lf 3211559)) (node (lf 121508719730843) (lf 136901614182553) (lf 6241869909) (lf 3473751)) (node (lf 56628540203047) (lf 1026937276964864194) (lf 8855486620552901755048) (lf 3359103)))) (node (node (node (node (lf 1105927) (lf 15369109520) (lf 1105927) (lf 1105927)) (lf 3825541159) (lf 127008023044231) (lf 1974385)) (node (node (lf 114910844690577) (lf 933923) (lf 114910844690577) (lf 114910844690577)) (lf 62126769446959) (lf 13893189830) (lf 3129472)) (node (node (lf 963870385950048390) (lf 13825253454) (lf 963870385950048390) (lf 963870385950048390)) (lf 31339772698647) (lf 1540278906820018198) (lf 3211577)) (node (lf 4362346521) (lf 11658630518499183001628) (lf 63229100089443) (lf 3514795))) (node (node (node (lf 92918464454791) (lf 10201284632) (lf 92918464454791) (lf 92918464454791)) (lf 8560118009301034123400) (lf 14564335817) (lf 1085497268139327664)) (node (node (lf 10134659219) (lf 11677876270) (lf 10134659219) (lf 10134659219)) (lf 106114751766673) (lf 132505178595473) (lf 3482023)) (node (node (lf 119309428072601) (lf 1876058) (lf 119309428072601) (lf 119309428072601)) (lf 35737953558553) (lf 5973401625) (lf 3473729)) (node (lf 88521156264080) (lf 106115557171377) (lf 57731273482279) (lf 3441003))) (node (node (node (lf 11476770955) (lf 117658213859356) (lf 11476770955) (lf 11476770955)) (lf 4094042157) (lf 113813212455051) (lf 13724918087123332661300)) (node (node (lf 117108257235091) (lf 13087801408) (lf 117108257235091) (lf 117108257235091)) (lf 63225475784723) (lf 102158438002440724053245970) (lf 3359007)) (node (node (lf 6107127819) (lf 15435907174) (lf 6107127819) (lf 6107127819)) (lf 106115288719529) (lf 1117012018962530504) (lf 3440975)) (node (lf 1417385) (lf 1859779) (lf 66527500754985) (lf 3178869))) (node (node (node (lf 139271) (lf 1597603) (lf 139271) (lf 139271)) (lf 3288719403) (lf 14832771277) (lf 136905641107641)) (node (node (lf 5838659603) (lf 1597530) (lf 5838659603) (lf 5838659603)) (lf 4094074901) (lf 14832804051) (lf 3359023)) (node (lf 8117288054694580748428) (lf 9150449853405299277976) (lf 6241755165) (lf 3211609)) (node (lf 88859811084653856798556166) (lf 56630687899719) (lf 59930565173291) (lf 3473791))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 9663963152) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 127005875314855) (lf 98530627489893313900199942) (lf 1630361895557480490)) (node (node (lf 647179) (lf 737315) (lf 647179) (lf 647179)) (lf 96768768688294) (lf 8707854109071898132620) (lf 1121530463204868280)) (node (node (lf 47832446984199) (lf 15436636262) (lf 47832446984199) (lf 47832446984199)) (lf 12148170901) (lf 14564368533) (lf 3522863)) (node (lf 2214813719) (lf 1414163271698956314) (lf 6241853521) (lf 3490139))) (node (node (node (lf 2617434119) (lf 136349106503696) (lf 2617434119) (lf 2617434119)) (lf 7046897705) (lf 5436416071) (lf 62129454063665)) (node (node (lf 936845490254913672) (lf 105564793733166) (lf 936845490254913672) (lf 936845490254913672)) (lf 62126769446929) (lf 5436465169) (lf 8657969217)) (node (node (lf 84628054252200188107210760) (lf 13825359950) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 101717107859607) (lf 118761685926086) (lf 3391803)) (node (lf 35736342732825) (lf 12953559197) (lf 1876069) (lf 3408231))) (node (node (node (lf 900812294115631238) (lf 131951596797976) (lf 900812294115631238) (lf 900812294115631238)) (lf 7181033515) (lf 8560262142083443769480) (lf 64329148424243)) (node (node (lf 12013723795) (lf 113261912113206) (lf 12013723795) (lf 12013723795)) (lf 132503030800529) (lf 1080978823225868432) (lf 3162383)) (node (node (lf 7969822186296669536392) (lf 16643981402) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 35737953542169) (lf 8120901705) (lf 3195205)) (node (lf 417827) (lf 106115490054304) (lf 128108608413863) (lf 3244397))) (node (node (node (lf 909820593553113227) (lf 10469851164) (lf 909820593553113227) (lf 909820593553113227)) (lf 12684992683) (lf 5436448843) (lf 2039929)) (node (node (lf 810733705035423890) (lf 15369502784) (lf 810733705035423890) (lf 810733705035423890)) (lf 92487031301390908245950482) (lf 116562394103954) (lf 3178789)) (node (node (lf 10470252682) (lf 933994) (lf 10470252682) (lf 10470252682)) (lf 136901614297241) (lf 51133398212635) (lf 3162451)) (node (lf 1876149) (lf 1679555) (lf 136905372803303) (lf 3252619)))) (node (node (node (node (lf 1597575) (lf 105562780467216) (lf 1597575) (lf 1597575)) (lf 127005875298439) (lf 127007486189767) (lf 13429720636300764741676)) (node (node (lf 9961593105863934033926) (lf 1876131) (lf 9961593105863934033926) (lf 9961593105863934033926)) (lf 11812593830) (lf 5436465223) (lf 2007261)) (node (node (lf 100615582834823) (lf 16107724912) (lf 100615582834823) (lf 100615582834823)) (lf 16443187381) (lf 48934106587207) (lf 3391797)) (node (lf 157232310468630) (lf 172626681348122) (lf 5973352481) (lf 3277149))) (node (node (node (lf 13355786375) (lf 95667712540696) (lf 13355786375) (lf 13355786375)) (lf 15637749927) (lf 7047094345) (lf 13577380161131920359472)) (node (node (lf 5570207763) (lf 117659421818926) (lf 5570207763) (lf 5570207763)) (lf 132503030849709) (lf 5436416017) (lf 3195139)) (node (node (lf 101715631349911) (lf 15369683030) (lf 101715631349911) (lf 101715631349911)) (lf 828762948696850582) (lf 118761685827734) (lf 3522875)) (node (lf 2214797329) (lf 35738222010417) (lf 958565) (lf 3539303))) (node (node (node (lf 221195) (lf 10940022812) (lf 221195) (lf 221195)) (lf 95669055742114) (lf 58829979639883) (lf 1666395641519685682)) (node (node (lf 14161436819) (lf 15369420854) (lf 14161436819) (lf 14161436819)) (lf 8855234388183685070992) (lf 63228026200147) (lf 3162391)) (node (node (lf 237595) (lf 1876074) (lf 237595) (lf 237595)) (lf 66524816023577) (lf 136903762043093) (lf 3342661)) (node (lf 1466531) (lf 581699) (lf 127558852591782) (lf 3375473))) (node (node (node (lf 112710479093899) (lf 11677319203) (lf 112710479093899) (lf 112710479093899)) (lf 15906250925) (lf 7315529805) (lf 66527500640313)) (node (node (lf 1677910035) (lf 12885835840) (lf 1677910035) (lf 1677910035)) (lf 1482805) (lf 7852433491) (lf 3309861)) (node (node (lf 85837127663781805736280084) (lf 16643981426) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 106115288604825) (lf 1558296054712582170) (lf 3359063)) (node (lf 56628003282983) (lf 1876169) (lf 136904835915945) (lf 3187075)))) (node (node (node (node (lf 1335443) (lf 117657408552976) (lf 1335443) (lf 1335443)) (lf 8486322024707295297670) (lf 127008023109831) (lf 132507057627309)) (node (node (lf 114908697043081) (lf 1335402) (lf 114908697043081) (lf 114908697043081)) (lf 35737416622121) (lf 114363102478534) (lf 1810621)) (node (node (lf 118209782145159) (lf 16644595832) (lf 118209782145159) (lf 118209782145159)) (lf 1499191) (lf 1540279456911474758) (lf 3473719)) (node (lf 4362346525) (lf 4362575901) (lf 1585337443753263136) (lf 3440993))) (node (node (node (lf 891803995751907463) (lf 13087473688) (lf 891803995751907463) (lf 891803995751907463)) (lf 12416524425) (lf 14564270279) (lf 132506789224625)) (node (node (lf 3422773267) (lf 126455514972206) (lf 3422773267) (lf 3422773267)) (lf 106114751783057) (lf 114912858316945) (lf 3326211)) (node (node (lf 119309428007063) (lf 14362230870) (lf 119309428007063) (lf 119309428007063)) (lf 35737953558581) (lf 66526426882133) (lf 3350935)) (node (lf 106113677893785) (lf 11806492703664571351072) (lf 2007269) (lf 3309929))) (node (node (node (lf 5033385995) (lf 10469531676) (lf 5033385995) (lf 5033385995)) (lf 3288703019) (lf 99739700883462732043010058) (lf 66528306159669)) (node (node (lf 10182981059645284720658) (lf 12214747190) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 63225610018867) (lf 63227757748243) (lf 3490073)) (node (node (lf 221203) (lf 1876082) (lf 221203) (lf 221203)) (lf 106115288719541) (lf 136903762043033) (lf 3162443)) (node (lf 1384611) (lf 1630403) (lf 62129454243913) (lf 3539313))) (node (node (node (lf 918828891648401546) (lf 12885426211) (lf 918828891648401546) (lf 918828891648401546)) (lf 8707709976289488486540) (lf 14832738507) (lf 13872528070709319761976)) (node (node (lf 5838675991) (lf 14362001475) (lf 5838675991) (lf 5838675991)) (lf 4094107701) (lf 7852499029) (lf 3309863)) (node (lf 121506840682637) (lf 7084382990303170461848) (lf 6241869901) (lf 3490135)) (node (lf 56628003266567) (lf 1630279) (lf 9150634525732254580904) (lf 3383707)))) (node (node (node (node (lf 73735) (lf 126453501706256) (lf 73735) (lf 73735)) (lf 7046766631) (lf 7896134315035445444742) (lf 70926084186217)) (node (node (lf 792721505079361672) (lf 1335410) (lf 792721505079361672) (lf 792721505079361672)) (lf 62125695688721) (lf 1712209) (lf 8658034801)) (node (node (lf 1253401) (lf 15369617486) (lf 1253401) (lf 1253401)) (lf 1396146674501828646) (lf 119311441748167) (lf 3277113)) (node (lf 270361) (lf 106115557138589) (lf 106993846205060452603936802) (lf 3539297))) (node (node (node (lf 92919001325703) (lf 10201374744) (lf 92919001325703) (lf 92919001325703)) (lf 1400875) (lf 15638077641) (lf 132506990543024)) (node (node (lf 10403094675) (lf 136351119769646) (lf 10403094675) (lf 10403094675)) (lf 132504104607917) (lf 132505178579089) (lf 3514795)) (node (node (lf 119309428007049) (lf 15435874394) (lf 119309428007049) (lf 119309428007049)) (lf 66524816023607) (lf 66526426882121) (lf 3506497)) (node (lf 105563922071704) (lf 106115557105825) (lf 1612345848116297798) (lf 3457387))) (node (node (node (lf 13624254603) (lf 10469720092) (lf 13624254603) (lf 13624254603)) (lf 3288702989) (lf 927853687049044106) (lf 16712114389)) (node (node (lf 99516339658901) (lf 113262583201856) (lf 99516339658901) (lf 99516339658901)) (lf 3691405331) (lf 102158438020455122562727954) (lf 3408159)) (node (node (lf 745499) (lf 131956831289446) (lf 745499) (lf 745499)) (lf 106115288719513) (lf 977398781112287384) (lf 3457359)) (node (lf 1482921) (lf 696393) (lf 66528037642281) (lf 3228021))) (node (node (node (lf 385041) (lf 13825064995) (lf 385041) (lf 385041)) (lf 3288719399) (lf 15906513101) (lf 136904835801273)) (node (node (lf 47832446984211) (lf 1876035) (lf 47832446984211) (lf 47832446984211)) (lf 7852236853) (lf 16443416787) (lf 3408175)) (node (lf 8117414157133615939732) (lf 4094058539) (lf 12839352759550854397980) (lf 3359067)) (node (lf 88859811120682653817520134) (lf 56630687948871) (lf 58830516477995) (lf 3506559))))) (node (node (node (node (node (lf 1138823) (lf 10939924496) (lf 1138823) (lf 1138823)) (lf 100617059360903) (lf 98531217785703672605851654) (lf 1941613)) (node (node (lf 385031) (lf 1335386) (lf 385031) (lf 385031)) (lf 96768768688294) (lf 1695823) (lf 136904768684216)) (node (node (lf 84023517546404981246148614) (lf 868419) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 16443154611) (lf 16443416725) (lf 3211569)) (node (lf 270363) (lf 172627352502314) (lf 6241853473) (lf 3539291))) (node (node (node (lf 4764917767) (lf 85772107743256) (lf 4764917767) (lf 4764917767)) (lf 11879653543) (lf 5973286983) (lf 13577380161132188991568)) (node (node (lf 7674638256168252833928) (lf 11677491246) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 91882494582086001678942224) (lf 7583965261) (lf 1056833)) (node (node (lf 84122774184073) (lf 136353267253326) (lf 84122774184073) (lf 84122774184073)) (lf 828762948696850582) (lf 972895731106496662) (lf 3440955)) (node (lf 2214830105) (lf 12685058205) (lf 827491) (lf 3424615))) (node (node (node (lf 900812294652502150) (lf 10201481240) (lf 900812294652502150) (lf 900812294652502150)) (lf 7181000715) (lf 1663051) (lf 63228563054643)) (node (node (lf 14161207443) (lf 117659958689846) (lf 14161207443) (lf 14161207443)) (lf 132504104607889) (lf 1728595) (lf 3244303)) (node (node (lf 7969822190145161576584) (lf 15435874405) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 66524816023605) (lf 5973286937) (lf 3227973)) (node (lf 811043) (lf 106115489988768) (lf 127558852821190) (lf 3309933))) (node (node (node (lf 86321394720907) (lf 131951865233436) (lf 86321394720907) (lf 86321394720907)) (lf 15906218155) (lf 6241755211) (lf 66528306077785)) (node (node (lf 954848893111279762) (lf 126456722931776) (lf 954848893111279762) (lf 954848893111279762)) (lf 100617462112403) (lf 1744981) (lf 3195173)) (node (node (lf 10403070090) (lf 16643981418) (lf 10403070090) (lf 10403070090)) (lf 106115288703129) (lf 50033349713947) (lf 3277139)) (node (lf 1026919682631073954) (lf 1745091) (lf 132506789404873) (lf 3375481)))) (node (node (node (node (lf 1204363) (lf 9664225296) (lf 1204363) (lf 1204363)) (lf 6715398561535624495238) (lf 113812943986823) (lf 13429734148748914294828)) (node (node (lf 1187857) (lf 15435874339) (lf 1187857) (lf 1187857)) (lf 11745444006) (lf 5302214727) (lf 2007229)) (node (node (lf 118207768879239) (lf 933955) (lf 118207768879239) (lf 118207768879239)) (lf 16443220149) (lf 48934106587159) (lf 3359031)) (node (lf 1318945) (lf 1548349) (lf 1585337443753328720) (lf 3293533))) (node (node (node (lf 11208417415) (lf 100065759117336) (lf 11208417415) (lf 11208417415)) (lf 12416589993) (lf 5436416009) (lf 132507057856721)) (node (node (lf 1812127763) (lf 11677679662) (lf 1812127763) (lf 1812127763)) (lf 106114751783081) (lf 7583965201) (lf 3227907)) (node (node (lf 119307817394327) (lf 126458199326806) (lf 119307817394327) (lf 119307817394327)) (lf 101167352037526) (lf 118211594469526) (lf 3178813)) (node (lf 4362346521) (lf 35738222010401) (lf 1876195) (lf 3178857))) (node (node (node (lf 352267) (lf 95667980976156) (lf 352267) (lf 352267)) (lf 94569476931722) (lf 50033081278475) (lf 1666395090623021106)) (node (node (lf 7748434236364146507923) (lf 126456051843126) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 8855301943827363070096) (lf 63227623530515) (lf 3211543)) (node (node (lf 6107144219) (lf 16107044965) (lf 6107144219) (lf 6107144219)) (lf 94298575369917379513745432) (lf 119311441764505) (lf 3162439)) (node (lf 1859747) (lf 614467) (lf 127008761233574) (lf 3457393))) (node (node (node (lf 95118293082253) (lf 11678277678) (lf 95118293082253) (lf 95118293082253)) (lf 12684992653) (lf 5436448781) (lf 13872528070710125199448)) (node (node (lf 30238247673875) (lf 136352327729216) (lf 30238247673875) (lf 30238247673875)) (lf 3825639475) (lf 6241853525) (lf 3326245)) (node (lf 85837127663781805736280076) (lf 136902151184553) (lf 1558295504352788506) (lf 3408215)) (node (lf 56628540153895) (lf 1745101) (lf 136905372803273) (lf 3219847)))) (node (node (node (node (lf 1597587) (lf 9664413712) (lf 1597587) (lf 1597587)) (lf 1384489) (lf 118211393151111) (lf 15906480301)) (node (node (lf 114910844559501) (lf 16107044899) (lf 114910844559501) (lf 114910844559501)) (lf 62125695688745) (lf 13960339658) (lf 16443613373)) (node (node (lf 819738705199775878) (lf 117661569302606) (lf 819738705199775878) (lf 819738705199775878)) (lf 31339772796967) (lf 1540279456911474710) (lf 3506487)) (node (lf 270365) (lf 4094074909) (lf 1585337443484827680) (lf 3473761))) (node (node (node (lf 9740205152083120300038) (lf 113259898847256) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 15637881001) (lf 15638012103) (lf 132506990739664)) (node (node (lf 5570256915) (lf 11677810734) (lf 5570256915) (lf 5570256915)) (lf 132504104607919) (lf 132505178595529) (lf 3350935)) (node (node (lf 101715094446217) (lf 136353804124246) (lf 101715094446217) (lf 101715094446217)) (lf 66524279136309) (lf 5973401673) (lf 3375425)) (node (lf 106113677893777) (lf 11806492703664571285536) (lf 1892455) (lf 3342697))) (node (node (node (lf 5033517067) (lf 13087506460) (lf 5033517067) (lf 5033517067)) (lf 4094009387) (lf 99740291179273090748661770) (lf 66528305913909)) (node (node (lf 10182981059645553156114) (lf 136351656640566) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 3557187603) (lf 63228026183699) (lf 3490077)) (node (node (lf 6107127827) (lf 16643981413) (lf 6107127827) (lf 6107127827)) (lf 101717107974297) (lf 136903762026649) (lf 3342667)) (node (lf 1417379) (lf 1663171) (lf 62129454243881) (lf 3391859))) (node (node (node (lf 918828892453707914) (lf 12886237248) (lf 918828892453707914) (lf 918828892453707914)) (lf 1433647) (lf 15906480331) (lf 136905641238745)) (node (node (lf 47832447000599) (lf 14362894422) (lf 47832447000599) (lf 47832447000599)) (lf 3825639445) (lf 6241820693) (lf 3244331)) (node (lf 103914386137229) (lf 9150449853405433594024) (lf 6241869853) (lf 3539287)) (node (lf 56628540137479) (lf 47834058006599) (lf 9150666052578913616040) (lf 3408255)))) (node (node (node (node (lf 188423) (lf 9664544784) (lf 188423) (lf 188423)) (lf 3825606697) (lf 8486430125394151096454) (lf 62129722695761)) (node (node (lf 936836693155217544) (lf 16643981347) (lf 936836693155217544) (lf 936836693155217544)) (lf 62126769446957) (lf 5436465229) (lf 1056889)) (node (node (lf 48932092846103) (lf 126457662455886) (lf 48932092846103) (lf 48932092846103)) (lf 1396146674501828630) (lf 119311441748119) (lf 3309881)) (node (lf 4362346513) (lf 12953559221) (lf 106994141352965631956762658) (lf 3162467))) (node (node (node (lf 110511187370119) (lf 15369175064) (lf 110511187370119) (lf 110511187370119)) (lf 3154485291) (lf 15638143177) (lf 132506722107568)) (node (node (lf 12013707411) (lf 105565330604086) (lf 12013707411) (lf 12013707411)) (lf 132503030833297) (lf 132505178546321) (lf 3547567)) (node (node (lf 6789122479188201341064) (lf 868442) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 31339772715033) (lf 66526426882073) (lf 3522881)) (node (lf 105563922038928) (lf 106115288670369) (lf 1612345848116297766) (lf 3506539))) (node (node (node (lf 11476885643) (lf 10469810204) (lf 11476885643) (lf 11476885643)) (lf 7315267629) (lf 112163810721930) (lf 16712114357)) (node (node (lf 117108525703317) (lf 117660629778496) (lf 117108525703317) (lf 117108525703317)) (lf 7717969971) (lf 118211795902611) (lf 3440927)) (node (node (lf 6107127827) (lf 15435972710) (lf 6107127827) (lf 6107127827)) (lf 136902151184567) (lf 1117012018828214424) (lf 3490127)) (node (lf 1876137) (lf 696397) (lf 108807456308923179341512744) (lf 3277173))) (node (node (node (lf 647185) (lf 13825761358) (lf 647185) (lf 647185)) (lf 3154468903) (lf 14027432077) (lf 136905574121688)) (node (node (lf 3691175943) (lf 1597541) (lf 3691175943) (lf 3691175943)) (lf 93091568025198314593337364) (lf 14295916693) (lf 3440943)) (node (lf 8117414157133615939724) (lf 4094058523) (lf 14832803997) (lf 3391835)) (node (lf 100617059377319) (lf 47834057990151) (lf 1630362445917470794) (lf 3539327))))) (node (node (node (node (node (lf 1204359) (lf 95667175669776) (lf 1204359) (lf 1204359)) (lf 127005875364007) (lf 98531217821732469624815622) (lf 62129722712141)) (node (node (lf 647175) (lf 1876003) (lf 647175) (lf 647175)) (lf 96768768688294) (lf 44535523139655) (lf 1121530463204868280)) (node (node (lf 100615582834835) (lf 1597546) (lf 100615582834835) (lf 100615582834835)) (lf 12685090997) (lf 9003002018649834406036) (lf 3162419)) (node (lf 270359) (lf 172627352502298) (lf 8657805393) (lf 3195229))) (node (node (node (lf 4765048839) (lf 10200834072) (lf 4765048839) (lf 4765048839)) (lf 12416524455) (lf 7047028807) (lf 13577380161132188991536)) (node (node (lf 1204243) (lf 13087653934) (lf 1204243) (lf 1204243)) (lf 106114751783085) (lf 5436448785) (lf 3162371)) (node (node (lf 101715094462613) (lf 14362034262) (lf 101715094462613) (lf 101715094462613)) (lf 101167352135846) (lf 118761685926038) (lf 3473723)) (node (lf 2214830097) (lf 12684992669) (lf 860261) (lf 3457383))) (node (node (node (lf 1138699) (lf 136349643374616) (lf 1138699) (lf 1138699)) (lf 90068884478223274941366282) (lf 50033081294923) (lf 1666395641519816786)) (node (node (lf 12013756563) (lf 12214550582) (lf 12013756563) (lf 12013756563)) (lf 7084346957107568115856) (lf 50033618231379) (lf 3227925)) (node (node (lf 7969822190145161560200) (lf 15436914790) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 35737953443865) (lf 8120901657) (lf 3260741)) (node (lf 1368227) (lf 106115221553312) (lf 127558852821158) (lf 3342701))) (node (node (node (lf 112709673787531) (lf 10469916700) (lf 112709673787531) (lf 112709673787531)) (lf 12685025453) (lf 7315497035) (lf 66528306077753)) (node (node (lf 954862087250813074) (lf 12885770304) (lf 954862087250813074) (lf 954862087250813074)) (lf 98968060313746) (lf 5973385299) (lf 3227941)) (node (node (lf 1286173) (lf 16107061360) (lf 1286173) (lf 1286173)) (lf 136902151184565) (lf 1558296054712647754) (lf 3293523)) (node (lf 1368103) (lf 1679561) (lf 132506789404841) (lf 3424633)))) (node (node (node (node (lf 1335435) (lf 13087408144) (lf 1335435) (lf 1335435)) (lf 8486285992611741450374) (lf 127008023060679) (lf 16175177933)) (node (node (lf 5436219409) (lf 15436374118) (lf 5436219409) (lf 5436219409)) (lf 1450033) (lf 1504246261309063238) (lf 1941725)) (node (node (lf 118209782161559) (lf 1597554) (lf 118209782161559) (lf 118209782161559)) (lf 16443154581) (lf 48934106488855) (lf 3408183)) (node (lf 2214830105) (lf 4362575925) (lf 1585317652275527712) (lf 3318163))) (node (node (node (lf 13355901063) (lf 105563317338136) (lf 13355901063) (lf 13355901063)) (lf 11879653513) (lf 7047159881) (lf 132507057856689)) (node (node (lf 3422740499) (lf 11677769774) (lf 3422740499) (lf 3422740499)) (lf 97318524493969) (lf 101553901283135817486237712) (lf 3260675)) (node (node (lf 101715094462601) (lf 14362165334) (lf 101715094462601) (lf 101715094462601)) (lf 100617260679318) (lf 1777753) (lf 3277117)) (node (lf 4362346513) (lf 35738221944865) (lf 1908965) (lf 3211625))) (node (node (node (lf 614411) (lf 100066027552796) (lf 614411) (lf 614411)) (lf 95668988559498) (lf 58829174300683) (lf 2007157)) (node (node (lf 1220629) (lf 12214681654) (lf 1220629) (lf 1220629)) (lf 1466419) (lf 63228026216531) (lf 3277079)) (node (node (lf 1946378259) (lf 16108003440) (lf 1946378259) (lf 1946378259)) (lf 94300641405253634983526424) (lf 136903762043081) (lf 3211591)) (node (lf 434217) (lf 680003) (lf 1908841) (lf 3482023))) (node (node (node (lf 112710479126669) (lf 12214255651) (lf 112710479126669) (lf 112710479126669)) (lf 15906349229) (lf 7315628109) (lf 13872528070710125199416)) (node (node (lf 1677910023) (lf 13825065027) (lf 1677910023) (lf 1677910023)) (lf 4094074931) (lf 7852466261) (lf 3162407)) (node (lf 103914386186389) (lf 136902151184537) (lf 1810525) (lf 3424599)) (node (lf 30239724199943) (lf 1876181) (lf 136905372803241) (lf 3416479)))) (node (node (node (node (lf 873787397950750854) (lf 9664503824) (lf 873787397950750854) (lf 873787397950750854)) (lf 3288670247) (lf 127007486173319) (lf 1080994217999302828)) (node (node (lf 114910844559497) (lf 16107462768) (lf 114910844559497) (lf 114910844559497)) (lf 35737416622097) (lf 13960339654) (lf 134156258083004)) (node (node (lf 963853893275631750) (lf 13825163342) (lf 963853893275631750) (lf 963853893275631750)) (lf 31339772796951) (lf 1540279456911376406) (lf 3522871)) (node (lf 2214797329) (lf 4094009373) (lf 1859683) (lf 3490145))) (node (node (node (lf 84122371432583) (lf 117657945423896) (lf 84122371432583) (lf 84122371432583)) (lf 15637749897) (lf 13490512009) (lf 132506990739632)) (node (node (lf 5570453523) (lf 131953073193006) (lf 5570453523) (lf 5570453523)) (lf 132503030849681) (lf 114912858284177) (lf 3449251)) (node (node (lf 119307280490633) (lf 827482) (lf 119307280490633) (lf 119307280490633)) (lf 35737953558569) (lf 8120901719) (lf 3440961)) (node (lf 106113677861009) (lf 11806492703664302850080) (lf 57731273482311) (lf 3391851))) (node (node (node (lf 10403029131) (lf 113260167282716) (lf 10403029131) (lf 10403029131)) (lf 7315234859) (lf 99740291233316286277107722) (lf 13724904574675183108148)) (node (node (lf 86321931657363) (lf 12885450816) (lf 86321931657363) (lf 86321931657363)) (lf 7717953587) (lf 102157552558725185994768402) (lf 3522845)) (node (node (lf 221195) (lf 16644874360) (lf 221195) (lf 221195)) (lf 136901614297269) (lf 136903761928345) (lf 3408207)) (node (lf 1482915) (lf 1728707) (lf 66527500755017) (lf 3424627))) (node (node (node (lf 139275) (lf 1335363) (lf 139275) (lf 139275)) (lf 26941189349415) (lf 13758980237) (lf 136905641238713)) (node (node (lf 3691175955) (lf 737347) (lf 3691175955) (lf 3691175955)) (lf 7852204085) (lf 14564368595) (lf 3309867)) (node (lf 6936696433977169445004) (lf 9150418326558640242840) (lf 6241820701) (lf 3178841)) (node (lf 88858040197222780681601030) (lf 56630151028807) (lf 59930565173323) (lf 3441023)))) (node (node (node (node (lf 319495) (lf 131951059927056) (lf 319495) (lf 319495)) (lf 3288670217) (lf 8486466154191170060422) (lf 62129722695729)) (node (node (lf 936845489248239752) (lf 16644333688) (lf 936845489248239752) (lf 936845489248239752)) (lf 35737416572945) (lf 5436465225) (lf 8658034753)) (node (node (lf 48932092846101) (lf 13825294414) (lf 48932092846101) (lf 48932092846101)) (lf 1396146674501730326) (lf 119311441649815) (lf 3326265)) (node (lf 270353) (lf 106115557073053) (lf 106994141370980030466244642) (lf 3309923))) (node (node (node (lf 92919001391241) (lf 126454038577176) (lf 92919001391241) (lf 92919001391241)) (lf 7181017131) (lf 14564270217) (lf 1085497268139327664)) (node (node (lf 14161191059) (lf 12214362166) (lf 14161191059) (lf 14161191059)) (lf 106114751733905) (lf 1080978823360118984) (lf 3383707)) (node (node (lf 7969714099905612644488) (lf 16107044954) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 66524279136297) (lf 8120901717) (lf 3547567)) (node (lf 319523) (lf 869298094524989600) (lf 1612345848116068390) (lf 3539307))) (node (node (node (lf 13624369291) (lf 15369207836) (lf 13624369291) (lf 13624369291)) (lf 7315365933) (lf 113263322349706) (lf 16443416757)) (node (node (lf 117110136316053) (lf 12885639232) (lf 117110136316053) (lf 117110136316053)) (lf 63225610002451) (lf 117661972979906) (lf 3490079)) (node (node (lf 6107127819) (lf 136354877866086) (lf 6107127819) (lf 6107127819)) (lf 101717107875993) (lf 51133398278219) (lf 3178833)) (node (lf 1482925) (lf 11953940565911115726914) (lf 108807751456828358694338600) (lf 3309941))) (node (node (node (lf 5301985297) (lf 14362001443) (lf 5301985297) (lf 5301985297)) (lf 1360113478899417126) (lf 15906611405) (lf 136905574121656)) (node (node (lf 5838659591) (lf 1876163) (lf 5838659591) (lf 5838659591)) (lf 12416622771) (lf 14832836821) (lf 3457327)) (node (lf 8117414155484147122316) (lf 4093992987) (lf 14832738461) (lf 3440987)) (node (lf 127005338443943) (lf 56630151012359) (lf 1630362445917470762) (lf 83572547584016))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x228a4b6c5a90c15 0x202a4b7c29b0546 0x25be4b788070532 0x24944b8c4a1091d) (w 0xf442dd497392d2 0x7142de49758796 0x10e41f84977837e 0x1264218849492f3)) (q (w 0x25f603d881a92f7 0x1bf236cc7f30db1 0x20fa37ec7a50fd2 0x1fcc39a497f8a8e) (w 0x25a42a388429303 0x26160ad818a9307 0x1cf24c3c9430342 0x26261db873d8d7a))) (q (q (w 0x1f9a4bfc97f12bd 0x1cde39b898b8fd2 0xfc24c6c3b70cde 0x1fcc37c498f8aa2) (w 0x1f9c3f487928df3 0x16523f3c6710b2a 0x174433649918342 0x26560ad893a9327)) (q (w 0x1a624cbc6d90f21 0x1f9235fc6bf0fe2 0x1fcc3c849998fe6 0x26763f987f09337) (w 0x16544cfc6990f22 0x1c863f987209343 0x268e4ad84ad1035 0x7443a4878f0dd5)))) (q (q (q (w 0x1ae43d349a587be 0x1f924d4c5c1134f 0x26ae34c899d933a 0x266438649ad9326) (w 0x26be1f984989333 0x17d24d8c3310651 0x11c44bc49b38456 0x125a4dbc497136b)) (q (w 0x1fcc3e549b988e2 0x26ee34c862b0fe2 0x26f625984b707e1 0x1f0a4dfc6bd0dc1) (w 0xf7c30587450fc6 0x27060f8827e8c17 0xeda4e1c49b092d 0x15d443249c58532))) (q (q (w 0x1fec34c49c7927e 0x1a6435e87fc9393 0x2612370c6e11397 0x273e0d089cd8202) (w 0x125a4e8c39310c9 0x275628989d387e6 0x275e1d9839310b5 0xcba4ecc0e90651)) (q (w 0x14aa4edc5c103ce 0x26dc24c49dd821a 0x256c10188d0936f 0x2786335862a93bf) (w 0x1e443e583b70b2a 0x104c49d49e38e6a 0x1fac38349e5924e 0x1c1e0e882e30dc6))))) (q (q (q (q (w 0x17ca4f3c33b0635 0x18da4f4c4350b86 0x1124f5c63d08f6 0x10e429549ed8052) (w 0x103c10749ef8862 0x12c41f849f18062 0xa224f9c431083a 0x1c8439a49f58556)) (q (w 0x1b1e3f186c693ef 0x178c4fcc2070b8d 0x23a445188bd11ca 0x154c34249fb91da) (w 0x23d4440801693fb 0x28061af813c93ff 0x1cec501c7990f2d 0x1d6e3e7875a940b))) (q (q (w 0x1d72503c2c1078d 0x1adc388475d8f32 0x1c464cb85928d6f 0x1e443bdc7f30ef5) (w 0x1c8e3f787229413 0x5a505c6a511bd 0x5a442c8f9110a 0x1ba243ac8d910ea)) (q (w 0x34c0e886c90f92 0x1b26209849081a7 0x1c5a3fbc7f70d31 0x15344c749cb9396) (w 0x283635c86fe931f 0x5860b1800d02c1 0x58e1f8888b002d 0x1c52445c7f30e19)))) (q (q (q (w 0x1fa43b74a0f8d76 0x1daa508c6dd0edf 0x1adc36e476b8fe6 0x284e06081188fe7) (w 0x21c64608871002d 0x1bfc50ac7cf0ff1 0x1af438146ff8d32 0x285e3b787588e07)) (q (w 0xe8450cc2a70789 0x231419d89349437 0x81c1974a1d91ba 0x28863b58790943f) (w 0x1a0235dc6bb0dbd 0x1fb437246df8aa6 0xca2511c1d10e32 0x22040f24a2586c6))) (q (q (w 0x1d041ef48819256 0x74435a86ec944f 0x1bb650283b48d6b 0x28a60e381cb065d) (w 0x28ae1e983d70a59 0xa2a516c2b50781 0x28c615a8a2f840e 0x1db4519c7ef0ef9)) (q (w 0x28de2098496946b 0x23b251cc409092d 0x235251dc6a50d3a 0xaec1e24a3d8d3a) (w 0x107a520c3a1147f 0x81c1464a4387a6 0x125420f8061148b 0x133c49d441f892e)))))) (q (q (q (q (q (w 0x1fc2524c95d148f 0x260634c83b51302 0x219a525c39310c1 0x133c4754a4d8726) (w 0xf642e64a4f91be 0x17442df4a5187a6 0x2554511834e94a7 0x21b445380169447)) (q (w 0x28ac514801694ab 0x23c443e80169453 0x295e34e895e90fb 0x5fa52cc9f30c79) (w 0x149a52dc57f074e 0x83a52ec54d09ba 0x10ec2f9420f838e 0xb9a52fc63b0c6e))) (q (q (w 0xab41454a61860a 0x52c4304a6383fa 0x1fee3cc87fa94cb 0x299e350869d12d1) (w 0x29a62d785b30cfd 0x29ae1f583ef0ab1 0x29b621c843d0c79 0x126421c84710985)) (q (w 0x1ae43e64a6f892e 0x22ac29b88ba94e3 0xfa41f684c294e7 0x29de14b83b694eb) (w 0x1f5a53cc28f0515 0x29f63928a7b8fd2 0xb1a53fc415092d 0xf5c29242c7845a)))) (q (q (q (w 0x7c449d4a8187a6 0x1fbc3874a83918e 0x110e11a8442950b 0xeca4d7c445135d) (w 0x1fac3534a878e6a 0x74400186e31513 0x2a3632886709517 0x239a547c7ef0fa9)) (q (w 0xa548c9650676 0x290a353c6a90d4e 0xbc24b46a98862 0x2a56506827e9527) (w 0x1aa624c86a90929 0x1bea54bc2610499 0xcec4234a998fde 0x27dc1c44a9b8672))) (q (q (w 0x2a7e12188ba953b 0x2a86450833b1145 0x1caa551c4b507e1 0x7c42e046bd8d7a) (w 0x2a9635c87128e57 0x18aa553c33b076d 0x1ce214dc4ad0536 0x8ec14646b98d72)) (q (w 0x1ae43e64aa983ce 0x1744256862a8d73 0x2aae16e864c8f9b 0x1982556c6650c8d) (w 0x4242924aaf8a02 0x1f52292c015131e 0x1f3c3dd47d59532 0xa22558c7271533))))) (q (q (q (q (w 0xa22559c26304ce 0x2a943d34ab5844a 0x2ade16e8386954b 0x1eda55cc2430c01) (w 0x2aee38787b78fde 0x125a55ec2bf0135 0x18c430b4abf896a 0x2b0e2cc86029583)) (q (w 0x1f5e3eb87e90f71 0x180a562c6470bfa 0x1af41c247d78fae 0x2b26147863c958f) (w 0x1d043b1c7eb0ec5 0x2b362e785ba9597 0x18a23a9c7eb0ea5 0xa5c40f4acf851e))) (q (q (w 0xca2568c96f116e 0xd044764ad3859e 0x1e963f487a495ab 0x14b23f4c4130931) (w 0xfc256bc02d0062 0x27bc2938ad989fe 0x1741444adb88f2 0xb4018852a95bb)) (q (w 0x18ec11885f295bf 0x10542964ae18c6a 0x2a16542877c95c7 0xfc2572c2cf065d) (w 0x14f43384ae789f2 0x23942cc88e68a7b 0x2bae02f849495d3 0x17c2576c5cf0d09)))) (q (q (q (w 0x2bbe33e8681046a 0x1802578c64f0cdd 0x10cc24b4af39532 0xca4113820e95eb) (w 0x20a400b4af7865e 0xc1c1e248299066 0x2a243a04833878e 0x2a2a3a0c3df0006)) (q (w 0x5da544c2d105b6 0x5a034c069073e 0x173c33f41d383a6 0xf1c13383c295f3) (w 0x249c0a8885895f7 0x2bfe219841a95fb 0x1652376c6ed0b21 0x17c24c4b01895a))) (q (q (w 0x1f463cc87d09607 0x1a024eec98f13b9 0x2022582c67d046a 0xa22583c8a100f6) (w 0x265c2c84b098566 0x3cc0c54b0b8316 0x2c3e1728328961b 0x19c2588c7ef0db5)) (q (w 0x16424cec699133a 0x28cc3fa4b13933e 0x2c5e34c8567162b 0xb742b48a850639) (w 0x11343a04a85899e 0x10c42e54447888e 0xe04326444d8876 0x193c3364b198c06))))))) (q (q (q (q (q (q (w 0x2c7616086369637 0x2c7e01584370089 0x178c31e42338466 0x145c51085949643) (w 0x2c960d983c29647 0x26143becb110ef9 0x1d02588c15b0ad6 0x18f2593c4d1098e)) (q (w 0x19cc1478b298b9e 0x1e02595c34b076e 0x180c2b387bb0f9e 0x9240f247bb8896) (w 0x82610481ff002e 0x62a3e7c9970b29 0x104c2964b2d8296 0x2ad655a828c965f))) (q (q (w 0x15b4598c4450929 0x15a450485909667 0x1acc3998754966b 0x1e5a59bc00308aa) (w 0x272c18e47978fa2 0x283e50787728fa3 0xc7259cc6e10315 0x2cee0c587f38fe6)) (q (w 0x62a59ec2c51145 0x128431247cf8f9e 0x80c2f385c6967f 0x2d0e24f85949683) (w 0x2c4a5a2c2bf078d 0x8941074b478ade 0x2d2e1d183c29693 0x1dca5a6c19b1055)))) (q (q (q (w 0x145c3fdc6990ff6 0x2d463708984969f 0xf7a3fac7f50d31 0xe8c592474b8e96) (w 0x2d560808b4e96a7 0x16ec34c8a150f4d 0x20aa3d3c8b70ba2 0x266c3864a15821e)) (q (w 0x2d5e316867c8e1b 0x2c8e07a81ad1645 0x1fc63f8899b0b19 0x1ff23b9c7990ee5) (w 0x1a641c5899b8d7a 0x1c5e39f871696b3 0x149a5adcb2b1145 0x12425aec523005e))) (q (q (w 0x6b45894b5f8936 0x2d8e1b1868096c3 0xf025b2c4951151 0x1c5c1904b678582) (w 0x2d7420e852296d3 0xc4017832c96d7 0x2dbe1b0868496db 0xc9c194802d041d)) (q (w 0x2dce3d285ba96e3 0x62a5bac17b1099 0xf144514b778202 0x16ea5bcc18d0342) (w 0x3141944b7b8ba2 0x171c113868496fb 0x80c2e34b7f8bd6 0xf7a5c1c5eb1703))))) (q (q (q (q (w 0xc420d47458e8a 0x17325c2c5c50b8e 0x26cc2e64b87882e 0x178c33e49b38b8a) (w 0x5c0848b4c9713 0xe2a436c8a710da 0x6bc4034b8b82b6 0x2e3e11585f0971b)) (q (w 0x15725c8c15b0ad5 0x2e4e291852d021e 0x182a3a4c74907bd 0x1fe434c4b9584ba) (w 0x170410d85e08ff3 0x1fc434c4b978b76 0x2b2e56583de8fe3 0x1a623c1c7990f05))) (q (q (w 0x40418e499b9336 0x2e6e4d688b69733 0x22ca3d3c7a71165 0x270c2c64b9b9736) (w 0x266e4cd8386973b 0x228c550834b1429 0x267e4cf8592942b 0x15a25cfc38d0781)) (q (w 0xf0258ac699162a 0xfec2474ba1846a 0x2e961fd89709747 0x18d25d3c4130a45) (w 0xce41db4ba98bc6 0x2eb61ae86809757 0xb9a4f6c22913d9 0x71c10642e78396)))) (q (q (q (w 0x84e0e38212841b 0x1982270c3d709c1 0x7342d046618b66 0x106e1e9841a8b43) (w 0x92a271c3d709c5 0x724126424b8392 0x137e1eb84de849b 0xba2108c1c70421)) (q (w 0x16bc4f442e98396 0x10761e9841c93d3 0x1172127c1c9049d 0x16c430b445d87aa) (w 0x116e1ea845a8c2f 0x26d222fc3d508bd 0x16bc2f849b587aa 0x17d62d785f48be3))) (q (q (w 0x29822f9c5af0be5 0xea45684a618396 0x2abe2d98aae95a3 0x2bfa54bc1c9152d) (w 0x7041234aff87a6 0x27c60e389f0848f 0x17724c9c69b1325 0x16ac32b45dd8b4e)) (q (w 0x264635289908caf 0x115a203c3cb080d 0xf3422a4457879a 0x114e1e6845288ab) (w 0x17822efc5a70bbd 0x16ac32c45e18b4e 0xb8e0e182e28cb3 0x18320fbc1bf03ed)))))) (q (q (q (q (q (w 0xf3c26d460d8b52 0x135e1e784d689b7 0x7ea26cc3cf09b1 0x6fc0fc41fb837e) (w 0x10161e5840483f3 0x1672201c3cb0805 0x7142cd459d838a 0x167e0e2859e8b37)) (q (w 0x296a52ec10914b9 0x16c45604a5b80e2 0x27ce1e989f29583 0x1c1a580c6a11601) (w 0x227451147078386 0x2b6e5158ada9447 0x2cda104c1c90411 0x4420f4b37879a))) (q (q (w 0x111e1e68446883f 0x2c9a376c6a50dd9 0xf4c52c4b27879e 0x2c8e29c8b2294b3) (w 0xa4f1c69f13c5 0x1acc00146b18d62 0x1aae35580028d67 0xa356c6ad0005)) (q (w 0x1b8c0e840038d5e 0x1b8e37281d08d5f 0x742372c6e703a1 0x1bac0e846e78dd2) (w 0xbf638582fc83a3 0xf7a374c74307bd 0x1ff434c43df8e8e 0xbf63f782fc8d33)))) (q (q (q (w 0x1b52369c7990da5 0x1cfc36b46d58f32 0x1bae3f5879c8daf 0x1b0a385c7eb0e99) (w 0x1fac36546c38fd6 0x1bbe3f586ee8d97 0x1aaa39fc7ed0f0d 0x1fb437146ab8fda)) (q (w 0x1ba63f686e88dc7 0x1f6a360c7e30d81 0x1f8c35647438fc6 0x1b963f186e48d5b) (w 0x1ec23a2c7e30e89 0x1f2400147478f92 0x1b9e3e486e68007 0x1d9a1efc7c907bd))) (q (q (w 0x1e3c3c6474d8f1e 0x1ac63c786b08ecf 0x1c7a3a4c78f0e91 0x1ccc359471f8e66) (w 0x71e0e380168d67 0x5a0ebc1d7002d 0x72400b41cd839a 0x72e0e580168393)) (q (w 0x5a0eac1d5002d 0x222400b473390ee 0x1e3644780168f0f 0x5a3c7c89b002d) (w 0x212c00b4799912e 0x1ec644f80168f3b 0x5a3e4c893002d 0x240f24017900a))))) (q (q (q (q (w 0x3e00781e48013 0x792009c01303c9 0xf442ce41e590f2 0x166e1e8859a8b3b) (w 0x16722cfc3d10b3d 0x16942cd459d8b4a 0x167e2d2859e8b37 0x27a22d0c5ad0b41)) (q (w 0xf640e647db8456 0xf261e48732839b 0x792399c8fd0f0d 0x11ec56041e591fe) (w 0x1e36481878c8f0f 0x1e623c7c90f0f1d 0x21543ce47999216 0x1ec648987b08f3b))) (q (q (w 0x5a3e4c9070f91 0x1420f4017901e 0x15b40c48518883f 0x1fdc3f1ca330ede) (w 0x112c5d147eb8fea 0x1fbe51987568fdb 0x1ff600780090395 0x2c5a402c3930765)) (q (w 0x11fc31d480f8896 0x21561e188a29097 0x21de2eb85d91349 0x21e600380c515ed) (w 0x2dda444c6bf0e69 0x183c570488f829a 0x225e54c87f89127 0xf1244dc0f90d65)))) (q (q (q (w 0x11cc24a489f873e 0x27a606284e091ff 0x1ad2560c20b0659 0x22241db4b178442) (w 0x2ebe39a83b49747 0x1cde1db87370ce5 0x3c009800914a9 0xdac1b282bb1763)) (q (w 0x2ece45883c3078a 0x2825dac14d1619 0xb3c4d84bb7851e 0x2e7e1988b9e9773) (w 0xc9a5ddc10f0a4d 0x10642964bbd844a 0x2f0626a8446977f 0x123a3f7c7ef0acd))) (q (q (w 0xcc41e14bc387e6 0x2f1e3c187a8978b 0x22c41b3836d1761 0x2f2e44483b29793) (w 0x145e6ca43092d 0x2f4624a845d179f 0x2cea567c605159d 0x3a459c4bd385ba)) (q (w 0x157c5e1852297ab 0x3d428a4bd7898a 0x2f6e16789d897b3 0x1eca5eec64f0c8d) (w 0x3e42234bdf8e92 0x1b8c3d785dc97c3 0x17f454c877097c7 0x112c1fd85990a26)))))))) (q (q (q (q (q (q (q (w 0x274c28b4be5899e 0xa3c3154be78ede 0x2fa61988667078e 0xf1c1e182670595) (w 0x1f945f4867297d7 0x2fa63f2866d0f96 0x10125f6c14902f5 0x149a5f7c6b30ea2)) (q (w 0xb743e84bf1898a 0xedc35c862a97e7 0x2fd61ae86848d73 0x1dfa43cc0cb10f1) (w 0xd6c5924bf794f6 0x5f405d80e697f3 0x173c31a40e78302 0x12ec5c683b497f7))) (q (q (w 0x2e3631b8635051e 0x2ff62fe82570c19 0x22c45d84bff8c06 0x30060d486ec9763) (w 0x1aca565cacb09b1 0x15b40288c03815a 0x1d2c602c44b0c02 0x159c1fa83fd0ae6)) (q (w 0x28cc3db85130a2a 0x112c3fb87f50ede 0x183c1f888b509ca 0x22bc45888a70c0a) (w 0x101a603c86b114a 0x30264b884078042 0x1772605c4a10fe1 0x30364ce866d0446)))) (q (q (q (w 0x1fdc4c585990c82 0x1d143d787c317fe 0x112c40784cb0dd2 0x17f2607c7f50f6e) (w 0x181445a844b0b32 0x8435987509823 0x25c460484d50096 0xfc2609c5670ad6)) (q (w 0x164a60ac57d0afe 0x28cc501856b030a 0x305e22587f51392 0x30244b885b70c49) (w 0x1edc3ae87cb0bfa 0x16de3fa89c90d7e 0x1f1a60cc2370289 0x133c6034c1b8d6a))) (q (q (w 0x307658c856c980f 0x307426584d50e81 0x18943018607048a 0x22cc2e8859907ee) (w 0x25c41f980211366 0x22bc45888b70942 0x112c45d886b114a 0x28cc2258b90983f)) (q (w 0x1d3c2034c218fea 0x150c2c186e9091e 0x171c112863c880f 0x2ec424785e70936) (w 0x141c29180e107e6 0x13f45f6856c9847 0x29cc6034bed898a 0x21345f68c231156))))) (q (q (q (q (w 0xfc44598c210aea 0x1a3c30786111822 0x112c45886890d22 0x1d743fc8a71183e) (w 0x1fd451987b71392 0x229c2d087f714f6 0x30725f6c8b9116a 0x160c2038bd70b32)) (q (w 0x14242b885730896 0x173c50a867297af 0x18ec31a8807058a 0xfcc247849b0946) (w 0x15b2603c5270a46 0x301c2628c2382b6 0x112c45288af17ae 0x28cc3fb898b14f6))) (q (q (w 0x27243ae87f50f6e 0x301e45688b91842 0x22ac610c4cf1845 0x307c5f68c06984b) (w 0x27243ae87f914e2 0x229c2d08a7b0f6e 0x1fdc3fa8a33184a 0x22e445a844b1176)) (q (w 0x5445ba4bed915a 0xd2c42a4b758292 0x15b4320899d0662 0x263c281882b16ea) (w 0x1a3c30785fd07e2 0x22c445386050d22 0x1fd43db8a33116a 0x303a320c52f1172)))) (q (q (q (w 0x21562c6849f093a 0xd2c5bac1ad0765 0x20ac1c683a31146 0x301e280854d0d2e) (w 0x6042e7847d0c69 0x193c557830f0cda 0x2b82607c52f0d2e 0x2e342ca85e70936)) (q (w 0xe944518bb10342 0x303c1c683a70746 0x15d44268c0707e2 0x14bc32088550ade) (w 0x307c30c8c2517da 0x1edc3ae8a0314e2 0x1cf453d898b1466 0x1fdc3fa89c90ff2))) (q (q (w 0x22d42d0844b0d32 0x22bc45888a71172 0x22b445488bb114a 0x278a5c6c4850c83) (w 0x6cc0d888a312de 0x15d42a3884d1056 0x25be0c685930b2a 0xfcc5f6c4c50a45)) (q (w 0x128460b88b4981f 0x1acc26a8c1c983f 0x16643018c1d809a 0x112c4b8840707fe) (w 0x1d744358537116a 0x1edc3fb8a7b0f06 0x22bc2b9874b0fea 0x25bc5c68421114a)))))) (q (q (q (q (q (w 0x128435f89c91406 0x101e60f85711176 0x194c612c21703a1 0x16644c985bd0c56) (w 0x16dc60486090ba2 0x1fdc4c587a50942 0x300a2dbc7f914e2 0x133c28a856d0096)) (q (w 0x112c4b880210b6e 0x1d2c3a78407116a 0x15cc2b886e90e92 0x25bc5c68421183e) (w 0x1d743b987831406 0x22bc25089c90d7e 0x101e45d886b114a 0x14ac29180c509c5))) (q (q (w 0x6845d988a28b6f 0x2e362f285c492df 0x21c3594bb3881e 0x21ac45281591807) (w 0x27243c1844b0ad6 0x12743a5880f09aa 0x150c29f88b5182e 0x302645d88a5115e)) (q (w 0x280c60488551169 0x22ec45288af1392 0x43c1064855880e 0xf1260bc02d1813) (w 0x309e1d18c1f858a 0x6944518807109a 0x6ae0c681ad0356 0x29ec3db8bd71169)))) (q (q (q (w 0x1fdc3fa875d0f06 0x22ec45288af1392 0x2f5e539852f10aa 0x6c40da8b5b1055) (w 0x165424d84a3100e 0x22cc5d98641031a 0x12144538c110b42 0x2d6e45d89c91406)) (q (w 0x6845d9c3a31145 0x16da4b7c18d12de 0xfa42a88635086a 0x128c40381b10c82) (w 0x12144b785950936 0x18ec5958b3c92df 0x126c2518807167b 0x25bc41581ab0b2a))) (q (q (w 0x22ec4e48a0316b6 0x181460288b492df 0x17125adc86b114a 0x20aa602c5e50b42) (w 0x128c40381b1167a 0x19040c685950936 0x22cc3a58b5b180a 0xfec1fe83f307ea)) (q (w 0x22ac26785150a26 0x1cf44c587b712de 0x1fd43b987831406 0x229c4e486990fee) (w 0x22ec24288a5115e 0x15d442685710ae6 0x2f5c20388b710aa 0x101e20785c487fb))))) (q (q (q (q (w 0x18d2320c3651761 0x201a42ac4350862 0x10ec31b496f833e 0x1d343cf4b3d8c76) (w 0x18f25adc59d09b2 0x6844514bd7858a 0xff61fe88b8980b 0x19b433982f70cad)) (q (w 0x30a6087852a9823 0x30ae59280f31055 0x30b62348465091d 0x123c027801d0d65) (w 0xff61fe88ac985f 0x136a618c34903a1 0x136e28985170162 0x1d2222dc47508b5))) (q (q (w 0x6d41e24c33893e 0x1d143c4857a986b 0x30ae1d18c2a8f13 0x192432380b709ad) (w 0x30de1cd800e816f 0x6d461cc2c5078d 0x123c02784569877 0x30f623b809c88af)) (q (w 0x21b6436810d1699 0x62a5a6c113177d 0x11bc5ca4bbf81d2 0x2e562e886250c56) (w 0x16ec61fc3f30a55 0x11bc23285fc9883 0x311635a87b49887 0x311e2e684350b8d)))) (q (q (q (w 0x30025fdcbfb0b75 0x10642954c018726 0x1c46388818a8833 0x2956086810914a9) (w 0x111a066c0d70199 0xfec2894c4981fe 0xfa421885b69897 0xfa420785b6989b)) (q (w 0x31460748bf0989f 0xeca629c6b50fc1 0x193c33f4c558662 0x1b9437a824698af) (w 0x3166170864a8deb 0xf0262dcbdf0bbd 0xc41064c5d86ba 0xb9a62fc5c70b8a))) (q (q (w 0x3186197832d05fe 0x103e207854f0a55 0x318e198852f0d01 0x26d2632c331076d) (w 0x3e428c49b589ee 0x17b41f84c6789a6 0x153c2a583f098d3 0x31b62f485c498d7)) (q (w 0x1062203c5e9080d 0x10cc5c244198226 0x1cf46324c6f8b8a 0x155c2aa83f098cb) (w 0x13fc23c897898e3 0x31ce1b7868492f3 0x10bc62dc22118b5 0xcb263ac6250c52))))))) (q (q (q (q (q (q (w 0x43c342852b0b86 0x19741ab867e98ef 0x31ee274874a98f3 0x20c04386b30ea9) (w 0x115e1fd8c6708ae 0x31f63fb8a7b0c8d 0x25c263fc5cf0b89 0x13142b2852307e6)) (q (w 0x14a626285289903 0x2dba641cb7f1761 0xfc0a24c858bd6 0x322600e8518990f) (w 0x1aca645c4450ad9 0x15b43a5804b02ba 0xfd601084cf07ea 0x32361d283a71761))) (q (q (w 0x323434b865b0b6d 0x15d442683f51156 0x2294457856f0ae2 0xfd61f988b910d6) (w 0x302c26784251825 0x181430383f5101e 0x22dc25089710c4a 0x22942da85e30bd6)) (q (w 0x173c22583fd10d6 0x1e0c3ae86bf0f96 0x22e445688b51392 0x15c460e874a9827) (w 0x21ac45288af0ae6 0xfdc5c88c1d8c06 0x22cc2cc85bb07fe 0x1e9453d87b71826)))) (q (q (q (w 0x27243fb87f50f06 0x22b445a844b1172 0x32042b34c138b9e 0x18446414c818ad6) (w 0x18942138c5a9907 0x22dc25089710c52 0x229445786051906 0x2f0a62dc5b50cc6)) (q (w 0x2f0e31a85c50936 0xfcc1fa82270b91 0x316c5e188b712e2 0x15cc33e86850cba) (w 0x2dd445143f58ae2 0x22841b1835d1056 0xcc4324837b05ba 0x180c33e86850c9e))) (q (q (w 0x1edc1fa88b30b32 0x1f2c3ae878314f6 0x27243fb87f50e6a 0x229c2d088b90d7e) (w 0xff445688b50896 0x2f0c45b43f59826 0x118462d8c810b93 0x132c4558c4f07e2)) (q (w 0x1f2c3ae8783099e 0x22c435f89c9101e 0x112c45385a11172 0x196c1fa88ad116a) (w 0xff4609867d0cba 0x193c1c086489787 0x1edc2b586030cfa 0x1fdc3fa878314f6))))) (q (q (q (q (w 0x2f0c45985991392 0x22e41fe8c1307ea 0xfd645688b50896 0x2725e0c4cb1781) (w 0x323434b4bc3831a 0x15d4302884d1827 0x128460586250ade 0x17ac35f88b70f96)) (q (w 0x22b42e786750bc6 0x316e1fe83f50a5e 0x2ec44b886150b91 0x31e42e28b8307e6) (w 0xff445888a718d6 0x27243ae8c5b07ea 0xfd42428c6e8b93 0x320645385a118b6))) (q (q (w 0x123c45b849b0c79 0x317c1f9822512e2 0x32042e485c50b8e 0x229c2d089c90eba) (w 0x112c45a45c998b6 0x22da2e4c8ad0b92 0x6ae2c88c0b0356 0x6aa62dc4cf1895)) (q (w 0x154c41586bf0f22 0x27243b98c5b1156 0x22b429785c91166 0x6ae1fe83f51172) (w 0x112c1ff83f71839 0x7c60e43f58b32 0xfd424785c1093e 0x22d422585990356)))) (q (q (q (w 0x1e0c3d28a7b0f6e 0x27243fb87f50eba 0x22e445685c91166 0xfd63fd8c5a8357) (w 0x317a1fec49b0c75 0xaf431f45c996fe 0x3206078818a8ff7 0x26a560c10b1581)) (q (w 0x1dbc4ea4c8380da 0x8c42f849d58efe 0x60e0c18568991b 0x323e3b987830a2a) (w 0x17125b2c1ab16c9 0x66c5894c918826 0x324e29785531056 0x133c4e48c8f1625))) (q (q (w 0x22e464988ab191f 0x16ea649c8ad0a5e 0xfcc4598c958b32 0x326624886c9192f) (w 0x148a64ac3f31929 0x325e2628ba7192e 0xa9615286e30e09 0x159a382c65b15dd)) (q (w 0x325e64c8445192e 0x1d2c5d882510d69 0x22dc45085d306c2 0x1a2431a82d705ba) (w 0x173c43588a5115e 0x86c26584610cba 0x1704323864907e2 0x16dc2cc83f30812)))))) (q (q (q (q (q (w 0x3244327865b1166 0x325c2e7867d0d0a 0x22c445388b50b42 0x27243c181ab1152) (w 0x22e43fb8a7b0f4a 0x1c161f487048437 0x152264cc4450931 0x100c272870b0eee)) (q (w 0x9c1f984250b6e 0x301264dc5bd0b76 0x305c2e64c0598e6 0x104c64885eb0a56) (w 0x326e2848c9a982f 0x166464d85cf1809 0x22d42d08c171166 0x20ac33188b9114e))) (q (q (w 0x16342c988a90336 0x1afc3fb87910f4a 0x324c0d5821b0936 0x289c3a984548437) (w 0x173c20085ba980b 0x193c059867d0d4e 0x305e2cc86470c9a 0x191c32682f10cb1)) (q (w 0x12d432d83f085e3 0x31d445b84b11712 0x305c45982f10bee 0xf7c3ee8b650936) (w 0x229c45a8449144e 0x21ac45288af1162 0x14d433181ab1152 0x1e9435f87cb0a62)))) (q (q (q (w 0x111464787f714f6 0x1e0c2b3856900a6 0x14e45c84cf1392 0x2d960d8806d02ed) (w 0x324c10d80531155 0x86e29c8bd880a7 0x172634283630b91 0x1aca029c0531159)) (q (w 0x1934450804705be 0x1314087886d0ea2 0x9c291852b0806 0x16ec2de83f3084a) (w 0xb7e455886b114a 0x1a1a3a8c04b1515 0x1e5c314486d8c9e 0x6ac51b88a897b3))) (q (q (w 0x144c0128404982f 0x10242db4c758a2a 0x29544154c8f87d2 0x295629785470a56) (w 0x301c50a81b9078d 0x2e9c5978979131e 0x131419888b1114e 0x19cc24c84450ace)) (q (w 0x1e4c39e877b1316 0x22ec2c6879b0f22 0x18b424d88ad0b9e 0x12c41f884b90c66) (w 0x10ec02984131366 0x22a42d08c91182e 0x285645388b10356 0x14ac41580051811))))) (q (q (q (q (w 0x2956297854714aa 0x32442e6822b142a 0x168402988bb0826 0x28560d588a9114e) (w 0x133c22289d50acd 0x22b40d588a9092a 0x144c4d7856693ab 0x16343c8876b0ef6)) (q (w 0x22b426789d50936 0x22e445581ab1152 0x26be0298a1514e6 0x1ba4013874f0805) (w 0x12a425286510b7a 0x22dc3d38b9b0ba2 0x22cc0d588a5115e 0x17f24eac7f70f4a))) (q (q (w 0x2b8450ac6051662 0x301e45884970812 0x6ac454858d13aa 0x1edc35f87910b32) (w 0x142445d88b30fea 0x22dc2e88c9693ab 0x27243c181ab1152 0x22e445987f70f4a)) (q (w 0x2754603852f115a 0x1edc2cc81ab1152 0x22e445d88b30fea 0x22dc25c896e93ab) (w 0x151c41582df0ba2 0x126c2c685930a5e 0x6ac454850913aa 0x1e9435f87910b32)))) (q (q (q (w 0x22ec45987f714f6 0x94c2ff42df9172 0x8640e886090c4e 0x194c33985bd0e92) (w 0x174425484a50ca2 0x229445788b71736 0x1f943e5859910d6 0x1edc3fb87a50d7e)) (q (w 0x1d024b7c8b30fea 0x17f42ff846300aa 0x173c2eb86350c0a 0x16ec26484d30046) (w 0xfcc2e085130a2e 0x163424d896f173a 0x22bc16f88ab14e6 0x6ac454886b114a))) (q (q (w 0x1dcc35f87910b32 0x1edc3fb87a51392 0x22d445d88b30fea 0x1ba43a742df9172) (w 0x14c4d782de93ab 0xe841ce8bb080a7 0xa7415086b485bf 0x17640f685bc935f)) (q (w 0x2e7617687069737 0xf0a603c1b50785 0x11cc56c4c0986ba 0x324e0888526982f) (w 0x1b2464bc4750c69 0x2a8a64dc4b10bc6 0x8b431e4aa38962 0xf9c1f68558993b))))))))) (q (q (q (q (q (q (q (q (w 0x2b9e2398ae6993f 0xf0c15f82b90c81 0x66c415818d16f2 0x684451819f100e) (w 0x2de63a487de8c83 0x328631287970b29 0x2952651c5e31921 0x104c64885cd0bce)) (q (w 0x180a52acca31176 0x82c5c34ca3848a 0x32964e18594970f 0x3292653c417092d) (w 0x6ac45486bf0f22 0x32a627b84e2994b 0x6ac45484131949 0x3045974ca59156))) (q (q (w 0x9c2dd4cab8192 0x17f460e861d0b7a 0x16644b782f10abe 0x1edc4e487831166) (w 0x1fdc3d287f5151e 0x22dc25487490fbe 0x15cc2b888a5115e 0x1e442ca88b500a6)) (q (w 0x285431a496f8d7e 0x125c1f985bb0b9e 0x1edc3d285950936 0x1afc3fa87f70f22) (w 0x22cc4b788b50b32 0x22a445688b9194a 0xc8c340496f8356 0x8ac016820d142b)))) (q (q (q (w 0x16dc29584fb1366 0x313c2e685c514aa 0x14bc4588413174e 0x15845df852694ab) (w 0x19f43278647098a 0x1e9c2dd88bb0b9e 0x1aec2cc852f00a6 0x1e943fa8a8f1392)) (q (w 0xbc23d3c8b30fee 0x9c2de85d117da 0x1d2438587df0806 0x1e9c1f98425144e) (w 0x15cc45288af116e 0x6ac45580530ae2 0x1fd454785990a5e 0x1e9e45987f70f4a))) (q (q (w 0x196c5828b571825 0x158c03c8c1c97db 0x22ec2a1852b177e 0x12d440383f117da) (w 0x229c24b84b90962 0x15d4426856f1162 0x22d42cc852f115a 0x191c2af8bfe8ac7)) (q (w 0x1ecc3e28b970cca 0xfcc2dd842f0e92 0x1e943d386190ac6 0x1aec3c187b7151e) (w 0x16644e487f50fee 0x22d42d08a551166 0x22bc45388ab12de 0x15cc0d588a9114a))))) (q (q (q (q (w 0x14c45688b90ae2 0x171421e89b28ac7 0x289c3858c748f4f 0x1dcc2ca84a912df) (w 0x22dc35f89c90f22 0x29560d588a5115e 0x9ac5d88c790419 0x126c31e8635044a)) (q (w 0x144c3b787930b2a 0x17142e383f3082e 0x56c59944178bc6 0xfcc289876d1466) (w 0x22e445684cf092e 0x1db60d588a90ac6 0x1714101862d1825 0x193c6158aa10b9a))) (q (q (w 0x109c339866d0662 0x1454289896f07e6 0x1e443c9876b1316 0x2294457849b0b2a) (w 0x22a420b88bb0b6a 0x6ac2da8a550eda 0x21342b885730ade 0x158c26780530aea)) (q (w 0x229c2d088ad1172 0x307422886b28357 0x941fc80af0e96 0x2a3c28a85130c9a) (w 0x1fd43b987830f6e 0x6ac45985991392 0x21ac45288af116a 0x133c02985710ae6)))) (q (q (q (w 0x6ae45688b90ac6 0x17ac20bc3710d09 0xbc42fb8c228ed7 0x1f2c3c18a8f0c4a) (w 0x22dc35f89c90fea 0x173c45a80530ae2 0x229c2d085c90bc6 0x2a3c17845c99172)) (q (w 0x22cc45a85990fea 0x1d2441587df0b92 0x14dc53985350a72 0x133c0d5852f0b06) (w 0x15cc2b885630a12 0x14c45288af115a 0x102c63641ab9172 0x158e24d89a08817))) (q (q (w 0xfc22e4cb7905e1 0x188c1db476d88f6 0x262c39a85950ce6 0x27243fb86bf1406) (w 0x1e5e3cb862a8f27 0x1902435c4cf0a29 0x15d442681a11766 0x14e0d58053115a)) (q (w 0x19ca0d5c4cf0a25 0xb3c19346419356 0x25be3308696915f 0x8c433d82df0785) (w 0xf0a4d5c63b0c6a 0x26ac30886911792 0xeec33a86969357 0xf021ddc63b0c6a)))))) (q (q (q (q (q (w 0x1a445e4867f0c5e 0x15aa52ac6890c22 0x21343c881510ef6 0x13fc1f8857f0b1e) (w 0x6341dd843d0ade 0x22c4453852f1356 0x1a7445d8a550c6a 0x1a8445b86a51146)) (q (w 0x2a8632e868094e7 0x201c2518a731792 0x8c415d82c51762 0x112c52a863b0c6a) (w 0x22ec35288a3116a 0x201e35088b70d3a 0x2f245d8865d0d0d 0x18d431e86110582))) (q (q (w 0x17bc16f83c08d0f 0x1a5a539c6330cf6 0xaec16f8bb10cba 0x25e45398637163a) (w 0x29ce52a88b1114e 0x20ac2b780f11621 0xd741b786971142 0xf141e0818d0cee)) (q (w 0x295431985ef05be 0x2c4645488b50896 0x18dc34282bb1791 0x2c4652a8a731622) (w 0x201a599c5010cfd 0x1a9445188a91622 0x1a8445b869d1176 0x2ec432e867e900f)))) (q (q (q (w 0x2c4615d82c11792 0x22b2504ca090b1d 0x1fbc3f64807900e 0x201c02947ef8896) (w 0x2ece35e8388900f 0xeee52a83bb1355 0x11fe1f8847f0c69 0x18d42f688ff07e1)) (q (w 0x229c1dd84ff14aa 0x22ec35288a31162 0x29cc35088b70d3a 0x1a7445d86a51146) (w 0x2ec21ddc6a1116e 0x18ec15d8bc91542 0x1a1e3438a550bde 0x295458282df0d2d))) (q (q (w 0x26ae55285ba85bf 0x148c07483f3063a 0x3d45424a5595b6 0xb7452a88ab14e7) (w 0x16640a888a11056 0x173c198835d06de 0x19f434088b9116a 0x13e4426856f1162)) (q (w 0x2e2445982df0afa 0x12c425a83f10cb6 0x22ec45b83bb0d0e 0x1a9434e86a11146) (w 0x22b402988b1114e 0x178c2e24053900e 0x1a1e35887de8777 0xf02403c6750c69))))) (q (q (q (q (w 0x2f64580484d851e 0xc3433f48a7895a 0x22b63cb8594861b 0x71a458c1510ad1) (w 0x14aa459c02d018a 0x2ac06948b5882a 0x96c08f84f105ea 0x5b40b58569043a)) (q (w 0x1b5c3bd83b3076a 0xe4c3cd87910e7a 0x34e1a588d48157 0x26da08fc23b0511) (w 0x2b8c20a852b09ee 0xbd604488c284b7 0x1aca36bc4b90929 0x1aba45bc15302ae))) (q (q (w 0x1a9a52ac2910526 0x5643584a85810a 0x11ac3064aa582aa 0x2efe2ba8c0095b7) (w 0x2f661c783430765 0x2fb6148829303a1 0x2ebe35f8393175d 0x232c009800f10e1)) (q (w 0x2ffe1a486b490e3 0x2cd2600c2b50509 0x244384c138aea 0x307603e88c290e3) (w 0x1382611c2b70511 0x8441464c2b89ee 0x13c59b4c6d956a 0xa2c54b828c994b)))) (q (q (q (w 0x32be2e1828a995b 0xa2a658c45d0929 0x7fc2e34cb3856e 0x27a627b89e8996b) (w 0x144a65bc47108b9 0x304251ac56d146a 0x232c4384b7996f2 0xafc1b583c690e3)) (q (w 0x32ee1b283c29973 0xae444f4cbd8736 0x32fe35289c8913f 0x33061cf839b10e1) (w 0x1cde14c85d10e6d 0x330e0be80bb0301 0x230a662c22b0421 0x99c31d407f80fe))) (q (q (w 0xd941b58870998f 0x332e27d86609993 0x124a666c1e70519 0x269c5fd4ccf882a) (w 0x1ee43d285bc97f7 0x334e28d89b699a3 0x22ce29188b30a55 0x33560ec82ab14bd)) (q (w 0x334266bc6330511 0x2a741da4cd183ce 0x336606181ca953b 0x14aa65bccb7092d) (w 0x10724dac497136a 0x336e29685270866 0x32b266ec2551515 0x81c1964cdf840a))))))) (q (q (q (q (q (q (w 0x7240e3828c99c3 0x104c0308c6c99c7 0x19f2672c497092a 0x8ac1064ce78c66) (w 0x20e2106c5c50b9a 0x90c13f4ce9835a 0x2b8c27b852a99d7 0xb0c0514ced882a)) (q (w 0x33c620985cc99df 0x832679c437027d 0xb9c194420d8826 0x318410781db044e) (w 0x7cc0f58a8a99eb 0x33e616e864a99ef 0x100a67dca6912ad 0x130a4eac3cb13aa))) (q (q (w 0x2a3c32544c388f2 0x33fe381827e99fb 0x251a680c2dd0635 0x340e2d685af1922) (w 0x2cba5d5c2991755 0x26d620987e9136a 0x2a2a669c4f719a5 0x14aa682c3d10b4a)) (q (w 0x1e8a683c43d086a 0x14bc61f4d098f6e 0x342e2568966987f 0x28e2686c55d0a4d) (w 0x79c4574a3993de 0x1af4457c27f070a 0x103455f4d0f8e06 0x34462f185c6957f)))) (q (q (q (w 0x2ca2689c1e704fd 0x16642ff4b298936 0x79c5724d158486 0x3466239845c9a2f) (w 0x290a68dcacd0cf9 0x10cc5214d1d886a 0x34862cc86489a3f 0x2042691c5ed0c69)) (q (w 0x27c692c08900f6 0x1a842508ca09a4f 0x34a608085149943 0x2192695c19f1015) (w 0x34940294d2d8296 0x2cfe3508b3e9a5f 0x236a563cac70d31 0xacc4754d318112))) (q (q (w 0x243c74d339042 0x2269ac953001e 0x1ff269bc2ad054e 0xa1269cc2ad054e) (w 0x3c00481c9038e 0x138a69dc01303ca 0x4c43a4d3d89f2 0x34fe4718009001e)) (q (w 0x106a6a0c2ab0515 0xfec46e4d43988e 0x89c1424d4591ca 0x13e42704d47845a) (w 0xf601e813e9a93 0xa2a66ac61119a9 0x24826a5c22d044e 0x20926a6c4a3095a))))) (q (q (q (q (w 0x20e26a7c8690a8e 0x17ca6a8c9430a8e 0x1e842ce4d539a0e 0x355e225848e9aab) (w 0x35661b3836d0011 0xf9c1f684e31a19 0x356e2cc88cc9a1b 0x26c051847d00e9)) (q (w 0x357e1b683c69abb 0x35862938b5d0229 0x19fc340843d171d 0x35961f684c09ac7) (w 0x189a6b3c4a10b25 0x35ae14c8d698ba2 0x123a6b6c041027d 0x18da50bc513142e))) (q (q (w 0x98c1444d6f8bc6 0x2d863528b609ae3 0x19fa64ec5ef1939 0x35ce32e8697060e) (w 0xfc26bac44b0ad5 0xa3c4c44d77897a 0x16dc003841c9313 0x10f42fa4d7989c6)) (q (w 0x17fa6bdc67b046a 0x17ac2e34d7d8486 0x360602f81649aff 0x15d45da89970b1d) (w 0xe9c34b49978a72 0xd741934bb5982a 0x1a9419c8ba29b07 0x26a43fc4d85835a)))) (q (q (q (w 0xe741e149a98b32 0x14e44234d8786a6 0x151c41b4d898a6e 0x36361ac83c69b17) (w 0x32c1734d8f855a 0x335c2f84d91860a 0x362c49a4cd78876 0x14e448a4d899b12)) (q (w 0xc141934d8b906a 0x365651489fe9b27 0x2daa6cbc0c90a4d 0x21126ccc523086a) (w 0xe841e04d9b8a72 0x30c1734d9d854e 0xa0a6cfc32d064e 0x185c34b4da18476))) (q (q (w 0x3696115828a9b47 0x335c24b4da78462 0x11744bd4da99a3a 0x63c6404dab87ce) (w 0x3c00987c89b5b 0xdb41b3894b1ab2 0x16bc2ad867c9ab3 0x36be1f585b307de)) (q (w 0x21c26d8c4370085 0x230a6d9c2c10576 0x1d26dac8d10942 0xafc4384db780b6) (w 0x2043594db98572 0x30744044dbb8e96 0x140c06d855c983b 0x10f422081469b7b)))))) (q (q (q (q (q (w 0xf642d04dbf8be6 0x1e1e13587868b43 0x34f24f4c51d13d1 0x16bc5c74d3d8192) (w 0x33261ad8cc8971f 0x32f2695c1a11a55 0x6dc65c4cbd8366 0x305e1ea8c169b83)) (q (w 0x1ff2573c3d715cd 0x12d469147fd8026 0x33560f08cd49b87 0x2bd2626c4391899) (w 0x7146824af58872 0x359e3508d669a0b 0x2dd26b5c69b1ad5 0x2c4ee4b758d4a))) (q (q (w 0x2b2e1e78aca93bb 0x3012382c3ef0e09 0x146724c05879a 0x334e1eb8cd299cb) (w 0x265a6b1ca691ac5 0x7845da4997831e 0x26b634d89ac976b 0x229a605c6a11815)) (q (w 0x2c12d48a78d42 0x33de0df8cf684b7 0x2fa243bc5a710ed 0x1a7c5954be98d36) (w 0x1ff60f287fc9657 0x2c8a6e2c54f191d 0x1a8c5d54b238d4a 0x2c4615a8b109757)))) (q (q (q (w 0x36a239bc6a30e6d 0x1a6c5ca4da9956a 0x2ae0a880aa972b 0x22a6e3c2650c2d) (w 0x11726e4c6ad0d8a 0x8146304dcb80be 0x373e12f89a49b9b 0x16f26e8c11f0bfd)) (q (w 0x18454b4dd38b32 0x2a5e24a828b051a 0x375601885c31989 0x7da6ebca030b21) (w 0xe741e04dd9804e 0x34ec6eec3531bb7 0x128c42b4ddf94c6 0x9941264de19002))) (q (q (w 0xd4c1e04de380c2 0xd641a98d3a9bcb 0xa2c0fe8d3a9bcf 0x37ae12682889bd3) (w 0xa2a6f6c3fb0b7d 0x1e842cf4def83ce 0x2acc62e8a5e9be3 0x298c14481e104ca)) (q (w 0x2ec26f9c28b040e 0x336a6fac35906a6 0x1c1074df7898a 0x18da6fccd9f05ce) (w 0x14aa6fdc5af0b62 0x37cc6f34dfd883a 0x81c0fe8a5e9be7 0x81c6b14dff8516))))) (q (q (q (q (w 0x36ae6d58a429c03 0xcb2701c0610d51 0x111451a4e059c02 0x17d2703c49507e6) (w 0xd322fac5c7188e 0x205238cc6e30e32 0x1b40504e098aea 0x383637881f69c17)) (q (w 0x367a622cc450bbd 0x178c33f4e0f844a 0x384e1fc8b269c23 0x171a70ac0db0301) (w 0x25aa70bc2070b42 0x338a70cc95d0ba2 0x34dc70dc00f0026 0x387615382ad03ca))) (q (q (w 0x34dc00780130f19 0x1ec269bc2ad054e 0x387e004800f0026 0x350c2e64e2192ae) (w 0x388e225856c9a87 0x149a712c44b0c05 0x11040224e2789f6 0x38ae2a58bac9c53)) (q (w 0x1d2716c4b90371 0x83c19244818902 0xca2717c0070182 0x133c3234e31821e) (w 0x38d61158d9e9c67 0x2400780130399 0x81c2fa41cd8b5a 0x38e600981c69c6f)))) (q (q (q (w 0xf0271dc1e5001e 0x19ba71ec36d055a 0xc424b4e3f8ba2 0x390e07786b29c83) (w 0x1d2a5ddc4c51775 0x147c08b4e45935e 0x196c27f86809c8f 0x10ec21c86849c93)) (q (w 0x392e309863a8877 0x17d2706c6e31c19 0x7f41454e4d8462 0x394608883289c9f) (w 0xc72729c0610929 0x4c4144e5585ba 0x20f4004883d001e 0x3c00487c89caf))) (q (q (w 0x72272cc94b0026 0x21f272dc0130012 0x246c009800f0012 0x24740f888c29cbb) (w 0x16f46848d7c9cbf 0x18bc33f4d0983e2 0x398e17283269cc3 0x3492732c14b10b5)) (q (w 0x305c31982c5092a 0x198c67d867f0bda 0xf0434b868100a6 0x39861e08e61145a) (w 0x317a6d9c3271b65 0x1f5413f4e678bc6 0x16640f887d58c92 0xc4c16e8e670f1a)))))))) (q (q (q (q (q (q (q (w 0x71c0e6828f1b66 0xaec5d8824303ca 0x3c0048d351cb2 0x16cc32e87fd0026) (w 0x2d9c5168e610c9e 0x315a5b3c3c10576 0x29ec2de86490b9e 0x1c942cc81f1134e)) (q (w 0x399c1c2878d0e4e 0xb7418982750486 0x315c6008bb098af 0x34d40e4838d1cb2) (w 0x3c00481c7039a 0x7943318cfb0026 0x30065b3839d0742 0x71c600832710e1))) (q (q (w 0x3c3fe80130012 0xe840f2866319f6 0x2c72600cb67073a 0x2d9c2f7867f0d2a) (w 0x166449d46959802 0x30060ad8e6496cf 0x181469d8d0905bd 0x18bc2e7835d10e2)) (q (w 0x1e342cc867b0cee 0x4c004878f0bc6 0x184472c85b1001e 0xb7e34a836d06ce) (w 0x7c46be8abb0635 0x35f4558838a9577 0x54469d8bc90486 0xb7c60a88850f3a)))) (q (q (q (w 0x178c3c6859905ba 0x21c4302862f0bda 0x1e3c72c81e506ba 0x16c400780130012) (w 0x1a541b3836d0c22 0x2ec4588828485bf 0x3c00481c9038e 0x16c4308801303ca)) (q (w 0xb7c34a836d06ce 0xb742cc8aba8393 0x9d462f878d1563 0x39643c782df0392) (w 0x73400780130012 0x16c4302861110e2 0xdb41ae83670662 0x13ac5ef41c98d2a))) (q (q (w 0x109c11085e108ce 0x1704301864d0c92 0x90c558827f0b7a 0x2a644d38a0d0b32) (w 0xc6c3878a8f0e26 0x356416fc1f105ba 0xf243c68abb9a6a 0xcc433186190e66)) (q (w 0xd9c1b6835d10e2 0x186455d43c98d2a 0xd7443883310cc6 0x251c34a836706da) (w 0xf2400485a311f6 0xf2634a836d06ce 0x168c47d8abb128d 0x198c30c83c9001e))))) (q (q (q (q (w 0xdb41ae88710662 0x39621e4c69506ce 0x23ec4a3895305be 0x18641e480130b46) (w 0xd9c43883310cc6 0x399c34a835d06da 0xdb40e6835d04ea 0x34ea1e4c69506ce)) (q (w 0xf245d882b51bf6 0xf2634a836d06ce 0x1c399c2110515 0x2d74539892c9577) (w 0x16040a884f90e66 0x24ec466856f10c2 0x2c008878c94e7 0x257441f8a73176a))) (q (q (w 0x1c543b9821a94e7 0x2c4607a84cf1caa 0x16f41c581e71b41 0x1c4c38789a70e46) (w 0xc6c0f38d408e1f 0x24bc57e85990e1e 0x280c2c7470f85ba 0x3d472a87150a72)) (q (w 0x28242b4470f8e1e 0x231426781510a72 0x1c3e38788c7109e 0x5442b48bf70c99) (w 0x20dc26782dd0b32 0x20e44168841104a 0x265c499470f8e1e 0x265e4338941108a)))) (q (q (q (w 0xfc427c8b5d0e1e 0x29cc399800b176a 0x18dc2e78b3d03c2 0x18ec23c856f0936) (w 0x14c1e2818d1576 0x19dc2f1867b0d2e 0xdbc1ae83310c6e 0xe8415d869506da)) (q (w 0x18da387c1c90792 0x3c441b4a098cee 0x441274a738202 0x23cc49482de849f) (w 0xb7a55dc92f125a 0x20c4420883f1076 0x24dc16f893a9793 0x2f24588893d11ee))) (q (q (w 0x133c3f74abb9576 0x231c46688c51186 0x2dac4cb8abb119e 0x12e42c083e509f2) (w 0x126c2b78619036a 0x93c139458188f2 0x233a0b9c173176a 0x16040dc424f8486)) (q (w 0xf142f1867b02e6 0x1a2c31b8b3d0c76 0xdbc1ae83310cc6 0xf241d082bb0d2a) (w 0x5ce38782750392 0xe840b98a090d2d 0x1a540e483c90576 0x69c2ba859282e7)))))) (q (q (q (q (q (w 0x1a744e4879d1406 0x5c44287b10302 0x241f6850500e6 0xc2c330800f0026) (w 0xb1415d849b0b66 0x18dc31a8697077a 0x267a0e4c173163a 0xb7c4af43c98d3a)) (q (w 0xd4c62f858191aa 0x24444b289551c3e 0xcc42d0861912d6 0x35f451e88968d2b) (w 0x2c4a387c5991562 0x2c4a3f7c69d0a8e 0x21124cbc97f14ae 0x1fbc4204a098fde))) (q (q (w 0x265e4cb8a090e1e 0x396469a870f0f19 0xd9400780130012 0xcc42d08c5f132e) (w 0x395a4cbc0530d2a 0x265c1ad83530fde 0x22123f7c0530d2a 0x4c004879d0aea)) (q (w 0x1c3c4304997801e 0x15d4387c86710c6 0x24ec55888c694af 0x317c52b893d1282) (w 0xcc42d0899706a6 0x69c00b499780a6 0x3c00980090f3a 0x69c0d287fe94af)))) (q (q (q (w 0xd941a98c5f0e1e 0x16844cb87ef14ae 0x1ca387c0530662 0x295e0c0817b00ae) (w 0x16646be869d112d 0x34d40e385c70f1a 0x4c0048e5903ca 0x1c3c52b8309001e)) (q (w 0xb1415a80530d2a 0x16c42d0822d077a 0x1a744d043bd8c0a 0x225e72b85470e1f) (w 0x21044228ab11059 0x1c3c4bf85471563 0x6cc44b835318be 0x16843f78695132e))) (q (q (w 0x1fbe029818d0662 0x25944aa82df11a9 0x2ac42a3896b1222 0x25542c0499792fe) (w 0x1c3c4b5891112ca 0xd6411385c7132e 0x186402987ef06d6 0x16060c683310b42)) (q (w 0x1aec3f7c15b1901 0x235416e831b0e2a 0x6344b58943108e 0x1a740c689a0932f) (w 0x34024cbc331132e 0x151c422882d1396 0x355c49249cb8d3a 0x2ac62e28c9107e6))))) (q (q (q (q (w 0x1d6c5588adf0421 0x259446a8d010e26 0x36244e5896b1286 0xcc42d089970a5e) (w 0x146f5499783ce 0x34ec1b289969397 0x16046f38d4b0516 0x23122c0c6050b62)) (q (w 0x265e539882d01e6 0x18f41e2849b0b01 0x724308860f077a 0x1a4431b41c982e6) (w 0x208a1dcc3b9077b 0x5cc0cd807b112e 0xaec72b849b058a 0x225e00780168b03))) (q (q (w 0x29ce2a3869d0b19 0xd6c1a985811be9 0x18dc15d82b5163a 0xee40e4868f0c6a) (w 0x4c004878c8b03 0x7c4558c947001e 0x1a743fc8a0d04fe 0x39645d88e210486)) (q (w 0x7c46804abb90e2 0x2114416883f1623 0x272438b8a0314e6 0x14c34a869d0d32) (w 0x2aec0f183650662 0xaec24d858118be 0x18dc31a828f056a 0x7242b7868f163a)))) (q (q (q (w 0x7262d081730772 0xee60e483bd0781 0x20722c0c0131a69 0x1ec40a469580f6) (w 0x2aee67f869894e7 0x202258ec0b50c99 0x79c16782dd064e 0x90c0ad827f0716)) (q (w 0x1c8c381807b103a 0xb1414787f50d32 0x1ec4104bc98d3a 0x315e03d882297bf) (w 0x29cc1628bdf1792 0xee416282b500a6 0x18f20e4c1730392 0x13466e4a738972))) (q (q (w 0xcc41df4bc984fe 0x33760a58dac9903 0xed267fc96d0c4d 0x12e431c4d098532) (w 0x34d616d83208c73 0xbdc0e84d41815a 0x28ea6acc5ab0432 0x133c67c4db38cba)) (q (w 0x16cc2d7867c99f3 0x27411782c89bcf 0xcec5d14deb8142 0x398615983c49c3f) (w 0x2f4a732c2b90789 0x5f2734c8c5132e 0x267c42c8e6b8ade 0x39b624d86a5175e))))))) (q (q (q (q (q (q (w 0x22ac737c07b1025 0x39ce24a89149ce3 0x373a73ac34b16e9 0x39de3158627094a) (w 0x39e6144823b0c01 0x195c73dc9af0fc1 0x19cc337853f05f6 0xabc4404e7d8766)) (q (w 0x150c5a14e7f8552 0x3a06085832c9687 0x39364fc82071c99 0x3a0e13f801f03f5) (w 0x25b2742c02303f1 0x18ac31384a504ae 0x14fc328866c9d0f 0xe3c5ff4e779cee))) (q (q (w 0xa641da89c50722 0x171c6d385f497ff 0xcfc19a86b49d13 0x3a3604489149d17) (w 0x5da747c1fd1101 0x1bbc7414e9180ca 0x13cc4c94e938d5e 0x14fc3778b131d06)) (q (w 0x1a643a586af0e06 0xed41218bff0722 0x2ffe4e28349068a 0x245274acb310c05) (w 0x37642de4e97892e 0x182a6ecc5d116f6 0x187c2ff460b88de 0x15d41e44e9986f6)))) (q (q (q (w 0x3a7654c85fe9d37 0x2ce274fc1570d4d 0x7fc6bf4ea1932e 0x2ece5d986989aff) (w 0x3a8e15882ab1101 0x3402752c1a11795 0xc5c59c4ea78e2e 0xe7c4404ea99336)) (q (w 0x1f363e688129d57 0xf1c1cf836b1101 0x3ab60d98cbd078a 0x2202757c1e70509) (w 0x3ab465e82ad054e 0x3aae1cd8eaa9d5b 0x66c42c8ead106d 0x32f442c4eb1832a))) (q (q (w 0x22040cb8191106e 0xab415982a71026 0x3ad61b386809d67 0x30d275bc0fd0d4d) (w 0xe9c4404c358566 0x12947224eb9874a 0x3af66c4899c9d77 0x22c275fc37d0fa1)) (q (w 0x1a944c04ec18aea 0x3b1614788dd1d87 0x1aba763c4eb0cb1 0x1343534ec98dde) (w 0x26145ac80f701fa 0xcdc357892702b6 0x1a6435d873d076e 0x24a447986a5197e))))) (q (q (q (q (w 0x231449982dd10fe 0x23741c78391051e 0x47c5ac4ec59d8a 0x249c3528ecb82b6) (w 0x231449982dd11ba 0x18444404ec59d8a 0x3b3e16e89329d9b 0x3dc07e80490d4d)) (q (w 0x6847624049965a 0x57c5ac4ec591ba 0x3b4e16e899a9da3 0x3b564998afd156d) (w 0x3b5e39a8721156d 0xd04580870d1ca9 0x20dc4cb8d891266 0x24c449a88c51d5a))) (q (q (w 0x3acc1598813056a 0x216474d89268e1b 0x12b475989350e1a 0xad449882b31026) (w 0x25ec26184948e1b 0x1c363868ec48987 0x3b32734ce691265 0xb747654e9b9a96)) (q (w 0x1c344628933124e 0x375a386c9350d3a 0x38fa6ebc7290aea 0x14bc4534e3f8d36) (w 0xf0c302818d0d02 0xe7432e83670d2e 0xacc15388131102 0x5cc498828f055a)))) (q (q (q (w 0x1a84256899e914f 0x6dc7504eb38aea 0x24c43508eb31026 0x22046af8eb102e6) (w 0x52c386839d0742 0x249c76283a310b2 0x3a86762870d114e 0xdbc499899717e5)) (q (w 0x231475083c10662 0x5cc49886a1114e 0x267a453cec50e1a 0x3b544624bf38aea) (w 0xe844404ea1871a 0x11145c889269d67 0x1f448a84c30ade 0x12b42c987910ef6))) (q (q (w 0x1a842b782b31026 0x130e75881731262 0x1242368429144d 0x5b42c8859309e2) (w 0x1b5435d8a0302d6 0x1ca475040498296 0xe341d188590092 0x231443f892911e6)) (q (w 0x5cc49886a10ade 0x3b1438688a71d62 0x56c25687108093 0x15bc0da89271026) (w 0x52c734416b8d42 0xdbc4cb816b10b2 0x1241e283c10662 0x5cc4988eb10986)))))) (q (q (q (q (q (w 0x1264538ec50e1a 0x2a120b5c65d1d69 0x3aa452a815302ae 0x5b60d08ea51302) (w 0x5b60b683331d49 0x16f42e084270bc1 0xb6c6a0899a88db 0x29ca261c6990e2e)) (q (w 0x29ca278c2c50b9e 0x7a418d46d5858a 0x624190470d867e 0x229e121892e8e23) (w 0x3a7a542c0810d4d 0x39a63578d4182a6 0x2a2274fc0f71d6d 0x8f412081ef03d2))) (q (q (w 0x3aa61b383c29d43 0x1702563c243158d 0x3ac63d080210b3e 0x2a243598df11735) (w 0x1bac2cd4df185b6 0x743584eb58d5e 0x23cc0b64eb783a2 0x2314352887f1252)) (q (w 0x5b646e80491156 0xfc2762c6a51d49 0x196c5514ecd8c1e 0x1924763864c9dab) (w 0x3b663f0859b1d8f 0x3b6e35786b50dd6 0x2a2276ec3370666 0x9fc00e82930102)))) (q (q (q (w 0x1c5c4f3831f06f6 0x1a940f886990e06 0x9047684edf8722 0x194405884d70d62) (w 0x1fd454786490c9a 0x35045ac4ed18e9a 0x1bac768859b0486 0x1c340f781d10d5e)) (q (w 0x1a643e887171a02 0x23cc76f893305ba 0x22ac462887f1252 0xe3c1c886a50092) (w 0x287449a88dd02da 0x13bc2798b34943b 0x2c43258659124e 0x9041bf801d0d62))) (q (q (w 0x74435a827f0fc2 0xc8419b83ad0756 0x1c5c49982dd1a02 0x1fd434c8a8f0e06) (w 0x21fc49488f303e2 0x198c1c783910d4a 0xeac6758edc9da3 0x33ae16e83910636)) (q (w 0x249a76ec15f124d 0x3b7476fc6b102ba 0x3b1c2cd824316b2 0x1abc35a86eb0fc2) (w 0x33ac0f781e903a2 0x1a6454787030e2e 0x3b4449982dd0fea 0x1a9443f892911e6))))) (q (q (q (q (w 0x2874331838f0722 0x22ac46288dd02da 0xe8c57e416d8092 0x62418f83310782) (w 0x28761c4827f051e 0x3a2c7584ceb83e2 0x8f46f8801d063e 0x24a44798ceb0482)) (q (w 0x2872675c1f110fe 0xcd475b4a1d8486 0xc6c1908241047a 0x24a447983850e1a) (w 0x33aa6f8c1f110fe 0x1e9450e8df105ba 0x130c39187030e2e 0x7c43fa86990fee))) (q (q (w 0x28761ce8eb28987 0x1922675c2dd0e21 0x1e7c0e8859b0ca6 0x33ac0f78edf1be3) (w 0xe143868241047a 0x24cc16e8ab7158e 0x1a643918a8f0e2e 0x24a447984c30fea)) (q (w 0x12445588c510fe 0x130e49a869d02da 0x24cc16e8ac7125d 0x1a8402488ab118a) (w 0x5b426181731262 0x21404086b08987 0x96411e827e99d7 0x3ac60c48b589d17)))) (q (q (q (w 0x1abc75882411d3d 0x3404190870d066a 0x1a6438187171d16 0x24a447989350d3a) (w 0x100a759c2dd10fe 0x128425487c10e16 0x1a842df862b1d0e 0x1c6c07683509d6f)) (q (w 0x3adc2ea86e71792 0x9e417981f1003a 0x34041908eb10486 0x1c5c3d287cb1d16) (w 0x1a643fb86bf0e06 0x198c0b989310d42 0x7c449982dd1d66 0x231443f892911e6))) (q (q (w 0x5b41d480491156 0x3acc49940ed8986 0x231402488ab0986 0xe5c59288589d67) (w 0x53c1cc4eb7871a 0x1b9c353814f8e5e 0xcd441b8eb70d5e 0x3952397c3310682)) (q (w 0x1a7434c87170312 0x23cc5ac8edd0e5e 0x1a741d4887f1252 0x7a413e893305ba) (w 0x231449a8eb303de 0x130c0b680491156 0x3ace76788c48e5f 0x1f0275bc7a11db1)))))))))) (q (w 0x8741118e871d3e 0x90c1208eb70d6a 0xc6c19082f31d62 0x21fc49488f31d16) (w 0x1c5c38187f5151e 0x1a8435f87cb0d32 0x1d0f 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(30,65289410570967669760229511),(36,117659959418966),(41,1425454),(52,58337054090517623562469515),(63,927841582420713489),(85,58654781710054496814330220752262135837),(91,916177787583101432530488442964),(102,63475173277808086433841299),(105,9150404751430072582169),(115,544757697290793403921059741836),(118,117659958829142),(143,11812593707),(167,120894943419452519818158099),(176,1278107),(177,64080595611984007657504902),(181,136903694753973),(182,117660630564950),(185,16712081601),(193,12765561280206010064919),(213,12618090910408166268998),(227,873790146729820294),(228,16175136961),(229,873796743799586950),(230,124806650757288),(232,14905419600110310195234),(233,873791246241448070),(234,873793445264703622),(235,873797843311214726),(242,107214464712872),(251,10846928735012546469894),(252,10847144907794660253702),(253,10847144912192706764806),(260,571997214079711165617330774162),(262,69823804979453883109982342),(263,1035923583082487942),(264,1035927981128999046),(265,1035927981531652230),(269,1540278906819895321),(281,109413823348873),(291,10994736874783114616842),(293,11678351531),(294,11544125578),(295,100059182391339),(301,1026938926433222791),(333,13577380161131920089105),(338,2271877479334687806636249575604240),(355,7084382987553988771984),(367,19940752691209069401735408180477222959),(369,11289920813158069854226),(371,12081062034),(372,12215279762),(376,112443752355270242096283730),(378,113261911916591),(382,126034796609696959604080660),(390,1121523863249158325),(476,132506721984688),(477,1121528813870399686),(478,132506721951920),(484,66526628151328),(495,14794739153262386675778),(506,38689869442725882091987023),(510,132506990280785),(513,12027664488512367419398),(514,12027736546106405347334),(515,1121523315976626377),(517,1121523315976560841),(519,1121523315238314134),(523,1121523865060974745),(524,1040450275608289415),(525,963883583378350214),(526,1035941177416278150),(527,64685206127272410331078795),(541,136903225057464),(545,65289669010057027776749704),(547,2028466290842674116885172300431366),(550,127007620407462),(553,12175256455500821782538),(554,12175328513094859710474),(555,3813882065300745560858799776979029577131638818),(557,130305953980554),(558,13691871370),(559,13826089098),(566,891425031574052344718489354278),(575,596757225045801650684908077250),(576,1067447680156934282),(609,117659958689852),(619,12470404365078758055954),(620,12470512451469814947858),(621,846853145309220565352855535686),(623,14363033811),(624,117661972979858),(625,14228807826),(632,1085481322602963049),(658,68916704763853643288092819),(660,972895730300797011),(670,113643749955257344492765209),(689,114907555758112),(704,1026919682631073906),(717,194620672491619),(718,194621209362531),(719,194621209395299),(720,227),(731,118761685942470),(740,61479228978961233119319965065135325250),(750,13282160193960348811304),(751,13282196222757367775272),(752,13282196226605859799080),(760,1080992019110232232),(761,1117020816129196200),(762,9150666051479267508390),(773,269902968788200383292715319340),(774,1639371844329504812),(779,131957301805228),(796,8892393620597305114769),(800,576527279736946744),(811,1675403390463148084),(812,1675405039931916340),(816,136355885252788),(835,13761568335255637671942),(842,9664544815),(844,3539072),(851,14351864145614343323654),(852,1035945575932575878),(853,14499438098204019736582),(854,14647012050793696149510),(855,14315123789751604543522),(856,14942159955973048975366),(857,15089733908562725388294),(858,15089887040847405711394),(859,3449143),(860,316946806048744554688024018976),(861,3514655),(862,3547451),(863,3383424),(864,3252489),(865,3186959),(867,3252501),(868,1040449725382910154),(869,3186967),(873,3514649),(874,1085495067438227601),(875,132505044336785),(876,3383583),(879,1121530462063755417),(880,2351232),(881,14499591230488700059682),(882,14647165183078376472610),(883,14794739135668052885538),(884,14499591248083033849922),(885,3187043),(886,3394597262067920928800),(887,3186983),(890,2150183021712667094620374800023562),(892,3383599),(894,2941231),(895,2482304),(897,3547439),(898,1121528264047395029),(899,282280554095039643588122443794),(901,3187015),(902,11437526291494759424041),(903,66526359715872),(904,1396146124410372123),(907,3547447),(908,2028399433919380983149711151349784),(911,3350841),(912,3383611),(913,3416379),(917,13208332681418425950255),(919,136353804632150),(921,8486322025807343845510),(923,299615645461891771489036132384),(926,3547457),(927,3219805),(928,2028448957264014187361744988487686),(929,3252597),(930,14647165200672710262850),(931,3285353),(932,14942313105852063088706),(933,15052993570294320398402),(934,3318099),(936,2028404384168011861222356129300486),(937,3187019),(941,3481935),(942,3514703),(945,3187027),(947,3318109),(949,1121523315305160857),(950,8744783628215627874498),(951,3449175),(953,3514711),(957,3383643),(958,2842911),(961,3514715),(963,15906513073),(964,247616118703174372530829410332),(966,1035908187906162790),(967,80273610948722),(969,38690090848689112069111840),(971,13023977838920633810992),(972,1080944184179867760),(974,702641815480746012),(978,3449191),(979,74962256293719262833090758),(984,1116972981198831736),(987,3416427),(989,32342381650910976496230442),(996,80273610948714),(998,7464456616006681276377449464774704),(999,4722762843619466625046),(1000,576491542320398358),(1002,287236849347309189185243791398),(1003,1670894292203814954),(1005,136355079839911),(1009,127254827508872594753929286),(1011,38690090862199911957856288),(1012,127008023109834),(1013,4722776358269995270214),(1014,100949254004974105169363023),(1015,1288079524898275353),(1016,70374918914128),(1017,1292563883072307222),(1018,3408000),(1019,3440768),(1020,3473536),(1021,8892393620597372199057),(1022,1026919683100868776),(1026,11806492703664302719005),(1027,9187582063123053093072),(1031,4722848418613416312911),(1044,684627416971264024),(1049,106115020226720),(1061,1085489020191482032),(1062,106115490054193),(1066,132506990485703),(1077,12618090910408166268950),(1078,1121523865061097589),(1080,819754099772031030),(1082,864771402066083904),(1083,2454431560583041301546289728946210),(1084,1035943925054292115),(1086,927821796849270862),(1088,963869287847886934),(1090,80273610948698),(1092,2629760),(1093,3383607),(1095,10551947485560401297437),(1097,74962293182703809416765640),(1099,564555065922452710034360025104),(1101,123615875086320927223398406),(1103,869289846577012881),(1107,117653515919403),(1110,38689795660251537076518944),(1111,777517625359825727984834568234),(1112,1558296054712647709),(1113,7969961822627082592394),(1114,972895730904776839),(1115,1842008533760172038),(1151,121509995208909),(1206,1639370194860736556),(1207,9150648031032504713396),(1208,1504264403250921542),(1209,100954456603859264345817158),(1210,196819561537603),(1211,196819561537571),(1212,1026942225639678146),(1213,13893189833),(1214,126453501706287),(1215,1117019161626460249),(1216,576496490458251296),(1217,1117024659184681049),(1218,157236269940758),(1219,1288165840923402262),(1220,15975677575339622989856),(1221,3449209),(1222,316949224343213728106459562016),(1223,8412692696941886718105),(1224,193519952724033),(1225,13872496542763753201752),(1226,15435874331),(1227,117659959230487),(1228,3088695),(1229,70372771119130),(1230,576527280542253112),(1231,70374918848544),(1232,70374650413088),(1233,1080990364070625361),(1234,2028448957264014187371642338213922),(1235,3481959),(1236,4722884455657577693222),(1237,1400676665629884486),(1238,544999334170386520),(1239,123616834470152191827386402),(1240,100617260548153),(1241,74962256293719262832951494),(1242,1040456872678252694),(1243,8412692695292820635842),(1244,113813212455110),(1245,576522881690370096),(1246,8412670175645416308881),(1247,3547423),(1248,11142297321521979711530),(1249,13893156945),(1250,96718788444595699400957984),(1251,131951865233501),(1252,3506304),(1253,96768768704647),(1254,1288079527045947424),(1255,1288079527046029367),(1256,1080949679992610877),(1257,13960339527),(1258,247614002861602096447494873094),(1259,96719821529831566045806624),(1260,101167352135703),(1261,108205613165563492789141574),(1262,8412683683694915035271),(1263,8855198355534348337206),(1264,911162559004888571988586995760),(1265,124523824041323385426673696),(1266,932354531118497878),(1267,11437526296992653131814),(1268,14564352151),(1269,132506722082992),(1270,109962371203209),(1271,118211527385238),(1272,7933005284633293947047),(1273,72846267160992591470190726),(1274,132502896615594),(1275,2629947),(1276,1044962122311065775),(1277,559606930624056423382736355374),(1278,1121523864993988761),(1279,963850593868234838),(1280,55314591967526261657600136),(1281,3514721),(1282,2892097),(1283,1085473625417785504),(1284,684613671464960032),(1285,12885958746),(1286,3481903),(1287,2810167),(1288,2810143),(1289,963870386218524806),(1290,9187577545775973195927),(1291,26599578134329822517215302),(1292,869298093920985248),(1293,106114617548960),(1294,963876435814318166),(1295,1040432131183337622),(1296,2892119),(1297,614054529363309102598229131288),(1298,1121496924475826326),(1299,14315123807345938333762),(1300,7932924192900087103622),(1301,14430003350),(1302,1085473625686343855),(1303,127005875372207),(1304,1085494516742807727),(1305,3416411),(1306,27506309415048039130251290),(1307,127008023118031),(1308,118211393167510),(1309,16644571265),(1310,136351656714294),(1311,1085473625686253728),(1312,132504104575136),(1313,1035945575462789254),(1314,127005875364010),(1315,1035891143059628115),(1316,126450683011155),(1317,1035913683047817277),(1318,85769557909565),(1319,105558955417664),(1320,15503745190),(1321,13208413754460270542886),(1322,117269494144196338226946082),(1323,544755279439118145865691332752),(1324,596757225119620152176533700742),(1325,923333041904107668),(1326,118211795427475),(1327,74962293209726508034556072),(1328,16443138194),(1329,106115154436265),(1330,126454307012635),(1331,16644964481),(1332,16711983288),(1333,136354811551958),(1334,132505715417264),(1335,1080983221473689744),(1336,3481969),(1337,1085495067438088337),(1338,131955691233424),(1339,96718788228417968880746513),(1340,11745411121),(1341,3449203),(1342,3039547),(1343,118211460325511),(1344,118761685803158),(1345,1035927975893524519),(1346,14351864152762242711558),(1347,15200693613227128848416),(1348,2028404385074964498368057458114566),(1349,2028404384168011861222355525255174),(1350,113643749955256794804297784),(1351,3416435),(1352,1116998267818156087),(1353,114363102060679),(1354,1914056233065988134),(1355,114363102257318),(1356,3481963),(1357,1116976274834137143),(1358,38688024574640084572438554),(1359,1116988373153439787),(1360,136903694680245),(1361,8892357580805304344770),(1362,14942272563556993163270),(1363,96718788480624496352821280),(1364,11744403495),(1365,1666395090623021111),(1366,111830102944390724457275474),(1367,136355885293748),(1368,1035926881885814886),(1369,12685009069),(1370,11745444009),(1371,1414193508939915290),(1372,1630362445917274159),(1373,576487143736950822),(1374,7121204408759574691976),(1375,132505044328583),(1376,1040432681274515591),(1377,13355960682153647882282),(1378,35063092006408789468790858),(1379,576519580202450991),(1380,132506722107441),(1381,282280555275775397087943393298),(1382,1612416766616289350),(1383,13577871088677286715472),(1384,1080959577744744497),(1385,101167351906355),(1386,9150449786876590481433),(1387,118211594215559),(1388,8412710712439907877058),(1389,1639371844329545772),(1390,96768768565387),(1391,118761685573767),(1392,74962293209726508034818248),(1393,968389382498336903),(1394,100616455241779),(1395,1026942225236975816),(1396,1035933475129811008),(1397,114363102093451),(1398,136903694680169),(1399,75264635363109006095352008),(1400,13873054995715153788984),(1401,1914089222441615402),(1402,14564319433),(1403,8486326530506415587462),(1404,136905573728361),(1405,106115221528736),(1406,117658213859355),(1407,977398780709625990),(1408,1585329197147226129),(1409,113812742299787),(1410,136905573990569),(1411,100067236249654),(1412,106114617524369),(1413,4722780862416022618134),(1414,1288077324331466777),(1415,828762948898046099),(1416,11437499296285676986415),(1417,70374918914080),(1418,576511335945879578),(1419,123616539322239865447612450),(1420,916185041101089603360561643547),(1421,13873054995715153789016),(1422,13651108582381641228307),(1423,109412682498185),(1424,1121528813870252208),(1425,3210093795282921119769),(1426,869298094524833945),(1427,2028466291749516060052333485178886),(1428,132502963167313),(1429,7626978365443625745080110658355225),(1430,157232310493206),(1431,1040449725517127830),(1432,13960339531),(1433,1121523865128444088),(1434,38689020838453646253621274),(1435,262466865186225991416331452422),(1436,70370891874326),(1437,2066283061724913549334),(1438,132506990485680),(1439,1657386792527921231),(1440,1085494518957400233),(1441,12987084355169583439904),(1442,869295894494970001),(1443,121504625524768),(1444,1035925232752582790),(1445,106115221422237),(1446,1040449725516931207),(1447,576509136654090262),(1448,70374851346454),(1449,106115221397657),(1450,576509136654090295),(1451,9187577559523492823249),(1452,70372099964954),(1453,34458149440711615975153682),(1454,118761685926023),(1455,113813011087441),(1456,50583440990233),(1457,1121530462130856089),(1458,56825896802486888877424785),(1459,1035891143395270746),(1460,1950088878576943126),(1461,69521204589670402503540930),(1462,109413756493959),(1463,1121523865061089449),(1464,8486331036855090659496),(1465,1896072624640639046),(1466,1441187618913452057),(1467,1288077325875019802),(1468,511805949951477851509452113648690531991618),(1469,13208413754460270772294),(1470,950360688727310483),(1471,1121523315976634537),(1472,1044962122311065769),(1473,1121523315976364201),(1474,70126220951341723301773506),(1475,1040455772629557383),(1476,1121530463808970968),(1477,172629432877098),(1478,1085494518957547718),(1479,1080992019110232231),(1480,190221686366282),(1481,74961333870937287085834423),(1482,500915750973232424705161973518060919259202),(1483,7302553858654636807934968194465862),(1484,1396163716999209010),(1485,13208413748962376736809),(1486,282280554205729115229634494482),(1487,106114683740217),(1488,1049444828667314345),(1489,576496490189815840),(1490,12322934004626561294410),(1491,1040450275608510671),(1492,1121528814205984976),(1493,96718234826095207838384153),(1494,1121530462130938039),(1495,576496489652813853),(1496,810743601982406702),(1497,70372771053594),(1498,9003074067446503940253),(1499,936836693155217457),(1500,100615380738099),(1501,972895729294188627),(1502,828762948696940713),(1503,409875948964806685),(1504,2332724719933924086383570313297926),(1505,936828446482432033),(1506,106115489857593),(1507,2941275),(1508,3367548648892260790728930442054176270729756678),(1509,576496490458316832),(1510,8486466158589753491590),(1511,8486466158589753491595),(1512,8486466158589753524424),(1513,4243003368771047079958),(1514,83021718093850),(1515,1085495067505336465),(1516,11806492703664101392409),(1517,101167351095319),(1518,1666466560019808338),(1519,9664610351),(1520,16617195862012337906097615701350211590),(1521,2271889873848535090615370251567138),(1522,284758853980834210783664201807),(1523,15533095372591295291414),(1524,1020120928945452853645913292880),(1525,72542670448848202592682128),(1526,122105197422654854925770786),(1527,2068998919981883390543564107759622),(1528,118761685434451),(1529,576510785451458589),(1530,1121523865061171383),(1531,3039579),(1532,869298094457725081),(1533,128457260727661745998151750),(1534,901329760518984575619112189995),(1535,18883483710127469245744883056832975422604334454304340846067744),(1536,1277979),(1537,15089792472951141056522),(1538,262473514573395310948597170186),(1539,869298094524833937),(1540,1121502422705299616),(1541,62128581705807),(1542,7627077366491404415415201427030088),(1543,118761684885575),(1544,931043344366741608341088960596),(1545,38688983931451398062055450),(1546,1026942224498704541),(1547,1026942225639629000),(1548,70427898814747242860322966),(1549,13466573562360965169186),(1550,113261912653878),(1551,1085473625686147217),(1552,1558308699096408138),(1553,132502896590993),(1554,122105197364106410166902818),(1555,1085473623807074449),(1556,972895730301067417),(1557,119311374639250),(1558,1504253408134668358),(1559,8296332496021207130562548075782162),(1560,1000292125438272184708288053282),(1561,122407428963142850071593026),(1562,869298093920854161),(1563,68915893012521213693763723),(1564,1085473625417711761),(1565,1085473625417687185),(1566,7674768884197953249416),(1567,118207567044679),(1568,108206830817305543899406434),(1569,1630361895557636173),(1570,2434149150677748454006948261855266),(1571,127008761258150),(1572,16617195862012337906097615701350211602),(1573,12618036865563303231567),(1574,14430118089),(1575,127008090284233),(1576,118761684885527),(1577,13761721467540317995042),(1578,11806749443478283321376),(1579,136349106503727),(1580,1666395641519685651),(1581,103367400792108542938767439),(1582,1121502422705299632),(1583,8560329705972183711912),(1584,100616455241874),(1585,136905572950073),(1586,15975713604136641888288),(1587,1540294300318351379),(1588,75264524651118265860980930),(1589,9187505488733838868674),(1590,1035927981598785670),(1591,70126220951343373106135234),(1592,9187505488733100589209),(1593,1121523865061171353),(1594,846849518089030855946956030024),(1595,75264155639668449299849369),(1596,136904768413877),(1597,123314123368387317909225538),(1598,576524531696156754),(1599,127008761233513),(1600,869298093987987513),(1601,6494033124652764766344),(1602,1121523315305275561),(1603,65288783422205408773849233),(1604,1540278906820018183),(1605,1558357077607989274),(1606,1080992019110232241),(1607,118761685901513),(1608,1044962122311327951),(1609,972895731106373779),(1610,13208765036330985783399),(1611,1085495067505434827),(1612,13893156939),(1613,9187564043225576104141),(1614,1121528812326559913),(1615,136354006221005),(1616,4169450606598625550368),(1617,1630361895557480459),(1618,32039412254177977467813894),(1619,127007553347719),(1620,14564352146),(1621,1040449725315375251),(1622,11745411210),(1623,1049465720126439599),(1624,114363102494858),(1625,132502896558225),(1626,1044962122311000233),(1627,113813078196362),(1628,869287647553724561),(1629,869298094323531929),(1630,106115020071065),(1631,3506241),(1632,7121294492848293650486),(1633,8117414157133615882380),(1634,1049465169229701254),(1635,1085497266528559277),(1636,869296444452053046),(1637,136355885244596),(1638,11745443879),(1639,968388282987135111),(1640,1634898480936575074),(1641,1026940026482221263),(1642,1117025214175502509),(1643,8597218681173656813736),(1644,873796744135131270),(1645,8486470663288824971398),(1646,157233853997081),(1647,100617059123335),(1648,1040432681274695830),(1649,873794544776331398),(1650,7933036814229268979851),(1651,9187577559522083479729),(1652,83568924041249),(1653,1823994136123162642),(1654,968391031765778567),(1655,8892267485169968095368),(1656,1040455773166624934),(1657,65289410746611903719719060),(1658,8486326528305781686406),(1659,2089335797133173826439968242941962),(1660,13651113095329869389879),(1661,15369437304),(1662,1878064824006098994),(1663,7464827993182210142120247191535660),(1664,1396179110161997862),(1665,125908511481958),(1666,29922832695026112912244742),(1667,128107534688406),(1668,96718788444595699669393440),(1669,131949046407185),(1670,9150553447189965881490),(1671,130873009199294453656182826),(1672,1121528813870399654),(1673,1360178899908419626),(1674,13355960682703672369199),(1675,100615380688935),(1676,14832722058),(1677,108208048433055081740124230),(1678,1049465171377447046),(1679,1035947225669755014),(1680,13651113095330943262770),(1681,1121528814205796553),(1682,13825605679),(1683,7674773372952831393839),(1684,1540279456911474743),(1685,12886081569),(1686,131951865233435),(1687,13825851536),(1688,113262583087151),(1689,797233348962942992),(1690,1396146123604934675),(1691,69521647212432485109850214),(1692,564559297937638673671957897362),(1693,8412526042313250930856),(1694,14832787611),(1695,864790096045736000),(1696,1751936541212762118),(1697,8523413693231168536710),(1698,8486466149785069477952),(1699,101716571013289),(1700,121510397894802),(1701,12416573609),(1702,131955220422673),(1703,1116978479696125980),(1704,136349643128921),(1705,9150634525731381903510),(1706,224308023312483),(1707,12322906976431257542726),(1708,14905496164052754554914),(1709,8486321992267675230262),(1710,53199082463666751790989448),(1711,1121502421899878560),(1712,7969961829223346929810),(1713,9187577558973266985127),(1714,959381633421082768),(1715,1585329197416046624),(1716,111225898316026438285582384),(1717,111225640025577860217970735),(1718,65289410570967669760229521),(1719,1121528814205984944),(1720,103915661418669),(1721,1121526065158389941),(1722,12765628834750780792858),(1723,72846193301957052991029393),(1724,69521204589671502350762184),(1725,131957033476281),(1726,1630362445917470767),(1727,1121523315976298665),(1728,13624369298),(1729,1121502422369714342),(1730,35737819283481),(1731,106115154485408),(1732,136353804386393),(1733,963883580156223566),(1734,869295345208991904),(1735,869295345141883040),(1736,16443400371),(1737,1103483076057931942),(1738,6752183951195412414550),(1739,972895727415115923),(1740,70428415467721786926940354),(1741,83570534850647),(1742,106115221545133),(1743,101167352152230),(1744,96768768655403),(1745,9003092092840800911532),(1746,128104917229737),(1747,15637799081),(1748,70428415458710187276583046),(1749,8486466158039460298886),(1750,1288059731944095769),(1751,136904567341208),(1752,896308694488260742),(1753,134703060787329),(1754,1080977172481056822),(1755,918845935957803149),(1756,7121262966551994310710),(1757,2028448957264014187368892887875590),(1758,9150562451642387767445),(1759,614088687900872197106937569428),(1760,106114214731921),(1761,1121528814205788361),(1762,136903627759817),(1763,131957301805227),(1764,193138595101796551330933850118),(1765,13691871387),(1766,824254949143756935),(1767,18112759891526742782501747786997104674),(1768,13356235439114648641634),(1769,13208386729564038815782),(1770,128106460790951),(1771,11622025277223005847581),(1772,7261830583424573286802588852142120),(1773,106115221594288),(1774,106115154485424),(1775,8412584592956764577964),(1776,927827294809628700),(1777,15906463915),(1778,869298094457921712),(1779,16711983320),(1780,8412539555311223431340),(1781,594274090083935937877033230476),(1782,13208337187767973437478),(1783,11812593703),(1784,549957784193497929607120731413282958934050),(1785,72846193216375464522023087),(1786,7121276478999942758446),(1787,8486470661086043488339),(1788,69520023853918002529812648),(1789,16175112368),(1790,69521204589668203077222534),(1791,74962293209725405503029423),(1792,75264635363083714307678375),(1793,8486466158037581258886),(1794,75264635363083714307678358),(1795,515045625596097268704669745178),(1796,79171078561808),(1797,7674638263316085186705),(1798,2028374673607142817089751238328326),(1799,828762948831158441),(1800,1121530463808970936),(1801,17115838912022541379696567684838801414),(1802,66497856869815823421874316),(1803,127558852468911),(1804,1117019159076413545),(1805,68915929865478614002499718),(1806,1026926829993599151),(1807,4722911454162376327200),(1808,1116991675178483832),(1809,12765628834200420999194),(1810,13355924648408021327914),(1811,1103500670391722134),(1812,1049431082355728518),(1813,9187577545228230860983),(1814,8892272009660383592600),(1815,569508035411287266775788642451),(1816,968375087236792473),(1817,13651113095330339184727),(1818,1049439880529477801),(1819,74962256293718160435437736),(1820,564559297457987292910505246854),(1821,8412526040113757872262),(1822,1121502422705234089),(1823,13872496542763753201720),(1824,114363102191751),(1825,123615100178949695544115210),(1826,18777373889419200718953653516160606242),(1827,8006783227888810475654),(1828,136904030462136),(1829,1085481873164337325),(1830,74962256293718160435454127),(1831,100617126535337),(1832,968375087236792467),(1833,114363102224523),(1834,1396179110161997846),(1835,810742502202212376),(1836,98967590600810),(1837,68915929865476964667949194),(1838,927840490828922958),(1839,8486430115490425069607),(1840,869298093920878737),(1841,828762948898177171),(1842,869298093786661009),(1843,75264524642109965081100456),(1844,247607957051759260403119644678),(1845,6936696433977169379421),(1846,35561088376367480285610738300813180960),(1847,117657408553007),(1848,117659422294102),(1849,963884683023269966),(1850,1441218405574606873),(1851,2305148675448158632655590881335411336617658383125121925154),(1852,13356235439114648641610),(1853,112736502093620529255030818),(1854,34348856770752662226920480130511619618587130740768),(1855,7896017208799139078230),(1856,828762947891437703),(1857,747804643539490373091471999016),(1858,10847144907794660253719),(1859,291301646837017008162344330667098087219238),(1860,9150666051479267565734),(1862,117661569302575),(1863,64684283668457790280884310),(1864,56825417187140972093513867),(1865,411078048925814595148352666896638757109794),(1866,13356379571894843359274),(1867,963884682754834510),(1868,896302744545095595916033155121),(1869,72846525352344383267397718),(1870,1914089222441812010),(1871,14351864157160289263626),(1872,247607957162471253891663323170),(1873,8892294512816187367510),(1874,70373106745400),(1875,1950121864328568870),(1876,1121502422705283232),(1877,7896075762190894997590),(1878,7896075754493575372886),(1879,96768768688167),(1881,117659958689843),(1882,262474119626695491017844785186),(1884,963874235381686358),(1885,18777373889420711876228171802628988962),(1886,74961296707188076745490488),(1887,4722641233236931600406),(1888,190221619183645),(1889,35738154827808),(1890,4362567736),(1891,112443752355270242096021554),(1892,10884029392041627942946),(1893,792729750275317810),(1894,8892398121998244970690),(1897,576523978249003034),(1898,75264672261099652355055810),(1899,1445718706331508762),(1901,503637843795665278203456558679590902759458),(1902,117653515755531)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2387273,get4 s2387273 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2387273 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3a2e43f88f3116d 0x18a4313842b0bbd 0x34122efc25904be 0x3b742ef86e7029e) (w 0x3a2c3da87e11d8e 0x2d640c48ebf05e6 0xea4462887f1252 0x2a3c0b989310cc6)) (q (w 0x1fd475986bf0f96 0xbcc0588e54829f 0x192c2cd87a10d66 0x8f476d82fb0c92) (w 0x7a40a782430482 0x3acc4998e8703de 0x1fd434c8a8f0e2e 0x231443f892911e6))) (q (q (w 0x22ac07686630986 0x5cc49886a10092 0xe2a024c16d0e5e 0x2202076c723114e) (w 0x15220a7c35706c2 0x31a20b6c6e90ef2 0x130e31d863d0c26 0x130c2efc4bb1aed)) (q (w 0x1cbe12183848c27 0xe241c280b31739 0x1de62e789f88167 0x36242b1c5631655) (w 0x1f9439a8935106e 0x2ed2453c6a50d7e 0x18dc59e85cf15e2 0x229c1aa88811d36)))) (q (q (q (w 0xe4c1db8859051e 0x1afc75287350fca 0x1a9447a83311a96 0x1932462c9350092) (w 0x24b40588af18b32 0xca467086a7059e 0x2614074807700f2 0xe441a486af124e)) (q (w 0x26041db881305d6 0x23cc14782b71d46 0x1cd4024887f1252 0x2a3c34c89bf0d7e) (w 0x18146e84b9d8fea 0x1fd43db81db14be 0x3a3c6cf4c698b32 0x28bc4968cd518d2))) (q (q (w 0x23144978933173a 0x24d402486a51256 0x249a462c8dd1262 0x1cec50185930aea) (w 0x2ed442c83930766 0x18ec59e86770936 0x53c7518e9b0c6e 0x1a9447a833106ae)) (q (w 0xe344c04b9d8092 0x15bc1c6869698d3 0x14bc58989811aef 0x31e432e862f0d02) (w 0x24c4352828f1d46 0x2f6c59c4dd18092 0x3744493815b1d96 0x24c45ce80490d4a))))) (q (q (q (q (w 0xeda462c8dd118a 0x1a9439a87e51cfa 0x2f6e08389fe973b 0xa741c78ec91bb1) (w 0xedc1d985990542 0x1fdc39a8b9d0f4a 0x24a449685d10d7e 0x1a94024831310fe)) (q (w 0x39dc4994b9d926a 0x37464c089e30952 0x21fc49488f3051e 0x1a9435f87e50f96) (w 0x166408f80b29cef 0xeac37186f11bb2 0xc4c43f8929053a 0xd141a480491156))) (q (q (w 0x1fdc3d286990d7a 0x1f9473b8dd10d4a 0x1afc1a483450f96 0x23cc4968b9d0ba2) (w 0x24d4352887f1252 0x28bc2d08e4c8167 0x2cc0248619173b 0x22ac46288dd125e)) (q (w 0x16ec01386b08167 0x180c30f84510b7a 0x3b1c170837b0bfe 0xa844d781d10fc2) (w 0x1e941db83b317b2 0x1fdc39a87b7151e 0x249c2cc86bf0fea 0x24a4479892d1266)))) (q (q (q (w 0x24bc33186a510fe 0x9441b188370662 0x18aa6e8c049029e 0x12b42d08a710ef2) (w 0x39fc1db88130e72 0xa2c02486a5051e 0xcc41ab8dd1040e 0x10f434047398092)) (q (w 0x1de663c865d0be2 0x268458984a518f5 0x1a1416b852f0d6a 0x1754128864918fa) (w 0x220432785cf0ba6 0x79c0fe8d630b7a 0x21fc49488f31b3e 0x2a3c49980490c32))) (q (q (w 0x24b43fb87a50fea 0x31ec0ed877898f7 0x12449689330b32 0x2647364c7b8c32) (w 0x291402e8059083e 0xbc20d82cd19b2 0x311c2e681df0602 0xa3c2d08d9f1706)) (q (w 0x81c6708a2f064e 0x2cc497873918f6 0x23d445588c50c32 0x2ce46e86a50092) (w 0x195a39cc2351701 0x13be337867309de 0xd2432bcc1b0c19 0x26041db8391071e)))))) (q (q (q (q (q (w 0x1d12455c6bf0e6a 0x16ec48a84e507ee 0x12e425d83f10f86 0x2cf4409860d0b9e) (w 0xa5c14886370c76 0x181423388ab051e 0x24cc2cc8d7d0c06 0x24ac49488f30c32)) (q (w 0x90c49a88f510fe 0x1e943fa87b7125a 0x2ffa455c6a50fee 0x23164f184a50952) (w 0x1f9445589310532 0x24a447986bf0e6a 0x1a94024831310fe 0x1832455c92f126a))) (q (q (w 0x35f43018b8188ce 0xd247494bff8f6e 0x1c0c1c8838f076e 0x1afc34c89810e6a) (w 0x124189887f1252 0x16d412189350d4a 0x8e439e8c549837 0x165c6be80390f7e)) (q (w 0x172c302844d0836 0x18dc31e8a730b8e 0x18f201cc5e70406 0x5ea11cc5e5097a) (w 0x3ae460a81b101b6 0xe24440814915fa 0x12447a892b0072 0xc4220dc2390486)))) (q (q (q (w 0x3b41f882cf0cbe 0x5ec0c0814900de 0x3054024835501b6 0x3b60d8892b11ea) (w 0xe3475c8afd0711 0x30540d8817c889b 0x106c0a48afd00da 0x90c47a892b0712)) (q (w 0x1414330441b8472 0x18440368bb50302 0x30540d880ed1102 0x113420d839310b2) (w 0x1fd445386bd1682 0x204c11c85a10d32 0x24ac60d828f052e 0x90c352804911ea))) (q (q (w 0x2312076c8ab125e 0x1a9435f87350fca 0x24bc07689310532 0x21fc49488f3126a) (w 0x2cc46e80490626 0x119c0f5865681db 0x28346be860304fe 0x16643fa87f90f6e)) (q (w 0x26041c8838f1266 0x90c30c887f1252 0x119c3e3860c8473 0xb5c6be86030d6a) (w 0x16643fa8ac70f6e 0x186443f89291266 0x8e414882930486 0x16645ff87f48837))))) (q (q (q (q (w 0xe3c35a87c71266 0x8e414982910836 0x24a4496892f0486 0x8e630c86a510fe) (w 0x204c30880391101 0x260414782971ade 0x24bc02485e318f2 0x2e1476a8bb48073)) (q (w 0x22043088ba910aa 0x21642d08b830b8a 0x178c63c80390726 0x1a9447a892b0472) (w 0x1a9463440398092 0x1f8476342398532 0x33dc35a82e1052f 0x180c13f8219009e))) (q (q (w 0x1edc5478a0d076e 0x1afc3fa87f90e6a 0x24a447989330b32 0xe441c7824310fe) (w 0xa64331892d1302 0x22ba20dc92f1262 0xed439a86f90e42 0x24bc12182990d4a)) (q (w 0x39ca226c049029e 0x185c650847b08ea 0x305429786970c0a 0x19742e785e90d02) (w 0x16845c1888118f2 0x53c226839310b2 0x8e420d88f51256 0x1a9402480391262)))) (q (q (q (w 0x113614c8ec2829f 0x6c422c8cc313fd 0x1c4409849b0906 0xfc45808595182a) (w 0x14bc2198c6f0ab6 0xcc433f86850cb6 0x1be45018735076e 0x79c105827f0e02)) (q (w 0x23d449585c70b8a 0x24c414c80490d4a 0x128474b44758072 0x1be43e5862b0936) (w 0x367c0f385c304fe 0x173c2f48bb50cee 0x12435288f508ea 0x77c01c89310532))) (q (q (w 0x172e35286fe88eb 0x189c3e98c651b3d 0x9fc0f385c70b9e 0x168423a86050b96) (w 0x77c226839310b2 0x90c11c841b029e 0xe44988299125e 0x1a9402480b301da)) (q (w 0x17444dd403991ba 0x17a42ab86848167 0x1edc30140ed86c6 0x8e62cc814f8fea) (w 0xe646e81a10071 0x106e1808307064d 0x318223acceb17d9 0x155e0748cad001a))))))) (q (q (q (q (q (q (w 0x367a2e5c44b1571 0x344c2e346ff83fa 0x4c404e47018486 0x1f4e03681808e43) (w 0xd647558e651101 0x21fe024803906a6 0xf0c1e382bf1d55 0x399243fc03910fe)) (q (w 0xd4c1ac8881143a 0x2872453c0490072 0x229c1e183c7057e 0xcec42748a78072) (w 0x22be03e88da9157 0x2fb2462c2ab12cd 0x17bc46849ff8d62 0xa2c0294a7390e2))) (q (q (w 0xa3c0f3827b1573 0x306e14f83b697ff 0x1fcc5bb4c55866e 0x1640bf47f38202) (w 0x31a6044891e98cb 0x35ba63dc3330d5d 0x207a66cc26f04ce 0x178c4684d1380f6)) (q (w 0x11040214dd1919a 0x2044250881e8883 0x5345854d4d9a9a 0x12b429b89689617) (w 0x248a6ecc5930b22 0x2244924e4d8112 0x39ce29c882e9cdb 0x18f273bc4a3122d)))) (q (q (q (w 0x39f625c85ef0586 0x20b273fc0891241 0x20ba069ca9b01a6 0x1ff254dca9b15aa) (w 0x45c1964ad586c2 0x3a2e1578e4e9d0f 0x396e0f2800f1cb5 0x3a3e32e83690d01)) (q (w 0x15a274bc07b1015 0x21aa74dc7830a1a 0x119459b4ea39422 0x3aae1128c5e9d4b) (w 0x139c23180851b75 0x10a42b4856b09aa 0x1fd44cf8b131466 0x22446ddc14d0aea))) (q (q (w 0x258c4318949120a 0x272474d8b389d63 0x15d45854e9b9626 0x1dcc2b085149617) (w 0x3ace4e48b131672 0x39722c0c9530b01 0x12844d04eb78112 0x116e030845a9d73)) (q (w 0x3c765c1c7064d 0xa646984ecf8012 0x3b6635387c09da3 0x15e62bc85770e95) (w 0xf3c47b880f1209 0x3b7635288dc920b 0x367a76fc15b1d35 0x169c3364ee18406))))) (q (q (q (q (w 0xe440e84ee38b56 0x3b963a483450692 0x231a773c5e30d09 0x1d02774c9270202) (w 0xf4c2e24eeb82aa 0x12a44d043d987b2 0xaf47054eed8a6a 0x3bbe037809c9c17)) (q (w 0x28cc778c4630ad5 0x3bce2b987f5133e 0x50277ac06d02f9 0x4c44b4ef78232) (w 0x1c0b248978012 0x12e47054ef9800a 0x3bee03781789c17 0x3bd277ec65b0d01))) (q (q (w 0x330c6c04ef5874e 0x3740bc4eff8906 0x3c0e06d813c9e03 0x3b2a767c7fd1d9d) (w 0x197470841cb8396 0x3c162b989a49d97 0x2ce2783ca9f12c9 0x24244ff4f0981f2)) (q (w 0x321a4ffc299129a 0x1b340824c8786be 0x1a7c14c8e1e8d9b 0x33ac5528f089e17) (w 0x10fc60a4f09810a 0x272786c141027a 0x3bfc0be4f0f80ca 0x6a40d788009dff)))) (q (q (q (w 0x15ac5e085689e23 0x3c4e0f88dec9783 0x1a9419d85370ce5 0x3c5e1fd85c09e2b) (w 0x21a2566cacd0d09 0xcec49248ab9156 0xcec7104f199186 0x4c3ce4f1b90e2)) (q (w 0x2eba78ec00f0012 0x127c4d04baf8352 0x4c3cc4f1f8a6a 0x1932790c00f0012) (w 0x2eba791c2dd099e 0x23dc4d24baf8d4a 0x2692792c9371106 0x3c9e44a894d1212))) (q (q (w 0x2cfa794c5710e95 0x228a63fc3f318fe 0x13243a04f2b9a62 0x145470985169e5b) (w 0x1d2c2eb8c109c27 0x3c2435985710fbe 0x384c0c380f91626 0x1f9429b80850102)) (q (w 0x30463fb876f0d7e 0x2c4c2c681851de1 0x1e445198c110ae6 0x304629b86bf0fea) (w 0xe2a778c19510a1 0x2e2a53ec64d14fa 0x15d44284b8b8486 0x3cbe3078ba89e13)))))) (q (q (q (q (q (w 0x60e267818310d5 0x564798c4510ad9 0x3cd61308e5a9e67 0x256279bc1f11ba5) (w 0x247279cc91f18b6 0x5cc4b24f3b8112 0x22448b4f3d92c2 0x6540cf88009e7f)) (q (w 0xe841ce8e209e83 0x3d160db83c49e87 0x32ea7a3c24312c1 0x4c7674cbb873a) (w 0x77c1654ecf83ca 0x6dc61c4f4983b6 0x3d2e0ca8b2c9873 0x344a7a6c4b10c75))) (q (q (w 0xaec1e04d138d42 0x6840cd882e9e9f 0x14e40798eb29ea3 0x3d4e1d28d3e9d67) (w 0x22127aac07b0ffd 0x3d5e009800f0012 0x66c3ff82b91cad 0x2c2c4344f59833e)) (q (w 0x6544124f5b9286 0xb140dc4f5d8336 0x3c827afc3c30782 0x151c4924f21929e) (w 0x250a7b0c089106a 0x24e47ab4f6382b6 0x3d961ab8aa09eaf 0x3d9e72b81a51e39)))) (q (q (q (w 0x357a6c5c0891b15 0x1ffa7b4c2bf036a 0x281a7b5c19f0336 0x69442f4f6d86b2) (w 0x367a0d2cf671cae 0x33ec3fe4f678836 0x3dc61cd85809edf 0x3cc5f3cbe70fed)) (q (w 0x2bea7bac49b1ee7 0x126c5f34f77836a 0xe6c7ab4be79342 0xe8c6034f79873e) (w 0x262c2798b78980f 0x17444d684a908d2 0x3dee3878b130fee 0x28464358a111309))) (q (q (w 0x66c04489171246 0x2f9a7bec0f30a72 0x3df407985390336 0x14b40188cda9efb) (w 0x6d443f4f7f865a 0x19fc2a785f090ff 0x3cfa5d6c35d175a 0x9a40bf4f3f930a)) (q (w 0xf027c0c39f0782 0x9b615c809f04da 0x28da7c0cf810371 0x1e9c2954f838972) (w 0x3e1e0da889e9f0b 0x114119843f0a55 0x1ec0ad88148467 0xfb42ae4f898316))))) (q (q (q (q (w 0x3e363708f889f17 0x2ce261bc39f186d 0x208257ec87f15fa 0x2aea7c7c9230946) (w 0x3e4e4978f918486 0x125c29584f71545 0x16d459784131a06 0x12fc1364b2f9456)) (q (w 0x15741f783ed0ffa 0x14b42938b1f13e2 0x9b619482e70196 0x27c62098d031f09) (w 0x340c3d38c4f1365 0x36523d3c5b50826 0x27c24d9cc610416 0x390467a49f18b6a))) (q (q (w 0xc467a4e4198c2 0x3b827c2c87918c2 0xc8c2fa4ee183b6 0x3c8475c8e5c9f2b) (w 0x3e661ac8ee09f2f 0x1aca7cdc5c30b6d 0x13ec2db4f9d810a 0x14aa7cfc413174e)) (q (w 0xe847a74fa18826 0x1ff40048af69e9f 0x3d6c6038c569f47 0x15bc58d86969f4b) (w 0x1b644c587910b22 0x301c3178f890dba 0x7242e78f5f0782 0x7940048e389637)))) (q (q (q (w 0xe747674e39801e 0x5cc7a78fa51636 0x2c6e0e485af1f32 0x184415d83fd0f9d) (w 0x5cc710894302b6 0x1f3e57e8e6e87fb 0xcc41a9864107f9 0x173c7cc80e91636)) (q (w 0x4460a43fd8392 0x36547af862f0d2e 0xe741728de5060a 0xca419687fd0416) (w 0x7242f285af1e9e 0x208c25c89248bcb 0xaec31d807b0112 0x2bf60b98e210c22))) (q (q (w 0x179419883530c82 0x3e640e485cf07fa 0x37941628f8887fb 0x3a406182e7073a) (w 0xb04115863c8bcb 0x2c6e13a8b71064e 0x1b1c01a81cf01a9 0x2a425787610d82)) (q (w 0x48421684f502d2 0x179458d83310246 0x22459c807b010a 0x1b4c234861901d2) (w 0xd624d89c90d76 0xc1434b862f0391 0xee206ac39d1bca 0x1c10782c10456)))))))) (q (q (q (q (q (q (q (w 0xca419680d505ce 0x2bf42e7864081ab 0xcc41a983590392 0x26842b7803501aa) (w 0x3df413a83fd1626 0x2f5201ac11b0336 0x2cbc7b040d582b6 0x5cc6c48d5101aa)) (q (w 0x2e5c60782f082d3 0x1ba41ef87af0fba 0x1e9430185ff08ce 0x1fd43fb87b7151e) (w 0x25ac0b4897f0b32 0x14bc30c82751e0e 0x25944aa89111b12 0x15042a2854702e6))) (q (q (w 0xd60cd811b006a 0x128448b8b0b10ad 0x56c48b4169938e 0x2184585893a8773) (w 0x10b63708f3e87fb 0x149c29684330ab9 0x15762e8864089eb 0x10b22f2c35d1ec1)) (q (w 0x204a360c0e90336 0x2c2c42c807b180e 0x27a477e46c7924e 0xf544db46e189c6) (w 0x2bf620987e913d3 0x4443708ba70a96 0x1b1e0748a690d8e 0x3a436387a70f9d)))) (q (q (q (w 0xd647ca46c78b42 0x1b042d086c706ba 0x1b0601a8f7d0336 0x1e442c881690b29) (w 0x349479f8c070db2 0x364471584e282d3 0xae40dc46c78196 0x2f462e8c0914b6)) (q (w 0xb9c3fe868d018e 0x31ac2e18c790cfe 0x3b8436385270a5a 0x28ac534832d0652) (w 0x3df408d8e8d0373 0x3ae448a46e18d82 0x13e434b47cf9262 0x138c0ef839d0c2e))) (q (q (w 0x32c6c882e71a1a 0x77c1ce8da29617 0x31c7c08bea9637 0x2c6c17387fd04da) (w 0xfb4280850309fe 0x3b8429384f507de 0x1b84585832d0652 0x1b0408d82750652)) (q (w 0x9b67be80351d1a 0x146e28d8d7b0b89 0x1a5c138826b1a4d 0x13e400783a10dc3) (w 0x343427184bf07de 0x2d1c34b49b39366 0x26cc26e83f10c2a 0x3adc1d081e11456))))) (q (q (q (q (w 0xd4c28d8c4f1996 0xd742fa820b0466 0x1b8228dc3590b42 0x2abc1f684ff097e) (w 0x149c29684f50866 0x8cc75b83a10a36 0xd4c2d085f50416 0x3a34136835906ba)) (q (w 0xd47be819b0236 0xa3c54a42338d82 0x2e2c62e82430e4e 0x6e450e892f124e) (w 0x79c19482cf1dc2 0x21347c941b9865a 0x79c0dc89f1143a 0x6e62d08ee1065a))) (q (q (w 0x3e4c4d086230c81 0x27c40f38931126a 0xcc41ae83590bea 0x46c36082330372) (w 0xd42d08f7d0336 0x170c2db8d8a8373 0x1a0432e865b1b3e 0x46c7b0852f17ea)) (q (w 0x39ba119c11b0bca 0x1a344408c5d0572 0x3b84340865d1f3e 0x146e3d38d8884db) (w 0x9b629785a104da 0x8cc136835d0a35 0x3df408d85a10372 0x1b1c7bf41b9806a)))) (q (q (q (w 0x5a60b480e90652 0x3a41948b0b1efd 0x24720b4c169085a 0x271c32080890ba2) (w 0x2c4c6a68f871cda 0xd741ac8f971342 0x1f3c0b4833106a6 0x2dc400382e682d3)) (q (w 0x19746cf822b041e 0xd74115cbf50d02 0x9d40b4852f1ec2 0xd47be819b0236) (w 0x15dc4ea41698372 0x16f42dd885903e6 0x35f4409861d10fe 0x1edc3d284ad094a))) (q (q (w 0x268458985990952 0x24c449787f50fee 0x8ce4948933125a 0x2dc45d6865d05cd) (w 0x8943468c5c84db 0x9b40ed8d9f1ac6 0x375c397426d8222 0x10b64b1894110ce)) (q (w 0x16942748f9d0e95 0x192432581c507a2 0x2a3c4e384a9085a 0x1fd44d08b130102) (w 0x89462e838d0746 0xb9c57180a7041e 0x193c32e8d9108c2 0x28ac1678d6318d6)))))) (q (q (q (q (q (w 0x8cc1368329065a 0x9d40cd8a690456 0x22dc3a5426d890a 0x26b44bb897509e6) (w 0xff477184a90ba2 0x301c0428f5b138e 0x1afc3f28f8d1672 0x2c4c23487f70f4a)) (q (w 0x34658442d9342 0x2b8c27a8cf507da 0x10b407483291616 0x9d411989a10936) (w 0x66c08d826d090a 0x2ce404288b684db 0xbc4262852701d2 0x119c3a4874b0fbe))) (q (q (w 0x1edc5478d7d0c06 0x3c1c4b287f50b32 0x25ac488889d12aa 0x8ac216cd8912fe) (w 0x14bc2a085450a8e 0x9d40cd811b04da 0x2abc71386608457 0x13d60da817a84db)) (q (w 0x3d6c4e3855d07f9 0xe8c27a43fd9626 0x3e340a480cf07fa 0x27243698b390242) (w 0xff60cd8b130ade 0x3e8c00686151961 0x15bc34b85b11c82 0x23ec6dd885e89eb)))) (q (q (q (w 0x16047ab8ee3110e 0xe8c1d08f431f46 0xff4074826d09ea 0x268458987e50936) (w 0x9d40cd82330d7e 0xd641a98331090a 0x10b2119c22b06ba 0x14bc2a085450a8e)) (q (w 0x5a4115835d0466 0x66c08d82750372 0x367a01ac0351efa 0x147c57f41699f36) (w 0x32f444b41b9805e 0x8ae0cf8f411032 0xb2a119c4a11069 0x30dc1df42cb84d6))) (q (q (w 0x27a424c43fd8366 0x13d60838b0e885b 0xa6a28dc03f1579 0xc4107429b8ba2) (w 0x17966fc8b708aef 0xd6472b8f871ea9 0x301c7aa46c186a6 0x1b041d18bf9006a)) (q (w 0x1b0601a83a317f2 0x20ec4228dbb1071 0x20947ae8831104e 0x2aea01ac0350d82) (w 0xafc78e46c799ee 0xf1c57d885f073a 0x6340ca8f410786 0x2cb44c2885a8dc3))))) (q (q (q (q (w 0x90c758893c8f9f 0x62419482cf16b2 0xd6c36087cf01d2 0x1b844e486bb006a) (w 0xd601a835b0d82 0x3c72360c5991081 0x14e449846e190be 0x12b4432484d9086)) (q (w 0x17c35448019002 0x225e1cf8a3e90ff 0x38a2239c4731b95 0x9c424049b3846e) (w 0x27a60df8d588903 0x27124f8c9471a6d 0x1a6c6b449c58d46 0x28fe7ac8f50943b))) (q (q (w 0x297a14dc69b0535 0x169c6224a5f9bf6 0x2bee0638e2e952b 0x3a82305c5a90c15) (w 0x16a432b4aff8386 0x29666fd8a588caf 0x2a223f3c69d0fcd 0x7842614a898386)) (q (w 0x184e0f086128987 0x2de2399c1d90e65 0x1a745a14b0b9dc6 0x2c6e34f8e1e961f) (w 0x3592309c2bd0c25 0x6ac4794b2f87d2 0x24fa5a1c3cb121a 0x99472d4b47943a)))) (q (q (q (w 0x20042568e0896f3 0x200658989a1138e 0x18ea5cbc1511825 0x3d246f24bad8c22) (w 0xafc6c64beb873a 0x2fe60a8886297eb 0x2cb2607c0f31659 0xe6c1df418f831e)) (q (w 0x21ac1fd893a9827 0x303c4324c458a2e 0x303c4304ccb9086 0x24c2686c92d107e) (w 0x303c4344ccb9996 0x1ffa607c935108e 0x2862692c8131ee6 0x9c4ea4a19873e))) (q (q (w 0x34de5bd8d278b7a 0x2e4e1e983e51725 0x24826acc1fd0505 0x174c4d24d6580fa) (w 0x12b43ff4d698baa 0x76c37f4d8b8a8e 0x36360a583868dff 0x250a5f8c52f17e1)) (q (w 0x12625a3c93b168e 0x14a6d1c3d307aa 0x2ef45b84dbb806a 0x2ef61678b8a96e3) (w 0x372e1c6823b0709 0x395c4d08f751f2d 0x34946a64dd79102 0x280c4d08b010936))))))) (q (q (q (q (q (q (w 0x3532692cd891392 0x210c4d080f317ce 0x6346c48d251262 0xe7415983c09a4b) (w 0x6346c48dd71a4a 0x34966dd8d9d0dfe 0xd34254871f0af1 0x194c4ba85bd0432)) (q (w 0x17442ae89a10b22 0x2ac42cc8ee31326 0x160472c8f211c42 0x262c4e48a030dc2) (w 0x38821a6c7f70f4a 0x24b238fc8810a6e 0x1aca3e6c5370f9a 0x3e42bc892d80ee))) (q (q (w 0x14d47a58dd901fe 0x24444aa88691046 0x24c26ecc935113a 0xa3c6ec85370f9a) (w 0x200438f839d0782 0x63469281b70366 0x29c44e48a030d76 0x36ec6ce86ff0ff2)) (q (w 0x303c2ae8d0c8f9b 0x2c0440d4c0f9996 0x36244e48a030aba 0x26842538f269a1b) (w 0x175c2ec8a8d0ca6 0x34344ad8967103e 0x1fdc4c58ebd0c82 0x2c0441145d79b12)))) (q (q (q (w 0x303c0da85d712d2 0x6346c48dd704a2 0xd644e48a030d76 0x1f34198835306b6) (w 0x25a429b89308baf 0x395c0cd8dd68f9b 0xacc7a0834c981f 0x46c1e183c70746)) (q (w 0x2ac42ae8c0f0662 0xea41898a631c42 0x36ec2eb8a1b1b0e 0x303e15683c6869b) (w 0x286c6c7834d1e41 0x1c7c2eb8d871b76 0x175c6c78a1b1b0e 0x194469b434d9b76))) (q (q (w 0x39642e889930b32 0x26922ebcab10b02 0x194c328888d1202 0x26742ae85db1c32) (w 0x9446ce83310c82 0x11a425084a90bae 0x262c7718b131342 0x250a38fc7f70f4a)) (q (w 0x208c0da88690aea 0x280c0c68b131602 0x944ea4d0d9392 0x16642b889850b76) (w 0x34cc40e88150ba2 0x11a425084a91346 0x1aec58989a11602 0x3b8c3d289c91406))))) (q (q (q (q (w 0xacc1d487f71316 0x298c686871f1bba 0xd346dd8509031a 0x2a3432988768e3f) (w 0x36741988641133a 0x3ac4964d0d84a2 0x15c44c2874b01de 0x12ac0d9893f1086)) (q (w 0x3774159881f1002 0x11a435d8d0d1e42 0x2c4c4d087e51392 0x25a44ad89670d7e) (w 0x1c7c44a8909129a 0x1c7e0c68dbb14c6 0x128425484a50bad 0x16ac4c587a517d2))) (q (q (w 0x17444d687f70d7e 0x363c5588e211e42 0x142438f8d871436 0x31022ebcdbb069a) (w 0x2104596859901d2 0x1c7e2978d4f108a 0x20061f981e714a5 0x43c1ad852b065a)) (q (w 0x310c03e89d4925b 0x362c3ff80270792 0x16640da85bb0b7a 0x2114420883b0e3e) (w 0x14bc28485d1125a 0x150c29f8547031a 0x1fd43db89c90d76 0x24ea38fc7f70f4a)))) (q (q (q (w 0x6cc4d1886117e6 0x175c38f897f036e 0x170238fc34d031a 0x13141f9864d1a2e) (w 0x35424d1c5270a56 0x2fa6074810f130a 0x1aec54787a51346 0x16644e487f50fee)) (q (w 0x1c7c4af896b12ca 0x6342eb852f069a 0x79c4d489668e3f 0xd6c295832d07e6) (w 0x256c4b08983021e 0x1e944964c418a5e 0x38842a38e570fee 0x361c50d8d8f1562))) (q (q (w 0x175c2978c410e3e 0x374a1a6cdbb069a 0x79c65645d783ce 0x24b607489a28e3f) (w 0xad466a8dfb1bbd 0x39921a6c34d1b76 0x298c71b4c418742 0x34361a68dbb0b42)) (q (w 0xd346868a311b75 0x28c60cf8b00869b 0x2dea686c2bf077d 0xf5c5c94d1787e6) (w 0x16644d143e187c2 0x27c03281ba9727 0x8a41074d258146 0x353e768827e9a6f)))))) (q (q (q (q (q (w 0x36526c5cdab092d 0x43c5c94d8f821e 0xcbc0658c609727 0x37662508d569baf) (w 0x15cc25480851dd5 0x2c4c3878b390ca2 0x209c41d8845135a 0x2f6a6f2c8391062)) (q (w 0x2d4446f4bdb821e 0xd2c6f24df981d2 0x2d4449d47378e6e 0x1cdc5a88d509bcb) (w 0x14c1a68df91bca 0x245a39bc0e9008e 0x2245f38df996a2 0x1cdc08780390a6e))) (q (q (w 0x1cde029834d01d2 0x1acc704c4a91e51 0x151c07585950b22 0xd142d48dce9c3f) (w 0x12944ba89770692 0x278c3d289c51ad6 0x1fdc22687350f96 0x373e2e882990d7e)) (q (w 0x104713cc151de9 0x33d2714c09d1bd6 0x304239bc00d0e6e 0x3a4087803910d6) (w 0x305478083f09c57 0x4471484b70966 0x21446988e2980ca 0xa6c4058f51032a)))) (q (q (q (w 0x238c47286bf0f96 0x1cdc0d0818d00a6 0x38242ca4e2f869a 0x1b3c08285371dbe) (w 0x20470f86b30006 0x1afc7798791010a 0x237c367c15b16a2 0x238446b80530626)) (q (w 0xd3443a80a710e6 0x3bd47a9817a9c13 0x238c01f8041182a 0xe9c0bb4e1f91b2) (w 0xd541af801300da 0x214406b8e1f027a 0x3d446958107032a 0x238c43a8e09031a))) (q (q (w 0x26b2704ce2f069a 0x16a429f8f7b0ca2 0x12a46b589751b9e 0x1fdc05987cb0f4a) (w 0x35ae2e882990d7e 0x373e06b81b10279 0x1b3a720cd6b00a5 0x2514480888d0626)) (q (w 0x39043c6893b014e 0x38be0298e091c5e 0x3bd40bd83a50025 0x6847174e41982a) (w 0x32544734e099c12 0x3ae424d88db0926 0x238446b870f1ef6 0x32563fb87a50ba2))))) (q (q (q (q (w 0x160c31285f71729 0x14fc2e8856d0ad2 0x16ec46f85f78a86 0x14ac29383f3098a) (w 0x151c01c882f021e 0x1e9464a852f0a6e 0x27243fb87cb0f06 0x174447088d70d7e)) (q (w 0x32560a4805f11ca 0x21cc47088d70d9d 0xe2367c8df014e 0x38be29785370a4e) (w 0xc4c64a86cf10e9 0x38ac67a46cf80a6 0x1dcc43988e111ae 0x325647280531392))) (q (q (w 0x161401c8bbb0ad1 0x1e0c64a852f0a6e 0x347a888df1392 0x2bea2c2c6cf0292) (w 0x3d440b08dcf007e 0xcc414d880b0182 0x38bc35f86410f96 0x161443a80c10192)) (q (w 0x14c47285d10d9e 0x1d2461889c48537 0xe441c785710952 0x2c4c3878ef30e6a) (w 0x27a2c2c6bf089a 0x1612367cb491a6e 0x35ac4a28901111a 0x324717893b00a6)))) (q (q (q (w 0x5246b5878d0182 0x14c1a68e090536 0x2f6c41445858e6e 0x6842c247378182) (w 0xa6e1a68e090536 0x2bc1c889ff0d8d 0x3d1c5c5838905de 0x2534484889512c2)) (q (w 0x16160ad86990d7a 0x38ba363c1b11c51 0x271c7608b13098a 0x2042c249ff90ca) (w 0x23a449f8b51010a 0xa6c4ad8053069a 0xd3414d88e90342 0x16163618a268537))) (q (q (w 0x2c0404584a90ae2 0x1e4475c870f1626 0x17dc68b4afb8d7e 0x38bc01c84c50a56) (w 0x3bcc57d852f0a6e 0x2d440ad80e9003a 0x1afc3e588e111ae 0x1fdc3d289c90f06)) (q (w 0x17de02388e511be 0x1ad44c0825f1439 0xd14279874b135e 0x25dc2ae89ad0692) (w 0x1e943e585d112ea 0x1afc3f28ee30fee 0x2bec00e8de4943b 0x12a450e89011276))))))))) (q (q (q (q (q (q (q (q (w 0x1c3c5898ee3094a 0x13ba57dc6bf0fca 0x79c6304bbb9cf6 0xe3c1c34c3194a6) (w 0x1a9c4f180af135e 0x15a4513874b0b06 0x37940ad801d1de6 0x223448089451276)) (q (w 0x14ac26283f31862 0x150c01c8be91c5e 0x2bec29785370a7e 0x1afc023800d069a) (w 0x1af44e487830d76 0x17dc3fb87a50d32 0x161404545f7869a 0x9d42fb45858952))) (q (q (w 0x12a450e45f78536 0x28763878b13094a 0x125c1f9871f14a5 0x1c3c75c849b11b6) (w 0x375a618c7f70f4a 0x444717852b1002 0x14bc29b80391003 0x1fdc3d288751862)) (q (w 0x20a66c788289863 0x14dc2a380391002 0x1e946188a1d0a5e 0x33452548018fee) (w 0x1345ac8389059e 0x3fc41f8d410d66 0x13a4513874b01e6 0x145c28980e9098a)))) (q (q (q (w 0x12a448e849707e6 0x1dcc35e849b094a 0x1a643878b131d72 0x240444680391392) (w 0x33605388e5128a 0x414321834b1339 0x13456586cb16b2 0x57c2b8856d144e)) (q (w 0x2bec49d8de50002 0x1e0c58989451202 0x1c3c25484a51392 0x126c48e8495088a) (w 0x29c13a870f1d72 0x239418980cd0a12 0x6c40bb4001869a 0xe345b2881a819b))) (q (q (w 0xecc55888610546 0xcc41aa8ec1076e 0x394449d87350f06 0x32c35f89c903fa) (w 0x38bc6eb84c5017e 0x14dc4bf8039021e 0x2004472878d0002 0x62fb829b069a)) (q (w 0x74c0eb811b06f1 0x14241f088290396 0x151c39b8d94817f 0x21d43c68a1d0a6e) (w 0xde678488de820b 0x3ae424d8d8b1239 0x3240608e2f0e1e 0x17dc4008001020a))))) (q (q (q (q (w 0x1e4a365c34d0536 0x23943658e510662 0x3040648e2f1002 0xa6c1a68105018e) (w 0x3bc2000c0010bee 0x63474881058342 0x17de17383010606 0x14dc28a81a1149d)) (q (w 0x1cde0d088da8d97 0xcc42fb89d90d95 0x34ac01c85370aba 0x1572400c9c90ee6) (w 0x79c19885bf187e 0x17442fb8c610652 0x34fa414c7f70f4a 0x68450ec8e31c4e))) (q (q (w 0x16fc1f9852b0aa2 0x34ac0c681e703fa 0x293e7a8810f020a 0x3d44400810f1051) (w 0x68447248019a56 0x21d2400c8011053 0x20064008acb8342 0xfc0208a6b1c81)) (q (w 0x15741988dcf0282 0x35c00a80390a6e 0x13d4527832c94d7 0x2bee7a88107002a) (w 0x15745278dd71c5d 0x29ac57d833106aa 0x542e887f70f4a 0x3d4408381051a56)))) (q (q (q (w 0x2004414834d031a 0x2006000829b069a 0x27243b980e90d95 0x3c340c04a4f8072) (w 0xb9c0f183010606 0x34008818d0652 0xcc452781051ea2 0x293e01c85370aba)) (q (w 0x239c46f8e2311b5 0x126426281a114d7 0x79c2df83f30a5a 0x3d440878331065a) (w 0xa3c75785be95f7 0x162c295862b07e6 0x43c57d855d0a5e 0x1f2c3c187a5149e))) (q (q (w 0x174435f89c90fee 0x15c02e88291ea2 0x1572527c14900be 0x32471788291362) (w 0x293c56580c70182 0x414d834d1002 0x3a44c2893e8003 0x27fa400c9c90d76)) (q (w 0x26c649f89c90f06 0x1b1478f84ab0115 0x3e435986ad0e96 0xe4443b49ff803a) (w 0xd2c73a8bd90c82 0xeda527c6bf0e6a 0x23c25589811dca 0x3c82047c6bf0e6a)))))) (q (q (q (q (q (w 0x3bd405080db055e 0x207c03281b102f2 0x126c5278843011e 0x2c4c387856f0ae2) (w 0x2bee4a68909112a 0x91c43b85fb0b75 0x266c1c58391071e 0x14ac2b680af07e6)) (q (w 0x1d2c26286f70d66 0x150c3e68e2f0e92 0x2bec2fdc52f0a7e 0x56c779801d1362) (w 0x225413a893f16a2 0x1e0c023894d1212 0x1e9434c86bd1392 0x20041a688e90fee))) (q (q (w 0xfc6e7480192b6 0xe947628f210662 0x6c477a817b071a 0x23c421881f01ae) (w 0x2d442b880e9149e 0x242444a893f138e 0x1c3c234856f129a 0x13c60249b19626)) (q (w 0x3bcc2b6801d088e 0x166449f8b5102b6 0x259c71789a3098a 0x150c4c187cd17b6) (w 0x26c429785370a7e 0x1fdc3c18a8f0f4a 0xd3447489c90fea 0x1e64053894d112a)))) (q (q (q (w 0x263c64783f09307 0x260a4d8ca5d002a 0x44ad829b1002 0x3c1c68e149003) (w 0xfc14782a91302 0x207c0d8809d0142 0x126c527808f1086 0x2c4c387856f0ae2)) (q (w 0x253c4a68909112a 0x1e94074801d0bf6 0x2ce477987830d7a 0x9d44e486990fee) (w 0x242444a834d11d2 0x24fc0b08047129a 0x256c14d80570292 0x1f322fdc8010002))) (q (q (w 0x259a3e6c52f0a4e 0x27fc027856d099e 0x242444a82751262 0x24fc7798b39129a) (w 0x30f24c1c9c90f06 0x149c24a89b10276 0x6c44c18e3119b6 0x293c0478843103e)) (q (w 0x2c4c38785710936 0x225449f81611de6 0x5244a7894d1212 0x30406487cd018e) (w 0x256c40085fb0f32 0x414d834d11d2 0xd3400088e90342 0x17542e98f048003))))) (q (q (q (q (w 0x2c04315899f09da 0x1afc3e58791095a 0xd1c67b8bc88537 0x2494363884701d6) (w 0x22744c38089010a 0xa644ab89551222 0xe4402389691176 0xa6c41188ed071e)) (q (w 0x2554488889d1286 0x1a6438189c90d76 0x21a4226838f0722 0x1cd44e28299175e) (w 0xd3447689690d7e 0xa6e000895f1176 0x9fc2ea8a9f19fd 0x33ac67b87c503a2))) (q (q (w 0x22740ad8ef30102 0x1f2c05389551222 0xe4434c87030d7e 0x22ec14c844d071e) (w 0x1ec44a1834d11da 0x44af89690536 0x139c1768e448537 0x2c4c779899b0952)) (q (w 0x5445f98ec10766 0x1cd41c98575175e 0xbb64e487830d7e 0x18ac08e85d51445) (w 0x1f2c3c884ad1602 0x17ee058856c823b 0x1b1403186ad088a 0x474411808b00ca)))) (q (q (q (w 0xca41678b590476 0x261c0ad80e9003a 0xa6c13a8313090a 0x27243c186bb008e) (w 0x25544a182ed10d2 0xe3c1c8889d1222 0x1cd41db83311302 0x23b44b4895f0d7e)) (q (w 0x35a208ec34d0002 0x359c31585730ae2 0xe3c08e89250942 0x244444e89810722) (w 0x1e441a688ed12aa 0x25a44af86bf0f96 0x388208ec0011286 0x1b1412486e505d6))) (q (q (w 0x12140458e8b0512 0x11c13a8955113a 0x2f845d246ad9046 0x15c44e4875d1e3e) (w 0x1b1635f87911ace 0x10744f78437013d 0x14bc36280390a56 0x7435689251d72)) (q (w 0x208c032898701d2 0xa3c151829d0542 0x250c1768869023a 0x23b44aa8911113a) (w 0x272435d829b069a 0x476000896912be 0x1ad2176c4ad0b09 0x133c4b545858722))))))) (q (q (q (q (q (q (w 0x56c35484450ada 0x250c4e48783126a 0x322422346ad8002 0x359c298855f0d8b) (w 0x3ae478f83fb174a 0x22744a186ad124a 0x4743d880a712aa 0x1d7435f8791126a)) (q (w 0x25a44af89c90ee6 0x2fc42b446ad8002 0x1b1e4e487831626 0x191435a85d50b75) (w 0x2d6426c8391071e 0x1343b1856d1766 0x1d2c51389d5009e 0x27243c184a905da))) (q (q (w 0x3292176c7f70f4a 0x13144d1856d0b32 0x2684297852712d6 0x74363857105da) (w 0x3bcc3c18a8f0f4a 0x27243fa87f716a2 0x23b44aa8911113a 0x44428480a7069a)) (q (w 0x12144a182ed82b6 0x111a372c96904ea 0x25cc2108799810e 0x250c2db83f3083a) (w 0x359c26e852f09da 0x1b944928cdb1d72 0x1afc4e487910eba 0x1ec405386ad0222)))) (q (q (q (w 0x255444e829b023a 0x476000896912be 0xa6e59c80e90d8d 0x3fc07c85710e81) (w 0x250c77989871dbe 0x5244aa8911113a 0x3bb44e486bb008e 0x52414d46ad926a)) (q (w 0xd34476811d0d5a 0xa6e000894312d2 0x3ae44d0842313a9 0x268c0f3852f0b82) (w 0x25544b2859918c2 0x1fd4547896b0a12 0x7407487f70f4a 0x1ab4006895f16a2))) (q (q (w 0x15c44b4834d11da 0x4744a1829b0ae6 0x3a45dc429b8002 0x1ab659c8ec51336) (w 0xb8a372ce9b1269 0x2ecc5ac84cf071e 0x1acc027804d0ada 0x15c43a4874b0e12)) (q (w 0x1e0c4c386e501fe 0x27247798eed0d76 0x2554488889d126a 0x1b964a180a70292) (w 0x3043e6c0c715ed 0x474000829b0f62 0x200413a82ec9003 0x250c3728cdb090a))))) (q (q (q (q (w 0x23b44af89690626 0x1ec406480c1069a 0x684000811d0536 0x61a6800111da) (w 0x126c08ec9d30355 0xfa427b8dfc8537 0x71432642ed89c6 0x1d2c35984f78386)) (q (w 0x6ac07f80f907f2 0x1802372c4cf10d6 0x2e4c41747b18c0a 0x200647288eb11ce) (w 0x239a4b9c4cf15e1 0x260e47288eb1352 0x22241db828f14b1 0x226460848899306))) (q (q (w 0x180c59888da93df 0x239c12185990112 0x3406a8cf49447 0x1ec25c880a94b3) (w 0x2c9a511c8eb1446 0x145444c84010846 0x21ac4ae886b0a2e 0xbb61768cda953f)) (q (w 0x1dcc372889913fd 0x15c43fb8a7b1392 0x11c578cb130ae6 0x22344ff4afb84ea) (w 0x2d0c7718a9f15f6 0x1dcc4c585710ae6 0x27243fb8b130e1e 0xe429b8275008e)))) (q (q (q (w 0x219c4d4886095f7 0xb9c181817f10c6 0xedc1c683310652 0xfcc14789831302) (w 0x125424b828900b6 0xbb46308e5303ce 0x15bc2ba849b01aa 0x2bec0068b130e1e)) (q (w 0x21da593c6bf0e6a 0x126c17583c90ae6 0xa241248e531cb6 0x3b141db828f04b2) (w 0x16fc0e283d10cd6 0x1cd43fb87a50b82 0x306a5b2c53f0d7e 0x1ad40458b938692))) (q (q (w 0x1d2c1c8838f0d86 0x3bcc356801d144e 0x24044a28de502b6 0x7f41f78b65111a) (w 0x138c1f9848503ce 0x14ac40082ed18c2 0x14fc2a18be90a4e 0x1cd4593852f0a8e)) (q (w 0x1afc35d87a514f6 0x11c00689c90fee 0x29641a68afb04ea 0x7040e18b588117) (w 0x200644983f08d87 0x268a449c2b11c9d 0x3ccc3724a598a5e 0x393457dc4cf1e72)))))) (q (q (q (q (q (w 0x2c9c14d89ee964f 0x16543fb8a7b0f06 0x15cc2b887e51dc6 0xe435f87910b22) (w 0x14c4e487731686 0x113c2b6429b869a 0x1c2c3538c7502be 0x6ac0128423144e)) (q (w 0x29244ac80a710d6 0xa6c446878d12ba 0x1e0c3b980391686 0x3b8c2ca808b1392) (w 0x16442b985710fca 0xa6e1a686bf0f22 0x252c4208a5d1001 0x288c47249ef9716))) (q (q (w 0xb3c57a89ef1656 0x21e457b852719b6 0xa6c1f080bf0222 0x1a6435e87e50e6a) (w 0x404587f50f6e 0x1afc3c885950936 0x3cea14dc053069a 0x2d0c35489ef964e)) (q (w 0x3e147174a238072 0x14dc01c8be90a56 0x272435d829b0a5e 0x274c43e429b869a) (w 0x1e343c783f50356 0x268424d89c90ee6 0x3b8c57d478d8a6e 0x223479986a690fb)))) (q (q (q (w 0x289c24b8f3910fa 0x6ac1f980250846 0x3b8c24d84cf10d6 0x308c410487d814e) (w 0x21f44758899011e 0x15cc7718b430f1a 0x1dcc3c18a7b0ae2 0x1fdc58989a10fca)) (q (w 0x335412686bf1392 0xa6c01c85370002 0x2d7a047c34d0116 0x1c7c4d4478d888a) (w 0xd34473849707e6 0x112c58c8a6a8e3f 0x1c7c66d88db098a 0x4441a688e70b32))) (q (q (w 0x1fdc53d89c90f06 0x117238fc7f50f6e 0x32b424a87db192e 0x2b241db487d892e) (w 0x7f41988d5313a7 0x336c0658dd71ca2 0x23aa43ec11110fa 0x126c43e88e50e3e)) (q (w 0x2fc35f89a10e6a 0xa6c0478001069a 0x12c4400429b8116 0xcc4444471f87da) (w 0xfcc72881e70fb6 0x14ac26e80cb1bae 0x44414d852f1c5e 0x22c1a6808f017e))))) (q (q (q (q (w 0xd2c29e408b8002 0xc141808696811f 0xfec48b40bf85ce 0x173c68e85bb0922) (w 0x1114302893b0c6a 0x90c2cc82390bfe 0x24f43d287b70936 0x24ec3fb87f51342)) (q (w 0x27a214dc5371282 0x19042de84ab0e92 0x8fc6118877102a 0x181426485ff0476) (w 0xb3c05f864d0c92 0x14dc441893711ee 0x1edc3fb8a7b0f4a 0x14f64a085990fea))) (q (q (w 0x3a46228be7122d 0x245a43ec9c90ee6 0x26a41f983fb092e 0x14f443e832503ce) (w 0x24f441c82eb06aa 0x126c66a8b2b1eae 0x1cd43f2856f08d2 0x237c35f8b131342)) (q (w 0x14dc4a0893b069a 0xe414d80531126 0x3562192c001069a 0xd54194453d8562) (w 0x41c29e801305ca 0x3354595824d1072 0x268439a87e50936 0x14dc49c88df0d7e)))) (q (q (q (w 0xc94006834d0072 0x401c829b00a6 0x20e243ec08b069a 0x126c67a810f1656) (w 0x1afc3f287351342 0x2226000834d11be 0xbb43a9848508a5 0x14fc2a18be9144e)) (q (w 0x1aec44280471112 0x180c2ff84671392 0x90c2cc87f50f6e 0x24dc49d8941127a) (w 0x2b82444c05311ee 0x21e44d18cdb15ea 0x1e944d0849b0222 0x296400087f714f6))) (q (q (w 0x17fc30288890222 0x1edc49e82430b32 0x1fdc3fa87a514f6 0x250449d893900a6) (w 0x28e438f898e9113 0x224e08782ed1346 0x224c41c8d510ac5 0x1e9453d893d0b32)) (q (w 0x1afc3fb87350fca 0x23e41a688df0002 0x158e4a0893b1272 0x310c5468a4f1071) (w 0xca4589833106aa 0x3d5c4d182e50a5e 0x93449e853d0b32 0x1e9453d87b719aa)))))))) (q (q (q (q (q (w 0x1afc3fb87f50fca 0x220c47b834d11be 0x158c088800d1276 0x44a0887d1112) (w 0x32c5be408b8116 0x22261c9838890fb 0x2472449cd4511b5 0x3ce4372856d0896)) (q (w 0x27bc57846e5899e 0x2d0c35486e512ba 0xe41928a9f0ae2 0x5940238d810292) (w 0x27243c187730116 0x268423487f714f6 0x1afc3f28ee31626 0x3541764325869a))) (q (q (w 0x126c0458d81092a 0x35619285631342 0x3c3c383a50d2d 0x33d40fe8cd50512) (w 0xfbc27d805d18c2 0xbb469e84e315d6 0xe40a48bd51c5e 0x3540b281610a6e)) (q (w 0x3561a680010116 0x1e22192ce771029 0xf3c274845d1446 0x290c28983e70842) (w 0x1e0c3b9803907e6 0x11a43fb8a7b1392 0x15c45a189ee8ac7 0x27243c187730072)))) (q (q (q (w 0x125c23487f714f6 0x1f9477180530ac6 0x5840b38b130d7e 0x38bc4d0849b001a) (w 0x22c06a80c10192 0x4029829b069a 0x236a14dc34d0072 0x158e47288eb07ea)) (q (w 0x133c79c8f310dc9 0x248c04189fe8dcb 0x2d0c5a88d8b0dca 0x1e0c3b986c30ae2) (w 0x126c3fb8a7b1392 0x3b8c58989a108d2 0x31f2361c6bf0fca 0x79c32785c10a22))) (q (q (w 0x20e41aa828d0622 0x2cac59c8599074a 0x24ec4a0893d1eae 0x93429e86c311be) (w 0x126c14d827519aa 0x268439a87e50f4a 0x340a486bf0fee 0x5840648e2f0176)) (q (w 0x22c06a80c70182 0xa6e1a680390002 0x79c3ed89d31305 0xfcc728832f0662) (w 0x1afc4d087350936 0xd3471780c70002 0x32414d80c10a5a 0x295a045c08b01aa))))) (q (q (q (q (w 0x26243cd40d5837a 0x239468a88ea8537 0x68446e46c391ce 0x6842b188de8dcb) (w 0x262629b86e48ac7 0x125c04e84371485 0x41403285630972 0x22c000818d1a56)) (q (w 0x2b2c1a680390a6e 0x33ca4e9c08b069a 0x12e424b8a430866 0x41c06b85370ac6) (w 0x3d4469581050dca 0x634000834d13a6 0x68469f46e58116 0xd542fb832a93a7))) (q (q (w 0x274367803f13a6 0xbb403284b91c16 0x414695818d1596 0x28722fbcf51021e) (w 0x4fc1aa835f0aa2 0x35c0878e1f1b9e 0xf842fb81a106bf 0x3d4469581050dca)) (q (w 0x22c0c68001069a 0x10dc05d813e87c3 0x125c5658a430866 0x158c07484b910fe) (w 0x63401c86cb0a6e 0x1fdc3b78d2b1ea2 0xbb425c8aea8177 0x3d440878d2b1596)))) (q (w 0x3d4405d810f0f9a 0x22c000834d07c2 0xf862cc8e248177 0x237c47385f791b6) (w 0x1fd43db81a111d6 0x19411d80a10972 0x20a4082818d1846 0x1b2e1a68d2b056e))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,9150666050926625734784),(1,14794586003383372562438),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(26,106115154051119),(28,14362869846),(30,65289410570967669760229511),(36,14362787926),(41,1425454),(52,58337054090517623562469515),(63,927841582420713489),(69,74961887142613322904313888),(71,113643749955257344492838937),(85,58654781710054496814330220752262135837),(89,4722911480553876881456),(91,916177787583101432530488442964),(93,74961887142635313539580025),(95,129757137494162),(102,56825306493165181198278796),(105,1116992773347090489),(106,4462635250374772020399927075176592),(115,544757697290793403921059741836),(118,1121523314298642585),(130,12886179873),(142,103370832354893808502767703),(143,11812593707),(167,576519582752784426),(176,1278107),(177,64080595611984007657504902),(180,576949881743031783260824199348),(181,136903694753973),(182,2434136767347830231678982132613144),(185,16712081601),(193,856757874586225719177231654945),(199,157232109133846),(210,6641602578040793268257),(213,12618090910408166268998),(220,119310837670039),(227,873790146729820294),(228,16175136961),(229,7158165463545855164550),(230,124806650757288),(232,14905419600110310195234),(233,873791246241448070),(234,873793445264703622),(235,873797843311214726),(242,107214464712872),(251,10846928735012546469894),(252,10847144907794660253702),(253,10847144912192706764806),(260,571997214079711165617330774162),(262,69823804979453883109982342),(263,1035923583082487942),(264,1035927981128999046),(265,1035927981531652230),(269,1540278906819895321),(277,7121217923957040218145),(281,927825093705998360),(284,4722884455657577725994),(291,10994736874783114616842),(293,11678351531),(294,11544125578),(295,100059182391339),(301,1026938926433222791),(310,1117027412192166038),(331,123324084731801904668377138),(333,13024198523546094731296),(338,2271877479334687806636249575604240),(355,7084382987553988771984),(357,8855504605810728960144),(367,19940752691209069401735408180477222959),(369,11289920813158069854226),(371,12081062034),(372,12215279762),(374,8486470661086043586694),(376,112443752355270242096283730),(378,113261911916591),(382,126034796609696959604080660),(390,1121523863249158325),(402,113259362074705),(422,136352395354240),(431,292675073225580641106745006153794694815808),(444,105563586011200),(476,13825064987),(477,1121528813870399686),(478,132506721951920),(484,66526628151328),(492,15571148995),(495,14794739153262386675778),(496,109412029908202684592807978),(506,38689869442725882091987023),(510,564558995374124356240726499467),(513,12027664488512367419398),(514,12027736546106405347334),(515,1121523315976626377),(517,1121523315976560841),(519,1121523315238314134),(523,1121523865060974745),(524,1040450275608289415),(525,103916131229862),(526,1035941177416278150),(527,64685206127272410331078795),(534,1026940026280861894),(541,136903225057464),(544,1049431081818857606),(545,65289669010057027776749704),(547,2028466290842674116885172300431366),(550,508942496047685664),(553,12175256455500821782538),(554,12175328513094859710474),(555,3813882065300745560858799776979029577131638818),(557,130305953980587),(558,13691871370),(559,13826089098),(566,891425031574052344718489354278),(569,14832722075),(570,247607957531410640065261748242),(575,596757225045801650684908077250),(576,130302598029450),(609,75264524556531677361733805),(619,12470404365078758055954),(620,12470512451469814947858),(621,846853145309220565352855535686),(623,14363033811),(624,117661972979858),(625,14228807826),(631,931043344366741608341088698420),(632,1085481322602963049),(634,828762948898070675),(635,203417369329699),(653,7121204408760111603852),(658,68916704763853643288092819),(660,972895730300797011),(670,1085468127255675049),(683,100617059352599),(686,4722911480553876947000),(689,69520835551161048986476577),(699,1035937327380496551),(700,15052993575241854238749),(704,98967590600818),(706,123616354697178089397747746),(717,194620672491619),(718,194621209362531),(719,194621209395299),(720,227),(731,118761685942470),(740,61479228978961233119319965065135325250),(741,13355929156955451023407),(747,13208620921142909927527),(750,13282160193960348811304),(751,8892357580805304238225),(752,13282196226605859799080),(754,8486331036855224877224),(760,1080992019110232232),(761,1117020816129196200),(762,9150666051479267508390),(763,7342742365850772844723108072390698),(765,12765556767256775680019),(773,32947139713123221101887532),(774,1639371844329504812),(777,9187564032778806075537),(779,131957301805228),(796,8892393620597305114769),(800,576527279736946744),(811,33853944681719847509622818),(812,1675405039931916340),(816,136355885252788),(835,13761568335255637671942),(842,9664544815),(844,3539072),(851,14351864145614343323654),(852,1035945575932575878),(853,14499438098204019736582),(854,6752084827468154011674),(855,14315123789751604543522),(856,14942159955973048975366),(857,15089733908562725388294),(858,15089887040847405711394),(859,3449143),(860,316946806048744554688024018976),(861,3514655),(862,3547451),(863,3383424),(864,684610372191936536),(865,13356478642840375132207),(866,3813563557017238162275641418242890532770824210),(867,64985297404019766951411738),(868,1040449725382910154),(869,614091105752506926612540817441),(870,118477903405421912725274630),(873,3514649),(874,1085495067438227601),(875,132505044336785),(876,3383583),(879,1121530462063755417),(880,810742502202245148),(881,14499591230488700059682),(883,14794739135668052885538),(884,14499591248083033849922),(885,3187043),(886,3394597262067920928800),(887,3186983),(890,2150183021712667094620374800023562),(892,3383599),(894,2941231),(895,101167352111273),(896,91282459710610469839831087),(897,3547439),(898,1121528264047395029),(899,282280554095039643588122443794),(901,3187015),(902,11437526291494759424041),(903,66526359715872),(904,1396146124410372123),(907,3547447),(908,2028399433919380983149711151349784),(911,614091105752709606192388309186),(912,65591900280288359054712972),(913,3416379),(917,13208332681418425950255),(919,1414189110893363247),(921,8486322025807343886470),(923,113262583201825),(924,1040455771153162409),(926,3547457),(927,3219805),(928,2028448957264014187361744988487686),(929,3252597),(930,14647165200672710262850),(931,3285353),(932,14942313105852063088706),(933,15052993570294320398402),(934,3318099),(936,2028404384168011861222356129300486),(937,3187019),(941,3481935),(942,3514703),(945,3187027),(947,3318109),(949,1121523315305160857),(950,8744783628215627874498),(951,3449175),(953,3514711),(956,75264487744095128357609640),(957,3383643),(958,2842911),(961,3514715),(963,15906513073),(964,247616118703174372530829410332),(966,113812741693515),(967,80273610948722),(969,38690090848689112069111840),(971,13023977838920633810992),(972,247615514018881117783834509330),(974,702641815480746012),(978,3449191),(979,9150666051479267893455),(984,1630433364417265706),(987,3416427),(989,32342381650910976496230442),(996,80273610948714),(999,157240632016918),(1000,576491542320398358),(1001,66497856833787026402869393),(1002,287236849347309189185243791398),(1003,1670894292203814954),(1005,136355079839911),(1009,127254827508872594753929286),(1011,4464634531778367258656),(1012,127008023109834),(1013,4722776358269995270214),(1014,100949254004974105169363023),(1015,1288079524898275353),(1016,70374918914128),(1017,3209985700644520198170),(1018,3408000),(1019,3440768),(1020,3473536),(1021,8892393620597372199057),(1022,1026919683100868776),(1024,614091105752709608941368705218),(1026,11806492703664302719005),(1027,9187582063123053093072),(1031,4722848418613416312911),(1044,126456722931745),(1049,106115020226720),(1061,1085489020191482032),(1062,1080981568514555993),(1066,132506990485703),(1077,12618090910408166268950),(1078,1121523865061097589),(1080,819754099772031030),(1082,864771402066083904),(1083,2454431560583041301546289728946210),(1084,1035943925054292115),(1086,116010826260627),(1088,963869287847886934),(1090,80273610948698),(1092,1414166019941048346),(1093,3383607),(1095,10551947485560401297437),(1097,8486466157489234174016),(1099,1085473624679514269),(1101,123615875086320927223398406),(1103,869289846577012881),(1107,117658482778198),(1109,9150404801458388541468),(1110,38689795660251537076518944),(1111,113262583087121),(1112,1558296054712647709),(1113,7969961822627082592394),(1114,972895730904776839),(1115,1842008533760172038),(1122,797233352922775664),(1151,121509995208909),(1154,70374918840387),(1174,7505377983709173572500941930512407),(1206,1639370194860736556),(1207,9150648031032504713396),(1208,1504264403250921542),(1209,111829881547431942942285874),(1210,196819561537603),(1211,196819561537571),(1212,1026942225639678146),(1213,13893189833),(1214,126453501706287),(1215,1117019161626460249),(1216,576496490458251296),(1217,8486367035408291201062),(1218,157236269940758),(1219,1288165840923402262),(1220,963875881494454305),(1221,3449209),(1222,316949224343213728106459562016),(1223,8412692696941886718105),(1224,193519952724033),(1225,13872496542763753201752),(1226,15435874331),(1227,117659959230487),(1228,3088695),(1229,70372771119130),(1230,576527280542253112),(1231,70374918848544),(1232,70374650413088),(1233,7505377983709173572520184189345890),(1234,2028448957264014187371642338213922),(1235,3481959),(1236,4722884455657577693222),(1237,1400676665629884486),(1238,544999334170386520),(1239,123616834470152191827386402),(1240,8412683685344585130131),(1241,128103306305670),(1242,1040456872678252694),(1243,8412692695292820635842),(1244,113813212455110),(1245,576522881690370096),(1246,8412670175645416308881),(1247,3547423),(1248,11142297321521979711530),(1249,13893156945),(1250,11806425149669892284448),(1251,131951865233501),(1252,3506304),(1253,96768768704647),(1254,1288079527045947424),(1255,1288079527046029367),(1256,1080949679992610877),(1257,864790096045735969),(1258,247614002861602096447494873094),(1259,96719821529831566045806624),(1260,101167352135703),(1261,108205613165563492789141574),(1262,8412683683694915035271),(1263,8855198355534348337206),(1264,911162559004888571988586995760),(1265,124523824041323385426673696),(1266,932354531118497878),(1267,11437526296992653131814),(1268,1819518574713471015),(1269,132506722082992),(1270,109962371203209),(1272,8486371567602402451558),(1273,72846267160992591470190726),(1274,132502896615594),(1275,2629947),(1276,1044962122311065775),(1277,559606930624056423382736355374),(1278,1121523864993988761),(1280,55314591967526261657600136),(1281,3514721),(1282,2892097),(1283,1085473625417785504),(1284,684613671464960032),(1285,12885958746),(1286,3481903),(1287,2810167),(1288,4243161012903637942294),(1289,963870386218524806),(1290,9187577545775973195927),(1291,26599578134329822517215302),(1292,869290946961080477),(1293,106114617548960),(1295,1040432131183337622),(1296,2892119),(1298,1121496924475826326),(1299,14315123807345938333762),(1300,7932924192900087103622),(1301,14430003350),(1302,1085473625686343855),(1303,127005875372207),(1304,193521630511121),(1305,3416411),(1306,27506309415048039130251290),(1307,127008023118031),(1308,118211393167510),(1309,16644571265),(1310,136351656714294),(1311,810745250981281825),(1312,132504104575136),(1313,1035945575462789254),(1314,127005875364010),(1315,1035891143059628115),(1316,126450683011155),(1317,1035913683047817277),(1318,85769557909565),(1320,15503745190),(1321,13208413754460270542886),(1322,117269494144196338226946082),(1325,923333041904107668),(1326,118211795427475),(1327,9150670557827942449320),(1328,16443138194),(1329,106115154436265),(1330,126454307012635),(1331,16644964481),(1332,16711983288),(1333,12766074746088867758106),(1334,132505715417264),(1335,1080983221473689744),(1336,3481969),(1337,75264229273503114548084790),(1338,131955691233424),(1339,96718788228417968880746513),(1340,11745411121),(1341,3449203),(1342,4243192534800011706394),(1343,118211460325511),(1344,118761685803158),(1345,1035927975893524519),(1346,14351864152762242711558),(1347,15200693613227128848416),(1348,247607957162471252242194317318),(1349,2028404384168011861222355525255174),(1351,3416435),(1352,1116998267818156087),(1353,114363102060679),(1354,297137347494716228791800496162),(1355,114363102257318),(1356,3481963),(1357,1116998270905163831),(1358,38688024574640084572438554),(1360,136903694680245),(1361,8892357580805304344770),(1362,14942272563556993163270),(1363,96718788480624496352821280),(1364,11744403495),(1365,1666395090623021111),(1366,111830102944390724457275474),(1367,136355885293748),(1368,1035926881885814886),(1369,12685009069),(1370,11745444009),(1371,1414193508939915290),(1372,11812519982),(1373,576487143736950822),(1374,7121204408759574691976),(1375,132505044328583),(1376,1040432681274515591),(1377,13355960682153647882282),(1378,35063092006408789468790858),(1379,576519580202450991),(1380,132506722107441),(1381,864771402066083873),(1382,108208048306936699987705926),(1383,13577871088677286715472),(1384,1080959577744744497),(1385,101167351906355),(1386,75264044819574826139541676),(1387,118211594215559),(1388,8412710712439907877058),(1389,1639371844329545772),(1390,96768768565387),(1391,118761685573767),(1392,74962293209726508034818248),(1393,968389382498336903),(1394,100616455241779),(1395,1026942225236975816),(1396,1035933475129811008),(1397,114363102093451),(1398,136903694680169),(1399,75264635363109006095352008),(1401,1914089222441615402),(1402,14564319433),(1403,8486326530506415587462),(1404,136905573728361),(1406,8523422702080295076047),(1407,30225580708309479234822183),(1408,1585329197147226129),(1409,113812742299787),(1410,136905573990569),(1411,100067236249654),(1412,106114617524369),(1413,62476312249936261170533370821792563266),(1414,1288077324331466777),(1415,1585333594590093344),(1416,11437499296285676986415),(1417,70374918914080),(1418,576511335945879578),(1419,123616539322239865447612450),(1420,916185041101089603360561643547),(1421,544971292731113504),(1422,13651108582381641228307),(1423,109412682498185),(1424,1121528813870252208),(1425,3210093795282921119769),(1426,869298094524833945),(1428,132502963167313),(1429,7626978365443625745080110658355225),(1430,157232310493206),(1431,117112015798416),(1432,13960339531),(1433,1121523865128444088),(1434,38689020838453646253621274),(1435,262466865186225991416331452422),(1436,70370891874326),(1437,2066283061724913549334),(1438,132506990485680),(1439,1657386792527921231),(1440,1085494518957400233),(1441,1540348726412509251),(1442,869295894494970001),(1443,111230326070596805665177648),(1444,1035925232752582790),(1445,106115221422237),(1446,1040449725516931207),(1447,576509136654090262),(1448,70374851346454),(1449,106115221397657),(1450,576509136654090295),(1451,9187577559523492823249),(1452,70372099964954),(1453,34458149440711615975153682),(1454,118761685926023),(1456,50583440990233),(1457,1121530462130856089),(1459,1035891143395270746),(1460,1950088878576943126),(1461,69521204589670402503540930),(1462,109413756493959),(1463,1121523865061089449),(1464,8486331036855090684078),(1465,1896072624640639046),(1466,1441187618913452057),(1467,1288077325875019802),(1468,1067478468093370536),(1469,13208413754460270772294),(1471,1121523315976634537),(1472,1639371844329496620),(1473,1121523315976364201),(1474,70126220951341723301773506),(1475,1040455772629557383),(1476,1121530463808970968),(1477,1414189112973738031),(1478,1085494518957547718),(1479,1080992019110232231),(1480,190221686366282),(1481,96718788480624495413166097),(1482,500915750973232424705161973518060919259202),(1483,4722776358819750739997),(1484,1396163716999209010),(1485,13208413748962376736809),(1486,1117024664486863023),(1487,106114683740217),(1488,1049444828667314345),(1489,576496490189815840),(1490,12322934004626561294410),(1491,1040450275608510671),(1492,1121528814205984976),(1493,96718234826095207838384153),(1494,132505111232685),(1496,810743601982406702),(1497,70372771053594),(1498,9003074067446503940253),(1499,936836693155217457),(1501,4192714342002506581849561790602810795084881954),(1502,1414228696466415663),(1503,409875948964806685),(1504,57491443542417847953778846112267059206),(1505,936828446482432033),(1506,106115489857593),(1507,2941275),(1508,3367548648892260790728930442054176270729756678),(1509,576496490458316832),(1510,8486466158589753491590),(1511,8486466158589753491595),(1512,8486466158589753524424),(1513,4243003368771047079958),(1514,83021718093850),(1515,1085495067505336465),(1516,11806492703664101392409),(1518,1666466560019808338),(1519,9664610351),(1521,2271889873848535090615370251567138),(1522,284758853980834210783664201807),(1525,8855306450726129352848),(1526,122105197422654854925770786),(1527,2068998919981883390543564107759622),(1529,576510785451458589),(1530,869295344739156113),(1531,3039579),(1532,85769021251611),(1533,128457260727661745998151750),(1534,901329760518984575619112189995),(1535,401447),(1536,1277979),(1537,15089792472951141056522),(1539,106115221397649),(1540,1121502422705299616),(1541,62128581705807),(1542,7627077366491404415415201427030088),(1543,869295894897696928),(1545,7121271974300937879709),(1546,1026942224498704541),(1547,1026942225639629000),(1548,70427898814747242860322966),(1550,113261912653878),(1551,1085473625686147217),(1552,1558308699096408138),(1553,132502896590993),(1554,122105197364106410166902818),(1555,1085473623807074449),(1556,972895730301067417),(1557,119311374639250),(1558,1504253408134668358),(1559,8296332496021207130562548075782162),(1561,122407428963142850071593026),(1562,869298093920854161),(1563,8412584596254762442891),(1564,1085473625417654417),(1565,1085473625417687185),(1566,7674768884197953249416),(1567,118207567044679),(1568,106114483224721),(1569,1630361895557636173),(1571,127008761258150),(1572,16617195862012337906097615701350211602),(1573,12618036865563303231567),(1574,14430118089),(1575,127008090284233),(1576,118761684885527),(1577,13761721467540317995042),(1578,96718788228417418722279441),(1579,136349106503727),(1580,1666395641519685651),(1581,103367400792108542938767439),(1582,1121502422705299632),(1583,8560329705972183711912),(1584,100616455241874),(1585,136905572950073),(1586,66497856824778177679360139),(1587,1540294300318351379),(1588,13825294383),(1589,9187505488733838868674),(1590,1035927981598785670),(1591,70126220951343373106135234),(1592,9187505488733100589209),(1593,1121523865061171353),(1594,846849518089030855946956030024),(1595,75264155639668449299849369),(1596,136904768413877),(1597,960671696029278924051612762146),(1598,576524531696156754),(1599,111229698818183583326920775),(1600,869298093987987513),(1601,6494033124652764766344),(1602,1121523315305275561),(1603,65288746528717261354746001),(1605,1558357077607989274),(1606,1080992019110232241),(1608,1044962122311327951),(1609,972895731106373779),(1612,13893156939),(1613,9187564043225576104141),(1614,1121528812326559913),(1615,136354006221005),(1616,4169450606598625550368),(1617,1630361895557480459),(1618,32039412254177977467813894),(1619,127007553347719),(1620,14564352146),(1621,1040449725315375251),(1622,11745411210),(1623,1049465720126439599),(1624,114363102494858),(1625,132502896558225),(1626,1044962122311000233),(1627,113813078196362),(1628,869287647553724561),(1629,106115020095641),(1630,106115020071065),(1631,3506241),(1632,7121294492848293650486),(1633,8117414157133615882380),(1634,1049465169229701254),(1635,1085497266528559277),(1636,869296444452053046),(1637,86447051503457458941984800),(1638,11745443879),(1639,968388282987135111),(1640,1634898480936575074),(1641,1026940026482221263),(1642,1117025214175502509),(1643,8597218681173656813736),(1644,1121528813870096557),(1645,8486470663288824971398),(1646,157233853997081),(1647,100617059123335),(1648,1040432681274695830),(1649,873794544776331398),(1650,7933036814229268979851),(1651,9187577559522083479729),(1652,83568924041249),(1653,1823994136123162642),(1654,968391031765778567),(1655,8892267485169968095368),(1656,1040455773166624934),(1659,2089335797133173826439968242941962),(1660,13651113095329869389879),(1661,15369437304),(1662,1878064824006098994),(1664,1396179110161997862),(1665,125908511481958),(1666,29922832695026112912244742),(1667,128107534688406),(1668,96718788444595699669393440),(1669,131949046407185),(1670,7121289990348245041297),(1671,130873009199294453656182826),(1672,1121528813870399654),(1673,131951060066351),(1674,13355960682703672369199),(1676,14832722058),(1677,108208048433055081740124230),(1678,1049465171377447046),(1679,1035947225669755014),(1680,13651113095330943262770),(1681,1121528814205796553),(1682,62871226962402128585384072),(1683,487301631484064890391735115939970007236679),(1684,1540279456911474743),(1685,12886081569),(1686,131951865233435),(1687,13825851536),(1688,113262583087151),(1689,797233348962942992),(1690,1396146123604934675),(1692,564559297937638673671957897362),(1693,8412526042313250930856),(1695,864790096045736000),(1696,1751936541212762118),(1697,8523413693231168536710),(1699,101716571013289),(1700,121510397894802),(1701,12416573609),(1702,131955220938833),(1703,91281500304216125042147366),(1704,136349643128921),(1706,224308023312483),(1707,12322906976431257542726),(1709,8486321992267675230262),(1710,53199082463666751790989448),(1711,1121502421899878560),(1712,7969961829223346929810),(1713,9187577558973266985127),(1714,131955220676625),(1715,1585329197416046624),(1718,65289410570967669760229521),(1719,1121528814205984944),(1720,103915661418669),(1721,1121526065158389941),(1722,12765628834750780792858),(1723,134156257042493),(1724,69521204589671502350762184),(1725,131957033476281),(1726,1630362445917470767),(1727,1121523315976298665),(1729,1121502422369714342),(1730,35737819283481),(1731,106115154485408),(1732,136353804386393),(1733,8486466158589752983686),(1734,172627352502301),(1736,16443400371),(1737,1103483076057931942),(1739,972895727415115923),(1740,70428415467721786926940354),(1741,83570534850647),(1742,106115221545133),(1743,101167352152230),(1744,96768768655403),(1745,1695939),(1746,128104917229737),(1747,15637799081),(1748,70428415458710187276583046),(1749,8486466158039460298886),(1750,1288059731944095769),(1751,136904567341208),(1752,896308694488260742),(1753,134703060787329),(1754,1080977172481056822),(1755,918845935957803149),(1756,7121262966551994310710),(1757,106115154428032),(1758,9150562451642387767445),(1759,614088687900872197106937569428),(1760,106114214731921),(1761,1121528814205788361),(1762,136903627759817),(1763,131957301805227),(1764,193138595101796551330933850118),(1765,172636010537010),(1766,824254949143756935),(1768,9187527987483609186358),(1769,13208386729564038815782),(1770,128106460790951),(1771,116010759012502),(1772,12322934006825852985414),(1773,106115221594288),(1774,106115154485424),(1775,8412584592956764577964),(1776,927827294809628700),(1777,15906463915),(1779,16711983320),(1780,8412539555311223431340),(1781,594274090083935937877033230476),(1782,13208337187767973437478),(1783,11812593703),(1784,549957784193497929607120731413282958934050),(1785,72846193216375464522023087),(1786,7121276478999942758446),(1787,8486470661086043488339),(1788,927811897217253398),(1789,16175112368),(1791,74962293209725405503029423),(1792,75264635363083714307678375),(1793,8486466158037581258886),(1794,75264635363083714307678358),(1795,515045625596097268704669745178),(1798,2028374673607142817089751238328326),(1799,828762948831158441),(1800,1121530463808970936),(1801,465523393786755840861655188370248951742470),(1803,127558852468911),(1804,1117019159076413545),(1805,68915929865478614002499718),(1806,1026926829993599151),(1808,1116991675178483832),(1809,12765628834200420999194),(1810,13355924648408021327914),(1814,8892272009660383592600),(1815,945861484931391577),(1816,968375087236792473),(1817,13651113095330339184727),(1818,1049439880529477801),(1819,74962256293718160435437736),(1820,1026919682631073959),(1821,8412526040113757872262),(1822,1121502422705234089),(1823,13872496542763753201720),(1825,123615100178949695544115210),(1827,8006783227888810475654),(1828,136904030462136),(1829,1085481873164337325),(1830,13825359919),(1832,968375087236792467),(1833,114363102224523),(1834,1396179110161997846),(1835,810742502202212376),(1836,98967590600810),(1837,1026919682631098536),(1838,927840490828922958),(1839,8486430115490425069607),(1840,869298093920878737),(1841,828762948898177171),(1843,75264524642109965081100456),(1844,247607957051759260403119644678),(1845,6936696433977169379421),(1846,136353267253295),(1848,117659422294102),(1849,864774697312247872),(1852,13356235439114648641610),(1854,1121528812259319953),(1855,131955220676655),(1856,828762947891437703),(1857,747804643539490373091471999016),(1858,10847144907794660253719),(1859,64684320575451787437424774),(1860,9150666051479267565734),(1863,136903694655641),(1865,411078048925814595148352666896638757109794),(1866,13356379571894843359274),(1867,105562780467247),(1868,896302744545095595916033155121),(1870,1914089222441812010),(1871,14351864157160289263626),(1873,10588949062300115591190),(1874,262471398731836522570574807046),(1875,1950121864328568870),(1876,1121502422705283232),(1877,70126220951324129169359015),(1878,7896075754493575372886),(1881,576510785921220633),(1882,262474119626695491017844785186),(1884,576522880616620064),(1885,18777373889420711876228171802628988962),(1887,4722641233236931600406),(1888,190221619183645),(1889,35738154827808),(1890,4362567736),(1891,112443752355270242096021554),(1892,10884029392041627942946),(1893,1121528813870055605),(1894,8892398121998244970690),(1895,8412544060560386654376),(1897,576523978249003034),(1898,75264672261099652355055810),(1899,1445718706331508762),(1900,13466420430076284846086),(1901,503637843795665278203456558679590902759458),(1902,117660630130774),(1903,576511335945920544),(1904,127005942538409),(1907,1121528813870317752),(1908,117659958722583),(1911,7674768860558251925640),(1913,576510785250131994),(1915,4381530368342877992106098368331910),(1916,1269895),(1917,66498483964537087903039633),(1919,584374197137547170308611612812),(1921,55617266144289887205113992),(1923,136351119769643),(1925,4464621008333423632416),(1927,7674566196924947456136),(1928,85771571175457),(1929,108202698242195238399959087),(1930,13872496536164938293303),(1931,13208332681419566997542),(1932,9150512902143969075257),(1933,74960116241692341310070841),(1935,576508586361430048),(1936,1080962878159519856),(1937,13651108582384393183287),(1938,27203930336646697224339496),(1941,113262583988288),(1942,156546505898354161178027518096747805097990),(1943,1121528813870252237),(1945,1558304301049856011),(1946,1026919682966642856),(1947,108203104088588605979025455),(1950,106110926061674),(1951,1288142746280001558),(1952,10470162465),(1953,1116998823144915064),(1954,869298093987930257),(1955,131948911910955),(1957,19193372694),(1958,1085497266461581488),(1959,132504104665261),(1960,12886147105),(1963,98967590600794),(1966,10470228001),(1969,16643981339),(1970,136903694672053),(1971,103916198355110),(1972,1121502421430018193),(1973,10201727009),(1974,1085473625350676640),(1975,6789212565475876470904),(1976,7121294487350735511666),(1979,869295894763380881),(1980,869298643206905946),(1981,2596448045215476163395106697134112),(1985,1085494518219399313),(1986,8486452642841458229398),(1987,106114483200145),(1988,1288108661419540502),(1989,1117012018358452376),(1991,113259362271313),(1992,576519579397120038),(1999,1103508916796055759),(2000,1040450275608486038)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2387273 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26242b184b91b15 0x34ac0c6835f0072 0x4147a88acb002a 0x404580bb0d96) (w 0xd7e04581a1069a 0x3c4442881a71015 0x1b3e56e8aca8d97 0x29744f9813b0145)) (q (w 0xadc728852d0a4e 0x28c0208a428277 0xe42b184b9092e 0x34ac15b8f51031a) (w 0x1f6c2d886388ac7 0x14b466d813b065e 0x3247178563056e 0xadc36780c70182))) (q (q (w 0xd341af8f511a56 0x405d808b031a 0x2ee0d088e28117 0x2b0a09dc4d31e59) (w 0x12544b28f07088a 0x22441189250972 0x43fa87b700f6 0x22c4b5895f1176)) (q (w 0x1aa42678c8a86bf 0xfcc4d44563926a 0x318466981e70a5a 0x1e9453d85631346) (w 0x27243fb80e90f06 0x255c4b2859916a2 0x18e60ad896b12be 0x308c11d83e112c9)))) (q (q (q (w 0x1fd43db807d1046 0x257c4a18639124a 0xd7c1a688ed0342 0x18e6045896b0002) (w 0x32fc0ad87830ac5 0x250c4b5834d11da 0x36f406a45638116 0x1c7c71089a31362)) (q (w 0x28e429e8c230b32 0x21a466a824d12ca 0x29ec1c683930ade 0x1fdc35686c70f4a) (w 0x340d0891312ae 0x25ac2b1815b0222 0x23b431c835f0002 0x22c4a1895f069a))) (q (q (w 0x14c436287ea81ab 0x133c1fa8f1f07f6 0x25921afc9c90ee6 0x13140ad856d0896) (w 0xd7c49a811119b6 0x35449289c90f06 0x257c4aa889d12d6 0x29c1a688ed0342)) (q (w 0x35604589430c72 0x2b8a088c5a10b99 0xd7e0038ced09c6 0xf561e983d50921) (w 0x12461eb83d30a45 0x18d229ecae70929 0x149a2b1c5af0b62 0x10d420e453d8a7a))))) (q (q (q (q (w 0x1ab639c8ee08c73 0x1b1624a800508b9 0x1a5a363c5e318dd 0x8f454446cf96ae) (w 0x2a6c45e42418482 0x2d4403e88148dcb 0x232c078883c8e73 0x1ce639c8df88f9b)) (q (w 0x1df42b4c15b0ad1 0x684473487f930a 0x24d60d088de9177 0x262646d81af1021) (w 0x216a4d1c0af0e0d 0x33a446f49b18326 0x27ce15b8a2e93df 0x2dba425c4791095))) (q (q (w 0xd8c71849ff8bde 0x288e6f38aee943b 0x28e648b84a1127d 0x2772527c36b181d) (w 0x16bc62f4a578822 0x2a1a52cc5ad03ba 0x42409f4a878726 0xa641d84a8d81ae)) (q (w 0x1a8435288e89537 0x2b0e34e8924953f 0x3c1a571c69d1c41 0x1a744a14ae78d3a) (w 0x6347308f6a95df 0x27464e888e895e3 0x386a57dcc1f1ed5 0x6cc1bb4b278012)))) (q (q (q (w 0x13e427f8b6a96bf 0x2df611d8e2496cb 0x2ebe5b58b651af1 0x259a5dcc6111add) (w 0x22e25edc6a102e6 0x234a5f0c82100f6 0xf4c3634be78652 0x2db424b43d38776)) (q (w 0x12540028d188d8f 0x2240294b6d979a 0x2fa6121893c979b 0x2fc61b683671a75) (w 0x24ec4938f13118d 0x303e03d8052980b 0x14a608cd65103d 0x1940bc4c1b850e))) (q (q (w 0x15042a2874a9863 0xd5c6c98680988b 0x322e1728e509913 0x6ee04f806d0375) (w 0x1f2c2c9846f0c51 0x22d2647c4a50f22 0x15cc2c948b58226 0x341c2f84c95893a)) (q (w 0x33a607586b2992f 0x45a679c22d0dfd 0x248a67ac005001a 0x2d43a04cff8926) (w 0x86413f40b589d2 0x345e30885809a0f 0x28a663c611198d 0x196c5c441bb8376)))))) (q (q (q (q (q (w 0x2ea41358b209a33 0x34f615e85809a6f 0x2a524b6c24312d9 0x341c7494a958446) (w 0x484054818a9a8b 0x2e3c19640a981d6 0xd8c2958685086a 0x14dc3f844358aa6)) (q (w 0x88455d47f18d3a 0x264c12185bf06a2 0x139c2758b370806 0x1d9426c83dd07b6) (w 0x1aac001871d0e9e 0xc7c16d82d119d6 0x1fa44ae81f10642 0x15ac04480851246))) (q (q (w 0x1e0c38b87e5134e 0x1a6435f87f90a12 0x234c5098b151392 0x23ac44c890d006a) (w 0xb46350814901d2 0x34cc04d812f078d 0x16021a8c82111d6 0x36c04d8f77057e)) (q (w 0x60238ec125024e 0x1604168839b0ade 0xae416282bf12ce 0xb4647588450e3a) (w 0x26c01f812f07f9 0x25041a888b905a2 0x14023806500be 0x208442288eb12a6)))) (q (q (q (w 0xdac1b2858085a3 0x304168816486a3 0x301c43342d190ce 0xff6433806d06a2) (w 0xe7c1cd851b0b01 0x219c1fe871d02ee 0x5e44bc814687fb 0x208416883fc8a37)) (q (w 0x66c0cf8195108a 0xb460d088eb031a 0xd4406d8b450b01 0xfc7b843fd913e) (w 0xd441fe813d02ee 0x34342c043fd913e 0xd4406d81750e3b 0x24460985809327))) (q (q (w 0xff44c9813d007e 0x2084433889f06a2 0x23ac0c6819f032a 0x1602048c2d10342) (w 0xd4409e803f197a 0x5bc06d871c87fb 0x219c7c3835107fa 0x6340cf81951042)) (q (w 0x24416881a111d6 0x2440cd88448123 0x25604a81808123 0xb460c081370139) (w 0x2d621fec43f0089 0x2ccc1f8471d8486 0x17ac2e3840b044e 0x1a745ed896a913f))))) (q (q (q (q (w 0x284e43588de9327 0x15b2599ccb70931 0x23b25a2c64d17ee 0x81c2e64bdb8116) (w 0x304e2678b1497ef 0x15b265bc7730355 0xca445e4d0d899e 0x15b26a9c0e90202)) (q (w 0x1684637477d8efa 0x359676c860c9ab3 0x125404f805b0901 0x35a63528d3e8903) (w 0x14c6b5c6a51d2d 0x36cc6b482ab1b03 0x362e34286810bde 0x184433e8db31ad1))) (q (q (w 0x364e6e185ed1b1f 0x8446cacce51959 0x29fc1638d6906ae 0x8b46c983f11936) (w 0x362c2488de71546 0x23fc34b4dbd9476 0x18d433b8dbd198e 0x8b46c983f10c1e)) (q (w 0x362c2488de71546 0x17b47664d8b9476 0x2a8c6c5863d0c76 0x2a7c2488a3b1bce) (w 0x49c05c80e29b17 0x22f2071c5270a0e 0x239447388eb05be 0x36f635288e111ae)))) (q (q (q (w 0xa2402985211f0a 0x373e6de80529b87 0xcc41b9810d0e66 0xa146c047339ad2) (w 0x370c29587330646 0x99c131869301c6 0xc1c6b48611176a 0x1244331861907d2)) (q (w 0x196c3408331160a 0x362c54f8a3b1a32 0x8441458dce81c7 0x18b46b48a7f06ae) (w 0x13e434b86110c5e 0x2c1433e86630c32 0x346432d86810662 0x3952399ca9f1476))) (q (q (w 0x23ac45e85991356 0x173c35288e511ce 0x3a434083310cfa 0x16645b986dc9357) (w 0x239c47588511e96 0x18445da86a511ca 0xfcc4d583571ad2 0x1ccc293852301d2)) (q (w 0x2c1434085cf01c6 0x28ec32d8d190cfa 0x12446c583e9153e 0x196419e8c5281c7) (w 0x395412a82f30996 0x2adc1c5864d0c92 0x1b743918a8f0d6e 0x26142cc82dd0db6))))))) (q (q (q (q (q (q (w 0x3c450588eb02b6 0xcf643988e1117a 0x26ae2dd83f3136d 0x23fc4c280bf13b1) (w 0x322c4d587ab137e 0x166402982ab1ad2 0x173c50588eb1ad6 0x18d419e85ef0cf6)) (q (w 0x2a8c31d8c9b11ca 0x238c6358a9f0a96 0x1a944738553105e 0x2fe33180e31a56) (w 0x78c0ee81e11ad1 0x31ac30780be867b 0x2fe071833d153e 0x2fc071c6a511b1))) (q (q (w 0x196c33e40bf9476 0x9323d5c6331546 0x26de13088ff9ca6 0x2a7c19e80e30f55) (w 0x39ca3d5ca3b136e 0x1e4445e858f06c6 0x22c453e877b05ba 0x16640a881a7099e)) (q (w 0x239c472885111d6 0x8ec72486a51016 0x1470149b78ade 0x30544db49d9849a) (w 0x2fc76e84b50936 0x38c5518d191416 0x28ec54f87ab1bf6 0x29f635288e4936f)))) (q (q (q (w 0x2dce30882630d2d 0x196c68c89b713b2 0x2a7c6fd80e31546 0x26de3d58a3b017e) (w 0x18ec729860f1961 0x1eae3d589b7153e 0xdc61b883691cb5 0x306a4dbc6a511cd)) (q (w 0xe242de824303ce 0x1e143c086bd134e 0x133c2cc81511d82 0x1e0635288eb10a2) (w 0x1a041838d69176a 0x1eac31b85cf0bde 0x29f450580bf1dba 0xfc432d8ce71a32))) (q (q (w 0xcf425a80e30962 0x2d5c1c689b71476 0x12d425883f10cb6 0x306e51d80e3067a) (w 0x1dec29c87910b1d 0x133c0d388b1105e 0x202c475885106c6 0xa2402986a51b7a)) (q (w 0x2d5c34b856f182a 0x339c60d86810662 0x126c30c87ab0cc6 0x196c50580bf1dba) (w 0x12d425883f11a32 0x163e51d80e3067a 0x18f430785ed17a1 0x35a23bdc63b1642))))) (q (q (q (q (w 0x1a5a3d5ccc7060e 0x178c317867716da 0x18d25abc77b0bda 0x2fc3d58b571b1e) (w 0x2db651d858f193a 0x1a12361c6a50d85 0x1f5c7914bd18c5e 0x1a9447588bd0b32)) (q (w 0xaac02985e50486 0x29f4340865d1ad2 0x111476e8a0b136e 0x2ea431a84950bde) (w 0x163c3bd8b6d17a2 0x163e54f8a3b017e 0x18a3ebc6a511d5 0x32743d54b6d9ca6))) (q (q (w 0x2bd42c747ab9476 0x178c2d085c497a3 0x9d435289fa9837 0x18641ab8e671a02) (w 0x27ee19885b50cc6 0x35a43088cd90d2d 0x79c3ba871713f6 0x1f5c44f85c70356)) (q (w 0x384460d83f30b42 0x2fc76e852f0bc6 0x140425889791416 0x163c071833d1546) (w 0x18dc2e78780913f 0x1a5c5da838d04ce 0x38c5e8861116e6 0x140450580bf1dba)))) (q (q (q (w 0x27ee53e89b70b1e 0xe341d289d90f01 0x18b43198d690d2e 0x3b7433f85cf0bde) (w 0xef23c0ca7d136e 0xef61838d69045a 0x36f41b083571ad1 0x18c44ec828900a6)) (q (w 0xcc433d83bd0d2e 0x198c30c89fb0f02 0x2a8c28089791416 0xcf424a889f01c6) (w 0x2a7c51d80bf0b1e 0x69c6a9887e877b 0xc0426788510aea 0x1a5c33d87d7074a))) (q (q (w 0x35a43078db31ae6 0x2f3c15582b108ba 0x202c05f88dd0ef6 0x163c1de8c1711be) (w 0x238c74b805317a2 0x31e400741a7953e 0x2ad466b89f518da 0x12c422e800500c2)) (q (w 0x14c1de8a9f034e 0x1a9451d88e31d2e 0x133c0ad8a34834f 0x227c24b83f30fae) (w 0x28ec54f8edd1416 0x11142c7852f017e 0x2fe205fc1a7077a 0x2a7a0d3c93d0e5e)))))) (q (q (q (q (q (w 0x36f21dec0bf0972 0x2ea434083570662 0x14c51d8d690cc6 0x18d411882bd056e) (w 0x2fc347868b0c76 0x163e54f8619077a 0x36cc34087ab0d2d 0x39f431d82bd1ad2)) (q (w 0x2fc1de858f1476 0x1ccc2834631953e 0x19f43408b570612 0x1a443448d6907e2) (w 0x364c31886110c1e 0x2fc2c78a3b1cfa 0x2a7c19e83bd07aa 0x317c54c86c28b1f))) (q (q (w 0x18bc3b8805318f2 0x3b743bd81ab056e 0x35a424b8c6b07e6 0xf5430286110c1e) (w 0x14bc19e85a1077a 0x39f43eb8a0b0b1e 0x18c654f80bf1476 0x125c63586c51a3d)) (q (w 0x1e944d546c387aa 0x1b0c1f68e950f72 0x29f402985990486 0x18d45d482b70b9e) (w 0x26dc3eb86310c76 0xef41ea80bf1476 0x2fe2c78a9f067a 0xef605f86a511b5)))) (q (q (q (w 0x316c3028bfb0ee1 0x163e2cc83fb17ca 0x3b1c1c085871ae9 0xaac3a18d6905d6) (w 0x90c30680530f86 0x2a3c6ab8e25047e 0x1e8c3ae87830f6e 0x28ec33185bb0f52)) (q (w 0x16641de8a9f0c32 0x2a9426a856c8703 0x18343e087c50d4e 0x38940e08245047e) (w 0x1ea43d187830f6e 0xb845a245878896 0x8fc6b2463189aa 0x35dc6ba46c5848a))) (q (q (w 0x1af43c187338712 0x1b1471287bf0f7a 0x191a3a1c44b0c62 0x1ee43dd8a7b09e6) (w 0x1b145138e250996 0x1d0c0af815d0d4e 0xfdc1ff858712ee 0x18642d483810796)) (q (w 0xe062cc83bd153e 0x158417884f31589 0x15862fe87b914f6 0x1cca2c3c6a511c1) (w 0x18c20afc15f048a 0x15842b3463182ba 0x1f843a584cb0ada 0xfdc0af86310d66))))) (q (q (q (q (w 0x25dc2de85bb004e 0x1af43d2878312ea 0x17f43df87b90f7a 0x173c33a85ef0702) (w 0x1184307863b0c6a 0x16642c78edd18d6 0x38c19e8a9f0a5e 0x112c2c38a3b0cc6)) (q (w 0x26dc50587d7077a 0x31ac6ac415f94fa 0x57c2f18ba90c1e 0xcf454f8a3b017e) (w 0xb743ea415f81c6 0x19d44f5438183e2 0xeec53e43f78d2e 0x133c50b83f307f6))) (q (q (w 0x3b7424d852f0fae 0x282c2258a3b0a96 0xcf40af89b70bbe 0x16841de8a9f01c6) (w 0x35a22b0cd6b0777 0x35bc6bf8d730556 0x161e54f8a3b0bc6 0xaac1588d731ad1)) (q (w 0x163e54f8a3b0c66 0x18c67128cd10515 0x166450582890476 0x163c31b85cf136e) (w 0x1f5c2d0858714fa 0x14c1dd84c108f6 0x57c4bc84390ac2 0x2a7c19e80e3077a)))) (q (q (q (w 0x1664318415f817e 0x178c1ec411f823e 0x20bc07a88bc8777 0x97c12b83888ac3) (w 0x34e06986e48b0f 0x23d22c7c0871781 0x366433e46318922 0x35e426f46e59712)) (q (w 0x2a92399c65b09bf 0x25dc4ba856d07fe 0x1e943c187df0b76 0x2b143dc87bd0cb2) (w 0xbac3eb85990bfa 0xfc46b48a7d09ca 0x173c2f685ef0bc6 0x198c071833d153e))) (q (q (w 0x1d0e4db844b1476 0x1dc62dd8bc70ad9 0x1d623c0c0590511 0xfec3f687570fc6) (w 0x5400b47578896 0x1a9440547598022 0x133c2cc87708f47 0xfec225815b0fae)) (q (w 0x18f453e85cf136e 0x1dc651d8a9f1642 0x26dc3ab84cf0fad 0x126c2ef8d1914fa) (w 0x14c3d182b70ee2 0x38c505808900fa 0x28ec54f815f067a 0x173c08f87d68eaf)))))))) (q (q (q (q (q (q (q (w 0x346433e8a7d136e 0xcf40af85df0cb6 0x2a7c15b8a3b01c6 0x183c2628742823f) (w 0x18ec6cc86050c22 0x57c05f8b210c7a 0x47c51d80e3153e 0x1f402987a3056e)) (q (w 0x2a7c5058edd0112 0x17b431e40bf8eae 0x47e2d08b7e81c7 0x18445da865b0c25) (w 0xcf616f805282bf 0x247a05fc0bf0779 0x1cd437c85a10e02 0xa3c15588a914ee))) (q (q (w 0x184c6b788111312 0x2fc46d8e5d0c22 0x47c2f183d91a32 0x3b9c1988b890cba) (w 0x183c2058162877b 0x734009800f0012 0xef45518d371752 0xf6408f85b30cba)) (q (w 0x58e5c48d190bc6 0xef631a86890cf9 0x17fc13b8acb076d 0x1cd43d287b70b7a) (w 0x2ec435f87f70fea 0x1a042cc8331050e 0xfc40e3865b0b02 0x2472c8d3f1562)))) (q (q (q (w 0x18bc5bc8013001e 0x2fc30286110c1e 0x17bc2f685cf0ac6 0x6b472b41c7877a) (w 0x3b3c1988363076e 0x1e942de81f114e6 0x2ec435f87f70e6a 0x166469f85cf017e)) (q (w 0x6741db42878b02 0x29ec2de8649062a 0x1afc3fb87350f4a 0x1a0432781cb14e6) (w 0x166469f85cf017e 0x4c00487c90b02 0x18642b185ef001e 0xcc40d78ba28e03))) (q (q (w 0xa1c15b80170e02 0x2469f8ab10f92 0x186405f8013001e 0xa3c1de85ef0ac6) (w 0x2e8a143c1c70c76 0x1c0605f83311a56 0xfc422c8aeb00c5 0x1c0434047438cb6)) (q (w 0x9a415e828f0e86 0xa1c0ea863b04c2 0x158c1de85ed038e 0xaac15e80531d2e) (w 0x9860e3863b050e 0x367c43c8c9316ad 0x14f2380c63b1692 0xdcc5ab86970212))))) (q (q (q (q (w 0x17bc2f685630cee 0x166416e88cc86e7 0x2f7c34a86470c96 0x3e2229ec527098a) (w 0x347429e80e91a56 0xdcc340864f092e 0x272435d87f714f6 0xaac130870100a6)) (q (w 0xa1c66383bd057a 0x98605f81c70c76 0x16ec0f8859911a5 0x1a544be83738b7e) (w 0x23346c2883e8a7b 0xdcc467464791ca 0x14f234ac5bf03e2 0x1fdc3d2849707e6))) (q (q (w 0xef42e780bf00a6 0xa1c31d82ab057a 0x2d5c5b84701838e 0x18ec53f82ab198e) (w 0x984003870105ce 0x71e1de81c7050e 0x1fdc3d28d250a79 0x14c1f984dd03ae)) (q (w 0xa2c3bd84970a0e 0xc242e780bf0d1e 0x17b430783f10c5e 0xd5c2f782110ac6) (w 0x3a3c4d9865d0d02 0x1a52130c3bd038e 0x1fdc32383f30f4a 0xa3c6ca8053092e)))) (q (q (q (w 0x29fc10882610c76 0x17bc2e780bf16ae 0x1a0418383571d1e 0x71e1de81c70cba) (w 0x71a130c4cf0a31 0x267a0e3c3d502c6 0x12e424d8d2b017e 0x16cc76a4287838e)) (q (w 0xe347628378877b 0xe9c5e58d3e89bb 0x2c141c680bf09ba 0x12e418383311a56) (w 0x368c1de86cf0d02 0x71e0e382870ade 0x215c0d186bf150d 0xcc41b18bb5106a))) (q (q (w 0x23c433e86810bda 0x27fc7b28e5d0c22 0x192453d87f68347 0x24544968df8850f) (w 0x31f43d28a7b099e 0x245c4c485990fee 0x196c4918613123e 0x3d9472e81a30c9e)) (q (w 0x23c446d80bf13fe 0x68e0b181c7123a 0x193c26286e51229 0x29ec324864d1e46) (w 0x248c16e85990fee 0x2474478891f122e 0x58c0e381a31186 0xa6435c4163817e)))))) (q (q (q (q (q (w 0x2e1421885c489bb 0x141e1fc85ba8863 0x278229ecf1911b5 0x184e3fc8ba314e2) (w 0x191e1908aa90715 0x14620ccc1991619 0xa645d146958ee6 0x1d0e67e87f48e03)) (q (w 0x1d5e0e081c50c05 0x12362b6848d0a31 0x18ea0a6c14d1b59 0x63445345198972) (w 0x1dee57987f88ee3 0x39c23d1c0371785 0x204c0ce88dd1d5a 0x64442c47a98ee2))) (q (q (w 0x6463b888130f52 0x204c0c88197106d 0x42c50041918ee2 0x1cd44e241978076) (w 0x179e2f3863c8ee3 0xc323d4c0d702f1 0x77c164430d860e 0x112c73c47ab83b6)) (q (w 0x1eee25685928f73 0x16523dec6a30e01 0x15d42b547bf8942 0xa2c31785c68fab) (w 0x1f8e1108be28faf 0x272218ac31508d9 0x173c4c648138eba 0x20de31d8635051e)))) (q (q (q (w 0x28b23bdc44b0ef5 0x133c711487986ca 0x21fe46388c3119e 0x34a472a866919f1) (w 0x1dbc3c287170202 0x19a6267877f14f6 0x1dfe05f89d711bd 0x2c4273804f0e81)) (q (w 0x1e0c77988b11722 0x52c59c89c9003a 0x139e4cf8b130852 0x2a2a3c2cb7b11c9) (w 0xe24026801d047e 0x227e3fa87231672 0x229e29885350e95 0xf141e1822d1e69))) (q (q (w 0x1f560a887d49153 0x2a2a458c3fb169d 0x87c00d825905f2 0x48c1db80a90242) (w 0x129c2558a268037 0x125c2198c168153 0x64c4024123892a 0x6e00d83b2843f)) (q (w 0x1fd217cc52f1599 0x26c446f48f5817e 0x6ac7748516922b 0x1dfe48a877e925b) (w 0x64e476819310d1 0x1a6248ac15b127d 0x13c353497596d2 0x7643088a5e92ef))))) (q (q (q (q (w 0x262616e8b5892fb 0x39524c6c29904fd 0x26ae07a8517141e 0x24ca4d8cf9112c5) (w 0x275e07489b7936a 0x254c0748101136d 0xe1c1c786ae936f 0x31ea4ecc1891d3e)) (q (w 0x276459c87d11a82 0x2fc34c86bd1512 0x20c04389d98752 0xed41db8391066e) (w 0xea405f86bf0e6a 0xc6c1bd83b293c3 0xea405f8217043a 0x11c62388c3c93d7))) (q (q (w 0x2d424fdc07d1245 0x6c46b64a0181e2 0x50421f8ad89417 0x26404a443f827a) (w 0x285e0db80a4812b 0x23d2143c599050d 0xfec1304a359466 0x11de23b8db684c3)) (q (w 0x45a509ca1311b9 0x24f251dcc6b18e2 0x29de4a08a739a42 0x29da53ec0bf1391) (w 0x138a53bc64b099e 0x32a43408a7f89f6 0x63404d8d2a950f 0x2a2e2d08cf09513)))) (q (q (q (w 0x124a521c51f1485 0x1164521806308fa 0x440028a3b07ce 0x28ee1478ba280c7) (w 0x290e53483631b5d 0x38846fa869d0069 0x3b3a1a9c35906a6 0x2a7e331835d19f6)) (q (w 0x1302554c2b9078d 0xb3c4cd44c19096 0x2b0a562c0e90652 0xf544784ac382e6) (w 0x2a562158a9487ab 0x242a566c2b3078d 0x29b42ad490b8776 0x14067088ee70a02))) (q (q (w 0x29ba2adcda70be1 0x347a096c12d1c8e 0x36747b74a6d8a3e 0xca470281fd060a) (w 0xd341ae8663065a 0xd341ae8d9c95b3 0x380432e8e5c95e7 0x2bcc1a6835d03fa)) (q (w 0x10f408885f083fb 0x322418281b90cfe 0xd7453482ad1a72 0xd346c180c311e2) (w 0xc147b383c0860b 0x2b641a6835d03fa 0x3d9c3468e0083fb 0xc161a6835d0782))))))) (q (q (q (q (q (q (w 0x4b6537802f0259 0x367c0618c091912 0xd341ae8d831ece 0x380432e8e1c94df) (w 0xd341ae8a6914de 0x2b640fe83050566 0xc164dc849883fb 0x38ea4dcc68d1ac5)) (q (w 0x29be5fa83c704ce 0x2fd418082671edd 0xd743318c09078e 0x2b660a481788603) (w 0x30220fec1fd1b75 0xd745348d8714de 0x140c05c80e494df 0x19741ce8aa10622))) (q (q (w 0xafc15c8e3a8173 0x38ec10189b881cb 0x2e407283c10742 0xb46038a6f036e) (w 0xd745348d830652 0x170c2098e868173 0x1a844908ca7092e 0x2a8421e80990be2)) (q (w 0xd741728c791bba 0x299c05c8301036e 0xae462e40e583fa 0x3943fe45c38742) (w 0x2e42e1835d14d2 0x259a072c1fd14ce 0x277c6b1864f1a42 0x63c074832d136a)))) (q (q (q (w 0x1c9435d8a7b1996 0x34b41c389610e52 0xc4c490884310ca 0x6dc0c682cf14d2) (w 0xe3405c8301036a 0xd7407282bf0782 0x7f435081fd14ce 0x80c4dc83c08173)) (q (w 0x76c6cf8359044a 0x298c60740e586b2 0x80e34d8823031f 0x394101818f103d) (w 0x7f2072c0b903fa 0x3674607418f94ce 0x398c096420386ba 0x19745508e051c02))) (q (q (w 0x4b61ae8beb1b0e 0x207c09682031e41 0x63c07280b91242 0x39618283f08173) (w 0x2e60fe86a10171 0x315a096c577092d 0xd34029818f8d3a 0xf0a0fec173036a)) (q (w 0xe8c0fe8a4106a6 0x361c57141fd82e6 0x80e0b98f6d1482 0x3d0c1e082c518ad) (w 0xc060b9834d0d3a 0xc040ed8e350391 0x2e40b9835300a6 0x2eb41ad8e2c8603))))) (q (q (q (q (w 0x80c1808f4f0576 0x2e40b9834d03fa 0x7f4561803483fb 0x2ce201ac0b900a6) (w 0x36746ef41fd958a 0x2e401a82b51bf6 0xd415a8dfb1be6 0x28bc4be40358172)) (q (w 0x23ac4b988de8173 0x80e47388e511ba 0x239c472828711d5 0x14dc2c84287817e) (w 0x121463581c68603 0xd662d88b7886a7 0xefa1adc2010259 0x2fa2bbc2bf06d6))) (q (q (w 0x5cc0b145c39326 0x1ff656180be82c7 0x13d22bbc1b70aed 0x1a8c68444f586aa) (w 0x1eee35087ba903f 0x22ca3dfc6a10f7d 0x1a7404548238922 0x22ce1f38a568117)) (q (w 0x2e4a4c9c6a1191d 0x158c57049b98d3e 0x277e2488b6a8ac7 0x366252bc3d918dd) (w 0x1a844564a6f8922 0x2b0e1f48b64915b 0x2f6a1ecc3d90861 0x7945934431817e)))) (q (q (q (w 0x1bd60e086f483cb 0x1f8a065c0cb0a4d 0x66c75947e38b4e 0x1ae635186b8958b) (w 0x2eba059c69b0165 0x183c1fb4ae18922 0x2d61e780b487ef 0x4ea496c5091259)) (q (w 0x1a943c9413b879e 0x1b160e086c48d4b 0x137212bc25712d9 0x19d439944dd8d46) (w 0x18e00680628d47 0xed234fc69f106d 0x29b21dac3a9017e 0x198c0454733805e))) (q (q (w 0xfae1f588b28117 0x260a2aec69b0ab9 0xf945614793817e 0x30e06180ca906f) (w 0x3ae2065c3570ef1 0xf8c38f47798d42 0x10d6087843487c7 0x1c7e1b583650011)) (q (w 0x104c0028afd1045 0x1252459c20d19e2 0xd23b6c97b0eda 0x2e46f4496d979a) (w 0x22402982b51bba 0xd3453381c90b5e 0x52473540b9806a 0x383a1a6c56d0ace)))))) (q (q (q (q (q (w 0x159e0ed80b906ba 0x4424bdca9f0171 0x298c4bd49838372 0x298e05c835d1b3a) (w 0x76c55089830195 0xd741968035090a 0x36742f240358172 0xd742b380cb12f6)) (q (w 0xd44bd49838172 0x25b201acd9d040e 0xd24bdcddd14c6 0x260c2b380b906ba) (w 0x2e40b9896d12f6 0x2a3c53b8a48806b 0x3c446340b98e86 0x15c0c0435d9072))) (q (q (w 0x28620b0c16502c2 0x56c71145678366 0x25ee6358b6e92db 0x260435d898511bd) (w 0x5f408249839392 0x6844764a49831a 0x23a419d896894c7 0x15d42734a6d91a2)) (q (w 0x29de1568d2e89cf 0x5ea54fc98f1519 0x21dc3f1416182c2 0x26bc1a383b690ef) (w 0x5b43a4874b03a2 0x2bce65e8f409587 0x1c2c3d64afd9ed6 0x40446647ad98ea)))) (q (q (q (w 0xacc1b38dda961b 0x13fc4bc847e964f 0xe401a804888ff 0x233407a883e8073) (w 0x236a07acc4b0a2a 0x1bd25a2c8e90942 0xe1c1c2805104a6 0x8f41c88d0e96af)) (q (w 0x201c34b4b658522 0x2da63478634900f 0x245a5b5cdd5092d 0x24dc46388df13c2) (w 0x25925b7c88311ee 0x2a9e47388cf154e 0x2dc605f8ba311bd 0x4fa5b9c59916f5))) (q (q (w 0x236a5bcc1450612 0x2eca5bfc8570726 0x2e7c55b4b858486 0x1adc36d87231caa) (w 0x11841ef4b938dba 0x20e419c88de87bf 0x2ebe0ad88c6973f 0x20e25d8cda700a5)) (q (w 0x249c46f8943011e 0x25cc4ad408f817e 0x24c44b3893f12c2 0x24c614c8628924f) (w 0xc8411d8ccd00a5 0x1c8c35b838b1716 0x216c3e786db0dba 0x219c16e88631802))))) (q (q (q (q (w 0x2f0e69385ba9783 0xd2c427803510a1 0xd8c5604bc78682 0x37842ba83249583) (w 0x2092192cb131342 0x10943a54bc7978e 0x3ee07d8d34979f 0x11ae231846b0bf9)) (q (w 0x2f4611182190b79 0x2f6e6b7847b1641 0x38e1f88aa301c5 0x26825f1cd5b119d) (w 0x90c4e04be58a6e 0x35bc1128e6697d7 0x2bfc5d94bf59a22 0x8dc2204aff9336))) (q (q (w 0x2fe61b18e808883 0x19a626786690ad1 0x31825fdc45d0931 0x2ccc0188c09805e) (w 0x3d4243ac03510ea 0x11146104c0f806a 0x2ce4040889a982f 0x24cc0cc88449137)) (q (w 0x254471989289837 0x24a62d585a5126e 0x34aa61ec5370a25 0x2e43fa4c53806a) (w 0x315e0028cde8173 0x10ec340850507e1 0xc145218c710286 0xd8c085800b025a)))) (q (q (q (w 0xc4100820b18ae 0x662014cbf90052 0x22545ec8a551a82 0x50e4218909129a) (w 0x2e8c35d873d0532 0xd405f8a7d0d32 0xcc40ccc0530032 0x268424d86c68417)) (q (w 0x20c444d874a8877 0x14e44c9883b104e 0x1afc2988535109a 0xd405f843a8d8f) (w 0x20c445b88a68877 0x1b1c4c9883b104e 0x10ec35f884d0a72 0x6401a80bf0756))) (q (q (w 0xe4002800710ea 0x10ee0148c5700a6 0x1cf422681431301 0x640cc843b0d32) (w 0xe4002800710ea 0x14c53e86bb0052 0x82c01a80bf18ae 0xe4002800710ea)) (q (w 0x2e1a0a1cc570052 0x1c6e641998b42 0xd840968c608417 0x2a4c62b80070332) (w 0x4b41ad832c825b 0x4b662b81991526 0x303c2ca83310535 0x154c4718a691bf6))))))))) (q (q (q (q (q (q (q (q (w 0x2c45a852f18d6 0x12c424d8035017e 0x14bc0d14199825a 0x303c4d08035090a) (w 0x4b424d81990052 0xd7a096c035017e 0x4b40a181998226 0xa42a988b4825b)) (q (w 0x333a014c12d181e 0x2c4ee89bd08e2 0xd405d8037082a 0x4b60858ced031a) (w 0x2520a1c3551e05 0x26f406e813f09fe 0x320c0368267013a 0x37420685588537))) (q (q (w 0x8040cb8c870066 0x2ec0a1829b0012 0x314c01b812d020a 0xa401a800b031a) (w 0xa6445640338216 0xce0198c0e825b 0x15b42b584e909b1 0x3bcc4e48b370f06)) (q (w 0x1a7479e41438d42 0xd40824197817e 0x11640338b6c8403 0x184c387406795d6) (w 0x8d42fa429b8532 0x42c10543558b8e 0x207415188e686b7 0x38e40e68d1086bf)))) (q (q (q (w 0x32443198496839b 0x340c459440d8826 0x104c68180e48877 0x11c6760886281cb) (w 0x13661cd839f0025 0x4446a180071811 0x389444841118b42 0x5fa29cc1c1038a)) (q (w 0x164a2accadd0f02 0x1e46a046c78f2e 0x2f6473447818316 0x213675488a88f2f) (w 0xc7a44dc38d1789 0xf1c1c6833115fe 0x22a634c8717078a 0x2cdc3eac7d510cd))) (q (q (w 0xe341a88b85073e 0x1e0c44c83c5078e 0x50c4b343519392 0x234c14782c517d6) (w 0x22640018765006a 0x6dc4ae8351121a 0x40407b8845136e 0x3bcc381801d0102)) (q (w 0x24434c8b391402 0x56c491803511a6 0x2f7c4a085c31172 0x50e45c80891172) (w 0x13cc215849d10ed 0x19044d082fb04b2 0x2f2c5048ba3133a 0x6b405f890d1132))))) (q (q (q (q (w 0x21142a388eb0696 0x39f468b851886a3 0x50c05f8a0090ef 0x25040a188eb035a) (w 0x31e42c048ad908a 0x2cac4b585e31a6e 0x2d0439e87f71316 0x6b405f85a10d32)) (q (w 0x21da4dbc14311d6 0x18a43bce7d1a7a 0xcb43c78aeb0496 0x21dc0ef83571cc6) (w 0x39f401481a3041e 0x262c39a8b2b12d6 0x12e44db87f70d7e 0x23ac0d680bf12a6))) (q (q (w 0x1d2a031c4850286 0x15c42b984a90b0a 0x2c4c4d083470686 0x18c4b38701089a) (w 0x22e44a8890d1132 0x50c47581ad017e 0xe4456140639282 0x1afc1a187351326)) (q (w 0x226414c8701089a 0x2fc45c8951121a 0x15040a188eb035a 0x259a107c5470a8a) (w 0x151c4b5820f0346 0x1214031852f1b36 0x22b44698143108a 0x15bc29786ce80c7)))) (q (q (q (w 0x177c4cf89a10cb6 0xa3c1c68bad0936 0xd841db8b750b02 0x243c4a9833106ae) (w 0x1afc39a88eb035a 0x17920d1c143017e 0x25ac0d185811772 0x248c0a1861906a2)) (q (w 0x211445688d300c6 0x178413b8dec8bcb 0x25ec3d7877b1266 0x18fc1fb86e90c0a) (w 0x15bc2b8849f12ba 0x2c4c4d08b410bbe 0x14bc2d089630cb6 0x24342f789ff0cfe))) (q (q (w 0x1e94487895312a2 0x27245018c950fee 0xa3c4b58619017e 0x50c47588b90526) (w 0x195c2e5896284ef 0xe3413b85e505d6 0x68c3fc8a991132 0x325430c835112d6)) (q (w 0x2fc0d689c91406 0x22b446980631246 0xa4414788451282 0x50c47588b90526) (w 0x26842b88c328347 0x2fb435a8c451626 0xa4c0d183b30686 0x254448688990522)))))) (q (q (q (q (q (w 0x280c64a86bf0e6a 0x21140d688b91392 0x18c491894111d6 0x23aa0d1c143017e) (w 0x1d2a13bc1430722 0x2c4c4d08571093e 0x27245018c95188a 0xa4413b898086a3)) (q (w 0x50c05f88eb1172 0xd0c0d183b684ef 0x1afc39a88990d6a 0x9dc486895106a2) (w 0x18c4918941017e 0x50c4758845035a 0xa4c1a38ba28347 0x1de46cd820e8523))) (q (q (w 0x248c14881a312ce 0x6b405f88b900c6 0x2f840a188eb108a 0x86418c89a280c7) (w 0x25444b189b11716 0x2fc0488b511172 0x1c8c1c881a38286 0x1c0422682f30fea)) (q (w 0x23ac05f80910532 0x2ce2107c8b90286 0x83c4a042938bf6 0x1e0c0aa8292841f) (w 0xfde4a082939392 0x259c25c8495088a 0x50c05f8091041e 0x289c2b989408b97)))) (q (q (q (w 0x25aa2f0c951121a 0x17842a185e5838e 0x14bc27685cb0d4e 0x272450185931342) (w 0x2041078967090a 0x2264048890d010a 0x172e45c8143017e 0x105419d808b11a5)) (q (w 0x23ac49985490826 0x18e031811b0286 0xf7403183010bc9 0x14bc2148583095e) (w 0x272450189670122 0x18e2428143017e 0x1dcc26d82770345 0x260417987f50e46))) (q (q (w 0x24405f89c91746 0x18020d1c14311d6 0x9f467b859f04be 0x104c4ae85bf0b76) (w 0xf6c21581a31266 0x18c2c88469095e 0x1e7c3af87770eca 0x23467586a70006)) (q (w 0x1fdc3d289c91406 0x111424287f91532 0x12e424b83f3092a 0x2604179820f12ce) (w 0x243404280811746 0x2fc4a888990122 0x172c45c814311d6 0x50c05f809107ee))))) (q (q (q (q (w 0x259c25c8495088a 0x1ec44b14063841e 0x2a6445c863b04f2 0xa3c24a84450ff2) (w 0x259c25c8143017e 0x22e47268063041e 0x2c6a031c8b917be 0x22642e8833b1776)) (q (w 0x1afc3f288eb12a2 0xeac5dd4143817e 0xc720d1c9511132 0x1c5c0788b3906fa) (w 0x42c422420f8d32 0x9de19d834b11a6 0xe3c357822109dd 0x2c6c5e5898b04b2))) (q (q (w 0x2fc4a888990fee 0xc4213cc7d911d6 0x197c34b43db86d2 0xf7625a8aa3182a) (w 0x26e438380af0315 0x25444698c7912d6 0x36c1ed43f79042 0xce44b588450cba)) (q (w 0x18bc1fb44b58676 0xaac2c084b5056e 0x18c15a88eb0562 0x14dc33643f7859e) (w 0x24cc327865d12d6 0x173c06d8e310622 0x17b460a86968623 0x21141a5896b0cba)))) (q (q (q (w 0xcc448789530622 0x27ea188c4b511a6 0xfdc188863507ba 0x16041c88a4d1746) (w 0xaac15888eb1042 0x254c14782b5056e 0x272435d8063121e 0x262c1c686990e7a)) (q (w 0xc4617782cf0fee 0xb3c074831717cd 0x1aec1eec18b0662 0x1fb449943f79392) (w 0x1a8c0b1895d14de 0x25ac2f183bd0cea 0x193c4a083f70cde 0x305424d89630d2e))) (q (q (w 0x18dc59e863b0b9e 0x27243ae890f12a6 0x211225ac7f71316 0xa7c06e86b5188a) (w 0x164410817f0b2a 0x93424d84b915ba 0x248c3b68289092a 0x1a3c4a0877b0892)) (q (w 0x254c4a8890d1132 0x18443028063121e 0x2724501844512c6 0x12d430289630c02) (w 0xbbc1888391149a 0x2a645ac8bb3071a 0xf745d1429f8ff2 0x2d644e486bb053e))))))) (q (q (q (q (q (q (w 0x8442da859c853f 0x184414585ff1396 0xf764b180630c0a 0x1a5c24d856f133d) (w 0x1f6437583dd0c76 0x173c33784ef0c9e 0x2a643fb898b0392 0x5cc4b580350ff2)) (q (w 0x18c5168d4b0662 0x12d610788448893 0xc4414f844911d5 0x2ecc5ac838d05de) (w 0xfdc5d1429f8b86 0xc4647580bf16b2 0x176c0e843f7851e 0x161c6b9874912d6))) (q (q (w 0x18a42e7842f0c0a 0x1af42b784ed0c56 0x26844cf87cb1326 0x170c25686bf0d32) (w 0x259c4a8890d1132 0xea4699828f053e 0xab4153858105d6 0x18aa1fbc06307ee)) (q (w 0x139c43344499c32 0x25041c683c50366 0x254448688991766 0xcc410744db87ee) (w 0x21145d9838d0782 0xfdc01a88d309b6 0x24342a38f7a841f 0x27b40dd44db92a2)))) (q (q (q (w 0x394c60d8409049a 0x2684410849b092e 0x1afc3c888eb1602 0x272435d82890516) (w 0x3bcc4a0440980c6 0x366c2a085451586 0x254448688990812 0x259c35f873511d6)) (q (w 0x259c4ae84db0236 0x331420b82108237 0x2ddc499855304b6 0x62c0748a2511a6) (w 0xd245d1425b92a6 0x38640a181a30e0e 0x62c057825b12d6 0x1aec145811b108a))) (q (q (w 0xe441c7898b059e 0x2ecc3fb8b591392 0x259c4ae83f712a2 0x83c4758063053e) (w 0xdbc25a411b8b86 0xe342e183c10662 0x20c4ec414387ee 0x278459c82a101fa)) (q (w 0x170c0a188eb0722 0x259c4a8890d1132 0x50e08d8923053e 0xd405f8bd51449) (w 0x3ac1508706841f 0x259c4a88b390622 0xd447580bf053e 0xe44107884511a6))))) (q (q (q (q (w 0x50c469803511d6 0x2eca0a1c2cf05de 0x2d620a1c1430b86 0x2d620a1c1430b86) (w 0x259c0a1896b0d36 0x1284224420f853e 0xbbc4c587cb0346 0x38645d987f70d7e)) (q (w 0x83c4b3892312d6 0x2fc14f811b0286 0x3e4246414391d6 0x81c0a1420f89a2) (w 0x2ddc469828b006a 0x18a0a1c3f700c6 0xad4685425b8512 0xa7e03188eb1a66))) (q (q (w 0xc4669b85e307b1 0x2fca17fc2ff143d 0xa4c35941a98352 0x2f3c2258083010e) (w 0xfde3fc875b1aae 0x102624c80611665 0x8ec0a189d70235 0x254c12d815b16a2)) (q (w 0x170c04889c90d76 0x243444c83f71246 0x15cc4d084ed12a2 0x258c2e18091133e) (w 0x50e6748c448237 0x279a08dc11b1281 0x6cc527425b86f6 0xcb4018808a87ef)))) (q (q (q (w 0xcc4087852b19c2 0x18c58d8ba311a6 0x24cc08d828f0a5e 0x26842a388450a6e) (w 0x2502018c0910b86 0x160465e886717e6 0xc447582a7055a 0x18c4b58547108a)) (q (w 0x46c04885c31342 0x18ac1b38aec8063 0xa9c15689670b02 0x1afc3e58063056a) (w 0x2442e189a10a5e 0x105e018811b051e 0x8c431588c50b01 0x18c55086850b9e))) (q (q (w 0x23ac5d18331051e 0x46c1478031082e 0x1f2c04889a10a5e 0x259a018c5c30d7e) (w 0x3e3c32d8b0101c6 0x9c403686971042 0x2f452d817f04d2 0x254c0ef82e7018e)) (q (w 0x72a071c091121e 0xb9434b862f0ab2 0x197463c80cb0606 0x82c19480e30b02) (w 0x18c37f890f19c2 0x3a45a8894081c7 0x1afc3c880e30237 0x2e8c198838d0062)))))) (q (q (q (q (q (w 0x26045268b130ade 0x32b2071c0910b86 0x24cc4fe8ce51baa 0x248c24b83f316aa) (w 0x234c6c2884513c2 0x2544486889901c6 0xcc4018849b00c6 0x38e04885c31746)) (q (w 0x24cc2bd84e90a29 0x3384074810f16a2 0x7443b3835b0116 0xd2c1a488d3108a) (w 0xe44071896b1636 0x226458984690726 0x1fdc3b7806312a2 0xcc44c082f30062))) (q (q (w 0x38e04885c31746 0x282429b810f1265 0x72e01885830122 0x46e04885c30235) (w 0x296c245845d19fd 0x3406380bd07e6 0x16040f38a610b7e 0x1bfc6cf83290b9e)) (q (w 0x1e947b286850d02 0xc424d85c30fee 0x18c670895d0a5e 0x28241ad808a817b) (w 0x46c67080bd12d6 0x160c5d1833100c6 0x2604526803101c6 0x250205ec0910b86)))) (q (q (q (w 0x248c24a84451722 0x226405e88d313c2 0x1fd45198951121a 0x160c04885c30936) (w 0x22a05ec03101c6 0x38e517832d040a 0x19cc352842b0fc5 0x16d41038dd71c5e)) (q (w 0x46e1d4820b0116 0x173c134c63d12cd 0x46c0e586730d4a 0x22641d98259071e) (w 0x1fdc4c5809100c6 0x126c2e186bf0e6a 0x46e05e828f0062 0x28bc07182770115))) (q (q (w 0xa3c031811b0662 0x68a071c96b017a 0x96c1ee411b8c46 0x18f41458da503ce) (w 0x1bac08d89670c76 0x262c0318279071e 0x1fe454c87f70d6e 0xecc14783a90936)) (q (w 0x1cd404888d30676 0xc42e180e30d7e 0x33fa048c96b017a 0x111424d83f3090e) (w 0x14fc17d89a481c7 0x190433782590852 0x1cd43fb898b0766 0x2ffc2df411b8d7e))))) (q (q (q (q (w 0xa2411d860101c6 0x2c84302896312ba 0x1fdc3d280630c76 0x126c2e187f91532) (w 0x258a071c28f0062 0x125411d84450c02 0x128431089230512 0x2a6403180e312ce)) (q (w 0xc424d85c30ff2 0x188c13440e3851e 0x126c04880e30b9e 0x24605e828f0062) (w 0x8a47b48477013d 0x1f544a040bd83b2 0x2f422285811f0e 0x2084593828b092a))) (q (q (w 0x259c25084ad1246 0x1fd4519806302e6 0xc414f849b0b86 0x190205ec09111d6) (w 0x21e419888450a8e 0x18442c0839d0782 0x2f44b585c300c6 0xa7c31e85cf0c76)) (q (w 0xc424d809111d6 0xc449184a112ce 0x12844b3863d1b4e 0xa7c24d80631246) (w 0x2d52071c0310122 0x257420989330a6e 0x1f6c31e896714a6 0xa2c24b81e707e6)))) (q (q (q (w 0x170c3fb87a500c6 0xd4469829f0936 0x2f44b5809111d6 0xa2a018c0e30062) (w 0x2f2a031c63d16d6 0xea405f8b391d7e 0xf9c30785628123 0x2fc3338bca817b)) (q (w 0x6e464440e38752 0x32220d1cbf7040e 0x33c446e8b4f0a5e 0x2fdc1f980bf0346) (w 0xd445182070b42 0x125445741a381d2 0x17d415b86331016 0x340308c610346))) (q (q (w 0x1ab41458cad1e6a 0x16844fc820711c6 0x228c52280351146 0x133432641a3806a) (w 0x1f0c353874505b2 0x187c30686570f82 0x13c010825d0442 0x269c6e98abb084e)) (q (w 0x119c3fa8a8f0ff2 0x355a0e5c599029e 0x16242b5425b9026 0x15cc5134269891e) (w 0x5cc42142718ae2 0x9de34e86a1108e 0xf1418582bf147d 0x211a13cc18d0786)))))))) (q (q (q (q (q (q (w 0x294c2df852f15da 0x126424d83f30b1a 0xc7c1988277092a 0x61c3f4883f03e2) (w 0x1e443c1856b088a 0x1afc4e487170f4a 0xd441686990fee 0x56c0d0882f04ee)) (q (w 0xa7e04488351072 0x266c5d982150481 0x20cc1c680fd1cae 0x225c1628c1f1152) (w 0x20ec418829f1086 0x20bc01a882d04ee 0x3d7441c815b0342 0x8ec6a34241831a))) (q (q (w 0x20cc1c68e571766 0x56c7c383c715e2 0x63413b8f5d1072 0x20ac0d0882f0566) (w 0x210c5678696853f 0xe8c60f8279078a 0xa7c120856f0b12 0x3d7413b86bf0f96)) (q (w 0x9060d0882f031a 0x24fa13cc6a111a1 0x1a742ca429f8d42 0x5cc3508f4685b3) (w 0x65a172c05315ce 0xb9405f41978d42 0x10f45b442e584ea 0xca644586d085cf)))) (q (q (q (w 0x3cda13bc277017d 0x2be41adc9c10dfa 0x105e6c8852687bb 0x2902224c5af0391) (w 0x77c0ec8f4f16be 0x63a23bc173006a 0x62a0c7c0bf02e6 0x300407884879726)) (q (w 0x6340db81b504ee 0x28f41ce8c1f0062 0x5cc0c782c5006a 0x301c240448d817e) (w 0x2b8c11a8237017e 0x146425c8611091a 0x5cc0c782c50daa 0x2b8a0c7c7fd017e))) (q (q (w 0x8d605f83a1073a 0x7220c7c089031d 0x8de05f82c11742 0x3c82240c6a110c9) (w 0xae415f848d8d42 0xe8424644b5817e 0x133605f8d5f078a 0xe04198864f07b9)) (q (w 0x17fc1e6861b05be 0x1bec2d387b70c06 0x198c4e0859906b6 0xd6e350895a85bf) (w 0x344a1c0ceab0b8d 0x134632e83dd896a 0x56c14f44db831e 0xd9c60344ef831e))))) (q (q (q (q (w 0x305434b82cb096a 0x63c13a80bf09b6 0x2fc1b383dc896b 0x1b7c0a6827687bb) (w 0x1a0429781ab0092 0x1204018829f07ba 0xe042f585e9096a 0xd413a8a590b42)) (q (w 0xfcc268818f017e 0x9fc0f385cd14a2 0x1ca450686bb0ee6 0xd6c277838b0e4e) (w 0xa3c17282dd05be 0x5360c785a10062 0xb7e41280f11781 0x3c40ad8b930fdd))) (q (q (w 0xc414f83dd817e 0x2fc1b78277031a 0x5341e283c1031e 0x9e20a6c197017e) (w 0x12d605f8035031e 0x1a3433f414d829a 0x136e0c78d1289a3 0x1aec66e8dc104ed)) (q (w 0xc416e83850e52 0x63c172848d0902 0xe8c1ce83a1071a 0x136c25a80bf029a) (w 0xe1a0a6c18f14ce 0x12320c7c39505ae 0xb1428c42e586ce 0x2fc1b682e4872b)))) (q (q (q (w 0x21e41ee827685cb 0xf140c68035147a 0x299c15a8aef0062 0x12d605f814d00a6) (w 0x9b47d084c10d2d 0x4e460087f30092 0xddc23b812b036e 0xc416e84b51a76)) (q (w 0x18ec59e82370be6 0x37ec01a8a3d0c6e 0xf140c68a2d0662 0x5340298a67056a) (w 0x2a643dc4237817e 0x340424b87130ffa 0x18b457781e71baa 0x28f40e4828b0062))) (q (q (w 0xad40cb8331006a 0x2fc11b8a2d0c0a 0x8de533814d00a6 0x1b7439186b70c8d) (w 0x9dc07887ef0db6 0xb740ad82b315fa 0x14c1538e3d091a 0x5cc13c8031029a)) (q (w 0x12d605f8035046e 0x12040808ea3111d 0x12d42a98b250092 0xb9457e816b0a5e) (w 0xacc018848d04f2 0x14c71e8035054e 0x2fc11b8173029a 0x5cc1ee8278896b)))))) (q (q (q (w 0x9dc01880bf006a 0x63411b83c106de 0xa7c05f84b5078a 0x8de05f823702e6) (w 0x14c15a82ad0919 0x8dc1ce83a1029a 0x36940e4429f817e 0x5340298a67046a)) (q (w 0x8d614f80bf046e 0x337402486df04ed 0x193c05f803516ee 0xb743928a7b0c92) (w 0x16846bf835b0b32 0x2adc39486bb032e 0x13340c6838d0062 0xe8c240814d00a6))) (q (q (w 0x8d40b9848d05ca 0x2fc11b839d0742 0x5cc240814b053e 0x2fc11b83a3046a) (w 0x28f40b98278829b 0x2fe0a680bf006a 0x65e38b814d8d32 0x274a11ac1a10ac1)) (q (w 0x2a6a11bc2a9055e 0x2fc4dd4277817e 0x83e0aa820e84f3 0x2d5a14fc78511d1) (w 0xb9610e82dd0666 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,9150666050926625734784),(1,14794586003383372562438),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(13,239478555724340992991440336951216474191485872852090890),(20,136903090692231),(24,114),(25,113811735502881),(26,1581239),(28,1753174),(30,65289410570967669760229511),(36,14362787926),(41,1425454),(49,8892267506062165672111),(51,936862535705043083),(52,58337054090517623562469515),(63,927841582420713489),(69,126456119214201),(71,113648177592711585935032410),(72,292764765795909654),(74,66498631664601462463430801),(84,14315123807346273828881),(85,58654781710054496814330220752262135837),(89,544997684231667760),(90,2028471242300489109506482273075206),(91,916177787583101432530488442964),(92,8486078798438089809970),(93,15369502753),(94,1117025214175772877),(95,129),(97,118761685672083),(101,9187559539074045223080),(102,56825306493165181198278796),(105,1116998272919207993),(106,1117019163707097216),(113,4464639044722836865056),(114,69823399137573463825858662),(115,544757697290793403921059741836),(118,1121523314298642585),(122,846820506821127387566534443087),(125,1396163716931960851),(130,12886179873),(136,1040449175492681894),(141,11693362435305816080450618553291928403983150104608),(142,103370832354893808502767703),(143,136904701575337),(145,1026942225639669967),(150,34155991723241357808361504),(157,2332724718724998253256490438705158),(161,2028461336664185536115473922473990),(166,432),(167,576519582752784426),(175,75264524502480783842451601),(176,8117414157133615890578),(177,136905372663886),(180,576949881743031783260824199348),(181,136903694753973),(182,2434136767347830231678982132613144),(185,16712081601),(193,856757874586225719177231654945),(199,1414193508469940250),(200,14362001441),(201,1116998271174115361),(203,311),(204,118211393020039),(209,127005874454574),(210,6641602578040793268257),(211,94906432701313936800473115),(212,576510785451728925),(213,12618090910408166268998),(220,119310837670039),(221,62871226962413673927286920),(227,9187564034978701901902),(228,16175136961),(229,1427404240707645428194422476832271544059478050),(230,75264524642111064458494120),(232,14905419600110310195234),(233,873791246241448070),(234,873793445264703622),(235,873797843311214726),(242,1026919682832433320),(251,10846928735012546469894),(252,10847144907794660253702),(253,10847144912192706764806),(254,6789226048229694767130),(256,12282200097),(257,13651626560119993008178),(260,571997214079711165617330774162),(261,100617059221639),(262,69823804979453883109982342),(263,12766687180113188610067),(264,1035927981128999046),(265,1035927981531652230),(269,1540278906819895321),(271,1441222253865271325),(277,7121217923957040218145),(281,927825093705998360),(282,7084369463005371703319),(283,7084360469555918807073),(284,4722884455657577725994),(288,968357492499423256),(291,10994736874783114616842),(293,11678351531),(294,11544125578),(295,100059182391339),(299,1639370192847233067),(301,4722848418062922276934),(304,103367400792108542871592982),(308,856755455849084218238610710554),(310,1117027412192166038),(312,14315123812294747291714),(315,11806425149670160793647),(316,62129386946608),(323,1035933475196633138),(328,4722659242686699274265),(329,576510785048805395),(331,123324084731801904668377138),(333,38690090848684714022527008),(335,886437612163876186140134916160),(338,2271877479334687806636249575604240),(355,7084382987553988771984),(357,8855504605810728960144),(360,4462667441651496664702395689869452),(364,1585333595194130464),(367,702645108444758044),(369,11289920813158069854226),(370,52174531574135881825911141957540126766),(371,1085489020795486409),(372,12215279762),(374,8486470661086043586694),(376,112443752355270242096283730),(378,113261911916591),(380,108208048162776981355307078),(382,126034796609696959604080660),(383,8523229028602338467990),(384,12987084355170455969824),(386,13893214406),(390,136904768463029),(392,75264524642109967228846253),(394,59822521210098784730594229708680224808),(402,7600761199083632918560),(404,2547993),(414,28913143082234421342762507590416400439),(422,856711332602670283501880361034),(424,1010197761372856658194415747097),(425,616566985757434843652125376704),(426,9150666051479267647654),(428,130304208887976),(430,100065759412247),(431,864770300876505137),(440,9187505471138766872729),(441,108205575952294483059064879),(444,105563586011200),(448,8560329705972183736494),(458,1085497266461483153),(474,1441187618913386528),(476,13825064987),(477,136905372786883),(478,9187582063121241071810),(484,66526628151328),(489,75264524642109967430238414),(490,13960241230),(492,8560329705974331482318),(493,75264635128894884081246356),(495,14795212040019890470978),(496,109412029908202684592807978),(497,74962293182703809349656776),(501,118210990121095),(506,38689869442725882091987023),(507,869290946692620441),(510,977373488317800582),(513,12027664488512367419398),(514,12027736546106405347334),(515,1121523315976626377),(516,13893157035),(517,1121523315976560841),(518,8892371099301170503857),(519,1121523315238314134),(523,1103500670391443606),(524,1040450275608289415),(525,103916131229862),(526,1035941177416278150),(527,64685206127272410331078795),(534,1026940026280861894),(536,9150620994039631102016),(538,9187559539076192723097),(541,571996610391708742179544744038),(543,4624936620792319960538468557439124),(544,128102769434758),(545,65289669010057027776749704),(547,2028466290842674116885172300431366),(548,16175112385),(550,508942496047685664),(553,12175256455500821782538),(554,12175328513094859710474),(555,3813882065300745560858799776979029577131638818),(557,130305953980587),(558,13691871370),(559,13826089098),(565,1630361895557537869),(566,891425031574052344718489354278),(568,1558331240091443282),(569,14832722075),(570,247607957531410640065261748242),(571,132504104575133),(575,72846340947973834647601346),(579,58337164568263999306809366),(584,14497276099),(609,75264524556531677361733805),(616,136904768463032),(619,12470404365078758055954),(620,8412584596254762442899),(622,34155991687204313848209440),(623,8486475167988299972808),(624,117661972979858),(625,14228807826),(627,38689315986346727757316125),(632,1085481322602963049),(634,100617461899411),(635,203417369329699),(640,75264524642103368145567896),(643,13208337187768711700553),(652,1085497266461343889),(653,310372248648528833011484091986929035346056),(658,68916704763853643288092819),(660,972895730300797011),(668,199017712181283),(670,9150512907648506642489),(683,100617059352599),(685,1080992019110232239),(686,544997684231733304),(689,9150670557827942711496),(691,869290946961055897),(692,190221686366290),(699,869298093518168209),(700,15052993575241854238749),(706,123616354697178089397747746),(707,172630640795674),(711,7017998479299053705295269300813850),(717,194620672491619),(718,194621209362531),(720,227),(731,118761685942470),(740,61479228978961233119319965065135325250),(747,13208620921142909927527),(750,13282160193960348811304),(751,8892357580805304238225),(755,1085494517749383337),(760,1080992019110232232),(762,9150666051479267508390),(763,7342742365850772844723108072390698),(773,32947139713123221101887532),(777,316949224232465717916732882976),(779,131957301805228),(792,14497112150),(796,1049465170840576134),(800,576527279736946744),(811,33853944681719847509622818),(812,1675405039931916340),(816,136355885252788),(820,4464630030378501595191),(835,13761568335255637671942),(842,1932092074401251350),(847,596758433233301089616807788576),(850,4464621020978478514208),(851,14351864145614343323654),(852,1035945575932575878),(853,14499438098204019736582),(854,127008761110697),(855,14315123789751604543522),(856,14942159955973048975366),(857,15089733908562725388294),(858,15089887040847405711394),(859,3449143),(860,34155991687204313848217632),(861,3514655),(862,3547451),(863,3383424),(864,684610372191936536),(865,75264118800224598531629260),(866,277331515976455221854708318214),(867,38689795660253736099774496),(868,1040449725382910154),(869,105563586428961),(870,118477903405421912725274630),(873,3514649),(875,132505044336785),(876,3383583),(879,1121530462063755417),(880,810742502202245148),(881,14499591230488700059682),(882,616567892931419408538531381442),(883,14794739135668052885538),(884,14499591248083033849922),(885,3187043),(886,3394597262067920928800),(887,3186983),(890,262473513392659557448776220682),(892,3383599),(895,101167352111273),(897,3547439),(898,1121528264047395029),(901,3187015),(902,11437526291494759424041),(903,66526359715872),(904,1396146124410372123),(907,3547447),(908,2028399433919380983149711151349784),(910,576519579531337754),(911,8412584594056007590023),(912,65591900280288359054712972),(913,3416379),(917,13208332681418425950255),(919,1414189110893363247),(921,126458401448087),(923,113262583201825),(924,927820696665718806),(926,3547457),(927,3219805),(928,2028448957264014187361744988487686),(929,576524531696025650),(930,14647165200672710262850),(931,3285353),(932,14942313105852063088706),(933,15052993570294320398402),(934,3318099),(936,2028404384168011861222356129300486),(937,3187019),(939,199018785882147),(940,107212048482320),(941,3481935),(942,3514703),(945,3187027),(949,1121523315305160857),(950,8744783628215493673154),(951,3449175),(952,15200626059232449781792),(953,3514711),(956,62128313196576),(957,4722852930459380867114),(958,1292583126337929242),(959,1441257444344545336),(960,117578587792389118355488785),(961,3514715),(963,15906513073),(964,247616118703174372530829410332),(966,113812741693515),(969,1035933472109625382),(971,3568293472953451970429802359976174214271148038),(972,247615514018881117783834509330),(974,702641815480746012),(977,7674534665130150518817),(978,3449191),(979,9150666051479267893455),(980,66496823744058005826723980),(981,1080969475833340078),(982,893896075285153764909821575240),(987,3416427),(989,1585329197415661585),(990,508942495779250208),(991,1585329197147611168),(996,80273610948714),(998,125906296438807),(999,157240632016918),(1000,576491542320398358),(1001,66497856833787026402869393),(1003,8892398123648451731622),(1009,277330306866150144393750085666),(1011,4464634531778367258656),(1012,127008023109834),(1013,4722776358269995270214),(1016,66526628208720),(1017,3209985700644520198170),(1018,3408000),(1019,3440768),(1020,3473536),(1021,8892393620597372199057),(1024,614091105752709608941368705218),(1026,11806492703664302719005),(1027,75264524664624667032158396),(1031,4722848418613416312911),(1039,11806425149670160719904),(1041,972895730300936330),(1044,126456722931745),(1049,106115020226720),(1051,1035949424760234190),(1061,132505983885488),(1062,9187505475537887125664),(1066,132506990485703),(1077,12618090910408166268950),(1078,1121523865061097589),(1080,819754099772031030),(1082,932345737978658880),(1086,116010826260627),(1087,104579684274942151886290970),(1088,963869287847886934),(1090,80273610948698),(1092,1414166019941048346),(1093,3383607),(1097,8486466157489234174016),(1099,1085473624679514269),(1101,106113609998393),(1103,174242352316368503129206535781290741022738),(1107,15052993573043837698114),(1109,9150404801458388541468),(1112,4722830402015615115286),(1113,571997215260460432665081200814),(1114,972895730905047175),(1115,1842008533760172038),(1117,12885770273),(1146,3408064),(1151,114363102232747),(1154,70374918840387),(1157,136904701403248),(1162,16107044891),(1171,13651671604913836523570),(1172,24832032869),(1174,12618392664777339625542),(1176,111225898279994890608189487),(1178,12885639201),(1206,1558304301049856079),(1207,9150648031032504713396),(1208,1504264403250921542),(1209,111829881547431942942285874),(1210,576490992228941846),(1211,14351904695604249509894),(1212,1026942225639678146),(1214,1117025214175510701),(1215,1117019161626460249),(1217,7084126218045341564950),(1218,157236269940758),(1219,1288165840923402262),(1220,576523977913352218),(1221,3449209),(1222,11142342363015744405542),(1223,8412692696941886718105),(1224,193519952724033),(1225,1855545174051389472),(1226,15435874331),(1227,117659959230487),(1228,3088695),(1229,70372771119130),(1230,576527280542253112),(1231,70374918848544),(1232,70374650413088),(1235,3481959),(1236,4722884455657577693222),(1237,34759864332729215900639257),(1238,544999334170386520),(1239,123616834470152191827386402),(1241,128103306305670),(1242,1040456872678252694),(1246,8412670175645416308881),(1247,3547423),(1248,11142297321521979711530),(1249,13893156945),(1250,11806425149669892284448),(1251,131951865233501),(1252,3506304),(1254,1288079527045947424),(1255,1288079527046029367),(1256,1080969474155085885),(1258,247614002861602096447494873094),(1260,16616688747294118882158346825508143110),(1261,108205613165563492789141574),(1263,8486475169637500305608),(1264,247611886577276425851256455200),(1265,124523824041323385426673696),(1266,932354531118497878),(1267,11437526296992653131814),(1268,1819518574713471015),(1269,792375319291987964199147216928),(1271,105563317551137),(1272,8486371567602402451558),(1273,1085494516071653521),(1274,132502896615594),(1275,2629947),(1276,1044962122311065775),(1278,1121523864993988761),(1279,1121528812863414441),(1280,576510783773736985),(1281,3514721),(1282,2892097),(1283,1085473625417785504),(1285,65289410557456870878118033),(1286,3481903),(1287,2810167),(1288,4243161012903637942294),(1289,103371053648268698405306390),(1290,9187577545775973195927),(1291,62871263855890825760309384),(1292,869290946961080477),(1293,106114617548960),(1294,1121514516997619865),(1295,1040432131183337622),(1296,2892119),(1297,9187577558973267247304),(1298,1121496924475826326),(1299,14315123807345938333762),(1300,7932924192900087103622),(1301,14430003350),(1302,1085473625686343855),(1303,127005875372207),(1304,193521630511121),(1305,3416411),(1306,2842816),(1307,127008023118031),(1308,131955220496465),(1309,797207507151290400),(1312,132504104575136),(1313,136904567341239),(1314,127005875364010),(1315,1035891143059628115),(1316,8117432186925086769185),(1317,1035913683047817277),(1319,869290946692645017),(1320,15503745190),(1321,13208413754460270542886),(1323,8560329705974532849870),(1326,118211795427475),(1327,9150670557827942449320),(1328,16443138194),(1329,136352327729185),(1330,126454307012635),(1332,16711983288),(1333,12766074746088867758106),(1334,9150666030035837517881),(1335,8597218685024632193230),(1336,3481969),(1337,13651113095330674720818),(1338,131955691233424),(1339,927847637990056080),(1340,11745411121),(1341,3449203),(1342,3506368),(1343,16443400338),(1344,118761685803158),(1345,1035927975893524519),(1346,14351864152762242711558),(1347,136903359135890),(1348,864787894874734625),(1349,127008023109798),(1350,65289927079803932852248712),(1351,3416435),(1352,1116998267818156087),(1354,297137347494756763937762803746),(1355,114363102257318),(1356,3481963),(1358,38688024574640084572438554),(1359,4624921765511848427887129443590280),(1361,8892357580805304344770),(1362,14942272563556993163270),(1363,792356585627828932756778647584),(1364,869295894763405457),(1365,1666395090623021111),(1366,111830102944390724457275474),(1367,136355885293748),(1368,1035926881885814886),(1369,12685009069),(1370,11745444009),(1371,1414193508939915290),(1372,11812519982),(1373,576487143736950822),(1374,7121204408759574691976),(1375,132505044328583),(1376,1121523313090437255),(1378,70374851797017),(1379,576519580202450991),(1380,132506722107441),(1381,864771402066083873),(1382,869295894897623185),(1384,1080959577744744497),(1385,101167351906355),(1386,75264044819574826139541676),(1387,118211594215559),(1388,8117288054694178029595),(1389,1639371844329545772),(1391,118761685573767),(1392,8486497688185728516296),(1394,100616455241779),(1396,1035933475129811008),(1400,869298093920813089),(1401,869294244153655329),(1402,14564319433),(1403,8486326530506415587462),(1405,8892199941620918059041),(1406,106115019964449),(1408,1585329197147226129),(1409,113812742299787),(1410,136905573990569),(1411,100067236249654),(1412,106114617524369),(1413,62476312249936261170533370821792563266),(1414,1035927976699158551),(1415,1585333594590093344),(1416,11437499296285676986415),(1417,70374918914080),(1418,576511335945879578),(1419,123616539322239865447612450),(1420,916185041101089603360561643547),(1421,544971292731113504),(1422,13651108582381641228307),(1423,109412682498185),(1424,1121528813870252208),(1425,3210093795282921119769),(1426,869298094524833945),(1427,1121502422235472017),(1428,132502963167313),(1430,157232310493206),(1431,117112015798416),(1432,13960339531),(1433,13893157002),(1434,38689020838453646253621274),(1436,70370891874326),(1437,2066283061724913549334),(1438,132506990485680),(1439,1657386792527921231),(1441,1540348726412509251),(1442,1080977173152145472),(1443,111230326070596805665177648),(1444,1035925232752582790),(1445,106115221422237),(1446,1040449725516931207),(1447,576509136654090262),(1448,70374851346454),(1449,106115221397657),(1450,576509136654090295),(1452,70372099964954),(1453,34458149440711615975153682),(1454,118761685926023),(1456,50583440990233),(1457,1121530462130856089),(1458,15975709130773584273453),(1459,1035891143395270746),(1460,132506722214096),(1463,7600923349558388719648),(1464,864740610236874784),(1465,108203325485551235583762502),(1467,1288077325875019802),(1468,7969808679346279465096),(1469,13208413754460270772294),(1470,13356212883732445225039),(1471,927847086824210493),(1472,1639371844329496620),(1473,1121523315976364201),(1474,576519580202426394),(1476,1121530463808970968),(1477,1414189112973738031),(1478,1085494518957547718),(1479,1080992019110232231),(1480,190221686366282),(1482,500915750973232424705161973518060919259202),(1483,4722776358819750739997),(1484,1396163716999209010),(1485,13208413748962376736809),(1486,1117024664486863023),(1487,864774697379110967),(1489,576496490189815840),(1490,12322934004626561294410),(1491,1040450275608510671),(1492,1121528814205984976),(1493,96718234826095207838384153),(1494,132505111232685),(1495,12214255643),(1496,15637749806),(1497,70372771053594),(1498,9003074067446503940253),(1499,936836693155217457),(1502,1414228696466415663),(1503,409875948964806685),(1505,59485062437019639940397353020015870024),(1506,106115489857593),(1507,702645112874147868),(1508,3367548648892260790728930442054176270729756678),(1509,576496490458316832),(1510,1425487),(1512,1612345298024603689),(1513,4243003368771047079958),(1515,1085495067505336465),(1516,11806492703664101392409),(1517,1121528813870227632),(1518,1666466560019808338),(1521,1035927977571672118),(1522,576527278596030496),(1524,6040182827),(1525,11142315362309238030383),(1526,122105197422654854925770786),(1527,2068998919981883390543564107759622),(1528,75264044855604722401665196),(1529,576510785451458589),(1530,75264524664630714949877934),(1531,1040455772025577647),(1533,113813145305226),(1534,901329760518984575619112189995),(1535,401447),(1536,1277979),(1537,15089792472951141056522),(1538,886434589258986293865833160751),(1539,106115221397649),(1541,62128581705807),(1542,7627077366491404415415201427030088),(1544,131955220938864),(1545,4722884447410435317786),(1546,1026942224498704541),(1547,1558357079218675799),(1548,70427898814747242860322966),(1550,113261912653878),(1551,1085473625686147217),(1552,1558308699096408138),(1553,132502896590993),(1554,122105197364106410166902818),(1555,1085473623807074449),(1556,972895730301067417),(1557,119311374639250),(1558,1504253408134668358),(1559,8296332496021207130562548075782162),(1560,66496823744058005491163275),(1562,869298093920854161),(1563,8412584596254762442891),(1564,1085473625417654417),(1565,1085473625417687185),(1566,1540297598853333062),(1567,118207567044679),(1568,106114483224721),(1569,1630361895557636173),(1571,127008761258150),(1572,16617195862012337906097615701350211602),(1573,12618036865563303231567),(1574,14430118089),(1575,127008090284233),(1576,118761684885527),(1578,96718788228417418722279441),(1579,12282355847),(1580,1666395641519685651),(1581,103367400792108542938767439),(1584,100616455241874),(1585,136905572950073),(1586,66497856824778177679360139),(1587,1540294300318351379),(1588,13825294383),(1589,9187505488733838868674),(1590,1035927981598785670),(1592,9187505488733100589209),(1593,1121523865061171353),(1594,846849518089030855946956030024),(1595,75264155639668449299849369),(1596,136904768413877),(1598,576524531696156754),(1599,111229698818183583326920775),(1600,869298093987987513),(1601,6494033124652764766344),(1602,1121523315305275561),(1604,1121515066753458342),(1605,968375087236817043),(1606,1080992019110232241),(1608,1044962122311327951),(1610,12987084338676909056032),(1611,8855486620552029077654),(1612,13893156939),(1615,136354006221005),(1616,4169450606598625550368),(1617,1630361895557480459),(1618,32039412254177977467813894),(1620,14564352146),(1621,1040449725315375251),(1622,11745411210),(1623,1049465720126439599),(1625,132502896558225),(1626,1044962122311000233),(1627,15827824379233628250182),(1628,869287647553724561),(1629,106115020095641),(1630,106115020071065),(1631,3506241),(1632,7121294492848293650486),(1633,8117414157133615882380),(1634,1049465169229701254),(1636,869296444452053046),(1638,11745443879),(1641,1026940026482221263),(1642,1117025214175502509),(1643,8597218681173656813736),(1644,1121528813870096557),(1645,8486470663288824971398),(1648,1040432681274695830),(1649,873794544776331398),(1650,7933036814229268979851),(1653,1823994136123162642),(1655,8892267485169968095368),(1656,1040455773166624934),(1657,100617193644201),(1658,117657945956491),(1659,2089335797133173826439968242941962),(1660,13651113095329869389879),(1661,15369437304),(1664,1396179110161997862),(1665,125908511481958),(1666,29922832695026112912244742),(1667,11142090152090762821673),(1670,12765664862997775466522),(1671,130873009199294453656182826),(1672,1121528813870399654),(1674,13355960682703672369199),(1676,1121528813870317781),(1677,108208048433055081740124230),(1679,1035947225669755014),(1681,1121528814205796553),(1682,62871226962402128585384072),(1684,1540279456911474743),(1685,12886081569),(1687,13825851536),(1688,113262583087151),(1691,1121528813870252205),(1693,8412526042313250930856),(1695,864790096045736000),(1696,1751936541212762118),(1697,8523413693231168536710),(1698,411078048925822023393198867443441444667426),(1700,121510397894802),(1701,12416573609),(1702,131955220938833),(1703,91281500304216125042147366),(1704,136349643128921),(1706,224308023312483),(1707,12322906976431257542726),(1710,53199082463666751790989448),(1712,7969961829223346929810),(1715,1585329197416046624),(1719,1121528814205984944),(1720,103915661418669),(1721,1121526065158389941),(1725,131957033476281),(1726,1630362445917470767),(1727,1121523315976298665),(1730,35737819283481),(1732,136353804386393),(1734,172627352502301),(1739,972895727415115923),(1742,106115221545133),(1743,101167352152230),(1744,96768768655403),(1745,1695939),(1746,128104917229737),(1747,15637799081),(1748,70428415458710187276583046),(1749,8486466158039460298886),(1752,896308694488260742),(1754,1080977172481056822),(1756,7121262966551994310710),(1759,614088687900872197106937569428),(1760,106114214731921),(1762,136903627759817),(1763,131957301805227),(1764,193138595101796551330933850118),(1765,172636010537010),(1768,9187527987483609186358),(1769,13208386729564038815782),(1770,128106460790951),(1771,116010759012502),(1772,12322934006825852985414),(1777,15906463915),(1779,16711983320),(1780,8412539555311223431340),(1781,594274090083935937877033230476),(1783,11812593703),(1784,549957784193497929607120731413282958934050),(1787,8486470661086043488339),(1789,16175112368),(1791,74962293209725405503029423),(1795,515045625596097268704669745178),(1798,2028374673607142817089751238328326),(1800,1121530463808970936),(1801,465523393786755840861655188370248951742470),(1803,127558852468911),(1806,1026926829993599151),(1810,13355924648408021327914),(1815,945861484931391577),(1819,74962256293718160435437736),(1820,1026919682631073959),(1823,13872496542763753201720),(1825,123615100178949695544115210),(1829,1085481873164337325),(1833,114363102224523),(1834,1396179110161997846),(1835,810742502202212376),(1836,98967590600810),(1838,927840490828922958),(1839,8486430115490425069607),(1840,869298093920878737),(1841,828762948898177171),(1843,75264524642109965081100456),(1844,247607957051759260403119644678),(1846,136353267253295),(1854,1121528812259319953),(1855,131955220676655),(1857,747804643539490373091471999016),(1858,10847144907794660253719),(1860,9150666051479267565734),(1863,136903694655641),(1868,896302744545095595916033155121),(1870,1914089222441812010),(1871,14351864157160289263626),(1874,262471398731836522570574807046),(1875,1950121864328568870),(1882,262474119626695491017844785186),(1885,18777373889420711876228171802628988962),(1888,190221619183645),(1889,35738154827808),(1890,4362567736),(1891,112443752355270242096021554),(1892,10884029392041627942946),(1893,1121528813870055605),(1897,576523978249003034),(1899,1445718706331508762),(1901,503637843795665278203456558679590902759458),(1903,576511335945920544),(1907,1121528813870317752),(1911,7674768860558251925640),(1913,576510785250131994),(1915,4381530368342877992106098368331910),(1916,1269895),(1917,66498483964537087903039633),(1919,584374197137547170308611612812),(1925,4464621008333423632416),(1927,7674566196924947456136),(1930,13872496536164938293303),(1931,13208332681419566997542),(1932,9150512902143969075257),(1933,74960116241692341310070841),(1937,13651108582384393183287),(1938,27203930336646697224339496),(1941,113262583988288),(1943,1121528813870252237),(1945,1558304301049856011),(1946,1026919682966642856),(1947,108203104088588605979025455),(1951,1288142746280001558),(1952,10470162465),(1954,869298093987930257),(1955,131948911910955),(1957,19193372694),(1958,1085497266461581488),(1959,132504104665261),(1960,12886147105),(1963,98967590600794),(1966,10470228001),(1969,16643981339),(1970,136903694672053),(1971,103916198355110),(1972,1121502421430018193),(1973,10201727009),(1979,869295894763380881),(1980,869298643206905946),(1985,1085494518219399313),(1986,8486452642841458229398),(1987,106114483200145),(1988,1288108661419540502),(1989,1117012018358452376),(1999,1103508916796055759),(2000,1040450275608486038)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2387273 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x262416e827d12e9 0x2fc1db427d817e 0xec605f83b086b7 0x19c21dbc0bf0b21) (w 0x2fc33943dd817e 0x123605f866c8903 0x18a225ac0bf0cdd 0x2fc31244c1817e)) (q (w 0x136e05f8626899b 0xeca277c0bf0b25 0x2fc31543b3817e 0x156605f8b128a93) (w 0x2cd22b0c0bf0fa1 0x2fc5aa4581817e 0x163605f87ea8b13 0x26722c8c0bf0d7d))) (q (q (w 0x2fc6064593817e 0x167e05f87f68b2b 0x27222e1c0bf0fe9 0x2fc3fc45cb817e) (w 0x178605f880e8bb7 0x2ce22f2c0bf16b1 0x2fc1fa45ef817e 0x2ae05f80aa87eb)) (q (w 0x26822f9c0bf17b1 0x2fc58545fb817e 0x180e05f89a88c03 0x267a306c0bf18f9) (w 0x2fc4cd461b817e 0x189605f8ac68c43 0x8e2313c0bf17e5 0x2fc55d4239817e)))) (q (q (q (w 0x18ae05f89048c53 0x3bca31fc0bf1dbd 0x2fc5d94647817e 0x19b605f8c548cbf) (w 0x3b4a337c0bf1589 0x2fc5cb4671817e 0x190605f86408ce7 0x2d42000c0bf0001)) (q (w 0x2fc06a468d817e 0x1a6605f8b1481ab 0x325234dc0bf0e71 0x2fc609469d817e) (w 0x1a8e05f8ba28d43 0x262210fc0bf043d 0x2fc44f46bf817e 0x1b4605f8a008d9f))) (q (q (w 0x6a36ac0bf1009 0x2fc309401b817e 0x1b7605f88b08c27 0x1dea0a7c0bf029d) (w 0x2fc27346fb817e 0xc0605f830089cf 0x7f237ec0bf169d 0x2fc3a141fd817e)) (q (w 0xc9605f83248e03 0x1c72383c0bf1795 0x2fc4c14713817e 0x1c9e05f8aa68e3b) (w 0xa4239cc0bf1475 0x2fc5c24291817e 0x1b1e05f86c68e87 0x2e214dc0bf0535))))) (q (q (q (q (w 0x2fc1a840b9817e 0x1d7e05f893086a3 0xa4a3b3c0bf0f2d 0x2fc54e4293817e) (w 0x6a605f81a88eef 0x2f9208dc0bf0235 0x2fc0e5477b817e 0x2fe05f825a8397)) (q (w 0xe441c182530769 0xcdc19983170d5e 0x2632129c6bd0e7a 0x96e49f893d0486) (w 0x17e4245842d123d 0xa644c684db04f2 0xfcc2ed8a0d14e2 0x43c2a984168707))) (q (q (w 0x105e1b186df143a 0x1afa3c2c3930e0d 0x17dc46f478f8476 0x14bc34145f791ca) (w 0xabc154800e8f2f 0x65e0cb8d008f3f 0x31923d8c2dd0ac1 0x1bec46147b980ba)) (q (w 0x33923e8c7e90f87 0x1bec14588c30f0e 0x18140ed87d10422 0x1a82108c8cf000a) (w 0x54410880490aea 0x442108c8c7109e 0x166474e4111840e 0x247448f87d18bb6)))) (q (q (q (w 0x1bec5b385fe8fab 0x250a3edc5db1532 0x18143ed47eb8a6e 0x181411d87d50476) (w 0x1fb626f89de8fb7 0xdc41ac8f65132d 0x9843448681160a 0xe413285b1127a)) (q (w 0x3e4624858c8fdf 0x1fbc4b2853b0a66 0xfd426782610a5e 0x252401c83fb127a) (w 0x9862e587731122 0x634467817d0401 0x3a40ad868d0d7e 0x24f417686910d1e))) (q (q (w 0x16402e800d000a 0x25641308265049a 0x181411d87d50fb6 0x18bc6448e3684c3) (w 0xa2c630851f06b2 0x81c4fc8bf70d5a 0x994125800d0b42 0xfd43c788ce87eb)) (q (w 0x1e3a29dc26102b6 0x14ec08888cf02b6 0x446132824b04c2 0x24f229dc15b0d7d) (w 0x446132824d0222 0xc243dc81970421 0x116c11d8a2d0662 0x1a3c34882650496)))))) (q (q (q (q (q (w 0x237c37d88da88b7 0x16c40f3820908b6 0x44088823b0c0a 0x9d413081a3001a) (w 0x340222dc2650496 0x250c46387170676 0x5fa2c6c6fb029a 0x3c640cb40e181c2)) (q (w 0x181422d858d1186 0x81c0f381110476 0x99412585a10fae 0x31ac1ec445b84c2) (w 0x116c2f18b211712 0x16c430787d70502 0x92c00882610b42 0xc9222dc68904ca))) (q (q (w 0xff43dc809f020a 0xdc45f883090a5e 0x142d8867f0cfa 0xd64344869100b2) (w 0xa0413085a11afe 0x11ec34782650496 0x37421fec45b1b8e 0x452317c8c31942)) (q (w 0x16dc29686ad8aa6 0x138c00283fd1baa 0x3422d8dc707da 0x9941258261040e) (w 0xb74080832087fb 0x1f0e3e188c68f1f 0xe40a687170f1e 0x18140f3820707fa)))) (q (q (q (w 0x92c08882610476 0x14bc2fd43fd84ca 0x5ac6a6818d0fab 0x1a442d88b27109a) (w 0x16846bf835908b6 0x5ae132824b04c2 0x358229dc53b0c5d 0x2dbc29d852f1d1e)) (q (w 0xa3c1fa816b1492 0xff414585c71a86 0x8ec3028d7f06b2 0x1413085b50b42) (w 0x994125805900ba 0xfb4271868f0d22 0x5ae006845b1b8e 0xd6648b858d11bd))) (q (q (w 0x1bec461853d1a01 0x34043e1435986b2 0x1c5c1ac83c10662 0x81c1408359829a) (w 0x116c0b58e8903ce 0x9842d0823b0c0a 0x1a44132824b0222 0xf045f8835882d7)) (q (w 0x44411d86050b62 0xa040f389f90d22 0x92c13085a10b8e 0x292419243f584ca) (w 0x2c7c635847b1a4a 0x19f41b8852f14ae 0x181418487b906b2 0x1a3c02c81110476))))) (q (q (q (q (w 0x79c65a85c50d12 0x3400885b10412 0x27e42e3828107ea 0x92c34885a104c2) (w 0x5ac2e7805d04ca 0xc2433f83588613 0x27e42e381e70502 0x1a44344816b0b9e)) (q (w 0x99411d86050496 0x93408882610b42 0xe2088c03104ca 0x13144b6416b8a56) (w 0xa062c8873484c3 0x1adc1ed89e71285 0xe1441c872501be 0x231c1c982dd1646))) (q (q (w 0x13ba184c85b11be 0x21a42ba86730156 0x2ae4aa889d11da 0x14dc1808a210355) (w 0x283c0d543018aea 0x214416e853713ce 0x133c0558301109e 0x84475387748157)) (q (w 0x384429783310356 0x1b2c18480ab02c6 0x82401c82e901c2 0x121411d87e9040e) (w 0x1a2434786910062 0x1db402c805d001a 0x12e424d80110b62 0x7246f1849907e6)))) (q (q (q (w 0x1e1c14581e70c5a 0x92c12681111ca6 0x180c43040ab84ca 0x8263c981a910c6) (w 0x151c090c3290241 0x25944678841063e 0x25fc090831e8423 0x84430188cd107e)) (q (w 0x63429380d301d2 0x33c28184fd01ba 0x3840bf817d1bd2 0x24f430189e4819f) (w 0x14241a980cf0412 0xa2c0f380ab0d52 0x18b43c383f30392 0x394c24c876d0936))) (q (q (w 0x14008805d00b2 0x183c126824b1bc6 0x16c401886910d1e 0x23fa055c11104ca) (w 0x4440558dc708f6 0xbec38040ab84ca 0x53435e82d70e5e 0x330c0b2817c819f)) (q (w 0x4460db8acc81c3 0x15242fa85d11275 0x12b4145828f055a 0x24fc2d08111102a) (w 0x4864a185db14e2 0x17d42e382310781 0x16843978a83071a 0xb740a686bd127a))))))) (q (q (q (q (q (q (w 0x5f60f38031118e 0x237c0be812100a5 0xd0419d81e71072 0xb742b083210662) (w 0x250c0a68717118e 0x148c01c41218062 0xd24240852f0a16 0x193432884c51e4a)) (q (w 0xc9c17582cf14e6 0x166401a88df1b3e 0x5fe1f9893d0062 0xcc4240858b16e1) (w 0x152421181e702fe 0x18243038b7b1ba6 0x24ec5a385990ba2 0x16841478cf31c6e))) (q (q (w 0x269c538893f127a 0x262c2e18a8f0bb6 0xd401889430b3e 0x17446f78dd282ff) (w 0x24f40bf8a2f1276 0x250c2ed89a7127e 0x5fe07481210062 0x12c2cc8b1d19ed)) (q (w 0xb3c2fa87131276 0x367c193838f03b6 0x23dc2d08b651a1e 0x79c2e18a8f126e) (w 0xd446f829904b6 0x90c49f80e90242 0x1c0c49e817f00a6 0x3c92104c031029a)))) (q (q (q (w 0x181c5bd84230ca2 0x166405981eb1c7e 0x24ec5a38391071e 0x824198835504ee) (w 0x14c12d829903ce 0x48401a88df02fe 0x24fc49e85a101d2 0x29c40a687030e7a)) (q (w 0x167c4c585db134e 0x482059c0311286 0x142c287864d15ca 0x14bc1f9852b0072) (w 0x24ec2cc855d16f6 0x24fc49e85a106aa 0x170c54785db134e 0xcc405980311286))) (q (q (w 0x8262e88dd282ff 0x96c0298e371276 0x3404463803511be 0xcc40bf81e7044e) (w 0x1c0c49f893d0b42 0x176c4d3814d0e2e 0x14a0bfc0311286 0xd410388df04b6)) (q (w 0x1c44389421183ce 0x1c3c33585488497 0xf040c6828f095a 0x38e440a839d0786) (w 0x14c6ce811103fe 0xd0446f88390496 0x231c16e8d0113ce 0x79c104893b0422))))) (q (q (q (q (w 0x1c0c49f893d1272 0x269c538814d0e2e 0x5fc01889430bb6 0x8c41258ab88223) (w 0x82449d85f50b8e 0x1c5c49f893d0b42 0x250c2ed89a7029a 0x44419688c705ba)) (q (w 0x7fe018817f0166 0x14bc28683f302d5 0x16642ae8b7b0c9a 0xe443a8416b8062) (w 0x1c4c39788df015a 0x12d4029865302fa 0x8542e782311b4a 0x5ac49d85f50b8e))) (q (q (w 0xb740ff80230632 0x44419688c70242 0x2a3c4c580b302fe 0x170c2cf86bd134e) (w 0x16844a1814d0bb6 0x24dc44188f70062 0x1c4a056c93f127a 0x79c53c40b38312)) (q (w 0x1a1c32c411180a6 0x193427582fb0162 0x19c42fc82450c92 0x44426d81890d7e) (w 0x8c2e385cf0166 0x1684680831d03ce 0x24fc49e888311ee 0x1c5c16e80ad0cc6)))) (q (q (q (w 0x2a3c2ed8a71029a 0x1a1a088c0310b86 0x4863268ec70162 0x5ae2608a9509b5) (w 0x1f64081876309ad 0x3b1c09084eb0162 0x5ac2fc86490c9a 0x19c4122823f05e6)) (q (w 0x176c53882dd0d7e 0x237a090c5c3151e 0xbac1998f571b3a 0x624090416b8662) (w 0x198c49e888311ee 0x3d5a090c0310b6a 0x5f66ce83c1073a 0x1abc1c282451d3d))) (q (q (w 0x5f446f829d0756 0x5ac090828f043a 0x220c47b85a11afe 0x1af416e893d126e) (w 0x4861988031029a 0x24f409080b300a5 0x39a2059c03105ba 0x23dc5ff84db0c12)) (q (w 0x176c53889371106 0x7bc389872f05e6 0x1c5c19082190d7a 0xeac1c24121829a) (w 0x5f414288df0476 0x7e20bec331051e 0x182435786ef003e 0x14c0b5817d09b6)))))) (q (q (q (q (q (w 0x171c2e785eb0242 0x2cc19081e70432 0x220c2d085b50222 0x2b449f893d126e) (w 0x53435e871705ba 0x2ce01885db14e2 0x10f479b8bb10be1 0x24f433f86810b9e)) (q (w 0x193c2ed89a7015a 0xb74059893b14e6 0x44601885c3151e 0x325c2dd85110071) (w 0xe2090c0e90b9e 0x13141f985110a5a 0xf7c3b2416b81d2 0x24b401c84d718d6))) (q (q (w 0x14bc0b585bb0ba6 0x14c6a581210cfa 0x340418e8a830162 0x193c27581110662) (w 0x24ec2cc8a730c9a 0x1dcc4d38a8f0166 0x172c2ed85c30e2e 0xc418982dd029a)) (q (w 0x23e449b88f71272 0x2ce056893f127a 0xd6c2f989af052d 0xcc41b1883913de) (w 0x220c539864f0cfe 0xd446f8663126e 0x44649e80310b32 0x2a641ad8e990e0d)))) (q (q (q (w 0x1a2c0b041218bb6 0x13440838129020a 0xd8c51286850cfe 0x41e01a818d13de) (w 0x11a427485790f11 0x1c6c1a78b610bf6 0x3d5c12886e70d6a 0x183412d80530dfe)) (q (w 0x367c297864f03ce 0x48419886850cfe 0x44416782d7020e 0x173c2ea85d318f2) (w 0x24fc49b888311ee 0xd446f80ad0cc6 0x24f42cc80b3118e 0x53438185910e6a))) (q (q (w 0x41e01885c3151e 0x3832065c1db0195 0x17cc1ad87bd042e 0x3d5c41c89ef04a2) (w 0x367c198836106c6 0x16ec0f380270196 0x1cd44d381071ba6 0x16d42c885990bb6)) (q (w 0x24f449b88830062 0xd446f80ad127e 0x2ae2083c0b3118e 0x24fc35187bd051e) (w 0xd8c4f7833111be 0x2b405988c7006a 0x1be43b880528223 0x27bc0888211040e))))) (q (q (q (q (w 0x2b449f833106c6 0x2cc463803511be 0x176a088c1071276 0x2cc4638211141a) (w 0xe2090c1071276 0x3224297851f0dfa 0xcb46cf83f301d2 0x24ec08881210b9a)) (q (w 0x2b405988c7020e 0x1dcc2e540b38b42 0x17341f981ab020f 0xe4018852f0b42) (w 0x10f42ad41118166 0x2e416e8be28243 0x193c32e8d9f0c1a 0x9e20b5c031099e))) (q (q (w 0x34a45f1417d9386 0x2cc26785cb0ee6 0x5fe01c852f0062 0x8e4304845119ed) (w 0xb8416b8dd31afa 0x233c46888cd049e 0x133c0bf8f230c9a 0x2d0c2ed8a990f4a)) (q (w 0x14bc05985cb0ee6 0xe42cf8a7b1252 0x14c0ed8d9f0062 0x173c21e81210be2) (w 0x2cc088816b0cfe 0x1dcc69441118072 0x14bc01884cf0b96 0x13cc3a0416b8072)))) (q (q (q (w 0xb842b48f331886 0x2f8c4b983f90c1a 0x1e0c467886f119a 0x176c54c859f14f6) (w 0x133c28a81ab004a 0x5ac01885cb0ee6 0x2cc2e587731686 0x167c53d89290a5e)) (q (w 0x155c28a416b8072 0x1ef20bfc031099e 0x80c0bf80531ea2 0xd8c19782cf124e) (w 0x1454074816b006a 0x172c2cf877314f6 0x2cc01c84cf0a5e 0x4446bd85c70662))) (q (q (w 0x3aea088c0310b42 0x5fe2b8816b8952 0x2d846c285fb0be6 0x6260a6873d035a) (w 0x25820d6c6151769 0xa2c02987bd1a2a 0xe342b786970c0a 0x1c1c2ac8a99051e)) (q (w 0x14bc01885db0d46 0xea47a886790662 0x5fa0ffc1110aa6 0x1c1c2fd8559071e) (w 0x2514480895b0d46 0xea47a881ff111a 0xcc42a9852f0166 0x6b4427417f8222)))))))) (q (q (q (q (q (q (q (w 0x6b472b41ff90e2 0xfc40ff82df01e2 0x1a3407487cd1456 0xd9c2ac857503ff) (w 0x80e059803506da 0xcbc0d680cb15a9 0xfc40748851117a 0x236434684e70da2)) (q (w 0x238446b8873105e 0x153c297820311c6 0x154c0bf86790a96 0x395a0bfc0b30222) (w 0x31041b683670336 0x5fc0c68f511ed6 0x13420bfc1110aa6 0x80e1e183c7191a))) (q (q (w 0x84645e82dd050d 0x3d4210acf371179 0x154c2a7818d0406 0x18342af85588407) (w 0x2332118c0310c9e 0x240441f895b0312 0x622125c88d128a 0x2124427885d10a6)) (q (w 0x6262ba89c7104a 0x1b0212dc0cb1b3d 0x99616e86490da2 0x1de4254861d1785) (w 0x2f8c46882310bfa 0x92c13288cf1192 0x156423485710422 0x14bc059864f0bf6)))) (q (q (q (w 0x44410185530a12 0x2a642cf8a7b0f4a 0xc40bf825b0bb6 0x239410a88e68423) (w 0x16f41c185be842b 0xc479b81f112c2 0x397a118c59f0f4a 0x1de414c83f302fa)) (q (w 0x233c46883731ba6 0x14c10a824b0462 0x84433f85cf0242 0x14bc059859f0f4a) (w 0x198c67d854b0aa6 0x5fc12d81110406 0x301c42741218062 0x156425685751012))) (q (q (w 0x5f605988d10bf6 0x84660386d10ffd 0x84458086d11085 0x2cc2ac857505be) (w 0x5f4108c5cb1406 0x80c12d81210a5e 0x486088855302fe 0x5f646887791185)) (q (w 0xe8c0d2417f8422 0x6341e1839d0742 0x1eac04f417f82fe 0x7fc35f823b051a) (w 0x15d40c4806f02b6 0x156424d8b451a9a 0x5f405980310bf6 0xfc4196817f1ea2))))) (q (q (q (q (w 0x35ec33a8b1f0372 0x173467885af0bd6 0x152c0908a510b8e 0x14bc088854f0aa6) (w 0x65443141118b42 0x5fe16e87128243 0x6261d187d31991 0x230a0d2c1950ab1)) (q (w 0x6e624d8779146e 0x7fe4278575118d 0x692101c3e71f15 0x6960ff884f0a5e) (w 0x21aa09dc0830275 0x13c6864107820e 0x9c4353815903ff 0x3fc38785590846))) (q (q (w 0x172c3c1810701f2 0x15440c1804882b3 0x66c4168c15118e 0x172c2ac87730f06) (w 0x14bc46088cb0ade 0x80c30b4183834a 0x7241e2826b1992 0x190432785cf0d2e)) (q (w 0xe8c1e183310b26 0x69445e82118a5e 0x1e9c01c423191aa 0x13a43068c750b2e) (w 0x1b8c35a874f0e96 0x233446183b50722 0x23444d687bf0c46 0x1cd445f886f1192)))) (q (q (q (w 0x172c3b985910f22 0x10ac297855908d2 0x23543338349068a 0x1d2c2c283b48497) (w 0x197a12dc4a902d6 0x99611f8391175e 0xe44da80bd131d 0x1a34461892d01d2)) (q (w 0x1d2c2bd849f0846 0x99437386b50f16 0x194412d88d1119e 0x123406983450692) (w 0x22fc43788c90902 0x6940b388c11196 0x1dcc3f2873511aa 0x11a424d83a90b96))) (q (q (w 0x1e4429789910ab2 0x1a8a05ec1a10b22 0x199c3a58391162e 0x38e328865301c6) (w 0x13a42da8be30c19 0x1ad43d7874b0b2a 0x22fc43788c90dc6 0x18642c887e50a5e)) (q (w 0xe4456483b484b7 0xd141a4824b04b6 0x173c21580e30b26 0x156424d8469017a) (w 0x1e4411881a11322 0x232446a85910e6a 0x60c29788bf10de 0x1de431d88d0817b)))))) (q (q (q (q (q (w 0x60e29785fb0936 0x320a118c19b1059 0xf0c1b28cc91b72 0x1040d088bd0746) (w 0x213c60a819f1012 0x23044658231032a 0x4d4641424b831a 0xd940c48cc91b72)) (q (w 0x68445e83a30786 0x213a09ac24b031a 0x4d61188135032a 0x4d609a819f1011) (w 0x3d120c4c2810761 0x12f43fd42318572 0x50407487b08497 0x76418981df06ea))) (q (q (w 0x1f94435808e84b7 0x395438a888b0ee6 0x63412d8d89046a 0x63452083130092) (w 0x8d615e8d2a811f 0x2904308825b967a 0xaf431d4265831a 0xfc45da86cb0976)) (q (w 0x18440f081df0cc2 0x1c02140c18d1482 0x1ec4286829785ba 0x14145da81930b26) (w 0x184404782650502 0x63452083130092 0x18445da8104811f 0x23c327818d1482)))) (q (q (q (w 0x634520861104b6 0x10e45b48696811f 0x18445da83a7087a 0xfc212dc1df155e) (w 0x25e427f8c9f05ce 0x173c320426583c2 0x99434b82670c6e 0x14bc557825b0326)) (q (w 0x290430881df011e 0x2acc029408f831a 0x241c1c686250327 0x12e40d7875884b7) (w 0x15bc2f088f107aa 0x133c16e825b0d2e 0x23e448388d90cc2 0x77c047800b07ca))) (q (q (w 0x63452083130092 0xe9c082408f8c22 0x23e047803084b7 0x16da12dc3a104b5) (w 0x1f4c082426590aa 0x2abc2828f9f165e 0xae60c681df0d2e 0xa0415c857d0209)) (q (w 0x8d45d68b3d12fa 0x5456542358c22 0x8d4140c00b0022 0x23c12d8a41046b) (w 0x16740a7408f831a 0x1b7437581070896 0x21cc35788e70476 0x14dc139853d11c2))))) (q (q (q (q (w 0x684080833f066a 0x24d403682bd0a32 0x9440828d2b14c6 0x23c11a80490c22) (w 0x96c189818d1482 0x19c431281a6811f 0x53435e803105ba 0x5cc3658c2300a6)) (q (w 0x23c13183a7071a 0x23c0b98104834f 0x23c45be8272846b 0x2a6415e851900da) (w 0x6bc2cc85db0eb2 0x242c48388d91206 0x5cc30c800b11f2 0x92a12dc6110062))) (q (q (w 0x34ac308815f0bda 0x69c0b9823504b6 0x126c2fd41a7811e 0x69c2978807046b) (w 0x31343f6424b8c22 0x12416e80b884b7 0x2e6242831304b6 0x7646b782ab1ccd)) (q (w 0x14c67c8c0484b7 0x1fb415585cf0092 0x18ec31a87a514f6 0x96c05c859f1a46) (w 0x16841258163090a 0xc4c34b864f0cb6 0x2e61d386110062 0x23f4483833d1205)))) (q (q (q (w 0x1a0460a82ab0662 0x18643458d230c76 0x34dc315866303c2 0x15bc0b186110062) (w 0x15bc30d424b8172 0x69c12582638936 0x14bc2ac424b8172 0x69c05c856f0496)) (q (w 0x1a5c2b785588173 0x18440ef852f155e 0x92e05c83a7034e 0x23e448986690c61) (w 0xae642a8b8c84e7 0x7842b782731829 0x2e42d082b90496 0x3a434642738c22))) (q (q (w 0xb9e24d80be85bf 0x237c16e833b0ac1 0xba629380e905be 0x1a5c32784cf052d) (w 0xa5e30883a704e6 0x1a7c24d85370fcd 0x69c14b88df0676 0x9cc34b864f08ee)) (q (w 0x12214bc611074e 0x69c189829705d2 0x198427d824b08ee 0x9cc34b80b903be) (w 0x149a14bc611074e 0x133c38042df85be 0x250c16e82df0092 0x193c33084fb052e))))))) (q (q (q (q (q (q (w 0x77c18982730d2e 0x2e41d38611034e 0x2fac4af424b8496 0x2c6c5f588e484e7) (w 0x1cf4381872704e6 0x25f4029828f029a 0xc4c23b824b19aa 0x2e601880b9034e)) (q (w 0x19841f8884b0d2d 0x184459e81e103be 0xb7460087f28497 0x92a139c3130092) (w 0x2a04293869709f2 0x4e4095827304da 0xc47a7833106ee 0x5cc1d082bb1482))) (q (q (w 0x18440ec81df0626 0x5fa095c0b9034e 0x1e1442b41399802 0xe4c76b41d991b6) (w 0x218c47381510daa 0x2ffc680424b927a 0x9b60a686a30e2e 0x9ce46f862710a1)) (q (w 0xcec45581a91285 0x69c189827304da 0x6a6018812b0172 0x4e6155813900a5) (w 0x4e431d849b0351 0x4e601880b90c22 0x69c09c8a910495 0x4e6018812b0172)))) (q (q (q (w 0x239c0a883930ce1 0x4ac05c893d10c6 0x389442d41a98062 0xe142fb85990726) (w 0x1afc35e8a9914ca 0xb74242814d0bb6 0x19d413186968497 0x35c411d824b02c6)) (q (w 0x4ac05c81a70512 0xc42d0813904b6 0x18dc31d81a90626 0x1e9479b412b8c22) (w 0x14c0bf859f14ca 0x2e431b85cf0256 0xc42d0813904b6 0x4ae0d483130c22))) (q (q (w 0x90c53281f10c51 0xa3c155805302fe 0x4e412d80b90256 0xc4c30880310b42) (w 0xc5476340b98352 0x1b9c35a87dd0f6a 0xc6a095c333066e 0x3d3209cc31d1d0a)) (q (w 0x2bf469541a78c1e 0x2c0088aca8353 0x190429b80388497 0x10f453183310a46) (w 0x18d46918dbf0b9e 0x30542ef82b910aa 0x78c0ed84e30496 0x36c2be85a10d1e))))) (q (q (q (q (w 0x1a4c60f81051ea2 0x8520edc1a9031a 0x14c3f287a51e2a 0xe461185910b3e) (w 0x173c21e8a630b6e 0xae442a86351a46 0x30542ef824d026a 0x76c00a800d09ea)) (q (w 0x307c0828f510afa 0x1a3c34981a90b42 0x78c0ef818d0062 0x77e00a8a9e83b7) (w 0x93615e806d0149 0x76c1268cef0025 0x3d4460a85df0082 0x540c68d2b0176))) (q (q (w 0xdac009425b8afa 0x98e00a843f06ca 0x35c0bb80c10892 0x23c6138f6b00e6) (w 0xd40b983a3026a 0x340c6857f04b6 0x9b60ca885e84b7 0x177c1f88041142d)) (q (w 0x19a40184273858a 0x5cc434810910b2 0xa5c06c8262852f 0x15bc03a827310b6) (w 0x212a03ac00d002a 0x65403a40d9858a 0x3d0406c826d1eba 0x4d40b9808f031a)))) (q (q (q (w 0x1d612d8105006a 0x36638f8037028d 0x96e1b2836b001d 0x6543ce4263878e) (w 0x9cc01b8d5c84e7 0x4d40478f5d04c6 0x9b401a8173058a 0x1d40c681051e82)) (q (w 0x5e0cf801684c7 0x1c7c00482c1077d 0x1cc0bb80db002e 0x1d40c68165183e) (w 0x23c13183a30afe 0x1ce01a813502e6 0x634039825b0785 0x5cc04782630746))) (q (q (w 0x2bea039c035026a 0x1cc0c682630746 0x1040c680a280e7 0x34fa047cd2b1ea2) (w 0x68404782c303b6 0x34ac7a88041049a 0x34ac2ef818d04c6 0x15fc03a824b07e2)) (q (w 0x1ce03982630afa 0x1cc2d781c90175 0x14c0bf894a80e7 0x24e4730815b0062) (w 0x9b40cf83a31032 0x1d601a8135031a 0x3964047c15b02fd 0x32f4047884082cb)))))) (q (q (q (q (q (w 0x8ac578416582ca 0x4d40b280531cc2 0xf141e1822d006a 0x5960cd818d0746) (w 0x286c40e808f00a5 0x6340cf81651f0e 0xc40598035026a 0x14dc2ae408f80e6)) (q (w 0x76e5e28d0082cb 0x9f2125c14902ed 0x176a126c187030a 0x4d411a42638eb6) (w 0x1a8c45e426d8a5e 0x316c264878884e7 0x22fc46488cd01ea 0x127c46885a107a6))) (q (q (w 0x59c29784850942 0x1246388469034a 0x3d646588c118d6 0xd6c43883311d95) (w 0x16841478381196a 0x2c8469b85e3117a 0x164439a826d02e6 0x4740594297826a)) (q (w 0x31ac024826d052e 0x3d446188c11196 0x15642fd859f0ede 0x12207ac1350a5e) (w 0x31c44168c6b0cde 0x183208ec8c11196 0x141a14bc4c909e6 0xa5c3c482b98856)))) (q (q (q (w 0x3d4466811d17c6 0x22fc4648c6b0092 0x6940b388cb1182 0x4d42fd855908d2) (w 0x3d62cf87a50a5e 0x12408ec4cf18e9 0xaf62da88c3146e 0x8841118bd704e5)) (q (w 0x128c46885dd1012 0x126c2da81350942 0x39402442238b9e 0x16d446088c3023a) (w 0x3a0a139c3ed07ce 0x22843208349049e 0xb1415b88d5117a 0x183c31d8ba9051e))) (q (q (w 0x128c11188d11012 0x1bbc3d982730942 0x15c413887490e16 0x1dbc2da88bf1192) (w 0x17ec234849b0b3e 0x1c0c09a852f0ab2 0x1eb42ca4223829a 0xaf2139c4f309d2)) (q (w 0x9cc3c48a270e16 0x1dbc2348a370092 0x167c2fd826d1316 0x23242da852f0ab2) (w 0x6940b38135117e 0x9ce46a86191186 0x231c138870b0239 0x156445f88c90092))))) (q (q (q (q (w 0x17ec254859f0ede 0x6e4468852f026a 0x4d42da852f0bf6 0x6ac46341b991a2) (w 0x9cc2118a370092 0x9b407a81b90ede 0x14bc461859f0bf6 0x7c0fb41b9826a)) (q (w 0xfcc2ec860300f6 0x2f8c46784971786 0x230c0dc86ef119a 0x19bc25184ab0152) (w 0x6cc0da882d1012 0x69445f88c90422 0x15c42b7826d0bf6 0x167c3d285590ae6))) (q (q (w 0x14bc46380f511aa 0x56449641b5826a 0x164c21580e28373 0x1244c780d30c82) (w 0x23540da88bd0372 0x17ec07a85730ede 0x14bc46385590b3e 0x4d445f886f1192)) (q (w 0x1962069c8cb1182 0x574325862105f6 0x289c3ef8a8505c2 0x15c401284230e92) (w 0x156408384cf0356 0x167c53d876f0bf6 0x12464f8663118e 0x22fc43788c90a5e)))) (q (q (q (w 0x34c4508461026a 0x6940d880bc81c7 0xf8a05ec0d30406 0x12ac46888c30446) (w 0x2f440484ad0946 0x232c09a852f0bf6 0x172207ac0d307ce 0x12ac2b88a7b0abe)) (q (w 0x17ec2ac859f029e 0x4d445f88c917c6 0x10ec03f415d919e 0x1684127815d0b6a) (w 0x198c23083ed1142 0x21c4161818280ff 0x57c3078807074a 0x230409a84a111a2))) (q (q (w 0x34c0d2857f07ce 0xe94438415d8936 0x57c30788071cfa 0x57e2bf83e71182) (w 0x93c1118be3029d 0x22840698445119e 0x233c12787d08307 0x1b2424188cd0c0a)) (q (w 0x57c46884a90306 0x1bc24d815d1186 0x3d4297807f1012 0x6942bf80e3118e) (w 0x14bc2fd80d31142 0x25dc686407f826a 0x108c01280f9144e 0x24b4083857102b6))))))))) (q (q (q (q (q (q (q (q (w 0x17ec3b78a33118e 0x1242ac859f0b86 0x22fc43788c90a5e 0x960698461026a) (w 0x15b4322814f119d 0x56c026804f0716 0x34e2e18a330e46 0x1a9c1a880a91b91)) (q (w 0x3bc07580d30d66 0x15642fd868d0ae2 0x4d445f886f1192 0x9d40128553105a) (w 0x96463807f0a5e 0x126c05e84951839 0x4d429780250bf6 0x2a414986a680ff))) (q (q (w 0x2f403f8809088a 0x1a340698571003a 0x942ac85fb118e 0x22fc43788c90a5e) (w 0x4d40be4025826a 0x2a653d859e80ff 0x5da01dc03b0279 0x92400780db074a)) (q (w 0xc2c0e6405980b2 0xac41558ee71712 0x34e24585fa817b 0x172a071c33b0765) (w 0xcc40fe40f58d2a 0x57e502835a82bb 0x77469f80bb1d85 0xa3c0bec1e103c6)))) (q (q (q (w 0x2ec30d41839bf6 0x1a5c2b78b690936 0x16bc2d98183071a 0x14dc35241838b62) (w 0x44c10541a58676 0x16b44fc80010227 0x186a0dac1830b5e 0xfcc5b9416b82d6)) (q (w 0x379c2db8d0312ae 0x15646b3852f1236 0x167c3d283ef0176 0x1a820dcc183129e) (w 0x15bc0dc888102b6 0x78c0ee85910f22 0x315c00041b983c2 0x16bc2d689f91486))) (q (q (w 0x273c46541fd8306 0x34fc0a689bf03fa 0x14240f081e303ba 0x3c6a0fec1830166) (w 0xecc1988a69036a 0xe340fe892b0176 0x164439a81b90d2e 0x77469f85b10b66)) (q (w 0x2cc01881e103c6 0x1a6205dc1831296 0x11443538aa509aa 0x7ac0a786af03a2) (w 0x15bc00f8ab10b32 0xe440f386970b8e 0x5f4314838d071e 0x2ec02982990486))))) (q (q (q (q (w 0x16b401880b31296 0x16c42d785a30b66 0x77469f88fb110e 0x60c4a781e103c6) (w 0x6cc0f381da8177 0x20f442f85c70746 0x25cc10d8ec1128e 0x1c5c3b78a7b1466)) (q (w 0x170c4a584cf05ba 0x2cc018814d0b3e 0x16bc2d688810392 0x2ec01a81e11196) (w 0x37620bec1dd03c6 0x340c2e2891b07e6 0x60e2d785ad128e 0x379c1f98b7b12ad))) (q (q (w 0x15620dac3ef0b6e 0x16cc34b856f00ea 0x16640da852f0b62 0x252c2ed875b0306) (w 0x253c2cf87a50166 0x5f401885af0392 0x54442f40758176 0x1d41c683a30ce2)) (q (w 0x16bc0e480b30062 0x1d605d80351196 0x2ee5118a151515 0x3e240a8c15b0ef9) (w 0x1ec222817d902a 0x1ec0be4183898a 0xd4695818282fb 0x26120c1c0e90932)))) (q (q (q (w 0x6d640a815182a2 0xd320dcc0351469 0x13142b68c01037a 0x1d9a0dcc0350372) (w 0xd6c0c5834700f2 0xe440a6873d137e 0x220c49b883911be 0x34ac1c681b911ee)) (q (w 0x34ac38e4079806a 0x6d402d8079006a 0x338c0308289051e 0x31428e88b507ae) (w 0x43c695818300a6 0x131424c8445006a 0x288c06a407981d2 0x12e425b8a8b09f6))) (q (q (w 0x22d41eb8497137a 0x1d403c83230a3a 0x2a2c38280008307 0x3520dac51d116a) (w 0x7265c781b98d06 0x6d40e480bb0f4d 0x168427d851d116a 0x125c4de84b9096e)) (q (w 0x1d403c818307ae 0x2ee60085ee80f3 0x167c3b78d890a29 0x3a408b80290072) (w 0x45e03c80c5098a 0x45c085868d1109 0x21d40d080c501d2 0x2c0c0bc4117818a)))))) (q (q (q (q (q (w 0x4140c68d2b00ca 0x17c0bc4183806a 0x13f40c1405b80b6 0x6e20c1cd4909c2) (w 0xa3455a8cd70646 0x30ac002841f148a 0x1e427084fb07d2 0x6d608b8061018a)) (q (w 0x24f442d82431111 0x1c8c519856d11be 0x6e63e78c010db6 0x6e402d81b102f9) (w 0x3a422281b500a6 0x33d40c18035098a 0x45c27084fd1a92 0x1e624c80c500f2))) (q (q (w 0xe41f984c501e9 0x1e603c852101d2 0x2fea08bc1b11861 0x1e408c802f000a) (w 0xbe06284e107da 0x2cca0bec98711d9 0xa320c1c02f0a42 0x102414441b58812)) (q (w 0x6e62d0820d081a 0x6e4109840918d9 0x72610682128373 0x72405d8b090209) (w 0x1264030805f022e 0x45424b81b914ea 0x1e40748823005a 0x13e427e85a1018a)))) (q (q (q (w 0xbc28e85210b6e 0x3e2408b87ce805b 0x16e02d849880bf 0x4d402d8c0104f9) (w 0x1aec581805f031a 0x4540da80530b96 0x13f406280e9000a 0x147429085b709f2)) (q (w 0x60c03c802f005a 0x32f4007402d8062 0x162017c0751f0e 0x2e9c636805d149e) (w 0xb40d98005006a 0x1534216405980ea 0x16402dc0750a3e 0x24ec0ad827c80b3))) (q (q (w 0xb74190405f919a 0x1a34463407983e2 0x1adc02f8079026a 0x2e9c01880350b3e) (w 0x45402c805301d2 0xd40028119005a 0x1408a811900b6 0xe8c0b04059806a)) (q (w 0x17e0d98b2502e2 0x3c03cca4f1a5d 0x6cc0bb839b073e 0x1d4008898f00d6) (w 0x2ec15f8a168177 0x146c1cd839f001e 0x263c035805f02ee 0x4409481330262))))) (q (q (q (q (w 0x1408a81b30232 0x17e03a8059006a 0x6cc035c22f078d 0xd40028115025e) (w 0x31603a8c368177 0x45409780bb164a 0x96a05dc035000a 0x6cc05d814700d2)) (q (w 0x17c01a8005022a 0x3ddc697406980ea 0x2ee0d983bf054e 0x2ec007857714ed) (w 0x49c02c81b3077e 0x1408a806901b6 0x1e205dc075006a 0x1408a80590366))) (q (q (w 0x2af405d80c5006a 0x49405d80c502ea 0x1408a81b300d2 0xa0c6974069806a) (w 0x51c01f8229045e 0xe7c062816f04b6 0x1e603a805d0366 0xdac2bb8a77077d)) (q (w 0x96c59240bb8366 0x34bc03a8289054e 0x1a402e805900f2 0xd4002811500be) (w 0x1a403c80bb005e 0x1408a805900be 0xdac503402f806a 0x1d42b38d3a80b3)))) (q (q (q (w 0x43424881d480bf 0x1e61f684e280d3 0xfc205dc2bb1c95 0x1d44c7411580ea) (w 0x46603a8524822f 0x3a009c0750025 0x1d4004400f80ea 0x49e03a8c6a8013)) (q (w 0x31c2097c07512f1 0x1d460a413380ea 0x5c603a89b482df 0x2a8a0bac07519a5) (w 0x1d469d418380ea 0x72603a8e1c8373 0xf8a0eac0751001 0x1d42ef41db80ea))) (q (q (w 0x78603a81e483bb 0x48a0f1c0750d85 0x1d479a412380ea 0x7ae03a89bc83cb) (w 0x22ca0fec0751c71 0x1d41a9420380ea 0x84603a871e841b 0x732109c07508fd)) (q (w 0x1d426c41cd80ea 0x88e03a8dfe8437 0x77a114c0750f3d 0x1d406c41df80ea) (w 0x96e03a825a81b3 0x5da03ac0750179 0x352c0dc40bd81b6 0x5de50c8833078e))))))) (q (q (q (q (q (q (w 0xb65d3802d1f41 0xad41fb8cbd00bd 0xf3c1e88aaa80bf 0x9ce04488ee84db) (w 0x3d2136c0a904d9 0x30f213ec3cf0796 0x1932141c3cf0796 0x9b401840a98152)) (q (w 0xf3c1e880a884db 0xac616780a98062 0x276a15dc3931b19 0x2a42cf82cf0f4a) (w 0x6841be8ec2857b 0x22fc01a80a911ae 0xa2c45242bf84da 0x79c15f828f04f6))) (q (q (w 0x167c2f787a50b82 0x235c0d083d10796 0x240413688bf006a 0xf2c48082bd01d2) (w 0xaf613688bf07a2 0xf34074815111ed 0xd446b81a1079e 0xaf20a8c26d117e)) (q (w 0x289448842bf82e2 0x1dcc16788310506 0x9f42e580a901e6 0x22fc0a882bf11e6) (w 0x2032054c27304da 0x25c425189091966 0x98c1e683cb091e 0x2a445282bd040e)))) (q (q (q (w 0x287a079c26d117e 0xaf405488a50562 0x23ca0a8c26d117e 0x544074827d1516) (w 0x229410380f311de 0xaf413688bf0152 0x2a40758e428153 0x62c0aa8c0281e7)) (q (w 0x3d441a8808301e6 0x26fc43988e1105e 0x318a0a8c0a9029a 0x1c042b081070c9e) (w 0x98e574814e8317 0x676151819d0d45 0x16ec32683f30a51 0xf7432987e284db))) (q (q (w 0x2d428a42738902 0x6bc0af87ba84fb 0x2a41d7816a82bf 0x104c2c4804882d7) (w 0x14f43de41af87e6 0xa0e1d480891242 0x2fba158c78d0ad5 0x14d402581550042)) (q (w 0x133c08385ef01ea 0x3c5c44641558152 0xb620e2c1bf038a 0x57438342bd8a6e) (w 0x20c74f827082bb 0x2a42fd8559093e 0x9c421280be857f 0x367a160c0a90b06))))) (q (q (q (q (w 0xd8c63b42d99cc6 0xb42a987a685bf 0xc0615988e885d3 0x1ac2069c0d30df9) (w 0x2e6419089e903ea 0x18a20fac0a90202 0x2582184c0a908ea 0x372c1df430b8b32)) (q (w 0x28940004315850a 0x24545e94319943e 0x112c5fe8e248647 0x20c03b84ae864b) (w 0x9c43a28e9f0ec2 0xa194c0a90ae2 0x2a435840038152 0xcf605486b2865f))) (q (q (w 0x1e221a6c0a91729 0x2a43a4434f8152 0xd560548a2686a7 0x1ba21acc0a90e95) (w 0x2a435343678152 0xdc605486aa86db 0x115a1b9c0a9185d 0x2a445b43758152)) (q (w 0xe0e054860086ef 0x2f221d0c0a919ed 0x2a467543af8152 0xece0548e9e8763) (w 0x182a1dac0a91a81 0x2a455243cb8152 0xf3e05486c4879b 0x27621e8c0a90d9d)))) (q (q (q (w 0x2a400d43d58152 0xf5e05489e08037 0x229a0b6c0a902d9 0x2a427343db8152) (w 0xf8e0548dc887bf 0x1e021a8c0a906a1 0x2a408d43e58152 0x72e05481ca8237)) (q (w 0x50a138c0a904e1 0x2a40ac41438152 0x5660d088e88153 0xba1f7c0351981) (w 0x5cc106402f801a 0xfc601a8e2e841b 0xcf21efc19507bd 0xb321fac01d01f2))) (q (q (w 0x22f2166c03519e6 0x4bc24943f78ce2 0x5fc40e43fd9a3e 0x1026029807b160e) (w 0x1a1416c85cf0bad 0x10b61b68354881b 0x10e62ae8c3f14a5 0x176a21dccad00a5)) (q (w 0x2d221ecdd3134e 0xc7205ac42308d2 0xf7619d83dd0c86 0xbf221fc44f1945) (w 0xd1432a80d105aa 0xdc41b386e3071e 0xe1a068c1f70de2 0x17ba028c38500a2)))))) (q (q (q (q (q (w 0x4aa0fbc621062e 0x16641c889a714f6 0x3b0c2ed859f0d46 0x22544a689611636) (w 0xce4078832285ab 0xc5e0b8803885fb 0x1afc1c8804d0de9 0xccc19b82dd0c42)) (q (w 0x9144f583d486cf 0x53435f87350e2e 0x256c16a83878b22 0x11264b08895129a) (w 0xba4490838707ad 0x258444a894d0892 0xe4438343878b42 0x3f417e8843070e))) (q (q (w 0x24543f980390646 0x90c47342fd85ba 0xc0615b8300870f 0x63444b80590455) (w 0xe9404a44579ed6 0xe1204ac105046e 0x1adc35e8e55075a 0x8de16e859f029a)) (q (w 0x2cea22dc1e70c05 0x33821a0c34101e2 0x1341f142ff85fe 0xd0616e834088eb) (w 0x11de55b89f701c5 0x10b223dc3b304e1 0x118c02784cb0a86 0x2e4476083b709de)))) (q (q (q (w 0x10b62ba87831406 0xa1419881e70635 0xe2c1c6823b0782 0xb7438a8729156e) (w 0xa645908920850b 0xb0c2f3431b851e 0x118e075832e8783 0x163a23fc15b11bd)) (q (w 0x9c2194c5ef0652 0xdc4366448b86da 0x20c4c28087091b 0xafc29f8354891f) (w 0xca2249c0830766 0x1e0c24e849f0942 0x85c15243298b96 0x2c6c4f3838f0722))) (q (q (w 0xa9c69544ab81c6 0xacc11584af8552 0x12ee0c68a4f078a 0x12f6086803716f1) (w 0x1582260cab30371 0x134616e86711136 0x93601a824d0269 0x9060cd82411ed5)) (q (w 0x74e086802f03a5 0x13561d18f450481 0xc226cc55102dd 0x13541598053049a) (w 0x6560ca86e089ab 0x7c421c80e9063d 0xdac62081948873 0x138626a8241031a))))) (q (q (q (q (w 0x1386270818d1551 0x9042708dc10329 0xf0c1ce819589aa 0x634120819506ca) (w 0x5c402d802c832b 0x9040ca8af280b7 0x4400a8016873b 0xec00440118016)) (q (w 0x5a01dc10d0422 0x3d041208109005e 0xdac1154211832a 0xefa115cf41073e) (w 0x8be1b5813d045e 0x1c40ef8db10231 0x5c064822f0026 0x60402b8ef90422))) (q (q (w 0x3d04120818d02f6 0x1aa02bc39d032a 0x15c10d811986d6 0x63412081951e82) (w 0x31412d806a82f7 0xe7c01d817b002e 0xe740ca8f4100ae 0x4f2035c18d0482)) (q (w 0xec108806b0456 0x9040c68057073e 0xee1ce81951e82 0xf62a8810d0079) (w 0x15e2a884370a55 0x63402b81190085 0x10e10881950482 0x4fa02bc4571e81)))) (q (q (q (w 0x634108804309b2 0x6540088f410482 0xf40b740438076 0x3d04008803b031a) (w 0xee1208043032a 0x5e004800f002d 0x306201ec19500ad 0x154c639836f03a6)) (q (w 0x14ac01584408087 0xbc034402b828a 0x31cc02180170056 0x440c6855306de) (w 0x90401d80d7073a 0x25ba008c1951e82 0xf141b582cb011e 0x3741ce818d0786))) (q (q (w 0x12ec008803d0076 0x9040ca8f410746 0x28c23e809a8023 0x2420884428077) (w 0x2c037806d022a 0x443d18d2a807b 0xf2021c0111ea2 0x12f40a2813f01ba)) (q (w 0x9040868d2b006e 0x414008818d0086 0xdc777403d8022 0x63408b81051a56) (w 0x3d4401e800b0022 0x44695403d8022 0x10c01b8f508087 0x8b40f240578022)))))))) (q (q (q (q (q (q (w 0x452034c28b051a 0x1c1f58b5d00f2 0x634086813f01ba 0x440828f5100ae) (w 0x684698406b8016 0x36c00482af00a6 0x4147a8818d027a 0x8b400440799a56)) (q (w 0xec1338079060e 0x45c0868057031a 0x3d44035854d03d6 0x4401e800b1a56) (w 0x4bc08b847d01c2 0xf47a8810500d6 0x440c680050016 0xee297802c8013))) (q (q (w 0xf633883ad0f61 0x11e423e87a909c5 0xe94007405787da 0xb9c49a406b874e) (w 0x22ec00883f30e6e 0x32427140798022 0x2fc45d405780ae 0x63402b852c811f)) (q (w 0x3d4408b854d020a 0xa3c54440578022 0x58419d838d0312 0x43c0848129026a) (w 0x4140c680570262 0x4bc2a98a6300f2 0x447a8811708fa 0x13e456c803c80af)))) (q (q (q (w 0x634295852301d2 0x16da01ec0dd0062 0x1e4008828100ae 0x245658065007a) (w 0x30a409a8d2b020a 0x3d4403c828100ae 0x424295403d8022 0x3d4403c8057007a)) (q (w 0x5e201ec0110502 0x24c08a84791b2e 0x4240c68a8d1416 0xfcc047405781ae) (w 0x32403c852c811f 0x45c097847d02f2 0x63408480d700ae 0xa0469581051ea2))) (q (q (w 0x8a479540578022 0x58406d81371512 0x4140328f51031a 0x28d4535409b9a56) (w 0x14c04a8a888147 0x14b409881290e86 0xe3405188bb098a 0x19401e847f0136)) (q (w 0x41400480571596 0xa047a8812f1a56 0x24d424d808f0022 0x28a02bc0110e6e) (w 0x1314008803d08fe 0xf603c80570a46 0x1ac01f82c31511 0x1947a8818d02c2))))) (q (q (q (q (w 0x34ac08280091596 0x37452e80730022 0x12fc00881051ea2 0xf601e83e907da) (w 0x5840c0809303bd 0x41fb838d02de 0x63423f80310e0a 0x37425b84b90012)) (q (w 0x45c016810503d6 0xa047a88d2b0966 0xf60d08011007a 0x15e2b18de31845) (w 0x294c0f3803d152d 0x125c1f9805702b2 0x10c2cf87a5092a 0x444148a63007a))) (q (q (w 0x1e60618af680af 0xcc40f88d010061 0x35c03c8141026a 0x14c004818d0212) (w 0x43c5de8af680f3 0x22ec1478beb026a 0x1e456580650142 0x1c0c38b805700a6)) (q (w 0x63447a814d0e46 0x41401e80430012 0x15e0088829126a 0x10478781df1595) (w 0x634082805707ce 0xf402180090022 0x298c004808a80af 0x2edc5f540798022)))) (q (q (q (w 0x1c0c03c81351176 0x20a40c68053029a 0x15442a6811500de 0x41401e80430502) (w 0x4a03cc0570022 0xfc25780e1074a 0x1e404e80a10246 0x240c680671596)) (q (w 0x15442a6811500de 0x41401e80430502 0x447a8801100ae 0x158c1f482648087) (w 0x564666820880af 0x15342a881d500f3 0x15c03c408f8022 0x90c3028053011e))) (q (q (w 0x112c1f085fd0476 0xa0449a88bb0b32 0x1e9447a87b714c6 0x4439b88290b3e) (w 0xc41208043007a 0x15e092809c8087 0x1e604e803f00d5 0xa040828dc502dd)) (q (w 0x1ec409a408f8022 0x1a14074810f0662 0x16dc0ef863905da 0x2b8441b83e70082) (w 0x4140048031011e 0x6347a885531a56 0x29bc4fe408f8022 0x4d43d88331150e)))))) (w 0x2417680e9021e 0x938aa6 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1117024664419754118),(1,1805962143481282566),(4,14429511713),(7,98967590600843),(8,14429986849),(9,98967590600851),(11,6641602578040122114081),(13,3568508561317665567577431767834423961730596874),(18,119309226369078),(20,136903090692231),(21,576945348234175100076168495248),(22,127008090284239),(23,106113409409163),(24,114),(25,113811735502881),(26,1581239),(28,1753174),(29,127008023109721),(30,14430117921),(33,136354878644257),(36,14362787926),(40,172627352502283),(41,1425454),(43,62870046267198070257229964),(44,1085473624411078809),(45,127008023109785),(47,1085473624813707417),(49,8892267506062165672111),(51,936862535705043083),(52,101716906598566),(53,103915124400267),(57,16175046689),(58,9187564043225642967215),(60,515040183991360238437465686155),(63,1080977172481114166),(69,126456119214201),(71,1121522765885268001),(72,292764765795909654),(73,616563660731774995418093346849),(84,2454456318477390952912589439647776),(85,1941675),(86,16644964442),(89,1966170),(90,2028471242300673572443619741220870),(91,916177787583101432530488442964),(92,16174653495),(93,1085481873164476589),(94,56826191963904516446953612),(95,481935193277063238),(101,1121528264047124661),(102,56825306493165181198278796),(103,517972786523054127),(104,312047499297970129331924016660392214184135655245824006),(105,396364601266274326),(106,136354878382214),(108,534848433988481306033139097735),(112,8117414157133615825034),(113,11806461178467179749408),(114,69823399137573463825858662),(115,544757697290793403921059741836),(118,1121523314298642585),(121,1841990940970115082),(122,47834259308566),(125,1396163716931960851),(130,12886179873),(131,517963990832963606),(136,136905305563302),(137,118209782341767),(138,116561924391106),(139,977399330331181209),(141,164713947582120949846141235124074658938912),(142,6937391256114866212516770131591240),(143,136904701575337),(144,10469851169),(147,1121515618656944322),(149,33801217360022313011377338762068873468206637219874),(150,34155991723241357808361504),(151,121510599205058),(153,1121515617918664857),(154,12214255649),(156,767611684168065468537604784168),(157,2332724718724998266769490894405638),(161,247614909260620715815583432710),(166,432),(167,58830449360938),(168,864774697446400064),(170,284757040001736913736708653078),(172,131954281152545),(174,824194469963497498),(175,4169378527561963143185),(176,8117414157133615890578),(177,136905372663886),(178,544997684231725112),(180,576949881743031783260824199348),(181,2292159901028889030869387816869922),(182,297135835857889432578000748568),(183,121509458231453),(184,127008023109782),(185,16712081601),(186,119311441748175),(187,869291496851112093),(190,1288165845755691030),(191,517972784711065626),(193,1085484072456282306),(197,616528899539132577154924429334),(199,1414193508469940250),(200,14362001441),(201,12684992558),(203,63225677144102),(204,118211393020039),(206,62126769504273),(209,127005874454574),(210,4464621020428722692128),(211,132505044361392),(212,12147884065),(213,12618090910408166268998),(214,9002934455858055454877),(215,8523328116590300037175),(218,113812742463654),(220,810744701695393960),(221,62871226962413673927286920),(226,1612415116274950179),(227,9187564034978701901902),(228,106114953126063),(229,19109863487005265641663488428377161762),(230,9187564043223227007144),(232,14905419600110310195234),(235,873797843311214726),(236,7600923335263932317728),(237,9150670554527864299720),(238,1085484072456175761),(240,98967791960232),(241,9187514495932623872204),(242,98967926169768),(245,954878033860771985),(250,51509958133631061579194132508990128138),(251,270247317414871066),(252,10847144907794660253702),(253,10847144912192706764806),(254,98967590600871),(255,12765664862997775073291),(256,12282200097),(257,69823804979456633566838958),(260,108203325485551235583762470),(261,100617059221639),(262,9187564034428946186434),(263,12766687180113188610067),(265,8892375600152152965314),(266,886434588447329560670866243631),(271,175926222979101),(273,9150670557824788332719),(276,810745251450986635),(280,869298093786603665),(281,927825093705998360),(282,14026473504),(283,4243043901168364560406),(284,517972787932512298),(291,10994736874783114616842),(293,6936696433976766726171),(294,106110589984801),(295,100059182391339),(297,71952335094392443473864382451326074903),(299,1639370192847233067),(304,1558361476728315983),(305,69520318695538267999698986),(308,856755455849084218238610710554),(310,61484056442545548688442607980019204146),(312,1747451637243011144),(313,511804786755282129721090455014657052999714),(315,11806425149670160793647),(316,62129386946608),(318,3813563557349565451057300626683036591835922438),(320,13087801377),(321,74962256181103972575469600),(322,129362183934707522983092250),(323,1035933475196633138),(328,292759817054060569),(329,50032745381907),(331,517967839459205205),(333,4464621016580431929376),(335,886437612163876186140134916160),(338,2271877479334687806636249575604240),(344,104579721240475249228259354),(348,13208332681419567013961),(349,172627688046621),(350,1585333595127021600),(351,247615514166455059375844491287),(352,117269752556261899925921871),(355,7084382987553988771984),(358,8855261411430918094992),(360,4462667441651496664702395689869452),(362,594245979606831031550730436640),(364,101167352037523),(367,9187518998982964994201),(369,11289920813158069854226),(370,52174531574135881825911141957540126766),(372,8855477611153751400601),(374,8486470661086043586694),(376,112443752355270242096283730),(378,113261911916591),(380,108208048162776981355307078),(382,72539792432453599831187488),(383,1040432131384664214),(384,797233351043711040),(386,13893214406),(388,247607654820317868644488200210),(389,1080927140004552803),(390,136904768463029),(392,75264524642109967228846253),(394,777484682131209767372270600242),(395,127007485771862),(396,72542301486945679386525830),(397,616563962704975440806330900527),(401,72539792432448651961565206),(402,901329760518984575620118863948),(404,2332724719933850299396277808660506),(407,1823976541990764550),(414,1841990940500246534),(416,4464630010033576558617),(422,61146942257474661218891842470466420808),(423,30226576990133590396829724),(424,15052993574142812094489),(425,1824012830304206920),(426,1747451636638908488),(428,1837523629186318408),(429,1441187618644951072),(430,100065759412247),(431,864770300876505137),(435,284758249259498830957390446618),(438,1751918947952836614),(440,1769933346462318598),(441,1012735900393213761052850970642),(442,465561775549407417097021457150760446427170),(443,224852409802758),(444,105563586011200),(448,8560329705972183736494),(449,930967483754975380807849967688),(451,105557411618859),(458,1085497266461483153),(464,255045873156951779398740230154),(471,411077715827796721407849408258558233034758),(472,222654259019794),(473,1751930493898776586),(474,213857293524998),(475,193520221224992),(476,13825064987),(477,136905372786883),(478,9187582063121241071810),(480,1085494517749325969),(484,66526628151328),(485,4021867640762111950892),(486,1824007879146037254),(487,33853944821344630030352390),(488,2170465433734391747183118066597906),(489,75264524642109967430238414),(490,2028401909194627655172778547560454),(491,30226060368693591047159840),(492,8560329705974331482318),(493,1837523629521952844),(494,7626953570371634206016490975977494),(495,54981688573981),(497,23575750736072334194589702),(498,14352854937533304455185),(503,869298643206905910),(504,945856537129066585),(506,1842020078632230922),(507,7084369442662863306778),(510,569519219229659446838713401478),(513,12027664488512367419398),(514,12027736546106405347334),(515,1121523315976626377),(516,819750799357665306),(517,1121523315976560841),(518,7261719197535645616398669905223783),(519,1121523315238314134),(523,136903627563161),(524,1040450275608289415),(525,103916131229862),(526,1035941177416278150),(527,64685206127272410331078795),(534,71282305730284591075176341577706651654),(536,9150620994039631102016),(538,9187559539076192723097),(540,7261870225915882372859095769604143),(541,11141201966),(542,517972787999858726),(543,1630361895557521419),(547,2028466290842674116885172300431366),(548,39881505112516377428222844273047060486),(550,508942496047685664),(553,12175256455500821782538),(554,12175328513094859710474),(557,752164366870962246),(558,13691871370),(559,13826089098),(561,14942015835837506338822),(565,1630361895557537869),(566,891425031574052344718489354278),(568,1558331240091443282),(569,14832722075),(570,23575750776613527068213254),(571,36574249087246450550898714),(573,247616118740013805935297486858),(575,12885426203),(576,1693419987324829752),(579,58337164568263999306809366),(581,247616118740013794389351546886),(582,212942008510136900825406062598),(583,5800994477726347630950192597106706),(584,14497276099),(585,20106601902536183983818464085584117783),(597,3568541202006726980070526003906363196805742608),(602,1693419988130267192),(608,851279297432117416),(609,75264524556531677361733805),(614,1657386792527921232),(616,7121163851617876000790),(619,12470404365078758055954),(620,8154438279909281603737),(621,1657386792527921200),(622,34155991687204313848209440),(623,8486475167988299972808),(625,14228807826),(632,1085481322602963049),(635,203417369329699),(640,75264524642103368145567896),(668,199017712181283),(670,9150512907648506642489),(676,1657386792259289136),(684,6174736416),(686,544997684231733304),(688,30790016974870),(699,869298093518168209),(704,3394610785512663023642),(706,123616354697178089397747746),(707,172630640795674),(708,48384350666807),(712,413),(717,194620672491619),(719,420),(720,227),(731,118761685942470),(737,416),(741,428),(749,424),(754,3355787290),(759,2147696662),(765,5906235424),(769,517972787932479526),(774,63779392733266),(777,36574175408367542557081632),(781,6174670880),(784,4026941466),(786,58827899027503),(788,26391433527334),(792,14497112150),(799,50583642497056),(800,66527433523256),(803,50032946708506),(811,33853944681719847509622818),(815,4026875930),(822,11806208971389213605905),(824,63225945579546),(838,6107168790),(844,50583642456090),(845,113259361599510),(846,1585317101915709472),(848,517964540790104090),(849,35737886392352),(850,4464621020978478514208),(852,1035945575932575878),(854,75263639126312641648279686),(855,14315123789751604543522),(858,15089887040847405711394),(859,3449143),(860,34155991687204313848217632),(861,3514655),(862,3547451),(863,63225609928730),(867,4169432585602509176864),(872,50031470313497),(873,3514649),(875,132505044336785),(876,3383583),(878,463919145969901590),(879,1121530462063755417),(882,616567892931419408538531381442),(883,14794739135668052885538),(886,3394597262067920928800),(894,48384350666774),(895,101167352111273),(896,63779392602162),(897,3547439),(898,1121528264047395029),(899,35738154893344),(901,3187015),(902,11437526291494759424041),(903,66526359715872),(904,1396146124410372123),(905,58827227914266),(907,3547447),(908,2028399433919380983149711151349784),(912,65591900280288359054712972),(913,3416379),(915,96723216019022085041291296),(917,13208332681418425950255),(921,126458401448087),(923,113262583201825),(924,97311141593120),(926,3547457),(927,3219805),(929,58827899002906),(931,3285353),(934,3318099),(937,3187019),(939,199018785882147),(941,3481935),(942,3514703),(943,13577312604387119996975),(949,1121523315305160857),(951,3449175),(953,3514711),(955,2398346971950981840922),(956,62128313196576),(957,66526292607008),(959,1441257444344545336),(961,3514715),(967,1396179112242372646),(971,1121530463204606041),(972,247615514018881117783834509330),(978,3449191),(987,3416427),(990,508942495779250208),(991,1585329197147611168),(996,80273610948714),(999,157240632016918),(1000,517973337956999210),(1002,14563278880),(1003,8892398123648451731622),(1013,136345482371159),(1016,66526628208720),(1039,11806425149670160719904),(1044,126456722931745),(1049,106115020226720),(1077,12618090910408166268950),(1078,1121523865061097589),(1086,116010826260627),(1087,104579684274942151886290970),(1093,3383607),(1097,8486466157489234174016),(1117,12885770273),(1146,3408064),(1157,136904701403248),(1162,16107044891),(1172,24832032869),(1178,12885639201),(1206,1558304301049856079),(1208,1504264403250921542),(1218,157236269940758),(1219,1288165840923402262),(1221,3449209),(1222,11142342363015744405542),(1224,193519952724033),(1225,1855545174051389472),(1226,15435874331),(1228,3088695),(1235,3481959),(1237,34759864332729215900639257),(1238,544999334170386520),(1241,128103306305670),(1247,3547423),(1248,11142297321521979711530),(1250,11806425149669892284448),(1254,1288079527045947424),(1256,1080969474155085885),(1258,247614002861602096447494873094),(1265,124523824041323385426673696),(1267,11437526296992653131814),(1268,1819518574713471015),(1272,8486371567602402451558),(1273,1085494516071653521),(1274,132502896615594),(1276,1044962122311065775),(1278,1121523864993988761),(1279,1121528812863414441),(1281,3514721),(1285,65289410557456870878118033),(1286,3481903),(1288,4243161012903637942294),(1289,103371053648268698405306390),(1293,106114617548960),(1295,1040432131183337622),(1297,9187577558973267247304),(1300,7932924192900087103622),(1301,14430003350),(1302,1085473625686343855),(1304,193521630511121),(1305,3416411),(1307,127008023118031),(1308,131955220496465),(1312,132504104575136),(1314,127005875364010),(1315,1035891143059628115),(1317,1035913683047817277),(1319,869290946692645017),(1320,15503745190),(1326,118211795427475),(1327,9150670557827942449320),(1328,16443138194),(1330,126454307012635),(1334,9150666030035837517881),(1336,3481969),(1337,13651113095330674720818),(1341,3449203),(1342,3506368),(1343,16443400338),(1345,1035927975893524519),(1351,3416435),(1366,111830102944390724457275474),(1371,1414193508939915290),(1372,11812519982),(1375,132505044328583),(1376,1121523313090437255),(1381,864771402066083873),(1384,1080959577744744497),(1385,101167351906355),(1387,118211594215559),(1389,1639371844329545772),(1391,118761685573767),(1396,1035933475129811008),(1402,14564319433),(1411,100067236249654),(1414,1035927976699158551),(1415,1585333594590093344),(1416,11437499296285676986415),(1420,916185041101089603360561643547),(1421,544971292731113504),(1423,109412682498185),(1424,1121528813870252208),(1428,132502963167313),(1430,157232310493206),(1432,13960339531),(1433,13893157002),(1437,2066283061724913549334),(1439,1657386792527921231),(1442,1080977173152145472),(1444,1035925232752582790),(1445,106115221422237),(1446,1040449725516931207),(1449,106115221397657),(1453,34458149440711615975153682),(1454,118761685926023),(1457,1121530462130856089),(1467,1288077325875019802),(1469,13208413754460270772294),(1471,927847086824210493),(1472,1639371844329496620),(1473,1121523315976364201),(1476,1121530463808970968),(1477,1414189112973738031),(1480,190221686366282),(1484,1396163716999209010),(1485,13208413748962376736809),(1486,1117024664486863023),(1487,864774697379110967),(1490,12322934004626561294410),(1493,96718234826095207838384153),(1495,12214255643),(1498,9003074067446503940253),(1503,409875948964806685),(1507,702645112874147868),(1510,1425487),(1512,1612345298024603689),(1517,1121528813870227632),(1518,1666466560019808338),(1521,1035927977571672118),(1524,6040182827),(1525,11142315362309238030383),(1526,122105197422654854925770786),(1530,75264524664630714949877934),(1531,1040455772025577647),(1536,1277979),(1541,62128581705807),(1544,131955220938864),(1547,1558357079218675799),(1550,113261912653878),(1552,1558308699096408138),(1554,122105197364106410166902818),(1558,1504253408134668358),(1562,869298093920854161),(1564,1085473625417654417),(1565,1085473625417687185),(1569,1630361895557636173),(1571,127008761258150),(1573,12618036865563303231567),(1575,127008090284233),(1576,118761684885527),(1579,12282355847),(1580,1666395641519685651),(1584,100616455241874),(1587,1540294300318351379),(1588,13825294383),(1596,136904768413877),(1599,111229698818183583326920775),(1600,869298093987987513),(1602,1121523315305275561),(1604,1121515066753458342),(1605,968375087236817043),(1608,1044962122311327951),(1612,13893156939),(1618,32039412254177977467813894),(1620,14564352146),(1621,1040449725315375251),(1622,11745411210),(1623,1049465720126439599),(1625,132502896558225),(1626,1044962122311000233),(1627,15827824379233628250182),(1628,869287647553724561),(1629,106115020095641),(1630,106115020071065),(1631,3506241),(1634,1049465169229701254),(1644,1121528813870096557),(1645,8486470663288824971398),(1648,1040432681274695830),(1656,1040455773166624934),(1658,117657945956491),(1664,1396179110161997862),(1666,29922832695026112912244742),(1667,11142090152090762821673),(1670,12765664862997775466522),(1672,1121528813870399654),(1676,1121528813870317781),(1677,108208048433055081740124230),(1679,1035947225669755014),(1684,1540279456911474743),(1685,12886081569),(1687,13825851536),(1688,113262583087151),(1691,1121528813870252205),(1695,864790096045736000),(1697,8523413693231168536710),(1698,411078048925822023393198867443441444667426),(1701,12416573609),(1702,131955220938833),(1703,91281500304216125042147366),(1704,136349643128921),(1706,224308023312483),(1707,12322906976431257542726),(1715,1585329197416046624),(1721,1121526065158389941),(1726,1630362445917470767),(1727,1121523315976298665),(1743,101167352152230),(1744,96768768655403),(1745,1695939),(1747,15637799081),(1748,70428415458710187276583046),(1749,8486466158039460298886),(1754,1080977172481056822),(1762,136903627759817),(1769,13208386729564038815782),(1771,116010759012502),(1781,594274090083935937877033230476),(1783,11812593703),(1784,549957784193497929607120731413282958934050),(1787,8486470661086043488339),(1795,515045625596097268704669745178),(1800,1121530463808970936),(1801,465523393786755840861655188370248951742470),(1803,127558852468911),(1833,114363102224523),(1834,1396179110161997846),(1836,98967590600810),(1838,927840490828922958),(1843,75264524642109965081100456),(1846,136353267253295),(1854,1121528812259319953),(1855,131955220676655),(1874,262471398731836522570574807046),(1882,262474119626695491017844785186),(1889,35738154827808),(1890,4362567736),(1891,112443752355270242096021554),(1892,10884029392041627942946),(1901,503637843795665278203456558679590902759458),(1907,1121528813870317752),(1915,4381530368342877992106098368331910),(1917,66498483964537087903039633),(1919,584374197137547170308611612812),(1925,4464621008333423632416),(1927,7674566196924947456136),(1930,13872496536164938293303),(1937,13651108582384393183287),(1943,1121528813870252237),(1945,1558304301049856011),(1951,1288142746280001558),(1955,131948911910955),(1957,19193372694),(1960,12886147105),(1969,16643981339),(1970,136903694672053),(1971,103916198355110),(1972,1121502421430018193),(1979,869295894763380881),(1980,869298643206905946),(1985,1085494518219399313),(1986,8486452642841458229398),(1987,106114483200145)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2387273 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x297466d8a0b09bd 0x24049810901ae 0x3d442a98d2b020a 0x32477d40938022) (w 0x35c52e8527022a 0xfcc68d40958212 0x26e293852b14fe 0x26c092806b02c1)) (q (w 0xfc2cc859f0f4a 0x2545658f0f1176 0x41400480931b8a 0x154c41482811a56) (w 0x440c6808f1ea2 0x10e018803d0086 0x282a047c01502dd 0x13a45ad40938aa2))) (q (q (w 0x1edc2b5856d0bfa 0x18142e588f50f06 0x22ec22f844b0906 0x524053800d0b6a) (w 0x37aa006c737126a 0x19c409a8a1f0c1e 0x441c6818d04de 0x1d743c182688137)) (q (w 0x26c24184450b96 0x14b439b83f3001a 0x3240638cab126a 0x1bc0bc81810292) (w 0x14240498115011e 0x5401e8011031a 0x35c0218a5d0212 0x4408280111a56)))) (q (q (q (w 0x18c4627816e801b 0x10c00881050a12 0x63403c81608087 0x345658065007a) (w 0x4469581050012 0x63402b408f8086 0x345658065007a 0x4140478d2b0012)) (q (w 0x8b40a240578022 0x15c035803f014a 0x2b2c032803d031a 0x4146958009001a) (w 0x9ac77f40578022 0xfc020800f022a 0x37402b809d0142 0x194021808f01b6))) (q (q (w 0x18c40828d2b1596 0x24008818d0a12 0xb42007c00d007a 0xfe6958105031a) (w 0x44082828109b1 0x2b2c032803d007e 0x34ac0828009001a 0x19403c8011001e)) (q (w 0x340828d2b1596 0xf40048011031a 0x14b2004c0111ea2 0x3962006c52b02ea) (w 0x6341cd839f1972 0x32f472c400f9176 0x22ec007857700da 0xff40d784968023))))) (q (q (q (q (w 0x241c390813d006e 0xde2398035119e 0x3ddc01a80d91ded 0xdc605891e807b) (w 0x15bc01e852f025e 0x36c4b080cd0302 0x3ddc1df8e59058a 0x15dc004818d120e)) (q (w 0xde00888bb001e 0xdc1b28f871cb1 0xde45d800f0aee 0x15dc1b282311cb1) (w 0x14bc0838030807b 0x24f4080803d0282 0xdc06b80cd0182 0x6440c6800f0022))) (q (q (w 0x22ec01a88cf0012 0x3c0cd8840801f 0x3c0cf881c801f 0x314434c400f8242) (w 0xbc43140118bde 0x3a40848b2d0f92 0x1c04262852716ba 0xc42e586bb05ba)) (q (w 0x154c1b786df0c9e 0xde01a88cf001e 0x2d74084802f0f91 0x1c34123402f8a4e) (w 0xecc19786af0dee 0x19c40c7804d072e 0x52c07e80f70d7e 0x3ad201ec2dd1e96)))) (q (q (q (w 0x2584029870d0872 0x194c1288a411436 0xd94380864d1cb2 0x2d4c262833106d6) (w 0xf443181b3005e 0x233c4a4889105ba 0x1af438b89bf006a 0x2a3c01b8965029a)) (q (w 0xbe2cf87a50b86 0x3f407b842d1279 0x218c0a58285090e 0x252444882b500be) (w 0x259401a88cf001e 0x80c634403f806e 0x168401a803f00a6 0x247a01fc02f0a9a))) (q (q (w 0x3c4b082e90ef2 0xbc297803f0b42 0x1644198e58807f 0x2ec40e81b7058a) (w 0x247c2fd849b0946 0xdc0ed4041801e 0xbc2a88907022e 0x45c2978041007e)) (q (w 0x218a020c907005e 0x20740db8b4b007a 0x26fc38b86bd095a 0x15740a685fb0662) (w 0xfc4ac804112c2 0x233c00789491122 0x14bc01b8965006a 0x124a017c031005e)))))) (q (q (q (q (q (w 0x16443c8868d0d3a 0x404007868c806f 0xd4467802f125e 0x1c2c202402f927a) (w 0x21c1bb403d86aa 0x17ec5948640807f 0x210400786d08083 0xd449e88cf005e)) (q (w 0x34041a98c24805f 0x2244329893d0ae6 0x150c0a687171292 0x16e42cd40438a7e) (w 0x1e842b980b71a02 0x74435a874d06a6 0xc74628864a80af 0x12d4110805705a6))) (q (q (w 0x1f944a488910086 0x1c5c2e18a8f0b22 0x14fc2a1852f029a 0x10e12c8537125e) (w 0x173c311863d12c1 0x15e24d828f096a 0x247c0f8802d12b1 0x46c253849d054a)) (q (w 0x194c0b58197042e 0x10c30d80570cca 0x1c9c497870704b2 0xbc29b853f11ce) (w 0x1cd418989491122 0x14bc33185910fca 0x7c01086028087 0x16610e8d0680af)))) (q (q (q (w 0x1ae07c850f06e5 0x250a036c2ab00a5 0x12c00d407990d6 0x23e1c88d448037) (w 0x1adc3b783dd0a29 0x2a465b40939316 0x11a413e409b997e 0x1dcc21180210096)) (q (w 0x172c37e85ef0ab2 0x41c44189370bf6 0x246443d80b4813b 0x8406985590bf6) (w 0x1dcc28a85ef0096 0x1cd400d40a18b96 0x17bc5cf86d30d76 0x237c46385cb0b22))) (q (q (w 0x145a00dc883126e 0x2862e587730142 0x367a051c20700d1 0x9c2052c20700d2) (w 0x6ac211811d0e16 0x172c2ac85fb0ee6 0x2d64fa80528153 0x312a05bcf3306d9)) (q (w 0x1d6c616849f0276 0x15642fd80ff0ede 0xfec36e859f0bb6 0x338417f80688177) (w 0xcbc3794069840e 0x329468640c183f2 0x30e2e587830c8e 0xdc2062c3ab05c9))))) (q (q (q (q (w 0xcfc0fc86f10106 0x1c5c16e8e550642 0x24c03c40c7829a 0x1e63b78a130ede) (w 0x173c24089991a01 0xfec61683748127 0x2842064cd670942 0xfd41ed40cd8202)) (q (w 0x34e05481550c8e 0x172c06987831e65 0x291c4ac815b01af 0x256a06cc88d1276) (w 0x2ea06ec91d0ef2 0x4262cf87a5038a 0x9c407c80ff016d 0x259444e84cf0c7e))) (q (q (w 0x14d429b87eb02fa 0x26c47340b78072 0x24fa086c93d1122 0x45e47488950136) (w 0x5944d689e90411 0xa5c15c8353022e 0x167c3d2810d0b32 0x4662ac85fb08d2)) (q (w 0x16ec1b685a706a9 0x319c2278599010e 0xfec5d280c9185a 0x34a064c1c51ace) (w 0x172c3c18baf03fe 0x133c2e18a8f09ee 0x46c08081548237 0x170c547892909ee)))) (q (q (q (w 0x5a08dc049099e 0x2ddc43f40138026 0x4767648138802f 0x21bc42783df118d) (w 0x12242b541219192 0x12ac43441238c36 0x15d416e884910ba 0x1c5c39e812306f2)) (q (w 0xe4c23b4125829a 0x49446f894310b6 0x28cc03e80690242 0x17bc47a805301d2) (w 0x300408286190112 0x4a60748068824b 0x17ba092c1250061 0x4be0ad81298252))) (q (q (w 0x4c625189f31029 0xf2429f8c2d069d 0x2fdc1f981310e1e 0x2c3c49b875d0b42) (w 0x4bc4a185cb1406 0xafc1d982c08263 0x20c4aa88d512ca 0x233c1308526826f)) (q (w 0xc944a4413b804a 0xecc24987c10b4a 0x4dc587813b027b 0x20c501869d0246) (w 0x14e42f780e90b96 0x18640ad80170072 0x23d43db8a33090a 0x59c09885cb0d76))))))) (q (q (q (q (q (q (w 0x1f4255413f824a 0x250c46382dd0283 0x4fc441893711be 0x4940b386190262) (w 0x9d40a687170e7a 0x133c4b688ba824b 0x4940048191126a 0x4965e688f51466)) (q (w 0xd54225829306d9 0x4f404188c9119e 0x48c09b8571161e 0x20c29c8a030d3a) (w 0x4c62e580870bde 0xfc2092c1250061 0x13dc75241379bae 0x133c35080f91a1a))) (q (q (w 0x20404281710072 0x1a343c18a8f01d2 0x4f60ad85cb11ea 0x7445f683490d45) (w 0xb8416b83910762 0x14c35e8b8b0e86 0x249448f8129029a 0x236c48c887b0772)) (q (w 0x13dc069413f824a 0x5c401c8929099e 0x1a3454780e90102 0x4940ad85b511ea) (w 0x4fe09f812f00a6 0xe4410b824507a9 0x2c6c35f8d0101fa 0x230c29e868d08ee)))) (q (q (q (w 0x21ec1dc8925123e 0x53438b88db1232 0x14bc11a8a36828b 0x16d408d8149805a) (w 0x49409f814502ab 0xee01d8038827f 0x88c65686331ca5 0x27e43eb8207148a)) (q (w 0x5ae703849682cb 0x1c22066c5370199 0xbbc05782e30762 0x4fe09f803082eb) (w 0x14c03d8f831029 0x5e620985a117ee 0x59610385a102c9 0xb3c39f82bb0af5))) (q (q (w 0x79c0fd832b0de2 0xcc41a283490612 0x1020bdc2430626 0x144c264817b0e72) (w 0x3e407f849707e6 0x1dec04e846901d2 0x1e0c25c80b70ab2 0x26fc35e88150ee6)) (q (w 0x24f40a6807b14fa 0x5e401c816500a6 0x237c49b88830b6a 0x49409f89171286) (w 0x79c049407b8062 0xb46788c910a5e 0xaf421582728127 0xcec44187eb1e2a))))) (q (q (q (q (w 0x38c1ad83911286 0x222c50187350fca 0x24c01c8b990e2a 0x245c30c85b50b42) (w 0x237c4a1833b024a 0x4fc03d88c705ba 0x24e0d0807b8062 0x133c25c853702d5)) (q (w 0x11fc47680090322 0x1cdc69589350126 0x1ee018807b024a 0x2f32049c12900a5) (w 0x11541494125973a 0x351424687530486 0xe4438180d30d5e 0x2141a583450692))) (q (q (w 0x1a340a686470102 0x14c14c87bd089a 0x246443d8925025e 0xc4c2da81251242) (w 0x224049412582b6 0x43c10381368127 0x1dec6a880530072 0x24fc25087790536)) (q (w 0x1ec09289171286 0x4961d986ae821f 0xe441c7804d0542 0x18842f283d70d1a) (w 0x227446a896905ba 0xafa097c15b12aa 0x58201bc0370a86 0x313c04a84e309fa)))) (q (q (q (w 0xc8a04ac1b10a4e 0x22544a68a6d006e 0x4de03d812f11a2 0x169c3328c59088d) (w 0x25c427b83cb167e 0x149c1f984c5017e 0x3a401c829d0a56 0x1d743e58a8f010e)) (q (w 0x14bc2a1853f0c26 0x23d4346861b0ef6 0x12843bc85cb0b22 0x4de03d812f026e) (w 0xa8c0af807708f5 0x313c0b780951022 0xe4297854301d2 0x2cec41a838d16fe))) (q (q (w 0xd0423b81a50d4a 0x2494461853d05ba 0x2484478891910f6 0x1ec087815b026e) (w 0x4fe1c68094826f 0xe440a856f01d2 0x35442b087070efe 0x1cf4151861b0a5e)) (q (w 0x1de416e833b034a 0x231c0a68b1b0942 0x23e448b8943127e 0x43e03d810f026e) (w 0x4de4688a6d05f9 0x57e15184ad13c5 0x2040b880d30071 0x1a34094805301d2)))))) (q (q (q (q (q (w 0x34e0ad84850b6a 0x34a0b2c955113a 0x35120b5c895129a 0x24a438982430386) (w 0xa6409e83450722 0x14c4e2881f02e2 0x1cf43818a8f01d2 0x53447a868d0252)) (q (w 0x56c18984850b6a 0x43c03d816502d6 0x4a403d80ac8253 0x43c2428154815b) (w 0xec3524129815a 0x24fc46381a50676 0x43c03d81291286 0xf201dc1a1015a))) (q (q (w 0x41c21280210a66 0x15b4232808901ea 0x1a8426785cb0f06 0xc0c0b04021830e) (w 0xb641938d9f1ece 0x24c01b88bc807b 0x238443988db0d1a 0xe201bc47f11be)) (q (w 0xd0441780cd00b6 0x238443980d3117a 0xde01b847f11be 0x23842da80210345) (w 0xdc004819108fe 0x8601d88ed11be 0x240c88537020d 0x64401081350202)))) (q (q (q (w 0x237c47680370012 0x1a402940218076 0x7442b88352806f 0x8601080308077) (w 0x16e2d385a909b5 0xc5a03dc2431a89 0x1a34049c0e90202 0xd642c283d0815b)) (q (w 0x191c2b884a901f2 0x233c31f877b0d1a 0xd141a488c910de 0x2f2066c15b0676) (w 0x1740328cf50836 0x32b452280690452 0x1bda02ec2070516 0x3162034c247065e))) (q (q (w 0xd642f780b10ca2 0x1abc35a83b506da 0x2140408391151e 0xd141a484a50952) (w 0x1ef414d844d11ea 0x20c04383d4817b 0x3d61eb829d0542 0x246443d80bd1241)) (q (w 0x31fc61640bd8112 0x16a459f410788de 0x8fc1c2410f8b4e 0x4f61c687428253) (w 0x52c1c981f7043d 0x22520aac5910e6a 0x17ba0b0c1bf131a 0x3dc19e403f807e))))) (q (q (q (q (w 0x24f20b2c03f01fa 0x25b40ec416b88e2 0x1e0c2c887350efe 0x2dfc3a141718b96) (w 0x21f417641798112 0xcc40bc80530416 0x149c262816b02e2 0x1aec3e780e91802)) (q (w 0x14a0b5c5cb0f06 0x44c04541718416 0x3cfc4a1805302f3 0x82c7c2417b930a) (w 0x5f6295852701aa 0x1c6548ad718c1 0x5ec074817d01aa 0x1faa003c5cb0d76))) (q (q (w 0x172c35d80a1130a 0x108c27b848a8143 0x1dcc0d584cf0102 0x15642cf8a7b0b96) (w 0x2ec48b417b8bf6 0x14c0bd88831276 0x1aec05b80d50416 0x29ec49485cb0f06)) (q (w 0x3e407f80e90b3e 0x28601080390142 0x28206ac10d12c9 0x4c2003c021000e) (w 0x1c46388c3175e 0x172c47a87830f6e 0x56c09840078c32 0x250a050c5cb0f06)))) (q (q (q (w 0x28444189370282 0x1adc2c887350626 0x245a050c2dd0b3e 0x224050410d828a) (w 0x23d43db8313021a 0x1e30c80070143 0x53c2fe8293079d 0x5b2098c68d003a)) (q (w 0x2dc0a1842f0a12 0xfcc2fd84e50b76 0x125424c849b0306 0x1edc098844508a2) (w 0x7435d87830f4a 0x16642cf88f50c8e 0x25940ad868d0b96 0x22744a1891312be))) (q (q (w 0x50630c802112aa 0x126c20a877b0071 0x76c22e84950932 0x5040458005157e) (w 0x4c2002c0070042 0x5162fe8b9108de 0x1c3c2dd855f1559 0x126424d83f30792)) (q (w 0x1edc0988445092a 0x23d432387a514f6 0x2ebc4678be30b3e 0x50400288cd118e) (w 0x1600386190042 0x2e2c35f8da100a5 0x53435e82dd02b6 0x1664332826c8263)))))))) (q (q (q (q (q (q (q (w 0x10c098893b14e6 0x10401c81e70a5e 0xa3c074810113ce 0x24435b87a514f6) (w 0xcec16e859f1636 0x1400380210282 0x1e170848c800b 0x14c074820b0001)) (q (w 0x1aec736898711aa 0x21ec04d40418b96 0x14dc51c81170ef2 0x29ec01c89290ef6) (w 0x12841a6409b8b3e 0x23446b38b0f0a7e 0x233446188c900fe 0x2f4029809b02f2))) (q (q (w 0x1f2c3c880050082 0x249203fc0210b22 0x1aba08bc943025e 0xee448a83b5021e) (w 0x4bc6d086be825f 0x79c0df8023042e 0xa3c048838f0722 0x2c6c19d80e313ce)) (q (w 0xb741418053022e 0x1cd4002807f0626 0x167c35b85910f96 0xed449b86ae8047) (w 0x15cc1ac407f82b6 0x223407a88cc825f 0x14a098c91d128a 0x10404d8179017a)))) (q (q (q (w 0x10600280210626 0x26e00280a111a1 0xd6406883b3007d 0x16ec62183ff06aa) (w 0x6fc14e82a1087e 0x184c29f85d10b32 0x1de46b381310412 0x8c04d810f0942)) (q (w 0xa0c0868117161e 0x16443e587910082 0x23d43db859f0f4a 0x462011c021000a) (w 0x35f44a1893f0c12 0x35407c859902f6 0x24a406c80b7013a 0x315c0cc80530072))) (q (q (w 0x1e0c35d80010032 0x1edc2cf8a7b0b96 0x1214010800511ea 0x19b41ea40018046) (w 0x1afc11f824507c6 0x56c07e80f702fe 0x250c4b2898711aa 0x164439a8955113a)) (q (w 0xf8a00cc5cb0d76 0x126402384450526 0xfe24282751666 0x204066834b000d) (w 0xfc02987bd1716 0x1a345bd805707e6 0x233443788c717c6 0x1af42cf87a5119e))))) (q (q (q (q (w 0x6409b815f029a 0x164401184850002 0xf8a003c0050042 0x10c03f86bf048a) (w 0xe3c0df80fd01ee 0xc7414e82a10d4a 0xcec78580e313ce 0x57c00382dd1636)) (q (w 0x12140008019026e 0x1adc2c887350046 0x14a000c0050b3e 0x223403d4005836a) (w 0x1aba003c959128a 0x2e040a74019876a 0x1f84763837b0bfe 0xe3c1c886b50f8e))) (q (q (w 0x17fa011c59f14f6 0x10f201fc23f04ba 0x1a8c0118221042e 0xcba020c5990e0e) (w 0x17bc0a7801d009e 0x3b1c170837d06f6 0xe4435a81d10fc2 0x10e2cf8a7b071e)) (q (w 0x3bc0758077065d 0x74435782a507ca 0x11ac30384cc808f 0x8741a1804680f7) (w 0x17bc0928718808f 0x1f4402a837f04aa 0x167c3d28bd10bfa 0x11fc2c3407f85e6)))) (q (q (q (w 0x74407784628137 0x1541bf82550bde 0x2f442fe87d100fe 0x1fe179859f0f4a) (w 0x11bc2338b9111bd 0xbcc03f825f0cae 0x172c3c188e110e6 0x1e945e888f50f6e)) (q (w 0xb5c1e8407f8b3e 0x2862f78621015e 0x239c5e8807f08fe 0x2394470887315d2) (w 0x42cf87a50c32 0xfc4240407f8042 0x7445cd85d9117a 0x194c26280b1065e))) (q (q (w 0xa1c32680e9003a 0xdfc12a837b0bde 0x21cc2fe87d100aa 0x16443f288e511c2) (w 0x1edc2cf8a7b0f4a 0x1564738ae911ea 0x2b6c29f83530f89 0x186c2ac846b0852)) (q (w 0x18342af81448163 0x15bc34b864f11be 0x154302825f0162 0x1e0c30c88e1071a) (w 0x2ba447a87b70b96 0x3a4105405591ce 0x11fc1fb85ef0116 0x23d43db8d7d00a6)))))) (q (q (q (q (q (w 0xf3a045c8e715d2 0x197c310801d05c2 0x2c4621847f0bde 0x238402a808b0136) (w 0x53435e861911da 0x2ba403f88f50f6e 0x15600088e70042 0x124c02981791179)) (q (w 0x236c6988893161e 0x16443c888e110e6 0xf8c2a18a3080ff 0x90c122836d04e2) (w 0x21cc13182931722 0x1e0c2c8879111c2 0x1fc2428c990b96 0x23d43db88e700f6))) (q (q (w 0x9c1f985910f96 0x23942e88ae90b7a 0xa7c46f859f0f4a 0x17bc2cf87a511d2) (w 0x23b402a8ae908fe 0x601880210002 0x172c3c185750245 0x12b415186b8804f)) (q (w 0xa8414e83d480ab 0x94a03dc3d70106 0x5340ce80770766 0x315c029407f8bde) (w 0x26e0d080008117 0x240c881870db9 0x2c600481910a6e 0x1fc205bc0330861)))) (q (q (q (w 0xc0431e40bd8562 0x2040ac80530972 0xe0c70985cf0ba2 0x100426380bd0ae6) (w 0x162469483f307f2 0x2dc45e810100f2 0x1dcc3c180b10e6e 0x16442e5859f0fca)) (q (w 0x238443988df08fe 0x14dc695802111ca 0x240c8809b11da 0x346408a40018002) (w 0x34ba03cc3bb024e 0x8946b981fd0556 0x2f6c797860f08f2 0x34442f1840700f2))) (q (q (w 0x1d416340798002 0xc441e98b211dce 0x168403c85e307b2 0x31e473340758002) (w 0x2c841e081cd056e 0x346203cc5e31a6e 0x1e40ee83d90a96 0x1d403cc3bb0bc6)) (q (w 0x45203ac0010b42 0x2fc408409b8cb6 0x1524151835f102a 0xfcc058c5910f96) (w 0x1a6a05bc5cf0b6e 0x2c62fd80b10a1e 0x4340865b016d 0x28e7b280a2816f))))) (q (q (q (q (w 0x21c05183d51839 0x204440b88030106 0x15456882a1053a 0xe405b83310d72) (w 0x304400085cf0162 0x20546ab881080ab 0x1a8c0ce875d06be 0xcc42db83f30b96)) (q (w 0x26140358358816f 0x205440888030d3a 0x1aec3ae85310a6a 0x17ec0ce85a70f22) (w 0xe405885910b96 0x19f4198865b016e 0x353460880550d0a 0x17ea02ac00100ea))) (q (q (w 0x15429780751a9a 0x81c0518d9e80ab 0x2534194406b9eca 0x28e448a8921112a) (w 0x20d42b7813e8147 0x19c4058c0e910ae 0x1a340aa86d10022 0x124405184a10772)) (q (w 0x19dc0b440119472 0x6ec1358bb50cb6 0x247c121877716fe 0x128414c83b91cba) (w 0x26cc02985e90936 0xb7c2f5806b0832 0x1540088db51eca 0x39fc000849100ea)))) (q (q (q (w 0x446da806b00a6 0x2de000805500ea 0x18fc04485830151 0x36d425080a28153) (w 0x2a4029806b0236 0x29ec49485b51472 0x2dc054c0390b3e 0x44205bc0750002)) (q (w 0x26cc04f40bd840e 0x39746458ca9169a 0x215c0d6806f0592 0x23c418d8127177e) (w 0x17a424d8a390112 0x19ec33a852f0bd6 0x405e80530aa6 0x33605b805500ea))) (q (q (w 0x28e405186d10465 0x154c06680a3804a 0x33605b80750002 0x14c068c17b1471) (w 0x3e4494802519c2 0x29ec074810101fe 0x33401c859f013a 0x405b852f0cf6)) (q (w 0x9c41db40b780ea 0x2614075814306da 0x20404286d91406 0x21ec41a87350e76) (w 0x128425489c51232 0x1ac0298e7f019b 0x1d400082df1472 0x45423086850662))))))) (q (q (q (q (q (q (w 0x19f432d8c4f0922 0x36d206ac001016e 0x15403a80d50022 0x1bb411e803a8023) (w 0x15c42c0403b8eee 0xe4435a83590996 0x3341a383430076 0x246443d83b9106a)) (q (w 0x128425284a90532 0x14c2978a391cfe 0x442a98075017a 0x442a980a30002) (w 0x342008c0750002 0x3fc07c80a90a5e 0x1aec70b80531e7e 0x167c53d89290b96))) (q (q (w 0x40404e403b8072 0xec054852f004a 0x405b80110072 0x1ad4097401180ea) (w 0x15041a383430d8e 0x137414c82510a8a 0x21ec41a8e5d025a 0x22448b89191242)) (q (w 0xee16f8f65190a 0x280c79f81431321 0x1cec04080850db2 0x21ec41a89c50e6a) (w 0x45423080891242 0x1a1433e83310cb6 0x313c01d85a70b9e 0x29402982df0922)))) (q (q (q (w 0x1f1c12b403b9eca 0x21ec41a80f31a8a 0xbcc12f80890102 0x271440f875f0b4e) (w 0x118473f8299025a 0x3cfc0748a2b024e 0x1cf438189bf14e2 0x14bc4c8879b0f2a)) (q (w 0xec05e80530aa6 0x30a01dc3130b6a 0x13dc48b83b901ae 0x24a42fd850d0112) (w 0x3e407f859f14f6 0xe42e586bb1e7e 0x14c05e806a8147 0xee2da803b0146))) (q (q (w 0x19c41eb83ab05f9 0x248444a894d11a2 0x24dc07a406b922a 0x28e5d7815b1106) (w 0x3a41478caf0a55 0x2962e7868d04f2 0x2a608785910f95 0x29444180f5118d)) (q (w 0x29fa052c03b0152 0x3a42468527014e 0x13dc03d81430a12 0x149c0418087098a) (w 0x17ec2f78a7b01d2 0x118405180a90b3e 0x29433e865b022a 0xec0358491189e))))) (q (q (q (q (w 0x1ae03a80010022 0x19c430d80b10bdd 0xee446181550da2 0x4401d806b122e) (w 0x4248807500aa 0x230c0bf891e80ab 0x15402980890772 0x403a80110076)) (q (w 0x308202ac0110faa 0x231c437820f0f32 0x1ae2e587830ee6 0x1ac5bb80a31229) (w 0x14d429885cb0d76 0x46c48b406b8bf6 0x167c53d892900d6 0x4401d80550072))) (q (q (w 0x4603a85b50002 0x24fa01dc2a106b5 0x24dc48b88c701ea 0x4401840559106) (w 0xee19b803a80d7 0x15b41058df70071 0x3a424480531842 0x172c34680890f06)) (q (w 0x8c050407582b6 0x1e943db804117a2 0x247c2cf88f50b32 0x198c48e891910f6) (w 0x2b4c2f240878002 0x1a5c31b823b0cee 0xe34155861113ea 0x3d944ff815d03c2)))) (q (q (q (w 0x3a4029852f0ade 0x1a3404485fb0c36 0x18640ad808700ea 0xd5c64540758002) (w 0x1ac03a80308147 0x11c20b883880eb 0x24dc441861904ea 0x4241fd82f8808f)) (q (w 0x22402980470072 0xcc40118ec3007e 0x24f42cc804117a2 0x24dc44186190cc6) (w 0x1e942e586bb122e 0x23d43db893b0b3e 0xc403a806b0002 0x107438285b6808f))) (q (q (w 0x25241a840758842 0x1314247833d12da 0x14e41768cdb014e 0x1edc074801d0106) (w 0x23d434686bb0f06 0x29618985090b96 0x10c1508bd10d45 0x167c0ae85990f4a)) (q (w 0x2464490887b123e 0x198c08980a5123a 0x10a052c00102b6 0xa4422680a78b32) (w 0x2464490887b123e 0x10d40448835123a 0x1ac33180a500a6 0x6aa052c0470002)))))) (q (q (q (q (q (w 0xd641ed80dd07f2 0x13c00e80f9067a 0x308434686470ae2 0x24a427b815b0c7e) (w 0x167c3b9878314f6 0x29401c84cf0b96 0xd3a027c04700d6 0x5ac0b3893700ea)) (q (w 0x32203ac0010226 0x310c03a80390a6a 0x224029893d0b32 0x1d743b987a50f6e) (w 0x23d43c8852f09da 0x17ec30d85cb0b3e 0x28e448b893f0b22 0x11c035804f1276))) (q (q (w 0xb0415f40478062 0x1bdc76382470b4a 0xcbc1c783910fc2 0x2adc07b81650766) (w 0x14e409182dd0d7e 0x21c09d80890106 0x5c074801d0072 0x1aec331815b0d1a)) (q (w 0x167c53d85cb0f06 0x23d43db814d0d7a 0x20e2027c6190002 0x14bc2a980f70036) (w 0x23e428486e509ae 0x7d200dc4c5118e 0x1da400d803909a6 0x19340b2864f09d6)))) (q (q (q (w 0x166421f803f14e6 0x231c49e83d705ba 0x24ec4418937122e 0x167c53d86b7009e) (w 0x6e00088f50f6e 0xe4422480a900f5 0x1e0c09d8539156e 0x56c0a686bd0b96)) (q (w 0xfe346801d01d2 0x247c01d80a7156d 0x2464490887b1186 0x5c01c803f123a) (w 0x164439a866302b6 0x1af42e587830d76 0x1edc00d8055029a 0x11c035800111ea))) (q (q (w 0xd8437f40178062 0x16ec2ea80428037 0x11e2d08078807f 0x5451586ad0921) (w 0x13145ee400b8016 0x6fc06040159446 0x3da47bc404f8432 0x26143e78815186a)) (q (w 0x1a6c79f808d00a6 0x59202ac5cb0d76 0xbac1cc406b8106 0xa24013872d0392) (w 0x70411d82550766 0x22435f867100a6 0x9e1d4815b0106 0xaa03ac1730166))))) (q (q (q (q (w 0xe340b781b3012a 0xdbc2a989fd10ae 0xee441a83df0ce2 0x1d448b891910f6) (w 0x3c401c800b081e 0xd402a80e90202 0x7c063400b8062 0x3d8c1dc81531106)) (q (w 0x17bc3468f3f0642 0x167c35b85cb0d76 0x5fc09c402b85ba 0xe640e783351be2) (w 0x9c492891907be 0xdc4197872d0de2 0x70412a804d0766 0xea40ad86bf0ce2))) (q (q (w 0x167c53d86b70b6a 0x9e07e80f705ba 0x286c1598cbb0371 0x20545e681b7149e) (w 0x9c48b835d00fa 0xc42da80350056 0x30d4029400b8016 0x48404483a3183a)) (q (w 0x2e00580351186 0x2254424805f104d 0x54c0278320804f 0x30d2015c2dd1caa) (w 0x24c005404f87de 0xe429b809c80ab 0x2c2f78f630292 0x264c1ed405580aa)))) (q (q (q (w 0xac1bb893f04f6 0x1e3c198801f1dce 0x274441852f1caa 0x52401c89290236) (w 0xd404985ef0096 0x164400584850b6a 0x1542cf8a7b0d6e 0xb42a580e48097)) (q (w 0x231a02acda30b6a 0x16d401a80758236 0x2c012802d090a 0x2e018804b006a) (w 0x1d5c0a7833d1aa9 0x12e2e187b70486 0x2a03cc05f1801 0x4a03dc053049a))) (q (q (w 0xab415982a70352 0xcc4009c18d078e 0x4d408082dd0ac2 0x2c0048191006a) (w 0xad418a400b80f6 0x1e3c0f3824d00a6 0x158435b86bd0662 0x4040c6859f029a)) (q (w 0x4d416e80090322 0x2c018407b806a 0x21e19787308017 0x20405782d70732) (w 0x2e2c3a18587010a 0x2ebc3e881670d1a 0x23344378121118e 0x53435e82430752))))))))) (q (q (q (q (q (q (q (q (w 0x2360058035049a 0x2e2c049ca830e21 0x1af404682dd02fe 0xd42cf814d0d6e) (w 0xc7a046c02f0016 0x2fac0f8828f1902 0x14c0468030812b 0x32f40e483c4811b)) (q (w 0x1dc0a1882d0366 0xe8c61a88091462 0x1a343238791003a 0x232404685910242) (w 0x2ebc46388d110de 0x32f44f84077806a 0x135a04ec1b302ee 0x296326864909d6))) (q (q (w 0x2182053c15b0165 0x24ec41f83df013a 0x29204ec945111a 0x1d947638399085a) (w 0x16ac17d872d0fb2 0x91432483b30006 0x1afc2cc82550382 0x167c53d867105ba)) (q (w 0x3dc2e586bb16ee 0xc4001c5ef01fa 0x29c2f780f1013a 0xbc00583a900ee) (w 0x4042684077811a 0x64409a80a70062 0xd403b818d0012 0x13412a806880ef)))) (q (q (q (w 0x19c435f80f70382 0x17c41f404d803a 0x1da4052859914ca 0x3f4078802706ee) (w 0xb7400586190202 0x9e0a9815b0296 0x29ec0138def0641 0xb7415a859f0d6e)) (q (w 0x1792013c077005e 0xb7401382890476 0x2eba013c077056a 0x143c4ea405f806a) (w 0x17ec2728467084e 0x1f440a786031ba6 0x8ec0f3849b0306 0x3074144828b00c6))) (q (q (w 0x17c2f7807d003a 0x2f8c404859f0f4a 0x9c46688c11192 0xad4017800b006a) (w 0x1e41ae402780ee 0x9c0184063806a 0x2b7c33d8a5e804f 0xe346628da7145a)) (q (w 0x8ec055865f0c6e 0x40401c82890516 0x2c15a80350bde 0x30ec6a5804e80d3) (w 0x2f1c0b98868809f 0xc7c1988c3b1872 0x167c35b8cb303ce 0x1a40a5815b00c6))))) (q (q (q (q (w 0x13c01a812080c7 0x9e03b802700c6 0x5fc16e815b0125 0x2c2cf86b7006a) (w 0x2c1a027c0530062 0xd46e982f509e2 0x224229406380a6 0x56c0ab83770eaa)) (q (w 0x23343e8846710de 0x1a600580350486 0x22420483951185 0x1e9403181f300d2) (w 0x1f442cf814f0c0a 0x2334029824317c6 0x18e01a800b009e 0x17ba02fc04f00bd))) (q (q (w 0x1a6389874302ea 0x13c437806300be 0xd4017802700a6 0x1dc03d802780ee) (w 0x20cc6a584c0809f 0x63415a8013078a 0x247422286d68027 0x20404a804b1036)) (q (w 0x22416d838d010a 0x1c0c0c287130e86 0x14c2cf814d0d6e 0x63403b802f0026) (w 0x240c881010016 0x9c0cf8035026a 0x72c395400b809e 0x33c2b2838a8027)))) (q (q (q (w 0x9e0a686bd05ae 0x14a009c0131af9 0x81c029402f840a 0x12e1548052806b) (w 0x14a027c24900a5 0x2914029405f883e 0x1de6d4805280c7 0x399a03cc9f900a5)) (q (w 0x9d45a4407b84ea 0x2266bf805280fb 0x14a046c1e100a5 0x9d45fa4093996a) (w 0x27613a8380812b 0x14a052c31900a5 0x6c02940a7859a 0x14e02e80528037))) (q (q (w 0x62a02ec0090321 0x26c34040a9899e 0x2c00b409b8bd2 0x70408183ae8157) (w 0x7c44e0832101f6 0x49c3828114815f 0x223476d40b19b8a 0xbcc16e8391015e)) (q (w 0xa64226803b0f7a 0x1c5c38185910e6a 0x2be2cf8a7b029a 0x2de2d585a50c91) (w 0x34041c781e91db5 0x2c4444682dd0722 0x6fc00c40bd84ee 0x663c78b77003e)))))) (q (q (q (q (q (w 0x3ec190801d06d9 0x8f476d86af03e2 0xccc02883850382 0x17405e83ad066e) (w 0x21b2028c2dd016e 0x13142df87010b9e 0x3a4295852707e6 0x1e940a687170642)) (q (w 0xed402640c18b3e 0x9641c780fd0d5e 0x2dc76286a30122 0x13616e859f14f6) (w 0x24602485530181 0xe3c10b81bf0239 0x1c1c3518d010722 0x29ec05b814d0e2e))) (q (q (w 0x1a12060c2dd0b3e 0x73204dc1330136 0x4cc773876b06d2 0x2c00040c78776) (w 0x1f642cc8ec68193 0xed40ab802b0666 0x26fc0808b771732 0x29ec16e814d0e2e)) (q (w 0x11fc00140cd8b3e 0xe00588e511ce 0x13449e815b06cd 0x29ec16e80b71122) (w 0x154c5cf40cf8b3e 0x2843838a2302b6 0x166432480430c9e 0x29ec16e80b70cc6)))) (q (q (q (w 0x164439a803b0b3e 0x3dc07e84748143 0x26544c286bf00fe 0x26fc00580a11276) (w 0x29ec16e80b7029a 0x1cd401d80cf0b3e 0x159435f407f8b22 0x70427b87571106)) (q (w 0x1cd401d80cf00fe 0x1edc2cf8a7b0b22 0xeac338407f8b86 0x258416a89150082) (w 0x170c3db889512b6 0x167c53d82dd016e 0x12146e2807e8143 0x1fe33180030142))) (q (q (w 0x7c0df80cd1279 0x1fc024878f139a 0x1c5c4df83130006 0x1fe0648663029a) (w 0x1fc00580170005 0x1664791893480ff 0x1fc02e88bb1052 0x1fe2cf8a7b0016)) (q (w 0x122050c30b12b5 0x187c6be40198032 0x239c574821517d6 0x33618988e511d2) (w 0x2bc0f883310121 0x25844ac80bd1082 0x1c5c2c887350626 0x33453d82dd016e))))) (q (q (q (q (w 0x1e942e187b700fe 0x2c0a687030b3e 0x3c2c5d589650cc6 0x3342c8873512c2) (w 0x1e942e187b700fe 0x2c0a687030b3e 0x2fac1d58d00815f 0x2f616e862503e2)) (q (w 0x7440f783cd0165 0x2f44ad803b131a 0x18940b0838f0722 0x334057824302fe) (w 0x1cd400582dd016e 0x53438b87030b22 0x1edc2cf8a7b0f4a 0x33201dc07f0b86))) (q (q (w 0x1e940a687030016 0x1fc2e187b70b3e 0x14419d8b10815f 0x164439a896112b2) (w 0x29ec0a686bd0e2e 0xec057807f0b3e 0x2f4586823680a3 0xec02e80510486)) (q (w 0x53438b87030626 0x8401dc0af00fe 0x7c01540518016 0x1e3c0808b7702ae) (w 0x154015c049003f 0x26fc2da83130816 0x2ca03fc14d0e2e 0xd62057c425017e)))) (q (q (q (w 0x13b408380af00d6 0x236c5a287bf1ace 0x1e44470887300fe 0x172c3ae85910f96) (w 0xec2d0805111d2 0x82035c00b11ce 0x2a405940218016 0x8402e82dd0202)) (q (w 0x152035c03b00d6 0x2c0084055880e 0x1ac01085a100aa 0x26fc189802b0076) (w 0xec2da814d0e2e 0x24d408080a88023 0xb7402e800b00a2 0x2ca008c0110043))) (q (q (w 0x2c47382dd1716 0x46008814d0d7a 0x2ac01d80ad0165 0x7040b040118022) (w 0xc401080108057 0x26c09385008023 0x274307811f044e 0x178c2e3809500f6)) (q (w 0x13201dc5a10043 0x3040df81ed0082 0x1edc0a687171a02 0x29ec16e80b70b86) (w 0x154c00c404d8b3e 0xf5c76181c70722 0x22440628841002e 0x1c5c4df83130016))))))) (q (q (q (q (q (q (w 0xb7405b814d0d7a 0xce4199859f14f6 0x324331804d066e 0x4aa00cc0110c32) (w 0x166402180518252 0x2dc3d2814d0d7a 0xcdc2cf8a7b05ba 0x154c24281c680ab)) (q (w 0x20fc00f8049002e 0x1c5c4df83130016 0x198c0268339029a 0xc00886190192) (w 0x1f743a3846c803f 0x166402a8ec7037e 0xccc19b8019003e 0x1e943318619009a))) (q (q (w 0x324008859f14f6 0x142001c00305ba 0x53435e85990046 0x2dc2e187b70f4a) (w 0xcdc2cf8a7b05ba 0xe00180308033 0x197468083311c21 0x2242e381cd03ce)) (q (w 0x7e2f180b90b42 0x53438b80030062 0x4a001c0c90022 0x2394574824303e2) (w 0x1edc3d2887311ce 0x29ec16e80b70b86 0x9ec35140138b3e 0x4c0a687171a02)))) (q (q (q (w 0x2102026c00b0006 0x7c405e878f0122 0x53438b87030626 0x3414011405185ba) (w 0x1c441c881ef111a 0x1c4c312815302ae 0x1c5c331805112b2 0x2dc2e187b7029a)) (q (w 0xcdc2cf8a7b05ba 0x13419883330672 0x4430c800b0026 0x4e01880030192) (w 0xc009890b0075 0x32400886190626 0x1c5465b88388007 0x49c024801f1356))) (q (q (w 0xda41098d730c1e 0x384429784330662 0xfcc0e6865d1712 0x168401085c50126) (w 0x186448580b90626 0x4e00880c90bc6 0x8fc3e8825f0709 0x3b1c5e887dd0dce)) (q (w 0xa1c4728ae905ee 0x53435e887311ce 0x167c53d80b70f4a 0x53438b8b98803f) (w 0x8616e800300ba 0xe140e080191051 0xb74010801f075a 0x1864005814d0d7a))))) (q (q (q (q (w 0x3c06486630022 0xc400980310006 0x4603684c28007 0x3ccc178833d0fc1) (w 0x18fc26780f90ae2 0x4e346859f14f6 0x1246e280150a4d 0x15c34680e90026)) (q (w 0x944378663118e 0x172c3c18be3119e 0x3242cf8a7b119a 0x12c04f40158006) (w 0x6607381bd03d6 0x5bc1f68071163e 0x3714058800d082e 0x214400981930072))) (q (q (w 0x1a341ef80e9003a 0x23644738ae91a7e 0x198c005887311c2 0x5405980cb0036) (w 0x4e06485cb0f06 0xfb40b780710031 0x2174424803e8033 0x218c525859913a2)) (q (w 0x3402283f30032 0x2c6e280b1082e 0x167c3d280290cc6 0x64c6d1868d01d2) (w 0xe4c00d80cb011a 0x54059815b02ba 0x1aa2006c0130192 0xa40068039182e)))) (q (q (q (w 0x172c3c180150166 0x2c64686400d8192 0x167c53d85cb0f06 0x4e26785c30f6e) (w 0x1d2006c00d0061 0x12140018025005a 0x51a00ac00d0b6a 0x37c04b80990aaa)) (q (w 0x79405381eb06c6 0x2ae40278e5319ea 0x6c01b80630876 0xd42d08cf114a2) (w 0xc4064800d002a 0x11140098934801b 0x2441485990d52 0x3c018805d0066))) (q (q (w 0xc00681350016 0x34ac0298104801f 0xc09a8009031a 0x36006800f0016) (w 0x58a007cdab1665 0x2c0008003004a 0x34009c4850062 0x1dc63c81fc802b)) (q (w 0x347c0308005016a 0x3404586a9001e 0x11640518a28800b 0x4424a8733011a) (w 0x8342a584b1060a 0x6c045800d000a 0x3400581c7002a 0x166d184850192)))))) (q (q (q (q (q (w 0x10ec55c863300bd 0x168403c8cf1188e 0x540028035001a 0x360058386800b) (w 0x1ef4381838f011d 0x3e14c814d089a 0x1ef4021870300b1 0x21bc5f1814d089a)) (q (w 0xc446781351192 0x2c45e80c90cc6 0xc002824f11a2 0x442da800e8023) (w 0x232443788bd049e 0xc468800b026a 0x237a008c013000a 0x2c43988e101a6))) (q (q (w 0xd8c04d40138022 0x66069893e802b 0xb841cc8085010d 0x9c1ef84510c12) (w 0x53c3e887430e26 0x34574847f11be 0x238447488e511ce 0x36002800b10e6)) (q (w 0x24f406184230805 0x90c1bf85bf04f2 0xe840e886290baa 0xdc43a7859f0f4a) (w 0x16c04080850762 0x210200dc5910f96 0x3e40758039086a 0xb840a987130bde)))) (q (q (q (w 0x1a00fc0050192 0x1ef417983910036 0x12140018299089a 0x1e0a68703000a) (w 0x10402c80430711 0x3d1c4b080a1122a 0x7c003894d12b6 0x1c8c3db87030056)) (q (w 0x198c00588f5029a 0x3400280110192 0x239c23f8068800f 0x14001800b10e6) (w 0xec414a81d0801b 0xc200dc3a104fe 0x340098007800e 0x34c5f4800e801b))) (q (q (w 0x14001829900b6 0x3e2c887cb0b6a 0xac007894d0031 0xc4002814d0e06) (w 0x1e0088007001a 0xb8416b80810035 0x2c439847f0e26 0x18242d4814d0e06)) (q (w 0x3600282430fa2 0x344c681e71b3d 0x3d441b188290196 0x1c0c45d82430022) (w 0x3240ac8005029a 0x382006c00b000e 0x24d4033815b027a 0x540b784b300de))))) (q (q (q (q (w 0x14064800d0816 0x3d440088201031a 0x2c45d8d2b0502 0x1e01880070b42) (w 0x19ec33a8f670d2d 0x69c307807d0c6a 0x17ec2b7849b03c6 0x1400880290ab2)) (q (w 0x1c00581c70a5e 0x1a5a006c4850192 0x184469b8cd9077a 0x16846888b8303fa) (w 0x71c63c8af50426 0x446d185e3090a 0x324003800d0016 0xc45988238801b))) (q (q (w 0x12e441488bb0486 0xc340c0400f9a56 0x31c0e6830f00de 0x3b47738e110426) (w 0x39f400785e31a6e 0x41469583630972 0x368c008800b1ea2 0x6340648007000a)) (q (w 0x5c45e4005801a 0x1e00280030016 0x2d8c052840d14c1 0x5c40a1882f06c6) (w 0x11fc2f780e9003a 0x14bc00088e110e6 0x68c472859f0f4a 0x1edc62180830016)))) (q (q (q (w 0x2ba42fd88f50c36 0x2d1447388db0346 0x2c698800b000a 0x2c00b8005000e) (w 0x1b72000c031000a 0x173c0748a610f2e 0x16ec196832705b2 0x22ec301859903ce)) (q (w 0x1cdc1fd8f5106c6 0x2c41485db134e 0x4d4064800500ba 0xcb2003c0030002) (w 0xc2006c10b005e 0x2c6954007800e 0x350a008c001001f 0x1401a800d0b42))) (q (q (w 0x3d441b180070012 0xc00081350016 0x92c38940098192 0x36c0eb82cf00ca) (w 0x3d9c6cf832705b2 0x22ec1218d4f03ce 0x44003818d1582 0x4d47a88363020a)) (q (w 0x176c50680090006 0x2c0008159000a 0x2c14040078192 0x3d42000c0070002) (w 0x32246cf40078016 0x1a142e785bf03ce 0x176c4d380bb0a5e 0x105c01c88930062)))))))) (q (q (w 0x236c45e88e506c6 0xc005887311c2 0x140554009800a 0x260648009001b) (w 0x14005800d1a61 0x236c0a888de8023 0x3400580050012 0x2c0d188bc8013)) (q (w 0x24008800d0006 0xf422d88ba8013 0x4d40c6800100e6 0xfec00581050006) (w 0x20a402e80050e6e 0x2c001813506c6 0xe00480c9000e 0x0)))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,240),(1,1884275),(2,207),(4,32),(7,1179681),(24,114),(35,1121528813870235793),(100,248)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2387273 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (w 0xc0648005008d 0x2400780310002 0x0 0x0) (w 0x0 0x0 0x0 0x0))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H3 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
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
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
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
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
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
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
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
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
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
  intro h7 h15 h29 h31 h48 h55 h59 h61 h62 h79 h95 h112 h123 h125 h126 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u93 := (R u29 Z1447 29)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u48 (R u15 Z2392 15) 48) 63)
  have u121 := (R u127 (R u126 (R u125 Z3151 125) 126) 127)
  have u117 := (R u127 (R u126 (R u125 Z3152 125) 126) 127)
  have u109 := (R u127 (R u126 (R u125 Z3153 125) 126) 127)
  have good : Claims4 f s2387273 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3896,(R u1 Z8 1),(R u1 Z8 1)⟩,Z951,Z1766,(R (R Z2724 u55 55) u61 61)⟩,⟨⟨(R u15 (R u7 Z314 7) 15),Z3996,(R u15 (R u7 Z314 7) 15),(R u15 (R u7 Z314 7) 15)⟩,Z1156,(R u98 Z1950 98),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨(R u15 Z531 15),Z4091,(R u15 Z531 15),(R u15 Z531 15)⟩,(R u82 Z1319 82),(R u98 Z2157 98),Z3542⟩,⟨Z723,(R u29 Z1464 29),(R (R Z2377 u109 109) u112 112),Z3738⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3915 u121 121),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u18 Z983 18),Z1799,Z2875⟩,⟨⟨(R Z403 u71 71),Z4017,(R Z403 u71 71),(R Z403 u71 71)⟩,Z1200,(R u48 Z2019 48),(R u63 (R u48 Z3272 48) 63)⟩,⟨⟨Z588,Z4110,Z588,Z588⟩,(R (R Z1367 u31 31) u59 59),Z2211,Z3589⟩,⟨(R u48 (R u15 Z787 15) 48),(R u126 Z1541 126),(R (R Z2539 u117 117) u121 121),Z3774⟩⟩,⟨⟨⟨Z185,(R Z3935 u117 117),Z185,Z185⟩,(R u29 Z1037 29),(R u98 Z1841 98),Z2920⟩,⟨⟨(R u65 Z443 65),Z4037,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1226,(R Z2059 u112 112),Z3353⟩,⟨⟨Z614,(R (R Z4130 u109 109) u121 121),Z614,Z614⟩,Z1404,(R u48 Z2236 48),Z3632⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z1654 u95 95) u128 128),(R (R Z2620 u55 55) u59 59),Z3810⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3955,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1103 82),Z1905,(R Z3015 u121 121)⟩,⟨⟨Z504,Z4071,Z504,Z504⟩,(R u29 Z1254 29),(R Z2112 u109 109),Z3467⟩,⟨⟨(R (R (R Z667 u79 79) u93 93) u109 109),(R Z4158 u117 117),(R (R (R Z667 u79 79) u93 93) u109 109),(R (R (R Z667 u79 79) u93 93) u109 109)⟩,Z1429,Z2283,Z3691⟩,⟨(R u82 Z912 82),(R u98 Z1730 98),Z2673,Z3849⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3901,(R u65 Z26 65),(R u65 Z26 65)⟩,Z962,Z1777,Z2757⟩,⟨⟨(R u15 (R u7 Z320 7) 15),Z4003,(R u15 (R u7 Z320 7) 15),(R u15 (R u7 Z320 7) 15)⟩,(R (R (R Z1179 u71 71) u95 95) u119 119),(R u7 Z1962 7),(R u126 (R u125 Z3208 125) 126)⟩,⟨⟨Z542,Z4095,Z542,Z542⟩,(R u82 Z1328 82),Z2170,Z3560⟩,⟨(R u15 (R u7 Z735 7) 15),(R (R (R u29 Z1471 29) u31 31) u61 61),(R u48 Z2450 48),Z3745⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3921,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z999 82),(R u34 Z1810 34),(R Z2883 u55 55)⟩,⟨⟨(R u1 Z411 1),Z4022,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1211,(R u48 Z2028 48),Z3318⟩,⟨⟨Z595,Z4116,Z595,Z595⟩,(R (R Z1390 u95 95) u123 123),(R Z2220 u123 123),Z3595⟩,⟨(R u48 Z793 48),Z1606,(R u34 (R u18 Z2560 18) 34),Z3791⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3941,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,Z1052,Z1860,(R (R Z2934 u59 59) u61 61)⟩,⟨⟨(R u65 Z450 65),Z4042,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1230,Z2067,Z3417⟩,⟨⟨Z618,(R Z4143 u117 117),Z618,Z618⟩,Z1412,Z2247,Z3639⟩,⟨(R u82 (R u65 Z862 65) 82),Z1659,(R Z2644 u123 123),Z3823⟩⟩,⟨⟨⟨Z281,Z3959,Z281,Z281⟩,(R u82 Z1114 82),(R u34 Z1916 34),Z3087⟩,⟨⟨Z512,Z4075,Z512,Z512⟩,(R (R Z1287 u93 93) u121 121),(R u34 Z2122 34),Z3493⟩,⟨⟨Z678,Z4163,Z678,Z678⟩,Z1436,(R (R Z2299 u47 47) u61 61),Z3706⟩,⟨Z922,(R u98 Z1736 98),Z2681,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3906,(R u65 Z30 65),(R u65 Z30 65)⟩,Z967,Z1781,(R u126 Z2794 126)⟩,⟨⟨Z391,(R Z4007 u117 117),Z391,Z391⟩,Z1184,(R (R Z2005 u111 111) u119 119),(R u126 (R u125 Z3212 125) 126)⟩,⟨⟨Z554,Z4099,Z554,Z554⟩,Z1337,Z2185,Z3575⟩,⟨(R u15 Z779 15),(R u29 Z1502 29),(R u48 (R Z2458 u47 47) 48),Z3758⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3926,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1009 82),(R u98 Z1826 98),Z2901⟩,⟨⟨(R u1 Z421 1),Z4027,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1215,Z2040,Z3325⟩,⟨⟨Z600,Z4120,Z600,Z600⟩,Z1394,(R u48 Z2224 48),Z3603⟩,⟨Z814,(R Z1628 u31 31),(R u98 (R u82 Z2586 82) 98),Z3797⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3946,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1076,Z1872,Z2968⟩,⟨⟨Z469,Z4046,Z469,Z469⟩,(R u29 Z1236 29),Z2077,Z3432⟩,⟨⟨(R u29 Z628 29),(R Z4147 u121 121),(R u29 Z628 29),(R u29 Z628 29)⟩,Z1420,Z2258,Z3651⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 (R u1 Z1669 1) 34),Z2652,Z3831⟩⟩,⟨⟨⟨Z293,Z3984,Z293,Z293⟩,(R u82 Z1121 82),(R u98 Z1932 98),(R Z3094 u59 59)⟩,⟨⟨(R u15 Z518 15),Z4080,(R u15 Z518 15),(R u15 Z518 15)⟩,(R u18 Z1297 18),(R u34 Z2132 34),Z3500⟩,⟨Z707,Z1440,(R u48 Z2330 48),Z3721⟩,⟨Z935,(R u98 (R Z1745 u66 66) 98),Z2696,Z3880⟩⟩⟩,⟨⟨⟨⟨Z88,Z3911,Z88,Z88⟩,(R u18 Z972 18),Z1792,Z2859⟩,⟨⟨Z399,(R Z4011 u121 121),Z399,Z399⟩,Z1191,(R (R (R Z2010 u71 71) u111 111) u119 119),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63)⟩,⟨⟨(R Z564 u79 79),Z4106,(R Z564 u79 79),(R Z564 u79 79)⟩,Z1349,(R (R Z2196 u47 47) u59 59),Z3582⟩,⟨(R u15 Z783 15),(R Z1526 u62 62),Z2499,Z3763⟩⟩,⟨⟨⟨Z173,(R Z3930 u109 109),Z173,Z173⟩,Z1021,(R u98 Z1836 98),(R Z2908 u119 119)⟩,⟨⟨(R u65 Z434 65),(R Z4031 u121 121),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1222,Z2047,Z3335⟩,⟨⟨Z610,(R Z4126 u109 109),Z610,Z610⟩,Z1400,(R u48 Z2230 48),Z3617⟩,⟨(R (R Z825 u79 79) u112 112),Z1643,Z2598,Z3805⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3950,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u18 Z1087 18),Z1882,(R Z2991 u62 62)⟩,⟨⟨Z489,Z4066,Z489,Z489⟩,Z1245,Z2088,Z3460⟩,⟨⟨(R u15 Z633 15),(R Z4153 u117 117),(R u15 Z633 15),(R u15 Z633 15)⟩,Z1425,(R Z2270 u112 112),Z3683⟩,⟨(R u82 Z906 82),(R u98 (R u65 Z1695 65) 98),Z2656,Z3842⟩⟩,⟨⟨⟨(R u15 (R u7 Z305 7) 15),Z3992,(R u15 (R u7 Z305 7) 15),(R u15 (R u7 Z305 7) 15)⟩,(R u7 Z1132 7),(R u98 Z1942 98),Z3113⟩,⟨⟨(R u15 Z525 15),(R Z4084 u109 109),(R u15 Z525 15),(R u15 Z525 15)⟩,(R u18 Z1305 18),(R u98 Z2148 98),Z3536⟩,⟨Z719,Z1446,(R u48 Z2344 48),Z3726⟩,⟨Z940,Z1754,Z2707,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3898,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z952,Z1768,(R (R Z2726 u55 55) u61 61)⟩,⟨⟨(R u15 (R u7 Z315 7) 15),(R Z3997 u109 109),(R u15 (R u7 Z315 7) 15),(R u15 (R u7 Z315 7) 15)⟩,(R (R Z1176 u71 71) u95 95),Z1955,(R Z3121 u123 123)⟩,⟨⟨Z532,Z4092,Z532,Z532⟩,(R u82 Z1322 82),(R u98 Z2158 98),Z3543⟩,⟨(R u15 Z725 15),(R (R u29 Z1468 29) u31 31),(R u48 Z2446 48),Z3739⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3916,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z985 18),(R u34 Z1800 34),Z2878⟩,⟨⟨(R Z404 u71 71),Z4019,(R Z404 u71 71),(R Z404 u71 71)⟩,Z1202,(R u48 Z2020 48),(R u63 Z3273 63)⟩,⟨⟨Z590,(R Z4111 u121 121),Z590,Z590⟩,Z1375,(R (R Z2217 u111 111) u123 123),Z3591⟩,⟨Z789,(R u126 Z1542 126),Z2541,Z3786⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3936,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u29 Z1038 29),Z1850,Z2922⟩,⟨⟨(R u65 Z446 65),Z4038,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1227,(R Z2063 u112 112),Z3382⟩,⟨⟨Z615,(R Z4131 u109 109),Z615,Z615⟩,Z1406,(R u48 Z2240 48),Z3633⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z1655 u95 95) u128 128),Z2630,Z3813⟩⟩,⟨⟨⟨(R Z244 u71 71),(R Z3956 u117 117),(R Z244 u71 71),(R Z244 u71 71)⟩,(R u82 Z1107 82),(R u34 Z1906 34),Z3071⟩,⟨⟨(R Z506 u66 66),Z4072,(R Z506 u66 66),(R Z506 u66 66)⟩,Z1259,(R (R Z2115 u109 109) u121 121),Z3488⟩,⟨⟨(R (R (R Z668 u79 79) u93 93) u109 109),(R (R Z4159 u117 117) u121 121),(R (R (R Z668 u79 79) u93 93) u109 109),(R (R (R Z668 u79 79) u93 93) u109 109)⟩,Z1430,Z2285,Z3697⟩,⟨(R u82 Z914 82),(R u98 Z1731 98),Z2678,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3903,(R u65 Z27 65),(R u65 Z27 65)⟩,Z963,Z1778,(R Z2778 u62 62)⟩,⟨⟨(R u7 Z323 7),Z4004,(R u7 Z323 7),(R u7 Z323 7)⟩,(R (R (R Z1180 u71 71) u95 95) u119 119),(R u7 Z1965 7),(R u126 (R u125 Z3209 125) 126)⟩,⟨⟨Z546,Z4096,Z546,Z546⟩,(R u82 Z1329 82),Z2172,Z3564⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),(R (R (R u29 Z1473 29) u31 31) u61 61),(R u48 Z2453 48),Z3746⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3922,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1000 82),(R u34 Z1811 34),(R Z2884 u55 55)⟩,⟨⟨(R u1 Z415 1),Z4023,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1212,(R u48 Z2029 48),Z3319⟩,⟨⟨Z597,Z4117,Z597,Z597⟩,(R Z1391 u123 123),(R (R Z2221 u111 111) u123 123),Z3596⟩,⟨(R u48 Z795 48),Z1617,(R u34 (R u18 Z2561 18) 34),Z3792⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3942,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R (R Z1071 u93 93) u117 117),Z1866,(R (R Z2935 u59 59) u61 61)⟩,⟨⟨(R u65 Z452 65),Z4043,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1231,Z2070,Z3422⟩,⟨⟨(R u29 (R u15 Z621 15) 29),(R Z4144 u117 117),(R u29 (R u15 Z621 15) 29),(R u29 (R u15 Z621 15) 29)⟩,Z1413,Z2252,Z3641⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 (R u1 Z1663 1) 34),(R (R Z2645 u119 119) u123 123),Z3826⟩⟩,⟨⟨⟨Z282,Z3981,Z282,Z282⟩,(R u82 Z1115 82),(R u34 Z1917 34),Z3091⟩,⟨⟨(R u15 Z513 15),(R Z4076 u121 121),(R u15 Z513 15),(R u15 Z513 15)⟩,Z1288,(R u34 Z2125 34),Z3495⟩,⟨⟨Z694,(R Z4165 u121 121),Z694,Z694⟩,Z1437,(R (R Z2300 u47 47) u61 61),Z3716⟩,⟨Z924,(R u98 Z1737 98),Z2682,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3907,(R u65 Z31 65),(R u65 Z31 65)⟩,Z969,Z1789,Z2795⟩,⟨⟨Z392,(R Z4008 u117 117),Z392,Z392⟩,Z1187,(R (R Z2006 u71 71) u111 111),(R u126 (R u125 Z3213 125) 126)⟩,⟨⟨Z558,Z4100,Z558,Z558⟩,Z1341,(R (R Z2191 u47 47) u59 59),Z3577⟩,⟨(R u15 Z780 15),(R u29 Z1503 29),(R u48 (R Z2459 u47 47) 48),Z3760⟩⟩,⟨⟨⟨(R Z139 u71 71),Z3927,(R Z139 u71 71),(R Z139 u71 71)⟩,(R u82 Z1010 82),(R u98 Z1827 98),Z2904⟩,⟨⟨(R u1 Z423 1),Z4028,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1216,Z2041,Z3327⟩,⟨⟨Z601,(R Z4121 u121 121),Z601,Z601⟩,Z1395,Z2226,Z3613⟩,⟨Z815,(R Z1629 u31 31),(R u98 (R u82 Z2587 82) 98),Z3799⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3947,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z1077 18),Z1874,Z2969⟩,⟨⟨(R Z483 u2 2),(R Z4047 u121 121),(R Z483 u2 2),(R Z483 u2 2)⟩,Z1239,Z2080,Z3437⟩,⟨⟨(R u29 (R u15 Z630 15) 29),(R Z4148 u121 121),(R u29 (R u15 Z630 15) 29),(R u29 (R u15 Z630 15) 29)⟩,Z1421,Z2259,Z3661⟩,⟨(R u82 Z901 82),(R u98 (R u65 Z1689 65) 98),Z2653,Z3832⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3987,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1126,(R u98 Z1936 98),(R Z3096 u59 59)⟩,⟨⟨(R u15 Z519 15),Z4081,(R u15 Z519 15),(R u15 Z519 15)⟩,(R u18 Z1299 18),(R u34 Z2134 34),Z3505⟩,⟨Z712,Z1441,(R u48 Z2331 48),Z3722⟩,⟨Z936,Z1746,Z2697,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3912,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u18 Z974 18),Z1794,Z2870⟩,⟨⟨(R Z400 u71 71),(R Z4012 u121 121),(R Z400 u71 71),(R Z400 u71 71)⟩,Z1192,Z2011,(R u63 Z3269 63)⟩,⟨⟨Z565,Z4107,Z565,Z565⟩,(R (R Z1363 u31 31) u59 59),Z2198,Z3585⟩,⟨(R u48 (R u15 Z784 15) 48),Z1538,Z2511,Z3764⟩⟩,⟨⟨⟨Z175,Z3932,Z175,Z175⟩,Z1023,(R u98 Z1837 98),(R (R Z2909 u119 119) u128 128)⟩,⟨⟨(R u65 Z437 65),Z4032,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1223,Z2053,Z3337⟩,⟨⟨Z611,(R Z4127 u109 109),Z611,Z611⟩,Z1401,Z2231,Z3618⟩,⟨(R (R Z826 u79 79) u112 112),Z1646,(R (R Z2615 u55 55) u59 59),Z3806⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z3951 u109 109),(R u65 Z227 65),(R u65 Z227 65)⟩,(R u18 Z1088 18),(R Z1901 u117 117),(R u126 Z3003 126)⟩,⟨⟨Z497,Z4067,Z497,Z497⟩,(R u29 Z1247 29),Z2089,Z3462⟩,⟨⟨(R u29 (R u15 Z634 15) 29),Z4154,(R u29 (R u15 Z634 15) 29),(R u29 (R u15 Z634 15) 29)⟩,Z1426,(R Z2271 u112 112),Z3684⟩,⟨(R u82 Z907 82),(R u34 Z1720 34),Z2665,Z3845⟩⟩,⟨⟨⟨(R u15 (R u7 Z308 7) 15),Z3993,(R u15 (R u7 Z308 7) 15),(R u15 (R u7 Z308 7) 15)⟩,(R u7 Z1135 7),(R u98 Z1943 98),Z3117⟩,⟨⟨Z528,Z4088,Z528,Z528⟩,(R u18 Z1306 18),(R u98 Z2151 98),Z3538⟩,⟨Z720,(R u29 Z1452 29),(R Z2354 u62 62),Z3733⟩,⟨Z941,Z1763,Z2719,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3899,(R u65 Z24 65),(R u65 Z24 65)⟩,Z960,Z1769,Z2753⟩,⟨⟨(R u15 (R u7 Z317 7) 15),(R Z3998 u109 109),(R u15 (R u7 Z317 7) 15),(R u15 (R u7 Z317 7) 15)⟩,(R (R Z1177 u95 95) u119 119),Z1958,(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z536,(R Z4093 u117 117),Z536,Z536⟩,(R u82 Z1323 82),(R u98 Z2163 98),Z3546⟩,⟨(R u15 (R u7 Z726 7) 15),(R (R (R u29 Z1469 29) u31 31) u61 61),(R u48 Z2448 48),Z3741⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3918,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z997 82),(R u34 Z1801 34),(R Z2880 u55 55)⟩,⟨⟨Z405,Z4020,Z405,Z405⟩,Z1205,(R u48 Z2025 48),(R u63 (R u48 Z3274 48) 63)⟩,⟨⟨Z593,Z4112,Z593,Z593⟩,(R Z1388 u95 95),(R Z2218 u111 111),Z3593⟩,⟨(R u48 Z790 48),(R u126 Z1545 126),(R u34 (R u18 Z2551 18) 34),Z3787⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z3937 u121 121),(R Z191 u66 66),(R Z191 u66 66)⟩,(R u29 Z1043 29),Z1852,Z2932⟩,⟨⟨(R u65 Z447 65),Z4039,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1228,Z2064,Z3385⟩,⟨⟨Z616,Z4141,Z616,Z616⟩,Z1407,(R u48 Z2241 48),Z3635⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z1656 u95 95) u128 128),(R (R Z2641 u119 119) u123 123),Z3816⟩⟩,⟨⟨⟨Z275,Z3957,Z275,Z275⟩,(R u82 Z1109 82),(R u34 Z1910 34),Z3085⟩,⟨⟨(R Z507 u66 66),Z4073,(R Z507 u66 66),(R Z507 u66 66)⟩,Z1264,Z2117,Z3489⟩,⟨⟨(R (R (R Z670 u79 79) u93 93) u109 109),(R Z4160 u117 117),(R (R (R Z670 u79 79) u93 93) u109 109),(R (R (R Z670 u79 79) u93 93) u109 109)⟩,Z1432,Z2294,Z3703⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1732 98),Z2679,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3904,(R u65 Z28 65),(R u65 Z28 65)⟩,Z964,Z1779,(R Z2779 u62 62)⟩,⟨⟨Z353,Z4005,Z353,Z353⟩,(R (R (R Z1181 u71 71) u95 95) u119 119),(R u7 Z1971 7),(R u126 (R u125 Z3210 125) 126)⟩,⟨⟨Z547,(R Z4097 u121 121),Z547,Z547⟩,(R u82 Z1332 82),Z2174,Z3572⟩,⟨Z777,Z1500,(R u48 (R Z2456 u47 47) 48),Z3747⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3923,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1007 82),(R u34 Z1812 34),Z2897⟩,⟨⟨(R u1 Z417 1),(R Z4024 u109 109),(R u1 Z417 1),(R u1 Z417 1)⟩,Z1213,(R u48 Z2031 48),Z3321⟩,⟨⟨Z598,Z4118,Z598,Z598⟩,(R (R Z1392 u95 95) u123 123),(R (R Z2222 u111 111) u123 123),Z3598⟩,⟨(R u48 Z796 48),Z1618,(R u98 (R u82 Z2577 82) 98),Z3793⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3943,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R (R Z1074 u93 93) u117 117),Z1867,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z455,Z4044,Z455,Z455⟩,Z1234,Z2074,Z3424⟩,⟨⟨(R u15 Z622 15),Z4145,(R u15 Z622 15),(R u15 Z622 15)⟩,Z1415,Z2253,Z3642⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 (R u1 Z1666 1) 34),(R (R Z2646 u119 119) u123 123),Z3829⟩⟩,⟨⟨⟨Z287,Z3982,Z287,Z287⟩,(R u82 Z1119 82),(R u34 Z1918 34),(R Z3092 u59 59)⟩,⟨⟨Z515,Z4077,Z515,Z515⟩,(R u18 Z1290 18),(R u34 Z2128 34),Z3496⟩,⟨Z695,Z1438,(R (R Z2302 u47 47) u61 61),Z3718⟩,⟨Z926,(R u98 Z1739 98),Z2690,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3908 u109 109),(R u65 Z32 65),(R u65 Z32 65)⟩,Z970,Z1790,(R u126 Z2799 126)⟩,⟨⟨Z395,Z4009,Z395,Z395⟩,Z1189,(R (R (R Z2008 u71 71) u111 111) u119 119),(R u126 Z3221 126)⟩,⟨⟨(R Z559 u79 79),Z4103,(R Z559 u79 79),(R Z559 u79 79)⟩,Z1343,(R (R Z2193 u47 47) u59 59),Z3578⟩,⟨(R u48 (R u15 Z781 15) 48),(R u29 Z1506 29),(R u48 (R Z2460 u47 47) 48),Z3761⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3928,(R Z164 u2 2),(R Z164 u2 2)⟩,(R u82 Z1011 82),(R u98 Z1828 98),(R (R Z2906 u119 119) u128 128)⟩,⟨⟨(R u1 Z424 1),(R Z4029 u117 117),(R u1 Z424 1),(R u1 Z424 1)⟩,Z1217,Z2043,Z3328⟩,⟨⟨Z605,Z4122,Z605,Z605⟩,Z1398,(R u48 Z2228 48),Z3614⟩,⟨Z817,(R Z1630 u31 31),Z2594,Z3800⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3948,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u18 Z1081 18),Z1875,Z2981⟩,⟨⟨(R Z484 u2 2),Z4048,(R Z484 u2 2),(R Z484 u2 2)⟩,(R u29 Z1241 29),Z2083,Z3456⟩,⟨⟨(R u15 Z631 15),Z4149,(R u15 Z631 15),(R u15 Z631 15)⟩,Z1423,Z2265,Z3670⟩,⟨(R u82 Z902 82),(R u98 (R u65 Z1692 65) 98),Z2654,Z3835⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3988,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1129,(R u98 Z1937 98),Z3111⟩,⟨⟨Z522,Z4082,Z522,Z522⟩,(R u18 Z1302 18),(R u34 Z2135 34),Z3521⟩,⟨Z714,Z1442,(R u48 Z2333 48),Z3724⟩,⟨Z937,Z1751,Z2699,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3913 u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u18 Z981 18),Z1795,Z2871⟩,⟨⟨(R Z401 u71 71),Z4013,(R Z401 u71 71),(R Z401 u71 71)⟩,Z1197,(R u48 Z2013 48),(R u63 (R u48 Z3270 48) 63)⟩,⟨⟨Z575,Z4108,Z575,Z575⟩,(R (R Z1364 u31 31) u59 59),Z2200,Z3586⟩,⟨(R u15 Z785 15),(R u126 Z1539 126),Z2512,Z3765⟩⟩,⟨⟨⟨Z176,Z3933,Z176,Z176⟩,(R u29 Z1025 29),(R u98 Z1839 98),(R (R Z2910 u119 119) u128 128)⟩,⟨⟨(R u65 Z440 65),Z4035,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1224,Z2056,Z3339⟩,⟨⟨Z612,(R (R Z4128 u109 109) u117 117),Z612,Z612⟩,Z1402,Z2233,Z3619⟩,⟨(R (R Z828 u79 79) u112 112),Z1649,(R (R Z2616 u55 55) u59 59),Z3808⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3953,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z1089 18),(R (R Z1903 u109 109) u117 117),(R u126 Z3004 126)⟩,⟨⟨Z498,Z4068,Z498,Z498⟩,(R u29 Z1248 29),Z2094,Z3463⟩,⟨⟨(R u29 Z637 29),(R Z4155 u121 121),(R u29 Z637 29),(R u29 Z637 29)⟩,Z1427,(R Z2275 u112 112),Z3686⟩,⟨(R u82 Z909 82),(R u34 Z1723 34),Z2670,Z3847⟩⟩,⟨⟨⟨(R u15 (R u7 Z309 7) 15),Z3994,(R u15 (R u7 Z309 7) 15),(R u15 (R u7 Z309 7) 15)⟩,(R u7 Z1141 7),(R u98 Z1944 98),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨(R u15 Z529 15),Z4089,(R u15 Z529 15),(R u15 Z529 15)⟩,Z1311,(R u98 Z2152 98),Z3539⟩,⟨Z721,(R u29 Z1453 29),(R u126 Z2374 126),Z3735⟩,⟨Z948,Z1764,(R (R Z2721 u55 55) u61 61),Z3886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3900,(R u65 Z25 65),(R u65 Z25 65)⟩,Z961,Z1770,Z2756⟩,⟨⟨(R u15 (R u7 Z318 7) 15),Z4002,(R u15 (R u7 Z318 7) 15),(R u15 (R u7 Z318 7) 15)⟩,(R (R Z1178 u71 71) u119 119),Z1959,(R Z3123 u128 128)⟩,⟨⟨Z541,(R Z4094 u117 117),Z541,Z541⟩,(R u82 Z1325 82),Z2166,Z3553⟩,⟨(R u15 (R u7 Z729 7) 15),(R (R (R u29 Z1470 29) u31 31) u61 61),(R u48 Z2449 48),Z3743⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3920,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z998 82),(R u34 Z1802 34),(R Z2881 u55 55)⟩,⟨⟨Z406,Z4021,Z406,Z406⟩,Z1210,(R u48 Z2026 48),Z3317⟩,⟨⟨Z594,(R Z4114 u109 109),Z594,Z594⟩,(R (R Z1389 u95 95) u123 123),(R (R Z2219 u111 111) u123 123),Z3594⟩,⟨(R u48 Z792 48),(R u126 Z1546 126),(R u34 (R u18 Z2557 18) 34),Z3789⟩⟩,⟨⟨⟨Z194,Z3938,Z194,Z194⟩,Z1046,Z1854,(R (R Z2933 u59 59) u61 61)⟩,⟨⟨(R u65 Z449 65),(R Z4040 u109 109),(R u65 Z449 65),(R u65 Z449 65)⟩,Z1229,Z2065,Z3415⟩,⟨⟨Z617,Z4142,Z617,Z617⟩,Z1411,(R u48 Z2242 48),Z3637⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R Z1657 u95 95) u128 128),(R (R Z2642 u119 119) u123 123),Z3817⟩⟩,⟨⟨⟨Z277,(R Z3958 u121 121),Z277,Z277⟩,(R u82 Z1113 82),(R u34 Z1911 34),Z3086⟩,⟨⟨(R Z509 u66 66),(R Z4074 u117 117),(R Z509 u66 66),(R Z509 u66 66)⟩,(R (R Z1286 u93 93) u121 121),(R u34 Z2119 34),Z3491⟩,⟨⟨Z671,(R Z4162 u121 121),Z671,Z671⟩,Z1433,(R (R Z2297 u47 47) u61 61),Z3704⟩,⟨Z917,(R u98 Z1735 98),Z2680,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3905,(R u65 Z29 65),(R u65 Z29 65)⟩,Z966,Z1780,(R u126 Z2793 126)⟩,⟨⟨(R u7 Z363 7),Z4006,(R u7 Z363 7),(R u7 Z363 7)⟩,Z1182,(R (R Z1979 u47 47) u55 55),(R u126 (R u125 Z3211 125) 126)⟩,⟨⟨Z548,(R Z4098 u121 121),Z548,Z548⟩,(R u82 Z1334 82),Z2179,Z3574⟩,⟨(R u15 Z778 15),(R u29 Z1501 29),(R u48 (R Z2457 u47 47) 48),Z3756⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3925,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1008 82),(R u34 Z1813 34),Z2898⟩,⟨⟨(R u1 Z420 1),Z4026,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1214,Z2034,Z3323⟩,⟨⟨Z599,(R Z4119 u117 117),Z599,Z599⟩,(R (R Z1393 u95 95) u123 123),Z2223,Z3602⟩,⟨(R u48 Z797 48),Z1620,(R u98 (R u82 Z2583 82) 98),Z3794⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3944,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R (R Z1075 u93 93) u117 117),Z1868,Z2965⟩,⟨⟨Z459,(R Z4045 u117 117),Z459,Z459⟩,Z1235,Z2076,Z3427⟩,⟨⟨(R u29 Z624 29),Z4146,(R u29 Z624 29),(R u29 Z624 29)⟩,Z1418,Z2257,Z3644⟩,⟨(R u18 Z891 18),(R u34 (R u1 Z1668 1) 34),Z2647,Z3830⟩⟩,⟨⟨⟨Z288,Z3983,Z288,Z288⟩,(R u82 Z1120 82),(R u34 Z1922 34),(R Z3093 u59 59)⟩,⟨⟨(R u15 Z517 15),Z4079,(R u15 Z517 15),(R u15 Z517 15)⟩,(R u18 Z1293 18),(R u34 Z2131 34),Z3498⟩,⟨Z703,Z1439,Z2329,Z3719⟩,⟨Z934,(R u98 Z1742 98),Z2691,Z3875⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3910,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u18 Z971 18),Z1791,(R Z2802 u117 117)⟩,⟨⟨Z398,Z4010,Z398,Z398⟩,Z1190,(R (R (R Z2009 u71 71) u111 111) u119 119),(R (R u126 Z3229 126) u128 128)⟩,⟨⟨(R Z560 u79 79),(R Z4104 u109 109),(R Z560 u79 79),(R Z560 u79 79)⟩,Z1344,(R (R Z2195 u47 47) u59 59),Z3579⟩,⟨(R u15 Z782 15),(R u29 Z1508 29),Z2488,Z3762⟩⟩,⟨⟨⟨Z172,Z3929,Z172,Z172⟩,(R u82 Z1012 82),(R u98 Z1829 98),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨(R u1 Z426 1),Z4030,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1218,Z2044,Z3333⟩,⟨⟨Z606,(R Z4125 u109 109),Z606,Z606⟩,Z1399,(R u48 Z2229 48),Z3616⟩,⟨Z820,(R Z1631 u31 31),Z2597,Z3803⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3949,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u18 Z1083 18),Z1877,(R Z2990 u62 62)⟩,⟨⟨Z486,Z4065,Z486,Z486⟩,(R u29 Z1242 29),Z2086,Z3458⟩,⟨⟨(R u29 (R u15 Z632 15) 29),Z4150,(R u29 (R u15 Z632 15) 29),(R u29 (R u15 Z632 15) 29)⟩,Z1424,Z2269,Z3682⟩,⟨(R u82 Z903 82),(R u98 (R u65 Z1694 65) 98),Z2655,Z3837⟩⟩,⟨⟨⟨(R u15 (R u7 Z302 7) 15),Z3991,(R u15 (R u7 Z302 7) 15),(R u15 (R u7 Z302 7) 15)⟩,Z1130,(R u98 Z1938 98),Z3112⟩,⟨⟨(R u15 Z524 15),(R Z4083 u109 109),(R u15 Z524 15),(R u15 Z524 15)⟩,(R u18 Z1303 18),(R u98 Z2145 98),Z3524⟩,⟨Z718,Z1444,(R u48 Z2342 48),Z3725⟩,⟨Z938,Z1752,Z2706,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3914,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u18 Z982 18),Z1796,Z2872⟩,⟨⟨(R Z402 u71 71),Z4014,(R Z402 u71 71),(R Z402 u71 71)⟩,Z1199,(R u48 Z2016 48),(R u63 Z3271 63)⟩,⟨⟨Z581,(R Z4109 u117 117),Z581,Z581⟩,(R (R Z1366 u31 31) u59 59),Z2205,Z3587⟩,⟨(R u48 (R u15 Z786 15) 48),Z1540,Z2513,Z3773⟩⟩,⟨⟨⟨Z184,Z3934,Z184,Z184⟩,(R u29 Z1032 29),(R u98 Z1840 98),(R Z2911 u128 128)⟩,⟨⟨(R u65 Z441 65),Z4036,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1225,(R Z2058 u112 112),Z3341⟩,⟨⟨Z613,(R Z4129 u109 109),Z613,Z613⟩,Z1403,(R u48 Z2235 48),Z3620⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z1653 u95 95),(R (R Z2619 u55 55) u59 59),Z3809⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3954,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z1094 18),(R (R Z1904 u109 109) u117 117),(R u126 Z3010 126)⟩,⟨⟨Z501,(R Z4069 u109 109),Z501,Z501⟩,Z1251,(R (R Z2111 u109 109) u121 121),Z3465⟩,⟨⟨(R u29 Z638 29),Z4156,(R u29 Z638 29),(R u29 Z638 29)⟩,Z1428,Z2281,Z3689⟩,⟨(R u82 Z910 82),(R u34 (R Z1729 u2 2) 34),Z2671,Z3848⟩⟩,⟨⟨⟨(R u7 Z310 7),Z3995,(R u7 Z310 7),(R u7 Z310 7)⟩,(R (R Z1151 u31 31) u55 55),(R u98 Z1948 98),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R u15 Z530 15),Z4090,(R u15 Z530 15),(R u15 Z530 15)⟩,(R u82 Z1316 82),(R u98 Z2154 98),Z3540⟩,⟨Z722,(R u29 Z1455 29),(R u126 Z2375 126),Z3737⟩,⟨Z950,Z1765,(R (R Z2722 u55 55) u61 61),Z3895⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
