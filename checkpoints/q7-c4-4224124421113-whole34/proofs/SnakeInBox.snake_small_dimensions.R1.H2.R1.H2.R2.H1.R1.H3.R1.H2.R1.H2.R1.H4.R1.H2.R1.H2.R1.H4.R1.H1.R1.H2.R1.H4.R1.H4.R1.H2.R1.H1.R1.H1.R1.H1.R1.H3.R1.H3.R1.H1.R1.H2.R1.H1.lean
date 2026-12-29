import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s2568064 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 132503030849709) (lf 5973385241) (lf 3539291)) (node (lf 945853788350218387) (lf 101717107974297) (lf 1892455) (lf 128653061865496)) (node (lf 990895282853224588) (lf 1646665) (lf 132506990739664) (lf 1884262)) (node (lf 32438747504683) (lf 7583965263) (lf 3383707) (lf 32438747504683))) (node (node (lf 84122371432583) (lf 32439284424723) (lf 14765744338) (lf 3359083)) (node (lf 47832447049751) (lf 12617998514) (lf 62129454243881) (lf 117658348077086)) (node (lf 2214830097) (lf 50033081294923) (lf 16309313747) (lf 2214830097)) (node (lf 129205167055019) (lf 1080978823225868432) (lf 3162407) (lf 129205167055019))) (node (node (lf 918828891648401546) (lf 4094074931) (lf 139103053766869) (lf 3342709)) (node (lf 7896026205551489900690) (lf 139100906021045) (lf 129758144512170) (lf 128655075131446)) (node (lf 12081004712) (lf 981897982156300426) (lf 1892567) (lf 12081004712)) (node (lf 11611234445) (lf 1089990970954113170) (lf 3391803) (lf 11611234445))) (node (node (lf 1187857) (lf 31339772796951) (lf 6376054815) (lf 86871082516496)) (node (lf 32437673615379) (lf 1745101) (lf 139104127639757) (lf 133054732320846)) (node (lf 1035927981128999046) (lf 15906513101) (lf 1139544861982818492) (lf 1035927981128999046)) (node (lf 96768768688294) (lf 1761367) (lf 3162439) (lf 96768768688294)))) (node (node (node (lf 9799024774) (lf 132503030833297) (lf 1794139) (lf 3375457)) (node (lf 117108525703317) (lf 1531963) (lf 1612345848116068390) (lf 86871887822876)) (node (lf 10738720918) (lf 5973352521) (lf 1085497268139327664) (lf 1982578)) (node (lf 58827831894059) (lf 5436448785) (lf 3244315) (lf 58827831894059))) (node (node (lf 900812294115631238) (lf 11289920813158069854226) (lf 6241869909) (lf 3244397)) (node (lf 118207768879251) (lf 4094124085) (lf 132506789404841) (lf 131951999451166)) (node (lf 88521357631641) (lf 58829174300683) (lf 68727329415221) (lf 88521357631641)) (node (lf 1053937981860438154) (lf 63228026216531) (lf 3457327) (lf 1053937981860438154))) (node (node (lf 3154370577) (lf 7852204085) (lf 139103053766813) (lf 3219847)) (node (lf 1253401) (lf 139100905906333) (lf 68727060930667) (lf 113262180548666)) (node (lf 30239724199943) (lf 5436448843) (lf 2072701) (lf 30239724199943)) (node (lf 15906250925) (lf 7852433491) (lf 3350935) (lf 15906250925))) (node (node (lf 936845489248239752) (lf 1396146124410372118) (lf 1585318752055656528) (lf 126453501706256)) (node (lf 50031738740763) (lf 56630687899719) (lf 1080994218401956012) (lf 126458199326806)) (node (lf 7046766631) (lf 5436465227) (lf 3187075) (lf 7046766631)) (node (lf 1450033) (lf 12617996333166656897046) (lf 3244363) (lf 1450033)))) (node (node (node (lf 581639) (lf 1080961229026328720) (lf 50033349713947) (lf 3162467)) (node (lf 30238650343447) (lf 11584825526706189451290) (lf 15638257831) (lf 117658213859356)) (node (lf 1302678) (lf 15638012103) (lf 1666395641519816786) (lf 1302678)) (node (lf 10994736874783114616842) (lf 132505178595533) (lf 3490079) (lf 10994736874783114616842))) (node (node (lf 614411) (lf 133603213615283) (lf 68725718605909) (lf 3375473)) (node (lf 100615582834823) (lf 68723570860077) (lf 1925227) (lf 117659421818926)) (node (lf 88521290514584) (lf 12175328519691929477130) (lf 139104664576181) (lf 88521290514584)) (node (lf 4094009387) (lf 12470512453668838203410) (lf 3277107) (lf 4094009387))) (node (node (lf 5301854219) (lf 12148170901) (lf 1135028616360984732) (lf 3359103)) (node (lf 7969822190145161576596) (lf 3825606689) (lf 68727060930637) (lf 131953878499386)) (node (lf 10847144912192706764806) (lf 7315529805) (lf 1711436585662906428) (lf 10847144912192706764806)) (node (lf 1433647) (lf 14564368595) (lf 3506497) (lf 1433647))) (node (node (lf 1812127763) (lf 828762948696850582) (lf 1859683) (lf 1179664)) (node (lf 85232590957988797898440714) (lf 12027736546106405347334) (lf 62129722695729) (lf 1753174)) (node (lf 11879653543) (lf 114912858300615) (lf 3293443) (lf 11879653543)) (node (lf 7583703087) (lf 118211661586583) (lf 3342675) (lf 7583703087)))) (node (node (node (lf 11208417415) (lf 32439284441139) (lf 12765570287405265141786) (lf 3178857)) (node (lf 47830836371475) (lf 1414162721943142426) (lf 15503777959) (lf 1277980)) (node (lf 2214846489) (lf 15638143177) (lf 16443662563) (lf 2214846489)) (node (lf 129204361732267) (lf 132505178595473) (lf 3227941) (lf 129204361732267))) (node (node (lf 13624500363) (lf 133603213598867) (lf 8389369933) (lf 3391859)) (node (lf 118209782145171) (lf 8389107757) (lf 1630361895557480490) (lf 113261912113206)) (node (lf 160532187676712) (lf 129207314800843) (lf 138554908508340) (lf 160532187676712)) (node (lf 7315267629) (lf 120410953375891) (lf 3424567) (lf 7315267629))) (node (node (lf 5301985287) (lf 12685058197) (lf 778271) (lf 3473791)) (node (lf 17044376608787) (lf 630857) (lf 13429788193594314162220) (lf 119860592590926)) (node (lf 127004935774343) (lf 14832738507) (lf 139104597410012) (lf 127004935774343)) (node (lf 3154468903) (lf 14832836821) (lf 3195205) (lf 3154468903))) (node (node (lf 12013707411) (lf 3825655833) (lf 133606435250403) (lf 113259898847256)) (node (lf 85837127663781805736280076) (lf 127008023109831) (lf 1657386792259289136) (lf 1785946)) (node (lf 15637815465) (lf 13893189830) (lf 3449251) (lf 15637815465)) (node (lf 7583703081) (lf 1777753) (lf 3539287) (lf 7583703081))))) (node (node (node (node (lf 1138823) (lf 97318524493969) (lf 5973286937) (lf 3244381)) (node (lf 86321931657363) (lf 101717107875993) (lf 56631493189671) (lf 131951596797976)) (node (lf 1302559) (lf 5436416071) (lf 132506990739632) (lf 1917034)) (node (lf 58827026571307) (lf 5436465169) (lf 3162383) (lf 58827026571307))) (node (node (lf 92919001325703) (lf 63225878470707) (lf 14765744330) (lf 3391851)) (node (lf 47832446984199) (lf 12617998506) (lf 1621353597059530792) (lf 119857371365406)) (node (lf 270365) (lf 58829174317131) (lf 16309182643) (lf 270365)) (node (lf 129204361715851) (lf 1728595) (lf 3162411) (lf 129204361715851))) (node (node (lf 918828892453707914) (lf 7852171315) (lf 121510733455517) (lf 3252619)) (node (lf 7896026202252887867526) (lf 139100906021037) (lf 129758144315562) (lf 131953610063926)) (node (lf 1368103) (lf 1053955576194228362) (lf 1892535) (lf 1368103)) (node (lf 15906218155) (lf 1744981) (lf 3506491) (lf 15906218155))) (node (node (lf 114910844690577) (lf 1396146674501828646) (lf 6375989279) (lf 100065222246416)) (node (lf 50029859659795) (lf 14228750536) (lf 139104396091597) (lf 1687630)) (node (lf 1384489) (lf 15906611405) (lf 1139544861982818492) (lf 1384489)) (node (lf 11812593834) (lf 48934106587159) (lf 3293511) (lf 11812593834)))) (node (node (node (lf 1105927) (lf 132503030800529) (lf 51133398278219) (lf 3490145)) (node (lf 1237015) (lf 33539064487979) (lf 1612345298024710182) (lf 100066027552796)) (node (lf 10738720918) (lf 7047094345) (lf 1990771) (lf 2064508)) (node (lf 58827026554891) (lf 7583965257) (lf 3490077) (lf 58827026554891))) (node (node (lf 1138699) (lf 11289920815357093109778) (lf 6241869901) (lf 3309933)) (node (lf 87421443301511) (lf 4094124077) (lf 132506789159081) (lf 133051511095326)) (node (lf 88521357631633) (lf 58829979607051) (lf 1675403390463148084) (lf 88521357631633)) (node (lf 1053944578930204810) (lf 50033618214931) (lf 3522863) (lf 1053944578930204810))) (node (node (lf 5301854225) (lf 7852236853) (lf 139103053717661) (lf 3375485)) (node (lf 48932092846103) (lf 1135011022027194524) (lf 62129722712141) (lf 117660227125306)) (node (lf 56628540203047) (lf 6241755211) (lf 68727329366077) (lf 56628540203047)) (node (lf 12684992653) (lf 6241853525) (lf 3375425) (lf 12684992653))) (node (node (lf 936845490254913676) (lf 12282388647) (lf 1585318752055656480) (lf 128652524994576)) (node (lf 50031738707987) (lf 56630687948871) (lf 1135037413930401964) (lf 128657222615126)) (node (lf 3825606697) (lf 5436465223) (lf 3195139) (lf 3825606697)) (node (lf 3288719405) (lf 12617996333166656798742) (lf 3342667) (lf 3288719405)))) (node (node (node (lf 2617434119) (lf 1080961229026295952) (lf 12765570287955625001034) (lf 3342691)) (node (lf 47830836387863) (lf 1414163272303001642) (lf 128108608413863) (lf 119857237147676)) (node (lf 1318945) (lf 13490512009) (lf 1666395641519816754) (lf 1318945)) (node (lf 10994736881380184383498) (lf 114912858316945) (lf 3522847) (lf 10994736881380184383498))) (node (node (lf 2885902347) (lf 102816619585683) (lf 68725718605901) (lf 3457393)) (node (lf 118207768879239) (lf 68723570860061) (lf 1630362445917470794) (lf 131953073193006)) (node (lf 88521290514576) (lf 120410416455883) (lf 139104664330421) (lf 88521290514576)) (node (lf 7315234859) (lf 120410953392339) (lf 3309875) (lf 7315234859))) (node (node (lf 5301985291) (lf 16443154611) (lf 778331) (lf 3383707)) (node (lf 7969822186296669536392) (lf 175925887434784) (lf 68727060930605) (lf 1523770)) (node (lf 100617059377319) (lf 5436448781) (lf 1711436585126035516) (lf 100617059377319)) (node (lf 26941189349415) (lf 14832804051) (lf 3522881) (lf 26941189349415))) (node (node (lf 5570224147) (lf 1515577) (lf 63229100089443) (lf 138548129792016)) (node (lf 1286173) (lf 118211393167559) (lf 1657386792527921232) (lf 138552827412566)) (node (lf 15637749927) (lf 114363102478534) (lf 3326211) (lf 15637749927)) (node (lf 3288702993) (lf 14430134423) (lf 3359063) (lf 3288702993)))) (node (node (node (lf 13355901063) (lf 63225610018867) (lf 121510733439179) (lf 3211625)) (node (lf 47832446984211) (lf 103916399648939) (lf 1044962122311188646) (lf 138548935098396)) (node (lf 2214846481) (lf 14564270217) (lf 16443662547) (lf 2214846481)) (node (lf 102815948431499) (lf 132505178579089) (lf 3260709) (lf 102815948431499))) (node (node (lf 111062084059275) (lf 1089971177462849682) (lf 6241755165) (lf 3424627)) (node (lf 100615985488007) (lf 8389107741) (lf 130307900137643) (lf 117659958689846)) (node (lf 1417385) (lf 120410416439435) (lf 1990887) (lf 1417385)) (node (lf 7315365933) (lf 133605361344659) (lf 3522871) (lf 7315365933))) (node (node (lf 5301985311) (lf 16443220149) (lf 6376087639) (lf 3506559)) (node (lf 32437673631771) (lf 178126521466952) (lf 139104396091627) (lf 126457662455886)) (node (lf 100617059360903) (lf 15906480331) (lf 139104597409980) (lf 100617059360903)) (node (lf 1360113478899417126) (lf 16443449557) (lf 3227973) (lf 1360113478899417126))) (node (node (lf 12013723795) (lf 3825639449) (lf 15705358563) (lf 117657945423896)) (node (lf 121508719763613) (lf 118211393151111) (lf 132507057856721) (lf 138553095848026)) (node (lf 15637881001) (lf 1712209) (lf 3482023) (lf 15637881001)) (node (lf 7583703057) (lf 5973401685) (lf 3211609) (lf 7583703057))))) (node (node (node (node (lf 1204359) (lf 132503030849705) (lf 12691760790363645214744) (lf 3342685)) (node (lf 117108257235091) (lf 101717040857256) (lf 1612345848116297798) (lf 1245208)) (node (lf 2080595991) (lf 5973286983) (lf 132506990543024) (lf 1966192)) (node (lf 58827831877675) (lf 62127843434513) (lf 3211535) (lf 58827831877675))) (node (node (lf 92919001391241) (lf 63225610002451) (lf 14698561738) (lf 3457387)) (node (lf 87421443301523) (lf 12550815914) (lf 1621357445551554600) (lf 126454441230366)) (node (lf 270361) (lf 58829979639883) (lf 1099011914909499570) (lf 270361)) (node (lf 129205167022219) (lf 63227757764691) (lf 3244331) (lf 129205167022219))) (node (node (lf 3154255883) (lf 4094107701) (lf 139103053766861) (lf 3449251)) (node (lf 7896026205551489900678) (lf 139100906021021) (lf 129207784521898) (lf 1490998)) (node (lf 30239724216359) (lf 1053962173263995018) (lf 1761463) (lf 30239724216359)) (node (lf 12685025453) (lf 5973385299) (lf 3522875) (lf 12685025453))) (node (node (lf 792721505079361672) (lf 1396146674501828630) (lf 6241853521) (lf 117657408552976)) (node (lf 32437673615371) (lf 1630279) (lf 139104396091565) (lf 138552290541646)) (node (lf 3288670247) (lf 15906480269) (lf 3129438) (lf 3288670247)) (node (lf 11812593830) (lf 48934106488855) (lf 3342663) (lf 11812593830)))) (node (node (node (lf 188423) (lf 797232803100295312) (lf 51133398278171) (lf 3514795)) (node (lf 17044108140563) (lf 33539064487963) (lf 15638257891) (lf 102265050841116)) (node (lf 1310879) (lf 7047159881) (lf 64329148555315) (lf 1310879)) (node (lf 58827831861259) (lf 5436416017) (lf 3408159) (lf 58827831861259))) (node (node (lf 221195) (lf 102816619602099) (lf 8389369947) (lf 3342701)) (node (lf 100615985504407) (lf 4094124061) (lf 128108541313192) (lf 1294366)) (node (lf 88521357598865) (lf 12175256455500821782538) (lf 1675407238955171892) (lf 88521357598865)) (node (lf 1417261) (lf 63227757748243) (lf 3211569) (lf 1417261))) (node (node (lf 5301985297) (lf 12416622771) (lf 139103053652125) (lf 3391869)) (node (lf 6789122479188201341064) (lf 4094107697) (lf 62129722712109) (lf 119859250413626)) (node (lf 56628003266567) (lf 7315497035) (lf 1711436585663037532) (lf 56628003266567)) (node (lf 15906349229) (lf 7852466261) (lf 3408193) (lf 15906349229))) (node (node (lf 936845490254913672) (lf 12282388631) (lf 1585318752055590944) (lf 131951059927056)) (node (lf 50031738707979) (lf 47834057990151) (lf 1135039063399170220) (lf 131955757547606)) (node (lf 7046832169) (lf 5302214727) (lf 3227907) (lf 7046832169)) (node (lf 3288719401) (lf 12617996332616565440534) (lf 3457359) (lf 3288719401)))) (node (node (node (lf 4764917767) (lf 1080961228892078224) (lf 12765570287955625000986) (lf 3424615)) (node (lf 47832447000599) (lf 1414163272303001626) (lf 15504007367) (lf 128653330300956)) (node (lf 2214846493) (lf 14564335817) (lf 1666395641519685682) (lf 2214846493)) (node (lf 102816082665643) (lf 132505178595529) (lf 3178789) (lf 102816082665643))) (node (node (lf 11476770955) (lf 133603213631667) (lf 8389369941) (lf 3482023)) (node (lf 100615985488019) (lf 4094074909) (lf 1630362445917470762) (lf 1425454)) (node (lf 88521156264080) (lf 129206509478091) (lf 138554908754100) (lf 88521156264080)) (node (lf 4094042157) (lf 133605361361107) (lf 3359031) (lf 4094042157))) (node (node (lf 3154370567) (lf 12685090997) (lf 778327) (lf 3408255)) (node (lf 7969822190145161576584) (lf 175925887369248) (lf 13429734148749316948012) (lf 138550948364346)) (node (lf 96218610196615) (lf 7315628109) (lf 139104664395965) (lf 96218610196615)) (node (lf 3288719403) (lf 16443416787) (lf 3547567) (lf 3288719403))) (node (node (lf 3422773267) (lf 3825655861) (lf 194620672491619) (lf 86871619387416)) (node (lf 51131384569883) (lf 113812943986823) (lf 1657386792527921200) (lf 126458467762266)) (node (lf 12416589993) (lf 13960339658) (lf 3350935) (lf 12416589993)) (node (lf 7583703085) (lf 14430036119) (lf 3424599) (lf 7583703085)))) (node (node (node (lf 13356032135) (lf 63225878454323) (lf 120960977617098) (lf 3309929)) (node (lf 30238650327047) (lf 103366643826858) (lf 1908841) (lf 100066161770526)) (node (lf 2214846481) (lf 15638012041) (lf 16443662515) (lf 2214846481)) (node (lf 129205167038635) (lf 132505178546321) (lf 3309861) (lf 129205167038635))) (node (node (lf 86321394720907) (lf 1482805) (lf 8389369885) (lf 3277173)) (node (lf 118208171532423) (lf 95509714816837451367415836) (lf 129207851638955) (lf 119858981978166)) (node (lf 1482921) (lf 129206509461643) (lf 1990871) (lf 1482921)) (node (lf 11879686315) (lf 981902380739747986) (lf 3211577) (lf 11879686315))) (node (node (lf 9961593097067841011718) (lf 1499191) (lf 6376087631) (lf 3539327)) (node (lf 50029859676187) (lf 1679561) (lf 132507057873101) (lf 128656685744206)) (node (lf 127005875364007) (lf 13758980237) (lf 139104597278908) (lf 127005875364007)) (node (lf 97318524510375) (lf 14564368533) (lf 3293509) (lf 97318524510375))) (node (node (lf 14161207443) (lf 3825541145) (lf 16242229475) (lf 119856968712216)) (node (lf 990879889489035404) (lf 127007486173319) (lf 132507057660081) (lf 131956831289446)) (node (lf 15637749897) (lf 5436465229) (lf 3514795) (lf 15637749897)) (node (lf 91882494582086001678942224) (lf 5973401673) (lf 3391835) (lf 91882494582086001678942224))))) (node (node (node (node (lf 1204363) (lf 132503030849681) (lf 119311374647496) (lf 3318163)) (node (lf 99516339626131) (lf 101716906541208) (lf 1612345848116297766) (lf 138548666662936)) (node (lf 10551960966121102983190) (lf 7047028807) (lf 132506722107568) (lf 138554572243056)) (node (lf 32438747488267) (lf 7583965261) (lf 3244303) (lf 32438747488267))) (node (node (lf 110511187435657) (lf 11289668611578937106450) (lf 1810525) (lf 3178861)) (node (lf 100615582834835) (lf 1548349) (lf 132506789404873) (lf 128653464518686)) (node (lf 270353) (lf 50033081278475) (lf 2007157) (lf 270353)) (node (lf 837765199746654346) (lf 63227623530515) (lf 3309867) (lf 837765199746654346))) (node (node (lf 2080514055) (lf 3825639445) (lf 121510733389981) (lf 3187075)) (node (lf 7896026205551422750854) (lf 139100905971869) (lf 1941613) (lf 138550679928886)) (node (lf 56628003282983) (lf 1679437) (lf 133056343752886) (lf 56628003282983)) (node (lf 11879686285) (lf 6241820755) (lf 3277117) (lf 11879686285))) (node (node (lf 936836693155217544) (lf 1396146674501730326) (lf 5973352481) (lf 119856431841296)) (node (lf 50029859659787) (lf 47834058006599) (lf 1135039063399416012) (lf 119861129461846)) (node (lf 3825541159) (lf 1695823) (lf 3162371) (lf 3825541159)) (node (lf 11745444006) (lf 12617996333166656897094) (lf 3162443) (lf 11745444006)))) (node (node (node (lf 319495) (lf 1080961229026328744) (lf 51133398212635) (lf 3539297)) (node (lf 17044108140551) (lf 33539064422427) (lf 15638257863) (lf 113260167282716)) (node (lf 10738720918) (lf 14027399367) (lf 64329148424243) (lf 10738720918)) (node (lf 10994520702001000833034) (lf 7583965201) (lf 3440927) (lf 10994520702001000833034))) (node (node (lf 352267) (lf 102816485367955) (lf 6241869853) (lf 3285391)) (node (lf 118208171548823) (lf 8389107771) (lf 131957033337000) (lf 138549069316126)) (node (lf 88521223381137) (lf 12175328513094859710474) (lf 139104664576213) (lf 88521223381137)) (node (lf 3288703019) (lf 63228026183699) (lf 3162419) (lf 3288703019))) (node (node (lf 3154370571) (lf 12685058227) (lf 995415378645057692) (lf 3416479)) (node (lf 7969714099905612644488) (lf 4094107681) (lf 68726792478765) (lf 128655343566906)) (node (lf 10847144907794660253702) (lf 6241787981) (lf 1711436585663037500) (lf 10847144907794660253702)) (node (lf 15906218125) (lf 5973385237) (lf 3473729) (lf 15906218125))) (node (node (lf 1204243) (lf 12282290327) (lf 1585318751787155488) (lf 133050571571216)) (node (lf 85232590831888008332066826) (lf 56630687883271) (lf 1974385) (lf 133055269191766)) (node (lf 7046897705) (lf 12322848423588720623686) (lf 3260675) (lf 7046897705)) (node (lf 3288719377) (lf 14430134471) (lf 3490127) (lf 3288719377)))) (node (node (node (lf 13355786375) (lf 1466419) (lf 12765570287955624935450) (lf 3457383)) (node (lf 30238650327059) (lf 1414163272302936090) (lf 15504007335) (lf 131951865233436)) (node (lf 2214846493) (lf 15638077641) (lf 1666395090623021106) (lf 2214846493)) (node (lf 96218878664843) (lf 114912858284177) (lf 3195173) (lf 96218878664843))) (node (node (lf 13624254603) (lf 133602945163411) (lf 6241820701) (lf 3506545)) (node (lf 118208171532435) (lf 8389107765) (lf 1630362445917274154) (lf 102266795671606)) (node (lf 368681) (lf 129207314784459) (lf 134706416484532) (lf 368681)) (node (lf 3288702989) (lf 133605361377491) (lf 3408183) (lf 3288702989))) (node (node (lf 5301854215) (lf 16443187381) (lf 778319) (lf 3441023)) (node (lf 7969822190145161560200) (lf 175925618933792) (lf 13429788191944845393964) (lf 117661569302606)) (node (lf 127005338443943) (lf 14027432139) (lf 139104127525053) (lf 127005338443943)) (node (lf 3288719399) (lf 14295916693) (lf 3178821) (lf 3288719399))) (node (node (lf 5570256915) (lf 3825655849) (lf 194621209395299) (lf 100065759117336)) (node (lf 85837127663781805736280084) (lf 127007083520135) (lf 1657386792527724592) (lf 133055537627226)) (node (lf 11879653513) (lf 13960339654) (lf 3416479) (lf 11879653513)) (node (lf 3288670225) (lf 972895731106496662) (lf 3490135) (lf 3288670225)))) (node (node (node (lf 891803995751907463) (lf 63225475784723) (lf 120960977617098) (lf 3342697)) (node (lf 47830836371463) (lf 103366643826858) (lf 62129454243913) (lf 113260301500446)) (node (lf 270367) (lf 1663051) (lf 134706483585203) (lf 270367)) (node (lf 102816082649227) (lf 941365585509941392) (lf 3326245) (lf 102816082649227))) (node (node (lf 95118293082253) (lf 3825639475) (lf 105181121517887267174711324) (lf 3309941)) (node (lf 118209782210711) (lf 103916399665309) (lf 129758144512202) (lf 126456051843126)) (node (lf 1482925) (lf 129207314768011) (lf 1990839) (lf 1482925)) (node (lf 12684992683) (lf 1089988771796639890) (lf 3359035) (lf 12684992683))) (node (node (lf 9961593105863934033926) (lf 31339772796967) (lf 6376087583) (lf 85771570872336)) (node (lf 50031738724379) (lf 1745097) (lf 132507057873069) (lf 131955220676686)) (node (lf 127005338427527) (lf 14832771277) (lf 139104060407996) (lf 127005338427527)) (node (lf 96768768688294) (lf 16443482325) (lf 3342661) (lf 96768768688294))) (node (node (lf 14161436819) (lf 11511025036863824265240) (lf 16242262243) (lf 126454038577176)) (node (lf 990895282853224596) (lf 1035945575462789254) (lf 132506789224625) (lf 133056342933606)) (node (lf 1400875) (lf 5436465225) (lf 3547567) (lf 1400875)) (node (lf 97318524526737) (lf 5973401625) (lf 3490139) (lf 97318524526737))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xe04386c45706dd 0x1c4618a82e28e1f 0x1c4e1bc830f06e9 0x41a38ac6530b95) (w 0x114c08f871781d2 0x1c6637c86ad0da6 0x11ba2e9c57f0ba5 0x159238dc11f08b2)) (q (w 0x194238ec5810ca2 0x1c7e2b286090ca6 0x194c2df472188de 0x181c2ce47238c12) (w 0xb6c392c1390bba 0x185e2bd86168e4f 0xce420e47298916 0x1cb61ab83768e57))) (q (q (w 0x1cbe32886530c61 0x1cc61c9839705c5 0x18a2399c57f0b25 0xb6c26b85db0c86) (w 0x1cde0d081e68e6b 0xdda39cc14b03b5 0x7c416b473b86f6 0x1cfe32d85648e7b)) (q (w 0x1d062b2857f0cb9 0xb941bb45938b26 0x1d16055810e8e87 0x1d1e22984550dcd) (w 0x1a8a3a4c33b06f1 0x223a5c45308b2 0x191c2d7474d8472 0x8a609c82290b2a)))) (q (q (q (w 0x78a2d7c0bf0221 0x136c280474f8402 0x1d4e26d84be8ea3 0x3323aac2c50541) (w 0x183430547578506 0x11b42e8c5d10eb3 0x17b631a85ec8eb7 0x16e22f7c60d0bdd)) (q (w 0x15f42e145798af2 0x1d7632785c08b73 0xb522dcc5b90bfd 0x195c2b2475b8eb6) (w 0x1d063a085ba8caf 0x11143afc3330845 0x16a62bd85a88ec3 0x17d23b1c4530df5))) (q (q (w 0x163e2c785f58c8a 0x16aa2f9c6530be5 0x111417145ab8afe 0x15f62be85908ca7) (w 0x4e42de86490b2d 0x16f62eb82da8b23 0x15d609c85750b3d 0x91e16d82470e49)) (q (w 0x42a2cfc07d0841 0x11543654725814a 0x1d9e23c84c08ecb 0xdda3b4c64f0bf9) (w 0x5740f3476b85e6 0xabc156869a8edb 0xb5438a86508edf 0x1c5615d86518aca))))) (q (q (q (q (w 0x1a8213fc59104fd 0x78a2c8c45508b2 0xc5c2564771833e 0x196a3b9c5050a06) (w 0xc64283465b8c1a 0x15ec3194775862a 0x1de617e83768eef 0x14023bdc1ef05ad)) (q (w 0x7a40f2477d86e2 0x18ee322863a8eff 0x13aa01ac03500c9 0x196283850306c2) (w 0x2dc004478182f6 0x1094088833b017a 0x150429e86fe8f07 0x1ba429d86ee8dff))) (q (q (w 0x95415046e98dfe 0xfcc3c1424d849a 0x6540f146ef8222 0x1e0e089810c8dff) (w 0xa8415281bf0351 0x1e1e32385668f0b 0x1e2609c80010b2a 0x18e20c1c1830316)) (q (w 0xc6c014418b8c9e 0xc6e2a086f08053 0x14f437846398e02 0x23c6c7090f17) (w 0x1ba22b3c5690ace 0xbfa2b4c14b0446 0xdd42a1878f861e 0x1c19d80c306f2)))) (q (q (q (w 0x2d400447918006 0x88c3c647938176 0x1e44088479584d2 0x1e5e00d83768f23) (w 0xdd22cfc59f0221 0x6aa3c7c3790f1e 0x1df424d4799837a 0x2b43c887928efb)) (q (w 0x1e7622a86f08f37 0x1e7e0f3879903c9 0x1e440a1879903cd 0x1e6614480c90f2a) (w 0x108c1af83d308a1 0x2419d8375084a 0x44409480ab014a 0x15a435847a1821a))) (q (q (w 0x16d43ca879904ca 0x7a416a85cb0b02 0x52c358456984f2 0x88c0f287998dd2) (w 0x16d43ca82650286 0x15a416985cb0b02 0x19922b4c279055e 0xaec0f786910256)) (q (w 0x16042e582d305ae 0x1e1410b82650b6a 0xa9c16946b18d62 0x1ec2c082a10b96) (w 0x6413380c30b6a 0x1bb23d1c08b0286 0x154c09a84c9040e 0x1e96153842701f6)))))) (q (q (q (q (q (w 0x4d410282bf0281 0xddc26480630dda 0x2418f801b096e 0xa843d2859f0846) (w 0x18843268265042e 0x17342c085770b6a 0x6f40f482d70b96 0x1e8c0f381e502fe)) (q (w 0x9e42b486cb0d62 0x1aec3d0867b0f22 0x444086808b0f36 0x1bac37986d70f06) (w 0x115c3a3859108aa 0x15a613c868480c7 0x173636981890d69 0x1bbc03146218e06))) (q (q (w 0x193622b86e280c7 0x1932358c0390849 0x115c36c406380c6 0x114c37c46eb88a6) (w 0x1ab2031c0630ddb 0x18e031879188b2 0x13b43d0c39505c5 0xfbc1d9836306e6)) (q (w 0x17123d2c4250846 0x11f425f457f8afe 0x18e424086e30672 0x10f41598553098e) (w 0xace285845508ae 0x171634786ef0d21 0x15a231cc2790cf5 0x1bca3d3c10d0252)))) (q (q (q (w 0x171415986e50dde 0x115422b80630f4e 0x22c13286f90f22 0x88c3c884530222) (w 0x16dc2df85810c96 0x22159c5c10aee 0x2dc2bbc3f30d62 0x16de3c88111017a)) (q (w 0x16de2db82af0ec5 0xa4c2db82af0de5 0x5fc22a82230566 0xdcc24a847c8567) (w 0x11441b1835f097e 0x1fc08582a101f6 0x108c1e983bf00fa 0x1b5c3658339084a))) (q (q (w 0x115422b80630e8e 0x2dc08840fb8f22 0x142c15980fb016f 0x4443c844518f22) (w 0x16dc05e85768b6f 0x142c15980fb08a2 0x3ee22986f90f22 0xace3a385450d79)) (q (w 0xce425f81c30f49 0x15142a086b908fa 0xacc22b850b0f3a 0x3ee031845301f6) (w 0x1e32159c0b50221 0x1bda07dc45501f6 0x1312228c7470a7a 0x15de370833908fa))))) (q (q (q (q (w 0x10922dbc14b0915 0x1b5c19c84c50a42 0x120422885770a7a 0x115c22980630dd2) (w 0xde2228c0fb08aa 0xce4262847d092a 0x115422b80630dae 0x15de228850b01f6)) (q (w 0x11f426283390dc5 0x115c03185770a82 0x1bb4228850b01f6 0x3ee19c837880c7) (w 0x1302228c4550dad 0x15ec2e7457789b6 0x115c22c869e8af7 0x170629385588b7f))) (q (q (w 0x18ca2e2c1a103c5 0x136c2ac457b8af6 0x1be419c864c8c67 0x150c23e46b188a6) (w 0xfd408846cb8a7e 0x1bac3a5837907eb 0x108a36bc6b10e8e 0x12fc27082e30882)) (q (w 0x1b861bc8375061e 0x1074329c4410ca5 0x12542a385210dcb 0xdd418786e10d96) (w 0x1ac403186ef06f2 0x114224ac64d0dae 0x1104171445188ae 0xde41f782f3083a)))) (q (q (q (w 0x11f425f84e10b7e 0x12542c885410a7a 0x125636b86b100c6 0x1702270c01b0011) (w 0x194a290c511098e 0x16461bc841d05e6 0x15622dfc6350c49 0x78a2e0c55f04b6)) (q (w 0x78a312c1bf038a 0x640b0463582e2 0x1ac60f181e702e2 0x1932365c2230529) (w 0x19363c886ed0dde 0x1092311c64f0c45 0x108a36bc11107e6 0xc3c3a380630ca6))) (q (q (w 0x1934228837906ea 0x1ba61ea83be8dc3 0x13a2375c39506ed 0x156c0f286ed89fa) (w 0x1bbe09f82530352 0xddc377878b0475 0x1ec00484e10032 0x125403182a10546)) (q (w 0x4443cd833b0666 0x11443a387910dc2 0x194a377c64d08aa 0xddc2108135072e) (w 0x2427085230156 0x43419d807b0476 0x1e4437081110f36 0xb0432684510e8e))))))) (q (q (q (q (q (q (w 0x138603186ef058a 0x1bde05580a50011 0x4d43d1820303c9 0x13843c286f70c72) (w 0xb0c16082c50282 0x44c3cd86bb0dde 0x1254031810d0222 0x1144370833b0f22)) (q (w 0x138632684550e8e 0x50c111879f0f31 0x1ba2377c79504ca 0x167c210855d0a36) (w 0xa9c15686910892 0x16d42c085cb05a6 0x125403186390dde 0x1aec04584e10eca))) (q (q (w 0x114419d86f70f36 0x193422a86e10e8e 0x18e3c8810d0226 0x442228c4730971) (w 0xa4a031c79100c6 0x129c28044958afe 0x13861ef855e894f 0x179a2c0c49d0909)) (q (w 0x7bc336459f8c8e 0x16d60e881f10d66 0x13da2f3c4c90aa5 0x191430a46398992) (w 0xdce17983728c2b 0x140428281790959 0x84c09d82108c8b 0x43c385d68423)))) (q (q (q (w 0x8843c4421385b6 0x96c29c42198432 0x8d415245398aaa 0x175e153855e8aab) (w 0x19fa1edc3db0ab1 0xe3c237464d8296 0x18de30686368d67 0x1082370c0490cc5)) (q (w 0x1632377c42506b2 0x1c7c235464f8c9e 0x1d2e3b486548e8f 0x10b43b1c5650826) (w 0xc9c109476588a6 0xaec16943278642 0x94c28f85368f0f 0x1e4626484b28f17))) (q (q (w 0x105a2fec64f0bf9 0x41a327c32501ba 0x18d40f3479581b6 0x1e6618f83748c6b) (w 0xcbc2b985c90bd5 0x4b4087479b8002 0x182e31b860a8f3b 0x18de24f838b09e5)) (q (w 0x9923d1c12b0219 0x164c08347418e82 0x1ea615382a28f4b 0x17da084c08b0211) (w 0xfac32dc5650cb6 0x164e2c987168f57 0x1d1a32ac6550ac9 0x10b43a347ad887a))))) (q (q (q (q (w 0x177e2ef82da8f5f 0x17da3d5c0a10f55 0x15fc32e45f78c1a 0x1ece2b282990f63) (w 0x41a2ddc5d50b75 0x1cbc2b245d58142 0x176e2ed82da8e5f 0x1e623dac33d06e9)) (q (w 0x3a420b47b786f6 0x17762ee82da8f73 0x129232cc6590ac9 0x5a6242848b02d2) (w 0x15922ffc60d0bfd 0x28413247b18f62 0x1ef622085588f77 0xa523dfc0ad021d))) (q (q (w 0x1c7c23647b18f62 0x10523e0c4270e3f 0x140a3a5c5650e96 0xbac1b747c3893a) (w 0x1f1e175870e8f8b 0x1c5a29cc3df0a71 0x114c3d7471788be 0x15c62b880008f5f)) (q (w 0x22b9c5730001 0x15b4000456b8ad6 0x62b780008adb 0x4e22b7c5950271) (w 0x166409c45958b2e 0x16662cd81388b2f 0xb6a09cc59d0271 0x19742b242db8bb2)))) (q (q (q (w 0x162e306858a8acb 0x17822cdc6470c21 0x191c2c1459d8c8e 0x168632385a08b07) (w 0x15aa2d1c6470b45 0x19242ca456b8c92 0xb6e32482da8b2b 0x165a2b6c6430ad9)) (q (w 0x190c2ed45978c86 0x631780008bb3 0x178a2ccc62f0b31 0x181c2b845db8c0e) (w 0x177630385dc8ae3 0x1e2a2b9c5c90ae5 0xd8437645c987aa 0x175623085d486c3))) (q (q (w 0xfb22f0c4610f55 0x1da42fa8419020a 0x1f122f1c6550cae 0x12b42834607864a) (w 0x183627581c90276 0xab416946118c8a 0x190e19287628c5f 0x13da323c71d0b95)) (q (w 0x15c42d946498e5e 0x197619983748b67 0x13a2376c4e30c89 0x15d23b1c55d039a) (w 0x1cbc279478b8572 0x1cbe32382d689e7 0x17c23d5c5cb05a9 0x132432445f18ae6)))))) (q (q (q (q (q (w 0x1f161d184208c93 0x191c16947c987d2 0xc17f83768c8f 0x143e28785508f97) (w 0x18723e6c3d50ab9 0x26419347cf8bba 0x1f4e05d810e8fa3 0x134626984d10e4d)) (q (w 0x134e2b985e505e1 0x19422f2c7630ab1 0x96c2af4763855e 0x157c12d85368fab) (w 0xd6425f425b8ab2 0x112c22682e286b3 0x157a3ebc55f089b 0x15d431647d9838a))) (q (q (w 0xf6e1ec83da8fb7 0x13523eec12505a5 0xc3c28044d58c52 0xc5c28147df8622) (w 0xd2c1b747e18a0a 0x342b947e3869e 0xd0a3f2c36f0062 0x180c21f47e786b6)) (q (w 0xc419846038bb2 0xd2c259433186de 0x15d430f47e986aa 0xa9416181a88fd7) (w 0x157428f82a08fdb 0x1fc61bd85008fdf 0x1fce151824f0475 0xc643a847f5854a)))) (q (q (q (w 0x6941514315862a 0x1fde04f83ec8633 0xf9a3fcc09f064d 0xd0c21147fb85d6) (w 0x10841df80070ffb 0x20062ba86408fff 0xb8a401c7c507cd 0x642223c4470886)) (q (w 0xb522d2c5970b4a 0x167c2de480583d2 0x9cc16b48078662 0xeb404c83ec9013) (w 0x203626e84be9017 0x1c461ec835f0e21 0xb52407c2af05a5 0x15cc2f54811855e))) (q (q (w 0x202c198805100ae 0x18ec288433185d6 0x127424445118cae 0x204e089810e8bd7) (w 0xfb206ac02501a9 0xc7c20c4815801a 0x196c1d487fa902f 0x142610485088cb7)) (q (w 0x156a3fdc35f05c5 0xce41ba481989ca 0x194c3af82e29037 0x20760e181a68ebf) (w 0x7f60fe85950b59 0xcbe2de859f065d 0x167e1ef83d50e55 0xbfc00d801701a5))))) (q (q (q (q (w 0xf9c00a82f08b5b 0x17242b0401587d2 0xcd619a880c8ac3 0x113a395c3390845) (w 0x7e42ba480d85be 0x123c1bb481f83ea 0x8a611f8228891f 0x18fe2ee863f0a55)) (q (w 0x154c2a6824b079a 0x15361c887a08497 0xb8a1b9c39506e5 0xc5626d831507b6) (w 0xf6e16e82e1080d 0x101e322835b0c19 0xdda306c2390549 0x85c28b47a18732))) (q (q (w 0x208e213872a9043 0x432412c18d0971 0xeec21048278252 0xb84271825a9053) (w 0x20b617084e89057 0xfa2305c60b09f1 0xea41f3482f8752 0x20ce3a682a09063)) (q (w 0xa5a05ac0b50215 0x1fc1df48358afe 0x20e606f8414906f 0xa8a05ec0bd0221) (w 0xf3c123483b833e 0x3dc0b581b706a6 0x68415240f781f2 0x6de0bf81e281f3)))) (q (q (q (w 0x18e2123c1a50549 0x16c35c43538af6 0x3840728572879f 0xb4c12485508af7) (w 0x7b42b74639856e 0x39c2b8483d83d6 0x9ec169483f81c6 0x7b409c48418552)) (q (w 0x93c152484383d6 0xab43d548458546 0x81c0f147ab8e3a 0x212627f81e4908f) (w 0x2122425c0a50221 0x5840f348498922 0x93c2ae484d8c6a 0x1e6e018879a849f))) (q (q (w 0xd12427c20703c9 0x21461bb837906ae 0x1314260835b0681 0xb143f7842090a7) (w 0x1e8c34e47ef8892 0x2156091811f0d16 0x58211cc2390541 0x5cc0b048578932)) (q (w 0x21660e2850482c3 0x3f407f81cb0081 0x48609086888083 0x12d242dc6530841) (w 0x94c11d485d898e 0x21862cb85e890bf 0x218e09d82010ee5 0x1fea432c07b0011)))))))) (q (q (q (q (q (q (q (w 0x1fee212842307a6 0x1e22433c4cf0a9d 0x67c3fa48698362 0x7ec1a9881090d7) (w 0x21b60ad879e86a7 0x2076262881d097d 0xde41ba830f0ff5 0x5340a38788861f)) (q (w 0x5362d1856e828f 0x76a28ac18b0a29 0x88c13145a38b56 0x21be22484228ff7) (w 0xa8201dc17f0075 0xf4c21147ed8fda 0x30a438c425077e 0x1baa439c003000e))) (q (q (w 0xed442d46eb85ea 0x1f3442d487585c6 0xbfa220c2df0882 0x12640f347cd8622) (w 0x13041ad84c48933 0x21de1c284f886b7 0x1a5a43cc0a107d1 0x1b4636886a901b6)) (q (w 0x159226fc4df0981 0x21ee1578495892a 0x63e0c785710b4d 0x14da43ec1bf0355) (w 0x21fe2af855b07be 0xa8a440c07f0849 0x138429b48838586 0x218e272886289c3)))) (q (q (q (w 0x1a6a270c4e10a69 0x140a29ac42d085e 0xc941b7469b89b6 0x1094377834286df) (w 0x2f405b8008884b 0x221643281108ddf 0x14d4349843d0df5 0x1b8c1c186708a6b)) (q (w 0x222623986be910f 0x792445c36309d1 0x57c0f3488d82aa 0x214e0d08852911f) (w 0x1572448c4c90d4d 0x792445c55b1116 0x640f2489382be 0xd7c329844e912b))) (q (q (w 0x137a44bc3df089a 0xe0423641998332 0x226e16282a29133 0x1f5626d87d50c65) (w 0x225e2ad88970abd 0x105a44ec4db0ab5 0xe74171489f864a 0x13ce26484f29143)) (q (w 0x1cbe09282790e5d 0x1ca623987290cb1 0x1a12451c317095d 0x78a452c6f107fe) (w 0x5cc0f248a78346 0xd14389417382f2 0x67c43248a985ba 0x1982455c2a10546))))) (q (q (q (q (w 0x10a456c11f024e 0x13c2b948af806e 0x14cc17148b18bbe 0xab4091875a9167) (w 0xd860e483608eb7 0x1ef242bc01d10ad 0x117c3dc47bd8a5e 0x21e623088788f73)) (q (w 0x1e72417c45b105d 0x117432748b58156 0x181e22e86068c9f 0x1cfa230c4611015) (w 0x117432d480b88b2 0x178e23185e28cb7 0x312198c4630661 0xd02060c0c1000a))) (q (q (w 0x31625f84c10072 0x22621a0c45b1061 0x1c435445788ae 0x118e22e864288b7) (w 0x17a321c1c309d1 0x1082418c56d0b0e 0x11cc243486b884e 0x22de19c830e9133)) (q (w 0x58245cc4cb0e4d 0x6aa0b0c01d0926 0x70e25d80390386 0x502249c2dd09d5) (w 0x22f60f288bb82a6 0x1222137c26f0221 0x50c0f248bf85d6 0x5740a987729183)))) (q (q (q (w 0x124c256415d83ca 0x214445482fe8927 0x12b601c878e85ff 0x130425f8039034d) (w 0x1fae3f584a2834f 0x13b2461c3390e25 0x1e3a276c4c106b6 0x12e2462c003067a)) (q (w 0xf4406948c7864a 0x1d3a042c0850102 0xd9402140d3832a 0x1d3e272855e86cb) (w 0x206627284e11031 0x171a464c22d0281 0x220415045c78b32 0x232e40f85de9103))) (q (q (w 0x14da466c15b03c9 0x14de445887f105a 0x20b629b81c910fd 0x72627681c90981) (w 0x192276c15303c9 0xe8c43544938926 0x233e01c837490d7 0x992468c2eb0d3d)) (q (w 0xb0415048d38446 0x1b6c0a586b891ab 0x1a4e06d869291af 0xb8a3e7c7cf0949) (w 0x3a434948d98736 0x284048867a8d27 0x37c07486888123 0x19dc04986ba8cf7)))))) (q (q (q (q (q (w 0x12435340918122 0x168c2b246bb8cd6 0x1b140a587008b47 0x19bc02486aa91b7) (w 0x23761cc85068d57 0x21a246fc0a104cd 0x13d2434c1db005e 0x68431a44d789ae)) (q (w 0x238e0ad873691c3 0x442472c1f105a9 0x88413448e78156 0x7260e481e291d3) (w 0x23ae0b382490271 0x2ce05480b30011 0x1ac0338177041d 0x199402486a082ef))) (q (q (w 0xade15b878a91db 0x1e2e0ed802f0325 0x10d621c84350bbd 0x542477c33f0989) (w 0xa820a8c1db001e 0x4c0a748f1845e 0x15bc2d081508027 0x54619d830e829f)) (q (w 0x12d239ac3550e69 0x10b423648f38b7e 0x23de19d837491eb 0x21ea47cc0e50acd) (w 0x165c26a487b80c6 0x20d641a856489ab 0x191e22c811f0c8d 0x172c47dc0630e39)))) (q (q (q (w 0xabc47fc2d311fb 0x240e00e88509203 0x24160f3884d0006 0x792483c0630f61) (w 0xe3c47a490982ae 0x242e04e856691eb 0x13da486c4a90d35 0x1f84329490f871e)) (q (w 0x244e21788389223 0x7a448ac0630ca1 0xf261e4852c922f 0x1952296c5a10add) (w 0x18c2b245a180c6 0x23f647e82d69233 0x88c3d8491b83d2 0x247e217871e923b))) (q (q (w 0x17aa490c1f10ec5 0xc1c25245eb85ca 0xb8a252c4870916 0xd8e282877506c6) (w 0x242a3bac0e111f1 0x62424a48f9812e 0x144c1e48516892b 0x166c32084750793)) (q (w 0x15c2485c56f0aea 0x76a491c055009e 0x14bc2ae49258302 0x13d418584a2924f) (w 0x6d60da81bb09ee 0x1a82494c4db0a09 0xf641b1492b8122 0xb6c2fd840486c7))))) (q (q (q (q (w 0xf661cd88a085b7 0x101610582090281 0x1362253c39d094d 0xd3426c45fb8fb6) (w 0x1f5e25387d68fb7 0x11cc32a86230971 0x24b649188429143 0x1af23ccc799096d)) (q (w 0x16cc115492f8f5e 0x1c2c21686f88457 0x11b41c186e28b67 0x7fe0ff86fe9263) (w 0xa8415281bf0595 0x15b42c480f08597 0xbac394870281e3 0x24ce0f286b48dff))) (q (q (w 0x24d60f4814303ae 0xb5a115c0750455 0xaf20fbc27703ee 0xbac2db42bd8b8e) (w 0x24de13a856e8b8f 0x19c2336c0490cd9 0x10f438549319262 0x24e6498843d8d32)) (q (w 0x11b449dc38f0e09 0x24fe02a883e927b 0x1dea4a0c05b0dc5 0x1a724a1c71d0b96) (w 0x15a436243cf879e 0x24be49786c6928b 0xf8404880950ce9 0x252610184ec928f)))) (q (q (q (w 0x10524a5c1f10ca1 0x157a4a6c5ff07c6 0x253e22682e309c6 0xf141a480551161) (w 0xc2420a8417075e 0x195438f87470ed2 0x1a6438480dd085e 0x1cfc4a687a4875f)) (q (w 0x10341f444158e8e 0x1cfc3a387a50bee 0x25361c087209163 0xb544a8c1ef0ce1) (w 0xe425d87e692a7 0x130e19f84c28fcf 0x1bfe38486ff0e01 0x199e339842d0ccd))) (q (q (w 0x1a5e34b82bb0e0d 0x177a383c5670c4d 0x15d24aac43b086e 0x3a420a4957856a) (w 0x1d3e164874e92b3 0xabc3b181d51069 0x28435e495b81d2 0x38c10946e78dce)) (q (w 0xbc618282f092bb 0x1c7c3b48349082d 0x4024afc42b0caa 0x1cf434b4101807e) (w 0x232446a469785a6 0xadc21a49618282 0x259607486b692c7 0x3f2080c2c90201))))))) (q (q (q (q (q (q (w 0x110e22180fd8112 0x1c9a4b3c4270fa9 0xa0c06a49698856 0xa0e156865e81ab) (w 0x1c524b5c2490a9d 0x49c32f496d8246 0x52c45f496f8246 0x122e175848a917f)) (q (w 0x1eaa4b8c2750ae9 0x11242af47ab8246 0xff41bf872092e7 0x88c1d4851692eb) (w 0x140c0e6806492ef 0x3ac076857092f3 0x3b61d2821281d7 0x10621d2c42f0c9d))) (q (q (w 0x502327c0e70656 0x25f60bc897b837a 0x1a3237fc6ff0dc5 0x19aa367c6cf074a) (w 0x624381497f8092 0x47432f49818da6 0x484330465f822e 0x45c3ca41218cbe)) (q (w 0x198633686a88cbf 0x19b608f81250ce9 0x19d61ff80931161 0x1e56498842d0e15) (w 0x1a1e34383ff0de5 0x24c32b85f50f91 0xffc08c8747084e 0x69e26d81a68de7)))) (q (q (q (w 0x10841508441106d 0x1e5437c44418892 0x1f262a286f08f2b 0x192262c1a50989) (w 0xce440e40658952 0x1b8c02586708953 0x19c44878704903b 0x19c402686e2906f)) (q (w 0x73e0e783649163 0xdba1b2c25d128d 0x114c489436f88ba 0x116622c865e921f) (w 0xa8222fc45f0c9d 0x114c47a407b80f6 0x193e09f881888a7 0x24f209bc1370369))) (q (q (w 0xb1422041b588aa 0x115622a89388883 0x1ff222ec45d113d 0x10941df83d305c2) (w 0x197e0de81a887a7 0x223fec8d10d49 0x1bfc37848198466 0x124e24987728dff)) (q (w 0x1c9e250849f0e4d 0x1be244fc0db0529 0x6540a048d1885e 0x1c0c264883691eb) (w 0x76a41bc7050e16 0x6840e4491383e2 0x2d609580b48393 0x258214ec2a70539))))) (q (q (q (q (w 0x2582498c2a30586 0x1d7a0cdc9310336 0x2064150475f85e6 0x24e619c878e9263) (w 0x5dc013844d0201 0x3f4171410180ce 0x4041cb8393089a 0x1dc207ec12f007a)) (q (w 0xa8c153865103d2 0x68c4774101833e 0x68411982a482ef 0x48c08f86888727) (w 0x1a7e08f869e8d13 0x1a92477c4490841 0xb1449846a5823e 0x34401480cc927b))) (q (q (w 0x25d41c6805e8053 0x15cc2b685df0b0e 0xea066c00d0132 0x11cc3c884b5063e) (w 0x20dc381803d0992 0x188c15386990632 0x19544a5896d0c62 0x1c2c29f87090e3a)) (q (w 0xee38281f10e02 0x12d41e484cd1001 0x694384870308e6 0x91410b823502fe) (w 0xa9c39e82a10546 0x252c2e586230316 0x66c0b1871d0caa 0x1ad4380803b0a92)))) (q (q (q (w 0xa9c498403b8e0a 0x1c1435a803b1296 0x346490870a8077 0xf2c250849f12d1) (w 0xe3c35984f90e3e 0x8d638e86310c12 0x23413e814710d1 0x15437180fd0d0a)) (q (w 0x7c4356871900b6 0xaac01587050d6a 0x19c43d186d30552 0x1cfc2be86f9046a) (w 0xaa415585650b56 0x1b4c3d586991296 0x1c742e5873d03e2 0x168a07ec6b50e0a))) (q (q (w 0x188438784b90906 0xcec19f86e30e06 0x3f42248423063e 0x1eac2f786230d32) (w 0x1ad40f8873f0caa 0x1c0406886d30e0a 0xec36987050d6a 0x12842e684d681a3)) (q (w 0x51c315813903b6 0x3a44af804f1246 0x8d433880b50d5a 0x1c74318892100de) (w 0xaa415585650b56 0x1b4c3d586991296 0x228205ac6b503e2 0x1b8c19c87030c42)))))) (q (q (q (q (q (w 0xee438486f10f8e 0x108c2108829063e 0x1c2c05a86f90892 0x1eac49085ef0d32) (w 0x1b4c35a81f10e7e 0x1c1401d80d10012 0x14fc384403b8e02 0x346080803a816b)) (q (w 0xaec2a981f909a1 0x104c38583c512da 0x50418f823d11aa 0x19c40ff894906ea) (w 0xdec1c7838b0dc6 0x10bc3a3871f08ae 0x17fc38e864b0c12 0x2e404040fd8e7e))) (q (q (w 0x104c1d483a30de2 0x50418f8709010e 0x7fc4a483750a7e 0x115c338837b0dc6) (w 0x1c2c21684530e3e 0x1c1407e8699127a 0x1c7430480090466 0x9c2043c73f0bfe)) (q (w 0x9fc053823d1176 0x1ab437886f30d0a 0x7e413982b30a8a 0x65432882d303ea) (w 0x1be449882a5054e 0x97438e85cb010e 0x34400482330e0a 0x8fc46540878076)))) (q (q (q (w 0x257c3d8838b078a 0x247c48782d30e8e 0xab421787ab01be 0x1cfc2ff871d0b96) (w 0x19c445286b2814f 0x2e608687a30252 0x10a41f180cd0e41 0x3a44ac895f0832)) (q (w 0xc7c05c86ad0e32 0xac0e886f10f1e 0x17fc2be871d0c12 0x1be405386990e7e) (w 0x128413f40b98da6 0xec2a280b8819b 0x1c9a05cc0870e0a 0x115c27c842b0852))) (q (q (w 0xaa405c86e30702 0x18c430486510556 0x1b4c38287010e3a 0x50205cc6f9010e) (w 0x161c0cb8597047a 0xd9c02f894903c6 0x17e338802b03a2 0x17bc4ba87d10f8d)) (q (w 0x182422b84290e7e 0x17c37187c90e3a 0x1e8c3568719001a 0x7ec0fa81f90ce2) (w 0x29c34c80b903d2 0x1cfc2be803b0df2 0x1c1438080870da6 0x1f2205cc15100bf))))) (q (q (q (q (w 0x109c211831f0f8e 0x207c4b582d281a3 0x201c3b182af0992 0xbac3f186030bbe) (w 0x17bc32585cb12ea 0x115c1e583810e7e 0x3f64a6871d0c12 0x13e41aa849f0c05)) (q (w 0x115a080c76309ee 0x17c05c86e301a2 0x1c7439f86090bde 0x1a6202fc7050e02) (w 0x8dc38440b98892 0x10641d183a90102 0x1a14041878f063e 0x1c6433a80e90116))) (q (q (w 0x17c00482b30d5a 0x1cfc2ff857d0de2 0x1b4c37c80a70d32 0xc9a068c705010e) (w 0x115c1fd840b102a 0x25344ba82eb0f8e 0x1bc37c80d10dc6 0x1824378805f0012)) (q (w 0x1cfc2fb85ef0e3a 0x2d2068c7050e02 0x1e7c17281430e52 0xdec40d83770e06) (w 0x200a0cbc7010e3e 0xdec232837705ca 0x8fc40f4235884e 0x36c4aa86470f62)))) (q (q (q (w 0x21f211bc2ad0f56 0x1e3c0f180ff0672 0x7a40fd8671025e 0x8dc34c81010106) (w 0x1c8445283fb07fa 0x1ab40cb8427046a 0x17c004803b0566 0x17dc38e86310de2)) (q (w 0x1c0404386d30e7e 0xee06884090e0a 0x229411b884b0d59 0x25344ba80fd08ae) (w 0x344204803b0dc6 0x1c04378871d0c12 0x2404386d30e0a 0x1bc201dc54500be))) (q (q (w 0x24e4371405f882a 0x1e8c356408780b6 0x49c08f86990ce2 0xee01d80d18246) (w 0x217207ec1290f7d 0xa8c09e887f02fe 0x101a080c19b058a 0x65e1bb837505e6)) (q (w 0xb8a0cdc3930011 0x81427642358dda 0x15dc0df864e846f 0xe4411a42f3834e) (w 0xc7c3c7423585c2 0x8140a981e08633 0x15dc0df81a6867f 0xe4641d8930871b))))))))) (q (q (q (q (q (q (q (q (w 0x15321c9c5571221 0xf8e3c783750766 0xdda127c253049d 0xe643da42538a9a) (w 0x114e23988c6882b 0x2362241c3990e85 0xd4221806b004e 0x9e1038847007a)) (q (w 0xba401ac3ad01d9 0xd3c1f583e905de 0x1cfc39087470bee 0x1bc401587010e12) (w 0x44405688a50116 0x1e0c004853f0b5e 0x120c37140ed8566 0x1cfc2fb805b07da))) (q (q (w 0x19c18987ca85d3 0x4bc4a0839906ee 0xf437886750d0a 0x4040cb403d875e) (w 0xe6420a870308e6 0x124338803d1282 0x1be41d787090076 0x195431186ad023e)) (q (w 0xf607687010012 0x1c0c310831f08a1 0x1b8c179839906ea 0x12402d870b0ce2) (w 0x188c01e86d312b6 0x47c01d86f90caa 0x1c0435a80ed0d5a 0x23da01ec70908fa)))) (q (q (q (w 0x40633889410732 0x4040cbc0490d69 0x2407686ad0076 0xf629f803d0d6a) (w 0x80432888c90539 0x67c11b877103d2 0xea440b4101823e 0x151414ec6f10f1e)) (q (w 0x3a4384873f0bfe 0x114c38143138da6 0x81c42388a702fe 0x1954311804b0ce2) (w 0x1be408083130dc6 0x2407686ad0e02 0x406384803b007a 0xf8c1bd87c1083d))) (q (q (w 0x159a189c33b06ea 0x5a42308619001e 0x1bc437f897505d6 0x185439f85f708e6) (w 0x1c2438187010cae 0x5dc18985450dc6 0x47c277847d0202 0x2401580ed0d5a)) (q (w 0xae29f803b007a 0x10b4174810500bd 0x1bc438586710752 0xec2a2893d0092) (w 0x47c1d7802b000e 0x3b435a87090d5a 0xdd411a8344807b 0x1b8c17988a90732))))) (q (q (q (q (w 0x256c02d86710e16 0x1be401e86d3032e 0x3b4356811f0076 0x11f435a802b000e) (w 0x6fc04381a8807b 0x8cc2a28931054a 0xf401580070d5a 0x228202fc0ed0d6a)) (q (w 0x1c0438186210632 0x1c25485450e12 0x1ab402f894108fa 0xf435a802b01da) (w 0xbbc3fb403d8a7e 0x90c11385b10002 0x17fc31d845f0a2e 0x1cfc32b85110bee))) (q (q (w 0xa240cd870308e6 0xa72000c3a904ba 0x1b4c40580e90bfe 0x1ab438086f10002) (w 0xac037800701da 0x151437c8709007a 0x178c3fc83ec8003 0x196c4ba82eb07f6)) (q (w 0x1f2439f85f70752 0x1c0438480010dc6 0x1bc07686ad023e 0x629f86f90056) (w 0x852015c0bb0221 0x1c438403d82ea 0x21e203837480bf 0x108205dc26d0549)))) (q (q (q (w 0xcec02f40ed8772 0x4061b2892a80bf 0x19c03681c70085 0x65e26484b682eb) (w 0x312113c19f1099 0x49c335423589b6 0x9b608f86a28487 0x1d8a14ec11f0d4d)) (q (w 0x224435442e980c6 0xc4e031871e85df 0x1f8218cc0631241 0xb74406436589b6) (w 0xebe4a282d685bb 0x1921f1c23111e9 0x20ec41940658276 0xa8c1f182a0882b))) (q (q (w 0x107e3a6878487c7 0x22221c2051119 0x52c3614451833e 0x18c32b44838dfa) (w 0x134608f86ac8953 0x191226bc0630e95 0x41a276c4db112e 0x18c1f3410780c6)) (q (w 0x11be031846e87cf 0x105a235c06308d5 0x18c209441780c6 0x11b6031846c8827) (w 0xfaa234c06308d1 0x18c1f643eb80c6 0xfa603183e887db 0x1c5220cc0630831)))))) (q (q (q (q (q (w 0x18c3a3451180c6 0x159603187408aaf 0x19622c3c0630e7d 0x18c3f2459780c6) (w 0x173603187b28b63 0x1f8a315c0630f49 0x18c403465180c6 0x5603180148cab)) (q (w 0x20e232bc0630e41 0x18c279465980c6 0x19ae031872889e7 0x1d6a353c0630e5d) (w 0x18c24a46b380c6 0x19260318648892b 0x2282376c063123d 0x18c2d146f380c6))) (q (q (w 0x1bfe03189588b47 0x20d2387c06312bd 0x18c3d5471580c6 0x19d603186748e3b) (w 0x247238fc0631295 0x18c3ca472180c6 0x1ca603187ac8e4f 0xea397c0631285)) (q (w 0x18c4a6403b80c6 0x164e03185928e7f 0x2053c063014d 0x78c35a400180c6) (w 0x1d062fb83ea80c7 0x24604881010d39 0xfb2080c05b0d69 0xbac1f6458f8b1e)))) (q (q (q (w 0x100420185de8e87 0xcee19d80088803 0x18c4236835509ed 0x11b21c3c3870c12) (w 0x15ca201c37d0856 0x1dc109408d811a 0x59c0ed43c7878e 0x1d2e27288588e8f)) (q (w 0x1faa085c12b0215 0x1d1c0a7475b82de 0x1d1e47d864a829f 0x6242e645538aa6) (w 0x1e4603e84248ec7 0x135a126c24d050d 0xea420c42878752 0x1e7e12a855c8f2b))) (q (q (w 0x10623d2c4730e05 0x1c1c26c45fd8bfa 0x1a401b81ce8e0f 0xc256403786ea) (w 0x6a23d5c1ab095b 0x79c35a44ad895a 0x6340c287068f5b 0x1ec606e86988e0f)) (q (w 0x1ece20c810507d9 0xc4a3dac3a907d9 0xa9c47f47bf86f6 0x1f4626d88968f83) (w 0xd5e25f83570189 0x1f8e27c88fb0c61 0xfb23f2c1fb09ed 0x1d1c2a747eb8bee))))) (q (q (q (q (w 0x1fde0f888fc8e8f 0x257228ac5150b41 0x10cc218841908be 0x118c17682e70ed2) (w 0xea419285e30b42 0x10641b683ec85cf 0xdb61cc850485db 0x10c6260849703cd)) (q (w 0x1a4408f87a30d41 0x1e0c35044338246 0x10ce2198665023a 0x8e01180b10ead) (w 0x1ad2332c42d08d5 0x16fc2cb4691911a 0x1d1e26487468d43 0x11b23abc12d0219))) (q (q (w 0x109c18947f9871e 0x200e1c0846e9003 0x1292403c2170541 0x17bc2c3480d84be) (w 0x205e2168312902b 0x1b041d483250831 0x2452419c6bd0d72 0xc410948358226)) (q (w 0x19643dc8073078a 0x161c00685ff0e1e 0x155c18480db0c56 0x6143c442138626) (w 0x18ac14b802f001a 0x177a32cc5a10eba 0x181a41bc3fb07fa 0x14ec3584607902a)))) (q (q (q (w 0x1082358c19f08b6 0x11fc24d45398a72 0x5cc45148398a76 0x213241dc49b09fe) (w 0x1ac408844998932 0x216615689148d63 0xbac3a0c7410b0d 0x21f62fa84a890bb)) (q (w 0x154a446c6f70221 0x4543174553855e 0x9ae13582a4822b 0x1a8a350c6a10971) (w 0x1a8e1a083eb0dce 0x69612381a50fe5 0xa82123c7ef0881 0x110628e851b0a72))) (q (q (w 0x1dca28dc2010d69 0x173228ec13b09ca 0xbdc24d45398446 0xa54154856e85ef) (w 0x24da373c10511f2 0x1b9c31585650eea 0x86648c857f0432 0x9dc373c05100ae)) (q (w 0x172c16a82d70556 0x167c31947ef91f6 0x167e1ca854d0ca6 0x1fce49481790ea1) (w 0x2432448c2c512e5 0xdb406248a183d2 0x31626d89290736 0x5021b1c71106c5))))))) (q (q (q (q (q (q (w 0xcfc0f0839b8402 0x21ac1f441e1845a 0x1c4625485f50aae 0x1ed2435c573106d) (w 0xd7445747b585d6 0x1a40e081a8914f 0xffc04a83ea915f 0x232e2a282fe9177)) (q (w 0x19c2396c72d06f1 0x81448448d98092 0x190c44184e891eb 0xb7c1d9885a89d3) (w 0x1a401081309107 0x1ec088406b80d6 0x137e0ce84de8263 0x1e42222c4451055))) (q (q (w 0x13a42734791800e 0x46608c867489cf 0x692274c3e10d45 0x4bc01341a5800e) (w 0x29e09180a6804f 0x13aa33ac2f505c5 0x110429241cd839a 0x13ae05087428883)) (q (w 0xad4016800f0455 0xb4c2ea88df0f76 0xad62e987330b76 0x19f2158c2b110cd) (w 0x11b41ff8687085a 0x502292c3e108de 0x25f4280424f849e 0xd6c26e83570a0a)))) (q (q (q (w 0xd6e162841486af 0x47608e83830625 0x84a115c23f0455 0xd5c11a4213885e) (w 0x105639f870486af 0x1b52040c0a90101 0x2a63b7868d0576 0xf9a1cdc2050735)) (q (w 0x4ac3e943e785d6 0xcbe1a4832e89bb 0x88c20c85b90531 0x70c28145b98752) (w 0x20ea0e1c5c503c6 0x13f421884bd03ba 0xddc42483790386 0x78e1a586548387))) (q (q (w 0xdfc21a434b8e1a 0x1692218c46b08de 0xa541498033035e 0x3de18480f688d7) (w 0x159227ec2030281 0x5841bb45a58116 0xd0406583ec82c3 0x12c14140cb8752)) (q (w 0x127c45c87028097 0xa0e27c84f70942 0x1b3406e867b0d19 0xab434744a18d26) (w 0x19560c487148b8b 0x1af233dc2790cf9 0x814486467d92ca 0x1a3647287048d0f))))) (q (q (q (q (w 0x13da1c2c3850fc9 0x19c108469383e2 0x95c3cf41c7838e 0x95e20a86e28423) (w 0x11b438d83fd12a9 0x1a8e0938670882b 0x4ae34c812b0ce1 0x9dc41e89250add)) (q (w 0x26c47446d584ea 0xd241a884b28e37 0x5bc0b384868693 0x1a142b487dc82cf) (w 0x112e22589268e87 0x1ce23b7c8890d81 0x1fcc106479f8312 0xd6411a47dd9252))) (q (q (w 0xea43d9423589b6 0x44c3e9866c86b3 0xea407484188f67 0x1c0437987029057) (w 0x219e29f88709077 0x150c0f3817f1075 0xc7c384815b11c6 0xcb241dc53f10ce)) (q (w 0x21861a681bb10c2 0x60c14f83ad1041 0x11cc379816702fe 0x16840c585970c2e) (w 0x6b4476814f0d56 0xa9c151817f0352 0x97447e8915048a 0x22b448c85ab0d6a)))) (q (q (q (w 0x2c438802b063e 0x121a0a7c53f1076 0x12cc0e984c70f86 0x11cc438831f0de6) (w 0x16d40f7866f0cd2 0x16fc30b814f03d2 0x20ec35a85430b2e 0x1ad401586bb0a7e)) (q (w 0xce4438414f9076 0x53e29f814f053f 0xa0a14fc53f053d 0x1c7c34982450366) (w 0x1ad439e891303e2 0x8400f814302b6 0x174c38288a50162 0x23ec31889190b56))) (q (q (w 0x161c3ac846f0786 0x1cc421183710e02 0xa0e2a1837b0732 0x108404483d1019d) (w 0x1ecc34480b10042 0xac39882830226 0x111c34483128113 0xdec1cb8089084e)) (q (w 0x1342044c29f0056 0x197c45740cf8056 0x8b427e865e8507 0x9cc15382710546) (w 0x7a401f88fd122a 0x5c00d806d00ce 0x1c7a01fc377003a 0x19e35a82830f52)))))) (q (q (q (q (q (w 0x19c0f281ff09f9 0x932141c22d0e0a 0x1e1413881e50406 0x7400b801b0506) (w 0xfe01f812f06ee 0x21c401f86eb080d 0x22429f829f0a86 0x21a01fc0cf029e)) (q (w 0xa0a043c5430dd6 0x1de414f80cf0c22 0xdd400b82f50666 0xc002814f0112) (w 0x6c139801d04e2 0x19142028036849b 0x7440338704806f 0x79414d882c80cf))) (q (q (w 0xdc03386b503ce 0x93412381750226 0x5c00d8271045a 0xa7c29f82f5003a) (w 0x9cc1ba83330ef2 0xc002814f0112 0x140a7808906ee 0x233435a401d8006)) (q (w 0x23f42e981e90d2e 0x33c01f80871232 0xc14f8089003a 0x7041514037800a) (w 0xa9c0358043007f 0x1a2447e88ff03d2 0xc044801d0056 0x10e00280370ec2)))) (q (q (q (w 0x10c44d86431121 0xdc3b08005053e 0x1a2448d806a8087 0x1bac3228247039e) (w 0x22400e802b0086 0xdc00280030a86 0x760028003029e 0x1c0201bc8d90d59)) (q (w 0xdc35a40438f4a 0xde015803680cf 0x1ae08987d31159 0x21e13985b511fa) (w 0x79c0f281950079 0xf604386b502b6 0x9fa043c8ad11f9 0x91415c86f90196))) (q (q (w 0x19c408d89150e16 0x1bc42c385f704ba 0x20b404386ad0e12 0x58c138829b0056) (w 0x854172801b027a 0x7940ca885103d2 0xc0ad81e711c6 0x19c01e801d0a7e)) (q (w 0xdc35a403d8056 0x9cc4648270806f 0x7a40f3819511fa 0x6c0ad81e5040a) (w 0x1ac00e800310a2 0xde01e803711c6 0x10bc35684dd0d31 0xdc37886f90232))))) (q (q (q (q (w 0x1ecc342801d0aae 0x17fc1ac403d914a 0x1be4356880b0bee 0xc7c033c6f10e12) (w 0xddc1ba88b505ca 0xe6401e853f003a 0xf7433a406b806e 0x8c06a801f07b6)) (q (w 0x1b40e3820f02e2 0x19a011c0210162 0x83c0b8801f05ca 0xdd418f88b50162) (w 0x84035801d0a7e 0xa8a00ec03d006e 0x2454153801d037a 0x1ac011811303d2))) (q (q (w 0xdd200ec03d006e 0x72c01f401f914e 0x4bc00e8069003e 0xdc010806b0046) (w 0x914066401d807a 0x7c438f873d0fc6 0x174c12e87010e0a 0x47c354401f9232)) (q (w 0x1c7c0dd86928043 0xdec2688705003e 0x23ec31888b5003a 0xdc01e80c900d6) (w 0x9c200ec5430d6a 0x2c44bd88c90502 0x25240f281ff007a 0xdc00e815b03ce)))) (q (q (q (w 0x7e0ea887a803b 0x89a011c00310d9 0x5f425740378006 0x13cc354403d863a) (w 0x182c236403f8d5e 0x7a441a810c80cf 0x1b4c14781b700d7 0x1dd2043c6210d5a)) (q (w 0x1e62023c107008e 0x177a044c5970b7e 0x155c32b842906fe 0x161c3ac84030802) (w 0x7b413e88fc8193 0x18ac03984188197 0x1ce2c385ff01c6 0x136c49487d90fb9))) (q (q (w 0x1f743a5864e819b 0x5bc18687ce819f 0x46e1c9863281ab 0x1c320a7c3650fa1) (w 0x26417641718816 0xe442841758756 0x234200417d86f2 0x1d1c12488fe811b)) (q (w 0x7920dbc81f056e 0x24a20b0c50702c2 0xa342b2414f829e 0x145a0e0c62b11fe) (w 0x159c2ec821f074e 0x13642fd86270c52 0x440dc816d09e2 0x22642d183070062)))))))) (q (q (q (q (q (q (q (w 0x16840c585970c2e 0x71e23986a1069a 0xdba0e5c53d0e11 0x251447f41cf902a) (w 0x83e29d870883ff 0x856214842b0b79 0x19b20b8c17108d1 0x145210fc113021a)) (q (w 0x19c2113c2230f8a 0x254361422d836a 0x142c2a342478d06 0x93631d890a8493) (w 0x1a6213ec5190e11 0xa0e043828181b6 0x502146c5bb1231 0xa3e42282a30c4a))) (q (q (w 0x2843c6429f8c6a 0xbb63068708856f 0x241c26b864b0a1d 0x5ec06b42f591f6) (w 0x135201ec03d095e 0x38c0ba40d78372 0x88c13a846a82eb 0x1d9c384417b82d6)) (q (w 0xc761db8708860f 0x1c22118c2310e11 0x11e4384434d8a62 0xdbe3a6870886b3) (w 0x8ea1cbc50b08fd 0x14bc384423b8a16 0xeae1da8708874f 0xf021dac50b077d)))) (q (q (q (w 0xeec38443b78a16 0xefe29187088777 0x1ba21e0c51f0e11 0x142c23e43db8a16) (w 0x96e285825a87bb 0x1ffa202c7bd0e11 0x20a438444078a16 0x10a643a87088817)) (q (w 0x138222dc50b08b5 0x8e438444698a16 0x11e6285864e8473 0x14da23ec50b10fd) (w 0x142c179447f8a16 0x1116285844485e7 0x1c2202fc50b00bd 0x107c38443e387c6))) (q (q (w 0x12be2aa8708883f 0x217a1e9c50b07a5 0x142c0d244d58a16 0x135e28587f4834b) (w 0x21c2220c4410e11 0xd6c38444d98a16 0x112e225870886b7 0x1ce2067c50b019d)) (q (w 0x187409c84a30366 0x13e41aa830d0bba 0x7c43bb85a90d26 0xa440d782d486ab) (w 0x9d4130856f0556 0xa462bf85d304ee 0x1e02251c8d10d31 0x114415144dd8276))))) (q (q (q (q (w 0x16bc35842398472 0x68c42644e18dde 0xa3413344f18006 0x13ce4a288fc851b) (w 0x157c2ae84e31165 0x165c23988f289c7 0xa5c391846c89fb 0x37e06f82ad085e)) (q (w 0x1d8a14bc77709ed 0xa9c48a450b8446 0x146602880348a1f 0x1e5228fc87d105d) (w 0x182423745238062 0x215409386628a5f 0x95612a82848a63 0xc4c2ab838b0495))) (q (q (w 0x258a142c8fb0c96 0xa1427b830b02de 0x245447e838709ea 0xa4a142c8fb0c62) (w 0x7dc4ab4087810e 0x1a64338883705aa 0x25bc47d85570b96 0x216415186d28617)) (q (w 0x25ec0e2896f0d32 0x4ec09f81e90412 0x185c2cb438b8892 0x13941c587e089eb) (w 0x83c28e438b8ca6 0xe2c2af81c50a3b 0xe74284438b89ca 0x88c3108292873b)))) (q (q (q (w 0xbcc48c857f0da6 0xb0c15383dd10c6 0xa4a284c38b08f2 0x2464390857f0506) (w 0x11e416482c3054e 0xb0c369838b0446 0x130229bc38b08f2 0x14242818537091a)) (q (w 0xe2c23c81c5037e 0x48c34c41c589ca 0x140e16484788717 0x142609f82c308f9) (w 0x200229bc6250d69 0x1e7c380453b86f6 0x22fc378453d8da6 0xe7437181cb093a))) (q (q (w 0xaf21b6c20906da 0x7bc0fb82750f3e 0xdb44a986710ef6 0x12a42e985ab0c2a) (w 0x1c0c380894f1232 0x6b42a488630d6a 0x140c22580f301a2 0x83a15ec2c909ca)) (q (w 0x121a15ec2bd0a06 0x1534280849d09ea 0x19c446d804d0dc6 0x15dc18384710e02) (w 0x824100897b0d6a 0x4fc12e82bd029e 0xb24281844b0276 0x128c189404d89ca)))))) (q (q (q (q (q (w 0x187c40683c88277 0x9dc2cc85750c7a 0x20042ac420184ea 0x18ec23885130a4e) (w 0xa0a15ec37b0952 0x1b2c14982bd0aee 0x11e415381bf0e96 0x34427282890446)) (q (w 0x1b4c48c857f009a 0x14740dfc4e50a12 0x72c18586f08507 0x7a40688914857b) (w 0x6b415e42838506 0x8240f48347084e 0xf7c227835f0a0a 0x1342af81c50ab6))) (q (q (w 0x6fc2728283054e 0x9940098262809b 0x561d480148027 0x3fc12880790475) (w 0x147c37c40798542 0xaac48541ad812a 0x87c3fb8246837f 0xdac32b42098aca)) (q (w 0x4c41608140848f 0x55c0af845b0012 0x223427942658a86 0x7940f4845b0f06) (w 0x228a132c54304ca 0xbf424d84ff02f2 0x99435a41798ef2 0x224c0af817884cb)))) (q (q (q (w 0x125c0e181c882f3 0x68439b888f0932 0xa9c0ff41c38a86 0x24455884b0507) (w 0x116c08681130222 0x70c1cb81790a86 0x70e3f5858682f3 0x23fc4a2884b0011)) (q (w 0x1dc40af810d0226 0xa9c03582a703ca 0x57c098800880d7 0x23ec304845483cb) (w 0x44c094812d057b 0x794088810d10e6 0x201c2b241e58de2 0x67c37b89450d8a))) (q (q (w 0x794088808b03ce 0x1ae132817900d6 0x13f20bcc6b50a86 0x6cc0c941e58992) (w 0x79e2e882d68327 0xeda132c38f0fc9 0x13da02fc0b500be 0x3a42fe430786f6)) (q (w 0x22941f4430b8e2e 0x22c37884a90bea 0x221a3c3f30746 0x2c603e83470162) (w 0x1f41f983b70169 0x70a058c0b10e92 0x1f402f43478746 0x6c00480b107e2))))) (q (q (q (q (w 0x8ea02fc07d0162 0x135c3c281a9027e 0x198432486728163 0xbbc142435f8092) (w 0x25fa142c6a90d5e 0x1ad42da828506be 0x3d43014285915a 0x20c41a9870a81eb)) (q (w 0x18ac01680e10e0a 0xbbe45686d30d5a 0x7a41df850f0541 0xa140e882ef112a) (w 0x1f4063800b0116 0x3d448a4285915a 0x8b40fd83fb070e 0x18ac1f487050ce2))) (q (q (w 0x23ec35685f70eb2 0x152445686f10b0e 0xb8c2a68301050a 0xe8c04583670756) (w 0x1e5c1bd872d0812 0x1f4063801b01f6 0x1c0c02f824900be 0x1f4063801b01f6)) (q (w 0x135c36940f580be 0x11cc0bf85170446 0x1b1438187010de6 0x1cc41d584a90c76) (w 0x1e5c07d83a301ea 0x31c00d8379063e 0x1b4207ac05f00fa 0x2c431580a90e3e)))) (q (q (q (w 0x5cc01f812f0d6a 0xe6445185e5007a 0xfe18b849d06f6 0x12dc113854b0525) (w 0x1c2c36981890446 0x16842bf86230d8a 0x1ad405885591232 0xfc1d0884909f6)) (q (w 0xfe10783170e06 0xf41cc80410241 0xf441eb803f0226 0x83c18b83b507b6) (w 0xc7c20d80f51072 0x22c3cb83790e5a 0x3ec00c80030182 0x17c03e80c70036))) (q (q (w 0xf6333846c8033 0x10ac07380e310d5 0x17fc1f484130832 0x2c04585870bee) (w 0x6c1bc831f0d5a 0xe8c02f80c70de2 0xfcc00c86f900fa 0xfe2f9852e8033)) (q (w 0x1061d1808b0385 0x1e5c1f4837b007d 0x22c37880c3114a 0xfcc02f807d0746) (w 0xb8419983bc807f 0x1f419e800880bf 0x2a600c803f0156 0x1f2c058c37b0275))))))) (q (q (q (q (q (q (w 0xef416f83b7041e 0x1f4057805f068a 0x6401f81290152 0x2ac19d8019021a) (w 0xfe00c803f00fa 0xfc437882e50081 0x643c1803f06f2 0x6b4298892e8033)) (q (w 0x1374249403f8d0a 0x1dc2f883b08083 0xbac42e81c3078a 0x17e315802d00ae) (w 0xabc407817b1021 0x2a62cf881a80fb 0x227a060c8c30dc9 0x1dfc16b40c7855a))) (q (q (w 0x5dc0cd40f58ba6 0xafc47840fb82b6 0x5ce1ec85048243 0xce41bc83ef0b21) (w 0xb8c1d986e482ef 0x684470828e8337 0x89e1e383e8835b 0x9a446f802d0455)) (q (w 0x8b639985bb0baa 0x1b0a034c35d00d1 0x1fe2104c7f70412 0x17ea0f3c12703ce) (w 0x6e60dc81f103da 0x32c0f582410ae9 0x1a9c064856511fe 0x1a32064c12504f2)))) (q (q (q (w 0xd52092c8fb0b96 0x95c1c084570796 0x1fdc12286c504ee 0x4942c387590b2e) (w 0x14c2b342418dc6 0x904382405380b2 0x1540eb822c80b3 0x8b6050891911fa)) (q (w 0x134a120c93f020d 0xff401680e30022 0xea428f862b0386 0x8d611a87d4850b) (w 0x852147c12908a9 0x155c1bf805111f2 0xc140e742e18cae 0xd5a0e7c465042a))) (q (q (w 0x8142834235846a 0x91e123874085df 0x168a180c31f061d 0x1d740634317925a) (w 0x1ad219dc4590b1a 0x1449e43458efe 0x120c1464353800e 0x1282146c6c30d6a)) (q (w 0x45c10943558206 0x1ae270806a822f 0x84e00680990ae5 0x19c21abc0db0e29) (w 0x17521aec91503f6 0x70a1afc0a10b1e 0x894134436b8142 0xc7618e8420844b))))) (q (q (q (q (w 0x231c25981b3031d 0x13d444c418f864a 0xe76328883686db 0x20920d7c1af0451) (w 0xcc14a42298652 0x98431540338526 0x2940854261920e 0x71e0e384fc8217)) (q (w 0x178c1fe83fb064d 0xbac32d83a902ea 0x5d62c385ff0bee 0x1d6a0d1c1a30985) (w 0xb5c4018245061a 0xa562e5860905aa 0x191c48a858b01ed 0x37440585570626))) (q (q (w 0xb1c22684e281ef 0x13dc0dd8294864f 0x159c10a429589f2 0x1c3400883050653) (w 0xe8602880e3081e 0xec60c081870f11 0x87a1dbc73106e9 0x1ad21dec813015e)) (q (w 0xef426843bf908e 0x77e0ef86b4877b 0x99a1e3c2070d69 0xb40a343d184f2) (w 0x97c14943d98b46 0x14c2b786d50302 0x16ac13b8275059e 0x48c3d1869484bf)))) (q (q (q (w 0x43a121c29d0486 0xc0c23740198032 0x10e421a883707d6 0xa7602b857a821f) (w 0xcb21edc0e30c55 0x88c13442d985b2 0x2641f285b0865b 0x6560ca86b487bf)) (q (w 0x1ad21f5c4710b01 0x13d42e341ad835a 0xb41a7822687df 0x155c2fb83030022) (w 0x195c2c387410c56 0x542ce82148023 0x195c2fb83410606 0x1d0200ac5870aae))) (q (q (w 0x159a113c0110ffa 0x14641f3434f88be 0x17d42f6865106fe 0x165c2ab8657013e) (w 0xfc6175885d0952 0x17fc387879b0f29 0xb340bd43f38b0e 0x6fe0df82d482f7)) (q (w 0xcc2196c0a10659 0x115c1c082eb0ca2 0xfec1fe81e28663 0x1c3c109883683c7) (w 0x1ae200ac015050a 0xd2109c0a107e2 0xbac02b81c30ca2 0x182438286e308ae)))))) (q (q (q (q (q (w 0xff42c385ef11f6 0x1bf201ac62b005a 0x115a207c6db0e7e 0xe041f283df073a) (w 0x182438280350dc6 0xd62c385ef11f6 0x19aa1cec5dd11d5 0x27c1a743df926a)) (q (w 0xea437f82150132 0x1be438c86ad0e06 0x85637883fd0da6 0x84e1138213081d) (w 0x1d7447d85cb00f9 0x89e18c807d8b42 0x17fc33e85230029 0x28414240158b0e))) (q (q (w 0x20ca00ac6f1002a 0xe9c2a642858baa 0xd34163889c869f 0xf961c08606869b) (w 0x1be438287010e06 0xbac0b8440f8dc6 0x1c14380838107ce 0x5ca0b8c6e30df2)) (q (w 0x4cc0144173840e 0x4ce22b86e28053 0xf9e380805f0dc5 0x18a009c52d0025) (w 0x45c35e441383d2 0x105a08bc6b70d16 0x1a621b4c31306d2 0x1da437c8369085e)))) (q (q (q (w 0xd5408186890b42 0x10ae427881c8837 0x1f5c234813d0419 0x136c23c814f113a) (w 0xb5445081408897 0x112c15382c70592 0xb2607486d2858f 0x113e3a785c10281)) (q (w 0x113c21382870635 0x73a227c4db0d0e 0x1c0c17081cf91f2 0xc6a170c0510d8a) (w 0xd9c164844f050a 0x161c2be85a10ed2 0xda2142c41b0a86 0x1da414282c90b66))) (q (q (w 0x40c26886f90b42 0xb841b442858202 0xa1410742c98c56 0x1c2c15786ca850b) (w 0x150400a42e18d8a 0x150c14280158902 0xa1608f86f9041e 0xbc0fc88f90add)) (q (w 0x1fbc2c982ab0552 0x1c1411189070b9a 0xa141b4c0e90d8a 0x1be42a186d30dc6) (w 0xa141b38014850b 0x83c08f86f90a86 0xdf421c846c802b 0x15d42008430850b))))) (q (q (q (q (w 0x9fc13dc28504f6 0xf5442d437d843a 0x53c1b282e30236 0x194c3ea411b888a) (w 0x5044b3811c8803 0x11a08ec6e30ce2 0x1a1c0a0441b91f2 0x1b1402d81c50d6a)) (q (w 0x129c32987d50dc6 0x15c2b841c589b6 0x1c2c258807c8863 0x714371805b0d8a) (w 0x542a1881d0da6 0x242c15488fe838b 0x7e42bf818b02f6 0x24642d081f103ea))) (q (q (w 0x1b1438282230fde 0x71425884810a86 0x62e37185490da6 0x1b1438282270e15) (w 0x1b4c0e284b10a86 0x20da0c5c20f0316 0x15c304857b050a 0x71612388fb0c56)) (q (w 0x1fbc0fa81f90dcd 0x1a644618446848f 0x150437880a10676 0x1b4c36282230e56) (w 0x83c00a818b0a86 0x62e26d825a802b 0x1c1200ac11f0029 0x88c063433b8266)))) (q (q (q (w 0x31e36986c50d32 0x86415581850525 0x1eec072800f04ee 0x1504378832d0baa) (w 0x88c2be85790afe 0x1b142c384a91232 0x5436987030a86 0x452007c20f023e)) (q (w 0x172c06d82ad04c2 0xd4431f411591f6 0xabc18985530aa2 0x15d2196c8fb0c96) (w 0x43c1a8c63f0562 0xff41fd832d0872 0x17dc13b82750e22 0x161c0e086090c96))) (q (q (w 0x18aa0e0c0a111f6 0x25c2b9429d853a 0x1b2214ec29d013a 0x1952227c6cd0d9e) (w 0x222cc05b0b8a 0x1c0c22c86b50046 0x161c2ff844f06aa 0x1be208bc117001e)) (q (w 0xd562c3857d0e2e 0xd0402783030651 0x195c2ab85870bee 0x1bd41f886d88607) (w 0x9c2194c6b50606 0xcfc0a0824f0422 0xc0d5832902b6 0x155c213874f0002)))))))))) (q (q (q (q (w 0x17fc2be8103042a 0x26404f808b0b0e 0xf7411a86f106aa 0xb22108c545001e) (w 0x84435e86b90cfa 0x161c2ff81170da6 0x45e00783dd046a 0x81c48a804b0b89)) (q (w 0xbcc26d815d03d2 0x23ba025c00f07ba 0x11240c5863307aa 0xd5a025c04b0423) (w 0x844345424f855a 0x5fc369804b049e 0x45c00783dd0aee 0x11cc1a488368097))) (q (q (w 0x1c0434c83f1082a 0x15cc38188fb0c12 0x18ac04f809900a2 0x1b8c2a286f10502) (w 0x1b4c00785a10c46 0x148427e42118096 0x1b7436d818908e6 0xe8c254863b00b6)) (q (w 0xa9c48b41898842 0xf54193855d117a 0x1d3c2a2840705be 0x1ad2127c4490842) (w 0x844224824f0312 0x45c222804b0da6 0x472025c6c5001e 0x13408d8205040e)))) (q (q (q (w 0xf7411a82f30096 0x9740634117801e 0xb2208ec9190afe 0x1be42c385ff01d2) (w 0x62636986e304ba 0xe8c103c0430a2d 0x846254863b0842 0x88c10884490239)) (q (w 0x12c08b81890da6 0x2024138404b801e 0x57410b81e903ba 0x174c2bf808b0532) (w 0x20ac1d486010616 0x1bc437c817f01d2 0x136c17985770a8a 0xf743a98339063e))) (q (q (w 0xdc432241178d8a 0xe8c0c583f705be 0x1ee420c808b084e 0x170c2be85ff020e) (w 0x3a42dc82990de2 0xc5418f857702fe 0xf743a9833509b6 0x1b4c08b86f90446)) (w 0x3c1ee87530672 0x1178096 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,126458468425862),(7,15503671327),(8,396364598112149526),(9,6287799533827022899667315317899304),(10,129208119935007),(12,116012369576095),(14,963884132261617799),(15,562982392370176047),(16,131951999451169),(17,1053944579668435079),(19,72845861093901949281116299),(20,3732379362683433193840726416425094),(21,12282224775),(25,1414163272303001611),(26,594273482779907742002999197727),(27,1035930730847658123),(29,131956831871110),(30,106394770266964405961097232),(31,76170370235876478154375255),(32,76171219020333935068840108),(33,128658296430691),(35,117578587760862821385158673),(37,76473450349112608841531423),(38,139104395567159),(41,213860313587730),(44,1080977172480778272),(47,282281462117727569246406565910),(49,11812552750),(50,9298244509318174343337),(51,4169432585602509176864),(52,7674768884199026991240),(53,571984822147315738251050770478),(57,409868250168680467),(60,66497856896849516015362163),(61,103366643605651),(62,37783175091508114692096032),(64,7933045805483658739859),(66,64382089098022985047105672),(67,777497073694125312279914463259),(68,936862529195171882),(70,26901403531150036876476422),(72,963870386419859479),(83,62128514359325),(84,1139543212648259791),(88,119860794458144),(89,118207768879242),(90,1499250),(91,14429708435),(92,139103053766684),(93,102816619511959),(94,14429708423),(96,9335110967620082983114),(98,76473450479738995181224081),(99,11585393047886317379615),(100,3357663236025424748566),(101,25841274978329),(102,76473450479735695975235728),(103,76473450479729096623521907),(104,33),(105,132503701938349),(106,4132543599405718667321),(107,33853944816841031007215656),(111,3357667741823739887645),(117,1824007880823758854),(118,120960977658003),(120,27202970889757340920266758),(122,1950154857059385376),(123,3394610770116144783389),(124,129205167079599),(125,71032730817071915745009831),(126,100615985537177),(128,11677589535),(131,1288047087694594070),(132,10738720791),(133,716158662683549841),(135,1010265470147132339188943552534),(138,265742616732360733),(139,76473450479716998035275807),(140,50033617788953),(141,9335137998014543954035),(144,102816485187731),(146,131945422250016),(149,88521356574736),(152,103366643671187),(153,1585380326116130848),(155,13578424996245335941165),(156,222104838832168),(157,119857237065760),(163,31131758528153741401669642),(166,164380478373928),(167,1139543212648005808),(168,14698537099),(176,8892267506062165672111),(179,1612345298024603689),(180,108816532138533191454097478),(184,7140255032426420600262155014176855),(185,1085497266796880017),(186,34760417753075173088813062),(187,1139539913039601871),(188,69823362131476081516896302),(189,777461105199508220569635397678),(190,1053962173465280683),(193,32340684347767820887670790),(199,60149737269758787654810196241998233606),(201,10994750418568285085706),(202,102815948431406),(203,13356005721448724906026),(204,1085496717980590253),(205,9335038907826619105480),(209,1062978719373975691),(210,1058448728984215667),(211,76473450479738993033724076),(214,15772114990),(215,282267558142474281625288245266),(218,12987588742385466867729),(219,123617277250579845555224608),(220,4575283464424284102703),(223,4126073443763190756662075085896029602092220448),(224,4442157222667871022007485001367583),(225,47834259308566),(226,37782141952242795474575382),(227,307043890308155370335036063782),(228,9298240006267967332527),(229,1761394),(230,1135037413930401981),(231,2170448111944382088586030362058762),(239,96768433111086),(240,72844680538322124993282214),(241,55497418989722276192733245736657444934),(242,4612203994514123972650),(243,508957339186233361),(251,1441182120080048145),(254,33851841631294956146851856),(255,100065759166496),(256,61484056214734356912435675570136080428),(259,13651644583309428277298),(260,594266230589977039943995088928),(263,1892466),(265,39881505337842624211369948195810705439),(266,57494912166266088619602090161320173600),(268,146093548989188213655050731526),(271,1245217),(274,11437499269896189689875),(275,37783175123059150875451424),(276,13355924648407215857675),(277,34456525938062699905761286),(278,282276625233717865230715060255),(280,102816485367922),(282,9335137998015014060238),(283,132503433502889),(284,846779546027999346),(285,819754100241612915),(288,122414291183444772564230166),(289,15704342561),(291,4169319977468205203487),(292,126458199982195),(293,940872212995096054234085949512),(294,8539201487027624505849935621881896),(297,132505379922118),(298,103916265455784),(299,131955220480032),(301,1139540462862499955),(303,8783060808604306422306838868664338),(304,18136064266755552825303066),(306,202317723697169),(309,102816619511975),(310,119857371365409),(311,12282290335),(317,871547569503612963707502723097),(318,16443531378),(319,2103172047373022330904),(321,103916063883296),(322,1585335793613381664),(323,517964540790104090),(326,72544035498902454085812246),(327,7140032164530808098789581640097824),(328,1072173342002614473207792746519),(330,8357263914729320154784309212217376),(331,1914091971287842864),(334,123615579906902095955222538),(335,12550791338),(344,14020088509751536082989),(345,12282224787),(346,8782565635006407011434389515264029),(347,62675854024727),(350,9298086840444423692320),(355,6490997543674864580005452604923936),(357,1135009922515615900),(364,12175256455500754657290),(365,3283907800872843280408),(366,121510666248348),(368,11585690285458971910170),(371,37783175096029308653264927),(372,68723436552224),(374,102815746908274),(375,1085495067505189033),(376,12027736552154121953286),(377,76473450479738993033724019),(378,37783175028475312430604314),(379,8560329705973458714759),(383,70730646931632093517660294),(384,14698537035),(385,2332702436106670014641409596997638),(387,1657439569421631536),(391,14698537162),(393,6174670880),(395,1918673075940574355474),(396,563012079788089376),(397,1892438),(398,120960977657970),(406,309519467601783337173895249952),(407,32039633637626512138633226),(408,3925396716716939097659451161432157769588539423),(413,1585399024054927392),(415,1085468127255675049),(418,11140472878),(419,116004315774998),(421,6774587279018832520536411041497158),(422,9335137998011993661554),(423,9335156015710917484658),(424,556765093148038592857324728298691208052776),(425,1139513522344140947),(428,129208120270962),(429,9334894770645156020338),(430,79172420993056),(431,26297162157928485549760538),(432,130307833077937),(433,132505983983792),(434,1139543212648112304),(436,594266229224936005532985327647),(437,391858252256043039),(438,517972787999858726),(439,842271545871089778),(441,1085485721589465289),(446,479138344144788212646853769449218075066400),(450,1657386792527716369),(451,1855545174051389472),(453,1277985),(454,76473450479738993235148974),(456,846779546565206150),(457,9335137990317962666160),(459,15705333875),(461,132503232192687),(462,35364179619045444489150503),(464,826972057125648349528668233755),(466,12765628834200219279389),(467,139104664330354),(469,120410819158130),(471,1441251946517626912),(472,17833574512392270791196678),(474,963886882650996851),(475,116562125734033),(477,120410684416114),(478,1761313),(479,132502560841774),(480,134704335839346),(483,132503030603822),(484,112443752373284640605503538),(487,927841589400092719),(488,1396146123604959254),(489,70730241085243671257890931),(492,255031365899542451259168743442),(493,409845160357314579),(494,15436898419),(495,517972787932479537),(497,846779546028277874),(498,4169446102449443758159),(499,569514681957248100459239170070),(500,1540279456911474710),(501,1612416774937829446),(502,1540278906820018198),(503,3800470679781707800623),(505,2332739575214543080372216564695046),(506,14430036127),(512,9335137998014544150709),(513,1585317101915709472),(514,1139540462795399282),(517,120960977100914),(519,8855491124151858085975),(521,11408908334),(523,1558296054712582170),(525,963203790937091816129009164298),(527,8633918495293162176626),(530,1053962723422486666),(532,1139531115939823730),(533,1085480771639361567),(536,1824001281874870282),(537,14362001441),(538,224308761436232),(542,16912711773),(544,8338914725096383201394),(545,132502896582791),(546,1139543211574403187),(547,121510733349021),(549,626470506330044350029915988083),(550,139103053611165),(552,842269349062525062),(553,109412029908202684592807978),(554,106394770212927811797835808),(555,1585329197416046624),(557,842273197621600371),(558,12765628834750780792858),(560,12618090908207934595091),(561,481935743771099215),(565,6368939076971017257972522568499240),(566,193520221159456),(574,1139540460714754163),(575,76473413581726354863652979),(581,13208332681419566997542),(583,128108608487631),(585,76171219020333934464827560),(586,481918149437308975),(593,14631010397),(594,108816532138533191453835302),(595,1085497268072161425),(596,420),(598,70730646913613844503167147),(599,102816619511922),(610,1058470170803527819),(616,1294369),(617,30830486416546749686562822),(618,1103481976277581939),(619,842273197286113395),(620,986405979695497331),(623,1085496717980688557),(624,118210050777247),(627,1080994218401956027),(628,846816880043695580120248672326),(629,103366957998188231465033759),(630,9335137998015282348220),(632,1058472368484507787),(633,100065759068192),(638,517973337956999210),(645,4243233054552609906714),(647,12683968544),(648,68722698223645),(650,63779392602162),(653,132503030833198),(658,106394770266968804477763616),(664,12214255649),(666,138553096110173),(667,12684992558),(668,517946396431958042),(669,14832771104),(670,91282385720906767338438703),(678,132505379938511),(681,68726725247035),(683,6174736416),(688,9335115471769533120691),(690,30790016974870),(691,213856219643910),(692,10201014327),(693,216055242899462),(694,218254266155014),(695,213308745809960),(696,222652312666118),(698,224853617901608),(699,1139543212648317098),(700,3449143),(701,1842004685268148230),(702,3514655),(703,3547451),(705,3186959),(707,428),(713,409860003831472150),(714,216057524879400),(715,424),(716,220455571390504),(717,3187043),(720,416),(721,26391433527334),(722,83016886444082),(724,3481903),(725,3547439),(726,569517707961641409315949715604),(727,14429905055),(728,123624987840968476690931730),(729,16913219677),(730,131951059410991),(731,13208332681418425950255),(733,3547447),(735,3481963),(736,139104060407989),(739,108202661326189092844003375),(740,16443400371),(745,3547457),(746,10551929453568162258970),(747,139104060407869),(749,3318087),(751,224306009833544),(752,396364600662482975),(754,9335151511563212128460),(755,14020088508102268911676),(757,1612416773058781222),(759,3514703),(763,3514711),(767,3514715),(771,3948067152569081397327),(778,3449191),(779,3481959),(784,128655344123947),(785,3416427),(789,17594266632214),(791,1441184320109936669),(793,1139544862318485724),(794,11745444009),(795,1657386792527913033),(796,14020966716625668972576),(797,3449203),(801,1080994218401956011),(802,1085497268005109960),(806,8486186851289478258712),(810,481918149437284378),(811,5906235424),(812,2170366398229017461856369264246802),(814,120410483581133),(818,1585335794418778144),(821,517972787932479526),(822,10604445729),(829,981868287690743863),(836,10604478497),(840,96768365748270),(845,1139543212648366256),(847,113260301500449),(848,58830449360938),(849,1179681),(850,126454441230369),(857,414375150143012893),(874,117276946601783268303298598),(875,120410953302175),(880,819734300642893855),(885,132505044328583),(886,50033148035101),(887,14429708426),(889,517972787932512298),(899,2515296122368783587787465577086982),(902,1504246261309063238),(903,50032946708506),(904,986336702744494102),(905,13893189833),(906,32989308600346),(908,1288149352678932502),(909,11437373171306787553299),(910,3959816221),(911,62126433886240),(912,517946946456313882),(914,87971601784979),(915,12987642854858214735904),(916,68725382578205),(919,30789479956497),(920,116562259992721),(921,3547423),(922,37480722275694266527842348),(924,11142297321521979711530),(925,13893156945),(926,1441214006924009504),(927,62128313196576),(929,175932061483063),(930,87971601784967),(936,1139543212648366288),(937,1139543212648317130),(938,139100771729565),(939,10671562897),(940,3514721),(943,9335038907827156017351),(944,139102919450829),(946,68725584314442),(949,118211460325577),(950,127005875364010),(951,8634112154473641828406),(953,1085497268004847784),(954,1751932692720738310),(956,127007553347719),(958,596758434119240261596547211430),(961,1302561),(962,1053945129088696458),(963,1441220603993653277),(964,1918659564040838266886),(965,747805852612901954708832616486),(966,933974),(967,1035945575932575878),(968,1053962723153600659),(969,100615985488010),(970,12765664862997775466522),(971,114363102060679),(974,87421443293329),(975,91277847448039477437923375),(976,132505044304017),(977,10671595665),(979,87421710966839),(981,70730646913613845308473515),(982,11409866798),(983,68725584363552),(984,85768014127131),(986,103367400792108542871592982),(987,13892198475),(991,14026506272),(992,12684034080),(995,12322934004626561294410),(996,1499222),(998,1049465171377447046),(1000,9335137998013873062076),(1005,13429788193594314154028),(1007,132506990485703),(1009,62129386946608),(1011,130305953980587),(1012,1630361895557636173),(1014,9335106446426121814154),(1016,132506990739537),(1017,1139543212648169641),(1019,62126165450784),(1020,1585329197415661585),(1021,11437499272096421175334),(1024,14831714336),(1026,175933739204640),(1031,1441220604195176480),(1032,1441220604195110944),(1033,10671538209),(1035,68725584298016),(1036,842273747645841542),(1038,13825605663),(1041,129207314800733),(1043,10671595673),(1048,2877899250978227568646),(1051,224306345467980),(1052,1053969871657287846),(1054,213308745850927),(1055,1824007878944710662),(1056,1441184319908610073),(1057,222104838873135),(1058,12550840490),(1060,1085495618804785327),(1061,10671562899),(1064,1053962173465280650),(1065,71032730812578761746538634),(1067,109413622153383),(1068,32438814507037),(1072,269898132273184108093777444874),(1073,1139543212312354989),(1074,98416425255046),(1076,6125438744705404038538038238920710),(1079,139102919409821),(1081,963870386017198219),(1083,13577312602188029493265),(1084,12617969311018801094687),(1085,68723436568618),(1086,343),(1088,986399381686542483),(1089,139102919516373),(1090,98416962125958),(1091,13825605713),(1093,9335151511563211866284),(1097,127005405601927),(1099,1139540462124204220),(1102,1139544862318485692),(1105,131957033410728),(1106,14362542169),(1108,1053962173465305226),(1110,10604380193),(1112,13825605679),(1114,87421443252359),(1115,15772377295),(1117,1540278906014588953),(1120,11812593703),(1122,1058472370632253579),(1124,842273747646120104),(1125,70730646931628243616350342),(1126,100617126535303),(1127,114363102224523),(1128,14630494237),(1129,11437499272096421175318),(1130,139100771754162),(1131,8486430115490425069607),(1133,126456051392551),(1134,1085495067438088337),(1135,11437373169657520111647),(1139,10671562887),(1143,139102919475357),(1146,132506654728361),(1149,413),(1150,3758489632),(1151,4026990624),(1152,68723436617760),(1153,8634058125025498710151),(1154,70730646931628243549544618),(1155,32989308665882),(1157,7504798597241389314228625806295080),(1161,1360149213027319846),(1162,4026925088),(1163,11878760480),(1164,432),(1169,222654258995218),(1176,846779546564903046),(1177,11812519982),(1180,8671005662968670707846),(1181,16106790929),(1184,13824811039),(1186,12215058489),(1192,9664077871),(1193,1441231049622675488),(1198,225330477396380492665574211590),(1208,1842003587367272488),(1211,111829881506892948957519927),(1212,9298244509318241558704),(1216,128655343083563)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568064,get4 s2568064 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568064 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c1a08ec3730335 0x3435084b300e6 0xf8416d415d8b26 0x121410a808d061a) (w 0x153417286570786 0xcac1ba837906f6 0x1854311815d063e 0x1c3c006857d0bfe)) (q (w 0x161c23984a90b42 0x1c0438180e90b26 0x13bc00781030df2 0x1b4c08b804b0a92) (w 0x112442c8698811b 0x5043b985c103d2 0x1884263833f10c6 0x1c0c35084b302fe))) (q (q (w 0x36c05c842282bb 0xb9416c81688173 0x15b41bc86190bd2 0x27c04c80310ace) (w 0x47437880b90c56 0x10241b384ef063e 0x23fa018c4a90c2a 0x31c10084490bae)) (q (w 0x5740c284c70d8a 0x188c01886a10966 0x168430a863b0afe 0x1c0c23984a91232) (w 0x13bc2a4800f0e02 0x45c369808d088a 0x5d43e440318096 0x1b8c38c86c5001a)))) (q (q (q (w 0x15f408186f90e02 0x236007804b8b0e 0x27e37c83690dc5 0x236018808d04ba) (w 0x64208bc09907e5 0x159c2d382910e7a 0x25c01782ab0ae2 0x1f2436285390e42)) (q (w 0x1c64074800d022e 0x246408186f90e0a 0x161c2be88fb0b96 0x12c4018808d06ce) (w 0x91c362408d8da6 0x1b8c19886f10a8a 0x182438286d30e02 0x161c2fb85ef11f6))) (q (q (w 0x45e20484b1116e 0x45a08ec1fb03cd 0x2360468031001e 0x12e007825d0095) (w 0xc4025809f0da5 0x26418186f88097 0x1ad437882150022 0xec00580230a8a)) (q (w 0x40c2c385ff0afa 0x27e0078031011a 0x63441881f70431 0x25c2858539030a) (w 0x1c6436280e9013a 0x172c08186f90e06 0x1b4c2c3857d11f6 0x2340258367013e))))) (q (q (q (q (w 0x151401a86f08097 0xc4007870104ae 0x10fc14e8604813b 0xf2c08a82290fd2) (w 0x95c362847308ae 0x1c0438187050dc6 0x27436988fb0c12 0x2342d086230a92)) (q (w 0x12c204800f0062 0xaa40b38860813b 0x1fdc35084b5009e 0x1c1431084730e3e) (w 0x12a430a87010e06 0xec01186d30d6a 0x102400785a10c46 0xccc2f2409f86ce))) (q (q (w 0x145c29383a3083a 0x11cc11184490a26 0x1c0438186c5018e 0x24642bf84a90c76) (w 0x23404e809f0da6 0xc6025800f0062 0x15140a1848b0de1 0x7143e4404b84e2)) (q (w 0x11aa046c6e30116 0x12c10b85130a52 0x15fc254863b0c2a 0x35c2a7404b9232) (w 0xcfa04ec46b0a1a 0x8740a0887b02fe 0x234025809d047a 0x12c41ee81d10332)))) (q (q (q (w 0x24642bf864b09de 0x182437182850e02 0x203c0b58273055e 0x40417488fb0b96) (w 0x1f2025c70b0dc6 0x1b8c38586c500b6 0x12c401886d30096 0x3a417a404b801e)) (q (w 0x23638586f90b66 0x12fc26388230aa5 0x1c2c157808d0672 0xc400783dd0da6) (w 0x233401d404b8096 0xba435a86c503d2 0x1c2c3828319044e 0x12c4018800f0da6))) (q (q (w 0xc4385404b8096 0xac41be8512813b 0x61426784b4813f 0x9ec294827e818f) (w 0x24c087409f813e 0x151413f85750de2 0x9742898551043a 0x1dd404780468127)) (q (w 0x9fc2b781fd0cb2 0x2403780930a52 0x12a431d81d1119a 0x11e12e816b03d2) (w 0x38410e8147062d 0x188432a849501ca 0x11a047c7030d6a 0x97404f86e302a2)))))) (q (q (q (q (q (w 0x23fc0b584a90c76 0x7f2023c2e9055e 0x9d4072856f0836 0x74402386c505c2) (w 0x188c0b580c7011e 0x17dc3ac864b0afe 0xba404688ff0afa 0x23ec23989190b42)) (q (w 0x13bc38087030b0e 0x12c369809d055e 0x10d2023c00f0062 0x179c0db84c90c6e) (w 0x18c438087030e0a 0x203c0b588fb0c96 0x172c38582af05d2 0x3c369804711f6))) (q (q (w 0x1a82018c04b0062 0xf2414584b50fb6 0xaac2ba862d0c82 0x11e254863b0552) (w 0x11c0b6816506d9 0x12e23988ff11fa 0x2361c083a108ad 0x23e36980e90df1)) (q (w 0x70c17282530dc5 0x2d436280a100be 0xf62049c7010812 0x1c7c0f882a90556) (w 0xe1a04ec6b50c42 0x21e441b883103f6 0x2740e880230d8a 0x544004800b0af6)))) (q (q (q (w 0x3943e386e30672 0x17bc47d831f01c2 0x24c38285870bee 0x102c1d183ab0de2) (w 0x1a6422488ef063a 0x36c380870b0172 0x3c018808f0da6 0x24e01880b4811f)) (q (w 0x276398876b05c5 0x136c3a883110c89 0x2e601881ca813f 0x31e11a83eb0ea1) (w 0x1b12011c0230d69 0x24c3158031056e 0x5cc35a408f811e 0x1b1413088fe81af))) (q (q (w 0x5ac04c81ae81b7 0x18ac38a890711fe 0x97405c86f105d2 0x1be415780e901b6) (w 0x26604780310da6 0x1c0a05cc2b91229 0x17c37188b70382 0x102438086c50142)) (q (w 0x24c36981cb0de2 0xc404c800f011e 0x11341d386328063 0x8143f983650a9a) (w 0x1be202fc34d0282 0xc2047c7010f6a 0x10441f64031823e 0x9dc0fc82d68127))))) (q (q (q (q (w 0x69c0de814e8133 0x245206dc38d0aee 0x38647d8631052a 0x9a2072c31f0de5) (w 0xe640b040e99182 0x12a42bc80e88203 0x9a4115826681d3 0x41c016814b00aa)) (q (w 0x1612016c7330b76 0x302081c05d0ad6 0x1c4200cc3390032 0xbac1a540c18116) (w 0xff41fd838108ae 0x43e3a28008820f 0x1bc208ac5b30675 0x12c437681cb020e))) (q (q (w 0x161c3ac83810bde 0x43e278810e820f 0x145a08bc1770491 0x27c1bb411f88ea) (w 0x54e0a986b4813f 0x1ad20aec1a10d69 0x57c35a415b82b6 0x5560aa86b482bf)) (q (w 0x6a20b3c2050d69 0x744106416983a2 0x5ce0cf86b482db 0x1ad20abc1570d69) (w 0x77435a41758406 0x61631a86b482ef 0x1ad20c4c8490d69 0x7443f6418b88b6)))) (q (q (q (w 0x64643186b4831b 0x1ad20ccc8530d69 0x744179419b8eda 0x6861c886b4833f) (w 0x1ad206dc1d101b5 0x9c35a41a7846e 0x6a61f186b4804f 0x107a0d7c1d10f09)) (q (w 0x224c35a41b783a2 0x7060e884ac837b 0x1ad207cc0f90d69 0x110c35a41c391ea) (w 0x7760f086b4838b 0x3320f0c39b0d69 0x74406740cd83a2 0x79e48286b4819f))) (q (q (w 0x1ad201bc0370d69 0xa7c35a41c98392 0x5860b086b483f3 0x1ad20fec35b0d69) (w 0x34c35a420388a2 0x81611c86b481a7 0x1ad2106c4f10d69 0x1ac35a421189c2)) (q (w 0x3d607a86b480d7 0x1ad207dc0fb0d69 0x744146421585de 0x68e0d186b48433) (w 0x1ad210ec1d1058d 0x3a435a41018202 0x7460e8844a81d3 0x1ad2087c10f0d69))))))) (q (q (q (q (q (q (w 0x17c35a42278856 0x8a61de843280bf 0x5e03680170f99 0x1b6238897706b1) (w 0xd12115c0310d59 0x16ec3fd88fd0286 0x8e63d382379232 0x130402e84c704c9)) (q (w 0x34017817f0b06 0x52c39c82690daa 0xd9c11c81f10e7a 0x23ec31885cb0446) (w 0x3648c85bb0b56 0x1a640068827043d 0x1be43828701014e 0xc412e81170da6))) (q (q (w 0x1cd2006c3dd0456 0x1f8c27b82ab093e 0xf2c11b817b122a 0x97402c82570626) (w 0x1b8c1c087010962 0x15fc47d86310e0a 0x26c2d8402f9232 0x5c40478321106e)) (q (w 0xbac18f886f0df2 0xbc114838b0f8e 0x161c30485ef0bee 0x1c1438088fb0702) (w 0x152400686d30dc6 0x8343778248801b 0x9741ee800d033e 0x4ac086400d8456)))) (q (q (q (w 0x23f431781fb005f 0x6202ec8fb0b96 0x29c1ae86f9025a 0x15a44138699055a) (w 0x1b4c115878300ba 0x6ec39a40198e0a 0xe141ae849f00bb 0xbc03081fb10ee)) (q (w 0xc4c31881070796 0xe0425888fb04ae 0x342a487050dc6 0x1e0c00c87010456) (w 0x1c9400440198456 0xbe089821f0e8a 0x2344359817f0825 0x1be434c837b01be))) (q (q (w 0x1b4c054805f013e 0xc4c0f1870c80bf 0x35c33883830cae 0x17bc1758409080a) (w 0x200431940618b0e 0x8d4063827d06f6 0x12c4254861500c2 0x17c37182eb09b6)) (q (w 0x72c3788701005e 0x34115825d041a 0x13b202fc019009a 0x7a41ca8915054e) (w 0x121c24e869b0ea2 0x18638084a90c2a 0x12a430a85c70f19 0x1c0446d80610dc6))))) (q (q (q (q (w 0x36c238800d04ba 0x27a006c01900be 0xfbc37140618732 0x8a438086a300c2) (w 0x17c06d8471001a 0x1d5c1ae400d8032 0x6638582af0e0a 0x48c02fc8270d31)) (q (w 0xabc2e587430032 0x8ac369870b11f6 0x8340174019801a 0x1860848266805f) (w 0x1e32047c9010e15 0xbc38584b100fa 0x974115800d0da6 0x102c094810e8137))) (q (q (w 0xcb421385b3087a 0x1c2c258825d00fa 0x17a04fc3fb07fa 0x9d404f80a78e52) (w 0xbc04d808f0ad2 0x1c2c369822b04ba 0x88c00f402f801a 0x165430d84a508ee)) (q (w 0x9d436a81eb0b36 0xabc47f82e904ee 0x12a430a89190b56 0x24642dd8060803f) (w 0x40c005800880c3 0x1b8c0c388c50216 0x184168825f0b46 0x48c093871b0d32)))) (q (q (q (w 0x44c1de82290d46 0x16ec2bf8743003e 0x236c47d89190b96 0x1c2c38082af005e) (w 0x3400c84ef0da6 0xc4258825d0456 0x3604588128017 0x159c30983ad023d)) (q (w 0xcba00cc5750ade 0x40200fc76501ce 0x28c378402f878e 0xaa40b2801280c3) (w 0x23fc47e87fb0556 0x4e11189190b76 0x9dc13a817b037d 0x15fc31d807d0026))) (q (q (w 0x23ec48c84a90b96 0x254342407d8446 0x2c00a86ac811f 0x12c403e86d28137) (w 0x26c3c1800b0902 0x9d4155824c80fb 0xc6438f84a904ee 0x120425887050fee)) (q (w 0x1b4c111807d0016 0x88c00685648137 0x15c41d68516813f 0x9a42cd814908ea) (w 0x60400681390ade 0x15fc31d82930066 0xb3c13b82750b76 0x88c04f89190952)))))) (q (q (q (q (q (w 0x1ab404d82290da6 0x2c00a84810962 0x7ac485400d80fa 0x18bc38e827704ea) (w 0x12c42a4821d0d32 0x18ec47d85cb0902 0xec204dc2230952 0x9a4038854100c2)) (q (w 0x21ec0f6827503a6 0x1c2c1708811101e 0x172c2dd857f0136 0x1b4c11188fb1232) (w 0x3403e800b04ba 0x28c0a4826880c3 0x162409180ee80e3 0x241c01980710ada))) (q (q (w 0xeb4293889d054e 0x18ec28b806d0a26 0x246425485bb0afe 0x36c23882230452) (w 0x3403086d300fa 0x62006c00b002a 0x9dc13a80330302 0x1c2c04f82af10f6)) (q (w 0x15fc31d80710d5a 0x12c448c84a90b76 0x1b4c00682230452 0x1f400580150902) (w 0x4b4439400d80c2 0x660608110802b 0x2e005800d041d 0x24642bf80870e41)))) (q (q (q (w 0x1fea006c2230016 0x12540a5879f059a 0xab402f40338446 0x3c00685690d5a) (w 0xed2007c4810026 0x23bc07f83d70106 0xf3429540138892 0x4ac0fd83ae80bf)) (q (w 0x1d0a030c0f3104e 0x1a64156835d025a 0x172c12e810d00c2 0x1b4c01886ad11f6) (w 0xd42030c0d10e0a 0x1b641b83fd07f6 0x23741cc801706ed 0x11cc100804a802f))) (q (q (w 0x3415587030e02 0x1854018854909de 0x12a431d85a10c46 0x3c030800b0da6) (w 0x3e11586d30f06 0xddc12983610809 0x6143d681e710ae 0x2c12e87ab00c6)) (q (w 0x1840e5820f009a 0x22ec41386848097 0x17dc38086e305d6 0x72c378820f0b0e) (w 0x18e007822b0096 0x195c21b843b01a9 0x50c1c184890626 0x23fc49987570ce2))))) (q (q (q (q (w 0x172c30a81e90e86 0x12a4175871d055a 0x1c04371869911f6 0x83c27786d300c6) (w 0x12c03081cb0de2 0x1ab2007c00f0456 0xc40078113021a 0x7bc3d18670801f)) (q (w 0x14c00b86e28097 0x1b5409682210396 0xab43178743092a 0xcc338804b0d32) (w 0x236c38081e903de 0x1b4c115825d0a7a 0x23ec2e5800f0e06 0x2c48c85bb0b56))) (q (q (w 0x4ac084401780c2 0x24642dd872f11a6 0x4e407586f88067 0x15a413b81290026) (w 0x150437880710066 0x142c15382ab0552 0x8ac018800d0446 0x16ec00787030da6)) (q (w 0x3cc00b800b1232 0x83a019c017041e 0xcc34c82ad001a 0x5e01886d3002e) (w 0x24642d5804b0a79 0x88c16784948067 0xe2c019820f013e 0x2c00b82430da6)))) (q (q (q (w 0x1bc2007c22b001e 0xabc38540178e22 0x3c01886d3001a 0x3e007870a801b) (w 0x10e40e5806d0de1 0x166431e805f0aa2 0x1d5c053867103e6 0x203c3a1827504ee)) (q (w 0x1c0c00782af05d2 0x23ec32585cb001a 0x34411586d30016 0xea006c6c50017) (w 0x1e4c088400f8046 0x32018c1510047 0x34115802b0076 0x54415980088067))) (q (q (w 0xac115800d0002 0x342a1800d0456 0x2452029c6e30097 0x7ec13282e900ba) (w 0xff4056879d0ce2 0x1cfc45286d307f6 0x1824318813300a6 0x1514378804b11f6)) (q (w 0x176258822b001a 0x1c12007c543001d 0x3e006800f00ba 0x9fa02ec5450019) (w 0x91436983ff0556 0x1c7c39f87e302de 0x2c02983810fee 0x3c0f8805d0de2)))))))) (q (q (q (q (q (q (q (w 0xe040f880e0801f 0x3e007870480a7 0x3c29885430065 0x7ac13d400b8016) (w 0x24ca007c2e9101e 0x8ac00583c704de 0x68c0114033801a 0x8ac02584db046a)) (q (w 0x12c15e40238016 0x17600680fd0f92 0x151437888a50031 0x17602e8019801a) (w 0x23ec02586090e4d 0xf74011805d80ba 0x8e1158033001a 0x1a6417583df0e39))) (q (q (w 0x1c0c36986e30e02 0x3f42a286f10096 0x8ac0118019001a 0x56c0d587ac8033) (w 0x64400c80010006 0x174011800d0016 0x44200cc22b0066 0x32c0074023815a)) (q (w 0x1b4c37186850e16 0x161c3ac8023001f 0x2c06d88fb0b96 0x64006804b07ba) (w 0x6e416a40338456 0x210425c80470646 0x260423984fd0196 0x1b8c38086850e06)))) (q (q (q (w 0x2c27785490da6 0x165c2df88fb0b96 0x8c00780230096 0x23ec2e585870eb2) (w 0x6400680330096 0xac000400b8456 0x2c2a1800c801f 0x2c3c1822a8017)) (q (w 0x2c05a800c8017 0x2a006c2890017 0x3e40054019835a 0xce26b800a8047) (w 0xc4a023c4d51115 0x1d7c12d84270e76 0x9243b0888309ce 0x158a025c0190016))) (q (q (w 0x23bc3b085c909ce 0x2c16287550892 0x96c213813280bb 0x23ec30484fd098e) (w 0x5fc38288830e02 0x84c01a870080bf 0x1c0c02f86f10d5a 0x23bc3f38560806b)) (q (w 0xb1443787550892 0x12c01a405f8016 0x17402f40358032 0xd600c80350d12) (w 0xd4025c1f90015 0x1c040f2870a806b 0x176381870502fe 0x7e2030c3bd0491))))) (q (q (q (q (w 0x2c01a801900ba 0x18e117800a806b 0x2a036c2310015 0xafc00540718582) (w 0x20e0ce800a80fb 0x2a043c15d0015 0xa8c005409b86de 0x28e150800a813f)) (q (w 0x2a053c2c50015 0x65400540c1854a 0x32e0b9800a818f 0x2a068c2330015) (w 0xb0c00540d58536 0x36e176800a81af 0x2a06fc18b0015 0x66400540e1831a))) (q (q (w 0x3ae464800a81cf 0x1e2a077c8810015 0x235400540f3801a 0x3c600680f081f3) (w 0x2a07ec1a10015 0x6a400540ff9262 0x40e165800a8203 0x2a083c1af0015)) (q (w 0x13140054109836e 0x43e257800a8217 0x2a05dc0bb0015 0x9ac005407b80f6) (w 0x47e0d2800a822f 0xad2091c7550015 0x7740054127801a 0x4b6098800a8257)))) (q (q (q (w 0x2a098c4df0015 0xdc00541338882 0x50e0e4800a806f 0x2a00ec01d0015) (w 0x7f40054149908a 0x596101800a82bb 0x64a03cc0790015 0x34c0054171801a)) (q (w 0x5ce102800a81a7 0x2a0bdc2110015 0x5e4005406b80d6 0x3ee07d800a82f3) (w 0x2a0c0c8190015 0x3411641218242 0x2e1a9800a830f 0xb20c5c00d031d))) (q (q (w 0x6140a0400d801a 0x190c1e08562805b 0x48c224876111de 0x25c40934123814e) (w 0x1c4434c88370132 0x23ec2e589190142 0x12dc26584cd0d8a 0x72c3788713063e)) (q (w 0x165c2df87610852 0x1c14091817f0e06 0x48e00c80350d5a 0x49e38181970e15) (w 0xc040c2c5970b7e 0x48c0bf80190e0a 0x1ab405083e68247 0x63637884090d8a)))))) (q (q (q (q (q (w 0x6320bac1750d21 0x12c01a81230396 0x151400e403589a2 0xf4a0c6c03b0247) (w 0xec00280cb0a8a 0xd400c818d016a 0xec0ad87ac831b 0xe4a01ac035031a)) (q (w 0x9240a080ed02ce 0x8520adc0d300e2 0x3b422383950956 0x1c0c072878e81db) (w 0x1f40a080ed0e02 0x594043817f01a6 0xee404081fe81cb 0x3b61a289148103))) (q (q (w 0x40c12c80810491 0x5940ad82a701ca 0x1082040c0350146 0xbec1d983770a76) (w 0xc3c19982e30492 0xd404080e58dd6 0x1c0427586e28103 0x40e37886c50d5a)) (q (w 0xd0c0b383930845 0x21c03884450282 0x245c249415b8196 0x56c0e28087054e) (w 0x17dc08183b90012 0x20421283a30b0e 0x32c01a80d30146 0x19741714081810e)))) (q (q (q (w 0x40a0c6c54d0dd6 0xeac004818d10fa 0xd409983a30776 0x11ec04081cb0196) (w 0xdc40b04081810e 0x784124836307ee 0x18c0778421084a 0xd40b2886500fe)) (q (w 0x21c04080d50196 0x81a072c03501ca 0x10941d184a90c76 0x85c065808701ca) (w 0x78434840e58102 0x39404d806d0202 0xd4065808101aa 0x34c0a4802c80db))) (q (q (w 0x22b2016c06d006a 0x1b601a8087077e 0x1a7c21282eb068d 0x9c35680a1005e) (w 0x19b434488ad0d4a 0xb4114853100da 0xf7407d4027806a 0x21c011810f0256)) (q (w 0x3e40d38140805b 0x48c02580c70302 0x54c249406d82a2 0x12c063806d1266) (w 0x1b60138035005a 0x7a41e388ad1229 0x48c07e82a700da 0xf4a036c035004e))))) (q (q (q (q (w 0x32c0ad834301de 0x45c0ef4081888a 0xb40c885450102 0x1040a982708103) (w 0xf4c06887910926 0xb406380cb0a8a 0x28a016c04b0102 0x146c0b380eb0a1e)) (q (w 0xb605a802d03d2 0x9c01a806d09a2 0x2743988068804f 0x2cc0128085076e) (w 0xb4c1ae8273128a 0x3e415387050282 0x24642e980df0146 0x18c23f4025818e))) (q (q (w 0x31c01280d5006b 0x37c17f81650032 0x24ca012c0270032 0xef417f40419206) (w 0x6406f8041004a 0xd40b24025804e 0xfe42d64041818e 0x8ec378825109d2)) (q (w 0x28c020800505f6 0xb5c48a8273054e 0x161c2fb85d309e6 0xb9445481e91232) (w 0x9c00c802510a2 0x113403c402581be 0x940898689014e 0x9c00c80df1152)))) (q (q (q (w 0xe9437c40258096 0x29c35686990dc6 0x1a638185870bfe 0x39c03480410145) (w 0x9c01280df07ba 0x10400280468083 0x39c03480a3018e 0x9c01280df07ba)) (q (w 0x50c02e40258096 0x27a012c3dd004a 0x940254041854e 0x1a6421780f6804b) (w 0xfb202ec2a7014e 0x1fe405085d5081a 0x5d417d86710de2 0xb9402e81730202))) (q (q (w 0x214439986090bee 0x1be448c88fb0b0e 0xdc38286ad0d8a 0x5d40804069810e) (w 0x1a24456815d014e 0x1b4013806880db 0x5540a04069804a 0x27c00487ad01ae)) (q (w 0xdc03480db0292 0x73c3154069804a 0x1be4028808d08ae 0x1ab436282570dc6) (w 0x1c0c30485ef0e0a 0x1a401388fb0b0e 0xf94010406d810e 0x90c34f86a504da))))))) (q (q (q (q (q (q (w 0x1a4013806d0452 0x24a010c04b010e 0x21442ea80a105ca 0x1c1436281270df2) (w 0x940e586f10d5a 0x2464399817f006e 0x165c2df85870bee 0x134404380270042)) (q (w 0x182408a40258096 0x94013802111f6 0x8420782288043 0x12c0128027010e) (w 0x96172817c8043 0x1afc35e84530d71 0x1b6039818a80d3 0xc7c263889706e9))) (q (q (w 0x22a402e86a109fa 0x5fc38080430e06 0x1ab402586f9006e 0x40203cc019004e) (w 0xbfc0e2814100e2 0xdc01380790396 0xde010801901a6 0x5fc40b87b70d41)) (q (w 0x12c38580430e06 0x9c00c80370df2 0x1d941e285de80f3 0xdd4267831f0aea) (w 0x7dc184837b0496 0x1ebc40b86390712 0x1c2c2d986710e06 0x23ec2e9864b0df2)))) (q (q (q (w 0xdc010802f1232 0x1b1403c80270032 0xbe010802f115a 0x14402b804300d9) (w 0x16fc3718703064a 0xbc01386f90b2e 0xf1c40e40378032 0xde01b86ac80db)) (q (w 0x3a410b805d0145 0x1be4362806d0142 0xdc35681cb0de2 0x860178021004e) (w 0x118c1e2837f12b9 0x15c028840308ba 0x1b8c38187af102e 0x182437c870b0b66))) (q (q (w 0x1ab42c385ff11f6 0x6401780270042 0xbac23385e08043 0x9b434f86070d5a) (w 0x8a429882430d4a 0x9c00c802f0042 0x12c06588ca8043 0x8401380190246)) (q (w 0x114c0bf804a805f 0x1c0437c86e30e06 0x6401385970b7e 0x6601080b5005e) (w 0x8600c817b0491 0x169410b87c10145 0x9e4738111128a 0x1d0c08880a502c9))))) (q (q (q (q (w 0x9c0b982a70096 0x6447d85cb0042 0x8600c87830d8a 0xac018802d0075) (w 0x6400780210032 0x3e00c87830042 0x1b0200cc0d508fd 0x5d40a0402180d2)) (q (w 0x4e2013c0c702ca 0x2014499402d8862 0x3e4093402f82ae 0xc3c18f802f0282) (w 0x24642cb85d30b7e 0x8c00780c702fe 0x1c1426880a3054e 0x1b141d4836a805f))) (q (q (w 0x94018c6f10df2 0x8c2a086ad004b 0x3c107800f005e 0x22b403e80268047) (w 0xa9c0af80ed0d12 0x9e00781650146 0x9d40fa80510059 0x2454371870502d6)) (q (w 0xa9c35686c511fe 0x28c013806f0046 0x20e2011c0c109a2 0xbf43bc813d1146) (w 0x3c0b2823b02be 0x21c00c4027810e 0x31c011802700c6 0x1c1418f81848033)))) (q (q (q (w 0x5fc012802d81de 0x6404385410d5a 0x3c01180d5004e 0x35406380468033) (w 0x3540638035010e 0xb41e94025810e 0x161c3ac8541022a 0x5fc0078019004a)) (q (w 0x21c01180d50196 0x12c007820f09a2 0x126c0c483768033 0x24ca011c15f05fa) (w 0x21c012c9790922 0x1df427f848e804f 0x5dc1878333039a 0xe5c0138087001e))) (q (q (w 0x9e0078019010e 0xb604382f902f9 0x1a641d480dd06bd 0x1ab40be82e50df2) (w 0x70c0a081210d8a 0x21c01686f1018e 0x8c0b280a3004e 0x3c0e1814101f2)) (q (w 0x31c00c8087072e 0x504011816500c6 0x31c00c800f0386 0x192011c087072e) (w 0x15041e9402782ce 0xb604380cb001e 0x229443c80f50bf1 0x5dc1e38029128a)))))) (q (q (q (q (q (w 0x95435686c5004a 0x9c0a0825900fa 0xee437880c7010e 0xe8c01680050f22) (w 0x64007842502b6 0x21c01180cb018e 0x3e40e18140804b 0xb9c37c4027818e)) (q (w 0x1bc438587030dc6 0x28c35680250a82 0x640438023004e 0x89c3564025801e) (w 0x504031816502be 0x31c00c800f0386 0x502011c0250046 0x6f40e181650242))) (q (q (w 0x8c34488ad078e 0x12c00c800f018e 0x3c2a1800f041e 0x31c035820e8033) (w 0x27a011c019001e 0x8c0bd81790a6e 0x3c107800f0032 0x5e4063819a8047)) (q (w 0x3c011801902f6 0x244a007c00f041e 0x662cb85a911b6 0x6400740238e0a) (w 0x49200cc17f0e0a 0x134400c800f0082 0x960a680f28033 0x5340b840278362)))) (q (q (q (w 0x9d413140298366 0x46c062402d8436 0x24542e581e912a6 0xa9c1ee800f11f6) (w 0xbe00c84db08fa 0x19aa01ac8db001d 0x80201bc703038e 0x23f448a81b10086)) (q (w 0x185c277803703aa 0x1c04254863b0b2e 0x1b140078549006a 0x2e2017c019005e) (w 0x1cc49187891086 0xe6437c8375063e 0x19c40168163116e 0x13c02481410dc6))) (q (q (w 0x52c385805500b6 0xf74098802f001e 0x1c0425485790032 0x1b8a017c6c50d5a) (w 0x19c4172805b0f42 0x185c02180490b6e 0x1ab400787010b2e 0x6401786c5006b)) (q (w 0xdec1cc803c8033 0x62017c8b706ee 0x754011401980c2 0x5fc0a44023801e) (w 0x6401185a3006f 0x8e380800f0296 0x1cf413b80271225 0x1b12013c1f10e3e))))) (q (q (q (q (w 0x52c2d140238046 0x23742f5802e807b 0x9dc15c80248083 0x16a40a588fd122a) (w 0x3c258870b0b2e 0x10e04b8224804b 0x940f681eb0f12 0x6411e8055009e)) (q (w 0x1c0425485790296 0xdc01e4025801e 0x9601286ac806f 0x53c0bf81e90079) (w 0x1c0401280710aee 0x8c00c83dd001e 0x51c2d380f2804b 0xc7c20b8073107e))) (q (q (w 0xe6435e8375085a 0x13c1e782b9116e 0x12448a866300aa 0x17fc34e84b1047a) (w 0x3c2cb85a90b0e 0x75c020403d8d8e 0x7a40248663079e 0x1a740118019007a)) (q (w 0x165c30b85870eb2 0xf600780250d7e 0x13b41e787df04a5 0x1c426d889d0a66) (w 0x640078025007a 0xd401140258046 0x7643354035804a 0xddc18f82e50972)))) (q (q (q (w 0xf3c370839906ea 0x1a7435f85970b7e 0x9401a86c10ede 0x1a92011c00f0046) (w 0x8c298800f006e 0xb4446f40198032 0x1a940a584a90af2 0x8c2988229001e)) (q (w 0x173a00cc0190d5a 0x244c0138029052e 0x175418d402383e2 0x21a2012c9190e66) (w 0x172c38f809903e2 0x8fc48c85ab11f6 0x154021826904ce 0x222013c9190b76))) (q (q (w 0xa647d8631060e 0x1e2410d82750ac9 0x5140828055009e 0xc141ce4035801e) (w 0x15941f48515079a 0xd403a807708c2 0x76401484cd0996 0x161c2fb802703ae)) (q (w 0x1bc43828105001e 0x9e00c80250a82 0xa630e81370271 0x1b6404f805f0d1d) (w 0xa4491824101b2 0x1c7c04c8275054e 0x172c02d86df0e7a 0x246439988fb0c62))))))))) (q (q (q (q (q (q (w 0x9c3814037820a 0x642408025006e 0x210c0ed4027801e 0x99c01682770306) (w 0xe640dd8088805b 0x76448a8671006a 0x154491802d03ae 0x24642dd85ab0092)) (q (w 0x1be201ac105001e 0x29c09785410026 0x159434c85690ce2 0xd403a80e301b2) (w 0x940078049020a 0x3c01389410e06 0x4e36286ad0032 0x9e00789410d59))) (q (q (w 0xeb423082f110f1 0x18c401485db1246 0x23ec13b82750bee 0x1543fb871f0b0e) (w 0xd62a080188053 0x120400780290e09 0x9c1b386ad0032 0x1ec201bc0350de2)) (q (w 0x18ac2e986f9043a 0x28401b80a91232 0x1ab401380350de2 0x1b1400c8013001e) (w 0x20f413a87868027 0x3c1b38028806f 0x12042a086f10e0a 0x134a014c019004e)))) (q (q (q (w 0xc437c830507b6 0x1442008c6f10022 0x1bec0788567006e 0x1bc423083ed0752) (w 0xbc45b803505ca 0x17dc3ac85d3020a 0xa42c38919004a 0x13c00c8013004e)) (q (w 0xbe007804900aa 0x19c400483990ef1 0xb40eb85108063 0xc4037857101e2) (w 0x16ec38181510812 0x13c48c80250b56 0x1bc4050804900aa 0x96385800f0a82))) (q (q (w 0x1bc405083670021 0x12040128055009e 0xbc2a080130052 0x1ab40078019004e) (w 0x4e2a180118d8a 0x41a00cc5450021 0x9600781510302 0xea014c33d0215)) (q (w 0x9c09180110026 0x1994385402d8022 0xc2400f402f8df2 0xc4c1d4828707f6) (w 0x1d6437c85b3005e 0x7449c401f8b0e 0x1a6406e87948063 0x2400586f10df2))))) (q (q (q (q (w 0x740148753063e 0x1bc2005c3dd0a8a 0xc4005870b003e 0xb41b384b10a8a) (w 0x9c00985870bfe 0x85c051400b8022 0x9400e8000803f 0x4c0058019003a)) (q (w 0x134435680270022 0x4605381d08017 0x432009c2a70259 0x5a200ac111002a) (w 0x41c019823b027e 0x3c44281068033 0x44c086800a803b 0x9e02c800e804b))) (q (q (w 0x25142a087f70431 0x3c088808b015e 0x4c09240298016 0x2c00781510012) (w 0x19c446881b48027 0x5443981290d32 0x1d643788111021a 0x4b4004402d8b0e)) (q (w 0x4c09282a7005a 0x9c005800f0052 0x824153801e8027 0x2ac3788945024a) (w 0x3c0098111017a 0xe3c33840138016 0x120402986e2803f 0x1c14009800f0076)))) (q (q (q (w 0x1c7c15380fe8053 0x233c04f402d801e 0x2b4452865706f6 0xa9c2d7802d0222) (w 0x4c014800f0e3e 0x2c01587050016 0x1362009c0250026 0xcc00480390dae)) (q (w 0x32433f40258016 0xf4433c40298dea 0x114c340402d91ae 0x52c133867b04f2) (w 0x16ec010802d0052 0x862d086231232 0x82014c11f0011 0x5fc088808b015e))) (q (q (w 0xa4005800f0066 0x4ea010c541004a 0x4340618129110e 0x2c00480150222) (w 0x28a004c021004a 0xb4c21082a700fe 0x24642ab85d3084e 0x212c05b88a5128a)) (q (w 0x128a00ac00b0012 0x5401f85570022 0x4c05b88a50de2 0x3c00580091096) (w 0x2c0048007003a 0x2c00480b70492 0x5605e800a8013 0x82c25384010281)))))) (q (q (q (q (q (w 0xe7c0ac82f6803b 0x74067816d09fe 0x4c007811b0492 0x12ec25e83370106) (w 0x76002803309b2 0x22d404588a50e21 0x1c42010c6f10222 0x1b1409488a5011e)) (q (w 0x4342c3875908aa 0x5400e86f10042 0x4ea00ac0090016 0x136c008848d0fe2) (w 0x46009800f046a 0x7637888a5007d 0x7445a828f0219 0x441ee401d8de2))) (q (q (w 0x1d6405e801d046a 0x4c00580150b0e 0xc00780190012 0x5a004c009000a) (w 0x44404580ad114a 0x46004800b0b5e 0x2c01585430001 0x564a889148003)) (q (w 0x600480110001 0x444052828300f5 0x1f42004c00b0052 0x161c3ac8525014e) (w 0x1bc43d0837b026a 0x22dc055801b0f2e 0x1bac08880bd021a 0x4c000800b0012)))) (q (q (q (w 0x2c1fa87a08013 0x251439786708023 0x3c0058011015e 0x2c08880010026) (w 0x3c43280e08023 0x4a405888ce8027 0x4340a888730066 0x40058013000e)) (q (w 0x2c08880110012 0x5444328106800f 0x14d43df4013801e 0x434172812906ee) (w 0x17dc37c83a907da 0x400480130b0e 0x22c37880070016 0xba00dc0110186))) (q (q (w 0x4c00d80a5114a 0x161c3ac80010016 0x44400380090022 0x1400c40078016) (w 0x3c00480070006 0x163c9800a8007 0x150c3c780390175 0x400580bf000a)) (q (w 0xac00581110006 0x2c3c1800b0006 0x72a001c0b50003 0x410740058002) (w 0x260068918800f 0x159413180950c99 0x16ec00780a3042e 0x61c007400b9232))))) (q (q (q (q (w 0x24400b400d8002 0x144528001016a 0x19dc08c86bc8023 0x1bc400886ad001a) (w 0x405a8945000a 0xa9c005400d8cda 0x25140e586f111fe 0x1b140038001016a)) (q (w 0x343c18001016a 0x4004800e8017 0x1bc436280a10e02 0xc3568007000a) (w 0x239c084400389a2 0x1d5c005400582a2 0x1400740098006 0x3a002c00b0002))) (q (q (w 0x2a006c0091162 0x16ac011400b904e 0x114307816f04ea 0x2344236811d00ce) (w 0x1b1446d86990ce2 0x22dc25885b5003e 0x1c00780090016 0x463828003001a)) (q (w 0x1409d893b0ce1 0x2c0088009004e 0x1600187830006 0x3c319834f0199) (w 0xa9c00a40118002 0x2a400882dd09da 0x1c0058009001e 0x460018005001a)))) (q (q (w 0x1b1402681c1013d 0xa9c00780010396 0x4448c85d312a6 0x340048007001e) (w 0xaec3854005800a 0x174c4a9800b0d32 0xc00780051232 0x2d400187830012)) (w 0x2 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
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
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h7 h31 h32 h48 h55 h59 h60 h61 h77 h95 h96 h112 h123 h124 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u64 := (R u63 (R u48 (R u32 Z3274 32) 48) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z4013 u60 60) u124 124)
  have u81 := (R (R Z4014 u60 60) u124 124)
  have u33 := (R (R Z4099 u60 60) u124 124)
  have u97 := (R (R Z4100 u60 60) u124 124)
  have u50 := (R (R Z4149 u60 60) u124 124)
  have u114 := (R (R Z4150 u60 60) u124 124)
  have good : Claims4 f s2568064 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1212,(R u48 Z2236 48),Z3741⟩,⟨(R Z455 u77 77),Z1423,Z2594,Z3935⟩,⟨(R Z721 u77 77),Z1799,(R (R Z2906 u119 119) u128 128),(R (R Z4156 u60 60) u124 124)⟩,⟨Z1025,(R u48 Z2019 48),Z3341,Z1025⟩⟩,⟨⟨Z172,Z1247,(R (R (R Z2325 u77 77) u111 111) u125 125),Z3801⟩,⟨Z531,(R (R (R Z1496 u77 77) u95 95) u125 125),Z2654,Z3970⟩,⟨(R u48 Z792 48),Z1854,(R u123 Z2952 123),(R u48 Z792 48)⟩,⟨Z1064,(R Z2063 u112 112),Z3498,Z1064⟩⟩,⟨⟨(R Z296 u66 66),(R u18 Z1293 18),Z2361,Z3849⟩,⟨Z561,Z1533,(R (R Z2748 u119 119) u125 125),Z4045⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R Z1900 u97 97),(R u127 (R u123 Z3061 123) 127),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u82 Z1108 82),(R Z2116 u97 97),Z3591,(R u82 Z1108 82)⟩⟩,⟨⟨Z353,Z1344,(R u63 Z2401 63),Z3897⟩,⟨Z630,(R u98 Z1739 98),Z2787,Z4111⟩,⟨(R Z967 u81 81),(R u98 Z1943 98),(R Z3228 u125 125),(R Z967 u81 81)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2170,Z3642,(R (R Z1177 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1224,Z2276,Z3758⟩,⟨Z498,Z1447,(R (R Z2619 u55 55) u59 59),Z3940⟩,⟨(R (R (R Z771 u71 71) u77 77) u95 95),(R u34 Z1810 34),(R Z2911 u128 128),(R (R Z4165 u60 60) u124 124)⟩,⟨Z1038,(R u48 Z2026 48),Z3445,Z1038⟩⟩,⟨⟨(R Z190 u66 66),(R Z1259 u17 17),(R u48 Z2330 48),Z3813⟩,⟨Z542,(R u32 Z1501 32),Z2680,Z3977⟩,⟨Z804,Z1868,Z2972,Z804⟩,⟨(R Z1072 u81 81),Z2076,Z3540,(R Z1072 u81 81)⟩⟩,⟨⟨(R u7 Z308 7),(R u18 Z1303 18),Z2365,Z3868⟩,⟨Z565,Z1546,Z2755,Z4053⟩,⟨Z934,(R u34 Z1906 34),Z3177,Z934⟩,⟨(R u82 Z1115 82),(R u34 Z2125 34),Z3613,(R u82 Z1115 82)⟩⟩,⟨⟨(R Z402 u71 71),(R (R Z1367 u31 31) u59 59),(R (R u48 Z2456 48) u64 64),Z3912⟩,⟨Z634,Z1754,(R Z2802 u114 114),Z4118⟩,⟨(R u18 Z974 18),(R u7 Z1962 7),Z3318,(R u18 Z974 18)⟩,⟨Z1182,(R Z2193 u59 59),Z3665,Z1182⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z1232 u96 96),Z2294,Z3765⟩,⟨Z518,(R Z1468 u31 31),(R u123 Z2629 123),Z3950⟩,⟨(R (R (R (R Z776 u71 71) u77 77) u95 95) u111 111),(R u98 Z1828 98),(R (R Z2933 u59 59) u61 61),(R (R (R (R Z776 u71 71) u77 77) u95 95) u111 111)⟩,⟨(R Z1046 u17 17),Z2040,Z3465,(R Z1046 u17 17)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z1268,Z2335,Z3826⟩,⟨Z546,Z1509,Z2700,Z4023⟩,⟨(R (R Z826 u96 96) u112 112),(R Z1877 u33 33),Z2998,(R (R Z826 u96 96) u112 112)⟩,⟨(R u18 Z1081 18),(R Z2089 u33 33),Z3559,(R u18 Z1081 18)⟩⟩,⟨⟨(R u7 Z315 7),(R u82 Z1322 82),(R Z2381 u112 112),Z3880⟩,⟨Z614,(R u32 Z1623 32),Z2767,Z4061⟩,⟨(R Z941 u17 17),(R u34 Z1917 34),(R (R Z3200 u61 61) u64 64),(R Z941 u17 17)⟩,⟨Z1129,(R u98 Z2145 98),Z3618,Z1129⟩⟩,⟨⟨(R u1 Z417 1),(R Z1388 u95 95),Z2488,(R (R Z3916 u60 60) u124 124)⟩,⟨Z643,(R Z1769 u33 33),Z2872,(R (R Z4122 u60 60) u124 124)⟩,⟨(R u82 Z997 82),Z1985,Z3325,(R u82 Z997 82)⟩,⟨(R u32 Z1191 32),Z2211,Z3706,(R u32 Z1191 32)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1236,(R Z2302 u61 61),Z3793⟩,⟨Z525,(R (R Z1473 u31 31) u61 61),(R u123 Z2640 123),(R (R Z3959 u60 60) u124 124)⟩,⟨(R u48 Z784 48),(R u98 Z1839 98),(R u123 Z2940 123),(R u48 Z784 48)⟩,⟨Z1053,Z2047,Z3491,Z1053⟩⟩,⟨⟨(R u65 Z239 65),Z1280,(R u48 Z2343 48),Z3835⟩,⟨Z554,(R u32 Z1515 32),(R (R Z2726 u55 55) u61 61),Z4038⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1892,(R (R Z3017 u114 114) u124 124),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u18 Z1089 18),Z2103,Z3575,(R u18 Z1089 18)⟩⟩,⟨⟨(R u7 Z319 7),(R u82 Z1331 82),(R u63 (R u48 Z2392 48) 63),Z3884⟩,⟨Z619,(R u34 Z1719 34),(R Z2779 u50 50),Z4104⟩,⟨Z953,(R u98 Z1936 98),(R (R Z3224 u125 125) u128 128),Z953⟩,⟨(R u7 Z1141 7),(R u98 Z2154 98),Z3633,(R u7 Z1141 7)⟩⟩,⟨⟨(R u65 Z440 65),(R u32 Z1400 32),Z2525,Z3928⟩,⟨Z695,Z1789,(R (R Z2884 u55 55) u64 64),(R (R Z4131 u60 60) u124 124)⟩,⟨(R u82 Z1009 82),(R (R (R Z2010 u71 71) u111 111) u119 119),Z3333,(R u82 Z1009 82)⟩,⟨(R u32 Z1200 32),Z2223,Z3724,(R u32 Z1200 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1214,(R u48 Z2241 48),Z3745⟩,⟨Z486,Z1428,Z2610,Z3936⟩,⟨Z724,(R u34 Z1800 34),(R (R Z2907 u119 119) u128 128),(R (R Z4160 u60 60) u124 124)⟩,⟨Z1027,(R u48 Z2020 48),Z3382,Z1027⟩⟩,⟨⟨Z175,Z1248,(R (R (R Z2326 u77 77) u111 111) u125 125),Z3803⟩,⟨Z532,(R (R (R Z1497 u77 77) u95 95) u125 125),(R (R Z2671 u50 50) u60 60),Z3971⟩,⟨(R u48 (R u32 Z793 32) 48),Z1855,(R u123 Z2954 123),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1065,Z2064,Z3517,Z1065⟩⟩,⟨⟨(R Z298 u66 66),(R u18 Z1297 18),Z2362,Z3854⟩,⟨Z562,Z1535,(R (R Z2750 u119 119) u125 125),Z4046⟩,⟨Z917,(R Z1901 u97 97),(R u127 (R u123 Z3062 123) 127),Z917⟩,⟨(R u82 Z1109 82),Z2117,Z3595,(R u82 Z1109 82)⟩⟩,⟨⟨Z399,(R (R Z1363 u31 31) u59 59),(R u63 Z2402 63),Z3901⟩,⟨Z631,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2793,(R (R Z4112 u60 60) u124 124)⟩,⟨Z970,(R u98 Z1948 98),(R Z3229 u128 128),Z970⟩,⟨(R (R (R Z1179 u71 71) u95 95) u119 119),Z2174,Z3649,(R (R (R Z1179 u71 71) u95 95) u119 119)⟩⟩⟩,⟨⟨⟨Z88,Z1227,Z2281,Z3762⟩,⟨Z512,Z1452,(R (R Z2620 u55 55) u59 59),Z3944⟩,⟨(R (R (R Z773 u77 77) u95 95) u111 111),(R u34 Z1811 34),Z2912,(R (R Z4167 u60 60) u124 124)⟩,⟨Z1039,(R u48 Z2028 48),Z3456,Z1039⟩⟩,⟨⟨Z194,(R Z1260 u17 17),(R u48 Z2331 48),Z3816⟩,⟨Z543,(R u32 Z1502 32),Z2692,Z3978⟩,⟨Z805,Z1872,(R (R Z2989 u50 50) u60 60),Z805⟩,⟨(R Z1074 u81 81),Z2077,Z3543,(R Z1074 u81 81)⟩⟩,⟨⟨(R u7 Z309 7),(R u18 Z1306 18),Z2374,Z3873⟩,⟨Z575,(R Z1552 u96 96),Z2756,Z4054⟩,⟨Z935,(R u34 Z1910 34),Z3195,Z935⟩,⟨(R u82 Z1119 82),(R u34 Z2128 34),Z3614,(R u82 Z1119 82)⟩⟩,⟨⟨(R Z403 u71 71),(R u123 Z1382 123),(R (R u48 Z2458 48) u64 64),Z3913⟩,⟨Z637,Z1763,(R Z2804 u114 114),Z4119⟩,⟨(R u18 Z981 18),(R u7 Z1965 7),Z3319,(R u18 Z981 18)⟩,⟨(R u32 Z1184 32),(R Z2195 u59 59),Z3670,(R u32 Z1184 32)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z1233 u96 96),(R Z2297 u61 61),Z3774⟩,⟨Z519,(R (R Z1469 u31 31) u61 61),Z2630,Z3951⟩,⟨Z777,(R u98 Z1829 98),(R (R Z2934 u59 59) u61 61),Z777⟩,⟨(R Z1048 u17 17),Z2041,Z3467,(R Z1048 u17 17)⟩⟩,⟨⟨(R u1 Z211 1),Z1273,Z2337,Z3829⟩,⟨Z547,Z1510,(R (R Z2721 u55 55) u61 61),Z4030⟩,⟨(R (R Z827 u96 96) u112 112),Z1880,Z3010,(R (R Z827 u96 96) u112 112)⟩,⟨(R u18 Z1083 18),Z2091,Z3560,(R u18 Z1083 18)⟩⟩,⟨⟨(R u7 Z316 7),(R u82 Z1323 82),(R u63 (R u48 Z2385 48) 63),Z3881⟩,⟨Z615,(R (R u32 (R Z1629 u31 31) 32) u64 64),Z2768,(R (R Z4063 u60 60) u124 124)⟩,⟨Z948,(R u34 Z1918 34),(R (R Z3201 u61 61) u64 64),Z948⟩,⟨Z1130,(R u98 Z2148 98),Z3619,Z1130⟩⟩,⟨⟨(R u1 Z421 1),Z1394,Z2499,Z3917⟩,⟨Z671,Z1777,(R (R Z2880 u55 55) u64 64),Z4123⟩,⟨(R u82 Z1000 82),(R (R Z2005 u111 111) u119 119),Z3327,(R u82 Z1000 82)⟩,⟨(R u32 Z1196 32),(R u123 Z2212 123),Z3716,(R u32 Z1196 32)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1239,Z2307,Z3794⟩,⟨Z528,Z1478,(R Z2643 u119 119),Z3960⟩,⟨(R u32 Z785 32),(R u98 Z1840 98),(R u123 Z2941 123),(R u32 Z785 32)⟩,⟨Z1057,Z2053,Z3493,Z1057⟩⟩,⟨⟨(R (R Z244 u71 71) u77 77),(R Z1285 u81 81),(R u48 Z2344 48),Z3837⟩,⟨Z555,(R u32 Z1516 32),Z2736,Z4039⟩,⟨(R u82 Z906 82),Z1893,(R u127 (R u123 Z3055 123) 127),(R u82 Z906 82)⟩,⟨(R u18 Z1094 18),Z2109,Z3579,(R u18 Z1094 18)⟩⟩,⟨⟨(R u7 Z320 7),(R u82 Z1332 82),(R u63 Z2394 63),Z3885⟩,⟨Z621,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2781,Z4108⟩,⟨Z960,(R u98 Z1937 98),(R (R Z3225 u125 125) u128 128),Z960⟩,⟨(R (R Z1151 u31 31) u55 55),(R u98 Z2157 98),Z3635,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z446 65),(R u32 Z1406 32),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3929⟩,⟨Z713,Z1790,Z2897,Z4132⟩,⟨(R u82 Z1011 82),Z2011,Z3335,(R u82 Z1011 82)⟩,⟨(R u32 Z1202 32),(R u48 Z2224 48),Z3726,(R u32 Z1202 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1215,(R Z2247 u60 60),Z3749⟩,⟨Z489,(R (R Z1442 u96 96) u124 124),(R (R Z2615 u55 55) u59 59),(R (R Z3938 u60 60) u124 124)⟩,⟨(R u7 Z735 7),(R u34 Z1801 34),(R (R Z2909 u119 119) u128 128),(R (R Z4163 u60 60) u124 124)⟩,⟨Z1032,Z2021,Z3384,Z1032⟩⟩,⟨⟨Z184,Z1251,(R (R (R Z2328 u77 77) u111 111) u125 125),Z3806⟩,⟨Z539,(R (R (R Z1499 u77 77) u95 95) u125 125),(R (R Z2673 u50 50) u60 60),Z3975⟩,⟨(R u48 (R u32 Z796 32) 48),Z1866,(R Z2963 u125 125),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1069,Z2067,Z3521,Z1069⟩⟩,⟨⟨(R u7 Z303 7),(R u18 Z1299 18),Z2363,Z3861⟩,⟨Z563,Z1536,(R (R Z2752 u119 119) u125 125),(R (R Z4048 u60 60) u124 124)⟩,⟨Z922,(R Z1903 u97 97),(R u127 (R u123 Z3063 123) 127),Z922⟩,⟨(R u82 Z1113 82),(R u34 Z2119 34),Z3596,(R u82 Z1113 82)⟩⟩,⟨⟨(R Z400 u71 71),(R (R Z1364 u31 31) u59 59),(R u48 Z2446 48),Z3907⟩,⟨Z632,Z1746,Z2794,Z4113⟩,⟨(R u18 Z971 18),(R u98 Z1950 98),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),(R u18 Z971 18)⟩,⟨(R (R (R Z1180 u71 71) u95 95) u119 119),Z2179,Z3651,(R (R (R Z1180 u71 71) u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z1229 u96 96),Z2283,Z3763⟩,⟨Z513,Z1453,(R u123 Z2622 123),Z3945⟩,⟨(R (R (R (R Z774 u71 71) u77 77) u95 95) u111 111),(R u34 Z1813 34),Z2921,(R (R (R (R Z774 u71 71) u77 77) u95 95) u111 111)⟩,⟨Z1043,(R u48 Z2029 48),Z3462,Z1043⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z1262,(R u48 Z2332 48),Z3817⟩,⟨Z544,(R u32 Z1503 32),(R (R Z2697 u114 114) u124 124),(R (R Z3979 u60 60) u124 124)⟩,⟨Z808,(R Z1874 u33 33),(R (R Z2991 u50 50) u60 60),Z808⟩,⟨Z1076,Z2080,Z3546,Z1076⟩⟩,⟨⟨(R u7 Z310 7),(R u82 Z1316 82),Z2375,Z3874⟩,⟨Z612,(R u32 Z1617 32),Z2757,Z4055⟩,⟨Z936,(R u34 Z1911 34),(R (R Z3198 u61 61) u64 64),Z936⟩,⟨(R u82 Z1120 82),(R u34 Z2131 34),Z3615,(R u82 Z1120 82)⟩⟩,⟨⟨(R Z404 u71 71),(R u123 Z1383 123),(R (R u48 Z2459 48) u64 64),Z3914⟩,⟨Z638,Z1764,(R Z2805 u114 114),Z4120⟩,⟨(R u18 Z983 18),(R u7 Z1971 7),Z3321,(R u18 Z983 18)⟩,⟨(R u32 Z1187 32),(R Z2196 u59 59),Z3684,(R u32 Z1187 32)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z1234 u96 96),(R Z2299 u61 61),Z3787⟩,⟨Z522,(R (R Z1470 u31 31) u61 61),(R u123 Z2634 123),Z3956⟩,⟨(R u32 Z780 32),(R u98 Z1836 98),(R (R Z2935 u59 59) u61 61),(R u32 Z780 32)⟩,⟨Z1051,Z2043,Z3488,Z1051⟩⟩,⟨⟨(R u65 Z226 65),Z1274,(R u48 Z2341 48),Z3830⟩,⟨Z550,(R u32 Z1512 32),(R (R Z2722 u55 55) u61 61),(R (R Z4032 u60 60) u124 124)⟩,⟨(R (R Z829 u96 96) u112 112),Z1881,(R (R Z3013 u114 114) u124 124),(R (R Z829 u96 96) u112 112)⟩,⟨(R u18 Z1087 18),Z2096,Z3572,(R u18 Z1087 18)⟩⟩,⟨⟨(R u7 Z317 7),(R u82 Z1325 82),(R u63 (R u48 Z2388 48) 63),Z3882⟩,⟨Z616,(R (R u32 (R Z1630 u31 31) 32) u64 64),(R Z2776 u50 50),Z4064⟩,⟨Z949,(R u34 Z1922 34),Z3222,Z949⟩,⟨(R u7 Z1132 7),(R u98 Z2151 98),Z3620,(R u7 Z1132 7)⟩⟩,⟨⟨(R u1 Z423 1),(R u32 Z1395 32),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3919⟩,⟨Z681,Z1779,(R (R Z2881 u55 55) u64 64),Z4127⟩,⟨(R u82 Z1007 82),(R (R (R Z2008 u71 71) u111 111) u119 119),Z3328,(R u82 Z1007 82)⟩,⟨(R u32 Z1197 32),(R u123 Z2216 123),Z3719,(R u32 Z1197 32)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z1242,(R (R Z2323 u111 111) u125 125),Z3799⟩,⟨Z529,(R (R Z1494 u77 77) u95 95),Z2647,Z3964⟩,⟨(R u48 Z786 48),(R u98 Z1841 98),(R u123 Z2942 123),(R u48 Z786 48)⟩,⟨Z1058,Z2056,Z3495,Z1058⟩⟩,⟨⟨Z275,Z1288,(R u48 Z2345 48),Z3847⟩,⟨Z556,Z1525,Z2745,Z4040⟩,⟨(R u82 Z907 82),Z1894,(R u127 (R u123 Z3056 123) 127),(R u82 Z907 82)⟩,⟨(R u82 Z1103 82),(R Z2112 u97 97),Z3582,(R u82 Z1103 82)⟩⟩,⟨⟨(R u7 Z322 7),Z1341,(R u63 Z2396 63),Z3886⟩,⟨Z622,(R u98 Z1735 98),Z2782,Z4109⟩,⟨Z961,(R u98 Z1938 98),(R (R Z3226 u125 125) u128 128),Z961⟩,⟨Z1156,(R u98 Z2158 98),Z3639,Z1156⟩⟩,⟨⟨(R u65 Z447 65),(R u32 Z1411 32),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3930⟩,⟨(R Z719 u77 77),Z1791,Z2901,Z4154⟩,⟨(R u82 Z1012 82),(R u48 Z2013 48),Z3337,(R u82 Z1012 82)⟩,⟨Z1205,(R u48 Z2228 48),Z3735,Z1205⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1218,(R (R Z2270 u112 112) u124 124),Z3756⟩,⟨Z491,(R (R Z1446 u96 96) u124 124),(R (R Z2616 u55 55) u59 59),Z3939⟩,⟨(R Z747 u31 31),(R u34 Z1802 34),(R (R Z2910 u119 119) u128 128),Z4164⟩,⟨Z1037,(R u48 Z2025 48),Z3385,Z1037⟩⟩,⟨⟨Z185,(R Z1256 u17 17),Z2329,Z3810⟩,⟨Z541,Z1500,Z2679,Z3976⟩,⟨(R u48 (R u32 Z797 32) 48),Z1867,Z2965,(R u48 (R u32 Z797 32) 48)⟩,⟨(R Z1070 u81 81),Z2074,Z3524,(R Z1070 u81 81)⟩⟩,⟨⟨(R u7 Z305 7),(R u18 Z1302 18),Z2364,Z3866⟩,⟨Z564,Z1545,Z2753,Z4049⟩,⟨Z924,Z1905,(R (R u123 Z3068 123) u124 124),Z924⟩,⟨(R u82 Z1114 82),(R u34 Z2122 34),Z3602,(R u82 Z1114 82)⟩⟩,⟨⟨(R Z401 u71 71),(R (R Z1366 u31 31) u59 59),(R u48 Z2453 48),Z3908⟩,⟨Z633,Z1751,(R Z2800 u114 114),Z4114⟩,⟨(R u18 Z972 18),Z1958,Z3317,(R u18 Z972 18)⟩,⟨(R (R (R Z1181 u71 71) u95 95) u119 119),(R Z2191 u59 59),Z3661,(R (R (R Z1181 u71 71) u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z1230 u96 96),Z2285,Z3764⟩,⟨Z517,Z1455,(R u123 Z2628 123),Z3949⟩,⟨(R (R (R Z775 u71 71) u95 95) u111 111),(R u98 Z1826 98),Z2922,(R (R (R Z775 u71 71) u95 95) u111 111)⟩,⟨(R Z1044 u17 17),(R u48 Z2031 48),Z3463,(R Z1044 u17 17)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z1267,(R u48 Z2333 48),Z3823⟩,⟨Z545,(R u32 Z1504 32),(R (R Z2699 u114 114) u124 124),Z3980⟩,⟨Z814,(R Z1875 u33 33),Z2997,Z814⟩,⟨(R u18 Z1077 18),Z2083,Z3553,(R u18 Z1077 18)⟩⟩,⟨⟨(R u7 Z314 7),(R u82 Z1319 82),(R Z2377 u112 112),Z3875⟩,⟨Z613,(R u32 Z1618 32),Z2762,Z4060⟩,⟨(R Z940 u17 17),(R u34 Z1916 34),(R (R Z3199 u61 61) u64 64),(R Z940 u17 17)⟩,⟨(R u82 Z1121 82),(R u34 Z2132 34),Z3617,(R u82 Z1121 82)⟩⟩,⟨⟨Z406,(R u123 Z1387 123),(R (R u48 Z2460 48) u64 64),Z3915⟩,⟨Z640,Z1766,Z2859,Z4121⟩,⟨(R u18 Z985 18),(R Z1979 u55 55),Z3323,(R u18 Z985 18)⟩,⟨(R u32 Z1190 32),(R u123 Z2210 123),Z3686,(R u32 Z1190 32)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1235,(R Z2300 u61 61),Z3789⟩,⟨Z524,(R (R Z1471 u31 31) u61 61),(R u123 Z2635 123),Z3957⟩,⟨(R u48 Z781 48),(R u98 Z1837 98),(R (R Z2938 u59 59) u61 61),(R u48 Z781 48)⟩,⟨Z1052,Z2044,Z3489,Z1052⟩⟩,⟨⟨(R u65 Z227 65),Z1277,(R u48 Z2342 48),Z3831⟩,⟨Z551,(R u32 Z1513 32),(R (R Z2724 u55 55) u61 61),Z4034⟩,⟨(R u18 Z890 18),Z1886,(R (R Z3015 u114 114) u124 124),(R u18 Z890 18)⟩,⟨(R u18 Z1088 18),Z2102,Z3574,(R u18 Z1088 18)⟩⟩,⟨⟨(R u7 Z318 7),(R u82 Z1329 82),(R u63 (R u48 Z2390 48) 63),Z3883⟩,⟨Z617,(R (R u32 (R Z1631 u31 31) 32) u64 64),(R Z2778 u50 50),Z4103⟩,⟨Z950,(R u98 Z1932 98),Z3223,Z950⟩,⟨(R u7 Z1135 7),(R u98 Z2152 98),Z3632,(R u7 Z1135 7)⟩⟩,⟨⟨(R u1 Z424 1),(R u32 Z1399 32),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3923⟩,⟨Z694,Z1782,(R (R Z2883 u55 55) u64 64),Z4130⟩,⟨(R u82 Z1008 82),(R (R (R Z2009 u71 71) u111 111) u119 119),Z3331,(R u82 Z1008 82)⟩,⟨(R u32 Z1199 32),(R Z2218 u111 111),Z3722,(R u32 Z1199 32)⟩⟩⟩,⟨⟨⟨(R Z139 u71 71),Z1245,(R (R Z2324 u77 77) u111 111),Z3800⟩,⟨Z530,(R (R Z1495 u95 95) u125 125),Z2653,Z3969⟩,⟨(R u48 (R u32 Z787 32) 48),Z1852,Z2948,(R u48 (R u32 Z787 32) 48)⟩,⟨Z1063,(R Z2059 u112 112),Z3496,Z1063⟩⟩,⟨⟨Z287,(R u18 Z1290 18),Z2354,Z3848⟩,⟨Z557,Z1532,(R (R Z2747 u119 119) u125 125),Z4044⟩,⟨(R u82 Z910 82),Z1898,(R u127 (R u123 Z3057 123) 127),(R u82 Z910 82)⟩,⟨(R u82 Z1107 82),(R Z2114 u97 97),Z3589,(R u82 Z1107 82)⟩⟩,⟨⟨(R u7 Z323 7),Z1343,(R u63 Z2398 63),Z3896⟩,⟨Z628,(R u98 Z1736 98),Z2783,Z4110⟩,⟨Z962,(R u98 Z1942 98),(R (R Z3227 u125 125) u128 128),Z962⟩,⟨(R (R Z1176 u71 71) u95 95),(R u98 Z2160 98),Z3641,(R (R Z1176 u71 71) u95 95)⟩⟩,⟨⟨(R u65 Z452 65),(R Z1418 u60 60),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3934⟩,⟨(R Z720 u77 77),(R Z1796 u97 97),Z2904,Z4155⟩,⟨Z1023,(R u48 Z2016 48),Z3339,Z1023⟩,⟨Z1211,(R u48 Z2230 48),Z3739,Z1211⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
