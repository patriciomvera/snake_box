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
private def s2577394 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 12483182650) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 4094009387) (lf 114912858316945) (lf 3162391)) (node (lf 1187857) (lf 7852171315) (lf 12765570287955625000986) (lf 3162451)) (node (lf 32437539397651) (lf 103916399665309) (lf 57731273482311) (lf 9663963152)) (node (lf 1859747) (lf 8560262142083443769480) (lf 132507057660081) (lf 131951999451166))) (node (node (node (lf 4764917767) (lf 13825130574) (lf 4764917767) (lf 4764917767)) (lf 1433647) (lf 102157552558725185994768402) (lf 3309861)) (node (lf 10134659219) (lf 31339772698647) (lf 6241820701) (lf 3490145)) (node (lf 121508719763613) (lf 175925887369248) (lf 1925227) (lf 85772107743256)) (node (lf 30239724199943) (lf 120410416439435) (lf 68727329415253) (lf 14631067738))) (node (node (node (lf 106507) (lf 16912449622) (lf 106507) (lf 106507)) (lf 3288702993) (lf 16443416787) (lf 3424567)) (node (lf 47832447000599) (lf 1531963) (lf 778331) (lf 3506539)) (node (lf 1302678) (lf 1745097) (lf 68726792478797) (lf 138548666662936)) (node (lf 12416524455) (lf 13758980237) (lf 68727329366077) (lf 113261375242286))) (node (node (node (lf 2080514059) (lf 16912449637) (lf 2080514059) (lf 2080514059)) (lf 32439284441139) (lf 1777753) (lf 3178821)) (node (lf 86871553228934) (lf 1548349) (lf 1585318751787155488) (lf 3449251)) (node (lf 270353) (lf 1646665) (lf 9298240007368016167116) (lf 10469916700)) (node (lf 90068884478223274941366282) (lf 114363102478534) (lf 3162371) (lf 827446)))) (node (node (node (node (lf 1597575) (lf 1597526) (lf 1597575) (lf 1597575)) (lf 7315267629) (lf 132505178579089) (lf 3277083)) (node (lf 936836693155217544) (lf 12416622771) (lf 120960977617098) (lf 3424599)) (node (lf 32437673615379) (lf 139100906021021) (lf 1612345848116297766) (lf 102264245534736)) (node (lf 1482915) (lf 58829979623499) (lf 132506990543024) (lf 11678277678))) (node (node (node (lf 11208417415) (lf 13825261646) (lf 11208417415) (lf 11208417415)) (lf 3154468903) (lf 981901281160872082) (lf 3162411)) (node (lf 14161207443) (lf 1396146674501828630) (lf 105181121517887267174711324) (lf 3309923)) (node (lf 990895282853224596) (lf 614467) (lf 1630362445917274154) (lf 95667712540696)) (node (lf 88859811084653856798556166) (lf 8634004080183119200394) (lf 16980549845) (lf 1335398))) (node (node (node (lf 2885902347) (lf 128657491050586) (lf 2885902347) (lf 2885902347)) (lf 7583703057) (lf 16443482325) (lf 3391803)) (node (lf 30238650327047) (lf 32439015923739) (lf 6376087639) (lf 3342701)) (node (lf 2214846493) (lf 1630279) (lf 62129722466349) (lf 95667980976156)) (node (lf 15637815465) (lf 15906611405) (lf 1711436585663037500) (lf 15369355310))) (node (node (node (lf 3154370577) (lf 933990) (lf 3154370577) (lf 3154370577)) (lf 32439284424723) (lf 5973385241) (lf 3293509)) (node (lf 119307817394327) (lf 8389107771) (lf 106994141352965631956762658) (lf 3391869)) (node (lf 88521223381137) (lf 5973352521) (lf 9298240007367613317292) (lf 95668115193886)) (node (lf 129204361732267) (lf 1712209) (lf 3260675) (lf 16107044918)))) (node (node (node (node (lf 1335443) (lf 1876163) (lf 1335443) (lf 1335443)) (lf 11611234445) (lf 50033618231379) (lf 3408159)) (node (lf 7674638256168252833928) (lf 12685090997) (lf 14698561738) (lf 3359067)) (node (lf 50031738740763) (lf 1135011022429913260) (lf 62129454243913) (lf 119856431841296)) (node (lf 1482925) (lf 58829979607051) (lf 64329148555315) (lf 12483584058))) (node (node (node (lf 84122371432583) (lf 138552290541646) (lf 84122371432583) (lf 84122371432583)) (lf 11812593834) (lf 5973385299) (lf 3457327)) (node (lf 99516339658901) (lf 3825655861) (lf 121510733389981) (lf 3178857)) (node (lf 18144022454295) (lf 1663171) (lf 129758144512170) (lf 113259898847256)) (node (lf 1384489) (lf 6241755211) (lf 2007257) (lf 16107462768))) (node (node (node (lf 13624254603) (lf 835685) (lf 13624254603) (lf 13624254603)) (lf 97318524493969) (lf 48934106587207) (lf 3277117)) (node (lf 84022336846697872777953286) (lf 1414162721943142426) (lf 6376054815) (lf 3482023)) (node (lf 270367) (lf 56630687948871) (lf 139104396091627) (lf 113260167282716)) (node (lf 32438747504683) (lf 1695823) (lf 139104664527037) (lf 11677876270))) (node (node (node (lf 5301854219) (lf 138554169589866) (lf 5301854219) (lf 5301854219)) (lf 92484965266054652776169490) (lf 14564270233) (lf 3162443)) (node (lf 7969822190145161576596) (lf 68723570860077) (lf 827491) (lf 3408255)) (node (lf 1335331) (lf 14564270279) (lf 62129722499121) (lf 13087522846)) (node (lf 129205167055019) (lf 5436465169) (lf 3416479) (lf 113262180548666)))) (node (node (node (node (lf 188423) (lf 16107724912) (lf 188423) (lf 188423)) (lf 12684992653) (lf 63228026216531) (lf 3178789)) (node (lf 5570224147) (lf 16443220149) (lf 8389369947) (lf 3539291)) (node (lf 85232590831888008332066826) (lf 4094042145) (lf 16175145161) (lf 128652524994576)) (node (lf 1368103) (lf 120410416455883) (lf 1666395641519816754) (lf 13825761358))) (node (node (node (lf 110512261243017) (lf 835670) (lf 110512261243017) (lf 110512261243017)) (lf 3288719405) (lf 7852466261) (lf 3277107)) (node (lf 1237015) (lf 3825541145) (lf 995415378645057692) (lf 3342697)) (node (lf 10738720918) (lf 696397) (lf 1941613) (lf 10201382936)) (node (lf 3825606697) (lf 7315628109) (lf 16443580633) (lf 16912769148))) (node (node (node (lf 95118293082253) (lf 16107044965) (lf 95118293082253) (lf 95118293082253)) (lf 132503030800529) (lf 12617996333166656897094) (lf 3408193)) (node (lf 87421443301511) (lf 12617998514) (lf 5973352481) (lf 3277173)) (node (lf 2214830097) (lf 98531217785703672605851654) (lf 139104127639725) (lf 15369207836)) (node (lf 58827831894059) (lf 5302214727) (lf 139104597409980) (lf 1597494))) (node (node (lf 5301985287) (lf 102266662445218) (lf 51133398278171) (lf 3490127)) (node (lf 17044376608787) (lf 4094009373) (lf 1876195) (lf 3539327)) (node (lf 811043) (lf 15638077641) (lf 1657386792527724592) (lf 10604027934)) (node (lf 8633859947400709554314) (lf 5436416017) (lf 3547567) (lf 15369453626))))) (node (node (node (node (node (lf 1138823) (lf 138550948364346) (lf 1138823) (lf 1138823)) (lf 7315234859) (lf 132505178595529) (lf 3211543)) (node (lf 5436219409) (lf 4094107701) (lf 12765570287955624935450) (lf 3277139)) (node (lf 50029725442067) (lf 139100906021045) (lf 57731273482279) (lf 10939924496)) (node (lf 10773348927599370633250) (lf 1663051) (lf 132506789224625) (lf 10604134430))) (node (node (node (lf 10134560903) (lf 119860592590926) (lf 10134560903) (lf 10134560903)) (lf 26941189349415) (lf 102158438002440724053245970) (lf 3326245)) (node (lf 12013707411) (lf 30239992635415) (lf 8389369933) (lf 3514795)) (node (lf 121506572181645) (lf 175925618933792) (lf 59930564976683) (lf 86871619387416)) (node (lf 56628540203047) (lf 129206509461643) (lf 68727329415221) (lf 1876003))) (node (node (node (lf 221195) (lf 14630559834) (lf 221195) (lf 221195)) (lf 7583703085) (lf 14295916693) (lf 3522871)) (node (lf 30238650327059) (lf 33539064487979) (lf 778327) (lf 3178861)) (node (lf 1318945) (lf 1745101) (lf 68726792478765) (lf 86871887822876)) (node (lf 15637749927) (lf 14832771277) (lf 68727329235005) (lf 11677646894))) (node (node (node (lf 5301739531) (lf 16913309820) (lf 5301739531) (lf 5301739531)) (lf 63225610018867) (lf 5973401685) (lf 3195205)) (node (lf 1253401) (lf 4094124085) (lf 1859683) (lf 3187075)) (node (lf 88521357631641) (lf 5436416071) (lf 9298240007368016167084) (lf 138548935098396)) (node (lf 90068884532266470469812234) (lf 13960339658) (lf 3187075) (lf 1876022)))) (node (node (node (node (lf 1204363) (lf 14631329882) (lf 1204363) (lf 1204363)) (lf 7315365933) (lf 132505178546321) (lf 3293467)) (node (lf 936845489248239752) (lf 12685058227) (lf 14765744338) (lf 3490135)) (node (lf 50029859659795) (lf 139100905971869) (lf 1612345848116068390) (lf 13087408144)) (node (lf 1417385) (lf 58829979639883) (lf 132506722107568) (lf 442403))) (node (node (node (lf 13355901063) (lf 128656685744206) (lf 13355901063) (lf 13355901063)) (lf 1360113478899417126) (lf 116562394103954) (lf 3244331)) (node (lf 14161436819) (lf 1396146674501730326) (lf 139103053766869) (lf 3342691)) (node (lf 990895282853224588) (lf 680003) (lf 1630361895557480490) (lf 10200989720)) (node (lf 96218610196615) (lf 8634058123378647646346) (lf 16980549813) (lf 15704342563))) (node (node (node (lf 5033385995) (lf 131956025983066) (lf 5033385995) (lf 5033385995)) (lf 91882494582086001678942224) (lf 14832803989) (lf 3440955)) (node (lf 47830836371463) (lf 1414163272303001642) (lf 6376087631) (lf 3285391)) (node (lf 2214846489) (lf 47834058006599) (lf 110016382146554406048989228) (lf 10469425180)) (node (lf 15637749897) (lf 14832738445) (lf 1711436585662906428) (lf 11677777966))) (node (node (node (lf 5301854225) (lf 16912449638) (lf 5301854225) (lf 5301854225)) (lf 63225878470707) (lf 5973286937) (lf 3342661)) (node (lf 119307280490633) (lf 33539064504349) (lf 106994141370980030466244642) (lf 3416479)) (node (lf 88521290514576) (lf 7047094345) (lf 1974385) (lf 10603642910)) (node (lf 102815948431499) (lf 5436465229) (lf 3293443) (lf 933942)))) (node (node (node (node (lf 1597587) (lf 835651) (lf 1597587) (lf 1597587)) (lf 15906218155) (lf 63227757764691) (lf 3440927)) (node (lf 1204243) (lf 12416622741) (lf 1810525) (lf 3391835)) (node (lf 50031738707987) (lf 1135011022027194524) (lf 62129454243881) (lf 9664503824)) (node (lf 1876141) (lf 99739700883462732043010058) (lf 64329148424243) (lf 1597475))) (node (node (node (lf 110511187370119) (lf 14630469718) (lf 110511187370119) (lf 110511187370119)) (lf 11812593830) (lf 6241820755) (lf 3522863)) (node (lf 117108525703317) (lf 3825655849) (lf 139103053766813) (lf 3211625)) (node (lf 2080595991) (lf 1728707) (lf 129758144315562) (lf 10201251864)) (node (lf 3288670247) (lf 7315497035) (lf 2007225) (lf 933923))) (node (node (node (lf 13624500363) (lf 1876070) (lf 13624500363) (lf 13624500363)) (lf 132503030849705) (lf 48934106587159) (lf 3309885)) (node (lf 84023517438318590189256710) (lf 103916399648939) (lf 6375989279) (lf 3391859)) (node (lf 2214830105) (lf 47834057990151) (lf 132507057873101) (lf 10469687324)) (node (lf 58827026571307) (lf 44535523139655) (lf 139104664395965) (lf 138550143057966))) (node (node (node (lf 5301985291) (lf 16107061360) (lf 5301985291) (lf 5301985291)) (lf 92487031301390908245950482) (lf 119311240331416) (lf 3244363)) (node (lf 7969822186296669536392) (lf 68723570860061) (lf 860261) (lf 3441023)) (node (lf 319523) (lf 15638012103) (lf 62129454063665) (lf 113260301500446)) (node (lf 129204361715851) (lf 7583965261) (lf 3449251) (lf 12482953274)))) (node (node (node (node (lf 319495) (lf 933955) (lf 319495) (lf 319495)) (lf 15906349229) (lf 50033618214931) (lf 3195173)) (node (lf 3422773267) (lf 9002857885867424759956) (lf 6241869853) (lf 3244381)) (node (lf 85232590957988797898440714) (lf 3825606689) (lf 16175145129) (lf 131951059927056)) (node (lf 30239724216359) (lf 129206509478091) (lf 1666395641519685682) (lf 704547))) (node (node (node (lf 900812294115631238) (lf 15704342614) (lf 900812294115631238) (lf 900812294115631238)) (lf 3288719401) (lf 7852499029) (lf 3309875)) (node (lf 17044108140563) (lf 11511025036863824265240) (lf 1135028616763703452) (lf 3359083)) (node (lf 10738720918) (lf 11953940565911115726914) (lf 68727060930667) (lf 128653061865496)) (node (lf 7046832169) (lf 14027432139) (lf 134155989614776) (lf 11677384750))) (node (node (node (lf 112710479126669) (lf 16108003440) (lf 112710479126669) (lf 112710479126669)) (lf 797232803100295312) (lf 12617996333166656897046) (lf 3506497)) (node (lf 86871620378770) (lf 12617998506) (lf 1585318752055656528) (lf 3309941)) (node (lf 270365) (lf 113812943986823) (lf 139104396091597) (lf 10469818396)) (node (lf 58827026554891) (lf 12322848423588720623686) (lf 139104597278908) (lf 13825065014))) (node (node (lf 5301985311) (lf 98968060313746) (lf 51133398212635) (lf 3178833)) (node (lf 17044376608779) (lf 8389107757) (lf 1908965) (lf 83572547584016)) (node (lf 1368227) (lf 15638143177) (lf 1657386792259289136) (lf 15369224222)) (node (lf 8633913990596238000266) (lf 7583965201) (lf 3383707) (lf 12483084346))))) (node (node (node (node (node (lf 1204359) (lf 13826023502) (lf 1204359) (lf 1204359)) (lf 4094042157) (lf 114912858284177) (lf 3162395)) (node (lf 114910844690577) (lf 7852204085) (lf 12765570287405265141786) (lf 3359063)) (node (lf 32437539397643) (lf 103916399599773) (lf 57731273252903) (lf 95667175669776)) (node (lf 1384611) (lf 50033081294923) (lf 132506990739664) (lf 138549069316126))) (node (node (node (lf 11208302727) (lf 13825253454) (lf 11208302727) (lf 11208302727)) (lf 3288719403) (lf 102158438020455122562727954) (lf 3162407)) (node (lf 14161191059) (lf 11437233557518980268054) (lf 6241755165) (lf 3539297)) (node (lf 846764701413179532) (lf 1597507) (lf 1630362445917470794) (lf 10200834072)) (node (lf 56628003266567) (lf 129207314768011) (lf 13724904574675183108148) (lf 1335397))) (node (node (node (lf 352267) (lf 15369715802) (lf 352267) (lf 352267)) (lf 3288670225) (lf 14832836821) (lf 3211577)) (node (lf 47830836371475) (lf 33539064487963) (lf 778319) (lf 3244397)) (node (lf 18144022470681) (lf 1876181) (lf 68727060930637) (lf 10469269532)) (node (lf 12416589993) (lf 15906513101) (lf 68726792364093) (lf 119858445107246))) (node (node (node (lf 2080514055) (lf 15704342630) (lf 2080514055) (lf 2080514055)) (lf 63225878454323) (lf 5973401673) (lf 3227973)) (node (lf 101715094462613) (lf 4094124077) (lf 63229100089443) (lf 3219847)) (node (lf 88521357631633) (lf 5973286983) (lf 8855504637150434525356) (lf 10603487262)) (node (lf 102816082665643) (lf 13960339654) (lf 3195139) (lf 835638)))) (node (node (node (node (lf 1335435) (lf 1876035) (lf 1335435) (lf 1335435)) (lf 11879686315) (lf 1080978823225868432) (lf 3490077)) (node (lf 936845490254913676) (lf 12148170901) (lf 14765744330) (lf 3211609)) (node (lf 32437673615371) (lf 139100905906333) (lf 1612345298024710182) (lf 113259361976336)) (node (lf 1482921) (lf 50033081278475) (lf 1085497268139327664) (lf 1335350))) (node (node (node (lf 13356032135) (lf 131955220676686) (lf 13356032135) (lf 13356032135)) (lf 96768768688294) (lf 119860928987282) (lf 3309867)) (node (lf 945853788350218387) (lf 1396146124410372118) (lf 121510733455517) (lf 3424615)) (node (lf 990895282651824268) (lf 811075) (lf 130307900137643) (lf 102264782405656)) (node (lf 95668787273890) (lf 1679437) (lf 16443416757) (lf 15704809578))) (node (node (node (lf 5033517067) (lf 14630666330) (lf 5033517067) (lf 5033517067)) (lf 97318524526737) (lf 16443416725) (lf 3506491)) (node (lf 47832447049751) (lf 1414163272303001626) (lf 6376087583) (lf 3375473)) (node (lf 2214846489) (lf 56630151028807) (lf 110016824868412175078228012) (lf 102265050841116)) (node (lf 8560118009301034123400) (lf 15906480269) (lf 1711436585126035516) (lf 128654538260526))) (node (node (node (lf 5301985297) (lf 131957099724906) (lf 5301985297) (lf 5301985297)) (lf 63225610002451) (lf 12691760790363645214744) (lf 3211591)) (node (lf 6789122479188201341064) (lf 68723570860085) (lf 125359560868002) (lf 3359103)) (node (lf 88521290481808) (lf 7047159881) (lf 62129722695761) (lf 102265185058846)) (node (lf 129205167038635) (lf 5436465225) (lf 3326211) (lf 16912449590)))) (node (node (node (node (lf 873787397950750854) (lf 1597542) (lf 873787397950750854) (lf 873787397950750854)) (lf 12685025453) (lf 63228026200147) (lf 3490079)) (node (lf 1812127763) (lf 16443187381) (lf 6241869909) (lf 3440987)) (node (lf 50031738707979) (lf 4094107697) (lf 13282128667113555558440) (lf 15369109520)) (node (lf 1876149) (lf 99740291179273090748661770) (lf 63228563054643) (lf 1597603))) (node (node (node (lf 92919001391241) (lf 827478) (lf 92919001391241) (lf 92919001391241)) (lf 11745444006) (lf 7852433491) (lf 3211569)) (node (lf 117110136316053) (lf 3825655833) (lf 139103053717661) (lf 3260777)) (node (lf 10551960966121102983190) (lf 1859779) (lf 1062978719843958954) (lf 119856968712216)) (node (lf 3825541159) (lf 6241787981) (lf 1908953) (lf 1335410))) (node (node (node (lf 111062084059275) (lf 15704342629) (lf 111062084059275) (lf 111062084059275)) (lf 132503030849681) (lf 48934106488855) (lf 3350935)) (node (lf 84023517546404981246148614) (lf 103366643826858) (lf 6241853521) (lf 3424627)) (node (lf 2214830105) (lf 56630687883271) (lf 132507057873069) (lf 119857237147676)) (node (lf 58827831877675) (lf 5436465227) (lf 139104127525053) (lf 12482723894))) (node (node (node (lf 3154370567) (lf 138554572243056) (lf 3154370567) (lf 3154370567)) (lf 92487031319405306755432466) (lf 1794139) (lf 3342667)) (node (lf 7969822190145161576584) (lf 4094074909) (lf 893029) (lf 3473791)) (node (lf 352291) (lf 13490512009) (lf 1657386792527921232) (lf 10603905054)) (node (lf 129205167022219) (lf 5436448785) (lf 3482023) (lf 119859250413626)))) (node (node (node (node (lf 581639) (lf 1597554) (lf 581639) (lf 581639)) (lf 15906218125) (lf 63227757748243) (lf 3227941)) (node (lf 5570256915) (lf 31339772796967) (lf 68725718605853) (lf 3318163)) (node (lf 1286173) (lf 175925887434800) (lf 15638012073) (lf 9664610320)) (node (lf 56628003282983) (lf 129207314784459) (lf 1666395090623021106) (lf 1335382))) (node (node (node (lf 900812294652502150) (lf 16107044950) (lf 900812294652502150) (lf 900812294652502150)) (lf 3288719377) (lf 14564368595) (lf 3359031)) (node (lf 30238650343447) (lf 12416622745) (lf 1135028616763637916) (lf 3391851)) (node (lf 1310879) (lf 1646787) (lf 62129722712141) (lf 131951596797976)) (node (lf 7046897705) (lf 14832738507) (lf 2072701) (lf 11677491246))) (node (node (node (lf 918828891648401546) (lf 933989) (lf 918828891648401546) (lf 918828891648401546)) (lf 1080961229026328744) (lf 12617996333166656798742) (lf 3522881)) (node (lf 83573018345606) (lf 103366643826858) (lf 1585318752055656480) (lf 3342709)) (node (lf 2214797329) (lf 113263121064130) (lf 139104396091565) (lf 128653330300956)) (node (lf 58827831861259) (lf 114363102478534) (lf 139104060407996) (lf 704566))) (node (node (lf 9961593097067841011718) (lf 1482805) (lf 50033349713947) (lf 3211601)) (node (lf 32437673631771) (lf 8389107741) (lf 1941733) (lf 85771570872336)) (node (lf 1400995) (lf 14564270217) (lf 132507057856721) (lf 10604036126)) (node (lf 1417261) (lf 101553901283135817486237712) (lf 3211535) (lf 128655343566906))))) (node (node (node (node (node (lf 1335431) (lf 704579) (lf 1335431) (lf 1335431)) (lf 3288702989) (lf 132505178595473) (lf 3244315)) (node (lf 792721505079361672) (lf 7852236853) (lf 121510733439179) (lf 3408215)) (node (lf 50031738724379) (lf 139100906021037) (lf 1612345848116297798) (lf 9664118800)) (node (lf 1417379) (lf 58829174317131) (lf 132506990739632) (lf 11677319203))) (node (node (node (lf 13355786375) (lf 15369617486) (lf 13355786375) (lf 13355786375)) (lf 3288719399) (lf 120410819158163) (lf 3309863)) (node (lf 12013723795) (lf 1396146674501828646) (lf 8389369885) (lf 3162467)) (node (lf 990879889489035404) (lf 581699) (lf 1630362445917470762) (lf 10939990040)) (node (lf 56628540137479) (lf 8043708269824413548682) (lf 13724936101521842143284) (lf 835619))) (node (node (node (lf 614411) (lf 14630568026) (lf 614411) (lf 614411)) (lf 7583703081) (lf 16443449557) (lf 3359035)) (node (lf 47832446984211) (lf 33539064422427) (lf 778271) (lf 3309933)) (node (lf 2214846493) (lf 1026937276964864194) (lf 68727060930605) (lf 10940022812)) (node (lf 11879653513) (lf 14027432077) (lf 1711436585663037532) (lf 11677769774))) (node (node (node (lf 5301739527) (lf 16107044966) (lf 5301739527) (lf 5301739527)) (lf 63225475784723) (lf 5973401625) (lf 3260741)) (node (lf 101715631349911) (lf 4094124061) (lf 106993846205060452603936802) (lf 3375485)) (node (lf 88521357598865) (lf 7047028807) (lf 9298226494919463764140) (lf 10940039198)) (node (lf 96218878664843) (lf 13893189830) (lf 3227907) (lf 15704342582)))) (node (node (node (node (lf 1597579) (lf 1597541) (lf 1597579) (lf 1597579)) (lf 12684992683) (lf 1728595) (lf 3359007)) (node (lf 936845490254913672) (lf 16443154611) (lf 120960977617098) (lf 3293529)) (node (lf 50029859659787) (lf 851282596235411612) (lf 1908841) (lf 9664380944)) (node (lf 1876137) (lf 58829174300683) (lf 64329148555347) (lf 12482723875))) (node (node (node (lf 891803995751907463) (lf 13825359950) (lf 891803995751907463) (lf 891803995751907463)) (lf 96768768688294) (lf 1744981) (lf 3359023)) (node (lf 86321931657363) (lf 1515577) (lf 139103053766861) (lf 3457383)) (node (lf 1302559) (lf 1630403) (lf 129758144512202) (lf 13087473688)) (node (lf 92370185240710) (lf 5436448843) (lf 2007273) (lf 16107044899))) (node (node (node (lf 11476770955) (lf 138553095848026) (lf 11476770955) (lf 11476770955)) (lf 132503030849709) (lf 9003002018649834406036) (lf 3522875)) (node (lf 47832446984199) (lf 1414163272302936090) (lf 6376054863) (lf 3457393)) (node (lf 2214846481) (lf 56630687899719) (lf 110016824881924623227781164) (lf 13087506460)) (node (lf 1400875) (lf 8707854109071898132620) (lf 139104664527069) (lf 131953073193006))) (node (node (node (lf 3154370571) (lf 15704408170) (lf 3154370571) (lf 3154370571)) (lf 63225878437907) (lf 14564368537) (lf 3342663)) (node (lf 7969714099905612644488) (lf 33539064438813) (lf 1876069) (lf 3383707)) (node (lf 88521156264080) (lf 14027399367) (lf 62129722695729) (lf 10603749406)) (node (lf 102816082649227) (lf 7583965263) (lf 3350935) (lf 13087752250)))) (node (node (node (node (lf 1105927) (lf 15705071722) (lf 1105927) (lf 1105927)) (lf 15906250925) (lf 63227623530515) (lf 3522847)) (node (lf 3422740499) (lf 12685058197) (lf 6241869901) (lf 3490139)) (node (lf 85231410240267290920763402) (lf 4094107681) (lf 13282160193960214593576) (lf 9664512016)) (node (lf 1026919682631073954) (lf 99740291233316286277107722) (lf 1666395641519816786) (lf 13825064995))) (node (node (node (lf 110511187435657) (lf 1876054) (lf 110511187435657) (lf 110511187435657)) (lf 1450033) (lf 6241853525) (lf 3162419)) (node (lf 954862087519248530) (lf 3825639449) (lf 139103053652125) (lf 3309929)) (node (lf 10738720918) (lf 630857) (lf 129207784521898) (lf 10201374744)) (node (lf 7046766631) (lf 7315529805) (lf 1908921) (lf 16912449571))) (node (node (node (lf 86321394720907) (lf 15705350250) (lf 86321394720907) (lf 86321394720907)) (lf 132503030833297) (lf 47834326425623) (lf 3375425)) (node (lf 87421443301523) (lf 103366643826858) (lf 6241787937) (lf 3178869)) (node (lf 2214830097) (lf 98530627489893313900199942) (lf 139104127639757) (lf 10469810204)) (node (lf 32438747488267) (lf 5436465223) (lf 139104597410012) (lf 548918))) (node (node (node (lf 5301854215) (lf 16912449650) (lf 5301854215) (lf 5301854215)) (lf 102816485367955) (lf 51133398278219) (lf 3457359)) (node (lf 7969822190145161560200) (lf 8389107765) (lf 958565) (lf 3506559)) (node (lf 417827) (lf 14564335817) (lf 1657386792527921200) (lf 119857371365406)) (node (lf 6862972516324592599178) (lf 7583965257) (lf 3514795) (lf 12483076154)))) (node (node (node (node (lf 2617434119) (lf 16913031292) (lf 2617434119) (lf 2617434119)) (lf 8707709976289488486540) (lf 63228026183699) (lf 3260709)) (node (lf 5570453523) (lf 31339772796951) (lf 8389369941) (lf 3375457)) (node (lf 85837127663781805736280076) (lf 175925887434784) (lf 1080992018976014504) (lf 138548129792016)) (node (lf 56628540153895) (lf 129207314800843) (lf 2007157) (lf 14630469667))) (node (node (node (lf 1138699) (lf 933974) (lf 1138699) (lf 1138699)) (lf 7583703087) (lf 14832804051) (lf 3408183)) (node (lf 47830836387863) (lf 12416524441) (lf 1135028616360984732) (lf 3457387)) (node (lf 10738720918) (lf 1679561) (lf 62129722712109) (lf 10201481240)) (node (lf 11879653543) (lf 15906480331) (lf 68727329366109) (lf 13087653934))) (node (node (node (lf 918828892453707914) (lf 1876082) (lf 918828892453707914) (lf 918828892453707914)) (lf 1466419) (lf 12617996332616565440534) (lf 3547567)) (node (lf 86871620378758) (lf 12550815914) (lf 1585318752055590944) (lf 3252619)) (node (lf 270361) (lf 109964519030918) (lf 132507057627309) (lf 131951865233436)) (node (lf 90067113590792198824411146) (lf 114363102478534) (lf 3129438) (lf 14630469686))) (node (node (lf 9961593105863934033926) (lf 3825639475) (lf 12765570287955625001034) (lf 3244369)) (node (lf 50029859676187) (lf 95509714816837451367415836) (lf 2007269) (lf 86871082516496)) (node (lf 1466531) (lf 15638012041) (lf 132507057856689) (lf 128653464518686)) (node (lf 3288703019) (lf 132505178595533) (lf 3244303) (lf 131953878499386))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1c1243cc4f50a99 0xf6a43dc249047e 0x21fe1f7887d898a 0x2206193832d0a0d) (w 0xf8a441c377068d 0x183a442c3e706de 0x1bbc32b460f8dde 0x22260888134910f)) (q (w 0x1972445c40107c5 0x131c270465d8bf2 0x183c34f488d82a2 0x17ec37685de911f) (w 0x1a7c37786ec9123 0x138444ac5df1127 0x22663778646912f 0x60c334869d0c41))) (q (q (w 0x17d4357489b8676 0x18ba44ec50d0d5f 0xe7c244462f910e 0xcc419a852e913f) (w 0x228e1dd83e49143 0x229637686ef0d99 0x229e2008405068d 0x1b12454c5f90c2d)) (q (w 0xcec2a686650dbe 0x22ae0f882348a9b 0xf92456c1a30455 0x8fc19148af87d2) (w 0x212c24d875e9163 0x22d637b85de9167 0x22de2ef85f90df1 0xb9c3af46178c2e)))) (q (q (q (w 0x22ee1a483e49173 0x22f63b481f10ed9 0x20ca45fc0d9027d 0x18da460c4c10986) (w 0x9cc30c86378dc6 0xba418e42738306 0x231612782309187 0x1612463c8990cad)) (q (w 0x154429748c98aa2 0x233618482d89197 0x233e404879d0029 0x196c350c6a30d41) (w 0x19da469c4df11a3 0x1a8c33c46778da2 0x17ce2f986408cf3 0x1dda320c88f09bd))) (q (q (w 0x1bbc348488f8992 0x193246ac69f0d23 0x1bac32448d78bee 0x1a5a46dc61111b3) (w 0x1e8400a48d791ae 0x234c19047a19016 0x1ee440f801491a7 0x1fbc3c8801491bb)) (q (w 0x1bce37985de8f23 0x123245bc8b70c85 0x238625788df8732 0x18c2468c8d10641) (w 0xccc24446318bea 0x1bbc31e48e38662 0xaac473c65711cb 0x13f427f85d691d3))))) (q (q (q (q (w 0x1a26370868891d7 0x52342c6ef0d09 0x18ca377c7d90f1a 0x12bc1a346338bf2) (w 0x23b6342869e8f1b 0x1852477c6eb0dd1 0x1e740cb45f78bee 0x198419d4615906e)) (q (w 0x13f427f85d891e3 0x218c3dc819691e7 0x60c2f786228f73 0x188e1d0848c8bdf) (w 0x4ea431c0a90915 0x130c3f948f581ae 0x23e626184de91ef 0x1a1c47dc6eb0d25))) (q (q (w 0xd7e197835e91fb 0x20ca447c88f0ee9 0x223e44784d1099a 0x1d8a47fc419108d) (w 0x1bb2480c2e905ce 0x1bb62ef8321110e 0xb9c3ad488785fa 0xb9c40049038ff6)) (q (w 0xbf43e949058ec2 0xbf443849078e92 0x1efc00a49098eba 0x1e6400a47898f12) (w 0x131c3ba4799900a 0x13943bf490b8986 0x1d6a487c783121b 0x24463fd877d01fa)))) (q (q (q (w 0x162a37bc6a30ded 0x1032489c37706f6 0xf941f383770776 0x17d62fa86ce922b) (w 0x1b3e1a083430819 0x8ca48bc23d0645 0x1b8436a4919846e 0x246e29c85868dab)) (q (w 0x211a48ec1630275 0x124248fc7df0346 0x159a490c3310666 0xa4416c456789fa) (w 0x79411849238512 0x231e46382cc924b 0x7e2493c1430279 0x24a616c82df041e))) (q (q (w 0x1864495c6e30bc1 0x76c496c1830002 0x1bac369492f83a6 0x178c2f080008da7) (w 0x178e0d188388bc3 0x372498c36f06bd 0x20fa499c0030016 0x24de156893584d6)) (q (w 0xf9249cc9330281 0x218c0a0493b8056 0xf9c49883e290c7 0x24f610681fa9263) (w 0x8d249fc2350466 0x24dc49c8199127a 0x24f6160879d01c6 0xf0c4a0c43f097d)))))) (q (q (q (q (q (w 0xe841f18491091a 0x58c06c80d7119e 0x1f0a4a1c13d0282 0x24dc49e85e38bc6) (w 0xc8432b85fb0c7a 0x8cc2f1493d846e 0x17ec31e89370332 0xba449e831f0cae)) (q (w 0x594387493d856a 0xc8c17e823d0ea6 0x18f42fd8657063e 0x1f0c494825f0552) (w 0xb8418f49458f3a 0x29c2fd82d90cae 0xa415580dd0c7a 0x20f24a3c0b90332))) (q (q (w 0x17340b7853b04aa 0x252617084930242 0x5bc1298301032d 0xf9429d8085107a) (w 0x233c1c1802b0a52 0xb644a48863091a 0x1aec37482a904be 0x19642fd85f10c7a)) (q (w 0x83411b83230cae 0x251c11a8233039e 0xad449e87f3128a 0x1f744a187331272) (w 0x249c0a0813d0172 0x20dc3ce88411042 0x230448584c31076 0x5f411a4085898a)))) (q (q (q (w 0x24f649f86bb82f6 0xd1a0d6c17b0359 0x17e4327493f8806 0x193e276852e8bf3) (w 0x14e4410839f106e 0x131425382f30b9a 0xad439949438986 0x252609e8163128b)) (q (w 0x25243a989431081 0x242c26180851242 0x50405c82a91182 0x1b9c135817d1216) (w 0x17c431f86470bf6 0xba442045f18c92 0x130c13585f10596 0xf2432745f1839e))) (q (q (w 0x4ec16c8121097e 0x10fc21580a90156 0x1fcc1cf8491091a 0x230441b88091042) (w 0x242c26184c5010a 0x18fe05c8140897f 0x12fe0be85f1097d 0x20fc25f84c30fb9)) (q (w 0x13b429b44bf8986 0x68c28645f1873e 0x1e742f888208c8f 0x130c2628085106e) (w 0x13b2042c921097e 0xb3225fc18109f2 0x21446045f185d2 0x19261cf83e6810b))))) (q (q (q (q (w 0xe7c327c4c31041 0x14c24a1c4c51182 0x167c2eb49498aa2 0x253601682329297) (w 0x176a4a7c1f10461 0x175a4a8c59f05c2 0x2a40a049538aa2 0xd1c255848c92ab)) (q (w 0xcbc29784fd0aae 0x255e1f383e306de 0x12243c6c4ab0f19 0xcbc25f895692b3) (w 0x23044a1808507ce 0x193e262864e9287 0x130c46749439286 0x14e44a549578056))) (q (q (w 0xe84248494b8b2e 0x1afe36886be92b7 0x1b4610782150461 0xb320dfc1bf0461) (w 0x1aec3c4495d84d6 0x76429446bb802a 0x1af637586bc92bf 0x21441b878d0919)) (q (w 0xf8c1b7832f1182 0x2586261864f07ce 0xf924b1c4410855 0x16042b249658806) (w 0xa3c0fc85d90466 0xa41f2827b0322 0xb6c053801512ae 0xe644a1808505b2)))) (q (q (q (w 0x1e740a088370742 0x230448589610662 0x9ea4abc4c30c9e 0x130c3ce8141014e) (w 0x2144ab83031216 0x36406b801492cf 0x251c128823292d3 0x24a44b4894502de)) (q (w 0xc0c184861512ce 0x50c3ee8957060e 0x250c042813d0282 0x25841d083311216) (w 0x130c3ce88c10c9e 0x66449e85e2928f 0x258c2ed45e3926e 0x1d4c25988630916))) (q (q (w 0x195c18f82e105ce 0x25142f1863d0bf6 0x251c47b8943010a 0x1e744b487dd0172) (w 0xcc4460864f0742 0x4f40a184c312c2 0x139429540859216 0x20e4272883e8bc7)) (q (w 0x18f629c85dc8bf7 0x21648580850281 0x1492327c5f90595 0x8dc2c5479d8a72) (w 0x1a0637186809183 0x1b8c33848f78cc2 0x242e1cf84908ce3 0x24a616f817d1251))))))) (q (q (q (q (q (q (w 0x1c6a49bc5a90bb5 0x8fc4a1c7cf047a 0x21ec4a149458442 0x251e29d85cc9287) (w 0x15e24abc0290281 0x1b8435649618a76 0x1b8622283468d5b 0x14a24a5c94b0a49)) (q (w 0xcbc1f349678d7e 0x1cbc393801492d3 0x25a619889688e4f 0xcec000892b0cc1) (w 0x984134892c8cc3 0x6160c280149257 0x17724b5c379068d 0x111c2eb496d85c2))) (q (q (w 0x20cc0838752888f 0x174c14c831292df 0x12ec1a184bc92e3 0x12f61fd84e08977) (w 0x12be257839d0919 0x1c1a4b9c39f07b9 0x25de3dd897580d2 0x25e624883bd0915)) (q (w 0x25ee26880bf0269 0x13724bec6eb0c21 0x23ec378497f912a 0x260e2ef847f1303) (w 0x19824c2c4c10932 0x175a4c3c385071a 0xbf418f49898436 0x263629d85249317)))) (q (q (q (w 0x263e22e88ed09c1 0x2224349c97d0d25 0x19824bec1110906 0xb5a208c41b0822) (w 0x4d24c8c28f0532 0x1264241499381fa 0x6fe0df8234932b 0x13724cbc38307c5)) (q (w 0x19d246ac48111aa 0x41ca85ed0caa 0xe6c2ab852e9333 0x26760b3813e9337) (w 0x267e28883f70ae9 0xaa24d0c1650279 0x185c09a48b7916e 0x26961f785749347))) (q (q (w 0x1a2a09bc0b9026d 0x117437bc5df0dee 0x185e30b8888934f 0x25fa378c6f10bbd) (w 0xc243a449a9894e 0x26ae24c849b0fa6 0x1ba637486eb0de1 0x12644bf46eb8b8e)) (q (w 0x19ae335833a935b 0x263a4d3c0cd134d 0x1a2a4d7c0c102be 0x17e437c468b8d46) (w 0x26ce2ef82d11363 0x1da24dac13b0ed1 0x197c32149b7924e 0x197e0af897e8c87))))) (q (q (q (q (w 0xf9a4dcc3e30f81 0xab24ddc1410056 0xfbc2bc49bd8c86 0x27060668134937f) (w 0xcea452c8a50bbd 0xfa44cb46658cca 0x73c1c185329387 0x271e08882d0938b)) (q (w 0x120a1f0c34907c1 0x19a419d49c98222 0x272e26685de8cd3 0x177a4e6c2090a99) (w 0xffc1f146f58dea 0x6dc28b49cf8736 0xd1a0dbc5070a1a 0x23dc19d49d1939e))) (q (q (w 0x1a5e351869691ef 0x5444e9c13d0ed1 0x26c42ef49d58286 0x275e06682a89363) (w 0x137a4d8c9b10599 0x224e24c89cb1126 0x120244ac89509bd 0xf6a4c0c5df1302)) (q (w 0xd4443f49cb86a2 0x276615a832290ff 0x10a225fc335097d 0xcbc1ae44298666) (w 0x9ee0bf827a86bb 0x7ea0fbc17d03ed 0x5f40fc41fb82fa 0xe9e19883a683f3)))) (q (q (q (w 0x10b2215c3330855 0x5ec0d7442d8666 0x9e60bf8278835f 0x15921d5c3310755) (w 0xcc41d4456589fa 0x147e27d851e8753 0x15822b4c4fd0ad1 0x13f42b1456189fa)) (q (w 0x258e19989628ac7 0x782276c18109d9 0xca41cb41e182ea 0xe561948394872f) (w 0x78a1c9c3290725 0x13cc28a41e382ea 0x145e27985168a2b 0x16922d3c4f70b4d))) (q (q (w 0x5dc13a45a589ee 0x9c60bb827084eb 0x152a2a7c4f50a9d 0xcac212454b89ea) (w 0x10861958420884b 0x77a211c32b0845 0x5cc0d441df82ea 0xd6619383588353)) (q (w 0x13a21abc32706ad 0x5e427344e982f2 0x13ae0bc84ea89cf 0x2652444c4cd1111) (w 0x5dc13949958982 0x2666194899884e7 0x263a497c175125d 0xca44c3498f8986)))))) (q (q (q (q (q (w 0x26b626089ac930f 0x2352208c32b0821 0x131c44948d58982 0x26be23389ae9127) (w 0x22f5c5eb0001 0x179400045ed8bda 0x179e2f380008bcb 0x60a000c5e90001)) (q (w 0x186c0c145e98c32 0x186e30e81828c33 0x60a30ec61f0305 0x198c19d41838c42) (w 0xcee333833a8c3f 0x18322efc6f90bbd 0x1b8c353460d8d46 0x180637186008c43))) (q (q (w 0x1892302c6e30c09 0x1b8c31446258dc6 0x179637285e48c53 0x187a30cc6e50c31) (w 0x1b7c2f3461f8dca 0x186e36f861a8bcf 0x1ad2331c6df0cc9 0x1b2c00046658d96)) (q (w 0x1876365861c8003 0x182a19dc6cb0675 0x1a74347460b8d3a 0x17ae34e85ea8ccf) (w 0x17b2334c69d0cd1 0x5ec00a45ed8caa 0x6260c4801482f7 0x520c0c1810029)))) (q (q (q (w 0x5f400a417182e2 0x5fe0bf801482fb 0x520c3c1870029 0x1d9c00a46558f4a) (w 0x1a763d480148d1f 0x52351c7b50029 0x1d1c00a46a78f62 0x1b2e3d680148d6b)) (q (w 0x65a00ac7030029 0x340cb4007800e 0x460088196801b 0x13a20cbc795032d) (w 0xcb427344e9865a 0x13ae19684ea89cf 0x139a274c4f109d1 0x13c427544e789e2))) (q (q (w 0x13b619a84ec89d7 0x5c20c0c3350301 0x203c32a41718f26 0x65e40881968cab) (w 0x1a72347c7710d1d 0x2074351469d902a 0x1a9e40c86a68d47 0x1b2a35ac74f0d69)) (q (w 0x1c2c00a46cb902e 0x1b7e26889c0802b 0x269a371c4cd12f9 0x4cc22f46e589a2) (w 0x1bcc47d8689090a 0xe2c4e546f98de2 0x1d1e46c82cc8e07 0x260a3b3c2e7063d))))) (q (q (q (q (w 0xf242c447958716 0x1ea644886568f4b 0x18ea3d6c8a50af1 0xe641f1463b8bd6) (w 0x1d1e3a386108f63 0x16142c582170acd 0x263435f86f48f6b 0x1592408c7cd0f9e)) (q (w 0x17ba4bec5db0436 0xac09f498385f6 0x22964528574934f 0xc824e0c7a90645) (w 0x1c3c449cb8cae 0x226a4edc00d0022 0x14ec3d649dd83aa 0x2786026839293bf))) (q (q (w 0x261a4f1c40f0915 0x120424189e5883e 0x1ba42e549e78996 0x27a605c845e8dd3) (w 0x16223d4c7a9063d 0x23bc11b85cd0a72 0x241c4f5c6f1110e 0x27be1af83e493db)) (q (w 0xf8c1d589f18006 0x27d62c985ca93e7 0x15a24fbc4410bb5 0x14bc29b89f98426) (w 0x27f633486b693f7 0x27fe2a586690d8d 0x15162a385451135 0xd622a3c53b0ae9)))) (q (q (q (w 0x175a1acc5ed0cde 0x28062d4897d92fa 0x1222501c5a90bad 0xf6c502c40f0706) (w 0x22d4344867908be 0xba43764a078de6 0xa6614c85dc9413 0x276a505c3bd0a5d)) (q (w 0x23dc21149db8f92 0x124c4d585dc8847 0x11fc1e984da9357 0x1a2447d86a108b2) (w 0x283637986f1116a 0x2832507c0770cc1 0x12dc1a34a0d8832 0x17bc3644a11896a))) (q (q (w 0x111e22284469427 0x171a50ac15f063d 0x82c2a54a178a76 0x279a50cc5c70b96) (w 0x1da407f89a30032 0x1c140b481670e92 0x1f1c0a184df07e2 0x58c48349e78f0e)) (q (w 0x16241bc85869437 0xd4c00c845c943b 0x19ac03885ec943f 0xf6a510c3ed07d6) (w 0x17b2511c3b50762 0x28961ed80470032 0x1e22513c3bf0751 0x1a6c2544a298152)))))))) (q (q (q (q (q (q (q (w 0x27c21044a98cc6 0x14ba04fc5990b2e 0xe5a34dc553073a 0x27321cbc3db008e) (w 0x27362ba857b0772 0x28ae1dc83b10a49 0x2862516c5ef0d71 0x27a50cc6690d8e)) (q (w 0xc1c0fc48f791ee 0xfa42c24a2f85be 0xb6c145827a9463 0x4d251ac2df1467) (w 0xdec46446418c82 0x32c4c3437b86ee 0x28e61a88458946f 0x117c23f810b146d))) (q (q (w 0x103c2cd4a378902 0xea42464a3b8916 0x122c215800b147b 0x3dc05080b6947f) (w 0x25b419040b781ea 0x290635088f892db 0x281e1a88137140d 0x1bcc34489e308b1)) (q (w 0x129c4f54a4386a2 0x1ca450d81630e92 0x1da43e58a4308ce 0x129c3a449eb8fa6) (w 0x1a8439484df02c6 0x1f2c52188b508ce 0x1f4c3b489eb07d2 0x6ec28a49d393a6)))) (q (q (q (w 0x165c2df85750af2 0x281c24584e7081e 0x19a40b186210d6e 0x128c394874911e2) (w 0x119c2318465094e 0x17d435084e109be 0x1bcc37a88b50daa 0x1f1c4e987cf07de)) (q (w 0x1f4c29087690f7a 0x103c4f449d38fa2 0x1bcc344848b0276 0x1f2c0a1876906a2) (w 0x4e406c8a2893d3 0x1ca4245848d074a 0x274a09cc14302be 0xabc18f49d393d2))) (q (q (w 0x4de09b845e93d3 0x1adc0b381b70b1e 0xfc43348a190e0a 0x119426f872907d6) (w 0x23bc350846708c6 0x22d44bf86890d5a 0x1f2c1a886f30de2 0x1da43de87c70ad6)) (q (w 0x290445a458f8a42 0x163e2c787cf07de 0x27ae25884ad068d 0x1f4c24989b70b1d) (w 0xf244fc458f8fa2 0x274a4fcc52f0a6e 0x18ac0f0458f8b1e 0x163c3e149d38c36))))) (q (q (q (q (w 0x287411b83208b1f 0x16a4170839d068e 0x15444a985dd0a5e 0x23c2503c7c90f7e) (w 0xec450cc3970ce2 0xfbc43f846506a2 0x137c27087c3086e 0x197450387cf07de)) (q (w 0x22d42ef86770d42 0x1f1c3e584bf0dea 0x4e429087c50f7a 0x232209cc7c50ed2) (w 0xfa41f787cf0a32 0x281c0ad84de940f 0x12cc3a488b50d42 0x163c09c84930f1a))) (q (q (w 0x4e63e287c90f7e 0xe0c2c7c5bf0a49 0x290c340848d013e 0x1f1c24f84d511e2) (w 0x1b5427287c50f7a 0xfb437886bd0de6 0x27b43e9468187d6 0x1a044f6c9a10e92)) (q (w 0x1f4c1f483f10e0a 0xe0c2c785968d03 0x281e245848d081e 0x137c1f786810f9d) (w 0x1b5435e86a1140e 0x139437986f1116a 0x1f343b487c50f96 0x26843a446818fa6)))) (q (q (q (w 0x27b41f88705094e 0xfbc3e783e90fa6 0x1f424f6c3f10e0a 0x1a064db81390d02) (w 0x123420783831295 0x1b5435e894b8916 0x286e27286f30de2 0x1f143e687d10f96)) (q (w 0x137a09cc1390d02 0x26dc45a86a113da 0xc8a340c4930ed2 0x173c11b85bb055e) (w 0x1f3c28c85850b16 0x25fc1f483ef08c2 0x22d4350849309be 0x1d240ad85df0cba))) (q (q (w 0x4e4340878d0966 0x4e63e287c90f7e 0x117a340c40f0911 0x14ba4f6c41d018a) (w 0x14641a34a298aa6 0xf6c2098a209483 0xd4450f89ed08b2 0x127c23184da943f)) (q (w 0x11c423783469443 0x3344f1845e9487 0x1a243e283510f76 0x1f2c09c87c30de6) (w 0x118c0388a0e948b 0xfb41a889ed143e 0x220a507c3d507d6 0x1f0a441c4450786)))))) (q (q (q (q (q (w 0x1e1c3de87c7141e 0x19dc37986890fa2 0x137a507c7cb0dea 0x1a842498a0f02a2) (w 0x4e609c8a45116a 0xc82507c2e9063d 0x163c04f4a1f85d2 0xf4e0db835107a6)) (q (w 0x163e2d583030bb5 0x19d2522c3830919 0xe5c03880770bda 0x77a1cbc35113da) (w 0x165a33ac5e90c52 0x4da523c6f30daa 0x1a5c4f387cb06a2 0x224445a869f0d16))) (q (q (w 0x1ca423184650832 0x4e424c8a0d08ce 0x261a09bc7690fa2 0x28dc24083530216) (w 0x261409b868b0d2e 0x10643c387c7116a 0x1264506846308ca 0x1f0c3e881390fa6)) (q (w 0xd4e287850a826f 0x17724f3c143027d 0x1eea51bc559061a 0x11943358a25018e) (w 0xd4422c845f09aa 0x1e1c3de87c70832 0x3d2524c495092e 0x1f0a525c2bf006a)))) (q (q (q (w 0x22d434586791492 0x29263e587d10272 0x142c3e7850f1191 0x289400f83e907de) (w 0x2541c2866b130e 0x11fc22f846508c6 0x10641a88a0d0902 0x19e43c387bd0f8e)) (q (w 0x1ab445a86970d16 0x28363e881390de6 0x1f0a526c5ab13b5 0x4dc3e58a49141a) (w 0x14d61c18534826f 0x28363ca84190f85 0x276e185830d13b5 0x1f343e88a491419))) (q (q (w 0x279209bc139026e 0x28dc3a44139882a 0x28e24f2c4930936 0x1bde37b8a0d8832) (w 0x163251bc6d50de5 0x276c3a4458d84ae 0x276e249849b0bb6 0x122251cc0bd0269)) (q (w 0xd1a524c3c9077e 0xfbc2a34a4f8786 0x29462ae85d88a8f 0x1232529c38307c1) (w 0xe7c1f149f993f2 0x2e409889b494ab 0x1a2c34b845b0902 0x26b445a89b58286))))) (q (q (q (q (w 0x26da52bc7c30832 0x1ec41a349b7829a 0x4dc4dc4a5988de 0x295e2308a569373) (w 0x26dc394847114b1 0x4dc3e087c90f7e 0x1a7c26d83e912fe 0x1f4c52b87c51122)) (q (w 0x227a52bc4610fa2 0x26d44bf4a59887a 0x1f443e18419116a 0x26dc4bf49b588c2) (w 0x1e3446f8346936f 0x26da52dc47108de 0x1f1452d872908c2 0x1f043e487bf136a))) (q (q (w 0x7da4daca57026e 0x6cc44d49b78426 0x92c30c86349137 0x23c433883948497) (w 0x167414085a6872b 0x265c23f46358b2e 0x1124220889e94af 0x28065008346913f)) (q (w 0x280e3c68a03068d 0x224434f89d509bd 0x27e61cf89f894b7 0x1f0437888fb14ad) (w 0x16ea52bc419026e 0x9c0794a5d8b3e 0x1f0a52fc35f0056 0xfa452d4a5794ae)))) (q (q (q (w 0x22fc1af4a5794ae 0x54420283e70ed2 0x119c0a1872910f6 0x1a7c2bc84db09be) (w 0x1f0437a88910bea 0x1f3c1f487c3026e 0xe7c297853910f7 0x1f2427681370f82)) (q (w 0x29864f5848c94b7 0x1a9432e831f120e 0x16ec157816109be 0x15f43828347113e) (w 0x296c20384030aa2 0x14bc52a83e9078a 0x4dc3e087bf073e 0x295c3e287c909da))) (q (q (w 0x18d244fc7d1136a 0x141c19d84510db2 0x137c26e856d08c6 0x14f4501836113aa) (w 0x204429287d30a72 0x1f3c4dc83830732 0x1ef43e387c90f7e 0x13943e181370f82)) (q (w 0x1af437986d50d5a 0x1f2c448869f0de2 0x1662483c7d10f9a 0x19a40c185a304c6) (w 0xd3c21787d30a82 0x141c1a38a03033e 0x161428785190a12 0x149429585390406))))))) (q (q (q (q (q (q (w 0x241c1f183830732 0x1ef43e387c90f7e 0x1f0c09b87c10f0e 0x1bcc36a86ad09ca) (w 0x1f343e586f10d7a 0x56438249078fa2 0x1e3425984050e92 0x1b6c31a840f0912)) (q (w 0x14ec29e87d30cd2 0x1f1c3e487bf10f6 0x139409b87c10f7a 0x119426f86f30daa) (w 0x1a7c1f484db08c6 0x1f3c3e187cb1122 0x1c160b0870490f7 0x1f4c29c8a03080a))) (q (q (w 0xe0c1cc88110a4a 0x1f043e487bf10f6 0x1bc435e84e5026e 0x224434f83e909be) (w 0x1c123dfc7cd0f96 0xfa426f87bf080e 0x227c448869f120e 0x1f043dd8a570f8a)) (q (w 0x29623dfc7d1026e 0xe6c51447c9888a 0x21ee1cf848c9023 0x17ba44fc9970a49) (w 0x141a483c243048e 0x1b6c2d249b58692 0xef437049b98cd2 0x28a60a8876893ab)))) (q (q (q (w 0x171c14384391371 0xe6c44545c78b9a 0x29661df858494af 0x24fa52dc3bf07c5) (w 0x14643da493f87fe 0x29961a38a638806 0x15441bd8447068d 0x299e066888886f7)) (q (w 0xf923daca590f69 0x18e41384a59880e 0x29a612f859c8c73 0x21ea457c349115d) (w 0x4dc3e087bf0926 0x29ae213848a90f7 0x14942df89e30b2d 0x14aa536c3e30706))) (q (q (w 0x58c09e41dd83ba 0x1af43698a0694df 0xe7c3e684e50de2 0x12643e28493091a) (w 0x1f2c09b87c10f7e 0x7da3e9c7d30fa2 0x26ac29785310746 0x11624d5c55113ca)) (q (w 0x1a7c34584e1115e 0x4dc3e08891116a 0x1f143e887c30832 0x279452689da940f) (w 0x22fc057878893b7 0x17b40b1803f01e2 0x33405c80cf0ed2 0x14043dd845f018e))))) (q (q (q (q (w 0x1a2c36989cd0c6a 0x224445a86f10d9a 0x276c4d582bf0f9e 0x4dc3e087870a42) (w 0x106424d87490b7a 0x19a436d866b0fa6 0x125c24a87bd0f8e 0x18d201fc7cb0f7e)) (q (w 0x1f3427286f10da6 0x1b6c3e584bf007e 0x119423386690e52 0x1064503846109aa) (w 0x1f1424b84950f86 0x16f43df87bd0f8e 0x1f3201fc7d10fa6 0x21ec01f41379436))) (q (q (w 0x1f4c3df8493026e 0xfe3e887cb007e 0x116a09bc3c5068d 0x106422c47298832) (w 0x1d244d08a288f0f 0xfc382803f02b6 0x11fc47e845e807f 0x1d2646b82ce8e0b)) (q (w 0x176a3c4c0c10555 0x15f42eb47bd8b56 0x1f062fc82ce8f7f 0x1f161a383c90b09) (w 0x156c2c285b90bad 0x1f2e055842a8f8f 0x12023e6c3c100b9 0x18a40f147cf820e)))) (q (q (q (w 0xc243a547d38bd2 0x21ee24c849b0fda 0xb7a47ec1ef05b5 0xbcc2e649ab83e2) (w 0x276e0e78230939b 0x1d2a4f2c1f505bd 0x281e383849b02ca 0x1cac50dc4670fb9)) (q (w 0x1ec3ed4a2981ae 0x29c620383e2949b 0x29ce084810d0bd9 0xbdc18f82850b95) (w 0x8e411d85e894eb 0x29e603a85e094ef 0x29ee085810f0bd5 0xade17182b7063d))) (q (q (w 0x29f611c823b0305 0xb6c53fc28b05bd 0x224417389ca9503 0x4400686ee9397) (w 0x1772541c0070fc6 0x1ac3ed4a858612 0x2a262968230950f 0xb6a545c2550461)) (q (w 0x160c1194a8d83e2 0x2a4606b8140951f 0x2a4e0df81af0469 0x8d254ac0471331) (w 0xeac1f14a97805a 0x2a6e12a82329533 0x111454ec43d0915 0xf9c1dd83aa953f)))))) (q (q (q (q (q (w 0xefc1d34aa187ca 0x2a0a551c5370a62 0x26843b54a838fc6 0x2a960ad81510e96) (w 0x1772553c3090251 0x6ba554c215042e 0x8542c44aab8386 0x2abe34f84dc955b)) (q (w 0x49c094821900b9 0x2ace17083209563 0x9ea55ac78d0915 0x186c339428f851e) (w 0x23a647483228ce7 0x293a55bc0a702fd 0x293e248848d087e 0x28d255cc2011259))) (q (q (w 0x5ec11a4abb83de 0xad44744abd82fa 0x2afe0af873491d3 0x55e17381570641) (w 0x26de29b89b70a5d 0x293a560c3490a19 0x293e1f383e306de 0x2b0e0d2819d1259)) (q (w 0x17a2562c26b0b35 0x143c2844ac78c52 0x2b2e369859a9593 0xa9a566c6330455) (w 0x8fc4ec4acf84d6 0x18be317822a93b3 0x2b4619684f11259 0x1672569c26b0595)))) (q (q (q (w 0x12cc2464ad58da6 0x28be51782d895af 0x1244215843f0919 0x25961ad896495b3) (w 0xd0425589f71569 0x100c1af49f79242 0x98417682ca95b7 0x35c06c87a085db)) (q (w 0x764272852695bb 0x2b86272884895bf 0xd7a1b9c37306bd 0x13942cc4ae386e2) (w 0x2b9e28c858495cb 0x2ba629883bf0a6d 0x1c6a575c06b0f01 0x1bfa576c82d00da))) (q (q (w 0x1c32577c06d00f6 0x2bbe577877300d2 0x1d42578c0cd08b5 0x2bce3f8877301fa) (w 0x1ffc3c080fd0ebd 0x2bde2aa853095eb 0xba4327c64f0bbd 0x77c2f5862c95f3)) (q (w 0x3400386a295f7 0x5f41174afd90be 0x5ec0cb800d000e 0x1e420bdc00d000e) (w 0x8be3fc800d000e 0x8ba0bdc19702f5 0x440bd422f8022 0x1c006868e82f7))))) (q (q (q (q (w 0x2bfe3bd80110ef6 0x161c2c583c50acd 0x2c0e0e082329603 0xb6a582c24f0465) (w 0xa4416b46d18da2 0x2c2618382da960f 0x14c2214c43f0851 0x7a60f48b0b8ab2)) (q (w 0x2c1a586c1e50da1 0xfec4164b078512 0x126c3b14b0f87e2 0x126c3a64b118932) (w 0x2c562a885869627 0xea21edc38b07b5 0x1c1a1d4c49112f2 0x9ec16c4b1780da))) (q (q (w 0x2c6e55b81409633 0x2c443aa84a7109d 0x2c761a887da9623 0x104258fc4e50fc9) (w 0x15921c2c38d070a 0x6ac1194b218792 0x2a8a592caff1647 0x7c429b4aa383e2)) (q (w 0x2ca601488aa964f 0x176a595c53b0efd 0x5f2590c5d91642 0x1dc40f281ef164a) (w 0xa41194b258462 0x94c1278afe965b 0xf0c3c684b8965f 0x161a224c4491422)))) (q (q (q (w 0xd440db4b31838a 0x2cd61f784de9667 0x2cde12b825915fd 0xb6a59cc03701dd) (w 0x24fc5774b3b8612 0x154414c8952967b 0x176422485dc8533 0x16ac18185d88893)) (q (w 0x1bcc36a859c967f 0x243c14d841904be 0x162c2db87750f06 0x11d425c844b0efa) (w 0x1e345088777010a 0x1dec3b8858b0a32 0x163c1e483030b56 0x225a5a0cb3f0aa2))) (q (q (w 0x1dd4391815f08ce 0x220c2dd8085057a 0x1dec3b883e90afa 0x57c2338aae9687) (w 0x21415e87231122 0x197e042865e955f 0x11845a2ca430e46 0x1dc43ba8aaf0b76)) (q (w 0x2abe24985ab0ef6 0xf245a18b410afe 0x2d062d5858f167e 0x162c2e781c50b75) (w 0x2d125a1c51b0b0a 0x118444185850ab6 0x124c28d877b0ee2 0x16ec2d48b3c968b))))))))) (q (q (q (q (q (q (q (q (w 0x2cdc59781c50ed2 0x2cf628d877b0ee2 0xafc39184670cbd 0x2cf42c385cf0b76) (w 0x124c3ba8b451686 0x11342ed4b3d8a36 0xd415f80f7068e 0x1d0c391840b0612)) (q (w 0x5840ad815f0dfe 0x2d0e3bd87710286 0x18d45a2c451036d 0xcec33486d90d6e) (w 0x225c1d8843708ca 0x1a7c2928b4309be 0x224435786bf0da6 0x1de43b786f50de2))) (q (q (w 0x14e41f4856b0b7a 0x243c2c58587078a 0x146c58a877f0f06 0x1dbe3ba84c30efa) (w 0x1bd41c086af1581 0x1614487855b068e 0x2b063bd87711192 0x2dc1a889af0e45)) (q (w 0x24fc542877302d6 0x21456083e90b02 0x1da42dd81a30b52 0x2cdc59781c5038e) (w 0x146c3bd87710ede 0x1df43ba876b167a 0x56c15a87a88edf 0x290c3a18723010a)))) (q (q (q (w 0x176c2ad82e10612 0x1dac3b785b10bae 0x1dbe59e877b0ee2 0x26be4878a370b31) (w 0x1dbe5a0876f15fd 0x7da4d7c9af0f05 0x14bc58a8053165e 0x9ac4d785510a62)) (q (w 0x1dec276876b0efa 0x1e0c2cf851b031a 0x13b6042876f0eda 0x1c8c13580c1116d) (w 0xabc15f87750f06 0x1dac3b684ed0b76 0x13b6042876f0a36 0x176c4d7c55b155d))) (q (q (w 0x16ac2dd82910bb2 0x2a162a885d8946f 0xb342ce82e1121e 0x1a6434a85f90daa) (w 0x1d0c20c81070f9e 0x124c3c68a110eee 0x1a563c1877b0ee2 0x113c378840f15a9)) (q (w 0x243c14b855b068e 0x1a544a985db0bae 0x1e0c3bd87710986 0x1dac3ba878304d6) (w 0x16ac3be8a370a32 0x1dbc3b684ed15fe 0x16122dac5b509db 0x26bc2ec46958baa))))) (q (q (q (q (w 0x1dec44186950b56 0x2cf457f46958ee2 0x1a562da84ed0d2a 0x1da40b081a311d1) (w 0x2cdc59780c10dfe 0x1df42c5876b046e 0x156c52187750e46 0x16c43bd87710bae)) (q (w 0x58446884e08b63 0x1dc422482e1010a 0xddc1f484610ef6 0x8dc59b85810dfe) (w 0xad43b546998b62 0x1384352865d063e 0x16a42ed82e102be 0x290c1a38723010a))) (q (q (w 0x1dc434c85870ab6 0xddc1f484610ef6 0x1a542da84ed0b62 0x16d62d585d68b63) (w 0x30413582b5116d 0x1c8c042876b0f06 0x16d42ad8a430eea 0x1db427686950b62)) (q (w 0x13b63bd87710ede 0x22922d8c40b068d 0x12643bb45b58a76 0x57c15a89c08d2b) (w 0x139444e86f48d33 0x1c1620c87048ed3 0x20823b7c38b10e1 0x1cea44ec73108ce)))) (q (q (q (w 0x119c39f48a588ce 0x8b60e7822c935f 0x70e0e481c30465 0x22124e0c33f14c5) (w 0x2c0251bc33f0756 0x9243d64a638a36 0x5160a28a388f5b 0xb6416d81ef156d)) (q (w 0x5440b086fe9473 0x124c31e8578955f 0xfbc3ed463d8d9a 0x14402f4ac18fd2) (w 0x2cbe05880f695ab 0x234a543ca870e0d 0x1bba469c2e702b6 0x1f3259ec0d701b2))) (q (q (w 0xb40d747cd80a2 0x275619889d49683 0x2b9a4e4c4cd1391 0x13445784b438806) (w 0x1ca6264872895e3 0x1c0a5a3c0d91339 0x130c51047038996 0x28362658a0c8987)) (q (w 0x22d2268c4d113d9 0x5e456849ed898e 0x108e19584229443 0xe524dcc4f71371) (w 0x132c37b43958652 0x2b460ba8afa8def 0x298a1a2c34513ed 0x13d42a249f78316)))))) (q (q (q (q (q (w 0x298e0b98ac28a8b 0xe5a37cc4d30df1 0x1406f439789a6 0x14c1d340db81b6) (w 0x1e1a06fc52f0a62 0x131459a44d38992 0x1e1e0058aba898b 0x1c123cac4cb0f29)) (q (w 0x84c2b244c98992 0x179c2ff807e8e0b 0x8be3fc822e80ff 0x14222ffc4930915) (w 0xe7c5274abb89ca 0x2aae0168aaa9587 0x142a57dc1fb0461 0x6641194b3586a2))) (q (q (w 0xf8c56d83e69693 0x2d2e2878b0095b7 0x2d3627d84fd0b0d 0x2d3e418835110d5) (w 0x2d465508a3706bd 0x2325a9c0531261 0x14c0fb4b5580b2 0x14520fbc5310a5e)) (q (w 0xe0c1ef4515945a 0x2d661cf888496af 0x2d6e2988ae90ad1 0x2d7600680111579) (w 0xe8e00183a31261 0x23125afc38b0a55 0xdfc01e48c583ca 0x17e1e6805e807b)))) (q (q (q (w 0x165a1bfc55d0bb9 0x7c42984b618832 0x2d96100867496c7 0x19425b3c175009a) (w 0x25341f346518c3a 0x3ec07c85ec929b 0x2da6483866a81f7 0x14c25b5cb2d0d1d)) (q (w 0x12425b6cb5b042e 0x103c2ff4b6f8706 0x2dce02983e296e3 0xaa25bac3510ee5) (w 0xc0c16c4b7784d6 0x26264c485da96f3 0x4400680070d95 0x79416d4b7b90ae))) (q (q (w 0x44003817c96fb 0x34003879896ff 0x1f6a5c0c8270022 0x1e625c1c8290346) (w 0x3f43aa4b8580da 0x27f64fe8516970f 0x8ca5c3c111170d 0x1b44174b89835e)) (q (w 0x2f43994b8b8e3a 0x7643f34b8d819a 0x126c3d04b8f8faa 0x56400a4b918d6a) (w 0x3400880070d6a 0x5640aa86fa9727 0x2bee0018afa82b3 0x2e5608381110e85))))) (q (q (q (q (w 0x2e3439580bf0fb9 0x2e5e0068014971b 0x3400880070d39 0x4457e485390a6) (w 0x1c24034876c95fb 0x2b3656685de9733 0xaaa5cdc4070b15 0x11455c4b9d819a)) (q (w 0x3f40a24ab98456 0x2e7e0f881be828b 0xc82585c1ed1615 0x3640a04ba1847e) (w 0xad40a5831e9747 0x2e9e13482ac974b 0x2db41184ba9812a 0xb3402481e096db))) (q (q (w 0xf342b44bab8596 0x6d41428182879b 0x1064562456989ee 0x1d4c25985da958b) (w 0x9725d6c8411066 0x2ebe0468089038e 0x2ec615e82bf1701 0x2323a4c7490905)) (q (w 0x1dd25d9c21d042e 0x19a25dac70f00d2 0xbdc4c14bb7893e 0x2ee602281e29307) (w 0x142a5ddc1cf0a51 0x2ee41154bbd9176 0x128c24f866a9773 0x2ede2518bb6977f)))) (q (q (q (w 0x6a25e0c27705b1 0xee42a6401f803e 0x2f0e35f85268a9b 0x17825e2c3a107c5) (w 0x21457c4bc7821a 0x2f2e29683e29793 0x2f3629d8bc30de9 0x18523e0c7c10bbd)) (q (w 0x1ea25e7c253049e 0x1dd4263c4c702a2 0x143c48d47a985d2 0xe6e1cd85329237) (w 0x131a5e8c2370461 0x18ac5d54bd385d2 0x17e450481ff0c36 0x2142ef8af902a2))) (q (q (w 0xac4174879b106a 0x1dd411087a90566 0x186e3ee883f04d6 0x18742d086830841) (w 0x42408885990b3a 0x2be44d886d303aa 0xac404282e90de2 0x20e42728bd30566)) (q (w 0x9ac3ba879b106a 0xc7a210c7dd107e 0x26c445b86570262 0x6c15641319122) (w 0x1fcc210861a8f53 0x26c414f89a28843 0x223c08889b08c37 0x2dda447c7751066))))))) (q (q (q (q (q (q (w 0x23964728bd38c7e 0x195c5eac0851121 0xba45ecc31f17af 0x2f760168aa097b7) (w 0x2f7e11a8a930006 0x2f425f0c0851361 0x21457c8a09039e 0x1fcc41f826b0fe6)) (q (w 0x108621089270fba 0x2f462e685230905 0x18525f1c0c90bc1 0x15e25f2c30b061a) (w 0x2bc0704be787f6 0x2fae1f98b6897d3 0x23a5f6ca1d0f19 0x126c3e74bef806e))) (q (q (w 0x2fc604286ec8f9f 0x10d42d34bf3846e 0x189631285e897eb 0x30c06480450bc1) (w 0x2fde08888891366 0x20f438783fb0f59 0x85c30a825304a2 0x2eb42d585dd0a72)) (q (w 0xc8c15985e917ee 0x27b42ef85f70cba 0x1e6c41a8807010a 0x1f7441f826b1082) (w 0xb941708237023a 0x1eb65f9877505c6 0x17840d380c90559 0xb2c0ff85e91072)))) (q (q (q (w 0x190c1588109021a 0x1bb409889b111b2 0x20d440386f10bbe 0x6c441f826b0f36) (w 0x4c45f285da8263 0x1bc43698a3a8263 0x1f7441f826b111e 0x2143ba81310b3e)) (q (w 0x1fcc3ee84211082 0x4444ed89b28263 0x20cc5448488911f 0x103c2fd883b111e) (w 0x1bc436985990b36 0x9ac2ed859f0bba 0x210417087dd107e 0x1eb409887f30842))) (q (q (w 0x1dd421087f3010a 0x122604286f08263 0x9ac3ba80fd17c1 0x1d4c17387dd107e) (w 0x1fca098c7f30262 0x19823d6c7dd126a 0x11c447c431075e 0x137426f80c30192)) (q (w 0x1a8444489c90902 0xb3432685f70d2e 0x284441983610222 0x20d440380850966) (w 0x1dd4404879b106e 0x3f446349358926 0x32402085e0918f 0x81c2f489930186))))) (q (q (q (q (w 0x193430685f7023e 0xc7c15982b1059a 0x1e6c41a88070642 0x231c07e84930fba) (w 0x1dd43ee89350ea6 0x1144474041810a 0x137426f80c30192 0x4d416889c90902)) (q (w 0x183c44c86910d42 0x47e08886570cb6 0x11c16888d71391 0x30c06485e1008a) (w 0x11b2103c111026a 0x1a7c24084dd082a 0x81c308860f11f6 0x17a40c18667107e))) (q (q (w 0x1e6c41a88070566 0x4441b080e30fba 0x5a42058bee8c1b 0x914123870f107a) (w 0x20d440382070bd2 0xff2103c2370f36 0x19f40f082450716 0x187c3168183120e)) (q (w 0x10c41d786690cd6 0x120426e84df009a 0x23ec34f82d11392 0x81c308860f11b2) (w 0x44408f860d0646 0x12cc508883306c2 0xb9417382e30ea6 0x20dc41a88070082)))) (q (q (q (w 0x8843ee88090f36 0x10604284930eea 0x137417284311135 0xc8c1d78481054a) (w 0x17cc34f8ba5056e 0x183c08f864111f6 0x222437186110c26 0x284441983610222)) (q (w 0x20dc41a88070966 0xad424988090f36 0x3f43a38144809b 0x2e34026875305ce) (w 0x4c404280410e66 0x21043ee87f30f5a 0x1dd40a887750842 0x13604285de8083))) (q (q (w 0x1ccc08fc2b517b1 0x51653780408263 0x193a103c15f0e65 0xc8a152c231039e) (w 0x183611b842197ae 0x2b3a307c733056a 0x2142ef86431692 0x1ccc307883f056a)) (q (w 0x5163f987dd028a 0x1040a28a6f040d 0x18a42fd8baa828b 0xac420785e90b3a) (w 0x1b4c4b7831f0916 0x914120865d0bf2 0x1bb42ef86f11362 0x214387883f04d6)))))) (q (q (q (q (q (w 0x1f743cd883502ce 0x1d4c17380410442 0x1f7409887f3028a 0x1fcc0a2875305ce) (w 0x1d4c0ad8041027a 0x9ac4d84131828a 0x20fc13582a4840f 0x20fc0e78ad2854b)) (q (w 0x20841f28b41046a 0x954129870f07e2 0x21446983e90fba 0x195c44c81310926) (w 0x1d4c173815b0642 0x183e11b87f3028a 0x1ccc15a88e5107d 0xfec387813d02ce))) (q (q (w 0xc8432b860f107a 0x1f7404288d302b6 0xb9c09884930082 0x8dc3f981450ea6) (w 0xb9c15287dc8083 0x1d4c04280410fe6 0xbbc2f44041828a 0x51624d88948263)) (q (w 0x29dc084810d14f1 0x54426386ed0c36 0xa9415884c6854b 0xbbe03d8820854b) (w 0xa92307c23f1411 0x1e6c41a8807010a 0x210417487c30fba 0x184602087f30eea)))) (q (q (q (w 0x29dc300801901a5 0xa9c155826104d2 0x89457c40d38346 0x249c504883f04d6) (w 0x184e1a4835284c3 0x142428683670a2d 0x9a45d489b08c37 0x2102134c5df0c86)) (q (w 0x1f743f9808504c2 0x98630880410f86 0x162448983c9068d 0x190609982ac8c23) (w 0x2f1a326c06f0bc1 0x66c2f486678212 0xbb432082f10342 0x17e432189b30596))) (q (q (w 0x30c5f142f18bbe 0x193e0ec864e8dc7 0x34e18e8a1501a5 0x7440c180190bd5) (w 0x9ac16582ad03ae 0x34c15982b1107e 0x9a446c865d0c86 0x201c37882a50bbe)) (q (w 0x68c042879b106a 0x1043e187f30fba 0x9a6111831c81a7 0x1672152c5a9127d) (w 0x139c3a3c59917ea 0x17a42f786210dba 0x1eb615982b10c43 0x7443d68269054d))))) (q (q (q (q (w 0x1b4c32e86430596 0x193c37885df11b2 0x1e6c41a883f04d6 0x1043e187dd0fe6) (w 0x34c04282610b7a 0x10e421d88d481a7 0x166c2cf85a7175a 0xb1c00c85eb0132)) (q (w 0x17bc11586dd03ae 0xacc18b83150306 0x20fc1358acf055a 0x177c36986330c86) (w 0x20d440381a30de2 0xb8404285bd0f36 0x20e417382e305ca 0x1f0c3ee87f301a6))) (q (q (w 0x17aa020c2610082 0x8aa069c07500de 0x15442c4426183a2 0x177e5c6877484d3) (w 0x1c3a308c4450c21 0x146c30a47ad80da 0x187c346846c911f 0x83410b853288db)) (q (w 0x162c2af8a40842f 0x10242d845338b12 0xb2a299c5330abf 0x95c30a45b183b2) (w 0x1b4387868d84b2 0xa5414885d89137 0x231e272859c852b 0x153a469c03701e5)))) (q (q (q (w 0xecc2a748d59426 0x1bc435e852a91af 0x1ae430d48e589ca 0x34c53e49138bde) (w 0x25be4cb8528926b 0x48e07b81230111 0x249213ac63b04e9 0x83c189463b849a)) (q (w 0x46a189c2d905be 0x173208dc5e70c0e 0xac453e8669076e 0xc9c195845e932f) (w 0x89c119803e9427 0x9d251dc2370332 0xc8a13ac1770136 0xbfa520c2b3048a))) (q (q (w 0x12642e546518ca2 0x2a2617e875094f3 0x17a2569c3510c8d 0x1dc08d4af98562) (w 0xfb44c74ba580e2 0x1bf21a5c34b08ca 0xfbc38d4ba980d2 0x29ea5d6cb0f0e1a)) (q (w 0x1ec4174bc780ea 0x224432b891697af 0x1ba624c86e8922f 0x101c28d82590b15) (w 0x2f9602d834697c7 0x1c8a526ca4d0ed5 0x1bb25f7cb8d0182 0x345bf46ed847e)))))))) (q (q (q (q (q (q (q (w 0x1a438e4b7f832e 0x25de066897697eb 0x12021cdc5570735 0x22d44d1869708a6) (w 0x11e422d4bf792fe 0x22d44bf89a30d16 0x68c1a8876888f3 0x2bf642f8afc97f3)) (q (w 0xdfa5fdc3ef112d 0x1ec3c04bfd860e 0x14c2968a2697ff 0x26fe11f89be944f) (w 0x300638f84990e21 0x21d234ac6950f09 0x19aa601c75f05fa 0x2fda602c4a50942))) (q (q (w 0x1a43844bf78222 0xaee32282ba980f 0x1f021bfc30d06fd 0x4441748a09044a) (w 0x20cc06687de8c8b 0x2d5612b8b549813 0x290c200805b0111 0x23ec1d784828803)) (q (w 0x1bc624b86f1112a 0x300a605c1eb05b5 0x2efa601c31f1162 0x445cb4c0d9306) (w 0x26b43f64b97800e 0x304608887d4981f 0x35201dc03b01ed 0x2c407840d58c06)))) (q (q (q (w 0x304e1b589b88c07 0x45a60ac2850b91 0x1bf208bc5e70c0e 0x1202303c15b02c2) (w 0x2cd209cc4830272 0x10644c24b358346 0x30661a8850c982f 0x2bfa60dc0450bd5)) (q (w 0x20b260ec3050602 0x185260fc82b0a76 0xac42f74c218602 0xc34185822e9847) (w 0x11bc05980f0984b 0x272e0ad89ca984f 0x1a9a614c4b30bb9 0x30ae00680070022))) (q (q (w 0x1672616c15b0ea1 0x49a617c26b0832 0x17aa10cc3110432 0x123a188c113022a) (w 0x104c330448f8926 0x271e0ec89c69863 0x30ce08783910909 0x72461ac20d16fd)) (q (w 0x30e60d18aba986f 0x20b261dc07b0ef9 0x7644364bff97fe 0x1ac3c24c3d8ffe) (w 0x31060af873c987f 0x310e0a8815f0e45 0x2fe23380bf08f1 0x219a23cc85b1855))))) (q (q (q (q (w 0x1c545cb4c2b86a2 0x1c840ae86fc972f 0x129c3af415982b2 0x119c4204c4590ea) (w 0x119c39c4c478e82 0x307e60f88309893 0x55639e81550ebd 0x7da625c07b1051)) (q (w 0xd143e541f78aa2 0x1f2e259848b05b2 0x31364018111109d 0x1a438881110e11) (w 0xfc438e4c4f826a 0x11a43354c51905e 0x1fd2629c3f307ee 0xefc1ef4b139626))) (q (q (w 0x315e1cf89b698ab 0x1d5262cc3fb12c1 0x252a62dc9931112 0x3f43b0875d09ca) (w 0x14ec37549119222 0x1cf4233883c98bb 0xfa41f28bac98bf 0x2296452883a98c3)) (q (w 0x1fce39684670fe5 0x318e39084670ea5 0x158c2b083c51765 0xf60e5803c878b) (w 0xf3202fc21d00bd 0x5cc2b441cb843a 0xf361848c24843b 0x1f3a1edc4cb07b5)))) (q (q (q (w 0x133461945638982 0x15a605382d8899b 0x19d228ac4f30a29 0x5d45b2467582ea) (w 0x27fe27a89fe8f9f 0x23522a6c4f50a99 0x248453048d589ea 0x24ae0bb892a94c3)) (q (w 0x2fe2299c1930a65 0xc243e544cf899e 0x18465a686108f97 0x1ba2299c2570a65) (w 0x132c09c44c18982 0x10fc1a18a3c8273 0x1bf221fc3a90856 0x2dfa265c7110936))) (q (q (w 0x8340fc46e98426 0x28f6083875c8dfb 0x301a5b2cb750ef9 0xd444234b7581fa) (w 0x201a5d9c45d0e52 0x86c5ad4a139426 0x1d6c083884697f3 0x18e60008638980f)) (q (w 0x3002612c06b0e2d 0x3f41664c3387f6 0x66449e40fd85e6 0x2e545c3877698cb) (w 0x1df44c9875a972b 0x31a60a784bc98cf 0x8aa635c1e516fd 0x7c45b64c6d847e)))))) (q (q (q (q (q (w 0x31be0af872c96db 0xc82638c9691579 0x59c39e462f8c5e 0x31d60b4812498e7) (w 0x31de0ad81510e85 0x122a63cc1510ee5 0x5443be4c7b8966 0x31fe0a8868e98fb)) (q (w 0x27a2640c0970bc1 0x6460d4c8385c2 0x9fc5b44c1b8306 0x1bc44d883f70862) (w 0x5142b1831f12fe 0xb9c24d89cb020e 0x22d434b88910cae 0x224660a831e8ac7))) (q (q (w 0x4b24d8c8bb09a5 0x1672027c04f089a 0x14a2226c17702f2 0x10644634b698a72) (w 0x252410781f6918f 0x5fe0bf8a2e982b 0x2d345f6c5d517d9 0x321e1f2882e990b)) (q (w 0x131a644c93f07c9 0x57c37d4c8b855e 0x13945af415f82c2 0x22ee20388ba991b) (w 0x30c2647c1510ef5 0xdd44f84c31883a 0xdd620383e50112 0x31aa648c4071789)))) (q (q (q (w 0x31ae1198235038a 0xf72649c00b15b1 0x12321eec32f0662 0x2b8c1f24c95877e) (w 0x13ec27e8584992f 0x324e1d08c929933 0x251a2efcbef0bbd 0x2e1400a4bef85fa)) (q (w 0xf8c00183aa970b 0x24e649c83aa9937 0x299264ec0a70281 0x62c5a04c9f9932) (w 0x2102650c93d03f6 0x1d4c41d883d17de 0x328e2a880de97df 0x1ddc3b987950efd))) (q (q (w 0x2140888480994b 0x1a4e44486930903 0x1c42653c1610e19 0x58438c4ca982c2) (w 0x9ce04b82729957 0x1dfa656c1510eed 0x2145044caf82a2 0x1c860a587209413)) (q (w 0x162428d855515fd 0xf0c3d245558b16 0x1e0210bc3bd042e 0x21444a43c39656) (w 0x1c860a387208f4b 0x212a307c0850c1d 0x287244ac82307de 0xfbc3c04b2b8aa2))))) (q (q (q (q (w 0x8fc18e4cb18ee6 0x31061f78c40863b 0x1c8439181530e85 0x1c8e54488308e43) (w 0x2a2638b81a30e0d 0x32ce02b805903f1 0x2d72591c2531645 0x73c16e4b5d800e)) (q (w 0x32de35084c4996b 0x1fa265cc1ef02f9 0x1bca65dc8670346 0x73c5af46f3810a) (w 0x32fe5ea869e997b 0x16124c0c0851301 0x21409a4cc18a36 0x11660428458826b))) (q (q (w 0x1372270c08509c1 0x21424144dd810a 0x11fe042847e8907 0x136a26fc08509bd) (w 0x21422e44db810a 0x117e042845e88bb 0x121222dc08508b5 0x2144434485810a)) (q (w 0x25fe042897e910f 0x264a25ec0850979 0x21445b4993810a 0x22d604288b4916f) (w 0x289237ac0850de9 0x2144d94a25810a 0x268e04289a29367 0x2862511c0851445)))) (q (q (q (w 0x21401f4a19810a 0x225e0428896807f 0x1da22dac0850b69 0x2145234769810a) (w 0x1a660428698948f 0x1d22375c0850dd5 0x2145e64749810a 0x2f460428bd0979b)) (q (w 0x277a327c0850c9d 0x21417849df810a 0x516042814485e3 0x2b32472c08511c9) (w 0x2145fb4acd810a 0x28ee0428a3a97ef 0x1f02378c0850de1 0x2144e547c1810a))) (q (q (w 0x191604286449397 0x1bb205fc085017d 0x21410346ed810a 0x31760428c5c840f) (w 0x316a5d9c0851765 0x2146274c5b810a 0x26a604289a8989f 0x245a509c0851425)) (q (w 0x2145fd4917810a 0x185e042861697f7 0x158a634c08518d1 0x2146334563810a) (w 0x319e635803e810b 0x1172661c231007d 0x177c3b54cc58d16 0x1ed41f145df971a))))))) (q (q (q (q (q (q (w 0x3326119803e998f 0x1dc2665c35108bd 0x137a666c80500f6 0x11ac33548d191a2) (w 0xee42bc446988d2 0xfcc34f86cd09be 0xfac24b84de999f 0x334e052812c99a3)) (q (w 0x198205dc0bb0bd9 0x8aa330c433013a 0x260c4484cd5836a 0x2ab2448cbbf0bde) (w 0x59409d4aad8aba 0x14560de851499af 0x1e0c3b089a10e39 0x33660a8815b02c2))) (q (q (w 0x336e06c80d70d45 0x1b9a66ec8a90099 0x33862e68cdf97aa 0x16c09380eb0121) (w 0x338e0ec89b281d7 0x25ca672c1650ec1 0x17ba1bbc37706e2 0x6cc4c14973840a)) (q (w 0xea2673c323063e 0x2c340064ce98152 0x2602675c1ef037e 0x10245014ced8832) (w 0xfa443e4cef8816 0x33ce20c848499e3 0x33d6020858f0c29 0x2a621d3c3bd074d)))) (q (q (q (w 0xa545bf4a9996e6 0x24fc2d485bb038a 0xa5610685830b02 0x7ec5a9c00316a5) (w 0x2d4e5a981f899ef 0x33e615f82bd16fd 0x11224e8cb4313a1 0x162a2bec5bb0afa)) (q (w 0x27ca67dc51b038a 0x16242c5855b0a32 0x9ac3ff49f384d2 0x146c67d85ba99fb) (w 0x34062ef845e99ff 0x122a681c2bd0b75 0x8d401f4cd399a6 0x21242d88a3c9a0b))) (q (q (w 0xf9464d8ae2947b 0x4e603b813895c7 0x2b9a64dc8a1102d 0x4c00a4d078aba) (w 0x2c0c0bd4d09801e 0x2c0e28c858a82f7 0x3dc07a802917d1 0x96415f8035039a)) (q (w 0x1efc2dd42598a36 0x68c27287ea8f7f 0x1fd2685c50b0a0e 0xb3a686c8010992) (w 0x34345c38c5b11b6 0x50427685df0e42 0xd241b9802b14be 0x2dfc59f804107ca))))) (q (q (q (q (w 0xd1c4a4844b039e 0x28441708aad0756 0xe0c4f883bd0926 0x15fc1f185d70bb2) (w 0x146428d85af0b6e 0x112e4f984bf1932 0xdd4390c1430841 0xeac028823504b6)) (q (w 0x2d042ae83e3046e 0x2a6415783e5031a 0x27cc46485850ab6 0x96e2d5844b0b76) (w 0x313a1bac93907c5 0x2f8c16f803f19ba 0x2c0068a9304f6 0x24e61f183ab0006))) (q (q (w 0x24e24f8c41908bd 0xdd427685df1886 0x156c54c855d1932 0x96c22588c90b0a) (w 0x50c4bb893886eb 0x71c16f80f50082 0x38413d8be319f6 0xc005800d1526)) (q (w 0x326427683e30756 0x27cc2ad8a990aba 0x1fd44e58754801b 0x117c5f889050832) (w 0x50c0b186f30d12 0x50409e80410172 0xeac005827b05be 0x96c1ba800d07c6)))) (q (q (q (w 0x156c54c83e50692 0x8dc22588c90b0a 0x2b7c3c8400d93e6 0x96e351869d0d96) (w 0x4443185cf19fd 0x68c3b443759932 0x1a8c34e86cb0dde 0xd1c2d48cfe8897)) (q (w 0x1d5664c8965000e 0x1d5455e844b007d 0xf8c1a483a106ea 0x342a887b107ca) (w 0xd1c3c68a6a86eb 0xabc390813c8897 0x14642c585bb046e 0x1ec464c81890896))) (q (q (w 0xdd61ba85ab001a 0xdd41f2802b0281 0x280a1bac00d178a 0x297c68047219686) (w 0x1bcc34483e50692 0xa4414b844f081e 0x33d42ed8c99000e 0x27bc2ae85a919fe)) (q (w 0x1ec439083470f1a 0x322c2dd47559932 0x122a2e8c2e10ba2 0x24444d149398856) (w 0x177c5cc86d50d7a 0x5ac05b86f30912 0x2d4c01f8cd305b6 0x94c0e3805d155e)))))) (q (q (q (q (q (w 0x16cc49c801117c6 0x326431185d10bb6 0x157427685510f62 0xabc21041c78b16) (w 0x12cc2e78c770b76 0x71e2c58237038e 0x17461f184870159 0x17440c4842b12b5)) (q (w 0xa4415e85db01b6 0x16ac2dd82890526 0xd0428c8965038e 0x1c842ae83750eaa) (w 0xf7464c800d0f62 0x6261f487a4801b 0x71e0068407155e 0x100c49f8a11126d))) (q (q (w 0xa9627f82a48527 0xb842038aaf17b1 0xa942ed87bf055e 0x340e3849312d2) (w 0x58411b88d0838f 0x1c545a6849305c2 0x16ea1bac8eb11e6 0x1e921eec51b1662)) (q (w 0x17460cb8a111726 0x50c0ac88bf0075 0xa5c20184070312 0x100c2e882910616) (w 0xf741f4840706ea 0x1e9201dc5d50ba6 0x101c01d830d0c0e 0x26ec12d403b87d2)))) (q (q (q (w 0x39c49941598756 0x24c212dc141027a 0x96c1d58159000a 0x14e424486bd05b6) (w 0xa943c684490afa 0xffc201803f12d2 0x25241f4840706ea 0x11220acc03b097e)) (q (w 0x100c4b482310b02 0xfa4203837502b2 0x228422441598076 0x2d04550430b8aa2) (w 0x15f4119825b0382 0x25a4152878d052a 0x2d4a14ac4030616 0xa544b482a514a2))) (q (q (w 0x100c01d81590616 0xee1f4840706ea 0x176c0acc9690549 0x24c44d383e6852b) (w 0xabc1d58bd90286 0x540b081888afb 0x57c5ec45d1880e 0x174400385d3857e)) (q (w 0xdd41ff857d0896 0xa4415782e107d2 0x175c2ae82950f7e 0x101c2018969054a) (w 0xa943df825b0076 0x1efa201c03b12d2 0x96e00782a504b6 0x175c2ae858102f5))))) (q (q (q (q (w 0xa943df82910b66 0xa944a9417b92d2 0xec20185511142 0xabc17085d28077) (w 0x540b08916854b 0x15741528011000e 0x1efc2eb82af0522 0x96c0bd803f02b2)) (q (w 0xdd401d8493052a 0x340e3840707d2 0x14bc1dd80de800f 0x85c10785dc8077) (w 0x27a206fc55d1292 0x1d4461685bb05ce 0x122c3c684b30a32 0x103c41084191046))) (q (q (w 0x9ac2cc859d0b3e 0x1bcc36a8827100a 0x1c3ed8bd50cae 0xabc22988b682b3) (w 0x146461685bb12fe 0x1f2c24584930f1a 0x103c2c984191046 0x20bc3ed8827100a)) (q (w 0x5ee2cf80071042 0xabc1f488c10841 0x146461685bb0f4a 0x209c40284930f1a) (w 0x1f2c4a58217800e 0x122435e86f30daa 0x1c41781590fe2 0xc7c0a9873084b7)))) (q (q (q (w 0x146c2dd82af1762 0xc1c1848b810ea2 0x54e2ed858f05c2 0x175418383dd1701) (w 0x97c0a982d916f2 0x1b542cf817b0b3a 0x1fc45ea86570de6 0x54e003882f02b2)) (q (w 0x124c2e78a310f49 0x96c2d78c2d0916 0x103c20c88230f96 0x1fc44108153148e) (w 0x54e003882f02b2 0x12cc5738c2d0311 0x20bc272815282b3 0x85a0a9c0071052))) (q (q (w 0x14c4a983a70966 0x20ac4a485510a5e 0xd1a0bdc00702a6 0x124c1de83a702b2) (w 0x2fc20acc827100a 0x2c542af8237194e 0x83c5c0851b1982 0x16a40ac85dd05c2)) (q (w 0x14bc029817b0b56 0x154441388051292 0x12fc00381531056 0x2f40a588e882a7) (w 0x1bc371813482b3 0x2f54366417b828e 0xd3c28342178af6 0xa4651d850884b7)))))))))) (q (q (q (q (w 0x25ea14ac2490af1 0x1a2c22f42a58296 0xdd666f85c8869f 0x12221d3c23f0841) (w 0x5e429543dd9596 0xf6422f440382ea 0x101c2c4444b890a 0x16ce11e8bf08afb)) (q (w 0x233a2e7c031011d 0x26843ba45d19782 0x259c37a45d382a2 0x56c2e987528e2b) (w 0x53c49387748ba7 0x13720a7c5d30e1e 0xacc2f445d38932 0xc1461047218dc6))) (q (q (w 0x1d561c08be4860b 0x24602d84090121 0x2082204c0af024d 0x20dc404807b0802) (w 0x1f0c3ba803502d2 0xb8458c440184a2 0x2286020814f1742 0x13841f487550111)) (q (w 0xac450865b0d42 0x3d405980af01c2 0x7243e1840101ee 0x20dc4048251038a) (w 0xd40c68169029e 0x3dc05788a08803 0x1d560a788b1055e 0x6ac01780e50399)))) (q (q (q (w 0xd1c0c2837906de 0x3da0d5c0b3015e 0xfc0d588a1857e 0x63441b88090eaa) (w 0xfa444686a50cba 0x21c02b805b1486 0x20dc4048401011e 0x6ae3ba803502d2)) (q (w 0x100641b88091485 0x3dc0e0807b18cd 0x101c05988210802 0x1a34048808f0abe) (w 0x20dc40481ab107a 0x10401a818d02d2 0x5a445040918eea 0x6ae0488461006a))) (q (q (w 0x6141a3836f005d 0x704043805700b6 0xd40b480e5038a 0x25aa072c0af0166) (w 0x70604381cd00b6 0x9443e188a705dd 0x3d407080290382 0x5a441b880901ca)) (q (w 0x2442308775006a 0x3960d580af0166 0x6141a3802b0701 0x72402b805b01ea) (w 0x3940478089038a 0x11840d580b3015e 0x5a441b88090122 0x44ca6f006a))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,139104395919567),(6,1139543211373101263),(8,1026919682631073939),(10,657604719695413264),(15,10847144907794660253719),(29,8707921672962785812686),(30,128103306305670),(31,1425454),(32,1523798),(38,432),(39,74054823978158555353292939),(47,130302598029450),(63,193138595101796551330933850118),(66,86444025976190899132301334),(68,761194658957238358),(79,916177787583101432530488442964),(91,534854176828936409132123234440),(93,1012654900665982928595003195398),(95,409875396994261017),(105,14942159963120948469778),(106,118477903405421912725274630),(109,10604445847),(111,9335137998015013953709),(117,4462667441652123926060145388494993),(125,123615100178952994481725446),(126,11585118260681968443421),(139,1338782645162543749576811622776838),(141,1825580289944514897476308764278790),(143,32989040082969),(145,4482947375374922190413203466494088),(152,960671695881713977011655163933),(154,1288047087694594070),(155,8744783628215627874498),(156,57491443542417847953778846112267100186),(162,50033148035101),(167,704545),(169,139104395919438),(170,1080949682677350433),(171,1441184319573041169),(172,247724370334834713),(175,10201727009),(184,80273610948643),(189,7890565457472276409610088747343898),(190,873792345753075846),(191,626468389197028844302612119686),(192,124804368777350),(193,14905419600110310195234),(194,873791246241448070),(195,873793445264703622),(196,14026506272),(203,107214464712872),(212,10847144907794660253702),(214,11678318759),(215,11275657350),(219,891425031278863905493223014470),(223,11745444009),(225,15637799081),(227,1139543211373093022),(229,138554573168781),(238,13355924648406880313355),(239,10994520702001000833034),(240,10994736874783114616842),(241,10994736881380184383498),(244,1139539913509036205),(251,76473450479738993033724076),(252,1053937981860438154),(253,1053944578930204810),(259,517946946456313882),(267,62129386946608),(268,623988277693617491513454076052),(270,1819518574713471015),(278,96768768655403),(279,837768498281513018),(293,2271877479334687806636249575604240),(300,596752387165532642202975674513),(301,13208337187768711700553),(304,11142099159290017587238),(308,1139543212648169648),(312,11289668611578937106450),(313,282280554095039643588122443799),(314,282270278373146871828672757766),(316,12483723443),(317,12081062034),(327,16443138194),(328,1612345848116297777),(329,626470506071690864252883009693),(330,1657386792527724561),(332,1139543212648267957),(338,1288077324264357913),(347,1441184319908610073),(349,14462504088657352523800),(374,11585118260682304167978),(376,20771215838525594552040946039781605407),(386,851283145185796182),(389,76473450479740094089068732),(392,122407096840672632358789126),(393,1135009922515615900),(398,1441214007192518703),(413,14794739153262386675778),(418,139102919499964),(421,391856603189739542),(423,1932092074401251350),(425,1612416766616059942),(427,12027664488512367419398),(428,2068998919981883390543564107759622),(430,13826064583),(431,13423403142),(441,15637995654),(442,68727262249020),(443,1058466323519627465),(445,76473450479740094625972418),(447,1139543211641249949),(450,2028466291749516073564784185065478),(457,12175256455500821782538),(458,262473514573395310948597170186),(459,31243321878943707634555287773012210295862385197087),(461,1139539912234213546),(465,15772278923),(467,62126165450784),(468,1053962723422486666),(469,1053962173263995018),(481,8855491084563197567006),(482,9298240007368015610001),(486,1139514620849135674),(489,1247046469598402444111371639101618338767916586560023041253658323443784),(493,12322906976431257542726),(494,63779392602162),(496,114363102478407),(513,199018785882147),(516,8117288054694513631372),(520,2028466291749516060052333485178886),(528,3758489632),(529,282280555275775397087943393298),(530,12470512453668838203410),(532,121510666330258),(533,14228807826),(534,14631461010),(543,1053962723153559690),(547,139104060383445),(548,76473265980763713637466300),(549,856757873700759480692629520406),(550,203417369329699),(556,1540279456911474758),(557,1540279456911474710),(558,1540279456911376406),(559,1540278906820018198),(564,15052993573043099418649),(566,247614909629780805311978291224),(572,1080962878159519856),(575,1558296054712647754),(576,12765561280206010277919),(577,1558296054712582170),(578,1558295504352788506),(580,416),(583,120410617757789),(596,2515266406971510306941989988876316),(599,139103993290957),(605,138553297944732),(606,1585329197147226129),(607,227),(608,68727262109756),(609,1585335794150318160),(610,1585329197416046624),(611,4026990623),(612,34760011924705551143452694),(613,981870490338172944),(614,12765628834200420605963),(615,34760565381070958293868591),(616,12618090908207934595091),(617,12618090910408166268998),(621,193520221225040),(622,193520221224992),(623,193520221159456),(624,193519952724000),(627,194620672491619),(628,194621209362531),(629,194621209395299),(630,1139543208419901470),(650,31738066224965565326655522),(651,1621357445551554600),(655,131957033337000),(665,1085484071449370769),(666,1062978719843696715),(674,2535581007851665260734022372622370),(675,13577366650333239771215),(677,13429734148749316948012),(678,307042076882487431396084695084),(679,13429788193594314162220),(682,72846451538343741617324062),(687,8892357580805304238225),(688,1135039063399416012),(689,279804675381590999284989558813),(690,1080994218401956012),(691,1135037413930401964),(692,103366643605651),(702,1085497266461343889),(710,8892393620597372199057),(711,139102986395829),(722,1675403390463148084),(723,1675407238955171892),(728,11585037196439035723823),(729,32988503212049),(730,563012083009781840),(739,63140865383266934065693321275441217602),(743,7674638256168789745799),(744,6936818044360174125142),(745,1585335794418778144),(751,10604445719),(752,14351864145614343323654),(753,13355960682153647882282),(754,14499438098204019736582),(755,14647012050793696149510),(756,14315123789751604543522),(757,14942159955973048975366),(758,15089733908562725388294),(759,15089887040847405711394),(760,1414199006430904346),(761,3449143),(762,3481969),(763,3514655),(764,3547451),(765,7181459542),(767,14698561629),(768,3186967),(769,65288783476248604570755222),(770,3186971),(771,10470162465),(773,3318043),(774,11878727712),(775,563012079788089376),(776,8892326058356624605360),(777,1612416773058781222),(778,98967590600790),(779,409860003831472150),(780,14499591230488700059682),(781,108816532138533191453835302),(782,14794739135668052885538),(783,14499591248083033849922),(784,503638508409663170661393010583121042931746),(785,120960977592459),(786,10884029392041627942946),(788,3186987),(791,2213825487468602114080),(792,3481903),(793,3547439),(794,112443752373284640605765714),(795,3186995),(796,1338782651207984607975840436797446),(797,102816082665617),(798,124528694319546960622256176),(799,1302551),(800,11437229051169768464411),(801,3547447),(802,4612095878432226017311),(803,13208332681418425950255),(804,129207314800838),(806,117570471139428293165596678),(807,481918149437308975),(808,2515266397298923014271456770277404),(810,80273610948709),(814,3547457),(815,6174736409),(816,16617236416925606785221221818539524102),(817,14647165200672710262850),(818,3285353),(819,117570471193471488694116358),(820,14942313105852063088706),(821,15052993570294320398402),(824,3187019),(825,12212194965348715659298),(826,247605539200129040543652315146),(827,3481935),(828,3514703),(832,120960977551443),(834,3383639),(836,3449175),(837,3514711),(839,711649014735487006),(840,3383643),(841,27808651527885493341773846),(842,1135026963468754974),(843,3514715),(844,3691380761),(845,1085496717980950733),(846,80273610948710),(848,3514721),(849,80273610948722),(851,1080944184179867760),(854,3449191),(855,3481959),(858,702641815480746012),(861,873778601320824878),(862,3416427),(863,3481963),(869,1053922586415644778),(871,131955691233424),(872,102816082665642),(873,3416435),(874,3449203),(879,10551929453568162258970),(880,8412710712439907877058),(881,117570471175457090184601610),(882,396364600662482975),(884,1067478468093370536),(885,68727262249052),(886,62126433886240),(887,80273610948662),(888,50032946708506),(889,420),(890,424),(891,4243215057748501389391),(892,27506272499040244306853919),(894,1053939631262097546),(897,100949254004974105169363023),(898,1080994218401956011),(906,59380809154602),(912,16616688727487078548758182004917461002),(913,1135020366264647741),(915,684627416971264024),(916,12618090910408166268950),(931,112443752373284640605503538),(932,27808651491857247890653210),(947,1441184320109936669),(948,517972787932479526),(951,9298212923638247186507),(963,12550791307),(964,11437373169657520111641),(966,9335079443522806939842),(968,837749804301860922),(970,481935743771099215),(972,927821796849270862),(974,1630433364417462346),(976,981864992377716826),(978,6174670880),(980,1396146124410241031),(982,79170609209391),(984,120410483581133),(986,9298244509318241714379),(988,1135006073687965820),(990,139102986404021),(991,76473561187221736533926072),(992,32989308600346),(994,596757225045801650684908077250),(995,9335137989768072790221),(996,1058466323519676623),(997,139102919286941),(998,111611974123661),(999,247606446115881703097323814922),(1001,2150183023526277184971203076702218),(1017,102264782659642),(1032,1085496717980852429),(1065,98967590600806),(1073,120960977199251),(1084,13429788191944845393964),(1085,851283140152090678),(1086,1504246261309063238),(1087,12322934004626561294410),(1088,196819561537603),(1089,1026942225639678146),(1090,13893189833),(1091,68722698223645),(1092,10551947470165694996502),(1093,113813212446865),(1094,193519952723999),(1095,1085495615381930070),(1096,4237577169921855380117642524838976459125309472),(1097,562999986569347103),(1098,1080983771161509969),(1099,5906235424),(1100,3383611),(1101,8892141388773481635887),(1102,113259898937422),(1103,13356379571894910541922),(1105,113813212455110),(1106,128653061865561),(1107,8412670175645416308881),(1108,3547423),(1109,129205167055014),(1110,11142297321521979711530),(1111,13892198471),(1112,1441214006924009504),(1113,1080983767806247005),(1114,428),(1115,30790016974870),(1116,1080949679992578107),(1117,132505043869767),(1118,8670739917045080899614),(1119,87971601784967),(1121,1441220604195176496),(1122,132503701938349),(1123,111829881547431942942285874),(1124,1139543212648366288),(1125,1139543212648317130),(1126,139100771729565),(1127,80273610948694),(1129,65289410679054060817121425),(1130,307042983687456028022492430370),(1131,13429788193594314154028),(1132,3416379),(1133,2580767),(1134,1134987379708313724),(1135,120960977592525),(1136,139102919450829),(1137,14765744323),(1138,517972787932512298),(1139,2629943),(1140,2029358041783033077782),(1141,16980418780),(1142,2892119),(1143,3416445),(1144,14315123807345938333762),(1145,16980418748),(1146,87971601784979),(1147,503637179181652529255754080857739783372866),(1148,1585317652208418848),(1149,3416411),(1150,103366643802251),(1151,981847947531182163),(1152,138548934582331),(1153,102265051201597),(1154,102265051299901),(1155,15089945614031377539106),(1156,1135035759427665981),(1157,129207314825423),(1158,8633787858466026315806),(1159,1053929181136314398),(1161,59485224696296469153607600217912557602),(1162,1080983221473689744),(1163,30789479956497),(1164,11745411121),(1165,132502963200105),(1166,87421711753366),(1167,119852807610407),(1168,1794243),(1169,12550873269),(1170,102816149790893),(1171,1302561),(1172,1053945129088696458),(1173,2028404386284037923462673126735878),(1174,2028404384168011861222355525255174),(1175,2170465435547780508135207559380998),(1176,13893189766),(1177,10201784459),(1178,247607957051781782249547227154),(1181,114363102060679),(1182,1053944579131490442),(1183,8892357580805304344770),(1184,1135028616293875868),(1185,131953073455153),(1186,131951059410991),(1187,14020088508102268911676),(1188,1139543212648317098),(1190,932356185352691847),(1191,129205167063215),(1192,139102985822269),(1193,1139544862318485724),(1194,14161272979),(1195,11208482951),(1196,76472970792326687528386754),(1198,11585073225236054728730),(1199,13355929156954310008879),(1200,13577366650333239574576),(1201,16443400338),(1202,132505044328583),(1204,1695939),(1206,11807055747636974190624),(1207,13356379571894910541866),(1208,1103503417425625244),(1209,123616354679158742884614178),(1210,79168461463583),(1212,14698561741),(1214,9335151511563212128460),(1215,6174736416),(1216,50583642456090),(1217,15089999657227509891106),(1218,68725584314442),(1219,2028466290842674116885172300431366),(1220,139104597278893),(1221,1441220603993653277),(1222,13356005721448725102666),(1223,3247018814125625311254),(1224,134702725243050),(1225,10551803340134145040406),(1226,1558314196654440474),(1227,284361177655804617240852458975203653532041354454360098),(1228,262466865186225991416331452422),(1229,1139539913509298381),(1230,87421443293329),(1231,1657386792527913033),(1232,10671595665),(1233,17594266632214),(1234,1657386792527921231),(1236,68725382578205),(1237,129205167079599),(1238,68725584363552),(1239,83570534850647),(1240,103370832354893808502767703),(1241,32438948806682),(1242,1612398074985767010),(1243,8670987639222433071242),(1244,35365286459720864111280180),(1246,1950088878576943126),(1247,1657386792527716399),(1248,1135039612953682121),(1249,13892198475),(1250,129758143275051),(1251,94904624852840169098043423),(1252,12765561280205473407007),(1253,3959816221),(1254,14020088505352482938909),(1255,132506923425997),(1256,72846488553455469670817986),(1257,2150183021712667094620374800023562),(1258,1026942225639629000),(1259,11437373169657520209951),(1260,11806425144171730042905),(1261,11812593707),(1262,145657470096019569166547312004427082432546),(1263,563012083009585200),(1264,12175256455500821782571),(1265,14765744211),(1266,129205167079563),(1267,10671538209),(1269,8412710713539151020189),(1270,3506207),(1272,12618090910408099020822),(1274,114852565067372739238002739),(1275,1135039612953428137),(1276,9298240006267967594703),(1277,9298240006267967471818),(1278,277330306792417224490123542568),(1279,277331515939597768003812868140),(1280,626470204061682465020520759490),(1281,76473265980769211464089794),(1282,120960976576587),(1283,5940567715208625569808),(1284,68723436552224),(1285,1062978719844114637),(1286,103367400792108542938767439),(1287,1441220604195176480),(1288,9335079443521531822237),(1289,22951780374),(1290,175925887434777),(1291,14020088509751939129436),(1292,454634856505781752285016908601761049657410),(1293,5973131289),(1294,132506990485680),(1295,1441220604195110944),(1296,29922832695026112912244742),(1297,1504253408134668358),(1298,8296332496021207130562548075782162),(1299,130305953980587),(1300,716155363745538102),(1301,1630361895557636173),(1302,13318999609771288756258),(1303,9335106446426121814154),(1305,102816351076498),(1306,12550750354),(1307,1053962173465305226),(1308,7158183480145334165638),(1309,401447),(1310,52176945458194211648724393209652174875),(1311,8634067138824843673804),(1312,1441182120080048145),(1313,1026940025743884441),(1314,14765744203),(1315,63779392733266),(1316,130306826453197),(1317,7969754636150751019153),(1318,113260301303855),(1319,1026941125456904386),(1320,1139544862318100653),(1321,114363101438023),(1322,129207314809039),(1323,129206509478033),(1324,132505044304017),(1325,130306088231117),(1326,127557845844085),(1327,7969894269181756645524),(1328,1026941125121343645),(1329,2089335797133173826439968242941962),(1330,623994626214566603730171035842),(1331,86441553801713007995387935),(1332,1666430276136091730),(1334,503678055072470586781397941117711098331229),(1335,10671595673),(1336,132505044336785),(1337,123615100291544634567647238),(1338,14020966716625668972576),(1339,14315123789751940145186),(1340,1711436585662898236),(1341,122407096840658888262115334),(1342,14905419600110645796898),(1343,103916399665322),(1344,12550840490),(1345,98967590600758),(1346,1139544862318485692),(1347,113259361779743),(1348,79167991635984),(1349,132502896590993),(1350,129205234262191),(1351,1085495617328111782),(1352,10671562899),(1353,11745443974),(1354,32039412254177977467813894),(1355,109413152407687),(1357,132502896558225),(1358,120960977674453),(1359,14698619093),(1360,1053962173465280650),(1361,71032730812578761746538634),(1362,9731227681),(1363,9335043396030130528404),(1364,139102986313901),(1365,15637995687),(1366,1139543210836074669),(1367,10604380193),(1368,66498447071048940081250442),(1369,175934544412704),(1370,9335079442422691332290),(1371,873796744135131270),(1372,3367548648892260790728930442054176270729756678),(1373,13208386729564038815782),(1375,119856968712225),(1376,131955220422710),(1377,1058471271456170178),(1378,111829918476942290041921591),(1379,11031603344631304355874),(1380,1612416766616289318),(1382,26391433527334),(1383,11437499272096421175334),(1384,163425616307353245215308726278),(1385,108202661326189092844003375),(1386,918845935957803149),(1387,139102919409821),(1388,14698496146),(1389,132505044336774),(1390,8043496572600890507354),(1392,8634058074443668545626),(1393,8634058130525808877772),(1394,13651113095330943262770),(1395,132506990543049),(1396,129207784546474),(1397,1080950779504353297),(1398,1080977169931173935),(1399,113260302041135),(1400,12617969311018801094687),(1401,7600896314770914394139),(1402,8855274911783164182555),(1403,1085496717980573866),(1404,117269494108169190139822114),(1405,8633913992795529773191),(1406,98967590600818),(1407,810742502202261534),(1408,9298244509318241452204),(1409,132505111437488),(1410,132502896615590),(1411,102816753819818),(1412,139100771688618),(1413,1139539913509134509),(1414,12550791341),(1415,131955220422673),(1416,138553096110173),(1417,981886983817895994),(1418,1139543212648366256),(1419,79170139242543),(1421,873796744672002182),(1422,927798153926205494),(1423,63229100056630),(1424,9335151511563211866284),(1425,132502896582791),(1426,56523923687580201645129758),(1427,1058470170803527855),(1428,1058448728514551943),(1429,1139543212648112304),(1430,96768768532615),(1431,65288783476248604570755208),(1433,7302553856236453113800483941245000),(1434,108202698242195238399959087),(1435,8892141388778314014750),(1436,65289410570967669760229521),(1437,139100771664029),(1438,716156463526002742),(1439,139104060137653),(1441,132506990534857),(1442,59822521190289023908253565546727628872),(1443,87421443252359),(1444,11812593703),(1445,9298244509314483322985),(1446,16175112368),(1447,1135020364117237831),(1448,1053962173464789126),(1449,1053956123936522411),(1450,8892267487368991449233),(1451,114363102445643),(1452,129207314800841),(1453,9298240006267967209642),(1454,8412589094907057373352),(1455,13355924648408021327914),(1456,13651113095330339184727),(1457,1062978719843836079),(1458,927828390495969310),(1459,247610677466957843638193053736),(1460,1630433364417265706),(1461,53199193135121246081597470),(1462,9298240006267967332527),(1463,14698561611),(1464,14697603155),(1465,114363102224523),(1466,6862837339606898417691),(1467,11437499272096421175318),(1468,139100771754162),(1469,1053941280395296874),(1470,103366643802285),(1471,1026919682631098536),(1473,113254932537383),(1474,7600716163088030679087),(1476,96768768671878),(1477,113259362271279),(1478,10200801303),(1479,1053944571010342955),(1480,8043483057952845250653),(1482,981871590654828571),(1483,810742502202146832),(1485,1085495067438088337),(1486,11437373169657520111647),(1487,129205167055017),(1488,1441214007192444960),(1489,10671562887),(1490,1825612478804273427332050008104978),(1491,11437247068317056942099),(1492,702640709861367836),(1493,777516413555760094553181634604),(1494,131955220938833),(1495,72543223806133317556904076),(1497,103371200875429273300230166),(1498,86871082975279),(1499,14942425704639981224002),(1500,747805852612901954708832616486),(1501,1630397080600928330),(1502,13208805619304965660710),(1503,15053106169082238533698),(1505,1914089222441812010),(1507,122407096840666035289055259),(1508,68723436568618),(1509,1067482318263410859),(1510,563012083009732650),(1511,1085466478122491990),(1512,7708172341677700124820318760296474),(1513,11437697461266552389687),(1514,413),(1515,113257348456479),(1516,4026990624),(1517,68723436617760),(1518,8634058125025498710151),(1519,1053962173465092266),(1520,32989308665882),(1521,132505044066449),(1523,1657386792527462417),(1524,5829878276556489662598),(1525,2292159898610926742703633380810786),(1526,626470506071744914045481230512),(1527,114857251103395485110206550),(1528,4026925088),(1529,11878760480),(1530,79172487995423),(1531,3394610784961363705887),(1532,76171182140359338062487722),(1533,62128313196576),(1534,1139543211641364653),(1535,1080977170870698031),(1536,1135026962529230864),(1537,96723363809133159824875552),(1538,15052993575241854238749),(1539,981870487519322139),(1540,119852807479319),(1541,103366643785867),(1542,309515236398254127625273671714),(1543,1134957139782451232),(1544,837719562094108699),(1545,289712427452832603640900894772),(1546,76473450479738993235148974),(1547,563013181447528522),(1548,13208332681419566997542),(1549,2028404384168011874736454016098322),(1550,6973711525362110013470),(1551,9298240005716868702286),(1553,123616354661145993307029538),(1554,79171682951199),(1555,7859141725703172726934),(1556,1139540462795194525),(1557,1080925489059192903),(1559,111829881506892948957519927),(1560,19109680895795185690677187267669344262),(1561,9298140877040802046033),(1562,1026919682966642856),(1563,1049464069583937707),(1564,108203104088588605979025455),(1565,86868264345647),(1566,8855491099955487432747),(1567,1134993975838105617),(1568,1080947478889095201),(1569,10604445729),(1570,1135039057962598493),(1571,138548666663001),(1572,83569729544279),(1573,113256543150111),(1574,9298140900131283918875),(1576,113259362271313),(1577,123314603015261730619539481),(1578,1067467474789310662),(1579,71032730817082911062605962),(1580,13577366650333239312401),(1582,563013732679901276),(1583,131951596798041),(1584,131954684067921),(1585,85772108242972),(1586,1053944579131260967),(1588,1585329197147217937),(1589,8412557572458780418214),(1590,1360149213027319846),(1591,102264782405665),(1592,932341339932147846),(1593,8855162322341497536536),(1594,6936682920978861400204),(1595,10604478497),(1596,113260301500449),(1597,139102919475357),(1598,10604036129),(1599,711649014735487009),(1600,117570471157442691138142214),(1601,175934545535008),(1602,76473450416684750496833712),(1603,114362497777742),(1604,8892357580805170053314),(1606,109412029908202684592807978),(1607,15369224225),(1608,1085487920612253835),(1609,14698537099),(1610,130306893635789),(1611,119310971953286),(1613,15839289450),(1614,12013789331),(1615,623994626214494543937109852354),(1616,8633972545088243720330),(1617,76473450479738995181469900),(1618,70730204155700334916419614),(1620,119856431841313),(1621,128652524994593),(1622,119857371365409),(1623,128653464518689),(1624,1080977170870444062),(1625,8633859946850014077069),(1626,103366643826731),(1627,1932106368723574816),(1628,7158178969948368552070),(1629,131948911910951),(1630,13356212883732445225039),(1631,353),(1633,11812552750),(1634,1932092624492609558),(1635,9298244509318241714383),(1636,11812519982),(1637,12618036865013211848726),(1638,113262785183791),(1639,1855545174051389472),(1640,1585317101915709472),(1642,11142090152090762821673),(1643,87421711728785),(1644,933921),(1645,716156463526002802),(1646,287),(1648,68726725247036),(1649,481917599077490714),(1650,725166960912777244),(1651,1012731670813146644380528164896),(1652,8634062628074296598666),(1653,1026923531458699403),(1654,517964540790104090),(1655,626470506366924344423232323729),(1656,1504317179809054790),(1657,12765664862997775466522),(1658,1139531663547891798),(1659,1053956124741828779),(1660,1026922431410167961),(1662,8855274888140710928435),(1665,1099005866924220569),(1666,11409866798),(1667,1139543210836172973),(1668,107212048482320),(1669,13208350699117685030959)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577394,get4 s2577394 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577394 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x124c048c46112fd 0x53c4918129165e 0x9ec0588041060a 0x224182816905b2) (w 0x39601880050082 0x4940578c0b119d 0x104044830500b2 0x15c2e841ab82d2)) (q (w 0x5a430a80b1024a 0x6ac0208089060a 0x53c3d2408981ca 0x6ae044873281cb) (w 0xdd20e0c6bf0de9 0x8fc0ac41c58a76 0x1ccc31f88e882b3 0x4f20e6c23f029e))) (q (q (w 0x126c07242ef82ce 0x36464988ce81cb 0x208407288330282 0xbbc38783fb00da) (w 0x7345378a910ea6 0x3963e187dd0346 0x108417c82f50e41 0x73611f86ed1346)) (q (w 0x1ccc044875301fe 0x201c3cd883502b2 0x2ed43ee81a3029e 0x1f0c072877500de) (w 0x8fc0a78420860b 0x25642218a5e86df 0x19245218885114e 0x202452b839f14aa)))) (q (q (q (w 0x3e44974375906e 0xdd441d8acd039a 0x1e6c41a88871082 0x1ccc11f814f100e) (w 0xacc15881a302b2 0x1ccc044875306de 0x2ed43ee81a302b2 0x1ec410807500de)) (q (w 0x20cc3e180e50eea 0x314c26f40e5860a 0x73624c84c482b3 0x10843a982b50355) (w 0x6ae3ee814f110e 0x20e2182c0ab04f5 0x1a6439940e581ca 0x10061fd84de86eb))) (q (q (w 0x394157836f0f85 0xdbe24987a481cb 0x11842e8c3ef09c1 0x12fc5ad468d829e) (w 0x3942b581f10da2 0x17ec56446a58082 0x2eda368c5bb1072 0x15e42bb818306d6)) (q (w 0x31742e4831505f6 0x1bcc35686d10b3e 0x20d4352883b0a76 0xacc15788070f36) (w 0x1b9c36687dd0562 0x237a352c84117aa 0x174c26e88330926 0x1184521868d1042))))) (q (q (q (q (w 0x53c40488410d4a 0x1f7415a8733106e 0x23da346cbd50d3e 0x1bcc1b0859f0daa) (w 0x20ec500897d0bf6 0x20d446f848d073e 0x15ac41b88071012 0x1da441c46a59066)) (q (w 0x82448386c910f2 0xdb41b289a50af6 0x20841f784e108da 0x128424d84a50d4a) (w 0x201c3cd88350926 0x16f436682b1029e 0x20fc5ea869f0d1a 0x1da2352c7dd056a))) (q (q (w 0xf9441d88390692 0x17ec52346d194aa 0x6fc25c8cf48e43 0x1c8441d81f10736) (w 0x10e4218863b0da2 0xfcc387846d085e 0x137441083e907ee 0x1a9426284df0802)) (q (w 0x3940a78807106a 0x2f5434f87dd056a 0x1d4c020868d107e 0x19441058be68737) (w 0x22438782490642 0x1a342de839b023a 0x1ccc5ea86570d9a 0x20d415a82b30562)))) (q (q (q (w 0xb043ee814f0f36 0x126c241439b8082 0xa9c12f82d88973 0xc7c17086f30be6) (w 0x1f741cd814f0cae 0x2fba1cdcbd50082 0x18ee3a98841094e 0x20fc41c84e50e8d)) (q (w 0x1b74044863b0b7a 0x92448387330e1e 0xc8415a82b1053a 0x1e6c41a82e1063e) (w 0xe6c2b587dd029e 0x1b5437386570a42 0x167c572468d8de6 0x14840c58b211072))) (q (q (w 0x10842b884de8d4b 0x1a942ee829d0926 0x79429386150a72 0x1f740a782db039e) (w 0x1afc1cd80e50ad6 0x10437986d50dea 0x16ac59046a5907e 0x17ec35246d18322)) (q (w 0x17ee2b585210da2 0x13820acc1590cbd 0x17ea235c3f708d6 0x31622fdc68d0d3e) (w 0x11ac448465f8492 0x339c123824302b2 0x22439982b50d32 0x18ec29d865f0e1e)))))) (q (q (q (q (q (w 0x1e6c41a85fb1082 0x15ac3ee814f100e 0x1a7c32b85210736 0x5665ea86e70d9a) (w 0x6640ac88ab1075 0x39602080e50736 0x161a0acc1f11291 0x149c29c8b3f111e)) (q (w 0x16ea1cdc1cf03ca 0x17ee399846b9486 0x1afc020839b0461 0xe6e072883d0dea) (w 0xad42ad857f0bf5 0xc8c2d58b3f055e 0x195c1cd8237179e 0x10441c84e517aa))) (q (q (w 0x20dc3ee814f1012 0x564072883d1076 0x39441e8041107e 0x16ec521837482b3) (w 0x14c458389910afe 0x8dc41b880915d2 0xa7430d4375979e 0x260c2cc86b90737)) (q (w 0x2fc435786d50566 0x139437a86f30842 0x53c3cd88351076 0x7c41ba45fb9072) (w 0x18ee41e82370bf6 0xa42346c6791169 0x139437a850f0d5e 0x79441d8b010bf6)))) (q (q (q (w 0x1f7431d823103e2 0x39441e8041107e 0xa4641c81591082 0x14e42df81890b11) (w 0x139437a86bf0a4e 0x8c40e781f11076 0x39441e814f0082 0x149a2fdc8411072)) (q (w 0x1bd45f886bf0b82 0x73c0f8883b09ca 0x149a31dc839029e 0xacc2e0852516ce) (w 0x1bd42108bf10d7e 0x18ec1ba883b09ca 0xa442d185fb046e 0x20d40ac88411072))) (q (q (w 0x10416087dd029e 0x88441f80e5107a 0x16ac30a4159897e 0x39441e85510bb2) (w 0xa4602086150606 0x1021baca6f1769 0xfa444b45c185b6 0x11a44c18a148bf7)) (q (w 0x1d4c0448733056a 0x1e6c41a84a3094e 0x1efa31dc7dd100e 0x21042d485db1906) (w 0x53c11d863b0d4b 0x20dc404855f0f86 0x118424980e5107a 0x18ec0d586a48c77))))) (q (q (q (q (w 0x20242af8bd50cae 0x11843d28493106e 0x53c072883d112e 0x20843d6815907d2) (w 0xa4a31dc1590f86 0x126c42087530612 0xa4e41b88090932 0x1e07280071079)) (q (w 0x1a960a782e10b65 0x4b43e682110b81 0x110c25387530d4a 0x1234003848b1082) (w 0x124c23082931066 0x53c02087a5112e 0x24fc1f481590f86 0x101c3878809106e))) (q (q (w 0x1e072883d0c76 0x23240f681c90521 0x20f4020894904d2 0xba0e4c4bf01ca) (w 0xad405c87330062 0x9b446782a7055a 0x8e43878a210126 0x1cc03c806d0476)) (q (w 0x6b413e822b0a12 0x146430a81a306ba 0x1f74287851b1072 0x18cc41f80e5107a) (w 0x1bd4357804d0c86 0x6b60ac87c31042 0x8dc148c1ab0f59 0x7d40f681ad0b16)))) (q (q (q (w 0x39441e8041039e 0x5643e181c91082 0x1f0a149c0071042 0x113a1aec1590522) (w 0x290c05a85ad0976 0xf430a83470112 0x10b4045851b0a32 0xc00583a500a2)) (q (w 0x8f42c5870f035a 0x20dc404835d046e 0x5643e181c91082 0x20f457b80071042) (w 0xa4c574853701ca 0x894148403d897e 0xf442081590f86 0xf600388210392))) (q (q (w 0x2cfc1e4857f08d5 0x1ccc44d858f0b56 0x8dc21082af056a 0x20f441b814f1012) (w 0x143c61c883880a3 0x104028858b0113 0x20fc072883d0fba 0x1bd4357883b000e)) (q (w 0x5643e18821007a 0x20fc04487dc80a3 0x56437a86af0f86 0x162c11b835c8113) (w 0x20ec02888410112 0x39441e8821007a 0x1c1f1803d800e 0x1c072883d0f6a))))))) (q (q (q (q (q (q (w 0x290c39940518a42 0x156c21082b5001a 0x1f740a7880900a2 0x8dc2c2803d106e) (w 0x1c072883d0b16 0x1d4c1ba8732801b 0x10840d58887056a 0x8dc3e187dd029e)) (q (w 0x20f446488410b16 0x1c006883b01ca 0x1abc5de400d82b2 0x34287803d0dea) (w 0x1c41c87dd0346 0x1c52003c1590f86 0x12643d2400d8716 0x10641c58484807b))) (q (q (w 0x1463ef87db0fce 0x11400c81d51259 0x122446c89a3059e 0x118c232866a8113) (w 0x3963468702816b 0x22ac4d58029156d 0x1a8451484dc82b3 0xe0c29584930d82)) (q (w 0x2d4449884e50916 0x73c09e81430fca 0x1bbc05487eb05be 0x1e1c0ac87e7156e) (w 0x13820d5c7d90282 0x14ac36086a108ce 0x1c0a187eb09ca 0x1f9c3f283e90e56)))) (q (q (q (w 0xe0c0a087d902b2 0x1ca20d6c13d07ce 0x1fac23384e111da 0xfa439580070286) (w 0x6b449e86490fbe 0xac49d8235039e 0x4f44ab80b901b2 0x1e920d6c0030282)) (q (w 0x79c67b41c9894e 0x6b40d58a931942 0x24f40c581ae83cf 0x79c1f3805303f6) (w 0x6b454981ad0356 0x79e0d68a928317 0x28a4148c143112d 0x1bbc1f48141027a))) (q (q (w 0x6b40c581e703e6 0xd7608384b88527 0x1fa43f683731191 0x268438383fb0ba6) (w 0x23ec34f835d0e96 0x117414886870d0a 0x1f5405c8a29000e 0x50c3ef83490dde)) (q (w 0x7cc0d58141027a 0xe0c52a83e5035a 0x62c0f3829307c6 0x6ae0e78a928317) (w 0x2fc20d6c24917e1 0x331445a41e785ce 0x1bca149c3510523 0xfc4503435d8d12))))) (q (q (q (q (w 0x50c65f84e109ba 0x1c1c1f8814486eb 0x1cac0b181670e96 0x62c3ed83751436) (w 0x2cf40a043758286 0x2862227c72b0f0e 0x1ab433c81b709ca 0x55c37988b50492)) (q (w 0x187c359844f0faa 0x195c34f88f9094a 0x1d2c38383f117aa 0x1cac1a8816302ce) (w 0x286c23184650fca 0x62c3ed87d70fc2 0xea20abc3750286 0x18fc149437592aa))) (q (q (w 0x62c3ed81570fca 0x62e5fd87e882af 0x1fac3ee81570279 0x113e1748ce082af) (w 0x275225cc41108b1 0xdc61f183e506e2 0x1dda0e0c1c10a55 0x12ee269845d1812)) (q (w 0x6160c3818504b9 0x61e42581110ffd 0x7d64f281f51465 0x122212ec9bd0099) (w 0x17822bfc5990da6 0x9ac4d945c1808e 0x3f646d80fc8c2b 0x54a31dc2b50e0d)))) (q (q (q (w 0x239c507468786f6 0x154c4e846a596ee 0x172421d85a48d83 0x2f5437382e9089e) (w 0x21bc0ec8acc8e07 0xb8c2f4470f9002 0x1c5609986e3059a 0x268c45b866715f1)) (q (w 0x1342fc892b0e2a 0xacc03880770e2b 0x195c190832305ca 0x5a459c472197aa) (w 0x1d4e476845a8e67 0x10ac05480a501e5 0xcfc01c8a43057e 0x11842dd40a58682))) (q (q (w 0x1dd612988728eab 0x3b4078837d0dc1 0x16ac2ab846a86fb 0x1242235c2bd167e) (w 0x1842370c48d1282 0x1b542cc46119106 0x1eb61f789de8f37 0x20ac41488c71041)) (q (w 0x1bea3dfc823105e 0x2dc422d47c388ce 0x201e379868912fe 0x27c2419c23f12c1) (w 0xf0456a483786a2 0x22c10881f8911f 0x84657288488117 0x208a448cae50eb9)))))) (q (q (q (q (q (w 0x243c2bf489b9766 0x1a4a2bfc7830efa 0x15ea349c4190932 0xdac28a48a1847e) (w 0x119c060845c9157 0x70e0e1851e9183 0x264a451c8a307cd 0x164c53c40fd81fa)) (q (w 0x1c1458485648b27 0x234628d858a9193 0x1ba246dc5690281 0x7b457b46e989fa) (w 0xf261e48c9483db 0x1842473c00b19d1 0x23cc2244611969a 0x65e0cb8b5c8893))) (q (q (w 0x292474c17513a5 0x65423540a5831e 0x1586464856088d7 0x96205fc14d017d) (w 0xcac330425982d2 0x3ae0b480ea8cc3 0x7d2464c32b1861 0x56c2b141f58016)) (q (w 0x23b618a89968ac7 0x292479c00f1585 0x10c08d40a5867a 0x23de0668cca867b) (w 0xf8a47cc4f30a11 0x318a09bc885026e 0x243e44b8c470392 0x119c62384990e69)))) (q (q (q (w 0x1612488c4e109be 0x154c01d8589186e 0x864094403b95d2 0xd94278846c8433) (w 0x2206440850b0a12 0x213a495c6950f49 0x10c4211476f8ede 0x50c0958c76925b)) (q (w 0x24e601d8ca2926f 0x200a4a0c4991061 0x2406480874d05fa 0x11624a0c9411045) (w 0xae4191494b86a2 0x19a43358183120e 0xebc1ca495588da 0x14bc3748536872b))) (q (q (w 0x5760ae889692b7 0x1df24b3cc2b1059 0x34124b5c7e5019a 0x1f124bbc1990346) (w 0x136a222c4451106 0x1ce226dc4dd1882 0x252c22d87e50182 0x25ee1f787fe8f8b)) (q (w 0x2862468c25311a1 0x21f4194c3b10652 0x2bc458e896a9323 0x11645b2845b08b2) (w 0x265e4a18bf09327 0x173453a82090bd1 0x269e190831f0372 0xb2c02481ff11d1))))) (q (q (q (q (w 0x94457f48e9859a 0x220c047424d849a 0x2bc2b48aa701de 0x3be3b883090ef6) (w 0x23c04383c71485 0x1dec59280af01ee 0xafc63b80350ee2 0x310c0c6824d0286)) (q (w 0x88445e82da810f 0x135c4a3418d8582 0xaa418d831713be 0x23bc2f980ed0172) (w 0x1a3c24486f30062 0x97c13b82890ed6 0x1e0416c80b10286 0x23f40c6877f0f0a))) (q (q (w 0x310c63b8087183a 0x9dc5b5837c878f 0xb64491812900b6 0x2c41e38255024a) (w 0x310c3b8877b0286 0x21c63b8c1d11fa 0x87c46283c486fb 0x93457f81e500b2)) (q (w 0x30740c6814306fa 0x1b42126cc77010e 0x307412a818d183a 0xdf64a786d0831b) (w 0x1ccc2e780ef01c1 0x2844308855f006e 0x2c43b8877b096a 0x2c40c6837d154e)))) (q (q (q (w 0x2df457f40ef983a 0x31dc60e824d01de 0x21e0a18c43010e 0x1d42077caab07c9) (w 0x334543418d85ce 0x7643e0424d9346 0x25744a88ac486fb 0x1cd21e2c6d311b2)) (q (w 0x30443ef43c7856a 0x173e20c88f68abf 0x51e3c081470ebd 0x1bea347c23f0af1) (w 0x544322463b8c76 0x22342328c048e67 0xd94335488389be 0x29dc13085e8917b))) (q (q (w 0x2e9a130c2b10566 0xedc29248f7818e 0x6d428443af875e 0xd0c3604951837a) (w 0xd1c49f8b028d83 0xee34d803a9377 0x26f63fe84e50ff5 0x22b24e8cb1f0fcd)) (q (w 0xddc1a349d383b2 0x282c65143778f92 0xfc40ae47c98aa2 0x26d628789b482bb) (w 0x275620c81110909 0x1cfa4f2c4931489 0xa963c1883f054a 0x1d6a045c6fd0115)))))))) (q (q (q (q (q (q (q (w 0x20d24f4c86b05fa 0x13c4421885d16c2 0x231c3bf483589ee 0x10824f7c77d0eee) (w 0x5443c049f19286 0x1df4322884693e7 0x1bec17485b28c8b 0x1043f98467188e)) (q (w 0xd6c01983808df7 0x1e942b8844e8067 0xa0c4b943819412 0x14c23f9c5c90af2) (w 0x1f5c044497397f2 0x5d404b829f0fc2 0x2f844d1824504fe 0xba45048bd90f82))) (q (q (w 0x33ac0f78a7e853f 0x92438c41ef9472 0x5e45af87aa940f 0x1b743814a0b82ea) (w 0x149c5e489070b22 0x1bd435f853b05da 0xba40e2804d0bf2 0x164460985768e07)) (q (w 0xbb42938bc90e06 0x17e437a86bf0bea 0xba40e2843b009a 0xbb629d844f076a) (w 0xed4176836b13b9 0x230c4ef85770566 0x13432e86f50bea 0x113c17481c50876)))) (q (q (q (w 0x276c01f41c58a76 0x16464d7883e85db 0x22bc148470392fe 0x23ce4798c56915f) (w 0x25be37a86bf12dd 0x21a415a81a30f11 0x134321883f0fd6 0x19aa3c4c73f0fa2)) (q (w 0x25fc44b849507da 0x22d43508cd108d2 0x8ec15c842093b7 0x4ac65982da8573) (w 0x1184091412b82d2 0x27ac4bf88a7006e 0x2b0c0958493095a 0x3e42f0412382d2))) (q (q (w 0x3e615985e902f6 0x1faa095c345114d 0x48c3b082f901f2 0x17dc3c4881d10be) (w 0xa0c17082af116a 0x1d403783a70dda 0x336440d807b105e 0x5ee3e8885d0f66)) (q (w 0xb8440e885f0255 0x4ae3e88cd90dda 0x199c4d18c8119c5 0x21bc38781b50bd2) (w 0xba443b812b14aa 0xa0c0bd880105ca 0x1d403783a70dda 0x8fc40d807b105e))))) (q (q (q (q (w 0x1f4442e87b319b2 0x6d415082728257 0x2174437870f138e 0x336440086170fa2) (w 0x21e41fb868e82f7 0x34c2f086c711e2 0x272424284950132 0x5ec29083e30706)) (q (w 0x200417286170222 0x1bd42fa88b50d2e 0x2f54667848911b2 0x1bc1d386ed0506) (w 0x206c03d882f00ea 0x21743d98cd9047e 0x6d45dc417b8fa2 0x1212139c62d0306))) (q (q (w 0x17ac242c9a30132 0xf8c1c1827314f6 0x18c445a86970a42 0x3143ee42738dea) (w 0x336408589a30186 0x148c241470f909a 0x126c07f822b0aee 0x60c17f81b5037a)) (q (w 0x22d434b827310de 0xa0c37a86310bea 0x1d403783a70dda 0x8fc40d807b105e) (w 0x1f4442e87b319b2 0x5ee0bd82c10ca6 0x23c01980af0309 0x25fc01b846101ee)))) (q (q (q (w 0x15c2178495068e 0x143c5d7866b00b6 0x1a3c2bb816907ee 0x7f417c820b0ec2) (w 0x207442f885d1036 0x17d4376856b0f12 0x8fc5ea8ccf0dea 0x33643e883a7055e)) (q (w 0x255421c8a168457 0x224c5dc8369016a 0x6d42e987330932 0x1a84115818302f6) (w 0x23bc37a8631116a 0x2f5466786570912 0x21341d386ed0506 0x18b403a806f0bda))) (q (q (w 0x20bc095870f01a6 0x336411f881b00f6 0x5ee3d987d110ba 0x225c217836d11e1) (w 0x5ec1f488a7042e 0x20bc095870f0bc2 0x333c03d806f00ea 0x206c3d9823f17aa)) (q (w 0x1f4440e885f10ba 0x42c242412b99b2 0x24120bdc8b50d2e 0xd1c52f80b305b6) (w 0x1a8c01889650116 0x21346488a550732 0x207442f809302f6 0x101c1f1838307ca)))))) (q (q (q (q (q (w 0xabc3c4812b10e6 0x33645f882e10842 0x257c43740b388c2 0x21340918a551002) (w 0x301424b83b90ec2 0x217c42e881b11e2 0x1afc3c487d1103a 0xb8421082af0dea)) (q (w 0x2202091ccd917e2 0x21dc43482fb14c6 0xcdc1b68465038e 0x2cc2f085ed0246) (w 0x137c44b8461086e 0x22d4350812f01c6 0xf8c1c186f30d5a 0x1e240958873080e))) (q (q (w 0x1bc2108bf10506 0x1ecc66c881b00ea 0x21da091c7d110ba 0xedc2d281c70dd6) (w 0xda426a83fd0672 0x8ae1e8887308c2 0x8ac41f86e50fd5 0x34c2f086db0cf6)) (q (w 0xf941a48081025e 0xa0c0958873080e 0x1d4037842117e2 0x1f443d98cd91036) (w 0x31422e40818246 0x1a2c04080b3107e 0x101c1f28349116a 0x2040c12b10e6)))) (q (q (q (w 0x1ecc212868300de 0x21ba059c7d11036 0x9a42c4822516d2 0x10cc059849910ee) (w 0x117422c80c50196 0x1bd435f868b0fa2 0xf941a483e30706 0x22d435084dd046e)) (q (w 0x15c1d540b399b2 0x16240b4855b011a 0x126c43b876104d2 0x101c1f184750932) (w 0x2cc41f41238f12 0x2040958873080e 0x21a42878d0a8167 0x295443781c70f6a))) (q (q (w 0xf941a483e30fa2 0xb72115c461080e 0xc0413b85890a5a 0x15c3518afd0756) (w 0x234018803500b6 0x1d840b48b55011e 0x2724241880101fe 0x2cc115884d0246)) (q (w 0xf8c1c18081046e 0x22d434b812f0f12 0x21cc20386f30d5a 0xd63e88bd70256) (w 0x2fd202bc3831329 0x1d8201ac7d1006a 0x33643d2849b14de 0xfa401a87830f12))))) (q (q (q (q (w 0x1e0c17787888103 0x1f445c5808d806a 0x48e66d81408167 0x33643d284930c46) (w 0x1e0c040884d07d2 0x2060598789006a 0x1f4404685b30e39 0xdb44fe408d99b2)) (q (w 0x2dcc091412b837a 0xd43c1878905b6 0x20604682e10102 0x1e240408a6f1209) (w 0x2cc04680350f06 0x1e945ea863c806b 0xb84040c24907f6 0x24140b2871d19b2))) (q (q (w 0xd4546813d10e6 0x2b5c426408d85c2 0x336441f8a670167 0x24143f5804d1152) (w 0x1e0c01a8b271002 0x1772091c4bf011a 0xe7c4bb822b944e 0xb1442682ad0966)) (q (w 0x2a34400890514ce 0x20fc3f580cd0dbe 0x13445486430246 0x1e0c1708cd9006a) (w 0x26aa046c869011a 0x2ca401a881d156e 0x2a6c38e4123806a 0x20bc5fd815d10e6)))) (q (q (q (w 0x17ec49d4273806a 0xa441f89af04e6 0x9ce66d873f19b2 0x225a16eca9b02dd) (w 0x26bc05c8cd9115e 0x4f217fccdb107e 0x213438e849b19ca 0x20bc473897f02ba)) (q (w 0x1a8c41f89af05fe 0x336c091873f04e6 0xc0f7412399b2 0x57601a885f103a) (w 0x2acc16a41238246 0x8d411b8029156e 0x20745ea86570462 0x19438e41ef806a))) (q (q (w 0x49c4d7841102d2 0xef41e084310846 0xe0c1d58541130a 0x21743d983e312de) (w 0xda41f4804310de 0x3fc3b089ad1126 0x49e66c89a3109a 0x33443ca84111259)) (q (w 0xda4093882f00ee 0x213444989ad0932 0x1a7c437885d0f66 0x33644d1804317aa) (w 0x19f403283fc824f 0x10e4335861f0bda 0x172c4a383690a82 0xb844bf87a50a52))))))) (q (q (q (q (q (q (w 0x293c51c84930706 0x49c473848b07a2 0x217c42e881b0f66 0x73c4378035103a) (w 0x284054809303de 0x2f54373815d0d46 0x268c02186f50d7e 0x336409187830172)) (q (w 0x1e942b8852880cb 0x2fb4249838310e6 0x3fc426848b0922 0xc245f88761046e) (w 0x19443b8a3905c2 0x2a437a89a30d7e 0xd440e885f0d46 0x7bc0e7886f0172))) (q (q (w 0x3364091878302ba 0x131412a887280cb 0xfa449d882f18a2 0x1a7c66c80350f4a) (w 0x14e44b640a197aa 0x124c24683830a52 0x1bd432b86bf0142 0x7bc0e7886f17aa)) (q (w 0x2cb411b8cd902ba 0xf6a093c03500ca 0x23c427483ed069a 0x20bc2f086a90382) (w 0x125c53d849508f6 0x1ecc4268aa10216 0x19e4437885d1036 0x17145f84273916a)))) (q (q (q (w 0x21dc1c1852905ab 0x124c1398127091a 0x268c05086bf0086 0xac59682370dea) (w 0x2e401a8065002e 0x5740f781cf10de 0x56466c81230f06 0x19601a881d02ba)) (q (w 0x1f02050c2bd0535 0x2cac185412385d2 0x16ac05880a0824f 0x10843f582b50e7e) (w 0x93c1298afd120a 0xb8401a82c1046e 0x11242c440a184be 0x57640e8159943a))) (q (q (w 0x12d40fd804f0bb5 0x207442f81370462 0x13e2ae8551006a 0x13c417800d0165) (w 0xe0c2a8886f0a72 0x14e42a8886f0a52 0x284160890502ba 0x21dc4d987c105c2)) (q (w 0x13e37a86bf0246 0x12f438e89a10549 0x22d42fb8bd50d3e 0x38c43989050b22) (w 0x1fac36f883e8143 0x28439f8a6f0f06 0x1f0445a89050bee 0x112a027c04f0582))))) (q (q (q (q (w 0xd2050c41b018a 0x56c0a240b38462 0x4de006882e8247 0x1c403b817b0bd9) (w 0x19dc1ed88bd0716 0x14c55041458dea 0x14c51b415d87ce 0xb40f7c35f1262)) (q (w 0x20bc23a823302ba 0x26843c1886f028a 0x10dc24b849b0ec2 0x217466c88970f4a) (w 0x8c401a87b31036 0x2343e0402d806a 0x73c0f888010222 0x1e0c0168231006a))) (q (q (w 0x21dc2b580351342 0x1e9424d87610932 0x73c027402d99b2 0x13e66c80b30222) (w 0x13c40083090101 0x126c3b0849910ee 0xb438e8cd90f4a 0x1e0c5378590805b)) (q (w 0x1e9424d8761005a 0x11a2016ccd9112e 0x1c14118404f8176 0x2bf4052848a8103) (w 0x2042ee80b3041e 0x237c4be8a010b56 0x207442f883f135e 0x1e942498897006a)))) (q (q (q (w 0xb4426856b19b2 0x20bc522887e8103 0x19dc4348081107e 0x33643d284930dea) (w 0x1fca040c02d109a 0x28ec15582af14ba 0x1fac5378783019a 0x21743d9883f135e)) (q (w 0x1b9c36686f30be6 0x1d8444b846117aa 0x14ec059ccd90392 0x225c1b68bbf0a1e) (w 0x16d40dd881b0f4a 0x21dc5ea86cd12c2 0x217466c886f0102 0x336416a85788103))) (q (q (w 0x2ee43b8bd50d9a 0x2ec0dd856f0165 0x1e9440d8bbf0a1e 0x2ce43b885d19b2) (w 0x9fc5d5894f1001 0x236466c822117b2 0x2ee01a85210912 0x17bc0d9850910d1)) (q (w 0x15ec2e282090176 0x18b427580b30aea 0x1ecc5db8bbf0d52 0x1bcc356885d1036) (w 0x33643d28bd50d9a 0x2ce43b80810a42 0x2cc05dc465107d 0x2952059ccd9112e)))))) (q (q (q (q (q (w 0x21fc2d4882f114e 0x2d428783b10b76 0x153438e85ef0aea 0x91c12482af0562) (w 0x1ecc5f88bd90486 0x207442f885d1036 0x1bd433b8bd50d9a 0x21a42de852108c2)) (q (w 0x10dc05d883f0fd6 0x23466c88970f4a 0xb442680810166 0x16bc4a9402d8ad6) (w 0x19244174081962a 0x21a40db834906a2 0x213435486b709d6 0x20443b8499176e))) (q (q (w 0x1ab442e881b08ca 0x1e9424988970de6 0x1484016887319b2 0x291443e4081907e) (w 0x21a40728351109a 0x1bd433b8153107e 0x1e94249889708c2 0x21bc016887319b2)) (q (w 0x199c13a40b38102 0x2e74156801704fe 0x10c1198199035e 0x23c43c180cd0dbe) (w 0x26bc23287eb14de 0x217440d87b3107e 0x2044fb8cd9006a 0x10dc25181c90ec2)))) (q (q (q (w 0x17cc45a85f7112e 0x21dc01688730de6 0xb666c87a50166 0x16ac2bc877515f9) (w 0x177455485db0a72 0x1fac1598c0d10ee 0x206c3d9883f08ca 0x8dc249803510ba)) (q (w 0x8dc5f8842105c2 0x336444b87a5005a 0x21ba016cbd50d9a 0x333c2e3853b151a) (w 0xd442e881b10e6 0x20045f882e10dce 0x2f5432b8877143e 0xb426a836919b2))) (q (q (w 0x5a41fa871c8103 0x2c44c180f1016a 0x23143f58afd0566 0x2044688703107e) (w 0xd442e881b0f66 0x1d8421082af07d2 0x20040328bf105fa 0x2f5432b8877143e)) (q (w 0xb426a846119b2 0xb6c5dd886e80cb 0x17142468383151a 0x26b44bf884d0926) (w 0x21dc50f880100ca 0x1afc5ea8657006a 0x33645f882e10dea 0x20615987ea80cb))))) (q (q (q (q (w 0xefc417888b0e39 0x2342b283ef07f6 0x177457e88d110e6 0xb841f480350b1e) (w 0x20432881fd011b 0xb442e87b3023a 0x33642108bf10506 0x20603282c10b7a)) (q (w 0x2342ee821305b5 0x124c0328bf105c2 0x2360168cd912fe 0xf941a486e5107d) (w 0x29bc3c18721105e 0x1ecc3f586990e7e 0xb41f4885d1036 0x2fc404689051002))) (q (q (w 0x2d441f408d99b2 0x54c4398ccf0167 0x17bc53787830e42 0x1fac34c82b30e7e) (w 0x1ecc400890505ca 0xa0c5ea885d1036 0x19466c842117e2 0x4da05dc08d08c2)) (q (w 0x2134546886f146e 0x12cc50882010416 0x47404088fd0ca2 0x207442f885d0f66) (w 0x2fc414182e1006a 0x19405d82c10b7a 0x1fac66c84210566 0xfcc0a988728103)))) (q (q (q (w 0xbe42f780b307d6 0x1fac15980810ec2 0xb442e881b0f66 0x33642108bf10506) (w 0x196032808d08c2 0x2061f483ef190d 0x21a2046ca3b0a15 0xd2411981990a16)) (q (w 0x2d2401a40818102 0x1ab45de8065046e 0x162c28788690de6 0x19411b802d07d2) (w 0x2cc1eb882e8167 0x21a4287808d005a 0xfa437986ad0b16 0x2360328237005a))) (q (q (w 0x23443985730101 0x1ab401a8065046e 0x8ca016c02d0de6 0x9a201ac58b01de) (w 0xb1445b4065824e 0x2212040c9a317b2 0x105c2ce408d8706 0x1b142f0866304ce)) (q (w 0x15bc2a788d50d86 0x11c00e82090376 0x1abc55d8acd06ce 0xecc24486d30dea) (w 0x4d2059c4e50382 0x1a341ed40bb867a 0x49e36d863481df 0x119426c838510f9))))))))) (q (q (q (q (q (q (q (q (w 0x19e41a8829308be 0x23c209bc8b50d16 0x310a0a2c495092e 0xb2a0fdc143027a) (w 0x8c61358acf0446 0x2c9a133c1d905e1 0x2c6a139c3350662 0x3043f442758016)) (q (w 0xfc44c7429b8e7a 0x132c26e42a586a2 0x2dd44d142d5897a 0x18fc15642f19752) (w 0xbfe22b800685fb 0x26da19bc5950059 0x124c1e243398442 0xd36321804c867b))) (q (q (w 0x1ffc45c814717e1 0x260437389f4870b 0x17c21d9cbd517c2 0x42c05043b98222) (w 0x9ac15888e88143 0x1b45c143bd8372 0x33400343c59512 0x105e45c87fe87b7)) (q (w 0xb3a20dc47111a5 0x41c24e82f317a2 0xc0f98a92859f 0xbce1f484de83e7) (w 0x22da1a6c34d0555 0x13945e1442384d6 0x20a441584258dea 0x1ff43b487fa885f)))) (q (q (q (w 0x16c414383dc8867 0x10de02685f904ca 0x112e2bc88ab0aed 0x1ff43fd8c390fa9) (w 0x12161fb8bea88b3 0x1d1a24bcb1312fd 0x2fec3f8449d8db2 0x2fec3ed44b58ffe)) (q (w 0x132e1358ce2897b 0x702274c15b1351 0x27443ce44eb839e 0x12341a3838315ce) (w 0x1f9c46f87d90fc6 0xe0c4e885248a47 0x10f422389590a72 0x1bd435f85230682))) (q (q (w 0x1f8c46f83770fce 0x274459944478fb2 0x1f8437986ad0fca 0xdea291c7db000e) (w 0x1adc291454d8f8e 0x111c3ed83ed0cd2 0x128425287d70fc2 0x13841f487e90a9a)) (q (w 0x1d2c24d87df08c2 0x111e3f187d90926 0x1774252c2e117e1 0xe0c29285390ae2) (w 0x1afc3f3848d13a2 0x1f6c46f83770dea 0x1f8c27084470ba2 0x1f7c24984610fb2))))) (q (q (q (q (w 0x111e65f874b0936 0x50c0a4813d0ed5 0x25fa0a4c74b088e 0x1d2c230814902b6) (w 0x1d2c23084e88293 0x23220a4c1490fda 0xd74394444780e2 0x1c5c6880686bb)) (q (w 0x536230872b029a 0x298421583c10811 0x11c423789790962 0x1f643f1814d1486) (w 0x155c3f3414d8292 0x21ec2f085dd099a 0xd8c3f68493028a 0x54444689ad12fe))) (q (q (w 0x1f5c3c587e11486 0x1a7c23087d90fc6 0x12ec45a869717aa 0x22d406580c50d16) (w 0x1184003841906ba 0x1a1e0c7df0ed6 0x5343ef872b017e 0x2fe3b5814d0782)) (q (w 0x53655281610e0d 0x1fb2204ca4d0f75 0x11be3ea814d17b6 0x12c63dd81570ed5) (w 0x159a274c5bf0f49 0x2e6c2be8aab18aa 0x1bd2291c233080e 0x64c5f6454d8d5e)))) (q (q (q (w 0x153e4908a51042a 0x1a0c3598b45013d 0xebc218833b0c3e 0x1ab436a86bf148e) (w 0x1bd4272897f06d2 0x20540ad87a50de6 0xc944078c9b0e9e 0xfa4573409f8ad6)) (q (w 0x1b401f43258f4a 0xc943c6424f849e 0x12cc2a7859f013e 0x15740c984750926) (w 0x102c2c64325805a 0x10c430383248863 0x167c04f878d0a32 0x64c23a84930a9e))) (q (q (w 0x27e01684b30aba 0x2aec5ec829d0b31 0x1ab43fd87fd137a 0x166a192c6f30daa) (w 0xc922a7c26b0d02 0x14cc1dd854f0c0e 0x1b542cf837f155a 0x1464501850f0de6)) (q (w 0x83c25f894911c6 0x2ff42ae85dd05c2 0x26240c985a9005a 0x177410a8587013e) (w 0x1d3204fc55d013e 0x193c51e421582b6 0x12fc1358207182a 0x1342fc8215005a)))))) (q (q (q (q (q (w 0x27c3038a8b007e 0xc1c107830d05c2 0xeee4938c76864b 0x1644028cbd043d) (w 0x342435f82570afa 0x20540b084e50dea 0xb4004880b1936 0x146421840598aba)) (q (w 0x87c508837e843f 0x2aba10fc55d0326 0x87c218c143027a 0x27c1dd832500b2) (w 0x1bcc135879a80b3 0x326c40a87ef09ca 0x32d40e0421f8aba 0x87c13d838b09ca))) (q (q (w 0x4c4058c9b102a 0x17642cf8d071422 0x157401681930322 0x54c1bf809f061a) (w 0x87c1f4836e843f 0x124c048837f00b2 0x1942048c05906fe 0x2b3c3b6421f8562)) (q (w 0xb9c103430d973a 0x1ae41cd8746864b 0xacc30e85ef0db2 0xb840ac436f8562) (w 0x1e3c1b7860d17b2 0x16f42b587ef0fee 0x1ab402c855d03fa 0x244a1bfc6f30daa)))) (q (q (q (w 0x23e40d1839b8476 0x1834492803f0346 0x1ab40fe856b0842 0xa7447c43bb8de6) (w 0x5dc13183bb06de 0xc1c2ec859f0b32 0x7f42de856b06fe 0x1b5435680590aba)) (q (w 0xf44343437f8de6 0x148406f8ca31936 0x111206fc55d0326 0x20ac1ddc5b91686) (w 0x205c2ae819302a6 0x14cc1278718888b 0x111440b855d02b2 0xc1c2ee85d90b52))) (q (q (w 0x15741bf84e5137a 0x56604f84bf01be 0x211c3ca88ff1071 0x54c1dd8828849f) (w 0x17742ec8493049e 0x1fec4328815060e 0x15740c980df02b2 0x1d6a0acc4bf013e)) (q (w 0xdba127cc07064a 0x73c421894915c2 0x2574165810702ea 0x16f42b582e70ece) (w 0x9ac25f805903fa 0x1ab402685f90cba 0x56412786f30daa 0x1d72083c09f0122))))) (q (q (q (q (w 0x37c448430789ca 0x37e2ae85d90b3e 0x2f644a4830706dd 0x1d5c06f82e1041e) (w 0x1b5412781070e8a 0x56413586f30d5a 0x7f42de856b097e 0xb404f809100b2)) (q (w 0xaa400f82a680b3 0x240078c7e803f 0x27e1ff87b08123 0x124c36a86bd14d9) (w 0x27444bf86f30912 0xddc3f38461029a 0x17ec3f187d9013e 0x37e230814d0fd2))) (q (q (w 0x41e230814d0bf5 0x1f643f18a9d068d 0x534230897f0926 0x10944f0852482b3) (w 0x14ec3f387e513a2 0x327c47887e90ce2 0x1f5c3f0834106c2 0x1f9c3ed85bd0fb2)) (q (w 0x41c3ed837702b2 0x122435e8897076a 0x25fc24f87d90fc6 0x53423089ad0fbe) (w 0x5644f187c482b3 0x25fc24989ad0fbe 0x1bcc3448461029a 0x1f643f18a43000e)))) (q (q (q (w 0x283420984a882b3 0x1f5c3f087e50f8a 0x52408e846107da 0x1f640038a43076a) (w 0x26c43ef41fd8fc6 0x1f8c003810706ee 0x5640fe87db0fb2 0x25fc44b86f30d12)) (q (w 0x2b8a107c14d08c2 0x10ec523424f88ea 0x106409342a98826 0x274415484a90cd2) (w 0x1f5c3f083f7041e 0x25fc1da8149023a 0x1b54230814d112e 0x49e0ac80070de6))) (q (q (w 0xaa4254836b04b5 0x1fa41bd824f13a2 0x7f43ed87e5024e 0x1f8400381590fda) (w 0x4743f187d90fae 0x25fc1da81070292 0x1a24230814d112e 0xf02083c6f30d5a)) (q (w 0xc242ee83c914de 0xcfc2398149096e 0x169a093c1070686 0x44c2cd8be1050e) (w 0x1934068415984de 0x23c436d860102b2 0x125401083630cd2 0x25fc1ae841909a6))))))) (q (q (q (q (q (q (w 0x1bcc36a8689112e 0xe0c47287e481a3 0x12bc24687e7171e 0x49c3ea80d10fbe) (w 0x1184003847301c6 0x5343eb878b0fc2 0x1eec1d68343067e 0x41c0a487ed096e)) (q (w 0x41c3d884bc81a3 0xfa406889ad0fbe 0x38e230814d112e 0x41c271869b13a1) (w 0x118406889ad0fbe 0x49e07187e9029a 0x1ab43f383d30fc9 0x122435e86f30daa))) (q (q (w 0x1a0c5db86b7024e 0x37c3ed83ed0676 0x225c4d687df01c6 0x11844bf849f0fc2) (w 0x41c1d680d1029a 0x154c1e741278fae 0x1c1c02d8127073a 0x1fa406f87db07e2)) (q (w 0x1f7c24983e901c6 0x11844d6897f112e 0x3440838149029a 0xd0c19f847281a3) (w 0x1ec41e040df820e 0x53444b83e9020e 0x225c1f887db08c2 0x5a4383814d08c2)))) (q (q (q (w 0x2fe05f814901be 0x1fa4383825501d5 0x25fc2498bfb07e2 0x11840a6889707d2) (w 0x37c3d887da81bf 0xcfc23980d10292 0x225c1f481070686 0x33ca06fc461029a)) (q (w 0x8406288f10b82 0xd7424a811106c6 0x23ec06f87df0976 0x1bcc24488970d12) (w 0x1f84230800712fe 0xeb40a687d70f16 0x2fc3ea876b020e 0x2fe06881570043))) (q (q (w 0x9e2068c1150c29 0x62c3ed40df8516 0x11944c340e3829a 0xc601880f481d7) (w 0x22d2083c3d7112d 0x170c1ee4127869e 0x9ac20c820719da 0x56609e877a8293)) (q (w 0x73c3a4818b8222 0x6544ad85310706 0x1764170818f09f2 0x23ac24984fd09fe) (w 0x1fa0fec8450ff2 0x6404c83910106 0x1e9444484811392 0x4f46478aff17e2))))) (q (q (q (q (w 0xb8440687a307a2 0x23ec02688a9031e 0x21140fe88570912 0x12cc24987f90242) (w 0x17640c98195061e 0x88447584fd09fe 0xe2c4e481588107 0x122447d8083104e)) (q (w 0x48442281fd10ae 0xc3c25984930ff2 0x13fc2ec8193032a 0xdf2041c8eb09fa) (w 0x215c041803f0316 0x484259884503fa 0x64c0ca87f9061e 0x13f427f85d905c2))) (q (q (w 0xabc3aa408391d6 0x13ec5ec897f0243 0x56c475849305c2 0x13fc2ec83090eb2) (w 0x1212041c08309fa 0x216c26e8897093e 0x8dc2dd8b4d08c2 0x2fc434f82af0562)) (q (w 0x13bc27f8bd517b2 0x1ee440687a309f6 0x64c0c781950106 0x48421041598fc6) (w 0x2d341f48237112e 0x13f427d84ff0b0a 0x62e29d84248243 0x2d8c01f823f1159)))) (q (q (q (w 0x48442d818b10ae 0xba43fc82db039e 0x1340ac863305c2 0xb43dc84fd09f2) (w 0x63c0c988530106 0x2e5a041c7e3032a 0x56c0b087591342 0x64c0c78195191e)) (q (w 0x80c0f140838106 0x5661fd82948243 0xc820c7c3a70ffd 0x30e438c41939286) (w 0x1df20cac7070e2e 0x1a43b5877f1872 0x245c37f4195832a 0x9ec558831305e2))) (q (q (w 0x16ec68182af01ce 0x36c05c81950a1e 0x1bcc35680e10006 0x340c635893c832b) (w 0x2a3c0fec0830b76 0x36c5578195007e 0x54c07080290006 0x290c1f3848707a2)) (q (w 0x19244b1833301b6 0x10ac1a0840d0886 0x38401588a31276 0x7f20cac0830152) (w 0x9ea0e1c0030386 0x28d449481f90322 0x86463b8c0283fb 0x16ec68182af01ce)))))) (q (q (q (q (q (w 0x21b465d8aba81cf 0x50c0b488a1010a 0x147c22c82bf01ee 0xfc0fe80e70a1e) (w 0x197436686ad0386 0x1345ea86f30bee 0x6542038a01116a 0x10ac4b183410886)) (q (w 0x8c01480030172 0x121c49d83e90c92 0xccc06d8a4307ce 0x2a4070802b1146) (w 0x137a042c02d0106 0x21421640db9802 0x24fc49d40858152 0x26843e640e18106))) (q (q (w 0x1d4c27040e7911e 0xfa4203815f0f86 0x2e4093415f881e 0x54c4be4195881e) (w 0x2384243839f087a 0x70e1e8842d0856 0xf44070843d02a5 0x121c214420f8666)) (q (w 0x70e4b181c28433 0x39c16e83010259 0x2c1409e8b2316fe 0x245c01f893d046a) (w 0x38449d844302be 0x37449982190052 0x2a419980b9000e 0x201a073c083010a)))) (q (q (q (w 0x8cc0fe803f0df6 0x101c1d585bb0b06 0x83c451843d0882 0xa401580e11276) (w 0x2e400380dd1266 0x39c15780a90666 0x39e054842c81c3 0x243a070c0e1073e)) (q (w 0x10ac0e186cf1342 0xac04283e507d2 0x38607080a901ba 0x59c00a823d03cd) (w 0x5f416f813d0f22 0xccc55b8c71007e 0x2a406c80e70742 0x1ad200ac08501c2))) (q (q (w 0x39c1d0801514de 0x21405480e101b2 0x1c1a48194802b 0x214493801507ce) (w 0x2044041803a802b 0x2161e28acc8077 0x1e32070c083068d 0x20c00840e78106)) (q (w 0x4b60418a648023 0x28020afc0831405 0x20c4f541958106 0x7f60418a428387) (w 0x2ad2107c083149d 0x20c49f42198106 0x8d60418b7e8467 0x33ba127c08314c1))))) (q (q (q (q (w 0x20c67c425b8106 0x65e0418196850f 0xdc2145c0830615 0x20c61a42958106) (w 0xafe04188a68553 0x26ea16ec0830d0d 0x20c36042f18106 0xc2e0418ac2860f)) (q (w 0x3222187c0831271 0x20c47943138106 0x1960418064864b 0x193c2f082eb0261) (w 0x132c13581050202 0x2aba041c19b0342 0xa842104105810e 0x4a60e181288263))) (q (q (w 0xba450783bd143d 0xcee10087d285d7 0x14342ce82a31425 0x1bcc34486ad0daa) (w 0xb4195832d064e 0x12ac0ca43279026 0xc9e19387d68657 0x65a196cc3b1705)) (q (w 0x7c45cf8b0d1502 0xd1e330845a867f 0x21d21a7c1610e15 0x13844d6897f1866) (w 0x1f0a1b0cbd50d3e 0xd844888c5f07f6 0x17821b0cbd50d3e 0xdae193807900e6)))) (q (q (q (w 0xc9c4ed82b90bdd 0xc9c5e381348573 0xdde1f48b5686e3 0x10c085801d06b1) (w 0xd744d1812708ca 0xa621acc3270832 0x30643d342998f92 0x20e21bdc17302f2)) (q (w 0xd94077437d9892 0xdfe19384d5028a 0x13aa14cc299061d 0xc3e01682db09ca) (w 0x2f621cecaed007d 0x6e460d43a1882e 0xe841c2826503fe 0x1ebc4d18be10f82))) (q (q (w 0x105c3ff878110b2 0x21d21c2c327028e 0x16c63a43a198f6 0x41e083829080b7) (w 0x1c6c416814115d5 0x5a407e875e8777 0x51c07e43c18286 0x3b401b81290ebe)) (q (w 0x2adc051825f0782 0x1e04002800b0026 0x21d420d821881db 0x26743c080cd01da) (w 0x4c55b80a30776 0x1ffc05580050016 0x9e414480df0fd2 0x317c26d40a3907a)))))))) (q (q (q (q (q (w 0x122c076c49301bf 0x20b40558bd50d3e 0x6ac01f40a38146 0x219c4728c3d01fb) (w 0x242c43684910706 0x8740d385ea8253 0xc9c06689d7055a 0xb40028128828f)) (q (w 0x219a051c0a30156 0x6fc23c4129861e 0x9e4169812884f3 0x21b413b84910706) (w 0x2c3405580a31216 0x24d45f841298146 0x21643d7809305c2 0x2f5432b86e714ea))) (q (q (w 0x2fc213bc3270926 0x14a415880f90416 0x1bc11482270176 0x3344eb82ad00ea) (w 0x1bcc2f986f50d7e 0x5043c040f9864e 0x11d442c87af01f2 0x3e645a85f70582)) (q (w 0x9e60a1813b13e5 0xfc13c80f91079 0x24c485886d0252 0x2c0098ab704be) (w 0x12441c187e9000a 0x2ffa07cc0ab0146 0x4ea094c03f193a 0x2f643c082b518e6)))) (q (q (q (w 0xb6c17082770326 0x2f5432b803f0fd2 0x21d41d4848b067e 0x2ac05180f904f2) (w 0x4c002800b156e 0x4ec0b380de8327 0x22d4350839d17fe 0x2adc0c981f1007e)) (q (w 0x122c24980050026 0x2c07c83a9105a 0x14c20c9c0a30156 0x2a340f885d5097e) (w 0xea424581930252 0x28c055800b01f2 0x2a44076886281f3 0x1a7c185882d17fe))) (q (q (w 0x4c4d5803f17aa 0xa8c22f40ed81f2 0x83c4b341298ed2 0x20f4207859d0252) (w 0x1a2c36983830922 0x139445a84890382 0x3b443687e910ce 0xb7c0e7802d0026)) (q (w 0xe0c10740ed81f2 0x64e243820e81f3 0x219a13bcaf50709 0x1224369859d09ca) (w 0x4c185886d081e 0x23944334279805a 0x9ac3ff82df039e 0x2ac1c182790fd2))))) (q (q (q (w 0xb4009830b10da 0x64e0098193091a 0x1e0457a82670741 0xc9c3ff88590f5e) (w 0x31ec5e4887484cf 0x20c17e42798326 0x132c13382790ebe 0x1bcc2f987e904d6)) (q (w 0x21643d7803f187a 0x64c485886d005a 0x972041c3270ffe 0x2e412ec93d0332) (w 0x64c485800b0282 0xb43ff826b0106 0x17cc63282ac84cf 0x64c485800b0c96))) (q (q (w 0xb43ff826b0106 0x17cc3d442798172 0xac42f486670de6 0x1e0442c87af0566) (w 0x9ac21183270ffe 0x1ffc485886d03aa 0x2e413c82cd0596 0xba4133802d04d6)) (q (w 0x1ffc0c98c7b10ea 0x2f40a586a484f3 0x2b4057873d056a 0x1e043ff802d04f2) (w 0x31ec43a80a304ce 0xa38326 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(3,86),(6,486447589735653418),(8,98967590600851),(10,14161666199),(15,767611684168065468537604784168),(16,119307615756342),(22,114),(24,65288783381669163635449991),(25,70125667467950870095929479),(26,1085481873298555055),(29,1085496717980836020),(30,68725584298016),(31,1425454),(32,1523798),(38,432),(39,16617155269953007911884985071055224838),(40,856725237389638826925274611738),(43,1558357079889764378),(44,139104395567159),(45,7564011833272793464977),(47,130302598029450),(50,1139543212648005808),(63,193138595101796551330933850118),(64,2176968032515577339926),(65,72543629783129424391200880),(66,927820691297132586),(67,6899870500373311791134),(68,1193225992035504769351963476334033625973735442),(69,70729835076710823032340616),(70,13893181515),(72,107212988104737),(79,132505849684173),(80,104584701379487241093767187),(81,594277415183396235266868772919),(82,116011966996633),(89,1382802750310584181911351040286974821047517218),(90,15052993573043837698114),(91,534854176828936409132123234440),(93,389297982911288827668288268795826355191814),(95,14563565622),(104,4243160996958571937803),(105,14942159963120948469778),(106,118477903405421912725274630),(109,106394770266964405961097232),(111,12987588775372493914191),(112,116561924391106),(113,131955220480054),(114,3948067152569081397327),(115,1139532216458084546),(117,16617195866965004942089304557700136966),(118,1080984319642722416),(119,481935193277063238),(124,120410416365643),(125,123615100178952994481725446),(126,8992964651),(130,842269348189184030),(131,396364601266274326),(139,1338782645162543749576811622776838),(141,1825580289944514897476308764278790),(143,32989040082969),(144,10994750418568285085706),(145,6107562013),(147,47834259308566),(148,6936868843000473018281953585455155),(149,277330306792439746886575341625),(150,76171219020324040940814530),(152,247724370401951767),(154,1288047087694594070),(155,2089335804690251615226250368565254),(156,57491443542417847953778846112267100186),(162,14315123812294747291714),(163,421969577030705656456758333513648002187274),(164,37783175023969513712836634),(166,442401),(167,704545),(169,139104395919438),(170,1080949682677350433),(171,11745353782),(172,202317723697169),(174,1053962173465280683),(175,9335115471219307643074),(184,80273610948643),(189,409868250168680467),(190,873792345753075846),(191,626468389197028844302612119686),(192,124804368777350),(193,14905419600110310195234),(194,72542707310811151143616646),(195,8855419042361449373723),(196,14026506272),(197,4612203994514123972650),(198,927827290380279867),(199,8855274856800871374880),(202,76473413581743948660539586),(203,98967791960232),(212,10847144907794660253702),(213,11745148971),(214,62126433763345),(215,11275657350),(219,891425031278863905493223014470),(223,11745444009),(224,58830449360938),(225,995415927595483293),(226,20771479611373917140677596261791432738),(227,1139543211373093022),(228,68724845707293),(229,138554573168781),(230,12987070839973460172832),(238,13355924648406880313355),(239,10994520702001000833034),(240,10994736874783114616842),(241,10994736881380184383498),(243,32438814507037),(244,1139539913509036205),(246,1085496717980688557),(247,8634058125027646464134),(249,15772016779),(250,15772115083),(251,76473450479738993033724076),(252,1053937981860438154),(253,1245217),(254,119310703411353),(259,517946946456313882),(263,120410416431298),(264,916146359274931756155043266610),(266,102265050841121),(267,62129386946608),(268,1139531116342476994),(270,1819518574713471015),(271,20605062326672777517428756394535043100),(277,9335043406478376927403),(278,96768768655403),(279,837768498281513018),(280,6369444173129812637842476311650351),(281,1085484072456282306),(282,98967590625448),(293,2271877479334687806636249575604240),(294,7600707124545580163098),(295,120410080870557),(300,72845750386416459283898513),(301,76473450484238745914065041),(302,70729023424457031457062934),(304,7870322672225898957079418149060642),(307,594277415183396236366380400695),(308,1139543212648169648),(312,11289668611578937106450),(313,129205704024239),(314,873796744672075910),(315,72542412077327681185513490),(317,12081062034),(323,101716369694873),(325,9335137998013873062076),(327,16443138194),(328,48384350666774),(329,463919145969901590),(330,121510599196879),(332,9335137998015014060238),(333,1080947480969535511),(335,37782879731918907835105297),(338,31133086873890274567962641),(340,98967926169768),(347,1441184319908610073),(348,2028466289330520592070722787213337),(349,14462504088657352523800),(351,954878033860771985),(359,940939013525403961419945697309),(362,106393515609144219029667872),(366,9335137998013537468494),(373,53175488817531951890484527190117826592),(374,11811536939),(375,10671562897),(376,8892285520462151696560),(377,193528072994848),(382,1396203299350659110),(383,5570617367),(386,14161445043),(387,1085496716705767618),(389,129207314800834),(390,767579045237236939775961128998),(392,122407096840672632358789126),(393,1085484072321990850),(398,1441214007192518703),(402,8670987648569691291822),(403,67),(404,454634856505789181738788928763192979030086),(405,626470204061641928775583727810),(406,927828391502405671),(411,6644457523),(412,8670987639222432776239),(413,2150183024433192946639856491315210),(414,8458391237142673787398800298926106),(415,15772115119),(418,139102919499964),(419,3813563557349565451057300626683036591835922438),(421,391856603189739542),(422,30790016876566),(423,13087408161),(425,1612416766616059942),(427,12027664488512367419398),(428,2332729671694228797331117286088726),(430,517963990832963606),(431,13423403142),(432,623994323392473578751310618656),(437,1751943688910815250),(439,4126125166682962754164105734556009662746296354),(440,1002817873374779577945752330262),(441,15637995654),(442,8634062628074833469578),(443,113812741693515),(445,196818420490275),(446,10201383001),(447,117269752556261899925921871),(448,563012082002780192),(457,12175256455500821782538),(458,262473514573408822846990909450),(459,31243321878943707634555287773012210295862385197087),(461,487302960712060675306353483506986502111266),(465,15772278923),(467,62126165450784),(468,1053962723422486666),(469,1053962173263995018),(471,1630361895557537869),(473,37783175028475312430604314),(476,11585118278274758623263),(478,52174531574135881641439197620817240110),(481,8855491084563197567006),(483,981868287690743863),(486,1139514620849135674),(493,3691241495),(494,63779392602162),(496,114363102478407),(512,1585329197415661585),(513,199018785882147),(516,113261375897654),(520,2028466291749516060052333485178886),(528,3758489632),(529,517946396499173398),(530,517973337956999210),(533,14228807826),(535,8634004031248475471914),(536,1179681),(537,8633913959253377761318),(539,4243233067197262110767),(543,1053962723153559690),(547,19109680895795185801375669406971191302),(548,9335115465721481019580),(549,7464206541237453734074509424951330),(550,203417369329699),(551,68726725247035),(556,108207494769468566795665455),(557,1540279456911474710),(558,1540279456911376406),(559,1540278906820018198),(564,15052993573043099418649),(565,76473229105281717518114969),(566,247614909629780805311978291224),(567,138550947807286),(572,1080962878159519856),(575,1558296054712647754),(576,12765561280206010277919),(577,1558296054712582170),(580,416),(583,120410617757789),(587,8043618171435868438560),(590,120906233110587044828446770),(594,12683968544),(596,2515266406971510306941989988876316),(599,139103993290957),(600,3624255518),(602,8855364999164310536224),(604,465522895143708307142464802077541291606022),(605,103371201069098900751310918),(607,227),(608,68727262109756),(609,1585335794150318160),(610,1585329197416046624),(611,4026990623),(612,34760011924705551143452694),(613,4243233054552609906714),(614,12765628834200420605963),(615,34760565381070958293868591),(616,12618090908207934595091),(622,193520221224992),(623,193520221159456),(624,193519952724000),(627,194620672491619),(628,563014282167058464),(630,1139543208419901470),(650,31738066224965565326655522),(651,1621357445551554600),(657,623994626214472008344639209617),(666,1062978719843696715),(674,2535581007851665260734022372622370),(675,13577366650333239771215),(677,13429734148749316948012),(678,359),(682,72846451538343741617324062),(687,981886976972283931),(688,1080994218401956027),(689,34155844162791870029905949),(691,1135037413930401964),(692,103366643605651),(702,1085497266461343889),(703,1053929182008328222),(711,139102986395829),(713,114852565067372189482188851),(723,1675407238955171892),(743,846785747288953183204089978911),(744,1585329197147611168),(751,10604445719),(752,14351864145614343323654),(753,13355960682153647882282),(754,14499438098204019736582),(755,14647012050793696149510),(756,14315123789751604543522),(757,14942159955973048975366),(758,15089733908562725388294),(759,15089887040847405711394),(761,3449143),(763,3514655),(764,3547451),(767,14698561629),(769,65288783476248604570755222),(770,3186971),(773,3318043),(775,563012079788089376),(776,1085489020795371696),(777,1612416773058781222),(778,517946396431958042),(779,409860003831472150),(780,14499591230488700059682),(781,108816532138533191453835302),(782,14794739135668052885538),(784,503638508409663170661393010583121042931746),(786,10884029392041627942946),(788,3186987),(791,2213825487468602114080),(792,3481903),(793,3547439),(794,112443752373284640605765714),(795,3186995),(796,1338782651207984607975840436797446),(797,83572547854352),(799,1302551),(800,11437229051169768464411),(801,3547447),(802,65892286903130614713933856),(803,13208332681418425950255),(807,481918149437308975),(808,2515266397298923014271456770277404),(810,80273610948709),(814,3547457),(815,1657393389933256721),(816,2028471242300489109506482273075206),(817,14647165200672710262850),(818,3285353),(819,117570471193471488694116358),(820,14942313105852063088706),(821,15052993570294320398402),(825,12212194965348715659298),(826,247605539200129040543652315146),(827,3481935),(828,3514703),(834,3383639),(836,3449175),(837,3514711),(838,335),(839,1657386792527724591),(840,3383643),(841,309519769796358256334014242838),(842,1135026963468754974),(843,3514715),(844,3691380761),(845,1085496717980950733),(846,80273610948710),(848,3514721),(851,1080944184179867760),(854,3449191),(855,3481959),(861,873778601320824878),(862,3416427),(863,3481963),(869,1053922586415644778),(871,131955691233424),(872,1139542662825083061),(873,3416435),(874,3449203),(879,10551929453568162258970),(880,1135027516312469660),(881,117570471175457090184601610),(882,396364600662482975),(884,130304208887976),(885,68727262249052),(886,62126433886240),(887,80273610948662),(888,50032946708506),(889,420),(890,424),(891,4243215057748501389391),(892,27506272499040244306853919),(894,1053939631262097546),(906,136123914096138964260731154650880609959942),(912,2028436574840827119644608366379039),(913,1135020366264647741),(915,684627416971264024),(931,112443752373284640605503538),(948,517972787932479526),(951,9298212975317508284491),(963,12550791307),(968,837749804301860922),(970,481935743771099215),(972,927821796849270862),(976,981864992377716826),(978,6174670880),(982,563012083009577008),(984,120410483581133),(986,9298244509318241714379),(988,1135006073687965820),(990,139102986404021),(991,13651644576718465384498),(997,139102919286941),(999,247606446115881703097323814922),(1027,986336702744494102),(1049,13577366650333239574575),(1050,24832065637),(1051,103367400792108542871592982),(1065,98967590600806),(1084,13429788191944845393964),(1086,1504246261309063238),(1087,12322934004626561294410),(1089,8276094658303894024842818558877725),(1090,13893189833),(1091,68722698223645),(1094,193519952723999),(1098,1080983771161509969),(1099,5906235424),(1100,3383611),(1101,846816880928945627130434871318),(1102,113259898937422),(1103,13356379571894910541922),(1105,13893214406),(1106,128653061865561),(1108,3547423),(1110,11142297321521979711530),(1112,1441214006924009504),(1113,1080983767806247005),(1114,428),(1115,30790016974870),(1117,132505043869767),(1119,87971601784967),(1120,1540278906014588953),(1121,1441220604195176496),(1122,132503701938349),(1123,111829881547431942942285874),(1124,2332724718724998253256490438705158),(1125,1139543212648317130),(1126,139100771729565),(1127,80273610948694),(1128,132505111224489),(1130,307042983687456028022492430370),(1131,13429788193594314154028),(1132,3416379),(1133,103366643671187),(1134,1134987379708313724),(1136,139102919450829),(1138,517972787932512298),(1142,34712057819312087065533747433496526225899220492322),(1143,3416445),(1144,14315123807345938333762),(1146,87971601784979),(1147,11437373171306787553299),(1149,3416411),(1152,138550948626493),(1153,102265051201597),(1155,15089945614031377539106),(1156,1135035759427665981),(1158,8633787858466026315806),(1159,1134992878205534240),(1160,106394770266968804477763616),(1161,59485224696296469153607600217912557602),(1162,1080983221473689744),(1164,11745411121),(1165,132502963200105),(1166,87421711753366),(1167,119852807610407),(1168,1794243),(1169,12550873269),(1171,1302561),(1172,1053945129088696458),(1173,9298140884735168348190),(1175,2170465435547780508135207559380998),(1176,13893189766),(1177,10201784459),(1179,990895282718867489),(1181,114363102060679),(1182,1053944579131490442),(1184,1135026966689980494),(1186,131951059410991),(1187,14020088508102268911676),(1188,1139543212648317098),(1189,12618036865563303231567),(1190,932356185352691847),(1192,1612345298024603689),(1195,11208482951),(1198,11585073225236054728730),(1202,132505044328583),(1203,1080977167783485511),(1204,1695939),(1205,86868264411159),(1208,1103503417425625244),(1209,9298240006267967348906),(1210,79168461463583),(1213,1080966170586767418),(1214,9335151511563212128460),(1215,6174736416),(1216,50583642456090),(1217,15089999657227509891106),(1218,68725584314442),(1219,2028466290842674116885172300431366),(1221,1441220603993653277),(1222,13356005721448725102666),(1224,55497419007054343473973257905663180870),(1225,12618500774807896514642),(1226,1558314196654440474),(1227,1080959577744703520),(1228,262466865186225991416331452422),(1229,1139539913509298381),(1230,87421443293329),(1231,1657386792527913033),(1232,10671595665),(1233,17594266632214),(1234,1657386792527921231),(1235,7870515857365382719099762496520224),(1236,68725382578205),(1238,68725584363552),(1241,32438948806682),(1242,1612416773058781282),(1244,35365286459720864111280180),(1246,1053944575104409658),(1247,1657386792527716399),(1248,1135039612953682121),(1249,13892198475),(1250,129758143275051),(1253,3959816221),(1254,14020088505352482938909),(1255,132506923425997),(1256,128650578780214),(1257,91277847448039477437923375),(1258,104576326557677776622018591),(1259,11437373169657520209951),(1260,11806425144171730042905),(1261,123314123359377918959812633),(1266,14697603147),(1267,10671538209),(1268,138548934918205),(1270,3506207),(1271,916146359275120907338318757918),(1272,1080959577744670752),(1273,131951999451169),(1275,1135039612953428137),(1276,9298240006267967594703),(1277,9298240006267967471818),(1279,277331515939597768003812868140),(1282,120960976576587),(1283,1053921485226065969),(1284,68723436552224),(1285,1630431714076123171),(1287,1441220604195176480),(1292,454634856505781752285016908601761049657410),(1295,1441220604195110944),(1296,29922832695026112912244742),(1297,1504253408134668358),(1298,8296332496021207130562548075782162),(1299,130305953980587),(1300,716155363745538102),(1301,1630361895557636173),(1302,13318999609771288756258),(1303,9335106446426121814154),(1306,12550750354),(1311,8634067138824843673804),(1312,1441182120080048145),(1314,14765744203),(1315,63779392733266),(1316,130306826453197),(1317,7969754636150751019153),(1318,113260301303855),(1321,114363101438023),(1322,129207314809039),(1323,129206509478033),(1324,132505044304017),(1325,130306088231117),(1326,127557845844085),(1329,2089335797133173826439968242941962),(1331,86441553801713007995387935),(1332,1666430276136091730),(1335,10671595673),(1336,132505044336785),(1337,123615100291544634567647238),(1338,14020966716625668972576),(1339,14315123789751940145186),(1340,1711436585662898236),(1341,122407096840658888262115334),(1342,14905419600110645796898),(1344,12550840490),(1345,98967590600758),(1346,1139544862318485692),(1347,113259361779743),(1349,132502896590993),(1352,10671562899),(1353,11745443974),(1354,32039412254177977467813894),(1355,109413152407687),(1359,14698619093),(1360,1053962173465280650),(1361,71032730812578761746538634),(1367,10604380193),(1369,175934544412704),(1371,873796744135131270),(1372,3367548648892260790728930442054176270729756678),(1373,13208386729564038815782),(1375,119856968712225),(1376,131955220422710),(1379,11031603344631304355874),(1382,26391433527334),(1383,11437499272096421175334),(1384,163425616307353245215308726278),(1385,108202661326189092844003375),(1387,139102919409821),(1388,14698496146),(1389,132505044336774),(1390,8043496572600890507354),(1395,132506990543049),(1399,113260302041135),(1400,12617969311018801094687),(1401,7600896314770914394139),(1402,8855274911783164182555),(1405,8633913992795529773191),(1407,810742502202261534),(1413,1139539913509134509),(1414,12550791341),(1415,131955220422673),(1416,138553096110173),(1417,981886983817895994),(1419,79170139242543),(1421,873796744672002182),(1429,1139543212648112304),(1434,108202698242195238399959087),(1435,8892141388778314014750),(1437,139100771664029),(1439,139104060137653),(1443,87421443252359),(1444,11812593703),(1445,9298244509314483322985),(1447,1135020364117237831),(1448,1053962173464789126),(1449,1053956123936522411),(1450,8892267487368991449233),(1452,129207314800841),(1455,13355924648408021327914),(1457,1062978719843836079),(1458,927828390495969310),(1462,9298240006267967332527),(1463,14698561611),(1464,14697603155),(1467,11437499272096421175318),(1468,139100771754162),(1469,1053941280395296874),(1473,113254932537383),(1474,7600716163088030679087),(1476,96768768671878),(1479,1053944571010342955),(1480,8043483057952845250653),(1482,981871590654828571),(1485,1085495067438088337),(1486,11437373169657520111647),(1488,1441214007192444960),(1489,10671562887),(1490,1825612478804273427332050008104978),(1494,131955220938833),(1495,72543223806133317556904076),(1499,14942425704639981224002),(1500,747805852612901954708832616486),(1508,68723436568618),(1509,1067482318263410859),(1510,563012083009732650),(1513,11437697461266552389687),(1514,413),(1516,4026990624),(1518,8634058125025498710151),(1519,1053962173465092266),(1520,32989308665882),(1521,132505044066449),(1524,5829878276556489662598),(1528,4026925088),(1529,11878760480),(1531,3394610784961363705887),(1533,62128313196576),(1535,1080977170870698031),(1536,1135026962529230864),(1538,15052993575241854238749),(1540,119852807479319),(1543,1134957139782451232),(1546,76473450479738993235148974),(1547,563013181447528522),(1551,9298240005716868702286),(1553,123616354661145993307029538),(1554,79171682951199),(1555,7859141725703172726934),(1556,1139540462795194525),(1559,111829881506892948957519927),(1564,108203104088588605979025455),(1567,1134993975838105617),(1569,10604445729),(1570,1135039057962598493),(1571,138548666663001),(1573,113256543150111),(1574,9298140900131283918875),(1583,131951596798041),(1584,131954684067921),(1585,85772108242972),(1588,1585329197147217937),(1590,1360149213027319846),(1591,102264782405665),(1592,932341339932147846),(1595,10604478497),(1596,113260301500449),(1597,139102919475357),(1598,10604036129),(1602,76473450416684750496833712),(1606,109412029908202684592807978),(1609,14698537099),(1611,119310971953286),(1618,70730204155700334916419614),(1620,119856431841313),(1621,128652524994593),(1622,119857371365409),(1623,128653464518689),(1624,1080977170870444062),(1627,1932106368723574816),(1628,7158178969948368552070),(1629,131948911910951),(1633,11812552750),(1635,9298244509318241714383),(1636,11812519982),(1638,113262785183791),(1639,1855545174051389472),(1640,1585317101915709472),(1642,11142090152090762821673),(1643,87421711728785),(1646,287),(1649,481917599077490714),(1654,517964540790104090),(1656,1504317179809054790),(1657,12765664862997775466522),(1662,8855274888140710928435),(1666,11409866798),(1668,107212048482320)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577394 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ffc13581ab1365 0x1413380a315ea 0x3b43f48083005a 0x28e272886c8107) (w 0xfac1a88a230f49 0x17b431380b50352 0x43403b81070bd6 0x22d433c807b1346)) (q (w 0x6d40a880ad864e 0x1bcc45b85f3055a 0x20b442c87af0126 0x3b43ff826b0106) (w 0x1e0441e80cd005a 0x2f654880838fd2 0x1fa405e82b50e79 0x1bcc2f987ff17a6))) (q (q (w 0x20c3f4802d01da 0x22cc0aa84dc8107 0x52e48c803e817b 0xb205ecc5f0179) (w 0x20f462f829b06ba 0x20e54880831096 0x19fc038806107f9 0x12540a286630dc6)) (q (w 0xc9c4974155864e 0x6ae19385e68327 0x17aa000c3270001 0xc9c2f64267864e) (w 0xa2619384a884f3 0x23c214dc3270cd1 0xc9c33542a3864e 0xc3e19385e085a7)))) (q (q (q (w 0x28921c2c3270bc9 0xc9c4dc439d864e 0xe5e19383968743 0x15121ddc3271431) (w 0xc9c53d43c1864e 0xf261938a72878b 0x298a1e7c32715a1 0xc9c07d43d3864e)) (q (w 0xf5e19389fe81f7 0x2ae21fec327176d 0xc9c06943ff864e 0x104e19386e281a7) (w 0x301220bc3270ccd 0xc9c476441b864e 0x46e193811a8853 0xc42216c3271749))) (q (q (w 0xc9c08b4311864e 0x10ee1938562822f 0x22221ec32708d1 0xc9c38a4089864e) (w 0x110e19387208883 0x2d2222c32708d9 0xc9c03f40b5864e 0x11a6193888280ff)) (q (w 0x276a0e2c3270389 0xc9c095446d864e 0x11ce19386388257 0x2ea059c3270165) (w 0xc9c0a240bb864e 0x13e193804e828b 0x1fa401f8cbb0699 0x4ae279812a864f))))) (q (q (q (q (w 0x1e121a6c26f19c5 0xab2242c7430392 0x118c144448784da 0x1e944468a2308ca) (w 0x2f5434f86f50cee 0x12a603882788513 0xf3a255c1510f09 0xe2c5af85250406)) (q (w 0x12de49e803e879f 0xa9225ec54d1575 0x1d040608841188e 0x48c42742a59082) (w 0x134e1f881630ec6 0xf2c46e8cb900a9 0x207c2468ba30dc2 0x308c05a40559522))) (q (q (w 0x2f6444b8241048a 0x218443881e7070e 0x91640183f10f6e 0x118c1dd83b10f49) (w 0xd4443e886108ca 0x91429088971082 0x134c23a80551202 0x1d8c1a8887d0706)) (q (w 0x4f4036803f02c6 0x1a3442083f1054a 0x2d202ac7ed187e 0x31c22a839d1446) (w 0xd8c1da866080db 0x1b342818576848b 0x10b2152cbd5159a 0xe1e41b835109a2)))) (q (q (q (w 0x7721ddc2e10891 0x12416641dd871e 0x1b541b742cd8596 0x108427282e50d5e) (w 0x28245f886f50de6 0xf2e3d7885910da 0x3374216c6df0081 0x2dc426e4449830e)) (q (w 0x196c34286a108b6 0xc3c2f444d38cae 0x137606b8cd689b7 0xb2a271c1510ed9) (w 0x17cc2fc8b77062e 0x13ae13586f3009a 0x2062059c0b30849 0x2b34287856f0b0e))) (q (q (w 0x1bf421284bd0426 0x5f40e786cb03f2 0xfc34e86ef0346 0x8140fd82b88427) (w 0x126437585cd0b46 0x2f54373865502e2 0x12443d082ef0e4e 0x25a43cc8ccd170a)) (q (w 0xccc46588dd159a 0x14bc29c803f0346 0x2b320c0c3310302 0xfc0d1803f047e) (w 0x1bbc10981810d4e 0xb40be869d039e 0x5f44b488048303 0xae623e8a688427)))))) (q (q (q (q (q (w 0x1194277c463130d 0x1bdc20c80a10df2 0x22d434b868b06a2 0x13e606688ce8143) (w 0xedc1b48411024d 0x3407283510526 0x1fbc13986cb119e 0x5c40e781330222)) (q (w 0x1a740c0817d0caa 0x36109807100ee 0x344d184f90fb1 0x233a006c7a102fa) (w 0x22d4345863f106e 0x84c0068771005a 0x360be87a10d3a 0x2440be4171924e))) (q (q (w 0x5f4490800d02e2 0x24667e87e8801b 0x14520b8c0130019 0x1744141818186da) (w 0x195c34f83210646 0x11c20f89988427 0x20c44a089951302 0xdb645a86970f2e)) (q (w 0x4e21dbc07704f1 0x51209cc9a302aa 0x21f400e8365061e 0x556038810b08f6) (w 0x4e206ac38501a9 0x1a5c1f583ed07de 0xe143364139916a 0xff61fe8182883f)))) (q (q (q (w 0x12aa23dc1610e3d 0x2a2c01f44f995ae 0x13f65ca820689f7 0x108e10383170845) (w 0xfa27fc5ef05a5 0x10e41d0450d84aa 0x29e41d98a7507da 0xba424c803d135a)) (q (w 0x195c24488ef0de2 0x10c1e943a197aa 0xa7416543b3959a 0xdac2f4826103a2) (w 0x18cc15982b1062e 0x56c4d0875c8a2b 0x297228cccaf1956 0xf221eec3dd0a1e))) (q (q (w 0x42c4d1451f80ee 0x6c00e87688a67 0x12402581c08a8b 0x12e13582ac8093) (w 0xe722a6c1b919a9 0xfa1cec0c508aa 0xd441be41e583ca 0x154e586803e8a9f)) (q (w 0xab22abc2e9023d 0xcde0d18ad3066e 0x1f6c3ef86f70fc9 0x157617283208ab7) (w 0xd1a19fc33f007d 0xd8c00e8043076a 0xa444d1897f0d16 0x1e7c4218897116a))))) (q (q (q (q (w 0x1e5c122434786ba 0x41c4bf8897104a 0x116c4d18043003a 0x1a2c22e88b50d16) (w 0x7403f4245916a 0x9145b2829086c7 0x1a241ae889a876b 0x116e2ad86f30182)) (q (w 0x252a22ec8d1007d 0x19dc51183ed088e 0x25fc44b80cb0d12 0xd4414986f30dea) (w 0x6a413386268527 0x9ac20c87f48353 0xef2223c5990b2e 0x156e5bb83bd862a))) (q (q (w 0x14da15ec2bd0c05 0x158e0098331001a 0xe5a025c0cd0095 0x13141f783511446) (w 0x67c38980ac872f 0x2a1c066804b00d6 0x190c356837b184a 0x93402686f30212)) (q (w 0x118c2328328849b 0x21fc1a884c507de 0x1fec3f887f7096a 0x51420043298ffe) (w 0x1e120a2c30f00fe 0x15963c086950702 0x3343c582930fb5 0xd622bac0cd0fc2)))) (q (q (q (w 0x1df43d3884712d6 0x20a45fd886686b3 0x16362ba83b48b0b 0x141c18784f30545) (w 0x13441c784e500ee 0xd4443f83971446 0x23222c8c37b098a 0xc3c358459b999e)) (q (w 0xed42ba85848b4b 0x9ac18c82ca876b 0x2f5432b82ea8633 0x200a175c48911b2) (w 0x15d642787ed14ce 0x49a028c6df00a1 0xfbc07245af9192 0x7e312801e8b63))) (q (q (w 0x330a1cec39d0169 0xf5424145b3846e 0x4bc63c45b58f4a 0x9545aa85228b73) (w 0x84c2bd4523880e 0x13d42bb421387de 0x128c26f457b89e6 0x99c31644a387d6)) (q (w 0x20c20f0c1e109bf 0x1b3410945bf85d6 0xf2425180b48427 0x2f544d180770d3e) (w 0x1dc2204107820e 0x110c121824700e2 0x195c2ae82128b83 0x13cc27a89a48427))))))) (q (q (q (q (q (q (w 0x170e0ea82ca8abb 0x171e0b98c6d0f5d 0xfa28fc51f1345 0x210c2f4422d845a) (w 0x2a522e5c111082e 0x33b44ea80c50762 0x105415143b18032 0x1c7a2e9c17b061e)) (q (w 0x1ec17545d980aa 0x177620b85e88bb7 0x23bc1dc85930901 0x195c32c88990d22) (w 0x150c29343b985d2 0x235c0e0459383aa 0x1b743a382c30a4e 0xb8c17285ef0d92))) (q (q (w 0x149a2f0c6f30daa 0x12f2104c1d50412 0x10842f081bb0366 0x99a0ddc4e517b2) (w 0x268c0e08019008e 0x1d1c13782c50586 0xb942f781830dba 0x9be37986d505c6)) (q (w 0x222162c36505a5 0x268c5f0809704ca 0x8b611b822c8113 0xd961f781550989) (w 0x22d434b849b0b69 0x13dc27a85c88937 0x172606683468b6b 0x81a123c2470645)))) (q (q (q (w 0x21d43ff87e905d2 0xf44014323830e 0x25ec3f845e58fea 0x1f7c2e0884a8bcf) (w 0x17063cf88431046 0x102123c2b3048d 0x1fd43f880770142 0x2863fb878f0ff6)) (q (w 0x208c3ef85db109d 0x15d402045db9086 0x64378836d0742 0x2842ed86170222) (w 0x17dc25f85210532 0xd94216436d916a 0x1fc43ff87d5096a 0x1a7c3fb878f0fea))) (q (q (w 0x22d433c85f717aa 0x113407587da8743 0x33cc1da8463018a 0x10441a8419019a) (w 0x170430b81110032 0x1a5c36a836d0742 0xb409788b50de6 0x444028804081d7)) (q (w 0x28445a86970bee 0x10420e814686db 0x77410482110b3a 0x2124221826b09ca) (w 0x1e7c42188230fbe 0x17cc050836d108e 0x122435e86f30daa 0x192050c02d01d6))))) (q (q (q (q (w 0x30544a481f7041a 0x7de05a829281d7 0x7dc08e83eb0511 0x1344097885904ee) (w 0x83645a868b06a2 0xfbc2ae84690511 0x2f54366869f041a 0x16d40fb420d86a2)) (q (w 0x9e410682e90946 0xd44268807700e2 0x1a2c5ea86e70d3e 0x118c31a41f7916a) (w 0x31ec12286d7081e 0x4bc5798133082e 0x1bcc36a87970fe2 0x96c13441338b7a))) (q (q (w 0x8241b7420d8aa2 0x11a2108c4e50376 0xe1c13c88c907d6 0x1194268812700e2) (w 0xd4406686df00ee 0x1fec3f887d50b1a 0x1a7c09787f70f1e 0x22d434585f717aa)) (q (w 0x2b42788746848b 0x4240da82b10dba 0x1b7c02589d70a3e 0x22d42fb826b019a) (w 0x2b637986d50be6 0x1f9c1a88b490ed1 0x95410680ad0fca 0x1bcc356837b049a)))) (q (q (q (w 0x1632126c9210b7a 0x4bc414815308c2 0x934056840884ab 0x104122825506f6) (w 0x28437986ad0b7a 0xbac438424d825e 0x2f24435425590aa 0xba42da810684b7)) (q (w 0x2f5437380cd015a 0x134406584a8815b 0xd442518107016a 0x1f943f087ed0b1a) (w 0x1a7c097837b015a 0x1ab445a868b17aa 0x2e0c11642698de6 0x12c5048bc90332))) (q (q (w 0x9a43ed883104d6 0x17cc1268041048a 0x10f415d422d8de6 0x984567424d8c32) (w 0x84610883ca84ef 0x103c4be8a490bad 0xa262cc859d0b3e 0x1f943ed878b03ed)) (q (w 0x156c2a4857683ef 0x13942818a21016a 0x20a4412882d1706 0xac413c80ad0266) (w 0x4240b981b50036 0x1b7c02580810086 0xed412281f7019a 0x17dc2f985f90082)))))) (q (q (q (q (q (w 0x22d4379804d0d9a 0x28423a812f17aa 0x2f343db4133845a 0x7de0ba81790f56) (w 0x2b0408384a30739 0x1f543c587ed01c6 0x2f5434f87db0fc2 0x1fa083c8b50cf2)) (q (w 0x10c08482e9035a 0x20c4416801b1706 0x9a402586df0f2e 0x17cc0208245020e) (w 0x4cc45a86f30bee 0x5cc0d44107845a 0x2ddc08482ad036a 0x1a4c3f641a984d6))) (q (q (w 0x12cc63b41ad8fbe 0x2e3c5e687ec836b 0x9164e887e70fd2 0x16744a3840f091d) (w 0x263416482c70706 0x9a63f289d10316 0xa4e1f38a971525 0x78215dc38311c9)) (q (w 0x30c0ba80450402 0x78600c82070c2a 0xb265ac840d14a9 0xdb603d8b830559) (w 0x4bc2af83251499 0xe865a482ac873b 0x3521f5c4070069 0x17cc1d0404f809e)))) (q (q (q (w 0x12fc1ce40d58de6 0x15c1f1439d807e 0x1c1c19284070fbe 0xe7403d80690fb6) (w 0x3ac45a87ed0d2e 0x106a02bc03f097e 0x10cc55d840106ce 0x66403f82790236)) (q (w 0x324c12e893d04da 0x1a7c3c787f708ea 0x88437986ad17aa 0x1ff42a289bd0092) (w 0xd5a08dc3d10ff6 0x33406480c3083e 0xe860c580b2873b 0x1d413682630325))) (q (q (w 0x102637985f3055a 0x98c1d083550325 0xab4219851304da 0x1e3c3fb81a308b2) (w 0x17cc3fe87d50ff6 0x158a1aac6f30d5a 0xcd619a8009001e 0x1fec3fa88370fe1)) (q (w 0x106e2b885cc8743 0x6403e83850bf9 0x14a203ec043012a 0x11f4168438581f2) (w 0x1342fc8265086e 0xf4c188834c85a3 0x14fc1c882d10306 0x1f844e884250a56))))) (q (q (q (q (w 0x67424486bd0f16 0x26420cec7e5034a 0xfbc26283510aba 0x13ba0d2c46508c6) (w 0x26b44c280cf018e 0x179440183a107da 0x113445a868b0fe2 0xb4637986d50832)) (q (w 0xd3600583a515b1 0x23221c8ccb11255 0x167402084650a8a 0x131448681dd1456) (w 0x1df43c0826b17f6 0x1de43b2876d0ee6 0x1bcc36a88b50d42 0x16ba1d2c4890d7a))) (q (q (w 0x1b4511838f0a8a 0xd4443f84c508ca 0x1fec3ff84b50bce 0x22d435086790fee) (w 0xe3e37986ad06f6 0x1cf420fc1a517f5 0x1a2c33c83511182 0x2f5436688b50d42)) (q (w 0x21d4167875e885b 0x1e9426285e7112a 0x22d435086971622 0x2f54373804d0bf2) (w 0x10de01e87de859f 0x1c2221ec4a71399 0x110e3ff8b130802 0x1c243a683fb0391)))) (q (q (q (w 0x16721fdc7ff1006 0x2dbc0e0446989ce 0x1bcc36a859d081e 0x1fc41f881c888fb) (w 0xfc640187090e9a 0xa2219ec33d19d9 0x14e429a448f84d6 0x2634502859c8953)) (q (w 0x1bcc36a890d04d6 0x139e3bf84890d7a 0xfa0f8c1f1007d 0x8840fc425384a6) (w 0x946128803e83f3 0xfa0dfc1bf007d 0x1e1c01f45039526 0x14d61108a2e8a3f))) (q (q (w 0xfa2adcaa3007d 0x2bec01f4563929a 0x16361108bae8aeb 0x5fa192c2210649) (w 0x884075417f8442 0x16be110892881d7 0xfa2dac22116a5 0x65c01f45c19712)) (q (w 0x55e0ab803e832f 0xfa2ebcb63007d 0x8840c241e983d2 0x21e043803e830b) (w 0x27c22edc221132d 0x2f7c01f45eb8442 0x22e110808a8bdb 0xfa2f8cb6d007d)))))))) (q (q (q (q (q (q (q (w 0xd401f427384e6 0x17d665c803e806b 0xfa2fdc8c5007d 0x31c401f41f383e6) (w 0x416082803e8bfb 0xfa193c221064d 0x46c01f425d84ba 0x15e11080568237)) (q (w 0xfa110c3eb007d 0xa4c01f40d581aa 0xfe291803e8527 0x5c6004800f02e1) (w 0xfae047802706e5 0x52a291c3110305 0x190c56784210332 0x35c35d414b809a))) (q (q (w 0x22fc47a86ba8c03 0x16ca301c14303f6 0x33c13345b3839e 0x183647b85148c0f) (w 0xd3a30ac9690615 0x5c6301817109f6 0x33221a7c1991a09 0x108411b830d0332)) (q (w 0x512301c04d0c86 0x42c20c8127003a 0xc2c1a387f508ca 0x1ffc36f80cd0086) (w 0x1a7c3c787f70eda 0xf4402688a917aa 0x15240ac401d800e 0xd1c2e58187016a)))) (q (q (q (w 0xc2c1e4807f106a 0x10c08481730036 0xf4436f80cd0096 0x295425d4145800e) (w 0x13842bb83e90a02 0x1b2405a874710f2 0xb9430e85ef0db2 0x1e041de8ccf17e2)) (q (w 0x5143b287790efa 0xacc158801d04d6 0x16f429080070c06 0x122436988d9066a) (w 0x22a45ea86cd0d3e 0x22d4345804d0c86 0x4cc3b643c9805a 0x138603688368977))) (q (q (w 0x32c45fd84c5034a 0x1de43be87810ee6 0x148400381330eca 0x19e45ea86cd0d3e) (w 0xb41e488b50d16 0xaf45258afe8267 0xab40e7834e8793 0x7f41e480b909d6)) (q (w 0x190c0a1833514ae 0x7a60f4826b009a 0x73c29c83190af1 0x21fc1c185370a5e) (w 0x5440f487731962 0x310c557814f097e 0x122446c8c7709c6 0x22d433c8bd50d9a))))) (q (q (q (q (w 0xb40998c7d13e6 0x3044ce872c8267 0x1c240cc82ab0172 0x108411b82491992) (w 0x110a060c04d0c86 0x29bc09e81670592 0x1a7c06082b50e5a 0x12fc4cd800717aa)) (q (w 0xb9427f41e98266 0x272c5f88ccf0e8a 0x20d42318465077a 0x4f40b382c905aa) (w 0x1342fc869f14de 0x12fc4cd86f30daa 0xac45ea8657048e 0xb400381e90296))) (q (q (w 0xd72164c5210266 0x2d419e8311019e 0x18542f78183078e 0xef45f88ccf05ca) (w 0xac416487370e4a 0x91c0f4814b056a 0x17e45ea86570912 0x14840168007009a)) (q (w 0x272c537875e83d3 0x52c15a83bd0e7a 0x17e40f488590ffe 0x4cc290802d009a) (w 0x179c27084c483d3 0x1ffc3f884b50652 0x1a7c3c787f70ff6 0x22d4345867917aa)))) (q (q (q (w 0x22fc300891c8593 0xf7428542d582c6 0x225c230845508a6 0x2e4150899d175a) (w 0xa8615786f30d5a 0x20940c683bd17e1 0x6920c6c04d0bf2 0x1b3434f82a1106e)) (q (w 0x22d4345867917aa 0xef410942a197f6 0x6342ae82a106f6 0x1b340f9852105aa) (w 0x1ab402685f917aa 0x1c0a5826b0de6 0x11dc093418d805a 0xd4443f842d00da))) (q (q (w 0x1cc41f78bfb098a 0x63439c87370e4a 0xb4290814b056a 0x19e45ea869f000e) (w 0x2e8c39e418d916a 0x20c4b386a71182 0x7cc29082c9031a 0x22d43458007005a)) (q (w 0x636099833503d2 0x6340a1813d0265 0x68c03a83fe8267 0x1db43fd87f502f6) (w 0x63602686330f1e 0x23dc0ba80cf07fd 0x7a60d188ad055a 0x31b40c682a18586)))))) (q (q (q (q (q (w 0x190c319823f0dda 0x1e020c6c1a3009a 0xacc158818d0892 0xe0c1ac81a3061a) (w 0x1c1d188350672 0x190c25f802d064a 0x4cc37986d5009a 0x11419d418d87a2)) (q (w 0xb0e3c787fb115a 0xb940f487a70c41 0xe9c14182c304d6 0x195c11f86ed048e) (w 0x134321863317aa 0xc3a0f4c6f30daa 0x98419e8017022a 0x212c3538acf11ee))) (q (q (w 0x1ebc04187ff1976 0x1c1d1883503d2 0x16f429084bf064a 0x13432186330912) (w 0x63401686f30daa 0x1b400341158266 0x13dc278859880db 0x214459a8824831b)) (q (w 0x16f400381e909e6 0xc3a164c6f30d5a 0x1c47b82d5819e 0x2b3c156826100e6) (w 0x1ffc65d882d0122 0x18cc16487af10b2 0x454016804d0c86 0xc3208ac1330a42)))) (q (q (q (w 0xb260a78c7d0346 0x8040f1809709bd 0xaac022801902ea 0x68c4568acf054e) (w 0xb8c0cd8620861b 0x1e9c13582e5159e 0x8fc18e830d0ff6 0x3dc05781848633)) (q (w 0xdc019805f011e 0x16a421880e10b1a 0x15dc1f4850f0b76 0x14c429c85590d1e) (w 0x8fc0a188ad039e 0xce4cd833503fa 0x17e16581d10c41 0xcc3fd87a704d6))) (q (q (w 0xc5c15982b103f6 0x16f42908319055e 0x18cc5ea86cd0cae 0x20d402685f90c86) (w 0x4541d186f30daa 0xce09984bf064a 0x584156807d0679 0x32ec048884b025e)) (q (w 0xcc4f987af0ffe 0x190c24484bf064a 0x4540a78133009a 0xc72019c02d07a2) (w 0x21fa03ec23f061a 0x23e3f889bf0952 0x63415682d50bd1 0x23c13588f703a2))))) (q (q (q (q (w 0x73c03e82b30562 0x68c456804502ea 0x23e11f84bf0a42 0xc5c15982b100bd) (w 0x1e9c428826b0632 0x16f4290808f0ff6 0x1834567405f829e 0x21643ff8cbb105a)) (q (w 0x1b3432b805f0f5e 0x17e4321863317aa 0x1b5445a8679009a 0x4540a781330de6) (w 0x1772019c02d0066 0x12c36f801b02e6 0x23e0f4800680bf 0x1bb412382b10585))) (q (q (w 0x1fdc3ff818f047e 0x1343198bd50cae 0xab400c830e8123 0x18842f481a311ee) (w 0xb34165817503a2 0xc6418b82b30562 0x66135818d029e 0x1fbc3b6801d020d)) (q (w 0x2be4d08708803b 0x262c210874d0492 0xfea08acbd50cae 0xad43968a6f05de) (w 0x200c3ff801d022a 0x105c0f0401d8066 0x81417180c90bd2 0x63426384210102)))) (q (q (q (w 0x20613586f30daa 0x91c04082b10289 0x1edc40f8875020e 0x1b540c682eb0f0a) (w 0x195c36688a90c86 0x14845ea804d0de6 0x45600e826b0066 0x1d045f88a6f1201)) (q (w 0x52c17583bd056a 0x4540198521025f 0x1b540c6804d0bf2 0x7600e826b0de6) (w 0x110208ac1a5000d 0x1e143db806f00ea 0x2e84307824705ca 0x1e02099cbd50cae))) (q (q (w 0xcc19281330646 0x1bcc36a818d097e 0x4ce290809104d6 0x41c3c0860f0f09) (w 0x7404880330266 0x183c04741338a42 0x9ac37986d5031a 0x1cf405c899c828b)) (q (w 0xba42ab82ad0bb6 0xcc0a288751976 0x190c290809104d6 0x7600e8133009a) (w 0x261422781cf0951 0x52408886951792 0x12ac0a78cad0832 0x124c49b409184d6))))))) (q (q (q (q (q (q (w 0x25cc29c81cb089e 0x12ac5e481cf0a62 0x12fc01984e304d6 0x5840574133803a) (w 0x137446e40af842a 0x50c45f847b0ec6 0x52407e8bc88293 0x50c0ad81fb117e)) (q (w 0x4cc0f980af04d6 0xc207ec01d0066 0x295c3c881fd01b2 0xf02018c7ef0746) (w 0x2cd44df84c30a22 0x137401887f10bce 0x1c2415782b30562 0x8543ff816100fa))) (q (q (w 0x1e3c3fd880318de 0x53c0a180330a42 0x1b3434f8657003a 0x134321863317aa) (w 0x4cc07e86f30d5a 0x195c00c88748063 0x17e4321863317aa 0x52637986d5009a)) (q (w 0x11a20c2c0b913cd 0x17a418786ab083a 0xac40d181a10bde 0x61445b82ad0566) (w 0x2f24166817503a2 0x9ac0c6814905d2 0x17e436a81330062 0x3f402686f30c86)))) (q (q (q (w 0xcc290801d029e 0x31340f089a2803b 0x1b540c682eb0f0a 0xc3a018c26b0de6) (w 0xab447b80cf059a 0x74016403384c2 0x3f629c89c4803b 0xb72099c7ef0615)) (q (w 0xe520a4c3d11336 0x1b7c2318985021e 0x26b41b480070832 0x1fd40a488030bca) (w 0x1fdc3f7876d0266 0x22a41e8801d0a42 0x522099c4bf009a 0x18540184149866a))) (q (q (w 0x7425f81490a42 0x1bc2098276834b 0x21ac42786170346 0x10a20e5c7850f6e) (w 0x26b426083690b42 0x104c08c86951256 0x17a404a811d0c0a 0x13f41668175055a)) (q (w 0x8e411d82b1040e 0x283c1748bc90346 0xc940e586451412 0x4cc135818d034a) (w 0x18cc5ea86e70cae 0x1b5402685f90c86 0x7425f81490de6 0x2e426480068267))))) (q (q (q (q (w 0xf8c0a083490706 0x179424c83e907ca 0x200c3f7830b0fea 0x4cc00e84bf0292) (w 0x1342fc812e834b 0x1bcc36a826b031a 0xc3c0eb80d0825f 0x98400388f7019e)) (q (w 0x213c0d18acf055a 0x190c31987b710d6 0x1b54135818d009a 0x33c00340d18de6) (w 0xab404a830f0397 0xb340ba82230bd2 0x8e411d82b1040e 0x282450782e91792))) (q (q (w 0x634097832501a2 0x52409981a504d6 0x195c00e8521097e 0x1342fc864317aa) (w 0x4be01686f30daa 0x22b414182b30541 0x190c3198bf10842 0x16042b14133809a)) (q (w 0x69652a8adb0a5e 0x10c40f0c50d0441 0x24604884e283d3 0x305c3fa4221897e) (w 0x29c438442779006 0x53c13b81610706 0x32a456e899c8543 0x3f422742c3957e)))) (q (q (q (w 0x10641358bc9130a 0xe8c1618499029e 0xc9411082a101a2 0x4bc0f484bf0292) (w 0x1db207ec02d003a 0x16ac542412f845a 0xb2c12982a905c2 0x25240af81cf1656)) (q (w 0x52619a869b0aa2 0x20c43c287b70159 0x6340a4800705d6 0x13437985f90daa) (w 0x4bc13584bf0a42 0x21f2056c01d01fa 0x14e41c1844f09ae 0x2f240e785310a6e))) (q (q (w 0x83445a84ab0cf2 0x31e41a8826b0a1a 0x53c63e84e3155e 0x3f400e8335015a) (w 0xc409740ad897e 0x12fc05682990a42 0xa6404880fd003a 0x12fc07e801d015a)) (q (w 0xe0c6788ae68063 0x1a6c2a888cb02be 0x26741f84091866a 0x35c3c840ad923a) (w 0x1cb404880ad01b2 0x22d433c868b1182 0x3f43fd87f106a2 0xc400381f3097e)))))) (q (q (q (q (q (w 0x6342df4091803a 0x2b613586f30daa 0x1c7c46082ef0e81 0xbac4358055169e) (w 0x1b540a4818d015a 0x22d437985f90d16 0x1c25f8521009a 0x3f400e809104d6)) (q (w 0xb4400340558062 0xa64048c7f70fea 0x3f400e84bf00aa 0xb940cf85ee8293) (w 0xad408f82b7159e 0x190c5ea865708da 0x1bcc36a818d009a 0xbbc2ec411f84d6))) (q (q (w 0x21ac427811f0e82 0x1b540c682eb0f6e 0x52413586f3015a 0x3f429080550532) (w 0x5c4018801d097e 0xb400e803103e6 0x46400086088063 0x2f8416680c7019e)) (q (w 0x602685f9116e 0x252c21084630255 0xfb42c588c9046e 0x1e4039850f07d2) (w 0xd4459a84a310fa 0x1fdc3fd87f11006 0x2f5434f856b0f1e 0x1ab445a868b0cf2)))) (q (q (q (w 0xdac13040558de6 0x21ac0d18acf11ee 0xab2056c8310f6e 0x88c53e88f70c0e) (w 0x2824158817503ae 0x6340568a0f1792 0x18cc5ea865704d6 0x1bcc36a804d0c86)) (q (w 0xd3419c838300aa 0x12fc07580fd000e 0x99a02ac031003a 0x29f415680950396) (w 0x5d40eb8223040e 0x2f241748a090562 0x9ac068818d141e 0x190c5ea86570122))) (q (q (w 0x15437986d5009a 0x7425f80eb01fa 0x13743c840558062 0x854384834d117e) (w 0x23da048c14309c6 0x31e43b285150346 0x17e432182c918fa 0x9ac0c6814f009a)) (q (w 0xab204ac6f30daa 0x2b45e481850452 0x244135818d012a 0x1b5402686430c66) (w 0x5440b0814f0de6 0xc425f80eb03f6 0x24602a801d01fa 0x33c063811719d9))))) (q (q (q (q (w 0x9dc1d08499071a 0x1e3c3f887f51006 0x684291891e812b 0x2ddc15682b30562) (w 0x5d40e88207030a 0x9ac0688bc905d2 0x2441108835012a 0x134321815b02a2)) (q (w 0x1bcc36a88b50d16 0x12fc0758055029e 0xb400e80fd0062 0x6cc0b9801e803b) (w 0x108456782e505c6 0x634026864317b2 0x7e13586f30daa 0x190c2fc82311185))) (q (q (w 0x24ca018c2e90cba 0x2460a0805582ce 0x111a04ac23f0aed 0x1db2056c6f30daa) (w 0x3f627180d1820e 0x972057c0af09c5 0x46c36f4117819a 0x22a43ff876d019a)) (q (w 0x46e003801d009a 0x45a095c3410655 0x15cc2834117803a 0x25fc3a1845103ce) (w 0xa2424984b30f4a 0x24342ce87810d5a 0x139a0a4c6f30daa 0x5243c283810926)))) (q (q (q (w 0x9ac08b877d0f02 0x1c00e8c930236 0x741d2877e8237 0x2b640298d048293) (w 0x12c08b81990016 0x46c07e826b0292 0x3f60268643000e 0x6a41c181d50bc5)) (q (w 0x43400d89310882 0x22a406686df0096 0x122435e804d0c86 0x1b54135818d000e) (w 0x267c1fe41178de6 0xe042d185930237 0x24342bf87850786 0x164c3a3415b8efa))) (q (q (w 0xac436b844109ca 0x275c20b810d0352 0x190c45480cd0dbe 0x63424486bd009a) (w 0x58637986d504d6 0x195c0fb824702b6 0x122435e8bd50d9a 0x1bcc36a826b031a)) (q (w 0x1b6c2d3415b84aa 0x2bc421c8545078a 0x106405686df04c6 0x22a42de8007118e) (w 0x1b5445a868b009a 0x26f43fd878f0de6 0x2b63fa801d0ffa 0x200c2f289c31319))))))))) (q (q (q (q (q (q (q (q (w 0x1ff43ff876d015a 0x7424486bd137a 0xc5410340ad81fa 0x21b41e581870376) (w 0x122435e87af10ce 0x1bcc36a826b031a 0x5844244167803a 0x12c533801b02e6)) (q (w 0x195c0b38247000e 0x13432188a917aa 0x1a0b0c5bd003a 0x9ac07e816113de) (w 0x7437986d5015a 0x45c00b815a82c3 0xc8c0fb8247000e 0x745ea865704aa))) (q (q (w 0x15940b080ad01fa 0x2b607e80ad02c2 0x3f405680a10291 0x51c08684228143) (w 0x190c066804b02e6 0x2b6135814f009a 0xba40e2831b0001 0x168c05687810eca)) (q (w 0x30bc24486bd0b26 0x167420e818d0b32 0x9ac37986d509ca 0x6d414440fd829e) (w 0x30bc65680fd0956 0x31dc272826b023a 0x53c6578c7d015e 0x7437986d50142)))) (q (q (q (w 0x225c2288a468143 0xf942dd83e90b3e 0x143c1a4872d08e2 0x1da415782b501c2) (w 0x664060812b1576 0x324c25b800711c2 0x1fec3f786f30d5a 0x743ff87fd137a)) (q (w 0xe3c00340c18142 0x3f600e87fd0fe2 0x2fc42108123043d 0x14fc283856f0ada) (w 0x73c0ae84250692 0x3f406087f50bda 0x1e3c37986ad0b7a 0x1ff44de87fb0fee))) (q (q (w 0x2f5432b87ff048e 0xa4c07e40c1803a 0x62c4c681cf0706 0x1ff43ff80c11006) (w 0x122435e87fb137a 0x66417e40c1803a 0x190c07ecc93096e 0x45e135801d009a)) (q (w 0x5740a0802b03dd 0x7408b81238bda 0x1bcc36a848e822f 0x219408a85d08293) (w 0x1b3434f886d1056 0x11d445a867917aa 0x114c1428b76822b 0xa6c36d80070e8e))))) (q (q (q (q (w 0x1e944bf83af06d2 0x16640a484350926 0x1af402686430b3a 0x1b54135818d0912) (w 0x1c5a0a4c5bd0de6 0xad4124873905de 0x219c00f88290426 0x2f540a4817909ca)) (q (w 0x30408b801d022a 0xb8c26d41158142 0x5cc0d380990486 0x2b3c5bb842117b2) (w 0x9ac0c6804d0c86 0x195c12386f30daa 0x29bc3ae414997aa 0x47c21d873b02b7))) (q (q (w 0x21b441588651092 0x1b54135818d0f56 0x26845d641618de6 0x1bcc36a87be82cf) (w 0x119414d86da82f3 0x52415880070e8e 0x174426281dd1456 0x16742cc843502f2)) (q (w 0x1af45ea869f09ca 0x1b54135818d0912 0x125416241498de6 0x13144838cd101de) (w 0x84c42382b107de 0x1e9c00f85851052 0x6345ea869f0292 0x58437986d504d6)))) (q (q (q (w 0x1ebc108886681df 0x63424486bd0d5a 0x3bc37986d504d6 0x16f408b811502c2) (w 0x3be06080a1003a 0x131207ec01d01f9 0x103c5ea869f0bfe 0x1bcc36a84e50b3a)) (q (w 0x168c08d411584d6 0x20c42c9853b0702 0x1b342728599022a 0x9ac0c684890d7a) (w 0x195c12386f30daa 0x90c0c0411597aa 0x21ac10982b10a8e 0x45400f85851052))) (q (q (w 0x9545ea86cd03ee 0x92c033830e822b 0xac415985e9013a 0x8242ce81dd040e) (w 0x20b427282e9141e 0x1ebc43388750796 0x1af45ea8657022a 0x1bcc36a818d0912)) (q (w 0x13432180fd04aa 0x74077826b0142 0x74091409d8182 0x1d0207ec09d0142) (w 0x213c167811f14de 0x7412a886b1062 0x30044d08b10822b 0x7dc08a865f0702)))))) (q (q (q (q (q (w 0x9540508bd50d9a 0x74077809d01fa 0x59c01e41158182 0x21d4416884b059e) (w 0x3f412a80a1022a 0x30400e80ef013a 0x219a04ec0a1124e 0x17c00340a18146)) (q (w 0x1874136849c80bf 0x31b410085450326 0x68c2898ba10562 0x11643fe87ff031e) (w 0x1e3c3fb87fb137a 0x1343198bd50cae 0x7437986d50d5a 0x23c43640a3813a))) (q (q (w 0x28c36a826b031a 0x23e00e86f3013a 0x68c4e98315159d 0x247a060c26b0c9e) (w 0x68429c83111852 0x91c636844b0306 0x219c481823f074e 0xb8417182e50182)) (q (w 0x764265864f0b8e 0x28c135818d011e 0x18cc5ea86cd0cae 0x1bcc36a804d0c86) (w 0x291a047c5bd013a 0x64c2ce80a38502 0x33c0638c6d08ae 0xd540d186470a26)))) (q (q (q (w 0x26f422c87fd0ffe 0x13431987f70ff6 0x7437986d50d5a 0x6443640ef813a) (w 0x190c3198bd50cae 0x1bcc36a804d0bf2 0x3bc2de809d003a 0x25aa00cc08f029e)) (q (w 0x76406084eb030a 0x23c0a780ef0032 0x27402686430c66 0xfa41ef87f08033) (w 0x20cc1a4838307b2 0x1ffc4018647131a 0x1b343fd89bd0ffa 0x1af437986ad17aa))) (q (q (w 0x6404e801d0912 0x740a2886c811f 0x96a077c08f013a 0x3f613581d90182) (w 0xba40d18033029d 0x21c443280ef0062 0x9ac0c680fd0f56 0x1b5404e8019011e)) (q (w 0x1bcc31986430bf2 0x6a200cc01d009a 0x33436f810d0036 0x39c0ca40338096) (w 0x16cc5e4408f91c2 0x5d42e3409d9412 0x14ec17d844a81cf 0xd142158c7a81df))))) (q (q (q (q (w 0x6600c802c822b 0x2e6c20383eb07c9 0x8bc1e687bc822f 0x25fc1f4849308ba) (w 0x1640e38461112e 0x344016411b8032 0x98c32840d18236 0x6bc15381b10237)) (q (w 0x81466485750332 0x745ec8421046e 0x1fdc3c780590b7a 0xb402686430032) (w 0x344537872d056a 0x201c00340d1823a 0xfe425082a30826 0x225c4bf8061075e))) (q (q (w 0x7842308709092e 0x1e3c4de84bb038e 0x6400e87fd0fee 0x122435e80d10e9a) (w 0x28b428b411f8eda 0x10cc55d81b106ce 0x33242ba8199035e 0x108417c82f5046e)) (q (w 0x1e3c02c856b17b2 0x1ab43fd87fd0fee 0x6400e802d0de6 0x2fc41208708828b) (w 0xdbc39682f905de 0x26f408f8145056a 0x1bcc35686d5005a 0x16f42b5801d0ff6)))) (q (q (q (w 0x1d3400c87f70f1e 0x8ec08d40d181a2 0x2f6421082a7040a 0x22b208dc04d0c86) (w 0xe6a08fc1d30472 0x2f64210811b05ea 0x642b589bd06de 0x68c3fb878f0b7a)) (q (w 0x47c37986d50d5a 0x1ff43fd804d0c66 0x346068802d003a 0x5cc0cf81bb0101) (w 0x1343218acf003e 0x9ac0c684890d7a 0x17a040c6f30daa 0x22a41de8bf105ca))) (q (q (w 0x63402685f90c86 0xac437986d504d6 0x16427680810566 0x642b585bd01a2) (w 0x5162e1836e80bf 0x1342fc84e504de 0x1b54135818d0d5a 0x1a0a4c2b30de6)) (q (w 0x13432188a90066 0x64068805909da 0x1b64332861a8067 0x13940a4874702e6) (w 0xac4159805f0066 0x16f42b584ed0102 0x1bcc36a86ad00b2 0xce068826b0032))))))) (q (q (q (q (q (q (w 0xef439d89cb02b5 0x63402685f9003a 0xad437986d504d6 0x13942f0814480bf) (w 0x1af4356804d0bf2 0x1b54135818d0912 0xab2040c2b30de6 0x6641878839019e)) (q (w 0x9040808cc90bd2 0x79c4ae82cd046e 0x1c5c537875b1206 0x15ac040873905de) (w 0x1342fc86430b7a 0x1bcc36a826b031a 0xacc15a82b10032 0xbfc15641018296))) (q (q (w 0x5cc22687a70ed2 0xcc0a5805f0202 0x1b54026864304d6 0xce01680d10de6) (w 0x190c56782270841 0x17e0688033009a 0x190c0d1804b000d 0x28842f0404b809a)) (q (w 0x190417281a10f4e 0x338c3278109021a 0x134321804b10ca 0x9ac0c684890d7a) (w 0xb32025c6f30daa 0x23dc099830f062a 0x1eac1308007019e 0x18cc0d180c1055a)))) (q (q (q (w 0x63402685f90c86 0x30637986d504d6 0xc4406b8115108d 0x2b340b1801b0276) (w 0xb9418a89030306 0x764671864f05c2 0x30443287a70e72 0xad4159804b09da)) (q (w 0x9ac0c6805f0562 0x1642de856b003a 0x6406886f30daa 0xd2019c02d0066) (w 0xca01ac3e9046e 0x249c276404b815e 0x190c00c805913ae 0x9ac019814f009a))) (q (q (w 0x20463e405f8096 0xc5c165892702ea 0x17e4025826b00be 0x16f400c856b009a) (w 0xb4019801d0a32 0x104c13688b68067 0x1ae430d81a704ce 0xbec4c181830bd2)) (q (w 0x2f5432b831f05ee 0x221a025c6f30d5a 0x151405d81470482 0x1c46380cd083a) (w 0x190c45485990b3a 0x18437986d5009a 0x186c2a285a480bf 0x12c02f826d053a))))) (q (q (q (q (w 0x7843848a4100c2 0x195c2b5876d025e 0x6437986ad17aa 0x26f43fe87f70f1e) (w 0xcc40187fb003a 0x171417985888097 0x330c0e784250a72 0x195c18f8421046e)) (q (w 0x72205dcbd50d3e 0xfc43a68bf1006a 0x1cb41778a6f1202 0x200c02580bb056a) (w 0x7401987fd0ff6 0x20443540358032 0x6ea025c09d0f6e 0x195c507801f0f6e))) (q (q (w 0x63424486bd17aa 0x12c37986d504d6 0x15ac01a826b04aa 0x7e00e80330032) (w 0xc7c21082f70735 0x1bcc3568bd50cae 0x12e1598912806b 0x68c08f80350562)) (q (w 0x1ff44de87fb1006 0x642b5878f0fee 0x1bcc356804d0c66 0xc2040c01d0066) (w 0x3f443888650182 0x18cc321801f0102 0x7e00e8033009a 0x182c08c4031815e)))) (q (q (q (w 0x43b48207043a 0x7741a882e9015a 0x167463c841d06f6 0x47401f85930b32) (w 0x31dc55784e5118e 0x6449384ab18fa 0x7c28c814f0286 0x1af437986d50d5a)) (q (w 0x9ac00e80330912 0x190c01880fd0062 0x1464019804d0c66 0x1ed2000c01d003e) (w 0xc4c1f1834906a6 0x27c09640198466 0x6000802c803b 0x1fb43ef84990701))) (q (q (w 0x7e00087d50fd2 0xc2a018c00102ad 0xec400340338fb2 0xcc2af87df1346) (w 0x1e2c3b589ed0d2e 0x14841e880010faa 0x9bc5f840338062 0x12f429285130ade)) (q (w 0x12dc44281990706 0x4ac07084890d7a 0x1f843c587d511c2 0x43f387e90fb2) (w 0x1f944e88c930b7a 0x1b7201fc0330002 0x1254266863504f2 0x1b545fb8419018a)))))) (q (q (q (q (q (w 0x15143ee86170de6 0x1f542de803f0fbe 0x1a5c4e887e70f16 0x1dac01987e5116a) (w 0x2544044403f8002 0x7c23782e904d2 0x1e2c3b5803f0fda 0x27443f387e90fc2)) (q (w 0x1f543f28bd50dce 0x1bcc36a86ad0002 0x55c01984890d7a 0x4aa00fc02d0002) (w 0x53400f40338686 0xe7c0d2401f8002 0x1b9c4d3403f897e 0x12041dc830f0d22))) (q (q (w 0x126406280cb00c2 0xfc3ef81ad0832 0x1c1c3f0878b0082 0xb743f682e903c2) (w 0x7c3b583d1139e 0xb400087d50fb2 0x19ca01fc00102ae 0xb2c2a0839304ca)) (q (w 0xbb42c984250a56 0xa7c0dc82370222 0x17e435e8a1f05d2 0x18432b87ed08de) (w 0x2f540a9804d0912 0x1e2c3ea80bf13a2 0x43f287e70fc2 0xf440f08707005a)))) (q (q (q (w 0x12c401f8001003e 0x7e000814d0002 0x10201fc3e914a5 0x1f7c2af81350762) (w 0x22d419288fb0bee 0x1f541e884bf0912 0x43b5814d0f16 0x2060168521003e)) (q (w 0xe9c13786330a99 0x1e2c4e8804d0dda 0xb43f3814d0fc2 0x7c5c787e90faa) (w 0x1f54040860f0002 0x43f4876b029a 0x15c00f4081803e 0x8dc2be40578002))) (q (q (w 0x1a43f687071412 0x2fc21281530a72 0xb43f2814d07a2 0x1f9c00f8b8f0faa) (w 0x1dac040800100ae 0x1b6c3a340578002 0x1d403780d308e6 0x22614180ee8103)) (q (w 0xeca04ec0010fa9 0xe0c67982c70226 0xb9402083a30672 0x22d45f8869705c6) (w 0x1fa43f287df047e 0xc9404e80010fc2 0x1f7a04fc4bf003e 0x1d2c0ce838315ae))))) (q (q (q (q (w 0x8fc0f38acd0382 0x27441228b8f0fce 0x27c00f80010fd2 0x1d2a04ec02d013a) (w 0x45c29c8165087a 0x8dc11e87070afa 0x1fb45ea8a090dce 0x54c05f802c813f)) (q (w 0x1f5404f800107a2 0x27402b801f0002 0x7c000814c803f 0x4083876a803f) (w 0x1fb202bc02d003e 0xc402b409d886e 0xb9466784fe813f 0x118c2328283037a))) (q (q (w 0xe9c376821717aa 0x2b0411f804101c6 0x1f543c587e10fd2 0x53400f809f0002) (w 0x53402b40418002 0x268458b40578002 0xc60188056813f 0x1cc439a88370e71)) (q (w 0x1f6c04f8056815b 0x15e0188001003e 0x10f4232846307ad 0x3ac3f689a90946) (w 0x1f6c020856b0a42 0x2f54373869f003e 0x1f541738bf10472 0x141a04fc001029a)))) (q (q (q (w 0x1f9c5c785271236 0x1f741a8809f13a2 0x1f943ed84bf0082 0x8dc37a86bf0d5e) (w 0x7c3ea82e717e2 0x15c3a58001029a 0x601680010062 0xe7c149401f8582)) (q (w 0x2018c00103e2 0x17542454041946a 0x402082db0156 0x12fc2eb85f105be) (w 0x202bc00103e2 0x3e4472409f867e 0x124c52281c0815f 0x21ac060c4c509ca))) (q (q (w 0x3465ea869f1062 0xb7c28f83050751 0x352071c0011502 0x5ac16c825104be) (w 0x16ec24580b712e2 0x229414380a50072 0x1dfc066880708c2 0x147463b80070fce)) (q (w 0xe600081e5046a 0x17bc00d82b11739 0x1b7c40380b501f6 0x1d6c4b5853d0a7e) (w 0x14a420187e510a2 0x13432188a911ca 0x6e00386f50d7e 0x2392052cc77011a)))))))) (q (q (q (q (q (w 0x219a046c77d011a 0xe404680a5015e 0x1f2c0478033039e 0x158459f82350362) (w 0x40f2805711c2 0x3d41ad8be88073 0xdc0b483e501ee 0x562046c341057e)) (q (w 0x1c645f884010b8a 0x2f54366869f140e 0x122c00a8c26814b 0x5a404681c301c2) (w 0x229410782870732 0x1c066880708c2 0x43bf87e703ca 0x724253841a811b))) (q (q (w 0x234484875d17e2 0x1b9c4368871014a 0x14ec1c2408d97aa 0x1bd435f80af10d6) (w 0x219c15d8ad8814b 0x294057c00101da 0xe402b808d039e 0x31f40c584aa811b)) (q (w 0xe404689f30a32 0x201cc1cf00ae 0xc04000408d8606 0x2de16b8000814b) (w 0x206ac2db0001 0xc2400040eb85b2 0x3be16f800081db 0x9c207ac01f03c5)))) (q (q (q (w 0x7c0ef40f7803e 0x3f60f2800081f3 0x2080c1eb0001 0x163c00041079246) (w 0x43628f80008213 0x2088c5350001 0x154c00041138ab6 0x45e59f8000822b)) (q (w 0x19d208ccb3b0001 0x7c3e7411d803e 0x4b600f8bb88257 0x2097cb790001) (w 0x16bc000413382fe 0x5162b480008277 0x20a3c1f50001 0x2c2c0004149919a))) (q (q (w 0x55e46d80008297 0x20acc1ed0001 0x21c000415b88d6 0x58600f8472810f) (w 0x20b3c5f10001 0x9cc00041699502 0x5e62fa800082e7 0x2090c01f0241)) (q (w 0x414000417f8bf6 0x41600f83ce8003 0x46a0c0c01f070d 0x7c02f411b803e) (w 0x7e00f808080bf 0x20ac43283971075 0x11d443687ab0efe 0x1bd433b8bd50d3e))))) (q (q (q (q (w 0xe402b88b50d16 0x2b5c259822a8103 0xac4210418581da 0x1f6c3cb85710306) (w 0x118c26287a50536 0x12341da849308ca 0x45c11a81b1000e 0x13d429e853f0706)) (q (w 0x139421281c10a72 0x61e0e78bd50d3e 0x13142498a450035 0x61c3f28829048e) (w 0x73c5ea869f0cae 0xe40c2808101fa 0x1dcc060877c8037 0x73c5ea869f0036))) (q (q (w 0x2ba00dc0810072 0x6e040801b039e 0x10bc29489e50989 0x2f5434f80d10a76) (w 0x1e92057c6f50d7e 0xe0c246849307aa 0x2bc41680a10382 0x73c02b80810036)) (q (w 0xe0c27c401b8072 0x31dc63e88e50316 0x73c00d89f30a32 0x6fc0cb401b80ae) (w 0x7fc1008bf08073 0x2644e8859c80af 0xe2040c0c3012e 0x6e00d8169022a)))) (w 0x1e9204bc3830525 0xbc63080150bfe 0x83c1cc80e106b6 0x5f)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,86864505872414),(3,86),(6,94018043199622),(8,98967590600851),(10,14161666199),(12,7261726632733512506316502441189414),(13,8855423550362210951214),(14,76171219020327889567080642),(15,61479310108599041639634240620764323858),(16,119307615756342),(22,114),(23,39881282246199821629187727184876331040),(24,129207314800686),(25,9335133493865161072834),(26,170159794741746027358635914324319280578592),(28,98967590617134),(29,1085496717980836020),(30,68725584298016),(31,113804889907271),(32,1392786),(36,58830448975883),(37,487302960712060675306537977972070140919842),(38,432),(39,136127736174303901696204015106241329184774),(40,57494912166266088324134390370190745626),(42,725166961315684491),(43,3020251168),(44,139104395567159),(45,7564011833272793464977),(47,170160293283381512756893767246558787788817),(50,1139543212648005808),(54,6774572423738324184470014956683287),(62,53175408126124311449108911534423597103),(63,23575750736072334194589702),(64,13651644520081872052243),(65,131952066846832),(66,927820691297132586),(67,711648458804830238),(68,7464236253309738527827062205841442),(69,70729835063185730029289519),(70,16980091061),(71,76473413581743399106052290),(72,88521357533323),(74,1657386792527921199),(75,113810862596142),(78,1135026958233944096),(79,1925166),(80,1080992561147805795),(81,517967838720729139),(82,12685058205),(86,846816880929112274060475301910),(89,20605366676720917908702815054700265506),(90,1837523629521952844),(91,12617924778),(93,596724882110649328405020262432),(94,12987588811659330912368),(95,14563565622),(105,1823983689890258962),(106,1540266),(109,106394770266964405961097232),(111,12987588775372493914191),(112,116561924391106),(113,1053962723153756206),(114,3948067152569081397327),(115,166042362306595),(117,1540274),(118,16980091037),(119,1458346),(122,1342130966025822218),(123,1378131176279400466),(124,1342097980676988938),(125,15089589791726120427526),(128,11611234443),(130,7342497225312352008637223834566662),(131,1515701),(132,16980345013),(134,1138734),(136,1139539360531693615),(137,8670987648019867975726),(139,16980476085),(140,16979935389),(141,20605366659375550820011961340053946396),(142,30225064158939170161885194),(143,11142315362309238022189),(144,1342132619454013450),(145,1053962173464961070),(147,47834259308566),(148,6936868843000473018281953585455155),(149,30225396227355194209665034),(150,91284894117780385517895718),(151,16980025522),(152,247724370401951767),(153,76473192040630392691146799),(154,1288047087694594070),(155,2089335804690251615226250368565254),(156,19109680905698101652654307808546906138),(157,128654806958127),(162,12617703571),(163,1925259),(164,16980000925),(165,139103993348269),(166,442401),(167,704545),(169,139104395919438),(170,55497297295264956514134079960275738651),(171,12617769107),(172,132506923581613),(173,9335110974765834608793),(174,1053962173465280683),(175,9335115471219307643074),(176,16322417255883433553510406),(179,1135039063265132590),(180,1482922),(184,1085454930632097825),(185,15772180526),(188,873792345753042990),(189,409868250168680467),(190,873792345753075846),(191,16174653486),(192,56826829551951518652840163652401324054),(193,14905419600110310195234),(196,14026506272),(197,4612203994514123972650),(201,264949393471234821048244518918),(213,1787947744971800582),(215,11275657350),(219,891425031278863905493223014470),(224,58830449360938),(227,1139543211373093022),(230,12987070839973460172832),(240,132505043869742),(252,1053936882281431087),(254,119310703411353),(263,120410416431298),(268,1139531116342476994),(281,1085484072456282306),(282,98967590625448),(291,1441214006856851488),(294,67792656246367373371678969058812035106),(295,120410080870557),(297,132503030800430),(300,72845750386416459283898513),(314,873796744672075910),(316,1841990940500246534),(317,12081062034),(325,9335137998013873062076),(327,16443138194),(328,48384350666774),(330,121510599196879),(332,9335137998015014060238),(337,1747451636638908488),(338,34156139364758386114945066),(340,98967926169768),(348,111832242766699426004688923),(350,7969808679346547925142),(351,954878033860771985),(361,1837523629186318408),(366,9335137998013537468494),(375,10671562897),(376,8892285520462151696560),(377,193528072994848),(387,1085496716705767618),(389,129207314800834),(391,1751918947952836614),(403,1080925486978555926),(406,927828391502405671),(410,1925315),(411,7261870192064704909931283600498710),(419,65890700316498841330507798),(421,391856603189739542),(427,12027664488512367419398),(428,65892286858094620319531040),(431,13423403142),(432,623994323392473578751310618656),(433,23576673127328011427905546),(434,479173070185665277520967287650713998712859),(437,1751943688910815250),(438,93699351326417599825436694),(439,4126125166682962754164105734556009662746296354),(440,1002817873374779577945752330262),(441,15637995654),(442,8634062628074833469578),(443,113812741693515),(446,10201383001),(447,117269752556261899925921871),(456,76171182054774997659156510),(462,193140409412957761349448032266),(467,62126165450784),(468,1053962723422486666),(469,1053962173263995018),(471,1630361895557537869),(474,594273484366381774987793268767),(475,15089792455358753685514),(477,9335115465721481019453),(481,8855491084563197567006),(482,14942272545964605792262),(483,981868287690743863),(489,255045873156951779398740230154),(493,3691241495),(496,114363102478407),(511,411077715827796721407849408258558233034758),(516,19109822904840388723010964683852341270),(520,2028466291749516060052333485178886),(521,14351814606019314769930),(527,61151628041264717849776154984055431200),(528,3758489632),(530,517973337956999210),(533,14228807826),(535,8634004031248475471914),(543,1053962723153559690),(546,30226429398166602210934808),(550,203417369329699),(557,8043708220888427716633),(559,1540278906820018198),(566,15052993574142812094489),(572,1080962878159519856),(574,8080191877072380379178),(575,1558296054712647754),(577,1558296054712582170),(578,9297870667658014490654),(579,11437499269896189689875),(580,416),(589,409870998947733530),(593,1585335793613381664),(594,12683968544),(599,139103993290957),(604,465522895143708307142464802077541291606022),(607,227),(610,1585329197416046624),(611,4026990623),(615,34760565381070958293868591),(616,12618090908207934595091),(617,11843796032024276631574),(621,247603725516224686323537100806),(628,563014282167058464),(630,1139543208419901470),(631,16617195866965004757603847772827697158),(637,132502560841774),(641,11409604654),(646,132503030603822),(652,15704342561),(665,409845160357314579),(674,63229100089351),(677,13429734148749316948012),(679,684596077466869831),(682,72846451538343741617324062),(686,202317723639887),(691,1135037413930401964),(701,202317723639856),(702,1085497266461343889),(712,267919560966108526460150633889908909287297848044683295),(717,4594110059563465895698507691254160013154926598),(728,4169446102449443758159),(730,1053956123802296367),(732,113254932422687),(736,96768298631214),(740,65890700316498842874019871),(743,846785747288953183204089978911),(745,1282428976983931286263464048971205446595592198),(749,1080943079433035808),(751,10604445719),(753,13355960682153647882282),(756,14315123789751604543522),(757,1080943079164600352),(761,3449143),(763,3514655),(766,932325396476641326),(776,1085489020795371696),(777,1612416773058781222),(781,108816532138533191453835302),(788,3186987),(791,2213825487468602114080),(792,3481903),(795,3186995),(797,83572547854352),(799,1302551),(801,3547447),(803,13208332681418425950255),(814,3547457),(828,3514703),(837,3514711),(839,1657386792527724591),(842,1135026963468754974),(843,3514715),(844,3691380761),(848,3514721),(851,1080944184179867760),(854,3449191),(855,3481959),(862,3416427),(863,3481963),(871,131955691233424),(872,1139542662825083061),(873,3416435),(874,3449203),(879,10551929453568162258970),(882,396364600662482975),(884,130304208887976),(885,68727262249052),(886,62126433886240),(888,50032946708506),(889,420),(890,424),(891,4243215057748501389391),(913,1135020366264647741),(948,517972787932479526),(951,9298212975317508284491),(970,481935743771099215),(972,927821796849270862),(976,981864992377716826),(978,6174670880),(982,563012083009577008),(984,120410483581133),(988,1135006073687965820),(991,13651644576718465384498),(1027,986336702744494102),(1049,13577366650333239574575),(1050,24832065637),(1065,98967590600806),(1091,68722698223645),(1099,5906235424),(1102,113259898937422),(1103,13356379571894910541922),(1105,13893214406),(1106,128653061865561),(1108,3547423),(1110,11142297321521979711530),(1112,1441214006924009504),(1114,428),(1117,132505043869767),(1123,111829881547431942942285874),(1130,307042983687456028022492430370),(1134,1134987379708313724),(1143,3416445),(1158,8633787858466026315806),(1159,1134992878205534240),(1160,106394770266968804477763616),(1161,59485224696296469153607600217912557602),(1162,1080983221473689744),(1171,1302561),(1173,9298140884735168348190),(1177,10201784459),(1181,114363102060679),(1186,131951059410991),(1188,1139543212648317098),(1192,1612345298024603689),(1195,11208482951),(1202,132505044328583),(1210,79168461463583),(1215,6174736416),(1217,15089999657227509891106),(1218,68725584314442),(1222,13356005721448725102666),(1225,12618500774807896514642),(1231,1657386792527913033),(1232,10671595665),(1233,17594266632214),(1235,7870515857365382719099762496520224),(1238,68725584363552),(1242,1612416773058781282),(1248,1135039612953682121),(1256,128650578780214),(1260,11806425144171730042905),(1268,138548934918205),(1271,916146359275120907338318757918),(1273,131951999451169),(1275,1135039612953428137),(1276,9298240006267967594703),(1277,9298240006267967471818),(1285,1630431714076123171),(1296,29922832695026112912244742),(1299,130305953980587),(1300,716155363745538102),(1311,8634067138824843673804),(1312,1441182120080048145),(1315,63779392733266),(1318,113260301303855),(1323,129206509478033),(1324,132505044304017),(1325,130306088231117),(1338,14020966716625668972576),(1339,14315123789751940145186),(1342,14905419600110645796898),(1345,98967590600758),(1352,10671562899),(1359,14698619093),(1360,1053962173465280650),(1367,10604380193),(1369,175934544412704),(1371,873796744135131270),(1376,131955220422710),(1379,11031603344631304355874),(1382,26391433527334),(1388,14698496146),(1399,113260302041135),(1407,810742502202261534),(1415,131955220422673),(1416,138553096110173),(1421,873796744672002182),(1435,8892141388778314014750),(1443,87421443252359),(1445,9298244509314483322985),(1448,1053962173464789126),(1458,927828390495969310),(1469,1053941280395296874),(1473,113254932537383),(1474,7600716163088030679087),(1480,8043483057952845250653),(1485,1085495067438088337),(1486,11437373169657520111647),(1488,1441214007192444960),(1489,10671562887),(1509,1067482318263410859),(1514,413),(1516,4026990624),(1518,8634058125025498710151),(1521,132505044066449),(1528,4026925088),(1529,11878760480),(1533,62128313196576),(1535,1080977170870698031),(1540,119852807479319),(1543,1134957139782451232),(1551,9298240005716868702286),(1564,108203104088588605979025455),(1569,10604445729),(1570,1135039057962598493),(1571,138548666663001),(1573,113256543150111),(1583,131951596798041),(1585,85772108242972),(1588,1585329197147217937),(1590,1360149213027319846),(1595,10604478497),(1596,113260301500449),(1598,10604036129),(1602,76473450416684750496833712),(1606,109412029908202684592807978),(1609,14698537099),(1611,119310971953286),(1618,70730204155700334916419614),(1622,119857371365409),(1624,1080977170870444062),(1627,1932106368723574816),(1629,131948911910951),(1633,11812552750),(1635,9298244509318241714383),(1636,11812519982),(1638,113262785183791),(1640,1585317101915709472),(1657,12765664862997775466522),(1668,107212048482320)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577394 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x38200dc01b0059 0x2be11989650f62 0xe60bf81690071 0x2a7c0578233192d) (w 0x3c448740af838e 0x306052829702d6 0x3cc0b68125121d 0x9406080eb051a)) (q (w 0x16dc66481af0052 0x16242c3823507d2 0xe40f0817f13ee 0x311c4438c62804b) (w 0x177c0b681250522 0x1294075828d01e6 0xd241b9802b004e 0x16b42dd858307ca))) (q (q (w 0x8dc12982a9020e 0x2a7c2b3805d004a 0xe4057801d0686 0x324c04f800702fe) (w 0x784557801b03c2 0xefc51f401d8036 0x146c6428587091a 0x3ac097801104a6)) (q (w 0x144fb85c08023 0xea405584270022 0x460bf810d087e 0x2ac07582e117e6) (w 0x6c08683a9087e 0x42012c09f003a 0x740128aaf0a1a 0x3322008c01b013e)))) (q (q (q (w 0x62c3f6401b97ba 0xd24550401d8fca 0x9e2ae8824804b 0x572014cac10139) (w 0x32343ed40398692 0x20b202ec7e50fbe 0x276433884b191a 0x3022055c2010641)) (q (w 0x22d44d1869719e6 0x166c42540af800e 0x8dc09384190f3e 0x2a8400b801b0692) (w 0xd1c021846516a2 0x1b5441a8bd5019a 0x5243a540178de6 0x1f7c46380ff04be))) (q (q (w 0x1c08680170fce 0x58200dc6f30daa 0x274420c88c70146 0x314065878b0fce) (w 0x4d436f80471812 0x22a4003801b015e 0x6e37986d5009a 0x97c094803901dd)) (q (w 0x1dfc3bb89ef0832 0xf441ac801b0ed6 0x1b5445a868b000e 0x31a200dc09f0de6) (w 0x1fc13c86f1016a 0x314065878b0fd2 0x4d436f80471812 0x1344548007015e))))) (q (q (q (q (w 0x1b5441a8bd50d3e 0x6c01640398de6 0x12fc08681128037 0x52415c81c08087) (w 0x1b54415875109ca 0x282c0aa407f8de6 0x1a7c1f78bfb098a 0x1afc45a867917aa)) (q (w 0x73c03f40a38dea 0x1d4407680d51052 0x1b3401380a280ff 0x1644423402797aa) (w 0x1fa2051c8231096 0x1fc1b288670b9e 0x28c20c80ff089a 0xed4028846508c6))) (q (q (w 0x1abc36a8007106a 0x1a7c33c868b0d2e 0x22d437a86f31152 0x6c021804d17aa) (w 0x15c07c40a3805a 0x1afc6468629008a 0x1e9437a802d06fe 0x32c43bf8777112e)) (q (w 0x28c3bc87730efa 0x6e008801b0086 0x62c4c681cf012d 0x211c424884f09ca) (w 0x59c37a86bf1096 0x1ac40db4043897e 0xa8a02bc413073a 0xa0407b83890c6e)))) (q (q (q (w 0x26342cb846508c6 0x27443f68c0f118e 0x5c08587e90fce 0x20d401c83590832) (w 0x4341e88043000e 0x1bcc36a86f50d7e 0x227a00bc4bf02ce 0x1dfc1e1890d07d2)) (q (w 0x1afc3be87851256 0x5c25f81670dea 0x5e016801b0022 0x1dc01cc17b0209) (w 0x20c43b784e500e2 0x59c427886b10e2 0x10e37a86bf097e 0x7fc151862901f1))) (q (q (w 0x14ec3d6849f133e 0x128c26280710316 0x210c42588471092 0x2f54366869f1046) (w 0x28e60f842e812f 0x28c1f7809d10d9 0x117c1ea8362813b 0x334085810f08fe)) (q (w 0x5d400380510832 0xf424c8b0f013a 0x1a5c35f8043012e 0x1bd401488a90d16) (w 0xe440b3804d116a 0x6c00b802d097e 0x54400040178022 0x9045f84001802e)))))) (q (q (q (q (q (w 0x842e48006802f 0x13b40a9802d08c2 0x40bf801107a2 0x862a1811c8037) (w 0x17c14e80250ed1 0x213c38884e50176 0x1ddc3cf88471092 0x1ee2012c10d03c2)) (q (w 0x8dc46a89f704fa 0x15ac26384210416 0x82c00b40298f6e 0x7041c4802906de) (w 0x1bd4357856b084a 0x21843db86f30daa 0x1974520887109ca 0xac40954017809a))) (q (q (w 0x330c11b8bf10842 0x29040308017039e 0x5fc430886b0e3e 0x159a00bc04d0cba) (w 0xa60bf858914b6 0x10e27b84f50dd5 0x17e20c84150889 0xe0c1d58985075a)) (q (w 0x1a64021806187c6 0xfa41b48029046e 0x5c4d68499007a 0x18200bc1e1021a) (w 0x25fc1fc83e9056a 0x1e1437f892b0176 0x1de43be877f0d2a 0x7840868025002e)))) (q (q (q (w 0x404f801b0022 0xbec4c1824c802f 0xfa4014823717e2 0xf41fa895114ea) (w 0x1c1c05d89ad0932 0x1f9c3ef89d10fda 0x5c3c587e10fca 0x1bd432e86e70d5e)) (q (w 0x440f0804d17aa 0xb4000809f0036 0x5e00081e1155e 0x6040db80fb0d71) (w 0x1dc1a884e50696 0x1e7c42388491812 0x1bd4357868b1046 0x14437986d5106a))) (q (q (w 0x1a5c02688a9000e 0xedc05a401b916a 0x1fc6688993089a 0x1064085810f01fe) (w 0x1a2c5ea869f0036 0x14437986d5106a 0x1a5c02688a9000e 0x5fc2b584ed116a)) (q (w 0x15ac00d4025805a 0x151413c401b805a 0x14405a80490216 0x26b401e83af1042) (w 0x2094418882b09ca 0x13445488290f2e 0x1bd435f88b50d2e 0xe2014c02d0036))))) (q (q (q (q (w 0x21ac438876f09ca 0xe603886f50d7e 0xbec37587950a95 0xb4c4d385a1082a) (w 0xf1413c830f0d8e 0x10c1f681390216 0x1dc01c8499007a 0xa4505807119a2)) (q (w 0x1a7c026865d0ad6 0x1bd435f8bd50dce 0x82014c01b005a 0x12644a8852514ea) (w 0x17405d838b00e2 0x1f9c4e887db0fda 0x6c01487e10fca 0x2f54373804d0cba))) (q (q (w 0xb437a86bf0d5e 0xfb415a805e8037 0x2ec652897f0946 0x1a543c287731256) (w 0x1de43be877f0eee 0x2f5434f801b0ed6 0x40088025005a 0x1b92000c09f002e)) (q (w 0x394043835109b2 0x31f46568aaf18f2 0x40a7814d0a32 0x6008809f002e) (w 0x139466389b507c9 0x5e04f81228023 0x1afc45285e306f9 0xb400386f5100e)))) (q (q (q (w 0x140c2fe81cf1522 0xe0c05c80311926 0x6e0008141041e 0x124c00d81891275) (w 0x40a080150916 0x4341ba81788037 0x6c04f800101c6 0x201c2a7889c8043)) (q (w 0x2e4012c007024e 0x2e8c1d48141081e 0x6c04f80210006 0x119c22d401b8002) (w 0xa60a080008043 0x2b406b81790081 0x1c01080290172 0x6c00b88b50d16))) (q (q (w 0x2b2014c02d0002 0x2e401680318042 0xa43458ba30282 0x40038017116a) (w 0x36401840178036 0x4f4000401b8172 0x1fa2000c0170286 0x1f9a00bc7e7003a)) (q (w 0x22b4196401d80ba 0x1a014c23f18da 0x22b4014830b06b2 0x35201cc001047e) (w 0xb8401c8043839e 0x1bd4318807b0dda 0x134400f40398002 0x1b3404a82a50a0a))))))) (q (q (q (q (q (q (w 0x18c4636823f17aa 0x3141b840498dea 0x124105818307a6 0xa0c37a863118da) (w 0x15ec03786ed074e 0x10c5ea86cd047e 0x1f7c54180070362 0x1f943ed830b0296)) (q (w 0x16f425f807b0072 0x1b4c45a868b0bee 0x1bd431880e70912 0xe600086ed05c2) (w 0x1261008ac70259 0x1dac0d188ad048e 0x195c29080390efa 0xa0c37a863101ce))) (q (q (w 0x8fc2bd86ed074e 0xe60008bd50d9a 0x23c15f80370115 0x1c1ac80331926) (w 0x22b401487390e2e 0x18c4034807b039e 0x195c4ec823f0dea 0xb8406a800117aa)) (q (w 0xce00080390dda 0x1f7c0e7809b08f9 0x20429980d51346 0xcc4e887e7003e) (w 0x39c24486d30b7a 0xa0c17086f50c62 0xe400086ed074e 0xce02188ac803f)))) (q (q (q (w 0xb8400f877d0ed6 0x1bd431886ed047e 0x2b1c090401f8002 0xffc5f840378406) (w 0x14cc1588a7d0073 0x6c40668b9d06e2 0x52c4258479000e 0x17cc5ff80750616)) (q (w 0x1bd437985f70c62 0x21643d784bf116a 0x465d87e90f02 0xbd40c94051803e) (w 0x2f6411d80810192 0xdbc08d8421064e 0x18c435780b3023e 0x122437a87690da6))) (q (q (w 0x32ec02880a110da 0x21643c087e910ce 0x42de801f0f5e 0x211c1e28182803f) (w 0x27e44d182fb00a3 0x22b4014813110d6 0x195c12386ed159a 0x15ec03a83a70562)) (q (w 0x39c5ea86cd047e 0x10c014c6f50c62 0x17625f86ed05c2 0xfcc1c185d308fd) (w 0x27ec01e849907ee 0x29344fc8a570fbe 0x1a4383807500de 0x1743c587e10fda))))) (q (q (q (q (w 0xf645a8697097e 0x11402ec62901e9 0x31b417d82f70bd2 0x1e140d186ed048e) (w 0x1d943bc877d0ed6 0x1bd432b8631007a 0x21aa01ec52117aa 0xcc02fc8650112)) (q (w 0x1bb41d380e705c2 0x18c45ea86cd047e 0xfc52640338dea 0x20cc4c682290ed2) (w 0x1fb44e880170fce 0x122435e80330fca 0xce01e8bd50d9a 0xf613182b1054d))) (q (q (w 0x29f45f882fb0259 0x5ec0d580d30c56 0x295c42589fb0706 0x2ffc03a806f13f2) (w 0x1a438d88750a42 0x18c442c87810f5e 0x12c01a403f8dea 0xd6050886d023e)) (q (w 0x1abc2f9803d007e 0x32ec37a86f30c62 0x21643f4886710ea 0x12fc00f80330f5e) (w 0x10c636401f8002 0x3b437a863113e6 0x53463e81a318ee 0x1a3c26b85cc8067)))) (q (q (q (w 0xc5c1598045006e 0x68c03e803d18da 0x1d943bc877d0f0a 0x27cc0a6852102a2) (w 0x1b3432b848911de 0x17cc37a863117aa 0x2d9201bc0010de6 0x20cc4c6834906ee)) (q (w 0x1e1448681a30ed2 0xdc0a8877d0efe 0x2f5435e86cd0066 0x5340a780010912) (w 0xb7200fc01f13e6 0x56401d84ed00f6 0x2f8c41540338002 0x1c0201bc71916f6))) (q (q (w 0x2cc29c87970afa 0x30e43b4842509e6 0x1ec0348237006e 0xdba01ec1a3115a) (w 0x139461c811f09e6 0x1a411280370842 0x15ac01e817500f6 0x1b5437a86af0c62)) (q (w 0x2f8c62540378de6 0x214c01ec0690e2e 0x16f402c80370097 0x2fc03d8152806f) (w 0x1642764037806e 0x401980370ed6 0x136a019c01f097e 0x7042a28543008e)))))) (q (q (q (q (q (w 0xf6c1564037884a 0x437985f30346 0xd5c0de8b9c808f 0x191c284861b06ce) (w 0x101c06d40598346 0x49c003406187d2 0xc2c03083e480fb 0xacc53b803880c3)) (q (w 0x1adc337805909e2 0x15ac0698279061e 0x1ec318806f00ea 0xaac023826304da) (w 0x17cc37a86af07b6 0x5dc00081a30de6 0x564000804b008e 0x10a01cc4bf003e))) (q (q (w 0x8f41908acd05c2 0x2f8c37f8bd50cae 0x1e9403688968087 0x1dcc59b855507d2) (w 0x1de43b2804315de 0x19e40d1815915fe 0x7c01c877d116a 0x93a025c001097e)) (q (w 0x121449580ef0a5a 0x15542c383e90816 0x97c0218aef166e 0x1bcc2f9804b055a) (w 0x1df457f81a30a36 0x12fc00081590072 0x1f201cc01f0066 0x13942ca87191176)))) (q (q (q (w 0x9e435b866f00b2 0x11c0bb826d01a6 0x1bd4357856b07b6 0x1ec03a86f30be6) (w 0x10e000806900de 0x9fc4a88193006d 0x268c15582ad0136 0x30e43b4836700ae)) (q (w 0x20c4412879709ca 0x1ec03780431056 0x1abc2b581a300ea 0x437985f30dea) (w 0x86c37480d4806f 0x214c20382570b12 0x1a401e88290e2e 0xde000803700f6))) (q (q (w 0x13a4245840f148d 0x24ac2428525095a 0x441f383e90706 0x1bd435f86af0032) (w 0x1df448687850efe 0x645b280068033 0x68c32380198692 0x1abc01b877d121a)) (q (w 0xcc00080390dea 0x2f8c5264037803e 0x56454180690e0e 0x101c00840398ed6) (w 0xe43f38a4d12ea 0x1f943b586f50d5e 0x12fc0008033006e 0x29642dc4011803e))))) (q (q (q (q (w 0x165403e8349155e 0x9e435b866f00b2 0x1d403d806f01a6 0x17cc156817704da) (w 0x68c37a86f30d5e 0x534066856b0002 0x31f400f8011029e 0x7f412c40338022)) (q (w 0xec5578c771886 0xde25f815915fe 0xd241f28407155d 0x1dfc26787690ee6) (w 0xcc3be81a3006e 0x4008814f029a 0x73c0b44011803e 0x11c12f812e803f))) (q (q (w 0x1ce4287815a8067 0xcc43389d9012a 0x195c00881170a72 0xce0008bd50d9a) (w 0xfa014c4bf0051 0x73c01488670346 0x9f425f803302d2 0x17a2014c0010022)) (q (w 0x124636403380ba 0x8fc37688b10566 0x1de43be87810346 0x4413e80290eca) (w 0x1bd43188bd50cae 0x15da014c5210002 0x16ac29c85bb0a1e 0xf4a01bc2af022e)))) (q (q (q (w 0x73c1c18c6d02f6 0x1fb40b489fb05f6 0xc2c52b87df006e 0x22c40378a4d12ea) (w 0x2fc3f4823f0dda 0xa43f087e50ed6 0x195c008827d097e 0x1bd43188bd50d9a)) (q (w 0x23436840298002 0x1ec1ce8408806f 0x13cc0ed81750a26 0x1bd43578c3906ce) (w 0xca01cc1a30ed2 0x15ec100803900de 0x22c407382b318da 0x1b3432b823f0dda))) (q (q (w 0x68c37a863117aa 0x216401a88748067 0x68c01b80330f5e 0x1bd4357863104fa) (w 0xb84368805e8067 0x219c11f86ed1162 0x1b3432b80330f4e 0x2642ce403397aa)) (q (w 0x15140c9826d055a 0x68c61c851318da 0x1df43c0877f121a 0x18c413e80330ef2) (w 0x1b542f986f50d5e 0xf843b440338de6 0x263411483e90706 0x1b443f680171066)))))))) (q (q (q (q (q (q (q (w 0x1f9c37682e1149a 0xcc3f287e913a2 0x1bd436686bf0052 0x5e008800117aa) (w 0x142014c1a31599 0xbec41481350616 0x17dc0d0819b0262 0x22d45668bf100f6)) (q (w 0x1e9c008827d0002 0xce435877d10a2 0x1bc0698413090d 0x29dc37985f3044e) (w 0x9f4000803314fa 0x1df442887a70022 0x45a019c011003e 0x4401980358aa2))) (q (q (w 0x2acc05b4033802e 0xa40e7804704be 0xe60008bd50cae 0xee5cd861300c1) (w 0xd241368a210c8d 0x4413e8061008e 0x8e411d806f00ea 0x1a8437a86af00d2)) (q (w 0x5c0198039116a 0x9b41b6403d8002 0x29f453b80d30826 0xe401e8797104a) (w 0x1bcc2f9801104fa 0x4019806f00f6 0xf606184868073 0x400fc01f0051)))) (q (q (q (w 0x15f42038bca807f 0xab406380068087 0x10c3b9836b04da 0x8f453b86ff02d2) (w 0x4413e803f046e 0x1bcc2f981a3002e 0x1de43b280010066 0x8dc01440398072)) (q (w 0x2344a48065039e 0x12fc00080330072 0x4b2019c0170022 0x5ec1e283d30c5a) (w 0xf8c24c83830906 0xbec18584070fbe 0x1c1c03a806f149a 0x148413e806917e2))) (q (q (w 0x1a5c3b587e10f16 0x437a8631116a 0x89c01d40398fda 0x8dc0348707149a) (w 0x1dac00b80110072 0x1bd435788b50d42 0xd400080330fca 0x20e2019c0170022)) (q (w 0xbec0c180d309a2 0xd242108bf10566 0x20a438b840707ca 0x9f4000807b00d2) (w 0x21443d388b50d16 0xf4069403590d6 0x9f401a8a7d044e 0x1bcc2f980170022))))) (q (q (q (q (w 0x1df442887a70002 0x42414a8152806b 0x1a44148717080e 0x443be803500f6) (w 0x3d201ac001002e 0x1ae402c84e50156 0x6ac13c862b0cde 0x15ac01e807500f6)) (q (w 0xe602281750346 0xe43bf80190ed1 0x1abc5ea86570052 0x68c37985f30dea) (w 0x5c0198001006a 0x28845a585088033 0x1d4037823b0472 0x1abc13e8191007a))) (q (q (w 0x68c37985f30dea 0x8e4489403b846e 0x1d943bc890d0476 0x4413e80190076) (w 0x1bd435780170ad6 0x401a81a30066 0x64401c84ec8033 0x1abc5ea86570052)) (q (w 0xa637985f30dea 0x42403d861102a5 0x8dc0c8800109da 0x4401a80190052) (w 0x1da200cc001002e 0xe0c1a4852b0452 0x25d420383e307ca 0x1f9437a86bf149a)))) (q (q (q (w 0x643f389d10ed6 0x5e00080170066 0x534000801f18f9 0x2e7200cc011002e) (w 0x68c37985f30636 0x5340a7800118fa 0x7f415e401f802e 0x31dc05280b100b6)) (q (w 0x17cc15580b90bbe 0x8f418d86f30dfe 0x400f877d0346 0x5c0a681430022) (w 0xcdc22f40118032 0x660be8040802f 0x44200fcb1b0221 0xa6001800504f6))) (q (q (w 0x409e80910265 0xcc005801e8067 0x401480110002 0x3ac17085da803f) (w 0x1458d402984f6 0x4014800b0222 0x32dc5c140298022 0x18bc24980338cb6)) (q (w 0xb8424581cf0642 0x2adc0a280a901de 0x20c0a08001047e 0xd600881470032) (w 0x8fc5d080330c5d 0xad4269831e8067 0xcc39e87e918be 0x10ac170848b0926)))))) (q (q (q (q (q (w 0x57c13d834101d6 0x2e40e78a27022e 0x5045a3804115b2 0x42578035000a) (w 0x502019c0070022 0x4400c80358036 0x55a01cc8b50d16 0x20c5d0803b85c2)) (q (w 0xcc026865d0072 0x440038001028e 0x7e01b801e8067 0x6e45a868b0035) (w 0x5ba00fc033003d 0x2c6c00c81491522 0x212019c011027a 0x1401ec041039e))) (q (q (w 0xce00081470066 0x251401980370051 0x4f200fc001003e 0x7e2014c14100aa) (w 0x4ec020827b0322 0x20c01d86ec8067 0x1c8c20f89e8806f 0x22d435086790dda)) (q (w 0x37a01dcbd50d9a 0x1a8401d882d188a 0x59401c8475116a 0x645a3813d000e) (w 0x42908147006e 0x6200fc01f0022 0x400880370052 0x1e640e686a68073)))) (q (q (q (w 0x6a01dc7a111ba 0x140a08007087e 0x4400f80390006 0x10413a80ee8037) (w 0x25140088085039e 0xf200fc0010036 0x6c00f8005128a 0xf1c3ef401b8002)) (q (w 0x16d200fc00706c2 0x6402081470202 0x401b801b0002 0xeec37640378022) (w 0x8641d580bd0a5a 0xe600089a1080a 0xabc1bc828f0b75 0x17ac48a840d0292))) (q (q (w 0x4f4000803902de 0x228c1f380110082 0x1b3c017801e8073 0xe448781650bd6) (w 0x22d4350893b07d2 0x54011802b027a 0x144ab814101b2 0x4400080370006)) (q (w 0x4f400840158036 0x2b6200ac0150286 0x6e020801900a6 0x1c3438b84cf0e31) (w 0x7600e8085047a 0xa400e81cf0081 0x122435e8019028e 0x44000801b000e))))) (q (q (q (q (w 0xdf400b8a288037 0x944038451113a 0x22d434580070172 0x1bcc356804d0c86) (w 0x4400d8a910282 0x13bc23f40178002 0xfb437b84190932 0x1ce439a8741019e)) (q (w 0x2444392872b0e62 0x1a5c34580210062 0xa6400ec8b50d42 0x133c39d401f897e) (w 0x1efc010872b0e72 0x8600386f30daa 0x8412f81110039 0x1bcc36a8835003e))) (q (q (w 0x24c5488007002e 0x44000801b0016 0x51c00c4017802a 0x119c19b872a8033) (w 0x94403889d06fa 0x1ab40268643000e 0x44000863f0de6 0x6e00880171746)) (q (w 0x6c45a868b0069 0x5e0088017000e 0xd041af8a590c75 0xc8411b823d05e2) (w 0x35c0a282e117b2 0x5400b80110002 0xc1c0a0804d0cba 0x4400a80170032)))) (q (q (q (w 0x2444076828a8033 0xfa40b788b50d42 0xac49d800714b2 0x50409e830b01b2) (w 0x5c008801912ca 0x2adc0884007802a 0x3a40a940198002 0x4400c813d1266)) (q (w 0x1c00a801707a2 0x4ea00cc0110282 0x6e0008c93156e 0xd7c58882f307c9) (w 0x1a8409e89c102c6 0x4ea00ec0dd116a 0x400e800b014e 0x1c00d80150032))) (q (q (w 0x440a08011002e 0xc00280328017 0x249c00080070016 0x24000c02d0022) (w 0x1619980008007 0x2003c32f0001 0x4c0004009801e 0x3e19880008017)) (q (w 0x2008c7930001 0x2c0064013901e 0x2006c0090006 0xcd40004015999a) (w 0xec08c8b90802f 0x3c24840198f4a 0x104c027401b800a 0x9c09a817b06fe))))))) (q (q (q (q (w 0x53c5fd87a519a2 0x6c405838b01ca 0x17dc350807100ee 0x1a9c40283ef116a) (w 0x5cc40b8771102a 0x40098011002a 0x5600580030012 0x1a841f784910031)) (q (w 0x3440286a7116a 0x400580030012 0x4da00cc00f000a 0x53c03c813f0172) (w 0x205440280190286 0x4400a84911016 0x3c00280010026 0x205c2d88808802b))) (q (q (w 0x1244405801502e6 0xc40286a7102a 0x3c004800b0002 0x13ec6844015800a) (w 0x20143b8806b199a 0xc000800d002a 0x126c08182788033 0x2684397874f08da)) (q (w 0x202c402814f05de 0x4c00880190922 0x6e00780050002 0x104425c84d50f29) (w 0x20541a880e507da 0x1a2c248880b19a2 0x5c40b88b50d42 0x40088013100a)))) (q (q (w 0x249c002c00f000a 0x2e1403980790036 0xc00488050032 0x12005c0010016) (w 0x3424033806302e2 0x64005880909f6 0x40048805002a 0x1c1f38003001a)) (w 0x1e 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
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
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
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
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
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
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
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
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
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
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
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
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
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
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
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
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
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
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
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
  have u121 := (R u127 (R u124 (R u123 Z3045 123) 124) 127)
  have u115 := (R u127 (R u124 (R u123 Z3049 123) 124) 127)
  have u107 := (R u127 (R u124 (R u123 Z3050 123) 124) 127)
  have u91 := (R u127 (R u124 (R u123 Z3051 123) 124) 127)
  have good : Claims4 f s2577394 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4062 u121 121),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z1081 18),Z2041,Z3422⟩,⟨Z353,(R u18 Z1297 18),(R Z2299 u61 61),Z3697⟩,⟨Z624,Z1532,Z2597,Z3898⟩,⟨(R u82 (R u65 Z866 65) 82),Z1850,Z2901,Z3977⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4103 u107 107),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1129,Z2086,Z3495⟩,⟨(R u65 Z434 65),Z1349,(R u48 Z2342 48),Z3762⟩,⟨Z713,(R (R u32 (R Z1630 u31 31) 32) u64 64),Z2700,Z3918⟩,⟨Z934,Z1893,Z2971,Z3998⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4123 u107 107),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R u32 Z1196 32),(R u98 Z2151 98),Z3575⟩,⟨Z522,Z1447,(R u63 (R u48 Z2385 48) 63),Z3808⟩,⟨(R (R (R (R Z776 u71 71) u77 77) u95 95) u111 111),(R u98 Z1736 98),Z2761,Z3939⟩,⟨(R u82 Z998 82),(R u98 Z1938 98),Z3195,Z4022⟩⟩,⟨⟨⟨(R u7 Z302 7),Z4151,(R u7 Z302 7),(R u7 Z302 7)⟩,Z1236,Z2223,Z3632⟩,⟨(R (R Z564 u91 91) u107 107),Z1500,(R (R u48 Z2460 48) u64 64),Z3861⟩,⟨(R u48 (R u32 Z797 32) 48),Z1799,Z2800,(R Z3958 u121 121)⟩,⟨Z1046,(R (R Z2007 u71 71) u119 119),Z3317,(R Z4042 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4082 u107 107),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u18 Z1089 18),Z2053,Z3446⟩,⟨(R Z401 u71 71),(R u82 Z1316 82),(R (R Z2323 u111 111) u125 125),Z3719⟩,⟨Z630,Z1536,(R (R Z2616 u55 55) u59 59),Z3902⟩,⟨(R u82 Z903 82),Z1860,(R (R Z2909 u119 119) u128 128),Z3982⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4108 u115 115),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u7 Z1141 7),(R Z2112 u107 107),Z3517⟩,⟨(R u65 Z447 65),(R (R Z1364 u31 31) u59 59),Z2354,Z3773⟩,⟨(R Z720 u77 77),(R u34 (R u1 Z1666 1) 34),(R (R Z2724 u55 55) u61 61),Z3922⟩,⟨Z940,Z1901,(R u124 Z3003 124),(R Z4006 u115 115)⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4128,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u32 Z1202 32),(R u98 Z2160 98),Z3591⟩,⟨Z529,Z1464,(R u63 Z2394 63),Z3817⟩,⟨(R u48 Z781 48),Z1746,Z2769,Z3943⟩,⟨(R u82 Z1009 82),(R u98 Z1948 98),(R (R Z3199 u61 61) u64 64),Z4027⟩⟩,⟨⟨⟨(R u7 Z308 7),(R (R Z4155 u115 115) u121 121),(R u7 Z308 7),(R u7 Z308 7)⟩,Z1247,(R u48 Z2236 48),Z3639⟩,⟨Z598,(R u32 Z1504 32),Z2512,Z3874⟩,⟨Z814,(R u34 Z1810 34),Z2805,Z3963⟩,⟨Z1053,Z2011,Z3323,(R Z4046 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4090,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1108 82),Z2065,Z3462⟩,⟨Z405,(R u82 Z1325 82),(R (R (R Z2328 u77 77) u111 111) u125 125),Z3733⟩,⟨Z634,(R Z1548 u96 96),Z2653,Z3908⟩,⟨(R u82 Z910 82),Z1872,Z2921,Z3986⟩⟩,⟨⟨⟨Z172,Z4113,Z172,Z172⟩,(R (R (R Z1179 u71 71) u95 95) u119 119),(R u34 Z2119 34),Z3540⟩,⟨Z497,(R u32 Z1395 32),Z2364,Z3793⟩,⟨Z725,(R u98 (R u65 Z1692 65) 98),(R (R Z2748 u119 119) u125 125),Z3928⟩,⟨Z970,(R u34 Z1910 34),(R u124 (R u123 Z3100 123) 124),Z4010⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4141 u115 115),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1214,Z2172,Z3602⟩,⟨Z533,(R (R Z1473 u31 31) u61 61),(R u63 Z2401 63),Z3830⟩,⟨(R u48 (R u32 Z787 32) 48),Z1763,Z2781,Z3949⟩,⟨Z1025,Z1958,Z3221,(R Z4031 u121 121)⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4161,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1256,(R u124 Z2269 124),Z3661⟩,⟨Z614,Z1509,(R u34 (R u18 Z2551 18) 34),Z3882⟩,⟨Z830,(R u98 Z1827 98),Z2875,Z3968⟩,⟨Z1064,(R u48 Z2020 48),Z3331,Z4053⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4096,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u82 Z1119 82),Z2076,Z3488⟩,⟨(R u1 Z421 1),(R u82 Z1332 82),(R u48 Z2332 48),Z3741⟩,⟨Z640,(R u32 Z1620 32),(R u124 Z2690 124),Z3913⟩,⟨Z917,Z1880,(R (R Z2934 u59 59) u61 61),Z3994⟩⟩,⟨⟨⟨Z187,(R (R Z4118 u107 107) u115 115),Z187,Z187⟩,(R u32 Z1184 32),(R u34 Z2131 34),Z3559⟩,⟨Z512,(R u32 Z1411 32),(R Z2377 u112 112),Z3800⟩,⟨(R (R (R Z772 u71 71) u77 77) u111 111),(R u34 Z1723 34),Z2753,(R Z3934 u115 115)⟩,⟨(R u18 Z981 18),(R u34 Z1922 34),(R u124 Z3111 124),Z4016⟩⟩,⟨⟨⟨Z287,Z4145,Z287,Z287⟩,Z1227,(R Z2191 u59 59),Z3615⟩,⟨Z543,(R (R (R Z1496 u77 77) u95 95) u125 125),(R u48 Z2453 48),Z3847⟩,⟨(R u48 Z792 48),Z1769,Z2788,Z3954⟩,⟨Z1038,(R u7 Z1971 7),(R (R Z3225 u125 125) u128 128),(R Z4037 u91 91)⟩⟩,⟨⟨(R u7 Z319 7),(R (R Z1283 u91 91) u121 121),Z2283,Z3686⟩,⟨Z619,(R u32 Z1514 32),(R u98 (R u82 Z2577 82) 98),Z3886⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1837 98),(R (R Z2883 u55 55) u64 64),Z3973⟩,⟨Z1072,(R u48 Z2029 48),Z3339,Z4058⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4064,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z1083 18),Z2043,Z3424⟩,⟨(R u7 Z363 7),(R u18 Z1299 18),(R Z2300 u61 61),Z3703⟩,⟨Z625,Z1533,Z2598,Z3899⟩,⟨(R u18 (R Z900 u2 2) 18),Z1852,Z2904,(R Z3978 u121 121)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4104,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1130,Z2088,Z3496⟩,⟨(R u65 Z440 65),Z1355,(R u48 Z2343 48),Z3763⟩,⟨Z715,(R (R u32 (R Z1631 u31 31) 32) u64 64),Z2710,Z3919⟩,⟨Z935,Z1894,Z2972,Z4002⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4125,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u32 Z1197 32),(R u98 Z2152 98),Z3579⟩,⟨Z524,Z1452,(R u63 (R u48 Z2388 48) 63),Z3810⟩,⟨Z777,(R u98 Z1739 98),Z2762,Z3940⟩,⟨(R u82 Z1000 82),(R u98 Z1942 98),Z3196,(R Z4023 u107 107)⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4152,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1239,(R u48 Z2224 48),Z3633⟩,⟨Z565,(R u32 Z1501 32),Z2488,Z3866⟩,⟨Z804,(R u34 Z1800 34),Z2801,Z3960⟩,⟨Z1048,(R (R (R Z2008 u71 71) u111 111) u119 119),Z3318,(R Z4043 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4084,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z1094 18),Z2056,Z3447⟩,⟨(R Z402 u71 71),(R u82 Z1319 82),(R (R (R Z2325 u77 77) u111 111) u125 125),Z3722⟩,⟨Z631,Z1545,(R (R Z2619 u55 55) u59 59),Z3905⟩,⟨(R u82 Z906 82),Z1866,(R (R Z2910 u119 119) u128 128),(R Z3983 u91 91)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4109,(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R Z1151 u31 31) u55 55),(R (R Z2114 u107 107) u121 121),Z3521⟩,⟨(R u65 Z452 65),(R (R Z1366 u31 31) u59 59),Z2361,Z3774⟩,⟨(R Z721 u77 77),(R u34 (R u1 Z1668 1) 34),(R (R Z2726 u55 55) u61 61),(R Z3923 u91 91)⟩,⟨Z949,Z1903,(R u124 Z3004 124),Z4007⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4129,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1205,(R u98 Z2161 98),Z3593⟩,⟨Z530,(R (R Z1469 u31 31) u61 61),(R u63 Z2396 63),Z3823⟩,⟨(R u32 Z783 32),Z1751,Z2776,(R Z3944 u91 91)⟩,⟨(R u82 Z1012 82),(R u98 Z1949 98),(R (R Z3200 u61 61) u64 64),(R Z4028 u115 115)⟩⟩,⟨⟨⟨(R u7 Z309 7),(R Z4157 u115 115),(R u7 Z309 7),(R u7 Z309 7)⟩,Z1248,(R u48 Z2241 48),Z3641⟩,⟨Z606,Z1506,Z2513,Z3875⟩,⟨(R (R Z827 u96 96) u112 112),(R u34 Z1811 34),Z2859,(R Z3964 u91 91)⟩,⟨Z1057,(R u48 Z2013 48),Z3325,(R (R Z4047 u91 91) u121 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4091 u115 115),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u82 Z1109 82),Z2067,Z3463⟩,⟨Z406,(R u82 Z1328 82),Z2329,Z3735⟩,⟨Z637,(R Z1552 u96 96),Z2654,Z3910⟩,⟨(R u82 Z912 82),Z1874,Z2922,Z3990⟩⟩,⟨⟨⟨Z176,(R Z4114 u107 107),Z176,Z176⟩,(R (R (R Z1180 u71 71) u95 95) u119 119),(R u34 Z2122 34),Z3543⟩,⟨Z498,(R u32 Z1399 32),Z2365,Z3794⟩,⟨(R u7 Z735 7),(R u98 (R u65 Z1694 65) 98),(R (R Z2750 u119 119) u125 125),(R Z3929 u107 107)⟩,⟨(R u18 Z971 18),(R u34 Z1911 34),(R u124 (R u123 Z3101 123) 124),(R Z4011 u121 121)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4142 u115 115),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1215,Z2174,Z3603⟩,⟨Z534,Z1478,(R u63 Z2402 63),Z3835⟩,⟨(R u32 Z789 32),Z1764,Z2782,(R Z3950 u107 107)⟩,⟨Z1027,Z1959,Z3222,Z4033⟩⟩,⟨⟨⟨(R u7 Z316 7),(R Z4162 u121 121),(R u7 Z316 7),(R u7 Z316 7)⟩,Z1259,(R (R Z2271 u107 107) u112 112),Z3665⟩,⟨Z615,Z1510,(R u34 (R u18 Z2557 18) 34),Z3883⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1828 98),Z2878,Z3969⟩,⟨Z1065,(R u48 Z2025 48),Z3333,(R Z4054 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4097 u121 121),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u82 Z1120 82),Z2077,Z3489⟩,⟨(R u1 Z423 1),Z1337,(R u48 Z2333 48),Z3745⟩,⟨Z643,(R u32 Z1623 32),(R u124 Z2691 124),Z3914⟩,⟨Z922,Z1881,(R (R Z2935 u59 59) u61 61),(R Z3995 u107 107)⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z4119 u107 107),(R Z190 u66 66),(R Z190 u66 66)⟩,(R u32 Z1187 32),(R u34 Z2134 34),Z3560⟩,⟨Z513,(R Z1418 u60 60),(R Z2378 u112 112),Z3801⟩,⟨(R (R (R Z773 u77 77) u95 95) u111 111),(R u34 (R Z1729 u2 2) 34),Z2755,Z3935⟩,⟨(R u18 Z983 18),(R u98 Z1932 98),(R (R u124 Z3123 124) u128 128),(R Z4017 u91 91)⟩⟩,⟨⟨⟨Z288,Z4146,Z288,Z288⟩,(R Z1229 u96 96),(R Z2193 u59 59),Z3618⟩,⟨(R (R Z561 u91 91) u107 107),(R (R (R Z1497 u77 77) u95 95) u125 125),(R (R u48 Z2456 48) u64 64),Z3848⟩,⟨(R u48 (R u32 Z793 32) 48),Z1779,Z2793,(R Z3955 u115 115)⟩,⟨Z1039,(R Z1979 u55 55),(R (R Z3226 u125 125) u128 128),(R Z4038 u91 91)⟩⟩,⟨⟨(R u7 Z320 7),(R (R Z1285 u91 91) u121 121),Z2285,Z3689⟩,⟨Z620,(R u32 Z1515 32),(R u98 (R u82 Z2583 82) 98),Z3895⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1839 98),(R (R Z2884 u55 55) u64 64),Z3974⟩,⟨Z1074,(R u48 Z2031 48),Z3341,(R Z4059 u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4080,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z1087 18),Z2044,Z3441⟩,⟨Z399,(R u18 Z1303 18),(R Z2302 u61 61),Z3716⟩,⟨Z626,Z1534,Z2604,Z3900⟩,⟨(R u82 Z901 82),Z1854,(R (R Z2906 u119 119) u128 128),Z3980⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4106,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u7 Z1132 7),Z2089,Z3498⟩,⟨(R u65 Z441 65),(R Z1362 u31 31),(R u48 Z2344 48),Z3764⟩,⟨(R Z718 u77 77),Z1659,(R (R Z2721 u55 55) u61 61),Z3920⟩,⟨Z936,Z1898,(R Z2989 u60 60),Z4003⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4126,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R u32 Z1199 32),(R u98 Z2154 98),Z3582⟩,⟨Z525,Z1453,(R u63 (R u48 Z2390 48) 63),Z3813⟩,⟨Z778,(R u98 Z1742 98),Z2767,Z3941⟩,⟨(R u82 Z1007 82),(R u98 Z1943 98),Z3197,Z4024⟩⟩,⟨⟨⟨(R u7 Z305 7),(R Z4153 u115 115),(R u7 Z305 7),(R u7 Z305 7)⟩,Z1242,(R u48 Z2228 48),Z3635⟩,⟨Z594,(R u32 Z1502 32),Z2499,Z3868⟩,⟨Z805,(R u34 Z1801 34),Z2802,Z3961⟩,⟨Z1051,(R (R (R Z2009 u71 71) u111 111) u119 119),Z3319,(R (R Z4044 u91 91) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4088,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1103 82),(R Z2063 u112 112),Z3456⟩,⟨(R Z403 u71 71),(R u82 Z1322 82),(R (R (R Z2326 u77 77) u111 111) u125 125),Z3726⟩,⟨Z632,Z1546,(R (R Z2620 u55 55) u59 59),Z3906⟩,⟨(R u82 Z907 82),Z1867,(R Z2911 u128 128),(R Z3984 u91 91)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4110,(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R Z1176 u71 71) u95 95),(R (R Z2116 u107 107) u121 121),Z3524⟩,⟨(R Z455 u77 77),(R (R Z1367 u31 31) u59 59),Z2362,Z3787⟩,⟨(R Z722 u77 77),(R u34 (R u1 Z1669 1) 34),Z2736,Z3924⟩,⟨(R (R Z965 u91 91) u115 115),Z1905,(R u124 Z3007 124),Z4008⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4130 u121 121),(R u1 Z213 1),(R u1 Z213 1)⟩,Z1211,(R u98 Z2163 98),Z3595⟩,⟨Z531,(R (R Z1470 u31 31) u61 61),(R u63 Z2398 63),Z3826⟩,⟨(R u48 Z784 48),Z1752,Z2778,Z3945⟩,⟨Z1021,(R u98 Z1950 98),(R (R Z3201 u61 61) u64 64),Z4029⟩⟩,⟨⟨⟨(R u7 Z310 7),Z4158,(R u7 Z310 7),(R u7 Z310 7)⟩,Z1251,(R Z2247 u60 60),Z3644⟩,⟨Z612,Z1507,(R (R Z2538 u115 115) u121 121),Z3880⟩,⟨(R (R Z828 u96 96) u112 112),(R u34 Z1813 34),Z2871,Z3965⟩,⟨Z1058,(R u48 Z2016 48),Z3327,(R Z4049 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),(R Z4092 u115 115),(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u82 Z1113 82),Z2070,Z3465⟩,⟨(R u1 Z417 1),(R u82 Z1329 82),(R u48 Z2330 48),Z3737⟩,⟨Z638,(R u32 Z1617 32),(R Z2671 u60 60),Z3911⟩,⟨(R u82 Z914 82),Z1875,Z2932,Z3992⟩⟩,⟨⟨⟨Z184,(R Z4116 u107 107),Z184,Z184⟩,(R (R (R Z1181 u71 71) u95 95) u119 119),(R u34 Z2125 34),Z3546⟩,⟨Z501,(R u32 Z1400 32),Z2374,Z3797⟩,⟨(R Z747 u31 31),(R u98 (R u65 Z1695 65) 98),(R Z2751 u125 125),Z3930⟩,⟨(R u18 Z972 18),(R u34 Z1916 34),(R u124 (R u123 Z3105 123) 124),(R Z4012 u121 121)⟩⟩,⟨⟨⟨(R (R Z244 u71 71) u77 77),Z4143,(R (R Z244 u71 71) u77 77),(R (R Z244 u71 71) u77 77)⟩,Z1218,Z2179,Z3613⟩,⟨Z536,(R (R Z1494 u77 77) u95 95),(R u48 Z2446 48),Z3837⟩,⟨(R u48 Z790 48),Z1766,Z2783,Z3951⟩,⟨Z1032,(R u7 Z1962 7),Z3223,(R Z4034 u91 91)⟩⟩,⟨⟨⟨(R u7 Z317 7),Z4164,(R u7 Z317 7),(R u7 Z317 7)⟩,Z1260,Z2276,Z3670⟩,⟨Z616,(R u32 Z1512 32),(R u34 (R u18 Z2560 18) 34),Z3884⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1829 98),(R (R Z2880 u55 55) u64 64),(R Z3970 u107 107)⟩,⟨Z1069,(R u48 Z2026 48),Z3335,Z4055⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4098 u121 121),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u82 Z1121 82),Z2080,Z3491⟩,⟨(R u1 Z424 1),Z1343,Z2339,Z3756⟩,⟨Z671,(R (R u32 (R Z1628 u31 31) 32) u64 64),(R u124 Z2693 124),(R Z3915 u121 121)⟩,⟨Z924,Z1886,(R (R Z2938 u59 59) u61 61),(R Z3996 u107 107)⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z4120 u107 107),(R Z191 u66 66),(R Z191 u66 66)⟩,(R u32 Z1190 32),(R u98 Z2145 98),Z3572⟩,⟨Z518,(R u124 Z1436 124),(R Z2379 u112 112),Z3803⟩,⟨(R (R (R (R Z774 u71 71) u77 77) u95 95) u111 111),(R u98 Z1730 98),Z2756,Z3936⟩,⟨(R u18 Z985 18),(R u98 Z1936 98),Z3177,Z4020⟩⟩,⟨⟨⟨(R Z296 u66 66),(R Z4147 u121 121),(R Z296 u66 66),(R Z296 u66 66)⟩,(R Z1230 u96 96),(R Z2195 u59 59),Z3619⟩,⟨(R (R Z562 u91 91) u107 107),(R (R Z1498 u77 77) u125 125),(R (R u48 Z2458 48) u64 64),Z3849⟩,⟨(R u48 Z795 48),(R (R Z1793 u107 107) u115 115),Z2794,Z3956⟩,⟨Z1043,(R (R Z2005 u111 111) u119 119),(R (R Z3227 u125 125) u128 128),(R (R Z4039 u91 91) u107 107)⟩⟩,⟨⟨(R u7 Z322 7),Z1288,Z2294,Z3690⟩,⟨Z621,(R u32 Z1516 32),(R u98 (R u82 Z2586 82) 98),Z3896⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1840 98),Z2897,(R Z3975 u115 115)⟩,⟨Z1076,Z2034,Z3384,Z4060⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),(R Z4081 u107 107),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z1088 18),Z2047,Z3445⟩,⟨(R Z400 u71 71),(R u18 Z1306 18),Z2307,Z3718⟩,⟨Z628,Z1535,(R (R Z2615 u55 55) u59 59),(R Z3901 u91 91)⟩,⟨(R u82 Z902 82),Z1855,(R (R Z2907 u119 119) u128 128),Z3981⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4107,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u7 Z1135 7),Z2097,Z3505⟩,⟨(R u65 Z446 65),(R (R Z1363 u31 31) u59 59),(R u48 Z2345 48),Z3765⟩,⟨(R Z719 u77 77),(R u34 (R u1 Z1663 1) 34),(R (R Z2722 u55 55) u61 61),Z3921⟩,⟨Z937,Z1900,(R Z2991 u60 60),(R Z4005 u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4127 u115 115),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R u32 Z1200 32),(R u98 Z2157 98),Z3589⟩,⟨Z528,Z1455,(R u63 (R u48 Z2392 48) 63),Z3816⟩,⟨(R u32 Z780 32),(R u98 (R Z1745 u66 66) 98),Z2768,Z3942⟩,⟨(R u82 Z1008 82),(R u98 Z1944 98),(R (R Z3198 u61 61) u64 64),Z4026⟩⟩,⟨⟨⟨(R u7 Z307 7),(R Z4154 u115 115),(R u7 Z307 7),(R u7 Z307 7)⟩,Z1245,(R u48 Z2230 48),Z3637⟩,⟨Z597,(R u32 Z1503 32),Z2511,Z3873⟩,⟨Z808,(R u34 Z1802 34),Z2804,Z3962⟩,⟨Z1052,(R (R (R Z2010 u71 71) u111 111) u119 119),Z3321,(R Z4045 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4089,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u82 Z1107 82),Z2064,Z3460⟩,⟨(R Z404 u71 71),(R u82 Z1323 82),(R (R Z2327 u77 77) u125 125),Z3730⟩,⟨Z633,(R Z1547 u96 96),Z2647,(R Z3907 u107 107)⟩,⟨(R u82 Z909 82),Z1868,Z2920,Z3985⟩⟩,⟨⟨⟨(R Z139 u71 71),(R Z4111 u121 121),(R Z139 u71 71),(R Z139 u71 71)⟩,(R (R Z1177 u95 95) u119 119),Z2117,Z3536⟩,⟨Z486,Z1394,Z2363,Z3789⟩,⟨Z724,(R u98 (R u65 Z1689 65) 98),(R (R Z2747 u119 119) u125 125),Z3927⟩,⟨(R (R Z967 u91 91) u115 115),(R u34 Z1906 34),(R u124 (R u123 Z3099 123) 124),Z4009⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4132,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1212,Z2166,Z3596⟩,⟨Z532,(R (R Z1471 u31 31) u61 61),(R u63 Z2399 63),Z3829⟩,⟨(R u48 Z786 48),Z1754,Z2779,Z3948⟩,⟨Z1023,Z1955,Z3220,Z4030⟩⟩,⟨⟨⟨(R u7 Z314 7),(R Z4159 u121 121),(R u7 Z314 7),(R u7 Z314 7)⟩,Z1254,(R u124 Z2265 124),Z3651⟩,⟨Z613,Z1508,Z2541,Z3881⟩,⟨(R (R Z829 u96 96) u112 112),(R u98 Z1826 98),Z2872,Z3967⟩,⟨Z1063,(R u48 Z2019 48),Z3328,Z4052⟩⟩⟩,⟨⟨⟨⟨Z88,Z4094,Z88,Z88⟩,(R u82 Z1115 82),Z2074,Z3467⟩,⟨(R u1 Z420 1),(R u82 Z1331 82),(R u48 Z2331 48),Z3739⟩,⟨Z639,(R u32 Z1618 32),(R Z2673 u60 60),(R Z3912 u115 115)⟩,⟨(R u82 (R Z916 u66 66) 82),Z1877,(R (R Z2933 u59 59) u61 61),Z3993⟩⟩,⟨⟨⟨Z185,(R Z4117 u107 107),Z185,Z185⟩,Z1182,(R u34 Z2128 34),Z3553⟩,⟨(R Z510 u66 66),(R u32 Z1406 32),Z2375,Z3799⟩,⟨(R (R (R Z771 u71 71) u77 77) u95 95),(R u34 Z1719 34),(R (R Z2752 u119 119) u125 125),Z3932⟩,⟨(R u18 Z974 18),(R u34 Z1917 34),(R u124 (R u123 Z3106 123) 124),Z4015⟩⟩,⟨⟨⟨Z275,Z4144,Z275,Z275⟩,Z1224,Z2185,Z3614⟩,⟨Z539,(R (R Z1495 u95 95) u125 125),(R u48 Z2450 48),Z3842⟩,⟨(R u32 Z791 32),Z1768,Z2787,Z3953⟩,⟨Z1037,(R u7 Z1965 7),(R (R Z3224 u125 125) u128 128),(R Z4036 u91 91)⟩⟩,⟨⟨⟨(R u7 Z318 7),(R Z4166 u121 121),(R u7 Z318 7),(R u7 Z318 7)⟩,Z1267,Z2281,Z3684⟩,⟨Z617,(R u32 Z1513 32),(R u34 (R u18 Z2561 18) 34),Z3885⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1836 98),(R (R Z2881 u55 55) u64 64),Z3971⟩,⟨Z1070,(R u48 Z2028 48),Z3337,Z4057⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4102,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1126,Z2083,Z3493⟩,⟨(R u1 Z426 1),Z1344,(R u48 Z2341 48),Z3758⟩,⟨Z695,(R (R u32 (R Z1629 u31 31) 32) u64 64),(R Z2696 u115 115),Z3917⟩,⟨Z926,Z1892,Z2965,Z3997⟩⟩,⟨⟨⟨Z194,(R (R Z4121 u107 107) u121 121),Z194,Z194⟩,(R u32 Z1191 32),(R u98 Z2148 98),Z3574⟩,⟨Z519,(R u124 Z1440 124),(R Z2381 u112 112),Z3806⟩,⟨(R (R (R Z775 u71 71) u95 95) u111 111),(R u98 Z1735 98),Z2757,(R Z3937 u121 121)⟩,⟨(R u82 Z997 82),(R u98 Z1937 98),Z3194,Z4021⟩⟩,⟨⟨⟨(R Z298 u66 66),(R Z4148 u121 121),(R Z298 u66 66),(R Z298 u66 66)⟩,Z1235,(R Z2196 u59 59),Z3620⟩,⟨(R (R Z563 u91 91) u107 107),(R (R (R Z1499 u77 77) u95 95) u125 125),(R (R u48 Z2459 48) u64 64),Z3854⟩,⟨(R u48 (R u32 Z796 32) 48),(R (R Z1796 u107 107) u115 115),Z2795,Z3957⟩,⟨Z1044,(R (R Z2006 u71 71) u111 111),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),(R Z4040 u91 91)⟩⟩,⟨⟨(R u7 Z323 7),(R u18 Z1290 18),(R Z2297 u61 61),Z3691⟩,⟨Z622,Z1525,(R u98 (R u82 Z2587 82) 98),Z3897⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1841 98),Z2898,Z3976⟩,⟨(R u18 Z1077 18),Z2040,Z3385,Z4061⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
