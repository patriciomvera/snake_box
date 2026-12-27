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
private def s2380077 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 106115288719513) (lf 136905641107641) (lf 141838208024582)) (node (lf 10182981059645553156114) (lf 15638143177) (lf 3342663) (lf 10182981059645553156114)) (node (lf 106113677893777) (lf 14832836821) (lf 105563585773596) (lf 106113677893777)) (node (lf 35737416622121) (lf 15571148998) (lf 35737416622121) (lf 35737416622121))) (node (node (lf 9740205152083120300038) (lf 12953559221) (lf 1056889) (lf 9740205152083120300038)) (node (lf 118209782145171) (lf 14832771277) (lf 3457383) (lf 118209782145171)) (node (lf 127005875314855) (lf 118761685827734) (lf 113262583201856) (lf 127005875314855)) (node (lf 132504104607913) (lf 136905372803241) (lf 132504104607913) (lf 132504104607913))) (node (node (lf 95118293082253) (lf 106115221553312) (lf 3383707) (lf 95118293082253)) (node (lf 7969822190145161560200) (lf 7583965201) (lf 3252619) (lf 7969822190145161560200)) (node (lf 12416524425) (lf 136903762043033) (lf 12416524425) (lf 12416524425)) (node (lf 4094107701) (lf 62129722695729) (lf 4094107701) (lf 4094107701))) (node (node (lf 936845490254913676) (lf 118211393151111) (lf 3326259) (lf 936845490254913676)) (node (lf 8117414155484147122316) (lf 679955) (lf 1179664) (lf 8117414155484147122316)) (node (lf 12684992683) (lf 14832738461) (lf 12684992683) (lf 12684992683)) (node (lf 101167352135830) (lf 203416228479026) (lf 101167352135830) (lf 101167352135830)))) (node (node (node (lf 9799024774) (lf 136901614297241) (lf 136905573990584) (lf 9799024774)) (node (lf 1677910035) (lf 647243) (lf 3244369) (lf 1677910035)) (node (lf 105563922038928) (lf 9003002018649834406036) (lf 136349911810076) (lf 105563922038928)) (node (lf 106114751783085) (lf 66528037642343) (lf 106114751783085) (lf 106114751783085))) (node (node (lf 900812294652502150) (lf 12685058205) (lf 1056833) (lf 900812294652502150)) (node (lf 963870385950048390) (lf 1504246261309063238) (lf 3178861) (lf 963870385950048390)) (node (lf 819750800968704134) (lf 5973401673) (lf 117661569302606) (lf 819750800968704134)) (node (lf 8855234388183685070992) (lf 199018853187658) (lf 8855234388183685070992) (lf 8855234388183685070992))) (node (node (lf 385041) (lf 1745101) (lf 3490073) (lf 385041)) (node (lf 237595) (lf 132505178595529) (lf 3187075) (lf 237595)) (node (lf 3154485291) (lf 1117012018828214424) (lf 3154485291) (lf 3154485291)) (node (lf 12148170901) (lf 132507057856721) (lf 12148170901) (lf 12148170901))) (node (node (lf 3422740499) (lf 1035945575462789254) (lf 3350935) (lf 3422740499)) (node (lf 1318945) (lf 14228807826) (lf 126453501706256) (lf 1318945)) (node (lf 15906250925) (lf 1585337443753328720) (lf 15906250925) (lf 15906250925)) (node (lf 1515577) (lf 1675405039931916340) (lf 1515577) (lf 1515577)))) (node (node (node (lf 319495) (lf 106115288604825) (lf 2007261) (lf 319495)) (node (lf 3691175955) (lf 1679437) (lf 3391835) (lf 3691175955)) (node (lf 1482921) (lf 1540279456911376406) (lf 117659958689846) (lf 1482921)) (node (lf 132503030849705) (lf 66528037642281) (lf 132503030849705) (lf 132503030849705))) (node (node (lf 2885902347) (lf 11806492703664571351072) (lf 3260675) (lf 2885902347)) (node (lf 101715631349911) (lf 1712209) (lf 3375473) (lf 101715631349911)) (node (lf 3288670217) (lf 5973385241) (lf 126458199326806) (lf 3288670217)) (node (lf 3557187603) (lf 7584194605) (lf 3557187603) (lf 3557187603))) (node (node (lf 385031) (lf 56630687948871) (lf 3522847) (lf 385031)) (node (lf 10470252682) (lf 132505178546321) (lf 3383707) (lf 10470252682)) (node (lf 11544125578) (lf 190221686292506) (lf 11544125578) (lf 11544125578)) (node (lf 16443187381) (lf 132506990739664) (lf 16443187381) (lf 16443187381))) (node (node (lf 14161191059) (lf 5973352521) (lf 3547567) (lf 14161191059)) (node (lf 532513) (lf 6241853525) (lf 1245208) (lf 532513)) (node (lf 1433647) (lf 1585337443484827680) (lf 1433647) (lf 1433647)) (node (lf 66524816023607) (lf 2039929) (lf 66524816023607) (lf 66524816023607)))) (node (node (node (lf 13355786375) (lf 1548349) (lf 16443613373) (lf 13355786375)) (node (lf 5838921751) (lf 6241787981) (lf 3440993) (lf 5838921751)) (node (lf 56628540153895) (lf 119311441649815) (lf 1753174) (lf 56628540153895)) (node (lf 106114751766673) (lf 132506789404841) (lf 106114751766673) (lf 106114751766673))) (node (node (lf 11476885643) (lf 106115288670369) (lf 3449251) (lf 11476885643)) (node (lf 6789122479188201341064) (lf 5436465169) (lf 3424627) (lf 6789122479188201341064)) (node (lf 11342766217) (lf 136903762043093) (lf 136355548954736) (lf 11342766217)) (node (lf 12081062034) (lf 132507057627309) (lf 12081062034) (lf 12081062034))) (node (node (lf 114910844559497) (lf 118211393167559) (lf 3326245) (lf 114910844559497)) (node (lf 6936696433977169445004) (lf 1728595) (lf 3506559) (lf 6936696433977169445004)) (node (lf 4094042157) (lf 761941) (lf 4094042157) (lf 4094042157)) (node (lf 1396146674501828630) (lf 1085497268139327664) (lf 1396146674501828630) (lf 1396146674501828630))) (node (node (lf 12013756563) (lf 15638012103) (lf 3293509) (lf 12013756563)) (node (lf 4362346521) (lf 14564368595) (lf 126454038577176) (lf 4362346521)) (node (lf 11812593830) (lf 1612345848116297766) (lf 11812593830) (lf 11812593830)) (node (lf 106115288719541) (lf 13872528070710125068344) (lf 106115288719541) (lf 106115288719541))))) (node (node (node (node (lf 1138823) (lf 136902151184567) (lf 136904835801273) (lf 1138823)) (node (lf 86321931657363) (lf 14564270217) (lf 3408207) (lf 86321931657363)) (node (lf 106113677861009) (lf 16443449557) (lf 117658213859356) (lf 106113677861009)) (node (lf 62126769446959) (lf 15571148966) (lf 62126769446959) (lf 62126769446959))) (node (node (lf 92919001391241) (lf 106115557073053) (lf 8658034753) (lf 92919001391241)) (node (lf 118209782145159) (lf 15906513101) (lf 3342697) (lf 118209782145159)) (node (lf 100617059360903) (lf 118211594469526) (lf 117660629778496) (lf 100617059360903)) (node (lf 132503030800529) (lf 1080992019110232232) (lf 132503030800529) (lf 132503030800529))) (node (node (lf 112710479126669) (lf 178126521466952) (lf 3227913) (lf 112710479126669)) (node (lf 1269787) (lf 101553901283135817486237712) (lf 3375481) (lf 1269787)) (node (lf 15637881001) (lf 136903762026649) (lf 15637881001) (lf 15637881001)) (node (lf 4094074901) (lf 62129454063665) (lf 4094074901) (lf 4094074901))) (node (node (lf 936845490254913672) (lf 127008023044231) (lf 3424567) (lf 936845490254913672)) (node (lf 8117414157133615890572) (lf 118211795902611) (lf 105562780467216) (lf 8117414157133615890572)) (node (lf 15906218155) (lf 121510263619740) (lf 15906218155) (lf 15906218155)) (node (lf 828762948696850582) (lf 2007157) (lf 828762948696850582) (lf 828762948696850582)))) (node (node (node (lf 1105927) (lf 106115288703129) (lf 1121530463204868280) (lf 1105927)) (node (lf 3691192343) (lf 614411) (lf 3359063) (lf 3691192343)) (node (lf 434217) (lf 1761367) (lf 1425454) (lf 434217)) (node (lf 132503030849709) (lf 62129454243881) (lf 132503030849709) (lf 132503030849709))) (node (node (lf 1138699) (lf 12684992669) (lf 3162371) (lf 1138699)) (node (lf 1253401) (lf 13960339658) (lf 3244397) (lf 1253401)) (node (lf 1035923583082487942) (lf 8120901719) (lf 126457662455886) (lf 1035923583082487942)) (node (lf 8855301943827363070096) (lf 199018853187626) (lf 8855301943827363070096) (lf 8855301943827363070096))) (node (node (lf 647185) (lf 14228750536) (lf 3359007) (lf 647185)) (node (lf 221203) (lf 114912858284177) (lf 3219847) (lf 221203)) (node (lf 3154468875) (lf 6241804315) (lf 3154468875) (lf 3154468875)) (node (lf 16443154611) (lf 132507057856689) (lf 16443154611) (lf 16443154611))) (node (node (lf 5570224147) (lf 5436416071) (lf 3375425) (lf 5570224147)) (node (lf 270365) (lf 5973385299) (lf 131951059927056) (lf 270365)) (node (lf 12684992653) (lf 1585317652275527712) (lf 12684992653) (lf 12684992653)) (node (lf 35737953558581) (lf 16712114389) (lf 35737953558581) (lf 35737953558581)))) (node (node (node (lf 581639) (lf 136902151184553) (lf 2007229) (lf 581639)) (node (lf 5838659603) (lf 5436448843) (lf 3490139) (lf 5838659603)) (node (lf 1482925) (lf 1540278906820018198) (lf 126456051843126) (lf 1482925)) (node (lf 106114751783057) (lf 13282196226605859799080) (lf 106114751783057) (lf 106114751783057))) (node (node (lf 5033385995) (lf 11806492703664571285536) (lf 3293443) (lf 5033385995)) (node (lf 119307817394327) (lf 5436465229) (lf 3457393) (lf 119307817394327)) (node (lf 7046832169) (lf 8120901705) (lf 131955757547606) (lf 7046832169)) (node (lf 3691405331) (lf 1639371844329504812) (lf 3691405331) (lf 3691405331))) (node (node (lf 647175) (lf 56630151012359) (lf 3178789) (lf 647175)) (node (lf 10403070090) (lf 1080978823360118984) (lf 3408255) (lf 10403070090)) (node (lf 1417261) (lf 190221686226970) (lf 1417261) (lf 1417261)) (node (lf 1499191) (lf 132506990739632) (lf 1499191) (lf 1499191))) (node (node (lf 10403111059) (lf 5436416009) (lf 3178821) (lf 10403111059)) (node (lf 2214830105) (lf 7852466261) (lf 105563317338136) (lf 2214830105)) (node (lf 1360113478899417126) (lf 843875) (lf 1360113478899417126) (lf 1360113478899417126)) (node (lf 66524816023605) (lf 66527500640313) (lf 66524816023605) (lf 66524816023605)))) (node (node (node (lf 11208417415) (lf 35738221977629) (lf 134156258083004) (lf 11208417415)) (node (lf 100615582834835) (lf 7315628109) (lf 3490145) (lf 100615582834835)) (node (lf 56628540203047) (lf 118211661586583) (lf 1884262) (lf 56628540203047)) (node (lf 132504104607917) (lf 136904835915977) (lf 132504104607917) (lf 132504104607917))) (node (node (lf 13624369291) (lf 106115490054320) (lf 3482023) (lf 13624369291)) (node (lf 7969714099905612644488) (lf 7583965261) (lf 3473779) (lf 7969714099905612644488)) (node (lf 15637749927) (lf 119311441764505) (lf 15637749927) (lf 15637749927)) (node (lf 1482805) (lf 15906480301) (lf 1482805) (lf 1482805))) (node (node (lf 114910844690577) (lf 127007486189767) (lf 3162411) (lf 114910844690577)) (node (lf 8117288054694580748428) (lf 696403) (lf 3539327) (lf 8117288054694580748428)) (node (lf 7315267629) (lf 761933) (lf 7315267629) (lf 7315267629)) (node (lf 1396146124410372118) (lf 203417436569682) (lf 1396146124410372118) (lf 1396146124410372118))) (node (node (lf 14161240211) (lf 13490512009) (lf 3342661) (lf 14161240211)) (node (lf 4362346513) (lf 14832804051) (lf 131951596797976) (lf 4362346513)) (node (lf 11745444006) (lf 1612345848116068390) (lf 11745444006) (lf 11745444006)) (node (lf 101717107974297) (lf 13872528070709319761976) (lf 101717107974297) (lf 101717107974297))))) (node (node (node (node (lf 1204359) (lf 101717107875993) (lf 136905574121688) (lf 1204359)) (node (lf 117110136316053) (lf 15638012041) (lf 3440975) (lf 117110136316053)) (node (lf 88521156264080) (lf 14564368533) (lf 126454307012636) (lf 88521156264080)) (node (lf 62126769446957) (lf 15503769766) (lf 62126769446957) (lf 62126769446957))) (node (node (lf 110511187435657) (lf 12953559213) (lf 1056881) (lf 110511187435657)) (node (lf 819738705199775878) (lf 15906611405) (lf 3391851) (lf 819738705199775878)) (node (lf 127005875364007) (lf 1777753) (lf 126456722931776) (lf 127005875364007)) (node (lf 132504104607889) (lf 1117020816129196200) (lf 132504104607889) (lf 132504104607889))) (node (node (lf 112711552966797) (lf 1679561) (lf 3244303) (lf 112711552966797)) (node (lf 1946378259) (lf 132505178595533) (lf 3424633) (lf 1946378259)) (node (lf 15637749897) (lf 136903761928345) (lf 15637749897) (lf 15637749897)) (node (lf 12416622771) (lf 13577380161132188991536) (lf 12416622771) (lf 12416622771))) (node (node (lf 1204243) (lf 963883583378350214) (lf 3522871) (lf 1204243)) (node (lf 221207) (lf 14363033811) (lf 113259361976336) (lf 221207)) (node (lf 12685025453) (lf 6241853521) (lf 12685025453) (lf 12685025453)) (node (lf 101167352037526) (lf 8121131093) (lf 101167352037526) (lf 101167352037526)))) (node (node (node (lf 73735) (lf 136902151184565) (lf 136904768684216) (lf 73735)) (node (lf 5838675991) (lf 113813212455051) (lf 3424599) (lf 5838675991)) (node (lf 160532187676712) (lf 1540279456911474758) (lf 1490998) (lf 160532187676712)) (node (lf 106114751783081) (lf 66527500755017) (lf 106114751783081) (lf 106114751783081))) (node (node (lf 221195) (lf 1581121) (lf 3187075) (lf 221195)) (node (lf 84628054252200188107210772) (lf 13960339654) (lf 3342701) (lf 84628054252200188107210772)) (node (lf 1035927981128999046) (lf 5973401625) (lf 131955220676686) (lf 1035927981128999046)) (node (lf 1466419) (lf 199018181902378) (lf 1466419) (lf 1466419))) (node (node (lf 385035) (lf 1630279) (lf 3408159) (lf 385035)) (node (lf 221195) (lf 132505178595473) (lf 3416479) (lf 221195)) (node (lf 1342097980676988938) (lf 6241738779) (lf 1342097980676988938) (lf 1342097980676988938)) (node (lf 12685090997) (lf 132507057660081) (lf 12685090997) (lf 12685090997))) (node (node (lf 10403094675) (lf 5973286983) (lf 3440961) (lf 10403094675)) (node (lf 270361) (lf 6241820755) (lf 136349106503696) (lf 270361)) (node (lf 15906349229) (lf 1585337443753328672) (lf 15906349229) (lf 15906349229)) (node (lf 35737953558569) (lf 16712114357) (lf 35737953558569) (lf 35737953558569)))) (node (node (node (lf 4764917767) (lf 136902151184537) (lf 1941725) (lf 4764917767)) (node (lf 3691175943) (lf 6241755211) (lf 3318163) (lf 3691175943)) (node (lf 12081004712) (lf 119311441748167) (lf 1572928) (lf 12081004712)) (node (lf 132504104607919) (lf 136905372803303) (lf 132504104607919) (lf 132504104607919))) (node (node (lf 10403029131) (lf 11806492703664302850080) (lf 3326211) (lf 10403029131)) (node (lf 119309428072601) (lf 5436465225) (lf 3482023) (lf 119309428072601)) (node (lf 11879653543) (lf 5973286937) (lf 136353804124246) (lf 11879653543)) (node (lf 1378131176279400466) (lf 16175177933) (lf 1378131176279400466) (lf 1378131176279400466))) (node (node (lf 647215) (lf 12027664488512367419398) (lf 3260709) (lf 647215)) (node (lf 1286173) (lf 941365585509941392) (lf 3441023) (lf 1286173)) (node (lf 3288703019) (lf 190221015138330) (lf 3288703019) (lf 3288703019)) (node (lf 31339772796967) (lf 132506990543024) (lf 31339772796967) (lf 31339772796967))) (node (node (lf 12013723795) (lf 14027399367) (lf 3195205) (lf 12013723795)) (node (lf 2214830097) (lf 7852499029) (lf 113259898847256) (lf 2214830097)) (node (lf 96768768688294) (lf 1892455) (lf 96768768688294) (lf 96768768688294)) (node (lf 66524816023593) (lf 13872528070710125199448) (lf 66524816023593) (lf 66524816023593)))) (node (node (node (lf 13355901063) (lf 1423171020843745308) (lf 3129472) (lf 13355901063)) (node (lf 118207768879251) (lf 14027432139) (lf 3514795) (lf 118207768879251)) (node (lf 100617059377319) (lf 118761685926086) (lf 1966192) (lf 100617059377319)) (node (lf 132503030833297) (lf 136904835915945) (lf 132503030833297) (lf 132503030833297))) (node (node (lf 13624500363) (lf 106115490054304) (lf 3514795) (lf 13624500363)) (node (lf 7969822190145161576596) (lf 7583965257) (lf 3277173) (lf 7969822190145161576596)) (node (lf 12416589993) (lf 136903762043081) (lf 12416589993) (lf 12416589993)) (node (lf 4094074931) (lf 131957301805228) (lf 4094074931) (lf 4094074931))) (node (node (lf 936836693155217544) (lf 127008023060679) (lf 3522863) (lf 936836693155217544)) (node (lf 8117414157133615939732) (lf 5704933395) (lf 83572547584016) (lf 8117414157133615939732)) (node (lf 7315365933) (lf 761885) (lf 7315365933) (lf 7315365933)) (node (lf 101717107859607) (lf 203417436569650) (lf 101717107859607) (lf 101717107859607))) (node (node (lf 14161436819) (lf 14564335817) (lf 3162439) (lf 14161436819)) (node (lf 88521223381137) (lf 16443416787) (lf 136349643374616) (lf 88521223381137)) (node (lf 1450033) (lf 1612345298024710182) (lf 1450033) (lf 1450033)) (node (lf 136901614297269) (lf 136905641238745) (lf 136901614297269) (lf 136901614297269))))) (node (node (node (node (lf 1204363) (lf 136901614297257) (lf 136905574121656) (lf 1204363)) (node (lf 1237015) (lf 1663051) (lf 3490127) (lf 1237015)) (node (lf 105563922071704) (lf 16443416725) (lf 131951865233436) (lf 105563922071704)) (node (lf 62126769446953) (lf 1908841) (lf 62126769446953) (lf 62126769446953))) (node (node (lf 900812294115631238) (lf 12953559197) (lf 8657969217) (lf 900812294115631238)) (node (lf 963853893275631750) (lf 1695823) (lf 3457387) (lf 963853893275631750)) (node (lf 127005875298439) (lf 5973401685) (lf 136352327729216) (lf 127005875298439)) (node (lf 7084346957107568115856) (lf 1117024664621220008) (lf 7084346957107568115856) (lf 7084346957107568115856))) (node (node (lf 918828891648401546) (lf 1745097) (lf 3227925) (lf 918828891648401546)) (node (lf 1946378251) (lf 114912858316945) (lf 3449251) (lf 1946378251)) (node (lf 1400875) (lf 977398781112287384) (lf 1400875) (lf 1400875)) (node (lf 12685058227) (lf 13577380161131920359472) (lf 12685058227) (lf 12685058227))) (node (node (lf 1812111379) (lf 1035941177416278150) (lf 3277117) (lf 1812111379)) (node (lf 157232310468630) (lf 117661972979858) (lf 117657408552976) (lf 157232310468630)) (node (lf 11879686285) (lf 5973352481) (lf 11879686285) (lf 11879686285)) (node (lf 100617260679318) (lf 8121131061) (lf 100617260679318) (lf 100617260679318)))) (node (node (node (lf 188423) (lf 136901614280857) (lf 2007277) (lf 188423)) (node (lf 47832447000599) (lf 13691871370) (lf 3490135) (lf 47832447000599)) (node (lf 1417385) (lf 1540279456911474710) (lf 113261912113206) (lf 1417385)) (node (lf 97318524493969) (lf 66527500754985) (lf 97318524493969) (lf 97318524493969))) (node (node (lf 614411) (lf 35738221944865) (lf 3227907) (lf 614411)) (node (lf 84628054252200188107210760) (lf 13893189830) (lf 3285391) (lf 84628054252200188107210760)) (node (lf 1035927981531652230) (lf 8120901717) (lf 136353267253326) (lf 1035927981531652230)) (node (lf 3691421747) (lf 1941613) (lf 3691421747) (lf 3691421747))) (node (node (lf 647179) (lf 56630687899719) (lf 3490079) (lf 647179)) (node (lf 10470252690) (lf 132505178579089) (lf 3359103) (lf 10470252690)) (node (lf 96218878664843) (lf 190221686292554) (lf 96218878664843) (lf 96218878664843)) (node (lf 12416622741) (lf 132506789224625) (lf 12416622741) (lf 12416622741))) (node (node (lf 12013707411) (lf 7047028807) (lf 3522881) (lf 12013707411)) (node (lf 270353) (lf 7852433491) (lf 85772107743256) (lf 270353)) (node (lf 15906218125) (lf 1585337443753263136) (lf 15906218125) (lf 15906218125)) (node (lf 35737953558553) (lf 136355885252788) (lf 35737953558553) (lf 35737953558553)))) (node (node (node (lf 4765048839) (lf 9150418326558640242840) (lf 1941693) (lf 4765048839)) (node (lf 5838659591) (lf 7315497035) (lf 3375457) (lf 5838659591)) (node (lf 1368103) (lf 119311441748119) (lf 1687630) (lf 1368103)) (node (lf 132503030849681) (lf 132506789404873) (lf 132503030849681) (lf 132503030849681))) (node (node (lf 13624254603) (lf 106115557171377) (lf 3350935) (lf 13624254603)) (node (lf 119309428007049) (lf 7583965263) (lf 3391859) (lf 119309428007049)) (node (lf 12416524455) (lf 8120901657) (lf 131956831289446) (lf 12416524455)) (node (lf 100617462112403) (lf 16175177901) (lf 100617462112403) (lf 100617462112403))) (node (node (lf 9961593105863934033926) (lf 12027736546106405347334) (lf 3309861) (lf 9961593105863934033926)) (node (lf 51129237069845) (lf 1080978823225868432) (lf 3473791) (lf 51129237069845)) (node (lf 7315234859) (lf 1810525) (lf 7315234859) (lf 7315234859)) (node (lf 1396146674501828646) (lf 132506722107568) (lf 1396146674501828646) (lf 1396146674501828646))) (node (node (lf 14161207443) (lf 14564270279) (lf 3227973) (lf 14161207443)) (node (lf 4362346525) (lf 6241820693) (lf 117657945423896) (lf 4362346525)) (node (lf 11812593834) (lf 1612345848116297798) (lf 11812593834) (lf 11812593834)) (node (lf 66524816023577) (lf 13872528070710125199416) (lf 66524816023577) (lf 66524816023577)))) (node (node (node (lf 13356032135) (lf 106115557138589) (lf 8658034801) (lf 13356032135)) (node (lf 118209782161559) (lf 14832738507) (lf 3424615) (lf 118209782161559)) (node (lf 127005338443943) (lf 118761685926038) (lf 2031736) (lf 127005338443943)) (node (lf 106114751733905) (lf 136905372803273) (lf 106114751733905) (lf 106114751733905))) (node (node (lf 86321394720907) (lf 106115489988768) (lf 3547567) (lf 86321394720907)) (node (lf 7969822186296669536392) (lf 5436416017) (lf 3309941) (lf 7969822186296669536392)) (node (lf 15637815465) (lf 119311441666201) (lf 15637815465) (lf 15637815465)) (node (lf 7852171315) (lf 1974385) (lf 7852171315) (lf 7852171315))) (node (node (lf 936845489248239752) (lf 127008023109831) (lf 3277107) (lf 936845489248239752)) (node (lf 8117414157133615939724) (lf 712787) (lf 85771570872336) (lf 8117414157133615939724)) (node (lf 11879686315) (lf 14832803997) (lf 11879686315) (lf 11879686315)) (node (lf 101167352135846) (lf 203417436438578) (lf 101167352135846) (lf 101167352135846))) (node (node (lf 1220629) (lf 15638077641) (lf 3211591) (lf 1220629)) (node (lf 106113677893785) (lf 14295916693) (lf 1277980) (lf 106113677893785)) (node (lf 35737416622125) (lf 128108608413863) (lf 35737416622125) (lf 35737416622125)) (node (lf 106115288719529) (lf 136905641238713) (lf 106115288719529) (lf 106115288719529))))))
set_option maxRecDepth 65536 in
private def p2380077 : Prog := (q (q (q (q (q (q (q (q (q (w 0xaaa29dc27d0495 0x13a229ec2af04ea 0x134422544e98092 0x14fe268846a8897) (w 0x150629c833709f5 0x1312237c43f08dd 0xfdc2368543898e 0x131c24c446d846a)) (q (w 0x12661fc8371098a 0x125a1fac38907e9 0x133c20e444b8896 0x134426744418882) (w 0x151620e8497098b 0x125422b454786e2 0x11e6121810d08f2 0xdf4250c43b0941))) (q (q (w 0x131626284c28a93 0xfd61fa854b883a 0xe9a2a6c1e903c1 0xa7429d454f8276) (w 0xab22a9c2ad0aa3 0x13442584555853a 0x155e20e83c7099e 0xb1e16382cb0495)) (q (w 0x5ca2acc43f08a1 0x60c11a455b8236 0x157e1ae85068abb 0x136a2b0c4d90839) (w 0x11442b1c41d087e 0x159612682ac88a3 0xaba2b3c08703c1 0xfcc1e345538aa6)))) (q (q (q (w 0x12c411a83710ad3 0xe922b5c46b092e 0x4aa2b6c27906fe 0x92a2b7c01f04ba) (w 0x15c613a8267058a 0x111a2b9c18b02ed 0x4941c144478982 0x15de1a0840c8aeb)) (q (w 0x90224dc49d0935 0x127424345798342 0x10e621c8462890f 0x1072231c4290a29) (w 0x158c23244d589aa 0x34400380ce8ac7 0x346263848c819f 0x1172245c4d10915))) (q (q (w 0x62411f443f887e 0x4940f3445d844a 0x122e2458496891b 0x90a21ec43d089d) (w 0x10dc22c444f88e6 0x65411d4437821a 0x1346092817888b3 0x1334248457b832a)) (q (w 0x15f612f82ac8923 0x15fe112819b047d 0xf42c0c12502f5 0x160e15682ab04d2) (w 0x1074119853f099d 0x133e1c4837a8467 0x38229fc57107ad 0xc7a2c2c3610456))))) (q (q (q (q (w 0xe922c3c33b05c6 0x16261ea83d304fe 0x162e08e818d02f1 0x14e226cc49d09b1) (w 0xf5a29cc4250842 0xb5a2c6c27d0502 0xab4157827d053a 0x10ee21d84b28b1f)) (q (w 0xb5e123824905ad 0xf4a259c4c70971 0x98415643af875e 0x69e09e81a68973) (w 0x114c2c8c4c90855 0x52c229c10d0002 0x133425b414b8292 0x10b42158000896f))) (q (q (w 0xaac13a82688857 0x57c0a8442d855e 0xb26164824a82a3 0x164e1c482c1078d) (w 0x129a2cac30307dd 0x5940bb44a7896a 0x4d40bb416182c2 0x129626684a4896b)) (q (w 0xf5a1e6c3cd0779 0x131c24f44cd82fa 0x131e12f82ae893f 0x5da2cbc3010495) (w 0x4fc1d245998072 0xc8a1d2c3d107aa 0x6b40f3459b84c2 0x167e01d82aa8b3b)))) (q (q (q (w 0x101420481430745 0x168e13b82ac8b43 0x79c0f081370255 0x42c884728b4b) (w 0x9dc13244738486 0x169e16083708b23 0x10222d4c03b055d 0x5da2d5c4050286)) (q (w 0x112c1b645ad8326 0x7822d7c0e70897 0x13141fc45b1836e 0x15141b643f9883a) (w 0x16ce24884d2898b 0xa22dac1a107a5 0x50400cc01904f6 0x16de1ca83d68283))) (q (q (w 0xf5a2dcc0ff0479 0xfec0be85bb870e 0xd4a2dec1f7046a 0xc8a2dfc2890192) (w 0x12d40bd45c184be 0x7662b181d8896b 0xdc2228c45101cd 0xd5c2624563856a)) (q (w 0x171609a812a8b87 0x136620e84d9091d 0x134c20e45c78622 0x11ee23d824289a7) (w 0x10122e3c0990b8d 0x127424743c98792 0x11962388464891f 0x11c618e801d063d)))))) (q (q (q (q (q (w 0xc722e4c1a10475 0x4aa238c47104ce 0x172e0ef81e10036 0x10322e6c09901cd) (w 0x173e1ce8383026e 0x17461ce81210705 0x99223bc4770485 0x9961c08383003e)) (q (w 0x153e1c0854f0709 0xe8a2e9c3950809 0x135c20e45d58276 0x124e24e849289af) (w 0xd422a2c54506dd 0xaa22d9c41d0b66 0x97c18e45d784a2 0x176e1ca83d08bb3))) (q (q (w 0x161a2eec2030811 0x1142c24587813a 0x161621285a6808b 0x22b5c4230ad5) (w 0x10d400044338866 0x10be2178000886b 0x432000c4310001 0x115c086443188aa)) (q (w 0x90e23a8242821b 0x112220ec4db0839 0x132423e4449893a 0x115e264845a88ab) (w 0x110a121c4cb0485 0x130421744438982 0x116e2608476885f 0x10c2000c4af0001)))) (q (q (q (w 0x12542194431895e 0x118623484608867 0x15b221ac4690869 0xa8c1e644698276) (w 0x11d60018582879b 0x3441aa80e50625 0xa242eb44778922 0x1256248848288fb)) (q (w 0x11e224ec2a507a9 0x11aa1c6c38d071e 0x3242e644af8882 0xe961da83a48983) (w 0xb9a264c223047d 0x12bc11a44cb80ee 0x125624a834e89b7 0x15b610682130229))) (q (q (w 0xab22c1c4af0461 0xa3c00185a784d2 0x21c22845d78556 0x3442b283108bbf) (w 0x8f40b281a88623 0x120412b41a98482 0x80c2064481886a 0x16e610085b88acb)) (q (w 0x17861d481570765 0xd861af83610495 0xba2256c4370959 0x178e190831d00ee) (w 0xe021cbc3970701 0x82c08a45e584ba 0x9e413a83d08bcf 0xf5413f83d28bd3))))) (q (q (q (q (w 0x17b612683208bd7 0xa5614d82950751 0xa6e1c282790705 0xc32131c2630641) (w 0x9d42f145ef84a2 0x9742f145f1848e 0x80c11d45f3848e 0xe0400f81288beb)) (q (w 0x7140dc45f78706 0xc822fcc1e703ca 0x154212ec25d067a 0xe7c125455185f2) (w 0xcf419c824a8bf7 0x17fe1cd83808bfb 0x9922f2c39b0bc9 0x92a300c38104ee))) (q (q (w 0x9021a2c3450686 0xa8429d4603842a 0x7f4203453b8602 0x12cc1ed460587da) (w 0x8ac08a460789aa 0x17ba305c2290c13 0xf6226cc4d905be 0x4fc1d143d9833a)) (q (w 0x183612f83808bdf 0x1682307c37306ed 0xfa2308c24707d6 0x184e1ed83e1037e) (w 0x95a30ac3eb0495 0x56187830d002a 0x95e12382590bc5 0x90c00b847f04a9)))) (q (q (q (w 0x88408a401786f2 0x10da12ac2250487 0xde212cc185030e 0x8f21c7c38f0232) (w 0x80c11e447f8202 0x165e14f85968c2f 0x6d2164c2c50591 0xbe4174445f88be)) (q (w 0x186e0ee84088c33 0x18761c082810a9d 0x17fa145c28b0869 0xf0c11a425b84b6) (w 0x150c235837107f6 0x158426a84410936 0x187e16f830e8bff 0xfea186c2df0619))) (q (q (w 0x118423d43fb8a96 0x8f20dac1bf036a 0xf2c11d41bf84aa 0xedc20b856d080e) (w 0xfb42044461881e 0x4541f6841a8a97 0xa2424a847c8c43 0x92c15283d0892b)) (q (w 0x188e109840c854b 0x221fec3fd07a1 0xc82312c01b00ee 0x334219462784c2) (w 0x65c0bb46298196 0x18b617c82e68c57 0x18be25a812d02f5 0x5460bc815102f5))))))) (q (q (q (q (q (q (w 0x132a318c28f0555 0xa7414744cb85f2 0x67c1088240853b 0x87c105823c8c67) (w 0x13260cc84c8843f 0xfba31ac4290ac1 0xc542a9463785fa 0xc7431283208c73)) (q (w 0x43c0c585888c4b 0x18f61e781768c77 0xc8214ec29d0559 0x99a2a8c2ad0aa2) (w 0x18fe191831f04ee 0x792320c12302a1 0x4ec0944643824a 0xc82094c381070a))) (q (q (w 0x986130859b05f2 0x2ea322c25f0709 0x97c094464784f6 0x4dc0dc81e08253) (w 0x19262fc812b0222 0x17020b9c43f02e5 0x131e12f84c70aa2 0x17b22a8c2f90c71)) (q (w 0xd2418f45c1864a 0x18e61ca83828bdb 0x16722ddc2b10b75 0xa7c147459d822e) (w 0x9e613c8268853f 0xf42325c27704d1 0x12c270464d873e 0x124272464f8a2e)))) (q (q (q (w 0x194e02f865180aa 0x138a32ac099061d 0x1944285465781de 0x6340c481148cb3) (w 0x197617d82e88cb7 0x18ea32fc2fb05cd 0xb04296463b876e 0xd7427f452d8572)) (q (w 0x198e14482a88cc3 0x91412482e90bd9 0x102414085d48bdb 0x92416a4665880e) (w 0x199e15b836e85ab 0x60c1e2c3890789 0x19ae1ca83d28cd3 0xfb420d81cd080d))) (q (q (w 0x19be168824a8cdb 0xba42f1800504cd 0x50c14083a68ce3 0xec06941438806) (w 0xd84115841a8ce7 0x19de10181de8ceb 0x3e421481ef09b5 0xdcc2a484d681f3)) (q (w 0x7e4110823c8a93 0xcac19684fc8cf3 0x13de19b84f689fb 0x19ee0e5807d0371) (w 0x9fe13f863d0745 0x13de27e84f70a69 0x13f627a832d0a51 0xde229ac1cb03bd))))) (q (q (q (q (w 0x8ea25dc4bb0942 0x6e20c4c189044a 0x18f60f281df00ea 0x5e233ec3bd0835) (w 0xab209fc13f0276 0x14f213cc27904fe 0x10d229ec245051e 0xf3233fc47b009a)) (q (w 0xc5c26543cd82d2 0x197603d865c8997 0x87a32bc0f10cad 0x40c319421f81fe) (w 0x17c613e85f08c67 0x199a2d1c27d0b45 0x107c3344667884a 0xfd620f83f48cd3))) (q (q (w 0x95a2dec4230b79 0x12d413c4257867a 0x10bc222805684f3 0x48e09185f88d03) (w 0xde2341c15d08f1 0x88411d468586e6 0x162c08a868783f2 0x1a2e0fc823a8d13)) (q (w 0x1a360ff81f90229 0x1a3e0bc811d0229 0x58c0b085f50b11 0x5e4092858b02ee) (w 0x58e133832082c3 0x19920b0c1610d19 0x14f41344267824a 0x1a4613381e48a7b)))) (q (q (q (w 0xe9e1c1829b074d 0x101a349c04100c1 0xa241aa4695872a 0x1a6614483ac8d2f) (w 0xa234dc2fd063d 0xce42ee4285850a 0x1a7e16681048d3b 0x18f2350c09f03c1)) (q (w 0x4941d346a38276 0x119e21884668d4b 0xab21fbc38907ed 0x31421a46a7803e) (w 0x96423d40c5818e 0x1aa618c80a6818f 0xaaa355c0a103c1 0xf2c20346ad807a))) (q (q (w 0x69415586508d5f 0x101c1cf8597079e 0x8ec20d84090a16 0x116611d86af08b2) (w 0x4522cbc3950bed 0x172422c865187da 0x95422cc23b0336 0x101c20c85b48b93)) (q (w 0x10662e484590742 0x106222cc3b70229 0x122c1b545c98ada 0x23e047832d0c3e) (w 0x13c21b5c3ff07a5 0x1252047c519011e 0x144c288850f05be 0xd8c17d8471011e)))))) (q (q (q (q (q (w 0xac41ab8101059a 0x19d408280e90542 0xf5411f83950806 0x80c20883d30bd6) (w 0x8940cd8419042a 0x106a047c4610b92 0x66c112808f06d6 0x23e20c84610b92)) (q (w 0x66c0e8c1d10229 0xd8e2da83d30836 0x13121b5c4210a89 0x179c2788421066e) (w 0x3cc26e44038a3e 0x45410584ff01ea 0x11a079c6610806 0x11e07180dd006a))) (q (q (w 0x3cc02381cf0229 0x11e09e8239034a 0x13c2079c4210a8d 0x198407f80f3066e) (w 0x8e607484030a3e 0x100e27883370a3d 0x84420180f30a3d 0x13fa11cc0e90472)) (q (w 0xac411c44118192 0xed402383d7047e 0x11e0478363076e 0x8dc11cc41707a5) (w 0xcdc2108368846f 0x10842b0849b09e2 0xac408a820b0a3e 0x16d41e983d10336)))) (q (q (q (w 0x8dc0238357082a 0x8e411d4047811e 0x1242704047808e 0x5ce0b9841c846f) (w 0x142a11cc04909d9 0x6940ca8363846e 0xb341eb4369808e 0x105e1ce862287a7)) (q (w 0x8fa20cc1f109b5 0xd5c06f44618332 0x125602484e68917 0x14a2287c3330ac5) (w 0xfc06c451180aa 0xeae25383aa81b3 0xeba294c0f10b05 0x164c27343af870e))) (q (q (w 0x5d608b81748ac7 0x31a2c9c0950855 0xbbc1f440c78576 0x16d61ae854485df) (w 0xde41be826f0725 0xe4e0d283d286f3 0x14a21e9c0910b25 0xfac16445298852)) (q (w 0xf7417783e08b27 0x144026843285df 0xf5c1dc85fa8b93 0xb3c33743b987aa) (w 0xf822fdc3b90bcf 0xa04204462386e6 0x19be30283ed0746 0x155a256c4ad0765))))) (q (q (q (q (w 0x128c1bc45578712 0x7340ef46af886e 0x1c2fc46b1838e 0x18f2359c08702a2) (w 0x10407146b5823a 0x45412a84608d6f 0x9040cf82548d73 0x119c10e419f847a)) (q (w 0x19aa233c1bd043b 0x13aa0b2c16d02ca 0x5b629684e5056e 0xf5a272c0c90b5d) (w 0x13ae16683a10346 0x1022296c1830465 0x112a107c3ed041e 0x17da225c4c106ba))) (q (q (w 0x14433f44c1826a 0xd4c17082eb0526 0x1314248827106a2 0x3241ae84d30a8a) (w 0xbae1ae84e484e3 0x1144247834b061d 0x151a272c561098a 0x15428b45af856e)) (q (w 0x486090863c8bef 0x1a4a33fc3950819 0xa4c1a94693833a 0xd6c26985450922) (w 0x10602080de8527 0x36a06fc2cd0d25 0xfac20440438086 0x10611580408d27)))) (q (q (q (w 0x2f405c828306c1 0x14b6213852c8d77 0x3ee07b80fb09bd 0x151a35ec2290229) (w 0x140235fc329056a 0xed42ed46c181d6 0x16fe1ae85be8d87 0x13fa0afc15f0229)) (q (w 0x46c34245bf8b7e 0x1b1e02a852a8d8b 0x147a2bbc2150aed 0xfde28d851d07ee) (w 0x1b2607580ef09bd 0x8ea225c0eb0895 0x3b427946cb8336 0x23427246cd81e2))) (q (q (w 0x12426e44e5865a 0x1b4617585088d9f 0x3ae07680eb09dd 0x8f411d81a50209) (w 0x13d419b852e8da7 0x7f42a544f580aa 0x13f602a84fc8a97 0x1b5607780ed09b9)) (q (w 0x18f22bcc1ff0af1 0xc4426a46b18d62 0xc4236bc08d0623 0x11fa188c5470562) (w 0x3b4188447f844e 0xcb62fb808d065a 0x1774203833d0745 0x59c07045dd8406)))))))) (q (q (q (q (q (q (q (w 0x8ea0b3c2230476 0x5ae0cc805f02d6 0x15f20b3c1670209 0x18741904223859a) (w 0x132608084c88db3 0xa40a082830641 0x454169816a8053 0x642b783490492)) (q (w 0x6e403e8323063e 0x97c36c401983c2 0x18742f9854e8283 0x1a9c324416b84be) (w 0x44409042838bf2 0x153e0ee83a68243 0x10d22b7c1ff0241 0xbf42f1461d80a2))) (q (q (w 0xc82353c25f0bb2 0x89436546d984be 0x1b4c23f82368d97 0x90e2b786cb0486) (w 0x7a41fd808f0a3d 0x90e1b483870486 0x15427682cd0a5d 0xedc0cd83d50092)) (q (w 0x8da2b7c08f022a 0x6e4110868b034a 0x4ec1eb46d380ea 0x5c42e581df0342) (w 0x84085808083bf 0xb0c2448443088e 0x9cc17b80d700ce 0x77c0f480af015a)))) (q (q (q (w 0x114402480510da6 0xa641df808700aa 0x8615885610892 0x72c20d83cb06d1) (w 0x11a040c2210d16 0x1409581a10276 0x7840f280810372 0x15bc1c383fa808f)) (q (w 0x7a40fc81ff06d2 0x151c1ab8021008e 0x3b40b88243098a 0x23c20140218156) (w 0x1412010c0ab0042 0x9dc1a4404785d6 0xfea040c31f0646 0x80c27a40d78712))) (q (q (w 0x12423f84e68217 0x1a4a0d0c2eb0a06 0x154a0efc2e90996 0x1764121c33904be) (w 0x21c0d080a103be 0x6840b585188343 0x80c0ff854e8343 0xcb407685f70342)) (q (w 0x1a7417441a18042 0x4120efc07d0cf6 0x17d430b80450332 0x454209807900de) (w 0xdfc30284070372 0x77c18f83230bfa 0x1160f281e10242 0x68419680ab0a22))))) (q (q (q (q (w 0xef417d841a80df 0x17b417481130442 0x41603e867b0372 0x77e08982210cf9) (w 0x6403c81670351 0xc040ef81b9022a 0x2041248303060a 0x7940f08121063e)) (q (w 0x5c40f0806f020a 0x8428881a10156 0x50c1c04019865a 0x5a4329406f862a) (w 0x8940b3c41b02de 0xba416982fb022a 0x170c20d416f8bda 0x5bc171824b0776))) (q (q (w 0x17cc31b8115044a 0x49c01481f900de 0x1be0ff8203074e 0x92418082d302cd) (w 0xc8c04082770b2a 0x454112806f063e 0x7e41d381270052 0x144400c81ff0406)) (q (w 0x8419680ed0156 0x11428c40198342 0x1160a085188053 0x80c02240298052) (w 0x2ac0d080190052 0x13f200cc021065a 0xfac31e837f0bc6 0xc942b2840907da)))) (q (q (q (w 0x2ac08580ab09ea 0x17d40cc84948053 0xfb43538413022a 0x13da022c1210812) (w 0xc94022806f82d6 0x114101806e808b 0xcb405580190052 0x140dc40198042)) (q (w 0x18f409d812b0b96 0xa62b2840907da 0x172c2ee83ed0371 0x4d420985f4808b) (w 0x114088863d0cca 0x187423d40458142 0x157c15e83df05da 0x151c262804d096e))) (q (q (w 0x4d42fa822709a6 0x6e42cd80650256 0xf8c1f6867b0522 0x7940d686650bfa) (w 0xa428c804503c2 0x13fa022c17101da 0xfd417a847b018a 0x1b442af8047057a)) (q (w 0x8dc228847f00a2 0x1be2a384c50532 0x192412480070c61 0x784082859b0102) (w 0x151c158806f010e 0x2ac02281710a32 0xa4201404581da 0x5c40558045064a)))))) (q (q (q (q (q (w 0x165434d83ee8053 0x1be08080dc808b 0x1b442af80d7008d 0x89c0374047898a) (w 0x8dc061807f008e 0x15842248451015a 0x11e07684c506ae 0x45400383bb0c61)) (q (w 0x9541ab841b0506 0xac40238087008a 0x3b428c8547098a 0x7fc0fc81e902e2) (w 0x80c20180290406 0x2ac00c85f70052 0x164200cc021065a 0x16c2010c01d0632))) (q (q (w 0x132436740298136 0x11e0fc81ff022a 0x16e400c847f0d9d 0x89c2dc8047044e) (w 0x3ac13840478032 0x6600c804709de 0x1be074819f0d91 0x1bc023827109fd)) (q (w 0x6600c8201008e 0x11e26f82c10a0d 0xa12037c03b0859 0x109c2ae407f828a) (w 0x2ae20f83c48103 0x143a062c4210931 0x108c20c40eb8842 0x42e0ce85fa820b)))) (q (q (q (w 0x11a090c24705a9 0x11e262854706ba 0x432093c3b707a9 0xcac28c410d8762) (w 0x6000845e8277 0x13720a0c58509c1 0x1ad20a2c4e70dae 0x6428541678222)) (q (w 0x5060a0851c82df 0x1614158814502d9 0x13dc2b0849b0a8e 0x234188816c828b) (w 0x51429984fb0a8e 0x8ea046c0e909ee 0x45404682210326 0x2360b7818902ce))) (q (q (w 0x14cc19585630a61 0x8ec0be851f0656 0x3fc02381150442 0x10ec074808d0206) (w 0x5bc0c4816709ae 0x147c06b851a808f 0x7a410084f70a3a 0x4ec28f4047808e)) (q (w 0x19e42c58114811b 0x5bc023814588ba 0xf9c1f28478808f 0x7a41fd83f90722) (w 0xaf408a81530312 0x5b626285470532 0x13b4080835d0a11 0x126c07484c50b0a))))) (q (q (q (q (w 0x64c0a0419f8ac2 0x126c2c5816d0d0e 0x5bc074819f0ac2 0x5060b781450a3a) (w 0xb6408b84bb07c1 0x1a8418f81e5035a 0xdcc1c4809f0402 0x133a0a2c51b09e2)) (q (w 0x5120b6c24d022e 0x11c0a08325066e 0xf842ce837c828b 0xc7c19082d9049a) (w 0x5160a2851e833f 0x79412681170a91 0x150404f82010642 0x5040a283250a6e))) (q (q (w 0x45c0a84047808e 0x65431d86888283 0x1182023c04702de 0x162c3524145844a) (w 0x5ba0d0c04702de 0x11e02381a10af6 0x67a0d0c0ef0b09 0xfc08341a986e6)) (q (w 0x4aa083c06300be 0x14f4156412b8272 0x6a604f81a88273 0x77e0f3807d0bf1) (w 0xaec0fa81f30d05 0x12c42b580810cd2 0x60c220852d08d6 0x7e61b080408103)))) (q (q (q (w 0x3720ffc0470a29 0x941b080410d7a 0xf941fa40418046 0x155c15e8081065e) (w 0x3f405c40818306 0x20428540b98106 0x7fc07881ff0a36 0xcac18f85188103)) (q (w 0x4ac02f41ff864a 0x20428e405f8b8a 0x8cc0ae80aa8103 0xbd423d8259086e) (w 0x35c1fa81f503e6 0x146c055c4410962 0x3cc26282bb057a 0x57604f84028257))) (q (q (w 0x146c26781170bf1 0x14640ae8321049a 0x1c09583250656 0x11c28a84d5093e) (w 0xaec15e80aa8257 0x133a055c0f3098a 0x1484156824d0282 0x127c07985af0562)) (q (w 0x5b40ef414189aa 0x5b605081ff0642 0x504192832b0a32 0x50626a849f0012) (w 0xcac28c816d0011 0x127c0a080ab064a 0x204023851b09aa 0x3c436040ab8256))))))) (q (q (q (q (q (q (w 0x72407480d90257 0x187a06cc1b9038e 0x3642b381418656 0x146419580d703d2) (w 0x5b62b0848f0cae 0x7a41bd85c101ad 0x3642fc81e1022e 0x7ce26a849f0712)) (q (w 0x7d619f81f90229 0x4741bd824d0642 0x4ac32b80e9022e 0x7ca0fcc6cd013e) (w 0x195c366816d013e 0x7ce078852482db 0x2e20b6c00902da 0xcac06b81e90082))) (q (q (w 0x79212cc0830a32 0x1b3404d802903f2 0x7e40ef81fe8053 0xa40f481fb01ae) (w 0xe2426a849f04b2 0x1b3404d812b0cae 0x5b40f9804701d2 0xa60558081008e)) (q (w 0x158424780870281 0x1aec071416d8a32 0x7840dc81c70392 0x4ac366800701d2) (w 0xcac06b81e902da 0x1a5c290416d8a32 0xc8c15782d901e2 0x79408b837b049a)))) (q (q (q (w 0x71e366809f03d2 0x9340be817506f5 0xc941b38321078e 0x5b404f81c701ae) (w 0x13542588493093e 0x1b341c484410ac2 0xec01a803903e6 0x153406b416d8186)) (q (w 0x1cc03d81ff03e6 0xa40b6800900f2 0xa60558081008e 0x111435f82bf00ad) (w 0x24c21a842f08f6 0xa428e4057801e 0x20603c85a48053 0x58a014c0290a3d))) (q (q (w 0x2ae174824705f2 0x25c049824f08e5 0x13ca06bc61f061a 0x188a0b1c5250352) (w 0x1524292416d85be 0x8d40be853e82eb 0x1b1a0d4c175095e 0xc3412682ad01ae)) (q (w 0xd6c1ac848f0056 0x13142b080f30562 0x71e28585190656 0x27c28a85bd09e1) (w 0x110423584d50a86 0x19240fcc0f30562 0x93e0038029008e 0x71c127815d0c91))))) (q (q (q (q (w 0x2ac31f41c7800e 0xd6c02b861e8157 0x1314079848f06b2 0xcac0b8802b0ac2) (w 0x152428240578a32 0x7840dc81c901c2 0x8cc11a821903d2 0xdc126817d02ea)) (q (w 0x45c15582ad02ee 0x7e405585f90d5a 0x3cc1ab835d0562 0x11ac02b8007098a) (w 0xd6c1c640e18882 0x45415881bb06d6 0x5640bb814f0d5a 0xfcc294823502fa))) (q (q (w 0x11ac26a849f06f6 0x47428d832f0882 0x2ac2fc824d022e 0xcdc0ae832102c6) (w 0x127c25980e1064a 0xa402b800709aa 0x92a02bc1c7008e 0x9ac0da40e1874a)) (q (w 0xb7c18683e10c0e 0x13542598561091e 0x146c004806506e6 0x13142a3835906b6) (w 0x1464195806583a6 0xcfc070415d80ae 0x67c2de84f10b0e 0x130c24f84b30562)))) (q (q (q (w 0x110426a854708d6 0x28428a851b06e6 0x38601480470012 0x5720b1c4cd0469) (w 0x6a2070c05701c2 0x1aac08b846903d2 0xb8c03e81df049a 0x38419281ff0642)) (q (w 0x11c0ae80090142 0x14aa02bc02900ae 0xb7c06b83550512 0x30c28c8359085a) (w 0x15c069802b0ce6 0xa642b08493091e 0x2aa03ec4c50a8e 0x19cc01482ab03f2))) (q (q (w 0x11c2a382b100ae 0x8a420d407d80fa 0x18ec0bb8115079a 0xe42fc8649023a) (w 0x1974174859f05fa 0x30c2ef81ff0156 0x34c067832b0a32 0xe6014805700fa)) (q (w 0x1f629284d90a41 0x1ec0ff800700c9 0x146402b803900e6 0x11a40b1817480cb) (w 0x1aac0f381e9022e 0x151c23582b1049a 0x7fc03c80290882 0x1940398323008e)))))) (q (q (q (q (q (w 0xe602b803900f6 0x1f202bc0f10a45 0xcac02b406581e2 0x17413d826880fb) (w 0xfc03282cd055a 0xa407486570256 0x11c28c832b0072 0x9dc32340a18012)) (q (w 0x19416682ad04d2 0x15c04d80830656 0x28436686570256 0xe40748029008e) (w 0x7ec06c81e280af 0x17402f8023022a 0x2ac01f82cd01be 0x4ac32b80e90012))) (q (q (w 0x7d2011c6cd013e 0x2e405d81fb040a 0x106041809f0082 0x195c09580570046) (w 0x3a401480470d9a 0x1b405d40238072 0x24134827704f6 0x21c166806f055a)) (q (w 0x14640a0832b00ca 0x34432b86cd01d2 0xb342cf405789aa 0x27c32b80090156) (w 0x15c04f80810d9a 0xa402380230d9a 0xdcc34c40238072 0x1294078852100af)))) (q (q (q (w 0x51c03082cd09a6 0x4ac074862b007e 0x11c32b819703e6 0x194166813880bb) (w 0x3a4020851900fa 0x4ac36680090cae 0xa401c802300ba 0x3d42714041808e)) (q (w 0x2202ec0fb0a02 0x2dc031405f8b32 0xc8c18f85870ae2 0x9a2030c1970d56) (w 0xb341568063004a 0x1b34074851900ca 0x7fc0308657032e 0x17c03c807300f6))) (q (q (w 0x1043668657032e 0x8c01c80e9008e 0x9628f80238052 0x1413082e90b35) (w 0xaac001828e8073 0x17e1ca86008083 0x1342030c3c90835 0xa8424e4063832e)) (q (w 0x1b6210852e80cb 0x85a037c0f10a29 0x3b4278407381fe 0x1f60bc850a80f3) (w 0x169c1558003053d 0x26e02a850a8103 0x36a050c41101cd 0xcd423d40ab807e))))) (q (q (q (q (w 0x14d420440b78662 0x6dc35540b983fa 0x34605186268177 0x35e159835b06dd) (w 0x29a06cc13d02cd 0x11ca003c003000e 0x174a053c2f700ce 0x5a42db40df87d6)) (q (w 0x19c07340e18bb6 0xaba033c089015a 0x4941c24089853a 0x3ee247830c81eb) (w 0x175a07fc2df06a9 0x16dc1eb83b5073e 0x20420d413987aa 0xe7c1ca83cb07fe))) (q (q (w 0x181408a40818272 0x17f4020864a8283 0x19c41724041855a 0x120c23b848482bb) (w 0xb7c144825108fa 0x19d41f5810a82c7 0x96c125410b876e 0x145c16485db076a)) (q (w 0x103c202416981be 0xe8422c417587a2 0xe8408a419f82ea 0x62c1b141a982ea) (w 0x67c1ea81a9033a 0x6a630784e8833f 0x149428980f909f1 0x127c08381a8836b)))) (q (q (q (w 0x934171800909aa 0x4e415683090a16 0xe1c231841502f2 0xed412583cb039e) (w 0x7f41d0812d073e 0x83c03f83ed0812 0x183a03fc175033e 0x13540da824d093e)) (q (w 0x1fc1ea817d055a 0xe1c23180810972 0x10240e681fd041e 0x5a40ba819f07da) (w 0x195c231854480ff 0x20603f82cd0562 0x7342d586090cc1 0xd5c2c980610812))) (q (q (w 0x145c030c07f0102 0x99413a838080ff 0x136c21d85688103 0x123c189410789ae) (w 0x4e60c184da825b 0x135a0b4c39907ad 0xb041b74175894e 0x4e62138138833f)) (q (w 0x15820d4c1d506f1 0xe1c23641b5890e 0x6de1ea83d102fa 0x6e6193832908f5) (w 0x340ac81c308a5 0x8d403380ad0262 0x134a033c231015e 0x5d41d6413188c6))))))))) (q (q (q (q (q (q (q (q (w 0x147c0f8851482eb 0x43c1db85888387 0x7262488130838f 0x186420482fd05d1) (w 0x73e0be84da839b 0x1b20ccc1990481 0x16341a3406d811e 0x77e34a867f0606)) (q (w 0x163a09fc13f0745 0x452059c0b30d52 0x1a4408e81cb0312 0x11c10181e503c2) (w 0x11c101818883c3 0x474328826683c7 0x4760f180470406 0x101c14083850745))) (q (q (w 0x196c05c81cb0042 0x11c33b8203031a 0x84358823a8043 0x7840238203023a) (w 0x1ac420982668043 0x47602382030476 0x2e42c7801d0165 0x1ac431e80750c2e)) (q (w 0x1d602382030cee 0x1d413383ed0cb5 0x4740c980470406 0xaba010c1e10042) (w 0x840b740758aaa 0x2ce212851c8043 0x1d412540218042 0x142c21082388173)))) (q (q (q (w 0x4060478101008e 0x4042bf868d0479 0x19e408a4101844e 0x8e208ec5790afe) (w 0x108412a823b034a 0xda20b7c08f008e 0x142c0b781110d46 0x1a7a0b7c0210d1a)) (q (w 0x1b2c0cd81270402 0x84080811d02de 0x40403680188203 0x1a2200cc0210a16) (w 0x8400c81950312 0x8400c819502c2 0x1b626881c68033 0x406292816d0a45))) (q (q (w 0x18208ec3a107ad 0x1fa0b0c2a70bfa 0x10940cf407f811e 0x8e210802282df) (w 0x17fa0c4c0ed09c9 0x108c0db418d8852 0x8e1f88022833f 0x16ba0d2c1fd0cdd)) (q (w 0x1b434741b7884a 0x15428581950d0e 0x6600c80470a72 0xd541a780c30915) (w 0x640478020808f 0x33c01a80e28033 0x7dc28f402181a6 0x40c013403589e2))))) (q (q (q (q (w 0x1452013c0bf017a 0x3c4293406d8466 0x2fe0e1850c817b 0xa92010c02101b9) (w 0x472061c3010a76 0xff420d40cf8322 0x37620a83d081a7 0x38e299816d0a6d)) (q (w 0x16da00bc01706ed 0x146a08ec66b0546 0x9cc05341c386e6 0x19ac09a8596814f) (w 0xa3c15741cb8c72 0x7c00e85f883c3 0x190200fc0090112 0x1409141e38006))) (q (q (w 0xe60518038800b 0x41e0c1810701e5 0x97c30683cf0559 0x2e612f80b88247) (w 0x151c1ac82b508f5 0x126c06b80b7098a 0x1ac1aa40b78ac2 0x158424980cb08a2)) (q (w 0x3841ca808080d7 0x7160e2848c8307 0x22207bc0f70b69 0xe920f2c2af007a) (w 0xb741f041f3848a 0x12ac215845b0362 0xf041d984ad0952 0xbc009815b0266)))) (q (q (q (w 0x1284342817304de 0xa5c26984b709ae 0x198a099c37302ea 0xd6c227415b836a) (w 0x108428f417386b2 0x1b2c039857e8363 0x23c00c8113021e 0x6d6260838280e7)) (q (w 0x2ca0fac413080d 0x2ce0d88463011e 0x64c30141b1883a 0x7de05983708327) (w 0x8c20fcc0b306d9 0x2cc26241fb8166 0x76605981d883ff 0x1102100c0b30b8d))) (q (q (w 0x2cc26a42038166 0x83e05984d2840b 0x135a114c0b30ac1 0x2cc22842318166) (w 0x8d605985468467 0x181a11cc0b30a91 0x2cc2a2423b8166 0x93e059844a848b)) (q (w 0x622128c0b30525 0x2cc1fb41898166 0x96605983fa84ab 0x92014c0b30051) (w 0x2cc2d940258166 0x35e05980d684b7 0x19a130c0b309b5 0x2cc0ba40678166)))))) (q (q (q (q (q (w 0x996059858282eb 0x73a036c0b300d9 0x2cc08341cf8166 0x2de05980b6820f) (w 0x3da035c0b300d5 0x2cc09940f78166 0x2ce059815a8267 0x56e11883730755)) (q (w 0x146a0aec15d08e1 0xe2434242318472 0x69608881a484d3 0xc34137c48f0451) (w 0x14641928385049a 0x4fe140813e84e3 0xf8c16f81c30475 0x146c362850c84e7))) (q (q (w 0x18f4102849f04eb 0x4fc1d1850b0222 0x9cc20383870502 0x1432088c51904e2) (w 0x8a424782df0caa 0xc3a09fc519064a 0x4e2138c2df0d66 0x404138850b0d9a)) (q (w 0x8240f381ad01c6 0xc3c043813f0032 0x8a4102848f0966 0x7a428c82df064a) (w 0x38e08881430706 0x19d2063c2bd018d 0x4e428e41018776 0x9840be81790a16)))) (q (q (q (w 0xd0411686cd03d2 0x40408a411181c6 0x7fc109820d0cc2 0xcf419285150496) (w 0x38c08884010672 0x1b540a2856c8203 0xd0408080e90d9a 0x17bc0fa410181c6)) (q (w 0x3a4366823d0482 0x7fa088c341067a 0x69431e413f8cc2 0x3e41e18016828b) (w 0x145428681b7057a 0x147428d81c309e2 0x8d414c8205093e 0xc940ff835903fe))) (q (q (w 0x38c08883410616 0x142a00bc101028a 0x11fc27040f984ea 0x126c28e813f0b0a) (w 0x44400b83250452 0x145a00bc0e30202 0x6fa080c51d036e 0x402088c10101d2)) (q (w 0xe740a181110d9a 0xd0400b83830c8a 0x187a00bc32501c6 0xbc07f40e384de) (w 0x9ac0b9842b019a 0x24c04b80f303fe 0xbe114849301c6 0xf6204bc6610489))))) (q (q (q (q (w 0x67432b40f385a2 0xb3c0ce83d481ff 0xfbc125867500ba 0x3a42bf83b70226) (w 0x9f406e841a80bb 0xedc33a822b0502 0x4aa06ec1130b2a 0x4aa088c2250456)) (q (w 0xc1c35381210d6e 0x3a4089841b0b2a 0x4841af812a8243 0x49c2f581c700ba) (w 0x38a02ec3b701fe 0x146405e80990656 0x444074857f00ba 0x174047812a80bb))) (q (q (w 0x42c1cf80f2817b 0x23c05e8657076e 0xac411a405d80ba 0x17419280d3017b) (w 0x17c40ae40d3876e 0x14640b1851a81e7 0x3ce15882a701e6 0x43c335818b0b2d)) (q (w 0x62c1c380f881ff 0x8141ea83d1093e 0x34c03f80ff01e6 0xedc0e9841b07d6) (w 0x19341b0407f8456 0x912069c07f076e 0x17406982b106ae 0x34e06e807f80fe)))) (q (q (q (w 0xedc1b085e9072d 0x67c15880b281bb 0x74c28a80bf0a2e 0x23406240f38bb2) (w 0x145405f819f0562 0xf8c039805d03a6 0x8ac06e841b00fe 0x3ca062c30b076e)) (q (w 0x31428c831d049a 0xf8c069807300ba 0x1fc08983ef05fa 0xedc11580dd0836) (w 0x1452062c07f0a3e 0x71c0be851f020a 0x1fc02e8073018a 0x92c032841a80e7))) (q (q (w 0xedc2f5811307de 0x13fc09d824e80cb 0x19203fc51f0a32 0x11418f841b05f6) (w 0x85c05a80b100fe 0x8940cd857f0d96 0x43c08981d3011e 0x25a022c073076e)) (q (w 0x2fc0e783d50562 0x1741db81d30a2a 0xbba032c04500e6 0x10dc25e84a30352) (w 0x1fe0f581ed0862 0x73c1ea82b101ed 0x81424f84b300fe 0x145427f851b0386))))))) (q (q (q (q (q (q (w 0xefc03283f101fe 0x1741db815303a6 0x1aba022c04500e6 0x99428a405d8302) (w 0x45410f84f080cb 0x89c11f823d027a 0x1382039c0ed01d2 0x1ce07780730992)) (q (w 0x174a00ac2df0029 0x6440c5867f03a2 0x2c60f881fa812f 0x1205ac12d0451) (w 0x31c12240058146 0x168430d86448147 0x31e00c81c8818b 0xd542088109008d))) (q (q (w 0x86400c80c705b2 0x6432b806c808f 0x5dc0be8037008e 0xc5c0688009007a) (w 0x27c11b850b00ee 0x1452023c2af050e 0x92036c51d0272 0xb2c32282fd0b42)) (q (w 0x34415682c7059a 0x27e02381dd062e 0x34432286110051 0x102c01240c7862e) (w 0x5aa069c5d5004b 0x34406380d3018a 0xb3416582fd062e 0x11c04f82ad058e)))) (q (q (q (w 0x27e2088232808f 0x36a00fc077003d 0x3a432b803f0b52 0x36a01fc0190256) (w 0xfa01bc0370076 0xfe32f82e705fe 0x12d413f81dd0049 0xc23a858102f6)) (q (w 0xb9c17e82470c5a 0x7c01e8077008e 0x11342488354804b 0x8da062c0a10822) (w 0x142c062803701fa 0xb640438287004a 0xbfc32f8007007e 0x1dc023801f05ce))) (q (q (w 0xb6405a401f855e 0xc6c0438519049a 0x3f4055401f803e 0x7400181e0804b) (w 0xb9c124801f0152 0xc6c044401d80ee 0x7940bd403f803a 0x48c0f28176808f)) (q (w 0x79431740a98252 0x4ba054c0a9025e 0x16b409540ab8252 0xec01280ab013e) (w 0x2a416b82af007a 0x189400d80a5055a 0xbfc03b801f010e 0xc5c18d85e305f6))))) (q (q (q (q (w 0x94050401b803a 0xdc1574025846e 0x10443308350806f 0x16a401280e9006e) (w 0x142c114843d0926 0x21c00180a5008e 0xbec17f807705b2 0x6c18b831b0bc6)) (q (w 0x6e01f801f003a 0x7618c833b0aa5 0xa6405680a7015d 0x176400d86d8803f) (w 0x28a012c2430037 0x61c10e835d045e 0x80428c4037830a 0x120201dc24d04be))) (q (q (w 0xca401680cb0026 0xb7c0718233016a 0xfe0818192805b 0xad402783d302e5) (w 0x2ca023c23503fe 0x1de1b2817304da 0x27e14485e10d31 0x10d2047c08f02c1)) (q (w 0x6aa049c00f0126 0x142a050c01901b2 0x33400f40a382a2 0x39c0fc81f7001a) (w 0x112421e849b015e 0x56a006c08b01da 0x714321401f8266 0xb84145847a814b)))) (q (q (q (w 0x96c1288353001e 0x8a424980c90466 0x29e0d18168801f 0x4c136842b02e5) (w 0x13c065834d0552 0x113c19781fe8153 0x11c197844e8157 0x1ae2056c04f07a6)) (q (w 0x2be03c80e90422 0x2be05780e90331 0x1e405786330229 0x82c11e8221015f) (w 0x1e60748079015e 0x76263801d0035 0x1ce03c80730d91 0x5e40bd813d02bd))) (q (q (w 0x2be039806e80f3 0xc7c125807b0085 0x10e04e80830b0e 0x1ee19085510645) (w 0x20e11a85bb04b1 0x8e204ec0cb0465 0x5d2008c0110026 0x142a009c0310066)) (q (w 0x93407a40318316 0x18d401780fa8067 0x49403c863c805f 0x5422a8172816b) (w 0x8d4247830d04d6 0x142a00ac22903fe 0x33c28540c58ae6 0x190c0528078818f)))))) (q (q (q (q (q (w 0xb7c1ed40a5824a 0x94404981b88193 0xb200ac015005a 0x24e28c850d0132) (w 0x1382067c0870149 0x18e05982b900c6 0x18a067c0cf0465 0x14c23940338066)) (q (w 0x3ac0be8083065e 0x35c05f851f04c2 0x13c24d85150196 0x3ac05640638452) (w 0x126c06b851f0a1a 0x18c11980ad8452 0xce04d806f0066 0x23418640638a2e))) (q (q (w 0x93428c8229091e 0x26e09280f50c8a 0x23628c808d005d 0x147c02484e10446) (w 0x18c04d850b0a2a 0xc9405e857c80c7 0xdd404dc0930036 0x2bc01980630a2e)) (q (w 0x142c05480ce8067 0x8a40838245090e 0x147c28e82b7036e 0xda031c0330a2e) (w 0x2b413281d9035e 0x2fc28e832f020a 0x40428b851f0a1a 0xba417f80208197)))) (q (q (q (w 0x3f418f85f30086 0x18c01980ca8043 0xd420180668087 0xb428c801d09e2) (w 0x10f422482a706ea 0x3940d8846f0452 0x5428c401d819a 0x142c043804d098e)) (q (w 0xdd400e80cf0466 0x147200ec043054e 0x2fc0c640338066 0x6c19280358a3e) (w 0x10c15383750126 0x14540788033003a 0xce052850a803b 0x145c28e82b7020d))) (q (q (w 0x18e2df85168087 0x1ac005842b0951 0xa240278023013e 0x147c28681c301ae) (w 0x2e10184970a2e 0x2a002c0050045 0xefc00e8131094a 0x8a424980628017)) (q (w 0x7640aa846680c7 0x4140588057071e 0x2fc28d81c3015a 0x11ac0e985170a3e) (w 0x1294102849f0406 0x18c06a801d0262 0xf9c0de83dc80af 0x15c0054063843a))))) (q (q (q (q (w 0xaac0f9828e8017 0x142c02484e1059a 0x147c011800303c6 0x198400784fe8007) (w 0x3c06a8062801f 0x564041832f0666 0x4141c780b102fa 0x2c001850d017e)) (q (w 0x6c423781c30a36 0x814259849f0a3e 0x23428f4003803a 0xcbc1f380368017) (w 0xd408280b104aa 0xba007c50d017e 0x142a011c5190656 0x147c01180050086))) (q (q (w 0x1432002c003003a 0x2a002c00500ae 0x7400180290072 0x3c28e4005800a) (w 0x80c261846b0a3e 0x145400e8003000a 0xadc05486668007 0x2e0f1850a800b)) (q (w 0x92a001c0af0005 0x1962007c5fd01be 0x4d433681150316 0x47436183b50542) (w 0x18e41ca85e5001e 0x25c0d3400f8006 0x60c02f85b70cfe 0xc00783950102)))) (q (q (q (w 0x65c3028596801f 0x3842db80a7022a 0xce406f4023872a 0xe5401185e70102) (w 0x145a007c003001e 0x3c011c51d056e 0x5e09280168053 0x5c017c5f70a15)) (q (w 0x152c05a802e802f 0x842784017802e 0x39c30580870116 0x121c1ab86610152) (w 0x4041148245087a 0x63c0bc40218a1a 0xa400b8021023e 0x145c00780030c9e))) (q (q (w 0xc9411a4021805e 0x1732010c0290042 0x125c28e850d000a 0x8a4243843d0406) (w 0x8428c8093046a 0xdd40018029002e 0x1540a64005801e 0x27c0ab84a908ae)) (q (w 0x129406b804f0752 0xa24098849702ea 0xefc28b81c30406 0x5e0fe80ba801f) (w 0x10aa007c005001d 0x1dc129806b009e 0x8d405982450512 0x8628d85170046)))))))) (q (q (q (q (q (q (w 0x59a002c00f000a 0xfc278400f840e 0x142c21a84e1016e 0x13c02a809d0096) (w 0x9c03881cc8047 0x85420b831f04c6 0x1464278832504ba 0x21c04c808b008e)) (q (w 0x8e28b80530046 0x27421581730155 0x35c029804f015a 0x8c28f851701d6) (w 0x8e00c8203092e 0x8e01180190a19 0x9e01d80bd0559 0xa9c1ba80190135))) (q (q (w 0xce405c40238046 0x2bc011401b8036 0xa61d7815a8047 0x82017c24d00f5) (w 0xccc30940218046 0x5bc1a5835902e6 0x12fc340842b0342 0x841538629013a)) (q (w 0x70c00980e50022 0x12cc10184970a36 0x5c428e8023040a 0x113c075851e8027) (w 0xbc414a83d3007e 0x12c333804f09c2 0x80c24b85170202 0x13c428e820f094a)))) (q (q (q (w 0x143400982330116 0x8601181c30032 0x432017c02f0461 0xac0dd815b0866) (w 0x5ec0a8865b028e 0xbc08b811902f2 0x21c28e851b0042 0x14641198091012a)) (q (w 0x10f4009850d0b9a 0x4e01180190452 0x1440d981af0295 0x86102843903b6) (w 0x22c28c857709e1 0x147c00f80210132 0x8c413483870716 0x46c102849f04ea))) (q (q (w 0x8c28d80190a1a 0x1cc28e80130a16 0xe1c1c984e08027 0x6413a85f70092) (w 0xa434240198046 0x5e40bb8117028e 0x146c00c850b032a 0x4c0118205093e)) (q (w 0x66092850a8027 0x142a00fc14f0a15 0x1604285402188ea 0xa6133850a8047) (w 0x142a015c2790a15 0x5c42cb402f8aea 0xe60b881ca806b 0x142a01dc1710369))))) (q (q (q (q (w 0x1e4285403f8142 0x3e007850a8087 0x11e1cd86150811 0x92a025c0130009) (w 0x13e12b85fd0c22 0x11e1a280470819 0x14e10284b30191 0x156009806f0095)) (q (w 0x32001c0130005 0xc941a084f103de 0x982006c0130a2a 0x6bc16d8065006e) (w 0x8e41ee823b03aa 0x178c2d0824d07c6 0x13c12b8249001a 0x146c10284b30452))) (q (q (w 0x147400985150386 0x18a425f83e8801b 0x6bc32a82f30022 0x5b416f80530b9a) (w 0x6c42ac800d0a32 0x8142598229091e 0xc0e1851b07e2 0x1452006c0af00aa)) (q (w 0x7400640118026 0x6c025401d8026 0x7400685e5001a 0x264153802c8037) (w 0x146400683750096 0x102006c0af0036 0x182c1f6841b076a 0xac41ab80c7022a)))) (q (q (q (w 0x184192823503fe 0xc0228013054e 0x87200dc04b001a 0xc94013401d835e) (w 0x3400282a700c2 0x1600d80130006 0xa9c0308325027d 0x1400680130096)) (q (w 0x60400e40058006 0x99413081d702b2 0x156a00dc1b108ca 0x17200ec14902fe) (w 0x994130801b0436 0x341df81c300fe 0x12cc24f811b07e2 0x6c421f801d040a))) (q (q (w 0x4c28a851b0006 0x11c2fe81de8037 0xec1da85cf026e 0xe541c18039006a) (w 0x340e980050036 0xee2002c0af0006 0x14286400d8062 0x45c021863c8037)) (q (w 0x13c03a824d0462 0x76001801b034a 0xf8c10480290c79 0xb7c0c483db09e2) (w 0x6940e1801d0a32 0xc10284b30036 0x16c1a180c0803b 0xb1c104808500b2)))))) (q (q (q (q (w 0x1ab4003815f007e 0x8c051807d003e 0x64322800f0066 0x1e001801d0036) (w 0x50200ec53d0111 0x7401e80c50056 0x76003800b085a 0x45414680170011)) (q (w 0xce4162800d0556 0x2c003801d011e 0x4c030801b001e 0x261538003000e) (w 0x28c03e83cf0041 0x1c01786450536 0x1e00d80090032 0x172400084bf05dd))) (q (q (w 0xf82000c051009a 0x404e82e100d2 0x4c429684b70382 0x4c28e81c300da) (w 0x1c00183f1000a 0x39401640018022 0x1340128519002a 0xc0038375054e)) (q (w 0x1882000c0af0002 0x104085860b076a 0x138427585a3027e 0x7fc02482b106ae) (w 0x1841928007046a 0xa9c00180010026 0x5942c9841a800b 0x174408a83b701c2)))) (w 0x18430285a30186 0x4c00d8395054e 0x2bc0018001000a 0xaf0096)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2380077 : (runProg 5 (evenMask 217) (s2380077,get4 s2380077 0) p2380077).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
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
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h7 h15 h29 h31 h55 h59 h61 h62 h79 h95 h112 h123 h125 h126 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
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
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u121 := (R u127 (R u126 (R u125 Z3151 125) 126) 127)
  have u117 := (R u127 (R u126 (R u125 Z3152 125) 126) 127)
  have u109 := (R u127 (R u126 (R u125 Z3153 125) 126) 127)
  have u93 := (R u127 (R u126 (R u125 Z3154 125) 126) 127)
  have u17 := (R (R Z3985 u29 29) u93 93)
  have u81 := (R (R Z3986 u29 29) u93 93)
  have u33 := (R (R Z4051 u29 29) u93 93)
  have u97 := (R (R Z4052 u29 29) u93 93)
  have u45 := (R (R (R Z4055 u29 29) u93 93) u109 109)
  have u48 := (R (R (R Z4056 u29 29) u93 93) u112 112)
  have u50 := (R (R Z4057 u29 29) u93 93)
  have u114 := (R (R Z4058 u29 29) u93 93)
  have u53 := (R (R (R Z4060 u29 29) u93 93) u117 117)
  have u57 := (R (R (R Z4062 u29 29) u93 93) u121 121)
  have u47 := (R u63 (R u48 (R u45 Z2385 45) 48) 63)
  have u113 := (R (R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117) u121 121)
  have good : Claims4 f s2380077 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1426,Z3113,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R Z484 u2 2),(R u98 Z1839 98),Z3651,(R Z484 u2 2)⟩,⟨Z817,(R u98 Z2154 98),Z3946,Z817⟩,⟨Z1187,(R (R (R Z2641 u113 113) u119 119) u123 123),Z1187,Z1187⟩⟩,⟨⟨(R Z164 u2 2),(R u126 Z1539 126),(R u63 (R u48 Z3270 48) 63),(R Z164 u2 2)⟩,⟨Z554,(R u98 Z1942 98),Z3789,Z554⟩,⟨Z952,(R (R Z2221 u111 111) u123 123),Z4067,Z952⟩,⟨Z1226,Z2691,Z1226,Z1226⟩⟩,⟨⟨Z287,(R (R Z1657 u95 95) u128 128),Z3341,Z287⟩,⟨Z617,(R u48 Z2031 48),Z3854,Z617⟩,⟨(R u82 Z1010 82),Z2259,(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨(R u18 Z1299 18),Z2872,(R u18 Z1299 18),(R u18 Z1299 18)⟩⟩,⟨⟨(R Z403 u71 71),Z1790,Z3561,(R Z403 u71 71)⟩,⟨Z722,(R u57 (R u45 Z2083 45) 57),(R (R Z3902 u29 29) u93 93),Z722⟩,⟨(R u82 Z1107 82),(R u126 Z2375 126),(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨(R (R Z1390 u95 95) u123 123),(R (R (R u57 Z2938 57) u59 59) u61 61),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1430,(R (R Z3120 u123 123) u128 128),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u15 Z513 15),(R u53 (R u45 Z1866 45) 53),Z3691,(R u15 Z513 15)⟩,⟨(R (R Z828 u79 79) u112 112),Z2166,Z3959,(R (R Z828 u79 79) u112 112)⟩,⟨Z1210,Z2652,Z1210,Z1210⟩⟩,⟨⟨(R Z191 u66 66),(R u126 Z1545 126),(R u63 (R u48 Z3274 48) 63),(R Z191 u66 66)⟩,⟨(R Z564 u79 79),(R (R Z1979 u47 47) u55 55),Z3810,(R Z564 u79 79)⟩,⟨(R Z964 u81 81),(R u48 Z2228 48),Z4103,(R Z964 u81 81)⟩,⟨Z1231,(R (R (R u53 Z2721 53) u55 55) u61 61),Z1231,Z1231⟩⟩,⟨⟨(R u15 (R u7 Z308 7) 15),(R u98 Z1739 98),Z3437,(R u15 (R u7 Z308 7) 15)⟩,⟨(R u45 (R u15 Z622 15) 45),Z2043,Z3866,(R u45 (R u15 Z622 15) 45)⟩,⟨(R u53 Z1027 53),(R Z2275 u112 112),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u82 Z1322 82),Z2897,(R u82 Z1322 82),(R u82 Z1322 82)⟩⟩,⟨⟨(R u1 Z420 1),(R Z1796 u97 97),Z3613,(R u1 Z420 1)⟩,⟨Z777,(R (R (R Z2115 u97 97) u109 109) u121 121),Z3912,Z777⟩,⟨(R u82 Z1115 82),(R u48 (R Z2456 u47 47) 48),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨Z1394,(R (R Z2991 u50 50) u62 62),Z1394,Z1394⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z1437,(R u126 (R u125 Z3209 125) 126),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u15 Z524 15),Z1905,Z3735,(R u15 Z524 15)⟩,⟨(R u82 Z907 82),(R (R Z2195 u47 47) u59 59),Z4039,(R u82 Z907 82)⟩,⟨Z1215,Z2665,Z1215,Z1215⟩⟩,⟨⟨(R u1 Z211 1),(R Z1629 u31 31),Z3323,(R u1 Z211 1)⟩,⟨Z597,Z2011,Z3826,Z597⟩,⟨(R u18 Z982 18),(R u48 Z2236 48),Z4118,(R u18 Z982 18)⟩,⟨(R u57 Z1245 57),(R u53 Z2757 53),(R u57 Z1245 57),(R u57 Z1245 57)⟩⟩,⟨⟨(R u15 (R u7 Z317 7) 15),Z1763,Z3467,(R u15 (R u7 Z317 7) 15)⟩,⟨(R (R (R Z668 u79 79) u93 93) u109 109),Z2056,Z3881,(R (R (R Z668 u79 79) u93 93) u109 109)⟩,⟨(R (R (R Z1074 u81 81) u93 93) u117 117),(R (R (R u45 Z2299 45) u47 47) u61 61),(R (R (R Z1074 u81 81) u93 93) u117 117),(R (R (R Z1074 u81 81) u93 93) u117 117)⟩,⟨(R u82 Z1329 82),(R (R Z2906 u119 119) u128 128),(R u82 Z1329 82),(R u82 Z1329 82)⟩⟩,⟨⟨(R u65 Z441 65),(R u34 Z1810 34),Z3620,(R u65 Z441 65)⟩,⟨(R u48 (R u15 Z787 15) 48),(R u34 Z2128 34),(R (R Z3924 u29 29) u93 93),(R u48 (R u15 Z787 15) 48)⟩,⟨Z1129,(R u48 (R Z2460 u47 47) 48),Z1129,Z1129⟩,⟨Z1401,Z3071,Z1401,Z1401⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1500,(R u126 Z3221 126),(R u65 Z118 65)⟩,⟨(R u15 Z531 15),(R u34 Z1916 34),Z3760,(R u15 Z531 15)⟩,⟨Z926,Z2205,(R (R Z4054 u29 29) u93 93),Z926⟩,⟨Z1222,Z2680,Z1222,Z1222⟩⟩,⟨⟨(R u65 Z237 65),Z1649,Z3333,(R u65 Z237 65)⟩,⟨Z612,(R u48 Z2020 48),Z3837,Z612⟩,⟨(R u82 Z999 82),Z2252,Z4163,(R u82 Z999 82)⟩,⟨(R (R (R Z1286 u81 81) u93 93) u121 121),Z2795,(R (R (R Z1286 u81 81) u93 93) u121 121),(R (R (R Z1286 u81 81) u93 93) u121 121)⟩⟩,⟨⟨Z398,Z1777,Z3496,Z398⟩,⟨Z718,Z2064,Z3885,Z718⟩,⟨(R u18 Z1087 18),(R u48 (R u45 Z2330 45) 48),(R u18 Z1087 18),(R u18 Z1087 18)⟩,⟨(R (R Z1364 u31 31) u59 59),(R Z2911 u128 128),(R (R Z1364 u31 31) u59 59),(R (R Z1364 u31 31) u59 59)⟩⟩,⟨⟨(R u65 Z449 65),(R u98 Z1828 98),Z3639,(R u65 Z449 65)⟩,⟨(R u48 Z796 48),(R u98 Z2145 98),Z3934,(R u48 Z796 48)⟩,⟨(R (R (R Z1180 u71 71) u95 95) u119 119),(R (R Z2616 u55 55) u59 59),(R (R (R Z1180 u71 71) u95 95) u119 119),(R (R (R Z1180 u71 71) u95 95) u119 119)⟩,⟨Z1421,(R Z3094 u59 59),Z1421,Z1421⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1427,Z3117,(R u65 Z24 65)⟩,⟨Z486,(R u98 Z1840 98),Z3682,Z486⟩,⟨Z820,(R u98 Z2157 98),Z3950,Z820⟩,⟨Z1191,(R (R (R Z2642 u113 113) u119 119) u123 123),Z1191,Z1191⟩⟩,⟨⟨Z184,Z1540,(R u63 Z3271 63),Z184⟩,⟨Z558,(R u98 Z1943 98),Z3800,Z558⟩,⟨Z960,(R (R Z2222 u111 111) u123 123),Z4068,Z960⟩,⟨Z1227,(R Z2696 u114 114),Z1227,Z1227⟩⟩,⟨⟨Z288,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3353,Z288⟩,⟨Z618,Z2034,Z3858,Z618⟩,⟨(R u82 Z1011 82),Z2265,(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R u18 Z1305 18),Z2878,(R u18 Z1305 18),(R u18 Z1305 18)⟩⟩,⟨⟨(R Z404 u71 71),Z1792,Z3575,(R Z404 u71 71)⟩,⟨Z723,Z2094,Z3903,Z723⟩,⟨(R u82 Z1109 82),(R (R Z2377 u109 109) u112 112),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R Z1391 u123 123),Z2965,(R Z1391 u123 123),(R Z1391 u123 123)⟩⟩⟩,⟨⟨⟨Z88,Z1432,(R Z3121 u123 123),Z88⟩,⟨(R u15 Z518 15),(R u53 (R u45 Z1872 45) 53),Z3716,(R u15 Z518 15)⟩,⟨(R u18 Z891 18),Z2170,(R (R Z4018 u29 29) u93 93),(R u18 Z891 18)⟩,⟨Z1212,Z2654,Z1212,Z1212⟩⟩,⟨⟨Z194,(R u126 Z1546 126),Z3317,Z194⟩,⟨Z565,(R (R (R Z2008 u71 71) u111 111) u119 119),Z3813,Z565⟩,⟨(R Z966 u81 81),(R u48 Z2229 48),Z4108,(R Z966 u81 81)⟩,⟨Z1234,(R (R (R u53 Z2722 53) u55 55) u61 61),Z1234,Z1234⟩⟩,⟨⟨(R u15 (R u7 Z309 7) 15),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3460,(R u15 (R u7 Z309 7) 15)⟩,⟨(R u45 (R u15 Z631 15) 45),Z2044,Z3868,(R u45 (R u15 Z631 15) 45)⟩,⟨(R u53 Z1039 53),(R u45 Z2283 45),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u82 Z1323 82),Z2898,(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩,⟨⟨(R u1 Z421 1),(R u34 Z1800 34),Z3614,(R u1 Z421 1)⟩,⟨(R u48 (R u15 Z781 15) 48),(R u34 Z2119 34),Z3914,(R u48 (R u15 Z781 15) 48)⟩,⟨(R u82 Z1119 82),(R u48 (R Z2457 u47 47) 48),(R u82 Z1119 82),(R u82 Z1119 82)⟩,⟨Z1395,(R u126 Z3003 126),Z1395,Z1395⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z1438,(R u126 (R u125 Z3210 125) 126),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u15 Z525 15),(R u34 Z1906 34),Z3739,(R u15 Z525 15)⟩,⟨(R u82 Z910 82),(R (R Z2196 u47 47) u59 59),Z4044,(R u82 Z910 82)⟩,⟨Z1216,(R Z2673 u50 50),Z1216,Z1216⟩⟩,⟨⟨(R u1 Z212 1),(R Z1630 u31 31),Z3325,(R u1 Z212 1)⟩,⟨Z598,(R u48 Z2013 48),Z3829,Z598⟩,⟨(R u18 Z983 18),(R u48 Z2240 48),Z4120,(R u18 Z983 18)⟩,⟨(R u57 Z1251 57),(R (R Z2779 u50 50) u62 62),(R u57 Z1251 57),(R u57 Z1251 57)⟩⟩,⟨⟨(R u15 (R u7 Z318 7) 15),Z1765,Z3488,(R u15 (R u7 Z318 7) 15)⟩,⟨(R (R (R Z670 u79 79) u93 93) u109 109),(R Z2058 u112 112),Z3882,(R (R (R Z670 u79 79) u93 93) u109 109)⟩,⟨Z1076,(R (R (R u45 Z2300 45) u47 47) u61 61),Z1076,Z1076⟩,⟨Z1341,(R (R Z2907 u119 119) u128 128),Z1341,Z1341⟩⟩,⟨⟨(R u65 Z443 65),(R u34 Z1812 34),Z3632,(R u65 Z443 65)⟩,⟨(R u48 Z790 48),(R u34 Z2131 34),Z3925,(R u48 Z790 48)⟩,⟨(R (R Z1151 u31 31) u55 55),(R u57 (R u53 Z2499 53) 57),(R (R Z1151 u31 31) u55 55),(R (R Z1151 u31 31) u55 55)⟩,⟨Z1407,Z3091,Z1407,Z1407⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1512,(R (R u126 Z3229 126) u128 128),(R u65 Z128 65)⟩,⟨Z541,(R u34 Z1922 34),Z3762,Z541⟩,⟨Z935,Z2211,(R (R Z4059 u29 29) u93 93),Z935⟩,⟨Z1223,Z2681,Z1223,Z1223⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1654 u95 95) u128 128),Z3335,(R u65 Z238 65)⟩,⟨Z613,(R u48 Z2025 48),Z3839,Z613⟩,⟨(R u82 Z1000 82),Z2253,(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z1288,(R u126 Z2799 126),Z1288,Z1288⟩⟩,⟨⟨Z399,Z1778,Z3517,Z399⟩,⟨Z719,(R u57 (R u45 Z2070 45) 57),Z3886,Z719⟩,⟨(R u18 Z1089 18),(R u48 (R u45 Z2331 45) 48),(R u18 Z1089 18),(R u18 Z1089 18)⟩,⟨(R (R Z1367 u31 31) u59 59),(R (R (R u57 Z2933 57) u59 59) u61 61),(R (R Z1367 u31 31) u59 59),(R (R Z1367 u31 31) u59 59)⟩⟩,⟨⟨(R u65 Z450 65),(R u98 Z1829 98),Z3641,(R u65 Z450 65)⟩,⟨(R u48 Z797 48),(R u98 Z2148 98),Z3936,(R u48 Z797 48)⟩,⟨(R (R (R Z1181 u71 71) u95 95) u119 119),(R (R Z2619 u55 55) u59 59),(R (R (R Z1181 u71 71) u95 95) u119 119),(R (R (R Z1181 u71 71) u95 95) u119 119)⟩,⟨Z1423,(R Z3096 u59 59),Z1423,Z1423⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1428,(R (R Z3118 u123 123) u128 128),(R u65 Z25 65)⟩,⟨Z501,(R u98 Z1841 98),Z3683,Z501⟩,⟨(R (R Z825 u79 79) u112 112),(R u98 Z2158 98),Z3955,(R (R Z825 u79 79) u112 112)⟩,⟨Z1197,(R (R (R Z2646 u113 113) u119 119) u123 123),Z1197,Z1197⟩⟩,⟨⟨Z185,(R u126 Z1541 126),(R u63 (R u48 Z3272 48) 63),Z185⟩,⟨(R Z559 u79 79),(R u98 Z1948 98),Z3803,(R Z559 u79 79)⟩,⟨Z961,Z2223,Z4073,Z961⟩,⟨Z1228,(R Z2697 u114 114),Z1228,Z1228⟩⟩,⟨⟨Z293,(R u98 Z1735 98),Z3385,Z293⟩,⟨(R u15 Z619 15),Z2040,Z3860,(R u15 Z619 15)⟩,⟨(R u82 Z1012 82),Z2269,(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨(R u82 Z1316 82),(R Z2881 u55 55),(R u82 Z1316 82),(R u82 Z1316 82)⟩⟩,⟨⟨Z406,(R Z1794 u97 97),Z3579,Z406⟩,⟨(R u15 (R u7 Z735 7) 15),(R (R (R Z2111 u97 97) u109 109) u121 121),Z3906,(R u15 (R u7 Z735 7) 15)⟩,⟨(R u82 Z1113 82),(R u48 Z2446 48),(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨(R (R Z1392 u95 95) u123 123),(R u57 Z2968 57),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z1433,(R (R Z3122 u123 123) u128 128),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u15 Z519 15),Z1882,Z3719,(R u15 Z519 15)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R Z2191 u47 47) u59 59),(R (R Z4034 u29 29) u93 93),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1213,Z2655,Z1213,Z1213⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z1606,Z3318,(R u7 (R u1 Z205 1) 7)⟩,⟨Z588,(R (R (R Z2009 u71 71) u111 111) u119 119),Z3817,Z588⟩,⟨(R Z967 u81 81),(R u48 Z2230 48),Z4110,(R Z967 u81 81)⟩,⟨Z1235,(R (R (R u53 Z2726 53) u55 55) u61 61),Z1235,Z1235⟩⟩,⟨⟨(R u15 (R u7 Z314 7) 15),Z1746,Z3462,(R u15 (R u7 Z314 7) 15)⟩,⟨(R u45 (R u15 Z633 15) 45),Z2047,Z3875,(R u45 (R u15 Z633 15) 45)⟩,⟨(R (R Z1044 u17 17) u29 29),(R u45 Z2285 45),(R (R Z1044 u17 17) u29 29),(R (R Z1044 u17 17) u29 29)⟩,⟨(R u82 Z1325 82),Z2901,(R u82 Z1325 82),(R u82 Z1325 82)⟩⟩,⟨⟨(R u65 Z437 65),(R u34 Z1801 34),Z3616,(R u65 Z437 65)⟩,⟨(R u48 (R u15 Z784 15) 48),(R u34 Z2122 34),Z3916,(R u48 (R u15 Z784 15) 48)⟩,⟨(R u82 Z1120 82),(R u48 (R Z2458 u47 47) 48),(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨Z1399,(R u126 Z3004 126),Z1399,Z1399⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1439,(R u126 (R u125 Z3211 125) 126),(R u1 Z103 1)⟩,⟨(R u15 Z529 15),(R u34 Z1910 34),Z3756,(R u15 Z529 15)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2198,(R (R Z4050 u29 29) u93 93),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1217,Z2678,Z1217,Z1217⟩⟩,⟨⟨(R u65 Z225 65),(R Z1631 u31 31),Z3327,(R u65 Z225 65)⟩,⟨Z610,(R u48 Z2016 48),Z3830,Z610⟩,⟨(R u82 Z997 82),(R u48 Z2241 48),Z4122,(R u82 Z997 82)⟩,⟨(R (R Z1256 u17 17) u29 29),(R u126 Z2793 126),(R (R Z1256 u17 17) u29 29),(R (R Z1256 u17 17) u29 29)⟩⟩,⟨⟨(R u15 (R u7 Z320 7) 15),(R Z1768 u33 33),Z3493,(R u15 (R u7 Z320 7) 15)⟩,⟨Z671,(R Z2059 u112 112),Z3883,Z671⟩,⟨(R u18 Z1077 18),(R (R (R u45 Z2302 45) u47 47) u61 61),(R u18 Z1077 18),(R u18 Z1077 18)⟩,⟨Z1343,(R (R Z2909 u119 119) u128 128),Z1343,Z1343⟩⟩,⟨⟨(R u65 Z446 65),(R u98 Z1826 98),Z3633,(R u65 Z446 65)⟩,⟨(R u48 Z792 48),(R u34 Z2134 34),Z3928,(R u48 Z792 48)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2594,(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨Z1412,(R Z3092 u59 59),Z1412,Z1412⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z1525 u29 29) u62 62),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),(R u65 Z129 65)⟩,⟨Z542,(R u98 Z1932 98),Z3763,Z542⟩,⟨Z948,(R (R Z2217 u111 111) u123 123),(R (R Z4061 u29 29) u93 93),Z948⟩,⟨Z1224,Z2682,Z1224,Z1224⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1655 u95 95) u128 128),Z3337,(R u65 Z239 65)⟩,⟨Z614,(R u48 Z2028 48),Z3847,Z614⟩,⟨(R u82 Z1007 82),Z2257,(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨(R u18 Z1293 18),(R (R Z2802 u114 114) u117 117),(R u18 Z1293 18),(R u18 Z1293 18)⟩⟩,⟨⟨(R Z401 u71 71),Z1780,Z3543,(R Z401 u71 71)⟩,⟨Z720,(R u57 Z2074 57),Z3895,Z720⟩,⟨(R u18 Z1094 18),(R u48 (R u45 Z2333 45) 48),(R u18 Z1094 18),(R u18 Z1094 18)⟩,⟨Z1375,(R (R (R u57 Z2934 57) u59 59) u61 61),Z1375,Z1375⟩⟩,⟨⟨(R u65 Z452 65),(R u98 Z1836 98),Z3642,(R u65 Z452 65)⟩,⟨Z814,(R u98 Z2151 98),Z3938,Z814⟩,⟨Z1182,(R (R Z2620 u55 55) u59 59),Z1182,Z1182⟩,⟨Z1424,Z3111,Z1424,Z1424⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1429,(R (R Z3119 u123 123) u128 128),(R u65 Z28 65)⟩,⟨Z512,Z1852,Z3686,Z512⟩,⟨(R (R Z826 u79 79) u112 112),(R u98 Z2163 98),Z3957,(R (R Z826 u79 79) u112 112)⟩,⟨Z1200,Z2647,Z1200,Z1200⟩⟩,⟨⟨(R Z190 u66 66),(R u126 Z1542 126),(R u63 Z3273 63),(R Z190 u66 66)⟩,⟨(R Z560 u79 79),Z1958,Z3806,(R Z560 u79 79)⟩,⟨Z963,(R u48 Z2224 48),Z4077,Z963⟩,⟨Z1229,(R Z2699 u114 114),Z1229,Z1229⟩⟩,⟨⟨(R Z296 u66 66),(R u98 Z1736 98),Z3415,(R Z296 u66 66)⟩,⟨(R u15 Z620 15),Z2041,Z3861,(R u15 Z620 15)⟩,⟨Z1023,(R Z2271 u112 112),Z1023,Z1023⟩,⟨(R u82 Z1319 82),(R Z2884 u55 55),(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩,⟨⟨(R u1 Z411 1),(R Z1795 u97 97),Z3602,(R u1 Z411 1)⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),(R (R Z2112 u97 97) u109 109),Z3907,(R (R (R u15 Z747 15) u31 31) u47 47)⟩,⟨(R u82 Z1114 82),(R u48 Z2453 48),(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨(R (R Z1393 u95 95) u123 123),(R u57 Z2969 57),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z1436,(R u126 (R u125 Z3208 125) 126),(R u7 (R u1 Z99 1) 7)⟩,⟨Z522,(R (R (R Z1903 u97 97) u109 109) u117 117),Z3722,Z522⟩,⟨(R u82 Z906 82),(R (R Z2193 u47 47) u59 59),Z4038,(R u82 Z906 82)⟩,⟨Z1214,Z2656,Z1214,Z1214⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z1620,Z3321,(R u7 (R u1 Z207 1) 7)⟩,⟨Z590,(R (R (R Z2010 u71 71) u111 111) u119 119),Z3823,Z590⟩,⟨(R Z969 u81 81),(R u48 Z2235 48),Z4112,(R Z969 u81 81)⟩,⟨(R u57 Z1239 57),Z2753,(R u57 Z1239 57),(R u57 Z1239 57)⟩⟩,⟨⟨(R u15 (R u7 Z315 7) 15),Z1754,Z3465,(R u15 (R u7 Z315 7) 15)⟩,⟨(R (R (R Z667 u79 79) u93 93) u109 109),Z2053,Z3880,(R (R (R Z667 u79 79) u93 93) u109 109)⟩,⟨Z1052,(R (R (R u45 Z2297 45) u47 47) u61 61),Z1052,Z1052⟩,⟨(R u82 Z1328 82),Z2904,(R u82 Z1328 82),(R u82 Z1328 82)⟩⟩,⟨⟨(R u65 Z440 65),(R u34 Z1802 34),Z3619,(R u65 Z440 65)⟩,⟨(R u48 (R u15 Z786 15) 48),(R u34 Z2125 34),Z3918,(R u48 (R u15 Z786 15) 48)⟩,⟨(R u82 Z1121 82),(R u48 (R Z2459 u47 47) 48),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨Z1400,(R (R Z3015 u114 114) u121 121),Z1400,Z1400⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1444,(R u126 (R u125 Z3212 125) 126),(R u1 Z104 1)⟩,⟨(R u15 Z530 15),(R u34 Z1911 34),Z3758,(R u15 Z530 15)⟩,⟨Z917,Z2200,(R (R Z4053 u29 29) u93 93),Z917⟩,⟨Z1218,Z2679,Z1218,Z1218⟩⟩,⟨⟨(R u65 Z227 65),Z1643,Z3328,(R u65 Z227 65)⟩,⟨Z611,(R u48 Z2019 48),Z3835,Z611⟩,⟨(R u82 Z998 82),(R u48 Z2242 48),Z4154,(R u82 Z998 82)⟩,⟨Z1264,(R u126 Z2794 126),Z1264,Z1264⟩⟩,⟨⟨(R u7 Z323 7),(R Z1769 u33 33),Z3495,(R u7 Z323 7)⟩,⟨Z678,(R Z2063 u112 112),Z3884,Z678⟩,⟨(R u18 Z1083 18),Z2329,(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨(R (R Z1363 u31 31) u59 59),(R (R Z2910 u119 119) u128 128),(R (R Z1363 u31 31) u59 59),(R (R Z1363 u31 31) u59 59)⟩⟩,⟨⟨(R u65 Z447 65),(R u98 Z1827 98),Z3635,(R u65 Z447 65)⟩,⟨(R u48 Z793 48),(R u34 Z2135 34),Z3929,(R u48 Z793 48)⟩,⟨(R (R (R Z1179 u71 71) u95 95) u119 119),(R (R Z2615 u55 55) u59 59),(R (R (R Z1179 u71 71) u95 95) u119 119),(R (R (R Z1179 u71 71) u95 95) u119 119)⟩,⟨Z1413,(R Z3093 u59 59),Z1413,Z1413⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z1538,(R u63 Z3269 63),(R u65 Z130 65)⟩,⟨Z548,(R u98 Z1936 98),Z3787,Z548⟩,⟨Z950,(R (R Z2219 u111 111) u123 123),(R (R Z4063 u29 29) u93 93),Z950⟩,⟨Z1225,Z2690,Z1225,Z1225⟩⟩,⟨⟨Z275,(R (R Z1656 u95 95) u128 128),Z3339,Z275⟩,⟨Z615,(R u48 Z2029 48),Z3848,Z615⟩,⟨(R u82 Z1009 82),Z2258,(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨(R u18 Z1297 18),Z2859,(R u18 Z1297 18),(R u18 Z1297 18)⟩⟩,⟨⟨(R Z402 u71 71),Z1789,Z3559,(R Z402 u71 71)⟩,⟨Z721,(R u57 (R u45 Z2076 45) 57),Z3896,Z721⟩,⟨(R u82 Z1103 82),(R u126 Z2374 126),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R (R Z1389 u95 95) u123 123),(R (R (R u57 Z2935 57) u59 59) u61 61),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨Z459,(R u98 Z1837 98),Z3644,Z459⟩,⟨Z815,(R u98 Z2152 98),(R (R Z3945 u29 29) u93 93),Z815⟩,⟨Z1184,Z2630,Z1184,Z1184⟩,⟨Z1425,Z3112,Z1425,Z1425⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2380077 ok2380077)
