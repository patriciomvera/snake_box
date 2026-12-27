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
private def s2387273 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 35737953542169) (lf 13872528070709319761976) (lf 141838208024582)) (node (lf 810733705035423890) (lf 56630687899719) (lf 3178821) (lf 810733705035423890)) (node (lf 1482921) (lf 132505178546321) (lf 136349106503696) (lf 1482921)) (node (lf 35737416572945) (lf 1612345848116297798) (lf 35737416572945) (lf 35737416572945))) (node (node (lf 110511187435657) (lf 136902151184553) (lf 16443613373) (lf 110511187435657)) (node (lf 118207768879239) (lf 7047028807) (lf 3440987) (lf 118207768879239)) (node (lf 819750800968704134) (lf 14564368595) (lf 113262583201856) (lf 819750800968704134)) (node (lf 132504104607913) (lf 132506789404841) (lf 132504104607913) (lf 132504104607913))) (node (node (lf 918828892453707914) (lf 106115557138589) (lf 3383707) (lf 918828892453707914)) (node (lf 6789122479188201341064) (lf 13691871370) (lf 3539307) (lf 6789122479188201341064)) (node (lf 8560118009301034123400) (lf 119311441649815) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 7852171315) (lf 16175177933) (lf 7852171315) (lf 7852171315))) (node (node (lf 936845490254913672) (lf 11806492703664302850080) (lf 3211569) (lf 936845490254913672)) (node (lf 2214830105) (lf 1504246261309063238) (lf 3424633) (lf 2214830105)) (node (lf 15906218125) (lf 119311441666201) (lf 15906218125) (lf 15906218125)) (node (lf 1396146674501828630) (lf 203417436569682) (lf 1396146674501828630) (lf 1396146674501828630)))) (node (node (node (lf 9799024774) (lf 66524279021593) (lf 136904835801273) (lf 9799024774)) (node (lf 47830433718291) (lf 118211393167559) (lf 3162439) (lf 47830433718291)) (node (lf 56628003282983) (lf 696403) (lf 131951596797976) (lf 56628003282983)) (node (lf 97318524526737) (lf 128108608413863) (lf 97318524526737) (lf 97318524526737))) (node (node (lf 614411) (lf 9150418326558640242840) (lf 8658034753) (lf 614411)) (node (lf 819738705199775878) (lf 14564335817) (lf 3514795) (lf 819738705199775878)) (node (lf 3288670247) (lf 14832836821) (lf 131954281152576) (lf 3288670247)) (node (lf 8855234388183685070992) (lf 136905372803241) (lf 8855234388183685070992) (lf 8855234388183685070992))) (node (node (lf 385035) (lf 12953559197) (lf 3490079) (lf 385035)) (node (lf 7969822190145161560200) (lf 7315628109) (lf 3285391) (lf 7969822190145161560200)) (node (lf 352267) (lf 118761685827734) (lf 352267) (lf 352267)) (node (lf 12685058227) (lf 1974385) (lf 12685058227) (lf 12685058227))) (node (node (lf 10134659219) (lf 869298094524989600) (lf 3506487) (lf 10134659219)) (node (lf 4362346521) (lf 13960339654) (lf 3416479) (lf 4362346521)) (node (lf 96768768688294) (lf 977398781112287384) (lf 96768768688294) (lf 96768768688294)) (node (lf 100617327796375) (lf 2007157) (lf 100617327796375) (lf 100617327796375)))) (node (node (node (lf 2617434119) (lf 106115288719513) (lf 1121530463204868280) (lf 2617434119)) (node (lf 3691175955) (lf 127008023109831) (lf 3490127) (lf 3691175955)) (node (lf 10846928735012546469894) (lf 118211795902611) (lf 131951865233436) (lf 10846928735012546469894)) (node (lf 132503030849705) (lf 1908841) (lf 132503030849705) (lf 132503030849705))) (node (node (lf 13624369291) (lf 21072674858) (lf 3227907) (lf 13624369291)) (node (lf 84122774184073) (lf 1663051) (lf 3506535) (lf 84122774184073)) (node (lf 7046897705) (lf 1761367) (lf 126458199326806) (lf 7046897705)) (node (lf 434227) (lf 199018853187658) (lf 434227) (lf 434227))) (node (node (lf 647215) (lf 35738222010417) (lf 3260709) (lf 647215)) (node (lf 6936696433977169445004) (lf 14832771277) (lf 3391859) (lf 6936696433977169445004)) (node (lf 4094009387) (lf 66526426882121) (lf 4094009387) (lf 4094009387)) (node (lf 16443187381) (lf 132507057856721) (lf 16443187381) (lf 16443187381))) (node (node (lf 14161207443) (lf 106115221553312) (lf 3440955) (lf 14161207443)) (node (lf 88521223381137) (lf 62127843418129) (lf 3441023) (lf 88521223381137)) (node (lf 11745444006) (lf 23220420682) (lf 11745444006) (lf 11745444006)) (node (lf 100617260679318) (lf 16712114389) (lf 100617260679318) (lf 100617260679318)))) (node (node (node (lf 13355901063) (lf 106115288703129) (lf 2007229) (lf 13355901063)) (node (lf 5838921751) (lf 963883583378350214) (lf 3490135) (lf 5838921751)) (node (lf 127005338443943) (lf 1744981) (lf 117659958689846) (lf 127005338443943)) (node (lf 106114751766673) (lf 66527500754985) (lf 106114751766673) (lf 106114751766673))) (node (node (lf 112709673787531) (lf 4362575917) (lf 3449251) (lf 112709673787531)) (node (lf 119307817394327) (lf 5302214667) (lf 3391851) (lf 119307817394327)) (node (lf 12416589993) (lf 1540279456911376406) (lf 1966192) (lf 12416589993)) (node (lf 100617462112403) (lf 1941613) (lf 100617462112403) (lf 100617462112403))) (node (node (lf 792721505079361672) (lf 11806208974138999439392) (lf 3408175) (lf 792721505079361672)) (node (lf 8117414157133615890572) (lf 15906480269) (lf 3309941) (lf 8117414157133615890572)) (node (lf 15906218155) (lf 12691760790363645214744) (lf 15906218155) (lf 15906218155)) (node (lf 1499191) (lf 132506990739664) (lf 1499191) (lf 1499191))) (node (node (lf 86321931657363) (lf 1745101) (lf 3350935) (lf 86321931657363)) (node (lf 88521156264080) (lf 132505178595529) (lf 113259361976336) (lf 88521156264080)) (node (lf 62125695688745) (lf 14832738461) (lf 62125695688745) (lf 62125695688745)) (node (lf 35737953558553) (lf 66528305946681) (lf 35737953558553) (lf 35737953558553))))) (node (node (node (node (lf 1138823) (lf 66524816023605) (lf 136905641238745) (lf 1138823)) (node (lf 954848893111279762) (lf 56630687948871) (lf 3227973) (lf 954848893111279762)) (node (lf 1482925) (lf 941365585509941392) (lf 105563317338136) (lf 1482925)) (node (lf 62126769446953) (lf 1612345848116297766) (lf 62126769446953) (lf 62126769446953))) (node (node (lf 900812294652502150) (lf 136902151184537) (lf 134156258083004) (lf 900812294652502150)) (node (lf 118209782161559) (lf 14027399367) (lf 3490139) (lf 118209782161559)) (node (lf 1035923583082487942) (lf 14832804051) (lf 117660629778496) (lf 1035923583082487942)) (node (lf 132503030800529) (lf 136904835915977) (lf 132503030800529) (lf 132503030800529))) (node (node (lf 139275) (lf 12953559221) (lf 3244303) (lf 139275)) (node (lf 7969714099905612644488) (lf 1679437) (lf 3178861) (lf 7969714099905612644488)) (node (lf 1400875) (lf 118211661586583) (lf 1400875) (lf 1400875)) (node (lf 4094107701) (lf 16175177901) (lf 4094107701) (lf 4094107701))) (node (node (lf 7674638256168252833928) (lf 106115557171377) (lf 3408183) (lf 7674638256168252833928)) (node (lf 2214830097) (lf 114363102478534) (lf 3449251) (lf 2214830097)) (node (lf 1433647) (lf 136903762043033) (lf 1433647) (lf 1433647)) (node (lf 1396146674501730326) (lf 203417436569650) (lf 1396146674501730326) (lf 1396146674501730326)))) (node (node (node (lf 188423) (lf 106115288719541) (lf 136905574121688) (lf 188423)) (node (lf 3691192343) (lf 127007486189767) (lf 3408207) (lf 3691192343)) (node (lf 56628540153895) (lf 712787) (lf 136349643374616) (lf 56628540153895)) (node (lf 132503030849709) (lf 15571148998) (lf 132503030849709) (lf 132503030849709))) (node (node (lf 10403029131) (lf 4094058539) (lf 8657969217) (lf 10403029131)) (node (lf 963853893275631750) (lf 15638077641) (lf 3408231) (lf 963853893275631750)) (node (lf 3825541159) (lf 16443449557) (lf 1687630) (lf 3825541159)) (node (lf 8855301943827363070096) (lf 1080992019110232232) (lf 8855301943827363070096) (lf 8855301943827363070096))) (node (node (lf 647179) (lf 12685058205) (lf 3522847) (lf 647179)) (node (lf 10470252690) (lf 14027432139) (lf 3375473) (lf 10470252690)) (node (lf 96218878664843) (lf 118211594469526) (lf 96218878664843) (lf 96218878664843)) (node (lf 16443154611) (lf 70926084186217) (lf 16443154611) (lf 16443154611))) (node (node (lf 10403094675) (lf 106115490054320) (lf 3522871) (lf 10403094675)) (node (lf 4362346513) (lf 13893189830) (lf 3359103) (lf 4362346513)) (node (lf 96768768688294) (lf 1117012018828214424) (lf 96768768688294) (lf 96768768688294)) (node (lf 101167352135846) (lf 8121131093) (lf 101167352135846) (lf 101167352135846)))) (node (node (node (lf 4764917767) (lf 136902151184567) (lf 136904768684216) (lf 4764917767)) (node (lf 5838659603) (lf 118211393151111) (lf 3408215) (lf 5838659603)) (node (lf 10847144907794660253702) (lf 14363033811) (lf 1425454) (lf 10847144907794660253702)) (node (lf 106114751783057) (lf 66528037642343) (lf 106114751783057) (lf 106114751783057))) (node (node (lf 13624500363) (lf 21072592938) (lf 3293443) (lf 13624500363)) (node (lf 101715094462613) (lf 5302231115) (lf 3539303) (lf 101715094462613)) (node (lf 11879653543) (lf 48934106488855) (lf 131955757547606) (lf 11879653543)) (node (lf 3691405331) (lf 199018853187626) (lf 3691405331) (lf 3691405331))) (node (node (lf 9961593105863934033926) (lf 35738222010401) (lf 3309861) (lf 9961593105863934033926)) (node (lf 8117288054694580748428) (lf 15906513101) (lf 3424627) (lf 8117288054694580748428)) (node (lf 7315365933) (lf 66526426882073) (lf 7315365933) (lf 7315365933)) (node (lf 16443220149) (lf 132507057856689) (lf 16443220149) (lf 16443220149))) (node (node (lf 12013756563) (lf 178126521466952) (lf 3473723) (lf 12013756563)) (node (lf 106113677893785) (lf 62127843385361) (lf 3473791) (lf 106113677893785)) (node (lf 1450033) (lf 23220338762) (lf 1450033) (lf 1450033)) (node (lf 1515577) (lf 16712114357) (lf 1515577) (lf 1515577)))) (node (node (node (lf 13356032135) (lf 136902151184565) (lf 1941725) (lf 13356032135)) (node (lf 100615582834835) (lf 1035941177416278150) (lf 3539287) (lf 100615582834835)) (node (lf 127005875314855) (lf 6241820755) (lf 1490998) (lf 127005875314855)) (node (lf 132504104607917) (lf 66528037642281) (lf 132504104607917) (lf 132504104607917))) (node (node (lf 95118293082253) (lf 4362575901) (lf 3482023) (lf 95118293082253)) (node (lf 119307280507017) (lf 5302214667) (lf 3441003) (lf 119307280507017)) (node (lf 15637815465) (lf 1540278906820018198) (lf 2031736) (lf 15637815465)) (node (lf 12081062034) (lf 7584194637) (lf 12081062034) (lf 12081062034))) (node (node (lf 936836693155217544) (lf 11806492703664571351088) (lf 3440943) (lf 936836693155217544)) (node (lf 270359) (lf 8707854109071898132620) (lf 3342709) (lf 270359)) (node (lf 12685025453) (lf 136903762043093) (lf 12685025453) (lf 12685025453)) (node (lf 31339772796967) (lf 132506990739632) (lf 31339772796967) (lf 31339772796967))) (node (node (lf 99516339658901) (lf 14228750536) (lf 3375425) (lf 99516339658901)) (node (lf 105563922038928) (lf 114912858284177) (lf 117657408552976) (lf 105563922038928)) (node (lf 35737416622097) (lf 121510263619740) (lf 35737416622097) (lf 35737416622097)) (node (lf 66524816023607) (lf 13872528070710125199448) (lf 66524816023607) (lf 66524816023607))))) (node (node (node (node (lf 1204359) (lf 66524279119897) (lf 136905641238713) (lf 1204359)) (node (lf 954862087250813074) (lf 56630151012359) (lf 3293509) (lf 954862087250813074)) (node (lf 12081004712) (lf 1080978823225868432) (lf 1245208) (lf 12081004712)) (node (lf 91882494582086001678942224) (lf 1612345848116068390) (lf 91882494582086001678942224) (lf 91882494582086001678942224))) (node (node (lf 1138699) (lf 136901614182553) (lf 3129472) (lf 1138699)) (node (lf 118209782145171) (lf 14564270279) (lf 3539291) (lf 118209782145171)) (node (lf 1035927981128999046) (lf 16443416787) (lf 1572928) (lf 1035927981128999046)) (node (lf 132504104607889) (lf 136904835915945) (lf 132504104607889) (lf 132504104607889))) (node (node (lf 385041) (lf 106115557073053) (lf 3408159) (lf 385041)) (node (lf 7969822190145161576596) (lf 6241755211) (lf 3244397) (lf 7969822190145161576596)) (node (lf 368683) (lf 118761685926086) (lf 368683) (lf 368683)) (node (lf 7852204085) (lf 132507057627309) (lf 7852204085) (lf 7852204085))) (node (node (lf 3422740499) (lf 106115557171361) (lf 3424567) (lf 3422740499)) (node (lf 4362346525) (lf 114363102478534) (lf 3187075) (lf 4362346525)) (node (lf 3154468903) (lf 136903762026649) (lf 3154468903) (lf 3154468903)) (node (lf 1396146124410372118) (lf 203417436438578) (lf 1396146124410372118) (lf 1396146124410372118)))) (node (node (node (lf 319495) (lf 136901614297269) (lf 136905574121656) (lf 319495)) (node (lf 5838675991) (lf 127008023060679) (lf 3440975) (lf 5838675991)) (node (lf 56628540203047) (lf 5839151123) (lf 1277980) (lf 56628540203047)) (node (lf 106114751783081) (lf 15571148966) (lf 106114751783081) (lf 106114751783081))) (node (node (lf 13624254603) (lf 172627352502314) (lf 3162371) (lf 13624254603)) (node (lf 963870385950048390) (lf 15638143177) (lf 3424615) (lf 963870385950048390)) (node (lf 3825606697) (lf 14564368533) (lf 136353267253326) (lf 3825606697)) (node (lf 1466419) (lf 1117020816129196200) (lf 1466419) (lf 1466419))) (node (node (lf 385031) (lf 12684992669) (lf 3178789) (lf 385031)) (node (lf 10470252682) (lf 14832738507) (lf 3457393) (lf 10470252682)) (node (lf 11544125578) (lf 1777753) (lf 11544125578) (lf 11544125578)) (node (lf 12685090997) (lf 13577380161132188991536) (lf 12685090997) (lf 12685090997))) (node (node (lf 10403111059) (lf 106115490054304) (lf 3359035) (lf 10403111059)) (node (lf 35736342732825) (lf 1712209) (lf 3383707) (lf 35736342732825)) (node (lf 11812593834) (lf 190221686292554) (lf 11812593834) (lf 11812593834)) (node (lf 101167352135830) (lf 8121131061) (lf 101167352135830) (lf 101167352135830)))) (node (node (node (lf 4765048839) (lf 136901614297257) (lf 2007277) (lf 4765048839)) (node (lf 3691175943) (lf 127007486173319) (lf 3424599) (lf 3691175943)) (node (lf 10847144912192706764806) (lf 117661972979858) (lf 105565330604086) (lf 10847144912192706764806)) (node (lf 132504104607919) (lf 62129454243881) (lf 132504104607919) (lf 132504104607919))) (node (node (lf 909820593553113227) (lf 1548349) (lf 3326211) (lf 909820593553113227)) (node (lf 119307280507029) (lf 630859) (lf 3309929) (lf 119307280507029)) (node (lf 12416524455) (lf 1540279456911474758) (lf 136353804124246) (lf 12416524455)) (node (lf 450611) (lf 199018852991018) (lf 450611) (lf 450611))) (node (node (lf 114910844559497) (lf 35738221944865) (lf 3326245) (lf 114910844559497)) (node (lf 8117414157133615939732) (lf 14027432077) (lf 3178869) (lf 8117414157133615939732)) (node (lf 11879686315) (lf 66526426865689) (lf 11879686315) (lf 11879686315)) (node (lf 16443154581) (lf 132507057660081) (lf 16443154581) (lf 16443154581))) (node (node (lf 14161240211) (lf 1679561) (lf 3506491) (lf 14161240211)) (node (lf 106113677893777) (lf 132505178595533) (lf 3506559) (lf 106113677893777)) (node (lf 35737416622125) (lf 1810525) (lf 35737416622125) (lf 35737416622125)) (node (lf 35737953558581) (lf 136355885252788) (lf 35737953558581) (lf 35737953558581)))) (node (node (node (lf 84122371432583) (lf 136901614280857) (lf 1941693) (lf 84122371432583)) (node (lf 118207768879251) (lf 1035945575462789254) (lf 3342681) (lf 118207768879251)) (node (lf 100617059360903) (lf 7852433491) (lf 126456051843126) (lf 100617059360903)) (node (lf 132503030833297) (lf 13282196226605859799080) (lf 132503030833297) (lf 132503030833297))) (node (node (lf 112710479126669) (lf 4094074909) (lf 3514795) (lf 112710479126669)) (node (lf 119307280490633) (lf 614411) (lf 3457387) (lf 119307280490633)) (node (lf 15637881001) (lf 119311441748167) (lf 131956831289446) (lf 15637881001)) (node (lf 1482805) (lf 7584194605) (lf 1482805) (lf 1482805))) (node (node (lf 936845489248239752) (lf 11806492703664571351072) (lf 3457327) (lf 936845489248239752)) (node (lf 19193397270) (lf 1695823) (lf 3252619) (lf 19193397270)) (node (lf 15906250925) (lf 119311441764505) (lf 15906250925) (lf 15906250925)) (node (lf 31339772796951) (lf 132506990543024) (lf 31339772796951) (lf 31339772796951))) (node (node (lf 117108525703317) (lf 1630279) (lf 3522881) (lf 117108525703317)) (node (lf 160532187676712) (lf 132505178595473) (lf 1179664) (lf 160532187676712)) (node (lf 62126769446959) (lf 843875) (lf 62126769446959) (lf 62126769446959)) (node (lf 31339772715033) (lf 13872528070710125199416) (lf 31339772715033) (lf 31339772715033))))) (node (node (node (node (lf 1204363) (lf 66524816023593) (lf 136905641107641) (lf 1204363)) (node (lf 1237015) (lf 12027736546106405347334) (lf 3342661) (lf 1237015)) (node (lf 1368103) (lf 1728595) (lf 126454038577176) (lf 1368103)) (node (lf 106114751783085) (lf 1612345298024710182) (lf 106114751783085) (lf 106114751783085))) (node (node (lf 352267) (lf 7084382990303170461848) (lf 8658034801) (lf 352267)) (node (lf 118209782145159) (lf 15638012103) (lf 3318163) (lf 118209782145159)) (node (lf 1035927981531652230) (lf 14295916693) (lf 126456722931776) (lf 1035927981531652230)) (node (lf 7084346957107568115856) (lf 136905372803273) (lf 7084346957107568115856) (lf 7084346957107568115856))) (node (node (lf 647185) (lf 12953559213) (lf 3440927) (lf 647185)) (node (lf 7969822190145161576584) (lf 7315497035) (lf 3342701) (lf 7969822190145161576584)) (node (lf 385067) (lf 118761685926038) (lf 385067) (lf 385067)) (node (lf 12416622771) (lf 15906480301) (lf 12416622771) (lf 12416622771))) (node (node (lf 5570224147) (lf 106115288670369) (lf 3473719) (lf 5570224147)) (node (lf 2214797329) (lf 13960339658) (lf 3219847) (lf 2214797329)) (node (lf 1360113478899417126) (lf 136903761928345) (lf 1360113478899417126) (lf 1360113478899417126)) (node (lf 101717107859607) (lf 203416228479026) (lf 101717107859607) (lf 101717107859607)))) (node (node (node (lf 581639) (lf 106115288719529) (lf 136905573990584) (lf 581639)) (node (lf 47832447000599) (lf 118210990497927) (lf 3457359) (lf 47832447000599)) (node (lf 56628003266567) (lf 679955) (lf 126454307012636) (lf 56628003266567)) (node (lf 97318524493969) (lf 15503769766) (lf 97318524493969) (lf 97318524493969))) (node (node (lf 11476885643) (lf 21072674866) (lf 3187075) (lf 11476885643)) (node (lf 1253401) (lf 8560262142083443769480) (lf 3457383) (lf 1253401)) (node (lf 7046832169) (lf 9003002018649834406036) (lf 1753174) (lf 7046832169)) (node (lf 3691421747) (lf 1117024664621220008) (lf 3691421747) (lf 3691421747))) (node (node (lf 647175) (lf 1581121) (lf 3195173) (lf 647175)) (node (lf 10403070090) (lf 15906480331) (lf 3482023) (lf 10403070090)) (node (lf 1417261) (lf 66526426882133) (lf 1417261) (lf 1417261)) (node (lf 12416622741) (lf 13577380161131920359472) (lf 12416622741) (lf 12416622741))) (node (node (lf 12013723795) (lf 106115489988768) (lf 3391803) (lf 12013723795)) (node (lf 35736342732817) (lf 44535523123217) (lf 3408255) (lf 35736342732817)) (node (lf 11812593830) (lf 23220420690) (lf 11812593830) (lf 11812593830)) (node (lf 101167352037526) (lf 1675405039931916340) (lf 101167352037526) (lf 101167352037526)))) (node (node (node (lf 11208417415) (lf 136901614297241) (lf 2007261) (lf 11208417415)) (node (lf 5838659591) (lf 127008023044231) (lf 3473751) (lf 5838659591)) (node (lf 100617059377319) (lf 14228807826) (lf 113261912113206) (lf 100617059377319)) (node (lf 132503030849681) (lf 66527500755017) (lf 132503030849681) (lf 132503030849681))) (node (node (lf 86321394720907) (lf 4362575925) (lf 3350935) (lf 86321394720907)) (node (lf 101715631349911) (lf 647243) (lf 3342697) (lf 101715631349911)) (node (lf 15637749927) (lf 1540279456911474710) (lf 1884262) (lf 15637749927)) (node (lf 417811) (lf 199018181902378) (lf 417811) (lf 417811))) (node (node (lf 114910844690577) (lf 35737953509409) (lf 3162407) (lf 114910844690577)) (node (lf 8117414157133615939724) (lf 15906611405) (lf 3277173) (lf 8117414157133615939724)) (node (lf 12684992683) (lf 66526426767385) (lf 12684992683) (lf 12684992683)) (node (lf 9002857885867424759956) (lf 132506789224625) (lf 9002857885867424759956) (lf 9002857885867424759956))) (node (node (lf 14161436819) (lf 1745097) (lf 3522875) (lf 14161436819)) (node (lf 106113677861009) (lf 114912858316945) (lf 3539327) (lf 106113677861009)) (node (lf 35737416622121) (lf 14832803997) (lf 35737416622121) (lf 35737416622121)) (node (lf 35737953558569) (lf 2039929) (lf 35737953558569) (lf 35737953558569)))) (node (node (node (lf 92919001391241) (lf 106115288604825) (lf 1810621) (lf 92919001391241)) (node (lf 100615582834823) (lf 5973286983) (lf 3391835) (lf 100615582834823)) (node (lf 127005875364007) (lf 7852499029) (lf 131953610063926) (lf 127005875364007)) (node (lf 106114751733905) (lf 136905372803303) (lf 106114751733905) (lf 106114751733905))) (node (node (lf 112711552966797) (lf 4094009373) (lf 3547567) (lf 112711552966797)) (node (lf 119309428072601) (lf 113813212455051) (lf 3506539) (lf 119309428072601)) (node (lf 15637749897) (lf 119311441748119) (lf 15637749897) (lf 15637749897)) (node (lf 4094074931) (lf 1639371844329504812) (lf 4094074931) (lf 4094074931))) (node (node (lf 936845490254913676) (lf 11806492703664571285536) (lf 3522863) (lf 936845490254913676)) (node (lf 1318945) (lf 5302214727) (lf 3375481) (lf 1318945)) (node (lf 15906349229) (lf 136903762043081) (lf 15906349229) (lf 15906349229)) (node (lf 1396146674501828646) (lf 132506722107568) (lf 1396146674501828646) (lf 1396146674501828646))) (node (node (lf 117110136316053) (lf 56630151028807) (lf 3547567) (lf 117110136316053)) (node (lf 1417385) (lf 132505178579089) (lf 131951059927056) (lf 1417385)) (node (lf 62126769446957) (lf 1892455) (lf 62126769446957) (lf 62126769446957)) (node (lf 66524279136281) (lf 13872528070710125068344) (lf 66524279136281) (lf 66524279136281))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb9a29fc2a904f5 0x116a2a0c2eb0546 0x150e256845b89c6 0x151629b83930a75) (w 0x11f22a3c4ed08f5 0x138c270447d887e 0x15261b0827a89c3 0x10922a5c39307f5)) (q (w 0x13aa220c44109d6 0x13b4236454d89da 0x1214253845288db 0x12ba2a7c27301fa) (w 0x154e1c385518876 0x10942a6c54d09bd 0xbaa2a5c54b0aab 0x4dc1d7455784fa))) (q (q (w 0x156e165853e8ab3 0xb2c174455d85d2 0x13ac27684ca8abf 0x9ea276c425079e) (w 0x112a2b0c2f705f6 0x4340b34563887e 0x159e0be82608acb 0x13da2b4c4f50849)) (q (w 0x112c2b5c425087e 0x144611d85108897 0xd222b6c08703d9 0x1574175456f8142) (w 0x3ae07584fc8abb 0x5b22b8c1fb03bd 0x11b423d45738316 0x15d6079852488db)))) (q (q (q (w 0x104a2bbc11f0719 0x133c247457986c6 0x15ee0d08270891f 0x1192248c4a90921) (w 0x10f423a44398872 0x11be274846e8afb 0xb8a2bec57d0945 0x13c421242e38522)) (q (w 0x15ae2b5846a89e3 0x11722a4c35d0a91 0x1c065445d8876 0x138c24a40cb819a) (w 0x111a24ac447019b 0x10fc22f457f8872 0x1236066848c88bf 0x1606123818704dd))) (q (q (w 0x11222c1c11f03e1 0xd8c207443d887a 0x14940fd853a8893 0x61c08245858a36) (w 0x162624082728b0f 0x11522c5c24704dd 0x161a21bc0fd086e 0x6541354455831a)) (q (w 0x163608f816e8b0f 0x13a424f458f832a 0xba2249c4930b23 0x109c29d45938522) (w 0x1494214853a8b2b 0x41422a858a8b2f 0x11922ccc5130b17 0x66c137445b88b6))))) (q (q (q (q (w 0x47c0b84465848e 0xb9c14e80330b37 0x151c275459d85d2 0x143a275c42504be) (w 0xe4c1c2450f8476 0xd741888346870b 0xf6c15583ac8623 0x72c0dd454787ba)) (q (w 0x45c0c6816e8b3f 0x13d625484f48b43 0xf7a2cac5950a71 0xc122d1c2a9055a) (w 0xba417582a90596 0x133621d84cc8b4b 0x169e13b82790609 0xba22d4c4e309a5))) (q (q (w 0x4e40d345ab8526 0x16be27484628b5b 0x10b2157c13d055d 0x422685b189ca) (w 0x13a426845b381fa 0x10bc21680008b6b 0xb9c151829c885b 0x5540a6442f85d6)) (q (w 0x16e627484588b6f 0x11da2ddc2f904f5 0x10ec233443f887e 0x41c0a181708877) (w 0x16f619583f488ef 0x13f2268c5b909a1 0x133c25e45b9808a 0x55c0ad816c897b)))) (q (q (q (w 0x16fe099816c899f 0x8ba21dc43b095d 0x13a425c44af836a 0x12ea2e0c4630973) (w 0xedc269c4d309c6 0x171621f822c8b87 0x12b22e3c3910701 0xa4417544ad89c6)) (q (w 0x1726194827a89c7 0x172e00b801b0691 0xf641ee813b0759 0x16be2d7849e8b9b) (w 0xb9a2e7c37d0a4d 0x4f41d545d18062 0xba22e9c40b081e 0x4d409145d5854a))) (q (q (w 0x9ba2ebc1f103da 0x12022ecc271039a 0x120613980010b62 0x6be0d781b30b65) (w 0x9bc13681390451 0x16c61c8840c8367 0xbaa2edc2a50531 0x15242b745dd8062)) (q (w 0x102c09e840e8adf 0x17860c9816c8bbf 0x7b2046c08d01b9 0x13a422245e38372) (w 0x10942a683fe89d3 0x15362c884ee87ff 0x6d41b785af03c1 0xae424045af8616)))))) (q (q (q (q (q (w 0x6841ed42b38566 0x17961cf83de8573 0xd2a24fc4e9093d 0x16fc0b844e98522) (w 0x179e15882e68b7f 0x3722b5c56b03c1 0x15fc0f0444b8896 0x109427a84988bd3)) (q (w 0x13be277842489eb 0x102a243c48704e5 0x12a424c45eb87a2 0x17b621f84f68933) (w 0x11aa2f7c4250466 0x641a3446b88fe 0x684135447f868a 0x17ce23581e48be3))) (q (q (w 0x17d623f829b0689 0x48a2fbc2150825 0x17e60f581ed002e 0x3722fdc4ad0701) (w 0xe4c1c045fd8132 0xe3409a84128bff 0x46c1c64601874a 0x9ca302c3a50c07)) (q (w 0x6c14c44838906 0xe3a303c38b071a 0x102a2acc38b0ab2 0x4dc1d54609873e) (w 0xd2c051836a8c17 0x1214139436b868a 0x1216279842484e7 0x1092251c4a90945)))) (q (q (q (w 0x2640f044a98bda 0x12a6254822e89e7 0xdba2f6c23504d5 0x9aa2a6c4250a9a) (w 0xa0c170460d827a 0x184614883448c1f 0x103a309c39f07b1 0x27418846158426)) (q (w 0x10ce21980008623 0x221ac4350001 0x113407e40018862 0x113622780fc8863) (w 0x3f2227c45101f9 0x13dc21240fd88a6 0x11462728488884b 0x1132229c4e508ad))) (q (q (w 0x1374000444d89ce 0x115e26e84828003 0x10ca227c4c9089d 0x129c1394433894e) (w 0x10d623c843484e7 0x183a23cc0030b39 0x16442454483856e 0x129e11d825c8913)) (q (w 0xf72264c59109dd 0x1c42eb44dd85ae 0x110423d44e5800a 0x13de1e085cc89cf) (w 0xb9a122c24504dd 0x139c130459d859a 0x185e0b9805e8c1f 0x7aa2f6c1f30bd9))))) (q (q (q (q (w 0x12241b646198266 0x12260f9826c86db 0x41230dc4a30961 0xba230ec21b0442) (w 0x1886001861f853a 0x12d2311c2e70582 0x12f424b44b584e6 0xa0c1be83350762)) (q (w 0x104a312c30b056e 0x1dc27246278426 0x18a62d484a089cb 0x36406b806b0109) (w 0x18ae1c883d8810b 0xdde1bb837904f5 0xc5a1bcc437098d 0x18b61a4834500e2))) (q (q (w 0xe2a317c1a504dd 0xa8c1ec4631851a 0xaac1ed4633854e 0x28c1a4463587ba) (w 0x18e6050834a8c6f 0x18ee16482c50761 0x18f61c782a70719 0xcd2315c62b0701)) (q (w 0xa34316463f8506 0x10dc26d428d84ee 0x190e109826a8c83 0xe341c5801b0241) (w 0x7bc0e381ba8c8b 0xd34207464783e2 0xc842ad464983e6 0x19361d3827a8c97)))) (q (q (q (w 0x193e1af835b04f5 0x18c2328c3a30715 0xa9430346318746 0xd9413d46538716) (w 0xb4429f465586ce 0x834206453f8652 0x16a41f0465787e6 0x37c02d465989e2)) (q (w 0x18fe185863e8cb7 0x22c06e44f589ea 0x197e09d83aa8cbb 0x1182330c2910715) (w 0x174a0c2c185089a 0xfba226c27707e2 0xf861f083e70382 0xa2613b82890c59))) (q (q (w 0x91c230c2430209 0x5fc0c184368cc7 0xe6408583828ccb 0xe6607a826c8217) (w 0x1722333c21304d9 0xb3c1ec45c9859a 0xb8e17a839f05c6 0xf7a2ddc2f50b75)) (q (w 0x5241db46698272 0xa5614a82e88cd7 0x13a2336c321062d 0x103a036c07500da) (w 0xab42ac466f83ce 0x89420946718716 0xa2c3284673874a 0x194618583368517))))))) (q (q (q (q (q (q (w 0x100233ac30b0669 0xf4c13544018aaa 0xf0c20e861d081a 0xfcc2074555882a) (w 0x19e6195840c8cef 0xdb615b836d0905 0xf6233dc43f0461 0xe0216bc27b05ae)) (q (w 0x23c2d7443b8876 0x16be1cf838a811f 0x103226cc43309b1 0x1c400441d383a6) (w 0xa4c1a4467d802e 0x8dc100825c8527 0x5d40bb80fc8403 0x5de0cb816c82eb))) (q (q (w 0x19fe2df812502e1 0x1a060b785b702e1 0xe32341c2c105cd 0xb2c16046858232) (w 0xdcc24983348597 0x67c10f82708927 0x90410c826c8d0f 0x9160cc82448d13)) (q (w 0x1ae06b806b01b1 0xf72345c1370249 0xd8c282468d82b6 0x5c2347c1f90b0a) (w 0x15443154691820e 0x12ec25683828c57 0x1a5619e855c8d27 0x19f61a2867d0691)))) (q (q (q (w 0x1a5e07f818b0a8d 0x1a4a34cc3d702d9 0x1bc0044693820e 0xb2e16582e88d37) (w 0x192e174864b0691 0xd2c1a382a50535 0x1a7e08e86808d3b 0x19fa350c11f03dd)) (q (w 0xba417382910066 0x1a961eb840a8d47 0xe2c1c781370241 0x1a3e347851a8243) (w 0x14e4353c2fd09f9 0xe3a0bdc17d02f6 0xa4409046a98522 0x4d40dd81ec8243))) (q (q (w 0x1aae32381230202 0x43e08781090b65 0xf92356c1b507c9 0x117c0b343e58b6a) (w 0x1ac60da81de8d5f 0xa44271864b09d1 0x192e190869489c7 0x1a5615682a70691)) (q (w 0xeca359c39f0719 0xb3416046b586fa 0x171e2e3840a859b 0xa7235bc2a70539) (w 0xe9c1ec46b9854a 0x14402284f88d77 0x1af604c833689f3 0x109235fc4f90a25))))) (q (q (q (q (w 0x14429045c58b8a 0x47404f81f08d83 0x1b160c5816e8d87 0xc5214cc63d0531) (w 0xf0c34b46c78646 0x4e409a816e8d2f 0x1a5634a83ac8d93 0x1472365c2b705c1)) (q (w 0x88413846cd86fa 0x103c156860a8d9f 0xe4c1e646d1881a 0x30a36ac17d0da7) (w 0x123417046d78042 0xe7c1ed4335866a 0x19a61d48668891b 0xfcc21181cd0819))) (q (q (w 0x1b6e15b83708db3 0xa6a180c30104f5 0x1b7618b862d000a 0x102409e82ad075d) (w 0x1b860a383b28dbf 0x33a371c3a50719 0x93421146e58062 0x84c0f546e786ee)) (q (w 0xdf42a984848dd3 0x82c121826c8aa7 0xd4e1a985048dd7 0x83c13846ed8a76) (w 0x6ea378c18d0ddf 0xeaa379c1cb00ee 0x14ba155c2ab0d32 0x72c0f546998dda)))) (q (q (q (w 0xd1415385f48ddb 0x1bde123826a8deb 0x1bc0dd46f9830e 0x5a237dc1ef03d6) (w 0x4dc0b746fd8286 0xba2380c13b0dff 0x1502155c6b70556 0x19722a0c2750582)) (q (w 0x66c08246b781c2 0x6640cf81048e07 0x3ae07585248e0b 0x1a1a079c0f30d11) (w 0xd4c297468781ee 0x1a2617c86ba86a7 0x1a3a2eac2a90ba9 0x109c36a468f849e))) (q (q (w 0x1a8e00186a28d77 0xa222a5c4270a95 0x16fc155428986be 0x422180528557) (w 0x14e08e86468003 0x16da221c37d0705 0xb9c0b781710066 0x6c1c4868a8b6f)) (q (w 0x82c121826a8b7f 0x1b562d081050d17 0x1c1e01981590299 0x412384c20b04d5) (w 0x1c36107870b8416 0x1c3e0b781170209 0x151a388c14d02d9 0x5b40ac84cf0c86)))))) (q (q (q (q (q (w 0x5660b7811f0b42 0x48a389c3070d39 0x1c5637d81bb000a 0x1c3238bc29b0691) (w 0x47c368415982b2 0xa762a0829c8e33 0x7ba2a0c033085d 0x18f41d7471b8e32)) (q (w 0x4cc37d43af871a 0x1c7e1cf840c8e3b 0xe3a390c18d0209 0xadc1b942998532) (w 0x1c9615b83b68e47 0x3e2393c325068d 0xb64020472985fa 0x1cae05181ec8083))) (q (q (w 0xeba09bc1370df5 0x63413543af823e 0xd04055472d8442 0x29605281ec8e5f) (w 0x782398c03305cd 0xf4c2064733836a 0x1cde0dc81ea8e6b 0xf5c0d282e709f1)) (q (w 0x144c20683a70b92 0x161c1358423081e 0xf8a27cc26b0e6a 0x6d41be86e109a6) (w 0x1cd61cf864489a7 0x13461f184d102cd 0x17c427c83f30e05 0x91c08244f984d6)))) (q (q (q (w 0x1c0e33184f88be3 0xea420684210571 0x14aa210c70309f2 0x17040ef44f9856e) (w 0x6d41be810d0dc2 0xb1c18e84b48b83 0xf8c150812f073a 0xe0c1c383b707ce)) (q (w 0xdf40a385c102ce 0x119c25e855108ba 0x6d40ef84630b6a 0x187421044b5821a) (w 0x1ce6092816e8e07 0x1ce423f808f0a61 0x14741ba837b0646 0x1bf239dc5070dce))) (q (q (w 0x11bc1c18233020e 0x118e23384630aa2 0x118c0ef81070d89 0x1cec28d81b506fa) (w 0xb441ed83910c6a 0x1024211851307ba 0x7cc1ed8405073e 0x108411082230426)) (q (w 0x155438182470336 0x1b1620283da88c7 0x141a37ec4b50a61 0x23e37e808f096a) (w 0x146428b830b06d9 0xc8c2fa808f0a3a 0xf2407a82fd06f6 0x3e416882ed06ea))))) (q (q (q (q (w 0x9bc1cf84090dce 0x105c1ed863507ba 0x88c10981f307ee 0x1c0c123819b0842) (w 0x108a047c4630aaa 0x66c123808f0d8a 0x23e21085550e06 0x66c0e8c1d10209)) (q (w 0xdb615c83db0846 0xdee29b85c10a35 0x1c2c28981f30c8a 0xee409c81950843) (w 0x4d41c6837a88c7 0x7cc2898421041e 0x14ac27c82e086f7 0xb861c5866104fa))) (q (q (w 0xd3434c85cb024a 0x146600187108843 0xb8413e86750a5d 0x108428c81250716) (w 0x119c234848f0932 0x41c10c851b0d62 0x1c34364816f020a 0xbb41dc81f306f6)) (q (w 0xdb41e1846307be 0x10741ed42e1811e 0x13f2131c26306db 0x66c38640e781ce) (w 0x98c170841b07b6 0x59c22d86b086f7 0x146c29b8147021a 0xdec32285130843)))) (q (q (q (w 0xae41ed8173032a 0x7cc13182e10836 0x98c1b6826a84c7 0xae6022851284c7) (w 0x6540d282e189fa 0x1abc212426384c6 0x116e17e83de86f7 0x14aa134c1f304d1)) (q (w 0x5f412f446380a2 0x14661f98596891f 0x183a2aac30b0d59 0x66413745c183f6) (w 0x13ee02284fa8b97 0xed60b681430769 0x4560b3800d0229 0x452008c0110225))) (q (q (w 0xeda089c43108a6 0x12f41d941158bce 0x46608c86e28d5b 0x103a33dc67b0849) (w 0x25421646af8436 0x1b8e03c80ac8d8b 0xfba1ffc69907fd 0x114c218431d863a)) (q (w 0x1c0e0da84a88dfb 0xe72357c3f30d5d 0xa861c183870542 0x1b121c3c1a508b5) (w 0x51c2e2439d8122 0x17161e0827a88b7 0xf9a362c3f10b75 0x10ca18ec3e3063a)))))))) (q (q (q (q (q (q (q (w 0x44a026c04d0092 0xf14326470b828e 0xc021e2c3dd07be 0xdf41f342ff85fe) (w 0xdd411a84228603 0xeac156840e8c9b 0x180a388c65707e6 0xde41df4603827a)) (q (w 0xb1e16383be86f3 0x104a39dc4db0639 0xd9e10b83a306ce 0xede27784b9076d) (w 0x7340f5473d86fa 0x1c323473f8392 0x1bea3a0c0870d02 0x198c2e54743822e))) (q (q (w 0x5bc2894745820a 0x6060c082608e8f 0x17a604c85e90bf9 0x57e0af815b0919) (w 0xbf41d481a307bd 0x1d2e0be84ea8e93 0x191224ac4950ca1 0x5f4360474d8266)) (q (w 0x130e21684c28e9f 0x104a3a8c11b0df5 0xf402d4753873e 0x1d5e010805a8eab) (w 0x103a3acc03d01a5 0x1ac372475b87e2 0x1ec06242db85b6 0x1d7601b805a8dcb)))) (q (q (q (w 0x35a3a5c42b0e95 0x7ec29642db85b6 0xc2c1f3475f8a2e 0x51c1194761836a) (w 0x1d961e086128ec7 0x4123b3c2bd06e5 0x434221476982aa 0x1db607b826e8ed7)) (q (w 0x1dbe08081030351 0x14323b8c04709f9 0x6642dc40e381c6 0x66c1354773820a) (w 0x1dde10686768eeb 0x1bea2bdc20f0af5 0x9241cc47798e7e 0x91607a82448733))) (q (q (w 0xba41a483210b75 0x1562274c4e90522 0x15661488671051a 0x1394323801b0d55) (w 0x19c6080875089cb 0xa441a446ab841e 0x1dd612387748ea3 0x15723bdc3930801)) (q (w 0x1c9c1fa477d8522 0xd042ed43f58b7a 0x5740d445bd8032 0x26e04d85e28353) (w 0x17e22edc71d04e1 0x58402045e38e2a 0x58621585668083 0x1ce22b3c4270da5))))) (q (q (q (q (w 0x10a42e046d381fe 0x1c561e183dc8b83 0x1c9e121876f0e11 0x4da377c19f0ddd) (w 0x98c34a8101041e 0x9cc1de80fc8d2b 0xbcc102820907d6 0xf3c20083fb05e2)) (q (w 0x133427884e1079a 0x2342824205890a 0x15a421e85b901ee 0x3721e6c52f01be) (w 0x1bac2ed43fb81c2 0x51c33d45db879a 0x91c2ed81048e73 0x176e1e686eb04da))) (q (q (w 0x11741cd83930e15 0xffc242840107da 0x14e40828699029e 0x84413781730a76) (w 0x7642ed81f3041e 0x83c33183cd0dd6 0x1194082439b8bb6 0x15ee375857b07ff)) (q (w 0x4121cdc3cd0736 0x9c412386fb0266 0x1bac1cd82130cce 0x1514200439b879a) (w 0x234284435386a6 0x38e07184fc879b 0x1426298808d0a0d 0x142a1e6c3cd0a65)))) (q (q (q (w 0x9ca285c535011a 0x384286427385e6 0x1bec09985e281c3 0xeec084854e85e7) (w 0x3f417882728777 0xbc6080874284e7 0x6b4298c1470bdd 0x99c17981010bf2)) (q (w 0x83c3b942678a26 0x144c13386eb05e6 0xe0c1f683ba84cf 0xff41aa83570dc2) (w 0x53c2a2877b06fa 0x14e429b853b0a0a 0x138427784b9020a 0x84410784f1095a))) (q (q (w 0x144c135870903e6 0x151422142f384ce 0x12b41aac5390a6e 0x9943bc84f1020e) (w 0x83c082426585e6 0x9bc3758271048e 0x17e2132c26704ca 0x6b43b142678c32)) (q (w 0x9ce1de827285e7 0x159c10483cf07d6 0xd4c27e85450a96 0x133429b853b0a0a) (w 0x5cc29c8699090a 0x6f407c824904d6 0x99437c82f1020a 0x90c0c9826a81f3)))))) (q (q (q (q (q (w 0x1be4178810501f2 0x4ac13940f984ca 0x1dec2b383cf07d6 0x121426685450a96) (w 0x13f429c853b0a6e 0x90c135817306aa 0x13c42568105037a 0x6f613286f905e2)) (q (w 0xdf406e83330701 0x14bc29c85370a8a 0x37c07c80f7037a 0x13c42568569087a) (w 0x142c3bd850881f3 0x10f406f8699079a 0x3e40f982110ad2 0x6f62d0810481f3))) (q (q (w 0x99407c85810dd6 0x8260c6827081f3 0x4143bd81f30df1 0x41c1aa42738a6e) (w 0x13f42a282048667 0x1a2c0c981730a0a 0x9942d0853b04e6 0x28c19981ee840b)) (q (w 0x1684139820b040a 0x3e429d84f1095a 0x1662102c53904ca 0x372105c6eb0de2) (w 0x9f41a48273810e 0x13c421e84ad0702 0x14dc2a2837d0ad2 0x3e406f8205069a)))) (q (q (q (w 0x9940b185390416 0x37c139869481f3 0x3e41cd8569087a 0x1bac1ff42058a26) (w 0x3e4102857a8417 0x65434b86d4840b 0x118a07cc0f9040a 0x144c1cd85130ab2)) (q (w 0x91c2e5420581f2 0x8142d083ae84cb 0x13a4231420581f2 0xe6c212856304e6) (w 0x37c07c82050a26 0x3e410286ab0416 0x3e607c82050b1e 0x1c5a102c74f02cd))) (q (q (w 0x82e18b82770642 0x1a72139c30b0601 0x81c0c0420b8416 0xc0627b827a8303) (w 0x6ec0e581c90845 0xc861be87248377 0x19c214dc2a70535 0xc16042a78c06)) (q (w 0x42c07e433385ce 0xd4e1cf86528217 0x1b6a1aac5eb0845 0x39c28243578992) (w 0xe6e16884dc81cf 0x14aa1ddc57d0461 0x1764082435786ae 0xfae1d485f6879b))))) (q (q (q (q (w 0x8221f6c2170e55 0xa3c2b74209843e 0x1494072850c87ff 0x1e404e80c28993) (w 0x13760a38512899b 0x17d2270c5110a51 0x1b74274c3230652 0x126419c44f78bea)) (q (w 0xb9c00182cc8673 0x14428942cd8c3e 0x142e01b80d28a13 0x144610686ed081d) (w 0xa4a052c1b90149 0x4e417840a7814e 0xc00380aa8373 0xa4e0958166800f))) (q (q (w 0x1822294c3c30d19 0x5742f2453587e2 0xa4c089454b8c26 0x153e31380f88227) (w 0x2f606c80bd00b5 0xa2c09a867904f5 0xbaa2b3c3a5071a 0x18a41b942cb8596)) (q (w 0xac41b9456f87ce 0x1536185854c8afb 0xdca2c7c4990ce9 0x127c1b945cb8616) (w 0x130e26183be893f 0xb9c02e802d0081 0x4140c582e08083 0x104c20783a90a32)))) (q (q (q (w 0x102c28c81048bb7 0x1a241d385f58786 0x96411d850c8bef 0x494351868084b3) (w 0x16ac2d68105041a 0x4e42fb827b05c6 0x180e2cb85db0b76 0x180c294859d0845)) (q (w 0x9ec1e083d9080a 0x176c2dd81390bee 0xe9c2e245db8b2e 0x16ec2ed83df07ba) (w 0x10ac29245c58b2e 0x17162e285db8a72 0xcbc05980690101 0x5ec2104081868e))) (q (q (w 0x149c25a85148167 0xd0c27280b38166 0x144a210c16d0a26 0x89c05086d30166) (w 0xb82059c10503e6 0xd2405981e702d6 0x55c20f80810842 0xf0c373852902b6)) (q (w 0xf2413b81cd020a 0x103c0f985df07ee 0x176c2cb853507e2 0x12d428d40818b8a) (w 0x5bc28980b38a6e 0x4142d5820d024a 0x108c1e183d307a2 0x102c1fb83c90646))))))) (q (q (q (q (q (q (w 0xfc420781f30bbe 0x4962ed85970a6a 0x146c1be843b0e65 0x7cc20583910a6e) (w 0x111a0b5c087081e 0x14141be83fb0bf6 0xf0c37385370a1a 0x5ac10b820d020a)) (q (w 0xd1c1a2808704fa 0x103c1c88081024a 0xfc429a840b0bbe 0x171413b85db0b2e) (w 0x5ae1a0855c8103 0x108c29480a50209 0x6ec0f642278bb6 0x100c327859d044e))) (q (q (w 0x16ec1ec83a90812 0x5ae1ad85db02d6 0x22c06e857f0e65 0x14140b5868f0a36) (w 0x7f4320416b86c6 0x5440e1830907de 0x8cc1f383e30e66 0x11bc2da8439095e)) (q (w 0xdf40da8445088e 0x54628a808b01ba 0x7f61c0827d0ab9 0x167406e81bb0ad9) (w 0x2940fe84b30ac6 0xdf4289818b020a 0xea420483910b72 0xb8c29383d902a2)))) (q (q (q (w 0x176c1ad85bb07ba 0x5ac1b185030c9e 0x5461fb808101d6 0x5420b5c529034d) (w 0x2042ed864f0782 0xfc420540818b2e 0x5320a8c3d70b76 0x176a0aac1550e62)) (q (w 0x5462cb815502a2 0xc2c11d83bb06dd 0x50c29281558a1a 0xc2a041a786ea) (w 0xddc0d3414d829a 0x176c040852f05f2 0xf0c0ab8422834f 0x14d40d3814d02af))) (q (q (w 0x2042ed85bb07e2 0xf0434141a78b2e 0x69c2ed83dd0e62 0x11b412c415182a2) (w 0x144c0a3817b0462 0x13f428680ef02da 0x73408286e70a4a 0xf6c1d4840f03e6)) (q (w 0x9ec1f886a502a2 0x8d42cb82f905ea 0xbd413d83f10bd6 0x552077c59705f2) (w 0x108c1ba8377028e 0xbd413d83f10bd6 0x5b4289852505f2 0x14bc0a886a501de))))) (q (q (q (q (w 0xbd413d83f10102 0x188a077c59705f2 0x17941ef83c1074e 0x734082415187ba) (w 0xb3421141558a52 0xe9c1cf83d3080a 0x17d41ec417b82a2 0x19a4040815502f6)) (q (w 0x14da0d3c59701de 0x104a0ddc1470d6a 0xde4269422787a6 0x96628d81f703ea) (w 0x14541be85c30ec1 0x178c059814704b2 0x4140a7818b0a26 0x14dc20783e907e6))) (q (q (w 0x188416082c30a5e 0xf6417383a90562 0x69c11386890c26 0x2041e480ef02a2) (w 0x3be2ed859707ee 0xd20a7c49f0bf9 0x19a40aa40358e62 0x175407741558b2e)) (q (w 0x834358851a834f 0x57c211422783e6 0x11ac11381050786 0xe3433a81070936) (w 0x1c7c2d7827d0ace 0x204297834d073e 0x16ec19582f50a7e 0x7e428d422781de)))) (q (q (q (w 0x144c2f182598166 0x1024292850502da 0x55c211815b07b6 0xf2408180ff0786) (w 0x40e077832b07ee 0x9620abc01309b1 0x14140b685130bf2 0x108c0e4814d0a4a)) (q (w 0xea41e883d7020a 0x9661fb83c9081a 0x734082813906d9 0x8541068104859b) (w 0x5340b685130166 0x1024166842307aa 0xf24081825903e6 0xbd432a853f07ee))) (q (q (w 0xb9c11385bb0656 0x176c2cb808101de 0xea40b58422829b 0xf040a883d90806) (w 0x5ae077808105ea 0x55a171c6570209 0x194433a83e10112 0x22618580cd0b52)) (q (w 0x108c12c84090599 0x22425d83b10772 0x1414012810306fa 0xc6419583650582) (w 0xac41a6855b05ea 0x14bc2ed85970852 0x5342e485370102 0x9629281a701de)))))) (q (q (q (q (q (w 0x146c04d86c30011 0x108c0e480eb029e 0x100c20481050616 0xda41ec818b0322) (w 0xb0413c82cf02d6 0x1724012862102a2 0x2042cb85db0a5e 0x53415881a701de)) (q (w 0x9f41858492804b 0x176c297822705d2 0x3bc1a680810b2e 0x96012814d0562) (w 0x20601282fd0bb5 0x103c10681f30165 0x165c08283f70c26 0x4ec0ce81970a26))) (q (q (w 0x106c20b83dd07b2 0x176c1e48081004a 0x103c0aa84228113 0xf740ce81050a32) (w 0x20404485970e92 0xcba04dc5db004a 0x103c0bd81cf024a 0x1054082827b0816)) (q (w 0x26c1e183c1083a 0x2242cb87490bee 0x2262ed8081004a 0x195c32284bd0375) (w 0x65c1e984970a26 0x9f429781510cea 0xf0408282e90c9e 0xd3404083b90786)))) (q (q (q (w 0x942cb87490112 0xccc35c409b8bb6 0x7f2059c2e90c9e 0x9e408a84bb095a) (w 0x144c1be81470166 0x184c0cb83910a6e 0x165c04d83dd07b2 0x2242ed8081004a)) (q (w 0x125a040c52b004b 0x189431f83b90c56 0x13f2044c37d0506 0xdcc18d845705de) (w 0x144c26281970db6 0x1c940a28147077e 0x124425184b90d96 0xf241c084b10956))) (q (q (w 0xdf404082b70bb6 0xc3c0db856e8137 0x5240a284c28167 0x8c432686da81df) (w 0x12fc21f84a30207 0x2cc07787250982 0xf2404d8285056e 0x26e1be80810bb6)) (q (w 0xdca081c1490205 0x2cc21a84870612 0xe0400a827f0206 0x10fc25684a30706) (w 0xec426084bb097e 0xf641c884030136 0x193c16183c107ba 0xd341be80890a5e))))) (q (q (q (q (w 0x20415b85970bb6 0x193c32940898a6e 0x2241cf86130782 0x2262ed8597004a) (w 0x26e08681b509a1 0x9f414185af0a6d 0xbb41a6830b066a 0xadc2cb835b0a5e)) (q (w 0x2042ed808905fe 0x412081c5b90167 0x123408c86d90316 0x4562ed8597073e) (w 0x62c0c886d90209 0x4962ed859707ae 0x50c392869302dd 0x4ee1c8837d02da))) (q (q (w 0x45429b812507b6 0x144c059830305a6 0x22429f82a90206 0x22601285db0102) (w 0xdca059c6dd0625 0xdf41d884bf0946 0x165c2ed839f0a6e 0x186c1b94103856e)) (q (w 0x16441b941158702 0x49615b84830916 0xadc185837d0229 0xf7c29b83910506) (w 0x4562cb85db0bca 0x14d429b830b0249 0x65c08a82ed05fe 0x144023851309fa)))) (q (q (q (w 0x4562cb85db0112 0x14d4205813b0a6d 0x165c04482ff07e2 0x40a092c5db032e) (w 0xf7437a83b9060e 0x22401285e507be 0x65c09285970bb6 0x144023851309fa)) (q (w 0x9608a85db0a5e 0x32406380170dc5 0x89400f85790282 0x2261d483eb0346) (w 0x9ea012c0250101 0x16ec30983c10516 0x102a040c5350a56 0x1472081c3d9082a))) (q (q (w 0xe0208ac37d036a 0x14dc13e84ad06fa 0xe4401282e909e2 0xc2c19d41038206) (w 0x2060408102824b 0x1494081c4e704b9 0xbf411a80eb004a 0x1d6c2dd413b8102)) (q (w 0x4ee040813b03e6 0x9429284a70a19 0x103c27381f30283 0x3ac01285bb07e2) (w 0xfc41aa414d85fa 0x53417c85bb06ee 0x13c2040c0810276 0xe2a09dc3e30b52))))))))) (q (q (q (q (q (q (q (q (w 0x14820a6c6070546 0x11dc119414f8ebe 0x126419d415183ca 0x55e0be860e82ab) (w 0xcea0b5c3e509dd 0xf720bdc37305be 0x7432d419d85fa 0x6ee1d083de834f)) (q (w 0x74a0f2c07901a5 0xadc1da41d3839a 0x55e215815683fb 0x15a20edc1db0541) (w 0x12b427842258922 0x8642c342278706 0xa16185872284b3 0x1af439983f90aa9))) (q (q (w 0x334252846b0132 0x33618584a10b52 0x9c00581450b65 0x13bc237844b0462) (w 0xa8619c8568804f 0xa942e442a38506 0x129a154c2e705d2 0x9427740e581ca)) (q (w 0xb3e2f98424859b 0x3fe07f83c30a8d 0x10c216fc1b50bdd 0x112c1ce822f046e) (w 0x94212843f035e 0x12c02781af849e 0x98411c81f705df 0x94220847b04be)))) (q (q (q (w 0x22c225425f849e 0xc3e07886d685f3 0x149209dc37d0275 0x14da074c50501d2) (w 0xa0c092431386fa 0x193c32a80aa824b 0xc6e19283168157 0x3aa197c66d081e)) (q (w 0x9c2199c0df00b2 0xe6c18143358332 0x7b40d684a88607 0x168c1b44339810e) (w 0xd0638f87530656 0x16921a2c7010755 0x41205cc0b90e5e 0x1c6c08b81cb0df2))) (q (q (w 0x3e410981ef03da 0x3e410986f886ab 0x1c641f9810486d3 0xda407c8213022e) (w 0xda61c783aa822f 0x72c2de840d055a 0x84c0c684550a22 0x9aa1b6c0f90dd2)) (q (w 0x84c08b836d0ef2 0x1c6208bc35501f2 0x84c13587790832 0x6405c436d81f2) (w 0x199c28880b98b4a 0x1ba43bc86fb00de 0x11521bac0f90426 0x84c1ba871907e6))))) (q (q (q (q (w 0x45c1b6819301f2 0x157c175411786aa 0x10341c485a486ab 0xdb607c82130c2a) (w 0x1df413e82a109f5 0x144c1a6832b0b4a 0xd5418242a1810e 0x153c1d1838905d2)) (q (w 0x4140cc836d0542 0x3e410982670266 0x84c37b41e983d2 0x7a408d810501f2) (w 0xa8620c86d084cf 0x84c0f4826b04ce 0x37c22541e981f2 0xba417684ec84cf))) (q (q (w 0x74c0b983910712 0x99c07c86670bb2 0x7a408081230a72 0x412091c017010e) (w 0x1bbc13881e982b6 0xcae10986fa860b 0x9e4003877d0755 0x2ac20680f704ea)) (q (w 0x1cfc28881cb0cce 0x84c34d832b0202 0x199a055c6e900de 0x21c13382130ef2) (w 0x8ca091c12301f2 0x51c0b3845908de 0x1bbc0e481e88397 0x7a6109866704e2)))) (q (q (q (w 0x99e09981990209 0x99c135823508b5 0x48c0f681ad03de 0x99e28980f90426) (w 0x72432181730395 0x6b40f7810704ce 0x3e4109812303da 0x14ac28985b90a26)) (q (w 0xc143334117822e 0x20a091c2130dd6 0x19dc0eb832d00d2 0xa82034c3f30486) (w 0x9ac12381050236 0x48c07b80690e0a 0x84c37481ed0732 0xe2405581ee80d3))) (q (q (w 0x84c295829505d2 0x15c1d581170b2a 0x195c3458677055a 0x165403481e90426) (w 0x6643214083822e 0x20c08240ab848e 0x20e08b85950156 0x1b441f4831307c5)) (q (w 0x14bc04381ef09c6 0x10f42d4808d07f6 0x1414117847508e2 0x9ac11a852b0a1a) (w 0x3dc07a8083033e 0x1a40d681e901be 0x1a608b85950426 0x4cc08d82a104d5)))))) (q (q (q (q (q (w 0x83c08086fb041e 0x2362d082b88107 0x13fa055c4270a02 0x45c04180ab011a) (w 0x165408b408380d2 0x1c6439b80b8811b 0x1bac1f986770e36 0x9ea055c2130e4e)) (q (w 0x1a417040b986aa 0xab42de8368822f 0x195c33b871b0e32 0x84c37c810507e6) (w 0x47c05586fa8237 0x1c4408240ab8426 0x45c37c811b0156 0x234109808300d2))) (q (q (w 0x20e07a82e080d3 0x20c232870d04d9 0x4dc13140838492 0x16e2046c0690202) (w 0x234082868b034a 0x23603485130e1a 0x66c38a82110e51 0x20c2bd808d0eea)) (q (w 0x112a041c52b00d2 0x1be436a408d8672 0x5640348083032a 0x1a60348083032a) (w 0x148a041c58d01fd 0x149a055c52704e6 0x20207ac0250276 0x123a07fc2dd0c9e)))) (q (q (q (w 0x9d41ff41178856 0x48e21481808237 0xd1a09bc27709d1 0x3c4044407780ee) (w 0x1be03780768113 0x1a203bc20d0e21 0x20c387413b8a12 0x14428981950d16)) (q (w 0x20e03480f90b2a 0x40404182130e39 0x5662de838e81f3 0x20c10986f90379) (w 0x19dc0ac80768303 0x7bc03482dd0202 0x178a034c0830426 0x3e403b81050df2))) (q (q (w 0x4120acc0830426 0x1a637c811f00d2 0x60634581810275 0x3e4041821300d1) (w 0x23c09d818102b2 0xc4c11340698106 0xc2c0b540838a6e 0x386070850481f3)) (q (w 0x14ec0ff808b0ad5 0x36209dc51b0a0a 0xae06780cb0056 0x32e28d82f90a09) (w 0x3520acc5490999 0x3cc071402b8056 0xb5a071c0e701ab 0x3aa079c3290a7e))))) (q (q (q (q (w 0x60607380df0412 0x66e06381cf0185 0x11bc39985ed095d 0x6f62238439088a) (w 0x72629982730a79 0x4ae098812b0705 0x4c624682d30bc9 0x141429280ed0a19)) (q (w 0x72e0a3856481db 0x1acc24681330e69 0x7a616082ea83af 0xb2c00d80190c8d) (w 0xac42e5401b8012 0x5f42a284ec83db 0x1a7a0ffc539004a 0x1400d42098006))) (q (q (w 0x14029420f8006 0x84603484c880a7 0x174415f80390069 0xe62be82e6806b) (w 0xa4433083d705d1 0x2e614880b88427 0x128c225806706e5 0x24c0bd40678ad2)) (q (w 0xe7c0a64093861a 0x71c2c1417b8a96 0xbac01982ca838f 0x89611286ca844f) (w 0x99e1fe8257079d 0x1372148c17d0395 0x150c3b5429582c6 0xae62d882a18aca)))) (q (q (q (w 0x372160c6f3068d 0x14140dec08b037a 0x90c31780df01ee 0x16e40d280690a36) (w 0xe6402042d3804a 0x41409e813f004a 0x67417e83c305a6 0x942dc81a5070e)) (q (w 0x198c01240418a56 0x1060288040827b 0x940d0860d04c5 0x6763828024827f) (w 0x9436785f104dd 0x7cc1f482b88343 0xecc1e584b50136 0xdf415084590972))) (q (q (w 0xe3204dc3f70aca 0x6742dc41a58e9a 0xe6215cc3f30543 0x108c0d4819d0436) (w 0x58c01282b906ee 0x86c150419d8082 0x1adc28241a9804a 0x19d410dc52f0892)) (q (w 0x14340d4840f069a 0x6941d283a3033a 0xae4012806902c6 0x59c083838f04fa) (w 0x11d422e843d0932 0x26c29b823308e6 0x26e0b98295036a 0x37c0cec1bd0049))))))) (q (q (q (q (q (q (w 0x9ac01282230a0a 0x26e012809b04de 0x940d4c0690a35 0x103204dc09b037b) (w 0x1a1c28242338832 0x8b423a843d0d6e 0xa54082850d036a 0x9241218247046a)) (q (w 0x16e40de80250136 0x8ba020c0410b2a 0x9204dc23d0362 0x674282422f8c3a) (w 0x37c034851b04b2 0x144c2ca819504de 0x108a11ec0250082 0x14bc1fa87510606))) (q (q (w 0x2dc07b80bf0bd2 0xeb40da823d0452 0xf6c1ee8635027e 0x161c0f980690a36) (w 0x16540ca826f01be 0x2de01280410a26 0x119c29584bd03f9 0x41c2df86b105d2)) (q (w 0x146c131816f07a2 0xee40ca81f300d2 0x144c01280b70b0e 0x54205bc5950082) (w 0x1114223846f0872 0x38c282808b0cba 0x1cb408281b50326 0x146c0208513030e)))) (q (q (q (w 0x2fe0128069016e 0x14bc04c84950bf9 0x1abc1a680bf06c6 0x64c082851b01c6) (w 0x144c3968069030e 0x2fe01280b70082 0x94034819d0a35 0x2dc13582230a0a)) (q (w 0x9405f826f01be 0x1043908512816f 0x9405b8243048e 0x4f437f8262817f) (w 0x2dc02085130b2a 0x86a09ec0bf004a 0x16a41f183e90bfa 0x14dc1be81b508e2))) (q (q (w 0x12bc23a843d0232 0x144c0d080df046a 0x8bc124850d0082 0x90c123813d020a) (w 0x6f405f8025016e 0xb3a020c425004b 0x9416f81b502ca 0x2fe0128260816f)) (q (w 0x97209ec02504b5 0x941e7413f804a 0x596012856a82a3 0x13c20cac0250881) (w 0x94277419d804a 0x6f601285688343 0x112a0fec0250909 0x9427a421b804a))))) (q (q (q (q (w 0x80601282008447 0x1962114c0250aa5 0x94254422f804a 0x91e01284ea847b) (w 0xdea12cc0250e79 0x9433d425b804a 0x986012870284bb 0x1532131c0250801)) (q (w 0x94307426b804a 0x39601280e484df 0x9a14ac02505bd 0x9417c4027804a) (w 0xa8e01282a28543 0x23215cc025076d 0x94041408d804a 0x5ae012816a8107))) (q (q (w 0x14c2081c0250205 0x9409d42cf804a 0x32e01280ca8277 0xd5a169c0250e71) (w 0x9407c42d7804a 0x19e012806681f3 0x99a112c0250449 0xd8c1604025804a)) (q (w 0x85c22483ed0146 0xb061a6841084cf 0xb7e0c781890209 0x1ab2170c1b502c9) (w 0x11ea17cc1fd06fa 0x33c06b4303832a 0xe4c221406b80d6 0x804332873a819f)))) (q (q (q (w 0x40403b40d7817e 0xc1624c81bc8403 0xd341c7827d0cea 0xab41a2430d8a5e) (w 0x8bc08a80f88653 0xc2c1f483f30df6 0x126435e86cc81f3 0x14bc1a6830b037a)) (q (w 0xef415e810e822b 0x6c422186e104b2 0x147c28e8147036e 0xc2c08a876107ce) (w 0x16a40fe84bd095a 0x40437d852f033a 0xab419483ab0a26 0xc3407c840d0722))) (q (q (w 0x126435e40f98a5e 0x14bc1a6830b037a 0x18ec18f8480822b 0x8bc0db836f0ece) (w 0x147436682730502 0x12f40ce85a90946 0xcdc33a801303fa 0x4540de84990616)) (q (w 0xcda009c52f069a 0x55a08ac30b0e82 0x2ac08a851301d2 0x85c0f881ad0392) (w 0xcdc043801300d2 0x6f40ce84990b52 0x7cc297830b069a 0x4e07c86df071a)))))) (q (q (q (q (q (w 0x10423e80ed0281 0x3b61e386e68157 0x85428982910a35 0x37c06b40f98d92) (w 0x146c16c81b501b2 0x1dc0e681cf0db2 0xddc07680f9020a 0xc4c282827b0156)) (q (w 0x16a40f983f70a72 0x10422f847d033a 0x1b7c1ad835f049e 0x14dc0098363080e) (w 0x149403480ca80ef 0x1de009836300ee 0x3a407382650c39 0x4c1b1807701be))) (q (q (w 0x9c432f823280ef 0xd7c06f80e904da 0x80437d40ab86c6 0x2ac1b180ca81af) (w 0x1de03b80d70026 0x32c06f866304d9 0x2ac07480ca8157 0xe9436f85bd03de)) (q (w 0x1dc1c6838f0d52 0xb3a009c01306c6 0xc143284077836a 0x35e181813c8157) (w 0x18b2076c4cf0a25 0xbb411240f98c66 0x4f603b8512822b 0x50c14a41418316)))) (q (q (q (w 0x4f60a0813d02da 0x135c25b81db0639 0x7d40fb844f086e 0x78400881de8283) (w 0x38e07180ea8023 0x18220e4c0db016d 0x6440c5875303a2 0x73e0ab85388323)) (q (w 0x6f209fc1fb027d 0x7cc046415582aa 0x7462ab833a811b 0x76e2e9866f0d51) (w 0x3720efc56105c9 0xc1c15881f1893e 0x21c175806901d6 0xcfc053800883eb))) (q (q (w 0x73c29240a780e2 0x5c417e851301d2 0x7cc051806905d2 0x29c01981f503ce) (w 0xc4c1f340a785d6 0x7ac0d6819d0b52 0x20a0e7c3070d52 0x14ec29c85370726)) (q (w 0x20e083860b0822 0x73c04181db0ab1 0xbf417d8325067e 0x7d405382e90ac2) (w 0x6e038801a8107 0x3ac01b85dd01a5 0xc9c03484c901be 0x7c2053c6c7062a))))) (q (q (q (q (w 0x20c0538307010e 0xbac00d82b100e2 0x9f418381548037 0x6c1a180870a5e) (w 0x20e078850a8037 0x2b400c800303d1 0x1c418a82790036 0x29e11381708033)) (q (w 0x484109822702d9 0x49c113867e815b 0x48409340ad815a 0x86c2f084c88243) (w 0xcc01880830242 0xba405685a705d6 0x21c33e80170152 0xc8c19380710036))) (q (q (w 0x6419f83430c5a 0x144c05b851a802f 0x5c1a18087014e 0x9ea00bc01b0032) (w 0x77c15f802d0eae 0x9e418b40198ac2 0xb603d80d08037 0x9c4136818d08c1)) (q (w 0x160430e40318df2 0x6d428d40718062 0x1a410c813b00d2 0xc4364858b00e2) (w 0x14bc04c821a8063 0x37c03480718a36 0x37c10d40838062 0x8fc085831c8153)))) (q (q (q (w 0x6d404d82610626 0xe7421984d50a6e 0x143427e804309c6 0x22c282857501ee) (w 0x2a404380950122 0x10425685a9087e 0x1a428d824f033a 0x1dc2021c0830062)) (q (w 0x2a4045850501ee 0x10c29580690a36 0xcf435c40318062 0x184400b87508087) (w 0x2ac1f48648802f 0x1412041c16b02ca 0x21c271409b8542 0xd3c15983728153))) (q (q (w 0x40a056c30b06a2 0x1cdc37d408d811a 0x7842bf80dc816f 0x37603481b281a3) (w 0x6aa047c08f01fd 0x144a07bc0690372 0x15440fe40ff8d02 0xaec335410b8886)) (q (w 0x8f40ee821a8243 0x15442d48140824f 0x674137837d0472 0x4ee2e0824703fa) (w 0x1a820b5c4e30a5d 0x11b409f416d838e 0x68c0dd41ab895e 0x8e409481848347)))))))) (q (q (q (q (q (q (q (w 0x4fc2e08571046e 0x6162318512827f 0x6ce0c4818701d5 0x66e050801d0335) (w 0x6e603481c90a35 0x6ee06f82450799 0x404110824901b9 0x3760dd80df04e2)) (q (w 0x90417080df0911 0x67c0cc81050116 0x1414034851b01ba 0xdda045c0e701c2) (w 0x87c3a240dd86c2 0xcd2070c08b01be 0x412070c0e101be 0x38604580e10d0e))) (q (q (w 0x38410c826d0486 0x354070c0df0116 0x6042cc408b8116 0x22c06f81b90a26) (w 0xb5402c408b81c2 0xa3c157405980c2 0xf401d827b020a 0x22c0d380ea8077)) (q (w 0x3a2030c08b01d2 0x1f401d40d58116 0x740cd80c70186 0x18406a80a101d6) (w 0x22c264808b01be 0x3ac00e87548077 0x22c06f85490992 0xee04580e90076)))) (q (q (q (w 0x3a2030c08b01d5 0x760458061003a 0x5bc0b881390ed1 0x11fc00d827a81c3) (w 0x30c03e80050236 0x3a400e80df0142 0x1b0200dc08b0992 0x4140c7851303fe)) (q (w 0x3a406f80c100f6 0x412060c0eb0992 0x56c06081cd0272 0xbb406f829700b2) (w 0x15241b180a1003a 0x6c1ae82ff0ac2 0x22c01d80eb01d2 0x22c31c80e8803b))) (q (q (w 0x6c002801d0cda 0x14fc2a482d500d6 0xec07484c90036 0xe04580df0006) (w 0x16130825305c1 0xb4416a81e5062d 0x92c082401b84f2 0x14aa01dc24d003b)) (q (w 0xc5a02cc27d022a 0x37c1a5801b00ea 0x3a42a4835d0992 0x5cc199401b8116) (w 0xac0fd823501ae 0x28c04e80b50a36 0x132406f801b0176 0x14fc1b1853b00b2))))) (q (q (q (q (w 0x22c074854905aa 0xd2404380048037 0x16400d86370a36 0x22c292808b01d2) (w 0x16604585248037 0xe12050c0170899 0x12740838359053e 0x7040a1866502d2)) (q (w 0x95c11e825d04c6 0x544012817304aa 0x14ec0ff85450a26 0x132c26f84ad0142) (w 0x16429c8195033a 0x152418c80170a6e 0x2bc17b82fd0ac2 0x22c19880e901d6))) (q (q (w 0x5da00dc01b05da 0x16da012c5cd0e0e 0x14e41c281070036 0xb9c174827d004a) (w 0x6c030819d095a 0x175a012c5370a76 0x434358405980de 0x164062851b03e6)) (q (w 0xc06f809d00f2 0xbcc2eb40598a26 0x5cc0e5851b0146 0x164004803700be) (w 0x117c23580250a26 0x37c166804108de 0x132400d80610006 0x22012c08b0a6e)))) (q (q (q (w 0x9d4010875d02b2 0x22c06f84c9004a 0x9600d80610006 0x42411c85ff06f1) (w 0xb4c1be82f9037e 0x11bc0a387630452 0x674256808b059a 0xb0c1b5852504fa)) (q (w 0x144c1b0835d04f6 0x22c01285370a76 0x146c30b81ca80b3 0x144c020845f00b2) (w 0x9ec01e853701be 0x6c030836106ba 0x166012808b0992 0x7c0d9801d00d5))) (q (q (w 0x16402d805f0552 0x9ec01e80df006a 0x6c030836106ba 0x7604580250992) (w 0x1e403a837701a5 0x7402180190012 0xd84264827b007a 0x22c06f802506ba)) (q (w 0x22c07480610006 0x173413b80f88033 0x14e434880ce803b 0xd741b08301004b) (w 0x10c00e80248087 0x50c0a383b90a26 0xdf415b83210762 0x12b416684b90a76)))))) (q (q (q (q (q (w 0x22c2958537033a 0x6606a80190036 0xea00ec0b100b5 0xdda012c05b003e) (w 0x10e04584c90512 0x28c0f982e10a35 0xa6c1058413010e 0x9d4010862d02b2)) (q (w 0xc02184f7026e 0x3a41b180eb0992 0x15e2021c08b01be 0xb840f9832f0dea) (w 0x82c04380a30a36 0x2ca02cc3630006 0x1e4188869d061e 0x13240018059013a))) (q (q (w 0x22c074836301d6 0x9ec03a875880b3 0x27403c8311068e 0xc6c13e85c680df) (w 0xaa03ac3470692 0x12b403a80b10076 0x1d7400f837d033a 0x164144806f0012)) (q (w 0x14dc07584c90006 0x37c02180e906c6 0x6600d80190116 0x146a021c361061d) (w 0x118c289858304c2 0x364039806d046a 0x9ec1bb803d01a6 0xc4404e80df0086)))) (q (q (q (w 0x22c07580790032 0xdda021c08b0992 0x6404584c9051a 0x37c012802a8033) (w 0x10c00480370036 0x22c07584c90006 0x37c00e402b8032 0x10c00480370036)) (q (w 0x132401580eb0006 0x4e4063401d8116 0x7401d801f00c6 0x2401b801b01be) (w 0x132407580030086 0x57416d401d8116 0x7c010810504f6 0x1f400e805b00be))) (q (q (w 0xdc00c802b00f6 0x37c26480eb0012 0x10c00d80030116 0x132406f80bc8033) (w 0x374264401d81d6 0xdc00d801d0116 0x132400180430012 0x94045801901d6)) (q (w 0x13240758009006e 0xc04580df0086 0xe04580e90036 0x661a4864b0695) (w 0x6e2c48451050d 0x36006800f0451 0x144a00ec12d0525 0x8e4089401f8316))))) (q (q (q (q (w 0x47c07086fa8043 0xae2b98512804b 0x47c350816d01c1 0x10e10e86e48077) (w 0x4202cc2a7075d 0x21c01d40118dfa 0x6d409f405b8436 0x11c292853b0a36)) (q (w 0x104235847d0792 0x14ba02fc05b02c6 0x164402f8003050a 0x9ba02fc509059a) (w 0x13407e8175040e 0xb4c0db81b10472 0x104289843f0ec6 0x17c290852d00b6))) (q (q (w 0xac435382e680c7 0x114271852f0b96 0xb3410d8591010e 0x18e031805b0a26) (w 0x8e40948149035d 0x170414a86b1012a 0x145c0a7821b0356 0x10423585210a5a)) (q (w 0xbd42a4809a80db 0x1c400b851b0b26 0x18e02f806300da 0xe2036c0a90435) (w 0x14ac17e81bd0946 0x14bc18580eb00be 0x144a01cc0630006 0x17e295805100b6)))) (q (q (q (w 0x17040258183035d 0x6ac0688239012a 0x161429d8539036a 0x17c01c852b0a36) (w 0x18e0a3811280bf 0x45c0be82030472 0x11f422f851302c2 0x7641bf804100b6)) (q (w 0x16e01c853b0a72 0x16c02f806d00e1 0x17e02c818480b7 0x17c28d80990009) (w 0x16c001852f0072 0x3c1a7801a800b 0x1440aa80ab053e 0x6f42518373058a))) (q (q (w 0x144c06d826b0616 0xc297837f00b2 0x12640e8400f8a76 0x1ccc1b984690562) (w 0x146c2c28099019a 0xe429d830b001e 0x1402d80030a5e 0xec28940058a4a)) (q (w 0x21c04c816a801f 0x1c39f802c8037 0xec16f802f006e 0x47c0b786810b36) (w 0x5fc0c182ee805b 0x264170402f84be 0xc297851b0b0a 0xe60a2822c806f))))))) (q (q (q (q (q (q (w 0x39201dc23505a5 0x65423d823b024e 0x146c017853880b3 0x13e42e5405b8a56) (w 0xec402780ee80bf 0xb5c31d872500ce 0xf2418984f90a56 0x13e00282cd0972)) (q (w 0xae41d8806701dd 0xdc4164821b0016 0x114c2c4406d8762 0x11409183970222) (w 0x13f418c82290702 0xbac17e85bb04fa 0x1b415882b505ce 0x11f400584ad0972))) (q (q (w 0x86c0ce82cd0946 0x14ec29b81bd0082 0x13c00283c90626 0x6bc091800080db) (w 0x2440a2814908f6 0xa5403b8195001a 0x1b429d85370436 0x602782dd000a)) (q (w 0x19c21683090b11 0x484391827f0c76 0x128c29582d709f2 0x6dc087400d837a) (w 0x1d8c02483bd046e 0x144a027c6bb0e96 0x41c006804f014e 0x17fc067827d002a)))) (q (q (q (w 0xc4c29d85370a72 0x67425681950996 0xb3425c8041087e 0xae2000c0050002) (w 0xc7411583b3058e 0x8e421b84c709b6 0x360ce85a9046e 0x3409781290215)) (q (w 0x561be810304de 0xae400580290865 0xc740db822b0436 0x8e421b80fd09b6) (w 0x2e0ce85a9046e 0x8f403281b1004d 0x429240278436 0x60c0bf81ae8003))) (q (q (w 0x144a014c25f0096 0x25c056404b8412 0x12641118093024a 0x10ba027c1bd0946) (w 0x13c295820f0006 0x6f425185cb0562 0x14ec0028537006e 0x600080030a5e)) (q (w 0xde327853504f5 0x1b64082818b0d7d 0x1d941e082d10266 0xe7c31880370262) (w 0x16b201bc0010d66 0xd4c2f287530322 0xdc1cf814d02f6 0x195c39a40378002))))) (q (q (q (q (w 0x17940d18105032e 0x14d2027c39f0a96 0x13c17f814d06b6 0x401b804f873e) (w 0x1961f8827a806f 0x963bb80250309 0x14e4012802f0a35 0x9601b80010a56)) (q (w 0xdc0c2811f0025 0xdc02d80250002 0x7dc0c180be8027 0x14c389852e804b) (w 0xde10680a4805f 0x144c02f802f0e45 0x86c02884a3010e 0xbe009852b037a))) (q (q (w 0x224021813d0209 0x13f41b1853901e2 0x11c286852f0052 0x1640438099012a) (w 0x14ac28d80cb0436 0xbc2014c001005e 0xe54005402f842a 0xc428940438702)) (q (w 0x86c00d852b00a2 0x5c1ad80b88037 0x6e00d81a8802f 0x412023c5130372) (w 0x6340c9818701c6 0x5940f980df04e2 0x1a428d8099036a 0x11c00d80030a5e)))) (q (q (q (w 0x5cc13481e28037 0x1db2023c1cb021a 0x72c11a84fd02e6 0x144c22f82d3008a) (w 0x146c01880410136 0x11600d853700d2 0x51c023823504b9 0x104289843908be)) (q (w 0x26406f8031033a 0x1a428d80030a5e 0x6e00d80450a6e 0x144a018c11d0a25) (w 0x6242894045823e 0x1460a58512808f 0x144a029c4790a25 0xaac28940598b36))) (q (q (w 0x17e2bb851280b7 0x144a033c1630e69 0x1a1428940698232 0x1be0b181d680db) (w 0x144a038c1630349 0xbc289407381ee 0xb60168512805f 0x20a03ac0030a5d)) (q (w 0x19420740798616 0x113413d40658746 0x4203dc2890c9e 0x1ac411c82370252) (w 0x104235810304de 0x1942094011836a 0x87408240658caa 0x1f632a87530ce6)))))) (q (q (q (q (w 0x1492000c01b0001 0x2c01340838036 0x11ec01283f706fa 0x9441304025832a) (w 0x12e429e813b002a 0x9429b40278342 0x961fb8083004e 0x2013c5fd0a5d)) (q (w 0xa40414025804a 0xdf43b040898036 0x16a401280750a6e 0xdf429e4025833a) (w 0x6c00280248117 0x1600d80048123 0x5a03cc09900f1 0x6c00940178c62))) (q (q (w 0x940418005002e 0x160208563004e 0x6d403a80790121 0x193c1a04005800a) (w 0xf04300813500ca 0xe34037806700e2 0x540084013873e 0x502008c1a10972)) (q (w 0xdf400580178072 0x6d42568041087e 0x960fb819d0b52 0xa41b182dd0101) (w 0x6c28385fd0a5e 0x440fc80410ac6 0x141e4800107ee 0xf2400880250106)))) (q (q (w 0x20c000800507ee 0xdf400680168023 0x12e42568041087e 0x6742d481b50342) (w 0x7cc38f400d83ee 0x41408383f30d62 0xe7c09e8069071a 0x1042358011002f)) (w 0x4603b8001000a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,248),(1,1761313),(2,1966135),(3,117657945956491),(5,4427659966191996567584),(6,4427723037477769257015),(7,127005875159086),(8,450592),(9,1121528813870039087),(10,109412214398161418080157728),(11,11438102854513791000622),(12,118211393142934),(13,193),(14,1360118426701742121),(15,132503030833198),(16,50180425807610790001522565350305423402),(21,132502762373166),(22,69823362113455085803675694),(23,136901479964718),(24,100616522227758),(26,936862535705043083),(27,1121514516997644435),(29,1548335),(32,432),(33,7261399777872681377822800855146528),(34,127005875298350),(35,97318390079534),(37,12282028078),(38,27179474962),(39,1121528813870235793),(40,95119232557102),(41,64685206127272410330783790),(44,127005875322926),(45,70428415458710186940743726),(47,127558852468782),(48,1179681),(49,747746613439941906456316862508),(50,1121523314499977369),(53,8117414157133615825034),(54,127558852354094),(57,8855261411430716538926),(58,704545),(61,9187559539076192919756),(62,9187564043224837619865),(64,9187564034978701901902),(65,64),(66,544757697290793403921059741836),(68,1687584),(69,131956831289443),(70,100609676509216),(71,1121528812796502220),(91,101167352037523),(116,12886147105),(117,12886081569),(118,12684992558),(121,1085495068377948360),(122,1035933475196633138),(126,222104838832168),(127,11141201966),(135,31131758528153741401669642),(149,1612345298024603689),(158,16174653495),(171,508942495779250208),(175,1121528813870096557),(206,420),(222,428),(233,136904768463029),(246,23221330007),(254,424),(256,1121528264047124661),(258,91281500304216125042147366),(263,13893034119),(264,12282200097),(269,262166),(276,6912786470),(300,6912819242),(301,26391433527334),(307,136903627563161),(324,136903627759817),(325,136904701501641),(332,1040449175492542598),(334,8486466158039460298886),(337,463919145969901590),(352,1121530463204606041),(357,13893157002),(358,3408064),(359,409647),(361,491567),(369,1121523862846406824),(380,7248601130),(398,13726043988679308247090),(435,1121523314298642585),(443,14832697501),(482,9187564032779745624237),(535,1035945575932575878),(543,3547451),(551,220455571390504),(558,3481903),(559,3547439),(565,3547447),(567,3416379),(593,3514715),(598,3449191),(604,3416427),(612,12886179873),(624,1080969474155085885),(633,1396163716999209010),(647,1035913683047817277),(677,1121528813870252205),(680,3481959),(688,116562259992721),(711,235851150450758),(719,16443138194),(724,3449203),(741,23220379722),(743,126456722907200),(746,14564319433),(755,13960339531),(770,136904701305001),(772,1121530463808970968),(798,15503794342),(807,136903762043084),(811,136904768413877),(852,127008023109798),(866,1121531013564604623),(876,1121526065158389941),(911,1121530463808970936),(920,114363102224523),(931,11812519982),(932,1121528812259319953),(933,508942496047685664),(937,1121528813870317752),(948,98967926169768)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2387273,get4 s2387273 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2387273 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (w 0x14bc00b858f08d1 0x3cc36c83c10c9e 0xfcc304834d054a 0xe2c036827d020a) (w 0xe7c09e81d90026 0x8b2009c0050002 0x113c0a282f902a6 0x71418e812b09ae)) (q (w 0x10fc07a85270b9e 0x6742d484ad0082 0x10423584f2802f 0x460da801100ea) (w 0x4400b800d0a6d 0x141e4801b036a 0x16009800107ee 0x146a006c01f0789))) (q (q (w 0x11c02e4011800a 0xfc04280fb0ac2 0x1382009c27906ee 0x4c287837d0086) (w 0x99c00c802304fa 0xfdc00d828900f6 0x21c0ce84ad041e 0x80408280ed0436)) (q (w 0x4008808d005e 0x7b421740138106 0x4410780130a5e 0x172a009c1bd0946) (w 0x32200bc1bd0946 0x1fc02a805706ca 0x1da40398561042e 0x1d1c0288731000e)))) (q (q (q (w 0xbc007805901fe 0x4c00880450d52 0xac400b40078002 0x1d41078003085e) (w 0x3e00280070a36 0x37c075802d0991 0x6c002851b0006 0xb2a003c007001e)) (q (w 0x16c171400f853a 0x10bc00780330056 0x22007c0070096 0xb9c08282bf006e) (w 0x23c1ad82f5001a 0xbc0258007001e 0x1c00d80810022 0x14a004c2dd0002))) (q (q (w 0x18f407f874707ae 0x114003805f0d52 0x82003c0110012 0x1d2c0ab845f046e) (w 0x14e40a3817d0082 0x26002801b0a4a 0x96a006c21700c9 0x3e024810f028e)) (q (w 0x4e00381b7059d 0x70c11c800f00c5 0x140be874b02ae 0x3e020845f000e) (w 0x5400e800b0461 0x3c29e81470116 0x11bc25c845f0026 0xfdc00d82cd0082))))) (q (q (q (q (w 0x3e04180070002 0x59c026817901f9 0xdfc0044013821e 0x2a004c00f000e) (w 0x117c0a3837d003a 0x124009400b8082 0x117c16781b70362 0x51c17c83bd0082)) (q (w 0x3e29c8537000e 0xf401a803b00d5 0xa2c006837705ee 0x37c0038001001e) (w 0x3ac07480110422 0xb4a004c0090036 0x20c29b80150016 0xf241fb82cd0972))) (q (q (w 0x4004801b000e 0x57c36284228017 0x181408283c30a96 0x20432b85d501e6) (w 0x6c008839f05ba 0x2e00080090016 0x14dc0a385e704b1 0x362006c0eb05fa)) (q (w 0x4140ea803d03a6 0x1d4c38f80f300fa 0x341cf854b06ce 0x3ac10b82fd0e92) (w 0x4400d80e90992 0x37c0008009000e 0x2604480078016 0x21c2cf82c10545)))) (q (q (q (w 0x7bc0f580b70722 0x8a41be81070702 0x14ac14180e9042e 0x6c29b81fd0aa2) (w 0x146c000800700ea 0x7ba005c0050012 0x11414c809f0062 0x85c0058003000e)) (q (w 0x2428d801b01d2 0xb3a001c001000a 0x81408381eb035a 0x146c0748217028e) (w 0x7f422e8003000a 0x6c0048539000e 0x1c02740038002 0x184001800b0002))) (w 0x12 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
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
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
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
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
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
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  intro h7 h15 h29 h31 h48 h55 h59 h61 h62 h79 h95 h112 h123 h125 h126 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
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
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u81 := (R (R Z4000 u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u97 := (R (R Z4086 u48 48) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have u114 := (R (R Z4134 u48 48) u112 112)
  have u121 := (R u127 (R u126 (R u125 Z3151 125) 126) 127)
  have u117 := (R u127 (R u126 (R u125 Z3152 125) 126) 127)
  have u109 := (R u127 (R u126 (R u125 Z3153 125) 126) 127)
  have u45 := (R (R (R Z4124 u48 48) u109 109) u112 112)
  have u53 := (R (R (R Z4136 u48 48) u112 112) u117 117)
  have u57 := (R (R (R Z4138 u48 48) u112 112) u121 121)
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have u47 := (R u63 (R u45 (R u15 Z2398 15) 45) 63)
  have u113 := (R (R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117) u121 121)
  have good : Claims4 f s2387273 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1406,(R Z3096 u59 59),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R Z506 u66 66),Z1754,Z3632,(R Z506 u66 66)⟩,⟨(R u82 Z907 82),Z2056,Z3916,(R u82 Z907 82)⟩,⟨Z1199,(R (R Z2615 u55 55) u59 59),Z1199,Z1199⟩⟩,⟨⟨Z185,Z1438,(R u126 Z3221 126),Z185⟩,⟨Z547,(R u34 Z1802 34),Z3737,Z547⟩,⟨(R Z964 u81 81),(R u98 Z2145 98),Z4067,(R Z964 u81 81)⟩,⟨Z1226,Z2680,Z1226,Z1226⟩⟩,⟨⟨(R Z298 u66 66),Z1538,Z3341,(R Z298 u66 66)⟩,⟨Z612,(R (R (R Z1903 u97 97) u109 109) u117 117),Z3809,Z612⟩,⟨Z1021,Z2205,Z1021,Z1021⟩,⟨(R u18 Z1297 18),(R u126 Z2793 126),(R u18 Z1297 18),(R u18 Z1297 18)⟩⟩,⟨⟨(R Z404 u71 71),(R Z1631 u31 31),Z3546,(R Z404 u71 71)⟩,⟨(R u15 Z778 15),(R (R Z1979 u47 47) u55 55),Z3860,(R u15 Z778 15)⟩,⟨(R u82 Z1121 82),Z2258,(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨(R (R Z1364 u31 31) u59 59),(R (R (R u57 Z2933 57) u59 59) u61 61),(R (R Z1364 u31 31) u59 59),(R (R Z1364 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1414,Z3117,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z516,Z1777,Z3642,Z516⟩,⟨Z924,(R u57 (R u45 Z2070 45) 57),Z3936,Z924⟩,⟨Z1211,Z2630,Z1211,Z1211⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z1444,(R u63 Z3271 63),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z559 u79 79),(R u98 Z1836 98),Z3763,(R Z559 u79 79)⟩,⟨(R u18 Z971 18),(R u98 Z2154 98),Z4075,(R u18 Z971 18)⟩,⟨Z1231,Z2691,Z1231,Z1231⟩⟩,⟨⟨(R u15 (R u7 Z314 7) 15),(R u126 Z1542 126),Z3465,(R u15 (R u7 Z314 7) 15)⟩,⟨Z617,(R u34 Z1922 34),Z3823,Z617⟩,⟨(R u53 (R u29 Z1043 29) 53),(R (R Z2221 u111 111) u123 123),(R u53 (R u29 Z1043 29) 53),(R u53 (R u29 Z1043 29) 53)⟩,⟨(R u82 Z1319 82),Z2859,(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩,⟨⟨(R u65 Z434 65),(R Z1653 u95 95),Z3578,(R u65 Z434 65)⟩,⟨(R u15 Z783 15),(R (R (R Z2009 u71 71) u111 111) u119 119),Z3875,(R u15 Z783 15)⟩,⟨(R (R Z1176 u71 71) u95 95),(R Z2271 u112 112),(R (R Z1176 u71 71) u95 95),(R (R Z1176 u71 71) u95 95)⟩,⟨Z1381,Z2965,Z1381,Z1381⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1426,(R Z3121 u123 123),(R u1 Z102 1)⟩,⟨(R u15 Z524 15),Z1789,Z3686,(R u15 Z524 15)⟩,⟨(R Z938 u17 17),Z2094,Z3957,(R Z938 u17 17)⟩,⟨Z1215,Z2647,Z1215,Z1215⟩⟩,⟨⟨(R u65 Z238 65),(R (R (R u29 (R Z1471 u13 13) 29) u31 31) u61 61),Z3321,(R u65 Z238 65)⟩,⟨Z593,Z1852,Z3791,Z593⟩,⟨(R u18 Z985 18),Z2170,Z4118,(R u18 Z985 18)⟩,⟨(R u57 (R u29 Z1242 29) 57),(R (R (R u53 Z2721 53) u55 55) u61 61),(R u57 (R u29 Z1242 29) 57),(R u57 (R u29 Z1242 29) 57)⟩⟩,⟨⟨(R u15 (R u7 Z320 7) 15),Z1617,Z3493,(R u15 (R u7 Z320 7) 15)⟩,⟨Z718,(R u98 Z1942 98),Z3835,Z718⟩,⟨(R u18 Z1081 18),Z2231,(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨(R u82 Z1329 82),Z2897,(R u82 Z1329 82),(R u82 Z1329 82)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z1657 u95 95) u128 128),Z3593,(R u65 Z447 65)⟩,⟨Z814,Z2027,Z3883,Z814⟩,⟨(R (R (R Z1181 u71 71) u95 95) u119 119),(R (R (R u45 (R Z2300 u13 13) 45) u47 47) u61 61),(R (R (R Z1181 u71 71) u95 95) u119 119),(R (R (R Z1181 u71 71) u95 95) u119 119)⟩,⟨(R (R Z1393 u95 95) u123 123),(R u126 Z3003 126),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1432,(R u126 (R u125 Z3210 125) 126),(R u65 Z129 65)⟩,⟨(R u15 Z531 15),(R Z1794 u97 97),Z3722,(R u15 Z531 15)⟩,⟨Z950,Z2117,Z4039,Z950⟩,⟨Z1222,Z2656,Z1222,Z1222⟩⟩,⟨⟨Z277,(R u29 Z1502 29),Z3333,Z277⟩,⟨Z598,(R u45 Z1867 45),Z3803,Z598⟩,⟨(R u82 Z1007 82),(R (R Z2195 u47 47) u59 59),(R (R Z4137 u48 48) u112 112),(R u82 Z1007 82)⟩,⟨Z1264,Z2753,Z1264,Z1264⟩⟩,⟨⟨(R Z400 u71 71),(R Z1627 u31 31),Z3538,(R Z400 u71 71)⟩,⟨Z723,(R u98 Z1950 98),Z3848,Z723⟩,⟨(R u82 Z1109 82),(R Z2245 u48 48),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z1341,(R (R Z2906 u119 119) u128 128),Z1341,Z1341⟩⟩,⟨⟨Z486,(R u98 Z1739 98),Z3613,Z486⟩,⟨(R (R Z825 u79 79) u112 112),Z2043,Z3906,(R (R Z825 u79 79) u112 112)⟩,⟨Z1189,(R u126 Z2375 126),Z1189,Z1189⟩,⟨Z1400,Z3087,Z1400,Z1400⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1407,Z3111,(R u65 Z24 65)⟩,⟨(R Z507 u66 66),Z1763,Z3635,(R Z507 u66 66)⟩,⟨(R u82 Z910 82),(R Z2059 u112 112),Z3925,(R u82 Z910 82)⟩,⟨Z1200,(R (R Z2616 u55 55) u59 59),Z1200,Z1200⟩⟩,⟨⟨(R Z191 u66 66),Z1439,(R (R u126 Z3229 126) u128 128),(R Z191 u66 66)⟩,⟨Z548,(R u98 Z1826 98),Z3739,Z548⟩,⟨(R Z966 u81 81),(R u98 Z2148 98),Z4068,(R Z966 u81 81)⟩,⟨Z1227,Z2681,Z1227,Z1227⟩⟩,⟨⟨(R u15 (R u7 Z302 7) 15),(R u126 Z1539 126),Z3385,(R u15 (R u7 Z302 7) 15)⟩,⟨Z613,Z1905,Z3810,Z613⟩,⟨Z1023,Z2211,Z1023,Z1023⟩,⟨(R u18 Z1299 18),(R u126 Z2794 126),(R u18 Z1299 18),(R u18 Z1299 18)⟩⟩,⟨⟨Z405,Z1643,Z3574,Z405⟩,⟨(R u15 Z779 15),(R (R Z2005 u111 111) u119 119),Z3861,(R u15 Z779 15)⟩,⟨Z1129,Z2259,Z1129,Z1129⟩,⟨(R (R Z1366 u31 31) u59 59),(R (R (R u57 Z2934 57) u59 59) u61 61),(R (R Z1366 u31 31) u59 59),(R (R Z1366 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z1421,(R (R Z3118 u123 123) u128 128),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u15 Z518 15),Z1778,Z3682,(R u15 Z518 15)⟩,⟨Z926,(R u57 (R u45 Z2076 45) 57),Z3938,Z926⟩,⟨Z1212,(R (R (R Z2641 u113 113) u119 119) u123 123),Z1212,Z1212⟩⟩,⟨⟨(R u65 Z225 65),(R u29 Z1452 29),(R u63 Z3273 63),(R u65 Z225 65)⟩,⟨(R Z560 u79 79),(R u98 Z1837 98),Z3786,(R Z560 u79 79)⟩,⟨(R u18 Z972 18),(R u98 Z2157 98),(R (R Z4105 u48 48) u112 112),(R u18 Z972 18)⟩,⟨Z1234,(R Z2696 u114 114),Z1234,Z1234⟩⟩,⟨⟨(R u15 (R u7 Z315 7) 15),(R u126 Z1545 126),Z3467,(R u15 (R u7 Z315 7) 15)⟩,⟨(R (R (R Z667 u79 79) u93 93) u109 109),(R u98 Z1932 98),Z3826,(R (R (R Z667 u79 79) u93 93) u109 109)⟩,⟨Z1052,(R (R Z2222 u111 111) u123 123),Z1052,Z1052⟩,⟨(R u82 Z1323 82),Z2870,(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z1654 u95 95) u128 128),Z3579,(R u65 Z437 65)⟩,⟨(R u15 Z785 15),(R (R (R Z2010 u71 71) u111 111) u119 119),Z3880,(R u15 Z785 15)⟩,⟨(R (R Z1177 u95 95) u119 119),(R Z2275 u112 112),(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨(R (R Z1389 u95 95) u123 123),(R u57 Z2968 57),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1427,(R (R Z3122 u123 123) u128 128),(R u1 Z103 1)⟩,⟨(R u15 Z525 15),Z1790,Z3718,(R u15 Z525 15)⟩,⟨(R Z940 u17 17),(R (R (R Z2111 u97 97) u109 109) u121 121),(R (R Z4025 u48 48) u112 112),(R Z940 u17 17)⟩,⟨Z1216,Z2652,Z1216,Z1216⟩⟩,⟨⟨(R u65 Z239 65),(R (R (R u29 (R Z1473 u13 13) 29) u31 31) u61 61),Z3325,(R u65 Z239 65)⟩,⟨Z594,(R u45 Z1854 45),Z3792,Z594⟩,⟨(R u82 Z997 82),Z2179,Z4120,(R u82 Z997 82)⟩,⟨(R u29 Z1247 29),(R (R (R u53 Z2722 53) u55 55) u61 61),(R u29 Z1247 29),(R u29 Z1247 29)⟩⟩,⟨⟨(R u7 Z323 7),Z1618,Z3495,(R u7 Z323 7)⟩,⟨Z719,(R u98 Z1943 98),Z3837,Z719⟩,⟨(R u18 Z1094 18),Z2233,(R u18 Z1094 18),(R u18 Z1094 18)⟩,⟨(R u82 Z1332 82),Z2898,(R u82 Z1332 82),(R u82 Z1332 82)⟩⟩,⟨⟨(R u65 Z449 65),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3594,(R u65 Z449 65)⟩,⟨Z815,Z2030,Z3884,Z815⟩,⟨Z1182,(R (R (R u45 (R Z2302 u13 13) 45) u47 47) u61 61),Z1182,Z1182⟩,⟨Z1394,(R u126 Z3004 126),Z1394,Z1394⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z1433,(R u126 (R u125 Z3211 125) 126),(R u65 Z130 65)⟩,⟨Z541,(R Z1795 u97 97),Z3724,Z541⟩,⟨Z952,(R u34 Z2122 34),(R (R Z4041 u48 48) u112 112),Z952⟩,⟨Z1223,Z2665,Z1223,Z1223⟩⟩,⟨⟨Z287,(R u29 Z1503 29),Z3335,Z287⟩,⟨Z600,(R u53 Z1868 53),Z3805,Z600⟩,⟨(R u82 Z1009 82),(R (R Z2196 u47 47) u59 59),(R (R Z4139 u48 48) u112 112),(R u82 Z1009 82)⟩,⟨(R (R (R Z1286 u81 81) u93 93) u121 121),(R u53 Z2756 53),(R (R (R Z1286 u81 81) u93 93) u121 121),(R (R (R Z1286 u81 81) u93 93) u121 121)⟩⟩,⟨⟨(R Z401 u71 71),(R Z1628 u31 31),Z3539,(R Z401 u71 71)⟩,⟨(R u15 (R u7 Z729 7) 15),Z1955,Z3849,(R u15 (R u7 Z729 7) 15)⟩,⟨(R u82 Z1113 82),Z2252,(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨Z1343,(R (R Z2907 u119 119) u128 128),Z1343,Z1343⟩⟩,⟨⟨Z497,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3614,Z497⟩,⟨(R (R Z828 u79 79) u112 112),Z2044,Z3907,(R (R Z828 u79 79) u112 112)⟩,⟨Z1190,(R (R Z2377 u109 109) u112 112),Z1190,Z1190⟩,⟨Z1401,(R Z3092 u59 59),Z1401,Z1401⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1410,Z3112,(R u65 Z25 65)⟩,⟨(R Z509 u66 66),Z1765,Z3639,(R Z509 u66 66)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R Z2063 u112 112),(R (R Z3931 u48 48) u112 112),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1205,(R (R Z2619 u55 55) u59 59),Z1205,Z1205⟩⟩,⟨⟨Z194,Z1440,(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),Z194⟩,⟨Z554,(R u98 Z1827 98),Z3741,Z554⟩,⟨(R Z967 u81 81),(R u98 Z2151 98),(R (R Z4070 u48 48) u112 112),(R Z967 u81 81)⟩,⟨Z1228,Z2682,Z1228,Z1228⟩⟩,⟨⟨(R u15 (R u7 Z308 7) 15),Z1540,Z3462,(R u15 (R u7 Z308 7) 15)⟩,⟨Z614,(R u34 Z1910 34),Z3813,Z614⟩,⟨(R u53 (R u29 Z1032 29) 53),(R (R Z2217 u111 111) u123 123),(R u53 (R u29 Z1032 29) 53),(R u53 (R u29 Z1032 29) 53)⟩,⟨(R u18 Z1303 18),Z2795,(R u18 Z1303 18),(R u18 Z1303 18)⟩⟩,⟨⟨(R u1 Z420 1),Z1644,Z3575,(R u1 Z420 1)⟩,⟨(R u15 Z780 15),(R (R Z2006 u71 71) u111 111),Z3866,(R u15 Z780 15)⟩,⟨(R u7 Z1141 7),Z2265,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z1367 u31 31) u59 59),(R (R (R u57 Z2935 57) u59 59) u61 61),(R (R Z1367 u31 31) u59 59),(R (R Z1367 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z1424,(R (R Z3119 u123 123) u128 128),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u15 Z519 15),Z1780,Z3683,(R u15 Z519 15)⟩,⟨Z935,(R u45 Z2077 45),(R (R Z3952 u48 48) u112 112),Z935⟩,⟨Z1213,(R (R (R Z2642 u113 113) u119 119) u123 123),Z1213,Z1213⟩⟩,⟨⟨(R u65 Z227 65),(R (R (R u29 Z1469 29) u31 31) u61 61),Z3317,(R u65 Z227 65)⟩,⟨(R Z564 u79 79),(R u98 Z1839 98),Z3787,(R Z564 u79 79)⟩,⟨(R u18 Z981 18),(R u98 Z2158 98),Z4112,(R u18 Z981 18)⟩,⟨Z1235,(R Z2697 u114 114),Z1235,Z1235⟩⟩,⟨⟨(R u15 (R u7 Z317 7) 15),(R u126 Z1546 126),Z3488,(R u15 (R u7 Z317 7) 15)⟩,⟨(R (R (R Z668 u79 79) u93 93) u109 109),(R u98 Z1936 98),Z3829,(R (R (R Z668 u79 79) u93 93) u109 109)⟩,⟨(R (R (R Z1074 u81 81) u93 93) u117 117),Z2223,(R (R (R Z1074 u81 81) u93 93) u117 117),(R (R (R Z1074 u81 81) u93 93) u117 117)⟩,⟨(R u82 Z1325 82),(R Z2881 u55 55),(R u82 Z1325 82),(R u82 Z1325 82)⟩⟩,⟨⟨(R u65 Z443 65),(R (R Z1655 u95 95) u128 128),Z3589,(R u65 Z443 65)⟩,⟨Z789,Z2011,Z3881,Z789⟩,⟨(R (R (R Z1179 u71 71) u95 95) u119 119),(R (R (R u45 Z2297 45) u47 47) u61 61),(R (R (R Z1179 u71 71) u95 95) u119 119),(R (R (R Z1179 u71 71) u95 95) u119 119)⟩,⟨(R (R Z1390 u95 95) u123 123),(R u57 Z2969 57),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1429,(R u126 (R u125 Z3208 125) 126),(R u1 Z104 1)⟩,⟨(R u15 Z529 15),Z1791,Z3719,(R u15 Z529 15)⟩,⟨(R Z941 u17 17),(R (R Z2112 u97 97) u109 109),Z4035,(R Z941 u17 17)⟩,⟨Z1217,Z2654,Z1217,Z1217⟩⟩,⟨⟨(R Z244 u71 71),Z1500,Z3327,(R Z244 u71 71)⟩,⟨Z595,(R u53 (R u45 Z1860 45) 53),Z3799,Z595⟩,⟨(R u82 Z998 82),(R (R Z2191 u47 47) u59 59),Z4122,(R u82 Z998 82)⟩,⟨(R u57 (R u29 Z1248 29) 57),(R (R (R u53 Z2724 53) u55 55) u61 61),(R u57 (R u29 Z1248 29) 57),(R u57 (R u29 Z1248 29) 57)⟩⟩,⟨⟨Z398,Z1620,Z3496,Z398⟩,⟨Z720,(R u98 Z1944 98),Z3842,Z720⟩,⟨(R u82 Z1103 82),Z2239,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R u82 Z1334 82),Z2901,(R u82 Z1334 82),(R u82 Z1334 82)⟩⟩,⟨⟨(R u65 Z450 65),(R u98 Z1735 98),Z3595,(R u65 Z450 65)⟩,⟨Z817,Z2040,Z3885,Z817⟩,⟨Z1184,Z2329,Z1184,Z1184⟩,⟨Z1395,(R (R Z3015 u114 114) u121 121),Z1395,Z1395⟩⟩⟩,⟨⟨⟨Z172,Z1436,(R u126 (R u125 Z3212 125) 126),Z172⟩,⟨Z542,(R Z1796 u97 97),Z3732,Z542⟩,⟨Z960,(R u34 Z2125 34),Z4044,Z960⟩,⟨Z1224,(R Z2673 u50 50),Z1224,Z1224⟩⟩,⟨⟨Z288,(R u29 Z1506 29),Z3337,Z288⟩,⟨Z606,(R u53 (R u45 Z1872 45) 53),Z3806,Z606⟩,⟨(R u82 Z1011 82),Z2198,Z4154,(R u82 Z1011 82)⟩,⟨Z1288,(R u53 Z2757 53),Z1288,Z1288⟩⟩,⟨⟨(R Z402 u71 71),(R Z1629 u31 31),Z3540,(R Z402 u71 71)⟩,⟨(R (R (R u15 (R Z747 u13 13) 15) u31 31) u47 47),Z1958,Z3854,(R (R (R u15 (R Z747 u13 13) 15) u31 31) u47 47)⟩,⟨(R u82 Z1115 82),Z2253,(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨Z1344,(R (R Z2909 u119 119) u128 128),Z1344,Z1344⟩⟩,⟨⟨Z498,Z1746,Z3619,Z498⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2047,(R (R Z3909 u48 48) u112 112),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1191,(R u57 (R u53 Z2499 53) 57),Z1191,Z1191⟩,⟨Z1402,(R Z3093 u59 59),Z1402,Z1402⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1412,Z3113,(R u65 Z28 65)⟩,⟨Z512,(R Z1769 u33 33),Z3641,Z512⟩,⟨Z917,Z2064,Z3934,Z917⟩,⟨Z1210,(R (R Z2620 u55 55) u59 59),Z1210,Z1210⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z1441,(R u63 Z3269 63),(R u7 (R u1 Z206 1) 7)⟩,⟨Z558,(R u98 Z1828 98),Z3756,Z558⟩,⟨(R Z969 u81 81),(R u98 Z2152 98),Z4073,(R Z969 u81 81)⟩,⟨Z1229,Z2690,Z1229,Z1229⟩⟩,⟨⟨(R u15 (R u7 Z309 7) 15),(R u126 Z1541 126),Z3463,(R u15 (R u7 Z309 7) 15)⟩,⟨Z616,(R u34 Z1911 34),Z3817,Z616⟩,⟨(R u53 (R u29 Z1038 29) 53),(R (R Z2219 u111 111) u123 123),(R u53 (R u29 Z1038 29) 53),(R u53 (R u29 Z1038 29) 53)⟩,⟨(R u82 Z1316 82),(R u126 Z2799 126),(R u82 Z1316 82),(R u82 Z1316 82)⟩⟩,⟨⟨(R u1 Z421 1),Z1649,Z3577,(R u1 Z421 1)⟩,⟨(R u15 Z782 15),(R (R (R Z2008 u71 71) u111 111) u119 119),Z3868,(R u15 Z782 15)⟩,⟨(R (R Z1151 u31 31) u55 55),Z2269,(R (R Z1151 u31 31) u55 55),(R (R Z1151 u31 31) u55 55)⟩,⟨Z1375,(R (R (R u57 Z2938 57) u59 59) u61 61),Z1375,Z1375⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z1425,(R (R Z3120 u123 123) u128 128),(R u7 (R u1 Z101 1) 7)⟩,⟨Z522,Z1781,Z3684,Z522⟩,⟨Z936,(R u57 (R u45 Z2083 45) 57),Z3955,Z936⟩,⟨Z1214,(R (R (R Z2646 u113 113) u119 119) u123 123),Z1214,Z1214⟩⟩,⟨⟨(R u65 Z237 65),(R (R (R u29 (R Z1470 u13 13) 29) u31 31) u61 61),Z3318,(R u65 Z237 65)⟩,⟨Z565,Z1850,Z3789,Z565⟩,⟨(R u18 Z983 18),Z2166,(R (R Z4115 u48 48) u112 112),(R u18 Z983 18)⟩,⟨(R u29 Z1236 29),(R Z2699 u114 114),(R u29 Z1236 29),(R u29 Z1236 29)⟩⟩,⟨⟨(R u15 (R u7 Z318 7) 15),Z1606,Z3489,(R u15 (R u7 Z318 7) 15)⟩,⟨(R (R (R Z670 u79 79) u93 93) u109 109),(R u98 Z1937 98),Z3830,(R (R (R Z670 u79 79) u93 93) u109 109)⟩,⟨Z1076,Z2226,Z1076,Z1076⟩,⟨(R u82 Z1328 82),(R Z2884 u55 55),(R u82 Z1328 82),(R u82 Z1328 82)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z1656 u95 95) u128 128),Z3591,(R u65 Z446 65)⟩,⟨Z791,Z2018,Z3882,Z791⟩,⟨(R (R (R Z1180 u71 71) u95 95) u119 119),(R (R (R u45 (R Z2299 u13 13) 45) u47 47) u61 61),(R (R (R Z1180 u71 71) u95 95) u119 119),(R (R (R Z1180 u71 71) u95 95) u119 119)⟩,⟨(R (R Z1392 u95 95) u123 123),(R (R Z2991 u50 50) u62 62),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1430,(R u126 (R u125 Z3209 125) 126),(R u65 Z128 65)⟩,⟨(R u15 Z530 15),Z1792,Z3721,(R u15 Z530 15)⟩,⟨Z948,(R (R (R Z2115 u97 97) u109 109) u121 121),Z4038,Z948⟩,⟨Z1218,Z2655,Z1218,Z1218⟩⟩,⟨⟨Z275,(R u29 Z1501 29),Z3328,Z275⟩,⟨Z597,(R u53 (R u45 Z1866 45) 53),Z3800,Z597⟩,⟨(R u82 Z1000 82),(R (R Z2193 u47 47) u59 59),(R (R Z4135 u48 48) u112 112),(R u82 Z1000 82)⟩,⟨(R u57 (R u29 Z1254 29) 57),(R (R (R u53 Z2726 53) u55 55) u61 61),(R u57 (R u29 Z1254 29) 57),(R u57 (R u29 Z1254 29) 57)⟩⟩,⟨⟨Z399,Z1623,Z3498,Z399⟩,⟨Z721,(R u98 Z1948 98),Z3847,Z721⟩,⟨(R u82 Z1107 82),Z2243,(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨Z1337,Z2904,Z1337,Z1337⟩⟩,⟨⟨(R u65 Z452 65),(R u98 Z1736 98),Z3596,(R u65 Z452 65)⟩,⟨Z820,Z2041,Z3886,Z820⟩,⟨Z1187,(R u126 Z2374 126),Z1187,Z1187⟩,⟨Z1399,Z3071,Z1399,Z1399⟩⟩⟩,⟨⟨⟨Z184,Z1437,(R u126 (R u125 Z3213 125) 126),Z184⟩,⟨Z546,(R u34 Z1801 34),Z3735,Z546⟩,⟨Z961,(R u34 Z2134 34),Z4046,Z961⟩,⟨Z1225,Z2678,Z1225,Z1225⟩⟩,⟨⟨Z293,(R u29 Z1508 29),Z3339,Z293⟩,⟨Z610,Z1882,Z3808,Z610⟩,⟨(R u82 Z1012 82),Z2200,(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨(R u18 Z1293 18),(R (R Z2779 u50 50) u62 62),(R u18 Z1293 18),(R u18 Z1293 18)⟩⟩,⟨⟨(R Z403 u71 71),(R Z1630 u31 31),Z3543,(R Z403 u71 71)⟩,⟨Z777,(R u7 Z1971 7),Z3858,Z777⟩,⟨(R u82 Z1120 82),Z2257,(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨(R (R Z1363 u31 31) u59 59),(R (R Z2910 u119 119) u128 128),(R (R Z1363 u31 31) u59 59),(R (R Z1363 u31 31) u59 59)⟩⟩,⟨⟨Z501,Z1752,Z3620,Z501⟩,⟨(R u82 Z906 82),Z2053,Z3914,(R u82 Z906 82)⟩,⟨Z1197,Z2594,Z1197,Z1197⟩,⟨Z1404,(R Z3094 u59 59),Z1404,Z1404⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
