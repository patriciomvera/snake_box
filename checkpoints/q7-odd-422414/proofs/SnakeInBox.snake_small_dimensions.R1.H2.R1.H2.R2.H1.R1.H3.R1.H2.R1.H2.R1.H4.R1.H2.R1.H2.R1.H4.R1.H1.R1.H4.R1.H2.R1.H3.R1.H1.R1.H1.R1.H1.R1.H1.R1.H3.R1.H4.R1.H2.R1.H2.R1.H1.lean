import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1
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
private def s2457009 : Store4 := (node (node (node (node (node (lf 90119) (lf 4094124085) (lf 62129454243913) (lf 3391869)) (node (lf 10403094675) (lf 58829174317131) (lf 16309313747) (lf 1335363)) (node (lf 56628540153895) (lf 133605361361107) (lf 8658034801) (lf 15704342595)) (node (lf 7583703081) (lf 121510733439131) (lf 3359055) (lf 7583703081))) (node (node (lf 11208302727) (lf 175925887434800) (lf 13355938164705535475786) (lf 12482723856)) (node (lf 117657878806662) (lf 1053955576194228362) (lf 136905641320661) (lf 16643981347)) (node (lf 11879653513) (lf 16443416787) (lf 3457297) (lf 15369683030)) (node (lf 1482805) (lf 16980353243) (lf 3440987) (lf 1482805))) (node (node (lf 9597722763) (lf 1876173) (lf 68727060930605) (lf 12482723864)) (node (lf 981886983751221386) (lf 100949364644900102929465358) (lf 1892567) (lf 16644423800)) (node (lf 129205167022219) (lf 119311441748167) (lf 3424553) (lf 15436914790)) (node (lf 1396146124410372118) (lf 63229100089443) (lf 3359083) (lf 1396146124410372118))) (node (node (lf 11745222791) (lf 1035945575462789254) (lf 62129454063665) (lf 13825064988)) (node (lf 1466531) (lf 62127843434569) (lf 14020102025498287898684) (lf 113262180548666)) (node (lf 12685025453) (lf 14564384969) (lf 3350935) (lf 15704391786)) (node (lf 33539064487979) (lf 2007269) (lf 3473779) (lf 33539064487979)))) (node (node (node (lf 1335431) (lf 68723570860085) (lf 66528037642313) (lf 3359103)) (node (lf 12013756563) (lf 58829174300683) (lf 2007157) (lf 14362632278)) (node (lf 127005338443943) (lf 133605361344659) (lf 3187075) (lf 117661569302606)) (node (lf 11879678120) (lf 990912328639266970) (lf 3490127) (lf 11879678120))) (node (node (lf 11208417415) (lf 175930450837552) (lf 130307900334283) (lf 14630469648)) (node (lf 1269787) (lf 7315497035) (lf 139104933028021) (lf 1425462)) (node (lf 8560118009301034123400) (lf 14832803989) (lf 3375389) (lf 133055269191766)) (node (lf 12685058227) (lf 16980353229) (lf 3211615) (lf 12685058227))) (node (node (lf 13624270987) (lf 47834058006599) (lf 139104127639757) (lf 1875992)) (node (lf 10478164998020038606860) (lf 114912858300559) (lf 13872528070710125199448) (lf 13825065014)) (node (lf 8633913991695749628042) (lf 118211661586583) (lf 3277107) (lf 1876080)) (node (lf 3825655833) (lf 133606435250403) (lf 3309933) (lf 3825655833))) (node (node (lf 927837190347636870) (lf 7047094345) (lf 111225898279995991730552880) (lf 1875996)) (node (lf 10773348927599370633250) (lf 14027448525) (lf 139104597410012) (lf 15369453626)) (node (lf 97318524510375) (lf 1117012018962530504) (lf 3473729) (lf 16241279088)) (node (lf 1414163272303001626) (lf 61029808136231) (lf 3309941) (lf 1414163272303001626)))) (node (node (node (lf 89070240874630) (lf 8389107741) (lf 108807751488355205353373736) (lf 3473791)) (node (lf 29139004497941) (lf 120410416455883) (lf 68727329415253) (lf 15435874339)) (node (lf 3288670247) (lf 1089990970954113170) (lf 3326211) (lf 126457662455886)) (node (lf 32439284424723) (lf 1810525) (lf 3359063) (lf 32439284424723))) (node (node (lf 13745036271623) (lf 680003) (lf 129758144512170) (lf 917520)) (node (lf 50031738724379) (lf 14832738507) (lf 9150688575524852891828) (lf 14362722390)) (node (lf 10994520700901422022666) (lf 52232775720983) (lf 3195173) (lf 15369715802)) (node (lf 9002857885867424759956) (lf 6376054863) (lf 3309923) (lf 9002857885867424759956))) (node (node (lf 15944059559947) (lf 118211393167559) (lf 1135037413527748780) (lf 16241279000)) (node (lf 10335993998) (lf 936862535504150670) (lf 16712114393) (lf 1876022)) (node (lf 7315234859) (lf 1777753) (lf 3424567) (lf 16644874360)) (node (lf 66524279119897) (lf 1876069) (lf 3408241) (lf 66524279119897))) (node (node (lf 10035389090457605734408) (lf 15638012103) (lf 64329148424243) (lf 16241279004)) (node (lf 1417385) (lf 50033618231379) (lf 1139544861982818492) (lf 133053390143546)) (node (lf 96768768688294) (lf 52232909905995) (lf 3195205) (lf 138554706460786)) (node (lf 103916399583387) (lf 13208364209366475784230) (lf 3408249) (lf 103916399583387)))) (node (node (node (lf 2617434119) (lf 138551150198964) (lf 1117020815994978472) (lf 229392)) (node (lf 30238247673863) (lf 120410416439435) (lf 112434528969722038816768052) (lf 917539)) (node (lf 89464347826477860678582280) (lf 7852466261) (lf 3482023) (lf 136353267253326)) (node (lf 102816485367955) (lf 68725718556701) (lf 3490135) (lf 102816485367955))) (node (node (lf 2885787659) (lf 1679561) (lf 68727060930667) (lf 229400)) (node (lf 14698111115) (lf 15906611405) (lf 2040039) (lf 15436464230)) (node (lf 129205167038635) (lf 12617996333166656897094) (lf 3326245) (lf 133055537627226)) (node (lf 30239992635415) (lf 1810641) (lf 3457383) (lf 30239992635415))) (node (node (lf 1171471) (lf 127008023109831) (lf 7449960551) (lf 1335324)) (node (lf 417827) (lf 113813011087502) (lf 68727329366077) (lf 16241279030)) (node (lf 7315234829) (lf 66526426882073) (lf 3391803) (lf 15435956326)) (node (lf 12416614568) (lf 958565) (lf 3539313) (lf 12416614568))) (node (node (lf 5570224147) (lf 15638143177) (lf 1666395641519685682) (lf 1425571)) (node (lf 1876141) (lf 102157552558725185994768402) (lf 210015311741022) (lf 14362001475)) (node (lf 1450033) (lf 12765570287955624935450) (lf 3162439) (lf 1450033)) (node (lf 103366643826842) (lf 15503777959) (lf 3539321) (lf 103366643826842))))) (node (node (node (node (lf 9518817198302440800262) (lf 4094124077) (lf 62129454243881) (lf 3416479)) (node (lf 10403111059) (lf 58829979623499) (lf 16309313715) (lf 13825064995)) (node (lf 56628540137479) (lf 120410819158163) (lf 1056889) (lf 917571)) (node (lf 7583703057) (lf 121510733373595) (lf 3408207) (lf 7583703057))) (node (node (lf 10134610055) (lf 1441222253529727024) (lf 13355938164705535475754) (lf 548880)) (node (lf 48929945346057) (lf 1053962173263995018) (lf 139104664576213) (lf 16644333688)) (node (lf 15637815465) (lf 14832836821) (lf 3522833) (lf 126458199326806)) (node (lf 4094074931) (lf 139103053766869) (lf 3473755) (lf 4094074931))) (node (node (lf 13624254603) (lf 1876181) (lf 110016382146554406048989228) (lf 13825064984)) (node (lf 51129237069845) (lf 100949364644900102929432590) (lf 136355684073686) (lf 16912859260)) (node (lf 6862972516324592599178) (lf 14564384979) (lf 3244331) (lf 15704342629)) (node (lf 1515577) (lf 106993846205060452603936802) (lf 3391851) (lf 1515577))) (node (node (lf 13892706439) (lf 1646665) (lf 111225898279995991999184976) (lf 14362001436)) (node (lf 1859747) (lf 62127843434513) (lf 139104664527069) (lf 117660227125306)) (node (lf 15906250925) (lf 16711885015) (lf 3375425) (lf 133056611369066)) (node (lf 33539064422427) (lf 1892455) (lf 3506547) (lf 33539064422427)))) (node (node (node (lf 1204363) (lf 68723570860061) (lf 66528037642281) (lf 3383707)) (node (lf 14161240211) (lf 58829979607051) (lf 68727597867123) (lf 14630469667)) (node (lf 127005338427527) (lf 981902380739747986) (lf 3227907) (lf 119860592590926)) (node (lf 1466419) (lf 120960977617050) (lf 3539279) (lf 1466419))) (node (node (lf 13355901063) (lf 1441222253529727024) (lf 130307900137643) (lf 1875984)) (node (lf 32437539397651) (lf 6241787981) (lf 139104664330421) (lf 12483674170)) (node (lf 1400875) (lf 9003002018649834406036) (lf 3391773) (lf 136353804124246)) (node (lf 16443154611) (lf 1135028616763703500) (lf 3318163) (lf 16443154611))) (node (node (lf 11476885643) (lf 56630687948871) (lf 139104127639725) (lf 15435874328)) (node (lf 1269911) (lf 114912858267791) (lf 13872528070710125199416) (lf 14362001462)) (node (lf 1417261) (lf 14430134423) (lf 3391797) (lf 16241279077)) (node (lf 8120639543) (lf 1053968771944571042) (lf 3342701) (lf 8120639543))) (node (node (lf 44531361898505) (lf 7047159881) (lf 1990771) (lf 15435874332)) (node (lf 1384611) (lf 14027448521) (lf 139104597409980) (lf 126456320278586)) (node (lf 97318524510351) (lf 1794139) (lf 3522881) (lf 16643981424)) (node (lf 1414163272302936090) (lf 13208364209916567371846) (lf 3342709) (lf 1414163272302936090)))) (node (node (node (lf 1105927) (lf 139100906021045) (lf 136904835670185) (lf 3506559)) (node (lf 46731190542357) (lf 129206509478091) (lf 68727329415221) (lf 15436374118)) (node (lf 7046766631) (lf 1744981) (lf 3350935) (lf 128656685744206)) (node (lf 63225878470707) (lf 51133398294557) (lf 3408215) (lf 63225878470707))) (node (node (lf 22541129293831) (lf 811075) (lf 129758144315562) (lf 16241278992)) (node (lf 12550627475) (lf 15906480331) (lf 9298262528114529304756) (lf 14631157850)) (node (lf 10994736873683535806474) (lf 48934106488855) (lf 3227941) (lf 126458467762266)) (node (lf 31339772796967) (lf 1576312102422495310) (lf 3342691) (lf 31339772796967))) (node (node (lf 24740957921293) (lf 127007486189767) (lf 7584211051) (lf 16643981336)) (node (lf 1335331) (lf 936862535504150670) (lf 1121530463204868280) (lf 15435874358)) (node (lf 4094042157) (lf 48934106603545) (lf 3506487) (lf 16912449637)) (node (lf 3825541145) (lf 827491) (lf 3441009) (lf 3825541145))) (node (node (lf 1204243) (lf 13490512009) (lf 63228563054643) (lf 16643981340)) (node (lf 1482921) (lf 63228026200147) (lf 1056879) (lf 136351925076026)) (node (lf 96768768688270) (lf 52232909905947) (lf 3227973) (lf 138555109113976)) (node (lf 102816351084699) (lf 15504007367) (lf 3424633) (lf 102816351084699)))) (node (node (node (lf 4765048839) (lf 138551150198956) (lf 1925227) (lf 1335312)) (node (lf 47832447000599) (lf 129206509461643) (lf 112434676543674628493180980) (lf 1335408)) (node (lf 11879653543) (lf 7852499029) (lf 3514795) (lf 138552290541646)) (node (lf 133603213598867) (lf 68725718491165) (lf 3539287) (lf 133603213598867))) (node (node (lf 1812062219) (lf 1745097) (lf 62129722712141) (lf 1335320)) (node (lf 14698373275) (lf 1695823) (lf 2040023) (lf 15704899690)) (node (lf 102816082649227) (lf 12617996333166656897046) (lf 3162407) (lf 136354072559706)) (node (lf 1396146674501828646) (lf 1777873) (lf 3506535) (lf 1396146674501828646))) (node (node (lf 11745222795) (lf 118211393151111) (lf 7449960527) (lf 1425436)) (node (lf 811043) (lf 1712209) (lf 14020102025498824900700) (lf 16643981366)) (node (lf 11879686315) (lf 66526426865689) (lf 3440955) (lf 133056342933606)) (node (lf 16644513972) (lf 1876195) (lf 3359091) (lf 16644513972))) (node (node (lf 3422773267) (lf 8560262142083443769480) (lf 1666395090623021106) (lf 442403)) (node (lf 1876149) (lf 120410953392339) (lf 8658067577) (lf 14630469699)) (node (lf 3288702993) (lf 12765561280206010400794) (lf 3211591) (lf 3288702993)) (node (lf 103366643761306) (lf 1044962122311188646) (lf 3187075) (lf 103366643761306))))) (node (node (node (node (lf 1138823) (lf 4094124061) (lf 66527500755017) (lf 3441021)) (node (lf 12013723795) (lf 58829979639883) (lf 16309182643) (lf 13825761358)) (node (lf 10847144904496058220550) (lf 133605361377491) (lf 1056881) (lf 16643981379)) (node (lf 11879694508) (lf 120410684874907) (lf 3440975) (lf 11879694508))) (node (node (lf 11208351879) (lf 175930450870328) (lf 13355938164705535279146) (lf 13825064976)) (node (lf 10330573028832560988180) (lf 1679437) (lf 139104664576181) (lf 16912449571)) (node (lf 12416524425) (lf 16443449557) (lf 3424537) (lf 128657222615126)) (node (lf 93091568025198314593337364) (lf 139103053766861) (lf 3490139) (lf 93091568025198314593337364))) (node (node (lf 10403045515) (lf 125358554317000) (lf 110016824868412175078228012) (lf 14362001432)) (node (lf 51129237069837) (lf 100949364644899552838074382) (lf 2039929) (lf 12482723894)) (node (lf 8633859947400709554314) (lf 14564384967) (lf 3309867) (lf 15705350250)) (node (lf 3825655861) (lf 106994141352965631956762658) (lf 3457387) (lf 3825655861))) (node (node (lf 113811198697607) (lf 5973286983) (lf 111225898279995991999184944) (lf 14630469660)) (node (lf 368681) (lf 62127843418129) (lf 139104664395965) (lf 119859250413626)) (node (lf 15906349229) (lf 16711885013) (lf 3408193) (lf 136355146301546)) (node (lf 32439015923739) (lf 57731273482279) (lf 3539315) (lf 32439015923739)))) (node (node (node (lf 1335435) (lf 4094074909) (lf 108807456308923179341512744) (lf 3408255)) (node (lf 14161436819) (lf 99739700883462732043010058) (lf 66528306159701) (lf 14631067738)) (node (lf 1035920284480454790) (lf 1089988771796639890) (lf 3285391) (lf 13825253454)) (node (lf 32439284441139) (lf 120960977551514) (lf 3162451) (lf 32439284441139))) (node (node (lf 13356032135) (lf 581699) (lf 129207851638955) (lf 15435874320)) (node (lf 32437539397643) (lf 7315628109) (lf 9298276040563618513108) (lf 1425475)) (node (lf 58827831877675) (lf 1761367) (lf 3522845) (lf 138552827412566)) (node (lf 12685090997) (lf 6376087639) (lf 3514795) (lf 12685090997))) (node (node (lf 13624369291) (lf 47834057990151) (lf 139104127393965) (lf 15704342552)) (node (lf 1269903) (lf 113813078204559) (lf 13872528070710125068344) (lf 14630469686)) (node (lf 3288703019) (lf 14430036119) (lf 3359031) (lf 16242221170)) (node (lf 66524279136297) (lf 1089997568963535010) (lf 3285391) (lf 66524279136297))) (node (node (lf 10035244958226898321416) (lf 14027399367) (lf 64329148555347) (lf 15704342556)) (node (lf 1417379) (lf 114912791199944) (lf 139104597278908) (lf 128655343566906)) (node (lf 97318524477583) (lf 52233044189267) (lf 3547567) (lf 16912449648)) (node (lf 1414162721943142426) (lf 13208364209916567371814) (lf 3252619) (lf 1414162721943142426)))) (node (node (node (lf 1543626759) (lf 139100906021037) (lf 1117020816129425576) (lf 3539327)) (node (lf 1237015) (lf 129207314784459) (lf 68727597867093) (lf 15704342563)) (node (lf 3825606697) (lf 6241820755) (lf 3416479) (lf 13825343566)) (node (lf 63225610002451) (lf 51133398229021) (lf 3424599) (lf 63225610002451))) (node (node (lf 22541666230281) (lf 630857) (lf 129207784521898) (lf 16643981328)) (node (lf 14698111123) (lf 14832771277) (lf 9298276040562678857908) (lf 1425509)) (node (lf 102816082665643) (lf 52232641470487) (lf 3260709) (lf 128657491050586)) (node (lf 31339772796951) (lf 14832836817) (lf 3359079) (lf 31339772796951))) (node (node (lf 42333143965709) (lf 113812943986823) (lf 7584211047) (lf 16912449560)) (node (lf 319523) (lf 114363102478478) (lf 2072701) (lf 15704342582)) (node (lf 7315267629) (lf 66526426882121) (lf 3522871) (lf 16913309820)) (node (lf 8120639513) (lf 860261) (lf 3457393) (lf 8120639513))) (node (node (lf 1812127763) (lf 14564335817) (lf 1666395641519816786) (lf 16912449564)) (node (lf 1876137) (lf 63228026216531) (lf 1056863) (lf 138550948364346)) (node (lf 96768768655502) (lf 12765570287955625001034) (lf 3293509) (lf 96768768655502)) (node (lf 846779546229620890) (lf 15504007335) (lf 3449251) (lf 846779546229620890)))) (node (node (node (lf 9597689991) (lf 138551150149804) (lf 59930565173291) (lf 1425424)) (node (lf 14429642899) (lf 129207314768011) (lf 112434676557187076642734132) (lf 16241279011)) (node (lf 15637749927) (lf 14564368595) (lf 3547567) (lf 119861129461846)) (node (lf 837768498751226002) (lf 14832853205) (lf 3359067) (lf 837768498751226002))) (node (node (lf 2885902347) (lf 1876169) (lf 62129722712109) (lf 1425432)) (node (lf 120409073868947) (lf 100949364644900102929465414) (lf 1990887) (lf 1425520)) (node (lf 129205167055019) (lf 12617996333166656798742) (lf 3211559) (lf 138553095848026)) (node (lf 1396146674501828630) (lf 14765719760) (lf 3178857) (lf 1396146674501828630))) (node (node (lf 13892706443) (lf 127007486173319) (lf 7449927759) (lf 442396)) (node (lf 1368227) (lf 62127843434573) (lf 14020102025498824900668) (lf 16912449590)) (node (lf 12684992683) (lf 66526426767385) (lf 3506491) (lf 136354877866086)) (node (lf 16644513960) (lf 1908965) (lf 3391859) (lf 16644513960))) (node (node (lf 5570256915) (lf 1663051) (lf 16443662547) (lf 1335350)) (node (lf 1026919682631073954) (lf 133605092925651) (lf 8658067569) (lf 1876035)) (node (lf 7583703085) (lf 12765570287405265141786) (lf 3244363) (lf 7583703085)) (node (lf 102816283967642) (lf 1908841) (lf 3219847) (lf 102816283967642))))) (node (node (node (node (lf 1204359) (lf 8389107771) (lf 66527500754985) (lf 3539325)) (node (lf 14161207443) (lf 50033081278475) (lf 1099011914909499570) (lf 14362001443)) (node (lf 96218610196615) (lf 120410953375891) (lf 3162371) (lf 16912449603)) (node (lf 11879694504) (lf 120960977617098) (lf 3457359) (lf 11879694504))) (node (node (lf 13355835527) (lf 175930450870320) (lf 13355938164155175485482) (lf 14362001424)) (node (lf 10330573028832560988168) (lf 6241755211) (lf 139104933028053) (lf 16912769148)) (node (lf 15637881001) (lf 16443482325) (lf 3522841) (lf 14362214486)) (node (lf 12416622771) (lf 16980353237) (lf 3539291) (lf 12416622771))) (node (node (lf 11476787339) (lf 1630279) (lf 110016824881924623227781164) (lf 14630469656)) (node (lf 10478164998020038606868) (lf 114912858300615) (lf 66528306077785) (lf 548918)) (node (lf 8633913990596238000266) (lf 119311441649815) (lf 3326251) (lf 917605)) (node (lf 3825655849) (lf 106994141370980030466244642) (lf 3506539) (lf 3825655849))) (node (node (lf 13892968591) (lf 7047028807) (lf 111225898279995991998988336) (lf 827420)) (node (lf 434221) (lf 62127843385361) (lf 139104127525053) (lf 12483076154)) (node (lf 8707709976289488486540) (lf 16711885001) (lf 3440961) (lf 138554169589866)) (node (lf 1414163272303001642) (lf 61029942616103) (lf 3277173) (lf 1414163272303001642)))) (node (node (node (lf 1335443) (lf 4094009373) (lf 108807751456828358694338600) (lf 3441023)) (node (lf 15944596496403) (lf 99740291179273090748661770) (lf 66528306159669) (lf 1876003)) (node (lf 1384489) (lf 1089990970819895442) (lf 3293443) (lf 15369617486)) (node (lf 63225610018867) (lf 120410617757850) (lf 3342675) (lf 63225610018867))) (node (node (lf 7305658333200028598407) (lf 614467) (lf 129758144512202) (lf 15704342544)) (node (lf 50029725442059) (lf 14027432139) (lf 9298276040563618513076) (lf 13825851470)) (node (lf 58827831861259) (lf 52232775721043) (lf 3178789) (lf 14630559834)) (node (lf 16443220149) (lf 6376087631) (lf 3162467) (lf 16443220149))) (node (node (lf 13624500363) (lf 98530627489893313900199942) (lf 1067481769849749676) (lf 917528)) (node (lf 1237135) (lf 114363102478534) (lf 13872528070709319761976) (lf 827446)) (node (lf 3020251149) (lf 972895731106496662) (lf 3408183) (lf 16643981413)) (node (lf 66524279136281) (lf 1089999767986790562) (lf 3375473) (lf 66524279136281))) (node (node (lf 10035389073414974177288) (lf 14564270279) (lf 64329148555315) (lf 917532)) (node (lf 1482915) (lf 1728595) (lf 139104060407996) (lf 12483166266)) (node (lf 96218744414351) (lf 51133398278219) (lf 3178821) (lf 136355683172466)) (node (lf 103916399648939) (lf 13208364209916567142438) (lf 3375481) (lf 103916399648939)))) (node (node (node (lf 2617368583) (lf 103916332548268) (lf 1049465172316979368) (lf 196624)) (node (lf 30238247673875) (lf 129207314800843) (lf 68727597867061) (lf 15704809578)) (node (lf 7046832169) (lf 7852433491) (lf 3449251) (lf 133054732320846)) (node (lf 92487031319405306755432466) (lf 68725718605853) (lf 3473751) (lf 92487031319405306755432466))) (node (node (lf 40133852274697) (lf 11953940565911115726914) (lf 1941613) (lf 16912449552)) (node (lf 12550627467) (lf 15906513101) (lf 2040051) (lf 1876142)) (node (lf 129204361732267) (lf 47834326425623) (lf 3309861) (lf 14630649946)) (node (lf 31339772698647) (lf 1810649) (lf 3424615) (lf 31339772698647))) (node (node (lf 13691363466) (lf 118210990497927) (lf 7584211023) (lf 286748)) (node (lf 352291) (lf 114363102445710) (lf 68727329366109) (lf 917558)) (node (lf 7315365933) (lf 48934106505241) (lf 3359035) (lf 128658296356966)) (node (lf 66524279021593) (lf 893029) (lf 3482023) (lf 66524279021593))) (node (node (lf 3422740499) (lf 15638077641) (lf 1666395641519816754) (lf 1425443)) (node (lf 1482925) (lf 50033618214931) (lf 909407) (lf 13825065027)) (node (lf 96218677297294) (lf 12765570287955625000986) (lf 3342661) (lf 96218677297294)) (node (lf 103366643826858) (lf 127008828350631) (lf 3473785) (lf 103366643826858)))) (node (node (node (lf 10134560903) (lf 4094107697) (lf 61030076801067) (lf 442384)) (node (lf 14429642887) (lf 981897982156300426) (lf 139104933028083) (lf 16241680498)) (node (lf 12416589993) (lf 14832804051) (lf 3383707) (lf 14362124374)) (node (lf 1089970077883973778) (lf 14832853197) (lf 3391835) (lf 1089970077883973778))) (node (node (lf 5033517067) (lf 1745101) (lf 68727060930637) (lf 442392)) (node (lf 120409073868939) (lf 100949364581849158054887438) (lf 1990871) (lf 16241770610)) (node (lf 129204361715851) (lf 12617996332616565440534) (lf 3309863) (lf 15435874405)) (node (lf 1396146674501730326) (lf 1859683) (lf 3342697) (lf 1396146674501730326))) (node (node (lf 113811198697611) (lf 1035941177416278150) (lf 62129722695729) (lf 12482723868)) (node (lf 1400995) (lf 44535523155985) (lf 14020102025498824769596) (lf 12482797626)) (node (lf 15906218155) (lf 14564384981) (lf 3522875) (lf 138553901154406)) (node (lf 1531963) (lf 1941733) (lf 3424627) (lf 1531963))) (node (node (lf 5570453523) (lf 50033081294923) (lf 16443662515) (lf 12483584058)) (node (lf 1368103) (lf 118211795902611) (lf 1056893) (lf 15435874371)) (node (lf 3288670225) (lf 121510733439179) (lf 3342667) (lf 3288670225)) (node (lf 1548349) (lf 66528037642343) (lf 3375485) (lf 1548349))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1872222c3d70889 0x115c38847758306 0x8cc1f5477788aa 0x36c1f64779845a) (w 0x9d4122477b81aa 0xb6413682d484eb 0x1dfe3ba84688efb 0x1e0635c84550d79)) (q (w 0x158c2dac60b0b69 0x1e1630585628f07 0x17ca2b5c51d0ad5 0x1e262b387878bea) (w 0x17cc3c5c5f50ba5 0x1e3e0c182288f1b 0x13e23c8c3ff0991 0x17ba3c9c51f0c12))) (q (q (w 0x182c30447958c16 0x1e662da85ee8f2f 0x14da3cdc60b0aad 0x8dc07485750b56) (w 0x1e7e28c85b88f3b 0x4f435847a187e2 0x1e5e3cb85ee8f47 0x1e4422a87a589f2)) (q (w 0x1e563ca854c8f4f 0x9d23d4c297070d 0x173a13ac2d7055e 0x5da3d5c6090c16) (w 0x184c27c47ad827a 0x13e428e86148c27 0x1ec6102866e8f5f 0x1ece22984590eb1)))) (q (q (q (w 0x1dfa13ac27505b1 0x66c00847b587fe 0x72c0dd47b781c2 0x1eee10382228f73) (w 0x1ef6267878d08c9 0x116427d843907fe 0x5740af84ea8f7f 0x1f0e3cd85628f83)) (q (w 0x199433082970cd9 0x1f1e34480108f8b 0x1f2635480670d91 0x1a9c361805b0021) (w 0x1f3628f85fe8f97 0x16223e7c5d70b0d 0x145c2a845898b5a 0x180430185648aa3))) (q (q (w 0x16723e9c2270fa3 0x146c2ae47d58c16 0x156630185588a37 0x4228dc51b0b49) (w 0x1f542ff455d8d1a 0x1cf41d6872c8d1b 0x1f6635380108faf 0x91233fc67f0021)) (q (w 0x96416747db85d6 0x1f6e1cf87da8fbb 0x15523efc60f09f1 0xe9c12247af8f5e) (w 0xa441c647e18752 0x19c38547e3874a 0xec438e47e58d66 0xd3416c47e7875e))))) (q (q (q (q (w 0x1fae17482448fd3 0x1fb636583ad0d99 0x1fbe39083ad0e61 0x1fc605a80b90021) (w 0x13323f9c60b0a99 0x1fcc2b147f58f12 0x13a23fcc1bf0fef 0x16523fdc3df07c2)) (q (w 0x182c2c847fd8bea 0x42400c5ef0fff 0x175c308467d8cfa 0x20163fe85849007) (w 0x201e36581cb0e55 0x18021d2c3a50489 0x19c06848098c06 0x203603381729017))) (q (q (w 0x14d40cb850d0a91 0x1c8434480fc832f 0x15262b782368a1b 0x1a261ef83e109d5) (w 0x1a9e3aa86a701f9 0x144e07485130a71 0xe2a29cc2990719 0x2ec068480f810e)) (q (w 0x2dc059855c9023 0x4f40b848138176 0x205e02d80d0902b 0x4f42194819816e) (w 0x160630585809037 0x164c40ec6030b3d 0x1d6c17a8732903f 0x81c10286749043)))) (q (q (q (w 0x89c3c286089047 0x209e108882589f2 0x20a637582050cd5 0x20ae33882050de1) (w 0x20b632d82110d85 0x20be33682110ecd 0x42418c3ff07dd 0x117439148338cf2)) (q (w 0x1a1400848358e12 0x116422a87608d0b 0x20e628c85d4906f 0x20ee35e84530d75) (w 0x20f60ae81650865 0x20fe1ef82b708a1 0x17bc420c60b0b81 0x211612e82d69087))) (q (q (w 0x76e0ee80f303b5 0x177a0eec41d09b9 0x156e2ad841d8bea 0x177e16c82af0545) (w 0x182c2ed484785ae 0x1702425c5631093 0xa822e0c2250f0a 0x1e161c5838f0562)) (q (w 0x1f44112484d80ce 0x137a428c4df109f 0x180c2a748538fa2 0x215e0c581f690ab) (w 0xb623e6c7cd0bb5 0x145c302485984b6 0x1da228bc5f309be 0x189a302c727097e)))))) (q (q (q (q (q (w 0x1d6a42dc633097e 0x1ca242ec4c1097e 0x217e42e8723097a 0x21860d381ad03f1) (w 0x136c431c8090be1 0x158c11248658996 0x8943e181e890cf 0x21ae2fd850690d3)) (q (w 0x21b607480030a5e 0x1772246c48d0999 0xc1c3c2486f8c06 0x133419881bc90e3) (w 0x147c28a85ef0a9e 0x145627a85db0bba 0xcbc0de87950999 0x13d428a8479066a))) (q (q (w 0x122c25c872a865f 0xcd642f872d0e46 0x14563ae84c10e55 0x145425c84bb0e45) (w 0x176e0e587648a2b 0x177625b84bb0e51 0x17743b784bf0e55 0x1b2c25f86d88f2b)) (q (w 0x1424283800290e7 0x142613682608a0f 0x21d6002800b0141 0x3422e8c8090ba1) (w 0xac16b487790ea 0x2d440780d090f3 0x21ee05c8876901f 0xb5243ec48b08f1)))) (q (q (q (w 0x219a284c2d90a12 0x21fe0df854d0a3e 0x5dc0ba815b028d 0x158c0ff82249103) (w 0x1534042851f03f2 0x3fc01481bf0142 0x5da441c09509ea 0x2204442c0dd01be)) (q (w 0x7240e586529103 0x22263e181ea910f 0xe2a445c1cb0d51 0x13c1c7488d8176) (w 0x22460c981ec911f 0x137a28ec51d0abd 0x12ec38c455f8916 0xf6c1e648938e12))) (q (q (w 0x1e6c2ff489581c6 0x12c0268434912f 0x4ac21b84309133 0x155c09581ea9137) (w 0xb622abc51f02ee 0x12421a489d852e 0x122c197489f808e 0x72c11448a18326)) (q (w 0x22961ff84ce9147 0x13a228cc5190ad1 0xb40ba48a78912 0x13d410288689153) (w 0x22ae09e817290d3 0x8a428cc5190ba9 0x12240ff84ec915b 0x22c60c98868915f))))) (q (q (q (q (w 0x11ea459c4bb0d95 0x12dc1e648b58326 0xe8c1d248b78972 0x22e63f8838e874b) (w 0x22ee1c0834b01a1 0x22f605e8307071d 0x6f245fc3250961 0x9ea460c2250fee)) (q (w 0x10dc45348c387fa 0x231e05e838a918b 0x13a2464c5d70b89 0x5ca465c4ef035e) (w 0x5ca466c15f02c6 0x13bc467c15d02c2 0x46c0b948d1919a 0x46c014810c91a7))) (q (q (w 0x5da46ac17302ee 0x7a246bc8810096 0x10dc27448d98326 0x170e30185c291b7) (w 0x2376068834b071d 0x1e5246fc3210619 0x13ba470c5150782 0x79a471c1ff086e)) (q (w 0x17ec2c648e58a3a 0x8dc17c856f0b1b 0x23a6245871a91cf 0x20ca3edc39d0fb5) (w 0xe32475c06300ce 0x1e3a476c2d50772 0xd64267478f89ea 0x23c63ba86bc91df)))) (q (q (q (w 0x1382479c4f51149 0x4ac0fe48f58872 0x23e63ba846491ef 0x34247dc06305b1) (w 0x119a47ec0630052 0x17d42db48ff8872 0x24061cf82448b6f 0xb52481c3230489)) (q (w 0x2d4068490580ce 0x242607b8188920f 0x242e1af83610489 0x167a486c3670489) (w 0x242c1a7459f90aa 0x243e158837f10ab 0x2402488c31f0489 0xd642664913873a))) (q (q (w 0x61c0788184922b 0x61e16580d0830b 0x5da165c18b03f9 0xa741c74917827e) (w 0x1fae17587ea9233 0x1f1a48dc06705b1 0x4248ec55d075a 0xebc398463b8c76)) (q (w 0x173c233491f8e1e 0xc435856e9243 0xdc018886b846e 0x29c049808f006f) (w 0x6bc25a4093814a 0xebc39d44b589ca 0x3ac00849238e32 0x1b341d786c881d7))))))) (q (q (q (q (q (q (w 0x190c1d78646924b 0x1c2c1d68708924f 0xec438749298fce 0xec4358492b8e42) (w 0xc94274492d8d5e 0x1c4c1d88724925f 0x189c1d886249263 0x1c9c1d887149267)) (q (w 0x1b8c1d686e4926b 0x1c740588662926f 0x6f40c986be9273 0x8a42b1851f0a9a) (w 0xeb4399451f89ea 0xeb4359454d8e46 0xeb4323493b8d62 0x72431e493d8c8a))) (q (q (w 0x25060de893f8d52 0x13d421c839709c1 0x1c9c1d687369287 0xf2e1ed83ca928b) (w 0x1fac4a3c297059d 0xf2435c824b0d5e 0x13b24a4c2470d6e 0x1fdc114494b8742)) (q (w 0x65c074494d837a 0xe3c158838a832f 0x25461fb8894929f 0x1e5e27c87970999) (w 0x207430649538916 0x255e27c837512ab 0xf3625f84c10799 0x64c1bb859f0379)))) (q (q (q (w 0xa1c435459f85ea 0x594274427f84fe 0xe1c02682a092b3 0x844112495b8716) (w 0x1fd4112495d89fe 0x2ec0fc47f58a06 0x109c0f2847a92bf 0x114c21c842092c3)) (q (w 0xbdc178886a92c7 0x24361b2890c92cb 0xdd42e285d70b45 0x234c0bb45c5884e) (w 0x13402282d491a7 0x18f40ea84ce92cf 0x25ae224842e92d3 0x1ebc0de496d8526))) (q (q (w 0x25be30884f88f5f 0x1af24b8c09b0c79 0x183427c49738a02 0x1804301860c92eb) (w 0x136c306c4f90c03 0x15de2bb823692ef 0xfac27c88030b71 0x16e635e878107fe)) (q (w 0xffc1f58799099d 0x1e6635c86bd0f02 0x1382401c05d01a1 0xd6431e47d18fa2) (w 0x17dc44584cf12f3 0x175623185d50bae 0x1b0435e878107fe 0x98416782db096e))))) (q (q (q (q (w 0x1ae421b84bf0d62 0x25f62d6859892f7 0x180627c860109c1 0x7bc0ce800b0285) (w 0x11443f084ed0352 0x7be243843502be 0x7bc1df888b0f31 0x7be11f86b70cf2)) (q (w 0xcf23ccc0a101a1 0x184c2d6859912e2 0x1ac422e83af0496 0x1acc4bd86af097e) (w 0x18524bdc6a90d72 0x13e40f6897f8a3a 0x1b044bc897a83db 0x22e425f86b1096e))) (q (q (w 0x1e3423148b98cf2 0x1e041ff878d8f22 0xef416d86b90d7a 0x122425b86c1086e) (w 0x1ac44bc8327064a 0x25ee25b86c1097e 0x1eba2aac56d0aa9 0x18f44c0c09b039e)) (q (w 0x12fc35886a91307 0x121c0c584b70d82 0x25ec25f893b0f02 0x1fc24c2c8b90852) (w 0x82c30047f18cf2 0x196c24387b70d56 0xe2a4c3c391064e 0x1fc649689870fe2)))) (q (q (q (w 0x128c1c58089090d 0x11743f886c30746 0xa5c14e86af0022 0x22e421484bf130a) (w 0xe8e35c84370cf2 0x9e16a8027059d 0x1aba3f8c20b03d1 0x7bc123824b11f6)) (q (w 0x12dc36086b10d72 0x7be25f83a312f6 0x22e6243818b1305 0x1b04358897903dd) (w 0x25a20f7c4bf096e 0x167447dc60b0bde 0x2a432d839706f2 0x1354228816503f6))) (q (q (w 0x88a2cec6b30d6e 0x17cc2fa856711e2 0x13b40ff888b099e 0x1adc2ce86c30fc2) (w 0x11443f084ec8b3b 0x16740ce80f70352 0x1adc33c86bd07fe 0x1b0411f80070d72)) (q (w 0x25e425f893b096e 0x9f4214842b090e 0x1b0425f86b103de 0x6761d1897b096e) (w 0x24b40c5845d1305 0x10a414b84870d5e 0x1b044bd819d03de 0x12fc25b86a90d62)))))) (q (q (q (q (q (w 0x1b020cec4bd0d72 0x6740f7c973096e 0xb3c0138260833b 0x16761b183bc8747) (w 0xef22f9c7a50f21 0x12fc25b867986d2 0x67412282b70572 0xadc1de419d8d6e)) (q (w 0x1eac27c497b8572 0x23e62e788f88f57 0x8dc2d785fb0add 0xfac1708495078e) (w 0x17bc2dd84630f22 0x166430585ad0b9e 0x92c1ff83390b22 0x16461ff83ea8adf))) (q (q (w 0xb742ca878b08c5 0xffc125856f0672 0x15ce2b982368adf 0x1abc49689790add) (w 0x112415b83a30d86 0x1ad433b86ad0566 0x1ac435c84370836 0x1e0435e86c112e6)) (q (w 0xef416d85d48adf 0x15bc122831d063e 0x1adc35e878107fe 0x674177843708d6) (w 0x12fc35884bd0d72 0x67625b86c112e6 0x13a22b7c82d0449 0xa4c1d14599893e)))) (q (q (q (w 0xe1a2ddc2450fd6 0x1dfa2eac295073e 0xbc400a827f0802 0x173c19c833d05ee) (w 0x17d42ca86090c16 0x161c16182bd0c1e 0xbc612586110bae 0x89217bc575046d)) (q (w 0x44c208457583aa 0x1692089c3eb07e2 0x2fc1c745878b5a 0x16964bf84f88b2b) (w 0x16b635e87810be5 0x1ae22dcc5b90d71 0x17ce4bc85ad8b5a 0xa7a305c23f05d9))) (q (q (w 0x183e218842f009e 0x1ea22d2c5a503d1 0x1dfe49d8611873a 0x128c3c5c3a709d1) (w 0x260e27486c292ff 0x255627c895506ed 0x25e427c88fb0c11 0xffc3c084bf0d62)) (q (w 0x1ae425b86c10d7a 0x17ec17085488c13 0x12541e385af05e2 0x1ab427c85ad0b72) (w 0x92c22e86b50cee 0x13a2178c6bd0d72 0x25e417843c78fc2 0x24b43bf85ba85e3))))) (q (q (q (q (w 0x92c15e48fb8d6e 0x12fc47d8608930b 0x12f425b86c112e6 0x23ee0ea87f48c13) (w 0xf2a4b9c2db0f69 0xf8425643cb81c6 0x12c61f084b0895b 0xf3a259c3e10965)) (q (w 0x3840cf43cf81c6 0x50e06f8142833f 0x5120a3c0df028d 0x374086414581be) (w 0x12be1f084ae821b 0x113a0a4c0df0291 0xf7420a444f87be 0x105e1ee8416882b))) (q (q (w 0x114220cc3dd0831 0x174475445187be 0x22fe1f088be91d7 0x12d245bc0e3116d) (w 0x38c1e644b5864e 0x4ce06b8132879b 0x10323c8c5010f21 0xf6424d440d87aa)) (q (w 0xa3e117828e8937 0x103a146c22f0519 0xf54208440f87aa 0x12761ec849c8823) (w 0x111a24cc3d90931 0xf5c221444787ae 0xbe611882f88887 0x412098c0d70261)))) (q (q (q (w 0x8b4127410581aa 0xf1606d83c4849f 0x245a1e1c0db0785 0x221446a491780b6) (w 0x21ee02e887a910b 0x9fa3dac4550f69 0x8c44b2427f845e 0x209e27f882691ab)) (q (w 0xa287c50f0005 0x142c00145118a22 0x142e29780e88007 0x3a2297c53101d1) (w 0x14d407445318a66 0x3a629b80e88a67 0x69208cc5410231 0x15c411b41a58a96))) (q (q (w 0xece2d483b2846f 0x14aa27cc61509f1 0x180c0d2452b8c06 0x14962fa8524834b) (w 0x148208cc5f50231 0x15b429145218bae 0x149e2b685268a47 0x16ba296c56d0a59)) (q (w 0x17ec2bc45358bf6 0x14ee2fd853a8a6f 0x8da297c5fd0a5d 0x17b400142378bfa) (w 0x14c62f685308007 0x14ca2a0c5ed0ae5 0x16ac28745338b9a 0xbde2d582f68a1f)))))))) (q (q (q (q (q (q (q (w 0x14422a3c5610a8d 0x37400845118ac2 0x3be077801081bb 0x42071c0e30021) (w 0x37c00840d381a6 0x386070801081bf 0x42076c0ed0021 0x1a4c008454b8d02)) (q (w 0x15b634f80108ac3 0x422b8c69b0021 0x1a8c00845738cb2 0x16a634b80108af3) (w 0x3f2008c61b0021 0x3407e40098012 0x3e00780fc801b 0xf0a07ec2330789))) (q (q (w 0xf4c07e43c38466 0xf0e1e983c281fb 0x12d21e2c3db079d 0xadc22743cf87c2) (w 0x16ae27f87ba896b 0x167a2d7c5010f69 0x135c231459f875a 0x17cc40e883906ea)) (q (w 0x1af41ff897512de 0xb6c27d827d0f02 0x12041de86c1085e 0x1ac41e386c3096e) (w 0xc7419086b31276 0x914180831f05fa 0x1824177819d0d6e 0xd444b444d78d72)))) (q (q (q (w 0x175e12382ce8b9b 0x13ec14a82f10d65 0x10bc361892d0d5e 0xf1c35885bb0d82) (w 0x11f425f84b70902 0x1adc26b823f054a 0x18240ce841b08d6 0xbc601680dc833b)) (q (w 0x26120cec4bd0339 0xf1c36144d7850a 0xffc23184370872 0x67435d84590d6e) (w 0x135e22c84d6878f 0x1aba2f6c81d0b05 0x2c43f844d789ae 0x1ac449d85f28beb))) (q (q (w 0x3822f9c6c309f6 0x1af22fdc00d0012 0x8921e3c2db078e 0xba426b45fd840a) (w 0x20744ba44d785b6 0x182614289568c07 0x1e7230ac1d50451 0x512202c405080e)) (q (w 0x186e0fe81f902ba 0x158a32cc00b0116 0x1eac23346818f26 0x1a5e28c84668d27) (w 0x1b0234dc2910745 0x22e234fc4b7078e 0x11641e5831f064e 0x1b0435886a90d72))))) (q (q (q (q (w 0x24ec35b8245096e 0x1a8e0ce86bb097e 0x12fc24484a30be5 0x22e22f9c4b70d82) (w 0x17cc34f83bd063a 0xf2c35187930b9e 0x1ac435486b908b2 0x1adc12284b70d82)) (q (w 0x67435d84bf1276 0x17ce25b86c10a06 0x222c2d787751159 0x1b0435c82db0d7a) (w 0xffc35e469f896e 0x6f43f985ef099e 0x18f4243809b0316 0xef44458351064a))) (q (q (w 0x1ac41e586b90d3e 0x67425b86c1097e 0x1adc122839d0602 0x1b0428186a90be6) (w 0x201416245f3896e 0xb8401d88d48d3f 0xb141bc83750206 0x1f3c2c383ef08c6)) (q (w 0x25bc30985b70b9e 0xa1412587df0f26 0x1af4357843907fe 0x1f8415a83a30d86) (w 0x1ad435b83910562 0x1aa435c84590cee 0xa9425b86c10d62 0x1acc25f893b0be6)))) (q (q (q (w 0x19e21f7c19d0d76 0xfbc4b787cf09ae 0x12dc35886b908b2 0x12fc49d85f3047e) (w 0xfbe0ce86bb0d66 0x24b423e87ab078d 0x116415782e9070e 0x1b0425f819d0d76)) (q (w 0xe7c33c839f096e 0x17cc11f81ef07de 0x67635c84bf096e 0xa8a0f7c81f06f9) (w 0xf1e16b82cf0092 0x25ba0cec4bd0339 0x1af441d89631192 0x59422743ef8d76))) (q (q (w 0x17ce3c584d789da 0x1a8e16d877508cd 0x1ed63ba882d044d 0x1eee1038519044d) (w 0x119a3d5c7ab08c5 0x1f4411347f19072 0x22e60238144900b 0x8a234bc697044d)) (q (w 0x24fe49f88d58d02 0x1e724abc0070181 0x10e43004965825a 0x180635d86bd1076) (w 0x2092349c4390d25 0xa324b4c83b11e2 0x196a01fc423007e 0x25a24c2c1d512ba)))))) (q (q (q (q (q (w 0xbbc1c54987905a 0xe1a4c5c0a91313 0xc24475498d855e 0x15be2b5856e931f) (w 0x222c416885312b9 0x1b0c245865b0722 0x67435f86c1074e 0x67a429c6b7048a)) (q (w 0x26460fd81f70166 0x158c31e81c912b9 0x1b0c3c086a90f26 0x1adc122865b074e) (w 0x24ea4c9c8530972 0xe744c989958976 0x214e42986b7048a 0x8aa4c9c6810449))) (q (q (w 0x1802303c6070ad6 0x11c41bb49978422 0x10ba4ccc4df0bea 0x137a4cdc3bf086e) (w 0x122c1cb82110fa6 0x267e0af8450933b 0x268e21789a1886a 0x1a8a4d2c7751339)) (q (w 0x158c2e7822711c6 0xcea471c7750f26 0x1ffc31e83590136 0x1aa444582290ac6) (w 0x1afc35e82f50eea 0x13bc41649a7833a 0x89423181ff086e 0xffc3c985630b9e)))) (q (q (q (w 0x130435c87811116 0xef416d89a70d62 0x222e35e86c110a6 0x13324d3c02501b9) (w 0x122c1cb82110a2e 0x15ac0ff822a8a2f 0xcec04d86a89353 0x8942b187ff1357)) (q (w 0x1b0c0ea84ed03fe 0x18f417a865b134a 0xd441af83250d62 0x1adc12286bd1116) (w 0x67435f86c110a6 0x26b628885be9117 0x17bc11288af0999 0x26be2cd87ff0ad6))) (q (q (w 0x130435c49b19356 0x110c17b85c89367 0x26d646485968887 0x92c1e083390842) (w 0xa8a4dbc2f5050a 0x258a4dcc2d700ba 0x122c1e087911086 0x210e05d838c8f23)) (q (w 0x202423a899b09b9 0xa5c2b185651092 0x122c1088969044e 0x1a0634089849337) (w 0x214c4c2c2ed0779 0xb1c06588549377 0xbec1c3838b1376 0x214c1de86b7048a))))) (q (q (q (q (w 0x20ec471898690ab 0x2272471c6bd0f52 0x59419c844f048e 0x1b0c4a584e9135e) (w 0x23ac3ba81d51336 0xc84181865b0c7a 0x25e44dd88e305de 0x9141de88550d62)) (q (w 0x67435f88530d6e 0x9c41948558d7a 0x1b02419c38512ce 0x215644586b310aa) (w 0x1b0c4a581ff1325 0x115c340c1d50d02 0x1a02471c6bd0d5e 0x1a0647187a91076))) (q (q (w 0x215418e83250c7a 0x1adc122888b0d66 0x22b242ac6c110a6 0x18f44b9877503aa) (w 0x26cc35e84f7077a 0x22c4354488b9276 0x196c31e86ab03aa 0x222c1c580a90176)) (q (w 0x10dc4c148ad8d7e 0x20e426686a30916 0x1e3c2b385690f0e 0x187435e81d506b2) (w 0xc8417d86b10c7a 0x222c27b83bd115a 0x236c21046a38d7e 0x158c24588410d86)))) (q (q (q (w 0x21a411287f508de 0x1afc36081d5040a 0x196c13e84f7033a 0x2a405d86bb0d56) (w 0xe1c1c5877f0c7a 0xc74192893b125a 0x2154351835106be 0x214c35b8245033a)) (q (w 0x122c36146a38d82 0x110421f879c8eff 0x75410387f48883 0x222e10888fa90ab) (w 0x18f43fe809b067d 0x135c27448ad8fbe 0x24fa46dc4a709af 0x1af425c87810eea))) (q (q (w 0x13a247dc6a311c7 0xa5c4d14973894e 0x260e103882492f3 0x264e1cb80b11331) (w 0x8a44ccc51908d1 0x268e25d892c9337 0x250e10887d31285 0x186a4ccc999044d)) (q (w 0x25041c6818b052e 0x158c35587f30176 0x72404d878f0a3e 0x1ac443d863d0eea) (w 0x18744ca84bb0d52 0x1a8c47d89a30d7a 0x18f2351c19d10a6 0x214e3ba86158c2a))))))) (q (q (q (q (q (q (w 0x13a427781af0961 0x182622d860891f7 0x172a4a0c56b0b15 0xc8c49749958a26) (w 0x1704210492f91f6 0x268e21c84da8b83 0x93419e80150589 0x26be1e4842e849b)) (q (w 0x1aa24d9c4bd0d71 0x6d623c833b036a 0xbe24ddc29d0719 0x1fe23b847500fe) (w 0x26f615682a70841 0x268a4dfc5130b7d 0x2fc4dd49a38916 0x27060d4819e9377))) (q (q (w 0x8a24e1c1fd03f6 0x22c18649c58ac6 0xa542ea89c7871a 0xce24e4c23f073e) (w 0xeac1de49cb8496 0x6d41778680939b 0xef41a889530c7a 0x122c3ef841d0ffa)) (q (w 0xe4441684de836b 0x122c4ba8809036a 0x23432c46818d86 0x13e42b587b48cb3) (w 0x15d6416857492a7 0x11424e7c17d01d1 0x15ac2ba41398272 0x133c31e85f913a3)))) (q (q (q (w 0x4e421749d386a2 0x1ed435e4139886a 0x8e411d83aa8f6b 0x275e177847893ab) (w 0x8a417b848f139d 0x102c204848d0f2e 0x1ab435a88f903aa 0x1f7c3c387930cee)) (q (w 0x8a233bc4f90ad6 0x19dc0ea85cd08be 0x1f7c3c3863d06a2 0xe3222fc4f90ad6) (w 0x2c04585cd8542 0x252a33bc95b061a 0x1e5c112848903fe 0x1ad627c856b03aa))) (q (q (w 0x214e27c856b10a5 0x23e636086bd08ae 0x1ae2457c8af0449 0xae44cf49cf8972) (w 0x4ca4cfc42f086a 0x1ac24ecc5310a86 0x271c1c349db8976 0x112c41e84ee938f)) (q (w 0x27761038224907b 0x25aa4efc207044d 0x8542774295852a 0x84c276496b8896) (w 0x1dd441344a98952 0x9f44e349e18cb6 0x92c35182bd0476 0x1b0a4f1c6b11392))))) (q (q (q (q (w 0x278635e845713c2 0x184c2c489e3139d 0xef435e845705b6 0x1acc47c89e10742) (w 0x271a4e7c8f90976 0xef411f82af0976 0x1acc4f083a111f2 0x1f7c20e847493c7)) (q (w 0x8ec25d867693cb 0xe844e789e30d46 0x1acc47c82bb13c2 0x24344e48986939f) (w 0x273c1b186b30d6e 0x7fc4b4498791f2 0x261c4e382b309de 0xd941b1839f1392))) (q (q (w 0x1adc35989cf121a 0x6bc259496991f2 0x8ec11f86a2835f 0x117412588ac8967) (w 0xbd425c86b90d52 0x22b647c86bf12d2 0x276a3ddc7bb08d1 0x258a456c8f9115a)) (q (w 0xbd44e549699082 0x2bc1c9886a930f 0xae415983869397 0xad615a8244939f) (w 0x22b647c84b71159 0x264a2ebc27d0bad 0x175c1ba48f98416 0x175e3ff87d50672)))) (q (q (q (w 0x25e44cf823f138d 0xb3c13783a29327 0x278618e87a893b7 0x3424f1c15f0285) (w 0xc843d449e78152 0x236c12249e9864e 0xe944b9824491b7 0x27ae04281f892e7)) (q (w 0x23ea4c9c2971325 0xb524f6c2450892 0xc8c4f049ef808e 0x27c612982ce93c3) (w 0x1ea41c6808b1065 0x8dc2bd4833852e 0x5f40c085128af7 0x101c08083ec93e7))) (q (q (w 0x27de23881bc93eb 0x27e617b85e90931 0x258a481c2b11205 0x9c4167403f807e) (w 0x27f614d82d493f7 0x26e612c89b90fb9 0x24420cdc19b03f9 0x1e9426749118562)) (q (w 0x27fe09584268f4b 0xe2a500c25d05b1 0x64c4604a038606 0x281e0978426940b) (w 0x178a504c4bb0d81 0x2d44754a0b92fa 0x283e11f844e941b 0xce2508c2f50675)))))) (q (q (q (q (q (w 0x122c3fa4a1385ea 0xdd440f833e942b 0x1b0426085ac942f 0x1b0c1b186c10916) (w 0x158c3da45ad86a2 0x16b435882f50bae 0x1abc25987eb06a2 0x1acc1cb86b7115a)) (q (w 0x28222d6c65b0d86 0x202421786bb1346 0xe5c35e878112ea 0x25ec32d86c30d66) (w 0xac43ee846b112a 0x1fac2d683bd0756 0x22b435786b70966 0x1ed628d81ea8baf))) (q (q (w 0x1af44d284b90d81 0xeac15882390746 0x12cc3f585ad077a 0x1acc45686af0d6e) (w 0x16b62eb865b0d86 0xb541a08a0d0711 0xe7c14885d7859e 0x1abc25987eb1216)) (q (w 0x1a023eec6b7115a 0x12b416782971076 0x243413786818d82 0x12cc3f5839f0d46) (w 0x11ac35b88ad0d5e 0x268e2d687dd0d62 0x24344e4883b12a5 0x254e35e846b0d6e)))) (q (q (q (w 0x2696259823906d1 0xb3c14b883b0369 0x12b44d286a304de 0x1fac4d189530d82) (w 0x1adc45686af0966 0x16b43ee86b108d6 0x33c48741b58d86 0x1fac12882d7059e)) (q (w 0x1adc45686af0966 0x7ea256c39f0d46 0x9f409582d5141a 0x82c1f784230d56) (w 0x180421c83c103fe 0x25d42e189930d76 0x196c35c88950f02 0x12b435e839108d6))) (q (q (w 0x1adc25987eb077a 0x16b40da88ad0d5e 0x94c34043ef8d86 0x12b435883ef0972) (w 0xef41cf86a308d6 0x1adc25987eb036a 0x6d62d688ad0d5e 0x1e4c1f3809b037d)) (q (w 0x158c4e986a90fe6 0x12f435c857503aa 0xd8436086b10c7a 0x1fac1d583bd06ce) (w 0x1adc45686af0966 0x6d435f819d0472 0x20ec4e884f887cf 0x1b0431e82cf052e))))) (q (q (q (q (w 0x12cc3f5836704de 0x67435b88ad0d5e 0xfbe1f381b50d7e 0xfbc1de84ad07cd) (w 0x1abc35b84b30fd6 0x12dc35f44ad915a 0x25242dc4575836a 0x8e425e8979077e)) (q (w 0x6d435f83e7033a 0x1ac445686af0966 0x265c2ba86c1095a 0xef41c8865b0d86) (w 0xfbc35b84b30fd6 0x16ea0dac8ad0d5e 0x20ec49f43e78972 0x12cc35e877507ce))) (q (q (w 0xd8c45686af0d6e 0x1f844f643ef86ce 0x6d40ea89b0895b 0x18f41f786c106a2) (w 0x15d61b086b105ea 0xdd42d087fd1355 0xbd413e85750722 0x9bc358863d059e)) (q (w 0x12cc3f584ad06c2 0x6d435b88ad0d5e 0x15d635f83ef06a2 0x1a8c152845f0d81) (w 0xf1a152c3ef0d7a 0x20ec152823904de 0x1abc25987eb0aea 0x1afc35986b7115a)))) (q (q (q (w 0xfbe3c08852854b 0x238c36086bd0982 0x15d62b5861488bf 0x15d42d345a189f2) (w 0x94c167827d06ea 0xbd43ba85a10f02 0x238c360845f0d62 0x1afc3f083910d66)) (q (w 0x12cc3f582a5077a 0x6d445686af0d6e 0x117e25b82a58d7a 0x1b041f784bd0549) (w 0x252a152c6bd08be 0x113c07b81650962 0xfbe1d0890d11f6 0xe1c1a08a0d05a1))) (q (q (w 0xfbc14887e3138e 0xa941d08833077a 0x1adc25987eb036a 0x1ad2168c8ad0d5e) (w 0x18f41b386c106a2 0xe841de82d1033a 0x1adc25987eb054a 0x6760da88ad0d5e)) (q (w 0x20cc35d84591365 0xa941d082d1033a 0x1adc25987eb036a 0x167a0cec8ad0d5e) (w 0x14140ce41b58162 0xa9626884e8833b 0x121a0cec19d0d79 0x13aa168c4bd0796))))))))) (q (q (q (q (q (q (q (q (w 0x14740f54341894a 0x117e18e895a87df 0x129624b84950881 0x3722bac0b106ed) (w 0x10ca2cfc029010e 0x115c3e445a1827e 0x16e60ea86da8b5b 0x1b22300c13d03f9)) (q (w 0x102c220461585ae 0x114c47f46818812 0x277a357c5190d57 0xe3a359c2071112) (w 0x6a40fe46b58176 0x3433e46bb83f6 0x18523bac6d1001e 0x1b5a30ac4570b5a))) (q (q (w 0x1f2413a47dd88ae 0x1b24137823b0da2 0x243ba47e38fba 0x20ce05481ea8eeb) (w 0x7ea30ac6150dad 0xeec30a4853827a 0x22b622986d68c2b 0x5da471c05f05b1)) (q (w 0x4340bb48ff87f2 0x24fe09f890f91a6 0x19724a4c1a909d9 0x20242cd851d11f2) (w 0xd445098593103a 0x13cc27b8615048e 0x1aa4149890491f3 0x254e368823f0fd6)))) (q (q (q (w 0x1b5a4cbc3450c29 0x19724d1c6d308aa 0x13b40ff81eb0162 0x4f436288f90dba) (w 0x19c1fc81770256 0x166c28e83250646 0x1b344cb86cb1426 0x1f8c4a9824513c2)) (q (w 0x91c36c83510da2 0x1aa44d184f70c2a 0x1f8e01681768c2b 0x185630a84bd1345) (w 0xe1a191c3231201 0x1b5247cc38d0116 0x1b2230ac615115a 0x185630a87dd8fba))) (q (q (w 0xa82456c06705ad 0x7f44a7838f027a 0xf2c24384c29203 0x177e2ef88ac92a7) (w 0x1a7e125869f130d 0x7be17a81ef130d 0x207e1be881f0671 0x12dc243832506d1)) (q (w 0x2dc059867c930f 0x10c4159829e932f 0x1b443ba49a3886a 0x26961fc810c8eeb) (w 0x26ae015834d0141 0x26864d783c91341 0x7da4d7c10902e1 0xe2a4d8c1fb0112))))) (q (q (q (q (w 0x64c23b43a5874a 0x27460d5819e9367 0x89a483c09d120d 0x72446049d39112) (w 0x6a410e48c189ea 0x2302504c16113db 0x7244a64a0d840a 0x1fe63fc8228929b)) (q (w 0xad250cc08501c1 0xad61c7838d063e 0x243c08680f1028d 0x286e487804b1102) (w 0x13d410281c910fd 0x287609d89c290ff 0x277a4a6c4f51299 0x5da357c1830d5e))) (q (q (w 0x243a4efc0df01ba 0xb5c16a8259009e 0x287e0e487f884b3 0x2302510c205044d) (w 0x26c43f4a238326 0x10d44f1842e90ff 0xb5413682b493c7 0xbbc23d4a2585b2)) (q (w 0x8443e988f4944f 0x28a61e084748fa7 0x93a515c19308f1 0x11e22bdc22d0af6) (w 0x64c0dd4a2d90de 0x6be27281ae945f 0x342272c16508a1 0xe32518c0b5010e)))) (q (q (q (w 0x1654519c30d063e 0x218e43184dc946b 0x8260c6820903cd 0x13d451bc09b143d) (w 0x28ee03188449473 0x28f639c848b0e79 0xa8a506c1931419 0x13d44774a3f8562)) (q (w 0x2906137826091df 0x12f4243842d12a5 0x28543fa87390912 0x72410884c506b2) (w 0xeb4332893d0fda 0x8ec1b389cc9487 0x1cec25c82610472 0x24a416b82d51486))) (q (q (w 0x13541d687e70fca 0x1fcc0df80ff02ee 0x72404a895d0ac6 0x286448e80870fda) (w 0x24a449d82d70056 0x199449e87e70fca 0x12e447d49cd875a 0x8fc1d482b304c2)) (q (w 0x7f409e82a30472 0xb5439c8a0d126e 0x2544e687d70196 0xb5c0158a190fda) (w 0x199449e87e70fca 0x2736494893b075a 0x121c10284890fe9 0xa8c09e842d126e)))))) (q (q (q (q (q (w 0x221413083590472 0x273425b84bd0e76 0x28643f680870392 0x24f4332802b123a) (w 0x24a449d82d705aa 0x27363f383ad0fca 0x89407f85570ac5 0x72427a820510fe)) (q (w 0x261c1e087388aaf 0xc2c4208427077a 0x8a411f82b10ac6 0x5e439a82a30796) (w 0x5d409581f3027a 0x954016854d02ee 0x24dc40980b31476 0x13dc27a81c90aae))) (q (q (w 0x9f416b893d0cca 0x344054892905aa 0x1f9c1d687e5139a 0x7ce1d686cd1276) (w 0xb540f9804d10ed 0xeb449487e70fca 0x8a43c488f283e7 0xc2e27a81d506b2)) (q (w 0x24f407f8a390d99 0xeb431489450306 0x4f435587348aaf 0x28342b489371072) (w 0x72439c873d0452 0x1fb425084a70136 0x24f433284f509a6 0xeec3f787eb05b6)))) (q (q (q (w 0x47c31489450306 0x5dc0ad81890246 0x24ec2ab817503e6 0x1f9c1d687e51252) (w 0x129427487d6823f 0x119c2048489086e 0x1e1c41c88ef099a 0xd6411485670ad2)) (q (w 0x43c08f873b03aa 0x5dc0ba815b0312 0xee44a281830aae 0x18a449e81f305b6) (w 0x1a2c37d893b0fca 0x13dc27a83ad0e5e 0x14c436411f8fce 0xf0423b405180a2))) (q (q (w 0x10c4159843483e7 0x11a617184688943 0xb122abc5050ed9 0x1f9638a87590496) (w 0x128421884e503f5 0x81c47284f889cb 0x4c428785448fcf 0x34004856c8263)) (q (w 0x2433f486d8e9a 0x7f243fc6e9001a 0xb8c36b48e58176 0x17b62f682c0926f) (w 0x5cc0b88045134d 0x21fe007887e930f 0xe441cb84ef0db9 0x273609d80de934f))))) (q (q (q (q (w 0x261a521c0b703f5 0x23d2522c1fb1362 0x181e10883970c0e 0x13bc27583270961) (w 0x218e43184ca948f 0x3ba524c061119d 0x2642525c05b00c2 0x112c2184a4d842a)) (q (w 0x233c0fd4a4f826e 0xe441de4a51826a 0x295621b89a694a7 0xaf252bc0990125) (w 0xa141604a59850a 0x27c03080d094b7 0xc1c426890694bb 0x4ec05d8a5d01be))) (q (q (w 0x2ec0fd484d827a 0x286403480d094bf 0x298e474871694c3 0x18ca532c48b0ec5) (w 0x16f2533c6370916 0xae422745bd8a76 0x29a610981f68573 0x10d2535c13d1345)) (q (w 0x23ac4ef4a6d827a 0x29be030817691d7 0xfea538c4bd12a5 0x130a539c4bd078a) (w 0x13b253ac3c507f6 0x5d215cc4eb0572 0xa40ba4a778216 0xffc2324a798046)))) (q (q (q (w 0x29f63f084ee94f7 0xa1430985890581 0xa141bc4a7f875e 0x13f421c87aa9503) (w 0x2a0e14b82d48f57 0x86610c80f70435 0xe8c13082b1078d 0xf043d0896e8437)) (q (w 0x285e17a8a168f43 0x2a1637983590c81 0x2a1e36d83590c7d 0x15e220cc2770831) (w 0x182a544c63b06b2 0xabc33b460b8476 0x2d405c80dc9517 0x11e0238170951b))) (q (q (w 0x5d212cc05f04b1 0x282c23d4047808e 0x5d2505c2f51422 0x1df208ec123023a) (w 0x2862547c2390546 0x2a460fc81fb0276 0x22da2a3c5470afd 0xf6c1e648b787b6)) (q (w 0x47e196811e879b 0x6ba25ac1630969 0xb44d241af864e 0x1aae27e86aa934b) (w 0x157a2fdc00f0bf5 0x13f447a455f89f6 0x28461d68a1091eb 0x145a234c45708d1))))))) (q (q (q (q (q (q (w 0xf644fc451789f6 0x966002825893f3 0x4c2357c5050d5d 0x14043d3413181ae) (w 0x9361d8824c8f4f 0x267234dc2390d35 0x13f44a1499d89f6 0x214627f88509287)) (q (w 0x11023ddc4fd0f75 0xebc0f7444187ae 0x207e1d6881e83df 0x1a0234fc45d0d3d) (w 0xf5c252468187aa 0x10161ea8404894b 0x29fa303c5050c0d 0x114c3d54a9388b6))) (q (q (w 0x1e8622c87a08f57 0x1aca509c3ad1425 0x2c50e46b389fe 0x18261d78608943b) (w 0x177a34fc3b10d3d 0x13fc4c145df80ce 0x1f9e27f87e69307 0x285a303c1830c0d)) (q (w 0xec44db4a17875a 0xfd42418894936f 0x1341c182a2952b 0x21fe374887e952f) (w 0x1bd454cc21110a1 0x2a761d088f89537 0x255a54fc3c107d9 0xa5c5124957800a)))) (q (q (q (w 0x10f421d879c9543 0x2a9654782609547 0x13c2844aa78bbe 0x2aae02589869553) (w 0x2ab63af83ff0ee5 0x8ec11f831f1309 0x103e4df840e930b 0x21e24dfc2f5103d)) (q (w 0x82c2af4aaf80ca 0x10c425084509563 0x1d6c1ff876e88a3 0x2ace00789de8943) (w 0x24006800f0af1 0xa6c2844ab58ea2 0x122c3964ab7800a 0xa142134ab98e52))) (q (q (w 0x2af609e8a449577 0x11d20ebc1d70f39 0xffc2344abf85ea 0x15ee1ad857a9583) (w 0x1d443a6848b0ea9 0x1f64245886c9587 0x24006800f0af2 0x15c0b34ac59586)) (q (w 0x2b1e09e843080af 0x24006800f01c5 0x3c06e4ac987b6 0x18cc17187169597) (w 0x1db42458768959b 0x19c41cb8738959f 0x2b4e1fe84d295a3 0x22a603288a905b1))))) (q (q (q (q (w 0x2b5636c848b0db5 0x27ea543ca870d95 0x276a13bc41704ee 0xffc26549fb8776) (w 0x28060328a0095af 0xb4e41f83f705a5 0x31c047809100a1 0xa742ca40518192)) (q (w 0x23d42e886aa811f 0xfde41c86aa818f 0x12c22cac3591421 0x174615c8a47141e) (w 0x7dc0fe8045119d 0x283e44f87ac808b 0x291e22881630861 0x157a3e6c7cd0abd))) (q (q (w 0x134a306c4fb0c1a 0x6f20d7c1af076e 0x241431e4ad98326 0x18f6456863c95b7) (w 0x10e410881831009 0xa5c326864f0c2e 0x195431c84f50722 0x250a402cadb0742)) (q (w 0x12ec49e49438306 0x2a6431c4adb900a 0x12fc328848b110e 0x2b6c56ec6530c7e) (w 0x2b6e1c88805127a 0x18f23fcc4f50ff1 0x2b6c32a87e104a2 0x18f63248805127a)))) (q (q (q (w 0x13d410881831331 0xee431e480589ee 0x191425d8adc8c7b 0x249c1d883a10caa) (w 0x18f61c8863d0c86 0x1924006800f0c75 0x13b24ccc6490012 0x242d4495992b2)) (q (w 0x2b6e3a2800f001a 0x37a56ec1351361 0x1a1256fc00f0012 0x1c3c007800d0012) (w 0x2b8e083817095c3 0x5c24dbc459136d 0x15a572c0ff0256 0x64c37640578292))) (q (q (w 0x940a381728293 0x116c52c4ae7800a 0x1b5452d86c894b3 0x2ba6006801094b7) (w 0x3400780090ac1 0x3c4364aeb8e82 0x2bb627e896e90db 0x79c0f4803d0265)) (q (w 0x28ae17a8a2a95df 0xb0412582850ead 0x13fc3e84af18586 0x140c3b547d18b56) (w 0x72c46a4af38a0a 0x92c22e82c291ab 0x1ed63da837895eb 0x138257bc10702e9)))))) (q (q (q (q (q (w 0xa7421a4af989fe 0x2bbc072810495f7 0x2b640c98a2f0032 0x412072c79b0fe6) (w 0x4ec0224aef8032 0x1ca455c89b2808b 0xdb418a88e69367 0x239e1e48722862b)) (q (w 0x1a4a57ec8c90845 0xc241c7469388a6 0x22a60c488a895ff 0x114c21c8afd15d9) (w 0xfbe1f784f89603 0x11ea581c0650f8d 0x15140724b0585f2 0x39601e850f0a7e))) (q (q (w 0x276c13a82991605 0x1c8434d824504de 0x276e0c186268a8b 0x15141de83910fa2) (w 0xb4418483010fd6 0x10e41ff88630912 0x13fc390872b0e4e 0xb46391841b040e)) (q (w 0x4ac0bb88d31349 0x1c9a2a2c93903d6 0x1f4625e872308aa 0x202a431c4b7100d) (w 0x7a404a8b038152 0x64c3f9879b15b2 0x81c27f8867160f 0x2c2e0e486449613)))) (q (q (q (w 0x1b2c39488351612 0x1d400c80e49613 0x2b6451781e903ce 0x8942b187f30f36) (w 0x12e440340e58326 0x1b2c34386f901ca 0x2c361f1820709fe 0x6408285bd0819)) (q (w 0x2b64517811104d6 0x153c2d584cb099a 0x103627f85650be2 0x1f443948b0d1611) (w 0x79c20f89b28b7b 0x72c206855910de 0x217c28a83350326 0x114c22c8723097a))) (q (q (w 0x81c26a86cb0b7a 0x22b45418544881b 0x60c3dd441f80ce 0xb6c313872707fe) (w 0x8942b1879b083e 0x107e391820709fe 0x243c002802d0bbd 0x7ac095854582ee)) (q (w 0x1e6c16885bd9272 0x1c9425b8067040e 0x219c2358795083e 0x1b8c206820709fe) (w 0x107e0c1846885a3 0x20e439383ff0c4e 0x81c27f82250ad2 0xb4438487230dc6))))) (q (q (q (q (w 0x12f4431846b0f2a 0x11a626a8a4685a3 0x1c943c283c1144d 0x1eec23481708f77) (w 0x2a409580d100b6 0x79c494809501fe 0x2c1c56c8a2f03d2 0x1fcc3cd88490f26)) (q (w 0x81c27f82250ac6 0x1c8c36587290326 0x1b2c3718b0b112a 0x79c0ee89b288d3) (w 0x15943cd88491012 0x1be407282250ac6 0x64c10384ff0d0e 0x72c26a83350e52))) (q (q (w 0xb4423483e30a2a 0x39637186cb081a 0x1e4c49480670b79 0x1c8c39284590f36) (w 0xb4609f843483bb 0x1c9a206c2e90d35 0x544099446988ae 0x1e141c8841b09c2)) (q (w 0x16c3e3808d0716 0x344405854300c2 0x6f400c80950006 0x198c49c80ab0376) (w 0x2a40c586870df2 0x20240f481e7007a 0x158c2b287f30f36 0x1b2c32281c9044a)))) (q (q (q (w 0x81c27f80e50316 0x115439140ab8dc6 0x16f63f583bc81cb 0x114c22a88e70e49) (w 0xc5e18b849c8d37 0x79a24ec53b0a15 0x12244eb47bb95ca 0x622433c94b0716)) (q (w 0x239e0b0821701e6 0x1cac21b8a7b0e4d 0x13b42778723093e 0x127e0bc84bd0fa2) (w 0x236405488671271 0x239c24f87290326 0x21243cd80ab0e5a 0x8842b488390ac6))) (q (q (w 0x81432286cb0392 0x127e0bc86e30cc6 0x127c433c5050e4d 0x10dc45384ca893f) (w 0x1caa453ca7b07fe 0x189c0c188a7096e 0x12f439187d10e4e 0x159c3c380ab0e5a)) (q (w 0x72411285691072 0x198c10286cb0c8a 0x1eec51747d18dc6 0x1e6c3e887290326) (w 0x72411285630fe6 0x198c10286cb0c8a 0x85a24fc49f0dc6 0x219c24f47bb82ba)))))))) (q (q (q (q (q (q (q (w 0x4042038118893f 0xe29880030066 0x150c099841b03b9 0x1c8c39588070006) (w 0xe40a784bd096e 0x324394818d0322 0x14ac46c81eb03d2 0x158c2b285670f36)) (q (w 0xe8449c86271442 0x1a1c38f86f902f2 0xe44055872d0d96 0x1b8c3318205093e) (w 0x24a441a87928007 0x1ca409584bd101a 0x158c3cd88d903d6 0x201c1d08939044a))) (q (q (w 0x127c055872d0d96 0xc3718663040a 0x1e6c46c85dc8007 0x1c9c0c182270ac6) (w 0x24e43138663040a 0x1b2c37180030742 0xe24f80ab0e5a 0xce2b1879b11b1)) (q (w 0x2b5a001c8670005 0x99c20840ab8a02 0x1ac20c6c3ed07e2 0xc5c23d40038006) (w 0x17ac1e1819188ee 0x77628585130a6a 0x10d444f804b1449 0x101e1e0847a862f)))) (q (q (q (w 0x132c26783190935 0x127e4ca84468823 0x256a154c2a9088d 0xfdc2b444478642) (w 0x19c4245867487ef 0x1ecc41b87568a63 0x1d8c22d87168a87 0x1f4617a84788f67)) (q (w 0x7e40fe815d0439 0x229e0328174906b 0x239e1168231067d 0x8a249cc06514ed) (w 0x234a4cac1c702fe 0x84433049b380be 0x289e032817693af 0x29de22d84530e29))) (q (q (w 0x16e644385b90c7d 0x21b256fc00d15bd 0x8443b6486d8e9a 0xf542644ae58cde) (w 0x2a416544c987b2 0x240078ae88597 0x2c1e102861895d3 0x16924fcc26913f1)) (q (w 0x10e438a45a58326 0x72c38c4b098e26 0x1dd40e58ab4961b 0x240078570961f) (w 0x56c56f400f801a 0x105e07984169623 0x1bac3778ad70de5 0x3e3a4800e95af))))) (q (q (q (q (w 0x192a589c24b0eb1 0x18ac5744b1587fe 0x2c5e584871a95d3 0x2c6638d8b0909c1) (w 0x2b2a55bc89f156d 0x1e92565c00d0012 0x11342234b1b87fe 0x111e27684ef0962)) (q (w 0x2992226c29713c5 0x37c21a4a658872 0x2a5e1588a96963b 0x296257ac3b115e9) (w 0x141420f4a59875e 0x29ee2808a7a883f 0x103a2f9c3a70be5 0xc744c2440f87aa))) (q (q (w 0x110e1eb8442930b 0x127a18ac2310629 0xeb4578449f87ae 0x164622a859095e3) (w 0x2a0253dc45514f5 0x128c2f94a81875e 0xeb61d68a0a8be7 0x1a4a281c50311a9)) (q (w 0x12451a469389fa 0xc7c11f85cc91ab 0x24522e6c785061a 0x193c3b58727159e) (w 0x57e0af8ade9417 0xef246ac00b11a9 0x27a43054b1f8742 0x252c45f84b1077a)))) (q (q (q (w 0x2a1437144b18742 0x22fe12587328dc7 0x1be2590c2e315e9 0xd6432648e791ce) (w 0x2c43994b238e4a 0x117438a4b258cd6 0x192a3bbc7770eb2 0x2c6a593c72306b2)) (q (w 0xb9c17b4b1b88aa 0x5ac16a4b2985ca 0x2ac61cb8ab09657 0x1baa596c45b0e21) (w 0x79a597c6ef08aa 0x2440d24b318256 0x1dac22a875c8123 0x2cce06f8450834b))) (q (q (w 0x10cc16a8163107d 0x4fc14d805f02e6 0x15c422a85608867 0x1a543808440966b) (w 0x2ce614b88f8966f 0x2bea59dc0b30ae5 0x37c0fe4afb827e 0x2dc2bc4b3d81c2)) (q (w 0x13c4f74b3f8166 0x101e17a840693df 0x28d6005829d1469 0x1d5a4a4c1ab1291) (w 0x11743894b2d965a 0x85a596cb2d08b2 0xa444864b41835a 0x26164c2830c9687)))))) (q (q (q (q (q (w 0x19525a2c8891441 0x12c25a3c7730616 0x97444a44b1842e 0x1414b889d13c6) (w 0x25e40f8894a9693 0x28525a5c297086a 0x20b450a4b4d8422 0x133a5a7c6bf0d86)) (q (w 0x16d43c383eb0af6 0xb9417385630ace 0xffc0c1899b0f1e 0xb9e0ea84f709ea) (w 0xfae39983af0e21 0x15ee39b83af0e29 0x28f25a8c3af0c51 0x79a51eca63075e))) (q (q (w 0x2a6c32f4b538f86 0x2d5609d81fc9537 0x2d5e54d882310a1 0x13d41ff81d51335) (w 0x1f841de4b5989ee 0x1e3c583862096b7 0x28cc1c74b07844a 0x3dc0b284469467)) (q (w 0x256c17d88fb089e 0x7545ab44478742 0x132c0c18a66889f 0xffc27a81d516b2) (w 0x2b0c21c878c96af 0x13dc27a87450eaa 0x2d4501478d87fe 0x14e605c85389407)))) (q (q (q (w 0x2d7611f82b3138d 0x190a5afc30b0c85 0xec438c4b618762 0x1c625b2c72b16c7) (w 0x2d7e1d8871116be 0x1d7c3ad88291429 0x2c1e27a8b0696cf 0x7f45b4c48b089d)) (q (w 0x15e43ec856d01be 0x8443fa4b6b81c2 0x1984245888a96db 0x1c5c38d87190c86) (w 0x2d8a445c0030762 0x222e445800306b2 0x97a5b0c00316c2 0xebc3724b6384e2))) (q (q (w 0xebc38d46e58dc2 0x259c1c44b6f8e7a 0x1744fe43898532 0x15f407e803e93fb) (w 0xe6c59485410b62 0x202441c8b190d56 0x15a420484951082 0x1ef43fa85630aca)) (q (w 0x8440c1878f142a 0x198449981d506b2 0xdac27b84f50c86 0x1bdc38689351252) (w 0xec438d8b091262 0xebc1718628807f 0x15065a8862481fb 0x15f633083af0cc9))))) (q (q (q (q (w 0xd8c48582b7125d 0x189627a8a048b63 0x213e27a884f09b9 0x111a4c6c98d12b5) (w 0x2362223c8fb12f6 0xd0c4e7455b8ab6 0x25ee25d890b125e 0x15ac3c388af0995)) (q (w 0x174e27a85d90ba6 0x10c4457c1f109dd 0x2c26148890a940b 0x1e363a0878d0e91) (w 0x1b5c31f8b590da5 0x2d460c1899a9633 0x242a569c1c315a5 0x1d441224b718526))) (q (q (w 0x2dd61b1836116e7 0x1d72432c4f510c9 0x2d343af4b6796ce 0x1aba5a6c75b0cd6) (w 0x1b5430f86c505c6 0x2dde36b86dd0d92 0x2de65678ae50fe9 0x2de44798789160d)) (q (w 0x19cc45886f28f13 0x2d9c3c48b7b8ede 0x2a405d8b77110e 0x60c1718b5896cf) (w 0x1b4c30f863f16fb 0x2dfe36b86c90db6 0x1da433788b10ddd 0x19ac45886ea9703)))) (q (q (q (w 0x28f45b64b838eb6 0x22c43704b8596de 0x60008a56970f 0x15a417181830fe1) (w 0x1fd41128a6314ce 0x2d323f8c4f709ea 0xc142ea4a578f12 0xd7c3fd84ad1216)) (q (w 0x9044bd8b66895b 0x130425f835112b6 0x295a4adc3430716 0x12b42ea8b7506a2) (w 0xd7c1c580bb12b6 0x16e41a184c1097e 0xffc0c187bc8687 0x2e14497857b086e))) (q (q (w 0x248c1f5857d0a82 0x12fc26085b90686 0xd0e1a884f709ea 0x1d545618b6d0cd1) (w 0x1c4c1d787348bab 0xd0e1db83428f7b 0x8443fa8a650fe1 0x119c2478aa292b7)) (q (w 0x102c20484cd091a 0x15a44cd87871072 0x60c3c782e30ace 0x1c1c3a986370e36) (w 0x256c3b887670d4a 0x123627b84f516f2 0x10e41e1807f0ec5 0x152442785350b1a))))))) (q (q (q (q (q (q (w 0xf561ea84c707fe 0x29942458acd08c5 0x295e27b84f50996 0xfda1eac70107a9) (w 0x19b40c1878f05c6 0x19bc33a86610c32 0x2d9e1a183bc9547 0x2db61088ac310a1)) (q (w 0x9143aa8669097e 0x2d9c1c8839f073a 0x1fec5ad439d8b72 0xe761a1839d0742) (w 0x131c531841f14cd 0x2423f8c7f1109e 0x1ce42208b89831e 0xe5c20586fb0d16))) (q (q (w 0x137c265835b06ba 0x84427a8a3d170a 0x159c3c385651012 0x2dbc49281cb12ba) (w 0x12fc51e88509717 0x2d9c1c8857d0422 0x248c0e58b5b16de 0xd0c1ce8925123e)) (q (w 0x24a448986788687 0xc2a1cec3431256 0x190c499830b8306 0xfe1d88935007e) (w 0xc49a818316bd 0x12f4499838b0176 0x24ac489839d0602 0x1c6a33cc3431252)))) (q (q (q (w 0x8fc22f491f8762 0x24a448983bd073a 0x19821cec3431256 0xec438b86c9170e) (w 0x2a405d85b90006 0x24a41de831d0716 0x2d9e1ac864288bf 0xe744e4845f0489)) (q (w 0x24ac49489130cf2 0x19c48743438686 0x117e2dc895c873b 0x2b3c3b186070e71) (w 0x19e6298848b14ce 0x19ac21c83ff10c9 0x21441088ae50cda 0x40c1f646798cf2))) (q (q (w 0xf042b182e70b6a 0x1db43af878f155a 0x1d4c36e87670c6e 0x18f426086790ee2) (w 0xcb415d84f70722 0x1e4431943ed8b72 0x1e3c13e862f0c6e 0x17e45a7856b120a)) (q (w 0x13045a68b7911e6 0x16e41f683bd06a2 0x1daa1f6c4bf0686 0x19cc31a88870c0e) (w 0x1d943b986db0e76 0x241435e43ed87da 0x1e44159892e8f23 0x1e1c47986b88f23))))) (q (q (q (q (w 0x13d447882290ace 0x202c0598a1a90cb 0x96412d834713be 0x1b0212cc067115a) (w 0x16e43c8825910ca 0x2d6c1a8890b0982 0xfb425f83430fc2 0x40c04c8a1e84b3)) (q (w 0x1924315818305ce 0xf0436883d109ea 0x1d041a3c74905cf 0x1d443a2874d1372) (w 0xaec25f82590482 0x19e212cc343065a 0x19bc3b68737072e 0x18dc54c861887db))) (q (q (w 0x27c1a7479194ce 0x208c37a486584b6 0x40c29884a500a2 0x1de42658a7b07a6) (w 0x20e42c888310ef6 0x15a42da852b0f0e 0xd742b185650ace 0x1e2458383ff0306)) (q (w 0x13dc27a8b831702 0x2b5422747898f22 0x2b7c08787890dba 0x86405480890362) (w 0xd3409b813d01a2 0x22b448789df048e 0x16e40ed89fd00ce 0x91419483270d46)))) (q (q (q (w 0x267c48882b110ca 0xef431e839109ea 0x96425f84c1112a 0x1bca044c34316b6) (w 0x34405480b30d66 0x15e404e834f059a 0x10c4488812b10ca 0x10dc3b58183133e)) (q (w 0x8442b2880909c2 0x1dcc31a867308be 0x27f427a8b5b0112 0x130444a83bd0722) (w 0x22612c84bf0686 0x10c410b813d0d6d 0x90c1ef83ab09d6 0x3ec1f080f90482))) (q (q (w 0xef426088950112 0xb3a044c259097e 0x4de1a18b71068a 0x17e42b5878f0c55) (w 0x13040e7874111e6 0x1d443688649001e 0x4dc07d80f501f2 0x22612c808906a2)) (q (w 0x2db209bc0ed1665 0x19a43688755110e 0xef41c88913097e 0x175a0d8c089163e) (w 0x2241a18b090646 0xd1c3a242198362 0x13043a0832d0576 0xedc3a685d5095a)))))) (q (q (q (q (q (w 0x1b4432484bf039e 0x6c41a882190ea2 0x462044c0890686 0xd7422080350202) (w 0x251447983ff0306 0x125427084bd0a9a 0x20243c38ab9092e 0x8442b2856710a2)) (q (w 0x189c5ad872d08be 0x1a1c37c86630e56 0x13d408f87ed0fde 0x18f42dc83910112) (w 0x12f41d14035877a 0x17540c5848706fe 0x26c1ac82111182 0x1d4436887550cd2))) (q (q (w 0x244c1ed83e10e42 0x16e431e8035163e 0xd60448343077a 0x159c3c388f31289) (w 0x201c331845f0233 0x47c395803506a2 0x12f43eb80890a9a 0x46411241b18112)) (q (w 0x201c25184ed03fe 0x15340d887e106d2 0xd41a884f5097a 0x22408f872b0fde) (w 0x201c28b86628233 0x1743e341b18e56 0x24ea10cc2d5004e 0xd440d84259920a)))) (q (q (q (w 0x464394871d006a 0x21da0d8c089023e 0xf1c15182cd12ce 0x14fc08287b88647) (w 0xb94594818b0002 0x2cc0c1846703fa 0x27f4215891d128a 0xf8c51d82590646)) (q (w 0x1a1c1a184f70986 0x8fc49e871f0df2 0x198c49784370626 0x143408781190c4e) (w 0x158c3f982150426 0x159c2b488390a4a 0xc9427681ff044a 0x1f84403800306d2))) (q (q (w 0x1fb43f781b10fae 0x22408f872b09ea 0x1a8a000c03506a2 0x12f4130802d11ae) (w 0xe2c05d80cd05ae 0x44f0823f09ea 0x2241b4831d0686 0x228443f410f806a)) (q (w 0x3ac3ec80ef0176 0x15b433e80ed0f8e 0x16e451d8a030716 0x2241b4831d0712) (w 0xd0c489810f006a 0x43c04484c30002 0x1bca08cc0011226 0x19cc04d8a0d111a))))) (q (q (q (q (w 0x1cac36d876f0ca6 0xda418e810f0232 0x401a80891226 0x278419284d6821f) (w 0x43c1d08369047e 0x401a80890686 0x22412183688003 0x1ce2000c001006a)) (q (w 0x3a201ac717075e 0x1ef41e0843d13ea 0x123c21b8b290c1e 0x132c53d870d06b6) (w 0x3f43bd877911e6 0x2d642da87871072 0xffc2b185670ad2 0xd42bd878f0306))) (q (q (w 0x13041f583cd097e 0x13dc27a89270a82 0x248c2dc89250472 0x141a044c0011252) (w 0x564057806d0062 0xecc222837b0cb6 0x2ca411b85490b92 0x1de4172835b07ae)) (q (w 0x2d644798a7b0ef6 0x106c27b86bd07fe 0x1e1c2b185b50faa 0x15a429088390ace) (w 0x187436084f50452 0xc3c03988f10d72 0xd3c26a84bf05de 0x16406785b913aa)))) (q (w 0xe4431e84c104fa 0x22b41e382cf05ae 0x8e41b08251077a 0xaec08f82630476) (w 0x18c0010112 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,136353402126431),(1,14362820694),(4,1026919682631073927),(6,1026919682631073931),(7,98967590600816),(8,80273610948624),(19,114363102478471),(24,1117012568785420383),(25,11843327642267988451354),(26,1089990970416447583),(27,16617053857904989653505839888341221385),(31,76170960675831712152543319),(34,842270998598623371),(35,96768768655499),(40,3166841946425577600608726120151796729356886022),(43,4787228084062333391904306187575434),(63,916177787583101432530488442964),(68,1117012568315641951),(71,1058466323049701515),(72,1032477053826637493076628840473),(73,3122240455364105195389349438561857214248787978),(85,13872496542763753201720),(99,37783101309053563100954672),(105,80273610948643),(110,91819019944070),(111,94018043199622),(112,98416089710726),(113,124804368777350),(114,1035945569623597142),(116,14905419600110310195234),(117,92918531571846),(118,95117554827398),(119,99515601338502),(130,1324114368224616454),(134,126455112851590),(137,59822521210098784988871188381136650310),(142,128104850071694),(143,14630510679),(152,19949416044135956002979846),(153,1342130966025822218),(155,9298217483316659044486),(156,9298217483320551882939),(161,837765199746654346),(162,1053937981860438154),(163,1053944578930204810),(164,8633913959255793655859),(175,1067478468093370536),(194,1450158),(195,941366134929834134),(198,7302553858654636839461814853238822),(200,921139219441970303187357696050),(203,2312442300355490579888528234397714),(205,1094477525197996179),(206,1425502),(207,133052988022930),(210,136354877866095),(215,9187568547375361794232),(218,2332704912893443004169322554957846),(235,164713282643592123120496281013406914592793),(237,2031801),(238,4125806661722910743014263376384913609589063714),(246,38689684934735153613586458),(247,284757342233196325944452268058),(249,13651113095330943262770),(260,11585118260682304167978),(268,7896143326083191816278),(269,4746653366473757432139193024839814),(294,846851936235817990384456908807),(295,12027664488512367419398),(300,8043744300820724269151),(314,8412692695292820635790),(315,1049465170907709608),(319,2028466290842674116885172300431366),(326,12175256455500821782538),(327,12175328513094859710474),(330,1139539913509396685),(338,1139547610761887961),(340,13429788193594314154028),(346,8412701700842472407194),(348,1139544861848338604),(357,102815746121755),(360,1058470170803429515),(361,5111754073522684053995493568864398),(371,4644971415486526349133484617547854),(376,109412615340170),(379,14942313105852063088706),(380,12470404365078758055954),(389,36574175471426185153683473),(394,247616723276773655335487995922),(395,71032804635591001771688075),(401,70730204191756627444596939),(407,299616552599009877521965965362),(410,1135024761694109782),(416,1139544312226742453),(462,1035941725494132870),(465,8486466158589753508040),(466,9335079442422691332250),(470,34760233285634986286137366),(481,194620672491619),(482,16242262243),(483,8634058125577939419334),(485,15705358563),(486,1859799),(487,136355885326525),(490,152221325455680640922420853400898023092285180266398879889012260920),(499,75264303267663686628139208),(501,1035947774887903327),(502,5111766453829882002468718351474744),(503,38689684934735703973380122),(507,11843372707404541722672),(514,2454431560583041301546289728946210),(515,111829881547431942942285874),(518,1035948325181448397),(519,297137347494716228791800496162),(520,7627107077052457967525339045756980),(522,136355080093864),(523,128108541313205),(524,136355079921832),(526,3449203),(527,1657386792259280913),(537,1135036312606597259),(544,2535581007851665260734022372622370),(545,277331515939597768003812868140),(546,13429788191944845393964),(547,42041866003513379386973345569864057038),(550,71032730817082911062605962),(551,76169189387533539619864601),(552,1135036313881641130),(559,175938504466461),(564,117655193960527),(582,5111766453828996121889721175965725),(588,13724918087124272185396),(589,13724936101522781667380),(590,10884029392041627942946),(591,307042983687456028022492430370),(592,9150675058121249792105),(594,2535600817311215543840439949131810),(596,1139547609687875765),(599,1135043461982863540),(600,626472622208501124104650653868),(601,14295613568),(602,130307833077937),(612,1693423836756484184),(619,1139544861848600780),(626,9298217483319410770074),(636,237503102435422),(641,544996034360041520),(643,14351864145614343323654),(644,8486466158039661658246),(645,14315123789751604543522),(646,963869287847886934),(647,14942159955973048975366),(648,15089733908562725388294),(649,15089887040847405711394),(650,8053899350),(652,3023169),(653,2842939),(654,3547451),(655,599215570792424406593122467862),(656,3481873),(657,3547409),(659,3547417),(661,3416349),(662,3547421),(663,14499591230488700059682),(664,1135040155125456924),(665,14794739135668052885538),(666,3187043),(667,3187015),(668,120960977592459),(669,3186983),(672,119860592631824),(673,15705358447),(674,70730646931628243079741582),(675,2711851),(676,14315123807345938333762),(677,80273610948675),(678,1035947775424774239),(680,3449143),(682,3547447),(683,16912490620),(684,3416379),(685,13688002049638943612954),(686,981864992377716826),(687,14020088512500852293692),(688,1035908187906162790),(693,3547457),(694,1089951383434608754),(695,1950197188794515512),(696,80273610948720),(697,80273610948636),(698,104575551798932480008347677),(699,15052993570294320398402),(700,1116972981198831736),(701,119860592771167),(702,119860592631836),(704,3383631),(707,3514715),(708,3514703),(710,3187027),(712,13208413754460270772294),(714,103367622207080622914215958),(716,1139547611231781084),(718,136903963369680),(719,116009685147786),(720,1062978718233125003),(722,316947410733078338533331492890),(724,1053922586415644778),(725,1441220604195176496),(726,78622665596982),(727,13577587331113430081616),(728,76473487341698646607061201),(731,3449191),(732,2031673),(733,71032878431571747421151432),(734,1026941675816779983),(736,316945899502075411638908321848),(737,3416427),(738,2231330005192241800838497230733354),(742,599233709255209296722970951818),(744,76473708765685620539818156),(745,111532741902809283854852152),(749,1117021357562339383),(750,16711041110),(751,8634058125027579388042),(758,104878373558647647747260430),(761,1139544312092729548),(762,11585118278274758623261),(765,1026919683100868776),(766,1441222253462618141),(768,1058448728716075162),(769,190773858254942),(770,7651328086),(771,37783101309053011734274065),(772,4722848418613416312911),(773,14295900366),(774,37783396492997436017180732),(776,1058466323251216591),(777,235304079179870),(778,14563532854),(781,8633918497494601515146),(786,34760122465543010581405718),(797,80273610948632),(798,14831837208),(812,1053958323832209555),(827,599233709292125307270466224332),(828,41875590789774393364241760081593204792),(830,80273610948662),(831,837749804301860922),(832,2535600816102142132265419658395682),(834,927821796849270862),(836,16980418748),(838,3121499),(841,4612194984015461744688),(843,38689795687284129957118000),(845,8966140054593583571030),(847,284757342233196325944452268046),(849,112163609231488),(851,1135006073687965820),(853,13577366650333239574576),(855,4612194984014522048529),(857,562982392235900954),(858,120410617757883),(861,102816485294234),(881,1117010367815032890),(882,981897980947456058),(954,98967590600758),(955,15436726383),(958,113813011112078),(959,1135002771730112627),(960,15436464239),(961,2941249),(962,8634062630277010899082),(963,3449209),(965,139104597410005),(966,41875712504040265271840234922937352272),(967,1441214009541328913),(968,9298248950786065629200),(969,227057741971550),(970,8053997654),(971,38690090862212007525548088),(972,963854992451682438),(973,3383611),(974,2028448957264014187371642338213922),(975,3481959),(976,38689869460746878073749542),(977,1058463572726997078),(978,38690090835187111226441784),(979,4464634545523806421080),(980,1058466873409683663),(981,4612194984016132948048),(982,1058448728514674830),(983,38689684934733504681754646),(984,7516692539),(985,1089999766509469807),(986,232760536037143348928926007322),(987,1094477525801844870),(988,1396182408629731366),(989,103916332548267),(991,309521583996834513706558095408),(992,139104596893867),(993,2629947),(994,914289004512919580),(995,963850593868234838),(996,9597206582),(997,1134987380043858044),(998,13688047119174080364604),(999,3481935),(1000,13651113095329869389874),(1001,38690238422652148917862429),(1002,3383643),(1003,1135026967227105375),(1004,1134987379708313724),(1005,1026942225773895887),(1006,13825335350),(1007,230906032668766),(1008,139103523545288),(1009,896312544523829383),(1010,6774894322301541472798390859939854),(1011,4612181466067404996650),(1012,968387732895359118),(1013,125358554357967),(1014,119861129502774),(1015,125908712865887),(1016,500937519698341836231370195319592206172216),(1017,3383607),(1018,544999332492312632),(1019,2629943),(1020,3505133605823738855446),(1021,16980418780),(1022,3449175),(1023,3383639),(1024,3088727),(1025,113809789468811),(1026,37783101295544413486030865),(1027,136353803845689),(1028,3416445),(1029,113811198787734),(1030,113811266068650),(1031,120960977100942),(1032,120409073827982),(1033,102814740168794),(1034,1058448728581857446),(1035,96217603424395),(1036,102816082477195),(1037,1062978718233223343),(1038,3416411),(1039,27506309415048039130251290),(1040,8929260079443331440723),(1041,16911933499),(1042,576521231751675952),(1043,563010432869466141),(1044,126456320278589),(1045,133053390143549),(1046,16912859197),(1047,138554169442365),(1048,108203325476542386792874022),(1049,1414215499172503594),(1050,1135009922515615898),(1051,15704383591),(1052,3481969),(1053,15704899695),(1054,1139539913106604205),(1055,138554371612844),(1056,3383659),(1057,120960977551547),(1058,1040445877024571527),(1059,8634058125027579117706),(1060,3383667),(1061,3039553),(1062,986406528444915883),(1063,4612208495364166615096),(1064,563013731270230072),(1065,1058449279075868826),(1066,4612231017759880208409),(1067,103366643761203),(1068,968387732895285383),(1069,7651115024),(1070,14429339750),(1071,7651246166),(1072,102816753819802),(1073,133605024776249),(1074,972895731106570375),(1075,14362353750),(1076,3505147117172510924826),(1077,2028448957264014187361744988487686),(1078,1089970077414260850),(1079,3416435),(1080,70730241089747271422206090),(1081,7651115062),(1082,14362534027),(1084,936862532081139847),(1085,120410886234251),(1086,13651153631026661179442),(1088,8633913992245169733770),(1089,529894860258115899551851675703),(1090,1035924132972388494),(1091,16643465271),(1092,1445688469694529562),(1093,623996742129835780815851347993),(1094,120960977617083),(1095,986403778591932555),(1096,11585073224686030372890),(1097,113257751429198),(1098,16242229475),(1099,3121467),(1100,129207784136843),(1101,129207783759915),(1102,1058466322848465038),(1103,129207784038539),(1104,309521584070567438007828676663),(1105,1441222257623359536),(1106,113643749955255696299327544),(1107,932341891634348167),(1108,7637861869859294740615),(1109,1058448728581857422),(1110,114363102445743),(1111,9335115471767922368667),(1112,34760122461037761619271706),(1113,16710811702),(1114,13651108582383788974135),(1115,2040035),(1116,1053937981860438159),(1117,995415928602255502),(1118,986406529451647123),(1119,8486484108109022879815),(1120,3505151620222382448662),(1121,7969930299079226622057),(1122,139102985822317),(1123,990912328639144083),(1124,3481963),(1125,139104060407989),(1126,130303873360014),(1127,103915594293390),(1128,1139531663749259406),(1129,96218677321870),(1130,73148092724462484783751307),(1131,8633913992245169840270),(1132,11585073225236054728730),(1133,76473745623141674552754376),(1134,986406529451376782),(1135,1103514963975757970),(1136,65977879126102),(1137,932356186829086859),(1138,120409074057386),(1139,1540348726613663766),(1140,9298086821201158496334),(1141,932341339932147846),(1142,986402131404865678),(1143,113643491624267574021652505),(1144,1425457),(1145,113643491664804369251631160),(1146,14020088508102268911676),(1147,102816283836459),(1148,120960977551507),(1149,9335169527061367455956),(1150,113810661916807),(1151,1040440927074992270),(1152,542281213413427157804422217866),(1153,1026942225639629000),(1154,114363102478511),(1155,120410952851598),(1156,12148154536),(1157,125358889951436),(1158,136904500256972),(1159,1035924132972314758),(1161,125359158419656),(1162,113643749955257344492765209),(1163,129204361674891),(1164,1058466323049431179),(1165,113813011087535),(1167,1135020364117303383),(1168,124524082295756912920756272),(1169,1117012568180719711),(1170,119860592631862),(1171,119860592631832),(1172,119861130412127),(1173,125908444364895),(1174,117661570023519),(1175,9335169527061367455961),(1176,1053959974374162527),(1177,117661569376272),(1178,117661569515615),(1179,44535522967569),(1180,1040445325188653191),(1181,119861130149983),(1182,119861129502744),(1183,8671005638774582501510),(1184,2744641),(1185,37783101309055213106339857),(1186,119861129642079),(1187,1058466322915647686),(1188,139102986346675),(1189,139104597270716),(1190,3505129099475332309014),(1191,120410617782426),(1192,133056142303399),(1193,74962403881183750097879218),(1194,38689684934753298307235866),(1195,119859250946183),(1196,139104597278893),(1197,343044839749772381210309884313701099962397),(1198,175930249510941),(1199,120409141239986),(1200,61484137322088339470216040594304098331),(1201,13356005721448725102666),(1202,145657470096019569166547312004427082432546),(1204,15237573616967099367498),(1205,1139539913106481325),(1206,1139539913509298381),(1207,233105055924318),(1208,95663350538263),(1209,76473745632148873740386504),(1210,228707009413214),(1211,38690238436164598141534300),(1212,9298217483321558556876),(1213,76473487341698646741295319),(1214,3514711),(1215,139104530301141),(1216,316949224121807775320232050713),(1217,563010432869556272),(1218,1089988771729490066),(1219,792729753094414482),(1220,120960977158227),(1221,120960976576539),(1222,8634067138824709480654),(1223,1094495120135938191),(1224,1089974476467503274),(1225,76171255918323485374070991),(1226,1441222253194059793),(1227,102814740168758),(1228,98967590600728),(1229,38689795687281930933829680),(1230,4612231017210325631005),(1232,9298253517067185127626),(1233,8670987648019868237962),(1234,13356040359),(1235,8707709930654252056605),(1236,1950162551090642992),(1237,13355901074),(1238,13318846477486608433158),(1239,1040428282691272873),(1240,103366643761299),(1241,932341341543014539),(1242,2974039),(1243,284758853980834210783664201807),(1245,1058466873409495179),(1246,13355938164155175641165),(1247,34759975017706604842237978),(1248,133053592002706),(1249,1089973925570625682),(1250,226507985715248),(1251,8929215044004330766538),(1252,1090000317138518221),(1253,136128400889713847613745612530154444308486),(1254,842269349062525062),(1255,130306826453197),(1256,134706416214162),(1257,4722636731286102032410),(1258,138553297944777),(1259,113258086907965),(1260,262473513392650549699564290058),(1261,117655328178225),(1262,1441222257891827768),(1263,788210208669253766),(1265,8670987639222433071242),(1266,38689906390267671071146066),(1267,10067492891),(1268,1103511116020621519),(1269,846779544618852499),(1270,138551150141612),(1271,114363102224523),(1272,1040445877025063113),(1273,15089945614031377539106),(1275,93696068076206599713513494),(1276,2434178864865653283477311055216692),(1277,1035947225669820618),(1278,129206576603275),(1279,13356212885382316703818),(1280,1040445326933483655),(1281,120960977641619),(1282,76473266012298258220015771),(1283,109411845440759197577207819),(1284,138551150141617),(1285,931007081019916737688244191288),(1286,34760122461037210118594582),(1287,8670987630975357599883),(1288,12618090910408166268950),(1289,12618090910408166268998),(1290,4612231017210124402744),(1291,34760011924705551143452694),(1292,98416425255046),(1294,1089973925906169995),(1295,4722614207239979999254),(1296,1441222253462552605),(1297,34760122465543010514051094),(1298,8412701699742960402574),(1299,932341341542989959),(1300,13651113095330943262802),(1301,111829918476942290041921591),(1302,1878064824006098994),(1303,11437499272096421175334),(1304,120410684416142),(1305,8929210537655118545042),(1306,73148683042805687247913099),(1307,4722758326277017747481),(1308,3505273217412187340825),(1309,127007553347719),(1310,76171255841751290015031391),(1311,1053963823470960778),(1312,1035947225669755014),(1313,103366643761291),(1314,846779546095444138),(1315,1135036313881682090),(1316,103915594293383),(1317,99517547561103),(1318,9335142475223274987690),(1319,1139539913509036205),(1320,842269349196808334),(1321,14497218653),(1322,6936466715207572832285),(1323,511845829245820097465450726435554071404600),(1324,12322906976431257542726),(1325,6774904225821781896805051439431694),(1326,118209245298823),(1327,120409141239978),(1328,7600864798369482096774),(1329,9298248997517256466510),(1330,73148645725928042867335277),(1332,1139513522210095274),(1333,71032730812578761746538634),(1334,1058470170803527855),(1335,96218677297287),(1336,74962403921718345767469234),(1337,1053969871657287846),(1338,74962330094208554771202214),(1339,13825335403),(1340,96768768532615),(1341,13577348635934797389872),(1342,1139540463399272636),(1343,38689684993299542969016334),(1344,12765628834750780792858),(1345,1058466322915647630),(1346,1116994968142667834),(1347,136353803870262),(1348,9150242661980829327447),(1349,4908922546521090517159659511070923),(1350,120407731691654),(1351,8634058125027780444298),(1352,6936818041062713122950),(1353,4722848418062922276878),(1354,15235178663),(1355,128657693171867),(1356,563013731270197277),(1357,9297996746458153828408),(1358,139102919409811),(1359,108203104102101054196080678),(1360,8670996655768945770638),(1361,9298212968718492172316),(1362,4746653365566915461945481910894726),(1363,4746653365566915461932287771361414),(1364,69521130766643865874161798),(1365,792729752087707787),(1366,9298276032309361516649),(1367,936862533691826311),(1368,114852565094406981922807837),(1369,564555066033151200969620537478),(1370,1116991675178483832),(1371,8671005666816961405067),(1373,109411845440759198718222378),(1374,1058449279075877039),(1375,13651113095330339184727),(1376,911162559004888579685101207569),(1377,1135043461781430389),(1378,76171477310752275358351477),(1379,1062978719843836079),(1380,124806650757288),(1381,1026919682631073959),(1382,1089984367172657233),(1383,1135040155125457008),(1384,1089990964980629597),(1385,1121530462130217017),(1387,931005871429762087546587136056),(1388,11437499272096421175318),(1389,1053941280395296874),(1390,846779546028318867),(1391,1026919682631098536),(1392,927840490828922958),(1393,792729753094529159),(1394,16912351293),(1395,70729023428980979902242951),(1396,98967590600720),(1397,1035926881885814886),(1398,1909594969066029150),(1399,1324114368224616471),(1400,6774904233075336800979828582506510),(1401,2031745),(1402,12322888959833724805134),(1403,792729753027199111),(1404,1711436585126035516),(1405,1058470171944280203),(1406,15680227917992938979370),(1407,1094495119531524243),(1408,4612194984015730294826),(1409,113811198754843),(1410,7505328435577908255056601729613842),(1411,1441254142924021816),(1413,117653516001335),(1414,1117005962520502327),(1415,1116991675178483769),(1416,1026919682966642856),(1417,1035889492785487943),(1418,1035894442332856344),(1419,1135035762783133774),(1420,8486047261693477044272),(1421,38690090848697360352739384),(1422,8670987639219748421766),(1423,139102919524560),(1424,100949475365900790123339790),(1425,1053959968669909081),(1426,1035947767908229147),(1427,1035945570160394329),(1428,122407908650548009959440401),(1429,7674777890848593273003),(1430,128658297176175),(1431,126456320352314),(1432,1414224295265525810),(1434,1035908187906162799),(1435,4746393366420488496021469271588904),(1436,1058466873409659027),(1437,842258351731556380),(1438,842257802512646278),(1439,1116995522328051832),(1440,103916332589228),(1441,9187505489833484738763),(1442,38687840102695747849527322),(1443,623996737775949259227076943920),(1444,599234011486632664189098901639),(1445,604185771902082657063043293339),(1448,38689795687281930933829649),(1449,1445688469694595114),(1450,842270998598467723),(1451,7626810005897304618777007541059609),(1452,36574175471426184684109849),(1454,8929291605748087439565),(1455,74961887246184567246872624),(1456,76171477310770969337872479),(1457,1049465170840576134),(1458,1117010369157464159),(1459,927808049665204302),(1460,76169189387533539552755737),(1461,5111781311525400836912245793062937),(1463,1135026966690234463),(1465,1117009269512274040),(1466,977399330868134008),(1467,1135035762783764534),(1468,9298248950787408068664),(1469,614091406360364581020833865754),(1470,36574175471426184616812561),(1471,1117019165250281526),(1472,73146874779935873849286682),(1473,599232499111400109041227587610),(1474,5111766448993292843431204477141021),(1476,8458052041570691950451033561604121),(1477,41875590750153054973469503417521250329)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2457009,get4 s2457009 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2457009 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x94c036c8ad1275 0x3f601880010112 0x17a422280e70935 0x29ec18c8b290b92) (w 0x1e1c41c84cb11e6 0x2d642b3856905ca 0x25140c1878f07fe 0x11ac12c83230836)) (q (w 0x135407e854d0986 0x22411c84f513aa 0x24f40e7871f0df2 0x189c39587ed0002) (w 0x1b2073c11f0062 0x22407383bd04de 0x31a018c0310002 0x2b3c26f406d8306))) (q (q (w 0x1bba044c76d15ca 0x31a073c769141a 0x18d2063c2e30422 0x122c42840fd8f22) (w 0x21743af810f8422 0x46619685150cd6 0x21440d8c77f0d7d 0x13c44286c3105a)) (q (w 0x32c0678b6b071e 0x16e404e809f0696 0x16c0308b6a846f 0x17e2172c63d0722) (w 0xb940d884cb0ade 0xd3c18383811176 0xe4431e84f5046e 0x223c5b541b18b72)))) (q (q (q (w 0xd2c06580cf110a 0x8de25f809d013e 0x2e446b825701b9 0x241c45d80d1069e) (w 0xb92187c3611022 0xc3c066805b10e2 0x12fc31e8391046e 0xffc20f8b16846f)) (q (w 0x20243c8808914f6 0x8a42b488390aca 0x8dc47886c109ea 0x16e458f84bf0232) (w 0xd841de84c10722 0x2daa11bc0010062 0x27c1a580cb1232 0xd3a187c4bf013a))) (q (q (w 0x3341c089df04ae 0x14c218cc361016a 0x13d427084db0422 0x2e41c189e2863b) (w 0x230c0d843258176 0x227c0348257003a 0xf34260832501a2 0x18f411b830f097e)) (q (w 0xd8458f83bd0722 0x2d6200ec0010062 0x2df456741b18306 0x21340fd425794c6) (w 0xc96428844f03fe 0xc9438d8b7d0ed9 0x7457d831904ae 0x46425f83cd0f22))))) (q (q (q (q (w 0x8dc18785b90982 0x2c7c1de83910c7a 0x76000803106c2 0xafc08cc2e30ed5) (w 0xd3c068824700b2 0x10bc13e837f0706 0x160440484e1086e 0x84422f85630aca)) (q (w 0x1c643b986350ce6 0x8dc1e6830f003a 0x13d41de83910c7a 0xd840188b1f09ee) (w 0x38c09b401d8002 0x1c24063872c826f 0x24d401f8aa30306 0x16e45b289311266))) (q (q (w 0x24b201fc391003a 0x1e1c47780030f5a 0x31e27a82290ace 0x31c0bc81751259) (w 0xa400f827b07fa 0x217a00fc0a11356 0x12f45af87091582 0x60c2358b6509ea)) (q (w 0x24cc3c785691072 0x8de49a80c78b72 0x247c39642bf803a 0xc6609e892c861f) (w 0x21400f432583fa 0xb94496401f819e 0x2052172cb610176 0x13940fd83f51412)))) (q (q (q (w 0xb940038a61027a 0x130c192801f1022 0xafc5b080bb146a 0x41db863d007e) (w 0x7401885b916ca 0x198c1d88660803f 0x2343008068807f 0xc340038a3105cb)) (q (w 0x19dc14e80bb0716 0x8e415f89c716c2 0xc400e80010476 0x28e4384401f803e) (w 0x119c17186c90c86 0x60c3c785691072 0x10a41fd893501fe 0x24bc33b84c3086e))) (q (q (w 0x13dc27a8237138e 0x16e4499823b0472 0x2c7c13782790742 0x740188001003e) (w 0x138434084ce803b 0x15942b388090f0e 0x1fd44ae8495092e 0x1c5a00fc4f506b2)) (q (w 0xef215fc7290762 0xb5c067834f06fe 0x9441b08031059e 0x202a128c001003a) (w 0xe0c4ef8953010a 0x241412a829906fe 0xc40008067115a 0x342193c251003a)))))) (q (q (q (q (q (w 0xe0c12a89531432 0x43be82d706fe 0xca6128801d0062 0x1edc4a6809b0005) (w 0x7c2b843438316 0x8642a580d30ae6 0xd0c243830906fe 0xc9c478832900c6)) (q (w 0xe442dc88510912 0x12f41e5887b0c7a 0x34e018801d04a2 0x2b94331830b0cd5) (w 0x7c36b42198422 0x1b2c363867b0cba 0xe442dc825101a6 0x86430c401f8c7a))) (q (q (w 0x2bfc07140d38422 0x25e44fe8027019a 0x411c82971506 0x7a10cc031003a) (w 0x18f425e825101a6 0x7e01883a10432 0x1d7c3b68183168d 0x94400f872d0c6e)) (q (w 0x7e01883a1097a 0x1b040338a83064d 0x19cc10888510912 0xe441d0801f0ee6) (w 0x12f401885b9003a 0x3344c7838a803f 0x7c1de826f04ea 0xc4000823d0476)))) (q (q (q (w 0x2c8c266401f803a 0x13d418e8a650872 0x86610888f481a7 0x1b0c06986730eca) (w 0x159c40487871416 0x22b447882290aca 0x427a8253128e 0xe442dc8251003a)) (q (w 0x94426180310742 0x25c43fc40d3803e 0x196447880030d52 0xfec07f80dd0716) (w 0x18c1e282790b72 0x9bc13a80cd00ba 0x22b4261823d0476 0x34c1de826f128e))) (q (q (w 0x740188001003e 0x844427400184a2 0xf044b48562803b 0xc604d894c803f) (w 0x34e36583b10d91 0x8e632183b10c89 0x24a2128c4b70001 0x40451c42798976)) (q (w 0x23d449a430b8882 0xc7618783911262 0x1a0c449830b0e21 0xa185c1830dee) (w 0x24d418583b10632 0x138421b831d0862 0x124424985651012 0x7241318851044a))))) (q (q (q (q (w 0x34c15f89130422 0x24ac01f8933061e 0xe8425d88b70972 0x13d41c8863d04f2) (w 0xc2e1288001098a 0xec404d8a0d0dc1 0x109218cc0d30006 0x13a4420830f0872)) (q (w 0x89426889350ac6 0x7e40fe81ff0256 0x2d7413e830d011a 0xc6405d838d0716) (w 0x24340e489c91262 0x34c11c82bf06ca 0xef44958929007e 0x13dc27a830b0b3a))) (q (q (w 0xc8a185c2510002 0x425d830b0562 0x96612c830a863b 0x138421b87a30861) (w 0x198c00184f50422 0x4f412a890e8647 0x1f843588067115a 0x159440483230e5a)) (q (w 0x96418e89450f1e 0x1fbc00186270392 0x12ec45b84b91166 0xe441858001023e) (w 0x3c44d242598c7a 0x6ba18ec881028e 0x7e4528821d035a 0x277c4058085063a)))) (q (q (q (w 0x9541388383121e 0x94403388ad120a 0x96425d887b0742 0xc9e18580010972) (w 0x147c32f82190dd9 0x1af435486c30136 0x23c411485651012 0xe44128800309ea)) (q (w 0x9641d084bb0c7a 0x86439643298002 0xd0e33187250e4e 0x1b5432e82190dad) (w 0x62c1a180310dba 0x202419480bb0c36 0xe4427a82290aca 0x23c425d887b0c7a))) (q (q (w 0x418582590742 0x19743e986d68653 0xca40e486dd0daa 0x18f41c884f511e2) (w 0x202a194c2590742 0xc9c13083830056 0xc2c19488ad120a 0x425c84bb04b2)) (q (w 0xe841cf88b712f2 0x966185800104b2 0x198c38e86071289 0x1fb40e4811f0c4e) (w 0x412c859d127a 0x13a415989fa864f 0xc9c39684d10972 0x47c3f78725121a))))))) (q (q (q (q (q (q (w 0x9641de859d0616 0xf042e043278002 0x1a9c10881c90872 0x1d343fd87410e92) (w 0x1b4433486490e8a 0x2d0c07d80f501f2 0xc9c25c89c704fa 0xc2c12884f709ea)) (q (w 0x9641de83650b3a 0x1fbc1f343278002 0xca414b89c68653 0xef41b28367064e) (w 0x94418582590b3a 0x9461dc80018002 0x6c600082db0361 0xb6c0c183f70f1d))) (q (q (w 0x212458242598002 0x1a2c28885630b1e 0x2c405682250df6 0x22c410280970132) (w 0x47c27a8193141a 0xc9e17f834e8617 0x249c2a081b10af5 0x24a449184c107d6)) (q (w 0x1d5a194c9290976 0xfb43b543438362 0x96433c8764868b 0x3f40c1899b155a) (w 0x13dc27a85b9068a 0x1d9207ec00105b6 0x266c55682590686 0xb6c27b84f50306)))) (q (q (q (w 0x2d421a1c5b90002 0xe5c30c434787fe 0x3f41a186290c6e 0x2dd207ec5b9068a) (w 0xd441af890b0f1a 0x426082e905b6 0x193c4438606868b 0x191c326863f0c2e)) (q (w 0x1faa1afc6390caa 0x417485f30ff6 0xc2e1e0830a86c3 0x1d843ac866f0dde) (w 0x2e0a1bdc7690dae 0x1ccc33586eb0162 0x19cc18586f286ff 0xdec25083ff0eca))) (q (q (w 0xc2c310438186fe 0x60c31786330c32 0x13d41bf83811336 0xdec00082db09ee) (w 0x1b4c0d8861e8617 0xc2e1bd830b0db6 0x19221bdc0b11161 0xd7a1bfc62b0362)) (q (w 0x3f626084bf01fa 0xd7e05980b70ae1 0xdc40c588f7084d 0x21044248a2903e6) (w 0x202a1b8c3c109ee 0x89425981ff1522 0x21941af83710ac6 0x1fac18983210616))))) (q (q (q (q (w 0x1fec2dc83bb09ea 0xee407e84d70912 0x1d8425f876905d2 0x193c26087590e6e) (w 0x3a21c0c0010652 0xbde17b81ff1712 0x10dc21e843b09de 0x1024205883908ce)) (q (w 0x1cfc3ab86ff0d22 0x15942b4866b10ba 0x1e3c0d88b191336 0xb6c27b84f50306) (w 0xdc21c4c4c10002 0x10dc0338173115e 0x118c0bc88f10bde 0xffc5ac85d30996))) (q (q (w 0x18bc42d86290c5a 0xb6c27b84f50712 0x135c24484c1023e 0xe26000832905d2) (w 0x2cfc3c783710ac5 0x1cec31a875d0ede 0x12fc18583890eca 0xe0424485b90982)) (q (w 0x1fac19088650626 0xee407e84d70ff6 0xca400083bb05d2 0x192c1a3861681fb) (w 0x16e41c080fd0ca6 0x416d84f709ea 0x7433140fd8982 0x25143eb8439100e)))) (q (q (q (w 0xcd408f80fd0e4a 0x1e3a185c0fd023e 0x17642b58335900e 0x10e418583ff08c6) (w 0xb6c27b84f50fae 0x189c4a287250e56 0xc2e000811f01fa 0x10f421d82f714f9)) (q (w 0x10242058467086e 0x15942b4899b1072 0x73c19a81830cc6 0x1ca426b893d0912) (w 0xc4c18585f30fc2 0x1c944a286270fd6 0x1fb434386f90e3e 0x13d407e872b0fde))) (q (q (w 0xba408f82db09ee 0x3f6000832905d6 0x89c0e482110c71 0x1aac2ec856b0f1e) (w 0x60c00082db09ea 0xc2e09d890e85ef 0x264219ac4bb01f9 0x250c38e4347896e)) (q (w 0x198c31389450e4a 0x236a1b8c335023e 0x1fbc1b8872d0fc2 0xba417580fd066a) (w 0x3f6000811f0652 0x2b3c514884b08bd 0x1d843b487590cde 0xee44c682ef0ed6)))))) (q (q (q (q (q (w 0x130425f80fd0002 0x1abc37843358eda 0xf521b8c6330ec6 0x102421f84390732) (w 0x295c4ad87f10abe 0x2a8c10880fd06d6 0x1d9417b86348703 0x2ddc1b883810713)) (q (w 0x158c424800105b6 0x159c3c385651012 0x2a8c22f85691072 0x27040fe43818b72) (w 0xa84027839f94be 0xe341c582af060e 0x41dc83810176 0xe0619a832d01fa))) (q (q (w 0xeae31982590ec5 0x81c1d7c1830c41 0x202441c84dd0d56 0x122c26685f10bee) (w 0x10e400082db09ea 0xec412c86348763 0x12fc1c043b18b72 0x63c10680908703)) (q (w 0x10f421d85770a26 0x20e420584c708ce 0xd6c2b285691336 0x12343c7835d0306) (w 0x13d433a86550c6e 0x1d9c00082db09ee 0x1dc43a987070d4a 0x12fc19a86dd0396)))) (q (q (q (w 0x111a048c3810ee6 0x263418282fb0b62 0x404883a10ff6 0x1f6c000409181fa) (w 0x14e45018570841b 0x91448582fb10ca 0x83400082eb05d2 0x16a412c8010860b)) (q (w 0xd1443285b90fb2 0xbec29c84bf060a 0xbac17482451406 0x3f4048820d0002) (w 0x25ec065834e8023 0xe1c1c582c70022 0x83425f824505f6 0x24417582e901fa))) (q (q (w 0xb9c3a040118002 0x1d2425f886d0982 0x3d407c87510e8a 0x24415d801101f6) (w 0x81c3124011865a 0x24630b86210392 0x1b2008c4bb0021 0x1d24122406d8422)) (q (w 0xb9e02480d0841b 0x34c44382591265 0xc1600889351262 0x7fc3fa84bd164d) (w 0x23ec27484ef0912 0x15a441c8467086e 0x182c3c781b10306 0x13d411c88871266))))) (q (q (q (q (w 0x2d9406982db09ee 0x4182830f126a 0x29c2069c2510022 0x1fd40c583010912) (w 0xd6410888c116f2 0x19bc32788870136 0x1dac008872701fa 0xba4175820d0dae)) (q (w 0xc1606980010eda 0x1bba19ac1cb0dad 0xcbc1d281930176 0xcd43b484890642) (w 0x834182836109ae 0x1c9c3a4876b0dae 0xba4128801101fa 0xc1600080d305d6))) (q (q (w 0xeac1d888a10dd9 0x72c0088003060a 0xffc25e862c865f 0x13d421c82f708c6) (w 0xcd600082db09ee 0x18bc32684bd0685 0x2c1c2b48839066a 0x185a19ac1cb060a)) (q (w 0x96430f434585ee 0xc142dc83350daa 0xe0628c8222866b 0x1b6a1d9c88704b1) (w 0xcd618283350712 0x16e454288a10755 0x440018305065e 0x2a1c1d886d4865f)))) (q (q (q (w 0x442dc832f0756 0xc12197c335060a 0x18d43b286db0766 0x12f43b8432f865e) (w 0x60c1a1894d0326 0x26c37a8637060a 0xcbc36e80110006 0x1d02197c32f0caa)) (q (w 0xc0425e824506fe 0x48c57b88f0866b 0x13d41fe84191336 0xd0e00082db09ee) (w 0x29d4180833516e5 0x2842cf85b90686 0xb2416380d11462 0xcbc05d838b071a))) (q (q (w 0x94400880fd0a72 0x406982eb05d2 0xcc456c432f860a 0x133431f86510c82) (w 0x1b6a198c4f5122a 0x1fcc3c3833116f6 0x2c1c00185630ace 0xe9405480bb0b72)) (q (w 0x1fac1b084890642 0xc1419787fb09ae 0x94406982e905d6 0x34e00880fd0002) (w 0x2b943b4809b1445 0xc1636b864f0dde 0xc2197c3450c99 0x2440c182f70292)))))))) (q (q (q (q (q (q (q (w 0x44001832f0136 0x187c35786c48123 0xb6c1b880910daa 0x26c50640918002) (w 0x195437a87710cea 0xc18280910dba 0x12dc06940918022 0x76426940918122)) (q (w 0x3ec07a83e107ba 0xb9e43a82e68293 0xee41c682af0542 0x3f405d80110002) (w 0x7f442089fe860b 0x894198c18b0ac6 0x1d640e488c10782 0x1d84327876915ca))) (q (q (w 0x9f427b84f50dae 0x12e425b80d1012a 0x4128838d0592 0x24418280fd0176) (w 0x7c4ae433581a6 0x7e17b86190c5a 0x63c41c8b3708cd 0x100c20080310ad2)) (q (w 0x1d5c40281830f1e 0x7c31787250cda 0x13d419781c90756 0x12e413e82db09ee) (w 0x34c25b830d0626 0x41c682c91462 0x2ec18282510716 0xcd400880fd0122)))) (q (q (q (w 0x20145698258803f 0x7c36a861f0cba 0x12dc46f83bb05b6 0xe341648a3101a6) (w 0xc14128838b0002 0x4407e80910176 0xcc4018401f866a 0x7240c1878f0782)) (q (w 0x18dc32a87710ebe 0x7c36e87670e5a 0x9f425b84b9066a 0x24405d8251071a) (w 0x34c00880fd09ee 0xc6425b82be803f 0x4411c80d3007e 0xba417588da8023))) (q (q (w 0xe8406987fb0002 0xc14008403181fa 0xafa008c01f0062 0x24a200fc03f0632) (w 0xc5443e4031897e 0xd741eb839b1092 0x742278563012e 0x15f44ae8a0d170a)) (q (w 0x28f40e78b6f023e 0x1b9449280350326 0x12ec49380311246 0x12fc11b40319252) (w 0xd7404c886a806b 0x1d405683990736 0x2245bc866f01ce 0x1a6438187471702))))) (q (q (q (q (w 0x81c11285651012 0x64c598407589ea 0x2d5c21b885d0862 0x416d80750fe2) (w 0x1e1c2b1879b0022 0x8942b488390ace 0x1d61e684f5040e 0x64c233889b03cd)) (q (w 0x18d43b7876b0306 0xb6c27b8b7f00ea 0x158c3cd80110002 0x81c11285691072) (w 0xf3426085b909ea 0x1c203ac0351116 0x6fc0bd81590146 0xf0c5ab83e50886))) (q (q (w 0x132c29a858d00fe 0x1e1c29082ad0a92 0xd6c1ae87f31092 0x159c2b48a9b109e) (w 0x25742458a150ac6 0x188432f86f10422 0x1bcc36286e70dbe 0x416d84f500ea)) (q (w 0xc41b580110836 0x16e401a888b065a 0x11ec12b83c280e3 0x212417785b308f2) (w 0x2b42b1838b0a22 0x89404b80990152 0x8140c986251162 0x18dc33a86f50ee2)))) (q (q (q (w 0x1dcc36e86a50e0e 0x4420d84f500e2 0x16e401a82510062 0x15dc056851080e3) (w 0xab404b809910d2 0x1894334835b06ba 0xf4442a8851109e 0x64c10386fd0d1e)) (q (w 0x21f203ac74d0da2 0x21a442480a91312 0x81c11286390ac6 0x64c32984f50b72) (w 0x195432086510c7e 0x944018803500e2 0x7a038c4b70063 0x1c425d82390976))) (q (q (w 0x2e2c2bd401f8062 0x73c5b7857d003a 0x249c4918a3d124a 0x50406f401d806a) (w 0xc600889c103fa 0x1ae2038c13d00d1 0x1b0430e86bd0362 0x13041e684e5027a)) (q (w 0x2c5203fc0110176 0x18e430b88050982 0x1fc32786530caa 0xc9203fc00105b6) (w 0x158c424887d0316 0x2d94008803f08be 0xbbc03f830f057e 0x7405d82510716)))))) (q (q (q (q (q (w 0x12dc00ec01f006a 0x1c038880e806b 0xe2c25d898509ca 0x9e405d82511376) (w 0x7425c8035112a 0x184200ec011003e 0x26841ed85bb0602 0xc08f829712f2)) (q (w 0xbac1748011097e 0x1a8a00fc001003a 0xe5c5b440358866 0x15b42bc87d90ae6) (w 0x13d401a40718aba 0x7417582e90022 0x1c431d40358002 0x192201ac01f006a))) (q (q (w 0x1d5456186e900ea 0x3dc41f40718ea2 0xcac16384af085e 0x32c040808b069e) (w 0x47c00180110182 0x1d600083bb0772 0x1fe04f806301a1 0x27417f8187069d)) (q (w 0x7403f80350113 0x41dd811f0006 0xd444c8074806b 0xd600f8011003a) (w 0xf3401a80710489 0x7417582e90b72 0x47c001801f0002 0x18ec0e4837a806b)))) (q (q (q (w 0x19fc2b6867d0ae6 0x12ec01a40718aba 0x227201ac11f0006 0x23e409b806304ba) (w 0xf6c44a89130a72 0x7c01a829712f2 0x7417582e90022 0x6c4322401f8002)) (q (w 0x217c3ca885b0c0a 0xd608f846b097e 0x22aa031c09d064d 0x1a8c03ac13d148e) (w 0x13d41e681390592 0x7400082eb05d2 0xc8a045c01f0022 0x15943958809116e))) (q (q (w 0x60c3c7899d072e 0x251431386630392 0x1ca4365871d0fae 0x47c008808b0c8a) (w 0xf6c15a408b806a 0x22c05d829712f2 0x7417482eb003e 0x31a00ec0110002)) (q (w 0x7e25f8935096e 0xe84065834b0715 0x2244310408b803a 0x118c09581830942) (w 0x1e6c41c843508ce 0x2c1c2b18569070a 0x13dc27a80a91702 0x246008800105b6))))) (q (q (q (q (w 0x25e00e84b10021 0x15a441c84670d79 0x25c52588f10452 0xd3c048830701a2) (w 0x23ec13684370896 0x13d43058b7f05da 0x42d882db09ee 0x16e41e682950982)) (q (w 0xe843fd808b0976 0xca400f801d0022 0x23ec215839e8117 0xe341c582fb060e) (w 0x4425d808b0176 0x7c00e83290742 0x1c172880e8117 0x2ec4dd838b130a))) (q (q (w 0xe84008803f0632 0x8e415f801d0652 0x128200fc01f0116 0x20e456b84631122) (w 0x159c2b4879b0f0e 0x13d45c08b070ac6 0xfe00082db09ee 0x1b5c36981b10c7d)) (q (w 0xfa045c6db0c3e 0x10bc244812b086e 0x204163832b086a 0x226406082ff00c6) (w 0x16e43f583cd0152 0x401a85b10116 0x130400f80110ff6 0xfe00e82510976)))) (q (q (q (w 0x13bc21884ab0f75 0x206008801d09d2 0xb1c14d806300e1 0x1fec2d8801f0fd6) (w 0x740008011006a 0x33c3f4407184a2 0x1740a1408b803e 0x10d404580d11016)) (q (w 0x1fc040844b00e2 0x43f583cd007e 0x7400882510ff6 0x281400e403f803e) (w 0x277c2d7405d8022 0xb6c2b08b3f06be 0x1a8a038c0b30002 0x20e4038800911a6))) (q (q (w 0x7fc10982250ad2 0xb1c1a7832109da 0x1fac17584f5086a 0x12ec26085b10b72) (w 0x32c066889912d6 0xf343fd800105d2 0x1c6008801f003a 0x1c4215885901bd)) (q (w 0x226406680b300ba 0x1c600f8011079a 0x10d401882c700c5 0x441e6800103f6) (w 0x37a018c01f00fe 0x1fc01881410112 0x16c43f5803f00e2 0x1fec01a801f0002))))))) (q (q (q (q (q (q (w 0xc600e801104a2 0x4c23a836d00a1 0x2cc02e80eb077e 0x1be434380a9016e) (w 0x198c01a87290e3e 0x159429585631092 0x143427781ff0912 0x102c001896b0956)) (q (w 0x10dc27484a70e56 0x1e3c2b4883908ce 0x7244cd87eb0022 0xb6c38e86450d96) (w 0x2514313818309ee 0x47c01887210fc2 0x400f82eb003a 0x1543ce403f89ea))) (q (q (w 0xdb40c780c900a6 0x1a1c23a847706e6 0xd4394871f0df2 0x158c42486630626) (w 0x7fc24485650a56 0x1cac205840909de 0x119c21b84e9094e 0x1fac3c785691072)) (q (w 0x191436581c91336 0x60c27b82db0e3a 0x1c843f089450c4e 0xbac00e811f0062) (w 0x14e27a8001003e 0xb1c068888307f5 0x14c1df842f0592 0x13a425384c3007e)))) (q (q (q (w 0xff441c8467086e 0x1e3c0c1899b0ad2 0xb6c27b84f50392 0x189c4a286cb006a) (w 0xbac39087e10fd6 0xc008801f0002 0x47c018801d0c8a 0x6240ba8b488063)) (q (w 0x227407980ef005a 0xc044a580cd042e 0x1fec05d87eb13d2 0xe341c3883d0a72) (w 0xc414b83a111f2 0x4008801d003e 0x29dc22b87608003 0x13ec27e876a8023))) (q (q (w 0x7e0008602803b 0x4058820b0f69 0x1cd422d870a8063 0xfe0008982806b) (w 0x14e53b80110e25 0x1760e68101037d 0x1e4a031c1830c59 0x207454040718002)) (q (w 0x2262dc82288103 0x1c6a045c0010339 0xb8c036409193ae 0x26627f8556812f) (w 0x8940bc81ff1489 0x44aa40a38452 0xa142f68374815b 0x116c3b240c78002))))) (q (q (q (q (w 0x116c3b340cf8e32 0x225c2fa40d38e36 0x419c40e79562 0x3be000837881d7) (w 0xdd207ec00106ed 0x419e411f8002 0x4e6000833e826f 0xdf20acc0010675)) (q (w 0x416041878002 0x6c600082c2833b 0xb1211bc0010579 0x441342398002) (w 0x95e00087ae84a3 0x1e5a12cc0011301 0x427c426d8002 0xa5600087de84f3))) (q (q (w 0x184a156c00112e9 0x44b742b58002 0x7b600081ec857b 0x1f9215fc0010b89) (w 0x43f342c18002 0xb1600085748587 0x1e82163c0010f55 0x44f242c98002)) (q (w 0xbb600087a685cb 0x25da17bc00114b5 0x430642fb8002 0xc1600087b485ff) (w 0x2bb2186c0010a05 0x4580430f8002 0xc5600086928627 0xfba18cc0011049)))) (q (q (q (w 0x42d243238002 0xc9e0008b1a864b 0x239a194c0010f49 0x13fc3b840018002) (w 0x1640b9808a8657 0xcc64be8136865f 0x22a018c3970061 0x1ac11c433580ce)) (q (w 0xe8c0028a3e80d7 0x2c4182421b8436 0xb1628d82c48673 0xcee1428af10e49) (w 0x1da219ec0670d7d 0x12e43b7433f8306 0xd1640482ac8687 0x9e21b0c00b1555))) (q (q (w 0x1c4490436d8ad6 0xdce09e88d286e3 0xdd605e80870f09 0x122c1bbc8011229) (w 0x4f448743798b2a 0x234c528800c86f7 0xb4423437d8276 0xe161dc82d686ff)) (q (w 0x61a1c4c2f50159 0x156c515439985ea 0xe7e158829e8737 0x22a1d2ca6b0115) (w 0x2455943ab9156 0x12ec5794009801a 0xa8c59581448763 0x8321d9c15b13de)))))) (q (q (q (q (q (w 0xe9c46d43bb8a0a 0xbac17483bb0486 0x1455443c38132 0x2bca0a2c1451172) (w 0x14143b443c38786 0x1f04482814487ab 0x1cda0a2c3b10132 0xf5e282872705ea)) (q (w 0x44c09c80191359 0xa2c3cf897d07e2 0x11d415f85e10bc6 0x1cdc3b087590782) (w 0x1c9c34c87030e8e 0x12241eb850509e6 0x1cc25b83d5028a 0x9c1d180df04c6))) (q (q (w 0x27bc1e382a3048e 0xea41c8812b098a 0xec457983c3077a 0x9e57984b90132) (w 0x19bc37782050609 0x1bba089c5050e6e 0x44c39b866f0162 0xe44482827d0a0a)) (q (w 0xef4045812b027a 0x9dc2694113804e 0x4f410b80f3035a 0x1f0457984b90116) (w 0x13b4274842b0132 0x2642538027074e 0x44c17582e90776 0x3cc454402795e6)))) (q (q (q (w 0x516406808a8227 0x9de25c82550739 0x15c020804305a9 0x134c0d784e302ce) (w 0xea41e387e104e2 0x293407c84b7077a 0x2bcc25b8027030a 0x9dc3f040418132)) (q (w 0xea40138041078e 0x26457980f9077a 0x10e45b84308083 0x2bcc01380410896) (w 0x141400740418132 0x2c4102839a80af 0x12244c886d70dde 0x19bc20984d3035e))) (q (q (w 0x14143938737041a 0xe9c013804100ae 0x2bcc25b83d50752 0x1061d883bd0132) (w 0x3cc07b81890289 0x1bba020c0270082 0x12dc0fb83d5036a 0x6b432786d70136)) (q (w 0xe440138af3034e 0xec439380410386 0xef4282866f0e6e 0x516482808a80af) (w 0x91c1ea8a1704fa 0x193c13d84b70136 0x3c09281270dae 0x1c9c39b820d00ae))))) (q (q (q (q (w 0xe4457983b10a0a 0x2641de83a9074e 0x76402040578082 0x10602b80f101ee) (w 0x15e0bc880d11e1 0x6f40c382cb0ddd 0x158c3f987d515b2 0x7fc17a827d0442)) (q (w 0x13b402b83d5086a 0x9c45b84b709ae 0x1cdc1d38af3094e 0x264327809b0392) (w 0x10417582e90776 0x141436b83b10e4e 0x1060c986ee804f 0x85a02bc80b0115))) (q (q (w 0x2d2c06f81430226 0x13b41c688f9086a 0x129c55b82970896 0xbac1dd88db12e6) (w 0xe841de840d0ff6 0x9c45b84b90132 0x2bca013caf30762 0xcd413a40df86ce)) (q (w 0x9c137823d0476 0x4960bb808a8227 0x2bcc1d087fb1219 0x49e04c80270522) (w 0xd940a1c4b7138d 0x9c1d88af30742 0x22a093c1270132 0xba41dd416780be)))) (q (q (q (w 0x9c1b28145030b 0x2bca0d3c11315e6 0xac58141ad86ca 0x22b41238a41103e) (w 0xf5417a808b06a2 0xacc2cc87270e6e 0xec404c8903121a 0x69c13e81270226)) (q (w 0x1d2457980270a0a 0x9c1b281850a0a 0x9a093caf30226 0xec41b44185835a) (w 0x9e0c28113004e 0x19ba089c5050ddd 0x141439b41858a0a 0x49c25c8026834f))) (q (q (w 0x49e282864e804f 0x2bca0d6c5871501 0x12e457941b5896e 0x76628287588387) (w 0x54400b807b0261 0xec1d6842712c2 0xf0412589b707e2 0x1f3c38187590582)) (q (w 0x21bc2cb88c90f3e 0x5642c9881d030e 0x70c282828505ea 0xf541a8802709e6) (w 0x2bcc1b18867036a 0x7bc02c89e6802f 0x12e40ec403b8d3e 0x5c04a803b00f7))))))))) (q (q (q (q (q (q (q (q (w 0x219c1a881b507aa 0x5e1428af306c6 0xeec1d482b30549 0x264579836501be) (w 0xeec1d483630286 0x69c06f8af306ca 0x1c5200bc099002e 0xa9201dc0270a0a)) (q (w 0xea428287610892 0x37c57983650776 0x5e01d80170132 0x1d8406fc7ad0115) (w 0x296407f811300b2 0x1f3c0df8ad915ea 0x4e42cd85970aaa 0x141436b81c90136))) (q (q (w 0xbd425c81d90496 0x12dc1ea84bb10ce 0x4c6282864f15e6 0x69c00b83bd05b6) (w 0xef4013860a8287 0x22340894027802e 0x26c09c8ad905de 0x15543fe81270392)) (q (w 0x9f411b858b0b0a 0xf541258027138e 0x12dc36b81d910ce 0xb6c0a184b90976) (w 0x2bcc00b84f3077a 0x4c40d340178a0a 0x9e04c80170742 0x9fa03dc24b00f5)))) (q (q (q (w 0x6fc1a981950206 0x149c2aa8093037a 0x285c09c82870b36 0xf540e4809b07ae) (w 0x12e425b86d703b2 0x1d1c381869915e6 0xe840d382630722 0x18c416f8867030a)) (q (w 0x5c3f08027024e 0x1ec28287490132 0x2bcc25d886715e6 0x9e253878a802f) (w 0x271200bc0170075 0xbd409c403b80e2 0x24e1b6822480f7 0x1c6a04cc13d0145))) (q (q (w 0x10dc24484d909d6 0x48c20a411383fe 0x4c60c1830c824f 0x4ce14785470265) (w 0x50e02983c90eed 0x13720a8c97d0271 0xcec0ce4185868a 0x6d651682ac834f)) (q (w 0x3ba0e1c3f51129 0x10dc13e84e10d1a 0xe5c0e18431086a 0x84c0fe872d0152) (w 0x46c0b680090352 0x58409e81ff0e42 0x11a418c411b802e 0x46c0bb80670e12))))) (q (q (q (q (w 0x5c0bc813d03fe 0x116c0b887250237 0x70e00180170632 0xe2c0b883a11411) (w 0x7f404681c30e3a 0x2cc0cd80670e12 0x16c03087c70006 0x16c03087c71362)) (q (w 0x25040ce41c38006 0x5c04c808a83b3 0x88614b838e83df 0x61211dc8c90579) (w 0x2af20c2c43909fa 0x67a0b1c16502c6 0x1dc0cb4165811a 0x8940dd81bf0346))) (q (q (w 0x6040be856b0aaa 0x1a1c38f803b04f2 0x218c391845503be 0xc3658729097a) (w 0x114c0384077802e 0x129c3f541978e4a 0x1b2a0d1c3bd09da 0x4f442b42639616)) (q (w 0x9be3f981970376 0x98c2b189db0451 0x26bc0724275802e 0x65c09e811b00e2) (w 0x2ec38e40e588d6 0x62c286860101ca 0x9bc0dd82150426 0x198c13a87f3032e)))) (q (q (q (w 0x5c00186b10d96 0x1f1a072c26300ee 0x2f405f82971402 0x46e0858a26817b) (w 0xe5c54c847101f9 0x2a405e871d0cc6 0x62c38487230c02 0x1c40dd845708aa)) (q (w 0x2642b187f30faa 0x114c4ed803a817b 0x39439680bd0e4a 0x1b2c00b807704c6) (w 0x89203bc0030d62 0x158c36581ff1616 0x52c29940bd802e 0x64424485e70572))) (q (q (w 0x198a072c4d508ee 0x189c0c182270422 0x3f62b180170e5a 0x6cc2ee88e101c9) (w 0x8a41868807038a 0x1a1c38f8183132a 0x158c20d80770d96 0x5c2298295083a)) (q (w 0x1c431380fd017a 0x198a05ec01708a6 0x2644072c1ff0386 0x5e43d684a9096e) (w 0x3fc001813d02e2 0x1ac405e872500ee 0x5c445b8a4681fb 0x1dc07f8003027a)))))) (q (q (q (q (q (w 0x52e35880bd0e4a 0xe0c3e3806514d5 0x283c27388531362 0x1eb409e8431086a) (w 0x1ac40a580fd116e 0x1c9403b80ff0006 0x1a6c18640fd817a 0x5e407287ac8297)) (q (w 0x3fc001813d02e2 0x1ac405e872500ee 0x65e079890881cb 0xc09e81711322) (w 0x2f4392807701fe 0x52c072c0e50d62 0x4f40b881790d96 0x3f4395807701fe))) (q (q (w 0xc35880bd0e4a 0x70e05986008297 0x29ec39184bd01c9 0x20e40a58431086e) (w 0x1cac40380990ad2 0x4f40b8817901fa 0x3fc00b80bd0e4a 0x1de00186b100ee)) (q (w 0x63204cc0b3130d 0x162415a40bd8366 0x1de03b872681cb 0x1b5417a8285030d) (w 0x1b6407ec6cd0d92 0x6361a284e08297 0x1425d84b70b99 0xaec2e641b3800e)))) (q (q (q (w 0x1b4a131c007000a 0x9be36d8501114a 0x9d617082dd0aed 0x9de15883850541) (w 0x1b4413b82531225 0xaec3e482b10542 0xe0c17382b10542 0xa450c42778982)) (q (w 0x1b3213fc7ad0c02 0x1b743ff83a11422 0x8142fe8a150ac6 0x1dc36d85b90cba) (w 0x130436c8017150e 0x19f2145c4bd0972 0x12fc04f809d143a 0x287425e8884851f))) (q (q (w 0xf3c446413b8276 0x12f425b8a71154e 0xe8436e429180ce 0x19742ff86d70432) (w 0x9f421383911082 0x142422c83c1111a 0x7f409586d3154e 0x19f404382910db2)) (q (w 0x1b541478a911432 0x202c033813b04fe 0x9dc5124219932e 0x1f8436e42a18da2) (w 0xa843668a8f06f2 0xa9625c86db0da2 0xac62b581790455 0x28441fc859b02ea))))) (q (q (q (q (w 0xa9444686cd0bbe 0x86425c8a870b72 0x18fc04382910db2 0x19f450c81ff002e) (w 0x4ec548807704fe 0x265c4058095051e 0x4740c4421980ce 0xa461758972851f)) (q (w 0xa4436e86ab0dad 0xf0421388410b9e 0xb6c36886d90986 0x1faa148c6d308b2) (w 0x1b5c3df86dd12fe 0x12dc36d8a870b72 0xa3c53986d30522 0x9fc36a8847096a))) (q (q (w 0xabc0bc880b0da2 0xa4603382d904fa 0x2a1c2dc83270dad 0x1b72152c0170db6) (w 0x1fac32e80270062 0x9e36686d1054a 0xa3c01383fb0da5 0x220444e842d0856)) (q (w 0x4ac13e82910d8a 0x2abc51382d902b6 0x23f404f802b14f2 0x9e00280671016) (w 0x12e41fd811d0831 0x4761028b448063 0x5e4362865d002e 0x289c0ba87ad0256)))) (q (q (q (w 0x56e03380270152 0x264403a848303ed 0x62407b896b119e 0x41c09e88ab0772) (w 0x19c0ad802d115a 0x56c016889d0182 0x19c0138007000a 0x2b9c25a88ca80eb)) (q (w 0x220408388d10eea 0x1abc36b40c1800a 0xb6c06086dd0c3e 0xb6445688470706) (w 0x143628881005a 0x1d436a8067004e 0xb6c03686d68183 0x187c53e89a70dba))) (q (q (w 0x197454786d1096a 0x1b5403381750d9a 0x177c0168a2703e2 0x30403a80050176) (w 0x10e436b406d804e 0x1b742d188c9084a 0x9f427789a701de 0xecc16a821b0566)) (q (w 0x116409581f100da 0xb43698a2702ea 0x2a3c32e825b04ba 0x30405d86cd0bbe) (w 0x9c05480750daa 0x243a013c067000a 0xc72036c06711fe 0xb5c16a806d009e))))))) (q (q (q (q (q (q (w 0x26ac401407580ce 0x1b418e800b0096 0x306013821900ce 0x2a3440782a10219) (w 0x19f444082a301e2 0xb64157804f028e 0x86403a80670182 0x9dc40740f1804e)) (q (w 0x200a0a3c67d0546 0x13040a3804d10ea 0xb6415780f1121e 0x86403380750182) (w 0x234c0c44075804e 0x243c1fa8431119a 0x1d4033880d02ee 0x60c08e40c1804e))) (q (q (w 0x197430f86d7002e 0x4ac10c86c50152 0x2222078c0270182 0x60c1028a210162) (w 0x1ea436b80170d9a 0x1b141dc861f0cba 0x864078880b010e 0x30409f867d0256)) (q (w 0x294a078c02700ea 0x81419183390c2a 0x9f400b865d0162 0x3c454182d50d9a) (w 0x1b1403a80c10256 0x9e03380270432 0x1b540a5845b003d 0x13041fa80771346)))) (q (q (q (w 0x5dc469810d097a 0x17f200fc0270d92 0x12e403ac0170b72 0x1e6c22e85630da6) (w 0x7c09581eb0646 0x1b2436282050162 0x1b3400b800b004e 0x52c061811e803f)) (q (w 0x164c293881d014a 0x16e417a85950b36 0x12e436c86db150e 0xa1403b863f097a) (w 0x29636686d50d92 0x254c09b848906ed 0x5c36d8a870b72 0x2aea060c0770c7e))) (q (q (w 0xbd41e08139136a 0x304061c4b70db2 0x116c05286d30496 0x7f403b86d50256) (w 0x286404e808704fe 0x7c4cb80d1012a 0x2c01386c90d9a 0x39449b8236803f)) (q (w 0xa2c369824b08ba 0x25413f861f0d8a 0x34403b878504fa 0x203c4838a31071e) (w 0x2c00b801f016a 0x237200fc0270d92 0x3444428875009e 0x4ac48740c18172))))) (q (q (q (q (w 0x30436680b10646 0x9c36486d308ba 0x81400b801f0cfa 0x116c18c40c18d8a) (w 0x5e41fa88990daa 0x1e64025836102ee 0x5c10280c10982 0x7c33e80270d92)) (q (w 0x4ec40c404b8d8a 0x7c33e804b132e 0x12f413180a4803f 0x26a42cd404b8d92) (w 0x16e4242813703f2 0x17340d98785150e 0x1dc00b8007000a 0x29c0358a58814b))) (q (q (w 0x166c2cb85270f9e 0x18fc54385b9026e 0x30c142845b00ee 0x1b4c12580a50d9a) (w 0x9fc36a845b0096 0x1dc04a80050d92 0x1f72025ca7902f2 0x1b141028319004e)) (q (w 0x5dc0bc812b0096 0xa453c80170c3e 0x7c01380d1013e 0x1ae32e80cb0097) (w 0x115c052c1830631 0x1b5c3628205002e 0x187c01386c90cba 0x25e04b86d6814f)))) (q (q (q (w 0x30636a86dd072e 0x21045408a550849 0x142061c2850faa 0x16e40e984a90722) (w 0x19ec36386cf0456 0x132a072c63f002e 0x1b6c2dc8489080a 0xe4c1ca84a909da)) (q (w 0x5c33d86c70722 0xd0436c40f18342 0x109c21283c1086e 0x1dd4060823b021b) (w 0x4ac09a81f1050a 0x117445581730daa 0xedc13d40c18da6 0xd1c09383b90fc2))) (q (q (w 0x62407b88cf11a2 0x14208ec1690da2 0x14b4028c22b03a6 0x84454085a70ad6) (w 0x1b5408e86dd072e 0x187c33d86c70d9e 0x8aa08ec179002e 0x92c0ff83f10f06)) (q (w 0x2a542dc807703ee 0x29ac1df88b7079a 0x3040bc8169023a 0x8401686d308ba) (w 0x1b2407f810b020e 0x187c0548013000a 0x86366863f002e 0x83c2e380f10359)))))) (q (q (q (q (q (w 0x158c14280e5021a 0x116c06185ef0a52 0xe5c10880508183 0x91c1fe8a7280a3) (w 0x2a1c03b89bf099e 0x130436c86db0b72 0x39600b84bd0972 0x10dc2c189a70101)) (q (w 0xb8c233824714b2 0x2c4409086d7005e 0x1b7407286d30182 0x14a42e785ef00a2) (w 0x116c14280c30ac6 0x4ac0f881790daa 0x840bb81750f5a 0x18fc05380bb0d9a))) (q (q (w 0x2a4035861f002e 0x1b4400f80130096 0x1b2433d86c70d9e 0xc6200fc65d004e) (w 0xbe1028021802e 0xad2025c0cd003d 0x117412580518662 0xbc0c186d680d7)) (q (w 0x1b5a040c6d308ba 0x1d42b180710b5a 0x5c36480810972 0xf0455d86cc80eb) (w 0x28c36a812b109a 0x1c4464856303de 0x11741968873057a 0x9c36484c10da6)))) (q (q (q (w 0x187c03a86c5002e 0x12ec2dc865d003e 0x25c36e4081804e 0x25e36a83910742) (w 0x25c4218a8b0779 0x19f436487850606 0x1d4362806100b6 0x197400f861f0096)) (q (w 0x1ba04bc081004e 0x61c05780c5006e 0xe4c1ca8523103a 0x674063858b0b06) (w 0x182201bc28508b6 0xdc16d83bd0722 0x1b5404b86cd05ea 0x1b2433d86c70d9e))) (q (q (w 0x5c31f807300b2 0x197430f808100ee 0x7c02d80610cfa 0x179201bc46b004e) (w 0x11ec2dc88150562 0x29ac1df88b7152a 0x62c00b836b05ea 0x25e54a817080df)) (q (w 0xe2c1d08a0909ca 0x7fc046806f0d9a 0xdc09e88530c02 0x1d4362808100ee) (w 0x19f4025865d0c3e 0x9c00f805b00c2 0x29e1848784806f 0x16143c3826f0dad))))) (q (q (q (q (w 0x29c36682850472 0x4f422e824b0daa 0x66c3698a870b72 0x16436484bd096e) (w 0xb7c4e540af80ee 0x52c304824d0492 0xbd41428a1305ee 0x19ec36386cf06d6)) (q (w 0x25f42c486d90d92 0x30636a82b50b0e 0x210c13e89370339 0x9c36480c10d9a) (w 0x19f4039861f00b2 0xd4403b806100b6 0x1ce30a82b50b12 0x234037888d0d99))) (q (q (w 0x1cc429860103fe 0x2bc36c8037076e 0x1d4362808100ee 0x19f430f804b002e) (w 0x197400f805b00c2 0x60c01f401f804e 0xde103818c804f 0xad2025c48b05f5)) (q (w 0xe5c336406f88a6 0x8ec21340738ece 0x2060e586f280eb 0xe2a057c6010115) (w 0x11fc23e81f9079e 0x4ac16140c1896e 0x3160c981ec8187 0xdc26e831b0931)))) (q (q (q (w 0x31e03885ff040e 0xb42072c1cb0685 0xa5c18b40f18536 0x47622a8768821b) (w 0x20c4f5411f8eb6 0x4861f988e28107 0x1c22093c1411485 0x1c5c3898711080e)) (q (w 0x92c03d41418e16 0x1ce40f9873480f7 0x1f420a3c47905ea 0xb8c0d8414b8916) (w 0x5a604d813682b7 0x29320c6c8cf03e9 0x854436419b81ee 0x6b6032808a8343))) (q (q (w 0x57a041c08301a1 0xaec008415f87be 0x6ce05b8b3a8023 0x56a0e9c4ff13b9) (w 0x1154418415b88ae 0x7d6005837483db 0x2b1a053c00b014d 0x1a2453e416382c6)) (q (w 0x8ae06b89d8841f 0xdf211dc067154d 0x5c1134249816e 0x98e22d8aba849b) (w 0x12a13bc501064d 0x13fc01b404b89f6 0x6162298184806f 0x92213dc0bf11a9)))))))) (q (q (q (q (q (w 0x4f4272424980b6 0x30606084868517 0xa3e10a82131591 0x98a148c0bf16a9) (w 0x1c72150c18708e6 0x69e0d381b1117e 0x18a439b8b210e65 0x51c41042a58e3a)) (q (w 0xdca0a3c1b510de 0x1b12157ca6b113e 0x72c3b540818102 0x72c0e942b18dae) (w 0x197c10886f4857f 0x11743ae42c19046 0x92c07542cb8e32 0x10bc0af843485a3))) (q (q (w 0xd740e881d682bf 0x2cc17841d186b6 0x2b443b841d78f5a 0xb76589871485ab) (w 0x192a092c0ff0249 0xb440ac86d30136 0xf40a6822a85a3 0x95a01ec1e903ce)) (q (w 0x64c073414d812a 0x7a6563808a81cf 0x8ae41484550cdd 0xb7e27982250bfa) (w 0x8aa031c45500c5 0x1d02115cb2f040a 0x1f8410682e188aa 0x2cba173c3a9074e)))) (q (q (q (w 0x1b5c09e81c905be 0xb9c1668255121e 0x15ac2a187770f02 0x4f437742df8b4e) (w 0xb7c077806d0162 0xb9c337873704aa 0xe442a187770f02 0x1b6327827d0742)) (q (w 0xb7e32784550c95 0x8a411581c90431 0x1e043bb84f3044e 0x202c13f8b2e8433) (w 0x1f5407780a90162 0x19ac03182190ac6 0x1e042a184550e66 0x95416f806d0eee))) (q (q (w 0x1ddc173829b059a 0xe841c8827d0a86 0xb9c033877c80db 0x1b603687770f02) (w 0x22b210cc45d0c85 0x1ddc3c082e705d6 0x2a1c137406d80da 0x1bbc22986ec8457)) (q (w 0x1b54451876484ab 0xb3600b803a84df 0x16420cec2850339 0xe7a125c24b0782) (w 0x19a43f040498092 0xb9e0e4864685bf 0x1d62174c38108cd 0x1da439b8761080e))))) (q (q (q (w 0x92c39942f18e4e 0x92e39d87350e3a 0x1ffc3f989f702b1 0xbee033854485ef) (w 0x1c7a182c48b1455 0xf4c397874b157e 0x52c31b431787b2 0x19920a5c6290c6a)) (q (w 0x9461cc873d04a2 0x18ba0a3c1470559 0x21e218ec62d080e 0x256410b40238046) (w 0xa6c2d0432389da 0x1402f830a864f 0x18044f688528617 0xcee22a80928663))) (w 0x1982185c30b0115 0x34188b6 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,188030850195478),(1,14362820694),(4,8412526041763293757582),(6,1026919682631073931),(7,98967590600816),(8,15704383567),(11,129),(14,16644055165),(15,1433654),(16,7382466608),(17,114363102060679),(19,563012083210739729),(23,60477099343901),(24,69823804952427337073606798),(25,11843327642267988451354),(26,1053962173397459034),(27,563010433809350715),(29,70376126611504),(30,6368939089060312379133258705018920),(31,68726859194416),(32,837732760126152755),(33,136905037275306),(34,842270998598623371),(35,96768768655499),(36,995415378242396303),(37,4612231017211601191004),(40,4722861927213006635030),(41,15705161839),(43,13892796566),(46,11437526317883373985814),(49,126451421405233),(53,4722830402015615115286),(54,139103657762927),(55,235304079204459),(56,27717009518),(57,1135035756072116315),(58,4722861937659105329194),(59,1753174),(61,103367400792108542871592982),(63,118211392782471),(64,136351924568121),(65,846779544618819726),(68,175938504491056),(69,174),(71,1058466323049701515),(72,138552290164797),(73,70376126644280),(75,1022415533516382378),(76,842269899086971035),(81,11806758476523108302904),(82,576522882092859409),(83,8966171582545995710611),(85,13872496542763753201720),(86,4722861929412298424346),(87,129205167079578),(94,490066093753129246628832766188531055222824),(96,73450582456313818746601626),(97,770184263139549234),(98,38689869474233485082574874),(99,7545373322991838050064441564160052),(103,1117021364273741935),(105,1135035762783256687),(110,91819019944070),(111,129205166981262),(112,98416089710726),(113,124804368777350),(114,1089998111067545655),(115,37783396492986988307603485),(116,14905419600110310195234),(117,1540279456911474758),(118,95117554827398),(119,1558296054712582170),(120,1058470171138973835),(126,856725237389638826925274611738),(130,1324114368224616454),(134,8670996659618042208395),(135,4612231017210392805405),(137,927805851984052285),(140,1116958683722014737),(141,1040445325121503367),(142,133048558280807),(143,133056342933615),(144,8523418192982236848267),(146,11409670183),(147,129205234262155),(152,544997684701224977),(153,32039412254177978139107338),(155,1540279456911376406),(156,1540278906820018198),(157,6899870498174692081803),(160,7505090787060779112545627602010162),(161,133605898174575),(162,13960339658),(163,40213893525859268897552254629621456946),(164,16711983320),(165,916151800548384033569820262416),(166,5571493231489486086194),(168,1932092074401251350),(172,1540279456911474710),(173,12322933991431280402446),(175,1058470170803470504),(177,1058470169796796589),(178,133055068405939),(179,13892706443),(180,12617969311017995788313),(194,563013732679901244),(195,1558295504352788506),(198,56523849896099208473297038),(200,921139219441970303187357696050),(203,1482929),(205,1139543759182471338),(206,100949364703452945466384398),(207,133052988022930),(208,76473487166040116714340466),(209,76473745596115678473609404),(210,136354877866095),(211,6774904233079321851655148395945998),(214,13892706439),(215,9187568547375361794232),(216,12322920481182758518798),(217,102814740168732),(218,4722888963655721435186),(225,1058448728716075155),(232,2454419176951112886146214660423705),(233,175930249535544),(235,71031734548770148404281482),(236,11843305135266310209550),(237,2031801),(238,4125806661722910743014263376384913609589063714),(244,129758144512187),(246,13208413754460270542886),(247,175937632559160),(249,13651113095330943262770),(250,8634062628076712550547),(260,11585118260682304167978),(262,116561924391024),(263,139104060244156),(268,113257147588632),(269,579425459774628592790428836040),(272,1058466323049865370),(277,113648177664781271983128630),(283,12322920481182758551622),(284,12322920480632667160590),(285,579425459663930110099156189318),(292,1026923531458699403),(293,59487983428382150590640564383324520527),(294,21475328048),(295,12027664488512367419398),(296,7018337710533978213922334054940698),(298,128655343607866),(299,4722861909618672943126),(300,38690090835177762760048665),(305,13355924648408021327914),(310,4722911482203614150712),(311,11807033228533152170032),(314,123314603015258981840576578),(315,544997684231733304),(316,28992077934),(317,8929210537654111821963),(319,71031291772857638706069642),(325,9298217483319410811034),(326,12175256455500821782538),(327,1139535512979595432),(328,986391134678147211),(330,28186771566),(336,60154584807748857885839356254906302490),(338,100953792421997815033094158),(340,13429788193594314154028),(342,27918336110),(343,71032730812578761746538665),(344,16643915833),(346,28723642478),(348,1139544861848338604),(350,28455207022),(351,1441220608355950647),(352,16912957501),(353,563010430520672298),(354,11621863147636018077725),(355,563012083009781840),(356,4722884455657577693222),(357,1117019165250486383),(358,7382433840),(360,12618608822715979284559),(361,5111754073522684053995493568864398),(362,1135040161634992221),(366,1035941171509780551),(367,139103053611036),(368,126459206049903),(370,4722888963655721566290),(371,119852807692343),(372,316946806270231592608710721584),(374,544999334170386520),(376,916148777717380262761916661810),(379,1022573837773095336522956595222),(380,12470404365078758055954),(381,8634112174271025766570),(383,4612231017211601059900),(386,916113412467674390415538610231),(389,126457730261131),(390,66527835906096),(391,233104854622318),(393,563012083009732650),(394,563012083009585200),(395,1666464917665529957),(396,70376126644272),(398,916146359717649097129231532048),(401,1139544860908798132),(402,38689869474234035106930714),(403,1062978718568669323),(404,4722911478904676614200),(405,138554706501746),(407,11812552719),(408,9298217461878128738458),(410,1695887),(412,27808651491857247890653213),(413,576522881623097400),(414,133054799667314),(415,133048557772817),(416,113257147621404),(431,102814740168816),(440,4722875450107926020144),(441,1058448728514699406),(445,8671005645373866885254),(447,70730204160208885702017159),(450,121509928026254),(452,38689869474251629440720922),(460,12765664862997775466522),(463,995415378242396298),(465,8486466158589753508040),(466,8670987648019868377226),(469,129205167063182),(471,102262165159985),(482,16242262243),(485,15705358563),(486,1859799),(514,2454431560583041301546289728946210),(515,111829881547431942942285874),(519,297137347494716228791800496162),(520,7627107077052457967525339045756980),(523,128108541313205),(524,136355079921832),(526,3449203),(550,71032730817082911062605962),(552,1135036313881641130),(590,10884029392041627942946),(591,307042983687456028022492430370),(594,2535600817311215543840439949131810),(602,130307833077937),(612,1693423836756484184),(619,1139544861848600780),(643,14351864145614343323654),(644,8486466158039661658246),(645,14315123789751604543522),(647,14942159955973048975366),(649,15089887040847405711394),(654,3547451),(661,3416349),(663,14499591230488700059682),(665,14794739135668052885538),(667,3187015),(669,3186983),(673,15705358447),(676,14315123807345938333762),(677,80273610948675),(680,3449143),(682,3547447),(684,3416379),(686,981864992377716826),(687,14020088512500852293692),(688,1035908187906162790),(693,3547457),(694,1089951383434608754),(696,80273610948720),(699,15052993570294320398402),(700,1116972981198831736),(704,3383631),(707,3514715),(708,3514703),(712,13208413754460270772294),(714,103367622207080622914215958),(724,1053922586415644778),(725,1441220604195176496),(731,3449191),(732,2031673),(734,1026941675816779983),(737,3416427),(742,599233709255209296722970951818),(744,76473708765685620539818156),(749,1117021357562339383),(751,8634058125027579388042),(762,11585118278274758623261),(765,1026919683100868776),(766,1441222253462618141),(768,1058448728716075162),(770,7651328086),(781,8633918497494601515146),(797,80273610948632),(827,599233709292125307270466224332),(834,927821796849270862),(843,38689795687284129957118000),(851,1135006073687965820),(857,562982392235900954),(858,120410617757883),(861,102816485294234),(881,1117010367815032890),(955,15436726383),(960,15436464239),(962,8634062630277010899082),(963,3449209),(973,3383611),(975,3481959),(980,1058466873409683663),(982,1058448728514674830),(984,7516692539),(985,1089999766509469807),(987,1094477525801844870),(988,1396182408629731366),(993,2629947),(994,914289004512919580),(997,1134987380043858044),(998,13688047119174080364604),(1005,1026942225773895887),(1009,896312544523829383),(1013,125358554357967),(1017,3383607),(1018,544999332492312632),(1019,2629943),(1021,16980418780),(1022,3449175),(1023,3383639),(1028,3416445),(1029,113811198787734),(1030,113811266068650),(1031,120960977100942),(1032,120409073827982),(1033,102814740168794),(1034,1058448728581857446),(1035,96217603424395),(1036,102816082477195),(1037,1062978718233223343),(1038,3416411),(1044,126456320278589),(1045,133053390143549),(1047,138554169442365),(1049,1414215499172503594),(1050,1135009922515615898),(1051,15704383591),(1052,3481969),(1053,15704899695),(1058,1040445877024571527),(1059,8634058125027579117706),(1060,3383667),(1064,563013731270230072),(1065,1058449279075868826),(1071,7651246166),(1072,102816753819802),(1079,3416435),(1082,14362534027),(1088,8633913992245169733770),(1091,16643465271),(1092,1445688469694529562),(1094,120960977617083),(1097,113257751429198),(1098,16242229475),(1100,129207784136843),(1102,1058466322848465038),(1107,932341891634348167),(1109,1058448728581857422),(1110,114363102445743),(1114,13651108582383788974135),(1115,2040035),(1118,986406529451647123),(1122,139102985822317),(1123,990912328639144083),(1124,3481963),(1126,130303873360014),(1127,103915594293390),(1129,96218677321870),(1132,11585073225236054728730),(1136,65977879126102),(1138,120409074057386),(1140,9298086821201158496334),(1141,932341339932147846),(1142,986402131404865678),(1148,120960977551507),(1149,9335169527061367455956),(1152,542281213413427157804422217866),(1154,114363102478511),(1155,120410952851598),(1157,125358889951436),(1158,136904500256972),(1159,1035924132972314758),(1161,125359158419656),(1162,113643749955257344492765209),(1163,129204361674891),(1165,113813011087535),(1180,1040445325188653191),(1183,8671005638774582501510),(1188,139102986346675),(1189,139104597270716),(1191,120410617782426),(1192,133056142303399),(1195,119859250946183),(1198,175930249510941),(1199,120409141239986),(1201,13356005721448725102666),(1202,145657470096019569166547312004427082432546),(1205,1139539913106481325),(1206,1139539913509298381),(1212,9298217483321558556876),(1214,3514711),(1219,792729753094414482),(1221,120960976576539),(1224,1089974476467503274),(1225,76171255918323485374070991),(1227,102814740168758),(1228,98967590600728),(1230,4612231017210325631005),(1239,1040428282691272873),(1240,103366643761299),(1241,932341341543014539),(1246,13355938164155175641165),(1248,133053592002706),(1249,1089973925570625682),(1251,8929215044004330766538),(1254,842269349062525062),(1255,130306826453197),(1256,134706416214162),(1257,4722636731286102032410),(1263,788210208669253766),(1270,138551150141612),(1272,1040445877025063113),(1273,15089945614031377539106),(1275,93696068076206599713513494),(1276,2434178864865653283477311055216692),(1280,1040445326933483655),(1283,109411845440759197577207819),(1288,12618090910408166268950),(1292,98416425255046),(1294,1089973925906169995),(1295,4722614207239979999254),(1299,932341341542989959),(1301,111829918476942290041921591),(1303,11437499272096421175334),(1304,120410684416142),(1305,8929210537655118545042),(1307,4722758326277017747481),(1309,127007553347719),(1316,103915594293383),(1319,1139539913509036205),(1320,842269349196808334),(1326,118209245298823),(1327,120409141239978),(1332,1139513522210095274),(1333,71032730812578761746538634),(1334,1058470170803527855),(1335,96218677297287),(1336,74962403921718345767469234),(1340,96768768532615),(1343,38689684993299542969016334),(1347,136353803870262),(1348,9150242661980829327447),(1350,120407731691654),(1351,8634058125027780444298),(1352,6936818041062713122950),(1353,4722848418062922276878),(1354,15235178663),(1355,128657693171867),(1358,139102919409811),(1359,108203104102101054196080678),(1360,8670996655768945770638),(1362,4746653365566915461945481910894726),(1366,9298276032309361516649),(1370,1116991675178483832),(1378,76171477310752275358351477),(1379,1062978719843836079),(1381,1026919682631073959),(1382,1089984367172657233),(1388,11437499272096421175318),(1389,1053941280395296874),(1390,846779546028318867),(1391,1026919682631098536),(1392,927840490828922958),(1393,792729753094529159),(1396,98967590600720),(1397,1035926881885814886),(1399,1324114368224616471),(1404,1711436585126035516),(1405,1058470171944280203),(1406,15680227917992938979370),(1409,113811198754843),(1414,1117005962520502327),(1415,1116991675178483769),(1422,8670987639219748421766),(1426,1035947767908229147),(1430,128658297176175),(1431,126456320352314),(1434,1035908187906162799),(1436,1058466873409659027),(1438,842257802512646278),(1439,1116995522328051832),(1440,103916332589228),(1449,1445688469694595114),(1457,1049465170840576134),(1459,927808049665204302)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2457009 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x58e09e816308a1 0x404194833303d9 0x15541ff81cd00ba 0x18ba02ec50104f2) (w 0x12ec3b241018306 0x31e2f580c6839b 0x108c16189f308de 0xc3c46484390412)) (q (w 0x61422982790a3a 0x27cc06341ed840e 0x11bc4fc8464818f 0x82421182c303da) (w 0x147418788c91072 0x81c0c2831b04f2 0x114c21c80370556 0x82413489648413))) (q (q (w 0xc5423281c70556 0x15ac18788390b56 0x81c0c2831b04f2 0x8262298439006e) (w 0x11b407584c10005 0x5409b400392fa 0xa3417c850f0362 0x11ec4b1836f00fa)) (q (w 0x9ac200875d0006 0x1c14350857704ce 0x1bc4be85890e9e 0xab4437830f1192) (w 0x81c0c2831b003a 0x4bc2298439006e 0xe2c7857f0de6 0x8d44de83c1081d)))) (q (q (q (w 0xc3c46484610006 0x10e406389f3006e 0x3a422986f3003a 0x1d3c0c086a102fa) (w 0x9d440687188007 0x64c46c8003058e 0x27cc063808b0256 0x1a84104817903da)) (q (w 0x9e428e874f0e0a 0x81c0c2831b003a 0x1d942298439006e 0x7140e940038de6) (w 0x7413c856b0006 0xe379876508a6 0x5c407f85b90375 0x9e42aa86db02f2))) (q (q (w 0x764438092802b 0x25411387f70381 0x33c0bb880b01fe 0x33c18c40378632) (w 0xdc36d406f80ce 0x1be0bc803780de 0x20340678015006d 0x1b04095801700de)) (q (w 0x1bcc0f181e50152 0xde02f8578802b 0x84404981c90db1 0x412037c7710ce2) (w 0x14f40df81370036 0x158c29787f30ffe 0x1fd404d895d092e 0x1dbc36c85b906b2))))) (q (q (q (q (w 0x1d2c34e84b910be 0x6e3ad82110ca2 0x5c00d845d00dd 0x29ba00dc6510ee2) (w 0x1f609e806f8216 0x225403e80b701c5 0x1f609e81fb1362 0x15b2063c4570631)) (q (w 0x15b2074c06100b6 0x43422640eb84ba 0x21d444c8816825f 0x1448784c107ea) (w 0x1afc02d813f122e 0x1b640e4803a8363 0x2cc2b6810b023e 0x5dc0bc882b10a6))) (q (q (w 0x19440ff86bf02e6 0x3343b485050362 0x1afc415813d10a6 0x10b4018411f83fe) (w 0x42c08d884505b2 0x1da2018c06504ba 0x1da20d8c76308a6 0xad42c4819d159a)) (q (w 0x6763d987170ec6 0xfa0f1c1cf037d 0x2a8439c41e582f2 0x7b63a680a90162) (w 0x53c01c80550265 0x207406481eb01de 0x89a01cc52b0ab2 0x46c54640558aca)))) (q (q (q (w 0x1ce40958aa102ee 0x1542ac803903d6 0x1d8c0f682bb0e9a 0x3aa01cc6bf00ce) (w 0x2a8444e8a310172 0xe41c882d50f52 0x114c3ad87630c66 0x1d340bc81e508aa)) (q (w 0x1dc4338820b0656 0x1d8a01cc6bf00ce 0xbc359845303da 0x1afc03386330306) (w 0x1da401c81730256 0x1bc433886bf00ce 0x5fc00d402f8ee2 0xd640b4401b82f6))) (q (q (w 0xc6422b87688073 0x1c5c19586330036 0x1dc4378820b005e 0x84c0d0401b8ce2) (w 0x15607286d8805f 0x211a064c1350335 0x2a3a072c2d9009e 0x13e1308509009e)) (q (w 0x3ae48d89510869 0x28da099c3e310bd 0x203432880ff02f2 0xcf40f5812b02ee) (w 0x72c11285630f36 0x1b6437881330d7e 0x53c0588670829f 0x12e43b785010de2)))))) (q (q (q (q (q (w 0x720a7c11f0ed2 0x14040a7871708ae 0x47c3b484b90ede 0x2314174401d8db2) (w 0x18cc56681830fea 0x14043288359039e 0x1c5c22b83a10ede 0x15b4090810c829f)) (q (w 0x53c0188297153a 0x47c36c801d0e72 0x1afc3a684b90036 0x246a00dc7690266) (w 0x7635f8a6d07e6 0x26c4017806706e5 0xc400e829b0ada 0x7635f801b027a))) (q (q (w 0x72c1128acd03b1 0x47c017837300b2 0x1dbc280801b0db2 0x1c5c22b86bf0972) (w 0xe7a017c769003a 0x1340d589491296 0xbc42981f71322 0x6c35f813d04fa)) (q (w 0x2b3434b402f803a 0xfd421b881502f2 0x115c0178a6d1036 0x1dbc280801d0e2e) (w 0x1da435f84b9023e 0x115c049401d8036 0x72c3d6833d0e2e 0x1da425c876f07ea)))) (q (q (q (w 0x1afc00e81630656 0x1f40ff86d90036 0x1afc00d801d02c6 0x26c19f8a1e8037) (w 0x4cc00b86330ca2 0x724328401d81fe 0x2344af882a805f 0x67439c80b50f0a)) (q (w 0x19c3d9809303fe 0x5d4023805901d2 0x6c35f802f003a 0x6c200ec6d9002e) (w 0x15401d401b8036 0x5c00e81790036 0x5c017803a8037 0x4743b486330306))) (q (q (w 0x6e36c801b0eb6 0x6a00ec48b0309 0x5e4186402f897e 0x11e00b82ac8063) (w 0x5c01d84bb0b71 0x192c22a86170306 0x185a01dc4c10c9e 0x16e4049404d8306)) (q (w 0x6a03ec01700ab 0x262c0da40e9897a 0x192a086c193018a 0x26c36b411d8432) (w 0xd6439d411f8c9e 0x4dc09c82f50c8e 0x4ce1d0838a8243 0x6a09bc3c10035))))) (q (q (q (q (w 0x4dc03a414f896e 0x4f43b28459097e 0xb6413e875d0256 0x4de00b825b00ca) (w 0x96c00280bb108d 0x11541b8416980ca 0x5a456384370ed6 0x4dc4c38179079a)) (q (w 0xb5c16d80070eba 0x4de00b825b00ca 0x136424484f10ee5 0x23242108477086e) (w 0x7fc14a82bd083a 0x64c1e08325002e 0x116425f86db0036 0x2a43ae8765152e))) (q (q (w 0x96c03282d904fa 0x255a0b4c0170de6 0x96c0328169113a 0x46c59f4137826e) (w 0x1fcc2dc81be82d3 0x5e407f82270ac6 0x1b6c0ff817302ee 0x7ec0bdc067002e)) (q (w 0x9e422a876a830b 0x62c0e08555002e 0x3fc36d817b03ee 0x5a4487811b0eba) (w 0x614059898702da 0x289c01b817682d3 0xde0c280b302d2 0x5a603380d1012a)))) (q (q (q (w 0xdc0bdc09b0ca5 0x46c09b872b0db6 0x92201bc169167e 0x1cea09bc6bb0ea2) (w 0x5a600b876514fe 0x18452488d31569 0x1aec0fd81370f6e 0x7ec00389c103fa)) (q (w 0x4dc4d88578826f 0x1560ff8054826f 0x5c01b82cb026e 0x4dc35d8248826f) (w 0x2ad209bc1fd0ea2 0x61635d81fb042a 0x26bc0bc80c70ed5 0x7fc09b80370e32))) (q (q (w 0x31e00b813d03f6 0x7ec55a8161012d 0x31c09e86bb03fa 0x25e09e81850516) (w 0x5e40fd81ff0631 0x4dc4d7876b08ae 0x4f401b8719012e 0x18459f4037802e)) (q (w 0x5a201bc037012f 0x4664af80c78232 0x4640468785018d 0x16402a80cf0e32) (w 0xdc03380cf012e 0x18d402d80610af2 0x9ec2e64055802e 0x31e00b82b4812f))))))) (q (q (q (q (q (q (w 0x4540c981c50079 0x45600b814c807b 0x6a08cc4870035 0x11ac1e241378f6e) (w 0x5a6240801a829b 0x88a0c2c0170451 0x11ac0cf419d802e 0x68600b84cc833f)) (q (w 0x132a0d8c017099d 0xbf400d41d9802e 0x7b6180801a83cb 0x6a104c46b0621) (w 0x121400d42158612 0x88e00b84de8433 0x892113c46b0985 0x11ac44a4225802e))) (q (q (w 0x8d600b82568453 0x23ea124c01704b1 0x5c038425788d6 0x96600b826c80e3) (w 0xa52130c01704f1 0x5c15e4267802e 0x9ae235867684d3 0x264a136c46b138d)) (q (w 0x5c50f427588d6 0x9ee2358a1c84f3 0xb22146c0171525 0x5c1724295802e) (w 0xab62358ac48557 0x17420d7c46b035d 0x5c48a42b588d6 0xb0e00b8410857b)))) (q (q (q (w 0xc92163c0170991 0x5c19442c9802e 0x22600b80888597 0x2702051c0170145) (w 0x5c05642d588d6 0xb5e00b8388815b 0x264216dc46b0b99 0x29c400d42e588d6)) (q (w 0xbe623589d085d3 0x17f2062c0170189 0x29c00d42fd802e 0x1ae00b806a814f) (w 0x14203ac01700e9 0x11ac0a04051802e 0xc0623589c28283 0x6a0dac0170369))) (q (q (w 0x11ac0cd40c18182 0xc262358a328337 0x292178c46b05e1 0x5c04940a5802e) (w 0x9be00b826e8127 0x51a187c0170675 0xc5a0a3c46b002e 0x11ac0b2431188d6)) (q (w 0xc5600b89d282cb 0x3aa064c46b0191 0x5c08640eb88d6 0x25e2358096802f) (w 0x1bba00dc1430035 0xb84122410d8f62 0x1ddc0af8293041a 0x96c2ef41438a86))))) (q (q (q (q (w 0xf041314245800a 0x1c42b1808884b7 0x5e41228b2d0527 0x12ec03081750f5a) (w 0xb8652e80bb0982 0x1cec44988e104c5 0xa8614282a0862f 0x2a7c1ca83930809)) (q (w 0xa8438886f70cc2 0x127c211431981b2 0xf040c1817f137a 0x199439986290422) (w 0xc660a980d90632 0x109c2118281093d 0x8441e0818302fe 0x1994399870b0c52))) (q (q (w 0x10140ec417f82a6 0xbcc23887110506 0x2b415080ef0462 0x17bc18b831902fe) (w 0x1e7c063858700e2 0x54c06c82691192 0x3be0808760815b 0xb34049812b015a)) (q (w 0x12ec054832d0146 0x1c42b180ff0982 0x16e40dd818f005e 0x154417080ff0976) (w 0x914017801f04ce 0x622056ca5d0176 0x4064558ac7119a 0x4041228b2d0159)))) (q (q (q (w 0x13041e682e1020e 0x2b60308a5d0176 0x261c4cb8031167d 0x1a1422d89cd0976) (w 0x2ec4758a6b0b52 0x2dc05680b301c6 0x4060568b3d0063 0x24c0e584bb006d)) (q (w 0x7fc04e803101a2 0x1dda083c1011362 0x202c083818f8982 0x41e080809d0062) (w 0x202c0ecc4c11659 0x732122c09d0062 0x41c12280930396 0x41e08089b103fe))) (q (q (w 0x158c25d80ef04dd 0x764083813d00e2 0xc4080809d1016 0x152077c107027a) (w 0x2cb425d80930396 0x7e40ff81078982 0x72c08741cd811a 0x7660e48092821f)) (q (w 0xf0413181130845 0x142c29d817f020a 0x17bc1638259091e 0x2cb413488c900e2) (w 0x44406a81530836 0x17ec0ed8128820b 0xd3c12f823d04e6 0x1ee400c810506a2)))))) (q (q (q (q (q (w 0x5bc0c58199037a 0x5e40fc8add0256 0x72c18681ff0146 0xbc0568785020e) (w 0x158c06884bb00aa 0x2cb4133855100e2 0x40404e880b0982 0x734077841b0062)) (q (w 0x344077841b1016 0x660188101013a 0x34420d880b0399 0xb2a051c031013a) (w 0x1541a781cb06a2 0x130425d8b2d16c6 0xc440580d1015a 0x6405183fd0836))) (q (q (w 0x7c080809d01de 0x206402d813a8033 0x17d200cc0310032 0x16c49f4031858a) (w 0x1fcc56c4005800a 0xf0457e409d8ac6 0xffc54f40a384d2 0x3be00f86a8815b)) (q (w 0x99a080c0190115 0x79a082ca110ffa 0xcc17e4015802a 0xbf41028032820f) (w 0x1cd433686ed0162 0x16fc05e81908227 0x71c29985130bce 0x2bbc0dd40bd838a)))) (q (q (q (w 0x139c4634129837a 0x54e07483ca8277 0x99a0bfc4570ddd 0x1f3418241bb883a) (w 0x76e05b827a839b 0x20a0eec20303b9 0x91605989b102de 0x8f410684530125)) (q (w 0x2b2c56d82430482 0x9140ff8213161e 0x2b2a106c1db01ba 0x3741ef80b30d76) (w 0xfd4106813d158e 0x12e40ed81090216 0xabc09d8ac6841b 0x1cdc0ad862884b3))) (q (q (w 0x11ec17a83370e16 0x1fcc2c08849037a 0x72c0ce815b8ac6 0x95a0cec0590d6a) (w 0x4cc14f8049047e 0x9641df819d0852 0x7fc0c5808d0312 0x76c05989b10c02)) (q (w 0xdc033813d02f2 0x38c4728a6a806f 0x1bc033803701c2 0x76c40a813d0f5a) (w 0xde106801f0972 0x1260bc80530619 0xad40d580cd03f1 0x14c04981ff0572))))) (q (q (q (q (w 0x16a41428684819b 0x2a405988130732 0x207422d804681c3 0x2cc07085a90d0a) (w 0x72c03380cc81c3 0x72c11240cd80aa 0x9840d5c56b033b 0x1240ba423f80a6)) (q (w 0x12e400f8037019a 0xa4a024c077041a 0x5d40bc8049019e 0x12e400f8037019a) (w 0x177a024c077041a 0x95e05d8b3f04ba 0x4e42cd856b0111 0x177c39d824705ea))) (q (q (w 0x96612b80d1012a 0x97e06880870265 0x9741fd81230831 0x97c12c41239476) (w 0x273425c81db04ae 0x97e059825e84b3 0x91c09081ab0b35 0x25412f81218bbe)) (q (w 0x2cc04180d103fe 0x12409189cd04b2 0x3340bb817502f2 0x7c1068037029a) (w 0x22c03b81db0972 0xd6417b82bc806f 0x20243c3855f0caa 0x8942b185650ace)))) (q (q (q (w 0x254090880f0722 0x20c06885b903fe 0x76c00f80670166 0x24e408581228093) (w 0x53402488eb019b 0x58a024c1db0972 0x48603387ad07ea 0x16e404984530ed5)) (q (w 0x3443b28a9103fe 0x19c0ed84b904ae 0x4840a68049019a 0x222024c4b900ee) (w 0x15ac0a5864f0306 0x99c1308249083a 0x3cc0b280530f0a 0x16c03080e100aa))) (q (q (w 0xa32066c18b00ee 0x1e143a4873105c6 0x2b7c5708ae915b6 0xbd40da40f382ca) (w 0x16a42ae848b08b6 0x3843e580970d0a 0x66406680f2812f 0x3840fc818b012e)) (q (w 0x1dc25c801f00aa 0xdc0248171027a 0x25e02d806100b2 0x204c0d9899d0f95) (w 0x7ec4d88055019b 0x5e40b580610972 0x87204bc037012e 0x2cc06640f38d76)))))))) (q (q (q (q (q (q (q (w 0x5e425c805501e6 0x25c030803702e2 0x3ce0298092819b 0x12e400f823f00a9) (w 0x25c0ff80cd027a 0xcc204bc0370092 0x7435340998132 0x38435d800f15b6)) (q (w 0x382007c1ff0132 0x3c52f81fb14d6 0x18425c83f500aa 0x5b40b7810900b6) (w 0x1cc1cb8340801f 0x3c03b405b81a6 0x3e01b8049012e 0x22ac2dc81ff01e5))) (q (q (w 0x7c403789de812f 0xb6a04cc0b3016e 0x16c01a829103ea 0x9342b288090abe) (w 0x8430080cf01a6 0x7fc0d4809702f2 0x874024809901a2 0x16e029807c806b)) (q (w 0x49c122806f01b9 0x16a03ec13d0f5a 0x16e01a807d0092 0x25e085824501b9) (w 0x25e04b88751031 0x8d439d818b12bd 0xfec1fe801f0596 0x1460828051048e)))) (q (q (q (w 0x8d40c580cb03f1 0x1dc2dc8051150e 0x1cea028c07d029a 0xc341288091050a) (w 0x2a405d80fd04de 0x15ac023881d01a2 0x254028409984c2 0x5e403e80770132)) (q (w 0x242028c09702ea 0x1f4028882f08b6 0x3c024803500b6 0x22c25c8035806e) (w 0x8f41ed8142806f 0x12607d80f50486 0x1fea028c1050e61 0xed41d1405b8742))) (q (q (w 0xf04210827d070e 0xbbc3a487450872 0x170c387815912f2 0x99c023806b0ffa) (w 0x26c028805b0d4e 0x1b440a483510c92 0x12ec575804900ee 0xf6c07d814f0972)) (q (w 0x90407c80f5047a 0x1f6108866880a3 0xe44028875105fe 0x3ec07c80f50d4e) (w 0x3e403e86a6812f 0x192203ec0fb01ea 0x9dc3a4409986b2 0x3a45758751161e))))) (q (q (q (q (w 0x14407d80f501f2 0x1a3c02e84a4819b 0x3341aa87490dfa 0x202403e8af90446) (w 0x1d4413380470b6e 0x2bac1c886a700a2 0x3ec07a80f901d2 0x192202ec0970da2)) (q (w 0x10fc05582ed03a2 0x1d4437e868f07a2 0x99c3c3874900a2 0x12c15682ff02ae) (w 0x1c84260802f15d6 0x1a9c028875100ba 0xe4407d80f901ea 0x1ba410381cc8097))) (q (q (w 0x1d144bc8ac70e62 0x115c229870f0116 0x130436880770e92 0xe44025804901d2) (w 0x1d441ef824107b6 0x3e407a86a700a2 0x39c334404b81f6 0x25e456387310dd2)) (q (w 0x1c3c04587450da2 0x12422b845301d2 0x1d441ef824107b6 0x3e407a86a700a2) (w 0xdc374404981f6 0xcb411380f91456 0x82c334405d80a2 0x7fc09582e50dd2)))) (q (q (q (w 0x1d1400e8439084a 0x170c35383db04ea 0x3e407a80fb008e 0x1f6121826d04fa) (w 0x2b1c09580170dd1 0x1cc403e826b0862 0x90c12083db00ba 0xab4025875107be)) (q (w 0x3d407d8267083a 0x144196804901f2 0x73c32440178116 0x1c842608aeb0156) (w 0xab41338787002e 0x1d4407c80f501f6 0x9da00bc04900a2 0x3d407d8b0f0132))) (q (q (w 0x1dc028875101f2 0x5c074802f15d6 0x1b4407d80f901ea 0x60c12640178e92) (w 0x114c130856b0c56 0x13ac0ff87450e92 0x12600b83df07c2 0x4ac19c81e90dd1)) (q (w 0x1240af843104fa 0xb7c07a83db01f6 0xf8427581ff047a 0x1cc43fd839107be) (w 0x28a00bc01700b6 0x54406340498872 0x1cdc22a87328097 0x1bac18786ee80a3)))))) (q (q (q (q (q (w 0x13a40cf883480b7 0x229c44084b5032e 0x28443a8aa10052 0x1fac18f83210196) (w 0x21c1a5820900ce 0xfa409c405d802e 0x2c943f987ff037e 0xb3411283150ac6)) (q (w 0xb0400f85b900b6 0x4f40748323029e 0x211c0bc81970256 0xa401588a702ee) (w 0x7b403b80a110ea 0x254033805d03ca 0xc7c190808705de 0x7e04580170fd6))) (q (q (w 0x282014c8eb0115 0x22b4045405b810e 0x1f600f834900bb 0x7c03e802300b5) (w 0x16e48d808a803f 0x242a03ec0170fd5 0x5c4864097802e 0x3600b800c8133)) (q (w 0x244a050c0170fb5 0x5c00440a3802e 0x2ae00b81a28013 0x16f2065c0171541) (w 0x5c09740cd802e 0x33e04d81e2802f 0x22d2069c1b70599 0x61a06ec2310466)))) (q (q (q (w 0x386118822f1606 0xe2a073c4bb0001 0x1c12079c3a10432 0x3a40a786ff0b22) (w 0x99a07ac233045a 0x3d607a80f98b6e 0x3d207dc1bb01b9 0x3d638186ff08aa)) (q (w 0x11ec38281b901cd 0x16dc20e859107e2 0x8cc11682670ffa 0x3d438184550462) (w 0x37407480e78dfe 0x62c0e140dd8bc6 0x178c07380e908f6 0x114c38082310466))) (q (q (w 0x37436f8703018e 0xa3c16940f58d5a 0x3c414d89b30f5a 0x152c02f8045064e) (w 0x11ec0c581f701ea 0x1b7c09e80e90236 0x115c38086f701ba 0x8cc2f180c708a6)) (q (w 0x1ab407387030462 0x61c05f86fa808b 0x2fe08d80a90a96 0x8c4117813d0c02) (w 0x66c534800c81bb 0x258c2a587071366 0x9a409588c90236 0x374380845300ea))))) (q (q (q (q (w 0x39c3818233045e 0x3635680450b0e 0x1c0409e80bf10a5 0x11ec437804708a6) (w 0x8bc006818b05aa 0x1ab438182310466 0x36022858701ce 0x17c14d80eb02ed)) (q (w 0x202fc6ad027e 0x1bec0708095013e 0x1c04032825d113a 0x19402f854a80cb) (w 0x1b7c07d84530e02 0x39c3568703001a 0x36022858712fa 0x2a405a81870df5))) (q (q (w 0x8bc00080951016 0x161c4be86ad0462 0x3407384c1008a 0x8dc17186228003) (w 0x8b400086f708ae 0x1142c48703045e 0x636380e701d2 0x22006c949033d)) (q (w 0x4f41b98a510d76 0x1dac15f86ee808b 0x6c202fc76d0dae 0x434049406587fe) (w 0x884405883a813f 0x85405a8132817f 0x286405f877681bb 0x2c003811901d2)))) (q (q (q (w 0x21417440bf842a 0x2fc00d82211016 0x214404984890116 0xac406e876d040e) (w 0x85405a838b0722 0x6e0a7802f0dde 0x1c017c137015d 0x2fe00580b50036)) (q (w 0x4dc05f81530181 0x2d410a801b000e 0xbf4337401b8016 0x6f405fc7f30ac6) (w 0x62c36b811f0392 0x37632787270dde 0x91c11c8059120d 0xe3c13e8097069e))) (q (q (w 0x162405a8715129e 0x286406e818f018e 0x25e04680070016 0x1c0058a1900ad) (w 0x25e04b80dd816a 0x1daa070c0b51015 0xe44337810f0972 0x58c114876d0dae)) (q (w 0x1e14463801b0116 0x2c046809701ba 0x2d40468133016a 0x460578010812f) (w 0x39e05a8097015d 0x3ae14a81b90271 0x11ec075880b05b9 0xe3c39382ef010e))))))) (q (q (q (q (q (q (w 0x25f4437827d117a 0xf04063804700ea 0x1b5c25c87590a86 0x2c07387610c36) (w 0x25c0fe812b0036 0x4d401b40e7816a 0x25c00d80b503fa 0xb3c12980a281d7)) (q (w 0xe3c1c6830300fa 0x37430d407d816a 0x2c03e829701d6 0x21c070407d816a) (w 0x5e412640878116 0x4340f3812b02e6 0x153c3f985590ac6 0x25444080ff0382))) (q (q (w 0x884005880b00ce 0x64c04580b5010e 0x38636b801b0dde 0x24c2a184c100f9) (w 0x21c05a80e10442 0x1f407382b080fb 0x38405a81f903fe 0x214c3c2407d81ba)) (q (w 0x2c03e808d0116 0x21e05a81f9016a 0x1f400589010115 0x47c02540dd816a) (w 0x1c034800f05ba 0x1c9c177801b0016 0x1f438a8011060e 0x57406e8a31016a)))) (q (q (q (w 0x3e04b808711ca 0x1b5c034c1c90c9d 0x1c9a043c00f013e 0x21c3bb811f0982) (w 0x2fc56c407d80fa 0x1b5c0e4801b00fa 0xbf2007c00f0dde 0x3c327401b813a)) (q (w 0x2c444482fc801f 0xdec09586ef021a 0x19bc3b581d5121e 0x3c39b8007029e) (w 0x1ddc2a180670c9e 0x6a03ec08b01d2 0x25e36b80878392 0x62c0b0832f02b5))) (q (q (w 0x4f442981ef077e 0x14c5358011006e 0x72400587150eee 0x19bc04b86ef0116) (w 0x1f439386d7023e 0x632008c00f0c9e 0x9fc11d8037026a 0x444058067010a)) (q (w 0x47c04b86ef0116 0x1c9c327800b000e 0x4603e866f001e 0x1bbc36b809b012d) (w 0x1c9c337801106be 0x1e03e864f000e 0x4340e480b1020d 0x1e02008c6ef0cde))))) (q (q (q (q (w 0x77c00840678982 0x1f4327800f0e6e 0x64033400f8dae 0x3c3774007800e) (w 0x72417e4007800e 0x193c0388563001f 0x4636b866f000e 0x7e40ff81d90dad)) (q (w 0x1bbc05980070c9e 0x6439340678022 0x72411a808b023e 0x193c033818b0dae) (w 0x1e00886ef000e 0x141a008c0010a91 0x273404540018002 0x12622a804880cf))) (q (q (w 0xa2a03ec4530159 0x75c0224085949e 0x6600c8034812f 0x2e40b3829911d9) (w 0x276229866c806b 0x38c01a8b391639 0x42056c8f9006a 0x233c04540118002)) (q (w 0x376440808a817f 0x22a070c0f9153d 0x18404540e7827a 0x72c4fb81a080c3) (w 0x3c61448a0681d7 0x2f2019c0330499 0xf04101879f083a 0x841348267059a)))) (q (q (q (w 0x20dc3b0830d007e 0x142a07ac6990e8e 0x115c2b840018002 0x10436b40f98d0a) (w 0x1c2c22b87368083 0x23643e1819c81f7 0x41e07f81c0820b 0xb22084c1710115)) (q (w 0xc3b9410b8582 0x43e00385708007 0x3e622b800701f1 0x22a08cc3730115) (w 0x2944045411b84f6 0x48e09a808a8243 0x1cea093c20703b1 0x214c045412f9422))) (q (q (w 0x116022808a826b 0x15443fe80eb02b1 0x26c03540eb8f0e 0xf610f803c80d7) (w 0x3ae3fe80eb025d 0xbc2097c1dd0499 0x150c023886f0082 0xfc01e81d28083)) (q (w 0x11c2ac80710ac6 0x27604e866e8273 0x412094c49d0251 0x604094413d840a) (w 0x22a09fc2030402 0x27c2056c0ad1402 0xa5c05680a30142 0x4fe09f819c815b)))))) (q (q (q (q (q (w 0x50e15881cb0005 0x64c18681cb027d 0x1d6439f86910da6 0x99c2a880710ac6) (w 0x108c1548074827f 0x172c2f5819103c2 0x107410082030a26 0x554211407584ce)) (q (w 0x444070412d825a 0x24c1668075022e 0x5d404540758782 0x144c2f582c281c3) (w 0x71c0c08184822f 0x1d409680bc8293 0x4e43b340758782 0x1d407a40bd8e86))) (q (q (w 0x135c4e784e880eb 0x11dc23d848905de 0x1a5418986a481eb 0x1c6206dc0d701b6) (w 0x5fc370412d96ce 0xc61cb80308297 0x5363b584570e31 0x54616c87e3121d)) (q (w 0x193c06783e90071 0x4b4032403988aa 0x1c543888719161a 0x16002808a80cb) (w 0x2c05c829d0611 0x1c6447481f28017 0xadc48240b98e22 0xa5c00b842f12f2)))) (q (q (q (w 0x4b6469808a802f 0x22a0a9c5df0115 0x2a440454155930e 0x56653c808a82af) (w 0x22a0adc23b0115 0x2064045415d95f6 0x26004808a82bf 0x22a042c0850115)) (q (w 0x2b8c0454165949e 0x25e04b808a82cf 0x22a0b5c2fb0115 0xcc4045416382c6) (w 0x5be453808a82db 0x22a064c0c90115 0x1bc045405580aa 0x6600c808a80df))) (q (q (w 0x1da045c1510115 0x1fc3f987ff0072 0x41411280a90ac6 0x5e4070407f8396) (w 0x155451782cd01fe 0x80408b415184c2 0x24c2f7818102fa 0x45e0e58071061a)) (q (w 0x32c045812b1065 0xebc377408b852e 0x1862065cb2f061a 0xc3417e866f0306) (w 0x1c42b180cb0396 0x1fcc3ff803882e3 0xbf403f85630c0a 0x1c59a866f0f62))))) (q (q (q (q (w 0x1ddc0e5800508aa 0x4ac09280ce8073 0x2c9408281eb10be 0x158c3f9879b0116) (w 0xe43258829033a 0x32c0b88777066a 0x158c17e86728073 0x6942dc807f80e2)) (q (w 0x12ec01cc0390de6 0x32e1d782cc8117 0x11da019cb250065 0x1902067c3d907a6) (w 0x18e2092c0cb0392 0x72401e8021040a 0x5ce09286ee82e3 0x2b640c1809b0c2d))) (q (q (w 0x5c41308555059a 0x33c130851d0836 0x5c6133841d0326 0x43c030806902a1) (w 0x1dc0b98171000a 0x105c26940698116 0xbac2538b41042e 0x2641de80ab019a)) (q (w 0x1a4036877712da 0x53c11481650072 0x60c31b40698072 0x76401d406d859a) (w 0x2cbc092403b8582 0x4e432a408b8dde 0x54420e81c9019e 0xca04cc19304ce)))) (q (q (q (w 0x19ba019c45500c6 0xbd4019876d0062 0x1dc04c80510582 0x106c19a80170976) (w 0x64c01c822900d2 0x72432a40178116 0x33c09c876d00da 0x5c3bb8267083a)) (q (w 0x1a420d808b0326 0x76200bc039029e 0xb32018c6550582 0x2c408240338306) (w 0x14626080168073 0x3ac0c185670111 0x1b8c320809b0c42 0x2b4377805100ee))) (q (q (w 0x204065814b002e 0x35409440638dde 0x28bc10182010222 0x9842aa8093059a) (w 0x64c133841d019e 0xf4350812e80d3 0x1a40e581c7038a 0x147420e80cf0272)) (q (w 0x1c413082670ac6 0x26c321403d8326 0x1b60e586610036 0x1bc0ce812b16a5) (w 0x1b422b80f90f62 0x1dc00580ad029a 0x26c043400b8326 0x4f204cc6470cca))))))))) (q (q (q (q (q (q (q (w 0x26c02b86390152 0x25f42ca40ab812a 0x2b6400d85530c72 0x6a04cc0990156) (w 0x6e04c867302f6 0x115c3d880390cdd 0x6c0a680fb00da 0x221c20d83e3007a)) (q (w 0x106c031803d0016 0x14403b801707c6 0x2c07480168017 0x2c25c80168017) (w 0x5e05a80568017 0xe0c3e283c101e9 0xb2402d8829040a 0x15c01480a9005a))) (q (q (w 0x3fc0e08095002e 0x15541b5803501ba 0x150c133841d04c2 0xcd415d81930016) (w 0xac1a6804e802f 0x39406280a900ae 0xcd400b816b0256 0x1d7200bc00b0a86)) (q (w 0x804000401b827e 0x354081807902fa 0x28bc56c82cd0126 0x64c06782610aaa) (w 0x158c0a48267083a 0xb6078800180e2 0x16dc34c80750eb1 0x64c06780470b86)))) (q (q (q (w 0xe62a18267083a 0x41a01ec0a90215 0xd402b80dd012a 0x19b2027c00b066a) (w 0x192a007c64d001e 0xf04028c0690392 0x158c1d080f5001e 0x150c133841d00e2)) (q (w 0x3e04581930016 0x9842aa803d009d 0x22c0c9800b0a86 0x9c316403d801e) (w 0x50c01640278ebe 0x11ec02385c30172 0x150c133841d0782 0x2016c1930016))) (q (q (w 0x1c6c32a80f10392 0xf0423d80470b86 0x13e0c98267083a 0x13c093804d007d) (w 0x3c01e80bd004e 0xf6045800b0a86 0xf43b681270c9d 0x2c2a1808b001e)) (q (w 0x5e00b808a801f 0x5c0b580c30061 0x64c007800b0a86 0x176c08940178116) (w 0x26c32640318016 0xc425d807700f6 0x25f438987570e6a 0xc60058543018e))))) (q (q (q (q (w 0x40c13280f1049d 0x1f42c882770002 0x14dc2f381910396 0x170c2db850b0a66) (w 0x158c0a480cf008e 0x10741e0847b00e2 0x80c100819304ce 0x1a2c12d8682807b)) (q (w 0x54164403f81ae 0x14740388563033a 0x560c9800b04c2 0xcb4203824b0281) (w 0x6c01f8015007a 0x170c133841d0b6e 0x64c0058543008e 0x3c41738000802b))) (q (q (w 0x12ec03b8141080e 0x99c20e83c108f6 0x60c980470b86 0x150c018801500a2) (w 0x3c045801709aa 0x4340ce40158016 0x135400a87610072 0x2c2a180710ac6)) (q (w 0xb400d40158116 0x9a00dc00b0a86 0x5c05e801b0002 0x2c2a18015001e) (w 0xec02040018116 0x150c00780150002 0xb8c18e40018016 0x32a007c1a7054a)))) (q (q (q (w 0x200ac6ef0102 0x1a200ac0150972 0x5425c83e3110e 0x21c04e40158002) (w 0x1dc326809b002f 0x193c08f80168037 0x130403b801b08a6 0x2c00a82550002)) (q (w 0x49200ac14f0003 0x5e377800b04aa 0x45a00dc3ff022d 0xc0e98753155a) (w 0x17c06d80010286 0x2c2a180710ac6 0x195c00d4003802e 0x1fc04f88290cce))) (q (q (w 0x158c2dc809305fa 0x5c074854300e2 0x54005800109aa 0x407480028017) (w 0x607780150016 0x192a001caa5108d 0x2e321864700f6 0x418083830019)) (q (w 0x26c4046813a801b 0x2006c001001a 0x39c00040158426 0x6e09b8000802f) (w 0x2013c0bb0001 0x2cc000402d816e 0xe60fb80008063 0x201dc1fb0001)))))) (q (q (q (q (q (w 0x7f4000403d83f2 0x1060918000807f 0x2023c1f10001 0x2044000404f92d6) (w 0x16e4d8800080a3 0x202fc11b0001 0x37c0004063874a 0x1b6090800080d3)) (q (w 0x203ac8610001 0x23c000407982ae 0x1f60af800080f7 0x203fc2e50001) (w 0x2bc0004081826a 0x22e4468000810f 0x2042c0850001 0xeac000408f8232))) (q (q (w 0x20e04180008127 0x204cc3010001 0x304000409d92be 0x2ae0cd8000813f) (w 0x204bc0970001 0xc2c000402f805e 0x2be0b18000815b 0x2058c16d0001)) (q (w 0x1aec00040b38192 0x15602a8000816b 0x2033c0670001 0x6400040b78202) (w 0xde01b80008033 0x22000c0450001 0x29430f4009825a 0x1b400440458dae)))) (q (q (q (w 0xdfc0b74009816a 0xbe415c40a5835a 0x1b3412d86c8816b 0x226403140b98da6) (w 0x16c05a80388177 0x2ec02f806280b7 0x62c01e40b58452 0x30605b8226817b)) (q (w 0x1401780610001 0x3162a182cc8187 0x6c0ac81790b72 0xd402b801f013e) (w 0x13ba00dc0c30796 0x51410d82a30566 0xd619a8a8f016e 0x2a3c01a84b5041d))) (q (q (w 0x2dc19a8003014a 0x54c0158002806b 0xcd405680570002 0x2d40614003816e) (w 0x26c13c402b8006 0x1ec0b4815c813f 0x4240b080b080f7 0x3cc03d802f004a)) (q (w 0x5c00080870102 0x1cf402487348003 0x1b52012c7370e66 0x7436b402f8172) (w 0x7636d86d50dba 0x185a024c1ff0179 0x47c04d86530262 0x1dc08f822b00f7))))) (q (q (q (q (w 0x18ea058c0710bde 0x26c028807d00c2 0x7fc1124051812a 0x6f40c5809d00fb) (w 0x15ac2aa85b900a2 0x1dc07780a704c2 0x400d8b2d016e 0xe2000c0270182)) (q (w 0x13c05f80af152a 0x23c04983850312 0xcd400b809700d2 0x2940bc80c48037) (w 0x16e401880290036 0xa600080ad0006 0x7fc010809f0239 0x1a407f8a950072))) (q (q (w 0x38c0aa806102f2 0x3bc06180630062 0x2dc03b8017000a 0x601480010182) (w 0xf2010c22b0dad 0x840de818b00fa 0x15542f785b90162 0x2dc13080710ad6)) (q (w 0xe60148001165a 0x18ec544806b0ac1 0x3840bc8088809f 0x1dc03d81bf01fe) (w 0x8413085550ad6 0x18403885ef0b72 0x16e40108065009e 0x2dc03b80710bde)))) (q (q (q (w 0xb40148001165a 0x27b2000c0390062 0x2140438081001a 0x10d4021814f0056) (w 0x3600b8001116e 0x34013801b0175 0x160008005116e 0x1e410e8075035d)) (q (w 0x28c02e802304e2 0x1b404581330142 0xc02b814f003e 0x132001c001066a) (w 0x7fc006c24d03b2 0x3bc0468007007a 0x15ac02f878505b6 0x53c05b8b2d04c2))) (q (q (w 0x5e00280030002 0x7240ec80490229 0x18406880950016 0x2640958067005e) (w 0x2324063897d00ee 0x2cb405b801704d2 0x11200dc0050006 0x2540ff800b03b2)) (q (w 0x31c4be80d10106 0x34017400b965a 0xfc01e812b03fe 0x9a446482610ad6) (w 0x3c0a0400d965a 0x2c02c800d0316 0x31c2c4801b000e 0x5c5968267083a))))))) (q (q (q (q (w 0x2dc03b8003000a 0x190a001c001029e 0x192a003c09103b2 0x1cc04d80d3052a) (w 0x9417a82d70096 0x11c0bc80350a86 0x3bc12380a50256 0x54c0ad816b029e)) (q (w 0xb405480b700ee 0xc0008005004e 0xf0417a82aa8017 0x2cb4388870b0e26) (w 0x18a41738032801b 0xd4c008400f8e6e 0xa9c143864d06ae 0xb5c1cc82a105a2))) (q (q (w 0x654006800f05ea 0x4c244814701b2 0x4ac02380670572 0x9a4464897d0062) (w 0x2a4063858701fa 0x9c133841d0622 0xc002800b165a 0x3605980b700ee)) (q (w 0x266431d817902cd 0x7fc00a81d9049a 0x34130856b00b6 0x3f4018802d0166) (w 0x9c05480c70b0e 0xc002800b165a 0x1ca006c0b700ee 0x3e16b8399050a)))) (q (q (q (w 0x1cf433282e712b9 0x31c2c38007001e 0x3f400682610ad6 0x31c2c380a900ee) (w 0xc013800b165a 0x2001c0b7000a 0x422000c003029e 0x72001c16107ea)) (q (w 0x240ff8055033a 0x6407440058076 0x260008041000f 0x2e19a80bf0075) (w 0x2ac057800300fd 0x400480b7006e 0x1c42b180048007 0x2c055800300a6))) (q (w 0x400480b7006e 0x1a001c00101d2 0xe000800301ee 0x4020806f01d9) (w 0xc0038031005a 0x84b90002 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1981 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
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
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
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
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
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
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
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
  intro h23 h31 h32 h59 h61 h79 h80 h91 h95 h97 h111 h112 h119 h120 h123 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u78 := (R u112 (R u80 (R u79 Z807 79) 80) 112)
  have u76 := (R u112 (R u80 (R u79 Z810 79) 80) 112)
  have u72 := (R u112 (R u80 (R u79 Z812 79) 80) 112)
  have u96 := (R u112 (R u80 (R u79 Z813 79) 80) 112)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2457009 := ⟨⟨⟨⟨⟨(R u1 Z8 1),(R u32 Z1501 32),Z2653,Z3874⟩,⟨(R u65 Z437 65),Z1855,(R u123 Z2952 123),Z3991⟩,⟨Z926,Z2096,(R u63 Z3269 63),Z4093⟩,⟨(R u32 Z1200 32),Z2309,Z3680,(R u32 Z1200 32)⟩⟩,⟨⟨(R u65 Z117 65),(R u32 (R (R Z1627 u16 16) u31 31) 32),(R Z2721 u61 61),(R Z3902 u72 72)⟩,⟨(R (R Z562 u76 76) u91 91),(R Z1901 u97 97),Z2994,Z4013⟩,⟨(R u82 Z1008 82),(R u98 Z2151 98),Z3395,Z4117⟩,⟨Z1288,(R u112 Z2358 112),Z3737,Z1288⟩⟩,⟨⟨(R u65 Z221 65),(R u98 Z1740 98),Z2768,(R Z3924 u76 76)⟩,⟨(R Z669 u78 78),Z1982,(R u127 (R u123 Z3061 123) 127),(R Z4032 u23 23)⟩,⟨Z1069,Z2198,Z3510,Z4142⟩,⟨(R (R Z1367 u31 31) u59 59),Z2499,Z3801,(R (R Z1367 u31 31) u59 59)⟩⟩,⟨⟨(R u79 Z343 79),(R Z1796 u97 97),Z2878,(R Z3949 u78 78)⟩,⟨(R u82 (R u65 Z864 65) 82),Z2017,(R Z3201 u61 61),Z4053⟩,⟨(R u82 Z1113 82),(R u112 Z2254 112),Z3613,(R Z4158 u120 120)⟩,⟨Z1452,(R u98 (R u82 Z2587 82) 98),Z3839,Z1452⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1507,Z2664,Z3880⟩,⟨(R u65 Z449 65),Z1868,Z2965,Z3996⟩,⟨Z950,Z2109,Z3318,Z4103⟩,⟨(R (R (R Z1234 u72 72) u96 96) u120 120),(R Z2324 u111 111),Z3686,(R (R (R Z1234 u72 72) u96 96) u120 120)⟩⟩,⟨⟨(R u65 Z128 65),(R u32 (R (R Z1631 u16 16) u31 31) 32),Z2732,(R Z3908 u72 72)⟩,⟨Z618,(R u34 Z1911 34),Z3004,(R (R Z4017 u23 23) u91 91)⟩,⟨Z1021,(R u98 Z2161 98),Z3451,Z4121⟩,⟨(R u82 Z1319 82),(R u112 Z2369 112),Z3752,(R u82 Z1319 82)⟩⟩,⟨⟨(R u65 Z233 65),Z1751,Z2787,(R Z3933 u76 76)⟩,⟨(R Z695 u16 16),Z1988,(R Z3092 u59 59),(R Z4038 u91 91)⟩,⟨Z1075,Z2211,Z3559,(R Z4146 u120 120)⟩,⟨(R u32 Z1400 32),Z2525,Z3816,(R u32 Z1400 32)⟩⟩,⟨⟨(R Z349 u72 72),(R u34 Z1811 34),Z2884,(R Z3954 u78 78)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u112 Z2039 112),(R (R Z3224 u125 125) u128 128),Z4058⟩,⟨Z1156,(R Z2273 u76 76),Z3617,(R Z4162 u120 120)⟩,⟨(R (R Z1470 u31 31) u61 61),Z2613,Z3848,(R (R Z1470 u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u32 Z1516 32),Z2673,Z3884⟩,⟨Z471,Z1880,Z2971,Z4005⟩,⟨(R u18 Z971 18),(R Z2116 u97 97),Z3327,Z4108⟩,⟨Z1247,Z2329,Z3716,Z1247⟩⟩,⟨⟨Z146,(R u34 (R u1 Z1668 1) 34),(R (R Z2748 u119 119) u125 125),(R (R Z3914 u72 72) u120 120)⟩,⟨Z628,(R u98 Z1936 98),Z3015,(R Z4023 u23 23)⟩,⟨(R Z1044 u23 23),Z2177,Z3489,Z4126⟩,⟨Z1337,(R u63 Z2399 63),Z3773,Z1337⟩⟩,⟨⟨Z249,Z1777,(R Z2805 u120 120),(R Z3937 u76 76)⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R Z2006 u111 111),(R u123 Z3100 123),(R Z4043 u91 91)⟩,⟨(R u18 Z1083 18),Z2223,Z3575,Z4150⟩,⟨Z1410,Z2541,Z3827,Z1410⟩⟩,⟨⟨(R Z379 u16 16),(R u98 Z1828 98),Z2922,(R Z3958 u78 78)⟩,⟨(R u82 Z906 82),Z2065,(R Z3228 u125 125),Z4062⟩,⟨(R (R Z1177 u95 95) u119 119),Z2287,Z3633,Z4166⟩,⟨Z1481,(R Z2620 u59 59),Z3859,Z1481⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z1549 u78 78) u96 96),(R Z2699 u120 120),(R (R Z3896 u72 72) u78 78)⟩,⟨Z520,Z1893,Z2989,(R Z4009 u120 120)⟩,⟨Z995,(R u34 Z2131 34),Z3335,Z4112⟩,⟨Z1267,Z2348,Z3722,Z1267⟩⟩,⟨⟨(R u1 Z200 1),(R u98 Z1735 98),Z2755,(R (R Z3918 u76 76) u78 78)⟩,⟨(R u79 Z659 79),(R u98 Z1948 98),(R u127 (R u123 Z3049 123) 127),(R Z4028 u23 23)⟩,⟨Z1058,(R Z2191 u59 59),Z3496,Z4130⟩,⟨Z1355,(R u112 (R u80 Z2476 80) 112),Z3789,Z1355⟩⟩,⟨⟨Z300,Z1789,(R u63 Z2817 63),(R Z3942 u78 78)⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z2010 u111 111) u119 119),Z3195,(R Z4047 u91 91)⟩,⟨(R u18 Z1095 18),Z2233,Z3591,(R Z4154 u120 120)⟩,⟨(R (R (R Z1441 u76 76) u91 91) u96 96),(R u34 (R u18 Z2561 18) 34),Z3832,(R (R (R Z1441 u76 76) u91 91) u96 96)⟩⟩,⟨⟨(R u1 Z421 1),(R u98 Z1839 98),(R (R Z2935 u59 59) u61 61),(R Z3982 u23 23)⟩,⟨(R u82 Z912 82),Z2086,(R u63 (R (R (R Z3247 u31 31) u59 59) u61 61) 63),Z4081⟩,⟨Z1182,(R Z2300 u61 61),Z3642,Z1182⟩,⟨(R (R Z1496 u95 95) u125 125),(R u123 Z2640 123),Z3864,(R (R Z1496 u95 95) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u32 Z1502 32),Z2654,Z3875⟩,⟨(R u65 Z443 65),Z1860,(R u123 Z2953 123),Z3993⟩,⟨Z937,Z2097,(R u63 (R u32 Z3271 32) 63),(R Z4095 u120 120)⟩,⟨(R u32 Z1202 32),Z2311,Z3682,(R u32 Z1202 32)⟩⟩,⟨⟨(R u65 Z125 65),(R u32 (R Z1628 u31 31) 32),(R Z2722 u61 61),(R Z3904 u72 72)⟩,⟨Z574,(R Z1903 u97 97),Z2997,Z4014⟩,⟨(R u82 Z1009 82),(R u98 Z2154 98),Z3399,Z4118⟩,⟨(R u18 Z1293 18),Z2361,Z3738,(R u18 Z1293 18)⟩⟩,⟨⟨(R u65 Z227 65),(R u98 Z1742 98),Z2776,(R Z3928 u76 76)⟩,⟨Z678,Z1983,(R u123 (R Z3068 u91 91) 123),(R Z4033 u23 23)⟩,⟨Z1070,(R u123 Z2199 123),Z3521,Z4143⟩,⟨Z1394,Z2511,Z3803,Z1394⟩⟩,⟨⟨(R u79 Z344 79),Z1799,Z2880,(R Z3950 u78 78)⟩,⟨(R u82 (R u65 Z866 65) 82),Z2021,Z3220,Z4054⟩,⟨(R u82 Z1115 82),(R u112 Z2255 112),Z3614,Z4159⟩,⟨Z1455,Z2594,Z3840,Z1455⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1510,Z2665,Z3881⟩,⟨(R u65 Z450 65),Z1872,Z2966,Z3997⟩,⟨Z962,(R Z2112 u97 97),Z3321,Z4104⟩,⟨Z1235,(R (R Z2325 u111 111) u125 125),Z3688,Z1235⟩⟩,⟨⟨(R u65 Z129 65),(R u32 (R Z1632 u16 16) 32),Z2736,(R Z3911 u72 72)⟩,⟨Z624,(R u34 Z1916 34),Z3010,(R Z4018 u23 23)⟩,⟨Z1023,Z2166,Z3452,Z4122⟩,⟨(R u82 Z1323 82),(R Z2380 u78 78),Z3756,(R u82 Z1323 82)⟩⟩,⟨⟨(R u65 Z237 65),Z1763,Z2788,(R Z3934 u76 76)⟩,⟨(R u80 (R u79 Z751 79) 80),Z1991,(R Z3093 u59 59),(R Z4039 u91 91)⟩,⟨Z1076,(R u123 Z2212 123),Z3564,Z4147⟩,⟨(R u32 Z1401 32),(R Z2537 u97 97),Z3817,(R u32 Z1401 32)⟩⟩,⟨⟨Z360,(R u34 Z1813 34),Z2912,(R Z3955 u78 78)⟩,⟨(R u82 Z901 82),(R u112 Z2042 112),(R (R Z3225 u125 125) u128 128),Z4059⟩,⟨Z1158,Z2276,Z3619,(R Z4163 u120 120)⟩,⟨(R (R Z1471 u31 31) u61 61),(R Z2615 u59 59),Z3849,(R (R Z1471 u31 31) u61 61)⟩⟩⟩,⟨⟨⟨Z88,Z1533,Z2693,Z3885⟩,⟨Z472,Z1881,Z2972,Z4006⟩,⟨(R u18 Z974 18),Z2117,Z3328,Z4109⟩,⟨Z1248,Z2336,Z3718,Z1248⟩⟩,⟨⟨Z147,(R u34 (R u1 Z1669 1) 34),(R (R Z2750 u119 119) u125 125),(R Z3915 u72 72)⟩,⟨(R u79 Z656 79),(R u98 Z1937 98),Z3016,(R Z4024 u23 23)⟩,⟨(R Z1046 u23 23),Z2179,Z3491,Z4127⟩,⟨Z1343,(R (R Z2404 u15 15) u48 48),Z3774,Z1343⟩⟩,⟨⟨Z261,Z1778,(R u63 Z2808 63),(R Z3938 u76 76)⟩,⟨Z830,(R Z2007 u119 119),(R Z3123 u128 128),(R Z4044 u91 91)⟩,⟨(R u18 Z1087 18),Z2227,Z3578,Z4151⟩,⟨(R u32 Z1411 32),(R u34 (R u18 Z2551 18) 34),Z3828,(R u32 Z1411 32)⟩⟩,⟨⟨Z406,(R u98 Z1829 98),Z2932,(R Z3959 u78 78)⟩,⟨(R u82 Z907 82),Z2070,(R u63 Z3234 63),Z4063⟩,⟨(R (R Z1179 u95 95) u119 119),Z2289,Z3635,Z4167⟩,⟨Z1490,(R u123 Z2634 123),Z3860,Z1490⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z1550 u78 78) u96 96),Z2700,(R Z3899 u72 72)⟩,⟨Z522,Z1894,Z2990,(R Z4010 u120 120)⟩,⟨(R u82 Z997 82),(R u34 Z2134 34),Z3337,Z4113⟩,⟨Z1280,Z2349,Z3724,Z1280⟩⟩,⟨⟨(R u1 Z205 1),(R u98 Z1736 98),Z2756,(R Z3921 u76 76)⟩,⟨(R u79 Z660 79),Z1958,(R u127 (R u123 Z3050 123) 127),(R Z4029 u23 23)⟩,⟨Z1063,(R Z2193 u59 59),Z3498,Z4131⟩,⟨(R (R Z1363 u31 31) u59 59),(R u112 (R u80 Z2479 80) 112),Z3791,(R (R Z1363 u31 31) u59 59)⟩⟩,⟨⟨(R u79 Z340 79),Z1790,(R u63 Z2820 63),(R (R Z3943 u23 23) u78 78)⟩,⟨(R u18 (R u1 Z840 1) 18),Z2011,(R Z3198 u61 61),(R Z4048 u91 91)⟩,⟨(R u82 Z1103 82),Z2239,Z3593,Z4155⟩,⟨(R (R (R Z1443 u76 76) u91 91) u96 96),(R u98 (R u82 Z2577 82) 98),Z3833,(R (R (R Z1443 u76 76) u91 91) u96 96)⟩⟩,⟨⟨(R u1 Z423 1),Z1850,(R (R Z2938 u59 59) u61 61),(R Z3983 u91 91)⟩,⟨(R u82 Z914 82),Z2091,(R u63 Z3265 63),Z4083⟩,⟨(R u32 Z1196 32),(R Z2301 u61 61),Z3644,(R u32 Z1196 32)⟩,⟨(R (R Z1497 u95 95) u125 125),(R Z2643 u119 119),Z3866,(R (R Z1497 u95 95) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u32 Z1503 32),Z2655,Z3876⟩,⟨(R u65 Z446 65),Z1866,(R u123 Z2954 123),Z3994⟩,⟨(R Z940 u23 23),Z2102,(R u63 (R u32 Z3273 32) 63),Z4099⟩,⟨(R (R (R Z1232 u72 72) u96 96) u120 120),Z2320,Z3683,(R (R (R Z1232 u72 72) u96 96) u120 120)⟩⟩,⟨⟨(R u65 Z126 65),(R u32 (R (R Z1629 u16 16) u31 31) 32),(R Z2724 u61 61),(R Z3906 u72 72)⟩,⟨(R Z588 u16 16),Z1905,Z2998,Z4015⟩,⟨(R u82 Z1010 82),(R u98 Z2157 98),Z3434,Z4119⟩,⟨Z1311,Z2363,Z3739,Z1311⟩⟩,⟨⟨(R u65 Z231 65),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2778,(R Z3929 u76 76)⟩,⟨Z680,Z1984,Z3071,(R Z4034 u91 91)⟩,⟨Z1072,(R u123 Z2204 123),Z3524,Z4144⟩,⟨(R u32 Z1395 32),Z2512,Z3806,(R u32 Z1395 32)⟩⟩,⟨⟨Z345,(R u34 Z1801 34),Z2881,(R Z3951 u78 78)⟩,⟨(R u18 Z890 18),Z2027,Z3222,Z4055⟩,⟨(R u82 Z1120 82),(R u112 Z2261 112),Z3615,Z4160⟩,⟨Z1464,Z2598,Z3841,Z1464⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u32 Z1512 32),Z2670,Z3882⟩,⟨(R u65 Z452 65),Z1874,Z2968,Z3998⟩,⟨(R Z967 u91 91),(R Z2114 u97 97),Z3324,Z4106⟩,⟨Z1236,(R (R Z2326 u111 111) u125 125),Z3697,Z1236⟩⟩,⟨⟨(R u65 Z130 65),(R u34 (R u1 Z1663 1) 34),Z2745,(R Z3912 u72 72)⟩,⟨Z626,(R u34 Z1922 34),Z3012,(R Z4020 u23 23)⟩,⟨Z1032,Z2170,Z3458,Z4123⟩,⟨(R u82 Z1325 82),(R u63 Z2394 63),Z3763,(R u82 Z1325 82)⟩⟩,⟨⟨(R u65 Z238 65),Z1764,Z2799,(R Z3935 u76 76)⟩,⟨(R u80 (R u79 Z752 79) 80),Z1997,(R Z3094 u59 59),(R Z4040 u91 91)⟩,⟨(R u18 Z1077 18),(R u123 Z2216 123),Z3572,Z4148⟩,⟨Z1403,(R Z2538 u97 97),Z3823,Z1403⟩⟩,⟨⟨(R Z374 u16 16),(R u98 Z1826 98),Z2920,(R Z3956 u78 78)⟩,⟨(R u82 Z902 82),(R (R Z2060 u72 72) u120 120),(R (R Z3226 u125 125) u128 128),Z4060⟩,⟨Z1161,Z2277,Z3620,(R Z4164 u120 120)⟩,⟨(R (R Z1473 u31 31) u61 61),(R Z2616 u59 59),Z3854,(R (R Z1473 u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1535,(R Z2695 u120 120),Z3886⟩,⟨Z512,Z1886,Z2977,Z4007⟩,⟨(R u18 Z981 18),(R u34 Z2122 34),Z3331,(R Z4110 u120 120)⟩,⟨Z1251,Z2338,Z3719,Z1251⟩⟩,⟨⟨Z158,(R u34 Z1719 34),(R (R Z2752 u119 119) u125 125),(R Z3916 u72 72)⟩,⟨(R u79 Z657 79),(R u98 Z1942 98),Z3017,(R Z4026 u23 23)⟩,⟨Z1051,Z2183,Z3493,Z4128⟩,⟨Z1344,(R u112 Z2472 112),Z3784,Z1344⟩⟩,⟨⟨Z262,Z1779,(R u63 Z2811 63),(R Z3939 u76 76)⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z2008 u111 111) u119 119),Z3177,(R Z4045 u91 91)⟩,⟨(R u18 Z1089 18),Z2231,Z3579,Z4152⟩,⟨(R u32 Z1413 32),(R u34 (R u18 Z2557 18) 34),Z3829,(R u32 Z1413 32)⟩⟩,⟨⟨(R u1 Z417 1),(R u98 Z1836 98),(R (R Z2933 u59 59) u61 61),(R Z3960 u78 78)⟩,⟨(R u82 Z909 82),Z2076,(R u63 Z3235 63),Z4064⟩,⟨(R (R Z1180 u95 95) u119 119),(R Z2297 u61 61),Z3639,(R (R Z1180 u95 95) u119 119)⟩,⟨(R Z1494 u95 95),(R u123 Z2635 123),Z3861,(R Z1494 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z1552 u78 78) u96 96),Z2707,(R (R Z3900 u23 23) u72 72)⟩,⟨(R u79 Z551 79),Z1898,Z2991,Z4011⟩,⟨(R u82 Z1000 82),(R u98 Z2145 98),Z3339,Z4114⟩,⟨(R Z1282 u91 91),(R u112 Z2356 112),Z3733,(R Z1282 u91 91)⟩⟩,⟨⟨(R u1 Z211 1),(R u98 Z1737 98),Z2757,(R (R Z3922 u23 23) u76 76)⟩,⟨Z663,Z1979,(R u127 (R u123 Z3055 123) 127),(R (R Z4030 u23 23) u120 120)⟩,⟨Z1064,(R Z2195 u59 59),Z3500,Z4132⟩,⟨(R (R Z1364 u31 31) u59 59),(R (R u112 (R Z2482 u111 111) 112) u128 128),Z3793,(R (R Z1364 u31 31) u59 59)⟩⟩,⟨⟨(R u79 Z341 79),Z1791,(R u63 Z2823 63),(R (R Z3944 u78 78) u91 91)⟩,⟨(R u82 (R u65 Z859 65) 82),Z2014,(R Z3199 u61 61),(R Z4049 u91 91)⟩,⟨(R u82 Z1107 82),Z2243,Z3595,Z4156⟩,⟨(R (R (R Z1445 u76 76) u91 91) u96 96),(R u98 (R u82 Z2583 82) 98),Z3835,(R (R (R Z1445 u76 76) u91 91) u96 96)⟩⟩,⟨⟨(R u1 Z424 1),Z1852,(R u123 Z2941 123),(R Z3984 u91 91)⟩,⟨(R u82 (R Z916 u66 66) 82),Z2093,(R u63 Z3266 63),Z4088⟩,⟨(R u32 Z1197 32),(R Z2302 u61 61),Z3665,(R u32 Z1197 32)⟩,⟨(R (R Z1499 u95 95) u125 125),Z2647,Z3868,(R (R Z1499 u95 95) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u32 Z1504 32),Z2656,Z3879⟩,⟨(R u65 Z447 65),Z1867,(R Z2963 u125 125),Z3995⟩,⟨Z949,Z2103,Z3317,Z4101⟩,⟨(R (R (R Z1233 u72 72) u96 96) u120 120),(R (R Z2323 u111 111) u125 125),Z3684,(R (R (R Z1233 u72 72) u96 96) u120 120)⟩⟩,⟨⟨(R u65 Z127 65),(R u32 (R (R Z1630 u16 16) u31 31) 32),(R Z2726 u61 61),(R Z3907 u72 72)⟩,⟨(R Z590 u16 16),(R u34 Z1910 34),Z3003,Z4016⟩,⟨(R u82 Z1011 82),(R u98 Z2160 98),Z3439,(R Z4120 u120 120)⟩,⟨(R u82 Z1316 82),(R u112 Z2367 112),Z3741,(R u82 Z1316 82)⟩⟩,⟨⟨(R u65 Z232 65),Z1746,Z2779,(R Z3930 u76 76)⟩,⟨(R Z694 u16 16),Z1985,Z3085,(R Z4036 u91 91)⟩,⟨Z1074,Z2205,Z3525,(R Z4145 u120 120)⟩,⟨(R u32 Z1399 32),Z2513,Z3808,(R u32 Z1399 32)⟩⟩,⟨⟨(R u79 Z346 79),(R u34 Z1802 34),Z2883,(R Z3953 u78 78)⟩,⟨(R u18 Z894 18),Z2030,Z3223,Z4057⟩,⟨Z1126,(R u112 Z2266 112),Z3616,Z4161⟩,⟨(R (R Z1469 u31 31) u61 61),Z2601,Z3847,(R (R Z1469 u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u32 Z1514 32),Z2671,Z3883⟩,⟨Z460,Z1875,Z2969,Z4002⟩,⟨Z970,(R Z2115 u97 97),Z3325,Z4107⟩,⟨Z1239,(R (R Z2328 u111 111) u125 125),Z3706,Z1239⟩⟩,⟨⟨Z139,(R u34 (R u1 Z1666 1) 34),(R (R Z2747 u119 119) u125 125),(R Z3913 u72 72)⟩,⟨Z627,(R u98 Z1932 98),Z3013,(R Z4022 u23 23)⟩,⟨Z1043,Z2171,Z3488,Z4125⟩,⟨(R u82 Z1332 82),(R u63 Z2396 63),Z3765,(R u82 Z1332 82)⟩⟩,⟨⟨(R u65 Z239 65),Z1768,(R Z2802 u120 120),(R (R Z3936 u76 76) u120 120)⟩,⟨(R u80 (R u79 Z755 79) 80),(R (R Z2005 u111 111) u119 119),(R Z3096 u59 59),(R Z4042 u91 91)⟩,⟨(R u18 Z1082 18),(R Z2218 u111 111),Z3574,Z4149⟩,⟨Z1404,(R Z2539 u97 97),Z3826,Z1404⟩⟩,⟨⟨(R Z375 u16 16),(R u98 Z1827 98),Z2921,(R (R Z3957 u78 78) u120 120)⟩,⟨(R u82 Z903 82),Z2064,(R (R Z3227 u125 125) u128 128),(R Z4061 u120 120)⟩,⟨Z1167,Z2281,Z3632,Z4165⟩,⟨Z1478,(R Z2619 u59 59),Z3858,Z1478⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z1547 u78 78) u96 96),(R Z2696 u120 120),(R (R Z3895 u72 72) u76 76)⟩,⟨Z515,Z1892,Z2978,Z4008⟩,⟨(R u18 Z983 18),(R u34 Z2125 34),Z3333,Z4111⟩,⟨Z1260,Z2339,Z3721,Z1260⟩⟩,⟨⟨Z159,(R u34 (R Z1729 u2 2) 34),Z2753,(R Z3917 u72 72)⟩,⟨(R u79 Z658 79),(R u98 Z1943 98),(R u127 (R u123 Z3045 123) 127),(R Z4027 u23 23)⟩,⟨Z1053,Z2185,Z3495,(R Z4129 u120 120)⟩,⟨Z1349,(R u112 (R u80 Z2474 80) 112),Z3787,Z1349⟩⟩,⟨⟨(R (R (R Z295 u66 66) u72 72) u78 78),Z1781,(R u63 Z2814 63),(R Z3941 u78 78)⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z2009 u111 111) u119 119),Z3194,(R (R Z4046 u91 91) u120 120)⟩,⟨(R u18 Z1094 18),Z2232,Z3589,Z4153⟩,⟨Z1414,(R u34 (R u18 Z2560 18) 34),Z3830,Z1414⟩⟩,⟨⟨(R u1 Z420 1),(R u98 Z1837 98),(R (R Z2934 u59 59) u61 61),(R Z3981 u23 23)⟩,⟨(R u82 Z910 82),Z2077,(R u63 Z3244 63),Z4079⟩,⟨(R (R Z1181 u95 95) u119 119),(R Z2299 u61 61),Z3641,(R (R Z1181 u95 95) u119 119)⟩,⟨(R (R Z1495 u95 95) u125 125),Z2636,Z3862,(R (R Z1495 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u32 Z1617 32),Z2713,(R (R Z3901 u72 72) u91 91)⟩,⟨(R u79 Z556 79),(R Z1900 u97 97),Z2992,Z4012⟩,⟨(R u82 Z1007 82),(R u98 Z2148 98),Z3341,Z4116⟩,⟨(R Z1285 u91 91),(R u112 Z2357 112),Z3735,(R Z1285 u91 91)⟩⟩,⟨⟨(R u1 Z213 1),(R u98 Z1739 98),Z2767,(R (R Z3923 u76 76) u91 91)⟩,⟨Z664,Z1981,(R u127 (R u123 Z3056 123) 127),(R Z4031 u23 23)⟩,⟨Z1065,(R Z2196 u59 59),Z3505,Z4141⟩,⟨(R (R Z1366 u31 31) u59 59),Z2488,Z3800,(R (R Z1366 u31 31) u59 59)⟩⟩,⟨⟨Z342,(R Z1795 u97 97),Z2872,(R Z3945 u78 78)⟩,⟨(R u82 (R u65 Z862 65) 82),Z2015,(R Z3200 u61 61),Z4051⟩,⟨(R u82 Z1109 82),(R u112 Z2250 112),Z3596,Z4157⟩,⟨Z1447,(R u98 (R u82 Z2586 82) 98),Z3837,Z1447⟩⟩,⟨⟨(R u1 Z426 1),Z1854,(R u123 Z2942 123),Z3986⟩,⟨Z917,Z2094,(R u63 (R u32 Z3268 32) 63),Z4091⟩,⟨(R u32 Z1199 32),Z2307,Z3670,(R u32 Z1199 32)⟩,⟨Z1500,Z2652,Z3873,Z1500⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
