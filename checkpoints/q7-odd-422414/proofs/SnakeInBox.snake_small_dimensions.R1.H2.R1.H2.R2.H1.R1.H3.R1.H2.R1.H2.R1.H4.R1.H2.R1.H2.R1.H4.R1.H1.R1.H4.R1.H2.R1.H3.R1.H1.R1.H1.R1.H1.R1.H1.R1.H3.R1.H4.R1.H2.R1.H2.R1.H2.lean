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
private def s2457737 : Store4 := (node (node (node (node (node (lf 90119) (lf 8120639543) (lf 63229100089443) (lf 3473755)) (node (lf 10035389090457605750792) (lf 47834058006599) (lf 68726792478797) (lf 13825064976)) (node (lf 352291) (lf 52232238784583) (lf 2040039) (lf 14362722390)) (node (lf 4094042157) (lf 12617996333166656897046) (lf 3195173) (lf 138553095848026))) (node (node (lf 10134610055) (lf 1414163272302936090) (lf 57731273482311) (lf 3342697)) (node (lf 7748434236364146507923) (lf 1035945575462789254) (lf 15906709713) (lf 1875992)) (node (lf 1876141) (lf 44535523155985) (lf 16712016089) (lf 15435874358)) (node (lf 96218744414351) (lf 66526426767385) (lf 3162419) (lf 136355146301546))) (node (node (lf 2885804043) (lf 4094074909) (lf 15503777959) (lf 3473779)) (node (lf 117657878806662) (lf 50033081294923) (lf 1666395090623021106) (lf 15435874332)) (node (lf 7046832169) (lf 102157552558725185994768402) (lf 139104060407996) (lf 13825065027)) (node (lf 63225610002451) (lf 121510733439131) (lf 3375425) (lf 63225610002451))) (node (node (lf 1171471) (lf 175930450870320) (lf 61030211084387) (lf 3391869)) (node (lf 14698111115) (lf 1053955576194228362) (lf 112434676543674628493180980) (lf 14631067738)) (node (lf 96218878664843) (lf 14564368595) (lf 3416479) (lf 136353267253326)) (node (lf 16443187381) (lf 14832853205) (lf 3440975) (lf 16443187381)))) (node (node (node (lf 1335431) (lf 8120639513) (lf 1089997568963535010) (lf 3514795)) (node (lf 5570224147) (lf 56630151012359) (lf 13429788191944442740780) (lf 16241278992)) (node (lf 1400995) (lf 100949364644900102929465414) (lf 1892567) (lf 15436464230)) (node (lf 90673421238059478307651596) (lf 119311441748167) (lf 3326245) (lf 15705350250))) (node (node (lf 13355901063) (lf 102816351084699) (lf 57731273252903) (lf 3457387)) (node (lf 46731190542357) (lf 7047159881) (lf 15839592656) (lf 16643981336)) (node (lf 56628540153895) (lf 14027448521) (lf 68727329366077) (lf 16912449590)) (node (lf 96218677297294) (lf 16711885013) (lf 3408183) (lf 138555109113976))) (node (node (lf 11476770955) (lf 8389107741) (lf 66527500754985) (lf 3277173)) (node (lf 10330573028832560988180) (lf 50033081278475) (lf 134706483585203) (lf 16912449564)) (node (lf 15637749927) (lf 133605361361107) (lf 1056863) (lf 15435874371)) (node (lf 133602810945683) (lf 990912328639266970) (lf 3506497) (lf 133602810945683))) (node (node (lf 13892706443) (lf 614467) (lf 13355938164705535475786) (lf 3539325)) (node (lf 981886983751221386) (lf 7315497035) (lf 139104664576181) (lf 15704342563)) (node (lf 129205167055019) (lf 14832836821) (lf 3547567) (lf 15369683030)) (node (lf 9002857885867424759956) (lf 139103053766861) (lf 3162451) (lf 9002857885867424759956)))) (node (node (node (lf 89070240874630) (lf 16644513972) (lf 860261) (lf 3359079)) (node (lf 10134659219) (lf 118210990497927) (lf 139104127639757) (lf 1335320)) (node (lf 10773348927599370633250) (lf 114912858300559) (lf 66528306077785) (lf 16912859260)) (node (lf 12685025453) (lf 118211661586583) (lf 3424553) (lf 16644874360))) (node (node (lf 22541129293831) (lf 102816283967642) (lf 13208364209366475784230) (lf 3244397)) (node (lf 1237015) (lf 15638012103) (lf 129757943038128) (lf 1425436)) (node (lf 127005338443943) (lf 1712329) (lf 14020102025498287898684) (lf 119859250413626)) (node (lf 11879702701) (lf 52233044189267) (lf 3522871) (lf 11879702701))) (node (node (lf 11476885643) (lf 103916332548268) (lf 16712016103) (lf 3375481)) (node (lf 50029725442067) (lf 129207314784459) (lf 1099011914909499570) (lf 1335350)) (node (lf 8560118009301034123400) (lf 133605361344659) (lf 1056893) (lf 16912449603)) (node (lf 1482805) (lf 120410617757850) (lf 3195205) (lf 1482805))) (node (node (lf 113811198697607) (lf 1679561) (lf 130307900334283) (lf 3441023)) (node (lf 10478164998020038606868) (lf 15906480331) (lf 136905641074869) (lf 16643981347)) (node (lf 8633913991695816810658) (lf 9003002018649834406036) (lf 3424537) (lf 136353804124246)) (node (lf 1396146674501828630) (lf 6376087639) (lf 3408215) (lf 1396146674501828630)))) (node (node (node (lf 4765048839) (lf 33539064422427) (lf 1908965) (lf 3506535)) (node (lf 14161207443) (lf 127007486173319) (lf 9298226494919463764140) (lf 548888)) (node (lf 1417385) (lf 114363102478478) (lf 13872528070710125068344) (lf 14362001462)) (node (lf 8707709976289488486540) (lf 1777753) (lf 3244331) (lf 133056342933606))) (node (node (lf 11275411590) (lf 4094124061) (lf 15638257831) (lf 3482023)) (node (lf 47832446984211) (lf 15638143177) (lf 63228563054643) (lf 14362001436)) (node (lf 1384489) (lf 63228026216531) (lf 139104127525053) (lf 128655343566906)) (node (lf 32439284441139) (lf 12765570287955625000986) (lf 3506491) (lf 32439284441139))) (node (node (lf 24740957921293) (lf 4094107697) (lf 16712016041) (lf 3539321)) (node (lf 10404224881745549475850) (lf 129206509461643) (lf 68727329415253) (lf 13825761358)) (node (lf 58827831861259) (lf 1744981) (lf 3227907) (lf 15369617486)) (node (lf 12416622771) (lf 51133398229021) (lf 3424585) (lf 12416622771))) (node (node (lf 44531361898505) (lf 1876173) (lf 129758144512170) (lf 229392)) (node (lf 1269903) (lf 15906611405) (lf 9150688575524852891828) (lf 1425462)) (node (lf 3288703019) (lf 52232775720983) (lf 3391773) (lf 126458467762266)) (node (lf 3825655861) (lf 1810641) (lf 3539287) (lf 3825655861))))) (node (node (node (node (lf 9518817198302440800262) (lf 66524279136281) (lf 106993846205060452603936802) (lf 3490139)) (node (lf 10035389090457605734408) (lf 56630151028807) (lf 68726792478765) (lf 14362001424)) (node (lf 417827) (lf 61028331806791) (lf 2040023) (lf 14631157850)) (node (lf 7315267629) (lf 12617969311018801217558) (lf 3227941) (lf 15435874405))) (node (node (lf 11208351879) (lf 1414162721943142426) (lf 57731273482279) (lf 3359083)) (node (lf 1220629) (lf 1035945575865442438) (lf 15906709681) (lf 15435874328)) (node (lf 1876149) (lf 44535523123217) (lf 136905641238745) (lf 15704342582)) (node (lf 96768768688294) (lf 14564384981) (lf 3309875) (lf 138554169589866))) (node (node (lf 2885902347) (lf 8389107765) (lf 1044962122311188646) (lf 3506547)) (node (lf 13745439023113) (lf 58829174317131) (lf 16443662563) (lf 15704342556)) (node (lf 89464347826477860678582280) (lf 102158438020455122562727954) (lf 1139544861982818492) (lf 14362001475)) (node (lf 92487031319405306755432466) (lf 121510733373595) (lf 3408193) (lf 92487031319405306755432466))) (node (node (lf 43431850270731) (lf 175930450837552) (lf 61030211084331) (lf 3416479)) (node (lf 14698373275) (lf 1053962173263995018) (lf 112434676557187076642734132) (lf 1876003)) (node (lf 129204361732267) (lf 14832804051) (lf 3449251) (lf 138552290541646)) (node (lf 12685058197) (lf 14832853197) (lf 3457359) (lf 12685058197)))) (node (node (node (lf 1204363) (lf 66524279021593) (lf 1089999767986790562) (lf 3162467)) (node (lf 3422773267) (lf 118211393167559) (lf 16980484331) (lf 16643981328)) (node (lf 1466531) (lf 100949364644900102929465358) (lf 136355684073686) (lf 15704899690)) (node (lf 11879686315) (lf 14564384979) (lf 3162407) (lf 16241279077))) (node (node (lf 13356032135) (lf 103366643826858) (lf 13208364209916567371846) (lf 3506539)) (node (lf 117110136283283) (lf 99135754527527676485877768) (lf 15839592624) (lf 16912449560)) (node (lf 56628540137479) (lf 14027448521) (lf 14020102025498824900700) (lf 12482797626)) (node (lf 1450033) (lf 16711885001) (lf 3424567) (lf 1450033))) (node (node (lf 10403045515) (lf 95509714816837451367415836) (lf 66527500509225) (lf 3309941)) (node (lf 10330573028832560988168) (lf 58829174300683) (lf 16309313747) (lf 1425443)) (node (lf 12416589993) (lf 120410819158163) (lf 909407) (lf 15704342595)) (node (lf 133603213598867) (lf 120960977617050) (lf 3522881) (lf 133603213598867))) (node (node (lf 113811198697611) (lf 680003) (lf 13355938164705535475754) (lf 3359103)) (node (lf 51129237069845) (lf 7315628109) (lf 134706483601589) (lf 15704809578)) (node (lf 129204361715851) (lf 16443449557) (lf 3383707) (lf 126458199326806)) (node (lf 31339772796967) (lf 16980353237) (lf 3277139) (lf 31339772796967)))) (node (node (node (lf 1105927) (lf 16644513960) (lf 893029) (lf 3408231)) (node (lf 12013707411) (lf 127007083520135) (lf 139104127639725) (lf 1425432)) (node (lf 1384611) (lf 114912858267791) (lf 70926621024345) (lf 12482723894)) (node (lf 11879686285) (lf 14430134423) (lf 3457321) (lf 16912449637))) (node (node (lf 22541666230281) (lf 1548349) (lf 15638257891) (lf 3309933)) (node (lf 30238247673875) (lf 13490512009) (lf 1990771) (lf 442396)) (node (lf 127005338427527) (lf 1728595) (lf 139104664527069) (lf 12483076154)) (node (lf 11879702697) (lf 51133398278171) (lf 3359035) (lf 11879702697))) (node (node (lf 13624369291) (lf 138551150198964) (lf 15638257865) (lf 3408249)) (node (lf 32437539397643) (lf 120410282221707) (lf 2007157) (lf 12482723875)) (node (lf 1400875) (lf 981902380739747986) (lf 1056889) (lf 117661569302606)) (node (lf 7852171315) (lf 1810525) (lf 3260741) (lf 7852171315))) (node (node (lf 13892968591) (lf 1745097) (lf 130307900137643) (lf 3473791)) (node (lf 10478164998020038606860) (lf 14832771277) (lf 139104664330421) (lf 16644333688)) (node (lf 8633859947400709554314) (lf 1761367) (lf 3522841) (lf 138552827412566)) (node (lf 1396146674501730326) (lf 6376087631) (lf 3424599) (lf 1396146674501730326)))) (node (node (node (lf 9597689991) (lf 32439015923739) (lf 1941733) (lf 3539303)) (node (lf 12013756563) (lf 1035945575865450695) (lf 7449960551) (lf 13825064984)) (node (lf 1482921) (lf 114363102445710) (lf 13872528070709319761976) (lf 14630469686)) (node (lf 97318524510375) (lf 66526426882121) (lf 3309867) (lf 136354877866086))) (node (node (lf 1138699) (lf 8389107771) (lf 128108608413863) (lf 3359091)) (node (lf 47832446984199) (lf 15638012041) (lf 1666395641519816786) (lf 14630469660)) (node (lf 3288670247) (lf 50033618214931) (lf 139104597410012) (lf 133053390143546)) (node (lf 63225610018867) (lf 12765570287955624935450) (lf 3522875) (lf 63225610018867))) (node (node (lf 42333143965709) (lf 175925887434800) (lf 15638012073) (lf 3187075)) (node (lf 12550627475) (lf 129207314768011) (lf 68727329415221) (lf 14362001443)) (node (lf 10994520700901422022666) (lf 6241820755) (lf 3293443) (lf 126457662455886)) (node (lf 12685058227) (lf 68725718605853) (lf 3457353) (lf 12685058227))) (node (node (lf 10035244958226898321416) (lf 1876181) (lf 129758144315562) (lf 1425424)) (node (lf 1237135) (lf 8707854109071898132620) (lf 9298262528114529304756) (lf 12483674170)) (node (lf 4094009387) (lf 52232641470487) (lf 3490077) (lf 128657491050586)) (node (lf 31339772813337) (lf 1777873) (lf 3359067) (lf 31339772813337))))) (node (node (node (node (lf 1138823) (lf 3825639449) (lf 133606435250403) (lf 3539291)) (node (lf 1204243) (lf 56630687948871) (lf 68726792233005) (lf 14630469648)) (node (lf 811043) (lf 61028197556295) (lf 1990887) (lf 1425509)) (node (lf 7315365933) (lf 12617996333166656798742) (lf 3260709) (lf 15436914790))) (node (node (lf 13355835527) (lf 103916399648939) (lf 61029942616135) (lf 3391851)) (node (lf 15944596496403) (lf 1646665) (lf 15906513073) (lf 15704342552)) (node (lf 1026919682631073954) (lf 14027448525) (lf 1121530463204868280) (lf 16241279030)) (node (lf 96768768688270) (lf 14564384969) (lf 3391797) (lf 136355683172466))) (node (node (lf 5033517067) (lf 4094009373) (lf 1908841) (lf 3539315)) (node (lf 48929945346057) (lf 58829979623499) (lf 16443662547) (lf 16241279004)) (node (lf 11879653543) (lf 120410953392339) (lf 1139544861982818492) (lf 14630469699)) (node (lf 102816485367955) (lf 120410684874907) (lf 3440961) (lf 102816485367955))) (node (node (lf 43431850270727) (lf 1441222253529727024) (lf 59930565173291) (lf 3441021)) (node (lf 120409073868947) (lf 1679437) (lf 139104933028083) (lf 15435874339)) (node (lf 129205167038635) (lf 16443416787) (lf 3482023) (lf 119861129461846)) (node (lf 16443220149) (lf 16980353243) (lf 3490127) (lf 16443220149)))) (node (node (node (lf 1335435) (lf 12416614568) (lf 1876069) (lf 3228003)) (node (lf 5570256915) (lf 127007486189767) (lf 15906726093) (lf 16912449552)) (node (lf 1859747) (lf 100949364644900102929432590) (lf 2039929) (lf 16241770610)) (node (lf 12684992683) (lf 14564384967) (lf 3211559) (lf 16242221170))) (node (node (lf 7305658333200028598407) (lf 103366643826842) (lf 13208364209916567371814) (lf 3539307)) (node (lf 12080816274) (lf 14027399367) (lf 15839396016) (lf 286748)) (node (lf 10847144904496058220550) (lf 1712335) (lf 14020102025498824900668) (lf 113262180548666)) (node (lf 3288702993) (lf 1117012018962530504) (lf 3473719) (lf 3288702993))) (node (node (lf 11476787339) (lf 139100906021045) (lf 13282128667113555558440) (lf 3342709)) (node (lf 1269787) (lf 120410416455883) (lf 16309313715) (lf 1425571)) (node (lf 11879653513) (lf 133605361377491) (lf 210015311741022) (lf 16241279043)) (node (lf 837768498751226002) (lf 120960977551514) (lf 3547567) (lf 837768498751226002))) (node (node (lf 11745222791) (lf 811075) (lf 13355938164705535279146) (lf 3383707)) (node (lf 51129237069837) (lf 14027432139) (lf 139104933028053) (lf 16241279011)) (node (lf 129205167022219) (lf 14564368533) (lf 3457297) (lf 128657222615126)) (node (lf 31339772698647) (lf 16980353229) (lf 3342675) (lf 31339772698647)))) (node (node (node (lf 1543626759) (lf 1531963) (lf 958565) (lf 3424615)) (node (lf 10403111059) (lf 127008023109831) (lf 16980484301) (lf 442392)) (node (lf 1417379) (lf 113813078204559) (lf 13872528070710125199448) (lf 548918)) (node (lf 15906250925) (lf 14430036119) (lf 3522857) (lf 16913309820))) (node (node (lf 40133852274697) (lf 4094124085) (lf 128108608643239) (lf 3342701)) (node (lf 30238247673863) (lf 14564335817) (lf 64329148555315) (lf 12482723868)) (node (lf 783718705347707014) (lf 50033618231379) (lf 139104664527037) (lf 15369453626)) (node (lf 97318457409704) (lf 50033349713947) (lf 3391803) (lf 97318457409704))) (node (node (lf 13624500363) (lf 138551150198956) (lf 15638257833) (lf 3424633)) (node (lf 50029725442059) (lf 129207314800843) (lf 68727597867123) (lf 12483584058)) (node (lf 32438613270539) (lf 1089988771796639890) (lf 3162371) (lf 119860592590926)) (node (lf 7852236853) (lf 68725718605909) (lf 3293509) (lf 7852236853))) (node (node (lf 927837190347636870) (lf 1876169) (lf 129207851638955) (lf 3506559)) (node (lf 10478164998020038557708) (lf 15906513101) (lf 9298276040563618513108) (lf 16912449571)) (node (lf 8633913990596238000266) (lf 52232775721043) (lf 3244315) (lf 14630559834)) (node (lf 1396146124410372118) (lf 6376054863) (lf 3473751) (lf 1396146124410372118)))) (node (node (node (lf 10134560903) (lf 1414163272303001642) (lf 2007269) (lf 3178857)) (node (lf 14161240211) (lf 963883583378350214) (lf 7449960527) (lf 14362001432)) (node (lf 1876137) (lf 113813011087502) (lf 16712114409) (lf 827446)) (node (lf 97318524510351) (lf 66526426882073) (lf 3326251) (lf 138553901154406))) (node (node (lf 2885787659) (lf 33539064504349) (lf 15504007367) (lf 3391859)) (node (lf 14429642899) (lf 8560262142083443769480) (lf 1666395641519816754) (lf 827420)) (node (lf 7046766631) (lf 63227757748243) (lf 139104597409980) (lf 136351925076026)) (node (lf 32439284424723) (lf 12765570287405265141786) (lf 3277117) (lf 32439284424723))) (node (node (lf 11543879818) (lf 1441222253529727024) (lf 9150634525732254580904) (lf 3219847)) (node (lf 14698111123) (lf 1053962173398221003) (lf 68727597867093) (lf 14362632278)) (node (lf 10994736873683535806474) (lf 7852433491) (lf 3326211) (lf 128656685744206)) (node (lf 16443154611) (lf 68725718556701) (lf 3490121) (lf 16443154611))) (node (node (lf 10035389073414974177288) (lf 125358554317000) (lf 129207784521898) (lf 442384)) (node (lf 10335993998) (lf 1695823) (lf 9298276040562678857908) (lf 1425475)) (node (lf 3020251149) (lf 47834326425623) (lf 3522845) (lf 133055537627226)) (node (lf 3825655849) (lf 14765719760) (lf 3391835) (lf 3825655849))))) (node (node (node (node (lf 1204359) (lf 3825541145) (lf 1053968771944571042) (lf 3318163)) (node (lf 1812127763) (lf 47834057990151) (lf 13429720636300764741676) (lf 15435874320)) (node (lf 1368227) (lf 61028197523471) (lf 1990871) (lf 1876142)) (node (lf 7315234829) (lf 12617996332616565440534) (lf 3309861) (lf 15704342629))) (node (node (lf 11208417415) (lf 103916399583387) (lf 61029942616103) (lf 3441003)) (node (lf 29139004497941) (lf 7047028807) (lf 15638077617) (lf 16241279000)) (node (lf 1368103) (lf 14027448525) (lf 2072701) (lf 16643981366)) (node (lf 96768768655502) (lf 16711885015) (lf 3359031) (lf 138554706460786))) (node (node (lf 10403029131) (lf 8389107757) (lf 66527500755017) (lf 3178869)) (node (lf 48932092846103) (lf 58829979639883) (lf 16443662515) (lf 16643981340)) (node (lf 12416524455) (lf 118211795902611) (lf 1056879) (lf 1876035)) (node (lf 133603213615283) (lf 120960977617098) (lf 3473729) (lf 133603213615283))) (node (node (lf 11745222795) (lf 581699) (lf 61030076801067) (lf 3506557)) (node (lf 120409073868939) (lf 6241755211) (lf 139104664576213) (lf 15436374118)) (node (lf 102816082649227) (lf 14295916693) (lf 3514795) (lf 14362124374)) (node (lf 16443154581) (lf 139103053766869) (lf 3539279) (lf 16443154581)))) (node (node (node (lf 1335443) (lf 136351858458792) (lf 827491) (lf 3309923)) (node (lf 5570453523) (lf 113812943986823) (lf 15906726061) (lf 229400)) (node (lf 368681) (lf 100949364644899552838074382) (lf 70926621122649) (lf 16644423800)) (node (lf 15906218155) (lf 119311441649815) (lf 3309863) (lf 16643981413))) (node (node (lf 13745036271623) (lf 103366643761306) (lf 13208364209916567142438) (lf 3178861)) (node (lf 14228299922) (lf 14564270279) (lf 15570960560) (lf 1335324)) (node (lf 96218610196615) (lf 1712333) (lf 14020102025498824769596) (lf 117660227125306)) (node (lf 3288670225) (lf 1794139) (lf 3506487) (lf 3288670225))) (node (node (lf 13624270987) (lf 139100906021037) (lf 13282196222757233557544) (lf 3252619)) (node (lf 32437539397651) (lf 129206509478091) (lf 16309182643) (lf 442403)) (node (lf 15637815465) (lf 120410953375891) (lf 8658067577) (lf 16643981379)) (node (lf 1089970077883973778) (lf 990912328639266970) (lf 3178821) (lf 1089970077883973778))) (node (node (lf 13892706439) (lf 11953940565911115726914) (lf 13355938164155175485482) (lf 3408255)) (node (lf 10478020865789331144716) (lf 14832738507) (lf 139104933028021) (lf 16241680498)) (node (lf 6862972516324592599178) (lf 16443482325) (lf 3522833) (lf 133055269191766)) (node (lf 1396146674501828646) (lf 1135028616763703500) (lf 3359063) (lf 1396146674501828646)))) (node (node (node (lf 2617434119) (lf 33539064487979) (lf 1876195) (lf 3457383)) (node (lf 12013723795) (lf 118211393151111) (lf 16980484269) (lf 12482723864)) (node (lf 1482915) (lf 114363102478534) (lf 13872528070710125199416) (lf 13825065014)) (node (lf 15906349229) (lf 972895731106496662) (lf 3162411) (lf 128658296356966))) (node (node (lf 40134926016521) (lf 4094124077) (lf 15638257863) (lf 3285391)) (node (lf 47832447000599) (lf 15638077641) (lf 64329148424243) (lf 13825064988)) (node (lf 1035920284480454790) (lf 63228026200147) (lf 139104664395965) (lf 126456320278586)) (node (lf 1466419) (lf 12765570287955625001034) (lf 3440955) (lf 1466419))) (node (node (lf 15944059559947) (lf 138551150149804) (lf 16712016073) (lf 3449251)) (node (lf 50031738724379) (lf 120410416439435) (lf 66528306159669) (lf 13825064995)) (node (lf 58827831877675) (lf 1089990970819895442) (lf 3187075) (lf 13825253454)) (node (lf 93091568025198314593337364) (lf 51133398294557) (lf 3342661) (lf 93091568025198314593337364))) (node (node (lf 26939175854093) (lf 1745101) (lf 129758144512202) (lf 3539327)) (node (lf 1269911) (lf 14027432077) (lf 9298276040563618513076) (lf 16912769148)) (node (lf 1417261) (lf 48934106587207) (lf 3375389) (lf 15369715802)) (node (lf 1515577) (lf 1810649) (lf 3490135) (lf 1515577)))) (node (node (node (lf 11208302727) (lf 1414163272303001626) (lf 1892455) (lf 3211625)) (node (lf 14161436819) (lf 1035941177416278150) (lf 7449927759) (lf 14630469656)) (node (lf 1482925) (lf 1712209) (lf 16712114393) (lf 1876022)) (node (lf 97318524477583) (lf 66526426865689) (lf 3391789) (lf 133056611369066))) (node (node (lf 1812062219) (lf 68723570860061) (lf 15504007335) (lf 3424627)) (node (lf 14429642887) (lf 1663051) (lf 1666395641519685682) (lf 1875996)) (node (lf 3825606697) (lf 63228026183699) (lf 139104597278908) (lf 138550948364346)) (node (lf 63225878470707) (lf 121510733439179) (lf 3350935) (lf 63225878470707))) (node (node (lf 13691363466) (lf 175930450870328) (lf 1925227) (lf 3375485)) (node (lf 12550627467) (lf 981897982156300426) (lf 68727597867061) (lf 14630469667)) (node (lf 102816082665643) (lf 7852499029) (lf 3350935) (lf 133054732320846)) (node (lf 12685090997) (lf 68725718491165) (lf 3408207) (lf 12685090997))) (node (node (lf 10035389090457605750796) (lf 1630279) (lf 1941613) (lf 12482723856)) (node (lf 319523) (lf 52232238784587) (lf 2040051) (lf 13825851470)) (node (lf 7315234859) (lf 12617996333166656897094) (lf 3178789) (lf 136354072559706)) (node (lf 3825655833) (lf 1859683) (lf 3440987) (lf 3825655833))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc623d5c2b504f9 0x18423d6c31d055a 0x1ebe2e086118cda 0x172a3d8c66d0b81) (w 0x1ece13185cb8ad2 0x17143dac6570ca9 0x15ac335854c8f6f 0x1eee33686508f73)) (q (w 0x16ca3dec66d0cd5 0x181c2c347bf8cda 0x1f0613781110baa 0x1f0e28c87b704c5) (w 0x10c42b2c5650c2d 0x1ef63de86508f8b 0x194428b47c78a9a 0x1eee3dd85a68f93))) (q (q (w 0x1eaa3e5c2d5078d 0x1f3e18d87cd85da 0x15323e8c1690351 0x15a433b46758cea) (w 0x1cc0d347d38a9a 0x1f3e3e7831c8fab 0x1f5e08581cb0021 0x11723ecc20103dd)) (q (w 0x9723edc2b10876 0xbd425547dd8476 0xc9c13e47df895e 0x1f8e156829f0fc3) (w 0x14f23f2c04f08f5 0x17023f3c18d031e 0x122c25447e98f7e 0x1fb622884aa8fd7)))) (q (q (q (w 0x11da3f7c32d0951 0x1cc3a947f18916 0x1fd636e80108fe7 0x1fde37c80730e2d) (w 0x1bdc38880670021 0x1fee31c85e28ff3 0x16aa3fec6090bc9 0x198c2e145ab8ac6)) (q (w 0x200613087ff8cc2 0x16e2401c66d0bf5 0x198c2da45b98ace 0x16e62dc86028b6b) (w 0x197a370c6e10021 0xfc43b948059006 0x1bdc00848078f02 0x1b5636a80109013))) (q (q (w 0xfac405c32904f9 0xa5418b480d87da 0x202e1f1880a901f 0x16c2408c6710a99) (w 0xfac13e47d38fa6 0xb341e6481387da 0x1cc3aa481587d2 0xfd43b248178e06)) (q (w 0xfc438d481987e6 0xfc43bb481b8e32 0x384008481d8ed2 0x1b743b2881f81ba) (w 0x169a410c3f307ea 0x1edc28c48238cda 0x209e41185c0904b 0x159c2d7482983e6))))) (q (q (q (q (w 0x106c20e853a8acf 0x20b632b85f29057 0x1944417c66d0bdd 0x20ce28c83851063) (w 0x19ca368c6d10021 0x20b42f048358c72 0x1dc241cc385106f 0x9f241dc7190402)) (q (w 0x198c330483d87d2 0x21063d885ee907f 0x692421c07301f9 0x1b74092484580e6) (w 0x173c13746dd8ed2 0x106c20e853c908f 0x1e5437b81249093 0x4442af85888def))) (q (q (w 0x162616b83cc8abf 0x3f2425c0990795 0x36c370484d81c6 0x68a427c0e301be) (w 0x19c07e485182d2 0x11ea42ac0df10a7 0x101423c485782d2 0x17f633185fc90b3)) (q (w 0x154c3b8485b8be2 0x217e2b285f490bb 0x195c2f0442f885e 0x8ec11c86c890c3) (w 0x9843d8866a90c7 0x1ec6124866b8a9a 0x219639b82390d81 0x219e36282390e75)))) (q (q (q (w 0x21a635882490e21 0x21ae36182490f45 0x1daa436c6cd0021 0x42437c753093e) (w 0x59c0d246d98db2 0x1f8c257487180d6 0x12ac15b845c8fc7 0xae42574873895a)) (q (w 0x11ec2054875856a 0x19b4311487780a6 0x21e614c831a8c47 0x846109811b0421) (w 0x18fa109c4650a59 0x21ee2db84658cae 0x21f618e82ed05c5 0x19b431d487f8636))) (q (q (w 0x83a441c5c11103 0xb82107c119023e 0x22161e583d105de 0x52c0da488780e6) (w 0x222e3ff825e9113 0x1ffc297488d8a5e 0x14bc2b18664911f 0x106c24c45638caa)) (q (w 0x142428387988cab 0x224e282876e9123 0x8b244ac8910ed6 0x194a44bc1d903be) (w 0x170412f4899907e 0x97c3f4821e9137 0x227e32d8554913b 0x228608880030afe)))))) (q (q (q (q (q (w 0x12ba451c4450a2d 0x198c31e48a58622 0x14641bc81f0914f 0x15ac2b086510b52) (w 0xde62a4863b0c7a 0xdd40f887bb0a31 0x15241bc84bf06f6 0x1354280877086eb)) (q (w 0xde644a87730ed6 0x6dc2b5863b0979 0x198c309437b8b82 0x14243b845618c7a) (w 0x140c3b5463b8f36 0x1e8231dc63b0a02 0x140c3b7463d8402 0x141c3b848a989fe))) (q (q (w 0x1c92455c8a90f4a 0xa456c7190a0e 0xa822aac5570aaa 0x2c0604557855a) (w 0x22c607e88af800a 0x3f2459c0290635 0x22c2425c0dd1096 0x135425f48b581c2)) (q (w 0x7cc3dd851a916f 0xc742ab83188f77 0x169c2b5889a8aaf 0x62c0ba48b983e6) (w 0x6a245dc1a9034e 0x22ec45ec1070212 0x7fc10086a89177 0x23063f48220917f)))) (q (q (q (w 0x230e2a4823b04be 0xf2a462c2010df1 0x15411848c781c6 0x15a62b485ba9193) (w 0x1d822ddc4d50a5d 0x3f2465c7530a06 0x105c20448cd8162 0x14c23e48cf821a)) (q (w 0x11fc23c48d180a2 0x16cc0a9822091a7 0xc722d9c56b0352 0x13c23e48d585aa) (w 0x13541ba48d7809a 0x8041314375837e 0x236e245847891b3 0x6a246ec4d30a75))) (q (q (w 0x69a46fc12702a6 0x8e444e48e18056 0x5a40d2489d8a92 0x134c119853e91c7) (w 0x239e245853a91cb 0x1c62474c1bf1139 0x6fc26048eb8a06 0x140427f840891db)) (q (w 0x20f61f3883c91df 0x207c1e848f1878e 0xf041c980fc91e7 0x97c41381f091eb) (w 0x23e622282bc91ef 0x237625d847f11b9 0x18a247dc0e50795 0x79429d48fd8c72))))) (q (q (q (q (w 0x6540d248ff8a82 0x6440d24901831e 0x24042a08903831a 0x24160a281a49203) (w 0x6a40a28027026d 0x1440d44907834a 0x22f436649099176 0x6fc10f490b8022)) (q (w 0x243e23f853a921b 0xf42312c6630c49 0xd52488c0fd0726 0xcac18d491386ca) (w 0x18ec20088aa922b 0x18fc32b8626922f 0x87231fc4bb08d2 0x114c25449198ad2))) (q (q (w 0x247609384429237 0x17a248fc36f0a81 0x24862e785e98cb6 0x1d8a491c26f0682) (w 0xf84405492589aa 0x249e19683fc9017 0x24a6037807310d9 0x24ae18c83f90799)) (q (w 0x8b2496c39d0a35 0xf1407e492f84ae 0x24ce32b86149263 0xc6249ac3e304f9) (w 0x37407e493780e6 0x12b40a7845c9273 0xe9413e493b8952 0x644128493d8746)))) (q (q (q (w 0x250619684ac927f 0x9f24a1c3ab04f9 0x24f41cb4945855e 0xf2a4a3c2ef077e) (w 0xf8449a494981f2 0x25361ce85189297 0x6a246ec8dd08d1 0xb6c1e8494f82d6)) (q (w 0x254e47e846c92a3 0xc72194c3290fc1 0xcb418b47e180e6 0x1b841f887f492ab) (w 0x1a46348801092af 0x25663ac83f30eed 0x15ae2b5865f0a61 0x173a4adc3f30e05))) (q (q (w 0x173e1378003113e 0x29444fc035005e 0x2a606480cb0152 0x13f24adc95b0dfd) (w 0x1dfa27ec53703ca 0x424aec76107e6 0xfcc36c41138226 0xcc413e495f8dc2)) (q (w 0x1c6c1f9871692c3 0x1a6c1f9869e92c7 0x1d541f8875292cb 0xfd43ac49679032) (w 0xfd438049698ed2 0xfd43fa496b8dfe 0x6ac258496d8db2 0x25c61b5853a92df))))))) (q (q (q (q (q (q (w 0x25ce3ae83f50ed9 0x25d634183f50d01 0x25de39783f10e61 0x25e63b280d70d71) (w 0x25ee3b583f10ef1 0x25f638083f10e05 0x25fe34e83f10d3d 0x260637c81ff0d25)) (q (w 0xc5a203c417080d 0xf9429f498385aa 0x7c44138262930b 0x261e37c870f118a) (w 0x7c406480a50385 0x196c2d385710b42 0x17142bf866d0cae 0x137c12f81110b82))) (q (q (w 0xf2a2d0c4d50492 0x14624c4c3d105de 0x13543dec54d0f7a 0x26362fe866e9317) (w 0x32a4c7c54d076e 0x1022105c0330416 0x173a204c5070a12 0x14ea4c8c2c10592)) (q (w 0x14c1704993832e 0x97a4cac3cb078e 0x97a4cbc5510492 0x12624ccc553104a) (w 0x38c116449985f2 0xedc2b585fa9337 0x17ee22884ae8ad7 0xcee19d83350b9d)))) (q (q (q (w 0x146c0d58445095d 0x250a4cec20904c6 0xcbc4b049438752 0x12a40ca849892c3) (w 0x18e4300499f895e 0x79411546298c52 0x24140d449a183ba 0x14c0258318920b)) (q (w 0x12ec30486429347 0x1f4c0f849a58c06 0x159e2b385f68fa7 0x18e44d3c6730a99) (w 0x8cc11749a98bc6 0x26b624587109357 0x26b24d7c0b70d25 0xf6c35849ad8a9e))) (q (q (w 0x19bc2a649b18a56 0x1984331866e9367 0x175e2eb826e8cc3 0x185e2a688350c2d) (w 0x14c2337c06901f9 0x182433347ff8ffe 0x20d61ce86928ccf 0x26d628382a112a9)) (q (w 0x14c24dbc6090bed 0x3f2330c54d0cc2 0x26bc1c249b98182 0xa1433a86090bee) (w 0x1c042fbc49f07e6 0x1c0c4da86ff0a0e 0x19da4d7c6f90e12 0x153411189b58ad2))))) (q (q (q (q (w 0x1c3c41a89ae9377 0x23cc283870109fe 0x199c4d848f38d9a 0x127c14283090bca) (w 0xff418f832d0dfe 0x1c0415f870908fe 0x134c283897d0e06 0x139c388836f06d6)) (q (w 0x16c62e685b08bcb 0x1a4c05b82030fa5 0x141c38086f90ccf 0x13440db84ff0e1e) (w 0x1704328899c935f 0x169e0f885a70cda 0xcb434980b70406 0x1c244d7849f0dfe))) (q (q (w 0x1c3c28387010df2 0x25f426881b709fe 0x23cc23885e50a0e 0x1c3c2838701106a) (w 0x1b3440f45e589fe 0x1bec11f8660903f 0xdbc35884d10fae 0x207c1e5466187a6)) (q (w 0x1342330c96b0cc2 0xf9c27383cb0136 0x4424f86610e22 0x179416a82db0dfe) (w 0x1b3447984710a0e 0xc5a2f2c70908fe 0x87a330c319004a 0x80c419481f847e)))) (q (q (q (w 0xa14349839d016e 0x1c244be89270dfe 0x1c3c28387010df2 0xdbc1b584d309fe) (w 0xe7405b88389067 0xff418f86930612 0x1bfc4b5849f050a 0x20cc1e382bf05aa)) (q (w 0x1be4384836b06de 0x13fc38785070e02 0x20e619686609067 0x23ce26881b70ccd) (w 0x1c2441c85f70dfd 0x1c0c2f287010df2 0x1c3c38088350a0e 0x16822fbc50709fe))) (q (q (w 0x2dc4cc8987035a 0x1a4c35888690cf6 0x71c0928139118a 0x1c1436686cb042a) (w 0x141c38086f90e0e 0x1c440db84ff0e1e 0x261e0da84ae8b43 0x16840e6811b08ba)) (q (w 0x1b34245848f065a 0x20d427f80070e0e 0x17dc23882df09a2 0x141c380800504ee) (w 0x179441984ff0e1e 0x7341f083c6839b 0x6dc24f86668b43 0xb5426886ff12d6)))))) (q (q (q (q (q (w 0x20cc0e685a108e2 0x13fc37c87010e1e 0x73628287090a0e 0x7344d684ff0e1d) (w 0xc5c33082a0839b 0x17961d383fc8b43 0x13fc2fbc3ad07f9 0x9f417a82f90a0e)) (q (w 0xff20e6c707039a 0x9f4333c2f905ea 0x20ce434825e8d9b 0xdfc2f7866d0b82) (w 0x1bfc4628285106a 0xd841b1897d124e 0x122c246827d0692 0x1c24380870f135a))) (q (q (w 0xccc282850709fe 0x14ea0e6c707039a 0x2e41c345ef89ca 0x168205cc33b1322) (w 0x9f4194866d859e 0xb441f183c6935b 0x17562ea826e935f 0x113a4d8c20904bd)) (q (w 0x26f62158431027a 0x180a490c92104dd 0x39c1e846038c12 0x26d64da854c937f) (w 0x14ea4e0c32d1275 0x15416f43e787ce 0x87a4e1c47908ee 0x218430a49b5936a)))) (q (q (q (w 0x25f41f087ca90c3 0x271e1f5853a938b 0x153c38889c989ce 0xb2416080b89397) (w 0x10c418484470256 0x17cc30a85e30856 0x19c433986570c72 0xebc4e183ff0a9a)) (q (w 0x1be438286cb0dfa 0xd6413b84ff0e1e 0x1c0437f8285093e 0x26a418440b98a0e) (w 0x1c0c1f083c7057e 0xa1449d831f0172 0x1c2438386ff093e 0x73427f85070e02))) (q (q (w 0x15344c683b88173 0x1c1c4e080b88583 0x14ea05cc4ff039a 0x258449d42c99026) (w 0x2e427f81cd0bc7 0x27144d640b98e0e 0xc222f9c70712d6 0x17cc05c4615850a)) (q (w 0x272c2f140b98a0e 0x1c1c27f870f0172 0x12a205cc505039a 0x8244cc45e388a2) (w 0x101e08684068be7 0x13d209ac1070269 0x107427c44f5883a 0x13ee20e84fa89f3))))) (q (q (q (q (w 0x73a205c10d0815 0x4240b741cf8216 0x5c6084817082df 0x5ca0bac10902e9) (w 0x41c09b41738212 0x19c620c87da826f 0x117227bc41d09ed 0x1a4494445d8832)) (q (w 0x1f6e08688ee8ce7 0x102227ec36f09f9 0x4040ae4409821a 0x1136208844c82bb) (w 0x113a270c41509c1 0x1054271444f8822 0x70e08181c289c7 0x121a244c4130911))) (q (q (w 0x9ac1a144878826 0xd0613583408687 0x4b20adc10102b5 0x414201412d81fe) (w 0x23be033894e8807 0x22d245ec8bd120d 0x43443b48b580d2 0x241e134899090ef)) (q (w 0x1ec219dc26b0675 0x156c00147b18aa2 0x15762ae80028ab7 0x442001c5590005) (w 0x160408845598afe 0x16062c181108aff 0x4422c1c5850221 0x164c0a141118b0e)))) (q (q (q (w 0x161e2c881428b0b 0x6220a1c5950285 0x16940eb41898b3e 0x16462e8826e83af) (w 0xaaa137c5d304dd 0x177415545938bb6 0xaae2ec82aa8b2b 0x15e22a6c6770a99)) (q (w 0x198c0c445798cc6 0x75e33181d68313 0x161a2b8c6570ae1 0x195c15545878cae) (w 0x15b631c856c8557 0x164a2c2c6390b09 0x18242bd45938c72 0x165630485948af7))) (q (q (w 0x15ca2b7c5cd0add 0x17342be45738b9a 0x50e2e681428afb 0x162a2cfc65b0c15) (w 0x196c2cb458b8cb6 0x15fe32e857e8b2f 0x18322c8c65d0b21 0x193c00145a58c9e)) (q (w 0x160632785808007 0x9ba2c1c6370b05 0x181c2ad426f8c6e 0x173630385d48ab7) (w 0x15722cec5bf0b39 0x41c008455d8b7e 0x45e08b8010820f 0x42086c10d0021)))))))) (q (q (q (q (q (q (q (w 0x42c00841098212 0x45608a80108217 0x422dfc6e70021 0x1abc00845d18dde) (w 0x175637980108ba7 0x492008c6eb0021 0x3409240098012 0x3e0078124801b)) (q (w 0x496207826d0805 0x19c2201c4170815 0x107427e440b8292 0x17662a887dc89fb) (w 0x10aa2edc05110ed 0x249c4e145dd90be 0xd241b183610996 0x2e40e6870704fa))) (q (q (w 0x182613f83168c0f 0x132c23b82ed1275 0x734383860709fe 0xac08340b98172) (w 0x2e628280b8839b 0x181e24d82c70c29 0x1bfa305c5fd0bbd 0xc7c196860d8c0e)) (q (w 0x46422e84ae8c2b 0x24ec31bc655032a 0x193e06b881e8c73 0x25f44d387fb0c29) (w 0x1c24381849b0e02 0x195e1fe87110a9e 0x196e00680090215 0x97a32ec0d71139)))) (q (q (q (w 0xc9430646638472 0x17f44d9460d863e 0x19de163898e8ce3 0x1c42357c2f90959) (w 0x82413146e78aa2 0x1bbe24a893a8dd7 0x1bce22384490f81 0x8c4116818d02e5)) (q (w 0x17023eec00b013a 0x172c130481f8f72 0x168e2ad85a290bf 0x21de28c88310701) (w 0x1c2a494c2cd0b41 0x1c0c38080b90c2a 0x23ca4a7c50712fa 0x126c203836306de))) (q (q (w 0x1c3c38086f90e12 0x25f4383827d09fe 0x263605c870b0a0e 0x1c2c1b584e70cad) (w 0x13fc38785070172 0xff41b088f28caf 0x269c3fd8657129e 0x1c2424d8407131a)) (q (w 0x13fc38787010df2 0x141c4be870704fa 0x1c3c2a980b90e16 0x6dc2d3465789fe) (w 0xdac34984d1016e 0xcb41fe88c50732 0x1c3c2838701080e 0xd2405c899509fe))))) (q (q (q (q (w 0x195c383827d07c2 0x13fc38785530df2 0xbe4179893a8b4f 0x195e2d384ff0e0e) (w 0x269c3fd860d0bed 0x1c04384849b0cae 0x25f42d3827709fe 0x2e438587030a0e)) (q (w 0x153c37787108173 0x13fc3878707065e 0xcbc2fb460d8b4e 0x9dc30680b907c6) (w 0x2e628384ff0b4e 0xb8a2d3c85b0779 0x183618d8317009e 0x195205cc5050171))) (q (q (w 0x195e25484af032a 0xeea123c2470abd 0xf6c06b8531100a 0xa042e748f3847e) (w 0xe744ce494f850e 0x1ffc130498d8d26 0x26460268172931f 0x26044d4c81f04c5)) (q (w 0x27062e082609303 0x111413187b70a35 0x272e25684a90356 0x217a4e6c00701d1) (w 0x11fc25686050356 0x273e312846890bf 0x8244e8c9970d61 0x275619983ca93a7)))) (q (q (q (w 0xbb41e349d7819a 0x276e1a8867293b3 0x127c03282890619 0x277e30583b693bb) (w 0xb1c1f983390c2a 0x20ca30ac32d0dfe 0x223c4cb48338b96 0x1ac41e988c510d2)) (q (w 0x1c3c1f5871109aa 0x1c1c13e80b90e1a 0x21de05b8876911f 0x73a4e7c9cf0bbd) (w 0x2786117822b01b6 0x18624f1c50312f9 0xa1421583b70c06 0x207c12f49e5858e))) (q (q (w 0x14940fb886913cf 0x1c2c24f89c30942 0x1c0c19686150dfe 0x12b230ac5010e12) (w 0x6ac29889e988fe 0x26cc3d8883f13d7 0xedc42f856a93db 0x127c37f85a1057e)) (q (w 0xce430a886913da 0x1c441e985030e02 0xf8438186b107d6 0xda42808709119e) (w 0x223c383827d06de 0x223c4f180b90e1a 0x15ae383827d07c2 0xc6a30ac49b13c9)))))) (q (q (q (q (q (w 0x223e02780050542 0x27962d089e385c6 0x14bc32784b70771 0x924400852e8c9f) (w 0x41a400c4d507b6 0x80c43b49ef8046 0x14624f8c6f910ef 0x13541ed82490ac6)) (q (w 0x172c11982648ac7 0x27d605b86f893e7 0x229c25d49f78702 0x97c24e881e93f3) (w 0x14fc24582330e16 0x27c24fdc7110a76 0x122c4e149f189aa 0x97c472851893fb))) (q (q (w 0x17e441785cb0ca2 0x27c438889f713ff 0xce441a86930412 0x27de2848708906b) (w 0x18ce24385cd0c65 0x127c3dc85c113a1 0x1a4c10485090e12 0x249c37f88350e02)) (q (w 0x274605c870d0ad6 0x145c385842108d1 0xc24269847f0916 0x8cc483853f0a82) (w 0x18943fe825f13ba 0x26cc33a85c10ca2 0x1424384849f0f72 0x1b2c38289d10e22)))) (q (q (q (w 0x19ec3498209067e 0x20d438083fd063e 0x15ac49386ff06b2 0x1c1c13e80b90e1a) (w 0xa0c15588108843 0x1424384849f088e 0x1a4c21080350742 0x1c041fe867b063e)) (q (w 0x15ac49386ff106a 0x1132155c0b90e1a 0x21a2210c57f0c3e 0x100438544478a4e) (w 0x1504269848b0976 0x8cc22387110a7e 0x26cc2e088a704be 0x8244fb849f0f72))) (q (q (w 0x20d438082ab0d26 0x1c342b589270dfe 0x23f42fa42ab8172 0x10041bf8469088f) (w 0x20d619c82c7050a 0x241e10489f113f5 0x274618d806905c5 0x122c1bf827f0c19)) (q (w 0x272c4f8871113fe 0xce410489070dfe 0xdac1fd87010d26 0xebc15583990746) (w 0x1c3c2b5870704fa 0xf32155c0b90e1a 0x27fe15f89fb81c6 0x21b240fc81f13a5))))) (q (q (q (q (w 0xf161e289a30cc2 0x2806349839d0be5 0x280e29384d510d2 0x14ec11984d31401) (w 0x280c388848b0a82 0x249c05c870d132a 0xe744834a018ad6 0x280419983650d26)) (q (w 0x2e4386870704fa 0x28062b589270dfe 0x1ac437d823913cd 0x1c24462849f01c6) (w 0x1c041a283cb0a12 0x9f449386ff1402 0x1c0c387856b0e0e 0x8cc4f34a018556))) (q (q (w 0x82440f8711130a 0x82441289d2903f 0x2654473871109aa 0x19cc43c886c904b) (w 0x207c24d870901ba 0x209419687cb0e16 0xf1c1e5869300a6 0x28041cc836106d6)) (q (w 0x1c1c13e82ab0e06 0x2e4386870f0ad6 0xfcc49386fe8557 0x23a437c481f8e06) (w 0x1ac434986fb0412 0x207c1e580cd01c6 0x249c4b5486d8e1a 0x207e40f886d068a)))) (q (q (q (w 0x188c388890f08d1 0x266425a85c109aa 0x82411c889d04be 0x152c05c870d0e1e) (w 0x1c2c37d86b1057e 0x271434980cd01c6 0x25f44b583c70796 0xe641d1836106d6)) (q (w 0x9f405c82ab103e 0xaae387856b0e0e 0x1f0225ac4d50e21 0x266240fc4810906) (w 0x17ca436c2090476 0x2dc1c345f38492 0x243e4088693105a 0x1c0424f82850672))) (q (q (w 0x140428187090df2 0x1c3438182ab0dfe 0xea42b589270172 0x2716383827d0556) (w 0xf1a4e9c4ed0a75 0xc244f3c333057e 0x19d441687fd070e 0xa1434980b71022)) (q (w 0xff418f86ff093e 0x1be428087090752 0x271449385030e02 0x9f415583a90ad6) (w 0x123c25549c58e0e 0x280e11d866a9403 0x193e1ed80d70c9d 0x2714493850312d5))))))) (q (q (q (q (q (q (w 0x9f42b582ab0752 0x1bac349456b8e0e 0x27160f285408dd7 0x13e2502c32f0ad5) (w 0x6ac4004a0783ca 0xbe425686b11413 0x15ac387832f07fa 0xff2505c0b90e1a)) (q (w 0x282c38883ed140a 0xeda505c7030ad6 0x111425449a5934a 0x17fc3da8515141b) (w 0x183c1ea85cc941f 0xc141408125076e 0x22043dc837f0976 0x107c28a8651105e))) (q (q (w 0x283c254893b088a 0x1354172845f091a 0x281c2a043d58672 0xbbc23b460f8a76) (w 0x283e0d58260940f 0x11a233bc49d0ced 0x122c38582c70802 0x127c4fb4a1188fe)) (q (w 0x284e2af863493ef 0x183c4b8c36912e1 0x285e3188486942b 0x12a250cc5091275) (w 0x12aa50dc2b1055a 0xc3a50ec4ad056e 0x561438385002a 0x2652143c5050e11)))) (q (q (q (w 0xd0a50fc48b092a 0x2261bf83850112 0x12aa1a1c2db0799 0x23c1a04a218322) (w 0x11da511c4bd0976 0x11a2512c48d05a2 0x1882173c2eb05ce 0x122c50d4a278abe)) (q (w 0x28ae29984a89453 0xd0a490c9211445 0x1324116434381ce 0x1540b944c98a7e) (w 0x28be0ed81ce945b 0x1faa518c231045e 0x7c2519c2b50572 0x98a51ac5b1036e))) (q (q (w 0x2741aa4a378b82 0xb444d78a39879a 0x1a4a51dc27707c6 0x25841fe8399104a) (w 0x1a4a412c2730e0e 0x25841fe839913e2 0x9cc380870f0e0e 0x282c1cc83d493e3)) (q (w 0x1bf43828707065e 0xf562b587030e1e 0x26724f8c33313e1 0x153440885cb0f6a) (w 0x1a4c2828709093e 0x1c1c4b083fd0732 0x28f605c82730e1e 0x1c343808a3b07a9))))) (q (q (q (q (w 0x9dc2fb43d58ad6 0x19da51fc56b065e 0xf4c1f187030672 0x15ac1ea870b147e) (w 0x20921eac70d0e02 0x1c3438782fd13e2 0x23144cb482584e2 0x14ac33489f18b96)) (q (w 0xcc422984a908fe 0x20941e986b10a16 0x13d4387870d09aa 0x209638883d504e6) (w 0xff41cc89070d25 0xfbc19c83310e1e 0x1c3438088250e06 0xf5413984f504e2))) (q (q (w 0xa141bf43d58e22 0x20964f8854c89eb 0x1c3c2828709093e 0xf561ea87110d62) (w 0x1f724f8c3ef07f9 0x23144c547dd813e 0x26c643489b0947f 0x146c34986590b96)) (q (w 0x62c02e4a418732 0x11ec25684770bb6 0xb4424683cd05f6 0xcc41fe45db865e) (w 0x1c1c2ed82ab127a 0xe6451f42ab87aa 0xff41988a048bb7 0x1c2c24e85db140b)))) (q (q (q (w 0x1c3c388870d0556 0x197c4fb87b88557 0xaac1e988690a5e 0x1c4438684d507aa) (w 0x12344e542ab8e1e 0x1a4c24e82090e16 0xe641fd893d0bb6 0xf543888707140a)) (q (w 0xfba2edc70d0e1e 0x282c4fbc27104e6 0x141c15585db07ee 0x114c32b42ab87aa) (w 0xccc25f43d584e2 0x282e24a860e8bb7 0xeb251fc2770556 0x28fc2b54a4384ee))) (q (q (w 0x291617083cc947f 0x26541aa800b013a 0x134c1198984948f 0x172c10487bd04be) (w 0x122c5234a498a9a 0xaac17e860f1497 0x293651f827304e2 0x82424e84d30f79)) (q (w 0x28cc349870b120e 0xce41558a050732 0x1c0452687030e1e 0x2812483ca3f0e1a) (w 0x241e51f8907074a 0x1fac4e18453119d 0x26ac12f4a3f8916 0x1a4c237820902a6)))))) (q (q (q (q (q (w 0x35c38486fb0802 0x1c041dd8509019a 0xce430186250b96 0x19dc33a89b30a9a) (w 0xf4c387849d058e 0x241c1f287030d62 0x1c2a37dc70d0556 0xf941fc86fb147e)) (q (w 0x1c1c483881307da 0x1faa37dc2ab05fa 0x1274384870b08a6 0x239412f4907893e) (w 0x28f437d48e58f7a 0x19dc19a84e09357 0x1fac2c1870b0c92 0x11140a081ad03aa))) (q (q (w 0x1ef428d826304be 0x1a4c33d839d0412 0x12cc29386cb0e0a 0x172c40887b507a6) (w 0xfe4483870f0a9a 0xf9438186fb0172 0x1c020eac2ab1356 0x75637d81d50a0e)) (q (w 0x1932155c48b1395 0x7dc12f43358abe 0x16042cc815c89c3 0x241e28187008df7) (w 0x23724d5c4950a75 0xf2c1e68333057e 0x28f6246847691bb 0x1eae1b482f30f55)))) (q (q (q (w 0xf1a526c48d0951 0x8ec12f4a399472 0x294611d8260949f 0x294e277824d0a7d) (w 0x258425781ab1301 0xf840ea870708ae 0x1c2424f83e30ad6 0x7543818a050a02)) (q (w 0x15642cb815a9303 0x204423284ba8b2f 0xa0401a8594940b 0x157c2eb84450646) (w 0x6bc10283dd0fbe 0x265c4f681ab035a 0x1ac433d82490f62 0xb9436586fd0e0a))) (q (q (w 0x127433a87b90b82 0xe641fd87110e16 0x1c0434987071286 0x250c51d81d5074e) (w 0x26041d387030e0e 0x25bc130459583aa 0x14ec2a085230466 0x165451c87cd05e2)) (q (w 0x1c2c24e87b90b82 0xea41d383e31476 0x1c1c38189811286 0x79427d459583aa) (w 0x1f360c581b48e0b 0x1f7e13982770ad5 0x1be424f8285121d 0x165419c85010e12))))) (q (q (q (q (w 0x75448381d50e1a 0x241e4fa86928b2b 0x12ba487c9610fd5 0xce427a496f863e) (w 0x26064b08a4c89eb 0x27b606a83d70b9d 0xf1a4fac505080d 0x9f2526c2f905e2)) (q (w 0x125c29e4a5585e6 0x9f424a85ee94af 0x296e1a4883d14b3 0x7560ea84ff0b29) (w 0x193a2cac2bf0c11 0x16541db4609847e 0x1656417880306fe 0x1c2c24d84510e11))) (q (q (w 0xc5c15785a08c9f 0x297e1b087ca94bb 0x28e2530c7ab0a75 0x63c0b74a63859a) (w 0x1c24200842a94cb 0x299e18b880f04fe 0x11da534c0cd01f9 0x74c2714a6b919e)) (q (w 0x157a536c4bb0982 0x274c13e4a6f835e 0x25c11649d3907a 0x263e434898e94e3) (w 0x29ce13e84910c1d 0x297a53ac04d0631 0xb3c51e4a5f86d2 0xf1604e83c4947b)))) (q (q (q (w 0x1f2e16a87cb079a 0x29de22481290859 0x165253cc4b703e1 0xb6418c4a7b8672) (w 0x29fe17884a894fb 0x195a540c49b0f71 0x2a0e13e832b08ae 0x9f2336c2710cd9)) (q (w 0x2a162458a3312e2 0x203a543c14b095d 0x18da4e8c29513a2 0x29fc32b463785e2) (w 0x18de31b893a9513 0x146a545c1cb0461 0xd2c1e547c78f8e 0x2a3e0df88f6951b))) (q (q (w 0x2282505c2771415 0x374339415982b2 0x4d60a281349523 0xb3440a83c5078d) (w 0x205619c8380878b 0x2662549c33906fd 0x216c1c34a9589aa 0x8243e14a97876e)) (q (w 0xe9c14a893a8f87 0x75437f87df0652 0x142431b4a998e0e 0x197a54dc317059e) (w 0x1234295870b1502 0xa5454c870908fe 0x24f438784d51536 0x1f7c19483a7074a))))))))) (q (q (q (q (q (q (q (q (w 0xf6c38381d50dfe 0x2a0635887110e06 0x21a44f5c9eb04c1 0xce42ca85c10cbe) (w 0xca41cc8a810e02 0x1c1c0ea86ff0fbe 0x1ac4388870307b6 0x203c2598a6a8b2b)) (q (w 0x1bfc38387df0652 0x185c5334a6b83aa 0x1114535870b0c9e 0x9c440784a91276) (w 0xff41f782ef0cce 0x1c1c3ef83290b2a 0x88230bc1d50dfe 0x282438745b98b72))) (q (q (w 0x185c2d08501095a 0xfbc138866705de 0xca4381859507fa 0x1c1c0ea86ff0fbe) (w 0xf222cac7110d62 0xc5c18c83891522 0x24f41f182cd0713 0x75437f87df0652)) (q (w 0x260c32b46178e0e 0xca42b582b9055e 0x298a333c7070fbe 0x1f7c30b866707c6) (w 0x165425981d50dfe 0xc5c07d89468c2f 0x1f7c194828b0636 0x15ac38381d50dfe)))) (q (q (q (w 0x6ac4c7494787c6 0x12a44c7c4af08fe 0x2632504c71108ae 0x19a433285cb0f6a) (w 0xc5c50d847f0a56 0x1c1c3ef832905aa 0xddc28a498d89aa 0x11943da842b0976)) (q (w 0x126c20088111266 0xf544cf8709088a 0x1c3c26a898d0e16 0x15ac4a387011412) (w 0x185c1fe83d307c6 0x1bfc3ef83290b2a 0xdde388870703aa 0x1ee421380b703e5))) (q (q (w 0x170452086f91046 0x141438489b10412 0xe9438787010d26 0xca41f783fd0756) (w 0x1c1c0ea86ff0fbe 0xddc38680b904e2 0x75433386fe884f 0xddc38680b904e2)) (q (w 0x263c50d4595884e 0x1f7c19483170562 0x209230bc7110e0e 0x1c2c1ea87090936) (w 0x13fc387861705aa 0x109c05c86b10e22 0xff41e983770e1a 0x1c1c3ef83290b2a))))) (q (q (q (q (w 0x28e21bbc1d50dfe 0x250c1d3842787c6 0x185e28089ac8b2b 0x19aa333c81314e5) (w 0x15144d682330c9e 0x12a40d5852308a2 0xe9c4098495095a 0x1f7c19483ab1286)) (q (w 0x75437f83770e0e 0x1a4c10489ca8c9f 0x1c1c3ef83290732 0x1bfc1bb856b092a) (w 0x1ac6327870f03aa 0x9c41578a330c19 0x1f7c19486b1104b 0xddc38381d50dfe))) (q (q (w 0x15342e586ea8d63 0x125c4448524928f 0x115c25484af0a66 0x263e1fe898d9026) (w 0x1c1c3ef83290d62 0x26b60ea86ff06ee 0x12b446787cd08f1 0x243c245845308b6)) (q (w 0xca435883fd1026 0x1bfc38383770fbe 0x126c4a349b183aa 0xa3425787090356) (w 0x26c4385860d0562 0x204c1f689ad0e1e 0x1f7c19486b107fa 0xddc38381d50dfe)))) (q (q (q (w 0x1a4c1ce82aa8d63 0xca42838701118a 0x1f7c48784570e1e 0x1bfc35880b90e0e) (w 0x1c3a155c37703aa 0x153427f85cb0dd6 0x12bc38481ab0936 0x1c2c30682b1051a)) (q (w 0x1ac405c82710556 0x75437f87df0652 0x110c38442ab8e0e 0x6d452481450936) (w 0xae415788750d26 0x1c3c307856b092e 0xe64201864f078a 0xf943e5870b07fa))) (q (q (w 0x1f7c19483770556 0xf160ea86ff0e0e 0xeac38783991491 0xff41e280b90d26) (w 0x1f7c19482ab07ca 0xddc0ea86ff0e0e 0x1c2c24d82868c9f 0xf941e2864f0f96)) (q (w 0x1f7c19483770556 0x7560ea86ff0e0e 0x14ea143c7110aa2 0x250c29183f70922) (w 0xb1c4ef86068557 0x13d420085dc86ef 0xaac384870b050a 0x1c34254844508a2)))))) (q (q (q (q (q (w 0xe9c05c84950e02 0x1c1c1cc83ab1286 0x1c0c383898f0a8e 0x154c38742ab8dfe) (w 0x141420384d0878b 0x193e274853c8923 0xa1c0ea82ab0789 0x1ac6250853a8557)) (q (w 0x181c375c7fd0c55 0x239c3808a110e16 0x140438485030a76 0x1bfc0ea854709da) (w 0x1c1c4b083eb063e 0xf1419880b90e1a 0x75438182870556 0x1c0e4fc85f08557))) (q (q (w 0x12a23e5c5690441 0x6d23efc27d05f2 0x53c29185450322 0xc9424a84ad0952) (w 0x1c1c1d589431026 0x7541e282870556 0xff4383898c8a8b 0x7541e282870a8a)) (q (w 0x2652155c2ab065a 0x122c13e854586c2 0x27c1aa48c5892a 0x94407183cb0462) (w 0x148c258819102e6 0xb4c2a0853b09de 0x2e451d8a3905e2 0xeac4a183a70752)))) (q (q (q (w 0x154438883e50e0e 0x2852169c1d50556 0xf9438380b9118a 0x75416983c4918b) (w 0xea41768a38928f 0x2e44628943074e 0x1c441f28947056a 0xaac0ea87070aa2)) (q (w 0xb4c1928942918b 0x7541e288c50e0e 0xff41f286e685a7 0xb4c15581d5064b) (w 0x18c2ad864a8dcf 0xc344ee8a6d0382 0x16c43fd88a703e2 0xe1c2fc85f50be2))) (q (q (w 0xccc0fb86f9120e 0x265429282850802 0x128438687090e16 0x2e428088e70e02) (w 0x13b428189d30cf6 0x2584197833106b2 0x1434143852707ca 0x151c36586fd0e0e)) (q (w 0x1bfc16982ab03aa 0x7541e286e7063e 0xa1e19683248173 0x2e2192c3e5124d) (w 0x75415582d3050e 0x14ec29184a88173 0x35c1dc41d5892a 0x9c04c8106850f))))) (q (q (q (q (w 0x1c8c24e87168557 0xf1616d82d705a7 0x8c2325c2090e4d 0x1ffc528467b82d2) (w 0x1b9e0b682308d97 0x1c2611d88c114a1 0x81611a820504bd 0x8bc385c1db0461)) (q (w 0x1ee411c89c0918b 0x251e252831a920f 0x1c7c007800d0da1 0x263e1f58540931b) (w 0x1c823d9c7b30cd1 0x26c624f89ad8a02 0xe640d587c30d29 0x26c439384d50a8e))) (q (q (w 0x1c9415a87eb0e52 0x1c8424e87230a0a 0xae425782b9093e 0x67c09a49c1856a) (w 0x1fdc3e741358046 0x1c5c15782730e3e 0x6b453749c19382 0x1c5c3fb831a93bf)) (q (w 0x26324fcc723093a 0x14842544a098012 0x284424689429423 0x1c5a508c9f90e3e) (w 0x29ec54983b7060a 0x14ac32f882f1006 0xc1619c854b0a8e 0xc14520c3db0d65)))) (q (q (q (w 0x1ca426a893d0e32 0x1c7c23f848d0916 0xc1639289f90732 0x11dc15f8a41076d) (w 0x152c19c84bb07fe 0x290450c87189483 0x145432888031102 0x27e42a3839909aa)) (q (w 0xc1425484450e4a 0x270438f8a110e4e 0x2a144098a0a860b 0x1c7c50883050e52) (w 0x882182c9f91382 0x8ec1e58a11819a 0x9f4389836906c2 0x11e4512815302d2))) (q (q (w 0x1c844e0871f0866 0x68a520c6f9093e 0xf1c2398a498872 0x14ac13e83d306c2) (w 0x290423f848d0946 0x19643298569107e 0xe6438f84d50a2a 0x127c39089c10a8e)) (q (w 0x282a520c4450df2 0x1b42531ca85107a 0x110c09a81331096 0xd841e383c508e2) (w 0x12a4246827d06d2 0x1c8437c8a41095e 0x298c3948725093e 0x27e4182871b0a1a))))))) (q (q (q (q (q (q (w 0x1404393871f1382 0x260c38b849f0e42 0xc164fc83050e36 0x12bc1e2c1490345) (w 0x13440e4898d0366 0x24ec247847108e6 0x1b441b5836109fe 0xb3c16c807104fa)) (q (w 0x270438f83170636 0x127c38b89f9060a 0xc1428287210df2 0x26360b4822e860b) (w 0x692182c3fb0609 0x27e60b48857094a 0x692520c4a7034d 0x10e45204a638362))) (q (q (w 0x299e22081a89483 0x29ae48281370351 0xcb418c4a6f82d6 0x14fa540c06b14e7) (w 0x299c1824a9183b6 0x1c8c24d872100aa 0x1be40358a8105b2 0x15a430486b285b3)) (q (w 0x17c42fe883f0bf2 0xc1413f83991526 0x24da304c5470a96 0x9dc19486f9059e) (w 0x11cc0d44a818e3e 0x2a6e1c683049533 0x5a439486090e25 0xac37c81a9150a)))) (q (q (q (w 0x1c6c18282a1004a 0x2704540827d14be 0x2a6c38c87250e3e 0x88406b86b2953b) (w 0x1824394853f0466 0x6a40a981690e26 0xdac1b480730882 0x1c6454985f90ad2)) (q (w 0x9f452f871b1536 0xe6438f89c11502 0x152c182827f0e4a 0x6a2304c6f9153a) (w 0xac54c4a9b8056 0x168449d82a1062a 0xc144a1893d065a 0x2a0430485050df2))) (q (q (w 0x9f2304c71f1382 0x3741e54427884e 0x1c7c13e836906c2 0x1c8414c86d11382) (w 0x1c8c16c83050936 0xd441e34a818c12 0x9dc16683e3084e 0xa544e0871f1502)) (q (w 0x126c39082990da2 0xb6418286090e46 0x24d61b48934884f 0x2a061e6809d078d) (w 0x1c8414a89c11485 0xc1430487230936 0x2a660ba81a29487 0xb6452182e3126d))))) (q (q (q (q (w 0xb6621386090df2 0xcb416c849b1359 0x250a16cc6090e46 0x1c5a213c3a91302) (w 0x12a2304c2d91362 0x127c390843707f6 0x260618282d90e2e 0x13540d381ab0f85)) (q (w 0x1a5439280250056 0x24f43948505053a 0x1c9c4c0848d0916 0x1c8c39086f90c12) (w 0xb6438b849d093e 0x1c7c2a389c1060a 0xd841e542d98732 0x1cc18d430586d2))) (q (q (w 0x101c268850a8c13 0x21f643e86088f87 0x260623f84450955 0x169e19c85a709e9) (w 0x26b61de885b06fd 0x13fc268836b0759 0x37c06d86d09363 0x11e417882de9383)) (q (w 0x1c7c5044a4388fa 0x2a760e5822c9413 0xc6418d82ef1289 0x2a7e2208136928b) (w 0x2a860c881950a81 0xe5601483950181 0x68a551c149026d 0x26c1154aa58262)))) (q (q (q (w 0x644256409b845e 0x2aa641e83ca954f 0x12ea555c1bf0979 0x6c443945618ac2) (w 0x2f449c4aad8232 0x15240ff88f69273 0x2abe0ed825691ef 0x8e447b4ab18322)) (q (w 0x20a641482629567 0x295255ac0970215 0x29561e883cd06c6 0x29ac09b811902e9) (w 0x2ade53580511176 0x2ae611c81ff1171 0xdb40574abb8a92 0x59c51840af83d2))) (q (q (w 0x152445f88b886db 0x42408381a89173 0xa5402a8a6a957b 0x20a214ac31b0632) (w 0x8e41304abf83fe 0x2b0e05b8aba9583 0x299623e8a6508ed 0x6dc0df82310e59)) (q (w 0xc641568a54958b 0xccc2604ac7863a 0x2b2e20084ba9593 0x12fa566c1bf097d) (w 0x6fc0f74acf914e 0x106420d84a895a3 0x14de29b870495a7 0x1c1606e809901f9)))))) (q (q (q (q (q (w 0x2b561aa83630799 0x22642964ad7937e 0x245614789149133 0xcac32b82b10635) (w 0x152405b8abe95b3 0x21e6037887895b7 0x2b763be84d50f01 0x2aca56fc28d1025)) (q (w 0xbbc1714ae1837e 0x2b96200877a95c7 0xa82496c5491259 0xabc1504ae78562) (w 0x134423a87c295d3 0x26643be84d30a0a 0x924286839d152a 0x1aec4bf881b03fe))) (q (q (w 0xeac4f84aeb87e2 0x1404150827104e6 0xc6c18c8aeb0efe 0xfc440c881712ce) (w 0x7cc09381a90a4e 0x2c44cb85c11046 0x255c04c881b03fe 0x25f418d8029156a)) (q (w 0x25fc40c881712ce 0x183a4f8c3f10d76 0xfb417882a10a02 0x5a4171827104ee) (w 0x1df457089770462 0x27c440380f70632 0xa455a881b0162 0x25fc40c88170636)))) (q (q (q (w 0x259c4be83f10d76 0x8e4269899893e3 0x5a423a897709a2 0xa841ce827105c6) (w 0x13fc282877f117a 0x206c04c81ff13e2 0x1aec0148957156a 0x25f418d831912fe)) (q (w 0x20641f8881712ce 0x49c2d985c093e3 0x152411c8ac304be 0x10043be45b383fe) (w 0x188c23783fd1362 0x9dc17785c106a6 0x1dec171840704c6 0x54c11481690356))) (q (q (w 0xac4bd81a9034e 0x213c06d8879051e 0x15240ff85b312ee 0xc6c4bf86bb0a96) (w 0x3344b38319057e 0xfc440b89f101fa 0xfc438d897d1032 0x8a402988b08453)) (q (w 0x259c40c88170632 0x8a64b3832d07e2 0x15e02b80591141 0x12a22d9c4010979) (w 0xbc423e481788ae 0xf8c1e6481988f2 0x123c23c42d185a2 0x8ec48c854c9143))))) (q (q (q (q (w 0x56c2ad859a9233 0x3400485d082b7 0x4240d149778f1a 0x24083800d0012) (w 0x2436a49b1801a 0x8c236ac735001a 0xc7c25649f181c6 0x182e305830a9587)) (q (w 0x2bae0b380670349 0x6940d1804b13dd 0x1b5600786d493df 0xf4c1ed85410e51) (w 0x2bbe0b3810895db 0x37c1174af1845e 0x2bd604d89ee95e7 0x8ba4d8c00f1361))) (q (q (w 0x2bde0af8af595ea 0x2be61e0836306ad 0x150429e836f09f1 0x226644c851695f7) (w 0x12ac25782f50ca9 0x2bfe036890295fb 0x45a580c0db01f9 0x422581c06700da)) (q (w 0x68c0d3816100da 0x27c1e841618362 0x2c1e0ef822a960b 0x2c260a581470345) (w 0xd4a4f0c24f13c1 0x247c27c435386c6 0x247e24b8aac89f3 0x124e0b1849308f1)))) (q (q (q (w 0x2c2e0af8903045d 0x13da583c1d9160d 0xf4c1fe44f789f2 0x2c364b084ae89f3) (w 0x12aa587c47f15d9 0x2d40544b118916 0x2c5616383089627 0x3f258bc2c70615)) (q (w 0x24e258cc0bf00da 0x2c64084834f110e 0x221e0b4816701c6 0x3f258dc0e3045d) (w 0x1d7a58ec0bf004a 0x13543444925924a 0x73c1184b1f8d1a 0x18762c5861c9643))) (q (q (w 0x11f2591c1691485 0x9c3e84b2582d2 0x19ce3398abc964f 0x1f0a594c06d0351) (w 0x100c2214b2b8a0a 0x5a44fa4b2d8a0a 0x2a7404e809b09a2 0x68c0b48afc93eb)) (q (w 0xd4e1e08352965f 0x69a598c4d10a0e 0x9c0d34b338266 0x58c4504b358042) (w 0x2ce60a584aa966f 0x2c240d3804d02e9 0x2cee0a581470232 0xf56139896107a9)))))))) (q (q (q (q (q (q (q (w 0x271624589c511cd 0xc2a59ec8130a81 0xfcc16386750ffa 0x2d0603081a4967f) (w 0x2d0e277824d0a79 0xff2543c459150d 0x122c29e4b4592c2 0x2d2616383ba968f)) (q (w 0x10aa430c8610855 0xe7443b45618ac2 0xd401987c090ef 0x2d2e16a83188f83) (w 0x94e129811f04a9 0x168415082ef0c19 0x10043e289a684ab 0x2d3619c8a968f8b))) (q (q (w 0x2d3e39e839d0d2d 0x2d46393839d0d29 0x2d4e348839d0ba9 0x41a5aac2ed148d) (w 0x68a5abc0dd01c2 0x1ac14a404d809a 0x13602681a6852b 0x2d660a78149034d)) (q (w 0x1eb256cc27115b1 0x2bf23d6c27105c6 0x37c07e4b5b88b2 0x2ad2580cb01020e) (w 0x2d76116822f02ce 0x28c0db84d303d1 0x20fc078821f0a5e 0x2d7e11f85790b6a)))) (q (q (q (w 0x15025b0c4f304f9 0x105c3ed4b6384a2 0x102620b84088fb7 0x14da114c3730451) (w 0x27457c453786de 0x126620d849895f3 0xf9a54fc02b153d 0x154452843e789ce)) (q (w 0x196e007865a94a3 0x16ea5b2c32b102d 0xfc440a45bb8a9e 0x247e090891e902b) (w 0x181a5b3c16314c5 0xfcc27a460787e6 0xad615a882489eb 0x28622b1c54f0ac5))) (q (q (w 0x1414a48258a06 0x25161b48944852b 0x2d6a0adc10102b5 0x153c4c54b5b8232) (w 0x561fa80149317 0x2002494c2711251 0x154444648018a9e 0x169e1f985a6911b)) (q (w 0x2a5a4d6c3f11359 0x10443794a9787e2 0x2da624e8b3e8de7 0x16523e2c49b0f89) (w 0xfd430a45958752 0x272e2a989ca8c2b 0x2a4a4cec5531339 0x72c4fa4a9387e2))))) (q (q (q (q (w 0x1c262a887088397 0x2ab24a2c7ab1289 0x2c1b649f58242 0x19de1f9867686db) (w 0xdda51fc271147d 0x1cc43e437787ea 0x280e2a88a0290fb 0x2d3248cc5511231)) (q (w 0xfd441a4aad87e2 0x29ee1f88a7a906b 0x133621f84cd119d 0x2d3602983c305c5) (w 0x223236ac7350da9 0x2db639f8b6b8492 0x27325b7c4010859 0xb5456349cd800a))) (q (q (w 0x2dce21d8aa296e3 0x63c0ba4b758056 0x2de6239805516ef 0x2dee0398937034a) (w 0x2dda5bec3330791 0x19525bbc1a3009a 0x106c4e14b7f84e2 0x12aa5c0c41704f2)) (q (w 0x1e725c1c4190836 0x11725c2c763050a 0x1eb4150445d96fe 0x155a5c3c87d16ff) (w 0x1444f74b8980aa 0x11dc02a816e9717 0x194040416f88f2 0x2e3e0378914971b)))) (q (q (q (w 0x22ca5c8c3391359 0x3c55e4b9380e2 0x3400785d4972b 0x1dca5cbc7910012) (w 0x11ba5ccc76f09aa 0x102c18d4b9b858e 0x125c2a0440b834e 0x125c27b8a56973b)) (q (w 0x1e3426a8794973f 0x13544bb4ba18f22 0x3400785d51012 0x11e25d1cba10012) (w 0x3c0864ba582d2 0x2e9e20b8009001a 0x1dfa5d4c00f020d 0x1df25d5c6c707b6))) (q (q (w 0x165a5d6c6c507b6 0x5ee080804502f6 0x7a22cbc5830b79 0xc721b3c36706ca) (w 0x8b22dec07111c2 0x2d4438c48e1813e 0x2ebe1fd8a5c96a3 0x2c160728b050459)) (q (w 0x3c405280a700ad 0xb6c4df40a581e6 0x26fe1ce881481e3 0x12ba22ec45d15f9) (w 0x3944f74bb1865a 0x2ed616a85a09767 0x14de29b83f70a49 0x80c1ce80b70f75)))))) (q (q (q (q (q (w 0x2ede0df81f08f77 0x1a4a5dcc24d0459 0x18243494bbb926e 0x2b640398692977b) (w 0x1a841f0827d05aa 0x1a4e5dd83e507c6 0x2eee349850312fd 0x135445f8b6b0d1d)) (q (w 0x1aa434a85070d4e 0x1a4c4bf8bbb177f 0x15244144bbb87a6 0x204c1458bbc9053) (w 0x1a4c4bf8bbb0d56 0x2efa349c3f90d42 0xf94355869d0a06 0x1a4c34d896507ea))) (q (q (w 0x1cc205469387a6 0x3400786908817 0x2eee35080090d42 0x424c9c9930a7d) (w 0x1e24007800d0012 0x2efe0af809a977b 0x2f0600780090211 0x3c00680090db1)) (q (w 0x10043bc4bc38eb2 0x20d624d8834978b 0x2f1e09381530345 0x1401181750349) (w 0x2c5624e8b149793 0x2c5e3918b170e2d 0x3400780090b7d 0x3c4bb4bcb8f0a)))) (q (q (q (w 0x87c021815c92ef 0xce45664bcd843a 0xa141638796959b 0x26a25e7c30d0616) (w 0x127c18649a98402 0x16e41dd4bd1850a 0x2f4e09781a68b73 0x29425eac5510a61)) (q (w 0x8fc5ea86690b96 0x6ac50d847f0d72 0x12bc1578b4507a6 0x25844aa827d0562) (w 0x90c12349558ed2 0x91e0cb8af48487 0x4b2528c2db08f9 0x2b4400b8bcd021e))) (q (q (w 0x1efc4118bb7037e 0x2f5e00b812c97ab 0x2aae3b78b991555 0xec61d8835b1245) (w 0x1fd25ecc8fd08d5 0xb5c18c4bdb80d6 0x2f7e03687f497bb 0x285a5f0c15317b1)) (q (w 0x1f2c2a64a178b02 0x6cc0d886dc8f97 0x1684139895497c7 0x1c43fa4955865a) (w 0xd061a084c097cb 0x156c2c7859b17a9 0x134c2684bd58086 0x249c1e983bf111a))))) (q (q (q (q (w 0x18e44aa86570572 0x149c3b4832d1252 0x2f924aac4070476 0xabc52e87cf05ae) (w 0x2f963b4892904fa 0x2a7a4aac45f12a9 0x8840a981a9120a 0xcb43048be792f2)) (q (w 0x2d2a5f4c86f00e6 0x17043df8be9065a 0x1cc11d855104be 0x20ea5f4c50510de) (w 0x2fa65f48beb89fe 0x2c45f6c0cd1085 0x208c3df8bb7043e 0x154444d8bef837e))) (q (q (w 0x7fc34e4bf18476 0x1dbc4378bf117e7 0x5c5ea4bf18e32 0x2b4410f821d010e) (w 0x170441187bf176e 0x20ea5eac1bf04be 0x1b6c3a18bd50a02 0x107c11d85510e32)) (q (w 0x4b430e844c97eb 0x2b4409d82a9002e 0x176428b8519176e 0x15442e186530b52) (w 0x1dbc5fa8bf0889b 0x2aaa2d4c76d17d2 0x16d4453821d08ce 0xde40df8201089a)))) (q (q (q (w 0x1dac28288950c76 0x149c38c85a90936 0x2d2c5f3444d8476 0x1efc19680730c12) (w 0x8ec2a8825f0b82 0x14015887c88cf 0x54c2d4c1a914d6 0x255430ec9790442)) (q (w 0x13fc039823b0f7e 0x154444d84670eda 0x1fa233c72f0476 0xc04144865380ae) (w 0x14440d58a770856 0x13444e584ad07fe 0x258426984df08fe 0xf8444685310d72))) (q (q (w 0x2141a883cb07a6 0x19c34187f51042 0x1d9c3a1806100da 0x12cc45586db0ed2) (w 0x15b42e1883f0c22 0x97c2e087b90b8e 0xe842eb43018aa2 0x62424280a9073e)) (q (w 0x15742aa81ab0ab2 0x4ac09481a700ae 0x3f405888b9024e 0x170c066821b01a6) (w 0x154412f85c50ae2 0x2a60de81b90476 0xe644cc84d3015d 0x3bc53b8056815f))))))) (q (q (q (q (q (q (w 0xdc426880a307fe 0x2bc5a2834909d6 0x37405a8b5f07a6 0x6c407e81f30dba) (w 0x69445e8127028a 0x2a411081530352 0x1a7410886b904a6 0x1da43b387430d06)) (q (w 0x22ac27f85270db6 0x18443df88230966 0x259c18085c30af2 0x154412f85c10f72) (w 0x11343b584670ea6 0x1cbc0de81b90476 0x2c453440a98e32 0xc0405481f1043e))) (q (q (w 0x259c3df88230ea6 0x8ec12f85c10f72 0x1dac397844d0aa2 0x2cd2054c4670e32) (w 0x2fac05440af8356 0x13e429840a98a0a 0x11e44a1847f094a 0x2b22077c7691476)) (q (w 0xc063b688850802 0xc040d180ef0a15 0x3340a980fd00ce 0x8744b380b1024e) (w 0x20fc5db8ad1043e 0x1efc44087b917de 0x97c2e085c31046 0x1dbc0df823b0aa2)))) (q (q (q (w 0x3be467876b0e32 0xc060a981ab0349 0x1c643978bf301dd 0x8741098aaa81df) (w 0x170c3df8881107e 0x1d0c5ea825f0b82 0x6fc11d85510db6 0x80429383790ede)) (q (w 0x2a4077841f0c76 0x2a63978719089a 0x1ee44b380730c39 0x1dac3b6849b0f7e) (w 0x127424f8bd481df 0xde61ed87648427 0x12b2226c4731791 0xab4257446796f6))) (q (q (w 0x14c40bf815c89d7 0xf2c44283d308be 0x1b403387f5013e 0xc07e88430b32) (w 0x7bc0f880170162 0x1d0c35c8979019e 0x10c06681b70db6 0x1efc41f821f043a)) (q (w 0x97c2e085c31046 0x6dc38c869d03fe 0x1cbc11d85510152 0x144622a8b108153) (w 0x1dc441d84d31145 0x17be2f7853b0956 0x12b230ec5391439 0x287441e489b92c2))))) (q (q (q (q (w 0x25560118aa29173 0x1dac588849b0ed9 0x138a534c1310292 0x162c2ac435d86ba) (w 0x2aae24d876a89c7 0x21bc09b844d0639 0x29a40d28501153e 0x11360548773034e)) (q (w 0x176a534cbc70439 0x176e4c283cb09a6 0x1d4a564c4571619 0x97c10985c117de) (w 0x1b72109c6db0e86 0x14044374b5f832a 0x20ec109889296f7 0x1c6424d876b0a02))) (q (q (w 0x794473876d0cd6 0x2a43b9819104a2 0x6ac39786b90472 0x15042748b5e9127) (w 0xb825afc1b30a7e 0x2f1e1e680fd115e 0x4c0de815702b1 0x334410821f0442)) (q (w 0x2f942248753178e 0xe641a8851b1606 0x12441fe836101de 0x129424a88930eda) (w 0x14ec3b587710916 0x1d9c3a1850509fe 0x1efc05487730db6 0x96c2e287b50b82)))) (q (q (q (w 0x8e434e871903fe 0x7440d5872f0d72 0x64412881db03ca 0xbc424582e082b3) (w 0x3f429d83cd00ce 0x2edc06689790162 0x5643b7890d17de 0x1dcc0c8825103ca)) (q (w 0x17043df88230152 0x1a7438c81ff04b6 0x6ac39786b90472 0x3342ed897882b3) (w 0x2d7c3b781bf121a 0x1efc054877302b2 0x7fc12d85c11102 0x1ae411c869d0e32))) (q (q (w 0x25e20acc1ab0e5e 0x243420080cd11ba 0x140427f876b0ede 0x1db444086230f7e) (w 0x6c40d986dd138a 0x8e42a385530ee2 0x2a43b981590d72 0x1c640ff825b0b82)) (q (w 0x1cbc35c82390d3a 0x46c09b41598356 0x65c5bb8bc904a2 0x1dcc2f7848b03cb) (w 0x1ed428281590152 0x1a740ff825f0b8a 0x1cbc35c82390e32 0x6fc5348ad08923)))))) (q (q (q (q (w 0x208c3df84910ede 0x1a740ff825f0b82 0x1cbc35c82390e32 0xe645a2449182b2) (w 0x13943b8883b1332 0x1da429f84d309ce 0x1ae411c80a90ee6 0x11322f7c4910e5e)) (q (w 0x2dec03985411202 0x2a43b982131076 0x12440ac86b90472 0x1cbc2f7876f0e32) (w 0x259c06685da8427 0x22043dc8bef121a 0x6fc12f85c10f7e 0x17bc3b7821317e6))) (q (q (w 0x2a43b987190922 0x84e39786b90472 0x113629a851d0955 0x113429d88e703c9) (w 0x147c5a241e58a02 0x1dc40f2853f09da 0x2a43b987690aa6 0x161a0acc21302b2)) (q (w 0xc01881290892 0x117c07740318b02 0x20ec018859902ba 0x141427f876b0ee2) (w 0x6e40de803d02fa 0x88410f80f30ede 0x17143df8579121a 0x1a0c56085c10b86)))) (q (q (w 0x1d0c0d583e512f2 0x1dcc38c86db0ece 0x8e40ac83d30152 0x1ee2018c72f0d72) (w 0x1414422896710de 0x2434110876f02a6 0x25e412f85c10f7e 0x1dcc38c883b07ca)) (q (w 0x1ae411c81590152 0x22a2077c0310e5e 0x7962e087bf121a 0x204c1f587691591) (w 0x1dcc3b4803101de 0x18c1590152 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14647012050793696149510),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,1053922586415644778),(10,846851936235817990384456908807),(24,963872586583769174),(38,96768768655499),(43,16616688715103144019930474951534026758),(68,6937420966373282454330931436748870),(77,103366643761299),(82,3166841946425577600608726120151796729356886022),(84,963872586583744598),(87,96217401974833),(92,1425502),(120,1058466323049701515),(131,91819019944070),(132,94018043199622),(133,98416089710726),(134,124804368777350),(136,14905419600110310195234),(137,92918531571846),(138,95117554827398),(139,99515601338502),(146,194620672491619),(150,1324114368224616454),(154,11879637135),(155,126455112851590),(161,130870057148278909912268808),(172,990909578249363542),(173,19949416044135956002979846),(174,1342130966025822218),(176,96218878623890),(183,8707921672960638042284),(184,1053944579064430763),(185,1053937981860438154),(186,1053944578930204810),(189,30225912776728252397215784),(196,126034501461787381667807244),(225,11289920815357093109778),(229,9003105586046356021395),(230,109412615340170),(231,133052988022930),(234,9335174018565091754189),(235,126034796609696959604080660),(242,97025483889965255889444890),(258,1441222253462593561),(261,84629271881429188815798289),(263,16644513965),(264,2031801),(276,14630510679),(289,15089999657227509891106),(291,8744598960837414461610),(297,16912982202),(298,4746653366473757432139193024839814),(311,14794739153262386675778),(323,104575551798932480008347677),(330,968388282986913931),(341,116009685147786),(346,1139530567056482505),(352,38689684934753298307235866),(356,1139544861982884040),(360,129207314784410),(361,128656685785142),(364,14563532854),(371,13355938164155175641165),(384,96216797290539),(386,120411087610010),(402,139102919524559),(404,125358554357967),(410,13761721467540317995042),(413,2028466291749516060052333485178886),(416,7505328435577908255056601729613842),(417,1058466873409495179),(425,995413179554291858),(430,13724936103172250427444),(435,7859263338288086687922),(438,1089973925906169995),(442,309521584070567438007828676663),(443,264950301641537240492568870991),(444,8043744255183340355613),(445,1445753894462185570),(452,66499000730108219992170698),(458,13355901074),(472,2028476197083329784508317662986258),(482,1049435481946013865),(490,1135035764461830345),(499,1139544312226996437),(513,16242262243),(515,15705358563),(516,1859799),(517,9150634513636217192623),(528,259998239548003133278107533346),(531,1121525515402641625),(535,12654961887705280593958),(547,2974039),(551,1621361843598065704),(558,623996741945458425264772317352),(562,3449203),(563,936862534430228655),(579,1639370194860736556),(580,1639378441399271468),(585,1139539913509036205),(588,1135037413930541228),(602,1135002771730112627),(612,76473524199153047258488986),(614,15235178663),(624,175934276632636),(625,10884029392041627942946),(629,127556839334064),(634,103367400792108542938767439),(635,9150688575525389566132),(636,14497218653),(637,1135041812513849524),(638,136355885326525),(648,1139539913844588713),(667,9187568547375361794232),(674,70730278001255868624650444),(678,237503102435422),(682,14351864145614343323654),(683,8486466158039661658246),(684,14315123789751604543522),(685,14942159955973048975366),(686,15089733908562725388294),(687,15089887040847405711394),(688,287236849790274271574143680582),(689,37783396492986990253768733),(690,3481959),(691,2810167),(692,3547451),(693,112163609231488),(694,3481873),(695,3547409),(696,3449113),(697,3547417),(700,3416349),(701,3514653),(702,3547421),(703,14499591230488700059682),(705,14794739135668052885538),(706,128452205509049651562856456),(708,990912328437547147),(709,3186983),(712,14499591248083033849922),(713,128452205653182433972502536),(714,9187568545176204550346),(715,11695686131284848214050),(718,3350827),(719,3187043),(720,8486466158589753508040),(721,11326598117525976858630),(722,3252579),(723,284757342233196325944452268058),(724,70730646931628243079741582),(725,3449143),(728,3547447),(729,13651113095330943262770),(730,3416379),(732,232760536037143348928926007322),(733,14020088512500852293692),(734,932356185352691847),(735,1035908187906162790),(741,3547457),(742,14942313105852063088706),(743,2028448957264014187361744988487686),(744,1089951383434608754),(745,80273610948636),(746,1116972981198831736),(747,15052993570294320398402),(748,1441220604195176496),(750,12654961887705280823366),(753,136905037242576),(754,136903963369680),(756,3187027),(761,4612231017759879962649),(763,9150575970139932065992),(765,136904701509808),(766,3416411),(769,3514715),(771,100949254004974105169363023),(772,114363102445743),(773,104878373558647647747260430),(774,8634058125577939419334),(775,9335169527061367455956),(776,3383655),(778,2170475350252355925755882562535503),(779,75264303267663686628139208),(782,1139532215250034864),(785,3383659),(786,3416427),(788,2974043),(793,269902968788159846498022473772),(795,623996741834759945326641635528),(796,623996741834759945326641643720),(797,8053899350),(798,1117021357562339383),(799,287236849790292288171676418122),(805,136343267491865),(807,1139544312226742453),(809,24846642980786600741089406530492738447876611489798),(810,1135037413930401964),(811,1135035764528775372),(813,1026919683100868776),(814,3505291234010257047581),(816,114363102478471),(817,1441222253462618141),(819,76473708765686172980248776),(821,576521231751675952),(822,8671005660219488985293),(823,113809789468811),(824,190773858254942),(825,932341339932147846),(826,235304079179870),(827,4722848418613416312911),(829,1058448728716075162),(840,80273610948632),(841,14831837208),(855,121509995192496),(856,1139544861781491921),(869,38690238400125902296408112),(870,1067478470509625544),(872,80273610948662),(874,837768498281513018),(876,927821796849270862),(878,963869287847886934),(880,981864992377716826),(883,1058448728715903115),(885,2974031),(887,76473708711639127818870984),(889,2454431560583041301546289728946210),(891,1135006073687965820),(893,262473513392650549699564290058),(897,1544798451580813394),(898,120410684416142),(900,562982392235900954),(901,851283146058317978),(981,125359158403281),(982,8634058125027780444298),(983,2941249),(984,563010432869466141),(985,209465555484720),(986,3449209),(987,3088705),(988,227057741971550),(989,38690090808156164995727385),(990,38690090862212007525548088),(991,3383611),(992,16617053857904990317674203731435069449),(993,74962403881183750097879218),(994,38689869460746878073749542),(995,38690090835187111226441784),(996,15200693644017212915768),(997,38689684934735703973380122),(998,97318457401512),(999,8412692695292820635790),(1000,1058448728514674830),(1001,38689684934733504681754646),(1002,113811266068646),(1003,1094477525801844870),(1004,1396182408629731366),(1005,2040035),(1006,1053958323832209555),(1007,8560316192426536075464),(1008,113813011087535),(1009,70126184066859675155824774),(1010,1062978716085379211),(1011,139104596893867),(1012,2629947),(1013,139103993397456),(1014,136905037242544),(1015,15839592655),(1016,139103993348298),(1017,963866537121988686),(1018,963850593868234838),(1019,9597206582),(1020,1134987380043858044),(1021,3481935),(1022,3514703),(1023,11843386224800560807996),(1024,4612231017210325631005),(1025,3383643),(1026,3121499),(1027,1135026967227105375),(1028,1134987379708313724),(1029,1026942225773895887),(1030,1139536064883073231),(1031,1040449725382910154),(1032,230906032668766),(1033,139103523545288),(1034,12618090910408166268950),(1035,136905037054153),(1036,129207784546474),(1037,119861129502774),(1038,125908712865887),(1039,20771398481735503198137239968799850530),(1041,3383607),(1042,1062974870815113416),(1043,2629943),(1044,3505133605823738855446),(1045,16980418780),(1046,3449175),(1047,3383639),(1048,3088727),(1049,1950197188794515512),(1050,284758853980834210783664201807),(1051,2810191),(1052,13893189767),(1053,136353803845689),(1054,1139536064883155144),(1055,3416445),(1056,2810177),(1057,113811198787734),(1058,113811266068650),(1059,14315123807345938333762),(1060,16980418748),(1061,120960977100942),(1062,120409073827982),(1063,102814740168794),(1064,1058448728581857446),(1065,96217603424395),(1066,102816082477195),(1067,1062978718233223343),(1068,1094504467595583658),(1069,2842967),(1070,136353804197974),(1071,1562863428497678396),(1072,12359813982525927997510),(1073,16911933499),(1074,126456320278589),(1075,133053390143549),(1076,16912859197),(1077,138554169442365),(1078,4612231017759880208409),(1079,1035945575864721494),(1080,932347939015483531),(1081,9150648036531136495784),(1082,14564270256),(1083,316949224343168704206558650393),(1084,127007553347719),(1085,3039547),(1086,8634058125027579388042),(1087,8634058125027579117706),(1088,3383667),(1089,3039553),(1090,8634062630277010899082),(1091,986406528444915883),(1092,101716705263788),(1093,209465555517496),(1094,563013731270230072),(1095,69521130771167260804972683),(1096,14429339750),(1098,7651246166),(1099,102816753819802),(1100,316950433453554850310979551288),(1101,129757674635440),(1102,3505147117172510924826),(1103,16617053857904989653505839888341221385),(1104,129207784284330),(1105,13873000952519625441336),(1106,1044948926627971215),(1107,3416435),(1109,8053997654),(1110,7651115062),(1111,14362534027),(1112,117658080100491),(1113,936862532081139847),(1114,120410886234251),(1115,13651153631026661179442),(1116,9335115476168250974384),(1117,8633913992245169733770),(1118,1035924132972388494),(1119,16643465271),(1120,1445688469694529562),(1121,4612113892831339560986),(1122,102816485294234),(1123,120960977617083),(1124,914333540640047243),(1125,113257751429198),(1126,10335928343),(1127,16242229475),(1128,129207784136843),(1129,129207784259693),(1130,1058466322848465038),(1131,129207784038539),(1132,1441222257623359536),(1133,139103993348266),(1134,61484137663793039905343291003197284450),(1135,96216797241383),(1136,950362888018804883),(1137,1058448728581857422),(1138,6490997537324055928365727982747704),(1139,139104597401820),(1140,34760122461037761619271706),(1141,16710811702),(1142,13651108582383788974135),(1143,129204361674891),(1144,9335079442422691348680),(1145,316950432973840415854866948125),(1146,995415928602255502),(1147,3505151620222382448662),(1148,7969930299079226622057),(1149,990912328639144083),(1150,3481963),(1151,139104060407989),(1152,1139531663749259406),(1153,103915594293390),(1154,96218677321870),(1155,4722861930509662289949),(1156,8633913992245169840270),(1157,80273879416966),(1158,11585073225236054728730),(1159,1139539913912123604),(1160,986406529451376782),(1161,1103514963975757970),(1162,113812943519879),(1163,65977879126102),(1164,4612181466067404996650),(1165,129757875929289),(1166,1044962122311188519),(1167,1139547060603052205),(1168,503637179181652529255754080857739783372866),(1169,2028463815567242959403672777801746),(1170,9298248997517256466510),(1171,14765719759),(1172,8486488679886492393677),(1173,986402131404865678),(1174,113643491624267574021652505),(1175,9298001285247925584026),(1176,986404330495197326),(1177,3449191),(1178,1026942225773961416),(1179,114363102478511),(1180,120410952851598),(1181,9150648036531136757960),(1182,125358889951436),(1183,103916332548273),(1184,15839387824),(1185,136904500256972),(1186,1026942225639661710),(1187,1067466924429287566),(1188,120960977617039),(1189,125359158419656),(1190,113643749955257344492765209),(1191,16617114724944771795730637837180223498),(1192,1058466323049431179),(1193,15680227917992938782762),(1194,128108541042831),(1195,8043744266731232739423),(1196,125908712800351),(1197,119860593279071),(1198,1117012568180719711),(1199,8043708237934213775455),(1200,15302557905),(1201,119860592631862),(1202,119860592631832),(1203,119861130412127),(1204,125908444364895),(1205,117661570023519),(1206,7896134285344537362527),(1207,15570698321),(1208,139104060383445),(1209,1053959974374162527),(1210,117661569376272),(1211,8929251051358054056050),(1212,981902372282785819),(1213,1035947775424774239),(1214,119861130149983),(1215,119861129502744),(1216,11812053097),(1217,1058466322915647686),(1218,139104597270716),(1219,1044949474437595304),(1220,120410617782426),(1221,37783396492997436017147960),(1222,1058449279075868826),(1223,139104060350652),(1224,1053937981860438159),(1225,139104597278893),(1226,8634067138824709456076),(1227,175930249510941),(1228,544999332492312632),(1229,120409141239986),(1230,13873392809667671556121),(1231,9298212983021070164176),(1232,134702725243050),(1233,114363102093451),(1234,287236849347507371761057022026),(1235,233105055924318),(1236,4722911478904005255216),(1237,139104597278925),(1238,27506309415048039130251290),(1239,129207314825421),(1240,8412526042313250930856),(1241,228707009413214),(1242,38689684934735703973445658),(1243,3514711),(1244,963854992451682438),(1245,38689684934735153613586458),(1246,7302553858654563020958673356259398),(1247,103367622207080622914215958),(1248,102814740168758),(1249,8707921672962785788108),(1250,139103993299125),(1251,139104597410005),(1252,139104530301141),(1253,1062963869389619256),(1254,119859250946183),(1255,12359813984725219688522),(1256,70730683825120790760251596),(1257,76473745632148873740386504),(1258,120960977158227),(1259,120960976576539),(1260,990912328639324365),(1261,1094495120135938191),(1262,100949106390483070995275783),(1263,15089887040847741206545),(1264,9335142475223274987690),(1265,4746653365566915466453483746058440),(1266,579425459663930110651060027592),(1267,120960976576587),(1268,13960085613),(1269,114859759716416045336723516),(1270,136128400889713847613745612530154444308486),(1271,792729753094414482),(1272,120409074057386),(1273,1950162551090642992),(1274,1117022465396433069),(1275,138553297944777),(1276,8670911078028834889870),(1277,120960977551547),(1278,9335110971468910543052),(1279,120960977428555),(1280,129208186962093),(1281,563010432869556272),(1282,38689906390267671071146066),(1283,1062978719844114637),(1284,98967590600758),(1285,1139547061408727245),(1286,15839395945),(1287,175933739761724),(1288,1414215499172503594),(1289,13466573562360965169186),(1290,9335169527061367455961),(1291,269902968788123804504984715298),(1292,9150648035430752714952),(1293,15839338695),(1294,15839338672),(1295,9335119975369697542350),(1296,129757942882477),(1297,916177787583101432530488442964),(1298,129207784661197),(1299,13318999609771288756258),(1300,139103993143495),(1301,1139545411470205136),(1302,1053953924913266859),(1303,133053592002706),(1304,1089973925570625682),(1305,139103993274569),(1306,1950157048700657686),(1307,226507985715248),(1308,8929215044004330766538),(1309,1090000317138518221),(1310,129207784562893),(1311,76473487373222743882973385),(1312,1049465720797520014),(1313,8670987648019868237962),(1314,70730278001249820706291850),(1315,599233709292125307270466224332),(1316,1049465718582927530),(1317,5132048864339859107276896922616012),(1318,130306826453197),(1319,1441222257891827768),(1320,1058470171944239243),(1321,1139547609687875765),(1322,8412701700842472407194),(1323,139104597016749),(1324,76473745663674071199154376),(1325,76473745663674071132037320),(1326,8486479672687237652682),(1327,1058466323519676623),(1328,9335151509363786195153),(1329,96218878656654),(1330,8670987639222433071242),(1331,1040440927074992270),(1333,1035924132972314758),(1334,921139219441970303187357958226),(1335,8671005638774582501510),(1336,846779544618852499),(1337,13893189774),(1338,936862535503929483),(1339,108203325463027739284398121),(1340,93696068076206599713513494),(1341,1022601344229814078840305811543),(1342,1058460275534053515),(1343,127557309145291),(1344,120960977551507),(1345,76171514168238016722231500),(1346,1139539913643598028),(1347,136903157817513),(1348,1135035764528775371),(1349,1094477525197996179),(1350,990912328840200339),(1351,38689869249053503781265430),(1352,1139544860908757171),(1353,12618090910408166268998),(1354,4612231017210124402744),(1355,27808651550416138681237526),(1356,70729023428980979902234762),(1357,896312544523829383),(1358,1094478076094660755),(1359,13356040359),(1360,139102986313901),(1361,128108541042822),(1362,1040428282691272873),(1363,129756332269741),(1364,9335079442422691332250),(1365,1035945569489346646),(1366,34760011924705551143452694),(1367,138551150141612),(1368,138551150141617),(1369,28714165179373609868795926),(1370,98416425255046),(1371,70730646787495461475434630),(1372,38687803191187703490355222),(1373,28714165179367012799029270),(1374,788210208669253766),(1375,4722614207239979999254),(1376,1441222253462552605),(1377,15839133777),(1378,62265952296756033513513011),(1379,8412701699742960402574),(1380,1121521665769545904),(1381,13651113095330943262802),(1382,111829918476942290041921591),(1383,1878064824006098994),(1384,11437499272096421175334),(1385,1876176),(1386,73148092724475682144600210),(1387,599229175598864247485581377675),(1388,1135035762850996366),(1389,3505273217412187340825),(1390,9298249004114326233178),(1391,9335092958170114023623),(1392,34760122461037210118594582),(1393,1053963823470960778),(1394,8634058074443668545626),(1395,1049465171377447046),(1396,1035947225669755014),(1397,102816149790859),(1398,8707709930654252056605),(1399,842269349062525062),(1400,6936818041062713081990),(1401,103366643761291),(1402,846779546095444138),(1403,846779546095444141),(1404,133055739748507),(1405,9335169527061367193780),(1406,1135035764528513196),(1407,103915594293383),(1408,842264949606695046),(1410,986399381686542483),(1411,102816753819818),(1412,101716571013289),(1413,842269349196808334),(1414,127558651379888),(1415,6936466715207572832285),(1416,139103993397424),(1417,25577393810342749760629556947743772732714110763015),(1418,100949253964441708053258310),(1419,6774904225821781896805051439431694),(1420,118209245298823),(1421,120409141239978),(1422,118210855911559),(1423,1135040155125456912),(1424,8929066403773197533330),(1425,71032730812578761746538634),(1426,1058470170803527855),(1427,8670811983991209574535),(1428,96218677297287),(1429,74962403921718345767469234),(1430,1053969871657287846),(1431,76170886767241738325426342),(1432,73753441132047226266411154),(1433,1040428282691043463),(1434,96768768532615),(1435,129207784300717),(1436,129757942849705),(1437,1053944579802652841),(1438,1139540463399272636),(1439,38689684993299542969016334),(1440,96768768688143),(1441,1139547610761617589),(1442,125359091286228),(1443,139104597401788),(1444,104576031423286146071388186),(1445,1058466322915647630),(1446,1053963822531436699),(1447,1116994968142667834),(1448,136353803870262),(1449,9150242661980829327447),(1450,4908922546521090517159659511070923),(1451,120407731691654),(1452,128104850071694),(1453,1135044010999939241),(1454,6936818041062713122950),(1456,9335156008563756302517),(1457,9335115471767855333548),(1458,136905037045961),(1459,129204361732238),(1460,4722848418062922276878),(1461,563013731270197277),(1462,76169189346985196162318365),(1463,108203104102101054196080678),(1464,8670996655768945770638),(1465,128106460668038),(1466,15637995687),(1468,130305752514731),(1470,990912328102002771),(1471,4746653365566915461945481910894726),(1472,129207985979598),(1473,1876144),(1474,9298194954321929101383),(1475,4746653365566915461932287771361414),(1476,69521130766643865874161798),(1477,792729752087707787),(1478,82209907568657337390530567),(1479,13893181575),(1480,34759975017706604842237978),(1481,936862533691826311),(1482,564555066033151200969620537478),(1483,1116991675178483832),(1484,9298249001915302977622),(1485,109411845440759198718222378),(1486,139102986404013),(1487,9335169527058145902765),(1488,1135043461781430389),(1489,76171477310752275358351477),(1490,1062978719843836079),(1491,124806650757288),(1492,68915413320611904489603206),(1493,1117012562744901725),(1494,1089990964980629597),(1495,1035947225669820618),(1496,15570952368),(1497,8080516174183870578843),(1498,71032878391039350506381512),(1499,11437499272096421175318),(1500,1139513522210095258),(1501,98967590600728),(1502,1053941280395296874),(1503,846779546028318867),(1504,8412526040113959207050),(1505,927840490828922958),(1506,8486484121854260568154),(1508,70729023428980979902242951),(1509,1035926881885814886),(1510,94911671576630870917136428),(1511,55500015477353159184325238437018460174),(1512,100949106390486919353589774),(1513,792729753027199111),(1515,1324114368224616471),(1516,15680227917992938979370),(1517,64685169089639385337479254),(1518,986402681496125579),(1519,7895994673756424454230),(1520,15680502638669787390050),(1521,963869288183488598),(1525,133605024776249),(1526,113811198754843),(1529,117653516001335)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2457737,get4 s2457737 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2457737 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3be2e087bf1219 0x1a740ff81e504b5 0x25e456482390356 0x204c1f283eb0d72) (w 0x1da401885530ee2 0x2a43b987190e5e 0xa9c227403182b2 0x9f2054c42d0862)) (q (w 0x566256887505f2 0x1c020f2c7b51145 0xd7426040318062 0x19340928213897a) (w 0xd762ac855f0b3e 0x562224c48b0959 0x274598415986d2 0x54c384444d89a2))) (q (q (w 0x1b72248c1a70356 0x65423d458188b2 0x77c29e447b8316 0x13454c458783c2) (w 0x176e50e8b3c8b33 0x274a2f7c1ab12dd 0x284c2444709944a 0xba617484889043)) (q (w 0x10044d9862508dd 0x228e22d827c9127 0x22a636284d50d91 0x25be3cf849d0ebd) (w 0x2bf20e1c5a30385 0x1c40d345a382be 0x99c135838692f3 0x49c0d380b89427)))) (q (q (q (w 0x70a534c1ab00c2 0x12ba0e1c1030116 0x1c45994a9988b2 0x92e2cb824a9607) (w 0x1fb22cbc2490d6d 0x6a2598c1970322 0x192c34a4b3380e2 0x1274352464b917e)) (q (w 0x345e04b5f8d36 0x25de3c6897696ef 0x18ba5bdc24f1739 0x19dc3a5462f8aaa) (w 0x1ada5cec26b0e8a 0x14525e0c75501ae 0x26d228ac4150822 0x15d406c49b5837e))) (q (q (w 0x8043b040038006 0x2e5a2bac71701b3 0x2bf25e3ca090402 0x2dda5eac4ab032e) (w 0x2f9e0a78be58316 0x3c00680090dc1 0x2e642974be98eee 0x5ba5f7c7730ee2)) (q (w 0xdbc27d416f8916 0x2fc60b6847c89f7 0x2ea600680091751 0x2d325fac37104f9) (w 0x9d41ea4b4d85de 0x2f461fa8bd087ab 0x21ca58ac3f31629 0x47c5cf48739706))))) (q (q (q (q (w 0x18ce2098632973f 0x2b2250bc413142d 0x9ac1d84ac984e6 0x208620988208763) (w 0x2f3a3f1cb830fc5 0x153c44c43f187e2 0x224e24d88929133 0x26a25a4c3f31691)) (q (w 0x2e0c0ac49a98aa6 0x2b5e0278ad682b3 0xd541b182771489 0x63c5bb4363910a) (w 0x28361948a0c948b 0x1f256bc00b15ad 0xff203dc07b0bde 0x2d3c39745ef87ca))) (q (q (w 0x2d3e06b86c88e5f 0x2f3e39883db0d69 0x1d0a5fbc2850ef1 0x35c3bc4bf99426) (w 0xe743514bfb8d82 0x126c3cc4bfd8ed6 0x126c3ce4bff8f3e 0x2aac3b64c018f46)) (q (w 0x117622e88729557 0x1cda601c49f0ec5 0x1b0a602c7390936 0x1dea603c6c10936) (w 0xc62604c7790936 0xbdc02f4c0b833a 0xbde24e875a80bf 0x2dda601cc030f39)))) (q (q (q (w 0x36c2e94c0d82be 0x29460b58a508ba7 0x303e08581090461 0x304606d80df0ba9) (w 0x1302609c8a1155d 0x29d2082c103020a 0x1bbc13e4a7580aa 0x236c0c68b9e8ddf)) (q (w 0xbc449d4c1582de 0x183418b827104f2 0x9dc19386ee982f 0x306e24789f49833) (w 0x23963dc85c111c9 0x5be46d818d02dd 0x22e65c185391171 0x307639b849f0e59))) (q (q (w 0x1e5a548c1dd1521 0x6cc25742f785ee 0x30861948316983f 0x308e24d849f0eb9) (w 0xb344a142f785ee 0x1c0028362984b 0x1adc44e872c984f 0x25aa614c03107ea)) (q (w 0x23045604c2b80da 0x6a40a58c0c9183 0x21a454a4c0d834e 0x1d6a616c70d0e22) (w 0x1a12617c77907e6 0xfcc56e4c3187e6 0x1fa410e4add924a 0x2db65b686b49867)))))) (q (q (q (q (q (w 0xe7413188410705 0x8c21c1c5490412 0x218c446484182ce 0x204c1fe4c3596da) (w 0x2b5656a83d0986f 0x30d261cc0390579 0x3745464c358412 0x16260708588951b)) (q (w 0x30ee13b82f11471 0x1d8261ec3f50d35 0x31063b88c3f87ea 0x310e1d183a50ddd) (w 0x18de31b84191511 0x18e632b84190c71 0x310e19683a71885 0xa2c49d82f90c71))) (q (q (w 0xae45444639982e 0x311652e82d50c6e 0x42411884d51869 0x42c2ea88090ba2) (w 0x30645428c16988f 0x6d215ac2b515d2 0x310c61b4ae982d2 0x2662624c32d15a6)) (q (w 0x13542f94c4b8492 0x1d8c3b0869b0d6e 0x17ce01883f50ebe 0x17cc018839d187d) (w 0x30fe24c84ac8be7 0x30f601885f31879 0x1cc2626c2b1053d 0x31463968c4f87e6)))) (q (q (q (w 0x314e3c083f30ec5 0x1d5435b865d0e59 0xb5c4d183c88cbb 0xb5c4d183cc98ab) (w 0x29f60348a7c98af 0x1aea618cc310d01 0x285262cc6b707e6 0xbd61d3893d05ea)) (q (w 0x14b2547c549151d 0x2652445c5491116 0x21ec48649d993b2 0x316e066890c90f7) (w 0x24f262ec2270a81 0xb3c49e4c5f859a 0x318e246893c98c3 0xe94630880f1276))) (q (q (w 0x1e4413e4c65924e 0x2742633c3a7074a 0x18e631c880f05de 0xbbc17c880f1275) (w 0x314c56e8c4a901f 0x31a624a89ca93a3 0x172635c8e90e59 0xd42e74047808e)) (q (w 0x60008b12806b 0xe645698c631395 0x24f41a689ae9627 0xd361d1882b0cce) (w 0x265413c8a4d1049 0x2c4c63346678716 0xe2c1d18667135e 0x31a44e8438b8c96))))) (q (q (q (q (w 0x25644ae8c59127a 0xe64283864b0716 0x2e8462586be8717 0xfcc3bd46678f2a) (w 0x15245ce8740904b 0x2096412875c935f 0xff41c5c3f70715 0x9245d0888c949b)) (q (w 0x1e5435f85071627 0xf4c1f183e104fa 0x30da5cec64b149a 0xe2c5ce83e51056) (w 0x141c56e888c973b 0x29341e98c590492 0x25741008c3718a6 0xe2c5ce896312b2))) (q (q (w 0x9dc1a489948717 0x259c4a585f6949b 0x29342fbc38b12d2 0xe2c4b389691296) (w 0x134423889ca973b 0x3340718c29036e 0xdac1e383cb0c96 0xff42fb83990692)) (q (w 0xe2c4b389691296 0xfd43b14b9d973a 0xe2c5ce8c409897 0x17dc13b8544973b) (w 0x25a44b3894b07fa 0x31ac35b45458716 0xc41fa875f0e2e 0xf2c06680e30c96)))) (q (q (q (w 0x17de4b383fd06c2 0x9f2631c39d0d35 0x2e742a28a3b0bee 0xe2c4b489671296) (w 0x15160398a6a8717 0x30b22fbc64b132d 0x141c1c58637126e 0xff428483990c96)) (q (w 0x286231cc38b0c72 0x170c41f853108fe 0x1b1c5d582490bee 0x2b4c31c87a90a92) (w 0x210c06d8ab68c73 0xa5414b838f157a 0x312214ac0730c12 0xe3e31c838b0a12))) (q (q (w 0x24dc14b847314d5 0x19e231cc0730c12 0x19e658f868d16d6 0x15aa346c0bf072d) (w 0x1524407893b0c72 0xe3c1fe838b0a12 0x203e23f893a8c73 0x9242e1883f0a62)) (q (w 0x5a43834a198bee 0xfbc29e847904a2 0x48413c827b0836 0x233c31c8123083a) (w 0xe3c28383fd0a12 0x31841c6831687df 0xe3c1f78ad30716 0x1e5445f8b12871b))))))) (q (q (q (q (q (q (w 0x252c28386bf0e3e 0xe342f783fd07a6 0x317c49a8388871f 0xe261c7838d0716) (w 0x48408e8295130d 0x199c1a684190a12 0x1a84283820307ee 0xe641c487910e3e)) (q (w 0xa561c6838b071e 0x2e642988505101d 0x9242e1888d107e 0x1dc461b87730bee) (w 0x1524114881d0d72 0xff432583d3052a 0xefc28285a0869b 0x23dc33381b709a2))) (q (q (w 0x1afc05b839d0492 0x1da43c8871f0f2a 0x17bc4a58417083a 0xff43258693069a) (w 0x28621a6c2950716 0x20742a486b907b6 0x201c14a82290eca 0xb8a1c4c2950a0a)) (q (w 0x2a1415a85a1000a 0x14141c483ad04ee 0xa5440e834d0716 0x20ec2b186b8856b) (w 0x24dc4be43898ee2 0xd341cc8388871b 0x8a415a876f0eca 0x268c45842b5852a)))) (q (q (q (w 0xe2630682e3062a 0x9dc1c5838d150a 0x207415a8807075a 0x15aa15ac34d052a) (w 0x1414150802b1212 0xf2c07180f90636 0xad452f82770a92 0xa541d683610716)) (q (w 0xdd436a438f869a 0x44c404811701c6 0x174436881150fea 0x192c43c8a8d0796) (w 0xa541d6836118aa 0xe2c4a5838f069a 0xe3c14a850b056a 0x1cf21bac2b51296))) (q (q (w 0x1b1c05b8ae1118e 0x1dc439387a50d52 0xeb41b0838f06ea 0xad41a682951296) (w 0x45c14c87c286eb 0x3e4128831b03b6 0x2aa429f849701c6 0x25c41b0836b151a)) (q (w 0xf942c483ad14be 0xd3414a838b06ea 0x9ec1d642b5856a 0xa5615a834d052a) (w 0xd5c4af82910d19 0xad64b383a504e6 0xd363af83f30ef9 0x1fc0ab82ff0e59))))) (q (q (q (q (w 0x1840e880570222 0x6a42ad809b001e 0x4ac02281530366 0x256c208812701fe) (w 0x10c453b846908d6 0x1844311856d0856 0x14e413185c10b8e 0x286c0d5819508fe)) (q (w 0x152413f82b10fc6 0x258c13a82730a96 0x30bc1a684011862 0x313a022c085000e) (w 0xbfe4b18ac5037e 0x191439885cb0cc5 0xbfc32e84c107e6 0xbfe62c854902ea))) (q (q (w 0x8c4116819d0c39 0x3f403a891f05fe 0xe5c199809d013e 0xad400380bd008a) (w 0x27dc4b383a512ba 0x10041e989af18b2 0x1164128c2f069a 0x49c0a980670351)) (q (w 0x188c218846b12b6 0x11fc13185c10c22 0xac43f18a1b0356 0x9cc2a5854904fe) (w 0x14617834d0802 0xbfe1b6895a856b 0x2c407b8ae118a2 0x2c1ab82b5072e)))) (q (q (q (w 0x9cc51f8825008a 0x141c1a68c5912c6 0x25941fe89f70a12 0x259c14a83a50c96) (w 0x2ee41278b76808b 0x305446d845b045a 0xd5c04f82750fd6 0x27dc1cb85070812)) (q (w 0x183418d80fb01f2 0xe9414583fd0c12 0xa54022827304e2 0xdd6304897c856b) (w 0xad414a8045051a 0x36c127822c8717 0x255c3eb8609036a 0x2e3c22482b108b6))) (q (q (w 0x29f411480310fd6 0xe2c285838d0712 0xa54022827113ee 0xabc1ba438b856a) (w 0xa54022838b07fa 0x13544464045856a 0x1b04448879d0492 0x1c3215ac3730c76)) (q (w 0x21a4446838b896a 0xf4402a88bd0e22 0xe4c07b80fb188e 0xe3e32580bd017e) (w 0xf4c033806d188d 0x20cc32c43ef8d26 0x23d41f7838b0a2e 0xe3c1cb834f0782)))))) (q (q (q (q (q (w 0x192c1e986930a92 0x14c4094881e8717 0x136c308883f085a 0x22342e085c309b2) (w 0x1b1c48b82490bee 0x1e3c3d487a10f4a 0xe2c39386f10e9e 0x111428382b1056a)) (q (w 0xdcc152854b0a92 0x14241e9864b074a 0xff42f78275133e 0xe3e14a8045074a) (w 0xe4c07b8951188d 0xe4e28380bd017e 0xf0455e8291072d 0xf061d280dd01f2))) (q (q (w 0x14c429582491151 0x30c07a43f38a92 0x2d4094805700f6 0x15e570823915a2) (w 0x15c39f81c50461 0x1e4c39486c90f4e 0x15b41f986f50ea2 0x7444118579107e)) (q (w 0x3c2e085c30b8e 0x11cc0d581b304c6 0xac450d87e308fe 0x2141a7839707a2) (w 0x3f41f7806100da 0x15245288b370782 0x1a4c1d2827504e6 0xf4c32586790a12)))) (q (q (q (w 0x3841e18a6480af 0x23e41c5407b81c6 0x235c03a82910036 0x1024284807b01fa) (w 0x1a4c1c783930a0e 0xe942f783fd07a6 0x102402b8295008a 0x192c28482b50a0e)) (q (w 0xf4c349838f0726 0x1141d285ef07fa 0x286c1cb4057852a 0x14c423f8477077e) (w 0x9242fb85c3107e 0xe4c02b87a90d8e 0xf4c349838f0812 0x1142f7854907fa))) (q (q (w 0x14c202bc295074a 0x1dcc094883f103e 0x20a436d87430ece 0xe745fe839f0b86) (w 0x8cc4e5826316a2 0x8b424c81ab03a2 0x22ec0b081a716ee 0x192c1528549117a)) (q (w 0x267c22d869307a6 0x22bc058829504ea 0xaac4b580fb01ee 0x3dc4428351099e) (w 0x31042828973115e 0x1eea03dc04500ae 0xfd40168717024e 0x38407c803112da))))) (q (q (q (q (w 0xb62a480e301ba 0xd44061cc2b12d9 0x214c4b54161910a 0x1ec01680fd02c2) (w 0x267c22282b10576 0xa54620869304ea 0xf54285804500ae 0x25aa016c057052a)) (q (w 0x1ed449680310fa2 0x1ee2a482630b8a 0x1ec0d581a712d5 0x9c00e82bd088a) (w 0xc200ec0c1072a 0x11cc0b489cb073a 0x53401c407b917a 0x25aa01cc4af057a))) (q (q (w 0x741a883d100f6 0x11414a80f701f6 0x141432580571882 0x2942bd85c8803b) (w 0x9242fb8abb0252 0x1adc396875b016e 0x1d5c3a087170ec6 0x25b408183f50026)) (q (w 0x38c0708c290062 0xf4c3258975019a 0x132c1e8407b8d26 0x3f406182db11ae) (w 0x272a03dc50500f6 0x13440188471073a 0x2840f181e7153a 0x116c60d800f0392)))) (q (q (q (w 0x3f41e8803900ea 0x2c06e83510546 0x141400e807b000e 0x192c620829504ea) (w 0x1a4c1fb804500ae 0x312c3b9401d805a 0x6ac3d983f2805b 0x114c48d84af08fe)) (q (w 0x5a44b540398a92 0xe4285407b8462 0x310414a83d3003a 0x7602b802d0c96) (w 0x9c41fe82b90cad 0x1ae41fa86b68073 0x11cc26782308143 0x30e07183cd0796))) (q (q (w 0x2dc55981bd0ab9 0x6240aa869b0002 0x1d6c37985d700b2 0x1d0436b87170e5a) (w 0xf7c061803107ea 0x137c23f81ab0a62 0x146c25484af09ba 0xe6415c89990a2a)) (q (w 0x152401c850507fa 0x25d46208295054a 0x92400e80450c96 0x15c43da85c3107e) (w 0xb405085f70b8a 0x19ec03a400180ae 0x1c3828039813e 0xb6c07183cb06aa)))))))) (q (q (q (q (q (q (q (w 0x451c8c3d148e 0x15c14a827304e2 0x28b2000c01d008a 0x2ee411883cd17c6) (w 0x761f2803101c6 0x2dc56d84290705 0xfd438b875b0d36 0x17143da851b003a)) (q (w 0x65c43a825f0356 0x133c4c2853b0466 0x15244ca8333098a 0x14141cc83e504e2) (w 0x310413a8271150a 0x292c50a401d8c96 0xf941398271003a 0x11414a80010bde))) (q (q (w 0xfd43af400180ae 0xefc1fe401d8ede 0xc5c18d80fb072e 0x414583a5008a) (w 0x1f5c0184057852a 0x134c3da87c3125a 0x152412f888d0b8a 0x21a434983d30c96)) (q (w 0x1a40398317077e 0xf5456c84450562 0xf9402b8275133e 0xa540008b8f008a) (w 0x6d41a8811280eb 0x1f8c07c848f07a2 0x24dc14682b11436 0xb544c18b4b14fa)))) (q (q (q (w 0x45c7804504e6 0x1cc38840c3852a 0xa540618ad900ea 0x1d602283e50002) (w 0x2af43e180971085 0xa3c16b83bf0786 0xa540398609126e 0x2d2c02b8001008a)) (q (w 0x2234269870f00e6 0x1d43d486c70492 0x192c00083d307ca 0xf2a03ac505008a) (w 0xabc3e780f913b6 0x9d4139807507fa 0x1d60008045052a 0xa54146898307a9))) (q (q (w 0x142c02283e50002 0x21d204bc07500ae 0x100c15c8443026a 0x9d413982af0f9e) (w 0xff415789830a16 0x11414a8075012e 0x222a000c0570002 0x29c3e040458492)) (q (w 0x1c5a02bc0c90196 0x1a7203ac71907ea 0x204bc69b07ea 0x140c4b340c389fe) (w 0x14c423f881681f7 0x7fc12f85c3107e 0xb403a894b0492 0xf9428189690142))))) (q (q (q (q (w 0x15241e9869301f6 0x2b8439641358002 0x1d401883f5016e 0x8c40ce84ac829b) (w 0xd5404f87050fba 0x53407183cb1876 0x741d489431476 0x25a44b380a1012e)) (q (w 0x409a85e507fa 0xbbc1c441358186 0x5560008503026a 0x2ba20b0c38d0269) (w 0x11e4254814f0316 0x1ffc4cb4189895a 0x11fc24588070492 0x1ae401885490312))) (q (q (w 0x7fc0b081550452 0x8a428187db11d6 0x55634983d30002 0x2a7a0b0cad31505) (w 0x65e45d81750232 0xf941f183e102c1 0x586000813502aa 0x42444485371609)) (q (w 0xac45698ac9031e 0x20e423e847714ca 0xb544c18bb5126e 0x22d43ed850102c2) (w 0x30c00081550a06 0x9fc1ba4109826a 0x25ec22284010856 0x14c423f85e30952)))) (q (q (q (w 0x17042e18611107e 0x15241ed8249132e 0x1dbc3b281350a96 0x7fc11486b90186) (w 0x4242f2897f1036 0xbc45d741558002 0x1dcc28f85010a76 0x20743b6894302aa)) (q (w 0xff42f281350452 0x30920aac0010212 0x55451c816195a6 0xea42f281350186) (w 0x556000810907fa 0x28e20dec81d0c2d 0xeac0aa81bd05aa 0x4242f283fd0752))) (q (q (w 0x600080c3026a 0x1d1449040c387f2 0x104c24083db1102 0x2dac2e083a1073e) (w 0x31642fb89d1008a 0x2b74629834d0452 0x10044ae89630406 0x22041a04109869a)) (q (w 0x1b7c2ae85c10bda 0x35c069825f0e8a 0x23a411c80b3016a 0x8a42a481bf15c2) (w 0x2f405f895e826b 0xd1c1cb415592ce 0x5544b3829f12be 0x6a42528c5c837b)))))) (q (q (q (q (q (w 0x94015895b034e 0x30c4b38001163a 0x8c44f7895a8393 0x11fc252846b02a6) (w 0xd94260853b036e 0x22040e483970666 0x4d4628854b0c46 0xbd462c896106b2)) (q (w 0x2594101800112b2 0x209420089670186 0x7260038963069a 0x14fc5e984f31361) (w 0x8cc0d5806d123e 0x170412f826312b6 0x15240aa81bd0392 0x256408482f512c2))) (q (q (w 0x25944ae82030002 0x20942848c2f0186 0x4264b189670a0e 0x314408480df05fd) (w 0x31644b08359026a 0x30bc20089650406 0x25742838509069a 0x256441289670002)) (q (w 0xcc44b3850312c6 0x59c53541098002 0x41968108826b 0xf4c5b586be8213) (w 0x6f61a2896082ab 0x41fc81c993b2 0x220c13141e78212 0x5544ec83331596)))) (q (q (q (w 0x2e843c28bc70356 0x1e243ca8b830f1a 0x79c091811d0242 0x42a485070a12) (w 0x28bc11841558212 0x722148cb1b03cf 0x40aa83e51056 0x140c000832d0212)) (q (w 0x72602780fc82ab 0x309c56a896d0182 0x55461e80e3151a 0x258408480c3149a) (w 0xa560aa800112d2 0x2b540e788c912d9 0x534071824d184e 0x244c4c280a1012e))) (q (q (w 0x7414a89d9151a 0x4240008961149a 0xcb40aa89690186 0xcb400042958002) (w 0x10641068524856b 0xaee091811d083a 0xb840e4c8af0391 0x41fc83cd05da)) (q (w 0x42608480e302aa 0x2840a684ff0039 0x4240aa8097052a 0x53400e4109856a) (w 0x141c4b341558142 0x22041d888b6852b 0x2cc1d0841307be 0x27440228c350b82))))) (q (q (q (q (w 0x8a462c899715c2 0x6fc56e820318a6 0x25746288963069a 0x75a15ac965052a) (w 0xad2053c0a70372 0xdc20dcc9670a06 0x41fd89610692 0x15c406480a312d2)) (q (w 0x265c43685c509a6 0xe7403a8203016e 0x1cb401680a11882 0x6e4283803107ea) (w 0x1d628380970186 0xa7c01581a90ad5 0x3dc461839702a6 0xd141e580cd01f2))) (q (q (w 0x1424198832f12c2 0x17cc06181b90a92 0x41fd864b00ea 0x61c062808283af) (w 0x108c31981f3035a 0x167c2f48a23024a 0x15b417588470a2e 0xe8441188810f6a)) (q (w 0x171c5b6888b073e 0x135454a85c10b8a 0x1ad439d8249132e 0x1c4c399872b0cfe) (w 0xc7c2a481d70e7a 0xebc084845f0002 0x1d42f983730372 0x6f41e540c58c96)))) (q (q (q (w 0x1cfc3d388e9019a 0x406287290d92 0x1d42f980c30372 0x34c2ae40c58c96) (w 0x2cc05a889d0bae 0x1afc1cf83a105d6 0x21b4446888b151e 0x8ec3a386e3081a)) (q (w 0x1cd43c6871f037e 0x3143c887951742 0x22da059c0750c96 0x227444080cd13aa) (w 0x8ec12f868f0b82 0x6fc35485490c96 0x1aac34b86a70d2a 0x30c0dc80750166))) (q (q (w 0x552059c4ff00eb 0x2cc28180970a06 0xd244b0407580ea 0x30c28383cb12d2) (w 0x1d4000829501c6 0x270c1ff8a228167 0x9bc440832f0bd6 0xf6c17585c10e8a)) (q (w 0xe7c1d0847f0826 0x27440228b6b132e 0x8a4084800118b2 0x258c101834d18a6) (w 0x2cc4b2895d15ba 0x4840e7892e808b 0x38c00089610246 0x38c1e5834f068a))))))) (q (q (q (q (q (q (w 0x22dc0db807a818b 0x2842fb85c11102 0xb400e8c410212 0x30c1e58333018a) (w 0x1d4059804501c6 0x8c46098b1a805b 0x15aa022c0e30212 0x1524198804502d2)) (q (w 0x42407182d10002 0x140405988cf01f6 0x3f2016c075005a 0xcb4016404580de) (w 0xcbc4fe402d8002 0x42401680010812 0x139c4b0407592ce 0xf94415800111ce))) (q (q (w 0x1ee03a802d0212 0x305427b891f04a1 0xb447389c50916 0x140c20485090212) (w 0x1d403d802d07ca 0x183c23982908167 0xf341e58345069e 0x42428180b301c6)) (q (w 0x1ec016807507ca 0x42448988e68167 0x30e016807507ca 0x30c00380391095) (w 0x53407183430796 0x1d41f281090142 0x2cc04b801d005a 0x6000832d00f6)))) (q (q (q (w 0xb7200ecb4f0f01 0x4338402d85de 0x35c11f85b88073 0x12743aa40758002) (w 0x4501407b8ef6 0x11ec17986ae812f 0x43dc40a185de 0x30e2a987608167)) (q (w 0x2e0a062c5530efd 0x122c50e40fb8356 0x5361d288128213 0x2e20aac64b04c5) (w 0x154c3d440b98002 0x165c3b141b98aa2 0x75e2a88780837b 0x8b40e3815f0cb5))) (q (q (w 0x6cc5e94229845e 0x6ac1198af484df 0x15c42e2429184be 0xa461488262852b) (w 0x2afa15ac5a50c61 0x416042d18356 0xb6e2458b3c8583 0x182c1db42dd9092)) (q (w 0x1d82179c001058e 0x12743d042f5924a 0x12743d142ff8ec2 0x41bf43178ec6) (w 0xd0e00083ba8683 0xeda1a3c0010771 0x41c243498002 0xd3e0008386869b))))) (q (q (q (q (w 0xef21bac0010701 0x4185437f8002 0xc36000830c8617 0xc3a184c0010611) (w 0x43d8430f8002 0xe0e000898a8703 0x1ef21c2c0010fa5 0x42a643878002)) (q (w 0xe2e00088108713 0x19d21c6c0011365 0x44d3438f8002 0xe7e00089a48727) (w 0x26ea1d2c00110ed 0x404443b18002 0xede00088f28113 0x24621dcc00113b9))) (q (q (w 0x414343bb8002 0xef600087c4850f 0x241a1dfc0011409 0x458b43c18002) (w 0xfbe00085b887ab 0x19aa1f9c0011351 0x444943f58002 0x10a60008a68881b)) (q (w 0x284a23dc0010f95 0x44da44998002 0x13de00087c6896b 0x2392295c00117f1) (w 0x19419d40018002 0x181c187832100c6 0x70a032c285058e 0x2d2411c812b01aa)))) (q (q (q (w 0x17f412d81f303e2 0x179c2ef85cb0b62 0xb1c1428a9700ca 0x151c376874d0f16) (w 0x4ae45e80fc80cb 0x1cc3d68a751346 0x1a9c05b80650ebe 0x22ac0fb87990e4a)) (q (w 0x1494280868903a2 0x6ac0d9879f12ee 0x1b143f584970a66 0xcc440b84571592) (w 0x204c3be82a50756 0x1c34286878d07ca 0x15443d3406587a6 0xeac49380650387))) (q (q (w 0x250c2908a7e8677 0x204c0e14549865a 0xcec2d08549124e 0xcb43c685030a02) (w 0xeac03283fc8677 0x152e3c68c3680cb 0x204c2a581d51285 0x1960e1878d00ca)) (q (w 0x1df40a982c708d9 0xccc05c89950346 0x1784312882d069e 0x1e7c3af85470bbe) (w 0x18460680b88a97 0x1a9c05b854b17a2 0x77c4bb8251028e 0x129425084970a4a)))))) (q (q (q (q (q (w 0x14fc392828508fe 0x1e3428688ab0a76 0x1e64473831f0ebe 0x69405c454b8a02) (w 0x152a2aec0610a9b 0xcc419d881309da 0x1e344b083a9065e 0x2962032c1c300ca)) (q (w 0x26dc1a6433b9056 0x158e2a887728a97 0x2e143ce85dd0681 0x58452e456b8a8e) (w 0x11a0b0c3a7065a 0x11e25682fb0326 0x1aaa2bdc5510e51 0x15443ce45898aa2))) (q (q (w 0x151c21783408b2f 0x167e20b8960885f 0x1d22d2c5510f29 0x1cc05c407587b6) (w 0x1e603c830e8b73 0xc3a2eec1b10171 0x17962a3828510c2 0x2f422f5c5510ec5)) (q (w 0x13fc03245ed8852 0x16840028ae28bdf 0x15443d1425584aa 0xfbe06b83ee8be7) (w 0xaf2151c2a31871 0x4da00dc0250036 0xff22fbc1a50046 0x12844e1460b9296)))) (q (q (q (w 0x109c2924611865e 0x68c4aa81a4884f 0xb1c1f8876c8c2f 0x1876039870c87e3) (w 0x18c63d382490d89 0x2361ad808d0b9d 0x1e921adc497154d 0x37c37346398a02)) (q (w 0x199e10087248cbb 0xe22335c00b1715 0x5a448246718b96 0x39404c88848ceb) (w 0x19e6418894c81cb 0x32346c9bf09aa 0x1a4e0b389051616 0x21fa357c1331601))) (q (q (w 0x13544a646e38056 0x1c1e1fc831a8dcf 0xb02388c0f90635 0x6cc05c47478672) (w 0x243a3cac4ab0f27 0xc7c18447b19146 0x1ee619c837e8f67 0x2b3231fc5470c7d)) (q (w 0x100430a47bb90f6 0x6e42d285488c2b 0x1ef428085a08f7b 0x250c19783ab074e) (w 0x1e8a3dec5a50372 0x11142b5840108ee 0x12a419c879d119e 0x24d417c81d70bc6))))) (q (q (q (q (w 0xeac1cc85ef0966 0x250c19783a70ac6 0xbe63de85a50372 0x49c0eb8339085d) (w 0x1241aa81a90792 0x1740da800b00ce 0xbec22284590326 0x12cc2548047095a)) (q (w 0x158c1d483990bde 0x6e44a1832f074e 0x16540eb40478b4a 0x11fc24687a3106a) (w 0x12cc3ce8b85008e 0xe9c2b183990bde 0x250c17c87bd0bd6 0x6e428085a50372))) (q (q (w 0x1043178488808f 0x54234846f02fe 0x184c3fe89b70c4a 0x10ac2f2833d0c32) (w 0x100425484450ad6 0xe642f785470f46 0x17ac3a886f505ca 0x178c5c2879d057e)) (q (w 0x250c197804705e2 0x6e41d385630b4a 0x62439f40418f7a 0x28ec0eb85a7003a) (w 0x178c3ce88cf0082 0x17ac02382bf05e2 0xe642f784b30f7a 0x250c19783a70ac6)))) (q (q (q (w 0x1062a885a50372 0x2a22023c70506a9 0x13ec21340498a42 0x1f3202ec11b0296) (w 0xb9623e8193833a 0xc6217cc2d51696 0x1cc0da42e585ca 0x267c02e84a9032a)) (q (w 0x12cc2d289271762 0x10419681b90bde 0x2a7c0d481b485f7 0xb9423982fb0636) (w 0x12a44cf819500ba 0x1404467832d1762 0x12cc02085a5124e 0x15ea0cac1b90bde))) (q (q (w 0x2ab4172c589016e 0xafc0eb83d304fe 0x249c28085a11296 0xcb402085ef0b4a) (w 0x6e42b1819508ae 0x65619685b90636 0x162217dc2ef05bd 0x154439f433d816e)) (q (w 0x15a4486857a8793 0x1b2400e82870c0a 0x75c19c855110c6 0x2e200ec1b90bde) (w 0x741e482879646 0x12cc28088cf07a6 0x158c02083fd032a 0xf22217c1b90bde))))))))) (q (q (q (q (q (q (q (q (w 0x2ab415f8bf1003a 0x6e42f781d7067a 0x233c1e9842f0af6 0xff42808597050a) (w 0x6e402085ef0966 0x762b181950bd6 0x12cc1fe83e1008d 0x11e02081b90bde)) (q (w 0x16ac5db81ff0b11 0xf4406682230b6e 0x233c23e8153008e 0x6fc2b1833d0a02) (w 0x12cc00e857b0792 0xaf2023c1b90bde 0x7e09b801f153e 0x6a43e88473008d))) (q (q (w 0x2b2402e801f0172 0x744a58457102e 0x12cc2d283fd0a02 0x11e0dc80410bde) (w 0x75c19c86150be5 0x267c22284571296 0xf4c0ca85eb0ac6 0x16941fe85010b2e)) (q (w 0xaf60dc80410bde 0x2b2400d805d0545 0x11c00e894b08ae 0x16941fe8501057a) (w 0x1040dc85ef0966 0xb941a7401b832a 0x2f4400ec5e1105a 0x17ac2b18597050a)))) (q (q (q (w 0x1404030831f032a 0x75a023c01b0372 0x11c19983391292 0x158c0dc85ef07f2) (w 0x2cd407e40478036 0x5a40a38137139a 0x149405c81a5034e 0x233c4e18611094a)) (q (w 0x12cc280894b06de 0x65402081b90bde 0x6c4b08331065e 0x109a02ec0470b4a) (w 0x2edc56681f709a6 0x17e42f885b1114e 0x75c3088339069e 0x233c00d81950b4a))) (q (q (w 0xcf42f784b30a02 0xaf62b181b90af6 0x26dc18489e7069d 0xb962d685af0ff6) (w 0x129c5bb84f1084d 0x69c59b81a90366 0x7d40fb81270172 0x6fc15e82e5176e)) (q (w 0xc7c0ca85eb0a8e 0x11c2d2801b12c2 0x17bc2598501119e 0x1740dc857b067a) (w 0x238c05c42bd8ac6 0xcbc0ca89c3094a 0x140446780470036 0xf240dc85ef0966))))) (q (q (q (q (w 0x27e405c436f857a 0x17ac2a38309057e 0x231a217c31f032a 0x1784416834f0666) (w 0xaf41e4836f085e 0x6c2b1857b067a 0x6e2023c05d008e 0x11c14285970a02)) (q (w 0x11e0ca85eb0ac6 0x3600680091729 0x6fc2bd405d96ce 0x27ec19983c90982) (w 0x75c15f894b132a 0x1ff44538b150612 0x100421586190c26 0x11142288597050a))) (q (q (w 0x6e42f785a50a8e 0xc7c0ca85eb0ac6 0x17cc00d8331065e 0x27fc18442bd808e) (w 0x17d45db87fb0792 0x15ec19e834f05ca 0xccc1b2852503ee 0x17bc2a3894b132a)) (q (w 0x17ac2b180410372 0xcc4197831f032a 0x11c00d85a512c2 0x7458a4041857a) (w 0x17bc02081d70672 0x6542f585630372 0x11c2f9801b063e 0xa1428085968037)))) (q (q (q (w 0x17ac2b181b90036 0x6e0dc8503032a 0x1ec4084819308f1 0xa2c18d8c170916) (w 0xf941f583ed1026 0xcb45698c43124e 0x6c20485090a06 0x233c261853c803b)) (q (w 0x1f340da88db06b6 0x116c50e86090036 0xf9450d8c170952 0x2b4c49388131236) (w 0x1cf2020c01b065a 0x154c3d240478aa6 0xccc19c84d10327 0x6e62a280b8832b))) (q (q (w 0xf94306828d051e 0x6c493881307da 0x104245832d15a6 0x6743d641d78036) (w 0x2ec40eb8a7502e6 0x125c245860d0562 0xf941f688130082 0x6c196892715a6)) (q (w 0xb8c60581728083 0xcb40c5c18b14ea 0x75e493801b07da 0xaf600d84ed0fcd) (w 0x5d4002806b1711 0x3341a3417182e2 0x26440028b8885cb 0x6843ea417382e6)))))) (q (q (q (q (q (w 0x21c417185bd0aae 0xc9c15e817102e6 0x2e0c1948501003a 0x16820b9c04103ae) (w 0x29d424a845705c6 0x5cc2fd84ad095e 0x6c00e804103ae 0x75e56f860c82e7)) (q (w 0x19b215ec81311cd 0x2d94194827d0bc6 0xcf427682bc867b 0x122c00e804116ca) (w 0x2b4a0b9c1730036 0x5ce0b9833d865a 0x68a1b7c8450171 0x115c4f243c98bee))) (q (q (w 0x12b42fd84af092a 0xa3c2a2442f8892 0x122c0da860d0a02 0xfb44098b65092e) (w 0xcf40b98a87124e 0x74020832d085e 0x14cc1fe44898036 0x13c600d84a30a4a)) (q (w 0x236c17182ef07f9 0x178c2d088cf111e 0x122427f84f116ca 0x7400d832d085e) (w 0x11e2020c1730082 0x24dc05c41738fb6 0x13c642180b88913 0x149227dcb3b0171)))) (q (q (q (w 0x1022a2c459150e 0x1e82020c01b064a 0x154c5cb43258aa6 0x9cc2dc87ce8aaf) (w 0x158e02082af04ea 0xd84554832d0e21 0xcf402082cd04fa 0x22ea2b5c01b0ac6)) (q (w 0x94408b80b90056 0x14fc1b08a8d118e 0x2e22bdc01b06d6 0xc542bd45898352) (w 0x9f44b884970ad6 0x158c020833d107a 0xb5416b82cd0036 0xd8452d8354859b))) (q (q (w 0x7441e88f11502 0xb3400d85630082 0x45c2ab4315867a 0x2a04089c1150226) (w 0xcb41f2883918ae 0xb3600d82cd062a 0x2e218ac32d0911 0xb3c542435580d6)) (q (w 0x15ae18a80410036 0xcb42b58c1913c5 0x158c00e801b0f22 0x15ee2a98315059a) (w 0xc542bd85490081 0x1b1a2a4c32d15a6 0x14fa2bdc0d70aa6 0x26b20f3c01b03ce))))) (q (q (q (q (w 0xc402383390af6 0x64a2cac4b303ce 0x9fc2ca85978a0a 0x13c029832d0636) (w 0xb8c062800b00aa 0xdac1b483a90ad6 0xe6400e827b04ee 0xc5415f82cd0082)) (q (w 0x741d6404f8a92 0x140402785630082 0xac4306401d8a92 0x13e3018b488083) (w 0xecc536835f0c7d 0x151c234862708ca 0xd7e4a18324859b 0xeb600e89430185))) (q (q (w 0x1e6a032c0650325 0x1c9a2a4c5531286 0x158e2a986a9016e 0x15ae393864b03e1) (w 0xd342fc85b10aa6 0x14142a482850ac6 0xdac1cc8b2b036e 0x9dc54283ad06c2)) (q (w 0xe8c42e801b04f6 0x1c14e45958752 0x12bc0a281e70886 0x155c2a4815308aa) (w 0x125c126883508da 0x11c50a853f08fe 0x17f41bf80cd0af6 0x151c2fa85f111fa)))) (q (q (q (w 0xfec1b582730732 0x100c1af83ad058e 0x21742ca80650672 0x2a144ca80c50746) (w 0xda413b836104f6 0x79e1d4801b003a 0x1940f385631029 0x21744ca80c50b2a)) (q (w 0xda41b083a9150a 0x6c13d82770746 0x8820f3c399003a 0x291a0c2c18502fe) (w 0xf4c1a4436187ca 0x17c423f85fd142a 0xb1c27a88350672 0x152442e8361018a))) (q (q (w 0x30c1cc801b127a 0x155a1b5c325003a 0xe8e091811d0242 0x1c9a1d6c3ed1415) (w 0x16c40f985498aa6 0x192c2b188150bf2 0xd8422180c5024e 0x100c15c82af10ba)) (q (w 0x2a141b5827d127a 0x7400d83a3075a 0xabe03281e70732 0x216c27a436b9286) (w 0xb1c19c87850692 0x1e243bb85e307a6 0x106c3ac882b0ed2 0x7400d836106d6))))))) (q (q (q (q (q (q (w 0x1940f383fb0732 0x752032c2af074e 0xfec00d806507da 0x148c15e4065855e) (w 0x6c03287eb0832 0x19615783ab07f6 0x79c00d841f0ddd 0x19425985ef0746)) (q (w 0x1e6a0eac2b907f6 0xd6c2ab42af8aa6 0xfec0ea82af08aa 0x150447f84b30bde) (w 0xfec254801b00ca 0xaf62e5825a83ab 0xa1432583410bf2 0x8cc1998505055e))) (q (q (w 0x13a4548853f1656 0x21d40d581b30aae 0x24f413e885d0172 0xe640ea8497092a) (w 0x74061801b03ce 0x19425985ef0746 0x15040c88b7683ab 0x112442c89c508aa)) (q (w 0x28cc377848b0fd6 0x6c0f383fb03aa 0x19425985ef0746 0x79e282806483ab) (w 0x2a5c2fc8a350329 0x15243258563069a 0xa14515885d018a 0xb1c0f38407055e)))) (q (q (q (w 0xae4062835f10ba 0xf941f6814d1466 0xe8c0ea83d31026 0x19425985ef0186) (w 0xe6400e801b07f6 0x536381834080cb 0x2e20eac837069d 0xf642e741e78fa2)) (q (w 0xa0c03185ce86bf 0xc7c1dc83090616 0x2d241e983d907fa 0x18e16387fd0c06) (w 0x17540df803b02b5 0x2c405e80bf0ad6 0x19413f8289072e 0x56e2a4826b0666))) (q (q (w 0xcc42ab881311fd 0x12ac254891f0366 0x56c21584450172 0x11bc234847f02fe) (w 0x18c31585af0c32 0x1bc43c786c70d16 0xc942a982c7122e 0xe8c1d682af13fa)) (q (w 0x151c28185090812 0x9ac032801d0036 0xcdc19c84b3075e 0xbb40c4415b867e) (w 0x6c245847713fa 0x13b42924189803a 0x12ac254814b12c2 0x2d0c4f086dd08b2))))) (q (q (q (q (w 0x11bc234815308fe 0xb1c48b80630c56 0x1a0c31d81890eda 0x1d9c35c850d0fb6) (w 0x217401887690db6 0x19400d854702b6 0xce425983af04d6 0x2e2031c33f066e)) (q (w 0x2f405f811306da 0xc3c23f89ce8227 0x2c7414f80611436 0x44c1cb80fd04fe) (w 0xabc0c483250802 0x15ec02385090812 0x19400e854710ba 0x44e06684b3075e))) (q (q (w 0x14744b08a2b1689 0x7645bb415b89da 0x8bc11685250296 0x204c29c84571592) (w 0x1dc07a433f892e 0xc7c051825b0616 0x14fc1fe83710466 0x15f43fe833f168a)) (q (w 0x11a4316862b0b96 0xfe440b407788fe 0x56c03b853b1026 0x6240ff876d122e) (w 0x1a0c34e87db11d6 0x151c01887690d72 0x140c28680650036 0x3341da83b30226)))) (q (q (q (w 0xebc199833900c6 0x10ac15e861a80c7 0x8cc0ed819507fe 0x247c2ab84e90a7a) (w 0x111422d81ab0172 0xa1425484ad0c96 0x141c48d885d055e 0x27244b08b451026)) (q (w 0x1941d181930a8e 0x1de03185ef0036 0x1840a980cd0255 0x180c187846d1692) (w 0x16b42d787fb11fa 0x14cc59581b703e2 0x28e163847f07a6 0x2cac0498a910159))) (q (q (w 0x28c5a284e706e2 0x15243258563050a 0xe8c2a38505055e 0x6c245832500ca) (w 0x1dc0c980b906e6 0x1de19980630bde 0x64c03b850710b9 0x21ca031c0630bde)) (q (w 0x2a8446d8b110866 0x263c128818d0232 0xbb44ca848b138a 0xf1c4638b4507fa) (w 0x6c1d180c507ca 0x2f4203bc065003a 0x54c030846b0dd6 0x244200823101fa)))))) (q (q (q (q (q (w 0x1de43b280db0126 0x265412880ad0ef6 0x239c23f849703c6 0xfe41b8853b0a7e) (w 0x151c18f832f12c2 0x140c28085ef003a 0xccc031807702b6 0x289a048c01b00ca)) (q (w 0x7cc4de82450252 0x172c2d8893304b6 0x54c235862d0c4e 0x1403688bb0456) (w 0xa8c00f81d103b2 0x2dc444814b17d2 0x6ac200828503fe 0x149423f84970a72))) (q (q (w 0x1dd43b286bb0e36 0x1dec3bc86df0d3e 0x115c51f88171592 0xff440983e5054a) (w 0x742a3815b0122 0x12cc00d80650a1a 0x1dc28185010bde 0x1dda048c33300c6)) (q (w 0x6c048882b07ca 0x154590406380c6 0x6cc00640918016 0x115c2508c368147) (w 0xfc2aa40ad8836 0x2c5418587430512 0x191c1fe831f0c0e 0x40c04582cd07a6)))) (q (q (q (w 0x140c260837f0692 0x18ac23287fd0c06 0x151c20084690c4e 0x18ea07ac2c70a1a) (w 0xff418f8b15129e 0x3541e983d707b2 0x180c1bf834901a2 0x1b943c182c70ffa)) (q (w 0x2fd2068c7490d82 0x28bc29a809f0126 0x2fec39b8231045e 0xc2a049c41b019a) (w 0xdfc30087fb0aba 0xc7c19884a50126 0x24e280849507fa 0x96c1068b0710c9))) (q (q (w 0x7dc58681ab0296 0x24c1f585330a4a 0x1724315846d02a6 0x149c16380f501a2) (w 0x2b423f841b0a1a 0x18c2f784b30a02 0x24e2a3801b00ca 0x1b42fa8be10351)) (q (w 0xa1400f82a3069e 0x1d940a581b5016e 0x14942818b0d0e36 0x2d1413e89610a66) (w 0x125424b847f003a 0x10042a38063015a 0x1a7c2f785010ef2 0x24c00d80650836))))) (q (q (q (q (w 0x96c2f681f281a3 0x17d42e585b10ff6 0x2dc142834f0bf2 0x1c6c3b280f58466) (w 0x140c0fb831f0a7e 0x13b41f5852507fa 0x24c3bc869f01a2 0x1940318501015a)) (q (w 0x3d43b640938036 0x7dc18f853f0e46 0xfac29283fd0a06 0xb9419f40d189da) (w 0x1b42f888bb0bfa 0x7c151834f000a 0x52c0da80b7050a 0x140c58687230eda))) (q (q (w 0x25841e985330a4a 0x1a940688b4504fa 0x74049877b0f2e 0x122c24a84970836) (w 0x1940318501015a 0x2441b140938036 0x77c12880e313f6 0x2a341a289850a4a)) (q (w 0xf9450f8b4509da 0x125c24580ad0126 0x6c032801d0836 0x271a048c5ef0966) (w 0x10745a2409389da 0xe7a056c0930a76 0x10740ad40d1858e 0x2ef207ac01b00ca)))) (q (q (q (w 0x1b745f48bcb06ee 0x27f4510831f0296 0x161c29e84a90956 0xfb407a85250a06) (w 0x233c05683d307ca 0x18c032801d0036 0x140404885ef0966 0x115c20c82c8815b)) (q (w 0x6c04880ad0a3a 0x11c0df85488123 0xd6c22d8557049a 0x130423f853d0952) (w 0x2442a3840108d2 0x119430088fd0036 0x18c16383490bfe 0x7cc13f891c815b))) (q (q (w 0x15243258563069e 0x114c284885d01eb 0x16c441680ad055e 0xb1c1a486050bfe) (w 0xfe451f83250806 0x18c00e83d31026 0x314259801b0746 0x20b407a40ad8122)) (q (w 0x54c2ae40f58b56 0x189c2f0846d0616 0x244031854701ea 0x52e284885c8257) (w 0x56e16380910256 0xfc2bd835f0005 0x22c13382890506 0xc2c1bf83490206)))))))) (q (q (q (q (q (w 0x1ff430184c10612 0x189c315841508ca 0xabc20084690c7e 0x100c23f82c702b6) (w 0x12842528359064a 0x2d14473853b063e 0x18c2a380ad07fa 0x12cc00d80650746)) (q (w 0xdfa001c091018a 0xd9418f86070226 0x183c1fe87fb0c06 0x11fc1e986410c86) (w 0x100431f80d10976 0x233c4fe8325058e 0x18c032801d083e 0x31400d84b3075a))) (q (q (w 0xfe00184d30122 0x93c2ab84550f29 0x24400d857b008e 0x115407a885c8117) (w 0x6c12785570a12 0xdfc3dd85ff008e 0x18c59e82330116 0xfc157854909a6)) (q (w 0xc9416384b30806 0x25842798331018a 0x6c00180910746 0x1284252812a8117) (w 0xfc157808b08fe 0xc9416384b30806 0x52c18f8091018a 0x22e048803f055e)))) (q (q (q (w 0xff4299891b1025 0xb7c42b80b8815b 0x7c402381b70cba 0x142442e8563176e) (w 0xffc25d86450b62 0x2b4045848b13fa 0xfc15785490c96 0x1941d18063003a)) (q (w 0x6c04884b3075a 0x26f2001c00309a6 0x19042c885650c3e 0x144c15482690586) (w 0x53431f84bb0822 0x100414285470ac2 0x49c0a98588807f 0x2f44218846b00c2))) (q (q (w 0x151c3fd856511fa 0x277c12d408b850a 0x1a2c53680c70c9a 0x143c08181d30d52) (w 0x19041a783410982 0x105404585c70bea 0x149c1428401007e 0xfe00d809100c6)) (q (w 0x27ec066890d008d 0x3d415f85b7079a 0xfc157812b0a92 0x100c23f84a1094a) (w 0x14ec42e8233064a 0xd941a2898511ce 0xff45a2831f06b2 0xc1d783e500ee))))) (q (q (q (q (w 0x2441d180630966 0x165c001c01b00ca 0xa140ea403f8122 0x31442e86070ac6) (w 0x2d1418f8a4d0a0e 0xe8c031801d07fa 0xabc001819300ca 0x11e01f8091064a)) (q (w 0x21741428563152d 0xf940628507058e 0x18c192804707a6 0xabc00181930036) (w 0xd3a023c091007e 0x10ac30c89b70ac6 0x141c1ff885d050a 0xf941f6844513fa))) (q (q (w 0x122c4e48b45121e 0x64c01f82af008e 0x18c00e85470006 0x6c03280910746) (w 0x204c1fc8a3e8007 0x122c384403f87ca 0x77c3588524808f 0x18e27783fd0a7e)) (q (w 0x6c3ac80931689 0xc00e80c300ca 0x22e10a84fa80ef 0x29b40d681bb0669) (w 0x119419c825b03e2 0x189c3aa85cb0b62 0xb842358a550c5a 0x2c240268153044e)))) (q (q (w 0x2dc045872d0172 0x7dc0a387170d36 0x2f0c29288cb0272 0x11fc24b84a1094a) (w 0x1d74119840100ee 0x1a04473853f0eb6 0xcbc1ac84ed0a02 0xff45a280630662)) (w 0x1b5c3ab85270a8e 0x1d6406185ef0aa6 0x6c0328003003a 0xc7))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,76472675234545007642476600),(1,1056847),(4,1026919682631073927),(6,8412526041763293757582),(7,1026919682631073939),(8,1053922586415644778),(10,846851936235817990384456908807),(13,2064513),(14,1695873),(15,70126184012814280738275495),(22,1053963823470985419),(24,14362820694),(26,136126905203957675241519840365291285585926),(28,23287824494),(31,9335142501614775673038),(32,70730757612093237240627401),(34,113809789468807),(35,76473745627645274582900936),(36,9298280538114254045387),(38,96768768655499),(39,15827788350986566361114),(43,25577393810344079191474197003519500690074068238353),(46,8670996634326321660046),(47,14026907786),(49,1802369),(50,1777793),(58,4612095886679368613917),(60,826977194691401790933057019913),(61,1053962173397459034),(68,846853145309220565352855535686),(70,16617236416925606785221221818539524102),(75,68726859194416),(77,103366643761299),(80,129207449002157),(81,8412526042863006744718),(82,3166841946425577600608726120151796729356886022),(83,8458052024947925037261734990290969),(84,891425031574043337519234613286),(86,9335156010214634488016),(87,96217401974833),(89,27717009518),(92,174),(97,136353267327054),(108,1117005962520502327),(114,70730241049204429214081162),(119,11843327642267988451354),(120,1058466323049701515),(125,1876017),(130,203417369329699),(131,91819019944070),(132,139103993143472),(133,98416089710726),(134,124804368777350),(136,14905419600110310195234),(138,95117554827398),(139,99515601338502),(146,194620672491619),(150,1324114368224616454),(154,8486344543253510054022),(155,126455112851590),(161,130870057148278909912268808),(170,175938504491056),(172,121510599196848),(174,1342130966025822218),(176,1121522765751066831),(183,9335110971466964222126),(184,70730646913613845308473515),(185,136905037275306),(186,1053944578930204810),(189,30225912776728252397215784),(194,1414190210337841178),(197,70730204164734479723012267),(203,70729503089362892556976266),(220,126457730121862),(222,138552290164797),(225,138554706501746),(228,117661368533131),(229,9003105586046356021395),(230,109412615340170),(231,133052988022930),(235,5132029055486136968685132136964300),(242,15533207919153485086776),(243,129205166981262),(258,1441222253462593561),(261,84629271881429188815798289),(263,16644513965),(264,2031801),(265,921139219441970303187357696050),(276,73450656103665879947215002),(289,15089999657227509891106),(291,8744598960837414461610),(293,2515266397298923014271456770277404),(297,16912982202),(298,579425459774628592790428836040),(311,96218609991815),(323,8670987648019868377226),(328,11806758476523108302904),(330,2629913),(337,4706088545755149215797724698706054),(341,116009685147786),(346,2990435),(349,16711983320),(352,4722861929412298424346),(356,1139544861982884040),(360,6530723893084604801046),(361,128656685785142),(364,14563532854),(365,1139539913643458748),(366,139103993135292),(371,13355938164155175641165),(372,1639378441399263276),(377,272379150803069134022225027086),(378,9298276038911934242894),(379,128658297176175),(380,71032730817083462227730600),(381,995415378242396298),(383,1117021364273741935),(384,96216797290539),(386,120411087610010),(388,12322920481182758551622),(389,12322920481182758551566),(390,12322920481182758518798),(391,12322920480632667160590),(394,1695946),(395,1135035762783256687),(404,125358554357967),(413,9335174031209676832968),(414,1876175),(416,1540279456911474758),(417,1558296054712582170),(419,1558296054712647706),(420,1558296054712647754),(422,1540279456911376406),(423,1540278906820018198),(425,995413179554291858),(426,13892706443),(429,139102181105837),(430,4125806661722910743014263376384913609589063714),(432,626470808524551736640463814860),(433,599233709255209296722970951818),(435,7859263338288086687922),(438,1089973925906169995),(439,13892976810),(442,1540279456911474710),(444,8043744255183340355613),(445,1445753894462185570),(447,1558295504352788506),(448,68726859104285),(449,4612231017211601027128),(450,4722861909618672943126),(451,4722911482203614150712),(452,28992077934),(453,28186771566),(454,27918336110),(455,28723642478),(457,28455207022),(458,13355901074),(466,38690090862199362336251929),(470,139104865894605),(472,4722861911267604774938),(475,38690238400125353480118301),(477,563010430520672298),(478,4722884455657577693222),(479,4722888963655721566290),(480,576521229402767389),(482,1049435481946013865),(484,1035924683063902376),(490,827014676003635483799829528590),(499,1139544312226996437),(503,27808651491857247890653213),(504,55500015477384591845931025305908633614),(505,66527835906096),(506,70376126644272),(513,16242262243),(515,15705358563),(516,1859799),(517,9150634513636217192623),(518,4722884455657577725994),(528,259998239548003133278107533346),(531,9187577556224622493880),(532,3288653839),(535,76473745551076383128150192),(547,2974039),(548,139103993200816),(550,9003105606939358675099),(551,1621361843598065704),(558,76171477274750966398550184),(562,3449203),(563,936862534430228655),(573,4722861911817964568602),(579,1639370194860736556),(580,13960339658),(584,52896814142288846918213658),(585,1139539913509036205),(588,188022327369750),(602,38689869474234035106930714),(612,76473524199153047258488986),(614,15235178663),(624,175934276632636),(625,10884029392041627942946),(629,127556839334064),(632,13892796566),(635,4722911478904676614200),(636,14497218653),(638,136355885326525),(648,1139539913844588713),(650,1693423836756484184),(661,188030850195478),(667,9187568547375361794232),(674,1121530462131060905),(677,1932092624492609558),(678,11812552846),(682,14351864145614343323654),(684,14315123789751604543522),(685,14942159955973048975366),(687,15089887040847405711394),(690,3481959),(691,2810167),(692,3547451),(694,3481873),(695,3547409),(696,3449113),(697,3547417),(698,136353266909241),(700,3416349),(702,3547421),(703,14499591230488700059682),(704,9187528005080359206998),(705,14794739135668052885538),(706,128452205509049651562856456),(707,139104060121269),(708,11409866894),(709,3186983),(713,128452205653182433972502536),(716,8633913992795529773222),(718,3350827),(719,15235449041),(720,8486466158589753508040),(721,76170960756886063776391339),(724,70730646931628243079741582),(725,3449143),(728,3547447),(729,13651113095330943262770),(730,3416379),(732,1695887),(733,14020088512500852293692),(735,1035908187906162790),(741,3547457),(742,14942313105852063088706),(744,1089951383434608754),(745,842258351731556380),(746,1116972981198831736),(747,15052993570294320398402),(748,1441220604195176496),(749,1139540463399174320),(750,1450157),(753,136905037242576),(756,3187027),(759,16711164018),(766,3416411),(769,3514715),(771,100949254004974105169363023),(772,114363102445743),(773,1026941126060933320),(774,8634058125577939419334),(779,1049465168827113642),(782,133054799667314),(785,3383659),(786,3416427),(788,2974043),(792,138554706378813),(793,32947139672586426409041964),(795,76171477274750968546287816),(796,133056410091634),(797,8053899350),(798,1117021357562339383),(805,2031673),(807,1139544312226742453),(809,24846642980786600741089406530492738447876611489798),(810,1135037413930401964),(811,1135035764528775372),(813,1026919683100868776),(816,114363102478471),(817,1441222253462618141),(819,133049028067385),(821,96768768565387),(823,113809789468811),(824,21542994030),(825,932341339932147846),(826,1058448728514699406),(827,4722848418613416312911),(828,103670111943436653801439257),(829,1058448728716075162),(838,2596457950851484363688857282224150),(840,80273610948632),(841,68915671611061580860604555),(855,8523238031402606968974),(869,38690238400125902296408112),(870,1067478470509625544),(872,80273610948662),(874,837768498281513018),(876,927821796849270862),(878,963869287847886934),(880,981864992377716826),(881,70730204160208885702017159),(883,930969599781064652067789275161),(887,76473708711639128087331016),(889,2454431560583041301546289728946210),(891,1135006073687965820),(893,262473513392650549699564290058),(898,120410684416142),(899,121509928026254),(901,851283146058317978),(919,1117010367815032890),(931,38689869474251629440720922),(969,1450153),(981,125359158403281),(982,8634058125027780444298),(983,2941249),(985,12323366354038542647366),(986,3449209),(987,3088705),(988,12765664862997775466522),(991,3383611),(993,74962403881183750097879218),(996,15200693644017212915768),(998,97318457401512),(1000,1058448728514674830),(1002,113811266068646),(1003,1094477525801844870),(1004,1396182408629731366),(1005,2040035),(1007,8560316192426536075464),(1008,113813011087535),(1010,1062978716085379211),(1012,2629947),(1013,139103993397456),(1014,136905037242544),(1015,15839592655),(1016,139103993348298),(1017,963866537121988686),(1018,963850593868234838),(1019,9597206582),(1020,1134987380043858044),(1021,3481935),(1022,3514703),(1024,4612231017210325631005),(1025,3383643),(1026,3121499),(1029,1026942225773895887),(1030,1139536064883073231),(1033,139103523545288),(1034,12618090910408166268950),(1035,136905037054153),(1036,129207784546474),(1040,37480722140563735033741346),(1041,3383607),(1043,2629943),(1045,16980418780),(1046,3449175),(1047,3383639),(1053,136353803845689),(1054,1139536064883155144),(1055,3416445),(1056,842270998598467723),(1057,113811198787734),(1058,113811266068650),(1059,14315123807345938333762),(1060,16980418748),(1061,120960977100942),(1062,120409073827982),(1063,102814740168794),(1064,1058448728581857446),(1066,102816082477195),(1071,1562863428497678396),(1073,16911933499),(1074,126456320278589),(1075,133053390143549),(1077,138554169442365),(1079,1035945575864721494),(1080,932347939015483531),(1081,1117022465396441256),(1082,14564270256),(1084,127007553347719),(1086,8634058125027579388042),(1087,8634058125027579117706),(1088,3383667),(1090,8634062630277010899082),(1091,986406528444915883),(1094,563013731270230072),(1095,69521130771167260804972683),(1098,7651246166),(1099,102816753819802),(1100,37783396497499936803749944),(1101,129757674635440),(1103,16617053857904989653505839888341221385),(1104,129207784284330),(1106,1044948926627971215),(1107,3416435),(1110,7651115062),(1111,14362534027),(1113,936862532081139847),(1115,13651153631026661179442),(1116,1139532216457994416),(1117,8633913992245169733770),(1118,1035924132972388494),(1119,16643465271),(1120,38687840102695747849527322),(1122,102816485294234),(1123,120960977617083),(1125,113257751429198),(1126,10335928343),(1127,16242229475),(1128,129207784136843),(1129,129207784259693),(1130,1058466322848465038),(1131,129207784038539),(1132,1441222257623359536),(1133,139103993348266),(1134,61484137663793039905343291003197284450),(1135,96216797241383),(1136,950362888018804883),(1137,1058448728581857422),(1139,139104597401820),(1142,13651108582383788974135),(1143,129204361674891),(1149,990912328639144083),(1150,3481963),(1152,1139531663749259406),(1153,103915594293390),(1154,96218677321870),(1157,80273879416966),(1158,11585073225236054728730),(1159,1139539913912123604),(1160,986406529451376782),(1162,113812943519879),(1163,65977879126102),(1165,129757875929289),(1167,1139547060603052205),(1169,2028463815567242959403672777801746),(1171,14765719759),(1172,8486488679886492393677),(1173,986402131404865678),(1176,986404330495197326),(1177,3449191),(1179,114363102478511),(1180,120410952851598),(1181,9150648036531136757960),(1182,125358889951436),(1183,103916332548273),(1184,15839387824),(1185,136904500256972),(1186,1026942225639661710),(1187,1067466924429287566),(1189,125359158419656),(1190,113643749955257344492765209),(1193,15680227917992938782762),(1200,15302557905),(1207,1089999766509469807),(1208,139104060383445),(1211,1089970077414260850),(1212,932341891634348167),(1216,11812053097),(1220,120410617782426),(1222,1058449279075868826),(1223,139104060350652),(1225,139104597278893),(1226,8634067138824709456076),(1227,175930249510941),(1228,544999332492312632),(1229,120409141239986),(1230,13873392809667671556121),(1231,9298212983021070164176),(1232,134702725243050),(1237,139104597278925),(1240,8412526042313250930856),(1243,3514711),(1244,963854992451682438),(1247,103367622207080622914215958),(1248,102814740168758),(1249,8707921672962785788108),(1250,139103993299125),(1252,139104530301141),(1253,1062963869389619256),(1254,119859250946183),(1257,76473745632148873740386504),(1259,120960976576539),(1264,9335142475223274987690),(1268,13960085613),(1269,114859759716416045336723516),(1270,136128400889713847613745612530154444308486),(1271,792729753094414482),(1272,120409074057386),(1273,1950162551090642992),(1274,1117022465396433069),(1275,138553297944777),(1277,120960977551547),(1278,9335110971468910543052),(1280,129208186962093),(1283,1062978719844114637),(1284,98967590600758),(1285,1139547061408727245),(1286,1062974870613778537),(1287,175933739761724),(1288,1414215499172503594),(1290,9335169527061367455961),(1291,32947139636544433371283490),(1293,15839338695),(1294,15839338672),(1295,9335119975369697542350),(1298,129207784661197),(1299,13318999609771288756258),(1300,139103993143495),(1303,133053592002706),(1304,1089973925570625682),(1305,139103993274569),(1307,226507985715248),(1308,8929215044004330766538),(1310,129207784562893),(1312,1049465720797520014),(1313,8670987648019868237962),(1314,1067478468093370536),(1315,599233709292125307270466224332),(1316,1049465718582927530),(1319,1441222257891827768),(1320,1058470171944280203),(1321,1139547609687875765),(1322,8412701700842472407194),(1323,139104597016749),(1328,9335151509363786195153),(1329,96218878656654),(1331,1040440927074992270),(1333,1035924132972314758),(1335,8671005638774582501510),(1336,846779544618852499),(1337,13893189774),(1338,114363102224523),(1340,93696068076206599713513494),(1341,1022601344229814078840305811543),(1344,120960977551507),(1345,76171514168238016722231500),(1346,1139539913643598028),(1348,1135035764528775371),(1349,1094477525197996179),(1350,120960977641619),(1352,139102986346675),(1353,12618090910408166268998),(1354,4612231017210124402744),(1356,136903157743785),(1357,896312544523829383),(1358,1094478076094660755),(1359,13356040359),(1361,128108541042822),(1362,1040428282691272873),(1365,1053968771004096598),(1367,138551150141612),(1368,138551150141617),(1370,98416425255046),(1372,38687803191187703490355222),(1374,788210208669253766),(1375,4722614207239979999254),(1376,1441222253462552605),(1377,15839133777),(1379,8412701699742960402574),(1380,136904500125872),(1382,111829918476942290041921591),(1383,1878064824006098994),(1384,11437499272096421175334),(1385,1876176),(1387,73148092724462484783751307),(1388,1135035762850996366),(1394,8634058074443668545626),(1395,1049465171377447046),(1397,102816149790859),(1398,8707709930654252056605),(1399,842269349062525062),(1400,6936818041062713081990),(1401,103366643761291),(1402,846779546095444138),(1403,846779546095444141),(1404,133055739748507),(1405,9335169527061367193780),(1406,1135035764528513196),(1407,103915594293383),(1409,1040445325188653191),(1410,986399381686542483),(1411,102816753819818),(1413,842269349196808334),(1414,127558651379888),(1415,6936466715207572832285),(1416,139103993397424),(1418,12322906976431257542726),(1420,118209245298823),(1425,71032730812578761746538634),(1426,1058470170803527855),(1427,8670811983991209574535),(1428,96218677297287),(1429,74962403921718345767469234),(1430,1053969871657287846),(1431,76170886767241738325426342),(1432,136904701354157),(1433,932341341542989959),(1434,96768768532615),(1435,129207784300717),(1436,129757942849705),(1438,1139540463399272636),(1439,38689684993299542969016334),(1440,96768768688143),(1441,1139547610761617589),(1442,125359091286228),(1443,139104597401788),(1444,12765628834750780792858),(1445,1058466322915647630),(1446,128657693171867),(1448,136353803870262),(1449,9150242661980829327447),(1450,4908922546521090517159659511070923),(1451,120407731691654),(1452,128104850071694),(1453,1135044010999939241),(1454,6936818041062713122950),(1455,128656685785112),(1456,9335156008563756302517),(1457,9335115471767855333548),(1458,136905037045961),(1460,4722848418062922276878),(1461,563013731270197277),(1463,108203104102101054196080678),(1464,8670996655768945770638),(1465,128106460668038),(1466,15637995687),(1467,1026919682631098536),(1468,130305752514731),(1469,139102986395821),(1470,990912328102002771),(1471,4746653365566915461945481910894726),(1472,129207985979598),(1473,1876144),(1475,4746653365566915461932287771361414),(1478,82209907568657337390530567),(1479,13893181575),(1480,34759975017706604842237978),(1481,936862533691826311),(1483,1116991675178483832),(1484,9298249001915302977622),(1485,109411845440759198718222378),(1487,1139547061408465069),(1489,76171477310752275358351477),(1490,1062978719843836079),(1491,124806650757288),(1492,1026919682631073959),(1493,1117012562744901725),(1494,1089990964980629597),(1495,1035947225669820618),(1496,15570952368),(1497,8080516174183870578843),(1499,11437499272096421175318),(1500,1139513522210095258),(1501,98967590600728),(1502,1053941280395296874),(1503,846779546028318867),(1504,981897973699403803),(1505,927840490828922958),(1506,8486484121854260568154),(1507,1116991675178483769),(1508,70729023428980979902242951),(1509,1035926881885814886),(1510,94911671576630870917136428),(1511,981886981737521210),(1512,12322888959833724805134),(1513,792729753027199111),(1514,1135035764528619696),(1515,1324114368224616471),(1516,15680227917992938979370),(1517,64685169089639385337479254),(1518,986402681496125579),(1519,7895994673756424454230),(1521,963869288183488598),(1522,1026919682966642856),(1523,1049464069583937707),(1524,981883686357368922),(1525,133605024776249),(1526,113811198754843),(1527,7707939646129764596837884078243900),(1529,117653516001335),(1531,8486484108109022879815),(1533,1035947767908229147),(1534,1035945570160394329),(1535,1089999768120082543),(1536,1135035764393869423),(1537,1135033563760001135),(1538,1053968769125048378),(1539,128658296397852),(1540,1053968771272532058),(1543,842257802512646278),(1544,1116995522328051832),(1550,1035941176476033082),(1551,127557308899497),(1552,1026937277166207174),(1553,128656685785191),(1561,1445688469694595114),(1567,9298212976972413665452),(1570,623996741687136447094152888527),(1574,1049465170840576134),(1581,11585253399457786454071),(1585,927808049665204302),(1586,74962071812763328070680783)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2457737 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3342358629068d 0x22ec0d4889702a6 0xce4151800500da 0x14944658503003e) (w 0x205c5e1847f0a66 0x154c2a381b30362 0x12bc1f2875507a6 0x1004409845707f2)) (q (w 0x18c01f875d0eb6 0x6c3ac80650966 0xc00e80c30bde 0xc06185010172) (w 0x2cc51b4003803a 0x7641e853e8037 0x2b9c01489cd1085 0x2d0c0b7819d0636))) (q (q (w 0xd6c17188db16ee 0x14ec29e888f05de 0x116428e84a30b42 0x10bc3ed8ad308ae) (w 0xce41a740638a06 0x1453580b880cb 0x62c2dc831905c6 0x18c3f584a9092a)) (q (w 0x18e2808503085e 0x3c42585330a89 0x13b42a2407795a6 0x2b4c48a800904fa) (w 0xc6416b80771216 0x14042dc85031252 0x20f4546407780c6 0x5d40dc408b84fa)))) (q (q (q (w 0x22c22b8525112e 0x24a4569811701ba 0x122c280850300c6 0x2f72045c07709de) (w 0x24c41b8406980d2 0x7418d81e30052 0x1984037827d107a 0x1dc277808b171e)) (q (w 0x1a4281892915a6 0x274a00ec50100c6 0x125c00e406996ca 0x140c031892900d2) (w 0x97a00ecad30a02 0x2ce429240638ce2 0xcb400e406988b2 0x11dc17689c280df))) (q (q (w 0xbdc59b86fe80ef 0x2460d88af68117 0x236c050818d0a81 0x287c29d4093892e) (w 0x149411c84e08143 0x28441e84570d6e 0xccc46583390eaa 0x6fc25e84c109a6)) (q (w 0xe2c23287590a1a 0x1bc38b80b30b82 0xf9405040c38006 0x1d7c19983390eaa) (w 0x134c037850d1196 0xf9407188dc8143 0xe34312838b08ca 0x1d7c061872d0006))))) (q (q (q (q (w 0x138429240c580de 0x8cc1278bc308b2 0x2f0a063c53f14a6 0x2ee429c824f00d2) (w 0xf4c3a380cd045a 0x6dc0628755018e 0x119426980a10982 0xc05985c10716)) (q (w 0x232c3af80c30e5a 0x1d52050c06f0a1a 0x2841df8339018a 0x1d7c001850d1196) (w 0x13fc3af840100de 0x286280806f0eb6 0x239c061c3e505f5 0x236c245847700aa))) (q (q (w 0x31603780a10eba 0x116458881ab07e9 0x1504119818d1786 0x15406284ef0186) (w 0x122c00188db08ee 0x28603780a10eba 0x140405084ff119d 0x161c22b85248143)) (q (w 0x1a417d8bc3008e 0x122c23b875911ce 0x11640d98b10808f 0x5ac02384ef1786) (w 0x1bfc3ed808b11b6 0x140403780a105ee 0x1a60b48290808f 0x134c294853d0ec5)))) (q (q (q (w 0xd3a045c23308fe 0xfc418540a1936e 0x316567838c8187 0xd0a063c43f119d) (w 0x11fc15f8531100a 0xf6c063847908fa 0x9341188773019a 0x5140cf800d03b6)) (q (w 0x6440b482330ed2 0x76c5f140d18006 0x1b43fa80db0462 0x5a406881a911de) (w 0xc03480b881a3 0xaa40e0892281eb 0x12f425d83dd07be 0x3445f78a950a2e))) (q (q (w 0x1d0c3b3876f1732 0x170444087730ee2 0x17143da85c3107e 0x6ac2a3823304ba) (w 0xf4c1cc892681a3 0x249a089cb6b1332 0xf6c3b2832d188a 0x161208bc77307a6)) (q (w 0x18cc3798129006e 0x3cc02d8187142e 0x44c26e81170a62 0x344202876b10de) (w 0x170c2e38579107e 0x93412e86b90ee6 0x19ec11580cd0466 0x1d0c36d845f02d2)))))) (q (q (q (q (q (w 0x1a0c0d583ff0a8e 0xde3b88be303a2 0x2a9421a8a010db9 0x3460b48be30346) (w 0x12ba08bc9530725 0x9414e412b88aa 0x51647e8392804b 0x1c620a3c09f039d)) (q (w 0x4cc599414b97e6 0x56e12486b8829b 0x110a0b5c0db0cf5 0x5be0d384af0626) (w 0x1b745f184550262 0x69c252818a830f 0x71406d8bb88313 0x1db424e8753030e))) (q (q (w 0x8aa0c9c4970916 0x1f643fa81b702ce 0x2f6a0cac1270266 0x69a0dcc1a91666) (w 0xa6403884430946 0x6540dc81670fea 0x1d4c0c3824d0326 0x125c3b683f3093a)) (q (w 0x283428b41938916 0x93429e84d309e6 0xfcc24e8753030e 0x1da40b4815f0eda) (w 0x208c0c985c50f6a 0x65610082630b82 0x6e612689a10a79 0x12744f081870ea5)))) (q (q (q (w 0x236c3b683f30372 0x208c0188193032a 0x1c6410082630b82 0x65655583f28327) (w 0x6520e9c16911b5 0xc40e987190326 0x756286850a8327 0x1f8407184410311)) (q (w 0x2d3424a81d300e6 0x2c1c44b81e10a7e 0x83c0c3824d0b0e 0x7a20c4c03103a6) (w 0x9340e284f30156 0x12ac1948497030e 0x4cc21c87f5095e 0x6243ea88710ed2))) (q (q (w 0x64c0d580310a1a 0x114c58640ab8006 0x2d120c3c81307d6 0x429f839909e6) (w 0x170412f8233030e 0x50421041898166 0x6ac3b4818883b3 0xab40124189893a)) (q (w 0x4c409581a70886 0x62436e402588aa 0x1704148815f004a 0x2ac3a9849d0166) (w 0x6ac01881d30eda 0x143441d80030326 0x11ac23f85da8157 0x97c148823302a6))))) (q (q (q (q (w 0x2cc1c985c111fa 0x2ac3b58aab0802 0xc0c981ab1076 0x1db43b787690a1a) (w 0x12aa055c03103a6 0x11ac23f8b430b02 0xa42095c15302be 0xc438c812b17e6)) (q (w 0xe4c47e80b30b82 0x2fcc131412b8006 0x2cc2e0812b0356 0x1c643b58aab0802) (w 0x1dc428080030eda 0xc43b781d30156 0x4ae20f863a8157 0x2bd4119883b1131))) (q (q (w 0x143401884450946 0xf0c47d418988fe 0x1fd416f867b013a 0x8c46b831103b6) (w 0x1294471885115ea 0x5a423c881908fa 0x20fc0ad852c813b 0x6ac41d82630b86)) (q (w 0x11e423f854f0a1a 0x12ba0adc03102d2 0x2a9436e8189013a 0x2cdc0b4847902b6) (w 0x91c57e409d8062 0x924089415b8956 0xfcc24e87530d72 0x143438c81ab1076)))) (q (q (q (w 0x145c3db82908227 0x44c0ad84451076 0x1dcc2a7850d0062 0x36c4f741898eda) (w 0x1dcc04e81888327 0x274089876c8313 0x1cc21c81a68227 0x74e018815f15fa)) (q (w 0x143441d80b30f91 0x74c3a9849d03bf 0x57c0898afd088a 0x2e6404e876d0312) (w 0x1dcc018812b0a9e 0x11140ef409d8156 0x5a40af8aab15fa 0x44e3b9854f0062))) (q (q (w 0x109a095c09d03a9 0x11e458389a10946 0x2a20c4cbe30ed2 0x12f431080a983d6) (w 0x159423281fd0486 0xe4c1c5801b07ea 0x1d9c3b68aab0802 0x6220e9c76b0db6)) (q (w 0x1dc40d581d302d2 0x7563fe838e83a7 0xafc3a9886f0616 0x18423e831f0622) (w 0x185c0d28b5b095e 0xb2c3f941df8792 0x7040d381110ab6 0x6409381290906))))))) (q (q (q (q (q (q (w 0x744216846b097a 0x159447e84650856 0xe4c1c584450dba 0x2bf45ad8401081a) (w 0x5a40af876d1556 0xc0e981df02a6 0x1c643a186db0ece 0x2ac3b980310ede)) (q (w 0x4ac3b8809d0ed6 0xa0c19687528257 0x1204256855f0bae 0x11ac094847f0906) (w 0x159447e842b085a 0x2bf42008393088a 0x5a40af876d1556 0x1d9c01881df02a6))) (q (q (w 0x1dac38c87430db6 0x1dc400184d909b6 0x11aa094c77309aa 0xe4c1fa88fd0a52) (w 0x5a43b68aab0802 0x11aa0e9c76b02a6 0x7f4294846902f6 0xe4c00d83f511fa)) (q (w 0x6243b68aab0802 0xc09481ab03a6 0x4ac26a84db0ee2 0x2ac3b9809d0ed6) (w 0xc410a87190ece 0xdec01b409d8ede 0x6ac41d83f304c6 0x1dc401883ff0e32)))) (q (q (q (w 0x22345d983788157 0x76c41d86b90cf6 0x153c0558af50466 0x1dc43b787731732) (w 0x5a446780d10a02 0x2ae018809d0806 0x5a4055848b0371 0x27420188cf01a2)) (q (w 0x7942e2409d8062 0x27604e87008157 0x34626981cb17bd 0x2caa094c0910e01) (w 0x46c0e3822906a6 0xb1c08b411b8396 0x1b45e94117893a 0x2f8c57a81670fea))) (q (q (w 0x72c245811b0dba 0x46e3b4853f0a7a 0x1d9407184c9079d 0xca43a982e1022e) (w 0x14cc13e845b095e 0xc3b4847f092a 0x1db40b3815309ce 0x13a45f18af502d2)) (q (w 0x13a436e8be30bb6 0xc404e87690236 0x2ca08dc09d09fe 0x239c095c5051556) (w 0x13fc41d825f0b82 0x5ee1198003013a 0x5ec29c8a1d0591 0xc41268be30ed2))))) (q (q (q (q (w 0x12ac055825e82f7 0x139429a87711076 0x9345f1817b09a6 0x274018811b0466) (w 0x4a2055c7010006 0x2ae01880ab049e 0x117c08dc12b0b81 0x4a45f5825e8253)) (q (w 0x4ae1198003013a 0x52c27f80370165 0x2ac413084790b82 0x1c641e481ab0946) (w 0x8cc0558003013a 0x2e4095876d02d2 0x5ee04e85050062 0x5a40bd81b30789))) (q (q (w 0xc405c812b0eda 0x5a4282845c8257 0x27405c809115ea 0x5ee09580310156) (w 0x59c5ac80d10225 0xc4055809d15ea 0x5ec22a87710256 0x34604e84ff0e02)) (q (w 0x46a089c4ff0139 0x20ec115826302d2 0x44c05c8be3038e 0x27409580d10356) (w 0x272068c0310006 0xdc46941138a0a 0x1d941ed83f50a62 0x5a433d84ff01c6)))) (q (q (q (w 0x4a441f876d0296 0x8cc13086b90b86 0x2ac3b980030e32 0xc45f181c70356) (w 0x6543b84037813a 0xdc11584ff02d2 0x1c645f181c70226 0x1c040d58031013a)) (q (w 0x44e2d1815a806f 0x64c33d8aeb0fad 0x5a40d181a50046 0x27405580d10226) (w 0xde0188701006e 0x1c8c19c82c706fd 0x1c9404ec71b0e2e 0x34650d88128157))) (q (q (w 0x1682020c2710081 0x105c203893b08e2 0x1be2089c4090fb6 0x8840d5815313de) (w 0xe242b482390782 0x334391849d0e26 0x140c27f83628237 0xd8a094c007000a)) (q (w 0x4ae003800505fa 0x26720a5c1d50c0d 0xb820adc5c10ca2 0x252a0bdc2ef0e0e) (w 0xb8438f817b051a 0xb8417e87f705de 0x14241e181c905de 0x19ec0138ab482f7)))))) (q (q (q (q (q (w 0x205438d41898fa2 0x1704394882f07ca 0x1acc11c8663152a 0xdc0cac7270c96) (w 0x1424392800316a2 0x1b420e4c5050a02 0x141c05f80bd06da 0xdb428288bc8397)) (q (w 0x13f446341d382ce 0x141427f8b2b170e 0xf8454141df80e6 0x231c4a2871f00de) (w 0x1c7c2858b871312 0x2ad4368809903be 0x74c0c481cb16ba 0x1be4e0884300e6))) (q (q (w 0x78638f817b158d 0x1eb434688130e51 0x1c9c38f81e10e36 0x6ac13241e38a02) (w 0x17e40d381e58b96 0x1c6c43e88150882 0x2d4432581e3118e 0x77c392806f0a02)) (q (w 0x8cc00186950132 0xdc0c486d1156a 0x2c40e581d316ba 0x1be03989c11086) (w 0x72e421832d1725 0x23020efc4a70885 0x1acc00181e38472 0x1f440a981ab0e26)))) (q (q (q (w 0x72c0668b33034e 0x200c1a141e980e6 0xac196860883ef 0x22ea0f4c1e9041b) (w 0x7a40398005041a 0x1c9427f8636841b 0x180447e846f0802 0xafc2a08aed0686)) (q (w 0x62c18c825505e2 0x126c0a98227065a 0xac3908b33034e 0x1eb435982970532) (w 0x834071871b10fa 0x72c06681e90e46 0x29aa0c5c073000a 0x65a0e5c07314ce))) (q (q (w 0xc6c18c81cb00aa 0xe5433741e980e6 0x72c0cb800b00a2 0x65e0c5806f00e6) (w 0x2d5c42581e1026d 0x1b4445d82e30232 0xc74176805502ea 0x1bc0f48073032e)) (q (w 0x5ec42541e18316 0x19ba0bdc6d105c6 0x14240bd8053115e 0xc7417681e114d6) (w 0x1bc03981e9032e 0x129423c40538316 0x18240d48a6b087e 0x14c03981cb108a))))) (q (q (q (q (w 0xb6427c417b8316 0x35c11c847b07de 0x1c6c15f80030d66 0x54c1968b4b0632) (w 0x1bc389805302f6 0xe2029c0730316 0x290c39180ab093a 0x1414284843f006e)) (q (w 0x1c5c0d48905026e 0x192c331403980a6 0x1c84280806f8006 0x11ec3df849f0b82) (w 0x35c01c81530442 0x14c38b87130472 0xe638d80030016 0x32405580eb0691))) (q (q (w 0x17e42f885730bfa 0x2d443258339137e 0x141428087250e4e 0x1c5c16380370d2a) (w 0x19e2064c71b0e46 0x192c3e1834d09a6 0x1a54001872716a2 0x111c5cd40eb806e)) (q (w 0x1c9419c8401069e 0xa14075817b89fe 0x54c24e80c90e42 0x62411880370e46) (w 0x2c455a80bd0132 0x1c6c01c89c101fa 0xe600580530e2e 0x7540d58ac30611)))) (q (q (q (w 0xa1424f8473012e 0x1c4c0e48721117a 0xafc05887290312 0x3f41f28037110a) (w 0x212c49c870507a2 0x2c001803901ba 0x244201cc0530e2e 0x3f445e88af00aa)) (q (w 0x54c53540eb81c2 0x3ac38d80d708f6 0x14c38b8721093e 0x8e400180390da2) (w 0x12741fa40eb8e26 0x6ac21f88d10e46 0x26e4028866b0352 0xc11c80eb0a12))) (q (q (w 0xe436880530e2e 0x74c42a40518e26 0xe436880511382 0x141409580c88073) (w 0x27cc2fc40518e2e 0x192c267834d045a 0xd8c094888516a2 0xdc0018007000a)) (q (w 0x32c03c8b148193 0x17e42fa85730ff6 0x1a545a8864b069a 0x5ec163849d006e) (w 0x1c8414280c90e36 0x624391849d00a2 0xdc05880050e2e 0x1ca2028cb350356)))))))) (q (q (q (q (q (q (q (w 0x2f943738195138a 0x1c943938b510c96 0x1c8428285010366 0x14c38b871f093e) (w 0xfd401b86950006 0x8e456085c50f6a 0x54c02887131176 0xc33e81a90356)) (q (w 0x2c405f8027166a 0xe4002805301fa 0x122c4e28b6280a3 0x6a203cc3e51202) (w 0xc0423d40c98922 0x4cc390849f012e 0x46c03c87290192 0x1c5c38980e90472))) (q (q (w 0xe4003800500a6 0xc3598051019a 0xcc0d7814280f3 0x2bf40528445040e) (w 0x9245a486050afa 0x1c5438e872907b6 0x11b2064c7230d9e 0x200c3118b49161e)) (q (w 0xf4c05240cb858e 0x994325820714a6 0xc36787150e3a 0x1bcc28b40e98d2a) (w 0x14fc393864b09a6 0xf4c1eb83d914a6 0x74400186cf0e2a 0x11fc327872481d7)))) (q (q (q (w 0x46e237846d0802 0xb1c50480c9028a 0x1c8c0a9815f044e 0x127c06688e3034a) (w 0xfdc00f40c98e42 0x14fc25284a31026 0x28244d0824d0372 0x7e0cd81b10e3e)) (q (w 0x29613282070149 0x2d2430285cb0afa 0x7c39483db0492 0x1b3c38a871d0e46) (w 0x7e0d580030cfa 0x8cc21887af04c9 0x192c01b822b050a 0xffc3ed8409099a))) (q (q (w 0x6ac0cd801f1646 0x4bc390849f0192 0x1438b81270266 0xc33e80cd0026) (w 0x13a00fc71b0d2a 0x46c122862b01d6 0x15dc2e082c701d2 0x13e24e80cb0ca2)) (q (w 0x2961ed82490149 0x146c13f84451659 0x192c5a880371722 0x140428487250e4e) (w 0x2f92064c0030a0a 0x324390804f0366 0x15dc32880a50e52 0x127416380cb0b82))))) (q (q (q (q (w 0x54c11381ab0e46 0x7c0d481a70fa2 0x1a5403c80e30e36 0x144066867d0006) (w 0x1c7438f80390026 0x14c38b86cf0e2a 0xc1fa40138d66 0x4a01cc239003f)) (q (w 0x152c1c7404f81f2 0x1e624f828500a3 0x175c29083590d99 0xc841918ac9095e) (w 0x2f442af831f1586 0x6ac0d681af040a 0xe3c01c85c10ffa 0x1c7c25980b30a16))) (q (q (w 0xdc36787150e3a 0x1ba01cc721093e 0xe439284ff0ce2 0xc34a8721093e) (w 0x1c8c01f88e68073 0x2cc2698729093a 0x192c2e08999152a 0x1c94393806f16a2)) (q (w 0x1c7c01c85050a02 0x8e400180610e2e 0x1bc24f86708073 0xe428485030e42) (w 0x1c6a01cc0030e2e 0x54c44384011736 0x170407a82910e46 0x22b41c980b311fa)))) (q (q (q (w 0x1424390849f06e6 0x1c4c00180530e2e 0x1acc009867d0072 0x1be02985030c96) (w 0xf941f186550959 0x2d541fe40a587f2 0x57c0ce80a513f6 0x22141a5809f0462)) (q (w 0x1c4c03680670da2 0x4c33e804f0072 0x29603780530d66 0x354076889f00f9) (w 0xf642b785fd06fe 0xbcc2f385df07ae 0x1f6163849d0616 0xc7c1fe83d30ced))) (q (q (w 0x29438d833900fa 0x1b3c38a871d0e46 0x1a5404280610e2e 0x19f403780370006) (w 0x19c03686d10d66 0x1f625980530026 0x192c42881e50c89 0xffc3ed84cd0982)) (q (w 0xc1d783391646 0x13340d140a5836e 0x95c55888a10193 0x29438d83cb07ca) (w 0x19ec11981c5013e 0xdc03e8169131a 0x19f401c871300de 0x1b4368804f0d66)))))) (q (q (q (q (q (w 0x1f6029801300ce 0x146a065c3511109 0x18943da846d1302 0xb1c18785df0bc2) (w 0xa1439180cb0e36 0x54c0b4819d093e 0x1c843938b510c96 0x1c5c28284ff1516)) (q (w 0x3a601b800300c2 0x54140832113d9 0x2a4c1ea80ab0cee 0x1c741d78339058e) (w 0x1c9438b86cf0e2a 0xe3c30189b70ffa 0x67456140158e46 0xafc11882f10616))) (q (q (w 0xc144fd809f148e 0x1c5c00a871b110a 0x21433e806100a6 0xdc03680670da2) (w 0xb641c787fd0732 0x294463871a802b 0x263433d8233013e 0x1c9403e83f7002a)) (q (w 0x1c4c037803701d2 0x19f402780030072 0x4c033806d0da2 0x1b0a009c0530d66) (w 0x11ba00ac7a307b6 0x80439e4039828a 0x14e33d80b8809f 0x131411684fd0795)))) (q (q (q (w 0x21ca037c4ff098e 0xec203ec119092e 0xa4c2214085837e 0x2ae0d98aa4814b) (w 0xd34074c567176d 0x2a1402340eb816e 0x2edc4138a4e81db 0x9b4234874a81eb)) (q (w 0x80431c411b84d2 0x4ae04a8a708253 0x50e224814f0fd5 0x5620a2c16d15e5) (w 0x6c432d414f8f56 0x196142806482b3 0xd320b6c5b30d85 0x10f4089417b816e))) (q (q (w 0x28f416783271842 0x1822089c27104ee 0x27820c4c32b051a 0x24f45a2418b823e) (w 0x1c405c419587ca 0x4ae09580fc832f 0x174a0dcc41b1489 0x59445041c981be)) (q (w 0x75613a8ac882cb 0x293a0f0c3e91415 0xadc02041e58aa2 0x7a62a786e68083) (w 0x32a072c00b01c9 0x2e0c0a7400b8016 0x53e569899e8197 0x2cf2102cad31275))))) (q (q (q (q (w 0xcb463242079092 0x29e11e80a6841b 0x762107c1010df5 0x154407a41d98822) (w 0x44e13c811281eb 0x1a4a046c26b0119 0x6cc012423d81be 0x52e24e814a804b)) (q (w 0x2056c41d0159 0x1f9453140018aa6 0x982121c163091e 0x12745cd42478006) (w 0x29e0fd80a684b7 0x8f20fdc0e715ad 0x5a4450423d80ce 0x1be03784d084cb))) (q (q (w 0x2e9a13bc07117a5 0x210213ec24f049a 0xd140ca40e781ce 0x63e0c78872832b) (w 0xa0e1bf84b904b5 0xa261ec83d70b99 0x30c1868bf70ec9 0x12b45f384a88187)) (q (w 0x1de40c848d00ee 0x1c4a149c203070d 0x1dc4fe404f809e 0xa7610081e480ef) (w 0x218c35a82490e7d 0x5660d981588547 0xa963b0849f0f35 0x11f2156c23b0d95)))) (q (q (q (w 0x29d20dcc4770372 0x36c0e642af865a 0x151c0f141cd8fa2 0x21145bc84aa83c7) (w 0x77a15bc07311c6 0x11e215ec4750336 0x129415e81a9087e 0x182452087e1056e)) (q (w 0x2eb43d342b780e6 0xda43d587de8593 0xb3e0d98a98859b 0x8740218179041d) (w 0x2c41c24179843e 0xb7e0b0860a85b3 0x2e2172c3390749 0x6ac0aa42ef974a))) (q (q (w 0x204c00e82b11762 0x151c1968ad307ee 0xb4514829a803b 0x18142e5801c8537) (w 0x210c5ae8c04803b 0x2e400e834301ae 0x14e46048c07169a 0xa3c1588a1b0fd6)) (q (w 0xa6c1968ad31026 0xdcc15f83e507a6 0xac43f58aaa803b 0xcb456988130516) (w 0x27f428388ce8517 0x74145802d10de 0x7618a83e507da 0xbdc2458b8101a1))))))) (q (q (q (q (q (q (w 0x1a6a00ec3e5003a 0xe745fe802d893e 0xa94437864b1396 0x233c2cf84ff0a0e) (w 0xfac17b848b13fa 0x236a068c3e507da 0x6445cf8a570986 0x112430481b50f9a)) (q (w 0x2b4c076832d0286 0x34417e832d0c1a 0x7600e83e507da 0x34639188d90f41) (w 0x1c8a145c0030035 0xb1c185428f8402 0xbce35f88128537 0x56a17dc2390d6d))) (q (q (w 0x7fc34f4301873a 0xc3624e8bbc860b 0x1e2189c1b30a21 0x29e41ba4315816e) (w 0x1cda192c82f1046 0x16a2198c7390802 0x281c4fe433380e6 0xe0435d43358916)) (q (w 0xdd219fc7b90f02 0x844594345936e 0x1403581348043 0x19ec557898c826b) (w 0x4d609a80b886a3 0x1c2a1a9c49d0d6d 0x59e5ae823d02ce 0x1e821acc1530445)))) (q (q (q (w 0xbc5c6435f8a06 0xd960c68a48805f 0x7ba0c7c18f0c2d 0x6ac0d181270c96) (w 0xda61c485b10e4e 0x2c4130882703e9 0xbfc0d48843024e 0xbfc1fa436b87ea)) (q (w 0xdac393437180e6 0xdc60d5836b86e2 0x211417f836906d5 0x1c3c0a9800306e2) (w 0x1cf410c821b019a 0x1ae03585d48433 0x86e03181ff0e49 0x92435381c3093a))) (q (q (w 0x86a1b4c7a70d8a 0xdae3d386c50492 0x2dc4cb829500ad 0x1e94392864b073a) (w 0x1bb43cc88950a02 0x24da02bc78b0e9a 0x1d7c14ac2d5065a 0xf741ef8057093e)) (q (w 0x15e36287a70592 0x7cc1a680190259 0x15fc411882f0b1a 0x2dc4cb84df0b82) (w 0x1c94325839d1332 0x1bb428088950f4a 0x1e6412486a70f16 0x6424f836a8033))))) (q (q (q (q (w 0x6635387a70006 0x17421b5c1331651 0x19c2e8437181b6 0x14043cc437780da) (w 0x226044876e86f3 0x1c342e88ab502d5 0xdee0368b2682d7 0x59a0b5c70d02d6)) (q (w 0xe0638681678f1a 0x115409881b302dd 0x2ffc0ef802082df 0x9c014840312de) (w 0x59a013c70d166a 0x59e0b5870d06f6 0x12c46880c70fa1 0x12e386816b02ce))) (q (q (w 0x1a9a063c0df0701 0x10ec54441678436 0x2ad4118416b8632 0x86e06385d1012a) (w 0x1ff423f8ac30535 0x1d7c3cf838f022e 0x25bc0b3437b92de 0x1c345ae82330096)) (q (w 0x31c2e880950006 0x2d7411981668703 0x31c2e880950006 0x10dc54441678e1a) (w 0x25dc5dc89370c12 0x59c5ff832d02de 0x25410d815f0702 0x1c3406385d1156a)))) (q (q (q (w 0x9a04ac04b0806 0x6a013c0950096 0xc38681ff015e 0x25401386a70e4a) (w 0x12e21f8b36804f 0x574243859d0c69 0x5f401e805b08c6 0xc6a01ec0f30a62)) (q (w 0xa541968bff02d6 0x25638680730592 0x170c2bc883f0079 0x54c0d281ab04c2) (w 0x14c423f8940807b 0x78c3df81ab0cbe 0x1c3411f803d0442 0x2ec4228840a807b))) (q (q (w 0x1c9435382d1065a 0x1df40588b7117fe 0xf406680d71086 0x1e3409380950d12) (w 0x1e9c39d86c50386 0x22ea01ec70d00e6 0x35c3be8b71055e 0x6ac0a981e3019a)) (q (w 0x1e3401e81a70352 0x1c3403986c50e76 0xac5b984b0807b 0xc6c0d281a716f2) (w 0x119c38640958632 0xe242e5832d141e 0x1b1411f81c3007a 0x1df201ec7a70e76)))))) (q (q (q (q (q (w 0x1e3406680d716e2 0x1d7c1b4879e815f 0x112c1d08592818f 0x20c183805b0c66) (w 0x640d780330102 0x8fc0e180630e9a 0x265c2e3856d0e76 0xce3d386a70412)) (q (w 0x34c06780350105 0x61402c8485005e 0x15b42988033035a 0x171c26e87bf107e) (w 0x265c44685c10b86 0x1e2c3a686ed0412 0x1e9c39d823f0386 0x127c1bc40338d4e))) (q (q (w 0x6bc00c403587ea 0xd43d24019835a 0x1a2400c81c30066 0x1cec11f80c708be) (w 0x1b1401e875f0f4e 0xd61ce817a8067 0x1fc3b78725060e 0x140402c85090f4a)) (q (w 0x1a9c386803300ae 0x1704417849f0f32 0xfd413085c70ada 0x70c06386890032) (w 0x1e9c39d86c5047e 0x222019c03d0ebe 0x211c1cc85e90a12 0xf4c1ee83db07fa)))) (q (q (q (w 0x1b143d3878b0e9a 0x252c06b877c80af 0xe6431983fd030a 0x1e9410489cb09ba) (w 0x14bc23f85e31236 0xc841818057055a 0x20fc019831f0646 0x170c3cc87bf105e)) (q (w 0xfd4130849f0b82 0x1d3435386890032 0x117c3af81c30f1a 0x1cec11f803d018e) (w 0x268200cc6c50f4e 0x251c591403382d2 0xac09988cf174a 0x37c0d481a50ba2))) (q (q (w 0x5a407c80db01c6 0x85400c403d8e1a 0x166094872480af 0x1e9202bc52700ad) (w 0x122c3cc87ed0cce 0x16e3af896f093e 0x16c30e832d0129 0x1efc2e08a0f04be)) (q (w 0x15c3d382150442 0x42416d40578e1a 0x854433805680b7 0x1fe50e820680af) (w 0x15c23d821510cd 0x57c0c540578006 0x1a40f2873a8103 0x20e10080698e1a))))) (q (q (q (q (w 0xc6a044c61d0ebd 0x25625781a716ea 0x68a063c4391621 0x2a8c452404b8096) (w 0x21444718b250046 0x34e2518442819f 0x1a9a079c41f1129 0x5640254129816e)) (q (w 0xf433d88c512ee 0x1c343c681690156 0x12e0d8804a807b 0xf40d180c704a5) (w 0x23340f940c78e1a 0x5763868127033e 0x1e3400c803f1389 0x5740d4861d02cf))) (q (q (w 0x1704411803d018e 0x14043d2820104be 0x25dc11980030e4a 0x31e38680ab0096) (w 0x2d5c46882b71485 0x6a4099843f0882 0x31e38680c701f2 0x944057c0af02cd)) (q (w 0x15c38681630d8a 0xf4063873b02a6 0x18740b3825082bb 0x1c34063816302ba) (w 0x58c02540c7807a 0x66402f84ac8097 0x90c0b181b1091e 0x1e3402d801880bf)))) (q (q (q (w 0x15a0aec0c7007a 0x1c340a9819d015e 0xfe405640af8e76 0x27141d68a85168e) (w 0xf43c680190a02 0x17c0ae81b312ee 0x3f201ec70d018e 0x1c34013885506e2)) (q (w 0x3f4066805680bf 0x1b1455c86a680af 0x17c39d80570162 0x49c00181530342) (w 0x1a9a02bc70d0266 0x4a40f940ad83fe 0x21144b783890b62 0x3cc386812700ae))) (q (q (w 0x15e0568003007a 0x221404f899b10cd 0x8cc1bd877d01ba 0x1cc0a9896f00c6) (w 0x68c026806106ee 0x1c340568057034e 0x15e3928003007a 0xe641a680b70e49)) (q (w 0x204c2e08927105e 0x17c39d80191582 0x182443c827f051a 0x1e344b78073065a) (w 0x6ac01e80f30e1a 0x1a9c362800300ae 0x6402c801a8033 0x6600180570356))))))))) (q (q (q (q (q (q (q (q (w 0xf63c688130c61 0x15e00180ad0035 0xc543af40598356 0xb84582877c80bf) (w 0x13414d886706ee 0x7cc0938429034e 0xe242d8879f0e1a 0x6c3af838f0ffa)) (q (w 0x1df2026c0630466 0x11fc0a98887022e 0xda4433898f0522 0x8cc02680b70ede) (w 0x1c3435381ff00c6 0x1d7c05985c10f3e 0xc1968961065e 0x1363c6831f00b2))) (q (q (w 0x204c01e89eb0f4d 0xf6001878d07a6 0xe9c3b785a100bd 0xafc353815b0f4a) (w 0x185c23f815308da 0x15c0d584af095a 0x23f401e83fd0732 0x2cc1c985c10cbe)) (q (w 0x1e7c00c87990006 0xd5a01ec70d009a 0xe5c1f28af911c2 0x9c1588b450a16) (w 0x219c257887503aa 0x6c03181ab0466 0x258400c86a703fe 0x9e3c6803d04e6)))) (q (q (q (w 0xfcc0d5818f08b9 0x195c22b845b0f4a 0x1c343c68961004e 0xf413982710032) (w 0x16c3d340278006 0x6c03482330356 0x2cc2e080ad00c6 0x6e013878d0006)) (q (w 0xcb43868473126d 0x2ffc3cc849f0ebe 0x2bc36240278032 0x9c25681b317ca) (w 0xcb45ff870d0f1a 0x643cc849f0ebe 0xf62518616804f 0x643cc849f0111))) (q (q (w 0xac535404d8036 0x9c02681a90636 0x127c3af832d0e1a 0x9e00c87990036) (w 0x8342e083d303ed 0x3343d2850b0106 0xcc58388c5084e 0x33c3be81b312ee)) (q (w 0x59401e82bf05aa 0x9c0b48ba5164a 0x233c386878d0f4e 0x127c3af8bff0a8e) (w 0x9e00c87990036 0x124c4e2814312ed 0x1d7c1968027003a 0x1c3400d8bff093e))))) (q (q (q (q (w 0x1c9400c88cf0f32 0x35c42f83428033 0x6e11d83db076e 0xfca013c5070031) (w 0xc33b40338356 0x15e001838c809b 0xc02cc64b00c5 0x1a6282801880bf)) (q (w 0x6fc04289d70189 0xb601686a28107 0x1dfa042c3e503ad 0xd3c19c869f073a) (w 0x12541034089869a 0xf941e540ad84e2 0x31e2008018815f 0xe206ec4ff0031))) (q (q (w 0x1e8424d8507018e 0xafc3cd815302d2 0xc14b8071063a 0x3ce071887e818f) (w 0x4a60388297000a 0x102409484a51749 0xc6c00380c713de 0x1ea2063c29700e2)) (q (w 0x11fc29484d30a86 0x119447e8469097a 0xc119838b0726 0x640df8401096a) (w 0x2d3424d85070e4e 0xafc066879b0f42 0x1cf414b8071063a 0x23544e641298006)))) (q (q (q (w 0x31c14b80710252 0x31e0a68c1080e3 0x1704411864b03e5 0x6a40d5812704c2) (w 0xc3938233034a 0x50e117812980e6 0x1ee400c81c700b9 0x7d42d786030f22)) (q (w 0xafc115877f036e 0x4a4079831d11aa 0x67c09380cd0e4e 0xac00280db13de) (w 0x5340a180710ee2 0x27bc0cf80c714d6 0x6a202ec14301b6 0x36c02e8b3300d6))) (q (q (w 0x1cc482405d8286 0x3f4058805c80d7 0x1aa2063c06b00e6 0x1dc4393805d016e) (w 0x31c608814d00e2 0x1e4411e405d80d6 0x2cfc3bf406b918a 0x2e5a038c0030f42)) (q (w 0x1f5c0368aff120a 0x8c4462822f00d6 0x1ae1178007145e 0x1ae035809b0ba9) (w 0x1ac02cc23300b1 0x176001805d054a 0x1e4402e88c50479 0x93c5cb405d8462)))))) (q (q (q (q (q (w 0x18ea035c8c5045e 0x17420f877f0672 0x3ce055805c818f 0x644064412982d2) (w 0x2314118822f172e 0x2e5c132812902d2 0x5a40798169118a 0x3ce0368c108193)) (q (w 0xc7c4f440c98192 0x1c63bf8071022e 0x4a600187a11336 0x221400180710f41) (w 0xbfc3b08129013e 0x1840ce805902a6 0x32403982ff01e6 0xc033806d0baa))) (q (q (w 0x221404f89f080b3 0x1ac5d587a880e3 0x1dfc06386770156 0x174545801900e2) (w 0x1d8407987a100b2 0x1b42ea80c900e6 0xd8a02cc00300ce 0xfb4042405d83f6)) (q (w 0x216001838e80d7 0x4fc0df81f902f1 0x31e00182d88157 0x62064c1c70031) (w 0x1f5c00c40f389d2 0x4fe25984028253 0x98a0a1c4cb0031 0xc12e414d8006)))) (q (q (q (w 0x58e25981ce82bb 0x14620b3c4b306ad 0xc28d416b8006 0x5e6001851682df) (w 0x14b20bdc4cf0031 0x12cc285417d8006 0x63e001825e830b 0xe120ccc4b3119d)) (q (w 0x272400c41c38006 0x2ce00180b2838f 0xe220e7c003070d 0xc1c541d78006) (w 0x7de001839283c7 0x620fdc0030749 0x12cc523420987ce 0x8562598a38841b))) (q (q (w 0x2afa10dc4b31429 0x12cc1b642218006 0x8fe2268018847b 0xef2121c00316d1) (w 0x2a7400c42538006 0x97e2598b9e84bb 0x2bea130c4b31745 0x12cc29b42638966)) (q (w 0xa36001894c84cb 0x12d214ac0030a29 0xc27b429b8006 0x78625981e0855b) (w 0xa420aac00302a9 0x8a400c42918006 0xabe00182c08453 0x1d1a160c4b305e9))))) (q (q (q (q (w 0x12cc1b142c98006 0xb66259836085a3 0xfa16dc33b0031 0xc331403f8966) (w 0x2e005801885c3 0xe203cc00300f1 0xc08b40398006 0x52e001814a822f)) (q (w 0x28c2028c00300a1 0xc06242f58966 0x660378018818b 0x18a037c4b30315) (w 0xc14940638006 0xa4e00182e48317 0x51a068c00301a1 0x12cc04041478966))) (q (q (w 0x6e001801a8103 0x172001c0030105 0x8e4031405d8966 0x1414b887c8107) (w 0xb96200825a852f 0xc5605985c102a9 0x1f440d5829705ee 0x1424281806d034e)) (q (w 0x96a18ccb1901c6 0xc863bf88cb122e 0x1bca141c2c70505 0x1adc5b783d907ae) (w 0x40c141875b0e82 0xb9c410846a865f 0x1a141248401035e 0x40c19786bb0ef2)))) (q (q (q (w 0xb0c41042e78302 0x10040d7846f08d6 0x1de43aa86850492 0x5e2124c1810d76) (w 0x12dc3ad82c50de6 0xa0c1a1826b066e 0xc841738249055e 0x21430180b30ca2)) (q (w 0x40c0fb88fd0aca 0xd9c0b341038302 0x2ef4056893d072e 0x89c081878910d6) (w 0xa2c031815302be 0x140c06683730522 0x2cc2e081270a12 0x7bc0dd81b7004e))) (q (q (w 0x2fc00382110c96 0x4bc01581270a06 0x4c0f185ab0632 0x2c640718297004e) (w 0x2e942528608800f 0x1a056c8e31646 0xac056829705ee 0x1428484090632)) (q (w 0x1e0368b1901c6 0x4aa015c25d15e1 0x3042056c5d500b2 0x140c4f789c10066) (w 0x4436c849d15de 0x43407186731646 0xce06f800701b6 0x2aba05fc007181e))))))) (q (q (q (q (q (q (w 0x14240cc8b3711b6 0x2fc01982310136 0x4be28482f68207 0x59e05e80331086) (w 0x59c031820106bd 0x2fc04d82330206 0xe0c00087a28207 0x13aa000c3990196)) (q (w 0x41cb829f189a 0x140c28480ad0402 0x3f40ce8843000e 0x2fc1128033017a) (w 0x210c097810302d2 0x5a401980bf017a 0x80402c40018206 0x142417b850300c6))) (q (q (w 0x32e1168233015b 0x2f407e88430002 0x40c0b48033017e 0x32e04f80ca8003) (w 0x210c08181690002 0xcc05f80bd01fa 0x114417b4001804e 0x4be0ff80628207)) (q (w 0x59e2ba82c102f1 0x100412d808b08d5 0x15642c58249025a 0x194414a81cf09ae) (w 0xbdc0fb88fd0166 0x4ec07f818108be 0x196c10881508117 0xe5c14f82750566)))) (q (q (q (w 0x1f6400b808b0732 0x6840db81c503e2 0x6ac1168bbf02a6 0x8041f982330522) (w 0x9c0038885015a 0x170407e850300b2 0xbdc0f185ab0166 0x2fc05e88430a12)) (q (w 0x32c000845f0066 0x3f4000845f1086 0x22e01980bf017a 0x3f422f88430195) (w 0xab2056c033017a 0x1641cb82010732 0x142428182f7189a 0xcc42180fd000e))) (q (q (w 0x22c056844508be 0x4c05f80bd0002 0x215403381d28003 0x29ba000c0330002) (w 0x1ce2002c00500ce 0x2eda003c72d093a 0x1c019c5c11046 0x5d4548822c8117)) (q (w 0x12545b040ad823e 0x2f609185410a7e 0x1d740fb840117b1 0x11aa05fc2f70eb6) (w 0x7dc47e8117178a 0x1ce412987368197 0x54600986f8825b 0x78a000c0010171))))) (q (q (q (q (w 0x17020e7c815105a 0x7da0e9c15d0166 0x20fc0be42118ff6 0x86410e42258b86) (w 0x125c2ee8a1c8493 0x2e212dc121107a 0x374034825d923e 0xbf429180468507)) (q (w 0x12f214ac2f70956 0xcc45b7806303d6 0x119449987370e72 0x3345be41eb83c6) (w 0x7ac0df829b097e 0x1194269835b05da 0x115c4e9844503c6 0x6340cc88db052a))) (q (q (w 0x15041198b310322 0x4841418b7b092e 0x644255825b1326 0x7ae24b825b0a82) (w 0xd94255425b84ba 0x97c12d8191092e 0x7ae05c828303d6 0x47e08f824f04c5)) (q (w 0x1cb212dc5c105c1 0x3ba041c6b70106 0x1ce406b82e10472 0x84a077c77b0d86) (w 0x157c32486210152 0x2a60fc81fd0b06 0x1774031823300fd 0x149c39986d30152)))) (q (q (q (w 0x1194499849702ee 0x57c1e4407f83c6 0x177405c82638232 0x3b203fc07f0507) (w 0x48404989fd05fa 0x93c04880b88127 0x143403f83310123 0x1fe0f581990126)) (q (w 0x13c14bc23300c5 0x47e24b825f023e 0x47c03f80910e6d 0x2cdc1318c0480ff) (w 0x66403f80b90362 0x12b4530804680ff 0x6c44fa8b37052a 0x125c090849f0172))) (q (q (w 0x40c4b883288123 0x12b422f849d008e 0x6ac1ae879b0956 0x91c0fc81fd0402) (w 0x1efc23285c105c2 0x1e0c11c890d0b6e 0x2445fd86c10dca 0x125c0bb81210a4e)) (q (w 0x1fc0df819903d6 0x1b0411c829a8123 0x2b94054410397f6 0x4040a9877511b6) (w 0x243410e820101ae 0x5dc293823905c2 0x15a42e581bf0332 0x78c232893303ae)))))) (q (q (q (q (q (w 0x7ac03f80910206 0x47e20086c28203 0x97c269809302d9 0x2a2049c4970a7a) (w 0x18c46d8201023e 0x1af40498233031a 0x119408181010d5a 0x6fc04881e31266)) (q (w 0x5dc293819900fe 0x1edc0c7407f83d6 0x292405c409182f2 0x97c0c884ab031a) (w 0x1fe24b807f0a02 0x972048c2010121 0x1fc06e8121030e 0x64444d40938bba))) (q (q (w 0x71c09080930a82 0x7ba03fc07f092e 0x12b2049c1f117ae 0x1e144a18495064e) (w 0x1e5c24e804705ee 0x40e05b863a8203 0x1ee208fc1ff0e41 0xb6c15f873717f6)) (q (w 0x2ebc52987790ed6 0x5841d383a90756 0x5342e08803003a 0xbdc24e8047023e) (w 0x6c40d98bcb0356 0x1a8c3cb80b90202 0x47e29c88fa8203 0x1320b6c4d503f5)))) (q (q (q (w 0x37c11e41778672 0x63624e81d6830f 0x36c04d81a10255 0x66e0cd8b828363) (w 0x210c2d8818d1785 0x8c40db8ab50fb2 0x2ea45cb8bbd0336 0x41c06d81b1049a)) (q (w 0x2ea20c6c127030e 0x41c20d80db118a 0x10fc0c68169174a 0x14040c381310266) (w 0x9f446d418d8026 0x66e0b4809b0366 0x42c08689f11645 0x1f441b580730336))) (q (q (w 0x6340c3885102d2 0x1b6424e83f28217 0x66e039806d0022 0x6cc0f5c30d1785) (w 0x23140fdc3f303f3 0x6ac0ce819b01b6 0x1b620cdc073030e 0x213c3dc8011058e)) (q (w 0x1b8212ec0cd01b6 0xf4c00886d902ee 0x93411680ad038a 0x17f424e8056815b) (w 0x36c12e80110db2 0xf4c10d83fc82ef 0x90c026847f063e 0x2fa208bc339022e))))) (q (q (q (q (w 0x86e039813f004a 0x1cc09f80251779 0x45c0128bc28487 0x54c056821b0486) (w 0x18409f819b0346 0x1b4039817700b2 0x63a08bc037030e 0x86e2e5819b8402)) (q (w 0x6745c180251361 0x17404f80711772 0x1cc0bb8117110a 0x4fc01b818700da) (w 0x4c12681fa80e3 0x6340d381ab0216 0x28e42480a2822f 0x2b429e802901a5))) (q (q (w 0x4ac11682d103ba 0x292056c13f01fa 0xf4c2a080bd0946 0x170419c8803068e) (w 0x8041f9814d00f6 0x2b406680e302ee 0x45c05181ab027e 0x1c40d381a9030e)) (q (w 0x63428080130216 0xbfc18a40a3806e 0x1c40d381ab0146 0x63428080130216) (w 0x304414c887c8147 0x172c0aa40a581c6 0x9fc19c834f0bf2 0x3f4058887d0efe)))) (q (q (q (w 0x26405740ad814a 0xa640ef40d381fa 0x34c056411790f2 0x2bbc2808187014a) (w 0x34e06d80d282ab 0x9fc044821b0bf1 0x2c4069808990fa 0x36c09580fd0466)) (q (w 0x28c08b8aef02aa 0x1c40d481a70356 0x4c0c6810b027e 0x2e401b81870a02) (w 0xe74192828c80e3 0x20fc3da85bb0d56 0x63c2e085c30b8a 0x2c4044884b07a6))) (q (q (w 0x4ac07e864b0466 0x61c009807301b6 0x2c0c09981168113 0x4fc04486730147) (w 0xada044c1870a02 0x34e0b4836b0396 0x6ac056894b1095 0x6240f98127034e)) (q (w 0x192c0c785c11046 0x4c55e8b5d0466 0x29407e80b10f22 0x28c03981870a02) (w 0xdc069813f0112 0x29609f80248147 0x312056cb8316ed 0x1b8426a849d0672)))))))) (q (q (q (q (q (q (w 0x1fe402e86d90022 0x294056401182ee 0x8b40db8011038a 0xdc280805902ee) (w 0x1c405181a302d2 0x1fe2008c06700da 0x17642781c91002 0x1404117809b00b2)) (q (w 0x440d5819d00da 0x231412b401180e2 0x19c06d805c80cf 0x68c0d5850100b2) (w 0x176008806d00e2 0x13543da844502f1 0x66c18b85c5165e 0x4c02c820100c6))) (q (q (w 0x1740b4819d0a02 0x1c405180110466 0x2bf40c983508023 0x1760cf81a10872) (w 0xc5c00a83db06a5 0x5e4163828e80cf 0x200c3da834902ce 0x19c2dd865f0cca)) (q (w 0x2f5426a8339088a 0x296119831700f6 0x46038805d0021 0x17611980a500c5) (w 0x192c02e82ff00c5 0x1abc11382ab110a 0x69c57588e3034a 0xdac55e405d8466)))) (q (q (q (w 0x29606d80df044e 0x1ec07380e505a1 0x170c41f85bb00ce 0x19ec17f8317048e) (w 0x76c02e81ab003e 0xdc05280fd0466 0x7a02ec2570146 0x4c40d381ab03f2)) (q (w 0x74a033c0a30cea 0x2e945de849d01f6 0x2e9c0068bc70836 0x19e05180671786) (w 0x6dc19c899b00f5 0x762052c4bd0976 0x5740b3816b0552 0x191444085cb0ca2))) (q (q (w 0x13542418461014a 0x15d436b82ff062e 0x6ac57e40ad893a 0x19a422285cb02ba) (w 0x2b4062c17d1132 0xc5c26a849d0aea 0x31417f40ad85fe 0x7a435240c5862e)) (q (w 0xad424340d385fe 0x5740528183024a 0x196432885cb1102 0xbfc26a82eb01a6) (w 0x60c1cd81d8814b 0x1ed40ae816b02f2 0x16ec33486650b96 0x1ba431e80c5014a))))) (q (q (q (q (w 0xc5c26a80ad0e46 0x74420f805f05fe 0x6c41b58106814b 0x2b60b487d1028a) (w 0xdc05180a500cd 0x41a033c05d015a 0x2152052c1330362 0x266a052c0a5115e)) (q (w 0xab40e1877f036e 0x9fc22184450026 0x8b2009c1cf00a2 0x2d440e181b701ee) (w 0x4fc01b864b0026 0xb1c3bf4013815a 0x3441f9833f037a 0x3f406680e3013a))) (q (q (w 0x75c2e580570bfa 0x144058801280a3 0x69c0d580ad006e 0x12740de4013814a) (w 0x4e056801310d6 0x19a012c02503d5 0x44051805d0026 0x4605c850100e2)) (q (w 0x1d644e1814b0f11 0x1ddc20d8279082e 0x127c3f787588027 0x4845e5841b0832) (w 0x20aa028c123023a 0xcf43ac405d87ca 0x1a8405b807900cf 0xdc38f82bb0732)))) (q (q (q (w 0x48c28085031796 0x12a2051c121023a 0x29620d841907f2 0x48456680110e69) (w 0x2b60518373030a 0x27ec39a88bf0bb1 0x4c1428309057e 0x106c20c84a9063e)) (q (w 0x172c3ac8b830356 0x4e0fb87fb03ae 0xc2413f82bd0171 0x85410682bf08f2) (w 0x106c13d8279082e 0x3160348759063e 0x98406280ad0eed 0x1fec009878500d2))) (q (q (w 0x28c0f181f708ca 0x48c090811d0dee 0x10642548b83014a 0x1c7c1b9833d0836) (w 0x176411d8c328027 0x2e940a98735037e 0x6d43c48bc708f2 0x4c028849d00d2)) (q (w 0x1bdc05184170e3e 0x106c0918121023a 0xcf43ac8b830356 0x2b600087348027) (w 0x11e44e181530006 0x9c20d8279082e 0x6fc05640038e3e 0xc3c48401097a)))))) (q (w 0x14413081e308ca 0x1424013871f1796 0x29419e80130ed2 0x28c090811d0246) (w 0x7 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1761467),(1,2064613),(2,129208052736139),(3,1053955574985515066),(4,1026919682631073927),(5,8634062628074497925234),(6,8412526041763293757582),(7,1026919682631073939),(8,1040449174217523315),(10,1135035756072116315),(12,68312389427989571186147442),(13,7674408534649340387357),(14,139103657762927),(15,7382466608),(16,114363102060679),(18,4746655843864845667421247285592175),(19,1761394),(21,6936818041062712983666),(22,126457662529560),(23,82209907568657337927475207),(24,14362820694),(25,11843327641718031310870),(26,12618117929805699014681),(27,1753174),(28,495454789460115498),(30,1067481220227915946),(31,9335110972568623497331),(32,1053970420540760265),(34,113809789468807),(35,139104932790350),(36,9298280538114254045387),(37,129208119845037),(38,481935743771099215),(39,136351924568121),(40,15436914799),(41,129205167079578),(43,3407982),(44,1116995523670302840),(45,1139539913643360432),(46,16980418779),(47,16643899452),(49,7382466616),(50,103367400792108542871592982),(51,1876046),(52,1892466),(53,76473192207308664451236047),(55,1139513521673158771),(56,9335092950471250641011),(58,4612095886679368613917),(59,76473229087284913275257012),(60,463919145969901590),(61,1053962173397459034),(62,1139547060603060397),(63,16979959863),(64,1139513521807401075),(65,927843785202319416),(66,3506286),(68,5111746645881710381864056414691415),(69,6511232900977114180979526705012758),(70,2028471242300489109506482273075206),(72,544999333566054455),(73,93702598165047054264844328),(74,936862533759131790),(75,68726859194416),(77,103366643761299),(78,856725237389638826925274611738),(80,1932092074401251350),(81,2040037),(83,126034796605192810220724249),(84,33801217365467661710474280628176738968272367878178),(85,6368961373795883989433495803322417),(86,15369691194),(87,139102919475354),(89,3383406),(92,174),(94,1139531665427103925),(95,70730646877534465519370282),(97,6774904233079321851655148395945998),(99,680104020631019570),(100,102816485367922),(101,569518308771690516036635451434),(103,71032878422560698197737647),(108,1117005962520502327),(110,2039922),(116,12654984380961251581974),(117,284752808613717738307371589657),(118,9335174026812167127118),(119,70730204065604703808323639),(120,1058466323049701515),(121,139104664068210),(122,4612203964823887077398),(128,9335174026262544769126),(129,540488034068668439),(130,203417369329699),(132,139103993143472),(134,124804368777350),(136,14905419600110310195234),(137,15772278989),(138,95117554827398),(141,1630431715351429187),(143,76473302833720013427794067),(148,842271545871089778),(149,846779544618819726),(150,70730646787462470421659686),(151,60477166510105),(154,126457730261131),(155,126455112851590),(159,15705333875),(161,15235440754),(163,116010557792371),(166,21475295280),(167,1135035764528881872),(168,54),(172,1026919683100909743),(173,1855597403806826521),(176,1121522765751066831),(177,98968060182643),(178,129207784399021),(182,37783396492984790827851801),(183,1693419987324829752),(184,70730646913613845308473515),(185,136905037275306),(186,1053944578930204810),(188,1693419988130267192),(189,14161436786),(190,1711436585663037500),(194,136354878636147),(197,4464634543873532026905),(199,21475328056),(202,9335079442423026966732),(203,13892706439),(204,15436898419),(205,175929981108279),(220,1058470170803470504),(222,138552290164797),(225,495426749027729430),(227,139104060350578),(230,71031734548770148404281482),(234,16711753904),(235,3539054),(236,31738066224962816346259490),(240,1139547059865100403),(241,3440750),(242,175930249535544),(243,129205166981262),(251,3473518),(258,1117022465396703432),(259,139104060244156),(260,1139540462795399282),(261,84629271881429188815798289),(262,579422437386274564424498511987),(263,32040223802813787805122570),(264,2744430),(265,921139219441970303187357696050),(268,9150639005135377096731),(272,247724370334785558),(274,1445724207648178236),(276,68915708536074926610923634),(286,842269347921617011),(287,9003029042994028437618),(291,21475328048),(292,6369290704535133238451958136061979),(293,2515266397298923014271456770277404),(297,517972787932479526),(298,579425459774628592790428836040),(301,226503355203613),(306,9187523505329626611827),(311,96218609991815),(315,932341891634372743),(321,15436570797),(323,8670987648019868377226),(324,122407429003680743806222365),(325,7382433840),(326,13872496542762007986201),(328,1441254696841199672),(329,36574286205931623916429337),(331,12684476472),(333,4243246565901516333082),(334,1441220608355950647),(337,16912957501),(338,1117019165250486383),(356,4243246583495850123290),(358,1044960472708358344),(359,136903157735593),(360,579422134970316159343226077299),(361,128656685785142),(364,626468390119487666072776704115),(366,139103993135292),(367,75264118800225698043257032),(368,175925820325917),(370,109412029908202684592807978),(372,1639378441399263276),(375,129758144512187),(377,139103053611036),(378,842266599142604915),(379,128658297176175),(380,71032730817083462227730600),(381,113254932652091),(383,1117021364273741935),(384,1855597403806818329),(386,119852807692343),(388,12322920481182758551622),(389,12322920481182758551566),(391,12322920480632667160590),(393,1139539913844580521),(395,1135035762783256687),(404,125358554357967),(409,8634112174271025766570),(410,9335110971469111967950),(416,1540279456911474758),(418,1932092624492707862),(424,9298217461878128738458),(426,13892706443),(428,1414224295198343194),(437,127005338452103),(439,13892976810),(442,1540279456911474710),(447,1558295504352788506),(477,563010430520672298),(484,1035924683063902376),(503,27808651491857247890653213),(505,66527835906096),(515,15705358563),(551,1621361843598065704),(558,76171477274750966398550184),(562,3449203),(580,13960339658),(588,188022327369750),(614,15235178663),(625,10884029392041627942946),(632,13892796566),(661,188030850195478),(678,11812552846),(682,14351864145614343323654),(684,14315123789751604543522),(685,14942159955973048975366),(687,15089887040847405711394),(692,3547451),(694,3481873),(696,3449113),(708,11409866894),(716,8633913992795529773222),(728,3547447),(730,3416379),(732,1695887),(733,14020088512500852293692),(735,1035908187906162790),(741,3547457),(753,136905037242576),(766,3416411),(769,3514715),(772,114363102445743),(779,1049465168827113642),(786,3416427),(795,76171477274750968546287816),(805,2031673),(809,24846642980786600741089406530492738447876611489798),(813,1026919683100868776),(826,1058448728514699406),(840,80273610948632),(874,837768498281513018),(876,927821796849270862),(881,70730204160208885702017159),(887,76473708711639128087331016),(898,120410684416142),(919,1117010367815032890),(969,1450153),(982,8634058125027780444298),(985,12323366354038542647366),(986,3449209),(988,12765664862997775466522),(991,3383611),(1000,1058448728514674830),(1004,1396182408629731366),(1005,2040035),(1012,2629947),(1013,139103993397456),(1016,139103993348298),(1022,3514703),(1029,1026942225773895887),(1030,1139536064883073231),(1034,12618090910408166268950),(1035,136905037054153),(1041,3383607),(1045,16980418780),(1046,3449175),(1047,3383639),(1055,3416445),(1062,120409073827982),(1066,102816082477195),(1073,16911933499),(1074,126456320278589),(1086,8634058125027579388042),(1087,8634058125027579117706),(1088,3383667),(1090,8634062630277010899082),(1098,7651246166),(1099,102816753819802),(1107,3416435),(1111,14362534027),(1115,13651153631026661179442),(1116,1139532216457994416),(1117,8633913992245169733770),(1119,16643465271),(1122,102816485294234),(1123,120960977617083),(1128,129207784136843),(1133,139103993348266),(1135,96216797241383),(1142,13651108582383788974135),(1150,3481963),(1153,103915594293390),(1154,96218677321870),(1157,80273879416966),(1158,11585073225236054728730),(1159,1139539913912123604),(1171,14765719759),(1173,986402131404865678),(1177,3449191),(1179,114363102478511),(1183,103916332548273),(1185,136904500256972),(1189,125359158419656),(1200,15302557905),(1212,932341891634348167),(1222,1058449279075868826),(1226,8634067138824709456076),(1227,175930249510941),(1228,544999332492312632),(1229,120409141239986),(1237,139104597278925),(1243,3514711),(1250,139103993299125),(1254,119859250946183),(1257,76473745632148873740386504),(1271,792729753094414482),(1275,138553297944777),(1288,1414215499172503594),(1298,129207784661197),(1299,13318999609771288756258),(1305,139103993274569),(1320,1058470171944280203),(1321,1139547609687875765),(1322,8412701700842472407194),(1329,96218878656654),(1333,1035924132972314758),(1337,13893189774),(1341,1022601344229814078840305811543),(1344,120960977551507),(1352,139102986346675),(1354,4612231017210124402744),(1357,896312544523829383),(1359,13356040359),(1367,138551150141612),(1384,11437499272096421175334),(1388,1135035762850996366),(1399,842269349062525062),(1406,1135035764528513196),(1413,842269349196808334),(1425,71032730812578761746538634),(1426,1058470170803527855),(1440,96768768688143),(1441,1139547610761617589),(1442,125359091286228),(1443,139104597401788),(1444,12765628834750780792858),(1445,1058466322915647630),(1449,9150242661980829327447),(1453,1135044010999939241),(1454,6936818041062713122950),(1455,128656685785112),(1463,108203104102101054196080678),(1464,8670996655768945770638),(1471,4746653365566915461945481910894726),(1490,1062978719843836079),(1495,1035947225669820618),(1499,11437499272096421175318),(1500,1139513522210095258),(1501,98967590600728),(1503,846779546028318867),(1504,981897973699403803),(1508,70729023428980979902242951),(1510,94911671576630870917136428),(1511,981886981737521210),(1514,1135035764528619696),(1522,1026919682966642856),(1526,113811198754843),(1533,1035947767908229147),(1534,1035945570160394329),(1536,1135035764393869423),(1537,1135033563760001135),(1538,1053968769125048378),(1539,128658296397852),(1540,1053968771272532058),(1550,1035941176476033082),(1551,127557308899497),(1553,128656685785191),(1567,9298212976972413665452),(1581,11585253399457786454071),(1585,927808049665204302)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2457737 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x1da45a480d70159 0x13402b83390bfa 0xf4c13a82f3093a 0xc02e87771056) (w 0x1cd2009c0670f12 0xafc0a983ef05de 0x48c00981b908f2 0x9d4179811d082e)) (q (w 0x106c20e853d0466 0x1743bb882b07a6 0x66c3c840138006 0x107429e82330146) (w 0x75c2e5871f0836 0x4c03480510006 0x4e05080848007 0x2e2026c0990181))) (q (q (w 0xcb41c880518c12 0x174010804c80bb 0xc4b0404d865a 0x19e001894280bb) (w 0x22007c003001d 0xc4e940098006 0x286001890e8133 0x196a051c00314a9)) (q (w 0xc5a240a58006 0x306001880a815b 0x1bba062c0030651 0xc11440d18006) (w 0x35e001894a81a7 0xfa006c0030019 0xc5f2403f8006 0x39e00180ec81cb)))) (q (q (q (w 0xb7a076c0030329 0xc16640f78006 0x41e001815881f7 0x1da085c00316e1) (w 0xc02d40778006 0x1ae001806a80b7 0xda001c0031019 0x14243a14117804e)) (q (w 0x54c5a0830e823b 0x99c04280390ffa 0x48624e826d04d2 0x11fc1f985e30e9d) (w 0x1894184811b063e 0x99c04280570ffa 0x6ac24e845f04d2 0x46e3a080b90242))) (q (q (w 0x1d3c3a185270111 0x1fc03840898a02 0x117c28480890ea2 0x1c605c80690236) (w 0x1264044c0b70d31 0x6fc2608643136e 0x1cac034826b04da 0x16a038c11d00e2)) (q (w 0x5340cd81ab0466 0x9b4476405b8402 0x172c02d411b84d6 0x9ac13383410bf2) (w 0x14243a185010e9e 0x1a62038c0710e96 0x14043a78071073a 0x1a62038c5090e86))))) (q (q (q (q (w 0x1d0c038875102da 0x9ac28085090e9e 0x20bc180407180d2 0x1d3c1968699006a) (w 0x4763a1826701ba 0x1d0c13582670025 0x4e0388749093e 0x4a090c2110611)) (q (w 0x1d0c08e87410112 0xb5449b4013804e 0x4765f6837e8113 0x2c43a080890e8a) (w 0x180c02b8bb7093e 0x191432188a70b62 0x1d2413582690236 0x1f42044c0710026))) (q (q (w 0x2c8c0398609153e 0x12bc0d983af000a 0x4c0cc8ba5007a 0x224395816900e2) (w 0x1d0424f828a80e7 0x6ac039874505aa 0x2c945d2803d095e 0x1d24044872b02d2)) (q (w 0xf603880130332 0x33c3a0849f0241 0x9a41338ba5094a 0x1ce18f81990e92) (w 0x28c23e80cd06b1 0x9a408e408985aa 0x2243a240a384d6 0x2c43a0832b0146)))) (q (q (q (w 0x180c02b8bb7093e 0x190c45385b10ad2 0x1cac0df811b0c8a 0x4c0cc803d00e6) (w 0x4e37e80710e92 0x4e00981ff0d31 0x10c40f685030a55 0x8043a781e31266)) (q (w 0x1c43a4826d04ce 0x75c2e5882d029a 0x10ac22284ab0356 0x11fc13381e31266) (w 0x9b40fb88fd08d2 0x1d24009874b0936 0xf2a009c26900e2 0x78a01ec3e502f6))) (q (q (w 0x28cc05640719266 0xff2039c27307ca 0x4c38a406b80d6 0x22654881628027) (w 0x19d458588c50019 0xcd44e240a382d2 0x4a4029407780ee 0x4c0178652819f)) (q (w 0xce01982e0805f 0x155208dc0130ab5 0x4c144411d8026 0x48657780b88027) (w 0x1662015c02b0171 0x73405141239792 0x9601282f6824b 0x3841aa82d71255)))))) (q (q (q (q (q (w 0x46608c813681c3 0x2dba098c9030171 0x5a405c407180e2 0x1b603680b88267) (w 0x70c04284b70689 0x51610180b70316 0x87a0a5c3e51389 0x22ea021c21d0086)) (q (w 0x12f208cc1750232 0x237c11141558846 0x1fa40cd41598fb2 0x68c05c415d921a) (w 0x59e11e80b882c7 0x308a0b4c27f0069 0x5ae20f801d124e 0x2e20b6cb0b0171))) (q (q (w 0x34c05c415f82be 0x5de11d812e81a7 0x2a520bdc98d0171 0x3a440a41838476) (w 0x61e0d5814c81d3 0x2e20c4c2910171 0xb3c05c40a38146 0x1e605b80788317)) (q (w 0x2e20c6ca630171 0x96405541938792 0x1e6c24d87a08157 0x25c05581e4832b) (w 0x15c2da80b30b82 0x67e27180928157 0x5720d0c23902b9 0x20bc01a41a38476)))) (q (q (q (w 0x55e0ab821c834b 0x22e031808b031d 0x56205fc0cb017d 0xe2065c8230f7e) (w 0x84c10b846b05d2 0x8dc2af86350c9a 0xe60f18465046a 0xe40a0813b00e1)) (q (w 0x50620080630516 0xb7449f807d04a1 0x63a039c0730296 0x69c05c407d844a) (w 0x316062831a82b3 0x122c3f582b10409 0x2b6431b8a72834f 0x104c0be41a9865a))) (q (q (w 0x71c056417d882a 0xae4068401d803a 0x71c00e805d0142 0x2ac3d1401d8916) (w 0x318c3b040a18f0e 0x5160a2869681a3 0x6c618e8a9b14d5 0x3440b784250069)) (q (w 0xa943ad869b01b2 0x1600280b881a3 0x1354568815502f1 0x115c0a740d9837e) (w 0xcb40b080f707fa 0x1cbc0a2873c82ab 0x67405c40318062 0x5e648280b8828b))))) (q (q (q (q (w 0x2e20cec87d0171 0x2d7405c41b393de 0x48e09180b8836b 0x2e20dccbbf0171) (w 0x215405c41c394a2 0x72630b80b8838f 0x2e2006c00d0171 0x9dc05c41cb84de)) (q (w 0x41e08380b8839b 0x2e2092c1250171 0xccc05c404b8096 0x7461a880b8839f) (w 0x2e20e9c9790171 0x16405c40818102 0x25604a80b880b3 0x2e2012c0250171))) (q (q (w 0x166405c41db86d6 0x77e60f80b883bb 0x2e208cc1190171 0x6c405c41e98626) (w 0x2e606580b88363 0x32e05880cd09e1 0x14205ccbb70172 0x32c0ae41a7834e)) (q (w 0x80436488630066 0x6c40a98a108197 0x16a085c2d50216 0x69a0d8c0b30b82) (w 0x1cc03b41a7865a 0x6c400e81a70332 0x1ce0bf820e803b 0x7410082a300c5)))) (q (q (q (w 0xd42dd811682ff 0x20fc34b82a3179e 0x5342e085c3105e 0x2d2c04a827f0356) (w 0x307419685b900a2 0x1ca0a6c2010e7e 0x1f404880a7027a 0x13545688043043a)) (q (w 0x1efc4118201037e 0x170c41f817d0b82 0x5a401b40738336 0x1aac196802700a2) (w 0x1a7a048cc030196 0xd40a9868f00ea 0x9c54f80370b12 0x2fea03ac27f0b72))) (q (q (w 0x1e4c03a81a301b2 0x42c0288095057e 0x80419685b914e6 0x220441787bf1046) (w 0x66c2e287b50b82 0x364068811680eb 0x6b40ec40a7893e 0x82c26f808f005e)) (q (w 0xa04181830703e2 0x2dc146816f06ea 0x9c44a8bfd006a 0x1b04351868700e6) (w 0x117c05386e50eb6 0x220441788230402 0x17142b887b50b82 0x20fc0be85c70ada))))))) (q (q (q (q (q (q (w 0x24403a819b0b86 0xa8c0cd85c1105e 0x7600e817f029a 0x1b1c152823900bd) (w 0xbe00e873d034e 0x1b1a039c23b00bd 0x2d2c15f877f0036 0xa9419685b90912)) (q (w 0x1cf401787a900e6 0x103c25e401b803a 0x7fc34b401d882a 0x1efc62d84f0805f) (w 0x79407a85c10162 0xbe40ea40738476 0x1d6196818b01ee 0x11601089cd0089))) (q (q (w 0x27dc02285030541 0xcb40cc807500a2 0x44c033892701ce 0x6c06e801b05fa) (w 0x8cc2778b4680eb 0x8743c980e5011f 0x236c04c81530212 0x205a048ca250916)) (q (w 0x1fc404c82bf0f66 0x91a053ca250916 0x6ac3c980e5011e 0x2643df81090b82) (w 0x289424588db0122 0x7fc05b80f4811f 0x24604880768133 0x4ba053c0a700ed)))) (q (q (q (w 0x36634b80d18546 0x140c01b8285014e 0x66403a87370e5a 0x29e00d80850ffa) (w 0x2ac068c0d10d55 0x29c0df801d0122 0x75c0f1856908ca 0x66403a801b08be)) (q (w 0x1de04780768123 0x140c01b80990059 0x30740df80771806 0x66403a801b0122) (w 0x67a00dc01b01ba 0x8dc11a813b01fe 0x16c4031828b15a2 0x78c232801d03ae))) (q (q (w 0x2dc34d4075837e 0x1de10086b70066 0x13c434780cd0341 0x2f32047c0b1016e) (w 0x163c2cd8093021e 0x3fc00b80870236 0x1efc5688bb70086 0x66c0ae85c11046)) (q (w 0x1cc43978a7a802f 0x52c01f83d30006 0x1b542e08037138a 0x1fc0f4805b0a12) (w 0x1cba001c73d0036 0xa8c39f8a950a12 0x6c39e804f0006 0x2eec01f89c48007))))) (q (q (q (q (w 0x208c5db80b7011e 0xdc325805b0b82 0xfe03f81e90a12 0xfc1518201002d) (w 0x6fc00d841f08be 0x40c35440178006 0x5c363841f0066 0xe45f801b0006)) (q (w 0xe00180690035 0xe00185010035 0x17040cd82490535 0xc0eb85690166) (w 0x22fc03a4017837e 0x2dc074401b883e 0x3b44ca403383fe 0x2d2201fc3e503c2))) (q (q (w 0xc2c06a83230026 0x1cb401f82cb0e62 0x5d42a6836f00c2 0xc405a811d0076) (w 0x92c2ac81110d2e 0x7040dd867f035e 0x77409381ef03e6 0x1ff430181ab0302)) (q (w 0x2141f980630b62 0x1b4c03f852703ae 0x1cf400187390e66 0x6940ad4013809e) (w 0x1a5c397803704fe 0x1c196850900a2 0xc39e8013180a 0x49c0d581dc800f)))) (q (q (q (w 0xc3ec83f30027 0x100405481408063 0xc43d086f10f36 0x1fc2938017046e) (w 0x189449981d70b62 0x78c232801d00ae 0x6c0018007037e 0x208c05c4031800e)) (q (w 0xee2dc8201037e 0x127417d8bc102b9 0x96c603405b81de 0x65417b82010076) (w 0x17040c340878006 0xcb42dc803b012a 0xc02d403b8402 0x2dc045405b8402))) (q (q (w 0x2f424e82330d4a 0xdc012827300ee 0xf940f0803f05b2 0x1fc100803b00b6) (w 0x1c0188003027e 0x9fc1cc80ea804b 0x14403586a9006e 0xbfc19685090c96)) (q (w 0xc0188087004a 0x12941044007800e 0x73c54f8051018a 0x5c42a681790b12) (w 0x1a403f80030b72 0xd434b4025804e 0x1cf439b872d050a 0x2144db8027006e)))))) (q (q (q (q (q (w 0x1c034802505ee 0xd434740318006 0xb840418865050a 0x9c01b82010336) (w 0x2144db80b30b82 0x1c034802505ee 0xb82013c0310006 0xc401386c7117e)) (q (w 0x9417b80b30b82 0x1e001800700d2 0x7bc09c81bb0495 0x7740918127026e) (w 0x18c14581ab0302 0x1b4c03f85270006 0x960eb85b10e66 0x4e41538a27089d))) (q (q (w 0x49c09b812d16de 0x9040d581dd0246 0x1fc031828b048a 0x1ce439986d30a1a) (w 0x3740f189330e6e 0x2a2013c0070006 0x4c145403182ae 0x16c403f800315a2)) (q (w 0xe4018401383ae 0x24cc0eb85690802 0x6fc00e80570c4a 0xc60fe81e308ca) (w 0x1c28685270d46 0x9201ac01303fe 0x4c012c02f004e 0x9e0ff86a48027)))) (q (q (q (w 0x1b94129837d03e9 0x9c01a80ff020a 0x75c2d88503006e 0x6fc00981e308ca) (w 0x4e0018007004a 0x302401b80330d49 0x5ac1cc8161074e 0x40460282f70936)) (q (w 0x37400380030026 0x1e0038501000e 0x4e13880fb1355 0x9637a80310f39) (w 0x6ac0a98b5b0325 0x9601280970776 0x79403a86f50281 0x15c31280b30b82))) (q (q (w 0x78c23281bf003a 0x8040394025804a 0x30140038c01032a 0x66a013c00305ee) (w 0x1c06c402f8546 0x9628680248063 0x1c00b823b01a1 0xc40df80a1004a)) (q (w 0x46200bc003000e 0x12240e7804500aa 0x1c01381550b72 0xc00b82f7065a) (w 0x9600380d0802f 0xa740bb80dd0d51 0x2cc2e08017004a 0x16e40d440258062))))) (q (q (q (q (w 0xc01282f7000e 0x1cf200bc01701ba 0x1c05985c1005e 0x9400d8068804b) (w 0x6e00b8501002e 0x232012c509002d 0x22dc03e82eb0736 0x86426a85bb0306)) (q (w 0x874021801d01fe 0x220441f8ad1121a 0x170c05d88230f7e 0xc0f280f50b82) (w 0x266200ec23b037e 0x142426a82a30e5e 0x1c39f873d009e 0x32c3d44027802e))) (q (q (w 0x6c0038003062e 0x192c00e4003804e 0x9c0018025006e 0x5c280801700d2) (w 0x2dfc43f400382a2 0x1a7c03286a2800f 0xf0c04440178d36 0x47a00dc00305ea)) (q (w 0xc00d809b013e 0x59c0a388848037 0x7600188c50462 0xa012c1c50005) (w 0x4cc00140278192 0xc60948002805f 0xa019c0e30005 0x36c001403581be)))) (q (q (q (w 0xee11580028073 0xa01fc22f0005 0x8c40014043845a 0x13e0af8002808b) (w 0xa02ac24f0005 0x294c0014057844e 0x18e426800280b7 0xa032c1670005)) (q (w 0x79c001406b850e 0x1d60b6800280e7 0xa03bcb430005 0x6d4001407d912e) (w 0x20e078800280ff 0xa043cbb90005 0x71c00140898372 0x2360c480028117))) (q (q (w 0xa047c0d30005 0x14c001409182f6 0x24e463800280a7 0xa04ac1650005) (w 0xbd400140978256 0x26e4cd80028133 0xa00cc0190005 0x494001406f80de)) (q (w 0x29e06780028143 0xa054c1350005 0x20400140ab83a2 0x2ce46280028103) (w 0xa02cc0590005 0xa0c00140b58242 0xae01580028173 0xa000c0010005)))))))) (q (q (q (q (q (q (w 0x28c00140118022 0x28e0bc800c8007 0x77a05dc7930399 0x28c1e881c90622) (w 0x11404f8107001e 0x2e404c801d0166 0x2a04178820c8147 0x1e4c22c88b90956)) (q (w 0x3742818087001e 0x1b8c0e940b38086 0xb9438b40bd832e 0x1aa062c7210e36) (w 0x19403540c991a2 0x10a032c1990192 0x15404440cb836e 0x40c2400f801e))) (q (q (w 0x29c036800280ab 0x2ec0064089800a 0x13400c80270062 0x16e407084f100ea) (w 0x1502006c089080e 0x122412a82e305e2 0x662dc87ad0002 0x1eb400c84a5040d)) (q (w 0x42dc8007017a 0x67401480068033 0x16e405484f10006 0x19404440078002) (w 0x2fc3bd4029800e 0x1dc1e9847f0592 0x882018c2f700b6 0x50c0e14065816e)))) (q (q (q (w 0x64405540778106 0x1dc053802302c6 0xc0298091007a 0x30fc0564003805e) (w 0x5240ac402380ba 0x1c8a01ecafd08ba 0x8cc065405d818a 0x148428f801280ef)) (q (w 0x1040a7401380ce 0x1245d7404184aa 0x1061968041124e 0x18c045806d0d21) (w 0x63a024c0b1016e 0x7c40db809b0466 0x172c2d8864b0092 0xdc0a8800b03ae))) (q (q (w 0xc00682f70002 0x142001c03300aa 0x2e2dc80a1065a 0x73c02b80190351) (w 0x16e405480070016 0x194016400d8006 0x133401d8233003e 0x1b40d58073024e)) (q (w 0x1ac01c810d0366 0xbc00281510112 0xc02a8001006e 0x1b40e54003801a) (w 0x17a00fc02b011e 0x8cc001800d05ee 0x16fa00fc055003e 0x1b643488b5300f2))))) (q (q (q (q (w 0x3cc11f853e8057 0x9c14581ab007a 0xac03681cb0012 0x401b805f0466) (w 0xe401a82f7080e 0x7c32581510172 0xe02a800d0006 0x14c048801b155d)) (q (w 0x5cc06e8029012a 0xbc00187db08fa 0xcc00580c8801b 0xc00287db001a) (w 0x95c03e8264800b 0x14401082b100fe 0x24c05780c101ae 0x13c406e804d00ea))) (q (q (w 0x1e00185b9000e 0x2e00088af0115 0x51457e85210045 0x27c382834b0166) (w 0x2e406e80a305a2 0x2c44280030002 0x31a005c007000a 0x5c0ff812f00ee)) (q (w 0x17403680fd0162 0xdc04c8153016a 0x7dc47e8085136e 0x1c17b80010016) (w 0x4bc00b400d800a 0x3f404b80b10466 0x6e17b8085136e 0x62c0078025010d)))) (q (q (q (w 0x4c02380c3063e 0xbdc00180850ffa 0x3e0008005000e 0x1a8c35281ed00e1) (w 0x4bc0c78445002e 0x10c0a2823317aa 0x172c04289b7008a 0x2d6a009c2f703ae)) (q (w 0x4c01280a5020e 0x54400d8061001e 0x1c0008037001a 0x2e400280dd0016) (w 0x4bc34d40078006 0x64020400b837a 0xd400081cf00ae 0x1c00180050066))) (q (q (w 0x1ee41638014801b 0xc144cb400f8592 0x2c00787810d76 0x75c2e580850c06) (w 0xb24182808c8017 0x16c01883d302a6 0x3e448581cb0012 0xdc04e800b0102)) (q (w 0x180c01c8035019a 0xbdc0eb85cb010a 0x140038033001a 0xa002c0010006) (w 0x1404001c00501ba 0x16e4098803e800b 0x13c0ed8114800f 0x2601c80350006)))))) (q (q (w 0x2e000804b0021 0x363258297007d 0x1ec26a829316bd 0x7400682d3062e) (w 0x1c03780370016 0x44027818d00b2 0x4400480050002 0xc03480010006)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1.H2 := by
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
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
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1963 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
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
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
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
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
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
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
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
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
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
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2457737 := ⟨⟨⟨⟨⟨(R u1 Z8 1),(R u32 Z1401 32),Z2499,Z3738⟩,⟨(R Z378 u16 16),Z1751,Z2761,(R Z3906 u72 72)⟩,⟨(R u18 (R u1 Z836 1) 18),Z1963,(R u127 (R u123 Z3049 123) 127),(R Z4023 u23 23)⟩,⟨(R u18 Z1087 18),(R Z2193 u59 59),Z3489,Z4132⟩⟩,⟨⟨(R u65 Z125 65),(R (R Z1471 u31 31) u61 61),Z2597,Z3800⟩,⟨Z455,(R Z1796 u97 97),(R u120 Z2897 120),(R Z3933 u76 76)⟩,⟨(R u82 Z912 82),Z2015,(R u123 Z3105 123),(R Z4044 u91 91)⟩,⟨Z1167,Z2243,Z3553,Z4160⟩⟩,⟨⟨(R u1 Z206 1),(R u32 Z1512 32),(R u123 Z2640 123),Z3839⟩,⟨(R (R Z562 u76 76) u91 91),Z1854,(R (R Z2938 u59 59) u61 61),(R Z3955 u78 78)⟩,⟨(R u18 Z983 18),Z2086,(R (R Z3227 u125 125) u128 128),Z4079⟩,⟨Z1251,Z2309,Z3614,Z1251⟩⟩,⟨⟨Z300,(R u32 (R (R Z1630 u16 16) u31 31) 32),Z2701,Z3874⟩,⟨(R u79 Z659 79),(R Z1901 u97 97),Z2990,Z3998⟩,⟨Z1052,(R u98 Z2145 98),Z3331,Z4112⟩,⟨(R u82 Z1329 82),(R u112 Z2356 112),Z3683,(R u82 Z1329 82)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u32 Z1413 32),(R Z2538 u97 97),Z3763⟩,⟨(R u1 Z421 1),Z1765,(R Z2779 u56 56),(R Z3915 u72 72)⟩,⟨(R u82 (R u65 Z862 65) 82),Z1979,(R u127 (R u123 Z3061 123) 127),(R Z4028 u23 23)⟩,⟨Z1100,Z2198,Z3496,Z4144⟩⟩,⟨⟨(R u65 Z129 65),Z1490,Z2604,Z3806⟩,⟨Z472,(R u34 Z1813 34),(R (R u120 (R Z2906 u119 119) 120) u128 128),(R Z3938 u76 76)⟩,⟨Z926,(R u112 Z2042 112),Z3195,(R Z4049 u91 91)⟩,⟨(R (R Z1181 u95 95) u119 119),(R u112 Z2261 112),Z3574,Z4167⟩⟩,⟨⟨(R u65 Z226 65),(R u32 Z1516 32),Z2656,Z3847⟩,⟨(R Z588 u16 16),Z1867,Z2948,(R Z3960 u78 78)⟩,⟨(R u82 Z1000 82),Z2096,(R u63 Z3235 63),Z4091⟩,⟨Z1271,(R Z2324 u111 111),Z3618,Z1271⟩⟩,⟨⟨(R u79 Z341 79),(R u34 (R u1 Z1666 1) 34),(R Z2721 u61 61),Z3879⟩,⟨(R Z669 u78 78),(R u34 Z1911 34),Z2998,Z4007⟩,⟨Z1064,(R u98 Z2154 98),Z3339,Z4117⟩,⟨Z1337,Z2363,Z3697,Z1337⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R Z1443 u76 76) u91 91) u96 96),(R u34 (R u18 Z2557 18) 34),Z3784⟩,⟨(R u65 Z434 65),Z1781,Z2787,(R Z3921 u76 76)⟩,⟨(R u18 (R Z900 u2 2) 18),Z1988,Z3085,(R Z4033 u23 23)⟩,⟨(R u82 Z1113 82),Z2211,Z3510,Z4150⟩⟩,⟨⟨Z147,(R (R Z1499 u95 95) u125 125),(R Z2620 u59 59),Z3813⟩,⟨Z512,(R u98 Z1828 98),(R (R u120 Z2911 120) u128 128),(R (R Z3943 u23 23) u78 78)⟩,⟨Z950,(R u120 (R u112 Z2054 112) 120),(R Z3201 u61 61),Z4055⟩,⟨(R u120 Z1212 120),Z2277,Z3579,(R u120 Z1212 120)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1547 u78 78) u96 96),(R u120 Z2678 120),Z3858⟩,⟨Z625,Z1886,(R Z2963 u125 125),(R Z3984 u91 91)⟩,⟨Z1021,Z2109,(R u63 (R u32 Z3268 32) 63),Z4101⟩,⟨Z1288,(R (R Z2328 u111 111) u125 125),Z3633,Z1288⟩⟩,⟨⟨Z345,(R u98 Z1735 98),Z2732,Z3883⟩,⟨(R Z694 u16 16),(R u98 Z1937 98),Z3007,Z4013⟩,⟨Z1071,Z2166,Z3434,Z4122⟩,⟨(R (R Z1364 u31 31) u59 59),(R u63 Z2394 63),Z3718,(R (R Z1364 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1455,(R u98 (R u82 Z2583 82) 98),Z3791⟩,⟨(R u65 Z447 65),Z1791,Z2804,(R Z3926 u76 76)⟩,⟨(R u82 Z906 82),(R (R Z2008 u111 111) u119 119),(R Z3094 u59 59),(R Z4039 u91 91)⟩,⟨Z1126,Z2223,Z3521,Z4155⟩⟩,⟨⟨(R (R (R Z188 u66 66) u72 72) u76 76),(R u32 Z1503 32),(R u123 Z2629 123),Z3830⟩,⟨Z528,(R u98 Z1839 98),Z2932,(R Z3950 u78 78)⟩,⟨Z970,Z2076,Z3223,Z4060⟩,⟨Z1236,(R Z2299 u61 61),Z3595,Z1236⟩⟩,⟨⟨Z261,(R u32 Z1617 32),(R u120 Z2691 120),Z3864⟩,⟨(R Z639 u15 15),Z1894,Z2971,Z3994⟩,⟨Z1043,Z2117,Z3321,Z4107⟩,⟨(R u82 Z1316 82),Z2338,Z3654,(R u82 Z1316 82)⟩⟩,⟨⟨Z360,(R u98 Z1740 98),(R (R Z2748 u119 119) u125 125),(R (R Z3896 u72 72) u78 78)⟩,⟨(R u80 (R u79 Z752 79) 80),(R u98 Z1948 98),Z3015,(R (R Z4017 u23 23) u91 91)⟩,⟨(R u18 Z1077 18),Z2177,Z3452,Z4127⟩,⟨(R u32 Z1395 32),(R u112 (R u80 Z2476 80) 112),Z3724,(R u32 Z1395 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1404,Z2511,Z3739⟩,⟨(R Z379 u16 16),Z1752,Z2762,(R Z3907 u72 72)⟩,⟨(R u18 (R u1 Z838 1) 18),Z1964,(R u127 (R u123 Z3050 123) 127),(R Z4024 u23 23)⟩,⟨(R u18 Z1089 18),(R Z2194 u59 59),Z3491,Z4141⟩⟩,⟨⟨(R u65 Z126 65),(R (R Z1473 u31 31) u61 61),Z2598,Z3801⟩,⟨Z459,(R Z1798 u97 97),(R u120 Z2898 120),(R Z3934 u76 76)⟩,⟨(R u82 Z914 82),Z2018,Z3111,(R Z4045 u91 91)⟩,⟨(R (R Z1177 u95 95) u119 119),(R u112 Z2250 112),Z3560,Z4161⟩⟩,⟨⟨(R u1 Z211 1),(R u32 Z1513 32),(R Z2643 u119 119),Z3840⟩,⟨Z567,Z1855,(R u123 Z2940 123),(R Z3956 u78 78)⟩,⟨Z995,Z2089,(R Z3228 u125 125),Z4081⟩,⟨Z1260,Z2311,Z3615,Z1260⟩⟩,⟨⟨Z304,(R u32 (R (R Z1631 u16 16) u31 31) 32),Z2704,Z3875⟩,⟨(R u79 Z660 79),(R Z1903 u97 97),Z2991,Z4002⟩,⟨Z1053,(R u98 Z2148 98),Z3333,Z4113⟩,⟨(R u82 Z1331 82),(R u112 Z2357 112),Z3684,(R u82 Z1331 82)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1414,(R Z2539 u97 97),Z3765⟩,⟨(R u1 Z423 1),Z1777,(R u120 Z2781 120),(R Z3916 u72 72)⟩,⟨(R u82 (R u65 Z864 65) 82),Z1982,(R u123 (R Z3068 u91 91) 123),(R Z4029 u23 23)⟩,⟨(R u82 Z1103 82),(R u123 Z2199 123),Z3498,Z4147⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1495 u95 95) u125 125),(R Z2615 u59 59),Z3808⟩,⟨Z495,Z1824,(R (R u120 (R Z2907 u119 119) 120) u128 128),(R Z3939 u76 76)⟩,⟨Z937,(R u120 Z2043 120),(R Z3198 u61 61),Z4051⟩,⟨Z1182,(R u112 Z2266 112),Z3575,Z1182⟩⟩,⟨⟨(R u65 Z231 65),Z1525,Z2667,Z3848⟩,⟨(R Z590 u16 16),Z1868,(R u123 Z2952 123),(R Z3981 u23 23)⟩,⟨(R u82 Z1007 82),Z2097,(R u63 Z3244 63),Z4093⟩,⟨Z1280,(R (R Z2325 u111 111) u125 125),Z3619,Z1280⟩⟩,⟨⟨Z342,(R u34 (R u1 Z1668 1) 34),(R Z2722 u61 61),Z3880⟩,⟨Z678,(R u34 Z1922 34),Z3001,Z4008⟩,⟨Z1065,(R u98 Z2157 98),Z3341,Z4118⟩,⟨Z1343,(R u112 Z2367 112),Z3703,Z1343⟩⟩⟩,⟨⟨⟨Z88,(R (R (R Z1445 u76 76) u91 91) u96 96),(R u34 (R u18 Z2560 18) 34),Z3786⟩,⟨(R u65 Z440 65),Z1782,Z2788,(R (R Z3922 u23 23) u76 76)⟩,⟨(R u82 Z901 82),Z1991,Z3088,(R Z4034 u91 91)⟩,⟨(R u82 Z1114 82),(R u123 Z2212 123),Z3512,Z4151⟩⟩,⟨⟨Z158,Z1500,(R u123 Z2622 123),Z3816⟩,⟨Z515,(R u98 Z1829 98),Z2912,(R (R Z3944 u78 78) u91 91)⟩,⟨Z962,Z2064,Z3220,Z4057⟩,⟨(R u120 Z1215 120),Z2283,Z3589,(R u120 Z1215 120)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1549 u78 78) u96 96),(R u120 Z2679 120),Z3859⟩,⟨Z626,Z1887,Z2965,Z3985⟩,⟨Z1023,(R Z2112 u97 97),(R u63 (R u32 Z3271 32) 63),Z4103⟩,⟨(R u18 Z1297 18),Z2329,Z3637,(R u18 Z1297 18)⟩⟩,⟨⟨(R u79 Z346 79),(R u98 Z1736 98),Z2736,Z3884⟩,⟨(R Z695 u16 16),(R u98 Z1942 98),Z3010,Z4014⟩,⟨Z1072,Z2170,Z3439,Z4123⟩,⟨(R (R Z1366 u31 31) u59 59),(R u63 Z2396 63),Z3719,(R (R Z1366 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1464,(R u98 (R u82 Z2586 82) 98),Z3792⟩,⟨(R u65 Z449 65),(R Z1793 u97 97),(R u63 Z2817 63),(R Z3928 u76 76)⟩,⟨(R u82 Z907 82),(R (R Z2009 u111 111) u119 119),(R Z3096 u59 59),(R Z4040 u91 91)⟩,⟨Z1156,Z2231,Z3524,Z4156⟩⟩,⟨⟨Z194,(R u32 Z1504 32),Z2630,Z3833⟩,⟨Z532,(R u98 Z1841 98),(R (R Z2933 u59 59) u61 61),(R Z3951 u78 78)⟩,⟨(R u18 Z971 18),Z2077,(R (R Z3224 u125 125) u128 128),Z4062⟩,⟨Z1239,(R Z2300 u61 61),Z3596,Z1239⟩⟩,⟨⟨Z262,(R u32 (R (R Z1627 u16 16) u31 31) 32),(R u120 Z2692 120),Z3866⟩,⟨(R u79 Z656 79),Z1898,Z2972,Z3995⟩,⟨(R Z1044 u23 23),(R u34 Z2122 34),Z3325,Z4108⟩,⟨(R u82 Z1319 82),Z2339,Z3656,(R u82 Z1319 82)⟩⟩,⟨⟨(R Z374 u16 16),(R u98 Z1742 98),(R (R Z2750 u119 119) u125 125),(R (R Z3900 u23 23) u72 72)⟩,⟨(R u80 (R u79 Z755 79) 80),Z1955,Z3016,(R Z4018 u23 23)⟩,⟨(R u18 Z1081 18),Z2183,Z3456,Z4128⟩,⟨Z1397,(R u112 (R u80 Z2479 80) 112),Z3733,Z1397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u32 Z1406 32),Z2525,Z3741⟩,⟨Z406,Z1763,Z2773,(R Z3908 u72 72)⟩,⟨(R u18 (R u1 Z840 1) 18),Z1970,(R u127 (R u123 Z3055 123) 127),(R Z4026 u23 23)⟩,⟨(R u18 Z1094 18),(R Z2195 u59 59),Z3493,Z4142⟩⟩,⟨⟨(R u65 Z127 65),Z1478,Z2600,Z3803⟩,⟨Z460,Z1799,(R u120 Z2901 120),(R Z3935 u76 76)⟩,⟨(R u82 (R Z916 u66 66) 82),(R u112 Z2039 112),(R Z3123 u128 128),(R Z4047 u91 91)⟩,⟨(R (R Z1179 u95 95) u119 119),(R u112 Z2254 112),Z3564,Z4165⟩⟩,⟨⟨(R u1 Z213 1),(R u32 Z1514 32),Z2647,Z3841⟩,⟨Z574,Z1860,(R u123 Z2941 123),(R Z3958 u78 78)⟩,⟨(R u82 Z997 82),Z2091,(R Z3229 u128 128),Z4083⟩,⟨Z1267,Z2320,Z3616,Z1267⟩⟩,⟨⟨Z307,(R u32 (R Z1632 u16 16) 32),Z2707,Z3876⟩,⟨Z663,Z1905,Z2992,Z4005⟩,⟨Z1058,(R u98 Z2151 98),Z3335,Z4114⟩,⟨(R u82 Z1332 82),(R u112 Z2358 112),Z3686,(R u82 Z1332 82)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z1441 u76 76) u91 91) u96 96),Z2541,Z3769⟩,⟨(R u1 Z424 1),Z1778,(R u120 Z2782 120),(R Z3917 u72 72)⟩,⟨(R u82 (R u65 Z866 65) 82),Z1983,Z3071,(R Z4031 u23 23)⟩,⟨(R u82 Z1107 82),(R u123 Z2204 123),Z3500,Z4148⟩⟩,⟨⟨Z139,(R (R Z1496 u95 95) u125 125),(R Z2616 u59 59),Z3809⟩,⟨(R (R (R Z506 u66 66) u76 76) u78 78),(R u98 Z1826 98),(R (R u120 (R Z2909 u119 119) 120) u128 128),(R Z3941 u78 78)⟩,⟨(R Z940 u23 23),(R u120 (R u112 Z2045 112) 120),(R Z3199 u61 61),Z4053⟩,⟨(R u32 Z1196 32),(R Z2273 u76 76),Z3577,(R u32 Z1196 32)⟩⟩,⟨⟨(R u65 Z232 65),Z1533,(R Z2670 u56 56),Z3849⟩,⟨Z618,Z1880,(R u123 Z2953 123),(R Z3982 u23 23)⟩,⟨(R u82 Z1008 82),Z2102,(R u63 (R (R (R Z3247 u31 31) u59 59) u61 61) 63),Z4097⟩,⟨(R Z1282 u91 91),(R (R Z2326 u111 111) u125 125),Z3620,(R Z1282 u91 91)⟩⟩,⟨⟨(R u79 Z343 79),(R u34 (R u1 Z1669 1) 34),(R Z2724 u61 61),Z3881⟩,⟨Z680,(R u98 Z1932 98),Z3003,Z4011⟩,⟨Z1069,(R u98 Z2158 98),Z3395,Z4119⟩,⟨Z1349,(R u112 Z2369 112),Z3706,Z1349⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1447,(R u34 (R u18 Z2561 18) 34),Z3787⟩,⟨(R u65 Z443 65),Z1789,(R u120 Z2793 120),(R (R Z3923 u76 76) u91 91)⟩,⟨(R u82 Z902 82),Z1997,(R Z3092 u59 59),(R Z4036 u91 91)⟩,⟨(R u82 Z1115 82),(R u123 Z2216 123),Z3515,Z4152⟩⟩,⟨⟨Z159,(R u32 Z1501 32),Z2624,Z3817⟩,⟨Z520,(R u98 Z1836 98),Z2921,(R Z3945 u78 78)⟩,⟨(R Z964 u91 91),Z2065,Z3221,Z4058⟩,⟨(R (R Z1229 u72 72) u96 96),Z2294,Z3591,(R (R Z1229 u72 72) u96 96)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1550 u78 78) u96 96),(R u120 Z2680 120),Z3860⟩,⟨Z627,Z1892,Z2966,Z3986⟩,⟨Z1031,(R Z2114 u97 97),Z3317,Z4104⟩,⟨(R u18 Z1306 18),Z2335,Z3639,(R u18 Z1306 18)⟩⟩,⟨⟨(R Z349 u72 72),(R u98 Z1737 98),Z2745,Z3885⟩,⟨(R Z697 u16 16),(R u98 Z1943 98),Z3012,Z4015⟩,⟨Z1074,Z2171,Z3445,Z4125⟩,⟨(R (R Z1367 u31 31) u59 59),(R u63 Z2399 63),Z3721,(R (R Z1367 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z1469 u31 31) u61 61),(R u98 (R u82 Z2587 82) 98),Z3793⟩,⟨(R u65 Z450 65),(R Z1794 u97 97),(R u63 Z2820 63),(R Z3929 u76 76)⟩,⟨(R u82 Z909 82),(R (R Z2010 u111 111) u119 119),(R u123 Z3099 123),(R Z4042 u91 91)⟩,⟨Z1158,Z2233,Z3525,Z4157⟩⟩,⟨⟨(R u1 Z200 1),Z1506,(R u123 Z2634 123),Z3835⟩,⟨(R u79 Z551 79),Z1850,(R (R Z2934 u59 59) u61 61),(R Z3953 u78 78)⟩,⟨(R u18 Z974 18),Z2080,(R (R Z3225 u125 125) u128 128),Z4063⟩,⟨Z1247,(R Z2302 u61 61),Z3602,Z1247⟩⟩,⟨⟨(R (R (R Z294 u66 66) u72 72) u78 78),(R u32 (R Z1628 u31 31) 32),Z2697,Z3868⟩,⟨(R u79 Z657 79),(R Z1899 u97 97),Z2977,Z3996⟩,⟨(R Z1046 u23 23),(R u34 Z2125 34),Z3327,Z4109⟩,⟨(R u82 Z1323 82),Z2348,Z3658,(R u82 Z1323 82)⟩⟩,⟨⟨(R Z375 u16 16),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2752 u119 119) u125 125),(R (R Z3901 u72 72) u91 91)⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z1958,Z3017,(R Z4020 u23 23)⟩,⟨(R u18 Z1082 18),Z2185,Z3458,Z4130⟩,⟨(R u32 Z1399 32),(R (R u112 (R Z2482 u111 111) 112) u128 128),Z3735,(R u32 Z1399 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u32 Z1411 32),(R Z2537 u97 97),Z3756⟩,⟨(R u1 Z417 1),Z1764,(R Z2776 u56 56),(R Z3912 u72 72)⟩,⟨(R u82 (R u65 Z859 65) 82),Z1977,(R u127 (R u123 Z3056 123) 127),(R Z4027 u23 23)⟩,⟨(R u18 Z1095 18),(R Z2196 u59 59),Z3495,Z4143⟩⟩,⟨⟨(R u65 Z128 65),Z1481,Z2601,Z3805⟩,⟨Z471,(R u34 Z1802 34),(R u120 Z2904 120),(R Z3937 u76 76)⟩,⟨Z917,(R u120 Z2040 120),Z3177,(R Z4048 u91 91)⟩,⟨(R (R Z1180 u95 95) u119 119),(R u112 Z2255 112),Z3572,Z4166⟩⟩,⟨⟨(R u65 Z225 65),(R u32 Z1515 32),Z2655,Z3842⟩,⟨Z575,Z1866,(R u123 Z2942 123),(R Z3959 u78 78)⟩,⟨(R u82 Z998 82),Z2094,(R u63 Z3234 63),Z4088⟩,⟨Z1268,(R (R Z2323 u111 111) u125 125),Z3617,Z1268⟩⟩,⟨⟨(R u79 Z340 79),(R u34 (R u1 Z1663 1) 34),Z2713,Z3878⟩,⟨Z664,(R u34 Z1910 34),Z2997,Z4006⟩,⟨Z1063,(R u98 Z2152 98),Z3337,Z4116⟩,⟨(R u82 Z1334 82),Z2361,Z3688,(R u82 Z1334 82)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1442 u91 91) u96 96),(R u34 (R u18 Z2551 18) 34),Z3773⟩,⟨(R u1 Z426 1),Z1779,(R u120 Z2783 120),(R (R Z3918 u76 76) u78 78)⟩,⟨(R u18 Z890 18),Z1984,Z3083,(R Z4032 u23 23)⟩,⟨(R u82 Z1109 82),Z2205,Z3505,Z4149⟩⟩,⟨⟨Z146,(R (R Z1497 u95 95) u125 125),(R Z2619 u59 59),Z3810⟩,⟨(R (R (R Z507 u66 66) u76 76) u78 78),(R u98 Z1827 98),(R (R u120 (R Z2910 u119 119) 120) u128 128),(R Z3942 u78 78)⟩,⟨Z949,(R u120 (R u112 Z2051 112) 120),(R Z3200 u61 61),Z4054⟩,⟨(R u32 Z1199 32),Z2276,Z3578,(R u32 Z1199 32)⟩⟩,⟨⟨(R u65 Z233 65),Z1535,(R Z2673 u56 56),Z3854⟩,⟨Z624,Z1881,(R u123 Z2954 123),(R Z3983 u91 91)⟩,⟨(R u82 Z1009 82),Z2103,(R u63 Z3265 63),Z4099⟩,⟨(R Z1285 u91 91),(R Z2327 u125 125),Z3632,(R Z1285 u91 91)⟩⟩,⟨⟨(R u79 Z344 79),(R u34 (R Z1729 u2 2) 34),(R Z2726 u61 61),Z3882⟩,⟨(R Z692 u16 16),(R u98 Z1936 98),Z3004,Z4012⟩,⟨Z1070,(R u98 Z2160 98),Z3399,Z4121⟩,⟨(R (R Z1363 u31 31) u59 59),(R Z2380 u78 78),Z3716,(R (R Z1363 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1452,(R u98 (R u82 Z2577 82) 98),Z3789⟩,⟨(R u65 Z446 65),Z1790,(R u120 Z2794 120),(R Z3924 u76 76)⟩,⟨(R u82 Z903 82),(R (R Z2005 u111 111) u119 119),(R Z3093 u59 59),(R Z4038 u91 91)⟩,⟨(R u82 Z1120 82),(R Z2218 u111 111),Z3517,Z4153⟩⟩,⟨⟨Z160,(R u32 Z1502 32),(R u123 Z2628 123),Z3823⟩,⟨Z522,(R u98 Z1837 98),Z2922,(R Z3949 u78 78)⟩,⟨(R Z967 u91 91),Z2070,Z3222,Z4059⟩,⟨Z1235,(R Z2297 u61 61),Z3593,Z1235⟩⟩,⟨⟨Z249,(R (R Z1552 u78 78) u96 96),(R u120 Z2690 120),Z3861⟩,⟨Z628,Z1893,Z2969,Z3993⟩,⟨Z1032,(R Z2115 u97 97),Z3318,Z4106⟩,⟨Z1311,Z2336,Z3641,Z1311⟩⟩,⟨⟨Z356,(R u98 Z1739 98),(R (R Z2747 u119 119) u125 125),Z3886⟩,⟨(R u80 (R u79 Z751 79) 80),(R u98 Z1944 98),Z3013,Z4016⟩,⟨Z1076,Z2172,Z3451,Z4126⟩,⟨Z1394,(R u112 (R u80 Z2474 80) 112),Z3722,Z1394⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z1470 u31 31) u61 61),Z2594,Z3794⟩,⟨(R u65 Z452 65),(R Z1795 u97 97),(R u63 Z2823 63),(R Z3930 u76 76)⟩,⟨(R u82 Z910 82),Z2011,(R u123 Z3100 123),(R Z4043 u91 91)⟩,⟨Z1161,Z2239,Z3528,Z4159⟩⟩,⟨⟨(R u1 Z205 1),Z1510,(R u123 Z2635 123),Z3837⟩,⟨(R u79 Z556 79),Z1852,(R (R Z2935 u59 59) u61 61),(R Z3954 u78 78)⟩,⟨(R u18 Z981 18),Z2083,(R (R Z3226 u125 125) u128 128),Z4064⟩,⟨Z1248,Z2307,Z3613,Z1248⟩⟩,⟨⟨(R (R (R Z295 u66 66) u72 72) u78 78),(R u32 (R (R Z1629 u16 16) u31 31) 32),Z2700,Z3873⟩,⟨(R u79 Z658 79),(R Z1900 u97 97),Z2978,Z3997⟩,⟨Z1051,(R u34 Z2134 34),Z3328,Z4111⟩,⟨(R u82 Z1325 82),Z2349,Z3682,(R u82 Z1325 82)⟩⟩,⟨⟨(R Z377 u16 16),Z1746,Z2753,(R Z3902 u72 72)⟩,⟨(R u18 (R u1 Z833 1) 18),Z1960,(R u127 (R u123 Z3045 123) 127),(R Z4022 u23 23)⟩,⟨(R u18 Z1083 18),(R Z2191 u59 59),Z3488,Z4131⟩,⟨(R u32 Z1400 32),Z2488,Z3737,(R u32 Z1400 32)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
