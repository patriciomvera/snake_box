import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1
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
private def s2387278 : Store4 := (node (node (node (node (node (lf 155655) (lf 91882494582086001678942224) (lf 12617996332616565440534) (lf 3350935)) (node (lf 783705509597364358) (lf 8120639543) (lf 127558852821190) (lf 3539313)) (node (lf 6107127827) (lf 1679561) (lf 1990771) (lf 117660629778496)) (node (lf 3825541159) (lf 12322848423038629232654) (lf 139104664527037) (lf 3825541159))) (node (node (lf 11208417415) (lf 7084346957107568115856) (lf 136903762043081) (lf 3359055)) (node (lf 5570224147) (lf 1116994424628740264) (lf 132506789404873) (lf 3416479)) (node (lf 1288047087359016974) (lf 963883583378350214) (lf 66528306159701) (lf 126458199326806)) (node (lf 96218878664843) (lf 114912858316945) (lf 3350935) (lf 96218878664843))) (node (node (lf 13624270987) (lf 4094074931) (lf 68725718605909) (lf 3473755)) (node (lf 98966516703378) (lf 8389107757) (lf 8389533805) (lf 119856431841296)) (node (lf 12886220956) (lf 5302231115) (lf 1135043461982617780) (lf 131956831289446)) (node (lf 8707709976289488486540) (lf 12470404365078758055954) (lf 3178789) (lf 8707709976289488486540))) (node (node (lf 3154255887) (lf 1396146124410372118) (lf 6376054863) (lf 3211625)) (node (lf 118209782145159) (lf 11806492703664571351088) (lf 62129722695729) (lf 136349911810076)) (node (lf 10846928735012546469894) (lf 6241787981) (lf 2072795) (lf 10846928735012546469894)) (node (lf 96768768688270) (lf 7852499029) (lf 3162419) (lf 96768768688270)))) (node (node (node (lf 1204363) (lf 106114751783081) (lf 118211661586583) (lf 3473729)) (node (lf 82209907429036952849072136) (lf 4362543145) (lf 1908841) (lf 3228021)) (node (lf 119857237680274) (lf 1630279) (lf 1666395641519816754) (lf 131954281152576)) (node (lf 11879653543) (lf 936862535504150670) (lf 8658067577) (lf 11879653543))) (node (node (lf 1138699) (lf 3691421747) (lf 51133398278219) (lf 3490127)) (node (lf 10134659219) (lf 4093992987) (lf 136905372803273) (lf 3383707)) (node (lf 1288081172219478030) (lf 7047028807) (lf 68727597867093) (lf 138552827412566)) (node (lf 3288703019) (lf 132505178579089) (lf 3547567) (lf 3288703019))) (node (node (lf 7453250302387237781643) (lf 12416622771) (lf 12839352759550854397980) (lf 3342685)) (node (lf 188435) (lf 106115557138589) (lf 68727060930637) (lf 133050571571216)) (node (lf 1417385) (lf 6107521035) (lf 13872528070710125068344) (lf 133057014022256)) (node (lf 26941189316623) (lf 118211795902611) (lf 3326245) (lf 26941189316623))) (node (node (lf 5301723147) (lf 101167352135846) (lf 7718363235) (lf 3391851)) (node (lf 117659959222406) (lf 106115557171377) (lf 13577380161132188991536) (lf 131953073193006)) (node (lf 127005338443943) (lf 15906480331) (lf 70926889492541) (lf 127005338443943)) (node (lf 35737416622125) (lf 14832836821) (lf 3408183) (lf 35737416622125)))) (node (node (node (lf 2617368583) (lf 132503030849681) (lf 118211594469526) (lf 3178821)) (node (lf 114910844559501) (lf 106115288719541) (lf 66527500755017) (lf 3375481)) (node (lf 6936696433977169445004) (lf 12027736546106405347334) (lf 134706483716307) (lf 119860592590926)) (node (lf 12416589993) (lf 1712209) (lf 8658034753) (lf 12416589993))) (node (node (lf 5033287691) (lf 7717937171) (lf 12765570287955624935450) (lf 3408215)) (node (lf 12013723795) (lf 172627352436762) (lf 1117024664621220008) (lf 3506559)) (node (lf 4362346525) (lf 14564270279) (lf 139104933028083) (lf 133055537627226)) (node (lf 12684992683) (lf 1728595) (lf 3457297) (lf 12684992683))) (node (node (lf 95118293082253) (lf 12416622741) (lf 121510733389981) (lf 3309923)) (node (lf 712727) (lf 139101174472861) (lf 139104396091565) (lf 105563585773596)) (node (lf 1368103) (lf 120410416439435) (lf 136905641107641) (lf 1368103)) (node (lf 1360113478899384334) (lf 133605092909203) (lf 3326247) (lf 1360113478899384334))) (node (node (lf 81605370723237347941498886) (lf 100617260679318) (lf 1892455) (lf 3539307)) (node (lf 6107144219) (lf 869298094524989600) (lf 132507057856689) (lf 119858981978166)) (node (lf 127005875364007) (lf 14027432077) (lf 14020102025498824769596) (lf 127005875364007)) (node (lf 62125695688745) (lf 14832803989) (lf 3522871) (lf 62125695688745)))) (node (node (node (lf 4765048839) (lf 106114751733905) (lf 8120901719) (lf 3342663)) (node (lf 7674638256168252850312) (lf 136901614297257) (lf 13282160193960348811304) (lf 3187075)) (node (lf 8117414155484147122316) (lf 127008023109831) (lf 133605898215603) (lf 136353267253326)) (node (lf 1400875) (lf 62127843434513) (lf 3195139) (lf 1400875))) (node (node (lf 11476770955) (lf 133602945163411) (lf 14698569931) (lf 3539287)) (node (lf 14161436819) (lf 4362575917) (lf 199018853187626) (lf 100065222246416)) (node (lf 2214830097) (lf 15638143177) (lf 139104933028021) (lf 1966192)) (node (lf 15906250925) (lf 63228026216531) (lf 3440927) (lf 15906250925))) (node (node (lf 918828892453732493) (lf 1499191) (lf 995415378645057692) (lf 3424615)) (node (lf 3691175943) (lf 1135011022027194524) (lf 131957301805228) (lf 1277980)) (node (lf 30239724199943) (lf 5436448843) (lf 136905573990584) (lf 30239724199943)) (node (lf 97318524477583) (lf 1089990970819895442) (lf 3457327) (lf 97318524477583))) (node (node (lf 113809185431687) (lf 35737953558569) (lf 1612345298024710182) (lf 3375473)) (node (lf 6107127827) (lf 106115221553312) (lf 132506990739632) (lf 133053121708086)) (node (lf 1035923583082487942) (lf 1695823) (lf 16980549821) (lf 1035923583082487942)) (node (lf 62126769446957) (lf 47834326425623) (lf 3473723) (lf 62126769446957))))) (node (node (node (node (lf 141838208024582) (lf 106114751783085) (lf 119311441748167) (lf 3375425)) (node (lf 927820697673220230) (lf 4362543157) (lf 127558852821158) (lf 3359091)) (node (lf 6107127819) (lf 1745097) (lf 64329148555347) (lf 119859653066816)) (node (lf 3825606697) (lf 114912858300615) (lf 1139544861982818492) (lf 3825606697))) (node (node (lf 13355901063) (lf 8855234388183685070992) (lf 119311374647496) (lf 3408207)) (node (lf 3422773267) (lf 1116998273120764072) (lf 132506789404841) (lf 3473789)) (node (lf 1288081172622163990) (lf 1035941177416278150) (lf 66528306159669) (lf 131955757547606)) (node (lf 11678351531) (lf 132505178595529) (lf 3449251) (lf 11678351531))) (node (node (lf 11476885643) (lf 7852171315) (lf 68725718605901) (lf 3490139)) (node (lf 116558702747794) (lf 8389107741) (lf 7584194637) (lf 1179664)) (node (lf 12886220944) (lf 6107537483) (lf 2039929) (lf 133056342933606)) (node (lf 1433647) (lf 12470512451469814947858) (lf 3195173) (lf 1433647))) (node (node (lf 5301739535) (lf 101717107957927) (lf 778327) (lf 3309929)) (node (lf 100065692762246) (lf 11806492703664571351072) (lf 70926084153393) (lf 138548935098396)) (node (lf 10847144907794660253702) (lf 7315628109) (lf 1990875) (lf 10847144907794660253702)) (node (lf 96768768655502) (lf 14564368595) (lf 3309875) (lf 96768768655502)))) (node (node (node (lf 9799024774) (lf 132503030849705) (lf 118761685926086) (lf 3506497)) (node (lf 97316511015053) (lf 66524816023593) (lf 66528037642343) (lf 3309941)) (node (lf 119857237680266) (lf 56630151028807) (lf 1666395641519685682) (lf 133053792796736)) (node (lf 12416524455) (lf 114363102478478) (lf 8658067569) (lf 12416524455))) (node (node (lf 5033271307) (lf 7717953587) (lf 51133398278171) (lf 3539279)) (node (lf 10403094675) (lf 3422904347) (lf 136905372803241) (lf 3408255)) (node (lf 1318945) (lf 7047094345) (lf 68727597867061) (lf 1785946)) (node (lf 4094009387) (lf 132505178546321) (lf 3383707) (lf 4094009387))) (node (node (lf 9887797121271134789642) (lf 12685058227) (lf 139103053766869) (lf 3318163)) (node (lf 5838659603) (lf 139101174472885) (lf 68727060930605) (lf 136349106503696)) (node (lf 1482921) (lf 12175256455500821782538) (lf 13872528070709319761976) (lf 136355548954736)) (node (lf 25841409253391) (lf 133604958691475) (lf 3162407) (lf 25841409253391))) (node (node (lf 3154239495) (lf 101167352135830) (lf 194621209362531) (lf 3441003)) (node (lf 3825393673) (lf 106115557171361) (lf 13577380161132188794928) (lf 105565330604086)) (node (lf 100616656707719) (lf 13758980237) (lf 68727329366077) (lf 100616656707719)) (node (lf 62125695688749) (lf 16443449557) (lf 3424567) (lf 62125695688749)))) (node (node (node (lf 4764852231) (lf 106114751766673) (lf 1777753) (lf 3227973)) (node (lf 114910844690577) (lf 136901614297269) (lf 66527500754985) (lf 3424633)) (node (lf 8117288054694580748428) (lf 118211393167559) (lf 134706483716275) (lf 1687630)) (node (lf 15637815465) (lf 62127843434573) (lf 8657969217) (lf 15637815465))) (node (node (lf 2885902347) (lf 11289920813158069854226) (lf 12765570287405265141786) (lf 3424599)) (node (lf 14161207443) (lf 172626681348122) (lf 7315480619) (lf 3539327)) (node (lf 270353) (lf 15638012103) (lf 136905641320661) (lf 136354072559706)) (node (lf 15906218155) (lf 50033618231379) (lf 3490065) (lf 15906218155))) (node (node (lf 112711552966797) (lf 16443187381) (lf 139103053766813) (lf 3342691)) (node (lf 5838921751) (lf 139100905971869) (lf 132507057627309) (lf 113260167282716)) (node (lf 30239724216359) (lf 113263389532298) (lf 136904835801273) (lf 30239724216359)) (node (lf 1360112928808026126) (lf 1089990970954121427) (lf 3359023) (lf 1360112928808026126))) (node (node (lf 96216999387275) (lf 1515577) (lf 1612345848116297798) (lf 3178861)) (node (lf 1946378259) (lf 106115490054320) (lf 132507057660081) (lf 1490998)) (node (lf 127005338427527) (lf 15906611405) (lf 14020102025498287898684) (lf 127005338427527)) (node (lf 35737416622097) (lf 16443416725) (lf 3359035) (lf 35737416622097)))) (node (node (node (lf 10134610055) (lf 132504104607913) (lf 8120901717) (lf 3162443)) (node (lf 1204243) (lf 136902151184565) (lf 13282196222757367775272) (lf 3219847)) (node (lf 8117414157133615890572) (lf 118211393151111) (lf 1099011914909499570) (lf 138552290541646)) (node (lf 368683) (lf 62127843418129) (lf 3227907) (lf 368683))) (node (node (lf 13624254603) (lf 133052988022930) (lf 14698504347) (lf 3359067)) (node (lf 7748434236364146507923) (lf 4362575901) (lf 199018852991018) (lf 105562780467216)) (node (lf 35736342732817) (lf 14564270217) (lf 136905641074869) (lf 1982578)) (node (lf 12684992653) (lf 50033618214931) (lf 3473695) (lf 12684992653))) (node (node (lf 1171471) (lf 1396146674501828646) (lf 6376087639) (lf 3457383)) (node (lf 5838659591) (lf 1581121) (lf 138554371571884) (lf 126454307012636)) (node (lf 56628540203047) (lf 6241755211) (lf 1121530463204868280) (lf 56628540203047)) (node (lf 96218744414351) (lf 1744981) (lf 3506479) (lf 96218744414351))) (node (node (lf 113811198713999) (lf 4362543159) (lf 128108608643239) (lf 3441009)) (node (lf 221195) (lf 630857) (lf 132506990543024) (lf 136351656640566)) (node (lf 1035927981128999046) (lf 12322848423588720623686) (lf 16980484317) (lf 1035927981128999046)) (node (lf 35737416572945) (lf 12617996333166656897094) (lf 3506491) (lf 35737416572945))))) (node (node (node (node (lf 1138823) (lf 97318524526737) (lf 119311441748119) (lf 3408193)) (node (lf 44533509398543) (lf 66524816023605) (lf 127558852591782) (lf 3391859)) (node (lf 120407060603027) (lf 1745101) (lf 64329148555315) (lf 1572928)) (node (lf 7046832169) (lf 114912858267791) (lf 1056863) (lf 7046832169))) (node (node (lf 13356032135) (lf 8855301943827363070096) (lf 136354006204616) (lf 3440975)) (node (lf 5570256915) (lf 4094058539) (lf 136904835915977) (lf 3539325)) (node (lf 1288081172622163982) (lf 1035945575462789254) (lf 68727329415253) (lf 133055269191766)) (node (lf 11544125578) (lf 114912858284177) (lf 3482023) (lf 11544125578))) (node (node (lf 13624369291) (lf 4094107701) (lf 68725718605853) (lf 3244381)) (node (lf 116560313360530) (lf 68723839311925) (lf 7584194605) (lf 126453501706256)) (node (lf 368681) (lf 6107553867) (lf 13872528070710125199448) (lf 136354877866086)) (node (lf 26941189349415) (lf 120410953392339) (lf 3227941) (lf 26941189349415))) (node (node (lf 43433863553039) (lf 101717107859607) (lf 778319) (lf 3342697)) (node (lf 117657878806662) (lf 11806492703664571285536) (lf 62129454063665) (lf 105564793733166)) (node (lf 10847144912192706764806) (lf 14027432139) (lf 16913416410) (lf 10847144912192706764806)) (node (lf 96218677297294) (lf 14832804051) (lf 3326259) (lf 96218677297294)))) (node (node (node (lf 1105927) (lf 106114751783057) (lf 118761685926038) (lf 3522881)) (node (lf 97317584773263) (lf 8120705081) (lf 62129454243913) (lf 3342709)) (node (lf 119857170497674) (lf 56630687948871) (lf 1666395090623021106) (lf 136352327729216)) (node (lf 11342766217) (lf 114363102445710) (lf 8658067521) (lf 11342766217))) (node (node (lf 1812062219) (lf 3691405331) (lf 12765570287955625001034) (lf 3162451)) (node (lf 14161191059) (lf 172627352502314) (lf 1080992019110232232) (lf 3441023)) (node (lf 270365) (lf 7047159881) (lf 13724918087124272185396) (lf 126458467762266)) (node (lf 4094042157) (lf 941365585509941392) (lf 3244301) (lf 4094042157))) (node (node (lf 86321394720907) (lf 16443154611) (lf 121510733455517) (lf 3514795)) (node (lf 188423) (lf 106115557073053) (lf 13429788193594314162220) (lf 138548129792016)) (node (lf 1482925) (lf 120410416455883) (lf 136905641238745) (lf 138554572243056)) (node (lf 1360113478899417126) (lf 133605361377491) (lf 3211559) (lf 1360113478899417126))) (node (node (lf 5301723143) (lf 828762948696850582) (lf 1884387) (lf 3457387)) (node (lf 1269787) (lf 106115557105825) (lf 13577380161131920359472) (lf 113261912113206)) (node (lf 127005875314855) (lf 14832771277) (lf 14020102025498824900700) (lf 127005875314855)) (node (lf 35737416622121) (lf 14564368533) (lf 3473719) (lf 35737416622121)))) (node (node (node (lf 2617434119) (lf 132504104607917) (lf 66526426882133) (lf 3293509)) (node (lf 6493974569610265067656) (lf 106115288719529) (lf 66528037642313) (lf 3449251)) (node (lf 8117414157133615939732) (lf 127007486189767) (lf 16309313747) (lf 126457662455886)) (node (lf 15637881001) (lf 62127843434569) (lf 3162371) (lf 15637881001))) (node (node (lf 9597722763) (lf 100617462112403) (lf 14832853203) (lf 3473751)) (node (lf 12013756563) (lf 1548349) (lf 6644391979) (lf 85771570872336)) (node (lf 532513) (lf 14564335817) (lf 136905641320629) (lf 138553095848026)) (node (lf 12685025453) (lf 63227757764691) (lf 3359007) (lf 12685025453))) (node (node (lf 918828891648401546) (lf 16443220149) (lf 139103053717661) (lf 3359079)) (node (lf 3691175955) (lf 139100905906333) (lf 139104127393965) (lf 117658213859356)) (node (lf 56628003282983) (lf 119860459298954) (lf 136905574121688) (lf 56628003282983)) (node (lf 97318524510375) (lf 981902380739747986) (lf 3408175) (lf 97318524510375))) (node (node (lf 113809185431691) (lf 35737953558581) (lf 1612345848116297766) (lf 3244397)) (node (lf 6107144219) (lf 106115490054304) (lf 132506789224625) (lf 126456051843126)) (node (lf 127005875298439) (lf 15906480269) (lf 16980549869) (lf 127005875298439)) (node (lf 62126769446959) (lf 9003002018649834406036) (lf 3391803) (lf 62126769446959)))) (node (node (node (lf 11208351879) (lf 132503030800529) (lf 8120901705) (lf 3244363)) (node (lf 1812127763) (lf 136902151184553) (lf 13282196226605859799080) (lf 3375485)) (node (lf 2214813719) (lf 127007486173319) (lf 2007157) (lf 119861129461846)) (node (lf 385067) (lf 62127843385361) (lf 3293443) (lf 385067))) (node (node (lf 10403045515) (lf 1482805) (lf 990912328639266970) (lf 3391835)) (node (lf 117108525670547) (lf 8389140541) (lf 199018181902378) (lf 113259361976336)) (node (lf 106113677893777) (lf 15638012041) (lf 1117027414004367540) (lf 2031736)) (node (lf 15906349229) (lf 63227757748243) (lf 3490079) (lf 15906349229))) (node (node (lf 1140973579) (lf 1396146674501828630) (lf 6376087631) (lf 3506535)) (node (lf 5838921751) (lf 70922862534705) (lf 1974385) (lf 131951865233436)) (node (lf 56628003266567) (lf 7315497035) (lf 136904768684216) (lf 56628003266567)) (node (lf 792729753094504590) (lf 6241820755) (lf 3522863) (lf 792729753094504590))) (node (node (lf 113811198697611) (lf 66524816023607) (lf 128108608413863) (lf 3457393)) (node (lf 6107127819) (lf 696393) (lf 132506722107568) (lf 138550679928886)) (node (lf 1384489) (lf 12322848423588720623630) (lf 16980484285) (lf 1384489)) (node (lf 62126769446953) (lf 12617996333166656897046) (lf 3522875) (lf 62126769446953))))) (node (node (node (node (lf 1204359) (lf 132503030849709) (lf 119311441649815) (lf 3440961)) (node (lf 82209907429036952849072140) (lf 8120639541) (lf 127008761233574) (lf 3424627)) (node (lf 120407060603019) (lf 14228750536) (lf 1666395641519816786) (lf 126456722931776)) (node (lf 7046897705) (lf 114363102478534) (lf 25636634718) (lf 7046897705))) (node (node (lf 109962438189190) (lf 1466419) (lf 1794139) (lf 3457359)) (node (lf 5570453523) (lf 4094058523) (lf 136904835915945) (lf 3359103)) (node (lf 1288081172622131214) (lf 5973286983) (lf 68727329415221) (lf 136353804124246)) (node (lf 1417261) (lf 132505178595473) (lf 3514795) (lf 1417261))) (node (node (lf 13624500363) (lf 7852204085) (lf 68725718556701) (lf 3293533)) (node (lf 1237015) (lf 95509714830349899516968988) (lf 8389500973) (lf 131951059927056)) (node (lf 160532187676712) (lf 5302214667) (lf 13872528070710125199416) (lf 138553901154406)) (node (lf 26941189349391) (lf 133605092925651) (lf 3309861) (lf 26941189349391))) (node (node (lf 3154239499) (lf 100617327796375) (lf 1859683) (lf 3359083)) (node (lf 117659959222418) (lf 11806492703664302850080) (lf 13577380161132188991568) (lf 1425454)) (node (lf 100617059377319) (lf 14832738507) (lf 2072701) (lf 100617059377319)) (node (lf 1450033) (lf 16443416787) (lf 3359031) (lf 1450033)))) (node (node (node (lf 1543626759) (lf 132504104607919) (lf 118761685827734) (lf 3547567)) (node (lf 114909770817679) (lf 8120639529) (lf 62129454243881) (lf 3252619)) (node (lf 1286173) (lf 56630151012359) (lf 16443662515) (lf 138551351017536)) (node (lf 15637749927) (lf 113813011087502) (lf 8658034801) (lf 15637749927))) (node (node (lf 2885804043) (lf 7717969971) (lf 12765570287955625000986) (lf 3342675)) (node (lf 10403111059) (lf 172627352502298) (lf 1117020816129196200) (lf 3473791)) (node (lf 2214830097) (lf 14027399367) (lf 13724936103172250435636) (lf 131956025983066)) (node (lf 11879686315) (lf 1080978823225868432) (lf 3244303) (lf 11879686315))) (node (node (lf 95118293049483) (lf 12685090997) (lf 139103053766861) (lf 3162467)) (node (lf 450583) (lf 139101174472877) (lf 139104396091597) (lf 100066027552796)) (node (lf 12081004712) (lf 113813212455051) (lf 136905641238713) (lf 138555109113976)) (node (lf 1360113478899417102) (lf 120410953375891) (lf 3309863) (lf 1360113478899417102))) (node (node (lf 5301985295) (lf 101167352037526) (lf 1982691) (lf 3506539)) (node (lf 237595) (lf 106115288670369) (lf 132507057856721) (lf 117659958689846)) (node (lf 100617059360903) (lf 15906513101) (lf 14020102025498824900668) (lf 100617059360903)) (node (lf 26941189333009) (lf 16443482325) (lf 3506487) (lf 26941189333009)))) (node (node (node (lf 4764917767) (lf 132503030833297) (lf 66526426882121) (lf 3342661)) (node (lf 7674638247921714299016) (lf 136902151184567) (lf 66528037642281) (lf 3539321)) (node (lf 8117414157133615939724) (lf 127008023060679) (lf 16309313715) (lf 131955220676686)) (node (lf 15637749897) (lf 44535523123217) (lf 3187075) (lf 15637749897))) (node (node (lf 10403029131) (lf 133602945179827) (lf 14832853195) (lf 3490135)) (node (lf 14161240211) (lf 4362575925) (lf 199018853187658) (lf 95667175669776)) (node (lf 4362346513) (lf 15638077641) (lf 139104933028053) (lf 1884262)) (node (lf 11879686285) (lf 63228026200147) (lf 3408159) (lf 11879686285))) (node (node (lf 918828892453707914) (lf 9002857885867424759956) (lf 139103053652125) (lf 3408231)) (node (lf 5838659603) (lf 1135012671898681516) (lf 138554573168812) (lf 119857237147676)) (node (lf 56628540153895) (lf 1679437) (lf 136905574121656) (lf 56628540153895)) (node (lf 97318524510351) (lf 1089988771796639890) (lf 3440943) (lf 97318524510351))) (node (node (lf 96216999387271) (lf 3825655861) (lf 1612345848116068390) (lf 3342701)) (node (lf 221203) (lf 106115489988768) (lf 132506990739664) (lf 131953610063926)) (node (lf 819750800968704134) (lf 8707854109071898132620) (lf 16980549853) (lf 819750800968704134)) (node (lf 62125695688721) (lf 1761367) (lf 3440955) (lf 62125695688721)))) (node (node (node (lf 13355835527) (lf 132504104607889) (lf 136903762043093) (lf 3342667)) (node (lf 3422740499) (lf 864792845495992488) (lf 136905372803303) (lf 3391869)) (node (lf 1812127759) (lf 127008023044231) (lf 68727597867123) (lf 1753174)) (node (lf 352267) (lf 132505178595533) (lf 3326211) (lf 352267))) (node (node (lf 11476787339) (lf 3825639475) (lf 1810525) (lf 3440987)) (node (lf 117110136348821) (lf 8389107765) (lf 1941613) (lf 117657408552976)) (node (lf 10805805200) (lf 1663051) (lf 1135041812513849524) (lf 2064508)) (node (lf 15906218125) (lf 63228026183699) (lf 3522847) (lf 15906218125))) (node (node (lf 1140973575) (lf 1396146674501730326) (lf 778331) (lf 3539303)) (node (lf 118209782145171) (lf 11806208974138999439392) (lf 70926084186217) (lf 133051376877596)) (node (lf 56628540137479) (lf 5167996941) (lf 2072819) (lf 56628540137479)) (node (lf 96768768688294) (lf 7852433491) (lf 3211569) (lf 96768768688294))) (node (node (lf 113811198697607) (lf 3825655849) (lf 127008828350631) (lf 3482023)) (node (lf 745499) (lf 178126521466952) (lf 1085497268139327664) (lf 113262583201856)) (node (lf 3288670247) (lf 12322848423588720590862) (lf 16980353213) (lf 3288670247)) (node (lf 62126769446929) (lf 12617996333166656798742) (lf 3244349) (lf 62126769446929))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1d4636181f70dcd 0x1d4e0fb81ff0dc9 0x1d4c35b81f50d75 0x1d4e19a83068d6f) (w 0x1d561c7832f0715 0x19523abc061039d 0x1aa42da47598d52 0x48c3adc6030b6b)) (q (w 0x1d7e34a85d68ebb 0x122c39e47618cb2 0x1aa430147638e6e 0x1d9e07f81228ecb) (w 0x1da603d83a10715 0x1a4a306c5a90c19 0x181e303876b8d2a 0x19ee34986950cf5))) (q (q (w 0x174a349c1ff05cd 0x122c2a2476d8d52 0x16ac35385868edf 0x1dc635486908b57) (w 0x1a9a3b9c28d0a91 0x1d6434847758d52 0x1dde245876f08e6 0x196a2f9c6a90be5)) (q (w 0x1dee23c87798b4a 0x1a423bec0610d89 0x1dfe2c387758eea 0x1d942e947818ede) (w 0x1dc63b885e68ba7 0x12c23c1c27304d5 0x6c1c64785831e 0x1e261b287528f0f)))) (q (q (q (w 0x1aa433c478b871a 0xc1a3c7c6a70f1b 0x16fa3c8c3a1074a 0x3fc09285bf8b52) (w 0x16ca3c9c5870d66 0x56c0e645b38c9a 0x1e5e3b686788f2b 0x161a3ccc1f505cd)) (q (w 0x16f42d386b18d62 0x176433f85ba8f37 0x1e7e15d86dc8f3b 0x4923d0c0c704d5) (w 0x1e2c1c747a381fe 0x1e9622f872a8f17 0x1b0a3d3c19d039d 0x1a642f047a9826e))) (q (q (w 0x17860a382330b82 0xe1a3d5c27d04b5 0xaf417047ad869e 0x150612985408f5f) (w 0x162429582bf0add 0x13f41b784f88f63 0x7c424b84e88f67 0xcbc19a840e8f6b)) (q (w 0x139c3c686548f6f 0x152c33d84e88cab 0x1ee62c484c10916 0x4923ddc39f060d) (w 0x17cc30147bd8f3a 0x1f0624f84f88f7f 0x184a3e1c3e30f11 0x112417f86450d1e))))) (q (q (q (q (w 0x1f160b884828c8b 0x1b943758707093e 0x189a3e3c70d0e12 0x86c17c46278cfe) (w 0x18a632686288f93 0x168c2f547cb8bb6 0x18ee354863a8b47 0x17d23e6c5a70bf5)) (q (w 0x1f462db87cf8d42 0x1cfa3e6c7cd0c85 0x18ec34e47d38b1a 0x1f5e2d086168fab) (w 0xe1a3ecc5c905fe 0x1ab42c347db8632 0x1f762d285d88d5b 0x4223efc27304bd))) (q (q (w 0x179a084c10b0012 0x1dc412f410b8d52 0x181e30385488bcf 0x16f412f85a70bdd) (w 0x18ce34a86328fc3 0x16e23f1c3ff0b72 0x16a434047e58b46 0x19fc35747e789da)) (q (w 0x7443f4c5870bb2 0x1fb62d485dc8fd7 0x7823f7c6330c49 0x80c17b47f18342) (w 0x9c23fac2cf0fe7 0x113c18347f782e2 0x1fe6350869e889f 0x1cf22d3c5a70b79)))) (q (q (q (w 0x1bcc2dec70504fa 0x1ff6101814e8ff7 0xbda3ffc61105fd 0x16842e44801859e) (w 0x14c42ac45a1828e 0x1ff610487fc8b93 0xbca401c3cf0819 0x1f3c2f44805841e)) (q (w 0x2026350863c900f 0x14c42aa46318c62 0x203631385ba9017 0x1cf2407c5890e79) (w 0x164439e48118b1e 0x1ff440048138e0a 0x200639f86e7029e 0xbda2f5c75f0bd5))) (q (q (w 0x2056167875f842a 0x17642d285bb024d 0xe1c02080808bb3 0x92c1344817871a) (w 0x1f8e3f181269033 0x1ff240dc6950c49 0x121240cc1711032 0x5c40f2481d82e2)) (q (w 0x1d0c1dc872c903f 0xaf415d86e29043 0xb943b286a69047 0xaec36d46a78b0e) (w 0x2096231871e8ecb 0x1caa413c4690e75 0x742414c6d901e2 0xb5408c45d98bb2)))))) (q (q (q (q (q (w 0xf24206482b88ae 0x13e419b84ae905b 0x143c11d482f89f6 0x1e6c0934831849a) (w 0x204640887389067 0x20d619a833909f9 0xcd441bc365075d 0x19f241cc38d071e)) (q (w 0x1114395483b8b4a 0xeba41ec6d90e7e 0x199a41fc303060a 0xc741c646678d52) (w 0xb0c0ce82b09083 0x5240a682a09087 0x211e0f982e6908b 0x1a1a424c79709d1))) (q (q (w 0xd941aa484b8d2a 0x213e1c6838f109b 0x136a341c6a90d05 0x13f427c86a986de) (w 0x8860c8822090a3 0x214e378815b0e59 0x1a1442ac6a10bd1 0x216612782d890af)) (q (w 0xaba42dc6910a95 0x16523dfc2e30f7e 0xc2e0885d8d32 0x1a84342485f828e) (w 0x142442b825c90c3 0x218e0ce81d290af 0x219634286a10cad 0x174e0e785d305c9)))) (q (q (q (w 0x219e2c281f3057a 0x16562cb85950005 0xe322cbc32f0649 0x147c28548698046) (w 0x97c3b8854a90d7 0xe3c2cb838a90db 0x21be0d781a48b2f 0x17d4438c6a10ba9)) (q (w 0x86c16c82f290e7 0x21de0a4814b10eb 0x74a43cc3a3060d 0x16a42fe487b82b6) (w 0x17f628f85708b53 0x17b243ec5f30d39 0x122c42d487f8b4a 0x2206245854a90b7))) (q (q (w 0x1822310c78d0c41 0x119438945a58b4a 0x16962d2867c8f1b 0x113a33ec80704b5) (w 0x21240e7444b8896 0x113e2c286e70ea2 0x1702403c3eb0a79 0x18b60a3862d0d32)) (q (w 0x1b0a342c8710d09 0x19fc336484980c2 0x782442c5f91107 0x782443c1b1036a) (w 0x21fc32d48898312 0x21fe11782ae8cb7 0xac2445c19d0975 0x22360ce84bb110a))))) (q (q (q (q (w 0x17a4447c6a10cd1 0xac444284b89123 0x224e1f383d6910b 0x136244ac29505e5) (w 0x1a54335489789e6 0x141c25b86878d0e 0x226e34384bc9133 0x73a44ec5a90559)) (q (w 0x21c433447978f2e 0x21c625e81cf0cd3 0x186a44fc48908e5 0x1614349461b8d32) (w 0x1ba40f986c68d27 0x22860e181f50dd3 0x2202374c6b70dd1 0x13042b948818b0a))) (q (q (w 0x103419883229147 0x741c648a58822 0x22a626084ea914f 0x9aa34ac6950cb1) (w 0xe3a455c1790316 0xb0c36848ad8632 0x179e2f38546915f 0xe1a458c3e9060d)) (q (w 0x1f0c20748b38626 0x13ec0c984ae8f87 0xc6c20848b589ee 0x215642a863c916f) (w 0xa8a45cc22704e1 0xf9418348bb8292 0x1574129853e917b 0x10642a448bf8aaa)))) (q (q (q (w 0x230e23487069183 0x15542ac81950959 0x231e44184ba918b 0x9c22eec7e70bb9) (w 0x93c17b47e79156 0x217430848ab85f2 0x217a308c2ff0006 0xa8242ec229045a)) (q (w 0x232617b82f50322 0x155a465c19d1109 0xa5417a48cd8912 0x1f663ec8146919f) (w 0x234617c81b505e9 0x234e38e80f50da9 0x156246ac3310641 0x48a46bc555032a))) (q (q (w 0x1ff246cc46301a2 0x8d413548db8522 0x16da46ec7fd11b6 0x1dd42a448df8d42) (w 0x238628f87758b0e 0x8bc217885504b9 0xcbc24248558772 0x1f4415848e3866e)) (q (w 0x239e07788d911cb 0x23a612e87e5024d 0x181e2c8860705c5 0x13e2475c37309b5) (w 0x130425b48ed8436 0x23c624f84fc91df 0x1d9c31ec8df0c79 0x184246fc0ff0862))))))) (q (q (q (q (q (q (w 0x23aa1d9c3bb0766 0xeee27e84f70372 0x10b4336867f0c81 0x53a308c345097a) (w 0x5cc0b4800b0342 0x13e426983068c83 0x3bc091466d906a 0x23d618c841091e7)) (q (w 0x205a444c88903c9 0xe2a47bc38d003a 0x972022c045007a 0x1e6c09148f98fca) (w 0x23f60c4817891f7 0x161a47fc79b0ecd 0x1a8435549018d56 0xbfa34fc5870d3e))) (q (q (w 0x195423946178c2e 0x1aae27785548cab 0x1aca31bc64d0c6d 0x240e2c382b30b52) (w 0x1acc2f8c60f0be1 0x1032307c58704ba 0xe1a482c40b0046 0xe3a483c38b003e)) (q (w 0x22dc18d89098036 0x1abe35785869217 0x102a486c21b05e5 0xc92487c9050646) (w 0x9ba488c387120e 0x1572489c0250046 0x840bc49158532 0x11ca48bc26904d6)))) (q (q (q (w 0x37409149198d2a 0x1e3e3c785869237 0x9a248ec48b08e5 0x62c2ae491f852a) (w 0x120a490c4a70906 0x2496253892382da 0xc82309c61305fd 0x249e2408483004a)) (q (w 0x121a494c31d090d 0x24023c2c4810f0a 0xac42fac5f50d42 0x24ae24f85548d43) (w 0x12b2496c0ff0565 0x3fc218492f831e 0x24ce212840a9263 0x174230ac61505fd))) (q (q (w 0x190a17fc2ff0fae 0x37412e45d18c9a 0x17d62fa82ae8c87 0xbca326c81b0cb1) (w 0xc341bd4659856a 0x206e18c840a8faf 0x20ca49ac49f09ed 0x18c092493780c6)) (q (w 0x24ee14b85589273 0x1dba374c2db0dd1 0x14c415476f8b1e 0x1d9e22f87669057) (w 0x1dda3dac58f0f69 0xba440c47778b1e 0x16762ce80029033 0xa2cfc59f0005))))) (q (q (q (q (w 0x166c00145998b32 0x166e2e081468007 0x51a2e0c5c3028d 0x171c0a345c38b8a) (w 0x161e3598586828f 0x193a2d8c67f0b61 0x1a642e545c58d32 0x166634d85988b8f)) (q (w 0x1a222e0c69b0b81 0x1a3c00145cb8d1e 0x170e34785c28007 0x191a309c68f0c25) (w 0x192c2ce46478c96 0x185632586148b3b 0x167a2f2c6010bc9 0xdbc44b459f8c02))) (q (q (w 0x192e2c687ae8c03 0x237a327c4631235 0x4b4473467f88be 0x1a3e22d88548d13) (w 0x105620b84150c29 0x10cc200811f0701 0x1abc40486330c4e 0x1f5a20bc9010d5a)) (q (w 0x20243114699868a 0x1ace07a88d88d37 0x6e40a484af09f9 0x1f5e45a87af89b6) (w 0xb8a42ac87d0add 0x202448048978576 0x124424987d891bf 0x1c05987e691cf)))) (q (q (q (w 0x24f62d586029237 0x2442275c78f09d5 0x2034092493f869a 0x1041aa49418702) (w 0x25161c683871287 0x13dc27e81b909b5 0x36c06b859e928f 0x14cc49540d7824e)) (q (w 0x252616682f681b7 0xb9a4a5c78f09cd 0x2cc1ea494d927a 0x25460cd87d8929f) (w 0x1e0a4a9c49f0775 0x223c25b4783844e 0x1966139865892ab 0x9a2275c4c109d5))) (q (q (w 0xc7c20849578312 0x256e15a82f692b3 0x195a34dc69b0859 0x174432e495d8ff2) (w 0xa6c14e814e92bf 0x14192838c92c3 0x24441aa89638082 0x79c13982f292cb)) (q (w 0x25a600e800a92cf 0x198a4b5c2270f41 0x220c31a46638c2a 0xc3423483fb096e) (w 0x2224b6c3b9068a 0x9cc07582f903ce 0x132c26487d88113 0xbd40da822281d7)))))) (q (q (q (q (q (w 0x34441944c985f2 0x167c30c83108997 0x186628e85588623 0x13b24b7c2bd0d4d) (w 0x15722d2c2e70b4a 0x2e448d4971852e 0x18fe425863e9237 0x46c08b80ab0189)) (q (w 0x25d600f841092e7 0x12624bbc48909ed 0x115c1834187830e 0xc14212449988aa) (w 0x25ee2d0867692f3 0x15b628f84c10ad9 0x103c20580b307b1 0x25fe250848092fb))) (q (q (w 0x87c17b4981862e 0x261623784809307 0x13da4c3c3170901 0x13e24c4c333065e) (w 0xd4a4c5c4fb066e 0x61c2a4435386d2 0x29c1e041878a8a 0x53a4c6c5090a0e)) (q (w 0x3844ac498f8592 0xd8c1ad84b692b3 0x26462d0866486b7 0x264e24383330905) (w 0x103a4bbc97708e5 0xc044bc4995863e 0x265e30182e692f3 0x25f24ccc30d07f5)))) (q (q (q (w 0x25f24cdc303065e 0xb8a18bc303062e 0x12844a3499d857a 0x3c4217499f8602) (w 0x26862d0868c885f 0x1146228844d060d 0x5da4d1c29705e5 0x26962418481004a)) (q (w 0x9c413782490475 0x26a61398556934f 0xc1a4d5c4a9060d 0x12024d6c421083e) (w 0x12944c349af894a 0x12041988926930f 0x26ce1f788be9363 0x1d4e1f4836d0ea5))) (q (q (w 0x26d618184a9117d 0x155a4dbc2bd05c9 0x141a4dcc5390526 0x15624ddc6ad1096) (w 0x52c29f49bd8526 0xee44cc49bf895a 0x26f629a89bc9333 0x48a27fc21709fd)) (q (w 0xc1421149c1819e 0x271600280e29387 0x12024e3c1930959 0xcc448849c98632) (w 0x11a423949cb870e 0x8042e085de939b 0xc6c3c3840e8403 0xc0c29b88c48bbf))))) (q (q (q (q (w 0x12ac24f81788f0f 0x1434121852e939f 0xc4c4be49d18a0e 0x37c47a49d38606) (w 0x275e165814e93ab 0x7f42d049d9859e 0x37409349db83f2 0x277e11f85e093bb)) (q (w 0xbd24f0c01d02ed 0xa5c17a49e3827a 0x1854345852c93cb 0x27a61b388b093cf) (w 0xe1a4f5c05b0715 0x37c20649ed8666 0x27c61b484f693df 0x27ce1cf849f0fb6))) (q (q (w 0x251a43cc39f10f1 0x27d618383a30952 0x13f2459c3a31165 0x250c1c649f78322) (w 0x25124a1c3190fb6 0xda43d749f98626 0x27ee0de82f68f5f 0x22d24f8c9f1128d)) (q (w 0x128c47647af8f5e 0x22f61b388bc916b 0x251a4fec77f0a95 0xc241a684730912) (w 0xe3a4ffc38d0716 0x67c25e4a01863a 0x28160ba89289407 0x281e0ba831d0909)))) (q (q (q (w 0x1e12504c3e307b1 0x26ba505c4810672 0xdbc18349af862a 0x283e18284d8941b) (w 0xfea508c3b907f9 0x122c2764a138772 0x216e2d5885a942b 0x20ca50bc7cd0561)) (q (w 0x89c1344a19818e 0xc0419889449437 0x155c27882f2943b 0x15d4268857d12c2) (w 0x288629c8558943f 0x1a62474c0cf11d1 0x19ba34dc3450d36 0xdcc27b4a238c52))) (q (q (w 0x196c2394a25860e 0x289e069868e8cb7 0x22fa514c49f0901 0xa742ae4a2b8ac6) (w 0x28be2ce868a945b 0x155c518c3eb0a7d 0x28d612a85569467 0x15ca51bc19b0971)) (q (w 0x2cc0054a398586 0xc6c2074a3b8042 0x28fe14686fa947b 0x29061c783a106a9) (w 0xc6c20783e30f15 0x125c0754a43916e 0x28c2f04a45892a 0xa1416282e2948f)))))))) (q (q (q (q (q (q (q (w 0x7a40f6859a858b 0x3e407e859c9493 0xadc14182e29497 0x7a40f68146949b) (w 0x1de03b81e283db 0x782527c21103c1 0x158c2374a51840e 0x295603e838e94a7)) (q (w 0x295e444817b03c9 0x792053c0a70bc1 0x77a437c1e310de 0x3443f14a59834a) (w 0x296e0b484828fc7 0xfea4a7c3e3129d 0x2522318c4330c62 0xb2417a49498426))) (q (q (w 0x297e03d81e294bb 0x46a530c2cd131d 0x5ea055c1170156 0x5a40ef4a63831e) (w 0x299e0da84fa94cb 0x44c08a81bb00a9 0x29a607a88428377 0x492535c1e71151)) (q (w 0x482536c0f108be 0xabc2fd85a713d6 0x5440f24a6f8f1a 0x22e43794a718dce) (w 0x29ce13886f29173 0x744286815b1171 0x1a0433c87ed0d06 0x10f4057800a94eb)))) (q (q (q (w 0x232e16188ca815f 0xb0c421887d1145 0x25de3bc897690fb 0x210c46585f9097e) (w 0x29de3d28563104e 0x29e618d80790719 0x29ee06f80e10015 0x1a5423a4a7d904a)) (q (w 0x242c0574a7f8cd6 0x2be3d2878d104a 0xe3c3a9803d0879 0x2ba485c351070e) (w 0x26cc2aa40af8ea6 0x22fc4df88c49367 0x89c1178a72917f 0x1a0c23a850d02a2))) (q (q (w 0x161427386790eb2 0x149c29287d8937f 0x1f403f800a94e7 0x2a0e28e855a9503) (w 0xd2c12185c30c39 0x14340aa84c3098a 0x73425c84bd0a0e 0x19e43f686670d06)) (q (w 0x28ec207461d8d02 0x11bc24346678816 0x12240a8886c950b 0xa045298481090e) (w 0x31c2c2841f0e7a 0x242c53e86f30826 0x23d43d283191036 0x1e92436c78d104a))))) (q (q (q (q (w 0x2bc3ed4a878ac6 0x120419c8307069a 0x242c4368a8708de 0x209418c88f51036) (w 0xe1a436c7a50f1a 0x102c4858411015e 0x2be3c687a5104a 0x31c544c22f04b9)) (q (w 0x1bcc4d6873d0502 0xd34208890b14fa 0x102c3d2878d015e 0x158439f4a8b904a) (w 0x1a442a4851f151b 0x104c3d285850216 0x26b439e82811516 0x10444858a7d0de6))) (q (q (w 0x1cec20580af069a 0x158c412878d0f4a 0x22438240af8f4a 0x1842a4812110ce) (w 0x4fc2d885a70ed6 0x17e42fd85f70d86 0x4b44218391074e 0x3b408286d914ee)) (q (w 0x158439f878d0b0a 0x1eba044c7a5033a 0x6cc0f041218706 0x20ba1c1c4db09e6) (w 0x1c122a4c149040e 0x9ac46e82730c0e 0x15240d28a5703c2 0xb0c3eb83850706)))) (q (q (q (w 0x22436c86e7025a 0x48421e80b5020a 0x1cf428f87770e72 0x103420989ad07d2) (w 0xc1439d83130612 0x21b439b8a87104e 0x1e34057831b0016 0x1e942b0873f104a)) (q (w 0x147c14088568113 0x15543bc889e8243 0x215c12e851d0bda 0x11cc43285088707) (w 0x15742ac84890a3a 0x48439e838304e6 0x101c53e86f3045e 0x158439f8089018e))) (q (q (w 0x209405783090f4a 0x1cdc54388270e76 0xb0c36c408990da 0x48621f844d0ae2) (w 0x5e41c1c4f503c1 0x114134818f125e 0x48421e803d0086 0x1424113822f0de6)) (q (w 0x1cfc39d831b0b0a 0xc4c04483510ac2 0x21843d288250f1a 0x122423986570ff2) (w 0x2bc1848a87104e 0x157430c886d0e6e 0x1b9a2d8c825083e 0x6640ce85f983c2)))))) (q (q (q (q (q (w 0x10f422686d88c0f 0xac230cc0ed01de 0x197c2d484b90ad6 0x181a2b5c657111e) (w 0x1b9c03e838b09ea 0x11cc462856b033a 0x1e941a887370912 0x7822b5c51d0f1a)) (q (w 0x1a8c373883b14d6 0x1614260856f1196 0x29c423c46078586 0x1a742d487591086) (w 0x18443346a38d4a 0x8543738705033a 0x13e40c8814f040e 0x4bc351856f097e))) (q (q (w 0x181c39c83a70d86 0x11436c83910586 0x10f401e8043020e 0x15544d9851d0a76) (w 0x2a1c41383090b0a 0x107c39f886d0e6e 0xd442b085b10c32 0x1e94412878d015e)) (q (w 0x94406047778112 0x48421e83f5020e 0x15ac23986570ff2 0x18643bb84890a9e) (w 0x209c18485850b62 0x244368737150e 0x2241a885610e7e 0x1e943c680af0626)))) (q (q (q (w 0x18b22b5c825083e 0x26340cd822b0926 0x1a0c15882af08e6 0x1a7416185a90eb2) (w 0x113409086d90d4a 0x1e9421384630b0a 0x21c2090c51f07b6 0x1b9c1a5819d00c2)) (q (w 0x1ffc0f281e70c36 0x1224248815109f2 0x1e341bc847308f2 0x1c12226c7a5084e) (w 0x78410781e7136e 0x18342d488430dce 0xd8c25f844d0cbe 0x4bc35185710ade))) (q (q (w 0x181c39c83a70d86 0x11436c83910586 0x10f401e8043020e 0x15ac39e851f0242) (w 0xd442b0873f0c32 0x161441380890052 0xc2443687370f4a 0x2a1c39d878d015e)) (q (w 0xa5c39e404587b6 0x1a4434988810e0a 0x11e432f87590c1a 0x9c4135815104e6) (w 0x10fc34e88a28113 0x2d4157843d0be6 0x29ba090c585044e 0x1bcc226c22f019e))))) (q (q (q (q (w 0x1f400581210112 0x1cec18d83090716 0x21b439b8a87104e 0x1cfc161840d0826) (w 0x1da4361812f0ac2 0xc4c0228307069a 0x1e343d28825015e 0x123c2468a728113)) (q (w 0xe441c286550c0e 0x22140cc819b0112 0x1cec18485850586 0x130439b882706ae) (w 0x11418385610e7e 0x2a1c41280af0626 0x2263c687a510da 0x10f408381050015))) (q (q (w 0xc1c1a6831b08a2 0x20940578313008a 0x15ba082c7a50f1a 0x1d8c28f847312ba) (w 0x22420388bf0e7a 0x1ce426088cb0dce 0x209c39d83090b0a 0x3bc4368737150e)) (q (w 0x1cfc08286d90586 0x2bc18980450ac2 0x2263d288250f1a 0x29f4379822f14dd) (w 0x2d421e4121818e 0x12240a883bb04e2 0x12ba05ac47308f2 0x59c0ec87b30aa6)))) (q (q (q (w 0xabc113827104d6 0x1bcc05a865f0b52 0x4bc090840d089a 0x1da403e86c30016) (w 0xe7c1c58a770dce 0x1b6407782c30112 0x158439f8827020a 0x1cec0228307069a)) (q (w 0xc2418d8313150e 0x1e943c68825015e 0x742022c86d0e6e 0x70c3a885850bba) (w 0x2be03e86e68113 0xe1c1d083910112 0x744d6800b069a 0x121c505848902a2))) (q (q (w 0x1e343c5805b0902 0x100c3d283c5079e 0x22626e8045104a 0xf3c3c68a810f15) (w 0x209420187a5078a 0x67430e40b5808a 0x15841c8873f1152 0xd4403a83870ea2)) (q (w 0x1e341bc85850052 0x100c39d83b1084e 0x1cdc41380b50dce 0x1141e6846f0112) (w 0x22a2082c8250f4a 0x16142b0873f14ea 0x1b9c202873b0762 0x11bc0448737104e))))))) (q (q (q (q (q (q (w 0x20943d28045079a 0xe1a044c0b50ea2 0x1e404483910872 0x1e34082800b003a) (w 0x1e940228403079e 0x29fa044c05b104a 0x2243c540b582a2 0x100c3d283c50f1a)) (q (w 0x112044c045104a 0x1eea082c7a50872 0x1ce408283871166 0xf143c684030112) (w 0x2263d28825008a 0x486454819d0f2d 0x158437387510e7e 0x16c00d800b00fa))) (q (q (w 0xf3c2c2840f071e 0x22441287a5008a 0xe7c39c83a10722 0x13044df43a18f1a) (w 0x158445f873f0ec6 0xf3439d83c50762 0x1ce441287a5008a 0x102439b88270e6e)) (q (w 0xe441cf83a10632 0xc1c04483cd0f1a 0x1e944128045078a 0x14340a888b88743) (w 0x1fb442581d310f6 0x67425c86710cd6 0x1b9c1bb8827097e 0x1cdc02d807d006a)))) (q (q (q (w 0x1f6c1c5800b0812 0xc1c1d085df070e 0xf141e783b10f1a 0x1e9402283cd0e76) (w 0x113a1d0c089104a 0x1cfc3b184c1033a 0x11bc2b08a2b1392 0xe94005807d0dce)) (q (w 0x1ce402d801b066e 0x22cc207838f070e 0xf3c3c683a10626 0x209402283c5079a) (w 0x22608280890f4a 0x222082c8ef0e7d 0x1163d28045086a 0xc6c45b8a09081d))) (q (q (w 0xe86058800a8113 0xe3221ac84d0719 0x131c2b7444d8f86 0x124e0d5885e889f) (w 0x295a2b5c17104dd 0xe341c58319008e 0x161627a85548ae3 0x1204243818f02ed)) (q (w 0xaec09d82e482ef 0x177613d86f28b63 0xc6c45b83e3081d 0x181e1d386c28637) (w 0x18660fa81f30e72 0xab230dc67d055d 0xc64243461d90e6 0x5de18c81768c5b))))) (q (q (q (q (w 0x52c0c5823b04d5 0x217a32ac9a702f2 0x142a0aec15d02aa 0xdb41d7467d845e) (w 0x1a4e430850a8d07 0x96a351c7ed0399 0x113447a4759845e 0x1e2a226c319115a)) (q (w 0x103a201c3e30806 0x7423bbc3390666 0x744d3478d80ca 0x18740e947978caa) (w 0x7400f84868c3b 0xc043db89f88f4b 0x1eee0f989b68f5f 0x2a323b9c4190ee5))) (q (q (w 0x54450d47c3857a 0x1fb42d481cd055a 0x251c199838c8faf 0x127c24148258746) (w 0x8a415f82ac909b 0x21961b3835490af 0x15ba433c3330649 0xcc4192486d8982)) (q (w 0x21ce234850890e3 0x1af243dc4a909ed 0xdfa440c06f00c2 0xe642764885861a) (w 0x1fa63f481d29173 0x1faa465c06f1065 0x3bc36947eb82b6 0x257607786dc91bb)))) (q (q (q (w 0x139a4c6c0ef0db1 0x22742c344e78b16 0x6924dfc2bd113b 0x286e0ef89f98362) (w 0x7840ef803d12d1 0x28ae1a2870292d3 0x77a535c9930641 0xf52537c1910316)) (q (w 0x13442a443d5881e 0x29ce3bb84ae94e3 0x11aa53ac3850821 0xdea329c5a10ca6) (w 0x5bc1384a77868a 0x29fe0b781e494fb 0x2a1e366851f0d91 0x120a545c29d05f1))) (q (q (w 0x840f14a8f88de 0xce44974a918036 0x2a562ab85591527 0xfac181892f0ab9) (w 0xeb254bca950a7e 0x7541344a99860a 0x78c01f81a49537 0x6440c5814914de)) (q (w 0x2a7624584e894df 0x1fbc1bd4a9f83ea 0x12ac4fb4aa187f6 0x2a8e022893c93ef) (w 0x14e42c1824f0aad 0x2a9e1d3813e954b 0xc1a554c3450861 0x2a9c27d4aab8756)))))) (q (q (q (q (q (w 0x2abe3268472955b 0xf644be80070645 0x162c260894a8647 0x65419c84b09297) (w 0x67425c4ab18aa6 0x2ad625384829567 0x1c059826b14c5 0xc941b38944956f)) (q (w 0x203c39f4ab99222 0x1f4e3e98704901f 0x2aee24c82d50b05 0x1aba55ec29704d1) (w 0x199a3bdc4690ef6 0x12c2333c005004a 0x106439e4abf866e 0x2b0e14a82f89583))) (q (q (w 0xe0c2564ac58412 0x2b0438f4383866e 0x2b261268268958f 0xcce2058333121d) (w 0x2b2e10182cf05e5 0x8ea566c03f03bd 0x2b3e13782690162 0x6f40ef8171105d)) (q (w 0x15c2568c1490362 0x2b340f1457180fa 0x64c0c781e2959b 0x219c1c1838c95a7) (w 0x209618088248707 0x2b5618083550ea9 0x270256bc4ab10a1 0x157456349c1825a)))) (q (q (q (w 0x8540a74ad98826 0x2b7603786ec95b7 0x180256fc0d10ddd 0x10144a746018372) (w 0x1ea63d48704929f 0x26da570c4190e3d 0x117c49849b78b1a 0x22a62c588a89263)) (q (w 0x17f2571c3a310f5 0x162c45145fd8b12 0x284622d8a109147 0x1a6253ec0e114f9) (w 0x119449c469988ba 0x266e19a899a9273 0x26623d1c45f0f45 0x4b4359499988ba))) (q (q (w 0x287619a8a1c8d67 0x2772162c5890589 0x163c54f49dd88c6 0x15c60028570953f) (w 0x2b5a43ec58b10f9 0x163c3c04ad78292 0x23862c488e08f03 0x24fa308c45d0c21)) (q (w 0x116c318493f8602 0x1f8e23187e28c63 0x35a550c4611541 0x119420b40d788c6) (w 0x39c00380e8882f 0x3a622d8a1281cf 0x15b222dc42113a5 0x16343dd44638b1e))))) (q (q (q (q (w 0x1a6e230869a8adb 0x26fa3ddc58d12dd 0x11844b6496f8b1a 0x4862c5812092db) (w 0x13621c1c8890705 0x16bc03849bf8366 0x6c4ba40718006 0x25d60b789a68b5f)) (q (w 0x7724e9c55309f1 0x11a423a49f993f2 0x2b9642282f29427 0x2b9e012847d14c5) (w 0xa44574c2cb05e5 0x692576c14f15d7 0x2bc60238aef8366 0x2bbe0ef8acd15dd))) (q (q (w 0x53a579c29105e5 0x2bde14a8af58522 0x11da57cc30109b5 0x5440f14afb861a) (w 0xec44524afd80b6 0x2c062af8ace95ff 0x2b3c11d800702f1 0x13e2582c24b1607)) (q (w 0xe142434b078afa 0x2c2e28b87a49613 0x12ba586c01b04dd 0x23c09f44af95f2) (w 0x2c3e0b88a9495f3 0x165a56acad50649 0x5b454a4b11808e 0x2c3c1374b138af2)))) (q (q (q (w 0x25a60218968962b 0x2c5e24189930961 0x2c663a3848b0e9d 0xe3258dc5610e8d) (w 0x264424d4b1d80f6 0x26460c48ace8937 0x1c4a58fc49f0aad 0x9a2590c6c30732)) (q (w 0x9341354b23846a 0x4ac17a4b258aae 0x2ca6104814e964f 0x1c7a535ca6b090d) (w 0x2cae39d872b1422 0x1c96392851f0e51 0x251a596c3450979 0x2012597c4f706ea))) (q (q (w 0xcf40134b31856a 0x15e1ba8056867b 0x2252599c07b012d 0x63c56748958436) (w 0x2cde01180e4966b 0x2c5a075c39d01d5 0xf9c29f4b3982e2 0x1d3428f87488a7f)) (q (w 0x2cee28f86fa8e93 0x2cf614e820905e5 0x27b21f7c3ef117d 0x280219bc4ad066e) (w 0x83409f49ed80fe 0x2cfe012838c9403 0x22c25a0c40701c9 0xcc620684110662))))))))) (q (q (q (q (q (q (q (q (w 0x2142458c01d1619 0x37c13544af895e 0x2d0e0b88268961b 0x2d1601f80470715) (w 0x17f62c4869f0bf9 0x155c34fca310ab9 0x2d1e14e85569463 0x155c5a3829b029d)) (q (w 0xa4c14c814e968f 0x2d2e28085649693 0x1b5a3c9c0630f25 0x2d3609287a301de) (w 0x12a424c821f027d 0xbcc17a85830aae 0x2d3c2788556969f 0x1a1c2844b4f85e6))) (q (q (w 0x1a1e11784691566 0x7325a8c49f1349 0x53a342c5090d0a 0x8544868b4f0a72) (w 0x1fb43d3490d85e6 0x2d4e4ec890c969f 0x23b25aac19d0559 0x243425585570b02)) (q (w 0x14c42ab458196a6 0x2d4e234872c921b 0x1c4c5abc3450e55 0x2d6e2bc855696b3) (w 0x96a5aec4d1029d 0x22460ad8ab31122 0x224233fc3450cfd 0x198a448c22f08d2)))) (q (q (q (w 0x61424e835d07be 0x12f428685090652 0x22440e6847508f2 0x1de43ee8469033a) (w 0x17a443085ed1106 0x198e0ad822f04b6 0x78a5afc9610b01 0x1c0bd8abb15f2)) (q (w 0x2c0bd8acc96c3 0x2414513872096c7 0x116407a83e516c6 0x1cb437a843f0db6) (w 0x1b623a1c7431576 0x1a3e069868f01ea 0xacc0a8819903bd 0x17a43bc87cf08ea))) (q (q (w 0x33c12e45e98bda 0x8bc46984690bd2 0x17a4347872a8bd3 0xf94482873b0de6) (w 0x1d0c5b18abb060e 0x10fc27c84891316 0xbdc5b084fb06da 0x154c2c185610dce)) (q (w 0x262c27d854f093e 0xa7414b827309f2 0xb3c2af82150b02 0x1c822f4ca1f16be) (w 0x198c39647438cc6 0x1a6a347c7430d1e 0x1bd437786ed0772 0x243c39d868f0de2))))) (q (q (q (q (w 0x4f41d3845907ca 0xdb41c8843f09ba 0x127c2a98abb027e 0x13e44c584fb05ee) (w 0x9cc2a185610aee 0x157c10a8581052e 0x17a450f8b5f059e 0x160c2a784f888b3)) (q (w 0x2d7c10a82cf08b2 0x53a22cc581143e 0x160c10a858184a6 0x1bca2f4c8ed09f2) (w 0x1a3e39b873b1122 0x1b9c139846f134a 0x4e436c469b95ea 0xdc02a41398d86))) (q (q (w 0x1a6a02ac11b022a 0x1bbe25f8191041e 0xa540c584830d1d 0x9cc23786e70d36) (w 0x1c4c5ac837a8d1f 0x1a6e24089c90612 0x104c563866702f6 0x11434d4667808a)) (q (w 0x740d281e08d37 0x3a438f4743800a 0x5ec240869b0612 0x189c31b86670e86) (w 0x1bcc3ac85ed0bde 0x2bbc0a8873b0e56 0x11bc3478af714de 0xdfa333c4bf04e6)))) (q (q (q (w 0x33c56f437f88ca 0x13f41c886668d1f 0x11642f484d10dde 0x2c1a2f4c55f0ac2) (w 0x4cc361466785d2 0x73c3ce87a28d37 0x13e410a8af68ddf 0x1d0e33385e90af6)) (q (w 0x56c0e685eb0eb1 0x1cec3798737033a 0x1d0c4d286e70bd7 0x23b427c81e7041e) (w 0x9cc33385e90af6 0xbca2f4c55f08de 0xbd2333c5e9160e 0x1f2c1be47438596))) (q (q (w 0x2c1448b47cb839e 0x234e03086ee9123 0x67416582f50256 0x1cac361814f0dce) (w 0x86c0f385e90ac2 0x199c1078215043e 0x199e35185868bd3 0x184351cb4f0b0d)) (q (w 0x287e1d384fc920b 0x1aba4a0c4651281 0x37412f4a278b16 0x2c1607789c095bf) (w 0xb8a5a7c1f505c9 0x204a5afc27b026a 0x1c4a5b0c7d30a72 0x4d43824b6380de)))))) (q (q (q (q (q (w 0x19f61dc867c96cb 0x8cc29685e50d19 0x1adc38445e58486 0x130455946b79142) (w 0x2d9e13e894c9143 0x22ea5b4c21305ed 0xe6427548bb829a 0x285c2184b6b8b16)) (q (w 0x2db60a88b16942f 0x4925b7c43f022d 0x234a5b8c0ff00c2 0x17c43d548d3833a) (w 0x1dfe3bf854696e7 0x91c29689db0d19 0x2dd62808ace848f 0x24a25bbc65108d5))) (q (q (w 0x440b2492982e6 0x58a5bcc1cd039e 0x2b4c58b4b7b802a 0x2b1c3ba4b7d8906) (w 0x166c2e38b7896ff 0x2e0e03c88409703 0x12e245dc8bb0349 0x1f40f04b859106)) (q (w 0x1fe03f886e970f 0xe2a51dc3511475 0x16525c4c07506a2 0x5a455a4b8b81f6) (w 0x1f040d98850956b 0x13045c28a26971b 0x2e462f88758971f 0x10c25c9c41301b5)))) (q (q (q (w 0x53a259c5730966 0x16c0f14b95859a 0x2e660a881de972f 0x14d45cdc29b0ab1) (w 0x2e7e06c8594973b 0x2e8612582491009 0x14ba5d1c01d14c5 0x171c2cd43df87be)) (q (w 0x2dfe0228b7e974b 0x25325d3c22f0be9 0xe2a4a6c04503ce 0x2e6a341c7550d06) (w 0x7d43dd4b9b8a72 0x22361a2888c9753 0x11d423c83290939 0x20d41b9830688f3))) (q (q (w 0x87c50f437389f6 0x74c08f8260893b 0x2e2e07b8b8a9757 0x5640a98bad8b36) (w 0xab442b8bab0582 0x16a42f887ed1206 0x3545cf41538b0e 0x2e7e14d82f482b3)) (q (w 0x22725d7c1e7039d 0x133c183489d833a 0x2ece29b88789763 0xf7e28483df0a19) (w 0x2ed603580670b39 0x73a1b9c3e906e5 0x6745c04bb78f3a 0x13f426989aa9773))))) (q (q (q (q (w 0xea455549ab89f6 0x1eea5ddc9ab1557 0x28c4ef4bbd808a 0x1a9a5dfc2b1055a) (w 0x2a441d04bc1808a 0x5c42b58269159a 0x2a541268a969787 0x1d9c4b582ae978b)) (q (w 0xb9430185b50be6 0x2b3452c45f381fe 0x10fc15a858294b3 0x2f262af846e978f) (w 0x17244868339138d 0x12b419c85589797 0x248a5e6c9b90a72 0x25ec2664923832a))) (q (q (w 0x2f3e1ae84cc92f7 0x12f25e8c68d07bd 0x2f4e2348901111e 0x2f56125824f04d1) (w 0x29a5ebc06f0f45 0x2ed40f640a7847e 0x222e1a2888a97b3 0x16b25edc167159d)) (q (w 0x83c48b40038006 0x1b8a2d6c297093e 0x287a5eec6df0a3e 0x1e740e94bdf8946) (w 0x78c373479d824e 0x79c02d81510392 0x7ee0fd82e68393 0x166a5f0c0390231)))) (q (q (q (w 0x6d43e04be384ea 0x162c39c4be5837a 0xfa419c842297cf 0x13f25f4c5590aae) (w 0x2fae1d384ab043a 0x49a51fc27b147d 0x2fbe0688bed80de 0x2692353c1f50d4d)) (q (w 0x8740a74bf18312 0x9f435c4bf3842e 0x11c1a94bf58d96 0x1b74078872e86a7) (w 0x19ce2ca867297ef 0x2fe638880f50da5 0x1a825fdc16d159d 0x71c3d14bfd833a))) (q (q (w 0x1ac43dd86a10b4e 0x15720e3c0ff057a 0x1c08647bb893e 0x14dc2ac4bff800a) (w 0x300e0f988d29803 0x279a602c5c91669 0x7d45b349e78656 0x8745ef4c078b22)) (q (w 0x71e2c681c697bf 0x1b4a353c5930d4d 0x5443334c09868a 0x2bee0ad8afa9817) (w 0x1c6244fc89f0ab9 0x1432606c6ed04fa 0x2142607c22f0772 0x155a608c4f9037a))))))) (q (q (q (q (q (q (w 0x6744964c138a6a 0x30562678934925b 0x10ca60bc1bd09f1 0x53a1a4c0fd0692) (w 0x56c5094c19835e 0x1b8453487329837 0x3bc4214c1d8e9e 0x482370c74f0dc2)) (q (w 0x1c4c3618b2100ca 0x52c0a68222983f 0x18760ce861c9843 0x1af638b81f70d79) (w 0x23ea611c21505e5 0xa4c5104c2591ba 0x86409e8a8a984f 0x1f2614a87c89853))) (q (q (w 0x2aa2615cbd5159d 0xbc2616c1250c7a 0x278a617c13d0426 0x232c61249e385a2) (w 0x30c618687e2984b 0x2a619c3eb0819 0xc6440d80df1216 0x46a485c95911ea)) (q (w 0xb3402781c105de 0x25661668c2e8383 0x305e10a8c1705e5 0x2ab2617c0ff0e69) (w 0x30d61668aad837a 0x250c3ed836909f5 0xbd261bc3a7043e 0x256409e8c39931e)))) (q (q (q (w 0x30f6505840e9877 0x13e166804f0231 0x1e124a4c13d1291 0x23d418c87af0a2a) (w 0x704021804e8a2b 0x18407f86c0809f 0x10f20e0c1270246 0xf8c43c47af820e)) (q (w 0x23d418c88f7081e 0x1c84392878091ef 0x1c863938ac70e46 0x1b6a392c3191879) (w 0x1f6a5eecbdd0ede 0x2afc40d83171476 0xc644e48a0b0f0a 0x2cfc32a4317962e))) (q (q (w 0x19523c2c9a70f2e 0x282e48d89a7004a 0xa5451dc14b17f5 0x206c1f3897c967f) (w 0xc642074bfb8632 0x308e1678c22987b 0x23de3168c3711ed 0x2a5261bc0ff0e21)) (q (w 0xc643c545318a62 0x1e6e3cd8b4c987f 0x52410d84a310a1 0x242e1e6890a9883) (w 0x2356011840711a9 0x88a605c19d1815 0x119c5b642238372 0x2e3e0ce8b8f0cce))))) (q (q (q (q (w 0x268a621c49f12e1 0x2b3a622cc2104aa 0x940bc4c47952e 0x2c0e58189169893) (w 0x2ff2436c51f10d9 0x1b5a5fec0ef0586 0x120a625c8f30ece 0x73a626c16d0326)) (q (w 0x52443a47bd8f7a 0x313e1a8800a90eb 0xbe448f85171899 0x1d7a48fc4c902da) (w 0x65c19e475f859a 0x15e0df8056867b 0x221235bc1c30d6d 0x117453b488588c2))) (q (q (w 0xd2622f834894ef 0x1e62592c2931649 0x12ac2d647998b26 0x163e2c78a9c8b5b) (w 0x232a230c46117dd 0x1174554446588ca 0x2a7605c8ab69197 0x2d9a22fc45f16e1)) (q (w 0x162c2754aa98b22 0x2ade10b8bba89d7 0x2a6222ec45d0f25 0x6cc0a747938606) (w 0x2d9e26884fa9533 0x20de1c68837071d 0x2dc61658c2115e5 0x1d0a561c2191585)))) (q (q (q (w 0xa5459a47438522 0x17a45ddca730296 0x29142b74bef8abe 0x1dac3fc84470a8a) (w 0x1ab448085fd050e 0x291628f82c311c2 0x14ac294828f01d5 0x15142a584e909da)) (q (w 0x31362b1872a81d7 0x31462c385a914d2 0x148430a84c5028d 0xe6c1ce8287051e) (w 0x13a427689fd0a8a 0x1abc41d86ad0ed6 0x19c1de8310850f 0x49c1fe83ff00d6))) (q (q (w 0x15140688461092a 0x1a4439e8ac10f02 0x18cc2c385bf0b56 0x4ac26543118d5a) (w 0x1c4c24e86c2877b 0xef2230c06f00c2 0x23ca629c6c300c2 0x4f436c8c5581a2)) (q (w 0x4ac35885a718a6 0x1e3c2c74c538e3e 0xf8c21e478f8982 0x1840978a6c98af) (w 0x4be36487310dbe 0x263a364c295029d 0x1a6c4a482f51476 0xc4436c82730e6e)))))) (q (q (q (q (q (w 0x147c52288e10f02 0x1c7c39f8739158e 0x23ca188cc530e7a 0xc4439d4a6d825a) (w 0x6d44c786d88623 0x169c17a82f914da 0x238406886b104e6 0x1c7c39d873f158e)) (q (w 0xc4462987c90e7a 0x161c0ce87d68623 0xbe43ebc1e7056a 0xc444f28297131f) (w 0x264417c431198a6 0x53c1888c530e86 0xc443a182f5059e 0x122c5dc499198a6))) (q (q (w 0x27f429187dd092e 0x2b1c0d38b7f0d5e 0x1cf439d8739029e 0x9cc14a82f703ce) (w 0xc443a182591322 0x264414a89d918a6 0x20540a749918622 0x2ee63a187c916ff)) (q (w 0x264662983111322 0xb3c5678189029d 0x264414b89e505f2 0xc4662983110e86) (w 0x1d8a467cc53119d 0x1ce456389fd171e 0x26460f3873d0e7e 0x12ec5bc835905fd)))) (q (q (q (w 0xd66260819d1152 0x125c24584950a52 0x19e44fe87751632 0x1f74480888f0b56) (w 0x1ec432944958d5e 0x125e26088a10f6a 0x2642294c3991109 0x314c17b82f504e6)) (q (w 0xe640904653919e 0xbdc1488ada8243 0x314c467865305ea 0x194c17487d68ca7) (w 0x1cf457087b885d3 0x125c39e47758e6e 0x1ee62b18c1c8f6b 0x19e43ba84710f69))) (q (q (w 0x240444785ab0d3a 0x67434486e28eeb 0x14043ba47b58e52 0xb343da81a704e6) (w 0xbe4188829515ea 0x314c32982b505d2 0x6744ae82b08eeb 0xad457a82cd0eea)) (q (w 0xbe448087cf052a 0x1dd63298c5305d2 0x67415887b1148d 0x16ac34e84c1113a) (w 0x1ee23d8c9010f9e 0x1ed614a814f059a 0x22741588243148d 0x1ec4394819d1182))))) (q (q (q (q (w 0x9640f881eb0f6a 0x9cc45582b50a02 0x24043e785ab0d22 0xc443298c5305f2) (w 0x27f40c285e08487 0x69c20c852b0146 0x22740a788c10562 0x1d2c3a68723033a)) (q (w 0x1a443e787750486 0x140412c85ab1202 0xa5413988ab056a 0x194c62982e905f2) (w 0x1d8c4fe40a38622 0x314c4c7424395c2 0x29a436c42e98ca6 0x1cfc0a7872b0ebe))) (q (q (w 0x1f2448087cf0ac6 0xa4418880a318a6 0x3d439640a385d2 0x157c05142e98db6) (w 0x2f6c37340a38622 0xc4614a80a30296 0x147c2c7867b0edd 0x1cec39c87370982)) (q (w 0xbcc0f38ac70e7e 0x238439d452b8e7a 0x2b1c13986538e7e 0x11bc59c852b0e7a) (w 0x14ae05186e70622 0x1b6233dc0ef11b1 0x1cfc39d8739148a 0x19ec5ee4723958e)))) (q (q (q (w 0x1a4456387210e72 0x4ac2d586b10b4e 0x30aa33dc73d14c2 0x1b9c33d872182e2) (w 0x14ac17583110146 0x194c26587268623 0x53c0d981e100b6 0x83c1398291105e)) (q (w 0x225409586e7100a 0x132e0518311158e 0x13ec243838514d5 0x53c0d9846f0f4a) (w 0x83c14881df03c6 0x132c373880502e2 0x132e18880a3112a 0x1c7a257c4af105d))) (q (q (w 0x6f4257452b877a 0x21dc1768653905e 0xbb618884cb05d6 0xb241668bdb029d) (w 0x28c373872105da 0x1cf2176c4cb05d6 0xa4417a43118e46 0x80c104814f1032)) (q (w 0xc4446d8c388997 0x1b2233dc2030412 0x22ac17b82f9059a 0x28c37383110cf6) (w 0x22ac0a7431185da 0x1f24373820f0cf7 0xbdc56886e68e43 0xbb41888721042a)))))))) (q (q (q (q (q (q (q (w 0x1d8c07542ed8146 0x1ce436186790d22 0x1b9c10685ab0e7e 0xc460f380a3158e) (w 0x145c13447238e7a 0x8243918b3902e2 0x28c17686e705de 0x1ac42d38c548e47)) (q (w 0x1852393c71f0db2 0x4ac393439d873a 0xef4042894a8c2b 0x4f438f86c301d6) (w 0x19e4245873f0c2a 0x1cf456385ab0d22 0x9c2075c7390e6e 0xa5459c85171432))) (q (q (w 0x5c40f1805b1786 0x1b9c095872301d6 0xbe2075c2ed0146 0x90a188c0eb0622) (w 0xc4639e831104e6 0xbe417a82c90ff9 0xc461888738877b 0x286a30ac2cd0fe5)) (q (w 0x132c0b882f7159a 0x1b9c07583110e47 0x21dc32940eb8146 0x1e6a188c20f100a) (w 0x7844fd805b0256 0xa540a7882f0366 0x194e10783110522 0x12bc393c18f14b1)))) (q (q (q (w 0x1d7a3b7c8510e53 0x78402d86530a56 0x83c3b785490366 0x3ac05186e70ac6) (w 0x2c2c138452b85da 0x83c0b881e31522 0x1a5c2df81268ca7 0x1a5c2a5873c8d2f)) (q (w 0x8e41388ac7018e 0xbdc09586530016 0x16c24482730362 0x78c27c8bc3034a) (w 0x5c457781df159a 0x28c29586e7041e 0x1dba075c2ed01d6 0x83c4028311059a))) (q (q (w 0x1e3c39f42ed8dce 0x1ce439b873d0a57 0x21b439f469783ce 0x16ac34e873b0e72) (w 0xbcc15a873d0eeb 0x1ec609686d88f1f 0x1cfc28f87630efd 0x1dfe39d87390e7a)) (q (w 0x1ed656781891605 0x1f6234bc6970f1d 0x1dfa0aac4c302aa 0x11d2261c69704e6) (w 0x20f445146979732 0x2143d1477f856a 0x21609e86c30e56 0x4ac245894b0efe))))) (q (q (q (q (w 0x79c17c82f30ac6 0x1a7439f84c10b1e 0x161c2d585bf0cf2 0x1dfe39c87370986) (w 0x107420d814506b1 0x14ac3a38495092e 0x1fb433c869d111e 0x1b9c2c385ab1202)) (q (w 0x130c28082590ffa 0x1dfc0f3829104e6 0x51c1cd839c828b 0x216095808486b3) (w 0x21441e8a390db1 0x20f2042c94b0982 0xbdc15a88a3172a 0x1a742748563010a))) (q (q (w 0x161c2d5883b0b7e 0xa4426184c1144e 0x122c0a2877f052a 0x1cf439c87370e7e) (w 0x51661087b4810b 0x2f6a1cdc3c7121d 0x80c179439d8296 0x63c18b4495859a)) (q (w 0xc5e4e4862d0e4a 0x1cfc36c82c30ee9 0x4860fb8120892f 0x1b62261c46f1671) (w 0x158c41e452b98a2 0x1dd636c80ef10fa 0x1dfe16180ef055d 0x1ce424b87750dcd)))) (q (q (q (w 0x82458b478f8e7e 0x5c41348bc30a2e 0x145c53d82708f73 0xa541778b39159a) (w 0x125c3c781710f72 0x1ce224bc08501d6 0x14523bac73f0eea 0xc64485848504ca)) (q (w 0x77c0d888588a2b 0x5c426582f905ee 0x125e04284970f1e 0x1ce4361875116d5) (w 0x1d4448244cb8e26 0x125c09e87390d86 0x7dc351478f8dce 0x220439c84cb0d9a))) (q (q (w 0x1b9c075846f062e 0x79c60544cb810a 0x2bd417a82f91856 0x1b9c042878f167e) (w 0x132e24b84cb1292 0x1b3439a81330ddd 0xc044a146a3833a 0x242c28a84b1157e)) (q (w 0x247c14a8c1f0963 0x1456373808501d6 0xad426080ff1119 0x1af40fb82f70d82) (w 0x12c42b1851503ce 0x214075891f052a 0x7dc35145158dce 0x158c44085150d9a)))))) (q (q (q (q (q (w 0x3ac48f82950962 0x234a258c6e7010a 0xb3409982f703ce 0x12c40a786c70e5e) (w 0x247c14882950ac6 0x30e2258c0850dce 0x2b0c4a48af51292 0x125c3c784cb0962)) (q (w 0xa541048bc2892f 0x214261c4c30963 0x2b3453d44cb892e 0x1ee4138872305de) (w 0x12c459c84cb0a2e 0x214075849702e2 0x118409340858e7a 0x245c13480c7031e))) (q (q (w 0x106c473449784d6 0x125c13988e10a8e 0x12f41ae82270456 0x67455984c70a12) (w 0x1cdc39d851f08d2 0x169c2d586910e7e 0x2404430888f0d62 0xd76042812b0dce)) (q (w 0x4940638bbb08c1 0x11860778a6d025a 0x53c24bc29114b9 0x118436c84cb8ebe) (w 0x1f2407586b10b4e 0x1cf4373835d010a 0x1cfc5fe86d886bb 0x7bc0b244618dce)))) (q (q (q (w 0x16740e781d30b9e 0x33409280fb033a 0x20cc2d387ed0192 0x1b0c03086b10b0e) (w 0x9643738461027a 0x7be095835d08e2 0x7bc59f84cb08c1 0x1cfa0f7c08506ba)) (q (w 0x21d21aec6e70a56 0x7ba230c14b052a 0x117c626435d86ba 0x4f436186b10b4e) (w 0x4ac0f786e706ba 0x1f24265835c83df 0x5920f7c08503de 0x17042f085cd0002))) (q (q (w 0x74c0d6824102fe 0x6743d3892d0562 0x16dc2dd87cf0fba 0x23c27e400181fe) (w 0x9940f0813f1776 0x1dbc1888aef0366 0x7bc1078461105e 0x29d20d6c08501d6)) (q (w 0x1edc18383ad078a 0x7841328bbb09fa 0x12540d984d315de 0x83c2b2876f0a92) (w 0xd7614a839c8623 0x3ac0d6813d0621 0x1c820d6c08503de 0xd7441781ad13f6))))) (q (q (q (q (w 0x2140f7820f0386 0xf1c619851a835b 0x29cc27e87b7060e 0x134c577826504c6) (w 0x11b43b782950a92 0x70c07581ad05da 0x6b604281ef041e 0x11bc31687a50105)) (q (w 0xc461e889d485db 0xbb4329800b0106 0x6c427d82f7011e 0x2f0c148814f1532) (w 0x77c0f18acd0962 0x7bc10781ad02e2 0x240a042c0eb010a 0x1b6411380ef033a))) (q (q (w 0x5140a589e3122e 0x3ae37382ef0f6a 0x53c3d382131091 0xa542c387ed03ce) (w 0x21407587430f6a 0x148c0aa40eb8dce 0x106c20e8ab308ea 0x1d8c42d84690a8e)) (q (w 0x1cec39b873d034e 0x2404447814f0e72 0xa5435686950ed6 0x1b9c1798af304e6) (w 0x1d8c509414581d6 0x1a5439c873b0e6e 0xbac61586ad02a2 0xb3c3644145828a)))) (q (q (q (w 0x51417b874305f2 0x245a075c08501d6 0x157c075414592ae 0x13141ac40eb810a) (w 0x163c14784ed0a42 0x90c36187630f02 0x20ec39d87370e7a 0x79c39c8ac70d5e)) (q (w 0x8f409f82d105e6 0x214565839d029e 0x834179415581d6 0xe740a781550596) (w 0x55607580851596 0x9cc39e82430e71 0x556042855f02aa 0x1d0c0d6c35d029d))) (q (q (w 0x21407581550fea 0x2b2a0aac0850abe 0x1cdc0a7885b04e6 0x1d8c143873a83df) (w 0x2bac10681e70d86 0x3ac1ae873d03de 0x2142af8739010a 0x1d0c562880083df)) (q (w 0xa1e2b0872a8487 0x103c147c0c70ece 0x169c34a84730612 0x1cec23486b10d5a) (w 0x7bc20987370ec6 0x157c04281550256 0x159c39c8243010a 0x3ae04280eb0386))))))) (q (q (q (q (q (q (w 0x2fba0aac15110dd 0x1ac42d3812b051e 0x1b9c07580850146 0x90e3a18b7e83df) (w 0x3ac04281ef1771 0x6b62af81ac83df 0x83c53882eb95d6 0x3ae04280eb03de)) (q (w 0x1fb40378b6d03a5 0x2cfc18b87130b0e 0x157c373819d08de 0x21407586e70146) (w 0xbb61678b6883df 0x3ac0f7855f0985 0x2f5c38941ef810a 0x161c2df828f11ee))) (q (q (w 0x157c23785610e56 0x3ac0f786e70146 0x2cfc121812b010a 0x3ac0f780850abe) (w 0x23c1c280828147 0x78c40a8b67003e 0x2bac0a78487159a 0x11bc051820f02e2)) (q (w 0x3ac0f7855f167e 0x59c566401f810a 0x28e06f8802810b 0x26404b804d0281) (w 0x9c405c89a6809b 0x2e628086548133 0x162075c93d108d 0x1dec3854059873e)))) (q (q (q (w 0xa2c0fd41418e0e 0x216105808483df 0x8ec126824b0b05 0x90e48d865483f7) (w 0x152147c879070d 0x11a459640558286 0xe9c5c443598dfe 0xb8c3c182ae8837)) (q (w 0x1fa20ec60b0bf6 0x1c4ba407f82de 0x226003808888bf 0x14642428ab104d9) (w 0x1fc40a744618c5a 0x248c51d44c38ffa 0x134e42186ce8997 0x4821f7c3ef1189))) (q (q (w 0x141aa412180ca 0x145e5fc82b08a2b 0x2b5a28cc49f1361 0x2d4424f84830312) (w 0x148e35585828a43 0x16aa295c355071d 0x237c4654549808a 0x17860db82248acb)) (q (w 0x1d2a305caef09f5 0x1c0a2c4c5890b16 0x114358465381fe 0x1a8e0ce86ee8cab) (w 0x1b9a35ec2c9173d 0xb0c50b46c9833a 0x1b3e1a2804501ea 0x12ec46582a91145))))) (q (q (q (q (w 0x16ac44185d10d3a 0x13042c58a270d62 0x1b3a2d5c345008a 0x33c3ae46b1833a) (w 0x2a2a377c04516be 0x56c3f447218436 0x16d45eb4723808a 0x1594389475d8c06)) (q (w 0x1af40a74565808a 0x24523afc7210ebe 0x1f5446547638956 0x130439c47819146) (w 0x1e3e5eb872a8f07 0x1ed638281310db1 0x1ede02287e10245 0xaba3dcc7d10565))) (q (q (w 0x1e7c38447c981fe 0x1b140ad86b88f3f 0x1de0b980768fab 0x121a3ebc0451859) (w 0x1cfa18fc31f02e6 0x56c37b47e98f06 0x2f9c39f47f18e82 0x1ab602286ac8fe7)) (q (w 0x2f2a400c0451551 0x253c13548038322 0x29f406f800a9033 0x89c3df484784e2) (w 0x5c42b5827104e6 0x48e02281228f7f 0xfea093c045024d 0x11409243fb808a)))) (q (q (q (w 0x4a60228128824b 0x10b2218c0450861 0x1141ff442d808a 0x1006022840087ff) (w 0x10ca1fec04507f9 0x1141be4433808a 0xdee022837a86fb 0x20ca1c0c0450701)) (q (w 0x1142ec4833808a 0x216602288f28bb3 0x161a307c0450c1d 0x1144804587808a) (w 0x1abe02286ae90b7 0x23ea436c0451205 0x1144b74875808a 0x10be022842e90ef))) (q (q (w 0x1dea43ec0451295 0x1144dd477b808a 0x22a602289c0911b 0x2d323e5c0450f95) (w 0x1142fe48c1808a 0x17d602285f48bfb 0x289a467c0451609 0x11425948db808a)) (q (w 0x2276022889c8967 0x2ea2275c04509d5 0x1140a948df808a 0x23860228bd282a7) (w 0x1faa333c0450ccd 0x11435047eb808a 0x239e02289368d43 0x301a0e3c045038d)))))) (q (q (q (q (q (w 0x11447448f3808a 0x1a9e02286a691d3 0x1ef247bc045174d 0x1143ce47bd808a) (w 0x1e6e022879a8f3b 0x70247dc0451895 0x11453641c1808a 0x240e0228c249203)) (q (w 0x3aa00fc045003d 0x1140a040eb808a 0x23fe02288fe8283 0x1a7a022c04517d9) (w 0x1f0458f849f09a2 0x241600d8a7e8d3f 0x28cc485c4ab1459 0x11640a584ab053a))) (q (q (w 0x247e31b83fe922b 0x146a49bc237029d 0x6743ca48199032 0x252e09987e2927b) (w 0x253e1868aaf0701 0x21924abc1330d75 0x219655c8911000a 0x2aca4aec01d02f5)) (q (w 0x1f3c44782ad0ad2 0x11a40ce87a70baa 0xac43e6842e8ad3 0x77c5d181e08f9b) (w 0x1c7457d86f092df 0x16fc09249758e5a 0x1afe03086be931f 0x49a23cc15108f1)))) (q (q (q (w 0x94c29f499180c6 0xa7a4ddc92b0f76 0x6743e549c184a6 0x2f0c37347cb868a) (w 0x2d3c171827303ce 0x2b242ac49d585ca 0x1d6c09249fb8526 0x2c322d8c0ef0b62)) (q (w 0x37c41649fd846a 0x285e0708a3c905b 0x12540de8af909f5 0x2441124a19910e) (w 0x1dde3bb84ac8123 0xe7250dc0ef0249 0x2edc0934a278322 0x2c7a519c061145b))) (q (q (w 0x39251dc2931592 0x73251ec0050012 0x6042494a458302 0x73c04e8033002a) (w 0x1fb4093812503a2 0x23d2019c2450b7e 0x134453343cf879e 0x291e29b892a8927)) (q (w 0x6e649a81b911e1 0xb9252eca451701 0xce30682e70066 0x7a530c5bf0b0d) (w 0x1fe442d497192e2 0x25a6004896894cf 0x21b219dc33b004d 0xfac2ab4a69833a))))) (q (q (q (q (w 0x120c4d7818b060e 0x7dc3ab4a6d894e 0x29ce03e800a8eaf 0x39253ac8090865) (w 0x18fc2194905920a 0x2c3c0ee463f8a1a 0xe2c02c804894fb 0x22143f7899880b3)) (q (w 0x22160b884868fdf 0x1c2a53fc3b90865 0x18f421949cd939a 0x19ce33984cc8c7b) (w 0x18aa545c1d10dcd 0xec02b498f931e 0x1b0a02bc38b012e 0x15dc1bb48d391a6))) (q (q (w 0x1f4c0058a91869e 0x234c3954aa98bbe 0x2041c5834d155f 0x79c3d48aa90012) (w 0x6dc10386e70bbe 0x13c45b08307029e 0x156443c84a90956 0x2d840a74aa98aba)) (q (w 0x12a4559c4d10aaa 0x1b6255cc7d315c6 0x1c1a16fc2df0576 0x1a5430182df139a) (w 0x1ed446085b90b6a 0x25f422b805b0612 0x5ec2b8858310de 0x53c149824f0ac2)))) (q (q (q (w 0x9cc0f385df0442 0x13dc2a7848913e6 0x64455c8307099e 0x204c55488790fa6) (w 0x15c63d488d285bf 0x81c37385610e56 0x157c3e981e705be 0x12a45d842df8fa6)) (q (w 0x21e416f84fd09f6 0x1c1216fc7d31026 0xb7c4e6c7390b26 0x15fe2bf87d285bf) (w 0x10341fa80a90181 0x17ae30c85ea8183 0x1c1c38586630dd5 0x1b9c2048a0b0bd6))) (q (q (w 0x1c122f5c38503c2 0x77c37385710c32 0x17ac207829f04ca 0x1584395857f0182) (w 0x2aec24981b50362 0xc0c127814f09a2 0x9cc46b854309ba 0x291c2af85370ab2)) (q (w 0x1f4c16f89cd1026 0x1cec33186f28183 0x2b34373857f8e6e 0x177c149800b02f6) (w 0x134427884ef029e 0x13741e483e50b06 0x9cc46b85550a86 0x291c2af85370ab2)))))))))) (q (q (q (q (q (w 0x17ae3e989cd1026 0x1bcc234865b1511 0x155424487370e76 0x196e063855904e6) (w 0x11a448089190b71 0x2aec39b873b0db2 0x196c149814f09a2 0x103420580c70612)) (q (w 0x12242af80c10bd6 0x291c2aa88d70ab2 0xc0c4e688130a6e 0x2a060c7d305be) (w 0x1e2c14780418082 0xb7e20380e101be 0x160c1ec8a9d1855 0xa3c20889e9069a))) (q (q (w 0x53a32dc87909ee 0x1f4c2c1849313fa 0x27ac4604919939a 0xd9e22b844b06ce) (w 0xd9c48c81fb04d5 0xc24239865f0b7e 0x1f4c39d84690cb6 0x26b44f987370842)) (q (w 0x12ac2a9854d0912 0x273416f887909ee 0xb7e3e9855f083e 0x1cec3b387e51511) (w 0x33c2b0855f0e56 0x1f4c16f85dd0de6 0x14bc13f89a085bf 0x2a240d58245076e)))) (q (q (q (w 0x21fc159850d0a12 0x16e43e788610b46 0x1d9c234822f0b6e 0x33c395870b01fe) (w 0x159c37585610abe 0x16bc1d041ab8fa6 0x1e2c20887ad04d2 0x11cc23a830902a2)) (q (w 0x1d9c0fd87a08897 0x112c32f85bf06ce 0x81c0a789fd07b2 0x1c2c2b884690dce) (w 0x10842b0855f0e56 0x12ac2a9848903ce 0x27cc38384f70356 0x107c43c87d309f6))) (q (q (w 0x1ea416f89ad139a 0x26b426785430182 0x204c06089cd0fa6 0x21e429b85548183) (w 0x2d140d241ab89ea 0x1f4a0d7c1af03f7 0x204c0d789cd0356 0x235c0d8814e8357)) (q (w 0x1f320d7c559049e 0x1b641dc82bb01ea 0x157c38282df8e76 0xd9e21f87d30332) (w 0x694002807d1621 0x12641b3444b8346 0x1cac060871f0746 0x160a1b3c9cd0fa6))))) (q (q (q (w 0x112c2d7c4d10362 0x21e429b8a4706ce 0x204c06087d3139a 0x12a41aa891086cf) (w 0x13ec27e8b45099e 0x6ac1b389cd11e2 0x6ae40980c10fa6 0x67434a86970dcd)) (q (w 0x11a435986890b72 0x2aec1b3c73b0db2 0x157c2ac824f029e 0x6ac27c84890956) (w 0x1cdc39580c10e3e 0xc1c29b8585148e 0x204c1d187d3073e 0xc1c29b86ab056a))) (w 0x1f4c40983a3073e 0xbbb 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,86744633874415642458054670),(1,147885521977350),(15,136352395354240),(25,130870942632526845019684878),(32,111610229284998),(34,1288072927291637782),(38,62871226962398280093360264),(39,584374196584054767858239045771),(42,544755279586764162646475440272),(43,586846450401634976841080094856),(44,40047192331988312521137636160897663115),(56,23575750664013640577925126),(59,1040428282691068039),(63,932345739924816007),(66,1085468127255666827),(68,8929206034605582499975),(72,72543260780689007853240461),(76,1089987120582672534),(81,986407080079843475),(83,34457448275268036261675048),(85,8117414157133615882380),(87,113809051181102),(90,1634898480936575074),(92,69519986919880963575038067),(96,968387732224213121),(107,15090724729618744590346),(109,9187573055923462799573),(115,14362787991),(116,12618090910408166268998),(117,4722659247634904252433),(130,1630441611157323850),(132,14631010459),(133,3383607),(144,563012081130266641),(145,157232310468630),(146,157232310468622),(147,157232310435854),(148,157231907782670),(151,86447125308448151752818735),(156,10470162465),(160,73148498453720473360924710),(162,8486331036855090684078),(163,222104838832168),(169,4722929463062992117802),(170,96216798019623),(172,213858702778378),(174,31131758528153741401669642),(187,69823804979453883109982342),(195,7627077366491404415415201427030088),(213,65894427094787820006539393),(214,9334921796642510594220),(215,1121530462130905259),(220,1121528813870252205),(221,544755278406032920444406988938),(224,10552519474048621871126),(227,562999985562837024),(228,3288653839),(246,1819489987075645487),(247,96718788480624495413166097),(253,114363102232747),(256,33851841631294956146851856),(272,7084382987553988771984),(273,8855504605810728960144),(289,73148498539319109830754438),(291,297140974715081595626671513649),(323,2072666),(327,1085484072322023622),(354,11806479223652350337056),(367,73145767885217261785980970),(372,1035947771532460059),(373,9334921796642242158764),(374,1139516820207960209),(383,162183602864200),(392,8966158069548157690003),(395,74962330121229603585056975),(397,968391031765778567),(399,1040455773166362759),(401,4908912642396202648349303235002568),(408,995413729243398294),(409,8597218685024632193230),(411,8855486620551492485288),(413,119308287025286),(414,15637487750),(420,190221619183627),(425,130305953980587),(428,896330855206393167322034995242),(429,199018182058061),(430,1089977224978096297),(435,4908778930362635882655728811040828),(441,1085489020795486384),(445,1504246261309063238),(446,1504246261309063182),(447,1504246261309030414),(448,1504245711217672206),(449,576949579437753854169768378502),(461,73450730016758360065032392),(462,1089972277175771305),(464,98416425255046),(473,27506272503542194532073478),(477,1135039612819579088),(478,869295894897623197),(487,8523382168583599734931),(490,65894427117316265315844242),(495,921139219441970303187357696050),(503,623997044361407791259945992392),(509,1540279456911474758),(510,1540279456911474710),(511,1540279456911376406),(512,1540278906820018198),(513,977399330801049742),(522,1824024375511933004),(523,38688983926947801589170246),(525,1085487920612253835),(526,1059731987519132603201716748314),(534,1558296054712647754),(535,1558296054712647709),(536,1558296054712582170),(537,1558295504352788506),(538,8043712772873949134986),(549,1035945575932330155),(550,1040449725315334286),(551,14020102025498824507437),(552,121510733349021),(556,139104932995265),(557,9187568539678377894089),(558,576510785384349713),(559,1089971726882881671),(560,330794342172799683370721218246018749218966),(561,14020088512500852465756),(562,576504186167099414),(572,891425033308082321392344514600),(585,1139543210836074669),(586,869295894897729693),(587,869295345544462493),(588,139103053611165),(589,36271648864101102147436584),(590,1085495067438227601),(599,76171477306276163790143656),(600,1040437629077020841),(601,7708172342585058572317944185184282),(609,7121253956603356496011),(612,72542670448848202592682128),(613,1089998118584770729),(617,94907392157221485462020122),(627,13577366650333306880080),(629,68727060693040),(639,8892393620597372199057),(650,119860459298951),(651,94908720547991817959211050),(652,75264524642109967430238414),(656,76171514199764864320585902),(657,626472924513770026206316077244),(660,100949475365900790123339790),(661,8043712773423704948874),(664,76473745663680668939780263),(671,1135041812513841332),(672,1135043461982617785),(676,3383424),(690,927811898157260826),(692,319426313310706103291511955470),(693,1040432681274695830),(694,11806479192864816627729),(696,864770299399634991),(703,73148498408680081859215407),(704,134702590951592),(706,9187577559522083479729),(707,3539072),(708,136355549028477),(711,13577348635934797389872),(714,213856219643910),(715,8486466158039661658246),(716,216055242899462),(717,213308745809960),(718,222652312666118),(719,224851335921670),(720,224853617901608),(721,3449143),(722,316946806048744554688024018976),(723,3514655),(724,3547451),(725,563012082003042383),(726,75264524651099022461124785),(727,9335151512112028033195),(728,38688024520588092078432270),(729,3514641),(730,3383583),(734,136352327213111),(735,3547423),(736,216057524879400),(737,218256548134952),(738,3187043),(739,3186983),(740,1139547611231617208),(741,3252597),(744,3514715),(745,316932297315451575566866841614),(748,1771099121151471960078),(750,4888600521626886928534618271514753),(751,972895730972352647),(752,8855301943827094438029),(754,36272091640008663909163026),(755,316949224343213723158590046230),(756,139104396050625),(757,534855084593351913808546201729),(760,3547447),(761,455617247536043656621511278624),(762,70372771119130),(764,96768432914478),(766,563016481593065532),(768,15906513073),(771,132505178595344),(773,1085481871218172070),(774,3547457),(775,576491542320398358),(776,3615976219646072840234),(777,218258695880776),(778,869290946961080477),(779,224306009833544),(780,941366125936386095),(781,2213861520664204460058),(782,270243468587352078),(784,3023183),(787,3481935),(788,3514703),(790,1040455773166624934),(792,27506309415048039130251290),(793,3449175),(795,3514711),(797,3383643),(798,1292583126337929242),(799,34760233285631686878838810),(800,8523206506205483950226),(801,1396163716999209010),(802,3431499767861029175324),(803,3318109),(805,1441220604597829680),(806,2941263),(807,1288077325875019802),(809,119859652853787),(810,3506304),(812,106114683740217),(817,36272017844035615310929967),(819,576487143736950822),(820,2973999),(822,8892375597952793968813),(825,307042983687456023622700843014),(829,869291496649851040),(830,13651113095329869389879),(831,414381198799011862),(833,8855432564711244300430),(834,287236849347309189185243791398),(835,4280162598438304145455),(839,14362787863),(841,1878064824006098994),(842,3449191),(844,12322888962033217830991),(845,1179681),(847,616567288468577138173910843565),(848,70372771053594),(849,409853957524160526),(851,508942496047685664),(852,138554371612844),(853,9187577559523492823249),(854,3440768),(855,3473536),(856,4612100399626187038749),(859,1080969473349263407),(862,1121502422235349149),(863,963849490866233359),(868,1425451),(871,4612100399626186997789),(880,11585690321745607589935),(884,1080959577744744497),(887,4722659249834464378906),(912,1121528811319795872),(913,4722830383870988599310),(914,74962256293718162583183510),(915,1049435481946030249),(916,623996742093027874254821384364),(929,1139516820879220896),(932,9298249016208954138736),(936,95667176218673),(937,14832836817),(938,113813011112078),(939,1360149213027319825),(940,1396179110161997862),(941,2629919),(942,1445705513466978336),(943,1121528811319722141),(944,2941231),(945,1121528812863414441),(946,1035913683047817277),(947,157236269940758),(948,932357836364963985),(949,3449209),(950,3383599),(951,76171477306276163790168236),(952,3088695),(953,13872528070710125060161),(954,1135040712867545135),(955,8855486620552029077654),(956,3481959),(957,576523981134807078),(958,1035907085977903119),(959,172631714578461),(960,37783101241499018867474458),(961,16107151469),(962,599232499923529774631753007250),(963,9335174029561080512725),(964,119311240405195),(965,977397681265098894),(966,11142189231282564939793),(967,1288149345497374752),(968,116562259992721),(969,117112015798416),(970,11142297321521979711530),(971,73148498413213370851410063),(972,11806425149669892284448),(973,981870489263931406),(974,1734183115005916004366),(975,1080969474155085885),(977,157236269940750),(978,127008760782983),(979,166029477404686),(980,12886081569),(981,11437526296992653131814),(983,8117553796212875042955),(984,1277985),(985,132506722082992),(986,12886179873),(987,2066283055127843782678),(988,157783274373146),(989,1121528813870317752),(990,1771099123350495248398),(991,4685689757393953524971057843535898),(992,1121528814205984944),(993,14697373757),(994,1044962122311065775),(995,559606930624056423382736355374),(996,172629432959026),(997,3357667752819258941454),(999,3416379),(1000,2580767),(1001,16913006721),(1002,8486322008206566809616),(1003,3394610780561505206286),(1004,3099395317540793450536),(1005,1040449725382910154),(1006,3481903),(1007,1396217593001721878),(1008,1292563883072208918),(1009,396364600662294542),(1011,8486326530506415587462),(1012,16913399917),(1013,4722830383871055749134),(1014,3547439),(1015,284757342233196325944519417870),(1016,8855473083357954695207),(1017,16913399937),(1018,1139516820342284448),(1019,1040432131183337622),(1020,3416445),(1021,136352328237113),(1022,106114953126063),(1023,213310893555784),(1024,544971292731113504),(1025,76473745663680668939722921),(1026,1085473625686343855),(1027,1117027414004408500),(1028,3416411),(1029,1139547611231748312),(1030,2744607),(1031,16913465473),(1032,16644964481),(1033,16644571265),(1034,1139543209829310624),(1035,7674777888649368436870),(1036,604188189753717388217981264050),(1037,1040450275608510671),(1038,1044962120432017583),(1039,1040432130981970062),(1040,8929260079443331440723),(1041,138548934615101),(1042,1135039611141693582),(1043,16241188963),(1044,14631010331),(1045,9334975834338937225364),(1046,972895731307700371),(1047,9150670557827942449320),(1048,16443138194),(1049,70370891841550),(1050,132505715417264),(1051,8855369510467901980814),(1052,8855414550312466382990),(1053,3481969),(1054,138553096110173),(1055,131955691233424),(1056,1040445877024571527),(1057,1414199005625425946),(1058,136351858475181),(1059,7932924208295196278922),(1060,9664061455),(1061,3449203),(1062,1121528813870399654),(1063,981898531508961418),(1064,1135039612819210412),(1065,8486484158686758821927),(1066,11622025295916583190588),(1067,1414199006162493482),(1068,157232310493206),(1069,3408000),(1070,2029371555880986820614),(1071,1918659564040838266886),(1072,3416435),(1073,166029410222094),(1074,69521389070624137638699208),(1075,1049465171377447046),(1076,936862532081139847),(1077,13651153631026661179442),(1078,70372099964954),(1079,96218408665226),(1080,1035947225669755014),(1081,1666395641519857714),(1082,70370891874326),(1083,68723839221802),(1084,132505379938511),(1085,1121528814205796553),(1086,68727060889680),(1087,1414193508939915290),(1088,113259361722383),(1089,3481963),(1090,1040455772025577647),(1091,103915594293390),(1092,96218677321870),(1093,1630362444843573295),(1094,576524531696156754),(1095,3416427),(1096,73148498440240468388593832),(1097,1103514963975757970),(1098,1085473625686335657),(1099,11806492703664302719005),(1100,4280162598437968822346),(1101,203965984227370),(1102,70372771119151),(1103,108208048306936699987705926),(1104,1630371792168960047),(1105,1711436585461579836),(1106,8486470663288824971398),(1107,936862535235461255),(1108,157233853997082),(1109,106115020226720),(1110,1040449725315760270),(1111,864776898751234109),(1112,101167351849095),(1113,1085485721589465289),(1114,1085497268072095913),(1115,968389382498336903),(1116,111225898279992691517685777),(1117,1116998273120690314),(1118,121510196502728),(1119,623997044361407791259610415304),(1120,1288149350664634382),(1121,1035933475129811008),(1122,9187577558973267247304),(1123,233653469265962),(1124,9150454358654328406176),(1125,1558296054712623130),(1126,136905573728361),(1127,19193585693),(1128,106115221528736),(1129,648568377342025760),(1130,119310837670039),(1131,136905573990569),(1132,157236001505306),(1133,28455182449),(1134,113260167282715),(1135,563012080190742560),(1136,576523981134839850),(1137,127007620407462),(1138,157783945461786),(1139,576504185160384529),(1140,252231819058216974),(1141,138554371711148),(1142,1085497268139204777),(1143,1630371792168960074),(1144,1121528813870252208),(1145,4464621008333423632416),(1146,1040449725517127830),(1147,576523978249003034),(1148,1292563883072307222),(1149,1288149350664634390),(1150,1035925232752582790),(1151,70374851346454),(1152,19193372694),(1153,7600761190282103619606),(1154,7896030718498174066834),(1155,114363102478471),(1156,932356186828890247),(1157,1121528812863496361),(1158,1139547611231748280),(1159,8486475169637500305608),(1160,8486466158589753508040),(1161,109413756493959),(1162,1121529364297031849),(1163,8486331036855090659496),(1165,1035943925054292115),(1166,13208413754460270772294),(1167,1932092624492609558),(1168,1121523315976634537),(1169,1040455771153162409),(1170,1121523315976364201),(1171,8560329705974331457736),(1172,1040455772629491847),(1173,1121530463808970968),(1174,172629432877103),(1175,1080992019110232231),(1176,190221686366282),(1177,9150553451042149302470),(1178,1121528814205984976),(1179,1094475326778867880),(1180,1288072926284955665),(1181,1121530462130938039),(1182,1360143716006101039),(1183,8486488679886492393677),(1184,2914918868503589240846),(1185,8523377664984039940300),(1186,981899081869263046),(1187,1135039612819472588),(1188,106114483200145),(1189,396364600662171662),(1190,797207507151290400),(1191,31435871780660140250316814),(1192,3099395317540793442344),(1193,9298280541963484373200),(1194,229255422951498),(1195,105562780467233),(1196,869295894763380881),(1197,106114684551229),(1198,1035927981128999055),(1199,2941275),(1200,136902151184556),(1201,69521130771167260804972683),(1202,69521278372141998269890760),(1203,106115489013809),(1204,96768768565387),(1205,101167351095319),(1206,34760602274561305340469327),(1207,8597218666330316988586),(1208,1044953873759264896),(1209,66498742345067554189582476),(1210,7261672156419722481872720093634607),(1211,128457260727661745998151750),(1212,16644776141),(1213,37480832969660159670714408),(1214,8929206035155875692742),(1215,1085494518957547718),(1216,1085494518957662409),(1217,1085473625686147217),(1218,133056478109894),(1219,1121523315976626377),(1220,132506990485703),(1221,132506990485680),(1222,1277979),(1223,184170345349134),(1224,1288072926284922897),(1225,127008761258150),(1226,1040450275608019079),(1227,15200693613226860347424),(1228,103367400792108542938767439),(1229,1089990971021205705),(1230,11806492736650255728672),(1231,1135039612752363721),(1233,1121502422705299632),(1234,8560329705972183711912),(1235,1089971726278901906),(1236,136905574121529),(1237,9187564032779745624237),(1238,136903762043084),(1239,1121523315976560841),(1240,8560329705974532849870),(1241,9298280542513307295960),(1242,9298280542513911234761),(1243,1441220604597764128),(1244,1139547610493149365),(1245,76171514204273961841918163),(1246,1121529912375042229),(1247,131957301805227),(1248,1103487474238668968),(1249,119311374590152),(1250,100065692762251),(1251,1080992019110232241),(1252,1044962122311327951),(1253,8486479672687237652682),(1254,16107700353),(1255,9187564044322335940742),(1256,921139219441970303187357958226),(1257,9187564045974489211056),(1258,792351447360810974627047637024),(1259,1139516821281800360),(1260,139101174472872),(1261,1842034374364004401),(1262,1288077325875019790),(1263,34456489031063754745643026),(1264,819750800968704143),(1265,1139516820946133137),(1266,1121502422705299616),(1267,297140974715045566830726447156),(1268,121510599155912),(1270,1040445326933483655),(1271,972895731106373779),(1272,1135039612819472587),(1274,9298280541962209190092),(1275,1121528812326559913),(1276,6973661989615036383370),(1277,1121515066753458342),(1278,968375087236817043),(1279,7261726632732959085979889155498082),(1280,869292046606934172),(1281,199018181902347),(1282,1040455772629557383),(1283,1044962121035997319),(1284,1089990971155439762),(1286,130306356682952),(1287,131957301878956),(1288,12618090910408166268950),(1289,1612351895497400358),(1290,111225898316026437949849648),(1291,972895730905047175),(1292,596745436580047717321472843937),(1293,157232310493198),(1294,119861331747017),(1295,1085495067438088337),(1296,1139547609419415733),(1297,2974031),(1298,8892375600151817486536),(1299,1089971727017304233),(1300,1121528813870399686),(1301,981890277185249344),(1302,1771099123350495215630),(1303,205060126621702),(1304,9298280542513306992820),(1305,1771099123350495215633),(1306,1121523863249158325),(1307,199018853187629),(1308,14020102025498287898653),(1309,9187564043223428407462),(1310,14362534027),(1311,136351656190009),(1312,65894168840374084862853258),(1313,968387729405624455),(1314,11142090152090762821673),(1315,9335174030110903435477),(1316,1747432393037717551),(1317,222657211752454),(1318,1441222253865246752),(1319,1085463728873414798),(1320,1085463729074946190),(1321,1859803),(1322,932356186829086859),(1323,8486322025257252274310),(1324,96768768704678),(1325,1044962122311000233),(1326,6125540257300004097690147737665578),(1327,932341891634348177),(1328,2351232),(1329,1049465169229701254),(1330,1040428282691272873),(1331,3121280),(1332,70372100005914),(1333,8523413693231168536710),(1334,75264155684705546628858025),(1335,12416573609),(1336,9335169526511208620205),(1337,932341339932188806),(1338,1878051077896093722),(1339,1504252308690165830),(1340,968388282986668167),(1341,118209782145162),(1342,5050924178590775604089392517693582),(1343,12765664862997775466522),(1344,113811198722191),(1345,1121523865061097589),(1346,133056410730662),(1347,9298248963432396005392),(1348,1396179110161997846),(1349,1360182748199043086),(1350,1794172),(1351,133056478109862),(1352,626471715292653880462520975499),(1353,1080992019110371495),(1354,9187577558973266985127),(1355,623997044361407791257462669479),(1356,130304208887976),(1357,6789226075725338370219),(1359,111225640025577860217970735),(1360,26599578134329822517215302),(1361,2629760),(1362,9335174027362191507637),(1363,1085482423054246044),(1365,132505379938449),(1366,72845418435105021737836700),(1367,981863886825578528),(1368,131957033476281),(1369,5132066196709962170061774134771841),(1370,1121523315976298665),(1371,1121528812594897041),(1372,616566985314676953786736771201),(1373,9335151509361906786461),(1374,1121502422369714342),(1375,1117024664621293736),(1376,16643727447),(1377,869295344739156113),(1379,16644751449),(1381,1139516820946280621),(1382,96768768655499),(1383,1089972277175812262),(1385,128104850071694),(1386,569518312424582741825109966982),(1387,1135044011469701289),(1388,127557711626329),(1389,1085473625149415592),(1390,927841582420713487),(1391,1396163716999208998),(1393,1121528814205788361),(1394,9150454358654328373421),(1395,128106460790951),(1396,1139516820946329776),(1397,1139516820879220912),(1398,9334921796642242134184),(1399,130303940485286),(1400,15906463915),(1403,106115288719532),(1406,96768767614991),(1407,8486470661086043488339),(1408,1139511873076887718),(1409,73148498417721920294600872),(1411,1139543212446687408),(1412,8523413690482456576143),(1414,968375087236792467),(1415,75264635363083714307678375),(1417,626472924365961866642592178343),(1418,75264635363083714307678358),(1419,9150666051479267508390),(1421,126458535051366),(1422,936862535235526801),(1423,1121530463808970936),(1424,113259362263121),(1425,828762948898177171),(1426,1121523862846480534),(1427,106115490054177),(1428,869293696008708268),(1429,12618662937388286410774),(1430,1630356947285434410),(1431,1135039612819472525),(1432,1085473625417834557),(1433,62871780364736984255660168),(1434,8929273571555952459945),(1435,117661100073106),(1436,74962256293718160435437736),(1437,9150404784419448447030),(1438,1121502422705234089),(1439,1089998116370178217),(1440,977390530680995974),(1441,1040432681274720431),(1442,114363102224523),(1443,1121530463204679852),(1444,136901614297260),(1445,16913219699),(1447,96718788444595699669393440),(1448,75264524642109965081100456),(1449,1035947768780972122),(1450,172627352502319),(1451,14630379595),(1452,14631419979),(1453,1139547610493198520),(1454,1139543212782157992),(1455,1441222253865304119),(1456,134703060787329),(1457,13824811023),(1458,1572897),(1459,1139543210835968173),(1463,6936696433977169379421),(1464,76473413397076021429518480),(1465,15975425339125202829350),(1466,828762948831068275),(1467,222109000056931),(1469,10847144907794660253719),(1470,74962256293718159898493070),(1473,1040445877024596103),(1474,233653469462570),(1475,932341891634380939),(1477,26105569286),(1478,76171514199765414411894955),(1480,1950121864328568870),(1481,9187573055923462774873),(1483,96768768655375),(1485,1139547609419489461),(1486,1121529912375124149),(1487,1121502422705283232),(1488,1085473625216540847),(1490,162181455118376),(1493,767614100285683728870908674075),(1494,234211372563652614),(1495,1360184397399408654),(1497,9335174032310597722319),(1498,222654258888719),(1500,1139543209829392544),(1502,68723839205408),(1503,777460801270943853281802534952),(1504,576496490458251296),(1505,1040432681274704047),(1506,623997044361407791257462661287),(1507,1139544861981777981),(1508,2072803),(1509,76473745663680668939780273),(1510,626472924366146514227314466984),(1511,13429788193594314154028),(1512,1010270902270517682980094640178),(1514,103916131229862),(1516,2398310943704054120463),(1519,1085494517682217105),(1520,66497856824778177679360139),(1521,14314966166514163875880),(1522,1121528813870096557),(1524,1121530462466654392),(1525,1121528812259319953),(1528,70126220951324129169359015),(1529,132503232192657),(1530,9150404794861318774800),(1531,1080983767806246939),(1533,74055635715979087561023695),(1535,14631002247),(1536,1139547609419653304),(1537,409863303372996625),(1538,626472924107829046800597549225),(1540,927827291252809756),(1542,9150512902143969075257),(1543,13651108582384393183287),(1544,1135039612819316912),(1545,1121529913448792245),(1546,9335174030110903369933),(1547,1085495066498629805),(1548,98967926169768),(1549,13208386727914703872047),(1551,7600707145441737048111),(1552,1080963428250927248),(1553,1139543209829400749),(1555,1139547609419407541),(1556,1121502421430018193),(1557,1089975026022015142),(1559,138553095847963),(1560,3800425643785433907214),(1562,72845418453126567274324129),(1563,119860592492571),(1565,869295894427836561),(1566,1040450275608486038),(1567,8523373161384681005198),(1568,1135039612752240809),(1569,9187564043225643098295),(1570,616568195125877223662843969680),(1571,623997044361407791257462694068),(1572,1035937327380496551),(1575,986402131471908998),(1579,8117553800061904306330)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2387278,get4 s2387278 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2387278 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10fc24c819d05bd 0x14dc355855f0b06 0xe8c3e9839f060e 0x42405d800a85bf) (w 0x74132826300fa 0x2ee0ef81e112de 0x2ec37382df0e09 0x160c24c83e507e2)) (q (w 0x17742ac86ab0aaa 0x30438f81ab0b0a 0xc1c52385370e56 0x1f4c40983a3073e) (w 0x133c25489648177 0x6ae27d88f109fa 0x1f4c249824f029d 0x153c432858284c7))) (q (q (w 0x6ac254849f09e2 0xf965b0855485bf 0x98c16f8ab309ed 0x2ec4fb87d30182) (w 0x209c25c43f19026 0x15722c2c19d0e6e 0x25ec34345dd89e2 0x1cec379827904ea)) (q (w 0x11a444d8c0e8cb7 0x67432d870b0dd6 0x81c3738b030afe 0x147429c814f034e) (w 0x1c7c39587370ab2 0xcfc4b1835506ae 0x24d427b89110956 0xfc42e485dd15c6)))) (q (q (q (w 0x159c26e80bb0356 0x204c2a180c10fa6 0x1a3c20040bb939a 0x1776347812687e3) (w 0x2ee3e985610175 0x98e40989f704c5 0x287432dc5610fa5 0x76454746878176)) (q (w 0xfac58f82210abe 0x24d40dc84cf060e 0x24441c581ab093e 0x2ec34388130cb6) (w 0x1202344c7d30182 0x1f4a34bc49f1792 0x1d6437946ab8abe 0x160a359c2730526))) (q (q (w 0x1acc0a784d117ca 0x3a40a886390be2 0x11bc39d8a6d0906 0x2c7c34b83090d56) (w 0x30438f8413093e 0xe7c3a9865b0e56 0x2ec43c83eb0fa6 0x13e424483668d2f)) (q (w 0x160c55d82b5036a 0x1a1c3e984d10b5e 0x196c39580c10e3e 0x1ace39b80bb07d6) (w 0xd9a00bc017145d 0x160c15a82d30896 0x12ac27784f5029e 0x1c7c3e985570912))))) (q (q (q (q (w 0x64458343678e6e 0x1e863e9824f029e 0x53c00e829302f5 0x1eb65378aef03c2) (w 0x1eb43738b490afd 0x1e842c184f30896 0x1acc1b382730aa6 0x196c395854309ba)) (q (w 0x1a5c43c83eb0ea6 0x1f4c06080bb0d12 0x27343e9855f1026 0x274406580168897) (w 0x18cc4258a1101d2 0x154c3d040178772 0x12dc25f858306ce 0x1acc23480170cd6))) (q (q (w 0xd54014855f0e76 0x1e241cf83db07d6 0xcfc20987d30ace 0x1c7c4e688130b22) (w 0x1cdc32d872b0182 0x1a1c05d844b13d2 0x270c1aa40178e0a 0x2ec060801712c6)) (q (w 0x5e225865b0d0e 0x1cec1dc80ff0c61 0x133c4a283090abe 0x1c7c3958697126a) (w 0x3043e98813139a 0xcfc32d80bb0826 0x273200bc0170896 0x15fa05dc017074e)))) (q (q (q (w 0x24d42ac829304e6 0x1b9c409814f0a86 0x13dc0c982170422 0x5c2bd857709f6) (w 0x137405d87d30abe 0x98c2c140c1939a 0x85c0a78b610ab2 0x204c5f587d309f6)) (q (w 0x273400b80bb0182 0x9442f583f48197 0xc1c2aa855905be 0x133c2be8575029e) (w 0x2fac55c80cb09a2 0x158400b80c11026 0x3064e680bb0fa6 0x26e44d288830b09))) (q (q (w 0x84427886350dce 0xc2438f81ab01d2 0x133c0a78945135a 0x11bc05d84bf09a2) (w 0x158439580c10826 0x2fac3e9855f0e76 0x32e4e680171026 0x26b443885151395)) (q (w 0xc243c54263928a 0x1a543d3847300b6 0xd9e338866b0fda 0xcfc1bb808b0715) (w 0x98c1828367097a 0x1cdc3738469033a 0x24d40f382110912 0x1cec06584fb09ee)))))) (q (q (q (q (q (w 0x157c2b080171026 0x3044e680bb0fa6 0x6743da87bc8117 0x1cac373805b01fe) (w 0x12640f382110716 0x2874045837313d2 0x2ec2b089cd0182 0x1c4c00bc7d3002e)) (q (w 0x12fc4bb86348117 0x11a4186896d1332 0x184c1cb86c28177 0xaac465843307ba) (w 0x172c0a7823d07be 0x1b9c33a8211040e 0x2cb40cd819d099a 0x1744447886114ee))) (q (q (w 0x11cc32e86570c52 0x204c2a187d30ace 0x22c1a289cd09ba 0x8c431f40c188d2) (w 0x66c33940cb877e 0x2f1c4654263833e 0x16a42e882ab8562 0x98c59686710cde)) (q (w 0xd9e1a285670196 0x184442583e10a0d 0x1ffc59683b70cd6 0x40c080859504c6) (w 0x304185830f06ce 0x273426e87d30ace 0x2262060c4690116 0x212c21589d107c2)))) (q (q (q (w 0xaaa1b3c4b70cd6 0x32a081c103033e 0xd9c21640cb8202 0x1a3430b83b70866) (w 0xc2c08180cb0b3e 0x174423a84730032 0x19ac33785a90d2a 0x12ac06084b70ce2)) (q (w 0x13ec27b84890a9a 0x1c7c4d68357099e 0x1f4c2b384690176 0x204c2a189cd0826) (w 0x1cea05dc08b068a 0x1cac05d80c18abe 0x1cdc3e985610fa6 0x26b45e489b08177))) (q (q (w 0x2ec24f8935099e 0x273440980170fa6 0x56c11786848177 0x22c03286c28203) (w 0x15843e5872a8207 0x79c1c8808b0fa6 0x1fbc39542ab8176 0x157c2b087370e76)) (q (w 0x273440987d30f82 0x222a1b3c3910116 0xd141be8623111e 0x12fc1c8808b0e56) (w 0x2aac20f871f06ce 0x273420982ab1026 0xd9e3e985610176 0xdde2c1854d0f65))))) (q (q (q (q (w 0x6741be8a230979 0x1cac0458469068a 0x1cec3e087370cb6 0xd9c1d6855f06de) (w 0x204c00b87d30556 0x2ec19a8391139a 0xc3451487368557 0x1cec1dc8aa10612)) (q (w 0x1c7c1c884130abe 0x1cac1a28813083e 0x1f4c05d8aab0ac2 0x11ba1b3c08b139a) (w 0x40c1b3c3670d56 0x81c0a741038556 0x1f0455a8aa50557 0x273440987d3093e))) (q (q (w 0x82c552814e877f 0x204c3e984f5040e 0x193423a442b939a 0x77c02d815106fa) (w 0x13362d788870897 0x2b32225c44b03c1 0x6640d28b2d016a 0x1cac1a284cd0896)) (q (w 0x12242a6856108d2 0x1cdc215837709f2 0xdbc39d846f077e 0x1b9c1b383ad0abe) (w 0xe443a983350206 0x204c4e6808b0176 0xdf205ac0170fa6 0x1a54314847515fa)))) (q (q (q (w 0x11a4596866b0cde 0x66422540bb868a 0x2ee1a284690176 0xe02081c0ff0865) (w 0x186a1b3c4870612 0x15d42aa4377845e 0x24ac1998554875b 0xc8e19183d2877f)) (q (w 0xc3c52543d38a6e 0x174434584730866 0x19ac337852f0d2a 0x1cec23484b71132) (w 0x1cdc1ed823d0d56 0x12ac24f8307029e 0x1f4c2b384890952 0xd144098543139a))) (q (q (w 0x11cc4af8432847b 0xdf440689388897 0x13ce4c7837c899b 0x100228ac4d110f5) (w 0x20243198433023e 0xc3434c86230c4a 0x11a4225452f868a 0x1aac07f873b0772)) (q (w 0x1cdc244830d068a 0x204c4e688f109fa 0x14bc1dc80c08897 0xe445558a470e6e) (w 0x1b9c36182110896 0x1f4c395806f00c6 0x112e40989cd016a 0xf1c24480bb0e75))))))) (q (q (q (q (q (q (w 0x291c1df85550e6e 0x1f4c1c88aab0a6e 0x84440980b5002e 0xec411e40bb939a) (w 0xccc25f84d1099e 0x1f4c47884fd09f6 0x204c4e680b5002e 0x1b9c36182110176)) (q (w 0x1cac38f806f00c6 0x1f4c2b0844b139a 0x2d43b185dd0177 0xe0211ec813139a) (w 0x8f42dd862716ae 0x8f632d80bb061a 0x12ac405846f1241 0x1c7c11e8736877f))) (q (q (w 0x2d44e68813077e 0x20341c0423d8fa6 0x1bcc0678345024e 0x14dc4be83090e56) (w 0x196c05d823d11ae 0x2734255880b0ec6 0x2d943e98813016a 0x134410b84f8847b)) (q (w 0x14dc55b444b829e 0x2552297c4d11576 0x1cec25f85b708d2 0x157c2c183450f46) (w 0xb4e0a78b6105a6 0x12a424f852f0e6e 0x2ec40989cd0fa6 0x196c3958b65047a)))) (q (q (q (w 0xf9605a83e48aff 0x27343e9857f0896 0x1b9a225c23d1026 0x13e40f3842b0ae2) (w 0xf940a784d109ee 0x8f440989cd0fa6 0xf96225865b0e56 0x11a4199894f0e3d)) (q (w 0x157c1e9873b068a 0x5c3e984d11576 0x196c39580bb016a 0x127c39b84a90912) (w 0xb4c40989cd07ca 0x1f4c1f2849f0e6e 0x8f405d8813139a 0x5e32d872b16ca))) (q (q (w 0x12dc25e835b04c5 0x11a4447830f0196 0x1cec2db87d71282 0xd1435588c101fe) (w 0x2ec26e87d30ace 0x5c32d872b16ca 0x204c4e6849f0e6e 0xee44be871e8197)) (q (w 0x1cac4a083090866 0x2d4065880b0e76 0x16dc40487d31026 0x196c00b8829024a) (w 0x14dc1a28b650176 0x204c05a87d30aaa 0x5e065865b0e56 0x2d640980b50aa9))))) (q (q (q (q (w 0x12a424c88290fad 0x204c4e687d3016a 0x196c3958b650176 0x5c2bb8017087e) (w 0x18f43d140178fa6 0x5c04540b581fe 0x21e40dc814e802f 0x291c1df85390e26)) (q (w 0x15244cb408b9256 0x32e1d684f68177 0x8f606584ab16b9 0xb4e06584ab029d) (w 0x5c13987a90175 0x14dc54883068667 0xeb41998558875b 0x13ec0db821703ce))) (q (q (w 0x12a411e82d30016 0xc2440b43338196 0x11a4356869508e6 0x5c19987070e16) (w 0x81c10b80cb0912 0x8f427d82d30abe 0x246c4f782de8667 0x23f42af8561159e)) (q (w 0x12ac14f43ad89f6 0x11a411786f4877f 0x4bc1e9c5070a16 0xec405b80ad1056) (w 0x1ea40e040ad881a 0xe3443380ad018e 0x156428e8537060e 0x212c2548561077e)))) (q (q (q (w 0x16c32a85a70d5a 0x1b9c35787dd0f4e 0x85c1038333075a 0xb4c249855f0196) (w 0x5c11e84fb03ce 0x56c23486f8815b 0x1df405bc47708e6 0xc2405b8736825f)) (q (w 0x1f743d3805b071a 0x1b9c35686af0d2a 0x79c0658489002e 0xb4c2af84fb040e) (w 0xb7c0a240b7847a 0x177c10384930ac2 0x1c05b823b09f6 0x8f4169855f015a))) (q (q (w 0x16c41940ad8196 0x1a6c02a879a816f 0x8f600b805b00ea 0x1a6c02a812f0f35) (w 0x1ab434a823d009a 0x1b9c18483c90016 0x182c0d5894507ea 0x122400b85610af6)) (q (w 0x13c41278251029a 0x5ec25484cf060e 0x14e42ac82930956 0x13606580ad067a) (w 0x1ed400b80bb0e09 0x13ec2c181e70932 0x9cc16f85df009a 0x14e42ac824f0ac2)))))) (q (q (q (q (q (w 0x157c06584a9015a 0x2a8c171404d8116 0x1ea400b870500ab 0x22e02683a7056a) (w 0x22c1398c0110f1 0x225c36c408b809a 0x9cc056c0170e0a 0x21e429b85591546)) (q (w 0x32e1d387a9002e 0x21e424c85370a45 0x13404580cb0746 0x94002852a809b) (w 0x1343894025939e 0x32e09a86ee8117 0x4be27685490cf1 0x6ae493832f0901))) (q (q (w 0x20ca11ecc0d0dfd 0x4d446c42d38266 0xb7e31b8400826b 0xe02199ca670add) (w 0xcf6314812907f2 0xdf21d6c1f50175 0x1a4c42d43bf868a 0x3c607888a88793)) (q (w 0x1aba1f2c0171781 0xe9c27d43f58c4e 0x10ae46386ae87f3 0x28d2225c4a309f9) (w 0xa6c6094493849e 0x15544e0855c8a0f 0x14ae44186ae8a47 0xcce260858b0665)))) (q (q (q (w 0x15c60f0895d03bd 0x15fe23a87790d5d 0x11642c2c8451845 0x10ae1a2842a8b5f) (w 0x10ca2e5ca610249 0x299c2b945dd868a 0x17ae3ee86ae8bbf 0xbc007819b10bd)) (q (w 0x169c43a81250562 0xbe42d87cf0caa 0x1a62266c0630999 0xe4c30b460b87ea) (w 0x64460c4611872a 0x184e17b82f50323 0xb6c09d82bb07c9 0xf9648f86548277))) (q (q (w 0xaf42ef461b861a 0x188e46880168bbf 0xac2312cc2105e5 0x1f3c40487f90966) (w 0x18c616187a30b6e 0x227a31ac7a5103d 0x1ab430d86950826 0x216a30dc30d08d2)) (q (w 0x14ac25e463f802e 0x14ae49886d6897b 0x20ba326c0ff0e5d 0x1fea32bc14909a2) (w 0x21b232dc27305e6 0x1f443bf465d845e 0x3bc3e881288ce7 0xcd41d741298efe))))) (q (q (q (q (w 0x1a1619c84ac8ceb 0x177c2b783e10a59 0x14b62a4869d057a 0x492343c19d0ccd) (w 0x9d413c82b9175a 0x2ec5e085bf01b2 0xb6c00b85871066 0xabc15b859a8d13)) (q (w 0x2f8a08fc11f02b2 0x47c43a860f1716 0x5c2c385a910ba 0x1a4036811f85b6) (w 0x1a2415c82790d17 0x152430182e505ce 0x23fa349c2db002e 0x1843de4697819e))) (q (q (w 0x1ace03085d88d57 0x20621b9c75306e5 0x16fc48046ef8ac6 0x1c7a32fc4750cbe) (w 0x1cda37ac7371862 0x202431f46f988d2 0x1d8e23287128e17 0x186e39d861b0e3d)) (q (w 0x1cc23bec9ad01c9 0x5c32a473190e6 0x142c1dc87308f13 0x1cc659087388a17) (w 0xc923cdc46f0c59 0x286c37147a1880e 0x1eb606881268dc7 0x2b3a3d9ca610f45)))) (q (q (q (w 0x1aca3e5c1891006 0x1ace36187510d36 0x31c13582270be9 0x79c10f8aae8f9b) (w 0x1b9c3a18aeb0256 0x1c4c35886d88fa7 0x1ac641e872b0e7e 0x607f80010249)) (q (w 0x2adc299829f163d 0xdfa14fc149029a 0x14d458f43998732 0x20644de47d78526) (w 0x1f9614982370a6a 0x29ac00287a510dd 0x20d421147ef82e2 0x200e58f87bb07d6))) (q (q (w 0x1b9c0a38bb51065 0x34416e823f0306 0x8fc5e186f2847f 0x8fe13d827303ce) (w 0x2f0c37d88030ded 0x8fc0fc81e90dce 0x79c1fb828d04f6 0x2d0441c423f84e6)) (q (w 0x22fc22d838285bb 0x76410682dd12e2 0x203600f802102e2 0x53c565850f1789) (w 0x2c542b58167049a 0x7c14b826f04d6 0x206654284ac9027 0x209e0a7816714b1)))))))) (q (q (q (q (q (q (q (w 0x1b743a684450c61 0x18c62b1872f17ee 0x1f9441380b7110d 0x2f0c063856308da) (w 0xa5c17982f90256 0x95462340b7803e 0x2dc6158b0f0af2 0x7c14b8bc305e6)) (q (w 0x25c4438878a816f 0x313c19b478b8706 0x2c3416e8971101a 0x764623853b0f16) (w 0x99c0b88b0f03aa 0x83400f82970042 0x8c16e43378412 0x6c53942dd9072))) (q (q (w 0x2b3c05889fb05ba 0x7c14b8337157a 0x18b459b4337841a 0x26e419c84ad090e) (w 0x2af456780b113f6 0x1e2e237801f052e 0x1e2c58785390ff9 0x82400f8297066e)) (q (w 0x2c3c29a87fc866f 0x80c19b8937157a 0x204c38980b70412 0xe3205bc01f052e) (w 0x20e219bc38f06ca 0xa5c49d855708fa 0x1afc2ec4365803e 0x20e461f830907ca)))) (q (q (q (w 0x31c373841307d6 0x11f441b43eb8256 0xd941f58971094a 0x53c0da821313ca) (w 0xa5c0f381450312 0xfae1338151003e 0x1afe36c80ef10e9 0xbcc166878b8256)) (q (w 0xfac17c80c7029e 0xb360b6801f052e 0x158c39c8751155d 0x15e416c8a31027a) (w 0x245c54a8149031e 0xbe4179812b059a 0x1b9c00f829707d6 0x31141b2418f84ce))) (q (q (w 0x4f435f42cd803e 0xe4409743658256 0x79c244847d071a 0x7c4f288ab0926) (w 0x5e4166873906ca 0x84063818f0296 0x63e3a88686825f 0xb360a886e70e72)) (q (w 0xfae39c87510bb1 0x2364d1808d13c9 0x20ca35fc0c70f15 0x31c16486d9025a) (w 0x4bc166808d00b6 0x6d40a7478b803e 0x2b0c409c2f9101b 0x20ac09e86be9057))))) (q (q (q (q (w 0x4bc166808d0f16 0xe82097c01f052e 0x1dd2166c01b00ea 0x279235fc13d0abe) (w 0x2b3c35f8ac31026 0x30fc25646bf852e 0x155c1808305147a 0x52c4fd824d0efa)) (q (w 0x2c414b83a10d7e 0x24da166cabd059a 0x279417c8c2b036a 0x6d655e82971586) (w 0x6d235fc2b516a9 0xd9600f80c706ca 0x4ac361819d1465 0x21623bac9a303ce))) (q (q (w 0x18441946738ce6 0x67451986cc8efb 0x7c06387748f17 0x1dd6373812f06ca) (w 0x1dd4409c2b51139 0x4bc00f8abd044e 0x1fa442a47758dce 0x2af411386bf0e7e)) (q (w 0x243428e801f056a 0x132461581930aae 0xd943ba89e505f2 0x1b9c00f8297025e) (w 0x1b5403087ac825f 0x2a3439543658d6a 0xab415982c301ea 0x6740e685d50f9e)))) (q (q (q (w 0x54434341cd8db2 0x2b0c125880c8d0f 0x1ad614b89e505f2 0x62435fc213029d) (w 0x1b5440982f28dab 0x4bc135822704de 0x1b56373801f052e 0x92c4d181e70399)) (q (w 0x54435a813d0daa 0x4bc135822704de 0x63c373801f052e 0x4bc13781510e72) (w 0x1c4c373801f052e 0x2a406140b7816e 0xb2c510825707da 0x86435f40a98a72))) (q (q (w 0x4be2bc8a948187 0xbcc1678b13029d 0x1fcc4f180a90186 0x2dc14b8abd04d6) (w 0x11f4166826e8153 0xa5c3898b83071a 0x12b437380b71022 0x23419c820d0126)) (q (w 0x92c4dc8aeb1442 0x2a435a87f3052e 0x268a046c0b71022 0x53a0c7c2cf0426) (w 0x20443f9818f011a 0x1be4284408d816e 0x2a54298851d0e76 0x1c7c063826f089a)))))) (q (q (q (q (q (w 0x49446c890100b6 0x17ec2fb85a71096 0x1c4c36c80ef055e 0x23410c82f3056a) (w 0x1ad4095813d0fe6 0x204414b80a9044e 0x4bc179408d816e 0x2c0414a818902da)) (q (w 0x2dc3f982950296 0x2da054c0b71022 0x75c482412f9022 0x2c8c25682dd0c5a) (w 0x288458a8b0f0672 0x2dc429c89b915d6 0x7362af846f052e 0x15840958aaf0dcd))) (q (q (w 0x53c16789a303ce 0x23414b84c916e2 0x206212bc12f0152 0x2c3c2af833911aa) (w 0x14e44dc8a21162a 0xb3614b8acb029e 0xa5c0b881cd159d 0x2f340a741cd8abe)) (q (w 0x95c56582cd039a 0x4bc14b80a9011a 0x141c5498abc811b 0x1fca054c237173a) (w 0x15a2046c0b7011a 0x1b0c39d873700c2 0x79c10f812b0f16 0x2f5411b89a313ca)))) (q (q (q (w 0x20c458f80c7044e 0xa5c55e826f0162 0x30d417940b7811a 0x2dc0a782150c46) (w 0xbd205bc08d052e 0x203a097c29117aa 0x2b6c17c40b7816e 0x204c4d1412f825e)) (q (w 0x7c113814f042a 0x87c3be86c2839b 0x4ac0e68bd51346 0x2af413780c7025e) (w 0x23405b801f052e 0x2c7c27a8784816f 0x8d411b824d164a 0x205a097c29704ce))) (q (q (w 0x73643c80e5080e 0x2404089f10715 0x2c7c29d8879039a 0x5142d680211886) (w 0xa5c10f812f04d6 0x95458f8916825f 0xa5c09789a30496 0x158c1cf8024825f)) (q (w 0x273c44884fb1162 0x53c60b8be5037a 0x4bc56d82971346 0x169c50d8364804b) (w 0x7a097c1d10bb6 0x2dc01281cd901e 0x229a012c08d0dce 0x1cd205bc1791892))))) (q (q (q (q (w 0xabc218852b0586 0x23042db87cf1012 0x2b5c0e642579052 0x9604680250436) (w 0x109440384550b05 0xb763d28080859b 0x1b0c38f80610fc5 0xd5416e838f0612)) (q (w 0xfcc5fd804f158e 0xb4437385830a7a 0xe7c166849908de 0x134432b8b671316) (w 0xb442af82f315ee 0x158422c813d0256 0x22542b087d315b6 0x2bdc17a404f85a2))) (q (q (w 0x13e168804f102a 0x17a2166c0ef0d55 0x157c16ec14b166a 0xb343614365811a) (w 0x53c57581e7043e 0x1b9c57b86d906ca 0x1b245dc812b009e 0x2d9a166c08d004a)) (q (w 0x2ee41668215154e 0x1c4c0468025009e 0x13e3e68874804b 0x5c42378b0903c5) (w 0x203c2af865716ce 0xa5c14a801f029e 0x2bb214ac20f0522 0x2c7409f42cd9596)))) (q (q (q (w 0x12a449d87a1154e 0x954164816f04d6 0x20145ea8ba10926 0x83c14a8bc305f2) (w 0x12545564365839a 0x20141668365029e 0xa56107829505f2 0xa540a58149104d)) (q (w 0x2340128713041e 0x125c09e8624804b 0x13f2046c2910592 0x26b402642918956) (w 0x5ac05b429586f2 0x22e22c808a82d7 0x2d3a166c58d1339 0x2ee400b43658b26))) (q (q (w 0x10c622286ce884b 0x16c20f7c59103dd 0x164c2d241318262 0x13262c989d4892f) (w 0x23d2295c2370ddd 0x5c172446188c2 0x5c0a042e585b6 0x15e60a6869e8283)) (q (w 0x2f322c6c58d0bbd 0x14d429545918526 0x118618c84608a57 0x21422c9c06f0dcd) (w 0xa7c35445a5893e 0xd5214fc7c111e2 0x79c5cb45b186d2 0x18963c88a788bbf))))))) (q (q (q (q (q (q (w 0x1a7e3aa8a0d0715 0x113a288c5110815 0x19a40e942c18582 0xb740a7444f8976) (w 0x13ca16ec55f1846 0x2d9c1c880ff00de 0x1f4c16e8af705de 0x1094095872b0dce)) (q (w 0x158400f8b591022 0xb760128379039a 0x2b3418f808f0105 0x29c40b887ef03c6) (w 0x83c575882716ce 0x2044212846f05ba 0xde400f81cd0abe 0x31c093401f804a))) (q (q (w 0x23e52886e68107 0x736101888705ed 0x10cc21680ed16dd 0xbbe2c5873e85bb) (w 0x2b2c1798bcb1605 0x5340a482ef059e 0xc7e238801f052e 0x52c00f82970f95)) (q (w 0x13ce2c8814e884b 0x1bd42098c0515b1 0x9409584f30296 0x11c41fb801f052e) (w 0x1d0c212814e89e7 0x7c14b84f305f2 0xc7e18f82ef08e2 0x13ce00f82971601)))) (q (q (q (w 0x53c0e881670dcd 0x243459f46a982a2 0x1aae00f8297094e 0x160a35ac14f0e6e) (w 0xa5c5f48423141e 0xb2c2c884a5003e 0x52c29c89b91442 0xfdc00f82970d6a)) (q (w 0x109635584248d6b 0xbe435fc743029e 0xc7c35a82ee8d9f 0x2b3c0a8812e85df) (w 0xbcc37381e70abe 0x43c0c782cf1596 0x188c095814d07ee 0x1cfc00f829705de))) (q (q (w 0xc3c42f412f8b16 0x8ac118802908ee 0x1cec00584e30352 0x14c401081510d52) (w 0x2c3413582690e6e 0x53c113817d0d56 0xad416782af0562 0xa5c01289a315d6)) (q (w 0x1b9a0bec7f3003e 0x5f40f387a71402 0x16ec3e786950fba 0x286c07785b70b72) (w 0x43c097812b0e3e 0x188c35f873e821f 0x7c14b810f05f2 0x2b2c2c9410f8b16))))) (q (q (q (q (w 0x4be00f8297004a 0x1b9c361820d05d5 0x4bc012806f00c6 0xa5c367412f8e7e) (w 0x162c097417d803e 0x2b2c0d6410f821e 0x1ce2097c01f052e 0x80c545410f821e)) (q (w 0x5f43f9418f83ce 0x5f600f82970c46 0xa5c29c8b0f16e1 0xc02541ad803e) (w 0x21c1be835f0056 0x33406485b30c52 0x63c37383eb0bb6 0x6240a781a7092a))) (q (q (w 0x2c84179806303ce 0x278c0d682d10d86 0x941bc87f30db2 0x544087801f052e) (w 0xe39c817d0256 0x43c279808d0db1 0x2a12015c0030fe6 0x164411b804b91aa)) (q (w 0x941bc814b1442 0x7c14b826f157a 0x1fcc015812f010f 0xb644d140038006) (w 0x53c5658b028057 0xa5c5e584250b22 0x21c0a7408d803e 0x1e32043cacb02e2)))) (q (q (q (w 0x286a087c6c30ea2 0x1b6432a85a700de 0x4ac16880030dce 0x7c14b89a305f2) (w 0x4be575812f004a 0x109400f8297010d 0x1a8a043c12f011a 0x4ac2b0872b00de)) (q (w 0x9409781e70e86 0x13ca046c0870dce 0x21c373808d0d0e 0x21e09781e70006) (w 0x52454b850f122d 0xa5c54a8087029a 0x24dc5e2408d803e 0x21c00f8297122e))) (q (q (w 0x4f422e86c2825f 0x268c17c812b05b2 0x234097814b0312 0x21c00f8297004a) (w 0x158c54b408d8006 0x7c14b80870296 0x4f43bf86d882fb 0x216c3ee87cf021e)) (q (w 0x89c087c8d111b6 0x1cac0be8917025e 0x7c14b8151011a 0x1b9c39f8739004a) (w 0x1a6a046c003010e 0x1194095812f836a 0x94046826f018e 0xc373801f052e)))))) (q (q (q (q (q (w 0x1b0c09e81b4811b 0x1bc09486d90242 0x2af41378227018e 0x1ce400f8297004a) (w 0x48604386e70e7e 0x89c11a810f029d 0x1b9c39f8739004a 0xa5c0a880870006)) (q (w 0xb24415410f803e 0x4ac09689e50db2 0x1acc3b1801f052e 0x2c087826b018e) (w 0x4840a8816d02ea 0xde43738739011a 0xc00f8297004a 0xe84458886e811b))) (q (q (w 0xa5c0b88b430ad6 0x1a142ab410f803e 0x311c1ae824d13f6 0x2340878087052e) (w 0x268a094c01f157a 0xa5c45887fd13f2 0x23408781290152 0x9bc058800b003e)) (q (w 0x2c600f8297157a 0x125431883330e7d 0x9540958827152e 0x7644d182f9056a) (w 0x1474043800300b6 0x43c14b80b1152a 0x268a094c01f011a 0x2a40a78203110e)))) (q (q (q (w 0x43c0588167003e 0x1cda054c129011a 0x31c0058b0d0c36 0xc0548bc504d6) (w 0x43c14b8025010e 0x234058816f003e 0x1cfc2d5872a811b 0x14a2054c83d0e72)) (q (w 0x1ddc59240b187ea 0x311c0a58833018e 0x21c001801f052e 0x2d6407f84cc821f) (w 0x158c094c3790e56 0x18c058871f021e 0x1ce436187371642 0x2c601283790006))) (q (q (w 0x59c087c2550985 0x268c0468073152a 0x2c400f8297041a 0x7740d082d8825b) (w 0xbe409e812d17aa 0xa5c10680731346 0x2c40468087003e 0x4f433986d8825b)) (q (w 0x9bc0da8227018e 0x59e00f8297157a 0x52c0a48c290055 0x1cfc0b3817911fa) (w 0x21c00f80b1025a 0x43a015c08d000a 0x2a5447e81d90312 0x279417c812f000a))))) (q (q (q (q (w 0x7c14b802b0256 0x4ac0b3402b811a 0x27ea046c01f036a 0x80c3fe89370096) (w 0x9bc0908bc30962 0xa5c0128379157a 0x307a025c02b003e 0x1ce401283790ea2)) (q (w 0x12c0b886e70e7e 0x1792058c0870056 0x15bc07984470a0a 0x210c5aa88a11146) (w 0xb0c3e7888f0ff2 0x175403781d281e7 0x1b643c1819d01e6 0x150c12c80b11876))) (q (q (w 0x5b40a8801f052e 0x1b9c39f8739004a 0xc015804b02e2 0x2f942d24003810e) (w 0x18744b5879c8057 0xad4012806f033a 0xa5c17c812b1346 0x1bc30e404b803e)) (q (w 0x12e0a8804a810f 0x310c3eb88d51309 0xde413581450b5a 0x53c00f8297004a) (w 0x2c600182150436 0x122439b86f908e9 0x934592873b163e 0x1a540588267126e)))) (q (q (q (w 0x1b0c03281d10bae 0x54401281c3052e 0x86c0a7821f03ce 0x7c0258003042a) (w 0x85410d89368097 0x169c02240b18006 0xad40958b550bf6 0x89c05889a305f2)) (q (w 0xa5c13780c7157a 0x116012804b003e 0x1cdc3d385690bd5 0x1cec1798a3b03ce) (w 0xa5c0228c2b159e 0x1b0c0328abd044e 0xc22c873f011a 0x96012804b003e))) (q (q (w 0x14ac39d86f90cbd 0x1b64244893b018e 0x124c12a826b02a2 0x20145d08bd50592) (w 0x83c5e1846d0e6e 0xa5c01286e70006 0x28640a74045803e 0x201422c8ad7008a)) (q (w 0x94373820f05f2 0xe00f82970006 0x83c17c8a191009 0x1cec37c857e803f) (w 0x4a436140258e6e 0x21842858820808b 0x33c378404b8792 0xa04067860e80cb))))))))) (q (q (q (q (q (q (q (q (w 0x46a046c6f30e7a 0xde0868109006e 0x2c652d819314c9 0x1bca079c0ff0bb9) (w 0x1c4a084c72b0d2e 0x33c43a4045808a 0x1d9c381410d8de6 0x43e32a8bc10b4e)) (q (w 0x48609581170f69 0x1bdc384827d0e95 0x1b0c59084cc825b 0x1c4c1a287130e72) (w 0x9f4166412f8e56 0x59e511837c828b 0xaaa01bc0370229 0xa6c57441158416))) (q (q (w 0x1d4c512416d841a 0x16c1c0416f87d2 0x5f6105829082f3 0xeea0c7c6e91781) (w 0x1c420c9c4f70af6 0x6b637887030d26 0x1c243838a150e19 0x130427341b5802e)) (q (w 0x8562d3833c83bb 0x21fa11ac19d0d41 0x16dc3e78a890cb2 0xeca126c5b90b46) (w 0x1dcc399426780da 0xa4600b871d0e06 0x18fc3c4821514e9 0xb1a10ac06f068a)))) (q (q (q (w 0x79c2ff805b0d12 0x6040ef85c303ca 0x6640cd86e702a2 0x24b45448261048a) (w 0x1f3c2d187c90566 0x159c47d85b70b72 0x8bc2b088290dae 0x26d214bc55f0dbe)) (q (w 0xdbc47842ab8a02 0x310456d42c78f82 0x6f60de814e85d7 0x5c2c342ef849e) (w 0xc7e0018b64861f 0x40a19ec0030e09 0xca081c33f0772 0x4120f9c1f300c2))) (q (q (w 0x216a082c7390df2 0x1403f404b8096 0x1cd407f886c80ff 0x161a1aecbbd033a) (w 0x1ea41ae435f83e6 0x5c27d81e717e6 0x237c39f435d844e 0x2e2c09a437d8e72)) (q (w 0x183409aca4d1492 0x1e242c380bb0b4e 0x1b9c0068003002e 0x166c5c588d88743) (w 0x293414486a70572 0x3400180170e72 0x169c38f833d0742 0x183403f86e70f12))))) (q (q (q (q (w 0xe8600180170b0e 0x2ea1d9c49f140d 0xcf40068273026a 0x1b9c3c485a70e3e) (w 0x5c2c3860d00fe 0x294c502400d8006 0x26542308088826b 0x2260ba800514f6)) (q (w 0x25141d78079071d 0x14211830506aa 0x22450384a5063a 0x1cfa044c3b3026a) (w 0x13b4340860d136e 0x281c244801703ea 0x2d9403f86e7067a 0x2242e487390006))) (q (q (w 0x9cc24b41358766 0xc7c5038489026a 0x1fc373833d03ea 0x9a42898558826b) (w 0x2260448a0502ea 0x4d609a83911081 0x1db409a805b0f4d 0x22413987990c06)) (q (w 0x1fc373833d03ea 0x2261d98739063e 0x226044846f1409 0x4d6166875b0ecd) (w 0x9bc0bac01b10d1 0x15844f884ab016e 0x3403f8089120e 0x16c41ae400d863e)))) (q (q (q (w 0x2dc4d382710abe 0x22400182930532 0x1b9c0028007067a 0x5d4483800d00fe) (w 0x340b5826e801b 0x3603f808902ea 0x95a05bc1c70e59 0x9b40898227107a)) (q (w 0x1f942a98bff018a 0x282423684f70abe 0xd341b4836b063e 0x16c00e8143067e) (w 0x241c4d68421117a 0x22dc18d8a4314f2 0x1c0068a1701c2 0x1b0a003c0890006))) (q (q (w 0xe9c001801701d6 0x1fc373833d000e 0x13bc2ab400d863e 0x1cfc24c8bb30b06) (w 0x2f045de86d9056a 0xe9c36186190276 0xc7c00682730746 0x1c19e807f0dce)) (q (w 0x290a003c003002e 0xc3a006c07901c2 0x3436181f30006 0x1fc3738003002e) (w 0xc7c19e80070742 0x145318acc800f 0x15c40d881a510a2 0x36402820f15ae)))))) (q (q (q (q (q (w 0x2c5a00ec0030f69 0x2dda03cc483032a 0x6743d38795176a 0x2ed4391846a8113) (w 0x7c42cd81470b8a 0x674450808903d6 0x31606782968113 0xc1c19785111301)) (q (w 0x36c495880b128e 0x3ae24f82c7135a 0x5dc4f080211485 0xcdc18340218c5a) (w 0xc0c20f839a8227 0x5ae06787668277 0x206c1e383190225 0x5d631088b88227))) (q (q (w 0x7ae0d88be512dd 0x14b20f8c49f0019 0x276c28281f38d1a 0x130442b84b910ee) (w 0x161c2d488db1106 0x7ca12bc2bd0666 0x47412e41f393b6 0x9d411482cd0bea)) (q (w 0xaf42c385f10c1a 0x1dfc07f8448823b 0x7cc324822f10fe 0xaf42c385a913b6) (w 0x9b608e858d06c2 0x95c28289e709d1 0x20ec42b84b910ee 0x161c2d488db1106)))) (q (q (q (w 0xd8415e833307c2 0x2542138c4c10b1a 0x9e41b082710656 0x20ec32584eb09d2) (w 0xf842c3860d11b6 0x13042c682bd0666 0x1c6418b871e84e3 0x12d4281837b07f6)) (q (w 0x9d628086370c52 0x16741bf800f07fd 0x10a4052834b0782 0x1d1413a850d11de) (w 0x185c194832d091a 0x220c32a86370c52 0x162442d886111b6 0xaf419983e109ba))) (q (q (w 0x187c0cf84c10b1a 0x11a424d40a58c5e 0x139405282fb06b6 0x276c2c688db1106) (w 0x13742c484c103e6 0x2960fe81f9028e 0x11bc052826d10f9 0x7cc280822f10fe)) (q (w 0x161c2d4827104ae 0xccc1f084dd0b12 0x474260858d057a 0x2e2a052c4dd0b12) (w 0x476093812300be 0x23e20f9ca4d1759 0x95e06788a90502 0xfe2136cb9f0c25))))) (q (q (q (q (w 0x2842194271897e 0x19542e880f910ea 0x21d4153825c81f3 0x9d62c385f1019e) (w 0x286a14bc1d510a1 0x1c9a17dc77f0fa2 0x127c0d543038292 0x9243fb430f8372)) (q (w 0xe3c023884e8637 0xca624f8b8c863f 0x183a150c0030541 0x5c43a8055054e) (w 0x297c190432b85b6 0x1de03b881d02e2 0xa8a196c133024d 0xc3728bc30492))) (q (q (w 0xe040518a2a8547 0xc240b886ff14d6 0xcbe00186e5110a 0x1aec38080d10659) (w 0x189c197807b0c5a 0x154c2c386af0b7e 0x1f140b880170546 0x2f0c23787a500b6)) (q (w 0x1e9400580030dca 0x11bc26581d7007e 0x27ea151c0030dca 0xcb6442817111aa) (w 0x1c041f2841313f5 0xc2400b832d0c5a 0x1b940b8846f110a 0x2642196c0c70006)))) (q (q (q (w 0x1bfc2c385bf0266 0x13d4099c6bb0716 0x31c1968b170422 0x30640048047134e) (w 0x132c15181e310de 0x11bc3e28171002e 0x22ea151c0030dca 0xfc099432d8006)) (q (w 0x2b34023821109ea 0x1f1400b8079065a 0xa8c3fb8b43018e 0xc372817108de) (w 0x20cc03d895680f3 0x16c423813394d6 0xa4c60c81e3159a 0x8c0638171002e))) (q (q (w 0x2d0c49188850fee 0xc372846f0546 0x1ea4473402380f2 0x207c00b807d0dfe) (w 0x2c5c10886bb018e 0x8c0ef846f0162 0x1e600186e502e2 0x37c38084191295)) (q (w 0x84435d80790016 0x2214184870d162e 0x18d4058817103be 0x8c40f805b08de) (w 0x4ca03cc0030dca 0x5c4001801701be 0xe62099c0c700b6 0x1bfc35d817582ea))))))) (q (q (q (q (q (q (w 0x4cc005807d00e6 0x96403c85430f8e 0x1f142448471002e 0x11bc31a88850612) (w 0x77c0f3881f00b6 0xc37281710046 0x1c0406882d280e7 0x1aec0ba86ff0c5a)) (q (w 0x53c08a82050e12 0x1cc2b587f70492 0x77c058805b03ce 0x12241848023103e) (w 0x5c23787c5110a 0x8e00186e502e2 0x2d0c5e182370229 0x1e65f282d680e7))) (q (q (w 0xcca058c5630e75 0x131451b41158a3e 0x304457288508267 0x2d0a0bac003041e) (w 0xfd453b42a3844e 0x7fc09b8bbc85a7 0xcb6001868e85af 0xcbe20985231581)) (q (w 0x21da19bc1f51279 0x6740a9435d845e 0x8a4116808882a7 0x54c3f68883045e) (w 0x2caa044c5870d5e 0x28cc361422981a6 0x95a116c6e70d92 0x8bc060425781fe)))) (q (q (q (w 0x1e543b08c1a86c3 0xdee00186f286d7 0x23341b5437f802e 0xe6e00188c88733) (w 0xe8641487b91181 0x87c5f581bd07f1 0x1bc03087130d86 0x11ba0dec017101e)) (q (w 0xc24f85210a0e 0xc1c5c983fe8747 0x54424288e30612 0x1b0c09e86d8875f) (w 0x1e743db806101de 0xbcc0958273019e 0x6741bf801705ee 0x17621d9c37f02b6))) (q (q (w 0x1b0c030869b019e 0x56c1d981e7043e 0x2b7a1d9c37f002e 0x9cc2f88633075e) (w 0x1a3c40186710cd6 0x12fc07584b90e3e 0x13f4233846f058e 0x14841d182eb09f2)) (q (w 0xbae00b8003093e 0x1e74095875f0f61 0xecc0ad8017037a 0x67440782eb0e6e) (w 0x6f61bf80cf0386 0x1b6407788e5119d 0xad41bf80170592 0x1cdc1d981bd0747))))) (q (q (q (q (w 0x674407837f05d6 0x11bc4d241bd8386 0xe8609c83a085d7 0xebe22c80030b09) (w 0x33c47489670459 0xe8400b82d10d36 0x15842af873b045e 0x8b600b80030de6)) (q (w 0x6740e186c300c2 0x93409143a1837a 0x4ac09e8829019e 0x15842af89830e76) (w 0x87c00186f30596 0xece00b81bd0742 0x33c3ce805b00ad 0x5c17c89e30256))) (q (q (w 0x6540cb873702b6 0x13441d9814f17be 0x87c24e83f9074e 0x6f4379819d0742) (w 0x15e38980170006 0x6f20cbc9d9002d 0x65447643a18abe 0xece00b821b05e6)) (q (w 0x1bcc0ad822f010d 0x1cdc06080170006 0x15c1d982b5116a 0x12ea043c017037a) (w 0xd14143416782ce 0x19a425c416782ce 0x74e0ad846903a6 0x1cdc225839102cd)))) (q (q (q (w 0xe8439d806f03a6 0x67410d8087097e 0xc0de86f300ae 0x74c0604087802e) (w 0xc379819d0e6e 0xd9a0b3c1bd002e 0x113c33781510c52 0x11bc14383450976)) (q (w 0x6f402b819d0a02 0x59e0de80c102ce 0x70c00b821f0459 0x6f402b806f033a) (w 0x18ac2df878e83a7 0x1cac1c8812b077e 0x1bc2b084fb05ee 0x12fc0e98017032e))) (q (q (w 0x6f4043806f02ce 0x169c460405780ae 0x9cc59340878bb6 0x30e061801682cf) (w 0x404139851d0731 0x223c25c84df0cc6 0x1e54234836b0baa 0x2fc424141018a86)) (q (w 0x74e07a8286837b 0x4ac42480cf1459 0x14e42a780c305ea 0x86e0f3819d002e) (w 0x1584116c0ff0e55 0x30c14d89e2868b 0x86c24c85830446 0x30e02b81c3002e)))))) (q (q (q (q (q (w 0x1b642b080f10e55 0x6f425384a50186 0xc0e1855f08de 0xacc2fd85a7002e) (w 0x8bc0808737068a 0x157c39d81e7033a 0x3fc126816a8187 0x1cac078c017019e)) (q (w 0x4ac2af873b0ac2 0xdfc00b80c305ee 0x17ec2d388ce8187 0x157c39d822f055a) (w 0xb4415a819d0db2 0x20441bf80170186 0x15c3f940c380ae 0x258400b40578186))) (q (q (w 0xc07886f28187 0x157c39d82f70256 0x83c2b0872b01e3 0x5c02b86e71022) (w 0x1c7c3ed812e8203 0x180426c83691422 0x12642dc85830c66 0x109c09f80cf02d6)) (q (w 0x104c17a820d0d36 0x14e42ab8339095a 0x53c07f8b9b0186 0x15c3738203167a) (w 0x1164379855f0e76 0x3c400b80030202 0x1b9a078c287002e 0xb2c16780571652)))) (q (q (q (w 0x17a2080c01701e2 0x1b9c40881970606 0x40400b80f100ae 0x14741818556825f) (w 0x8bc2fb884b0a12 0x11bc55a873708d2 0xad42af873b10fe 0x53c06180570dce)) (q (w 0x3c416582cf025e 0x1b640e98101002e 0xdfc00b80f105a2 0x4063f0812681e3) (w 0x15c2097c0f1101d 0x524428413f97ca 0x3c4001896f0ae2 0x5c02b86e7041e))) (q (q (w 0x9cc01582f282d7 0x49c2dc85a304be 0x4bc095816b019e 0x78402d81df02a2) (w 0x5c02b86e7041e 0x30a015c0f106fe 0xbe417b8721027e 0x83c09780030056)) (q (w 0x1fcc02b86e7002e 0x57c42e402b81e2 0x3c43f9413f82ae 0xbdc0d8896082af) (w 0x83c015812f05f2 0x57e02b86e7002e 0x146c39583b10691 0xacc113813f0ac6))))) (q (q (q (q (w 0x9343e788090e76 0x66409187b70b6e 0x153c13981a70256 0x1f04236873709f2) (w 0x2014067820f0366 0x15c373802b0362 0x55c0af837f002e 0x554509416b825e)) (q (w 0x17b4474877900b6 0x6840958a89045e 0x1cdc27c848904e6 0x33c10781b30f82) (w 0x1b9c01581b1100a 0x57c1bf801700ae 0x2c43954155825e 0x5ac07f815502bf))) (q (q (w 0x9540a7415582ae 0x30c17985591216 0x1b9c0ab820f025e 0x5560aa801700ae) (w 0x6c40d989d31009 0x4bc02b86e7002e 0x320aac1550056 0xc0aa80c31006)) (q (w 0x3c400b80570dce 0x1fca0abc157025e 0x15c373816b841e 0x55e0ab80f1002e) (w 0x55407580c30019 0xc0ab87f3041e 0x3c400b80570dce 0xe8c0a7400d825e)))) (q (q (q (w 0xac0cc800d122a 0x5c0aa80c305e6 0x5ac07887f3025e 0x3c400b80570dce) (w 0x17c400bc587001b 0xe541c982668057 0x3403785ca80af 0x1c6c0e387108187)) (q (w 0x18543d840eb8186 0x1952078c12b0e0a 0xaf4157412f801a 0x11443d7415581fe) (w 0x233c369415786a2 0x169c35e806f15ba 0x5ae00680030caa 0x4ac09e80cf1205))) (q (q (w 0x340018add02d6 0xf3439d416b9102 0x6f6280823a832f 0x1cea0e9c2370e75) (w 0x146c39d421b8a6a 0x8de280853c8447 0xb9a11dc50108dd 0x34170424d801a)) (q (w 0x99e28083d884ab 0x1512157c00d0a95 0x342a342e1801a 0xd261e3873a85cf) (w 0xf5a1b3c3cb0e75 0xf4439d43698a02 0xdfe006857286d7 0x15ba1c9c00d09d1)))))))) (q (q (q (q (q (q (w 0x14cc39d4395801a 0x8e611c873a8733 0x20ca171c00d05c5 0x140444943a1801a) (w 0xece28088068747 0x25f21ddc00d0c1d 0x36c39d43bf8a02 0xf06006841681b7)) (q (w 0x61a1e3c00d0a91 0x343564187801a 0xf36006885a8797 0x21d21e8c00d0d5d) (w 0x14044cd43d7801a 0xfae280845a87b3 0x174a1fcc00d1499 0x14044d343ff801a))) (q (q (w 0x106628088be882f 0x26ca211c5010f2d 0x343bd44258a02 0x111e2808a968853) (w 0x2a1a227c00d1119 0x14043a4445b8a02 0x118600685f488bb 0x12ca237c00d16bd)) (q (w 0x3444e4475801a 0x121600685f288ef 0x238224ac00d1781 0x343334497801a) (w 0x127600687ea8937 0x1a82232c00d08c9 0x3447b44ab801a 0x12c62808c46895b)))) (q (q (q (w 0x2fea18bc501062d 0x3451c44b38a02 0xe76280839c896b 0x10720a0c5010281) (w 0x1404121441d801a 0x130e00688fe8487 0x132a04cc5010131 0x3406544cb8a02)) (q (w 0x133600687be8197 0x26ea1f7c50107dd 0x14042bc44d98a02 0xce006803289bf) (w 0x2ea271c501144d 0x140419140bb801a 0x1396280853e8647 0x1972098c00d0261))) (q (q (w 0x3401744e7801a 0x13a6283873a805f 0x12f2276c00d0bcd 0x3421544bd801a) (w 0x13ce006860a8857 0x1cea1f2c00d07c9 0xa7c39d44fd8fae 0x13e006804e853f)) (q (w 0x9600685010049 0x1e6a1e4c00d0791 0x3416045038a02 0x141e3f2873a8583) (w 0x63a188c3110e75 0x3402a418f801a 0x14260068a6880ab 0x1eca046c00d0119))))) (q (q (q (q (w 0x34087450b801a 0x4260068108821f 0x2532086c00d0219 0x341af450f801a) (w 0x8d6006823486bf 0xeb2288c00d0ac9 0x3402543ad801a 0x140422f404b8a02)) (q (w 0x44e089873a88bf 0x1cea0f9c00d03e5 0x3413a413b8276 0x3e600680f884eb) (w 0x1cea011c5010045 0x34169407380e6 0xfd600683f485a7 0x2220a9c00d02a5))) (q (q (w 0x1404114400d801a 0x8a628082ea8113 0x1c0a175c37d0e09 0x1a721acc70706b2) (w 0x11d4158437d878e 0x11d607a84450586 0xeea015c02b0eb1 0x10c5f04501845e)) (q (w 0x146e21586ec8a27 0x14861e884691709 0x2d4c25c45238e2a 0x12fc1e888830856) (w 0x298c42845298332 0x14001820f159a 0xaf428283948a57 0x1d1c295870710ee)))) (q (q (q (w 0x1a7444184b908d2 0x68c26b83c707a2 0x12fc2948561034a 0x66429181b30332) (w 0xc8c4874505897e 0x10f418283688647 0x6cc2b088eb09b6 0x2ce2291c0430012)) (q (w 0x101c54c84f113f6 0x221426581e3082e 0x2411d81710f8a 0x101e0d981a3007e) (w 0x2cc220bc0ff09cd 0x1d64156852984e6 0xca2296c5f10b52 0x1bea298c84d03aa))) (q (q (w 0x1a741ca435d86ba 0x120a299c2bd078e 0x147c2994297852e 0x2dcc00b435d86ba) (w 0xd7437e874f045e 0x8bc296801686bb 0x1c32296c6fd0e1e 0x21ac15682731662)) (q (w 0xe52299c22f0eb2 0x1bec37582e70a52 0x212c34e85331676 0xf1c2f885a90ed6) (w 0xd7429680170796 0x12242788acd02a2 0x101c1d88531052e 0x23ac26b8523087a)))))) (q (q (q (q (w 0xd4c0cc84bf1696 0x68c02185050476 0xac37943538366 0x6cc0d1880504e6) (w 0x1bfa1aec3530afa 0x5441ae87030856 0xd4c2b08199097e 0x13c4241435d867a)) (q (w 0x9f43ac452395de 0x1ccc37885f10a53 0x462296c42b002e 0x303401540bf817e) (w 0x12fc1ae852d0dda 0x5441a985610332 0x68c11d852302e2 0x6aa015c5050366))) (q (q (w 0x127c478892b135a 0x133c29181d50056 0x6cc0d185050476 0x112015c3530aea) (w 0x144c04b87b50e62 0x15544b082510676 0xfc01c80050aae 0x2a642ba857d0ac2)) (q (w 0x754282823b156a 0xd4c2bd81b30346 0x25e01589bf06de 0x25c57380e30821) (w 0x26fc1828267000a 0x241a985610056 0x6cc0d1850502e2 0x8bc06e8260812f)))) (q (q (w 0xcee28d86f084cf 0x1c7c00b85f104ce 0x12fc0a88171012e 0x6cc0d185050332) (w 0x11204bc3530ac2 0x5b413687310256 0x2a64015857d0ac2 0xd4c282823b156a)) (q (w 0x1bca0b6c1b30346 0x158409081ad082e 0x29ac0f3840702da 0x8ec0cc809715de) (w 0xe402180050a0a 0x15ec2be81b30346 0x9786a6 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,34458149404665224286699534),(1,1581239),(3,136903090692231),(6,68727060488239),(11,432),(14,12282200097),(15,1085473625417834669),(16,69823804979453883109982376),(17,1040432126954569774),(18,126451555565606),(21,8892398109900865101939),(23,2213843498018149711890),(25,15975173128199684227086),(27,66498963705985443386523794),(32,111610229284998),(34,981897978128760864),(37,8486484122404553154610),(38,76473745654660274002067534),(39,828762940776906778),(42,35738154893344),(43,279801955150999487070983020554),(44,40047192331988312521137636160897663115),(50,119858981978135),(56,23575750664013640577925126),(57,8892371076209278574706),(59,574474001590606476478321647761),(60,76171514199764862038941876),(63,113811735830663),(65,157240296472590),(66,1085468127255666827),(67,1364710544329932814),(68,103371201321300479884058679),(69,1139547611097399374),(70,16644489266),(71,1085462629361762350),(72,72543260780689007853240461),(75,9187546015080217927795),(76,950360137830416499),(81,986407080079843475),(82,9150148076491640414263),(83,34457448275268036261675048),(84,1135039062123708495),(85,8117414157133615882380),(86,1441257444344266784),(87,113809051181102),(88,1794162),(90,409872651033772046),(91,69521277971263347786899488),(92,69519986919880963575038067),(93,35737886392352),(95,66498779238556251163148428),(96,2072690),(97,43433863675930),(98,1139496471322951708),(101,35738154885146),(107,15090724729618744590346),(109,9187564043225643262066),(115,14362787991),(116,12618090910408166268998),(117,76170370343915035891597338),(120,96218877788193),(121,190221619183695),(124,50032745381907),(128,2066283055127843749902),(129,1558357079218675799),(130,13356577748428644048970),(132,14631223328),(133,3383607),(134,12214075418),(135,8043645140254389960726),(137,69823436044572410126647410),(138,563016481593237564),(142,1752057487357558801),(143,160948829460612776952766480390),(145,157232310468630),(146,157232310468622),(147,157232310435854),(148,981828704533741585),(150,9150666030035837517881),(151,428),(152,292760366004445198),(153,199019188731949),(154,4612095881731364880406),(156,10470162465),(157,9187514494833447780466),(159,3800277005204172627978),(160,8486367028261465620518),(162,11806479223652350353440),(163,222104838832168),(169,68723168133167),(170,1414199008578510898),(171,8080619774019407945867),(172,213858702778378),(174,31131758528153741401669642),(175,933978),(179,106115489013793),(181,9187406396345614196751),(183,1085495068377948360),(186,9298276038363923882159),(187,69823804979453883109982342),(188,1504280895925338182),(190,1121528812326477993),(195,931039717331005828323848421448),(199,8855220860884947009568),(200,101716906614955),(201,132506722214096),(203,120410953375858),(213,8560329705974331482318),(215,1121530462130905259),(218,911198831170329078187952701488),(220,1121528813870252205),(221,544755278406032920444406988938),(222,98968060182643),(224,10552519474048621871126),(227,562999985562837024),(228,3288653839),(230,869290946961080462),(233,100617462112370),(238,1657393389933232208),(245,616566985941785177053134708909),(246,1819489987075645487),(247,11806461178465904492561),(248,623997044324482757571686875311),(249,96716463844080292202766342),(253,114363102232747),(256,33851841631294956146851856),(266,7083959599704616329242),(269,136905640812658),(272,7084382987553988771984),(273,1099002567986659442),(276,8560329681782390980723),(278,1785883),(282,4026916890),(283,1117027411990839411),(284,100617327632498),(285,1859699),(286,9150512907648506642489),(287,571954594684755767989782183954),(289,69521019978094682364231795),(291,297140974715081595626671513649),(294,1441187618644951072),(298,1441187618913452080),(299,544985586382290973),(305,37480832969660159066521606),(307,1396179112242372646),(312,1085481321462112365),(314,33538863194144),(323,2072666),(327,1085484072322023622),(328,113648177610738081756774490),(330,76473745654659724246352064),(331,623994626140793145928648589483),(335,5111783787106088958546264502444146),(336,1116998822876577960),(337,1040432681274695731),(341,9298280541962477576307),(343,1693419987324829752),(352,208915598835757),(354,11806479223652350337056),(355,1121528813870227632),(358,1441220604597829664),(361,50033148420166),(363,68727060570129),(366,856711332602670283501880361034),(367,1932092074401251350),(368,1693419988130267224),(369,1441187618913452064),(370,1441187618913386528),(371,1693419988130267192),(372,1035947771532460059),(373,1135039060377985056),(374,1139516820207960209),(375,130304812982440),(381,562977443359727630),(383,162183602864200),(385,128104917229737),(391,75264524642109967228846253),(392,8523364149785433104498),(395,74962256293718162583183475),(397,8523229028602338467990),(399,981898531509198990),(401,569518312498405754068088193139),(404,9298280541963484004523),(405,292764765795909654),(406,14362877975),(407,8560154041396520230999),(408,995413729243398294),(409,68727262289980),(411,11142342383907673399343),(413,8043708257723409154090),(414,1499200),(418,2072603),(420,118211795902578),(425,9298226479522475237491),(428,896338109720951423425948680234),(429,199018182058061),(431,35737282281489),(432,16978993203),(434,11806425149670160719904),(435,117112149532786),(436,963886882650996851),(437,118211661160562),(441,132505983983792),(443,4243021383720855978010),(445,1581110),(446,381),(447,1711436585126035516),(448,1504245711217672206),(449,576949579437753854169768378502),(457,1657386792527921200),(458,1711436585663037500),(460,136905641074802),(461,1116998823077904544),(462,828762948495548531),(464,2147663886),(465,1103499570611110003),(470,508942495779250208),(471,139104395731117),(473,1117027412326383731),(477,30790016974870),(478,869295894897623197),(479,8043753311868605218931),(480,3357699279667998572614),(483,413),(484,63779392602162),(485,420),(486,416),(487,8523382168583599734931),(488,424),(489,13651626542522707107922),(490,65894427117316265315844242),(491,2147696662),(492,981902930294153331),(495,921139219441970303187357696050),(498,48384350666774),(501,9187460451637516640371),(503,623997044287575774020696080499),(504,12618536816798987862086),(506,335),(508,175926222954528),(509,1540279456911474758),(510,1540279456911474710),(511,19647258394225192691040270),(512,1540278906820018198),(513,977399330801049742),(522,1824024375511933004),(524,623997044287575771271648575603),(525,1085487920612253835),(526,129361814882671981649723418),(529,69519986919880963575111795),(530,9298280537015010918515),(532,63228831383590),(533,59379735453738),(534,1558296054712647754),(535,1558296054712647709),(536,562999986502320157),(537,1558295504352788506),(538,8043712772873949134986),(547,623997044287575753677314777203),(549,1085494517749383337),(550,1040449725315334286),(551,63779392733266),(552,121510733349021),(556,139104932995265),(557,9297807598024261525520),(558,9298239943588489093232),(559,824254949143666803),(560,4026941466),(561,14020088512500852465756),(562,43433863675926),(567,175926223011895),(570,14021083914122044334109),(571,4026941487),(572,891425033308082321392344514600),(578,55617339620467223977918496),(585,136904768463029),(586,35738154827808),(587,63228831416362),(588,139103053611165),(589,26391433527334),(590,463901001410535438),(597,4026875930),(598,63225945579546),(599,76171477306276163790143656),(600,623997044287575753677516210291),(601,74055229829061571216269427),(602,1711436585126035485),(606,6577274922),(609,6107168790),(612,96722588789153246367678496),(613,1040455771018829939),(614,571983612963129057768741535770),(617,94907392157221485462020122),(620,76171514199764863649734771),(623,75264524642086874934255731),(625,824256050333294707),(626,1135041810433212531),(627,63225609928730),(628,1121523863517569138),(629,68727060693040),(630,36574286156372784414244886),(633,463920795237351503),(638,9187564043223428407410),(639,8892393620597372199057),(640,63225677144086),(641,1040449725315465331),(642,1067479569349828723),(643,9187496482082192269426),(644,3355828250),(645,6107168782),(647,97311141593120),(648,113255872421914),(649,8117414163180929843339),(650,9335174030109359808685),(651,94908720547991817959211050),(652,75264524642109967430238414),(653,7600878272880251945002),(656,63229167198250),(657,8892398123648451731622),(660,11437526324481114955814),(661,76171219002299194923122827),(662,5030577378573110720973549810827302),(663,76473745654651475627057297),(664,76171514199764864320528555),(672,1135043461982617785),(693,1040432681274695830),(694,11806479192864816627729),(696,8486322025807343861928),(704,134702590951592),(711,13577348635934797389872),(712,76473745650164369345388712),(714,213856219643910),(715,8486466158039661658246),(716,216055242899462),(717,213308745809960),(718,222652312666118),(719,224851335921670),(720,224853617901608),(721,3449143),(723,3514655),(724,3547451),(727,1139543209829384365),(730,3383583),(734,136352327213111),(735,3547423),(736,216057524879400),(739,3186983),(744,3514715),(751,96218407903247),(752,8855301943827094438029),(756,139104396050625),(760,3547447),(764,96768432914478),(766,563016481593065532),(768,15906513073),(771,132505178595344),(774,3547457),(776,1837530776011939919),(777,869298094256513184),(778,869290946961080477),(779,224306009833544),(780,941366125936386095),(786,968390482009923719),(787,3481935),(788,3514703),(790,1040455773166624934),(793,3449175),(795,3514711),(797,3383643),(798,1292583126337929242),(799,3408064),(800,8523206506205483950226),(801,1396163716999209010),(802,3431499767861029175324),(803,3318109),(805,1441220604597829680),(806,131956025983003),(807,1288077325875019802),(809,119859652853787),(811,9335169526511208628397),(813,1116996073896149049),(822,8892375597952793968813),(826,1080983221607956624),(829,869291496649851040),(830,13651113095329869389879),(831,414381198799011862),(833,8855432564711244300430),(837,23878683261840679887962127),(839,14362787863),(841,355820108381552672),(842,3449191),(844,12322888962033217830991),(845,1179681),(847,1067469673812541582),(851,508942496047685664),(856,1135026966690496559),(859,1080969473349263407),(880,11585690321745607589935),(881,10552672603038189617166),(892,15435980899),(901,2842816),(914,74962256293718162583183510),(916,623996742093027874254821384364),(937,14832836817),(938,113813011112078),(939,1360149213027319825),(940,1396179110161997862),(941,2629919),(942,1445705513466978336),(946,1035913683047817277),(947,157236269940758),(948,932357836364963985),(950,3383599),(951,76171477306276163790168236),(952,3088695),(956,3481959),(960,37783101241499018867474458),(963,9335174029561080512725),(964,3506368),(967,1288149345497374752),(968,116562259992721),(969,117112015798416),(972,11806425149669892284448),(974,1734183115005916004366),(975,1080969474155085885),(977,157236269940750),(979,166029477404686),(980,12886081569),(981,11437526296992653131814),(984,1277985),(986,12886179873),(987,2066283055127843782678),(989,1121528813870317752),(990,1771099123350495248398),(992,1121528814205984944),(993,14697373757),(994,1044962122311065775),(999,3416379),(1002,8486322008206566809616),(1004,3099395317540793450536),(1005,1040449725382910154),(1006,3481903),(1007,1396217593001721878),(1011,8486326530506415587462),(1012,16913399917),(1014,3547439),(1016,8855473083357954695207),(1018,1139516820342284448),(1019,1040432131183337622),(1020,3416445),(1021,136352328237113),(1023,213310893555784),(1024,544971292731113504),(1026,1085473625686343855),(1028,3416411),(1034,1139543209829310624),(1037,1040450275608510671),(1038,1044962120432017583),(1039,1040432130981970062),(1041,138548934615101),(1042,1135039611141693582),(1043,824257699667894444),(1044,14631010331),(1046,972895731307700371),(1053,3481969),(1054,138553096110173),(1055,131955691233424),(1058,136351858475181),(1061,3449203),(1062,1121528813870399654),(1063,981898531508961418),(1064,1135039612819210412),(1065,8486484158686758821927),(1068,157232310493206),(1073,166029410222094),(1079,96218408665226),(1083,68723839221802),(1084,132505379938511),(1085,1121528814205796553),(1088,113259361722383),(1089,3481963),(1090,1040455772025577647),(1091,103915594293390),(1092,96218677321870),(1095,3416427),(1105,1711436585461579836),(1106,8486470663288824971398),(1109,106115020226720),(1110,1040449725315760270),(1111,864776898751234109),(1113,1085485721589465289),(1114,1085497268072095913),(1121,1035933475129811008),(1122,9187577558973267247304),(1129,648568377342025760),(1130,119310837670039),(1134,113260167282715),(1135,563012080190742560),(1137,127007620407462),(1138,157783945461786),(1141,138554371711148),(1143,1630371792168960074),(1144,1121528813870252208),(1145,4464621008333423632416),(1146,1040449725517127830),(1152,19193372694),(1156,932356186828890247),(1161,109413756493959),(1166,13208413754460270772294),(1170,1121523315976364201),(1171,8560329705974331457736),(1172,1040455772629491847),(1173,1121530463808970968),(1174,172629432877103),(1175,1080992019110232231),(1176,190221686366282),(1177,9150553451042149302470),(1178,1121528814205984976),(1180,1288072926284955665),(1182,1360143716006101039),(1183,8486488679886492393677),(1185,8523377664984039940300),(1187,1135039612819472588),(1188,106114483200145),(1193,9298280541963484373200),(1196,869295894763380881),(1197,106114684551229),(1200,136902151184556),(1204,96768768565387),(1207,8597218666330316988586),(1209,66498742345067554189582476),(1210,7261672156419722481872720093634607),(1212,16644776141),(1215,1085494518957547718),(1216,1085494518957662409),(1219,1121523315976626377),(1220,132506990485703),(1221,132506990485680),(1222,1277979),(1225,127008761258150),(1231,1135039612752363721),(1236,136905574121529),(1237,9187564032779745624237),(1238,136903762043084),(1239,1121523315976560841),(1243,1441220604597764128),(1244,1139547610493149365),(1247,131957301805227),(1250,100065692762251),(1251,1080992019110232241),(1252,1044962122311327951),(1259,1139516821281800360),(1260,139101174472872),(1261,1842034374364004401),(1262,1288077325875019790),(1263,34456489031063754745643026),(1270,1040445326933483655),(1274,9298280541962209190092),(1278,968375087236817043),(1279,7261726632732959085979889155498082),(1281,199018181902347),(1282,1040455772629557383),(1288,12618090910408166268950),(1289,1612351895497400358),(1291,972895730905047175),(1293,157232310493198),(1294,119861331747017),(1295,1085495067438088337),(1309,9187564043223428407462),(1310,14362534027),(1311,136351656190009),(1312,65894168840374084862853258),(1314,11142090152090762821673),(1315,9335174030110903435477),(1316,1747432393037717551),(1319,1085463728873414798),(1320,1085463729074946190),(1322,932356186829086859),(1323,8486322025257252274310),(1324,96768768704678),(1326,6125540257300004097690147737665578),(1335,12416573609),(1336,9335169526511208620205),(1342,5050924178590775604089392517693582),(1343,12765664862997775466522),(1344,113811198722191),(1345,1121523865061097589),(1348,1396179110161997846),(1350,1794172),(1356,130304208887976),(1357,6789226075725338370219),(1359,111225640025577860217970735),(1362,9335174027362191507637),(1365,132505379938449),(1368,131957033476281),(1373,9335151509361906786461),(1375,1117024664621293736),(1376,16643727447),(1379,16644751449),(1381,1139516820946280621),(1382,96768768655499),(1385,128104850071694),(1386,569518312424582741825109966982),(1391,1396163716999208998),(1395,128106460790951),(1399,130303940485286),(1400,15906463915),(1407,8486470661086043488339),(1421,126458535051366),(1423,1121530463808970936),(1425,828762948898177171),(1430,1630356947285434410),(1431,1135039612819472525),(1433,62871780364736984255660168),(1435,117661100073106),(1436,74962256293718160435437736),(1441,1040432681274720431),(1442,114363102224523),(1443,1121530463204679852),(1444,136901614297260),(1445,16913219699),(1448,75264524642109965081100456),(1450,172627352502319),(1452,14631419979),(1453,1139547610493198520),(1457,13824811023),(1458,1572897),(1459,1139543210835968173),(1466,828762948831068275),(1469,10847144907794660253719),(1470,74962256293718159898493070),(1473,1040445877024596103),(1475,932341891634380939),(1477,26105569286),(1480,1950121864328568870),(1490,162181455118376),(1493,767614100285683728870908674075),(1495,1360184397399408654),(1497,9335174032310597722319),(1498,222654258888719),(1502,68723839205408),(1503,777460801270943853281802534952),(1505,1040432681274704047),(1511,13429788193594314154028),(1512,1010270902270517682980094640178),(1516,2398310943704054120463),(1522,1121528813870096557),(1530,9150404794861318774800),(1537,409863303372996625),(1540,927827291252809756),(1544,1135039612819316912),(1546,9335174030110903369933),(1548,98967926169768),(1549,13208386727914703872047),(1555,1139547609419407541),(1559,138553095847963),(1563,119860592492571),(1566,1040450275608486038),(1568,1135039612752240809),(1579,8117553800061904306330)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2387278 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x486388852d0e05 0x10ac376823d0eb1 0x1d6419d41218242 0x17c409082f304e6) (w 0x5440b881d5002e 0x12fc015809716fa 0xfc282823b0332 0x15f42b081b30346)) (q (w 0x10ac399402b86a6 0x6cc01581a4812f 0x1bfc21886d08057 0x5b621586d28243) (w 0x1ed417141ad888a 0x6b41bf86a50c1a 0x94428981211046 0x29bc54c824f11d6))) (q (q (w 0x6cc0d281a30182 0x48625f81990056 0x9b62178c090859 0x18ec34e84b502d9) (w 0x11ec11183b104da 0x83c0ba81ad159a 0x66425f81210a56 0x136c182854109ae)) (q (w 0x23ac12885130492 0x2a6412781a50182 0xac0d981a314de 0x484215871a8243) (w 0xac0608199097e 0xb0c41484aa8243 0x144c09087350dae 0x29bc54c824f04a2)))) (q (q (q (w 0x69447581a30332 0xac05880c10366 0x12bc0e98a9a8243 0x69404280731532) (w 0x6cc06084d70346 0x5d60f3876e82db 0x1cd429587030c96 0x31c207871e835b)) (q (w 0xabc12f84150826 0x12240a88ae70ca2 0x11c414b852308d6 0x220c25c8467035a) (w 0xf4430186910be2 0x12fc37883c7002e 0x135c0d181a50332 0x3040d984db06ae))) (q (q (w 0xac090816d0162 0x31c1ea8222835b 0x146c12d825f044e 0xabc2f8851d0826) (w 0x24058801705ce 0x2b340a88ae708f6 0x66425f848909e2 0xc140d284d70346)) (q (w 0x5b40d980c109b6 0x1a440d6802b0242 0x1c6c32586fe8243 0x79c10781d38856) (w 0x12fc301812110a2 0x30426b81a30332 0xf1c0d6802b0366 0x18340ba81d28243))))) (q (q (q (q (w 0x6b4090852b002e 0x68c0d28199097e 0xac06081b309ae 0x5d6215823c8243) (w 0x2a64164842b0a2d 0x66425f88510606 0xad40d984d70346 0x2c406080170b52)) (q (w 0x5d4402820f0056 0x135c0d18199097e 0x9cc0b680c10366 0x1bc20bac02b0242) (w 0x9cc0b681750502 0x48601580b10242 0x12fc09080970e31 0x25e01580b10332))) (q (q (w 0x48627e846d0a0d 0x9cc0e983c70c05 0xca458f8b4703ce 0x5f454c821b093e) (w 0x25c26d836f0346 0xac06081b309ae 0x74a0b6c4bf0332 0x18340f384f11352)) (q (w 0x14ac0bd801715de 0x140cc84bf02da 0x2a64090821b034a 0x136c1b781a302fa) (w 0x6cc06084d7012e 0x9520b6c02b0162 0xaf40f384f11352 0x14ac0bd870315de)))) (q (q (q (w 0x220c25c84670a62 0x1cd400b83d10c1a 0x2a6410d812102da 0x141b7809702fa) (w 0x6940d184db09ae 0x12fc01580b10182 0xdfa015c1b30332 0xe7c0fd40978ff2)) (q (w 0x5b601581b309b6 0x1bcc07a82bb06ed 0x3d636c865b0e0a 0x3a43798b910c71) (w 0x22c58f841304e6 0x1c7c05f872b01ea 0xde445681710c82 0x15ec2be85610182))) (q (q (w 0xe402180090aea 0xfc1c783090d3e 0x54427785e915e2 0xac5a28601159a) (w 0x6cc0b681a3034a 0x3a621486da817f 0x54405f84290e6d 0xe3c3008309159a)) (q (w 0x68c578803f168a 0x6cc0b680c1034a 0xdbc0fd403f8056 0x6cc015803f137e) (w 0xfe1e386788057 0x2f4205fc48b1425 0x3d612683f913b6 0x160a0b6c14b0b21)))))) (q (q (q (q (q (w 0x3441fe41758ea6 0x4bc31b80c10772 0x68e143871f0826 0x5c30687b50159) (w 0x6ce26a8aba835b 0xa6437383370de5 0x4ac07a41d394de 0x1bcc1ba822f0236)) (q (w 0x16441278251154a 0x12640d981d3029e 0x1ce437c8307035a 0x9cc2a180c10ace) (w 0x1fb430683cb1096 0x107c21082db002e 0x1cdc0d185511562 0x1584001810881eb))) (q (q (w 0x258207ac0f50e0a 0x4ac5b2869b05da 0x271c5ad40f581ea 0x4ac5b282f505f2) (w 0x5b45ba41ad8842 0x158408441b38182 0x6cc0d181ad03a7 0x276417a40f581ea)) (q (w 0x74a0d6c1d30256 0x235413781ad16ca 0x121c31684a71562 0x8ec0d180f50906) (w 0x8bc28440f58182 0x6b62b086fc8347 0xb320d9c0b10de1 0xc241df41d38ff6)))) (q (q (q (w 0x3fc0d941fb8e3e 0x8f61d584fe8367 0xa42124c0ef0959 0x42c31b86911422) (w 0x2b1c0698a890bde 0x4ac40a85610e3e 0xea410b84fa81a7 0x205426883070f52)) (q (w 0x2aec3da410b8256 0x1474095881509a2 0x85c3d440d381a6 0x1344069898b042f) (w 0x160a069c12b102a 0xb5419c83350326 0x5341d984d11576 0x34e06980c08327))) (q (q (w 0x93e16782d50f69 0x1ed402880ab006d 0xecc1f984b30f26 0xde095814d0b06) (w 0x42c01b84550f69 0x85c5b3898b0cae 0x93c40a84d10182 0xde095856101a6)) (q (w 0xdc09588150b79 0xdc22c87b4806f 0x14bc254823c80a3 0x116402887a909a2) (w 0x24f439b4037806e 0x1b9c11480170fda 0x153433681e7040e 0x160c29b814904b2))))) (q (q (q (q (w 0xc8a028c4d10182 0x8bc02540ab87b2 0x12e1bc80ab0e3e 0x5243e0820716a1) (w 0x1b9c33e89748157 0xc8c10384890e3e 0x13ec27b86951096 0x2ac02583cb10f6)) (q (w 0x8ec028808b06f2 0x9642c1851d0a6e 0x158416a84d10182 0x12c28a84988097) (w 0xb4c34c81fa80a3 0xf44313872b0e6e 0x34e04584550182 0xe4406985771255))) (q (q (w 0x146025856100a2 0x1c7c1e586330111 0x115c0288413135a 0x12e2b080c10096) (w 0x26244bf40518326 0x226268823b0932 0x31c11785bd0775 0x8bc1e440d3881a)) (q (w 0x2242c1851d0772 0x158439584d105aa 0x42c069871e8217 0x8dc1f38051075e) (w 0x2242c1804b029a 0x1d12028c4d105aa 0x24f43834089927a 0x5c3f680891002)))) (q (q (q (w 0x29c432b86e703ce 0x12c01b83af00a2 0x146030849c8097 0x302044c77907a1) (w 0x9642d7404b8096 0x15415d80c481a7 0x9643fd80370096 0x95c368403781a6)) (q (w 0x8bc01b87030e1a 0x158402580d30182 0x3160d08b86806f 0x11a415d8b2d0dad) (w 0x220c17482ad06b2 0x5c1e884e70b52 0x5d2085c22f06f2 0x664085808b0a9a))) (q (q (w 0x15840a4857103d6 0xdc05580d30096 0x13ec12c80c10476 0x306a045c4d109f2) (w 0x68c1e582e90d2a 0x13e4244808b0dce 0xdc055804b0ac2 0x96426880c10476)) (q (w 0xba40ad849a8117 0x81c37381a3033a 0x12c2b0808b03ce 0x30411d80370156) (w 0x2b201bc25909a2 0x2dec12d404b8ff6 0xe7c27d408b84ba 0xf8422740ab899e))))))) (q (q (q (q (q (q (w 0x2b4c0a740d3876a 0x2a605487128217 0x81c3dd85811255 0xeb439c41498416) (w 0x64e13e82e282eb 0x1c3a0f5c2df025d 0x228a0fdc823115e 0x1304290420b86fa)) (q (w 0x386070845e842f 0x2a028c1f700a1 0x8a63d481f780ea 0x23142ac82650a05) (w 0x1d43c88388846f 0x2cc0fb838e847b 0xe820fbc405142e 0x7dc00180c70f52))) (q (q (w 0x1841d041f780b6 0x7de0fb838e849f 0x70412ac0ff0c79 0xcfc00583510d82) (w 0x44a0e0c3b1049e 0x702089c50311c6 0x285c0fb80030f52 0x70606380b3080a)) (q (w 0x1b04127c2550ecd 0x95e001870a84ab 0x10cc414814305b9 0x95e00182570762) (w 0x48c144805f03e5 0x18342df824d024e 0x95c38182b9002e 0x95e00187a9056a)))) (q (q (q (w 0x95c00187a9021d 0x7840f382550076 0x285c0058351008e 0x70437380b3080a) (w 0x7dc19f80030f52 0x2cc02080c70762 0xee0fb8405142e 0x2cc2028a170015)) (q (w 0x2d940ba87048083 0xe340f283a70dce 0x1d413282730006 0x10402380410076) (w 0x1be4286404183ee 0x9a411383cb1096 0xd2420283b10226 0x1cdc2458024821f))) (q (q (w 0x24bc2ad873d0e72 0x8dc18b402582a2 0xf9c202810f004a 0xe9c1d283490476) (w 0x1d4020838d0f22 0x101450b800b0076 0x2b1c1fe40258166 0x1c38f83cb0c66)) (q (w 0x2cc1d880c701ca 0x102459b4025804a 0x1b12012c0b3004a 0x39a01dc6b91836) (w 0x6c0054041804a 0x104204838f0166 0x113c54186ca8037 0xec23480bf0912))))) (q (q (q (q (w 0x56c1e5869500a2 0x5c2f8815b0fbe 0x5dc39c87370de6 0x1411e8a550dce) (w 0xec4063828f0036 0xf142048405004a 0x10e402081970476 0x9405989c48037)) (q (w 0xd54484800a804b 0xefc18280b3004a 0x10400d84050812 0xe8402d884e8077) (w 0x6c20480c70d36 0xd243128041004a 0x2cc00580410076 0x7ec24a401b804a))) (q (q (w 0xee2368222804b 0x1063f881c50ead 0x146173851f0e7d 0x97a059c4750e55) (w 0x8244eb40e5827e 0x39e56582f905ea 0x3c436c80ef0219 0xa6c14e814f0c2a)) (q (w 0x13a2078c00305b6 0xe4c0a784890492 0x82410182b50db2 0xbe417a83bd03ce) (w 0x1bcc3f4803f01e2 0x258201fc7390006 0xfe01f80e70fea 0x39e00183610de5)))) (q (q (q (w 0x83402d869b0741 0x1cda078c1df03ca 0x79c0eb858f16fa 0x119c455873d0e72) (w 0x1fa407881990972 0x223c12f815101ce 0xf3404685a30cf2 0x1bcc06783cb078e)) (q (w 0x39e139803f0006 0x80c0ef81b10c25 0x43e0ed81cc81e3 0x1fd439286150151) (w 0x44e52a800a8153 0x104419f8b5906d6 0x2a4233847f11de 0x2c4087857102e6))) (q (q (w 0x2b7c12f871f018e 0x80c13980f102a2 0x223c1e585a30e7e 0x39c0a787f5079a) (w 0x1ce400186f3007e 0x2a44ad81148153 0x53c10187f50e7e 0xfc39e873901ce)) (q (w 0xef436c403f94de 0x4bc2d380cf1202 0xfe01f80030de6 0x22ac17c8a6f0541) (w 0x25ba054c03f041e 0x13e40d880a90f82 0xbe453782ef029e 0xfc10782f71156)))))) (q (q (q (q (q (w 0x3ec072403f8006 0xf2c1dd83d70b46 0x2a60d386f30e6e 0x77c02d81510201) (w 0x33c054832914a2 0xc379827312c2 0x1164107803f0256 0x20140f88c108153)) (q (w 0x83c00184590152 0x83c3948c108153 0x12b406040e58152 0x1bcc16886d901de) (w 0x25ba073c2b50006 0x39c60880e50362 0x3964028003041e 0x20243fc80b10165))) (q (q (w 0x286c11785b70f9e 0x2ce0f0805b05f6 0x3bc05981990955 0x31040a782c90db2) (w 0xfc09586f30e7e 0x201415a8003041e 0x2bba059c01f01ca 0xb2c0a788b502d2)) (q (w 0x2014072801f0166 0xd143db401f841e 0x4ac0678a5902a2 0xfc00f8273041e) (w 0xde00186f3006e 0x13b407f851f02bd 0x12240a880cf0f6e 0x4ac379885114b2)))) (q (q (q (w 0x9cc054873d0006 0x83c01b873f007e 0xc0548845003e 0x11a4099401f803e) (w 0x9fc13b81630b36 0x2c41178a8904c2 0x47402f85990b9a 0x1cac36c813d0d86)) (q (w 0xe8442c80fb01ee 0xc37983d70986 0x168c09785a70256 0x1ce41e6888f0796) (w 0x70c00186f3019e 0x91a00fc03f003e 0x82c02a849507c2 0x6c61e40378666))) (q (q (w 0x4dc05d403f9036 0x2a61fa838080bf 0x2ce01f87530fb5 0x16fc12685df024d) (w 0x3f409240e58c1a 0x230c25e40e780d2 0x3f606783d681e3 0x93202fc1ff00bd)) (q (w 0xc1a080c1250eb6 0x48a087c331078a 0xb5c39c411591ca 0x4ce38286c30e7e) (w 0xf3a09bc0ff0229 0x5143a540df81be 0x4fe3a687090dee 0x1244239832705c1))))) (q (q (q (q (w 0x5ce10389aa82bf 0x2b20bac5bf002d 0x2dd2056c705051a 0x1d433a41979646) (w 0x69e1c783870816 0x1f9a0d8c4351159 0x60c5df41c18386 0x18342d482e505c6)) (q (w 0x75e1398054839b 0x126a0edc0d10741 0xf443ee886317b2 0x2f605e81ba83bf) (w 0xa52071c00901c5 0x5d450d41bb88b2 0xaa40e741758da2 0x18343f6812505ca))) (q (q (w 0x73e3c480170b4e 0x1f1456684f50715 0x1c120f0c17100fa 0x1ea400b860d0ada) (w 0x784373841b0006 0x2c411d873f06a2 0x49a0f0c41b0d86 0x169c02d80030452)) (q (w 0x1f405c80c7025e 0x2400283f70b2e 0x108a05cc0b106a2 0x169c3d48127018e) (w 0x2402d807d025e 0x78420d80b10006 0x26b4056873c83e3 0x31c4c683d6815b)))) (q (q (q (w 0x1834056840d03ef 0x1ea400183c5002e 0x21e41cf83c502ae 0x22cc20d80030716) (w 0xd440f080b90e3e 0x12540a040ad83e2 0x79418481e702a2 0xd4452a881f12d2)) (q (w 0xf402180b10006 0xf411a86e6807b 0x1ed4076800303f6 0x1a9c0ba403d8006) (w 0x4c436340b98006 0x1adc05c87090dba 0x16c03a807d0dce 0xc0fd801d015a))) (q (q (w 0xe2c1c884ea8173 0x7ec35b86a70e1e 0x89456641318006 0x5c45be89250342) (w 0x8920bac003103e 0x12aa0f0c00309c6 0x2b340a880e901de 0xc240cc81a103c2)) (q (w 0x22242f08b8681d3 0x29540ba80e90092 0x2c411d800306a2 0x4c40c7870881d3) (w 0x2b41a880e90dce 0x2e400181fb003a 0x7417540e9807a 0x4c605686e70006)))))))) (q (q (q (q (q (q (q (w 0x5d61a880050b2d 0xf1421e81f70661 0x63e183835102ea 0x5c456681e70929) (w 0x1da43aa818f0046 0x2e407481310386 0xd440fd803d003a 0x4ca00ec0b10006)) (q (w 0x5c40ba83c50f22 0xe2c0ab801b0132 0xc1a8807d0eaa 0x8e00e80ad0162) (w 0x55c1808313034d 0x6c121403d86a2 0x2e60588005007a 0x2e40ba8a3d0845))) (q (q (w 0x120205cc0b10012 0xc544d78387157e 0x4c602d886281d3 0x11f41fd85551581) (w 0x544098838f0612 0xda41d1809907c6 0x3a40ab83b10036 0x4bc00b86370fda)) (q (w 0x2438f823b0996 0x2e437380b106a2 0x3a6056801d0046 0x9ac08b824b0379) (w 0x8ec4e48ab10286 0xf403a80350036 0x3a4456803f0166 0x7408380230172)))) (q (q (q (w 0x2c400183510012 0x1baa004c561015a 0x295a00dc495095a 0xd4445680050086) (w 0x1cfa00ec00900fa 0x1d4c212873d0bfa 0x55c21e81fb087e 0x21e427a852b078a)) (q (w 0x1584058838b0eaa 0x2400e8a570342 0x1f40028351115a 0x6d43da80248047) (w 0x1d4c34183ef041a 0xe2c1c8875508a2 0x19e40f383510ac2 0x4ca012c07d078e))) (q (q (w 0x10f41e28791003e 0x2c41c58023004a 0xd4400e8561115a 0xbcc025401d80fa) (w 0x55c04a82d90256 0xe2c3aa83c5107e 0x62c223818d0072 0x5c306817b0296)) (q (w 0x29545668ae710a2 0x1452b81a10ac2 0xd4445680b1003a 0x2fd2011c00900fa) (w 0x183424a82e303fe 0x14a43a74025802e 0x50401282bd0dfa 0x5c2f8860d027e))))) (q (q (q (q (w 0x8c3c8869b003e 0x62c0a58851088e 0x2b340a8817b15ce 0x158452b81a1003a) (w 0x295418480050162 0x1f41a888ad0716 0x7ec00d401d8012 0x158408380ed0f6a)) (q (w 0x25a40f380090162 0x4e434783d68037 0x41c4b4801b041a 0x6e00e800901da) (w 0x8e5668ae710a1 0x17c41268adf0dd5 0x37437940258c1a 0xd638f86390802))) (q (q (w 0x136401a87fb0049 0x5440ab83b107c6 0x13d414b848300b2 0x2954184802303ce) (w 0x8ec2b080090e3e 0x165c1c588790162 0x1ea40028755003a 0xd4400d841b003e)) (q (w 0x81c062402380fa 0x6dc02440238046 0x222404840258342 0xd603e80250092) (w 0x1c1201ec75318ad 0x4443da81fb092a 0xf40d7855904a2 0x8943c880930a76)))) (q (q (q (w 0x120c5be84a70216 0x9401a803903aa 0x142cb838b03ce 0x2c411d801d0ac2) (w 0x7c03e801b06a2 0xcbc1f2401b8046 0x7c184871f0d1e 0x5a452a800915ce)) (q (w 0x1400e8597159a 0x6e03e83510036 0x1d2a00ec75708b9 0x1b2a00ec01d0eae) (w 0x1c7a00ec01d08b6 0x8e1d8868f03d6 0x1240cc801d07a5 0x10641b887ed1096))) (q (q (w 0x21e418380170796 0x1b9c45683c50806 0x1d541c585610036 0xec400480b106a2) (w 0xd441c783090046 0x1844ee401d8012 0x4bc2d386f30d86 0x4e40fb810f0e3e)) (q (w 0x7421e815706da 0x1d541c5801b0dce 0x1b6200ec00906a2 0x1a743f4873f096a) (w 0x15840ab843f078e 0x7420d8351087a 0x18dc1f8871e8047 0xc243c8812f078a)))))) (q (q (q (q (q (w 0x241a8838f0716 0x1d5401183b1003a 0x1d434d401d86a2 0xd2c25d4023803a) (w 0x71400a859f0c3e 0xe84092809d10c6 0xf34447812f0b4e 0x9600b87ed0f4e)) (q (w 0x1d409880410fa9 0x12fc1ab8024806b 0x21e445984fb060e 0x1fb43d381e7006a) (w 0xf1411d8177002e 0xa4002842706f2 0x16c00d86e70012 0xd440588023003a))) (q (q (w 0xdcc041840c804b 0x1fb43d381e7006a 0x2cc09780170b4e 0x241a88025087a) (w 0x7402d801b0dce 0x277437940258046 0x7402d812f0b4e 0x24012871f0046)) (q (w 0x3b426981ac803b 0x7400b85a9020e 0x68c00d86e70012 0x6c37380ed0162) (w 0xec405a4009803a 0x7643786e68037 0x284a011c1711475 0x6a44ef40258112)))) (q (q (q (w 0xd1c50140298306 0xe618680a8806b 0x2ea01ec22f0ded 0x26b4495404184e6) (w 0x137c4284043858e 0x26b43dd4049893e 0x94c0214059858e 0x16d4091405980b2)) (q (w 0x20e18d856a80eb 0x9cc40f805b0201 0x138c0f38b751832 0x874225408982e2) (w 0x24e40e86e68123 0xadc15c817f0401 0x2560c988010f56 0xbc2019c033002d))) (q (q (w 0x19ea04ec219053a 0x1ce2054c12b1292 0xb4439f800d1822 0x1b9c0ca829d0736) (w 0x1bcc09582f90296 0x2a6054801f0006 0x1ce4060800d0e7d 0x33c16481670a02)) (q (w 0x87c10c8213029e 0x1b9c00186f30152 0x3634d87b1003e 0x2d92054c2bd0d99) (w 0x6440f2400d801a 0xaf42fe40ad83c6 0x296052874e8167 0xea05cc1fd0b35))))) (q (q (q (q (w 0x1ec373403b8732 0xce0fa803281d3 0x41e20784030821 0x145c1831d1481) (w 0x440098428800b 0x42e0c18a448027 0x2972087c2070dcd 0x5f437341118572)) (q (w 0x48e139850e822f 0x58c095c59d0b9d 0x4e62658b388263 0x122415787710eb1) (w 0x180c0638074827f 0x1ce415d84c9099a 0x2b42b540758db2 0xde15e80368283))) (q (q (w 0x1bda0a5c7390e7e 0x22a01bc6eb006e 0x7a40e64157974a 0x59e1628a4882c7) (w 0x20e0b880830281 0x12e00b860d0095 0x494063805b0105 0x50609785a707ae)) (q (w 0x8b40a0416981fe 0x1bcc117809482eb 0x3fc49c87050e7a 0x183409785a709ba) (w 0x5d40e180170be2 0x1bcc0a2873e812b 0x5d638281458e7a 0x25600680950e55)))) (q (q (q (w 0x5de373806f0a15 0x304395800d012a 0x3fc0a08174812b 0x5dc04a80170c1a) (w 0x133204ac72b001a 0x9cc1514175818e 0x16dc3e7813502aa 0x3fc15e81750ece)) (q (w 0x7b414580ba82eb 0x8ac15c8bb5028e 0x16a449682350462 0x50400b850b0dce) (w 0x25437f8c370e32 0xcfc303838a82ef 0x184226871f14fe 0x142c40480c700b6))) (q (q (w 0x1b9c07f863f0986 0x3f20b4c17702d2 0x5a408440fd845a 0x71c0ba86e682d3) (w 0x8cc5da85e282ef 0x62e0b480c082f7 0x5de37f81770e35 0xaf40bb80cb0dd9)) (q (w 0x25437f8c370e36 0xc7c40f40958316 0x1f603f800b00fa 0xcfc02d801b1265) (w 0x1f6c1c68301060a 0x234a00dc3191286 0x1c1400d83a70c32 0xc64188807d0dce))))))) (q (q (q (q (q (q (w 0x130a00dc169012a 0x6e00d871f01a2 0x32e01f89791285 0x23d406381350e7d) (w 0x32c43c83490ff6 0x2540c581690e0a 0x37409a40958036 0x1cfc39e86f304fa)) (q (w 0x6c38f818b0e0a 0xc4403e401b812a 0x6c395407d8632 0x104c0a8813e8037) (w 0xfe01f862d1392 0x1b9a00dcb650035 0x67452e40958282 0x25606180948197))) (q (q (w 0xa1c39a40d181fe 0x183439784c9057a 0xae4065413f802e 0xd940fa828502d3) (w 0x18343f686e70f32 0x11c40bbc0170282 0x1cf439c80ff04b2 0x6c09f418b8036)) (q (w 0x6c39c413f8316 0x62e06887188037 0x62c0688c3702ed 0x346395825908e2) (w 0x56415c82b70171 0x1fec37980550176 0x34428584c300d2 0x2e639587130036)))) (q (q (q (w 0x1422680e30361 0x17c361400580f6 0x28fc1d686e7000a 0x37426140058632) (w 0x6c002871f0de6 0x142a002c13f0172 0x14395401b80b6 0x2ef2002cb650e0a)) (q (w 0x1ac38d8b8b02ce 0x7f40ab406b80de 0x1a2a03dc2b9056e 0x1a4c1d081f903fa) (w 0x1c6c03786e28173 0x2f0c37386e10bfa 0x169c2d481e704e6 0x4bc00b849500aa))) (q (q (w 0x10fc002856103f6 0x2d8c431404b8096 0x54437380170fda 0x8ec25089930f8a) (w 0xf1c301814481a3 0x118c39c40d181a2 0xf1c34e873d0e7e 0x12c229845101a2)) (q (w 0x1cfa025c43f000a 0x1cf43da84530166 0x12e002843f0096 0x21ba04cc4090131) (w 0x592059c81f008e 0x1e9c0bf80150256 0x119443180fb01ee 0x964238809500de))))) (q (q (q (q (w 0xe8204ac0170fda 0x2e2c0ef8015802a 0x12ac524823100d6 0xaf45de82c510ee) (w 0x180c04a871b033a 0x5e4059406b878e 0x264389843d067e 0x22140b880ed0612)) (q (w 0x1cf403586e70282 0x14025823b0ac2 0xc82025c12f0c52 0x1b9c13988851226) (w 0x122439e806b00a2 0xf1c348804b124e 0x12e002823b0ac2 0x260425081ab133d))) (q (q (w 0x8ec00285610096 0x142b081448097 0x12e02583c70c06 0x1b9c39c8b630065) (w 0x146025823b0272 0x1bec3a585610149 0x2e2c061808a80d7 0x3640bf859b0b8e)) (q (w 0xcac3ac82b9056e 0x4b401e88010326 0xf1c30187170dee 0x64a01ec3cb0b46) (w 0x23cc400822f00f6 0x1ac01e86f30ff6 0xf1c1e586030b46 0x14238804b00a2)))) (q (q (q (w 0x1fec06e8500807b 0x1c145b2803c8097 0x1b9c11f8476807b 0xb340f382731786) (w 0x15843a782bd177a 0x37c38f83c70c06 0x8ec502800b0136 0x2a028c0050012)) (q (w 0x98449480c7079e 0x18b425181510042 0x8637d80091392 0x47c15c819b0559) (w 0x190c07d801104f2 0x1c7c133864f13ba 0x169c2d185a90042 0x4bc1e58017045e))) (q (q (w 0x8ec00280510df6 0x2406f800a8043 0xbf40c34051940a 0x105433080ef0892) (w 0x51c2e0802f0c8e 0xb041ca828b06c6 0x147c16682c50bfa 0x26c2b0873f057a)) (q (w 0x2814028871f0016 0x2411d842708e2 0x5c30684dd000a 0x841e3869d0d22) (w 0x9f401f4051807a 0x12c379403f8de6 0x84028803f0e3e 0x5a2010c03d0476)))))) (q (q (q (q (q (w 0xeb40fa86a7048a 0x96409c87390dce 0x8400b87ed08e2 0x8bc321403f8476) (w 0x168c01f86f30ff6 0x8418b871f0796 0x2a010c03d0476 0xfe0b8803d832e)) (q (w 0x2c43828b650041 0x3640934005800a 0xce03780328043 0x29fa025c5110e55) (w 0x98a028c72b16b2 0x2cb407c84b700da 0x1c4c025835b0a16 0x1be4395822d16b2))) (q (q (w 0x18fc44784dd0ace 0x98a035c561000a 0x3c25e84b701f2 0x24c41b184c30a16) (w 0xbfc0b0406f896e 0x11cc60181ef0922 0xc2436183db0852 0xe2c1c783a710f2)) (q (w 0x223c037833f0686 0x183402d800f0d2a 0x130c1e5863f0ba2 0x1cdc09780170a16) (w 0x137437c872b0e7a 0x1be0358567000a 0x180c08f81ef00e1 0x4c06a819b033e)))) (q (q (q (w 0x130c27381a3078e 0x8b439e87370a16 0xde4002806f0e56 0x1ffa009c56100d6) (w 0xd6c07c8595076e 0x2d6401a80f30616 0x4bc2e887130096 0xc7c0f240358e56)) (q (w 0xadc118815c8097 0x1a9c4968067098a 0x12c373406b953e 0x16c0a8803500d6) (w 0x142c05f83090032 0x1cf439b8739123a 0x19e437c872b045a 0x16a41e58695078e))) (q (q (w 0x4c31f888f002e 0x12e2009c561000a 0x1f6200cc19b098e 0xb040c1835b07ba) (w 0x1542fe82c502be 0x1a4434e8695111e 0xaf45de844f0c06 0x147c1e383cb0c7e)) (q (w 0x1be439e87370e7e 0x12f2002c0050026 0xf7c15284b9179e 0xae42d086770d1a) (w 0x4e1e5884b056e 0x4c0c2817f0049 0x4e23480550176 0x12f400780310b39))))) (q (q (q (q (w 0xa9c15283d7024a 0x51c34683df0462 0x169c15b82b90b42 0x961e5884b025e) (w 0x7cc2ce805d0249 0x80408e80cd0192 0x60c14181470b36 0xd62b086528063)) (q (w 0x118404f822b005d 0x14382402f87ae 0x7f40fc811e800b 0x302025c69300d2) (w 0x9cc027405d800a 0xf0c2cf862e809f 0x17602e873e80d7 0xa2037c07f0dcd))) (q (q (w 0xac416689b7013e 0x16d43e7860302aa 0xa607f82bd0b6e 0x152038c28d00a9) (w 0x1c4399404f809e 0xaf402782bd01fe 0x180c0e9407180ba 0x2c4038805d078e)) (q (w 0x165b28705000a 0x1764d68a47060d 0x22044b9808703a1 0x2f9410386e70286) (w 0x79c0c48aa5029e 0x3054267836d06e2 0x261c02e8305058e 0x144268151093e)))) (q (q (q (w 0x1eec0a4822080bb 0x6ac187851911e2 0x1745a54071893e 0x176002823b00e2) (w 0x53c10889b916a1 0x127c0dc88f10122 0x6ac20f8a4680f7 0x1ee24f807b1556)) (q (w 0x1411d805d1696 0x20f40fd809680bb 0x944325811b0c0a 0x86c249855704e6) (w 0x5f435886e680ff 0x1fc03c814f12e6 0x2cbc4a981b90286 0x24d425f88f103ce))) (q (q (w 0x127c0608947060a 0x1e600280c10e7e 0x17403c83910089 0x86c0208556808b) (w 0x23c404881e7029e 0x1402e849f0372 0x3b40754041808a 0x6fc37386b10232)) (q (w 0x1f044288c1100ee 0x155c0608123053e 0x36c20f83e907da 0x10455583ab0732) (w 0x1424f805d008a 0x309c0b880ac8083 0x17611d87c4808b 0x2dd4577854f1575))))))))) (q (q (q (q (q (q (q (w 0x12940b880750112 0x1ef203ac4a7029e 0x2d8c03bc1f5033a 0x8b461380750dce) (w 0x3c02540758e72 0x3e37980b90a16 0x1c4c395873900ea 0x3d2025c041000a)) (q (w 0x1dc39c407582e2 0x1d43738b63045a 0x12c00280758082 0x7d4080404b8212) (w 0x1ce402e86e716c6 0x15741398041045a 0x1ce2025c0050096 0x3e389872b001e))) (q (q (w 0x1403a80410096 0x1d74373404b8212 0x1ce415e81750992 0x3c389872b0e7e) (w 0x82007c0410096 0x3040a5402180da 0x142a18041001e 0x117c57f871e801f)) (q (w 0x12e14989fc8083 0x4840be8173029d 0x3ec07b815c80eb 0x1d6555807480ef) (w 0x1b9c028804101e5 0xf5c06185d1018e 0x8b43958713025e 0x185c1cb81288083)))) (q (q (q (w 0x66c24285a10402 0xa0c14484430882 0x4d433f811504e6 0x1b0a028c2bd0e56) (w 0x144014893900ea 0x8b439582590386 0xa409b405189ba 0x144373878f033a)) (q (w 0x4ec060873f057a 0x146395871304b2 0x844527802b09f5 0x18c37383910d86) (w 0xe410a84f300b6 0x1cdc00280510e3e 0x2d64116872b0e26 0x5540fe80a68057))) (q (q (w 0x9cc0cd87cf090a 0x4d408a824f0b6e 0x14615e82590ece 0x1b407980a100d5) (w 0x10743d180e70ba2 0x110402880c70052 0x30439f82bd0f02 0x1cac38983f704b2)) (q (w 0x1a402b402996b2 0xc3401c84f30782 0xac39c80290e3e 0x1cac1168b590082) (w 0x42400787370e26 0x26b4272840c801f 0x1c2014c2c70086 0x122015c23b00f6))))) (q (q (q (q (w 0x26dc16681e704e6 0x1062b0800e8073 0xe72021c4210555 0x8ac03b40498532) (w 0x11e4137405190c6 0xe8406b80c70cca 0xf2c34a812f0b4e 0xa9c0eb826a80af)) (q (w 0x22941d8850d044e 0x169c1d08125018e 0x18e1e5884b025e 0xa202ec49f00b9) (w 0x79c3ce8059018e 0x67442683ff02a2 0x1743738b630476 0x3c2b0873f057a))) (q (q (w 0x276c3084029800a 0x149429381dd0726 0x1fa43e283950912 0x18143fc87130476) (w 0xaf426486091076 0x1ce400785610e7e 0x7d43d340598052 0x1db402c86e716c6)) (q (w 0x1cfc15e84c90c06 0x3c01487390ac2 0xac01c873e8053 0x1322015c3c70c06) (w 0x180c01587390f86 0x140078029078e 0x13740e180308053 0x2d8c0288b548057)))) (q (q (q (w 0xbc00c802b0dce 0x2ef416681830df2 0x180c2b0873f057a 0x1fb409785a7078e) (w 0x6639b80170b52 0x9cc0cc851d14f9 0xb3410b839503ce 0x1cfc3f482bd177a)) (q (w 0x1be4031805b0082 0x1ce401986e701c2 0x180c389800f0032 0x18fc44783c70d3a) (w 0x6600280290e6e 0x3ec21481c900ad 0x1cdc2a1804f0df2 0xb34139818309ba))) (q (q (w 0x158439f82bd177a 0x1c7c18683c70c06 0x92015c7370e26 0x1912017c473091e) (w 0x11cc1a080d3091a 0x3bc37c81051146 0x158439f82bd009e 0x1c7c186802b0e72)) (q (w 0x18fc34a888f0032 0x1cdc1e3869d0796 0x1400784270052 0x3e00780b10e26) (w 0x1caa00cc1810261 0x7c37340298986 0x1c4c09785a70f1e 0xc117808c8057)))))) (q (q (q (q (q (w 0xc4058802a8063 0x3dc00c82608063 0x1a400cc22f1512 0x33c1d083d708ca) (w 0x4bc2d384710042 0x53a010c3cb0b46 0xab415a809d02d6 0x22040e58959027a)) (q (w 0x237413980110032 0xf5c5448261005a 0x8411780cf0742 0xf2c00b85a30b52) (w 0xac058803108e2 0x192008c0030de6 0x1c7c226805b0f46 0xc01480c701ba))) (q (q (w 0x6609785a70022 0x1b9c11781531519 0x661bd8019003e 0xcfc37389ed0225) (w 0xec41b580b50002 0x113447a86f100b6 0x31c19683190162 0xc00c801108e2)) (q (w 0x40d983d68003 0x2c2000c0030032 0x3f400040118032 0x2c6a000c00d0022) (w 0x2eac429815b02a6 0xc0d1822f01fe 0x1fb41e585a3033a 0x11da000c001002e)))) (q (q (q (w 0x492008c22b057e 0x169c04f824102f6 0x4bc284823507ae 0x7c00086e68033) (w 0x8b2000c0030de6 0x432000c0010162 0x600680010006 0x1b9a001c1c30101)) (q (w 0x764373401f82e2 0xa610286e68043 0x1b9a015c8870dcd 0x2ccc373402d8ed2) (w 0xce1c186e68063 0x1b9a020c0850dcd 0x209c37340518fee 0x1665a186e680af))) (q (q (w 0x1b9a02ec0730dcd 0x3943734063818a 0x8e01186e680cb 0x1b9a034c0ad0dcd) (w 0x124373406b9502 0x11602286e68093 0x1b9a036c0830dcd 0x1f4373403f807e)) (q (w 0x16000800480e3 0xfac4d68787060d 0x237c0e3872e80e7 0x1de000870480eb) (w 0x180c13d827508dd 0x180c01c4079878e 0x11a43a04039878e 0x3403c807680f7))))) (q (q (q (q (w 0x1f608789aa80f3 0x1fe43c893f13e9 0x1bca040c34d0715 0x9424a408380f2) (w 0x21625b848f09c2 0x50c3c880290061 0xc1424c805312e6 0x11a4017879e8053)) (q (w 0x9c18480290eca 0x41f58073020e 0x15842b380070a86 0x130c06383cb0d2a) (w 0x142c02d814f0056 0x3fc027804902da 0x1dc0028083050e 0x1c7c0818596804f))) (q (q (w 0x1c285805b004e 0x4bc2e88083050e 0xb40994027800a 0x2c05189ad069a) (w 0x1400380010012 0x9c5a580270106 0xae07481328053 0xb638788c311dd)) (q (w 0x17e40d2814d0961 0x2ef416681e704e6 0x212017c3c70c06 0xbc3a38a1308d2) (w 0x1ce400e8151005a 0x1a542a180010012 0x2d2c1e6888f0796 0x9c0038597067e)))) (q (q (q (w 0xac01480050106 0x15a013c0270002 0x52c03b402980c6 0x1401380c10a86) (w 0x2dd400d8044804f 0x1414380f5184e 0x6e0138083003e 0x760368a3d0039)) (q (w 0xae00f823b0c5a 0x1ce402a805f0151 0x3a4057803f04e6 0x1c19e801b0056) (w 0x6e00280270106 0xdc37e402b8182 0x6c00085430056 0x72015c079000a))) (q (q (w 0xac00f80b100e2 0x5a00ec01b004e 0x14413980c700ca 0x74035823900b2) (w 0xac00f801b067a 0x213a00dc00d004e 0x20b4183401d95aa 0x53a013c043135a)) (q (w 0x11c04780331372 0x15840378597003a 0x12c005401d8036 0x1f41c5814f069e) (w 0x740dd841f073e 0x1c7a00ec06f0036 0x16c0dd802b83b6 0x6c000804d003a))))))) (q (q (q (q (q (w 0x20c002804906f2 0x842a9803c805b 0x133c055839f09ee 0x1bc00e80af005a) (w 0x402680830092 0x761bc80050036 0x1b6438280ef009d 0xe9c0a180bd03f6)) (q (w 0xc9421b843b071a 0x44fa80270b2e 0x2d2c004800b104a 0x1bc00d8005003a) (w 0xe7c04040218106 0x6c00e8b4b0042 0x24037800a8043 0xb6041801d1696))) (q (q (w 0x53a015c0270055 0xe7c03f807d0096 0x16c016802b060a 0x745a580490042) (w 0x76041801b000a 0x1040a7810f0051 0xd9c01d40218036 0x1f408b814e8053)) (q (w 0x48411c802910f2 0x484010800b0162 0x7400280070162 0x213200ec0830036) (w 0x7c00d80050476 0x6e2010c083003a 0x2d240498069070a 0x174002849f0046)))) (q (q (q (w 0x20c00e801f0042 0x44200dc00d0036 0x1a9c1d687ed056e 0x1ce40ce81f5002e) (w 0x7603c80010e0a 0xf5c11380c70381 0x1c3c3e780350566 0x1c1c0ce82170c7e)) (q (w 0x1c39c801b0002 0x126a00fc083000a 0x86033819d02ba 0x73c15c80cb0136) (w 0xeb43f682450016 0x1e400080170d4e 0x1ce400f801b03ea 0x240418005000e))) (q (q (w 0x8c407b8508803f 0x8406540238036 0xeb40e782450572 0x1e400081f50d4e) (w 0x8600b87ed0036 0x4c08580250561 0x1d040ce807b0c9a 0x223c3f680230042)) (q (w 0x431f80170f9e 0x1dc00d80050a86 0x1dc00d8075003e 0x194c00c401f803e) (w 0x8600d80790002 0x30400ccc2f0031 0x1e4058802100ea 0x7200fc01f0036))))) (q (q (q (q (w 0x7600f801b08e2 0x674234810b0049 0x7200fc0170fda 0x7c11a401d801a) (w 0x1cdc11680138026 0x150c31f888f00ee 0x42b3801b09ba 0x7e2b08005003a)) (q (w 0xe7c00180270b2d 0x2eba001c007074e 0xc4ff84fb00b6 0x2c290833f097e) (w 0x1c38388c301e2 0x1a5400b87ed0012 0x15b436240238796 0xc19f84970e8e))) (q (q (w 0x67400383a70016 0x13ec0f381ce8007 0x14844ff84bf00b6 0x6741e5869508d2) (w 0x2ed400a8b8a804b 0x7b40ef8a49046a 0x1d1c0088bbd057a 0xc005809b004a)) (q (w 0xf1c301819d0046 0x7404180070002 0x2400f801b000a 0x30bc00987468007) (w 0x1e00285430036 0x14840f382710d81 0x2dc5de81c70ada 0x223c301819d000e)))) (q (q (q (w 0x1374000863f078e 0x6c0018077003a 0x2ecc2c14003803e 0x53c26881b917ca) (w 0x28740b7823b124a 0xde402689b90ac2 0x287c35d4007893e 0x218c24d806103ce)) (q (w 0x1fb400d8001033a 0x79c50f4009802e 0x6741af849b0d9a 0x54400d80090072) (w 0x1424f823b109a 0x140008003000e 0x62001c01d0106 0x2ef2002c01b00f2))) (q (q (w 0x67400282bd02c6 0x2c403c8021002e 0x3400d80030182 0x400786f28007) (w 0x2d9403b800300f2 0x2 0x0 0x0)) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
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
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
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
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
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
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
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
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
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
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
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
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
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
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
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
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h29 h31 h48 h53 h55 h59 h61 h76 h79 h95 h97 h112 h117 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u93 := (R u29 Z1447 29)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u12 := (R (R (R Z3931 u48 48) u76 76) u112 112)
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u81 := (R (R Z4000 u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have u114 := (R (R Z4134 u48 48) u112 112)
  have good : Claims4 f s2387278 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z1205,(R Z2196 u59 59),Z3613⟩,⟨(R Z347 u79 79),(R u12 Z1404 12),(R (R Z2641 u119 119) u123 123),Z3832⟩,⟨(R u29 Z637 29),(R u98 Z1735 98),Z2912,Z4068⟩,⟨(R u18 Z972 18),(R Z1984 u55 55),Z3221,(R u18 Z972 18)⟩⟩,⟨⟨(R u65 Z128 65),Z1229,Z2257,Z3680⟩,⟨(R u1 Z421 1),(R Z1444 u76 76),Z2679,Z3875⟩,⟨(R (R u15 Z745 15) u31 31),(R Z1794 u97 97),Z2968,Z4118⟩,⟨Z1052,Z2041,Z3328,Z1052⟩⟩,⟨⟨(R u65 Z233 65),(R u18 Z1293 18),Z2335,Z3738⟩,⟨(R (R Z506 u66 66) u76 76),(R u29 Z1509 29),(R u53 Z2755 53),Z3908⟩,⟨(R (R (R Z826 u76 76) u79 79) u112 112),(R u53 Z1855 53),(R Z3017 u114 114),Z4154⟩,⟨Z1126,(R Z2086 u33 33),Z3488,Z1126⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z1367 u31 31) u59 59),(R u63 Z2399 63),Z3794⟩,⟨Z558,(R Z1628 u31 31),Z2872,Z3959⟩,⟨(R Z938 u17 17),(R u34 Z1916 34),(R u127 (R u125 Z3153 125) 127),(R Z938 u17 17)⟩,⟨(R (R Z1179 u95 95) u119 119),(R u34 Z2134 34),Z3553,(R (R Z1179 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1213,Z2211,Z3617⟩,⟨Z378,(R u12 Z1411 12),Z2647,Z3845⟩,⟨(R (R Z667 u79 79) u93 93),Z1746,(R (R Z2934 u59 59) u61 61),Z4075⟩,⟨(R u82 Z997 82),(R Z2006 u111 111),(R u63 Z3265 63),(R u82 Z997 82)⟩⟩,⟨⟨Z194,(R u29 Z1236 29),Z2281,Z3686⟩,⟨(R u65 Z434 65),(R u29 Z1455 29),Z2690,Z3881⟩,⟨(R (R u15 Z750 15) u31 31),(R u34 Z1802 34),Z2977,Z4123⟩,⟨(R u18 Z1077 18),Z2053,Z3339,(R u18 Z1077 18)⟩⟩,⟨⟨Z244,(R u82 Z1316 82),(R Z2351 u48 48),Z3749⟩,⟨(R u15 (R u12 Z513 12) 15),Z1538,Z2767,Z3915⟩,⟨(R u82 Z906 82),(R u53 Z1872 53),(R Z3094 u59 59),Z4162⟩,⟨Z1135,Z2094,Z3496,Z1135⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z1389 u95 95) u123 123),(R u53 Z2499 53),Z3803⟩,⟨(R (R Z563 u76 76) u79 79),Z1643,(R Z2881 u55 55),Z4030⟩,⟨Z950,(R u98 Z1937 98),Z3192,Z950⟩,⟨Z1184,(R u98 Z2154 98),Z3574,Z1184⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1218,(R (R Z2222 u111 111) u123 123),Z3632⟩,⟨Z395,Z1421,Z2655,Z3858⟩,⟨Z718,(R Z1769 u33 33),Z2946,Z4104⟩,⟨(R u82 Z1007 82),Z2011,(R u63 Z3271 63),(R u82 Z1007 82)⟩⟩,⟨⟨(R u1 Z207 1),(R u29 Z1254 29),(R Z2300 u61 61),Z3718⟩,⟨(R u65 Z446 65),(R (R (R u29 Z1471 29) u31 31) u61 61),(R Z2699 u114 114),Z3885⟩,⟨(R u15 Z780 15),(R u98 Z1827 98),Z2992,Z4130⟩,⟨(R u82 Z1107 82),Z2064,Z3395,(R u82 Z1107 82)⟩⟩,⟨⟨Z287,(R u82 Z1328 82),Z2364,Z3773⟩,⟨(R u15 (R u12 Z519 12) 15),Z1542,Z2794,Z3946⟩,⟨Z917,Z1893,Z3113,Z917⟩,⟨(R (R Z1154 u31 31) u55 55),Z2106,Z3506,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨Z323,(R (R Z1393 u95 95) u123 123),Z2594,Z3809⟩,⟨(R u15 Z622 15),(R Z1653 u95 95),Z2898,Z4040⟩,⟨Z961,(R u98 Z1944 98),(R Z3200 u61 61),Z961⟩,⟨Z1189,(R u98 Z2161 98),Z3579,Z1189⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1225,(R u12 Z2233 12),Z3651⟩,⟨Z404,Z1429,(R Z2670 u50 50),Z3866⟩,⟨Z722,Z1789,Z2958,Z4112⟩,⟨Z1023,Z2021,Z3319,Z1023⟩⟩,⟨⟨(R u65 Z226 65),Z1277,(R u125 Z2319 125),Z3724⟩,⟨(R u65 Z452 65),(R u29 Z1502 29),(R (R (R u53 Z2722 53) u55 55) u61 61),Z3901⟩,⟨(R u12 Z788 12),(R u98 Z1839 98),Z3004,(R (R Z4137 u48 48) u112 112)⟩,⟨(R u82 Z1115 82),Z2076,Z3463,(R u82 Z1115 82)⟩⟩,⟨⟨(R Z299 u66 66),Z1341,(R Z2377 u112 112),Z3787⟩,⟨(R u15 Z529 15),(R Z1551 u93 93),(R (R Z2802 u114 114) u117 117),(R (R Z3952 u48 48) u112 112)⟩,⟨Z934,(R u34 Z1906 34),(R (R Z3120 u123 123) u128 128),Z934⟩,⟨Z1161,(R Z2115 u97 97),Z3540,Z1161⟩⟩,⟨⟨Z333,Z1399,(R (R Z2620 u55 55) u59 59),Z3826⟩,⟨(R u15 Z631 15),(R (R Z1657 u95 95) u128 128),(R (R Z2907 u119 119) u128 128),Z4047⟩,⟨(R Z966 u81 81),Z1958,(R u125 Z3210 125),(R Z966 u81 81)⟩,⟨Z1197,Z2185,Z3594,Z1197⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1210,Z2198,Z3614⟩,⟨(R Z348 u79 79),(R u12 Z1406 12),(R (R Z2642 u119 119) u123 123),Z3833⟩,⟨(R u29 Z638 29),(R u98 Z1736 98),Z2920,Z4069⟩,⟨(R u18 Z981 18),Z1985,(R Z3229 u128 128),(R u18 Z981 18)⟩⟩,⟨⟨(R u65 Z129 65),Z1231,(R (R Z2271 u76 76) u112 112),Z3682⟩,⟨(R u1 Z423 1),(R Z1446 u76 76),Z2680,Z3877⟩,⟨(R (R u15 Z747 15) u31 31),(R Z1795 u97 97),Z2969,Z4120⟩,⟨(R (R (R Z1071 u81 81) u93 93) u117 117),Z2043,Z3333,(R (R (R Z1071 u81 81) u93 93) u117 117)⟩⟩,⟨⟨(R u65 Z237 65),(R u18 Z1297 18),Z2337,Z3739⟩,⟨(R (R Z507 u66 66) u76 76),(R u29 Z1510 29),(R u53 Z2756 53),(R (R Z3909 u48 48) u112 112)⟩,⟨(R (R (R Z828 u76 76) u79 79) u112 112),(R u53 Z1860 53),Z3071,Z4155⟩,⟨Z1129,(R Z2088 u33 33),Z3489,Z1129⟩⟩,⟨⟨(R u15 Z309 15),Z1369,(R u63 (R u15 Z2401 15) 63),Z3799⟩,⟨(R (R Z559 u76 76) u79 79),(R Z1629 u31 31),Z2877,Z3960⟩,⟨(R Z940 u17 17),(R u34 Z1922 34),(R u127 (R u125 Z3162 125) 127),(R Z940 u17 17)⟩,⟨(R (R Z1180 u95 95) u119 119),(R u98 Z2145 98),Z3560,(R (R Z1180 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1215,(R (R Z2217 u111 111) u123 123),Z3618⟩,⟨Z382,Z1412,Z2652,Z3848⟩,⟨(R (R Z668 u79 79) u93 93),Z1752,(R (R Z2935 u59 59) u61 61),Z4076⟩,⟨(R u82 Z998 82),(R (R Z2008 u111 111) u119 119),(R u63 Z3266 63),(R u82 Z998 82)⟩⟩,⟨⟨(R u1 Z201 1),(R u29 Z1242 29),Z2283,Z3688⟩,⟨(R u65 Z437 65),(R u29 Z1464 29),Z2691,Z3882⟩,⟨Z777,(R u34 Z1811 34),Z2978,(R (R Z4124 u48 48) u112 112)⟩,⟨(R u18 Z1081 18),Z2056,Z3341,(R u18 Z1081 18)⟩⟩,⟨⟨(R Z272 u2 2),(R u82 Z1319 82),Z2361,Z3756⟩,⟨(R u12 Z516 12),Z1539,Z2768,Z3916⟩,⟨(R u82 Z907 82),(R Z1874 u33 33),(R Z3096 u59 59),Z4163⟩,⟨Z1141,Z2100,Z3498,Z1141⟩⟩,⟨⟨(R u15 Z317 15),(R (R Z1390 u95 95) u123 123),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3805⟩,⟨(R u12 Z573 12),Z1644,(R Z2883 u55 55),Z4035⟩,⟨Z951,(R u98 Z1938 98),Z3195,Z951⟩,⟨Z1186,(R u98 Z2157 98),Z3575,Z1186⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1222,Z2223,Z3635⟩,⟨Z399,Z1424,Z2656,Z3860⟩,⟨Z719,Z1777,Z2947,(R (R Z4105 u48 48) u112 112)⟩,⟨(R u82 Z1009 82),Z2014,(R u63 Z3273 63),(R u82 Z1009 82)⟩⟩,⟨⟨(R u1 Z211 1),(R Z1259 u17 17),(R Z2302 u61 61),Z3719⟩,⟨(R u65 Z447 65),(R (R (R u29 Z1473 29) u31 31) u61 61),(R u53 Z2710 53),Z3886⟩,⟨(R u15 (R u12 Z782 12) 15),(R u98 Z1828 98),Z2994,Z4131⟩,⟨(R u82 Z1109 82),Z2065,Z3397,(R u82 Z1109 82)⟩⟩,⟨⟨Z293,(R u82 Z1329 82),Z2365,Z3774⟩,⟨(R u12 Z522 12),Z1545,Z2795,Z3949⟩,⟨Z922,(R (R Z1901 u97 97) u117 117),Z3117,Z922⟩,⟨(R (R Z1155 u31 31) u55 55),(R Z2111 u97 97),Z3536,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨Z329,Z1394,(R (R Z2615 u55 55) u59 59),Z3810⟩,⟨(R u29 Z624 29),(R (R Z1654 u95 95) u128 128),Z2901,(R (R Z4041 u48 48) u112 112)⟩,⟨Z962,(R u98 Z1948 98),(R Z3201 u61 61),Z962⟩,⟨Z1190,(R u98 Z2163 98),Z3589,Z1190⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1226,(R u12 Z2239 12),Z3661⟩,⟨Z406,Z1433,(R Z2671 u50 50),Z3868⟩,⟨Z723,Z1790,(R Z2962 u123 123),Z4113⟩,⟨(R u53 (R u29 Z1032 29) 53),Z2027,Z3321,(R u53 (R u29 Z1032 29) 53)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z1286 u81 81) u93 93),(R u125 Z2322 125),Z3733⟩,⟨Z455,(R u29 Z1503 29),(R (R (R u53 Z2724 53) u55 55) u61 61),Z3903⟩,⟨Z791,(R u98 Z1840 98),Z3007,(R (R Z4138 u48 48) u112 112)⟩,⟨(R u82 Z1119 82),Z2077,Z3464,(R u82 Z1119 82)⟩⟩,⟨⟨Z300,(R (R Z1363 u31 31) u59 59),(R u63 Z2394 63),Z3789⟩,⟨(R u15 Z530 15),Z1606,(R (R Z2804 u114 114) u117 117),Z3955⟩,⟨Z935,(R u34 Z1910 34),(R Z3121 u123 123),Z935⟩,⟨Z1167,Z2117,Z3542,Z1167⟩⟩,⟨⟨Z336,(R u12 Z1400 12),Z2624,Z3828⟩,⟨(R u29 (R u15 Z632 15) 29),(R u34 Z1719 34),(R (R Z2909 u119 119) u128 128),Z4048⟩,⟨(R Z967 u81 81),(R Z1979 u55 55),(R u125 Z3211 125),(R Z967 u81 81)⟩,⟨Z1199,(R Z2191 u59 59),Z3595,Z1199⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1211,Z2200,Z3615⟩,⟨Z363,Z1407,(R (R Z2645 u119 119) u123 123),Z3835⟩,⟨Z651,(R u98 Z1739 98),Z2921,(R (R Z4070 u48 48) u112 112)⟩,⟨(R u18 Z983 18),Z1991,(R u63 Z3235 63),(R u18 Z983 18)⟩⟩,⟨⟨(R u65 Z130 65),Z1234,(R (R Z2275 u76 76) u112 112),Z3683⟩,⟨(R u1 Z424 1),(R u29 Z1452 29),Z2681,Z3879⟩,⟨(R (R u15 Z748 15) u31 31),(R Z1796 u97 97),Z2971,Z4121⟩,⟨(R (R (R Z1074 u81 81) u93 93) u117 117),Z2044,Z3335,(R (R (R Z1074 u81 81) u93 93) u117 117)⟩⟩,⟨⟨(R u65 Z238 65),(R u18 Z1299 18),Z2339,Z3745⟩,⟨(R (R Z509 u66 66) u76 76),Z1513,(R u53 Z2757 53),Z3912⟩,⟨(R u18 Z890 18),(R u53 Z1866 53),(R Z3092 u59 59),Z4156⟩,⟨Z1130,Z2091,Z3491,Z1130⟩⟩,⟨⟨Z310,Z1375,(R u63 (R u15 Z2402 15) 63),Z3800⟩,⟨(R (R Z560 u76 76) u79 79),(R Z1630 u31 31),Z2878,Z4019⟩,⟨(R Z941 u17 17),(R u98 Z1932 98),(R u125 (R (R Z3175 u93 93) u117 117) 125),(R Z941 u17 17)⟩,⟨(R (R Z1181 u95 95) u119 119),(R u98 Z2148 98),Z3561,(R (R Z1181 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨Z88,Z1216,(R (R Z2219 u111 111) u123 123),Z3619⟩,⟨Z387,(R u12 Z1413 12),Z2653,Z3849⟩,⟨(R (R Z670 u79 79) u93 93),Z1763,(R (R Z2938 u59 59) u61 61),Z4077⟩,⟨(R u82 Z999 82),(R (R Z2009 u111 111) u119 119),(R u63 Z3268 63),(R u82 Z999 82)⟩⟩,⟨⟨(R u1 Z205 1),(R u29 Z1247 29),(R Z2297 u61 61),Z3697⟩,⟨(R u65 Z441 65),(R (R (R u29 Z1469 29) u31 31) u61 61),(R Z2696 u114 114),Z3883⟩,⟨(R u15 (R u12 Z778 12) 15),(R u34 Z1813 34),(R Z2989 u50 50),Z4127⟩,⟨(R u18 Z1087 18),(R Z2059 u112 112),Z3375,(R u18 Z1087 18)⟩⟩,⟨⟨Z275,(R u82 Z1323 82),Z2362,Z3763⟩,⟨(R u15 (R u12 Z517 12) 15),Z1540,(R Z2779 u50 50),Z3917⟩,⟨(R u82 Z910 82),Z1880,Z3111,Z4164⟩,⟨(R (R Z1151 u31 31) u55 55),Z2102,Z3500,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨(R u15 Z318 15),(R Z1391 u123 123),(R (R (R (R Z2537 u81 81) u97 97) u114 114) u117 117),Z3806⟩,⟨Z618,Z1646,(R Z2884 u55 55),Z4038⟩,⟨Z952,(R u98 Z1942 98),(R Z3198 u61 61),Z952⟩,⟨Z1187,(R u98 Z2158 98),Z3577,Z1187⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1223,Z2226,Z3639⟩,⟨Z400,Z1425,Z2664,Z3861⟩,⟨Z720,Z1778,(R u125 Z2955 125),Z4108⟩,⟨(R u82 Z1011 82),Z2017,Z3317,(R u82 Z1011 82)⟩⟩,⟨⟨(R u65 Z221 65),Z1264,(R u125 Z2308 125),Z3721⟩,⟨(R u65 Z449 65),Z1500,(R u53 Z2719 53),Z3896⟩,⟨(R u15 (R u12 Z783 12) 15),(R u98 Z1836 98),Z2995,Z4132⟩,⟨(R u82 Z1113 82),Z2067,Z3460,(R u82 Z1113 82)⟩⟩,⟨⟨(R Z296 u66 66),(R u82 Z1332 82),Z2374,Z3784⟩,⟨(R u15 Z524 15),Z1546,Z2799,Z3950⟩,⟨Z924,(R (R Z1903 u97 97) u117 117),(R (R Z3118 u123 123) u128 128),Z924⟩,⟨Z1156,(R Z2112 u97 97),Z3538,Z1156⟩⟩,⟨⟨Z330,Z1395,(R (R Z2616 u55 55) u59 59),Z3813⟩,⟨(R u29 Z628 29),(R (R Z1655 u95 95) u128 128),Z2904,Z4044⟩,⟨Z963,(R u98 Z1950 98),(R u125 Z3208 125),Z963⟩,⟨Z1191,Z2166,Z3591,Z1191⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1227,(R u12 Z2243 12),Z3665⟩,⟨(R u1 Z417 1),Z1438,(R Z2673 u50 50),Z3873⟩,⟨(R u15 Z725 15),Z1791,Z2965,Z4114⟩,⟨(R u53 (R u29 Z1038 29) 53),Z2030,Z3325,(R u53 (R u29 Z1038 29) 53)⟩⟩,⟨⟨(R u65 Z231 65),Z1288,(R Z2324 u111 111),Z3735⟩,⟨Z492,(R u29 Z1504 29),(R (R (R u53 Z2726 53) u55 55) u61 61),Z3906⟩,⟨Z817,(R u98 Z1841 98),(R Z3015 u114 114),(R (R Z4139 u48 48) u112 112)⟩,⟨(R u82 Z1120 82),Z2080,Z3465,(R u82 Z1120 82)⟩⟩,⟨⟨(R u15 Z302 15),(R (R Z1364 u31 31) u59 59),(R u63 Z2396 63),Z3791⟩,⟨(R u15 Z531 15),Z1624,Z2859,Z3957⟩,⟨Z936,(R u34 Z1911 34),(R (R Z3122 u123 123) u128 128),Z936⟩,⟨(R Z1176 u95 95),(R u34 Z2122 34),Z3543,(R Z1176 u95 95)⟩⟩,⟨⟨Z342,Z1401,Z2630,Z3829⟩,⟨(R u15 Z633 15),(R u34 Z1720 34),(R (R Z2910 u119 119) u128 128),Z4049⟩,⟨Z970,(R Z1982 u55 55),(R u125 Z3212 125),Z970⟩,⟨Z1200,(R Z2193 u59 59),Z3596,Z1200⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1212,Z2205,Z3616⟩,⟨Z377,(R u12 Z1410 12),(R (R Z2646 u119 119) u123 123),Z3837⟩,⟨Z653,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2933 u59 59) u61 61),Z4073⟩,⟨(R u18 Z985 18),(R (R Z2005 u111 111) u119 119),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),(R u18 Z985 18)⟩⟩,⟨⟨(R (R Z191 u66 66) u76 76),Z1235,Z2276,Z3684⟩,⟨(R u1 Z426 1),(R u29 Z1453 29),Z2682,Z3880⟩,⟨(R (R u15 Z749 15) u31 31),(R u34 Z1801 34),Z2972,Z4122⟩,⟨Z1076,Z2047,Z3337,Z1076⟩⟩,⟨⟨(R u65 Z239 65),(R u18 Z1303 18),Z2348,Z3747⟩,⟨Z512,Z1526,(R u53 Z2762 53),Z3914⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u53 Z1868 53),(R Z3093 u59 59),Z4157⟩,⟨Z1132,Z2093,Z3495,Z1132⟩⟩,⟨⟨(R u15 Z314 15),Z1381,Z2488,Z3801⟩,⟨(R (R Z561 u76 76) u79 79),(R Z1631 u31 31),(R Z2880 u55 55),(R (R Z4025 u48 48) u112 112)⟩,⟨Z948,(R u98 Z1936 98),Z3177,Z948⟩,⟨Z1182,(R u98 Z2151 98),Z3572,Z1182⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1217,(R (R Z2221 u111 111) u123 123),Z3620⟩,⟨Z388,(R u12 Z1414 12),Z2654,Z3854⟩,⟨Z671,Z1765,(R u125 Z2945 125),Z4078⟩,⟨(R u82 Z1000 82),(R (R Z2010 u111 111) u119 119),(R u63 Z3269 63),(R u82 Z1000 82)⟩⟩,⟨⟨(R u1 Z206 1),(R u29 Z1248 29),(R Z2299 u61 61),Z3706⟩,⟨(R u65 Z443 65),(R (R (R u29 Z1470 29) u31 31) u61 61),(R Z2697 u114 114),Z3884⟩,⟨(R u15 Z779 15),(R u98 Z1826 98),(R Z2991 u50 50),Z4129⟩,⟨(R u82 Z1103 82),(R Z2063 u112 112),Z3385,(R u82 Z1103 82)⟩⟩,⟨⟨Z281,(R u82 Z1325 82),Z2363,Z3765⟩,⟨(R u15 (R u12 Z518 12) 15),Z1541,Z2793,Z3944⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1882,Z3112,Z4167⟩,⟨(R (R Z1153 u31 31) u55 55),Z2103,Z3505,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z1392 u95 95) u123 123),(R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117),Z3808⟩,⟨(R u29 (R u15 Z621 15) 29),Z1649,Z2897,Z4039⟩,⟨Z960,(R u98 Z1943 98),(R Z3199 u61 61),Z960⟩,⟨Z1188,(R u98 Z2160 98),Z3578,Z1188⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1224,Z2231,Z3641⟩,⟨Z402,Z1427,Z2665,Z3864⟩,⟨Z721,Z1780,(R u125 Z2956 125),Z4110⟩,⟨(R u82 Z1012 82),Z2018,Z3318,(R u82 Z1012 82)⟩⟩,⟨⟨(R u65 Z225 65),Z1265,(R u125 Z2310 125),Z3722⟩,⟨(R u65 Z450 65),(R u29 Z1501 29),(R (R (R u53 Z2721 53) u55 55) u61 61),Z3900⟩,⟨(R u15 Z785 15),(R u98 Z1837 98),Z3003,(R (R Z4135 u48 48) u112 112)⟩,⟨(R u82 Z1114 82),Z2070,Z3462,(R u82 Z1114 82)⟩⟩,⟨⟨(R Z298 u66 66),Z1337,Z2375,Z3786⟩,⟨(R u15 Z525 15),(R Z1548 u93 93),(R (R Z2801 u114 114) u117 117),Z3951⟩,⟨Z926,Z1905,(R (R Z3119 u123 123) u128 128),Z926⟩,⟨Z1158,(R Z2114 u97 97),Z3539,Z1158⟩⟩,⟨⟨Z332,(R u12 Z1397 12),(R (R Z2619 u55 55) u59 59),Z3817⟩,⟨(R u29 (R u15 Z630 15) 29),(R (R Z1656 u95 95) u128 128),(R (R Z2906 u119 119) u128 128),Z4046⟩,⟨(R Z964 u81 81),Z1955,(R u125 Z3209 125),(R Z964 u81 81)⟩,⟨Z1192,Z2170,Z3593,Z1192⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1228,Z2252,Z3670⟩,⟨(R u1 Z420 1),(R Z1441 u76 76),Z2678,Z3874⟩,⟨(R u15 Z735 15),Z1792,Z2966,(R (R Z4115 u48 48) u112 112)⟩,⟨(R u53 (R u29 Z1043 29) 53),Z2040,Z3327,(R u53 (R u29 Z1043 29) 53)⟩⟩,⟨⟨(R u65 Z232 65),(R u18 Z1290 18),Z2329,Z3737⟩,⟨Z504,(R u29 Z1507 29),Z2753,Z3907⟩,⟨(R (R (R Z825 u76 76) u79 79) u112 112),Z1852,(R Z3016 u114 114),(R (R Z4140 u48 48) u112 112)⟩,⟨(R u82 Z1121 82),Z2083,Z3467,(R u82 Z1121 82)⟩⟩,⟨⟨(R u15 Z305 15),(R (R Z1366 u31 31) u59 59),(R u63 (R u15 Z2398 15) 63),Z3792⟩,⟨Z554,(R Z1627 u31 31),Z2870,Z3958⟩,⟨Z937,(R u34 Z1912 34),(R u127 (R u125 Z3151 125) 127),Z937⟩,⟨(R (R Z1177 u95 95) u119 119),(R u34 Z2125 34),Z3546,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z345,(R u12 Z1402 12),Z2636,Z3830⟩,⟨(R u29 (R u15 Z634 15) 29),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R Z2911 u128 128),Z4067⟩,⟨(R u18 Z971 18),(R Z1983 u55 55),(R u125 Z3213 125),(R u18 Z971 18)⟩,⟨Z1202,(R Z2195 u59 59),Z3601,Z1202⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
